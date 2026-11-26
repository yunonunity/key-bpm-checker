/*
 * KeyBPM Engine — 楽曲のキー（調）とBPMを推定する解析エンジン
 * ブラウザ（グローバル KBEngine）と Node（module.exports）の両方で動作。
 * 入力: モノラル 22050Hz の Float32 サンプル（ストリーミング投入可）
 */
(function (root, factory) {
  const E = factory();
  if (typeof module === 'object' && module.exports) module.exports = E;
  else root.KBEngine = E;
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  const SR = 22050;
  const TAU = Math.PI * 2;

  // ------------------------------------------------------------------
  // 小さなユーティリティ
  // ------------------------------------------------------------------
  class GrowF32 {
    constructor(cap = 4096) { this.a = new Float32Array(cap); this.n = 0; }
    push(v) {
      if (this.n >= this.a.length) { const b = new Float32Array(this.a.length * 2); b.set(this.a); this.a = b; }
      this.a[this.n++] = v;
    }
    pushArr(arr) {
      while (this.n + arr.length > this.a.length) { const b = new Float32Array(this.a.length * 2); b.set(this.a); this.a = b; }
      this.a.set(arr, this.n); this.n += arr.length;
    }
    view() { return this.a.subarray(0, this.n); }
    clear() { this.n = 0; }
  }

  function hann(n) {
    const w = new Float32Array(n);
    for (let i = 0; i < n; i++) w[i] = 0.5 - 0.5 * Math.cos(TAU * i / n);
    return w;
  }

  // 実数入力 FFT（n点の実信号を n/2 点複素FFTで計算）→ 振幅スペクトル
  function makeRealFFT(n) {
    const m = n >> 1;
    const levels = Math.round(Math.log2(m));
    const cosT = new Float64Array(m >> 1), sinT = new Float64Array(m >> 1);
    for (let i = 0; i < (m >> 1); i++) { cosT[i] = Math.cos(TAU * i / m); sinT[i] = -Math.sin(TAU * i / m); }
    const rev = new Uint32Array(m);
    for (let i = 0; i < m; i++) { let r = 0, x = i; for (let j = 0; j < levels; j++) { r = (r << 1) | (x & 1); x >>>= 1; } rev[i] = r; }
    // 実FFT後処理用の回転因子
    const pc = new Float64Array(m), ps = new Float64Array(m);
    for (let k = 0; k < m; k++) { pc[k] = Math.cos(TAU * k / n); ps[k] = -Math.sin(TAU * k / n); }
    const re = new Float64Array(m), im = new Float64Array(m);

    function cfft() {
      for (let i = 0; i < m; i++) { const j = rev[i]; if (j > i) { let t = re[i]; re[i] = re[j]; re[j] = t; t = im[i]; im[i] = im[j]; im[j] = t; } }
      for (let size = 2; size <= m; size <<= 1) {
        const half = size >> 1, step = m / size;
        for (let i = 0; i < m; i += size) {
          for (let j = 0, k = 0; j < half; j++, k += step) {
            const a = i + j, b = a + half;
            const wr = cosT[k], wi = sinT[k];
            const tr = re[b] * wr - im[b] * wi;
            const ti = re[b] * wi + im[b] * wr;
            re[b] = re[a] - tr; im[b] = im[a] - ti;
            re[a] += tr; im[a] += ti;
          }
        }
      }
    }

    // x: 入力（offset から n サンプル）, win: 窓, out: 振幅 (n/2+1)
    return function magnitude(x, offset, win, out, maxBin) {
      for (let i = 0; i < m; i++) {
        re[i] = x[offset + 2 * i] * win[2 * i];
        im[i] = x[offset + 2 * i + 1] * win[2 * i + 1];
      }
      cfft();
      const lim = Math.min(maxBin || m, m);
      // k=0 と k=m
      out[0] = Math.abs(re[0] + im[0]);
      for (let k = 1; k <= lim && k < m; k++) {
        const ar = re[k], ai = im[k], br = re[m - k], bi = -im[m - k];
        const er = 0.5 * (ar + br), ei = 0.5 * (ai + bi);
        const or_ = 0.5 * (ai - bi), oi = -0.5 * (ar - br);
        const tr = or_ * pc[k] - oi * ps[k];
        const ti = or_ * ps[k] + oi * pc[k];
        const xr = er + tr, xi = ei + ti;
        out[k] = Math.sqrt(xr * xr + xi * xi);
      }
      if (lim >= m) out[m] = Math.abs(re[0] - im[0]);
    };
  }

  // ------------------------------------------------------------------
  // リサンプラ（ライブ入力用: 例 48000Hz → 22050Hz）
  // ------------------------------------------------------------------
  class Resampler {
    constructor(inRate, outRate = SR) {
      this.inRate = inRate; this.outRate = outRate;
      this.ratio = inRate / outRate;
      this.passthrough = Math.abs(this.ratio - 1) < 1e-9;
      // FIR ローパス（窓付き sinc）
      const taps = 48;
      const fc = Math.min(0.45 * outRate, 0.5 * inRate) / inRate;
      this.L = taps + 1;
      this.h = new Float32Array(this.L);
      let s = 0;
      for (let i = 0; i <= taps; i++) {
        const t = i - taps / 2;
        const sinc = t === 0 ? 2 * fc : Math.sin(TAU * fc * t) / (Math.PI * t);
        const w = 0.42 - 0.5 * Math.cos(TAU * i / taps) + 0.08 * Math.cos(2 * TAU * i / taps);
        this.h[i] = sinc * w; s += this.h[i];
      }
      for (let i = 0; i <= taps; i++) this.h[i] /= s;
      // 直近 L サンプルを2重に持つリングバッファ（連続領域で畳み込みできる）
      this.ring = new Float32Array(this.L * 2);
      this.rp = 0;
      this.prev = 0;      // 1つ前のフィルタ出力
      this.cur = 0;       // 最新のフィルタ出力
      this.inCount = 0;   // 処理済み入力数
      this.nextPos = 0;   // 次に出力する位置（入力サンプル単位）
    }
    process(input) {
      if (this.passthrough) return Float32Array.from(input);
      const h = this.h, L = this.L, ring = this.ring;
      const out = new Float32Array(Math.ceil(input.length / this.ratio) + 2);
      let no = 0;
      for (let i = 0; i < input.length; i++) {
        const v = input[i];
        ring[this.rp] = v; ring[this.rp + L] = v;
        this.rp = (this.rp + 1) % L;
        // ring[rp .. rp+L-1] が古い順の L サンプル
        let acc = 0;
        const o = this.rp;
        for (let j = 0; j < L; j++) acc += ring[o + j] * h[j];
        this.prev = this.cur; this.cur = acc;
        this.inCount++;
        // 位置 (inCount-2) .. (inCount-1) の間にある出力点を線形補間
        const hi = this.inCount - 1;
        while (this.nextPos <= hi) {
          const fr = this.nextPos - (hi - 1);
          out[no++] = fr <= 0 ? this.prev : this.prev * (1 - fr) + this.cur * fr;
          this.nextPos += this.ratio;
        }
      }
      return out.subarray(0, no);
    }
  }

  // ------------------------------------------------------------------
  // 特徴量抽出（ストリーミング）
  //  - オンセット包絡（BPM用）: 1024点 / hop 256 → 約86.1fps
  //  - 細分クロマ（キー用）: 16384点 / hop 4096 → 約5.4fps, 1オクターブ120ビン(10セント)
  // ------------------------------------------------------------------
  const O_N = 1024, O_HOP = 256, C_N = 16384, C_HOP = 4096;
  const FINE = 120;
  const C_FMIN = 55, C_FMAX = 5000;
  const GATE_RMS = Math.pow(10, -55 / 20);
  const CFG = { chordWeight: 1.0, tlChord: false, bassSplit: 260, hpss: 0, promMode: 'flank', promMin: 1.8, harm: 'suppress', sumHarmonics: 4, sumDecay: 0.6, harmFactor: 0.5, harmAmp: 0.3, harmCents: 30, bassWeight: 0.85, profile: 'shaath',
    // テンポのオクターブ決定: score = a*log(S) - 0.5*(log2(T/c)/sig)^2 ± k*(ρ - t)
    octA: 0.5, octC: 125, octSig: 0.7, octK: 0.6, octT: 0.55, lowBands: 17, bbMin: 2.0, bbBonus: 0.5,
    tlWindow: 12, tlHop: 2, tlKappa: 12, tlSwitch: 2.4, tlFifthExtra: 3.2, tlMinSeg: 15, tlMargin: 0.05 };

  class FeatureExtractor {
    constructor() {
      this.oFps = SR / O_HOP;
      this.cFps = SR / C_HOP;
      this.oMag = makeRealFFT(O_N); this.cMag = makeRealFFT(C_N);
      this.oWin = hann(O_N); this.cWin = hann(C_N);
      this.oSpec = new Float32Array(O_N / 2 + 1);
      this.cSpec = new Float32Array(C_N / 2 + 1);
      this.cPre = new Float64Array(C_N / 2 + 2);
      // オンセット帯域（1/4オクターブ, 40Hz〜10kHz）
      this.oBand = new Int16Array(O_N / 2 + 1).fill(-1);
      let maxB = -1;
      for (let k = 1; k <= O_N / 2; k++) {
        const f = k * SR / O_N;
        if (f < 40 || f > 10000) continue;
        const b = Math.floor(4 * Math.log2(f / 40));
        this.oBand[k] = b; if (b > maxB) maxB = b;
      }
      this.nBands = maxB + 1;
      this.bandE = new Float64Array(this.nBands);
      this.prevBand = new Float64Array(this.nBands);
      this.havePrev = false;
      // 入力バッファ
      this.buf = new Float32Array(C_N * 4);
      this.bufStart = 0; this.bufLen = 0;
      this.total = 0; this.oNext = 0; this.cNext = 0;
      // 出力
      this.onset = new GrowF32(8192);
      this.onsetLow = new GrowF32(8192);
      this.onsetKick = new GrowF32(8192);
      this.onsetSnare = new GrowF32(8192);
      this.onsetTime = new GrowF32(8192);
      this.treble = new GrowF32(FINE * 512);
      this.bass = new GrowF32(FINE * 512);
      this.cWeight = new GrowF32(512);
      this.cTime = new GrowF32(512);
      this.anchors = [[0, 0]];
      this.kmin = Math.ceil(C_FMIN * C_N / SR);
      this.kmax = Math.floor(C_FMAX * C_N / SR);
      this.tmpT = new Float32Array(FINE); this.tmpB = new Float32Array(FINE);
      this.pkF = new Float64Array(400); this.pkW = new Float64Array(400); this.pkA = new Float64Array(400);
      this.voicedSec = 0;
    }

    get frames() { return this.cWeight.n; }
    get duration() { return this.total / SR; }

    // samples: Float32Array(22050Hz), mediaTime: そのチャンク先頭の再生位置（秒, 任意）
    push(samples, mediaTime) {
      if (typeof mediaTime === 'number' && isFinite(mediaTime)) {
        const last = this.anchors[this.anchors.length - 1];
        const predicted = last[1] + (this.total - last[0]) / SR;
        if (Math.abs(predicted - mediaTime) > 0.25) this.anchors.push([this.total, mediaTime]);
      }
      // 追記
      if (this.bufLen + samples.length > this.buf.length) {
        const nb = new Float32Array(Math.max(this.buf.length * 2, this.bufLen + samples.length + C_N));
        nb.set(this.buf.subarray(0, this.bufLen)); this.buf = nb;
      }
      this.buf.set(samples, this.bufLen); this.bufLen += samples.length;
      this.total += samples.length;
      while (this.oNext + O_N <= this.total) { this._onsetFrame(this.oNext - this.bufStart); this.oNext += O_HOP; }
      while (this.cNext + C_N <= this.total) { this._chromaFrame(this.cNext - this.bufStart, this.cNext); this.cNext += C_HOP; }
      const keepFrom = Math.min(this.oNext, this.cNext);
      const drop = keepFrom - this.bufStart;
      if (drop > 0) {
        this.buf.copyWithin(0, drop, this.bufLen);
        this.bufLen -= drop; this.bufStart += drop;
      }
    }

    mediaTimeOf(absSample) {
      const a = this.anchors;
      let i = a.length - 1;
      while (i > 0 && a[i][0] > absSample) i--;
      return a[i][1] + (absSample - a[i][0]) / SR;
    }

    _onsetFrame(off) {
      const x = this.buf;
      let e = 0;
      for (let i = 0; i < O_N; i++) { const v = x[off + i]; e += v * v; }
      const rms = Math.sqrt(e / O_N);
      let flux = 0, fluxLow = 0, fluxK = 0, fluxS = 0;
      if (rms < GATE_RMS * 0.3) {
        this.havePrev = false;
      } else {
        this.oMag(x, off, this.oWin, this.oSpec, O_N / 2);
        const be = this.bandE; be.fill(0);
        const sp = this.oSpec, bd = this.oBand;
        for (let k = 1; k <= O_N / 2; k++) { const b = bd[k]; if (b >= 0) be[b] += sp[k]; }
        for (let b = 0; b < this.nBands; b++) be[b] = Math.log1p(be[b]);
        if (this.havePrev) {
          for (let b = 0; b < this.nBands; b++) {
            const d = be[b] - this.prevBand[b];
            if (d > 0) {
              flux += d;
              if (b < CFG.lowBands) fluxLow += d;
              if (b <= 7) fluxK += d;                 // 40–150Hz（キック）
              else if (b >= 20 && b <= 27) fluxS += d; // 1.2–4.5kHz（スネア）
            }
          }
        }
        this.prevBand.set(be); this.havePrev = true;
      }
      this.onset.push(flux);
      this.onsetLow.push(fluxLow);
      this.onsetKick.push(fluxK);
      this.onsetSnare.push(fluxS);
      this.onsetTime.push(this.mediaTimeOf(this.bufStart + off + O_N / 2));
    }

    _medianSpec(sp) {
      const K = CFG.hpss, L = Math.min(C_N / 2, Math.ceil((this.kmax + 2) * 1.13) + 2);
      if (!this.hist || this.histK !== K) { this.hist = []; this.histPos = 0; this.histK = K; this.medOut = new Float32Array(C_N / 2 + 1); this.medTmp = new Float32Array(K); }
      if (this.hist.length < K && this.hist.length <= this.histPos) this.hist.push(new Float32Array(L));
      this.hist[this.histPos % K].set(sp.subarray(0, L));
      this.histPos++;
      const n = Math.min(this.histPos, K), H = this.hist, out = this.medOut, t = this.medTmp;
      if (n < 3) { out.set(sp.subarray(0, L)); return out; }
      for (let k = 0; k < L; k++) {
        for (let j = 0; j < n; j++) t[j] = H[j][k];
        // 挿入ソート（n<=7）
        for (let a = 1; a < n; a++) { const v = t[a]; let b = a - 1; while (b >= 0 && t[b] > v) { t[b + 1] = t[b]; b--; } t[b + 1] = v; }
        out[k] = n & 1 ? t[n >> 1] : 0.5 * (t[(n >> 1) - 1] + t[n >> 1]);
      }
      return out;
    }

    _chromaFrame(off, abs) {
      const x = this.buf;
      let e = 0;
      for (let i = 0; i < C_N; i += 2) { const v = x[off + i]; e += v * v; }
      const rms = Math.sqrt(e / (C_N / 2));
      const T = this.tmpT, B = this.tmpB; T.fill(0); B.fill(0);
      let weight = 0;
      if (rms >= GATE_RMS) {
        weight = 1;
        this.voicedSec += C_HOP / SR;
        let sp = this.cSpec;
        this.cMag(x, off, this.cWin, sp, this.kmax + 2);
        if (CFG.hpss > 1) sp = this._medianSpec(sp);
        // 局所平均（±1/6オクターブ、ピーク自身の主葉を除く）を基準にした突出度でピークを選ぶ
        const pre = this.cPre; pre[0] = 0;
        const kHi = Math.min(Math.ceil((this.kmax + 2) * 1.13), C_N / 2);
        for (let k = 0; k <= kHi; k++) pre[k + 1] = pre[k] + sp[k];
        const r = Math.pow(2, 1 / 6);
        let frameMax = 0;
        for (let k = this.kmin; k <= this.kmax; k++) if (sp[k] > frameMax) frameMax = sp[k];
        if (frameMax > 0) {
          const pf = this.pkF, pw = this.pkW, pa = this.pkA;
          let np = 0;
          for (let k = this.kmin; k <= this.kmax; k++) {
            const m0 = sp[k];
            if (!(m0 > sp[k - 1] && m0 >= sp[k + 1])) continue;
            if (m0 < frameMax * 1e-3) continue; // -60dB 未満は無視
            const lo = Math.max(1, Math.floor(k / r)), hi = Math.min(kHi, Math.ceil(k * r));
            let env;
            if (CFG.promMode === 'flank') {
              const g0 = Math.max(lo, k - 3), g1 = Math.min(hi, k + 3);
              const cnt = (hi - lo + 1) - (g1 - g0 + 1);
              env = cnt > 0 ? ((pre[hi + 1] - pre[lo]) - (pre[g1 + 1] - pre[g0])) / cnt : m0;
            } else env = (pre[hi + 1] - pre[lo]) / (hi - lo + 1);
            const prom = m0 / (env + 1e-12);
            if (prom < CFG.promMin) continue;
            // 放物線補間
            const a = Math.log(sp[k - 1] + 1e-12), b = Math.log(m0 + 1e-12), c = Math.log(sp[k + 1] + 1e-12);
            const den = a - 2 * b + c;
            const p = den !== 0 ? 0.5 * (a - c) / den : 0;
            const f = (k + p) * SR / C_N;
            if (f < C_FMIN || f > C_FMAX) continue;
            let w = Math.log(prom) * Math.sqrt(m0 / frameMax);
            // 周波数重み（高域は控えめに）
            if (f > 2000) w *= Math.max(0, 1 - (f - 2000) / 3000);
            if (f < 80) w *= (f - C_FMIN) / (80 - C_FMIN);
            if (w <= 0) continue;
            if (np < pf.length) { pf[np] = f; pw[np] = w; pa[np] = Math.exp(b - 0.25 * (a - c) * p); np++; }
          }
          // 倍音抑制: 第3・5・6倍音とみなせるピークは重みを下げる（5度上への偏りを防ぐ）
          if (CFG.harm === 'suppress') {
            const tol = Math.pow(2, CFG.harmCents / 1200);
            for (let i = 0; i < np; i++) {
              const f = pf[i];
              let hit = false;
              for (const h of [3, 5, 6]) {
                const target = f / h;
                if (target < C_FMIN * 0.9) continue;
                for (let j = 0; j < i; j++) {
                  const q = pf[j];
                  if (q > target * tol) break;
                  if (q >= target / tol && pa[j] >= pa[i] * CFG.harmAmp) { hit = true; break; }
                }
                if (hit) break;
              }
              if (hit) pw[i] *= CFG.harmFactor;
            }
          }
          const nh = CFG.harm === 'sum' ? CFG.sumHarmonics : 1;
          for (let i = 0; i < np; i++) {
            const f0 = pf[i], w0 = pw[i];
            const dst = f0 < CFG.bassSplit ? B : T;
            // 'sum': ピークを第h倍音とみなした基音（f/h）の音にも、減衰をかけて加算する
            for (let hh = 1; hh <= nh; hh++) {
              const f = f0 / hh, w = w0 * Math.pow(CFG.sumDecay, hh - 1);
              if (hh > 1 && f < C_FMIN * 0.5) break;
              const midi = 69 + 12 * Math.log2(f / 440);
              const pc = (midi % 12 + 12) % 12 * 10; // 0..120
              const b0 = Math.floor(pc), fr = pc - b0;
              dst[b0 % FINE] += w * (1 - fr);
              dst[(b0 + 1) % FINE] += w * fr;
            }
          }
        }
      }
      this.treble.pushArr(T); this.bass.pushArr(B);
      this.cWeight.push(weight);
      this.cTime.push(this.mediaTimeOf(abs + C_N / 2));
    }
  }

  // ------------------------------------------------------------------
  // キー推定
  // ------------------------------------------------------------------
  const PROFILES = {
    // Krumhansl & Kessler (1982)
    kk: {
      major: [6.35, 2.23, 3.48, 2.33, 4.38, 4.09, 2.52, 5.19, 2.39, 3.66, 2.29, 2.88],
      minor: [6.33, 2.68, 3.52, 5.38, 2.60, 3.53, 2.54, 4.75, 3.98, 2.69, 3.34, 3.17],
    },
    // Temperley (2001 / Kostka-Payne)
    temperley: {
      major: [0.748, 0.060, 0.488, 0.082, 0.670, 0.460, 0.096, 0.715, 0.104, 0.366, 0.057, 0.400],
      minor: [0.712, 0.084, 0.474, 0.618, 0.049, 0.460, 0.105, 0.747, 0.404, 0.067, 0.133, 0.330],
    },
    // Sha'ath (KeyFinder)
    shaath: {
      major: [6.6, 2.0, 3.5, 2.3, 4.6, 4.0, 2.5, 5.2, 2.4, 3.7, 2.3, 3.4],
      minor: [6.5, 2.7, 3.5, 5.4, 2.6, 3.5, 2.5, 5.2, 4.0, 2.7, 4.3, 3.2],
    },
  };

  const NAMES_MAJOR = ['C', 'D♭', 'D', 'E♭', 'E', 'F', 'F♯', 'G', 'A♭', 'A', 'B♭', 'B'];
  const NAMES_MINOR = ['C', 'C♯', 'D', 'E♭', 'E', 'F', 'F♯', 'G', 'G♯', 'A', 'B♭', 'B'];
  const ALT_MAJOR = { 1: 'C♯', 6: 'G♭', 11: 'C♭' };
  const ALT_MINOR = { 3: 'D♯', 8: 'A♭', 10: 'A♯' };
  const JA_NOTE = ['ハ', '嬰ハ', 'ニ', '変ホ', 'ホ', 'ヘ', '嬰ヘ', 'ト', '変イ', 'イ', '変ロ', 'ロ'];
  const JA_NOTE_MAJ = ['ハ', '変ニ', 'ニ', '変ホ', 'ホ', 'ヘ', '嬰ヘ', 'ト', '変イ', 'イ', '変ロ', 'ロ'];
  const JA_NOTE_MIN = ['ハ', '嬰ハ', 'ニ', '変ホ', 'ホ', 'ヘ', '嬰ヘ', 'ト', '嬰ト', 'イ', '変ロ', 'ロ'];
  // 調号（♯は正、♭は負）: 長調トニックごと
  const SIG_MAJOR = [0, -5, 2, -3, 4, -1, 6, 1, -4, 3, -2, 5];
  const NOTE_NAMES = ['C', 'C♯', 'D', 'E♭', 'E', 'F', 'F♯', 'G', 'G♯', 'A', 'B♭', 'B'];

  function keyInfo(tonic, mode) {
    tonic = ((tonic % 12) + 12) % 12;
    const minor = mode === 'minor';
    const root = minor ? NAMES_MINOR[tonic] : NAMES_MAJOR[tonic];
    const alt = minor ? ALT_MINOR[tonic] : ALT_MAJOR[tonic];
    const majTonic = minor ? (tonic + 3) % 12 : tonic;
    const sig = SIG_MAJOR[majTonic];
    const scale = minor ? [0, 2, 3, 5, 7, 8, 10] : [0, 2, 4, 5, 7, 9, 11];
    return {
      tonic, mode,
      name: root + (minor ? 'm' : ''),
      longName: root + (minor ? ' minor' : ' major'),
      altName: alt ? alt + (minor ? 'm' : '') : null,
      jaName: (minor ? JA_NOTE_MIN[tonic] : JA_NOTE_MAJ[tonic]) + (minor ? '短調' : '長調'),
      signature: sig === 0 ? '調号なし' : (sig > 0 ? '♯' + sig + 'つ' : '♭' + (-sig) + 'つ'),
      relative: minor ? keyLabel((tonic + 3) % 12, 'major') : keyLabel((tonic + 9) % 12, 'minor'),
      scale: scale.map(s => (tonic + s) % 12),
      index: tonic + (minor ? 12 : 0),
    };
  }
  function keyLabel(tonic, mode) {
    tonic = ((tonic % 12) + 12) % 12;
    return mode === 'minor' ? NAMES_MINOR[tonic] + 'm' : NAMES_MAJOR[tonic];
  }

  function pearson(a, b) {
    const n = a.length;
    let ma = 0, mb = 0;
    for (let i = 0; i < n; i++) { ma += a[i]; mb += b[i]; }
    ma /= n; mb /= n;
    let sab = 0, saa = 0, sbb = 0;
    for (let i = 0; i < n; i++) { const x = a[i] - ma, y = b[i] - mb; sab += x * y; saa += x * x; sbb += y * y; }
    return saa > 0 && sbb > 0 ? sab / Math.sqrt(saa * sbb) : 0;
  }

  function rotate(arr, k) { // out[i] = arr[(i - k) mod 12]  (トニックを k に移動)
    const n = arr.length, out = new Array(n);
    for (let i = 0; i < n; i++) out[i] = arr[((i - k) % n + n) % n];
    return out;
  }

  // 細分クロマ（120）を合算
  function sumFine(fx, from, to, ranges) {
    const T = new Float64Array(FINE), B = new Float64Array(FINE);
    const tr = fx.treble.a, ba = fx.bass.a, w = fx.cWeight.a;
    let frames = 0;
    const rs = ranges || [[from, to]];
    for (const [r0, r1] of rs) for (let f = r0; f < r1; f++) {
      if (!w[f]) continue;
      let st = 0, sb = 0;
      const o = f * FINE;
      for (let i = 0; i < FINE; i++) { st += tr[o + i]; sb += ba[o + i]; }
      const tot = st + sb;
      if (tot <= 1e-9) continue;
      frames++;
      const nt = 1 / (tot);
      for (let i = 0; i < FINE; i++) { T[i] += tr[o + i] * nt; B[i] += ba[o + i] * nt; }
    }
    return { T, B, frames };
  }

  // チューニング（A=440からのずれ, セント）
  function estimateTuning(H) {
    let re = 0, im = 0;
    for (let b = 0; b < FINE; b++) { const a = TAU * (b % 10) / 10; re += H[b] * Math.cos(a); im += H[b] * Math.sin(a); }
    if (re === 0 && im === 0) return 0;
    let c = Math.atan2(im, re) / TAU * 100;
    if (c >= 50) c -= 100; if (c < -50) c += 100;
    return c;
  }

  function fold12(H, tune) {
    const out = new Float64Array(12);
    for (let b = 0; b < FINE; b++) {
      const cents = b * 10;
      for (let s = 0; s < 12; s++) {
        let d = Math.abs(cents - (s * 100 + tune));
        d = Math.min(d, 1200 - d);
        if (d < 50) { const w = Math.cos(Math.PI * d / 100); out[s] += H[b] * w * w; }
      }
    }
    return out;
  }


  function keyScores(T12, B12, profileName) {
    const P = PROFILES[profileName || CFG.profile];
    const BASS_WEIGHT = CFG.bassWeight;
    const scores = new Float64Array(24);
    const hasBass = B12 && B12.some(v => v > 0);
    for (let k = 0; k < 12; k++) {
      const pM = rotate(P.major, k), pm = rotate(P.minor, k);
      scores[k] = pearson(T12, pM);
      scores[k + 12] = pearson(T12, pm);
      if (hasBass) {
        scores[k] += BASS_WEIGHT * pearson(B12, pM);
        scores[k + 12] += BASS_WEIGHT * pearson(B12, pm);
      }
    }
    if (hasBass) for (let i = 0; i < 24; i++) scores[i] /= (1 + BASS_WEIGHT);
    return scores;
  }

  // ------------------------------------------------------------------
  // コード進行からのキーの手がかり
  //  短い区間ごとに三和音（24種）を当て、各キーでのそのコードの「らしさ」を合計する。
  //  音の分布だけでは迷いやすい「主音か属音（5度上）か」を、進行の機能で補う。
  // ------------------------------------------------------------------
  // キー内での和音の重み（度数 = 根音 - 主音）
  const CW_MAJ_KEY = { maj: { 0: 1.0, 5: 0.75, 7: 0.8, 10: 0.25, 2: 0.2, 4: 0.15, 8: 0.15 }, min: { 9: 0.6, 2: 0.5, 4: 0.35, 5: 0.15 } };
  const CW_MIN_KEY = { maj: { 7: 0.6, 8: 0.65, 10: 0.55, 3: 0.55, 5: 0.15 }, min: { 0: 1.0, 5: 0.6, 7: 0.35, 2: 0.1 } };
  // 全フレームのコード推定（2フレームおき）。同じ解析の中で使い回せるよう fx にキャッシュする
  function chordFrames(fx, tune) {
    const total = fx.frames;
    const c0 = fx._chordCache;
    if (c0 && c0.tune === tune && c0.total === total) return c0;
    const tr = fx.treble.a, ba = fx.bass.a, w = fx.cWeight.a;
    const win = 4;
    const pos = [], root = [], qual = [], conf = [];
    const acc = new Float64Array(FINE), accB = new Float64Array(FINE);
    for (let f = 0; f + win <= total; f += 2) {
      acc.fill(0); accB.fill(0);
      let n = 0;
      for (let j = f; j < f + win; j++) {
        if (!w[j]) continue;
        const o = j * FINE;
        let tot = 0; for (let i = 0; i < FINE; i++) tot += tr[o + i] + ba[o + i];
        if (tot <= 1e-9) continue;
        n++;
        for (let i = 0; i < FINE; i++) { acc[i] += (tr[o + i] + ba[o + i]) / tot; accB[i] += ba[o + i] / tot; }
      }
      if (n < win / 2) continue;
      const c = fold12(acc, tune), cb = fold12(accB, tune);
      let norm = 0; for (let i = 0; i < 12; i++) norm += c[i] * c[i];
      norm = Math.sqrt(norm); if (norm <= 0) continue;
      let bassMax = 0, bassArg = -1; for (let i = 0; i < 12; i++) if (cb[i] > bassMax) { bassMax = cb[i]; bassArg = i; }
      let best = -1, bestQ = 0, bestR = 0, second = -1;
      for (let r = 0; r < 12; r++) for (let q = 0; q < 2; q++) {
        const third = q === 0 ? 4 : 3;
        let v = (c[r] + c[(r + third) % 12] + c[(r + 7) % 12]) / (norm * Math.sqrt(3));
        if (r === bassArg) v += 0.08;
        if (v > best) { second = best; best = v; bestQ = q; bestR = r; } else if (v > second) second = v;
      }
      const cf = Math.max(0, best - 0.45) * (0.5 + Math.min(1, (best - second) * 8));
      if (cf <= 0) continue;
      pos.push(f + win / 2); root.push(bestR); qual.push(bestQ); conf.push(cf);
    }
    fx._chordCache = { tune, total, pos, root, qual, conf };
    return fx._chordCache;
  }
  function chordKeyScores(fx, from, to, tune, ranges) {
    const cf = chordFrames(fx, tune);
    const rs = ranges || [[from, to]];
    const out = new Float64Array(24);
    let used = 0;
    for (let i = 0; i < cf.pos.length; i++) {
      const p = cf.pos[i];
      let inside = false;
      for (const [r0, r1] of rs) if (p >= r0 && p < r1) { inside = true; break; }
      if (!inside) continue;
      used++;
      const qn = cf.qual[i] === 0 ? 'maj' : 'min', r = cf.root[i], c = cf.conf[i];
      for (let k = 0; k < 12; k++) {
        const deg = (r - k + 12) % 12;
        out[k] += c * (CW_MAJ_KEY[qn][deg] || 0);
        out[k + 12] += c * (CW_MIN_KEY[qn][deg] || 0);
      }
    }
    let mx = 0; for (let i = 0; i < 24; i++) if (out[i] > mx) mx = out[i];
    if (mx > 0) for (let i = 0; i < 24; i++) out[i] /= mx;
    return used >= 3 ? out : null;
  }
  // 音の分布（プロファイル相関）とコード進行の手がかりを合わせたスコア
  function combinedScores(fx, T12, B12, tune, from, to, ranges, profile) {
    const scores = keyScores(T12, B12, profile);
    if (CFG.chordWeight > 0) {
      const cs = chordKeyScores(fx, from, to, tune, ranges);
      if (cs) for (let i = 0; i < 24; i++) scores[i] = (scores[i] + CFG.chordWeight * cs[i]) / (1 + CFG.chordWeight);
    }
    return scores;
  }

  function idxToKey(i) { return i < 12 ? { tonic: i, mode: 'major' } : { tonic: i - 12, mode: 'minor' }; }
  function relativeIdx(i) { return i < 12 ? ((i + 9) % 12) + 12 : ((i - 12 + 3) % 12); }

  function estimateKey(fx, opts = {}) {
    const from = opts.from || 0, to = opts.to == null ? fx.frames : opts.to;
    const { T, B, frames } = sumFine(fx, from, to, opts.ranges);
    if (frames < 3) return null;
    const H = new Float64Array(FINE);
    for (let i = 0; i < FINE; i++) H[i] = T[i] + B[i];
    const tune = opts.tuning != null ? opts.tuning : estimateTuning(H);
    const T12 = fold12(T, tune), B12 = fold12(B, tune);
    const C12 = new Float64Array(12);
    for (let i = 0; i < 12; i++) C12[i] = T12[i] + B12[i];
    const scores = combinedScores(fx, T12, B12, tune, from, to, opts.ranges, opts.profile);
    const order = Array.from(scores.keys()).sort((a, b) => scores[b] - scores[a]);
    const best = order[0];
    const rel = relativeIdx(best);
    // 平行調以外での最大スコア
    let otherBest = -1;
    for (const i of order) { if (i !== best && i !== rel) { otherBest = i; break; } }
    const sigMargin = scores[best] - scores[otherBest];
    const modeMargin = scores[best] - scores[rel];
    const seconds = frames / fx.cFps;
    // 確度（経験的に調整）
    const dataFactor = Math.min(1, seconds / 40);
    const sigConf = clamp01((sigMargin - 0.02) / 0.18) * (0.4 + 0.6 * dataFactor);
    const modeConf = clamp01(modeMargin / 0.12) * (0.4 + 0.6 * dataFactor);
    const k = idxToKey(best);
    const cmax = Math.max(...C12) || 1;
    return {
      key: keyInfo(k.tonic, k.mode),
      score: scores[best],
      scores: Array.from(scores),
      ranking: order.slice(0, 5).map(i => { const kk = idxToKey(i); return { name: keyLabel(kk.tonic, kk.mode), index: i, score: scores[i] }; }),
      relativeScore: scores[rel],
      confidence: sigConf,        // 調号（平行調を区別しない）の確からしさ
      modeConfidence: modeConf,   // 長調/短調の確からしさ
      tuning: tune,
      chroma: Array.from(C12, v => v / cmax),
      chromaRaw: Array.from(C12),
      seconds,
    };
  }

  function clamp01(x) { return x < 0 ? 0 : x > 1 ? 1 : x; }

  // ------------------------------------------------------------------
  // キーの時間変化（転調検出）
  // ------------------------------------------------------------------
  function keyTimeline(fx, opts = {}) {
    const total = fx.frames;
    const fps = fx.cFps;
    const win = Math.round(CFG.tlWindow * fps), hop = Math.max(1, Math.round(CFG.tlHop * fps));
    if (total < Math.max(win + hop, 30 * fps)) return null;
    const global = opts.global || estimateKey(fx);
    if (!global) return null;
    const tune = global.tuning;
    const wins = [];
    for (let s = 0; s + win <= total; s += hop) {
      const { T, B, frames } = sumFine(fx, s, s + win);
      if (frames < win * 0.4) { wins.push(null); continue; }
      const sc = CFG.tlChord ? combinedScores(fx, fold12(T, tune), fold12(B, tune), tune, s, s + win) : keyScores(fold12(T, tune), fold12(B, tune));
      // 調号単位（長調トニック 0..11）にまとめる
      const sig = new Float64Array(12);
      for (let t = 0; t < 12; t++) sig[t] = Math.max(sc[t], sc[((t + 9) % 12) + 12]);
      wins.push({ start: s, sig });
    }
    // Viterbi（5度関係への遷移は推定誤りが多いので追加ペナルティ）
    const N = wins.length, S = 12;
    const kappa = CFG.tlKappa;
    const dp = new Float64Array(N * S), bp = new Int16Array(N * S);
    const pen = (p, q) => { if (p === q) return 0; const d = (q - p + 12) % 12; return CFG.tlSwitch + ((d === 5 || d === 7) ? CFG.tlFifthExtra : 0); };
    for (let i = 0; i < N; i++) {
      for (let s2 = 0; s2 < S; s2++) {
        const em = wins[i] ? kappa * wins[i].sig[s2] : 0;
        if (i === 0) { dp[s2] = em; continue; }
        let best = -Infinity, arg = 0;
        for (let p = 0; p < S; p++) {
          const v = dp[(i - 1) * S + p] - pen(p, s2);
          if (v > best) { best = v; arg = p; }
        }
        dp[i * S + s2] = best + em; bp[i * S + s2] = arg;
      }
    }
    let last = 0, bv = -Infinity;
    for (let s2 = 0; s2 < S; s2++) if (dp[(N - 1) * S + s2] > bv) { bv = dp[(N - 1) * S + s2]; last = s2; }
    const path = new Int16Array(N); path[N - 1] = last;
    for (let i = N - 1; i > 0; i--) path[i - 1] = bp[i * S + path[i]];
    // フレーム単位のセグメントへ（窓 i の担当範囲 = 窓中心 ± hop/2）
    let segs = [];
    for (let i = 0; i < N; i++) {
      const f0 = i === 0 ? 0 : i * hop + Math.round((win - hop) / 2);
      if (!segs.length || segs[segs.length - 1].sig !== path[i]) segs.push({ sig: path[i], f0 });
    }
    for (let i = 0; i < segs.length; i++) segs[i].f1 = i + 1 < segs.length ? segs[i + 1].f0 : total;
    // 短い区間を吸収
    const minF = CFG.tlMinSeg * fps;
    let changed = true;
    while (changed && segs.length > 1) {
      changed = false;
      for (let i = 0; i < segs.length; i++) {
        if (segs[i].f1 - segs[i].f0 >= minF) continue;
        const prev = segs[i - 1], next = segs[i + 1];
        const tgt = !prev ? next : !next ? prev : ((prev.f1 - prev.f0) >= (next.f1 - next.f0) ? prev : next);
        if (tgt === prev) prev.f1 = segs[i].f1; else next.f0 = segs[i].f0;
        segs.splice(i, 1); changed = true; break;
      }
      for (let i = segs.length - 1; i > 0; i--) if (segs[i].sig === segs[i - 1].sig) { segs[i - 1].f1 = segs[i].f1; segs.splice(i, 1); changed = true; }
    }
    // 最長区間の調を基準に、各区間で基準調より明確にスコアが高いときだけ転調とみなす
    if (segs.length > 1) {
      const dur = new Float64Array(12);
      for (const sg of segs) dur[sg.sig] += sg.f1 - sg.f0;
      let dom = 0; for (let i = 1; i < 12; i++) if (dur[i] > dur[dom]) dom = i;
      for (const sg of segs) {
        if (sg.sig === dom) continue;
        const { T, B } = sumFine(fx, sg.f0, sg.f1);
        const sc = CFG.tlChord ? combinedScores(fx, fold12(T, tune), fold12(B, tune), tune, sg.f0, sg.f1) : keyScores(fold12(T, tune), fold12(B, tune));
        const sigScore = t => Math.max(sc[t], sc[((t + 9) % 12) + 12]);
        if (sigScore(sg.sig) - sigScore(dom) < CFG.tlMargin) sg.sig = dom;
      }
      for (let i = segs.length - 1; i > 0; i--) if (segs[i].sig === segs[i - 1].sig) { segs[i - 1].f1 = segs[i].f1; segs.splice(i, 1); }
    }
    return segs;
  }

  // 区間ごとのキー（長短）を決め、メインキーからのシフト量を付ける
  function describeSegments(fx, segs, main) {
    const out = describeSegments0(fx, segs, main);
    for (let i = 0; i + 1 < out.length; i++) out[i].end = out[i + 1].start;
    return out;
  }
  function describeSegments0(fx, segs, main) {
    const ct = fx.cTime.a, total = fx.frames;
    const mainMinor = main.key.mode === 'minor';
    const mainSig = mainMinor ? (main.key.tonic + 3) % 12 : main.key.tonic;
    const half = C_N / 2 / SR;
    return segs.map(sg => {
      let tonic, mode;
      const relMinorT = (sg.sig + 9) % 12;
      if (sg.sig === mainSig) { tonic = main.key.tonic; mode = main.key.mode; }
      else {
        const est = estimateKey(fx, { from: sg.f0, to: sg.f1, tuning: main.tuning });
        let preferMinor = mainMinor;
        if (est) {
          const sM = est.scores[sg.sig], sm = est.scores[relMinorT + 12];
          preferMinor = mainMinor ? sm >= sM - 0.03 : sm > sM + 0.03;
        }
        tonic = preferMinor ? relMinorT : sg.sig; mode = preferMinor ? 'minor' : 'major';
      }
      let shift = ((sg.sig - mainSig) % 12 + 12) % 12; if (shift > 6) shift -= 12;
      const parallel = sg.sig !== mainSig && tonic === main.key.tonic && mode !== main.key.mode;
      if (parallel) shift = 0;
      return {
        parallel,
        start: Math.max(0, ct[sg.f0] - half),
        end: ct[Math.min(total - 1, sg.f1 - 1)] + half * 0.5,
        f0: sg.f0, f1: sg.f1, key: keyInfo(tonic, mode), shift,
      };
    });
  }

  // ------------------------------------------------------------------
  // テンポ推定
  // ------------------------------------------------------------------
  function preprocessOnset(env) {
    const n = env.length;
    const out = new Float32Array(n);
    const half = 22; // ±0.25s の移動平均を引く
    let s = 0, cnt = 0;
    const pre = new Float64Array(n + 1);
    for (let i = 0; i < n; i++) pre[i + 1] = pre[i] + env[i];
    for (let i = 0; i < n; i++) {
      const lo = Math.max(0, i - half), hi = Math.min(n, i + half + 1);
      const m = (pre[hi] - pre[lo]) / (hi - lo);
      const v = env[i] - m;
      out[i] = v > 0 ? v : 0;
    }
    // 正規化
    let mx = 0; for (let i = 0; i < n; i++) if (out[i] > mx) mx = out[i];
    void s; void cnt;
    if (mx > 0) {
      // 外れ値に強いよう 99パーセンタイルで正規化
      const sorted = Float32Array.from(out).sort();
      const p = sorted[Math.floor(n * 0.99)] || mx;
      for (let i = 0; i < n; i++) out[i] = Math.min(out[i] / p, 2);
    }
    return out;
  }

  function autocorr(e, maxLag) {
    const n = e.length;
    const r = new Float64Array(maxLag + 1);
    for (let L = 0; L <= maxLag; L++) {
      let s = 0;
      for (let i = 0; i + L < n; i++) s += e[i] * e[i + L];
      r[L] = s / (n - L);
    }
    const r0 = r[0] || 1;
    for (let L = 0; L <= maxLag; L++) r[L] /= r0;
    return r;
  }

  function interp(arr, x) {
    const i = Math.floor(x), f = x - i;
    if (i < 0 || i + 1 >= arr.length) return 0;
    return arr[i] * (1 - f) + arr[i + 1] * f;
  }

  const TEMPO_MIN = 50, TEMPO_MAX = 240;
  let TEMPO_PRIOR_CENTER = 125, TEMPO_PRIOR_SIGMA = 1.1;

  function tempoSalience(r, fps, tmin = TEMPO_MIN, tmax = TEMPO_MAX, step = 0.5) {
    const bpms = [], sal = [];
    for (let bpm = tmin; bpm <= tmax + 1e-9; bpm += step) {
      const L = 60 * fps / bpm;
      // 拍レベル + 2拍・4拍の周期性 + 半拍の周期性
      let s = interp(r, L) + 0.5 * interp(r, 2 * L) + 0.25 * interp(r, 4 * L) + 0.25 * interp(r, L / 2);
      bpms.push(bpm); sal.push(s);
    }
    return { bpms, sal };
  }

  // 位相を含めた精密テンポ（DFTの倍音和）
  function combScore(e, fps, bpm, wantPhase) {
    const n = e.length;
    const f = bpm / 60 / fps; // cycles / frame
    let total = 0, ph = 0;
    for (let h = 1; h <= 4; h++) {
      const w = TAU * f * h;
      const cr = Math.cos(w), ci = -Math.sin(w);
      let pr = 1, pi = 0, sr = 0, si = 0;
      for (let i = 0; i < n; i++) {
        const v = e[i];
        if (v) { sr += v * pr; si += v * pi; }
        const nr = pr * cr - pi * ci; pi = pr * ci + pi * cr; pr = nr;
        if ((i & 1023) === 1023) { const m = Math.hypot(pr, pi); pr /= m; pi /= m; }
      }
      total += Math.hypot(sr, si) / h;
      if (h === 1 && wantPhase) ph = Math.atan2(si, sr);
    }
    return wantPhase ? { score: total, phase: ph } : total;
  }

  // 位相折り畳み: 周期 P(フレーム) で onset を折り畳み、bins 個の位相プロファイルを返す
  function foldProfile(e, P, bins) {
    const prof = new Float64Array(bins);
    for (let i = 0; i < e.length; i++) {
      const v = e[i]; if (!v) continue;
      const ph = (i / P) % 1;
      const x = ph * bins, b0 = Math.floor(x) % bins, fr = x - Math.floor(x);
      prof[b0] += v * (1 - fr); prof[(b0 + 1) % bins] += v * fr;
    }
    // 円環平滑化
    const out = new Float64Array(bins);
    for (let i = 0; i < bins; i++) out[i] = 0.25 * prof[(i - 1 + bins) % bins] + 0.5 * prof[i] + 0.25 * prof[(i + 1) % bins];
    return out;
  }
  // テンポ T の拍と裏拍の強さの比（低域オンセットで評価）: 1に近いほど 2T が拍らしい
  function subdivisionRatio(e, fps, T) {
    const P = 60 * fps / T, bins = 48;
    const prof = foldProfile(e, P, bins);
    let mean = 0; for (let i = 0; i < bins; i++) mean += prof[i]; mean /= bins;
    let best = -1, arg = 0;
    // 拍位相 = 位相 φ と φ+0.5 の両方を考慮しない純粋な最大
    for (let i = 0; i < bins; i++) if (prof[i] > best) { best = prof[i]; arg = i; }
    const peakAt = c => { let m = 0; for (let d = -2; d <= 2; d++) m = Math.max(m, prof[(c + d + bins) % bins]); return m; };
    const on = peakAt(arg) - mean * 0.5, off = peakAt((arg + bins / 2) % bins) - mean * 0.5;
    return on > 0 ? Math.max(0, off) / on : 0;
  }

  // バックビート判定: テンポ T で折り畳んだとき、スネアがキックの裏（位相+0.5）に来る度合い
  function backbeatRatio(eK, eS, fps, T) {
    const P = 60 * fps / T, bins = 32;
    const K = foldProfile(eK, P, bins), Sn = foldProfile(eS, P, bins);
    let kArg = 0; for (let i = 1; i < bins; i++) if (K[i] > K[kArg]) kArg = i;
    let kMean = 0; for (let i = 0; i < bins; i++) kMean += K[i]; kMean /= bins;
    if (K[kArg] < kMean * 1.4) return 1; // キックの周期性が弱い
    const at = (arr, c) => { let m = 0; for (let d = -1; d <= 1; d++) m = Math.max(m, arr[(c + d + bins) % bins]); return m; };
    const on = at(Sn, kArg), off = at(Sn, (kArg + bins / 2) % bins);
    return (off + 1e-9) / (on + 1e-9);
  }

  // opts.rate: 再生速度（2倍速なら 2）。音は rate 倍のテンポで届くので、探索範囲と事前分布も rate 倍にする
  function estimateTempo(fx, opts = {}) {
    const sc = opts.rate || 1, tMin = TEMPO_MIN * sc, tMax = TEMPO_MAX * sc, tStep = 0.5 * sc;
    const env = fx.onset.view();
    const envL = fx.onsetLow.view();
    const fps = fx.oFps;
    let from = 0;
    if (opts.maxSeconds) from = Math.max(0, env.length - Math.round(opts.maxSeconds * fps));
    const e = preprocessOnset(env.subarray(from));
    if (e.length < fps * 6) return null;
    const maxLag = Math.ceil(60 * fps / tMin * 4) + 2;
    const r = autocorr(e, Math.min(maxLag, e.length - 1));
    const { bpms, sal } = tempoSalience(r, fps, tMin, tMax, tStep);
    const weighted = sal.map((s, i) => {
      const z = Math.log2(bpms[i] / (TEMPO_PRIOR_CENTER * sc)) / TEMPO_PRIOR_SIGMA;
      return Math.max(0, s) * Math.exp(-0.5 * z * z);
    });
    const peaks = [];
    for (let i = 1; i < weighted.length - 1; i++) {
      if (weighted[i] >= weighted[i - 1] && weighted[i] > weighted[i + 1]) peaks.push({ bpm: bpms[i], w: weighted[i], raw: sal[i] });
    }
    if (!peaks.length) return null;
    peaks.sort((a, b) => b.w - a.w);
    const coarse = peaks[0].bpm;
    // 精密化（±3% を 0.05 → 0.005 刻みで探索）
    const refine = (center, span, step) => {
      let best = center, bs = -1;
      for (let b = center - span; b <= center + span + 1e-9; b += step) {
        const s = combScore(e, fps, b);
        if (s > bs) { bs = s; best = b; }
      }
      return { bpm: best, score: bs };
    };
    let rf = refine(coarse, coarse * 0.03, 0.05);
    rf = refine(rf.bpm, 0.06, 0.005);
    // オクターブ（倍・半分）の決定: 同族候補（×2^n）をスコアリング
    let eL = preprocessOnset(envL.subarray(from));
    let sumL = 0; for (let i = 0; i < envL.length; i++) sumL += envL[i];
    let sumF = 0; for (let i = 0; i < env.length; i++) sumF += env[i];
    if (sumL < sumF * 0.05) eL = e;
    let T0 = rf.bpm;
    while (T0 / 2 >= tMin) T0 /= 2;
    const fam = [];
    for (let t = T0; t <= tMax; t *= 2) {
      const L = 60 * fps / t;
      const S = interp(r, L) + 0.5 * interp(r, 2 * L) + 0.25 * interp(r, 4 * L) + 0.25 * interp(r, L / 2);
      fam.push({ T: t, S, rho: subdivisionRatio(eL, fps, t) });
    }
    // バックビート（スネアが T/2 の裏拍、T では表拍）なら T を支持
    const eK = preprocessOnset(fx.onsetKick.view().subarray(from));
    const eS = preprocessOnset(fx.onsetSnare.view().subarray(from));
    for (const x of fam) {
      x.bbHalf = backbeatRatio(eK, eS, fps, x.T / 2);
      x.bb = backbeatRatio(eK, eS, fps, x.T);
      x.backbeat = x.bbHalf >= CFG.bbMin && x.bb < CFG.bbMin;
    }
    for (let i = 0; i < fam.length; i++) {
      const x = fam[i];
      let scr = CFG.octA * Math.log(Math.max(1e-3, x.S)) - 0.5 * Math.pow(Math.log2(x.T / (CFG.octC * sc)) / CFG.octSig, 2);
      if (i > 0) scr += CFG.octK * (fam[i - 1].rho - CFG.octT);
      if (i + 1 < fam.length) scr -= CFG.octK * (x.rho - CFG.octT);
      if (x.backbeat) scr += CFG.bbBonus * Math.min(1, Math.log(x.bbHalf / CFG.bbMin) + 0.3);
      x.score = scr;
    }
    const famSorted = fam.slice().sort((p, q) => q.score - p.score);
    let T = famSorted[0].T;
    const famMargin = famSorted.length > 1 ? famSorted[0].score - famSorted[1].score : 9;
    const ratios = fam.map(x => ({ T: +x.T.toFixed(2), rho: +x.rho.toFixed(3), bbHalf: +x.bbHalf.toFixed(2), bb: +x.bb.toFixed(2), score: +x.score.toFixed(3) }));
    const scale = T / rf.bpm;
    let precise = rf.bpm * scale;
    let bpm = precise;
    const rounded = Math.round(bpm / sc) * sc; // 実テンポで整数になる値
    const sRound = combScore(e, fps, rounded / scale);
    const shortData = e.length / fps < 60; // 序盤は精度が出にくいので、整数に近ければ整数とみなす
    const isInteger = Math.abs(bpm - rounded) < (shortData ? 0.3 : 0.12) * sc || sRound >= rf.score * 0.985;
    if (isInteger && Math.abs(bpm - rounded) < 0.35 * sc * Math.max(1, scale)) bpm = rounded;
    // 拍の位相
    const { phase } = combScore(e, fps, bpm, true);
    const periodF = 60 * fps / bpm;
    let n0 = (-phase / TAU) * periodF; n0 = ((n0 % periodF) + periodF) % periodF;
    const firstBeatTime = fx.onsetTime.a[from + Math.min(e.length - 1, Math.round(n0))];
    // 確度
    const sorted = sal.slice().sort((a, b) => a - b);
    const median = sorted[Math.floor(sorted.length / 2)];
    const peakRaw = interpRaw(bpms, sal, coarse, tMin, tStep);
    const sharp = clamp01((peakRaw - median) / 0.35);
    let rival = 0;
    for (const p of peaks.slice(1)) {
      const ratio = p.bpm / coarse;
      const octave = [0.5, 2, 0.25, 4].some(x => Math.abs(ratio - x) < 0.03 * x);
      if (!octave) { rival = p.w / peaks[0].w; break; }
    }
    const seconds = e.length / fps;
    const dataFactor = Math.min(1, seconds / 30);
    const confidence = clamp01(sharp * (1 - 0.8 * rival) * (0.4 + 0.6 * dataFactor) * 1.25);
    return {
      bpm,
      bpmPrecise: precise,
      isInteger,
      half: bpm / 2,
      double: bpm * 2,
      confidence,
      octaveInfo: ratios,
      octaveAmbiguous: famMargin < 0.35,
      octaveAlt: famSorted.length > 1 ? bpm * famSorted[1].T / T : null,
      candidates: peaks.slice(0, 4).map(p => ({ bpm: p.bpm, weight: p.w / peaks[0].w })),
      beatPhaseTime: firstBeatTime,
      seconds,
    };
  }
  function interpRaw(bpms, sal, b, tmin = TEMPO_MIN, step = 0.5) { const i = Math.round((b - tmin) / step); return sal[Math.max(0, Math.min(sal.length - 1, i))]; }

  // ------------------------------------------------------------------
  // 拍の位置（クリック音を重ねるため）
  //  直近 seconds 秒のオンセットを、周期 periodSec で折り畳んで拍の位相を求める。
  //  timeOf(s): 22050Hz ストリーム上のサンプル位置 → 外部の時刻（秒）。null のフレームは使わない。
  //  戻り値の tau は「外部の時刻」で、拍は tau + k * periodSec にある。
  // ------------------------------------------------------------------
  function beatPhase(fx, periodSec, seconds, timeOf) {
    const env = fx.onset.view(), fps = fx.oFps;
    const from = Math.max(0, env.length - Math.round(seconds * fps));
    const e = preprocessOnset(env.subarray(from));
    const om = TAU / periodSec;
    let re = 0, im = 0, w = 0, used = 0;
    for (let j = 0; j < e.length; j++) {
      const t = timeOf((from + j) * O_HOP + O_N / 2);
      if (t == null) continue;
      used++;
      const v = e[j]; if (!v) continue;
      re += v * Math.cos(om * t); im += v * Math.sin(om * t); w += v;
    }
    if (w <= 0 || used < fps * 3) return null;
    return { tau: Math.atan2(im, re) / om, period: periodSec, strength: Math.hypot(re, im) / w, seconds: used / fps };
  }

  // ------------------------------------------------------------------
  // 2曲のキー差（原曲 vs カバー）
  // ------------------------------------------------------------------
  function keyShift(chromaA, chromaB) {
    let best = 0, bs = -Infinity;
    const scores = [];
    for (let k = 0; k < 12; k++) {
      const s = pearson(rotate(chromaA, k), chromaB);
      scores.push(s);
      if (s > bs) { bs = s; best = k; }
    }
    let shift = best > 6 ? best - 12 : best;
    const sortedS = scores.slice().sort((a, b) => b - a);
    return { shift, alt: shift > 0 ? shift - 12 : shift + 12, score: bs, margin: bs - sortedS[1] };
  }

  // ------------------------------------------------------------------
  // まとめて解析
  // ------------------------------------------------------------------
  function sigOf(k) { return k.mode === 'minor' ? (k.tonic + 3) % 12 : k.tonic; }

  // キー + 転調タイムライン（メインキーは最も長く続いた調）
  function analyzeKey(fx, opts = {}) {
    let key = estimateKey(fx);
    if (!key) return { key: null, timeline: null };
    // ライブ解析ではキーの表示がぱたぱた変わらないよう、前回のキーとの差が小さければ前回を維持
    // （調号が違うキーへの切り替えは妨げない。平行調どうしの行き来だけを抑える）
    if (opts.preferKey != null && opts.preferKey !== key.key.index && opts.preferKey === relativeIdx(key.key.index)) {
      const pi = opts.preferKey, ps = key.scores[pi];
      if (ps >= key.score - (CFG.keyHysteresis || 0.02)) {
        const kk = idxToKey(pi);
        const rel = key.scores[relativeIdx(pi)];
        key.key = keyInfo(kk.tonic, kk.mode); key.score = ps;
        key.modeConfidence = Math.min(key.modeConfidence, clamp01((ps - rel) / 0.12));
      }
    }
    let segs = opts.timeline === false ? null : keyTimeline(fx, { global: key });
    // 転調なし（1区間）のときは、区間の調をメインキーにそろえる
    if (segs && segs.length === 1) segs[0].sig = sigOf(key.key);
    if (segs && segs.length > 1) {
      const dur = new Float64Array(12);
      for (const sg of segs) dur[sg.sig] += sg.f1 - sg.f0;
      let dom = 0; for (let i = 1; i < 12; i++) if (dur[i] > dur[dom]) dom = i;
      if (dom !== sigOf(key.key)) {
        const ranges = segs.filter(sg => sg.sig === dom).map(sg => [sg.f0, sg.f1]);
        const k2 = estimateKey(fx, { ranges });
        if (k2) {
          // 調号は dom に固定し、長短だけ k2 のスコアで決める
          const sM = k2.scores[dom], sm = k2.scores[((dom + 9) % 12) + 12];
          if (sigOf(k2.key) !== dom) {
            const t = sm > sM ? (dom + 9) % 12 : dom, mo = sm > sM ? 'minor' : 'major';
            k2.key = keyInfo(t, mo);
          }
          key = k2;
        }
      }
    }
    const timeline = segs ? describeSegments(fx, segs, key) : null;
    return { key, timeline };
  }

  function analyze(fx, opts = {}) {
    const { key, timeline } = analyzeKey(fx, { timeline: opts.timeline, preferKey: opts.preferKey });
    const tempo = estimateTempo(fx, { maxSeconds: opts.tempoSeconds, rate: opts.rate });
    return { key, tempo, timeline, seconds: fx.voicedSec, duration: fx.duration };
  }

  // Float32 全体（既に22050Hz）を一括解析。onProgress(0..1)
  async function analyzeBuffer(samples, opts = {}) {
    const fx = new FeatureExtractor();
    const chunk = SR * 5;
    for (let i = 0; i < samples.length; i += chunk) {
      fx.push(samples.subarray(i, Math.min(samples.length, i + chunk)));
      if (opts.onProgress) { opts.onProgress(Math.min(1, (i + chunk) / samples.length) * 0.9); await new Promise(r => setTimeout(r, 0)); }
    }
    // 末尾をゼロ詰めして最後のフレームを処理
    fx.push(new Float32Array(C_N));
    const res = analyze(fx, opts);
    res.duration = samples.length / SR;
    if (opts.onProgress) opts.onProgress(1);
    res.fx = fx;
    return res;
  }


  // ------------------------------------------------------------------
  // ライブ解析（再生中の音を少しずつ投入して、随時結果を出す）
  // ------------------------------------------------------------------
  class LiveSession {
    constructor(inRate, playbackRate = 1) {
      this.inRate = inRate;
      this.rate = playbackRate || 1;
      this.rs = new Resampler(inRate);
      this.fx = new FeatureExtractor();
      this.sinceAnalyze = 0;
      this.result = null;
      this.analyses = 0;
      this.inputSamples = 0;
      this.tempoScale = null; // 実測した「再生位置の進み ÷ 取り込んだ秒数」。null なら再生速度をそのまま使う
    }
    get inputSeconds() { return this.inputSamples / this.inRate; }
    // chunk: 入力レートのモノラル, mediaTime: chunk 先頭の再生位置（秒）
    push(chunk, mediaTime) {
      const y = this.rs.process(chunk);
      if (y.length) this.fx.push(y, mediaTime);
      this.inputSamples += chunk.length;
      this.sinceAnalyze += chunk.length / this.inRate;
    }
    get seconds() { return this.fx.voicedSec; }
    get streamSeconds() { return this.fx.duration; }
    // 解析の間隔: 序盤は短く、あとは長め
    due() {
      const s = this.fx.duration;
      const every = s < 20 ? 1.5 : s < 90 ? 3 : 5;
      return s >= 4 && this.sinceAnalyze >= every;
    }
    analyze() {
      this.sinceAnalyze = 0;
      const scale = this.tempoScale || this.rate;
      const r = analyze(this.fx, { tempoSeconds: 150, rate: scale, preferKey: this.keyIdx });
      if (r.tempo && scale !== 1) {
        const k = 1 / scale;
        for (const f of ['bpm', 'bpmPrecise', 'half', 'double', 'octaveAlt']) if (r.tempo[f] != null) r.tempo[f] *= k;
        if (Math.abs(r.tempo.bpm - Math.round(r.tempo.bpm)) < 0.02) r.tempo.bpm = Math.round(r.tempo.bpm);
        r.tempo.candidates = r.tempo.candidates.map(c => ({ bpm: c.bpm * k, weight: c.weight }));
      }
      if (r.key) this.keyIdx = r.key.key.index;
      this.result = r;
      this.analyses++;
      return r;
    }
  }

  function _tempoDebug(fx) {
    const fps = fx.oFps;
    const e = preprocessOnset(fx.onset.view());
    const lowSel = (maxBand) => {
      // 帯域別オンセットを持たないので low/full のみ。mid は low と full の平均で近似
      return null;
    };
    void lowSel;
    const eL = preprocessOnset(fx.onsetLow.view());
    const r = autocorr(e, Math.ceil(60 * fps / TEMPO_MIN * 4) + 2);
    const t = estimateTempo(fx);
    let T = t.bpmPrecise; while (T / 2 >= TEMPO_MIN) T /= 2;
    const out = [];
    for (; T <= TEMPO_MAX; T *= 2) {
      const L = 60 * fps / T;
      const S = interp(r, L) + 0.5 * interp(r, 2 * L) + 0.25 * interp(r, 4 * L) + 0.25 * interp(r, L / 2);
      const eM = new Float32Array(e.length); for (let i = 0; i < e.length; i++) eM[i] = 0.5 * (e[i] + eL[i]);
      out.push({ T, S, r: interp(r, L), rhoL: subdivisionRatio(eL, fps, T), rhoM: subdivisionRatio(eM, fps, T), rhoF: subdivisionRatio(e, fps, T) });
    }
    return out;
  }

  return {
    _tempoDebug,
    SR, FeatureExtractor, Resampler, LiveSession, beatPhase, estimateKey, estimateTempo, keyTimeline, analyzeKey, keyShift, analyze, analyzeBuffer,
    keyInfo, keyLabel, NOTE_NAMES, PROFILES,
    CFG,
    _setTempoPrior(c, s) { TEMPO_PRIOR_CENTER = c; TEMPO_PRIOR_SIGMA = s; },
  };
});
