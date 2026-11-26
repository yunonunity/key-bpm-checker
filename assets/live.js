/* 歌ってみた キー＆BPMチェッカー — タブ共有でのライブ解析（サイト版）
 * Chrome / Edge の「タブを共有」で受け取った音を、そのまま少しずつ解析する。
 * 拡張機能版と違って動画の再生位置は分からないので、時間はすべて「解析を始めてから」の秒数。
 */
(function (root) {
  'use strict';
  const E = root.KBEngine;

  // タブ共有で受け取る音は、実際に聞こえている音より遅れて届く（実測で約0.1〜0.15秒）。その分早めに鳴らす
  const CLICK_BASE_OFFSET = -0.13;

  const L = {
    active: false, label: '', session: null, result: null,
    clickOn: false, clickOffsetMs: 0, factor: 1,
    lastAudio: 0, startedAt: 0, filled: 0,
  };
  let cb = {}, ctx = null, proc = null, src = null, fx = null, stream = null, timer = null, statusTimer = null;
  let queue = [], drainScheduled = false, lastPt = null, lastDur = 0;
  let cinMap = [], beat = null, lastClickAt = 0;
  const mc = new MessageChannel();
  mc.port1.onmessage = () => { drainScheduled = false; drain(); };

  function supported() {
    return !!(navigator.mediaDevices && navigator.mediaDevices.getDisplayMedia) && !/Android|iPhone|iPad|iPod/i.test(navigator.userAgent);
  }

  async function start(callbacks) {
    if (L.active) stop('restart');
    cb = callbacks || {};
    if (!supported()) throw new Error('unsupported');
    const s = await navigator.mediaDevices.getDisplayMedia({
      // 映像は使わないので、負荷が小さくなるよう小さく・少なく（共有中の表示を残すため映像自体は止めない）
      video: { frameRate: { ideal: 1, max: 5 }, width: { ideal: 320 }, height: { ideal: 180 } },
      audio: { echoCancellation: false, noiseSuppression: false, autoGainControl: false, suppressLocalAudioPlayback: false },
      systemAudio: 'include', selfBrowserSurface: 'exclude', surfaceSwitching: 'include', preferCurrentTab: false,
    });
    const at = s.getAudioTracks()[0], vt = s.getVideoTracks()[0];
    if (!at) { s.getTracks().forEach(t => t.stop()); throw new Error('noaudio'); }
    L.label = vt && vt.label && !/:\/\/|^(screen|window):/i.test(vt.label) ? vt.label : '';
    stream = s;
    const AC = root.AudioContext || root.webkitAudioContext;
    ctx = new AC({ latencyHint: 'playback' });
    try { await ctx.resume(); } catch (e) { /* クリック後なので通常は動く */ }
    proc = ctx.createScriptProcessor(8192, 2, 1);
    const mute = ctx.createGain(); mute.gain.value = 0; proc.connect(mute); mute.connect(ctx.destination);
    fx = ctx.createGain(); fx.gain.value = 0.9; fx.connect(ctx.destination);
    src = ctx.createMediaStreamSource(new MediaStream([at]));
    src.connect(proc);
    proc.onaudioprocess = onAudio;
    at.addEventListener('ended', () => stop('ended'));
    if (vt) vt.addEventListener('ended', () => stop('ended'));
    resetSession();
    L.active = true; L.startedAt = performance.now(); L.lastAudio = 0;
    timer = setInterval(clickTick, 25);
    statusTimer = setInterval(emitStatus, 500);
    emitStatus();
  }

  function resetSession() {
    L.session = ctx ? new E.LiveSession(ctx.sampleRate, 1) : null;
    L.result = null; L.filled = 0; queue = []; lastPt = null; cinMap = []; beat = null; lastClickAt = 0; segs = []; seg = null; L.clockDev = null;
    L.startedAt = performance.now();
  }

  function reset() { if (L.active) { resetSession(); if (cb.onResult) cb.onResult(null); emitStatus(); } }

  function stop(reason) {
    if (!L.active && !stream) return;
    L.active = false;
    if (timer) { clearInterval(timer); timer = null; }
    if (statusTimer) { clearInterval(statusTimer); statusTimer = null; }
    try { if (src) src.disconnect(); } catch (e) { /* noop */ }
    if (stream) stream.getTracks().forEach(t => { try { t.stop(); } catch (e) { /* noop */ } });
    stream = null; src = null; proc = null;
    if (ctx) { const c = ctx; ctx = null; c.close().catch(() => {}); }
    if (cb.onEnd) cb.onEnd(reason || 'stop');
  }

  function onAudio(e) {
    if (!L.active) return;
    const ib = e.inputBuffer, n = ib.length, a = ib.getChannelData(0);
    let mono;
    if (ib.numberOfChannels > 1) { const b = ib.getChannelData(1); mono = new Float32Array(n); for (let i = 0; i < n; i++) mono[i] = 0.5 * (a[i] + b[i]); }
    else mono = Float32Array.from(a);
    // 呼び出しの遅れを差し引いた「この塊が再生される壁時計の時刻」（取り込み速度の測定用）
    const wall = performance.now() / 1000 + (e.playbackTime - ctx.currentTime);
    queue.push({ mono, rate: ib.sampleRate, pt: e.playbackTime, dur: n / ib.sampleRate, wall });
    if (!drainScheduled) { drainScheduled = true; mc.port2.postMessage(0); }
  }

  function drain() {
    const ss = L.session;
    if (!L.active || !ss) { queue = []; return; }
    while (queue.length) {
      const c = queue.shift();
      let e2 = 0;
      for (let i = 0; i < c.mono.length; i += 4) e2 += c.mono[i] * c.mono[i];
      const loud = Math.sqrt(e2 / (c.mono.length / 4)) > 2e-4;
      if (loud) L.lastAudio = performance.now();
      // 無音のあいだは解析に入れない（曲の切れ目や一時停止）。つながりも切る
      if (!loud && !ss.result) { lastPt = null; seg = null; continue; }
      // コールバックが捨てられて抜けた分は無音で埋めて、時間の流れを保つ
      if (lastPt != null) {
        const gap = c.pt - (lastPt + lastDur);
        if (gap > 0.5 * c.dur && gap < 3) { ss.push(new Float32Array(Math.round(gap * c.rate))); L.filled += gap; }
      }
      lastPt = c.pt; lastDur = c.dur;
      clockAdd(ss.inputSeconds, c.wall);
      cinMap.push({ s: ss.fx.total, t: c.pt - 2 * c.dur }); // ScriptProcessor は入力を2バッファ分遅れて渡す
      const keepFrom = ss.fx.total - E.SR * 20;
      while (cinMap.length > 2 && cinMap[1].s < keepFrom) cinMap.shift();
      ss.push(c.mono);
      ss.tempoScale = clockScale();
    }
    if (ss.due()) {
      L.result = ss.analyze();
      if (cb.onResult) cb.onResult(L.result);
    }
    updateBeat();
  }

  // 取り込んだ音の長さと、実際に経った時間の比を回帰で求める（取りこぼしや余分な補間があると 1 からずれる）
  let segs = [], seg = null;
  function clockAdd(x, y) {
    if (!seg || Math.abs(y - (seg.lastY + (x - seg.lastX))) > 0.5) {
      seg = { n: 0, sx: 0, sy: 0, sxx: 0, sxy: 0, x0: x, y0: y, lastX: x, lastY: y };
      segs.push(seg); if (segs.length > 40) segs.shift();
    }
    const dx = x - seg.x0, dy = y - seg.y0;
    seg.n++; seg.sx += dx; seg.sy += dy; seg.sxx += dx * dx; seg.sxy += dx * dy; seg.lastX = x; seg.lastY = y;
  }
  function clockScale() {
    let num = 0, den = 0, span = 0;
    for (const g of segs) { if (g.n < 20) continue; num += g.sxy - g.sx * g.sy / g.n; den += g.sxx - g.sx * g.sx / g.n; span += g.lastX - g.x0; }
    if (den <= 0 || span < 20) return null;
    const slope = num / den; L.clockDev = slope - 1;
    return Math.abs(slope - 1) < 0.0015 || Math.abs(slope - 1) > 0.06 ? null : slope;
  }

  function emitStatus() {
    if (!cb.onStatus || !L.active) return;
    const ss = L.session, secs = ss ? ss.streamSeconds : 0, now = performance.now();
    const quiet = now - Math.max(L.lastAudio, L.startedAt) > 4000;
    let text, warn = false;
    if (quiet && secs < 1) { text = '音が届いていません。共有したタブで曲を再生してください（共有のときに「タブの音声も共有する」がオフだと解析できません）'; warn = true; }
    else if (quiet) text = '音が止まっています（解析済み ' + fmtTime(secs) + '）。別の曲にしたら「最初からやり直す」を押してください';
    else text = (secs < 40 ? '解析中… ' : '解析中 ') + fmtTime(secs) + (secs < 40 ? '（40秒ほどで安定）' : '・結果は安定しています');
    cb.onStatus(text, warn);
  }
  function fmtTime(t) { const m = Math.floor(t / 60), s = Math.floor(t % 60); return m + ':' + String(s).padStart(2, '0'); }

  // ---- 拍とクリック ----
  function timeOf(smp) {
    const m = cinMap;
    if (!m.length || smp < m[0].s) return null;
    let lo = 0, hi = m.length - 1;
    while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (m[mid].s <= smp) lo = mid; else hi = mid - 1; }
    return m[lo].t + (smp - m[lo].s) / E.SR;
  }
  function updateBeat() {
    const t = L.result && L.result.tempo, ss = L.session;
    if (!t || !ss) { beat = null; return; }
    const bp = E.beatPhase(ss.fx, 60 / (t.bpm * L.factor), 10, timeOf);
    beat = bp && bp.strength > 0.05 ? bp : null;
  }
  function clickTick() {
    if (!L.active || !ctx || !beat) { L.beatLit = false; return; }
    const now = ctx.currentTime, off = CLICK_BASE_OFFSET + L.clickOffsetMs / 1000;
    const heard = now - ((ctx.baseLatency || 0) + (ctx.outputLatency || 0));
    const ph = (((heard - off - beat.tau) / beat.period) % 1 + 1) % 1;
    L.beatLit = ph < Math.min(0.25, 0.09 / beat.period) && performance.now() - L.lastAudio < 1500;
    if (!L.clickOn || performance.now() - L.lastAudio > 1500) { lastClickAt = 0; return; }
    const ahead = now + (document.hidden ? 1.0 : 0.25);
    let k = Math.ceil((Math.max(now + 0.005, lastClickAt + beat.period * 0.6) - off - beat.tau) / beat.period);
    for (let g = 0; g < 16; g++, k++) {
      const when = beat.tau + k * beat.period + off;
      if (when > ahead) break;
      click(when); lastClickAt = when;
    }
  }
  function click(when) {
    const o = ctx.createOscillator(), g = ctx.createGain();
    o.type = 'square'; o.frequency.value = 1760;
    g.gain.setValueAtTime(0.0001, when); g.gain.exponentialRampToValueAtTime(0.25, when + 0.002); g.gain.exponentialRampToValueAtTime(0.0001, when + 0.045);
    o.connect(g); g.connect(fx); o.start(when); o.stop(when + 0.06);
  }

  L.supported = supported;
  L.start = start; L.stop = stop; L.reset = reset;
  L.setClick = on => { L.clickOn = !!on; lastClickAt = 0; };
  L.setFactor = f => { L.factor = f; lastClickAt = 0; updateBeat(); };
  L.nudge = ms => { L.clickOffsetMs = Math.max(-300, Math.min(300, L.clickOffsetMs + ms)); lastClickAt = 0; return L.clickOffsetMs; };
  L.debugClock = () => ({ dev: L.clockDev, scale: L.session && L.session.tempoScale, filled: L.filled });
  L.debugBeat = () => (beat && ctx ? { tau: beat.tau, period: beat.period, now: ctx.currentTime, lat: (ctx.baseLatency || 0) + (ctx.outputLatency || 0), off: CLICK_BASE_OFFSET + L.clickOffsetMs / 1000 } : null);
  root.KBLive = L;
})(typeof self !== 'undefined' ? self : this);
