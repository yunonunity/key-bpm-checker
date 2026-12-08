/* 歌ってみた キー＆BPMチェッカー — ファイル解析ページ */
(function () {
  'use strict';
  const E = window.KBEngine;
  const $ = id => document.getElementById(id);

  const SOLFA = ['ド', '', 'レ', '', 'ミ', 'ファ', '', 'ソ', '', 'ラ', '', 'シ'];
  const PC_NAMES = ['C', 'C♯', 'D', 'E♭', 'E', 'F', 'F♯', 'G', 'A♭', 'A', 'B♭', 'B'];
  const FLAT_NAMES = ['C', 'D♭', 'D', 'E♭', 'E', 'F', 'G♭', 'G', 'A♭', 'A', 'B♭', 'B'];
  const SHARP_NAMES = ['C', 'C♯', 'D', 'D♯', 'E', 'F', 'F♯', 'G', 'G♯', 'A', 'A♯', 'B'];

  const store = {
    get(k, d) { try { const v = localStorage.getItem(k); return v ? JSON.parse(v) : d; } catch (e) { return d; } },
    set(k, v) { try { localStorage.setItem(k, JSON.stringify(v)); } catch (e) { /* 保存できない環境 */ } },
    del(k) { try { localStorage.removeItem(k); } catch (e) { /* noop */ } },
  };

  const state = {
    name: '', isDemo: true, buffer: null, mono: null, result: null,
    bpmFactor: 1, envelope: null, analyzeMs: 0, isLive: false,
  };
  const LIVE = window.KBLive || null;
  const IS_EXT = location.protocol === 'chrome-extension:' || location.protocol === 'moz-extension:';
  let inFrame = false; try { inFrame = window.top !== window; } catch (e) { inFrame = true; }
  const CAN_LIVE = !!(LIVE && LIVE.supported()) && !IS_EXT && !inFrame;

  // ------------------------------------------------------------------
  // 表示用ヘルパ
  // ------------------------------------------------------------------
  function fmtTime(t) {
    if (!isFinite(t) || t < 0) t = 0;
    const m = Math.floor(t / 60), s = Math.floor(t % 60);
    return m + ':' + String(s).padStart(2, '0');
  }
  function fmtBpm(b) {
    if (b == null || !isFinite(b)) return '—';
    const r = Math.round(b);
    return Math.abs(b - r) < 0.05 ? String(r) : b.toFixed(1);
  }
  function level(c) { return c >= 0.6 ? 3 : c >= 0.3 ? 2 : 1; }
  const LEVEL_TEXT = { 1: '低', 2: '中', 3: '高' };
  function shiftLabel(n) { return n === 0 ? '±0' : (n > 0 ? '+' + n : '−' + (-n)); }
  // ♯・♭ を小さめの記号用フォントで表示する（表示用フォントに記号がなく、間延びするため）
  function setKeyText(el, text) {
    el.replaceChildren();
    String(text).split(/([♯♭])/).forEach(part => {
      if (!part) return;
      if (part === '♯' || part === '♭') { const sp = document.createElement('span'); sp.className = 'acc'; sp.textContent = part; el.appendChild(sp); }
      else el.appendChild(document.createTextNode(part));
    });
  }
  function keyFromIndex(idx) { return idx < 12 ? E.keyInfo(idx, 'major') : E.keyInfo(idx - 12, 'minor'); }
  function transposeKey(k, n) { return E.keyInfo(k.tonic + n, k.mode); }
  // キーの色：調号の主音（平行調は長調側）×30度。半音上がるごとに色相が30度進む
  const pcOf = t => ((t % 12) + 12) % 12;
  const sigPc = ki => pcOf(ki.mode === 'minor' ? ki.tonic + 3 : ki.tonic);
  const keyHue = ki => (sigPc(ki) * 30 + 25) % 360;
  const NAME_PC = { C: 0, D: 2, E: 4, F: 5, G: 7, A: 9, B: 11 };
  function hueFromName(name) {
    const m = /^([A-G])([♯♭#b]?)(m?)$/.exec(String(name || '').trim()); if (!m) return null;
    return keyHue({ tonic: NAME_PC[m[1]] + (m[2] === '♯' || m[2] === '#' ? 1 : m[2] ? -1 : 0), mode: m[3] ? 'minor' : 'major' });
  }
  function setKeyColor(ki) {
    const root = document.documentElement;
    root.classList.toggle('has-key', !!ki);
    if (ki) root.style.setProperty('--kh', String(keyHue(ki))); else root.style.removeProperty('--kh');
    const pc = ki ? sigPc(ki) : -1;
    document.querySelectorAll('#keyband li').forEach(li => li.classList.toggle('on', +li.dataset.pc === pc));
    document.querySelectorAll('#brandMark i').forEach((el, i) => el.classList.toggle('on', i === pc));
  }
  function keyColor(h) {
    const cs = getComputedStyle(document.documentElement);
    return 'oklch(' + cs.getPropertyValue('--kl').trim() + ' ' + cs.getPropertyValue('--kch').trim() + ' ' + h + ')';
  }
  function effectiveBpm() { const t = state.result && state.result.tempo; return t ? t.bpm * state.bpmFactor : null; }

  // ------------------------------------------------------------------
  // 読み込みと解析
  // ------------------------------------------------------------------
  const drop = $('drop');
  function setBusy(on, text, frac) {
    drop.querySelector('.drop-idle').hidden = on;
    drop.querySelector('.drop-busy').hidden = !on;
    if (text) $('busyText').textContent = text;
    if (frac != null) $('busyBar').style.width = Math.round(frac * 100) + '%';
  }
  function showError(msg) { const el = $('dropError'); el.textContent = msg; el.hidden = !msg; }

  async function decodeToBuffers(arrayBuffer) {
    const dec = new OfflineAudioContext(1, 1, 44100);
    const buffer = await dec.decodeAudioData(arrayBuffer);
    const len = Math.max(1, Math.ceil(buffer.duration * E.SR));
    const off = new OfflineAudioContext(1, len, E.SR);
    const src = off.createBufferSource();
    src.buffer = buffer; src.connect(off.destination); src.start();
    const rendered = await off.startRendering();
    return { buffer, mono: rendered.getChannelData(0) };
  }

  async function analyzeMono(mono, onProgress) {
    const t0 = performance.now();
    const res = await E.analyzeBuffer(mono, { onProgress });
    state.analyzeMs = performance.now() - t0;
    delete res.fx;
    return res;
  }

  async function handleFile(file) {
    if (!file) return;
    showError('');
    if (state.isLive && LIVE) LIVE.stop('file');
    stopPlayback();
    setBusy(true, '「' + file.name + '」を読み込み中…', 0.02);
    try {
      const ab = await file.arrayBuffer();
      let decoded;
      try { decoded = await decodeToBuffers(ab); }
      catch (e) { throw new Error('decode'); }
      if (decoded.buffer.duration < 8) throw new Error('short');
      setBusy(true, '解析中…', 0.05);
      const res = await analyzeMono(decoded.mono, f => setBusy(true, '解析中… ' + Math.round(f * 100) + '%', 0.05 + f * 0.95));
      if (!res.key && !res.tempo) throw new Error('silent');
      Object.assign(state, { name: file.name.replace(/\.[^.]+$/, ''), isDemo: false, isLive: false, buffer: decoded.buffer, mono: decoded.mono, result: res, bpmFactor: 1 });
      state.envelope = buildEnvelope(decoded.mono);
      addHistory();
      render();
      $('unit').scrollIntoView({ behavior: matchMedia('(prefers-reduced-motion: reduce)').matches ? 'auto' : 'smooth', block: 'start' });
    } catch (e) {
      const m = String(e && e.message);
      showError(m === 'decode' ? 'このファイルは読み込めませんでした。mp3・m4a・wav などの音声ファイルか、音声付きの動画ファイルを選んでください。'
        : m === 'short' ? '音声が短すぎます。8秒以上の音源を選んでください（30秒以上あると精度が上がります）。'
        : m === 'silent' ? '音が入っていないか、小さすぎて解析できませんでした。'
        : '解析中にエラーが起きました: ' + m);
    } finally {
      setBusy(false);
      $('file').value = '';
    }
  }

  $('file').addEventListener('change', e => handleFile(e.target.files[0]));
  ['dragenter', 'dragover'].forEach(t => document.addEventListener(t, e => { e.preventDefault(); drop.classList.add('over'); }));
  ['dragleave', 'drop'].forEach(t => document.addEventListener(t, e => {
    if (t === 'dragleave' && e.relatedTarget) return;
    e.preventDefault(); drop.classList.remove('over');
  }));
  document.addEventListener('drop', e => { const f = e.dataTransfer && e.dataTransfer.files[0]; if (f) handleFile(f); });

  // ------------------------------------------------------------------
  // 描画
  // ------------------------------------------------------------------
  function render() {
    const r = state.result;
    const k = r && r.key, t = r && r.tempo;
    $('srcName').textContent = state.isDemo ? 'サンプル音源（デモ用に合成した曲）' : state.name;
    $('srcChip').hidden = !state.isDemo && !state.isLive;
    $('srcChip').textContent = state.isLive ? 'ライブ' : 'サンプル';
    $('srcMeta').textContent = state.isLive ? (LIVE.session ? '解析 ' + fmtTime(LIVE.session.streamSeconds) : '')
      : (state.buffer ? '長さ ' + fmtTime(state.buffer.duration) : '') + (state.analyzeMs ? '　解析 ' + (state.analyzeMs / 1000).toFixed(1) + '秒' : '');
    $('transport').hidden = state.isLive;
    $('liveNudge').hidden = !(state.isLive && $('clickToggle').checked);
    $('lcd').classList.toggle('pending', !r);

    setKeyColor(k ? k.key : null);
    // キー
    if (k) {
      const ki = k.key;
      setKeyText($('keyName'), ki.name);
      $('keySub').textContent = ki.jaName + '　' + ki.signature + (ki.altName ? '　' + ki.altName + ' とも表記' : '');
      const lv = level(k.confidence * (0.5 + 0.5 * Math.min(1, k.modeConfidence + 0.4)));
      $('keyMeter').dataset.level = lv; $('keyConfText').textContent = LEVEL_TEXT[lv];
      const notes = [];
      if (k.modeConfidence < 0.5) notes.push('平行調の ' + ki.relative + ' かもしれません。調号が同じなので、歌うキーとしては同じです。');
      if (k.confidence < 0.5) {
        const alt = k.ranking.find(x => x.index !== ki.index && x.name !== ki.relative);
        if (alt) notes.push('次の候補は ' + alt.name + ' です（下の「キーを変えて歌う場合」で主和音を鳴らして聴き比べられます）。');
      }
      if (Math.abs(k.tuning) >= 15) {
        const a = 440 * Math.pow(2, k.tuning / 1200);
        notes.push('チューニングが標準から ' + (k.tuning > 0 ? '+' : '−') + Math.abs(Math.round(k.tuning)) + ' セントずれています（A＝' + a.toFixed(1) + 'Hz）。');
      }
      $('keyNote').textContent = notes.join(' ');
    } else {
      $('keyName').textContent = '—'; $('keySub').textContent = state.isLive ? '音を集めています…' : '判定できませんでした';
      $('keyMeter').dataset.level = 0; $('keyConfText').textContent = ''; $('keyNote').textContent = '';
    }

    // BPM
    renderBpm();

    renderKeyboard(k);
    renderTranspose(k);
    renderMods(r);
    renderCompare();
    renderHistory();
    $('playBtn').disabled = !state.buffer;
    $('timeDur').textContent = fmtTime(state.buffer ? state.buffer.duration : 0);
    drawWave();
  }

  function renderBpm() {
    const t = state.result && state.result.tempo;
    if (!t) {
      $('bpmVal').textContent = '—'; $('bpmSub').textContent = state.isLive ? 'リズムを数えています…' : 'リズムを検出できませんでした';
      $('bpmMeter').dataset.level = 0; $('bpmConfText').textContent = ''; $('bpmNote').textContent = '';
      ['bpmHalf', 'bpmDouble'].forEach(id => { $(id).disabled = true; });
      return;
    }
    ['bpmHalf', 'bpmDouble'].forEach(id => { $(id).disabled = false; });
    const b = effectiveBpm();
    $('bpmVal').textContent = fmtBpm(b);
    $('bpmSub').textContent = state.bpmFactor === 1
      ? (t.isInteger ? '半分 ' + fmtBpm(b / 2) + '　倍 ' + fmtBpm(b * 2) : '小数まで ' + (t.bpmPrecise * state.bpmFactor).toFixed(2))
      : '手動で ' + (state.bpmFactor > 1 ? '×' + state.bpmFactor : '÷' + (1 / state.bpmFactor)) + '（自動判定は ' + fmtBpm(t.bpm) + '）';
    const lv = level(t.confidence);
    $('bpmMeter').dataset.level = lv; $('bpmConfText').textContent = LEVEL_TEXT[lv];
    $('bpmReset').hidden = state.bpmFactor === 1;
    const notes = [];
    if (state.bpmFactor === 1 && t.octaveAmbiguous && t.octaveAlt) {
      notes.push((t.octaveAlt > t.bpm ? '倍の ' : '半分の ') + fmtBpm(t.octaveAlt) + ' と数える場合もあります。クリック音を重ねて確かめてください。');
    }
    if (t.confidence < 0.3) notes.push('リズムがはっきりしないため参考値です。');
    $('bpmNote').textContent = notes.join(' ');
  }

  function svgEl(tag, attrs, text) {
    const el = document.createElementNS('http://www.w3.org/2000/svg', tag);
    for (const a in attrs) el.setAttribute(a, attrs[a]);
    if (text != null) el.textContent = text;
    return el;
  }
  const WHITE_PCS = [0, 2, 4, 5, 7, 9, 11];
  const BLACK_POS = { 1: 1, 3: 2, 6: 4, 8: 5, 10: 6 }; // 黒鍵 pc → 白鍵境界の番号
  function pcCenterX(pc) { const wi = WHITE_PCS.indexOf(pc); return wi >= 0 ? wi * 100 + 50 : BLACK_POS[pc] * 100; }

  function renderKeyboard(k) {
    const svg = $('keyboard');
    svg.setAttribute('viewBox', '0 0 700 190');
    svg.replaceChildren();
    const chroma = k ? k.chroma : new Array(12).fill(0);
    const scale = k ? new Set(k.key.scale) : new Set();
    const tonic = k ? k.key.tonic : -1;
    WHITE_PCS.forEach((pc, i) => {
      svg.appendChild(svgEl('rect', { x: i * 100 + 1, y: 1, width: 98, height: 127, rx: 6, class: 'kb-white' }));
      const h = Math.max(0, chroma[pc]) * 90;
      if (h > 0.5) svg.appendChild(svgEl('rect', { x: i * 100 + 30, y: 124 - h, width: 40, height: h, rx: 3, class: 'kb-bar' }));
    });
    Object.keys(BLACK_POS).forEach(pcs => {
      const pc = +pcs, x = BLACK_POS[pc] * 100;
      svg.appendChild(svgEl('rect', { x: x - 30, y: 1, width: 60, height: 80, rx: 4, class: 'kb-black' }));
      const h = Math.max(0, chroma[pc]) * 64;
      if (h > 0.5) svg.appendChild(svgEl('rect', { x: x - 17, y: 76 - h, width: 34, height: h, rx: 3, class: 'kb-bar on-black' }));
    });
    for (let pc = 0; pc < 12; pc++) {
      const x = pcCenterX(pc), isBlack = !WHITE_PCS.includes(pc);
      if (scale.has(pc)) svg.appendChild(svgEl('circle', { cx: x, cy: 143, r: 5, class: 'kb-dot' }));
      if (pc === tonic) svg.appendChild(svgEl('circle', { cx: x, cy: 143, r: 10, class: 'kb-tonic' }));
      const useFlat = k && k.key.signature.startsWith('♭');
      const label = !isBlack ? PC_NAMES[pc] : !k ? PC_NAMES[pc] : (useFlat ? FLAT_NAMES[pc] : SHARP_NAMES[pc]);
      svg.appendChild(svgEl('text', { x, y: 168, class: 'kb-name' + (isBlack ? ' small' : '') }, label));
      if (!isBlack) svg.appendChild(svgEl('text', { x, y: 186, class: 'kb-solfa' }, SOLFA[pc]));
    }
  }

  function renderTranspose(k) {
    const box = $('transpose');
    // 解析中に何度も描き直すと押したボタンが消えてクリックが届かないので、キーが変わったときだけ作り直す
    const memo = k ? k.key.name + (keyTuneRatio()).toFixed(4) : '';
    if (box.dataset.memo === memo) return;
    box.dataset.memo = memo;
    box.replaceChildren();
    if (!k) return;
    for (let n = -5; n <= 5; n++) {
      const kk = transposeKey(k.key, n);
      const b = document.createElement('button');
      b.type = 'button'; b.className = 'tp kc' + (n === 0 ? ' zero' : ''); b.style.setProperty('--kh', String(keyHue(kk)));
      b.setAttribute('aria-label', (n === 0 ? '原曲キー ' : shiftLabel(n) + ' ') + kk.name + ' の主和音を鳴らす');
      b.innerHTML = '<span class="off"></span><span class="kn"></span>';
      b.querySelector('.off').textContent = n === 0 ? '原曲' : shiftLabel(n);
      setKeyText(b.querySelector('.kn'), kk.name);
      b.addEventListener('click', () => playChord(kk));
      box.appendChild(b);
    }
  }

  function renderMods(r) {
    const tl = r && r.timeline;
    const has = tl && tl.length > 1;
    $('modBlock').hidden = !has;
    const ol = $('modList'); ol.replaceChildren();
    if (!has) return;
    tl.forEach((s, i) => {
      const li = document.createElement('li');
      li.className = 'kc' + (s.shift || s.parallel ? ' shifted' : ''); li.style.setProperty('--kh', String(keyHue(s.key)));
      li.innerHTML = '<span class="t"></span><span class="k"></span><span class="d"></span>';
      li.querySelector('.t').textContent = (state.isLive ? '開始' : '') + fmtTime(s.start) + '〜';
      setKeyText(li.querySelector('.k'), s.key.name);
      li.querySelector('.d').textContent = s.shift ? '転調 ' + shiftLabel(s.shift) + (i === tl.length - 1 && s.shift > 0 ? '（ラスサビ転調の可能性）' : '')
        : s.parallel ? '同主調へ転調（主音は同じ）' : 'メインのキー';
      ol.appendChild(li);
    });
  }

  // ------------------------------------------------------------------
  // 原曲との比較・履歴・コピー
  // ------------------------------------------------------------------
  function currentSummary() {
    const r = state.result; if (!r || !r.key) return null;
    return { name: state.isDemo ? 'サンプル音源' : state.name, key: { tonic: r.key.key.tonic, mode: r.key.key.mode, name: r.key.key.name }, bpm: effectiveBpm(), chroma: r.key.chromaRaw, at: Date.now() };
  }
  function renderCompare() {
    const ref = store.get('kbpm.ref', null);
    const cur = currentSummary();
    $('clearRefBtn').hidden = !ref;
    $('setRefBtn').disabled = !cur;
    const out = $('compareOut');
    if (!ref || !cur || (ref.name === cur.name && ref.key.name === cur.key.name)) {
      out.hidden = true;
      $('compareHelp').textContent = ref ? '原曲「' + ref.name + '」（' + ref.key.name + '）を登録済みです。歌ってみたの音源を読み込むと、キーの差を表示します。'
        : '原曲を解析して「この曲を原曲として登録」を押してから歌ってみたの音源を解析すると、何キー上げ・下げしているかを表示します。';
      return;
    }
    const ks = E.keyShift(ref.chroma, cur.chroma);
    const expected = E.keyInfo(ref.key.tonic + ks.shift, ref.key.mode);
    const curSig = cur.key.mode === 'minor' ? (cur.key.tonic + 3) % 12 : cur.key.tonic;
    const expSig = expected.mode === 'minor' ? (expected.tonic + 3) % 12 : expected.tonic;
    const consistent = curSig === expSig;
    const s = ks.shift;
    const cap = s === 0 ? '原曲キーと同じ' : Math.abs(s) === 6 ? '6つ上げ（または下げ）' : (s > 0 ? s + 'つ上げ' : (-s) + 'つ下げ');
    let tempo = '';
    if (ref.bpm && cur.bpm) {
      const ratio = cur.bpm / ref.bpm;
      tempo = Math.abs(ratio - 1) < 0.02 ? 'テンポは原曲と同じです。' : [2, 0.5].some(x => Math.abs(ratio - x) < 0.03) ? 'BPMは倍・半分の関係で、実際のテンポは同じと思われます。' : 'テンポが原曲と違います（' + fmtBpm(ref.bpm) + ' → ' + fmtBpm(cur.bpm) + '）。';
    }
    out.hidden = false;
    const refKi = consistent ? E.keyInfo(cur.key.tonic - s, cur.key.mode) : E.keyInfo(ref.key.tonic, ref.key.mode);
    const curKi = consistent ? E.keyInfo(cur.key.tonic, cur.key.mode) : expected;
    const refHue = keyHue(refKi), curHue = keyHue(curKi);
    let steps = '';
    for (let n = -6; n <= 6; n++) {
      const between = s !== 0 && n !== 0 && n !== s && Math.sign(n) === Math.sign(s) && Math.abs(n) < Math.abs(s);
      steps += '<i class="st kc' + (n === 0 ? ' zero' : '') + (n === s && s !== 0 ? ' cur' : '') + (between ? ' path' : '') + '" style="--kh:' + ((refHue + n * 30 + 720) % 360) + '"></i>';
    }
    out.innerHTML = '<div class="cmp-side kc" style="--kh:' + refHue + '"><span class="lbl">原曲</span><span class="nm"></span><span class="kv k1"></span></div>' +
      '<div class="cmp-shift kc" style="--kh:' + curHue + '"><div class="big"></div><div class="cap"></div></div>' +
      '<div class="cmp-side r kc" style="--kh:' + curHue + '"><span class="lbl">この音源</span><span class="nm"></span><span class="kv k2"></span></div>' +
      '<div class="ladder" role="img" aria-label="キーの段：原曲から ' + shiftLabel(s) + '">' + steps + '</div>' +
      '<div class="ladder-l" aria-hidden="true"><span>−6</span><span class="z">原曲</span><span class="e">+6</span></div><p class="cmp-foot"></p>';
    const nms = out.querySelectorAll('.nm');
    nms[0].textContent = ref.name; nms[1].textContent = cur.name;
    const k1 = out.querySelector('.k1'), k2 = out.querySelector('.k2');
    setKeyText(k1, refKi.name); setKeyText(k2, curKi.name);
    if (ref.bpm) { const sm = document.createElement('small'); sm.textContent = 'BPM ' + fmtBpm(ref.bpm); k1.appendChild(sm); }
    if (cur.bpm) { const sm = document.createElement('small'); sm.textContent = 'BPM ' + fmtBpm(cur.bpm); k2.appendChild(sm); }
    out.querySelector('.big').textContent = shiftLabel(s);
    out.querySelector('.cap').textContent = cap;
    out.querySelector('.cmp-foot').textContent = (consistent ? '' : 'それぞれのキー判定とは食い違うため参考値です。音の分布の比較では ' + shiftLabel(s) + ' が最も近い結果でした。') + tempo;
    $('compareHelp').textContent = '原曲「' + ref.name + '」と比べた結果です。';
  }
  $('setRefBtn').addEventListener('click', () => { const c = currentSummary(); if (c) { store.set('kbpm.ref', c); renderCompare(); } });
  $('clearRefBtn').addEventListener('click', () => { store.del('kbpm.ref'); renderCompare(); });

  function addHistory() {
    const c = currentSummary(); if (!c) return;
    const h = store.get('kbpm.history', []).filter(x => x.name !== c.name);
    h.unshift({ name: c.name, key: c.key.name, bpm: c.bpm, at: c.at });
    store.set('kbpm.history', h.slice(0, 12));
  }
  function renderHistory() {
    const h = store.get('kbpm.history', []);
    $('historyBlock').hidden = !h.length;
    const ol = $('historyList'); ol.replaceChildren();
    h.forEach(x => {
      const li = document.createElement('li');
      li.innerHTML = '<span class="hn"></span><span class="hk"></span><span class="hb"></span>';
      li.querySelector('.hn').textContent = x.name;
      setKeyText(li.querySelector('.hk'), x.key);
      const hh = hueFromName(x.key); if (hh != null) { li.querySelector('.hk').classList.add('kc'); li.querySelector('.hk').style.setProperty('--kh', String(hh)); }
      li.querySelector('.hb').textContent = fmtBpm(x.bpm);
      ol.appendChild(li);
    });
  }
  $('clearHistory').addEventListener('click', () => { store.del('kbpm.history'); renderHistory(); });

  $('copyBtn').addEventListener('click', async () => {
    const r = state.result; if (!r) return;
    const lines = [state.isDemo ? 'サンプル音源' : state.name];
    if (r.key) lines.push('キー: ' + r.key.key.name + '（' + r.key.key.jaName + '）');
    if (r.tempo) lines.push('BPM: ' + fmtBpm(effectiveBpm()));
    if (r.timeline && r.timeline.length > 1) lines.push('転調: ' + r.timeline.slice(1).map(s => fmtTime(s.start) + '〜 ' + s.key.name + (s.shift ? '（' + shiftLabel(s.shift) + '）' : '')).join(' / '));
    try { await navigator.clipboard.writeText(lines.join('\n')); $('copied').hidden = false; setTimeout(() => { $('copied').hidden = true; }, 1800); }
    catch (e) { $('copied').textContent = 'コピーできませんでした'; $('copied').hidden = false; }
  });

  // ------------------------------------------------------------------
  // BPM 操作・タップ
  // ------------------------------------------------------------------
  $('bpmHalf').addEventListener('click', () => { state.bpmFactor = Math.max(0.25, state.bpmFactor / 2); renderBpm(); renderCompare(); resetClickSchedule(); });
  $('bpmDouble').addEventListener('click', () => { state.bpmFactor = Math.min(4, state.bpmFactor * 2); renderBpm(); renderCompare(); resetClickSchedule(); });
  $('bpmReset').addEventListener('click', () => { state.bpmFactor = 1; renderBpm(); renderCompare(); resetClickSchedule(); });

  let taps = [];
  $('tapBtn').addEventListener('click', () => {
    const now = performance.now();
    if (taps.length && now - taps[taps.length - 1] > 2000) taps = [];
    taps.push(now); if (taps.length > 9) taps.shift();
    if (taps.length < 3) { $('tapOut').textContent = taps.length === 1 ? 'あと2回…' : 'あと1回…'; return; }
    const iv = []; for (let i = 1; i < taps.length; i++) iv.push(taps[i] - taps[i - 1]);
    iv.sort((a, b) => a - b);
    const med = iv[Math.floor(iv.length / 2)];
    const tapped = 60000 / med;
    let msg = tapped.toFixed(1);
    // タップが自動判定の倍・半分に近ければ、表示をそちらに合わせる
    const t = state.result && state.result.tempo;
    if (t) {
      let best = 1, bd = Infinity;
      for (const f of [0.5, 1, 2]) { const d = Math.abs(Math.log2(tapped / (t.bpm * f))); if (d < bd) { bd = d; best = f; } }
      if (bd < 0.12) {
        if (best !== state.bpmFactor) { state.bpmFactor = best; renderBpm(); renderCompare(); resetClickSchedule(); }
        msg += best === 1 ? '（自動判定と一致）' : '（' + (best > 1 ? '×2' : '÷2') + 'に合わせました）';
      }
    }
    $('tapOut').textContent = msg;
  });

  // ------------------------------------------------------------------
  // 音（再生・クリック・主和音・ドローン）
  // ------------------------------------------------------------------
  let actx = null, master = null;
  function ctx() {
    if (!actx) {
      actx = new (window.AudioContext || window.webkitAudioContext)();
      master = actx.createGain(); master.gain.value = 0.9; master.connect(actx.destination);
    }
    if (actx.state === 'suspended') actx.resume();
    return actx;
  }
  const player = { src: null, playing: false, startedAt: 0, offset: 0 };
  function curTime() { return player.playing ? actx.currentTime - player.startedAt : player.offset; }
  function startPlayback(at) {
    if (!state.buffer) return;
    const c = ctx();
    const s = c.createBufferSource(); s.buffer = state.buffer; s.connect(master);
    const off = Math.max(0, Math.min(at, state.buffer.duration - 0.05));
    s.start(0, off);
    s.onended = () => { if (player.src === s && player.playing && curTime() >= state.buffer.duration - 0.1) { player.playing = false; player.offset = 0; updatePlayIcon(); } };
    player.src = s; player.playing = true; player.startedAt = c.currentTime - off; player.offset = off;
    resetClickSchedule();
    updatePlayIcon();
  }
  function stopPlayback() {
    if (player.src) { try { player.src.onended = null; player.src.stop(); } catch (e) { /* 既に停止 */ } }
    if (player.playing) player.offset = curTime();
    player.src = null; player.playing = false;
    updatePlayIcon();
  }
  function updatePlayIcon() {
    $('playIcon').setAttribute('d', player.playing ? 'M6.5 4.5h4v15h-4zM13.5 4.5h4v15h-4z' : 'M7 4.5v15l12-7.5z');
    $('playBtn').setAttribute('aria-label', player.playing ? '一時停止' : '再生');
  }
  $('playBtn').addEventListener('click', () => { if (player.playing) stopPlayback(); else startPlayback(player.offset); });

  // クリック音のスケジューラ
  let nextBeat = null;
  function resetClickSchedule() { nextBeat = null; if (state.isLive && LIVE) LIVE.setFactor(state.bpmFactor); }
  function scheduleClicks() {
    if (!player.playing || !$('clickToggle').checked) return;
    const t = state.result && state.result.tempo; if (!t) return;
    const period = 60 / effectiveBpm();
    const phase = t.beatPhaseTime || 0;
    const now = curTime(), ahead = now + 0.15;
    if (nextBeat == null) nextBeat = Math.ceil((now - phase) / period - 1e-6);
    for (;;) {
      const bt = phase + nextBeat * period;
      if (bt > ahead) break;
      if (bt >= now - 0.01) clickAt(player.startedAt + bt);
      nextBeat++;
    }
  }
  function clickAt(when) {
    const c = actx;
    const o = c.createOscillator(), g = c.createGain();
    o.frequency.value = 1760; o.type = 'square';
    g.gain.setValueAtTime(0.0001, when);
    g.gain.exponentialRampToValueAtTime(0.25, when + 0.002);
    g.gain.exponentialRampToValueAtTime(0.0001, when + 0.045);
    o.connect(g); g.connect(master); o.start(when); o.stop(when + 0.06);
  }
  setInterval(scheduleClicks, 25);
  $('clickToggle').addEventListener('change', () => {
    resetClickSchedule();
    if (state.isLive) { LIVE.setClick($('clickToggle').checked); $('liveNudge').hidden = !$('clickToggle').checked; return; }
    if ($('clickToggle').checked && !player.playing && state.buffer) startPlayback(player.offset);
  });
  const nudge = ms => { const v = LIVE ? LIVE.nudge(ms) : 0; $('nudgeOut').textContent = (v > 0 ? '+' : v < 0 ? '−' : '±') + Math.abs(v) + 'ms'; store.set('kbpm.liveClickOffset', v); };
  $('nudgeEarly').addEventListener('click', () => nudge(-10));
  $('nudgeLate').addEventListener('click', () => nudge(10));

  function midiHz(m) { return 440 * Math.pow(2, (m - 69) / 12); }
  function keyTuneRatio() { const k = state.result && state.result.key; return k ? Math.pow(2, k.tuning / 1200) : 1; }
  function playChord(ki) {
    const c = ctx(), now = c.currentTime + 0.02;
    const third = ki.mode === 'minor' ? 3 : 4;
    const root = 48 + ki.tonic; // C3〜B3
    [root, root + third, root + 7, root + 12].forEach((m, i) => {
      const o = c.createOscillator(), o2 = c.createOscillator(), g = c.createGain();
      o.type = 'triangle'; o2.type = 'sine';
      o.frequency.value = midiHz(m) * keyTuneRatio(); o2.frequency.value = midiHz(m + 12) * keyTuneRatio();
      const t0 = now + i * 0.045;
      g.gain.setValueAtTime(0.0001, t0);
      g.gain.exponentialRampToValueAtTime(0.16, t0 + 0.01);
      g.gain.exponentialRampToValueAtTime(0.0001, t0 + 1.8);
      o.connect(g); o2.connect(g); g.connect(master);
      o.start(t0); o2.start(t0); o.stop(t0 + 1.9); o2.stop(t0 + 1.9);
    });
  }
  $('chordBtn').addEventListener('click', () => { const k = state.result && state.result.key; if (k) playChord(k.key); });

  let drone = null;
  function setDrone(on) {
    if (drone) { const d = drone; drone = null; d.g.gain.setTargetAtTime(0.0001, actx.currentTime, 0.08); setTimeout(() => d.oscs.forEach(o => o.stop()), 400); }
    const k = state.result && state.result.key;
    if (!on || !k) return;
    const c = ctx(), g = c.createGain();
    g.gain.value = 0.0001; g.connect(master);
    const root = 36 + k.key.tonic;
    const oscs = [[root, 'triangle', 0.5], [root + 12, 'sine', 0.35], [root + 19, 'sine', 0.18]].map(([m, type, amp]) => {
      const o = c.createOscillator(), og = c.createGain();
      o.type = type; o.frequency.value = midiHz(m) * keyTuneRatio(); og.gain.value = amp;
      o.connect(og); og.connect(g); o.start(); return o;
    });
    g.gain.setTargetAtTime(0.12, c.currentTime, 0.15);
    drone = { g, oscs };
  }
  $('droneToggle').addEventListener('change', e => setDrone(e.target.checked));

  // ------------------------------------------------------------------
  // 波形
  // ------------------------------------------------------------------
  function buildEnvelope(mono) {
    const bins = 1200, env = new Float32Array(bins);
    const step = mono.length / bins;
    for (let i = 0; i < bins; i++) {
      let m = 0; const a = Math.floor(i * step), b = Math.min(mono.length, Math.floor((i + 1) * step));
      for (let j = a; j < b; j += 4) { const v = Math.abs(mono[j]); if (v > m) m = v; }
      env[i] = m;
    }
    let mx = 0; for (let i = 0; i < bins; i++) if (env[i] > mx) mx = env[i];
    if (mx > 0) for (let i = 0; i < bins; i++) env[i] /= mx;
    return env;
  }
  function cssVar(n) { return getComputedStyle(document.documentElement).getPropertyValue(n).trim(); }
  function drawWave() {
    const cv = $('wave');
    const dpr = window.devicePixelRatio || 1;
    const w = cv.clientWidth, h = cv.clientHeight;
    if (!w) return;
    if (cv.width !== Math.round(w * dpr)) { cv.width = Math.round(w * dpr); cv.height = Math.round(h * dpr); }
    const g = cv.getContext('2d');
    g.setTransform(dpr, 0, 0, dpr, 0, 0);
    g.clearRect(0, 0, w, h);
    const env = state.envelope; if (!env || !state.buffer) return;
    const dur = state.buffer.duration;
    const ink = cssVar('--ink'), sub = cssVar('--sub'), line = cssVar('--line');
    const mk = state.result && state.result.key ? keyColor(keyHue(state.result.key.key)) : ink;
    const bandH = 7, mid = (h - bandH - 4) / 2;
    const played = curTime() / dur;
    for (let x = 0; x < w; x++) {
      const v = env[Math.min(env.length - 1, Math.floor(x / w * env.length))];
      const a = Math.max(1, v * (mid - 4));
      g.fillStyle = x / w <= played ? mk : sub;
      g.globalAlpha = x / w <= played ? 1 : 0.4;
      g.fillRect(x, mid - a, 1, a * 2);
    }
    g.globalAlpha = 1;
    // 転調帯
    const tl = state.result && state.result.timeline;
    const y0 = h - bandH - 1;
    if (tl && tl.length) {
      tl.forEach(s => {
        g.fillStyle = keyColor(keyHue(s.key)); g.globalAlpha = s.shift || s.parallel ? 1 : 0.55;
        const x0 = s.start / dur * w, x1 = Math.min(w, s.end / dur * w);
        g.fillRect(x0, y0, Math.max(1, x1 - x0 - 1), bandH);
      });
      g.globalAlpha = 1;
    } else { g.fillStyle = line; g.fillRect(0, y0, w, bandH); }
    // 再生位置
    g.fillStyle = ink;
    g.fillRect(Math.min(w - 2, played * w), 0, 2, h);
  }
  $('wave').addEventListener('click', e => {
    if (!state.buffer) return;
    const rect = e.currentTarget.getBoundingClientRect();
    const t = (e.clientX - rect.left) / rect.width * state.buffer.duration;
    if (player.playing) { stopPlayback(); startPlayback(t); } else { player.offset = t; drawWave(); $('timeCur').textContent = fmtTime(t); }
  });
  window.addEventListener('resize', drawWave);
  try { matchMedia('(prefers-color-scheme: dark)').addEventListener('change', () => { drawWave(); }); } catch (e) { /* 古いブラウザ */ }
  new MutationObserver(drawWave).observe(document.documentElement, { attributes: true, attributeFilter: ['data-theme'] });

  // 拍ランプと再生位置の更新
  function tick() {
    if (player.playing) {
      const ct = curTime();
      $('timeCur').textContent = fmtTime(ct);
      drawWave();
      const t = state.result && state.result.tempo;
      if (t) {
        const period = 60 / effectiveBpm();
        const ph = ((ct - (t.beatPhaseTime || 0)) / period) % 1;
        $('beatLed').classList.toggle('on', (ph + 1) % 1 < 0.15);
      }
    } else if (state.isLive && LIVE) $('beatLed').classList.toggle('on', !!LIVE.beatLit);
    else $('beatLed').classList.remove('on');
    requestAnimationFrame(tick);
  }
  requestAnimationFrame(tick);

  // ------------------------------------------------------------------
  // サンプル音源（F♯m / BPM150 の短い曲を合成）
  // ------------------------------------------------------------------
  async function makeDemo() {
    const sr = 44100, bpm = 150, beat = 60 / bpm, bars = 12, dur = bars * 4 * beat + 1;
    const c = new OfflineAudioContext(1, Math.ceil(dur * sr), sr);
    const out = c.createGain(); out.gain.value = 0.55; out.connect(c.destination);
    const noise = c.createBuffer(1, sr, sr); { const d = noise.getChannelData(0); for (let i = 0; i < d.length; i++) d[i] = Math.random() * 2 - 1; }
    const chordLP = c.createBiquadFilter(); chordLP.type = 'lowpass'; chordLP.frequency.value = 2200; chordLP.connect(out);
    // F♯m – D – E – C♯7（i – VI – VII – V7）。C♯7 の E♯ が導音になり、F♯m に戻る
    const prog = [[54, 57, 61, 42], [50, 54, 57, 38], [52, 56, 59, 40], [49, 53, 56, 37, 59]];
    const mel = [[69, 1], [68, 1], [66, 2], [69, 1], [73, 1], [74, 2], [71, 1], [69, 1], [68, 2], [65, 1], [68, 1], [66, 2]];
    const tone = (type, f, t0, len, amp, dest) => {
      const o = c.createOscillator(), g = c.createGain();
      o.type = type; o.frequency.value = f;
      g.gain.setValueAtTime(0.0001, t0); g.gain.exponentialRampToValueAtTime(amp, t0 + 0.01);
      g.gain.exponentialRampToValueAtTime(0.0001, t0 + len);
      o.connect(g); g.connect(dest); o.start(t0); o.stop(t0 + len + 0.05);
      return o;
    };
    for (let bar = 0; bar < bars; bar++) {
      const t0 = bar * 4 * beat, ch = prog[bar % 4];
      const chordNotes = ch.length > 4 ? [ch[0], ch[1], ch[2], ch[4]] : ch.slice(0, 3);
      for (let b = 0; b < 4; b++) chordNotes.forEach(n => tone('sawtooth', midiHz(n), t0 + b * beat, beat * 0.9, 0.04, chordLP));
      for (let e = 0; e < 8; e++) tone('triangle', midiHz(ch[3]), t0 + e * beat / 2, beat / 2 * 0.85, 0.22, chordLP);
      // ドラム
      [0, 2].forEach(b => {
        const t = t0 + b * beat, o = c.createOscillator(), g = c.createGain();
        o.frequency.setValueAtTime(150, t); o.frequency.exponentialRampToValueAtTime(45, t + 0.12);
        g.gain.setValueAtTime(0.6, t); g.gain.exponentialRampToValueAtTime(0.0001, t + 0.25);
        o.connect(g); g.connect(out); o.start(t); o.stop(t + 0.3);
      });
      [1, 3].forEach(b => {
        const t = t0 + b * beat, s = c.createBufferSource(), bp = c.createBiquadFilter(), g = c.createGain();
        s.buffer = noise; bp.type = 'bandpass'; bp.frequency.value = 1800; bp.Q.value = 0.7;
        g.gain.setValueAtTime(0.7, t); g.gain.exponentialRampToValueAtTime(0.0001, t + 0.16);
        s.connect(bp); bp.connect(g); g.connect(out); s.start(t, Math.random() * 0.5, 0.2);
        tone('triangle', 190, t, 0.1, 0.3, out);
      });
      for (let e = 0; e < 8; e++) {
        const t = t0 + e * beat / 2, s = c.createBufferSource(), hp = c.createBiquadFilter(), g = c.createGain();
        s.buffer = noise; hp.type = 'highpass'; hp.frequency.value = 7000;
        g.gain.setValueAtTime(0.18, t); g.gain.exponentialRampToValueAtTime(0.0001, t + 0.05);
        s.connect(hp); hp.connect(g); g.connect(out); s.start(t, Math.random() * 0.5, 0.06);
      }
    }
    // メロディ（4小節ごとに繰り返し）
    for (let rep = 0; rep < bars / 4; rep++) {
      let t = rep * 16 * beat;
      for (const [m, len] of mel) {
        const o = tone('triangle', midiHz(m), t, len * beat * 0.95, 0.12, out);
        const lfo = c.createOscillator(), lg = c.createGain();
        lfo.frequency.value = 5.5; lg.gain.value = midiHz(m) * 0.012;
        lfo.connect(lg); lg.connect(o.frequency); lfo.start(t); lfo.stop(t + len * beat);
        t += len * beat;
      }
    }
    return c.startRendering();
  }

  async function loadDemo() {
    try {
      const buffer = await makeDemo();
      const len = Math.ceil(buffer.duration * E.SR);
      const off = new OfflineAudioContext(1, len, E.SR);
      const src = off.createBufferSource(); src.buffer = buffer; src.connect(off.destination); src.start();
      const mono = (await off.startRendering()).getChannelData(0);
      if (!state.isDemo) return; // 先にファイルが読み込まれた
      const res = await analyzeMono(mono);
      if (!state.isDemo) return;
      Object.assign(state, { buffer, mono, result: res, envelope: buildEnvelope(mono), bpmFactor: 1 });
      render();
    } catch (e) {
      render();
    }
  }


  // ------------------------------------------------------------------
  // タブ共有でのライブ解析（サイト版のみ）
  // ------------------------------------------------------------------
  function showLiveError(msg) { const el = $('liveError'); el.textContent = msg; el.hidden = !msg; }
  function liveUI(on) {
    $('liveIdle').hidden = on; $('liveOn').hidden = !on;
  }
  let liveRenderAt = 0;
  async function startLive() {
    showLiveError('');
    stopPlayback();
    $('clickToggle').checked = false;
    try {
      await LIVE.start({
        onResult(r) {
          state.result = r;
          if (!r) state.bpmFactor = 1;
          render();
        },
        onStatus(text, warn) {
          $('liveStatus').textContent = text;
          $('liveStatus').parentElement.classList.toggle('warn', !!warn);
          if (LIVE.session) $('srcMeta').textContent = '解析 ' + fmtTime(LIVE.session.streamSeconds);
        },
        onEnd(reason) {
          if (!state.isLive) return;
          state.isLive = false;
          $('clickToggle').checked = false;
          liveUI(false);
          if (state.result) addHistory();
          render();
          if (reason === 'ended' && !state.result) showLiveError('共有が終了しました。もう一度「再生中のタブを解析」を押してください。');
        },
      });
    } catch (e) {
      const n = e && (e.name || e.message);
      showLiveError(n === 'NotAllowedError' || n === 'AbortError' ? '共有がキャンセルされました。もう一度押して、曲を流しているタブを選んでください。'
        : n === 'noaudio' ? '音声が共有されませんでした。タブを選ぶ画面で「タブの音声も共有する」をオンにしてから「共有」を押してください。（ウィンドウや画面全体を選ぶと音声を共有できない場合があります。「Chrome タブ」から選んでください）'
        : n === 'unsupported' ? 'このブラウザではタブの音を受け取れません。パソコンの Chrome か Edge で開いてください。'
        : 'タブの音を受け取れませんでした: ' + n);
      return;
    }
    const v = store.get('kbpm.liveClickOffset', 0); if (v) { LIVE.nudge(v); $('nudgeOut').textContent = (v > 0 ? '+' : '−') + Math.abs(v) + 'ms'; }
    const d = new Date();
    const autoName = LIVE.label || ('タブの音声 ' + (d.getMonth() + 1) + '/' + d.getDate() + ' ' + d.getHours() + ':' + String(d.getMinutes()).padStart(2, '0'));
    $('liveName').value = LIVE.label || '';
    Object.assign(state, { name: autoName, isDemo: false, isLive: true, buffer: null, mono: null, result: null, bpmFactor: 1, envelope: null, analyzeMs: 0 });
    liveUI(true);
    render();
    $('live').scrollIntoView({ behavior: matchMedia('(prefers-reduced-motion: reduce)').matches ? 'auto' : 'smooth', block: 'start' });
  }
  if (CAN_LIVE) {
    $('live').hidden = false;
    $('pickBtn').classList.remove('primary'); // サイト版ではタブ共有のほうを主なボタンにする
    $('liveBtn').addEventListener('click', startLive);
    $('liveReset').addEventListener('click', () => {
      if (state.result) addHistory();
      const d = new Date();
      state.name = 'タブの音声 ' + (d.getMonth() + 1) + '/' + d.getDate() + ' ' + d.getHours() + ':' + String(d.getMinutes()).padStart(2, '0');
      state.bpmFactor = 1; $('liveName').value = ''; LIVE.reset();
    });
    $('liveStop').addEventListener('click', () => LIVE.stop('stop'));
    $('liveName').addEventListener('input', e => { const v = e.target.value.trim(); if (v) { state.name = v; $('srcName').textContent = v; } });
  }

  // 表示の出し分け（拡張機能のページか、単体のWebページか）
  document.querySelectorAll('[data-only]').forEach(el => { el.hidden = el.dataset.only !== (IS_EXT ? 'ext' : 'web'); });
  if (IS_EXT && location.hash === '#welcome') $('welcome').hidden = false;

  render();
  loadDemo();
  window.__kbpm = { state, handleFile };
})();
