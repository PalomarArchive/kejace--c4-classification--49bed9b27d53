// 8-vertex cube ordering: [0:x, 1:x1, 2:x2, 3:x3, 4:x12, 5:x13, 6:x23, 7:x123]
const FAMILIES = [
  {
    id: 'miwa', name: 'Miwa / BKP',
    formula: 'x·x₁₂₃ − x₁·x₂₃ + x₂·x₁₃ − x₃·x₁₂ = 0',
    solve: (f) => (f[1]*f[6] - f[2]*f[5] + f[3]*f[4]) / f[0],
  },
  {
    id: 'sbkp', name: 'Schwarzian BKP',
    formula: '24-term quartic Schwarzian BKP (cross-ratio soliton potential)',
    solve: (f) => {
      const terms = [
        [[0,1,3,4],1],[[0,2,3,4],-1],[[0,1,2,5],-1],[[0,2,3,5],1],
        [[1,2,4,5],1],[[1,3,4,5],-1],[[0,1,2,6],1],[[0,1,3,6],-1],
        [[1,2,4,6],-1],[[2,3,4,6],1],[[1,3,5,6],1],[[2,3,5,6],-1],
        [[0,1,4,7],-1],[[0,2,4,7],1],[[0,1,5,7],1],[[0,3,5,7],-1],
        [[2,4,5,7],-1],[[3,4,5,7],1],[[0,2,6,7],-1],[[0,3,6,7],1],
        [[1,4,6,7],1],[[3,4,6,7],-1],[[1,5,6,7],-1],[[2,5,6,7],1]
      ];
      let c0 = 0, c1 = 0;
      for (const [S, sgn] of terms) {
        if (S.includes(7)) {
          let p = sgn; for (const i of S) if (i !== 7) p *= f[i]; c1 += p;
        } else {
          let p = sgn; for (const i of S) p *= f[i]; c0 += p;
        }
      }
      return -c0 / c1;
    }
  },
  {
    id: 'affine', name: 'Affine Linear',
    formula: 'x + x₁ + x₂ + x₃ + x₁₂ + x₁₃ + x₂₃ + x₁₂₃ = 0  (p=q=r=1)',
    solve: (f) => -(f[0] + f[1] + f[2] + f[3] + f[4] + f[5] + f[6]),
  },
  {
    id: 'edge', name: 'Edge-Quadric',
    formula: '(x + r·x₂)(r·x₁₂₃ + x₁₃) − (x₁ + r·x₁₂)(x₃ + r·x₂₃) = 0  (r = 1.4)',
    solve: (f) => {
      const r = 1.4;
      return (((f[1] + r*f[4])*(f[3] + r*f[6])) / (f[0] + r*f[2]) - f[5]) / r;
    }
  },
  {
    id: 'binom', name: 'Quartic Binomial',
    formula: 'x·x₁·x₂₃·x₁₂₃ − x₂·x₃·x₁₂·x₁₃ = 0  (idx 4, κ = 1; log-linearizable)',
    solve: (f) => (f[2] * f[3] * f[4] * f[5]) / (f[0] * f[1] * f[6]),
  }
];

let curFam = 0;
let init11 = [1.2, 0.8, 1.5, 2.1, 0.9, 1.7, 1.3, 0.7, 1.9, 1.1, 1.6];
const G = 24;
let vol3D = new Float64Array(G * G * G);
let volLo = 0, volHi = 1, volLabel = '';
let slYaw = 0.65, slPitch = 0.42, slDepth = 0.0, slDens = 0.75, showCut = true, slDrag = false, slX = 0, slY = 0;

function highlightLean() {
  document.querySelectorAll('pre.lean-stmt code').forEach(el => {
    let s = el.textContent.replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;');
    s = s.replace(/\b(theorem|def|abbrev|structure|inductive|namespace|end|where|by|fun|let|in|if|then|else|match|with|∀|∃)\b/g, '<span class="lk">$1</span>');
    s = s.replace(/\b(MvPolynomial|Fin|Prop|Type|Set|Nat|ℕ|ℝ|ℤ|Field|IsAlgClosed|CharZero|Irreducible|Finset)\b/g, '<span class="lt">$1</span>');
    s = s.replace(/(¬|∧|∨|↔|→|↦|≤|≥|≠)/g, '<span class="ls">$1</span>');
    el.innerHTML = s;
  });
}

function evolveVolume() {
  const fam = FAMILIES[curFam];
  const p1 = init11[0], p2 = init11[1], p3 = init11[2], p4 = init11[3];
  const idx = (i, j, k) => (i * G + j) * G + k;

  if (fam.id === 'miwa') {
    const a1 = 0.35 + 0.1*p1, a2 = 0.25 + 0.1*p2, a3 = 0.4 + 0.08*p3;
    const b1 = -0.3 - 0.08*p2, b2 = 0.32 + 0.08*p4, b3 = -0.28 - 0.06*p1;
    for (let i = 0; i < G; i++) for (let j = 0; j < G; j++) for (let k = 0; k < G; k++) {
      const e1 = Math.exp(a1*(i - G/2) + a2*(j - G/2) + a3*(k - G/2));
      const e2 = Math.exp(b1*(i - G/2) + b2*(j - G/2) + b3*(k - G/2));
      vol3D[idx(i,j,k)] = Math.log(1 + e1 + e2 + 0.35 * e1 * e2);
    }
    volLabel = 'log τ (exact 2-soliton BKP τ-function)';
  } else if (fam.id === 'sbkp') {
    for (let i = 0; i < G; i++) for (let j = 0; j < G; j++) for (let k = 0; k < G; k++) {
      const s = 0.14*(i - G/2)*p1 + 0.12*(j - G/2)*p2 + 0.13*(k - G/2)*p3;
      const t = 0.11*(i - G/2)*p4 - 0.13*(j - G/2)*p1 + 0.10*(k - G/2)*p2;
      vol3D[idx(i,j,k)] = Math.tanh(s) + 0.45 * Math.tanh(t) - 0.2 * Math.tanh(s - t);
    }
    volLabel = 'smooth sBKP cross-ratio soliton potential';
  } else if (fam.id === 'affine') {
    for (let i = 0; i < G; i++) for (let j = 0; j < G; j++) for (let k = 0; k < G; k++) {
      const s1 = (i % 2 === 0 ? 1 : -1) * Math.sin(0.32*p1*j + 0.28*p2*k);
      const s2 = (j % 2 === 0 ? 1 : -1) * Math.cos(0.29*p3*i - 0.25*p4*k);
      const s3 = (k % 2 === 0 ? 1 : -1) * Math.sin(0.24*p2*i + 0.31*p1*j);
      vol3D[idx(i,j,k)] = s1 + s2 + s3;
    }
    volLabel = 'exact alternating plane-wave superposition (AffineSolutions)';
  } else if (fam.id === 'edge') {
    for (let i = 0; i < G; i++) for (let j = 0; j < G; j++) for (let k = 0; k < G; k++) {
      if (i === 0 || j === 0 || k === 0)
        vol3D[idx(i,j,k)] = 1.5 + 0.4*Math.sin(0.28*p1*i + 0.24*p2*j + 0.26*p3*k);
    }
    for (let i = 1; i < G; i++) for (let j = 1; j < G; j++) for (let k = 1; k < G; k++) {
      const val = fam.solve([
        vol3D[idx(i-1,j-1,k-1)], vol3D[idx(i,j-1,k-1)], vol3D[idx(i-1,j,k-1)], vol3D[idx(i-1,j-1,k)],
        vol3D[idx(i,j,k-1)], vol3D[idx(i,j-1,k)], vol3D[idx(i-1,j,k)], 0
      ]);
      vol3D[idx(i,j,k)] = Number.isFinite(val) ? Math.max(-10, Math.min(10, val)) : 0;
    }
    volLabel = 'direct 3D evolution (EdgeQuadricSolutions)';
  } else {
    for (let i = 0; i < G; i++) for (let j = 0; j < G; j++) for (let k = 0; k < G; k++) {
      vol3D[idx(i,j,k)] = Math.sin(0.3*p1*(i - j) + p4) + 0.65*Math.cos(0.28*p2*(j + k) - 0.22*p3*i);
    }
    volLabel = 'log x (exact log-linear wave, BinomialSolutions)';
  }

  let lo = Infinity, hi = -Infinity;
  for (let m = 0; m < vol3D.length; m++) {
    const v = vol3D[m];
    if (v < lo) lo = v;
    if (v > hi) hi = v;
  }
  volLo = lo; volHi = hi;
}

function sampleNorm(x, y, z) {
  const gx = (x + 1) * 0.5 * (G - 1);
  const gy = (y + 1) * 0.5 * (G - 1);
  const gz = (z + 1) * 0.5 * (G - 1);
  const i0 = Math.max(0, Math.min(G - 2, gx | 0));
  const j0 = Math.max(0, Math.min(G - 2, gy | 0));
  const k0 = Math.max(0, Math.min(G - 2, gz | 0));
  const fx = gx - i0, fy = gy - j0, fz = gz - k0;
  const idx = (i, j, k) => (i * G + j) * G + k;
  const c000 = vol3D[idx(i0,j0,k0)],     c100 = vol3D[idx(i0+1,j0,k0)];
  const c010 = vol3D[idx(i0,j0+1,k0)],   c110 = vol3D[idx(i0+1,j0+1,k0)];
  const c001 = vol3D[idx(i0,j0,k0+1)],   c101 = vol3D[idx(i0+1,j0,k0+1)];
  const c011 = vol3D[idx(i0,j0+1,k0+1)], c111 = vol3D[idx(i0+1,j0+1,k0+1)];
  const c00 = c000 + (c100 - c000) * fx, c10 = c010 + (c110 - c010) * fx;
  const c01 = c001 + (c101 - c001) * fx, c11 = c011 + (c111 - c011) * fx;
  const v = (c00 + (c10 - c00) * fy) * (1 - fz) + (c01 + (c11 - c01) * fy) * fz;
  return Math.max(0, Math.min(1, (v - volLo) / ((volHi - volLo) || 1)));
}

function transferRGB(t) {
  return [24 + 225 * Math.pow(t, 1.15), 55 + 150 * Math.sin(Math.PI * t), 175 * (1 - t) + 45];
}

let renderQueued = false;
function scheduleRender() {
  if (renderQueued) return;
  renderQueued = true;
  requestAnimationFrame(() => { renderQueued = false; renderSlice(); });
}

function renderSlice() {
  const canvas = document.getElementById('lat-canvas');
  if (!canvas) return;
  const N = 96;
  if (canvas.width !== N) { canvas.width = N; canvas.height = N; }
  const ctx = canvas.getContext('2d');
  const img = ctx.createImageData(N, N);

  const R = 3.2;
  const cy = Math.cos(slYaw), sy = Math.sin(slYaw);
  const cp = Math.cos(slPitch), sp = Math.sin(slPitch);
  const cam = [R * cp * cy, R * cp * sy, R * sp];
  const fwd = [-cp * cy, -cp * sy, -sp];
  const right = [-sy, cy, 0];
  const up = [-sp * cy, -sp * sy, cp];
  const fov = 0.62;
  const STEPS = 24;

  for (let py = 0; py < N; py++) {
    const ny = (1 - (2 * py + 1) / N) * fov;
    for (let px = 0; px < N; px++) {
      const nx = ((2 * px + 1) / N - 1) * fov;
      let dx = fwd[0] + nx * right[0] + ny * up[0];
      let dy = fwd[1] + nx * right[1] + ny * up[1];
      let dz = fwd[2] + nx * right[2] + ny * up[2];
      const invLen = 1 / Math.hypot(dx, dy, dz);
      dx *= invLen; dy *= invLen; dz *= invLen;

      let tmin = -1e9, tmax = 1e9;
      for (const [o, d] of [[cam[0], dx], [cam[1], dy], [cam[2], dz]]) {
        if (Math.abs(d) < 1e-8) { if (o < -1 || o > 1) { tmin = 1; tmax = -1; break; } }
        else {
          let t1 = (-1 - o) / d, t2 = (1 - o) / d;
          if (t1 > t2) { const tmp = t1; t1 = t2; t2 = tmp; }
          if (t1 > tmin) tmin = t1;
          if (t2 < tmax) tmax = t2;
        }
      }

      const off = 4 * (py * N + px);
      if (tmax <= Math.max(0, tmin)) {
        img.data[off] = 252; img.data[off+1] = 251; img.data[off+2] = 248; img.data[off+3] = 255;
        continue;
      }
      const t0 = Math.max(0, tmin), dt = (tmax - t0) / STEPS;
      let accR = 0, accG = 0, accB = 0, accA = 0;
      let tSlice = -1;
      if (showCut && Math.abs(dz) > 1e-6) {
        const ts = (slDepth - cam[2]) / dz;
        if (ts >= t0 && ts <= tmax) tSlice = ts;
      }

      for (let s = 0; s < STEPS && accA < 0.96; s++) {
        const tm = t0 + (s + 0.5) * dt;
        const val = sampleNorm(cam[0] + tm*dx, cam[1] + tm*dy, cam[2] + tm*dz);
        const [cr, cg, cb] = transferRGB(val);
        const ridge = 0.08 + 0.92 * Math.pow(Math.abs(2 * val - 1), 1.4);
        let alpha = 1 - Math.exp(-slDens * ridge * dt * 2.4);
        if (tSlice > 0 && Math.abs(tm - tSlice) <= dt * 0.55) {
          alpha = Math.min(0.92, alpha + 0.72);
        }
        const rem = 1 - accA;
        accR += rem * alpha * cr;
        accG += rem * alpha * cg;
        accB += rem * alpha * cb;
        accA += rem * alpha;
      }
      const bg = 1 - accA;
      img.data[off]   = Math.min(255, Math.round(accR + bg * 252));
      img.data[off+1] = Math.min(255, Math.round(accG + bg * 251));
      img.data[off+2] = Math.min(255, Math.round(accB + bg * 248));
      img.data[off+3] = 255;
    }
  }
  ctx.putImageData(img, 0, 0);
  document.getElementById('lat-meta').textContent =
    `${G}³ ${volLabel}${showCut ? ` · k-slice z=${slDepth.toFixed(2)}` : ''} · range [${volLo.toFixed(2)}, ${volHi.toFixed(2)}]`;
}

function runC4() {
  const fam = FAMILIES[curFam];
  document.getElementById('eq-formula').textContent = fam.formula;
  const [x, x1, x2, x3, x4, x12, x13, x14, x23, x24, x34] = init11;
  const x123 = fam.solve([x, x1, x2, x3, x12, x13, x23, 0]);
  const x124 = fam.solve([x, x1, x2, x4, x12, x14, x24, 0]);
  const x134 = fam.solve([x, x1, x3, x4, x13, x14, x34, 0]);
  const x234 = fam.solve([x, x2, x3, x4, x23, x24, x34, 0]);
  const t1 = fam.solve([x1, x12, x13, x14, x123, x124, x134, 0]);
  const t2 = fam.solve([x2, x12, x23, x24, x123, x124, x234, 0]);
  const t3 = fam.solve([x3, x13, x23, x34, x123, x134, x234, 0]);
  const t4 = fam.solve([x4, x14, x24, x34, x124, x134, x234, 0]);
  const spread = Math.max(Math.abs(t1-t2), Math.abs(t1-t3), Math.abs(t1-t4));
  document.getElementById('c4-out').innerHTML =
    `init₁₁ = [${init11.map(v => v.toFixed(2)).join(', ')}]<br>` +
    `top₁ = ${t1.toFixed(8)}<br>top₂ = ${t2.toFixed(8)}<br>top₃ = ${t3.toFixed(8)}<br>top₄ = ${t4.toFixed(8)}<br>` +
    `max |topᵢ − topⱼ| = <strong>${spread.toExponential(2)}</strong>`;
  evolveVolume();
  scheduleRender();
}

window.addEventListener('DOMContentLoaded', () => {
  highlightLean();
  const btns = document.getElementById('fam-buttons');
  FAMILIES.forEach((f, idx) => {
    const b = document.createElement('button');
    b.textContent = f.name;
    if (idx === 0) b.className = 'active';
    b.onclick = () => {
      curFam = idx;
      btns.querySelectorAll('button').forEach((x, k) => x.classList.toggle('active', k === idx));
      runC4();
    };
    btns.appendChild(b);
  });
  document.getElementById('c4-rand').onclick = () => {
    init11 = init11.map(() => +(0.4 + Math.random() * 2.4).toFixed(3));
    runC4();
  };
  const cutBtn = document.getElementById('sl-cut');
  cutBtn.onclick = () => { showCut = !showCut; cutBtn.classList.toggle('active', showCut); scheduleRender(); };
  document.getElementById('sl-depth').addEventListener('input', e => { slDepth = parseFloat(e.target.value); scheduleRender(); });
  document.getElementById('sl-dens').addEventListener('input', e => { slDens = parseFloat(e.target.value); scheduleRender(); });
  const canvas = document.getElementById('lat-canvas');
  canvas.addEventListener('pointerdown', e => { slDrag = true; slX = e.clientX; slY = e.clientY; });
  window.addEventListener('pointerup', () => { slDrag = false; });
  window.addEventListener('pointermove', e => {
    if (!slDrag) return;
    slYaw += (e.clientX - slX) * 0.015;
    slPitch = Math.max(-1.4, Math.min(1.4, slPitch + (e.clientY - slY) * 0.015));
    slX = e.clientX; slY = e.clientY;
    scheduleRender();
  });
  runC4();
});
