// 8-vertex cube ordering: [0:x, 1:x1, 2:x2, 3:x3, 4:x12, 5:x13, 6:x23, 7:x123]
const FAMILIES = [
  {
    id: 'miwa', name: 'Miwa / BKP',
    formula: 'x·x₁₂₃ − x₁·x₂₃ + x₂·x₁₃ − x₃·x₁₂ = 0',
    solve: (f) => (f[1]*f[6] - f[2]*f[5] + f[3]*f[4]) / f[0],
  },
  {
    id: 'sbkp', name: 'Schwarzian BKP',
    formula: '(x−x₁₂)(x₁−x₂₃)(x₂−x₁₃) ... = 0 (24-term sBKP)',
    solve: (f) => {
      // Exact rational solve of standard sBKP: (x123-x12)(x1-x2)...
      const [x, x1, x2, x3, x12, x13, x23] = f;
      const num = x12*x*(x1 - x2)*(x3 - x13)*(x23 - x1) + x13*x23*(x1 - x3)*(x2 - x12)*(x - x23);
      // Use standard cross-ratio form: ((x123-x12)(x13-x1)(x23-x2))/((x123-x13)(x12-x1)(x23-x3)) = ...
      // Directly evaluate the exact 24-term bkpTerms linear in x123!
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
    formula: 'x + p·x₁ + q·x₂ + r·x₃ + pq·x₁₂ + pr·x₁₃ + qr·x₂₃ + pqr·x₁₂₃ = 0 (p=1.2, q=-0.7, r=0.9)',
    solve: (f) => {
      const p = 1.2, q = -0.7, r = 0.9;
      return -(f[0] + p*f[1] + q*f[2] + r*f[3] + p*q*f[4] + p*r*f[5] + q*r*f[6]) / (p*q*r);
    }
  },
  {
    id: 'edge', name: 'Edge-Quadric',
    formula: '(x + r·x₂)(r·x₁₂₃ + x₁₃) − (x₁ + r·x₁₂)(x₃ + r·x₂₃) = 0 (r = 1.4)',
    solve: (f) => {
      const r = 1.4;
      return (((f[1] + r*f[4])*(f[3] + r*f[6])) / (f[0] + r*f[2]) - f[5]) / r;
    }
  },
  {
    id: 'binom', name: 'Quartic Binomial',
    formula: 'x·x₁·x₂₃·x₁₂₃ − κ·x₂·x₃·x₁₂·x₁₃ = 0 (idx 4, κ = 1.3)',
    solve: (f) => (1.3 * f[2] * f[3] * f[4] * f[5]) / (f[0] * f[1] * f[6]),
  }
];

let curFam = 0;
let init11 = [1.2, 0.8, 1.5, 2.1, 0.9, 1.7, 1.3, 0.7, 1.9, 1.1, 1.6];
const G = 48; // 48^3 = 110,592 3D lattice sites (fast re-evolution, smooth 128x128 oblique slicing)
let vol3D = new Float64Array(G * G * G);
let volLo = 0, volHi = 1;
let slYaw = 0.65, slPitch = 0.55, slDepth = 0, slDrag = false, slX = 0, slY = 0;

function evolveVolume() {
  const fam = FAMILIES[curFam];
  const p1 = init11[0], p2 = init11[1], p3 = init11[2], p4 = init11[3];
  const idx = (i, j, k) => (i * G + j) * G + k;
  for (let i = 0; i < G; i++)
    for (let j = 0; j < G; j++)
      for (let k = 0; k < G; k++) {
        if (i === 0 || j === 0 || k === 0) {
          vol3D[idx(i, j, k)] =
            1 + 0.35*Math.sin(0.22*p1*i + 0.18*p2*j + 0.2*p3*k + p4)
              + 0.2*Math.cos(0.25*p4*i - 0.2*p2*j + 0.17*p1*k);
        }
      }
  for (let i = 1; i < G; i++)
    for (let j = 1; j < G; j++)
      for (let k = 1; k < G; k++) {
        const val = fam.solve([
          vol3D[idx(i-1,j-1,k-1)], vol3D[idx(i,j-1,k-1)], vol3D[idx(i-1,j,k-1)], vol3D[idx(i-1,j-1,k)],
          vol3D[idx(i,j,k-1)], vol3D[idx(i,j-1,k)], vol3D[idx(i-1,j,k)], 0
        ]);
        vol3D[idx(i, j, k)] = Number.isFinite(val) ? Math.max(-20, Math.min(20, val)) : 0;
      }
  let lo = Infinity, hi = -Infinity;
  for (let m = 0; m < vol3D.length; m++) {
    const v = vol3D[m];
    if (v < lo) lo = v;
    if (v > hi) hi = v;
  }
  volLo = lo; volHi = hi;
}

function renderSlice() {
  const fam = FAMILIES[curFam];
  const N = 128;
  const canvas = document.getElementById('lat-canvas');
  if (!canvas) return;
  canvas.width = N; canvas.height = N;
  const ctx = canvas.getContext('2d');
  const img = ctx.createImageData(N, N);
  const cy = Math.cos(slYaw), sy = Math.sin(slYaw);
  const cp = Math.cos(slPitch), sp = Math.sin(slPitch);
  // Orthonormal basis (uVec, vVec, nVec) for the rotated 2D slicing plane in R^3
  const uVec = [cy, sy, 0];
  const vVec = [-sy * cp, cy * cp, sp];
  const nVec = [sy * sp, -cy * sp, cp];
  const half = (G - 1) / 2;
  const span = (volHi - volLo) || 1;
  const idx = (i, j, k) => (i * G + j) * G + k;

  for (let py = 0; py < N; py++) {
    const tv = ((py / (N - 1)) * 2 - 1) * half;
    for (let px = 0; px < N; px++) {
      const tu = ((px / (N - 1)) * 2 - 1) * half;
      const td = slDepth * half;
      const fx = half + tu * uVec[0] + tv * vVec[0] + td * nVec[0];
      const fy = half + tu * uVec[1] + tv * vVec[1] + td * nVec[1];
      const fz = half + tu * uVec[2] + tv * vVec[2] + td * nVec[2];
      const off = 4 * (py * N + px);
      if (fx < 0 || fx > G - 1 || fy < 0 || fy > G - 1 || fz < 0 || fz > G - 1) {
        img.data[off] = 247; img.data[off+1] = 245; img.data[off+2] = 240; img.data[off+3] = 255;
      } else {
        const v = vol3D[idx(Math.round(fx), Math.round(fy), Math.round(fz))];
        const t = Math.max(0, Math.min(1, (v - volLo) / span));
        img.data[off]   = Math.round(30 + 210 * t);
        img.data[off+1] = Math.round(60 + 130 * (1 - Math.abs(2*t - 1)));
        img.data[off+2] = Math.round(160 * (1 - t) + 50);
        img.data[off+3] = 255;
      }
    }
  }
  ctx.putImageData(img, 0, 0);
  document.getElementById('lat-meta').textContent =
    `128×128 slice of ${G}³ ${fam.name} lattice · θ=${(slYaw*57.3).toFixed(0)}°, φ=${(slPitch*57.3).toFixed(0)}°, d=${slDepth.toFixed(2)} · range [${volLo.toFixed(2)}, ${volHi.toFixed(2)}]`;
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
  renderSlice();
}

window.addEventListener('DOMContentLoaded', () => {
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
  const setPreset = (id, y, p) => {
    slYaw = y; slPitch = p;
    ['sl-xy','sl-xz','sl-yz','sl-diag'].forEach(k => document.getElementById(k).classList.toggle('active', k === id));
    renderSlice();
  };
  document.getElementById('sl-xy').onclick = () => setPreset('sl-xy', 0, 0);
  document.getElementById('sl-xz').onclick = () => setPreset('sl-xz', 0, Math.PI/2);
  document.getElementById('sl-yz').onclick = () => setPreset('sl-yz', Math.PI/2, Math.PI/2);
  document.getElementById('sl-diag').onclick = () => setPreset('sl-diag', 0.65, 0.55);
  document.getElementById('sl-depth').addEventListener('input', e => {
    slDepth = parseFloat(e.target.value); renderSlice();
  });
  const canvas = document.getElementById('lat-canvas');
  canvas.addEventListener('pointerdown', e => { slDrag = true; slX = e.clientX; slY = e.clientY; });
  window.addEventListener('pointerup', () => { slDrag = false; });
  window.addEventListener('pointermove', e => {
    if (!slDrag) return;
    slYaw += (e.clientX - slX) * 0.015;
    slPitch += (e.clientY - slY) * 0.015;
    slX = e.clientX; slY = e.clientY;
    ['sl-xy','sl-xz','sl-yz','sl-diag'].forEach(k => document.getElementById(k).classList.remove('active'));
    renderSlice();
  });
  runC4();
});
