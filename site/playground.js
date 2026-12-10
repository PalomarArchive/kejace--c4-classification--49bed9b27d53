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

  // Evolve a 128x128x6 3D lattice seeded by init11 and render k=5 slice
  const N = 128, K = 6;
  const p1 = init11[0], p2 = init11[1], p3 = init11[2], p4 = init11[3];
  const u = Array.from({length: N}, (_, i) =>
    Array.from({length: N}, (_, j) => {
      const col = new Float64Array(K);
      for (let k = 0; k < K; k++) {
        col[k] = 1 + 0.35*Math.sin(0.12*p1*i + 0.1*p2*j + 0.5*k + p3) + 0.2*Math.cos(0.15*p4*i - 0.11*p2*j + p1);
      }
      return col;
    })
  );
  for (let i = 1; i < N; i++)
    for (let j = 1; j < N; j++)
      for (let k = 1; k < K; k++) {
        const val = fam.solve([
          u[i-1][j-1][k-1], u[i][j-1][k-1], u[i-1][j][k-1], u[i-1][j-1][k],
          u[i][j][k-1], u[i][j-1][k], u[i-1][j][k], 0
        ]);
        u[i][j][k] = Number.isFinite(val) ? Math.max(-20, Math.min(20, val)) : 0;
      }
  const canvas = document.getElementById('lat-canvas');
  canvas.width = N; canvas.height = N;
  const ctx = canvas.getContext('2d');
  const img = ctx.createImageData(N, N);
  const slice = new Float64Array(N * N);
  let lo = Infinity, hi = -Infinity;
  for (let i = 0; i < N; i++) {
    for (let j = 0; j < N; j++) {
      const v = u[i][j][K-1];
      slice[j * N + i] = v;
      if (v < lo) lo = v;
      if (v > hi) hi = v;
    }
  }
  const span = (hi - lo) || 1;
  for (let idx = 0; idx < N * N; idx++) {
    const t = (slice[idx] - lo) / span;
    img.data[4*idx]     = Math.round(30 + 210 * t);
    img.data[4*idx + 1] = Math.round(60 + 130 * (1 - Math.abs(2*t - 1)));
    img.data[4*idx + 2] = Math.round(160 * (1 - t) + 50);
    img.data[4*idx + 3] = 255;
  }
  ctx.putImageData(img, 0, 0);
  document.getElementById('lat-meta').textContent =
    `128×128 slice at k = ${K-1} evolved via ${fam.name} (range [${lo.toFixed(2)}, ${hi.toFixed(2)}])`;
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
  runC4();
});
