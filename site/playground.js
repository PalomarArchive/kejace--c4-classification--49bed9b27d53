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
const G = 20; // 20^3 3D lattice cube rendered with 3 orthogonal interior slices rotating in 3D
let vol3D = new Float64Array(G * G * G);
let volLo = 0, volHi = 1;
let slYaw = 0.65, slPitch = 0.45, kSlice = 10, slSpin = true, slDrag = false, slX = 0, slY = 0;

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
  for (let i = 0; i < G; i++)
    for (let j = 0; j < G; j++)
      for (let k = 0; k < G; k++) {
        if (i === 0 || j === 0 || k === 0) {
          vol3D[idx(i, j, k)] =
            1 + 0.35*Math.sin(0.35*p1*i + 0.3*p2*j + 0.32*p3*k + p4)
              + 0.2*Math.cos(0.4*p4*i - 0.3*p2*j + 0.28*p1*k);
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

function proj3(x, y, z, cx, cy, sc) {
  const x1 = x * Math.cos(slYaw) - y * Math.sin(slYaw);
  const y1 = x * Math.sin(slYaw) + y * Math.cos(slYaw);
  const y2 = y1 * Math.cos(slPitch) - z * Math.sin(slPitch);
  const z2 = y1 * Math.sin(slPitch) + z * Math.cos(slPitch);
  const p = 3.8 / (4.5 - y2);
  return [cx + x1 * sc * p, cy - z2 * sc * p, y2];
}

function colorOf(v) {
  const t = Math.max(0, Math.min(1, (v - volLo) / ((volHi - volLo) || 1)));
  return `rgb(${Math.round(30 + 210*t)},${Math.round(60 + 130*(1 - Math.abs(2*t - 1)))},${Math.round(160*(1 - t) + 50)})`;
}

function renderSlice() {
  const fam = FAMILIES[curFam];
  const canvas = document.getElementById('lat-canvas');
  if (!canvas) return;
  const ctx = canvas.getContext('2d');
  const W = canvas.width, H = canvas.height, cx = W / 2, cy = H / 2, sc = 96;
  ctx.clearRect(0, 0, W, H);
  const idx = (i, j, k) => (i * G + j) * G + k;
  const toN = (u) => (u / (G - 1)) * 2 - 1;

  // Collect interior quads from 3 orthogonal slices inside the 3D solution cube (back-to-front painter's sort)
  const quads = [];
  const k0 = kSlice, j0 = Math.floor(G / 2), i0 = Math.floor(G / 2);
  const pushQuad = (pts3, val) => {
    const p2 = pts3.map(([x,y,z]) => proj3(x, y, z, cx, cy, sc));
    const depth = (p2[0][2] + p2[1][2] + p2[2][2] + p2[3][2]) / 4;
    quads.push({ p2, depth, col: colorOf(val) });
  };
  const step = 2 / (G - 1);
  // Slice k = k0 (XY plane inside 3D cube)
  const zk = toN(k0);
  for (let i = 0; i < G - 1; i++) for (let j = 0; j < G - 1; j++) {
    const x = toN(i), y = toN(j);
    pushQuad([[x,y,zk],[x+step,y,zk],[x+step,y+step,zk],[x,y+step,zk]], vol3D[idx(i,j,k0)]);
  }
  // Slice j = j0 (XZ plane inside 3D cube)
  const yj = toN(j0);
  for (let i = 0; i < G - 1; i++) for (let k = 0; k < G - 1; k++) {
    const x = toN(i), z = toN(k);
    pushQuad([[x,yj,z],[x+step,yj,z],[x+step,yj,z+step],[x,yj,z+step]], vol3D[idx(i,j0,k)]);
  }
  // Slice i = i0 (YZ plane inside 3D cube)
  const xi = toN(i0);
  for (let j = 0; j < G - 1; j++) for (let k = 0; k < G - 1; k++) {
    const y = toN(j), z = toN(k);
    pushQuad([[xi,y,z],[xi,y+step,z],[xi,y+step,z+step],[xi,y,z+step]], vol3D[idx(i0,j,k)]);
  }
  quads.sort((a, b) => a.depth - b.depth);
  for (const q of quads) {
    ctx.fillStyle = q.col;
    ctx.beginPath();
    ctx.moveTo(q.p2[0][0], q.p2[0][1]);
    ctx.lineTo(q.p2[1][0], q.p2[1][1]);
    ctx.lineTo(q.p2[2][0], q.p2[2][1]);
    ctx.lineTo(q.p2[3][0], q.p2[3][1]);
    ctx.closePath();
    ctx.fill();
  }
  // Wireframe bounding 3D cube
  const corners = [];
  for (let m = 0; m < 8; m++) corners.push(proj3((m&1)?1:-1, (m&2)?1:-1, (m&4)?1:-1, cx, cy, sc));
  ctx.strokeStyle = 'rgba(30,58,95,0.45)'; ctx.lineWidth = 1.2;
  for (let m = 0; m < 8; m++) for (const b of [1,2,4]) if ((m & b) === 0) {
    const a = corners[m], c = corners[m | b];
    ctx.beginPath(); ctx.moveTo(a[0], a[1]); ctx.lineTo(c[0], c[1]); ctx.stroke();
  }
  document.getElementById('lat-meta').textContent =
    `3D ${G}³ ${fam.name} solution (3 orthogonal interior slices, k=${kSlice}) · range [${volLo.toFixed(2)}, ${volHi.toFixed(2)}]`;
  if (slSpin && !slDrag) slYaw += 0.006;
  requestAnimationFrame(renderSlice);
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
  const spinBtn = document.getElementById('sl-spin');
  spinBtn.onclick = () => { slSpin = !slSpin; spinBtn.classList.toggle('active', slSpin); };
  document.getElementById('sl-depth').addEventListener('input', e => {
    kSlice = parseInt(e.target.value, 10);
  });
  const canvas = document.getElementById('lat-canvas');
  canvas.addEventListener('pointerdown', e => { slDrag = true; slX = e.clientX; slY = e.clientY; });
  window.addEventListener('pointerup', () => { slDrag = false; });
  window.addEventListener('pointermove', e => {
    if (!slDrag) return;
    slYaw += (e.clientX - slX) * 0.012;
    slPitch += (e.clientY - slY) * 0.012;
    slX = e.clientX; slY = e.clientY;
  });
  runC4();
  renderSlice();
});
