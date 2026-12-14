module

public import IntegrableSystems.Classification.O2SolutionTheory.Basic
public import IntegrableSystems.Classification.SchwarzianBKP.Consistency

/-!
# Solution Theory of the Discrete Schwarzian BKP Equation and All Level Twists `sBKP^γ`

This module develops a self-contained, unconditional solution theory for the discrete Schwarzian
BKP equation `sBKPc 0` (`S8`) and **every** level twist `sBKPγ γ` (`gdet γ ≠ 0`), including the
torus-twisted family `BKP_μ = C (μ ^ 4) * sBKPγ (μ ^ 2, 0, 0, 1)` and the confluent affine-drift
family `sBKPc τ = sBKPγ (1, τ, 0, 1)`.

## Main results

1. **Inscribed-Tetrahedron Cross-Ratio & Bipartite Möbius Invariance**
   * `eval_sBKP0_eq_S8`: `eval x (sBKPc 0) = S8 (x 0) … (x 7)`.
   * `sBKP0_iff_crossRatio_eq`: away from coincidence poles, `eval f (sBKPc 0) = 0` iff the odd and
     even inscribed-tetrahedron cross-ratios match,
     `crossRatio (f 1) (f 3) (f 2) (f 7) = crossRatio (f 0) (f 5) (f 4) (f 6)`.
   * `crossRatio_mobiusApply`, `eval_sBKP0_bipartiteMobius`, `isLatticeSol3D_sBKP0_mobius_iff`,
     `isLatticeSol4D_sBKP0_mobius_iff`, `isLatticeSol3D_sBKP0_checkerboardMobius_iff`: exact
     `PGL₂ × PGL₂` (bipartite) and common Möbius invariance of `sBKPc 0` on `ℤ³` and `ℤ⁴`.

2. **Exact Level-Twist Solution Transport (`GL₂(K)` Action)**
   * `isLatticeSol3D_sBKPγ_sq_iff` and `isLatticeSol4D_sBKPγ_sq_iff`: for any `M : GL (Fin 2) K`,
     `f p = gl2Act (M ^ (-level p)) (u p)` solves `sBKPγ (gl2Tuple (M ^ 2))` iff `u` solves
     `sBKPc 0` (under explicit pole-avoidance hypotheses).
   * Unconditional specializations (no pole hypotheses needed):
     - `isLatticeSol3D_BKPmu_iff` for torus twists `BKP_μ` (`μ ≠ 0`),
     - `isLatticeSol3D_sBKPc_two_mul_iff` and `isLatticeSol3D_sBKPc_iff` for confluent affine-drift
       twists `sBKPc τ`.
   * `exists_gl2_sq_eq` and `exists_gl2_sqrt_sBKPγ`: over `[IsAlgClosed K] [CharZero K]`, every
     invertible `γ` admits an exact square root `M : GL (Fin 2) K` with `gl2Tuple (M ^ 2) = γ`,
     transporting all solutions of `sBKPc 0` to solutions of `sBKPγ γ`.

3. **4D Discrete BKP `τ`-Function → 3D Schwarzian BKP `φ` Bridge (and 5D → 4D Lift)**
   * `isLatticeSol3D_sBKP0_of_bkp4D`: for any nonvanishing 4D discrete BKP solution `τ` of
     `u0MiwaPoly 1 (-1)`, the ratio `φ(i, j, k) = τ(i, j, k, 1) / τ(i, j, k, 0)` solves `sBKPc 0`
     on `ℤ³`.
   * `isLatticeSol4D_sBKP0_of_bkp5D`: lifting one dimension higher yields global `ℤ⁴` solutions of
     `sBKPc 0`.

4. **Explicit Non-Trivial `ℤ³` and `ℤ⁴` Solutions of `sBKP` and Every Level Twist `sBKP^γ`**
   * Affine & Möbius-rational solutions (`isLatticeSol3D_sBKP0_affine`,
     `isLatticeSol4D_sBKP0_affine`, `isLatticeSol3D_sBKP0_mobiusAffine`).
   * Exponential / plane-wave solutions (`isLatticeSol3D_sBKP0_exp`, `isLatticeSol4D_sBKP0_exp`).
   * Explicit 3D and 4D discrete BKP and Schwarzian BKP 1-solitons (`isLatticeSol3D_bkp_oneSoliton`,
     `isLatticeSol4D_bkp_oneSoliton`, `isLatticeSol3D_sBKP0_oneSoliton`,
     `isLatticeSol4D_sBKP0_oneSoliton`), transported to `sBKPγ (gl2Tuple (M ^ 2))`, `BKP_μ`, and
     `sBKPc (2 * a)`, plus an explicit pole-free, genuinely 3D rational witness over `ℚ`
     (`sBKPOneSoliton3D_rat_witness`).

5. **Auto-Bäcklund Transformation from 4D Consistency**
   * `schwarzianBKP_fourCube_all_eight_faces` and `schwarzianBKP_fourCube_top_unique`: on any
     regular 4-cube seed `v : Initial K` (`v.SchwarzianRegular`), the solved weight-three vertices
     and common top `v.schwarzianTop` satisfy all eight 3D `sBKPc 0` face equations simultaneously.
   * `sBKP0_oneSoliton_autoBacklund`, `BKPmu_oneSoliton_autoBacklund`,
     `sBKPc_two_mul_oneSoliton_autoBacklund`: explicit global auto-Bäcklund pairs of 1-solitons.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2SolutionTheory

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.SchwarzianBKP
open IntegrableSystems.CubeType.ConfluentSBKP
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2ListLevelTwist
open IntegrableSystems.CubeType.O2ConjSInfra

noncomputable section

/-! ## Section 1: Inscribed-tetrahedron cross-ratio theorem and Möbius invariance -/

section CrossRatioAndMobius

variable {K : Type*} [Field K]

/-- The 4-point cross-ratio `(a - b)(c - d) / ((b - c)(d - a))`, ordered to match the odd
tetrahedron `(f 1, f 3, f 2, f 7)` and even tetrahedron `(f 0, f 5, f 4, f 6)` of `S8`. -/
def crossRatio (a b c d : K) : K :=
  ((a - b) * (c - d)) / ((b - c) * (d - a))

/-- `sBKPc 0` evaluates identically to the weight-ordered Schwarzian BKP polynomial `S8`. -/
theorem eval_sBKP0_eq_S8 (x : Fin 8 → K) :
    eval x (sBKPc (0 : K)) = S8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) := by
  rw [eval_sBKPc_zero]
  rfl

/-- **Inscribed-tetrahedron cross-ratio characterization of Schwarzian BKP**
(Konopelchenko–Schief 2002): away from the four coincidence poles, `sBKPc 0` vanishes iff the
cross-ratio of the odd tetrahedron `{1, 2, 3, 7}` equals the cross-ratio of the even tetrahedron
`{0, 4, 5, 6}`. -/
theorem sBKP0_iff_crossRatio_eq (f : Fin 8 → K)
    (h32 : f 3 ≠ f 2) (h71 : f 7 ≠ f 1) (h54 : f 5 ≠ f 4) (h60 : f 6 ≠ f 0) :
    eval f (sBKPc (0 : K)) = 0 ↔
      crossRatio (f 1) (f 3) (f 2) (f 7) = crossRatio (f 0) (f 5) (f 4) (f 6) := by
  have hodd : (f 3 - f 2) * (f 7 - f 1) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h32) (sub_ne_zero.mpr h71)
  have heven : (f 5 - f 4) * (f 6 - f 0) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h54) (sub_ne_zero.mpr h60)
  rw [eval_sBKP0_eq_S8, S8, crossRatio, crossRatio, div_eq_div_iff hodd heven, sub_eq_zero]
  constructor <;> intro h <;> linear_combination h

/-- Difference of two Möbius images: `g(x) - g(y) = det(g) (x - y) / (den(g, x) den(g, y))`. -/
theorem mobiusApply_sub (g : K × K × K × K) {x y : K}
    (hx : mobiusDen g x ≠ 0) (hy : mobiusDen g y ≠ 0) :
    mobiusApply g x - mobiusApply g y =
      gdet g * (x - y) / (mobiusDen g x * mobiusDen g y) := by
  obtain ⟨a, b, c, d⟩ := g
  simp only [mobiusApply, mobiusDen, gdet] at hx hy ⊢
  rw [div_sub_div _ _ hx hy]
  congr 1
  ring

/-- **Möbius invariance of the 4-point cross-ratio**: for any invertible Möbius transformation
avoiding the poles at `a, b, c, d`, the cross-ratio is preserved. -/
theorem crossRatio_mobiusApply {g : K × K × K × K} (hg : gdet g ≠ 0) {a b c d : K}
    (ha : mobiusDen g a ≠ 0) (hb : mobiusDen g b ≠ 0)
    (hc : mobiusDen g c ≠ 0) (hd : mobiusDen g d ≠ 0) :
    crossRatio (mobiusApply g a) (mobiusApply g b) (mobiusApply g c) (mobiusApply g d) =
      crossRatio a b c d := by
  unfold crossRatio
  rw [mobiusApply_sub g ha hb, mobiusApply_sub g hc hd,
    mobiusApply_sub g hb hc, mobiusApply_sub g hd ha]
  by_cases hbc : b = c
  · subst hbc; simp
  by_cases hda : d = a
  · subst hda; simp
  have hbc' : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have hda' : d - a ≠ 0 := sub_ne_zero.mpr hda
  field_simp

/-- **Bipartite `PGL₂ × PGL₂` Möbius covariance of `sBKPc 0`**: applying `g₀` to the even
tetrahedron `{0, 4, 5, 6}` and `g₁` independently to the odd tetrahedron `{1, 2, 3, 7}` scales
`eval f (sBKPc 0)` by `(det g₀)² (det g₁)²` divided by the eight vertex denominators. -/
theorem eval_sBKP0_bipartiteMobius (g₀ g₁ : K × K × K × K) (f : Fin 8 → K)
    (h0 : mobiusDen g₀ (f 0) ≠ 0) (h1 : mobiusDen g₁ (f 1) ≠ 0)
    (h2 : mobiusDen g₁ (f 2) ≠ 0) (h3 : mobiusDen g₁ (f 3) ≠ 0)
    (h4 : mobiusDen g₀ (f 4) ≠ 0) (h5 : mobiusDen g₀ (f 5) ≠ 0)
    (h6 : mobiusDen g₀ (f 6) ≠ 0) (h7 : mobiusDen g₁ (f 7) ≠ 0) :
    eval ![mobiusApply g₀ (f 0), mobiusApply g₁ (f 1), mobiusApply g₁ (f 2),
          mobiusApply g₁ (f 3), mobiusApply g₀ (f 4), mobiusApply g₀ (f 5),
          mobiusApply g₀ (f 6), mobiusApply g₁ (f 7)] (sBKPc (0 : K)) =
      gdet g₀ ^ 2 * gdet g₁ ^ 2 * eval f (sBKPc (0 : K)) /
        (mobiusDen g₀ (f 0) * mobiusDen g₁ (f 1) * mobiusDen g₁ (f 2) * mobiusDen g₁ (f 3) *
          mobiusDen g₀ (f 4) * mobiusDen g₀ (f 5) * mobiusDen g₀ (f 6) * mobiusDen g₁ (f 7)) := by
  rw [eval_sBKP0_eq_S8, eval_sBKP0_eq_S8]
  simp only [S8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mobiusApply_sub g₁ h1 h3, mobiusApply_sub g₁ h2 h7,
    mobiusApply_sub g₀ h5 h4, mobiusApply_sub g₀ h6 h0,
    mobiusApply_sub g₀ h0 h5, mobiusApply_sub g₀ h4 h6,
    mobiusApply_sub g₁ h3 h2, mobiusApply_sub g₁ h7 h1]
  field_simp

/-- Common Möbius covariance of `sBKPc 0` on a single cube. -/
theorem eval_sBKP0_mobiusApply (g : K × K × K × K) (f : Fin 8 → K)
    (hden : ∀ v : Fin 8, mobiusDen g (f v) ≠ 0) :
    eval (fun v ↦ mobiusApply g (f v)) (sBKPc (0 : K)) =
      gdet g ^ 4 * eval f (sBKPc (0 : K)) / (∏ v : Fin 8, mobiusDen g (f v)) := by
  have hvec : (fun v ↦ mobiusApply g (f v)) =
      ![mobiusApply g (f 0), mobiusApply g (f 1), mobiusApply g (f 2), mobiusApply g (f 3),
        mobiusApply g (f 4), mobiusApply g (f 5), mobiusApply g (f 6), mobiusApply g (f 7)] := by
    ext v; fin_cases v <;> rfl
  rw [hvec, eval_sBKP0_bipartiteMobius g g f (hden 0) (hden 1) (hden 2) (hden 3)
    (hden 4) (hden 5) (hden 6) (hden 7)]
  have hprod : (∏ v : Fin 8, mobiusDen g (f v)) =
      mobiusDen g (f 0) * mobiusDen g (f 1) * mobiusDen g (f 2) * mobiusDen g (f 3) *
        mobiusDen g (f 4) * mobiusDen g (f 5) * mobiusDen g (f 6) * mobiusDen g (f 7) := by
    simp [Fin.prod_univ_eight]
  rw [hprod]
  ring

/-- **Common Möbius invariance of 3D lattice solutions of `sBKPc 0`**: if `g` is invertible and `u`
avoids its pole on `ℤ³`, then `mobiusApply g ∘ u` solves `sBKPc 0` iff `u` does. -/
theorem isLatticeSol3D_sBKP0_mobius_iff {g : K × K × K × K} (hg : gdet g ≠ 0)
    (u : ℤ × ℤ × ℤ → K) (hden : ∀ p : ℤ × ℤ × ℤ, mobiusDen g (u p) ≠ 0) :
    IsLatticeSol3D (sBKPc (0 : K)) (fun p ↦ mobiusApply g (u p)) ↔
      IsLatticeSol3D (sBKPc (0 : K)) u := by
  have hcube : ∀ i j k,
      cubeVertices3D (fun p ↦ mobiusApply g (u p)) i j k =
        fun v ↦ mobiusApply g (cubeVertices3D u i j k v) := by
    intro i j k; ext v; fin_cases v <;> rfl
  have hne : ∀ i j k, (∏ v : Fin 8, mobiusDen g (cubeVertices3D u i j k v)) ≠ 0 := by
    intro i j k
    refine Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_
    fin_cases v <;> exact hden _
  constructor <;> intro h i j k
  · have hi := h i j k
    rw [hcube, eval_sBKP0_mobiusApply g _ (fun v ↦ by fin_cases v <;> exact hden _),
      div_eq_zero_iff] at hi
    rcases hi with hnum | hzero
    · exact (mul_eq_zero.mp hnum).resolve_left (pow_ne_zero 4 hg)
    · exact absurd hzero (hne i j k)
  · rw [hcube, eval_sBKP0_mobiusApply g _ (fun v ↦ by fin_cases v <;> exact hden _),
      h i j k, mul_zero, zero_div]

/-- **Common Möbius invariance of 4D lattice solutions of `sBKPc 0`**. -/
theorem isLatticeSol4D_sBKP0_mobius_iff {g : K × K × K × K} (hg : gdet g ≠ 0)
    (U : ℤ × ℤ × ℤ × ℤ → K) (hden : ∀ p : ℤ × ℤ × ℤ × ℤ, mobiusDen g (U p) ≠ 0) :
    IsLatticeSol4D (sBKPc (0 : K)) (fun p ↦ mobiusApply g (U p)) ↔
      IsLatticeSol4D (sBKPc (0 : K)) U := by
  simp only [IsLatticeSol4D]
  refine and_congr (forall_congr' fun l ↦ ?_)
    (and_congr (forall_congr' fun k ↦ ?_)
      (and_congr (forall_congr' fun j ↦ ?_) (forall_congr' fun i ↦ ?_)))
  · exact isLatticeSol3D_sBKP0_mobius_iff hg _ fun p ↦ hden (p.1, p.2.1, p.2.2, l)
  · exact isLatticeSol3D_sBKP0_mobius_iff hg _ fun p ↦ hden (p.1, p.2.1, k, p.2.2)
  · exact isLatticeSol3D_sBKP0_mobius_iff hg _ fun p ↦ hden (p.1, j, p.2.1, p.2.2)
  · exact isLatticeSol3D_sBKP0_mobius_iff hg _ fun p ↦ hden (i, p.1, p.2.1, p.2.2)

/-- **Checkerboard (bipartite) `PGL₂ × PGL₂` Möbius invariance of `sBKPc 0` on `ℤ³`**: applying `g₀`
at even-parity lattice sites `i + j + k` and `g₁` at odd-parity lattice sites preserves solutions of
`sBKPc 0`. -/
theorem isLatticeSol3D_sBKP0_checkerboardMobius_iff {g₀ g₁ : K × K × K × K}
    (hg₀ : gdet g₀ ≠ 0) (hg₁ : gdet g₁ ≠ 0) (u : ℤ × ℤ × ℤ → K)
    (hden : ∀ p : ℤ × ℤ × ℤ,
      mobiusDen (if Even (p.1 + p.2.1 + p.2.2) then g₀ else g₁) (u p) ≠ 0) :
    IsLatticeSol3D (sBKPc (0 : K))
        (fun p ↦ mobiusApply (if Even (p.1 + p.2.1 + p.2.2) then g₀ else g₁) (u p)) ↔
      IsLatticeSol3D (sBKPc (0 : K)) u := by
  set F : ℤ × ℤ × ℤ → K :=
    fun p ↦ mobiusApply (if Even (p.1 + p.2.1 + p.2.2) then g₀ else g₁) (u p)
  have hpoint : ∀ i j k : ℤ, eval (cubeVertices3D F i j k) (sBKPc (0 : K)) = 0 ↔
      eval (cubeVertices3D u i j k) (sBKPc (0 : K)) = 0 := by
    intro i j k
    set n : ℤ := i + j + k
    have hn1 : (i + 1) + j + k = n + 1 := by ring
    have hn2 : i + (j + 1) + k = n + 1 := by ring
    have hn3 : i + j + (k + 1) = n + 1 := by ring
    have hn4 : (i + 1) + (j + 1) + k = n + 2 := by ring
    have hn5 : (i + 1) + j + (k + 1) = n + 2 := by ring
    have hn6 : i + (j + 1) + (k + 1) = n + 2 := by ring
    have hn7 : (i + 1) + (j + 1) + (k + 1) = n + 3 := by ring
    by_cases he : Even n
    · have he1 : ¬ Even (n + 1) := by rw [Int.even_add_one]; exact not_not.mpr he
      have he2 : Even (n + 2) := by
        rw [show n + 2 = n + 1 + 1 by ring, Int.even_add_one]; exact he1
      have he3 : ¬ Even (n + 3) := by
        rw [show n + 3 = n + 2 + 1 by ring, Int.even_add_one]; exact not_not.mpr he2
      have h0 : mobiusDen g₀ (u (i, j, k)) ≠ 0 := by simpa [n, he] using hden (i, j, k)
      have h1 : mobiusDen g₁ (u (i + 1, j, k)) ≠ 0 := by
        simpa [hn1, he1] using hden (i + 1, j, k)
      have h2 : mobiusDen g₁ (u (i, j + 1, k)) ≠ 0 := by
        simpa [hn2, he1] using hden (i, j + 1, k)
      have h3 : mobiusDen g₁ (u (i, j, k + 1)) ≠ 0 := by
        simpa [hn3, he1] using hden (i, j, k + 1)
      have h4 : mobiusDen g₀ (u (i + 1, j + 1, k)) ≠ 0 := by
        simpa [hn4, he2] using hden (i + 1, j + 1, k)
      have h5 : mobiusDen g₀ (u (i + 1, j, k + 1)) ≠ 0 := by
        simpa [hn5, he2] using hden (i + 1, j, k + 1)
      have h6 : mobiusDen g₀ (u (i, j + 1, k + 1)) ≠ 0 := by
        simpa [hn6, he2] using hden (i, j + 1, k + 1)
      have h7 : mobiusDen g₁ (u (i + 1, j + 1, k + 1)) ≠ 0 := by
        simpa [hn7, he3] using hden (i + 1, j + 1, k + 1)
      have hvec : cubeVertices3D F i j k =
          ![mobiusApply g₀ (cubeVertices3D u i j k 0),
            mobiusApply g₁ (cubeVertices3D u i j k 1),
            mobiusApply g₁ (cubeVertices3D u i j k 2),
            mobiusApply g₁ (cubeVertices3D u i j k 3),
            mobiusApply g₀ (cubeVertices3D u i j k 4),
            mobiusApply g₀ (cubeVertices3D u i j k 5),
            mobiusApply g₀ (cubeVertices3D u i j k 6),
            mobiusApply g₁ (cubeVertices3D u i j k 7)] := by
        ext v; fin_cases v <;>
          simp [cubeVertices3D, F, n, hn1, hn2, hn3, hn4, hn5, hn6, hn7, he, he1, he2, he3]
      rw [hvec, eval_sBKP0_bipartiteMobius g₀ g₁ (cubeVertices3D u i j k)
        h0 h1 h2 h3 h4 h5 h6 h7]
      have hdenP : mobiusDen g₀ (cubeVertices3D u i j k 0) *
          mobiusDen g₁ (cubeVertices3D u i j k 1) * mobiusDen g₁ (cubeVertices3D u i j k 2) *
          mobiusDen g₁ (cubeVertices3D u i j k 3) * mobiusDen g₀ (cubeVertices3D u i j k 4) *
          mobiusDen g₀ (cubeVertices3D u i j k 5) * mobiusDen g₀ (cubeVertices3D u i j k 6) *
          mobiusDen g₁ (cubeVertices3D u i j k 7) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero h0 h1) h2) h3) h4) h5) h6) h7
      have hdetP : gdet g₀ ^ 2 * gdet g₁ ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hg₀) (pow_ne_zero 2 hg₁)
      rw [div_eq_zero_iff, mul_eq_zero]
      simp only [hdenP, hdetP, false_or, or_false]
    · have he1 : Even (n + 1) := by rw [Int.even_add_one]; exact he
      have he2 : ¬ Even (n + 2) := by
        rw [show n + 2 = n + 1 + 1 by ring, Int.even_add_one]; exact not_not.mpr he1
      have he3 : Even (n + 3) := by
        rw [show n + 3 = n + 2 + 1 by ring, Int.even_add_one]; exact he2
      have h0 : mobiusDen g₁ (u (i, j, k)) ≠ 0 := by simpa [n, he] using hden (i, j, k)
      have h1 : mobiusDen g₀ (u (i + 1, j, k)) ≠ 0 := by
        simpa [hn1, he1] using hden (i + 1, j, k)
      have h2 : mobiusDen g₀ (u (i, j + 1, k)) ≠ 0 := by
        simpa [hn2, he1] using hden (i, j + 1, k)
      have h3 : mobiusDen g₀ (u (i, j, k + 1)) ≠ 0 := by
        simpa [hn3, he1] using hden (i, j, k + 1)
      have h4 : mobiusDen g₁ (u (i + 1, j + 1, k)) ≠ 0 := by
        simpa [hn4, he2] using hden (i + 1, j + 1, k)
      have h5 : mobiusDen g₁ (u (i + 1, j, k + 1)) ≠ 0 := by
        simpa [hn5, he2] using hden (i + 1, j, k + 1)
      have h6 : mobiusDen g₁ (u (i, j + 1, k + 1)) ≠ 0 := by
        simpa [hn6, he2] using hden (i, j + 1, k + 1)
      have h7 : mobiusDen g₀ (u (i + 1, j + 1, k + 1)) ≠ 0 := by
        simpa [hn7, he3] using hden (i + 1, j + 1, k + 1)
      have hvec : cubeVertices3D F i j k =
          ![mobiusApply g₁ (cubeVertices3D u i j k 0),
            mobiusApply g₀ (cubeVertices3D u i j k 1),
            mobiusApply g₀ (cubeVertices3D u i j k 2),
            mobiusApply g₀ (cubeVertices3D u i j k 3),
            mobiusApply g₁ (cubeVertices3D u i j k 4),
            mobiusApply g₁ (cubeVertices3D u i j k 5),
            mobiusApply g₁ (cubeVertices3D u i j k 6),
            mobiusApply g₀ (cubeVertices3D u i j k 7)] := by
        ext v; fin_cases v <;>
          simp [cubeVertices3D, F, n, hn1, hn2, hn3, hn4, hn5, hn6, hn7, he, he1, he2, he3]
      rw [hvec, eval_sBKP0_bipartiteMobius g₁ g₀ (cubeVertices3D u i j k)
        h0 h1 h2 h3 h4 h5 h6 h7]
      have hdenP : mobiusDen g₁ (cubeVertices3D u i j k 0) *
          mobiusDen g₀ (cubeVertices3D u i j k 1) * mobiusDen g₀ (cubeVertices3D u i j k 2) *
          mobiusDen g₀ (cubeVertices3D u i j k 3) * mobiusDen g₁ (cubeVertices3D u i j k 4) *
          mobiusDen g₁ (cubeVertices3D u i j k 5) * mobiusDen g₁ (cubeVertices3D u i j k 6) *
          mobiusDen g₀ (cubeVertices3D u i j k 7) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero h0 h1) h2) h3) h4) h5) h6) h7
      have hdetP : gdet g₁ ^ 2 * gdet g₀ ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hg₁) (pow_ne_zero 2 hg₀)
      rw [div_eq_zero_iff, mul_eq_zero]
      simp only [hdenP, hdetP, false_or, or_false]
  exact forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun k ↦ hpoint i j k

end CrossRatioAndMobius

/-! ## Section 2: `GL₂(K)` action and exact level-twist solution transport -/

section LevelTwistTransport

variable {K : Type*} [Field K]

/-- Extract the 4-tuple `(a, b, c, d)` of entries of a `2 × 2` invertible matrix `M ∈ GL₂(K)`. -/
def gl2Tuple (M : Matrix.GeneralLinearGroup (Fin 2) K) : K × K × K × K :=
  (M.1 0 0, M.1 0 1, M.1 1 0, M.1 1 1)

/-- Fractional linear action of `M ∈ GL₂(K)` on `K`. -/
def gl2Act (M : Matrix.GeneralLinearGroup (Fin 2) K) (x : K) : K :=
  mobiusApply (gl2Tuple M) x

/-- Denominator `c x + d` of `gl2Act M x`. -/
def gl2Den (M : Matrix.GeneralLinearGroup (Fin 2) K) (x : K) : K :=
  mobiusDen (gl2Tuple M) x

/-- Construct an element of `GL (Fin 2) K` from a 4-tuple `g` with `gdet g ≠ 0`. -/
def mkGL2 (g : K × K × K × K) (hg : gdet g ≠ 0) : Matrix.GeneralLinearGroup (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (gmat g) (by rwa [det_gmat])

theorem gmat_gl2Tuple (M : Matrix.GeneralLinearGroup (Fin 2) K) :
    gmat (gl2Tuple M) = M.1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem gl2Tuple_mkGL2 (g : K × K × K × K) (hg : gdet g ≠ 0) :
    gl2Tuple (mkGL2 g hg) = g := by
  obtain ⟨a, b, c, d⟩ := g
  simp [gl2Tuple, mkGL2, gmat]

theorem gdet_gl2Tuple_ne_zero (M : Matrix.GeneralLinearGroup (Fin 2) K) :
    gdet (gl2Tuple M) ≠ 0 := by
  rw [← det_gmat, gmat_gl2Tuple]
  exact Matrix.GeneralLinearGroup.det_ne_zero M

theorem gl2Tuple_one : gl2Tuple (1 : Matrix.GeneralLinearGroup (Fin 2) K) = (1, 0, 0, 1) := by
  simp [gl2Tuple]

theorem gl2Tuple_mul (M N : Matrix.GeneralLinearGroup (Fin 2) K) :
    gl2Tuple (M * N) = gmul (gl2Tuple M) (gl2Tuple N) := by
  apply gmat_injective
  rw [gmat_gl2Tuple, gmat_gmul, gmat_gl2Tuple, gmat_gl2Tuple]
  rfl

theorem gl2Tuple_inv (M : Matrix.GeneralLinearGroup (Fin 2) K) :
    let d := gdet (gl2Tuple M)
    let adj := gadj (gl2Tuple M)
    gl2Tuple M⁻¹ = (d⁻¹ * adj.1, d⁻¹ * adj.2.1, d⁻¹ * adj.2.2.1, d⁻¹ * adj.2.2.2) := by
  intro d adj
  have hd : d ≠ 0 := gdet_gl2Tuple_ne_zero M
  apply gmat_injective
  rw [gmat_gl2Tuple]
  have hmul : gmat (d⁻¹ * adj.1, d⁻¹ * adj.2.1, d⁻¹ * adj.2.2.1, d⁻¹ * adj.2.2.2) * M.1 = 1 := by
    rw [← gmat_gl2Tuple M]
    have hsmul : gmat (d⁻¹ * adj.1, d⁻¹ * adj.2.1, d⁻¹ * adj.2.2.1, d⁻¹ * adj.2.2.2) =
        d⁻¹ • gmat adj := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [gmat]
    rw [hsmul, Matrix.smul_mul, gmat_gadj, Matrix.adjugate_mul, det_gmat, smul_smul,
      inv_mul_cancel₀ hd, one_smul]
  have hinv : M⁻¹.1 * M.1 = 1 := by
    change (M⁻¹ * M : Matrix.GeneralLinearGroup (Fin 2) K).1 = 1
    simp
  have hM : IsUnit M.1 := M.isUnit
  have heq : M⁻¹.1 = gmat (d⁻¹ * adj.1, d⁻¹ * adj.2.1, d⁻¹ * adj.2.2.1, d⁻¹ * adj.2.2.2) :=
    hM.mul_left_inj.mp (hinv.trans hmul.symm)
  exact heq

@[simp] theorem gl2Den_one (x : K) : gl2Den (1 : Matrix.GeneralLinearGroup (Fin 2) K) x = 1 := by
  simp [gl2Den, mobiusDen, gl2Tuple_one]

@[simp] theorem gl2Act_one (x : K) : gl2Act (1 : Matrix.GeneralLinearGroup (Fin 2) K) x = x := by
  simp [gl2Act, mobiusApply, gl2Tuple_one]

theorem mobiusApply_smul {k : K} (hk : k ≠ 0) (g : K × K × K × K) (x : K) :
    mobiusApply (k * g.1, k * g.2.1, k * g.2.2.1, k * g.2.2.2) x = mobiusApply g x := by
  obtain ⟨a, b, c, d⟩ := g
  simp only [mobiusApply]
  have h1 : k * a * x + k * b = k * (a * x + b) := by ring
  have h2 : k * c * x + k * d = k * (c * x + d) := by ring
  rw [h1, h2, mul_div_mul_left _ _ hk]

theorem mobiusDen_smul (k : K) (g : K × K × K × K) (x : K) :
    mobiusDen (k * g.1, k * g.2.1, k * g.2.2.1, k * g.2.2.2) x = k * mobiusDen g x := by
  obtain ⟨a, b, c, d⟩ := g
  simp only [mobiusDen]; ring

theorem mobiusApply_gadj_gl2Tuple (M : Matrix.GeneralLinearGroup (Fin 2) K) (x : K) :
    mobiusApply (gadj (gl2Tuple M)) x = gl2Act M⁻¹ x := by
  rw [gl2Act, gl2Tuple_inv, mobiusApply_smul (inv_ne_zero (gdet_gl2Tuple_ne_zero M))]

theorem mobiusDen_gadj_gl2Tuple (M : Matrix.GeneralLinearGroup (Fin 2) K) (x : K) :
    mobiusDen (gadj (gl2Tuple M)) x = gdet (gl2Tuple M) * gl2Den M⁻¹ x := by
  rw [gl2Den, gl2Tuple_inv, mobiusDen_smul, ← mul_assoc,
    mul_inv_cancel₀ (gdet_gl2Tuple_ne_zero M), one_mul]

/-- Multiplicativity of `gl2Den`: `den(M N, x) = den(M, N • x) * den(N, x)`. -/
theorem gl2Den_mul (M N : Matrix.GeneralLinearGroup (Fin 2) K) {x : K}
    (hN : gl2Den N x ≠ 0) :
    gl2Den (M * N) x = gl2Den M (gl2Act N x) * gl2Den N x := by
  rw [gl2Den, gl2Den, gl2Den, gl2Act, gl2Tuple_mul]
  rw [gl2Den] at hN
  generalize gl2Tuple M = gM
  generalize gl2Tuple N = gN at hN ⊢
  obtain ⟨a, b, c, d⟩ := gM
  obtain ⟨u, v, w, z⟩ := gN
  simp only [mobiusDen, mobiusApply, gmul] at hN ⊢
  calc (c * u + d * w) * x + (c * v + d * z)
      = c * (u * x + v) + d * (w * x + z) := by ring
    _ = c * ((u * x + v) / (w * x + z) * (w * x + z)) + d * (w * x + z) := by
          rw [div_mul_cancel₀ _ hN]
    _ = (c * ((u * x + v) / (w * x + z)) + d) * (w * x + z) := by ring

/-- Associativity of the fractional linear `GL₂(K)` action away from poles. -/
theorem gl2Act_mul (M N : Matrix.GeneralLinearGroup (Fin 2) K) {x : K}
    (hN : gl2Den N x ≠ 0) (hM : gl2Den M (gl2Act N x) ≠ 0) :
    gl2Act (M * N) x = gl2Act M (gl2Act N x) := by
  have hMN : gl2Den (M * N) x ≠ 0 := by
    rw [gl2Den_mul M N hN]; exact mul_ne_zero hM hN
  rw [gl2Act, gl2Act, gl2Act, gl2Tuple_mul]
  rw [gl2Den, gl2Tuple_mul] at hMN
  rw [gl2Den, gl2Act] at hM
  rw [gl2Den] at hN
  generalize gl2Tuple M = gM at hM hMN ⊢
  generalize gl2Tuple N = gN at hN hM hMN ⊢
  obtain ⟨a, b, c, d⟩ := gM
  obtain ⟨u, v, w, z⟩ := gN
  simp only [mobiusApply, mobiusDen, gmul] at hN hM hMN ⊢
  rw [div_eq_div_iff hMN hM]
  have h1 : (a * ((u * x + v) / (w * x + z)) + b) * (w * x + z) =
      (a * u + b * w) * x + (a * v + b * z) := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hN]; ring
  have h2 : (c * ((u * x + v) / (w * x + z)) + d) * (w * x + z) =
      (c * u + d * w) * x + (c * v + d * z) := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hN]; ring
  have hmul :
      (((a * u + b * w) * x + (a * v + b * z)) * (c * ((u * x + v) / (w * x + z)) + d) -
        (a * ((u * x + v) / (w * x + z)) + b) * ((c * u + d * w) * x + (c * v + d * z))) *
        (w * x + z) = 0 := by
    calc (((a * u + b * w) * x + (a * v + b * z)) * (c * ((u * x + v) / (w * x + z)) + d) -
          (a * ((u * x + v) / (w * x + z)) + b) * ((c * u + d * w) * x + (c * v + d * z))) *
          (w * x + z)
        = ((a * u + b * w) * x + (a * v + b * z)) *
            ((c * ((u * x + v) / (w * x + z)) + d) * (w * x + z)) -
          ((a * ((u * x + v) / (w * x + z)) + b) * (w * x + z)) *
            ((c * u + d * w) * x + (c * v + d * z)) := by ring
      _ = 0 := by rw [h1, h2]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hN)

/-- If `N` avoids a pole at `x`, then `N⁻¹` automatically avoids a pole at `N • x`. -/
theorem gl2Den_inv_act (N : Matrix.GeneralLinearGroup (Fin 2) K) {x : K}
    (hN : gl2Den N x ≠ 0) : gl2Den N⁻¹ (gl2Act N x) ≠ 0 := by
  intro h0
  have h1 := gl2Den_mul N⁻¹ N hN
  rw [inv_mul_cancel, gl2Den_one, h0, zero_mul] at h1
  exact one_ne_zero h1

/-- Left cancellation `N⁻¹ • (N • x) = x` whenever `den(N, x) ≠ 0`. -/
theorem gl2Act_inv_cancel_left (N : Matrix.GeneralLinearGroup (Fin 2) K) {x : K}
    (hN : gl2Den N x ≠ 0) : gl2Act N⁻¹ (gl2Act N x) = x := by
  rw [← gl2Act_mul N⁻¹ N hN (gl2Den_inv_act N hN), inv_mul_cancel, gl2Act_one]

/-- Right cancellation `N • (N⁻¹ • x) = x` whenever `den(N⁻¹, x) ≠ 0`. -/
theorem gl2Act_inv_cancel_right (N : Matrix.GeneralLinearGroup (Fin 2) K) {x : K}
    (hN : gl2Den N⁻¹ x ≠ 0) : gl2Act N (gl2Act N⁻¹ x) = x := by
  have h := gl2Act_inv_cancel_left N⁻¹ hN
  simpa using h

/-- Explicit factorization of `eval x (sBKPγ γ)` through `sBKPc 0` evaluated at
`(γ⁻¹ • x₀, x₁, …, x₆, γ • x₇)`. -/
theorem eval_sBKPγ_eq_mul_sBKP0 (γ : K × K × K × K) (x : Fin 8 → K)
    (h7 : mobiusDen γ (x 7) ≠ 0) (h0 : mobiusDen (gadj γ) (x 0) ≠ 0) :
    eval x (sBKPγ γ) =
      mobiusDen γ (x 7) * mobiusDen (gadj γ) (x 0) *
        eval ![mobiusApply (gadj γ) (x 0), x 1, x 2, x 3, x 4, x 5, x 6,
          mobiusApply γ (x 7)] (sBKPc (0 : K)) := by
  obtain ⟨a, b, c, d⟩ := γ
  rw [eval_sBKPγ, eval_sBKP0_eq_S8]
  simp only [S8, mobiusDen, mobiusApply, gadj,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h7 h0 ⊢
  set y7 : K := (a * x 7 + b) / (c * x 7 + d)
  set y0 : K := (d * x 0 + -b) / (-c * x 0 + a)
  have hy7 : y7 * (c * x 7 + d) = a * x 7 + b := div_mul_cancel₀ _ h7
  have hy0 : y0 * (-c * x 0 + a) = d * x 0 - b := by
    rw [show d * x 0 - b = d * x 0 + -b by ring]; exact div_mul_cancel₀ _ h0
  calc (x 1 - x 3) * (x 2 * (c * x 7 + d) - (a * x 7 + b)) * (x 5 - x 4) *
          (x 6 * (-c * x 0 + a) - (d * x 0 - b)) -
        ((d * x 0 - b) - x 5 * (-c * x 0 + a)) * (x 4 - x 6) * (x 3 - x 2) *
          ((a * x 7 + b) - x 1 * (c * x 7 + d))
      = (x 1 - x 3) * (x 2 * (c * x 7 + d) - y7 * (c * x 7 + d)) * (x 5 - x 4) *
          (x 6 * (-c * x 0 + a) - y0 * (-c * x 0 + a)) -
        (y0 * (-c * x 0 + a) - x 5 * (-c * x 0 + a)) * (x 4 - x 6) * (x 3 - x 2) *
          (y7 * (c * x 7 + d) - x 1 * (c * x 7 + d)) := by rw [hy7, hy0]
    _ = (c * x 7 + d) * (-c * x 0 + a) *
          ((x 1 - x 3) * (x 2 - y7) * (x 5 - x 4) * (x 6 - y0) -
            (y0 - x 5) * (x 4 - x 6) * (x 3 - x 2) * (y7 - x 1)) := by ring

/-- The lattice level `i + j + k` on `ℤ³`. -/
def level3 (p : ℤ × ℤ × ℤ) : ℤ := p.1 + p.2.1 + p.2.2

/-- The lattice level `i + j + k + l` on `ℤ⁴`. -/
def level4 (p : ℤ × ℤ × ℤ × ℤ) : ℤ := p.1 + p.2.1 + p.2.2.1 + p.2.2.2

/-- **Master Level-Twist Solution Transport Theorem (3D)**:
For ANY `M : GL (Fin 2) K` and ANY field `u : ℤ³ → K`, setting
`f p = gl2Act (M ^ (-level3 p)) (u p)` transports solutions between standard Schwarzian BKP
`sBKPc 0` and the level twist `sBKPγ (gl2Tuple (M ^ 2))`, provided the level-twist denominators
avoid zero. -/
theorem isLatticeSol3D_sBKPγ_sq_iff (M : Matrix.GeneralLinearGroup (Fin 2) K)
    (u : ℤ × ℤ × ℤ → K)
    (hden : ∀ p : ℤ × ℤ × ℤ, gl2Den (M ^ (-level3 p)) (u p) ≠ 0)
    (hden_up : ∀ p : ℤ × ℤ × ℤ,
      gl2Den (M ^ (2 : ℤ)) (gl2Act (M ^ (-level3 p)) (u p)) ≠ 0)
    (hden_dn : ∀ p : ℤ × ℤ × ℤ,
      gl2Den (M ^ (-2 : ℤ)) (gl2Act (M ^ (-level3 p)) (u p)) ≠ 0) :
    IsLatticeSol3D (sBKPγ (gl2Tuple (M ^ 2)))
        (fun p ↦ gl2Act (M ^ (-level3 p)) (u p)) ↔
      IsLatticeSol3D (sBKPc (0 : K)) u := by
  set f : ℤ × ℤ × ℤ → K := fun p ↦ gl2Act (M ^ (-level3 p)) (u p)
  have hM2z : (M ^ (2 : ℤ)) = M ^ 2 := zpow_ofNat M 2
  have hM2inv : (M ^ 2)⁻¹ = M ^ (-2 : ℤ) := by rw [← hM2z, zpow_neg]
  have hpoint : ∀ i j k : ℤ,
      eval (cubeVertices3D f i j k) (sBKPγ (gl2Tuple (M ^ 2))) = 0 ↔
        eval (cubeVertices3D u i j k) (sBKPc (0 : K)) = 0 := by
    intro i j k
    set n : ℤ := i + j + k
    have hl0 : level3 (i, j, k) = n := rfl
    have hl1 : level3 (i + 1, j, k) = n + 1 := by simp [level3, n]; ring
    have hl2 : level3 (i, j + 1, k) = n + 1 := by simp [level3, n]; ring
    have hl3 : level3 (i, j, k + 1) = n + 1 := by simp [level3, n]; ring
    have hl4 : level3 (i + 1, j + 1, k) = n + 2 := by simp [level3, n]; ring
    have hl5 : level3 (i + 1, j, k + 1) = n + 2 := by simp [level3, n]; ring
    have hl6 : level3 (i, j + 1, k + 1) = n + 2 := by simp [level3, n]; ring
    have hl7 : level3 (i + 1, j + 1, k + 1) = n + 3 := by simp [level3, n]; ring
    -- Denominators for `sBKPγ (gl2Tuple (M ^ 2))` at vertices 7 and 0
    have h7 : mobiusDen (gl2Tuple (M ^ 2)) (f (i + 1, j + 1, k + 1)) ≠ 0 := by
      have := hden_up (i + 1, j + 1, k + 1)
      rwa [hM2z] at this
    have h0_inv : gl2Den (M ^ 2)⁻¹ (f (i, j, k)) ≠ 0 := by
      rw [hM2inv]
      exact hden_dn (i, j, k)
    have h0 : mobiusDen (gadj (gl2Tuple (M ^ 2))) (f (i, j, k)) ≠ 0 := by
      rw [mobiusDen_gadj_gl2Tuple]
      exact mul_ne_zero (gdet_gl2Tuple_ne_zero (M ^ 2)) h0_inv
    -- Rewrite `eval (cubeVertices3D f i j k) (sBKPγ ...)` via `eval_sBKPγ_eq_mul_sBKP0`
    have hstep1 := eval_sBKPγ_eq_mul_sBKP0 (gl2Tuple (M ^ 2)) (cubeVertices3D f i j k) h7 h0
    -- Identify `y₀ = (M ^ 2)⁻¹ • f₀ = M^(-(n+2)) • u₀` and `y₇ = M^2 • f₇ = M^(-(n+1)) • u₇`
    have hy0_eq : mobiusApply (gadj (gl2Tuple (M ^ 2))) (f (i, j, k)) =
        gl2Act (M ^ (-(n + 2))) (u (i, j, k)) := by
      rw [mobiusApply_gadj_gl2Tuple, hM2inv]
      have hd0 : gl2Den (M ^ (-n)) (u (i, j, k)) ≠ 0 := by
        simpa only [hl0] using hden (i, j, k)
      have hd0' : gl2Den (M ^ (-2 : ℤ)) (gl2Act (M ^ (-n)) (u (i, j, k))) ≠ 0 := by
        simpa only [hl0] using hden_dn (i, j, k)
      calc gl2Act (M ^ (-2 : ℤ)) (f (i, j, k))
          = gl2Act (M ^ (-2 : ℤ)) (gl2Act (M ^ (-n)) (u (i, j, k))) := by simp only [f, hl0]
        _ = gl2Act (M ^ (-2 : ℤ) * M ^ (-n)) (u (i, j, k)) := (gl2Act_mul _ _ hd0 hd0').symm
        _ = gl2Act (M ^ (-(n + 2))) (u (i, j, k)) := by
            rw [← zpow_add]; congr 2; ring
    have hy0_den : gl2Den (M ^ (-(n + 2))) (u (i, j, k)) ≠ 0 := by
      have hd0 : gl2Den (M ^ (-n)) (u (i, j, k)) ≠ 0 := by
        simpa only [hl0] using hden (i, j, k)
      have hd0' : gl2Den (M ^ (-2 : ℤ)) (gl2Act (M ^ (-n)) (u (i, j, k))) ≠ 0 := by
        simpa only [hl0] using hden_dn (i, j, k)
      have hmul := gl2Den_mul (M ^ (-2 : ℤ)) (M ^ (-n)) hd0
      rw [← zpow_add, show (-2 : ℤ) + -n = -(n + 2) by ring] at hmul
      rw [hmul]
      exact mul_ne_zero hd0' hd0
    have hy7_eq : mobiusApply (gl2Tuple (M ^ 2)) (f (i + 1, j + 1, k + 1)) =
        gl2Act (M ^ (-(n + 1))) (u (i + 1, j + 1, k + 1)) := by
      have hd7 : gl2Den (M ^ (-(n + 3))) (u (i + 1, j + 1, k + 1)) ≠ 0 := by
        simpa only [hl7] using hden (i + 1, j + 1, k + 1)
      have hd7' : gl2Den (M ^ (2 : ℤ)) (gl2Act (M ^ (-(n + 3))) (u (i + 1, j + 1, k + 1))) ≠ 0 := by
        simpa only [hl7] using hden_up (i + 1, j + 1, k + 1)
      calc mobiusApply (gl2Tuple (M ^ 2)) (f (i + 1, j + 1, k + 1))
          = gl2Act (M ^ (2 : ℤ)) (gl2Act (M ^ (-(n + 3))) (u (i + 1, j + 1, k + 1))) := by
              rw [hM2z]; simp only [f, hl7, gl2Act]
        _ = gl2Act (M ^ (2 : ℤ) * M ^ (-(n + 3))) (u (i + 1, j + 1, k + 1)) :=
              (gl2Act_mul _ _ hd7 hd7').symm
        _ = gl2Act (M ^ (-(n + 1))) (u (i + 1, j + 1, k + 1)) := by
            rw [← zpow_add]; congr 2; ring
    have hy7_den : gl2Den (M ^ (-(n + 1))) (u (i + 1, j + 1, k + 1)) ≠ 0 := by
      have hd7 : gl2Den (M ^ (-(n + 3))) (u (i + 1, j + 1, k + 1)) ≠ 0 := by
        simpa only [hl7] using hden (i + 1, j + 1, k + 1)
      have hd7' : gl2Den (M ^ (2 : ℤ)) (gl2Act (M ^ (-(n + 3))) (u (i + 1, j + 1, k + 1))) ≠ 0 := by
        simpa only [hl7] using hden_up (i + 1, j + 1, k + 1)
      have hmul := gl2Den_mul (M ^ (2 : ℤ)) (M ^ (-(n + 3))) hd7
      rw [← zpow_add, show (2 : ℤ) + -(n + 3) = -(n + 1) by ring] at hmul
      rw [hmul]
      exact mul_ne_zero hd7' hd7
    -- Now every even vertex of the inner tuple is `M^(-(n+2)) • u_v`, and every odd vertex is `M^(-(n+1)) • u_v`!
    set g₀ := gl2Tuple (M ^ (-(n + 2)))
    set g₁ := gl2Tuple (M ^ (-(n + 1)))
    have hvec : ![mobiusApply (gadj (gl2Tuple (M ^ 2))) (cubeVertices3D f i j k 0),
          cubeVertices3D f i j k 1, cubeVertices3D f i j k 2, cubeVertices3D f i j k 3,
          cubeVertices3D f i j k 4, cubeVertices3D f i j k 5, cubeVertices3D f i j k 6,
          mobiusApply (gl2Tuple (M ^ 2)) (cubeVertices3D f i j k 7)] =
        ![mobiusApply g₀ (cubeVertices3D u i j k 0),
          mobiusApply g₁ (cubeVertices3D u i j k 1),
          mobiusApply g₁ (cubeVertices3D u i j k 2),
          mobiusApply g₁ (cubeVertices3D u i j k 3),
          mobiusApply g₀ (cubeVertices3D u i j k 4),
          mobiusApply g₀ (cubeVertices3D u i j k 5),
          mobiusApply g₀ (cubeVertices3D u i j k 6),
          mobiusApply g₁ (cubeVertices3D u i j k 7)] := by
      ext v
      fin_cases v
      · exact hy0_eq
      · change gl2Act (M ^ (-level3 (i + 1, j, k))) _ = gl2Act (M ^ (-(n + 1))) _; rw [hl1]; rfl
      · change gl2Act (M ^ (-level3 (i, j + 1, k))) _ = gl2Act (M ^ (-(n + 1))) _; rw [hl2]; rfl
      · change gl2Act (M ^ (-level3 (i, j, k + 1))) _ = gl2Act (M ^ (-(n + 1))) _; rw [hl3]; rfl
      · change gl2Act (M ^ (-level3 (i + 1, j + 1, k))) _ = gl2Act (M ^ (-(n + 2))) _; rw [hl4]; rfl
      · change gl2Act (M ^ (-level3 (i + 1, j, k + 1))) _ = gl2Act (M ^ (-(n + 2))) _; rw [hl5]; rfl
      · change gl2Act (M ^ (-level3 (i, j + 1, k + 1))) _ = gl2Act (M ^ (-(n + 2))) _; rw [hl6]; rfl
      · exact hy7_eq
    have hd1 : mobiusDen g₁ (cubeVertices3D u i j k 1) ≠ 0 := by
      simpa only [cubeVertices3D_1, g₁, gl2Den, hl1] using hden (i + 1, j, k)
    have hd2 : mobiusDen g₁ (cubeVertices3D u i j k 2) ≠ 0 := by
      simpa only [cubeVertices3D_2, g₁, gl2Den, hl2] using hden (i, j + 1, k)
    have hd3 : mobiusDen g₁ (cubeVertices3D u i j k 3) ≠ 0 := by
      simpa only [cubeVertices3D_3, g₁, gl2Den, hl3] using hden (i, j, k + 1)
    have hd4 : mobiusDen g₀ (cubeVertices3D u i j k 4) ≠ 0 := by
      simpa only [cubeVertices3D_4, g₀, gl2Den, hl4] using hden (i + 1, j + 1, k)
    have hd5 : mobiusDen g₀ (cubeVertices3D u i j k 5) ≠ 0 := by
      simpa only [cubeVertices3D_5, g₀, gl2Den, hl5] using hden (i + 1, j, k + 1)
    have hd6 : mobiusDen g₀ (cubeVertices3D u i j k 6) ≠ 0 := by
      simpa only [cubeVertices3D_6, g₀, gl2Den, hl6] using hden (i, j + 1, k + 1)
    rw [hstep1, hvec, eval_sBKP0_bipartiteMobius g₀ g₁ (cubeVertices3D u i j k)
      hy0_den hd1 hd2 hd3 hd4 hd5 hd6 hy7_den]
    have hpre : mobiusDen (gl2Tuple (M ^ 2)) (cubeVertices3D f i j k 7) *
        mobiusDen (gadj (gl2Tuple (M ^ 2))) (cubeVertices3D f i j k 0) ≠ 0 :=
      mul_ne_zero h7 h0
    have hdetP : gdet g₀ ^ 2 * gdet g₁ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (gdet_gl2Tuple_ne_zero _))
        (pow_ne_zero 2 (gdet_gl2Tuple_ne_zero _))
    have hdenP : mobiusDen g₀ (cubeVertices3D u i j k 0) *
        mobiusDen g₁ (cubeVertices3D u i j k 1) * mobiusDen g₁ (cubeVertices3D u i j k 2) *
        mobiusDen g₁ (cubeVertices3D u i j k 3) * mobiusDen g₀ (cubeVertices3D u i j k 4) *
        mobiusDen g₀ (cubeVertices3D u i j k 5) * mobiusDen g₀ (cubeVertices3D u i j k 6) *
        mobiusDen g₁ (cubeVertices3D u i j k 7) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero hy0_den hd1) hd2) hd3) hd4) hd5) hd6) hy7_den
    rw [mul_eq_zero, or_iff_right hpre, div_eq_zero_iff, or_iff_left hdenP,
      mul_eq_zero, or_iff_right hdetP]
  exact forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun k ↦ hpoint i j k

/-- **Master Level-Twist Solution Transport Theorem (4D)**: the same `M ^ (-level4 p)` gauge
transports 4D lattice solutions between `sBKPc 0` and `sBKPγ (gl2Tuple (M ^ 2))`. -/
theorem isLatticeSol4D_sBKPγ_sq_iff (M : Matrix.GeneralLinearGroup (Fin 2) K)
    (U : ℤ × ℤ × ℤ × ℤ → K)
    (hden : ∀ p : ℤ × ℤ × ℤ × ℤ, gl2Den (M ^ (-level4 p)) (U p) ≠ 0)
    (hden_up : ∀ p : ℤ × ℤ × ℤ × ℤ,
      gl2Den (M ^ (2 : ℤ)) (gl2Act (M ^ (-level4 p)) (U p)) ≠ 0)
    (hden_dn : ∀ p : ℤ × ℤ × ℤ × ℤ,
      gl2Den (M ^ (-2 : ℤ)) (gl2Act (M ^ (-level4 p)) (U p)) ≠ 0) :
    IsLatticeSol4D (sBKPγ (gl2Tuple (M ^ 2)))
        (fun p ↦ gl2Act (M ^ (-level4 p)) (U p)) ↔
      IsLatticeSol4D (sBKPc (0 : K)) U := by
  have hslice : ∀ (coord : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ) (c : ℤ),
      (∀ p, level4 (coord p) = level3 p + c) →
      (IsLatticeSol3D (sBKPγ (gl2Tuple (M ^ 2)))
          (fun p ↦ gl2Act (M ^ (-level4 (coord p))) (U (coord p))) ↔
        IsLatticeSol3D (sBKPc (0 : K)) (fun p ↦ U (coord p))) := by
    intro coord c hcoord
    set f : ℤ × ℤ × ℤ → K := fun p ↦ gl2Act (M ^ (-level4 (coord p))) (U (coord p))
    set u : ℤ × ℤ × ℤ → K := fun p ↦ U (coord p)
    have hM2z : (M ^ (2 : ℤ)) = M ^ 2 := zpow_ofNat M 2
    have hM2inv : (M ^ 2)⁻¹ = M ^ (-2 : ℤ) := by rw [← hM2z, zpow_neg]
    refine forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun k ↦ ?_
    set n : ℤ := i + j + k + c
    have hl0 : level4 (coord (i, j, k)) = n := by rw [hcoord]; simp [level3, n]
    have hl1 : level4 (coord (i + 1, j, k)) = n + 1 := by rw [hcoord]; simp [level3, n]; ring
    have hl2 : level4 (coord (i, j + 1, k)) = n + 1 := by rw [hcoord]; simp [level3, n]; ring
    have hl3 : level4 (coord (i, j, k + 1)) = n + 1 := by rw [hcoord]; simp [level3, n]; ring
    have hl4 : level4 (coord (i + 1, j + 1, k)) = n + 2 := by rw [hcoord]; simp [level3, n]; ring
    have hl5 : level4 (coord (i + 1, j, k + 1)) = n + 2 := by rw [hcoord]; simp [level3, n]; ring
    have hl6 : level4 (coord (i, j + 1, k + 1)) = n + 2 := by rw [hcoord]; simp [level3, n]; ring
    have hl7 : level4 (coord (i + 1, j + 1, k + 1)) = n + 3 := by
      rw [hcoord]; simp [level3, n]; ring
    have h7 : mobiusDen (gl2Tuple (M ^ 2)) (f (i + 1, j + 1, k + 1)) ≠ 0 := by
      have := hden_up (coord (i + 1, j + 1, k + 1))
      rwa [hM2z] at this
    have h0_inv : gl2Den (M ^ 2)⁻¹ (f (i, j, k)) ≠ 0 := by
      rw [hM2inv]
      exact hden_dn (coord (i, j, k))
    have h0 : mobiusDen (gadj (gl2Tuple (M ^ 2))) (f (i, j, k)) ≠ 0 := by
      rw [mobiusDen_gadj_gl2Tuple]
      exact mul_ne_zero (gdet_gl2Tuple_ne_zero (M ^ 2)) h0_inv
    have hstep1 := eval_sBKPγ_eq_mul_sBKP0 (gl2Tuple (M ^ 2)) (cubeVertices3D f i j k) h7 h0
    have hy0_eq : mobiusApply (gadj (gl2Tuple (M ^ 2))) (f (i, j, k)) =
        gl2Act (M ^ (-(n + 2))) (u (i, j, k)) := by
      rw [mobiusApply_gadj_gl2Tuple, hM2inv]
      have hd0 : gl2Den (M ^ (-n)) (u (i, j, k)) ≠ 0 := by
        simpa only [u, hl0] using hden (coord (i, j, k))
      have hd0' : gl2Den (M ^ (-2 : ℤ)) (gl2Act (M ^ (-n)) (u (i, j, k))) ≠ 0 := by
        simpa only [u, hl0] using hden_dn (coord (i, j, k))
      calc gl2Act (M ^ (-2 : ℤ)) (f (i, j, k))
          = gl2Act (M ^ (-2 : ℤ)) (gl2Act (M ^ (-n)) (u (i, j, k))) := by simp only [f, u, hl0]
        _ = gl2Act (M ^ (-2 : ℤ) * M ^ (-n)) (u (i, j, k)) := (gl2Act_mul _ _ hd0 hd0').symm
        _ = gl2Act (M ^ (-(n + 2))) (u (i, j, k)) := by rw [← zpow_add]; congr 2; ring
    have hy0_den : gl2Den (M ^ (-(n + 2))) (u (i, j, k)) ≠ 0 := by
      have hd0 : gl2Den (M ^ (-n)) (u (i, j, k)) ≠ 0 := by
        simpa only [u, hl0] using hden (coord (i, j, k))
      have hd0' : gl2Den (M ^ (-2 : ℤ)) (gl2Act (M ^ (-n)) (u (i, j, k))) ≠ 0 := by
        simpa only [u, hl0] using hden_dn (coord (i, j, k))
      have hmul := gl2Den_mul (M ^ (-2 : ℤ)) (M ^ (-n)) hd0
      rw [← zpow_add, show (-2 : ℤ) + -n = -(n + 2) by ring] at hmul
      rw [hmul]; exact mul_ne_zero hd0' hd0
    have hy7_eq : mobiusApply (gl2Tuple (M ^ 2)) (f (i + 1, j + 1, k + 1)) =
        gl2Act (M ^ (-(n + 1))) (u (i + 1, j + 1, k + 1)) := by
      have hd7 : gl2Den (M ^ (-(n + 3))) (u (i + 1, j + 1, k + 1)) ≠ 0 := by
        simpa only [u, hl7] using hden (coord (i + 1, j + 1, k + 1))
      have hd7' : gl2Den (M ^ (2 : ℤ)) (gl2Act (M ^ (-(n + 3))) (u (i + 1, j + 1, k + 1))) ≠ 0 := by
        simpa only [u, hl7] using hden_up (coord (i + 1, j + 1, k + 1))
      calc mobiusApply (gl2Tuple (M ^ 2)) (f (i + 1, j + 1, k + 1))
          = gl2Act (M ^ (2 : ℤ)) (gl2Act (M ^ (-(n + 3))) (u (i + 1, j + 1, k + 1))) := by
              rw [hM2z]; simp only [f, u, hl7, gl2Act]
        _ = gl2Act (M ^ (2 : ℤ) * M ^ (-(n + 3))) (u (i + 1, j + 1, k + 1)) :=
              (gl2Act_mul _ _ hd7 hd7').symm
        _ = gl2Act (M ^ (-(n + 1))) (u (i + 1, j + 1, k + 1)) := by
            rw [← zpow_add]; congr 2; ring
    have hy7_den : gl2Den (M ^ (-(n + 1))) (u (i + 1, j + 1, k + 1)) ≠ 0 := by
      have hd7 : gl2Den (M ^ (-(n + 3))) (u (i + 1, j + 1, k + 1)) ≠ 0 := by
        simpa only [u, hl7] using hden (coord (i + 1, j + 1, k + 1))
      have hd7' : gl2Den (M ^ (2 : ℤ)) (gl2Act (M ^ (-(n + 3))) (u (i + 1, j + 1, k + 1))) ≠ 0 := by
        simpa only [u, hl7] using hden_up (coord (i + 1, j + 1, k + 1))
      have hmul := gl2Den_mul (M ^ (2 : ℤ)) (M ^ (-(n + 3))) hd7
      rw [← zpow_add, show (2 : ℤ) + -(n + 3) = -(n + 1) by ring] at hmul
      rw [hmul]; exact mul_ne_zero hd7' hd7
    set g₀ := gl2Tuple (M ^ (-(n + 2)))
    set g₁ := gl2Tuple (M ^ (-(n + 1)))
    have hvec : ![mobiusApply (gadj (gl2Tuple (M ^ 2))) (cubeVertices3D f i j k 0),
          cubeVertices3D f i j k 1, cubeVertices3D f i j k 2, cubeVertices3D f i j k 3,
          cubeVertices3D f i j k 4, cubeVertices3D f i j k 5, cubeVertices3D f i j k 6,
          mobiusApply (gl2Tuple (M ^ 2)) (cubeVertices3D f i j k 7)] =
        ![mobiusApply g₀ (cubeVertices3D u i j k 0),
          mobiusApply g₁ (cubeVertices3D u i j k 1),
          mobiusApply g₁ (cubeVertices3D u i j k 2),
          mobiusApply g₁ (cubeVertices3D u i j k 3),
          mobiusApply g₀ (cubeVertices3D u i j k 4),
          mobiusApply g₀ (cubeVertices3D u i j k 5),
          mobiusApply g₀ (cubeVertices3D u i j k 6),
          mobiusApply g₁ (cubeVertices3D u i j k 7)] := by
      ext v; fin_cases v
      · exact hy0_eq
      · change gl2Act (M ^ (-level4 (coord (i + 1, j, k)))) _ = gl2Act (M ^ (-(n + 1))) _
        rw [hl1]; rfl
      · change gl2Act (M ^ (-level4 (coord (i, j + 1, k)))) _ = gl2Act (M ^ (-(n + 1))) _
        rw [hl2]; rfl
      · change gl2Act (M ^ (-level4 (coord (i, j, k + 1)))) _ = gl2Act (M ^ (-(n + 1))) _
        rw [hl3]; rfl
      · change gl2Act (M ^ (-level4 (coord (i + 1, j + 1, k)))) _ = gl2Act (M ^ (-(n + 2))) _
        rw [hl4]; rfl
      · change gl2Act (M ^ (-level4 (coord (i + 1, j, k + 1)))) _ = gl2Act (M ^ (-(n + 2))) _
        rw [hl5]; rfl
      · change gl2Act (M ^ (-level4 (coord (i, j + 1, k + 1)))) _ = gl2Act (M ^ (-(n + 2))) _
        rw [hl6]; rfl
      · exact hy7_eq
    have hd1 : mobiusDen g₁ (cubeVertices3D u i j k 1) ≠ 0 := by
      simpa only [cubeVertices3D_1, u, g₁, gl2Den, hl1] using hden (coord (i + 1, j, k))
    have hd2 : mobiusDen g₁ (cubeVertices3D u i j k 2) ≠ 0 := by
      simpa only [cubeVertices3D_2, u, g₁, gl2Den, hl2] using hden (coord (i, j + 1, k))
    have hd3 : mobiusDen g₁ (cubeVertices3D u i j k 3) ≠ 0 := by
      simpa only [cubeVertices3D_3, u, g₁, gl2Den, hl3] using hden (coord (i, j, k + 1))
    have hd4 : mobiusDen g₀ (cubeVertices3D u i j k 4) ≠ 0 := by
      simpa only [cubeVertices3D_4, u, g₀, gl2Den, hl4] using hden (coord (i + 1, j + 1, k))
    have hd5 : mobiusDen g₀ (cubeVertices3D u i j k 5) ≠ 0 := by
      simpa only [cubeVertices3D_5, u, g₀, gl2Den, hl5] using hden (coord (i + 1, j, k + 1))
    have hd6 : mobiusDen g₀ (cubeVertices3D u i j k 6) ≠ 0 := by
      simpa only [cubeVertices3D_6, u, g₀, gl2Den, hl6] using hden (coord (i, j + 1, k + 1))
    rw [hstep1, hvec, eval_sBKP0_bipartiteMobius g₀ g₁ (cubeVertices3D u i j k)
      hy0_den hd1 hd2 hd3 hd4 hd5 hd6 hy7_den]
    have hpre : mobiusDen (gl2Tuple (M ^ 2)) (cubeVertices3D f i j k 7) *
        mobiusDen (gadj (gl2Tuple (M ^ 2))) (cubeVertices3D f i j k 0) ≠ 0 :=
      mul_ne_zero h7 h0
    have hdetP : gdet g₀ ^ 2 * gdet g₁ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (gdet_gl2Tuple_ne_zero _))
        (pow_ne_zero 2 (gdet_gl2Tuple_ne_zero _))
    have hdenP : mobiusDen g₀ (cubeVertices3D u i j k 0) *
        mobiusDen g₁ (cubeVertices3D u i j k 1) * mobiusDen g₁ (cubeVertices3D u i j k 2) *
        mobiusDen g₁ (cubeVertices3D u i j k 3) * mobiusDen g₀ (cubeVertices3D u i j k 4) *
        mobiusDen g₀ (cubeVertices3D u i j k 5) * mobiusDen g₀ (cubeVertices3D u i j k 6) *
        mobiusDen g₁ (cubeVertices3D u i j k 7) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero hy0_den hd1) hd2) hd3) hd4) hd5) hd6) hy7_den
    rw [mul_eq_zero, or_iff_right hpre, div_eq_zero_iff, or_iff_left hdenP,
      mul_eq_zero, or_iff_right hdetP]
  simp only [IsLatticeSol4D]
  refine and_congr (forall_congr' fun l ↦ hslice (fun p ↦ (p.1, p.2.1, p.2.2, l)) l fun p ↦ by
      simp [level4, level3])
    (and_congr (forall_congr' fun k ↦ hslice (fun p ↦ (p.1, p.2.1, k, p.2.2)) k fun p ↦ by
        simp [level4, level3]; ring)
      (and_congr (forall_congr' fun j ↦ hslice (fun p ↦ (p.1, j, p.2.1, p.2.2)) j fun p ↦ by
          simp [level4, level3]; ring)
        (forall_congr' fun i ↦ hslice (fun p ↦ (i, p.1, p.2.1, p.2.2)) i fun p ↦ by
          simp [level4, level3]; ring)))

/-- Diagonal scaling matrix `diag(μ, 1) ∈ GL₂(K)` for `μ ≠ 0`. -/
def gl2Diag {μ : K} (hμ : μ ≠ 0) : Matrix.GeneralLinearGroup (Fin 2) K :=
  mkGL2 (μ, 0, 0, 1) (by simpa [gdet] using hμ)

theorem gl2Tuple_gl2Diag_zpow {μ : K} (hμ : μ ≠ 0) (n : ℤ) :
    gl2Tuple ((gl2Diag hμ) ^ n) = (μ ^ n, 0, 0, 1) := by
  induction n using Int.induction_on with
  | zero => simp [gl2Tuple_one]
  | succ k ih =>
    rw [zpow_add_one, gl2Tuple_mul, ih, gl2Diag, gl2Tuple_mkGL2, zpow_add_one₀ hμ]
    simp [gmul]
  | pred k ih =>
    rw [zpow_sub_one, gl2Tuple_mul, ih, gl2Tuple_inv, gl2Diag, gl2Tuple_mkGL2, zpow_sub_one₀ hμ]
    simp only [gadj, gdet, mul_one, mul_zero, sub_zero, neg_zero, gmul, Prod.mk.injEq]
    refine ⟨by field_simp; ring, by ring, by ring, by field_simp; ring⟩

/-- **Exact Torus-Twist Solution Transport (`BKP_μ`)** (unconditional, no pole hypotheses):
for any `μ ≠ 0`, `f(i,j,k) = μ^(-(i+j+k)) * u(i,j,k)` solves
`BKP_μ = C (μ ^ 4) * sBKPγ (μ ^ 2, 0, 0, 1)` iff `u` solves `sBKPc 0`. -/
theorem isLatticeSol3D_BKPmu_iff {μ : K} (hμ : μ ≠ 0) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (C (μ ^ 4) * sBKPγ (μ ^ 2, 0, 0, 1))
        (fun p ↦ μ ^ (-level3 p) * u p) ↔
      IsLatticeSol3D (sBKPc (0 : K)) u := by
  rw [isLatticeSol3D_C_mul_iff (pow_ne_zero 4 hμ)]
  have hsq : gl2Tuple ((gl2Diag hμ) ^ 2) = (μ ^ 2, 0, 0, 1) := by
    simpa [zpow_ofNat] using gl2Tuple_gl2Diag_zpow hμ 2
  have hact : ∀ p, gl2Act ((gl2Diag hμ) ^ (-level3 p)) (u p) = μ ^ (-level3 p) * u p := by
    intro p
    rw [gl2Act, mobiusApply, gl2Tuple_gl2Diag_zpow hμ]
    simp
  have h1 := isLatticeSol3D_sBKPγ_sq_iff (gl2Diag hμ) u
    (fun p ↦ by rw [gl2Den, mobiusDen, gl2Tuple_gl2Diag_zpow hμ]; simp)
    (fun p ↦ by rw [gl2Den, mobiusDen, gl2Tuple_gl2Diag_zpow hμ]; simp)
    (fun p ↦ by rw [gl2Den, mobiusDen, gl2Tuple_gl2Diag_zpow hμ]; simp)
  rw [hsq, show (fun p ↦ gl2Act ((gl2Diag hμ) ^ (-level3 p)) (u p)) =
    (fun p ↦ μ ^ (-level3 p) * u p) from funext hact] at h1
  exact h1

/-- **Exact 4D Torus-Twist Solution Transport (`BKP_μ`)**. -/
theorem isLatticeSol4D_BKPmu_iff {μ : K} (hμ : μ ≠ 0) (U : ℤ × ℤ × ℤ × ℤ → K) :
    IsLatticeSol4D (C (μ ^ 4) * sBKPγ (μ ^ 2, 0, 0, 1))
        (fun p ↦ μ ^ (-level4 p) * U p) ↔
      IsLatticeSol4D (sBKPc (0 : K)) U := by
  have hsq : gl2Tuple ((gl2Diag hμ) ^ 2) = (μ ^ 2, 0, 0, 1) := by
    simpa [zpow_ofNat] using gl2Tuple_gl2Diag_zpow hμ 2
  have hact : ∀ p, gl2Act ((gl2Diag hμ) ^ (-level4 p)) (U p) = μ ^ (-level4 p) * U p := by
    intro p
    rw [gl2Act, mobiusApply, gl2Tuple_gl2Diag_zpow hμ]
    simp
  have h1 := isLatticeSol4D_sBKPγ_sq_iff (gl2Diag hμ) U
    (fun p ↦ by rw [gl2Den, mobiusDen, gl2Tuple_gl2Diag_zpow hμ]; simp)
    (fun p ↦ by rw [gl2Den, mobiusDen, gl2Tuple_gl2Diag_zpow hμ]; simp)
    (fun p ↦ by rw [gl2Den, mobiusDen, gl2Tuple_gl2Diag_zpow hμ]; simp)
  rw [hsq, show (fun p ↦ gl2Act ((gl2Diag hμ) ^ (-level4 p)) (U p)) =
    (fun p ↦ μ ^ (-level4 p) * U p) from funext hact] at h1
  have hC : IsLatticeSol4D (C (μ ^ 4) * sBKPγ (μ ^ 2, 0, 0, 1))
      (fun p ↦ μ ^ (-level4 p) * U p) ↔
      IsLatticeSol4D (sBKPγ (μ ^ 2, 0, 0, 1)) (fun p ↦ μ ^ (-level4 p) * U p) := by
    simp only [IsLatticeSol4D, isLatticeSol3D_C_mul_iff (pow_ne_zero 4 hμ)]
  exact hC.trans h1

/-- Upper-triangular shear matrix `[[1, a], [0, 1]] ∈ GL₂(K)`. -/
def gl2Transl (a : K) : Matrix.GeneralLinearGroup (Fin 2) K :=
  mkGL2 (1, a, 0, 1) (by simp [gdet])

theorem gl2Tuple_gl2Transl_zpow (a : K) (n : ℤ) :
    gl2Tuple ((gl2Transl a) ^ n) = (1, (n : K) * a, 0, 1) := by
  induction n using Int.induction_on with
  | zero => simp [gl2Tuple_one]
  | succ k ih =>
    rw [zpow_add_one, gl2Tuple_mul, ih, gl2Transl, gl2Tuple_mkGL2]
    simp only [gmul, Int.cast_add, Int.cast_one, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  | pred k ih =>
    rw [zpow_sub_one, gl2Tuple_mul, ih, gl2Tuple_inv, gl2Transl, gl2Tuple_mkGL2]
    simp only [gadj, gdet, gmul, Int.cast_sub, Int.cast_one, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩

/-- **Exact Confluent Affine-Drift Solution Transport (`sBKPc (2 * a)`)** (over ANY field `K`,
with no characteristic or pole hypotheses): `f(i,j,k) = u(i,j,k) - a * (i + j + k)` solves
`sBKPc (2 * a)` iff `u` solves `sBKPc 0`. -/
theorem isLatticeSol3D_sBKPc_two_mul_iff (a : K) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (sBKPc (2 * a)) (fun p ↦ u p - a * (level3 p : K)) ↔
      IsLatticeSol3D (sBKPc (0 : K)) u := by
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun k ↦ ?_
  rw [eval_sBKPc_two_mul, ← eval_sBKPc_zero]
  set t : K := -(a * ((i + j + k : ℤ) : K))
  have hshift : (fun v ↦ cubeVertices3D (fun p ↦ u p - a * (level3 p : K)) i j k v +
      a * wtK K v) = fun v ↦ cubeVertices3D u i j k v + t := by
    ext v
    fin_cases v <;>
      simp [cubeVertices3D, level3, wtK, t, Int.cast_add, Int.cast_one] <;> ring
  rw [hshift, sBKPc_translate]

/-- **Exact 4D Confluent Affine-Drift Solution Transport (`sBKPc (2 * a)`)**. -/
theorem isLatticeSol4D_sBKPc_two_mul_iff (a : K) (U : ℤ × ℤ × ℤ × ℤ → K) :
    IsLatticeSol4D (sBKPc (2 * a)) (fun p ↦ U p - a * (level4 p : K)) ↔
      IsLatticeSol4D (sBKPc (0 : K)) U := by
  have hslice : ∀ (coord : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ) (c : ℤ),
      (∀ p, level4 (coord p) = level3 p + c) →
      (IsLatticeSol3D (sBKPc (2 * a))
          (fun p ↦ U (coord p) - a * (level4 (coord p) : K)) ↔
        IsLatticeSol3D (sBKPc (0 : K)) (fun p ↦ U (coord p))) := by
    intro coord c hcoord
    refine forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun k ↦ ?_
    rw [eval_sBKPc_two_mul, ← eval_sBKPc_zero]
    set t : K := -(a * ((i + j + k + c : ℤ) : K))
    have hshift : (fun v ↦ cubeVertices3D (fun p ↦ U (coord p) - a * (level4 (coord p) : K))
        i j k v + a * wtK K v) = fun v ↦ cubeVertices3D (fun p ↦ U (coord p)) i j k v + t := by
      ext v
      fin_cases v <;>
        simp [cubeVertices3D, hcoord, level3, wtK, t, Int.cast_add, Int.cast_one] <;> ring
    rw [hshift, sBKPc_translate]
  simp only [IsLatticeSol4D]
  refine and_congr (forall_congr' fun l ↦ hslice (fun p ↦ (p.1, p.2.1, p.2.2, l)) l fun p ↦ by
      simp [level4, level3])
    (and_congr (forall_congr' fun k ↦ hslice (fun p ↦ (p.1, p.2.1, k, p.2.2)) k fun p ↦ by
        simp [level4, level3]; ring)
      (and_congr (forall_congr' fun j ↦ hslice (fun p ↦ (p.1, j, p.2.1, p.2.2)) j fun p ↦ by
          simp [level4, level3]; ring)
        (forall_congr' fun i ↦ hslice (fun p ↦ (i, p.1, p.2.1, p.2.2)) i fun p ↦ by
          simp [level4, level3]; ring)))

/-- Confluent affine-drift transport for arbitrary parameter `τ : K` when `(2 : K) ≠ 0`. -/
theorem isLatticeSol3D_sBKPc_iff (h2 : (2 : K) ≠ 0) (τ : K) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (sBKPc τ) (fun p ↦ u p - (τ / 2) * (level3 p : K)) ↔
      IsLatticeSol3D (sBKPc (0 : K)) u := by
  have hτ : 2 * (τ / 2) = τ := mul_div_cancel₀ τ h2
  simpa [hτ] using isLatticeSol3D_sBKPc_two_mul_iff (τ / 2) u

/-- **Square-root existence in `GL₂(K)`**: over an algebraically closed field of characteristic `0`,
every invertible 4-tuple `γ` (`gdet γ ≠ 0`) is the exact square `gl2Tuple (M ^ 2) = γ` of some
`M : GL (Fin 2) K`. -/
theorem exists_gl2_sq_eq [IsAlgClosed K] [CharZero K] {γ : K × K × K × K}
    (hγ : gdet γ ≠ 0) :
    ∃ M : Matrix.GeneralLinearGroup (Fin 2) K, gl2Tuple (M ^ 2) = γ := by
  obtain ⟨h, hh, s, hs, hN⟩ := exists_gconj_normal hγ
  set H : Matrix.GeneralLinearGroup (Fin 2) K := mkGL2 h hh
  have hdetH : gdet (gl2Tuple H) = gdet h := by rw [gl2Tuple_mkGL2]
  -- `gconj h γ = gdet h * (H⁻¹ * G * H)`
  have hconj_mat : gmat (gconj h γ) = gdet h • (H⁻¹.1 * gmat γ * H.1) := by
    have hH : H.1 = gmat h := by rw [← gmat_gl2Tuple, gl2Tuple_mkGL2]
    have hHinv : gmat (gadj h) = gdet h • H⁻¹.1 := by
      have h1 : H⁻¹.1 * H.1 = 1 := by
        change (H⁻¹ * H : Matrix.GeneralLinearGroup (Fin 2) K).1 = 1; simp
      have h2 : gmat (gadj h) * gmat h = gdet h • (1 : Matrix (Fin 2) (Fin 2) K) := by
        rw [gmat_gadj, Matrix.adjugate_mul, det_gmat]
      rw [← hH] at h2
      have h3 : (gdet h • H⁻¹.1) * H.1 = gdet h • (1 : Matrix (Fin 2) (Fin 2) K) := by
        rw [Matrix.smul_mul, h1]
      exact H.isUnit.mul_left_inj.mp (h2.trans h3.symm)
    rw [gconj, gmat_gmul, gmat_gmul, hHinv, hH, Matrix.smul_mul, Matrix.mul_assoc]
  have hγ_eq : gmat γ = (gdet h)⁻¹ • (H.1 * gmat (gconj h γ) * H⁻¹.1) := by
    rw [hconj_mat, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hh, one_smul]
    have hL : H.1 * H⁻¹.1 = 1 := by
      change (H * H⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K).1 = 1; simp
    calc gmat γ = 1 * gmat γ * 1 := by simp
      _ = (H.1 * H⁻¹.1) * gmat γ * (H.1 * H⁻¹.1) := by rw [hL]
      _ = H.1 * (H⁻¹.1 * gmat γ * H.1) * H⁻¹.1 := by simp only [Matrix.mul_assoc]
  -- Extract a square root `ρ` of `s * (gdet h)⁻¹`
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.isSquare (s * (gdet h)⁻¹)
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hs (inv_ne_zero hh) (by rw [hρ]; ring)
  rcases hN with ⟨μ, hμ, e⟩ | ⟨τ, e⟩
  · -- Diagonalizable case: `D = diag(ρ * μ, ρ)`
    have hDdet : gdet (ρ * μ, 0, 0, ρ) ≠ 0 := by
      simp only [gdet, mul_zero, sub_zero]
      exact mul_ne_zero (mul_ne_zero hρ0 hμ) hρ0
    set D : Matrix.GeneralLinearGroup (Fin 2) K := mkGL2 (ρ * μ, 0, 0, ρ) hDdet
    refine ⟨H * D * H⁻¹, ?_⟩
    apply gmat_injective
    rw [gmat_gl2Tuple]
    have hsq : ((H * D * H⁻¹) ^ 2 : Matrix.GeneralLinearGroup (Fin 2) K) = H * (D ^ 2) * H⁻¹ := by
      simp [sq, mul_assoc]
    rw [hsq, hγ_eq, e]
    rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, sq]
    have hD2 : D.1 * D.1 = (gdet h)⁻¹ • gmat (s * μ ^ 2, s * 0, s * 0, s * 1) := by
      have hD1 : D.1 = gmat (ρ * μ, 0, 0, ρ) := by rw [← gmat_gl2Tuple, gl2Tuple_mkGL2]
      rw [hD1, ← gmat_gmul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [gmat, gmul]
      · calc ρ * μ * (ρ * μ) = (ρ * ρ) * μ ^ 2 := by ring
          _ = s * (gdet h)⁻¹ * μ ^ 2 := by rw [← hρ]
          _ = (gdet h)⁻¹ * (s * μ ^ 2) := by ring
      · calc ρ * ρ = s * (gdet h)⁻¹ := hρ.symm
          _ = (gdet h)⁻¹ * s := by ring
    rw [hD2, Matrix.mul_smul, Matrix.smul_mul]
  · -- Unipotent / translation case: `D = [[ρ, ρ * (τ / 2)], [0, ρ]]`
    have hDdet : gdet (ρ, ρ * (τ / 2), 0, ρ) ≠ 0 := by
      simp only [gdet, mul_zero, sub_zero]
      exact mul_ne_zero hρ0 hρ0
    set D : Matrix.GeneralLinearGroup (Fin 2) K := mkGL2 (ρ, ρ * (τ / 2), 0, ρ) hDdet
    refine ⟨H * D * H⁻¹, ?_⟩
    apply gmat_injective
    rw [gmat_gl2Tuple]
    have hsq : ((H * D * H⁻¹) ^ 2 : Matrix.GeneralLinearGroup (Fin 2) K) = H * (D ^ 2) * H⁻¹ := by
      simp [sq, mul_assoc]
    rw [hsq, hγ_eq, e]
    rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, sq]
    have hD2 : D.1 * D.1 = (gdet h)⁻¹ • gmat (s * 1, s * τ, s * 0, s * 1) := by
      have hD1 : D.1 = gmat (ρ, ρ * (τ / 2), 0, ρ) := by rw [← gmat_gl2Tuple, gl2Tuple_mkGL2]
      rw [hD1, ← gmat_gmul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [gmat, gmul]
      · calc ρ * ρ = s * (gdet h)⁻¹ := hρ.symm
          _ = (gdet h)⁻¹ * s := by ring
      · have h2 : (2 : K) ≠ 0 := two_ne_zero
        calc ρ * (ρ * (τ / 2)) + ρ * (τ / 2) * ρ = (ρ * ρ) * (2 * (τ / 2)) := by ring
          _ = s * (gdet h)⁻¹ * τ := by rw [← hρ, mul_div_cancel₀ τ h2]
          _ = (gdet h)⁻¹ * (s * τ) := by ring
      · calc ρ * ρ = s * (gdet h)⁻¹ := hρ.symm
          _ = (gdet h)⁻¹ * s := by ring
    rw [hD2, Matrix.mul_smul, Matrix.smul_mul]

/-- **Universal Level-Twist Solution Transport** (algebraically closed, characteristic `0`):
for EVERY invertible `γ` (`gdet γ ≠ 0`), there exists `M : GL (Fin 2) K` with `gl2Tuple (M ^ 2) = γ`
such that `f p = gl2Act (M ^ (-level3 p)) (u p)` transports solutions of `sBKPc 0` bijectively to
solutions of `sBKPγ γ` (away from poles). -/
theorem exists_gl2_sqrt_sBKPγ [IsAlgClosed K] [CharZero K] {γ : K × K × K × K}
    (hγ : gdet γ ≠ 0) :
    ∃ M : Matrix.GeneralLinearGroup (Fin 2) K, gl2Tuple (M ^ 2) = γ ∧
      ∀ (u : ℤ × ℤ × ℤ → K),
        (∀ p, gl2Den (M ^ (-level3 p)) (u p) ≠ 0) →
        (∀ p, gl2Den (M ^ (2 : ℤ)) (gl2Act (M ^ (-level3 p)) (u p)) ≠ 0) →
        (∀ p, gl2Den (M ^ (-2 : ℤ)) (gl2Act (M ^ (-level3 p)) (u p)) ≠ 0) →
        (IsLatticeSol3D (sBKPγ γ) (fun p ↦ gl2Act (M ^ (-level3 p)) (u p)) ↔
          IsLatticeSol3D (sBKPc (0 : K)) u) := by
  obtain ⟨M, hM⟩ := exists_gl2_sq_eq hγ
  refine ⟨M, hM, fun u h1 h2 h3 ↦ ?_⟩
  rw [← hM]
  exact isLatticeSol3D_sBKPγ_sq_iff M u h1 h2 h3

end LevelTwistTransport

/-! ## Section 3: Exact 4D Discrete BKP `τ`-Function → 3D Schwarzian BKP `φ` Bridge (and 5D → 4D Lift) -/

section BKPToSBKPBridge

variable {K : Type*} [Field K]

/-- Explicit evaluation of the discrete BKP (Hirota–Miwa) polynomial `u0MiwaPoly 1 (-1)`. -/
theorem eval_u0MiwaPoly_bkp (f : Fin 8 → K) :
    eval f (u0MiwaPoly (1 : K) (-1)) =
      f 0 * f 7 - f 1 * f 6 + f 2 * f 5 - f 3 * f 4 := by
  simp only [u0MiwaPoly, map_add, map_sub, map_mul, eval_C, eval_X]
  ring

/-- **Minimal 4D BKP → 3D sBKP Ratio Theorem** (Konopelchenko–Schief / Nimmo–Schief):
if `τ : ℤ⁴ → K` is nonvanishing on `{l = 0}` and satisfies the discrete BKP equation
`u0MiwaPoly 1 (-1)` on the `(1, 3, 4)` and `(2, 3, 4)` faces at `l = 0`, then
`φ(i, j, k) = τ(i, j, k, 1) / τ(i, j, k, 0)` solves `sBKPc 0` on `ℤ³`. -/
theorem isLatticeSol3D_sBKP0_of_bkp4D_faces (τ : ℤ × ℤ × ℤ × ℤ → K)
    (hτ0 : ∀ i j k : ℤ, τ (i, j, k, 0) ≠ 0)
    (h134 : ∀ i j k : ℤ,
      eval (cubeVertices3D (fun p ↦ τ (p.1, j, p.2.1, p.2.2)) i k 0) (u0MiwaPoly (1 : K) (-1)) = 0)
    (h234 : ∀ i j k : ℤ,
      eval (cubeVertices3D (fun p ↦ τ (i, p.1, p.2.1, p.2.2)) j k 0) (u0MiwaPoly (1 : K) (-1)) = 0) :
    IsLatticeSol3D (sBKPc (0 : K)) (fun p ↦ τ (p.1, p.2.1, p.2.2, 1) / τ (p.1, p.2.1, p.2.2, 0)) := by
  intro i j k
  set t0 := τ (i, j, k, 0)
  set t1 := τ (i + 1, j, k, 0)
  set t2 := τ (i, j + 1, k, 0)
  set t3 := τ (i, j, k + 1, 0)
  set t4 := τ (i + 1, j + 1, k, 0)
  set t5 := τ (i + 1, j, k + 1, 0)
  set t6 := τ (i, j + 1, k + 1, 0)
  set t7 := τ (i + 1, j + 1, k + 1, 0)
  set s0 := τ (i, j, k, 1)
  set s1 := τ (i + 1, j, k, 1)
  set s2 := τ (i, j + 1, k, 1)
  set s3 := τ (i, j, k + 1, 1)
  set s4 := τ (i + 1, j + 1, k, 1)
  set s5 := τ (i + 1, j, k + 1, 1)
  set s6 := τ (i, j + 1, k + 1, 1)
  set s7 := τ (i + 1, j + 1, k + 1, 1)
  have ht0 : t0 ≠ 0 := hτ0 i j k
  have ht1 : t1 ≠ 0 := hτ0 (i + 1) j k
  have ht2 : t2 ≠ 0 := hτ0 i (j + 1) k
  have ht3 : t3 ≠ 0 := hτ0 i j (k + 1)
  have ht4 : t4 ≠ 0 := hτ0 (i + 1) (j + 1) k
  have ht5 : t5 ≠ 0 := hτ0 (i + 1) j (k + 1)
  have ht6 : t6 ≠ 0 := hτ0 i (j + 1) (k + 1)
  have ht7 : t7 ≠ 0 := hτ0 (i + 1) (j + 1) (k + 1)
  have e1 : t0 * s5 - t1 * s3 + t3 * s1 - s0 * t5 = 0 := by
    have h := h134 i j k
    rw [eval_u0MiwaPoly_bkp] at h
    simpa [cubeVertices3D, t0, t1, t3, t5, s0, s1, s3, s5] using h
  have e2 : t2 * s7 - t4 * s6 + t6 * s4 - s2 * t7 = 0 := by
    have h := h134 i (j + 1) k
    rw [eval_u0MiwaPoly_bkp] at h
    simpa [cubeVertices3D, t2, t4, t6, t7, s2, s4, s6, s7] using h
  have e3 : t0 * s6 - t2 * s3 + t3 * s2 - s0 * t6 = 0 := by
    have h := h234 i j k
    rw [eval_u0MiwaPoly_bkp] at h
    simpa [cubeVertices3D, t0, t2, t3, t6, s0, s2, s3, s6] using h
  have e4 : t1 * s7 - t4 * s5 + t5 * s4 - s1 * t7 = 0 := by
    have h := h234 (i + 1) j k
    rw [eval_u0MiwaPoly_bkp] at h
    simpa [cubeVertices3D, t1, t4, t5, t7, s1, s4, s5, s7] using h
  -- Rewrite each 4-term BKP face equation as a ratio difference identity
  have r1 : (s1 / t1 - s3 / t3) * (t1 * t3) = (s0 / t0 - s5 / t5) * (t0 * t5) := by
    field_simp; linear_combination e1
  have r2 : (s2 / t2 - s7 / t7) * (t2 * t7) = (s4 / t4 - s6 / t6) * (t4 * t6) := by
    field_simp; linear_combination -e2
  have r3 : (s5 / t5 - s4 / t4) * (t4 * t5) = (s7 / t7 - s1 / t1) * (t1 * t7) := by
    field_simp; linear_combination -e4
  have r4 : (s6 / t6 - s0 / t0) * (t0 * t6) = (s3 / t3 - s2 / t2) * (t2 * t3) := by
    field_simp; linear_combination e3
  -- Multiply all four identities and cancel the nonzero product `t0 * ... * t7`
  have hprod :
      ((s1 / t1 - s3 / t3) * (t1 * t3)) * ((s2 / t2 - s7 / t7) * (t2 * t7)) *
        ((s5 / t5 - s4 / t4) * (t4 * t5)) * ((s6 / t6 - s0 / t0) * (t0 * t6)) =
      ((s0 / t0 - s5 / t5) * (t0 * t5)) * ((s4 / t4 - s6 / t6) * (t4 * t6)) *
        ((s7 / t7 - s1 / t1) * (t1 * t7)) * ((s3 / t3 - s2 / t2) * (t2 * t3)) := by
    rw [r1, r2, r3, r4]
  have htprod : t0 * t1 * t2 * t3 * t4 * t5 * t6 * t7 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero ht0 ht1) ht2) ht3) ht4) ht5) ht6) ht7
  rw [eval_sBKP0_eq_S8]
  simp only [S8, cubeVertices3D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hfac :
      ((s1 / t1 - s3 / t3) * (s2 / t2 - s7 / t7) * (s5 / t5 - s4 / t4) * (s6 / t6 - s0 / t0) -
        (s0 / t0 - s5 / t5) * (s4 / t4 - s6 / t6) * (s3 / t3 - s2 / t2) * (s7 / t7 - s1 / t1)) *
        (t0 * t1 * t2 * t3 * t4 * t5 * t6 * t7) = 0 := by
    linear_combination hprod
  exact (mul_eq_zero.mp hfac).resolve_right htprod

/-- **4D BKP `τ`-Function → 3D Schwarzian BKP `φ` Bridge**: for any 4D lattice solution `τ` of
discrete BKP `u0MiwaPoly 1 (-1)` that is nonvanishing on `{l = 0}`, the ratio
`φ(i, j, k) = τ(i, j, k, 1) / τ(i, j, k, 0)` is a global 3D lattice solution of `sBKPc 0`. -/
theorem isLatticeSol3D_sBKP0_of_bkp4D (τ : ℤ × ℤ × ℤ × ℤ → K)
    (hτ : IsLatticeSol4D (u0MiwaPoly (1 : K) (-1)) τ)
    (hτ0 : ∀ i j k : ℤ, τ (i, j, k, 0) ≠ 0) :
    IsLatticeSol3D (sBKPc (0 : K)) (fun p ↦ τ (p.1, p.2.1, p.2.2, 1) / τ (p.1, p.2.1, p.2.2, 0)) :=
  isLatticeSol3D_sBKP0_of_bkp4D_faces τ hτ0
    (fun i j k ↦ hτ.2.2.1 j i k 0)
    (fun i j k ↦ hτ.2.2.2 i j k 0)

/-- Predicate asserting that a 5D field `T : ℤ⁵ → K` solves the discrete BKP equation
`u0MiwaPoly 1 (-1)` on all six 3D coordinate triples containing the 5th direction. -/
def IsBKP5DFaces5 (T : ℤ × ℤ × ℤ × ℤ × ℤ → K) : Prop :=
  (∀ k l : ℤ, IsLatticeSol3D (u0MiwaPoly (1 : K) (-1)) (fun p ↦ T (p.1, p.2.1, k, l, p.2.2))) ∧
  (∀ j l : ℤ, IsLatticeSol3D (u0MiwaPoly (1 : K) (-1)) (fun p ↦ T (p.1, j, p.2.1, l, p.2.2))) ∧
  (∀ j k : ℤ, IsLatticeSol3D (u0MiwaPoly (1 : K) (-1)) (fun p ↦ T (p.1, j, k, p.2.1, p.2.2))) ∧
  (∀ i l : ℤ, IsLatticeSol3D (u0MiwaPoly (1 : K) (-1)) (fun p ↦ T (i, p.1, p.2.1, l, p.2.2))) ∧
  (∀ i k : ℤ, IsLatticeSol3D (u0MiwaPoly (1 : K) (-1)) (fun p ↦ T (i, p.1, k, p.2.1, p.2.2))) ∧
  (∀ i j : ℤ, IsLatticeSol3D (u0MiwaPoly (1 : K) (-1)) (fun p ↦ T (i, j, p.1, p.2.1, p.2.2)))

/-- **5D BKP → 4D Schwarzian BKP Lift Theorem**: if `T : ℤ⁵ → K` solves discrete BKP on all 3D
coordinate faces containing direction 5 and is nonvanishing on `{m = 0}`, then
`Φ(i, j, k, l) = T(i, j, k, l, 1) / T(i, j, k, l, 0)` is a global 4D lattice solution of
`sBKPc 0`. -/
theorem isLatticeSol4D_sBKP0_of_bkp5D (T : ℤ × ℤ × ℤ × ℤ × ℤ → K)
    (hT : IsBKP5DFaces5 T)
    (hT0 : ∀ i j k l : ℤ, T (i, j, k, l, 0) ≠ 0) :
    IsLatticeSol4D (sBKPc (0 : K))
      (fun p ↦ T (p.1, p.2.1, p.2.2.1, p.2.2.2, 1) / T (p.1, p.2.1, p.2.2.1, p.2.2.2, 0)) := by
  obtain ⟨-, h135, h145, h235, h245, h345⟩ := hT
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l
    exact isLatticeSol3D_sBKP0_of_bkp4D_faces (fun q ↦ T (q.1, q.2.1, q.2.2.1, l, q.2.2.2))
      (fun i j k ↦ hT0 i j k l)
      (fun i j k ↦ h135 j l i k 0)
      (fun i j k ↦ h235 i l j k 0)
  · intro k
    exact isLatticeSol3D_sBKP0_of_bkp4D_faces (fun q ↦ T (q.1, q.2.1, k, q.2.2.1, q.2.2.2))
      (fun i j l ↦ hT0 i j k l)
      (fun i j l ↦ h145 j k i l 0)
      (fun i j l ↦ h245 i k j l 0)
  · intro j
    exact isLatticeSol3D_sBKP0_of_bkp4D_faces (fun q ↦ T (q.1, j, q.2.1, q.2.2.1, q.2.2.2))
      (fun i k l ↦ hT0 i j k l)
      (fun i k l ↦ h145 j k i l 0)
      (fun i k l ↦ h345 i j k l 0)
  · intro i
    exact isLatticeSol3D_sBKP0_of_bkp4D_faces (fun q ↦ T (i, q.1, q.2.1, q.2.2.1, q.2.2.2))
      (fun j k l ↦ hT0 i j k l)
      (fun j k l ↦ h245 i k j l 0)
      (fun j k l ↦ h345 i j k l 0)

end BKPToSBKPBridge

/-! ## Section 4: Explicit non-trivial `ℤ³` and `ℤ⁴` solutions of `sBKP` and every `sBKP^γ` -/

section ExplicitSolutions

variable {K : Type*} [Field K]

/-! ### 4.1 Affine, Möbius-rational, and exponential solutions -/

/-- Every affine function `a * i + b * j + c * k + d` is an exact 3D solution of `sBKPc 0`. -/
theorem isLatticeSol3D_sBKP0_affine (a b c d : K) :
    IsLatticeSol3D (sBKPc (0 : K))
      (fun p ↦ a * (p.1 : K) + b * (p.2.1 : K) + c * (p.2.2 : K) + d) := by
  intro i j k
  rw [eval_sBKP0_eq_S8]
  simp only [S8, cubeVertices3D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_add, Int.cast_one]
  ring

/-- Every affine function `a * i + b * j + c * k + d * l + e` is an exact 4D solution of
`sBKPc 0`. -/
theorem isLatticeSol4D_sBKP0_affine (a b c d e : K) :
    IsLatticeSol4D (sBKPc (0 : K))
      (fun p ↦ a * (p.1 : K) + b * (p.2.1 : K) + c * (p.2.2.1 : K) + d * (p.2.2.2 : K) + e) := by
  refine ⟨fun l ↦ ?_, fun k ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · simpa [add_assoc] using isLatticeSol3D_sBKP0_affine a b c (d * (l : K) + e)
  · have h := isLatticeSol3D_sBKP0_affine a b d (c * (k : K) + e)
    convert h using 1; ext p; ring
  · have h := isLatticeSol3D_sBKP0_affine a c d (b * (j : K) + e)
    convert h using 1; ext p; ring
  · have h := isLatticeSol3D_sBKP0_affine b c d (a * (i : K) + e)
    convert h using 1; ext p; ring

/-- Every Möbius-rational linear-fractional field `mobiusApply g (a * i + b * j + c * k + d)`
avoiding the pole of `g` is an exact 3D solution of `sBKPc 0`. -/
theorem isLatticeSol3D_sBKP0_mobiusAffine {g : K × K × K × K} (hg : gdet g ≠ 0)
    (a b c d : K)
    (hden : ∀ p : ℤ × ℤ × ℤ,
      mobiusDen g (a * (p.1 : K) + b * (p.2.1 : K) + c * (p.2.2 : K) + d) ≠ 0) :
    IsLatticeSol3D (sBKPc (0 : K))
      (fun p ↦ mobiusApply g (a * (p.1 : K) + b * (p.2.1 : K) + c * (p.2.2 : K) + d)) :=
  (isLatticeSol3D_sBKP0_mobius_iff hg _ hden).mpr (isLatticeSol3D_sBKP0_affine a b c d)

/-- Every genuinely 3D geometric / exponential field `c * α^i * β^j * γ^k` (`α, β, γ ≠ 0`) is an
exact 3D solution of `sBKPc 0`. -/
theorem isLatticeSol3D_sBKP0_exp (c : K) {α β γ : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    IsLatticeSol3D (sBKPc (0 : K)) (fun p ↦ c * α ^ p.1 * β ^ p.2.1 * γ ^ p.2.2) := by
  intro i j k
  rw [eval_sBKP0_eq_S8]
  simp only [S8, cubeVertices3D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zpow_add_one₀ hα, zpow_add_one₀ hβ, zpow_add_one₀ hγ]
  ring

/-- Every genuinely 4D geometric / exponential field `c * α^i * β^j * γ^k * δ^l` is an exact 4D
solution of `sBKPc 0`. -/
theorem isLatticeSol4D_sBKP0_exp (c : K) {α β γ δ : K}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    IsLatticeSol4D (sBKPc (0 : K))
      (fun p ↦ c * α ^ p.1 * β ^ p.2.1 * γ ^ p.2.2.1 * δ ^ p.2.2.2) := by
  refine ⟨fun l ↦ ?_, fun k ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · have h := isLatticeSol3D_sBKP0_exp (c * δ ^ l) hα hβ hγ
    convert h using 1; ext p; ring
  · have h := isLatticeSol3D_sBKP0_exp (c * γ ^ k) hα hβ hδ
    convert h using 1; ext p; ring
  · have h := isLatticeSol3D_sBKP0_exp (c * β ^ j) hα hγ hδ
    convert h using 1; ext p; ring
  · exact isLatticeSol3D_sBKP0_exp (c * α ^ i) hβ hγ hδ

/-! ### 4.2 Explicit 3D, 4D, and 5D discrete BKP 1-solitons -/

/-- Pairwise background phase factor `(a - b) / (a + b)` for the discrete BKP 1-soliton. -/
def bkpEta (a b : K) : K := (a - b) / (a + b)

/-- Discrete BKP soliton dispersion factor `((a - p)(a - q)) / ((a + p)(a + q))`. -/
def bkpLam (a p q : K) : K := ((a - p) * (a - q)) / ((a + p) * (a + q))

theorem bkpEta_ne_zero {a b : K} (hab : a ≠ b) (hapb : a + b ≠ 0) :
    bkpEta a b ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr hab) hapb

theorem bkpLam_ne_zero {a p q : K}
    (hap : a ≠ p) (haq : a ≠ q) (happ : a + p ≠ 0) (hapq : a + q ≠ 0) :
    bkpLam a p q ≠ 0 :=
  div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hap) (sub_ne_zero.mpr haq)) (mul_ne_zero happ hapq)

/-- Multiplying any 3D discrete BKP solution by a linear-exponential gauge factor
`A * α^i * β^j * γ^k` preserves `IsLatticeSol3D (u0MiwaPoly 1 (-1))`. -/
theorem isLatticeSol3D_bkp_gauge {τ : ℤ × ℤ × ℤ → K}
    (hτ : IsLatticeSol3D (u0MiwaPoly (1 : K) (-1)) τ)
    (A : K) {α β γ : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    IsLatticeSol3D (u0MiwaPoly (1 : K) (-1))
      (fun p ↦ A * α ^ p.1 * β ^ p.2.1 * γ ^ p.2.2 * τ p) := by
  intro i j k
  have h := hτ i j k
  rw [eval_u0MiwaPoly_bkp] at h ⊢
  simp only [cubeVertices3D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zpow_add_one₀ hα, zpow_add_one₀ hβ, zpow_add_one₀ hγ] at h ⊢
  linear_combination (A ^ 2 * (α ^ i) ^ 2 * α * (β ^ j) ^ 2 * β * (γ ^ k) ^ 2 * γ) * h

/-- The 3D discrete BKP 1-soliton `τ`-function. -/
def bkpOneSoliton3D (a₁ a₂ a₃ p q c : K) (x : ℤ × ℤ × ℤ) : K :=
  bkpEta a₁ a₂ ^ (x.1 * x.2.1) * bkpEta a₁ a₃ ^ (x.1 * x.2.2) * bkpEta a₂ a₃ ^ (x.2.1 * x.2.2) *
    (1 + c * bkpLam a₁ p q ^ x.1 * bkpLam a₂ p q ^ x.2.1 * bkpLam a₃ p q ^ x.2.2)

/-- The 4D discrete BKP 1-soliton `τ`-function. -/
def sBKP_bkpOneSoliton4D (a₁ a₂ a₃ a₄ p q c : K) (x : ℤ × ℤ × ℤ × ℤ) : K :=
  bkpEta a₁ a₂ ^ (x.1 * x.2.1) * bkpEta a₁ a₃ ^ (x.1 * x.2.2.1) *
    bkpEta a₁ a₄ ^ (x.1 * x.2.2.2) * bkpEta a₂ a₃ ^ (x.2.1 * x.2.2.1) *
    bkpEta a₂ a₄ ^ (x.2.1 * x.2.2.2) * bkpEta a₃ a₄ ^ (x.2.2.1 * x.2.2.2) *
    (1 + c * bkpLam a₁ p q ^ x.1 * bkpLam a₂ p q ^ x.2.1 *
      bkpLam a₃ p q ^ x.2.2.1 * bkpLam a₄ p q ^ x.2.2.2)

/-- The 5D discrete BKP 1-soliton `τ`-function. -/
def bkpOneSoliton5D (a₁ a₂ a₃ a₄ a₅ p q c : K) (x : ℤ × ℤ × ℤ × ℤ × ℤ) : K :=
  bkpEta a₁ a₂ ^ (x.1 * x.2.1) * bkpEta a₁ a₃ ^ (x.1 * x.2.2.1) *
    bkpEta a₁ a₄ ^ (x.1 * x.2.2.2.1) * bkpEta a₁ a₅ ^ (x.1 * x.2.2.2.2) *
    bkpEta a₂ a₃ ^ (x.2.1 * x.2.2.1) * bkpEta a₂ a₄ ^ (x.2.1 * x.2.2.2.1) *
    bkpEta a₂ a₅ ^ (x.2.1 * x.2.2.2.2) * bkpEta a₃ a₄ ^ (x.2.2.1 * x.2.2.2.1) *
    bkpEta a₃ a₅ ^ (x.2.2.1 * x.2.2.2.2) * bkpEta a₄ a₅ ^ (x.2.2.2.1 * x.2.2.2.2) *
    (1 + c * bkpLam a₁ p q ^ x.1 * bkpLam a₂ p q ^ x.2.1 *
      bkpLam a₃ p q ^ x.2.2.1 * bkpLam a₄ p q ^ x.2.2.2.1 * bkpLam a₅ p q ^ x.2.2.2.2)

/-- The core rational identity underlying the discrete BKP 1-soliton: the coefficients of `E^0`,
`E^1`, and `E^2` all vanish identically in the parameters `a₁, a₂, a₃, p, q`. -/
private theorem bkp_oneSoliton_dispersion (a₁ a₂ a₃ p q E : K)
    (h12 : a₁ + a₂ ≠ 0) (h13 : a₁ + a₃ ≠ 0) (h23 : a₂ + a₃ ≠ 0)
    (h1p : a₁ + p ≠ 0) (h1q : a₁ + q ≠ 0)
    (h2p : a₂ + p ≠ 0) (h2q : a₂ + q ≠ 0)
    (h3p : a₃ + p ≠ 0) (h3q : a₃ + q ≠ 0) :
    bkpEta a₁ a₂ * bkpEta a₁ a₃ * bkpEta a₂ a₃ * (1 + E) *
        (1 + bkpLam a₁ p q * bkpLam a₂ p q * bkpLam a₃ p q * E) -
      bkpEta a₂ a₃ * (1 + bkpLam a₁ p q * E) * (1 + bkpLam a₂ p q * bkpLam a₃ p q * E) +
      bkpEta a₁ a₃ * (1 + bkpLam a₂ p q * E) * (1 + bkpLam a₁ p q * bkpLam a₃ p q * E) -
      bkpEta a₁ a₂ * (1 + bkpLam a₃ p q * E) * (1 + bkpLam a₁ p q * bkpLam a₂ p q * E) = 0 := by
  simp only [bkpEta, bkpLam]
  field_simp
  ring

/-- **3D Discrete BKP 1-Soliton Theorem**: `bkpOneSoliton3D` is an exact global 3D solution of
`u0MiwaPoly 1 (-1)`. -/
theorem isLatticeSol3D_bkp_oneSoliton {a₁ a₂ a₃ p q : K} (c : K)
    (hd12 : a₁ ≠ a₂) (hd13 : a₁ ≠ a₃) (hd23 : a₂ ≠ a₃)
    (hs12 : a₁ + a₂ ≠ 0) (hs13 : a₁ + a₃ ≠ 0) (hs23 : a₂ + a₃ ≠ 0)
    (hp1 : a₁ ≠ p) (hq1 : a₁ ≠ q) (hsp1 : a₁ + p ≠ 0) (hsq1 : a₁ + q ≠ 0)
    (hp2 : a₂ ≠ p) (hq2 : a₂ ≠ q) (hsp2 : a₂ + p ≠ 0) (hsq2 : a₂ + q ≠ 0)
    (hp3 : a₃ ≠ p) (hq3 : a₃ ≠ q) (hsp3 : a₃ + p ≠ 0) (hsq3 : a₃ + q ≠ 0) :
    IsLatticeSol3D (u0MiwaPoly (1 : K) (-1)) (bkpOneSoliton3D a₁ a₂ a₃ p q c) := by
  have he12 : bkpEta a₁ a₂ ≠ 0 := bkpEta_ne_zero hd12 hs12
  have he13 : bkpEta a₁ a₃ ≠ 0 := bkpEta_ne_zero hd13 hs13
  have he23 : bkpEta a₂ a₃ ≠ 0 := bkpEta_ne_zero hd23 hs23
  have hL1 : bkpLam a₁ p q ≠ 0 := bkpLam_ne_zero hp1 hq1 hsp1 hsq1
  have hL2 : bkpLam a₂ p q ≠ 0 := bkpLam_ne_zero hp2 hq2 hsp2 hsq2
  have hL3 : bkpLam a₃ p q ≠ 0 := bkpLam_ne_zero hp3 hq3 hsp3 hsq3
  intro i j k
  rw [eval_u0MiwaPoly_bkp]
  set e12 := bkpEta a₁ a₂
  set e13 := bkpEta a₁ a₃
  set e23 := bkpEta a₂ a₃
  set L1 := bkpLam a₁ p q
  set L2 := bkpLam a₂ p q
  set L3 := bkpLam a₃ p q
  set E := c * L1 ^ i * L2 ^ j * L3 ^ k
  have hdisp := bkp_oneSoliton_dispersion a₁ a₂ a₃ p q E hs12 hs13 hs23 hsp1 hsq1 hsp2 hsq2 hsp3 hsq3
  -- Expand all zpow shifts using `zpow_add₀`
  have z12a : e12 ^ ((i + 1) * j) = e12 ^ (i * j) * e12 ^ j := by
    rw [show (i + 1) * j = i * j + j by ring, zpow_add₀ he12]
  have z12b : e12 ^ (i * (j + 1)) = e12 ^ (i * j) * e12 ^ i := by
    rw [show i * (j + 1) = i * j + i by ring, zpow_add₀ he12]
  have z12c : e12 ^ ((i + 1) * (j + 1)) = e12 ^ (i * j) * e12 ^ i * e12 ^ j * e12 := by
    rw [show (i + 1) * (j + 1) = i * j + i + j + 1 by ring,
      zpow_add_one₀ he12, zpow_add₀ he12, zpow_add₀ he12]
  have z13a : e13 ^ ((i + 1) * k) = e13 ^ (i * k) * e13 ^ k := by
    rw [show (i + 1) * k = i * k + k by ring, zpow_add₀ he13]
  have z13b : e13 ^ (i * (k + 1)) = e13 ^ (i * k) * e13 ^ i := by
    rw [show i * (k + 1) = i * k + i by ring, zpow_add₀ he13]
  have z13c : e13 ^ ((i + 1) * (k + 1)) = e13 ^ (i * k) * e13 ^ i * e13 ^ k * e13 := by
    rw [show (i + 1) * (k + 1) = i * k + i + k + 1 by ring,
      zpow_add_one₀ he13, zpow_add₀ he13, zpow_add₀ he13]
  have z23a : e23 ^ ((j + 1) * k) = e23 ^ (j * k) * e23 ^ k := by
    rw [show (j + 1) * k = j * k + k by ring, zpow_add₀ he23]
  have z23b : e23 ^ (j * (k + 1)) = e23 ^ (j * k) * e23 ^ j := by
    rw [show j * (k + 1) = j * k + j by ring, zpow_add₀ he23]
  have z23c : e23 ^ ((j + 1) * (k + 1)) = e23 ^ (j * k) * e23 ^ j * e23 ^ k * e23 := by
    rw [show (j + 1) * (k + 1) = j * k + j + k + 1 by ring,
      zpow_add_one₀ he23, zpow_add₀ he23, zpow_add₀ he23]
  simp only [cubeVertices3D, bkpOneSoliton3D, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  change (e12 ^ (i * j) * e13 ^ (i * k) * e23 ^ (j * k) * (1 + c * L1 ^ i * L2 ^ j * L3 ^ k)) *
      (e12 ^ ((i + 1) * (j + 1)) * e13 ^ ((i + 1) * (k + 1)) * e23 ^ ((j + 1) * (k + 1)) *
        (1 + c * L1 ^ (i + 1) * L2 ^ (j + 1) * L3 ^ (k + 1))) -
    (e12 ^ ((i + 1) * j) * e13 ^ ((i + 1) * k) * e23 ^ (j * k) *
        (1 + c * L1 ^ (i + 1) * L2 ^ j * L3 ^ k)) *
      (e12 ^ (i * (j + 1)) * e13 ^ (i * (k + 1)) * e23 ^ ((j + 1) * (k + 1)) *
        (1 + c * L1 ^ i * L2 ^ (j + 1) * L3 ^ (k + 1))) +
    (e12 ^ (i * (j + 1)) * e13 ^ (i * k) * e23 ^ ((j + 1) * k) *
        (1 + c * L1 ^ i * L2 ^ (j + 1) * L3 ^ k)) *
      (e12 ^ ((i + 1) * j) * e13 ^ ((i + 1) * (k + 1)) * e23 ^ (j * (k + 1)) *
        (1 + c * L1 ^ (i + 1) * L2 ^ j * L3 ^ (k + 1))) -
    (e12 ^ (i * j) * e13 ^ (i * (k + 1)) * e23 ^ (j * (k + 1)) *
        (1 + c * L1 ^ i * L2 ^ j * L3 ^ (k + 1))) *
      (e12 ^ ((i + 1) * (j + 1)) * e13 ^ ((i + 1) * k) * e23 ^ ((j + 1) * k) *
        (1 + c * L1 ^ (i + 1) * L2 ^ (j + 1) * L3 ^ k)) = 0
  rw [z12a, z12b, z12c, z13a, z13b, z13c, z23a, z23b, z23c,
    zpow_add_one₀ hL1, zpow_add_one₀ hL2, zpow_add_one₀ hL3]
  linear_combination
    ((e12 ^ (i * j)) ^ 2 * e12 ^ i * e12 ^ j * (e13 ^ (i * k)) ^ 2 * e13 ^ i * e13 ^ k *
      (e23 ^ (j * k)) ^ 2 * e23 ^ j * e23 ^ k) * hdisp

/-- **4D Discrete BKP 1-Soliton Theorem**: `sBKP_bkpOneSoliton4D` is an exact global 4D solution of
`u0MiwaPoly 1 (-1)`. -/
theorem isLatticeSol4D_bkp_oneSoliton {a₁ a₂ a₃ a₄ p q : K} (c : K)
    (hd12 : a₁ ≠ a₂) (hd13 : a₁ ≠ a₃) (hd14 : a₁ ≠ a₄)
    (hd23 : a₂ ≠ a₃) (hd24 : a₂ ≠ a₄) (hd34 : a₃ ≠ a₄)
    (hs12 : a₁ + a₂ ≠ 0) (hs13 : a₁ + a₃ ≠ 0) (hs14 : a₁ + a₄ ≠ 0)
    (hs23 : a₂ + a₃ ≠ 0) (hs24 : a₂ + a₄ ≠ 0) (hs34 : a₃ + a₄ ≠ 0)
    (hp1 : a₁ ≠ p) (hq1 : a₁ ≠ q) (hsp1 : a₁ + p ≠ 0) (hsq1 : a₁ + q ≠ 0)
    (hp2 : a₂ ≠ p) (hq2 : a₂ ≠ q) (hsp2 : a₂ + p ≠ 0) (hsq2 : a₂ + q ≠ 0)
    (hp3 : a₃ ≠ p) (hq3 : a₃ ≠ q) (hsp3 : a₃ + p ≠ 0) (hsq3 : a₃ + q ≠ 0)
    (hp4 : a₄ ≠ p) (hq4 : a₄ ≠ q) (hsp4 : a₄ + p ≠ 0) (hsq4 : a₄ + q ≠ 0) :
    IsLatticeSol4D (u0MiwaPoly (1 : K) (-1)) (sBKP_bkpOneSoliton4D a₁ a₂ a₃ a₄ p q c) := by
  have he12 : bkpEta a₁ a₂ ≠ 0 := bkpEta_ne_zero hd12 hs12
  have he13 : bkpEta a₁ a₃ ≠ 0 := bkpEta_ne_zero hd13 hs13
  have he14 : bkpEta a₁ a₄ ≠ 0 := bkpEta_ne_zero hd14 hs14
  have he23 : bkpEta a₂ a₃ ≠ 0 := bkpEta_ne_zero hd23 hs23
  have he24 : bkpEta a₂ a₄ ≠ 0 := bkpEta_ne_zero hd24 hs24
  have he34 : bkpEta a₃ a₄ ≠ 0 := bkpEta_ne_zero hd34 hs34
  refine ⟨fun l ↦ ?_, fun k ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · have h := isLatticeSol3D_bkp_gauge
      (isLatticeSol3D_bkp_oneSoliton (c * bkpLam a₄ p q ^ l)
        hd12 hd13 hd23 hs12 hs13 hs23 hp1 hq1 hsp1 hsq1 hp2 hq2 hsp2 hsq2 hp3 hq3 hsp3 hsq3)
      1 (zpow_ne_zero l he14) (zpow_ne_zero l he24) (zpow_ne_zero l he34)
    convert h using 1
    ext x
    simp only [sBKP_bkpOneSoliton4D, bkpOneSoliton3D, one_mul, ← zpow_mul]
    rw [mul_comm l x.1, mul_comm l x.2.1, mul_comm l x.2.2]
    ring
  · have h := isLatticeSol3D_bkp_gauge
      (isLatticeSol3D_bkp_oneSoliton (c * bkpLam a₃ p q ^ k)
        hd12 hd14 hd24 hs12 hs14 hs24 hp1 hq1 hsp1 hsq1 hp2 hq2 hsp2 hsq2 hp4 hq4 hsp4 hsq4)
      1 (zpow_ne_zero k he13) (zpow_ne_zero k he23) (zpow_ne_zero k he34)
    convert h using 1
    ext x
    simp only [sBKP_bkpOneSoliton4D, bkpOneSoliton3D, one_mul, ← zpow_mul]
    rw [mul_comm k x.1, mul_comm k x.2.1]
    ring
  · have h := isLatticeSol3D_bkp_gauge
      (isLatticeSol3D_bkp_oneSoliton (c * bkpLam a₂ p q ^ j)
        hd13 hd14 hd34 hs13 hs14 hs34 hp1 hq1 hsp1 hsq1 hp3 hq3 hsp3 hsq3 hp4 hq4 hsp4 hsq4)
      1 (zpow_ne_zero j he12) (zpow_ne_zero j he23) (zpow_ne_zero j he24)
    convert h using 1
    ext x
    simp only [sBKP_bkpOneSoliton4D, bkpOneSoliton3D, one_mul, ← zpow_mul]
    rw [mul_comm j x.1]
    ring
  · have h := isLatticeSol3D_bkp_gauge
      (isLatticeSol3D_bkp_oneSoliton (c * bkpLam a₁ p q ^ i)
        hd23 hd24 hd34 hs23 hs24 hs34 hp2 hq2 hsp2 hsq2 hp3 hq3 hsp3 hsq3 hp4 hq4 hsp4 hsq4)
      1 (zpow_ne_zero i he12) (zpow_ne_zero i he13) (zpow_ne_zero i he14)
    convert h using 1
    ext x
    simp only [sBKP_bkpOneSoliton4D, bkpOneSoliton3D, one_mul, ← zpow_mul]
    ring

/-- **5D Discrete BKP 1-Soliton Theorem**: `bkpOneSoliton5D` solves discrete BKP on all six 3D
coordinate faces containing direction 5. -/
theorem isBKP5DFaces5_oneSoliton {a₁ a₂ a₃ a₄ a₅ p q : K} (c : K)
    (hd12 : a₁ ≠ a₂) (hd13 : a₁ ≠ a₃) (hd14 : a₁ ≠ a₄) (hd15 : a₁ ≠ a₅)
    (hd23 : a₂ ≠ a₃) (hd24 : a₂ ≠ a₄) (hd25 : a₂ ≠ a₅)
    (hd34 : a₃ ≠ a₄) (hd35 : a₃ ≠ a₅) (hd45 : a₄ ≠ a₅)
    (hs12 : a₁ + a₂ ≠ 0) (hs13 : a₁ + a₃ ≠ 0) (hs14 : a₁ + a₄ ≠ 0) (hs15 : a₁ + a₅ ≠ 0)
    (hs23 : a₂ + a₃ ≠ 0) (hs24 : a₂ + a₄ ≠ 0) (hs25 : a₂ + a₅ ≠ 0)
    (hs34 : a₃ + a₄ ≠ 0) (hs35 : a₃ + a₅ ≠ 0) (hs45 : a₄ + a₅ ≠ 0)
    (hp1 : a₁ ≠ p) (hq1 : a₁ ≠ q) (hsp1 : a₁ + p ≠ 0) (hsq1 : a₁ + q ≠ 0)
    (hp2 : a₂ ≠ p) (hq2 : a₂ ≠ q) (hsp2 : a₂ + p ≠ 0) (hsq2 : a₂ + q ≠ 0)
    (hp3 : a₃ ≠ p) (hq3 : a₃ ≠ q) (hsp3 : a₃ + p ≠ 0) (hsq3 : a₃ + q ≠ 0)
    (hp4 : a₄ ≠ p) (hq4 : a₄ ≠ q) (hsp4 : a₄ + p ≠ 0) (hsq4 : a₄ + q ≠ 0)
    (hp5 : a₅ ≠ p) (hq5 : a₅ ≠ q) (hsp5 : a₅ + p ≠ 0) (hsq5 : a₅ + q ≠ 0) :
    IsBKP5DFaces5 (bkpOneSoliton5D a₁ a₂ a₃ a₄ a₅ p q c) := by
  have he12 : bkpEta a₁ a₂ ≠ 0 := bkpEta_ne_zero hd12 hs12
  have he13 : bkpEta a₁ a₃ ≠ 0 := bkpEta_ne_zero hd13 hs13
  have he14 : bkpEta a₁ a₄ ≠ 0 := bkpEta_ne_zero hd14 hs14
  have he15 : bkpEta a₁ a₅ ≠ 0 := bkpEta_ne_zero hd15 hs15
  have he23 : bkpEta a₂ a₃ ≠ 0 := bkpEta_ne_zero hd23 hs23
  have he24 : bkpEta a₂ a₄ ≠ 0 := bkpEta_ne_zero hd24 hs24
  have he25 : bkpEta a₂ a₅ ≠ 0 := bkpEta_ne_zero hd25 hs25
  have he34 : bkpEta a₃ a₄ ≠ 0 := bkpEta_ne_zero hd34 hs34
  have he35 : bkpEta a₃ a₅ ≠ 0 := bkpEta_ne_zero hd35 hs35
  have he45 : bkpEta a₄ a₅ ≠ 0 := bkpEta_ne_zero hd45 hs45
  refine ⟨fun k l ↦ ?_, fun j l ↦ ?_, fun j k ↦ ?_, fun i l ↦ ?_, fun i k ↦ ?_, fun i j ↦ ?_⟩
  · have h := isLatticeSol3D_bkp_gauge
      (isLatticeSol3D_bkp_oneSoliton (c * bkpLam a₃ p q ^ k * bkpLam a₄ p q ^ l)
        hd12 hd15 hd25 hs12 hs15 hs25 hp1 hq1 hsp1 hsq1 hp2 hq2 hsp2 hsq2 hp5 hq5 hsp5 hsq5)
      (bkpEta a₃ a₄ ^ (k * l))
      (mul_ne_zero (zpow_ne_zero k he13) (zpow_ne_zero l he14))
      (mul_ne_zero (zpow_ne_zero k he23) (zpow_ne_zero l he24))
      (mul_ne_zero (zpow_ne_zero k he35) (zpow_ne_zero l he45))
    convert h using 1; ext x
    simp only [bkpOneSoliton5D, bkpOneSoliton3D, mul_zpow, ← zpow_mul]
    rw [mul_comm k x.1, mul_comm l x.1, mul_comm k x.2.1, mul_comm l x.2.1]; ring
  · have h := isLatticeSol3D_bkp_gauge
      (isLatticeSol3D_bkp_oneSoliton (c * bkpLam a₂ p q ^ j * bkpLam a₄ p q ^ l)
        hd13 hd15 hd35 hs13 hs15 hs35 hp1 hq1 hsp1 hsq1 hp3 hq3 hsp3 hsq3 hp5 hq5 hsp5 hsq5)
      (bkpEta a₂ a₄ ^ (j * l))
      (mul_ne_zero (zpow_ne_zero j he12) (zpow_ne_zero l he14))
      (mul_ne_zero (zpow_ne_zero j he23) (zpow_ne_zero l he34))
      (mul_ne_zero (zpow_ne_zero j he25) (zpow_ne_zero l he45))
    convert h using 1; ext x
    simp only [bkpOneSoliton5D, bkpOneSoliton3D, mul_zpow, ← zpow_mul]
    rw [mul_comm j x.1, mul_comm l x.1, mul_comm l x.2.1]; ring
  · have h := isLatticeSol3D_bkp_gauge
      (isLatticeSol3D_bkp_oneSoliton (c * bkpLam a₂ p q ^ j * bkpLam a₃ p q ^ k)
        hd14 hd15 hd45 hs14 hs15 hs45 hp1 hq1 hsp1 hsq1 hp4 hq4 hsp4 hsq4 hp5 hq5 hsp5 hsq5)
      (bkpEta a₂ a₃ ^ (j * k))
      (mul_ne_zero (zpow_ne_zero j he12) (zpow_ne_zero k he13))
      (mul_ne_zero (zpow_ne_zero j he24) (zpow_ne_zero k he34))
      (mul_ne_zero (zpow_ne_zero j he25) (zpow_ne_zero k he35))
    convert h using 1; ext x
    simp only [bkpOneSoliton5D, bkpOneSoliton3D, mul_zpow, ← zpow_mul]
    rw [mul_comm j x.1, mul_comm k x.1]; ring
  · have h := isLatticeSol3D_bkp_gauge
      (isLatticeSol3D_bkp_oneSoliton (c * bkpLam a₁ p q ^ i * bkpLam a₄ p q ^ l)
        hd23 hd25 hd35 hs23 hs25 hs35 hp2 hq2 hsp2 hsq2 hp3 hq3 hsp3 hsq3 hp5 hq5 hsp5 hsq5)
      (bkpEta a₁ a₄ ^ (i * l))
      (mul_ne_zero (zpow_ne_zero i he12) (zpow_ne_zero l he24))
      (mul_ne_zero (zpow_ne_zero i he13) (zpow_ne_zero l he34))
      (mul_ne_zero (zpow_ne_zero i he15) (zpow_ne_zero l he45))
    convert h using 1; ext x
    simp only [bkpOneSoliton5D, bkpOneSoliton3D, mul_zpow, ← zpow_mul]
    rw [mul_comm l x.1, mul_comm l x.2.1]; ring
  · have h := isLatticeSol3D_bkp_gauge
      (isLatticeSol3D_bkp_oneSoliton (c * bkpLam a₁ p q ^ i * bkpLam a₃ p q ^ k)
        hd24 hd25 hd45 hs24 hs25 hs45 hp2 hq2 hsp2 hsq2 hp4 hq4 hsp4 hsq4 hp5 hq5 hsp5 hsq5)
      (bkpEta a₁ a₃ ^ (i * k))
      (mul_ne_zero (zpow_ne_zero i he12) (zpow_ne_zero k he23))
      (mul_ne_zero (zpow_ne_zero i he14) (zpow_ne_zero k he34))
      (mul_ne_zero (zpow_ne_zero i he15) (zpow_ne_zero k he35))
    convert h using 1; ext x
    simp only [bkpOneSoliton5D, bkpOneSoliton3D, mul_zpow, ← zpow_mul]
    rw [mul_comm k x.1]; ring
  · have h := isLatticeSol3D_bkp_gauge
      (isLatticeSol3D_bkp_oneSoliton (c * bkpLam a₁ p q ^ i * bkpLam a₂ p q ^ j)
        hd34 hd35 hd45 hs34 hs35 hs45 hp3 hq3 hsp3 hsq3 hp4 hq4 hsp4 hsq4 hp5 hq5 hsp5 hsq5)
      (bkpEta a₁ a₂ ^ (i * j))
      (mul_ne_zero (zpow_ne_zero i he13) (zpow_ne_zero j he23))
      (mul_ne_zero (zpow_ne_zero i he14) (zpow_ne_zero j he24))
      (mul_ne_zero (zpow_ne_zero i he15) (zpow_ne_zero j he25))
    convert h using 1; ext x
    simp only [bkpOneSoliton5D, bkpOneSoliton3D, mul_zpow, ← zpow_mul]
    ring

/-! ### 4.3 Explicit 3D & 4D Schwarzian BKP 1-solitons and level-twisted 1-solitons -/

/-- Explicit closed-form **3D Schwarzian BKP 1-soliton**:
`φ(i,j,k) = ((a₁-a₄)/(a₁+a₄))^i ((a₂-a₄)/(a₂+a₄))^j ((a₃-a₄)/(a₃+a₄))^k`
`          * (1 + c L₄ L₁^i L₂^j L₃^k) / (1 + c L₁^i L₂^j L₃^k)`. -/
def sBKPOneSoliton3D (a₁ a₂ a₃ a₄ p q c : K) (x : ℤ × ℤ × ℤ) : K :=
  bkpEta a₁ a₄ ^ x.1 * bkpEta a₂ a₄ ^ x.2.1 * bkpEta a₃ a₄ ^ x.2.2 *
    ((1 + c * bkpLam a₄ p q * bkpLam a₁ p q ^ x.1 * bkpLam a₂ p q ^ x.2.1 *
        bkpLam a₃ p q ^ x.2.2) /
      (1 + c * bkpLam a₁ p q ^ x.1 * bkpLam a₂ p q ^ x.2.1 * bkpLam a₃ p q ^ x.2.2))

/-- Explicit closed-form **4D Schwarzian BKP 1-soliton**:
`Φ(i,j,k,l) = ((a₁-a₅)/(a₁+a₅))^i ((a₂-a₅)/(a₂+a₅))^j ((a₃-a₅)/(a₃+a₅))^k ((a₄-a₅)/(a₄+a₅))^l`
`            * (1 + c L₅ L₁^i L₂^j L₃^k L₄^l) / (1 + c L₁^i L₂^j L₃^k L₄^l)`. -/
def sBKPOneSoliton4D (a₁ a₂ a₃ a₄ a₅ p q c : K) (x : ℤ × ℤ × ℤ × ℤ) : K :=
  bkpEta a₁ a₅ ^ x.1 * bkpEta a₂ a₅ ^ x.2.1 * bkpEta a₃ a₅ ^ x.2.2.1 * bkpEta a₄ a₅ ^ x.2.2.2 *
    ((1 + c * bkpLam a₅ p q * bkpLam a₁ p q ^ x.1 * bkpLam a₂ p q ^ x.2.1 *
        bkpLam a₃ p q ^ x.2.2.1 * bkpLam a₄ p q ^ x.2.2.2) /
      (1 + c * bkpLam a₁ p q ^ x.1 * bkpLam a₂ p q ^ x.2.1 *
        bkpLam a₃ p q ^ x.2.2.1 * bkpLam a₄ p q ^ x.2.2.2))

/-- **3D Schwarzian BKP 1-Soliton Theorem**: `sBKPOneSoliton3D` is an exact global 3D solution of
`sBKPc 0`, obtained as the `τ(·, 1) / τ(·, 0)` ratio of the 4D discrete BKP 1-soliton. -/
theorem isLatticeSol3D_sBKP0_oneSoliton {a₁ a₂ a₃ a₄ p q : K} (c : K)
    (hd12 : a₁ ≠ a₂) (hd13 : a₁ ≠ a₃) (hd14 : a₁ ≠ a₄)
    (hd23 : a₂ ≠ a₃) (hd24 : a₂ ≠ a₄) (hd34 : a₃ ≠ a₄)
    (hs12 : a₁ + a₂ ≠ 0) (hs13 : a₁ + a₃ ≠ 0) (hs14 : a₁ + a₄ ≠ 0)
    (hs23 : a₂ + a₃ ≠ 0) (hs24 : a₂ + a₄ ≠ 0) (hs34 : a₃ + a₄ ≠ 0)
    (hp1 : a₁ ≠ p) (hq1 : a₁ ≠ q) (hsp1 : a₁ + p ≠ 0) (hsq1 : a₁ + q ≠ 0)
    (hp2 : a₂ ≠ p) (hq2 : a₂ ≠ q) (hsp2 : a₂ + p ≠ 0) (hsq2 : a₂ + q ≠ 0)
    (hp3 : a₃ ≠ p) (hq3 : a₃ ≠ q) (hsp3 : a₃ + p ≠ 0) (hsq3 : a₃ + q ≠ 0)
    (hp4 : a₄ ≠ p) (hq4 : a₄ ≠ q) (hsp4 : a₄ + p ≠ 0) (hsq4 : a₄ + q ≠ 0)
    (hden : ∀ x : ℤ × ℤ × ℤ,
      1 + c * bkpLam a₁ p q ^ x.1 * bkpLam a₂ p q ^ x.2.1 * bkpLam a₃ p q ^ x.2.2 ≠ 0) :
    IsLatticeSol3D (sBKPc (0 : K)) (sBKPOneSoliton3D a₁ a₂ a₃ a₄ p q c) := by
  have he12 : bkpEta a₁ a₂ ≠ 0 := bkpEta_ne_zero hd12 hs12
  have he13 : bkpEta a₁ a₃ ≠ 0 := bkpEta_ne_zero hd13 hs13
  have he23 : bkpEta a₂ a₃ ≠ 0 := bkpEta_ne_zero hd23 hs23
  have hτ := isLatticeSol4D_bkp_oneSoliton c hd12 hd13 hd14 hd23 hd24 hd34
    hs12 hs13 hs14 hs23 hs24 hs34 hp1 hq1 hsp1 hsq1 hp2 hq2 hsp2 hsq2 hp3 hq3 hsp3 hsq3
    hp4 hq4 hsp4 hsq4
  have hτ0 : ∀ i j k : ℤ, sBKP_bkpOneSoliton4D a₁ a₂ a₃ a₄ p q c (i, j, k, 0) ≠ 0 := by
    intro i j k
    simp only [sBKP_bkpOneSoliton4D, mul_zero, zpow_zero, mul_one]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ he12) (zpow_ne_zero _ he13))
      (zpow_ne_zero _ he23)) (hden (i, j, k))
  have hsol := isLatticeSol3D_sBKP0_of_bkp4D _ hτ hτ0
  convert hsol using 1
  ext x
  have hbg : bkpEta a₁ a₂ ^ (x.1 * x.2.1) * bkpEta a₁ a₃ ^ (x.1 * x.2.2) *
      bkpEta a₂ a₃ ^ (x.2.1 * x.2.2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (zpow_ne_zero _ he12) (zpow_ne_zero _ he13)) (zpow_ne_zero _ he23)
  have hd := hden x
  simp only [sBKPOneSoliton3D, sBKP_bkpOneSoliton4D, mul_one, mul_zero, zpow_one, zpow_zero]
  field_simp

/-- **4D Schwarzian BKP 1-Soliton Theorem**: `sBKPOneSoliton4D` is an exact global 4D solution of
`sBKPc 0`, obtained as the `T(·, 1) / T(·, 0)` ratio of the 5D discrete BKP 1-soliton. -/
theorem isLatticeSol4D_sBKP0_oneSoliton {a₁ a₂ a₃ a₄ a₅ p q : K} (c : K)
    (hd12 : a₁ ≠ a₂) (hd13 : a₁ ≠ a₃) (hd14 : a₁ ≠ a₄) (hd15 : a₁ ≠ a₅)
    (hd23 : a₂ ≠ a₃) (hd24 : a₂ ≠ a₄) (hd25 : a₂ ≠ a₅)
    (hd34 : a₃ ≠ a₄) (hd35 : a₃ ≠ a₅) (hd45 : a₄ ≠ a₅)
    (hs12 : a₁ + a₂ ≠ 0) (hs13 : a₁ + a₃ ≠ 0) (hs14 : a₁ + a₄ ≠ 0) (hs15 : a₁ + a₅ ≠ 0)
    (hs23 : a₂ + a₃ ≠ 0) (hs24 : a₂ + a₄ ≠ 0) (hs25 : a₂ + a₅ ≠ 0)
    (hs34 : a₃ + a₄ ≠ 0) (hs35 : a₃ + a₅ ≠ 0) (hs45 : a₄ + a₅ ≠ 0)
    (hp1 : a₁ ≠ p) (hq1 : a₁ ≠ q) (hsp1 : a₁ + p ≠ 0) (hsq1 : a₁ + q ≠ 0)
    (hp2 : a₂ ≠ p) (hq2 : a₂ ≠ q) (hsp2 : a₂ + p ≠ 0) (hsq2 : a₂ + q ≠ 0)
    (hp3 : a₃ ≠ p) (hq3 : a₃ ≠ q) (hsp3 : a₃ + p ≠ 0) (hsq3 : a₃ + q ≠ 0)
    (hp4 : a₄ ≠ p) (hq4 : a₄ ≠ q) (hsp4 : a₄ + p ≠ 0) (hsq4 : a₄ + q ≠ 0)
    (hp5 : a₅ ≠ p) (hq5 : a₅ ≠ q) (hsp5 : a₅ + p ≠ 0) (hsq5 : a₅ + q ≠ 0)
    (hden : ∀ x : ℤ × ℤ × ℤ × ℤ,
      1 + c * bkpLam a₁ p q ^ x.1 * bkpLam a₂ p q ^ x.2.1 *
        bkpLam a₃ p q ^ x.2.2.1 * bkpLam a₄ p q ^ x.2.2.2 ≠ 0) :
    IsLatticeSol4D (sBKPc (0 : K)) (sBKPOneSoliton4D a₁ a₂ a₃ a₄ a₅ p q c) := by
  have he12 : bkpEta a₁ a₂ ≠ 0 := bkpEta_ne_zero hd12 hs12
  have he13 : bkpEta a₁ a₃ ≠ 0 := bkpEta_ne_zero hd13 hs13
  have he14 : bkpEta a₁ a₄ ≠ 0 := bkpEta_ne_zero hd14 hs14
  have he23 : bkpEta a₂ a₃ ≠ 0 := bkpEta_ne_zero hd23 hs23
  have he24 : bkpEta a₂ a₄ ≠ 0 := bkpEta_ne_zero hd24 hs24
  have he34 : bkpEta a₃ a₄ ≠ 0 := bkpEta_ne_zero hd34 hs34
  have hT := isBKP5DFaces5_oneSoliton c hd12 hd13 hd14 hd15 hd23 hd24 hd25 hd34 hd35 hd45
    hs12 hs13 hs14 hs15 hs23 hs24 hs25 hs34 hs35 hs45
    hp1 hq1 hsp1 hsq1 hp2 hq2 hsp2 hsq2 hp3 hq3 hsp3 hsq3 hp4 hq4 hsp4 hsq4 hp5 hq5 hsp5 hsq5
  have hT0 : ∀ i j k l : ℤ, bkpOneSoliton5D a₁ a₂ a₃ a₄ a₅ p q c (i, j, k, l, 0) ≠ 0 := by
    intro i j k l
    simp only [bkpOneSoliton5D, mul_zero, zpow_zero, mul_one]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (zpow_ne_zero _ he12) (zpow_ne_zero _ he13)) (zpow_ne_zero _ he14))
      (zpow_ne_zero _ he23)) (zpow_ne_zero _ he24)) (zpow_ne_zero _ he34))
      (hden (i, j, k, l))
  have hsol := isLatticeSol4D_sBKP0_of_bkp5D _ hT hT0
  convert hsol using 1
  ext x
  have hbg : bkpEta a₁ a₂ ^ (x.1 * x.2.1) * bkpEta a₁ a₃ ^ (x.1 * x.2.2.1) *
      bkpEta a₁ a₄ ^ (x.1 * x.2.2.2) * bkpEta a₂ a₃ ^ (x.2.1 * x.2.2.1) *
      bkpEta a₂ a₄ ^ (x.2.1 * x.2.2.2) * bkpEta a₃ a₄ ^ (x.2.2.1 * x.2.2.2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (zpow_ne_zero _ he12) (zpow_ne_zero _ he13)) (zpow_ne_zero _ he14))
      (zpow_ne_zero _ he23)) (zpow_ne_zero _ he24)) (zpow_ne_zero _ he34)
  have hd := hden x
  simp only [sBKPOneSoliton4D, bkpOneSoliton5D, mul_one, mul_zero, zpow_one, zpow_zero]
  field_simp

/-- **1-Soliton Solution of Every Level Twist `sBKPγ (gl2Tuple (M ^ 2))`**. -/
theorem isLatticeSol3D_sBKPγ_sq_oneSoliton (M : Matrix.GeneralLinearGroup (Fin 2) K)
    {a₁ a₂ a₃ a₄ p q : K} (c : K)
    (hd12 : a₁ ≠ a₂) (hd13 : a₁ ≠ a₃) (hd14 : a₁ ≠ a₄)
    (hd23 : a₂ ≠ a₃) (hd24 : a₂ ≠ a₄) (hd34 : a₃ ≠ a₄)
    (hs12 : a₁ + a₂ ≠ 0) (hs13 : a₁ + a₃ ≠ 0) (hs14 : a₁ + a₄ ≠ 0)
    (hs23 : a₂ + a₃ ≠ 0) (hs24 : a₂ + a₄ ≠ 0) (hs34 : a₃ + a₄ ≠ 0)
    (hp1 : a₁ ≠ p) (hq1 : a₁ ≠ q) (hsp1 : a₁ + p ≠ 0) (hsq1 : a₁ + q ≠ 0)
    (hp2 : a₂ ≠ p) (hq2 : a₂ ≠ q) (hsp2 : a₂ + p ≠ 0) (hsq2 : a₂ + q ≠ 0)
    (hp3 : a₃ ≠ p) (hq3 : a₃ ≠ q) (hsp3 : a₃ + p ≠ 0) (hsq3 : a₃ + q ≠ 0)
    (hp4 : a₄ ≠ p) (hq4 : a₄ ≠ q) (hsp4 : a₄ + p ≠ 0) (hsq4 : a₄ + q ≠ 0)
    (hden : ∀ x : ℤ × ℤ × ℤ,
      1 + c * bkpLam a₁ p q ^ x.1 * bkpLam a₂ p q ^ x.2.1 * bkpLam a₃ p q ^ x.2.2 ≠ 0)
    (hM : ∀ x : ℤ × ℤ × ℤ, gl2Den (M ^ (-level3 x)) (sBKPOneSoliton3D a₁ a₂ a₃ a₄ p q c x) ≠ 0)
    (hM_up : ∀ x : ℤ × ℤ × ℤ,
      gl2Den (M ^ (2 : ℤ))
        (gl2Act (M ^ (-level3 x)) (sBKPOneSoliton3D a₁ a₂ a₃ a₄ p q c x)) ≠ 0)
    (hM_dn : ∀ x : ℤ × ℤ × ℤ,
      gl2Den (M ^ (-2 : ℤ))
        (gl2Act (M ^ (-level3 x)) (sBKPOneSoliton3D a₁ a₂ a₃ a₄ p q c x)) ≠ 0) :
    IsLatticeSol3D (sBKPγ (gl2Tuple (M ^ 2)))
      (fun x ↦ gl2Act (M ^ (-level3 x)) (sBKPOneSoliton3D a₁ a₂ a₃ a₄ p q c x)) :=
  (isLatticeSol3D_sBKPγ_sq_iff M _ hM hM_up hM_dn).mpr
    (isLatticeSol3D_sBKP0_oneSoliton c hd12 hd13 hd14 hd23 hd24 hd34
      hs12 hs13 hs14 hs23 hs24 hs34 hp1 hq1 hsp1 hsq1 hp2 hq2 hsp2 hsq2 hp3 hq3 hsp3 hsq3
      hp4 hq4 hsp4 hsq4 hden)

/-- **1-Soliton Solution of Every Torus Twist `BKP_μ`** (`μ ≠ 0`). -/
theorem isLatticeSol3D_BKPmu_oneSoliton {μ a₁ a₂ a₃ a₄ p q : K} (hμ : μ ≠ 0) (c : K)
    (hd12 : a₁ ≠ a₂) (hd13 : a₁ ≠ a₃) (hd14 : a₁ ≠ a₄)
    (hd23 : a₂ ≠ a₃) (hd24 : a₂ ≠ a₄) (hd34 : a₃ ≠ a₄)
    (hs12 : a₁ + a₂ ≠ 0) (hs13 : a₁ + a₃ ≠ 0) (hs14 : a₁ + a₄ ≠ 0)
    (hs23 : a₂ + a₃ ≠ 0) (hs24 : a₂ + a₄ ≠ 0) (hs34 : a₃ + a₄ ≠ 0)
    (hp1 : a₁ ≠ p) (hq1 : a₁ ≠ q) (hsp1 : a₁ + p ≠ 0) (hsq1 : a₁ + q ≠ 0)
    (hp2 : a₂ ≠ p) (hq2 : a₂ ≠ q) (hsp2 : a₂ + p ≠ 0) (hsq2 : a₂ + q ≠ 0)
    (hp3 : a₃ ≠ p) (hq3 : a₃ ≠ q) (hsp3 : a₃ + p ≠ 0) (hsq3 : a₃ + q ≠ 0)
    (hp4 : a₄ ≠ p) (hq4 : a₄ ≠ q) (hsp4 : a₄ + p ≠ 0) (hsq4 : a₄ + q ≠ 0)
    (hden : ∀ x : ℤ × ℤ × ℤ,
      1 + c * bkpLam a₁ p q ^ x.1 * bkpLam a₂ p q ^ x.2.1 * bkpLam a₃ p q ^ x.2.2 ≠ 0) :
    IsLatticeSol3D (C (μ ^ 4) * sBKPγ (μ ^ 2, 0, 0, 1))
      (fun x ↦ μ ^ (-level3 x) * sBKPOneSoliton3D a₁ a₂ a₃ a₄ p q c x) :=
  (isLatticeSol3D_BKPmu_iff hμ _).mpr
    (isLatticeSol3D_sBKP0_oneSoliton c hd12 hd13 hd14 hd23 hd24 hd34
      hs12 hs13 hs14 hs23 hs24 hs34 hp1 hq1 hsp1 hsq1 hp2 hq2 hsp2 hsq2 hp3 hq3 hsp3 hsq3
      hp4 hq4 hsp4 hsq4 hden)

/-- **1-Soliton Solution of Every Confluent Affine-Drift Twist `sBKPc (2 * a)`**. -/
theorem isLatticeSol3D_sBKPc_two_mul_oneSoliton (a : K) {a₁ a₂ a₃ a₄ p q : K} (c : K)
    (hd12 : a₁ ≠ a₂) (hd13 : a₁ ≠ a₃) (hd14 : a₁ ≠ a₄)
    (hd23 : a₂ ≠ a₃) (hd24 : a₂ ≠ a₄) (hd34 : a₃ ≠ a₄)
    (hs12 : a₁ + a₂ ≠ 0) (hs13 : a₁ + a₃ ≠ 0) (hs14 : a₁ + a₄ ≠ 0)
    (hs23 : a₂ + a₃ ≠ 0) (hs24 : a₂ + a₄ ≠ 0) (hs34 : a₃ + a₄ ≠ 0)
    (hp1 : a₁ ≠ p) (hq1 : a₁ ≠ q) (hsp1 : a₁ + p ≠ 0) (hsq1 : a₁ + q ≠ 0)
    (hp2 : a₂ ≠ p) (hq2 : a₂ ≠ q) (hsp2 : a₂ + p ≠ 0) (hsq2 : a₂ + q ≠ 0)
    (hp3 : a₃ ≠ p) (hq3 : a₃ ≠ q) (hsp3 : a₃ + p ≠ 0) (hsq3 : a₃ + q ≠ 0)
    (hp4 : a₄ ≠ p) (hq4 : a₄ ≠ q) (hsp4 : a₄ + p ≠ 0) (hsq4 : a₄ + q ≠ 0)
    (hden : ∀ x : ℤ × ℤ × ℤ,
      1 + c * bkpLam a₁ p q ^ x.1 * bkpLam a₂ p q ^ x.2.1 * bkpLam a₃ p q ^ x.2.2 ≠ 0) :
    IsLatticeSol3D (sBKPc (2 * a))
      (fun x ↦ sBKPOneSoliton3D a₁ a₂ a₃ a₄ p q c x - a * (level3 x : K)) :=
  (isLatticeSol3D_sBKPc_two_mul_iff a _).mpr
    (isLatticeSol3D_sBKP0_oneSoliton c hd12 hd13 hd14 hd23 hd24 hd34
      hs12 hs13 hs14 hs23 hs24 hs34 hp1 hq1 hsp1 hsq1 hp2 hq2 hsp2 hsq2 hp3 hq3 hsp3 hsq3
      hp4 hq4 hsp4 hsq4 hden)

/-- **Concrete Pole-Free, Genuinely 3D Rational Witness**: `sBKPOneSoliton3D 4 3 2 1 5 7 1` over `ℚ`
is globally pole-free on `ℤ³`, solves `sBKPc 0`, and varies non-trivially along all three lattice
axes. -/
theorem sBKPOneSoliton3D_rat_witness :
    let φ : ℤ × ℤ × ℤ → ℚ := sBKPOneSoliton3D 4 3 2 1 5 7 1
    IsLatticeSol3D (sBKPc (0 : ℚ)) φ ∧
      φ (1, 0, 0) ≠ φ (0, 0, 0) ∧ φ (0, 1, 0) ≠ φ (0, 0, 0) ∧ φ (0, 0, 1) ≠ φ (0, 0, 0) := by
  intro φ
  have hden : ∀ x : ℤ × ℤ × ℤ,
      1 + (1 : ℚ) * bkpLam 4 5 7 ^ x.1 * bkpLam 3 5 7 ^ x.2.1 * bkpLam 2 5 7 ^ x.2.2 ≠ 0 := by
    intro x
    have hL1 : (0 : ℚ) < bkpLam 4 5 7 := by norm_num [bkpLam]
    have hL2 : (0 : ℚ) < bkpLam 3 5 7 := by norm_num [bkpLam]
    have hL3 : (0 : ℚ) < bkpLam 2 5 7 := by norm_num [bkpLam]
    have hpos : (0 : ℚ) <
        1 + 1 * bkpLam 4 5 7 ^ x.1 * bkpLam 3 5 7 ^ x.2.1 * bkpLam 2 5 7 ^ x.2.2 := by
      have hp : (0 : ℚ) <
          1 * bkpLam 4 5 7 ^ x.1 * bkpLam 3 5 7 ^ x.2.1 * bkpLam 2 5 7 ^ x.2.2 := by
        positivity
      linarith
    exact ne_of_gt hpos
  refine ⟨isLatticeSol3D_sBKP0_oneSoliton (1 : ℚ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hden,
    ?_, ?_, ?_⟩
  · norm_num [φ, sBKPOneSoliton3D, bkpEta, bkpLam]
  · norm_num [φ, sBKPOneSoliton3D, bkpEta, bkpLam]
  · norm_num [φ, sBKPOneSoliton3D, bkpEta, bkpLam]

end ExplicitSolutions

/-! ## Section 5: Auto-Bäcklund transformation from 4D consistency -/

section AutoBacklund

variable {K : Type*} [Field K]

/-- **Local 4D Bäcklund Cube Theorem** (connecting `SchwarzianBKP/Consistency.lean` to `sBKPc 0`):
on any regular 4-cube initial seed `v : Initial K` (`v.SchwarzianRegular`), the four solved
weight-three vertices `x₁₂₃, x₁₂₄, x₁₃₄, x₂₃₄` and the common top `v.schwarzianTop` satisfy ALL
EIGHT 3D Schwarzian BKP face equations `eval _ (sBKPc 0) = 0` simultaneously. -/
theorem schwarzianBKP_fourCube_all_eight_faces (v : Initial K) (hv : v.SchwarzianRegular) :
    eval (update v.faceLower₁₂₃ 7 (v.x₁₂₃ schwarzianBKP)) (sBKPc (0 : K)) = 0 ∧
    eval (update v.faceLower₁₂₄ 7 (v.x₁₂₄ schwarzianBKP)) (sBKPc (0 : K)) = 0 ∧
    eval (update v.faceLower₁₃₄ 7 (v.x₁₃₄ schwarzianBKP)) (sBKPc (0 : K)) = 0 ∧
    eval (update v.faceLower₂₃₄ 7 (v.x₂₃₄ schwarzianBKP)) (sBKPc (0 : K)) = 0 ∧
    eval (update (v.faceUpper₁ schwarzianBKP) 7 v.schwarzianTop) (sBKPc (0 : K)) = 0 ∧
    eval (update (v.faceUpper₂ schwarzianBKP) 7 v.schwarzianTop) (sBKPc (0 : K)) = 0 ∧
    eval (update (v.faceUpper₃ schwarzianBKP) 7 v.schwarzianTop) (sBKPc (0 : K)) = 0 ∧
    eval (update (v.faceUpper₄ schwarzianBKP) 7 v.schwarzianTop) (sBKPc (0 : K)) = 0 := by
  have ⟨l123, l124, l134, l234, u1, u2, u3, u4⟩ := hv
  simp only [eval_sBKPc_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (solve_spec schwarzianBKP_multiAffine _ l123 _).mpr rfl
  · exact (solve_spec schwarzianBKP_multiAffine _ l124 _).mpr rfl
  · exact (solve_spec schwarzianBKP_multiAffine _ l134 _).mpr rfl
  · exact (solve_spec schwarzianBKP_multiAffine _ l234 _).mpr rfl
  · exact (solve_spec schwarzianBKP_multiAffine _ u1 _).mpr (top₁_schwarzian v hv).symm
  · exact (solve_spec schwarzianBKP_multiAffine _ u2 _).mpr (top₂_schwarzian v hv).symm
  · exact (solve_spec schwarzianBKP_multiAffine _ u3 _).mpr (top₃_schwarzian v hv).symm
  · exact (solve_spec schwarzianBKP_multiAffine _ u4 _).mpr (top₄_schwarzian v hv).symm

/-- On any regular 4-cube seed `v`, `v.schwarzianTop` is the **unique** value solving any of the
four upper 3D faces of `sBKPc 0`. -/
theorem schwarzianBKP_fourCube_top_unique (v : Initial K) (hv : v.SchwarzianRegular) (y : K) :
    (eval (update (v.faceUpper₁ schwarzianBKP) 7 y) (sBKPc (0 : K)) = 0 ↔ y = v.schwarzianTop) ∧
    (eval (update (v.faceUpper₂ schwarzianBKP) 7 y) (sBKPc (0 : K)) = 0 ↔ y = v.schwarzianTop) ∧
    (eval (update (v.faceUpper₃ schwarzianBKP) 7 y) (sBKPc (0 : K)) = 0 ↔ y = v.schwarzianTop) ∧
    (eval (update (v.faceUpper₄ schwarzianBKP) 7 y) (sBKPc (0 : K)) = 0 ↔ y = v.schwarzianTop) := by
  have ⟨_, _, _, _, u1, u2, u3, u4⟩ := hv
  simp only [eval_sBKPc_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [solve_spec schwarzianBKP_multiAffine _ u1, ← Initial.top₁, top₁_schwarzian v hv]
  · rw [solve_spec schwarzianBKP_multiAffine _ u2, ← Initial.top₂, top₂_schwarzian v hv]
  · rw [solve_spec schwarzianBKP_multiAffine _ u3, ← Initial.top₃, top₃_schwarzian v hv]
  · rw [solve_spec schwarzianBKP_multiAffine _ u4, ← Initial.top₄, top₄_schwarzian v hv]

/-- **Global Auto-Bäcklund Pair of Schwarzian BKP 1-Solitons**: shifting the 4D Schwarzian BKP
1-soliton in the 4th lattice direction by `δ : ℤ` yields two explicit 3D `sBKPc 0` 1-solitons
linked by all three 3D Bäcklund cube families. -/
theorem sBKP0_oneSoliton_autoBacklund {a₁ a₂ a₃ a₄ a₅ p q : K} (c : K) (l δ : ℤ)
    (hd12 : a₁ ≠ a₂) (hd13 : a₁ ≠ a₃) (hd14 : a₁ ≠ a₄) (hd15 : a₁ ≠ a₅)
    (hd23 : a₂ ≠ a₃) (hd24 : a₂ ≠ a₄) (hd25 : a₂ ≠ a₅)
    (hd34 : a₃ ≠ a₄) (hd35 : a₃ ≠ a₅) (hd45 : a₄ ≠ a₅)
    (hs12 : a₁ + a₂ ≠ 0) (hs13 : a₁ + a₃ ≠ 0) (hs14 : a₁ + a₄ ≠ 0) (hs15 : a₁ + a₅ ≠ 0)
    (hs23 : a₂ + a₃ ≠ 0) (hs24 : a₂ + a₄ ≠ 0) (hs25 : a₂ + a₅ ≠ 0)
    (hs34 : a₃ + a₄ ≠ 0) (hs35 : a₃ + a₅ ≠ 0) (hs45 : a₄ + a₅ ≠ 0)
    (hp1 : a₁ ≠ p) (hq1 : a₁ ≠ q) (hsp1 : a₁ + p ≠ 0) (hsq1 : a₁ + q ≠ 0)
    (hp2 : a₂ ≠ p) (hq2 : a₂ ≠ q) (hsp2 : a₂ + p ≠ 0) (hsq2 : a₂ + q ≠ 0)
    (hp3 : a₃ ≠ p) (hq3 : a₃ ≠ q) (hsp3 : a₃ + p ≠ 0) (hsq3 : a₃ + q ≠ 0)
    (hp4 : a₄ ≠ p) (hq4 : a₄ ≠ q) (hsp4 : a₄ + p ≠ 0) (hsq4 : a₄ + q ≠ 0)
    (hp5 : a₅ ≠ p) (hq5 : a₅ ≠ q) (hsp5 : a₅ + p ≠ 0) (hsq5 : a₅ + q ≠ 0)
    (hden : ∀ x : ℤ × ℤ × ℤ × ℤ,
      1 + c * bkpLam a₁ p q ^ x.1 * bkpLam a₂ p q ^ x.2.1 *
        bkpLam a₃ p q ^ x.2.2.1 * bkpLam a₄ p q ^ x.2.2.2 ≠ 0) :
    IsLatticeSol3D (sBKPc (0 : K))
        (fun x ↦ sBKPOneSoliton4D a₁ a₂ a₃ a₄ a₅ p q c (x.1, x.2.1, x.2.2, l)) ∧
      IsLatticeSol3D (sBKPc (0 : K))
        (fun x ↦ sBKPOneSoliton4D a₁ a₂ a₃ a₄ a₅ p q c (x.1, x.2.1, x.2.2, l + δ)) :=
  (isLatticeSol4D_sBKP0_oneSoliton c hd12 hd13 hd14 hd15 hd23 hd24 hd25 hd34 hd35 hd45
    hs12 hs13 hs14 hs15 hs23 hs24 hs25 hs34 hs35 hs45
    hp1 hq1 hsp1 hsq1 hp2 hq2 hsp2 hsq2 hp3 hq3 hsp3 hsq3 hp4 hq4 hsp4 hsq4 hp5 hq5 hsp5 hsq5
    hden).autoBacklund l δ

/-- **Global Auto-Bäcklund Pair of Torus-Twisted `BKP_μ` 1-Solitons** (`μ ≠ 0`). -/
theorem BKPmu_oneSoliton_autoBacklund {μ a₁ a₂ a₃ a₄ a₅ p q : K} (hμ : μ ≠ 0) (c : K) (l δ : ℤ)
    (hd12 : a₁ ≠ a₂) (hd13 : a₁ ≠ a₃) (hd14 : a₁ ≠ a₄) (hd15 : a₁ ≠ a₅)
    (hd23 : a₂ ≠ a₃) (hd24 : a₂ ≠ a₄) (hd25 : a₂ ≠ a₅)
    (hd34 : a₃ ≠ a₄) (hd35 : a₃ ≠ a₅) (hd45 : a₄ ≠ a₅)
    (hs12 : a₁ + a₂ ≠ 0) (hs13 : a₁ + a₃ ≠ 0) (hs14 : a₁ + a₄ ≠ 0) (hs15 : a₁ + a₅ ≠ 0)
    (hs23 : a₂ + a₃ ≠ 0) (hs24 : a₂ + a₄ ≠ 0) (hs25 : a₂ + a₅ ≠ 0)
    (hs34 : a₃ + a₄ ≠ 0) (hs35 : a₃ + a₅ ≠ 0) (hs45 : a₄ + a₅ ≠ 0)
    (hp1 : a₁ ≠ p) (hq1 : a₁ ≠ q) (hsp1 : a₁ + p ≠ 0) (hsq1 : a₁ + q ≠ 0)
    (hp2 : a₂ ≠ p) (hq2 : a₂ ≠ q) (hsp2 : a₂ + p ≠ 0) (hsq2 : a₂ + q ≠ 0)
    (hp3 : a₃ ≠ p) (hq3 : a₃ ≠ q) (hsp3 : a₃ + p ≠ 0) (hsq3 : a₃ + q ≠ 0)
    (hp4 : a₄ ≠ p) (hq4 : a₄ ≠ q) (hsp4 : a₄ + p ≠ 0) (hsq4 : a₄ + q ≠ 0)
    (hp5 : a₅ ≠ p) (hq5 : a₅ ≠ q) (hsp5 : a₅ + p ≠ 0) (hsq5 : a₅ + q ≠ 0)
    (hden : ∀ x : ℤ × ℤ × ℤ × ℤ,
      1 + c * bkpLam a₁ p q ^ x.1 * bkpLam a₂ p q ^ x.2.1 *
        bkpLam a₃ p q ^ x.2.2.1 * bkpLam a₄ p q ^ x.2.2.2 ≠ 0) :
    IsLatticeSol3D (C (μ ^ 4) * sBKPγ (μ ^ 2, 0, 0, 1))
        (fun x ↦ μ ^ (-level4 (x.1, x.2.1, x.2.2, l)) *
          sBKPOneSoliton4D a₁ a₂ a₃ a₄ a₅ p q c (x.1, x.2.1, x.2.2, l)) ∧
      IsLatticeSol3D (C (μ ^ 4) * sBKPγ (μ ^ 2, 0, 0, 1))
        (fun x ↦ μ ^ (-level4 (x.1, x.2.1, x.2.2, l + δ)) *
          sBKPOneSoliton4D a₁ a₂ a₃ a₄ a₅ p q c (x.1, x.2.1, x.2.2, l + δ)) :=
  ((isLatticeSol4D_BKPmu_iff hμ _).mpr
    (isLatticeSol4D_sBKP0_oneSoliton c hd12 hd13 hd14 hd15 hd23 hd24 hd25 hd34 hd35 hd45
      hs12 hs13 hs14 hs15 hs23 hs24 hs25 hs34 hs35 hs45
      hp1 hq1 hsp1 hsq1 hp2 hq2 hsp2 hsq2 hp3 hq3 hsp3 hsq3 hp4 hq4 hsp4 hsq4 hp5 hq5 hsp5 hsq5
      hden)).autoBacklund l δ

/-- **Global Auto-Bäcklund Pair of Confluent Affine-Drift `sBKPc (2 * a)` 1-Solitons**. -/
theorem sBKPc_two_mul_oneSoliton_autoBacklund (a : K) {a₁ a₂ a₃ a₄ a₅ p q : K}
    (c : K) (l δ : ℤ)
    (hd12 : a₁ ≠ a₂) (hd13 : a₁ ≠ a₃) (hd14 : a₁ ≠ a₄) (hd15 : a₁ ≠ a₅)
    (hd23 : a₂ ≠ a₃) (hd24 : a₂ ≠ a₄) (hd25 : a₂ ≠ a₅)
    (hd34 : a₃ ≠ a₄) (hd35 : a₃ ≠ a₅) (hd45 : a₄ ≠ a₅)
    (hs12 : a₁ + a₂ ≠ 0) (hs13 : a₁ + a₃ ≠ 0) (hs14 : a₁ + a₄ ≠ 0) (hs15 : a₁ + a₅ ≠ 0)
    (hs23 : a₂ + a₃ ≠ 0) (hs24 : a₂ + a₄ ≠ 0) (hs25 : a₂ + a₅ ≠ 0)
    (hs34 : a₃ + a₄ ≠ 0) (hs35 : a₃ + a₅ ≠ 0) (hs45 : a₄ + a₅ ≠ 0)
    (hp1 : a₁ ≠ p) (hq1 : a₁ ≠ q) (hsp1 : a₁ + p ≠ 0) (hsq1 : a₁ + q ≠ 0)
    (hp2 : a₂ ≠ p) (hq2 : a₂ ≠ q) (hsp2 : a₂ + p ≠ 0) (hsq2 : a₂ + q ≠ 0)
    (hp3 : a₃ ≠ p) (hq3 : a₃ ≠ q) (hsp3 : a₃ + p ≠ 0) (hsq3 : a₃ + q ≠ 0)
    (hp4 : a₄ ≠ p) (hq4 : a₄ ≠ q) (hsp4 : a₄ + p ≠ 0) (hsq4 : a₄ + q ≠ 0)
    (hp5 : a₅ ≠ p) (hq5 : a₅ ≠ q) (hsp5 : a₅ + p ≠ 0) (hsq5 : a₅ + q ≠ 0)
    (hden : ∀ x : ℤ × ℤ × ℤ × ℤ,
      1 + c * bkpLam a₁ p q ^ x.1 * bkpLam a₂ p q ^ x.2.1 *
        bkpLam a₃ p q ^ x.2.2.1 * bkpLam a₄ p q ^ x.2.2.2 ≠ 0) :
    IsLatticeSol3D (sBKPc (2 * a))
        (fun x ↦ sBKPOneSoliton4D a₁ a₂ a₃ a₄ a₅ p q c (x.1, x.2.1, x.2.2, l) -
          a * (level4 (x.1, x.2.1, x.2.2, l) : K)) ∧
      IsLatticeSol3D (sBKPc (2 * a))
        (fun x ↦ sBKPOneSoliton4D a₁ a₂ a₃ a₄ a₅ p q c (x.1, x.2.1, x.2.2, l + δ) -
          a * (level4 (x.1, x.2.1, x.2.2, l + δ) : K)) :=
  ((isLatticeSol4D_sBKPc_two_mul_iff a _).mpr
    (isLatticeSol4D_sBKP0_oneSoliton c hd12 hd13 hd14 hd15 hd23 hd24 hd25 hd34 hd35 hd45
      hs12 hs13 hs14 hs15 hs23 hs24 hs25 hs34 hs35 hs45
      hp1 hq1 hsp1 hsq1 hp2 hq2 hsp2 hsq2 hp3 hq3 hsp3 hsq3 hp4 hq4 hsp4 hsq4 hp5 hq5 hsp5 hsq5
      hden)).autoBacklund l δ

end AutoBacklund

end

end IntegrableSystems.CubeType.O2SolutionTheory
