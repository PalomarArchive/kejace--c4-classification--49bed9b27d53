/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBDiagMain
public import IntegrableSystems.Classification.O2DirectPhase3.NoE3Face

/-!
# O2 Direct-Proof Phase 3 — `BranchBDiagNonAffBase`: transport through a common Möbius map

Lane P17 (`docs/conjectures/o2-direct-phase3.md` §9.9). Tools that move the diagonal statements of
Branch B through the common Möbius pullback `P' = cubePull P (fun _ ↦ (c, 1, 1, 0))`
(`X ↦ c + 1/X`), which conjugates a Möbius map `g` with fixed point `c` to the **affine** map
`g' = (rc + s, r, 0, p - cr)`:

* `mobGraph_dvd_of_eval`: for an invertible Möbius map, a polynomial that vanishes on the graph
  `X_v = g(X_u)` (outside finitely many values of the other coordinates) is divisible by the graph
  polynomial `mobGraph g u v` (pseudo-division in `X_v` and the Bezout identity
  `gdet g = r·h_g − (rX_u + s)(rX_v − p)`);
* `eval_splitDet_cross`: the cross formula for the split determinant `D_j`;
* `eval_splitDet_cubePull_gT`: `D_j(P')(y) = (∏_{k ∉ {j,7}} y_k)² · D_j(P)(c + 1/y)`;
* `eval_seven_cubePull_gT`: the coefficients of `P'` in `X₇` pointwise;
* `mobGraph_conj_eval`: the graph of `g` at `c + 1/y` is the graph of `g'` at `y`;
* `mobGraph_dvd_splitDet_conj_iff`: `h_g(u,v) ∣ D_j(P)` iff `h_{g'}(u,v) ∣ D_j(P')`;
* `vanishOnDiagRoot_of_conj`: a root surface of `P'` on the graph of `g'` gives a root surface of
  `P` on the graph of `g`, with root pair of degree at most two.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. Vanishing on a Möbius graph gives divisibility -/

/-- `R` does not depend on slot `v` (evaluation form). -/
private def EvFree (v : Fin 8) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∀ (x : Fin 8 → K) (b : K), MvPolynomial.eval (update x v b) R = MvPolynomial.eval x R

private theorem evFree_C (v : Fin 8) (a : K) : EvFree v (C a) := fun _ _ ↦ by simp

private theorem evFree_X {v w : Fin 8} (h : w ≠ v) : EvFree v (X w : MvPolynomial (Fin 8) K) :=
  fun x b ↦ by simp [update_of_ne h]

private theorem evFree_add {v : Fin 8} {R S : MvPolynomial (Fin 8) K} (hR : EvFree v R)
    (hS : EvFree v S) : EvFree v (R + S) := fun x b ↦ by simp [hR x b, hS x b]

private theorem evFree_mul {v : Fin 8} {R S : MvPolynomial (Fin 8) K} (hR : EvFree v R)
    (hS : EvFree v S) : EvFree v (R * S) := fun x b ↦ by simp [hR x b, hS x b]

private theorem evFree_pow {v : Fin 8} {R : MvPolynomial (Fin 8) K} (hR : EvFree v R) (n : ℕ) :
    EvFree v (R ^ n) := fun x b ↦ by simp [hR x b]

/-- The leading coefficient `r X_u + s` of the graph polynomial in `X_v`. -/
private abbrev gLead (g : K × K × K × K) (u : Fin 8) : MvPolynomial (Fin 8) K :=
  C g.2.2.1 * X u + C g.2.2.2

/-- Pseudo-division by the graph polynomial in `X_v`. -/
private theorem mobGraph_pseudo (g : K × K × K × K) {u v : Fin 8} (huv : u ≠ v)
    (Q : MvPolynomial (Fin 8) K) :
    ∃ (N : ℕ) (M R : MvPolynomial (Fin 8) K), EvFree v R ∧
      gLead g u ^ N * Q = mobGraph g u v * M + R := by
  have hL : EvFree v (gLead g u) :=
    evFree_add (evFree_mul (evFree_C _ _) (evFree_X huv)) (evFree_C _ _)
  have hNum : EvFree v (C g.1 * X u + C g.2.1 : MvPolynomial (Fin 8) K) :=
    evFree_add (evFree_mul (evFree_C _ _) (evFree_X huv)) (evFree_C _ _)
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨0, 0, C a, evFree_C _ _, by simp⟩
  | add p q hp hq =>
    obtain ⟨N₁, M₁, R₁, h₁, e₁⟩ := hp
    obtain ⟨N₂, M₂, R₂, h₂, e₂⟩ := hq
    refine ⟨N₁ + N₂, gLead g u ^ N₂ * M₁ + gLead g u ^ N₁ * M₂,
      gLead g u ^ N₂ * R₁ + gLead g u ^ N₁ * R₂,
      evFree_add (evFree_mul (evFree_pow hL _) h₁) (evFree_mul (evFree_pow hL _) h₂), ?_⟩
    rw [pow_add]
    linear_combination gLead g u ^ N₂ * e₁ + gLead g u ^ N₁ * e₂
  | mul_X p w hp =>
    obtain ⟨N, M, R, hR, e⟩ := hp
    by_cases hw : w = v
    · subst hw
      refine ⟨N + 1, gLead g u * X w * M + R, (C g.1 * X u + C g.2.1) * R,
        evFree_mul hNum hR, ?_⟩
      rw [pow_succ]
      unfold mobGraph at e ⊢
      linear_combination (gLead g u * X w) * e
    · exact ⟨N, M * X w, R * X w, evFree_mul hR (evFree_X hw), by
        linear_combination (X w : MvPolynomial (Fin 8) K) * e⟩

private theorem gLead_ne_zero {g : K × K × K × K} (hg : gdet g ≠ 0) (u : Fin 8) :
    gLead g u ≠ 0 := by
  intro h
  have h0 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h
  have h1 := congrArg (MvPolynomial.eval (fun _ ↦ (1 : K))) h
  simp only [gLead, map_add, map_mul, eval_C, eval_X, map_zero, mul_zero, zero_add,
    mul_one] at h0 h1
  apply hg
  have hr : g.2.2.1 = 0 := by linear_combination h1 - h0
  simp [gdet, hr, h0]

private theorem X_sub_C_ne_zero' (k : Fin 8) (c : K) : (X k - C c : MvPolynomial (Fin 8) K) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ ↦ c + 1)) h
  simp at this

/-- `h_g ∣ (rX_u + s)^N Q` implies `h_g ∣ Q` (Bezout: `gdet g = r h_g − (rX_u + s)(rX_v − p)`). -/
private theorem mobGraph_dvd_of_dvd_lead_pow {g : K × K × K × K} (hg : gdet g ≠ 0) (u v : Fin 8)
    {Q : MvPolynomial (Fin 8) K} (N : ℕ) (h : mobGraph g u v ∣ gLead g u ^ N * Q) :
    mobGraph g u v ∣ Q := by
  induction N with
  | zero => simpa using h
  | succ N ih =>
    apply ih
    have hb : C (gdet g) * (gLead g u ^ N * Q) =
        mobGraph g u v * (C g.2.2.1 * (gLead g u ^ N * Q)) -
          (C g.2.2.1 * X v - C g.1) * (gLead g u ^ (N + 1) * Q) := by
      unfold mobGraph gdet
      simp only [map_sub, map_mul]
      ring
    have hu : IsUnit (C (gdet g) : MvPolynomial (Fin 8) K) := (isUnit_iff_ne_zero.mpr hg).map C
    rw [← hu.dvd_mul_left, hb]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right h _)

/-- **Vanishing on a Möbius graph gives divisibility.** If `Q` vanishes at every point of the graph
`(rX_u + s) X_v = pX_u + q` with `rX_u + s ≠ 0` whose coordinates off slot `v` avoid a finite set
`F`, then the graph polynomial divides `Q`. -/
theorem mobGraph_dvd_of_eval [Infinite K] {g : K × K × K × K} (hg : gdet g ≠ 0) {u v : Fin 8}
    (huv : u ≠ v) {Q : MvPolynomial (Fin 8) K} (F : Finset K)
    (h : ∀ x : Fin 8 → K, (∀ k, k ≠ v → x k ∉ F) → g.2.2.1 * x u + g.2.2.2 ≠ 0 →
      (g.2.2.1 * x u + g.2.2.2) * x v = g.1 * x u + g.2.1 → MvPolynomial.eval x Q = 0) :
    mobGraph g u v ∣ Q := by
  classical
  obtain ⟨N, M, R, hR, e⟩ := mobGraph_pseudo g huv Q
  set G : MvPolynomial (Fin 8) K :=
    gLead g u * ∏ k ∈ univ.erase v, ∏ c ∈ F, (X k - C c) with hG
  have hG0 : G ≠ 0 := mul_ne_zero (gLead_ne_zero hg u)
    (prod_ne_zero_iff.mpr fun k _ ↦ prod_ne_zero_iff.mpr fun c _ ↦ X_sub_C_ne_zero' k c)
  have hGR : G * R = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_zero]
    by_cases hx : MvPolynomial.eval x G = 0
    · rw [hx, zero_mul]
    · rw [hG, map_mul, map_prod] at hx
      have hLx : g.2.2.1 * x u + g.2.2.2 ≠ 0 := by
        intro h0; apply hx; simp [h0]
      have hF : ∀ k, k ≠ v → x k ∉ F := by
        intro k hk hkF
        apply hx
        rw [prod_eq_zero (mem_erase.mpr ⟨hk, mem_univ k⟩) (by
          rw [map_prod]; exact prod_eq_zero hkF (by simp)), mul_zero]
      set x' := update x v ((g.1 * x u + g.2.1) / (g.2.2.1 * x u + g.2.2.2))
      have hx'u : x' u = x u := update_of_ne huv _ _
      have hQ : MvPolynomial.eval x' Q = 0 := by
        refine h x' (fun k hk ↦ ?_) (by rw [hx'u]; exact hLx) ?_
        · simp only [x', update_of_ne hk]; exact hF k hk
        · rw [hx'u]; simp only [x', update_self]; field_simp
      have hM : MvPolynomial.eval x' (mobGraph g u v) = 0 := by
        simp only [mobGraph, map_sub, map_add, map_mul, eval_C, eval_X]
        rw [hx'u]; simp only [x', update_self]
        field_simp; ring
      have e' := congrArg (MvPolynomial.eval x') e
      simp only [map_mul, map_add, map_pow, hQ, hM, mul_zero, zero_mul, zero_add] at e'
      have hRx : MvPolynomial.eval x R = 0 := by
        rw [← hR x ((g.1 * x u + g.2.1) / (g.2.2.1 * x u + g.2.2.2))]
        first | linear_combination e' | linear_combination -e'
      rw [hRx, mul_zero]
  have hR0 : R = 0 := (mul_eq_zero.mp hGR).resolve_left hG0
  rw [hR0, add_zero] at e
  exact mobGraph_dvd_of_dvd_lead_pow hg u v N ⟨M, e⟩

/-! ## §2. The cross formula for the split determinant -/

private theorem eval_congr_vars'' {A : MvPolynomial (Fin 8) K} {f g : Fin 8 → K}
    (h : ∀ s ∈ A.vars, f s = g s) : MvPolynomial.eval f A = MvPolynomial.eval g A :=
  hom_congr_vars (RingHom.ext fun c ↦ by simp) (fun s hs _ ↦ by simpa using h s hs) rfl

private theorem eval_update_of_notMem' {A : MvPolynomial (Fin 8) K} {s : Fin 8} (hs : s ∉ A.vars)
    (z : Fin 8 → K) (b : K) : MvPolynomial.eval (update z s b) A = MvPolynomial.eval z A :=
  eval_congr_vars'' fun k hk ↦ by
    have hks : k ≠ s := fun e ↦ hs (e ▸ hk)
    rw [update_of_ne hks]

private theorem degreeOf_evalVarZero_le' (s v : Fin 8) (Q : MvPolynomial (Fin 8) K) :
    (evalVarZero s Q).degreeOf v ≤ Q.degreeOf v :=
  MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ by
    rw [MvPolynomial.mem_support_iff, coeff_evalVarZero] at hm
    split_ifs at hm with h0
    · exact MvPolynomial.le_degreeOf_of_mem_support v (MvPolynomial.mem_support_iff.mpr hm)
    · exact absurd rfl hm

private theorem eval_update_lin' {Q : MvPolynomial (Fin 8) K} {s : Fin 8} (hdeg : Q.degreeOf s ≤ 1)
    (z : Fin 8 → K) (b : K) :
    MvPolynomial.eval (update z s b) Q =
      MvPolynomial.eval z (pderiv s Q) * b + MvPolynomial.eval z (evalVarZero s Q) := by
  conv_lhs => rw [eq_pderiv_mul_X_add_of_deg_le_one hdeg]
  rw [map_add, map_mul, eval_X, update_self,
    eval_update_of_notMem' (notMem_vars_pderiv_of_deg_le_one hdeg),
    eval_update_of_notMem' (notMem_vars_evalVarZero s Q)]

/-- **Cross formula for the split determinant** `D_j = A·∂_jB − B·∂_jA` (`P = A X₇ + B`). -/
theorem eval_splitDet_cross {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {j : Fin 8}
    (_hj : j ≠ 7) (z : Fin 8 → K) (a a' b b' : K) :
    MvPolynomial.eval z (splitDet P j) * ((a' - a) * (b' - b)) =
      MvPolynomial.eval (update (update z j a') 7 b) P *
          MvPolynomial.eval (update (update z j a) 7 b') P -
        MvPolynomial.eval (update (update z j a) 7 b) P *
          MvPolynomial.eval (update (update z j a') 7 b') P := by
  set A := pderiv 7 P
  set B := evalVarZero 7 P
  have hAj : A.degreeOf j ≤ 1 := (degreeOf_pderiv_le_self 7 j P).trans (hMA j)
  have hBj : B.degreeOf j ≤ 1 := (degreeOf_evalVarZero_le' 7 j P).trans (hMA j)
  have e1 : ∀ α β : K, MvPolynomial.eval (update (update z j α) 7 β) P =
      (MvPolynomial.eval z (pderiv j A) * α + MvPolynomial.eval z (evalVarZero j A)) * β +
        (MvPolynomial.eval z (pderiv j B) * α + MvPolynomial.eval z (evalVarZero j B)) := by
    intro α β
    rw [eval_update_lin' (hMA 7), eval_update_lin' hAj, eval_update_lin' hBj]
  have hA := congrArg (MvPolynomial.eval z) (eq_pderiv_mul_X_add_of_deg_le_one hAj)
  have hB := congrArg (MvPolynomial.eval z) (eq_pderiv_mul_X_add_of_deg_le_one hBj)
  simp only [map_add, map_mul, eval_X] at hA hB
  rw [e1, e1, e1, e1]
  show MvPolynomial.eval z (A * pderiv j B - B * pderiv j A) * _ = _
  rw [map_sub, map_mul, map_mul, hA, hB]
  ring

/-! ## §3. The pullback `X ↦ c + 1/X` -/

private theorem mobDenVal_gT' (c a : K) : mobDenVal (gT c) a = a := by simp [mobDenVal]

theorem mobVal_gT_eq (c a : K) (ha : a ≠ 0) : mobVal (gT c) a = c + 1 / a := by
  simp only [mobVal, one_mul, add_zero]; field_simp

theorem mobVal_gT_inv' (c w : K) (hw : w ≠ c) : mobVal (gT c) (1 / (w - c)) = w := by
  have h : w - c ≠ 0 := sub_ne_zero.mpr hw
  rw [mobVal_gT_eq c _ (one_div_ne_zero h)]
  field_simp; ring

private theorem bdna_eval_sum_sqf {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (y : Fin 8 → K) :
    MvPolynomial.eval y P =
      ∑ I : Finset (Fin 8), P.coeff (Multiaffine.squarefreeExponent I) * ∏ k ∈ I, y k := by
  classical
  have h1 : MvPolynomial.eval y P =
      ∑ m ∈ P.support, P.coeff m * ∏ k ∈ m.support, y k := by
    conv_lhs => rw [as_sum P, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [eval_monomial]
    congr 1
    rw [Finsupp.prod]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hle : m k ≤ 1 :=
      (degreeOf_eq_sup k P ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n k) hm).trans (hMA k)
    have hne : m k ≠ 0 := Finsupp.mem_support_iff.mp hk
    have h1' : m k = 1 := by omega
    rw [h1', pow_one]
  rw [h1]
  have hsub : P.support ⊆
      Finset.univ.image (fun I : Finset (Fin 8) ↦ Multiaffine.squarefreeExponent I) := by
    intro m hm
    refine Finset.mem_image.mpr ⟨m.support, Finset.mem_univ _, ?_⟩
    ext k
    simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply]
    by_cases hk : k ∈ m.support
    · have hle : m k ≤ 1 :=
        (degreeOf_eq_sup k P ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n k) hm).trans (hMA k)
      have hne : m k ≠ 0 := Finsupp.mem_support_iff.mp hk
      simp [hk]; omega
    · simp [hk, Finsupp.notMem_support_iff.mp hk]
  rw [Finset.sum_subset hsub (fun m _ hm ↦ by simp [MvPolynomial.notMem_support_iff.mp hm])]
  rw [Finset.sum_image (fun I _ J _ hIJ ↦ by
    ext k
    have hk := congrArg (fun f : Fin 8 →₀ ℕ ↦ f k) hIJ
    simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply] at hk
    by_cases hI : k ∈ I <;> by_cases hJ : k ∈ J <;> simp [hI, hJ] at hk ⊢)]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hsupp : (Multiaffine.squarefreeExponent I).support = I := by
    ext k; simp [Multiaffine.squarefreeExponent, Finsupp.mem_support_iff]
  rw [hsupp]

private theorem bdna_eval_cubePull_mul {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (μ : Fin 8 → K × K × K × K) (y : Fin 8 → K)
    (hden : ∀ k : Fin 8, mobDenVal (μ k) (y k) ≠ 0) :
    MvPolynomial.eval y (cubePull P μ) =
      (∏ k : Fin 8, mobDenVal (μ k) (y k)) * MvPolynomial.eval (fun k ↦ mobVal (μ k) (y k)) P := by
  rw [eval_cubePull, bdna_eval_sum_sqf hMA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hprod_split : (∏ k : Fin 8, mobDenVal (μ k) (y k)) =
      (∏ k ∈ I, mobDenVal (μ k) (y k)) * (∏ k ∈ Iᶜ, mobDenVal (μ k) (y k)) :=
    (Finset.prod_mul_prod_compl I (fun k ↦ mobDenVal (μ k) (y k))).symm
  have hcancel : (∏ k ∈ I, mobDenVal (μ k) (y k)) * (∏ k ∈ I, mobVal (μ k) (y k)) =
      ∏ k ∈ I, ((μ k).1 * y k + (μ k).2.1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ mul_div_cancel₀ _ (hden k)
  rw [hprod_split]
  calc P.coeff (Multiaffine.squarefreeExponent I) *
        ((∏ k ∈ I, ((μ k).1 * y k + (μ k).2.1)) * (∏ k ∈ Iᶜ, ((μ k).2.2.1 * y k + (μ k).2.2.2)))
      = P.coeff (Multiaffine.squarefreeExponent I) *
          (((∏ k ∈ I, mobDenVal (μ k) (y k)) * (∏ k ∈ I, mobVal (μ k) (y k))) *
          (∏ k ∈ Iᶜ, mobDenVal (μ k) (y k))) := by rw [← hcancel]; rfl
    _ = (∏ k ∈ I, mobDenVal (μ k) (y k)) * (∏ k ∈ Iᶜ, mobDenVal (μ k) (y k)) *
          (P.coeff (Multiaffine.squarefreeExponent I) * (∏ k ∈ I, mobVal (μ k) (y k))) := by ring

private theorem eval_cubePull_gT {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (c : K)
    (y : Fin 8 → K) (hy : ∀ k, y k ≠ 0) :
    MvPolynomial.eval y (cubePull P fun _ ↦ gT c) =
      (∏ k : Fin 8, y k) * MvPolynomial.eval (fun k ↦ mobVal (gT c) (y k)) P := by
  rw [bdna_eval_cubePull_mul hMA _ y (fun k ↦ by rw [mobDenVal_gT']; exact hy k)]
  simp only [mobDenVal_gT']


/-- Coefficients of `P' = cubePull P (fun _ ↦ (c, 1, 1, 0))` in `X₇`, pointwise:
`∂₇P'(y) = (∏_{k≠7} y_k)·(cA + B)(c + 1/y)` and `P'|_{X₇=0}(y) = (∏_{k≠7} y_k)·A(c + 1/y)`. -/
theorem eval_seven_cubePull_gT [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (c : K)
    (y : Fin 8 → K) (hy : ∀ k, k ≠ 7 → y k ≠ 0) :
    MvPolynomial.eval y (pderiv 7 (cubePull P fun _ ↦ gT c)) =
        (∏ k ∈ univ.erase 7, y k) *
          (c * MvPolynomial.eval (fun k ↦ mobVal (gT c) (y k)) (pderiv 7 P) +
            MvPolynomial.eval (fun k ↦ mobVal (gT c) (y k)) (evalVarZero 7 P)) ∧
      MvPolynomial.eval y (evalVarZero 7 (cubePull P fun _ ↦ gT c)) =
        (∏ k ∈ univ.erase 7, y k) *
          MvPolynomial.eval (fun k ↦ mobVal (gT c) (y k)) (pderiv 7 P) := by
  classical
  obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  have ht0 : t₀ ≠ 0 := fun h ↦ ht₀ (by simp [h])
  have ht1 : t₀ ≠ 1 := fun h ↦ ht₀ (by simp [h])
  set P' := cubePull P fun _ ↦ gT c
  have hMA' : PolyMA P' := polyMA_cubePull P _
  set R := ∏ k ∈ univ.erase 7, y k
  set m : Fin 8 → K := fun k ↦ mobVal (gT c) (y k)
  have hval : ∀ t : K, t ≠ 0 → MvPolynomial.eval (update y 7 t) P' =
      R * ((c * MvPolynomial.eval m (pderiv 7 P) + MvPolynomial.eval m (evalVarZero 7 P)) * t +
        MvPolynomial.eval m (pderiv 7 P)) := by
    intro t ht
    have hy' : ∀ k, update y 7 t k ≠ 0 := by
      intro k
      by_cases hk : k = 7
      · subst hk; rw [update_self]; exact ht
      · rw [update_of_ne hk]; exact hy k hk
    rw [eval_cubePull_gT hMA c _ hy']
    have hprod : (∏ k : Fin 8, update y 7 t k) = t * R := by
      rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ 7), update_self]
      congr 1
    have hfun : (fun k ↦ mobVal (gT c) (update y 7 t k)) = update m 7 (mobVal (gT c) t) := by
      funext k
      by_cases hk : k = 7
      · subst hk; simp
      · simp [update_of_ne hk, m]
    rw [hprod, hfun, eval_update_lin' (hMA 7), mobVal_gT_eq c t ht]
    field_simp
    ring
  have h1 := hval 1 one_ne_zero
  have h2 := hval t₀ ht0
  rw [eval_update_lin' (hMA' 7)] at h1 h2
  have hA : MvPolynomial.eval y (pderiv 7 P') =
      R * (c * MvPolynomial.eval m (pderiv 7 P) + MvPolynomial.eval m (evalVarZero 7 P)) := by
    have hsub : (t₀ - 1) * MvPolynomial.eval y (pderiv 7 P') = (t₀ - 1) *
        (R * (c * MvPolynomial.eval m (pderiv 7 P) + MvPolynomial.eval m (evalVarZero 7 P))) := by
      linear_combination h2 - h1
    exact mul_left_cancel₀ (sub_ne_zero.mpr ht1) hsub
  refine ⟨hA, ?_⟩
  linear_combination h1 - hA

/-- **Split determinants under `X ↦ c + 1/X`**:
`D_j(P')(y) = (∏_{k ∉ {j,7}} y_k)² · D_j(P)(c + 1/y)`. -/
theorem eval_splitDet_cubePull_gT [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (c : K)
    {j : Fin 8} (hj : j ≠ 7) (y : Fin 8 → K) (hy : ∀ k, k ≠ j → k ≠ 7 → y k ≠ 0) :
    MvPolynomial.eval y (splitDet (cubePull P fun _ ↦ gT c) j) =
      (∏ k ∈ (univ.erase j).erase 7, y k) ^ 2 *
        MvPolynomial.eval (fun k ↦ mobVal (gT c) (y k)) (splitDet P j) := by
  classical
  obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  have ht0 : t₀ ≠ 0 := fun h ↦ ht₀ (by simp [h])
  have ht1 : t₀ ≠ 1 := fun h ↦ ht₀ (by simp [h])
  set P' := cubePull P fun _ ↦ gT c
  have hMA' : PolyMA P' := polyMA_cubePull P _
  set R := ∏ k ∈ (univ.erase j).erase 7, y k
  set m : Fin 8 → K := fun k ↦ mobVal (gT c) (y k)
  have h7j : (7 : Fin 8) ∈ univ.erase j := mem_erase.mpr ⟨fun e ↦ hj e.symm, mem_univ _⟩
  have hV : ∀ α β : K, α ≠ 0 → β ≠ 0 → MvPolynomial.eval (update (update y j α) 7 β) P' =
      α * β * R * MvPolynomial.eval
        (update (update m j (mobVal (gT c) α)) 7 (mobVal (gT c) β)) P := by
    intro α β hα hβ
    have hy' : ∀ k, update (update y j α) 7 β k ≠ 0 := by
      intro k
      by_cases hk7 : k = 7
      · subst hk7; rw [update_self]; exact hβ
      · rw [update_of_ne hk7]
        by_cases hkj : k = j
        · subst hkj; rw [update_self]; exact hα
        · rw [update_of_ne hkj]; exact hy k hkj hk7
    rw [eval_cubePull_gT hMA c _ hy']
    have hprod : (∏ k : Fin 8, update (update y j α) 7 β k) = α * β * R := by
      rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ j),
        ← Finset.mul_prod_erase _ _ h7j, update_self, update_of_ne hj, update_self]
      rw [mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk7 := Finset.ne_of_mem_erase hk
      have hkj := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      rw [update_of_ne hk7, update_of_ne hkj]
    have hfun : (fun k ↦ mobVal (gT c) (update (update y j α) 7 β k)) =
        update (update m j (mobVal (gT c) α)) 7 (mobVal (gT c) β) := by
      funext k
      by_cases hk7 : k = 7
      · subst hk7; simp
      · by_cases hkj : k = j
        · subst hkj; simp [update_of_ne hk7]
        · simp [update_of_ne hk7, update_of_ne hkj, m]
    rw [hprod, hfun]
  have h1 := eval_splitDet_cross hMA' hj y 1 t₀ 1 t₀
  rw [hV _ _ ht0 one_ne_zero, hV _ _ one_ne_zero ht0, hV _ _ one_ne_zero one_ne_zero,
    hV _ _ ht0 ht0] at h1
  have h2 := eval_splitDet_cross hMA hj m (mobVal (gT c) 1) (mobVal (gT c) t₀)
    (mobVal (gT c) 1) (mobVal (gT c) t₀)
  have hk : t₀ ^ 2 * ((mobVal (gT c) t₀ - mobVal (gT c) 1) *
      (mobVal (gT c) t₀ - mobVal (gT c) 1)) = (t₀ - 1) * (t₀ - 1) := by
    rw [mobVal_gT_eq c _ ht0, mobVal_gT_eq c _ one_ne_zero]
    field_simp; ring
  have hne : (t₀ - 1) * (t₀ - 1) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ht1) (sub_ne_zero.mpr ht1)
  refine mul_right_cancel₀ hne ?_
  linear_combination h1 - R ^ 2 * t₀ ^ 2 * h2 +
    R ^ 2 * MvPolynomial.eval m (splitDet P j) * hk

/-! ## §4. Conjugating a Möbius map with a fixed point to an affine map -/

/-- `c` is a fixed point of `g`: `r c² + (s − p) c − q = 0`. -/
def MobFix (g : K × K × K × K) (c : K) : Prop :=
  g.2.2.1 * c ^ 2 + (g.2.2.2 - g.1) * c - g.2.1 = 0

/-- The conjugate of `g` by `X ↦ c + 1/X`, affine when `c` is a fixed point of `g`. -/
def conjFix (g : K × K × K × K) (c : K) : K × K × K × K :=
  (g.2.2.1 * c + g.2.2.2, g.2.2.1, 0, g.1 - c * g.2.2.1)

theorem gdet_conjFix {g : K × K × K × K} {c : K} (hc : MobFix g c) :
    gdet (conjFix g c) = gdet g := by
  unfold gdet conjFix MobFix at *
  linear_combination (-g.2.2.1) * hc

/-- A Möbius map with `r ≠ 0` over an algebraically closed field has a (finite) fixed point. -/
theorem exists_mobFix [IsAlgClosed K] {g : K × K × K × K} (hr : g.2.2.1 ≠ 0) :
    ∃ c : K, MobFix g c := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root
    (Polynomial.C g.2.2.1 * Polynomial.X ^ 2 + Polynomial.C (g.2.2.2 - g.1) * Polynomial.X -
      Polynomial.C g.2.1) (by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt, Polynomial.degree_add_eq_left_of_degree_lt,
          Polynomial.degree_C_mul_X_pow 2 hr]
        · norm_num
        · rw [Polynomial.degree_C_mul_X_pow 2 hr]
          exact (Polynomial.degree_C_mul_X_le _).trans_lt (by norm_num)
        · rw [Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_C_mul_X_pow 2 hr]
          · exact Polynomial.degree_C_le.trans_lt (by norm_num)
          · rw [Polynomial.degree_C_mul_X_pow 2 hr]
            exact (Polynomial.degree_C_mul_X_le _).trans_lt (by norm_num))
  refine ⟨c, ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hc
  exact hc

/-- The graph of `g` at `c + 1/y` is the graph of the conjugate at `y`. -/
theorem mobGraph_conj_eval {g : K × K × K × K} {c : K} (hc : MobFix g c) {a b : K} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    a * b * ((g.2.2.1 * mobVal (gT c) a + g.2.2.2) * mobVal (gT c) b -
        (g.1 * mobVal (gT c) a + g.2.1)) =
      -(((conjFix g c).2.2.1 * a + (conjFix g c).2.2.2) * b -
        ((conjFix g c).1 * a + (conjFix g c).2.1)) := by
  unfold MobFix at hc
  rw [mobVal_gT_eq c a ha, mobVal_gT_eq c b hb]
  simp only [conjFix]
  field_simp
  linear_combination (a * b) * hc

/-- On the graph of `g`, `X_v = c` forces `X_u = c`. -/
theorem graph_ne_fix {g : K × K × K × K} (hg : gdet g ≠ 0) {c : K} (hc : MobFix g c) {a b : K}
    (ha : a ≠ c) (hrel : (g.2.2.1 * a + g.2.2.2) * b = g.1 * a + g.2.1) : b ≠ c := by
  rintro rfl
  unfold MobFix at hc
  have h1 : (a - b) * (g.2.2.1 * b - g.1) = 0 := by linear_combination hrel - hc
  have hp : g.1 = g.2.2.1 * b := by
    have := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr ha)
    linear_combination -this
  have hq : g.2.1 = g.2.2.2 * b := by linear_combination -hc - b * hp
  apply hg
  unfold gdet
  rw [hp, hq]; ring

/-- **Divisibility of split determinants by the graph is invariant under the conjugation.** -/
theorem mobGraph_dvd_splitDet_conj_iff [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {c : K} (hc : MobFix g c) {u v j : Fin 8} (huv : u ≠ v)
    (hj : j ≠ 7) :
    mobGraph g u v ∣ splitDet P j ↔
      mobGraph (conjFix g c) u v ∣ splitDet (cubePull P fun _ ↦ gT c) j := by
  classical
  have hg' : gdet (conjFix g c) ≠ 0 := by rw [gdet_conjFix hc]; exact hg
  constructor
  · rintro ⟨M, hM⟩
    refine mobGraph_dvd_of_eval hg' huv {0, -g.2.2.1 / (g.2.2.1 * c + g.2.2.2)} ?_
    intro y hF _ hrel
    have hy0 : ∀ k, k ≠ v → y k ≠ 0 := fun k hk h0 ↦ hF k hk (by simp [h0])
    have hs : g.2.2.1 * c + g.2.2.2 ≠ 0 := by
      intro h0; apply hg'; simp [gdet, conjFix, h0]
    have hyv : y v ≠ 0 := by
      intro h0
      apply hF u huv
      simp only [conjFix, zero_mul, zero_add, h0, mul_zero] at hrel
      have : y u = -g.2.2.1 / (g.2.2.1 * c + g.2.2.2) := by
        rw [eq_div_iff hs]; linear_combination -hrel
      simp [this]
    have hall : ∀ k, y k ≠ 0 := fun k ↦ by
      by_cases hk : k = v
      · subst hk; exact hyv
      · exact hy0 k hk
    rw [eval_splitDet_cubePull_gT hMA c hj y (fun k _ _ ↦ hall k), hM, map_mul]
    have hgr := mobGraph_conj_eval hc (hall u) hyv
    have hz : MvPolynomial.eval (fun k ↦ mobVal (gT c) (y k)) (mobGraph g u v) = 0 := by
      simp only [mobGraph, map_sub, map_add, map_mul, eval_C, eval_X]
      have h0 : y u * y v * ((g.2.2.1 * mobVal (gT c) (y u) + g.2.2.2) * mobVal (gT c) (y v) -
          (g.1 * mobVal (gT c) (y u) + g.2.1)) = 0 := by
        rw [hgr]; linear_combination -hrel
      exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (hall u) hyv)
    rw [hz]; ring
  · rintro ⟨M, hM⟩
    refine mobGraph_dvd_of_eval hg huv {c} ?_
    intro x hF _ hrel
    have hxc0 : ∀ k, k ≠ v → x k ≠ c := fun k hk h0 ↦ hF k hk (by simp [h0])
    have hxv : x v ≠ c := graph_ne_fix hg hc (hxc0 u huv) hrel
    have hxc : ∀ k, x k ≠ c := fun k ↦ by
      by_cases hk : k = v
      · subst hk; exact hxv
      · exact hxc0 k hk
    set y : Fin 8 → K := fun k ↦ 1 / (x k - c)
    have hy : ∀ k, y k ≠ 0 := fun k ↦ one_div_ne_zero (sub_ne_zero.mpr (hxc k))
    have hmy : (fun k ↦ mobVal (gT c) (y k)) = x := funext fun k ↦ mobVal_gT_inv' c _ (hxc k)
    have hyu : mobVal (gT c) (y u) = x u := mobVal_gT_inv' c _ (hxc u)
    have hyv : mobVal (gT c) (y v) = x v := mobVal_gT_inv' c _ (hxc v)
    clear_value y
    have key := eval_splitDet_cubePull_gT hMA c hj y (fun k _ _ ↦ hy k)
    rw [hmy, hM, map_mul] at key
    have hgr := mobGraph_conj_eval hc (hy u) (hy v)
    rw [hyu, hyv] at hgr
    have hz : MvPolynomial.eval y (mobGraph (conjFix g c) u v) = 0 := by
      simp only [mobGraph, map_sub, map_add, map_mul, eval_C, eval_X]
      linear_combination hgr - y u * y v * hrel
    rw [hz, zero_mul] at key
    have hR : (∏ k ∈ (univ.erase j).erase 7, y k) ^ 2 ≠ 0 :=
      pow_ne_zero _ (prod_ne_zero_iff.mpr fun k _ ↦ hy k)
    exact ((mul_eq_zero.mp key.symm).resolve_left hR)

end

end IntegrableSystems.CubeType.O2DirectPhase3
