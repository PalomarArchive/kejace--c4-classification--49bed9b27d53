module

public import IntegrableSystems.Classification.O2DirectPhase3.TwoSlotTypeC

/-!
# Phase 3 (`TwoSlotTypeCWrap`): Universal 2-Slot Type-C Wrapper (`ParityRankLE2`)

Lifts `TwoSlotTypeC.parityRankLE2_of_three_diag_vanish` and `TwoSlotTypeC.parityRankLE2_of_two_mob_vanish`
to **arbitrary** 6 invertible Möbius maps `(g23, φ, g13, χ, g12, ψ)` with ZERO compatibility assumed:

If `P : MvPolynomial (Fin 8) K` (`PolyMA P`) vanishes on the three 2-slot Type-C Möbius surfaces
1. `x 2 = a, x 3 = mobVal g23 a, x 7 = mobVal φ a`,
2. `x 1 = a, x 3 = mobVal g13 a, x 7 = mobVal χ a`,
3. `x 1 = a, x 2 = mobVal g12 a, x 7 = mobVal ψ a`,
then `ParityRankLE2 P`!

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-- Fractional-linear evaluation `mobVal g a = (g.1 * a + g.2.1) / (g.2.2.1 * a + g.2.2.2)`. -/
def mobVal (g : K × K × K × K) (a : K) : K :=
  (g.1 * a + g.2.1) / (g.2.2.1 * a + g.2.2.2)

/-- Denominator of `mobVal g a`. -/
def mobDenVal (g : K × K × K × K) (a : K) : K :=
  g.2.2.1 * a + g.2.2.2

/-- Non-identity predicate for `g ∈ GL₂(K)` in `PGL₂(K)`. -/
def mobNeId (g : K × K × K × K) : Prop :=
  g.2.2.1 ≠ 0 ∨ g.2.1 ≠ 0 ∨ g.1 ≠ g.2.2.2

private theorem mobVal_eq_self_of_not_neId {g : K × K × K × K} (hg : gdet g ≠ 0)
    (hid : ¬ mobNeId g) (a : K) :
    mobDenVal g a ≠ 0 ∧ mobVal g a = a := by
  unfold mobNeId at hid; push Not at hid
  rcases g with ⟨p, q, r, s⟩
  obtain ⟨hr, hq, hps⟩ := hid
  dsimp only at hr hq hps
  rw [hr, hq, hps] at hg ⊢
  have hs : s ≠ 0 := fun h ↦ hg (by simp [gdet, h])
  refine ⟨by simp [mobDenVal, hs], ?_⟩
  simp only [mobVal, zero_mul, add_zero, zero_add]
  exact mul_div_cancel_left₀ a hs

private theorem mobVal_gmul_of_den (g h : K × K × K × K) {a : K}
    (hh : mobDenVal h a ≠ 0) (hgh : mobDenVal (gmul g h) a ≠ 0) :
    mobDenVal g (mobVal h a) ≠ 0 ∧ mobVal (gmul g h) a = mobVal g (mobVal h a) := by
  rcases g with ⟨a1, b1, c1, d1⟩
  rcases h with ⟨a2, b2, c2, d2⟩
  dsimp only [mobDenVal, mobVal, gmul] at hh hgh ⊢
  have hdiv : (c2 * a + d2) * ((a2 * a + b2) / (c2 * a + d2)) = a2 * a + b2 := mul_div_cancel₀ _ hh
  generalize (a2 * a + b2) / (c2 * a + d2) = t at hdiv ⊢
  have hden_eq : (c1 * t + d1) * (c2 * a + d2) = (c1 * a2 + d1 * c2) * a + (c1 * b2 + d1 * d2) := by
    linear_combination c1 * hdiv
  have hnum_eq : (a1 * t + b1) * (c2 * a + d2) = (a1 * a2 + b1 * c2) * a + (a1 * b2 + b1 * d2) := by
    linear_combination a1 * hdiv
  have hdg : c1 * t + d1 ≠ 0 := fun hz ↦ hgh (by rw [← hden_eq, hz, zero_mul])
  refine ⟨hdg, ?_⟩
  rw [div_eq_div_iff hgh hdg]
  linear_combination (c1 * t + d1) * hnum_eq.symm - (a1 * t + b1) * hden_eq.symm

private theorem mobVal_gadj_cancel {g : K × K × K × K} (hg : gdet g ≠ 0) {a : K}
    (hden : mobDenVal (gadj g) a ≠ 0) :
    mobDenVal g (mobVal (gadj g) a) ≠ 0 ∧ mobVal g (mobVal (gadj g) a) = a := by
  rcases g with ⟨p, q, r, s⟩
  dsimp only [mobDenVal, mobVal, gadj, gdet] at hg hden ⊢
  have hdiv : (-r * a + p) * ((s * a + -q) / (-r * a + p)) = s * a + -q := mul_div_cancel₀ _ hden
  generalize (s * a + -q) / (-r * a + p) = t at hdiv ⊢
  have hden2 : (r * t + s) * (-r * a + p) = p * s - q * r := by linear_combination r * hdiv
  have hnum2 : (p * t + q) * (-r * a + p) = (p * s - q * r) * a := by linear_combination p * hdiv
  have hdg : r * t + s ≠ 0 := fun hz ↦ hg (by rw [← hden2, hz, zero_mul])
  refine ⟨hdg, ?_⟩
  rw [div_eq_iff hdg]
  refine mul_right_cancel₀ hden ?_
  linear_combination hnum2 - a * hden2

private theorem mobDenVal_gadj_ne_zero_of_mobVal {g : K × K × K × K} (hg : gdet g ≠ 0) {a : K}
    (hden : mobDenVal g a ≠ 0) :
    mobDenVal (gadj g) (mobVal g a) ≠ 0 ∧ mobVal (gadj g) (mobVal g a) = a := by
  rcases g with ⟨p, q, r, s⟩
  dsimp only [mobDenVal, mobVal, gadj, gdet] at hg hden ⊢
  have hdiv : (r * a + s) * ((p * a + q) / (r * a + s)) = p * a + q := mul_div_cancel₀ _ hden
  generalize (p * a + q) / (r * a + s) = t at hdiv ⊢
  have hden2 : (-r * t + p) * (r * a + s) = p * s - q * r := by linear_combination -r * hdiv
  have hnum2 : (s * t + -q) * (r * a + s) = (p * s - q * r) * a := by linear_combination s * hdiv
  have hdg : -r * t + p ≠ 0 := fun hz ↦ hg (by rw [← hden2, hz, zero_mul])
  refine ⟨hdg, ?_⟩
  rw [div_eq_iff hdg]
  refine mul_right_cancel₀ hden ?_
  linear_combination hnum2 - a * hden2

private theorem eval_eq_sum_squarefree {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (y : Fin 8 → K) :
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
  have hsub : P.support ⊆ Finset.univ.image (fun I : Finset (Fin 8) ↦ Multiaffine.squarefreeExponent I) := by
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

/-- Evaluation of `cubePull P μ` at `y` when every `mobDenVal (μ k) (y k) ≠ 0`. -/
private theorem eval_cubePull_eq_mul {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (μ : Fin 8 → K × K × K × K) (y : Fin 8 → K)
    (hden : ∀ k : Fin 8, mobDenVal (μ k) (y k) ≠ 0) :
    MvPolynomial.eval y (cubePull P μ) =
      (∏ k : Fin 8, mobDenVal (μ k) (y k)) * MvPolynomial.eval (fun k ↦ mobVal (μ k) (y k)) P := by
  rw [eval_cubePull, eval_eq_sum_squarefree hMA, Finset.mul_sum]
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

/-- Helper: univariate evaluation of `Q` along coordinate `s`. -/
private theorem eval_update_eq_eval_poly (Q : MvPolynomial (Fin 8) K) (z : Fin 8 → K) (s : Fin 8) (t : K) :
    Polynomial.eval t (aeval (Function.update (fun k ↦ Polynomial.C (z k)) s Polynomial.X) Q) =
      MvPolynomial.eval (Function.update z s t) Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k ih =>
    simp only [map_mul, Polynomial.eval_mul, ih, aeval_X, eval_X]
    by_cases hk : k = s <;> simp [hk]

/-- If `Q` vanishes along `update z s t` for all `t ∉ bad`, then `eval z Q = 0`! -/
private theorem eval_zero_of_cofinite_coord [Infinite K] (Q : MvPolynomial (Fin 8) K)
    (z : Fin 8 → K) (s : Fin 8) (bad : Finset K)
    (hvan : ∀ t : K, t ∉ bad → MvPolynomial.eval (Function.update z s t) Q = 0) :
    MvPolynomial.eval z Q = 0 := by
  classical
  let poly : Polynomial K := aeval (Function.update (fun k ↦ Polynomial.C (z k)) s Polynomial.X) Q
  have hp0 : poly = 0 := by
    by_contra hne
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (bad ∪ poly.roots.toFinset)
    have ht_bad : t ∉ bad := fun h ↦ ht (Finset.mem_union_left _ h)
    have hrt : poly.IsRoot t := by
      show Polynomial.eval t poly = 0
      rw [eval_update_eq_eval_poly]; exact hvan t ht_bad
    exact ht (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hrt)))
  have hevz := eval_update_eq_eval_poly Q z s (z s)
  rw [Function.update_eq_self] at hevz
  rw [← hevz, show aeval (Function.update (fun k ↦ Polynomial.C (z k)) s Polynomial.X) Q = poly from rfl,
    hp0, Polynomial.eval_zero]

/-- Continuity in `a : K` over an infinite field for a rational curve `f : Fin 8 → K → K`. -/
private theorem eval_zero_of_cofinite_line [Infinite K] {Q : MvPolynomial (Fin 8) K}
    (f : Fin 8 → K → K) (bad : Finset K)
    (hvan : ∀ a : K, a ∉ bad → MvPolynomial.eval (fun k ↦ f k a) Q = 0) :
    ∀ a : K, (∀ k : Fin 8, ∃ p q : Polynomial K, Polynomial.eval a q ≠ 0 ∧
      (∀ t : K, Polynomial.eval t q ≠ 0 → f k t = Polynomial.eval t p / Polynomial.eval t q)) →
    MvPolynomial.eval (fun k ↦ f k a) Q = 0 := by
  classical
  intro a ha
  choose p q hqa hfq using ha
  let D : Polynomial K := ∏ k : Fin 8, q k
  have hDa : Polynomial.eval a D ≠ 0 := by
    simp only [D, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hqa k
  set dQ := Q.totalDegree
  let R : Polynomial K :=
    ∑ m ∈ Q.support, Polynomial.C (Q.coeff m) * D ^ (dQ - m.sum fun _ e ↦ e) *
      ∏ k : Fin 8, (p k * ∏ j ∈ Finset.univ.erase k, q j) ^ m k
  have hR_eval : ∀ t : K, (∀ k : Fin 8, Polynomial.eval t (q k) ≠ 0) →
      Polynomial.eval t R = (Polynomial.eval t D) ^ dQ * MvPolynomial.eval (fun k ↦ f k t) Q := by
    intro t ht
    conv_rhs => rw [as_sum Q, map_sum, Finset.mul_sum]
    simp only [R, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hdeg_le : m.sum (fun _ e ↦ e) ≤ dQ :=
      Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n.sum fun _ e ↦ e) hm
    have hsum_univ : m.sum (fun _ e ↦ e) = ∑ k : Fin 8, m k :=
      Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl)
    have hpow : Polynomial.eval t D ^ dQ =
        Polynomial.eval t D ^ (dQ - m.sum fun _ e ↦ e) * ∏ k : Fin 8, Polynomial.eval t D ^ m k := by
      rw [Finset.prod_pow_eq_pow_sum, ← hsum_univ, ← pow_add, Nat.sub_add_cancel hdeg_le]
    have hmon : m.prod (fun k e ↦ f k t ^ e) = ∏ k : Fin 8, f k t ^ m k :=
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_prod,
      eval_monomial, hmon]
    have hprod_eq : (∏ k : Fin 8, Polynomial.eval t D ^ m k) * (∏ k : Fin 8, f k t ^ m k) =
        ∏ k : Fin 8, (Polynomial.eval t (p k) * ∏ j ∈ Finset.univ.erase k, Polynomial.eval t (q j)) ^ m k := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← mul_pow, hfq k t (ht k)]
      congr 1
      have hD_split : Polynomial.eval t D =
          Polynomial.eval t (q k) * ∏ j ∈ Finset.univ.erase k, Polynomial.eval t (q j) := by
        simp only [D, Polynomial.eval_prod]
        exact (Finset.mul_prod_erase Finset.univ (fun j ↦ Polynomial.eval t (q j)) (Finset.mem_univ k)).symm
      rw [hD_split, mul_right_comm, mul_div_cancel₀ _ (ht k)]
    rw [hpow, ← hprod_eq]; ring
  have hD_ne : D ≠ 0 := fun h0 ↦ hDa (by rw [h0, Polynomial.eval_zero])
  have hR0 : R = 0 := by
    by_contra hRne
    let S : Finset K := bad ∪ D.roots.toFinset ∪ R.roots.toFinset
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset S
    have ht_bad : t ∉ bad := fun h ↦ ht (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have ht_D : Polynomial.eval t D ≠ 0 := fun h ↦
      ht (Finset.mem_union_left _ (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hD_ne).mpr h))))
    have ht_q : ∀ k : Fin 8, Polynomial.eval t (q k) ≠ 0 := fun k h0 ↦ ht_D (by
      simp only [D, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ k) h0)
    have hRt : R.IsRoot t := by
      show Polynomial.eval t R = 0; rw [hR_eval t ht_q, hvan t ht_bad, mul_zero]
    exact ht (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hRne).mpr hRt)))
  have hRa := hR_eval a hqa
  rw [hR0, Polynomial.eval_zero] at hRa
  exact (mul_eq_zero.mp hRa.symm).resolve_left (pow_ne_zero _ hDa)

/-- Specialization of `eval_zero_of_cofinite_line` for a surface `{y s1 = a, y s2 = a, y s3 = mobVal g a}`. -/
private theorem eval_zero_of_cofinite_mob_surface [Infinite K] {Q : MvPolynomial (Fin 8) K}
    (s1 s2 s3 : Fin 8) (h12 : s1 ≠ s2) (h13 : s1 ≠ s3) (h23 : s2 ≠ s3)
    (g : K × K × K × K) (bad : Finset K)
    (hvan : ∀ (y : Fin 8 → K) (a : K), a ∉ bad → mobDenVal g a ≠ 0 →
      y s1 = a → y s2 = a → y s3 = mobVal g a → MvPolynomial.eval y Q = 0) :
    ∀ (y : Fin 8 → K) (a : K), mobDenVal g a ≠ 0 →
      y s1 = a → y s2 = a → y s3 = mobVal g a → MvPolynomial.eval y Q = 0 := by
  classical
  intro y a hden hs1 hs2 hs3
  let f : Fin 8 → K → K := fun k t ↦
    if k = s1 then t else if k = s2 then t else if k = s3 then mobVal g t else y k
  have hfy : (fun k ↦ f k a) = y := by
    funext k; dsimp only [f]
    by_cases h1 : k = s1
    · subst h1; simp [hs1]
    · by_cases h2 : k = s2
      · subst h2; simp [h1, hs2]
      · by_cases h3 : k = s3
        · subst h3; simp [h1, h2, hs3]
        · simp [h1, h2, h3]
  rw [← hfy]
  have hpoly : ∀ k : Fin 8, ∃ p q : Polynomial K, Polynomial.eval a q ≠ 0 ∧
      (∀ t : K, Polynomial.eval t q ≠ 0 → f k t = Polynomial.eval t p / Polynomial.eval t q) := by
    intro k; dsimp only [f]
    by_cases h1 : k = s1
    · subst h1; exact ⟨Polynomial.X, 1, by simp, fun t _ ↦ by simp⟩
    · by_cases h2 : k = s2
      · subst h2; exact ⟨Polynomial.X, 1, by simp, fun t _ ↦ by simp [h12.symm]⟩
      · by_cases h3 : k = s3
        · subst h3
          exact ⟨Polynomial.C g.1 * Polynomial.X + Polynomial.C g.2.1,
            Polynomial.C g.2.2.1 * Polynomial.X + Polynomial.C g.2.2.2,
            by simpa [mobDenVal] using hden, fun t _ ↦ by simp [h13.symm, h23.symm, mobVal]⟩
        · exact ⟨Polynomial.C (y k), 1, by simp, fun t _ ↦ by simp [h1, h2, h3]⟩
  have hlin_ne : Polynomial.C g.2.2.1 * Polynomial.X + Polynomial.C g.2.2.2 ≠ 0 := by
    intro h0; apply hden
    have := congrArg (Polynomial.eval a) h0; simpa [mobDenVal] using this
  let bad' : Finset K := bad ∪ (Polynomial.C g.2.2.1 * Polynomial.X + Polynomial.C g.2.2.2).roots.toFinset
  refine eval_zero_of_cofinite_line f bad' (fun t ht ↦ ?_) a hpoly
  have ht_bad : t ∉ bad := fun h ↦ ht (Finset.mem_union_left _ h)
  have ht_den : mobDenVal g t ≠ 0 := fun h ↦
    ht (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hlin_ne).mpr (by show Polynomial.eval t _ = 0; simpa [mobDenVal] using h))))
  exact hvan (fun k ↦ f k t) t ht_bad ht_den (by simp [f]) (by simp [f, h12.symm]) (by simp [f, h13.symm, h23.symm])

/-- Finset of poles of `g : K × K × K × K` (size ≤ 1). -/
private def mobPoleSet (g : K × K × K × K) : Finset K :=
  open Classical in
  if g.2.2.1 = 0 then ∅ else {-g.2.2.2 / g.2.2.1}

private theorem mobDenVal_ne_zero_of_notMem_poleSet {g : K × K × K × K} (hg : gdet g ≠ 0) {a : K}
    (ha : a ∉ mobPoleSet g) : mobDenVal g a ≠ 0 := by
  classical
  intro h0
  by_cases hr : g.2.2.1 = 0
  · have hs : g.2.2.2 = 0 := by simpa [mobDenVal, hr] using h0
    exact hg (by simp [gdet, hr, hs])
  · apply ha
    have hmem : a ∈ mobPoleSet g ↔ a = -g.2.2.2 / g.2.2.1 := by
      unfold mobPoleSet; simp [hr]
    rw [hmem, eq_div_iff hr]
    dsimp only [mobDenVal] at h0
    linear_combination h0

/-- **Universal 2-Slot Type-C Theorem**:
if a multi-affine polynomial `P : MvPolynomial (Fin 8) K` vanishes on ANY three 2-slot Type-C
Möbius surfaces (with arbitrary invertible `g23, φ, g13, χ, g12, ψ ∈ GL₂(K)`, ZERO compatibility
assumed!), then `ParityRankLE2 P`! -/
theorem parityRankLE2_of_three_mob_vanish [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (g23 φ g13 χ g12 ψ : K × K × K × K)
    (hg23 : gdet g23 ≠ 0) (hφ : gdet φ ≠ 0) (hg13 : gdet g13 ≠ 0)
    (hχ : gdet χ ≠ 0) (hg12 : gdet g12 ≠ 0) (hψ : gdet ψ ≠ 0)
    (h23 : ∀ (x : Fin 8 → K) (a : K), mobDenVal g23 a ≠ 0 → mobDenVal φ a ≠ 0 →
      x 2 = a → x 3 = mobVal g23 a → x 7 = mobVal φ a → MvPolynomial.eval x P = 0)
    (h13 : ∀ (x : Fin 8 → K) (a : K), mobDenVal g13 a ≠ 0 → mobDenVal χ a ≠ 0 →
      x 1 = a → x 3 = mobVal g13 a → x 7 = mobVal χ a → MvPolynomial.eval x P = 0)
    (h12 : ∀ (x : Fin 8 → K) (a : K), mobDenVal g12 a ≠ 0 → mobDenVal ψ a ≠ 0 →
      x 1 = a → x 2 = mobVal g12 a → x 7 = mobVal ψ a → MvPolynomial.eval x P = 0) :
    ParityRankLE2 P := by
  classical
  let gId : K × K × K × K := (1, 0, 0, 1)
  have hgId : gdet gId ≠ 0 := by simp [gId, gdet]
  have hmobId : ∀ a : K, mobDenVal gId a ≠ 0 ∧ mobVal gId a = a := fun a ↦ by
    simp [gId, mobDenVal, mobVal]
  let m1 : K × K × K × K := gmul (gadj g13) g23
  have hm1 : gdet m1 ≠ 0 := by rw [gdet_gmul, gdet_gadj]; exact mul_ne_zero hg13 hg23
  let μ : Fin 8 → K × K × K × K := fun k ↦
    if k = 1 then m1 else if k = 3 then g23 else if k = 7 then φ else gId
  have hμ : ∀ k : Fin 8, gdet (μ k) ≠ 0 := fun k ↦ by
    fin_cases k <;> simp [μ, hm1, hg23, hφ, hgId]
  refine parityRankLE2_of_cubePull hMA hμ ?_
  set P1 := cubePull P μ
  have hP1MA : PolyMA P1 := polyMA_cubePull P μ
  have hP1_eval : ∀ y : Fin 8 → K,
      mobDenVal m1 (y 1) ≠ 0 → mobDenVal g23 (y 3) ≠ 0 → mobDenVal φ (y 7) ≠ 0 →
      MvPolynomial.eval (fun k ↦ mobVal (μ k) (y k)) P = 0 → MvPolynomial.eval y P1 = 0 := by
    intro y hd1 hd3 hd7 h0
    rw [eval_cubePull_eq_mul hMA μ y (fun k ↦ by
      fin_cases k <;> simp [μ, hd1, hd3, hd7, (hmobId _).1]), h0, mul_zero]
  -- Surface 1 on `P1`: `{y 2 = y 3 = y 7}`!
  have hS1 : ∀ y : Fin 8 → K, y 2 = y 7 → y 3 = y 7 → MvPolynomial.eval y P1 = 0 := by
    intro y h27 h37
    refine eval_zero_of_cofinite_mob_surface (Q := P1) 2 3 7 (by decide) (by decide) (by decide) gId
      (mobPoleSet g23 ∪ mobPoleSet φ) (fun z a ha _ hz2 hz3 hz7 ↦ ?_)
      y (y 7) (hmobId (y 7)).1 h27 h37 (hmobId (y 7)).2.symm
    have hza : z 7 = a := by simpa [(hmobId a).2] using hz7
    have hd3 : mobDenVal g23 a ≠ 0 := mobDenVal_ne_zero_of_notMem_poleSet hg23 (fun h ↦ ha (Finset.mem_union_left _ h))
    have hd7 : mobDenVal φ a ≠ 0 := mobDenVal_ne_zero_of_notMem_poleSet hφ (fun h ↦ ha (Finset.mem_union_right _ h))
    refine eval_zero_of_cofinite_coord P1 z 1 (mobPoleSet m1) fun t ht ↦ ?_
    exact hP1_eval (Function.update z 1 t) (by simpa using mobDenVal_ne_zero_of_notMem_poleSet hm1 ht)
      (by simpa [hz3] using hd3) (by simpa [hza] using hd7)
      (h23 _ a hd3 hd7 (by simp [μ, hz2, (hmobId _).2]) (by simp [μ, hz3]) (by simp [μ, hza]))
  -- Surface 2 on `P1`: `{y 1 = a, y 3 = a, y 7 = mobVal χ' a}` where `χ' = gadj φ ∘ χ ∘ m1`!
  let χ' : K × K × K × K := gmul (gadj φ) (gmul χ m1)
  have hχ' : gdet χ' ≠ 0 := by
    rw [gdet_gmul, gdet_gadj, gdet_gmul]; exact mul_ne_zero hφ (mul_ne_zero hχ hm1)
  have hS2 : ∀ (y : Fin 8 → K) (a : K), mobDenVal χ' a ≠ 0 →
      y 1 = a → y 3 = a → y 7 = mobVal χ' a → MvPolynomial.eval y P1 = 0 := by
    refine eval_zero_of_cofinite_mob_surface (Q := P1) 1 3 7 (by decide) (by decide) (by decide) χ'
      (mobPoleSet m1 ∪ mobPoleSet g23 ∪ mobPoleSet (gmul χ m1) ∪ mobPoleSet χ')
      (fun z a ha hdenχ' hz1 hz3 hz7 ↦ ?_)
    have hdm1 : mobDenVal m1 a ≠ 0 := mobDenVal_ne_zero_of_notMem_poleSet hm1
      (fun h ↦ ha (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))))
    have hdg23 : mobDenVal g23 a ≠ 0 := mobDenVal_ne_zero_of_notMem_poleSet hg23
      (fun h ↦ ha (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))))
    have hdχm1 : mobDenVal (gmul χ m1) a ≠ 0 := mobDenVal_ne_zero_of_notMem_poleSet
      (by rw [gdet_gmul]; exact mul_ne_zero hχ hm1)
      (fun h ↦ ha (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    obtain ⟨hd_adj13, hm1_eq⟩ := mobVal_gmul_of_den (gadj g13) g23 hdg23 hdm1
    obtain ⟨hdg13, hvg13⟩ := mobVal_gadj_cancel hg13 hd_adj13
    obtain ⟨hdχ, hvχ⟩ := mobVal_gmul_of_den χ m1 hdm1 hdχm1
    obtain ⟨hd_adjφ, hχ'_eq⟩ := mobVal_gmul_of_den (gadj φ) (gmul χ m1) hdχm1 hdenχ'
    obtain ⟨hdφ, hvφ⟩ := mobVal_gadj_cancel hφ hd_adjφ
    exact hP1_eval z (hz1 ▸ hdm1) (hz3 ▸ hdg23) (hz7 ▸ hχ'_eq.symm ▸ hdφ)
      (h13 _ (mobVal m1 a) (hm1_eq.symm ▸ hdg13) hdχ
        (by simp [μ, hz1])
        (by
          show mobVal g23 (z 3) = mobVal g13 (mobVal m1 a)
          rw [hz3]; exact (hvg13.symm.trans (congrArg (mobVal g13) hm1_eq.symm)))
        (by
          show mobVal φ (z 7) = mobVal χ (mobVal m1 a)
          rw [hz7]; exact (congrArg (mobVal φ) hχ'_eq).trans (hvφ.trans hvχ)))
  -- **Branch 1 (`mobNeId χ'`)**: finish IMMEDIATELY!
  by_cases hχ'_ne : mobNeId χ'
  · exact parityRankLE2_of_two_mob_vanish hP1MA χ'.1 χ'.2.1 χ'.2.2.1 χ'.2.2.2 hχ' hχ'_ne hS1 hS2
  -- **Branch 2 (`¬ mobNeId χ'`)**: Surface 2 is `{y 1 = y 3 = y 7}`!
  have hS2_diag : ∀ y : Fin 8 → K, y 1 = y 7 → y 3 = y 7 → MvPolynomial.eval y P1 = 0 := fun y h17 h37 ↦ by
    obtain ⟨hd, hv⟩ := mobVal_eq_self_of_not_neId hχ' hχ'_ne (y 7)
    exact hS2 y (y 7) hd h17 h37 hv.symm
  let M' : K × K × K × K := gmul g12 m1
  let ψ' : K × K × K × K := gmul (gadj φ) (gmul ψ m1)
  have hM' : gdet M' ≠ 0 := by rw [gdet_gmul]; exact mul_ne_zero hg12 hm1
  have hψ' : gdet ψ' ≠ 0 := by rw [gdet_gmul, gdet_gadj, gdet_gmul]; exact mul_ne_zero hφ (mul_ne_zero hψ hm1)
  have hS3_raw : ∀ (y : Fin 8 → K) (b : K),
      mobDenVal m1 b ≠ 0 → mobDenVal M' b ≠ 0 → mobDenVal (gmul ψ m1) b ≠ 0 → mobDenVal ψ' b ≠ 0 →
      y 1 = b → y 2 = mobVal M' b → y 7 = mobVal ψ' b → MvPolynomial.eval y P1 = 0 := by
    intro y b hdm1 hdM' hdψm1 hdψ' hy1 hy2 hy7
    obtain ⟨hdg12, hvg12⟩ := mobVal_gmul_of_den g12 m1 hdm1 hdM'
    obtain ⟨hdψ, hvψ⟩ := mobVal_gmul_of_den ψ m1 hdm1 hdψm1
    obtain ⟨hd_adjφ, hψ'_eq⟩ := mobVal_gmul_of_den (gadj φ) (gmul ψ m1) hdψm1 hdψ'
    obtain ⟨hdφ, hvφ⟩ := mobVal_gadj_cancel hφ hd_adjφ
    refine eval_zero_of_cofinite_coord P1 y 3 (mobPoleSet g23) fun t ht ↦ ?_
    exact hP1_eval (Function.update y 3 t) (by simpa [hy1] using hdm1)
      (by simpa using mobDenVal_ne_zero_of_notMem_poleSet hg23 ht)
      (by
        show mobDenVal φ (y 7) ≠ 0
        rw [hy7]; exact hψ'_eq.symm ▸ hdφ)
      (h12 _ (mobVal m1 b) hdg12 hdψ
        (by simp [μ, hy1])
        (by
          show mobVal gId (y 2) = mobVal g12 (mobVal m1 b)
          rw [(hmobId _).2, hy2]; exact hvg12)
        (by
          show mobVal φ (y 7) = mobVal ψ (mobVal m1 b)
          rw [hy7]; exact (congrArg (mobVal φ) hψ'_eq).trans (hvφ.trans hvψ)))
  by_cases hM'_ne : mobNeId M'
  · -- **Sub-branch 2b (`mobNeId M'`)**: Pullback slot `1` by `gadj M'`!
    let ν : Fin 8 → K × K × K × K := fun k ↦ if k = 1 then gadj M' else gId
    have hν : ∀ k : Fin 8, gdet (ν k) ≠ 0 := fun k ↦ by
      fin_cases k <;> simp [ν, gdet_gadj, hM', hgId]
    refine parityRankLE2_of_cubePull hP1MA hν ?_
    set P2 := cubePull P1 ν
    have hP2MA : PolyMA P2 := polyMA_cubePull P1 ν
    have hP2_eval : ∀ z : Fin 8 → K, mobDenVal (gadj M') (z 1) ≠ 0 →
        MvPolynomial.eval (fun k ↦ mobVal (ν k) (z k)) P1 = 0 → MvPolynomial.eval z P2 = 0 := by
      intro z hd1 h0
      rw [eval_cubePull_eq_mul hP1MA ν z (fun k ↦ by fin_cases k <;> simp [ν, hd1, (hmobId _).1]), h0, mul_zero]
    have hP2_S1 : ∀ z : Fin 8 → K, z 2 = z 7 → z 3 = z 7 → MvPolynomial.eval z P2 = 0 := by
      intro z h27 h37
      refine eval_zero_of_cofinite_coord P2 z 1 (mobPoleSet (gadj M')) fun t ht ↦ ?_
      exact hP2_eval (Function.update z 1 t)
        (by simpa using mobDenVal_ne_zero_of_notMem_poleSet (by rw [gdet_gadj]; exact hM') ht)
        (hS1 _ (by simp [ν, (hmobId _).2, h27]) (by simp [ν, (hmobId _).2, h37]))
    have hP2_S2 : ∀ (z : Fin 8 → K) (a : K), mobDenVal M' a ≠ 0 →
        z 3 = a → z 7 = a → z 1 = mobVal M' a → MvPolynomial.eval z P2 = 0 := by
      intro z a hdM' hz3 hz7 hz1
      obtain ⟨hdadj, hvadj⟩ := mobDenVal_gadj_ne_zero_of_mobVal hM' hdM'
      exact hP2_eval z (hz1 ▸ hdadj)
        (hS2_diag _ (by simp [ν, hz1, hvadj, hz7, (hmobId _).2]) (by simp [ν, hz3, hz7, (hmobId _).2]))
    let ψ'' : K × K × K × K := gmul ψ' (gadj M')
    have hψ'' : gdet ψ'' ≠ 0 := by rw [gdet_gmul, gdet_gadj]; exact mul_ne_zero hψ' hM'
    have hP2_S3 : ∀ (z : Fin 8 → K) (a : K), mobDenVal ψ'' a ≠ 0 →
        z 1 = a → z 2 = a → z 7 = mobVal ψ'' a → MvPolynomial.eval z P2 = 0 := by
      refine eval_zero_of_cofinite_mob_surface (Q := P2) 1 2 7 (by decide) (by decide) (by decide) ψ''
        (mobPoleSet (gadj M') ∪ mobPoleSet (gmul m1 (gadj M')) ∪ mobPoleSet (gmul (gmul ψ m1) (gadj M')) ∪ mobPoleSet ψ'')
        (fun w a ha hdψ'' hw1 hw2 hw7 ↦ ?_)
      have hda : mobDenVal (gadj M') a ≠ 0 := mobDenVal_ne_zero_of_notMem_poleSet (by rw [gdet_gadj]; exact hM')
        (fun h ↦ ha (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))))
      have hd_m1_adj : mobDenVal (gmul m1 (gadj M')) a ≠ 0 := mobDenVal_ne_zero_of_notMem_poleSet
        (by rw [gdet_gmul, gdet_gadj]; exact mul_ne_zero hm1 hM')
        (fun h ↦ ha (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))))
      have hd_ψm1_adj : mobDenVal (gmul (gmul ψ m1) (gadj M')) a ≠ 0 := mobDenVal_ne_zero_of_notMem_poleSet
        (by rw [gdet_gmul, gdet_gmul, gdet_gadj]; exact mul_ne_zero (mul_ne_zero hψ hm1) hM')
        (fun h ↦ ha (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      obtain ⟨hdMb, hvMb⟩ := mobVal_gadj_cancel hM' hda
      obtain ⟨hdm1b, _⟩ := mobVal_gmul_of_den m1 (gadj M') hda hd_m1_adj
      obtain ⟨hdψm1b, _⟩ := mobVal_gmul_of_den (gmul ψ m1) (gadj M') hda hd_ψm1_adj
      obtain ⟨hdψ'b, hvψ''⟩ := mobVal_gmul_of_den ψ' (gadj M') hda hdψ''
      exact hP2_eval w (hw1 ▸ hda)
        (hS3_raw _ (mobVal (gadj M') a) hdm1b hdMb hdψm1b hdψ'b
          (by simp [ν, hw1])
          (by
            show mobVal gId (w 2) = mobVal M' (mobVal (gadj M') a)
            rw [(hmobId _).2, hw2, hvMb])
          (by
            show mobVal gId (w 7) = mobVal ψ' (mobVal (gadj M') a)
            rw [(hmobId _).2, hw7]; exact hvψ''))
    by_cases hψ''_ne : mobNeId ψ''
    · let e23 : Equiv.Perm (Fin 8) := Equiv.swap 2 3
      have hev_P2 : rename e23 (rename e23 P2) = P2 := by
        rw [rename_rename, show (e23 : Fin 8 → Fin 8) ∘ e23 = id from funext fun k ↦ by fin_cases k <;> decide,
          rename_id, AlgHom.id_apply]
      rw [← hev_P2]
      refine parityRankLE2_rename_odd_perm (by decide) (by decide) ?_
      refine parityRankLE2_of_two_mob_vanish (fun w ↦ by
          have := degreeOf_rename_of_injective (p := P2) e23.injective (e23.symm w)
          rw [Equiv.apply_symm_apply] at this; rw [this]; exact hP2MA _)
        ψ''.1 ψ''.2.1 ψ''.2.2.1 ψ''.2.2.2 hψ'' hψ''_ne
        (fun x h27 h37 ↦ by
          rw [eval_rename]
          exact hP2_S1 (x ∘ e23)
            (by change x (e23 2) = x (e23 7); rw [show e23 2 = 3 by decide, show e23 7 = 7 by decide]; exact h37)
            (by change x (e23 3) = x (e23 7); rw [show e23 3 = 2 by decide, show e23 7 = 7 by decide]; exact h27))
        (fun x a hden hx1 hx3 hx7 ↦ by
          rw [eval_rename]
          exact hP2_S3 (x ∘ e23) a hden
            (by change x (e23 1) = a; rw [show e23 1 = 1 by decide]; exact hx1)
            (by change x (e23 2) = a; rw [show e23 2 = 3 by decide]; exact hx3)
            (by change x (e23 7) = mobVal ψ'' a; rw [show e23 7 = 7 by decide]; exact hx7))
    · let e173 : Equiv.Perm (Fin 8) := (Equiv.swap 3 7).trans (Equiv.swap 1 7)
      have he_inv : rename e173.symm (rename e173 P2) = P2 := by
        rw [rename_rename, show (e173.symm : Fin 8 → Fin 8) ∘ e173 = id from funext fun k ↦ e173.symm_apply_apply k,
          rename_id, AlgHom.id_apply]
      rw [← he_inv]
      refine parityRankLE2_rename_odd_perm (by decide) (by decide) ?_
      refine parityRankLE2_of_two_mob_vanish (fun w ↦ by
          have := degreeOf_rename_of_injective (p := P2) e173.injective (e173.symm w)
          rw [Equiv.apply_symm_apply] at this; rw [this]; exact hP2MA _)
        M'.1 M'.2.1 M'.2.2.1 M'.2.2.2 hM' hM'_ne
        (fun x h27 h37 ↦ by
          rw [eval_rename]
          obtain ⟨hd, hv⟩ := mobVal_eq_self_of_not_neId hψ'' hψ''_ne (x 7)
          exact hP2_S3 (x ∘ e173) (x 7) hd
            (by change x (e173 1) = x 7; rw [show e173 1 = 7 by decide])
            (by change x (e173 2) = x 7; rw [show e173 2 = 2 by decide]; exact h27)
            (by change x (e173 7) = mobVal ψ'' (x 7); rw [show e173 7 = 3 by decide, hv]; exact h37))
        (fun x a hden hx1 hx3 hx7 ↦ by
          rw [eval_rename]
          exact hP2_S2 (x ∘ e173) a hden
            (by change x (e173 3) = a; rw [show e173 3 = 1 by decide]; exact hx1)
            (by change x (e173 7) = a; rw [show e173 7 = 3 by decide]; exact hx3)
            (by change x (e173 1) = mobVal M' a; rw [show e173 1 = 7 by decide]; exact hx7))
  · -- **Sub-branch 2a (`¬ mobNeId M'`)**: `y 1 = a, y 2 = a, y 7 = mobVal ψ' a`!
    have hS3 : ∀ (y : Fin 8 → K) (a : K), mobDenVal ψ' a ≠ 0 →
        y 1 = a → y 2 = a → y 7 = mobVal ψ' a → MvPolynomial.eval y P1 = 0 := by
      refine eval_zero_of_cofinite_mob_surface (Q := P1) 1 2 7 (by decide) (by decide) (by decide) ψ'
        (mobPoleSet m1 ∪ mobPoleSet (gmul ψ m1) ∪ mobPoleSet ψ')
        (fun z a ha hdψ' hz1 hz2 hz7 ↦ ?_)
      have hdm1 : mobDenVal m1 a ≠ 0 := mobDenVal_ne_zero_of_notMem_poleSet hm1
        (fun h ↦ ha (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      have hdψm1 : mobDenVal (gmul ψ m1) a ≠ 0 := mobDenVal_ne_zero_of_notMem_poleSet
        (by rw [gdet_gmul]; exact mul_ne_zero hψ hm1)
        (fun h ↦ ha (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      obtain ⟨hdM', hvM'⟩ := mobVal_eq_self_of_not_neId hM' hM'_ne a
      exact hS3_raw z a hdm1 hdM' hdψm1 hdψ' hz1 (by rw [hvM']; exact hz2) hz7
    by_cases hψ'_ne : mobNeId ψ'
    · let e23 : Equiv.Perm (Fin 8) := Equiv.swap 2 3
      have hev_P1 : rename e23 (rename e23 P1) = P1 := by
        rw [rename_rename, show (e23 : Fin 8 → Fin 8) ∘ e23 = id from funext fun k ↦ by fin_cases k <;> decide,
          rename_id, AlgHom.id_apply]
      rw [← hev_P1]
      refine parityRankLE2_rename_odd_perm (by decide) (by decide) ?_
      refine parityRankLE2_of_two_mob_vanish (fun w ↦ by
          have := degreeOf_rename_of_injective (p := P1) e23.injective (e23.symm w)
          rw [Equiv.apply_symm_apply] at this; rw [this]; exact hP1MA _)
        ψ'.1 ψ'.2.1 ψ'.2.2.1 ψ'.2.2.2 hψ' hψ'_ne
        (fun x h27 h37 ↦ by
          rw [eval_rename]
          exact hS1 (x ∘ e23)
            (by change x (e23 2) = x (e23 7); rw [show e23 2 = 3 by decide, show e23 7 = 7 by decide]; exact h37)
            (by change x (e23 3) = x (e23 7); rw [show e23 3 = 2 by decide, show e23 7 = 7 by decide]; exact h27))
        (fun x a hden hx1 hx3 hx7 ↦ by
          rw [eval_rename]
          exact hS3 (x ∘ e23) a hden
            (by change x (e23 1) = a; rw [show e23 1 = 1 by decide]; exact hx1)
            (by change x (e23 2) = a; rw [show e23 2 = 3 by decide]; exact hx3)
            (by change x (e23 7) = mobVal ψ' a; rw [show e23 7 = 7 by decide]; exact hx7))
    · refine parityRankLE2_of_three_diag_vanish hP1MA hS1 hS2_diag fun y h17 h27 ↦ ?_
      obtain ⟨hd, hv⟩ := mobVal_eq_self_of_not_neId hψ' hψ'_ne (y 7)
      exact hS3 y (y 7) hd h17 h27 hv.symm

end

end IntegrableSystems.CubeType.O2DirectPhase3
