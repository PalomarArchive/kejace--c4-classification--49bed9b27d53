module

public import IntegrableSystems.Classification.CubeTypeO2Thm12PairGauge
public import IntegrableSystems.Classification.CubeTypeO2Thm12PairComb
public import IntegrableSystems.Classification.CubeTypeO2Thm5ParamRigCore

/-!
# Theorem 10: level Möbius maps on pairs, and pair rigidity from kernel certificates (T12.3, T12.4)

Notes `docs/conjectures/o2-thm12-lean.md`; jet tower `docs/conjectures/o2-jet-tower.md` §13.1–13.3.

* `mobL s = (1, 0, s_k, 1)`: the level Möbius maps `x ↦ x/(1 + s_k x)` (`G₅`), and slot-wise
  `mobV`; **`cf_mobV_pair`**: on a rule vanishing at `0` the coefficient of `X_aX_b` gains
  `s_a c_b + s_b c_a`; `cf_mobV_le_one`: parts of degree `≤ 1` are unchanged.
* **`pairNormN_mob`**: `G₅` preserves the pair form (N) (`pairTower_levelLift`).
* **`pair_hc_two_eq`**, **`pair_eq_of_kernels`**: two pairs in the form (N) with the same `p, q`,
  agreeing at the pivots, are equal if `D^{(2)}_L` has the pivoted kernel in degree `2` and zero
  kernels in degrees `3..8` (`PairKernelPiv`, `PairKernelZero`).
* `thetaPQ p q` (the parameter valuation) and `grad_eq_segre2F`.

Not claimed: any kernel computation.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12PairRig

open Function Finset MvPolynomial
open O2MainConditional O2Thm5Segre O2Thm5Cases O2Thm5Family O2Thm5Normal O2Thm5Tower O2Thm5ParamRig
  O2Thm5KernelBridge O2PairTable O2Thm12Pair O2PairTower O2Thm12 O2Thm12Rigidity O2Thm12PairParam
  O2Thm12PairGauge JetCert TropicalCross

noncomputable section

variable {K : Type*} [Field K]

/-! ## Slot-wise Möbius maps fixing `0` -/

/-- The level Möbius maps `x ↦ x/(1 + s_k x)`. -/
def mobL (s : Fin 5 → K) : Fin 5 → K × K × K × K := fun k ↦ (1, 0, s k, 1)

/-- Slot-wise Möbius maps. -/
def mobV (s : Fin 8 → K) (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  cubePull P fun v ↦ ((1 : K), 0, s v, 1)

/-- The coefficients of `mobV s P`. -/
def cfMV (s : Fin 8 → K) (P : MvPolynomial (Fin 8) K) (T : Finset (Fin 8)) : K :=
  ∑ S ∈ T.powerset, (∏ v ∈ T \ S, s v) * cf P S

theorem prod_mul_prod_compl_addV (s x : Fin 8 → K) (S : Finset (Fin 8)) :
    (∏ v ∈ S, x v) * ∏ v ∈ Sᶜ, (s v * x v + 1) =
      ∑ T : Finset (Fin 8), if S ⊆ T then (∏ v ∈ T \ S, s v) * ∏ v ∈ T, x v else 0 := by
  rw [Finset.prod_add, Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun U ↦ S ∪ U) (fun T ↦ T \ S) ?_ ?_ ?_ ?_ ?_
  · intro U _; simp
  · intro T _; simp [Finset.subset_iff, Finset.mem_compl]
  · intro U hU
    have hd : Disjoint S U := Finset.disjoint_left.mpr fun v hv hvU ↦
      Finset.mem_compl.mp (Finset.mem_powerset.mp hU hvU) hv
    simp [Finset.union_sdiff_cancel_left hd]
  · intro T hT
    exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hT).2
  · intro U hU
    have hd : Disjoint S U := Finset.disjoint_left.mpr fun v hv hvU ↦
      Finset.mem_compl.mp (Finset.mem_powerset.mp hU hvU) hv
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib,
      Finset.union_sdiff_cancel_left hd, Finset.prod_union hd]
    ring

theorem eval_mobV (s : Fin 8 → K) (P : MvPolynomial (Fin 8) K) (x : Fin 8 → K) :
    MvPolynomial.eval x (mobV s P) = ∑ T : Finset (Fin 8), cfMV s P T * ∏ v ∈ T, x v := by
  rw [mobV, eval_cubePull, homogC]
  simp only [one_mul, add_zero]
  simp_rw [prod_mul_prod_compl_addV s x, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [cfMV, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not univ (fun S ↦ S ⊆ T)]
  rw [Finset.sum_eq_zero (s := univ.filter fun S ↦ ¬ S ⊆ T) (fun S hS ↦ by
    rw [if_neg (Finset.mem_filter.mp hS).2, mul_zero]), add_zero]
  rw [show univ.filter (fun S ↦ S ⊆ T) = T.powerset by ext; simp]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [if_pos (Finset.mem_powerset.mp hS)]
  ring

theorem coeff_mobV [Infinite K] (s : Fin 8 → K) (P : MvPolynomial (Fin 8) K) (T : Finset (Fin 8)) :
    cf (mobV s P) T = cfMV s P T := by
  have : mobV s P = Multiaffine.polynomial (cfMV s P) := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [eval_mobV, Multiaffine.eval_polynomial]
    rfl
  rw [cf, this, Multiaffine.coeff_polynomial_squarefree]

theorem cfMV_empty (s : Fin 8 → K) (P : MvPolynomial (Fin 8) K) : cfMV s P ∅ = cf P ∅ := by
  simp [cfMV]

theorem cfMV_singleton (s : Fin 8 → K) (P : MvPolynomial (Fin 8) K) (v : Fin 8) :
    cfMV s P {v} = cf P {v} + s v * cf P ∅ := by
  rw [cfMV, powerset_singleton', Finset.sum_pair (by simp)]
  simp only [Finset.sdiff_empty, Finset.prod_singleton, Finset.sdiff_self, Finset.prod_empty,
    one_mul]
  ring

theorem powerset_pair {a b : Fin 8} (hab : a ≠ b) :
    ({a, b} : Finset (Fin 8)).powerset = {∅, {a}, {b}, {a, b}} := by
  ext S
  simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · right; right; right
      exact Finset.Subset.antisymm h (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
    · right; left
      ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx ↦ by
        have := h hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · rfl
        · exact absurd hx hb, fun hx ↦ hx ▸ ha⟩
    · right; right; left
      ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx ↦ by
        have := h hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact absurd hx ha
        · rfl, fun hx ↦ hx ▸ hb⟩
    · left
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx
      have := h hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact ha hx
      · exact hb hx
  · rintro (rfl | rfl | rfl | rfl)
    · exact Finset.empty_subset _
    · simp
    · simp
    · exact le_rfl

theorem cfMV_pair (s : Fin 8 → K) (P : MvPolynomial (Fin 8) K) {a b : Fin 8} (hab : a ≠ b) :
    cfMV s P {a, b} = cf P {a, b} + s b * cf P {a} + s a * cf P {b} + s a * s b * cf P ∅ := by
  rw [cfMV, powerset_pair hab]
  have h1 : (∅ : Finset (Fin 8)) ∉ ({{a}, {b}, {a, b}} : Finset (Finset (Fin 8))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(Finset.singleton_ne_empty a).symm, (Finset.singleton_ne_empty b).symm,
      (Finset.insert_ne_empty a {b}).symm⟩
  have h2 : ({a} : Finset (Fin 8)) ∉ ({{b}, {a, b}} : Finset (Finset (Fin 8))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj, hab, false_or]
    intro h
    have := congrArg (fun S ↦ b ∈ S) h
    simp [Ne.symm hab] at this
  have h3 : ({b} : Finset (Fin 8)) ∉ ({{a, b}} : Finset (Finset (Fin 8))) := by
    simp only [Finset.mem_singleton]
    intro h
    have := congrArg (fun S ↦ a ∈ S) h
    simp [hab] at this
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
  have e1 : ({a, b} : Finset (Fin 8)) \ ∅ = {a, b} := Finset.sdiff_empty
  have e2 : ({a, b} : Finset (Fin 8)) \ {a} = {b} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩ <;> [exact absurd rfl h; rfl]
    · rintro rfl; exact ⟨Or.inr rfl, Ne.symm hab⟩
  have e3 : ({a, b} : Finset (Fin 8)) \ {b} = {a} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩ <;> [rfl; exact absurd rfl h]
    · rintro rfl; exact ⟨Or.inl rfl, hab⟩
  rw [e1, e2, e3, Finset.sdiff_self, Finset.prod_pair hab, Finset.prod_singleton,
    Finset.prod_singleton, Finset.prod_empty]
  ring

/-! ## `G₅` keeps the pair form (N) -/

theorem loLift_mobL (s : Fin 5 → K) : loLift (mobL s) = fun v ↦ ((1 : K), 0, s (lvLo v), 1) :=
  funext fun v ↦ loLift_apply _ v

theorem upLift_mobL (s : Fin 5 → K) : upLift (mobL s) = fun v ↦ ((1 : K), 0, s (lvUp v), 1) :=
  funext fun v ↦ upLift_apply _ v

theorem cf_empty_of_zero {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h0 : MvPolynomial.eval (fun _ ↦ (0 : K)) P = 0) : cf P ∅ = 0 := by
  rw [← eval_zero_eq_cf hP, h0]

theorem grad_mobV [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h0 : MvPolynomial.eval (fun _ ↦ (0 : K)) P = 0) (s : Fin 8 → K) :
    grad (mobV s P) 0 = grad P 0 := by
  funext v
  rw [grad_zero_eq_coeff, grad_zero_eq_coeff, ← cf, ← cf, coeff_mobV, cfMV_singleton,
    cf_empty_of_zero hP h0, mul_zero, add_zero]

/-- **`G₅` keeps the pair form (N).** -/
theorem pairNormN_mob [Infinite K] {Plo Pup : MvPolynomial (Fin 8) K} {p q : K}
    (hN : PairNormN Plo Pup p q) (s : Fin 5 → K) :
    PairNormN (cubePull Plo (loLift (mobL s))) (cubePull Pup (upLift (mobL s))) p q := by
  obtain ⟨hl, hu, h0l, h0u, hgl, hgu, hp, hq, hT⟩ := hN
  have hT' := pairTower_levelLift hl hu h0l h0u hT (mobL s) (fun _ ↦ rfl) (fun _ ↦ one_ne_zero) 1 1
  simp only [C_1, one_mul] at hT'
  have e0 : ∀ (P : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K),
      cubePull P μ = C 1 * cubePull P μ := fun P μ ↦ by rw [C_1, one_mul]
  refine ⟨polyMA_cubePull _ _, polyMA_cubePull _ _, ?_, ?_, ?_, ?_, hp, hq, hT'⟩
  · rw [e0]; exact eval_zero_C_mul_cubePull hl h0l _ (fun _ ↦ rfl) 1
  · rw [e0]; exact eval_zero_C_mul_cubePull hu h0u _ (fun _ ↦ rfl) 1
  · rw [loLift_mobL, show (cubePull Plo fun v ↦ ((1 : K), 0, s (lvLo v), 1)) =
      mobV (fun v ↦ s (lvLo v)) Plo from rfl, grad_mobV hl h0l, hgl]
  · rw [upLift_mobL, show (cubePull Pup fun v ↦ ((1 : K), 0, s (lvUp v), 1)) =
      mobV (fun v ↦ s (lvUp v)) Pup from rfl, grad_mobV hu h0u, hgu]

/-- The degree-2 coefficients after `G₅`. -/
theorem cf_mob_pair [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h0 : MvPolynomial.eval (fun _ ↦ (0 : K)) P = 0) (lv : Fin 8 → Fin 5) (s : Fin 5 → K)
    {a b : Fin 8} (hab : a ≠ b) :
    cf (cubePull P fun v ↦ ((1 : K), 0, s (lv v), 1)) {a, b} =
      cf P {a, b} + s (lv b) * grad P 0 a + s (lv a) * grad P 0 b := by
  rw [show (cubePull P fun v ↦ ((1 : K), 0, s (lv v), 1)) = mobV (fun v ↦ s (lv v)) P from rfl,
    coeff_mobV, cfMV_pair _ _ hab, cf_empty_of_zero hP h0, grad_zero_eq_coeff,
    grad_zero_eq_coeff]
  simp

/-! ## Pair rigidity -/

theorem pair_hc_le_one {Plo Pup P'lo P'up : MvPolynomial (Fin 8) K} {p q : K}
    (hN : PairNormN Plo Pup p q) (hN' : PairNormN P'lo P'up p q) :
    (∀ k ≤ 1, homogeneousComponent k Plo = homogeneousComponent k P'lo) ∧
      ∀ k ≤ 1, homogeneousComponent k Pup = homogeneousComponent k P'up := by
  obtain ⟨hl, hu, h0l, h0u, hgl, hgu, -⟩ := hN
  obtain ⟨hl', hu', h0l', h0u', hgl', hgu', -⟩ := hN'
  have key : ∀ {P P' : MvPolynomial (Fin 8) K}, PolyMA P → PolyMA P' →
      MvPolynomial.eval (fun _ ↦ (0 : K)) P = 0 → MvPolynomial.eval (fun _ ↦ (0 : K)) P' = 0 →
      grad P 0 = grad P' 0 → ∀ k ≤ 1, homogeneousComponent k P = homogeneousComponent k P' :=
    fun {P P'} hP hP' h0 h0' hg ↦ hcomp_eq_of_cf hP hP' fun T hT ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hT with h | h
      · rw [Finset.card_eq_zero.mp h, cf_empty_of_zero hP h0, cf_empty_of_zero hP' h0']
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h
        rw [cf, cf, ← grad_zero_eq_coeff, ← grad_zero_eq_coeff, hg]
  exact ⟨key hl hl' h0l h0l' (hgl.trans hgl'.symm), key hu hu' h0u h0u' (hgu.trans hgu'.symm)⟩

/-- The pivot variables are supports of size `2` (lower codes, or upper codes `512 + code`). -/
def PivTwo (piv : List ℕ) : Prop :=
  ∀ n ∈ piv, (n < 256 ∧ (decodeSet n).card = 2) ∨ (512 ≤ n ∧ (decodeSet (n - 512)).card = 2)

/-- The pivot coefficient of a pair. -/
def pcf (Plo Pup : MvPolynomial (Fin 8) K) (n : ℕ) : K :=
  if n < 512 then cf Plo (decodeSet n) else cf Pup (decodeSet (n - 512))

/-- **Degree `2` from a pivoted pair kernel.** -/
theorem pair_hc_two_eq [Infinite K] {Plo Pup P'lo P'up : MvPolynomial (Fin 8) K} {p q : K}
    (hN : PairNormN Plo Pup p q) (hN' : PairNormN P'lo P'up p q) {piv : List ℕ}
    (hk : PairKernelPiv P'lo P'up 2 piv) (hpiv : PivTwo piv)
    (hcf : ∀ n ∈ piv, pcf Plo Pup n = pcf P'lo P'up n) :
    (∀ k ≤ 2, homogeneousComponent k Plo = homogeneousComponent k P'lo) ∧
      ∀ k ≤ 2, homogeneousComponent k Pup = homogeneousComponent k P'up := by
  obtain ⟨h1l, h1u⟩ := pair_hc_le_one hN hN'
  obtain ⟨hl, hu, -, -, -, -, -, -, hT⟩ := hN
  obtain ⟨hl', hu', -, -, -, -, -, -, hT'⟩ := hN'
  have hDL : ∀ j m, DL2 P'lo P'up (homogeneousComponent 2 Plo - homogeneousComponent 2 P'lo)
      (homogeneousComponent 2 Pup - homogeneousComponent 2 P'up) j m = 0 := fun j m ↦ by
    have := jet_sub_eq_DL2 (n := 1) le_rfl h1l h1u j m
    rw [hT j, hT' j] at this
    simpa using this.symm
  have hcf2 : ∀ (P P' : MvPolynomial (Fin 8) K) (T : Finset (Fin 8)), T.card = 2 →
      (homogeneousComponent 2 P - homogeneousComponent 2 P').coeff
        (Multiaffine.squarefreeExponent T) = cf P T - cf P' T := fun P P' T hT2 ↦ by
    rw [coeff_sub]
    have e1 := cf_hc P 2 T
    have e2 := cf_hc P' 2 T
    simp only [cf, hT2, ite_true] at e1 e2
    rw [e1, e2]
  have hz := hk _ _ ((homogeneousComponent_isHomogeneous _ _).sub
    (homogeneousComponent_isHomogeneous _ _))
    ((homogeneousComponent_isHomogeneous _ _).sub (homogeneousComponent_isHomogeneous _ _))
    (polyMA_sub (polyMA_homogeneousComponent hl _) (polyMA_homogeneousComponent hl' _))
    (polyMA_sub (polyMA_homogeneousComponent hu _) (polyMA_homogeneousComponent hu' _)) hDL
    (fun n hn ↦ by
      have h := hcf n hn
      simp only [pcf] at h
      rcases hpiv n hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [cf2, O2Thm5Param.coefOf, show n < 512 by omega, ite_true] at h ⊢
        rw [hcf2 _ _ _ h2, h, sub_self]
      · simp only [cf2, O2Thm5Param.coefOf, show ¬ n < 512 by omega, ite_false] at h ⊢
        rw [hcf2 _ _ _ h2, h, sub_self])
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩ <;> interval_cases k
  · exact h1l 0 (by norm_num)
  · exact h1l 1 le_rfl
  · exact sub_eq_zero.mp hz.1
  · exact h1u 0 (by norm_num)
  · exact h1u 1 le_rfl
  · exact sub_eq_zero.mp hz.2

/-- **Pair rigidity from kernel certificates.** -/
theorem pair_eq_of_kernels [Infinite K] {Plo Pup P'lo P'up : MvPolynomial (Fin 8) K} {p q : K}
    (hN : PairNormN Plo Pup p q) (hN' : PairNormN P'lo P'up p q) {piv : List ℕ}
    (hk2 : PairKernelPiv P'lo P'up 2 piv) (hpiv : PivTwo piv)
    (hcf : ∀ n ∈ piv, pcf Plo Pup n = pcf P'lo P'up n)
    (hk : ∀ k, 2 < k → k ≤ 8 → PairKernelZero P'lo P'up k) : Plo = P'lo ∧ Pup = P'up := by
  obtain ⟨h2l, h2u⟩ := pair_hc_two_eq hN hN' hk2 hpiv hcf
  exact pair_eq_of_agree hN.1 hN.2.1 hN'.1 hN'.2.1 hN.2.2.2.2.2.2.2.2 hN'.2.2.2.2.2.2.2.2
    (n₀ := 2) (by norm_num) h2l h2u hk

/-! ## The parameter valuation -/

/-- The valuation `p ↦ 256`, `q ↦ 257`. -/
def thetaPQ (p q : K) : ℕ → K := fun n ↦ if n = 256 then p else if n = 257 then q else 0

theorem eval_segre2F (p q : K) (v : Fin 8) :
    FPoly.eval (segre2F v) (thetaPQ p q) = segreVec p q 1 v := by
  fin_cases v <;> simp [segre2F, segreVec, thetaPQ, FPoly.eval, FMono.eval]

theorem eval_segre2BF (p q : K) (v : Fin 8) :
    FPoly.eval (O2Thm12PairComb.segre2BF v) (thetaPQ p q) = segreVec 1 q 1 v := by
  fin_cases v <;> simp [O2Thm12PairComb.segre2BF, segreVec, thetaPQ, FPoly.eval, FMono.eval]

end

end IntegrableSystems.CubeType.O2Thm12PairRig
