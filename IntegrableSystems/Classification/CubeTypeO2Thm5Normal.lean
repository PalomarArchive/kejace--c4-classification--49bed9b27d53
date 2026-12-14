module

public import IntegrableSystems.Classification.CubeTypeO2Thm5Family
public import IntegrableSystems.Classification.CubeTypeU0DeclConverse

/-!
# Theorem 5: the zero datum, constant Möbius steps, and low-degree agreement

Notes `docs/conjectures/o2-thm5-lean.md` §5 (item 3).

* **`mobiusPoleWitness_zero`**: for a rule with `Q(0) = 0` and nonzero slope at `0`, the zero
  initial datum is a pole-avoiding witness for every Möbius map `x ↦ (d x − b)/(a − c x)` with
  `a ≠ 0` (all nineteen values are `0`). So no pole-richness is needed: a constant cube pullback
  `g` with `gdet g ≠ 0`, `g.1 ≠ 0` is a declared step out of every rule in the form (N)
  (`u0DeclEquiv_cubePull_zero`).
* **`mobS s P`** `= cubePull P (1, 0, s, 1)`, the common Möbius map `M_s` fixing `0`; its
  coefficients `cf_T(M_s P) = ∑_{S ⊆ T} s^{|T∖S|} cf_S(P)` (`coeff_mobS`); `normN_mobS`: `M_s`
  preserves the form (N).
* **`hcomp_eq_of_cf`**: multi-affine polynomials with the same coefficients on supports of size
  `≤ n` have the same homogeneous parts of degree `≤ n`; **`cf_eq_of_trunc_eval`**: equality of
  the truncated evaluations gives equality of those coefficients.

Not claimed: any case of Theorem 5.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm5Normal

theorem powerset_singleton' (v : Fin 8) :
    ({v} : Finset (Fin 8)).powerset = {∅, {v}} := by
  ext S; simp [Finset.subset_singleton_iff]

open Function Finset MvPolynomial
open O2MainConditional O2Thm5Segre O2Thm5Cases O2Thm5Family

noncomputable section

variable {K : Type*} [Field K]

/-- The coefficient of a support. -/
abbrev cf (P : MvPolynomial (Fin 8) K) (T : Finset (Fin 8)) : K :=
  P.coeff (Multiaffine.squarefreeExponent T)

/-! ## The zero datum -/

/-- The zero initial datum. -/
def zeroInit : Initial K := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem face_zero : face (0 : K) 0 0 0 0 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

/-- **The zero datum is a pole-avoiding witness** (`Q(0) = 0`, nonzero slope at `0`, `a ≠ 0`). -/
theorem mobiusPoleWitness_zero {Q : (Fin 8 → K) → K} (h0 : Q 0 = 0) (hs : slope Q 0 ≠ 0)
    {a c : K} (ha : a ≠ 0) : MobiusPoleWitness Q a c zeroInit := by
  have hu : update (0 : Fin 8 → K) 7 0 = 0 := by simp
  have hsol : solve Q 0 = 0 := by simp [solve, hu, h0]
  have hl : ∀ f : Initial K → Fin 8 → K, f zeroInit = face 0 0 0 0 0 0 0 → f zeroInit = 0 :=
    fun f h ↦ h.trans face_zero
  refine ⟨?_, ?_⟩
  · simp only [Initial.EightSlopeRegular, Initial.FacesSat, Initial.faceLower₁₂₃,
      Initial.faceLower₁₂₄, Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁,
      Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄,
      Initial.x₁₃₄, Initial.x₂₃₄, zeroInit, face_zero, hsol]
    exact ⟨hs, hs, hs, hs, hs, hs, hs, hs⟩
  · simp only [Initial.poleValues, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
      Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁, Initial.faceUpper₂,
      Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
      Initial.x₂₃₄, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄, zeroInit, face_zero,
      hsol, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl) <;> simpa using ha

theorem eval_eq_sum_cf_of_subset {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (x : Fin 8 → K)
    (U : Finset (Fin 8)) (hx : ∀ v, v ∉ U → x v = 0) :
    MvPolynomial.eval x P = ∑ T ∈ U.powerset, cf P T * ∏ v ∈ T, x v := by
  rw [eval_eq_sum_coeff hP]
  refine (Finset.sum_subset (Finset.subset_univ _) fun T _ hT ↦ ?_).symm
  obtain ⟨v, hvT, hvU⟩ := Finset.not_subset.mp (by simpa using hT)
  rw [Finset.prod_eq_zero hvT (hx v hvU), mul_zero]

theorem eval_zero_eq_cf {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    MvPolynomial.eval (fun _ ↦ (0 : K)) P = cf P ∅ := by
  rw [eval_eq_sum_cf_of_subset hP _ ∅ (fun _ _ ↦ rfl)]
  simp

theorem slope_evalP_zero {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    slope (evalP P) 0 = cf P ∅ + grad P 0 7 - MvPolynomial.eval (fun _ ↦ (0 : K)) P := by
  rw [slope, evalP, evalP, eval_eq_sum_cf_of_subset hP _ {7} (fun v hv ↦ by
    simp [update_of_ne (by simpa using hv : v ≠ 7)]), powerset_singleton',
    Finset.sum_pair (by simp), grad_zero_eq_coeff]
  have : update (0 : Fin 8 → K) 7 0 = fun _ ↦ 0 := by funext v; simp [update_apply]
  rw [this]
  simp

/-- **Constant pullbacks out of a rule with root `0`** are declared steps (`gdet g ≠ 0`,
`g.1 ≠ 0`; witness: the zero datum). -/
theorem u0DeclEquiv_cubePull_zero {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h0 : MvPolynomial.eval (fun _ ↦ (0 : K)) P = 0) (h7 : grad P 0 7 ≠ 0)
    {g : K × K × K × K} (hg : gdet g ≠ 0) (ha : g.1 ≠ 0) :
    U0DeclEquiv (evalP P) (evalP (cubePull P (fun _ ↦ g))) := by
  have h0' : evalP P 0 = 0 := h0
  have hs : slope (evalP P) 0 ≠ 0 := by
    rw [slope_evalP_zero hP, ← eval_zero_eq_cf hP, h0]; simpa using h7
  exact Relation.EqvGen.rel _ _ (u0DeclStep_cubePull_const hP hg
    ⟨zeroInit, mobiusPoleWitness_zero h0' hs ha⟩)

/-! ## The common Möbius map `M_s` -/

/-- `M_s(P)(X) = P(X/(1 + sX)) ∏(1 + sX_v)`. -/
def mobS (s : K) (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  cubePull P (fun _ ↦ ((1 : K), 0, s, 1))

/-- The coefficients of `M_s(P)`. -/
def cfM (s : K) (P : MvPolynomial (Fin 8) K) (T : Finset (Fin 8)) : K :=
  ∑ S ∈ T.powerset, s ^ (T \ S).card * cf P S

theorem prod_mul_prod_compl_add (s : K) (x : Fin 8 → K) (S : Finset (Fin 8)) :
    (∏ v ∈ S, x v) * ∏ v ∈ Sᶜ, (s * x v + 1) =
      ∑ T : Finset (Fin 8), if S ⊆ T then s ^ (T \ S).card * ∏ v ∈ T, x v else 0 := by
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
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.union_sdiff_cancel_left hd, Finset.prod_union hd]
    ring

theorem eval_mobS (s : K) (P : MvPolynomial (Fin 8) K) (x : Fin 8 → K) :
    MvPolynomial.eval x (mobS s P) = ∑ T : Finset (Fin 8), cfM s P T * ∏ v ∈ T, x v := by
  rw [mobS, eval_cubePull, homogC]
  try simp only [one_mul, add_zero]
  simp_rw [prod_mul_prod_compl_add s x, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [cfM, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not univ (fun S ↦ S ⊆ T)]
  rw [Finset.sum_eq_zero (s := univ.filter fun S ↦ ¬ S ⊆ T) (fun S hS ↦ by
    rw [if_neg (Finset.mem_filter.mp hS).2, mul_zero]), add_zero]
  rw [show univ.filter (fun S ↦ S ⊆ T) = T.powerset by ext; simp]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [if_pos (Finset.mem_powerset.mp hS)]
  ring

theorem mobS_eq_polynomial [Infinite K] (s : K) (P : MvPolynomial (Fin 8) K) :
    mobS s P = Multiaffine.polynomial (cfM s P) := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_mobS, Multiaffine.eval_polynomial]
  rfl

theorem coeff_mobS [Infinite K] (s : K) (P : MvPolynomial (Fin 8) K) (T : Finset (Fin 8)) :
    cf (mobS s P) T = cfM s P T := by
  rw [cf, mobS_eq_polynomial, Multiaffine.coeff_polynomial_squarefree]

theorem cfM_empty (s : K) (P : MvPolynomial (Fin 8) K) : cfM s P ∅ = cf P ∅ := by
  simp [cfM]

theorem cfM_singleton (s : K) (P : MvPolynomial (Fin 8) K) (v : Fin 8) :
    cfM s P {v} = cf P {v} + s * cf P ∅ := by
  rw [cfM, powerset_singleton', Finset.sum_pair (by simp)]
  simp only [Finset.sdiff_empty, Finset.card_singleton, pow_one, Finset.sdiff_self,
    Finset.card_empty, pow_zero, one_mul]
  ring

theorem cfM_pair (s : K) (P : MvPolynomial (Fin 8) K) {a b : Fin 8} (hab : a ≠ b) :
    cfM s P {a, b} = cf P {a, b} + s * cf P {a} + s * cf P {b} + s ^ 2 * cf P ∅ := by
  have hp : ({a, b} : Finset (Fin 8)).powerset = {∅, {a}, {b}, {a, b}} := by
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
    · rintro (rfl | rfl | rfl | rfl) <;> simp [Finset.subset_iff]
  have h1 : (∅ : Finset (Fin 8)) ∉ ({{a}, {b}, {a, b}} : Finset (Finset (Fin 8))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have : a ∈ (∅ : Finset (Fin 8)) := h ▸ Finset.mem_singleton_self a
      simp at this
    · have : b ∈ (∅ : Finset (Fin 8)) := h ▸ Finset.mem_singleton_self b
      simp at this
    · have : a ∈ (∅ : Finset (Fin 8)) := h ▸ Finset.mem_insert_self a _
      simp at this
  have h2 : ({a} : Finset (Fin 8)) ∉ ({{b}, {a, b}} : Finset (Finset (Fin 8))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj, hab, false_or]
    intro h
    have : b ∈ ({a} : Finset (Fin 8)) := by rw [h]; simp
    exact hab (Finset.mem_singleton.mp this).symm
  have h3 : ({b} : Finset (Fin 8)) ∉ ({{a, b}} : Finset (Finset (Fin 8))) := by
    simp only [Finset.mem_singleton]
    intro h
    have : a ∈ ({b} : Finset (Fin 8)) := by rw [h]; simp
    exact hab (Finset.mem_singleton.mp this)
  rw [cfM, hp, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_singleton]
  have c1 : ({a, b} \ {a} : Finset (Fin 8)).card = 1 := by
    rw [show ({a, b} \ {a} : Finset (Fin 8)) = {b} by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact absurd h h'
        · exact h
      · rintro rfl; exact ⟨Or.inr rfl, fun h ↦ hab h.symm⟩]
    rfl
  have c2 : ({a, b} \ {b} : Finset (Fin 8)).card = 1 := by
    rw [show ({a, b} \ {b} : Finset (Fin 8)) = {a} by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd h h'
      · rintro rfl; exact ⟨Or.inl rfl, hab⟩]
    rfl
  rw [c1, c2, Finset.sdiff_empty, Finset.card_pair hab, Finset.sdiff_self, Finset.card_empty]
  ring

/-- **`M_s` preserves the form (N)**, and is a declared step from it. -/
theorem normN_mobS [Infinite K] {P : MvPolynomial (Fin 8) K} {p q r : K} (hN : NormN P p q r)
    (s : K) : NormN (mobS s P) p q r ∧ U0DeclEquiv (evalP P) (evalP (mobS s P)) := by
  obtain ⟨hP, hG, h0, hgrad, hp, hq, hr⟩ := hN
  have h7 : grad P 0 7 ≠ 0 := by rw [hgrad]; simp [segreVec]
  have he : U0DeclEquiv (evalP P) (evalP (mobS s P)) :=
    u0DeclEquiv_cubePull_zero hP h0 h7 (g := ((1 : K), 0, s, 1)) (by simp [gdet]) one_ne_zero
  have hP' : PolyMA (mobS s P) := polyMA_cubePull _ _
  have h0e : cf P ∅ = 0 := by rw [← eval_zero_eq_cf hP, h0]
  refine ⟨⟨hP', (genericAgree_iff_of_u0DeclEquiv he).mp hG, ?_, ?_, hp, hq, hr⟩, he⟩
  · rw [eval_zero_eq_cf hP', coeff_mobS, cfM_empty, h0e]
  · funext v
    rw [grad_zero_eq_coeff, ← cf, coeff_mobS, cfM_singleton, h0e, mul_zero, add_zero, cf,
      ← grad_zero_eq_coeff, hgrad]

/-! ## Agreement in low degree -/

/-- Multi-affine polynomials with the same coefficients on supports of size `≤ n` have the same
homogeneous parts of degree `≤ n`. -/
theorem hcomp_eq_of_cf {P P' : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hP' : PolyMA P') {n : ℕ}
    (h : ∀ T : Finset (Fin 8), T.card ≤ n → cf P T = cf P' T) :
    ∀ k ≤ n, homogeneousComponent k P = homogeneousComponent k P' := by
  intro k hk
  ext m
  rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
  split_ifs with hm
  · by_cases hsq : ∀ v, m v ≤ 1
    · rw [← Multiaffine.squarefreeExponent_support_eq m hsq]
      refine h _ ?_
      have : m.degree = m.support.card := by
        rw [Finsupp.degree_eq_sum, ← Finset.sum_subset (Finset.subset_univ m.support)
          (fun v _ hv ↦ by simpa using hv)]
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have := hsq v; have := Finsupp.mem_support_iff.mp hv; omega
      omega
    · push_neg at hsq
      obtain ⟨v, hv⟩ := hsq
      have hz : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → R.coeff m = 0 := fun R hR ↦ by
        by_contra hne
        have := (monomial_le_degreeOf v (mem_support_iff.mpr hne)).trans (hR v)
        omega
      rw [hz P hP, hz P' hP']
  · rfl

/-- The truncated evaluation. -/
def truncEval (n : ℕ) (P : MvPolynomial (Fin 8) K) (x : Fin 8 → K) : K :=
  ∑ T : Finset (Fin 8), (if T.card ≤ n then cf P T else 0) * ∏ v ∈ T, x v

theorem cf_eq_of_truncEval [Infinite K] {P P' : MvPolynomial (Fin 8) K} {n : ℕ}
    (h : ∀ x, truncEval n P x = truncEval n P' x) :
    ∀ T : Finset (Fin 8), T.card ≤ n → cf P T = cf P' T := by
  have hpoly : Multiaffine.polynomial (fun T ↦ if T.card ≤ n then cf P T else 0) =
      Multiaffine.polynomial (fun T ↦ if T.card ≤ n then cf P' T else 0) :=
    MvPolynomial.funext fun x ↦ by
      rw [Multiaffine.eval_polynomial, Multiaffine.eval_polynomial]
      exact h x
  intro T hT
  have := congrFun (Multiaffine.polynomial_injective hpoly) T
  simpa [hT] using this

/-- The truncated evaluation of a rule of degree `≤ n` is its evaluation. -/
theorem truncEval_eq_eval {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {n : ℕ}
    (hd : P.totalDegree ≤ n) (x : Fin 8 → K) : truncEval n P x = MvPolynomial.eval x P := by
  rw [truncEval, eval_eq_sum_coeff hP]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  split_ifs with hT
  · rfl
  · have : cf P T = 0 := by
      by_contra hne
      have h1 := le_totalDegree (mem_support_iff.mpr hne)
      have h2 : (Multiaffine.squarefreeExponent T).sum (fun _ e ↦ e) = T.card := by
        rw [Finsupp.sum, Multiaffine.squarefreeExponent_support, Finset.card_eq_sum_ones]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        simp [Multiaffine.squarefreeExponent_apply, hv]
      omega
    simp only [cf] at this
    rw [this]

/-- The truncated evaluation by card blocks. -/
theorem truncEval_three (P : MvPolynomial (Fin 8) K) (x : Fin 8 → K) :
    truncEval 3 P x = ∑ k ∈ Finset.range 4, ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = k),
      cf P T * ∏ v ∈ T, x v := by
  rw [truncEval, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range 9)
    (fun T _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using T.card_le_univ)))]
  rw [show Finset.range 9 = Finset.range 4 ∪ Finset.Ico 4 9 by
    ext; simp; omega, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro a ha hb; simp at ha hb; omega)]
  rw [Finset.sum_eq_zero (s := Finset.Ico 4 9) (fun k hk ↦ Finset.sum_eq_zero fun T hT ↦ by
    rw [(Finset.mem_filter.mp hT).2, if_neg (by simp at hk; omega), zero_mul]), add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun T hT ↦ ?_
  rw [(Finset.mem_filter.mp hT).2, if_pos (by simp at hk; omega)]

end

end IntegrableSystems.CubeType.O2Thm5Normal
