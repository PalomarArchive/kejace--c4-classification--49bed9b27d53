/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.DiagRootLinear

/-!
# Polynomial sections for the diagonal-root argument

Fixing the even variables produces multi-affine polynomials in the odd variables.
Boolean interpolation reconstructs the original polynomial from these sections.
These are standard interpolation facts, separate from the open dimension bound
for the space satisfying three diagonal-root identities.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.DiagRootLinear

open Function Finset MvPolynomial ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-- Fix the coordinates in `T` at `z`, keeping the other coordinates free. -/
def freezeVec (T : Finset (Fin 8)) (z x : Fin 8 → K) : Fin 8 → K :=
  fun j ↦ if j ∈ T then z j else x j

/-- Substitution fixing a set of coordinates at scalar values. -/
def freezePoly (T : Finset (Fin 8)) (z : Fin 8 → K) :
    MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
  aeval fun j ↦ if j ∈ T then C (z j) else X j

/-- Evaluating a section is evaluation at the corresponding fixed coordinates. -/
theorem eval_freezePoly (T : Finset (Fin 8)) (z x : Fin 8 → K)
    (P : MvPolynomial (Fin 8) K) :
    eval x (freezePoly T z P) = eval (freezeVec T z x) P := by
  rw [freezePoly, aeval_eq_bind₁]
  change eval₂Hom (RingHom.id K) x _ = eval₂Hom (RingHom.id K) (freezeVec T z x) P
  rw [eval₂Hom_bind₁]
  congr 2
  funext j
  by_cases hj : j ∈ T <;> simp [freezeVec, hj]

omit [Field K] in
/-- Updating a coordinate which has been fixed has no effect. -/
theorem freezeVec_update_mem {T : Finset (Fin 8)} {i : Fin 8} (hi : i ∈ T)
    (z x : Fin 8 → K) (y : K) : freezeVec T z (update x i y) = freezeVec T z x := by
  ext j
  by_cases hj : j ∈ T
  · simp [freezeVec, hj]
  · simp [freezeVec, hj, update_of_ne (show j ≠ i by rintro rfl; exact hj hi)]

omit [Field K] in
/-- Updating an unfixed coordinate commutes with taking the section. -/
theorem freezeVec_update_notMem {T : Finset (Fin 8)} {i : Fin 8} (hi : i ∉ T)
    (z x : Fin 8 → K) (y : K) :
    freezeVec T z (update x i y) = update (freezeVec T z x) i y := by
  ext j
  by_cases hj : j = i
  · subst j; simp [freezeVec, hi]
  · simp [freezeVec, update_of_ne hj]

/-- Fixing any collection of coordinates preserves functional multi-affinity. -/
theorem multiAffine_freeze {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (T : Finset (Fin 8)) (z : Fin 8 → K) :
    MultiAffine (fun x ↦ Q (freezeVec T z x)) := by
  intro x i y
  by_cases hi : i ∈ T
  · simp only [freezeVec_update_mem hi, sub_self, mul_zero, add_zero]
  · simp only [freezeVec_update_notMem hi]
    exact hQ _ i y

/-- Fixing coordinates preserves polynomial multi-affinity over an infinite field. -/
theorem polyMA_freezePoly [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (T : Finset (Fin 8)) (z : Fin 8 → K) : PolyMA (freezePoly T z P) := by
  obtain ⟨R, hR, hReval⟩ := exists_polyMA_evalP_of_multiAffine
    (multiAffine_freeze (multiAffine_evalP hP) T z)
  have heq : freezePoly T z P = R := MvPolynomial.funext fun x ↦ by
    rw [eval_freezePoly]
    exact (congrFun hReval x).symm
  exact heq ▸ hR

/-- A section contains only the original variables that were not fixed. -/
theorem vars_freezePoly_subset (T : Finset (Fin 8)) (z : Fin 8 → K)
    (P : MvPolynomial (Fin 8) K) : (freezePoly T z P).vars ⊆ P.vars \ T := by
  apply vars_aeval_sub
  intro j hj
  by_cases hjT : j ∈ T <;> simp [hjT, hj]

/-- The Boolean interpolation weight of a vertex on a block of variables. -/
def boolWeight (T S : Finset (Fin 8)) : MvPolynomial (Fin 8) K :=
  ∏ j ∈ T, if j ∈ S then X j else 1 - X j

/-- Each interpolation weight is multi-affine and supported on its block. -/
theorem boolWeight_mem_block (T S : Finset (Fin 8)) :
    boolWeight (K := K) T S ∈ blockMA T := by
  constructor
  · intro w
    refine (degreeOf_prod_le w T _).trans
      ((Finset.sum_le_sum (g := fun j ↦ if w = j then 1 else 0) fun j _ ↦ ?_).trans ?_)
    · show degreeOf w (if j ∈ S then X j else 1 - X j : MvPolynomial (Fin 8) K) ≤
        if w = j then 1 else 0
      by_cases hj : j ∈ S
      · simp [hj, degreeOf_X]
      · simpa [hj, degreeOf_X, eq_comm] using
          (degreeOf_sub_le w (1 : MvPolynomial (Fin 8) K) (X j))
    · by_cases hw : w ∈ T <;> simp [hw]
  · refine (vars_prod _).trans ?_
    intro w hw
    obtain ⟨j, hj, hw⟩ := Finset.mem_biUnion.mp hw
    have hvar : (if j ∈ S then X j else 1 - X j : MvPolynomial (Fin 8) K).vars ⊆ {j} := by
      by_cases hjS : j ∈ S
      · simp [hjS]
      · simp [hjS]
    have := Finset.mem_singleton.mp (hvar hw)
    simpa [this] using hj

/-- Product form of a Boolean weight when the chosen vertex lies in the block. -/
theorem boolWeight_eq_prod {T S : Finset (Fin 8)} (hS : S ⊆ T) :
    boolWeight (K := K) T S = (∏ j ∈ S, X j) * ∏ j ∈ T \ S, (1 - X j) := by
  rw [boolWeight, Finset.prod_ite]
  congr 1
  · congr 1
    ext j
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hj ↦ ⟨hS hj, hj⟩⟩
  · rw [Finset.sdiff_eq_filter]

/-- Partial Boolean interpolation of a multi-affine function. This exposes the
same subset induction used by `CubeTypeCertificates.interp_aux`. -/
theorem multiAffine_partial_bool {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q)
    (T : Finset (Fin 8)) (x : Fin 8 → K) :
    Q x = ∑ S ∈ T.powerset, Q (freezeVec T (boolVec S) x) *
      ((∏ j ∈ S, x j) * ∏ j ∈ T \ S, (1 - x j)) := by
  induction T using Finset.induction_on generalizing x with
  | empty =>
    have hz : freezeVec ∅ (boolVec ∅) x = x := by ext j; simp [freezeVec]
    simp [hz]
  | @insert a T ha ih =>
    rw [ih x, Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
    have hrep : freezeVec T (boolVec S) x = update (freezeVec T (boolVec S) x) a (x a) := by
      rw [eq_comm, update_eq_self_iff]; simp [freezeVec, ha]
    have h0 : update (freezeVec T (boolVec S) x) a 0 =
        freezeVec (insert a T) (boolVec S) x := by
      ext j
      by_cases hj : j = a
      · subst j; simp [freezeVec, boolVec, haS]
      · simp [freezeVec, boolVec, hj]
    have h1 : update (freezeVec T (boolVec S) x) a 1 =
        freezeVec (insert a T) (boolVec (insert a S)) x := by
      ext j
      by_cases hj : j = a
      · subst j; simp [freezeVec, boolVec]
      · simp [freezeVec, boolVec, hj]
    have hd1 : insert a T \ S = insert a (T \ S) :=
      Finset.insert_sdiff_of_notMem _ haS
    have hd2 : insert a T \ insert a S = T \ S := by
      rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem ha]
    rw [hrep, hQ, h0, h1, hd1, hd2, Finset.prod_insert haS,
      Finset.prod_insert (fun h ↦ ha (Finset.mem_sdiff.mp h).1)]
    ring

/-- Boolean sections reconstruct a multi-affine polynomial on any chosen block. -/
theorem eq_sum_bool_sections [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (T : Finset (Fin 8)) :
    P = ∑ S ∈ T.powerset, boolWeight T S * freezePoly T (boolVec S) P := by
  apply MvPolynomial.funext
  intro x
  rw [map_sum]
  change evalP P x = _
  rw [multiAffine_partial_bool (multiAffine_evalP hP) T x]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [map_mul, eval_freezePoly, boolWeight_eq_prod (Finset.mem_powerset.mp hS)]
  simp [evalP, map_prod, mul_comm]

/-- An injective two-coordinate map on a space containing the odd-variable
Boolean sections gives the parity-rank conclusion for the original rule. -/
theorem parityRankLE2_of_sections_injective_pair [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (T : Submodule K (MvPolynomial (Fin 8) K)) (hT : T ≤ blockMA oddSlots)
    (hsections : ∀ S : Finset (Fin 8), freezePoly evenSlots (boolVec S) P ∈ T)
    (f : T →ₗ[K] K × K) (hf : Function.Injective f) : ParityRankLE2 P := by
  exact parityRankLE2_of_sum_injective_pair evenSlots.powerset T hT
    (fun S ↦ ⟨boolWeight evenSlots S, boolWeight_mem_block _ _⟩)
    (fun S ↦ ⟨freezePoly evenSlots (boolVec S) P, hsections S⟩)
    f hf (eq_sum_bool_sections hP evenSlots)

/-- Freezing coordinates away from `i` commutes with differentiation in `i`. -/
theorem freezePoly_pderiv {T : Finset (Fin 8)} {i : Fin 8} (hi : i ∉ T)
    (z : Fin 8 → K) (P : MvPolynomial (Fin 8) K) :
    freezePoly T z (pderiv i P) = pderiv i (freezePoly T z P) := by
  apply aeval_pderiv_comm (by simp [hi])
  intro j hji
  by_cases hj : j ∈ T <;> simp [hj, hji]

/-- Freezing coordinates away from `i` commutes with setting `i` to zero. -/
theorem evalVarZero_freezePoly {T : Finset (Fin 8)} {i : Fin 8} (hi : i ∉ T)
    (z : Fin 8 → K) (P : MvPolynomial (Fin 8) K) :
    O2Direct.evalVarZero i (freezePoly T z P) = freezePoly T z (O2Direct.evalVarZero i P) := by
  apply evalVarZero_aeval_comm (by simp [hi])
  intro j hji
  by_cases hj : j ∈ T <;> simp [hj, O2Direct.evalVarZero, update_of_ne hji]

/-- Root-surface identities survive scalar specialization away from their three slots. -/
theorem vanishOnDiagRoot_freezePoly {P : MvPolynomial (Fin 8) K}
    {g : K × K × K × K} {u v : Fin 8} {n d : Polynomial K}
    (h : VanishOnDiagRoot P g u v n d) {T : Finset (Fin 8)}
    (huT : u ∉ T) (hvT : v ∉ T) (h7T : (7 : Fin 8) ∉ T) (z : Fin 8 → K) :
    VanishOnDiagRoot (freezePoly T z P) g u v n d := by
  intro x a hu hg
  rw [← freezePoly_pderiv h7T, evalVarZero_freezePoly h7T, eval_freezePoly, eval_freezePoly]
  exact h (freezeVec T z x) a (by simpa [freezeVec, huT] using hu)
    (by simpa [freezeVec, hvT] using hg)

/-- A common divisor of every Boolean section divides the original polynomial. -/
theorem dvd_of_dvd_bool_sections [Infinite K] {P D : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (T : Finset (Fin 8))
    (hD : ∀ S : Finset (Fin 8), D ∣ freezePoly T (boolVec S) P) : D ∣ P := by
  rw [eq_sum_bool_sections hP T]
  exact Finset.dvd_sum fun S _ ↦ dvd_mul_of_dvd_right (hD S) _

/-- If every section omits an unfixed variable, so does the original polynomial. -/
theorem notMem_vars_of_bool_sections [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (T : Finset (Fin 8)) {j : Fin 8} (hj : j ∉ T)
    (hsections : ∀ S : Finset (Fin 8), j ∉ (freezePoly T (boolVec S) P).vars) :
    j ∉ P.vars := by
  rw [eq_sum_bool_sections hP T]
  intro h
  obtain ⟨S, _, hS⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ h)
  rcases Finset.mem_union.mp (vars_mul _ _ hS) with he | ho
  · exact hj ((boolWeight_mem_block T S).2 he)
  · exact hsections S ho

/-- A divisor of an irreducible polynomial which misses one of its variables is a unit. -/
theorem isUnit_of_dvd_irreducible_of_missing_var {P D : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hD : D ∣ P) {j : Fin 8}
    (hjP : j ∈ P.vars) (hjD : j ∉ D.vars) : IsUnit D := by
  by_contra hn
  obtain ⟨R, hR⟩ := hD
  obtain ⟨c, _, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp
    ((hirr.isUnit_or_isUnit hR).resolve_left hn)
  rw [hR, hc] at hjP
  apply hjD
  simpa using vars_mul D (C c) hjP

end

end IntegrableSystems.CubeType.O2DirectPhase3.DiagRootLinear
