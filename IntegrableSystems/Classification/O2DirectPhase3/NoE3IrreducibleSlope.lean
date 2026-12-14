/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.NoE3Face
public import IntegrableSystems.Classification.O2DirectPhase3.FaceLemmaAlg
public import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# The NoE3 slope is irreducible

The pair determinant is the multilinear commutator used in arithmetic
read-once formula theory (Shpilka–Volkovich 2014, §2.2). Factors of a
multiaffine polynomial have disjoint variable sets; a pair crossing two
factors has zero commutator. Thus NoE3All implies that the output slope
is irreducible and contains all seven input coordinates.

This is a structural consequence of existing Branch B hypotheses, not
closure of the face-type or diagonal-root obligations.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.NoE3IrreducibleSlope

open Function Finset MvPolynomial O2Direct ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-- The commutator is the familiar second derivative minor. -/
theorem pairDet_eq_hessian {Q : MvPolynomial (Fin 8) K} {u v : Fin 8}
    (hu : Q.degreeOf u ≤ 1) (huv : u ≠ v) :
    pairDet u v Q = Q * pderiv v (pderiv u Q) - pderiv u Q * pderiv v Q := by
  have h := eq_pderiv_mul_X_add_of_deg_le_one hu
  have hd := congrArg (pderiv v) h
  simp only [map_add, pderiv_mul, pderiv_X_of_ne huv, mul_zero, add_zero] at hd
  unfold pairDet
  linear_combination -(pderiv v (pderiv u Q)) * h + pderiv u Q * hd

/-- A pair crossing two variable-disjoint factors has zero commutator. -/
theorem pairDet_mul_separated {R S : MvPolynomial (Fin 8) K} {u v : Fin 8}
    (hMA : (R * S).degreeOf u ≤ 1) (huv : u ≠ v)
    (huS : pderiv u S = 0) (hvR : pderiv v R = 0) : pairDet u v (R * S) = 0 := by
  rw [pairDet_eq_hessian hMA huv]
  have huvR : pderiv v (pderiv u R) = 0 := by rw [MvPolynomial.pderiv_comm v u, hvR, map_zero]
  simp only [pderiv_mul, huS, hvR, huvR, map_zero, mul_zero, zero_mul, zero_add, add_zero]
  ring

/-- A nonzero nonunit polynomial has an active variable. -/
theorem exists_active_of_nonunit {Q : MvPolynomial (Fin 8) K} (hQ : Q ≠ 0) (hu : ¬ IsUnit Q) :
    ∃ i, i ∈ Q.vars := by
  by_contra hn
  have hv : Q.vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by simpa using hn)
  have he : Q = C (Q.coeff 0) := MvPolynomial.vars_eq_empty_iff_eq_C.mp hv
  have hc : Q.coeff 0 ≠ 0 := by intro hz; exact hQ (by rw [he, hz, C_0])
  exact hu (he ▸ (isUnit_iff_ne_zero.mpr hc).map C)

/-- Multi-affinity forces the variable supports of two nonzero factors to be disjoint. -/
theorem factors_disjoint {Q R S : MvPolynomial (Fin 8) K} (hMA : PolyMA Q)
    (hR : R ≠ 0) (hS : S ≠ 0) (h : Q = R * S) : Disjoint R.vars S.vars := by
  apply Finset.disjoint_left.mpr
  intro i hiR hiS
  have hd := hMA i
  rw [h, MvPolynomial.degreeOf_mul_eq hR hS] at hd
  have hr := mem_vars_iff_degreeOf_ne_zero.mp hiR
  have hs := mem_vars_iff_degreeOf_ne_zero.mp hiS
  omega

/-- Complete nonzero commutators on the seven inputs force irreducibility. -/
theorem irreducible_of_complete_pairs {Q : MvPolynomial (Fin 8) K}
    (hMA : PolyMA Q) (h7 : 7 ∉ Q.vars)
    (hp : ∀ u v : Fin 8, u ≠ 7 → v ≠ 7 → u ≠ v → pairDet u v Q ≠ 0) : Irreducible Q := by
  have hQ : Q ≠ 0 := by intro hz; exact hp 0 1 (by decide) (by decide) (by decide) (by simp [hz, pairDet])
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨_, _, he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    exact hp 0 1 (by decide) (by decide) (by decide) (by rw [he]; simp [pairDet, evalVarZero])
  · intro R S h
    by_contra hnon
    push Not at hnon
    have hR : R ≠ 0 := by intro hz; exact hQ (by rw [h, hz, zero_mul])
    have hS : S ≠ 0 := by intro hz; exact hQ (by rw [h, hz, mul_zero])
    obtain ⟨u, hu⟩ := exists_active_of_nonunit hR hnon.1
    obtain ⟨v, hv⟩ := exists_active_of_nonunit hS hnon.2
    have hdis := factors_disjoint hMA hR hS h
    have huS : u ∉ S.vars := fun hs ↦ (Finset.disjoint_left.mp hdis) hu hs
    have hvR : v ∉ R.vars := fun hr ↦ (Finset.disjoint_left.mp hdis) hr hv
    have huv : u ≠ v := by intro he; subst v; exact huS hv
    have hdeg7 : Q.degreeOf 7 = 0 := by simpa only [mem_vars_iff_degreeOf_ne_zero, not_not] using h7
    have hsum7 : R.degreeOf 7 + S.degreeOf 7 = 0 := by
      rw [h, MvPolynomial.degreeOf_mul_eq hR hS] at hdeg7
      exact hdeg7
    have hu7 : u ≠ 7 := by intro he; subst u; have hh := mem_vars_iff_degreeOf_ne_zero.mp hu; omega
    have hv7 : v ≠ 7 := by intro he; subst v; have hh := mem_vars_iff_degreeOf_ne_zero.mp hv; omega
    apply hp u v hu7 hv7 huv
    rw [h]
    exact pairDet_mul_separated (by rw [← h]; exact hMA u) huv
      (pderiv_eq_zero_of_notMem_vars huS) (pderiv_eq_zero_of_notMem_vars hvR)

/-- An active affine coordinate has a nonzero formal derivative over any field. -/
theorem derivative_ne_zero_of_active {Q : MvPolynomial (Fin 8) K} {u : Fin 8}
    (hMA : Q.degreeOf u ≤ 1) (hu : u ∈ Q.vars) : pderiv u Q ≠ 0 := by
  intro hz
  have he := eq_pderiv_mul_X_add_of_deg_le_one hMA
  rw [hz, zero_mul, zero_add] at he
  exact notMem_vars_evalVarZero u Q (he ▸ hu)

/-- Irreducibility makes every commutator between two active coordinates nonzero. -/
theorem pairDet_ne_zero_of_irreducible {Q : MvPolynomial (Fin 8) K}
    (hirr : Irreducible Q) (hMA : PolyMA Q) {u v : Fin 8}
    (hu : u ∈ Q.vars) (hv : v ∈ Q.vars) (huv : u ≠ v) : pairDet u v Q ≠ 0 := by
  intro hz
  rw [pairDet_eq_hessian (hMA u) huv] at hz
  have hdiv : Q ∣ pderiv u Q * pderiv v Q :=
    ⟨pderiv v (pderiv u Q), (sub_eq_zero.mp hz).symm⟩
  rcases hirr.prime.dvd_mul.mp hdiv with h | h
  · exact FaceLemmaAux.not_dvd_pderiv_self (derivative_ne_zero_of_active (hMA u) hu) h
  · exact FaceLemmaAux.not_dvd_pderiv_self (derivative_ne_zero_of_active (hMA v) hv) h

/-- NoE3All makes the actual output slope irreducible. No characteristic assumption is needed. -/
theorem slope_irreducible {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (hN : NoE3All P) :
    Irreducible (pderiv 7 P) := by
  exact irreducible_of_complete_pairs
    (fun i ↦ (degreeOf_pderiv_le_self 7 i P).trans (hMA i))
    (notMem_vars_pderiv_of_deg_le_one (hMA 7)) hN

/-- NoE3All makes every input coordinate active in the output slope. -/
theorem slope_vars {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (hN : NoE3All P) :
    (pderiv 7 P).vars = univ.erase 7 := by
  ext u
  constructor
  · intro hu
    exact mem_erase.mpr ⟨fun he ↦ notMem_vars_pderiv_of_deg_le_one (hMA 7) (he ▸ hu), mem_univ u⟩
  · intro hu
    have hu7 := (mem_erase.mp hu).1
    by_contra hfree
    have hd := pderiv_eq_zero_of_notMem_vars hfree
    by_cases hu0 : u = 0
    · subst u
      exact hN 0 1 (by decide) (by decide) (by decide) (by simp [pairDet, hd])
    · exact hN u 0 hu7 (by decide) hu0 (by simp [pairDet, hd])

/-- Exact interpretation of NoE3All: the slope is irreducible with all seven inputs active. -/
theorem noE3All_iff_irreducible_full_slope {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) :
    NoE3All P ↔ Irreducible (pderiv 7 P) ∧ (pderiv 7 P).vars = univ.erase 7 := by
  constructor
  · intro hN
    exact ⟨slope_irreducible hMA hN, slope_vars hMA hN⟩
  · rintro ⟨hirr, hvars⟩ u v hu7 hv7 huv
    apply pairDet_ne_zero_of_irreducible hirr
      (fun i ↦ (degreeOf_pderiv_le_self 7 i P).trans (hMA i))
      (by rw [hvars]; simp [hu7]) (by rw [hvars]; simp [hv7]) huv

end

end IntegrableSystems.CubeType.O2DirectPhase3.NoE3IrreducibleSlope
