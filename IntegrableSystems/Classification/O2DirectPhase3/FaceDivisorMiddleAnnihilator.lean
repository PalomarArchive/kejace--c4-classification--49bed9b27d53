/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleAffineDescent
public import IntegrableSystems.Classification.O2DirectPhase3.CoprimePairBounds

/-!
# The original middle-face annihilator and affine face equation

A descended private pair produces the literal nonzero annihilator
b(X2,X4) B+a(X2,X4) A. The original h divides it, so h is multiaffine
and has degree exactly one in its active slot5. No transferred graph
association is assumed, and no singular first-upper branch is discarded.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial O2Direct O2DirectPhase2 FaceLemmaAux DiagTypeAux

noncomputable section

/-- Literal embedding of the two private coordinates `(X₂, X₄)` into the cube slots `Fin 8`. -/
def middlePrivatePairEmbed : Fin 2 → Fin 8 := ![2, 4]

theorem middlePrivatePairEmbed_injective : Injective middlePrivatePairEmbed := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [middlePrivatePairEmbed] at hij ⊢

variable {K : Type*} [Field K]

/-- The face-divisor annihilator `Q(P, a, b) = b(X₂, X₄) * B + a(X₂, X₄) * A` in `K[Fin 8]`. -/
def middleFaceAnnihilator (P : MvPolynomial (Fin 8) K) (a b : MvPolynomial (Fin 2) K) :
    MvPolynomial (Fin 8) K :=
  rename middlePrivatePairEmbed b * evalVarZero 7 P + rename middlePrivatePairEmbed a * pderiv 7 P

private theorem degreeOf_eq_zero_of_notMem_vars {p : MvPolynomial (Fin 8) K} {v : Fin 8}
    (hv : v ∉ p.vars) : p.degreeOf v = 0 := by
  simpa only [mem_vars_iff_degreeOf_ne_zero, not_not] using hv

private theorem one_le_degreeOf_of_mem_vars {p : MvPolynomial (Fin 8) K} {v : Fin 8}
    (hv : v ∈ p.vars) : 1 ≤ p.degreeOf v := by
  exact Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp hv)

/-- Renamed two-variable coefficients omit every cube slot other than `2` and `4`. -/
theorem notMem_vars_rename_middlePrivatePairEmbed (g : MvPolynomial (Fin 2) K)
    {v : Fin 8} (hv2 : v ≠ 2) (hv4 : v ≠ 4) :
    v ∉ (rename middlePrivatePairEmbed g).vars := by
  intro hm
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename middlePrivatePairEmbed g hm)
  fin_cases i
  · exact hv2 hi.symm
  · exact hv4 hi.symm

namespace Context

variable {L : Type*} [Field L] [Algebra K L] (C : Context K L)

/-- Placing a `middlePrivatePairEmbed`-renamed polynomial on lower cube `2` evaluates it at
`C.middleLowerTwoPair = ![C.ψ (X 3), C.ψ (X 6)]`. -/
theorem psi_rename_faceMap_two_middlePrivatePairEmbed (g : MvPolynomial (Fin 2) K) :
    C.ψ (rename (faceMap 2) (rename middlePrivatePairEmbed g)) = aeval C.middleLowerTwoPair g := by
  change ((C.ψ.comp (rename (faceMap 2))).comp (rename middlePrivatePairEmbed)) g =
    aeval C.middleLowerTwoPair g
  congr 1
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  fin_cases i <;> simp [middlePrivatePairEmbed, middleLowerTwoPair, faceMap]

/-- **Endpoint 1 (divisibility):** A rational presentation of the lower root `C.root P 2` in
`C.middleLowerTwoPair` with surviving lower slope and denominator makes `h` divide
`middleFaceAnnihilator P a b`. -/
theorem dvd_middleFaceAnnihilator_of_root_eq [Infinite K]
    {P h : MvPolynomial (Fin 8) K} {a b : MvPolynomial (Fin 2) K}
    (hMA : PolyMA P) (hC : C.h = rename (faceMap 1) h)
    (hs : h.vars ⊆ {0, 1, 3, 5})
    (ha : C.aL P 2 ≠ 0) (hb : aeval C.middleLowerTwoPair b ≠ 0)
    (hroot : C.root P 2 = aeval C.middleLowerTwoPair a / aeval C.middleLowerTwoPair b) :
    h ∣ middleFaceAnnihilator P a b := by
  have hcross : aeval C.middleLowerTwoPair b * C.bL P 2 +
      aeval C.middleLowerTwoPair a * C.aL P 2 = 0 := by
    rw [Context.root, div_eq_div_iff ha hb] at hroot
    linear_combination -hroot
  have hpsi : C.ψ (rename (faceMap 2) (middleFaceAnnihilator P a b)) = 0 := by
    simp only [middleFaceAnnihilator, map_add, map_mul]
    rw [C.psi_rename_faceMap_two_middlePrivatePairEmbed b,
      C.psi_rename_faceMap_two_middlePrivatePairEmbed a,
      ← lowerB_eq_rename hMA, ← lowerA_eq_rename hMA]
    exact hcross
  have hdvd : rename (faceMap 2) h ∣ rename (faceMap 2) (middleFaceAnnihilator P a b) := by
    rw [← middleFace_rename_eq hs, ← hC, ← C.psi_eq_zero]
    exact hpsi
  exact dvd_of_rename_dvd_rename (faceMap_injective 2) hdvd

end Context

/-- **Endpoint 2 (nonvanishing):** For an irreducible, full-support, multi-affine `P` and any
nonzero `b`, the annihilator `middleFaceAnnihilator P a b` is nonzero. No coprimality or degree
hypothesis on `a, b` is needed. -/
theorem middleFaceAnnihilator_ne_zero {P : MvPolynomial (Fin 8) K}
    {a b : MvPolynomial (Fin 2) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ) (hb : b ≠ 0) :
    middleFaceAnnihilator P a b ≠ 0 := by
  intro hQ
  have hp0 : ∀ g : MvPolynomial (Fin 2) K, pderiv 0 (rename middlePrivatePairEmbed g) = 0 := fun g ↦
    pderiv_eq_zero_of_notMem_vars
      (notMem_vars_rename_middlePrivatePairEmbed g (by decide) (by decide))
  have hdQ : rename middlePrivatePairEmbed b * pderiv 0 (evalVarZero 7 P) +
      rename middlePrivatePairEmbed a * pderiv 0 (pderiv 7 P) = 0 := by
    have h0 := congrArg (pderiv 0) hQ
    rw [middleFaceAnnihilator, map_add, Derivation.leibniz, Derivation.leibniz, hp0 b, hp0 a,
      map_zero] at h0
    simpa only [smul_eq_mul, mul_zero, add_zero] using h0
  have hdet : rename middlePrivatePairEmbed b * splitDet P 0 = 0 := by
    rw [splitDet]
    dsimp only [middleFaceAnnihilator] at hQ
    linear_combination pderiv 7 P * hdQ - pderiv 0 (pderiv 7 P) * hQ
  have hb' : rename middlePrivatePairEmbed b ≠ 0 := fun h0 ↦
    hb (rename_injective _ middlePrivatePairEmbed_injective (by rw [h0, map_zero]))
  exact (mul_eq_zero.mp hdet).elim hb' (splitDet_ne_zero_of_irrFull hP hMA hvars (by decide))

/-- Every variable outside `{2, 4}` has degree at most `1` in `middleFaceAnnihilator P a b`. -/
theorem degreeOf_middleFaceAnnihilator_le_one_of_ne {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (a b : MvPolynomial (Fin 2) K)
    {v : Fin 8} (hv2 : v ≠ 2) (hv4 : v ≠ 4) :
    (middleFaceAnnihilator P a b).degreeOf v ≤ 1 := by
  have hb0 : (rename middlePrivatePairEmbed b).degreeOf v = 0 :=
    degreeOf_eq_zero_of_notMem_vars (notMem_vars_rename_middlePrivatePairEmbed b hv2 hv4)
  have ha0 : (rename middlePrivatePairEmbed a).degreeOf v = 0 :=
    degreeOf_eq_zero_of_notMem_vars (notMem_vars_rename_middlePrivatePairEmbed a hv2 hv4)
  have hB : (evalVarZero 7 P).degreeOf v ≤ 1 := by
    rw [evalVarZero_eq_evalSetZero]
    exact (degreeOf_evalSetZero_le _ _ _).trans (hMA v)
  have hA : (pderiv 7 P).degreeOf v ≤ 1 :=
    (degreeOf_pderiv_le_self 7 v P).trans (hMA v)
  rw [middleFaceAnnihilator]
  refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_mul_le v _ _).trans (by rw [hb0, zero_add]; exact hB)
  · exact (degreeOf_mul_le v _ _).trans (by rw [ha0, zero_add]; exact hA)

/-- **Endpoint 3a (annihilator face degrees):** For every `v ∈ {0, 1, 3, 5}`,
`(middleFaceAnnihilator P a b).degreeOf v ≤ 1`. -/
theorem degreeOf_middleFaceAnnihilator_le_one {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (a b : MvPolynomial (Fin 2) K)
    {v : Fin 8} (hv : v ∈ ({0, 1, 3, 5} : Finset (Fin 8))) :
    (middleFaceAnnihilator P a b).degreeOf v ≤ 1 := by
  have hv2 : v ≠ 2 := fun h ↦ by
    subst h
    exact (by decide : (2 : Fin 8) ∉ ({0, 1, 3, 5} : Finset (Fin 8))) hv
  have hv4 : v ≠ 4 := fun h ↦ by
    subst h
    exact (by decide : (4 : Fin 8) ∉ ({0, 1, 3, 5} : Finset (Fin 8))) hv
  exact degreeOf_middleFaceAnnihilator_le_one_of_ne hMA a b hv2 hv4

/-- **Endpoint 3b (multi-affinity of `h`):** A divisor `h` supported on `{0, 1, 3, 5}` of a
nonzero `middleFaceAnnihilator P a b` is multi-affine. -/
theorem middle_polyMA_of_dvd_annihilator {P h : MvPolynomial (Fin 8) K}
    {a b : MvPolynomial (Fin 2) K}
    (hMA : PolyMA P) (hs : h.vars ⊆ {0, 1, 3, 5})
    (hdvd : h ∣ middleFaceAnnihilator P a b) (hQ : middleFaceAnnihilator P a b ≠ 0) :
    PolyMA h := by
  intro v
  by_cases hv : v ∈ h.vars
  · exact (CoprimePairBounds.degreeOf_le_of_dvd hdvd hQ v).trans
      (degreeOf_middleFaceAnnihilator_le_one hMA a b (hs hv))
  · rw [degreeOf_eq_zero_of_notMem_vars hv]
    exact Nat.zero_le 1

/-- Any multi-affine polynomial in which slot `5` is active has `X₅`-degree exactly `1`. -/
theorem middle_degreeOf_five_eq_one_of_polyMA {h : MvPolynomial (Fin 8) K}
    (hMA : PolyMA h) (h5 : (5 : Fin 8) ∈ h.vars) :
    h.degreeOf 5 = 1 :=
  le_antisymm (hMA 5) (one_le_degreeOf_of_mem_vars h5)

/-- **Endpoint 3c (`X₅`-degree of `h`):** If `5 ∈ h.vars` and `h` divides a nonzero
`middleFaceAnnihilator P a b` with `h.vars ⊆ {0, 1, 3, 5}`, then `h.degreeOf 5 = 1`. -/
theorem middle_degreeOf_five_eq_one_of_dvd_middleFaceAnnihilator {P h : MvPolynomial (Fin 8) K}
    {a b : MvPolynomial (Fin 2) K}
    (hMA : PolyMA P) (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hdvd : h ∣ middleFaceAnnihilator P a b) (hQ : middleFaceAnnihilator P a b ≠ 0) :
    h.degreeOf 5 = 1 :=
  middle_degreeOf_five_eq_one_of_polyMA (middle_polyMA_of_dvd_annihilator hMA hs hdvd hQ) h5

namespace Context
variable {L : Type*} [Field L] [Algebra K L] (C : Context K L)

/-- The actual regular middle branch forces the original face to be multiaffine and linear in5. -/
theorem middle_face_degree_of_upperOne_slope [IsAlgClosed K] [CharZero L]
    {P h : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hC : C.h = rename (faceMap 1) h)
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hd : h ∣ splitDet P 6)
    (hA : aeval (C.upN P 0) (pderiv 7 P) ≠ 0) : PolyMA h ∧ h.degreeOf 5 = 1 := by
  obtain ⟨a, b, hb0, hb, hr⟩ := C.middle_lowerTwo_base_quotient_of_upperOne_slope
    hP hMA hvars hGA hC hs h5 hirr hNo hd hA
  have ha := C.middle_lower_slopes_ne_of_factor hMA hvars hC hs h5 hirr hNo (by decide) hd
  have hv := C.dvd_middleFaceAnnihilator_of_root_eq hMA hC hs (ha 2) hb hr
  have hn := middleFaceAnnihilator_ne_zero (a := a) hP hMA hvars hb0
  exact ⟨middle_polyMA_of_dvd_annihilator hMA hs hv hn,
    middle_degreeOf_five_eq_one_of_dvd_middleFaceAnnihilator hMA hs h5 hv hn⟩

end Context
end
end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
