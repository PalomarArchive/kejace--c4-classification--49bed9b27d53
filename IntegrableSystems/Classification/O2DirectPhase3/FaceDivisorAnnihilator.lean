/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorLower
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorPrivateDescent
public import IntegrableSystems.Classification.O2DirectPhase3.CoprimePairBounds

/-!
# Face-divisor annihilator and divisor degree bounds

Algebraic endpoints for the specialization-descent proof (Lemma 8 (a)–(c) of
`docs/research/rounds/o2-algebraic-descent-specialization-20261201/draft-0.md`):

Given `a, b ∈ K[Fin 2]` and the literal private embedding `e : Fin 2 → Fin 8 := ![3, 6]`,
define the annihilator

    Q(P, a, b) = rename e b * evalVarZero 7 P + rename e a * pderiv 7 P.

1. In a `Context` with `C.h = rename (faceMap 0) h` and `h.vars ⊆ {0, 1, 2, 4}`, if `P` is
   multi-affine, `C.aL P 1 ≠ 0`, `aeval C.lowerOnePair b ≠ 0`, and
   `C.root P 1 = aeval C.lowerOnePair a / aeval C.lowerOnePair b`, then `h ∣ Q(P, a, b)`.
2. If `P` is irreducible, full-support, and multi-affine, and `b ≠ 0`, then `Q(P, a, b) ≠ 0`
   (without requiring coprimality or separate affinity of `a, b`).
3. Every variable outside `{3, 6}` (in particular every `v ∈ {0, 1, 2, 4}`) has degree at most `1`
   in `Q(P, a, b)`. Consequently, if `h ∣ Q(P, a, b)` with `Q(P, a, b) ≠ 0` and
   `h.vars ⊆ {0, 1, 2, 4}`, then `PolyMA h`, and if `4 ∈ h.vars`, then `h.degreeOf 4 = 1`.

No rationality or isomorphism of the face function field is asserted here.
There are no imports from the excluded O2 classification routes.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux
open IntegrableSystems.CubeType.O2DirectPhase3.DiagTypeAux

noncomputable section

/-- Literal embedding of the two private coordinates `(X₃, X₆)` into the cube slots `Fin 8`. -/
def privatePairEmbed : Fin 2 → Fin 8 := ![3, 6]

theorem privatePairEmbed_injective : Injective privatePairEmbed := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [privatePairEmbed] at hij ⊢

variable {K : Type*} [Field K]

/-- The face-divisor annihilator `Q(P, a, b) = b(X₃, X₆) * B + a(X₃, X₆) * A` in `K[Fin 8]`. -/
def faceAnnihilator (P : MvPolynomial (Fin 8) K) (a b : MvPolynomial (Fin 2) K) :
    MvPolynomial (Fin 8) K :=
  rename privatePairEmbed b * evalVarZero 7 P + rename privatePairEmbed a * pderiv 7 P

private theorem degreeOf_eq_zero_of_notMem_vars {p : MvPolynomial (Fin 8) K} {v : Fin 8}
    (hv : v ∉ p.vars) : p.degreeOf v = 0 := by
  simpa only [mem_vars_iff_degreeOf_ne_zero, not_not] using hv

private theorem one_le_degreeOf_of_mem_vars {p : MvPolynomial (Fin 8) K} {v : Fin 8}
    (hv : v ∈ p.vars) : 1 ≤ p.degreeOf v := by
  exact Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp hv)

/-- Renamed two-variable coefficients omit every cube slot other than `3` and `6`. -/
theorem notMem_vars_rename_privatePairEmbed (g : MvPolynomial (Fin 2) K)
    {v : Fin 8} (hv3 : v ≠ 3) (hv6 : v ≠ 6) :
    v ∉ (rename privatePairEmbed g).vars := by
  intro hm
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename privatePairEmbed g hm)
  fin_cases i
  · exact hv3 hi.symm
  · exact hv6 hi.symm

namespace Context

variable {L : Type*} [Field L] [Algebra K L] (C : Context K L)

/-- Placing a `privatePairEmbed`-renamed polynomial on lower cube `1` evaluates it at
`C.lowerOnePair = ![C.ψ (X 4), C.ψ (X 9)]`. -/
theorem psi_rename_faceMap_one_privatePairEmbed (g : MvPolynomial (Fin 2) K) :
    C.ψ (rename (faceMap 1) (rename privatePairEmbed g)) = aeval C.lowerOnePair g := by
  change ((C.ψ.comp (rename (faceMap 1))).comp (rename privatePairEmbed)) g =
    aeval C.lowerOnePair g
  congr 1
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  fin_cases i <;> simp [privatePairEmbed, lowerOnePair, faceMap]

/-- **Endpoint 1 (divisibility):** A rational presentation of the lower root `C.root P 1` in
`C.lowerOnePair` with surviving lower slope and denominator makes `h` divide
`faceAnnihilator P a b`. -/
theorem dvd_faceAnnihilator_of_root_eq [Infinite K]
    {P h : MvPolynomial (Fin 8) K} {a b : MvPolynomial (Fin 2) K}
    (hMA : PolyMA P) (hC : C.h = rename (faceMap 0) h)
    (hs : h.vars ⊆ {0, 1, 2, 4})
    (ha : C.aL P 1 ≠ 0) (hb : aeval C.lowerOnePair b ≠ 0)
    (hroot : C.root P 1 = aeval C.lowerOnePair a / aeval C.lowerOnePair b) :
    h ∣ faceAnnihilator P a b := by
  have hcross : aeval C.lowerOnePair b * C.bL P 1 + aeval C.lowerOnePair a * C.aL P 1 = 0 := by
    rw [Context.root, div_eq_div_iff ha hb] at hroot
    linear_combination -hroot
  have hpsi : C.ψ (rename (faceMap 1) (faceAnnihilator P a b)) = 0 := by
    simp only [faceAnnihilator, map_add, map_mul]
    rw [C.psi_rename_faceMap_one_privatePairEmbed b,
      C.psi_rename_faceMap_one_privatePairEmbed a,
      ← lowerB_eq_rename hMA, ← lowerA_eq_rename hMA]
    exact hcross
  have hdvd : rename (faceMap 1) h ∣ rename (faceMap 1) (faceAnnihilator P a b) := by
    rw [← firstFace_rename_eq hs, ← hC, ← C.psi_eq_zero]
    exact hpsi
  exact dvd_of_rename_dvd_rename (faceMap_injective 1) hdvd

end Context

/-- **Endpoint 2 (nonvanishing):** For an irreducible, full-support, multi-affine `P` and any
nonzero `b`, the annihilator `faceAnnihilator P a b` is nonzero. No coprimality or degree
hypothesis on `a, b` is needed. -/
theorem faceAnnihilator_ne_zero {P : MvPolynomial (Fin 8) K}
    {a b : MvPolynomial (Fin 2) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ) (hb : b ≠ 0) :
    faceAnnihilator P a b ≠ 0 := by
  intro hQ
  have hp0 : ∀ g : MvPolynomial (Fin 2) K, pderiv 0 (rename privatePairEmbed g) = 0 := fun g ↦
    pderiv_eq_zero_of_notMem_vars
      (notMem_vars_rename_privatePairEmbed g (by decide) (by decide))
  have hdQ : rename privatePairEmbed b * pderiv 0 (evalVarZero 7 P) +
      rename privatePairEmbed a * pderiv 0 (pderiv 7 P) = 0 := by
    have h0 := congrArg (pderiv 0) hQ
    rw [faceAnnihilator, map_add, Derivation.leibniz, Derivation.leibniz, hp0 b, hp0 a,
      map_zero] at h0
    simpa only [smul_eq_mul, mul_zero, add_zero] using h0
  have hdet : rename privatePairEmbed b * splitDet P 0 = 0 := by
    rw [splitDet]
    dsimp only [faceAnnihilator] at hQ
    linear_combination pderiv 7 P * hdQ - pderiv 0 (pderiv 7 P) * hQ
  have hb' : rename privatePairEmbed b ≠ 0 := fun h0 ↦
    hb (rename_injective _ privatePairEmbed_injective (by rw [h0, map_zero]))
  exact (mul_eq_zero.mp hdet).elim hb' (splitDet_ne_zero_of_irrFull hP hMA hvars (by decide))

/-- Every variable outside `{3, 6}` has degree at most `1` in `faceAnnihilator P a b`. -/
theorem degreeOf_faceAnnihilator_le_one_of_ne {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (a b : MvPolynomial (Fin 2) K)
    {v : Fin 8} (hv3 : v ≠ 3) (hv6 : v ≠ 6) :
    (faceAnnihilator P a b).degreeOf v ≤ 1 := by
  have hb0 : (rename privatePairEmbed b).degreeOf v = 0 :=
    degreeOf_eq_zero_of_notMem_vars (notMem_vars_rename_privatePairEmbed b hv3 hv6)
  have ha0 : (rename privatePairEmbed a).degreeOf v = 0 :=
    degreeOf_eq_zero_of_notMem_vars (notMem_vars_rename_privatePairEmbed a hv3 hv6)
  have hB : (evalVarZero 7 P).degreeOf v ≤ 1 := by
    rw [evalVarZero_eq_evalSetZero]
    exact (degreeOf_evalSetZero_le _ _ _).trans (hMA v)
  have hA : (pderiv 7 P).degreeOf v ≤ 1 :=
    (degreeOf_pderiv_le_self 7 v P).trans (hMA v)
  rw [faceAnnihilator]
  refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_mul_le v _ _).trans (by rw [hb0, zero_add]; exact hB)
  · exact (degreeOf_mul_le v _ _).trans (by rw [ha0, zero_add]; exact hA)

/-- **Endpoint 3a (annihilator face degrees):** For every `v ∈ {0, 1, 2, 4}`,
`(faceAnnihilator P a b).degreeOf v ≤ 1`. -/
theorem degreeOf_faceAnnihilator_le_one {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (a b : MvPolynomial (Fin 2) K)
    {v : Fin 8} (hv : v ∈ ({0, 1, 2, 4} : Finset (Fin 8))) :
    (faceAnnihilator P a b).degreeOf v ≤ 1 := by
  have hv3 : v ≠ 3 := fun h ↦ by
    subst h
    exact (by decide : (3 : Fin 8) ∉ ({0, 1, 2, 4} : Finset (Fin 8))) hv
  have hv6 : v ≠ 6 := fun h ↦ by
    subst h
    exact (by decide : (6 : Fin 8) ∉ ({0, 1, 2, 4} : Finset (Fin 8))) hv
  exact degreeOf_faceAnnihilator_le_one_of_ne hMA a b hv3 hv6

/-- **Endpoint 3b (multi-affinity of `h`):** A divisor `h` supported on `{0, 1, 2, 4}` of a
nonzero `faceAnnihilator P a b` is multi-affine. -/
theorem polyMA_of_dvd_faceAnnihilator {P h : MvPolynomial (Fin 8) K}
    {a b : MvPolynomial (Fin 2) K}
    (hMA : PolyMA P) (hs : h.vars ⊆ {0, 1, 2, 4})
    (hdvd : h ∣ faceAnnihilator P a b) (hQ : faceAnnihilator P a b ≠ 0) :
    PolyMA h := by
  intro v
  by_cases hv : v ∈ h.vars
  · exact (CoprimePairBounds.degreeOf_le_of_dvd hdvd hQ v).trans
      (degreeOf_faceAnnihilator_le_one hMA a b (hs hv))
  · rw [degreeOf_eq_zero_of_notMem_vars hv]
    exact Nat.zero_le 1

/-- Any multi-affine polynomial in which slot `4` is active has `X₄`-degree exactly `1`. -/
theorem degreeOf_four_eq_one_of_polyMA {h : MvPolynomial (Fin 8) K}
    (hMA : PolyMA h) (h4 : (4 : Fin 8) ∈ h.vars) :
    h.degreeOf 4 = 1 :=
  le_antisymm (hMA 4) (one_le_degreeOf_of_mem_vars h4)

/-- **Endpoint 3c (`X₄`-degree of `h`):** If `4 ∈ h.vars` and `h` divides a nonzero
`faceAnnihilator P a b` with `h.vars ⊆ {0, 1, 2, 4}`, then `h.degreeOf 4 = 1`. -/
theorem degreeOf_four_eq_one_of_dvd_faceAnnihilator {P h : MvPolynomial (Fin 8) K}
    {a b : MvPolynomial (Fin 2) K}
    (hMA : PolyMA P) (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hdvd : h ∣ faceAnnihilator P a b) (hQ : faceAnnihilator P a b ≠ 0) :
    h.degreeOf 4 = 1 :=
  degreeOf_four_eq_one_of_polyMA (polyMA_of_dvd_faceAnnihilator hMA hs hdvd hQ) h4

/-- Combined residue-field corollary from `FaceDivisorPrivateDescent`: on the main first-face
`D₅` branch (without `NoE3All`), there exists a nonzero annihilator `faceAnnihilator P a b`
divisible by `h`, and consequently `h` is multi-affine with `h.degreeOf 4 = 1`. -/
theorem faceAnnihilator_and_polyMA_residue [IsAlgClosed K] [CharZero K]
    (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hd : h ∣ splitDet P 5)
    (hD3 : ¬ h ∣ splitDet P 3) (hnot24 : ¬ h.vars ⊆ {2, 4}) :
    ∃ a b : MvPolynomial (Fin 2) K, b ≠ 0 ∧
      h ∣ faceAnnihilator P a b ∧ faceAnnihilator P a b ≠ 0 ∧
      PolyMA h ∧ h.degreeOf 4 = 1 := by
  let H := rename (faceMap 0) h
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let C := ofPrime H
  obtain ⟨a, b, hb0, hb, hroot⟩ := lowerOne_base_quotient_residue P h hP hMA hvars hGA
    hs h4 hirr hNo hd hD3 hnot24
  have ha1 : C.aL P 1 ≠ 0 :=
    C.lower_slopes_ne_of_factor hMA hvars rfl hs h4 hirr hNo (by decide) hd 1
  have hdvd : h ∣ faceAnnihilator P a b :=
    C.dvd_faceAnnihilator_of_root_eq hMA rfl hs ha1 hb hroot
  have hQ : faceAnnihilator P a b ≠ 0 :=
    faceAnnihilator_ne_zero hP hMA hvars hb0
  have hMAh : PolyMA h :=
    polyMA_of_dvd_faceAnnihilator hMA hs hdvd hQ
  exact ⟨a, b, hb0, hdvd, hQ, hMAh, degreeOf_four_eq_one_of_polyMA hMAh h4⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
