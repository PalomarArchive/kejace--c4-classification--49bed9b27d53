/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.TwoTermCoordinates
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotPoleTools

/-!
# Literal middle two-cycle independence

The actual lower123 and lower234 roots join six raw coordinates.
The only possible zero Jacobian minor gives the literal E2_23_26 escape.
No permutation of GenericAgree is used.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.MiddleTwoTermCoordinates

open Function Finset MvPolynomial O2Direct FaceLemmaAux
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The actual eight coordinates used in the two-term functional identity. -/
def coords (P : MvPolynomial (Fin 8) K) : Fin 8 → RatF (Fin 11) K :=
  ![toRat (X 1), toRat (X 4), toRat (X 5), toRat (X 9),
    toRat (X 6), toRat (X 10), solCoord P 11, solCoord P 14]

omit [CharZero K] in
/-- A cross identity between different literal copies gives a zero derivative
in every coordinate missing from the second copy. -/
theorem ratio_cross_of_different_copies (f g : Fin 8 → Fin 11)
    (hf : Injective f) (hg : Injective g) (p q u v : MvPolynomial (Fin 8) K)
    (hv : v ≠ 0) (j : Fin 8)
    (hu0 : pderiv (f j) (rename g u)=0)
    (hv0 : pderiv (f j) (rename g v)=0)
    (he : rename f p*rename g v=rename f q*rename g u) :
    q*pderiv j p-p*pderiv j q=0 := by
  have hd := congrArg (pderiv (f j)) he
  simp only [Derivation.leibniz,smul_eq_mul,hu0,hv0,mul_zero,zero_add,
    ← rename_pderiv_of_injective hf] at hd
  have hp : (rename f q*rename f (pderiv j p)-
      rename f p*rename f (pderiv j q))*rename g v=0 := by
    linear_combination rename f q*hd-rename f (pderiv j q)*he
  have hvg : rename g v ≠ 0 := fun hz ↦
    hv ((rename_injective g hg) (hz.trans (map_zero _).symm))
  exact rename_injective f hf (by
    simpa only [map_sub,map_mul,map_zero] using (mul_eq_zero.mp hp).resolve_right hvg)

/-- The literal lower123/lower234 cross is nonzero outside E2_23_26. -/
theorem lower_cross_ne (P : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars=univ)
    (hE : ¬ EscapeE2_23_26 P) :
    rename (faceMap 0) (splitDet P 2)*rename (faceMap 3) (splitDet P 4)-
      rename (faceMap 0) (splitDet P 6)*rename (faceMap 3) (splitDet P 1) ≠ 0 := by
  intro hz
  refine hE (FaceDivisor.escapeE2_23_26_of_ratio_cross_zero P hMA
    (splitDet_ne_zero_of_irrFull hP hMA hvars (by decide)) ?_)
  intro j hj
  have hout : ∀ s : Fin 8, s ≠ 7 → faceMap 3 s ≠ faceMap 0 j :=
    (by decide : ∀ j ∈ ({1,4,5} : Finset (Fin 8)),
      ∀ s : Fin 8, s ≠ 7 → faceMap 3 s ≠ faceMap 0 j) j hj
  have hzero (Q : MvPolynomial (Fin 8) K) (h7 : (7 : Fin 8) ∉ Q.vars) :
      pderiv (faceMap 0 j) (rename (faceMap 3) Q)=0 :=
    pderiv_eq_zero_of_notMem_vars (fun hm ↦
      (mem_image.mp (vars_rename _ _ hm)).elim (fun s hs ↦
        hout s (fun he ↦ h7 (he ▸ hs.1)) hs.2))
  exact ratio_cross_of_different_copies (faceMap 0) (faceMap 3)
    (faceMap_injective 0) (faceMap_injective 3)
    (splitDet P 2) (splitDet P 6) (splitDet P 1) (splitDet P 4)
    (splitDet_ne_zero_of_irrFull hP hMA hvars (by decide)) j
    (hzero _ (notMem_vars_splitDet_seven hMA 1))
    (hzero _ (notMem_vars_splitDet_seven hMA 4)) (sub_eq_zero.mp hz)

/-- The two lower outputs have a nonzero Jacobian minor in the private
coordinates `x2,x23`, outside the `E2_23_26` escape. -/
theorem lower_pair_minor_ne (P : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hreg : regPoly (evalP P) ≠ 0) (hE : ¬ EscapeE2_23_26 P) :
    pderivFrac 2 (solCoord P 11) * pderivFrac 8 (solCoord P 14) -
      pderivFrac 8 (solCoord P 11) * pderivFrac 2 (solCoord P 14) ≠ 0 := by
  intro hz
  have hs (l : Fin 4) (j : Fin 8) :
      pderivFrac (faceMap l j) (solCoord P ⟨11 + l.val, by omega⟩) =
        -toRat (rename (faceMap l) (splitDet P j)) / toRat (lowerA (evalP P) l) ^ 2 := by
    rw [pderivFrac_solCoord_lower hreg, lowerW_eq_rename_splitDet hMA]
  rw [show pderivFrac 2 (solCoord P 11) = _ from hs 0 2,
    show pderivFrac 8 (solCoord P 11) = _ from hs 0 6,
    show pderivFrac 2 (solCoord P 14) = _ from hs 3 1,
    show pderivFrac 8 (solCoord P 14) = _ from hs 3 4] at hz
  have ha (l : Fin 4) : toRat (lowerA (evalP P) l) ≠ 0 :=
    toRat_ne_zero_iff.mpr (lowerA_ne_zero_of_reg hreg l)
  field_simp [ha 0, ha 3] at hz
  exact lower_cross_ne P hP hMA hvars hE (toRat_eq_zero_iff.mp
    (by simpa only [toRat_sub, toRat_mul, mul_zero] using hz))

/-- Evaluation at the eight actual separation coordinates is injective
outside `E2_23_26`; no generic agreement assumption is needed. -/
theorem aeval_coords_injective (P : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hreg : regPoly (evalP P) ≠ 0) (hE : ¬ EscapeE2_23_26 P) :
    Injective (aeval (coords P) : MvPolynomial (Fin 8) K →ₐ[K] RatF (Fin 11) K) := by
  apply OneSlotPoleTools.aeval_injective_of_derivative_rank
  intro v hv k
  have h3 : v 6 * pderivFrac 2 (solCoord P 11) +
      v 7 * pderivFrac 2 (solCoord P 14) = 0 := by
    simpa [Fin.sum_univ_eight, coords, pderivFrac_X] using hv 2
  have h10 : v 6 * pderivFrac 8 (solCoord P 11) +
      v 7 * pderivFrac 8 (solCoord P 14) = 0 := by
    simpa [Fin.sum_univ_eight, coords, pderivFrac_X] using hv 8
  have h6prod : v 6 * (pderivFrac 2 (solCoord P 11) * pderivFrac 8 (solCoord P 14) -
      pderivFrac 8 (solCoord P 11) * pderivFrac 2 (solCoord P 14)) = 0 := by
    linear_combination pderivFrac 8 (solCoord P 14) * h3 -
      pderivFrac 2 (solCoord P 14) * h10
  have h6 : v 6 = 0 := (mul_eq_zero.mp h6prod).resolve_right
    (lower_pair_minor_ne P hP hMA hvars hreg hE)
  have h7 : v 7 = 0 :=
    (mul_eq_zero.mp (show v 7 * pderivFrac 8 (solCoord P 14) = 0 by
      simpa only [h6, zero_mul, zero_add] using h10)).resolve_right
      (pderivFrac_solCoord_lower_ne_zero hP hMA hvars hreg 3 (s := 4) (by decide))
  have hr := hv (![1, 4, 5, 9, 6, 10, 0, 0] k)
  fin_cases k <;> first
    | exact h6
    | exact h7
    | simpa [Fin.sum_univ_eight, coords, pderivFrac_X, h6, h7] using hr

end
end IntegrableSystems.CubeType.O2DirectPhase3.MiddleTwoTermCoordinates
