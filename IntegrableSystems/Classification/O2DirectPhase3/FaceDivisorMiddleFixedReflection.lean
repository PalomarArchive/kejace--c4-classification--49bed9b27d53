/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.MiddleFixedGraphPaired
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleFixedRoots

/-!
# The actual middle fixed-graph reflection gives a diagonal-type factor

The cleared first-upper identity is contracted through the unaffected
lower123 cube. Irreducibility then makes the literal reflection a nonzero
scalar multiple of the original polynomial. The actual residue field is
constructed in the final wrapper; no first-face GA symmetry is used.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.MiddleFixedGraphReflection
noncomputable section
open Function Finset MvPolynomial O2Direct FixedGraphTransfer SplitDetMobius
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem aeval_lower (C : FaceDivisor.Context K L) (ell : Fin 4)
    (Q : MvPolynomial (Fin 8) K) :
    aeval (fun k ↦ C.ψ (X (faceMap ell k))) Q = C.ψ (rename (faceMap ell) Q) := by
  have hh : aeval (fun k ↦ C.ψ (X (faceMap ell k))) = C.ψ.comp (rename (faceMap ell)) := by
    ext k
    simp
  exact congrArg (fun f ↦ f Q) hh

/-- Contract an affine relation at lower cube123 to divisibility by the rule. -/
theorem dvd_of_lower_zero_vanish [Infinite K] (C : FaceDivisor.Context K L)
    {P Q : MvPolynomial (Fin 8) K} (hP : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (h7 : (7 : Fin 11) ∈ C.h.vars)
    (hQ7 : Q.degreeOf 7 ≤ 1)
    (hz : aeval (update (fun k ↦ C.ψ (X (faceMap 0 k))) 7 (C.root P 0)) Q = 0) :
    P ∣ Q := by
  let A := pderiv 7 P
  let B := evalVarZero 7 P
  let U := pderiv 7 Q
  let V := evalVarZero 7 Q
  let R := A * V - B * U
  let v : Fin 8 → L := fun k ↦ C.ψ (X (faceMap 0 k))
  have ha : aeval v A = C.aL P 0 := by
    rw [aeval_lower, FaceDivisor.Context.aL, lowerA_eq_rename hMA]
  have hb : aeval v B = C.bL P 0 := by
    rw [aeval_lower, FaceDivisor.Context.bL, lowerB_eq_rename hMA]
  have hA : C.aL P 0 ≠ 0 := C.aL_ne hMA hvars h7 (by decide)
  have he : aeval v U * (-C.bL P 0 / C.aL P 0) + aeval v V = 0 := by
    simpa only [aeval_update_lin hQ7, FaceDivisor.Context.root] using hz
  have hev : aeval v R = 0 := by
    simp only [R, map_sub, map_mul, ha, hb]
    field_simp at he
    linear_combination he
  have hR7 : (7 : Fin 8) ∉ R.vars := by
    intro hv
    rcases mem_union.mp (vars_sub_subset _ hv) with hm | hm
    · rcases mem_union.mp (vars_mul _ _ hm) with hm | hm
      · exact notMem_vars_pderiv_of_deg_le_one (hMA 7) hm
      · exact notMem_vars_evalVarZero 7 Q hm
    · rcases mem_union.mp (vars_mul _ _ hm) with hm | hm
      · exact notMem_vars_evalVarZero 7 P hm
      · exact notMem_vars_pderiv_of_deg_le_one hQ7 hm
  have hr : R = 0 := by
    by_contra hne
    apply C.psi_rename_ne h7 (by decide : DiagTypeAux.outB 0 7 = true) hne hR7
    rwa [aeval_lower] at hev
  have ha0 : A ≠ 0 := by
    intro hz
    apply hA
    rw [← ha, hz, map_zero]
  have hp : P = A * X 7 + B := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
  have hq : Q = U * X 7 + V := eq_pderiv_mul_X_add_of_deg_le_one hQ7
  have hd : P ∣ A * Q := by
    refine ⟨U, ?_⟩
    rw [hq, hp]
    dsimp only [R] at hr
    linear_combination hr
  exact (hP.prime.dvd_or_dvd hd).resolve_left (FaceLemmaAux.not_dvd_pderiv_self ha0)

/-- The original fixed middle-face divisor yields the literal scalar reflection. -/
theorem scalar_of_face_factor [Infinite K] [CharZero L] (D : FaceDivisor.Context K L)
    {P : MvPolynomial (Fin 8) K} {g : K × K × K × K}
    (hg : gdet g ≠ 0) (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars=univ)
    (hGA : GenericAgree (evalP P)) (hd : mobGraph g 0 5 ∣ annihilator P g)
    (hD : D.h=rename (faceMap 1) (mobGraph g 0 5))
    (hNo : NoE3Factor P) (hAll : NoE3All P) (hD6 : mobGraph g 0 5 ∣ splitDet P 6) :
    ∃ c : K, c ≠ 0 ∧ pull P g=C c*P := by
  obtain ⟨hid,hden⟩ := D.middle_fixed_identity_of_factor hg hP hMA hvars hGA hd hD hNo hAll hD6
  have h7 : (7 : Fin 11) ∈ D.h.vars := by
    rw [hD]
    apply FaceDivisor.middleFace_active
    rw [MobiusGraphFactor.vars_mobGraph hg (by decide : (0 : Fin 8) ≠ 5)]
    decide
  apply scalar_of_dvd hP hMA hvars hg
  apply dvd_of_lower_zero_vanish D hP hMA hvars h7 (polyMA_pull P g 7)
  let x : Fin 8 → L := update (fun k ↦ D.ψ (X (faceMap 0 k))) 7 (D.root P 0)
  change aeval x (pull P g)=0
  have h0 : den g (x 0) ≠ 0 := hden 0 (by decide)
  have h2 : den g (x 2) ≠ 0 := hden 2 (by decide)
  have h3 : den g (x 3) ≠ 0 := hden 3 (by decide)
  have h6 : den g (x 6) ≠ 0 := hden 8 (by decide)
  have hv : input g x=
      ![D.ψ (X 1),D.ψ (X 5),D.ψ (X 6),value g (D.ψ (X 0)),
        D.root P 0,value g (D.ψ (X 2)),value g (D.ψ (X 3)),value g (D.ψ (X 8))] := by
    funext k
    fin_cases k <;> rfl
  rw [aeval_pull hMA g x h0 h2 h3 h6,hv,hid,mul_zero]

/-- The actual middle-face context supplies the paired diagonal identity. -/
theorem paired_vanish_of_face_factor [Infinite K] [CharZero L] (D : FaceDivisor.Context K L)
    {P : MvPolynomial (Fin 8) K} {g : K × K × K × K}
    (hg : gdet g ≠ 0) (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars=univ)
    (hGA : GenericAgree (evalP P)) (hd : mobGraph g 0 5 ∣ annihilator P g)
    (hD : D.h=rename (faceMap 1) (mobGraph g 0 5))
    (hNo : NoE3Factor P) (hAll : NoE3All P) (hD6 : mobGraph g 0 5 ∣ splitDet P 6) :
    rename FixedGraphDiagonal.diagMap P=0 := by
  obtain ⟨c,hc0,hc⟩ := scalar_of_face_factor D hg hP hMA hvars hGA hd hD hNo hAll hD6
  exact paired_vanish_of_scalar hg hMA hd hc0 hc

/-- Construct the literal actual middle divisor to obtain paired diagonal vanishing. -/
theorem paired_vanish_of_factor [CharZero K]
    {P : MvPolynomial (Fin 8) K} {g : K × K × K × K}
    (hg : gdet g ≠ 0) (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars=univ)
    (hGA : GenericAgree (evalP P)) (hd : mobGraph g 0 5 ∣ annihilator P g)
    (hNo : NoE3Factor P) (hAll : NoE3All P) (hD6 : mobGraph g 0 5 ∣ splitDet P 6) :
    rename FixedGraphDiagonal.diagMap P=0 := by
  let H := rename (faceMap 1) (mobGraph g 0 5)
  have hp : Prime H := FaceDivisor.middleFace_prime
    (MobiusGraphFactor.irreducible_mobGraph hg (by decide : (0 : Fin 8) ≠ 5))
  have : (Ideal.span {H}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let : CharZero (FaceLemmaAux.resF (Ideal.span {H})) := DiagTypeAux.charZero_resF _
  exact paired_vanish_of_face_factor (FaceDivisor.ofPrime H) hg hP hMA hvars hGA hd rfl
    hNo hAll hD6

/-- The fixed05/27 branch has an actual diagonal-type determinant factor. -/
theorem diagTypeFactor_of_factor [CharZero K]
    {P : MvPolynomial (Fin 8) K} {g : K × K × K × K}
    (hg : gdet g ≠ 0) (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars=univ)
    (hGA : GenericAgree (evalP P)) (hd : mobGraph g 0 5 ∣ annihilator P g)
    (hNo : NoE3Factor P) (hAll : NoE3All P) (hD6 : mobGraph g 0 5 ∣ splitDet P 6)
    (hFS : FaceSupportedSplitDets P) : DiagTypeFactor P :=
  FixedGraphDiagonal.diagTypeFactor_of_paired_vanish hP hMA hvars hFS
    (paired_vanish_of_factor hg hP hMA hvars hGA hd hNo hAll hD6)

end
end IntegrableSystems.CubeType.O2DirectPhase3.MiddleFixedGraphReflection
