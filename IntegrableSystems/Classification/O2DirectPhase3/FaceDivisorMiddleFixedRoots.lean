/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.MiddleFixedGraphReflection
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleChart

/-!
# Actual middle fixed roots and the cleared first-upper identity

The exact05/27 annihilator fixes lower124/134 and the finite third upper
root. The common-upper cross then gives the first-upper polynomial zero
without dividing by its slope. All four Mobius denominators are retained.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor.Context
noncomputable section
open Function Finset MvPolynomial O2Direct FaceLemmaAux DiagTypeAux
open FixedGraphTransfer TwoTermDeterminants MiddleFixedGraphReflection SplitDetMobius
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil
variable {K L : Type*} [Field K] [Field L] [Algebra K L] (C : Context K L)

private theorem aeval_lower_middle (ell : Fin 4) (Q : MvPolynomial (Fin 8) K) :
    aeval (fun k ↦ C.ψ (X (faceMap ell k))) Q=C.ψ (rename (faceMap ell) Q) := by
  have he : aeval (fun k ↦ C.ψ (X (faceMap ell k)))=C.ψ.comp (rename (faceMap ell)) := by
    ext k
    simp
  exact congrArg (fun f ↦ f Q) he

/-- The exact annihilator identifies a finite lower root in either actual copy. -/
theorem middle_fixed_lower_root [Infinite K] {P : MvPolynomial (Fin 8) K}
    {g : K × K × K × K} (hg : gdet g ≠ 0) (hMA : PolyMA P)
    (hd : mobGraph g 0 5 ∣ annihilator P g) (ell : Fin 4)
    (hin : C.ψ (rename (faceMap ell) (mobGraph g 0 5))=0) (ha : C.aL P ell ≠ 0) :
    SplitDetMobius.den g (C.ψ (X (faceMap ell 2))) ≠ 0 ∧
      C.root P ell=value g (C.ψ (X (faceMap ell 2))) := by
  let v : Fin 8 → L := fun k ↦ C.ψ (X (faceMap ell k))
  have hA : C.aL P ell=aeval v (pderiv 7 P) := by
    rw [aL,lowerA_eq_rename hMA,C.aeval_lower_middle]
  have hB : C.bL P ell=aeval v (evalVarZero 7 P) := by
    rw [bL,lowerB_eq_rename hMA,C.aeval_lower_middle]
  have hinput : aeval v (mobGraph g 0 5)=0 := by rwa [C.aeval_lower_middle]
  have ht := MiddleFixedGraphReflection.root_on_graph hg hd v hinput (by rwa [← hA])
  simpa [root,hA,hB,v] using ht

/-- The two actual lower copies and the third upper root share the same fixed map. -/
theorem middle_fixed_roots [Infinite K] {P : MvPolynomial (Fin 8) K}
    {g : K × K × K × K} (hg : gdet g ≠ 0) (hMA : PolyMA P)
    (hd : mobGraph g 0 5 ∣ annihilator P g)
    (hC : C.h=rename (faceMap 1) (mobGraph g 0 5))
    (haL : ∀ ell : Fin 4, C.aL P ell ≠ 0)
    (hA2 : aeval (C.upN P 2) (pderiv 7 P) ≠ 0) :
    (SplitDetMobius.den g (C.ψ (X 2)) ≠ 0 ∧ C.root P 1=value g (C.ψ (X 2))) ∧
    (SplitDetMobius.den g (C.ψ (X 3)) ≠ 0 ∧ C.root P 2=value g (C.ψ (X 3))) ∧
    (SplitDetMobius.den g (C.ψ (X 8)) ≠ 0 ∧ C.upRoot P 2=value g (C.ψ (X 8))) := by
  have h1 : C.ψ (rename (faceMap 1) (mobGraph g 0 5))=0 := by
    apply C.psi_eq_zero.mpr
    rw [hC]
  have h2 : C.ψ (rename (faceMap 2) (mobGraph g 0 5))=0 := by
    simpa [mobGraph,faceMap] using h1
  have hl1 := C.middle_fixed_lower_root hg hMA hd 1 h1 (haL 1)
  have hl2 := C.middle_fixed_lower_root hg hMA hd 2 h2 (haL 2)
  simp only [faceMap,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at hl1 hl2
  have hu : aeval (C.upN P 2) (mobGraph g 0 5)=0 := by
    simp only [mobGraph,map_sub,map_mul,map_add,aeval_C,aeval_X]
    change (algebraMap K L g.2.2.1*C.ψ (X 3)+algebraMap K L g.2.2.2)*C.root P 2-
      (algebraMap K L g.1*C.ψ (X 3)+algebraMap K L g.2.1)=0
    have hd3 : algebraMap K L g.2.2.1*C.ψ (X 3)+algebraMap K L g.2.2.2 ≠ 0 := hl2.1
    rw [hl2.2,value,mul_div_cancel₀ _ hd3,sub_self]
  have ht := MiddleFixedGraphReflection.root_on_graph hg hd (C.upN P 2) hu hA2
  refine ⟨hl1,hl2,?_⟩
  simpa [upRoot,upN,entN,upEnt,upperRaw,upperLow] using ht

/-- The actual middle chart gives the literal first-upper reflection identity. -/
theorem middle_fixed_identity [Infinite K] {P : MvPolynomial (Fin 8) K}
    {g : K × K × K × K} (hg : gdet g ≠ 0) (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) (hd : mobGraph g 0 5 ∣ annihilator P g)
    (hC : C.h=rename (faceMap 1) (mobGraph g 0 5))
    (haL : ∀ ell : Fin 4, C.aL P ell ≠ 0)
    (hA2 : aeval (C.upN P 2) (pderiv 7 P) ≠ 0) :
    aeval ![C.ψ (X 1),C.ψ (X 5),C.ψ (X 6),value g (C.ψ (X 0)),
      C.root P 0,value g (C.ψ (X 2)),value g (C.ψ (X 3)),value g (C.ψ (X 8))] P=0 ∧
    ∀ k ∈ ({0,2,3,8} : Finset (Fin 11)), SplitDetMobius.den g (C.ψ (X k)) ≠ 0 := by
  obtain ⟨hl1,hl2,ht⟩ := C.middle_fixed_roots hg hMA hd hC haL hA2
  have hin : C.ψ (rename (faceMap 1) (mobGraph g 0 5))=0 := by
    apply C.psi_eq_zero.mpr
    rw [hC]
  have hbase := value_of_graph hg (x := C.ψ (X 0)) (y := C.ψ (X 7))
    (by simpa [mobGraph,faceMap] using hin)
  constructor
  · have hv : ![C.ψ (X 1),C.ψ (X 5),C.ψ (X 6),value g (C.ψ (X 0)),
        C.root P 0,value g (C.ψ (X 2)),value g (C.ψ (X 3)),value g (C.ψ (X 8))]=
        update (C.upN P 0) 7 (C.upRoot P 2) := by
      funext k
      fin_cases k <;>
        simp [upN,entN,upEnt,upperRaw,upperLow,hbase.2,hl1.2,hl2.2,ht.2]
    rw [hv,aeval_update_lin (hMA 7)]
    simpa only [mul_comm,add_comm] using C.upper_common_root_of_slope hMA hGA haL hA2 0
  · intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact hbase.1
    · exact hl1.1
    · exact hl2.1
    · exact ht.1

/-- The original fixed graph divisor discharges every actual lower/upper finite guard. -/
theorem middle_fixed_identity_of_factor [Infinite K] [CharZero L]
    {P : MvPolynomial (Fin 8) K} {g : K × K × K × K}
    (hg : gdet g ≠ 0) (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars=univ)
    (hGA : GenericAgree (evalP P)) (hd : mobGraph g 0 5 ∣ annihilator P g)
    (hC : C.h=rename (faceMap 1) (mobGraph g 0 5))
    (hNo : NoE3Factor P) (hAll : NoE3All P) (hD6 : mobGraph g 0 5 ∣ splitDet P 6) :
    aeval ![C.ψ (X 1),C.ψ (X 5),C.ψ (X 6),value g (C.ψ (X 0)),
      C.root P 0,value g (C.ψ (X 2)),value g (C.ψ (X 3)),value g (C.ψ (X 8))] P=0 ∧
    ∀ k ∈ ({0,2,3,8} : Finset (Fin 11)), SplitDetMobius.den g (C.ψ (X k)) ≠ 0 := by
  have hs : (mobGraph g 0 5).vars ⊆ {0,1,3,5} :=
    (MobiusGraphFactor.vars_mobGraphGen_subset g 0 5).trans (by decide)
  have h5 : (5 : Fin 8) ∈ (mobGraph g 0 5).vars := by
    rw [MobiusGraphFactor.vars_mobGraph hg (by decide : (0 : Fin 8) ≠ 5)]
    decide
  obtain ⟨hL,hU⟩ := C.middle_finite_face_chart hP hMA hvars hC hs h5
    (MobiusGraphFactor.irreducible_mobGraph hg (by decide)) hNo hAll (by decide) hD6
  exact C.middle_fixed_identity hg hMA hGA hd hC hL (hU 2 (Or.inr rfl))

end
end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor.Context
