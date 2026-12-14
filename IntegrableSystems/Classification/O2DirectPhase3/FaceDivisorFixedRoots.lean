/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FixedGraphTransfer
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorCross

/-!
# Actual fixed-graph lower roots and the divisor identity

A fixed input graph on the first face propagates to the actual lower roots of
cubes 123 and 124, and through upper cube 4 to the common top. The common-root
cross identity then evaluates upper cube 2 at that same top, without requiring
its own slope to be nonzero. The resulting literal coordinate identity and all
four Mobius denominators are the inputs to the reviewed twisted reflection.

The finite lower and upper-4 slopes are explicit hypotheses here; the actual
first-face context supplies them via `Context.finite_face_chart`. These are the
algebraic steps of draft 1 Lemma 1 of the reviewed fixed-graph reflection round.
No reflection, diagonal-factor or face-type endpoint is asserted in this file.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial O2Direct
open FaceLemmaAux DiagTypeAux FixedGraphTransfer TwoTermDeterminants
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

namespace Context
variable {K L : Type*} [Field K] [Field L] [Algebra K L] (C : Context K L)

private theorem aeval_lower (ell : Fin 4) (Q : MvPolynomial (Fin 8) K) :
    aeval (fun k ↦ C.ψ (X (faceMap ell k))) Q = C.ψ (rename (faceMap ell) Q) := by
  have hh : aeval (fun k ↦ C.ψ (X (faceMap ell k))) = C.ψ.comp (rename (faceMap ell)) := by
    ext k
    simp
  exact congrArg (fun f ↦ f Q) hh

theorem fixed_lower_root [Infinite K] {P a G : MvPolynomial (Fin 8) K}
    {g : K × K × K × K} (hMA : PolyMA P) (ha7 : pderiv 7 a = 0)
    (he : P = a * mobGraph g 3 7 + mobGraph g 0 4 * G) (ell : Fin 4)
    (hinput : C.ψ (rename (faceMap ell) (mobGraph g 0 4)) = 0)
    (hA : C.aL P ell ≠ 0) :
    algebraMap K L g.2.2.1 * C.ψ (X (faceMap ell 3)) + algebraMap K L g.2.2.2 ≠ 0 ∧
      C.root P ell = value g (C.ψ (X (faceMap ell 3))) := by
  let v : Fin 8 → L := fun k ↦ C.ψ (X (faceMap ell k))
  have ha : C.aL P ell = aeval v (pderiv 7 P) := by
    rw [aL, lowerA_eq_rename hMA, C.aeval_lower]
  have hb : C.bL P ell = aeval v (evalVarZero 7 P) := by
    rw [bL, lowerB_eq_rename hMA, C.aeval_lower]
  have hin : aeval v (mobGraph g 0 4) = 0 := by rwa [C.aeval_lower]
  have ht := root_on_graph v hMA ha7 he hin (by rwa [← ha])
  simpa [root, ha, hb, graphDen, graphNum, value, v] using ht

theorem fixed_face_roots [Infinite K] {P a G : MvPolynomial (Fin 8) K}
    {g : K × K × K × K} (hMA : PolyMA P) (ha7 : pderiv 7 a = 0)
    (he : P = a * mobGraph g 3 7 + mobGraph g 0 4 * G)
    (hC : C.h = rename (faceMap 0) (mobGraph g 0 4))
    (haL : ∀ ell : Fin 4, C.aL P ell ≠ 0)
    (hA3 : aeval (C.upN P 3) (pderiv 7 P) ≠ 0) :
    (algebraMap K L g.2.2.1 * C.ψ (X 3) + algebraMap K L g.2.2.2 ≠ 0 ∧
      C.root P 0 = value g (C.ψ (X 3))) ∧
    (algebraMap K L g.2.2.1 * C.ψ (X 4) + algebraMap K L g.2.2.2 ≠ 0 ∧
      C.root P 1 = value g (C.ψ (X 4))) ∧
    (algebraMap K L g.2.2.1 * C.ψ (X 10) + algebraMap K L g.2.2.2 ≠ 0 ∧
      C.upRoot P 3 = value g (C.ψ (X 10))) := by
  have h0 : C.ψ (rename (faceMap 0) (mobGraph g 0 4)) = 0 := by
    apply C.psi_eq_zero.mpr
    rw [hC]
  have h1 : C.ψ (rename (faceMap 1) (mobGraph g 0 4)) = 0 := by
    simpa [mobGraph, faceMap] using h0
  have hl0 := C.fixed_lower_root hMA ha7 he 0 h0 (haL 0)
  have hl1 := C.fixed_lower_root hMA ha7 he 1 h1 (haL 1)
  simp only [faceMap, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hl0 hl1
  have hu : aeval (C.upN P 3) (mobGraph g 0 4) = 0 := by
    simp only [mobGraph, map_sub, map_mul, map_add, aeval_C, aeval_X]
    change (algebraMap K L g.2.2.1 * C.ψ (X 4) + algebraMap K L g.2.2.2) *
      C.root P 1 - (algebraMap K L g.1 * C.ψ (X 4) + algebraMap K L g.2.1) = 0
    rw [hl1.2, value, mul_div_cancel₀ _ hl1.1, sub_self]
  have ht := root_on_graph (C.upN P 3) hMA ha7 he hu hA3
  refine ⟨hl0, hl1, ?_⟩
  simpa [upRoot, graphDen, graphNum, value, upN, entN, upEnt, upperRaw, upperLow] using ht

private theorem aeval_common_upper [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hGA : GenericAgree (evalP P))
    (haL : ∀ ell : Fin 4, C.aL P ell ≠ 0) {r : Fin 4}
    (hAr : aeval (C.upN P r) (pderiv 7 P) ≠ 0) (i : Fin 4) :
    aeval (update (C.upN P i) 7 (C.upRoot P r)) P = 0 := by
  have ha : aeval (update (C.upN P i) 7 (C.upRoot P r)) (pderiv 7 P) =
      aeval (C.upN P i) (pderiv 7 P) := by
    refine aeval_congr_vars fun k hk ↦ ?_
    have hk7 : k ≠ 7 := fun e ↦ notMem_vars_pderiv_of_deg_le_one (hMA 7) (e ▸ hk)
    exact update_of_ne hk7 _ _
  have hb : aeval (update (C.upN P i) 7 (C.upRoot P r)) (evalVarZero 7 P) =
      aeval (C.upN P i) (evalVarZero 7 P) := by
    refine aeval_congr_vars fun k hk ↦ ?_
    have hk7 : k ≠ 7 := fun e ↦ notMem_vars_evalVarZero 7 P (e ▸ hk)
    exact update_of_ne hk7 _ _
  calc
    _ = aeval (update (C.upN P i) 7 (C.upRoot P r))
        (pderiv 7 P * X 7 + evalVarZero 7 P) :=
      congrArg _ (eq_pderiv_mul_X_add_of_deg_le_one (hMA 7))
    _ = 0 := by
      rw [map_add, map_mul, ha, hb, aeval_X]
      simpa [mul_comm, add_comm] using C.upper_common_root_of_slope hMA hGA haL hAr i

theorem fixed_face_identity [Infinite K] {P a G : MvPolynomial (Fin 8) K}
    {g : K × K × K × K} (hg : gdet g ≠ 0) (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) (ha7 : pderiv 7 a = 0)
    (he : P = a * mobGraph g 3 7 + mobGraph g 0 4 * G)
    (hC : C.h = rename (faceMap 0) (mobGraph g 0 4))
    (haL : ∀ ell : Fin 4, C.aL P ell ≠ 0)
    (hA3 : aeval (C.upN P 3) (pderiv 7 P) ≠ 0) :
    aeval ![C.ψ (X 2), value g (C.ψ (X 0)), C.ψ (X 8), C.ψ (X 9),
      value g (C.ψ (X 3)), value g (C.ψ (X 4)), C.root P 3,
      value g (C.ψ (X 10))] P = 0 := by
  obtain ⟨h0, h1, ht⟩ := C.fixed_face_roots hMA ha7 he hC haL hA3
  have hin : C.ψ (rename (faceMap 0) (mobGraph g 0 4)) = 0 := by
    apply C.psi_eq_zero.mpr
    rw [hC]
  have hbase := value_of_graph hg (x := C.ψ (X 0)) (y := C.ψ (X 5))
    (by simpa [mobGraph, faceMap] using hin)
  have hv : ![C.ψ (X 2), value g (C.ψ (X 0)), C.ψ (X 8), C.ψ (X 9),
      value g (C.ψ (X 3)), value g (C.ψ (X 4)), C.root P 3,
      value g (C.ψ (X 10))] = update (C.upN P 1) 7 (C.upRoot P 3) := by
    funext k
    fin_cases k <;>
      simp [upN, entN, upEnt, upperRaw, upperLow, hbase.2, h0.2, h1.2, ht.2]
  rw [hv]
  exact C.aeval_common_upper hMA hGA haL hA3 1

theorem fixed_face_denominators [Infinite K] {P a G : MvPolynomial (Fin 8) K}
    {g : K × K × K × K} (hg : gdet g ≠ 0) (hMA : PolyMA P) (ha7 : pderiv 7 a = 0)
    (he : P = a * mobGraph g 3 7 + mobGraph g 0 4 * G)
    (hC : C.h = rename (faceMap 0) (mobGraph g 0 4))
    (haL : ∀ ell : Fin 4, C.aL P ell ≠ 0)
    (hA3 : aeval (C.upN P 3) (pderiv 7 P) ≠ 0) :
    ∀ w ∈ ({0, 3, 4, 10} : Finset (Fin 11)),
      algebraMap K L g.2.2.1 * C.ψ (X w) + algebraMap K L g.2.2.2 ≠ 0 := by
  obtain ⟨h0, h1, ht⟩ := C.fixed_face_roots hMA ha7 he hC haL hA3
  have hin : C.ψ (rename (faceMap 0) (mobGraph g 0 4)) = 0 := by
    apply C.psi_eq_zero.mpr
    rw [hC]
  have hbase := value_of_graph hg (x := C.ψ (X 0)) (y := C.ψ (X 5))
    (by simpa [mobGraph, faceMap] using hin)
  intro w hw
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact hbase.1
  · exact h0.1
  · exact h1.1
  · exact ht.1

theorem fixed_face_identity_of_factor [Infinite K] [CharZero L]
    {P a G : MvPolynomial (Fin 8) K} {g : K × K × K × K}
    (hg : gdet g ≠ 0) (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (ha7 : pderiv 7 a = 0)
    (he : P = a * mobGraph g 3 7 + mobGraph g 0 4 * G)
    (hC : C.h = rename (faceMap 0) (mobGraph g 0 4))
    (hNo : NoE3Factor P) (hAll : NoE3All P) {j : Fin 8} (hj : j ≠ 7)
    (hd : mobGraph g 0 4 ∣ splitDet P j) :
    aeval ![C.ψ (X 2), value g (C.ψ (X 0)), C.ψ (X 8), C.ψ (X 9),
      value g (C.ψ (X 3)), value g (C.ψ (X 4)), C.root P 3,
      value g (C.ψ (X 10))] P = 0 ∧
    ∀ w ∈ ({0, 3, 4, 10} : Finset (Fin 11)),
      algebraMap K L g.2.2.1 * C.ψ (X w) + algebraMap K L g.2.2.2 ≠ 0 := by
  have hv := MobiusGraphFactor.vars_mobGraph hg (by decide : (0 : Fin 8) ≠ 4)
  have hs : (mobGraph g 0 4).vars ⊆ {0, 1, 2, 4} := by rw [hv]; decide
  have h4 : (4 : Fin 8) ∈ (mobGraph g 0 4).vars := by rw [hv]; decide
  have hi := MobiusGraphFactor.irreducible_mobGraph hg (by decide : (0 : Fin 8) ≠ 4)
  obtain ⟨haL, hA⟩ := C.finite_face_chart hP hMA hvars hC hs h4 hi hNo hAll hj hd
  exact ⟨C.fixed_face_identity hg hMA hGA ha7 he hC haL (hA 3 (Or.inr rfl)),
    C.fixed_face_denominators hg hMA ha7 he hC haL (hA 3 (Or.inr rfl))⟩

end Context
end
end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
