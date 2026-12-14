/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorAlgebraicRelation

/-!
# Transfer of a private-root kernel factor to the upper determinant

The literal upper-four slice used for relation extraction also transfers
any polynomial generating the constant triple's evaluation kernel to D5.
The actual reduced rational graph will discharge that kernel hypothesis.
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

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem tri_sublist {ι : Type*} (δ : ι → Derivation K L L) (g : ι → L)
    {l m : List ι} (h : l.Sublist m) (ht : TriOK δ g m) : TriOK δ g l := by
  induction h with
  | slnil => trivial
  | cons a h ih => exact ih ht.2.2
  | cons_cons a h ih => exact ⟨ht.1, fun j hj ↦ ht.2.1 j (h.subset hj), ih ht.2.2⟩

namespace Context

variable (C : Context K L) {P h : MvPolynomial (Fin 8) K}

/-- Transfer a kernel factor for `(x4,x24,y124)` through the actual upper
slice. The kernel condition is explicit here and is discharged separately
by the reduced rational graph theorem. -/
theorem lowerOne_kernel_factor_dvd [Infinite K] [CharZero L]
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hC : C.h = rename (faceMap 0) h) (hs : h.vars ⊆ {0, 1, 2, 4})
    (h4 : (4 : Fin 8) ∈ h.vars) (ha : C.aL P 1 ≠ 0)
    (hd : h ∣ splitDet P 5) (hz : aeval (C.upN P 3) (splitDet P 5) = 0)
    {η : MvPolynomial (Fin 3) K}
    (hη : ∀ q : MvPolynomial (Fin 3) K,
      aeval ![C.ψ (X 4), C.ψ (X 9), C.root P 1] q = 0 → η ∣ q) :
    rename ![0, 2, 4] η ∣ splitDet P 5 := by
  have hhs : C.h.vars ⊆ {0, 1, 2, 5} := by rw [hC]; exact firstFace_vars hs
  have h5 : (5 : Fin 11) ∈ C.h.vars := by rw [hC]; exact firstFace_active h4
  have hf : ∀ w : Fin 11, w ∉ ({0, 1, 2, 5} : Finset (Fin 11)) → w ∉ C.h.vars :=
    fun _ hw hm ↦ hw (hhs hm)
  let δ : Fin 8 → Derivation K L L := fun k ↦ C.D (upperFourRows k)
  let t : Fin 3 → Fin 8 := ![0, 2, 4]
  have htri : TriOK δ (C.upN P 3) [6, 3, 1] :=
    tri_sublist δ _ (by decide : ([6, 3, 1] : List (Fin 8)).Sublist [5, 6, 3, 2, 1, 0])
      (C.upperFour_tri hP hMA hvars hhs h5)
  have hkill : ∀ i ∈ ([6, 3, 1] : List (Fin 8)), ∀ j,
      δ i (C.upN P 3 (t j)) = 0 := by
    intro i hi j
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    all_goals fin_cases j <;> dsimp [δ, t, upperFourRows, upN, upEnt, upperRaw, upperLow, entN]
    all_goals first
      | exact C.D7_lowerOne_zero hMA hC hs ha hd
      | exact C.D_root_out_any hMA (hf 8 (by decide)) (by decide)
      | exact C.D_root_out_any hMA (hf 10 (by decide)) (by decide)
      | exact (C.D_X (hf 8 (by decide)) _).trans (ite_eq_right (by decide))
      | exact (C.D_X (hf 10 (by decide)) _).trans (ite_eq_right (by decide))
      | exact (C.D_X (hf 7 (by decide)) _).trans (ite_eq_right (by decide))
  have hvarsD : ∀ k ∈ (splitDet P 5).vars, (∃ j, t j = k) ∨ k ∈ [6, 3, 1] := by
    intro k hk
    have hk5 : k ≠ 5 := fun he ↦ notMem_vars_splitDet_self hMA 5 (he ▸ hk)
    have hk7 : k ≠ 7 := fun he ↦ notMem_vars_splitDet_seven hMA 5 (he ▸ hk)
    fin_cases k <;> simp_all [t, Fin.exists_fin_succ]
  have htuple : C.upN P 3 ∘ t = ![C.ψ (X 4), C.ψ (X 9), C.root P 1] := by
    funext j
    fin_cases j <;> rfl
  have hker : ∀ q : MvPolynomial (Fin 3) K, aeval (C.upN P 3 ∘ t) q = 0 → η ∣ q := by
    simpa only [htuple] using hη
  exact rename_dvd_of_slice δ (C.upN P 3) (by decide : Injective t)
    hker [6, 3, 1] hkill (by decide) htri hvarsD hz

end Context

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
