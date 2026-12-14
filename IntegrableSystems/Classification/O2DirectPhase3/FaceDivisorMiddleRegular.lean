/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleLower

/-!
# Six independent upper entries on the literal middle-face chart

For a divisor on raw slots `{0,1,4,7}` using raw slot 7, the entries of
upper cubes 1 and 2 outside slots 5 and 7 have nondegenerate triangular
Jacobians. The argument uses only the lower cubes omitting raw slot 7.
This is the Jacobian part of other-face-placements draft 1, Lemma 2.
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
namespace Context

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (C : Context K L)
variable (P : MvPolynomial (Fin 8) K)

private def freeFace (w : Fin 11) : Bool := decide (w ∉ ({0, 1, 4, 7} : Finset (Fin 11)))

private def diagB : Ent → Fin 11 → Bool
  | .raw v, w => v == w
  | .low ℓ, w => inB ℓ w && outB ℓ 7
  | .top, _ => false

private def zeroB : Ent → Fin 11 → Bool
  | .raw v, w => v != w
  | .low ℓ, w => outB ℓ w && outB ℓ 7
  | .top, _ => true

private def triB (sp : Fin 8 → Fin 11) (i : Fin 4) : List (Fin 8) → Bool
  | [] => true
  | k :: l => diagB (upEnt i k) (sp k) && freeFace (sp k) &&
      l.all (fun j ↦ zeroB (upEnt i j) (sp k)) && triB sp i l

variable {P}

private theorem free_of_face (hs : C.h.vars ⊆ {0, 1, 4, 7}) {w : Fin 11}
    (hw : freeFace w = true) : w ∉ C.h.vars :=
  fun hm ↦ (of_decide_eq_true hw) (hs hm)

private theorem diag_ok [Infinite K] (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hs : C.h.vars ⊆ {0, 1, 4, 7}) (h7 : (7 : Fin 11) ∈ C.h.vars)
    {e : Ent} {w : Fin 11} (hdb : diagB e w = true) (hw : freeFace w = true) :
    C.D w (C.entN P e) ≠ 0 := by
  have hf := C.free_of_face hs hw
  cases e with
  | raw v =>
    simp only [diagB, beq_iff_eq] at hdb
    subst hdb
    simp [entN, C.D_X hf]
  | low ℓ =>
    simp only [diagB, Bool.and_eq_true] at hdb
    exact C.D_root_ne hf (C.aL_ne hMA hvars h7 hdb.2)
      (C.W_ne hirr hMA hvars h7 hdb.2 hdb.1)
  | top => simp [diagB] at hdb

private theorem zero_ok [Infinite K] (hMA : PolyMA P) (hvars : P.vars = univ)
    (hs : C.h.vars ⊆ {0, 1, 4, 7}) (h7 : (7 : Fin 11) ∈ C.h.vars)
    {e : Ent} {w : Fin 11} (hzb : zeroB e w = true) (hw : freeFace w = true) :
    C.D w (C.entN P e) = 0 := by
  have hf := C.free_of_face hs hw
  cases e with
  | raw v =>
    simp only [zeroB, bne_iff_ne, ne_eq] at hzb
    simp [entN, C.D_X hf, hzb]
  | low ℓ =>
    simp only [zeroB, Bool.and_eq_true] at hzb
    exact C.D_root_out hMA hf (C.aL_ne hMA hvars h7 hzb.2) hzb.1
  | top => simp [entN]

private theorem tri_of_bool [Infinite K] (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hs : C.h.vars ⊆ {0, 1, 4, 7}) (h7 : (7 : Fin 11) ∈ C.h.vars)
    (sp : Fin 8 → Fin 11) (i : Fin 4) :
    ∀ l : List (Fin 8), triB sp i l = true → TriOK (fun k ↦ C.D (sp k)) (C.upN P i) l
  | [], _ => trivial
  | k :: l, hb => by
    simp only [triB, Bool.and_eq_true, List.all_eq_true] at hb
    obtain ⟨⟨⟨hd, hf⟩, hz⟩, hr⟩ := hb
    exact ⟨C.diag_ok hirr hMA hvars hs h7 hd hf,
      fun j hj ↦ C.zero_ok hMA hvars hs h7 (hz j hj) hf,
      tri_of_bool hirr hMA hvars hs h7 sp i l hr⟩

/-- Derivative rows for literal upper cube 1 on the middle face. -/
def middleUpperTwoRows : Fin 8 → Fin 11 := ![2, 5, 8, 9, 3, 0, 10, 0]

/-- Derivative rows for literal upper cube 2 on the middle face. -/
def middleUpperThreeRows : Fin 8 → Fin 11 := ![3, 6, 8, 10, 5, 0, 9, 0]

/-- The six entries of upper cube 1 have a triangular nondegenerate Jacobian. -/
theorem middleUpperTwo_tri [Infinite K] (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hs : C.h.vars ⊆ {0, 1, 4, 7}) (h7 : (7 : Fin 11) ∈ C.h.vars) :
    TriOK (fun k ↦ C.D (middleUpperTwoRows k)) (C.upN P 1) [6, 4, 2, 3, 1, 0] :=
  C.tri_of_bool hirr hMA hvars hs h7 middleUpperTwoRows 1 _ (by decide)

/-- The corresponding triangular Jacobian for upper cube 2. -/
theorem middleUpperThree_tri [Infinite K] (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hs : C.h.vars ⊆ {0, 1, 4, 7}) (h7 : (7 : Fin 11) ∈ C.h.vars) :
    TriOK (fun k ↦ C.D (middleUpperThreeRows k)) (C.upN P 2) [6, 4, 2, 3, 1, 0] :=
  C.tri_of_bool hirr hMA hvars hs h7 middleUpperThreeRows 2 _ (by decide)

/-- A nonzero polynomial in the six entries other than slots 5 and 7 survives
at either upper cube. This is the exact algebraic independence used below. -/
theorem middle_upper_six_ne [Infinite K] [CharZero L] (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hs : C.h.vars ⊆ {0, 1, 4, 7}) (h7 : (7 : Fin 11) ∈ C.h.vars)
    {i : Fin 4} (hi : i = 1 ∨ i = 2) {Q : MvPolynomial (Fin 8) K}
    (hQ : Q ≠ 0) (hQ5 : (5 : Fin 8) ∉ Q.vars) (hQ7 : (7 : Fin 8) ∉ Q.vars) :
    aeval (C.upN P i) Q ≠ 0 := by
  have hv : Q.vars ⊆ ([6, 4, 2, 3, 1, 0] : List (Fin 8)).toFinset := by
    intro k hk
    have hk5 : k ≠ 5 := fun he ↦ hQ5 (he ▸ hk)
    have hk7 : k ≠ 7 := fun he ↦ hQ7 (he ▸ hk)
    fin_cases k <;> simp_all
  rcases hi with rfl | rfl
  · exact aeval_ne_zero_of_tri _ _ _ (by decide)
      (C.middleUpperTwo_tri hirr hMA hvars hs h7) hQ hv
  · exact aeval_ne_zero_of_tri _ _ _ (by decide)
      (C.middleUpperThree_tri hirr hMA hvars hs h7) hQ hv

end Context
end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
