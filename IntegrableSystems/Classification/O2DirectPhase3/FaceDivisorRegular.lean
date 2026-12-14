/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorContext

/-!
# Two upper cubes remain regular on a face divisor

On any divisor supported in `{x,x1,x2,x12}` and using `x12`, the six entries of
upper cubes 3 and 4 other than slot 4 have triangular Jacobians with nonzero
 diagonal. Thus their fourth split determinants do not vanish. Their upper
coefficient vectors cannot both vanish, including a projective value in slot 4.

This is the explicit genericity argument of Lemma 5 in the reviewed
`o2-face-constant-fibre-20261201/draft-1.md`, also verified for general face
factors in `o2-face-nonconstant-descent-20261201/draft-0.md`, Lemma 3.
No GenericAgree, NoE3, or constant-root assumption enters this part of the proof.
It does not assert nonzero upper slopes or the face-type conclusion.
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

/-- The affine values of the upper-cube entries. -/
def entN : Ent → L
  | .raw v => C.ψ (X v)
  | .low ℓ => C.root P ℓ
  | .top => 0

def upN (i : Fin 4) (k : Fin 8) : L := C.entN P (upEnt i k)

private def freeFace (w : Fin 11) : Bool := decide (w ∉ ({0, 1, 2, 5} : Finset (Fin 11)))

private def diagB : Ent → Fin 11 → Bool
  | .raw v, w => v == w
  | .low ℓ, w => inB ℓ w && outB ℓ 5
  | .top, _ => false

private def zeroB : Ent → Fin 11 → Bool
  | .raw v, w => v != w
  | .low ℓ, w => outB ℓ w && outB ℓ 5
  | .top, _ => true

private def triB (sp : Fin 8 → Fin 11) (i : Fin 4) : List (Fin 8) → Bool
  | [] => true
  | k :: l => diagB (upEnt i k) (sp k) && freeFace (sp k) &&
      l.all (fun j ↦ zeroB (upEnt i j) (sp k)) && triB sp i l

variable {P}

private theorem free_of_face (hs : C.h.vars ⊆ {0, 1, 2, 5}) {w : Fin 11}
    (hw : freeFace w = true) : w ∉ C.h.vars :=
  fun hm ↦ (of_decide_eq_true hw) (hs hm)

private theorem diag_ok [Infinite K] (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hs : C.h.vars ⊆ {0, 1, 2, 5}) (h5 : (5 : Fin 11) ∈ C.h.vars)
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
    exact C.D_root_ne hf (C.aL_ne hMA hvars h5 hdb.2)
      (C.W_ne hirr hMA hvars h5 hdb.2 hdb.1)
  | top => simp [diagB] at hdb

private theorem zero_ok [Infinite K] (hMA : PolyMA P) (hvars : P.vars = univ)
    (hs : C.h.vars ⊆ {0, 1, 2, 5}) (h5 : (5 : Fin 11) ∈ C.h.vars)
    {e : Ent} {w : Fin 11} (hzb : zeroB e w = true) (hw : freeFace w = true) :
    C.D w (C.entN P e) = 0 := by
  have hf := C.free_of_face hs hw
  cases e with
  | raw v =>
    simp only [zeroB, bne_iff_ne, ne_eq] at hzb
    simp [entN, C.D_X hf, hzb]
  | low ℓ =>
    simp only [zeroB, Bool.and_eq_true] at hzb
    exact C.D_root_out hMA hf (C.aL_ne hMA hvars h5 hzb.2) hzb.1
  | top => simp [entN]

private theorem tri_of_bool [Infinite K] (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hs : C.h.vars ⊆ {0, 1, 2, 5}) (h5 : (5 : Fin 11) ∈ C.h.vars)
    (sp : Fin 8 → Fin 11) (i : Fin 4) :
    ∀ l : List (Fin 8), triB sp i l = true → TriOK (fun k ↦ C.D (sp k)) (C.upN P i) l
  | [], _ => trivial
  | k :: l, hb => by
    simp only [triB, Bool.and_eq_true, List.all_eq_true] at hb
    obtain ⟨⟨⟨hd, hf⟩, hz⟩, hr⟩ := hb
    exact ⟨C.diag_ok hirr hMA hvars hs h5 hd hf,
      fun j hj ↦ C.zero_ok hMA hvars hs h5 (hz j hj) hf,
      tri_of_bool hirr hMA hvars hs h5 sp i l hr⟩

/-- The partial derivatives for upper cube 3. Its two private coordinates are
`x14` and `x24`, used first in the triangular order. -/
def upperThreeRows : Fin 8 → Fin 11 := ![3, 6, 8, 10, 0, 7, 9, 0]

/-- The partial derivatives for upper cube 4. Its private coordinates are
`x13` and `x23`. -/
def upperFourRows : Fin 8 → Fin 11 := ![4, 7, 9, 10, 0, 6, 8, 0]

/-- The six entries of upper cube 3 have a triangular nondegenerate Jacobian. -/
theorem upperThree_tri [Infinite K] (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hs : C.h.vars ⊆ {0, 1, 2, 5}) (h5 : (5 : Fin 11) ∈ C.h.vars) :
    TriOK (fun k ↦ C.D (upperThreeRows k)) (C.upN P 2) [5, 6, 3, 2, 1, 0] :=
  C.tri_of_bool hirr hMA hvars hs h5 upperThreeRows 2 _ (by decide)

/-- The corresponding triangular Jacobian for upper cube 4. -/
theorem upperFour_tri [Infinite K] (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hs : C.h.vars ⊆ {0, 1, 2, 5}) (h5 : (5 : Fin 11) ∈ C.h.vars) :
    TriOK (fun k ↦ C.D (upperFourRows k)) (C.upN P 3) [5, 6, 3, 2, 1, 0] :=
  C.tri_of_bool hirr hMA hvars hs h5 upperFourRows 3 _ (by decide)

/-- A nonzero polynomial in the six entries other than slots 4 and 7 survives
at either upper cube. This is the exact algebraic independence used below. -/
theorem upper_six_ne [Infinite K] [CharZero L] (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hs : C.h.vars ⊆ {0, 1, 2, 5}) (h5 : (5 : Fin 11) ∈ C.h.vars)
    {i : Fin 4} (hi : i = 2 ∨ i = 3) {Q : MvPolynomial (Fin 8) K}
    (hQ : Q ≠ 0) (hQ4 : (4 : Fin 8) ∉ Q.vars) (hQ7 : (7 : Fin 8) ∉ Q.vars) :
    aeval (C.upN P i) Q ≠ 0 := by
  have hv : Q.vars ⊆ ([5, 6, 3, 2, 1, 0] : List (Fin 8)).toFinset := by
    intro k hk
    have hk4 : k ≠ 4 := fun he ↦ hQ4 (he ▸ hk)
    have hk7 : k ≠ 7 := fun he ↦ hQ7 (he ▸ hk)
    fin_cases k <;> simp_all
  rcases hi with rfl | rfl
  · exact aeval_ne_zero_of_tri _ _ _ (by decide)
      (C.upperThree_tri hirr hMA hvars hs h5) hQ hv
  · exact aeval_ne_zero_of_tri _ _ _ (by decide)
      (C.upperFour_tri hirr hMA hvars hs h5) hQ hv

/-- The fourth split determinant survives with arbitrary numerators in slots
4 and 7. It is independent of both of those slots. -/
theorem upper_splitDet_ne [Infinite K] [CharZero L] (hirr : Irreducible P)
    (hMA : PolyMA P) (hvars : P.vars = univ) (hs : C.h.vars ⊆ {0, 1, 2, 5})
    (h5 : (5 : Fin 11) ∈ C.h.vars) {i : Fin 4} (hi : i = 2 ∨ i = 3)
    (n : Fin 8 → L) (hn : ∀ k, k ≠ 4 → k ≠ 7 → n k = C.upN P i k) :
    aeval n (splitDet P 4) ≠ 0 := by
  have he : aeval n (splitDet P 4) = aeval (C.upN P i) (splitDet P 4) := by
    refine aeval_congr_vars fun k hk ↦ hn k ?_ ?_
    · exact fun e ↦ notMem_vars_splitDet_self hMA 4 (e ▸ hk)
    · exact fun e ↦ notMem_vars_splitDet_seven hMA 4 (e ▸ hk)
  rw [he]
  exact C.upper_six_ne hirr hMA hvars hs h5 hi
    (splitDet_ne_zero_of_irrFull hirr hMA hvars (by decide))
    (notMem_vars_splitDet_self hMA 4) (notMem_vars_splitDet_seven hMA 4)

/-- Both upper coefficient vectors remain nonzero for every projective input
in slot 4; every other input denominator is one. This permits an infinite
slot-4 input, and makes no claim that the upper slope alone is nonzero. -/
theorem upper_projective_regular [Infinite K] [CharZero L] (hirr : Irreducible P)
    (hMA : PolyMA P) (hvars : P.vars = univ) (hs : C.h.vars ⊆ {0, 1, 2, 5})
    (h5 : (5 : Fin 11) ∈ C.h.vars) {i : Fin 4} (hi : i = 2 ∨ i = 3)
    (n d : Fin 8 → L) (hn : ∀ k, k ≠ 4 → k ≠ 7 → n k = C.upN P i k)
    (hd : ∀ k, k ≠ 4 → k ≠ 7 → d k = 1) (hpair : ¬(n 4 = 0 ∧ d 4 = 0)) :
    ¬(homog (evalP P) (update n 7 0) (update d 7 1) = 0 ∧
      homog (evalP P) (update n 7 1) (update d 7 0) = 0) := by
  rintro ⟨hB, hA⟩
  have he := resDel_of_zero hMA (by decide : (4 : Fin 8) ≠ 7) hB hA hpair
  rw [DivCtx.resDel_eq_neg_aeval P hMA (by decide) n d hd, neg_eq_zero] at he
  exact C.upper_splitDet_ne hirr hMA hvars hs h5 hi n hn he

end Context
end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
