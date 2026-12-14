/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorCoordinateRoots

/-!
# Independence for comparing the third and fourth upper cubes

The seven raw coordinates x3,x4,x13,x14,x23,x24,x34 together with y234
are independent on any prime divisor with active x12. This is
the comparison Jacobian in Lemma 3 of the reviewed private-graph proof.
It does not by itself prove that the common output descends to two inputs.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux
open IntegrableSystems.CubeType.O2DirectPhase3.DiagTypeAux
open IntegrableSystems.CubeType.O2DirectPhase3.DerivationAdjoin

noncomputable section

namespace Context

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The raw coordinates in the two private triples and their common input. -/
def comparisonRaw : Fin 7 → Fin 11 := ![3, 4, 6, 7, 8, 9, 10]

/-- The two private triples, common raw input, and last lower root. -/
def comparisonCoordinates (C : Context K L) (P : MvPolynomial (Fin 8) K) : Fin 8 → L :=
  Fin.lastCases (C.root P 3) (fun i ↦ C.ψ (X (comparisonRaw i)))

end Context

private theorem tri_map {K L ι κ : Type*} [Field K] [Field L] [Algebra K L]
    (δ : κ → Derivation K L L) (g : κ → L) (f : ι → κ) (l : List ι)
    (ht : TriOK (δ ∘ f) (g ∘ f) l) : TriOK δ g (l.map f) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    refine ⟨ht.1, ?_, ih ht.2.2⟩
    intro j hj
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
    exact ht.2.1 k hk

private theorem tri_kronecker {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    [DecidableEq ι] (δ : ι → Derivation K L L) (g : ι → L)
    (hd : ∀ i j, δ i (g j) = if j = i then 1 else 0)
    (l : List ι) (hl : l.Nodup) : TriOK δ g l := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    have hn := List.nodup_cons.mp hl
    refine ⟨?_, ?_, ih hn.2⟩
    · simp [hd]
    · intro j hj
      rw [hd, ite_eq_right]
      intro he
      exact hn.1 (he ▸ hj)

variable {K : Type*} [Field K] [CharZero K]

/-- The exact eight coordinates used to compare the two upper evaluations
are independent. No GenericAgree, algebraic closure or NoE3 assumption is used. -/
theorem comparisonCoordinates_algebraicIndependent
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    (h5 : (5 : Fin 11) ∈ H.vars)
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hMA : PolyMA P) (hvars : P.vars = univ) :
    AlgebraicIndependent K ((ofPrime H).comparisonCoordinates P) := by
  let C := ofPrime H
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  let δ : Fin 8 → Derivation K (resF (Ideal.span {H})) (resF (Ideal.span {H})) :=
    Fin.lastCases (coordinateDeriv H 5 0)
      (fun i ↦ coordinateDeriv H 5 (Context.comparisonRaw i))
  have hden := psi_pderiv_ne_zero H h5
  have ha : C.aL P 3 ≠ 0 := C.aL_ne hMA hvars h5 (by decide)
  have hW : C.ψ (lowerW (evalP P) 0 3) ≠ 0 :=
    C.W_ne hirr hMA hvars h5 (by decide) (by decide)
  have hlast : δ 7 (C.comparisonCoordinates P 7) ≠ 0 :=
    coordinateDeriv_root_ne H 5 0 hden hMA ha (by decide) hW
  have hraw : ∀ i : Fin 7, Context.comparisonRaw i ≠ 5 := by decide
  have hx : ∀ i j : Fin 7,
      δ i.castSucc (C.comparisonCoordinates P j.castSucc) = if j = i then 1 else 0 := by
    intro i j
    have hinj : Injective Context.comparisonRaw := by decide
    simpa only [δ, Context.comparisonCoordinates, Fin.lastCases_castSucc, hinj.eq_iff]
      using coordinateDeriv_X H 5 (Context.comparisonRaw i) hden (hraw j)
  have hz : ∀ j : Fin 7, δ 7 (C.comparisonCoordinates P j.castSucc) = 0 := by
    intro j
    change δ (Fin.last 7) (C.comparisonCoordinates P j.castSucc) = 0
    simp only [δ, Context.comparisonCoordinates, Fin.lastCases_last, Fin.lastCases_castSucc]
    have he := coordinateDeriv_X H 5 0 hden (hraw j)
    have hn : Context.comparisonRaw j ≠ 0 := by fin_cases j <;> decide
    simpa only [ite_eq_right hn] using he
  have htail : TriOK δ (C.comparisonCoordinates P)
      (([6, 5, 4, 3, 2, 1, 0] : List (Fin 7)).map Fin.castSucc) := by
    apply tri_map
    exact tri_kronecker _ _ hx _ (by decide)
  have ht : TriOK δ (C.comparisonCoordinates P) [7, 6, 5, 4, 3, 2, 1, 0] := by
    refine ⟨hlast, ?_, htail⟩
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hz 6
    · exact hz 5
    · exact hz 4
    · exact hz 3
    · exact hz 2
    · exact hz 1
    · exact hz 0
  exact algebraicIndependent_of_tri δ _ _ (by decide)
    (fun i ↦ by fin_cases i <;> decide) ht

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
