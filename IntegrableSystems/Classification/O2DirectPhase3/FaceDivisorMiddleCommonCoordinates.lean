/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleDominance
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorCoordinateRoots

/-!
# Joint independent middle upper-comparison coordinates

The seven free raw coordinates and lower0 are independent over K. The
actual normalized derivative in raw0, with implicit pivot raw7, moves
only the root in this tuple. This identifies the two literal upper
private triples and common pair(raw8,lower0), without any cube symmetry.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial O2Direct O2DirectPhase2 FaceLemmaAux DiagTypeAux DerivationAdjoin

noncomputable section

namespace Context
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Literal free raw indices for the middle upper comparison. -/
def middleComparisonRaw : Fin 7 → Fin 11 := ![2, 3, 5, 6, 8, 9, 10]

/-- Private raw triple of upper cube1. -/
def middleUpperTwoPrivate (C : Context K L) : Fin 3 → L :=
  ![C.ψ (X 2), C.ψ (X 5), C.ψ (X 9)]

/-- Private raw triple of upper cube2. -/
def middleUpperThreePrivate (C : Context K L) : Fin 3 → L :=
  ![C.ψ (X 3), C.ψ (X 6), C.ψ (X 10)]

/-- The seven raw comparison coordinates with the middle retained lower root y123. -/
def middleComparisonCoordinates (C : Context K L) (P : MvPolynomial (Fin 8) K) : Fin 8 → L :=
  Fin.lastCases (C.root P 0) (fun i ↦ C.ψ (X (middleComparisonRaw i)))

/-- The common pair retained by the literal D6 upper comparison. -/
def middleUpperCommonPair (C : Context K L) (P : MvPolynomial (Fin 8) K) : Fin 2 → L :=
  ![C.ψ (X 8), C.root P 0]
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
theorem middleComparisonCoordinates_algebraicIndependent
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    (h7 : (7 : Fin 11) ∈ H.vars)
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hMA : PolyMA P) (hvars : P.vars = univ) :
    AlgebraicIndependent K ((ofPrime H).middleComparisonCoordinates P) := by
  let C := ofPrime H
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  let δ : Fin 8 → Derivation K (resF (Ideal.span {H})) (resF (Ideal.span {H})) :=
    Fin.lastCases (coordinateDeriv H 7 0)
      (fun i ↦ coordinateDeriv H 7 (Context.middleComparisonRaw i))
  have hden := psi_pderiv_ne_zero H h7
  have ha : C.aL P 0 ≠ 0 := C.aL_ne hMA hvars h7 (by decide)
  have hW : C.ψ (lowerW (evalP P) 0 0) ≠ 0 :=
    C.W_ne hirr hMA hvars h7 (by decide) (by decide)
  have hlast : δ 7 (C.middleComparisonCoordinates P 7) ≠ 0 :=
    coordinateDeriv_root_ne H 7 0 hden hMA ha (by decide) hW
  have hraw : ∀ i : Fin 7, Context.middleComparisonRaw i ≠ 7 := by decide
  have hx : ∀ i j : Fin 7,
      δ i.castSucc (C.middleComparisonCoordinates P j.castSucc) = if j = i then 1 else 0 := by
    intro i j
    have hinj : Injective Context.middleComparisonRaw := by decide
    simpa only [δ, Context.middleComparisonCoordinates, Fin.lastCases_castSucc, hinj.eq_iff]
      using coordinateDeriv_X H 7 (Context.middleComparisonRaw i) hden (hraw j)
  have hz : ∀ j : Fin 7, δ 7 (C.middleComparisonCoordinates P j.castSucc) = 0 := by
    intro j
    change δ (Fin.last 7) (C.middleComparisonCoordinates P j.castSucc) = 0
    simp only [δ, Context.middleComparisonCoordinates, Fin.lastCases_last, Fin.lastCases_castSucc]
    have he := coordinateDeriv_X H 7 0 hden (hraw j)
    have hn : Context.middleComparisonRaw j ≠ 0 := by fin_cases j <;> decide
    simpa only [ite_eq_right hn] using he
  have htail : TriOK δ (C.middleComparisonCoordinates P)
      (([6, 5, 4, 3, 2, 1, 0] : List (Fin 7)).map Fin.castSucc) := by
    apply tri_map
    exact tri_kronecker _ _ hx _ (by decide)
  have ht : TriOK δ (C.middleComparisonCoordinates P) [7, 6, 5, 4, 3, 2, 1, 0] := by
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

private def middleComparisonIndex : (Fin 3 ⊕ Fin 3) ⊕ Fin 2 → Fin 8 :=
  Sum.elim (Sum.elim ![0, 2, 5] ![1, 3, 6]) ![4, 7]

/-- The actual two private triples and the middle common pair are jointly independent. -/
theorem middle_upper_private_common_independent
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    (h7 : (7 : Fin 11) ∈ H.vars)
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hMA : PolyMA P) (hvars : P.vars = univ) :
    AlgebraicIndependent K (Sum.elim
      (Sum.elim (ofPrime H).middleUpperTwoPrivate (ofPrime H).middleUpperThreePrivate)
      ((ofPrime H).middleUpperCommonPair P)) := by
  have hi := (middleComparisonCoordinates_algebraicIndependent H h7 hirr hMA hvars).comp
    middleComparisonIndex (by decide)
  convert hi using 1
  funext i
  rcases i with (i | i) | i
  all_goals fin_cases i <;> rfl

end
end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
