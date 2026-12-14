/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleMobius
public import IntegrableSystems.Classification.O2DirectPhase3.FixedGraphTransfer

/-!
# Exact middle Mobius graph identities

The chosen graph on slots05 determines the actual private relation in
the first input and the original output annihilator on slots27. All
identities retain the same graph scaling and actual evaluated denominator.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
open Function Finset MvPolynomial O2Direct FaceLemmaAux DiagTypeAux
open O2ListLevelTwist ParityPencil MobiusGraphFactor FixedGraphTransfer TwoTermDeterminants
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A literal transferred Mobius graph gives the same relation at every
represented private root. The denominator of that representation is explicit. -/
theorem middle_pair_mobius_relation {a b : MvPolynomial (Fin 2) K}
    {m : K × K × K × K}
    (he : rename (![0, 1, 5] : Fin 3 → Fin 8) (RationalGraphThree.graph a b) = mobGraph m 0 5)
    (t : Fin 2 → L) {z : L} (hb : aeval t b ≠ 0) (hr : z = aeval t a / aeval t b) :
    (algebraMap K L m.2.2.1 * t 0 + algebraMap K L m.2.2.2) * z -
      (algebraMap K L m.1 * t 0 + algebraMap K L m.2.1) = 0 := by
  let x : Fin 8 → L := ![t 0, t 1, 0, 0, 0, z, 0, 0]
  have hz : aeval x (rename (![0, 1, 5] : Fin 3 → Fin 8) (RationalGraphThree.graph a b)) = 0 := by
    rw [aeval_rename, RationalGraphThree.graph]
    simp only [map_sub, map_mul, aeval_rename, aeval_X]
    have ht : (x ∘ (![0, 1, 5] : Fin 3 → Fin 8)) ∘ Fin.castSucc = t := by
      funext i
      fin_cases i <;> rfl
    rw [ht]
    change aeval t b * z - aeval t a = 0
    rw [hr]
    field_simp
    ring
  simpa [he, mobGraph, x] using hz

/-- The coefficients of the literal graph identify the original private
annihilator with the output Mobius annihilator on slot2. -/
theorem middle_annihilator_eq_of_graph {P : MvPolynomial (Fin 8) K}
    {a b : MvPolynomial (Fin 2) K} {m : K × K × K × K}
    (he : rename (![0, 1, 5] : Fin 3 → Fin 8) (RationalGraphThree.graph a b) = mobGraph m 0 5) :
    middleFaceAnnihilator P a b = graphDen m 2 * evalVarZero 7 P + graphNum m 2 * pderiv 7 P := by
  let e : Fin 8 → Fin 8 := ![2, 4, 0, 1, 3, 7, 5, 6]
  have hp := congrArg (rename e) he
  simp only [RationalGraphThree.graph, map_sub, map_mul, rename_rename, rename_X] at hp
  have hef : e ∘ ((![0, 1, 5] : Fin 3 → Fin 8) ∘ Fin.castSucc) = middlePrivatePairEmbed := by
    funext i
    fin_cases i <;> rfl
  have her : rename e (mobGraph m 0 5) = mobGraph m 2 7 := by simp [mobGraph, e]
  rw [hef, her] at hp
  change rename middlePrivatePairEmbed b * X 7 - rename middlePrivatePairEmbed a =
    mobGraph m 2 7 at hp
  have h7 (q : MvPolynomial (Fin 2) K) : pderiv 7 (rename middlePrivatePairEmbed q) = 0 :=
    pderiv_eq_zero_of_notMem_vars
      (notMem_vars_rename_middlePrivatePairEmbed q (by decide) (by decide))
  have hb : rename middlePrivatePairEmbed b = graphDen m 2 := by
    have hd := congrArg (pderiv 7) hp
    simpa [pderiv_mul, h7, mobGraph, graphDen] using hd
  have ha : rename middlePrivatePairEmbed a = graphNum m 2 := by
    rw [hb] at hp
    dsimp only [mobGraph, graphDen, graphNum] at hp ⊢
    linear_combination -hp
  simp only [middleFaceAnnihilator, hb, ha]


end
end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
