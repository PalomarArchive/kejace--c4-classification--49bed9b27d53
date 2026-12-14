/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorUpperAffine

/-!
# Transferring affine upper relations to the private graph

For a polynomial affine in slot four and omitting slot seven, vanishing
on the actual fourth upper cube implies divisibility by the primitive
private graph. The six remaining entries are independent. Clearing the
private denominator therefore gives a polynomial identity; primality of
the graph removes that denominator.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux

noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem omit_add {p q : MvPolynomial (Fin 8) K} {j : Fin 8}
    (hp : j ∉ p.vars) (hq : j ∉ q.vars) : j ∉ (p + q).vars := by
  intro hm
  exact (mem_union.mp (vars_add_subset p q hm)).elim hp hq

private theorem omit_mul {p q : MvPolynomial (Fin 8) K} {j : Fin 8}
    (hp : j ∉ p.vars) (hq : j ∉ q.vars) : j ∉ (p * q).vars := by
  intro hm
  exact (mem_union.mp (vars_mul p q hm)).elim hp hq

private theorem omit_pair (p : MvPolynomial (Fin 2) K) {j : Fin 8}
    (hj : ∀ i, (![0, 2] : Fin 2 → Fin 8) i ≠ j) :
    j ∉ (rename (![0, 2] : Fin 2 → Fin 8) p).vars := by
  intro hm
  obtain ⟨i, _, he⟩ := mem_image.mp (vars_rename _ _ hm)
  exact hj i he

namespace Context

variable (C : Context K L)

/-- Any affine slot-four relation on the upper chart is divisible by
the reduced private graph in ambient slots (0,2,4). -/
theorem lowerOne_graph_dvd_of_affine_vanish [Infinite K] [CharZero L]
    {P Q : MvPolynomial (Fin 8) K} (hP : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hs : C.h.vars ⊆ {0, 1, 2, 5})
    (h5 : (5 : Fin 11) ∈ C.h.vars)
    {a b : MvPolynomial (Fin 2) K} (hb : b ≠ 0) (hcop : IsRelPrime a b)
    (hbL : aeval C.lowerOnePair b ≠ 0)
    (hr : C.root P 1 = aeval C.lowerOnePair a / aeval C.lowerOnePair b)
    (hQ4 : Q.degreeOf 4 ≤ 1) (hQ7 : (7 : Fin 8) ∉ Q.vars)
    (hz : aeval (C.upN P 3) Q = 0) :
    rename ![0, 2, 4] (RationalGraphThree.graph a b) ∣ Q := by
  let μ : MvPolynomial (Fin 8) K := rename ![0, 2] a
  let ν : MvPolynomial (Fin 8) K := rename ![0, 2] b
  let g : MvPolynomial (Fin 8) K := rename ![0, 2, 4] (RationalGraphThree.graph a b)
  have hμ4 : (4 : Fin 8) ∉ μ.vars := omit_pair a (by decide)
  have hν4 : (4 : Fin 8) ∉ ν.vars := omit_pair b (by decide)
  have hμ7 : (7 : Fin 8) ∉ μ.vars := omit_pair a (by decide)
  have hν7 : (7 : Fin 8) ∉ ν.vars := omit_pair b (by decide)
  have hrename (p : MvPolynomial (Fin 2) K) :
      aeval (C.upN P 3) (rename (![0, 2] : Fin 2 → Fin 8) p) =
        aeval C.lowerOnePair p := by
    rw [aeval_rename]
    have ht : C.upN P 3 ∘ (![0, 2] : Fin 2 → Fin 8) = C.lowerOnePair := by
      funext i
      fin_cases i <;> rfl
    rw [ht]
  let R := ν * evalVarZero 4 Q + μ * pderiv 4 Q
  have hR4 : (4 : Fin 8) ∉ R.vars :=
    omit_add (omit_mul hν4 (notMem_vars_evalVarZero 4 Q))
      (omit_mul hμ4 (notMem_vars_pderiv_of_deg_le_one hQ4))
  have hR7 : (7 : Fin 8) ∉ R.vars :=
    omit_add (omit_mul hν7 (fun hm ↦ hQ7 (vars_evalVarZero_subset 4 Q hm)))
      (omit_mul hμ7 (fun hm ↦ hQ7 (vars_pderiv_subset 4 Q hm)))
  have hReval : aeval (C.upN P 3) R = 0 := by
    have he := congrArg (aeval (C.upN P 3)) (eq_pderiv_mul_X_add_of_deg_le_one hQ4)
    simp only [hz, map_add, map_mul, aeval_X] at he
    change 0 = aeval (C.upN P 3) (pderiv 4 Q) * C.root P 1 +
      aeval (C.upN P 3) (evalVarZero 4 Q) at he
    rw [hr] at he
    field_simp [hbL] at he
    simp only [R, μ, ν, map_add, map_mul, hrename]
    linear_combination -he
  have hR : R = 0 := by
    by_contra hne
    exact C.upper_six_ne hP hMA hvars hs h5 (Or.inr rfl) hne hR4 hR7 hReval
  have hg : g = ν * X 4 - μ := by
    simp only [g, RationalGraphThree.graph, map_sub, map_mul, rename_X, rename_rename]
    have ht : (![0, 2, 4] : Fin 3 → Fin 8) ∘ Fin.castSucc = ![0, 2] := by
      funext i
      fin_cases i <;> rfl
    rw [ht]
    rfl
  have hprime : Prime g := prime_rename_of_injective (by decide)
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp (RationalGraphThree.irreducible_graph hb hcop))
  have hν : ν ≠ 0 := by
    intro he
    exact hb (rename_injective (![0, 2] : Fin 2 → Fin 8) (by decide)
      (by simpa only [map_zero] using he))
  have hgd : g.degreeOf 4 = 1 := by
    exact (degreeOf_rename_of_injective (R := K)
      (by decide : Injective (![0, 2, 4] : Fin 3 → Fin 8)) 2).trans
      (RationalGraphThree.degreeOf_two_graph hb)
  have hnot : ¬ g ∣ ν := by
    intro hd
    have hle := CoprimePairBounds.degreeOf_le_of_dvd hd hν 4
    have hv : ν.degreeOf 4 = 0 := by
      simpa only [mem_vars_iff_degreeOf_ne_zero, not_not] using hν4
    rw [hgd, hv] at hle
    omega
  have hdiv : g ∣ ν * Q := by
    refine ⟨pderiv 4 Q, ?_⟩
    calc
      ν * Q = ν * (pderiv 4 Q * X 4 + evalVarZero 4 Q) :=
        congrArg (ν * ·) (eq_pderiv_mul_X_add_of_deg_le_one hQ4)
      _ = g * pderiv 4 Q := by
        rw [hg]
        dsimp only [R] at hR
        linear_combination hR
  exact (hprime.dvd_mul.mp hdiv).resolve_left hnot

end Context

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
