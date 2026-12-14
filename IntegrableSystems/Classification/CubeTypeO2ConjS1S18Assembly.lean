module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Sigma

/-!
# S1.8: the assemblies `ConstDvd` (O2F-86j) and `ExitConst` (O2F-86u)

Ticket `docs/formalization/o2-conjS-S18-tickets.md` §4 (86j, 86u), §7 (DAG). Pure logic over the
named Props of `CubeTypeO2ConjS1S18`; the reversal `σ` is the proved `sigmaS18` (O2F-83k).

* **`constDvd_of`** (Theorem 86.14): `FirstPairR`, `Prop86_5c`, `SecondPairConstR`, `Rem47_1c`,
  `KZeroDvd` give `ConstDvd`.
* **`exitConst_of`** (Theorems 65.11, 86.10, 87.5): `FirstPairR`, `Prop65_9`, `SecondPairMobR`,
  `Prop86_8R`, `Prop86_9`, `Prop87_2`, `Prop87_4`, `WFormV`, `Prop86_11`, `Prop87_3` give
  `ExitConst`; the level-two zero `{6}` is reduced to `{4}` by `sigmaS18`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-- **O2F-86j. Theorem 86.14 from the named Props.** -/
theorem constDvd_of (h86e : FirstPairR (K := K)) (h86f : Prop86_5c (K := K))
    (h86g : SecondPairConstR (K := K)) (h86h : Rem47_1c (K := K)) (h86i : KZeroDvd (K := K)) :
    ConstDvd (K := K) := by
  intro R E m hS hm
  rcases h86e R E m hS with hKp | hL
  · rcases h86g R E m hS hm hKp with hC0 | hL
    · exact h86i R E m hS hm (h86h R E m hS hm hKp hC0)
    · exact h86i R E m hS hm (h86f R E m hS hm hL)
  · exact h86i R E m hS hm (h86f R E m hS hm hL)

/-- The Möbius case with level-two zero `{4}` (`g′ ≡ 0`, `λ₄ ≡ 0`) is impossible. -/
private theorem false_of_lam4 (h86e : FirstPairR (K := K)) (h86o : Prop87_2 (K := K))
    (h86p : Prop87_4 (K := K)) (h86q : WFormV (K := K)) (h86r : Prop86_11 (K := K))
    (h86s : Prop87_3 (K := K)) (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K)
    (hS : S18Setting R E m) (hm : mobDet m ≠ 0) (hG : E.GZero) (h4 : E.lam 4 = 0) : False := by
  have hL : IsTypeL R E m := by
    rcases h86e R E m hS with hKp | hL
    · exact h86p R E m hS hm hG h4 hKp
    · exact hL
  obtain ⟨-, hv⟩ := h86o R E m hS hm hG h4 hL
  have key : ∀ v : Fin 8, (v = 2 ∨ v = 3) → SingleSupp R E m v → False := by
    intro v hv23 hsv
    have hv123 : v ∈ ({1, 2, 3} : Finset (Fin 8)) := by
      rcases hv23 with rfl | rfl <;> decide
    have hw := h86q R E m v hS hm hv123 hsv
    exact h86s R E m v hS hm hG h4 hv23 hw (h86r R E m v hS hm hG hv123 hw)
  rcases hv with h2 | h3
  · exact key 2 (Or.inl rfl) h2
  · exact key 3 (Or.inr rfl) h3

/-- **O2F-86u. Theorems 65.11, 86.10, 87.5 from the named Props.** -/
theorem exitConst_of (h86e : FirstPairR (K := K)) (h86k : Prop65_9 (K := K))
    (h86l : SecondPairMobR (K := K)) (h86m : Prop86_8R (K := K)) (h86n : Prop86_9 (K := K))
    (h86o : Prop87_2 (K := K)) (h86p : Prop87_4 (K := K)) (h86q : WFormV (K := K))
    (h86r : Prop86_11 (K := K)) (h86s : Prop87_3 (K := K)) : ExitConst (K := K) := by
  intro R E m hS
  by_contra hm
  by_cases hG : E.GZero
  · by_cases h4 : E.lam 4 = 0
    · exact false_of_lam4 h86e h86o h86p h86q h86r h86s R E m hS hm hG h4
    by_cases h6 : E.lam 6 = 0
    · obtain ⟨E', hS', hG', h4', -⟩ := sigmaS18 R E m hS
      exact false_of_lam4 h86e h86o h86p h86q h86r h86s _ E' m hS' hm (hG'.mpr hG) (h4'.mpr h6)
    have hL : IsTypeL R E m := by
      rcases h86e R E m hS with hKp | hL
      · exact h86l R E m hS hm hKp (fun ⟨_, h⟩ ↦ h.elim h4 h6)
      · exact hL
    obtain ⟨v, hv, hsv⟩ := h86m R E m hS hm hG h4 h6 hL
    refine h86n R E m v hS hm hG hsv ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, h6⟩
    · exact Or.inr (Or.inr ⟨rfl, h4, h6⟩)
    · exact Or.inr (Or.inl ⟨rfl, h4⟩)
  · have hL : IsTypeL R E m := by
      rcases h86e R E m hS with hKp | hL
      · exact h86l R E m hS hm hKp (fun ⟨h, _⟩ ↦ hG h)
      · exact hL
    exact h86k R E m hS hm hG hL

end

end IntegrableSystems.CubeType.O2ConjS1
