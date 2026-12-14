module

public import IntegrableSystems.Classification.CubeTypeO2SepLevelTwist
public import IntegrableSystems.Classification.CubeTypeQuarticBinomialPm

/-!
# Separation inputs for the quartic declared list: binomials and the Schwarzian BKP class

Notes `docs/conjectures/o2-mixed-content-cover.md` §14; blueprint `thm:o2e_quartic_sep`.

The quartic part of the expected list, in declared form: the seven GA complementary binomials
`X_A − κ X_B` (`κ ≠ 0`) and the level twists `sBKP^γ` (which contain `BKP_μ` and `sBKP_c` up to
scalars). This module proves `SeparationInputs` for this sublist with an explicit relation:

* `not_u0DeclEquiv_sBKPγ_binomialPoly`: no level twist is declared equivalent to a binomial
  (every member of the declared class of `sBKP^γ` is a multiple of some `sBKP^{γ'}`, which vanishes at
  `(0, 1, …, 1)`, where a binomial does not);
* `not_u0DeclEquiv_sBKPγ_of_eval`, `not_u0DeclEquiv_sBKPγ_prodPoly`: the declared class of a level twist
  vanishes on `X₁ = X₃, X₄ = X₆`; in particular `∏X − κ` is not in it;
* `separationInputs_quartic`: `U0DeclEquiv` on the list is `QuarticRel`: for binomials the explicit
  relation of `u0DeclEquiv_binomialPoly_iff` (`κ² ≠ 1`) and `u0DeclEquiv_binomialPoly_pm_iff`
  (`κ² = 1`); for level twists conjugacy of `γ` in `PGL₂`; nothing across.

Not claimed: the other families of the list (linear, Miwa, edge quadrics, affine, `∏X − κ`), the
guarded sector, O2-E2 on the whole list, O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2SepQuartic

open Function Finset MvPolynomial
open O2MainConditional O2ListLevelTwist O2SepLevelTwist QuarticBinomials

noncomputable section

variable {K : Type*} [Field K]

/-- The point `(0, 1, …, 1)`. -/
def ptZ : Fin 8 → K := fun j ↦ if j = 0 then 0 else 1

theorem eval_ptZ_sBKPγ (γ : K × K × K × K) : eval ptZ (sBKPγ γ) = 0 := by
  obtain ⟨a, b, c, d⟩ := γ
  rw [eval_sBKPγ]
  simp [ptZ]

private theorem prod_ptZ (S : Finset (Fin 8)) :
    ∏ j ∈ S, (ptZ j : K) = if (0 : Fin 8) ∈ S then 0 else 1 := by
  split_ifs with h
  · exact prod_eq_zero h (by simp [ptZ])
  · exact prod_eq_one fun j hj ↦ by
      have : j ≠ 0 := fun e ↦ h (e ▸ hj)
      simp [ptZ, this]

theorem eval_ptZ_binomialPoly (i : Fin 35) {κ : K} (hκ : κ ≠ 0) :
    eval ptZ (binomialPoly i κ) ≠ 0 := by
  have hc := (support_complement i).2.2
  simp only [binomialPoly, map_sub, map_mul, eval_C, map_prod, eval_X, prod_ptZ, hc, mem_compl]
  by_cases h : (0 : Fin 8) ∈ support i <;> simp [h, hκ]

/-- **No level twist is declared equivalent to a binomial.** -/
theorem not_u0DeclEquiv_sBKPγ_binomialPoly [CharZero K] {γ : K × K × K × K} (hγ : gdet γ ≠ 0)
    (i : Fin 35) {κ : K} (hκ : κ ≠ 0) :
    ¬ U0DeclEquiv (evalP (sBKPγ γ)) (evalP (binomialPoly i κ)) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  intro h
  obtain ⟨R, ⟨γ₂, -, -, rfl⟩, hRo⟩ := comOrbitSet_of_u0DeclEquiv
    (𝓡 := ConjFamily γ) (fun R ⟨γ₂, _, _, e⟩ ↦ e ▸ polyMA_sBKPγ γ₂) (twistClosed_conjFamily γ)
    ⟨γ, hγ, pConj_refl γ, rfl⟩ h
  obtain ⟨c, -, g, -, e⟩ := comOrbit_sBKPγ hRo
  apply eval_ptZ_binomialPoly i hκ
  rw [e, map_mul, eval_ptZ_sBKPγ, mul_zero]

/-- Every level twist vanishes on the subspace `X₁ = X₃`, `X₄ = X₆`. -/
theorem eval_sBKPγ_of_slice (γ : K × K × K × K) {x : Fin 8 → K} (h13 : x 1 = x 3)
    (h46 : x 4 = x 6) : eval x (sBKPγ γ) = 0 := by
  obtain ⟨a, b, c, d⟩ := γ
  rw [eval_sBKPγ, h13, h46]
  ring

/-- **The declared class of `sBKP^γ` lies in the polynomials vanishing on `X₁ = X₃`, `X₄ = X₆`**:
a multi-affine `P` not vanishing at some point of that subspace is not declared equivalent to any
level twist. -/
theorem not_u0DeclEquiv_sBKPγ_of_eval [CharZero K] {γ : K × K × K × K} (hγ : gdet γ ≠ 0)
    {P : MvPolynomial (Fin 8) K} {x : Fin 8 → K} (h13 : x 1 = x 3) (h46 : x 4 = x 6)
    (hx : eval x P ≠ 0) : ¬ U0DeclEquiv (evalP (sBKPγ γ)) (evalP P) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  intro h
  obtain ⟨R, ⟨γ₂, -, -, rfl⟩, hRo⟩ := comOrbitSet_of_u0DeclEquiv
    (𝓡 := ConjFamily γ) (fun R ⟨γ₂, _, _, e⟩ ↦ e ▸ polyMA_sBKPγ γ₂) (twistClosed_conjFamily γ)
    ⟨γ, hγ, pConj_refl γ, rfl⟩ h
  obtain ⟨c, -, g, -, e⟩ := comOrbit_sBKPγ hRo
  apply hx
  rw [e, map_mul, eval_sBKPγ_of_slice _ h13 h46, mul_zero]

/-- **`∏_v X_v − κ` is not declared equivalent to any level twist** (`κ ≠ 0`). -/
theorem not_u0DeclEquiv_sBKPγ_prodPoly [CharZero K] {γ : K × K × K × K} (hγ : gdet γ ≠ 0)
    {κ : K} (hκ : κ ≠ 0) : ¬ U0DeclEquiv (evalP (sBKPγ γ)) (evalP (prodPoly κ)) := by
  refine not_u0DeclEquiv_sBKPγ_of_eval hγ (x := ptZ) (by simp [ptZ]) (by simp [ptZ]) ?_
  have : ∏ v, (ptZ v : K) = 0 := prod_eq_zero (mem_univ 0) (by simp [ptZ])
  simp [prodPoly, this, hκ]

/-- The explicit declared relation between two binomials of the list. -/
def BinRel (i : Fin 35) (κ : K) (j : Fin 35) (κ' : K) : Prop :=
  κ ≠ 0 ∧ κ' ≠ 0 ∧
    ((κ ^ 2 ≠ 1 ∧ (support j = support i ∨ support j = (support i).image (Symmetry.gen 2)) ∧
        (κ' = κ ∨ κ' * κ = 1)) ∨
      (κ ^ 2 = 1 ∧ κ' ^ 2 = 1 ∧ support j ∈ pairOrbit (support i) ∧
        ((support i ∩ {1, 2, 3, 7}).card = 2 → κ' = κ)))

theorem u0DeclEquiv_binomialPoly_iff_binRel [IsAlgClosed K] [CharZero K] {i j : Fin 35}
    {κ κ' : K} (hκ : κ ≠ 0) (hκ' : κ' ≠ 0) :
    U0DeclEquiv (evalP (binomialPoly i κ)) (evalP (binomialPoly j κ')) ↔ BinRel i κ j κ' := by
  have hβ : ∃ β : K, β ^ 8 = -1 := IsAlgClosed.exists_pow_nat_eq (-1) (by norm_num)
  by_cases h2 : κ ^ 2 = 1
  · rw [u0DeclEquiv_binomialPoly_pm_iff hβ h2 hκ']
    constructor
    · intro h; exact ⟨hκ, hκ', Or.inr ⟨h2, h⟩⟩
    · rintro ⟨-, -, ⟨h, -⟩ | ⟨-, h⟩⟩
      · exact absurd h2 h
      · exact h
  · rw [u0DeclEquiv_binomialPoly_iff hκ h2]
    constructor
    · intro h; exact ⟨hκ, hκ', Or.inl ⟨h2, h⟩⟩
    · rintro ⟨-, -, ⟨-, h⟩ | ⟨h, -⟩⟩
      · exact h
      · exact absurd h h2

/-- The quartic declared list: the seven GA binomials and the level twists of sBKP. -/
def QuarticList (R : MvPolynomial (Fin 8) K) : Prop :=
  (∃ i ∈ agreeingIndices, ∃ κ : K, κ ≠ 0 ∧ R = binomialPoly i κ) ∨
    (∃ γ : K × K × K × K, gdet γ ≠ 0 ∧ R = sBKPγ γ)

/-- The explicit parameter relation on the quartic list. -/
def QuarticRel (R R' : MvPolynomial (Fin 8) K) : Prop :=
  (∃ i κ j κ', R = binomialPoly i κ ∧ R' = binomialPoly j κ' ∧ BinRel i κ j κ') ∨
    (∃ γ γ' : K × K × K × K, gdet γ ≠ 0 ∧ gdet γ' ≠ 0 ∧ R = sBKPγ γ ∧ R' = sBKPγ γ' ∧ PConj γ γ')

/-- **Separation inputs for the quartic declared list** (algebraically closed, characteristic
`0`): declared equivalence on the list is exactly `QuarticRel`. -/
theorem separationInputs_quartic [IsAlgClosed K] [CharZero K] :
    SeparationInputs (QuarticList (K := K)) U0DeclEquiv QuarticRel := by
  intro R R' hR hR'
  constructor
  · intro h
    rcases hR with ⟨i, -, κ, hκ, rfl⟩ | ⟨γ, hγ, rfl⟩ <;>
      rcases hR' with ⟨j, -, κ', hκ', rfl⟩ | ⟨γ', hγ', rfl⟩
    · exact Or.inl ⟨i, κ, j, κ', rfl, rfl, (u0DeclEquiv_binomialPoly_iff_binRel hκ hκ').mp h⟩
    · exact absurd (Relation.EqvGen.symm _ _ h) (not_u0DeclEquiv_sBKPγ_binomialPoly hγ' i hκ)
    · exact absurd h (not_u0DeclEquiv_sBKPγ_binomialPoly hγ j hκ')
    · exact Or.inr ⟨γ, γ', hγ, hγ', rfl, rfl, (u0DeclEquiv_sBKPγ_iff hγ hγ').mp h⟩
  · rintro (⟨i, κ, j, κ', rfl, rfl, hb⟩ | ⟨γ, γ', hγ, hγ', rfl, rfl, hc⟩)
    · exact (u0DeclEquiv_binomialPoly_iff_binRel hb.1 hb.2.1).mpr hb
    · exact (u0DeclEquiv_sBKPγ_iff hγ hγ').mpr hc

end

end IntegrableSystems.CubeType.O2SepQuartic
