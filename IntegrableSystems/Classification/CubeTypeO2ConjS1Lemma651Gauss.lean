module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lemma651
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# S1.8: Lemma 65.1 (1), the Gauss step `M̂ ∣ λ_j` (O2F-83b, part 4)

Ticket `docs/formalization/o2-conjS-S18-tickets.md` §2 (83b). Jet tower
`docs/conjectures/o2-jet-tower.md` Lemma 65.1, proof: "`λ_j` vanishes on `Ψ`, i.e. the irreducible
polynomial `M̂ = γ(a₀, a₁)a₂ + δ(a₀, a₁)` divides `λ_j`".

* `linPoly_isPrimitive`: `D·X + N` is primitive when `N`, `D` are coprime.
* **`linPoly_dvd_of_root`**: if `F(a₁, a₂, −N/D) = 0` in `K(a)` with `N`, `D` coprime, then
  `D·X + N` divides `F(a₁, a₂, X)` in `K[a][X]` (Gauss's lemma).
* **`mHat_dvd`**: the same in `K[a]`: `M̂ = D(a₀, a₁)·a₂ + N(a₀, a₁)` divides `F(a₀, a₁, a₂)`, where
  `D(a₀, a₁)`, `N(a₀, a₁)` are `D`, `N` with `a₁ ↦ a₀`, `a₂ ↦ a₁`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

local notation "R3" => MvPolynomial (Fin 3) K
local notation "Fr" => FractionRing (MvPolynomial (Fin 3) K)

/-- `D·X + N` is primitive when `N`, `D` are coprime. -/
theorem linPoly_isPrimitive {N D : R3} (h : IsRelPrime N D) :
    (Polynomial.C D * Polynomial.X + Polynomial.C N : Polynomial R3).IsPrimitive := by
  intro r hr
  rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
  have h0 := hr 0
  have h1 := hr 1
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h0 h1
  simp at h0 h1
  exact h h0 h1

/-- **Gauss's lemma for a root `−N/D`**. -/
theorem linPoly_dvd_of_root {N D : R3} (hND : IsRelPrime N D) (hD : D ≠ 0) (F : R3)
    (hF : aeval ![algebraMap R3 Fr (X 1), algebraMap R3 Fr (X 2),
      -(algebraMap R3 Fr N / algebraMap R3 Fr D)] F = 0) :
    (Polynomial.C D * Polynomial.X + Polynomial.C N : Polynomial R3) ∣
      aeval ![Polynomial.C (X 1), Polynomial.C (X 2), Polynomial.X] F := by
  set P : Polynomial R3 := aeval ![Polynomial.C (X 1 : R3), Polynomial.C (X 2 : R3), Polynomial.X] F with hP
  have hinj := IsFractionRing.injective R3 Fr
  have hD' : algebraMap R3 Fr D ≠ 0 := fun h ↦ hD (hinj (by rw [h, map_zero]))
  set r : Fr := -(algebraMap R3 Fr N / algebraMap R3 Fr D)
  have hroot : (P.map (algebraMap R3 Fr)).IsRoot r := by
    rw [Polynomial.IsRoot, Polynomial.eval_map, eval₂_aeval]
    convert hF using 2
    congr 1
    funext j; fin_cases j <;> simp
  have hmap : (Polynomial.C D * Polynomial.X + Polynomial.C N : Polynomial R3).map
      (algebraMap R3 Fr) = Polynomial.C (algebraMap R3 Fr D) * (Polynomial.X - Polynomial.C r) := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, r]
    rw [mul_sub, ← Polynomial.C_mul]
    rw [mul_neg, mul_div_cancel₀ _ hD', Polynomial.C_neg, sub_neg_eq_add]
  refine (linPoly_isPrimitive hND).dvd_of_fraction_map_dvd_fraction_map (K := Fr) ?_
  rw [hmap]
  obtain ⟨q, hq⟩ := (Polynomial.dvd_iff_isRoot).mpr hroot
  refine ⟨Polynomial.C (algebraMap R3 Fr D)⁻¹ * q, ?_⟩
  have h1 : Polynomial.C (algebraMap R3 Fr D) * Polynomial.C (algebraMap R3 Fr D)⁻¹ = 1 := by
    rw [← Polynomial.C_mul, mul_inv_cancel₀ hD', Polynomial.C_1]
  rw [hq]
  linear_combination (-(Polynomial.X - Polynomial.C r) * q) * h1

/-- The cyclic renaming `a₁ ↦ a₀`, `a₂ ↦ a₁`, `a₀ ↦ a₂`. -/
def cyc3 : Fin 3 → Fin 3 := ![2, 0, 1]

/-- `M̂ = D(a₀, a₁)·a₂ + N(a₀, a₁)`. -/
def mHat (N D : R3) : R3 := rename cyc3 D * X 2 + rename cyc3 N

/-- **`M̂ ∣ F`** when `F(a₁, a₂, −N/D) = 0` in `K(a)` (Lemma 65.1, proof). -/
theorem mHat_dvd {N D : R3} (hND : IsRelPrime N D) (hD : D ≠ 0) (F : R3)
    (hF : aeval ![algebraMap R3 Fr (X 1), algebraMap R3 Fr (X 2),
      -(algebraMap R3 Fr N / algebraMap R3 Fr D)] F = 0) : mHat N D ∣ F := by
  obtain ⟨S, hS⟩ := linPoly_dvd_of_root hND hD F hF
  set ψ : Polynomial R3 →+* R3 := Polynomial.eval₂RingHom (rename cyc3).toRingHom (X 2)
  have hψ : ∀ G : R3, ψ (aeval ![Polynomial.C (X 1), Polynomial.C (X 2), Polynomial.X] G) = G := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C a => simp [ψ]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, hp, aeval_X]
      congr 1
      fin_cases j <;> simp [ψ, cyc3]
  have := congrArg ψ hS
  rw [hψ, map_mul] at this
  refine ⟨ψ S, ?_⟩
  rw [this]
  congr 1
  simp [ψ, mHat]

end

end IntegrableSystems.CubeType.O2ConjS1
