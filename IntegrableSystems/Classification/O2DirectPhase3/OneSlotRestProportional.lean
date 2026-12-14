/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotQuadraticProportional
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotSquareDescent

/-!
# Propagating scalar factors across a multiplicative pair

Reviewed pair lemma §10.4: a nonzero pair discriminant makes the remaining
univariate factors proportional. The proof uses the actual discriminant
identity and a nonvanishing specialization of the other coordinates.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotRestProportional

open Function Finset MvPolynomial O2Direct OneSlotQuadratics OneSlotPairDiscriminants
open OneSlotQuadraticProportional OneSlotSquareDescent OneSlotClearedPaths

noncomputable section

variable {K : Type*} [Field K]

/-- A nonzero scalar relation between two squares gives nonzero scalar proportionality. -/
theorem proportional_of_scaled_squares [IsAlgClosed K] {σ : Type*}
    {A B : MvPolynomial σ K} {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (he : A ^ 2 * C a = B ^ 2 * C b) : ∃ c : K, c ≠ 0 ∧ A = C c * B := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (b / a) (by decide : 0 < 2)
  have hr0 : r ≠ 0 := by intro hz; exact div_ne_zero hb ha (by simpa [hz] using hr.symm)
  have hs : (C a : MvPolynomial σ K) * C r ^ 2 = C b := by
    rw [← map_pow, ← map_mul, hr]
    congr 1
    field_simp
  have heq : A ^ 2 = (C r * B) ^ 2 := by
    apply mul_left_cancel₀ (C_ne_zero.mpr ha)
    calc
      C a * A ^ 2 = B ^ 2 * C b := by simpa only [mul_comm] using he
      _ = C a * (C r * B) ^ 2 := by rw [← hs]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
  · exact ⟨r, hr0, h⟩
  · exact ⟨-r, neg_ne_zero.mpr hr0, by simpa only [map_neg, neg_mul] using h⟩

/-- Retaining one coordinate in an equality of separated products extracts its scalar factor. -/
theorem factor_proportional [Infinite K] {A B : MvPolynomial (Fin 8) K}
    (hA : A ≠ 0) (hB : B ≠ 0) {i : Fin 8} (hAi : i ∉ A.vars) (hBi : i ∉ B.vars)
    {q r : Quad K} {c : K} (hc : c ≠ 0)
    (he : A * form q (X i) = C c * (B * form r (X i))) : Proportional q r := by
  obtain ⟨x, hx⟩ := exists_nonzero_eval (mul_ne_zero hA hB)
  rw [map_mul] at hx
  have hAx := left_ne_zero_of_mul hx
  have hBx := right_ne_zero_of_mul hx
  let a := c * eval x B / eval x A
  have ha : a ≠ 0 := div_ne_zero (mul_ne_zero hc hBx) hAx
  have hh := congrArg (retain i x) he
  rw [map_mul, map_mul, map_mul, retain_free i x hAi, retain_free i x hBi,
    form_X_eq_rename, form_X_eq_rename, retain_single, retain_single] at hh
  have hCc : retain i x (C c : MvPolynomial (Fin 8) K) = C c := (retain i x).commutes c
  rw [hCc] at hh
  apply proportional_of_poly ha
  apply mul_left_cancel₀ (C_ne_zero.mpr hAx)
  have hcoeff : (C (eval x A) : MvPolynomial (Fin 1) K) * C a = C c * C (eval x B) := by
    rw [← map_mul, ← map_mul]
    congr 1
    dsimp only [a]
    field_simp
  calc
    C (eval x A) * poly q = C c * (C (eval x B) * poly r) := hh
    _ = C (eval x A) * (C a * poly r) := by rw [← mul_assoc, ← hcoeff]; ring

/-- All factors except a selected coordinate, on any prescribed support set. -/
def without (c : K) (q : Fin 8 → Quad K) (S : Finset (Fin 8)) (i : Fin 8) : MvPolynomial (Fin 8) K :=
  C c * ∏ k ∈ S.erase i, form (q k) (X k)

theorem without_ne_zero {c : K} (hc : c ≠ 0) {q : Fin 8 → Quad K}
    (hq : ∀ i, poly (q i) ≠ 0) (S : Finset (Fin 8)) (i : Fin 8) : without c q S i ≠ 0 := by
  exact mul_ne_zero (C_ne_zero.mpr hc) (Finset.prod_ne_zero_iff.mpr (fun k _ ↦ form_X_ne_zero k (hq k)))

theorem without_free (c : K) (q : Fin 8 → Quad K) (S : Finset (Fin 8)) (i : Fin 8) :
    i ∉ (without c q S i).vars := by
  intro h
  have hp : i ∈ (∏ k ∈ S.erase i, form (q k) (X k : MvPolynomial (Fin 8) K)).vars := by
    have hh := vars_mul (C c) (∏ k ∈ S.erase i, form (q k) (X k)) h
    simpa only [vars_C, empty_union] using hh
  obtain ⟨k, hk, hik⟩ := mem_biUnion.mp (vars_prod (fun k ↦ form (q k) (X k)) hp)
  rw [form_X_eq_rename] at hik
  obtain ⟨_, _, he⟩ := mem_image.mp (vars_rename (fun _ : Fin 1 ↦ k) (poly (q k)) hik)
  exact (mem_erase.mp hk).1 he

theorem product_without (c : K) (q : Fin 8 → Quad K) {S : Finset (Fin 8)} {i : Fin 8} (hi : i ∈ S) :
    C c * ∏ k ∈ S, form (q k) (X k : MvPolynomial (Fin 8) K) = without c q S i * form (q i) (X i) := by
  rw [← mul_prod_erase _ _ hi]
  simp only [without]
  ring

/-- A multiplicative pair forces proportionality of every factor in their other common coordinates. -/
theorem pair_factor_proportional [Infinite K] [IsAlgClosed K]
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {c : Fin 3 → K}
    {q : Fin 3 → Fin 8 → Quad K} (hF : Factored P c q) {j k : Fin 3} (hjk : j ≠ k)
    (hd : discr (q j (high k)) ≠ 0) {i : Fin 8}
    (hi7 : i ≠ 7) (hij : i ≠ high j) (hik : i ≠ high k) : Proportional (q j i) (q k i) := by
  have hhigh : high j ≠ high k := by
    intro h
    apply hjk
    apply Fin.ext
    have hh := congrArg Fin.val h
    simp only [high] at hh
    omega
  have hj7 : high j ≠ 7 := by fin_cases j <;> decide
  have hk7 : high k ≠ 7 := by fin_cases k <;> decide
  have hkj : high k ∈ active (high j) := by simp [active, hk7, Ne.symm hhigh]
  have hjk' : high j ∈ active (high k) := by simp [active, hj7, hhigh]
  have hd' : discr (q k (high j)) ≠ 0 := by
    intro hz
    exact hd ((pair_discr_zero_iff hMA hF hjk).mpr hz)
  have he := pair_delta_eq hMA hhigh hj7 hk7
  rw [delta_factored hF j hkj, delta_factored hF k hjk'] at he
  obtain ⟨a, ha, he⟩ := proportional_of_scaled_squares hd hd' he
  have hiS : i ∈ (active (high j)).erase (high k) := by simp [active, hi7, hij, hik]
  have hiT : i ∈ (active (high k)).erase (high j) := by simp [active, hi7, hij, hik]
  dsimp only [rest] at he
  rw [product_without _ _ hiS, product_without _ _ hiT] at he
  exact factor_proportional (without_ne_zero (hF.1 j) (hF.2.1 j) _ _)
    (without_ne_zero (hF.1 k) (hF.2.1 k) _ _)
    (without_free _ _ _ _) (without_free _ _ _ _) ha he

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotRestProportional
