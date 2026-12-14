/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotSquareRelations
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotCocycle

/-!
# Products of one-coordinate rational functions

The separated products in reviewed dossier §10.3. The predicate admits
zero; nonvanishing is stated separately whenever the unit group is used.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotSeparatedProducts

open Function Finset MvPolynomial O2Direct OneSlotCocycle OneSlotQuadratics
open OneSlotClearedPaths OneSlotSquareRelations

noncomputable section

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- A product of rational functions, one in each coordinate. -/
def Separated (r : RatF σ K) : Prop :=
  ∃ f : σ → RatF (Fin 1) K, r = ∏ i, single i (f i)

theorem separated_one : Separated (1 : RatF σ K) := by
  refine ⟨fun _ ↦ 1, ?_⟩
  simp

theorem separated_single (i : σ) (r : RatF (Fin 1) K) : Separated (single i r) := by
  refine ⟨fun j ↦ if j = i then r else 1, ?_⟩
  simp only [apply_ite, map_one]
  simp

theorem separated_mul {r s : RatF σ K} (hr : Separated r) (hs : Separated s) :
    Separated (r * s) := by
  obtain ⟨f, rfl⟩ := hr
  obtain ⟨g, rfl⟩ := hs
  exact ⟨fun i ↦ f i * g i, by simp only [map_mul, prod_mul_distrib]⟩

theorem separated_inv {r : RatF σ K} (hr : Separated r) : Separated r⁻¹ := by
  obtain ⟨f, rfl⟩ := hr
  exact ⟨fun i ↦ (f i)⁻¹, by simp only [map_inv₀, prod_inv_distrib]⟩

theorem separated_div {r s : RatF σ K} (hr : Separated r) (hs : Separated s) :
    Separated (r / s) := by
  rw [div_eq_mul_inv]
  exact separated_mul hr (separated_inv hs)

theorem separated_prod {ι : Type*} (s : Finset ι) (f : ι → RatF σ K)
    (hf : ∀ i ∈ s, Separated (f i)) : Separated (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using separated_one (K := K) (σ := σ)
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact separated_mul (hf i (mem_insert_self i s))
      (ih (fun j hj ↦ hf j (mem_insert_of_mem hj)))

theorem separated_const [Nonempty σ] (c : K) :
    Separated (algebraMap K (RatF σ K) c) := by
  let i : σ := Classical.choice inferInstance
  simpa only [AlgHom.commutes] using
    separated_single i (algebraMap K (RatF (Fin 1) K) c)

/-- A scalar quadratic in one coordinate is a separated product. -/
theorem separated_form (q : Quad K) (i : σ) : Separated (form q (toRat (X i) : RatF σ K)) := by
  have he : form q (toRat (X i) : RatF σ K) = single i (toRat (poly q)) := by
    rw [← toRat_form, form_X_eq_rename]
    exact (RationalSupport.ratRename_toRat (singleEmb i) (poly q)).symm
  rw [he]
  exact separated_single i _

/-- The remaining triples in the same-slot paths are separated products. -/
theorem separated_psi (q : Fin 8 → Quad K) (j : Fin 3) (v : Fin 3 → Fin 11) :
    Separated (toRat (psi q j v)) := by
  simp only [psi, map_prod, map_mul, toRat_form]
  exact separated_prod univ _ (fun r _ ↦ separated_mul (separated_form _ _) (separated_form _ _))

/-- The polynomial triple is nonzero when all its scalar quadratic factors are nonzero. -/
theorem psi_ne_zero {q : Fin 8 → Quad K} (hq : ∀ i, poly (q i) ≠ 0)
    (j : Fin 3) (v : Fin 3 → Fin 11) : psi q j v ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun r _ ↦
    mul_ne_zero (form_X_ne_zero _ (hq _)) (form_X_ne_zero _ (hq _)))

/-- A same-slot path gives a separated ratio of squared upper slopes. -/
theorem separated_path_ratio [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K}
    (hF : Factored P c q) (j : Fin 3) :
    Separated (toRat (upperA (evalP P) (firstUpper (path j))) ^ 2 /
      toRat (upperA (evalP P) (secondUpper (path j))) ^ 2) := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have h := congrArg toRat (square_identity hirr hMA hvars hGA hF j)
  simp only [map_mul, map_pow] at h
  have hA := toRat_ne_zero_iff.mpr (upperA_ne_zero_of_reg hreg (secondUpper (path j)))
  have hR := toRat_ne_zero_iff.mpr (psi_ne_zero (hF.2.1 j) j (rightVars j))
  have he : toRat (upperA (evalP P) (firstUpper (path j))) ^ 2 /
      toRat (upperA (evalP P) (secondUpper (path j))) ^ 2 =
        toRat (psi (q j) j (leftVars j)) / toRat (psi (q j) j (rightVars j)) := by
    field_simp
    linear_combination -h
  rw [he]
  exact separated_div (separated_psi _ _ _) (separated_psi _ _ _)

/-- Every upper-slope square ratio is a product of one-coordinate functions. -/
theorem separated_upper_ratio [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K}
    (hF : Factored P c q) (i j : Fin 4) :
    Separated (toRat (upperA (evalP P) i) ^ 2 / toRat (upperA (evalP P) j) ^ 2) := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  let a := fun i ↦ toRat (upperA (evalP P) i) ^ 2
  have hn (i : Fin 4) : a i ≠ 0 :=
    pow_ne_zero 2 (toRat_ne_zero_iff.mpr (upperA_ne_zero_of_reg hreg i))
  have h23 : Separated (a 2 / a 3) := separated_path_ratio hirr hMA hvars hGA hF 0
  have h12 : Separated (a 1 / a 2) := separated_path_ratio hirr hMA hvars hGA hF 1
  have h01 : Separated (a 0 / a 1) := separated_path_ratio hirr hMA hvars hGA hF 2
  have h13 : Separated (a 1 / a 3) := by
    have he : a 1 / a 3 = (a 1 / a 2) * (a 2 / a 3) := by field_simp [hn]
    rw [he]
    exact separated_mul h12 h23
  have h03 : Separated (a 0 / a 3) := by
    have he : a 0 / a 3 = (a 0 / a 1) * (a 1 / a 3) := by field_simp [hn]
    rw [he]
    exact separated_mul h01 h13
  have hs (k : Fin 4) : Separated (a k / a 3) := by
    fin_cases k
    · exact h03
    · exact h13
    · exact h23
    · simpa [hn] using separated_one (K := K) (σ := Fin 11)
  have he : a i / a j = (a i / a 3) / (a j / a 3) := by field_simp [hn]
  change Separated (a i / a j)
  rw [he]
  exact separated_div (hs i) (hs j)

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotSeparatedProducts
