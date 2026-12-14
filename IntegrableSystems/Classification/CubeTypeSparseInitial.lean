module

public import IntegrableSystems.Classification.CubeTypeHomogeneousProbes
public import IntegrableSystems.Classification.CubeTypeLowestCoefficient

/-!
# Lowest-coefficient rules for sparse cube forms

The finite coefficient list is unrestricted. A unique minimum among the integer
term weights supplies a coefficient identity, without assuming that any leading
coefficient is nonzero. This is certificate infrastructure, not a classification.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.CubicFamilies

open Polynomial Finset LowestCoefficient

variable {R : Type*} [CommRing R] {N : ℕ}

/-- Sparse forms commute with a ring homomorphism applied to coefficients and pairs. -/
theorem sparseForm_map {B : Type*} [CommRing B] (f : R →+* B)
    (L : List (Finset (Fin 8) × R)) (n d : Fin 8 → R) :
    f (sparseForm L n d) = sparseForm (L.map fun p ↦ (p.1, f p.2))
      (fun i ↦ f (n i)) (fun i ↦ f (d i)) := by
  induction L with
  | nil => simp [sparseForm]
  | cons p L ih =>
    simp only [sparseForm, List.map_cons, List.sum_cons, map_add, map_mul] at *
    rw [ih, map_prod]
    congr 2
    apply Finset.prod_congr rfl
    intro i _
    split_ifs <;> rfl

/-- A unique minimum in a finite sparse form gives its initial coefficient. -/
theorem sparseForm_initial (S : Fin N → Finset (Fin 8)) (c : Fin N → R)
    (n d : Fin 8 → R[X]) (wn wd : Fin 8 → ℕ) (an ad : Fin 8 → R)
    (hn : ∀ i, LowestCoefficient.Initial (n i) (wn i) (an i))
    (hd : ∀ i, LowestCoefficient.Initial (d i) (wd i) (ad i)) (j : Fin N)
    (hmin : ∀ i, i ≠ j →
      (∑ k, if k ∈ S j then wn k else wd k) <
        ∑ k, if k ∈ S i then wn k else wd k) :
    LowestCoefficient.Initial (sparseForm (List.ofFn fun i ↦ (S i, C (c i))) n d)
      (∑ k, if k ∈ S j then wn k else wd k)
      (c j * ∏ k, if k ∈ S j then an k else ad k) := by
  have hterm : ∀ i : Fin N,
      LowestCoefficient.Initial (C (c i) * ∏ k, if k ∈ S i then n k else d k)
        (∑ k, if k ∈ S i then wn k else wd k)
        (c i * ∏ k, if k ∈ S i then an k else ad k) := by
    intro i
    have hp := LowestCoefficient.Initial.prod univ (fun k ↦ if k ∈ S i then n k else d k)
      (fun k ↦ if k ∈ S i then wn k else wd k)
      (fun k ↦ if k ∈ S i then an k else ad k) (by
        intro k _
        split_ifs <;> first | exact hn k | exact hd k)
    simpa only [zero_add] using (LowestCoefficient.Initial.constant (c i)).mul hp
  simpa only [sparseForm, List.map_ofFn, List.sum_ofFn, Function.comp_apply] using
    LowestCoefficient.Initial.sum_unique_min _ _ _ j hterm hmin

end IntegrableSystems.CubeType.CubicFamilies
