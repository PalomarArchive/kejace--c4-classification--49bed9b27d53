module

public import IntegrableSystems.Classification.CubeTypeCrossInitialArithmetic

/-!
# Restriction of sparse equations to coefficient supports

Coefficients known to vanish can be omitted from a sparse equation before
computing its initial expression. The equality holds over any commutative ring
and permits repeated vertex supports. Erasing one coefficient preserves the
explicit outside-zero invariant. These are certificate transport lemmas, not
a classification or an assertion that any sparse equation agrees generically.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.CubicFamilies

variable {R ι : Type*} [CommRing R]

/-- A sparse equation indexed by a finite list of coefficient labels. -/
def indexedSparseEquation (supports : ι → Finset (Fin 8)) (c : ι → R)
    (indices : List ι) : (Fin 8 → R) → R :=
  sparseEquation (indices.map fun i ↦ (supports i, c i))

/-- Omitting labels whose coefficients vanish preserves the entire equation. -/
theorem indexedSparseEquation_filter [DecidableEq ι]
    (supports : ι → Finset (Fin 8)) (c : ι → R) (indices : List ι)
    (S : Finset ι) (hz : ∀ i ∉ S, c i = 0) :
    indexedSparseEquation supports c (indices.filter fun i ↦ i ∈ S) =
      indexedSparseEquation supports c indices := by
  funext f
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    by_cases hi : i ∈ S
    · simpa [indexedSparseEquation, sparseEquation, hi] using
        congrArg (fun a ↦ c i * (∏ j ∈ supports i, f j) + a) ih
    · simpa [indexedSparseEquation, sparseEquation, hi, hz i hi] using ih

/-- All coefficients in a finite indexed family, with labels in their natural order. -/
def fullIndexedEquation {n : ℕ} (supports : Fin n → Finset (Fin 8)) (c : Fin n → R) :=
  indexedSparseEquation supports c (List.ofFn id)

/-- Retain only the labels in the specified finite coefficient support. -/
def restrictedIndexedEquation {n : ℕ} (supports : Fin n → Finset (Fin 8))
    (c : Fin n → R) (S : Finset (Fin n)) :=
  indexedSparseEquation supports c ((List.ofFn id).filter fun i ↦ i ∈ S)

/-- An explicit outside-zero invariant identifies the restricted and full equations. -/
theorem restrictedIndexedEquation_eq {n : ℕ} (supports : Fin n → Finset (Fin 8))
    (c : Fin n → R) (S : Finset (Fin n)) (hz : ∀ i ∉ S, c i = 0) :
    restrictedIndexedEquation supports c S = fullIndexedEquation supports c :=
  indexedSparseEquation_filter supports c (List.ofFn id) S hz

/-- A new zero coefficient permits erasing its label without losing any zero assumptions. -/
theorem outside_zero_erase [DecidableEq ι] (c : ι → R) (S : Finset ι)
    (hz : ∀ i ∉ S, c i = 0) {j : ι} (hj : c j = 0) :
    ∀ i ∉ S.erase j, c i = 0 := by
  intro i hi
  by_cases hij : i = j
  · simpa only [hij] using hj
  · exact hz i (fun hSi ↦ hi (Finset.mem_erase.mpr ⟨hij, hSi⟩))

end IntegrableSystems.CubeType.CubicFamilies
