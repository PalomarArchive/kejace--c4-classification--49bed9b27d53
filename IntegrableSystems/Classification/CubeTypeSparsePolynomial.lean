module

public import IntegrableSystems.Classification.CubeTypeSparseSupport
public import IntegrableSystems.Classification.CubeTypeN2Cover
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Polynomial consequences of a sparse support obstruction

For any finite list of squarefree monomial supports of a common degree at least
two, a coefficient support that omits a vertex or has a common vertex cannot
give an irreducible polynomial with all eight variables. This elementary bridge
does not assume generic agreement. Repeated monomial supports are allowed.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.CubeType.CubicFamilies

open Finset MvPolynomial

variable {K : Type*} [Field K] {n : ℕ}

/-- A polynomial with a finite indexed list of squarefree monomials. -/
def indexedSparsePolynomial (supports : Fin n → Finset (Fin 8)) (c : Fin n → K) :
    MvPolynomial (Fin 8) K := ∑ i, C (c i) * ∏ v ∈ supports i, X v

/-- Polynomial evaluation agrees with the corresponding sparse equation. -/
theorem evalP_indexedSparsePolynomial (supports : Fin n → Finset (Fin 8)) (c : Fin n → K) :
    evalP (indexedSparsePolynomial supports c) = fullIndexedEquation supports c := by
  funext f
  simp only [evalP, indexedSparsePolynomial, eval_sum, eval_mul, eval_C, eval_prod,
    eval_X, fullIndexedEquation, indexedSparseEquation, sparseEquation,
    List.map_ofFn, Function.comp_def, List.sum_ofFn, id_eq]

/-- A common support cardinality gives the homogeneous degree. -/
theorem indexedSparsePolynomial_homogeneous (supports : Fin n → Finset (Fin 8))
    (c : Fin n → K) (d : ℕ) (hc : ∀ i, (supports i).card = d) :
    (indexedSparsePolynomial supports c).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro i _
  have hp := IsHomogeneous.prod (supports i) (fun v ↦ (X v : MvPolynomial (Fin 8) K))
    (fun _ ↦ 1) (fun v _ ↦ isHomogeneous_X K v)
  simpa [hc i] using hp.C_mul (c i)

/-- Missing vertices and common vertex factors exclude irreducible full support. -/
theorem not_irreducible_full_support_of_degenerate
    (supports : Fin n → Finset (Fin 8)) (c : Fin n → K) (d : ℕ)
    (hc : ∀ i, (supports i).card = d) (hd : 2 ≤ d)
    (hdeg : ∃ v : Fin 8, (∀ i, v ∈ supports i → c i = 0) ∨
      (∀ i, v ∉ supports i → c i = 0)) :
    ¬ (Irreducible (indexedSparsePolynomial supports c) ∧
      (indexedSparsePolynomial supports c).vars = univ) := by
  classical
  rintro ⟨hirr, hfull⟩
  obtain ⟨v, hmiss | hfactor⟩ := hdeg
  · have hv : v ∈ (indexedSparsePolynomial supports c).vars := by rw [hfull]; simp
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp (vars_sum_subset univ
      (fun i ↦ C (c i) * ∏ w ∈ supports i, X w) hv)
    have hci : c i ≠ 0 := by intro hz; simp [hz] at hi
    have hp : v ∈ (∏ w ∈ supports i, (X w : MvPolynomial (Fin 8) K)).vars := by
      simpa using vars_mul (C (c i)) (∏ w ∈ supports i, (X w : MvPolynomial (Fin 8) K)) hi
    have hs : v ∈ supports i := by
      simpa using vars_prod (s := supports i) (fun w ↦ (X w : MvPolynomial (Fin 8) K)) hp
    exact hci (hmiss i hs)
  · have hdiv : (X v : MvPolynomial (Fin 8) K) ∣ indexedSparsePolynomial supports c := by
      apply dvd_sum
      intro i _
      by_cases hi : v ∈ supports i
      · exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun w ↦ (X w : MvPolynomial (Fin 8) K)) hi) _
      · simp [hfactor i hi]
    have hreverse : indexedSparsePolynomial supports c ∣ (X v : MvPolynomial (Fin 8) K) :=
      ((hirr.dvd_iff.mp hdiv).resolve_left X_prime.not_isUnit).dvd
    have hdegree := totalDegree_le_of_dvd_of_isDomain hreverse (X_ne_zero v)
    rw [(indexedSparsePolynomial_homogeneous supports c d hc).totalDegree hirr.ne_zero] at hdegree
    simp only [totalDegree_X] at hdegree
    omega

end IntegrableSystems.CubeType.CubicFamilies
