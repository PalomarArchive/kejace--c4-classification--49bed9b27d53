module

public import IntegrableSystems.Classification.CubeTypeO2Thm12PairA
public import IntegrableSystems.Classification.CubeTypeO2Thm12LevSym

/-!
# Theorem 10 from its cases, and the `thm12` input (T12.6–T12.8 assembly)

Notes `docs/conjectures/o2-thm12-lean.md`; jet tower `docs/conjectures/o2-jet-tower.md` §13.3.

With the normalisation `r = 1` of `PairNormN` the cases of Theorem 10 are:

* (a) `p ≠ 1` and not a sign class: `Thm12PairA` (proved from the kernels, `thm12PairA`);
* (b) the line `p = 1`, `q² ≠ 1`: `Thm12PairB`;
* (c) the sign classes `(−1, ±1)`: `Thm12PairC`;
* (d) `(1, −1)`: `Thm12PairD`;
* (e) `(1, 1)`: `Thm12PairE`.

**`thm12Pair_of_cases`**: `Thm12Pair` from the five cases (every `(p, q)` with `pq ≠ 0` is in one
of them). **`thm12_input_of_cases`**: the `thm12` input of `o2_main_decl_irrClass` from the kernel
statements of Theorem 9 and the cases (b)–(e) (with `Thm12Close`, proved in `CubeTypeO2Thm12LevSym`).

Not claimed: `Thm12PairB … Thm12PairE` (named `Prop`s).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12PairCases

open MvPolynomial
open O2MainConditional O2Thm5Segre O2Thm5Statement O2SepIrr O2Thm12 O2Thm12PairA

variable {K : Type*} [Field K]

/-- Theorem 10 (b): the line `p = 1` off the sign classes. -/
def Thm12PairB : Prop := Thm12PairOn (K := K) fun p q ↦ p = 1 ∧ q ^ 2 ≠ 1

/-- Theorem 10 (c): the sign classes `(−1, ±1)` (in the projective form `(1 : ∓1 : −1)`,
`(−1 : 1 : 1)`). -/
def Thm12PairC : Prop := Thm12PairOn (K := K) fun p q ↦ p = -1 ∧ q ^ 2 = 1

/-- Theorem 10 (d): the sign class `(1, −1)`. -/
def Thm12PairD : Prop := Thm12PairOn (K := K) fun p q ↦ p = 1 ∧ q = -1

/-- Theorem 10 (e): the sign class `(1, 1)`. -/
def Thm12PairE : Prop := Thm12PairOn (K := K) fun p q ↦ p = 1 ∧ q = 1

/-- **`Thm12Pair` from the five cases.** -/
theorem thm12Pair_of_cases (hA : Thm12PairA (K := K)) (hB : Thm12PairB (K := K))
    (hC : Thm12PairC (K := K)) (hD : Thm12PairD (K := K)) (hE : Thm12PairE (K := K)) :
    Thm12Pair (K := K) := by
  intro Plo Pup p q hN
  have sq : ∀ x : K, x ^ 2 = 1 → x = 1 ∨ x = -1 := fun x hx ↦ by
    have h : (x - 1) * (x + 1) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  by_cases hp1 : p = 1
  · by_cases hq2 : q ^ 2 = 1
    · rcases sq q hq2 with h | h
      · exact hE Plo Pup p q hN ⟨hp1, h⟩
      · exact hD Plo Pup p q hN ⟨hp1, h⟩
    · exact hB Plo Pup p q hN ⟨hp1, hq2⟩
  · by_cases hs : p ^ 2 = 1 ∧ q ^ 2 = 1
    · exact hC Plo Pup p q hN ⟨(sq p hs.1).resolve_left hp1, hs.2⟩
    · exact hA Plo Pup p q hN ⟨hp1, not_and_or.mp hs⟩

/-- **The `thm12` input** of `o2_main_decl_irrClass` from the kernel statements of Theorem 9 and
the cases (b)–(e) of Theorem 10. -/
theorem thm12_input_of_cases [IsAlgClosed K] [CharZero K] (h2 : PairKer2 (K := K))
    (h3 : PairKer3 (K := K)) (hHi : PairKerHi (K := K)) (hB : Thm12PairB (K := K))
    (hC : Thm12PairC (K := K)) (hD : Thm12PairD (K := K)) (hE : Thm12PairE (K := K)) :
    ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → LevelReg R → IrrClass R :=
  O2Thm12LevSym.thm12_of_pair (thm12Pair_of_cases (thm12PairA h2 h3 hHi) hB hC hD hE)

end IntegrableSystems.CubeType.O2Thm12PairCases
