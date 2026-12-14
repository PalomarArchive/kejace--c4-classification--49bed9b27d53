module

public import IntegrableSystems.Classification.CubeTypeO2ConjS
public import IntegrableSystems.Classification.O2DirectPhase3.W2RootRigid

/-!
# Direct Proof of Conjecture S2 (`conjS2_direct`) via Path A's `W₂` Blow-Up & Root Rigidity

Replaces the 44-module `CubeTypeO2ConjS2*` Case-Σ proof with Path A's pure-kernel
`W2Blowup + W2RootRigid` closure and the Phase-2 rank-stratum classifier `irrClass_of_o2TriRankLE2`,
with ZERO imports of any `CubeTypeO2ConjS2*` module.

## Main results
* `memW2_of_inW2`: over any field `K`, every multiaffine `P ∈ levelIdeal ^ 2` (`O2ConjS.InW2 P`)
  vanishes identically on both 3-way face diagonals `X₁ = X₂ = X₃` and `X₄ = X₅ = X₆`
  (`O2DirectPhase3.MemW2 P`), proved directly from `O2LevelIdeal.exists_w2Poly_of_mem`.
* `inW2_of_memW2` & `inW2_iff_memW2`: over any infinite field `K`, the converse also holds,
  identifying the jet-tower ideal square `O2ConjS.InW2 P` with Path A's `O2DirectPhase3.MemW2 P`
  on multiaffine polynomials.
* `parityRankLE2_of_inW2`: over any infinite field `K`, every irreducible, full-support,
  multiaffine, generically agreeing cube rule `R` with `InW2 R` has `ParityRankLE2 R`.
* `conjS2_direct`: drop-in replacement for `O2ConjS2.conjS2` with the exact same type
  `[CharZero K] [IsAlgClosed K] → ConjS2 (K := K)`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2Thm5Statement
open IntegrableSystems.CubeType.O2SepIrr
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open IntegrableSystems.CubeType.O2DirectPhase3
open ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-! ## Bridge between `O2ConjS.InW2` (`levelIdeal ^ 2`) and `O2DirectPhase3.MemW2` -/

/-- **Bridge (`InW2 → MemW2`)**: every multiaffine polynomial `P ∈ levelIdeal ^ 2` vanishes on both
3-way face diagonals `X₁ = X₂ = X₃` (`VanishOddDiag P`) and `X₄ = X₅ = X₆` (`VanishEvenDiag P`). -/
theorem memW2_of_inW2 {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hW2 : InW2 P) : MemW2 P := by
  obtain ⟨F, -, rfl⟩ := exists_w2Poly_of_mem hMA hW2
  constructor
  · simp only [VanishOddDiag, w2Poly, map_sum, map_mul]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    have hdl :
        aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6, X 7] : Fin 8 → MvPolynomial (Fin 8) K)
          (dl (K := K) a) = 0 := by
      fin_cases a <;> simp [dl]
    rw [hdl, zero_mul, zero_mul]
  · simp only [VanishEvenDiag, w2Poly, map_sum, map_mul]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    have hdl' :
        aeval (![X 0, X 1, X 2, X 3, X 4, X 4, X 4, X 7] : Fin 8 → MvPolynomial (Fin 8) K)
          (dl' (K := K) b) = 0 := by
      fin_cases b <;> simp [dl']
    rw [hdl', mul_zero, zero_mul]

/-- A polynomial vanishing on `X₄ = X₅ = X₆` (`VanishEvenDiag`) also satisfies `tauB 4 5 6 Q = 0`. -/
private theorem tauB_even_eq_zero_of_vanishEvenDiag {Q : MvPolynomial (Fin 8) K}
    (h : VanishEvenDiag Q) : tauB 4 5 6 Q = 0 := by
  let sw : Fin 8 → Fin 8 := ![0, 1, 2, 3, 6, 5, 4, 7]
  have hcomp :
      (tauB (K := K) 4 5 6 : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K) =
        (rename sw).comp
          (aeval (![X 0, X 1, X 2, X 3, X 4, X 4, X 4, X 7] : Fin 8 → MvPolynomial (Fin 8) K)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [tauB, sw]
  rw [hcomp, AlgHom.comp_apply, h, map_zero]

/-- **Converse bridge (`MemW2 → InW2`)**: over an infinite field, every multiaffine polynomial
vanishing on `X₁ = X₂ = X₃` and `X₄ = X₅ = X₆` lies in `levelIdeal ^ 2`. -/
theorem inW2_of_memW2 [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hW : MemW2 P) : InW2 P := by
  have hC : ∀ i : Fin 8, w2OddCoeff P i ∈ levelIdeal (K := K) := fun i ↦ by
    have hMAi := polyMA_w2OddCoeff hMA i
    have hti := tauB_even_eq_zero_of_vanishEvenDiag (vanishEvenDiag_w2OddCoeff hMA hW i)
    have hdec := block_decomp (i := (4 : Fin 8)) (j := 5) (c := 6)
      (by decide) (by decide) (by decide)
      (aff_of_degreeOf_le (hMAi 4)) (aff_of_degreeOf_le (hMAi 5)) (aff_of_degreeOf_le (hMAi 6)) hti
    rw [hdec]
    exact add_mem
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  have h13 : (X 1 - X 3 : MvPolynomial (Fin 8) K) ∈ levelIdeal (K := K) :=
    Ideal.subset_span (by simp)
  have h23 : (X 2 - X 3 : MvPolynomial (Fin 8) K) ∈ levelIdeal (K := K) :=
    Ideal.subset_span (by simp)
  change P ∈ levelIdeal (K := K) ^ 2
  rw [w2_odd_expansion hMA hW.1, pow_two]
  refine add_mem (Ideal.mul_mem_mul h13 ?_) (Ideal.mul_mem_mul h23 ?_)
  · exact add_mem (add_mem (add_mem (hC 0) (Ideal.mul_mem_right _ _ (hC 1)))
      (Ideal.mul_mem_right _ _ (hC 2)))
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (hC 3)))
  · exact add_mem (add_mem (add_mem (hC 4) (Ideal.mul_mem_right _ _ (hC 5)))
      (Ideal.mul_mem_right _ _ (hC 6)))
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (hC 7)))

/-- **Exact identification of `W₂`**: for multiaffine polynomials over an infinite field,
`O2ConjS.InW2 P ↔ O2DirectPhase3.MemW2 P`. -/
theorem inW2_iff_memW2 [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) :
    InW2 P ↔ MemW2 P :=
  ⟨memW2_of_inW2 hMA, inW2_of_memW2 hMA⟩

/-! ## Direct Closure of Conjecture S2 via `W2Blowup + W2RootRigid` -/

/-- Over any infinite field, every irreducible, full-support, multiaffine, generically agreeing
cube rule in `levelIdeal ^ 2` (`InW2`) has parity rank at most two. -/
theorem parityRankLE2_of_inW2 [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hPM : PolyMA R) (hIrr : Irreducible R) (hvars : R.vars = Finset.univ)
    (hGA : GenericAgree (evalP R)) (hW2 : InW2 R) :
    ParityRankLE2 R :=
  parityRankLE2_of_mem_W2 w2NonCaseJClosure hIrr hPM hvars hGA (memW2_of_inW2 hPM hW2)

/-- **Conjecture S2 (`conjS2_direct`)**: direct pure-kernel proof over every algebraically closed
field of characteristic zero, combining `memW2_of_inW2`, `parityRankLE2_of_mem_W2`
(`w2NonCaseJClosure` + `W2BlowupCaseJ`), and `irrClass_of_o2TriRankLE2`.

Has the exact same type as `O2ConjS2.conjS2` and imports no `CubeTypeO2ConjS2*` module. -/
theorem conjS2_direct [CharZero K] [IsAlgClosed K] : ConjS2 (K := K) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  intro R hPM hIrr hvars hGA hW2
  exact irrClass_of_o2TriRankLE2 hIrr hPM hvars hGA
    (Or.inl (parityRankLE2_of_inW2 hPM hIrr hvars hGA hW2))

end

end IntegrableSystems.CubeType.O2ConjS
