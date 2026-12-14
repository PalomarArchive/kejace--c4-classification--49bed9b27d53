module

public import IntegrableSystems.Classification.CubeTypeO2Thm12PairCases
public import IntegrableSystems.Classification.CubeTypeO2Thm12PP2
public import IntegrableSystems.Classification.CubeTypeO2Thm12PP3
public import IntegrableSystems.Classification.CubeTypeO2Thm12PP4
public import IntegrableSystems.Classification.CubeTypeO2Thm12PP5
public import IntegrableSystems.Classification.CubeTypeO2Thm12PP6
public import IntegrableSystems.Classification.CubeTypeO2Thm12PP7
public import IntegrableSystems.Classification.CubeTypeO2Thm12PP8
public import IntegrableSystems.Classification.CubeTypeO2Thm12PPB2

/-!
# Theorem 9 (pair kernels), exact: the kernel statements from the generated certificates (T12.5)

Notes `docs/conjectures/o2-thm12-lean.md`; jet tower `docs/conjectures/o2-jet-tower.md` §13.2.

The generated modules `CubeTypeO2Thm12PP<k>` (`scripts/cas/o2-thm12/pair_param_cert.py`) prove, on the
region `sat ≠ 0` of each family, that `D^{(2)}_L` has zero kernel in degree `k` on pairs vanishing at
the pivots (`KRes2`). Here the regions are identified:

* **`pairKer2`**: `PairKer2` (degree `2`, `pq(p − 1) ≠ 0`, the five gauge pivots);
* **`pairKer3`**: `PairKer3` (degree `3`, `pq(p² − 1) ≠ 0` or `pq(q² − 1) ≠ 0`);
* **`pairKerHi`**: `PairKerHi` (degrees `4..8`, `pq ≠ 0`);
* **`pairKer2B`**: `PairKer2B` (degree `2` on the line `p = 1`, `q(q² − 1) ≠ 0`, the gauge pivots
  and lower `X₄X₆`).

**`thm12_input_of_BCDE`**: the `thm12` input of `o2_main_decl_irrClass` from the cases (b)–(e) of
Theorem 10 alone.

Not claimed: `Thm12PairB … Thm12PairE`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12PairKernels

open MvPolynomial JetCert TropicalCross
open O2MainConditional O2Thm5Segre O2Thm5Statement O2Thm12PairParam O2Thm12PairComb O2Thm12PairA
  O2Thm12PairCases

variable {K : Type*} [Field K] [CharZero K]

/-- Theorem 9, degree `2` on the line `p = 1`. -/
def PairKer2B : Prop :=
  ∀ θ : ℕ → K, θ 257 * (θ 257 ^ 2 - 1) ≠ 0 → KRes2 segre2BF 2 [[3, 17, 129, 18, 656, 80]] θ

theorem pairKer2 : PairKer2 (K := K) := fun θ h ↦ by
  have := O2Thm12P.P2.fam0 (K := K) θ (by
    simp only [O2Thm12P.P2.N0sat, FPoly.eval, FMono.eval]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
      List.sum_nil]
    push_cast
    convert h using 1
    ring)
  exact this

theorem pairKer2B : PairKer2B (K := K) := fun θ h ↦ by
  have := O2Thm12P.PB2.fam0 (K := K) θ (by
    simp only [O2Thm12P.PB2.N0sat, FPoly.eval, FMono.eval]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
      List.sum_nil]
    push_cast
    convert h using 1
    ring)
  exact this

theorem pairKer3 : PairKer3 (K := K) := fun θ hpq h ↦ by
  rcases h with h | h
  · exact O2Thm12P.P3.fam0 (K := K) θ (by
      simp only [O2Thm12P.P3.N0sat, FPoly.eval, FMono.eval]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
        List.sum_nil]
      push_cast
      convert mul_ne_zero hpq (sub_ne_zero.mpr h) using 1
      ring)
  · exact O2Thm12P.P3.fam1 (K := K) θ (by
      simp only [O2Thm12P.P3.N1sat, FPoly.eval, FMono.eval]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons,
        List.sum_nil]
      push_cast
      convert mul_ne_zero hpq (sub_ne_zero.mpr h) using 1
      ring)

theorem pairKerHi : PairKerHi (K := K) := fun θ k hk4 hk8 hpq ↦ by
  have e : ∀ f : FPoly, f = [(1, [(256, 1), (257, 1)])] → FPoly.eval f θ ≠ 0 := by
    rintro f rfl
    simp only [FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.sum_cons, List.sum_nil]
    push_cast
    convert hpq using 1
    ring
  interval_cases k
  · exact O2Thm12P.P4.fam0 θ (e _ rfl)
  · exact O2Thm12P.P5.fam0 θ (e _ rfl)
  · exact O2Thm12P.P6.fam0 θ (e _ rfl)
  · exact O2Thm12P.P7.fam0 θ (e _ rfl)
  · exact O2Thm12P.P8.fam0 θ (e _ rfl)

/-- **The `thm12` input** from the cases (b)–(e) of Theorem 10 (the kernels of Theorem 9 and case (a)
are proved). -/
theorem thm12_input_of_BCDE [IsAlgClosed K] (hB : Thm12PairB (K := K)) (hC : Thm12PairC (K := K))
    (hD : Thm12PairD (K := K)) (hE : Thm12PairE (K := K)) :
    ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → LevelReg R → IrrClass R :=
  thm12_input_of_cases pairKer2 pairKer3 pairKerHi hB hC hD hE

end IntegrableSystems.CubeType.O2Thm12PairKernels
