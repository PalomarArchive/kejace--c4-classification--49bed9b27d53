module

public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelM1P1M1K4
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelM1P1M1K5
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelM1P1M1K6
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelM1P1M1K7
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelM1P1M1K8
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelCBK4
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelCBK5
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelCBK6
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelCBK7
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelCBK8

/-!
# Rigidity at the sign characters `(−1, 1, −1)` and `(−1, −1, −1)`

Notes `docs/conjectures/o2-thm5-lean.md` §4.4. Two GA multi-affine rules with root `0` whose first
jet (of the second) is `L_{−1,1,−1}` (resp. the checkerboard `L_{−1,−1,−1}`) and which agree in
degrees `≤ 3` are equal: `eq_of_agree` with `KernelZero` in degrees `4..8` from the generated
certificate modules `CubeTypeO2Thm5Kernel{M1P1M1,CB}K{4..8}`.

Not claimed: the lower-order steps of Theorem 5(d), (e), O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm5Rigidity

open O2Thm5Tower O2Thm5Segre

/-- **Rigidity at `(−1, 1, −1)`.** -/
theorem eq_of_agree_m1p1m1 {K : Type*} [Field K] [CharZero K] {P P' : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hP' : PolyMA P') (hG : GenericAgree (evalP P))
    (hG' : GenericAgree (evalP P')) (h0 : MvPolynomial.eval (fun _ ↦ (0 : K)) P = 0)
    (h0' : MvPolynomial.eval (fun _ ↦ (0 : K)) P' = 0)
    (hgrad : ∀ v, grad P' 0 v = (O2Thm5Kernel.M1P1M1K4.cZ v : K))
    (hagree : ∀ k ≤ 3, MvPolynomial.homogeneousComponent k P =
      MvPolynomial.homogeneousComponent k P') : P = P' := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  refine eq_of_agree hP hP' hG hG' h0 h0' (by norm_num) hagree fun k hk hk8 ↦ ?_
  interval_cases k
  · exact O2Thm5Kernel.M1P1M1K4.kernelZero hgrad
  · exact O2Thm5Kernel.M1P1M1K5.kernelZero hgrad
  · exact O2Thm5Kernel.M1P1M1K6.kernelZero hgrad
  · exact O2Thm5Kernel.M1P1M1K7.kernelZero hgrad
  · exact O2Thm5Kernel.M1P1M1K8.kernelZero hgrad

/-- **Rigidity at the checkerboard `(−1, −1, −1)`.** -/
theorem eq_of_agree_cb {K : Type*} [Field K] [CharZero K] {P P' : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hP' : PolyMA P') (hG : GenericAgree (evalP P))
    (hG' : GenericAgree (evalP P')) (h0 : MvPolynomial.eval (fun _ ↦ (0 : K)) P = 0)
    (h0' : MvPolynomial.eval (fun _ ↦ (0 : K)) P' = 0)
    (hgrad : ∀ v, grad P' 0 v = (O2Thm5Kernel.CBK4.cZ v : K))
    (hagree : ∀ k ≤ 3, MvPolynomial.homogeneousComponent k P =
      MvPolynomial.homogeneousComponent k P') : P = P' := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  refine eq_of_agree hP hP' hG hG' h0 h0' (by norm_num) hagree fun k hk hk8 ↦ ?_
  interval_cases k
  · exact O2Thm5Kernel.CBK4.kernelZero hgrad
  · exact O2Thm5Kernel.CBK5.kernelZero hgrad
  · exact O2Thm5Kernel.CBK6.kernelZero hgrad
  · exact O2Thm5Kernel.CBK7.kernelZero hgrad
  · exact O2Thm5Kernel.CBK8.kernelZero hgrad

end IntegrableSystems.CubeType.O2Thm5Rigidity
