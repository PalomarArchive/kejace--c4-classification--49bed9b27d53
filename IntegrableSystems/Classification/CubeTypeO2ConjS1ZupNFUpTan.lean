module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1ZupNFUp
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18Rule
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18R86h
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# S1.8: `K′ = 0` along `Ψ` gives the tangency relations of the upper 3-jet (O2F-83f, O2F-83g)

`KpZero R m` says that the upper 2-jet vanishes at the generic upper point `(a₁, a₂, ψ(a₁))` with
top `ψ(a₂)`. The cleared numerators of the second derivatives `∂_u∂_vR` at these points are then
zero polynomials in `a` (`clrPoly`, `clrPoly_eq_zero`). Along the two curves
`s ↦ (b₀ + e₀s, b₁ + e₁s, ψ(b₀ + e₀s))` with top `ψ(b₁ + e₁s)` through `b ∈ Ψ` (evaluated in the power
series ring `K⟦s⟧`, where `m₀ + m₁(b_i + e_i s)` is invertible), the first-order Taylor coefficient
gives:

* **`kpZero_tangent`**: `Σ_w d_w·∂_w∂_u∂_vR(b; ψ(b₁)) = 0`, `d = (e₀, e₁, e₁, e₁, e₀ψ′(b₀), e₀ψ′(b₀),
  e₀ψ′(b₀), e₁ψ′(b₁))`.

Tools: `ps_taylor1` (first-order Taylor coefficient of `aeval x H` in `K⟦s⟧`), `ps_coeff_div`,
`clrPoly_map` (the cleared numerator under any `K`-algebra map with invertible denominators),
`eq_zero_of_generic3`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

local notation "R3" => MvPolynomial (Fin 3) K

private theorem aeval_self {n : ℕ} (b : Fin n → K) (f : MvPolynomial (Fin n) K) :
    aeval b f = eval b f := rfl

/-! ## Power series -/

theorem ps_coeff_one_mul (f g : PowerSeries K) :
    PowerSeries.coeff 1 (f * g) = PowerSeries.constantCoeff f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 1 f * PowerSeries.constantCoeff g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, zero_add]

/-- **First-order Taylor coefficient** of `H(x(s))` in `K⟦s⟧`. -/
theorem ps_taylor1 {σ : Type*} [Fintype σ] [DecidableEq σ] (x : σ → PowerSeries K)
    (H : MvPolynomial σ K) :
    PowerSeries.constantCoeff (aeval x H) = eval (fun v ↦ PowerSeries.constantCoeff (x v)) H ∧
      PowerSeries.coeff 1 (aeval x H) = ∑ w, PowerSeries.coeff 1 (x w) *
        eval (fun v ↦ PowerSeries.constantCoeff (x v)) (pderiv w H) := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    refine ⟨by simp [PowerSeries.constantCoeff_C], ?_⟩
    simp [PowerSeries.coeff_C]
  | add p q hp hq =>
    refine ⟨by rw [map_add, map_add, hp.1, hq.1, map_add], ?_⟩
    rw [map_add, map_add, hp.2, hq.2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [map_add, map_add, mul_add]
  | mul_X p n hp =>
    refine ⟨by rw [map_mul, map_mul, hp.1, aeval_X, map_mul, eval_X], ?_⟩
    rw [map_mul, aeval_X, ps_coeff_one_mul, hp.1, hp.2]
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, eval_X, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      ring
    · rw [Finset.sum_eq_single n (fun w _ hw ↦ by simp [Pi.single_apply, Ne.symm hw]) (by simp)]
      simp [Pi.single_apply]
      ring

theorem ps_coeff_div (n d : PowerSeries K) (hd : PowerSeries.constantCoeff d ≠ 0) :
    PowerSeries.constantCoeff (n * d⁻¹) =
        PowerSeries.constantCoeff n / PowerSeries.constantCoeff d ∧
      PowerSeries.coeff 1 (n * d⁻¹) = (PowerSeries.coeff 1 n * PowerSeries.constantCoeff d -
        PowerSeries.constantCoeff n * PowerSeries.coeff 1 d) / PowerSeries.constantCoeff d ^ 2 := by
  have hinv := PowerSeries.mul_inv_cancel d hd
  have h1 := congrArg (PowerSeries.coeff 1) hinv
  rw [ps_coeff_one_mul, PowerSeries.constantCoeff_inv] at h1
  simp only [PowerSeries.coeff_one, one_ne_zero, if_false] at h1
  refine ⟨by rw [map_mul, PowerSeries.constantCoeff_inv, div_eq_mul_inv], ?_⟩
  rw [ps_coeff_one_mul, PowerSeries.constantCoeff_inv]
  have e : PowerSeries.coeff 1 d⁻¹ = -(PowerSeries.coeff 1 d) / PowerSeries.constantCoeff d ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hd)]
    have h2 := mul_inv_cancel₀ hd
    linear_combination PowerSeries.constantCoeff d * h1 - PowerSeries.coeff 1 d * h2
  rw [e]
  field_simp
  ring

/-! ## The cleared numerator of a multiaffine polynomial at the upper points -/

/-- `∏_v D_v(a)·H((N_v/D_v)(a))` for the upper point `(a₁; a₂³; ψ(a₁)³; ψ(a₂))`, as a polynomial. -/
def clrPoly (m : Fin 4 → K) (H : MvPolynomial (Fin 8) K) : R3 :=
  ∑ S : Finset (Fin 8), C (H.coeff (Multiaffine.squarefreeExponent S)) *
    ((∏ v ∈ S, s18N m v) * ∏ v ∈ Sᶜ, s18D m v)

theorem clrPoly_map {A : Type*} [CommRing A] [Algebra K A] (φ : R3 →ₐ[K] A) (m : Fin 4 → K)
    {H : MvPolynomial (Fin 8) K} (hH : PolyMA H) (d : Fin 8 → A)
    (hd : ∀ v, φ (s18D m v) * d v = 1) :
    φ (clrPoly m H) = (∏ v, φ (s18D m v)) * aeval (fun v ↦ φ (s18N m v) * d v) H := by
  conv_rhs => rw [← Multiaffine.polynomial_recover H hH]
  simp only [Multiaffine.polynomial, Multiaffine.recover, clrPoly, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [map_mul, map_prod, aeval_C, aeval_X]
  rw [show φ (C (H.coeff (Multiaffine.squarefreeExponent S))) =
      algebraMap K A (H.coeff (Multiaffine.squarefreeExponent S)) from φ.commutes _,
    ← Finset.prod_mul_prod_compl S (fun v ↦ φ (s18D m v)), Finset.prod_mul_distrib]
  have h1 : (∏ v ∈ S, φ (s18D m v)) * ∏ v ∈ S, d v = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun v _ ↦ hd v
  linear_combination (-(algebraMap K A (H.coeff (Multiaffine.squarefreeExponent S)) *
    (∏ v ∈ S, φ (s18N m v)) * ∏ v ∈ Sᶜ, φ (s18D m v))) * h1

variable {R : MvPolynomial (Fin 8) K} {E : ExitData R} {m : Fin 4 → K}

/-- Under `K′ = 0`, the cleared second derivatives at the upper points vanish identically. -/
theorem clrPoly_eq_zero [CharZero K] (hS : S18Setting R E m) (hK : KpZero R m) (u v : Fin 8) :
    clrPoly m (pderiv u (pderiv v R)) = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hR := hS.ma
  have hm := hS.psi.1
  have hH : PolyMA (pderiv u (pderiv v R)) := polyMA_pderiv (polyMA_pderiv hR v) u
  suffices hG : Generic3 (fun a ↦ eval a (clrPoly m (pderiv u (pderiv v R))) = 0) by
    obtain ⟨g, hg, hgen⟩ := hG
    exact eq_zero_of_generic3 hg hgen
  refine generic3_imp (fun a ha ↦ ?_) (generic3_and hK (generic3_ne_zero
    (mul_ne_zero (lin_ne_zero_of hm 1) (lin_ne_zero_of hm 2))))
  obtain ⟨hj, hD⟩ := ha
  simp only [map_mul, map_add, eval_C, eval_X, ne_eq, mul_eq_zero, not_or] at hD
  obtain ⟨h1, h2⟩ := hD
  have hd : ∀ v, eval a (s18D m v) ≠ 0 := fun v ↦ by
    fin_cases v <;> simp [s18D, h1, h2]
  have e := clrPoly_map (aeval a) m hH (fun v ↦ (eval a (s18D m v))⁻¹)
    (fun v ↦ by rw [aeval_self]; exact mul_inv_cancel₀ (hd v))
  rw [aeval_self] at e
  rw [e]
  have hx : (fun v ↦ (aeval a) (s18N m v) * (eval a (s18D m v))⁻¹) =
      loPt ((upPt3 m a) 0) ((upPt3 m a) 1) ((upPt3 m a) 2) (psiV m (a 2)) := by
    rw [loPt_upPt3 m a h1 h2]
    funext v
    rw [aeval_self, div_eq_mul_inv]
  rw [show ((aeval (fun v ↦ (aeval a) (s18N m v) * (eval a (s18D m v))⁻¹))
      (pderiv u (pderiv v R)) : K) = eval (fun v ↦ (aeval a) (s18N m v) * (eval a (s18D m v))⁻¹)
        (pderiv u (pderiv v R)) from aeval_self _ _, hx, eval_dd_eq_jet2 hR]
  have hj' : homogeneousComponent 2 (trAt (loPt ((upPt3 m a) 0) ((upPt3 m a) 1) ((upPt3 m a) 2)
      (psiV m (a 2))) R) = 0 := hj
  rw [hj']
  simp

/-- The direction of the curve `s ↦ (b₀ + e₀s, b₁ + e₁s, ψ(b₀ + e₀s); ψ(b₁ + e₁s))` in the eight slots. -/
def tanDir (m : Fin 4 → K) (b : Fin 3 → K) (e0 e1 : K) : Fin 8 → K :=
  ![e0, e1, e1, e1, e0 * dpsi m (b 0), e0 * dpsi m (b 0), e0 * dpsi m (b 0), e1 * dpsi m (b 1)]

/-- **`K′ = 0` along `Ψ`**: the derivative of the 2-jet along the curves through `b ∈ Ψ` vanishes. -/
theorem kpZero_tangent [CharZero K] (hS : S18Setting R E m) (hK : KpZero R m) (b : Fin 3 → K)
    (h0 : m 0 + m 1 * b 0 ≠ 0) (h1 : m 0 + m 1 * b 1 ≠ 0) (hb : b 2 = psiV m (b 0))
    (e0 e1 : K) (u v : Fin 8) :
    ∑ w : Fin 8, tanDir m b e0 e1 w *
      eval (loPt (b 0) (b 1) (b 2) (psiV m (b 1))) (pderiv w (pderiv u (pderiv v R))) = 0 := by
  have hH : PolyMA (pderiv u (pderiv v R)) := polyMA_pderiv (polyMA_pderiv hS.ma v) u
  set xs : Fin 3 → PowerSeries K := ![0, PowerSeries.C (b 0) + PowerSeries.C e0 * PowerSeries.X,
    PowerSeries.C (b 1) + PowerSeries.C e1 * PowerSeries.X] with hxs
  set φ : R3 →ₐ[K] PowerSeries K := aeval xs with hφ
  have hxc : (fun i ↦ PowerSeries.constantCoeff (xs i)) = ![0, b 0, b 1] := by
    funext i; fin_cases i <;> simp [xs]
  have hc0 : ∀ f, PowerSeries.constantCoeff (φ f) = eval ![0, b 0, b 1] f := fun f ↦ by
    rw [hφ, (ps_taylor1 xs f).1, hxc]
  have hc1 : ∀ f, PowerSeries.coeff 1 (φ f) =
      e0 * eval ![0, b 0, b 1] (pderiv 1 f) + e1 * eval ![0, b 0, b 1] (pderiv 2 f) := fun f ↦ by
    rw [hφ, (ps_taylor1 xs f).2, hxc, Fin.sum_univ_three]
    simp [xs, PowerSeries.coeff_X, PowerSeries.coeff_C]
  have hD0 : ∀ v, PowerSeries.constantCoeff (φ (s18D m v)) ≠ 0 := fun v ↦ by
    rw [hc0]; fin_cases v <;> simp [s18D, h0, h1]
  have e := clrPoly_map φ m hH (fun v ↦ (φ (s18D m v))⁻¹)
    (fun v ↦ PowerSeries.mul_inv_cancel _ (hD0 v))
  rw [clrPoly_eq_zero hS hK u v, map_zero] at e
  have hprod : (∏ v, φ (s18D m v)) ≠ 0 := fun h ↦ by
    have := congrArg PowerSeries.constantCoeff h
    rw [map_prod, map_zero] at this
    exact (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hD0 v) this
  have hA := (mul_eq_zero.mp e.symm).resolve_left hprod
  obtain ⟨-, h1c⟩ := ps_taylor1 (fun v ↦ φ (s18N m v) * (φ (s18D m v))⁻¹) (pderiv u (pderiv v R))
  rw [hA, map_zero] at h1c
  have hy : ∀ w, PowerSeries.constantCoeff (φ (s18N m w) * (φ (s18D m w))⁻¹) =
      loPt (b 0) (b 1) (b 2) (psiV m (b 1)) w ∧
      PowerSeries.coeff 1 (φ (s18N m w) * (φ (s18D m w))⁻¹) = tanDir m b e0 e1 w := fun w ↦ by
    obtain ⟨c0, c1⟩ := ps_coeff_div (φ (s18N m w)) (φ (s18D m w)) (hD0 w)
    rw [c0, c1, hc0, hc0, hc1, hc1]
    fin_cases w <;> simp [s18N, s18D, loPt, tanDir, pderiv_X, hb, psiV, dpsi] <;> field_simp <;> ring
  have hP : (fun v ↦ PowerSeries.constantCoeff (φ (s18N m v) * (φ (s18D m v))⁻¹)) =
      loPt (b 0) (b 1) (b 2) (psiV m (b 1)) := funext fun w ↦ (hy w).1
  rw [hP] at h1c
  rw [h1c]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [(hy w).2]

end

end IntegrableSystems.CubeType.O2ConjS1
