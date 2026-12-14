module

public import IntegrableSystems.Classification.CubeTypeO2ResidualInvariantJCert

/-!
# Complete §37.3 rigidity for the exceptional `J` Hessian `K = (-1, 1; 1, 0)`

Notes: `docs/conjectures/o2-rds-astra.md` §37.3 (Proposition 37.1, exceptional `J` case).

Using the kernel-checked certificate in `CubeTypeO2ResidualInvariantJCert` and the general
machinery in `CubeTypeO2ResidualInvariant`:

* `hessianJ_dominant`: all four ordered maps `W₁, …, W₄ = hessianW (-1) 1 1 0` are dominant
  (`aeval (W l)` is injective for every `l : Fin 4`) over any characteristic-zero field `L`.
* `hessianJ_ker_first_four_eq_zero`: every covector tuple in `ker (blockDiffMatrix (hessianW
  (-1) 1 1 0))` over `RatFn (Fin 10) L` lies in the 3-dimensional span of the three explicit
  cocycle kernel vectors `cocycleKerP, cocycleKerQ, cocycleKerR` (derived from `P - Q + R - S = 0`
  and injectivity of the `30 × 25` submatrix `blockDiffMatrixJ25`), hence vanishes on the first
  four coordinates of `W₁`.
* `exists_rename_tail3_of_pderiv_first_four`: any rational function `Q / P` on `Fin 7` whose first
  four partial derivatives vanish descends to `Q₃ / P₃` in the last three coordinates `(Y₄, Y₅, Y₆)`.
* `hessianJ_commonRatInvariantRigidFrac`: `O2ResidualWeighted.CommonRatInvariantRigidFrac
  (hessianW (-1) 1 1 0)` over any characteristic-zero field `L`, retaining the essential ordered
  same-function condition via `O2ResidualInvariant.cocycle_same_function_rigid`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualInvariantJ

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2ConjSInfra
open IntegrableSystems.CubeType.O2ResidualWeighted
open IntegrableSystems.CubeType.O2ResidualInvariant

noncomputable section

variable {L : Type*} [Field L]

/-! ## 1. Dominance of all four exceptional `J` maps -/

/-- All four maps `hessianW (-1 : L) 1 1 0 l` (`l : Fin 4`) are dominant (`aeval` injective) over
any characteristic-zero field `L`. -/
theorem hessianJ_dominant [CharZero L] (l : Fin 4) :
    Function.Injective
      (aeval (hessianW (-1 : L) 1 1 0 l) : MvPolynomial (Fin 7) L →ₐ[L] MvPolynomial (Fin 10) L) :=
  aeval_injective_of_jacobianDet_ne_zero (hessianW (-1 : L) 1 1 0 l) (eJ l)
    (eJ_injective l) (hessianJ_jacobianDet_ne_zero l)

/-! ## 2. Exact 3-dimensional kernel of `blockDiffMatrix` for `K = J` -/

/-- Cocycle kernel vector for `dP` (`Q - R + S = P`). -/
private def cocycleKerP : Fin 4 × Fin 7 → RatFn (Fin 10) L
  | (0, 4) => 1
  | (1, 4) => 1
  | (2, 4) => 1
  | (3, 4) => 1
  | (3, 5) => -1
  | (3, 6) => 1
  | _ => 0

/-- Cocycle kernel vector for `dQ` (`P + R - S = Q`). -/
private def cocycleKerQ : Fin 4 × Fin 7 → RatFn (Fin 10) L
  | (0, 5) => 1
  | (1, 5) => 1
  | (2, 4) => 1
  | (2, 5) => 1
  | (2, 6) => -1
  | (3, 4) => 1
  | _ => 0

/-- Cocycle kernel vector for `dR` (`-P + Q + S = R`). -/
private def cocycleKerR : Fin 4 × Fin 7 → RatFn (Fin 10) L
  | (0, 6) => 1
  | (1, 4) => -1
  | (1, 5) => 1
  | (1, 6) => 1
  | (2, 5) => 1
  | (3, 5) => 1
  | _ => 0

private theorem pderiv_hessianJ_cocycle (j : Fin 10) :
    pderiv j (hessianW (-1 : L) 1 1 0 0 4) - pderiv j (hessianW (-1 : L) 1 1 0 0 5) +
      pderiv j (hessianW (-1 : L) 1 1 0 0 6) - pderiv j (hessianW (-1 : L) 1 1 0 1 6) = 0 := by
  have h := congrArg (pderiv j) (hessianJ_cocycle (L := L))
  simpa only [map_sub, map_add, map_zero] using h

private theorem hessianW_14 :
    hessianW (-1 : L) 1 1 0 1 4 = hessianW (-1 : L) 1 1 0 0 4 := by
  simp only [hessianW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
private theorem hessianW_15 :
    hessianW (-1 : L) 1 1 0 1 5 = hessianW (-1 : L) 1 1 0 0 5 := by
  simp only [hessianW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
private theorem hessianW_24 :
    hessianW (-1 : L) 1 1 0 2 4 = hessianW (-1 : L) 1 1 0 0 4 := by
  simp only [hessianW, Matrix.cons_val_zero, Matrix.cons_val]
private theorem hessianW_25 :
    hessianW (-1 : L) 1 1 0 2 5 = hessianW (-1 : L) 1 1 0 0 6 := by
  simp only [hessianW, Matrix.cons_val_zero, Matrix.cons_val]
private theorem hessianW_26 :
    hessianW (-1 : L) 1 1 0 2 6 = hessianW (-1 : L) 1 1 0 1 6 := by
  simp only [hessianW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
private theorem hessianW_34 :
    hessianW (-1 : L) 1 1 0 3 4 = hessianW (-1 : L) 1 1 0 0 5 := by
  simp only [hessianW, Matrix.cons_val_zero, Matrix.cons_val]
private theorem hessianW_35 :
    hessianW (-1 : L) 1 1 0 3 5 = hessianW (-1 : L) 1 1 0 0 6 := by
  simp only [hessianW, Matrix.cons_val_zero, Matrix.cons_val]
private theorem hessianW_36 :
    hessianW (-1 : L) 1 1 0 3 6 = hessianW (-1 : L) 1 1 0 1 6 := by
  simp only [hessianW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private theorem mulVec_cocycleKerP :
    ((blockDiffMatrix (hessianW (-1 : L) 1 1 0)).map
      (algebraMap (MvPolynomial (Fin 10) L) (RatFn (Fin 10) L))).mulVec cocycleKerP = 0 := by
  funext ⟨l, j⟩
  rw [blockDiffMatrix_mulVec, Pi.zero_apply]
  have hc := congrArg (algebraMap (MvPolynomial (Fin 10) L) (RatFn (Fin 10) L))
    (pderiv_hessianJ_cocycle (L := L) j)
  simp only [map_sub, map_add, map_zero] at hc
  match l with
  | 0 =>
    have hs : (0 : Fin 3).succ = 1 := rfl
    rw [hs]
    simp only [Fin.sum_univ_seven, cocycleKerP, mul_one, mul_zero, add_zero, zero_add, hessianW_14]
    exact sub_self _
  | 1 =>
    have hs : (1 : Fin 3).succ = 2 := rfl
    rw [hs]
    simp only [Fin.sum_univ_seven, cocycleKerP, mul_one, mul_zero, add_zero, zero_add, hessianW_24]
    exact sub_self _
  | 2 =>
    have hs : (2 : Fin 3).succ = 3 := rfl
    rw [hs]
    simp only [Fin.sum_univ_seven, cocycleKerP, mul_one, mul_zero, mul_neg, add_zero, zero_add,
      hessianW_34, hessianW_35, hessianW_36]
    linear_combination -hc

private theorem mulVec_cocycleKerQ :
    ((blockDiffMatrix (hessianW (-1 : L) 1 1 0)).map
      (algebraMap (MvPolynomial (Fin 10) L) (RatFn (Fin 10) L))).mulVec cocycleKerQ = 0 := by
  funext ⟨l, j⟩
  rw [blockDiffMatrix_mulVec, Pi.zero_apply]
  have hc := congrArg (algebraMap (MvPolynomial (Fin 10) L) (RatFn (Fin 10) L))
    (pderiv_hessianJ_cocycle (L := L) j)
  simp only [map_sub, map_add, map_zero] at hc
  match l with
  | 0 =>
    have hs : (0 : Fin 3).succ = 1 := rfl
    rw [hs]
    simp only [Fin.sum_univ_seven, cocycleKerQ, mul_one, mul_zero, add_zero, zero_add, hessianW_15]
    exact sub_self _
  | 1 =>
    have hs : (1 : Fin 3).succ = 2 := rfl
    rw [hs]
    simp only [Fin.sum_univ_seven, cocycleKerQ, mul_one, mul_zero, mul_neg, add_zero, zero_add,
      hessianW_24, hessianW_25, hessianW_26]
    linear_combination hc
  | 2 =>
    have hs : (2 : Fin 3).succ = 3 := rfl
    rw [hs]
    simp only [Fin.sum_univ_seven, cocycleKerQ, mul_one, mul_zero, add_zero, zero_add, hessianW_34]
    exact sub_self _

private theorem mulVec_cocycleKerR :
    ((blockDiffMatrix (hessianW (-1 : L) 1 1 0)).map
      (algebraMap (MvPolynomial (Fin 10) L) (RatFn (Fin 10) L))).mulVec cocycleKerR = 0 := by
  funext ⟨l, j⟩
  rw [blockDiffMatrix_mulVec, Pi.zero_apply]
  have hc := congrArg (algebraMap (MvPolynomial (Fin 10) L) (RatFn (Fin 10) L))
    (pderiv_hessianJ_cocycle (L := L) j)
  simp only [map_sub, map_add, map_zero] at hc
  match l with
  | 0 =>
    have hs : (0 : Fin 3).succ = 1 := rfl
    rw [hs]
    simp only [Fin.sum_univ_seven, cocycleKerR, mul_one, mul_zero, mul_neg, add_zero, zero_add,
      hessianW_14, hessianW_15]
    linear_combination -hc
  | 1 =>
    have hs : (1 : Fin 3).succ = 2 := rfl
    rw [hs]
    simp only [Fin.sum_univ_seven, cocycleKerR, mul_one, mul_zero, add_zero, zero_add, hessianW_25]
    exact sub_self _
  | 2 =>
    have hs : (2 : Fin 3).succ = 3 := rfl
    rw [hs]
    simp only [Fin.sum_univ_seven, cocycleKerR, mul_one, mul_zero, add_zero, zero_add, hessianW_35]
    exact sub_self _

private def cols25Emb : Fin 25 ↪ Fin 4 × Fin 7 :=
  ⟨cols25, by decide⟩

private theorem mem_cols25Emb_or (x : Fin 4 × Fin 7) :
    x ∈ Finset.univ.map cols25Emb ∨ x = (3, 4) ∨ x = (3, 5) ∨ x = (3, 6) := by
  revert x; decide

/-- Any vector `v'` vanishing on `(3, 4), (3, 5), (3, 6)` has the same image under
`blockDiffMatrix` as its 25-entry restriction `v' ∘ cols25` under `blockDiffMatrixJ25`. -/
private theorem mulVec_eq_mulVec_J25 {v' : Fin 4 × Fin 7 → RatFn (Fin 10) L}
    (h34 : v' (3, 4) = 0) (h35 : v' (3, 5) = 0) (h36 : v' (3, 6) = 0) :
    ((blockDiffMatrix (hessianW (-1 : L) 1 1 0)).map
      (algebraMap (MvPolynomial (Fin 10) L) (RatFn (Fin 10) L))).mulVec v' =
    ((blockDiffMatrixJ25 (L := L)).map
      (algebraMap (MvPolynomial (Fin 10) L) (RatFn (Fin 10) L))).mulVec (v' ∘ cols25) := by
  funext r
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, blockDiffMatrixJ25, Matrix.of_apply,
    comp_apply]
  set f : Fin 4 × Fin 7 → RatFn (Fin 10) L := fun x ↦
    algebraMap (MvPolynomial (Fin 10) L) (RatFn (Fin 10) L)
      (blockDiffMatrix (hessianW (-1 : L) 1 1 0) r x) * v' x
  change ∑ x : Fin 4 × Fin 7, f x = ∑ i : Fin 25, f (cols25Emb i)
  symm
  rw [← Finset.sum_map Finset.univ cols25Emb f]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  rcases mem_cols25Emb_or x with hmem | rfl | rfl | rfl
  · exact absurd hmem hx
  · simp [f, h34]
  · simp [f, h35]
  · simp [f, h36]

/-- **Exact kernel characterization for `K = J`**: any covector tuple `v` in
`ker (blockDiffMatrix (hessianW (-1) 1 1 0))` over `RatFn (Fin 10) L` vanishes on the first four
coordinates `(0, 0), (0, 1), (0, 2), (0, 3)` of `W₁`. -/
theorem hessianJ_ker_first_four_eq_zero [CharZero L]
    {v : Fin 4 × Fin 7 → RatFn (Fin 10) L}
    (hv : ((blockDiffMatrix (hessianW (-1 : L) 1 1 0)).map
      (algebraMap (MvPolynomial (Fin 10) L) (RatFn (Fin 10) L))).mulVec v = 0) :
    v (0, 0) = 0 ∧ v (0, 1) = 0 ∧ v (0, 2) = 0 ∧ v (0, 3) = 0 := by
  set M := (blockDiffMatrix (hessianW (-1 : L) 1 1 0)).map
    (algebraMap (MvPolynomial (Fin 10) L) (RatFn (Fin 10) L))
  set aP := v (3, 6)
  set aQ := v (3, 4) - v (3, 6)
  set aR := v (3, 5) + v (3, 6)
  set v' : Fin 4 × Fin 7 → RatFn (Fin 10) L :=
    v - aP • cocycleKerP - aQ • cocycleKerQ - aR • cocycleKerR
  have hv'ker : M.mulVec v' = 0 := by
    simp only [v', Matrix.mulVec_sub, Matrix.mulVec_smul, hv]
    simp only [M, mulVec_cocycleKerP, mulVec_cocycleKerQ, mulVec_cocycleKerR, smul_zero, sub_zero]
  have h34 : v' (3, 4) = 0 := by
    simp only [v', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cocycleKerP, cocycleKerQ,
      cocycleKerR, mul_one, mul_zero, aP, aQ, aR]; ring
  have h35 : v' (3, 5) = 0 := by
    simp only [v', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cocycleKerP, cocycleKerQ,
      cocycleKerR, mul_one, mul_zero, mul_neg, aP, aQ, aR]; ring
  have h36 : v' (3, 6) = 0 := by
    simp only [v', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cocycleKerP, cocycleKerQ,
      cocycleKerR, mul_one, mul_zero, aP, aQ, aR]; ring
  have hv'25 : v' ∘ cols25 = 0 := by
    apply hessianJ_M25_mulVec_injective (L := L)
    rw [← mulVec_eq_mulVec_J25 h34 h35 h36, hv'ker, Matrix.mulVec_zero]
  have h0 : ∀ c : Fin 25, v' (cols25 c) = 0 := fun c ↦ congrFun hv'25 c
  have h00 : v' (0, 0) = 0 := h0 0
  have h01 : v' (0, 1) = 0 := h0 1
  have h02 : v' (0, 2) = 0 := h0 2
  have h03 : v' (0, 3) = 0 := h0 3
  simp only [v', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cocycleKerP, cocycleKerQ,
    cocycleKerR, mul_zero, sub_zero] at h00 h01 h02 h03
  exact ⟨h00, h01, h02, h03⟩

/-! ## 3. Descending a rational function independent of the first four coordinates -/

/-- Univariate rational constant lemma (private copy of the elimination step on `Fin (n + 1)`):
if `P * pderiv 0 Q = Q * pderiv 0 P` with `P ≠ 0`, then `Q / P` descends to `Fin n` preserving
vanishing of all remaining partial derivatives. -/
private theorem exists_rename_succ_of_pderiv_zero [CharZero L] {n : ℕ}
    {P Q : MvPolynomial (Fin (n + 1)) L} (hP : P ≠ 0)
    (h0 : P * pderiv 0 Q = Q * pderiv 0 P) :
    ∃ P' Q' : MvPolynomial (Fin n) L, P' ≠ 0 ∧
      rename Fin.succ P' * Q = rename Fin.succ Q' * P ∧
      ∀ j : Fin n, P * pderiv j.succ Q = Q * pderiv j.succ P →
        P' * pderiv j Q' = Q' * pderiv j P' := by
  classical
  set A := MvPolynomial (Fin n) L
  set F := FractionRing A
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap L F).injective
  have hinjAF : Function.Injective (algebraMap A F) := IsFractionRing.injective A F
  have hinjPF : Function.Injective (Polynomial.map (algebraMap A F)) :=
    Polynomial.map_injective (algebraMap A F) hinjAF
  set pF : Polynomial F := (finSuccEquiv L n P).map (algebraMap A F)
  set qF : Polynomial F := (finSuccEquiv L n Q).map (algebraMap A F)
  have hpF0 : pF ≠ 0 := by
    intro h
    have h1 : finSuccEquiv L n P = 0 := hinjPF (by simpa [pF] using h)
    exact hP ((finSuccEquiv L n).injective (by simpa using h1))
  have hfin_pd0 : ∀ R : MvPolynomial (Fin (n + 1)) L,
      finSuccEquiv L n (pderiv 0 R) = Polynomial.derivative (finSuccEquiv L n R) := fun R ↦ by
    induction R using MvPolynomial.induction_on with
    | C c => simp [finSuccEquiv_apply]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i ih =>
      simp only [pderiv_mul, map_add, map_mul, ih, Polynomial.derivative_mul]
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [finSuccEquiv_X_zero]
      · simp [finSuccEquiv_X_succ, pderiv_X_of_ne (Fin.succ_ne_zero j)]
  have hfin_ren : ∀ f : A, finSuccEquiv L n (rename Fin.succ f) = Polynomial.C f := fun f ↦ by
    induction f using MvPolynomial.induction_on with
    | C c => simp [finSuccEquiv_apply]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j ih => simp only [map_mul, rename_X, finSuccEquiv_X_succ, ih]
  have hderivF : pF * Polynomial.derivative qF = qF * Polynomial.derivative pF := by
    have h0' := congrArg (fun R ↦ (finSuccEquiv L n R).map (algebraMap A F)) h0
    simp only [map_mul, Polynomial.map_mul, hfin_pd0, ← Polynomial.derivative_map] at h0'
    exact h0'
  -- Solve `pF * qF' = qF * pF'` in `Polynomial F` via `gcd`.
  let d := EuclideanDomain.gcd pF qF
  obtain ⟨p₁, hp₁⟩ : d ∣ pF := EuclideanDomain.gcd_dvd_left pF qF
  obtain ⟨q₁, hq₁⟩ : d ∣ qF := EuclideanDomain.gcd_dvd_right pF qF
  have hd0 : d ≠ 0 := fun h ↦ hpF0 (by rw [hp₁, h, zero_mul])
  have hp₁0 : p₁ ≠ 0 := fun h ↦ hpF0 (by rw [hp₁, h, mul_zero])
  have hrel : IsRelPrime p₁ q₁ := by
    intro g hgp hgq
    obtain ⟨u, hu⟩ := EuclideanDomain.dvd_gcd (hp₁ ▸ mul_dvd_mul_left d hgp)
      (hq₁ ▸ mul_dvd_mul_left d hgq)
    exact isUnit_iff_exists_inv.mpr ⟨u, mul_left_cancel₀ hd0 (by linear_combination -hu)⟩
  have hderiv₁ : p₁ * Polynomial.derivative q₁ = q₁ * Polynomial.derivative p₁ := by
    have h' : (d * p₁) * Polynomial.derivative (d * q₁) =
        (d * q₁) * Polynomial.derivative (d * p₁) := by rwa [← hp₁, ← hq₁]
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul] at h'
    have h2 : d ^ 2 * (p₁ * Polynomial.derivative q₁ - q₁ * Polynomial.derivative p₁) = 0 := by
      linear_combination h'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hd0))
  have hp₁_deriv0 : Polynomial.derivative p₁ = 0 := by
    have hdvd : p₁ ∣ Polynomial.derivative p₁ :=
      hrel.dvd_of_dvd_mul_left ⟨Polynomial.derivative q₁, hderiv₁.symm⟩
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    have hlt := Polynomial.natDegree_derivative_lt (p := p₁) (by
      intro hdeg0
      exact hne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C]))
    omega
  have hp₁C : p₁ = Polynomial.C (p₁.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hp₁_deriv0)
  have hq₁_deriv0 : Polynomial.derivative q₁ = 0 := by
    rw [hp₁_deriv0, mul_zero] at hderiv₁
    exact (mul_eq_zero.mp hderiv₁).resolve_left hp₁0
  have hq₁C : q₁ = Polynomial.C (q₁.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hq₁_deriv0)
  have hu0 : p₁.coeff 0 ≠ 0 := fun h ↦ hp₁0 (by rw [hp₁C, h, map_zero])
  set a : F := q₁.coeff 0 / p₁.coeff 0
  have ha : qF = Polynomial.C a * pF := by
    have hc : Polynomial.C a * Polynomial.C (p₁.coeff 0) = Polynomial.C (q₁.coeff 0) := by
      rw [← map_mul, div_mul_cancel₀ _ hu0]
    calc
      qF = d * q₁ := hq₁
      _ = d * Polynomial.C (q₁.coeff 0) := by conv_lhs => rw [hq₁C]
      _ = d * (Polynomial.C a * Polynomial.C (p₁.coeff 0)) := by rw [hc]
      _ = Polynomial.C a * (d * Polynomial.C (p₁.coeff 0)) := by ring
      _ = Polynomial.C a * (d * p₁) := by conv_rhs => rw [hp₁C]; simp [a]
      _ = Polynomial.C a * pF := by rw [← hp₁]
  obtain ⟨⟨b, ⟨a₀, ha₀_mem⟩⟩, ha_eq⟩ := IsLocalization.surj (nonZeroDivisors A) a
  have ha₀ : a₀ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha₀_mem
  have hCmul : Polynomial.C (algebraMap A F a₀) * qF = Polynomial.C (algebraMap A F b) * pF := by
    rw [ha, ← mul_assoc, ← Polynomial.C_mul, mul_comm (algebraMap A F a₀) a, ha_eq]
  have hfin : Polynomial.C a₀ * finSuccEquiv L n Q = Polynomial.C b * finSuccEquiv L n P := by
    apply hinjPF
    simpa only [Polynomial.map_mul, Polynomial.map_C] using hCmul
  have hPQ : rename Fin.succ a₀ * Q = rename Fin.succ b * P := by
    apply (finSuccEquiv L n).injective
    simpa only [map_mul, hfin_ren] using hfin
  refine ⟨a₀, b, ha₀, hPQ, fun j hj ↦ ?_⟩
  have hpd := congrArg (pderiv j.succ) hPQ
  simp only [pderiv_mul, pderiv_rename (Fin.succ_injective n)] at hpd
  have hmul : rename Fin.succ (a₀ * pderiv j b - b * pderiv j a₀) * P ^ 2 = 0 := by
    rw [map_sub, map_mul, map_mul]
    linear_combination -rename Fin.succ a₀ * P * hpd +
      rename Fin.succ a₀ * rename Fin.succ a₀ * hj +
      rename Fin.succ (pderiv j a₀) * P * hPQ +
      rename Fin.succ a₀ * pderiv j.succ P * hPQ
  have hzero : rename Fin.succ (a₀ * pderiv j b - b * pderiv j a₀) = 0 :=
    (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hP)
  exact sub_eq_zero.mp ((rename_injective Fin.succ (Fin.succ_injective n)) (by simpa using hzero))

private theorem rename_succ_comp_ratio {k m : ℕ} {f : Fin k → Fin m}
    {A B : MvPolynomial (Fin k) L} {P Q : MvPolynomial (Fin m) L}
    {P' Q' : MvPolynomial (Fin (m + 1)) L}
    (hP : P ≠ 0)
    (h1 : rename f A * Q = rename f B * P)
    (h2 : rename Fin.succ P * Q' = rename Fin.succ Q * P') :
    rename (Fin.succ ∘ f) A * Q' = rename (Fin.succ ∘ f) B * P' := by
  have hP' : rename (Fin.succ : Fin m → Fin (m + 1)) P ≠ 0 := fun h ↦
    hP ((rename_injective _ (Fin.succ_injective m)) (by simpa using h))
  have h1' := congrArg (rename (Fin.succ : Fin m → Fin (m + 1))) h1
  simp only [map_mul, rename_rename] at h1'
  apply mul_left_cancel₀ hP'
  linear_combination rename (Fin.succ ∘ f) A * h2 + P' * h1'

/-- Any rational function `Q / P` on `Fin 7` whose first four partial derivatives vanish descends
to `Q₃ / P₃` in the last three coordinates `(Y₄, Y₅, Y₆)`. -/
theorem exists_rename_tail3_of_pderiv_first_four [CharZero L]
    {P Q : MvPolynomial (Fin 7) L} (hP : P ≠ 0)
    (h0 : P * pderiv 0 Q = Q * pderiv 0 P)
    (h1 : P * pderiv 1 Q = Q * pderiv 1 P)
    (h2 : P * pderiv 2 Q = Q * pderiv 2 P)
    (h3 : P * pderiv 3 Q = Q * pderiv 3 P) :
    ∃ P₃ Q₃ : MvPolynomial (Fin 3) L, P₃ ≠ 0 ∧
      rename (![4, 5, 6] : Fin 3 → Fin 7) P₃ * Q =
        rename (![4, 5, 6] : Fin 3 → Fin 7) Q₃ * P := by
  obtain ⟨P₆, Q₆, hP₆, hPQ₆, hd₆⟩ := exists_rename_succ_of_pderiv_zero hP h0
  obtain ⟨P₅, Q₅, hP₅, hPQ₅, hd₅⟩ := exists_rename_succ_of_pderiv_zero hP₆ (hd₆ 0 h1)
  obtain ⟨P₄, Q₄, hP₄, hPQ₄, hd₄⟩ := exists_rename_succ_of_pderiv_zero hP₅ (hd₅ 0 (hd₆ 1 h2))
  obtain ⟨P₃, Q₃, hP₃, hPQ₃, -⟩ := exists_rename_succ_of_pderiv_zero hP₄ (hd₄ 0 (hd₅ 1 (hd₆ 2 h3)))
  refine ⟨P₃, Q₃, hP₃, ?_⟩
  have hcomp : (Fin.succ : Fin 6 → Fin 7) ∘ (Fin.succ : Fin 5 → Fin 6) ∘
      (Fin.succ : Fin 4 → Fin 5) ∘ (Fin.succ : Fin 3 → Fin 4) = ![4, 5, 6] := by
    funext i; fin_cases i <;> decide
  have hstep1 := rename_succ_comp_ratio hP₄ hPQ₃ hPQ₄
  have hstep2 := rename_succ_comp_ratio hP₅ hstep1 hPQ₅
  have hstep3 := rename_succ_comp_ratio hP₆ hstep2 hPQ₆
  simpa only [hcomp] using hstep3

/-! ## 4. Complete §37.3 rigidity theorem for the exceptional `J` Hessian -/

private theorem aeval_tail3_map {u : Fin 7 → MvPolynomial (Fin 10) L}
    {P Q R : MvPolynomial (Fin 10) L} {σ : Fin 3 → MvPolynomial (Fin 3) L}
    (h0 : u 4 = aeval ![P, Q, R] (σ 0))
    (h1 : u 5 = aeval ![P, Q, R] (σ 1))
    (h2 : u 6 = aeval ![P, Q, R] (σ 2))
    (f : MvPolynomial (Fin 3) L) :
    aeval u (rename (![4, 5, 6] : Fin 3 → Fin 7) f) = aeval ![P, Q, R] (aeval σ f) := by
  have hhom : (aeval u).comp (rename (![4, 5, 6] : Fin 3 → Fin 7)) =
      (aeval ![P, Q, R]).comp (aeval σ) := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  exact AlgHom.congr_fun hhom f

private theorem aeval_tail3_W1 {u : Fin 7 → MvPolynomial (Fin 10) L}
    {P Q R : MvPolynomial (Fin 10) L}
    (h4 : u 4 = P) (h5 : u 5 = Q) (h6 : u 6 = P - Q + R) (f : MvPolynomial (Fin 3) L) :
    aeval u (rename (![4, 5, 6] : Fin 3 → Fin 7) f) =
      aeval ![P, Q, R] (aeval (![X 0, X 1, X 0 - X 1 + X 2] : Fin 3 → MvPolynomial (Fin 3) L) f) :=
  aeval_tail3_map (by simpa using h4) (by simpa using h5) (by simpa using h6) f

private theorem aeval_tail3_W2 {u : Fin 7 → MvPolynomial (Fin 10) L}
    {P Q R : MvPolynomial (Fin 10) L}
    (h4 : u 4 = P) (h5 : u 5 = R) (h6 : u 6 = P - Q + R) (f : MvPolynomial (Fin 3) L) :
    aeval u (rename (![4, 5, 6] : Fin 3 → Fin 7) f) =
      aeval ![P, Q, R] (aeval (![X 0, X 2, X 0 - X 1 + X 2] : Fin 3 → MvPolynomial (Fin 3) L) f) :=
  aeval_tail3_map (by simpa using h4) (by simpa using h5) (by simpa using h6) f

private theorem aeval_tail3_W3 {u : Fin 7 → MvPolynomial (Fin 10) L}
    {P Q R : MvPolynomial (Fin 10) L}
    (h4 : u 4 = Q) (h5 : u 5 = R) (h6 : u 6 = P - Q + R) (f : MvPolynomial (Fin 3) L) :
    aeval u (rename (![4, 5, 6] : Fin 3 → Fin 7) f) =
      aeval ![P, Q, R] (aeval (![X 1, X 2, X 0 - X 1 + X 2] : Fin 3 → MvPolynomial (Fin 3) L) f) :=
  aeval_tail3_map (by simpa using h4) (by simpa using h5) (by simpa using h6) f

private theorem pderiv_first_four_of_common_ratio [CharZero L]
    (W : Fin 4 → Fin 7 → MvPolynomial (Fin 10) L)
    (hdom : ∀ l : Fin 4,
      Function.Injective (aeval (W l) : MvPolynomial (Fin 7) L →ₐ[L] MvPolynomial (Fin 10) L))
    (hker : ∀ {v : Fin 4 × Fin 7 → RatFn (Fin 10) L},
      ((blockDiffMatrix W).map
        (algebraMap (MvPolynomial (Fin 10) L) (RatFn (Fin 10) L))).mulVec v = 0 →
      v (0, 0) = 0 ∧ v (0, 1) = 0 ∧ v (0, 2) = 0 ∧ v (0, 3) = 0)
    {P Q : MvPolynomial (Fin 7) L} (hP : P ≠ 0)
    (hfrac : ∀ l m : Fin 4,
      ratio (aeval (W l) Q) (aeval (W l) P) = ratio (aeval (W m) Q) (aeval (W m) P)) :
    P * pderiv 0 Q = Q * pderiv 0 P ∧
    P * pderiv 1 Q = Q * pderiv 1 P ∧
    P * pderiv 2 Q = Q * pderiv 2 P ∧
    P * pderiv 3 Q = Q * pderiv 3 P := by
  have hPW : ∀ l : Fin 4, aeval (W l) P ≠ 0 := fun l h0 ↦
    hP (hdom l (by rw [h0, map_zero]))
  set v : Fin 4 × Fin 7 → RatFn (Fin 10) L :=
    fun c ↦ pullbackDerivVec (W c.1) P Q c.2
  have hMv : ((blockDiffMatrix W).map
      (algebraMap (MvPolynomial (Fin 10) L) (RatFn (Fin 10) L))).mulVec v = 0 := by
    funext ⟨l, j⟩
    rw [blockDiffMatrix_mulVec]
    have hl := ratDeriv_aeval_ratio_chain (Q := Q) (W l.succ) (hPW l.succ) j
    have h0 := ratDeriv_aeval_ratio_chain (Q := Q) (W 0) (hPW 0) j
    have heq : ratio (aeval (W l.succ) Q) (aeval (W l.succ) P) =
        ratio (aeval (W 0) Q) (aeval (W 0) P) := hfrac l.succ 0
    have hd : ratDeriv j (ratio (aeval (W l.succ) Q) (aeval (W l.succ) P)) =
        ratDeriv j (ratio (aeval (W 0) Q) (aeval (W 0) P)) := congrArg (ratDeriv j) heq
    rw [hl, h0] at hd
    have hcomm : ∀ r : Fin 4,
        (∑ i : Fin 7, algebraMap (MvPolynomial (Fin 10) L) (RatFn (Fin 10) L)
            (pderiv j (W r i)) * v (r, i)) =
          ∑ i : Fin 7, pullbackDerivVec (W r) P Q i *
            algebraMap (MvPolynomial (Fin 10) L) (RatFn (Fin 10) L) (pderiv j (W r i)) :=
      fun r ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcomm l.succ, hcomm 0, hd, sub_self]
    rfl
  obtain ⟨hv0, hv1, hv2, hv3⟩ := hker hMv
  have hpd_of_v : ∀ i : Fin 7, v (0, i) = 0 → P * pderiv i Q = Q * pderiv i P := fun i hvi ↦ by
    change pullbackDerivVec (W 0) P Q i = 0 at hvi
    unfold pullbackDerivVec at hvi
    have hden : (algebraMap (MvPolynomial (Fin 10) L) (RatFn (Fin 10) L) (aeval (W 0) P)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hPW 0))
    have hnum : algebraMap (MvPolynomial (Fin 10) L) (RatFn (Fin 10) L)
        (aeval (W 0) (P * pderiv i Q - Q * pderiv i P)) = 0 :=
      (div_eq_zero_iff.mp hvi).resolve_right hden
    have hnum' : aeval (W 0) (P * pderiv i Q - Q * pderiv i P) = 0 :=
      (IsFractionRing.injective (MvPolynomial (Fin 10) L) (RatFn (Fin 10) L))
        (by rw [hnum, map_zero])
    exact sub_eq_zero.mp (hdom 0 (by simpa using hnum'))
  exact ⟨hpd_of_v 0 hv0, hpd_of_v 1 hv1, hpd_of_v 2 hv2, hpd_of_v 3 hv3⟩

private theorem tail3_injective : Function.Injective (![4, 5, 6] : Fin 3 → Fin 7) := by
  decide

private theorem cross_elim {R : Type*} [CommRing R] [IsDomain R]
    {p0 pl p30 p3l q0 ql q30 q3l : R} (hp0 : p0 ≠ 0) (hpl : pl ≠ 0)
    (h0 : p30 * q0 = q30 * p0) (hl : p3l * ql = q3l * pl) (hclr : ql * p0 = q0 * pl) :
    q3l * p30 = q30 * p3l := by
  have hmul : (q3l * p30 - q30 * p3l) * (p0 * pl) = 0 := by
    linear_combination -p30 * p0 * hl + p3l * pl * h0 + p3l * p30 * hclr
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hp0 hpl))

private theorem commonRatInvariantRigidFrac_of_ker_first_four [CharZero L]
    (W : Fin 4 → Fin 7 → MvPolynomial (Fin 10) L)
    (hdom : ∀ l : Fin 4,
      Function.Injective (aeval (W l) : MvPolynomial (Fin 7) L →ₐ[L] MvPolynomial (Fin 10) L))
    (hker : ∀ {v : Fin 4 × Fin 7 → RatFn (Fin 10) L},
      ((blockDiffMatrix W).map
        (algebraMap (MvPolynomial (Fin 10) L) (RatFn (Fin 10) L))).mulVec v = 0 →
      v (0, 0) = 0 ∧ v (0, 1) = 0 ∧ v (0, 2) = 0 ∧ v (0, 3) = 0)
    (h14 : W 1 4 = W 0 4) (h15 : W 1 5 = W 0 5)
    (h24 : W 2 4 = W 0 4) (h25 : W 2 5 = W 0 6) (h26 : W 2 6 = W 1 6)
    (h34 : W 3 4 = W 0 5) (h35 : W 3 5 = W 0 6) (h36 : W 3 6 = W 1 6)
    (hSeq : W 1 6 = W 0 4 - W 0 5 + W 0 6) :
    CommonRatInvariantRigidFrac (L := L) W := by
  intro P Q hP hfrac
  have hPW : ∀ l : Fin 4, aeval (W l) P ≠ 0 := fun l h0 ↦
    hP (hdom l (by rw [h0, map_zero]))
  obtain ⟨hp0, hp1, hp2, hp3⟩ := pderiv_first_four_of_common_ratio W hdom hker hP hfrac
  -- Step 2: Descend `Q / P` to `Q₃ / P₃` in `(Y₄, Y₅, Y₆)`.
  obtain ⟨P₃, Q₃, hP₃, hPQ₃⟩ := exists_rename_tail3_of_pderiv_first_four hP hp0 hp1 hp2 hp3
  -- Step 3: Pull back along `W 0..3` and use `P - Q + R - S = 0` to obtain (37.7) on `P₃, Q₃`.
  set W3 : Fin 3 → MvPolynomial (Fin 10) L := ![W 0 4, W 0 5, W 0 6]
  have hW0_tail : ∀ f : MvPolynomial (Fin 3) L,
      aeval (W 0) (rename (![4, 5, 6] : Fin 3 → Fin 7) f) = aeval W3 f := fun f ↦ by
    rw [aeval_rename]
    have hcomp : W 0 ∘ (![4, 5, 6] : Fin 3 → Fin 7) = W3 := by funext i; fin_cases i <;> rfl
    rw [hcomp]
  have hW3_inj : Function.Injective (aeval W3 : MvPolynomial (Fin 3) L →ₐ[L] MvPolynomial (Fin 10) L) := by
    intro f₁ f₂ hf
    rw [← hW0_tail, ← hW0_tail] at hf
    exact (rename_injective _ tail3_injective) (hdom 0 hf)
  have hcleared : ∀ l : Fin 4,
      aeval (W l) Q * aeval (W 0) P = aeval (W 0) Q * aeval (W l) P := fun l ↦ by
    have hfl := hfrac l 0
    have hPl' : algebraMap (MvPolynomial (Fin 10) L) (RatFn (Fin 10) L) (aeval (W l) P) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hPW l)
    have hP0' : algebraMap (MvPolynomial (Fin 10) L) (RatFn (Fin 10) L) (aeval (W 0) P) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hPW 0)
    rw [div_eq_div_iff hPl' hP0', ← map_mul, ← map_mul] at hfl
    exact IsFractionRing.injective (MvPolynomial (Fin 10) L) (RatFn (Fin 10) L) hfl
  have hP₃_eq : ∀ (l : Fin 4) (σ : Fin 3 → MvPolynomial (Fin 3) L),
      (∀ f, aeval (W l) (rename (![4, 5, 6] : Fin 3 → Fin 7) f) = aeval W3 (aeval σ f)) →
      aeval σ Q₃ * P₃ = Q₃ * aeval σ P₃ := fun l σ hσ ↦ by
    apply hW3_inj
    rw [map_mul, map_mul, ← hσ Q₃, ← hσ P₃, ← hW0_tail P₃, ← hW0_tail Q₃]
    have h0' := congrArg (aeval (W 0)) hPQ₃
    have hl' := congrArg (aeval (W l)) hPQ₃
    rw [map_mul, map_mul] at h0' hl'
    exact cross_elim (hPW 0) (hPW l) h0' hl' (hcleared l)
  -- Step 4: Apply ordered same-function cocycle rigidity `cocycle_same_function_rigid`.
  obtain ⟨c, hc⟩ := cocycle_same_function_rigid hP₃
    (hP₃_eq 1 _ (aeval_tail3_W1 h14 h15 hSeq))
    (hP₃_eq 2 _ (aeval_tail3_W2 h24 h25 (h26.trans hSeq)))
    (hP₃_eq 3 _ (aeval_tail3_W3 h34 h35 (h36.trans hSeq)))
  refine ⟨c, ?_⟩
  have hP₃' : rename (![4, 5, 6] : Fin 3 → Fin 7) P₃ ≠ 0 := fun h0 ↦
    hP₃ ((rename_injective _ tail3_injective) (by simpa using h0))
  apply mul_left_cancel₀ hP₃'
  rw [hPQ₃, hc, map_mul, rename_C]
  ring

/-- **Proposition 37.1 (exceptional `J` case)**: over any characteristic-zero field `L`, the four
ordered weighted upper maps `hessianW (-1 : L) 1 1 0` satisfy `CommonRatInvariantRigidFrac`.
Even though the four function fields share the 3-dimensional subfield `L(P, Q, R)`, the ordered
same-function condition forces any common rational invariant to be a constant in `L`. -/
theorem hessianJ_commonRatInvariantRigidFrac [CharZero L] :
    CommonRatInvariantRigidFrac (L := L) (hessianW (-1 : L) 1 1 0) :=
  commonRatInvariantRigidFrac_of_ker_first_four (hessianW (-1 : L) 1 1 0)
    hessianJ_dominant hessianJ_ker_first_four_eq_zero
    hessianW_14 hessianW_15 hessianW_24 hessianW_25 hessianW_26
    hessianW_34 hessianW_35 hessianW_36
    (by linear_combination -(hessianJ_cocycle (L := L)))

/-- Direct specialization of Theorem 38.1 (`O2ResidualWeighted.exists_eq_C_mul_of_weightedCross`)
to the exceptional `J` Hessian `K = (-1, 1; 1, 0)`. -/
theorem hessianJ_weighted_proportional [CharZero L]
    {w : Fin 7 → ℕ} {U : Fin 4 → Fin 7 → PowerSeries (MvPolynomial (Fin 10) L)}
    (hU : ∀ l, HasWeightedLead w (hessianW (-1 : L) 1 1 0 l) (U l))
    {A B : MvPolynomial (Fin 7) L} (hA : A ≠ 0) (hB : B ≠ 0)
    (hcross : ∀ l m : Fin 4, aeval (U l) A * aeval (U m) B = aeval (U m) A * aeval (U l) B) :
    ∃ c : L, c ≠ 0 ∧ B = C c * A :=
  exists_eq_C_mul_of_weightedCross hU hessianJ_dominant hessianJ_commonRatInvariantRigidFrac
    hA hB hcross

end

end IntegrableSystems.CubeType.O2ResidualInvariantJ
