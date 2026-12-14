/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotBinomial

/-!
# Pulling back the binomial coordinate ratio

The multiplicative closing relation `X_i D_i = c X_j D_j` acquires one
numerator and one denominator factor in each coordinate under a common
Mobius map. This supplies the original-frame E2 certificate for a binomial
frame, as required in dossier §10.6.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.SplitDetCoordinateMobius

open Function Finset MvPolynomial O2Direct SplitDetMobius

noncomputable section

variable {K : Type*} [Field K]

/-- Polynomial numerator of a Mobius map in a selected coordinate. -/
def numPoly {σ : Type*} (g : K × K × K × K) (i : σ) : MvPolynomial σ K :=
  C g.1 * X i + C g.2.1

/-- Invertibility excludes a zero numerator polynomial. -/
theorem numPoly_ne_zero {σ : Type*} {g : K × K × K × K} (hg : gdet g ≠ 0) (i : σ) :
    numPoly g i ≠ 0 := by
  classical
  intro hz
  have hp : g.1 = 0 := by
    have h := congrArg (pderiv i) hz
    simpa [numPoly, pderiv_C_mul] using h
  have hq : g.2.1 = 0 := by simpa [numPoly, hp] using hz
  exact hg (by simp [gdet, hp, hq])

variable {F : Type*} [Field F] [Algebra K F]

/-- Weighted determinant covariance, using the full product of coordinate denominators. -/
theorem weighted_covariance [Infinite F] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (g : K × K × K × K) {j : Fin 8} (hj : j ≠ 7)
    (x : Fin 8 → F) (hden : ∀ k, den g (x k) ≠ 0) :
    aeval x (splitDet (cubePull P (fun _ ↦ g)) j) * den g (x j)^2 * den g (x 7)^2 =
      algebraMap K F (gdet g)^2 * (∏ k, den g (x k))^2 *
        aeval (fun k ↦ val g (x k)) (splitDet P j) := by
  rw [aeval_splitDet_cubePull hMA g hj x hden, prod_den_erase g x hj]
  ring

private theorem weighted_ratio {a b u v H L M N x y c : F}
    (hL : L ≠ 0) (hM : M ≠ 0) (hN : N ≠ 0)
    (ha : a * L^2 * N^2 = H * u) (hb : b * M^2 * N^2 = H * v)
    (hc : u * (x / L) = c * v * (y / M)) : a * L * x = c * b * M * y := by
  have hcross : u * x * M = c * v * y * L := by
    field_simp at hc
    linear_combination hc
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hL hM) (pow_ne_zero 2 hN))
  linear_combination x * M * ha - c * y * L * hb + H * hcross

/-- A coordinate-weighted split-determinant relation transforms with linear numerator-denominator pairs. -/
theorem aeval_coordinate_ratio [Infinite F] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (g : K × K × K × K) {i j : Fin 8} (hi : i ≠ 7) (hj : j ≠ 7)
    {c : K} (hc : splitDet P i * X i = C c * splitDet P j * X j)
    (x : Fin 8 → F) (hden : ∀ k, den g (x k) ≠ 0) :
    aeval x (splitDet (cubePull P (fun _ ↦ g)) i) * den g (x i) *
      aeval x (numPoly g i) = algebraMap K F c *
        aeval x (splitDet (cubePull P (fun _ ↦ g)) j) * den g (x j) * aeval x (numPoly g j) := by
  have h := congrArg (aeval (fun k ↦ val g (x k))) hc
  simp only [map_mul, aeval_X, aeval_C] at h
  have hm : ∀ k, val g (x k) = aeval x (numPoly g k) / den g (x k) := by
    intro k
    simp only [SplitDetMobius.val, numPoly, map_add, map_mul, aeval_C, aeval_X]
  rw [hm i, hm j] at h
  exact weighted_ratio (hden i) (hden j) (hden 7)
    (weighted_covariance hMA g hi x hden) (weighted_covariance hMA g hj x hden) h

/-- The coordinate-ratio covariance law as an identity of polynomials. -/
theorem coordinate_ratio [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {i j : Fin 8} (hi : i ≠ 7) (hj : j ≠ 7)
    {c : K} (hc : splitDet P i * X i = C c * splitDet P j * X j) :
    splitDet (cubePull P (fun _ ↦ g)) i * denPoly g i * numPoly g i =
      C c * splitDet (cubePull P (fun _ ↦ g)) j * denPoly g j * numPoly g j := by
  let : Infinite (RatF (Fin 8) K) := Infinite.of_injective
    (algebraMap K (RatF (Fin 8) K)) (algebraMap K (RatF (Fin 8) K)).injective
  have hden : ∀ k : Fin 8, den g (toRat (X k)) ≠ 0 := fun k ↦ by
    rw [← toRat_denPoly]
    exact toRat_ne_zero_iff.mpr (denPoly_ne_zero hg k)
  have h := aeval_coordinate_ratio hMA g hi hj hc (fun k ↦ toRat (X k)) hden
  have heval (Q : MvPolynomial (Fin 8) K) : aeval (fun k ↦ toRat (X k)) Q = toRat Q := by
    simpa only [rename_id, AlgHom.id_apply, id_eq] using (toRat_rename id Q).symm
  simp only [heval, ← toRat_denPoly] at h
  apply toRat_injective
  simp only [map_mul]
  exact h

/-- A coordinate ratio in a common frame gives an explicit original-frame E2 certificate. -/
theorem escapeE2_of_coordinate_ratio_pull [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) {g : K × K × K × K} (hg : gdet g ≠ 0) {c : K}
    (hc : splitDet (cubePull P (fun _ ↦ g)) 2 * X 2 =
      C c * splitDet (cubePull P (fun _ ↦ g)) 4 * X 4) : EscapeE2_12_24 P := by
  have hginv : gdet (gadj g) ≠ 0 := by rwa [gdet_gadj]
  have hr := coordinate_ratio (polyMA_cubePull P (fun _ ↦ g)) hginv
    (by decide : (2 : Fin 8) ≠ 7) (by decide : (4 : Fin 8) ≠ 7) hc
  have hpull : cubePull (cubePull P (fun _ ↦ g)) (fun _ ↦ gadj g) = C (gdet g ^ 8) * P := by
    rw [cubePull_cubePull hMA]
    simp only [gmul_gadj]
    rw [cubePull_scalar_all hMA]
    simp
  rw [hpull, splitDet_C_mul, splitDet_C_mul] at hr
  have hscale : (C ((gdet g ^ 8)^2) : MvPolynomial (Fin 8) K) ≠ 0 :=
    C_ne_zero.mpr (pow_ne_zero 2 (pow_ne_zero 8 hg))
  have hrel : splitDet P 2 * denPoly (gadj g) 2 * numPoly (gadj g) 2 =
      C c * splitDet P 4 * denPoly (gadj g) 4 * numPoly (gadj g) 4 := by
    apply mul_left_cancel₀ hscale
    linear_combination hr
  refine ⟨C c * denPoly (gadj g) (3 : Fin 4) * numPoly (gadj g) (3 : Fin 4),
    denPoly (gadj g) (2 : Fin 4) * numPoly (gadj g) (2 : Fin 4),
    mul_ne_zero (denPoly_ne_zero hginv 2) (numPoly_ne_zero hginv 2), ?_⟩
  simpa [denPoly, numPoly, face12LoMap, map_mul, mul_assoc, mul_left_comm] using hrel

/-- Any supplied complementary-binomial common frame has E2 in the original frame. -/
theorem escapeE2_of_binomial_frame [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) {g : K × K × K × K} (hg : gdet g ≠ 0)
    {a b : K} {S : Finset (Fin 8)}
    (hform : cubePull P (fun _ ↦ g) = OneSlotBinomial.rule a b S) : EscapeE2_12_24 P := by
  apply escapeE2_of_coordinate_ratio_pull hMA hg
  rw [hform]
  exact OneSlotBinomial.coordinate_ratio a b S (by decide) (by decide)

end

end IntegrableSystems.CubeType.O2DirectPhase3.SplitDetCoordinateMobius
