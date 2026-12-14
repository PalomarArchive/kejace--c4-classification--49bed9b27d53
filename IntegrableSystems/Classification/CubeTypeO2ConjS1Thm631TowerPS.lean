module

public import IntegrableSystems.Classification.CubeTypeO2ConjS2FamilyEval
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Tools for the tower step of Theorem 63.1: families over a domain, first-order expansions

Jet tower `docs/conjectures/o2-jet-tower.md` §§56, 63 (Theorem 63.1, `WSlotTower`).

* `family_cross_dom`: the cleared agreement of two upper tops (`family_cross` of
  `CubeTypeO2ConjS2FamilyEval`) over a commutative domain `B`, when every lower cube has a given
  root `y ℓ` (`loB = −y·loA`) and a nonzero slope. No division is used, so `B` can be a power
  series ring.
* `aeval_ps_first`: the first-order expansion of a polynomial at a power-series point
  `p + X·u`: `f(p + Xu) = f(p) + X·(Σ_k ∂_k f(p)·u_k(0) + X·g)`.

Not claimed: any statement of Theorem 63.1.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2ConjSInfra

noncomputable section

variable {K : Type*} [Field K]

section Dom

variable {B : Type*} [CommRing B] [Algebra K B]

/-- Lower cube `ℓ` at the data `z` (in a ring), top value `t`. -/
def loPtR (z : Fin 11 → B) (ℓ : Fin 4) (t : B) : Fin 8 → B :=
  ![z (loIdx ℓ 0), z (loIdx ℓ 1), z (loIdx ℓ 2), z (loIdx ℓ 3), z (loIdx ℓ 4), z (loIdx ℓ 5),
    z (loIdx ℓ 6), t]

/-- Constant term of lower cube `ℓ`. -/
def loBR (P : MvPolynomial (Fin 8) K) (z : Fin 11 → B) (ℓ : Fin 4) : B := aeval (loPtR z ℓ 0) P

/-- Slope of lower cube `ℓ`. -/
def loAR (P : MvPolynomial (Fin 8) K) (z : Fin 11 → B) (ℓ : Fin 4) : B :=
  aeval (loPtR z ℓ 1) P - loBR P z ℓ

/-- Upper cube `i` with the lower values `y` and top `t`. -/
def upPtY (z : Fin 11 → B) (y : Fin 4 → B) (i : Fin 4) (t : B) : Fin 8 → B :=
  ![z (upIdx i 0), z (upIdx i 1), z (upIdx i 2), z (upIdx i 3), y (upperLow i 0),
    y (upperLow i 1), y (upperLow i 2), t]

theorem aeval_lowerVec_R (z : Fin 11 → B) (c : MvPolynomial (Fin 11) K) (ℓ : Fin 4) :
    (fun j ↦ aeval z (lowerVec c ℓ j)) = loPtR z ℓ (aeval z c) := by
  funext j; fin_cases ℓ <;> fin_cases j <;> simp [lowerVec, loPtR, loIdx]

theorem aeval_lowerB_R [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (z : Fin 11 → B) (ℓ : Fin 4) : aeval z (lowerB (evalP P) ℓ) = loBR P z ℓ := by
  rw [lowerB, map_homog_alg, aeval_lowerVec_R, map_zero]
  simp only [Pi.one_apply, map_one]
  rw [show (fun _ : Fin 8 ↦ (1 : B)) = 1 from rfl, ← aeval_eq_homog hP]
  rfl

theorem aeval_lowerA_R [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (z : Fin 11 → B) (ℓ : Fin 4) : aeval z (lowerA (evalP P) ℓ) = loAR P z ℓ := by
  rw [lowerA, map_sub, aeval_lowerB_R hP, map_homog_alg, aeval_lowerVec_R, map_one]
  simp only [Pi.one_apply, map_one]
  rw [show (fun _ : Fin 8 ↦ (1 : B)) = 1 from rfl, ← aeval_eq_homog hP]
  rfl

/-- Numerators of upper cube `i`, before the last slot. -/
def upNvR (P : MvPolynomial (Fin 8) K) (z : Fin 11 → B) (i : Fin 4) : Fin 8 → B :=
  ![z (upIdx i 0), z (upIdx i 1), z (upIdx i 2), z (upIdx i 3), -loBR P z (upperLow i 0),
    -loBR P z (upperLow i 1), -loBR P z (upperLow i 2), 0]

/-- Denominators of upper cube `i`, before the last slot. -/
def upDvR (P : MvPolynomial (Fin 8) K) (z : Fin 11 → B) (i : Fin 4) : Fin 8 → B :=
  ![1, 1, 1, 1, loAR P z (upperLow i 0), loAR P z (upperLow i 1), loAR P z (upperLow i 2), 0]

theorem aeval_upperN_R [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (z : Fin 11 → B) (c : MvPolynomial (Fin 11) K) (i : Fin 4) :
    (fun j ↦ aeval z (upperN (evalP P) c i j)) = update (upNvR P z i) 7 (aeval z c) := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [upperN, upNvR, upIdx, upperLow, aeval_lowerB_R hP, update]

theorem aeval_upperD_R [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (z : Fin 11 → B) (c : MvPolynomial (Fin 11) K) (i : Fin 4) :
    (fun j ↦ aeval z (upperD (evalP P) c i j)) = update (upDvR P z i) 7 (aeval z c) := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [upperD, upDvR, upperLow, aeval_lowerA_R hP, update]

theorem homog_update_eq_aeval_R [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (n d v : Fin 8 → B) (hn : ∀ j, j ≠ 7 → n j = d j * v j) (t : B) :
    homog (evalP P) (update n 7 t) (update d 7 1) =
      (∏ j, update d 7 1 j) * aeval (update v 7 t) P := by
  have e1 : (update n 7 t) = fun j ↦ update d 7 1 j * update v 7 t j := by
    funext j
    by_cases hj : j = 7
    · subst hj; simp
    · simp [update_of_ne hj, hn j hj]
  have hm := homog_mul (evalP P) (update d 7 1) (update v 7 t) (1 : Fin 8 → B)
  simp only [Pi.one_apply, mul_one] at hm
  rw [e1, hm, aeval_eq_homog hP]

theorem upNvR_eq {P : MvPolynomial (Fin 8) K} {z : Fin 11 → B} {y : Fin 4 → B}
    (hy : ∀ ℓ, loBR P z ℓ = -(y ℓ * loAR P z ℓ)) (i : Fin 4) :
    ∀ j, j ≠ 7 → upNvR P z i j = upDvR P z i j * upPtY z y i 0 j := by
  intro j hj
  fin_cases j <;> simp [upNvR, upDvR, upPtY, hy, mul_comm]

theorem upPtY_update (z : Fin 11 → B) (y : Fin 4 → B) (i : Fin 4) (t : B) :
    update (upPtY z y i 0) 7 t = upPtY z y i t := by
  funext j; fin_cases j <;> simp [upPtY, update]

/-- **The cleared agreement over a domain**, with prescribed lower roots. -/
theorem family_cross_dom [IsDomain B] [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hG : GenericAgree (evalP P)) {z : Fin 11 → B} {y : Fin 4 → B}
    (hy : ∀ ℓ, loBR P z ℓ = -(y ℓ * loAR P z ℓ)) (hA : ∀ ℓ, loAR P z ℓ ≠ 0) (i j : Fin 4) :
    aeval (upPtY z y i 0) P * (aeval (upPtY z y j 1) P - aeval (upPtY z y j 0) P) =
      aeval (upPtY z y j 0) P * (aeval (upPtY z y i 1) P - aeval (upPtY z y i 0) P) := by
  have hB : ∀ m, aeval z (upperB (evalP P) m) =
      (∏ k, update (upDvR P z m) 7 1 k) * aeval (upPtY z y m 0) P := fun m ↦ by
    rw [upperB, map_homog_alg, aeval_upperN_R hP, aeval_upperD_R hP, map_zero, map_one,
      homog_update_eq_aeval_R hP _ _ _ (upNvR_eq hy m), upPtY_update]
  have hAm : ∀ m, aeval z (upperA (evalP P) m) =
      (∏ k, update (upDvR P z m) 7 1 k) *
        (aeval (upPtY z y m 1) P - aeval (upPtY z y m 0) P) := fun m ↦ by
    rw [upperA, map_homog_alg, aeval_upperN_R hP, aeval_upperD_R hP, map_zero, map_one,
      homog_update_seven, homog_update_eq_aeval_R hP _ _ _ (upNvR_eq hy m),
      homog_update_eq_aeval_R hP _ _ _ (upNvR_eq hy m), upPtY_update, upPtY_update]
    ring
  have hd : ∀ m, (∏ k, update (upDvR P z m) 7 1 k) ≠ 0 := fun m ↦ by
    rw [Finset.prod_ne_zero_iff]
    intro k _
    fin_cases k <;> simp [update, upDvR, hA]
  have h := aeval_crossPoly_eq_zero hP hG z i j
  rw [crossPoly, map_sub, map_mul, map_mul, hB, hB, hAm, hAm] at h
  have h2 : (∏ k, update (upDvR P z i) 7 1 k) * (∏ k, update (upDvR P z j) 7 1 k) *
      (aeval (upPtY z y i 0) P * (aeval (upPtY z y j 1) P - aeval (upPtY z y j 0) P) -
        aeval (upPtY z y j 0) P * (aeval (upPtY z y i 1) P - aeval (upPtY z y i 0) P)) = 0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero (hd i) (hd j)))

end Dom

section PS

local notation "PC" => (PowerSeries.C : K →+* PowerSeries K)
local notation "PX" => (PowerSeries.X : PowerSeries K)
local notation "PCC" => (PowerSeries.constantCoeff : PowerSeries K →+* K)

/-- **First-order expansion at a power-series point.** -/
theorem aeval_ps_first {σ : Type*} [Fintype σ] [DecidableEq σ] (f : MvPolynomial σ K)
    (p : σ → K) (u : σ → PowerSeries K) :
    ∃ g : PowerSeries K, aeval (fun k ↦ PC (p k) + PX * u k) f =
      PC (eval p f) + PX * (PC (∑ k, eval p (pderiv k f) * PCC (u k)) + PX * g) := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp [PowerSeries.algebraMap_eq]⟩
  | add f g hf hg =>
    obtain ⟨g1, h1⟩ := hf
    obtain ⟨g2, h2⟩ := hg
    refine ⟨g1 + g2, ?_⟩
    simp only [map_add, h1, h2, Finset.sum_add_distrib, add_mul]
    ring
  | mul_X f i hf =>
    obtain ⟨g1, h1⟩ := hf
    set u' : PowerSeries K := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (u i) with hu'
    have hu : u i = PC (PCC (u i)) + PX * u' := by
      have := PowerSeries.eq_shift_mul_X_add_const (u i)
      rw [hu']; linear_combination this
    set c := ∑ k, eval p (pderiv k f) * PCC (u k) with hc
    refine ⟨PC (eval p f) * u' + g1 * PC (p i) + PC c * u i + PX * g1 * u i, ?_⟩
    have hsum : ∑ k, eval p (pderiv k (f * MvPolynomial.X i)) * PCC (u k) =
        p i * c + eval p f * PCC (u i) := by
      have e : ∀ k, eval p (pderiv k (f * MvPolynomial.X i)) * PCC (u k) =
          p i * (eval p (pderiv k f) * PCC (u k)) +
            (if i = k then eval p f * PCC (u k) else 0) := fun k ↦ by
        simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X,
          Pi.single_apply]
        split_ifs <;> simp <;> ring
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hc, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    rw [map_mul, aeval_X, h1, hsum, map_mul, eval_X]
    simp only [map_add, map_mul]
    linear_combination (PX * PC (eval p f)) * hu

end PS

end

end IntegrableSystems.CubeType.O2ConjS1
