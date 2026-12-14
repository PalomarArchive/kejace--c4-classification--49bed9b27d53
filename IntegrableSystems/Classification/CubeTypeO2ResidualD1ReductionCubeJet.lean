module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD1ReductionJet
public import IntegrableSystems.Classification.CubeTypeO2ResidualWeightedCube

/-!
# Actual rational cube-jet transverse-pivot bridge (Lemma 19.1 on `GoodRule`)

This module closes the actual-rational-cube-jet bridge linking a concrete `GoodRule R`
(`PolyMA R`, `Irreducible R`, `R.vars = univ`, `GenericAgree (evalP R)`) with a regular lower
level datum `(a₀, a₁, a₂)` over any field extension `L/K` (`[Field L] [Algebra K L]`), common
lower solve `a₃`, lower level gradient `G : Fin 6 → L`, and singular upper pivot at
`μ = (a₁; a₂, a₂, a₂; a₃, a₃, a₃)` to `O2ResidualDivisor.pivot_dvd_of_flat_cross` and the
transverse-pivot obstruction of `docs/conjectures/o2-rds-astra.md` §19.

Designed to be reusable by both the D1 lane (§§20–21) and the beta lane:

1. **Extension-field `DualNumber` first-jet lift (`polyJet₁L`, `locEvalL`, `locJet₁L`)**:
   Lifts evaluation and directional derivatives at any `w₀ : Fin m → L` (`aeval w₀ h ≠ 0`) to
   `Localization.Away h →+* DualNumber L`, proves the exact gradient formula
   `(polyJet₁L w₀ v P).snd = ∑ j, v j * aeval w₀ (pderiv j P)` and the exact rational quotient
   and chain rules (`locJet₁L_snd_ratLocMapHom_X`, `locJet₁L_snd_ratLocMapHom`).
2. **All-pairs cross lift (`cross_identity_away_of_dvd`)**: lifts
   `O2ResidualWeightedCube.cross_identity_away_all` from `Localization.Away (lowDen R)` to
   `Localization.Away h` for any multiple `h` of `lowDen R`.
3. **Exact upper-map derivative & Jacobian determinant at a regular lower level datum**:
   - `locEvalL_upNum_X`: at `w₀ = lowerLevel11 a₀ a₁ a₂`, every actual upper map `upNum R u / lowDen R`
     evaluates to `upperLevel7 a₁ a₂ a₃`.
   - `locJet₁L_snd_upNum_X`: in any 10-variable tangent direction `Fin.cons 0 v`, the derivative of
     `upNum R u / lowDen R` at `w₀` is literally `upperJetMap G u v`.
   - `aeval_ratJacobianDet_upNum`: `aeval w₀ (ratJacobianDet (upNum R u) (lowDen R) (Fin.succ ∘ e)) =
     (aeval w₀ (lowDen R) ^ 2) ^ 7 * (upperJetMatrix G u e).det`.
4. **Reusable rule-level transverse-pivot theorems**:
   - `false_of_goodRule_levelJet_submersive_nonprop`: takes actual `GoodRule R`, lower level jet
     hypotheses, `(upperJetMatrix G u e).det ≠ 0`, and two directions `(v₁, v₂)` witnessing
     non-proportionality of `dA_μ ∘ V_u` and `dA_μ ∘ V_w`, and proves `False`.
   - `false_of_goodRule_levelJet_submersive_private`: private-singleton specialization with
     `α₀ = aeval μ (pderiv 0 (pivot7Free R)) ≠ 0`, `upperJetMap G u v = 0`,
     `upperJetMap G w v = Pi.single 0 1`.
5. **Direct `GoodRule R → False` corollaries for §§20.1–20.4 and §21.1**:
   - `false_of_goodRule_jet20_1` (`(0, a₂, a₃; 0, 0, v)`, `a₂ v ≠ 0`, `α₀ ≠ 0`)
   - `false_of_goodRule_jet20_2` (`(0, 0, r; u, z, -z)`, `u ≠ 0`, `α₀ ≠ 0`)
   - `false_of_goodRule_jet20_3` (`(0, 0, r; 0, u, v)`, `r ≠ 0`, `u ≠ 0 ∨ v ≠ 0`, `α₀ ≠ 0`)
   - `false_of_goodRule_jet20_4` (`(0, r, 0; u, w, v)`, `r ≠ 0`, `u ≠ 0 ∨ w ≠ 0 ∨ v ≠ 0`, `α₀ ≠ 0`)
   - `false_of_goodRule_jet21_1` (`(κ, 0, 0; u, w, v)`, `u + w + v = 0`, `u ≠ 0 ∨ w ≠ 0 ∨ v ≠ 0`, `α₀ ≠ 0`)
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualD1Reduction

open Function Finset MvPolynomial DualNumber
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2ConjS2
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualDivisor
open IntegrableSystems.CubeType.O2ResidualJacobianRational
open IntegrableSystems.CubeType.O2ResidualWeightedCube

noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-! ## Section 1: Extension-field `DualNumber` first-jet lift and chain rules -/

/-- First-order jet homomorphism `K[X₁, …, Xₘ] →+* DualNumber L` at `w₀ : Fin m → L` in direction
`v : Fin m → L`, sending `X j ↦ w₀ j + (v j) ε`. -/
def polyJet₁L {m : ℕ} (w₀ v : Fin m → L) : MvPolynomial (Fin m) K →+* DualNumber L :=
  MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom L L).comp (algebraMap K L))
    (fun j => TrivSqZeroExt.inl (w₀ j) + TrivSqZeroExt.inr (v j))

@[simp]
theorem polyJet₁L_fst {m : ℕ} (w₀ v : Fin m → L) (P : MvPolynomial (Fin m) K) :
    (polyJet₁L (K := K) w₀ v P).fst = MvPolynomial.aeval w₀ P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [polyJet₁L]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, TrivSqZeroExt.fst_mul, hp]
    simp [polyJet₁L]

/-- Exact directional derivative formula for `polyJet₁L`. -/
theorem polyJet₁L_snd {m : ℕ} (w₀ v : Fin m → L) (P : MvPolynomial (Fin m) K) :
    (polyJet₁L (K := K) w₀ v P).snd = ∑ j : Fin m, v j * MvPolynomial.aeval w₀ (pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [polyJet₁L]
  | add p q hp hq =>
    simp only [map_add, TrivSqZeroExt.snd_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, TrivSqZeroExt.snd_mul, polyJet₁L_fst, hp]
    have hXj : polyJet₁L (K := K) w₀ v (X j) = TrivSqZeroExt.inl (w₀ j) + TrivSqZeroExt.inr (v j) := by
      simp [polyJet₁L]
    rw [hXj]
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
      smul_eq_mul, op_smul_eq_mul, pderiv_mul, map_add, map_mul, aeval_X]
    have hsingle : ∀ k : Fin m,
        aeval w₀ (pderiv k (X j : MvPolynomial (Fin m) K)) = if k = j then (1 : L) else 0 := fun k => by
      rw [pderiv_X]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    have hsum : ∑ k : Fin m, v k * (aeval w₀ (pderiv k p) * w₀ j +
        aeval w₀ p * aeval w₀ (pderiv k (X j : MvPolynomial (Fin m) K))) =
        (∑ k : Fin m, v k * aeval w₀ (pderiv k p)) * w₀ j + aeval w₀ p * v j := by
      simp only [hsingle, mul_ite, mul_one, mul_zero, mul_add, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => by ring
      · ring
    rw [hsum]
    ring

/-- Evaluation at `w₀ : Fin m → L` lifted to `Localization.Away h` when `aeval w₀ h ≠ 0`. -/
def locEvalL {m : ℕ} {h : MvPolynomial (Fin m) K} (w₀ : Fin m → L)
    (hh : MvPolynomial.aeval w₀ h ≠ 0) : Localization.Away h →+* L :=
  IsLocalization.Away.lift h (g := (MvPolynomial.aeval w₀).toRingHom) (IsUnit.mk0 _ hh)

@[simp]
theorem locEvalL_algebraMap {m : ℕ} {h : MvPolynomial (Fin m) K} (w₀ : Fin m → L)
    (hh : MvPolynomial.aeval w₀ h ≠ 0) (P : MvPolynomial (Fin m) K) :
    locEvalL w₀ hh (algebraMap (MvPolynomial (Fin m) K) (Localization.Away h) P) =
      MvPolynomial.aeval w₀ P :=
  IsLocalization.Away.lift_eq _ _ _

/-- First-order jet homomorphism `Localization.Away h →+* DualNumber L` at `w₀` in direction `v`
whenever `aeval w₀ h ≠ 0`. -/
def locJet₁L {m : ℕ} {h : MvPolynomial (Fin m) K} (w₀ v : Fin m → L)
    (hh : MvPolynomial.aeval w₀ h ≠ 0) : Localization.Away h →+* DualNumber L :=
  IsLocalization.Away.lift h (g := polyJet₁L (K := K) w₀ v)
    (isUnit_dualNumber_of_fst_ne_zero (by simpa [polyJet₁L_fst] using hh))

@[simp]
theorem locJet₁L_algebraMap {m : ℕ} {h : MvPolynomial (Fin m) K} (w₀ v : Fin m → L)
    (hh : MvPolynomial.aeval w₀ h ≠ 0) (P : MvPolynomial (Fin m) K) :
    locJet₁L w₀ v hh (algebraMap (MvPolynomial (Fin m) K) (Localization.Away h) P) =
      polyJet₁L (K := K) w₀ v P :=
  IsLocalization.Away.lift_eq _ _ _

@[simp]
theorem locJet₁L_fst {m : ℕ} {h : MvPolynomial (Fin m) K} (w₀ v : Fin m → L)
    (hh : MvPolynomial.aeval w₀ h ≠ 0) (x : Localization.Away h) :
    (locJet₁L w₀ v hh x).fst = locEvalL w₀ hh x := by
  have hcomp : (TrivSqZeroExt.fstHom L L L).toRingHom.comp (locJet₁L w₀ v hh) = locEvalL w₀ hh := by
    apply IsLocalization.ringHom_ext (Submonoid.powers h)
    apply RingHom.ext; intro P
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      TrivSqZeroExt.fstHom_apply, locJet₁L_algebraMap, locEvalL_algebraMap, polyJet₁L_fst]
  exact RingHom.congr_fun hcomp x

/-- Value of `ratLocMapHom N hq (X i)` under `locEvalL`. -/
theorem locEvalL_ratLocMapHom_X {n m : ℕ} (N : Fin n → MvPolynomial (Fin m) K)
    {q h : MvPolynomial (Fin m) K} (hq : q ∣ h) (w₀ : Fin m → L)
    (hh : MvPolynomial.aeval w₀ h ≠ 0) (i : Fin n) :
    locEvalL w₀ hh (ratLocMapHom N hq (X i)) = aeval w₀ (N i) / aeval w₀ q := by
  have hq_ne : aeval w₀ q ≠ 0 := by
    obtain ⟨r, hr⟩ := hq
    intro h0; apply hh; rw [hr, map_mul, h0, zero_mul]
  have hmul := congrArg (locEvalL w₀ hh) (ratLocHom_X_mul_q N hq (Localization.Away h) i)
  rw [map_mul, locEvalL_algebraMap, locEvalL_algebraMap] at hmul
  exact (eq_div_iff hq_ne).mpr hmul

/-- Evaluation of `ratLocMapHom N hq P` under `locEvalL`. -/
theorem locEvalL_ratLocMapHom {n m : ℕ} (N : Fin n → MvPolynomial (Fin m) K)
    {q h : MvPolynomial (Fin m) K} (hq : q ∣ h) (w₀ : Fin m → L)
    (hh : MvPolynomial.aeval w₀ h ≠ 0) (P : MvPolynomial (Fin n) K) :
    locEvalL w₀ hh (ratLocMapHom N hq P) =
      aeval (fun i => aeval w₀ (N i) / aeval w₀ q) P := by
  have hcomp : (locEvalL w₀ hh).comp (ratLocMapHom N hq) =
      (aeval (fun i => aeval w₀ (N i) / aeval w₀ q) : MvPolynomial (Fin n) K →ₐ[K] L).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [ratLocMapHom]
    · intro i; simpa [ratLocMapHom] using locEvalL_ratLocMapHom_X N hq w₀ hh i
  exact RingHom.congr_fun hcomp P

/-- Exact quotient rule for `(locJet₁L w₀ v hh (ratLocMapHom N hq (X i))).snd`. -/
theorem locJet₁L_snd_ratLocMapHom_X {n m : ℕ} (N : Fin n → MvPolynomial (Fin m) K)
    {q h : MvPolynomial (Fin m) K} (hq : q ∣ h) (w₀ v : Fin m → L)
    (hh : MvPolynomial.aeval w₀ h ≠ 0) (i : Fin n) :
    (locJet₁L w₀ v hh (ratLocMapHom N hq (X i))).snd * (aeval w₀ q) ^ 2 =
      (polyJet₁L (K := K) w₀ v (N i)).snd * aeval w₀ q -
        aeval w₀ (N i) * (polyJet₁L (K := K) w₀ v q).snd := by
  have hq_ne : aeval w₀ q ≠ 0 := by
    obtain ⟨r, hr⟩ := hq
    intro h0; apply hh; rw [hr, map_mul, h0, zero_mul]
  have hmul := congrArg (fun x => (locJet₁L w₀ v hh x).snd)
    (ratLocHom_X_mul_q N hq (Localization.Away h) i)
  simp only [map_mul, TrivSqZeroExt.snd_mul, locJet₁L_fst, locJet₁L_algebraMap,
    polyJet₁L_fst, smul_eq_mul, op_smul_eq_mul] at hmul
  rw [show ratLocHom N hq (Localization.Away h) (X i) = ratLocMapHom N hq (X i) from rfl,
    locEvalL_ratLocMapHom_X N hq w₀ hh i] at hmul
  have hmul' := congrArg (· * aeval w₀ q) hmul
  field_simp [hq_ne] at hmul'
  linear_combination hmul'

/-- Exact chain rule for `(locJet₁L w₀ v hh (ratLocMapHom N hq P)).snd`. -/
theorem locJet₁L_snd_ratLocMapHom {n m : ℕ} (N : Fin n → MvPolynomial (Fin m) K)
    {q h : MvPolynomial (Fin m) K} (hq : q ∣ h) (w₀ v : Fin m → L)
    (hh : MvPolynomial.aeval w₀ h ≠ 0) (P : MvPolynomial (Fin n) K) :
    (locJet₁L w₀ v hh (ratLocMapHom N hq P)).snd =
      ∑ i : Fin n,
        aeval (fun r => aeval w₀ (N r) / aeval w₀ q) (pderiv i P) *
          (locJet₁L w₀ v hh (ratLocMapHom N hq (X i))).snd := by
  let μ : Fin n → L := fun r => aeval w₀ (N r) / aeval w₀ q
  let dU : Fin n → L := fun i => (locJet₁L w₀ v hh (ratLocMapHom N hq (X i))).snd
  have hcomp : (locJet₁L w₀ v hh).comp (ratLocMapHom N hq) = polyJet₁L (K := K) μ dU := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [ratLocMapHom, polyJet₁L]
    · intro i
      simp only [RingHom.comp_apply, polyJet₁L, eval₂Hom_X']
      ext
      · simp [μ, locEvalL_ratLocMapHom_X]
      · simp [dU]
  have h1 := congrArg TrivSqZeroExt.snd (RingHom.congr_fun hcomp P)
  simp only [RingHom.comp_apply, polyJet₁L_snd] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Lemma 19.1 over any field extension `L/K`**: if `f = ratLocMapHom N q` is flat in
`Localization.Away h` (`q * ratJacobianDet N q e ∣ h`), `g` satisfies the cleared cross identity
with `f`, `aeval w₀ h ≠ 0`, and `f (pivot7Free R)` vanishes at `w₀`, then there exists `c : L`
such that `(locJet₁L w₀ v hh (g (pivot7Free R))).snd = c * (locJet₁L w₀ v hh (f (pivot7Free R))).snd`
for every direction `v : Fin m → L`. -/
theorem pivot_grad_proportional_of_flat_cross_L {m : ℕ} {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hIrr : Irreducible R) (h7 : (7 : Fin 8) ∈ R.vars)
    (N : Fin 7 → MvPolynomial (Fin m) K) (q : MvPolynomial (Fin m) K)
    (e : Fin 7 → Fin m) (he : Function.Injective e)
    {h : MvPolynomial (Fin m) K} (hdvd : q * ratJacobianDet N q e ∣ h)
    (g : MvPolynomial (Fin 7) K →+* Localization.Away h)
    (hcross :
      ratLocMapHom N (dvd_trans (dvd_mul_right q _) hdvd) (const7Free R) *
          g (pivot7Free R) =
        ratLocMapHom N (dvd_trans (dvd_mul_right q _) hdvd) (pivot7Free R) *
          g (const7Free R))
    (w₀ : Fin m → L) (hh : MvPolynomial.aeval w₀ h ≠ 0)
    (hzero : locEvalL w₀ hh (ratLocMapHom N (dvd_trans (dvd_mul_right q _) hdvd) (pivot7Free R)) = 0) :
    ∃ c : L, ∀ v : Fin m → L,
      (locJet₁L w₀ v hh (g (pivot7Free R))).snd =
        c * (locJet₁L w₀ v hh (ratLocMapHom N (dvd_trans (dvd_mul_right q _) hdvd) (pivot7Free R))).snd := by
  have hflat : (ratLocMapHom N (dvd_trans (dvd_mul_right q _) hdvd)).Flat :=
    ringHom_flat_ratLocMapHom_of_dvd N q e he hdvd
  obtain ⟨q₀, hq₀⟩ := pivot_dvd_of_flat_cross hR hIrr h7 _ g hflat hcross
  refine ⟨locEvalL w₀ hh q₀, fun v => ?_⟩
  have h1 := congrArg (fun x => (locJet₁L w₀ v hh x).snd) hq₀
  simp only [map_mul, TrivSqZeroExt.snd_mul, locJet₁L_fst, hzero, smul_eq_mul, op_smul_eq_mul,
    zero_mul, zero_add] at h1
  rw [mul_comm] at h1
  exact h1

/-! ## Section 2: All-pairs cross lift and exact upper-map derivatives at a lower level datum -/

/-- Lift `O2ResidualWeightedCube.cross_identity_away_all` from `Localization.Away (lowDen R)` to
`Localization.Away h` for any multiple `h` of `lowDen R`. -/
theorem cross_identity_away_of_dvd [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hGA : GenericAgree (evalP R)) (hq0 : lowDen R ≠ 0)
    {h : MvPolynomial (Fin 11) K} (hq : lowDen R ∣ h) (l m : Fin 4) :
    ratLocMapHom (upNum R l) hq (const7Free R) *
        ratLocMapHom (upNum R m) hq (pivot7Free R) =
      ratLocMapHom (upNum R l) hq (pivot7Free R) *
        ratLocMapHom (upNum R m) hq (const7Free R) := by
  let ι : Localization.Away (lowDen R) →+* Localization.Away h :=
    IsLocalization.Away.lift (lowDen R)
      (g := algebraMap (MvPolynomial (Fin 11) K) (Localization.Away h))
      (isUnit_away_of_dvd hq (Localization.Away h))
  have hcompat : ∀ k : Fin 4, ι.comp (ratLocMapHom (upNum R k) (dvd_refl (lowDen R))) =
      ratLocMapHom (upNum R k) hq := fun k => by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, ratLocMapHom, ratLocHom_C, ι, IsLocalization.Away.lift_eq]
    · intro i
      simp only [RingHom.comp_apply, ratLocMapHom, ratLocHom_X]
      have hmul : ι (ratLocHom (upNum R k) (dvd_refl (lowDen R)) (Localization.Away (lowDen R)) (X i)) *
          algebraMap (MvPolynomial (Fin 11) K) (Localization.Away h) (lowDen R) =
          algebraMap (MvPolynomial (Fin 11) K) (Localization.Away h) (upNum R k i) := by
        have h1 := congrArg ι (ratLocHom_X_mul_q (upNum R k) (dvd_refl (lowDen R))
          (Localization.Away (lowDen R)) i)
        simpa only [map_mul, ι, IsLocalization.Away.lift_eq] using h1
      have h2 := congrArg (· * (↑(isUnit_away_of_dvd hq (Localization.Away h)).unit⁻¹ : Localization.Away h)) hmul
      simp only [mul_assoc, IsUnit.mul_val_inv, mul_one] at h2
      simpa only [ratLocHom_X] using h2
  have hcr := congrArg ι (cross_identity_away_all hR hGA hq0 l m)
  simp only [map_mul, ← RingHom.comp_apply, hcompat] at hcr
  linear_combination -hcr

/-- Helper: `polyJet₁L` on `rename f P` equals `polyJet₁L` on `P` composed with `f`. -/
private theorem polyJet₁L_rename {n m : ℕ} (f : Fin n → Fin m) (w₀ v : Fin m → L)
    (P : MvPolynomial (Fin n) K) :
    polyJet₁L (K := K) w₀ v (rename f P) = polyJet₁L (K := K) (w₀ ∘ f) (v ∘ f) P := by
  have hcomp : (polyJet₁L (K := K) w₀ v).comp (rename f).toRingHom =
      polyJet₁L (K := K) (w₀ ∘ f) (v ∘ f) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [polyJet₁L]
    · intro i; simp [polyJet₁L]
  exact RingHom.congr_fun hcomp P

/-- At `w₀ = lowerLevel11 a₀ a₁ a₂` with lower pivot `a ≠ 0` and solve `a₃`, `lowDen R` evaluates
to `a ^ 4 ≠ 0` and every `upNum R u i / lowDen R` evaluates to `upperLevel7 a₁ a₂ a₃ i`. -/
theorem aeval_lowDen_and_upNum [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {a₀ a₁ a₂ a₃ : L}
    (_ha_ne : aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) ≠ 0)
    (hsol : aeval (lowerLevel7 a₀ a₁ a₂) (const7Free R) +
      a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) = 0) :
    let w₀ := lowerLevel11 a₀ a₁ a₂
    let a := aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R)
    (∀ ℓ : Fin 4, aeval w₀ (lowerA (evalP R) ℓ) = a ∧ aeval w₀ (lowerB (evalP R) ℓ) = -a₃ * a) ∧
    aeval w₀ (lowDen R) = a ^ 4 ∧
    (∀ (u : Fin 4) (i : Fin 7), aeval w₀ (upNum R u i) = a ^ 4 * upperLevel7 a₁ a₂ a₃ i) := by
  intro w₀ a
  have hcomp_face : ∀ ℓ : Fin 4, w₀ ∘ lowerFaceMap ℓ = lowerLevel7 a₀ a₁ a₂ := fun ℓ => by
    fin_cases ℓ <;> funext j <;> fin_cases j <;> rfl
  have hAB : ∀ ℓ : Fin 4, aeval w₀ (lowerA (evalP R) ℓ) = a ∧ aeval w₀ (lowerB (evalP R) ℓ) = -a₃ * a := fun ℓ => by
    rw [lowerA_eq_rename hR ℓ, lowerB_eq_rename hR ℓ, aeval_rename, aeval_rename, hcomp_face ℓ]
    exact ⟨rfl, by linear_combination hsol⟩
  have hq : aeval w₀ (lowDen R) = a ^ 4 := by
    simp only [lowDen, map_mul, (hAB 0).1, (hAB 1).1, (hAB 2).1, (hAB 3).1]; ring
  refine ⟨hAB, hq, fun u i => ?_⟩
  fin_cases u <;> fin_cases i <;>
    simp [upNum, hq, (hAB 0).1, (hAB 0).2, (hAB 1).1, (hAB 1).2, (hAB 2).1, (hAB 2).2,
      (hAB 3).1, (hAB 3).2, upperLevel7] <;>
    (try simp [w₀, lowerLevel11]) <;> ring

/-- Exact derivative of the actual rational upper map `upNum R u / lowDen R` at
`w₀ = lowerLevel11 a₀ a₁ a₂` in direction `Fin.cons 0 v` (`v : Fin 10 → L`) equals
`upperJetMap G u v`. -/
theorem locJet₁L_snd_upNum_X [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {a₀ a₁ a₂ a₃ : L} {G : Fin 6 → L}
    (ha_ne : aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) ≠ 0)
    (hsol : aeval (lowerLevel7 a₀ a₁ a₂) (const7Free R) +
      a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) = 0)
    (hgrad : ∀ k : Fin 6,
      aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (const7Free R)) +
        a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (pivot7Free R)) =
        -(aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) * G k))
    {h : MvPolynomial (Fin 11) K} (hq : lowDen R ∣ h)
    (hh : aeval (lowerLevel11 a₀ a₁ a₂) h ≠ 0)
    (u : Fin 4) (v : Fin 10 → L) (i : Fin 7) :
    (locJet₁L (lowerLevel11 a₀ a₁ a₂) (Fin.cons 0 v) hh (ratLocMapHom (upNum R u) hq (X i))).snd =
      upperJetMap G u v i := by
  set w₀ := lowerLevel11 a₀ a₁ a₂
  set a := aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R)
  set v11 : Fin 11 → L := Fin.cons 0 v
  obtain ⟨hAB, hq_ev, hup_ev⟩ := aeval_lowDen_and_upNum hR ha_ne hsol
  have ha4_ne : a ^ 4 ≠ 0 := pow_ne_zero 4 ha_ne
  -- Compute `(polyJet₁L w₀ v11 (lowerB ℓ)).snd + a₃ * (polyJet₁L w₀ v11 (lowerA ℓ)).snd = -a * lowerOutJet G ℓ v`
  have hdAB : ∀ ℓ : Fin 4,
      (polyJet₁L (K := K) w₀ v11 (lowerB (evalP R) ℓ)).snd +
        a₃ * (polyJet₁L (K := K) w₀ v11 (lowerA (evalP R) ℓ)).snd =
        -(a * lowerOutJet G ℓ v) := fun ℓ => by
    rw [lowerB_eq_rename hR ℓ, lowerA_eq_rename hR ℓ, polyJet₁L_rename, polyJet₁L_rename,
      polyJet₁L_snd, polyJet₁L_snd]
    have hcomp_w : w₀ ∘ lowerFaceMap ℓ = lowerLevel7 a₀ a₁ a₂ := by
      fin_cases ℓ <;> funext j <;> fin_cases j <;> rfl
    rw [hcomp_w]
    have hv0 : (v11 ∘ lowerFaceMap ℓ) 0 = 0 := by fin_cases ℓ <;> rfl
    rw [Fin.sum_univ_succ (f := fun j => (v11 ∘ lowerFaceMap ℓ) j * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv j (const7Free R))),
      Fin.sum_univ_succ (f := fun j => (v11 ∘ lowerFaceMap ℓ) j * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv j (pivot7Free R))),
      hv0, zero_mul, zero_mul, zero_add, zero_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ k : Fin 6,
        (v11 ∘ lowerFaceMap ℓ) k.succ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (const7Free R)) +
          a₃ * ((v11 ∘ lowerFaceMap ℓ) k.succ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (pivot7Free R))) =
        -(a * (G k * (v11 ∘ lowerFaceMap ℓ) k.succ)) := fun k => by
      linear_combination (v11 ∘ lowerFaceMap ℓ) k.succ * hgrad k
    simp only [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum]
    congr 1; congr 1
    fin_cases ℓ <;>
      simp [lowerOutJet, lowerFaceMap, v11, Fin.sum_univ_six] <;> rfl
  -- Use `locJet₁L_snd_ratLocMapHom_X` and divide by `(a^4)^2 ≠ 0`
  have hquot := locJet₁L_snd_ratLocMapHom_X (upNum R u) hq w₀ v11 hh i
  rw [hq_ev, hup_ev u i] at hquot
  -- Helper for the raw coordinate slots (`upNum = lowDen * X j`)
  have hraw : ∀ j : Fin 10,
      (polyJet₁L (K := K) w₀ v11 (lowDen R * X j.succ)).snd * a ^ 4 -
        a ^ 4 * w₀ j.succ * (polyJet₁L (K := K) w₀ v11 (lowDen R)).snd =
        v j * (a ^ 4) ^ 2 := fun j => by
    rw [map_mul, TrivSqZeroExt.snd_mul, polyJet₁L_fst, hq_ev]
    have hXj : polyJet₁L (K := K) w₀ v11 (X j.succ) =
        TrivSqZeroExt.inl (w₀ j.succ) + TrivSqZeroExt.inr (v j) := by
      simp [polyJet₁L, v11]
    rw [hXj]
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
      smul_eq_mul, op_smul_eq_mul]
    ring
  -- Helper for the lower-solve slots (`-B_ℓ * P3` with `aeval w₀ P3 = a^3`)
  have hsolve_slot : ∀ (ℓ₁ : Fin 4) (P3 : MvPolynomial (Fin 11) K),
      lowDen R = lowerA (evalP R) ℓ₁ * P3 →
      aeval w₀ P3 = a ^ 3 →
      (polyJet₁L (K := K) w₀ v11 (-lowerB (evalP R) ℓ₁ * P3)).snd * a ^ 4 -
        a ^ 4 * a₃ * (polyJet₁L (K := K) w₀ v11 (lowDen R)).snd =
        lowerOutJet G ℓ₁ v * (a ^ 4) ^ 2 := fun ℓ₁ P3 hfac hP3_ev => by
    rw [hfac, map_mul, map_mul, map_neg, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.fst_neg, TrivSqZeroExt.snd_neg, polyJet₁L_fst, polyJet₁L_fst, polyJet₁L_fst,
      show aeval w₀ (lowerA (evalP R) ℓ₁) = a from (hAB ℓ₁).1,
      show aeval w₀ (lowerB (evalP R) ℓ₁) = -a₃ * a from (hAB ℓ₁).2, hP3_ev]
    simp only [smul_eq_mul, op_smul_eq_mul]
    linear_combination -(a ^ 7 * hdAB ℓ₁)
  have hP3 : ∀ ℓ₂ ℓ₃ ℓ₄ : Fin 4,
      aeval w₀ (lowerA (evalP R) ℓ₂ * lowerA (evalP R) ℓ₃ * lowerA (evalP R) ℓ₄) = a ^ 3 := fun ℓ₂ ℓ₃ ℓ₄ => by
    rw [map_mul, map_mul, show aeval w₀ (lowerA (evalP R) ℓ₂) = a from (hAB ℓ₂).1,
      show aeval w₀ (lowerA (evalP R) ℓ₃) = a from (hAB ℓ₃).1,
      show aeval w₀ (lowerA (evalP R) ℓ₄) = a from (hAB ℓ₄).1]
    ring
  -- Dispatch all 4 × 7 cases
  have hmul_eq : (locJet₁L w₀ v11 hh (ratLocMapHom (upNum R u) hq (X i))).snd * (a ^ 4) ^ 2 =
      upperJetMap G u v i * (a ^ 4) ^ 2 := by
    rw [hquot]
    fin_cases u <;> fin_cases i
    · simpa [upNum, upperJetMap, upperLevel7, w₀, lowerLevel11] using hraw 0
    · simpa [upNum, upperJetMap, upperLevel7, w₀, lowerLevel11] using hraw 4
    · simpa [upNum, upperJetMap, upperLevel7, w₀, lowerLevel11] using hraw 5
    · simpa [upNum, upperJetMap, upperLevel7, w₀, lowerLevel11] using hraw 6
    · simpa [upNum, upperJetMap, upperLevel7] using hsolve_slot 0 _ (by simp [lowDen]; ring) (hP3 1 2 3)
    · simpa [upNum, upperJetMap, upperLevel7] using hsolve_slot 1 _ (by simp [lowDen]; ring) (hP3 0 2 3)
    · simpa [upNum, upperJetMap, upperLevel7] using hsolve_slot 2 _ (by simp [lowDen]; ring) (hP3 0 1 3)
    · simpa [upNum, upperJetMap, upperLevel7, w₀, lowerLevel11] using hraw 1
    · simpa [upNum, upperJetMap, upperLevel7, w₀, lowerLevel11] using hraw 4
    · simpa [upNum, upperJetMap, upperLevel7, w₀, lowerLevel11] using hraw 7
    · simpa [upNum, upperJetMap, upperLevel7, w₀, lowerLevel11] using hraw 8
    · simpa [upNum, upperJetMap, upperLevel7] using hsolve_slot 0 _ (by simp [lowDen]; ring) (hP3 1 2 3)
    · simpa [upNum, upperJetMap, upperLevel7] using hsolve_slot 1 _ (by simp [lowDen]; ring) (hP3 0 2 3)
    · simpa [upNum, upperJetMap, upperLevel7] using hsolve_slot 3 _ (by simp [lowDen]; ring) (hP3 0 1 2)
    · simpa [upNum, upperJetMap, upperLevel7, w₀, lowerLevel11] using hraw 2
    · simpa [upNum, upperJetMap, upperLevel7, w₀, lowerLevel11] using hraw 5
    · simpa [upNum, upperJetMap, upperLevel7, w₀, lowerLevel11] using hraw 7
    · simpa [upNum, upperJetMap, upperLevel7, w₀, lowerLevel11] using hraw 9
    · simpa [upNum, upperJetMap, upperLevel7] using hsolve_slot 0 _ (by simp [lowDen]; ring) (hP3 1 2 3)
    · simpa [upNum, upperJetMap, upperLevel7] using hsolve_slot 2 _ (by simp [lowDen]; ring) (hP3 0 1 3)
    · simpa [upNum, upperJetMap, upperLevel7] using hsolve_slot 3 _ (by simp [lowDen]; ring) (hP3 0 1 2)
    · simpa [upNum, upperJetMap, upperLevel7, w₀, lowerLevel11] using hraw 3
    · simpa [upNum, upperJetMap, upperLevel7, w₀, lowerLevel11] using hraw 6
    · simpa [upNum, upperJetMap, upperLevel7, w₀, lowerLevel11] using hraw 8
    · simpa [upNum, upperJetMap, upperLevel7, w₀, lowerLevel11] using hraw 9
    · simpa [upNum, upperJetMap, upperLevel7] using hsolve_slot 1 _ (by simp [lowDen]; ring) (hP3 0 2 3)
    · simpa [upNum, upperJetMap, upperLevel7] using hsolve_slot 2 _ (by simp [lowDen]; ring) (hP3 0 1 3)
    · simpa [upNum, upperJetMap, upperLevel7] using hsolve_slot 3 _ (by simp [lowDen]; ring) (hP3 0 1 2)
  exact mul_right_cancel₀ (pow_ne_zero 2 ha4_ne) hmul_eq

/-- Exact evaluation of the cleared rational Jacobian determinant
`ratJacobianDet (upNum R u) (lowDen R) (Fin.succ ∘ e)` at `w₀ = lowerLevel11 a₀ a₁ a₂`:
it equals `(a ^ 4) ^ 14 * (upperJetMatrix G u e).det`. -/
theorem aeval_ratJacobianDet_upNum [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {a₀ a₁ a₂ a₃ : L} {G : Fin 6 → L}
    (ha_ne : aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) ≠ 0)
    (hsol : aeval (lowerLevel7 a₀ a₁ a₂) (const7Free R) +
      a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) = 0)
    (hgrad : ∀ k : Fin 6,
      aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (const7Free R)) +
        a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (pivot7Free R)) =
        -(aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) * G k))
    (u : Fin 4) (e : Fin 7 → Fin 10) :
    aeval (lowerLevel11 a₀ a₁ a₂) (ratJacobianDet (upNum R u) (lowDen R) (Fin.succ ∘ e)) =
      (aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) ^ 8) ^ 7 * (upperJetMatrix G u e).det := by
  set w₀ := lowerLevel11 a₀ a₁ a₂
  set a := aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R)
  obtain ⟨_, hq_ev, _⟩ := aeval_lowDen_and_upNum hR ha_ne hsol
  have hq_ne : aeval w₀ (lowDen R) ≠ 0 := by rw [hq_ev]; exact pow_ne_zero 4 ha_ne
  -- Compare each `(i, j)` entry of the evaluated Jacobian matrix with `a^8 * upperJetMatrix G u e i j`
  have hentry : ∀ i j : Fin 7,
      aeval w₀ (lowDen R * pderiv (e j).succ (upNum R u i) -
        upNum R u i * pderiv (e j).succ (lowDen R)) =
        a ^ 8 * upperJetMatrix G u e i j := fun i j => by
    have hpd : ∀ P : MvPolynomial (Fin 11) K,
        (polyJet₁L (K := K) w₀ (Fin.cons 0 (Pi.single (e j) (1 : L))) P).snd =
          aeval w₀ (pderiv (e j).succ P) := fun P => by
      rw [polyJet₁L_snd, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ, Pi.single_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hquot := locJet₁L_snd_ratLocMapHom_X (upNum R u) (dvd_refl (lowDen R)) w₀
      (Fin.cons 0 (Pi.single (e j) (1 : L))) hq_ne i
    rw [locJet₁L_snd_upNum_X hR ha_ne hsol hgrad (dvd_refl (lowDen R)) hq_ne u _ i,
      hq_ev, hpd, hpd] at hquot
    simp only [map_sub, map_mul, upperJetMatrix, Matrix.of_apply]
    rw [show aeval w₀ (lowDen R) = a ^ 4 from hq_ev]
    linear_combination -hquot
  rw [ratJacobianDet, AlgHom.map_det]
  have hmat : ((aeval w₀).mapMatrix
      (Matrix.of fun i j : Fin 7 => lowDen R * pderiv ((Fin.succ ∘ e) j) (upNum R u i) -
        upNum R u i * pderiv ((Fin.succ ∘ e) j) (lowDen R))) =
      a ^ 8 • upperJetMatrix G u e := by
    ext i j
    simpa [Matrix.smul_apply, smul_eq_mul, Function.comp_apply] using hentry i j
  rw [hmat, Matrix.det_smul, Fintype.card_fin]

/-! ## Section 3: Reusable rule-level transverse-pivot theorems (D1 & beta lanes) -/

/-- **Actual rational cube-jet transverse-pivot obstruction (`GoodRule R → False`)**:
reusable by both the D1 lane (§§20–21) and the beta lane. Takes actual `GoodRule R`, lower level
regularity/solve/gradient hypotheses over any field extension `L/K`, upper pivot vanishing at
`μ = upperLevel7 a₁ a₂ a₃`, a proved nonzero `7 × 7` determinant `(upperJetMatrix G u e).det ≠ 0`,
and two directions `v₁, v₂ : Fin 10 → L` witnessing non-proportionality of `dA_μ ∘ V_u` and
`dA_μ ∘ V_w`, and derives `False`. -/
theorem false_of_goodRule_levelJet_submersive_nonprop
    [CharZero K] {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {a₀ a₁ a₂ a₃ : L} {G : Fin 6 → L}
    (ha_ne : aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) ≠ 0)
    (hsol : aeval (lowerLevel7 a₀ a₁ a₂) (const7Free R) +
      a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) = 0)
    (hgrad : ∀ k : Fin 6,
      aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (const7Free R)) +
        a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (pivot7Free R)) =
        -(aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) * G k))
    (hup_zero : aeval (upperLevel7 a₁ a₂ a₃) (pivot7Free R) = 0)
    (u w : Fin 4) (e : Fin 7 → Fin 10) (he : Function.Injective e)
    (hdet : (upperJetMatrix G u e).det ≠ 0)
    (v₁ v₂ : Fin 10 → L)
    (hnonprop :
      (∑ i : Fin 7, aeval (upperLevel7 a₁ a₂ a₃) (pderiv i (pivot7Free R)) * upperJetMap G u v₁ i) *
        (∑ i : Fin 7, aeval (upperLevel7 a₁ a₂ a₃) (pderiv i (pivot7Free R)) * upperJetMap G w v₂ i) ≠
      (∑ i : Fin 7, aeval (upperLevel7 a₁ a₂ a₃) (pderiv i (pivot7Free R)) * upperJetMap G u v₂ i) *
        (∑ i : Fin 7, aeval (upperLevel7 a₁ a₂ a₃) (pderiv i (pivot7Free R)) * upperJetMap G w v₁ i)) :
    False := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨hR, hIrr, hvars, hGA⟩ := hGood
  have h7 : (7 : Fin 8) ∈ R.vars := by rw [hvars]; exact Finset.mem_univ 7
  set w₀ := lowerLevel11 a₀ a₁ a₂
  set q := lowDen R
  set D := ratJacobianDet (upNum R u) q (Fin.succ ∘ e)
  set h := q * D
  obtain ⟨_, hq_ev, hup_ev⟩ := aeval_lowDen_and_upNum hR ha_ne hsol
  have hq_ne_ev : aeval w₀ q ≠ 0 := by rw [hq_ev]; exact pow_ne_zero 4 ha_ne
  have hq0 : q ≠ 0 := fun h0 => hq_ne_ev (by rw [h0, map_zero])
  have hD_ev : aeval w₀ D = (aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) ^ 8) ^ 7 *
      (upperJetMatrix G u e).det := aeval_ratJacobianDet_upNum hR ha_ne hsol hgrad u e
  have hh_ne : aeval w₀ h ≠ 0 := by
    rw [show h = q * D from rfl, map_mul, hD_ev]
    exact mul_ne_zero hq_ne_ev (mul_ne_zero (pow_ne_zero 7 (pow_ne_zero 8 ha_ne)) hdet)
  have hq_dvd : q ∣ h := dvd_mul_right q D
  have hcross := cross_identity_away_of_dvd hR hGA hq0 hq_dvd u w
  have he11 : Function.Injective (Fin.succ ∘ e) := (Fin.succ_injective _).comp he
  have hzero : locEvalL w₀ hh_ne (ratLocMapHom (upNum R u) hq_dvd (pivot7Free R)) = 0 := by
    rw [locEvalL_ratLocMapHom]
    have hvec : (fun i : Fin 7 => aeval w₀ (upNum R u i) / aeval w₀ q) = upperLevel7 a₁ a₂ a₃ := by
      funext i; rw [hup_ev u i, hq_ev, mul_div_cancel_left₀ _ (pow_ne_zero 4 ha_ne)]
    rw [hvec, hup_zero]
  obtain ⟨c, hc⟩ := pivot_grad_proportional_of_flat_cross_L hR hIrr h7
    (upNum R u) q (Fin.succ ∘ e) he11 (dvd_refl h) (ratLocMapHom (upNum R w) hq_dvd)
    hcross w₀ hh_ne hzero
  have hchain : ∀ (k : Fin 4) (v : Fin 10 → L),
      (locJet₁L w₀ (Fin.cons 0 v) hh_ne (ratLocMapHom (upNum R k) hq_dvd (pivot7Free R))).snd =
        ∑ i : Fin 7, aeval (upperLevel7 a₁ a₂ a₃) (pderiv i (pivot7Free R)) * upperJetMap G k v i := by
    intro k v
    rw [locJet₁L_snd_ratLocMapHom]
    have hvec : (fun r : Fin 7 => aeval w₀ (upNum R k r) / aeval w₀ q) = upperLevel7 a₁ a₂ a₃ := by
      funext r; rw [hup_ev k r, hq_ev, mul_div_cancel_left₀ _ (pow_ne_zero 4 ha_ne)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hvec, locJet₁L_snd_upNum_X hR ha_ne hsol hgrad hq_dvd hh_ne k v i]
  have hc1 := hc (Fin.cons 0 v₁)
  have hc2 := hc (Fin.cons 0 v₂)
  rw [hchain w v₁, hchain u v₁] at hc1
  rw [hchain w v₂, hchain u v₂] at hc2
  apply hnonprop
  rw [hc1, hc2]; ring

/-- **Private-singleton specialization of `false_of_goodRule_levelJet_submersive_nonprop`**:
when `α₀ = aeval μ (pderiv 0 (pivot7Free R)) ≠ 0`, `V_u` is submersive (`det ≠ 0`) and annihilates
`v`, while `V_w(v) = Pi.single 0 1`, any `GoodRule R` gives `False`. -/
theorem false_of_goodRule_levelJet_submersive_private
    [CharZero K] {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {a₀ a₁ a₂ a₃ : L} {G : Fin 6 → L}
    (ha_ne : aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) ≠ 0)
    (hsol : aeval (lowerLevel7 a₀ a₁ a₂) (const7Free R) +
      a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) = 0)
    (hgrad : ∀ k : Fin 6,
      aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (const7Free R)) +
        a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (pivot7Free R)) =
        -(aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) * G k))
    (hup_zero : aeval (upperLevel7 a₁ a₂ a₃) (pivot7Free R) = 0)
    (hα₀ : aeval (upperLevel7 a₁ a₂ a₃) (pderiv 0 (pivot7Free R)) ≠ 0)
    (u w : Fin 4) (e : Fin 7 → Fin 10) (he : Function.Injective e)
    (hdet : (upperJetMatrix G u e).det ≠ 0)
    (v : Fin 10 → L)
    (hu0 : upperJetMap G u v = 0)
    (hw0 : upperJetMap G w v = Pi.single 0 1) : False := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨hR, hIrr, hvars, hGA⟩ := hGood
  have h7 : (7 : Fin 8) ∈ R.vars := by rw [hvars]; exact Finset.mem_univ 7
  set w₀ := lowerLevel11 a₀ a₁ a₂
  set q := lowDen R
  set D := ratJacobianDet (upNum R u) q (Fin.succ ∘ e)
  set h := q * D
  obtain ⟨_, hq_ev, hup_ev⟩ := aeval_lowDen_and_upNum hR ha_ne hsol
  have hq_ne_ev : aeval w₀ q ≠ 0 := by rw [hq_ev]; exact pow_ne_zero 4 ha_ne
  have hq0 : q ≠ 0 := fun h0 => hq_ne_ev (by rw [h0, map_zero])
  have hD_ev : aeval w₀ D = (aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) ^ 8) ^ 7 *
      (upperJetMatrix G u e).det := aeval_ratJacobianDet_upNum hR ha_ne hsol hgrad u e
  have hh_ne : aeval w₀ h ≠ 0 := by
    rw [show h = q * D from rfl, map_mul, hD_ev]
    exact mul_ne_zero hq_ne_ev (mul_ne_zero (pow_ne_zero 7 (pow_ne_zero 8 ha_ne)) hdet)
  have hq_dvd : q ∣ h := dvd_mul_right q D
  have hcross := cross_identity_away_of_dvd hR hGA hq0 hq_dvd u w
  have he11 : Function.Injective (Fin.succ ∘ e) := (Fin.succ_injective _).comp he
  have hzero : locEvalL w₀ hh_ne (ratLocMapHom (upNum R u) hq_dvd (pivot7Free R)) = 0 := by
    rw [locEvalL_ratLocMapHom]
    have hvec : (fun i : Fin 7 => aeval w₀ (upNum R u i) / aeval w₀ q) = upperLevel7 a₁ a₂ a₃ := by
      funext i; rw [hup_ev u i, hq_ev, mul_div_cancel_left₀ _ (pow_ne_zero 4 ha_ne)]
    rw [hvec, hup_zero]
  obtain ⟨c, hc⟩ := pivot_grad_proportional_of_flat_cross_L hR hIrr h7
    (upNum R u) q (Fin.succ ∘ e) he11 (dvd_refl h) (ratLocMapHom (upNum R w) hq_dvd)
    hcross w₀ hh_ne hzero
  have hchain : ∀ k : Fin 4,
      (locJet₁L w₀ (Fin.cons 0 v) hh_ne (ratLocMapHom (upNum R k) hq_dvd (pivot7Free R))).snd =
        ∑ i : Fin 7, aeval (upperLevel7 a₁ a₂ a₃) (pderiv i (pivot7Free R)) * upperJetMap G k v i := by
    intro k
    rw [locJet₁L_snd_ratLocMapHom]
    have hvec : (fun r : Fin 7 => aeval w₀ (upNum R k r) / aeval w₀ q) = upperLevel7 a₁ a₂ a₃ := by
      funext r; rw [hup_ev k r, hq_ev, mul_div_cancel_left₀ _ (pow_ne_zero 4 ha_ne)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hvec, locJet₁L_snd_upNum_X hR ha_ne hsol hgrad hq_dvd hh_ne k v i]
  have hcv := hc (Fin.cons 0 v)
  rw [hchain w, hchain u, hu0, hw0] at hcv
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Pi.single_apply, mul_ite, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcv
  exact hα₀ hcv

/-! ## Section 4: Concrete `GoodRule R → False` exclusions for §§20.1–20.4 and §21.1 -/

/-- **Actual `GoodRule R → False` for §20.1 (`G = (0, a₂, a₃; 0, 0, v)`, `a₂ ≠ 0`, `v ≠ 0`)**:
uses `V₁` submersive (`det = v³ ≠ 0`) and `V₄` having `0` on `e₀` while `V₁(e₀) = e₀` and
`dA_μ ∘ V₄` is nonzero on `e₃` (`d`, with coefficient `α₀ + ...`) or `e₁` (`b`, with coefficient `a₂ * ...`). -/
theorem false_of_goodRule_jet20_1 [CharZero K] {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {a₀ a₁ a₂ a₃ : L} {c₂ c₃ v : L} (hc₂ : c₂ ≠ 0) (hv : v ≠ 0)
    (ha_ne : aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) ≠ 0)
    (hsol : aeval (lowerLevel7 a₀ a₁ a₂) (const7Free R) +
      a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) = 0)
    (hgrad : ∀ k : Fin 6,
      aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (const7Free R)) +
        a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (pivot7Free R)) =
        -(aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) * (![0, c₂, c₃, 0, 0, v] : Fin 6 → L) k))
    (hup_zero : aeval (upperLevel7 a₁ a₂ a₃) (pivot7Free R) = 0)
    (hα₀ : aeval (upperLevel7 a₁ a₂ a₃) (pderiv 0 (pivot7Free R)) ≠ 0) : False := by
  let G : Fin 6 → L := ![0, c₂, c₃, 0, 0, v]
  let α : Fin 7 → L := fun i => aeval (upperLevel7 a₁ a₂ a₃) (pderiv i (pivot7Free R))
  -- Choose `v₁ = e₀` (`a`, where `dA(V₁(e₀)) = α₀ ≠ 0`, `dA(V₄(e₀)) = 0`) and `v₂` where `dA(V₄(v₂)) ≠ 0`:
  -- Wait: on `e₁` (`b`), `V₄(e₁) = ![0, 0, 0, 0, c₂, 0, 0]` (`dA(V₄(e₁)) = c₂ * α 4`);
  -- on `e₂` (`c`), `V₄(e₂) = ![0, 0, 0, 0, 0, c₂, c₂]` (`dA(V₄(e₂)) = c₂ * (α 5 + α 6)`);
  -- on `e₃` (`d`), `V₄(e₃) = ![1, 0, 0, 0, c₃, c₃, c₃]` (`dA(V₄(e₃)) = α 0 + c₃ * (α 4 + α 5 + α 6)`).
  -- Since `c₂ ≠ 0`, if `α 4 = 0` and `α 5 + α 6 = 0` then `dA(V₄(e₃)) = α 0 ≠ 0`!
  have hv2 : ∃ v₂ : Fin 10 → L, (∑ i : Fin 7, α i * upperJetMap G 3 v₂ i) ≠ 0 := by
    by_cases h4 : α 4 ≠ 0
    · refine ⟨Pi.single 1 1, ?_⟩
      have hval : ∑ i : Fin 7, α i * upperJetMap G 3 (Pi.single 1 1) i = α 4 * c₂ := by
        simp [G, upperJetMap, lowerOutJet, Fin.sum_univ_seven]
      rw [hval]; exact mul_ne_zero h4 hc₂
    · push Not at h4
      by_cases h56 : α 5 + α 6 ≠ 0
      · refine ⟨Pi.single 2 1, ?_⟩
        have hval : ∑ i : Fin 7, α i * upperJetMap G 3 (Pi.single 2 1) i = (α 5 + α 6) * c₂ := by
          simp [G, upperJetMap, lowerOutJet, Fin.sum_univ_seven]; ring
        rw [hval]; exact mul_ne_zero h56 hc₂
      · push Not at h56
        refine ⟨Pi.single 3 1, ?_⟩
        have hval' : ∑ i : Fin 7, α i * upperJetMap G 3 (Pi.single 3 1) i = α 0 := by
          simp [G, upperJetMap, lowerOutJet, Fin.sum_univ_seven, h4]
          linear_combination c₃ * h56
        rw [hval']; exact hα₀
  obtain ⟨v₂, hv₂⟩ := hv2
  have h10 : ∑ i : Fin 7, α i * upperJetMap G 0 (Pi.single 0 1) i = α 0 := by
    simp [G, upperJetMap, lowerOutJet, Fin.sum_univ_seven]
  have h40 : ∑ i : Fin 7, α i * upperJetMap G 3 (Pi.single 0 1) i = 0 := by
    simp [G, upperJetMap, lowerOutJet, Fin.sum_univ_seven]
  exact false_of_goodRule_levelJet_submersive_nonprop hGood ha_ne hsol hgrad hup_zero
    0 3 ![0, 4, 5, 6, 7, 8, 9] (by decide)
    (by rw [(jet20_1_submersive c₂ c₃ v).1]; exact pow_ne_zero 3 hv)
    (Pi.single 0 1) v₂
    (by
      change (∑ i : Fin 7, α i * upperJetMap G 0 (Pi.single 0 1) i) *
          (∑ i : Fin 7, α i * upperJetMap G 3 v₂ i) ≠
        (∑ i : Fin 7, α i * upperJetMap G 0 v₂ i) *
          (∑ i : Fin 7, α i * upperJetMap G 3 (Pi.single 0 1) i)
      rw [h10, h40, mul_zero]
      exact mul_ne_zero hα₀ hv₂)

/-- **Actual `GoodRule R → False` for §20.2 (`G = (0, 0, r; u, z, -z)`, `u ≠ 0`)**. -/
theorem false_of_goodRule_jet20_2 [CharZero K] {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {a₀ a₁ a₂ a₃ : L} {r u z : L} (hu : u ≠ 0)
    (ha_ne : aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) ≠ 0)
    (hsol : aeval (lowerLevel7 a₀ a₁ a₂) (const7Free R) +
      a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) = 0)
    (hgrad : ∀ k : Fin 6,
      aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (const7Free R)) +
        a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (pivot7Free R)) =
        -(aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) * (![0, 0, r, u, z, -z] : Fin 6 → L) k))
    (hup_zero : aeval (upperLevel7 a₁ a₂ a₃) (pivot7Free R) = 0)
    (hα₀ : aeval (upperLevel7 a₁ a₂ a₃) (pderiv 0 (pivot7Free R)) ≠ 0) : False :=
  false_of_goodRule_levelJet_submersive_private hGood ha_ne hsol hgrad hup_zero hα₀
    3 0 ![3, 6, 8, 9, 4, 5, 7] (by decide)
    (by rw [(jet20_2_submersive r u z).1]; exact pow_ne_zero 3 hu)
    (Pi.single 0 1) (jet20_2_submersive r u z).2.1 (jet20_2_submersive r u z).2.2

/-- **Actual `GoodRule R → False` for §20.3 (`G = (0, 0, r; 0, u, v)`, `r ≠ 0`, `u ≠ 0 ∨ v ≠ 0`)**. -/
theorem false_of_goodRule_jet20_3 [CharZero K] {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {a₀ a₁ a₂ a₃ : L} {r u v : L} (hr : r ≠ 0) (huv : u ≠ 0 ∨ v ≠ 0)
    (ha_ne : aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) ≠ 0)
    (hsol : aeval (lowerLevel7 a₀ a₁ a₂) (const7Free R) +
      a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) = 0)
    (hgrad : ∀ k : Fin 6,
      aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (const7Free R)) +
        a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (pivot7Free R)) =
        -(aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) * (![0, 0, r, 0, u, v] : Fin 6 → L) k))
    (hup_zero : aeval (upperLevel7 a₁ a₂ a₃) (pivot7Free R) = 0)
    (hα₀ : aeval (upperLevel7 a₁ a₂ a₃) (pderiv 0 (pivot7Free R)) ≠ 0) : False := by
  by_cases hv : v ≠ 0
  · exact false_of_goodRule_levelJet_submersive_private hGood ha_ne hsol hgrad hup_zero hα₀
      1 0 ![1, 4, 7, 8, 2, 3, 9] (by decide)
      (by rw [(jet20_3_submersive r u v).1]; exact mul_ne_zero (pow_ne_zero 2 hr) hv)
      (Pi.single 0 1) (jet20_3_submersive r u v).2.2.1 (jet20_3_submersive r u v).2.2.2
  · push Not at hv; subst hv
    have hu : u ≠ 0 := huv.resolve_right (not_not.mpr rfl)
    exact false_of_goodRule_levelJet_submersive_private hGood ha_ne hsol hgrad hup_zero hα₀
      1 0 ![1, 4, 7, 8, 2, 6, 3] (by decide)
      (by rw [(jet20_3_submersive r u 0).2.1]; exact mul_ne_zero (pow_ne_zero 2 hr) hu)
      (Pi.single 0 1) (jet20_3_submersive r u 0).2.2.1 (jet20_3_submersive r u 0).2.2.2

/-- **Actual `GoodRule R → False` for §20.4 & §21.1 (`G = (0, r, 0; u, w, v)`, `r ≠ 0`, `u ≠ 0 ∨ w ≠ 0 ∨ v ≠ 0`)**. -/
theorem false_of_goodRule_jet20_4 [CharZero K] {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {a₀ a₁ a₂ a₃ : L} {r u w v : L} (hr : r ≠ 0) (huwv : u ≠ 0 ∨ w ≠ 0 ∨ v ≠ 0)
    (ha_ne : aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) ≠ 0)
    (hsol : aeval (lowerLevel7 a₀ a₁ a₂) (const7Free R) +
      a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) = 0)
    (hgrad : ∀ k : Fin 6,
      aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (const7Free R)) +
        a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (pivot7Free R)) =
        -(aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) * (![0, r, 0, u, w, v] : Fin 6 → L) k))
    (hup_zero : aeval (upperLevel7 a₁ a₂ a₃) (pivot7Free R) = 0)
    (hα₀ : aeval (upperLevel7 a₁ a₂ a₃) (pderiv 0 (pivot7Free R)) ≠ 0) : False := by
  by_cases hv : v ≠ 0
  · exact false_of_goodRule_levelJet_submersive_private hGood ha_ne hsol hgrad hup_zero hα₀
      0 3 ![0, 4, 5, 6, 7, 8, 2] (by decide)
      (by rw [(jet20_4_submersive r u w v).1]; exact mul_ne_zero (pow_ne_zero 2 hv) hr)
      (Pi.single 3 1) (jet20_4_submersive r u w v).2.2.2.1 (jet20_4_submersive r u w v).2.2.2.2.1
  · push Not at hv; subst hv
    by_cases hu : u ≠ 0
    · exact false_of_goodRule_levelJet_submersive_private hGood ha_ne hsol hgrad hup_zero hα₀
        3 0 ![3, 6, 8, 9, 4, 5, 7] (by decide)
        (by rw [(jet20_4_submersive r u w 0).2.1]; exact pow_ne_zero 3 hu)
        (Pi.single 0 1) (jet20_4_submersive r u w 0).2.2.2.2.2.1 (jet20_4_submersive r u w 0).2.2.2.2.2.2.2
    · push Not at hu; subst hu
      have hw : w ≠ 0 := (huwv.resolve_left (not_not.mpr rfl)).resolve_right (not_not.mpr rfl)
      exact false_of_goodRule_levelJet_submersive_private hGood ha_ne hsol hgrad hup_zero hα₀
        1 0 ![1, 4, 7, 8, 5, 6, 2] (by decide)
        (by rw [(jet20_4_submersive r 0 w 0).2.2.1]; exact mul_ne_zero (pow_ne_zero 2 hw) hr)
        (Pi.single 0 1) (jet20_4_submersive r 0 w 0).2.2.2.2.2.2.1 (jet20_4_submersive r 0 w 0).2.2.2.2.2.2.2

/-- **Actual `GoodRule R → False` for §21.1 (`G = (κ, 0, 0; u, w, v)`, `u + w + v = 0`, `u ≠ 0 ∨ w ≠ 0 ∨ v ≠ 0`)**. -/
theorem false_of_goodRule_jet21_1 [CharZero K] {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {a₀ a₁ a₂ a₃ : L} {κ u w v : L} (hsum : u + w + v = 0) (huwv : u ≠ 0 ∨ w ≠ 0 ∨ v ≠ 0)
    (ha_ne : aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) ≠ 0)
    (hsol : aeval (lowerLevel7 a₀ a₁ a₂) (const7Free R) +
      a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) = 0)
    (hgrad : ∀ k : Fin 6,
      aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (const7Free R)) +
        a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (pivot7Free R)) =
        -(aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) * (![κ, 0, 0, u, w, v] : Fin 6 → L) k))
    (hup_zero : aeval (upperLevel7 a₁ a₂ a₃) (pivot7Free R) = 0)
    (hα₀ : aeval (upperLevel7 a₁ a₂ a₃) (pderiv 0 (pivot7Free R)) ≠ 0) : False := by
  by_cases hu : u ≠ 0
  · exact false_of_goodRule_levelJet_submersive_private hGood ha_ne hsol hgrad hup_zero hα₀
      3 2 ![3, 6, 8, 9, 4, 5, 7] (by decide)
      (by rw [(jet21_1_submersive κ u w v).1]; exact pow_ne_zero 3 hu)
      (Pi.single 2 1) (jet21_1_submersive κ u w v).2.2.1 (jet21_1_submersive κ u w v).2.2.2.2
  · push Not at hu; subst hu
    have hv : v ≠ 0 := by
      intro hv0; subst hv0
      have hw0 : w = 0 := by linear_combination hsum
      rcases huwv with h | h | h
      · exact h rfl
      · exact h hw0
      · exact h rfl
    exact false_of_goodRule_levelJet_submersive_private hGood ha_ne hsol hgrad hup_zero hα₀
      0 2 ![0, 4, 5, 6, 7, 8, 9] (by decide)
      (by rw [(jet21_1_submersive κ 0 w v).2.1]; exact pow_ne_zero 3 hv)
      (Pi.single 2 1) (jet21_1_submersive κ 0 w v).2.2.2.1 (jet21_1_submersive κ 0 w v).2.2.2.2

end

end IntegrableSystems.CubeType.O2ResidualD1Reduction
