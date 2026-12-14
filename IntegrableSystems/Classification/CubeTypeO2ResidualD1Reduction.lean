module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD1Reduction13
public import IntegrableSystems.Classification.CubeTypeO2ResidualFrame
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Upstream D1 reduction for O2 `(R-ds)` (`docs/conjectures/o2-rds-astra.md` §§19–21, 23–28.1)

This module connects the D1 alternative returned by `O2ResidualFactors.doubly_singular_shapes_of_frame`
and `O2ResidualFrame.exists_normal_frame_shapes_of_RReg` to the unconditionally proved normal-form
algebra and global exclusion theorems in `CubeTypeO2ResidualD1Reduction13`:

1. **Unconditional binary-exit Möbius normalization (`exists_affine_binary_exit_of_d1_binary`)**:
   Over an algebraically closed characteristic-zero field `K`, for any binary D1 rule (`c₀.degreeOf 1 = 0`,
   `c₀.degreeOf 0 = 1`, `c₀.degreeOf 2 = 1`, `Associated S₀ c₀`), conjugating a fixed point of the
   Möbius exit `c₀(p, y) = 0` to `∞` via an explicit invertible common Möbius map `g` produces
   `R' = cubePull R (fun _ ↦ g)` preserving `GoodRule`, `SplitLevel`, `levelPoly R' ≠ 0`,
   `¬ LevelDatumReg R'`, `¬ LevelDatumReg (revPoly R')`, and `IrrClass R' → IrrClass R`, with an
   affine binary exit `(X 3 - C κ * X 1 - C c) ∣ levelPoly R'` and
   `(X 2 - C κ * X 0 - C c) ∣ levelPoly R'` (`κ ≠ 0`).

2. **Explicit named remaining GA-to-normal-form bridge `Prop`s** (not silently assumed or claimed
   discharged; paper-only dependencies from `o2-rds-astra.md` §§19–25 and `o2-jet-tower.md`):
   - `D1NonbinaryExitExcluded`: §20 exclusion of nonbinary D1 exits (`c₀.degreeOf 1 ∈ {1, 2}`,
     relying on Lemma 19.1 + Theorem 127.2 exact-CAS first-order classification).
   - `D1BinaryAffineToAlternatingJet`: §§21, 23–25 reduction of an affine-binary D1 `GoodRule`
     with nonregular level data in both orientations to `AlternatingD1AlignedJet (alignEquiv hκ c R)`
     (relying on Theorem 99.5 + Lemma 19.1 + higher-jet reductions).

3. **Assembly theorems**:
   - `d1_binary_shape_false_of_jet_bridge`: closes the binary D1 alternative from
     `D1BinaryAffineToAlternatingJet` via `exists_affine_binary_exit_of_d1_binary` and the
     unconditionally proved `alternating_d1_jet_false`.
   - `d1_shape_false_of_bridges`: closes the full D1 alternative returned by
     `doubly_singular_shapes_of_frame` / `exists_normal_frame_shapes_of_RReg`.
   - `exists_normal_frame_d2_shapes_of_RReg_and_bridges`: eliminates the D1 branch from
     `exists_normal_frame_shapes_of_RReg`, leaving only `(D2)-proportional` and
     `(D2)-non-proportional`.

Not claimed: `D1NonbinaryExitExcluded`, `D1BinaryAffineToAlternatingJet`, `(D2)`, `(R-reg)`,
`conjS`, or Case Σ.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualD1Reduction

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2Thm5Statement
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ResidualFactors
open IntegrableSystems.CubeType.O2ResidualFrame
open IntegrableSystems.CubeType.O2ConjS
open IntegrableSystems.CubeType.O2ConjS2
open IntegrableSystems.CubeType.O2ConjSInfra
open IntegrableSystems.CubeType.CornerReversal

noncomputable section

variable {K : Type*} [Field K]

/-! ## Section 1: Unconditional binary-exit Möbius normalization -/

/-- A polynomial `P : MvPolynomial (Fin 3) K` with `P.degreeOf 0 ≤ 1`, `P.degreeOf 1 = 0`,
`P.degreeOf 2 ≤ 1` has the exact bilinear form `a * X 0 * X 2 + b * X 0 + d * X 2 + e`. -/
private theorem bilinear_form_of_deg012 {P : MvPolynomial (Fin 3) K}
    (hd0 : P.degreeOf 0 ≤ 1) (hd1 : P.degreeOf 1 = 0) (hd2 : P.degreeOf 2 ≤ 1) :
    ∃ a b d e : K, P = C a * X 0 * X 2 + C b * X 0 + C d * X 2 + C e := by
  let e0 : Fin 3 →₀ ℕ := Finsupp.single 0 1
  let e2 : Fin 3 →₀ ℕ := Finsupp.single 2 1
  refine ⟨P.coeff (e0 + e2), P.coeff e0, P.coeff e2, P.coeff 0, ?_⟩
  have hrhs : C (P.coeff (e0 + e2)) * X 0 * X 2 + C (P.coeff e0) * X 0 +
      C (P.coeff e2) * X 2 + C (P.coeff 0) =
      monomial (e0 + e2) (P.coeff (e0 + e2)) + monomial e0 (P.coeff e0) +
      monomial e2 (P.coeff e2) + monomial 0 (P.coeff 0) := by
    simp only [e0, e2, C_mul_X_eq_monomial]
    rw [C_apply, show (X 2 : MvPolynomial (Fin 3) K) = monomial (Finsupp.single 2 1) 1 from rfl,
      monomial_mul_monomial, mul_one]
  rw [hrhs]
  ext m
  have hadd : ∀ A B : MvPolynomial (Fin 3) K, (A + B).coeff m = A.coeff m + B.coeff m := fun _ _ => rfl
  simp only [hadd, coeff_monomial]
  by_cases hm : m 0 ≤ 1 ∧ m 1 = 0 ∧ m 2 ≤ 1
  · obtain ⟨h0, h1, h2⟩ := hm
    have hm0 : m 0 = 0 ∨ m 0 = 1 := by omega
    have hm2 : m 2 = 0 ∨ m 2 = 1 := by omega
    rcases hm0 with h0' | h0' <;> rcases hm2 with h2' | h2'
    · have hm_eq : m = 0 := by ext i; fin_cases i <;> simp [h0', h1, h2']
      subst hm_eq; simp [e0, e2, Finsupp.ext_iff, Fin.forall_fin_succ]
    · have hm_eq : m = e2 := by ext i; fin_cases i <;> simp [e2, h0', h1, h2']
      subst hm_eq; simp [e0, e2, Finsupp.ext_iff, Fin.forall_fin_succ]
    · have hm_eq : m = e0 := by ext i; fin_cases i <;> simp [e0, h0', h1, h2']
      subst hm_eq; simp [e0, e2, Finsupp.ext_iff, Fin.forall_fin_succ]
    · have hm_eq : m = e0 + e2 := by ext i; fin_cases i <;> simp [e0, e2, h0', h1, h2']
      subst hm_eq; simp [e0, e2, Finsupp.ext_iff, Fin.forall_fin_succ]
  · have hP0 : P.coeff m = 0 := by
      by_contra hne
      have hmem := mem_support_iff.mpr hne
      have hle0 := le_trans (le_degreeOf_of_mem_support 0 hmem) hd0
      have hle1 := le_trans (le_degreeOf_of_mem_support 1 hmem) (le_of_eq hd1)
      have hle2 := le_trans (le_degreeOf_of_mem_support 2 hmem) hd2
      exact hm ⟨hle0, Nat.eq_zero_of_le_zero hle1, hle2⟩
    have hne_all : ∀ n : Fin 3 →₀ ℕ, n 0 ≤ 1 → n 1 = 0 → n 2 ≤ 1 → n ≠ m := fun n h0 h1 h2 hnm =>
      hm (hnm ▸ ⟨h0, h1, h2⟩)
    rw [hP0, ite_eq_right_iff.mpr (fun h => absurd h (hne_all (e0 + e2) (by simp [e0, e2]) (by simp [e0, e2]) (by simp [e0, e2]))),
      ite_eq_right_iff.mpr (fun h => absurd h (hne_all e0 (by simp [e0]) (by simp [e0]) (by simp [e0]))),
      ite_eq_right_iff.mpr (fun h => absurd h (hne_all e2 (by simp [e2]) (by simp [e2]) (by simp [e2]))),
      ite_eq_right_iff.mpr (fun h => absurd h (hne_all 0 (by simp) (by simp) (by simp)))]
    simp

/-- Non-degeneracy of the bilinear determinant `a * e - b * d ≠ 0` for an irreducible binary
factor `c₀ = a * X 0 * X 2 + b * X 0 + d * X 2 + e` with `degreeOf 0 = 1` and `degreeOf 2 = 1`. -/
private theorem bilinear_det_ne_zero {c₀ : MvPolynomial (Fin 3) K}
    (hc₀ : Irreducible c₀) (hd0 : c₀.degreeOf 0 = 1) (hd2 : c₀.degreeOf 2 = 1)
    {a b d e : K} (heq : c₀ = C a * X 0 * X 2 + C b * X 0 + C d * X 2 + C e) :
    a * e - b * d ≠ 0 := by
  intro hdet
  by_cases ha : a = 0
  · have hbd : b * d = 0 := by linear_combination -hdet + ha * e
    rcases mul_eq_zero.mp hbd with hb | hd
    · have hc' : c₀ = C d * X 2 + C e := by rw [heq, ha, hb]; simp
      have h0 : c₀.degreeOf 0 = 0 := by
        rw [hc']
        apply Nat.eq_zero_of_le_zero
        refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ (by rw [degreeOf_C]))
        refine le_trans (degreeOf_mul_le _ _ _) ?_
        rw [degreeOf_C, zero_add, degreeOf_X]; simp
      omega
    · have hc' : c₀ = C b * X 0 + C e := by rw [heq, ha, hd]; simp
      have h2 : c₀.degreeOf 2 = 0 := by
        rw [hc']
        apply Nat.eq_zero_of_le_zero
        refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ (by rw [degreeOf_C]))
        refine le_trans (degreeOf_mul_le _ _ _) ?_
        rw [degreeOf_C, zero_add, degreeOf_X]; simp
      omega
  · have hfac : c₀ = (C a⁻¹ * (C a * X 0 + C d)) * (C a * X 2 + C b) := by
      have hae : a * e = b * d := sub_eq_zero.mp hdet
      rw [heq]
      have h1 : (C a * (C a * X 0 * X 2 + C b * X 0 + C d * X 2 + C e) : MvPolynomial (Fin 3) K) =
          (C a * X 0 + C d) * (C a * X 2 + C b) := by
        have hCe : (C a * C e : MvPolynomial (Fin 3) K) = C b * C d := by rw [← map_mul, ← map_mul, hae]
        linear_combination hCe
      have h2 := congrArg (C a⁻¹ * ·) h1
      simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul] using h2
    rcases hc₀.isUnit_or_isUnit hfac with hu1 | hu2
    · have h0 : (C a⁻¹ * (C a * X 0 + C d) : MvPolynomial (Fin 3) K).degreeOf 0 = 0 := by
        obtain ⟨v, hv⟩ := hu1.exists_right_inv
        have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
        have := degreeOf_mul_eq (n := (0 : Fin 3)) hu1.ne_zero hv0
        rw [hv, degreeOf_one] at this; omega
      have h1 : (C a⁻¹ * (C a * X 0 + C d) : MvPolynomial (Fin 3) K) = X 0 + C (a⁻¹ * d) := by
        simp only [mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
      rw [h1] at h0
      have hc1 : (X 0 + C (a⁻¹ * d) : MvPolynomial (Fin 3) K).coeff (Finsupp.single 0 1) = 1 := by
        rw [show (X 0 + C (a⁻¹ * d) : MvPolynomial (Fin 3) K).coeff (Finsupp.single 0 1) =
          (X 0 : MvPolynomial (Fin 3) K).coeff (Finsupp.single 0 1) +
          (C (a⁻¹ * d) : MvPolynomial (Fin 3) K).coeff (Finsupp.single 0 1) from rfl,
          coeff_X, coeff_C]
        simp [Finsupp.ext_iff, Fin.forall_fin_succ]
      have hle := le_degreeOf_of_mem_support (0 : Fin 3) (mem_support_iff.mpr (by rw [hc1]; exact one_ne_zero))
      rw [h0] at hle; simp at hle
    · have h2 : (C a * X 2 + C b : MvPolynomial (Fin 3) K).degreeOf 2 = 0 := by
        obtain ⟨v, hv⟩ := hu2.exists_right_inv
        have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
        have := degreeOf_mul_eq (n := (2 : Fin 3)) hu2.ne_zero hv0
        rw [hv, degreeOf_one] at this; omega
      have hc2 : (C a * X 2 + C b : MvPolynomial (Fin 3) K).coeff (Finsupp.single 2 1) = a := by
        rw [show (C a * X 2 + C b : MvPolynomial (Fin 3) K).coeff (Finsupp.single 2 1) =
          (C a * X 2 : MvPolynomial (Fin 3) K).coeff (Finsupp.single 2 1) +
          (C b : MvPolynomial (Fin 3) K).coeff (Finsupp.single 2 1) from rfl,
          coeff_C_mul, coeff_X, coeff_C]
        simp [Finsupp.ext_iff, Fin.forall_fin_succ]
      have hle := le_degreeOf_of_mem_support (2 : Fin 3) (mem_support_iff.mpr (by rw [hc2]; exact ha))
      rw [h2] at hle; simp at hle

/-- Helper: if `P : MvPolynomial (Fin 4) K` vanishes when `X i` is replaced by `L`
(where `L` does not contain `X i`), then `(X i - L) ∣ P`. -/
private theorem sub_dvd_of_aeval_update_eq_zero {i : Fin 4} {L P : MvPolynomial (Fin 4) K}
    (hL : i ∉ L.vars)
    (h0 : aeval (update (X : Fin 4 → MvPolynomial (Fin 4) K) i L) P = 0) :
    (X i - L) ∣ P := by
  let φ : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
    aeval (update (X : Fin 4 → MvPolynomial (Fin 4) K) i (X i + L))
  let ψ : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
    aeval (update (X : Fin 4 → MvPolynomial (Fin 4) K) i (X i - L))
  have haeval_fix : ∀ f : Fin 4 → MvPolynomial (Fin 4) K,
      (∀ j ∈ L.vars, f j = X j) → aeval f L = L := fun f hf => by
    conv_lhs => rw [L.as_sum]
    rw [map_sum]
    conv_rhs => rw [L.as_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [monomial_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq, map_finsuppProd]
    congr 1
    apply Finsupp.prod_congr; intro j hj
    rw [map_pow, aeval_X, hf j ((mem_vars_iff_mem_support j).mpr ⟨d, hd, hj⟩)]
  have hL_fix_φ : φ L = L := haeval_fix _ fun j hj => by
    have hji : j ≠ i := fun h => hL (h ▸ hj)
    simp [hji]
  have hL_fix_ψ : ψ L = L := haeval_fix _ fun j hj => by
    have hji : j ≠ i := fun h => hL (h ▸ hj)
    simp [hji]
  have hψφ : ψ.comp φ = AlgHom.id K (MvPolynomial (Fin 4) K) := by
    apply MvPolynomial.algHom_ext; intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, aeval_X]
    by_cases hji : j = i
    · subst hji; simp only [update_self, map_add, hL_fix_ψ]
      simp [ψ]
    · simp [ψ, hji]
  -- `φ P` vanishes at `X i ↦ 0`, hence `X i ∣ φ P`
  have hφ0 : aeval (update (X : Fin 4 → MvPolynomial (Fin 4) K) i 0) (φ P) = 0 := by
    have hcomp : (aeval (update (X : Fin 4 → MvPolynomial (Fin 4) K) i 0)).comp φ =
        aeval (update (X : Fin 4 → MvPolynomial (Fin 4) K) i L) := by
      apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.comp_apply, φ, aeval_X]
      by_cases hji : j = i
      · subst hji
        simp only [update_self, map_add, aeval_X, zero_add]
        exact haeval_fix _ fun k hk => by
          have hkj : k ≠ j := fun h => hL (h ▸ hk)
          simp [hkj]
      · simp [hji]
    rw [← AlgHom.comp_apply, hcomp, h0]
  have hdvd_X : X i ∣ φ P := by
    -- Every monomial in `φ P` has positive `i`-exponent because setting `X i = 0` kills `φ P`
    have hcoeff0 : ∀ d : Fin 4 →₀ ℕ, d i = 0 → (φ P).coeff d = 0 := fun d hdi => by
      have h1 : (aeval (update (X : Fin 4 → MvPolynomial (Fin 4) K) i 0) (φ P)).coeff d = 0 := by
        rw [hφ0]; rfl
      rw [← h1]
      conv_rhs => rw [(φ P).as_sum, map_sum, coeff_sum]
      symm
      rw [Finset.sum_eq_single d]
      · rw [monomial_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq, map_finsuppProd]
        have hprod : d.prod (fun j k => aeval (update (X : Fin 4 → MvPolynomial (Fin 4) K) i 0) ((X j : MvPolynomial (Fin 4) K) ^ k)) =
            d.prod (fun j k => (X j : MvPolynomial (Fin 4) K) ^ k) := by
          apply Finsupp.prod_congr; intro j hj
          have hji : j ≠ i := fun h => by rw [h] at hj; exact Finsupp.mem_support_iff.mp hj hdi
          simp [hji]
        rw [hprod, ← monomial_eq, coeff_monomial, if_pos rfl]
      · intro m _ hmd
        rw [monomial_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq, map_finsuppProd]
        by_cases hmi : m i = 0
        · have hprod : m.prod (fun j k => aeval (update (X : Fin 4 → MvPolynomial (Fin 4) K) i 0) ((X j : MvPolynomial (Fin 4) K) ^ k)) =
              m.prod (fun j k => (X j : MvPolynomial (Fin 4) K) ^ k) := by
            apply Finsupp.prod_congr; intro j hj
            have hji : j ≠ i := fun h => by rw [h] at hj; exact Finsupp.mem_support_iff.mp hj hmi
            simp [hji]
          rw [hprod, ← monomial_eq, coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h hmd)]
        · have hzero : m.prod (fun j k => aeval (update (X : Fin 4 → MvPolynomial (Fin 4) K) i 0) ((X j : MvPolynomial (Fin 4) K) ^ k)) = 0 := by
            rw [Finsupp.prod]
            exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hmi) (by simp [zero_pow hmi])
          rw [hzero, mul_zero]; rfl
      · intro hd_not
        rw [mem_support_iff, not_not] at hd_not
        rw [hd_not, map_zero, map_zero]; rfl
    refine ⟨∑ d ∈ (φ P).support, monomial (d - Finsupp.single i 1) ((φ P).coeff d), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [(φ P).as_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdi : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr fun h0 => mem_support_iff.mp hd (hcoeff0 d h0)
    rw [mul_comm, show (X i : MvPolynomial (Fin 4) K) = monomial (Finsupp.single i 1) 1 from rfl,
      monomial_mul_monomial, mul_one, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hdi)]
  obtain ⟨Q, hQ⟩ := hdvd_X
  refine ⟨ψ Q, ?_⟩
  have h1 := congrArg ψ hQ
  rw [← AlgHom.comp_apply, hψφ, AlgHom.id_apply, map_mul] at h1
  simpa [ψ] using h1

/-- **Unconditional binary-exit Möbius normalization (§21)**:
over an algebraically closed characteristic-zero field `K`, any binary D1 rule
(`c₀.degreeOf 0 = 1`, `c₀.degreeOf 1 = 0`, `c₀.degreeOf 2 = 1`, `Associated S₀ c₀`)
can be conjugated by an explicit invertible common Möbius map `g` (`gdet g ≠ 0`) to a rule
`R' = cubePull R (fun _ ↦ g)` with an affine binary exit `y = κ p + c` (`κ ≠ 0`), preserving
`GoodRule`, `SplitLevel`, `levelPoly R' ≠ 0`, `¬ LevelDatumReg R'`, `¬ LevelDatumReg (revPoly R')`,
and `IrrClass R' → IrrClass R`. -/
theorem exists_affine_binary_exit_of_d1_binary [CharZero K] [IsAlgClosed K]
    {R : MvPolynomial (Fin 8) K} {S₀ c₀ : MvPolynomial (Fin 3) K} {ς₂ : MvPolynomial (Fin 2) K}
    (hGood : GoodRule R) (hsp : SplitLevel R)
    (hnR : ¬ LevelDatumReg R) (hnRev : ¬ LevelDatumReg (revPoly R))
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d0 : S₀.degreeOf 0 = 1)
    (hc₀ : Irreducible c₀) (hc₀_d0 : c₀.degreeOf 0 = 1) (hc₀_d1 : c₀.degreeOf 1 = 0)
    (hc₀_d2 : c₀.degreeOf 2 = 1) (hς₂_ne : ς₂ ≠ 0) (hassoc : Associated S₀ c₀) :
    ∃ (g : K × K × K × K) (κ c : K),
      gdet g ≠ 0 ∧ κ ≠ 0 ∧
      GoodRule (cubePull R (fun _ ↦ g)) ∧
      SplitLevel (cubePull R (fun _ ↦ g)) ∧
      levelPoly (cubePull R (fun _ ↦ g)) ≠ 0 ∧
      ¬ LevelDatumReg (cubePull R (fun _ ↦ g)) ∧
      ¬ LevelDatumReg (revPoly (cubePull R (fun _ ↦ g))) ∧
      (IrrClass (cubePull R (fun _ ↦ g)) → IrrClass R) ∧
      (X 3 - C κ * X 1 - C c) ∣ levelPoly (cubePull R (fun _ ↦ g)) ∧
      (X 2 - C κ * X 0 - C c) ∣ levelPoly (cubePull R (fun _ ↦ g)) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  -- Nonvanishing of `levelPoly R`, `levelPivot R`, and `levelPivot (revPoly R)`
  have hS₀_ren_ne : rename embLeft S₀ ≠ 0 := fun h0 =>
    hS₀.ne_zero (rename_injective embLeft (by decide) (h0.trans (map_zero _).symm))
  have hς₂_ren_ne : rename embMid ς₂ ≠ 0 := fun h0 =>
    hς₂_ne (rename_injective embMid (by decide) (h0.trans (map_zero _).symm))
  have hc₀_ren_ne : rename embRight c₀ ≠ 0 := fun h0 =>
    hc₀.ne_zero (rename_injective embRight (by decide) (h0.trans (map_zero _).symm))
  have hL_ne : levelPoly R ≠ 0 := by
    rw [hfac]; exact mul_ne_zero (mul_ne_zero hS₀_ren_ne hς₂_ren_ne) hc₀_ren_ne
  have hL_d3 : (levelPoly R).degreeOf 3 = 1 := by
    rw [hfac, degreeOf_mul_eq (mul_ne_zero hS₀_ren_ne hς₂_ren_ne) hc₀_ren_ne,
      degreeOf_mul_eq hS₀_ren_ne hς₂_ren_ne]
    have h1 : (rename embLeft S₀).degreeOf 3 = 0 := degreeOf_eq_zero_of_notMem fun hm => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename embLeft S₀ hm); fin_cases i <;> simp [embLeft] at hi
    have h2 : (rename embMid ς₂).degreeOf 3 = 0 := degreeOf_eq_zero_of_notMem fun hm => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename embMid ς₂ hm); fin_cases i <;> simp [embMid] at hi
    have h3 : (rename embRight c₀).degreeOf 3 = 1 := by
      simpa [embRight, hc₀_d2] using degreeOf_rename_of_injective (by decide : Function.Injective embRight) (p := c₀) 2
    omega
  have hL_d0 : (levelPoly R).degreeOf 0 = 1 := by
    rw [hfac, degreeOf_mul_eq (mul_ne_zero hS₀_ren_ne hς₂_ren_ne) hc₀_ren_ne,
      degreeOf_mul_eq hS₀_ren_ne hς₂_ren_ne]
    have h1 : (rename embLeft S₀).degreeOf 0 = 1 := by
      simpa [embLeft, hS₀_d0] using degreeOf_rename_of_injective (by decide : Function.Injective embLeft) (p := S₀) 0
    have h2 : (rename embMid ς₂).degreeOf 0 = 0 := degreeOf_eq_zero_of_notMem fun hm => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename embMid ς₂ hm); fin_cases i <;> simp [embMid] at hi
    have h3 : (rename embRight c₀).degreeOf 0 = 0 := degreeOf_eq_zero_of_notMem fun hm => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename embRight c₀ hm); fin_cases i <;> simp [embRight] at hi
    omega
  have hpiv : levelPivot R ≠ 0 := fun h0 => by
    have hlt : (levelPoly R).degreeOf 3 = 0 := by
      have heq := levelPoly_eq R
      rw [h0, mul_zero, zero_add] at heq
      have hnv : (3 : Fin 4) ∉ (levelConst R).vars := by
        have h := (aff_levelPoly hGood.1).eq.1
        have hc : levelConst R = zs 3 (levelPoly R) := by unfold levelConst levelPivot; linear_combination h
        rw [hc]; exact notMem_vars_zs_self 3 _
      rw [heq]; exact degreeOf_eq_zero_of_notMem hnv
    omega
  have hpivRev : levelPivot (revPoly R) ≠ 0 := fun h0 => by
    have hRev_d3 : (levelPoly (revPoly R)).degreeOf 3 = 1 := by
      rw [levelPoly_revPoly]
      simpa [show Fin.rev (0 : Fin 4) = 3 from rfl, hL_d0] using
        degreeOf_rename_of_injective (p := levelPoly R) (f := (Fin.rev : Fin 4 → Fin 4)) Fin.rev_injective 0
    have hlt : (levelPoly (revPoly R)).degreeOf 3 = 0 := by
      have heq := levelPoly_eq (revPoly R)
      rw [h0, mul_zero, zero_add] at heq
      have hnv : (3 : Fin 4) ∉ (levelConst (revPoly R)).vars := by
        have h := (aff_levelPoly (polyMA_revPoly hGood.1)).eq.1
        have hc : levelConst (revPoly R) = zs 3 (levelPoly (revPoly R)) := by
          unfold levelConst levelPivot; linear_combination h
        rw [hc]; exact notMem_vars_zs_self 3 _
      rw [heq]; exact degreeOf_eq_zero_of_notMem hnv
    omega
  -- Write `c₀ = a * X 0 * X 2 + b * X 0 + d * X 2 + e` with `a * e - b * d ≠ 0`
  obtain ⟨a, b, d, e, hc₀_eq⟩ := bilinear_form_of_deg012 (le_of_eq hc₀_d0) hc₀_d1 (le_of_eq hc₀_d2)
  have hdet : a * e - b * d ≠ 0 := bilinear_det_ne_zero hc₀ hc₀_d0 hc₀_d2 hc₀_eq
  obtain ⟨uS, huS⟩ := hassoc
  by_cases ha : a = 0
  · -- Case A: `c₀` is already affine (`b ≠ 0`, `d ≠ 0`); take `g = (1, 0, 0, 1)`
    have hbd : b * d ≠ 0 := fun h0 => hdet (by rw [ha, zero_mul, h0, sub_self])
    have hb : b ≠ 0 := left_ne_zero_of_mul hbd
    have hd : d ≠ 0 := right_ne_zero_of_mul hbd
    let g : K × K × K × K := (1, 0, 0, 1)
    have hg : gdet g ≠ 0 := by simp [g, gdet]
    have hpull : cubePull R (fun _ ↦ g) = R := by
      have h1 := cubePull_id hGood.1
      simpa [g] using h1
    let κ : K := -b / d
    let c : K := -e / d
    have hκ : κ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) hd
    have hc₀_lin : c₀ = C d * (X 2 - C κ * X 0 - C c) := by
      rw [hc₀_eq, ha]; simp only [map_zero, zero_mul, zero_add, κ, c]
      have h1 : (C d * C (-b / d) : MvPolynomial (Fin 3) K) = C (-b) := by rw [← map_mul, mul_div_cancel₀ _ hd]
      have h2 : (C d * C (-e / d) : MvPolynomial (Fin 3) K) = C (-e) := by rw [← map_mul, mul_div_cancel₀ _ hd]
      simp only [map_neg] at h1 h2
      linear_combination h1 * X 0 + h2
    have hdvdR : (X 3 - C κ * X 1 - C c) ∣ levelPoly R := by
      rw [hfac]
      conv_rhs => rw [hc₀_lin]
      simp only [map_mul, map_sub, rename_C, rename_X]
      exact ⟨rename embLeft S₀ * rename embMid ς₂ * C d, by simp [embRight]; ring⟩
    have hdvdL : (X 2 - C κ * X 0 - C c) ∣ levelPoly R := by
      have hS₀_eq : S₀ = c₀ * (uS⁻¹ : (MvPolynomial (Fin 3) K)ˣ) := by
        rw [← huS, mul_assoc, Units.mul_inv, mul_one]
      rw [hfac, hS₀_eq]
      have hrenL : rename embLeft c₀ = C d * (X 2 - C κ * X 0 - C c) := by
        rw [hc₀_lin]; simp [embLeft]
      rw [map_mul, hrenL]
      exact ⟨C d * rename embLeft (uS⁻¹ : (MvPolynomial (Fin 3) K)ˣ) * rename embMid ς₂ * rename embRight c₀, by ring⟩
    refine ⟨g, κ, c, hg, hκ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [hpull]
    · rwa [hpull]
    · rwa [hpull]
    · rwa [hpull]
    · rwa [hpull]
    · intro h; rwa [hpull] at h
    · rwa [hpull]
    · rwa [hpull]
  · -- Case B: `a ≠ 0`; conjugate a root `t₀` of `a t² + (b + d) t + e = 0` to `∞`
    let qpoly : Polynomial K := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C (b + d) * Polynomial.X + Polynomial.C e
    have hdeg_q : qpoly.degree ≠ 0 := by
      have hnd : qpoly.natDegree = 2 := by
        have h1 : (Polynomial.C a * Polynomial.X ^ 2).natDegree = 2 := by
          rw [Polynomial.natDegree_C_mul_X_pow 2 a ha]
        have h2 : (Polynomial.C (b + d) * Polynomial.X + Polynomial.C e).natDegree < 2 := by
          refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ (by simp))
          exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by simp)
        rw [show qpoly = Polynomial.C a * Polynomial.X ^ 2 + (Polynomial.C (b + d) * Polynomial.X + Polynomial.C e) by ring,
          Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
      rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hnd; omega), hnd]
      decide
    obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_root qpoly hdeg_q
    have hroot : a * t₀ ^ 2 + (b + d) * t₀ + e = 0 := by
      simpa [qpoly, Polynomial.IsRoot] using ht₀
    have hprod_ne : (a * t₀ + d) * (a * t₀ + b) ≠ 0 := by
      have hid : (a * t₀ + d) * (a * t₀ + b) = a * (a * t₀ ^ 2 + (b + d) * t₀ + e) - (a * e - b * d) := by ring
      rw [hid, hroot, mul_zero, zero_sub]
      exact neg_ne_zero.mpr hdet
    have hA_ne : a * t₀ + d ≠ 0 := left_ne_zero_of_mul hprod_ne
    have hB_ne : a * t₀ + b ≠ 0 := right_ne_zero_of_mul hprod_ne
    let g : K × K × K × K := (t₀, 1, 1, 0)
    have hg : gdet g ≠ 0 := by simp [g, gdet]
    let R' := cubePull R (fun _ ↦ g)
    let κ : K := -(a * t₀ + d) / (a * t₀ + b)
    let c : K := -a / (a * t₀ + b)
    have hκ : κ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hA_ne) hB_ne
    have hGood' : GoodRule R' := goodRule_cubePull_const_of_gdet hGood hg
    have hsp' : SplitLevel R' := splitLevel_cubePull_const hGood.1 hg hsp
    have hL'_ne : levelPoly R' ≠ 0 := fun h0 => hL_ne ((typeAlpha_cubePull_const_iff hGood.1 hg).mp h0)
    have hnR' : ¬ LevelDatumReg R' := not_levelDatumReg_cubePull_const hGood.1 hsp hpiv hg hnR
    have hnRev' : ¬ LevelDatumReg (revPoly R') := by
      rw [show revPoly R' = cubePull (revPoly R) (fun _ ↦ g) from revPoly_cubePull_const hGood.1 hg]
      exact not_levelDatumReg_cubePull_const (polyMA_revPoly hGood.1)
        ((splitLevel_revPoly_iff R).mpr hsp) hpivRev hg hnRev
    -- Helper: `c₀(t₀ + u⁻¹, _, t₀ + w⁻¹) = 0` whenever `u ≠ 0`, `w ≠ 0`, and `w = κ * u + c`
    have hc₀_zero_at : ∀ u v w : K, u ≠ 0 → w ≠ 0 → w = κ * u + c →
        eval ![t₀ + u⁻¹, v, t₀ + w⁻¹] c₀ = 0 := by
      intro u v w hu hw hwu
      rw [hc₀_eq]
      simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val]
      have hlin : (a * t₀ + d) * u + (a * t₀ + b) * w + a = 0 := by
        rw [hwu]; simp only [κ, c]; field_simp [hB_ne]; ring
      have hmul : u * w * (a * (t₀ + u⁻¹) * (t₀ + w⁻¹) + b * (t₀ + u⁻¹) + d * (t₀ + w⁻¹) + e) =
          (a * t₀ ^ 2 + (b + d) * t₀ + e) * u * w + ((a * t₀ + d) * u + (a * t₀ + b) * w + a) := by
        field_simp [hu, hw]; ring
      rw [hroot, hlin, zero_mul, zero_mul, zero_add] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hu hw)
    -- Show `(X 3 - C κ * X 1 - C c) ∣ levelPoly R'`
    have hdvdR : (X 3 - C κ * X 1 - C c) ∣ levelPoly R' := by
      have hsub : (X 3 - C κ * X 1 - C c : MvPolynomial (Fin 4) K) = X 3 - (C κ * X 1 + C c) := by ring
      rw [hsub]
      apply sub_dvd_of_aeval_update_eq_zero (i := 3) (L := C κ * X 1 + C c)
      · intro hm
        have h1 := vars_add_subset (C κ * X 1) (C c) hm
        simp only [Finset.mem_union, vars_C, Finset.notMem_empty, or_false] at h1
        have h2 := vars_mul (C κ) (X 1) h1
        simp only [Finset.mem_union, vars_C, vars_X, Finset.notMem_empty, Finset.mem_singleton, false_or] at h2
        exact absurd h2 (by decide)
      · have hopen : (X 0 * X 1 * X 2 * (C κ * X 1 + C c) : MvPolynomial (Fin 4) K) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) (X_ne_zero _)) ?_
          intro h0
          have h1 := congrArg (MvPolynomial.eval ![0, 1, 0, 0]) h0
          have h2 := congrArg (MvPolynomial.eval ![0, 0, 0, 0]) h0
          simp only [map_add, map_mul, eval_C, eval_X, map_zero, Matrix.cons_val, mul_one, mul_zero,
            zero_add] at h1 h2
          exact hκ (by linear_combination h1 - h2)
        refine eq_zero_of_eval_eq_zero_on_nonzero_locus hopen fun x hx => ?_
        simp only [map_mul, map_add, eval_X, eval_C] at hx
        have hx0 : x 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
        have hx1 : x 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
        have hx2 : x 2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
        have hx3 : κ * x 1 + c ≠ 0 := right_ne_zero_of_mul hx
        have hev_ae : eval x (aeval (update (X : Fin 4 → MvPolynomial (Fin 4) K) 3 (C κ * X 1 + C c)) (levelPoly R')) =
            eval ![x 0, x 1, x 2, κ * x 1 + c] (levelPoly R') := by
          rw [aeval_def, eval_eval₂]
          congr 1
          · ext r; simp
          · funext j; fin_cases j <;> simp
        rw [hev_ae]
        rw [eval_levelPoly_cubePull_const hGood.1 g ![x 0, x 1, x 2, κ * x 1 + c]
          (fun i => by fin_cases i <;> simp [g, hx0, hx1, hx2, hx3]), hfac]
        simp only [map_mul, eval_rename]
        have hc0 : eval ((fun i : Fin 4 => (g.1 * (![x 0, x 1, x 2, κ * x 1 + c] : Fin 4 → K) i + g.2.1) /
            (g.2.2.1 * (![x 0, x 1, x 2, κ * x 1 + c] : Fin 4 → K) i + g.2.2.2)) ∘ embRight) c₀ = 0 := by
          have hvec : ((fun i : Fin 4 => (g.1 * (![x 0, x 1, x 2, κ * x 1 + c] : Fin 4 → K) i + g.2.1) /
              (g.2.2.1 * (![x 0, x 1, x 2, κ * x 1 + c] : Fin 4 → K) i + g.2.2.2)) ∘ embRight) =
              ![t₀ + (x 1)⁻¹, t₀ + (x 2)⁻¹, t₀ + (κ * x 1 + c)⁻¹] := by
            funext i; fin_cases i <;> simp [g, embRight] <;> field_simp [hx1, hx2, hx3]
          rw [hvec]
          exact hc₀_zero_at (x 1) (t₀ + (x 2)⁻¹) (κ * x 1 + c) hx1 hx3 rfl
        rw [hc0, mul_zero, mul_zero]
    -- Show `(X 2 - C κ * X 0 - C c) ∣ levelPoly R'`
    have hdvdL : (X 2 - C κ * X 0 - C c) ∣ levelPoly R' := by
      have hsub : (X 2 - C κ * X 0 - C c : MvPolynomial (Fin 4) K) = X 2 - (C κ * X 0 + C c) := by ring
      rw [hsub]
      apply sub_dvd_of_aeval_update_eq_zero (i := 2) (L := C κ * X 0 + C c)
      · intro hm
        have h1 := vars_add_subset (C κ * X 0) (C c) hm
        simp only [Finset.mem_union, vars_C, Finset.notMem_empty, or_false] at h1
        have h2 := vars_mul (C κ) (X 0) h1
        simp only [Finset.mem_union, vars_C, vars_X, Finset.notMem_empty, Finset.mem_singleton, false_or] at h2
        exact absurd h2 (by decide)
      · have hopen : (X 0 * X 1 * (C κ * X 0 + C c) * X 3 : MvPolynomial (Fin 4) K) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) ?_) (X_ne_zero _)
          intro h0
          have h1 := congrArg (MvPolynomial.eval ![1, 0, 0, 0]) h0
          have h2 := congrArg (MvPolynomial.eval ![0, 0, 0, 0]) h0
          simp only [map_add, map_mul, eval_C, eval_X, map_zero, Matrix.cons_val, mul_one, mul_zero,
            zero_add] at h1 h2
          exact hκ (by linear_combination h1 - h2)
        refine eq_zero_of_eval_eq_zero_on_nonzero_locus hopen fun x hx => ?_
        simp only [map_mul, map_add, eval_X, eval_C] at hx
        have hx0 : x 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
        have hx1 : x 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
        have hx2 : κ * x 0 + c ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
        have hx3 : x 3 ≠ 0 := right_ne_zero_of_mul hx
        have hev_ae : eval x (aeval (update (X : Fin 4 → MvPolynomial (Fin 4) K) 2 (C κ * X 0 + C c)) (levelPoly R')) =
            eval ![x 0, x 1, κ * x 0 + c, x 3] (levelPoly R') := by
          rw [aeval_def, eval_eval₂]
          congr 1
          · ext r; simp
          · funext j; fin_cases j <;> simp
        rw [hev_ae]
        rw [eval_levelPoly_cubePull_const hGood.1 g ![x 0, x 1, κ * x 0 + c, x 3]
          (fun i => by fin_cases i <;> simp [g, hx0, hx1, hx2, hx3]), hfac]
        have hS₀_eq : S₀ = c₀ * (uS⁻¹ : (MvPolynomial (Fin 3) K)ˣ) := by
          rw [← huS, mul_assoc, Units.mul_inv, mul_one]
        rw [hS₀_eq]
        simp only [map_mul, eval_rename]
        have hc0 : eval ((fun i : Fin 4 => (g.1 * (![x 0, x 1, κ * x 0 + c, x 3] : Fin 4 → K) i + g.2.1) /
            (g.2.2.1 * (![x 0, x 1, κ * x 0 + c, x 3] : Fin 4 → K) i + g.2.2.2)) ∘ embLeft) c₀ = 0 := by
          have hvec : ((fun i : Fin 4 => (g.1 * (![x 0, x 1, κ * x 0 + c, x 3] : Fin 4 → K) i + g.2.1) /
              (g.2.2.1 * (![x 0, x 1, κ * x 0 + c, x 3] : Fin 4 → K) i + g.2.2.2)) ∘ embLeft) =
              ![t₀ + (x 0)⁻¹, t₀ + (x 1)⁻¹, t₀ + (κ * x 0 + c)⁻¹] := by
            funext i; fin_cases i <;> simp [g, embLeft] <;> field_simp [hx0, hx1, hx2]
          rw [hvec]
          exact hc₀_zero_at (x 0) (t₀ + (x 1)⁻¹) (κ * x 0 + c) hx0 hx2 rfl
        rw [hc0, zero_mul, zero_mul, zero_mul, mul_zero]
    exact ⟨g, κ, c, hg, hκ, hGood', hsp', hL'_ne, hnR', hnRev',
      irrClass_of_irrClass_cubePull_const_of_gdet hGood hg, hdvdR, hdvdL⟩

/-! ## Section 2: Explicit named remaining GA-to-normal-form bridges (§§19–25) -/

/-- **Remaining bridge (paper §20: Lemma 19.1 + Theorem 127.2 exact-CAS first-order classification)**:
exclusion of the nonbinary D1 exit (`c₀.degreeOf 1 ∈ {1, 2}`). Not proved here. -/
def D1NonbinaryExitExcluded (K : Type*) [Field K] : Prop :=
  ∀ (R : MvPolynomial (Fin 8) K) (S₀ c₀ : MvPolynomial (Fin 3) K) (ς₂ : MvPolynomial (Fin 2) K),
    GoodRule R → SplitLevel R →
    ¬ LevelDatumReg R → ¬ LevelDatumReg (revPoly R) →
    levelPoly R = rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀ →
    Irreducible S₀ → S₀.degreeOf 0 = 1 →
    Irreducible c₀ → c₀.degreeOf 0 = 1 → 1 ≤ c₀.degreeOf 1 → c₀.degreeOf 1 ≤ 2 → c₀.degreeOf 2 = 1 →
    ς₂ ≠ 0 → Associated S₀ c₀ →
    ς₂.degreeOf 0 + c₀.degreeOf 1 ≤ 2 → ς₂.degreeOf 1 + c₀.degreeOf 1 ≤ 2 →
    False

/-- **Remaining bridge (paper §§21, 23–25: Theorem 99.5 + Lemma 19.1 + higher-jet reductions)**:
reduction of an affine-binary D1 `GoodRule` with nonregular level data in both orientations to
the alternating aligned jet `AlternatingD1AlignedJet (alignEquiv hκ c R)`. Not proved here. -/
def D1BinaryAffineToAlternatingJet (K : Type*) [Field K] : Prop :=
  ∀ (R : MvPolynomial (Fin 8) K) (κ c : K) (hκ : κ ≠ 0),
    GoodRule R → SplitLevel R → levelPoly R ≠ 0 →
    ¬ LevelDatumReg R → ¬ LevelDatumReg (revPoly R) →
    (X 3 - C κ * X 1 - C c) ∣ levelPoly R →
    (X 2 - C κ * X 0 - C c) ∣ levelPoly R →
    AlternatingD1AlignedJet (alignEquiv hκ c R)

/-! ## Section 3: Assembly of the D1 exclusion from the named bridges -/

/-- **Binary D1 shape exclusion from `D1BinaryAffineToAlternatingJet`**:
combines `exists_affine_binary_exit_of_d1_binary` with the unconditionally proved
`alternating_d1_jet_false` (Proposition 27.1 + Proposition 28.1 + §40). -/
theorem d1_binary_shape_false_of_jet_bridge [CharZero K] [IsAlgClosed K]
    (hJetBridge : D1BinaryAffineToAlternatingJet K)
    {R : MvPolynomial (Fin 8) K} {S₀ c₀ : MvPolynomial (Fin 3) K} {ς₂ : MvPolynomial (Fin 2) K}
    (hGood : GoodRule R) (hsp : SplitLevel R)
    (hnR : ¬ LevelDatumReg R) (hnRev : ¬ LevelDatumReg (revPoly R))
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d0 : S₀.degreeOf 0 = 1)
    (hc₀ : Irreducible c₀) (hc₀_d0 : c₀.degreeOf 0 = 1) (hc₀_d1 : c₀.degreeOf 1 = 0)
    (hc₀_d2 : c₀.degreeOf 2 = 1) (hς₂_ne : ς₂ ≠ 0) (hassoc : Associated S₀ c₀) : False := by
  obtain ⟨g, κ, c, _, hκ, hGood', hsp', hL'_ne, hnR', hnRev', _, hdvdR, hdvdL⟩ :=
    exists_affine_binary_exit_of_d1_binary hGood hsp hnR hnRev hfac hS₀ hS₀_d0 hc₀ hc₀_d0 hc₀_d1 hc₀_d2 hς₂_ne hassoc
  have hJet := hJetBridge (cubePull R (fun _ ↦ g)) κ c hκ hGood' hsp' hL'_ne hnR' hnRev' hdvdR hdvdL
  exact alternating_d1_jet_false hκ hGood' hL'_ne hJet

/-- **Full D1 shape exclusion from `D1NonbinaryExitExcluded` and `D1BinaryAffineToAlternatingJet`**:
contradicts the exact D1 alternative returned by `O2ResidualFactors.doubly_singular_shapes_of_frame`
and `O2ResidualFrame.exists_normal_frame_shapes_of_RReg`. -/
theorem d1_shape_false_of_bridges [CharZero K] [IsAlgClosed K]
    (hNonbin : D1NonbinaryExitExcluded K)
    (hJetBridge : D1BinaryAffineToAlternatingJet K)
    {R : MvPolynomial (Fin 8) K} {S₀ c₀ : MvPolynomial (Fin 3) K} {ς₂ : MvPolynomial (Fin 2) K}
    (hGood : GoodRule R) (hsp : SplitLevel R)
    (hnR : ¬ LevelDatumReg R) (hnRev : ¬ LevelDatumReg (revPoly R))
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d0 : S₀.degreeOf 0 = 1)
    (hc₀ : Irreducible c₀) (hc₀_d0 : c₀.degreeOf 0 = 1) (hc₀_d1 : c₀.degreeOf 1 ≤ 2)
    (hc₀_d2 : c₀.degreeOf 2 = 1) (hς₂_ne : ς₂ ≠ 0) (hassoc : Associated S₀ c₀)
    (hς0 : ς₂.degreeOf 0 + c₀.degreeOf 1 ≤ 2) (hς1 : ς₂.degreeOf 1 + c₀.degreeOf 1 ≤ 2) : False := by
  by_cases hbin : c₀.degreeOf 1 = 0
  · exact d1_binary_shape_false_of_jet_bridge hJetBridge hGood hsp hnR hnRev hfac
      hS₀ hS₀_d0 hc₀ hc₀_d0 hbin hc₀_d2 hς₂_ne hassoc
  · exact hNonbin R S₀ c₀ ς₂ hGood hsp hnR hnRev hfac hS₀ hS₀_d0 hc₀ hc₀_d0
      (Nat.one_le_iff_ne_zero.mpr hbin) hc₀_d1 hc₀_d2 hς₂_ne hassoc hς0 hς1

/-- **Elimination of D1 from `O2ResidualFrame.exists_normal_frame_shapes_of_RReg`**:
under `RReg` and the two explicit D1 bridges (`D1NonbinaryExitExcluded`, `D1BinaryAffineToAlternatingJet`),
every split non-Type-Alpha `GoodRule` over `[CharZero K] [IsAlgClosed K]` reduces to a normal-frame
common Möbius image with a `(D2)-proportional` or `(D2)-non-proportional` factorization. -/
theorem exists_normal_frame_d2_shapes_of_RReg_and_bridges [CharZero K] [IsAlgClosed K]
    {R : MvPolynomial (Fin 8) K}
    (hR : GoodRule R) (hsp : SplitLevel R) (hnTA : ¬ TypeAlpha R)
    (hreg : RReg (K := K))
    (hNonbin : D1NonbinaryExitExcluded K)
    (hJetBridge : D1BinaryAffineToAlternatingJet K) :
    ∃ g : K × K × K × K, gdet g ≠ 0 ∧
      GoodRule (cubePull R (fun _ ↦ g)) ∧
      (IrrClass (cubePull R (fun _ ↦ g)) → IrrClass R) ∧
      ∃ (S₀ c₀ : MvPolynomial (Fin 3) K) (ς₂ : MvPolynomial (Fin 2) K),
        levelPoly (cubePull R (fun _ ↦ g)) =
          rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀ ∧
        Irreducible S₀ ∧ S₀.degreeOf 0 = 1 ∧
        Irreducible c₀ ∧ c₀.degreeOf 2 = 1 ∧
        ς₂ ≠ 0 ∧
        ((∃ c₀₂ ς'' : MvPolynomial (Fin 2) K,
            Irreducible c₀₂ ∧ c₀₂.degreeOf 0 = 1 ∧ c₀₂.degreeOf 1 = 1 ∧
            Associated S₀ (rename midToLeft c₀₂) ∧ c₀ = rename midToRight c₀₂ ∧
            ς₂ = c₀₂ * ς'' ∧ ς''.degreeOf 0 ≤ 1 ∧ ς''.degreeOf 1 ≤ 1) ∨
          (∃ S₀₂ c₀₂ ς'' : MvPolynomial (Fin 2) K,
            Irreducible S₀₂ ∧ Irreducible c₀₂ ∧ ¬ Associated S₀₂ c₀₂ ∧
            S₀₂.degreeOf 0 = 1 ∧ c₀₂.degreeOf 1 = 1 ∧
            S₀ = rename midToLeft S₀₂ ∧ c₀ = rename midToRight c₀₂ ∧
            ς₂ = S₀₂ * c₀₂ * ς'' ∧
            S₀₂.degreeOf 1 + c₀₂.degreeOf 0 ≤ 2 ∧
            S₀₂.degreeOf 1 + c₀₂.degreeOf 0 + ς''.degreeOf 0 ≤ 2 ∧
            S₀₂.degreeOf 1 + c₀₂.degreeOf 0 + ς''.degreeOf 1 ≤ 2)) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨g, hg, hR', hirr, S₀, c₀, ς₂, hfac, hS₀, hS₀_d0, hc₀, hc₀_d2, hς₂_ne, hshapes⟩ :=
    exists_normal_frame_shapes_of_RReg hR hsp hnTA hreg
  have hsp' : SplitLevel (cubePull R (fun _ ↦ g)) := splitLevel_cubePull_const hR.1 hg hsp
  have hnR' : ¬ LevelDatumReg (cubePull R (fun _ ↦ g)) :=
    hreg _ hR'.1 hR'.2.1 hR'.2.2.1 hR'.2.2.2 hsp'
  have hrevGA' : GenericAgree (evalP (revPoly (cubePull R (fun _ ↦ g)))) :=
    (genericAgree_revPoly_iff hR'.2.1 hR'.1 hR'.2.2.1).mpr hR'.2.2.2
  have hnRev' : ¬ LevelDatumReg (revPoly (cubePull R (fun _ ↦ g))) :=
    hreg _ (polyMA_revPoly hR'.1) (irreducible_revPoly hR'.2.1)
      (vars_revPoly_eq_univ hR'.2.2.1) hrevGA' ((splitLevel_revPoly_iff _).mpr hsp')
  rcases hshapes with ⟨hassoc, hc₀_d0, hc₀_d1, _, hς0, hς1⟩ | hD2
  · exact absurd (d1_shape_false_of_bridges hNonbin hJetBridge hR' hsp' hnR' hnRev' hfac
      hS₀ hS₀_d0 hc₀ hc₀_d0 hc₀_d1 hc₀_d2 hς₂_ne hassoc hς0 hς1) (by decide)
  · exact ⟨g, hg, hR', hirr, S₀, c₀, ς₂, hfac, hS₀, hS₀_d0, hc₀, hc₀_d2, hς₂_ne, hD2⟩

end

end IntegrableSystems.CubeType.O2ResidualD1Reduction
