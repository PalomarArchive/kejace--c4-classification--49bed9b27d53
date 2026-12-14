/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD1ReductionTaylor

/-!
# O2 `(R-ds)` Direct Second-Jet Differential Bridge for Nonbinary D1

This module implements the actual-rule differential bridge and block-scaling covariance for the
direct second-jet exclusion of nonbinary D1 rules
(`docs/conjectures/o2-d1-direct-second-jet-astra-2026-11-26.md`), bypassing the Theorem 127.2
regularity split and reducing `D1NonbinaryExitExcluded` to three small finite algebraic certificates
(normalized dominance, seven-point first-jet coverage, and linear/multiaffine-quadratic kernel
triviality at those seven points).

## Main results

1. **Section 1 (Exit-derivative nonvanishing & extended nonbinary D1 level datum)**:
   - `nonbinary_exit_pderiv_ne_zero`: for irreducible `c₀ : MvPolynomial (Fin 3) K` in `CharZero`
     with `c₀.degreeOf 2 = 1` and `1 ≤ c₀.degreeOf k` (`k ∈ {0, 1}`), the Wronskian
     `W_k := c₀A * pderiv k c₀B - c₀B * pderiv k c₀A` is nonzero and `degreeOf 2 = 0`, whence
     `(pderiv k c₀)(p, q, y) ≠ 0` and `(pderiv k c₀)(q, y, a₄) ≠ 0`.
   - `nonbinary_d1_extended_levelDatum`: extends `nonbinary_d1_generic_levelDatum` with:
     - `s := G 0 + G 1 + G 2 = -(pderiv 0 c₀)(p, q, y) / c₀A(p, q, 0) ≠ 0`
     - `e := G 3 + G 4 + G 5 = -(pderiv 1 c₀)(p, q, y) / c₀A(p, q, 0) ≠ 0`
     - `α₀ + s * (α₄ + α₅ + α₆) = 0`
     - `s * (α₁ + α₂ + α₃) = e * α₀`.
2. **Section 2 (Direct polynomial second-jet identities at `μ = upperLevel7 p q y`)**:
   - `nonbinary_d1_upper_C_identities`: with `a₄ = φ(q, y)` frozen and `C = B + a₄ * A`, proves
     directly from the level polynomial factorization (without restricting rational `G_i` to the
     singular upper locus):
     - `B(μ) = 0` (hence `C(μ) = 0`)
     - `(C₁)₀ = ∂₀ B(μ) + a₄ * ∂₀ A(μ) = 0`
     - `∑_{m=1}^3 (∂₀ ∂_m B + a₄ * ∂₀ ∂_m A)(μ) = -(α₀ * φ_u(q, y)) ≠ 0`.
3. **Section 3 (Block-scaling covariance of finite jet algebra)**:
   - Exact coordinate-change covariance `upperJetMap G u (blockSrcScale s e v) =
     blockTgtScale s e (upperJetMap G' u v)`, determinant nonvanishing equivalence
     `(upperJetMatrix G' u σ).det ≠ 0 ↔ (upperJetMatrix G u σ).det ≠ 0`, and pullback covariance
     for `α'`, `L'`, and multiaffine quadratic forms `Q'`.
4. **Section 4 (Finite-certificate consumer for `D1NonbinaryExitExcluded`)**:
   - `D1DirectSevenPointRow`, `D1DirectDominanceCert`, `D1DirectCoverageCert`,
     `D1DirectLinearKernelCert`, `D1DirectQuadKernelCert`.
   - `d1NonbinaryExitExcluded_of_direct_certs`: discharges `D1NonbinaryExitExcluded K` from
     those four explicit, finite algebraic certificate hypotheses.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.CubeType.O2ResidualD1DirectBridge

open MvPolynomial Function Matrix
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2Thm5Statement
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ResidualFactors
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualWeightedCube
open IntegrableSystems.CubeType.O2ConjS
open IntegrableSystems.CubeType.O2ResidualD1Reduction

variable {K : Type*} [Field K]

/-! ## Section 1: Nonbinary exit-derivative nonvanishing & extended generic level datum -/

/-- For an irreducible `c₀ : MvPolynomial (Fin 3) K` in `CharZero` with `c₀.degreeOf 2 = 1`
and `1 ≤ c₀.degreeOf k` (`k = 0` or `k = 1`), write `c₀ = X 2 * c₀A + c₀B` with `c₀A = pderiv 2 c₀`
and `c₀B = aeval (update X 2 0) c₀`. Then the Wronskian
`W_k := c₀A * pderiv k c₀B - c₀B * pderiv k c₀A` satisfies:
1. `c₀A * pderiv k c₀ = pderiv k c₀A * c₀ + W_k`,
2. `W_k.degreeOf 2 = 0`,
3. `W_k ≠ 0`. -/
theorem nonbinary_exit_wronskian_ne_zero [CharZero K] {c₀ : MvPolynomial (Fin 3) K}
    (hc₀ : Irreducible c₀) (hc₀_d2 : c₀.degreeOf 2 = 1)
    {k : Fin 3} (hk2 : k ≠ 2) (hc₀_dk : 1 ≤ c₀.degreeOf k) :
    let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
    let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
    let W : MvPolynomial (Fin 3) K := c₀A * pderiv k c₀B - c₀B * pderiv k c₀A
    c₀A * pderiv k c₀ = pderiv k c₀A * c₀ + W ∧ W.degreeOf 2 = 0 ∧ W ≠ 0 := by
  intro c₀A c₀B W
  obtain ⟨hdec, hA2, hB2⟩ := affine_decomp_var (2 : Fin 3) (le_of_eq hc₀_d2)
  change c₀ = X 2 * c₀A + c₀B at hdec
  change c₀A.degreeOf 2 = 0 at hA2
  change c₀B.degreeOf 2 = 0 at hB2
  have hA_ne : c₀A ≠ 0 := by
    intro h; rw [h, mul_zero, zero_add] at hdec; rw [hdec] at hc₀_d2; omega
  have hpd_c₀ : pderiv k c₀ = X 2 * pderiv k c₀A + pderiv k c₀B := by
    conv_lhs => rw [hdec]
    rw [map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X, Pi.single_apply]
    simp [hk2.symm]
  have hident : c₀A * pderiv k c₀ = pderiv k c₀A * c₀ + W := by
    rw [hpd_c₀]; conv_rhs => rw [hdec]
    dsimp only [W]; ring
  have hdeg_pderiv : ∀ (Q : MvPolynomial (Fin 3) K), Q.degreeOf 2 = 0 → (pderiv k Q).degreeOf 2 = 0 := by
    intro Q hQ2
    apply Nat.eq_zero_of_le_zero
    rw [degreeOf_le_iff]
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have hle := le_degreeOf_of_mem_support (2 : Fin 3) (mem_support_iff.mpr (left_ne_zero_of_mul hm))
    rw [hQ2] at hle
    simp only [Finsupp.coe_add, Pi.add_apply] at hle
    exact le_trans (Nat.le_add_right _ _) hle
  have hW2 : W.degreeOf 2 = 0 := by
    refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_sub_le _ _ _) (max_le ?_ ?_))
    · refine le_trans (degreeOf_mul_le _ _ _) ?_
      rw [hA2, hdeg_pderiv c₀B hB2]
    · refine le_trans (degreeOf_mul_le _ _ _) ?_
      rw [hB2, hdeg_pderiv c₀A hA2]
  have hW_ne : W ≠ 0 := by
    intro hW0
    rw [hW0, add_zero] at hident
    have hc₀_dvd_prod : c₀ ∣ c₀A * pderiv k c₀ := ⟨pderiv k c₀A, by linear_combination hident⟩
    have hc₀_prime : Prime c₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hc₀
    have hnot_dvd_A : ¬ (c₀ ∣ c₀A) := by
      intro ⟨M, hM⟩
      have hM_ne : M ≠ 0 := by intro h; rw [h, mul_zero] at hM; exact hA_ne hM
      have hmul := degreeOf_mul_eq (n := (2 : Fin 3)) hc₀.ne_zero hM_ne
      rw [← hM, hA2, hc₀_d2] at hmul; omega
    have hc₀_dvd_pd : c₀ ∣ pderiv k c₀ := (hc₀_prime.dvd_or_dvd hc₀_dvd_prod).resolve_left hnot_dvd_A
    -- In `CharZero`, `1 ≤ c₀.degreeOf k` implies `pderiv k c₀ ≠ 0` and `(pderiv k c₀).degreeOf k < c₀.degreeOf k`
    have hpd_ne : pderiv k c₀ ≠ 0 := by
      intro hz
      have hmem : ∃ m ∈ c₀.support, m k = c₀.degreeOf k := by
        have hne : c₀.support.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro he
          have : c₀ = 0 := support_eq_empty.mp he
          rw [this, degreeOf_zero] at hc₀_dk; omega
        obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image c₀.support (fun m => m k) hne
        refine ⟨m, hm, le_antisymm (le_degreeOf_of_mem_support k hm) ?_⟩
        rw [degreeOf_le_iff]; exact hmax
      obtain ⟨m, hm, hmk⟩ := hmem
      have hmk_pos : 0 < m k := by omega
      let m' : Fin 3 →₀ ℕ := m - Finsupp.single k 1
      have hm'_add : m' + Finsupp.single k 1 = m := by
        ext j; simp only [m', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        by_cases hj : j = k
        · subst hj; simp only [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hj]; omega
      have hcoeff := congrArg (fun P => P.coeff m') hz
      rw [show (0 : MvPolynomial (Fin 3) K).coeff m' = 0 from rfl, coeff_pderiv, hm'_add] at hcoeff
      have h2 : c₀.coeff m ≠ 0 := mem_support_iff.mp hm
      exact mul_ne_zero h2 (Nat.cast_add_one_ne_zero (m' k)) hcoeff
    have hpd_lt : (pderiv k c₀).degreeOf k < c₀.degreeOf k := by
      have hle : (pderiv k c₀).degreeOf k ≤ c₀.degreeOf k - 1 := by
        rw [degreeOf_le_iff]
        intro m hm
        rw [mem_support_iff, coeff_pderiv] at hm
        have hsupp := le_degreeOf_of_mem_support k (mem_support_iff.mpr (left_ne_zero_of_mul hm))
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hsupp
        omega
      omega
    obtain ⟨M, hM⟩ := hc₀_dvd_pd
    have hM_ne : M ≠ 0 := by intro h; rw [h, mul_zero] at hM; exact hpd_ne hM
    have hmul := degreeOf_mul_eq (n := k) hc₀.ne_zero hM_ne
    rw [← hM] at hmul; omega
  exact ⟨hident, hW2, hW_ne⟩

set_option maxHeartbeats 400000 in
/-- **Extended nonbinary D1 generic level datum**: extends `nonbinary_d1_generic_levelDatum`
with:
1. Both lower-gradient block sums `s = G 0 + G 1 + G 2` and `e = G 3 + G 4 + G 5` are nonzero
   (equal to `φ_u(p, q)` and `φ_v(p, q)` respectively).
2. Both upper pivot-covector sum laws of equation (2):
   `α₀ + s * (α₄ + α₅ + α₆) = 0` and `s * (α₁ + α₂ + α₃) = e * α₀`. -/
theorem nonbinary_d1_extended_levelDatum [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {ς₂ : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d0 : S₀.degreeOf 0 = 1)
    (hc₀ : Irreducible c₀) (hc₀_d0 : c₀.degreeOf 0 = 1) (hc₀_d1 : 1 ≤ c₀.degreeOf 1)
    (hc₀_d2 : c₀.degreeOf 2 = 1)
    (hς₂_ne : ς₂ ≠ 0) (hassoc : Associated S₀ c₀) :
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
    let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
    let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
    let y : L := -(aeval (![p, q, 0] : Fin 3 → L) c₀B) / (aeval (![p, q, 0] : Fin 3 → L) c₀A)
    let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
    let G : Fin 6 → L := fun k =>
      -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
    let μ : Fin 7 → L := upperLevel7 p q y
    let s : L := G 0 + G 1 + G 2
    let e : L := G 3 + G 4 + G 5
    a ≠ 0 ∧
    aeval (lowerLevel7 x p q) (const7Free R) + y * a = 0 ∧
    (∀ k : Fin 6,
      aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) = -(a * G k)) ∧
    aeval μ (pivot7Free R) = 0 ∧
    aeval μ (pderiv 0 (pivot7Free R)) ≠ 0 ∧
    s ≠ 0 ∧ e ≠ 0 ∧
    aeval μ (pderiv 0 (pivot7Free R)) +
      s * (aeval μ (pderiv 4 (pivot7Free R)) + aeval μ (pderiv 5 (pivot7Free R)) +
        aeval μ (pderiv 6 (pivot7Free R))) = 0 ∧
    s * (aeval μ (pderiv 1 (pivot7Free R)) + aeval μ (pderiv 2 (pivot7Free R)) +
        aeval μ (pderiv 3 (pivot7Free R))) =
      e * aeval μ (pderiv 0 (pivot7Free R)) := by
  intro L emb x p q c₀A c₀B y a G μ s e
  obtain ⟨ha_ne, hsol, hgrad, hup_zero, hα₀⟩ :=
    nonbinary_d1_generic_levelDatum hR hfac hS₀ hS₀_d0 hc₀ hc₀_d0 hc₀_d2 hς₂_ne hassoc
  change a ≠ 0 at ha_ne
  change aeval (lowerLevel7 x p q) (const7Free R) + y * a = 0 at hsol
  change ∀ k : Fin 6, aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
    y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) = -(a * G k) at hgrad
  change aeval μ (pivot7Free R) = 0 at hup_zero
  change aeval μ (pderiv 0 (pivot7Free R)) ≠ 0 at hα₀
  obtain ⟨hdec, hA2, hB2⟩ := affine_decomp_var (2 : Fin 3) (le_of_eq hc₀_d2)
  change c₀ = X 2 * c₀A + c₀B at hdec
  change c₀A.degreeOf 2 = 0 at hA2
  change c₀B.degreeOf 2 = 0 at hB2
  have hA_ne : c₀A ≠ 0 := by
    intro h; rw [h, mul_zero, zero_add] at hdec; rw [hdec] at hc₀_d2; omega
  have hemb_inj : Function.Injective emb := IsFractionRing.injective (MvPolynomial (Fin 3) K) L
  have heval_xpq : ∀ (Q : MvPolynomial (Fin 3) K), Q ≠ 0 → aeval (![x, p, q] : Fin 3 → L) Q ≠ 0 := by
    intro Q hQne
    have hvec : (![x, p, q] : Fin 3 → L) = fun i : Fin 3 => emb (X i) := by
      funext i; fin_cases i <;> rfl
    rw [hvec, aeval_levelField_X]
    exact fun h => hQne (hemb_inj (by rwa [map_zero]))
  have heval_pq : ∀ (Q : MvPolynomial (Fin 3) K), Q.degreeOf 2 = 0 → Q ≠ 0 →
      aeval (![p, q, 0] : Fin 3 → L) Q ≠ 0 := by
    intro Q hQ2 hQne
    let Q2 : MvPolynomial (Fin 2) K := aeval (![X 0, X 1, 0] : Fin 3 → MvPolynomial (Fin 2) K) Q
    have hQ_eq : Q = rename (![0, 1] : Fin 2 → Fin 3) Q2 := by
      rw [rename_eq_aeval_X, aeval_comp_aeval]
      conv_lhs => rw [← aeval_update_zero_of_degreeOf_eq_zero hQ2]
      congr 2; funext i; fin_cases i <;> simp
    have hQ2_ne : Q2 ≠ 0 := by intro h; rw [h, map_zero] at hQ_eq; exact hQne hQ_eq
    have hQ_ren : aeval (![p, q, 0] : Fin 3 → L) Q =
        aeval (![x, p, q] : Fin 3 → L) (rename (![1, 2] : Fin 2 → Fin 3) Q2) := by
      conv_lhs => rw [hQ_eq]
      rw [aeval_rename, aeval_rename]
      congr 2; funext i; fin_cases i <;> rfl
    rw [hQ_ren]
    refine heval_xpq _ ?_
    intro h
    exact hQ2_ne (rename_injective (![1, 2] : Fin 2 → Fin 3)
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all) (by simpa using h))
  have heval_pq2 : ∀ (Q : MvPolynomial (Fin 2) K), Q ≠ 0 → aeval (![p, q] : Fin 2 → L) Q ≠ 0 := by
    intro Q hQne
    have hren : aeval (![p, q] : Fin 2 → L) Q =
        aeval (![x, p, q] : Fin 3 → L) (rename (![1, 2] : Fin 2 → Fin 3) Q) := by
      rw [aeval_rename]; congr 2; funext i; fin_cases i <;> rfl
    rw [hren]
    refine heval_xpq _ ?_
    intro h
    exact hQne (rename_injective (![1, 2] : Fin 2 → Fin 3)
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all) (by simpa using h))
  have hA_ev : aeval (![p, q, 0] : Fin 3 → L) c₀A ≠ 0 := heval_pq c₀A hA2 hA_ne
  have hc₀_zero : aeval (![p, q, y] : Fin 3 → L) c₀ = 0 := by
    rw [hdec, map_add, map_mul, aeval_X,
      aeval_eq_of_degreeOf_eq_zero hA2 (f := ![p, q, y]) (g := ![p, q, 0]) (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj),
      aeval_eq_of_degreeOf_eq_zero hB2 (f := ![p, q, y]) (g := ![p, q, 0]) (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj),
      show (![p, q, y] : Fin 3 → L) 2 = y from rfl]
    dsimp only [y]
    rw [div_mul_cancel₀ _ hA_ev]; ring
  have hcomp_low : (![x, p, q, y] : Fin 4 → L) ∘ levelMap7 = lowerLevel7 x p q := by
    funext i; fin_cases i <;> rfl
  have hcomp_up : (![p, q, y, 0] : Fin 4 → L) ∘ levelMap7 = μ := by
    funext i; fin_cases i <;> rfl
  have hpiv_fac : rename levelMap7 (pivot7Free R) =
      rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀A := by
    rw [← pderiv_3_levelPoly hR, hfac]
    have hpd3_L : pderiv (3 : Fin 4) (rename embLeft S₀) = 0 := by
      rw [pderiv_rename_fin]; exact Finset.sum_eq_zero fun i _ => by fin_cases i <;> simp [embLeft]
    have hpd3_M : pderiv (3 : Fin 4) (rename embMid ς₂) = 0 := by
      rw [pderiv_rename_fin]; exact Finset.sum_eq_zero fun i _ => by fin_cases i <;> simp [embMid]
    have hpd3_R : pderiv (3 : Fin 4) (rename embRight c₀) = rename embRight c₀A := by
      rw [pderiv_rename_fin]
      rw [Finset.sum_eq_single (2 : Fin 3)]
      · simp [embRight, c₀A]
      · intro i _ hi; fin_cases i <;> simp [embRight] at hi ⊢
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Derivation.leibniz, hpd3_L, hpd3_M, hpd3_R, smul_eq_mul, mul_zero, add_zero]
  -- Evaluate `a = S₀(x,p,q) * ς₂(p,q) * c₀A(p,q,0)`
  have ha_val : a = aeval (![x, p, q] : Fin 3 → L) S₀ * aeval (![p, q] : Fin 2 → L) ς₂ *
      aeval (![p, q, 0] : Fin 3 → L) c₀A := by
    have ha_eq : a = aeval (![x, p, q, y] : Fin 4 → L) (rename levelMap7 (pivot7Free R)) := by
      rw [aeval_rename, hcomp_low]
    rw [ha_eq, hpiv_fac, map_mul, map_mul, aeval_rename, aeval_rename, aeval_rename]
    have hL_vec : (![x, p, q, y] : Fin 4 → L) ∘ embLeft = ![x, p, q] := by funext i; fin_cases i <;> rfl
    have hM_vec : (![x, p, q, y] : Fin 4 → L) ∘ embMid = ![p, q] := by funext i; fin_cases i <;> rfl
    have hR_vec : (![x, p, q, y] : Fin 4 → L) ∘ embRight = ![p, q, y] := by funext i; fin_cases i <;> rfl
    rw [hL_vec, hM_vec, hR_vec,
      aeval_eq_of_degreeOf_eq_zero hA2 (f := ![p, q, y]) (g := ![p, q, 0]) (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)]
  have hSς_ne : aeval (![x, p, q] : Fin 3 → L) S₀ * aeval (![p, q] : Fin 2 → L) ς₂ ≠ 0 :=
    mul_ne_zero (heval_xpq S₀ hS₀.ne_zero) (heval_pq2 ς₂ hς₂_ne)
  -- Express `s = -(pderiv 0 c₀)(p,q,y) / c₀A(p,q,0)` via `pderiv 1 (levelPoly R)`
  have hs_eq : s * aeval (![p, q, 0] : Fin 3 → L) c₀A = -aeval (![p, q, y] : Fin 3 → L) (pderiv 0 c₀) := by
    have hpoly := congrArg (pderiv (1 : Fin 4)) (levelPoly_eq_X3_mul_add hR)
    rw [hfac] at hpoly
    have hp1X : pderiv (1 : Fin 4) (X 3 : MvPolynomial (Fin 4) K) = 0 := by simp
    have hp1R : pderiv (1 : Fin 4) (rename embRight c₀) = rename embRight (pderiv 0 c₀) := by
      rw [pderiv_rename_fin]
      rw [Finset.sum_eq_single (0 : Fin 3)]
      · simp [embRight]
      · intro i _ hi; fin_cases i <;> simp [embRight] at hi ⊢
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hp1X, hp1R, pderiv_1_rename_levelMap7,
      mul_zero, add_zero] at hpoly
    have h1 := congrArg (aeval (![x, p, q, y] : Fin 4 → L)) hpoly
    simp only [map_add, map_mul, aeval_X, aeval_rename, hcomp_low] at h1
    have hL_vec : (![x, p, q, y] : Fin 4 → L) ∘ embLeft = ![x, p, q] := by funext i; fin_cases i <;> rfl
    have hM_vec : (![x, p, q, y] : Fin 4 → L) ∘ embMid = ![p, q] := by funext i; fin_cases i <;> rfl
    have hR_vec : (![x, p, q, y] : Fin 4 → L) ∘ embRight = ![p, q, y] := by funext i; fin_cases i <;> rfl
    rw [hL_vec, hM_vec, hR_vec, hc₀_zero, zero_mul, add_zero,
      show (![x, p, q, y] : Fin 4 → L) 3 = y from rfl] at h1
    have hsum_rhs : y * (aeval (lowerLevel7 x p q) (pderiv 1 (pivot7Free R)) +
          aeval (lowerLevel7 x p q) (pderiv 2 (pivot7Free R)) +
          aeval (lowerLevel7 x p q) (pderiv 3 (pivot7Free R))) +
        (aeval (lowerLevel7 x p q) (pderiv 1 (const7Free R)) +
          aeval (lowerLevel7 x p q) (pderiv 2 (const7Free R)) +
          aeval (lowerLevel7 x p q) (pderiv 3 (const7Free R))) = -(a * s) := by
      have hg0 := hgrad 0; have hg1 := hgrad 1; have hg2 := hgrad 2
      change aeval (lowerLevel7 x p q) (pderiv 1 (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv 1 (pivot7Free R)) = -(a * G 0) at hg0
      change aeval (lowerLevel7 x p q) (pderiv 2 (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv 2 (pivot7Free R)) = -(a * G 1) at hg1
      change aeval (lowerLevel7 x p q) (pderiv 3 (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv 3 (pivot7Free R)) = -(a * G 2) at hg2
      dsimp only [s]; linear_combination hg0 + hg1 + hg2
    rw [hsum_rhs, ha_val] at h1
    have hcancel : (aeval (![x, p, q] : Fin 3 → L) S₀ * aeval (![p, q] : Fin 2 → L) ς₂) *
        (s * aeval (![p, q, 0] : Fin 3 → L) c₀A + aeval (![p, q, y] : Fin 3 → L) (pderiv 0 c₀)) = 0 := by
      linear_combination h1
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hcancel).resolve_left hSς_ne)
  -- Express `e = -(pderiv 1 c₀)(p,q,y) / c₀A(p,q,0)` via `pderiv 2 (levelPoly R)`
  have he_eq : e * aeval (![p, q, 0] : Fin 3 → L) c₀A = -aeval (![p, q, y] : Fin 3 → L) (pderiv 1 c₀) := by
    have hpoly := congrArg (pderiv (2 : Fin 4)) (levelPoly_eq_X3_mul_add hR)
    rw [hfac] at hpoly
    have hp2X : pderiv (2 : Fin 4) (X 3 : MvPolynomial (Fin 4) K) = 0 := by simp
    have hp2R : pderiv (2 : Fin 4) (rename embRight c₀) = rename embRight (pderiv 1 c₀) := by
      rw [pderiv_rename_fin]
      rw [Finset.sum_eq_single (1 : Fin 3)]
      · simp [embRight]
      · intro i _ hi; fin_cases i <;> simp [embRight] at hi ⊢
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hp2X, hp2R, pderiv_2_rename_levelMap7,
      mul_zero, add_zero] at hpoly
    have h1 := congrArg (aeval (![x, p, q, y] : Fin 4 → L)) hpoly
    simp only [map_add, map_mul, aeval_X, aeval_rename, hcomp_low] at h1
    have hL_vec : (![x, p, q, y] : Fin 4 → L) ∘ embLeft = ![x, p, q] := by funext i; fin_cases i <;> rfl
    have hM_vec : (![x, p, q, y] : Fin 4 → L) ∘ embMid = ![p, q] := by funext i; fin_cases i <;> rfl
    have hR_vec : (![x, p, q, y] : Fin 4 → L) ∘ embRight = ![p, q, y] := by funext i; fin_cases i <;> rfl
    rw [hL_vec, hM_vec, hR_vec, hc₀_zero, zero_mul, add_zero,
      show (![x, p, q, y] : Fin 4 → L) 3 = y from rfl] at h1
    have hsum_rhs : y * (aeval (lowerLevel7 x p q) (pderiv 4 (pivot7Free R)) +
          aeval (lowerLevel7 x p q) (pderiv 5 (pivot7Free R)) +
          aeval (lowerLevel7 x p q) (pderiv 6 (pivot7Free R))) +
        (aeval (lowerLevel7 x p q) (pderiv 4 (const7Free R)) +
          aeval (lowerLevel7 x p q) (pderiv 5 (const7Free R)) +
          aeval (lowerLevel7 x p q) (pderiv 6 (const7Free R))) = -(a * e) := by
      have hg3 := hgrad 3; have hg4 := hgrad 4; have hg5 := hgrad 5
      change aeval (lowerLevel7 x p q) (pderiv 4 (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv 4 (pivot7Free R)) = -(a * G 3) at hg3
      change aeval (lowerLevel7 x p q) (pderiv 5 (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv 5 (pivot7Free R)) = -(a * G 4) at hg4
      change aeval (lowerLevel7 x p q) (pderiv 6 (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv 6 (pivot7Free R)) = -(a * G 5) at hg5
      dsimp only [e]; linear_combination hg3 + hg4 + hg5
    rw [hsum_rhs, ha_val] at h1
    have hcancel : (aeval (![x, p, q] : Fin 3 → L) S₀ * aeval (![p, q] : Fin 2 → L) ς₂) *
        (e * aeval (![p, q, 0] : Fin 3 → L) c₀A + aeval (![p, q, y] : Fin 3 → L) (pderiv 1 c₀)) = 0 := by
      linear_combination h1
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hcancel).resolve_left hSς_ne)
  -- Nonvanishing of `s` and `e` via `nonbinary_exit_wronskian_ne_zero`
  have hs_ne : s ≠ 0 := by
    obtain ⟨hid0, hW0_d2, hW0_ne⟩ :=
      nonbinary_exit_wronskian_ne_zero hc₀ hc₀_d2 (k := 0) (by decide) (le_of_eq hc₀_d0.symm)
    have hW0_ev : aeval (![p, q, 0] : Fin 3 → L) (c₀A * pderiv 0 c₀B - c₀B * pderiv 0 c₀A) ≠ 0 :=
      heval_pq _ hW0_d2 hW0_ne
    have hev := congrArg (aeval (![p, q, y] : Fin 3 → L)) hid0
    simp only [map_mul, map_add, hc₀_zero, mul_zero, zero_add] at hev
    rw [aeval_eq_of_degreeOf_eq_zero hA2 (f := ![p, q, y]) (g := ![p, q, 0]) (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj),
      aeval_eq_of_degreeOf_eq_zero hW0_d2 (f := ![p, q, y]) (g := ![p, q, 0]) (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)] at hev
    intro hs0
    rw [hs0, zero_mul] at hs_eq
    have hpd0_z : aeval (![p, q, y] : Fin 3 → L) (pderiv 0 c₀) = 0 := neg_eq_zero.mp hs_eq.symm
    rw [hpd0_z, mul_zero] at hev
    exact hW0_ev hev.symm
  have he_ne : e ≠ 0 := by
    obtain ⟨hid1, hW1_d2, hW1_ne⟩ :=
      nonbinary_exit_wronskian_ne_zero hc₀ hc₀_d2 (k := 1) (by decide) hc₀_d1
    have hW1_ev : aeval (![p, q, 0] : Fin 3 → L) (c₀A * pderiv 1 c₀B - c₀B * pderiv 1 c₀A) ≠ 0 :=
      heval_pq _ hW1_d2 hW1_ne
    have hev := congrArg (aeval (![p, q, y] : Fin 3 → L)) hid1
    simp only [map_mul, map_add, hc₀_zero, mul_zero, zero_add] at hev
    rw [aeval_eq_of_degreeOf_eq_zero hA2 (f := ![p, q, y]) (g := ![p, q, 0]) (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj),
      aeval_eq_of_degreeOf_eq_zero hW1_d2 (f := ![p, q, y]) (g := ![p, q, 0]) (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)] at hev
    intro he0
    rw [he0, zero_mul] at he_eq
    have hpd1_z : aeval (![p, q, y] : Fin 3 → L) (pderiv 1 c₀) = 0 := neg_eq_zero.mp he_eq.symm
    rw [hpd1_z, mul_zero] at hev
    exact hW1_ev hev.symm
  -- Upper `α` sum laws: differentiate `hpiv_fac` wrt `X 0`, `X 1`, `X 2` at `![p, q, y, 0]`
  obtain ⟨uS, huS⟩ := hassoc
  have hS_eq : S₀ = c₀ * (uS⁻¹ : (MvPolynomial (Fin 3) K)ˣ) := by
    rw [← huS, mul_assoc, Units.mul_inv, mul_one]
  have hS_zero : aeval (![p, q, y] : Fin 3 → L) S₀ = 0 := by
    rw [hS_eq, map_mul, hc₀_zero, zero_mul]
  have hpdS : ∀ j : Fin 3, aeval (![p, q, y] : Fin 3 → L) (pderiv j S₀) =
      aeval (![p, q, y] : Fin 3 → L) (pderiv j c₀) *
        aeval (![p, q, y] : Fin 3 → L) (uS⁻¹ : (MvPolynomial (Fin 3) K)ˣ).val := fun j => by
    conv_lhs => rw [hS_eq]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hc₀_zero,
      zero_mul, zero_add, mul_comm]
  set K_fac : L := aeval (![p, q, y] : Fin 3 → L) (uS⁻¹ : (MvPolynomial (Fin 3) K)ˣ).val *
      aeval (![q, y] : Fin 2 → L) ς₂ * aeval (![q, y, 0] : Fin 3 → L) c₀A
  have hL_up : (![p, q, y, 0] : Fin 4 → L) ∘ embLeft = ![p, q, y] := by funext i; fin_cases i <;> rfl
  have hM_up : (![p, q, y, 0] : Fin 4 → L) ∘ embMid = ![q, y] := by funext i; fin_cases i <;> rfl
  have hR_up : (![p, q, y, 0] : Fin 4 → L) ∘ embRight = ![q, y, 0] := by funext i; fin_cases i <;> rfl
  have hα0_val : aeval μ (pderiv 0 (pivot7Free R)) =
      aeval (![p, q, y] : Fin 3 → L) (pderiv 0 c₀) * K_fac := by
    have h1 := congrArg (aeval (![p, q, y, 0] : Fin 4 → L)) (congrArg (pderiv (0 : Fin 4)) hpiv_fac)
    rw [pderiv_0_rename_levelMap7] at h1
    have hpd0_L : pderiv (0 : Fin 4) (rename embLeft S₀) = rename embLeft (pderiv 0 S₀) := by
      rw [pderiv_rename_fin]; rw [Finset.sum_eq_single (0 : Fin 3)]
      · simp [embLeft]
      · intro i _ hi; fin_cases i <;> simp [embLeft] at hi ⊢
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Derivation.leibniz, smul_eq_mul, hpd0_L, map_add, map_mul, aeval_rename,
      hcomp_up, hL_up, hM_up, hR_up, hS_zero, zero_mul, zero_add] at h1
    rw [hpdS 0] at h1; dsimp only [K_fac]; linear_combination h1
  have hα123_val : aeval μ (pderiv 1 (pivot7Free R)) + aeval μ (pderiv 2 (pivot7Free R)) +
      aeval μ (pderiv 3 (pivot7Free R)) =
      aeval (![p, q, y] : Fin 3 → L) (pderiv 1 c₀) * K_fac := by
    have h1 := congrArg (aeval (![p, q, y, 0] : Fin 4 → L)) (congrArg (pderiv (1 : Fin 4)) hpiv_fac)
    rw [pderiv_1_rename_levelMap7] at h1
    have hpd1_L : pderiv (1 : Fin 4) (rename embLeft S₀) = rename embLeft (pderiv 1 S₀) := by
      rw [pderiv_rename_fin]; rw [Finset.sum_eq_single (1 : Fin 3)]
      · simp [embLeft]
      · intro i _ hi; fin_cases i <;> simp [embLeft] at hi ⊢
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Derivation.leibniz, smul_eq_mul, hpd1_L, map_add, map_mul, aeval_rename,
      hcomp_up, hL_up, hM_up, hR_up, hS_zero, zero_mul, zero_add] at h1
    rw [hpdS 1] at h1; dsimp only [K_fac]; linear_combination h1
  have hα456_val : aeval μ (pderiv 4 (pivot7Free R)) + aeval μ (pderiv 5 (pivot7Free R)) +
      aeval μ (pderiv 6 (pivot7Free R)) =
      aeval (![p, q, 0] : Fin 3 → L) c₀A * K_fac := by
    have h1 := congrArg (aeval (![p, q, y, 0] : Fin 4 → L)) (congrArg (pderiv (2 : Fin 4)) hpiv_fac)
    rw [pderiv_2_rename_levelMap7] at h1
    have hpd2_L : pderiv (2 : Fin 4) (rename embLeft S₀) = rename embLeft (pderiv 2 S₀) := by
      rw [pderiv_rename_fin]; rw [Finset.sum_eq_single (2 : Fin 3)]
      · simp [embLeft]
      · intro i _ hi; fin_cases i <;> simp [embLeft] at hi ⊢
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Derivation.leibniz, smul_eq_mul, hpd2_L, map_add, map_mul, aeval_rename,
      hcomp_up, hL_up, hM_up, hR_up, hS_zero, zero_mul, zero_add] at h1
    rw [hpdS 2, show pderiv (2 : Fin 3) c₀ = c₀A from rfl,
      aeval_eq_of_degreeOf_eq_zero hA2 (f := ![p, q, y]) (g := ![p, q, 0]) (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)] at h1
    dsimp only [K_fac]; linear_combination h1
  have hα0456 : aeval μ (pderiv 0 (pivot7Free R)) +
      s * (aeval μ (pderiv 4 (pivot7Free R)) + aeval μ (pderiv 5 (pivot7Free R)) +
        aeval μ (pderiv 6 (pivot7Free R))) = 0 := by
    rw [hα0_val, hα456_val]
    have halg : ∀ (s' cA d0 Kf : L), s' * cA = -d0 → d0 * Kf + s' * (cA * Kf) = 0 :=
      fun _ _ _ Kf h => by linear_combination Kf * h
    exact halg s _ _ K_fac hs_eq
  have hα123_eq : s * (aeval μ (pderiv 1 (pivot7Free R)) + aeval μ (pderiv 2 (pivot7Free R)) +
      aeval μ (pderiv 3 (pivot7Free R))) = e * aeval μ (pderiv 0 (pivot7Free R)) := by
    rw [hα123_val, hα0_val]
    have halg : ∀ (s' e' cA d0 d1 Kf : L), cA ≠ 0 → s' * cA = -d0 → e' * cA = -d1 →
        s' * (d1 * Kf) = e' * (d0 * Kf) := fun s' e' cA d0 d1 Kf hcA h1 h2 => by
      have hm : (s' * (d1 * Kf) - e' * (d0 * Kf)) * cA = 0 := by
        linear_combination d1 * Kf * h1 - d0 * Kf * h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hcA)
    exact halg s e _ _ _ K_fac hA_ev hs_eq he_eq
  exact ⟨ha_ne, hsol, hgrad, hup_zero, hα₀, hs_ne, he_ne, hα0456, hα123_eq⟩

/-! ## Section 2: Direct polynomial upper-surface identities for `C = B + a₄ * A` -/

/-- **Direct nonbinary D1 upper-surface identities (equations (4)–(5))**:
with `a₄ = φ(q, y) = -c₀B(q, y, 0) / c₀A(q, y, 0)` frozen and `C = B + a₄ * A`, proves DIRECTLY
from the polynomial level factorization (never restricting rational `G_i` to the singular upper
locus):
1. `B(μ) = 0` (hence `C(μ) = 0`),
2. `(C₁)₀ = ∂₀ B(μ) + a₄ * ∂₀ A(μ) = 0`,
3. `∑_{m=1}^3 (∂₀ ∂_m B + a₄ * ∂₀ ∂_m A)(μ) = -(α₀ * φ_u(q, y)) ≠ 0`,
   where `φ_u(q, y) = -(pderiv 0 c₀)(q, y, a₄) / c₀A(q, y, 0) ≠ 0`. -/
theorem nonbinary_d1_upper_C_identities [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {ς₂ : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d0 : S₀.degreeOf 0 = 1)
    (hc₀ : Irreducible c₀) (hc₀_d0 : c₀.degreeOf 0 = 1) (hc₀_d2 : c₀.degreeOf 2 = 1)
    (hς₂_ne : ς₂ ≠ 0) (hassoc : Associated S₀ c₀) :
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let p : L := emb (X 1); let q : L := emb (X 2)
    let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
    let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
    let y : L := -(aeval (![p, q, 0] : Fin 3 → L) c₀B) / (aeval (![p, q, 0] : Fin 3 → L) c₀A)
    let a₄ : L := -(aeval (![q, y, 0] : Fin 3 → L) c₀B) / (aeval (![q, y, 0] : Fin 3 → L) c₀A)
    let μ : Fin 7 → L := upperLevel7 p q y
    let φu_qy : L := -(aeval (![q, y, a₄] : Fin 3 → L) (pderiv 0 c₀)) / (aeval (![q, y, 0] : Fin 3 → L) c₀A)
    aeval μ (const7Free R) = 0 ∧
    aeval μ (pderiv 0 (const7Free R)) + a₄ * aeval μ (pderiv 0 (pivot7Free R)) = 0 ∧
    φu_qy ≠ 0 ∧
    (aeval μ (pderiv 0 (pderiv 1 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 1 (pivot7Free R)))) +
      (aeval μ (pderiv 0 (pderiv 2 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 2 (pivot7Free R)))) +
      (aeval μ (pderiv 0 (pderiv 3 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 3 (pivot7Free R)))) =
      -(aeval μ (pderiv 0 (pivot7Free R)) * φu_qy) ∧
    (aeval μ (pderiv 0 (pderiv 1 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 1 (pivot7Free R)))) +
      (aeval μ (pderiv 0 (pderiv 2 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 2 (pivot7Free R)))) +
      (aeval μ (pderiv 0 (pderiv 3 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 3 (pivot7Free R)))) ≠ 0 := by
  intro L emb p q c₀A c₀B y a₄ μ φu_qy
  obtain ⟨_, _, _, hupA, hα₀⟩ :=
    nonbinary_d1_generic_levelDatum hR hfac hS₀ hS₀_d0 hc₀ hc₀_d0 hc₀_d2 hς₂_ne hassoc
  change aeval μ (pivot7Free R) = 0 at hupA
  change aeval μ (pderiv 0 (pivot7Free R)) ≠ 0 at hα₀
  obtain ⟨hdec, hA2, hB2⟩ := affine_decomp_var (2 : Fin 3) (le_of_eq hc₀_d2)
  change c₀ = X 2 * c₀A + c₀B at hdec
  change c₀A.degreeOf 2 = 0 at hA2
  change c₀B.degreeOf 2 = 0 at hB2
  have hA_ne : c₀A ≠ 0 := by
    intro h; rw [h, mul_zero, zero_add] at hdec; rw [hdec] at hc₀_d2; omega
  -- Helper: any nonzero `Q : MvPolynomial (Fin 3) K` with `Q.degreeOf 2 = 0` is nonzero at `![q, y, 0]`
  have heval_qy : ∀ (Q : MvPolynomial (Fin 3) K), Q.degreeOf 2 = 0 → Q ≠ 0 →
      aeval (![q, y, 0] : Fin 3 → L) Q ≠ 0 := by
    intro Q hQ2 hQne
    let Q2 : MvPolynomial (Fin 2) K := aeval (![X 0, X 1, 0] : Fin 3 → MvPolynomial (Fin 2) K) Q
    have hQ_eq : Q = rename (![0, 1] : Fin 2 → Fin 3) Q2 := by
      rw [rename_eq_aeval_X, aeval_comp_aeval]
      conv_lhs => rw [← aeval_update_zero_of_degreeOf_eq_zero hQ2]
      congr 2; funext i; fin_cases i <;> simp
    have hQ2_ne : Q2 ≠ 0 := by intro h; rw [h, map_zero] at hQ_eq; exact hQne hQ_eq
    rw [hQ_eq, aeval_rename]
    have hv : (![q, y, 0] : Fin 3 → L) ∘ ![0, 1] = ![q, y] := by funext i; fin_cases i <;> rfl
    rw [hv]
    exact aeval_nonbinary_exit_ne_zero hc₀ hc₀_d0 hc₀_d2 hQ2_ne
  have hA_qy : aeval (![q, y, 0] : Fin 3 → L) c₀A ≠ 0 := heval_qy c₀A hA2 hA_ne
  have hc₀_qy_zero : aeval (![q, y, a₄] : Fin 3 → L) c₀ = 0 := by
    rw [hdec, map_add, map_mul, aeval_X,
      aeval_eq_of_degreeOf_eq_zero hA2 (f := ![q, y, a₄]) (g := ![q, y, 0]) (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj),
      aeval_eq_of_degreeOf_eq_zero hB2 (f := ![q, y, a₄]) (g := ![q, y, 0]) (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj),
      show (![q, y, a₄] : Fin 3 → L) 2 = a₄ from rfl]
    dsimp only [a₄]
    rw [div_mul_cancel₀ _ hA_qy]; ring
  have hcomp_up4 : (![p, q, y, a₄] : Fin 4 → L) ∘ levelMap7 = μ := by
    funext i; fin_cases i <;> rfl
  have hL_up4 : (![p, q, y, a₄] : Fin 4 → L) ∘ embLeft = ![p, q, y] := by funext i; fin_cases i <;> rfl
  have hM_up4 : (![p, q, y, a₄] : Fin 4 → L) ∘ embMid = ![q, y] := by funext i; fin_cases i <;> rfl
  have hR_up4 : (![p, q, y, a₄] : Fin 4 → L) ∘ embRight = ![q, y, a₄] := by funext i; fin_cases i <;> rfl
  -- 1. `B(μ) = 0`
  have hupB : aeval μ (const7Free R) = 0 := by
    have h1 := congrArg (aeval (![p, q, y, a₄] : Fin 4 → L)) (levelPoly_eq_X3_mul_add hR)
    rw [hfac] at h1
    simp only [map_mul, map_add, aeval_X, aeval_rename, hcomp_up4, hR_up4, hc₀_qy_zero, mul_zero,
      hupA, zero_add] at h1
    exact h1.symm
  -- Polynomial identity `pderiv 0 (levelPoly R)`
  have hpd0_poly : X 3 * rename levelMap7 (pderiv 0 (pivot7Free R)) +
      rename levelMap7 (pderiv 0 (const7Free R)) =
      rename embLeft (pderiv 0 S₀) * rename embMid ς₂ * rename embRight c₀ := by
    have h1 := congrArg (pderiv (0 : Fin 4)) (levelPoly_eq_X3_mul_add hR)
    rw [hfac] at h1
    have hX3 : pderiv (0 : Fin 4) (X 3 : MvPolynomial (Fin 4) K) = 0 := by simp
    have hpd0_L : pderiv (0 : Fin 4) (rename embLeft S₀) = rename embLeft (pderiv 0 S₀) := by
      rw [pderiv_rename_fin]; rw [Finset.sum_eq_single (0 : Fin 3)]
      · simp [embLeft]
      · intro i _ hi; fin_cases i <;> simp [embLeft] at hi ⊢
      · intro h; exact absurd (Finset.mem_univ _) h
    have hpd0_M : pderiv (0 : Fin 4) (rename embMid ς₂) = 0 := by
      rw [pderiv_rename_fin]; exact Finset.sum_eq_zero fun i _ => by fin_cases i <;> simp [embMid]
    have hpd0_R : pderiv (0 : Fin 4) (rename embRight c₀) = 0 := by
      rw [pderiv_rename_fin]; exact Finset.sum_eq_zero fun i _ => by fin_cases i <;> simp [embRight]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hX3, hpd0_L, hpd0_M, hpd0_R,
      pderiv_0_rename_levelMap7, mul_zero, add_zero, zero_add] at h1
    linear_combination -h1
  -- 2. `(C₁)₀ = 0`
  have hC1_0 : aeval μ (pderiv 0 (const7Free R)) + a₄ * aeval μ (pderiv 0 (pivot7Free R)) = 0 := by
    have h1 := congrArg (aeval (![p, q, y, a₄] : Fin 4 → L)) hpd0_poly
    simp only [map_add, map_mul, aeval_X, aeval_rename, hcomp_up4, hR_up4, hc₀_qy_zero, mul_zero] at h1
    rw [show (![p, q, y, a₄] : Fin 4 → L) 3 = a₄ from rfl] at h1
    linear_combination h1
  -- 3. `φu_qy ≠ 0` via `nonbinary_exit_wronskian_ne_zero` + `heval_qy`
  have hφu_ne : φu_qy ≠ 0 := by
    obtain ⟨hid0, hW0_d2, hW0_ne⟩ :=
      nonbinary_exit_wronskian_ne_zero hc₀ hc₀_d2 (k := 0) (by decide) (le_of_eq hc₀_d0.symm)
    have hW0_ev : aeval (![q, y, 0] : Fin 3 → L) (c₀A * pderiv 0 c₀B - c₀B * pderiv 0 c₀A) ≠ 0 :=
      heval_qy _ hW0_d2 hW0_ne
    have hev := congrArg (aeval (![q, y, a₄] : Fin 3 → L)) hid0
    simp only [map_mul, map_add, hc₀_qy_zero, mul_zero, zero_add] at hev
    rw [aeval_eq_of_degreeOf_eq_zero hA2 (f := ![q, y, a₄]) (g := ![q, y, 0]) (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj),
      aeval_eq_of_degreeOf_eq_zero hW0_d2 (f := ![q, y, a₄]) (g := ![q, y, 0]) (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)] at hev
    have hpd0_ne : aeval (![q, y, a₄] : Fin 3 → L) (pderiv 0 c₀) ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hev; exact hW0_ev hev.symm
    exact div_ne_zero (neg_ne_zero.mpr hpd0_ne) hA_qy
  -- Compute `α₀ = (∂₀ S₀)(p,q,y) * ς₂(q,y) * c₀A(q,y,0)` directly from `pderiv 3 hpd0_poly`
  have hα0_val : aeval μ (pderiv 0 (pivot7Free R)) =
      aeval (![p, q, y] : Fin 3 → L) (pderiv 0 S₀) * aeval (![q, y] : Fin 2 → L) ς₂ *
        aeval (![q, y, 0] : Fin 3 → L) c₀A := by
    have h3 := congrArg (pderiv (3 : Fin 4)) hpd0_poly
    have hpd3_ren : ∀ Q : MvPolynomial (Fin 7) K, pderiv (3 : Fin 4) (rename levelMap7 Q) = 0 := by
      intro Q; rw [pderiv_rename_fin]; exact Finset.sum_eq_zero fun i _ => by fin_cases i <;> simp [levelMap7]
    have hpd3_L : pderiv (3 : Fin 4) (rename embLeft (pderiv 0 S₀)) = 0 := by
      rw [pderiv_rename_fin]; exact Finset.sum_eq_zero fun i _ => by fin_cases i <;> simp [embLeft]
    have hpd3_M : pderiv (3 : Fin 4) (rename embMid ς₂) = 0 := by
      rw [pderiv_rename_fin]; exact Finset.sum_eq_zero fun i _ => by fin_cases i <;> simp [embMid]
    have hpd3_R : pderiv (3 : Fin 4) (rename embRight c₀) = rename embRight c₀A := by
      rw [pderiv_rename_fin]; rw [Finset.sum_eq_single (2 : Fin 3)]
      · simp [embRight, c₀A]
      · intro i _ hi; fin_cases i <;> simp [embRight] at hi ⊢
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X_self, hpd3_ren, hpd3_L, hpd3_M,
      hpd3_R, mul_one, mul_zero, add_zero, zero_add] at h3
    have h3ev := congrArg (aeval (![p, q, y, a₄] : Fin 4 → L)) h3
    simp only [map_mul, aeval_rename, hcomp_up4, hL_up4, hM_up4, hR_up4] at h3ev
    rw [aeval_eq_of_degreeOf_eq_zero hA2 (f := ![q, y, a₄]) (g := ![q, y, 0]) (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)] at h3ev
    exact h3ev
  -- 4. Differentiate `hpd0_poly` wrt `X 1` and evaluate at `![p, q, y, a₄]`!
  have hquad : (aeval μ (pderiv 0 (pderiv 1 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 1 (pivot7Free R)))) +
      (aeval μ (pderiv 0 (pderiv 2 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 2 (pivot7Free R)))) +
      (aeval μ (pderiv 0 (pderiv 3 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 3 (pivot7Free R)))) =
      -(aeval μ (pderiv 0 (pivot7Free R)) * φu_qy) := by
    have h1 := congrArg (pderiv (1 : Fin 4)) hpd0_poly
    have hp1X : pderiv (1 : Fin 4) (X 3 : MvPolynomial (Fin 4) K) = 0 := by simp
    have hp1R : pderiv (1 : Fin 4) (rename embRight c₀) = rename embRight (pderiv 0 c₀) := by
      rw [pderiv_rename_fin]; rw [Finset.sum_eq_single (0 : Fin 3)]
      · simp [embRight]
      · intro i _ hi; fin_cases i <;> simp [embRight] at hi ⊢
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [map_add, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hp1X, mul_zero, add_zero, hp1R, pderiv_1_rename_levelMap7,
      pderiv_1_rename_levelMap7] at h1
    have hev := congrArg (aeval (![p, q, y, a₄] : Fin 4 → L)) h1
    simp only [map_add, map_mul, aeval_X, aeval_rename, hcomp_up4, hL_up4, hM_up4, hR_up4,
      hc₀_qy_zero, zero_mul, add_zero, pderiv_comm_fin (1 : Fin 7) 0, pderiv_comm_fin (2 : Fin 7) 0,
      pderiv_comm_fin (3 : Fin 7) 0] at hev
    rw [show (![p, q, y, a₄] : Fin 4 → L) 3 = a₄ from rfl] at hev
    have hrhs : aeval (![p, q, y] : Fin 3 → L) (pderiv 0 S₀) * aeval (![q, y] : Fin 2 → L) ς₂ *
        aeval (![q, y, a₄] : Fin 3 → L) (pderiv 0 c₀) =
        -(aeval μ (pderiv 0 (pivot7Free R)) * φu_qy) := by
      rw [hα0_val]; dsimp only [φu_qy]
      have halg : ∀ (A B cA d0 : L), cA ≠ 0 → A * B * d0 = -(A * B * cA * (-d0 / cA)) :=
        fun A B cA d0 hcA => by
          rw [show -(A * B * cA * (-d0 / cA)) = A * B * (cA * (d0 / cA)) by ring, mul_div_cancel₀ _ hcA]
      exact halg _ _ _ _ hA_qy
    linear_combination hev + hrhs
  exact ⟨hupB, hC1_0, hφu_ne, hquad, by rw [hquad]; exact neg_ne_zero.mpr (mul_ne_zero hα₀ hφu_ne)⟩

/-! ## Section 3: Block-scaling covariance of the finite jet algebra -/

section BlockScaling

variable {L : Type*} [Field L]

/-- Normalized gradient `G'` with `G' 0 + G' 1 + G' 2 = 1` and `G' 3 + G' 4 + G' 5 = 1`. -/
def normGrad (G : Fin 6 → L) (s e : L) : Fin 6 → L :=
  ![G 0 / s, G 1 / s, G 2 / s, G 3 / e, G 4 / e, G 5 / e]

/-- Normalized upper pivot covector `α'` with `α' 0 = 1`, `α' 1 + α' 2 + α' 3 = 1`,
`α' 4 + α' 5 + α' 6 = -1`. -/
def normAlpha (α : Fin 7 → L) (s e : L) : Fin 7 → L :=
  ![1, (s / e) * α 1 / α 0, (s / e) * α 2 / α 0, (s / e) * α 3 / α 0,
    s * α 4 / α 0, s * α 5 / α 0, s * α 6 / α 0]

/-- Source block-scaling on `Fin 10 → L`: divides singletons `{0..3}` by `s` and pairs `{4..9}` by `e`. -/
def blockSrcScale (s e : L) (v : Fin 10 → L) : Fin 10 → L :=
  fun j => if j.val < 4 then s⁻¹ * v j else e⁻¹ * v j

/-- Diagonal target scaling coefficients `D = diag(s⁻¹, e⁻¹, e⁻¹, e⁻¹, 1, 1, 1)`. -/
def blockTgtDiag (s e : L) : Fin 7 → L :=
  ![s⁻¹, e⁻¹, e⁻¹, e⁻¹, 1, 1, 1]

/-- Target diagonal scaling on `Fin 7 → L`: `w ↦ (s⁻¹ w₀, e⁻¹ w₁, e⁻¹ w₂, e⁻¹ w₃, w₄, w₅, w₆)`. -/
def blockTgtScale (s e : L) (w : Fin 7 → L) : Fin 7 → L :=
  fun i => blockTgtDiag s e i * w i

lemma normGrad_sums {G : Fin 6 → L} {s e : L} (hs : s ≠ 0) (he : e ≠ 0)
    (hs_eq : G 0 + G 1 + G 2 = s) (he_eq : G 3 + G 4 + G 5 = e) :
    normGrad G s e 0 + normGrad G s e 1 + normGrad G s e 2 = 1 ∧
    normGrad G s e 3 + normGrad G s e 4 + normGrad G s e 5 = 1 := by
  constructor
  · simp only [normGrad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← add_div, ← add_div, hs_eq, div_self hs]
  · simp only [normGrad, Matrix.cons_val]
    rw [← add_div, ← add_div, he_eq, div_self he]

lemma normAlpha_sums {α : Fin 7 → L} {s e : L} (_hs : s ≠ 0) (he : e ≠ 0) (hα₀ : α 0 ≠ 0)
    (h0456 : α 0 + s * (α 4 + α 5 + α 6) = 0)
    (h123 : s * (α 1 + α 2 + α 3) = e * α 0) :
    normAlpha α s e 0 = 1 ∧
    normAlpha α s e 1 + normAlpha α s e 2 + normAlpha α s e 3 = 1 ∧
    normAlpha α s e 4 + normAlpha α s e 5 + normAlpha α s e 6 = -1 := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [normAlpha, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [he, hα₀]
    linear_combination h123
  · simp only [normAlpha, Matrix.cons_val]
    field_simp [hα₀]
    linear_combination h0456

/-- **Exact block-scaling covariance of `upperJetMap`**:
`upperJetMap G u (blockSrcScale s e v) = blockTgtScale s e (upperJetMap (normGrad G s e) u v)`. -/
theorem upperJetMap_blockSrcScale (G : Fin 6 → L) {s e : L} (hs : s ≠ 0) (he : e ≠ 0)
    (u : Fin 4) (v : Fin 10 → L) :
    upperJetMap G u (blockSrcScale s e v) =
      blockTgtScale s e (upperJetMap (normGrad G s e) u v) := by
  funext i
  fin_cases u <;> fin_cases i <;>
    simp [upperJetMap, lowerOutJet, blockSrcScale, blockTgtScale, blockTgtDiag, normGrad] <;>
    field_simp [hs, he]

/-- Determinant covariance: `(upperJetMatrix (normGrad G s e) u σ).det ≠ 0` implies
`(upperJetMatrix G u σ).det ≠ 0`. -/
theorem upperJetMatrix_det_ne_zero_of_normGrad (G : Fin 6 → L) {s e : L} (hs : s ≠ 0) (he : e ≠ 0)
    (u : Fin 4) (σ : Fin 7 → Fin 10)
    (hdet : (upperJetMatrix (normGrad G s e) u σ).det ≠ 0) :
    (upperJetMatrix G u σ).det ≠ 0 := by
  let c : Fin 7 → L := fun r => if (σ r).val < 4 then s else e
  have hcol : ∀ i r : Fin 7,
      upperJetMatrix G u σ i r =
        blockTgtDiag s e i * upperJetMatrix (normGrad G s e) u σ i r * c r := by
    intro i r
    have hpi : Pi.single (σ r) (1 : L) = c r • blockSrcScale s e (Pi.single (σ r) 1) := by
      funext j
      simp only [Pi.smul_apply, smul_eq_mul, blockSrcScale, Pi.single_apply]
      by_cases hj : j = σ r
      · subst hj; dsimp only [c]; split_ifs <;> simp [hs, he]
      · simp [hj]
    have hsm := upperJetMap_smul G u (c r) (blockSrcScale s e (Pi.single (σ r) 1))
    have h1 := congrFun (hsm.symm.trans (congrArg (upperJetMap G u) hpi.symm)) i
    rw [upperJetMap_blockSrcScale G hs he u] at h1
    simp only [upperJetMatrix, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, blockTgtScale] at h1 ⊢
    rw [← h1]; ring
  have hmat : upperJetMatrix G u σ =
      Matrix.diagonal (blockTgtDiag s e) * upperJetMatrix (normGrad G s e) u σ * Matrix.diagonal c := by
    ext i r
    simp [Matrix.mul_apply, Matrix.diagonal_apply, hcol i r]
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have hd1 : ∏ i : Fin 7, blockTgtDiag s e i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by
      fin_cases i <;> simp [blockTgtDiag, inv_ne_zero hs, inv_ne_zero he]
  have hd2 : ∏ r : Fin 7, c r ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ => by dsimp only [c]; split_ifs <;> assumption
  exact mul_ne_zero (mul_ne_zero hd1 hdet) hd2

/-- Exact pivot-pullback covariance under block scaling:
`∑ i, α i * upperJetMap G k (blockSrcScale s e v) i =
  (α 0 / s) * ∑ i, normAlpha α s e i * upperJetMap (normGrad G s e) k v i`. -/
theorem pivot_pullback_blockSrcScale (G : Fin 6 → L) (α : Fin 7 → L)
    {s e : L} (hs : s ≠ 0) (he : e ≠ 0) (hα₀ : α 0 ≠ 0)
    (k : Fin 4) (v : Fin 10 → L) :
    ∑ i : Fin 7, α i * upperJetMap G k (blockSrcScale s e v) i =
      (α 0 / s) * ∑ i : Fin 7, normAlpha α s e i * upperJetMap (normGrad G s e) k v i := by
  rw [upperJetMap_blockSrcScale G hs he k v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  fin_cases i <;>
    simp [blockTgtScale, blockTgtDiag, normAlpha] <;>
    field_simp [hs, he, hα₀]

/-- Exact linear-form covariance under block scaling:
with `L' i := blockTgtDiag s e i * L₀ i`,
`∑ i, L₀ i * upperJetMap G k (blockSrcScale s e v) i = ∑ i, L' i * upperJetMap (normGrad G s e) k v i`. -/
theorem linear_pullback_blockSrcScale (G : Fin 6 → L) (L₀ : Fin 7 → L)
    {s e : L} (hs : s ≠ 0) (he : e ≠ 0) (k : Fin 4) (v : Fin 10 → L) :
    ∑ i : Fin 7, upperJetMap G k (blockSrcScale s e v) i * L₀ i =
      ∑ i : Fin 7, (blockTgtDiag s e i * L₀ i) * upperJetMap (normGrad G s e) k v i := by
  rw [upperJetMap_blockSrcScale G hs he k v]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [blockTgtScale]; ring

/-- Exact quadratic-form covariance under block scaling:
with `Q' i j := blockTgtDiag s e i * blockTgtDiag s e j * Q₀ i j`,
`∑ i, ∑ j, upperJetMap G k (blockSrcScale s e v) i * upperJetMap G k (blockSrcScale s e v) j * Q₀ i j =
  ∑ i, ∑ j, upperJetMap (normGrad G s e) k v i * upperJetMap (normGrad G s e) k v j * Q' i j`. -/
theorem quad_pullback_blockSrcScale (G : Fin 6 → L) (Q₀ : Fin 7 → Fin 7 → L)
    {s e : L} (hs : s ≠ 0) (he : e ≠ 0) (k : Fin 4) (v : Fin 10 → L) :
    ∑ i : Fin 7, ∑ j : Fin 7,
        upperJetMap G k (blockSrcScale s e v) i * upperJetMap G k (blockSrcScale s e v) j * Q₀ i j =
      ∑ i : Fin 7, ∑ j : Fin 7,
        upperJetMap (normGrad G s e) k v i * upperJetMap (normGrad G s e) k v j *
          (blockTgtDiag s e i * blockTgtDiag s e j * Q₀ i j) := by
  rw [upperJetMap_blockSrcScale G hs he k v]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [blockTgtScale]; ring

end BlockScaling

/-! ## Section 4: Named finite-certificate hypotheses & consumer for `D1NonbinaryExitExcluded` -/

/-- The seven normalized first-jet points of `docs/conjectures/o2-d1-direct-second-jet-astra-2026-11-26.md` §3:
the real row plus the three `t^2 = -1` families (A, B, C). -/
def D1DirectSevenPointRow {L : Type*} [Field L] (G' : Fin 6 → L) (α' : Fin 7 → L) : Prop :=
  -- Real row
  (G' = ![1, -1, 1, 0, 1, 0] ∧ α' = ![1, 0, 1, 0, -1, 1, -1]) ∨
  -- Row A (t^2 = -1)
  (∃ t : L, t ^ 2 = -1 ∧ G' = ![-t, 1, t, -t, 1, t] ∧ α' = ![1, -t, 1, t, t, -1, -t]) ∨
  -- Row B (t^2 = -1)
  (∃ t : L, t ^ 2 = -1 ∧ G' = ![-t, t, 1, 1, -t, t] ∧ α' = ![1, -t, t, 1, -1, t, -t]) ∨
  -- Row C (t^2 = -1)
  (∃ t : L, t ^ 2 = -1 ∧ G' = ![1, t, -t, t, -t, 1] ∧ α' = ![1, 1, t, -t, -t, t, -1])

/-- **Finite certificate 1 (Normalized dominance)**:
whenever `G' : Fin 6 → L` has both block sums equal to `1`, at least one ordered upper map
`upperJetMap G' u` has a nonzero 7×7 minor. -/
def D1DirectDominanceCert (L : Type*) [Field L] : Prop :=
  ∀ G' : Fin 6 → L,
    G' 0 + G' 1 + G' 2 = 1 →
    G' 3 + G' 4 + G' 5 = 1 →
    ∃ (u : Fin 4) (e : Fin 7 ↪ Fin 10), (upperJetMatrix G' u e).det ≠ 0

/-- **Finite certificate 2 (Seven-point first-jet coverage)**:
whenever `(G', α')` satisfies the normalized sum laws and all 2×2 minors of the four pivot
pullbacks `α' ∘ V_{G', k}` vanish, `(G', α')` is one of the seven points in `D1DirectSevenPointRow`. -/
def D1DirectCoverageCert (L : Type*) [Field L] : Prop :=
  ∀ (G' : Fin 6 → L) (α' : Fin 7 → L),
    G' 0 + G' 1 + G' 2 = 1 →
    G' 3 + G' 4 + G' 5 = 1 →
    α' 0 = 1 →
    α' 1 + α' 2 + α' 3 = 1 →
    α' 4 + α' 5 + α' 6 = -1 →
    (∀ (u k : Fin 4) (v₁ v₂ : Fin 10 → L),
      (∑ i : Fin 7, α' i * upperJetMap G' u v₁ i) *
        (∑ i : Fin 7, α' i * upperJetMap G' k v₂ i) =
      (∑ i : Fin 7, α' i * upperJetMap G' u v₂ i) *
        (∑ i : Fin 7, α' i * upperJetMap G' k v₁ i)) →
    D1DirectSevenPointRow G' α'

/-- **Finite certificate 3 (Linear numerator kernel triviality at all seven points)**:
for every `(G', α')` in `D1DirectSevenPointRow`, any linear form `L' : Fin 7 → L` with `L' 0 = 0`
whose pullbacks satisfy all 6 pairwise crosses with `α'` must vanish identically. -/
def D1DirectLinearKernelCert (L : Type*) [Field L] : Prop :=
  ∀ (G' : Fin 6 → L) (α' : Fin 7 → L),
    D1DirectSevenPointRow G' α' →
    ∀ L' : Fin 7 → L,
      L' 0 = 0 →
      (∀ (u k : Fin 4) (v : Fin 10 → L),
        (∑ i : Fin 7, L' i * upperJetMap G' u v i) *
          (∑ i : Fin 7, α' i * upperJetMap G' k v i) =
        (∑ i : Fin 7, L' i * upperJetMap G' k v i) *
          (∑ i : Fin 7, α' i * upperJetMap G' u v i)) →
      ∀ i : Fin 7, L' i = 0

/-- **Finite certificate 4 (Multiaffine quadratic numerator kernel triviality at all seven points)**:
for every `(G', α')` in `D1DirectSevenPointRow`, any symmetric zero-diagonal matrix `Q' : Fin 7 → Fin 7 → L`
(representing a 21-coefficient multiaffine homogeneous quadratic form) whose pullbacks satisfy all
6 pairwise crosses with `α'` must vanish identically. -/
def D1DirectQuadKernelCert (L : Type*) [Field L] : Prop :=
  ∀ (G' : Fin 6 → L) (α' : Fin 7 → L),
    D1DirectSevenPointRow G' α' →
    ∀ Q' : Fin 7 → Fin 7 → L,
      (∀ i : Fin 7, Q' i i = 0) →
      (∀ i j : Fin 7, Q' i j = Q' j i) →
      (∀ (u k : Fin 4) (v : Fin 10 → L),
        (∑ i : Fin 7, ∑ j : Fin 7,
            upperJetMap G' u v i * upperJetMap G' u v j * Q' i j) *
          (∑ i : Fin 7, α' i * upperJetMap G' k v i) =
        (∑ i : Fin 7, ∑ j : Fin 7,
            upperJetMap G' k v i * upperJetMap G' k v j * Q' i j) *
          (∑ i : Fin 7, α' i * upperJetMap G' u v i)) →
      ∀ i j : Fin 7, Q' i j = 0

/-- **Direct second-jet consumer for `D1NonbinaryExitExcluded`**:
given the four explicit finite algebraic certificates over `LevelField K`, discharges
`D1NonbinaryExitExcluded K` completely (bypassing Theorem 127.2 / H1 / H3). -/
theorem d1NonbinaryExitExcluded_of_direct_certs [CharZero K]
    (hDom : D1DirectDominanceCert (LevelField K))
    (hCov : D1DirectCoverageCert (LevelField K))
    (hLin : D1DirectLinearKernelCert (LevelField K))
    (hQuad : D1DirectQuadKernelCert (LevelField K)) :
    D1NonbinaryExitExcluded K := by
  intro R S₀ c₀ ς₂ hGood _hsp _hnR _hnRev hfac hS₀ hS₀_d0 hc₀ hc₀_d0 hc₀_d1_ge _hc₀_d1_le hc₀_d2
    hς₂_ne hassoc _hς0 _hς1
  set L := LevelField K
  set emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
  set x : L := emb (X 0); set p : L := emb (X 1); set q : L := emb (X 2)
  set c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
  set c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
  set y : L := -(aeval (![p, q, 0] : Fin 3 → L) c₀B) / (aeval (![p, q, 0] : Fin 3 → L) c₀A)
  set a₄ : L := -(aeval (![q, y, 0] : Fin 3 → L) c₀B) / (aeval (![q, y, 0] : Fin 3 → L) c₀A)
  set a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
  set G : Fin 6 → L := fun k =>
    -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
      y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
  set μ : Fin 7 → L := upperLevel7 p q y
  set s : L := G 0 + G 1 + G 2
  set e : L := G 3 + G 4 + G 5
  set α : Fin 7 → L := fun i => aeval μ (pderiv i (pivot7Free R))
  -- Step 1: Extended generic level datum (`s ≠ 0, e ≠ 0`, `α₀ ≠ 0`, upper `α` sum laws)
  obtain ⟨ha_ne, hsol, hgrad, hupA, hα₀, hs_ne, he_ne, hα0456, hα123⟩ :=
    nonbinary_d1_extended_levelDatum hGood.1 hfac hS₀ hS₀_d0 hc₀ hc₀_d0 hc₀_d1_ge hc₀_d2 hς₂_ne hassoc
  change a ≠ 0 at ha_ne
  change aeval (lowerLevel7 x p q) (const7Free R) + y * a = 0 at hsol
  change ∀ k : Fin 6, aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
    y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) = -(a * G k) at hgrad
  change aeval (upperLevel7 p q y) (pivot7Free R) = 0 at hupA
  change α 0 ≠ 0 at hα₀
  change s ≠ 0 at hs_ne
  change e ≠ 0 at he_ne
  change α 0 + s * (α 4 + α 5 + α 6) = 0 at hα0456
  change s * (α 1 + α 2 + α 3) = e * α 0 at hα123
  -- Step 2: Direct polynomial upper-surface identities for `C = B + a₄ * A`
  obtain ⟨hupB, hC1_0, _, _, hquad_ne⟩ :=
    nonbinary_d1_upper_C_identities hGood.1 hfac hS₀ hS₀_d0 hc₀ hc₀_d0 hc₀_d2 hς₂_ne hassoc
  change aeval (upperLevel7 p q y) (const7Free R) = 0 at hupB
  change aeval μ (pderiv 0 (const7Free R)) + a₄ * aeval μ (pderiv 0 (pivot7Free R)) = 0 at hC1_0
  change (aeval μ (pderiv 0 (pderiv 1 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 1 (pivot7Free R)))) +
    (aeval μ (pderiv 0 (pderiv 2 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 2 (pivot7Free R)))) +
    (aeval μ (pderiv 0 (pderiv 3 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 3 (pivot7Free R)))) ≠ 0 at hquad_ne
  -- Step 3: Block-scaling normalization `(G', α')`
  set G' : Fin 6 → L := normGrad G s e
  set α' : Fin 7 → L := normAlpha α s e
  obtain ⟨hG'1, hG'2⟩ := normGrad_sums hs_ne he_ne rfl rfl
  obtain ⟨hα'0, hα'123, hα'456⟩ := normAlpha_sums hs_ne he_ne hα₀ hα0456 hα123
  -- Step 4: Dominance certificate -> actual submersive upper map -> all 2×2 pivot minors vanish!
  obtain ⟨u₀, e₀, hdet'⟩ := hDom G' hG'1 hG'2
  have hdet : (upperJetMatrix G u₀ e₀).det ≠ 0 :=
    upperJetMatrix_det_ne_zero_of_normGrad G hs_ne he_ne u₀ e₀ hdet'
  have hminors_raw : ∀ (k : Fin 4) (v₁ v₂ : Fin 10 → L),
      (∑ i : Fin 7, α i * upperJetMap G u₀ v₁ i) * (∑ i : Fin 7, α i * upperJetMap G k v₂ i) =
      (∑ i : Fin 7, α i * upperJetMap G u₀ v₂ i) * (∑ i : Fin 7, α i * upperJetMap G k v₁ i) := by
    intro k v₁ v₂
    by_contra hne
    exact false_of_goodRule_levelJet_submersive_nonprop hGood ha_ne hsol hgrad hupA u₀ k e₀
      e₀.injective hdet v₁ v₂ hne
  -- Note `α ∘ V_{G, u₀}` is nonzero (since `upperJetMap G u₀` is surjective and `α 0 ≠ 0`)!
  have hLu₀_ne : ∃ v₀ : Fin 10 → L, ∑ i : Fin 7, α i * upperJetMap G u₀ v₀ i ≠ 0 := by
    set M := upperJetMatrix G u₀ e₀
    have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
    let z : Fin 7 → L := M⁻¹.mulVec (Pi.single 0 1)
    let v₀ : Fin 10 → L := ∑ r : Fin 7, z r • Pi.single (e₀ r) (1 : L)
    refine ⟨v₀, ?_⟩
    have hsum_map : ∀ t : Finset (Fin 7),
        upperJetMap G u₀ (∑ r ∈ t, z r • Pi.single (e₀ r) (1 : L)) =
          ∑ r ∈ t, z r • upperJetMap G u₀ (Pi.single (e₀ r) 1) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp [upperJetMap_zero]
      | insert r t hrt ih =>
        rw [Finset.sum_insert hrt, upperJetMap_add, upperJetMap_smul, ih, Finset.sum_insert hrt]
    have hVu0 : upperJetMap G u₀ v₀ = Pi.single 0 1 := by
      have hlin : upperJetMap G u₀ v₀ = M.mulVec z := by
        rw [show v₀ = ∑ r ∈ Finset.univ, z r • Pi.single (e₀ r) (1 : L) from rfl, hsum_map]
        funext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, M,
          upperJetMatrix]
        refine Finset.sum_congr rfl fun r _ => mul_comm _ _
      rw [hlin, Matrix.mulVec_mulVec _ M M⁻¹, Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]
    rw [hVu0]
    rw [Finset.sum_eq_single (0 : Fin 7)]
    · simpa using hα₀
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨v₀, hv₀_ne⟩ := hLu₀_ne
  -- Every pair `(u, k)` has vanishing 2×2 pivot minors (proportionality is transitive via `u₀`)
  have hminors_all_raw : ∀ (u k : Fin 4) (v₁ v₂ : Fin 10 → L),
      (∑ i : Fin 7, α i * upperJetMap G u v₁ i) * (∑ i : Fin 7, α i * upperJetMap G k v₂ i) =
      (∑ i : Fin 7, α i * upperJetMap G u v₂ i) * (∑ i : Fin 7, α i * upperJetMap G k v₁ i) := by
    intro u k v₁ v₂
    have hu1 := hminors_raw u v₀ v₁
    have hu2 := hminors_raw u v₀ v₂
    have hk1 := hminors_raw k v₀ v₁
    have hk2 := hminors_raw k v₀ v₂
    have hsq : (∑ i : Fin 7, α i * upperJetMap G u₀ v₀ i) ^ 2 ≠ 0 := pow_ne_zero 2 hv₀_ne
    have hmul : (∑ i : Fin 7, α i * upperJetMap G u₀ v₀ i) ^ 2 *
        ((∑ i : Fin 7, α i * upperJetMap G u v₁ i) * (∑ i : Fin 7, α i * upperJetMap G k v₂ i) -
         (∑ i : Fin 7, α i * upperJetMap G u v₂ i) * (∑ i : Fin 7, α i * upperJetMap G k v₁ i)) = 0 := by
      set L00 := ∑ i : Fin 7, α i * upperJetMap G u₀ v₀ i
      set L01 := ∑ i : Fin 7, α i * upperJetMap G u₀ v₁ i
      set L02 := ∑ i : Fin 7, α i * upperJetMap G u₀ v₂ i
      set Lu0 := ∑ i : Fin 7, α i * upperJetMap G u v₀ i
      set Lu1 := ∑ i : Fin 7, α i * upperJetMap G u v₁ i
      set Lu2 := ∑ i : Fin 7, α i * upperJetMap G u v₂ i
      set Lk0 := ∑ i : Fin 7, α i * upperJetMap G k v₀ i
      set Lk1 := ∑ i : Fin 7, α i * upperJetMap G k v₁ i
      set Lk2 := ∑ i : Fin 7, α i * upperJetMap G k v₂ i
      linear_combination (L00 * Lk2) * hu1 - (L00 * Lk1) * hu2 + (L01 * Lu0) * hk2 - (L02 * Lu0) * hk1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hsq)
  -- Transport vanishing 2×2 minors to `(G', α')` via `pivot_pullback_blockSrcScale`
  have hminors' : ∀ (u k : Fin 4) (v₁ v₂ : Fin 10 → L),
      (∑ i : Fin 7, α' i * upperJetMap G' u v₁ i) * (∑ i : Fin 7, α' i * upperJetMap G' k v₂ i) =
      (∑ i : Fin 7, α' i * upperJetMap G' u v₂ i) * (∑ i : Fin 7, α' i * upperJetMap G' k v₁ i) := by
    intro u k v₁ v₂
    have hraw := hminors_all_raw u k (blockSrcScale s e v₁) (blockSrcScale s e v₂)
    rw [pivot_pullback_blockSrcScale G α hs_ne he_ne hα₀ u v₁,
      pivot_pullback_blockSrcScale G α hs_ne he_ne hα₀ k v₂,
      pivot_pullback_blockSrcScale G α hs_ne he_ne hα₀ u v₂,
      pivot_pullback_blockSrcScale G α hs_ne he_ne hα₀ k v₁] at hraw
    have hfac_ne : (α 0 / s) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero hα₀ hs_ne)
    exact (mul_eq_zero.mp (by linear_combination hraw : (α 0 / s) ^ 2 * _ = 0)).resolve_left hfac_ne |>
      sub_eq_zero.mp
  -- Step 5: Seven-point coverage certificate -> `D1DirectSevenPointRow G' α'`!
  have hRow : D1DirectSevenPointRow G' α' := hCov G' α' hG'1 hG'2 hα'0 hα'123 hα'456 hminors'
  -- Step 6: Order-2 cleared cross + linear kernel certificate -> `∀ i, (C₁)_i = 0`!
  set C1 : Fin 7 → L := fun i =>
    aeval μ (pderiv i (const7Free R)) + a₄ * aeval μ (pderiv i (pivot7Free R))
  set L' : Fin 7 → L := fun i => blockTgtDiag s e i * C1 i
  have hL'0 : L' 0 = 0 := by simp [L', C1, hC1_0]
  have hL'_cross : ∀ (u k : Fin 4) (v : Fin 10 → L),
      (∑ i : Fin 7, L' i * upperJetMap G' u v i) * (∑ i : Fin 7, α' i * upperJetMap G' k v i) =
      (∑ i : Fin 7, L' i * upperJetMap G' k v i) * (∑ i : Fin 7, α' i * upperJetMap G' u v i) := by
    intro u k v
    have hc2 := cleared_cross_order2 (a₄ := a₄) hGood ha_ne hsol hgrad hupA hupB u k (blockSrcScale s e v)
    dsimp only at hc2
    rw [show upperLevel7 p q y = μ from rfl] at hc2
    have hAu : ∑ i : Fin 7, upperJetMap G u (blockSrcScale s e v) i * aeval μ (pderiv i (pivot7Free R)) =
        (α 0 / s) * ∑ i : Fin 7, α' i * upperJetMap G' u v i := by
      rw [← pivot_pullback_blockSrcScale G α hs_ne he_ne hα₀ u v]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hAk : ∑ i : Fin 7, upperJetMap G k (blockSrcScale s e v) i * aeval μ (pderiv i (pivot7Free R)) =
        (α 0 / s) * ∑ i : Fin 7, α' i * upperJetMap G' k v i := by
      rw [← pivot_pullback_blockSrcScale G α hs_ne he_ne hα₀ k v]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hCu := linear_pullback_blockSrcScale G C1 hs_ne he_ne u v
    have hCk := linear_pullback_blockSrcScale G C1 hs_ne he_ne k v
    change (∑ i : Fin 7, upperJetMap G u (blockSrcScale s e v) i * C1 i) *
        (∑ i : Fin 7, upperJetMap G k (blockSrcScale s e v) i * aeval μ (pderiv i (pivot7Free R))) =
      (∑ i : Fin 7, upperJetMap G k (blockSrcScale s e v) i * C1 i) *
        (∑ i : Fin 7, upperJetMap G u (blockSrcScale s e v) i * aeval μ (pderiv i (pivot7Free R))) at hc2
    rw [hAu, hAk, hCu, hCk] at hc2
    have hfac_ne : α 0 / s ≠ 0 := div_ne_zero hα₀ hs_ne
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hc2 : (α 0 / s) * _ = 0)).resolve_left hfac_ne)
  have hL'_zero : ∀ i : Fin 7, L' i = 0 := hLin G' α' hRow L' hL'0 hL'_cross
  have hC1_zero : ∀ i : Fin 7, C1 i = 0 := fun i => by
    have hd_ne : blockTgtDiag s e i ≠ 0 := by
      fin_cases i <;> simp [blockTgtDiag, inv_ne_zero hs_ne, inv_ne_zero he_ne]
    exact (mul_eq_zero.mp (hL'_zero i)).resolve_left hd_ne
  -- Step 7: Order-3 cleared cross + quadratic kernel certificate -> `∀ i j, Q₀ i j = 0`, contradicting `hquad_ne`!
  set Q₀ : Fin 7 → Fin 7 → L := fun i j =>
    aeval μ (pderiv i (pderiv j (const7Free R))) + a₄ * aeval μ (pderiv i (pderiv j (pivot7Free R)))
  set Q' : Fin 7 → Fin 7 → L := fun i j => blockTgtDiag s e i * blockTgtDiag s e j * Q₀ i j
  have hQ'_diag : ∀ i : Fin 7, Q' i i = 0 := fun i => by
    have hBii : pderiv i (pderiv i (const7Free R)) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var i (degreeOf_const7Free_le_one hGood.1 i)).2.1
    have hAii : pderiv i (pderiv i (pivot7Free R)) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var i (degreeOf_pivot7Free_le_one hGood.1 i)).2.1
    simp [Q', Q₀, hBii, hAii]
  have hQ'_symm : ∀ i j : Fin 7, Q' i j = Q' j i := fun i j => by
    simp only [Q', Q₀, pderiv_comm_fin i j]; ring
  have hQ'_cross : ∀ (u k : Fin 4) (v : Fin 10 → L),
      (∑ i : Fin 7, ∑ j : Fin 7, upperJetMap G' u v i * upperJetMap G' u v j * Q' i j) *
        (∑ i : Fin 7, α' i * upperJetMap G' k v i) =
      (∑ i : Fin 7, ∑ j : Fin 7, upperJetMap G' k v i * upperJetMap G' k v j * Q' i j) *
        (∑ i : Fin 7, α' i * upperJetMap G' u v i) := by
    intro u k v
    have hc3 := cleared_cross_order3 (a₄ := a₄) hGood ha_ne hsol hgrad hupA hupB hC1_zero u k (blockSrcScale s e v)
    dsimp only at hc3
    rw [show upperLevel7 p q y = μ from rfl] at hc3
    have htwoC : ∀ w : Fin 7 → L,
        2 * ((polyJet₃L μ w (const7Free R)).c2 + a₄ * (polyJet₃L μ w (pivot7Free R)).c2) =
          ∑ i : Fin 7, ∑ j : Fin 7, w i * w j * Q₀ i j := fun w => by
      have hB2 := two_mul_polyJet₃L_c2 μ w (const7Free R)
      have hA2 := two_mul_polyJet₃L_c2 μ w (pivot7Free R)
      calc 2 * ((polyJet₃L μ w (const7Free R)).c2 + a₄ * (polyJet₃L μ w (pivot7Free R)).c2)
          = (2 * (polyJet₃L μ w (const7Free R)).c2) + a₄ * (2 * (polyJet₃L μ w (pivot7Free R)).c2) := by ring
        _ = (∑ i : Fin 7, ∑ j : Fin 7, w i * w j * aeval μ (pderiv i (pderiv j (const7Free R)))) +
            a₄ * (∑ i : Fin 7, ∑ j : Fin 7, w i * w j * aeval μ (pderiv i (pderiv j (pivot7Free R)))) := by
          rw [hB2, hA2]
        _ = ∑ i : Fin 7, ∑ j : Fin 7, w i * w j * Q₀ i j := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [Q₀]; ring
    have hc3_2 := congrArg (fun z : L => 2 * z) hc3
    rw [← mul_assoc, ← mul_assoc, htwoC, htwoC] at hc3_2
    have hAu : ∑ i : Fin 7, upperJetMap G u (blockSrcScale s e v) i * aeval μ (pderiv i (pivot7Free R)) =
        (α 0 / s) * ∑ i : Fin 7, α' i * upperJetMap G' u v i := by
      rw [← pivot_pullback_blockSrcScale G α hs_ne he_ne hα₀ u v]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hAk : ∑ i : Fin 7, upperJetMap G k (blockSrcScale s e v) i * aeval μ (pderiv i (pivot7Free R)) =
        (α 0 / s) * ∑ i : Fin 7, α' i * upperJetMap G' k v i := by
      rw [← pivot_pullback_blockSrcScale G α hs_ne he_ne hα₀ k v]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hAu, hAk, quad_pullback_blockSrcScale G Q₀ hs_ne he_ne u v,
      quad_pullback_blockSrcScale G Q₀ hs_ne he_ne k v] at hc3_2
    have hfac_ne : α 0 / s ≠ 0 := div_ne_zero hα₀ hs_ne
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hc3_2 : (α 0 / s) * _ = 0)).resolve_left hfac_ne)
  have hQ'_zero : ∀ i j : Fin 7, Q' i j = 0 := hQuad G' α' hRow Q' hQ'_diag hQ'_symm hQ'_cross
  have hQ₀_zero : ∀ i j : Fin 7, Q₀ i j = 0 := fun i j => by
    have hdi : blockTgtDiag s e i ≠ 0 := by
      fin_cases i <;> simp [blockTgtDiag, inv_ne_zero hs_ne, inv_ne_zero he_ne]
    have hdj : blockTgtDiag s e j ≠ 0 := by
      fin_cases j <;> simp [blockTgtDiag, inv_ne_zero hs_ne, inv_ne_zero he_ne]
    exact (mul_eq_zero.mp (hQ'_zero i j)).resolve_left (mul_ne_zero hdi hdj)
  -- Contradiction: `Q₀ 0 1 + Q₀ 0 2 + Q₀ 0 3 = 0` contradicts `hquad_ne`!
  have h01 := hQ₀_zero 0 1
  have h02 := hQ₀_zero 0 2
  have h03 := hQ₀_zero 0 3
  exact hquad_ne (by linear_combination h01 + h02 + h03)

end IntegrableSystems.CubeType.O2ResidualD1DirectBridge
