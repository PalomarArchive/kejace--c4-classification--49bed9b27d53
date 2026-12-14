module

public import IntegrableSystems.Classification.O2DirectPhase2.Edge2PairRed

/-!
# Phase 2 (`O2-EDGE2-PAIR`): Steps 1–2 & Pure 4-Variable `EqualSpan02` Bridge

This file provides:
1. **`dvd_of_aeval_cubeRestrict_zero_any`**: extends `dvd_of_aeval_cubeRestrict_zero` from lower
   cube `0` to **all 8 cubes `c : Fin 8`** of the generic 4-cube solution (using `aeval_upper_ne_zero`
   for upper cubes `4..7`).
2. **`equalSpan02_of_div_Q`**: pure 4-variable polynomial theorem combining `ker_deriv_dim_le_two`
   and `span_eq_of_wronsk_ratio_eq` (`Edge2PairRed`): if an irreducible, multiaffine, full-support
   `Q : MvPolynomial (Fin 4) K` satisfies `Q ∣ embed24 1 3 D * pderiv 1 Q - embed24 1 3 N * pderiv 3 Q`
   and `Q ∣ embed24 0 2 D * pderiv 0 Q - embed24 0 2 N * pderiv 2 Q` for the SAME nonzero
   `D, N : MvPolynomial (Fin 2) K`, then `EqualSpan02 Q`.
3. **`edge2_uniform_normal` (Steps 1–2 of `O2-EDGE2-PAIR`)**: differentiating Cubes `1, 2, 5, 6, 7, 4`
   w.r.t. `x₁₄` (`pderivFrac 7`) + corner reversal `revPoly` forces all four edge-2 pencils to have
   proportional Wronskians `W₁^{(k)} = λ_k W₁^{(3)}`, `W₂^{(k)} = λ_k W₂^{(3)}`, and
   `W₁^{(3)} = c W₂^{(3)}`. Applying `wronsk_proportional_normal` + `companion_pencil_*` +
   `eval4Hom_mobPull4` produces ONE common Möbius pullback `β` (`gdet β ≠ 0`) putting ALL FOUR
   edge-2 pairs simultaneously into canonical **Case P** `(C c * X_{i_k} + X_{j_k}, 1)`,
   **Case H+** `(X_{i_k} * X_{j_k}, 1)`, or **Case H-** `(X_{i_k}, X_{j_k})`.

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase2

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open O2MainConditional O2SepIrr O2Thm5Statement O2ListLevelTwist O2ListEdgeQuad CornerReversal HomRedFactor

noncomputable section

variable {K : Type*} [Field K]

/-! ## All-8-cube divisibility on the generic 4-cube solution -/

/-- **All-8-cube divisibility**: if `P` is irreducible, multi-affine, full-support, and GA, then
any `F : MvPolynomial (Fin 8) K` vanishing at `cubeRestrict P c` (for ANY `c : Fin 8`) is
divisible by `P`. -/
theorem dvd_of_aeval_cubeRestrict_zero_any [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (c : Fin 8) {F : MvPolynomial (Fin 8) K}
    (hF : aeval (cubeRestrict P c) F = 0) : P ∣ F := by
  classical
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have h7 : (7 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 7
  have hP := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
  have hA7_not7 : (7 : Fin 8) ∉ (pderiv 7 P).vars := notMem_vars_pderiv_of_deg_le_one (hMA 7)
  have hB7_not7 : (7 : Fin 8) ∉ (evalVarZero 7 P).vars := notMem_vars_evalVarZero 7 P
  have hdiv : ∀ (d : ℕ) (G : MvPolynomial (Fin 8) K), G.degreeOf 7 ≤ d →
      ∃ Q R : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ R.vars ∧ (pderiv 7 P) ^ d * G = Q * P + R := by
    intro d
    induction d with
    | zero =>
      intro G hG
      refine ⟨0, G, ?_, by simp⟩
      exact mt mem_vars_iff_degreeOf_ne_zero.mp (by omega)
    | succ d ih =>
      intro G hG
      let Glo : MvPolynomial (Fin 8) K := evalVarZero 7 G
      let Ghi : MvPolynomial (Fin 8) K :=
        ∑ m ∈ G.support.filter (fun m ↦ m 7 ≠ 0),
          monomial (m - Finsupp.single 7 1) (G.coeff m)
      have hG_split : G = Ghi * X 7 + Glo := by
        ext m
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_mul_X', coeff_evalVarZero]
        by_cases hm7 : m 7 = 0
        · have hns : (7 : Fin 8) ∉ m.support := by simp [Finsupp.mem_support_iff, hm7]
          simp [hns, hm7]
        · have hmem : (7 : Fin 8) ∈ m.support := Finsupp.mem_support_iff.mpr hm7
          rw [ite_eq_left hmem, ite_eq_right hm7, add_zero]
          simp only [Ghi, MvPolynomial.coeff_sum, coeff_monomial]
          have hsub : ∀ n ∈ G.support.filter (fun n ↦ n 7 ≠ 0),
              (if n - Finsupp.single 7 1 = m - Finsupp.single 7 1 then G.coeff n else 0) =
                if n = m then G.coeff n else 0 := by
            intro n hn
            have hn7 : n 7 ≠ 0 := (Finset.mem_filter.mp hn).2
            have hiff : n - Finsupp.single 7 1 = m - Finsupp.single 7 1 ↔ n = m := by
              constructor
              · intro heq; ext j
                have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f j) heq
                by_cases hj : j = 7
                · subst hj; simp at this; omega
                · simpa [Finsupp.single_eq_of_ne hj] using this
              · intro heq; rw [heq]
            by_cases hnm : n = m
            · rw [ite_eq_left (hiff.mpr hnm), ite_eq_left hnm]
            · rw [ite_eq_right (mt hiff.mp hnm), ite_eq_right hnm]
          rw [Finset.sum_congr rfl hsub, Finset.sum_ite_eq']
          by_cases hm : m ∈ G.support.filter (fun n ↦ n 7 ≠ 0)
          · rw [ite_eq_left hm]
          · rw [ite_eq_right hm]; by_contra hnz
            exact hm (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hnz, hm7⟩)
      have hGhi_deg : Ghi.degreeOf 7 ≤ d := by
        rw [degreeOf_eq_sup]
        refine Finset.sup_le fun m hm ↦ ?_
        have hmem : m ∈ (G.support.filter (fun n ↦ n 7 ≠ 0)).biUnion
            (fun n ↦ (monomial (n - Finsupp.single 7 1) (G.coeff n)).support) :=
          MvPolynomial.support_sum hm
        obtain ⟨n, hn, hmn⟩ := Finset.mem_biUnion.mp hmem
        have hn_supp : n ∈ G.support := (Finset.mem_filter.mp hn).1
        have hmn_eq : m = n - Finsupp.single 7 1 :=
          Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmn)
        have hn_le : n 7 ≤ d + 1 :=
          (degreeOf_eq_sup 7 G ▸ Finset.le_sup (f := fun k : Fin 8 →₀ ℕ ↦ k 7) hn_supp).trans hG
        rw [hmn_eq]; simp; omega
      let G' : MvPolynomial (Fin 8) K := pderiv 7 P * Glo - evalVarZero 7 P * Ghi
      have hG'_deg : G'.degreeOf 7 ≤ d := by
        refine (degreeOf_sub_le 7 _ _).trans (max_le ?_ ?_)
        · refine (degreeOf_mul_le 7 _ _).trans ?_
          have h1 : (pderiv 7 P).degreeOf 7 = 0 :=
            not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr hA7_not7)
          have h2 : Glo.degreeOf 7 = 0 :=
            not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (notMem_vars_evalVarZero 7 G))
          omega
        · refine (degreeOf_mul_le 7 _ _).trans ?_
          have h1 : (evalVarZero 7 P).degreeOf 7 = 0 :=
            not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr hB7_not7)
          omega
      obtain ⟨Q', R, h7R, hQR⟩ := ih G' hG'_deg
      refine ⟨pderiv 7 P ^ d * Ghi + Q', R, h7R, ?_⟩
      have hstep : pderiv 7 P * G = Ghi * P + G' := by
        conv_lhs => rw [hG_split]
        conv_rhs => rw [hP]
        simp only [G']; ring
      calc pderiv 7 P ^ (d + 1) * G
          = pderiv 7 P ^ d * (pderiv 7 P * G) := by ring
        _ = pderiv 7 P ^ d * (Ghi * P + G') := by rw [hstep]
        _ = (pderiv 7 P ^ d * Ghi) * P + pderiv 7 P ^ d * G' := by ring
        _ = (pderiv 7 P ^ d * Ghi) * P + (Q' * P + R) := by rw [hQR]
        _ = (pderiv 7 P ^ d * Ghi + Q') * P + R := by ring
  obtain ⟨Q, R, h7R, hQR⟩ := hdiv (F.degreeOf 7) F le_rfl
  have hR0 : R = 0 := by
    have hev := congrArg (aeval (cubeRestrict P c)) hQR
    rw [map_mul, hF, mul_zero, map_add, map_mul, aeval_cubeRestrict_eq_zero hMA hGA c,
      mul_zero, zero_add] at hev
    by_cases hc : c.val < 4
    · obtain ⟨ℓ, hce⟩ : ∃ ℓ : Fin 4, c = ⟨ℓ.val, by omega⟩ := ⟨⟨c.val, hc⟩, by ext; rfl⟩
      rw [hce, aeval_cubeRestrict_lower_of_notMem P ℓ h7R] at hev
      have hren0 : rename (faceMap ℓ) R = 0 := toRat_injective (by rw [← hev, toRat_zero])
      exact rename_injective _ (faceMap_injective ℓ) (by rw [hren0, map_zero])
    · obtain ⟨i, hce⟩ : ∃ i : Fin 4, c = ⟨4 + i.val, by omega⟩ :=
        ⟨⟨c.val - 4, by omega⟩, by ext; simp; omega⟩
      by_contra hRne
      rw [hce] at hev
      exact aeval_upper_ne_zero hirr hMA hvars hreg i hRne h7R hev.symm
  rw [hR0, add_zero] at hQR
  have hdvd : P ∣ pderiv 7 P ^ F.degreeOf 7 * F := ⟨Q, by rw [hQR, mul_comm]⟩
  have hnot_dvd : ¬ P ∣ pderiv 7 P := fun ⟨U, hU⟩ ↦ by
    have hp7_ne : pderiv 7 P ≠ 0 := fun h0 ↦ by
      have hA := lowerA_ne_zero_of_reg hreg 0
      rw [lowerA_eq_rename hMA 0, h0, map_zero] at hA; exact hA rfl
    have hU0 : U ≠ 0 := fun h0 ↦ hp7_ne (by rw [hU, h0, mul_zero])
    have hdeg := congrArg (degreeOf 7) hU
    rw [degreeOf_mul_eq_add hirr.ne_zero hU0] at hdeg
    have h1 : (pderiv 7 P).degreeOf 7 = 0 :=
      not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr hA7_not7)
    have h2 : P.degreeOf 7 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp h7
    omega
  rcases hirr.prime.dvd_or_dvd hdvd with hpow | hPF
  · exact absurd (hirr.prime.dvd_of_dvd_pow hpow) hnot_dvd
  · exact hPF

/-- Any nonzero polynomial `F : MvPolynomial (Fin 8) K` missing at least one variable cannot vanish
at `cubeRestrict P c` (for ANY `c : Fin 8`). -/
theorem aeval_cubeRestrict_ne_zero_of_notMem [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (c : Fin 8) {F : MvPolynomial (Fin 8) K}
    (hF0 : F ≠ 0) {v : Fin 8} (hv : v ∉ F.vars) :
    aeval (cubeRestrict P c) F ≠ 0 := by
  intro h0
  obtain ⟨U, hU⟩ := dvd_of_aeval_cubeRestrict_zero_any hirr hMA hvars hGA c h0
  have hU0 : U ≠ 0 := fun h ↦ hF0 (by rw [hU, h, mul_zero])
  have hdeg := congrArg (degreeOf v) hU
  rw [degreeOf_mul_eq_add hirr.ne_zero hU0] at hdeg
  have hFv : F.degreeOf v = 0 := not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr hv)
  have hPv : P.degreeOf v ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (by rw [hvars]; exact mem_univ v)
  omega

/-! ## Pure 4-variable bridge `equalSpan02_of_div_Q` -/

/-- Extract a 2-variable polynomial from `R : MvPolynomial (Fin 4) K` supported on `{i, j}` (`i ≠ j`). -/
private def proj24 (i j : Fin 4) (R : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 2) K :=
  aeval (fun k : Fin 4 ↦ if k = i then X 0 else if k = j then X 1 else 0) R

private theorem embed24_proj24 {i j : Fin 4} (hij : i ≠ j) {R : MvPolynomial (Fin 4) K}
    (hR : R.vars ⊆ {i, j}) :
    embed24 i j (proj24 i j R) = R := by
  classical
  have hmem : R ∈ supported K (↑({i, j} : Finset (Fin 4)) : Set (Fin 4)) :=
    mem_supported.mpr (by exact_mod_cast hR)
  rw [supported_eq_adjoin_X] at hmem
  refine Algebra.adjoin_induction
    (p := fun q _ ↦ embed24 i j (proj24 i j q) = q) ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨v, hv, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · simp [proj24, embed24]
    · simp [proj24, embed24, Ne.symm hij]
  · intro r; simp [proj24, embed24, MvPolynomial.algebraMap_eq]
  · intro a b _ _ ha hb; simp [proj24, embed24, map_add] at ha hb ⊢; rw [ha, hb]
  · intro a b _ _ ha hb; simp [proj24, embed24, map_mul] at ha hb ⊢; rw [ha, hb]

private theorem embed24_injective {i j : Fin 4} (hij : i ≠ j) :
    Function.Injective (embed24 (K := K) i j) := by
  refine rename_injective _ fun a b h ↦ ?_
  fin_cases a <;> fin_cases b <;> simp_all []

private theorem embed24_pderiv_0 {i j : Fin 4} (hij : i ≠ j) (F : MvPolynomial (Fin 2) K) :
    pderiv i (embed24 i j F) = embed24 i j (pderiv 0 F) := by
  have hinj : Function.Injective ![i, j] := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp_all []
  exact (rename_pderiv_of_injective hinj 0 F).symm

private theorem embed24_pderiv_1 {i j : Fin 4} (hij : i ≠ j) (F : MvPolynomial (Fin 2) K) :
    pderiv j (embed24 i j F) = embed24 i j (pderiv 1 F) := by
  have hinj : Function.Injective ![i, j] := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp_all []
  exact (rename_pderiv_of_injective hinj 1 F).symm

private theorem embed24_vars_subset (i j : Fin 4) (F : MvPolynomial (Fin 2) K) :
    (embed24 i j F).vars ⊆ {i, j} := by
  classical
  intro v hv
  have := MvPolynomial.vars_rename ![i, j] F hv
  simp only [Finset.mem_image] at this
  obtain ⟨k, -, rfl⟩ := this
  fin_cases k <;> simp

private theorem embed24_deg_le_one {i j : Fin 4} (hij : i ≠ j) {F : MvPolynomial (Fin 2) K}
    (h0 : F.degreeOf 0 ≤ 1) (h1 : F.degreeOf 1 ≤ 1) (v : Fin 4) :
    (embed24 i j F).degreeOf v ≤ 1 := by
  have hinj : Function.Injective ![i, j] := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp_all
  by_cases hvi : v = i
  · subst hvi
    have : v = ![v, j] 0 := rfl
    rw [this]; exact (degreeOf_rename_of_injective hinj (p := F) 0).le.trans h0
  · by_cases hvj : v = j
    · subst hvj
      have : v = ![i, v] 1 := rfl
      rw [this]; exact (degreeOf_rename_of_injective hinj (p := F) 1).le.trans h1
    · have hnot : v ∉ (embed24 i j F).vars := fun h ↦ by
        have := embed24_vars_subset i j F h; simp [hvi, hvj] at this
      have : (embed24 i j F).degreeOf v = 0 := not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr hnot)
      omega

private theorem vars_eq_empty_of_isUnit_field {σ : Type*} [DecidableEq σ]
    {p : MvPolynomial σ K} (hu : IsUnit p) : p.vars = ∅ := by
  obtain ⟨q, hq⟩ := hu.exists_right_inv
  have hp0 : p ≠ 0 := hu.ne_zero
  have hq0 : q ≠ 0 := fun h ↦ one_ne_zero (by rw [← hq, h, mul_zero])
  ext v; simp only [notMem_empty, iff_false]
  intro hv
  have hd := congrArg (degreeOf v) hq
  rw [degreeOf_mul_eq_add hp0 hq0, degreeOf_one] at hd
  have hpv : p.degreeOf v ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hv
  omega

set_option maxHeartbeats 1200000 in
/-- **Pure 4-variable `EqualSpan02` theorem (`equalSpan02_of_div_Q`)**:
If an irreducible, multiaffine, full-support `Q : MvPolynomial (Fin 4) K` satisfies
`Q ∣ embed24 1 3 D * pderiv 1 Q - embed24 1 3 N * pderiv 3 Q` and
`Q ∣ embed24 0 2 D * pderiv 0 Q - embed24 0 2 N * pderiv 2 Q` for the SAME nonzero
`D, N : MvPolynomial (Fin 2) K`, then `EqualSpan02 Q`. -/
theorem equalSpan02_of_div_Q [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Fin 4) K}
    (hirr : Irreducible Q) (hMA : ∀ j : Fin 4, Q.degreeOf j ≤ 1) (hvars : Q.vars = Finset.univ)
    {D N : MvPolynomial (Fin 2) K} (hD : D ≠ 0) (hN : N ≠ 0)
    (hdvd13 : Q ∣ embed24 1 3 D * pderiv 1 Q - embed24 1 3 N * pderiv 3 Q)
    (hdvd02 : Q ∣ embed24 0 2 D * pderiv 0 Q - embed24 0 2 N * pderiv 2 Q) :
    EqualSpan02 Q := by
  classical
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  -- Decompose `Q = U11(Y1,Y3) Y0 Y2 + U10(Y1,Y3) Y0 + U01(Y1,Y3) Y2 + U00(Y1,Y3)`:
  let ev02 (a b : K) : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 2) K :=
    aeval (![C a, X 0, C b, X 1] : Fin 4 → MvPolynomial (Fin 2) K)
  let U00 : MvPolynomial (Fin 2) K := ev02 0 0 Q
  let U10 : MvPolynomial (Fin 2) K := ev02 1 0 Q - ev02 0 0 Q
  let U01 : MvPolynomial (Fin 2) K := ev02 0 1 Q - ev02 0 0 Q
  let U11 : MvPolynomial (Fin 2) K := ev02 1 1 Q - ev02 1 0 Q - ev02 0 1 Q + ev02 0 0 Q
  have hQ_decomp : Q =
      embed24 1 3 U11 * (X 0 * X 2) + embed24 1 3 U10 * X 0 +
      embed24 1 3 U01 * X 2 + embed24 1 3 U00 := by
    have hQ0 := eq_pderiv_mul_X_add_of_deg_le_one (hMA 0)
    have hQ0_d2 : (pderiv 0 Q).degreeOf 2 ≤ 1 := (degreeOf_pderiv_le_self 0 2 Q).trans (hMA 2)
    have hQ0z_d2 : (evalVarZero 0 Q).degreeOf 2 ≤ 1 := by
      rw [evalVarZero]
      have h := hQ0
      have : (evalVarZero 0 Q).degreeOf 2 ≤ Q.degreeOf 2 := by
        rw [degreeOf_eq_sup, degreeOf_eq_sup]
        refine Finset.sup_le fun m hm ↦ ?_
        rw [mem_support_iff, coeff_evalVarZero] at hm
        split_ifs at hm with h0
        · exact Finset.le_sup (f := fun n : Fin 4 →₀ ℕ ↦ n 2) (mem_support_iff.mpr hm)
        · exact (hm rfl).elim
      exact this.trans (hMA 2)
    have h1 := eq_pderiv_mul_X_add_of_deg_le_one hQ0_d2
    have h2 := eq_pderiv_mul_X_add_of_deg_le_one hQ0z_d2
    set R11 := pderiv 2 (pderiv 0 Q)
    set R10 := evalVarZero 2 (pderiv 0 Q)
    set R01 := pderiv 2 (evalVarZero 0 Q)
    set R00 := evalVarZero 2 (evalVarZero 0 Q)
    have hQR : Q = R11 * (X 0 * X 2) + R10 * X 0 + R01 * X 2 + R00 := by
      conv_lhs => rw [hQ0, h1, h2]
      simp only [R11, R10, R01, R00]; ring
    have hvars_sub : ∀ R : MvPolynomial (Fin 4) K,
        (0 : Fin 4) ∉ R.vars → (2 : Fin 4) ∉ R.vars → R.vars ⊆ {1, 3} := by
      intro R h0 h2 v hv
      fin_cases v
      · exact (h0 hv).elim
      · simp
      · exact (h2 hv).elim
      · simp
    have hR11_v : R11.vars ⊆ {1, 3} := hvars_sub _
      (fun h ↦ notMem_vars_pderiv_of_deg_le_one (hMA 0) (vars_pderiv_subset 2 _ h))
      (notMem_vars_pderiv_of_deg_le_one hQ0_d2)
    have hR10_v : R10.vars ⊆ {1, 3} := hvars_sub _
      (fun h ↦ notMem_vars_pderiv_of_deg_le_one (hMA 0) (by
        obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support 0).mp h
        rw [mem_support_iff, coeff_evalVarZero] at hm
        split_ifs at hm with h2m
        · exact (mem_vars_iff_mem_support 0).mpr ⟨m, mem_support_iff.mpr hm, hmv⟩
        · exact (hm rfl).elim))
      (notMem_vars_evalVarZero 2 _)
    have hR01_v : R01.vars ⊆ {1, 3} := hvars_sub _
      (fun h ↦ notMem_vars_evalVarZero 0 Q (vars_pderiv_subset 2 _ h))
      (notMem_vars_pderiv_of_deg_le_one hQ0z_d2)
    have hR00_v : R00.vars ⊆ {1, 3} := hvars_sub _
      (fun h ↦ notMem_vars_evalVarZero 0 Q (by
        obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support 0).mp h
        rw [mem_support_iff, coeff_evalVarZero] at hm
        split_ifs at hm with h2m
        · exact (mem_vars_iff_mem_support 0).mpr ⟨m, mem_support_iff.mpr hm, hmv⟩
        · exact (hm rfl).elim))
      (notMem_vars_evalVarZero 2 _)
    have hev_proj : ∀ (a b : K) (R : MvPolynomial (Fin 4) K), R.vars ⊆ {1, 3} →
        ev02 a b R = proj24 1 3 R := fun a b R hR ↦ by
      refine aeval_congr_vars fun v hv ↦ ?_
      have := hR hv; simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> simp
    have hev02_X0 : ∀ a b : K, ev02 a b (X 0) = C a := fun a b ↦ by simp [ev02]
    have hev02_X2 : ∀ a b : K, ev02 a b (X 2) = C b := fun a b ↦ by simp [ev02]
    have hU00 : U00 = proj24 1 3 R00 := by
      simp only [U00, hQR, map_add, map_mul, hev02_X0, hev02_X2, map_zero, mul_zero, zero_add]
      exact hev_proj 0 0 R00 hR00_v
    have hU10 : U10 = proj24 1 3 R10 := by
      simp only [U10, hQR, map_add, map_mul, hev02_X0, hev02_X2, map_zero, map_one,
        mul_zero, mul_one, zero_add, add_zero]
      rw [hev_proj 1 0 R10 hR10_v, hev_proj 1 0 R00 hR00_v, hev_proj 0 0 R00 hR00_v]; ring
    have hU01 : U01 = proj24 1 3 R01 := by
      simp only [U01, hQR, map_add, map_mul, hev02_X0, hev02_X2, map_zero, map_one,
        mul_zero, mul_one, zero_add, add_zero]
      rw [hev_proj 0 1 R01 hR01_v, hev_proj 0 1 R00 hR00_v, hev_proj 0 0 R00 hR00_v]; ring
    have hU11 : U11 = proj24 1 3 R11 := by
      simp only [U11, hQR, map_add, map_mul, hev02_X0, hev02_X2, map_zero, map_one,
        mul_zero, mul_one, zero_add, add_zero]
      rw [hev_proj 1 1 R11 hR11_v, hev_proj 1 1 R10 hR10_v, hev_proj 1 1 R01 hR01_v,
        hev_proj 1 1 R00 hR00_v, hev_proj 1 0 R10 hR10_v, hev_proj 1 0 R00 hR00_v,
        hev_proj 0 1 R01 hR01_v, hev_proj 0 1 R00 hR00_v, hev_proj 0 0 R00 hR00_v]; ring
    rw [hU11, hU10, hU01, hU00, embed24_proj24 h13 hR11_v, embed24_proj24 h13 hR10_v,
      embed24_proj24 h13 hR01_v, embed24_proj24 h13 hR00_v]
    exact hQR
  -- Each `U_{ij}` is multiaffine on `Fin 2`:
  have hU_MA : ∀ a b : K, (ev02 a b Q).degreeOf 0 ≤ 1 ∧ (ev02 a b Q).degreeOf 1 ≤ 1 := by
    intro a b
    have hev_deg : ∀ (k : Fin 2) (j : Fin 4), (j = if k = 0 then 1 else 3) →
        (ev02 a b Q).degreeOf k ≤ Q.degreeOf j := by
      intro k j hj
      dsimp only [ev02]
      conv_lhs => rw [as_sum Q, map_sum]
      refine (degreeOf_sum_le k _ _).trans (Finset.sup_le fun m hm ↦ ?_)
      rw [aeval_monomial, Finsupp.prod]
      refine (degreeOf_mul_le k _ _).trans ?_
      have hC0 : (algebraMap K (MvPolynomial (Fin 2) K) (Q.coeff m)).degreeOf k = 0 := by
        rw [MvPolynomial.algebraMap_eq, degreeOf_C]
      rw [hC0, zero_add]
      refine (degreeOf_prod_le k _ _).trans ?_
      have hterm : ∀ v ∈ m.support,
          ((![C a, X 0, C b, X 1] : Fin 4 → MvPolynomial (Fin 2) K) v ^ m v).degreeOf k ≤
            if v = j then m v else 0 := fun v _ ↦ by
        fin_cases k <;> fin_cases v <;> simp only [hj] <;>
          exact (degreeOf_pow_le _ _ _).trans (by simp [degreeOf_X, degreeOf_C])
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_ite_eq']
      split_ifs with hjm
      · exact degreeOf_eq_sup j Q ▸ Finset.le_sup (f := fun n : Fin 4 →₀ ℕ ↦ n j) hm
      · exact Nat.zero_le _
    exact ⟨(hev_deg 0 1 rfl).trans (hMA 1), (hev_deg 1 3 rfl).trans (hMA 3)⟩
  have hMA_sub : ∀ (F G : MvPolynomial (Fin 2) K),
      (F.degreeOf 0 ≤ 1 ∧ F.degreeOf 1 ≤ 1) → (G.degreeOf 0 ≤ 1 ∧ G.degreeOf 1 ≤ 1) →
      (F - G).degreeOf 0 ≤ 1 ∧ (F - G).degreeOf 1 ≤ 1 := fun F G hF hG ↦
    ⟨(degreeOf_sub_le 0 _ _).trans (max_le hF.1 hG.1),
     (degreeOf_sub_le 1 _ _).trans (max_le hF.2 hG.2)⟩
  have hMA_add : ∀ (F G : MvPolynomial (Fin 2) K),
      (F.degreeOf 0 ≤ 1 ∧ F.degreeOf 1 ≤ 1) → (G.degreeOf 0 ≤ 1 ∧ G.degreeOf 1 ≤ 1) →
      (F + G).degreeOf 0 ≤ 1 ∧ (F + G).degreeOf 1 ≤ 1 := fun F G hF hG ↦
    ⟨(degreeOf_add_le 0 _ _).trans (max_le hF.1 hG.1),
     (degreeOf_add_le 1 _ _).trans (max_le hF.2 hG.2)⟩
  have hU00_MA : U00.degreeOf 0 ≤ 1 ∧ U00.degreeOf 1 ≤ 1 := hU_MA 0 0
  have hU10_MA : U10.degreeOf 0 ≤ 1 ∧ U10.degreeOf 1 ≤ 1 := hMA_sub _ _ (hU_MA 1 0) (hU_MA 0 0)
  have hU01_MA : U01.degreeOf 0 ≤ 1 ∧ U01.degreeOf 1 ≤ 1 := hMA_sub _ _ (hU_MA 0 1) (hU_MA 0 0)
  have hU11_MA : U11.degreeOf 0 ≤ 1 ∧ U11.degreeOf 1 ≤ 1 :=
    hMA_add _ _ (hMA_sub _ _ (hMA_sub _ _ (hU_MA 1 1) (hU_MA 1 0)) (hU_MA 0 1)) (hU_MA 0 0)
  -- From `hdvd13`, get `C0 : MvPolynomial (Fin 2) K` with `D ∂_x U - N ∂_y U = C0 * U` for all 4 `U`s!
  obtain ⟨C4, hC4⟩ := hdvd13
  have hC4_sub : C4.vars ⊆ {1, 3} := by
    by_cases hC0 : C4 = 0
    · simp [hC0]
    · intro v hv
      have hdeg_le : ∀ w : Fin 4, w = 0 ∨ w = 2 →
          (embed24 1 3 D * pderiv 1 Q - embed24 1 3 N * pderiv 3 Q).degreeOf w ≤ 1 := by
        intro w hw
        have hDw : (embed24 1 3 D).degreeOf w = 0 := not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr
          fun h ↦ by have := embed24_vars_subset 1 3 D h; rcases hw with rfl | rfl <;> simp at this)
        have hNw : (embed24 1 3 N).degreeOf w = 0 := not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr
          fun h ↦ by have := embed24_vars_subset 1 3 N h; rcases hw with rfl | rfl <;> simp at this)
        refine (degreeOf_sub_le w _ _).trans (max_le ?_ ?_)
        · exact (degreeOf_mul_le w _ _).trans (by rw [hDw, zero_add]; exact (degreeOf_pderiv_le_self 1 w Q).trans (hMA w))
        · exact (degreeOf_mul_le w _ _).trans (by rw [hNw, zero_add]; exact (degreeOf_pderiv_le_self 3 w Q).trans (hMA w))
      fin_cases v
      · have h1 := hdeg_le 0 (Or.inl rfl)
        rw [hC4, degreeOf_mul_eq_add hirr.ne_zero hC0] at h1
        have hQ0 : Q.degreeOf 0 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (by rw [hvars]; exact mem_univ 0)
        have hC0v : C4.degreeOf 0 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hv
        omega
      · simp
      · have h1 := hdeg_le 2 (Or.inr rfl)
        rw [hC4, degreeOf_mul_eq_add hirr.ne_zero hC0] at h1
        have hQ2 : Q.degreeOf 2 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (by rw [hvars]; exact mem_univ 2)
        have hC2v : C4.degreeOf 2 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hv
        omega
      · simp
  set C0 := proj24 1 3 C4
  have hC4_eq : C4 = embed24 1 3 C0 := (embed24_proj24 h13 hC4_sub).symm
  -- Evaluate `hC4` via `ev02 a b`!
  have hev_pderiv13 : ∀ (a b : K) (F : MvPolynomial (Fin 4) K),
      ev02 a b (pderiv 1 F) = pderiv 0 (ev02 a b F) ∧
      ev02 a b (pderiv 3 F) = pderiv 1 (ev02 a b F) := by
    intro a b F
    induction F using MvPolynomial.induction_on with
    | C r => simp [ev02]
    | add p q hp hq => simp only [map_add, hp.1, hp.2, hq.1, hq.2, and_self]
    | mul_X p s ih =>
      simp only [ev02, Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, pderiv_X,
        Pi.single_apply, ih.1, ih.2]
      fin_cases s <;> simp [pderiv_X, Matrix.cons_val]
  have hev_emb13 : ∀ (a b : K) (F : MvPolynomial (Fin 2) K), ev02 a b (embed24 1 3 F) = F := by
    intro a b F
    have hcomp : (ev02 a b).comp (MvPolynomial.rename ![1, 3]) = AlgHom.id K _ :=
      MvPolynomial.algHom_ext fun s ↦ by fin_cases s <;> simp [ev02]
    exact AlgHom.congr_fun hcomp F
  have hker_ev : ∀ a b : K,
      D * pderiv 0 (ev02 a b Q) - N * pderiv 1 (ev02 a b Q) = C0 * ev02 a b Q := by
    intro a b
    have h := congrArg (ev02 a b) hC4
    rw [hC4_eq] at h
    simp only [map_sub, map_mul, hev_emb13, (hev_pderiv13 a b Q).1, (hev_pderiv13 a b Q).2] at h
    linear_combination h
  have hker_U : ∀ U ∈ ({U11, U10, U01, U00} : Finset (MvPolynomial (Fin 2) K)),
      D * pderiv 0 U - N * pderiv 1 U = C0 * U := by
    intro U hU
    simp only [mem_insert, mem_singleton] at hU
    rcases hU with rfl | rfl | rfl | rfl
    · simp only [U11, map_add, map_sub]
      linear_combination hker_ev 1 1 - hker_ev 1 0 - hker_ev 0 1 + hker_ev 0 0
    · simp only [U10, map_sub]; linear_combination hker_ev 1 0 - hker_ev 0 0
    · simp only [U01, map_sub]; linear_combination hker_ev 0 1 - hker_ev 0 0
    · exact hker_ev 0 0
  -- All 4 polynomials `U11, U10, U01, U00` span a 2D subspace of `K[Y1, Y3]`!
  -- First show NOT all 4 lie in a 1D subspace (else `Q` factors, contradicting `Irreducible Q`!).
  let Uvec : Fin 4 → MvPolynomial (Fin 2) K := ![U11, U10, U01, U00]
  have hUvec_MA : ∀ k : Fin 4, (Uvec k).degreeOf 0 ≤ 1 ∧ (Uvec k).degreeOf 1 ≤ 1 := by
    intro k; fin_cases k; exact hU11_MA; exact hU10_MA; exact hU01_MA; exact hU00_MA
  have hUvec_ker : ∀ k : Fin 4, D * pderiv 0 (Uvec k) - N * pderiv 1 (Uvec k) = C0 * Uvec k := by
    intro k; fin_cases k
    · exact hker_U U11 (by simp)
    · exact hker_U U10 (by simp)
    · exact hker_U U01 (by simp)
    · exact hker_U U00 (by simp)
  -- Find two linearly independent elements `V1 = Uvec k1`, `V0 = Uvec k2` among `{U11, U10, U01, U00}`!
  have hex_pair : ∃ k1 k2 : Fin 4,
      ∀ a b : K, C a * Uvec k1 + C b * Uvec k2 = 0 → a = 0 ∧ b = 0 := by
    by_contra hdep; push Not at hdep
    -- Every pair is dependent ⇒ all 4 are scalar multiples of one nonzero `V`!
    have hex_nz : ∃ k0 : Fin 4, Uvec k0 ≠ 0 := by
      by_contra h0; push Not at h0
      have : Q = 0 := by
        rw [hQ_decomp]
        change embed24 1 3 (Uvec 0) * (X 0 * X 2) + embed24 1 3 (Uvec 1) * X 0 +
          embed24 1 3 (Uvec 2) * X 2 + embed24 1 3 (Uvec 3) = 0
        rw [h0 0, h0 1, h0 2, h0 3]; simp [embed24]
      exact hirr.ne_zero this
    obtain ⟨k0, hk0⟩ := hex_nz
    have hall_mult : ∀ k : Fin 4, ∃ c : K, Uvec k = C c * Uvec k0 := by
      intro k
      obtain ⟨a, b, hrel, hne⟩ := hdep k k0
      by_cases ha : a = 0
      · subst ha; simp only [map_zero, zero_mul, zero_add] at hrel
        have hb : b ≠ 0 := hne rfl
        exact ((mul_eq_zero.mp hrel).resolve_left (C_ne_zero.mpr hb) |> hk0).elim
      · refine ⟨-b / a, ?_⟩
        have h1 : C a * Uvec k = C (-b) * Uvec k0 := by simp only [map_neg]; linear_combination hrel
        have h2 := congrArg (C a⁻¹ * ·) h1
        simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, map_one, one_mul] at h2
        rw [h2]; congr 2; ring
    choose c hc using hall_mult
    have hfac : Q = embed24 1 3 (Uvec k0) *
        (C (c 0) * (X 0 * X 2) + C (c 1) * X 0 + C (c 2) * X 2 + C (c 3)) := by
      rw [hQ_decomp]
      change embed24 1 3 (Uvec 0) * (X 0 * X 2) + embed24 1 3 (Uvec 1) * X 0 +
        embed24 1 3 (Uvec 2) * X 2 + embed24 1 3 (Uvec 3) = _
      rw [hc 0, hc 1, hc 2, hc 3]
      simp only [embed24, map_mul, rename_C]; ring
    rcases hirr.isUnit_or_isUnit hfac with hu1 | hu2
    · have hv1 : (embed24 1 3 (Uvec k0)).vars = ∅ := vars_eq_empty_of_isUnit_field hu1
      have hsub2 : (C (c 0) * (X 0 * X 2) + C (c 1) * X 0 + C (c 2) * X 2 + C (c 3) :
          MvPolynomial (Fin 4) K).vars ⊆ {0, 2} := by
        refine (vars_add_subset _ _).trans (union_subset ?_ (by simp))
        refine (vars_add_subset _ _).trans (union_subset ?_ ((vars_mul _ _).trans (by simp [vars_X])))
        refine (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans
          (union_subset (by simp) ((vars_mul _ _).trans (by simp [vars_X]))))
          ((vars_mul _ _).trans (by simp [vars_X])))
      have hQsub : Q.vars ⊆ {0, 2} := by
        rw [hfac]; exact (vars_mul _ _).trans (by rw [hv1, empty_union]; exact hsub2)
      have : (1 : Fin 4) ∈ Q.vars := by rw [hvars]; exact mem_univ 1
      have := hQsub this; simp at this
    · have hv2 : (C (c 0) * (X 0 * X 2) + C (c 1) * X 0 + C (c 2) * X 2 + C (c 3) :
          MvPolynomial (Fin 4) K).vars = ∅ := vars_eq_empty_of_isUnit_field hu2
      have hQsub : Q.vars ⊆ {1, 3} := by
        rw [hfac]; exact (vars_mul _ _).trans (by rw [hv2, union_empty]; exact embed24_vars_subset 1 3 _)
      have : (0 : Fin 4) ∈ Q.vars := by rw [hvars]; exact mem_univ 0
      have := hQsub this; simp at this
  obtain ⟨k1, k2, hindep⟩ := hex_pair
  set V1 := Uvec k1; set V0 := Uvec k2
  -- Every `Uvec k` is a `K`-linear combination of `V1, V0` (by `ker_deriv_dim_le_two`)!
  have hspan : ∀ k : Fin 4, ∃ p q : K, Uvec k = C p * V1 + C q * V0 := by
    intro k
    obtain ⟨s, hs_ne, hs_eq⟩ := ker_deriv_dim_le_two hD hN ![V1, V0, Uvec k]
      (fun j ↦ by fin_cases j; exact hUvec_MA k1; exact hUvec_MA k2; exact hUvec_MA k)
      (fun j ↦ by fin_cases j; exact hUvec_ker k1; exact hUvec_ker k2; exact hUvec_ker k)
    simp only [Matrix.cons_val] at hs_eq
    have hs2 : s 2 ≠ 0 := by
      intro h0; rw [h0, map_zero, zero_mul, add_zero] at hs_eq
      obtain ⟨h0', h1'⟩ := hindep (s 0) (s 1) hs_eq
      rcases hs_ne with h | h | h
      · exact h h0'
      · exact h h1'
      · exact h h0
    refine ⟨-s 0 / s 2, -s 1 / s 2, ?_⟩
    have h1 : C (s 2) * Uvec k = C (-s 0) * V1 + C (-s 1) * V0 := by
      simp only [map_neg]; linear_combination hs_eq
    have h2 := congrArg (C (s 2)⁻¹ * ·) h1
    simp only [mul_add, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hs2, map_one, one_mul] at h2
    rw [h2]; congr 2 <;> congr 1 <;> ring
  choose p q hpq using hspan
  -- So `Q = embed24 0 2 W1 * embed24 1 3 V1 + embed24 0 2 W0 * embed24 1 3 V0`!
  let W1 : MvPolynomial (Fin 2) K := ma2 (p 0) (p 1) (p 2) (p 3)
  let W0 : MvPolynomial (Fin 2) K := ma2 (q 0) (q 1) (q 2) (q 3)
  have hQ_vw : Q = embed24 0 2 W1 * embed24 1 3 V1 + embed24 0 2 W0 * embed24 1 3 V0 := by
    rw [hQ_decomp]
    change embed24 1 3 (Uvec 0) * (X 0 * X 2) + embed24 1 3 (Uvec 1) * X 0 +
      embed24 1 3 (Uvec 2) * X 2 + embed24 1 3 (Uvec 3) = _
    rw [hpq 0, hpq 1, hpq 2, hpq 3]
    simp only [W1, W0, ma2, embed24, map_add, map_mul, rename_C, rename_X, Matrix.cons_val]
    ring
  -- Express `V1, V0` via `ma2`:
  obtain ⟨a11, a10, a01, a00, hV1_eq⟩ := eq_ma2_of_deg_le_one (hUvec_MA k1).1 (hUvec_MA k1).2
  obtain ⟨b11, b10, b01, b00, hV0_eq⟩ := eq_ma2_of_deg_le_one (hUvec_MA k2).1 (hUvec_MA k2).2
  -- Show `W0 ≠ 0` and `V0 ≠ 0` and non-degeneracy of `(V1, V0)` and `(W1, W0)`:
  have hW_indep : ∀ a b : K, C a * W1 + C b * W0 = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    by_contra hne
    have hne' : a ≠ 0 ∨ b ≠ 0 := not_and_or.mp hne
    -- Then `W1, W0` are proportional, so `Q` factors!
    rcases hne' with ha | hb
    · have hW1 : W1 = C (-b / a) * W0 := by
        have h1 : C a * W1 = C (-b) * W0 := by simp only [map_neg]; linear_combination hab
        have h2 := congrArg (C a⁻¹ * ·) h1
        simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, map_one, one_mul] at h2
        rw [h2]; congr 2; ring
      have hfac : Q = embed24 0 2 W0 * embed24 1 3 (C (-b / a) * V1 + V0) := by
        rw [hQ_vw, hW1]; simp only [embed24, map_add, map_mul, rename_C]; ring
      rcases hirr.isUnit_or_isUnit hfac with hu1 | hu2
      · have hv1 := vars_eq_empty_of_isUnit_field hu1
        have hQsub : Q.vars ⊆ {1, 3} := by
          rw [hfac]; exact (vars_mul _ _).trans (by rw [hv1, empty_union]; exact embed24_vars_subset 1 3 _)
        have := hQsub (by rw [hvars]; exact mem_univ 0); simp at this
      · have hv2 := vars_eq_empty_of_isUnit_field hu2
        have hQsub : Q.vars ⊆ {0, 2} := by
          rw [hfac]; exact (vars_mul _ _).trans (by rw [hv2, union_empty]; exact embed24_vars_subset 0 2 _)
        have := hQsub (by rw [hvars]; exact mem_univ 1); simp at this
    · have hW0 : W0 = C (-a / b) * W1 := by
        have h1 : C b * W0 = C (-a) * W1 := by simp only [map_neg]; linear_combination hab
        have h2 := congrArg (C b⁻¹ * ·) h1
        simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hb, map_one, one_mul] at h2
        rw [h2]; congr 2; ring
      have hfac : Q = embed24 0 2 W1 * embed24 1 3 (V1 + C (-a / b) * V0) := by
        rw [hQ_vw, hW0]; simp only [embed24, map_add, map_mul, rename_C]; ring
      rcases hirr.isUnit_or_isUnit hfac with hu1 | hu2
      · have hv1 := vars_eq_empty_of_isUnit_field hu1
        have hQsub : Q.vars ⊆ {1, 3} := by
          rw [hfac]; exact (vars_mul _ _).trans (by rw [hv1, empty_union]; exact embed24_vars_subset 1 3 _)
        have := hQsub (by rw [hvars]; exact mem_univ 0); simp at this
      · have hv2 := vars_eq_empty_of_isUnit_field hu2
        have hQsub : Q.vars ⊆ {0, 2} := by
          rw [hfac]; exact (vars_mul _ _).trans (by rw [hv2, union_empty]; exact embed24_vars_subset 0 2 _)
        have := hQsub (by rw [hvars]; exact mem_univ 1); simp at this
  have hW0_ne : W0 ≠ 0 := fun h0 ↦ one_ne_zero (hW_indep 0 1 (by simp [h0])).2
  have hV0_ne : V0 ≠ 0 := fun h0 ↦ one_ne_zero (hindep 0 1 (by simp [h0])).2
  -- Show `D * W_x(V1, V0) = N * W_y(V1, V0)` and `D * W_x(W1, W0) = N * W_y(W1, W0)`!
  have h13_wronsk : D * (pderiv 0 V1 * V0 - V1 * pderiv 0 V0) =
      N * (pderiv 1 V1 * V0 - V1 * pderiv 1 V0) := by
    have hV1_ker : D * pderiv 0 V1 - N * pderiv 1 V1 = C0 * V1 := hUvec_ker k1
    have hV0_ker : D * pderiv 0 V0 - N * pderiv 1 V0 = C0 * V0 := hUvec_ker k2
    linear_combination V0 * hV1_ker - V1 * hV0_ker
  have h02_wronsk : D * (pderiv 0 W1 * W0 - W1 * pderiv 0 W0) =
      N * (pderiv 1 W1 * W0 - W1 * pderiv 1 W0) := by
    obtain ⟨C4', hC4'⟩ := hdvd02
    have hrel : embed24 0 2 (W1 * (D * pderiv 0 W0 - N * pderiv 1 W0) -
          W0 * (D * pderiv 0 W1 - N * pderiv 1 W1)) * embed24 1 3 V0 =
        embed24 0 2 W1 * (embed24 0 2 D * pderiv 0 Q - embed24 0 2 N * pderiv 2 Q) -
        embed24 0 2 (D * pderiv 0 W1 - N * pderiv 1 W1) * Q := by
      have hp0Q : pderiv 0 Q = embed24 0 2 (pderiv 0 W1) * embed24 1 3 V1 +
          embed24 0 2 (pderiv 0 W0) * embed24 1 3 V0 := by
        rw [hQ_vw, map_add, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          embed24_pderiv_0 h02 W1, embed24_pderiv_0 h02 W0]
        have hV1_0 : pderiv 0 (embed24 1 3 V1) = 0 :=
          pderiv_eq_zero_of_notMem_vars fun h ↦ by have := embed24_vars_subset 1 3 V1 h; simp at this
        have hV0_0 : pderiv 0 (embed24 1 3 V0) = 0 :=
          pderiv_eq_zero_of_notMem_vars fun h ↦ by have := embed24_vars_subset 1 3 V0 h; simp at this
        rw [hV1_0, hV0_0]; ring
      have hp2Q : pderiv 2 Q = embed24 0 2 (pderiv 1 W1) * embed24 1 3 V1 +
          embed24 0 2 (pderiv 1 W0) * embed24 1 3 V0 := by
        rw [hQ_vw, map_add, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          embed24_pderiv_1 h02 W1, embed24_pderiv_1 h02 W0]
        have hV1_2 : pderiv 2 (embed24 1 3 V1) = 0 :=
          pderiv_eq_zero_of_notMem_vars fun h ↦ by have := embed24_vars_subset 1 3 V1 h; simp at this
        have hV0_2 : pderiv 2 (embed24 1 3 V0) = 0 :=
          pderiv_eq_zero_of_notMem_vars fun h ↦ by have := embed24_vars_subset 1 3 V0 h; simp at this
        rw [hV1_2, hV0_2]; ring
      rw [hp0Q, hp2Q, hQ_vw]
      simp only [embed24, map_sub, map_mul]; ring
    have hdvd_prod : Q ∣ embed24 0 2 (W1 * (D * pderiv 0 W0 - N * pderiv 1 W0) -
        W0 * (D * pderiv 0 W1 - N * pderiv 1 W1)) * embed24 1 3 V0 := by
      rw [hrel, hC4']
      exact ⟨embed24 0 2 W1 * C4' - embed24 0 2 (D * pderiv 0 W1 - N * pderiv 1 W1), by ring⟩
    have hnot_V0 : ¬ Q ∣ embed24 1 3 V0 := fun ⟨U, hU⟩ ↦ by
      have hne : embed24 1 3 V0 ≠ 0 := fun h0 ↦ hV0_ne (embed24_injective h13 (by unfold embed24 at *; rwa [map_zero]))
      have hU0 : U ≠ 0 := fun h ↦ hne (by rw [hU, h, mul_zero])
      have hdeg := congrArg (degreeOf 0) hU
      rw [degreeOf_mul_eq_add hirr.ne_zero hU0] at hdeg
      have hv0 : (embed24 1 3 V0).degreeOf 0 = 0 := not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr
        fun h ↦ by have := embed24_vars_subset 1 3 V0 h; simp at this)
      have hQ0 : Q.degreeOf 0 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (by rw [hvars]; exact mem_univ 0)
      omega
    have hdvd_left := (hirr.prime.dvd_or_dvd hdvd_prod).resolve_right hnot_V0
    have hzero_emb : embed24 0 2 (W1 * (D * pderiv 0 W0 - N * pderiv 1 W0) -
        W0 * (D * pderiv 0 W1 - N * pderiv 1 W1)) = 0 := by
      by_contra hne
      obtain ⟨U, hU⟩ := hdvd_left
      have hU0 : U ≠ 0 := fun h ↦ hne (by rw [hU, h, mul_zero])
      have hdeg := congrArg (degreeOf 1) hU
      rw [degreeOf_mul_eq_add hirr.ne_zero hU0] at hdeg
      have hv1 : (embed24 0 2 (W1 * (D * pderiv 0 W0 - N * pderiv 1 W0) -
          W0 * (D * pderiv 0 W1 - N * pderiv 1 W1))).degreeOf 1 = 0 :=
        not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr
          fun h ↦ by have := embed24_vars_subset 0 2 _ h; simp at this)
      have hQ1 : Q.degreeOf 1 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (by rw [hvars]; exact mem_univ 1)
      omega
    have hzero : W1 * (D * pderiv 0 W0 - N * pderiv 1 W0) -
        W0 * (D * pderiv 0 W1 - N * pderiv 1 W1) = 0 :=
      embed24_injective (K := K) h02 (by unfold embed24 at *; rwa [map_zero])
    linear_combination -hzero
  -- Check Wronskians of `(V1, V0)` and `(W1, W0)` are nonzero!
  have hwronsk_ne : ∀ (r11 r10 r01 r00 s11 s10 s01 s00 : K),
      (∀ a b : K, C a * ma2 r11 r10 r01 r00 + C b * ma2 s11 s10 s01 s00 = 0 → a = 0 ∧ b = 0) →
      (∀ (u v : MvPolynomial (Fin 2) K), u ≠ 0 →
        ¬ (ma2 r11 r10 r01 r00 = u * ma2 s11 s10 s01 s00)) →
      (pderiv 0 (ma2 r11 r10 r01 r00) * ma2 s11 s10 s01 s00 -
        ma2 r11 r10 r01 r00 * pderiv 0 (ma2 s11 s10 s01 s00) ≠ 0) →
      wronskX r11 r10 r01 r00 s11 s10 s01 s00 ≠ (0, 0, 0) := by
    intro r11 r10 r01 r00 s11 s10 s01 s00 _ _ hne h0
    apply hne
    have hpoly : pderiv 0 (ma2 r11 r10 r01 r00) * ma2 s11 s10 s01 s00 -
        ma2 r11 r10 r01 r00 * pderiv 0 (ma2 s11 s10 s01 s00) =
        let w := wronskX r11 r10 r01 r00 s11 s10 s01 s00
        C w.1 * X 1 ^ 2 + C w.2.1 * X 1 + C w.2.2 := by
      simp only [ma2, wronskX, map_add, map_sub, map_mul, Derivation.leibniz, smul_eq_mul,
        pderiv_C, pderiv_X, Pi.single_apply, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
        Fin.reduceEq]; ring
    rw [hpoly, h0]; simp
  have hWxV_ne : pderiv 0 V1 * V0 - V1 * pderiv 0 V0 ≠ 0 := by
    intro h0
    have hV10 : (pderiv 0 V1).vars ⊆ {1} := fun v hv ↦ by
      have hne0 : v ≠ 0 := fun h ↦ notMem_vars_pderiv_of_deg_le_one (hUvec_MA k1).1 (h ▸ hv)
      fin_cases v; exact (hne0 rfl).elim; simp
    have hV00 : (pderiv 0 V0).vars ⊆ {1} := fun v hv ↦ by
      have hne0 : v ≠ 0 := fun h ↦ notMem_vars_pderiv_of_deg_le_one (hUvec_MA k2).1 (h ▸ hv)
      fin_cases v; exact (hne0 rfl).elim; simp
    -- Since `pderiv 0 V1 * V0 = V1 * pderiv 0 V0`, if `pderiv 0 V1 = 0` and `pderiv 0 V0 = 0`, then `1 ∉ Q.vars`!
    by_cases h1 : pderiv 0 V1 = 0
    · have h2 : pderiv 0 V0 = 0 := by
        rw [h1, zero_mul, zero_sub, neg_eq_zero] at h0
        have hV1_ne : V1 ≠ 0 := fun hv ↦ one_ne_zero (hindep 1 0 (by simp [hv])).1
        exact (mul_eq_zero.mp h0).resolve_left hV1_ne
      have hp1Q : pderiv 1 Q = 0 := by
        rw [hQ_vw, map_add, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          embed24_pderiv_0 h13 V1, embed24_pderiv_0 h13 V0, h1, h2]
        have hW1_1 : pderiv 1 (embed24 0 2 W1) = 0 :=
          pderiv_eq_zero_of_notMem_vars fun h ↦ by have := embed24_vars_subset 0 2 W1 h; simp at this
        have hW0_1 : pderiv 1 (embed24 0 2 W0) = 0 :=
          pderiv_eq_zero_of_notMem_vars fun h ↦ by have := embed24_vars_subset 0 2 W0 h; simp at this
        rw [hW1_1, hW0_1]; simp [embed24]
      have h1Q : (1 : Fin 4) ∈ Q.vars := by rw [hvars]; exact mem_univ 1
      have hdeg1 : Q.degreeOf 1 = 1 := by
        have hge : Q.degreeOf 1 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp h1Q
        have hle := hMA 1; omega
      have := eq_pderiv_mul_X_add_of_deg_le_one (hMA 1)
      rw [hp1Q, zero_mul, zero_add] at this
      exact notMem_vars_evalVarZero 1 Q (this ▸ h1Q)
    · -- `pderiv 0 V1 ≠ 0` and `V0` has `deg_0 ≤ 1`; `V1 = (pderiv 0 V1) * X 0 + evalVarZero 0 V1`,
      -- `V0 = (pderiv 0 V0) * X 0 + evalVarZero 0 V0`, and `h0` says `pderiv 0 V1 * evalVarZero 0 V0 = pderiv 0 V0 * evalVarZero 0 V1`!
      -- So `Q` is divisible by a non-unit factor in `K[Y1]` (or `K[Y3]`)!
      have hV1_s := eq_pderiv_mul_X_add_of_deg_le_one (hUvec_MA k1).1
      have hV0_s := eq_pderiv_mul_X_add_of_deg_le_one (hUvec_MA k2).1
      have hprod_eq : pderiv 0 V1 * V0 = pderiv 0 V0 * V1 := by linear_combination h0
      have hQ_mul : embed24 1 3 (pderiv 0 V1) * Q =
          embed24 1 3 V1 * (embed24 0 2 W1 * embed24 1 3 (pderiv 0 V1) +
            embed24 0 2 W0 * embed24 1 3 (pderiv 0 V0)) := by
        rw [hQ_vw]
        have hemb := congrArg (embed24 (K := K) 1 3) hprod_eq
        simp only [embed24, map_mul] at hemb ⊢
        linear_combination rename ![0, 2] W0 * hemb
      -- Since `Q` is irreducible and `0 ∉ (embed24 1 3 V1).vars`, `Q` cannot divide `embed24 1 3 V1`,
      -- so `Q ∣ (embed24 0 2 W1 * embed24 1 3 (pderiv 0 V1) + embed24 0 2 W0 * embed24 1 3 (pderiv 0 V0))`,
      -- whose `degreeOf 1 = 0`! Contradiction to `1 ∈ Q.vars`!
      have hdvd_rhs : Q ∣ embed24 1 3 V1 * (embed24 0 2 W1 * embed24 1 3 (pderiv 0 V1) +
          embed24 0 2 W0 * embed24 1 3 (pderiv 0 V0)) :=
        ⟨embed24 1 3 (pderiv 0 V1), by linear_combination -hQ_mul⟩
      have hnot_V1 : ¬ Q ∣ embed24 1 3 V1 := fun ⟨U, hU⟩ ↦ by
        have hV1_ne : V1 ≠ 0 := fun hv ↦ one_ne_zero (hindep 1 0 (by simp [hv])).1
        have hne : embed24 1 3 V1 ≠ 0 := fun h' ↦ hV1_ne (embed24_injective h13 (by unfold embed24 at *; rwa [map_zero]))
        have hU0 : U ≠ 0 := fun h' ↦ hne (by rw [hU, h', mul_zero])
        have hdeg := congrArg (degreeOf 0) hU
        rw [degreeOf_mul_eq_add hirr.ne_zero hU0] at hdeg
        have hv0 : (embed24 1 3 V1).degreeOf 0 = 0 := not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr
          fun h ↦ by have := embed24_vars_subset 1 3 V1 h; simp at this)
        have hQ0 : Q.degreeOf 0 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (by rw [hvars]; exact mem_univ 0)
        omega
      obtain ⟨U, hU⟩ := (hirr.prime.dvd_or_dvd hdvd_rhs).resolve_left hnot_V1
      have hRHS_ne : embed24 0 2 W1 * embed24 1 3 (pderiv 0 V1) +
          embed24 0 2 W0 * embed24 1 3 (pderiv 0 V0) ≠ 0 := fun hzero ↦ by
        rw [hzero, mul_zero] at hQ_mul
        have hp1_ne : embed24 1 3 (pderiv 0 V1) ≠ 0 := fun h' ↦
          h1 (embed24_injective h13 (by unfold embed24 at *; rwa [map_zero]))
        exact hirr.ne_zero ((mul_eq_zero.mp hQ_mul).resolve_left hp1_ne)
      have hU0 : U ≠ 0 := fun h' ↦ hRHS_ne (by rw [hU, h', mul_zero])
      have hdeg := congrArg (degreeOf 1) hU
      rw [degreeOf_mul_eq_add hirr.ne_zero hU0] at hdeg
      have hRHS_deg1 : (embed24 0 2 W1 * embed24 1 3 (pderiv 0 V1) +
          embed24 0 2 W0 * embed24 1 3 (pderiv 0 V0)).degreeOf 1 = 0 := by
        refine not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr fun h ↦ ?_)
        have hsub : (embed24 0 2 W1 * embed24 1 3 (pderiv 0 V1) +
            embed24 0 2 W0 * embed24 1 3 (pderiv 0 V0)).vars ⊆ {0, 2, 3} := by
          refine (vars_add_subset _ _).trans (union_subset ?_ ?_)
          · refine (vars_mul _ _).trans (union_subset ((embed24_vars_subset 0 2 W1).trans (by decide)) ?_)
            intro v hv; have := MvPolynomial.vars_rename ![1, 3] (pderiv 0 V1) hv
            simp only [Finset.mem_image] at this; obtain ⟨s, hs, rfl⟩ := this
            have := hV10 hs; simp only [mem_singleton] at this; subst this; simp
          · refine (vars_mul _ _).trans (union_subset ((embed24_vars_subset 0 2 W0).trans (by decide)) ?_)
            intro v hv; have := MvPolynomial.vars_rename ![1, 3] (pderiv 0 V0) hv
            simp only [Finset.mem_image] at this; obtain ⟨s, hs, rfl⟩ := this
            have := hV00 hs; simp only [mem_singleton] at this; subst this; simp
        have := hsub h; simp at this
      have hQ1 : Q.degreeOf 1 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (by rw [hvars]; exact mem_univ 1)
      omega
  have hWyV_ne : pderiv 1 V1 * V0 - V1 * pderiv 1 V0 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at h13_wronsk
    exact hWxV_ne ((mul_eq_zero.mp h13_wronsk).resolve_left hD)
  have hWxW_ne : pderiv 0 W1 * W0 - W1 * pderiv 0 W0 ≠ 0 := by
    intro h0
    by_cases h1 : pderiv 0 W1 = 0
    · have h2 : pderiv 0 W0 = 0 := by
        rw [h1, zero_mul, zero_sub, neg_eq_zero] at h0
        have hW1_ne : W1 ≠ 0 := fun hw ↦ one_ne_zero (hW_indep 1 0 (by simp [hw])).1
        exact (mul_eq_zero.mp h0).resolve_left hW1_ne
      have hp0Q : pderiv 0 Q = 0 := by
        rw [hQ_vw, map_add, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          embed24_pderiv_0 h02 W1, embed24_pderiv_0 h02 W0, h1, h2]
        have hV1_0 : pderiv 0 (embed24 1 3 V1) = 0 :=
          pderiv_eq_zero_of_notMem_vars fun h ↦ by have := embed24_vars_subset 1 3 V1 h; simp at this
        have hV0_0 : pderiv 0 (embed24 1 3 V0) = 0 :=
          pderiv_eq_zero_of_notMem_vars fun h ↦ by have := embed24_vars_subset 1 3 V0 h; simp at this
        rw [hV1_0, hV0_0]; simp [embed24]
      have h0Q : (0 : Fin 4) ∈ Q.vars := by rw [hvars]; exact mem_univ 0
      have := eq_pderiv_mul_X_add_of_deg_le_one (hMA 0)
      rw [hp0Q, zero_mul, zero_add] at this
      exact notMem_vars_evalVarZero 0 Q (this ▸ h0Q)
    · have hprod_eq : pderiv 0 W1 * W0 = pderiv 0 W0 * W1 := by linear_combination h0
      have hQ_mul : embed24 0 2 (pderiv 0 W1) * Q =
          embed24 0 2 W1 * (embed24 0 2 (pderiv 0 W1) * embed24 1 3 V1 +
            embed24 0 2 (pderiv 0 W0) * embed24 1 3 V0) := by
        rw [hQ_vw]
        have hemb := congrArg (embed24 (K := K) 0 2) hprod_eq
        simp only [embed24, map_mul] at hemb ⊢
        linear_combination rename ![1, 3] V0 * hemb
      have hdvd_rhs : Q ∣ embed24 0 2 W1 * (embed24 0 2 (pderiv 0 W1) * embed24 1 3 V1 +
          embed24 0 2 (pderiv 0 W0) * embed24 1 3 V0) :=
        ⟨embed24 0 2 (pderiv 0 W1), by linear_combination -hQ_mul⟩
      have hnot_W1 : ¬ Q ∣ embed24 0 2 W1 := fun ⟨U, hU⟩ ↦ by
        have hW1_ne : W1 ≠ 0 := fun hw ↦ one_ne_zero (hW_indep 1 0 (by simp [hw])).1
        have hne : embed24 0 2 W1 ≠ 0 := fun h' ↦ hW1_ne (embed24_injective h02 (by unfold embed24 at *; rwa [map_zero]))
        have hU0 : U ≠ 0 := fun h' ↦ hne (by rw [hU, h', mul_zero])
        have hdeg := congrArg (degreeOf 1) hU
        rw [degreeOf_mul_eq_add hirr.ne_zero hU0] at hdeg
        have hv1 : (embed24 0 2 W1).degreeOf 1 = 0 := not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr
          fun h ↦ by have := embed24_vars_subset 0 2 W1 h; simp at this)
        have hQ1 : Q.degreeOf 1 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (by rw [hvars]; exact mem_univ 1)
        omega
      obtain ⟨U, hU⟩ := (hirr.prime.dvd_or_dvd hdvd_rhs).resolve_left hnot_W1
      have hRHS_ne : embed24 0 2 (pderiv 0 W1) * embed24 1 3 V1 +
          embed24 0 2 (pderiv 0 W0) * embed24 1 3 V0 ≠ 0 := fun hzero ↦ by
        rw [hzero, mul_zero] at hQ_mul
        have hp0_ne : embed24 0 2 (pderiv 0 W1) ≠ 0 := fun h' ↦
          h1 (embed24_injective h02 (by unfold embed24 at *; rwa [map_zero]))
        exact hirr.ne_zero ((mul_eq_zero.mp hQ_mul).resolve_left hp0_ne)
      have hU0 : U ≠ 0 := fun h' ↦ hRHS_ne (by rw [hU, h', mul_zero])
      have hdeg := congrArg (degreeOf 0) hU
      rw [degreeOf_mul_eq_add hirr.ne_zero hU0] at hdeg
      have hW_deg0 : ∀ (a b c d : K), (pderiv 0 (ma2 a b c d)).vars ⊆ {1} := by
        intro a b c d v hv
        have : pderiv 0 (ma2 a b c d) = C a * X 1 + C b := by
          simp only [ma2, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X,
            Pi.single_apply, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add]; ring
        rw [this] at hv
        have hsub' : (C a * X 1 + C b : MvPolynomial (Fin 2) K).vars ⊆ {1} :=
          (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (by simp [vars_X])) (by simp))
        exact hsub' hv
      have hRHS_deg0 : (embed24 0 2 (pderiv 0 W1) * embed24 1 3 V1 +
          embed24 0 2 (pderiv 0 W0) * embed24 1 3 V0).degreeOf 0 = 0 := by
        refine not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr fun h ↦ ?_)
        have hsub : (embed24 0 2 (pderiv 0 W1) * embed24 1 3 V1 +
            embed24 0 2 (pderiv 0 W0) * embed24 1 3 V0).vars ⊆ {1, 2, 3} := by
          refine (vars_add_subset _ _).trans (union_subset ?_ ?_)
          · refine (vars_mul _ _).trans (union_subset ?_ ((embed24_vars_subset 1 3 V1).trans (by decide)))
            intro v hv; have := MvPolynomial.vars_rename ![0, 2] (pderiv 0 W1) hv
            simp only [Finset.mem_image] at this; obtain ⟨s, hs, rfl⟩ := this
            have := hW_deg0 (p 0) (p 1) (p 2) (p 3) hs; simp only [mem_singleton] at this; subst this; simp
          · refine (vars_mul _ _).trans (union_subset ?_ ((embed24_vars_subset 1 3 V0).trans (by decide)))
            intro v hv; have := MvPolynomial.vars_rename ![0, 2] (pderiv 0 W0) hv
            simp only [Finset.mem_image] at this; obtain ⟨s, hs, rfl⟩ := this
            have := hW_deg0 (q 0) (q 1) (q 2) (q 3) hs; simp only [mem_singleton] at this; subst this; simp
        have := hsub h; simp at this
      have hQ0 : Q.degreeOf 0 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (by rw [hvars]; exact mem_univ 0)
      omega
  have hWyW_ne : pderiv 1 W1 * W0 - W1 * pderiv 1 W0 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at h02_wronsk
    exact hWxW_ne ((mul_eq_zero.mp h02_wronsk).resolve_left hD)
  -- Eliminate `(D, N)` to get `W_x(V1, V0) * W_y(W1, W0) = W_y(V1, V0) * W_x(W1, W0)`!
  have hratio : (pderiv 0 (ma2 a11 a10 a01 a00) * ma2 b11 b10 b01 b00 -
        ma2 a11 a10 a01 a00 * pderiv 0 (ma2 b11 b10 b01 b00)) *
      (pderiv 1 (ma2 (p 0) (p 1) (p 2) (p 3)) * ma2 (q 0) (q 1) (q 2) (q 3) -
        ma2 (p 0) (p 1) (p 2) (p 3) * pderiv 1 (ma2 (q 0) (q 1) (q 2) (q 3))) =
      (pderiv 1 (ma2 a11 a10 a01 a00) * ma2 b11 b10 b01 b00 -
        ma2 a11 a10 a01 a00 * pderiv 1 (ma2 b11 b10 b01 b00)) *
      (pderiv 0 (ma2 (p 0) (p 1) (p 2) (p 3)) * ma2 (q 0) (q 1) (q 2) (q 3) -
        ma2 (p 0) (p 1) (p 2) (p 3) * pderiv 0 (ma2 (q 0) (q 1) (q 2) (q 3))) := by
    rw [← hV1_eq, ← hV0_eq]
    have hmul : D * ((pderiv 0 V1 * V0 - V1 * pderiv 0 V0) * (pderiv 1 W1 * W0 - W1 * pderiv 1 W0) -
        (pderiv 1 V1 * V0 - V1 * pderiv 1 V0) * (pderiv 0 W1 * W0 - W1 * pderiv 0 W0)) = 0 := by
      linear_combination (pderiv 1 W1 * W0 - W1 * pderiv 1 W0) * h13_wronsk -
        (pderiv 1 V1 * V0 - V1 * pderiv 1 V0) * h02_wronsk
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hD)
  -- Convert Wronskian nonvanishing to `wronskX/Y ≠ (0, 0, 0)`:
  have hW_of_poly : ∀ (r11 r10 r01 r00 s11 s10 s01 s00 : K),
      (pderiv 0 (ma2 r11 r10 r01 r00) * ma2 s11 s10 s01 s00 -
        ma2 r11 r10 r01 r00 * pderiv 0 (ma2 s11 s10 s01 s00) ≠ 0 →
        wronskX r11 r10 r01 r00 s11 s10 s01 s00 ≠ (0, 0, 0)) ∧
      (pderiv 1 (ma2 r11 r10 r01 r00) * ma2 s11 s10 s01 s00 -
        ma2 r11 r10 r01 r00 * pderiv 1 (ma2 s11 s10 s01 s00) ≠ 0 →
        wronskY r11 r10 r01 r00 s11 s10 s01 s00 ≠ (0, 0, 0)) := by
    intro r11 r10 r01 r00 s11 s10 s01 s00
    constructor
    · intro hne h0; apply hne
      have hp : pderiv 0 (ma2 r11 r10 r01 r00) * ma2 s11 s10 s01 s00 -
          ma2 r11 r10 r01 r00 * pderiv 0 (ma2 s11 s10 s01 s00) =
          let w := wronskX r11 r10 r01 r00 s11 s10 s01 s00
          C w.1 * X 1 ^ 2 + C w.2.1 * X 1 + C w.2.2 := by
        simp only [ma2, wronskX, map_add, map_sub, map_mul, Derivation.leibniz, smul_eq_mul,
          pderiv_C, pderiv_X, Pi.single_apply, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
          Fin.reduceEq]; ring
      rw [hp, h0]; simp
    · intro hne h0; apply hne
      have hp : pderiv 1 (ma2 r11 r10 r01 r00) * ma2 s11 s10 s01 s00 -
          ma2 r11 r10 r01 r00 * pderiv 1 (ma2 s11 s10 s01 s00) =
          let w := wronskY r11 r10 r01 r00 s11 s10 s01 s00
          C w.1 * X 0 ^ 2 + C w.2.1 * X 0 + C w.2.2 := by
        simp only [ma2, wronskY, map_add, map_sub, map_mul, Derivation.leibniz, smul_eq_mul,
          pderiv_C, pderiv_X, Pi.single_apply, ↓reduceIte, mul_one, mul_zero, add_zero, Fin.reduceEq]; ring
      rw [hp, h0]; simp
  have hWxV' := (hW_of_poly a11 a10 a01 a00 b11 b10 b01 b00).1 (by rwa [← hV1_eq, ← hV0_eq])
  have hWyV' := (hW_of_poly a11 a10 a01 a00 b11 b10 b01 b00).2 (by rwa [← hV1_eq, ← hV0_eq])
  have hWxW' := (hW_of_poly (p 0) (p 1) (p 2) (p 3) (q 0) (q 1) (q 2) (q 3)).1 hWxW_ne
  have hWyW' := (hW_of_poly (p 0) (p 1) (p 2) (p 3) (q 0) (q 1) (q 2) (q 3)).2 hWyW_ne
  -- Apply `span_eq_of_wronsk_ratio_eq`!
  obtain ⟨u11, u12, u21, u22, hudet, hW1_sp, hW0_sp⟩ :=
    span_eq_of_wronsk_ratio_eq a11 a10 a01 a00 b11 b10 b01 b00
      (p 0) (p 1) (p 2) (p 3) (q 0) (q 1) (q 2) (q 3) hWxV' hWyV' hWxW' hWyW' hratio
  refine ⟨a11, a10, a01, a00, b11, b10, b01, b00, u11, u21, u12, u22, hWxV', hWyV',
    fun h ↦ hudet (by linear_combination h), ?_⟩
  dsimp only
  rw [hQ_vw]
  change embed24 0 2 (ma2 (p 0) (p 1) (p 2) (p 3)) * embed24 1 3 V1 +
      embed24 0 2 (ma2 (q 0) (q 1) (q 2) (q 3)) * embed24 1 3 V0 = _
  rw [hW1_sp, hW0_sp, show V1 = ma2 a11 a10 a01 a00 from hV1_eq,
    show V0 = ma2 b11 b10 b01 b00 from hV0_eq]
  simp only [embed24, map_add, map_mul, rename_C]; ring

/-! ## Steps 1–2 of `O2-EDGE2-PAIR`: Uniform Canonical Pair Normal Form -/

/-- Extract the 2-variable polynomial on `Fin 2` from a polynomial `F : MvPolynomial (Fin 8) K`
supported on `edge2Slots k = {(edge2Pair k).1, (edge2Pair k).2}`. -/
def projEdge2 (k : Fin 4) (F : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 2) K :=
  aeval (fun v : Fin 8 ↦ if v = (edge2Pair k).1 then X 0 else if v = (edge2Pair k).2 then X 1 else 0) F

/-- Embed a 2-variable polynomial into `Fin 8` at direction-2 edge `k`. -/
def embedEdge2 (k : Fin 4) (F : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 8) K :=
  rename ![(edge2Pair k).1, (edge2Pair k).2] F

theorem embedEdge2_projEdge2 (k : Fin 4) {F : MvPolynomial (Fin 8) K}
    (hF : F.vars ⊆ edge2Slots k) : embedEdge2 k (projEdge2 k F) = F := by
  classical
  have hne : (edge2Pair k).1 ≠ (edge2Pair k).2 := by fin_cases k <;> decide
  have hset : edge2Slots k = {(edge2Pair k).1, (edge2Pair k).2} := by fin_cases k <;> decide
  rw [hset] at hF
  have hmem : F ∈ supported K (↑({(edge2Pair k).1, (edge2Pair k).2} : Finset (Fin 8)) : Set (Fin 8)) :=
    mem_supported.mpr (by exact_mod_cast hF)
  rw [supported_eq_adjoin_X] at hmem
  refine Algebra.adjoin_induction
    (p := fun q _ ↦ embedEdge2 k (projEdge2 k q) = q) ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨v, hv, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · simp [projEdge2, embedEdge2]
    · simp [projEdge2, embedEdge2, Ne.symm hne]
  · intro r; simp [projEdge2, embedEdge2, MvPolynomial.algebraMap_eq]
  · intro a b _ _ ha hb; simp [projEdge2, embedEdge2, map_add] at ha hb ⊢; rw [ha, hb]
  · intro a b _ _ ha hb; simp [projEdge2, embedEdge2, map_mul] at ha hb ⊢; rw [ha, hb]

theorem projEdge2_deg_le_one (k : Fin 4) {F : MvPolynomial (Fin 8) K} (hMA : PolyMA F) :
    (projEdge2 k F).degreeOf 0 ≤ 1 ∧ (projEdge2 k F).degreeOf 1 ≤ 1 := by
  classical
  have hne : (edge2Pair k).1 ≠ (edge2Pair k).2 := by fin_cases k <;> decide
  have hdeg : ∀ (j : Fin 2) (s : Fin 8), s = (if j = 0 then (edge2Pair k).1 else (edge2Pair k).2) →
      (projEdge2 k F).degreeOf j ≤ F.degreeOf s := by
    intro j s hs
    rw [projEdge2, as_sum F, map_sum]
    refine (degreeOf_sum_le j _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    rw [aeval_monomial, Finsupp.prod]
    refine (degreeOf_mul_le j _ _).trans ?_
    have hC0 : (algebraMap K (MvPolynomial (Fin 2) K) (F.coeff m)).degreeOf j = 0 := by
      rw [MvPolynomial.algebraMap_eq, degreeOf_C]
    rw [hC0, zero_add]
    refine (degreeOf_prod_le j _ _).trans ?_
    have hterm : ∀ v ∈ m.support,
        ((if v = (edge2Pair k).1 then (X 0 : MvPolynomial (Fin 2) K)
          else if v = (edge2Pair k).2 then X 1 else 0) ^ m v).degreeOf j ≤
          if v = s then m v else 0 := fun v _ ↦ by
      fin_cases j
      · simp only [] at hs; subst hs
        by_cases h1 : v = (edge2Pair k).1
        · subst h1; simp only [↓reduceIte]; exact (degreeOf_pow_le 0 (X 0) _).trans (by simp [])
        · by_cases h2 : v = (edge2Pair k).2
          · subst h2; simp only [h1, ↓reduceIte]; exact (degreeOf_pow_le 0 (X 1) _).trans (by simp [degreeOf_X])
          · simp only [h1, h2, ↓reduceIte]; exact (degreeOf_pow_le 0 0 _).trans (by simp)
      · simp only [] at hs; subst hs
        by_cases h1 : v = (edge2Pair k).1
        · subst h1; simp only [↓reduceIte]; exact (degreeOf_pow_le 1 (X 0) _).trans (by simp [degreeOf_X])
        · by_cases h2 : v = (edge2Pair k).2
          · subst h2; simp only [h1, ↓reduceIte]; exact (degreeOf_pow_le 1 (X 1) _).trans (by simp [])
          · simp only [h1, h2, ↓reduceIte]; exact (degreeOf_pow_le 1 0 _).trans (by simp)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_ite_eq']
    split_ifs with hsm
    · rw [← as_sum F, degreeOf_eq_sup]
      exact Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n s) hm
    · exact Nat.zero_le _
  exact ⟨(hdeg 0 _ rfl).trans (hMA _), (hdeg 1 _ rfl).trans (hMA _)⟩

/-- `facePull (edge2Slots k) (fun _ ↦ β) (embedEdge2 k (ma2 ...)) = embedEdge2 k (mobPull2 β ...)`. -/
theorem facePull_edge2_ma2 (k : Fin 4) (β : K × K × K × K) (a11 a10 a01 a00 : K) :
    facePull (edge2Slots k) (fun _ ↦ β) (embedEdge2 k (ma2 a11 a10 a01 a00)) =
      embedEdge2 k (mobPull2 β a11 a10 a01 a00) := by
  have hne : (edge2Pair k).1 ≠ (edge2Pair k).2 := by fin_cases k <;> decide
  have hset : edge2Slots k = {(edge2Pair k).1, (edge2Pair k).2} := by fin_cases k <;> decide
  set i := (edge2Pair k).1; set j := (edge2Pair k).2
  have hpow : (edge2Slots k).powerset = {∅, {i}, {j}, {i, j}} := by
    rw [hset]; ext S; simp only [mem_powerset, mem_insert, mem_singleton]
    constructor
    · intro hS
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · right; right; right; ext x; simp only [mem_insert, mem_singleton]
        exact ⟨fun hx ↦ by have := hS hx; simp only [mem_insert, mem_singleton] at this; exact this,
          fun hx ↦ hx.elim (· ▸ hi) (· ▸ hj)⟩
      · right; left; ext x; simp only [mem_singleton]
        exact ⟨fun hx ↦ (by have := hS hx; simp only [mem_insert, mem_singleton] at this; exact this.resolve_right (fun h ↦ hj (h ▸ hx))),
          fun hx ↦ hx ▸ hi⟩
      · right; right; left; ext x; simp only [mem_singleton]
        exact ⟨fun hx ↦ (by have := hS hx; simp only [mem_insert, mem_singleton] at this; exact this.resolve_left (fun h ↦ hi (h ▸ hx))),
          fun hx ↦ hx ▸ hj⟩
      · left; ext x; simp only [notMem_empty, iff_false]
        intro hx; have := hS hx; simp only [mem_insert, mem_singleton] at this
        exact this.elim (fun h ↦ hi (h ▸ hx)) (fun h ↦ hj (h ▸ hx))
    · rintro (rfl | rfl | rfl | rfl) <;> intro x hx <;> simp_all
  have hcoeff : ∀ (S : Finset (Fin 8)),
      (embedEdge2 k (ma2 a11 a10 a01 a00)).coeff (Multiaffine.squarefreeExponent S) =
        if S = {i, j} then a11 else if S = {i} then a10 else if S = {j} then a01
        else if S = ∅ then a00 else 0 := by
    intro S
    have hexp : embedEdge2 k (ma2 a11 a10 a01 a00) =
        C a11 * monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 +
        C a10 * monomial (Finsupp.single i 1) 1 +
        C a01 * monomial (Finsupp.single j 1) 1 +
        C a00 * monomial 0 1 := by
      simp only [embedEdge2, ma2, map_add, map_mul, rename_C, rename_X, Matrix.cons_val]
      simp only [X, monomial_mul_monomial, mul_one, C_apply, zero_add]
      ring
    rw [hexp]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
    have hsq_ij : Multiaffine.squarefreeExponent S = Finsupp.single i 1 + Finsupp.single j 1 ↔ S = {i, j} := by
      constructor
      · intro h; ext x; have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f x) h
        simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply, Finsupp.add_apply,
          Finsupp.single_apply, mem_insert, mem_singleton] at this ⊢
        by_cases hxi : x = i
        · subst hxi; simp [hne, hne.symm] at this ⊢; by_contra h'; simp [h'] at this
        · by_cases hxj : x = j
          · subst hxj; simp [hxi, Ne.symm hxi] at this ⊢; by_contra h'; simp [h'] at this
          · simp [hxi, hxj, Ne.symm hxi, Ne.symm hxj] at this ⊢; intro h'; simp [h'] at this
      · rintro rfl; ext x
        simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply, Finsupp.add_apply,
          Finsupp.single_apply, mem_insert, mem_singleton]
        by_cases hxi : x = i
        · subst hxi; simp [hne, hne.symm]
        · by_cases hxj : x = j
          · subst hxj; simp [hxi, Ne.symm hxi]
          · simp [hxi, hxj, Ne.symm hxi, Ne.symm hxj]
    have hsq_i : Multiaffine.squarefreeExponent S = Finsupp.single i 1 ↔ S = {i} := by
      constructor
      · intro h; ext x; have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f x) h
        simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply,
          Finsupp.single_apply, mem_singleton] at this ⊢
        by_cases hxi : x = i
        · subst hxi; simp at this ⊢; by_contra h'; simp [h'] at this
        · simp [hxi, Ne.symm hxi] at this ⊢; intro h'; simp [h'] at this
      · rintro rfl; ext x
        simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply,
          Finsupp.single_apply, mem_singleton]
        by_cases hxi : x = i
        · subst hxi; simp
        · simp [hxi, Ne.symm hxi]
    have hsq_j : Multiaffine.squarefreeExponent S = Finsupp.single j 1 ↔ S = {j} := by
      constructor
      · intro h; ext x; have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f x) h
        simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply,
          Finsupp.single_apply, mem_singleton] at this ⊢
        by_cases hxj : x = j
        · subst hxj; simp at this ⊢; by_contra h'; simp [h'] at this
        · simp [hxj, Ne.symm hxj] at this ⊢; intro h'; simp [h'] at this
      · rintro rfl; ext x
        simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply,
          Finsupp.single_apply, mem_singleton]
        by_cases hxj : x = j
        · subst hxj; simp
        · simp [hxj, Ne.symm hxj]
    have hsq_0 : Multiaffine.squarefreeExponent S = 0 ↔ S = ∅ := by
      constructor
      · intro h; ext x; have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f x) h
        simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply, Finsupp.zero_apply,
          notMem_empty, iff_false] at this ⊢
        intro hx; simp [hx] at this
      · rintro rfl; ext x; simp [Multiaffine.squarefreeExponent]
    have h1 : ({i, j} : Finset (Fin 8)) ≠ {i} := fun h ↦ hne <| by
      have : j ∈ ({i} : Finset (Fin 8)) := h ▸ by simp
      exact (mem_singleton.mp this).symm
    have h2 : ({i, j} : Finset (Fin 8)) ≠ {j} := fun h ↦ hne <| by
      have : i ∈ ({j} : Finset (Fin 8)) := h ▸ by simp
      exact mem_singleton.mp this
    have h3 : ({i} : Finset (Fin 8)) ≠ {j} := fun h ↦ hne <| by
      have : i ∈ ({j} : Finset (Fin 8)) := h ▸ by simp
      exact mem_singleton.mp this
    have h4 : ({i, j} : Finset (Fin 8)) ≠ ∅ := Finset.insert_ne_empty i {j}
    have h5 : ({i} : Finset (Fin 8)) ≠ ∅ := Finset.singleton_ne_empty i
    have h6 : ({j} : Finset (Fin 8)) ≠ ∅ := Finset.singleton_ne_empty j
    have hsq_ij' : (Finsupp.single i 1 + Finsupp.single j 1 = Multiaffine.squarefreeExponent S) ↔ S = {i, j} := by
      rw [eq_comm, hsq_ij]
    have hsq_i' : (Finsupp.single i 1 = Multiaffine.squarefreeExponent S) ↔ S = {i} := by
      rw [eq_comm, hsq_i]
    have hsq_j' : (Finsupp.single j 1 = Multiaffine.squarefreeExponent S) ↔ S = {j} := by
      rw [eq_comm, hsq_j]
    have hsq_0' : ((0 : Fin 8 →₀ ℕ) = Multiaffine.squarefreeExponent S) ↔ S = ∅ := by
      rw [eq_comm, hsq_0]
    simp only [hsq_ij', hsq_i', hsq_j', hsq_0']
    by_cases hijS : S = {i, j}
    · subst hijS; simp [h1, h2, h4]
    · by_cases hiS : S = {i}
      · subst hiS; simp [h1.symm, h3, h5]
      · by_cases hjS : S = {j}
        · subst hjS; simp [h2.symm, h3.symm, h6]
        · by_cases h0S : S = ∅
          · subst h0S; simp [h4.symm, h5.symm, h6.symm]
          · simp [hijS, hiS, hjS, h0S]
  rw [facePull, hpow]
  have h1 : (∅ : Finset (Fin 8)) ∉ ({{i}, {j}, {i, j}} : Finset (Finset (Fin 8))) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨(Finset.singleton_ne_empty i).symm, (Finset.singleton_ne_empty j).symm, (Finset.insert_ne_empty i {j}).symm⟩
  have h2 : ({i} : Finset (Fin 8)) ∉ ({{j}, {i, j}} : Finset (Finset (Fin 8))) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h ↦ hne <| by have : i ∈ ({j} : Finset (Fin 8)) := h ▸ (by simp); exact mem_singleton.mp this,
      fun h ↦ hne <| (by have : j ∈ ({i} : Finset (Fin 8)) := h.symm ▸ (by simp); exact mem_singleton.mp this : j = i).symm⟩
  have h3 : ({j} : Finset (Fin 8)) ∉ ({{i, j}} : Finset (Finset (Fin 8))) := by
    simp only [mem_singleton]
    exact fun h ↦ hne <| by have : i ∈ ({j} : Finset (Fin 8)) := h.symm ▸ (by simp); exact mem_singleton.mp this
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
  simp only [hcoeff, hset, ↓reduceIte, sdiff_empty, sdiff_self, Finset.prod_empty, mul_one]
  have hs_i : ({i, j} : Finset (Fin 8)) \ {i} = {j} := by
    ext x; simp only [mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun ⟨hx, hxi⟩ ↦ hx.resolve_left hxi, fun hx ↦ ⟨Or.inr hx, hx ▸ hne.symm⟩⟩
  have hs_j : ({i, j} : Finset (Fin 8)) \ {j} = {i} := by
    ext x; simp only [mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun ⟨hx, hxj⟩ ↦ hx.resolve_right hxj, fun hx ↦ ⟨Or.inl hx, hx ▸ hne⟩⟩
  have hne_0_ij : (∅ : Finset (Fin 8)) ≠ {i, j} := (Finset.insert_ne_empty i {j}).symm
  have hne_0_i : (∅ : Finset (Fin 8)) ≠ {i} := (Finset.singleton_ne_empty i).symm
  have hne_0_j : (∅ : Finset (Fin 8)) ≠ {j} := (Finset.singleton_ne_empty j).symm
  have hne_i_ij : ({i} : Finset (Fin 8)) ≠ {i, j} := fun h ↦ h2 (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
  have hne_j_ij : ({j} : Finset (Fin 8)) ≠ {i, j} := fun h ↦ h3 (Finset.mem_singleton.mpr h)
  have hne_j_i : ({j} : Finset (Fin 8)) ≠ {i} := fun h ↦ hne <| by
    have : i ∈ ({j} : Finset (Fin 8)) := h.symm ▸ (by simp)
    exact mem_singleton.mp this
  simp only [hne_0_ij, hne_0_i, hne_0_j, hne_i_ij, hne_j_ij, hne_j_i, ↓reduceIte, hs_i, hs_j,
    Finset.bot_eq_empty, Finset.prod_empty, Finset.prod_pair hne, Finset.prod_singleton]
  simp only [embedEdge2, mobPull2, map_add, map_mul, rename_C, rename_X, Matrix.cons_val, i, j]
  ring

set_option maxHeartbeats 1200000 in
/-- **Step 1 (Wronskian alignment for pairs 1, 2, 3)** via `pderivFrac 7` (`∂/∂x₁₄`) on
Cubes `1, 2, 5, 6, 7, 4`. -/
theorem edge2_wronsk_align_123 [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {Q : MvPolynomial (Fin 4) K} {A B : Fin 4 → MvPolynomial (Fin 8) K}
    (hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1)
    (hAB : ∀ k : Fin 4, PolyMA (A k) ∧ PolyMA (B k))
    (hABv : ∀ k : Fin 4, (A k).vars ⊆ edge2Slots k ∧ (B k).vars ⊆ edge2Slots k)
    (hP : P = eval4Hom Q A B) :
    let wx (k : Fin 4) := wronskX
      ((projEdge2 k (A k)).coeff (Finsupp.single 0 1 + Finsupp.single 1 1))
      ((projEdge2 k (A k)).coeff (Finsupp.single 0 1))
      ((projEdge2 k (A k)).coeff (Finsupp.single 1 1))
      ((projEdge2 k (A k)).coeff 0)
      ((projEdge2 k (B k)).coeff (Finsupp.single 0 1 + Finsupp.single 1 1))
      ((projEdge2 k (B k)).coeff (Finsupp.single 0 1))
      ((projEdge2 k (B k)).coeff (Finsupp.single 1 1))
      ((projEdge2 k (B k)).coeff 0)
    let wy (k : Fin 4) := wronskY
      ((projEdge2 k (A k)).coeff (Finsupp.single 0 1 + Finsupp.single 1 1))
      ((projEdge2 k (A k)).coeff (Finsupp.single 0 1))
      ((projEdge2 k (A k)).coeff (Finsupp.single 1 1))
      ((projEdge2 k (A k)).coeff 0)
      ((projEdge2 k (B k)).coeff (Finsupp.single 0 1 + Finsupp.single 1 1))
      ((projEdge2 k (B k)).coeff (Finsupp.single 0 1))
      ((projEdge2 k (B k)).coeff (Finsupp.single 1 1))
      ((projEdge2 k (B k)).coeff 0)
    (∀ k : Fin 4, wx k ≠ (0, 0, 0) ∧ wy k ≠ (0, 0, 0)) ∧
    (∃ c : K, c ≠ 0 ∧ (wx 3).1 = c * (wy 3).1 ∧ (wx 3).2.1 = c * (wy 3).2.1 ∧ (wx 3).2.2 = c * (wy 3).2.2) ∧
    (∃ l1 : K, l1 ≠ 0 ∧ (wx 1).1 = l1 * (wx 3).1 ∧ (wx 1).2.1 = l1 * (wx 3).2.1 ∧ (wx 1).2.2 = l1 * (wx 3).2.2 ∧
      (wy 1).1 = l1 * (wy 3).1 ∧ (wy 1).2.1 = l1 * (wy 3).2.1 ∧ (wy 1).2.2 = l1 * (wy 3).2.2) ∧
    (∃ l2 : K, l2 ≠ 0 ∧ (wx 2).1 = l2 * (wx 3).1 ∧ (wx 2).2.1 = l2 * (wx 3).2.1 ∧ (wx 2).2.2 = l2 * (wx 3).2.2 ∧
      (wy 2).1 = l2 * (wy 3).1 ∧ (wy 2).2.1 = l2 * (wy 3).2.1 ∧ (wy 2).2.2 = l2 * (wy 3).2.2) := by
  classical
  have _ : Infinite K := IsAlgClosed.instInfinite
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  -- Express each `A k, B k` as `embedEdge2 k (ma2 ...)`!
  let Ak2 (k : Fin 4) : MvPolynomial (Fin 2) K := projEdge2 k (A k)
  let Bk2 (k : Fin 4) : MvPolynomial (Fin 2) K := projEdge2 k (B k)
  let a11 (k : Fin 4) := (Ak2 k).coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  let a10 (k : Fin 4) := (Ak2 k).coeff (Finsupp.single 0 1)
  let a01 (k : Fin 4) := (Ak2 k).coeff (Finsupp.single 1 1)
  let a00 (k : Fin 4) := (Ak2 k).coeff 0
  let b11 (k : Fin 4) := (Bk2 k).coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  let b10 (k : Fin 4) := (Bk2 k).coeff (Finsupp.single 0 1)
  let b01 (k : Fin 4) := (Bk2 k).coeff (Finsupp.single 1 1)
  let b00 (k : Fin 4) := (Bk2 k).coeff 0
  have hAk_eq : ∀ k : Fin 4, Ak2 k = ma2 (a11 k) (a10 k) (a01 k) (a00 k) := fun k ↦ by
    have hd := projEdge2_deg_le_one k (hAB k).1
    obtain ⟨u11, u10, u01, u00, heq⟩ := eq_ma2_of_deg_le_one hd.1 hd.2
    have hcoeff : a11 k = u11 ∧ a10 k = u10 ∧ a01 k = u01 ∧ a00 k = u00 := by
      dsimp only [a11, a10, a01, a00, Ak2]
      rw [heq]
      simp only [ma2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, X,
        monomial_mul_monomial, C_mul_monomial, mul_one]
      have e1 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
      have e2 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      have e3 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      have e4 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      have e5 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      have e6 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
      simp [e1, e2, e3, e4, e5, e6, e1.symm, e2.symm, e3.symm, e4.symm, e5.symm, e6.symm]
    dsimp only [Ak2]; rw [heq, hcoeff.1, hcoeff.2.1, hcoeff.2.2.1, hcoeff.2.2.2]
  have hBk_eq : ∀ k : Fin 4, Bk2 k = ma2 (b11 k) (b10 k) (b01 k) (b00 k) := fun k ↦ by
    have hd := projEdge2_deg_le_one k (hAB k).2
    obtain ⟨u11, u10, u01, u00, heq⟩ := eq_ma2_of_deg_le_one hd.1 hd.2
    have hcoeff : b11 k = u11 ∧ b10 k = u10 ∧ b01 k = u01 ∧ b00 k = u00 := by
      dsimp only [b11, b10, b01, b00, Bk2]
      rw [heq]
      simp only [ma2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, X,
        monomial_mul_monomial, C_mul_monomial, mul_one]
      have e1 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
      have e2 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      have e3 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      have e4 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      have e5 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      have e6 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
      simp [e1, e2, e3, e4, e5, e6, e1.symm, e2.symm, e3.symm, e4.symm, e5.symm, e6.symm]
    dsimp only [Bk2]; rw [heq, hcoeff.1, hcoeff.2.1, hcoeff.2.2.1, hcoeff.2.2.2]
  -- Non-degeneracy: `B k ≠ 0` and `wx k ≠ (0,0,0)` and `wy k ≠ (0,0,0)` for every `k : Fin 4`!
  have hBk_ne : ∀ k : Fin 4, B k ≠ 0 := by
    intro k hB0
    -- If `B k = 0`, then `A k` divides `eval4Hom Q A B = P`, contradicting `Irreducible P` and `P.vars = univ`!
    have hdvd : A k ∣ P := by
      rw [hP, eval4Hom]
      refine Finset.dvd_sum fun S _ ↦ ?_
      by_cases hk : k ∈ S
      · rw [← Finset.mul_prod_erase S A hk]
        exact ⟨C (Q.coeff (∑ j ∈ S, Finsupp.single j 1)) * (∏ j ∈ S.erase k, A j) * (∏ j ∈ Sᶜ, B j), by ring⟩
      · have hkc : k ∈ Sᶜ := Finset.mem_compl.mpr hk
        rw [← Finset.mul_prod_erase Sᶜ B hkc, hB0, zero_mul, mul_zero]; exact dvd_zero _
    obtain ⟨U, hU⟩ := hdvd
    rcases hirr.isUnit_or_isUnit hU with hu1 | hu2
    · -- `A k` is a unit, so `A k` has no vars, AND `B k = 0` has no vars ⇒ `edge2Slots k ∩ P.vars = ∅`!
      have hAv := vars_eq_empty_of_isUnit_field hu1
      have hvars_prod_sub : ∀ (T : Finset (Fin 4)) (f : Fin 4 → MvPolynomial (Fin 8) K) (U : Finset (Fin 8)),
          (∀ j ∈ T, (f j).vars ⊆ U) → (∏ j ∈ T, f j).vars ⊆ U := by
        intro T f U hU
        induction T using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact (vars_mul _ _).trans (union_subset (hU a (mem_insert_self _ _))
            (ih fun j hj ↦ hU j (mem_insert_of_mem hj)))
      have hPsub : P.vars ⊆ (edge2Slots k)ᶜ := by
        rw [hP, eval4Hom]
        refine (vars_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun S _ ↦ ?_)
        by_cases hk : k ∈ S
        · refine (vars_mul _ _).trans (union_subset ((vars_mul _ _).trans (union_subset (by simp) ?_)) ?_)
          · refine hvars_prod_sub S A _ fun j _ ↦ ?_
            by_cases hjk : j = k
            · subst hjk; rw [hAv]; exact empty_subset _
            · exact (hABv j).1.trans (Finset.subset_compl_iff_disjoint_left.mpr (edge2Slots_pairwise_disjoint k j (Ne.symm hjk)))
          · refine hvars_prod_sub Sᶜ B _ fun j hj ↦ ?_
            have hjk : j ≠ k := fun h ↦ Finset.mem_compl.mp hj (h ▸ hk)
            exact (hABv j).2.trans (Finset.subset_compl_iff_disjoint_left.mpr (edge2Slots_pairwise_disjoint k j (Ne.symm hjk)))
        · have hkc : k ∈ Sᶜ := Finset.mem_compl.mpr hk
          rw [← Finset.mul_prod_erase Sᶜ B hkc, hB0, zero_mul, mul_zero]; simp
      have hmem : (edge2Pair k).1 ∈ P.vars := by rw [hvars]; exact mem_univ _
      have hin : (edge2Pair k).1 ∈ edge2Slots k := by fin_cases k <;> decide
      exact Finset.mem_compl.mp (hPsub hmem) hin
    · have hUv := vars_eq_empty_of_isUnit_field hu2
      have hPsub : P.vars ⊆ edge2Slots k := by
        rw [hU]; exact (vars_mul _ _).trans (by rw [hUv, union_empty]; exact (hABv k).1)
      have hex : ∃ v : Fin 8, v ∉ edge2Slots k := by fin_cases k <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
      obtain ⟨v, hv⟩ := hex
      exact hv (hPsub (by rw [hvars]; exact mem_univ v))
  have hBk_aeval_ne : ∀ (c : Fin 8) (k : Fin 4), aeval (cubeRestrict P c) (B k) ≠ 0 := fun c k ↦ by
    have hex : ∃ v : Fin 8, v ∉ edge2Slots k := by fin_cases k <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
    obtain ⟨v, hv⟩ := hex
    exact aeval_cubeRestrict_ne_zero_of_notMem hirr hMA hvars hGA c (hBk_ne k) (fun h ↦ hv ((hABv k).2 h))
  -- Define `Y_c k := aeval (cubeRestrict P c) (A k) / aeval (cubeRestrict P c) (B k)`!
  let Y (c : Fin 8) (k : Fin 4) : RatF (Fin 11) K :=
    aeval (cubeRestrict P c) (A k) / aeval (cubeRestrict P c) (B k)
  -- `aeval (Y c) Q = 0` for all `c : Fin 8`:
  have hQY : ∀ c : Fin 8, aeval (Y c) Q = 0 := fun c ↦ by
    have h0 : aeval (cubeRestrict P c) (eval4Hom Q A B) = 0 := by
      rw [← hP]; exact aeval_cubeRestrict_eq_zero hMA hGA c
    rw [aeval_eval4Hom_field hQ A B (cubeRestrict P c) (hBk_aeval_ne c)] at h0
    have hprod_ne : (∏ j : Fin 4, aeval (cubeRestrict P c) (B j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hBk_aeval_ne c j
    exact (mul_eq_zero.mp h0).resolve_left hprod_ne
  -- Differentiate `eval4Hom` in `RatF (Fin 11) K`:
  -- First compute `pderivFrac u (Y c k)` in terms of `wx k` and `wy k`!
  let evalW (w : K × K × K) (t : RatF (Fin 11) K) : RatF (Fin 11) K :=
    algebraMap K (RatF (Fin 11) K) w.1 * t ^ 2 +
    algebraMap K (RatF (Fin 11) K) w.2.1 * t +
    algebraMap K (RatF (Fin 11) K) w.2.2
  let wx (k : Fin 4) := wronskX (a11 k) (a10 k) (a01 k) (a00 k) (b11 k) (b10 k) (b01 k) (b00 k)
  let wy (k : Fin 4) := wronskY (a11 k) (a10 k) (a01 k) (a00 k) (b11 k) (b10 k) (b01 k) (b00 k)
  have hpderiv_Y : ∀ (u : Fin 11) (c : Fin 8) (k : Fin 4),
      pderivFrac u (Y c k) =
        (evalW (wx k) (cubeRestrict P c (edge2Pair k).2) * pderivFrac u (cubeRestrict P c (edge2Pair k).1) +
         evalW (wy k) (cubeRestrict P c (edge2Pair k).1) * pderivFrac u (cubeRestrict P c (edge2Pair k).2)) /
        (aeval (cubeRestrict P c) (B k)) ^ 2 := by
    intro u c k
    have hA_emb : A k = embedEdge2 k (ma2 (a11 k) (a10 k) (a01 k) (a00 k)) := by
      rw [← hAk_eq k, embedEdge2_projEdge2 k (hABv k).1]
    have hB_emb : B k = embedEdge2 k (ma2 (b11 k) (b10 k) (b01 k) (b00 k)) := by
      rw [← hBk_eq k, embedEdge2_projEdge2 k (hABv k).2]
    dsimp only [Y]
    rw [pderivFrac_div]
    congr 1
    rw [hA_emb, hB_emb]
    set x := cubeRestrict P c (edge2Pair k).1
    set y := cubeRestrict P c (edge2Pair k).2
    have hAe : aeval (cubeRestrict P c) (embedEdge2 k (ma2 (a11 k) (a10 k) (a01 k) (a00 k))) =
        algebraMap K _ (a11 k) * (x * y) + algebraMap K _ (a10 k) * x +
        algebraMap K _ (a01 k) * y + algebraMap K _ (a00 k) := by
      simp only [embedEdge2, ma2, map_add, map_mul, rename_C, rename_X, aeval_C, aeval_X,
        Matrix.cons_val]; ring
    have hBe : aeval (cubeRestrict P c) (embedEdge2 k (ma2 (b11 k) (b10 k) (b01 k) (b00 k))) =
        algebraMap K _ (b11 k) * (x * y) + algebraMap K _ (b10 k) * x +
        algebraMap K _ (b01 k) * y + algebraMap K _ (b00 k) := by
      simp only [embedEdge2, ma2, map_add, map_mul, rename_C, rename_X, aeval_C, aeval_X,
        Matrix.cons_val]; ring
    rw [hAe, hBe]
    simp only [pderivFrac_add, pderivFrac_mul, pderivFrac_C, zero_mul, zero_add,
      evalW, wx, wy, wronskX, wronskY, map_sub, map_add, map_mul]
    ring
  -- Also relate `gradP P c (edge2Pair k).1` and `.2` to `aeval (Y c) (pderiv k Q)` and `evalW`!
  -- Using `pderivFrac u (aeval (cubeRestrict P c) P) = 0`:
  -- EVEN DIRECTER: compute `gradP P c (edge2Pair k).1` directly!
  have hgrad_edge : ∀ (c : Fin 8) (k : Fin 4),
      gradP P c (edge2Pair k).1 =
        (∏ j : Fin 4, aeval (cubeRestrict P c) (B j)) * aeval (Y c) (pderiv k Q) *
          evalW (wx k) (cubeRestrict P c (edge2Pair k).2) / (aeval (cubeRestrict P c) (B k)) ^ 2 ∧
      gradP P c (edge2Pair k).2 =
        (∏ j : Fin 4, aeval (cubeRestrict P c) (B j)) * aeval (Y c) (pderiv k Q) *
          evalW (wy k) (cubeRestrict P c (edge2Pair k).1) / (aeval (cubeRestrict P c) (B k)) ^ 2 := by
    intro c k
    -- Compute `pderiv (edge2Pair k).1 P` directly via `eval4Hom` + `aeval`!
    -- Even faster: use `aeval_eval4Hom_field` in `RatF (Fin 8) K` and differentiate w.r.t. `(edge2Pair k).1`!
    have hB_toRat : ∀ j : Fin 4, aeval (fun s : Fin 8 ↦ toRat (X s : MvPolynomial (Fin 8) K)) (B j) ≠ 0 := by
      intro j
      have hid : aeval (fun s : Fin 8 ↦ toRat (X s : MvPolynomial (Fin 8) K)) (B j) = toRat (B j) := by
        have : (aeval (fun s : Fin 8 ↦ toRat (X s : MvPolynomial (Fin 8) K))).toRingHom =
            algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) :=
          MvPolynomial.ringHom_ext
            (fun r ↦ by simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
                        exact (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) r).symm)
            (fun s ↦ by simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X])
        exact RingHom.congr_fun this (B j)
      rw [hid]; exact toRat_ne_zero_iff.mpr (hBk_ne j)
    -- Compute `pderiv s P` directly as a polynomial identity, then apply `aeval (cubeRestrict P c)`!
    have hp_eq : ∀ (s : Fin 8), s ∈ edge2Slots k →
        aeval (cubeRestrict P c) (pderiv s P) =
          (∏ j : Fin 4, aeval (cubeRestrict P c) (B j)) * aeval (Y c) (pderiv k Q) *
            (aeval (cubeRestrict P c) (pderiv s (A k)) * aeval (cubeRestrict P c) (B k) -
             aeval (cubeRestrict P c) (A k) * aeval (cubeRestrict P c) (pderiv s (B k))) /
            (aeval (cubeRestrict P c) (B k)) ^ 2 := by
      intro s hs
      have hnot_other : ∀ j : Fin 4, j ≠ k →
          pderiv s (A j) = 0 ∧ pderiv s (B j) = 0 := fun j hjk ↦ by
        have hdisj := edge2Slots_pairwise_disjoint k j (Ne.symm hjk)
        have hns : s ∉ edge2Slots j := Finset.disjoint_left.mp hdisj hs
        exact ⟨pderiv_eq_zero_of_notMem_vars fun h ↦ hns ((hABv j).1 h),
               pderiv_eq_zero_of_notMem_vars fun h ↦ hns ((hABv j).2 h)⟩
      -- Expand `pderiv s (eval4Hom Q A B)` directly!
      have hpd_sum : pderiv s P =
          ∑ S : Finset (Fin 4),
            C (Q.coeff (∑ j ∈ S, Finsupp.single j 1)) *
              (if k ∈ S then
                pderiv s (A k) * (∏ j ∈ S.erase k, A j) * (∏ j ∈ Sᶜ, B j)
              else
                (∏ j ∈ S, A j) * (pderiv s (B k) * ∏ j ∈ Sᶜ.erase k, B j)) := by
        rw [hP, eval4Hom, map_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        have hpd_prod : ∀ (T : Finset (Fin 4)) (f : Fin 4 → MvPolynomial (Fin 8) K),
            (∀ j ∈ T, j ≠ k → pderiv s (f j) = 0) →
            pderiv s (∏ j ∈ T, f j) =
              if k ∈ T then pderiv s (f k) * ∏ j ∈ T.erase k, f j else 0 := by
          intro T f hf
          induction T using Finset.induction_on with
          | empty => simp
          | insert a T ha ih =>
            rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul,
              ih (fun j hj ↦ hf j (mem_insert_of_mem hj))]
            by_cases hak : a = k
            · subst hak
              have hnot : a ∉ T := ha
              simp only [hnot, ↓reduceIte, mul_zero, zero_add, mem_insert_self, Finset.erase_insert ha]
              ring
            · have ha0 : pderiv s (f a) = 0 := hf a (mem_insert_self _ _) hak
              rw [ha0, smul_zero, add_zero]
              by_cases hkT : k ∈ T
              · simp only [hkT, mem_insert_of_mem hkT, ↓reduceIte,
                  Finset.erase_insert_of_ne hak, Finset.prod_insert (fun h ↦ ha (mem_of_mem_erase h))]
                ring
              · simp only [hkT, mem_insert, Ne.symm hak, false_or, ↓reduceIte, mul_zero]
        simp only [Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero]
        rw [hpd_prod S A (fun j _ hjk ↦ (hnot_other j hjk).1),
          hpd_prod Sᶜ B (fun j _ hjk ↦ (hnot_other j hjk).2)]
        by_cases hkS : k ∈ S
        · have hkc : k ∉ Sᶜ := by simp [hkS]
          simp only [hkS, hkc, ↓reduceIte, mul_zero, zero_add]; ring
        · have hkc : k ∈ Sᶜ := Finset.mem_compl.mpr hkS
          simp only [hkS, hkc, ↓reduceIte, mul_zero, add_zero]; ring
      -- Split `∑ S` into `k ∈ S` (`S = insert k T`, `k ∉ T`) and `k ∉ S` (`S = T`)!
      have hpd_eval : aeval (cubeRestrict P c) (pderiv s P) =
          (∏ j ∈ Finset.univ.erase k, aeval (cubeRestrict P c) (B j)) *
            (aeval (cubeRestrict P c) (pderiv s (A k)) * aeval (Y c) (pderiv k Q) +
             aeval (cubeRestrict P c) (pderiv s (B k)) *
               (aeval (Y c) Q - Y c k * aeval (Y c) (pderiv k Q))) := by
        -- Compare with `aeval_eval4Hom_field` for `pderiv k Q` and `evalVarZero k Q`!
        have hQ_sp := eq_pderiv_mul_X_add_of_deg_le_one (hQ k)
        have hQ_ev : aeval (Y c) (evalVarZero k Q) = aeval (Y c) Q - Y c k * aeval (Y c) (pderiv k Q) := by
          have := congrArg (aeval (Y c)) hQ_sp
          simp only [map_add, map_mul, aeval_X] at this; linear_combination -this
        rw [← hQ_ev]
        -- Express both `pderiv k Q` and `evalVarZero k Q` via `eval4Hom`!
        have hQ1 : ∀ j : Fin 4, (pderiv k Q).degreeOf j ≤ 1 := fun j ↦ (degreeOf_pderiv_le_self k j Q).trans (hQ j)
        have hQ0 : ∀ j : Fin 4, (evalVarZero k Q).degreeOf j ≤ 1 := fun j ↦ by
          rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
          rw [mem_support_iff, coeff_evalVarZero] at hm
          split_ifs at hm with hmk
          · exact (degreeOf_eq_sup j Q ▸ Finset.le_sup (f := fun n : Fin 4 →₀ ℕ ↦ n j) (mem_support_iff.mpr hm)).trans (hQ j)
          · exact (hm rfl).elim
        let B1 : Fin 4 → MvPolynomial (Fin 8) K := Function.update B k 1
        have hB1_ne : ∀ j : Fin 4, aeval (cubeRestrict P c) (B1 j) ≠ 0 := fun j ↦ by
          by_cases hj : j = k
          · subst hj; simp [B1]
          · simp [B1, hj, hBk_aeval_ne c j]
        have hprodB1 : ∏ j : Fin 4, aeval (cubeRestrict P c) (B1 j) =
            ∏ j ∈ Finset.univ.erase k, aeval (cubeRestrict P c) (B j) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ k)]
          simp only [B1, update_self, map_one, one_mul]
          refine Finset.prod_congr rfl fun j hj ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
        have hY_congr : ∀ {R : MvPolynomial (Fin 4) K}, k ∉ R.vars →
            aeval (fun j ↦ aeval (cubeRestrict P c) (A j) / aeval (cubeRestrict P c) (B1 j)) R =
              aeval (Y c) R := fun hnot ↦ aeval_congr_vars fun j hj ↦ by
          have hjk : j ≠ k := fun h ↦ hnot (h ▸ hj)
          simp [Y, B1, hjk]
        have h1 := aeval_eval4Hom_field hQ1 A B1 (cubeRestrict P c) hB1_ne
        have h2 := aeval_eval4Hom_field hQ0 A B1 (cubeRestrict P c) hB1_ne
        rw [hprodB1, hY_congr (notMem_vars_pderiv_of_deg_le_one (hQ k))] at h1
        rw [hprodB1, hY_congr (notMem_vars_evalVarZero k Q)] at h2
        rw [mul_add, mul_left_comm _ (aeval _ (pderiv s (A k))), mul_left_comm _ (aeval _ (pderiv s (B k))),
          ← h1, ← h2]
        rw [hpd_sum, eval4Hom, eval4Hom]
        simp only [map_sum, map_mul, Finset.mul_sum]
        -- Match the `k ∈ S` terms with `pderiv k Q` and `k ∉ S` terms with `evalVarZero k Q`!
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin 4) ↦ k ∈ S)]
        congr 1
        · -- `k ∈ S` ↔ `T := S.erase k` with `k ∉ T`:
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin 4) ↦ k ∉ T)]
          have hzero : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin 4) ↦ ¬ k ∉ T),
              aeval (cubeRestrict P c) (pderiv s (A k)) *
                (aeval (cubeRestrict P c) (C ((pderiv k Q).coeff (∑ j ∈ T, Finsupp.single j 1))) *
                  aeval (cubeRestrict P c) (∏ j ∈ T, A j) * aeval (cubeRestrict P c) (∏ j ∈ Tᶜ, B1 j)) = 0 := by
            refine Finset.sum_eq_zero fun T hT ↦ ?_
            have hkT : k ∈ T := not_not.mp (Finset.mem_filter.mp hT).2
            have hc0 : (pderiv k Q).coeff (∑ j ∈ T, Finsupp.single j 1) = 0 := by
              by_contra hnz
              have hmem : k ∈ (pderiv k Q).vars := (mem_vars_iff_mem_support k).mpr
                ⟨_, mem_support_iff.mpr hnz, Finsupp.mem_support_iff.mpr (by
                  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hkT])⟩
              exact notMem_vars_pderiv_of_deg_le_one (hQ k) hmem
            simp [hc0]
          rw [hzero, add_zero]
          refine Finset.sum_bij (fun S _ ↦ S.erase k) ?_ ?_ ?_ ?_
          · intro S _; simp
          · intro S1 hS1 S2 hS2 heq
            have h1' := (Finset.mem_filter.mp hS1).2
            have h2' := (Finset.mem_filter.mp hS2).2
            rw [← Finset.insert_erase h1', ← Finset.insert_erase h2', heq]
          · intro T hT
            have hnot := (Finset.mem_filter.mp hT).2
            exact ⟨insert k T, Finset.mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _⟩,
              Finset.erase_insert hnot⟩
          · intro S hS
            have hkS := (Finset.mem_filter.mp hS).2
            simp only [hkS, ↓reduceIte, map_mul, aeval_C]
            have hsum_eq : (∑ j ∈ S.erase k, Finsupp.single j 1) + Finsupp.single k 1 =
                ∑ j ∈ S, Finsupp.single j 1 :=
              Finset.sum_erase_add S (fun j ↦ Finsupp.single j (1 : ℕ)) hkS
            have hcoeff : (pderiv k Q).coeff (∑ j ∈ S.erase k, Finsupp.single j 1) =
                Q.coeff (∑ j ∈ S, Finsupp.single j 1) := by
              rw [coeff_pderiv, hsum_eq]
              have hval : (∑ j ∈ S.erase k, Finsupp.single j 1 : Fin 4 →₀ ℕ) k = 0 := by
                simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
              simp [hval]
            have hcompl : (S.erase k)ᶜ = insert k Sᶜ := by
              ext j; simp only [mem_compl, mem_erase, mem_insert]
              by_cases hjk : j = k <;> simp [hjk]
            have hB1_prod : ∏ j ∈ (S.erase k)ᶜ, B1 j = ∏ j ∈ Sᶜ, B j := by
              rw [hcompl, Finset.prod_insert (by simp [hkS])]
              simp only [B1, update_self, one_mul]
              refine Finset.prod_congr rfl fun j hj ↦ by
                exact Function.update_of_ne (fun h : j = k ↦ Finset.mem_compl.mp hj (h ▸ hkS)) _ _
            rw [hcoeff, hB1_prod]; ring
        · -- `k ∉ S`: matches `evalVarZero k Q`!
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin 4) ↦ k ∉ T)]
          have hzero : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin 4) ↦ ¬ k ∉ T),
              aeval (cubeRestrict P c) (pderiv s (B k)) *
                (aeval (cubeRestrict P c) (C ((evalVarZero k Q).coeff (∑ j ∈ T, Finsupp.single j 1))) *
                  aeval (cubeRestrict P c) (∏ j ∈ T, A j) * aeval (cubeRestrict P c) (∏ j ∈ Tᶜ, B1 j)) = 0 := by
            refine Finset.sum_eq_zero fun T hT ↦ ?_
            have hkT : k ∈ T := not_not.mp (Finset.mem_filter.mp hT).2
            have hc0 : (evalVarZero k Q).coeff (∑ j ∈ T, Finsupp.single j 1) = 0 := by
              rw [coeff_evalVarZero]
              have hval : (∑ j ∈ T, Finsupp.single j 1 : Fin 4 →₀ ℕ) k = 1 := by
                simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hkT]
              simp [hval]
            simp [hc0]
          rw [hzero, add_zero]
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          have hkS : k ∉ S := (Finset.mem_filter.mp hS).2
          have hkc : k ∈ Sᶜ := Finset.mem_compl.mpr hkS
          simp only [hkS, ↓reduceIte, map_mul, aeval_C]
          have hcoeff : (evalVarZero k Q).coeff (∑ j ∈ S, Finsupp.single j 1) =
              Q.coeff (∑ j ∈ S, Finsupp.single j 1) := by
            rw [coeff_evalVarZero]
            have hval : (∑ j ∈ S, Finsupp.single j 1 : Fin 4 →₀ ℕ) k = 0 := by
              simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hkS]
            simp [hval]
          have hB1_prod : ∏ j ∈ Sᶜ, B1 j = ∏ j ∈ Sᶜ.erase k, B j := by
            rw [← Finset.mul_prod_erase Sᶜ B1 hkc]
            simp only [B1, update_self, one_mul]
            refine Finset.prod_congr rfl fun j hj ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hcoeff, hB1_prod]; ring
      rw [hpd_eval, hQY c, zero_sub]
      have hB_split : ∏ j : Fin 4, aeval (cubeRestrict P c) (B j) =
          aeval (cubeRestrict P c) (B k) * ∏ j ∈ Finset.univ.erase k, aeval (cubeRestrict P c) (B j) :=
        (Finset.mul_prod_erase Finset.univ _ (mem_univ k)).symm
      rw [hB_split]
      have hBk0 := hBk_aeval_ne c k
      dsimp only [Y]
      field_simp [hBk0]; ring
    have hs1 : (edge2Pair k).1 ∈ edge2Slots k := by fin_cases k <;> decide
    have hs2 : (edge2Pair k).2 ∈ edge2Slots k := by fin_cases k <;> decide
    have hA_emb : A k = embedEdge2 k (ma2 (a11 k) (a10 k) (a01 k) (a00 k)) := by
      rw [← hAk_eq k, embedEdge2_projEdge2 k (hABv k).1]
    have hB_emb : B k = embedEdge2 k (ma2 (b11 k) (b10 k) (b01 k) (b00 k)) := by
      rw [← hBk_eq k, embedEdge2_projEdge2 k (hABv k).2]
    have hne : (edge2Pair k).1 ≠ (edge2Pair k).2 := by fin_cases k <;> decide
    have hinj : Function.Injective ![(edge2Pair k).1, (edge2Pair k).2] := fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> simp_all []
    have hW1 : aeval (cubeRestrict P c) (pderiv (edge2Pair k).1 (A k)) * aeval (cubeRestrict P c) (B k) -
        aeval (cubeRestrict P c) (A k) * aeval (cubeRestrict P c) (pderiv (edge2Pair k).1 (B k)) =
        evalW (wx k) (cubeRestrict P c (edge2Pair k).2) := by
      rw [hA_emb, hB_emb]
      have h1 : pderiv (edge2Pair k).1 (embedEdge2 k (ma2 (a11 k) (a10 k) (a01 k) (a00 k))) =
          embedEdge2 k (pderiv 0 (ma2 (a11 k) (a10 k) (a01 k) (a00 k))) :=
        (rename_pderiv_of_injective hinj 0 _).symm
      have h2' : pderiv (edge2Pair k).1 (embedEdge2 k (ma2 (b11 k) (b10 k) (b01 k) (b00 k))) =
          embedEdge2 k (pderiv 0 (ma2 (b11 k) (b10 k) (b01 k) (b00 k))) :=
        (rename_pderiv_of_injective hinj 0 _).symm
      rw [h1, h2']
      simp only [embedEdge2, ma2, evalW, wx, wronskX, map_add, map_sub, map_mul, Derivation.leibniz,
        smul_eq_mul, pderiv_C, pderiv_X, Pi.single_apply, ↓reduceIte, Fin.reduceEq,
        rename_C, rename_X, aeval_C, aeval_X, Matrix.cons_val, mul_one, mul_zero, add_zero, zero_add]
      ring
    have hW2 : aeval (cubeRestrict P c) (pderiv (edge2Pair k).2 (A k)) * aeval (cubeRestrict P c) (B k) -
        aeval (cubeRestrict P c) (A k) * aeval (cubeRestrict P c) (pderiv (edge2Pair k).2 (B k)) =
        evalW (wy k) (cubeRestrict P c (edge2Pair k).1) := by
      rw [hA_emb, hB_emb]
      have h1 : pderiv (edge2Pair k).2 (embedEdge2 k (ma2 (a11 k) (a10 k) (a01 k) (a00 k))) =
          embedEdge2 k (pderiv 1 (ma2 (a11 k) (a10 k) (a01 k) (a00 k))) :=
        (rename_pderiv_of_injective hinj 1 _).symm
      have h2' : pderiv (edge2Pair k).2 (embedEdge2 k (ma2 (b11 k) (b10 k) (b01 k) (b00 k))) =
          embedEdge2 k (pderiv 1 (ma2 (b11 k) (b10 k) (b01 k) (b00 k))) :=
        (rename_pderiv_of_injective hinj 1 _).symm
      rw [h1, h2']
      simp only [embedEdge2, ma2, evalW, wy, wronskY, map_add, map_sub, map_mul, Derivation.leibniz,
        smul_eq_mul, pderiv_C, pderiv_X, Pi.single_apply, ↓reduceIte, Fin.reduceEq,
        rename_C, rename_X, aeval_C, aeval_X, Matrix.cons_val, mul_one, mul_zero, add_zero]
      ring
    exact ⟨by rw [gradP, hp_eq _ hs1, hW1], by rw [gradP, hp_eq _ hs2, hW2]⟩
  -- Instant nonvanishing of `aeval (Y c) (pderiv k Q)`, `evalW (wx k) ...`, `evalW (wy k) ...`, and `wx k, wy k`!
  have hQk_ne : ∀ (c : Fin 8) (k : Fin 4), aeval (Y c) (pderiv k Q) ≠ 0 := fun c k h0 ↦ by
    have hg := gradP_ne_zero hirr hMA hvars hGA c (edge2Pair k).1
    rw [(hgrad_edge c k).1, h0, mul_zero, zero_mul, zero_div] at hg; exact hg rfl
  have hWx_ev_ne : ∀ (c : Fin 8) (k : Fin 4), evalW (wx k) (cubeRestrict P c (edge2Pair k).2) ≠ 0 := fun c k h0 ↦ by
    have hg := gradP_ne_zero hirr hMA hvars hGA c (edge2Pair k).1
    rw [(hgrad_edge c k).1, h0, mul_zero, zero_div] at hg; exact hg rfl
  have hWy_ev_ne : ∀ (c : Fin 8) (k : Fin 4), evalW (wy k) (cubeRestrict P c (edge2Pair k).1) ≠ 0 := fun c k h0 ↦ by
    have hg := gradP_ne_zero hirr hMA hvars hGA c (edge2Pair k).2
    rw [(hgrad_edge c k).2, h0, mul_zero, zero_div] at hg; exact hg rfl
  have hW_ne : ∀ k : Fin 4, wx k ≠ (0, 0, 0) ∧ wy k ≠ (0, 0, 0) := fun k ↦
    ⟨fun h0 ↦ hWx_ev_ne 0 k (by simp [evalW, h0]), fun h0 ↦ hWy_ev_ne 0 k (by simp [evalW, h0])⟩
  -- Chain rule on `aeval (Y c) Q = 0`:
  have hchain : ∀ (u : Fin 11) (c : Fin 8),
      ∑ k : Fin 4, aeval (Y c) (pderiv k Q) * pderivFrac u (Y c k) = 0 := fun u c ↦ by
    have := congrArg (pderivFrac u) (hQY c)
    rwa [pderivFrac_aeval, pderivFrac_zero] at this
  -- Apply `u = 7` (`∂/∂x₁₄`)!
  have hd7_init : ∀ i : Fin 16, i.val < 11 → i ≠ 7 → pderivFrac 7 (solCoord P i) = 0 := fun i hi hne ↦ by
    have heq : solCoord P i = toRat (X ⟨i.val, hi⟩ : MvPolynomial (Fin 11) K) := by
      fin_cases i <;> first | exact absurd hi (by decide) | rfl
    rw [heq, pderivFrac_X]
    exact ite_eq_right (fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h)))
  have hd7_7 : pderivFrac 7 (solCoord P 7) = 1 := by
    change pderivFrac 7 (toRat (X 7 : MvPolynomial (Fin 11) K)) = 1; simp [pderivFrac_X]
  have hd7_11 : pderivFrac 7 (solCoord P 11) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 7 0 (fun s hs ↦ by fin_cases s <;> first | exact (hs rfl).elim | decide)
  have hd7_14 : pderivFrac 7 (solCoord P 14) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 7 3 (fun s hs ↦ by fin_cases s <;> first | exact (hs rfl).elim | decide)
  -- Cube 1 (`Y 1 0, 1, 2` const w.r.t. `∂₇` ⇒ `∂₇(Y 1 3) = 0`):
  have hd7_Y13 : pderivFrac 7 (Y 1 3) = 0 := by
    have hc := hchain 7 1; rw [Fin.sum_univ_four] at hc
    have h0 : pderivFrac 7 (Y 1 0) = 0 := by rw [hpderiv_Y]; simp [cubeRestrict, cubeVertex, edge2Pair, hd7_init 0 (by decide) (by decide), hd7_init 2 (by decide) (by decide)]
    have h1 : pderivFrac 7 (Y 1 1) = 0 := by rw [hpderiv_Y]; simp [cubeRestrict, cubeVertex, edge2Pair, hd7_init 1 (by decide) (by decide), hd7_init 5 (by decide) (by decide)]
    have h2' : pderivFrac 7 (Y 1 2) = 0 := by rw [hpderiv_Y]; simp [cubeRestrict, cubeVertex, edge2Pair, hd7_init 4 (by decide) (by decide), hd7_init 9 (by decide) (by decide)]
    rw [h0, h1, h2'] at hc; simp only [mul_zero, zero_add] at hc
    exact (mul_eq_zero.mp hc).resolve_left (hQk_ne 1 3)
  -- Cube 2 (`∂₇(Y 2 3) = 0`):
  have hd7_Y23 : pderivFrac 7 (Y 2 3) = 0 := by
    have hc := hchain 7 2; rw [Fin.sum_univ_four] at hc
    have h0 : pderivFrac 7 (Y 2 0) = 0 := by rw [hpderiv_Y]; simp [cubeRestrict, cubeVertex, edge2Pair, hd7_init 0 (by decide) (by decide), hd7_init 3 (by decide) (by decide)]
    have h1 : pderivFrac 7 (Y 2 1) = 0 := by rw [hpderiv_Y]; simp [cubeRestrict, cubeVertex, edge2Pair, hd7_init 1 (by decide) (by decide), hd7_init 6 (by decide) (by decide)]
    have h2' : pderivFrac 7 (Y 2 2) = 0 := by rw [hpderiv_Y]; simp [cubeRestrict, cubeVertex, edge2Pair, hd7_init 4 (by decide) (by decide), hd7_init 10 (by decide) (by decide)]
    rw [h0, h1, h2'] at hc; simp only [mul_zero, zero_add] at hc
    exact (mul_eq_zero.mp hc).resolve_left (hQk_ne 2 3)
  -- Cube 5 (`∂₇(Y 5 3) = 0`):
  have hd7_Y53 : pderivFrac 7 (Y 5 3) = 0 := by
    have hc := hchain 7 5; rw [Fin.sum_univ_four] at hc
    have h0 : pderivFrac 7 (Y 5 0) = 0 := by rw [hpderiv_Y]; simp [cubeRestrict, cubeVertex, edge2Pair, hd7_init 2 (by decide) (by decide), hd7_init 8 (by decide) (by decide)]
    have h1 : pderivFrac 7 (Y 5 1) = 0 := by rw [hpderiv_Y]; simp [cubeRestrict, cubeVertex, edge2Pair, hd7_init 5 (by decide) (by decide), hd7_11]
    have h2' : pderivFrac 7 (Y 5 2) = 0 := by rw [hpderiv_Y]; simp [cubeRestrict, cubeVertex, edge2Pair, hd7_init 9 (by decide) (by decide), hd7_14]
    rw [h0, h1, h2'] at hc; simp only [mul_zero, zero_add] at hc
    exact (mul_eq_zero.mp hc).resolve_left (hQk_ne 5 3)
  -- Cube 6 (`∂₇(Y 6 3) = 0`):
  have hd7_Y63 : pderivFrac 7 (Y 6 3) = 0 := by
    have hc := hchain 7 6; rw [Fin.sum_univ_four] at hc
    have h0 : pderivFrac 7 (Y 6 0) = 0 := by rw [hpderiv_Y]; simp [cubeRestrict, cubeVertex, edge2Pair, hd7_init 3 (by decide) (by decide), hd7_init 8 (by decide) (by decide)]
    have h1 : pderivFrac 7 (Y 6 1) = 0 := by rw [hpderiv_Y]; simp [cubeRestrict, cubeVertex, edge2Pair, hd7_init 6 (by decide) (by decide), hd7_11]
    have h2' : pderivFrac 7 (Y 6 2) = 0 := by rw [hpderiv_Y]; simp [cubeRestrict, cubeVertex, edge2Pair, hd7_init 10 (by decide) (by decide), hd7_14]
    rw [h0, h1, h2'] at hc; simp only [mul_zero, zero_add] at hc
    exact (mul_eq_zero.mp hc).resolve_left (hQk_ne 6 3)
  -- Cube 7 (`Y 7 3 = Y 6 3`, so `∂₇(Y 7 1) = 0`!):
  have hd7_Y71 : pderivFrac 7 (Y 7 1) = 0 := by
    have hc := hchain 7 7; rw [Fin.sum_univ_four] at hc
    have h0 : pderivFrac 7 (Y 7 0) = 0 := by rw [hpderiv_Y]; simp [cubeRestrict, cubeVertex, edge2Pair, hd7_init 4 (by decide) (by decide), hd7_init 9 (by decide) (by decide)]
    have h2' : pderivFrac 7 (Y 7 2) = 0 := by rw [hpderiv_Y]; simp [cubeRestrict, cubeVertex, edge2Pair, hd7_init 10 (by decide) (by decide), hd7_14]
    have hY73 : Y 7 3 = Y 6 3 := by
      dsimp only [Y]; congr 1
      · refine aeval_congr_vars fun v hv ↦ ?_
        have := (hABv 3).1 hv; fin_cases v <;> simp [edge2Slots] at this ⊢ <;> rfl
      · refine aeval_congr_vars fun v hv ↦ ?_
        have := (hABv 3).2 hv; fin_cases v <;> simp [edge2Slots] at this ⊢ <;> rfl
    rw [h0, h2', hY73, hd7_Y63] at hc; simp only [mul_zero, zero_add, add_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_left (hQk_ne 7 1)
  -- Cube 4 (`Y 4 3 = Y 5 3`, so `∂₇(Y 4 2) = 0`!):
  have hd7_Y42 : pderivFrac 7 (Y 4 2) = 0 := by
    have hc := hchain 7 4; rw [Fin.sum_univ_four] at hc
    have h0 : pderivFrac 7 (Y 4 0) = 0 := by rw [hpderiv_Y]; simp [cubeRestrict, cubeVertex, edge2Pair, hd7_init 1 (by decide) (by decide), hd7_init 6 (by decide) (by decide)]
    have h1 : pderivFrac 7 (Y 4 1) = 0 := by rw [hpderiv_Y]; simp [cubeRestrict, cubeVertex, edge2Pair, hd7_init 5 (by decide) (by decide), hd7_11]
    have hY43 : Y 4 3 = Y 5 3 := by
      dsimp only [Y]; congr 1
      · refine aeval_congr_vars fun v hv ↦ ?_
        have := (hABv 3).1 hv; fin_cases v <;> simp [edge2Slots] at this ⊢ <;> rfl
      · refine aeval_congr_vars fun v hv ↦ ?_
        have := (hABv 3).2 hv; fin_cases v <;> simp [edge2Slots] at this ⊢ <;> rfl
    rw [h0, h1, hY43, hd7_Y53] at hc; simp only [mul_zero, zero_add, add_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_left (hQk_ne 4 2)
  -- Extract explicit `∂₇(solCoord P 12)`, `∂₇(solCoord P 13)`, and `∂₇(solCoord P 15)`:
  have hnum_zero : ∀ (c : Fin 8) (k : Fin 4), pderivFrac 7 (Y c k) = 0 →
      evalW (wx k) (cubeRestrict P c (edge2Pair k).2) * pderivFrac 7 (cubeRestrict P c (edge2Pair k).1) +
      evalW (wy k) (cubeRestrict P c (edge2Pair k).1) * pderivFrac 7 (cubeRestrict P c (edge2Pair k).2) = 0 := by
    intro c k h0
    rw [hpderiv_Y] at h0
    exact (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 2 (hBk_aeval_ne c k))
  have hd7_12 : evalW (wx 3) (solCoord P 12) + evalW (wy 3) (solCoord P 7) * pderivFrac 7 (solCoord P 12) = 0 := by
    have h := hnum_zero 1 3 hd7_Y13
    simpa [cubeRestrict, cubeVertex, edge2Pair, hd7_7] using h
  have hd7_13 : evalW (wx 3) (solCoord P 13) + evalW (wy 3) (solCoord P 7) * pderivFrac 7 (solCoord P 13) = 0 := by
    have h := hnum_zero 2 3 hd7_Y23
    simpa [cubeRestrict, cubeVertex, edge2Pair, hd7_7] using h
  have hd7_15_c5 : evalW (wx 3) (solCoord P 15) * pderivFrac 7 (solCoord P 12) +
      evalW (wy 3) (solCoord P 12) * pderivFrac 7 (solCoord P 15) = 0 := by
    simpa [cubeRestrict, cubeVertex, edge2Pair] using hnum_zero 5 3 hd7_Y53
  have hd7_15_c6 : evalW (wx 3) (solCoord P 15) * pderivFrac 7 (solCoord P 13) +
      evalW (wy 3) (solCoord P 13) * pderivFrac 7 (solCoord P 15) = 0 := by
    simpa [cubeRestrict, cubeVertex, edge2Pair] using hnum_zero 6 3 hd7_Y63
  have hd7_c7 : evalW (wx 1) (solCoord P 12) + evalW (wy 1) (solCoord P 7) * pderivFrac 7 (solCoord P 12) = 0 := by
    simpa [cubeRestrict, cubeVertex, edge2Pair, hd7_7] using hnum_zero 7 1 hd7_Y71
  have hd7_c4 : evalW (wx 2) (solCoord P 13) + evalW (wy 2) (solCoord P 7) * pderivFrac 7 (solCoord P 13) = 0 := by
    simpa [cubeRestrict, cubeVertex, edge2Pair, hd7_7] using hnum_zero 4 2 hd7_Y42
  -- Helper: if `evalW w1 t * evalW w2 s = evalW w2 t * evalW w1 s` where `∂_u t ≠ 0` and `∂_u s = 0`
  -- (and `evalW w2 t, evalW w2 s ≠ 0`), then `w1 = c • w2` for some `c ∈ K`!
  have hquad_prop : ∀ (w1 w2 : K × K × K) (t s : RatF (Fin 11) K) (u : Fin 11),
      pderivFrac u t ≠ 0 → pderivFrac u s = 0 →
      evalW w2 t ≠ 0 → evalW w2 s ≠ 0 →
      evalW w1 t * evalW w2 s = evalW w2 t * evalW w1 s →
      ∃ c : K, w1.1 = c * w2.1 ∧ w1.2.1 = c * w2.2.1 ∧ w1.2.2 = c * w2.2.2 := by
    intro w1 w2 t s u ht hs hw2t hw2s heq
    -- Differentiate `evalW w1 t / evalW w2 t = evalW w1 s / evalW w2 s` w.r.t. `u`!
    have hrat : evalW w1 t / evalW w2 t = evalW w1 s / evalW w2 s :=
      (div_eq_div_iff hw2t hw2s).mpr (by linear_combination heq)
    have hd := congrArg (pderivFrac u) hrat
    have hd_rhs : pderivFrac u (evalW w1 s / evalW w2 s) = 0 := by
      simp only [evalW, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
        pow_two, hs, mul_zero, zero_mul, add_zero, sub_zero, zero_div]
    rw [hd_rhs, pderivFrac_div, div_eq_zero_iff] at hd
    have hnum := hd.resolve_right (pow_ne_zero 2 hw2t)
    have hd_evalW : ∀ (w : K × K × K),
        pderivFrac u (evalW w t) =
          (algebraMap K _ (2 * w.1) * t + algebraMap K _ w.2.1) * pderivFrac u t := fun w ↦ by
      simp only [evalW, pow_two, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
        zero_mul, zero_add, add_zero, map_mul, map_ofNat]; ring
    rw [hd_evalW w1, hd_evalW w2] at hnum
    have hfac : ((algebraMap K _ (2 * w1.1) * t + algebraMap K _ w1.2.1) * evalW w2 t -
        evalW w1 t * (algebraMap K _ (2 * w2.1) * t + algebraMap K _ w2.2.1)) * pderivFrac u t = 0 := by
      linear_combination hnum
    have hpoly0 := (mul_eq_zero.mp hfac).resolve_right ht
    -- Since `t` is nonconstant (`pderivFrac u t ≠ 0`) and `K` is algebraically closed, ANY polynomial
    -- `p(t) = 0` over `K` forces `p = 0`!
    let poly : Polynomial K :=
      Polynomial.C (w1.1 * w2.2.1 - w2.1 * w1.2.1) * Polynomial.X ^ 2 +
      Polynomial.C (2 * (w1.1 * w2.2.2 - w2.1 * w1.2.2)) * Polynomial.X +
      Polynomial.C (w1.2.1 * w2.2.2 - w2.2.1 * w1.2.2)
    have hpoly_ev : Polynomial.aeval t poly = 0 := by
      simp only [poly, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        map_sub, map_ofNat]
      simp only [evalW, map_mul, map_ofNat] at hpoly0
      linear_combination hpoly0
    have hpoly_zero : poly = 0 := by
      by_contra hne
      have hsplit := (IsAlgClosed.splits poly).eq_prod_roots
      have hlc : poly.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
      rw [hsplit, map_mul, Polynomial.aeval_C, map_multiset_prod] at hpoly_ev
      have hlc' : algebraMap K (RatF (Fin 11) K) poly.leadingCoeff ≠ 0 := fun hc ↦
        hlc ((algebraMap K (RatF (Fin 11) K)).injective (by rw [hc, map_zero]))
      have hprod0 := (mul_eq_zero.mp hpoly_ev).resolve_left hlc'
      rw [Multiset.prod_eq_zero_iff] at hprod0
      obtain ⟨q, hqm, hq0⟩ := Multiset.mem_map.mp hprod0
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hqm
      simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hq0
      have ht_eq : t = algebraMap K (RatF (Fin 11) K) r := sub_eq_zero.mp hq0
      exact ht (by rw [ht_eq, pderivFrac_C])
    have hc2 : w1.1 * w2.2.1 - w2.1 * w1.2.1 = 0 := by
      have := congrArg (fun p : Polynomial K ↦ p.coeff 2) hpoly_zero
      simp only [poly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
      simpa using this
    have hc1 : w1.1 * w2.2.2 - w2.1 * w1.2.2 = 0 := by
      have := congrArg (fun p : Polynomial K ↦ p.coeff 1) hpoly_zero
      simp only [poly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
      have h1' : 2 * (w1.1 * w2.2.2 - w2.1 * w1.2.2) = 0 := by simpa using this
      exact (mul_eq_zero.mp h1').resolve_left h2
    have hc0 : w1.2.1 * w2.2.2 - w2.2.1 * w1.2.2 = 0 := by
      have := congrArg (fun p : Polynomial K ↦ p.coeff 0) hpoly_zero
      simp only [poly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
      simpa using this
    have hw2_nz : w2.1 ≠ 0 ∨ w2.2.1 ≠ 0 ∨ w2.2.2 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hw2t (by simp [evalW, h0.1, h0.2.1, h0.2.2])
    rcases hw2_nz with h | h | h
    · exact ⟨w1.1 / w2.1, by field_simp, by field_simp; linear_combination -hc2,
        by field_simp; linear_combination -hc1⟩
    · exact ⟨w1.2.1 / w2.2.1, by field_simp; linear_combination hc2, by field_simp,
        by field_simp; linear_combination -hc0⟩
    · exact ⟨w1.2.2 / w2.2.2, by field_simp; linear_combination hc1,
        by field_simp; linear_combination hc0, by field_simp⟩
  -- Nonvanishing derivatives of `solCoord P 12` (w.r.t. `9`) and `solCoord P 13` (w.r.t. `10`):
  have hd9_12 : pderivFrac 9 (solCoord P 12) ≠ 0 := by
    have := pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 1 (s := 6) (by decide)
    simpa [faceMap] using this
  have hd9_13 : pderivFrac 9 (solCoord P 13) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 9 2 (fun s hs ↦ by fin_cases s <;> first | exact (hs rfl).elim | decide)
  have hd9_7 : pderivFrac 9 (solCoord P 7) = 0 := by
    change pderivFrac 9 (toRat (X 7 : MvPolynomial (Fin 11) K)) = 0; simp [pderivFrac_X]
  have hd10_13 : pderivFrac 10 (solCoord P 13) ≠ 0 := by
    have := pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 2 (s := 6) (by decide)
    simpa [faceMap] using this
  have hd10_7 : pderivFrac 10 (solCoord P 7) = 0 := by
    change pderivFrac 10 (toRat (X 7 : MvPolynomial (Fin 11) K)) = 0; simp [pderivFrac_X]
  -- 1. Equate Cube 5 & Cube 6 to get `wx 3 = c • wy 3`:
  have h12_13_eq : evalW (wx 3) (solCoord P 12) * evalW (wy 3) (solCoord P 13) =
      evalW (wy 3) (solCoord P 12) * evalW (wx 3) (solCoord P 13) := by
    have hWx15 : evalW (wx 3) (solCoord P 15) ≠ 0 := by
      simpa [cubeRestrict, cubeVertex, edge2Pair] using hWx_ev_ne 5 3
    have hWy7 : evalW (wy 3) (solCoord P 7) ≠ 0 := by
      simpa [cubeRestrict, cubeVertex, edge2Pair] using hWy_ev_ne 1 3
    have hd7_12_ne : pderivFrac 7 (solCoord P 12) ≠ 0 := by
      have := pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 1 (s := 5) (by decide)
      simpa [faceMap] using this
    have hd7_15_ne : pderivFrac 7 (solCoord P 15) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, add_zero] at hd7_15_c5
      exact mul_ne_zero hWx15 hd7_12_ne hd7_15_c5
    have hprod1 : evalW (wx 3) (solCoord P 15) *
        (pderivFrac 7 (solCoord P 12) * evalW (wy 3) (solCoord P 13) -
         pderivFrac 7 (solCoord P 13) * evalW (wy 3) (solCoord P 12)) = 0 := by
      linear_combination evalW (wy 3) (solCoord P 13) * hd7_15_c5 - evalW (wy 3) (solCoord P 12) * hd7_15_c6
    have hd12_13 : pderivFrac 7 (solCoord P 12) * evalW (wy 3) (solCoord P 13) =
        pderivFrac 7 (solCoord P 13) * evalW (wy 3) (solCoord P 12) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hprod1).resolve_left hWx15)
    linear_combination evalW (wy 3) (solCoord P 13) * hd7_12 - evalW (wy 3) (solCoord P 12) * hd7_13 -
      evalW (wy 3) (solCoord P 7) * hd12_13
  have hWy12_ne : evalW (wy 3) (solCoord P 12) ≠ 0 := by
    simpa [cubeRestrict, cubeVertex, edge2Pair] using hWy_ev_ne 5 3
  have hWy13_ne : evalW (wy 3) (solCoord P 13) ≠ 0 := by
    simpa [cubeRestrict, cubeVertex, edge2Pair] using hWy_ev_ne 6 3
  obtain ⟨c, hc1, hc2, hc3⟩ := hquad_prop (wx 3) (wy 3) (solCoord P 12) (solCoord P 13) 9
    hd9_12 hd9_13 hWy12_ne hWy13_ne h12_13_eq
  have hc_ne : c ≠ 0 := fun h0 ↦ (hW_ne 3).1 (by simp [h0] at hc1 hc2 hc3; ext <;> assumption)
  -- 2. Equate Cube 1 & Cube 7 to get `wx 1 = l1 • wx 3` and `wy 1 = l1 • wy 3`:
  have h1_3_eq : evalW (wx 1) (solCoord P 12) * evalW (wy 3) (solCoord P 7) =
      evalW (wx 3) (solCoord P 12) * evalW (wy 1) (solCoord P 7) := by
    linear_combination evalW (wy 3) (solCoord P 7) * hd7_c7 - evalW (wy 1) (solCoord P 7) * hd7_12
  have hWx12_ne : evalW (wx 3) (solCoord P 12) ≠ 0 := by
    simpa [cubeRestrict, cubeVertex, edge2Pair] using hWx_ev_ne 1 3
  have hWy7_ne : evalW (wy 3) (solCoord P 7) ≠ 0 := by
    simpa [cubeRestrict, cubeVertex, edge2Pair] using hWy_ev_ne 1 3
  -- Clean direct proof of `wx 1 = l1 • wx 3` and `wy 1 = l1 • wy 3`:
  have halign_pair : ∀ (k : Fin 4) (t : RatF (Fin 11) K) (u : Fin 11),
      pderivFrac u t ≠ 0 → pderivFrac u (solCoord P 7) = 0 →
      evalW (wx 3) t ≠ 0 →
      evalW (wx k) t * evalW (wy 3) (solCoord P 7) = evalW (wx 3) t * evalW (wy k) (solCoord P 7) →
      ∃ l : K, l ≠ 0 ∧ (wx k).1 = l * (wx 3).1 ∧ (wx k).2.1 = l * (wx 3).2.1 ∧ (wx k).2.2 = l * (wx 3).2.2 ∧
        (wy k).1 = l * (wy 3).1 ∧ (wy k).2.1 = l * (wy 3).2.1 ∧ (wy k).2.2 = l * (wy 3).2.2 := by
    intro k t u ht h7u hWxt heq
    have hrat : evalW (wx k) t / evalW (wx 3) t = evalW (wy k) (solCoord P 7) / evalW (wy 3) (solCoord P 7) :=
      (div_eq_div_iff hWxt hWy7_ne).mpr (by linear_combination heq)
    have hd := congrArg (pderivFrac u) hrat
    have hd_rhs : pderivFrac u (evalW (wy k) (solCoord P 7) / evalW (wy 3) (solCoord P 7)) = 0 := by
      simp only [evalW, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
        pow_two, h7u, mul_zero, zero_mul, add_zero, sub_zero, zero_div]
    rw [hd_rhs, pderivFrac_div, div_eq_zero_iff] at hd
    have hnum := hd.resolve_right (pow_ne_zero 2 hWxt)
    have hd_evalW : ∀ (w : K × K × K),
        pderivFrac u (evalW w t) =
          (algebraMap K _ (2 * w.1) * t + algebraMap K _ w.2.1) * pderivFrac u t := fun w ↦ by
      simp only [evalW, pow_two, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
        zero_mul, zero_add, add_zero, map_mul, map_ofNat]; ring
    rw [hd_evalW (wx k), hd_evalW (wx 3)] at hnum
    have hfac : ((algebraMap K _ (2 * (wx k).1) * t + algebraMap K _ (wx k).2.1) * evalW (wx 3) t -
        evalW (wx k) t * (algebraMap K _ (2 * (wx 3).1) * t + algebraMap K _ (wx 3).2.1)) * pderivFrac u t = 0 := by
      linear_combination hnum
    have hpoly0 := (mul_eq_zero.mp hfac).resolve_right ht
    let poly : Polynomial K :=
      Polynomial.C ((wx k).1 * (wx 3).2.1 - (wx 3).1 * (wx k).2.1) * Polynomial.X ^ 2 +
      Polynomial.C (2 * ((wx k).1 * (wx 3).2.2 - (wx 3).1 * (wx k).2.2)) * Polynomial.X +
      Polynomial.C ((wx k).2.1 * (wx 3).2.2 - (wx 3).2.1 * (wx k).2.2)
    have hpoly_ev : Polynomial.aeval t poly = 0 := by
      simp only [poly, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        map_sub, map_ofNat]
      simp only [evalW, map_mul, map_ofNat] at hpoly0
      linear_combination hpoly0
    have hpoly_zero : poly = 0 := by
      by_contra hne
      have hsplit := (IsAlgClosed.splits poly).eq_prod_roots
      have hlc : poly.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
      rw [hsplit, map_mul, Polynomial.aeval_C, map_multiset_prod] at hpoly_ev
      have hlc' : algebraMap K (RatF (Fin 11) K) poly.leadingCoeff ≠ 0 := fun hc ↦
        hlc ((algebraMap K (RatF (Fin 11) K)).injective (by rw [hc, map_zero]))
      have hprod0 := (mul_eq_zero.mp hpoly_ev).resolve_left hlc'
      rw [Multiset.prod_eq_zero_iff] at hprod0
      obtain ⟨q, hqm, hq0⟩ := Multiset.mem_map.mp hprod0
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hqm
      simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hq0
      exact ht (by rw [sub_eq_zero.mp hq0, pderivFrac_C])
    have hc2' : (wx k).1 * (wx 3).2.1 - (wx 3).1 * (wx k).2.1 = 0 := by
      have := congrArg (fun p : Polynomial K ↦ p.coeff 2) hpoly_zero
      simp only [poly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
      simpa using this
    have hc1' : (wx k).1 * (wx 3).2.2 - (wx 3).1 * (wx k).2.2 = 0 := by
      have := congrArg (fun p : Polynomial K ↦ p.coeff 1) hpoly_zero
      simp only [poly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
      have h1' : 2 * ((wx k).1 * (wx 3).2.2 - (wx 3).1 * (wx k).2.2) = 0 := by simpa using this
      exact (mul_eq_zero.mp h1').resolve_left h2
    have hc0' : (wx k).2.1 * (wx 3).2.2 - (wx 3).2.1 * (wx k).2.2 = 0 := by
      have := congrArg (fun p : Polynomial K ↦ p.coeff 0) hpoly_zero
      simp only [poly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
      simpa using this
    have hw3_nz : (wx 3).1 ≠ 0 ∨ (wx 3).2.1 ≠ 0 ∨ (wx 3).2.2 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hWxt (by simp [evalW, h0.1, h0.2.1, h0.2.2])
    obtain ⟨l, hl1, hl2, hl3⟩ : ∃ l : K, (wx k).1 = l * (wx 3).1 ∧ (wx k).2.1 = l * (wx 3).2.1 ∧ (wx k).2.2 = l * (wx 3).2.2 := by
      rcases hw3_nz with h | h | h
      · exact ⟨(wx k).1 / (wx 3).1, by field_simp, by field_simp; linear_combination -hc2',
          by field_simp; linear_combination -hc1'⟩
      · exact ⟨(wx k).2.1 / (wx 3).2.1, by field_simp; linear_combination hc2', by field_simp,
          by field_simp; linear_combination -hc0'⟩
      · exact ⟨(wx k).2.2 / (wx 3).2.2, by field_simp; linear_combination hc1',
          by field_simp; linear_combination hc0', by field_simp⟩
    have hl_ne : l ≠ 0 := fun h0 ↦ (hW_ne k).1 (by simp [h0] at hl1 hl2 hl3; ext <;> assumption)
    -- Plug `evalW (wx k) t = l * evalW (wx 3) t` back into `heq` to get `evalW (wy k) (X 7) = l * evalW (wy 3) (X 7)`!
    have hev_x : evalW (wx k) t = algebraMap K _ l * evalW (wx 3) t := by
      simp only [evalW, hl1, hl2, hl3, map_mul]; ring
    rw [hev_x] at heq
    have hev_y : evalW (wy k) (solCoord P 7) = algebraMap K _ l * evalW (wy 3) (solCoord P 7) := by
      have : evalW (wx 3) t * (evalW (wy k) (solCoord P 7) - algebraMap K _ l * evalW (wy 3) (solCoord P 7)) = 0 := by
        linear_combination -heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hWxt)
    -- Since `solCoord P 7 = toRat (X 7)`, compare coefficients of `(X 7)^2, X 7, 1`!
    have hpy : ((C ((wy k).1 - l * (wy 3).1) * X 7 ^ 2 + C ((wy k).2.1 - l * (wy 3).2.1) * X 7 +
        C ((wy k).2.2 - l * (wy 3).2.2)) : MvPolynomial (Fin 11) K) = 0 := by
      apply toRat_injective
      have hC : ∀ r : K, toRat (C r : MvPolynomial (Fin 11) K) = algebraMap K (RatF (Fin 11) K) r := fun _ ↦ rfl
      simp only [toRat_add, map_pow, hC, map_sub, map_mul, toRat_zero]
      change _ = 0
      simp only [evalW] at hev_y
      have h7 : solCoord P 7 = toRat (X 7 : MvPolynomial (Fin 11) K) := rfl
      rw [h7] at hev_y
      linear_combination hev_y
    have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) hpy
    have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (1 : K))) hpy
    have em1 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (-1 : K))) hpy
    simp only [map_add, map_mul, map_pow, eval_C, eval_X, map_zero] at e0 e1 em1
    have hy0 : (wy k).2.2 = l * (wy 3).2.2 := by linear_combination e0
    have hy2 : (wy k).1 = l * (wy 3).1 := by
      have : 2 * ((wy k).1 - l * (wy 3).1) = 0 := by linear_combination e1 + em1 - 2 * e0
      linear_combination (mul_eq_zero.mp this).resolve_left h2
    have hy1 : (wy k).2.1 = l * (wy 3).2.1 := by linear_combination e1 - hy2 - hy0
    exact ⟨l, hl_ne, hl1, hl2, hl3, hy2, hy1, hy0⟩
  have h2_3_eq : evalW (wx 2) (solCoord P 13) * evalW (wy 3) (solCoord P 7) =
      evalW (wx 3) (solCoord P 13) * evalW (wy 2) (solCoord P 7) := by
    linear_combination evalW (wy 3) (solCoord P 7) * hd7_c4 - evalW (wy 2) (solCoord P 7) * hd7_13
  have hWx13_ne : evalW (wx 3) (solCoord P 13) ≠ 0 := by
    simpa [cubeRestrict, cubeVertex, edge2Pair] using hWx_ev_ne 2 3
  exact ⟨hW_ne, ⟨c, hc_ne, hc1, hc2, hc3⟩,
    halign_pair 1 (solCoord P 12) 9 hd9_12 hd9_7 hWx12_ne h1_3_eq,
    halign_pair 2 (solCoord P 13) 10 hd10_13 hd10_7 hWx13_ne h2_3_eq⟩

/-- **Steps 1–2 (`edge2_uniform_normal`)**: every irreducible, full-support, multi-affine, GA cube
rule `P` satisfying `Edge2PairRankLE2 P` is transformed by ONE invertible common Möbius map `β`
into `P' = cubePull P (fun _ ↦ β) = eval4Hom Q' A_can B_can`, where `Q'` is multiaffine and ALL
FOUR edge-2 pairs `(A_can k, B_can k)` are simultaneously:
* **Case P:** `(C c * X_{i_k} + X_{j_k}, 1)` (`c ≠ 0`),
* **Case H+:** `(X_{i_k} * X_{j_k}, 1)`, or
* **Case H-:** `(X_{i_k}, X_{j_k})`. -/
theorem edge2_uniform_normal [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (he2 : Edge2PairRankLE2 P) :
    ∃ (β : K × K × K × K) (Q' : MvPolynomial (Fin 4) K),
      gdet β ≠ 0 ∧ (∀ j : Fin 4, Q'.degreeOf j ≤ 1) ∧
      ((∃ c : K, c ≠ 0 ∧
          cubePull P (fun _ ↦ β) =
            eval4Hom Q' (fun k ↦ C c * X (edge2Pair k).1 + X (edge2Pair k).2) (fun _ ↦ 1)) ∨
       (cubePull P (fun _ ↦ β) =
          eval4Hom Q' (fun k ↦ X (edge2Pair k).1 * X (edge2Pair k).2) (fun _ ↦ 1)) ∨
       (cubePull P (fun _ ↦ β) =
          eval4Hom Q' (fun k ↦ X (edge2Pair k).1) (fun k ↦ X (edge2Pair k).2))) := by
  classical
  have _ : Infinite K := IsAlgClosed.instInfinite
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  obtain ⟨Q, A, B, hQ, hAB, hABv, hP⟩ := he2
  -- Align pairs `1, 2, 3` on `P`:
  obtain ⟨hW_ne, ⟨c, hc_ne, hc1, hc2, hc3⟩, ⟨l1, hl1_ne, hl1⟩, ⟨l2, hl2_ne, hl2⟩⟩ :=
    edge2_wronsk_align_123 hirr hMA hvars hGA hQ hAB hABv hP
  -- Align pair `0` with pair `1` via `revPoly P`!
  -- `revPoly` maps `edge2Pair 0 = (0, 2) ↦ (7, 5)` (reversed pair 3) and `edge2Pair 1 = (1, 4) ↦ (6, 3)` (reversed pair 2)!
  let Qrev : MvPolynomial (Fin 4) K := rename Fin.rev Q
  let Arev (k : Fin 4) : MvPolynomial (Fin 8) K := revPoly (A k.rev)
  let Brev (k : Fin 4) : MvPolynomial (Fin 8) K := revPoly (B k.rev)
  have hQrev : ∀ j : Fin 4, Qrev.degreeOf j ≤ 1 := fun j ↦ by
    have hj : j = Fin.rev j.rev := (Fin.rev_rev j).symm
    rw [hj, show Qrev = rename Fin.rev Q from rfl, degreeOf_rename_of_injective Fin.rev_injective]
    exact hQ j.rev
  have hABrev : ∀ k : Fin 4, PolyMA (Arev k) ∧ PolyMA (Brev k) := fun k ↦
    ⟨polyMA_revPoly (hAB k.rev).1, polyMA_revPoly (hAB k.rev).2⟩
  have hABrev_v : ∀ k : Fin 4, (Arev k).vars ⊆ edge2Slots k ∧ (Brev k).vars ⊆ edge2Slots k := by
    have hmap : ∀ (k : Fin 4) (F : MvPolynomial (Fin 8) K), F.vars ⊆ edge2Slots k.rev →
        (revPoly F).vars ⊆ edge2Slots k := fun k F hF v hv ↦ by
      have := MvPolynomial.vars_rename Fin.rev F hv
      simp only [Finset.mem_image] at this
      obtain ⟨w, hw, rfl⟩ := this
      have hw' := hF hw
      fin_cases k <;> fin_cases w <;> simp [edge2Slots, Fin.rev] at hw' ⊢
    exact fun k ↦ ⟨hmap k _ (hABv k.rev).1, hmap k _ (hABv k.rev).2⟩
  have hPrev : revPoly P = eval4Hom Qrev Arev Brev := by
    rw [hP, eval4Hom, eval4Hom, revPoly, map_sum]
    refine Finset.sum_bij (fun S _ ↦ S.map ⟨Fin.rev, Fin.rev_injective⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro S1 _ S2 _ heq; ext j
      have := Finset.ext_iff.mp heq j.rev
      simpa [Finset.mem_map, Fin.rev_eq_iff] using this
    · intro T _
      refine ⟨T.map ⟨Fin.rev, Fin.rev_injective⟩, mem_univ _, ?_⟩
      ext j; simp [Finset.mem_map, Fin.rev_rev]
    · intro S _
      simp only [map_mul, rename_C, map_prod, Qrev, Arev, Brev, revPoly]
      have hcoeff : Q.coeff (∑ j ∈ S, Finsupp.single j 1) =
          (rename Fin.rev Q).coeff (∑ j ∈ S.map ⟨Fin.rev, Fin.rev_injective⟩, Finsupp.single j 1) := by
        have hdom : ∑ j ∈ S.map ⟨Fin.rev, Fin.rev_injective⟩, Finsupp.single j 1 =
            Finsupp.mapDomain Fin.rev (∑ j ∈ S, Finsupp.single j 1) := by
          rw [Finset.sum_map, Finsupp.mapDomain_finsetSum]
          refine Finset.sum_congr rfl fun j _ ↦ by simp [Finsupp.mapDomain_single]
        rw [hdom, coeff_rename_mapDomain Fin.rev Fin.rev_injective]
      have hA_p : ∏ x ∈ S, rename Fin.rev (A x) = ∏ j ∈ S.map ⟨Fin.rev, Fin.rev_injective⟩, rename Fin.rev (A j.rev) := by
        rw [Finset.prod_map]; refine Finset.prod_congr rfl fun j _ ↦ by simp [Fin.rev_rev]
      have hB_p : ∏ x ∈ Sᶜ, rename Fin.rev (B x) = ∏ j ∈ (S.map ⟨Fin.rev, Fin.rev_injective⟩)ᶜ, rename Fin.rev (B j.rev) := by
        have hc : (S.map ⟨Fin.rev, Fin.rev_injective⟩)ᶜ = Sᶜ.map ⟨Fin.rev, Fin.rev_injective⟩ := by
          ext j; simp only [mem_compl, mem_map, Function.Embedding.coeFn_mk]
          constructor
          · intro h; exact ⟨j.rev, fun hj ↦ h ⟨j.rev, hj, Fin.rev_rev j⟩, Fin.rev_rev j⟩
          · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩; exact ha (Fin.rev_injective hab ▸ hb)
        rw [hc, Finset.prod_map]; refine Finset.prod_congr rfl fun j _ ↦ by simp [Fin.rev_rev]
      rw [hcoeff, hA_p, hB_p]
  have hrev_res := edge2_wronsk_align_123 (irreducible_revPoly hirr) (polyMA_revPoly hMA)
    (vars_revPoly_eq_univ hvars) ((genericAgree_revPoly_iff hirr hMA hvars).mpr hGA)
    hQrev hABrev hABrev_v hPrev
  -- Extract the pair `2` ↔ pair `3` relation on `revPoly P`, which IS pair `1` ↔ pair `0` (swapped `X 0 ↔ X 1`) on `P`!
  have hproj_rev : ∀ (k : Fin 4) (F : MvPolynomial (Fin 8) K), F.vars ⊆ edge2Slots k.rev →
      projEdge2 k (revPoly F) = rename (Equiv.swap 0 1) (projEdge2 k.rev F) := by
    intro k F hF
    conv_lhs => rw [← embedEdge2_projEdge2 k.rev hF]
    have hcomp : revPoly (embedEdge2 k.rev (projEdge2 k.rev F)) =
        embedEdge2 k (rename (Equiv.swap 0 1) (projEdge2 k.rev F)) := by
      simp only [revPoly, embedEdge2, rename_rename]
      exact congrArg (fun f ↦ rename f (projEdge2 k.rev F))
        (funext fun j ↦ by fin_cases k <;> fin_cases j <;> rfl)
    rw [hcomp]
    have hinj_e : ∀ G : MvPolynomial (Fin 2) K, projEdge2 k (embedEdge2 k G) = G := fun G ↦ by
      have hne : (edge2Pair k).1 ≠ (edge2Pair k).2 := by fin_cases k <;> decide
      have halg : (aeval (fun v : Fin 8 ↦
          if v = (edge2Pair k).1 then (X 0 : MvPolynomial (Fin 2) K)
          else if v = (edge2Pair k).2 then X 1 else 0)).comp
          (MvPolynomial.rename ![(edge2Pair k).1, (edge2Pair k).2]) = AlgHom.id K _ :=
        MvPolynomial.algHom_ext fun s ↦ by fin_cases s <;> simp [Ne.symm hne]
      exact AlgHom.congr_fun halg G
    exact hinj_e _
  -- Note swapping `X 0 ↔ X 1` in `ma2` swaps `a10 ↔ a01`, which swaps `wronskX ↔ wronskY`!
  have hW_swap : ∀ (F G : MvPolynomial (Fin 2) K)
      (hF : F.degreeOf 0 ≤ 1 ∧ F.degreeOf 1 ≤ 1) (hG : G.degreeOf 0 ≤ 1 ∧ G.degreeOf 1 ≤ 1),
      let Fr := rename (Equiv.swap (0 : Fin 2) 1) F
      let Gr := rename (Equiv.swap (0 : Fin 2) 1) G
      wronskX (Fr.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) (Fr.coeff (Finsupp.single 0 1))
        (Fr.coeff (Finsupp.single 1 1)) (Fr.coeff 0)
        (Gr.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) (Gr.coeff (Finsupp.single 0 1))
        (Gr.coeff (Finsupp.single 1 1)) (Gr.coeff 0) =
      wronskY (F.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) (F.coeff (Finsupp.single 0 1))
        (F.coeff (Finsupp.single 1 1)) (F.coeff 0)
        (G.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) (G.coeff (Finsupp.single 0 1))
        (G.coeff (Finsupp.single 1 1)) (G.coeff 0) ∧
      wronskY (Fr.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) (Fr.coeff (Finsupp.single 0 1))
        (Fr.coeff (Finsupp.single 1 1)) (Fr.coeff 0)
        (Gr.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) (Gr.coeff (Finsupp.single 0 1))
        (Gr.coeff (Finsupp.single 1 1)) (Gr.coeff 0) =
      wronskX (F.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) (F.coeff (Finsupp.single 0 1))
        (F.coeff (Finsupp.single 1 1)) (F.coeff 0)
        (G.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) (G.coeff (Finsupp.single 0 1))
        (G.coeff (Finsupp.single 1 1)) (G.coeff 0) := by
    intro F G _ _
    have hc : ∀ (H : MvPolynomial (Fin 2) K),
        (rename (Equiv.swap (0 : Fin 2) 1) H).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) =
          H.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) ∧
        (rename (Equiv.swap (0 : Fin 2) 1) H).coeff (Finsupp.single 0 1) =
          H.coeff (Finsupp.single 1 1) ∧
        (rename (Equiv.swap (0 : Fin 2) 1) H).coeff (Finsupp.single 1 1) =
          H.coeff (Finsupp.single 0 1) ∧
        (rename (Equiv.swap (0 : Fin 2) 1) H).coeff 0 = H.coeff 0 := fun H ↦ by
      have h11 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 =
          Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) (Finsupp.single 0 1 + Finsupp.single 1 1) := by
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
        simp [add_comm]
      have h10 : Finsupp.single (0 : Fin 2) 1 = Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) (Finsupp.single 1 1) := by
        rw [Finsupp.mapDomain_single]; simp
      have h01 : Finsupp.single (1 : Fin 2) 1 = Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) (Finsupp.single 0 1) := by
        rw [Finsupp.mapDomain_single]; simp
      have h00 : (0 : Fin 2 →₀ ℕ) = Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) 0 := by simp
      refine ⟨by rw [h11, coeff_rename_mapDomain _ (Equiv.swap _ _).injective, ← h11],
        by rw [h10, coeff_rename_mapDomain _ (Equiv.swap _ _).injective],
        by rw [h01, coeff_rename_mapDomain _ (Equiv.swap _ _).injective],
        by rw [h00, coeff_rename_mapDomain _ (Equiv.swap _ _).injective, ← h00]⟩
    have hF' := hc F; have hG' := hc G
    refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;>
      simp only [hF'.1, hF'.2.1, hF'.2.2.1, hF'.2.2.2, hG'.1, hG'.2.1, hG'.2.2.1, hG'.2.2.2,
        wronskX, wronskY]
  obtain ⟨-, -, -, ⟨l2r, hl2r_ne, hl2r⟩⟩ := hrev_res
  -- Pair `2` of `revPoly P` is swapped pair `1` of `P`; pair `3` of `revPoly P` is swapped pair `0` of `P`!
  have hrev2A : projEdge2 2 (Arev 2) = rename (Equiv.swap 0 1) (projEdge2 1 (A 1)) :=
    hproj_rev 2 (A 1) (hABv 1).1
  have hrev2B : projEdge2 2 (Brev 2) = rename (Equiv.swap 0 1) (projEdge2 1 (B 1)) :=
    hproj_rev 2 (B 1) (hABv 1).2
  have hrev3A : projEdge2 3 (Arev 3) = rename (Equiv.swap 0 1) (projEdge2 0 (A 0)) :=
    hproj_rev 3 (A 0) (hABv 0).1
  have hrev3B : projEdge2 3 (Brev 3) = rename (Equiv.swap 0 1) (projEdge2 0 (B 0)) :=
    hproj_rev 3 (B 0) (hABv 0).2
  dsimp only at hl2r
  rw [hrev2A, hrev2B, hrev3A, hrev3B] at hl2r
  have hsw1 := hW_swap (projEdge2 1 (A 1)) (projEdge2 1 (B 1))
    (projEdge2_deg_le_one 1 (hAB 1).1) (projEdge2_deg_le_one 1 (hAB 1).2)
  have hsw0 := hW_swap (projEdge2 0 (A 0)) (projEdge2 0 (B 0))
    (projEdge2_deg_le_one 0 (hAB 0).1) (projEdge2_deg_le_one 0 (hAB 0).2)
  rw [hsw1.1, hsw1.2, hsw0.1, hsw0.2] at hl2r
  -- So `wy 1 = l2r • wy 0` and `wx 1 = l2r • wx 0` ⇒ with `l0 := l1 / l2r ≠ 0`, `wx 0 = l0 • wx 3` and `wy 0 = l0 • wy 3`!
  set l0 := l1 / l2r
  have hl0_ne : l0 ≠ 0 := div_ne_zero hl1_ne hl2r_ne
  -- Uniform `lam : Fin 4 → K` (`lam 0 = l0`, `lam 1 = l1`, `lam 2 = l2`, `lam 3 = 1`)!
  let lam : Fin 4 → K := ![l0, l1, l2, 1]
  have hlam_ne : ∀ k : Fin 4, lam k ≠ 0 := fun k ↦ by
    fin_cases k; exact hl0_ne; exact hl1_ne; exact hl2_ne; exact one_ne_zero
  -- Let `a11 k, ...` be shorthand for `projEdge2 k (A k)` / `(B k)` coefficients!
  let a11 (k : Fin 4) := (projEdge2 k (A k)).coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  let a10 (k : Fin 4) := (projEdge2 k (A k)).coeff (Finsupp.single 0 1)
  let a01 (k : Fin 4) := (projEdge2 k (A k)).coeff (Finsupp.single 1 1)
  let a00 (k : Fin 4) := (projEdge2 k (A k)).coeff 0
  let b11 (k : Fin 4) := (projEdge2 k (B k)).coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  let b10 (k : Fin 4) := (projEdge2 k (B k)).coeff (Finsupp.single 0 1)
  let b01 (k : Fin 4) := (projEdge2 k (B k)).coeff (Finsupp.single 1 1)
  let b00 (k : Fin 4) := (projEdge2 k (B k)).coeff 0
  have hAk_ma : ∀ k : Fin 4, A k = embedEdge2 k (ma2 (a11 k) (a10 k) (a01 k) (a00 k)) := fun k ↦ by
    have hd := projEdge2_deg_le_one k (hAB k).1
    obtain ⟨u11, u10, u01, u00, heq⟩ := eq_ma2_of_deg_le_one hd.1 hd.2
    have hcoeff : a11 k = u11 ∧ a10 k = u10 ∧ a01 k = u01 ∧ a00 k = u00 := by
      simp only [a11, a10, a01, a00, heq, ma2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, X,
        monomial_mul_monomial, C_mul_monomial, mul_one, coeff_monomial]
      have e1 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
      have e2 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      have e3 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      have e4 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      have e5 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      have e6 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
      simp [e1, e2, e3, e4, e5, e6, e1.symm, e2.symm, e3.symm, e4.symm, e5.symm, e6.symm]
    rw [← embedEdge2_projEdge2 k (hABv k).1, heq, hcoeff.1, hcoeff.2.1, hcoeff.2.2.1, hcoeff.2.2.2]
  have hBk_ma : ∀ k : Fin 4, B k = embedEdge2 k (ma2 (b11 k) (b10 k) (b01 k) (b00 k)) := fun k ↦ by
    have hd := projEdge2_deg_le_one k (hAB k).2
    obtain ⟨u11, u10, u01, u00, heq⟩ := eq_ma2_of_deg_le_one hd.1 hd.2
    have hcoeff : b11 k = u11 ∧ b10 k = u10 ∧ b01 k = u01 ∧ b00 k = u00 := by
      simp only [b11, b10, b01, b00, heq, ma2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, X,
        monomial_mul_monomial, C_mul_monomial, mul_one, coeff_monomial]
      have e1 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
      have e2 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      have e3 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      have e4 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      have e5 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      have e6 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
      simp [e1, e2, e3, e4, e5, e6, e1.symm, e2.symm, e3.symm, e4.symm, e5.symm, e6.symm]
    rw [← embedEdge2_projEdge2 k (hABv k).2, heq, hcoeff.1, hcoeff.2.1, hcoeff.2.2.1, hcoeff.2.2.2]
  have hlam_W : ∀ k : Fin 4,
      let wxk := wronskX (a11 k) (a10 k) (a01 k) (a00 k) (b11 k) (b10 k) (b01 k) (b00 k)
      let wyk := wronskY (a11 k) (a10 k) (a01 k) (a00 k) (b11 k) (b10 k) (b01 k) (b00 k)
      let wx3 := wronskX (a11 3) (a10 3) (a01 3) (a00 3) (b11 3) (b10 3) (b01 3) (b00 3)
      let wy3 := wronskY (a11 3) (a10 3) (a01 3) (a00 3) (b11 3) (b10 3) (b01 3) (b00 3)
      wxk.1 = lam k * wx3.1 ∧ wxk.2.1 = lam k * wx3.2.1 ∧ wxk.2.2 = lam k * wx3.2.2 ∧
      wyk.1 = lam k * wy3.1 ∧ wyk.2.1 = lam k * wy3.2.1 ∧ wyk.2.2 = lam k * wy3.2.2 := by
    intro k; fin_cases k
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · show (wronskX (a11 0) (a10 0) (a01 0) (a00 0) (b11 0) (b10 0) (b01 0) (b00 0)).1 = (l1 / l2r) * _
        dsimp only [a11, a10, a01, a00, b11, b10, b01, b00]
        rw [div_mul_eq_mul_div, eq_div_iff hl2r_ne]; linear_combination -hl2r.2.2.2.1 + hl1.1
      · show (wronskX (a11 0) (a10 0) (a01 0) (a00 0) (b11 0) (b10 0) (b01 0) (b00 0)).2.1 = (l1 / l2r) * _
        dsimp only [a11, a10, a01, a00, b11, b10, b01, b00]
        rw [div_mul_eq_mul_div, eq_div_iff hl2r_ne]; linear_combination -hl2r.2.2.2.2.1 + hl1.2.1
      · show (wronskX (a11 0) (a10 0) (a01 0) (a00 0) (b11 0) (b10 0) (b01 0) (b00 0)).2.2 = (l1 / l2r) * _
        dsimp only [a11, a10, a01, a00, b11, b10, b01, b00]
        rw [div_mul_eq_mul_div, eq_div_iff hl2r_ne]; linear_combination -hl2r.2.2.2.2.2 + hl1.2.2.1
      · show (wronskY (a11 0) (a10 0) (a01 0) (a00 0) (b11 0) (b10 0) (b01 0) (b00 0)).1 = (l1 / l2r) * _
        dsimp only [a11, a10, a01, a00, b11, b10, b01, b00]
        rw [div_mul_eq_mul_div, eq_div_iff hl2r_ne]; linear_combination -hl2r.1 + hl1.2.2.2.1
      · show (wronskY (a11 0) (a10 0) (a01 0) (a00 0) (b11 0) (b10 0) (b01 0) (b00 0)).2.1 = (l1 / l2r) * _
        dsimp only [a11, a10, a01, a00, b11, b10, b01, b00]
        rw [div_mul_eq_mul_div, eq_div_iff hl2r_ne]; linear_combination -hl2r.2.1 + hl1.2.2.2.2.1
      · show (wronskY (a11 0) (a10 0) (a01 0) (a00 0) (b11 0) (b10 0) (b01 0) (b00 0)).2.2 = (l1 / l2r) * _
        dsimp only [a11, a10, a01, a00, b11, b10, b01, b00]
        rw [div_mul_eq_mul_div, eq_div_iff hl2r_ne]; linear_combination -hl2r.2.2.1 + hl1.2.2.2.2.2
    · exact hl1
    · exact hl2
    · simp [lam]
  -- Apply `wronsk_proportional_normal` to pair `3` to obtain the SINGLE common Möbius map `β`!
  obtain ⟨β, h3, hβ, hh3, hnorm3⟩ := wronsk_proportional_normal h2
    (a11 3) (a10 3) (a01 3) (a00 3) (b11 3) (b10 3) (b01 3) (b00 3) c hc_ne
    (hW_ne 3).1 (hW_ne 3).2 ⟨hc1, hc2, hc3⟩
  -- Pull back `P` by `fun _ ↦ β`: `cubePull P (fun _ ↦ β) = eval4Hom Q A_β B_β` where
  -- `A_β k = embedEdge2 k (mobPull2 β a_k)` and `B_β k = embedEdge2 k (mobPull2 β b_k)`!
  have hP_pull : cubePull P (fun _ ↦ β) =
      eval4Hom Q (fun k ↦ embedEdge2 k (mobPull2 β (a11 k) (a10 k) (a01 k) (a00 k)))
                 (fun k ↦ embedEdge2 k (mobPull2 β (b11 k) (b10 k) (b01 k) (b00 k))) := by
    have hcp := edge2PairRankLE2_cubePull ⟨Q, A, B, hQ, hAB, hABv, hP⟩ (fun _ ↦ β)
    -- Recompute directly via `facePull_edge2_ma2`!
    have hcp_sum : ∀ (s : Finset (Finset (Fin 4))) (f : Finset (Fin 4) → MvPolynomial (Fin 8) K),
        cubePull (∑ S ∈ s, f S) (fun _ ↦ β) = ∑ S ∈ s, cubePull (f S) (fun _ ↦ β) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [cubePull]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        simp only [cubePull, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    rw [hP, eval4Hom, hcp_sum, eval4Hom]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [mul_assoc, cubePull_C_mul, mul_assoc]; congr 1
    let G : Fin 4 → MvPolynomial (Fin 8) K := fun k ↦ if k ∈ S then A k else B k
    have hG_MA : ∀ k, PolyMA (G k) := fun k ↦ by simp only [G]; split_ifs; exact (hAB k).1; exact (hAB k).2
    have hG_vars : ∀ k, (G k).vars ⊆ edge2Slots k := fun k ↦ by simp only [G]; split_ifs; exact (hABv k).1; exact (hABv k).2
    have hprod_eq : (∏ j ∈ S, A j) * (∏ j ∈ Sᶜ, B j) = ∏ k : Fin 4, G k := by
      rw [← Finset.prod_mul_prod_compl S G]
      congr 1
      · exact Finset.prod_congr rfl fun j hj ↦ by simp [G, hj]
      · exact Finset.prod_congr rfl fun j hj ↦ by simp [G, Finset.mem_compl.mp hj]
    have h01 : PolyMA (G 0 * G 1) := polyMA_mul_of_disjoint (hG_MA 0) (hG_MA 1) (hG_vars 0) (hG_vars 1) (by decide)
    have h01_v : (G 0 * G 1).vars ⊆ edge2Slots 0 ∪ edge2Slots 1 :=
      (vars_mul _ _).trans (union_subset_union (hG_vars 0) (hG_vars 1))
    have h23 : PolyMA (G 2 * G 3) := polyMA_mul_of_disjoint (hG_MA 2) (hG_MA 3) (hG_vars 2) (hG_vars 3) (by decide)
    have h23_v : (G 2 * G 3).vars ⊆ edge2Slots 2 ∪ edge2Slots 3 :=
      (vars_mul _ _).trans (union_subset_union (hG_vars 2) (hG_vars 3))
    have hU : (edge2Slots 0 ∪ edge2Slots 1) ∪ (edge2Slots 2 ∪ edge2Slots 3) = Finset.univ := by decide
    have htop : cubePull ((G 0 * G 1) * (G 2 * G 3)) (fun _ ↦ β) =
        facePull (edge2Slots 0 ∪ edge2Slots 1) (fun _ ↦ β) (G 0 * G 1) *
        facePull (edge2Slots 2 ∪ edge2Slots 3) (fun _ ↦ β) (G 2 * G 3) := by
      rw [cubePull_mul_of_disjoint h01 h23 h01_v h23_v (by decide), hU, compl_univ, prod_empty, mul_one]
    have hfp_G : ∀ k : Fin 4, facePull (edge2Slots k) (fun _ ↦ β) (G k) =
        if k ∈ S then embedEdge2 k (mobPull2 β (a11 k) (a10 k) (a01 k) (a00 k))
        else embedEdge2 k (mobPull2 β (b11 k) (b10 k) (b01 k) (b00 k)) := fun k ↦ by
      simp only [G]; split_ifs
      · rw [hAk_ma k, facePull_edge2_ma2]
      · rw [hBk_ma k, facePull_edge2_ma2]
    have hprod_R : (∏ j ∈ S, embedEdge2 j (mobPull2 β (a11 j) (a10 j) (a01 j) (a00 j))) *
        (∏ j ∈ Sᶜ, embedEdge2 j (mobPull2 β (b11 j) (b10 j) (b01 j) (b00 j))) =
        ∏ k : Fin 4, facePull (edge2Slots k) (fun _ ↦ β) (G k) := by
      rw [← Finset.prod_mul_prod_compl S (fun k ↦ facePull (edge2Slots k) (fun _ ↦ β) (G k))]
      congr 1
      · exact Finset.prod_congr rfl fun j hj ↦ by simp [hfp_G j, hj]
      · exact Finset.prod_congr rfl fun j hj ↦ by simp [hfp_G j, Finset.mem_compl.mp hj]
    rw [hprod_eq, hprod_R, Fin.prod_univ_four, Fin.prod_univ_four]
    have hassoc : G 0 * G 1 * G 2 * G 3 = (G 0 * G 1) * (G 2 * G 3) := by ring
    rw [hassoc, htop,
      facePull_mul_of_disjoint (hG_MA 0) (hG_MA 1) (hG_vars 0) (hG_vars 1) (by decide),
      facePull_mul_of_disjoint (hG_MA 2) (hG_MA 3) (hG_vars 2) (hG_vars 3) (by decide)]
    ring
  -- Express each `mobPull2 β a_k, mobPull2 β b_k` as `ma2`, and note their Wronskians equal
  -- `(lam k / gdet h3)` times the Wronskian of the canonical normal form of pair `3`!
  have hmob_deg : ∀ (u11 u10 u01 u00 : K),
      (mobPull2 β u11 u10 u01 u00).degreeOf 0 ≤ 1 ∧ (mobPull2 β u11 u10 u01 u00).degreeOf 1 ≤ 1 := by
    intro u11 u10 u01 u00
    have h1 : ∀ a b : K, (C a * X 0 + C b : MvPolynomial (Fin 2) K).degreeOf 0 ≤ 1 ∧
        (C a * X 0 + C b : MvPolynomial (Fin 2) K).degreeOf 1 = 0 := fun a b ↦
      ⟨(degreeOf_add_le 0 _ _).trans (max_le ((degreeOf_C_mul_le _ 0 _).trans (by simp [])) (by simp)),
       Nat.eq_zero_of_le_zero ((degreeOf_add_le 1 _ _).trans (max_le ((degreeOf_C_mul_le _ 1 _).trans (by simp [degreeOf_X])) (by simp)))⟩
    have h2' : ∀ a b : K, (C a * X 1 + C b : MvPolynomial (Fin 2) K).degreeOf 0 = 0 ∧
        (C a * X 1 + C b : MvPolynomial (Fin 2) K).degreeOf 1 ≤ 1 := fun a b ↦
      ⟨Nat.eq_zero_of_le_zero ((degreeOf_add_le 0 _ _).trans (max_le ((degreeOf_C_mul_le _ 0 _).trans (by simp [degreeOf_X])) (by simp))),
       (degreeOf_add_le 1 _ _).trans (max_le ((degreeOf_C_mul_le _ 1 _).trans (by simp [])) (by simp))⟩
    have hprod : ∀ (r a b a' b' : K),
        (C r * (C a * X 0 + C b) * (C a' * X 1 + C b') : MvPolynomial (Fin 2) K).degreeOf 0 ≤ 1 ∧
        (C r * (C a * X 0 + C b) * (C a' * X 1 + C b') : MvPolynomial (Fin 2) K).degreeOf 1 ≤ 1 := fun r a b a' b' ↦
      ⟨(degreeOf_mul_le 0 _ _).trans (by have := (degreeOf_C_mul_le _ 0 r).trans (h1 a b).1; have := (h2' a' b').1; omega),
       (degreeOf_mul_le 1 _ _).trans (by have := (degreeOf_C_mul_le _ 1 r).trans (le_of_eq (h1 a b).2); have := (h2' a' b').2; omega)⟩
    constructor <;> (
      unfold mobPull2
      refine (degreeOf_add_le _ _ _).trans (max_le ?_ (by first | exact (hprod _ _ _ _ _).1 | exact (hprod _ _ _ _ _).2))
      refine (degreeOf_add_le _ _ _).trans (max_le ?_ (by first | exact (hprod _ _ _ _ _).1 | exact (hprod _ _ _ _ _).2))
      exact (degreeOf_add_le _ _ _).trans (max_le (by first | exact (hprod _ _ _ _ _).1 | exact (hprod _ _ _ _ _).2)
        (by first | exact (hprod _ _ _ _ _).1 | exact (hprod _ _ _ _ _).2)))
  have hex_ma_pull : ∀ k : Fin 4, ∃ p11 p10 p01 p00 q11 q10 q01 q00 : K,
      mobPull2 β (a11 k) (a10 k) (a01 k) (a00 k) = ma2 p11 p10 p01 p00 ∧
      mobPull2 β (b11 k) (b10 k) (b01 k) (b00 k) = ma2 q11 q10 q01 q00 := fun k ↦ by
    obtain ⟨p11, p10, p01, p00, hp⟩ := eq_ma2_of_deg_le_one (hmob_deg (a11 k) (a10 k) (a01 k) (a00 k)).1 (hmob_deg (a11 k) (a10 k) (a01 k) (a00 k)).2
    obtain ⟨q11, q10, q01, q00, hq⟩ := eq_ma2_of_deg_le_one (hmob_deg (b11 k) (b10 k) (b01 k) (b00 k)).1 (hmob_deg (b11 k) (b10 k) (b01 k) (b00 k)).2
    exact ⟨p11, p10, p01, p00, q11, q10, q01, q00, hp, hq⟩
  choose p11 p10 p01 p00 q11 q10 q01 q00 hAp hBp using hex_ma_pull
  have hp00 : pderiv (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
  have hp01 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
  have hp10 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
  have hp11 : pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
  -- Wronskian of `(ma2 (p k), ma2 (q k))` equals `(lam k / gdet h3)` times Wronskian of `(A3', B3')`!
  set A3' := C h3.1 * mobPull2 β (a11 3) (a10 3) (a01 3) (a00 3) +
             C h3.2.1 * mobPull2 β (b11 3) (b10 3) (b01 3) (b00 3)
  set B3' := C h3.2.2.1 * mobPull2 β (a11 3) (a10 3) (a01 3) (a00 3) +
             C h3.2.2.2 * mobPull2 β (b11 3) (b10 3) (b01 3) (b00 3)
  have hWk_rel : ∀ k : Fin 4,
      pderiv 0 (ma2 (p11 k) (p10 k) (p01 k) (p00 k)) * ma2 (q11 k) (q10 k) (q01 k) (q00 k) -
        ma2 (p11 k) (p10 k) (p01 k) (p00 k) * pderiv 0 (ma2 (q11 k) (q10 k) (q01 k) (q00 k)) =
        C (lam k / gdet h3) * (pderiv 0 A3' * B3' - A3' * pderiv 0 B3') ∧
      pderiv 1 (ma2 (p11 k) (p10 k) (p01 k) (p00 k)) * ma2 (q11 k) (q10 k) (q01 k) (q00 k) -
        ma2 (p11 k) (p10 k) (p01 k) (p00 k) * pderiv 1 (ma2 (q11 k) (q10 k) (q01 k) (q00 k)) =
        C (lam k / gdet h3) * (pderiv 1 A3' * B3' - A3' * pderiv 1 B3') := by
    intro k
    have hpull_W : ∀ (u11 u10 u01 u00 v11 v10 v01 v00 : K) (z : Fin 2 → K),
        let wX := wronskX u11 u10 u01 u00 v11 v10 v01 v00
        let wY := wronskY u11 u10 u01 u00 v11 v10 v01 v00
        let lx := β.1 * z 0 + β.2.1; let dx := β.2.2.1 * z 0 + β.2.2.2
        let ly := β.1 * z 1 + β.2.1; let dy := β.2.2.1 * z 1 + β.2.2.2
        eval z (pderiv 0 (mobPull2 β u11 u10 u01 u00) * mobPull2 β v11 v10 v01 v00 -
          mobPull2 β u11 u10 u01 u00 * pderiv 0 (mobPull2 β v11 v10 v01 v00)) =
          gdet β * (wX.1 * ly ^ 2 + wX.2.1 * ly * dy + wX.2.2 * dy ^ 2) ∧
        eval z (pderiv 1 (mobPull2 β u11 u10 u01 u00) * mobPull2 β v11 v10 v01 v00 -
          mobPull2 β u11 u10 u01 u00 * pderiv 1 (mobPull2 β v11 v10 v01 v00)) =
          gdet β * (wY.1 * lx ^ 2 + wY.2.1 * lx * dx + wY.2.2 * dx ^ 2) := fun u11 u10 u01 u00 v11 v10 v01 v00 z ↦ by
      simp only [mobPull2, gdet, wronskX, wronskY, map_sub, map_mul, map_add, Derivation.leibniz,
        smul_eq_mul, pderiv_C, hp00, hp01, hp10, hp11, eval_C, eval_X, map_one, map_zero]
      constructor <;> ring
    have hlin_W : ∀ (F G : MvPolynomial (Fin 2) K) (s : Fin 2),
        pderiv s (C h3.1 * F + C h3.2.1 * G) * (C h3.2.2.1 * F + C h3.2.2.2 * G) -
          (C h3.1 * F + C h3.2.1 * G) * pderiv s (C h3.2.2.1 * F + C h3.2.2.2 * G) =
          C (gdet h3) * (pderiv s F * G - F * pderiv s G) := fun F G s ↦ by
      simp only [gdet, map_add, map_sub, map_mul, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero]; ring
    have hlw := hlam_W k
    rw [← hAp k, ← hBp k]
    constructor
    · refine MvPolynomial.funext fun z ↦ ?_
      dsimp only [A3', B3']; rw [hlin_W _ _ 0]
      simp only [map_mul, eval_C, (hpull_W _ _ _ _ _ _ _ _ z).1, hlw.1, hlw.2.1, hlw.2.2.1]
      field_simp [hh3]
    · refine MvPolynomial.funext fun z ↦ ?_
      dsimp only [A3', B3']; rw [hlin_W _ _ 1]
      simp only [map_mul, eval_C, (hpull_W _ _ _ _ _ _ _ _ z).2, hlw.2.2.2.1, hlw.2.2.2.2.1, hlw.2.2.2.2.2]
      field_simp [hh3]
  have hpoly_W : ∀ (k : Fin 4),
      (pderiv 0 (ma2 (p11 k) (p10 k) (p01 k) (p00 k)) * ma2 (q11 k) (q10 k) (q01 k) (q00 k) -
        ma2 (p11 k) (p10 k) (p01 k) (p00 k) * pderiv 0 (ma2 (q11 k) (q10 k) (q01 k) (q00 k)) =
        let w := wronskX (p11 k) (p10 k) (p01 k) (p00 k) (q11 k) (q10 k) (q01 k) (q00 k)
        C w.1 * X 1 ^ 2 + C w.2.1 * X 1 + C w.2.2) ∧
      (pderiv 1 (ma2 (p11 k) (p10 k) (p01 k) (p00 k)) * ma2 (q11 k) (q10 k) (q01 k) (q00 k) -
        ma2 (p11 k) (p10 k) (p01 k) (p00 k) * pderiv 1 (ma2 (q11 k) (q10 k) (q01 k) (q00 k)) =
        let w := wronskY (p11 k) (p10 k) (p01 k) (p00 k) (q11 k) (q10 k) (q01 k) (q00 k)
        C w.1 * X 0 ^ 2 + C w.2.1 * X 0 + C w.2.2) := fun k ↦ by
    simp only [ma2, wronskX, wronskY, map_add, map_sub, map_mul, Derivation.leibniz, smul_eq_mul,
      pderiv_C, hp00, hp01, hp10, hp11, mul_one, mul_zero, add_zero, zero_add]
    constructor <;> ring
  -- Helper to extract `w = (r2, r1, r0)` from `C w.1 * X s ^ 2 + C w.2.1 * X s + C w.2.2 = C r2 * X s ^ 2 + C r1 * X s + C r0`:
  have hquad_eq_x : ∀ (w : K × K × K) (r2 r1 r0 : K),
      (C w.1 * X 1 ^ 2 + C w.2.1 * X 1 + C w.2.2 : MvPolynomial (Fin 2) K) =
        C r2 * X 1 ^ 2 + C r1 * X 1 + C r0 → w = (r2, r1, r0) := by
    intro ⟨w2, w1, w0⟩ r2 r1 r0 h
    have e0 := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → K)) h
    have e1 := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → K)) h
    have em1 := congrArg (MvPolynomial.eval (![0, -1] : Fin 2 → K)) h
    simp only [map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val] at e0 e1 em1
    have hw0 : w0 = r0 := by linear_combination e0
    have hw2 : w2 = r2 := by
      have : 2 * (w2 - r2) = 0 := by linear_combination e1 + em1 - 2 * e0
      linear_combination (mul_eq_zero.mp this).resolve_left h2
    have hw1 : w1 = r1 := by linear_combination e1 - hw2 - hw0
    exact Prod.ext hw2 (Prod.ext hw1 hw0)
  have hquad_eq_y : ∀ (w : K × K × K) (r2 r1 r0 : K),
      (C w.1 * X 0 ^ 2 + C w.2.1 * X 0 + C w.2.2 : MvPolynomial (Fin 2) K) =
        C r2 * X 0 ^ 2 + C r1 * X 0 + C r0 → w = (r2, r1, r0) := by
    intro ⟨w2, w1, w0⟩ r2 r1 r0 h
    have e0 := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → K)) h
    have e1 := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → K)) h
    have em1 := congrArg (MvPolynomial.eval (![-1, 0] : Fin 2 → K)) h
    simp only [map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val] at e0 e1 em1
    have hw0 : w0 = r0 := by linear_combination e0
    have hw2 : w2 = r2 := by
      have : 2 * (w2 - r2) = 0 := by linear_combination e1 + em1 - 2 * e0
      linear_combination (mul_eq_zero.mp this).resolve_left h2
    have hw1 : w1 = r1 := by linear_combination e1 - hw2 - hw0
    exact Prod.ext hw2 (Prod.ext hw1 hw0)
  -- Dispatch the 3 normal forms of pair `3` using `companion_pencil_*` + `eval4Hom_mobPull4`!
  rcases hnorm3 with ⟨hA3, hB3⟩ | ⟨_, hA3, hB3⟩ | ⟨_, hA3, hB3⟩
  · -- **Case P**: `(A3', B3') = (C c * X 0 + X 1, 1)`
    have hcomp : ∀ k : Fin 4, ∃ hk : K × K × K × K, gdet hk ≠ 0 ∧
        ma2 (p11 k) (p10 k) (p01 k) (p00 k) = C hk.1 * (C c * X 0 + X 1) + C hk.2.1 * 1 ∧
        ma2 (q11 k) (q10 k) (q01 k) (q00 k) = C hk.2.2.1 * (C c * X 0 + X 1) + C hk.2.2.2 * 1 := by
      intro k
      have hw := hWk_rel k
      rw [(hpoly_W k).1, (hpoly_W k).2, show A3' = C c * X 0 + X 1 from hA3, show B3' = 1 from hB3] at hw
      have hwx : wronskX (p11 k) (p10 k) (p01 k) (p00 k) (q11 k) (q10 k) (q01 k) (q00 k) =
          (0, 0, (lam k / gdet h3) * c) := by
        apply hquad_eq_x; rw [hw.1]
        simp only [map_add, map_mul, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_one,
          hp00, hp01, mul_one, mul_zero, add_zero, sub_zero, map_zero]; ring
      have hwy : wronskY (p11 k) (p10 k) (p01 k) (p00 k) (q11 k) (q10 k) (q01 k) (q00 k) =
          (0, 0, lam k / gdet h3) := by
        apply hquad_eq_y; rw [hw.2]
        simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_one,
          hp10, hp11, mul_one, mul_zero, add_zero, zero_add, sub_zero, map_zero]; ring
      exact companion_pencil_parabolic h2 hc_ne (div_ne_zero (hlam_ne k) hh3) hwx hwy
    choose hk hhk hA_hk hB_hk using hcomp
    refine ⟨β, mobPull4 Q hk, hβ, mobPull4_deg_le_one Q hk, Or.inl ⟨c, hc_ne, ?_⟩⟩
    rw [hP_pull, eval4Hom_mobPull4 hQ]
    congr 1 <;> funext k
    · rw [hAp k, hA_hk k]; simp only [embedEdge2, map_add, map_mul, map_one, rename_C, rename_X, Matrix.cons_val]
    · rw [hBp k, hB_hk k]; simp only [embedEdge2, map_add, map_mul, map_one, rename_C, rename_X, Matrix.cons_val]
  · -- **Case H+**: `(A3', B3') = (X 0 * X 1, 1)`
    have hcomp : ∀ k : Fin 4, ∃ hk : K × K × K × K, gdet hk ≠ 0 ∧
        ma2 (p11 k) (p10 k) (p01 k) (p00 k) = C hk.1 * (X 0 * X 1) + C hk.2.1 * 1 ∧
        ma2 (q11 k) (q10 k) (q01 k) (q00 k) = C hk.2.2.1 * (X 0 * X 1) + C hk.2.2.2 * 1 := by
      intro k
      have hw := hWk_rel k
      rw [(hpoly_W k).1, (hpoly_W k).2, show A3' = X 0 * X 1 from hA3, show B3' = 1 from hB3] at hw
      have hwx : wronskX (p11 k) (p10 k) (p01 k) (p00 k) (q11 k) (q10 k) (q01 k) (q00 k) =
          (0, lam k / gdet h3, 0) := by
        apply hquad_eq_x; rw [hw.1]
        simp only [Derivation.leibniz, smul_eq_mul, pderiv_one,
          hp00, hp01, mul_one, mul_zero, add_zero, zero_add, sub_zero, map_zero]; ring
      have hwy : wronskY (p11 k) (p10 k) (p01 k) (p00 k) (q11 k) (q10 k) (q01 k) (q00 k) =
          (0, lam k / gdet h3, 0) := by
        apply hquad_eq_y; rw [hw.2]
        simp only [Derivation.leibniz, smul_eq_mul, pderiv_one,
          hp10, hp11, mul_one, mul_zero, add_zero, sub_zero, map_zero]; ring
      exact companion_pencil_hyp_pos h2 (div_ne_zero (hlam_ne k) hh3) hwx hwy
    choose hk hhk hA_hk hB_hk using hcomp
    refine ⟨β, mobPull4 Q hk, hβ, mobPull4_deg_le_one Q hk, Or.inr (Or.inl ?_)⟩
    rw [hP_pull, eval4Hom_mobPull4 hQ]
    congr 1 <;> funext k
    · rw [hAp k, hA_hk k]; simp only [embedEdge2, map_add, map_mul, map_one, rename_C, rename_X, Matrix.cons_val]
    · rw [hBp k, hB_hk k]; simp only [embedEdge2, map_add, map_mul, map_one, rename_C, rename_X, Matrix.cons_val]
  · -- **Case H-**: `(A3', B3') = (X 0, X 1)`
    have hcomp : ∀ k : Fin 4, ∃ hk : K × K × K × K, gdet hk ≠ 0 ∧
        ma2 (p11 k) (p10 k) (p01 k) (p00 k) = C hk.1 * X 0 + C hk.2.1 * X 1 ∧
        ma2 (q11 k) (q10 k) (q01 k) (q00 k) = C hk.2.2.1 * X 0 + C hk.2.2.2 * X 1 := by
      intro k
      have hw := hWk_rel k
      rw [(hpoly_W k).1, (hpoly_W k).2, show A3' = X 0 from hA3, show B3' = X 1 from hB3] at hw
      have hwx : wronskX (p11 k) (p10 k) (p01 k) (p00 k) (q11 k) (q10 k) (q01 k) (q00 k) =
          (0, -(-(lam k / gdet h3)), 0) := by
        apply hquad_eq_x; rw [hw.1]
        simp only [map_neg, hp00, hp01, mul_zero, add_zero, sub_zero, map_zero]; ring
      have hwy : wronskY (p11 k) (p10 k) (p01 k) (p00 k) (q11 k) (q10 k) (q01 k) (q00 k) =
          (0, -(lam k / gdet h3), 0) := by
        apply hquad_eq_y; rw [hw.2]
        simp only [map_neg, hp10, hp11, mul_one, add_zero, map_zero]; ring
      exact companion_pencil_hyp_neg h2 (neg_ne_zero.mpr (div_ne_zero (hlam_ne k) hh3)) hwx hwy
    choose hk hhk hA_hk hB_hk using hcomp
    refine ⟨β, mobPull4 Q hk, hβ, mobPull4_deg_le_one Q hk, Or.inr (Or.inr ?_)⟩
    rw [hP_pull, eval4Hom_mobPull4 hQ]
    congr 1 <;> funext k
    · rw [hAp k, hA_hk k]; simp only [embedEdge2, map_add, map_mul, rename_C, rename_X, Matrix.cons_val]
    · rw [hBp k, hB_hk k]; simp only [embedEdge2, map_add, map_mul, rename_C, rename_X, Matrix.cons_val]

end

end IntegrableSystems.CubeType.O2DirectPhase2
