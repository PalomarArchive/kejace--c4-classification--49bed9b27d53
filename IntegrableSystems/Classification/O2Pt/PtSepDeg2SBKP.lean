module

public import IntegrableSystems.Classification.O2Pt.PtOrbit
public import IntegrableSystems.Classification.CubeTypeO2SepAffine

/-!
# O2-pt Separation for Schwarzian BKP, Miwa, Double-Root Essential Affine, and Homogeneous Linear

Using the `LatticeClosed` barrier (`latticeClosed_of_stabilizer` and `comOrbitSet_of_u0PtEquiv` in
`O2Pt.PtOrbit`), we prove sharp `O2-pt` separation theorems for four of the irreducible families:

1. **Schwarzian BKP (`sBKP`)**:
   - `latticeClosed_sBKP`: `{ C c * sBKPγ γ | c ≠ 0, gdet γ ≠ 0 }` is `LatticeClosed`.
   - `not_u0PtEquiv_sBKP_of_eval`: every polynomial `U0PtEquiv` to `sBKPc 0` vanishes on
     `X₁ = X₃, X₄ = X₆`.
   - `not_u0PtEquiv_sBKP_u0Family`, `not_u0PtEquiv_sBKP_binomialPoly`: `sBKP` is `O2-pt`-separated
     from all affine, Miwa, edge-quadric, and quartic-binomial rules.
2. **Miwa (`M_{1, r}`)**:
   - `miwa_stabilizer_diag`: for every `r ≠ 0` (`CharZero K`), the common Möbius stabilizer of
     `u0MiwaPoly 1 r` consists exclusively of diagonal matrices `(a, 0, 0, d)`.
   - `latticeClosed_miwa`: `{ u0MiwaPoly 1 r }` is `LatticeClosed`.
   - `u0PtEquiv_u0MiwaPoly_iff`: `U0PtEquiv (evalP (u0MiwaPoly 1 r)) (evalP (u0MiwaPoly 1 r')) ↔ r = r'`.
3. **Double/triple-root essential affine (`A(1, p, q, r, 1)` with `(1+p)(1+q)(1+r) = 0 ∧ affD p q r = 0`)**:
   - `affEss_stabilizer_unipotent`: the common Möbius stabilizer consists exclusively of unipotent
     translations `(d, b, 0, d)`.
   - `latticeClosed_essD0`: `{ u0AffPoly 1 p q r 1, u0AffPoly 1 r q p 1 }` is `LatticeClosed`.
   - `not_u0PtEquiv_essD0_homAff`: no double/triple-root essential affine rule is `O2-pt`-equivalent
     to any homogeneous linear rule.
   - `u0PtEquiv_essD0_iff`: `U0PtEquiv` iff `(p', q', r') = (p, q, r) ∨ (p', q', r') = (r, q, p)`.
   - `not_u0PtEquiv_essD0_binomialPoly`: separated from all GA quartic binomials.
4. **Homogeneous rank-one linear (`A(1, p, q, r, 0)`)**:
   - `latticeClosed_homAff`: the projective orbit (with simple-root translations) is `LatticeClosed`.
   - `u0PtEquiv_homAff_iff`: `U0PtEquiv` iff `∃ μ ≠ 0, (p', q', r') = (μ p, μ q, μ r) ∨ (μ r, μ q, μ p)`.
   - `not_u0PtEquiv_homAff_binomialPoly`: separated from all GA quartic binomials.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Pt

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.O2ListLevelTwist
  IntegrableSystems.CubeType.O2SepLevelTwist IntegrableSystems.CubeType.O2SepQuartic
  IntegrableSystems.CubeType.O2SepFamilies IntegrableSystems.CubeType.O2SepAffine
  IntegrableSystems.CubeType.QuarticBinomials IntegrableSystems.CubeType.ConfluentSBKP

noncomputable section

variable {K : Type*} [Field K]

private theorem polyMA_C_mul' {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (c : K) :
    PolyMA (C c * P) := fun v ↦ (degreeOf_C_mul_le _ v c).trans (hP v)

/-! ## 1. Schwarzian BKP: `LatticeClosed` and cross-family separation -/

section SBKP

/-- The full `sBKP^γ` family (closed under nonzero scalars so it is strictly `ρ`-closed). -/
def SBKPFamily (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ ∃ γ : K × K × K × K, gdet γ ≠ 0 ∧ R = C c * sBKPγ γ

theorem polyMA_of_sbkpFamily {R : MvPolynomial (Fin 8) K} (h : SBKPFamily R) : PolyMA R := by
  obtain ⟨c, -, γ, -, rfl⟩ := h
  exact polyMA_C_mul' (polyMA_sBKPγ γ) c

theorem sbkpFamily_rename [Infinite K] {R : MvPolynomial (Fin 8) K} (h : SBKPFamily R) :
    SBKPFamily (rename (Symmetry.gen 2) R) := by
  obtain ⟨c, hc, ⟨a, b, c', d⟩, hγ, rfl⟩ := h
  refine ⟨-c, neg_ne_zero.mpr hc, (a, b, c', d), hγ, ?_⟩
  rw [map_mul, rename_C, rename_gen_two_sBKPγ, ← mul_assoc, ← C_mul]
  congr 1; ring

/-- Bilinear `2×2` determinant of two Möbius-transformed projective points. -/
private theorem mob_det_gmul_left (m A B : K × K × K × K) (x y : K) :
    let mA := gmul m A
    let mB := gmul m B
    (mA.1 * x + mA.2.1) * (mB.2.2.1 * y + mB.2.2.2) -
      (mB.1 * y + mB.2.1) * (mA.2.2.1 * x + mA.2.2.2) =
    gdet m * ((A.1 * x + A.2.1) * (B.2.2.1 * y + B.2.2.2) -
      (B.1 * y + B.2.1) * (A.2.2.1 * x + A.2.2.2)) := by
  obtain ⟨u, v, w, z⟩ := m
  obtain ⟨a, b, c, d⟩ := A
  obtain ⟨e, f, g, h⟩ := B
  simp only [gmul, gdet]
  ring

/-- If `m` commutes projectively with `γ` (`gconj m γ = gsc l γ`, `gdet m ≠ 0`), then the
weight-level power pullback `cubePull (sBKPγ γ) (v ↦ m^{|v|})` equals
`C (l * gdet m ^ 3) * sBKPγ (gmul γ (gpow m 2))`. -/
theorem cubePull_sBKPγ_gpow [Infinite K] {γ m : K × K × K × K} {l : K}
    (hm : gdet m ≠ 0) (hcomm : gconj m γ = gsc l γ) :
    cubePull (sBKPγ γ) (fun v ↦ gpow m (vertexWt v)) =
      C (l * gdet m ^ 3) * sBKPγ (gmul γ (gpow m 2)) := by
  set m2 := gpow m 2 with hm2_def
  set gm2 := gmul γ m2 with hgm2_def
  -- From `adj(m) · γ · m = l · γ`, multiply on left by `m` to get `det(m) · (γ · m) = l · (m · γ)`.
  have hgm_comm : gsc (gdet m) (gmul γ m) = gsc l (gmul m γ) := by
    have h1 : gmul m (gconj m γ) = gmul m (gsc l γ) := congrArg (gmul m) hcomm
    rw [gconj, ← gmul_assoc', gmul_gadj, gmul_gsc_right] at h1
    have h2 : ∀ A : K × K × K × K, gmul (gdet m, 0, 0, gdet m) A = gsc (gdet m) A := by
      rintro ⟨a, b, c, d⟩; simp [gmul, gsc]
    rwa [h2] at h1
  -- Hence `det(m) · (γ · m³) = l · m · (γ · m²)`:
  have hgm3 : gsc (gdet m) (gmul γ (gpow m 3)) = gsc l (gmul m gm2) := by
    have hp3 : gpow m 3 = gmul m m2 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, gpow_succ_left]
    rw [hp3, ← gmul_assoc', ← gmul_gsc_left, hgm_comm, gmul_gsc_left, gmul_assoc', hgm2_def]
  -- Also `m² · adj(γ · m²) = det(m)² · adj(γ)`:
  have hadj_gm2 : gmul m2 (gadj gm2) = gsc (gdet m ^ 2) (gadj γ) := by
    have hadj_mul : ∀ A B : K × K × K × K, gadj (gmul A B) = gmul (gadj B) (gadj A) := by
      rintro ⟨a, b, c, d⟩ ⟨e, f, g, h⟩
      simp only [gadj, gmul, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
    rw [hgm2_def, hadj_mul, ← gmul_assoc', gmul_gadj, hm2_def, gdet_gpow]
    obtain ⟨a, b, c, d⟩ := gadj γ
    simp [gmul, gsc]
  refine MvPolynomial.funext fun x ↦ ?_
  rw [sBKPγ, cubePull_cubePull (polyMA_sBKPc 0), eval_cubePull_sBKP0, map_mul, eval_C]
  rw [sBKPγ, eval_cubePull_sBKP0]
  -- Define shorthand for the bilinear form `D A B i j`
  let D : (K × K × K × K) → (K × K × K × K) → Fin 8 → Fin 8 → K := fun A B i j ↦
    (A.1 * x i + A.2.1) * (B.2.2.1 * x j + B.2.2.2) -
      (B.1 * x j + B.2.1) * (A.2.2.1 * x i + A.2.2.2)
  have hD_eq : ∀ (μ : Fin 8 → K × K × K × K) (i j : Fin 8),
      hD (fun k ↦ (μ k).1 * x k + (μ k).2.1) (fun k ↦ (μ k).2.2.1 * x k + (μ k).2.2.2) 0 i j =
        D (μ i) (μ j) i j := by
    intro μ i j; simp [hD, D]
  simp only [hD_eq]
  -- Evaluate the 8 slots of LHS (`μ_L`) and RHS (`μ_R`)
  have hL0 : gmul (ltMu γ 0) (gpow m (vertexWt 0)) = gadj γ := by
    simp [ltMu, vertexWt, gpow_zero, gmul_id_right]
  have hL1 : gmul (ltMu γ 1) (gpow m (vertexWt 1)) = m := by
    simp [ltMu, vertexWt, gmul_id_left]
  have hL2 : gmul (ltMu γ 2) (gpow m (vertexWt 2)) = m := by
    simp [ltMu, vertexWt, gmul_id_left]
  have hL3 : gmul (ltMu γ 3) (gpow m (vertexWt 3)) = m := by
    simp [ltMu, vertexWt, gmul_id_left]
  have hL4 : gmul (ltMu γ 4) (gpow m (vertexWt 4)) = m2 := by
    simp [ltMu, vertexWt, hm2_def, gmul_id_left]
  have hL5 : gmul (ltMu γ 5) (gpow m (vertexWt 5)) = m2 := by
    simp [ltMu, vertexWt, hm2_def, gmul_id_left]
  have hL6 : gmul (ltMu γ 6) (gpow m (vertexWt 6)) = m2 := by
    simp [ltMu, vertexWt, hm2_def, gmul_id_left]
  have hL7 : gmul (ltMu γ 7) (gpow m (vertexWt 7)) = gmul γ (gpow m 3) := by
    simp [ltMu, vertexWt]
  rw [hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7]
  simp only [ltMu, Matrix.cons_val]
  -- Key D-scaling identities
  have hD_sc_r : ∀ (s : K) (A B : K × K × K × K) (i j : Fin 8),
      D A (gsc s B) i j = s * D A B i j := by
    intro s A B i j; simp only [D, gsc]; ring
  have hD_sc_l : ∀ (s : K) (A B : K × K × K × K) (i j : Fin 8),
      D (gsc s A) B i j = s * D A B i j := by
    intro s A B i j; simp only [D, gsc]; ring
  have hD_m_id : ∀ (i j : Fin 8), D m m i j = gdet m * D (1, 0, 0, 1) (1, 0, 0, 1) i j := by
    intro i j
    have := mob_det_gmul_left m (1, 0, 0, 1) (1, 0, 0, 1) (x i) (x j)
    simpa only [D, gmul_id_right] using this
  have hD_m2_id : ∀ (i j : Fin 8), D m2 m2 i j = gdet m ^ 2 * D (1, 0, 0, 1) (1, 0, 0, 1) i j := by
    intro i j
    have := mob_det_gmul_left m2 (1, 0, 0, 1) (1, 0, 0, 1) (x i) (x j)
    rw [hm2_def, gdet_gpow] at this
    simpa only [D, gmul_id_right] using this
  have hD_m_gm3 : ∀ (i j : Fin 8),
      D m (gmul γ (gpow m 3)) i j = l * D (1, 0, 0, 1) gm2 i j := by
    intro i j
    apply mul_left_cancel₀ hm
    rw [← hD_sc_r, hgm3, hD_sc_r]
    have := mob_det_gmul_left m (1, 0, 0, 1) gm2 (x i) (x j)
    rw [gmul_id_right] at this
    simp only [D] at this ⊢
    rw [this]; ring
  have hD_gm3_m : ∀ (i j : Fin 8),
      D (gmul γ (gpow m 3)) m i j = l * D gm2 (1, 0, 0, 1) i j := by
    intro i j
    apply mul_left_cancel₀ hm
    rw [← hD_sc_l, hgm3, hD_sc_l]
    have := mob_det_gmul_left m gm2 (1, 0, 0, 1) (x i) (x j)
    rw [gmul_id_right] at this
    simp only [D] at this ⊢
    rw [this]; ring
  have hD_m2_adj : ∀ (i j : Fin 8),
      D m2 (gadj γ) i j = D (1, 0, 0, 1) (gadj gm2) i j := by
    intro i j
    apply mul_left_cancel₀ (pow_ne_zero 2 hm)
    rw [← hD_sc_r, ← hadj_gm2]
    have := mob_det_gmul_left m2 (1, 0, 0, 1) (gadj gm2) (x i) (x j)
    rw [gmul_id_right, hm2_def, gdet_gpow] at this
    exact this
  have hD_adj_m2 : ∀ (i j : Fin 8),
      D (gadj γ) m2 i j = D (gadj gm2) (1, 0, 0, 1) i j := by
    intro i j
    apply mul_left_cancel₀ (pow_ne_zero 2 hm)
    rw [← hD_sc_l, ← hadj_gm2]
    have := mob_det_gmul_left m2 (gadj gm2) (1, 0, 0, 1) (x i) (x j)
    rw [gmul_id_right, hm2_def, gdet_gpow] at this
    exact this
  rw [hD_m_id 1 3, hD_m_gm3 2 7, hD_m2_id 5 4, hD_m2_adj 6 0,
      hD_adj_m2 0 5, hD_m2_id 4 6, hD_m_id 3 2, hD_gm3_m 7 1]
  ring

/-- **The `sBKP^γ` family is `LatticeClosed`** (characteristic zero). -/
theorem latticeClosed_sBKP [CharZero K] : LatticeClosed (SBKPFamily (K := K)) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  refine latticeClosed_of_stabilizer (fun _ h ↦ polyMA_of_sbkpFamily h)
    (fun _ h ↦ sbkpFamily_rename h) ?_
  rintro R m lam ⟨c, hc, ⟨a, b, c', d⟩, hγ, rfl⟩ hm hlam hstab
  rw [cubePull_C_mul, cubePull_sBKPγ, ← mul_assoc, ← C_mul] at hstab
  have h1 : C (gdet m ^ 2 * lam⁻¹) * sBKPγ (gconj m (a, b, c', d)) = sBKPγ (a, b, c', d) := by
    have h2 := congrArg (C (c⁻¹ * lam⁻¹) * ·) hstab
    simp only [← mul_assoc, ← C_mul] at h2
    have e1 : c⁻¹ * lam⁻¹ * c * gdet m ^ 2 = gdet m ^ 2 * lam⁻¹ := by field_simp
    have e2 : c⁻¹ * lam⁻¹ * lam * c = 1 := by field_simp
    rw [e1, e2, C_1, one_mul] at h2
    exact h2
  have hdet_conj : gdet (gconj m (a, b, c', d)) ≠ 0 := by
    rw [gdet_gconj]; exact mul_ne_zero (pow_ne_zero 2 hm) hγ
  have hκ0 : gdet m ^ 2 * lam⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hm) (inv_ne_zero hlam)
  obtain ⟨u, hu, hu1, hu2, hu3, hu4⟩ :=
    sBKPγ_inj (a := (gconj m (a, b, c', d)).1) (b := (gconj m (a, b, c', d)).2.1)
      (c := (gconj m (a, b, c', d)).2.2.1) (d := (gconj m (a, b, c', d)).2.2.2)
      hdet_conj hγ hκ0 h1
  have hcomm : gconj m (a, b, c', d) = gsc u⁻¹ (a, b, c', d) := by
    simp only [gsc]
    simp only at hu1 hu2 hu3 hu4
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact (eq_inv_mul_iff_mul_eq₀ hu).mpr hu1.symm
    · exact (eq_inv_mul_iff_mul_eq₀ hu).mpr hu2.symm
    · exact (eq_inv_mul_iff_mul_eq₀ hu).mpr hu3.symm
    · exact (eq_inv_mul_iff_mul_eq₀ hu).mpr hu4.symm
  set γ' := gmul (a, b, c', d) (gpow m 2)
  have hγ' : gdet γ' ≠ 0 := by
    rw [gdet_gmul, gdet_gpow]; exact mul_ne_zero hγ (pow_ne_zero 2 hm)
  have hsc : c * (u⁻¹ * gdet m ^ 3) ≠ 0 :=
    mul_ne_zero hc (mul_ne_zero (inv_ne_zero hu) (pow_ne_zero 3 hm))
  refine ⟨C (c * (u⁻¹ * gdet m ^ 3)) * sBKPγ γ', ⟨_, hsc, γ', hγ', rfl⟩, ?_⟩
  rw [cubePull_C_mul, cubePull_sBKPγ_gpow hm hcomm]
  rw [show C c * (C (u⁻¹ * gdet m ^ 3) * sBKPγ γ') = C (c * (u⁻¹ * gdet m ^ 3)) * sBKPγ γ' by
    rw [← mul_assoc, ← C_mul]]
  exact comOrbit_refl (polyMA_C_mul' (polyMA_sBKPγ γ') _)

/-- **Every polynomial `U0PtEquiv` to `sBKP` vanishes on `X₁ = X₃, X₄ = X₆`** (char 0). -/
theorem not_u0PtEquiv_sBKP_of_eval [CharZero K] {P : MvPolynomial (Fin 8) K}
    {x : Fin 8 → K} (h13 : x 1 = x 3) (h46 : x 4 = x 6) (hx : eval x P ≠ 0) :
    ¬ U0PtEquiv (evalP (sBKPc (0 : K))) (evalP P) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  intro h
  have hR0 : SBKPFamily (sBKPc (0 : K)) :=
    ⟨1, one_ne_zero, (1, 0, 0, 1), by simp [gdet], by rw [C_1, one_mul, sBKPγ_one]⟩
  obtain ⟨R, ⟨c, hc, γ, hγ, rfl⟩, hco⟩ :=
    comOrbitSet_of_u0PtEquiv (fun _ h ↦ polyMA_of_sbkpFamily h) latticeClosed_sBKP hR0 h
  obtain ⟨κ, hκ, e, g, hg, rfl⟩ := hco
  have hco' : ComOrbit (sBKPγ γ) (C κ * cubePull (cond e (rename (Symmetry.gen 2) (C c * sBKPγ γ))
      (C c * sBKPγ γ)) (fun _ ↦ g)) := by
    refine comOrbit_trans (polyMA_sBKPγ γ) ?_ ⟨κ, hκ, e, g, hg, rfl⟩
    exact ⟨c, hc, false, (1, 0, 0, 1), by simp [gdet], by rw [Bool.cond_false, cubePull_id (polyMA_sBKPγ γ)]⟩
  obtain ⟨c₂, -, g₂, -, he⟩ := comOrbit_sBKPγ hco'
  apply hx
  rw [he, map_mul, eval_sBKPγ_of_slice _ h13 h46, mul_zero]

/-- **No degree-`≤ 2` family member (affine, Miwa, edge) is `U0PtEquiv` to `sBKP`.** -/
theorem not_u0PtEquiv_sBKP_u0Family [CharZero K] {k : U0Kind} {R : MvPolynomial (Fin 8) K}
    (hR : U0Family k R) : ¬ U0PtEquiv (evalP (sBKPc (0 : K))) (evalP R) := by
  obtain ⟨x, h13, h46, hx⟩ := exists_slice_ne_zero_u0Family hR
  exact not_u0PtEquiv_sBKP_of_eval h13 h46 hx

/-- **No quartic binomial is `U0PtEquiv` to `sBKP`.** -/
theorem not_u0PtEquiv_sBKP_binomialPoly [CharZero K] (i : Fin 35) {κ : K} (hκ : κ ≠ 0) :
    ¬ U0PtEquiv (evalP (sBKPc (0 : K))) (evalP (binomialPoly i κ)) :=
  not_u0PtEquiv_sBKP_of_eval (x := ptZ) (by simp [ptZ]) (by simp [ptZ])
    (eval_ptZ_binomialPoly i hκ)

end SBKP

/-! ## 2. Miwa `M_{1, r}`: `LatticeClosed` and exact `r = r'` rigidity -/

section Miwa

private theorem coeff_u0MiwaPoly (r : K) (S : Finset (Fin 8)) :
    (u0MiwaPoly 1 r).coeff (Multiaffine.squarefreeExponent S) =
      (if S = {0, 7} then 1 else 0) +
      (if S = {1, 6} then r else 0) +
      (if S = {2, 5} then -r else 0) +
      (if S = {3, 4} then r else 0) := by
  have h1 : ∀ (c : K) (i j : Fin 8), i ≠ j →
      (C c * X i * X j : MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent S) =
        if S = {i, j} then c else 0 := by
    intro c i j hij
    have hp : (C c * X i * X j : MvPolynomial (Fin 8) K) =
        C c * ∏ k ∈ ({i, j} : Finset (Fin 8)), X k := by
      rw [Finset.prod_pair hij]; ring
    rw [hp, Multiaffine.prod_X_eq_monomial, C_mul_monomial, coeff_monomial, mul_one]
    by_cases h : S = {i, j}
    · subst h; simp
    · have hne : Multiaffine.squarefreeExponent {i, j} ≠ Multiaffine.squarefreeExponent S :=
        fun e ↦ h (Multiaffine.squarefreeExponent_injective e).symm
      simp [h, hne]
  simp only [u0MiwaPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub, h1 1 0 7 (by decide),
    h1 r 1 6 (by decide), h1 r 2 5 (by decide), h1 r 3 4 (by decide)]
  split_ifs <;> ring

private theorem coeff_cubePull_u0MiwaPoly_const (r a b c d : K) (T : Finset (Fin 8)) :
    (cubePull (u0MiwaPoly 1 r) (fun _ ↦ (a, b, c, d))).coeff (Multiaffine.squarefreeExponent T) =
      (∏ k, (if k ∈ ({0, 7} : Finset (Fin 8)) then (if k ∈ T then a else b)
        else (if k ∈ T then c else d))) +
      r * (∏ k, (if k ∈ ({1, 6} : Finset (Fin 8)) then (if k ∈ T then a else b)
        else (if k ∈ T then c else d))) -
      r * (∏ k, (if k ∈ ({2, 5} : Finset (Fin 8)) then (if k ∈ T then a else b)
        else (if k ∈ T then c else d))) +
      r * (∏ k, (if k ∈ ({3, 4} : Finset (Fin 8)) then (if k ∈ T then a else b)
        else (if k ∈ T then c else d))) := by
  rw [coeff_cubePull]
  simp only [coeff_u0MiwaPoly, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib,
    sum_ite_eq', mem_univ, ite_true]
  ring

/-- Four explicit coefficients of a common Möbius pullback of `M_{1, r}` that force `b = c = 0`. -/
private theorem miwa_pull_four_coeffs (r a b c d : K) :
    (cubePull (u0MiwaPoly 1 r) (fun _ ↦ (a, b, c, d))).coeff
        (Multiaffine.squarefreeExponent {1, 2, 3, 4, 5, 6}) =
      c ^ 4 * (a ^ 2 * d ^ 2 * r + b ^ 2 * c ^ 2) ∧
    (cubePull (u0MiwaPoly 1 r) (fun _ ↦ (a, b, c, d))).coeff
        (Multiaffine.squarefreeExponent {0}) =
      b * d ^ 5 * (a * d + b * c * r) ∧
    (cubePull (u0MiwaPoly 1 r) (fun _ ↦ (a, b, c, d))).coeff
        (Multiaffine.squarefreeExponent {1}) =
      b * d ^ 5 * (a * d * r + b * c) ∧
    (cubePull (u0MiwaPoly 1 r) (fun _ ↦ (a, b, c, d))).coeff
        (Multiaffine.squarefreeExponent {0, 1}) =
      a * b * c * d ^ 5 * (r + 1) := by
  simp only [coeff_cubePull_u0MiwaPoly_const, Fin.prod_univ_eight]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-- **Common Möbius pullbacks between Miwa forms are diagonal** (`CharZero K`): if
`cubePull (u0MiwaPoly 1 r) (const m) = C lam * u0MiwaPoly 1 r'` with `r ≠ 0`, `gdet m ≠ 0`,
then `m` is diagonal (`m.2.1 = 0 ∧ m.2.2.1 = 0`). -/
theorem miwa_pull_diag [CharZero K] {r r' lam : K} (hr : r ≠ 0) {m : K × K × K × K}
    (hm : gdet m ≠ 0) (h : cubePull (u0MiwaPoly 1 r) (fun _ ↦ m) = C lam * u0MiwaPoly 1 r') :
    m.2.1 = 0 ∧ m.2.2.1 = 0 := by
  obtain ⟨a, b, c, d⟩ := m
  simp only [gdet] at hm
  obtain ⟨c6, c0, c1, c01⟩ := miwa_pull_four_coeffs r a b c d
  have z6 : c ^ 4 * (a ^ 2 * d ^ 2 * r + b ^ 2 * c ^ 2) = 0 := by
    have := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent {1, 2, 3, 4, 5, 6})) h
    rw [c6, coeff_C_mul, coeff_u0MiwaPoly] at this
    simpa [show ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) ≠ {0, 7} by decide,
      show ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) ≠ {1, 6} by decide,
      show ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) ≠ {2, 5} by decide,
      show ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) ≠ {3, 4} by decide] using this
  have z0 : b * d ^ 5 * (a * d + b * c * r) = 0 := by
    have := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent {0})) h
    rw [c0, coeff_C_mul, coeff_u0MiwaPoly] at this
    simpa [show ({0} : Finset (Fin 8)) ≠ {0, 7} by decide,
      show ({0} : Finset (Fin 8)) ≠ {1, 6} by decide,
      show ({0} : Finset (Fin 8)) ≠ {2, 5} by decide,
      show ({0} : Finset (Fin 8)) ≠ {3, 4} by decide] using this
  have z1 : b * d ^ 5 * (a * d * r + b * c) = 0 := by
    have := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent {1})) h
    rw [c1, coeff_C_mul, coeff_u0MiwaPoly] at this
    simpa [show ({1} : Finset (Fin 8)) ≠ {0, 7} by decide,
      show ({1} : Finset (Fin 8)) ≠ {1, 6} by decide,
      show ({1} : Finset (Fin 8)) ≠ {2, 5} by decide,
      show ({1} : Finset (Fin 8)) ≠ {3, 4} by decide] using this
  have z01 : a * b * c * d ^ 5 * (r + 1) = 0 := by
    have := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent {0, 1})) h
    rw [c01, coeff_C_mul, coeff_u0MiwaPoly] at this
    simpa [show ({0, 1} : Finset (Fin 8)) ≠ {0, 7} by decide,
      show ({0, 1} : Finset (Fin 8)) ≠ {1, 6} by decide,
      show ({0, 1} : Finset (Fin 8)) ≠ {2, 5} by decide,
      show ({0, 1} : Finset (Fin 8)) ≠ {3, 4} by decide] using this
  have hd : d ≠ 0 := by
    rintro rfl
    have hbc : b * c ≠ 0 := fun h0 ↦ hm (by linear_combination -h0)
    have : (b * c) ^ 2 * c ^ 4 = 0 := by linear_combination z6
    have hc0 : c = 0 := by
      rcases mul_eq_zero.mp this with h1 | h2
      · exact absurd (eq_zero_of_pow_eq_zero h1) hbc
      · exact eq_zero_of_pow_eq_zero h2
    exact hbc (by rw [hc0, mul_zero])
  have hb : b = 0 := by
    by_contra hb0
    have hbd : b * d ^ 5 ≠ 0 := mul_ne_zero hb0 (pow_ne_zero 5 hd)
    have e0 : a * d + b * c * r = 0 := (mul_eq_zero.mp z0).resolve_left hbd
    have e1 : a * d * r + b * c = 0 := (mul_eq_zero.mp z1).resolve_left hbd
    have hbc_r : b * c * (r - 1) * (r + 1) = 0 := by linear_combination r * e0 - e1
    by_cases hr1 : r + 1 = 0
    · exact hm (by linear_combination e0 - b * c * hr1)
    · by_cases hrm : r - 1 = 0
      · have hac : a * c = 0 := by
          have : (b * d ^ 5 * (r + 1)) * (a * c) = 0 := by linear_combination z01
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hbd hr1)
        rcases mul_eq_zero.mp hac with rfl | rfl
        · exact hm (by linear_combination -e1)
        · exact hm (by linear_combination e0)
      · have hbc : b * c = 0 := by
          have := (mul_eq_zero.mp hbc_r).resolve_right hr1
          exact (mul_eq_zero.mp this).resolve_right hrm
        have had : a * d = 0 := by linear_combination e0 - r * hbc
        exact hm (by linear_combination had - hbc)
  subst hb
  have ha : a ≠ 0 := fun h0 ↦ hm (by rw [h0]; ring)
  have hc : c = 0 := by
    have : c ^ 4 * (a ^ 2 * d ^ 2 * r) = 0 := by linear_combination z6
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_right
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hd)) hr))
  exact ⟨rfl, hc⟩

theorem rename_gen_two_u0MiwaPoly (r : K) :
    rename (Symmetry.gen 2) (u0MiwaPoly 1 r) = u0MiwaPoly 1 r := by
  simp only [u0MiwaPoly, map_add, map_sub, map_mul, rename_C, rename_X]
  simp [Symmetry.gen, Symmetry.genFun]
  ring

theorem gpow_diag (a d : K) (k : ℕ) : gpow (a, 0, 0, d) k = (a ^ k, 0, 0, d ^ k) := by
  induction k with
  | zero => simp [gpow]
  | succ k ih =>
    rw [gpow_succ, ih]
    simp only [gmul, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩

theorem cubePull_u0MiwaPoly_gpow_diag [Infinite K] (r a d : K) :
    cubePull (u0MiwaPoly 1 r) (fun v ↦ gpow (a, 0, 0, d) (vertexWt v)) =
      C (a ^ 3 * d ^ 9) * u0MiwaPoly 1 r := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_cubePull, map_mul, eval_C]
  unfold homogC
  simp only [coeff_u0MiwaPoly, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib,
    sum_ite_eq', mem_univ, ite_true, gpow_diag]
  have hp : ∀ i j : Fin 8, i ≠ j →
      (∏ k ∈ ({i, j} : Finset (Fin 8)), (a ^ vertexWt k * x k + 0)) *
      (∏ k ∈ ({i, j} : Finset (Fin 8))ᶜ, (0 + d ^ vertexWt k)) =
      a ^ (vertexWt i + vertexWt j) * d ^ (12 - (vertexWt i + vertexWt j)) * (x i * x j) := by
    intro i j hij
    simp only [add_zero, zero_add, prod_pair hij, Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ k ∈ ({i, j} : Finset (Fin 8))ᶜ, vertexWt k = 12 - (vertexWt i + vertexWt j) := by
      have h1 := Finset.sum_add_sum_compl ({i, j} : Finset (Fin 8)) vertexWt
      rw [sum_vertexWt, sum_pair hij] at h1
      omega
    rw [hsum, pow_add]; ring
  rw [hp 0 7 (by decide), hp 1 6 (by decide), hp 2 5 (by decide), hp 3 4 (by decide)]
  simp only [u0MiwaPoly, map_add, map_sub, map_mul, eval_C, eval_X, vertexWt, Matrix.cons_val]
  ring

/-- **For every fixed `r ≠ 0`, `{ u0MiwaPoly 1 r }` is `LatticeClosed`** (char 0). -/
theorem latticeClosed_miwa [CharZero K] {r : K} (hr : r ≠ 0) :
    LatticeClosed (fun R : MvPolynomial (Fin 8) K ↦ R = u0MiwaPoly 1 r) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  refine latticeClosed_of_stabilizer
    (fun R hR ↦ hR ▸ homDeclPoly_polyMA (.miwa r))
    (fun R hR ↦ hR ▸ rename_gen_two_u0MiwaPoly r) ?_
  rintro R m lam rfl hm hlam hstab
  obtain ⟨hb, hc⟩ := miwa_pull_diag hr hm hstab
  obtain ⟨a, b, c, d⟩ := m
  simp only at hb hc; subst hb hc
  simp only [gdet, mul_zero, sub_zero] at hm
  have ha : a ≠ 0 := left_ne_zero_of_mul hm
  have hd : d ≠ 0 := right_ne_zero_of_mul hm
  refine ⟨u0MiwaPoly 1 r, rfl, a ^ 3 * d ^ 9,
    mul_ne_zero (pow_ne_zero 3 ha) (pow_ne_zero 9 hd), false, (1, 0, 0, 1), by simp [gdet], ?_⟩
  have hMA : PolyMA (u0MiwaPoly 1 r) := homDeclPoly_polyMA (.miwa r)
  rw [Bool.cond_false, cubePull_id hMA, cubePull_u0MiwaPoly_gpow_diag]

/-- **`O2-pt` rigidity of the Miwa modulus `r`**: `M_{1, r} ∼pt M_{1, r'} ↔ r = r'` (char 0). -/
theorem u0PtEquiv_u0MiwaPoly_iff [CharZero K] {r r' : K} (hr : r ≠ 0) (hr' : r' ≠ 0) :
    U0PtEquiv (evalP (u0MiwaPoly 1 r)) (evalP (u0MiwaPoly 1 r')) ↔ r = r' := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  constructor
  · intro h
    obtain ⟨R, rfl, ⟨κ, hκ, e, g, hg, he⟩⟩ :=
      comOrbitSet_of_u0PtEquiv (fun R hR ↦ hR ▸ homDeclPoly_polyMA (.miwa r))
        (latticeClosed_miwa hr) rfl h
    have hcond : cond e (rename (Symmetry.gen 2) (u0MiwaPoly 1 r)) (u0MiwaPoly 1 r) =
        u0MiwaPoly 1 r := by cases e <;> simp [rename_gen_two_u0MiwaPoly]
    rw [hcond] at he
    have hpull : cubePull (u0MiwaPoly 1 r) (fun _ ↦ g) = C κ⁻¹ * u0MiwaPoly 1 r' := by
      rw [he, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hκ, C_1, one_mul]
    obtain ⟨hb, hc⟩ := miwa_pull_diag hr hg hpull
    obtain ⟨a, b, c, d⟩ := g
    simp only at hb hc; subst hb hc
    simp only [gdet, mul_zero, sub_zero] at hg
    have hc07 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent {0, 7})) hpull
    have hc16 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent {1, 6})) hpull
    rw [coeff_cubePull_u0MiwaPoly_const, coeff_C_mul, coeff_u0MiwaPoly] at hc07 hc16
    simp only [Fin.prod_univ_eight,
      show ({0, 7} : Finset (Fin 8)) ≠ {1, 6} by decide,
      show ({0, 7} : Finset (Fin 8)) ≠ {2, 5} by decide,
      show ({0, 7} : Finset (Fin 8)) ≠ {3, 4} by decide,
      show ({1, 6} : Finset (Fin 8)) ≠ {0, 7} by decide,
      show ({1, 6} : Finset (Fin 8)) ≠ {2, 5} by decide,
      show ({1, 6} : Finset (Fin 8)) ≠ {3, 4} by decide] at hc07 hc16
    simp at hc07 hc16
    have e07 : a ^ 2 * d ^ 6 = κ⁻¹ := by linear_combination hc07
    have e16 : r * (a ^ 2 * d ^ 6) = κ⁻¹ * r' := by linear_combination hc16
    have hκi : κ⁻¹ ≠ 0 := inv_ne_zero hκ
    apply mul_left_cancel₀ hκi
    linear_combination e16 - r * e07
  · rintro rfl; exact Relation.EqvGen.refl _

end Miwa

/-! ## 3. Double/triple-root essential affine: `LatticeClosed` and exact separation -/

section EssD0

private theorem coeff_u0AffPoly_zero (s p q r c : K) :
    (u0AffPoly s p q r c).coeff (Multiaffine.squarefreeExponent ∅) = c := by
  have h1 : Multiaffine.squarefreeExponent (∅ : Finset (Fin 8)) = 0 := by
    ext v; simp [Multiaffine.squarefreeExponent_apply]
  rw [h1]
  simp only [u0AffPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_C, coeff_zero_X, ite_true]
  ring

private theorem coeff_u0AffPoly_single0 (s p q r c : K) :
    (u0AffPoly s p q r c).coeff (Multiaffine.squarefreeExponent {0}) = s := by
  have h1 : Multiaffine.squarefreeExponent ({0} : Finset (Fin 8)) = Finsupp.single 0 1 := by
    ext v; rw [Multiaffine.squarefreeExponent_apply, Finsupp.single_apply]
    by_cases hv : v = 0 <;> simp [hv, eq_comm]
  rw [h1]
  have h0 : (0 : Fin 8 →₀ ℕ) ≠ Finsupp.single 0 1 :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  have hne : ∀ k : Fin 8, k ≠ 0 → (Finsupp.single k (1 : ℕ) ≠ Finsupp.single 0 1) :=
    fun k hk h ↦ hk (Finsupp.single_left_injective one_ne_zero h)
  simp only [u0AffPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_C, coeff_X,
    h0, hne 1 (by decide), hne 2 (by decide), hne 3 (by decide), hne 4 (by decide),
    hne 5 (by decide), hne 6 (by decide), hne 7 (by decide), ite_true, ite_false]
  ring

private theorem u0AffPoly_totalDegree_le_one {s p q r : K} (hs : s ≠ 0) (hp : p ≠ 0)
    (hq : q ≠ 0) (hr : r ≠ 0) (c : K) : (u0AffPoly s p q r c).totalDegree ≤ 1 :=
  (u0Family_affine_iff.mpr ⟨s, p, q, r, c, hs, hp, hq, hr, rfl⟩).1

private theorem u0AffPoly_coeff_single_ne_zero {s p q r : K} (hs : s ≠ 0) (hp : p ≠ 0)
    (hq : q ≠ 0) (hr : r ≠ 0) (c : K) (i : Fin 8) :
    (u0AffPoly s p q r c).coeff (Finsupp.single i 1) ≠ 0 := by
  have hF : U0Family .affine (u0AffPoly s p q r c) :=
    u0Family_affine_iff.mpr ⟨s, p, q, r, c, hs, hp, hq, hr, rfl⟩
  exact hF.2.2 i

/-- **Common Möbius stabilizer of an essential affine rule is purely unipotent**:
`m = (d, b, 0, d)`. -/
theorem affEss_stabilizer_unipotent {p q r c lam : K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hσ : (1 + p) * (1 + q) * (1 + r) = 0) (hc : c ≠ 0) {m : K × K × K × K} (hm : gdet m ≠ 0)
    (hstab : cubePull (u0AffPoly 1 p q r c) (fun _ ↦ m) = C lam * u0AffPoly 1 p q r c) :
    m.2.2.1 = 0 ∧ m.1 = m.2.2.2 := by
  have htd := u0AffPoly_totalDegree_le_one one_ne_zero hp hq hr c
  have hd : (cubePull (u0AffPoly 1 p q r c) (parMu m m)).totalDegree ≤ 1 := by
    have hp' : parMu m m = fun _ ↦ m := by funext k; fin_cases k <;> rfl
    rw [hp', hstab]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact htd)
  obtain ⟨hw, -⟩ := lowerLeft_eq_zero_of_affine htd
    (u0AffPoly_coeff_single_ne_zero one_ne_zero hp hq hr c) hm hm hd
  obtain ⟨a, b, w, d⟩ := m
  simp only at hw; subst hw
  simp only [gdet, mul_zero, sub_zero] at hm
  have hd0 : d ≠ 0 := right_ne_zero_of_mul hm
  have hc0 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent ∅)) hstab
  have hc1 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent {0})) hstab
  obtain ⟨p0, p1, -, -, -, -, -⟩ := coeff_cubePull_const_u0AffPoly 1 p q r c a b 0 d
  rw [p0, coeff_C_mul, coeff_u0AffPoly_zero] at hc0
  rw [p1, coeff_C_mul, coeff_u0AffPoly_single0] at hc1
  have hlam_eq : lam = d ^ 8 := by
    have : c * (d ^ 8 - lam) = 0 := by linear_combination hc0 - b * d ^ 7 * hσ
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc)).symm
  have ha_eq : a = d := by
    have : d ^ 7 * (a - d) = 0 := by linear_combination hc1 + hlam_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 7 hd0))
  exact ⟨rfl, ha_eq⟩

theorem cubePull_u0AffPoly_gpow_tri [Infinite K] (p q r c a b d : K) (hd : d ≠ 0) :
    cubePull (u0AffPoly 1 p q r c) (fun v ↦ gpow (a, b, 0, d) (vertexWt v)) =
      C (d ^ 12) * u0AffPoly 1 ((a / d) * p) ((a / d) * q) ((a / d) * r)
        (c + (b / d) * (p + q + r + (a / d + 1) * (p * q + p * r + q * r) +
          ((a / d) ^ 2 + a / d + 1) * (p * q * r))) := by
  refine MvPolynomial.funext fun x ↦ ?_
  have hgp : ∀ k : ℕ, gpow (a, b, 0, d) k =
      gsc (d ^ k) (affPowMat (a / d) (b / d) k) := by
    intro k
    induction k with
    | zero => simp [gpow, gsc, affPowMat]
    | succ k ih =>
      rw [gpow_succ, ih, gmul_gsc_left]
      simp only [gmul, gsc, affPowMat, Prod.mk.injEq]
      refine ⟨?_, ?_, by ring, by ring⟩
      · rw [pow_succ, pow_succ, div_pow]
        field_simp [hd]
        ring
      · rw [Finset.sum_range_succ]
        field_simp [hd]
        ring
  have h1 : (fun v : Fin 8 ↦ gpow (a, b, 0, d) (vertexWt v)) =
      fun v ↦ gsc (d ^ vertexWt v) (affPowMat (a / d) (b / d) (vertexWt v)) := by
    funext v; exact hgp (vertexWt v)
  rw [h1, cubePull_gsc, Finset.prod_pow_eq_pow_sum, sum_vertexWt, map_mul, eval_C, map_mul, eval_C]
  congr 1
  have h2 := congrFun (evalP_cubePull_affPowMat (u0AffPoly 1 p q r c)
    (polyMA_u0AffPoly 1 p q r c) (a / d) (b / d)) x
  simp only [evalP] at h2
  rw [h2, latticeAct]
  change evalP (u0AffPoly 1 p q r c) _ = evalP (u0AffPoly 1 _ _ _ _) x
  rw [evalP_u0AffPoly, evalP_u0AffPoly]
  simp only [vertexWt, affPow, Matrix.cons_val, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty]
  ring

/-- The double/triple-root essential affine representative set `{ A(1,p,q,r,1), A(1,r,q,p,1) }`. -/
def EssD0Family (p q r : K) (R : MvPolynomial (Fin 8) K) : Prop :=
  R = u0AffPoly 1 p q r 1 ∨ R = u0AffPoly 1 r q p 1

/-- **Double/triple-root essential affine rules are `LatticeClosed`** (infinite `K`):
every lattice step on the common orbit acts trivially! -/
theorem latticeClosed_essD0 [Infinite K] {p q r : K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hσ : (1 + p) * (1 + q) * (1 + r) = 0) (hD : affD p q r = 0) :
    LatticeClosed (EssD0Family p q r) := by
  refine latticeClosed_of_stabilizer
    (fun R hR ↦ by rcases hR with rfl | rfl <;> exact polyMA_u0AffPoly 1 _ _ _ 1)
    (fun R hR ↦ by
      rcases hR with rfl | rfl
      · exact Or.inr (rename_gen_two_u0AffPoly 1 p q r 1)
      · exact Or.inl (rename_gen_two_u0AffPoly 1 r q p 1)) ?_
  rintro R m lam hR hm hlam hstab
  have hcase : ∀ p₁ q₁ r₁ : K, p₁ ≠ 0 → q₁ ≠ 0 → r₁ ≠ 0 →
      (1 + p₁) * (1 + q₁) * (1 + r₁) = 0 → affD p₁ q₁ r₁ = 0 →
      EssD0Family p q r (u0AffPoly 1 p₁ q₁ r₁ 1) →
      cubePull (u0AffPoly 1 p₁ q₁ r₁ 1) (fun _ ↦ m) = C lam * u0AffPoly 1 p₁ q₁ r₁ 1 →
      ∃ R', EssD0Family p q r R' ∧
        ComOrbit R' (cubePull (u0AffPoly 1 p₁ q₁ r₁ 1) (fun v ↦ gpow m (vertexWt v))) := by
    intro p₁ q₁ r₁ hp₁ hq₁ hr₁ hσ₁ hD₁ hmem hs
    obtain ⟨hw, ha⟩ := affEss_stabilizer_unipotent hp₁ hq₁ hr₁ hσ₁ one_ne_zero hm hs
    obtain ⟨a, b, w, d⟩ := m
    simp only at hw ha; subst hw; subst ha
    simp only [gdet, mul_zero, sub_zero] at hm
    have hd : a ≠ 0 := right_ne_zero_of_mul hm
    rw [cubePull_u0AffPoly_gpow_tri p₁ q₁ r₁ 1 a b a hd]
    have hdiv : a / a = 1 := div_self hd
    rw [hdiv]
    have hc : 1 + b / a * (p₁ + q₁ + r₁ + (1 + 1) * (p₁ * q₁ + p₁ * r₁ + q₁ * r₁) +
        (1 ^ 2 + 1 + 1) * (p₁ * q₁ * r₁)) = 1 := by
      have : p₁ + q₁ + r₁ + (1 + 1) * (p₁ * q₁ + p₁ * r₁ + q₁ * r₁) +
          (1 ^ 2 + 1 + 1) * (p₁ * q₁ * r₁) = affD p₁ q₁ r₁ := by unfold affD; ring
      rw [this, hD₁]; ring
    rw [one_mul, one_mul, one_mul, hc]
    exact ⟨u0AffPoly 1 p₁ q₁ r₁ 1, hmem, a ^ 12, pow_ne_zero 12 hd, false, (1, 0, 0, 1),
      by simp [gdet], by rw [Bool.cond_false, cubePull_id (polyMA_u0AffPoly 1 _ _ _ 1)]⟩
  rcases hR with rfl | rfl
  · exact hcase p q r hp hq hr hσ hD (Or.inl rfl) hstab
  · exact hcase r q p hr hq hp (by linear_combination hσ) (by unfold affD at hD ⊢; linear_combination hD)
      (Or.inr rfl) hstab

/-- **No double/triple-root essential affine rule is `O2-pt`-equivalent to any homogeneous linear
rule** (infinite `K`, `2 ≠ 0`). -/
theorem not_u0PtEquiv_essD0_homAff [Infinite K] {p q r p' q' r' : K}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hσ : (1 + p) * (1 + q) * (1 + r) = 0) (hD : affD p q r = 0) :
    ¬ U0PtEquiv (evalP (u0AffPoly 1 p q r 1)) (evalP (u0AffPoly 1 p' q' r' 0)) := by
  intro h
  obtain ⟨R, hR, hco⟩ := comOrbitSet_of_u0PtEquiv
    (fun R hR ↦ by rcases hR with rfl | rfl <;> exact polyMA_u0AffPoly 1 _ _ _ 1)
    (latticeClosed_essD0 hp hq hr hσ hD) (Or.inl rfl) h
  rcases hR with rfl | rfl
  · exact one_ne_zero ((affEss_data_of_comOrbit one_ne_zero hp hq hr one_ne_zero hσ hco).1.mp rfl)
  · exact one_ne_zero ((affEss_data_of_comOrbit one_ne_zero hr hq hp one_ne_zero
      (by linear_combination hσ) hco).1.mp rfl)

/-- **`O2-pt` separation of double/triple-root essential affine rules** (`CharZero K`):
two such rules are `O2-pt`-equivalent iff their triples agree up to reversal `p ↔ r`. -/
theorem u0PtEquiv_essD0_iff [CharZero K] {p q r p' q' r' : K}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hp' : p' ≠ 0) (hq' : q' ≠ 0) (hr' : r' ≠ 0)
    (hσ : (1 + p) * (1 + q) * (1 + r) = 0) (hD : affD p q r = 0) :
    U0PtEquiv (evalP (u0AffPoly 1 p q r 1)) (evalP (u0AffPoly 1 p' q' r' 1)) ↔
      (p' = p ∧ q' = q ∧ r' = r) ∨ (p' = r ∧ q' = q ∧ r' = p) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  constructor
  · intro h
    obtain ⟨R, hR, hco⟩ := comOrbitSet_of_u0PtEquiv
      (fun R hR ↦ by rcases hR with rfl | rfl <;> exact polyMA_u0AffPoly 1 _ _ _ 1)
      (latticeClosed_essD0 hp hq hr hσ hD) (Or.inl rfl) h
    have hco_base : ComOrbit (u0AffPoly 1 p q r 1) (u0AffPoly 1 p' q' r' 1) := by
      rcases hR with rfl | rfl
      · exact hco
      · refine comOrbit_trans (polyMA_u0AffPoly 1 p q r 1) ?_ hco
        refine ⟨1, one_ne_zero, true, (1, 0, 0, 1), by simp [gdet], ?_⟩
        rw [Bool.cond_true, rename_gen_two_u0AffPoly, cubePull_id (polyMA_u0AffPoly 1 _ _ _ 1), C_1, one_mul]
    obtain ⟨-, hqq⟩ := affEss_data_of_comOrbit one_ne_zero hp hq hr one_ne_zero hσ hco_base
    obtain ⟨κ, hκ, e, g, hg, he⟩ := hco_base
    have hpar : ParOrbit (u0AffPoly 1 p q r 1) (u0AffPoly 1 p' q' r' 1) :=
      ⟨κ, hκ, e, g, g, hg, hg, by rw [he]; congr 2; funext k; fin_cases k <;> rfl⟩
    have hneg : q' = -q → False := fun heq ↦ hq (by
      have : (2 : K) * q = 0 := by linear_combination heq - hqq
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero)
    rcases affOrbit_of_parOrbit one_ne_zero hp hq hr one_ne_zero hpar with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact absurd h1.2.1 hneg
    · exact Or.inr h1
    · exact absurd h1.2.1 hneg
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact Relation.EqvGen.refl _
    · exact ((u0DeclEquiv_u0AffPoly_of_rho one_ne_zero hr' hq' hp' one_ne_zero one_ne_zero one_ne_zero).2).toPt

/-- Helper: no polynomial in `ComOrbit R` (where `R.totalDegree ≤ 1`) can be a GA quartic binomial. -/
theorem not_comOrbit_affine_binomialPoly {R : MvPolynomial (Fin 8) K} (hd : R.totalDegree ≤ 1)
    {i : Fin 35} (hi : i ∈ agreeingIndices) {κ : K} (hκ : κ ≠ 0) :
    ¬ ComOrbit R (binomialPoly i κ) := by
  rintro ⟨c, hc, e, A, hA, heq⟩
  set R' := cond e (rename (Symmetry.gen 2) R) R
  have hd' : R'.totalDegree ≤ 1 := by
    cases e
    · exact hd
    · exact (totalDegree_rename_le _ _).trans hd
  have hev : ∀ x, eval x (binomialPoly i κ) = c * eval x (cubePull R' (fun _ ↦ A)) := fun x ↦ by
    rw [heq, map_mul, eval_C]
  by_cases hAw : A.2.2.1 ≠ 0
  · obtain ⟨k, l, m, ht⟩ := exists_triple evenSlots (Or.inl rfl) hi
    have := eval_triplePt_ne_zero ht hκ (-A.2.2.2 / A.2.2.1)
    rw [hev, eval_cubePull_eq_zero_of_two_poles hd' _ _ ht.1, mul_zero] at this
    · exact this rfl
    · simp [triplePt, ht.2.1.symm]; field_simp; ring
    · simp [triplePt, ht.2.2.1.symm]; field_simp; ring
  push Not at hAw
  obtain ⟨b, d, hb, hb7, hd''⟩ := exists_aux hi
  have h7 : (7 : Fin 8) ∈ support i := (support_complement i).2.1
  have hc' := (support_complement i).2.2
  set S := support i
  let x : Fin 8 → K := fun j ↦ if j ∈ S ∧ j ≠ 7 then 1 else 0
  let y : Fin 8 → K := fun j ↦ if j = 7 then 1 else 0
  have aff := affine_eval_cubePull hd' (fun _ ↦ A) (fun _ ↦ hAw) x y
  rw [← mul_right_inj' hc, mul_add, mul_add, ← hev, ← hev, ← hev, ← hev] at aff
  have hdS : d ∉ S := by rw [hc'] at hd''; simpa using hd''
  have e1 : eval (x + y) (binomialPoly i κ) = 1 := by
    simp only [binomialPoly, map_sub, map_mul, eval_C, map_prod, eval_X]
    rw [prod_eq_one fun j hj ↦ ?_, prod_eq_zero hd'' ?_]
    · ring
    · simp [x, y, hdS]; intro h; exact hdS (h ▸ h7)
    · by_cases h : j = 7 <;> simp [x, y, h]; exact hj
  have e0 : ∀ v : Fin 8 → K, v d = 0 → (∃ j ∈ S, v j = 0) →
      eval v (binomialPoly i κ) = 0 := fun v hvd ⟨j, hj, hvj⟩ ↦ by
    simp only [binomialPoly, map_sub, map_mul, eval_C, map_prod, eval_X]
    rw [prod_eq_zero hj hvj, prod_eq_zero hd'' hvd]; ring
  rw [e1, e0 x (by simp [x, hdS]) ⟨7, h7, by simp [x]⟩,
    e0 y (by simp [y]; intro h; exact hdS (h ▸ h7)) ⟨b, hb, by simp [y, hb7]⟩,
    e0 0 rfl ⟨7, h7, rfl⟩] at aff
  norm_num at aff

/-- **No double/triple-root essential affine rule is `O2-pt`-equivalent to a GA binomial.** -/
theorem not_u0PtEquiv_essD0_binomialPoly [Infinite K] {p q r : K}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hσ : (1 + p) * (1 + q) * (1 + r) = 0) (hD : affD p q r = 0)
    {i : Fin 35} (hi : i ∈ agreeingIndices) {κ : K} (hκ : κ ≠ 0) :
    ¬ U0PtEquiv (evalP (u0AffPoly 1 p q r 1)) (evalP (binomialPoly i κ)) := by
  intro h
  obtain ⟨R, hR, hco⟩ := comOrbitSet_of_u0PtEquiv
    (fun R hR ↦ by rcases hR with rfl | rfl <;> exact polyMA_u0AffPoly 1 _ _ _ 1)
    (latticeClosed_essD0 hp hq hr hσ hD) (Or.inl rfl) h
  have hd : R.totalDegree ≤ 1 := by
    rcases hR with rfl | rfl
    · exact u0AffPoly_totalDegree_le_one one_ne_zero hp hq hr 1
    · exact u0AffPoly_totalDegree_le_one one_ne_zero hr hq hp 1
  exact not_comOrbit_affine_binomialPoly hd hi hκ hco

end EssD0

/-! ## 4. Homogeneous rank-one linear `A(1, p, q, r, 0)`: `LatticeClosed` and exact separation -/

section HomAff

/-- Projective orbit of `(p, q, r)` up to nonzero scaling and reversal `p ↔ r`. -/
def HomAffPtRel (p q r p' q' r' : K) : Prop :=
  ∃ μ : K, μ ≠ 0 ∧ ((p' = μ * p ∧ q' = μ * q ∧ r' = μ * r) ∨ (p' = μ * r ∧ q' = μ * q ∧ r' = μ * p))

/-- The `LatticeClosed` representative family of a homogeneous rank-one linear rule `A(1,p,q,r,0)`:
all projective rescalings (up to reversal `p ↔ r`) with `c = 0`, together with their simple-root
essential affine translations (`(1+P)(1+Q)(1+S) = 0 ∧ affD P Q S ≠ 0`). -/
def HomAffFamily (p q r : K) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ P Q S c : K, HomAffPtRel p q r P Q S ∧
    (c = 0 ∨ ((1 + P) * (1 + Q) * (1 + S) = 0 ∧ affD P Q S ≠ 0)) ∧
    R = u0AffPoly 1 P Q S c

theorem homAffPtRel_refl (p q r : K) : HomAffPtRel p q r p q r :=
  ⟨1, one_ne_zero, Or.inl ⟨by ring, by ring, by ring⟩⟩

theorem homAffPtRel_scale {p q r P Q S lam : K} (h : HomAffPtRel p q r P Q S) (hlam : lam ≠ 0) :
    HomAffPtRel p q r (lam * P) (lam * Q) (lam * S) := by
  obtain ⟨μ, hμ, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h
  · exact ⟨lam * μ, mul_ne_zero hlam hμ, Or.inl ⟨by ring, by ring, by ring⟩⟩
  · exact ⟨lam * μ, mul_ne_zero hlam hμ, Or.inr ⟨by ring, by ring, by ring⟩⟩

theorem homAffPtRel_rev {p q r P Q S : K} (h : HomAffPtRel p q r P Q S) :
    HomAffPtRel p q r S Q P := by
  obtain ⟨μ, hμ, h1 | h1⟩ := h
  · exact ⟨μ, hμ, Or.inr ⟨h1.2.2, h1.2.1, h1.1⟩⟩
  · exact ⟨μ, hμ, Or.inl ⟨h1.2.2, h1.2.1, h1.1⟩⟩

theorem homAffPtRel_ne_zero {p q r P Q S : K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (h : HomAffPtRel p q r P Q S) : P ≠ 0 ∧ Q ≠ 0 ∧ S ≠ 0 := by
  obtain ⟨μ, hμ, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h
  · exact ⟨mul_ne_zero hμ hp, mul_ne_zero hμ hq, mul_ne_zero hμ hr⟩
  · exact ⟨mul_ne_zero hμ hr, mul_ne_zero hμ hq, mul_ne_zero hμ hp⟩

/-- **The projective linear family `HomAffFamily p q r` is `LatticeClosed`** (infinite `K`). -/
theorem latticeClosed_homAff [Infinite K] {p q r : K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    LatticeClosed (HomAffFamily p q r) := by
  refine latticeClosed_of_stabilizer
    (fun R ⟨P, Q, S, c, _, _, hR⟩ ↦ hR ▸ polyMA_u0AffPoly 1 P Q S c)
    (fun R ⟨P, Q, S, c, hrel, hc, hR⟩ ↦ by
      refine ⟨S, Q, P, c, homAffPtRel_rev hrel, ?_, by rw [hR, rename_gen_two_u0AffPoly]⟩
      rcases hc with rfl | ⟨hσ, hD⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨by linear_combination hσ, fun h0 ↦ hD (by unfold affD at h0 ⊢; linear_combination h0)⟩) ?_
  rintro R m lam ⟨P, Q, S, c, hrel, hc_cond, rfl⟩ hm hlam hstab
  obtain ⟨hP, hQ, hS⟩ := homAffPtRel_ne_zero hp hq hr hrel
  have htd := u0AffPoly_totalDegree_le_one one_ne_zero hP hQ hS c
  have hd_pull : (cubePull (u0AffPoly 1 P Q S c) (parMu m m)).totalDegree ≤ 1 := by
    have hp' : parMu m m = fun _ ↦ m := by funext k; fin_cases k <;> rfl
    rw [hp', hstab]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact htd)
  obtain ⟨hw, -⟩ := lowerLeft_eq_zero_of_affine htd
    (u0AffPoly_coeff_single_ne_zero one_ne_zero hP hQ hS c) hm hm hd_pull
  obtain ⟨a, b, w, d⟩ := m
  simp only at hw; subst hw
  simp only [gdet, mul_zero, sub_zero] at hm
  have ha : a ≠ 0 := left_ne_zero_of_mul hm
  have hd0 : d ≠ 0 := right_ne_zero_of_mul hm
  set l := a / d with hl_def
  set t := b / d with ht_def
  have hl0 : l ≠ 0 := div_ne_zero ha hd0
  rw [cubePull_u0AffPoly_gpow_tri P Q S c a b d hd0]
  rw [← hl_def, ← ht_def]
  set c' := c + t * (P + Q + S + (l + 1) * (P * Q + P * S + Q * S) +
    (l ^ 2 + l + 1) * (P * Q * S)) with hc'_def
  by_cases hc0 : c = 0
  · subst hc0
    by_cases hσ : (1 + P) * (1 + Q) * (1 + S) = 0
    · by_cases hl1 : l = 1
      · have hc'_eq : c' = t * affD P Q S := by
          simp only [c', hl1, affD]; ring
        rw [hl1, one_mul, one_mul, one_mul, hc'_eq]
        by_cases hD0 : affD P Q S = 0
        · rw [hD0, mul_zero]
          exact ⟨u0AffPoly 1 P Q S 0, ⟨P, Q, S, 0, hrel, Or.inl rfl, rfl⟩,
            d ^ 12, pow_ne_zero 12 hd0, false, (1, 0, 0, 1), by simp [gdet],
            by rw [Bool.cond_false, cubePull_id (polyMA_u0AffPoly 1 _ _ _ 0)]⟩
        · exact ⟨u0AffPoly 1 P Q S (t * affD P Q S),
            ⟨P, Q, S, t * affD P Q S, hrel, Or.inr ⟨hσ, hD0⟩, rfl⟩,
            d ^ 12, pow_ne_zero 12 hd0, false, (1, 0, 0, 1), by simp [gdet],
            by rw [Bool.cond_false, cubePull_id (polyMA_u0AffPoly 1 _ _ _ _)]⟩
      · have hl1' : l - 1 ≠ 0 := sub_ne_zero.mpr hl1
        have hkey : (l - 1) * c' = t * ((1 + l * P) * (1 + l * Q) * (1 + l * S)) := by
          simp only [c']
          linear_combination -t * hσ
        by_cases hσ' : (1 + l * P) * (1 + l * Q) * (1 + l * S) = 0
        · have hc'0 : c' = 0 := by
            rw [hσ', mul_zero] at hkey
            exact (mul_eq_zero.mp hkey).resolve_left hl1'
          rw [hc'0]
          exact ⟨u0AffPoly 1 (l * P) (l * Q) (l * S) 0,
            ⟨l * P, l * Q, l * S, 0, homAffPtRel_scale hrel hl0, Or.inl rfl, rfl⟩,
            d ^ 12, pow_ne_zero 12 hd0, false, (1, 0, 0, 1), by simp [gdet],
            by rw [Bool.cond_false, cubePull_id (polyMA_u0AffPoly 1 _ _ _ 0)]⟩
        · set τ := c' / ((1 + l * P) * (1 + l * Q) * (1 + l * S))
          have htr : u0Transl τ (u0AffPoly 1 (l * P) (l * Q) (l * S) 0) =
              u0AffPoly 1 (l * P) (l * Q) (l * S) c' := by
            rw [u0Transl_u0AffPoly]
            congr 1
            have hmul : 0 + τ * 1 * (1 + l * P) * (1 + l * Q) * (1 + l * S) =
                τ * ((1 + l * P) * (1 + l * Q) * (1 + l * S)) := by ring
            rw [hmul, div_mul_cancel₀ _ hσ']
          refine ⟨u0AffPoly 1 (l * P) (l * Q) (l * S) 0,
            ⟨l * P, l * Q, l * S, 0, homAffPtRel_scale hrel hl0, Or.inl rfl, rfl⟩,
            d ^ 12, pow_ne_zero 12 hd0, false, (1, τ, 0, 1), by simp [gdet], ?_⟩
          rw [Bool.cond_false, ← u0Transl_eq_cubePull (polyMA_u0AffPoly 1 _ _ _ 0), htr]
    · have hc_eq := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent ∅)) hstab
      obtain ⟨p0, -, -, -, -, -, -⟩ := coeff_cubePull_const_u0AffPoly 1 P Q S 0 a b 0 d
      rw [p0, coeff_C_mul, coeff_u0AffPoly_zero] at hc_eq
      have hb0 : b = 0 := by
        have : ((1 + P) * (1 + Q) * (1 + S) * d ^ 7) * b = 0 := by linear_combination hc_eq
        exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hσ (pow_ne_zero 7 hd0))
      have ht0 : t = 0 := by simp [ht_def, hb0]
      have hc'0 : c' = 0 := by simp [hc'_def, ht0]
      rw [hc'0]
      exact ⟨u0AffPoly 1 (l * P) (l * Q) (l * S) 0,
        ⟨l * P, l * Q, l * S, 0, homAffPtRel_scale hrel hl0, Or.inl rfl, rfl⟩,
        d ^ 12, pow_ne_zero 12 hd0, false, (1, 0, 0, 1), by simp [gdet],
        by rw [Bool.cond_false, cubePull_id (polyMA_u0AffPoly 1 _ _ _ 0)]⟩
  · obtain ⟨hσ, hD⟩ := hc_cond.resolve_left hc0
    obtain ⟨-, had⟩ := affEss_stabilizer_unipotent hP hQ hS hσ hc0 (by simpa [gdet] using hm) hstab
    simp only at had
    have hl1 : l = 1 := by rw [hl_def, had, div_self hd0]
    rw [hl1, one_mul, one_mul, one_mul]
    exact ⟨u0AffPoly 1 P Q S c',
      ⟨P, Q, S, c', hrel, Or.inr ⟨hσ, hD⟩, rfl⟩,
      d ^ 12, pow_ne_zero 12 hd0, false, (1, 0, 0, 1), by simp [gdet],
      by rw [Bool.cond_false, cubePull_id (polyMA_u0AffPoly 1 _ _ _ _)]⟩

/-- **`O2-pt` separation of homogeneous rank-one linear rules** (`CharZero K`):
`A(1, p, q, r, 0) ∼pt A(1, p', q', r', 0)` iff `(p', q', r')` is a nonzero scalar multiple of
`(p, q, r)` or `(r, q, p)`. -/
theorem u0PtEquiv_homAff_iff [CharZero K] {p q r p' q' r' : K}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hp' : p' ≠ 0) (hq' : q' ≠ 0) (hr' : r' ≠ 0) :
    U0PtEquiv (evalP (u0AffPoly 1 p q r 0)) (evalP (u0AffPoly 1 p' q' r' 0)) ↔
      HomAffPtRel p q r p' q' r' := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  constructor
  · intro h
    obtain ⟨R, ⟨P, Q, S, c, hrel, -, rfl⟩, hco⟩ := comOrbitSet_of_u0PtEquiv
      (fun R ⟨P, Q, S, c, _, _, hR⟩ ↦ hR ▸ polyMA_u0AffPoly 1 P Q S c)
      (latticeClosed_homAff hp hq hr) ⟨p, q, r, 0, homAffPtRel_refl p q r, Or.inl rfl, rfl⟩ h
    obtain ⟨hP, hQ, hS⟩ := homAffPtRel_ne_zero hp hq hr hrel
    obtain ⟨κ, hκ, e, g, hg, he⟩ := hco
    have hpar : ParOrbit (u0AffPoly 1 P Q S c) (u0AffPoly 1 p' q' r' 0) :=
      ⟨κ, hκ, e, g, g, hg, hg, by rw [he]; congr 2; funext k; fin_cases k <;> rfl⟩
    rcases affOrbit_of_parOrbit one_ne_zero hP hQ hS one_ne_zero hpar with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hrel
    · have := homAffPtRel_scale hrel (neg_ne_zero.mpr (one_ne_zero (α := K)))
      simpa using this
    · exact homAffPtRel_rev hrel
    · have := homAffPtRel_scale (homAffPtRel_rev hrel) (neg_ne_zero.mpr (one_ne_zero (α := K)))
      simpa using this
  · rintro ⟨μ, hμ, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · exact u0PtEquiv_u0AffPoly_torus 1 p q r hμ
    · refine Relation.EqvGen.trans _ _ _ (u0PtEquiv_u0AffPoly_torus 1 p q r hμ) ?_
      exact (u0DeclEquiv_u0AffPoly_of_params one_ne_zero (mul_ne_zero hμ hp) (mul_ne_zero hμ hq)
        (mul_ne_zero hμ hr) one_ne_zero (mul_ne_zero hμ hr) (mul_ne_zero hμ hq)
        (mul_ne_zero hμ hp) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
        (Or.inl rfl) (Or.inl rfl)).toPt

/-- **No homogeneous rank-one linear rule is `O2-pt`-equivalent to a GA quartic binomial.** -/
theorem not_u0PtEquiv_homAff_binomialPoly [Infinite K] {p q r : K}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    {i : Fin 35} (hi : i ∈ agreeingIndices) {κ : K} (hκ : κ ≠ 0) :
    ¬ U0PtEquiv (evalP (u0AffPoly 1 p q r 0)) (evalP (binomialPoly i κ)) := by
  intro h
  obtain ⟨R, ⟨P, Q, S, c, hrel, -, rfl⟩, hco⟩ := comOrbitSet_of_u0PtEquiv
    (fun R ⟨P, Q, S, c, _, _, hR⟩ ↦ hR ▸ polyMA_u0AffPoly 1 P Q S c)
    (latticeClosed_homAff hp hq hr) ⟨p, q, r, 0, homAffPtRel_refl p q r, Or.inl rfl, rfl⟩ h
  obtain ⟨hP, hQ, hS⟩ := homAffPtRel_ne_zero hp hq hr hrel
  exact not_comOrbit_affine_binomialPoly (u0AffPoly_totalDegree_le_one one_ne_zero hP hQ hS c) hi hκ hco

end HomAff

end

end IntegrableSystems.CubeType.O2Pt
