module

public import IntegrableSystems.Classification.CubeTypeO2ResidualRRegSetup

/-!
# Proposition 84.3 and Lemma 92.1: first-order patterns of the split class

Paper: `docs/conjectures/o2-jet-tower.md` §84 (Proposition 84.3) and §92 (Lemma 92.1).

Given `PolyMA R`, `GenericAgree (evalP R)`, `SplitLevel R`, and `D : SplitDatum R` (from
`LevelDatumReg R`), the generic lower and upper level jets satisfy `PairJetOne` with `g₀ = h₀ = 0`
and `Z_Λ ⊆ Z_Σ`, which forces one of seven patterns:
* Face type `(F)`: `IsFaceP` (`{1,4,5}`), `IsFaceQ` (`{2,4,6}`), `IsFaceR` (`{3,5,6}`);
* Edge type `(E)`: `IsEdge4`, `IsEdge5`, `IsEdge6`, in each of which `φ` is independent of `a₁`
  (Lemma 92.1: `gLoPoly 1 + gLoPoly 2 + gLoPoly 3 = 0`);
* Upper vertex `(V)`: `IsVertex`, in which all `gUpPoly v = 0` and `φ ≡ y*` is constant
  (`D.δ = C (-y*) * D.γ`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualRReg

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2PairTower
open IntegrableSystems.CubeType.O2Thm12FirstJet
open IntegrableSystems.CubeType.O2ConjS1

noncomputable section

variable {K : Type*} [Field K]

/-! ## Univariate Wronskian lemma (`CharZero K`) -/

private theorem eq_C_of_derivative_eq_zero [CharZero K] {p : Polynomial K}
    (hp : Polynomial.derivative p = 0) : p = Polynomial.C (p.coeff 0) := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [Polynomial.coeff_C_succ]
    have h := congrArg (fun q => q.coeff m) hp
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (by exact_mod_cast Nat.succ_ne_zero m)

/-- If `g ≠ 0` and `g * d' = d * g'` in `K[X]` (`CharZero K`), then `d = C c * g`. -/
theorem poly_eq_C_mul_of_wronskian [CharZero K] {g d : Polynomial K} (hg : g ≠ 0)
    (hw : g * Polynomial.derivative d = d * Polynomial.derivative g) :
    ∃ c : K, d = Polynomial.C c * g := by
  classical
  have hdvd1 := EuclideanDomain.gcd_dvd_left g d
  have hdvd2 := EuclideanDomain.gcd_dvd_right g d
  have hbez := EuclideanDomain.gcd_eq_gcd_ab g d
  generalize EuclideanDomain.gcd g d = h at hdvd1 hdvd2 hbez
  have hh : h ≠ 0 := fun h0 => hg (by rw [h0, zero_dvd_iff] at hdvd1; exact hdvd1)
  obtain ⟨v, hv⟩ := hdvd1
  obtain ⟨u, hu⟩ := hdvd2
  have hv0 : v ≠ 0 := fun h0 => hg (by rw [hv, h0, mul_zero])
  have hcop : IsCoprime v u := by
    refine ⟨EuclideanDomain.gcdA g d, EuclideanDomain.gcdB g d, ?_⟩
    have h1 : h * (EuclideanDomain.gcdA g d * v + EuclideanDomain.gcdB g d * u) = h * 1 := by
      calc h * (EuclideanDomain.gcdA g d * v + EuclideanDomain.gcdB g d * u)
          = (h * v) * EuclideanDomain.gcdA g d + (h * u) * EuclideanDomain.gcdB g d := by ring
        _ = g * EuclideanDomain.gcdA g d + d * EuclideanDomain.gcdB g d := by rw [← hv, ← hu]
        _ = h := hbez.symm
        _ = h * 1 := (mul_one h).symm
    exact mul_left_cancel₀ hh h1
  have hvu : v * Polynomial.derivative u = u * Polynomial.derivative v := by
    have hmul : h ^ 2 * (v * Polynomial.derivative u - u * Polynomial.derivative v) = 0 := by
      have hdg : Polynomial.derivative g = Polynomial.derivative h * v + h * Polynomial.derivative v := by
        rw [hv, Polynomial.derivative_mul]
      have hdd : Polynomial.derivative d = Polynomial.derivative h * u + h * Polynomial.derivative u := by
        rw [hu, Polynomial.derivative_mul]
      rw [hdg, hdd, hv, hu] at hw
      linear_combination hw
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hh))
  have hdvd : v ∣ Polynomial.derivative v :=
    hcop.dvd_of_dvd_mul_left ⟨Polynomial.derivative u, hvu.symm⟩
  have hdv0 : Polynomial.derivative v = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    have hlt := Polynomial.natDegree_derivative_lt (p := v) (fun h0 =>
      hne (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]))
    omega
  have hvC : v = Polynomial.C (v.coeff 0) := eq_C_of_derivative_eq_zero hdv0
  have hdu0 : Polynomial.derivative u = 0 := by
    rw [hdv0, mul_zero] at hvu
    exact (mul_eq_zero.mp hvu).resolve_left hv0
  have huC : u = Polynomial.C (u.coeff 0) := eq_C_of_derivative_eq_zero hdu0
  have hv0' : v.coeff 0 ≠ 0 := fun h0 => hv0 (by rw [hvC, h0, map_zero])
  refine ⟨u.coeff 0 / v.coeff 0, ?_⟩
  have hmulC : Polynomial.C (u.coeff 0 / v.coeff 0) * Polynomial.C (v.coeff 0) =
      Polynomial.C (u.coeff 0) := by
    rw [← map_mul, div_mul_cancel₀ _ hv0']
  calc d = h * u := hu
    _ = h * Polynomial.C (u.coeff 0) := congrArg (h * ·) huC
    _ = h * (Polynomial.C (u.coeff 0 / v.coeff 0) * Polynomial.C (v.coeff 0)) := by rw [hmulC]
    _ = Polynomial.C (u.coeff 0 / v.coeff 0) * (h * Polynomial.C (v.coeff 0)) := by ring
    _ = Polynomial.C (u.coeff 0 / v.coeff 0) * (h * v) := by
          exact congrArg (Polynomial.C (u.coeff 0 / v.coeff 0) * ·) (congrArg (h * ·) hvC.symm)
    _ = Polynomial.C (u.coeff 0 / v.coeff 0) * g := by rw [← hv]

/-- Evaluating a `Fin 4` polynomial along the `X 1` line at fixed `a₂` (with `X 0 = X 3 = 0`). -/
def slice1 (a₂ : K) : MvPolynomial (Fin 4) K →ₐ[K] Polynomial K :=
  aeval (![0, Polynomial.X, Polynomial.C a₂, 0] : Fin 4 → Polynomial K)

/-- Evaluating a `Fin 4` polynomial along the `X 2` line at fixed `a₁` (with `X 0 = X 3 = 0`). -/
def slice2 (a₁ : K) : MvPolynomial (Fin 4) K →ₐ[K] Polynomial K :=
  aeval (![0, Polynomial.C a₁, Polynomial.X, 0] : Fin 4 → Polynomial K)

theorem eval_slice1 (a₁ a₂ : K) (p : MvPolynomial (Fin 4) K) :
    (slice1 a₂ p).eval a₁ = eval ![0, a₁, a₂, 0] p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [slice1]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul, eval_X]
    congr 1; fin_cases i <;> simp [slice1]

theorem eval_slice2 (a₁ a₂ : K) (p : MvPolynomial (Fin 4) K) :
    (slice2 a₁ p).eval a₂ = eval ![0, a₁, a₂, 0] p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [slice2]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul, eval_X]
    congr 1; fin_cases i <;> simp [slice2]

theorem derivative_slice1 (a₂ : K) (p : MvPolynomial (Fin 4) K) :
    Polynomial.derivative (slice1 a₂ p) = slice1 a₂ (pderiv 1 p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [slice1]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, pderiv_mul, map_add, map_mul, map_mul, pderiv_X]
    fin_cases i <;> simp [slice1, Pi.single_apply]

theorem derivative_slice2 (a₁ : K) (p : MvPolynomial (Fin 4) K) :
    Polynomial.derivative (slice2 a₁ p) = slice2 a₁ (pderiv 2 p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [slice2]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, pderiv_mul, map_add, map_mul, map_mul, pderiv_X]
    fin_cases i <;> simp [slice2, Pi.single_apply]

/-- **Non-constant rational function takes infinitely many values**: if `g, d ∈ K[X]` with `g ≠ 0`
and `g * d' ≠ d * g'`, and a nonzero polynomial `q ∈ K[X]` satisfies `q(-d(t)/g(t)) = 0` for all
`t` outside the roots of a nonzero polynomial `h`, then `q = 0`. -/
theorem poly_eq_zero_of_eval_rat [CharZero K] {g d h q : Polynomial K} (hg : g ≠ 0) (hh : h ≠ 0)
    (hw : g * Polynomial.derivative d ≠ d * Polynomial.derivative g)
    (heval : ∀ t : K, g.eval t ≠ 0 → h.eval t ≠ 0 → q.eval (-d.eval t / g.eval t) = 0) :
    q = 0 := by
  classical
  by_contra hq
  have hprod : (g * h) * (∏ r ∈ q.roots.toFinset, (d + Polynomial.C r * g)) = 0 := by
    refine Polynomial.funext fun t => ?_
    rw [Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_mul]
    by_cases hgt : g.eval t = 0
    · simp [hgt]
    by_cases hht : h.eval t = 0
    · simp [hht]
    have hr : -d.eval t / g.eval t ∈ q.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot]
      exact heval t hgt hht
    have hfac : (d + Polynomial.C (-d.eval t / g.eval t) * g).eval t = 0 := by
      simp [div_mul_cancel₀ _ hgt]
    have hpe : (∏ r ∈ q.roots.toFinset, (d + Polynomial.C r * g)).eval t =
        ∏ r ∈ q.roots.toFinset, (d + Polynomial.C r * g).eval t :=
      map_prod (Polynomial.evalRingHom t) _ _
    rw [hpe, Finset.prod_eq_zero hr hfac, mul_zero]
  have hprod0 : ∏ r ∈ q.roots.toFinset, (d + Polynomial.C r * g) = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hg hh)
  obtain ⟨r, -, hr0⟩ := Finset.prod_eq_zero_iff.mp hprod0
  have hd : d = Polynomial.C (-r) * g := by
    have : d = -(Polynomial.C r * g) := eq_neg_of_add_eq_zero_left hr0
    rw [this, map_neg]; ring
  apply hw
  rw [hd, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
  ring

/-! ## Level-1 and Level-2 Wronskians of `(γ, δ)` -/

/-- The `a₁`-Wronskian `γ · ∂₁δ − δ · ∂₁γ` (free of `X 0, X 3`). -/
def wronsk1 (γ δ : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  γ * pderiv 1 δ - δ * pderiv 1 γ

/-- The `a₂`-Wronskian `γ · ∂₂δ − δ · ∂₂γ` (free of `X 0, X 3`). -/
def wronsk2 (γ δ : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  γ * pderiv 2 δ - δ * pderiv 2 γ

theorem sum_lvGrad_one (R : MvPolynomial (Fin 8) K) :
    lvGradA R 1 + lvGradA R 2 + lvGradA R 3 = pderiv 1 (levelPivot R) ∧
    lvGradB R 1 + lvGradB R 2 + lvGradB R 3 = pderiv 1 (levelConst R) := by
  have h1 : pderiv 1 (levelPoly R) =
      rename levelMap (pderiv 1 R) + rename levelMap (pderiv 2 R) +
        rename levelMap (pderiv 3 R) := by
    rw [levelPoly, pderiv_rename_sum, Fin.sum_univ_eight]
    simp [levelMap]
  have hA : lvGradA R 1 + lvGradA R 2 + lvGradA R 3 = pderiv 1 (levelPivot R) := by
    unfold lvGradA levelPivot
    rw [IntegrableSystems.CubeType.ParityPencil.pderiv_comm 1 3, h1, map_add, map_add]
    rfl
  refine ⟨hA, ?_⟩
  unfold lvGradB
  have hL := levelPoly_eq R
  have hd : pderiv 1 (levelPoly R) = X 3 * pderiv 1 (levelPivot R) + pderiv 1 (levelConst R) := by
    conv_lhs => rw [hL]
    rw [map_add, pderiv_mul, pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 1)]; ring
  change rename levelMap (pderiv 1 R) - X 3 * lvGradA R 1 +
    (rename levelMap (pderiv 2 R) - X 3 * lvGradA R 2) +
    (rename levelMap (pderiv 3 R) - X 3 * lvGradA R 3) = pderiv 1 (levelConst R)
  linear_combination -h1 + hd - X 3 * hA

theorem sum_lvGrad_two (R : MvPolynomial (Fin 8) K) :
    lvGradA R 4 + lvGradA R 5 + lvGradA R 6 = pderiv 2 (levelPivot R) ∧
    lvGradB R 4 + lvGradB R 5 + lvGradB R 6 = pderiv 2 (levelConst R) := by
  have h2 : pderiv 2 (levelPoly R) =
      rename levelMap (pderiv 4 R) + rename levelMap (pderiv 5 R) +
        rename levelMap (pderiv 6 R) := by
    rw [levelPoly, pderiv_rename_sum, Fin.sum_univ_eight]
    simp [levelMap]
  have hA : lvGradA R 4 + lvGradA R 5 + lvGradA R 6 = pderiv 2 (levelPivot R) := by
    unfold lvGradA levelPivot
    rw [IntegrableSystems.CubeType.ParityPencil.pderiv_comm 2 3, h2, map_add, map_add]
    rfl
  refine ⟨hA, ?_⟩
  unfold lvGradB
  have hL := levelPoly_eq R
  have hd : pderiv 2 (levelPoly R) = X 3 * pderiv 2 (levelPivot R) + pderiv 2 (levelConst R) := by
    conv_lhs => rw [hL]
    rw [map_add, pderiv_mul, pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 2)]; ring
  change rename levelMap (pderiv 4 R) - X 3 * lvGradA R 4 +
    (rename levelMap (pderiv 5 R) - X 3 * lvGradA R 5) +
    (rename levelMap (pderiv 6 R) - X 3 * lvGradA R 6) = pderiv 2 (levelConst R)
  linear_combination -h2 + hd - X 3 * hA

theorem levelPivot_mul_wronsk1 {R : MvPolynomial (Fin 8) K} (D : SplitDatum R) :
    levelPivot R * wronsk1 D.γ D.δ =
      D.γ * (gLoPoly R D.γ D.δ 1 + gLoPoly R D.γ D.δ 2 + gLoPoly R D.γ D.δ 3) := by
  obtain ⟨hA, hB⟩ := sum_lvGrad_one R
  have hdiff := congrArg (pderiv 1) D.hγδ
  simp only [pderiv_mul] at hdiff
  unfold wronsk1 gLoPoly
  linear_combination -D.γ * hdiff + pderiv 1 D.γ * D.hγδ - D.γ * D.γ * hB + D.γ * D.δ * hA

theorem levelPivot_mul_wronsk2 {R : MvPolynomial (Fin 8) K} (D : SplitDatum R) :
    levelPivot R * wronsk2 D.γ D.δ =
      D.γ * (gLoPoly R D.γ D.δ 4 + gLoPoly R D.γ D.δ 5 + gLoPoly R D.γ D.δ 6) := by
  obtain ⟨hA, hB⟩ := sum_lvGrad_two R
  have hdiff := congrArg (pderiv 2) D.hγδ
  simp only [pderiv_mul] at hdiff
  unfold wronsk2 gLoPoly
  linear_combination -D.γ * hdiff + pderiv 2 D.γ * D.hγδ - D.γ * D.γ * hB + D.γ * D.δ * hA

/-- If `gUpPoly 1 = gUpPoly 2 = gUpPoly 3 = 0`, then `wronsk1 D.γ D.δ = 0` (Lemma 92.1, and first
half of (V) in Proposition 84.3). -/
theorem wronsk1_eq_zero_of_gUpPoly_one_two_three [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (D : SplitDatum R)
    (h1 : gUpPoly R D.γ D.δ 1 = 0) (h2 : gUpPoly R D.γ D.δ 2 = 0)
    (h3 : gUpPoly R D.γ D.δ 3 = 0) : wronsk1 D.γ D.δ = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  -- First show `eval ![0, a₂, a₃, 0] (wronsk1 D.γ D.δ) = 0` whenever `γ(a₁, a₂) ≠ 0` and
  -- `upPivotPoly(a₁, a₂) ≠ 0`.
  have hvan : ∀ a₁ a₂ : K, eval ![0, a₁, a₂, 0] D.γ ≠ 0 →
      eval ![0, a₁, a₂, 0] (upPivotPoly R D.γ D.δ) ≠ 0 →
      eval ![0, a₂, -eval ![0, a₁, a₂, 0] D.δ / eval ![0, a₁, a₂, 0] D.γ, 0]
        (wronsk1 D.γ D.δ) = 0 := by
    intro a₁ a₂ hγv hUv
    set a₃ := -eval ![0, a₁, a₂, 0] D.δ / eval ![0, a₁, a₂, 0] D.γ
    have hPv : eval ![a₁, a₂, a₃, 0] (levelPivot R) ≠ 0 := by
      rw [upPivotPoly, eval_clearUp (notMem_vars_levelPivot_three hR)
        (degreeOf_two_levelPivot_le hR) a₁ a₂ hγv] at hUv
      exact right_ne_zero_of_mul hUv
    have hsum : eval ![a₁, a₂, a₃, 0]
        (levelPivot R * pderiv 1 (levelConst R) - levelConst R * pderiv 1 (levelPivot R)) = 0 := by
      obtain ⟨hA, hB⟩ := sum_lvGrad_one R
      have hgv : ∀ v : Fin 7, gUpPoly R D.γ D.δ v = 0 →
          eval ![a₁, a₂, a₃, 0]
            (levelPivot R * lvGradB R v - levelConst R * lvGradA R v) = 0 := by
        intro v hv
        have h3v : (3 : Fin 4) ∉ (levelPivot R * lvGradB R v - levelConst R * lvGradA R v).vars :=
          notMem_vars_sub
            (fun h => (Finset.mem_union.mp (vars_mul _ _ h)).elim
              (notMem_vars_levelPivot_three hR) (notMem_vars_lvGradB_three hR v))
            (fun h => (Finset.mem_union.mp (vars_mul _ _ h)).elim
              (notMem_vars_levelConst_three hR) (notMem_vars_lvGradA_three hR v))
        have hdegv : (levelPivot R * lvGradB R v - levelConst R * lvGradA R v).degreeOf 2 ≤ 6 := by
          refine (degreeOf_sub_le 2 _ _).trans (max_le ?_ ?_)
          · exact (degreeOf_mul_le 2 _ _).trans
              (Nat.add_le_add (degreeOf_two_levelPivot_le hR) (degreeOf_two_lvGradB_le hR v))
          · exact (degreeOf_mul_le 2 _ _).trans
              (Nat.add_le_add (degreeOf_two_levelConst_le hR) (degreeOf_two_lvGradA_le hR v))
        have he := eval_clearUp (δ := D.δ) h3v hdegv a₁ a₂ hγv
        change eval ![0, a₁, a₂, 0] (gUpPoly R D.γ D.δ v) = _ at he
        rw [hv, map_zero] at he
        exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero 6 hγv)
      have e1 := hgv 1 h1
      have e2 := hgv 2 h2
      have e3 := hgv 3 h3
      rw [← hA, ← hB]
      simp only [map_sub, map_mul, map_add] at e1 e2 e3 ⊢
      linear_combination e1 + e2 + e3
    -- Now use `P^2 * wronsk1 = γ^2 * (P * ∂₁Q - Q * ∂₁P)`
    have hid : levelPivot R ^ 2 * wronsk1 D.γ D.δ =
        D.γ ^ 2 * (levelPivot R * pderiv 1 (levelConst R) -
          levelConst R * pderiv 1 (levelPivot R)) := by
      have hdiff := congrArg (pderiv 1) D.hγδ
      simp only [pderiv_mul] at hdiff
      unfold wronsk1
      linear_combination -levelPivot R * D.γ * hdiff +
        (levelPivot R * pderiv 1 D.γ + D.γ * pderiv 1 (levelPivot R)) * D.hγδ
    have hev := congrArg (MvPolynomial.eval ![a₁, a₂, a₃, 0]) hid
    simp only [map_mul, map_pow] at hev
    rw [hsum, mul_zero] at hev
    have h0 := (mul_eq_zero.mp hev).resolve_left (pow_ne_zero 2 hPv)
    have hwr0 : (0 : Fin 4) ∉ (wronsk1 D.γ D.δ).vars :=
      notMem_vars_sub
        (fun h => (Finset.mem_union.mp (vars_mul _ _ h)).elim D.hγ0 (notMem_vars_pderiv 1 D.hδ0))
        (fun h => (Finset.mem_union.mp (vars_mul _ _ h)).elim D.hδ0 (notMem_vars_pderiv 1 D.hγ0))
    have hu : update ![0, a₂, a₃, (0 : K)] 0 a₁ = ![a₁, a₂, a₃, 0] := by
      funext i; fin_cases i <;> simp [update]
    rwa [← hu, O2ConjSInfra.eval_update_of_notMem_vars hwr0] at h0
  -- Now prove `wronsk1 D.γ D.δ = 0` by contradiction using `poly_eq_zero_of_eval_rat`.
  by_contra hne
  have hwr0 : (0 : Fin 4) ∉ (wronsk1 D.γ D.δ).vars :=
    notMem_vars_sub
      (fun h => (Finset.mem_union.mp (vars_mul _ _ h)).elim D.hγ0 (notMem_vars_pderiv 1 D.hδ0))
      (fun h => (Finset.mem_union.mp (vars_mul _ _ h)).elim D.hδ0 (notMem_vars_pderiv 1 D.hγ0))
  have hwr3 : (3 : Fin 4) ∉ (wronsk1 D.γ D.δ).vars :=
    notMem_vars_sub
      (fun h => (Finset.mem_union.mp (vars_mul _ _ h)).elim D.hγ3 (notMem_vars_pderiv 1 D.hδ3))
      (fun h => (Finset.mem_union.mp (vars_mul _ _ h)).elim D.hδ3 (notMem_vars_pderiv 1 D.hγ3))
  have hU0 : (0 : Fin 4) ∉ (upPivotPoly R D.γ D.δ).vars :=
    notMem_vars_clearUp_of (by decide) (by decide) D.hγ0 D.hδ0
  have hU3 : (3 : Fin 4) ∉ (upPivotPoly R D.γ D.δ).vars :=
    notMem_vars_clearUp_of (by decide) (by decide) D.hγ3 D.hδ3
  -- Pick `(b₁, b₂)` where `γ(b₁, b₂) ≠ 0`, `upPivotPoly(b₁, b₂) ≠ 0`, `wronsk1(b₁, b₂) ≠ 0`,
  -- and `wronsk1(b₂, c) ≠ 0` for some `c` (so `slice2 b₂ wronsk1 ≠ 0` and `slice1 b₂ wronsk1 ≠ 0`).
  -- Actually, pick `a₂` where `slice1 a₂ γ ≠ 0`, `slice1 a₂ upPivotPoly ≠ 0`, `slice1 a₂ wronsk1 ≠ 0`,
  -- AND `slice2 a₂ wronsk1 ≠ 0`!
  -- Wait: `wronsk1` in `(a₁, a₂)` is nonzero, so `wronsk1(X 1, X 2) * wronsk1(X 2, X 3)` is nonzero!
  -- Let's just pick `(a₁, a₂, a₃)` where `γ(a₁, a₂) ≠ 0`, `U(a₁, a₂) ≠ 0`, `wronsk1(a₁, a₂) ≠ 0`,
  -- and `wronsk1(a₂, a₃) ≠ 0`!
  let swap12 : Fin 4 → Fin 4 := ![0, 2, 3, 1]
  have hswap_inj : Injective swap12 := by decide
  let W2 : MvPolynomial (Fin 4) K :=
    D.γ * upPivotPoly R D.γ D.δ * wronsk1 D.γ D.δ * rename swap12 (wronsk1 D.γ D.δ)
  have hW2ne : W2 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero D.hγne D.hUpne) hne) ?_
    intro h0
    exact hne (rename_injective swap12 hswap_inj (by rw [h0, map_zero]))
  have hex : ∃ z : Fin 4 → K, eval z W2 ≠ 0 := by
    by_contra h; push Not at h
    exact hW2ne (MvPolynomial.funext fun z => by rw [map_zero]; exact h z)
  obtain ⟨z, hz⟩ := hex
  simp only [W2, map_mul] at hz
  have hγz := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hz))
  have hUz := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hz))
  have hWz := right_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have hWsz := right_ne_zero_of_mul hz
  have e_indep : ∀ (p : MvPolynomial (Fin 4) K), (0 : Fin 4) ∉ p.vars → (3 : Fin 4) ∉ p.vars →
      eval z p = eval ![0, z 1, z 2, 0] p := by
    intro p hp0 hp3
    have h1 := O2ConjSInfra.eval_update_of_notMem_vars hp0 z 0
    have h2 := O2ConjSInfra.eval_update_of_notMem_vars hp3 (update z 0 0) 0
    have hu : update (update z 0 0) 3 0 = ![0, z 1, z 2, 0] := by
      funext i; fin_cases i <;> simp [update]
    rw [hu] at h2
    exact (h2.trans h1).symm
  have hsγ : slice1 (z 2) D.γ ≠ 0 := fun h0 => hγz (by
    rw [e_indep D.γ D.hγ0 D.hγ3, ← eval_slice1, h0, Polynomial.eval_zero])
  have hsU : slice1 (z 2) (upPivotPoly R D.γ D.δ) ≠ 0 := fun h0 => hUz (by
    rw [e_indep _ hU0 hU3, ← eval_slice1, h0, Polynomial.eval_zero])
  have hsw : slice1 (z 2) D.γ * Polynomial.derivative (slice1 (z 2) D.δ) ≠
      slice1 (z 2) D.δ * Polynomial.derivative (slice1 (z 2) D.γ) := by
    intro heq
    rw [derivative_slice1, derivative_slice1] at heq
    have : slice1 (z 2) (wronsk1 D.γ D.δ) = 0 := by
      unfold wronsk1; rw [map_sub, map_mul, map_mul, heq, sub_self]
    exact hWz (by rw [e_indep _ hwr0 hwr3, ← eval_slice1, this, Polynomial.eval_zero])
  have hsq : slice2 (z 2) (wronsk1 D.γ D.δ) ≠ 0 := by
    intro h0
    apply hWsz
    rw [eval_rename]
    have h1 : eval (z ∘ swap12) (wronsk1 D.γ D.δ) = eval ![0, z 2, z 3, 0] (wronsk1 D.γ D.δ) := by
      have ha := O2ConjSInfra.eval_update_of_notMem_vars hwr0 (z ∘ swap12) 0
      have hb := O2ConjSInfra.eval_update_of_notMem_vars hwr3 (update (z ∘ swap12) 0 0) 0
      have hu : update (update (z ∘ swap12) 0 0) 3 0 = ![0, z 2, z 3, 0] := by
        funext i; fin_cases i <;> simp [update, swap12]
      rw [hu] at hb
      exact (hb.trans ha).symm
    rw [h1, ← eval_slice2, h0, Polynomial.eval_zero]
  exact hsq (poly_eq_zero_of_eval_rat hsγ hsU hsw fun t hgt hht => by
    rw [eval_slice2]
    rw [eval_slice1] at hgt hht
    have he := hvan t (z 2) hgt hht
    rwa [eval_slice1, eval_slice1])

/-- In the vertex case (`gUpPoly v = 0` for all `v`), `φ` is constant: `∃ yStar, D.δ = C (-yStar) * D.γ`. -/
theorem exists_const_of_vertex [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (D : SplitDatum R) (hV : ∀ v : Fin 7, gUpPoly R D.γ D.δ v = 0) :
    ∃ yStar : K, D.δ = C (-yStar) * D.γ := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hw1 : wronsk1 D.γ D.δ = 0 := wronsk1_eq_zero_of_gUpPoly_one_two_three hR D (hV 1) (hV 2) (hV 3)
  have hex0 : ∃ z : Fin 4 → K, eval z D.γ ≠ 0 := by
    by_contra h; push Not at h
    exact D.hγne (MvPolynomial.funext fun z => by rw [map_zero]; exact h z)
  obtain ⟨z0, hz0⟩ := hex0
  have e_indep : ∀ (p : MvPolynomial (Fin 4) K), (0 : Fin 4) ∉ p.vars → (3 : Fin 4) ∉ p.vars →
      ∀ z : Fin 4 → K, eval z p = eval ![0, z 1, z 2, 0] p := by
    intro p hp0 hp3 z
    have h1 := O2ConjSInfra.eval_update_of_notMem_vars hp0 z 0
    have h2 := O2ConjSInfra.eval_update_of_notMem_vars hp3 (update z 0 0) 0
    have hu : update (update z 0 0) 3 0 = ![0, z 1, z 2, 0] := by
      funext i; fin_cases i <;> simp [update]
    rw [hu] at h2
    exact (h2.trans h1).symm
  set g0 : Polynomial K := slice2 (z0 1) D.γ
  set d0 : Polynomial K := slice2 (z0 1) D.δ
  have hg0 : g0 ≠ 0 := fun h0 => hz0 (by
    change slice2 (z0 1) D.γ = 0 at h0
    rw [e_indep D.γ D.hγ0 D.hγ3, ← eval_slice2, h0, Polynomial.eval_zero])
  have hrel0 : ∀ a₁ a₂ : K, g0.eval a₂ * eval ![0, a₁, a₂, 0] D.δ =
      d0.eval a₂ * eval ![0, a₁, a₂, 0] D.γ := by
    intro a₁ a₂
    by_cases hga : slice1 a₂ D.γ = 0
    · have h1 : eval ![0, a₁, a₂, 0] D.γ = 0 := by rw [← eval_slice1, hga, Polynomial.eval_zero]
      have h2 : g0.eval a₂ = 0 := by
        rw [eval_slice2, ← eval_slice1, hga, Polynomial.eval_zero]
      rw [h1, h2]; ring
    · have hw : slice1 a₂ D.γ * Polynomial.derivative (slice1 a₂ D.δ) =
          slice1 a₂ D.δ * Polynomial.derivative (slice1 a₂ D.γ) := by
        rw [derivative_slice1, derivative_slice1]
        have := congrArg (slice1 a₂) hw1
        unfold wronsk1 at this
        rw [map_sub, map_mul, map_mul, map_zero] at this
        exact sub_eq_zero.mp this
      obtain ⟨c, hc⟩ := poly_eq_C_mul_of_wronskian hga hw
      have e1 := congrArg (Polynomial.eval a₁) hc
      have e2 := congrArg (Polynomial.eval (z0 1)) hc
      simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_slice1] at e1 e2
      rw [eval_slice2, eval_slice2, e1, e2]; ring
  -- Now show `g0 * d0' = d0 * g0'`!
  have hw0 : g0 * Polynomial.derivative d0 = d0 * Polynomial.derivative g0 := by
    by_contra hne
    have hU0 : (0 : Fin 4) ∉ (upPivotPoly R D.γ D.δ).vars :=
      notMem_vars_clearUp_of (by decide) (by decide) D.hγ0 D.hδ0
    have hU3 : (3 : Fin 4) ∉ (upPivotPoly R D.γ D.δ).vars :=
      notMem_vars_clearUp_of (by decide) (by decide) D.hγ3 D.hδ3
    have hex1 : ∃ z : Fin 4 → K, eval z (D.γ * upPivotPoly R D.γ D.δ) ≠ 0 := by
      by_contra h; push Not at h
      exact mul_ne_zero D.hγne D.hUpne (MvPolynomial.funext fun z => by rw [map_zero]; exact h z)
    obtain ⟨z1, hz1⟩ := hex1
    rw [map_mul] at hz1
    have hsγ : slice2 (z1 1) D.γ ≠ 0 := fun h0 => (left_ne_zero_of_mul hz1) (by
      rw [e_indep D.γ D.hγ0 D.hγ3, ← eval_slice2, h0, Polynomial.eval_zero])
    have hsU : slice2 (z1 1) (upPivotPoly R D.γ D.δ) ≠ 0 := fun h0 => (right_ne_zero_of_mul hz1) (by
      rw [e_indep _ hU0 hU3, ← eval_slice2, h0, Polynomial.eval_zero])
    have hq0 : g0 * Polynomial.derivative d0 - d0 * Polynomial.derivative g0 = 0 := by
      let g0M : MvPolynomial (Fin 4) K := Polynomial.aeval (X 2 : MvPolynomial (Fin 4) K) g0
      let d0M : MvPolynomial (Fin 4) K := Polynomial.aeval (X 2 : MvPolynomial (Fin 4) K) d0
      have hg0M_eval : ∀ z : Fin 4 → K, eval z g0M = g0.eval (z 2) := fun z => by
        simp only [g0M]
        induction g0 using Polynomial.induction_on' with
        | add p q hp hq => simp [map_add, hp, hq]
        | monomial n a => simp [Polynomial.aeval_monomial]
      have hd0M_eval : ∀ z : Fin 4 → K, eval z d0M = d0.eval (z 2) := fun z => by
        simp only [d0M]
        induction d0 using Polynomial.induction_on' with
        | add p q hp hq => simp [map_add, hp, hq]
        | monomial n a => simp [Polynomial.aeval_monomial]
      have hg0δ : g0M * D.δ = d0M * D.γ := by
        refine MvPolynomial.funext fun z => ?_
        rw [map_mul, map_mul, hg0M_eval, hd0M_eval,
          e_indep D.δ D.hδ0 D.hδ3 z, e_indep D.γ D.hγ0 D.hγ3 z]
        exact hrel0 (z 1) (z 2)
      have hg0Q : g0M * levelConst R = d0M * levelPivot R := by
        have hmul : D.γ * (g0M * levelConst R - d0M * levelPivot R) = 0 := by
          linear_combination g0M * D.hγδ + levelPivot R * hg0δ
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left D.hγne)
      have hpderiv_aeval : ∀ p : Polynomial K,
          pderiv (2 : Fin 4) (Polynomial.aeval (X 2 : MvPolynomial (Fin 4) K) p) =
            Polynomial.aeval (X 2 : MvPolynomial (Fin 4) K) (Polynomial.derivative p) := by
        intro p
        induction p using Polynomial.induction_on' with
        | add a b ha hb => simp only [map_add, ha, hb]
        | monomial n a =>
          simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial, algebraMap_eq]
          cases n with
          | zero => simp
          | succ m =>
            rw [pderiv_C_mul, pderiv_pow, pderiv_X_self, mul_one, ← mul_assoc, ← map_natCast C,
              ← map_mul, mul_comm (a : K)]
      have hdiffQ := congrArg (pderiv 2) hg0Q
      simp only [pderiv_mul] at hdiffQ
      rw [hpderiv_aeval g0, hpderiv_aeval d0] at hdiffQ
      have hid0 : levelPivot R ^ 2 *
          Polynomial.aeval (X 2 : MvPolynomial (Fin 4) K)
            (g0 * Polynomial.derivative d0 - d0 * Polynomial.derivative g0) =
          g0M ^ 2 * (levelPivot R * pderiv 2 (levelConst R) -
            levelConst R * pderiv 2 (levelPivot R)) := by
        simp only [map_sub, map_mul]
        change levelPivot R ^ 2 * (g0M * Polynomial.aeval (X 2) (Polynomial.derivative d0) -
            d0M * Polynomial.aeval (X 2) (Polynomial.derivative g0)) = _
        linear_combination -levelPivot R * g0M * hdiffQ +
          (g0M * pderiv 2 (levelPivot R) +
            levelPivot R * Polynomial.aeval (X 2) (Polynomial.derivative g0)) * hg0Q
      refine poly_eq_zero_of_eval_rat hg0 (mul_ne_zero hsγ hsU) hne fun t hgt hht => ?_
      rw [Polynomial.eval_mul] at hht
      have hγt : eval ![0, z1 1, t, 0] D.γ ≠ 0 := by
        rw [← eval_slice2]; exact left_ne_zero_of_mul hht
      have hUt : eval ![0, z1 1, t, 0] (upPivotPoly R D.γ D.δ) ≠ 0 := by
        rw [← eval_slice2]; exact right_ne_zero_of_mul hht
      have ha3eq : -d0.eval t / g0.eval t =
          -eval ![0, z1 1, t, 0] D.δ / eval ![0, z1 1, t, 0] D.γ := by
        have hr := hrel0 (z1 1) t
        field_simp [hgt, hγt]
        linear_combination hr
      set a₃ := -eval ![0, z1 1, t, 0] D.δ / eval ![0, z1 1, t, 0] D.γ
      have hPt : eval ![z1 1, t, a₃, 0] (levelPivot R) ≠ 0 := by
        rw [upPivotPoly, eval_clearUp (notMem_vars_levelPivot_three hR)
          (degreeOf_two_levelPivot_le hR) (z1 1) t hγt] at hUt
        exact right_ne_zero_of_mul hUt
      have hsum : eval ![z1 1, t, a₃, 0]
          (levelPivot R * pderiv 2 (levelConst R) - levelConst R * pderiv 2 (levelPivot R)) = 0 := by
        obtain ⟨hA, hB⟩ := sum_lvGrad_two R
        have hgv : ∀ v : Fin 7, gUpPoly R D.γ D.δ v = 0 →
            eval ![z1 1, t, a₃, 0]
              (levelPivot R * lvGradB R v - levelConst R * lvGradA R v) = 0 := by
          intro v hv
          have h3v : (3 : Fin 4) ∉ (levelPivot R * lvGradB R v - levelConst R * lvGradA R v).vars :=
            notMem_vars_sub
              (fun h => (Finset.mem_union.mp (vars_mul _ _ h)).elim
                (notMem_vars_levelPivot_three hR) (notMem_vars_lvGradB_three hR v))
              (fun h => (Finset.mem_union.mp (vars_mul _ _ h)).elim
                (notMem_vars_levelConst_three hR) (notMem_vars_lvGradA_three hR v))
          have hdegv : (levelPivot R * lvGradB R v - levelConst R * lvGradA R v).degreeOf 2 ≤ 6 := by
            refine (degreeOf_sub_le 2 _ _).trans (max_le ?_ ?_)
            · exact (degreeOf_mul_le 2 _ _).trans
                (Nat.add_le_add (degreeOf_two_levelPivot_le hR) (degreeOf_two_lvGradB_le hR v))
            · exact (degreeOf_mul_le 2 _ _).trans
                (Nat.add_le_add (degreeOf_two_levelConst_le hR) (degreeOf_two_lvGradA_le hR v))
          have he := eval_clearUp (δ := D.δ) h3v hdegv (z1 1) t hγt
          change eval ![0, z1 1, t, 0] (gUpPoly R D.γ D.δ v) = _ at he
          rw [hv, map_zero] at he
          exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero 6 hγt)
        have e4 := hgv 4 (hV 4)
        have e5 := hgv 5 (hV 5)
        have e6 := hgv 6 (hV 6)
        rw [← hA, ← hB]
        simp only [map_sub, map_mul, map_add] at e4 e5 e6 ⊢
        linear_combination e4 + e5 + e6
      have hev := congrArg (MvPolynomial.eval ![z1 1, t, a₃, 0]) hid0
      simp only [map_mul, map_pow] at hev
      rw [hsum, mul_zero] at hev
      have h0 := (mul_eq_zero.mp hev).resolve_left (pow_ne_zero 2 hPt)
      have heval_poly : ∀ p : Polynomial K,
          eval ![z1 1, t, a₃, 0] (Polynomial.aeval (X 2 : MvPolynomial (Fin 4) K) p) = p.eval a₃ := by
        intro p
        induction p using Polynomial.induction_on' with
        | add a b ha hb => simp [map_add, ha, hb]
        | monomial n a => simp [Polynomial.aeval_monomial]
      rw [heval_poly] at h0
      rwa [ha3eq]
    exact hne (sub_eq_zero.mp hq0)
  -- Finally, `g0 * d0' = d0 * g0'` gives `∃ c, d0 = C c * g0`, and `hrel0` gives `D.δ = C c * D.γ`!
  obtain ⟨c, hc⟩ := poly_eq_C_mul_of_wronskian hg0 hw0
  refine ⟨-c, ?_⟩
  rw [neg_neg]
  let g0M : MvPolynomial (Fin 4) K := Polynomial.aeval (X 2 : MvPolynomial (Fin 4) K) g0
  have hg0M_eval : ∀ z : Fin 4 → K, eval z g0M = g0.eval (z 2) := fun z => by
    simp only [g0M]
    induction g0 using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a => simp [Polynomial.aeval_monomial]
  have hg0M_ne : g0M ≠ 0 := by
    intro h0
    apply hg0
    refine Polynomial.funext fun t => ?_
    have := congrArg (MvPolynomial.eval ![0, 0, t, 0]) h0
    rw [hg0M_eval, map_zero] at this
    simpa using this
  have hmul : g0M * (D.δ - C c * D.γ) = 0 := by
    refine MvPolynomial.funext fun z => ?_
    rw [map_mul, map_sub, map_mul, eval_C, hg0M_eval, map_zero,
      e_indep D.δ D.hδ0 D.hδ3 z, e_indep D.γ D.hγ0 D.hγ3 z]
    have hr := hrel0 (z 1) (z 2)
    have hce := congrArg (Polynomial.eval (z 2)) hc
    simp only [Polynomial.eval_mul, Polynomial.eval_C] at hce
    rw [hce] at hr
    linear_combination hr
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hg0M_ne)

/-! ## The seven patterns of Proposition 84.3 -/

/-- Face-p pattern: support `{1, 4, 5}`. -/
def IsFaceP (R : MvPolynomial (Fin 8) K) (D : SplitDatum R) : Prop :=
  gLoPoly R D.γ D.δ 1 ≠ 0 ∧ gLoPoly R D.γ D.δ 4 ≠ 0 ∧ gLoPoly R D.γ D.δ 5 ≠ 0 ∧
  gLoPoly R D.γ D.δ 2 = 0 ∧ gLoPoly R D.γ D.δ 3 = 0 ∧ gLoPoly R D.γ D.δ 6 = 0 ∧
  gUpPoly R D.γ D.δ 1 ≠ 0 ∧ gUpPoly R D.γ D.δ 4 ≠ 0 ∧ gUpPoly R D.γ D.δ 5 ≠ 0 ∧
  gUpPoly R D.γ D.δ 2 = 0 ∧ gUpPoly R D.γ D.δ 3 = 0 ∧ gUpPoly R D.γ D.δ 6 = 0

/-- Face-q pattern: support `{2, 4, 6}`. -/
def IsFaceQ (R : MvPolynomial (Fin 8) K) (D : SplitDatum R) : Prop :=
  gLoPoly R D.γ D.δ 2 ≠ 0 ∧ gLoPoly R D.γ D.δ 4 ≠ 0 ∧ gLoPoly R D.γ D.δ 6 ≠ 0 ∧
  gLoPoly R D.γ D.δ 1 = 0 ∧ gLoPoly R D.γ D.δ 3 = 0 ∧ gLoPoly R D.γ D.δ 5 = 0 ∧
  gUpPoly R D.γ D.δ 2 ≠ 0 ∧ gUpPoly R D.γ D.δ 4 ≠ 0 ∧ gUpPoly R D.γ D.δ 6 ≠ 0 ∧
  gUpPoly R D.γ D.δ 1 = 0 ∧ gUpPoly R D.γ D.δ 3 = 0 ∧ gUpPoly R D.γ D.δ 5 = 0

/-- Face-r pattern: support `{3, 5, 6}`. -/
def IsFaceR (R : MvPolynomial (Fin 8) K) (D : SplitDatum R) : Prop :=
  gLoPoly R D.γ D.δ 3 ≠ 0 ∧ gLoPoly R D.γ D.δ 5 ≠ 0 ∧ gLoPoly R D.γ D.δ 6 ≠ 0 ∧
  gLoPoly R D.γ D.δ 1 = 0 ∧ gLoPoly R D.γ D.δ 2 = 0 ∧ gLoPoly R D.γ D.δ 4 = 0 ∧
  gUpPoly R D.γ D.δ 3 ≠ 0 ∧ gUpPoly R D.γ D.δ 5 ≠ 0 ∧ gUpPoly R D.γ D.δ 6 ≠ 0 ∧
  gUpPoly R D.γ D.δ 1 = 0 ∧ gUpPoly R D.γ D.δ 2 = 0 ∧ gUpPoly R D.γ D.δ 4 = 0

/-- Edge `e = 4` pattern, with Lemma 92.1 (`g₁ + g₂ = 0`, `g₃ = g₅ = g₆ = 0`). -/
def IsEdge4 (R : MvPolynomial (Fin 8) K) (D : SplitDatum R) : Prop :=
  gUpPoly R D.γ D.δ 4 ≠ 0 ∧ (∀ v : Fin 7, v ≠ 4 → gUpPoly R D.γ D.δ v = 0) ∧
  gLoPoly R D.γ D.δ 4 ≠ 0 ∧ gLoPoly R D.γ D.δ 3 = 0 ∧
  gLoPoly R D.γ D.δ 5 = 0 ∧ gLoPoly R D.γ D.δ 6 = 0 ∧
  gLoPoly R D.γ D.δ 1 + gLoPoly R D.γ D.δ 2 = 0

/-- Edge `e = 5` pattern, with Lemma 92.1 (`g₁ + g₃ = 0`, `g₂ = g₄ = g₆ = 0`). -/
def IsEdge5 (R : MvPolynomial (Fin 8) K) (D : SplitDatum R) : Prop :=
  gUpPoly R D.γ D.δ 5 ≠ 0 ∧ (∀ v : Fin 7, v ≠ 5 → gUpPoly R D.γ D.δ v = 0) ∧
  gLoPoly R D.γ D.δ 5 ≠ 0 ∧ gLoPoly R D.γ D.δ 2 = 0 ∧
  gLoPoly R D.γ D.δ 4 = 0 ∧ gLoPoly R D.γ D.δ 6 = 0 ∧
  gLoPoly R D.γ D.δ 1 + gLoPoly R D.γ D.δ 3 = 0

/-- Edge `e = 6` pattern, with Lemma 92.1 (`g₂ + g₃ = 0`, `g₁ = g₄ = g₅ = 0`). -/
def IsEdge6 (R : MvPolynomial (Fin 8) K) (D : SplitDatum R) : Prop :=
  gUpPoly R D.γ D.δ 6 ≠ 0 ∧ (∀ v : Fin 7, v ≠ 6 → gUpPoly R D.γ D.δ v = 0) ∧
  gLoPoly R D.γ D.δ 6 ≠ 0 ∧ gLoPoly R D.γ D.δ 1 = 0 ∧
  gLoPoly R D.γ D.δ 4 = 0 ∧ gLoPoly R D.γ D.δ 5 = 0 ∧
  gLoPoly R D.γ D.δ 2 + gLoPoly R D.γ D.δ 3 = 0

/-- Upper vertex pattern `(V)` with constant level function `φ ≡ y*`. -/
def IsVertex (R : MvPolynomial (Fin 8) K) (D : SplitDatum R) : Prop :=
  (∀ v : Fin 7, gUpPoly R D.γ D.δ v = 0) ∧ ∃ yStar : K, D.δ = C (-yStar) * D.γ

/-- Pure algebraic case split of Proposition 84.3 on a `PairJetOne` pair `(g, h)` with
`g 0 = h 0 = 0`, `g 7 ≠ 0`, and `∀ v : Fin 7, g v = 0 → h v = 0`. -/
private theorem pairJetOne_split_cases {g h : Fin 8 → K} (hpj : PairJetOne g h)
    (hg7 : g 7 ≠ 0) (hg0 : g 0 = 0) (hh0 : h 0 = 0)
    (hsub : ∀ v : Fin 7, g v.castSucc = 0 → h v.castSucc = 0) :
    (g 1 ≠ 0 ∧ g 4 ≠ 0 ∧ g 5 ≠ 0 ∧ g 2 = 0 ∧ g 3 = 0 ∧ g 6 = 0 ∧
     h 1 ≠ 0 ∧ h 4 ≠ 0 ∧ h 5 ≠ 0 ∧ h 2 = 0 ∧ h 3 = 0 ∧ h 6 = 0) ∨
    (g 2 ≠ 0 ∧ g 4 ≠ 0 ∧ g 6 ≠ 0 ∧ g 1 = 0 ∧ g 3 = 0 ∧ g 5 = 0 ∧
     h 2 ≠ 0 ∧ h 4 ≠ 0 ∧ h 6 ≠ 0 ∧ h 1 = 0 ∧ h 3 = 0 ∧ h 5 = 0) ∨
    (g 3 ≠ 0 ∧ g 5 ≠ 0 ∧ g 6 ≠ 0 ∧ g 1 = 0 ∧ g 2 = 0 ∧ g 4 = 0 ∧
     h 3 ≠ 0 ∧ h 5 ≠ 0 ∧ h 6 ≠ 0 ∧ h 1 = 0 ∧ h 2 = 0 ∧ h 4 = 0) ∨
    (h 4 ≠ 0 ∧ (∀ v : Fin 7, v ≠ 4 → h v.castSucc = 0) ∧
     g 4 ≠ 0 ∧ g 3 = 0 ∧ g 5 = 0 ∧ g 6 = 0) ∨
    (h 5 ≠ 0 ∧ (∀ v : Fin 7, v ≠ 5 → h v.castSucc = 0) ∧
     g 5 ≠ 0 ∧ g 2 = 0 ∧ g 4 = 0 ∧ g 6 = 0) ∨
    (h 6 ≠ 0 ∧ (∀ v : Fin 7, v ≠ 6 → h v.castSucc = 0) ∧
     g 6 ≠ 0 ∧ g 1 = 0 ∧ g 4 = 0 ∧ g 5 = 0) ∨
    (∀ v : Fin 7, h v.castSucc = 0) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hpj
  have h16 : g 1 * h 6 = 0 := by rw [← e1, hh0, mul_zero]
  have h25 : g 2 * h 5 = 0 := by rw [← e2, h16]
  have h34 : g 3 * h 4 = 0 := by rw [← e3, h25]
  by_cases h4z : h 4 = 0 <;> by_cases h5z : h 5 = 0 <;> by_cases h6z : h 6 = 0
  · have h1z : h 1 = 0 := (mul_eq_zero.mp (by rw [e4, h5z, mul_zero])).resolve_left hg7
    have h2z : h 2 = 0 := (mul_eq_zero.mp (by rw [e6, h6z, mul_zero])).resolve_left hg7
    have h3z : h 3 = 0 := (mul_eq_zero.mp (by rw [e8, h6z, mul_zero])).resolve_left hg7
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun v => by fin_cases v <;> assumption)))))
  · have hg6 : g 6 ≠ 0 := fun h0 => h6z (hsub 6 h0)
    have hg4 : g 4 = 0 := (mul_eq_zero.mp (by rw [e7, h4z, mul_zero])).resolve_right h6z
    have hg5 : g 5 = 0 := (mul_eq_zero.mp (by rw [e9, h5z, mul_zero])).resolve_right h6z
    have hg1 : g 1 = 0 := (mul_eq_zero.mp h16).resolve_right h6z
    have h1z : h 1 = 0 := (mul_eq_zero.mp (by rw [e4, h5z, mul_zero])).resolve_left hg7
    have h2z : h 2 = 0 := (mul_eq_zero.mp (by rw [e6, hg4, zero_mul])).resolve_left hg7
    have h3z : h 3 = 0 := (mul_eq_zero.mp (by rw [e8, hg5, zero_mul])).resolve_left hg7
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h6z, fun v hv => by fin_cases v <;> first | exact absurd rfl hv | assumption,
       hg6, hg1, hg4, hg5⟩)))))
  · have hg5 : g 5 ≠ 0 := fun h0 => h5z (hsub 5 h0)
    have hg4 : g 4 = 0 := (mul_eq_zero.mp (by rw [e5, h4z, mul_zero])).resolve_right h5z
    have hg6 : g 6 = 0 := (mul_eq_zero.mp (by rw [← e9, h6z, mul_zero])).resolve_right h5z
    have hg2 : g 2 = 0 := (mul_eq_zero.mp h25).resolve_right h5z
    have h1z : h 1 = 0 := (mul_eq_zero.mp (by rw [e4, hg4, zero_mul])).resolve_left hg7
    have h2z : h 2 = 0 := (mul_eq_zero.mp (by rw [e6, h6z, mul_zero])).resolve_left hg7
    have h3z : h 3 = 0 := (mul_eq_zero.mp (by rw [e8, h6z, mul_zero])).resolve_left hg7
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h5z, fun v hv => by fin_cases v <;> first | exact absurd rfl hv | assumption,
       hg5, hg2, hg4, hg6⟩))))
  · have hg5 : g 5 ≠ 0 := fun h0 => h5z (hsub 5 h0)
    have hg6 : g 6 ≠ 0 := fun h0 => h6z (hsub 6 h0)
    have hg4 : g 4 = 0 := (mul_eq_zero.mp (by rw [e5, h4z, mul_zero])).resolve_right h5z
    have hg1 : g 1 = 0 := (mul_eq_zero.mp h16).resolve_right h6z
    have hg2 : g 2 = 0 := (mul_eq_zero.mp h25).resolve_right h5z
    have h1z : h 1 = 0 := (mul_eq_zero.mp (by rw [e4, hg4, zero_mul])).resolve_left hg7
    have h2z : h 2 = 0 := (mul_eq_zero.mp (by rw [e6, hg4, zero_mul])).resolve_left hg7
    have hh3 : h 3 ≠ 0 := fun h0 => mul_ne_zero hg5 h6z (by rw [← e8, h0, mul_zero])
    have hg3 : g 3 ≠ 0 := fun h0 => hh3 (hsub 3 h0)
    exact Or.inr (Or.inr (Or.inl ⟨hg3, hg5, hg6, hg1, hg2, hg4, hh3, h5z, h6z, h1z, h2z, h4z⟩))
  · have hg4 : g 4 ≠ 0 := fun h0 => h4z (hsub 4 h0)
    have hg5 : g 5 = 0 := (mul_eq_zero.mp (by rw [← e5, h5z, mul_zero])).resolve_right h4z
    have hg6 : g 6 = 0 := (mul_eq_zero.mp (by rw [← e7, h6z, mul_zero])).resolve_right h4z
    have hg3 : g 3 = 0 := (mul_eq_zero.mp h34).resolve_right h4z
    have h1z : h 1 = 0 := (mul_eq_zero.mp (by rw [e4, h5z, mul_zero])).resolve_left hg7
    have h2z : h 2 = 0 := (mul_eq_zero.mp (by rw [e6, h6z, mul_zero])).resolve_left hg7
    have h3z : h 3 = 0 := (mul_eq_zero.mp (by rw [e8, h6z, mul_zero])).resolve_left hg7
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h4z, fun v hv => by fin_cases v <;> first | exact absurd rfl hv | assumption,
       hg4, hg3, hg5, hg6⟩)))
  · have hg4 : g 4 ≠ 0 := fun h0 => h4z (hsub 4 h0)
    have hg6 : g 6 ≠ 0 := fun h0 => h6z (hsub 6 h0)
    have hg5 : g 5 = 0 := (mul_eq_zero.mp (by rw [← e5, h5z, mul_zero])).resolve_right h4z
    have hg1 : g 1 = 0 := (mul_eq_zero.mp h16).resolve_right h6z
    have hg3 : g 3 = 0 := (mul_eq_zero.mp h34).resolve_right h4z
    have h1z : h 1 = 0 := (mul_eq_zero.mp (by rw [e4, h5z, mul_zero])).resolve_left hg7
    have h3z : h 3 = 0 := (mul_eq_zero.mp (by rw [e8, hg5, zero_mul])).resolve_left hg7
    have hh2 : h 2 ≠ 0 := fun h0 => mul_ne_zero hg4 h6z (by rw [← e6, h0, mul_zero])
    have hg2 : g 2 ≠ 0 := fun h0 => hh2 (hsub 2 h0)
    exact Or.inr (Or.inl ⟨hg2, hg4, hg6, hg1, hg3, hg5, hh2, h4z, h6z, h1z, h3z, h5z⟩)
  · have hg4 : g 4 ≠ 0 := fun h0 => h4z (hsub 4 h0)
    have hg5 : g 5 ≠ 0 := fun h0 => h5z (hsub 5 h0)
    have hg6 : g 6 = 0 := (mul_eq_zero.mp (by rw [← e7, h6z, mul_zero])).resolve_right h4z
    have hg2 : g 2 = 0 := (mul_eq_zero.mp h25).resolve_right h5z
    have hg3 : g 3 = 0 := (mul_eq_zero.mp h34).resolve_right h4z
    have h2z : h 2 = 0 := (mul_eq_zero.mp (by rw [e6, h6z, mul_zero])).resolve_left hg7
    have h3z : h 3 = 0 := (mul_eq_zero.mp (by rw [e8, h6z, mul_zero])).resolve_left hg7
    have hh1 : h 1 ≠ 0 := fun h0 => mul_ne_zero hg4 h5z (by rw [← e4, h0, mul_zero])
    have hg1 : g 1 ≠ 0 := fun h0 => hh1 (hsub 1 h0)
    exact Or.inl ⟨hg1, hg4, hg5, hg2, hg3, hg6, hh1, h4z, h5z, h2z, h3z, h6z⟩
  · exfalso
    have hg4 : g 4 ≠ 0 := fun h0 => h4z (hsub 4 h0)
    have hg1 : g 1 = 0 := (mul_eq_zero.mp h16).resolve_right h6z
    have h1z : h 1 = 0 := hsub 1 hg1
    exact mul_ne_zero hg4 h5z (by rw [← e4, h1z, mul_zero])

/-- **Proposition 84.3 and Lemma 92.1**: every split GA rule with a regular level datum falls
into one of the three face patterns, three edge patterns, or the upper vertex pattern. -/
theorem prop843 [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hGA : GenericAgree (evalP R)) (hsp : SplitLevel R) (D : SplitDatum R) :
    IsFaceP R D ∨ IsFaceQ R D ∨ IsFaceR R D ∨
    IsEdge4 R D ∨ IsEdge5 R D ∨ IsEdge6 R D ∨ IsVertex R D := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨a₀, a₁, a₂, hγv, hPv, hPupv, _, _, _, hpj, hloIff, hupIff⟩ :=
    exists_generic_levelDatum hR hGA D 1 (by simp) one_ne_zero
  set a₃ := -eval ![0, a₁, a₂, 0] D.δ / eval ![0, a₁, a₂, 0] D.γ
  set a₄ := -eval ![a₁, a₂, a₃, 0] (levelConst R) / eval ![a₁, a₂, a₃, 0] (levelPivot R)
  have hg7 : O2Thm5Segre.grad (trAt (loPt a₀ a₁ a₂ a₃) R) 0 7 ≠ 0 := by
    rw [grad_trAt_zero hR]
    have h7 : rename levelMap (pderiv 7 R) = levelPivot R := by
      rw [levelPivot, levelPoly, pderiv_rename_sum, Finset.sum_eq_single (7 : Fin 8)]
      · simp [levelMap]
      · intro b _ hb; rw [ite_eq_right]; intro h; exfalso; revert hb h; fin_cases b <;> decide
      · intro h; exact absurd (Finset.mem_univ _) h
    have hl : loPt a₀ a₁ a₂ a₃ = ![a₀, a₁, a₂, a₃] ∘ levelMap := by
      funext i; fin_cases i <;> simp [loPt, levelMap]
    have : eval (loPt a₀ a₁ a₂ a₃) (pderiv 7 R) = eval ![a₀, a₁, a₂, a₃] (levelPivot R) := by
      rw [← h7, eval_rename, hl]
    rw [this, eval_levelPivot_indep hR]
    exact hPv
  have hg0 : O2Thm5Segre.grad (trAt (loPt a₀ a₁ a₂ a₃) R) 0 0 = 0 :=
    (hloIff 0).mpr (gLoPoly_zero_eq_zero hR hsp D.hγδ D.hPne)
  have hh0 : O2Thm5Segre.grad (trAt (loPt a₁ a₂ a₃ a₄) R) 0 0 = 0 :=
    (hupIff 0).mpr (gUpPoly_eq_zero_of_gLoPoly_eq_zero D.hγne D.hγδ
      (gLoPoly_zero_eq_zero hR hsp D.hγδ D.hPne))
  have hsub : ∀ v : Fin 7, O2Thm5Segre.grad (trAt (loPt a₀ a₁ a₂ a₃) R) 0 v.castSucc = 0 →
      O2Thm5Segre.grad (trAt (loPt a₁ a₂ a₃ a₄) R) 0 v.castSucc = 0 := fun v hv =>
    (hupIff v).mpr (gUpPoly_eq_zero_of_gLoPoly_eq_zero D.hγne D.hγδ ((hloIff v).mp hv))
  have hsum_of_edge : ∀ (h1 : gUpPoly R D.γ D.δ 1 = 0) (h2 : gUpPoly R D.γ D.δ 2 = 0)
      (h3 : gUpPoly R D.γ D.δ 3 = 0),
      gLoPoly R D.γ D.δ 1 + gLoPoly R D.γ D.δ 2 + gLoPoly R D.γ D.δ 3 = 0 := by
    intro h1 h2 h3
    have hw1 := wronsk1_eq_zero_of_gUpPoly_one_two_three hR D h1 h2 h3
    have hm := levelPivot_mul_wronsk1 D
    rw [hw1, mul_zero] at hm
    exact (mul_eq_zero.mp hm.symm).resolve_left D.hγne
  rcases pairJetOne_split_cases hpj hg7 hg0 hh0 hsub with
    ⟨g1, g4, g5, g2, g3, g6, h1, h4, h5, h2, h3, h6⟩ |
    ⟨g2, g4, g6, g1, g3, g5, h2, h4, h6, h1, h3, h5⟩ |
    ⟨g3, g5, g6, g1, g2, g4, h3, h5, h6, h1, h2, h4⟩ |
    ⟨h4, hoth, g4, g3, g5, g6⟩ |
    ⟨h5, hoth, g5, g2, g4, g6⟩ |
    ⟨h6, hoth, g6, g1, g4, g5⟩ | hV
  · exact Or.inl
      ⟨fun h => g1 ((hloIff 1).mpr h), fun h => g4 ((hloIff 4).mpr h),
       fun h => g5 ((hloIff 5).mpr h), (hloIff 2).mp g2, (hloIff 3).mp g3, (hloIff 6).mp g6,
       fun h => h1 ((hupIff 1).mpr h), fun h => h4 ((hupIff 4).mpr h),
       fun h => h5 ((hupIff 5).mpr h), (hupIff 2).mp h2, (hupIff 3).mp h3, (hupIff 6).mp h6⟩
  · exact Or.inr (Or.inl
      ⟨fun h => g2 ((hloIff 2).mpr h), fun h => g4 ((hloIff 4).mpr h),
       fun h => g6 ((hloIff 6).mpr h), (hloIff 1).mp g1, (hloIff 3).mp g3, (hloIff 5).mp g5,
       fun h => h2 ((hupIff 2).mpr h), fun h => h4 ((hupIff 4).mpr h),
       fun h => h6 ((hupIff 6).mpr h), (hupIff 1).mp h1, (hupIff 3).mp h3, (hupIff 5).mp h5⟩)
  · exact Or.inr (Or.inr (Or.inl
      ⟨fun h => g3 ((hloIff 3).mpr h), fun h => g5 ((hloIff 5).mpr h),
       fun h => g6 ((hloIff 6).mpr h), (hloIff 1).mp g1, (hloIff 2).mp g2, (hloIff 4).mp g4,
       fun h => h3 ((hupIff 3).mpr h), fun h => h5 ((hupIff 5).mpr h),
       fun h => h6 ((hupIff 6).mpr h), (hupIff 1).mp h1, (hupIff 2).mp h2, (hupIff 4).mp h4⟩))
  · have ho : ∀ v : Fin 7, v ≠ 4 → gUpPoly R D.γ D.δ v = 0 := fun v hv => (hupIff v).mp (hoth v hv)
    have hs := hsum_of_edge (ho 1 (by decide)) (ho 2 (by decide)) (ho 3 (by decide))
    have hg3p : gLoPoly R D.γ D.δ 3 = 0 := (hloIff 3).mp g3
    rw [hg3p, add_zero] at hs
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨fun h => h4 ((hupIff 4).mpr h), ho, fun h => g4 ((hloIff 4).mpr h),
       hg3p, (hloIff 5).mp g5, (hloIff 6).mp g6, hs⟩)))
  · have ho : ∀ v : Fin 7, v ≠ 5 → gUpPoly R D.γ D.δ v = 0 := fun v hv => (hupIff v).mp (hoth v hv)
    have hs := hsum_of_edge (ho 1 (by decide)) (ho 2 (by decide)) (ho 3 (by decide))
    have hg2p : gLoPoly R D.γ D.δ 2 = 0 := (hloIff 2).mp g2
    rw [hg2p, add_zero] at hs
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨fun h => h5 ((hupIff 5).mpr h), ho, fun h => g5 ((hloIff 5).mpr h),
       hg2p, (hloIff 4).mp g4, (hloIff 6).mp g6, hs⟩))))
  · have ho : ∀ v : Fin 7, v ≠ 6 → gUpPoly R D.γ D.δ v = 0 := fun v hv => (hupIff v).mp (hoth v hv)
    have hs := hsum_of_edge (ho 1 (by decide)) (ho 2 (by decide)) (ho 3 (by decide))
    have hg1p : gLoPoly R D.γ D.δ 1 = 0 := (hloIff 1).mp g1
    rw [hg1p, zero_add] at hs
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨fun h => h6 ((hupIff 6).mpr h), ho, fun h => g6 ((hloIff 6).mpr h),
       hg1p, (hloIff 4).mp g4, (hloIff 5).mp g5, hs⟩)))))
  · have hVp : ∀ v : Fin 7, gUpPoly R D.γ D.δ v = 0 := fun v => (hupIff v).mp (hV v)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hVp, exists_const_of_vertex hR D hVp⟩)))))

end

end IntegrableSystems.CubeType.O2ResidualRReg
