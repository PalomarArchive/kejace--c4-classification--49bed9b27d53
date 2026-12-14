module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1TopsFam

/-!
# S1.8: configurations with two exact upper tops in the cross-ratio family (lane L25)

For a rule `R = Q⁴·𝔞 + Q⁵·𝔟` of the cross-ratio family with a W-form at slot `v`, a *configuration*
is a linear subspace of the 11 data coordinates on which two upper cubes have a level-one coincidence
at slot `v` (so their tops are exactly `ψ` of slot `v`, `solve_eq_psiV_of_wform`) and different slot-`v`
values. If all slopes involved are nonzero at one point of the configuration, generic agreement fails
(`false_of_two_upper`). The slopes factor (script `scripts/cas/o2-conjS1/s18/tops_config.py`), and each
factor is shown nonzero by a specialisation to the level-one diagonal, where the hypotheses on
`λ₄, λ₅, λ₆` (through `diag_rel`) apply.

* `false_cfgC2`: `v = 2`, `ρ∂₇Q⁵ ≠ 0`, `ρ∂₇(Q⁴ + Q⁵) ≠ 0` (Proposition 87.3, `v = 2`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower
open Function (update update_self update_of_ne)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Helpers -/

theorem eval_aeval11 (y : Fin 11 → K) (F : Fin 8 → MvPolynomial (Fin 11) K)
    (p : MvPolynomial (Fin 8) K) : eval y (aeval F p) = eval (fun i ↦ eval y (F i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

theorem eval_congr_vars8 {f g : Fin 8 → K} {p : MvPolynomial (Fin 8) K}
    (h : ∀ i ∈ p.vars, f i = g i) : eval f p = eval g p :=
  eval₂Hom_congr' rfl (fun i hi _ ↦ h i hi) rfl

theorem slope_evalP_eq' {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (f : Fin 8 → K) (t : K) :
    slope (evalP R) f = eval (update f 7 t) (pderiv 7 R) := by
  rw [slope_evalP_eq hR]
  obtain ⟨-, h7⟩ := (aff_of_degreeOf_le (hR 7)).eq
  exact eval_congr_vars8 fun i hi ↦ by
    have : i ≠ 7 := fun e ↦ h7 (e ▸ hi)
    rw [update_of_ne this, update_of_ne this]

/-- **The lower top under a W-form**:
`γ(f_v)·s·T = −δ(f_v)·s − (f_p − f_v)(f_q − f_v)·w(f)`, `s` the slope, `T` the top. -/
theorem wform_solve_rel {R w : MvPolynomial (Fin 8) K} (hR : PolyMA R) {m : Fin 4 → K}
    {v p q : Fin 8} (hW : (C (m 0) + C (m 1) * X v) * R =
      pderiv 7 R * nV m v + (X p - X v) * (X q - X v) * w)
    (hv7 : v ≠ 7) (hp7 : p ≠ 7) (hq7 : q ≠ 7) (f : Fin 8 → K) (hs : slope (evalP R) f ≠ 0) :
    (m 0 + m 1 * f v) * slope (evalP R) f * solve (evalP R) f =
      -((m 2 + m 3 * f v) * slope (evalP R) f) -
        (f p - f v) * (f q - f v) * eval (update f 7 0) w := by
  have e := congrArg (eval (update f 7 0)) hW
  simp only [map_mul, map_add, map_sub, eval_C, eval_X, nV, update_of_ne hv7, update_of_ne hp7,
    update_of_ne hq7, update_self] at e
  rw [solve, slope_evalP_eq hR] at *
  rw [evalP]
  field_simp
  linear_combination -e

theorem ne_zero_of_algHom {A B : Type*} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (φ : A →ₐ[K] B) {p : A} (h : φ p ≠ 0) : p ≠ 0 := fun e ↦ h (by rw [e, map_zero])

theorem rename_eq_aeval8 (κ : Fin 8 → Fin 11) :
    (rename κ : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 11) K) = aeval fun i ↦ X (κ i) := by
  apply MvPolynomial.algHom_ext; intro i; simp

/-- The embedding `Fin 8 → Fin 11`. -/
def ι811 : Fin 8 → Fin 11 := Fin.castLE (by decide)

theorem ι811_injective : Function.Injective ι811 := Fin.castLE_injective _

/-- A nonzero diagonal value stays nonzero at any vector that is `X₁` on slots `1, 2, 3` and `X₇` on
slot `7`. -/
theorem dg_ne_zero {G : MvPolynomial (Fin 8) K} (hG : V1237 G) (h : col1 G ≠ 0)
    {D : Fin 8 → MvPolynomial (Fin 11) K} (h1 : D 1 = X 1) (h2 : D 2 = X 1) (h3 : D 3 = X 1)
    (h7 : D 7 = X 7) : aeval D G ≠ 0 := by
  have e : aeval D G = rename ι811 (col1 G) := by
    rw [col1, rename_eq_aeval8, ← AlgHom.comp_apply, comp_aeval]
    refine aeval_congr_vars8 fun i hi ↦ ?_
    rcases hG i hi with rfl | rfl | rfl | rfl <;> simp [h1, h2, h3, h7, ι811]
  rw [e]
  exact fun h0 ↦ h (rename_injective _ ι811_injective (by rw [h0, map_zero]))

/-- A nonzero polynomial stays nonzero under a substitution that is an injective relabelling on its
variables. -/
theorem aeval_ne_zero_of_relabel {w : MvPolynomial (Fin 8) K} (hw : w ≠ 0)
    {F : Fin 8 → MvPolynomial (Fin 11) K} (κ : Fin 8 → Fin 11) (hκ : Function.Injective κ)
    (h : ∀ i ∈ w.vars, F i = X (κ i)) : aeval F w ≠ 0 := by
  have e : aeval F w = rename κ w := by
    rw [rename_eq_aeval8]; exact aeval_congr_vars8 fun i hi ↦ by simp [h i hi]
  rw [e]
  exact fun h0 ↦ hw (rename_injective _ hκ (by rw [h0, map_zero]))

theorem n11_ne_zero {m : Fin 4 → K} (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) (s : Fin 11) (hs : s ≠ 0) :
    ((C (m 0) + C (m 1) * X 0) * X s + (C (m 2) + C (m 3) * X 0) : MvPolynomial (Fin 11) K) ≠ 0 := by
  intro h
  have h1 := congrArg (pderiv s) h
  simp only [map_add, Derivation.leibniz, pderiv_X, pderiv_C, Pi.single_apply, smul_eq_mul,
    mul_zero, add_zero, map_zero, if_neg (Ne.symm hs)] at h1
  simp at h1
  rcases hm with h0 | h0
  · have := congrArg (eval (fun _ ↦ (0 : K))) h1
    simp at this
    exact h0 this
  · have := congrArg (eval (fun _ ↦ (1 : K))) h1
    have h2 := congrArg (eval (fun _ ↦ (0 : K))) h1
    simp at this h2
    rw [h2, zero_add] at this
    exact h0 this

theorem comp_aeval_apply {A : Type*} [CommRing A] [Algebra K A]
    (φ : MvPolynomial (Fin 11) K →ₐ[K] A) (F : Fin 8 → MvPolynomial (Fin 11) K)
    (p : MvPolynomial (Fin 8) K) : φ (aeval F p) = aeval (fun i ↦ φ (F i)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

/-- `X_i ↦ X_j` on `Fin 11`. -/
def sb11 (i j : Fin 11) : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
  aeval (update X i (X j))


/-- The distance of a W-form top from `ψ(b)`: if `γ(a)·s·T = −δ(a)·s − D·W`, then
`γ(a)γ(b)·s·(T − ψ(b)) = s·det·(b − a) − γ(b)·D·W`. -/
theorem top_sub_psiV {m : Fin 4 → K} {a b s T D W : K} (ha : m 0 + m 1 * a ≠ 0)
    (hb : m 0 + m 1 * b ≠ 0) (h : (m 0 + m 1 * a) * s * T = -((m 2 + m 3 * a) * s) - D * W) :
    (m 0 + m 1 * a) * (m 0 + m 1 * b) * s * (T - psiV m b) =
      s * mobDet m * (b - a) - (m 0 + m 1 * b) * D * W := by
  rw [psiV, mobDet]
  field_simp
  linear_combination (m 0 + m 1 * b) * h

theorem eval_pderiv_seven_fam {R Q4 Q5 : MvPolynomial (Fin 8) K} {m : Fin 4 → K}
    (h : CrossFam R m Q4 Q5) (F : Fin 8 → K) :
    eval F (pderiv 7 R) =
      eval F (pderiv 7 Q4) * ((F 4 - F 6) * ((m 0 + m 1 * F 0) * F 5 + (m 2 + m 3 * F 0))) +
      eval F (pderiv 7 Q5) * ((F 5 - F 6) * ((m 0 + m 1 * F 0) * F 4 + (m 2 + m 3 * F 0))) := by
  have := aeval_pderiv_seven_fam (A := K) h F
  simpa [coe_aeval_eq_eval] using this

theorem psiV_spec {m : Fin 4 → K} {u : K} (hu : m 0 + m 1 * u ≠ 0) :
    (m 0 + m 1 * u) * psiV m u + (m 2 + m 3 * u) = 0 := by
  rw [psiV]; field_simp; ring

theorem n_eq_gam_mul {m : Fin 4 → K} {u : K} (hu : m 0 + m 1 * u ≠ 0) (Y : K) :
    (m 0 + m 1 * u) * Y + (m 2 + m 3 * u) = (m 0 + m 1 * u) * (Y - psiV m u) := by
  have := psiV_spec hu; linear_combination this

/-! ## Configuration C2 (`v = 2`; `x₃ = x₁`, `x₄ = x₂`, `x₁₄ = x₁₃`, `x₂₄ = x₂₃`) -/

/-- The data of C2 in terms of free coordinates `y`: `x = y₀, x₁ = x₃ = y₁, x₂ = x₄ = y₂, x₁₂ = y₅,
x₁₃ = x₁₄ = y₆, x₂₃ = x₂₄ = y₈, x₃₄ = y₁₀`. -/
def c2κ : Fin 11 → Fin 11 := ![0, 1, 2, 1, 2, 5, 6, 6, 8, 8, 10]

/-- The four lower faces of C2 (slot 7 is the free coordinate `y₇`, irrelevant for slopes). -/
def c2F : Fin 4 → Fin 8 → MvPolynomial (Fin 11) K :=
  ![![X 0, X 1, X 2, X 1, X 5, X 6, X 8, X 7],
    ![X 0, X 1, X 2, X 2, X 5, X 6, X 8, X 7],
    ![X 0, X 1, X 1, X 2, X 6, X 6, X 10, X 7],
    ![X 0, X 2, X 1, X 2, X 8, X 8, X 10, X 7]]

theorem c2_lowerFace (y : Fin 11 → K) (ℓ : Fin 4) :
    update ((initialOfCoords (fun k ↦ y (c2κ k))).lowerFace ℓ) 7 (y 7) =
      fun i ↦ eval y (c2F ℓ i) := by
  funext i
  fin_cases ℓ <;> fin_cases i <;>
    simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face, initialOfCoords, c2κ, c2F, update]

/-- `N(X₀, X_s)` in the 11 data variables. -/
def n11 (m : Fin 4 → K) (s : Fin 11) : MvPolynomial (Fin 11) K :=
  (C (m 0) + C (m 1) * X 0) * X s + (C (m 2) + C (m 3) * X 0)

/-- `γ(X_s)` in the 11 data variables. -/
def g11 (m : Fin 4 → K) (s : Fin 11) : MvPolynomial (Fin 11) K := C (m 0) + C (m 1) * X s

theorem aeval_fam11 {R Q4 Q5 : MvPolynomial (Fin 8) K} {m : Fin 4 → K} (h : CrossFam R m Q4 Q5)
    (F : Fin 8 → MvPolynomial (Fin 11) K) :
    aeval F (pderiv 7 R) =
      aeval F (pderiv 7 Q4) * ((F 4 - F 6) * ((C (m 0) + C (m 1) * F 0) * F 5 +
        (C (m 2) + C (m 3) * F 0))) +
      aeval F (pderiv 7 Q5) * ((F 5 - F 6) * ((C (m 0) + C (m 1) * F 0) * F 4 +
        (C (m 2) + C (m 3) * F 0))) := by
  rw [aeval_pderiv_seven_fam h]; rfl


theorem aeval_spec (φ : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K)
    {F V : Fin 8 → MvPolynomial (Fin 11) K} (hV : ∀ i, φ (F i) = V i) (p : MvPolynomial (Fin 8) K) :
    φ (aeval F p) = aeval V p := by
  rw [comp_aeval_apply, show (fun i ↦ φ (F i)) = V from funext hV]

theorem V1237_add {p q : MvPolynomial (Fin 8) K} (hp : V1237 p) (hq : V1237 q) : V1237 (p + q) :=
  fun i hi ↦ by
    rcases Finset.mem_union.mp (vars_add_subset _ _ hi) with h | h
    · exact hp i h
    · exact hq i h

theorem X11_ne {a b : Fin 11} (h : a ≠ b) : (X a - X b : MvPolynomial (Fin 11) K) ≠ 0 :=
  X11_sub_ne_zero h

/-- Diagonal slope, shape `X₄ = X₆` (only `Q⁵` survives). -/
theorem famS5_ne_zero {R Q4 Q5 : MvPolynomial (Fin 8) K} {m : Fin 4 → K} (hF : CrossFam R m Q4 Q5)
    (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) (d5 : col1 (pderiv 7 Q5) ≠ 0) {a b : Fin 11} (hab : a ≠ b)
    (ha : a ≠ 0) : aeval (![X 0, X 1, X 1, X 1, X a, X b, X a, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 R) ≠ 0 := by
  rw [aeval_fam11 hF]
  simp only [Matrix.cons_val, sub_self, zero_mul, mul_zero, zero_add]
  refine mul_ne_zero (dg_ne_zero ((V1237.of_subset hF.v5).pderiv 7) d5 rfl rfl rfl rfl)
    (mul_ne_zero (X11_ne (Ne.symm hab)) (n11_ne_zero hm a ha))

/-- Diagonal slope, shape `X₄ = X₅` (`Q⁴ + Q⁵`). -/
theorem famS45_ne_zero {R Q4 Q5 : MvPolynomial (Fin 8) K} {m : Fin 4 → K} (hF : CrossFam R m Q4 Q5)
    (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) (d45 : col1 (pderiv 7 Q4 + pderiv 7 Q5) ≠ 0) {a b : Fin 11}
    (hab : a ≠ b) (ha : a ≠ 0) : aeval (![X 0, X 1, X 1, X 1, X a, X a, X b, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 R) ≠ 0 := by
  rw [aeval_fam11 hF]
  simp only [Matrix.cons_val]
  have e := dg_ne_zero (D := ![X 0, X 1, X 1, X 1, X a, X a, X b, X 7])
    (V1237_add ((V1237.of_subset hF.v4).pderiv 7) ((V1237.of_subset hF.v5).pderiv 7)) d45 rfl rfl
    rfl rfl
  rw [map_add] at e
  have := mul_ne_zero e (mul_ne_zero (X11_ne hab) (n11_ne_zero hm a ha))
  convert this using 1
  ring

/-- Diagonal slope, shape `X₅ = X₆` (only `Q⁴` survives). -/
theorem famS4_ne_zero {R Q4 Q5 : MvPolynomial (Fin 8) K} {m : Fin 4 → K} (hF : CrossFam R m Q4 Q5)
    (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) (d4 : col1 (pderiv 7 Q4) ≠ 0) {a b : Fin 11} (hab : a ≠ b)
    (hb : b ≠ 0) : aeval (![X 0, X 1, X 1, X 1, X a, X b, X b, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 R) ≠ 0 := by
  rw [aeval_fam11 hF]
  simp only [Matrix.cons_val, sub_self, zero_mul, mul_zero, add_zero]
  exact mul_ne_zero (dg_ne_zero ((V1237.of_subset hF.v4).pderiv 7) d4 rfl rfl rfl rfl)
    (mul_ne_zero (X11_ne hab) (n11_ne_zero hm b hb))

/-- **The C2 point**: all factors nonzero at one `y`. -/
theorem c2_point [Infinite K] {R Q4 Q5 w : MvPolynomial (Fin 8) K} {m : Fin 4 → K}
    (hF : CrossFam R m Q4 Q5) (hmd : mobDet m ≠ 0) (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) (hw : InD2X0 w)
    (hw0 : w ≠ 0) (d5 : col1 (pderiv 7 Q5) ≠ 0) (d45 : col1 (pderiv 7 Q4 + pderiv 7 Q5) ≠ 0) :
    ∃ y : Fin 11 → K, (∀ ℓ, eval y (aeval (c2F ℓ) (pderiv 7 R)) ≠ 0) ∧
      eval y (aeval (c2F 0) w) ≠ 0 ∧
      eval y (C (mobDet m) * aeval (c2F 0) (pderiv 7 R) -
        g11 m 1 * (X 1 - X 2) * aeval (c2F 0) w) ≠ 0 ∧
      eval y (C (mobDet m) * aeval (c2F 3) (pderiv 7 R) -
        g11 m 2 * (X 2 - X 1) * aeval (c2F 3) w) ≠ 0 ∧
      eval y (aeval ![X 0, X 5, X 6, X 6, X 0, X 0, X 0, X 7] (pderiv 7 Q4 + pderiv 7 Q5)) ≠ 0 ∧
      eval y (aeval ![X 0, X 5, X 8, X 8, X 0, X 0, X 0, X 7] (pderiv 7 Q5)) ≠ 0 ∧
      m 0 + m 1 * y 1 ≠ 0 ∧ m 0 + m 1 * y 2 ≠ 0 ∧ m 0 + m 1 * y 6 ≠ 0 ∧ m 0 + m 1 * y 8 ≠ 0 ∧
      y 6 ≠ y 8 ∧ y 1 ≠ y 2 := by
  have h4 := V1237.of_subset hF.v4
  have h5 := V1237.of_subset hF.v5
  set φA : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
    aeval ![X 0, X 1, X 1, X 3, X 4, X 8, X 6, X 7, X 8, X 9, X 10] with hφA
  set φB : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
    aeval ![X 0, X 1, X 1, X 3, X 4, X 5, X 6, X 7, X 8, X 9, X 10] with hφB
  have eA0 : φA (aeval (c2F 0) (pderiv 7 R)) =
      aeval (![X 0, X 1, X 1, X 1, X 8, X 6, X 8, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 R) :=
    aeval_spec φA (fun i ↦ by fin_cases i <;> simp [hφA, c2F]) _
  have eA1 : φA (aeval (c2F 1) (pderiv 7 R)) =
      aeval (![X 0, X 1, X 1, X 1, X 8, X 6, X 8, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 R) :=
    aeval_spec φA (fun i ↦ by fin_cases i <;> simp [hφA, c2F]) _
  have eA2 : φB (aeval (c2F 2) (pderiv 7 R)) =
      aeval (![X 0, X 1, X 1, X 1, X 6, X 6, X 10, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 R) :=
    aeval_spec φB (fun i ↦ by fin_cases i <;> simp [hφB, c2F]) _
  have eA3 : φB (aeval (c2F 3) (pderiv 7 R)) =
      aeval (![X 0, X 1, X 1, X 1, X 8, X 8, X 10, X 7] : Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 R) :=
    aeval_spec φB (fun i ↦ by fin_cases i <;> simp [hφB, c2F]) _
  have nA0 : φA (aeval (c2F 0) (pderiv 7 R)) ≠ 0 := by
    rw [eA0]; exact famS5_ne_zero hF hm d5 (by decide) (by decide)
  have nA2 : φB (aeval (c2F 2) (pderiv 7 R)) ≠ 0 := by
    rw [eA2]; exact famS45_ne_zero hF hm d45 (by decide) (by decide)
  have nA3 : φB (aeval (c2F 3) (pderiv 7 R)) ≠ 0 := by
    rw [eA3]; exact famS45_ne_zero hF hm d45 (by decide) (by decide)
  have A0 := ne_zero_of_algHom φA nA0
  have A1 : aeval (c2F 1) (pderiv 7 R) ≠ 0 :=
    ne_zero_of_algHom φA (by rw [eA1]; exact famS5_ne_zero hF hm d5 (by decide) (by decide))
  have A2 := ne_zero_of_algHom φB nA2
  have A3 := ne_zero_of_algHom φB nA3
  have W0 : aeval (c2F 0) w ≠ 0 :=
    aeval_ne_zero_of_relabel hw0 ![0, 1, 2, 3, 5, 6, 8, 7] (by decide) fun i hi ↦ by
      have := hw.1 hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl <;> simp [c2F]
  have P4 : C (mobDet m) * aeval (c2F 0) (pderiv 7 R) - g11 m 1 * (X 1 - X 2) * aeval (c2F 0) w ≠ 0 := by
    refine ne_zero_of_algHom φA ?_
    have e1 : φA (X 1 - X 2) = 0 := by simp [hφA]
    have e2 : φA (C (mobDet m)) = C (mobDet m) := by simp [hφA]
    rw [map_sub, map_mul, map_mul, map_mul, e1, e2, mul_zero, zero_mul, sub_zero]
    exact mul_ne_zero (by rwa [Ne, C_eq_zero]) nA0
  have P6 : C (mobDet m) * aeval (c2F 3) (pderiv 7 R) - g11 m 2 * (X 2 - X 1) * aeval (c2F 3) w ≠ 0 := by
    refine ne_zero_of_algHom φB ?_
    have e1 : φB (X 2 - X 1) = 0 := by simp [hφB]
    have e2 : φB (C (mobDet m)) = C (mobDet m) := by simp [hφB]
    rw [map_sub, map_mul, map_mul, map_mul, e1, e2, mul_zero, zero_mul, sub_zero]
    exact mul_ne_zero (by rwa [Ne, C_eq_zero]) nA3
  have S1 : aeval (![X 0, X 5, X 6, X 6, X 0, X 0, X 0, X 7] : Fin 8 → MvPolynomial (Fin 11) K)
      (pderiv 7 Q4 + pderiv 7 Q5) ≠ 0 := by
    refine ne_zero_of_algHom (aeval (![X 0, X 1, X 2, X 3, X 4, X 1, X 1, X 7, X 8, X 9, X 10] :
      Fin 11 → MvPolynomial (Fin 11) K)) ?_
    rw [aeval_spec _ (V := ![X 0, X 1, X 1, X 1, X 0, X 0, X 0, X 7]) (fun i ↦ by fin_cases i <;> simp)]
    exact dg_ne_zero (V1237_add (h4.pderiv 7) (h5.pderiv 7)) d45 rfl rfl rfl rfl
  have S2 : aeval (![X 0, X 5, X 8, X 8, X 0, X 0, X 0, X 7] : Fin 8 → MvPolynomial (Fin 11) K)
      (pderiv 7 Q5) ≠ 0 := by
    refine ne_zero_of_algHom (aeval (![X 0, X 1, X 2, X 3, X 4, X 1, X 6, X 7, X 1, X 9, X 10] :
      Fin 11 → MvPolynomial (Fin 11) K)) ?_
    rw [aeval_spec _ (V := ![X 0, X 1, X 1, X 1, X 0, X 0, X 0, X 7]) (fun i ↦ by fin_cases i <;> simp)]
    exact dg_ne_zero (h5.pderiv 7) d5 rfl rfl rfl rfl
  have hP1 := mul_ne_zero (mul_ne_zero (mul_ne_zero A0 A1) A2) A3
  have hP2 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hP1 W0) P4) P6) S1) S2
  have hP3 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hP2 (gam11_ne_zero hm 1))
    (gam11_ne_zero hm 2)) (gam11_ne_zero hm 6)) (gam11_ne_zero hm 8)
  have hP := mul_ne_zero hP3 (mul_ne_zero (X11_ne (K := K) (a := 6) (b := 8) (by decide))
    (X11_ne (K := K) (a := 1) (b := 2) (by decide)))
  obtain ⟨y, hy⟩ := exists_eval_ne_zero_iff.mpr hP
  simp only [map_mul, mul_ne_zero_iff] at hy
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨y0, y1⟩, y2⟩, y3⟩, yW⟩, y4⟩, y6⟩, yS1⟩, yS2⟩, g1⟩, g2⟩, g6⟩, g8⟩, d68, d12⟩ := hy
  simp only [map_add, map_sub, map_mul, eval_C, eval_X, ne_eq, sub_eq_zero] at g1 g2 g6 g8 d68 d12
  refine ⟨y, fun ℓ ↦ ?_, yW, y4, y6, yS1, yS2, g1, g2, g6, g8, d68, d12⟩
  fin_cases ℓ
  · exact y0
  · exact y1
  · exact y2
  · exact y3

/-- **Configuration C2** (`v = 2`): with `ρ∂₇Q⁵ ≠ 0` and `ρ∂₇(Q⁴ + Q⁵) ≠ 0` the family has no GA
member with a W-form at slot 2. -/
theorem false_cfgC2 [Infinite K] {R Q4 Q5 w : MvPolynomial (Fin 8) K} {m : Fin 4 → K}
    (hR : PolyMA R) (hga : GenericAgree (evalP R)) (hF : CrossFam R m Q4 Q5) (hmd : mobDet m ≠ 0)
    (hm : m 0 ≠ 0 ∨ m 1 ≠ 0)
    (hW : (C (m 0) + C (m 1) * X 2) * R = pderiv 7 R * nV m 2 + (X 1 - X 2) * (X 3 - X 2) * w)
    (hw : InD2X0 w) (d5 : col1 (pderiv 7 Q5) ≠ 0) (d45 : col1 (pderiv 7 Q4 + pderiv 7 Q5) ≠ 0) :
    False := by
  have hw0 : w ≠ 0 := w_ne_zero_of_ga hR hga hmd hm (v := 2) (by decide) hW
  obtain ⟨y, hA, hW0, hP4, hP6, hS1, hS2, g1, g2, g6, g8, d68, d12⟩ :=
    c2_point hF hmd hm hw hw0 d5 d45
  set z : Fin 11 → K := fun k ↦ y (c2κ k) with hz
  set I := initialOfCoords z with hI
  have hsl : ∀ ℓ, slope (evalP R) (I.lowerFace ℓ) = eval y (aeval (c2F ℓ) (pderiv 7 R)) := by
    intro ℓ
    rw [slope_evalP_eq' hR _ (y 7), hI, hz, c2_lowerFace, eval_aeval11]
  have hl : ∀ ℓ, slope (evalP R) (I.lowerFace ℓ) ≠ 0 := fun ℓ ↦ by rw [hsl]; exact hA ℓ
  have hw7 : (7 : Fin 8) ∉ w.vars := fun h ↦ by
    have := hw.1 h; simp at this
  have hwv : ∀ ℓ, eval (update (I.lowerFace ℓ) 7 0) w = eval y (aeval (c2F ℓ) w) := by
    intro ℓ
    rw [eval_aeval11, ← c2_lowerFace]
    exact eval_congr_vars8 fun i hi ↦ by
      have : i ≠ 7 := fun e ↦ hw7 (e ▸ hi)
      rw [update_of_ne this, update_of_ne this]
  -- lower tops
  have t1 : solve (evalP R) (I.lowerFace 1) = psiV m (y 2) :=
    solve_eq_psiV_of_wform hR hW (by decide) (by decide) (by decide) _ (Or.inr rfl) (hl 1) g2
  have t2 : solve (evalP R) (I.lowerFace 2) = psiV m (y 1) :=
    solve_eq_psiV_of_wform hR hW (by decide) (by decide) (by decide) _ (Or.inl rfl) (hl 2) g1
  have r0 := wform_solve_rel hR hW (by decide) (by decide) (by decide) _ (hl 0)
  have r3 := wform_solve_rel hR hW (by decide) (by decide) (by decide) _ (hl 3)
  rw [hwv] at r0 r3
  set a0 := slope (evalP R) (I.lowerFace 0) with ha0
  set a3 := slope (evalP R) (I.lowerFace 3) with ha3
  set η0 := solve (evalP R) (I.lowerFace 0) with hη0
  set η3 := solve (evalP R) (I.lowerFace 3) with hη3
  have f0 : (I.lowerFace 0) 1 = y 1 ∧ (I.lowerFace 0) 2 = y 2 ∧ (I.lowerFace 0) 3 = y 1 :=
    ⟨rfl, rfl, rfl⟩
  have f3 : (I.lowerFace 3) 1 = y 2 ∧ (I.lowerFace 3) 2 = y 1 ∧ (I.lowerFace 3) 3 = y 2 :=
    ⟨rfl, rfl, rfl⟩
  rw [f0.1, f0.2.1, f0.2.2] at r0
  rw [f3.1, f3.2.1, f3.2.2] at r3
  have ha0' : a0 ≠ 0 := hl 0
  have ha3' : a3 ≠ 0 := hl 3
  have e01 := top_sub_psiV g2 g1 r0
  have e02 := top_sub_psiV g2 g2 r0
  have e32 := top_sub_psiV g1 g2 r3
  have hP4' : mobDet m * a0 - (m 0 + m 1 * y 1) * (y 1 - y 2) * eval y (aeval (c2F 0) w) ≠ 0 := by
    have := hP4; simp only [map_sub, map_mul, eval_C, eval_X, g11, map_add] at this
    rwa [ha0, hsl]
  have hP6' : mobDet m * a3 - (m 0 + m 1 * y 2) * (y 2 - y 1) * eval y (aeval (c2F 3) w) ≠ 0 := by
    have := hP6; simp only [map_sub, map_mul, eval_C, eval_X, g11, map_add] at this
    rwa [ha3, hsl]
  have s12 : y 1 - y 2 ≠ 0 := sub_ne_zero.mpr d12
  have n01 : η0 - psiV m (y 1) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e01
    apply hP4'
    have : (y 1 - y 2) * (mobDet m * a0 - (m 0 + m 1 * y 1) * (y 1 - y 2) *
        eval y (aeval (c2F 0) w)) = 0 := by linear_combination -e01
    exact (mul_eq_zero.mp this).resolve_left s12
  have n02 : η0 - psiV m (y 2) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e02
    have : (y 1 - y 2) * (y 1 - y 2) * ((m 0 + m 1 * y 2) * eval y (aeval (c2F 0) w)) = 0 := by
      linear_combination e02
    rcases mul_eq_zero.mp this with h | h
    · exact s12 ((mul_self_eq_zero).mp h)
    · exact mul_ne_zero g2 hW0 h
  have n32 : η3 - psiV m (y 2) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e32
    apply hP6'
    have : (y 2 - y 1) * (mobDet m * a3 - (m 0 + m 1 * y 2) * (y 2 - y 1) *
        eval y (aeval (c2F 3) w)) = 0 := by linear_combination -e32
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm d12))
  have hψ : psiV m (y 2) - psiV m (y 1) ≠ 0 := fun h ↦
    d12 (psiV_injective hmd g1 g2 (sub_eq_zero.mp h).symm)
  -- upper slopes
  have hQv : ∀ (G : MvPolynomial (Fin 8) K), V1237 G → ∀ (F : Fin 8 → K)
      (D : Fin 8 → MvPolynomial (Fin 11) K), F 1 = eval y (D 1) → F 2 = eval y (D 2) →
      F 3 = eval y (D 3) → F 7 = eval y (D 7) → eval F G = eval y (aeval D G) := by
    intro G hG F D e1 e2 e3 e7
    rw [eval_aeval11]
    exact eval_congr_vars8 fun i hi ↦ by rcases hG i hi with rfl | rfl | rfl | rfl <;> assumption
  have h4 := V1237.of_subset hF.v4
  have h5 := V1237.of_subset hF.v5
  have hU0 : slope (evalP R) (I.upperFace (evalP R) 0) ≠ 0 := by
    rw [slope_evalP_eq' hR _ (y 7), eval_pderiv_seven_fam hF]
    have q4 := hQv _ (h4.pderiv 7) (update (I.upperFace (evalP R) 0) 7 (y 7))
      ![X 0, X 5, X 6, X 6, X 0, X 0, X 0, X 7] (by simp [hz, hI, c2κ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, face,
        initialOfCoords, update]) (by simp [hz, hI, c2κ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, face,
        initialOfCoords, update]) (by simp [hz, hI, c2κ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, face,
        initialOfCoords, update]) (by simp)
    have q5 := hQv _ (h5.pderiv 7) (update (I.upperFace (evalP R) 0) 7 (y 7))
      ![X 0, X 5, X 6, X 6, X 0, X 0, X 0, X 7] (by simp [hz, hI, c2κ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, face,
        initialOfCoords, update]) (by simp [hz, hI, c2κ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, face,
        initialOfCoords, update]) (by simp [hz, hI, c2κ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, face,
        initialOfCoords, update]) (by simp)
    have hS : eval y (aeval (![X 0, X 5, X 6, X 6, X 0, X 0, X 0, X 7] : Fin 8 → MvPolynomial (Fin 11) K)
        (pderiv 7 Q4)) + eval y (aeval (![X 0, X 5, X 6, X 6, X 0, X 0, X 0, X 7] :
        Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 Q5)) ≠ 0 := by
      simpa [map_add] using hS1
    rw [q4, q5]
    have u4 : update (I.upperFace (evalP R) 0) 7 (y 7) 4 = η0 := rfl
    have u5 : update (I.upperFace (evalP R) 0) 7 (y 7) 5 = psiV m (y 2) := t1
    have u6 : update (I.upperFace (evalP R) 0) 7 (y 7) 6 = psiV m (y 1) := t2
    have u0 : update (I.upperFace (evalP R) 0) 7 (y 7) 0 = y 1 := rfl
    rw [u4, u5, u6, u0, n_eq_gam_mul g1, n_eq_gam_mul g1]
    have : (eval y (aeval (![X 0, X 5, X 6, X 6, X 0, X 0, X 0, X 7] : Fin 8 → MvPolynomial (Fin 11) K)
        (pderiv 7 Q4)) + eval y (aeval (![X 0, X 5, X 6, X 6, X 0, X 0, X 0, X 7] :
        Fin 8 → MvPolynomial (Fin 11) K) (pderiv 7 Q5))) * (m 0 + m 1 * y 1) *
        (η0 - psiV m (y 1)) * (psiV m (y 2) - psiV m (y 1)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hS g1) n01) hψ
    convert this using 1; ring
  have hU1 : slope (evalP R) (I.upperFace (evalP R) 1) ≠ 0 := by
    rw [slope_evalP_eq' hR _ (y 7), eval_pderiv_seven_fam hF]
    have q5 := hQv _ (h5.pderiv 7) (update (I.upperFace (evalP R) 1) 7 (y 7))
      ![X 0, X 5, X 8, X 8, X 0, X 0, X 0, X 7] (by simp [hz, hI, c2κ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, face,
        initialOfCoords, update]) (by simp [hz, hI, c2κ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, face,
        initialOfCoords, update]) (by simp [hz, hI, c2κ, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, face,
        initialOfCoords, update]) (by simp)
    rw [q5]
    have u4 : update (I.upperFace (evalP R) 1) 7 (y 7) 4 = η0 := rfl
    have u5 : update (I.upperFace (evalP R) 1) 7 (y 7) 5 = psiV m (y 2) := t1
    have u6 : update (I.upperFace (evalP R) 1) 7 (y 7) 6 = η3 := rfl
    have u0 : update (I.upperFace (evalP R) 1) 7 (y 7) 0 = y 2 := rfl
    rw [u4, u5, u6, u0, n_eq_gam_mul g2, n_eq_gam_mul g2, sub_self, mul_zero, mul_zero, mul_zero,
      zero_add]
    exact mul_ne_zero hS2 (mul_ne_zero (fun h ↦ n32 (by linear_combination -h))
      (mul_ne_zero g2 n02))
  exact false_of_two_upper hR hga hmd hW (by decide) (by decide) (by decide) z 0 1 hl hU0 hU1
    (Or.inr rfl) (Or.inr rfl) g6 g8 d68

end

end IntegrableSystems.CubeType.O2ConjS1
