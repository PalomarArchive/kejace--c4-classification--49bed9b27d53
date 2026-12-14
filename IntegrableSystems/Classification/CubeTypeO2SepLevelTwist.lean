module

public import IntegrableSystems.Classification.CubeTypeO2ListLevelTwistCore
public import IntegrableSystems.Classification.CubeTypeHomogeneousDeclFace

/-!
# O2-E1 for the Schwarzian BKP class: declared classes of the level twists `sBKP^γ`

Notes `docs/conjectures/o2-mixed-content-cover.md` §13; blueprint `thm:o2e_quartic_torus`.

* `sBKPγ_inj`: `κ · sBKP^γ = sBKP^{γ'}` forces `γ' = l γ` (evaluation on the slice `X₄ = X₆`, where
  `sBKP^γ` is the product of the two bilinear forms of `γ` and `γ⁻¹`).
* `rename_gen_two_sBKPγ`: `ρ(sBKP^γ) = −sBKP^γ`.
* `twistClosed_sBKPγ`: the projective conjugacy class of `γ`, as a set of level twists, is
  twist-closed (a sign-homogeneous `sBKP^γ` has `γ` diagonal or anti-diagonal, and then the
  checkerboard twist is `± sBKP^γ`).
* `u0DeclEquiv_sBKPγ_iff`: **`sBKP^γ` and `sBKP^{γ'}` are declared equivalent iff `γ` and `γ'` are
  conjugate in `PGL₂`** (algebraically closed, characteristic `0`).
* `u0DeclEquiv_BKPmu_iff`: **`BKP_s ∼ BKP_t` iff `s² = t²` or `s² t² = 1`** (the lattice-torus
  orbit of Schwarzian BKP modulo the declared relation: `t ↦ −t` and `t ↦ 1/t`).
* `not_u0DeclEquiv_BKPmu_sBKPc`: no `BKP_t` is declared equivalent to `sBKP_c`, `c ≠ 0`.
* `u0PtEquiv_sBKPγ`: under `U0PtEquiv` the whole family is one class (that of Schwarzian BKP).

Not claimed: separation for the other quartic families, O2-E2 on the whole list, O2-E3 beyond this
family, O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2SepLevelTwist

open Function Finset MvPolynomial
open O2MainConditional O2ListGA O2ListLevelTwist ConfluentSBKP MixedTwistedPole

noncomputable section

variable {K : Type*} [Field K]

/-! ## Injectivity of `γ ↦ sBKP^γ` up to scalars -/

/-- The bilinear form `x₂ (c x₇ + d) − (a x₇ + b)` of `γ`. -/
def bM (a b c d x₂ x₇ : K) : K := x₂ * (c * x₇ + d) - (a * x₇ + b)

/-- The bilinear form `y (a − c x₀) − (d x₀ − b)` of `γ⁻¹`. -/
def bN (a b c d y x₀ : K) : K := y * (-c * x₀ + a) - (d * x₀ - b)

/-- The slice point `(x₀, 0, x₂, 1, y, 2, y, x₇)`. -/
def slicePt (x₂ x₇ y x₀ : K) : Fin 8 → K := ![x₀, 0, x₂, 1, y, 2, y, x₇]

theorem eval_slicePt (a b c d x₂ x₇ y x₀ : K) :
    eval (slicePt x₂ x₇ y x₀) (sBKPγ (a, b, c, d)) = -(2 - y) * bM a b c d x₂ x₇ * bN a b c d y x₀ := by
  rw [eval_sBKPγ]
  simp only [slicePt, bM, bN, Matrix.cons_val]
  ring

theorem exists_bM_ne_zero {a b c d : K} (hγ : a * d - b * c ≠ 0) :
    ∃ p q : K, bM a b c d p q ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 := hcon 0 0
  have h2 := hcon 0 1
  simp only [bM] at h1 h2
  apply hγ
  have hb : b = 0 := by linear_combination -h1
  have ha : a = 0 := by linear_combination -h2 + h1
  rw [ha, hb]; ring

theorem bN_two {a b c d : K} (h1 : bN a b c d 0 0 = 0) (h2 : bN a b c d 1 0 = 0) :
    a * d - b * c = 0 := by
  simp only [bN] at h1 h2
  have hb : b = 0 := by linear_combination h1
  have ha : a = 0 := by linear_combination h2 - h1
  rw [ha, hb]; ring

theorem exists_bN_ne_zero {a b c d : K} (hγ : a * d - b * c ≠ 0) :
    ∃ y x₀ : K, (y = 0 ∨ y = 1) ∧ bN a b c d y x₀ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact hγ (bN_two (hcon 0 0 (Or.inl rfl)) (hcon 1 0 (Or.inr rfl)))

/-- `sBKP^γ ≠ 0` for invertible `γ`. -/
theorem sBKPγ_ne_zero [CharZero K] {a b c d : K} (hγ : a * d - b * c ≠ 0) :
    sBKPγ (a, b, c, d) ≠ 0 := by
  obtain ⟨p, q, hm⟩ := exists_bM_ne_zero hγ
  obtain ⟨y, x₀, hy, hn⟩ := exists_bN_ne_zero hγ
  intro h0
  have e := congrArg (MvPolynomial.eval (slicePt p q y x₀)) h0
  rw [eval_slicePt, map_zero] at e
  have h2y : -(2 - y) ≠ 0 := by rcases hy with rfl | rfl <;> norm_num
  exact mul_ne_zero (mul_ne_zero h2y hm) hn e

/-- **`κ sBKP^γ = sBKP^{γ'}` forces `γ' = l γ`.** -/
theorem sBKPγ_inj [CharZero K] {a b c d a' b' c' d' κ : K} (hγ : a * d - b * c ≠ 0)
    (hγ' : a' * d' - b' * c' ≠ 0) (hκ : κ ≠ 0)
    (h : C κ * sBKPγ (a, b, c, d) = sBKPγ (a', b', c', d')) :
    ∃ l : K, l ≠ 0 ∧ a' = l * a ∧ b' = l * b ∧ c' = l * c ∧ d' = l * d := by
  have H : ∀ x₂ x₇ y x₀ : K, y = 0 ∨ y = 1 →
      κ * (bM a b c d x₂ x₇ * bN a b c d y x₀) = bM a' b' c' d' x₂ x₇ * bN a' b' c' d' y x₀ := by
    intro x₂ x₇ y x₀ hy
    have e := congrArg (MvPolynomial.eval (slicePt x₂ x₇ y x₀)) h
    rw [map_mul, eval_C, eval_slicePt, eval_slicePt] at e
    have h2y : -(2 - y) ≠ 0 := by
      rcases hy with rfl | rfl <;> norm_num
    apply mul_left_cancel₀ h2y
    linear_combination e
  obtain ⟨p, q, hm⟩ := exists_bM_ne_zero hγ
  have hm' : bM a' b' c' d' p q ≠ 0 := by
    intro h0
    have hz : ∀ y x₀ : K, y = 0 ∨ y = 1 → bN a b c d y x₀ = 0 := fun y x₀ hy ↦ by
      have := H p q y x₀ hy
      rw [h0, zero_mul] at this
      exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hκ)).resolve_left hm
    exact hγ (bN_two (hz 0 0 (Or.inl rfl)) (hz 1 0 (Or.inr rfl)))
  set l := κ * bM a b c d p q / bM a' b' c' d' p q with hl
  have hN : ∀ y x₀ : K, y = 0 ∨ y = 1 → bN a' b' c' d' y x₀ = l * bN a b c d y x₀ := by
    intro y x₀ hy
    have := H p q y x₀ hy
    rw [hl, div_mul_eq_mul_div, eq_div_iff hm']
    linear_combination -this
  have e1 := hN 0 0 (Or.inl rfl)
  have e2 := hN 1 0 (Or.inr rfl)
  have e3 := hN 0 1 (Or.inl rfl)
  have e4 := hN 1 1 (Or.inr rfl)
  simp only [bN] at e1 e2 e3 e4
  have hb : b' = l * b := by linear_combination e1
  have ha : a' = l * a := by linear_combination e2 - e1
  have hd : d' = l * d := by linear_combination -e3 + e1
  have hc : c' = l * c := by linear_combination -e4 + e3 + e2 - e1
  refine ⟨l, ?_, ha, hb, hc, hd⟩
  rintro hl0
  apply hγ'
  rw [ha, hb, hc, hd, hl0]; ring

/-! ## Reversal, sign-homogeneity, checkerboard -/

/-- **`ρ(sBKP^γ) = −sBKP^γ`.** -/
theorem rename_gen_two_sBKPγ [Infinite K] (a b c d : K) :
    rename (Symmetry.gen 2) (sBKPγ (a, b, c, d)) = C (-1) * sBKPγ (a, b, c, d) := by
  refine MvPolynomial.funext fun f ↦ ?_
  rw [eval_rename, map_mul, eval_C, eval_sBKPγ, eval_sBKPγ]
  simp only [Function.comp_apply]
  simp [Symmetry.gen, Symmetry.genFun]
  ring

theorem eval_neg_sBKPγ (a b c d : K) (x : Fin 8 → K) :
    eval (fun j ↦ -x j) (sBKPγ (a, b, c, d)) = eval x (sBKPγ (a, -b, -c, d)) := by
  rw [eval_sBKPγ, eval_sBKPγ]; ring

/-- A sign-homogeneous `sBKP^γ` has `γ` diagonal or anti-diagonal. -/
theorem diag_or_anti_of_signHom [CharZero K] {a b c d : K} (hγ : a * d - b * c ≠ 0)
    (hs : SignHom (evalP (sBKPγ (a, b, c, d)))) : (b = 0 ∧ c = 0) ∨ (a = 0 ∧ d = 0) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨ε, hε⟩ := hs
  have e : C ε * sBKPγ (a, b, c, d) = sBKPγ (a, -b, -c, d) := MvPolynomial.funext fun x ↦ by
    rw [map_mul, eval_C, ← eval_neg_sBKPγ]
    exact (hε x).symm
  have hγ' : a * d - -b * -c ≠ 0 := by rw [neg_mul_neg]; exact hγ
  have hε0 : ε ≠ 0 := by
    rintro rfl
    rw [C_0, zero_mul] at e
    exact sBKPγ_ne_zero hγ' e.symm
  obtain ⟨l, -, ha, hb, hc, hd⟩ := sBKPγ_inj hγ hγ' hε0 e
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  by_cases hl : l = 1
  · subst hl
    left
    constructor
    · have : 2 * b = 0 := by linear_combination -hb
      exact (mul_eq_zero.mp this).resolve_left h2
    · have : 2 * c = 0 := by linear_combination -hc
      exact (mul_eq_zero.mp this).resolve_left h2
  · right
    have h1 : (1 - l) ≠ 0 := sub_ne_zero.mpr (Ne.symm hl)
    constructor
    · have : (1 - l) * a = 0 := by linear_combination ha
      exact (mul_eq_zero.mp this).resolve_left h1
    · have : (1 - l) * d = 0 := by linear_combination hd
      exact (mul_eq_zero.mp this).resolve_left h1

theorem twist_checkerboard_diag (a d : K) :
    twist checkerboard (evalP (sBKPγ (a, 0, 0, d))) = evalP (sBKPγ (a, 0, 0, d)) := by
  funext f
  simp only [twist, evalP, eval_sBKPγ]
  simp [checkerboard]
  ring

theorem twist_checkerboard_anti (b c : K) :
    twist checkerboard (evalP (sBKPγ (0, b, c, 0))) = fun f ↦ -1 * evalP (sBKPγ (0, b, c, 0)) f := by
  funext f
  simp only [twist, evalP, eval_sBKPγ]
  simp [checkerboard]
  ring

/-! ## Projective conjugacy and the declared classes -/

/-- `γ'` is conjugate to `γ` in `PGL₂`: `g⁻¹ γ g = l γ'`. -/
def PConj (γ γ' : K × K × K × K) : Prop :=
  ∃ g : K × K × K × K, gdet g ≠ 0 ∧ ∃ l : K, l ≠ 0 ∧
    gconj g γ = (l * γ'.1, l * γ'.2.1, l * γ'.2.2.1, l * γ'.2.2.2)

theorem gconj_one (γ : K × K × K × K) : gconj (1, 0, 0, 1) γ = γ := by
  obtain ⟨a, b, c, d⟩ := γ
  simp [gconj, gmul, gadj]

theorem gconj_smul (g : K × K × K × K) (l a b c d : K) :
    gconj g (l * a, l * b, l * c, l * d) =
      (l * (gconj g (a, b, c, d)).1, l * (gconj g (a, b, c, d)).2.1,
        l * (gconj g (a, b, c, d)).2.2.1, l * (gconj g (a, b, c, d)).2.2.2) := by
  obtain ⟨u, v, w, z⟩ := g
  simp only [gconj, gmul, gadj, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem pConj_refl (γ : K × K × K × K) : PConj γ γ :=
  ⟨(1, 0, 0, 1), by simp [gdet], 1, one_ne_zero, by rw [gconj_one]; simp⟩

/-- Conjugating a member of the class keeps it in the class. -/
theorem pConj_gconj {γ γ₂ : K × K × K × K} (h : PConj γ γ₂) {g : K × K × K × K}
    (hg : gdet g ≠ 0) : PConj γ (gconj g γ₂) := by
  obtain ⟨g₁, hg₁, l, hl, e⟩ := h
  refine ⟨gmul g₁ g, by rw [gdet_gmul]; exact mul_ne_zero hg₁ hg, l, hl, ?_⟩
  rw [gconj_gmul, e, gconj_smul]

theorem pConj_smul {γ : K × K × K × K} {a b c d : K} (h : PConj γ (a, b, c, d)) {k : K}
    (hk : k ≠ 0) : PConj γ (k * a, k * b, k * c, k * d) := by
  obtain ⟨g, hg, l, hl, e⟩ := h
  refine ⟨g, hg, l / k, div_ne_zero hl hk, ?_⟩
  rw [e]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp

/-- The level twists in the projective conjugacy class of `γ`. -/
def ConjFamily (γ : K × K × K × K) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ γ₂ : K × K × K × K, gdet γ₂ ≠ 0 ∧ PConj γ γ₂ ∧ R = sBKPγ γ₂

/-- The common orbit of `sBKP^γ` consists of multiples of `sBKP^{g⁻¹γg}`. -/
theorem comOrbit_sBKPγ [Infinite K] {γ : K × K × K × K} {P : MvPolynomial (Fin 8) K}
    (h : ComOrbit (sBKPγ γ) P) :
    ∃ κ : K, κ ≠ 0 ∧ ∃ g : K × K × K × K, gdet g ≠ 0 ∧ P = C κ * sBKPγ (gconj g γ) := by
  obtain ⟨κ, hκ, e, g, hg, rfl⟩ := h
  obtain ⟨a, b, c, d⟩ := γ
  cases e with
  | false =>
    refine ⟨κ * gdet g ^ 2, mul_ne_zero hκ (pow_ne_zero 2 hg), g, hg, ?_⟩
    rw [Bool.cond_false, cubePull_sBKPγ, ← mul_assoc, ← C_mul]
  | true =>
    refine ⟨κ * -1 * gdet g ^ 2, mul_ne_zero (mul_ne_zero hκ (by norm_num)) (pow_ne_zero 2 hg),
      g, hg, ?_⟩
    rw [Bool.cond_true, rename_gen_two_sBKPγ, cubePull_C_mul, cubePull_sBKPγ, ← mul_assoc,
      ← C_mul, ← mul_assoc, ← C_mul]

theorem polyMA_C_mul_sBKPγ (κ : K) (γ : K × K × K × K) : PolyMA (C κ * sBKPγ γ) :=
  fun v ↦ (degreeOf_C_mul_le _ v _).trans (polyMA_sBKPγ γ v)

/-- **The conjugacy family is twist-closed.** -/
theorem twistClosed_conjFamily [CharZero K] (γ : K × K × K × K) :
    TwistClosed (ConjFamily γ) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rintro R P P' ⟨γ₂, hγ₂, hc, rfl⟩ hRP - ⟨ε, hε⟩ hP' he
  obtain ⟨κ, hκ, g, hg, rfl⟩ := comOrbit_sBKPγ hRP
  set γ₃ := gconj g γ₂ with hγ₃
  have hd3 : gdet γ₃ ≠ 0 := by rw [hγ₃, gdet_gconj]; exact mul_ne_zero (pow_ne_zero 2 hg) hγ₂
  have hmem : ConjFamily γ (sBKPγ γ₃) := ⟨γ₃, hd3, pConj_gconj hc hg, rfl⟩
  obtain ⟨a, b, c, d⟩ := γ₃
  have hd : a * d - b * c ≠ 0 := hd3
  have hs : SignHom (evalP (sBKPγ (a, b, c, d))) := ⟨ε, fun f ↦ by
    have := hε f
    simp only [evalP, map_mul, eval_C] at this ⊢
    apply mul_left_cancel₀ hκ
    linear_combination this⟩
  have hev : evalP (C κ * sBKPγ (a, b, c, d)) = fun f ↦ κ * evalP (sBKPγ (a, b, c, d)) f := by
    funext f; simp [evalP]
  have htw : ∀ Q : (Fin 8 → K) → K, twist checkerboard (fun f ↦ κ * Q f) =
      fun f ↦ κ * twist checkerboard Q f := fun Q ↦ rfl
  rcases diag_or_anti_of_signHom hd hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨_, hmem, κ, hκ, false, (1, 0, 0, 1), by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_id (polyMA_sBKPγ _)]
    refine MvPolynomial.funext fun x ↦ ?_
    have := congrFun he x
    rw [hev, htw, twist_checkerboard_diag] at this
    simpa [evalP] using this
  · refine ⟨_, hmem, -κ, neg_ne_zero.mpr hκ, false, (1, 0, 0, 1), by simp [gdet], ?_⟩
    rw [Bool.cond_false, cubePull_id (polyMA_sBKPγ _)]
    refine MvPolynomial.funext fun x ↦ ?_
    have := congrFun he x
    rw [hev, htw, twist_checkerboard_anti] at this
    simp only [evalP] at this
    rw [this, map_mul, eval_C]
    ring

/-- A nonzero scalar multiple is declared equivalent. -/
theorem u0DeclEquiv_C_mul {S : MvPolynomial (Fin 8) K} (hS : PolyMA S) {k : K} (hk : k ≠ 0) :
    U0DeclEquiv (evalP S) (evalP (C k * S)) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hS,
    multiAffine_evalP (fun v ↦ (degreeOf_C_mul_le _ v _).trans (hS v)),
    Or.inl ⟨k, hk, by funext f; simp [evalP]⟩⟩

/-- **O2-E1 for the Schwarzian BKP class**: two level twists are declared equivalent iff their
twisting maps are conjugate in `PGL₂`. -/
theorem u0DeclEquiv_sBKPγ_iff [IsAlgClosed K] [CharZero K] {γ γ' : K × K × K × K}
    (hγ : gdet γ ≠ 0) (hγ' : gdet γ' ≠ 0) :
    U0DeclEquiv (evalP (sBKPγ γ)) (evalP (sBKPγ γ')) ↔ PConj γ γ' := by
  have : Infinite K := IsAlgClosed.instInfinite
  constructor
  · intro h
    obtain ⟨R, ⟨γ₂, hγ₂, hc, rfl⟩, hRo⟩ := comOrbitSet_of_u0DeclEquiv
      (𝓡 := ConjFamily γ) (fun R ⟨γ₂, _, _, e⟩ ↦ e ▸ polyMA_sBKPγ γ₂) (twistClosed_conjFamily γ)
      ⟨γ, hγ, pConj_refl γ, rfl⟩ h
    obtain ⟨κ, hκ, g, hg, e⟩ := comOrbit_sBKPγ hRo
    have hc' := pConj_gconj hc hg
    have hd3 : gdet (gconj g γ₂) ≠ 0 := by
      rw [gdet_gconj]; exact mul_ne_zero (pow_ne_zero 2 hg) hγ₂
    generalize gconj g γ₂ = γ₃ at hc' hd3 e
    obtain ⟨a, b, c, d⟩ := γ₃
    obtain ⟨a', b', c', d'⟩ := γ'
    obtain ⟨l, hl, ha, hb, hc, hd⟩ := sBKPγ_inj hd3 hγ' hκ e.symm
    subst ha hb hc hd
    exact pConj_smul hc' hl
  · rintro ⟨g, hg, l, hl, e⟩
    have h1 := (declared_cubePull_of_poleRich (polyMA_sBKPγ γ) (poleRich_sBKPγ hγ) hg).1
    obtain ⟨a', b', c', d'⟩ := γ'
    rw [cubePull_sBKPγ, e, sBKPγ_smul, ← mul_assoc, ← C_mul] at h1
    have hk : gdet g ^ 2 * l ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hg) (pow_ne_zero 2 hl)
    exact Relation.EqvGen.trans _ _ _ h1
      (Relation.EqvGen.symm _ _ (u0DeclEquiv_C_mul (polyMA_sBKPγ _) hk))

/-- Trace of a conjugate. -/
theorem trace_gconj (g γ : K × K × K × K) :
    (gconj g γ).1 + (gconj g γ).2.2.2 = gdet g * (γ.1 + γ.2.2.2) := by
  obtain ⟨a, b, c, d⟩ := γ
  obtain ⟨u, v, w, z⟩ := g
  simp only [gconj, gmul, gadj, gdet]
  ring

/-- Conjugacy of scalings: `x ↦ λx` and `x ↦ λ'x` are conjugate iff `λ' = λ^{±1}`. -/
theorem pConj_scaling_iff {p₁ p₂ : K} (h₁ : p₁ ≠ 0) (h₂ : p₂ ≠ 0) :
    PConj (p₁, 0, 0, 1) (p₂, 0, 0, 1) ↔ p₁ = p₂ ∨ p₁ * p₂ = 1 := by
  constructor
  · rintro ⟨g, hg, l, hl, e⟩
    have t := trace_gconj g (p₁, 0, 0, 1)
    have dt := gdet_gconj g (p₁, 0, 0, 1)
    rw [e] at t dt
    set D := gdet g with hD
    simp only [gdet] at t dt
    have key : D ^ 2 * ((p₁ - p₂) * (p₁ * p₂ - 1)) = 0 := by
      linear_combination (-(D * (p₁ + 1) + l * (p₂ + 1)) * p₂) * t + (p₂ + 1) ^ 2 * dt
    rcases mul_eq_zero.mp ((mul_eq_zero.mp key).resolve_left (pow_ne_zero 2 hg)) with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  · rintro (rfl | h)
    · exact pConj_refl _
    · refine ⟨(0, 1, 1, 0), by simp [gdet], -p₁, neg_ne_zero.mpr h₁, ?_⟩
      simp only [gconj, gmul, gadj, Prod.mk.injEq]
      refine ⟨by linear_combination h, by ring, by ring, by ring⟩

/-- `BKP_μ` is declared equivalent to `sBKP^{μ²x}`. -/
theorem u0DeclEquiv_BKPmu_sBKPγ {μ : K} (hμ : μ ≠ 0) :
    U0DeclEquiv (twist (weightChar μ) (schwarzianBKP (K := K))) (evalP (sBKPγ (μ ^ 2, 0, 0, 1))) := by
  rw [← evalP_sBKPγ_scaling]
  exact Relation.EqvGen.symm _ _ (u0DeclEquiv_C_mul (polyMA_sBKPγ _) (pow_ne_zero 4 hμ))

/-- **O2-E1 for the lattice-torus orbit of Schwarzian BKP**: `BKP_s` and `BKP_t` are declared
equivalent iff `s² = t²` or `s² t² = 1`. -/
theorem u0DeclEquiv_BKPmu_iff [IsAlgClosed K] [CharZero K] {s t : K} (hs : s ≠ 0) (ht : t ≠ 0) :
    U0DeclEquiv (twist (weightChar s) (schwarzianBKP (K := K)))
        (twist (weightChar t) (schwarzianBKP (K := K))) ↔ s ^ 2 = t ^ 2 ∨ s ^ 2 * t ^ 2 = 1 := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have hd : ∀ x : K, x ≠ 0 → gdet ((x, 0, 0, 1) : K × K × K × K) ≠ 0 := fun x hx ↦ by
    simpa [gdet] using hx
  rw [← pConj_scaling_iff hs2 ht2, ← u0DeclEquiv_sBKPγ_iff (hd _ hs2) (hd _ ht2)]
  have es := u0DeclEquiv_BKPmu_sBKPγ hs
  have et := u0DeclEquiv_BKPmu_sBKPγ ht
  constructor
  · intro h
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ es)
      (Relation.EqvGen.trans _ _ _ h et)
  · intro h
    exact Relation.EqvGen.trans _ _ _ es
      (Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ et))

/-- **No `BKP_t` is declared equivalent to a confluent rule `sBKP_c`, `c ≠ 0`.** -/
theorem not_u0DeclEquiv_BKPmu_sBKPc [IsAlgClosed K] [CharZero K] {t c : K} (ht : t ≠ 0)
    (hc : c ≠ 0) :
    ¬ U0DeclEquiv (twist (weightChar t) (schwarzianBKP (K := K))) (evalP (sBKPc c)) := by
  intro h
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have h' := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (u0DeclEquiv_BKPmu_sBKPγ ht)) h
  rw [← sBKPγ_transl] at h'
  obtain ⟨g, hg, l, hl, e⟩ := (u0DeclEquiv_sBKPγ_iff (by simpa [gdet] using ht2)
    (by simp [gdet])).mp h'
  have t' := trace_gconj g (t ^ 2, 0, 0, 1)
  have dt := gdet_gconj g (t ^ 2, 0, 0, 1)
  rw [e] at t' dt
  set D := gdet g with hD
  simp only [gdet] at t' dt
  -- `(t² − 1)² = 0`, so `t² = 1` and the conjugate is a scalar
  have key : D ^ 2 * (t ^ 2 - 1) ^ 2 = 0 := by
    linear_combination -(D * (t ^ 2 + 1) + 2 * l) * t' + 4 * dt
  have h1 : t ^ 2 = 1 := by
    have := (mul_eq_zero.mp key).resolve_left (pow_ne_zero 2 hg)
    have := (pow_eq_zero_iff (n := 2) two_ne_zero).mp this
    linear_combination this
  clear_value D
  obtain ⟨u, v, w, z⟩ := g
  simp only [gconj, gmul, gadj, Prod.mk.injEq, h1] at e
  obtain ⟨e1, e2, e3, e4⟩ := e
  have : l * c = 0 := by linear_combination -e2
  exact hc ((mul_eq_zero.mp this).resolve_left hl)

/-- **O2-E3 for the Schwarzian BKP class**: every level twist `sBKP^γ` is `U0PtEquiv` to Schwarzian
BKP (lattice steps merge all declared classes of the family into one pt class). -/
theorem u0PtEquiv_sBKPγ [IsAlgClosed K] [CharZero K] {γ : K × K × K × K} (hγ : gdet γ ≠ 0) :
    U0PtEquiv schwarzianBKP (evalP (sBKPγ γ)) := by
  have : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨h, hh, s, hs, hN⟩ := exists_gconj_normal hγ
  have hd : gdet (gconj h γ) ≠ 0 := by
    rw [gdet_gconj]; exact mul_ne_zero (pow_ne_zero 2 hh) hγ
  have e1 : U0DeclEquiv (evalP (sBKPγ γ)) (evalP (sBKPγ (gconj h γ))) :=
    (u0DeclEquiv_sBKPγ_iff hγ hd).mpr (pConj_gconj (pConj_refl γ) hh)
  refine Relation.EqvGen.trans _ _ _ ?_ (Relation.EqvGen.symm _ _ e1.toPt)
  rcases hN with ⟨μ, hμ, e⟩ | ⟨τ, e⟩
  · rw [e, sBKPγ_smul]
    refine Relation.EqvGen.trans _ _ _ (u0PtEquiv_schwarzianBKP_torus hμ) ?_
    refine Relation.EqvGen.trans _ _ _ (u0DeclEquiv_BKPmu_sBKPγ hμ).toPt ?_
    exact (u0DeclEquiv_C_mul (polyMA_sBKPγ _) (pow_ne_zero 2 hs)).toPt
  · rw [e, sBKPγ_smul, sBKPγ_transl]
    exact Relation.EqvGen.trans _ _ _ (u0PtEquiv_sBKPc two_ne_zero τ)
      (u0DeclEquiv_C_mul (polyMA_sBKPc τ) (pow_ne_zero 2 hs)).toPt

end

end IntegrableSystems.CubeType.O2SepLevelTwist
