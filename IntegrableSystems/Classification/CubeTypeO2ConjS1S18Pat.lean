module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1PolarRel
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm48Gen

/-!
# S1.8: shared per-pattern machinery for the pair-level Props (O2F-86a … 86d)

Tools for `FirstPairConst`, `FirstPairMob` (O2F-86a/b, lane L17) and `SecondPairConst`,
`SecondPairMob` (O2F-86c/d) of `docs/formalization/o2-conjS-S18-tickets.md` §3.

* Function-level forms: `s18bilV` (`bil`), `s18aV` (`aForm`), `s18c0V` (`c0Z`), `s18u3V` (`u3Form`),
  with `evalP` and `MvPolynomial.map` lemmas, and multiaffinity of the upper rules of the four pairs.
* `s18polarRel`: the first pair `PolarCons (bRule l e κ) (bil κ′) (X₇·aForm μ p J)`, mapped to a field
  `F`, at a point `z` with nonzero lower slopes and lower tops `τ`: the cleared equality of the tops of
  upper faces `0` and `j`, `K′(u₀)·𝒜(u_j) = K′(u_j)·𝒜(u₀)`.
* `s18pairRel`: the same for `PairCons (bRule l e κ) Pup` with a multiaffine `Pup` and a
  function-level form `Q` of `Pup` that does not see the slot `7` value in its `X₇`-free part.
* `s18coeff_mon`: coefficient extraction in `K[x, y, t]` for polynomials written as sums of
  `C r * s18mon a b c`.

Not claimed: any of the Props 86a–86d.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2PairTable O2PairTower O2Thm12Pair
open SymmetricOctic (lowerVecVal)

noncomputable section

section Ring

variable {R : Type*} [CommRing R]

/-- `bil κ` at a vertex vector. -/
def s18bilV (κ : Fin 2 → Fin 2 → R) (v : Fin 8 → R) : R :=
  (v 4 - v 6) * (κ 0 0 * (v 1 - v 3) + κ 1 0 * (v 2 - v 3)) +
    (v 5 - v 6) * (κ 0 1 * (v 1 - v 3) + κ 1 1 * (v 2 - v 3))

/-- `aForm μ p J` at a vertex vector. -/
def s18aV (μ : Fin 4 → R) (p : R) (J : Fin 2 → Fin 2 → R) (v : Fin 8 → R) : R :=
  (v 6 - p * v 0) * t48linV μ v + (μ 2 + μ 3) * (v 4 - v 6) * (v 5 - v 6) + s18bilV J v

/-- `c0Z κt` at a vertex vector. -/
def s18c0V (κt : Fin 2 → Fin 2 → R) (v : Fin 8 → R) : R :=
  (κt 0 0 * (v 1 - v 3) + κt 1 0 * (v 2 - v 3)) * (v 5 * (v 4 - v 6)) +
    (κt 0 1 * (v 1 - v 3) + κt 1 1 * (v 2 - v 3)) * (v 4 * (v 5 - v 6))

/-- `u3Form p₁ p₂ μ J Kd` at a vertex vector. -/
def s18u3V (p₁ p₂ : R) (μ : Fin 4 → R) (J Kd : Fin 2 → Fin 2 → R) (v : Fin 8 → R) : R :=
  (v 6 - p₁ * v 0) * (p₂ * (-μ 0 - μ 1) * (v 1 - v 3) * (v 2 - v 3) + s18bilV Kd v)
    + (v 1 - v 3) * (v 2 - v 3) *
      (-(p₂ * (J 0 0 + J 1 0)) * (v 4 - v 6) + -(p₂ * (J 0 1 + J 1 1)) * (v 5 - v 6))
    + (v 4 - v 6) * (v 5 - v 6) *
      ((Kd 0 0 + Kd 0 1) * (v 1 - v 3) + (Kd 1 0 + Kd 1 1) * (v 2 - v 3))

end Ring

variable {K : Type*} [Field K]

/-! ## Evaluation, change of field, multiaffinity -/

section Eval

variable (l μ : Fin 4 → K) (e : Fin 3 → K) (p p₁ p₂ : K) (κ J Kd : Fin 2 → Fin 2 → K) (v : Fin 8 → K)

theorem s18evalP_bil : evalP (bil κ) v = s18bilV κ v := by
  simp [evalP, bil, linD, s18bilV]

theorem s18evalP_aForm : evalP (aForm μ p J) v = s18aV μ p J v := by
  simp [evalP, aForm, lamF, bil, linD, s18aV, s18bilV, t48linV]

theorem s18evalP_c0Z : evalP (c0Z κ) v = s18c0V κ v := by
  simp [evalP, c0Z, s18c0V]

theorem s18evalP_u3Form : evalP (u3Form p₁ p₂ μ J Kd) v = s18u3V p₁ p₂ μ J Kd v := by
  simp [evalP, u3Form, bil, linD, s18u3V, s18bilV]

theorem s18multiAffine_bil : MultiAffine (evalP (bil κ)) := by
  intro f i y
  fin_cases i <;> simp [s18evalP_bil, s18bilV] <;> ring

theorem s18multiAffine_x7aForm : MultiAffine (evalP (X 7 * aForm μ p J)) := by
  intro f i y
  fin_cases i <;> simp [evalP, aForm, lamF, bil, linD] <;> ring

theorem s18multiAffine_c0 : MultiAffine (evalP (X 7 * aForm μ 0 J + c0Z κ)) := by
  intro f i y
  fin_cases i <;>
    simp [evalP, aForm, lamF, bil, linD, c0Z] <;> ring

theorem s18multiAffine_u3 :
    MultiAffine (evalP ((X 7 - C p₂ * X 3) * aForm μ p₁ J + u3Form p₁ p₂ μ J Kd)) := by
  intro f i y
  fin_cases i <;>
    simp [evalP, aForm, lamF, bil, linD, u3Form] <;> ring

variable {F : Type*} [Field F] (f : K →+* F)

theorem s18map_bRule :
    MvPolynomial.map f (bRule l e κ) = bRule (f ∘ l) (f ∘ e) (fun a b ↦ f (κ a b)) := by
  simp [bRule]

theorem s18map_bil : MvPolynomial.map f (bil κ) = bil (fun a b ↦ f (κ a b)) := by
  simp [bil, linD]

theorem s18map_aForm : MvPolynomial.map f (aForm μ p J) = aForm (f ∘ μ) (f p) (fun a b ↦ f (J a b)) := by
  simp [aForm, lamF, bil, linD]

theorem s18map_c0Z : MvPolynomial.map f (c0Z κ) = c0Z (fun a b ↦ f (κ a b)) := by
  simp [c0Z]

theorem s18map_u3Form : MvPolynomial.map f (u3Form p₁ p₂ μ J Kd) =
    u3Form (f p₁) (f p₂) (f ∘ μ) (fun a b ↦ f (J a b)) (fun a b ↦ f (Kd a b)) := by
  simp [u3Form, bil, linD]

end Eval

/-! ## The relations at a point -/

/-- `PolarCons` survives a change of coefficient field. -/
theorem s18polarCons_map {F : Type*} [Field F] (f : K →+* F) {Plo U0 U1 : MvPolynomial (Fin 8) K}
    (h : PolarCons Plo U0 U1) :
    PolarCons (MvPolynomial.map f Plo) (MvPolynomial.map f U0) (MvPolynomial.map f U1) := by
  intro j
  rw [t48tab_mapP, t48tab_mapP, t48tab_mapP, ← map_upperBV2, ← map_upperBV2, ← map_upperAV2,
    ← map_upperAV2, ← map_mul, ← map_mul, ← map_sub, h j, map_zero]

/-- `PairCons` survives a change of coefficient field. -/
theorem s18pairCons_map {F : Type*} [Field F] (f : K →+* F) {Plo Pup : MvPolynomial (Fin 8) K}
    (h : PairCons Plo Pup) : PairCons (MvPolynomial.map f Plo) (MvPolynomial.map f Pup) := by
  intro j
  rw [t48tab_mapP, t48tab_mapP, ← map_crossPolyV2, h j, map_zero]

/-- The pair `(0, j)` of `PolarCons` at a point with nonzero lower slopes. -/
theorem s18polarRel0 {Plo U0 U1 : MvPolynomial (Fin 8) K} (hlo : MultiAffine (evalP Plo))
    (h0 : MultiAffine (evalP U0)) (h1 : MultiAffine (evalP U1)) (h : PolarCons Plo U0 U1)
    (z : Fin 11 → K) (j : Fin 4) (hi : ∀ k, lowA (evalP Plo) z (upLow 0 k) ≠ 0)
    (hj : ∀ k, lowA (evalP Plo) z (upLow j k) ≠ 0) :
    evalP U0 (upVec (evalP Plo) z 0 0) *
        (evalP U1 (upVec (evalP Plo) z j 1) - evalP U1 (upVec (evalP Plo) z j 0)) =
      evalP U0 (upVec (evalP Plo) z j 0) *
        (evalP U1 (upVec (evalP Plo) z 0 1) - evalP U1 (upVec (evalP Plo) z 0 0)) := by
  have hX := h j
  have h' := congrArg (MvPolynomial.eval z) hX
  rw [map_sub, map_mul, map_mul, map_zero] at h'
  have eB := fun k ↦ t48eval_upperBV2 (evalP Plo) (evalP U0) z k
  have eA := fun k ↦ t48eval_upperAV2 (evalP Plo) (evalP U1) z k
  simp only [show (fun S ↦ evalP Plo (boolVec S)) = tab Plo from rfl,
    show (fun S ↦ evalP U0 (boolVec S)) = tab U0 from rfl,
    show (fun S ↦ evalP U1 (boolVec S)) = tab U1 from rfl] at eB eA
  rw [eB 0, eB j, eA 0, eA j, upperBG2_eq hlo h0 z 0 hi, upperBG2_eq hlo h0 z j hj,
    upperAG2_eq hlo h1 z 0 hi, upperAG2_eq hlo h1 z j hj] at h'
  have hd : ∀ k, (∀ m, lowA (evalP Plo) z (upLow k m) ≠ 0) → dProd (evalP Plo) z k ≠ 0 :=
    fun k hk ↦ by
      have := hk 0; have := hk 1; have := hk 2
      simp only [dProd]; positivity
  have hdd : dProd (evalP Plo) z 0 * dProd (evalP Plo) z j ≠ 0 := mul_ne_zero (hd 0 hi) (hd j hj)
  apply mul_left_cancel₀ hdd
  linear_combination h'

/-- The pair `(0, j)` of `PairCons` at a point with nonzero lower slopes. -/
theorem s18pairRel0 {Plo Pup : MvPolynomial (Fin 8) K} (hlo : MultiAffine (evalP Plo))
    (hup : MultiAffine (evalP Pup)) (h : PairCons Plo Pup)
    (z : Fin 11 → K) (j : Fin 4) (hi : ∀ k, lowA (evalP Plo) z (upLow 0 k) ≠ 0)
    (hj : ∀ k, lowA (evalP Plo) z (upLow j k) ≠ 0) :
    evalP Pup (upVec (evalP Plo) z 0 0) *
        (evalP Pup (upVec (evalP Plo) z j 1) - evalP Pup (upVec (evalP Plo) z j 0)) =
      evalP Pup (upVec (evalP Plo) z j 0) *
        (evalP Pup (upVec (evalP Plo) z 0 1) - evalP Pup (upVec (evalP Plo) z 0 0)) :=
  s18polarRel0 hlo hup hup (fun j ↦ h j) z j hi hj

/-- **First pair at a point.** `PolarCons (bRule l e κ) (bil κ′) (X₇·aForm μ p J)`, mapped to `F`, at
`z` with nonzero lower slopes and lower tops `τ`: `K′(u₀)·𝒜(u_j) = K′(u_j)·𝒜(u₀)`. -/
theorem s18polarRel {F : Type*} [Field F] (f : K →+* F) {l μ : Fin 4 → K} {e : Fin 3 → K} {p : K}
    {κ κ' J : Fin 2 → Fin 2 → K}
    (h : PolarCons (bRule l e κ) (bil κ') (X 7 * aForm μ p J)) (z : Fin 11 → F) (τ : Fin 4 → F)
    (hlin : ∀ ℓ, t48linV (f ∘ l) (lowerVecVal z 0 ℓ) ≠ 0)
    (hτ : ∀ ℓ, t48SV (f ∘ l) (f ∘ e) (fun a b ↦ f (κ a b)) (lowerVecVal z 0 ℓ) =
      τ ℓ * t48linV (f ∘ l) (lowerVecVal z 0 ℓ)) (j : Fin 4) :
    s18bilV (fun a b ↦ f (κ' a b)) (t48upv z τ 0) *
        s18aV (f ∘ μ) (f p) (fun a b ↦ f (J a b)) (t48upv z τ j) =
      s18bilV (fun a b ↦ f (κ' a b)) (t48upv z τ j) *
        s18aV (f ∘ μ) (f p) (fun a b ↦ f (J a b)) (t48upv z τ 0) := by
  have hm := s18polarCons_map f h
  rw [s18map_bRule, s18map_bil, map_mul, MvPolynomial.map_X, s18map_aForm] at hm
  have hlow : ∀ i k, lowA (evalP (bRule (f ∘ l) (f ∘ e) (fun a b ↦ f (κ a b)))) z (upLow i k) ≠ 0 :=
    fun i k ↦ by rw [t48lowA_bRule]; exact hlin _
  have key := s18polarRel0 (multiAffine_bRule _ _ _) (s18multiAffine_bil _) (s18multiAffine_x7aForm _ _ _)
    hm z j (hlow 0) (hlow j)
  simp only [t48upVec_eq z τ hlin hτ, evalP_mul, s18evalP_bil, s18evalP_aForm] at key
  have e7 : ∀ (v : Fin 8 → F) (c : F), s18bilV (fun a b ↦ f (κ' a b)) (update v 7 c) =
      s18bilV (fun a b ↦ f (κ' a b)) v := fun v c ↦ by simp [s18bilV, update]
  have e8 : ∀ (v : Fin 8 → F) (c : F), s18aV (f ∘ μ) (f p) (fun a b ↦ f (J a b)) (update v 7 c) =
      s18aV (f ∘ μ) (f p) (fun a b ↦ f (J a b)) v := fun v c ↦ by
    simp [s18aV, s18bilV, t48linV, update]
  simp only [e7, e8, evalP, eval_X, update_self] at key
  linear_combination key

/-! ## Coefficients in `K[x, y, t]` -/

/-- The monomial `x^a y^b t^c`. -/
def s18mon (a b c : ℕ) : MvPolynomial (Fin 3) K := X 0 ^ a * X 1 ^ b * X 2 ^ c

/-- The exponent of `x^a y^b t^c`. -/
def s18exp (a b c : ℕ) : Fin 3 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

theorem s18mon_eq (a b c : ℕ) : (s18mon a b c : MvPolynomial (Fin 3) K) = monomial (s18exp a b c) 1 := by
  simp [s18mon, s18exp, X_pow_eq_monomial, monomial_mul]

theorem s18exp_inj {a b c a' b' c' : ℕ} : s18exp a b c = s18exp a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    have h2 := congrArg (· 2) h
    simp [s18exp, Finsupp.single_apply] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

theorem s18coeff_mon (a b c a' b' c' : ℕ) (r : K) :
    (C r * s18mon a' b' c' : MvPolynomial (Fin 3) K).coeff (s18exp a b c) = if a' = a ∧ b' = b ∧ c' = c then r else 0 := by
  rw [s18mon_eq, C_mul_monomial, mul_one, coeff_monomial]
  by_cases h : a' = a ∧ b' = b ∧ c' = c
  · rw [if_pos h, if_pos (s18exp_inj.mpr h)]
  · rw [if_neg h, if_neg (fun h' ↦ h (s18exp_inj.mp h'))]

end

end IntegrableSystems.CubeType.O2ConjS1
