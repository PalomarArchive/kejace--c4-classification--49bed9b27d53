module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1PolarRel
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18

/-!
# S1.8, second pair: the pair cross polynomial as homogenized tops (O2F-86c/d infra)

Pair-level Props 86c, 86d of `docs/formalization/o2-conjS-S18-tickets.md` (`SecondPairConst`,
`SecondPairMob`). The lower rule is a §40 rule `bRule l e κ`; its lower face `c` has the homogeneous
top `(n_c : d_c) = (S_c : λ_c)` (`sp2n`, `sp2d`, polynomials in the eleven data `X₀ … X₁₀`). The
upper rule enters only through its homogenized values on the upper faces.

* **`sp2_cross`**: if `Bf i`, `Af i` are polynomials whose values at every point with all four
  lower slopes nonzero are the cleared upper constant term and slope of face `i`, then
  `crossPolyV2 (tab (bRule l e κ)) (tab Pup) i j = Bf i·Af j − Bf j·Af i` as polynomials. The
  right side can then be evaluated anywhere, in particular on the hyperplanes `λ_c = 0` where a
  lower top is infinite (the "poles" of the paper become exact evaluations).
* `sp2C`, `sp2A`: the homogenized `C₀ = c0Z β` and `𝒜 = aForm μ 0 J` in the three level-two
  slots; **`sp2_cross_const`**: the formula for the constant exit,
  `Pup = X₇·aForm μ 0 J + c0Z β`.

Not claimed: `SecondPairConst`, `SecondPairMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2PairTable O2PairTower O2Thm12Pair
open SymmetricOctic (lowerVecVal)

noncomputable section

section Ring

variable {R : Type*} [CommRing R]

/-- The homogenized `C₀ = c0Z β` on an upper face: slots `0 … 3` are `v`, slots `4, 5, 6` are the
pairs `(n_k : d_k)`. -/
def sp2C (β : Fin 2 → Fin 2 → R) (v : Fin 4 → R) (n d : Fin 3 → R) : R :=
  (β 0 0 * (v 1 - v 3) + β 1 0 * (v 2 - v 3) + (β 0 1 * (v 1 - v 3) + β 1 1 * (v 2 - v 3))) *
      (n 0 * n 1 * d 2) -
    (β 0 0 * (v 1 - v 3) + β 1 0 * (v 2 - v 3)) * (d 0 * n 1 * n 2) -
    (β 0 1 * (v 1 - v 3) + β 1 1 * (v 2 - v 3)) * (n 0 * d 1 * n 2)

/-- The homogenized `𝒜 = aForm μ 0 J` on an upper face. -/
def sp2A (μ : Fin 4 → R) (J : Fin 2 → Fin 2 → R) (v : Fin 4 → R) (n d : Fin 3 → R) : R :=
  (μ 0 * (v 1 - v 3) + μ 1 * (v 2 - v 3)) * (d 0 * d 1 * n 2) + (μ 2 + μ 3) * (n 0 * n 1 * d 2) -
    μ 3 * (n 0 * d 1 * n 2) - μ 2 * (d 0 * n 1 * n 2) +
    (J 0 0 * (v 1 - v 3) + J 1 0 * (v 2 - v 3)) * (n 0 * d 1 * d 2 - d 0 * d 1 * n 2) +
    (J 0 1 * (v 1 - v 3) + J 1 1 * (v 2 - v 3)) * (d 0 * n 1 * d 2 - d 0 * d 1 * n 2)

theorem map_sp2C {S : Type*} [CommRing S] (φ : R →+* S) (β : Fin 2 → Fin 2 → R) (v : Fin 4 → R)
    (n d : Fin 3 → R) :
    φ (sp2C β v n d) = sp2C (fun a b ↦ φ (β a b)) (φ ∘ v) (φ ∘ n) (φ ∘ d) := by
  simp [sp2C]

theorem map_sp2A {S : Type*} [CommRing S] (φ : R →+* S) (μ : Fin 4 → R) (J : Fin 2 → Fin 2 → R)
    (v : Fin 4 → R) (n d : Fin 3 → R) :
    φ (sp2A μ J v n d) = sp2A (φ ∘ μ) (fun a b ↦ φ (J a b)) (φ ∘ v) (φ ∘ n) (φ ∘ d) := by
  simp [sp2A]

theorem map_lowerVecVal {S : Type*} [CommRing S] (φ : R →+* S) (z : Fin 11 → R) (c : R)
    (ℓ : Fin 4) : φ ∘ lowerVecVal z c ℓ = lowerVecVal (φ ∘ z) (φ c) ℓ := by
  fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]

theorem map_t48wv {S : Type*} [CommRing S] (φ : R →+* S) (z : Fin 11 → R) (i : Fin 4) :
    φ ∘ t48wv z i = t48wv (φ ∘ z) i := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [t48wv]

end Ring

variable {K : Type*} [Field K]

/-! ## Lower data as polynomials in the eleven data -/

/-- The lower slope `λ_c` of lower face `c` (a linear form in `X₀ … X₁₀`). -/
def sp2d (l : Fin 4 → K) (c : Fin 4) : MvPolynomial (Fin 11) K :=
  t48linV (C ∘ l) (lowerVecVal (X : Fin 11 → MvPolynomial (Fin 11) K) 0 c)

/-- The numerator `S_c` of the lower top `S_c/λ_c` of lower face `c`. -/
def sp2n (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) (c : Fin 4) :
    MvPolynomial (Fin 11) K :=
  t48SV (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) (lowerVecVal (X : Fin 11 → MvPolynomial (Fin 11) K) 0 c)

theorem eval_sp2d (l : Fin 4 → K) (c : Fin 4) (z : Fin 11 → K) :
    eval z (sp2d l c) = t48linV l (lowerVecVal z 0 c) := by
  rw [sp2d, show (eval z : MvPolynomial (Fin 11) K → K) = (eval z : MvPolynomial (Fin 11) K →+* K) from rfl,
    t48map_linV, map_lowerVecVal]
  congr 1
  · ext j; simp
  · rw [map_zero]; congr 1; ext j; simp

theorem eval_sp2n (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) (c : Fin 4)
    (z : Fin 11 → K) : eval z (sp2n l e κ c) = t48SV l e κ (lowerVecVal z 0 c) := by
  rw [sp2n, show (eval z : MvPolynomial (Fin 11) K → K) = (eval z : MvPolynomial (Fin 11) K →+* K) from rfl,
    t48map_SV, map_lowerVecVal]
  congr 1
  · ext j; simp
  · ext j; simp
  · ext a b; simp
  · rw [map_zero]; congr 1; ext j; simp

/-- The upper data of face `i` of a §40 lower rule, with the lower tops `S_c/λ_c`. -/
theorem sp2_upVec (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) (z : Fin 11 → K)
    (i : Fin 4) (c : K) :
    upVec (evalP (bRule l e κ)) z i c =
      ![t48wv z i 0, t48wv z i 1, t48wv z i 2, t48wv z i 3,
        t48SV l e κ (lowerVecVal z 0 (upLow i 0)) / t48linV l (lowerVecVal z 0 (upLow i 0)),
        t48SV l e κ (lowerVecVal z 0 (upLow i 1)) / t48linV l (lowerVecVal z 0 (upLow i 1)),
        t48SV l e κ (lowerVecVal z 0 (upLow i 2)) / t48linV l (lowerVecVal z 0 (upLow i 2)), c] := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [upVec, t48wv, sTop, t48lowB_bRule, t48lowA_bRule]

/-! ## The cross polynomial as homogenized tops -/

/-- **The pair cross polynomial of a §40 lower rule, from homogenized upper values.** -/
theorem sp2_cross [Infinite K] {l : Fin 4 → K} {e : Fin 3 → K} {κ : Fin 2 → Fin 2 → K}
    {Pup : MvPolynomial (Fin 8) K} (hup : MultiAffine (evalP Pup))
    (Bf Af : Fin 4 → MvPolynomial (Fin 11) K) (hD : ∀ c, sp2d l c ≠ 0)
    (hB : ∀ z : Fin 11 → K, (∀ c, eval z (sp2d l c) ≠ 0) → ∀ i,
      eval z (Bf i) = dProd (evalP (bRule l e κ)) z i * evalP Pup (upVec (evalP (bRule l e κ)) z i 0))
    (hA : ∀ z : Fin 11 → K, (∀ c, eval z (sp2d l c) ≠ 0) → ∀ i,
      eval z (Af i) = dProd (evalP (bRule l e κ)) z i *
        (evalP Pup (upVec (evalP (bRule l e κ)) z i 1) - evalP Pup (upVec (evalP (bRule l e κ)) z i 0)))
    (i j : Fin 4) :
    crossPolyV2 (tab (bRule l e κ)) (tab Pup) i j = Bf i * Af j - Bf j * Af i := by
  have key : (crossPolyV2 (tab (bRule l e κ)) (tab Pup) i j - (Bf i * Af j - Bf j * Af i)) *
      ∏ c, sp2d l c = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_zero, map_mul, map_prod]
    by_cases h : ∀ c, eval z (sp2d l c) ≠ 0
    · have hlow : ∀ c, lowA (evalP (bRule l e κ)) z c ≠ 0 := fun c ↦ by
        rw [t48lowA_bRule, ← eval_sp2d]; exact h c
      have hc := eval_crossPolyV2_tab (multiAffine_bRule l e κ) hup z i j (fun k ↦ hlow _)
        (fun k ↦ hlow _)
      rw [show (fun S ↦ evalP (bRule l e κ) (boolVec S)) = tab (bRule l e κ) from rfl,
        show (fun S ↦ evalP Pup (boolVec S)) = tab Pup from rfl] at hc
      rw [map_sub, hc, map_sub, map_mul, map_mul, hB z h i, hB z h j, hA z h i, hA z h j]
      ring
    · push Not at h
      obtain ⟨c, hc⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ c) hc, mul_zero]
  rcases mul_eq_zero.mp key with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h (Finset.prod_ne_zero_iff.mpr fun c _ ↦ hD c)

/-! ## The constant exit: `Pup = X₇·aForm μ 0 J + c0Z β` -/

/-- The upper rule of the second pair with a constant exit. -/
def sp2Up (μ : Fin 4 → K) (J β : Fin 2 → Fin 2 → K) : MvPolynomial (Fin 8) K :=
  X 7 * aForm μ 0 J + c0Z β

theorem multiAffine_sp2Up (μ : Fin 4 → K) (J β : Fin 2 → Fin 2 → K) :
    MultiAffine (evalP (sp2Up μ J β)) := by
  intro f i y
  fin_cases i <;> simp [evalP, sp2Up, aForm, lamF, bil, linD, c0Z] <;> ring

theorem sp2C_eq (β : Fin 2 → Fin 2 → K) (v : Fin 4 → K) (n d : Fin 3 → K) (hd : ∀ k, d k ≠ 0)
    : sp2C β v n d = d 0 * d 1 * d 2 * evalP (sp2Up μ J β)
      ![v 0, v 1, v 2, v 3, n 0 / d 0, n 1 / d 1, n 2 / d 2, 0] := by
  have h0 := hd 0; have h1 := hd 1; have h2 := hd 2
  simp [sp2C, evalP, sp2Up, c0Z]
  field_simp
  ring

theorem sp2A_eq (μ : Fin 4 → K) (J β : Fin 2 → Fin 2 → K) (v : Fin 4 → K) (n d : Fin 3 → K)
    (hd : ∀ k, d k ≠ 0) : sp2A μ J v n d = d 0 * d 1 * d 2 *
      (evalP (sp2Up μ J β) ![v 0, v 1, v 2, v 3, n 0 / d 0, n 1 / d 1, n 2 / d 2, 1] -
        evalP (sp2Up μ J β) ![v 0, v 1, v 2, v 3, n 0 / d 0, n 1 / d 1, n 2 / d 2, 0]) := by
  have h0 := hd 0; have h1 := hd 1; have h2 := hd 2
  simp [sp2A, evalP, sp2Up, aForm, lamF, bil, linD, c0Z]
  field_simp
  ring

/-- Face data of upper face `i`: slots `0 … 3`. -/
def sp2v (i : Fin 4) : Fin 4 → MvPolynomial (Fin 11) K := t48wv (X : Fin 11 → MvPolynomial (Fin 11) K) i

/-- The homogenized upper constant term of face `i` (constant exit). -/
def sp2Bc (l : Fin 4 → K) (κ β : Fin 2 → Fin 2 → K) (i : Fin 4) : MvPolynomial (Fin 11) K :=
  sp2C (fun a b ↦ C (β a b)) (sp2v i) (fun k ↦ sp2n l ![0, 0, 0] κ (upLow i k)) (fun k ↦ sp2d l (upLow i k))

/-- The homogenized upper slope of face `i` (constant exit). -/
def sp2Ac (l : Fin 4 → K) (κ : Fin 2 → Fin 2 → K) (μ : Fin 4 → K) (J : Fin 2 → Fin 2 → K) (i : Fin 4) :
    MvPolynomial (Fin 11) K :=
  sp2A (C ∘ μ) (fun a b ↦ C (J a b)) (sp2v i) (fun k ↦ sp2n l ![0, 0, 0] κ (upLow i k))
    (fun k ↦ sp2d l (upLow i k))

theorem eval_sp2v (z : Fin 11 → K) (i : Fin 4) : (eval z : MvPolynomial (Fin 11) K →+* K) ∘ sp2v i =
    t48wv z i := by
  rw [sp2v, map_t48wv]; congr 1; ext j; simp

/-- **The cross polynomial of the second pair with a constant exit.** -/
theorem sp2_cross_const [Infinite K] (l μ : Fin 4 → K) (κ J β : Fin 2 → Fin 2 → K)
    (hD : ∀ c, sp2d l c ≠ 0) (i j : Fin 4) :
    crossPolyV2 (tab (bRule l ![0, 0, 0] κ)) (tab (sp2Up μ J β)) i j =
      sp2Bc l κ β i * sp2Ac l κ μ J j - sp2Bc l κ β j * sp2Ac l κ μ J i := by
  refine sp2_cross (multiAffine_sp2Up μ J β) _ _ hD (fun z hz i ↦ ?_) (fun z hz i ↦ ?_) i j
  · have hd : ∀ k, t48linV l (lowerVecVal z 0 (upLow i k)) ≠ 0 := fun k ↦ by
      rw [← eval_sp2d]; exact hz _
    rw [sp2Bc, show (eval z : MvPolynomial (Fin 11) K → K) = (eval z : MvPolynomial (Fin 11) K →+* K)
      from rfl, map_sp2C, eval_sp2v, sp2_upVec]
    simp only [comp_def, eval_sp2n, eval_sp2d, eval_C]
    rw [sp2C_eq (μ := μ) (J := J) _ _ _ _ hd]
    simp only [dProd, t48lowA_bRule]
  · have hd : ∀ k, t48linV l (lowerVecVal z 0 (upLow i k)) ≠ 0 := fun k ↦ by
      rw [← eval_sp2d]; exact hz _
    rw [sp2Ac, show (eval z : MvPolynomial (Fin 11) K → K) = (eval z : MvPolynomial (Fin 11) K →+* K)
      from rfl, map_sp2A, eval_sp2v, sp2_upVec, sp2_upVec]
    simp only [comp_def, eval_sp2n, eval_sp2d, eval_C]
    rw [sp2A_eq _ _ β _ _ _ hd]
    simp only [dProd, t48lowA_bRule]

/-! ## Evaluation at polynomial points -/

section Aeval

variable {σ : Type*}

theorem aeval_sp2d (l : Fin 4 → K) (c : Fin 4) (z : Fin 11 → MvPolynomial σ K) :
    aeval z (sp2d l c) = t48linV (C ∘ l) (lowerVecVal z 0 c) := by
  rw [sp2d, ← AlgHom.coe_toRingHom, t48map_linV, map_lowerVecVal]
  congr 1
  · ext j; simp
  · rw [map_zero]; congr 1; ext j; simp

theorem aeval_sp2n (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) (c : Fin 4)
    (z : Fin 11 → MvPolynomial σ K) :
    aeval z (sp2n l e κ c) = t48SV (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) (lowerVecVal z 0 c) := by
  rw [sp2n, ← AlgHom.coe_toRingHom, t48map_SV, map_lowerVecVal]
  congr 1
  · ext j; simp
  · ext j; simp
  · ext a b; simp
  · rw [map_zero]; congr 1; ext j; simp

theorem aeval_sp2Bc (l : Fin 4 → K) (κ β : Fin 2 → Fin 2 → K) (i : Fin 4)
    (z : Fin 11 → MvPolynomial σ K) :
    aeval z (sp2Bc l κ β i) = sp2C (fun a b ↦ C (β a b)) (t48wv z i)
      (fun k ↦ aeval z (sp2n l ![0, 0, 0] κ (upLow i k))) (fun k ↦ aeval z (sp2d l (upLow i k))) := by
  rw [sp2Bc, ← AlgHom.coe_toRingHom, map_sp2C]
  congr 1
  · ext a b; simp
  · ext j; fin_cases i <;> fin_cases j <;> simp [sp2v, t48wv]

theorem aeval_sp2Ac (l : Fin 4 → K) (κ : Fin 2 → Fin 2 → K) (μ : Fin 4 → K) (J : Fin 2 → Fin 2 → K)
    (i : Fin 4) (z : Fin 11 → MvPolynomial σ K) :
    aeval z (sp2Ac l κ μ J i) = sp2A (C ∘ μ) (fun a b ↦ C (J a b)) (t48wv z i)
      (fun k ↦ aeval z (sp2n l ![0, 0, 0] κ (upLow i k))) (fun k ↦ aeval z (sp2d l (upLow i k))) := by
  rw [sp2Ac, ← AlgHom.coe_toRingHom, map_sp2A]
  congr 1
  · ext j; simp
  · ext a b; simp
  · ext j; fin_cases i <;> fin_cases j <;> simp [sp2v, t48wv]

end Aeval

/-- The lower slopes are nonzero polynomials once the level-two part of `λ` is nonzero. -/
theorem sp2d_ne_zero {l : Fin 4 → K} (hl : l 2 ≠ 0 ∨ l 3 ≠ 0) (c : Fin 4) : sp2d l c ≠ 0 := by
  intro h
  have h1 := congrArg (eval (Pi.single (![5, 5, 6, 8] c : Fin 11) 1)) h
  have h2 := congrArg (eval (Pi.single (![6, 7, 7, 9] c : Fin 11) 1)) h
  rw [eval_sp2d, map_zero] at h1 h2
  rcases hl with hl | hl
  · apply hl
    fin_cases c <;> simp [t48linV, lowerVecVal] at h1 h2 ⊢ <;> linear_combination h1
  · apply hl
    fin_cases c <;> simp [t48linV, lowerVecVal] at h1 h2 ⊢ <;> linear_combination h2

/-- **All pairs** from the pairs `(0, j)`, once the homogenized slope of face `0` is nonzero. -/
theorem sp2_allPairs [Infinite K] {l μ : Fin 4 → K} {κ J β : Fin 2 → Fin 2 → K}
    (hl : l 2 ≠ 0 ∨ l 3 ≠ 0) (h : PairCons (bRule l ![0, 0, 0] κ) (X 7 * aForm μ 0 J + c0Z β))
    (hA : sp2Ac l κ μ J 0 ≠ 0) (i j : Fin 4) :
    sp2Bc l κ β i * sp2Ac l κ μ J j - sp2Bc l κ β j * sp2Ac l κ μ J i = 0 := by
  have hD := sp2d_ne_zero hl
  have e : ∀ j, sp2Bc l κ β 0 * sp2Ac l κ μ J j - sp2Bc l κ β j * sp2Ac l κ μ J 0 = 0 := fun j ↦ by
    rw [← sp2_cross_const l μ κ J β hD]; exact h j
  have key : sp2Ac l κ μ J 0 * (sp2Bc l κ β i * sp2Ac l κ μ J j - sp2Bc l κ β j * sp2Ac l κ μ J i) = 0 := by
    linear_combination sp2Ac l κ μ J i * e j - sp2Ac l κ μ J j * e i
  exact (mul_eq_zero.mp key).resolve_left hA

/-- `κ = 0` is case (L). -/
theorem typeL_zero (l : Fin 4 → K) : TypeL l ![0, 0, 0] (fun _ _ ↦ 0) := by
  refine ⟨X 7, by simp [totalDegree_X], ?_⟩
  simp [bRule, lamF]
  ring

end

end IntegrableSystems.CubeType.O2ConjS1
