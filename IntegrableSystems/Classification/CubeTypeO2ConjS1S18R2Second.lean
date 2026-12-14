module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18R2Rule
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lin562

/-!
# S1.8, constant exit, case (L), `K′ = 0`: `C₀ ≡ 0` (lane L32; Proposition 86.5, second pair)

`docs/conjectures/o2-jet-tower.md` Proposition 86.5 (second pair), Remark 47.1, Proposition 65.13; tickets
`docs/formalization/o2-conjS-S18-tickets.md` §4 (86f).

With a constant exit, `K′ = 0` and a lower rule of type (L), `λ_a(Δ′)·(X₇ − c_a·Δ)`:

1. **All pairs of the second pair** (`secondPairBridgeAll`): the leading pair (degrees 2, 3) is consistent for
   every pair `(i, j)` of upper faces.
2. **At every point** (`relC_eq_zero`): with the exact linear lower tops, `C₀(u_i)·𝒜(u_j) = C₀(u_j)·𝒜(u_i)`
   for all data `z` (`C₀ = c0Z β`, `𝒜 = aForm μ 0 J`, the upper 3-jet of `UpNF2c`).
3. **Rank form of `C₀`** (Remark 47.1, Proposition 65.13): `β = ∂_{b₂}K` at the upper point (third derivatives
   of the 3-jet, `c0_nu`), and the rows of `K_b` are proportional to `w(b)` for every `b` (a polynomial
   identity, the exit being constant); its `∂_{b₂}` gives the rows of `β` proportional to `w(a′) ∝ μ_{a′}`.
4. **Slices** (`c0z_or_c_zero`): `β = 0` or `c = 0`; if `c = 0` generically, then `K ≡ 0` and `β = ∂_{b₂}K = 0`.

* **`prop86_5C0_of`**: `UpNF2c → Prop86_5C0`; **`prop86_5c_of_upNF`**: `UpNF → UpNF2c → Prop86_5c`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower
open O2Thm5Segre O2Thm12Pair
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

/-! ## The second pair for every pair of upper faces -/

/-- Leading pair of two vanishing towers, every pair `(i, j)`. -/
private theorem pairTower_leading_all {Plo Pup : MvPolynomial (Fin 8) K} {m n : ℕ} (hm1 : 1 ≤ m)
    (hn1 : 1 ≤ n) (hm : ∀ k < m, homogeneousComponent k Plo = 0)
    (hn : ∀ k < n, homogeneousComponent k Pup = 0) (hT : PairTowerAll Plo Pup) (i j : Fin 4) :
    crossPolyV2 (tab (homogeneousComponent m Plo)) (tab (homogeneousComponent n Pup)) i j = 0 := by
  obtain ⟨ql, hql, hql0⟩ := vTab_factorR2 Plo hm1 hm
  obtain ⟨qu, hqu, hqu0⟩ := vTab_factorR2 Pup hn1 hn
  have h := hT i j
  have e1 : vTab Plo 0 = fun S ↦ Polynomial.X ^ (m - 1) * ql S := funext hql
  have e2 : vTab Pup 0 = fun S ↦ Polynomial.X ^ (n - 1) * qu S := funext hqu
  rw [e1, e2, crossPolyV2_smul] at h
  have hne : (MvPolynomial.C (((Polynomial.X : Polynomial K) ^ (m - 1)) ^ 6 *
      ((Polynomial.X : Polynomial K) ^ (n - 1)) ^ 2) : MvPolynomial (Fin 11) (Polynomial K)) ≠ 0 := by
    rw [Ne, MvPolynomial.C_eq_zero]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ Polynomial.X_ne_zero))
      (pow_ne_zero _ (pow_ne_zero _ Polynomial.X_ne_zero))
  have h0 := (mul_eq_zero.mp h).resolve_left hne
  have h1 := congrArg (MvPolynomial.map (Polynomial.evalRingHom (0 : K))) h0
  rw [O2PairTable.map_crossPolyV2, map_zero] at h1
  convert h1 using 2
  · funext S; exact (hql0 S).symm
  · funext S; exact (hqu0 S).symm

/-- **The second pair bridge, all pairs** (`K′ = 0`). -/
theorem secondPairBridgeAll [Infinite K] (R : MvPolynomial (Fin 8) K) (E : ExitData R)
    (m : Fin 4 → K) (hS : S18Setting R E m) (hKp : KpZero R m) : Generic3 (fun a ↦
      PairConsAll (jet R a (psiV m (a 1)) 2) (jet R (upPt3 m a) (psiV m (a 2)) 3)) := by
  obtain ⟨g₀, hg₀, hg₀a⟩ := hKp
  have hm := hS.psi.1
  refine ⟨g₀ * (C (m 0) + C (m 1) * X 1) * (C (m 0) + C (m 1) * X 2),
    mul_ne_zero (mul_ne_zero hg₀ (lin_ne_zero_of hm 1)) (lin_ne_zero_of hm 2), fun a ha ↦ ?_⟩
  simp only [map_mul, map_add, eval_C, eval_X, mul_ne_zero_iff] at ha
  obtain ⟨⟨hga, ha1⟩, ha2⟩ := ha
  have hα : TypeAlpha R := hS.ord.1
  have hT : PairTowerAll (trAt (loPt (a 0) (a 1) (a 2) (psiV m (a 1))) R)
      (trAt (loPt (a 1) (a 2) (psiV m (a 1)) (psiV m (a 2))) R) := by
    have e0 : eval (fun v ↦ (![a 0, a 1, a 2, psiV m (a 1), psiV m (a 2)] : Fin 5 → K) (lvLo v)) R
        = 0 := by
      rw [← loPt_eq]; exact eval_loPt_of_typeAlpha hα _ _ _ _
    have e1 : eval (fun v ↦ (![a 0, a 1, a 2, psiV m (a 1), psiV m (a 2)] : Fin 5 → K) (lvUp v)) R
        = 0 := by
      rw [← loPt_eq_up]; exact eval_loPt_of_typeAlpha hα _ _ _ _
    have h := pairTower_of_frame_all hS.ma hS.ga _ e0 e1
    rwa [← loPt_eq, ← loPt_eq_up] at h
  have hlo := homogeneousComponent_lt_two_jet hS.ma hα E hS.psi a ha1
  have hup : ∀ k < 3, homogeneousComponent k
      (trAt (loPt (a 1) (a 2) (psiV m (a 1)) (psiV m (a 2))) R) = 0 := by
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact homogeneousComponent_lt_two_jet hS.ma hα E hS.psi (upPt3 m a) ha2 k hk
    · exact hg₀a a hga
  intro i j
  exact pairTower_leading_all (by norm_num) (by norm_num) hlo hup hT i j

/-! ## The second pair at every point -/

/-- The cleared second pair of upper faces `i`, `j` (constant exit) with the lower tops `tauL 0 c`. -/
def relC (β : Fin 2 → Fin 2 → K) (μ : Fin 4 → K) (J : Fin 2 → Fin 2 → K) (c : Fin 2 → K)
    (z : Fin 11 → K) (i j : Fin 4) : K :=
  s18c0V β (t48upv z (tauL 0 c z) i) * s18aV μ 0 J (t48upv z (tauL 0 c z) j) -
    s18c0V β (t48upv z (tauL 0 c z) j) * s18aV μ 0 J (t48upv z (tauL 0 c z) i)

private theorem hτ_of_shape0 {l : Fin 4 → K} {c : Fin 2 → K} {κ : Fin 2 → Fin 2 → K}
    (hshape : bRule l ![0, 0, 0] κ = lamF l * (X 7 - C 0 * X 3 - linD c)) (z : Fin 11 → K)
    (ℓ : Fin 4) :
    t48SV l ![0, 0, 0] κ (lowerVecVal z 0 ℓ) = tauL 0 c z ℓ * t48linV l (lowerVecVal z 0 ℓ) := by
  have h := congrArg (evalP · (lowerVecVal z 0 ℓ)) hshape
  rw [t48evalP_bRule] at h
  have h7 : lowerVecVal z 0 ℓ 7 = 0 := by fin_cases ℓ <;> rfl
  rw [h7, zero_mul, zero_sub] at h
  simp only [evalP, map_mul, map_sub, map_add, eval_X, eval_C, lamF, linD, h7] at h
  simp only [tauL, t48linV]
  linear_combination -h

/-- The second pair at a point with nonzero lower slopes. -/
theorem relC_eq_zero_of_lin {l μ : Fin 4 → K} {c : Fin 2 → K} {κ β J : Fin 2 → Fin 2 → K}
    (hshape : bRule l ![0, 0, 0] κ = lamF l * (X 7 - C 0 * X 3 - linD c))
    (h : PairConsAll (bRule l ![0, 0, 0] κ) (X 7 * aForm μ 0 J + c0Z β)) (z : Fin 11 → K)
    (hlin : ∀ ℓ, t48linV l (lowerVecVal z 0 ℓ) ≠ 0) (i j : Fin 4) :
    relC β μ J c z i j = 0 := by
  have hlow : ∀ i k, lowA (evalP (bRule l ![0, 0, 0] κ)) z (upLow i k) ≠ 0 :=
    fun i k ↦ by rw [t48lowA_bRule]; exact hlin _
  have key := t48pairRelGen (multiAffine_bRule _ _ _) (s18multiAffine_c0 _ _ _) h z i j
    (hlow i) (hlow j)
  have hτ := hτ_of_shape0 hshape z
  have ev : ∀ (v : Fin 8 → K) (t : K), evalP (X 7 * aForm μ 0 J + c0Z β) (update v 7 t) =
      t * s18aV μ 0 J v + s18c0V β v := fun v t ↦ by
    have e1 := s18evalP_aForm μ (0 : K) J (update v 7 t)
    have e2 := s18evalP_c0Z β (update v 7 t)
    simp only [evalP] at e1 e2 ⊢
    rw [map_add, map_mul, eval_X, e1, e2]
    simp [s18aV, s18bilV, t48linV, s18c0V, update]
  simp only [t48upVec_eq z (tauL 0 c z) hlin hτ, ev] at key
  simp only [relC]
  linear_combination key

/-- **The second pair for a lower rule of type (L) holds at every point** (`K` infinite). -/
theorem relC_eq_zero [Infinite K] {l μ : Fin 4 → K} {c : Fin 2 → K}
    {κ β J : Fin 2 → Fin 2 → K} (hl : l 2 ≠ 0 ∨ l 3 ≠ 0)
    (hshape : bRule l ![0, 0, 0] κ = lamF l * (X 7 - C 0 * X 3 - linD c))
    (h : PairConsAll (bRule l ![0, 0, 0] κ) (X 7 * aForm μ 0 J + c0Z β)) (z : Fin 11 → K)
    (i j : Fin 4) : relC β μ J c z i j = 0 := by
  classical
  -- the expression is a polynomial in `z`
  set τP : Fin 4 → MvPolynomial (Fin 11) K := tauL 0 (C ∘ c) X
  set G : MvPolynomial (Fin 11) K :=
    s18c0V (fun a b ↦ C (β a b)) (t48upv X τP i) *
        s18aV (C ∘ μ) 0 (fun a b ↦ C (J a b)) (t48upv X τP j) -
      s18c0V (fun a b ↦ C (β a b)) (t48upv X τP j) *
        s18aV (C ∘ μ) 0 (fun a b ↦ C (J a b)) (t48upv X τP i)
  have evτ : ∀ w : Fin 11 → K, (MvPolynomial.eval w) ∘ τP = tauL 0 c w := fun w ↦ by
    funext ℓ; fin_cases ℓ <;> simp [τP, tauL, lowerVecVal]
  have evu : ∀ (w : Fin 11 → K) (k : Fin 4), (MvPolynomial.eval w) ∘ t48upv X τP k = t48upv w (tauL 0 c w) k :=
    fun w k ↦ by
      rw [← evτ w]; funext q; fin_cases k <;> fin_cases q <;> simp [t48upv, t48wv]
  have evG : ∀ w : Fin 11 → K, eval w G = relC β μ J c w i j := fun w ↦ by
    have e1 : ∀ k, eval w (s18c0V (fun a b ↦ C (β a b)) (t48upv X τP k)) =
        s18c0V β (t48upv w (tauL 0 c w) k) := fun k ↦ by
      rw [← evu w k]; simp [s18c0V]
    have e2 : ∀ k, eval w (s18aV (C ∘ μ) 0 (fun a b ↦ C (J a b)) (t48upv X τP k)) =
        s18aV μ 0 J (t48upv w (tauL 0 c w) k) := fun k ↦ by
      rw [← evu w k]; simp [s18aV, s18bilV, t48linV]
    simp only [G, map_sub, map_mul, e1, e2, relC]
  set g : MvPolynomial (Fin 11) K := ∏ ℓ, t48linV (C ∘ l) (lowerVecVal X 0 ℓ)
  have evg : ∀ w : Fin 11 → K, eval w g = ∏ ℓ, t48linV l (lowerVecVal w 0 ℓ) := fun w ↦ by
    simp only [g, map_prod]
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    fin_cases ℓ <;> simp [t48linV, lowerVecVal]
  have hg : g ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun ℓ _ h0 ↦ ?_
    rcases hl with h2 | h3
    · have := congrArg (eval (Pi.single ((![5, 5, 6, 8] : Fin 4 → Fin 11) ℓ) (1 : K))) h0
      fin_cases ℓ <;> simp [t48linV, lowerVecVal, Pi.single_apply] at this <;> exact h2 this
    · have := congrArg (eval (Pi.single ((![6, 7, 7, 9] : Fin 4 → Fin 11) ℓ) (1 : K))) h0
      fin_cases ℓ <;> simp [t48linV, lowerVecVal, Pi.single_apply] at this <;> exact h3 this
  have hG : G = 0 := eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun w hw ↦ by
    rw [evG]
    rw [evg, Finset.prod_ne_zero_iff] at hw
    exact relC_eq_zero_of_lin hshape h w (fun ℓ ↦ hw ℓ (Finset.mem_univ _)) i j
  rw [← evG, hG, map_zero]

/-! ## Slices of the second pair -/

private theorem rows_zero2 {a b D0 D1 μ2 μ3 A : K} (hA : A ≠ 0) (hM : μ2 * D0 + μ3 * D1 ≠ 0)
    (hE : (a * D0 + b * D1) * A = 0) (hr : a * μ3 = b * μ2) : a = 0 ∧ b = 0 := by
  have h1 : a * D0 + b * D1 = 0 := (mul_eq_zero.mp hE).resolve_right hA
  constructor
  · have : a * (μ2 * D0 + μ3 * D1) = 0 := by linear_combination μ2 * h1 + D1 * hr
    exact (mul_eq_zero.mp this).resolve_right hM
  · have : b * (μ2 * D0 + μ3 * D1) = 0 := by linear_combination μ3 * h1 - D0 * hr
    exact (mul_eq_zero.mp this).resolve_right hM

section Witness2

variable (β : Fin 2 → Fin 2 → K) (μ : Fin 4 → K) (J : Fin 2 → Fin 2 → K) (c : Fin 2 → K)

theorem relC_wa0 : relC β μ J c ![0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0] 1 2 =
    (β 0 0 * (c 0 ^ 2) + β 0 1 * (c 0 ^ 2)) * (c 0 ^ 2 * (μ 2 + μ 3)) := by
  simp [relC, s18c0V, s18aV, s18bilV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow]; ring

theorem relC_wa1 : relC β μ J c ![0, 0, 1, 1, 1, -1, 0, 0, 0, -1, 0] 1 2 =
    (β 1 0 * (c 0 ^ 2) + β 1 1 * (c 0 ^ 2)) * (c 0 ^ 2 * (μ 2 + μ 3)) := by
  simp [relC, s18c0V, s18aV, s18bilV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow]; ring

theorem relC_wb0 : relC β μ J c ![0, 0, 0, 0, 1, 0, -1, -1, 0, 0, 0] 0 1 =
    (β 0 0 * (-(c 0 + c 1) ^ 2) + β 0 1 * (0)) * (-(μ 2) * (c 0 + c 1) ^ 2) := by
  simp [relC, s18c0V, s18aV, s18bilV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow]; ring

theorem relC_wb1 : relC β μ J c ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0] 0 1 =
    (β 1 0 * (-(c 0 + c 1) ^ 2) + β 1 1 * (0)) * (-(μ 2) * (c 0 + c 1) ^ 2) := by
  simp [relC, s18c0V, s18aV, s18bilV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow]; ring

theorem relC_wc0 : relC β μ J c ![0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0] 1 2 =
    (β 0 0 * (-(c 1 * (2 * c 0 + c 1))) + β 0 1 * (c 0 ^ 2)) * (c 0 ^ 2 * μ 3 - 2 * c 0 * c 1 * μ 2 - c 1 ^ 2 * μ 2) := by
  simp [relC, s18c0V, s18aV, s18bilV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow]; ring

theorem relC_wc1 : relC β μ J c ![0, 0, 1, 1, 0, -1, 0, 0, 0, -1, 0] 1 2 =
    (β 1 0 * (-(c 1 * (2 * c 0 + c 1))) + β 1 1 * (c 0 ^ 2)) * (c 0 ^ 2 * μ 3 - 2 * c 0 * c 1 * μ 2 - c 1 ^ 2 * μ 2) := by
  simp [relC, s18c0V, s18aV, s18bilV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow]; ring

theorem relC_wd0 : relC β μ J c ![0, 0, 1, 0, 0, 0, -1, -1, 0, 0, 0] 0 1 =
    (β 0 0 * (c 1 ^ 2) + β 0 1 * (c 1 ^ 2)) * (-(c 1 * (c 0 - c 1) * (μ 2 + μ 3))) := by
  simp [relC, s18c0V, s18aV, s18bilV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow]; ring

theorem relC_wd1 : relC β μ J c ![0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0] 0 1 =
    (β 1 0 * (c 1 ^ 2) + β 1 1 * (c 1 ^ 2)) * (-(c 1 * (c 0 - c 1) * (μ 2 + μ 3))) := by
  simp [relC, s18c0V, s18aV, s18bilV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow]; ring

theorem relC_we0 : relC β μ J c ![0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0] 2 3 =
    (β 0 0 * (-(c 1 * (c 0 + 2 * c 1))) + β 0 1 * (0)) * (-(c 1 ^ 2 * μ 2)) := by
  simp [relC, s18c0V, s18aV, s18bilV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow]; ring

theorem relC_we1 : relC β μ J c ![0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0] 2 3 =
    (β 1 0 * (-(c 1 * (c 0 + 2 * c 1))) + β 1 1 * (0)) * (-(c 1 ^ 2 * μ 2)) := by
  simp [relC, s18c0V, s18aV, s18bilV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow]; ring

end Witness2

/-- **Second pair, constant exit, case (L): `C₀ = 0` or `c = 0`** (pair level). The rows of `β` are
proportional to `μ` (`C₀ ∝ 𝒜⁰`, Proposition 65.13) and `μ` has a nonzero level-two part. -/
theorem c0z_or_c_zero {β : Fin 2 → Fin 2 → K} {μ : Fin 4 → K} {J : Fin 2 → Fin 2 → K}
    {c : Fin 2 → K} (hrel : ∀ z i j, relC β μ J c z i j = 0)
    (hrank : ∀ r, β r 0 * μ 3 = β r 1 * μ 2) (hμ : μ 2 ≠ 0 ∨ μ 3 ≠ 0) : β = 0 ∨ c = 0 := by
  have fin : (β 0 0 = 0 ∧ β 0 1 = 0) → (β 1 0 = 0 ∧ β 1 1 = 0) → β = 0 := by
    rintro ⟨h00, h01⟩ ⟨h10, h11⟩
    ext r s; fin_cases r <;> fin_cases s <;> simp [h00, h01, h10, h11]
  have czero : c 0 = 0 → c 1 = 0 → c = 0 := fun h0 h1 ↦ by
    ext r; fin_cases r <;> simp [h0, h1]
  have go : ∀ {P0 P1 A : K}, A ≠ 0 → μ 2 * P0 + μ 3 * P1 ≠ 0 →
      (β 0 0 * P0 + β 0 1 * P1) * A = 0 → (β 1 0 * P0 + β 1 1 * P1) * A = 0 → β = 0 :=
    fun hA hM ea eb ↦ fin (rows_zero2 hA hM ea (hrank 0)) (rows_zero2 hA hM eb (hrank 1))
  by_cases h2 : μ 2 = 0
  · have h3 : μ 3 ≠ 0 := hμ.resolve_left (not_not.mpr h2)
    by_cases h0 : c 0 = 0
    · by_cases h1 : c 1 = 0
      · exact Or.inr (czero h0 h1)
      · left
        have ea := (relC_wd0 β μ J c).symm.trans (hrel _ 0 1)
        have eb := (relC_wd1 β μ J c).symm.trans (hrel _ 0 1)
        refine go ?_ ?_ ea eb
        · rw [h0, h2]
          simpa using And.intro h1 h3
        · rw [h2]
          simpa using And.intro h3 h1
    · left
      have ea := (relC_wc0 β μ J c).symm.trans (hrel _ 1 2)
      have eb := (relC_wc1 β μ J c).symm.trans (hrel _ 1 2)
      refine go ?_ ?_ ea eb
      · rw [h2]; simpa using And.intro h0 h3
      · rw [h2]; simpa using And.intro h3 h0
  · by_cases h6 : μ 2 + μ 3 = 0
    · by_cases h01 : c 0 + c 1 = 0
      · by_cases h1 : c 1 = 0
        · exact Or.inr (czero (by linear_combination h01 - h1) h1)
        · left
          have ea := (relC_we0 β μ J c).symm.trans (hrel _ 2 3)
          have eb := (relC_we1 β μ J c).symm.trans (hrel _ 2 3)
          have hc0 : c 0 = -c 1 := by linear_combination h01
          refine go ?_ ?_ ea eb
          · exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 h1) h2)
          · rw [hc0, mul_zero, add_zero,
              show μ 2 * -(c 1 * (-c 1 + 2 * c 1)) = -(c 1 ^ 2 * μ 2) by ring]
            exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 h1) h2)
      · left
        have ea := (relC_wb0 β μ J c).symm.trans (hrel _ 0 1)
        have eb := (relC_wb1 β μ J c).symm.trans (hrel _ 0 1)
        refine go ?_ ?_ ea eb
        · exact mul_ne_zero (neg_ne_zero.mpr h2) (pow_ne_zero 2 h01)
        · rw [mul_zero, add_zero]
          exact mul_ne_zero h2 (neg_ne_zero.mpr (pow_ne_zero 2 h01))
    · by_cases h0 : c 0 = 0
      · by_cases h1 : c 1 = 0
        · exact Or.inr (czero h0 h1)
        · left
          have ea := (relC_wb0 β μ J c).symm.trans (hrel _ 0 1)
          have eb := (relC_wb1 β μ J c).symm.trans (hrel _ 0 1)
          have h01 : c 0 + c 1 ≠ 0 := by rw [h0, zero_add]; exact h1
          refine go ?_ ?_ ea eb
          · exact mul_ne_zero (neg_ne_zero.mpr h2) (pow_ne_zero 2 h01)
          · rw [mul_zero, add_zero]
            exact mul_ne_zero h2 (neg_ne_zero.mpr (pow_ne_zero 2 h01))
      · left
        have ea := (relC_wa0 β μ J c).symm.trans (hrel _ 1 2)
        have eb := (relC_wa1 β μ J c).symm.trans (hrel _ 1 2)
        refine go ?_ ?_ ea eb
        · exact mul_ne_zero (pow_ne_zero 2 h0) h6
        · rw [show μ 2 * c 0 ^ 2 + μ 3 * c 0 ^ 2 = c 0 ^ 2 * (μ 2 + μ 3) by ring]
          exact mul_ne_zero (pow_ne_zero 2 h0) h6

/-! ## Remark 47.1: `β = ∂_{b₂}K` at the upper point -/

/-- With a constant exit, `ψ(u) = ψ(0)` wherever it is defined. -/
theorem psiV_const {m : Fin 4 → K} (hd : mobDet m = 0) (h0 : m 0 ≠ 0) {u : K}
    (hu : m 0 + m 1 * u ≠ 0) : psiV m u = psiV m 0 := by
  unfold psiV
  rw [div_eq_div_iff hu (by simpa using h0)]
  unfold mobDet at hd
  linear_combination (-u) * hd

/-- `ν = ∂₄ + ∂₅ + ∂₆` of `F_{rs}` is read off the 3-jet. -/
theorem eval_nuD_fRS {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (b : Fin 3 → K) (t : K)
    (r s : Fin 2) : eval (loPt (b 0) (b 1) (b 2) t) (nuD (fRS R r s)) =
      eval (0 : Fin 8 → K) (nuD (pderiv (![4, 5] s) (pderiv (![1, 2] r) (jet R b t 3)))) := by
  simp only [nuD, fRS, map_add]
  rw [eval_ddd_eq_jet3 hR, eval_ddd_eq_jet3 hR, eval_ddd_eq_jet3 hR]
  rfl

/-- The `ν`-derivatives of the constant-exit 3-jet are the entries of `β`. -/
theorem c0_nu (μ : Fin 4 → K) (J β : Fin 2 → Fin 2 → K) (r s : Fin 2) :
    eval (0 : Fin 8 → K) (nuD (pderiv (![4, 5] s) (pderiv (![1, 2] r)
      (X 7 * aForm μ 0 J + c0Z β)))) = β r s := by
  fin_cases r <;> fin_cases s <;>
    simp [nuD, aForm, lamF, bil, linD, c0Z, pderiv_X, Pi.single_apply] <;> ring

/-- **Proposition 86.5, second pair** (constant exit, case (L), `K′ = 0`): `C₀ ≡ 0`, from `UpNF2c`. -/
theorem prop86_5C0_of [CharZero K] (hup2 : UpNF2c (K := K)) : Prop86_5C0 (K := K) := by
  intro R E m S hd _ hL hKp
  have : Infinite K := infinite_of_charZero'
  have hm := S.psi.1
  have hm0 := m0_ne_zero_of_const S hd
  set y := psiV m 0 with hydef
  have hy : ∀ u, m 0 + m 1 * u ≠ 0 → psiV m u = y := fun u hu ↦ psiV_const hd hm0 hu
  obtain ⟨w, hw, -, hwC⟩ := lemma65_1b R E m S
  have hw4 : E.lam 4 = nPoly m * w 4 := hw 4 (by decide)
  have hw5 : E.lam 5 = nPoly m * w 5 := hw 5 (by decide)
  have hv4 : (2 : Fin 3) ∉ (w 4).vars := fun h ↦ by
    have := hwC hd 4 (by decide) h; simp at this
  have hv5 : (2 : Fin 3) ∉ (w 5).vars := fun h ↦ by
    have := hwC hd 5 (by decide) h; simp at this
  have hshapeG := typeL_shape_generic lowNF S hL
  -- the rows of `K_b` are proportional to `w(b)`: a polynomial identity
  have Gz : ∀ r : Fin 2, lyR y (fRS R r 0) * w 5 - lyR y (fRS R r 1) * w 4 = 0 := by
    intro r
    obtain ⟨g, hg, hga⟩ := hshapeG
    refine eq_zero_of_generic3 (mul_ne_zero hg (lin_ne_zero_of hm 1)) fun b hb ↦ ?_
    simp only [map_mul, map_add, eval_C, eval_X, ne_eq, mul_eq_zero, not_or] at hb
    obtain ⟨c, hc⟩ := hga b hb.1
    rw [map_sub, map_mul, map_mul, eval_lyR, eval_lyR, ← hy _ hb.2, eval_fRS S.ma, eval_fRS S.ma,
      hc, lamF_shape_dd, lamF_shape_dd]
    simp only [ExitData.lamAt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, hw4, hw5, map_mul]
    ring
  -- its `∂_{b₂}`
  have Gd : ∀ r : Fin 2, lyR y (nuD (fRS R r 0)) * w 5 - lyR y (nuD (fRS R r 1)) * w 4 = 0 := by
    intro r
    have := congrArg (pderiv 2) (Gz r)
    simp only [map_sub, Derivation.leibniz, pderiv_two_lyR, pderiv_eq_zero_of_notMem_vars hv4,
      pderiv_eq_zero_of_notMem_vars hv5, smul_eq_mul, mul_zero, zero_add, map_zero] at this
    linear_combination this
  -- the upper point
  have upt : ∀ a : Fin 3 → K, m 0 + m 1 * a 1 ≠ 0 → m 0 + m 1 * a 2 ≠ 0 →
      loPt (upPt3 m a 0) (upPt3 m a 1) (upPt3 m a 2) (psiV m (a 2)) =
        loPt (upPt3 m a 0) (upPt3 m a 1) (upPt3 m a 2) y := fun a _ h2 ↦ by rw [hy _ h2]
  have upNF : ∀ a : Fin 3 → K, m 0 + m 1 * a 1 ≠ 0 → m 0 + m 1 * a 2 ≠ 0 →
      jet R (upPt3 m a) (psiV m (a 2)) 2 = 0 → ∃ J β,
        jet R (upPt3 m a) (psiV m (a 2)) 3 = X 7 * aForm (E.muAt (upPt3 m a)) 0 J + c0Z β := by
    intro a h1 h2 h0
    obtain ⟨J, β, h3⟩ := hup2 R E m S hd hKp (upPt3 m a) hm0 (by simp [upPt3])
      (by simpa [upPt3] using h0)
    exact ⟨J, β, by simpa [upPt3] using h3⟩
  have betaEq : ∀ (a : Fin 3 → K) (J β : Fin 2 → Fin 2 → K), m 0 + m 1 * a 1 ≠ 0 →
      m 0 + m 1 * a 2 ≠ 0 →
      jet R (upPt3 m a) (psiV m (a 2)) 3 = X 7 * aForm (E.muAt (upPt3 m a)) 0 J + c0Z β →
      ∀ r s, eval (upPt3 m a) (lyR y (nuD (fRS R r s))) = β r s := by
    intro a J β h1 h2 h3 r s
    rw [eval_lyR, ← upt a h1 h2, eval_nuD_fRS S.ma, h3, c0_nu]
  obtain ⟨gK, hgK, hgKa⟩ := hKp
  have gw : Generic3 (fun a ↦ eval (upPt3 m a) (w 4) ≠ 0 ∨ eval (upPt3 m a) (w 5) ≠ 0) := by
    rcases lam45_ne_of_notSubC (E := E) S.notC with h' | h'
    · have hw0 : w 4 ≠ 0 := fun h ↦ h' (by rw [hw4, h, mul_zero])
      exact generic3_imp (fun a h ↦ Or.inl h) (generic3_up_ne hv4 hw0 m)
    · have hw0 : w 5 ≠ 0 := fun h ↦ h' (by rw [hw5, h, mul_zero])
      exact generic3_imp (fun a h ↦ Or.inr h) (generic3_up_ne hv5 hw0 m)
  have hG := generic3_and (generic3_and (generic3_lin_ne m hm 1) (generic3_lin_ne m hm 2))
    (generic3_and (generic3_and (secondPairBridgeAll R E m S ⟨gK, hgK, hgKa⟩) hshapeG)
      (generic3_and (generic_lamAt_two S) (generic3_and gw ⟨gK, hgK, hgKa⟩)))
  have hAB : Generic3 (fun a : Fin 3 → K ↦ jet R (upPt3 m a) (psiV m (a 2)) 3 =
      X 7 * pderiv 7 (jet R (upPt3 m a) (psiV m (a 2)) 3) ∨
      ∀ r s, eval (loPt (a 0) (a 1) (a 2) (psiV m (a 1))) (fRS R r s) = 0) := by
    refine generic3_imp (fun a ⟨⟨h1, h2⟩, ⟨hbr, hsh⟩, hl2, hw', hk0⟩ ↦ ?_) hG
    obtain ⟨J, β, h3⟩ := upNF a h1 h2 hk0
    obtain ⟨κ, hκ⟩ := lowNF R E m S a h1
    obtain ⟨c, hc⟩ := hsh
    rw [dpsi_eq_zero_of_mobDet hd] at hκ hc
    have hshape := hκ.symm.trans hc
    have hpc : PairConsAll (bRule (E.lamAt a) ![0, 0, 0] κ)
        (X 7 * aForm (E.muAt (upPt3 m a)) 0 J + c0Z β) := by
      rw [← hκ, ← h3]; exact hbr
    have hrel := relC_eq_zero hl2 hshape hpc
    set μ := E.muAt (upPt3 m a)
    have hED := eD_up_ne S.psi a h2
    have mu2 : μ 2 = eval (upPt3 m a) E.eD * ((m 0 + m 1 * a 1) * eval (upPt3 m a) (w 4)) :=
      muAt_up (i := 2) rfl hw4 hv4 a
    have mu3 : μ 3 = eval (upPt3 m a) E.eD * ((m 0 + m 1 * a 1) * eval (upPt3 m a) (w 5)) :=
      muAt_up (i := 3) rfl hw5 hv5 a
    have hrank : ∀ r, β r 0 * μ 3 = β r 1 * μ 2 := fun r ↦ by
      have := congrArg (MvPolynomial.eval (upPt3 m a)) (Gd r)
      rw [map_sub, map_mul, map_mul, betaEq a J β h1 h2 h3, betaEq a J β h1 h2 h3,
        map_zero] at this
      rw [mu2, mu3]
      linear_combination (eval (upPt3 m a) E.eD * (m 0 + m 1 * a 1)) * this
    have hμ : μ 2 ≠ 0 ∨ μ 3 ≠ 0 := by
      rw [mu2, mu3]
      rcases hw' with h | h
      · exact Or.inl (mul_ne_zero hED (mul_ne_zero h1 h))
      · exact Or.inr (mul_ne_zero hED (mul_ne_zero h1 h))
    rcases c0z_or_c_zero hrel hrank hμ with hb | hc0
    · left
      rw [h3, hb, c0Z_zero, add_zero, pderiv_seven_X7_mul_aForm]
    · right
      intro r s
      rw [eval_fRS S.ma, hc, lamF_shape_dd, hc0]
      simp
  rcases generic3_or_left (closedGen_c0Zero S.ma m hm) hAB with h | hB
  · exact h
  · have hz : ∀ r s, lyR y (nuD (fRS R r s)) = 0 := by
      intro r s
      obtain ⟨g, hg, hga⟩ := hB
      have h0 : lyR y (fRS R r s) = 0 := by
        refine eq_zero_of_generic3 (mul_ne_zero hg (lin_ne_zero_of hm 1)) fun b hb ↦ ?_
        simp only [map_mul, map_add, eval_C, eval_X, ne_eq, mul_eq_zero, not_or] at hb
        rw [eval_lyR, ← hy _ hb.2]
        exact hga b hb.1 r s
      rw [← pderiv_two_lyR, h0, map_zero]
    refine generic3_imp (fun a ⟨⟨h1, h2⟩, hk0⟩ ↦ ?_)
      (generic3_and (generic3_and (generic3_lin_ne m hm 1) (generic3_lin_ne m hm 2))
        ⟨gK, hgK, hgKa⟩)
    obtain ⟨J, β, h3⟩ := upNF a h1 h2 hk0
    have hb : β = 0 := by
      ext r s
      have := betaEq a J β h1 h2 h3 r s
      rw [hz, map_zero] at this
      simpa using this.symm
    rw [h3, hb, c0Z_zero, add_zero, pderiv_seven_X7_mul_aForm]

/-- **O2F-86f.** `Prop86_5c` (constant exit, case (L) ⇒ `K ≡ 0`) from `UpNF` and `UpNF2c`. -/
theorem prop86_5c_of_upNF [CharZero K] (hup : UpNF (K := K)) (hup2 : UpNF2c (K := K)) :
    Prop86_5c (K := K) :=
  prop86_5c_of lowNF (prop86_5Kp_of hup) (prop86_5C0_of hup2)

end

end IntegrableSystems.CubeType.O2ConjS1
