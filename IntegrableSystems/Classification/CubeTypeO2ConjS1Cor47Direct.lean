module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16LUR

/-!
# S1: Direct Proof of Corollary 47.4 (`cor47_4_direct`) and Theorem 57.U (`thm57U_direct`)

Replaces the 30-module legacy proof (`CubeTypeO2ConjS1Cor47Det`, `Cor47Steps`, `Cor47Proof`,
`Cor47RankOne`, `Cor47Sa`–`Sd`, and the 22 rank-one branch modules `Cor47R*`, totaling 28,830 lines)
with a single conceptual algebraic proof of `Cor47_4` over any infinite field `K` (no characteristic
zero hypothesis needed for `cor47_4_direct`, and no split between `det κ ≠ 0` and rank-one `κ`):

1. **Unconditional nonvanishing of `L₀`** (`c47L_zero_ne_zero`): as a polynomial in `K[z₀,…,z₁₀]`,
   `c47L l κ l' X 0 ≠ 0` whenever `(l 0, l 1) ≠ 0`, `(l 2, l 3) ≠ 0`, `l' ≠ 0`, `κ ≠ 0`.
2. **All-pairs consistency & reversal symmetry `ρ`** (`allPairsCons_of`, `allPairsCons_rev`):
   `L₀ ≠ 0` promotes `N₀ Lⱼ = Nⱼ L₀` to `Nᵢ Lⱼ = Nⱼ Lᵢ` for all `i, j : Fin 4`, which is
   invariant under lattice reversal `ρ` (swapping column `c₀ = (κ₀₀, κ₁₀)` with
   `c₂ = (κ₀₀+κ₀₁, κ₁₀+κ₁₁)`). Thus WLOG `c₂ ≠ 0`.
3. **Case 1 (`l' 2 ≠ 0 ∨ l' 3 ≠ 0`, with `c₂ ≠ 0`)** (`case_m23_ne_zero`):
   On `H₀ = {z₅ = z₆ = z₇ = 0}`, `N₀ = 0` and `L₀ ≠ 0`, so `N₁ = A·e₃ - B·x₃ = 0`.
   The Wronskian of `(e₃, x₃)` in `z₁₀` evaluates at `z₈ = z₉ = 0` to `l_lo(Δ₃)·c₂(Δ₃) ≠ 0`,
   forcing `A = B = 0` and immediately `κt = 0`.
4. **Case 2 (`l' 2 = 0 ∧ l' 3 = 0`, with `c₂ ≠ 0`)** (`case_m23_eq_zero`):
   `Lᵢ = Pᵢ · ∏ e` cancels to `N₀ Pⱼ e₃ = Nⱼ P₀ e_{miss j}`. Restricting to `P₀ = 0` via
   `z₅ = -l'₁ u, z₆ = l'₀ u, z₇ = 0` forces `κt = l' ⊗ r`, canceling `P₀ Pⱼ` to
   `Q₀(r) e₃ = Qⱼ(r) e_{miss j}`. Restricting to `V₀ = {x₀ = 0}` and `V₁ = {x₁ = 0}` kills
   `(r₀, r₁)` outside two 1-parameter orbits closed at the single `{0, 1}` point
   `z = ![0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0]`.

## Main exports
* `cor47_4_direct [Infinite K] : Cor47_4 (K := K)`
* `thm57U_direct [CharZero K] : Thm57U (K := K)` — drop-in replacement for
  `CubeTypeO2ConjS1Cor47RankOne.thm57U` consumed by `CubeTypeO2ConjSProof.lean`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Section 1: Functoriality and linear-form helpers -/

private theorem map_c47N {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (l : Fin 4 → R) (κ κt : Fin 2 → Fin 2 → R) (z : Fin 11 → R) (i : Fin 4) :
    φ (c47N l κ κt z i) =
      c47N (φ ∘ l) (fun a b ↦ φ (κ a b)) (fun a b ↦ φ (κt a b)) (φ ∘ z) i := by
  fin_cases i <;>
    simp [c47N, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow]

private theorem map_c47L {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (l : Fin 4 → R) (κ : Fin 2 → Fin 2 → R) (l' : Fin 4 → R) (z : Fin 11 → R) (i : Fin 4) :
    φ (c47L l κ l' z i) =
      c47L (φ ∘ l) (fun a b ↦ φ (κ a b)) (φ ∘ l') (φ ∘ z) i := by
  fin_cases i <;>
    simp [c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow]

private abbrev pC (l : Fin 4 → K) {n : ℕ} : Fin 4 → MvPolynomial (Fin n) K := fun a ↦ C (l a)
private abbrev mC (M : Fin 2 → Fin 2 → K) {n : ℕ} : Fin 2 → Fin 2 → MvPolynomial (Fin n) K :=
  fun a b ↦ C (M a b)

private theorem map_c47x {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (κ : Fin 2 → Fin 2 → R) (z : Fin 11 → R) (i : Fin 4) (q : Fin 3) :
    φ (c47x κ z i q) = c47x (fun a b ↦ φ (κ a b)) (φ ∘ z) i q := by
  fin_cases i <;> fin_cases q <;> simp [c47x, c47num, lowerVecVal, upLow]

private theorem map_c47e {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (l : Fin 4 → R) (z : Fin 11 → R) (i : Fin 4) (q : Fin 3) :
    φ (c47e l z i q) = c47e (φ ∘ l) (φ ∘ z) i q := by
  fin_cases i <;> fin_cases q <;> simp [c47e, c47lin, lowerVecVal, upLow]

private theorem aeval_c47x {n m : ℕ} (σ : Fin n → MvPolynomial (Fin m) K)
    (κ : Fin 2 → Fin 2 → K) (z : Fin 11 → MvPolynomial (Fin n) K) (i : Fin 4) (q : Fin 3) :
    aeval σ (c47x (mC κ) z i q) = c47x (mC κ) (fun k ↦ aeval σ (z k)) i q := by
  change (aeval σ).toRingHom (c47x (mC κ) z i q) = _
  rw [map_c47x]; congr 1; funext a b; simp [mC]

private theorem aeval_c47e {n m : ℕ} (σ : Fin n → MvPolynomial (Fin m) K)
    (l : Fin 4 → K) (z : Fin 11 → MvPolynomial (Fin n) K) (i : Fin 4) (q : Fin 3) :
    aeval σ (c47e (pC l) z i q) = c47e (pC l) (fun k ↦ aeval σ (z k)) i q := by
  change (aeval σ).toRingHom (c47e (pC l) z i q) = _
  rw [map_c47e]; congr 1; funext a; simp [pC]

private theorem aeval_c47N {n m : ℕ} (σ : Fin n → MvPolynomial (Fin m) K)
    (l : Fin 4 → K) (κ κt : Fin 2 → Fin 2 → K) (z : Fin 11 → MvPolynomial (Fin n) K) (i : Fin 4) :
    aeval σ (c47N (pC l) (mC κ) (mC κt) z i) =
      c47N (pC l) (mC κ) (mC κt) (fun k ↦ aeval σ (z k)) i := by
  change (aeval σ).toRingHom (c47N (pC l) (mC κ) (mC κt) z i) = _
  rw [map_c47N]
  congr 1 <;> funext <;> simp [pC, mC]

private theorem aeval_c47L {n m : ℕ} (σ : Fin n → MvPolynomial (Fin m) K)
    (l : Fin 4 → K) (κ : Fin 2 → Fin 2 → K) (l' : Fin 4 → K)
    (z : Fin 11 → MvPolynomial (Fin n) K) (i : Fin 4) :
    aeval σ (c47L (pC l) (mC κ) (pC l') z i) =
      c47L (pC l) (mC κ) (pC l') (fun k ↦ aeval σ (z k)) i := by
  change (aeval σ).toRingHom (c47L (pC l) (mC κ) (pC l') z i) = _
  rw [map_c47L]
  congr 1 <;> funext <;> simp [pC, mC]

private theorem aeval_c47N_X {m : ℕ} (σ : Fin 11 → MvPolynomial (Fin m) K)
    (l : Fin 4 → K) (κ κt : Fin 2 → Fin 2 → K) (i : Fin 4) :
    aeval σ (c47N (pC l) (mC κ) (mC κt) X i) = c47N (pC l) (mC κ) (mC κt) σ i := by
  rw [aeval_c47N]; congr 1; funext k; simp

private theorem aeval_c47L_X {m : ℕ} (σ : Fin 11 → MvPolynomial (Fin m) K)
    (l : Fin 4 → K) (κ : Fin 2 → Fin 2 → K) (l' : Fin 4 → K) (i : Fin 4) :
    aeval σ (c47L (pC l) (mC κ) (pC l') X i) = c47L (pC l) (mC κ) (pC l') σ i := by
  rw [aeval_c47L]; congr 1; funext k; simp

private theorem eval_c47N (v : Fin 11 → K) (l : Fin 4 → K) (κ κt : Fin 2 → Fin 2 → K) (i : Fin 4) :
    eval v (c47N (pC l) (mC κ) (mC κt) X i) = c47N l κ κt v i := by
  rw [map_c47N]
  congr 1 <;> funext <;> simp [pC, mC]

private theorem eval_c47L (v : Fin 11 → K) (l : Fin 4 → K) (κ : Fin 2 → Fin 2 → K) (l' : Fin 4 → K)
    (i : Fin 4) :
    eval v (c47L (pC l) (mC κ) (pC l') X i) = c47L l κ l' v i := by
  rw [map_c47L]
  congr 1 <;> funext <;> simp [pC, mC]

private theorem c47E_poly_X [Infinite K] {l : Fin 4 → K} {κ : Fin 2 → Fin 2 → K}
    {l' : Fin 4 → K} {κt : Fin 2 → Fin 2 → K} (h : SecondPairCons l κ l' κt) (hl : l ≠ 0)
    (j : Fin 4) :
    c47N (pC l) (mC κ) (mC κt) X 0 * c47L (pC l) (mC κ) (pC l') X j =
      c47N (pC l) (mC κ) (mC κt) X j * c47L (pC l) (mC κ) (pC l') X 0 := by
  apply sub_eq_zero.mp
  apply MvPolynomial.funext
  intro w
  rw [map_zero, map_sub, map_mul, map_mul, eval_c47N, eval_c47L, eval_c47N, eval_c47L]
  exact c47E_eq_zero h hl w j

/-- A linear form `a·(X i - X k) + b·(X j - X k)` (with `i, j, k` distinct) is nonzero whenever
`a ≠ 0 ∨ b ≠ 0`. -/
private theorem lin2_ne_zero {n : ℕ} {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (C a * (X i - X k) + C b * (X j - X k) : MvPolynomial (Fin n) K) ≠ 0 := by
  intro h0
  rcases hab with ha | hb
  · have := congrArg (eval (Pi.single i 1)) h0
    simp [hij.symm, hik.symm] at this
    exact ha this
  · have := congrArg (eval (Pi.single j 1)) h0
    simp [hij, hjk.symm] at this
    exact hb this

/-- If `a·(X i - X k) + b·(X j - X k) = 0` (with `i, j, k` distinct), then `a = 0 ∧ b = 0`. -/
private theorem lin2_eq_zero {n : ℕ} {a b : K} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h0 : (C a * (X i - X k) + C b * (X j - X k) : MvPolynomial (Fin n) K) = 0) :
    a = 0 ∧ b = 0 := by
  constructor
  · have := congrArg (eval (Pi.single i 1)) h0
    simpa [Pi.single_apply, hij.symm, hik.symm] using this
  · have := congrArg (eval (Pi.single j 1)) h0
    simpa [Pi.single_apply, hij, hjk.symm] using this

/-- If `a·(X i - X k) + b·(X j - X k) + c·X m ≠ 0` whenever `a ≠ 0 ∨ b ≠ 0` and `m ∉ {i, j}`. -/
private theorem lin2_add_ne_zero {n : ℕ} {a b c : K} (hab : a ≠ 0 ∨ b ≠ 0) {i j k m : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hmi : m ≠ i) (hmj : m ≠ j) :
    (C a * (X i - X k) + C b * (X j - X k) + C c * X m : MvPolynomial (Fin n) K) ≠ 0 := by
  intro h0
  rcases hab with ha | hb
  · have := congrArg (eval (Pi.single i 1)) h0
    simp [hij.symm, hik.symm, hmi] at this
    exact ha this
  · have := congrArg (eval (Pi.single j 1)) h0
    simp [hij, hjk.symm, hmj] at this
    exact hb this

private theorem ne_zero_of_aeval {n m : ℕ} (σ : Fin n → MvPolynomial (Fin m) K)
    {p : MvPolynomial (Fin n) K} (h : aeval σ p ≠ 0) : p ≠ 0 :=
  fun hp ↦ h (by rw [hp, map_zero])

private theorem c47e_ne_zero {l : Fin 4 → K} (h01 : l 0 ≠ 0 ∨ l 1 ≠ 0) (i : Fin 4) (q : Fin 3) :
    c47e (pC l) (X : Fin 11 → MvPolynomial (Fin 11) K) i q ≠ 0 := by
  have hℓ : ∀ ℓ : Fin 4, c47lin (pC l) (lowerVecVal (X : Fin 11 → MvPolynomial (Fin 11) K) 0 ℓ) ≠ 0 := by
    intro ℓ h0
    rcases h01 with h0' | h1'
    · fin_cases ℓ
      · have := congrArg (eval (Pi.single 1 1)) h0; simp [c47lin, lowerVecVal, pC] at this; exact h0' this
      · have := congrArg (eval (Pi.single 1 1)) h0; simp [c47lin, lowerVecVal, pC] at this; exact h0' this
      · have := congrArg (eval (Pi.single 1 1)) h0; simp [c47lin, lowerVecVal, pC] at this; exact h0' this
      · have := congrArg (eval (Pi.single 2 1)) h0; simp [c47lin, lowerVecVal, pC] at this; exact h0' this
    · fin_cases ℓ
      · have := congrArg (eval (Pi.single 2 1)) h0; simp [c47lin, lowerVecVal, pC] at this; exact h1' this
      · have := congrArg (eval (Pi.single 2 1)) h0; simp [c47lin, lowerVecVal, pC] at this; exact h1' this
      · have := congrArg (eval (Pi.single 3 1)) h0; simp [c47lin, lowerVecVal, pC] at this; exact h1' this
      · have := congrArg (eval (Pi.single 3 1)) h0; simp [c47lin, lowerVecVal, pC] at this; exact h1' this
  exact hℓ (upLow i q)

/-! ## Section 2: Unconditional nonvanishing of `L₀` -/

/-- The upper linear polynomial `L₀ = c47L l κ l' X 0` is unconditionally nonzero in
`MvPolynomial (Fin 11) K` whenever `(l 0, l 1) ≠ 0`, `(l 2, l 3) ≠ 0`, `l' ≠ 0`, and `κ ≠ 0`. -/
private theorem c47L_zero_ne_zero {l l' : Fin 4 → K} {κ : Fin 2 → Fin 2 → K}
    (h01 : l 0 ≠ 0 ∨ l 1 ≠ 0) (h23 : l 2 ≠ 0 ∨ l 3 ≠ 0) (hl' : l' ≠ 0) (hκ : κ ≠ 0) :
    c47L (pC l) (mC κ) (pC l') X 0 ≠ 0 := by
  by_cases hm01 : l' 0 ≠ 0 ∨ l' 1 ≠ 0
  · -- Specialize z₁ = z₂ = z₃ = z₄ = 0, killing all lower numerators x_q.
    let σ : Fin 11 → MvPolynomial (Fin 6) K :=
      ![0, 0, 0, 0, 0, X 0, X 1, X 2, X 3, X 4, X 5]
    refine ne_zero_of_aeval σ ?_
    rw [aeval_c47L_X]
    have hfac :
        c47L (pC l) (mC κ) (pC l') σ 0 =
          (C (l' 0) * (X 0 - X 2) + C (l' 1) * (X 1 - X 2)) *
          (C (l 2) * (X 0 - X 3) + C (l 3) * (X 1 - X 3)) *
          (C (l 2) * (X 0 - X 4) + C (l 3) * (X 2 - X 4)) *
          (C (l 2) * (X 1 - X 5) + C (l 3) * (X 2 - X 5)) := by
      simp only [σ, c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow,
        pC, mC, Matrix.cons_val]
      ring
    rw [hfac]
    exact mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero
          (lin2_ne_zero hm01 (by decide) (by decide) (by decide))
          (lin2_ne_zero h23 (by decide) (by decide) (by decide)))
        (lin2_ne_zero h23 (by decide) (by decide) (by decide)))
      (lin2_ne_zero h23 (by decide) (by decide) (by decide))
  · push Not at hm01
    obtain ⟨hm0, hm1⟩ := hm01
    have hm23 : l' 2 ≠ 0 ∨ l' 3 ≠ 0 := by
      by_contra hc; push Not at hc
      apply hl'; funext a; fin_cases a <;> simp [hm0, hm1, hc.1, hc.2]
    by_cases hc2 : κ 0 0 + κ 0 1 ≠ 0 ∨ κ 1 0 + κ 1 1 ≠ 0
    · rcases hm23 with hm2 | hm3
      · let σ : Fin 11 → MvPolynomial (Fin 4) K := ![0, X 0, X 1, X 2, X 3, 0, 0, 0, 1, 0, 0]
        refine ne_zero_of_aeval σ ?_
        rw [aeval_c47L_X]
        have hfac :
            c47L (pC l) (mC κ) (pC l') σ 0 =
              C (l' 2) *
              (C (κ 0 0 + κ 0 1) * (X 0 - X 2) + C (κ 1 0 + κ 1 1) * (X 1 - X 2)) *
              (C (l 0) * (X 0 - X 3) + C (l 1) * (X 1 - X 3)) *
              (C (l 0) * (X 0 - X 3) + C (l 1) * (X 2 - X 3)) := by
          simp only [σ, c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal,
            upLow, pC, mC, hm0, hm1, map_add, map_zero, Matrix.cons_val]
          ring
        rw [hfac]
        exact mul_ne_zero
          (mul_ne_zero
            (mul_ne_zero (C_ne_zero.mpr hm2)
              (lin2_ne_zero hc2 (by decide) (by decide) (by decide)))
            (lin2_ne_zero h01 (by decide) (by decide) (by decide)))
          (lin2_ne_zero h01 (by decide) (by decide) (by decide))
      · let σ : Fin 11 → MvPolynomial (Fin 4) K := ![0, X 0, X 1, X 2, X 3, 0, 0, 0, 0, 1, 0]
        refine ne_zero_of_aeval σ ?_
        rw [aeval_c47L_X]
        have hfac :
            c47L (pC l) (mC κ) (pC l') σ 0 =
              C (l' 3) *
              (C (κ 0 0 + κ 0 1) * (X 0 - X 3) + C (κ 1 0 + κ 1 1) * (X 1 - X 3)) *
              (C (l 0) * (X 0 - X 2) + C (l 1) * (X 1 - X 2)) *
              (C (l 0) * (X 0 - X 3) + C (l 1) * (X 2 - X 3)) := by
          simp only [σ, c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal,
            upLow, pC, mC, hm0, hm1, map_add, map_zero, Matrix.cons_val]
          ring
        rw [hfac]
        exact mul_ne_zero
          (mul_ne_zero
            (mul_ne_zero (C_ne_zero.mpr hm3)
              (lin2_ne_zero hc2 (by decide) (by decide) (by decide)))
            (lin2_ne_zero h01 (by decide) (by decide) (by decide)))
          (lin2_ne_zero h01 (by decide) (by decide) (by decide))
    · -- Here c₂ = 0, so κ 0 1 = -κ 0 0, κ 1 1 = -κ 1 0, and c₀ = (κ 0 0, κ 1 0) ≠ 0.
      push Not at hc2
      have hk01 : κ 0 1 = -κ 0 0 := eq_neg_of_add_eq_zero_right hc2.1
      have hk11 : κ 1 1 = -κ 1 0 := eq_neg_of_add_eq_zero_right hc2.2
      have hc0 : κ 0 0 ≠ 0 ∨ κ 1 0 ≠ 0 := by
        by_contra hc; push Not at hc
        apply hκ; funext a b; fin_cases a <;> fin_cases b <;> simp [hk01, hk11, hc.1, hc.2]
      intro hL0
      -- Step 1: specialize z₆ = z₇ = z₈ = z₉ = z₁₀ = 0, cancel l_lo(Δ₂), then set z₃ = z₄.
      let σ5 : Fin 11 → MvPolynomial (Fin 5) K := ![0, X 0, X 1, X 2, X 3, X 4, 0, 0, 0, 0, 0]
      have h5 := congrArg (aeval σ5) hL0
      rw [map_zero, aeval_c47L_X] at h5
      set Q5 : MvPolynomial (Fin 5) K :=
        C (l' 2) * (-X 4 * (C (κ 0 0) * (X 0 - X 2) + C (κ 1 0) * (X 1 - X 2))) *
          (C (l 0) * (X 0 - X 3) + C (l 1) * (X 1 - X 3) + C (l 2) * X 4) +
        C (l' 3) * (-X 4 * (C (κ 0 0) * (X 0 - X 3) + C (κ 1 0) * (X 1 - X 3))) *
          (C (l 0) * (X 0 - X 2) + C (l 1) * (X 1 - X 2) + C (l 2) * X 4)
      have h5fac :
          c47L (pC l) (mC κ) (pC l') σ5 0 =
            (C (l 0) * (X 0 - X 3) + C (l 1) * (X 2 - X 3)) * Q5 := by
        simp only [σ5, Q5, c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal,
          upLow, pC, mC, hm0, hm1, hk01, hk11, map_neg, map_zero, Matrix.cons_val]
        ring
      rw [h5fac] at h5
      have hQ5 : Q5 = 0 := (mul_eq_zero.mp h5).resolve_left
        (lin2_ne_zero h01 (by decide) (by decide) (by decide))
      let τ : Fin 5 → MvPolynomial (Fin 4) K := ![X 0, X 1, X 2, X 2, X 3]
      have h5b := congrArg (aeval τ) hQ5
      rw [map_zero] at h5b
      have h5bfac : aeval τ Q5 =
          -(C (l' 2 + l' 3) * X 3 *
            (C (κ 0 0) * (X 0 - X 2) + C (κ 1 0) * (X 1 - X 2)) *
            (C (l 0) * (X 0 - X 2) + C (l 1) * (X 1 - X 2) + C (l 2) * X 3)) := by
        simp only [Q5, τ, map_add, map_sub, map_mul, map_neg, aeval_C, MvPolynomial.algebraMap_eq,
          aeval_X, Matrix.cons_val]
        ring
      rw [h5bfac, neg_eq_zero] at h5b
      have hm23_sum : l' 2 + l' 3 = 0 := by
        have h1 : (X 3 : MvPolynomial (Fin 4) K) ≠ 0 := X_ne_zero 3
        have h2 := lin2_ne_zero (n := 4) hc0 (i := 0) (j := 1) (k := 2)
          (by decide) (by decide) (by decide)
        have h3 := lin2_add_ne_zero (n := 4) h01 (c := l 2) (i := 0) (j := 1) (k := 2) (m := 3)
          (by decide) (by decide) (by decide) (by decide) (by decide)
        have := ((mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h5b).resolve_right h3)).resolve_right h2)).resolve_right h1)
        exact C_eq_zero.mp this
      have hm3_eq : l' 3 = -l' 2 := eq_neg_of_add_eq_zero_right hm23_sum
      -- Step 2: specialize z₅ = z₇ = z₈ = z₉ = z₁₀ = 0, z₆ = X 4.
      let σ6 : Fin 11 → MvPolynomial (Fin 5) K := ![0, X 0, X 1, X 2, X 3, 0, X 4, 0, 0, 0, 0]
      have h6 := congrArg (aeval σ6) hL0
      rw [map_zero, aeval_c47L_X] at h6
      have h6fac :
          c47L (pC l) (mC κ) (pC l') σ6 0 =
            C (l' 2) * X 4 *
            (C (κ 0 0) * (X 0 - X 2) + C (κ 1 0) * (X 1 - X 2)) *
            (C (l 0) * (X 0 - X 3) + C (l 1) * (X 1 - X 3)) *
            (C (l 0) * (X 0 - X 3) + C (l 1) * (X 2 - X 3) + C (l 2) * X 4) := by
        simp only [σ6, c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal,
          upLow, pC, mC, hm0, hm1, hk01, hk11, hm3_eq, map_neg, map_zero, Matrix.cons_val]
        ring
      rw [h6fac] at h6
      have h1 : (X 4 : MvPolynomial (Fin 5) K) ≠ 0 := X_ne_zero 4
      have h2 := lin2_ne_zero (n := 5) hc0 (i := 0) (j := 1) (k := 2)
        (by decide) (by decide) (by decide)
      have h3 := lin2_ne_zero (n := 5) h01 (i := 0) (j := 1) (k := 3)
        (by decide) (by decide) (by decide)
      have h4 := lin2_add_ne_zero (n := 5) h01 (c := l 2) (i := 0) (j := 2) (k := 3) (m := 4)
        (by decide) (by decide) (by decide) (by decide) (by decide)
      have hm2_zero : l' 2 = 0 := C_eq_zero.mp
        ((mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h6).resolve_right h4)).resolve_right h3)).resolve_right h2)).resolve_right h1)
      rcases hm23 with h | h
      · exact h hm2_zero
      · exact h (by simp [hm3_eq, hm2_zero])

/-! ## Section 3: All-pairs consistency and reversal symmetry `ρ` -/

/-- All-pairs polynomial consistency `Nᵢ Lⱼ = Nⱼ Lᵢ` in `MvPolynomial (Fin 11) K`. -/
private def AllPairsCons (l : Fin 4 → K) (κ : Fin 2 → Fin 2 → K) (l' : Fin 4 → K)
    (κt : Fin 2 → Fin 2 → K) : Prop :=
  ∀ i j : Fin 4,
    c47N (pC l) (mC κ) (mC κt) X i * c47L (pC l) (mC κ) (pC l') X j =
      c47N (pC l) (mC κ) (mC κt) X j * c47L (pC l) (mC κ) (pC l') X i

private theorem allPairsCons_of [Infinite K] {l l' : Fin 4 → K} {κ κt : Fin 2 → Fin 2 → K}
    (hS : SecondPairCons l κ l' κt) (h01 : l 0 ≠ 0 ∨ l 1 ≠ 0) (h23 : l 2 ≠ 0 ∨ l 3 ≠ 0)
    (hl' : l' ≠ 0) (hκ : κ ≠ 0) : AllPairsCons l κ l' κt := by
  have hl : l ≠ 0 := by rintro rfl; simp at h01
  have hL0 : c47L (pC l) (mC κ) (pC l') X 0 ≠ 0 := c47L_zero_ne_zero h01 h23 hl' hκ
  intro i j
  have hi := c47E_poly_X hS hl i
  have hj := c47E_poly_X hS hl j
  have hmul :
      c47L (pC l) (mC κ) (pC l') X 0 *
        (c47N (pC l) (mC κ) (mC κt) X i * c47L (pC l) (mC κ) (pC l') X j -
          c47N (pC l) (mC κ) (mC κt) X j * c47L (pC l) (mC κ) (pC l') X i) = 0 := by
    calc
      c47L (pC l) (mC κ) (pC l') X 0 *
          (c47N (pC l) (mC κ) (mC κt) X i * c47L (pC l) (mC κ) (pC l') X j -
            c47N (pC l) (mC κ) (mC κt) X j * c47L (pC l) (mC κ) (pC l') X i)
        = (c47N (pC l) (mC κ) (mC κt) X i * c47L (pC l) (mC κ) (pC l') X 0) *
            c47L (pC l) (mC κ) (pC l') X j -
          (c47N (pC l) (mC κ) (mC κt) X j * c47L (pC l) (mC κ) (pC l') X 0) *
            c47L (pC l) (mC κ) (pC l') X i := by ring
      _ = (c47N (pC l) (mC κ) (mC κt) X 0 * c47L (pC l) (mC κ) (pC l') X i) *
            c47L (pC l) (mC κ) (pC l') X j -
          (c47N (pC l) (mC κ) (mC κt) X 0 * c47L (pC l) (mC κ) (pC l') X j) *
            c47L (pC l) (mC κ) (pC l') X i := by rw [← hi, ← hj]
      _ = 0 := by ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hL0)

/-- Lattice-reversal action on `l` / `l'`: swaps slots `1 ↔ 3` and `4 ↔ 6`. -/
private def revVec (v : Fin 4 → K) : Fin 4 → K := ![-(v 0 + v 1), v 1, -(v 2 + v 3), v 3]

/-- Lattice-reversal action on `2 × 2` matrices `κ` / `κt`. -/
private def revMat (M : Fin 2 → Fin 2 → K) : Fin 2 → Fin 2 → K :=
  ![![M 0 0 + M 0 1 + M 1 0 + M 1 1, -(M 0 1 + M 1 1)], ![-(M 1 0 + M 1 1), M 1 1]]

/-- Lattice-reversal permutation of the 11 basepoint coordinates `z`. -/
private def revZ {R : Type*} (z : Fin 11 → R) : Fin 11 → R :=
  ![z 0, z 4, z 3, z 2, z 1, z 10, z 9, z 7, z 8, z 6, z 5]

private def revIdx : Fin 4 → Fin 4 := ![3, 2, 1, 0]

private theorem c47lin_rev (l : Fin 4 → K) (ℓ : Fin 4) :
    c47lin (pC (revVec l)) (lowerVecVal (X : Fin 11 → MvPolynomial (Fin 11) K) 0 ℓ) =
      c47lin (pC l) (lowerVecVal (revZ X) 0 (revIdx ℓ)) := by
  fin_cases ℓ <;>
    simp [c47lin, lowerVecVal, revVec, revZ, revIdx, pC] <;>
    ring

private theorem c47num_rev (κ : Fin 2 → Fin 2 → K) (ℓ : Fin 4) :
    c47num (mC (revMat κ)) (lowerVecVal (X : Fin 11 → MvPolynomial (Fin 11) K) 0 ℓ) =
      c47num (mC κ) (lowerVecVal (revZ X) 0 (revIdx ℓ)) := by
  fin_cases ℓ <;>
    simp [c47num, lowerVecVal, revMat, revZ, revIdx, mC] <;>
    ring

private theorem c47N_rev (l : Fin 4 → K) (κ κt : Fin 2 → Fin 2 → K) (i : Fin 4) :
    c47N (pC (revVec l)) (mC (revMat κ)) (mC (revMat κt)) X i =
      aeval (revZ X) (c47N (pC l) (mC κ) (mC κt) X (revIdx i)) := by
  rw [aeval_c47N_X]
  simp only [c47N, c47x, c47e, c47num_rev, c47lin_rev]
  fin_cases i <;>
    simp [c47D1, c47D2, upLow, revIdx, revMat, revZ, mC] <;>
    ring

private theorem c47L_rev (l : Fin 4 → K) (κ : Fin 2 → Fin 2 → K) (l' : Fin 4 → K) (i : Fin 4) :
    c47L (pC (revVec l)) (mC (revMat κ)) (pC (revVec l')) X i =
      aeval (revZ X) (c47L (pC l) (mC κ) (pC l') X (revIdx i)) := by
  rw [aeval_c47L_X]
  simp only [c47L, c47x, c47e, c47num_rev, c47lin_rev]
  fin_cases i <;>
    simp [c47D1, c47D2, upLow, revIdx, revVec, revZ, pC] <;>
    ring

private theorem allPairsCons_rev {l l' : Fin 4 → K} {κ κt : Fin 2 → Fin 2 → K}
    (h : AllPairsCons l κ l' κt) :
    AllPairsCons (revVec l) (revMat κ) (revVec l') (revMat κt) := by
  intro i j
  rw [c47N_rev, c47L_rev, c47N_rev, c47L_rev, ← map_mul, ← map_mul, h (revIdx i) (revIdx j)]

private theorem revVec_01 {v : Fin 4 → K} (h : v 0 ≠ 0 ∨ v 1 ≠ 0) :
    revVec v 0 ≠ 0 ∨ revVec v 1 ≠ 0 := by
  by_contra hc; push Not at hc
  simp only [revVec, Matrix.cons_val] at hc
  rcases h with h0 | h1
  · exact h0 (by linear_combination -hc.1 - hc.2)
  · exact h1 hc.2

private theorem revVec_23 {v : Fin 4 → K} (h : v 2 ≠ 0 ∨ v 3 ≠ 0) :
    revVec v 2 ≠ 0 ∨ revVec v 3 ≠ 0 := by
  by_contra hc; push Not at hc
  simp only [revVec, Matrix.cons_val] at hc
  rcases h with h2 | h3
  · exact h2 (by linear_combination -hc.1 - hc.2)
  · exact h3 hc.2

private theorem revVec_ne_zero {v : Fin 4 → K} (h : v ≠ 0) : revVec v ≠ 0 := by
  intro h0
  apply h; funext a
  have h0' := congrFun h0 0; have h1' := congrFun h0 1
  have h2' := congrFun h0 2; have h3' := congrFun h0 3
  simp only [revVec, Pi.zero_apply, Matrix.cons_val] at h0' h1' h2' h3'
  fin_cases a <;> simp only [Pi.zero_apply]
  · change v 0 = 0; linear_combination -h0' - h1'
  · exact h1'
  · change v 2 = 0; linear_combination -h2' - h3'
  · exact h3'

private theorem eq_zero_of_revMat_eq_zero {M : Fin 2 → Fin 2 → K} (h : revMat M = 0) : M = 0 := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp only [revMat, Pi.zero_apply, Matrix.cons_val] at h00 h01 h10 h11
  funext a b; fin_cases a <;> fin_cases b <;> simp only [Pi.zero_apply]
  · change M 0 0 = 0; linear_combination h00 + h01 + h10 + h11
  · change M 0 1 = 0; linear_combination -h01 - h11
  · change M 1 0 = 0; linear_combination -h10 - h11
  · exact h11

private theorem revMat_c2_ne_zero {κ : Fin 2 → Fin 2 → K}
    (hc0 : κ 0 0 ≠ 0 ∨ κ 1 0 ≠ 0) :
    revMat κ 0 0 + revMat κ 0 1 ≠ 0 ∨ revMat κ 1 0 + revMat κ 1 1 ≠ 0 := by
  by_contra hc; push Not at hc
  simp only [revMat, Matrix.cons_val] at hc
  rcases hc0 with h0 | h1
  · exact h0 (by linear_combination hc.1 + hc.2)
  · exact h1 (by linear_combination -hc.2)

/-! ## Section 4: Case 1 (`l' 2 ≠ 0 ∨ l' 3 ≠ 0`, with `c₂ ≠ 0`) -/

/-- When `l' 2 ≠ 0 ∨ l' 3 ≠ 0` and `c₂ = (κ 0 0 + κ 0 1, κ 1 0 + κ 1 1) ≠ 0`, restricting
`N₀ L₁ = N₁ L₀` to `H₀ = {z₅ = z₆ = z₇ = 0}` immediately forces `κt = 0`. -/
private theorem case_m23_ne_zero {l l' : Fin 4 → K} {κ κt : Fin 2 → Fin 2 → K}
    (hAll : AllPairsCons l κ l' κt) (h01 : l 0 ≠ 0 ∨ l 1 ≠ 0)
    (hm23 : l' 2 ≠ 0 ∨ l' 3 ≠ 0) (hc2 : κ 0 0 + κ 0 1 ≠ 0 ∨ κ 1 0 + κ 1 1 ≠ 0) :
    κt = 0 := by
  let H0 : Fin 11 → MvPolynomial (Fin 7) K :=
    ![0, X 0, X 1, X 2, X 3, 0, 0, 0, X 4, X 5, X 6]
  have hE := congrArg (aeval H0) (hAll 0 1)
  rw [map_mul, map_mul, aeval_c47N_X, aeval_c47L_X, aeval_c47N_X, aeval_c47L_X] at hE
  have hN0 : c47N (pC l) (mC κ) (mC κt) H0 0 = 0 := by
    simp only [H0, c47N, c47D1, c47D2, Matrix.cons_val]; ring
  rw [hN0, zero_mul] at hE
  -- Show L₀(H₀) ≠ 0 by setting (X 4, X 5, X 6) = (1, 0, 0) or (0, 1, 0).
  have hL0 : c47L (pC l) (mC κ) (pC l') H0 0 ≠ 0 := by
    rcases hm23 with hm2 | hm3
    · let τ : Fin 7 → MvPolynomial (Fin 4) K := ![X 0, X 1, X 2, X 3, 1, 0, 0]
      refine ne_zero_of_aeval τ ?_
      rw [aeval_c47L]
      have hfac :
          c47L (pC l) (mC κ) (pC l') (fun k ↦ aeval τ (H0 k)) 0 =
            C (l' 2) *
            (C (κ 0 0 + κ 0 1) * (X 0 - X 2) + C (κ 1 0 + κ 1 1) * (X 1 - X 2)) *
            (C (l 0) * (X 0 - X 3) + C (l 1) * (X 1 - X 3)) *
            (C (l 0) * (X 0 - X 3) + C (l 1) * (X 2 - X 3)) := by
        simp only [H0, τ, c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow,
          pC, mC, map_add, map_zero, aeval_X, Matrix.cons_val]
        ring
      rw [hfac]
      exact mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero (C_ne_zero.mpr hm2)
            (lin2_ne_zero hc2 (by decide) (by decide) (by decide)))
          (lin2_ne_zero h01 (by decide) (by decide) (by decide)))
        (lin2_ne_zero h01 (by decide) (by decide) (by decide))
    · let τ : Fin 7 → MvPolynomial (Fin 4) K := ![X 0, X 1, X 2, X 3, 0, 1, 0]
      refine ne_zero_of_aeval τ ?_
      rw [aeval_c47L]
      have hfac :
          c47L (pC l) (mC κ) (pC l') (fun k ↦ aeval τ (H0 k)) 0 =
            C (l' 3) *
            (C (κ 0 0 + κ 0 1) * (X 0 - X 3) + C (κ 1 0 + κ 1 1) * (X 1 - X 3)) *
            (C (l 0) * (X 0 - X 2) + C (l 1) * (X 1 - X 2)) *
            (C (l 0) * (X 0 - X 3) + C (l 1) * (X 2 - X 3)) := by
        simp only [H0, τ, c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow,
          pC, mC, map_add, map_zero, aeval_X, Matrix.cons_val]
        ring
      rw [hfac]
      exact mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero (C_ne_zero.mpr hm3)
            (lin2_ne_zero hc2 (by decide) (by decide) (by decide)))
          (lin2_ne_zero h01 (by decide) (by decide) (by decide)))
        (lin2_ne_zero h01 (by decide) (by decide) (by decide))
  have hN1 : c47N (pC l) (mC κ) (mC κt) H0 1 = 0 := (mul_eq_zero.mp hE.symm).resolve_right hL0
  -- Decompose N₁(H₀) = A · (e3_0 + e3_1 · X 6) - B · (x3_0 + x3_1 · X 6).
  set x0 := c47x (mC κ) H0 1 0
  set x1 := c47x (mC κ) H0 1 1
  set e0 := c47e (pC l) H0 1 0
  set e1 := c47e (pC l) H0 1 1
  set A : MvPolynomial (Fin 7) K :=
    (C (κt 0 0 + κt 0 1) * (-X 5) + C (κt 1 0 + κt 1 1) * (X 4 - X 5)) * x0 * x1
  set B : MvPolynomial (Fin 7) K :=
    (C (κt 0 0) * (-X 5) + C (κt 1 0) * (X 4 - X 5)) * x1 * e0 +
    (C (κt 0 1) * (-X 5) + C (κt 1 1) * (X 4 - X 5)) * x0 * e1
  set e30 : MvPolynomial (Fin 7) K :=
    C (l 0) * (X 1 - X 3) + C (l 1) * (X 2 - X 3) + C (l 2) * X 4 + C (l 3) * X 5
  set e31 : MvPolynomial (Fin 7) K := -C (l 2 + l 3)
  set x30 : MvPolynomial (Fin 7) K :=
    -(C (κ 0 0) * (X 1 - X 3) * X 4 + C (κ 0 1) * (X 1 - X 3) * X 5 +
      C (κ 1 0) * (X 2 - X 3) * X 4 + C (κ 1 1) * (X 2 - X 3) * X 5)
  set x31 : MvPolynomial (Fin 7) K :=
    C (κ 0 0 + κ 0 1) * (X 1 - X 3) + C (κ 1 0 + κ 1 1) * (X 2 - X 3)
  have hN1_decomp :
      c47N (pC l) (mC κ) (mC κt) H0 1 = A * (e30 + e31 * X 6) - B * (x30 + x31 * X 6) := by
    have hx3 : c47x (mC κ) H0 1 2 = x30 + x31 * X 6 := by
      simp only [x30, x31, H0, c47x, c47num, lowerVecVal, upLow, mC, map_add, Matrix.cons_val]
      ring
    have he3 : c47e (pC l) H0 1 2 = e30 + e31 * X 6 := by
      simp only [e30, e31, H0, c47e, c47lin, lowerVecVal, upLow, pC, map_add, Matrix.cons_val]
      ring
    have hD1 : c47D1 H0 1 = -X 5 := by simp [H0, c47D1]
    have hD2 : c47D2 H0 1 = X 4 - X 5 := by simp [H0, c47D2]
    dsimp only [c47N, A, B]
    rw [hD1, hD2, hx3, he3]
    simp only [mC, map_add]
    ring
  rw [hN1_decomp] at hN1
  -- Specialize X 6 ↦ 0 and X 6 ↦ 1 (none of A, B, e30, e31, x30, x31 contain X 6!).
  let u0 : Fin 7 → MvPolynomial (Fin 7) K := ![X 0, X 1, X 2, X 3, X 4, X 5, 0]
  let u1 : Fin 7 → MvPolynomial (Fin 7) K := ![X 0, X 1, X 2, X 3, X 4, X 5, 1]
  have hfix : ∀ (u : Fin 7 → MvPolynomial (Fin 7) K),
      u 0 = X 0 → u 1 = X 1 → u 2 = X 2 → u 3 = X 3 → u 4 = X 4 → u 5 = X 5 →
      aeval u A = A ∧ aeval u B = B ∧ aeval u e30 = e30 ∧ aeval u e31 = e31 ∧
        aeval u x30 = x30 ∧ aeval u x31 = x31 := by
    intro u hu0 hu1 hu2 hu3 hu4 hu5
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [A, B, e30, e31, x30, x31, x0, x1, e0, e1, H0, c47x, c47e, c47num, c47lin,
        lowerVecVal, upLow, pC, mC, hu0, hu1, hu2, hu3, hu4, hu5]
  obtain ⟨hA0, hB0, he30_0, he31_0, hx30_0, hx31_0⟩ := hfix u0 rfl rfl rfl rfl rfl rfl
  obtain ⟨hA1, hB1, he30_1, he31_1, hx30_1, hx31_1⟩ := hfix u1 rfl rfl rfl rfl rfl rfl
  have hEq0 : A * e30 - B * x30 = 0 := by
    have := congrArg (aeval u0) hN1
    simp only [map_sub, map_mul, map_add, map_zero, hA0, hB0, he30_0, he31_0, hx30_0, hx31_0,
      aeval_X, u0, Matrix.cons_val, mul_zero, add_zero] at this
    exact this
  have hEq1 : A * e31 - B * x31 = 0 := by
    have := congrArg (aeval u1) hN1
    simp only [map_sub, map_mul, map_add, map_zero, hA1, hB1, he30_1, he31_1, hx30_1, hx31_1,
      aeval_X, u1, Matrix.cons_val, mul_one] at this
    linear_combination this - hEq0
  -- Wronskian W = e30 * x31 - x30 * e31 ≠ 0 (evaluate at X 4 = X 5 = 0).
  have hW : e30 * x31 - x30 * e31 ≠ 0 := by
    let τ : Fin 7 → MvPolynomial (Fin 4) K := ![X 0, X 1, X 2, X 3, 0, 0, 0]
    refine ne_zero_of_aeval τ ?_
    have hfac : aeval τ (e30 * x31 - x30 * e31) =
        (C (l 0) * (X 1 - X 3) + C (l 1) * (X 2 - X 3)) *
        (C (κ 0 0 + κ 0 1) * (X 1 - X 3) + C (κ 1 0 + κ 1 1) * (X 2 - X 3)) := by
      simp only [e30, e31, x30, x31, τ, map_sub, map_mul, map_add, map_neg, aeval_C,
        MvPolynomial.algebraMap_eq, aeval_X, Matrix.cons_val]
      ring
    rw [hfac]
    exact mul_ne_zero
      (lin2_ne_zero h01 (by decide) (by decide) (by decide))
      (lin2_ne_zero hc2 (by decide) (by decide) (by decide))
  have hA : A = 0 := (mul_eq_zero.mp (show A * (e30 * x31 - x30 * e31) = 0 by
    linear_combination x31 * hEq0 - x30 * hEq1)).resolve_right hW
  have hB : B = 0 := (mul_eq_zero.mp (show B * (e30 * x31 - x30 * e31) = 0 by
    linear_combination e31 * hEq0 - e30 * hEq1)).resolve_right hW
  -- From A = 0, read off κt 0 0 + κt 0 1 = 0 and κt 1 0 + κt 1 1 = 0.
  have hx0 : x0 ≠ 0 := by
    have hx0_eq : x0 = X 4 * (C (κ 0 0 + κ 0 1) * (X 0 - X 2) + C (κ 1 0 + κ 1 1) * (X 1 - X 2)) := by
      simp only [x0, H0, c47x, c47num, lowerVecVal, upLow, mC, map_add, Matrix.cons_val]; ring
    rw [hx0_eq]
    exact mul_ne_zero (X_ne_zero 4) (lin2_ne_zero hc2 (by decide) (by decide) (by decide))
  have hx1 : x1 ≠ 0 := by
    have hx1_eq : x1 = X 5 * (C (κ 0 0 + κ 0 1) * (X 0 - X 3) + C (κ 1 0 + κ 1 1) * (X 1 - X 3)) := by
      simp only [x1, H0, c47x, c47num, lowerVecVal, upLow, mC, map_add, Matrix.cons_val]; ring
    rw [hx1_eq]
    exact mul_ne_zero (X_ne_zero 5) (lin2_ne_zero hc2 (by decide) (by decide) (by decide))
  have hlinA : (C (κt 0 0 + κt 0 1) * (-X 5) + C (κt 1 0 + κt 1 1) * (X 4 - X 5) :
      MvPolynomial (Fin 7) K) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hA).resolve_right hx1)).resolve_right hx0
  have ht1 : κt 1 0 + κt 1 1 = 0 := by
    have := congrArg (eval (Pi.single 4 1)) hlinA
    simpa [Pi.single_apply] using this
  have ht0 : κt 0 0 + κt 0 1 = 0 := by
    have := congrArg (eval (Pi.single 5 1)) hlinA
    simp [ht1] at this
    linear_combination -this
  have hkt01 : κt 0 1 = -κt 0 0 := eq_neg_of_add_eq_zero_right ht0
  have hkt11 : κt 1 1 = -κt 1 0 := eq_neg_of_add_eq_zero_right ht1
  -- Substitute into B = 0: B = (κt 0 0 * (-X 5) + κt 1 0 * (X 4 - X 5)) * (x1 * e0 - x0 * e1).
  have hBfac : B = (C (κt 0 0) * (-X 5) + C (κt 1 0) * (X 4 - X 5)) * (x1 * e0 - x0 * e1) := by
    dsimp only [B]; rw [hkt01, hkt11]; simp only [map_neg]; ring
  rw [hBfac] at hB
  have hW01 : x1 * e0 - x0 * e1 ≠ 0 := by
    let τ : Fin 7 → MvPolynomial (Fin 4) K := ![X 0, X 1, X 2, X 3, 1, 0, 0]
    refine ne_zero_of_aeval τ ?_
    have hfac : aeval τ (x1 * e0 - x0 * e1) =
        -((C (κ 0 0 + κ 0 1) * (X 0 - X 2) + C (κ 1 0 + κ 1 1) * (X 1 - X 2)) *
          (C (l 0) * (X 0 - X 3) + C (l 1) * (X 1 - X 3))) := by
      simp only [x0, x1, e0, e1, map_sub, map_mul, aeval_c47x, aeval_c47e]
      have hH0τ : (fun k ↦ aeval τ (H0 k)) = ![0, X 0, X 1, X 2, X 3, 0, 0, 0, 1, 0, 0] := by
        funext k; fin_cases k <;> simp [H0, τ]
      rw [hH0τ]
      simp only [c47x, c47e, c47num, c47lin, lowerVecVal, upLow, pC, mC, map_add, Matrix.cons_val]
      ring
    rw [hfac, neg_ne_zero]
    exact mul_ne_zero
      (lin2_ne_zero hc2 (by decide) (by decide) (by decide))
      (lin2_ne_zero h01 (by decide) (by decide) (by decide))
  have hlinB : (C (κt 0 0) * (-X 5) + C (κt 1 0) * (X 4 - X 5) : MvPolynomial (Fin 7) K) = 0 :=
    (mul_eq_zero.mp hB).resolve_right hW01
  have hkt10 : κt 1 0 = 0 := by
    have := congrArg (eval (Pi.single 4 1)) hlinB
    simpa [Pi.single_apply] using this
  have hkt00 : κt 0 0 = 0 := by
    have := congrArg (eval (Pi.single 5 1)) hlinB
    simp [hkt10] at this
    exact this
  funext a b; fin_cases a <;> fin_cases b <;> simp [hkt00, hkt10, hkt01, hkt11]

/-! ## Section 5: Case 2 (`l' 2 = 0 ∧ l' 3 = 0`, with `c₂ ≠ 0`) -/

/-- The factored upper-cubic expression `Qᵢ(r₀, r₁)` once `κt a b = l' a * r b`. -/
private def c47Q {R : Type*} [CommRing R] (l : Fin 4 → R) (κ : Fin 2 → Fin 2 → R) (r0 r1 : R)
    (z : Fin 11 → R) (i : Fin 4) : R :=
  r0 * c47x κ z i 1 * (c47x κ z i 0 * c47e l z i 2 - c47x κ z i 2 * c47e l z i 0) +
  r1 * c47x κ z i 0 * (c47x κ z i 1 * c47e l z i 2 - c47x κ z i 2 * c47e l z i 1)

private theorem map_c47Q {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (l : Fin 4 → R) (κ : Fin 2 → Fin 2 → R) (r0 r1 : R) (z : Fin 11 → R) (i : Fin 4) :
    φ (c47Q l κ r0 r1 z i) =
      c47Q (φ ∘ l) (fun a b ↦ φ (κ a b)) (φ r0) (φ r1) (φ ∘ z) i := by
  fin_cases i <;>
    simp [c47Q, c47x, c47e, c47num, c47lin, lowerVecVal, upLow]

private theorem aeval_c47Q_X {m : ℕ} (σ : Fin 11 → MvPolynomial (Fin m) K)
    (l : Fin 4 → K) (κ : Fin 2 → Fin 2 → K) (r0 r1 : K) (i : Fin 4) :
    aeval σ (c47Q (pC l) (mC κ) (C r0) (C r1) X i) =
      c47Q (pC l) (mC κ) (C r0) (C r1) σ i := by
  change (aeval σ).toRingHom (c47Q (pC l) (mC κ) (C r0) (C r1) X i) = _
  rw [map_c47Q]
  congr 1
  · funext a; simp [pC]
  · funext a b; simp [mC]
  · simp
  · simp
  · funext k; simp

private theorem eval_c47Q (v : Fin 11 → K) (l : Fin 4 → K) (κ : Fin 2 → Fin 2 → K) (r0 r1 : K)
    (i : Fin 4) :
    eval v (c47Q (pC l) (mC κ) (C r0) (C r1) X i) = c47Q l κ r0 r1 v i := by
  rw [map_c47Q]
  congr 1
  · funext a; simp [pC]
  · funext a b; simp [mC]
  · simp
  · simp
  · funext k; simp

private theorem e0_r0_or_exc0 {l : Fin 4 → K} {κ : Fin 2 → Fin 2 → K} {r0 r1 : K}
    (h01 : l 0 ≠ 0 ∨ l 1 ≠ 0) (h23 : l 2 ≠ 0 ∨ l 3 ≠ 0)
    (hc2 : κ 0 0 + κ 0 1 ≠ 0 ∨ κ 1 0 + κ 1 1 ≠ 0)
    (hQ01 : c47Q (pC l) (mC κ) (C r0) (C r1) X 0 * c47lin (pC l) (lowerVecVal X 0 3) =
      c47Q (pC l) (mC κ) (C r0) (C r1) X 1 * c47lin (pC l) (lowerVecVal X 0 2)) :
    r0 = 0 ∨ (κ 0 0 = 0 ∧ κ 0 1 = 0 ∧ κ 1 1 = 0 ∧ l 0 = 0 ∧ l 3 = 0) := by
  let V0 : Fin 11 → MvPolynomial (Fin 7) K :=
    ![0, X 0, X 1, X 2, X 3, 0, 0, X 4, 0, X 5, X 6]
  have h := congrArg (aeval V0) (sub_eq_zero.mpr hQ01)
  rw [map_zero, map_sub, map_mul, map_mul, aeval_c47Q_X, aeval_c47Q_X] at h
  set W : MvPolynomial (Fin 7) K :=
    c47x (mC κ) V0 0 2 * c47e (pC l) V0 1 2 - c47x (mC κ) V0 1 2 * c47e (pC l) V0 0 2
  have hfac :
      c47Q (pC l) (mC κ) (C r0) (C r1) V0 0 * aeval V0 (c47lin (pC l) (lowerVecVal X 0 3)) -
        c47Q (pC l) (mC κ) (C r0) (C r1) V0 1 * aeval V0 (c47lin (pC l) (lowerVecVal X 0 2)) =
        -(C r0 * c47x (mC κ) V0 0 1 * c47e (pC l) V0 0 0 * W) := by
    have hx0 : c47x (mC κ) V0 0 0 = 0 := by
      simp only [V0, c47x, c47num, lowerVecVal, upLow, Matrix.cons_val]; ring
    have he3 : aeval V0 (c47lin (pC l) (lowerVecVal X 0 3)) = c47e (pC l) V0 1 2 := by
      simp [c47e, c47lin, lowerVecVal, upLow, pC, V0]
    have he2 : aeval V0 (c47lin (pC l) (lowerVecVal X 0 2)) = c47e (pC l) V0 0 2 := by
      simp [c47e, c47lin, lowerVecVal, upLow, pC, V0]
    have hx0_1 : c47x (mC κ) V0 1 0 = 0 := hx0
    have hx1_1 : c47x (mC κ) V0 1 1 = c47x (mC κ) V0 0 1 := rfl
    have he0_1 : c47e (pC l) V0 1 0 = c47e (pC l) V0 0 0 := rfl
    dsimp only [c47Q, W]
    rw [hx0, hx0_1, hx1_1, he0_1, he2, he3]
    ring
  rw [hfac, neg_eq_zero] at h
  have he0_ne : c47e (pC l) V0 0 0 ≠ 0 := by
    simpa [V0, c47e, c47lin, lowerVecVal, upLow, pC] using
      lin2_ne_zero (n := 7) h01 (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have hx1_ne : c47x (mC κ) V0 0 1 ≠ 0 := by
    let τ : Fin 7 → MvPolynomial (Fin 4) K := ![X 0, X 1, X 2, X 3, 0, 1, 0]
    refine ne_zero_of_aeval τ ?_
    have hx1_eq : aeval τ (c47x (mC κ) V0 0 1) =
        C (κ 0 0 + κ 0 1) * (X 0 - X 3) + C (κ 1 0 + κ 1 1) * (X 1 - X 3) := by
      rw [aeval_c47x]
      have hV : (fun k ↦ aeval τ (V0 k)) = ![0, X 0, X 1, X 2, X 3, 0, 0, 0, 0, 1, 0] := by
        funext k; fin_cases k <;> simp [V0, τ]
      rw [hV]
      simp only [c47x, c47num, lowerVecVal, upLow, mC, map_add, Matrix.cons_val]; ring
    rw [hx1_eq]
    exact lin2_ne_zero hc2 (by decide) (by decide) (by decide)
  rcases mul_eq_zero.mp h with hleft | hW0
  · left
    exact C_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hleft).resolve_right he0_ne)).resolve_right hx1_ne)
  · right
    have hc1_zero : κ 0 1 = 0 ∧ κ 1 1 = 0 := by
      let τ : Fin 7 → MvPolynomial (Fin 4) K := ![X 0, X 1, X 2, X 3, 1, 0, 0]
      have h1 := congrArg (aeval τ) hW0
      rw [map_zero] at h1
      have h1fac : aeval τ W =
          -((C (κ 0 1) * (X 0 - X 3) + C (κ 1 1) * (X 2 - X 3)) *
            (C (l 0) * (X 1 - X 3) + C (l 1) * (X 2 - X 3))) := by
        simp only [W, map_sub, map_mul, aeval_c47x, aeval_c47e]
        have hV : (fun k ↦ aeval τ (V0 k)) = ![0, X 0, X 1, X 2, X 3, 0, 0, 1, 0, 0, 0] := by
          funext k; fin_cases k <;> simp [V0, τ]
        rw [hV]
        simp only [c47x, c47e, c47num, c47lin, lowerVecVal, upLow, pC, mC, Matrix.cons_val]; ring
      rw [h1fac, neg_eq_zero] at h1
      have hlin := (mul_eq_zero.mp h1).resolve_right
        (lin2_ne_zero h01 (by decide) (by decide) (by decide))
      exact lin2_eq_zero (by decide) (by decide) (by decide) hlin
    have hc0 : κ 0 0 ≠ 0 ∨ κ 1 0 ≠ 0 := by simpa [hc1_zero.1, hc1_zero.2] using hc2
    have hl3 : l 3 = 0 := by
      let τ1 : Fin 7 → MvPolynomial (Fin 4) K := ![X 0, X 1, X 2, X 3, 1, 0, 1]
      let τ0 : Fin 7 → MvPolynomial (Fin 4) K := ![X 0, X 1, X 2, X 3, 0, 0, 1]
      have hdiff : aeval τ1 W - aeval τ0 W = 0 := by rw [hW0, map_zero, map_zero, sub_self]
      have hfac : aeval τ1 W - aeval τ0 W =
          -(C (l 3) * (C (κ 0 0) * (X 1 - X 3) + C (κ 1 0) * (X 2 - X 3))) := by
        simp only [W, map_sub, map_mul, aeval_c47x, aeval_c47e]
        have hV1 : (fun k ↦ aeval τ1 (V0 k)) = ![0, X 0, X 1, X 2, X 3, 0, 0, 1, 0, 0, 1] := by
          funext k; fin_cases k <;> simp [V0, τ1]
        have hV0 : (fun k ↦ aeval τ0 (V0 k)) = ![0, X 0, X 1, X 2, X 3, 0, 0, 0, 0, 0, 1] := by
          funext k; fin_cases k <;> simp [V0, τ0]
        rw [hV1, hV0]
        simp only [c47x, c47e, c47num, c47lin, lowerVecVal, upLow, pC, mC,
          hc1_zero.1, hc1_zero.2, map_zero, Matrix.cons_val]; ring
      rw [hfac, neg_eq_zero] at hdiff
      exact C_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right
        (lin2_ne_zero hc0 (by decide) (by decide) (by decide)))
    have hl2 : l 2 ≠ 0 := h23.resolve_right (not_not.mpr hl3)
    have hk00 : κ 0 0 = 0 := by
      have hpt := congrArg (eval (![1, 0, 0, 0, 0, 0, 1] : Fin 7 → K)) hW0
      simp only [W, V0, c47x, c47e, c47num, c47lin, lowerVecVal, upLow, pC, mC,
        hc1_zero.1, hc1_zero.2, hl3, map_add, map_sub, map_mul, map_neg, map_zero,
        eval_C, eval_X, Matrix.cons_val] at hpt
      have : -(κ 0 0 * l 2) = 0 := by linear_combination hpt
      exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_right hl2
    have hk10 : κ 1 0 ≠ 0 := hc0.resolve_left (not_not.mpr hk00)
    have hl0 : l 0 = 0 := by
      have hpt := congrArg (eval (![1, 0, 1, 0, 0, 0, 1] : Fin 7 → K)) hW0
      simp only [W, V0, c47x, c47e, c47num, c47lin, lowerVecVal, upLow, pC, mC,
        hc1_zero.1, hc1_zero.2, hl3, hk00, map_add, map_sub, map_mul, map_neg, map_zero,
        eval_C, eval_X, Matrix.cons_val] at hpt
      have : -(κ 1 0 * l 0) = 0 := by linear_combination hpt
      exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_left hk10
    exact ⟨hk00, hc1_zero.1, hc1_zero.2, hl0, hl3⟩

private theorem e0_r1_or_exc1 {l : Fin 4 → K} {κ : Fin 2 → Fin 2 → K} {r0 r1 : K}
    (h01 : l 0 ≠ 0 ∨ l 1 ≠ 0) (h23 : l 2 ≠ 0 ∨ l 3 ≠ 0)
    (hc2 : κ 0 0 + κ 0 1 ≠ 0 ∨ κ 1 0 + κ 1 1 ≠ 0)
    (hQ01 : c47Q (pC l) (mC κ) (C r0) (C r1) X 0 * c47lin (pC l) (lowerVecVal X 0 3) =
      c47Q (pC l) (mC κ) (C r0) (C r1) X 1 * c47lin (pC l) (lowerVecVal X 0 2)) :
    r1 = 0 ∨ (κ 0 0 = 0 ∧ κ 0 1 = 0 ∧ κ 1 0 = 0 ∧ l 0 = 0 ∧ l 2 = 0) := by
  let V1 : Fin 11 → MvPolynomial (Fin 7) K :=
    ![0, X 0, X 1, X 2, X 3, 0, X 4, 0, X 5, 0, X 6]
  have h := congrArg (aeval V1) (sub_eq_zero.mpr hQ01)
  rw [map_zero, map_sub, map_mul, map_mul, aeval_c47Q_X, aeval_c47Q_X] at h
  set W : MvPolynomial (Fin 7) K :=
    c47x (mC κ) V1 0 2 * c47e (pC l) V1 1 2 - c47x (mC κ) V1 1 2 * c47e (pC l) V1 0 2
  have hfac :
      c47Q (pC l) (mC κ) (C r0) (C r1) V1 0 * aeval V1 (c47lin (pC l) (lowerVecVal X 0 3)) -
        c47Q (pC l) (mC κ) (C r0) (C r1) V1 1 * aeval V1 (c47lin (pC l) (lowerVecVal X 0 2)) =
        -(C r1 * c47x (mC κ) V1 0 0 * c47e (pC l) V1 0 1 * W) := by
    have hx1 : c47x (mC κ) V1 0 1 = 0 := by
      simp only [V1, c47x, c47num, lowerVecVal, upLow, Matrix.cons_val]; ring
    have he3 : aeval V1 (c47lin (pC l) (lowerVecVal X 0 3)) = c47e (pC l) V1 1 2 := by
      simp [c47e, c47lin, lowerVecVal, upLow, pC, V1]
    have he2 : aeval V1 (c47lin (pC l) (lowerVecVal X 0 2)) = c47e (pC l) V1 0 2 := by
      simp [c47e, c47lin, lowerVecVal, upLow, pC, V1]
    have hx1_1 : c47x (mC κ) V1 1 1 = 0 := hx1
    have hx0_1 : c47x (mC κ) V1 1 0 = c47x (mC κ) V1 0 0 := rfl
    have he1_1 : c47e (pC l) V1 1 1 = c47e (pC l) V1 0 1 := rfl
    dsimp only [c47Q, W]
    rw [hx1, hx1_1, hx0_1, he1_1, he2, he3]
    ring
  rw [hfac, neg_eq_zero] at h
  have he1_ne : c47e (pC l) V1 0 1 ≠ 0 := by
    simpa [V1, c47e, c47lin, lowerVecVal, upLow, pC] using
      lin2_ne_zero (n := 7) h01 (i := 0) (j := 1) (k := 3) (by decide) (by decide) (by decide)
  have hx0_ne : c47x (mC κ) V1 0 0 ≠ 0 := by
    let τ : Fin 7 → MvPolynomial (Fin 4) K := ![X 0, X 1, X 2, X 3, 0, 1, 0]
    refine ne_zero_of_aeval τ ?_
    have hx0_eq : aeval τ (c47x (mC κ) V1 0 0) =
        C (κ 0 0 + κ 0 1) * (X 0 - X 2) + C (κ 1 0 + κ 1 1) * (X 1 - X 2) := by
      rw [aeval_c47x]
      have hV : (fun k ↦ aeval τ (V1 k)) = ![0, X 0, X 1, X 2, X 3, 0, 0, 0, 1, 0, 0] := by
        funext k; fin_cases k <;> simp [V1, τ]
      rw [hV]
      simp only [c47x, c47num, lowerVecVal, upLow, mC, map_add, Matrix.cons_val]; ring
    rw [hx0_eq]
    exact lin2_ne_zero hc2 (by decide) (by decide) (by decide)
  rcases mul_eq_zero.mp h with hleft | hW0
  · left
    exact C_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hleft).resolve_right he1_ne)).resolve_right hx0_ne)
  · right
    have hc0_zero : κ 0 0 = 0 ∧ κ 1 0 = 0 := by
      let τ : Fin 7 → MvPolynomial (Fin 4) K := ![X 0, X 1, X 2, X 3, 1, 0, 0]
      have h1 := congrArg (aeval τ) hW0
      rw [map_zero] at h1
      have h1fac : aeval τ W =
          -((C (κ 0 0) * (X 0 - X 3) + C (κ 1 0) * (X 2 - X 3)) *
            (C (l 0) * (X 1 - X 3) + C (l 1) * (X 2 - X 3))) := by
        simp only [W, map_sub, map_mul, aeval_c47x, aeval_c47e]
        have hV : (fun k ↦ aeval τ (V1 k)) = ![0, X 0, X 1, X 2, X 3, 0, 1, 0, 0, 0, 0] := by
          funext k; fin_cases k <;> simp [V1, τ]
        rw [hV]
        simp only [c47x, c47e, c47num, c47lin, lowerVecVal, upLow, pC, mC, Matrix.cons_val]; ring
      rw [h1fac, neg_eq_zero] at h1
      have hlin := (mul_eq_zero.mp h1).resolve_right
        (lin2_ne_zero h01 (by decide) (by decide) (by decide))
      exact lin2_eq_zero (by decide) (by decide) (by decide) hlin
    have hc1 : κ 0 1 ≠ 0 ∨ κ 1 1 ≠ 0 := by simpa [hc0_zero.1, hc0_zero.2] using hc2
    have hl2 : l 2 = 0 := by
      let τ1 : Fin 7 → MvPolynomial (Fin 4) K := ![X 0, X 1, X 2, X 3, 1, 0, 1]
      let τ0 : Fin 7 → MvPolynomial (Fin 4) K := ![X 0, X 1, X 2, X 3, 0, 0, 1]
      have hdiff : aeval τ1 W - aeval τ0 W = 0 := by rw [hW0, map_zero, map_zero, sub_self]
      have hfac : aeval τ1 W - aeval τ0 W =
          -(C (l 2) * (C (κ 0 1) * (X 1 - X 3) + C (κ 1 1) * (X 2 - X 3))) := by
        simp only [W, map_sub, map_mul, aeval_c47x, aeval_c47e]
        have hV1 : (fun k ↦ aeval τ1 (V1 k)) = ![0, X 0, X 1, X 2, X 3, 0, 1, 0, 0, 0, 1] := by
          funext k; fin_cases k <;> simp [V1, τ1]
        have hV0 : (fun k ↦ aeval τ0 (V1 k)) = ![0, X 0, X 1, X 2, X 3, 0, 0, 0, 0, 0, 1] := by
          funext k; fin_cases k <;> simp [V1, τ0]
        rw [hV1, hV0]
        simp only [c47x, c47e, c47num, c47lin, lowerVecVal, upLow, pC, mC,
          hc0_zero.1, hc0_zero.2, map_zero, Matrix.cons_val]; ring
      rw [hfac, neg_eq_zero] at hdiff
      exact C_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right
        (lin2_ne_zero hc1 (by decide) (by decide) (by decide)))
    have hl3 : l 3 ≠ 0 := h23.resolve_left (not_not.mpr hl2)
    have hk01 : κ 0 1 = 0 := by
      have hpt := congrArg (eval (![1, 0, 0, 0, 0, 0, 1] : Fin 7 → K)) hW0
      simp only [W, V1, c47x, c47e, c47num, c47lin, lowerVecVal, upLow, pC, mC,
        hc0_zero.1, hc0_zero.2, hl2, map_add, map_sub, map_mul, map_neg, map_zero,
        eval_C, eval_X, Matrix.cons_val] at hpt
      have : -(κ 0 1 * l 3) = 0 := by linear_combination hpt
      exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_right hl3
    have hk11 : κ 1 1 ≠ 0 := hc1.resolve_left (not_not.mpr hk01)
    have hl0 : l 0 = 0 := by
      have hpt := congrArg (eval (![1, 0, 1, 0, 0, 0, 1] : Fin 7 → K)) hW0
      simp only [W, V1, c47x, c47e, c47num, c47lin, lowerVecVal, upLow, pC, mC,
        hc0_zero.1, hc0_zero.2, hl2, hk01, map_add, map_sub, map_mul, map_neg, map_zero,
        eval_C, eval_X, Matrix.cons_val] at hpt
      have : -(κ 1 1 * l 0) = 0 := by linear_combination hpt
      exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_left hk11
    exact ⟨hc0_zero.1, hk01, hc0_zero.2, hl0, hl2⟩

/-- When `l' 2 = 0 ∧ l' 3 = 0` and `c₂ ≠ 0`, `AllPairsCons` forces `κt = 0`. -/
private theorem case_m23_eq_zero {l l' : Fin 4 → K} {κ κt : Fin 2 → Fin 2 → K}
    (hAll : AllPairsCons l κ l' κt) (h01 : l 0 ≠ 0 ∨ l 1 ≠ 0) (h23 : l 2 ≠ 0 ∨ l 3 ≠ 0)
    (hm01 : l' 0 ≠ 0 ∨ l' 1 ≠ 0) (hm2 : l' 2 = 0) (hm3 : l' 3 = 0)
    (hc2 : κ 0 0 + κ 0 1 ≠ 0 ∨ κ 1 0 + κ 1 1 ≠ 0) :
    κt = 0 := by
  -- Helper P_i = l' 0 * D1(i) + l' 1 * D2(i).
  let P : Fin 4 → MvPolynomial (Fin 11) K := fun i ↦
    C (l' 0) * c47D1 X i + C (l' 1) * c47D2 X i
  have hL_eq : ∀ i : Fin 4,
      c47L (pC l) (mC κ) (pC l') X i =
        P i * c47e (pC l) X i 0 * c47e (pC l) X i 1 * c47e (pC l) X i 2 := fun i ↦ by
    simp only [c47L, P, pC, hm2, hm3, map_zero, zero_mul, add_zero]
  have hP_ne : ∀ i : Fin 4, P i ≠ 0 := fun i ↦ by
    fin_cases i <;>
      simpa [P, c47D1, c47D2] using lin2_ne_zero (n := 11) hm01 (by decide) (by decide) (by decide)
  -- Lower slopes e_0, e_1, e_2, e_3.
  let e : Fin 4 → MvPolynomial (Fin 11) K := fun ℓ ↦ c47lin (pC l) (lowerVecVal X 0 ℓ)
  have he_ne : ∀ ℓ : Fin 4, e ℓ ≠ 0 := fun ℓ ↦ by
    fin_cases ℓ
    · exact c47e_ne_zero h01 0 0
    · exact c47e_ne_zero h01 0 1
    · exact c47e_ne_zero h01 0 2
    · exact c47e_ne_zero h01 1 2
  -- Cancel common lower slopes in N₀ L₁ = N₁ L₀ and N₀ L₃ = N₃ L₀.
  have h01_eq :
      c47N (pC l) (mC κ) (mC κt) X 0 * P 1 * e 3 =
        c47N (pC l) (mC κ) (mC κt) X 1 * P 0 * e 2 := by
    have h := hAll 0 1
    rw [hL_eq 0, hL_eq 1] at h
    have h' : (e 0 * e 1) *
        (c47N (pC l) (mC κ) (mC κt) X 0 * P 1 * e 3 -
          c47N (pC l) (mC κ) (mC κt) X 1 * P 0 * e 2) = 0 := by
      have : c47e (pC l) X 0 0 = e 0 ∧ c47e (pC l) X 0 1 = e 1 ∧ c47e (pC l) X 0 2 = e 2 ∧
             c47e (pC l) X 1 0 = e 0 ∧ c47e (pC l) X 1 1 = e 1 ∧ c47e (pC l) X 1 2 = e 3 := by
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2] at h
      linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (mul_ne_zero (he_ne 0) (he_ne 1)))
  have h03_eq :
      c47N (pC l) (mC κ) (mC κt) X 0 * P 3 * e 3 =
        c47N (pC l) (mC κ) (mC κt) X 3 * P 0 * e 0 := by
    have h := hAll 0 3
    rw [hL_eq 0, hL_eq 3] at h
    have h' : (e 1 * e 2) *
        (c47N (pC l) (mC κ) (mC κt) X 0 * P 3 * e 3 -
          c47N (pC l) (mC κ) (mC κt) X 3 * P 0 * e 0) = 0 := by
      have : c47e (pC l) X 0 0 = e 0 ∧ c47e (pC l) X 0 1 = e 1 ∧ c47e (pC l) X 0 2 = e 2 ∧
             c47e (pC l) X 3 0 = e 1 ∧ c47e (pC l) X 3 1 = e 2 ∧ c47e (pC l) X 3 2 = e 3 := by
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2] at h
      linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (mul_ne_zero (he_ne 1) (he_ne 2)))
  -- Step 1: Restrict to P₀ = 0 via z₅ = -l' 1 * X 4, z₆ = l' 0 * X 4, z₇ = 0.
  let zu : Fin 11 → MvPolynomial (Fin 8) K :=
    ![0, X 0, X 1, X 2, X 3, -C (l' 1) * X 4, C (l' 0) * X 4, 0, X 5, X 6, X 7]
  have hzu := congrArg (aeval zu) h01_eq
  have hP0_zu : aeval zu (P 0) = 0 := by
    simp only [P, c47D1, c47D2, zu, map_add, map_sub, map_mul, aeval_C,
      MvPolynomial.algebraMap_eq, aeval_X, Matrix.cons_val]
    ring
  have hP1_zu : aeval zu (P 1) ≠ 0 := by
    let τ : Fin 8 → MvPolynomial (Fin 3) K := ![0, 0, 0, 0, 0, X 0, X 1, X 2]
    refine ne_zero_of_aeval τ ?_
    have hfac : aeval τ (aeval zu (P 1)) = C (l' 0) * (-X 1) + C (l' 1) * (X 0 - X 1) := by
      simp only [P, c47D1, c47D2, zu, τ, map_add, map_sub, map_mul, map_neg, aeval_C,
        MvPolynomial.algebraMap_eq, aeval_X, Matrix.cons_val]
      ring
    rw [hfac]
    intro h0
    rcases hm01 with hm0 | hm1
    · have h1 := congrArg (eval (Pi.single 1 1)) h0
      have h2 := congrArg (eval (Pi.single 0 1)) h0
      simp only [map_add, map_sub, map_mul, map_neg, map_zero, eval_C, eval_X,
        Pi.single_apply] at h1 h2
      norm_num at h1 h2
      exact hm0 (by linear_combination -h1 - h2)
    · have h2 := congrArg (eval (Pi.single 0 1)) h0
      simp only [map_add, map_sub, map_mul, map_neg, map_zero, eval_C, eval_X,
        Pi.single_apply] at h2
      norm_num at h2
      exact hm1 h2
  have he3_zu : aeval zu (e 3) ≠ 0 := by
    let τ : Fin 8 → MvPolynomial (Fin 4) K := ![X 0, X 1, X 2, X 3, 0, 0, 0, 0]
    refine ne_zero_of_aeval τ ?_
    have hfac : aeval τ (aeval zu (e 3)) = C (l 0) * (X 1 - X 3) + C (l 1) * (X 2 - X 3) := by
      simp only [e, c47lin, lowerVecVal, zu, τ, pC, map_add, map_sub, map_mul, aeval_C,
        MvPolynomial.algebraMap_eq, aeval_X, Matrix.cons_val]
      ring
    rw [hfac]
    exact lin2_ne_zero h01 (by decide) (by decide) (by decide)
  simp only [map_mul, hP0_zu, mul_zero, zero_mul, aeval_c47N_X] at hzu
  have hN0_zu : c47N (pC l) (mC κ) (mC κt) zu 0 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hzu).resolve_right he3_zu)).resolve_right hP1_zu
  -- Factor out X 4 from N₀(zu).
  set M : MvPolynomial (Fin 8) K :=
    C (-l' 1 * κt 0 0 + l' 0 * κt 1 0) * c47x (mC κ) zu 0 1 *
      (c47x (mC κ) zu 0 0 * c47e (pC l) zu 0 2 - c47x (mC κ) zu 0 2 * c47e (pC l) zu 0 0) +
    C (-l' 1 * κt 0 1 + l' 0 * κt 1 1) * c47x (mC κ) zu 0 0 *
      (c47x (mC κ) zu 0 1 * c47e (pC l) zu 0 2 - c47x (mC κ) zu 0 2 * c47e (pC l) zu 0 1)
  have hN0_fac : c47N (pC l) (mC κ) (mC κt) zu 0 = X 4 * M := by
    have hD1 : c47D1 zu 0 = -C (l' 1) * X 4 := by simp [zu, c47D1]
    have hD2 : c47D2 zu 0 = C (l' 0) * X 4 := by simp [zu, c47D2]
    dsimp only [c47N, M]
    rw [hD1, hD2]
    simp only [mC, map_add, map_mul, map_neg]
    ring
  rw [hN0_fac] at hN0_zu
  have hM : M = 0 := (mul_eq_zero.mp hN0_zu).resolve_left (X_ne_zero 4)
  -- Evaluate M = 0 at (X 4 = 0, X 5 = 1, X 6 = 0, X 7 = 1) and (X 4 = 0, X 5 = 0, X 6 = 1, X 7 = 1).
  have hprop1 : -l' 1 * κt 0 1 + l' 0 * κt 1 1 = 0 := by
    let τ : Fin 8 → MvPolynomial (Fin 4) K := ![X 0, X 1, X 2, X 3, 0, 1, 0, 1]
    have h := congrArg (aeval τ) hM
    rw [map_zero] at h
    have hfac : aeval τ M =
        -(C (-l' 1 * κt 0 1 + l' 0 * κt 1 1) *
          (C (κ 0 0 + κ 0 1) * (X 0 - X 2) + C (κ 1 0 + κ 1 1) * (X 1 - X 2)) *
          (C (κ 0 0 + κ 0 1) * (X 0 - X 3) + C (κ 1 0 + κ 1 1) * (X 2 - X 3)) *
          (C (l 0) * (X 0 - X 3) + C (l 1) * (X 1 - X 3))) := by
      simp only [M, map_add, map_sub, map_mul, aeval_C, MvPolynomial.algebraMap_eq,
        aeval_c47x, aeval_c47e]
      have hzuτ : (fun k ↦ aeval τ (zu k)) = ![0, X 0, X 1, X 2, X 3, 0, 0, 0, 1, 0, 1] := by
        funext k; fin_cases k <;> simp [zu, τ]
      rw [hzuτ]
      simp only [c47x, c47e, c47num, c47lin, lowerVecVal, upLow, pC, mC, Matrix.cons_val]
      ring
    rw [hfac, neg_eq_zero] at h
    have h1 := lin2_ne_zero (n := 4) hc2 (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
    have h2 := lin2_ne_zero (n := 4) hc2 (i := 0) (j := 2) (k := 3) (by decide) (by decide) (by decide)
    have h3 := lin2_ne_zero (n := 4) h01 (i := 0) (j := 1) (k := 3) (by decide) (by decide) (by decide)
    exact C_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right h3)).resolve_right h2)).resolve_right h1)
  have hprop0 : -l' 1 * κt 0 0 + l' 0 * κt 1 0 = 0 := by
    let τ : Fin 8 → MvPolynomial (Fin 4) K := ![X 0, X 1, X 2, X 3, 0, 0, 1, 1]
    have h := congrArg (aeval τ) hM
    rw [map_zero] at h
    have hfac : aeval τ M =
        -(C (-l' 1 * κt 0 0 + l' 0 * κt 1 0) *
          (C (κ 0 0 + κ 0 1) * (X 0 - X 3) + C (κ 1 0 + κ 1 1) * (X 1 - X 3)) *
          (C (κ 0 0 + κ 0 1) * (X 0 - X 3) + C (κ 1 0 + κ 1 1) * (X 2 - X 3)) *
          (C (l 0) * (X 0 - X 2) + C (l 1) * (X 1 - X 2))) := by
      simp only [M, map_add, map_sub, map_mul, aeval_C, MvPolynomial.algebraMap_eq,
        aeval_c47x, aeval_c47e]
      have hzuτ : (fun k ↦ aeval τ (zu k)) = ![0, X 0, X 1, X 2, X 3, 0, 0, 0, 0, 1, 1] := by
        funext k; fin_cases k <;> simp [zu, τ]
      rw [hzuτ]
      simp only [c47x, c47e, c47num, c47lin, lowerVecVal, upLow, pC, mC, Matrix.cons_val]
      ring
    rw [hfac, neg_eq_zero] at h
    have h1 := lin2_ne_zero (n := 4) hc2 (i := 0) (j := 1) (k := 3) (by decide) (by decide) (by decide)
    have h2 := lin2_ne_zero (n := 4) hc2 (i := 0) (j := 2) (k := 3) (by decide) (by decide) (by decide)
    have h3 := lin2_ne_zero (n := 4) h01 (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
    exact C_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right h3)).resolve_right h2)).resolve_right h1)
  -- Express κt a b = l' a * r b.
  obtain ⟨r0, r1, hr00, hr10, hr01, hr11⟩ :
      ∃ r0 r1 : K, κt 0 0 = r0 * l' 0 ∧ κt 1 0 = r0 * l' 1 ∧
        κt 0 1 = r1 * l' 0 ∧ κt 1 1 = r1 * l' 1 := by
    rcases hm01 with hm0 | hm1
    · refine ⟨κt 0 0 / l' 0, κt 0 1 / l' 0, ?_, ?_, ?_, ?_⟩
      · field_simp [hm0]
      · field_simp [hm0]; linear_combination hprop0
      · field_simp [hm0]
      · field_simp [hm0]; linear_combination hprop1
    · refine ⟨κt 1 0 / l' 1, κt 1 1 / l' 1, ?_, ?_, ?_, ?_⟩
      · field_simp [hm1]; linear_combination -hprop0
      · field_simp [hm1]
      · field_simp [hm1]; linear_combination -hprop1
      · field_simp [hm1]
  -- Step 2: Factor Nᵢ = Pᵢ · Qᵢ and cancel P₀ · Pⱼ ≠ 0.
  have hN_fac : ∀ i : Fin 4,
      c47N (pC l) (mC κ) (mC κt) X i = P i * c47Q (pC l) (mC κ) (C r0) (C r1) X i := fun i ↦ by
    dsimp only [c47N, c47Q, P, mC]
    rw [hr00, hr10, hr01, hr11]
    simp only [map_mul]
    ring
  have hQ01 : c47Q (pC l) (mC κ) (C r0) (C r1) X 0 * e 3 =
      c47Q (pC l) (mC κ) (C r0) (C r1) X 1 * e 2 := by
    rw [hN_fac 0, hN_fac 1] at h01_eq
    have h' : (P 0 * P 1) *
        (c47Q (pC l) (mC κ) (C r0) (C r1) X 0 * e 3 -
          c47Q (pC l) (mC κ) (C r0) (C r1) X 1 * e 2) = 0 := by linear_combination h01_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (mul_ne_zero (hP_ne 0) (hP_ne 1)))
  have hQ03 : c47Q (pC l) (mC κ) (C r0) (C r1) X 0 * e 3 =
      c47Q (pC l) (mC κ) (C r0) (C r1) X 3 * e 0 := by
    rw [hN_fac 0, hN_fac 3] at h03_eq
    have h' : (P 0 * P 3) *
        (c47Q (pC l) (mC κ) (C r0) (C r1) X 0 * e 3 -
          c47Q (pC l) (mC κ) (C r0) (C r1) X 3 * e 0) = 0 := by linear_combination h03_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (mul_ne_zero (hP_ne 0) (hP_ne 3)))
  -- Step 3–4: Restrict Q₀ e₃ = Q₁ e₂ to V₀ = {x₀ = 0} and V₁ = {x₁ = 0}.
  have hr0_or_exc0 := e0_r0_or_exc0 h01 h23 hc2 hQ01
  have hr1_or_exc1 := e0_r1_or_exc1 h01 h23 hc2 hQ01
  -- Step 5: Close the two disjoint 1-parameter orbits Exc₀ and Exc₁ at the single point z*.
  let zStar : Fin 11 → K := ![0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0]
  have hr0_zero : r0 = 0 := by
    rcases hr0_or_exc0 with h | ⟨hk00, hk01, hk11, hl0, hl3⟩
    · exact h
    · have hl2 : l 2 ≠ 0 := h23.resolve_right (not_not.mpr hl3)
      have hl1 : l 1 ≠ 0 := h01.resolve_left (not_not.mpr hl0)
      have hk10 : κ 1 0 ≠ 0 := by simpa [hk00, hk01, hk11] using hc2
      have hr1_zero : r1 = 0 := hr1_or_exc1.resolve_right (fun h ↦ hl2 h.2.2.2.2)
      have hpt := congrArg (eval zStar) (sub_eq_zero.mpr hQ01)
      rw [map_zero, map_sub, map_mul, map_mul, eval_c47Q, eval_c47Q] at hpt
      simp only [zStar, e, c47Q, c47x, c47e, c47num, c47lin, lowerVecVal, upLow, pC,
        hk00, hk01, hk11, hl0, hl3, hr1_zero, map_sub, map_mul, map_add,
        eval_C, eval_X, Matrix.cons_val] at hpt
      have hmon : -(κ 1 0 ^ 2 * l 1 * l 2 * r0) = 0 := by linear_combination hpt
      have hne : κ 1 0 ^ 2 * l 1 * l 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hk10) hl1) hl2
      exact (mul_eq_zero.mp (neg_eq_zero.mp hmon)).resolve_left hne
  have hr1_zero : r1 = 0 := by
    rcases hr1_or_exc1 with h | ⟨hk00, hk01, hk10, hl0, hl2⟩
    · exact h
    · have hl3 : l 3 ≠ 0 := h23.resolve_left (not_not.mpr hl2)
      have hl1 : l 1 ≠ 0 := h01.resolve_left (not_not.mpr hl0)
      have hk11 : κ 1 1 ≠ 0 := by simpa [hk00, hk01, hk10] using hc2
      have hpt := congrArg (eval zStar) (sub_eq_zero.mpr hQ03)
      rw [map_zero, map_sub, map_mul, map_mul, eval_c47Q, eval_c47Q] at hpt
      simp only [zStar, e, c47Q, c47x, c47e, c47num, c47lin, lowerVecVal, upLow, pC,
        hk00, hk01, hk10, hl0, hl2, hr0_zero, map_sub, map_mul, map_add,
        eval_C, eval_X, Matrix.cons_val] at hpt
      have hmon : -(κ 1 1 ^ 2 * l 1 * l 3 * r1) = 0 := by linear_combination hpt
      have hne : κ 1 1 ^ 2 * l 1 * l 3 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hk11) hl1) hl3
      exact (mul_eq_zero.mp (neg_eq_zero.mp hmon)).resolve_left hne
  funext a b; fin_cases a <;> fin_cases b <;> simp [hr00, hr10, hr01, hr11, hr0_zero, hr1_zero]

/-! ## Section 6: Assembly — `cor47_4_direct` and `thm57U_direct` -/

/-- Core case split assuming `c₂ = (κ 0 0 + κ 0 1, κ 1 0 + κ 1 1) ≠ 0`. -/
private theorem cor47_of_c2_ne_zero {l l' : Fin 4 → K} {κ κt : Fin 2 → Fin 2 → K}
    (hAll : AllPairsCons l κ l' κt) (h01 : l 0 ≠ 0 ∨ l 1 ≠ 0) (h23 : l 2 ≠ 0 ∨ l 3 ≠ 0)
    (hl' : l' ≠ 0) (hc2 : κ 0 0 + κ 0 1 ≠ 0 ∨ κ 1 0 + κ 1 1 ≠ 0) :
    κt = 0 := by
  by_cases hm23 : l' 2 ≠ 0 ∨ l' 3 ≠ 0
  · exact case_m23_ne_zero hAll h01 hm23 hc2
  · push Not at hm23
    have hm01 : l' 0 ≠ 0 ∨ l' 1 ≠ 0 := by
      by_contra hc; push Not at hc
      apply hl'; funext a; fin_cases a <;> simp [hc.1, hc.2, hm23.1, hm23.2]
    exact case_m23_eq_zero hAll h01 h23 hm01 hm23.1 hm23.2 hc2

/-- **Corollary 47.4 (`cor47_4_direct`)**: direct pure-kernel proof over every infinite field `K`
(arbitrary characteristic), with zero imports of any legacy `CubeTypeO2ConjS1Cor47*` proof branch. -/
theorem cor47_4_direct [Infinite K] : Cor47_4 (K := K) := by
  intro l l' κ κt h23 hl' h01 hS
  by_cases hκ : κ = 0
  · exact Or.inr hκ
  left
  have hAll := allPairsCons_of hS h01 h23 hl' hκ
  by_cases hc2 : κ 0 0 + κ 0 1 ≠ 0 ∨ κ 1 0 + κ 1 1 ≠ 0
  · exact cor47_of_c2_ne_zero hAll h01 h23 hl' hc2
  · push Not at hc2
    have hc0 : κ 0 0 ≠ 0 ∨ κ 1 0 ≠ 0 := by
      by_contra hc; push Not at hc
      apply hκ; funext a b; fin_cases a <;> fin_cases b <;> simp only [Pi.zero_apply]
      · exact hc.1
      · change κ 0 1 = 0; linear_combination hc2.1 - hc.1
      · exact hc.2
      · change κ 1 1 = 0; linear_combination hc2.2 - hc.2
    exact eq_zero_of_revMat_eq_zero
      (cor47_of_c2_ne_zero (allPairsCons_rev hAll) (revVec_01 h01) (revVec_23 h23)
        (revVec_ne_zero hl') (revMat_c2_ne_zero hc0))

/-- **Theorem 57.U (`thm57U_direct`)**: drop-in replacement for
`CubeTypeO2ConjS1Cor47RankOne.thm57U` consumed by `CubeTypeO2ConjSProof.lean`. -/
theorem thm57U_direct [CharZero K] : Thm57U (K := K) :=
  haveI : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  thm57U_of_cor47 cor47_4_direct

end

end IntegrableSystems.CubeType.O2ConjS1
