module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17LR
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Cor47
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18R2Bridge

/-!
# S1.7: Proposition 58.2 (`Prop58_2R`) (O2F-82, lane L51)

Jet tower `docs/conjectures/o2-jet-tower.md` §58 (Proposition 58.2).

Let `R` be in `S16Setting` on `E₄` (`λ₁ = λ₂ = λ₃ = 0`), with constant exit `y`, case (U)
(`UpTriv`), and linear lower rule (`LowLin`: generically `lowJet = λ · ℓ`). Then `KZero16 R E`.

Proof structure (pure Lean, zero CAS):
1. `secondPair16_at_all`: using `pairTower_of_frame_all` (`CubeTypeO2ConjS1S18R2Bridge`), the
   second-pair cross polynomial `crossPolV2` vanishes for **all** upper-face pairs `(i, j)`.
2. `c47Eij_eq_zero`: density extension of `c47E_eq_zero` to all pairs `(i, j)`.
3. `kap_of_lowLin_E4`: on `E₄` (`l 0 = l 1 = 0`, `l ≠ 0`), `bRule l 0 κ = lamLin l * ℓ` with
   `ℓ.totalDegree ≤ 1` forces `κ i j = -(c i * l (j + 2))` for some `c : Fin 2 → K`.
4. `prop58_2_pair`: when `κ i j = -(c i * ![a, b] j)` with `(a, b) ≠ 0`, `l' = ![0, 0, c', d'] ≠ 0`,
   and `c ≠ 0`, the lower slopes factor cleanly out of `c47N` and `c47L` leaving
   `B_up i * A_up j = B_up j * A_up i` for all `(i, j)`. Three elementary cases (`c 1 ≠ 0 ∧ c 0 + c 1 ≠ 0`
   on `(0, 1)`, `c 1 = 0` on `(1, 2)`, `c 0 + c 1 = 0` on `(2, 3)`) force `κt = 0`.
5. `prop58_2R`: pointwise dichotomy `C₀ = 0 ∨ K = 0` plus `generic3_or_left (closedGen_c0Zero16 ...)`
   and `rem47_1K` give `KZero16 R E`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower O2Thm12Pair
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

/-! ## All-pairs second-pair identity -/

section AllPairs

private theorem p582_coeff_vTab (P : MvPolynomial (Fin 8) K) (S : Finset (Fin 8)) (k : ℕ) :
    (O2Thm5Segre.vTab P 0 S).coeff k = eval (boolVec S) (homogeneousComponent (k + 1) P) := by
  rw [O2Thm5Segre.vTab, Polynomial.coeff_divX, s18_coeff_linePoly_zero]

private theorem p582_vTab_eq (P : MvPolynomial (Fin 8) K) (h1 : homogeneousComponent 1 P = 0) :
    O2Thm5Segre.vTab P 0 = fun S ↦ Polynomial.X ^ 1 * (O2Thm5Segre.vTab P 0 S).divX := by
  funext S
  have h0 : (O2Thm5Segre.vTab P 0 S).coeff 0 = 0 := by rw [p582_coeff_vTab, h1, map_zero]
  conv_lhs => rw [← Polynomial.X_mul_divX_add (O2Thm5Segre.vTab P 0 S), h0]
  simp

/-- The second pair at a point for **every** pair of upper faces `(i, j)`. -/
theorem secondPair16_at_all [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hG : GenericAgree (evalP R)) (hα : TypeAlpha R) (E : ExitData R) (a : Fin 3 → K)
    (h1 : eval a E.eD ≠ 0) (h2 : eval (E.upA a) E.eD ≠ 0)
    (hU : ∀ z : Fin 8 → K, z 7 = 0 → eval z (upJet R E a) = 0) (i j : Fin 4) :
    crossPolV2 (tab (lowJet R E a)) (tab (upJet R E a)) (tab (upJet3 R E a)) i j = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set e := E.exitAt a
  set e' := E.exitAt (E.upA a)
  set Plo := trAt (loPt (a 0) (a 1) (a 2) e) R
  set Pup := trAt (loPt (a 1) (a 2) e e') R
  have hlow := (hess_eq_bRule hR hα E a h1).1
  have hupp : ∀ k < 2, homogeneousComponent k Pup = 0 := by
    have := (hess_eq_bRule hR hα E (E.upA a) h2).1
    simpa [ExitData.upA, Pup, e'] using this
  have hlo : eval (fun v ↦ (![a 0, a 1, a 2, e, e'] : Fin 5 → K) (lvLo v)) R = 0 := by
    rw [← loPt_eq]; exact eval_R_exit hα a e
  have hup : eval (fun v ↦ (![a 0, a 1, a 2, e, e'] : Fin 5 → K) (lvUp v)) R = 0 := by
    rw [← loPt_eq_up]; exact eval_R_exit hα (E.upA a) e'
  have hT := pairTower_of_frame_all hR hG (![a 0, a 1, a 2, e, e'] : Fin 5 → K) hlo hup
  rw [← loPt_eq, ← loPt_eq_up] at hT
  have h := hT i j
  rw [p582_vTab_eq Plo (hlow 1 (by norm_num)), p582_vTab_eq Pup (hupp 1 (by norm_num))] at h
  have hn := pairTower_next h (fun S hS ↦ by
    rw [Polynomial.coeff_divX, p582_coeff_vTab]
    exact hU _ (by simp [boolVec, hS]))
  convert hn using 2
  · funext S; rw [Polynomial.coeff_divX, p582_coeff_vTab]; rfl
  · funext S; rw [Polynomial.coeff_divX, p582_coeff_vTab]; rfl
  · funext S; rw [Polynomial.coeff_divX, p582_coeff_vTab]; rfl

/-- Pointwise cleared second-pair expression for arbitrary upper faces `(i, j)`. -/
def c47Eij {R : Type*} [CommRing R] (l : Fin 4 → R) (κ : Fin 2 → Fin 2 → R) (l' : Fin 4 → R)
    (κt : Fin 2 → Fin 2 → R) (z : Fin 11 → R) (i j : Fin 4) : R :=
  c47N l κ κt z i * c47L l κ l' z j - c47N l κ κt z j * c47L l κ l' z i

private theorem map_c47Eij {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (l : Fin 4 → R) (κ : Fin 2 → Fin 2 → R) (l' : Fin 4 → R) (κt : Fin 2 → Fin 2 → R)
    (z : Fin 11 → R) (i j : Fin 4) :
    φ (c47Eij l κ l' κt z i j) =
      c47Eij (φ ∘ l) (fun a b ↦ φ (κ a b)) (φ ∘ l') (fun a b ↦ φ (κt a b)) (φ ∘ z) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [c47Eij, c47N, c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow]

private theorem c47Eij_eq_zero_of_good {l : Fin 4 → K} {κ : Fin 2 → Fin 2 → K} {l' : Fin 4 → K}
    {κt : Fin 2 → Fin 2 → K}
    (h : ∀ i j, crossPolV2 (tab (bRule l 0 κ)) (tab (X 7 * lamForm l')) (tab (c0Form κt)) i j = 0)
    (z : Fin 11 → K) (hz : ∀ ℓ, c47lin l (lowerVecVal z 0 ℓ) ≠ 0) (i j : Fin 4) :
    c47Eij l κ l' κt z i j = 0 := by
  have hQl := multiAffine_bRule l 0 κ
  have hlow : ∀ p k, lowA (evalP (bRule l 0 κ)) z (upLow p k) ≠ 0 := fun p k ↦ by
    rw [c47_lowA]; exact hz _
  have h7 : ∀ S, 7 ∉ S → tab (X 7 * lamForm l') S = 0 := fun S hS ↦ tab_X7_mul_eq_zero _ S hS
  have hij := congrArg (MvPolynomial.eval z) (h i j)
  rw [crossPolV2_of_seven _ _ h7, map_zero, map_sub, map_mul, map_mul] at hij
  have e1 : tab (bRule l 0 κ) = fun S ↦ evalP (bRule l 0 κ) (boolVec S) := rfl
  have e2 : tab (c0Form κt) = fun S ↦ evalP (c0Form κt) (boolVec S) := rfl
  have e3 : tab (X 7 * lamForm l') = fun S ↦ evalP (X 7 * lamForm l') (boolVec S) := rfl
  rw [e1, e2, e3, c47_eval_upperBV2, c47_eval_upperBV2, c47_eval_upperAV2, c47_eval_upperAV2,
    upperBG2_eq hQl (c47_multiAffine_c0 κt) z i (hlow i),
    upperBG2_eq hQl (c47_multiAffine_c0 κt) z j (hlow j),
    upperAG2_eq hQl (c47_multiAffine_x7 l') z i (hlow i),
    upperAG2_eq hQl (c47_multiAffine_x7 l') z j (hlow j)] at hij
  have key : ∀ p, (∀ k, lowA (evalP (bRule l 0 κ)) z (upLow p k) ≠ 0) →
      dProd (evalP (bRule l 0 κ)) z p * evalP (c0Form κt) (upVec (evalP (bRule l 0 κ)) z p 0) =
        c47N l κ κt z p ∧
      dProd (evalP (bRule l 0 κ)) z p * (evalP (X 7 * lamForm l') (upVec (evalP (bRule l 0 κ)) z p 1) -
        evalP (X 7 * lamForm l') (upVec (evalP (bRule l 0 κ)) z p 0)) = c47L l κ l' z p := by
    intro p hp
    have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
    simp only [c47_lowA] at h0 h1 h2
    constructor
    · simp only [dProd, upVec, sTop, c47_lowA, c47_lowB, c47N, c47x, c47e, c47D1, c47D2, evalP,
        c0Form]
      fin_cases p <;> simp [upLow] at h0 h1 h2 ⊢ <;> field_simp
    · simp only [dProd, upVec, sTop, c47_lowA, c47_lowB, c47L, c47x, c47e, c47D1, c47D2, evalP,
        lamForm]
      fin_cases p <;> simp [upLow] at h0 h1 h2 ⊢ <;> field_simp
  obtain ⟨ai, bi⟩ := key i (hlow i)
  obtain ⟨aj, bj⟩ := key j (hlow j)
  rw [c47Eij, ← ai, ← bi, ← aj, ← bj]
  linear_combination hij

theorem c47Eij_eq_zero [Infinite K] {l : Fin 4 → K} {κ : Fin 2 → Fin 2 → K} {l' : Fin 4 → K}
    {κt : Fin 2 → Fin 2 → K}
    (h : ∀ i j, crossPolV2 (tab (bRule l 0 κ)) (tab (X 7 * lamForm l')) (tab (c0Form κt)) i j = 0)
    (hl : l ≠ 0) (z : Fin 11 → K) (i j : Fin 4) : c47Eij l κ l' κt z i j = 0 := by
  set lC : Fin 4 → MvPolynomial (Fin 11) K := fun a ↦ C (l a)
  set P : MvPolynomial (Fin 11) K :=
    c47Eij lC (fun a b ↦ C (κ a b)) (fun a ↦ C (l' a)) (fun a b ↦ C (κt a b)) X i j
  set Q : MvPolynomial (Fin 11) K := ∏ ℓ, c47lin lC (lowerVecVal X 0 ℓ)
  have hev : ∀ w : Fin 11 → K, eval w P = c47Eij l κ l' κt w i j := fun w ↦ by
    rw [map_c47Eij]; congr 1 <;> funext <;> simp [lC]
  have hlin : ∀ (w : Fin 11 → K) ℓ, eval w (c47lin lC (lowerVecVal X 0 ℓ)) =
      c47lin l (lowerVecVal w 0 ℓ) := fun w ℓ ↦ by
    fin_cases ℓ <;> simp [lC, c47lin, lowerVecVal]
  have hQP : Q * P = 0 := by
    apply MvPolynomial.funext; intro w
    rw [map_mul, map_zero, hev, map_prod]
    by_cases hw : ∀ ℓ, c47lin l (lowerVecVal w 0 ℓ) ≠ 0
    · rw [c47Eij_eq_zero_of_good h w hw i j, mul_zero]
    · push Not at hw; obtain ⟨ℓ, hℓ⟩ := hw
      rw [Finset.prod_eq_zero (Finset.mem_univ ℓ) (by rw [hlin]; exact hℓ), zero_mul]
  have hQ : Q ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro ℓ _ h0
    obtain ⟨w, hw⟩ := c47_lin_ne hl ℓ
    apply hw; rw [← hlin, h0, map_zero]
  have hP : P = 0 := (mul_eq_zero.mp hQP).resolve_left hQ
  rw [← hev, hP, map_zero]

end AllPairs

/-! ## Linear lower rule on `E₄` -/

section LinearLower

private theorem eval_add_of_totalDegree_le_one {n : ℕ} {P : MvPolynomial (Fin n) K}
    (hP : P.totalDegree ≤ 1) (u v : Fin n → K) :
    eval (u + v) P = eval u P + eval v P - eval 0 P := by
  classical
  simp only [eval_eq', ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsum : s.sum (fun _ k ↦ k) ≤ 1 :=
    le_trans (Finset.le_sup (f := fun t : Fin n →₀ ℕ ↦ t.sum fun _ k ↦ k) hs) hP
  by_cases h0 : s = 0
  · subst h0; simp
  · have hne : s.support.Nonempty := Finsupp.support_nonempty_iff.mpr h0
    obtain ⟨i, hi⟩ := hne
    have hsi : s i = 1 := by
      have hpos : 0 < s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hle : s i ≤ s.sum (fun _ k ↦ k) := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      omega
    have hother : ∀ j, j ≠ i → s j = 0 := by
      intro j hj
      by_contra hne0
      have hj' : j ∈ s.support := Finsupp.mem_support_iff.mpr hne0
      have h2 : s i + s j ≤ s.sum (fun _ k ↦ k) := by
        have hsub : ({i, j} : Finset (Fin n)) ⊆ s.support := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have := Finset.sum_le_sum_of_subset (f := fun k ↦ s k) hsub
        rwa [Finset.sum_pair hj.symm] at this
      omega
    have hprod : ∀ w : Fin n → K, (∏ j : Fin n, w j ^ s j) = w i := fun w ↦ by
      rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [hother j hj])
        (fun h ↦ absurd (Finset.mem_univ i) h), hsi, pow_one]
    rw [hprod (u + v), hprod u, hprod v, hprod 0, Pi.add_apply, Pi.zero_apply]
    ring

/-- On `E₄`, if `bRule l 0 κ = lamLin l * ℓ` with `ℓ.totalDegree ≤ 1`, then `κ` is rank-1:
`κ i j = -(c i * l (j + 2))`. -/
theorem kap_of_lowLin_E4 [CharZero K] {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) {κ : Fin 2 → Fin 2 → K}
    {ℓ : MvPolynomial (Fin 8) K} (hℓ : ℓ.totalDegree ≤ 1)
    (h : bRule ![0, 0, a, b] 0 κ = lamLin ![0, 0, a, b] * ℓ) :
    ∃ c : Fin 2 → K, κ = fun i j ↦ -(c i * (![a, b] : Fin 2 → K) j) := by
  have hev : ∀ u v : Fin 8 → K,
      eval (u + v) ℓ = eval u ℓ + eval v ℓ - eval 0 ℓ := eval_add_of_totalDegree_le_one hℓ
  -- Show `eval 0 ℓ = 0` and `eval e₄ ℓ = 0` (if `a ≠ 0`) or `eval e₅ ℓ = 0` (if `b ≠ 0`)
  have h04 : a * eval ![0, 0, 0, 0, 1, 0, 0, 0] ℓ = 0 := by
    have e := congrArg (eval ![0, 0, 0, 0, 1, 0, 0, 0]) h
    simp [bRule, lamLin] at e; exact mul_eq_zero.mpr e
  have h05 : b * eval ![0, 0, 0, 0, 0, 1, 0, 0] ℓ = 0 := by
    have e := congrArg (eval ![0, 0, 0, 0, 0, 1, 0, 0]) h
    simp [bRule, lamLin] at e; exact mul_eq_zero.mpr e
  have h0 : eval 0 ℓ = 0 := by
    rcases hab with ha | hb
    · have h1 : eval ![0, 0, 0, 0, 1, 0, 0, 0] ℓ = 0 := (mul_eq_zero.mp h04).resolve_left ha
      have e2 := congrArg (eval ![0, 0, 0, 0, 2, 0, 0, 0]) h
      simp [bRule, lamLin] at e2
      have h2 : eval ![0, 0, 0, 0, 2, 0, 0, 0] ℓ = 0 := e2.resolve_left ha
      have hadd := hev ![0, 0, 0, 0, 1, 0, 0, 0] ![0, 0, 0, 0, 1, 0, 0, 0]
      have hsum : (![0, 0, 0, 0, 1, 0, 0, 0] : Fin 8 → K) + ![0, 0, 0, 0, 1, 0, 0, 0] =
          ![0, 0, 0, 0, 2, 0, 0, 0] := by funext i; fin_cases i <;> (simp; try ring)
      rw [hsum, h1, h2] at hadd
      linear_combination hadd
    · have h1 : eval ![0, 0, 0, 0, 0, 1, 0, 0] ℓ = 0 := (mul_eq_zero.mp h05).resolve_left hb
      have e2 := congrArg (eval ![0, 0, 0, 0, 0, 2, 0, 0]) h
      simp [bRule, lamLin] at e2
      have h2 : eval ![0, 0, 0, 0, 0, 2, 0, 0] ℓ = 0 := e2.resolve_left hb
      have hadd := hev ![0, 0, 0, 0, 0, 1, 0, 0] ![0, 0, 0, 0, 0, 1, 0, 0]
      have hsum : (![0, 0, 0, 0, 0, 1, 0, 0] : Fin 8 → K) + ![0, 0, 0, 0, 0, 1, 0, 0] =
          ![0, 0, 0, 0, 0, 2, 0, 0] := by funext i; fin_cases i <;> (simp; try ring)
      rw [hsum, h1, h2] at hadd
      linear_combination hadd
  -- Also `eval e₄ ℓ = 0` and `eval e₅ ℓ = 0` unconditionally:
  -- wait: `eval (e₁ + e₄) h` gives `κ 0 0 = a * (eval e₁ ℓ + eval e₄ ℓ)`!
  -- Since `a * eval e₄ ℓ = 0`, `a * eval e₄ ℓ` ALREADY drops out!
  -- And similarly `b * eval e₅ ℓ = 0` drops out!
  refine ⟨![-eval ![0, 1, 0, 0, 0, 0, 0, 0] ℓ, -eval ![0, 0, 1, 0, 0, 0, 0, 0] ℓ], ?_⟩
  have h14 := congrArg (eval ![0, 1, 0, 0, 1, 0, 0, 0]) h
  have h15 := congrArg (eval ![0, 1, 0, 0, 0, 1, 0, 0]) h
  have h24 := congrArg (eval ![0, 0, 1, 0, 1, 0, 0, 0]) h
  have h25 := congrArg (eval ![0, 0, 1, 0, 0, 1, 0, 0]) h
  simp [bRule, lamLin] at h14 h15 h24 h25
  have a14 : eval ![0, 1, 0, 0, 1, 0, 0, 0] ℓ =
      eval ![0, 1, 0, 0, 0, 0, 0, 0] ℓ + eval ![0, 0, 0, 0, 1, 0, 0, 0] ℓ := by
    have := hev ![0, 1, 0, 0, 0, 0, 0, 0] ![0, 0, 0, 0, 1, 0, 0, 0]
    have hs : (![0, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → K) + ![0, 0, 0, 0, 1, 0, 0, 0] =
        ![0, 1, 0, 0, 1, 0, 0, 0] := by funext i; fin_cases i <;> simp
    rw [hs, h0, sub_zero] at this; exact this
  have a15 : eval ![0, 1, 0, 0, 0, 1, 0, 0] ℓ =
      eval ![0, 1, 0, 0, 0, 0, 0, 0] ℓ + eval ![0, 0, 0, 0, 0, 1, 0, 0] ℓ := by
    have := hev ![0, 1, 0, 0, 0, 0, 0, 0] ![0, 0, 0, 0, 0, 1, 0, 0]
    have hs : (![0, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → K) + ![0, 0, 0, 0, 0, 1, 0, 0] =
        ![0, 1, 0, 0, 0, 1, 0, 0] := by funext i; fin_cases i <;> simp
    rw [hs, h0, sub_zero] at this; exact this
  have a24 : eval ![0, 0, 1, 0, 1, 0, 0, 0] ℓ =
      eval ![0, 0, 1, 0, 0, 0, 0, 0] ℓ + eval ![0, 0, 0, 0, 1, 0, 0, 0] ℓ := by
    have := hev ![0, 0, 1, 0, 0, 0, 0, 0] ![0, 0, 0, 0, 1, 0, 0, 0]
    have hs : (![0, 0, 1, 0, 0, 0, 0, 0] : Fin 8 → K) + ![0, 0, 0, 0, 1, 0, 0, 0] =
        ![0, 0, 1, 0, 1, 0, 0, 0] := by funext i; fin_cases i <;> simp
    rw [hs, h0, sub_zero] at this; exact this
  have a25 : eval ![0, 0, 1, 0, 0, 1, 0, 0] ℓ =
      eval ![0, 0, 1, 0, 0, 0, 0, 0] ℓ + eval ![0, 0, 0, 0, 0, 1, 0, 0] ℓ := by
    have := hev ![0, 0, 1, 0, 0, 0, 0, 0] ![0, 0, 0, 0, 0, 1, 0, 0]
    have hs : (![0, 0, 1, 0, 0, 0, 0, 0] : Fin 8 → K) + ![0, 0, 0, 0, 0, 1, 0, 0] =
        ![0, 0, 1, 0, 0, 1, 0, 0] := by funext i; fin_cases i <;> simp
    rw [hs, h0, sub_zero] at this; exact this
  rw [a14] at h14; rw [a15] at h15; rw [a24] at h24; rw [a25] at h25
  funext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, neg_mul, neg_neg]
  · linear_combination h14 + h04
  · linear_combination h15 + h05
  · linear_combination h24 + h04
  · linear_combination h25 + h05

end LinearLower

/-! ## Pair-level Proposition 58.2 -/

section PairLevel

/-- Lower solved value `y_m = c₀ (x₁ − x₃) + c₁ (x₂ − x₃)` on lower face `m`. -/
private def yLow (c : Fin 2 → K) (z : Fin 11 → K) (m : Fin 4) : K :=
  let v := lowerVecVal z 0 m
  c 0 * (v 1 - v 3) + c 1 * (v 2 - v 3)

/-- Reduced upper linear form `A_up` on upper face `i` (after dividing by `D_i`). -/
private def Aup (c : Fin 2 → K) (cp dp : K) (z : Fin 11 → K) (i : Fin 4) : K :=
  cp * (yLow c z (upLow i 0) - yLow c z (upLow i 2)) +
    dp * (yLow c z (upLow i 1) - yLow c z (upLow i 2))

/-- Reduced upper cubic form `B_up` on upper face `i` (after dividing by `D_i`). -/
private def Bup (c : Fin 2 → K) (κt : Fin 2 → Fin 2 → K) (z : Fin 11 → K) (i : Fin 4) : K :=
  let Y4 := yLow c z (upLow i 0)
  let Y5 := yLow c z (upLow i 1)
  let Y6 := yLow c z (upLow i 2)
  (κt 0 0 * c47D1 z i + κt 1 0 * c47D2 z i) * Y5 * (Y4 - Y6) +
    (κt 0 1 * c47D1 z i + κt 1 1 * c47D2 z i) * Y4 * (Y5 - Y6)

private theorem c47x_linear (a b : K) (c : Fin 2 → K) (z : Fin 11 → K) (i : Fin 4) (q : Fin 3) :
    c47x (fun r s ↦ -(c r * (![a, b] : Fin 2 → K) s)) z i q =
      yLow c z (upLow i q) * c47e ![0, 0, a, b] z i q := by
  simp only [c47x, c47e, c47num, c47lin, yLow, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private theorem c47N_linear (a b : K) (c : Fin 2 → K) (κt : Fin 2 → Fin 2 → K) (z : Fin 11 → K)
    (i : Fin 4) :
    c47N ![0, 0, a, b] (fun r s ↦ -(c r * (![a, b] : Fin 2 → K) s)) κt z i =
      (c47e ![0, 0, a, b] z i 0 * c47e ![0, 0, a, b] z i 1 * c47e ![0, 0, a, b] z i 2) *
        Bup c κt z i := by
  simp only [c47N, c47x_linear, Bup]
  ring

private theorem c47L_linear (a b cp dp : K) (c : Fin 2 → K) (z : Fin 11 → K) (i : Fin 4) :
    c47L ![0, 0, a, b] (fun r s ↦ -(c r * (![a, b] : Fin 2 → K) s)) ![0, 0, cp, dp] z i =
      (c47e ![0, 0, a, b] z i 0 * c47e ![0, 0, a, b] z i 1 * c47e ![0, 0, a, b] z i 2) *
        Aup c cp dp z i := by
  simp only [c47L, c47x_linear, Aup, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Cancelling the lower slopes: `Bup i * Aup j = Bup j * Aup i` identically for all `z : Fin 11 → K`. -/
private theorem bup_aup_eq [CharZero K] {a b cp dp : K} (hab : a ≠ 0 ∨ b ≠ 0) {c : Fin 2 → K}
    {κt : Fin 2 → Fin 2 → K}
    (h : ∀ i j, crossPolV2 (tab (bRule ![0, 0, a, b] 0 (fun r s ↦ -(c r * (![a, b] : Fin 2 → K) s))))
      (tab (X 7 * lamForm ![0, 0, cp, dp])) (tab (c0Form κt)) i j = 0)
    (i j : Fin 4) (z : Fin 11 → K) :
    Bup c κt z i * Aup c cp dp z j - Bup c κt z j * Aup c cp dp z i = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hl : (![0, 0, a, b] : Fin 4 → K) ≠ 0 := by
    intro h0; rcases hab with ha | hb
    · exact ha (congrFun h0 2)
    · exact hb (congrFun h0 3)
  set P : MvPolynomial (Fin 11) K :=
    let yM : Fin 4 → MvPolynomial (Fin 11) K := fun m ↦
      let v := lowerVecVal X 0 m
      C (c 0) * (v 1 - v 3) + C (c 1) * (v 2 - v 3)
    let AM : Fin 4 → MvPolynomial (Fin 11) K := fun p ↦
      C cp * (yM (upLow p 0) - yM (upLow p 2)) + C dp * (yM (upLow p 1) - yM (upLow p 2))
    let BM : Fin 4 → MvPolynomial (Fin 11) K := fun p ↦
      (C (κt 0 0) * c47D1 X p + C (κt 1 0) * c47D2 X p) * yM (upLow p 1) *
        (yM (upLow p 0) - yM (upLow p 2)) +
      (C (κt 0 1) * c47D1 X p + C (κt 1 1) * c47D2 X p) * yM (upLow p 0) *
        (yM (upLow p 1) - yM (upLow p 2))
    BM i * AM j - BM j * AM i
  have hPev : ∀ w : Fin 11 → K, eval w P =
      Bup c κt w i * Aup c cp dp w j - Bup c κt w j * Aup c cp dp w i := fun w ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [P, Bup, Aup, yLow, c47D1, c47D2, lowerVecVal, upLow]
  set lC : Fin 4 → MvPolynomial (Fin 11) K := fun r ↦ C ((![0, 0, a, b] : Fin 4 → K) r)
  set Q : MvPolynomial (Fin 11) K := ∏ ℓ : Fin 4, c47lin lC (lowerVecVal X 0 ℓ)
  have hlin : ∀ (w : Fin 11 → K) ℓ, eval w (c47lin lC (lowerVecVal X 0 ℓ)) =
      c47lin ![0, 0, a, b] (lowerVecVal w 0 ℓ) := fun w ℓ ↦ by
    fin_cases ℓ <;> simp [lC, c47lin, lowerVecVal]
  have hQ : Q ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro ℓ _ h0
    obtain ⟨w, hw⟩ := c47_lin_ne hl ℓ
    apply hw; rw [← hlin, h0, map_zero]
  have hQP : Q * P = 0 := by
    apply MvPolynomial.funext; intro w
    rw [map_mul, map_zero, hPev, map_prod]
    by_cases hw : ∀ ℓ, c47lin ![0, 0, a, b] (lowerVecVal w 0 ℓ) ≠ 0
    · have hE := c47Eij_eq_zero h hl w i j
      rw [c47Eij, c47N_linear, c47L_linear, c47N_linear, c47L_linear] at hE
      have hfac :
          (c47e ![0, 0, a, b] w i 0 * c47e ![0, 0, a, b] w i 1 * c47e ![0, 0, a, b] w i 2) *
          (c47e ![0, 0, a, b] w j 0 * c47e ![0, 0, a, b] w j 1 * c47e ![0, 0, a, b] w j 2) *
          (Bup c κt w i * Aup c cp dp w j - Bup c κt w j * Aup c cp dp w i) = 0 := by
        linear_combination hE
      have hne : ∀ p, c47e ![0, 0, a, b] w p 0 * c47e ![0, 0, a, b] w p 1 *
          c47e ![0, 0, a, b] w p 2 ≠ 0 := fun p ↦
        mul_ne_zero (mul_ne_zero (hw _) (hw _)) (hw _)
      have hBA : Bup c κt w i * Aup c cp dp w j - Bup c κt w j * Aup c cp dp w i = 0 :=
        (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (hne i) (hne j))
      rw [hBA, mul_zero]
    · push Not at hw; obtain ⟨ℓ, hℓ⟩ := hw
      rw [Finset.prod_eq_zero (Finset.mem_univ ℓ) (by rw [hlin]; exact hℓ), zero_mul]
  have hP0 : P = 0 := (mul_eq_zero.mp hQP).resolve_left hQ
  rw [← hPev, hP0, map_zero]

/-- Helper: if `A(x) * Q(x) = 0` for all `x : Fin 4 → K` with `A` a nonzero linear form, then
`Q(x) = 0` for all `x : Fin 4 → K`. -/
private theorem quad_eq_zero_of_lin_mul [CharZero K] {L Q : MvPolynomial (Fin 4) K}
    (hL : L ≠ 0) (h : ∀ x : Fin 4 → K, eval x L * eval x Q = 0) :
    ∀ x : Fin 4 → K, eval x Q = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hLQ : L * Q = 0 := MvPolynomial.funext fun x ↦ by rw [map_mul, map_zero]; exact h x
  have hQ0 : Q = 0 := (mul_eq_zero.mp hLQ).resolve_left hL
  intro x; rw [hQ0, map_zero]

/-- **Pair-level Proposition 58.2** (using all pairs `(i, j)`): if `λ = (0, 0, a, b) ≠ 0`,
`λ′ = (0, 0, cp, dp) ≠ 0`, `K = -λ · (c₀ Δ₁ + c₁ Δ₂)` with `c ≠ 0`, and all second-pair cross
polynomials vanish, then `κt = 0`. -/
theorem prop58_2_pair [CharZero K] {a b cp dp : K} (hab : a ≠ 0 ∨ b ≠ 0) (hcd : cp ≠ 0 ∨ dp ≠ 0)
    {c : Fin 2 → K} (hc : c 0 ≠ 0 ∨ c 1 ≠ 0) {κt : Fin 2 → Fin 2 → K}
    (h : ∀ i j, crossPolV2 (tab (bRule ![0, 0, a, b] 0 (fun r s ↦ -(c r * (![a, b] : Fin 2 → K) s))))
      (tab (X 7 * lamForm ![0, 0, cp, dp])) (tab (c0Form κt)) i j = 0) :
    κt = 0 := by
  -- Extract linear-in-z_{5..10} coefficients of `Bup i * Aup j - Bup j * Aup i = 0`
  have hBA := bup_aup_eq hab h
  by_cases hc1 : c 1 = 0
  · -- Case 1: `c 1 = 0`, `c 0 ≠ 0`. Use pair `(1, 2)`: `z 5` appears only in `Bup 1` (slot 1),
    -- `z 9` appears only in `Bup 1` (slot 3).
    have hc0 : c 0 ≠ 0 := hc.resolve_right (not_not.mpr hc1)
    set L : MvPolynomial (Fin 4) K :=
      C (c 0) * (C (cp + dp) * (X 0 - X 1) + C cp * (X 3 - X 2))
    have hL : L ≠ 0 := by
      intro h0
      have e0 := congrArg (eval ![1, 0, 0, 0]) h0
      have e3 := congrArg (eval ![0, 0, 0, 1]) h0
      simp [L] at e0 e3
      have h1 : cp + dp = 0 := e0.resolve_left hc0
      have h2 : cp = 0 := e3.resolve_left hc0
      rcases hcd with hcp | hdp
      · exact hcp h2
      · exact hdp (by linear_combination h1 - h2)
    -- `Q_v(x)` for `Y = c 0 * (x 0 - x 2, x 0 - x 3, x 1 - x 3)`
    let Qv : Fin 2 → MvPolynomial (Fin 4) K := fun v ↦
      C (κt v 0) * (C (c 0) * (X 0 - X 3)) * (C (c 0) * (X 0 - X 2) - C (c 0) * (X 1 - X 3)) +
      C (κt v 1) * (C (c 0) * (X 0 - X 2)) * (C (c 0) * (X 0 - X 3) - C (c 0) * (X 1 - X 3))
    have hQ0 : ∀ x : Fin 4 → K, eval x (Qv 0) = 0 := by
      refine quad_eq_zero_of_lin_mul hL fun x ↦ ?_
      have e1 := hBA 1 2 ![0, x 0, x 1, x 2, x 3, 1, 0, 0, 0, 0, 0]
      have e0 := hBA 1 2 ![0, x 0, x 1, x 2, x 3, 0, 0, 0, 0, 0, 0]
      simp only [Bup, Aup, yLow, c47D1, c47D2, lowerVecVal, upLow, hc1, Matrix.cons_val,
        Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e0
      simp only [L, Qv, map_add, map_sub, map_mul, eval_C, eval_X]
      linear_combination e1 - e0
    have hQ01 : ∀ x : Fin 4 → K, eval x (Qv 0 + Qv 1) = 0 := by
      refine quad_eq_zero_of_lin_mul hL fun x ↦ ?_
      have e1 := hBA 1 2 ![0, x 0, x 1, x 2, x 3, 0, 0, 0, 0, 1, 0]
      have e0 := hBA 1 2 ![0, x 0, x 1, x 2, x 3, 0, 0, 0, 0, 0, 0]
      simp only [Bup, Aup, yLow, c47D1, c47D2, lowerVecVal, upLow, hc1, Matrix.cons_val,
        Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e0
      simp only [L, Qv, map_add, map_sub, map_mul, eval_C, eval_X]
      linear_combination -(e1 - e0)
    have hQ : ∀ v x, eval x (Qv v) = 0 := fun v x ↦ by
      fin_cases v
      · exact hQ0 x
      · have h1 := hQ01 x; rw [map_add, hQ0 x, zero_add] at h1; exact h1
    funext v s
    have hp1 := hQ v ![0, 0, 0, 1]
    have hp2 := hQ v ![1, 0, 0, 0]
    simp [Qv] at hp1 hp2
    have h0 : κt v 0 = 0 := hp1.resolve_right hc0
    have h1 : κt v 1 = 0 := by
      have : κt v 1 * (c 0 * c 0) = 0 := by linear_combination hp2 - (c 0 * c 0) * h0
      exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero hc0 hc0)
    fin_cases s <;> simp [h0, h1]
  · by_cases hc01 : c 0 + c 1 = 0
    · -- Case 2: `c 0 + c 1 = 0`, `c 0 ≠ 0`. Use pair `(2, 3)`: `z 6` only in `Bup 2` (slot 1),
      -- `z 8` only in `Bup 2` (slot 2).
      have hc0 : c 0 ≠ 0 := fun h0 ↦ hc1 (by linear_combination hc01 - h0)
      have hc1_eq : c 1 = -c 0 := by linear_combination hc01
      set L : MvPolynomial (Fin 4) K :=
        C (c 0) * (C (cp + dp) * (X 0 - X 1) + C cp * (X 2 - X 1))
      have hL : L ≠ 0 := by
        intro h0
        have e0 := congrArg (eval ![1, 0, 0, 0]) h0
        have e2 := congrArg (eval ![0, 0, 1, 0]) h0
        simp [L] at e0 e2
        have h1 : cp + dp = 0 := e0.resolve_left hc0
        have h2 : cp = 0 := e2.resolve_left hc0
        rcases hcd with hcp | hdp
        · exact hcp h2
        · exact hdp (by linear_combination h1 - h2)
      let Qv : Fin 2 → MvPolynomial (Fin 4) K := fun v ↦
        C (κt v 0) * (C (c 0) * (X 0 - X 2)) * (C (c 0) * (X 0 - X 1) - C (c 0) * (X 1 - X 2)) +
        C (κt v 1) * (C (c 0) * (X 0 - X 1)) * (C (c 0) * (X 0 - X 2) - C (c 0) * (X 1 - X 2))
      have hQ0 : ∀ x : Fin 4 → K, eval x (Qv 0) = 0 := by
        refine quad_eq_zero_of_lin_mul hL fun x ↦ ?_
        have e1 := hBA 2 3 ![0, x 0, x 1, x 2, x 3, 0, 1, 0, 0, 0, 0]
        have e0 := hBA 2 3 ![0, x 0, x 1, x 2, x 3, 0, 0, 0, 0, 0, 0]
        simp only [Bup, Aup, yLow, c47D1, c47D2, lowerVecVal, upLow, hc1_eq, Matrix.cons_val,
          Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e0
        simp only [L, Qv, map_add, map_sub, map_mul, eval_C, eval_X]
        linear_combination e1 - e0
      have hQ1 : ∀ x : Fin 4 → K, eval x (Qv 1) = 0 := by
        refine quad_eq_zero_of_lin_mul hL fun x ↦ ?_
        have e1 := hBA 2 3 ![0, x 0, x 1, x 2, x 3, 0, 0, 0, 1, 0, 0]
        have e0 := hBA 2 3 ![0, x 0, x 1, x 2, x 3, 0, 0, 0, 0, 0, 0]
        simp only [Bup, Aup, yLow, c47D1, c47D2, lowerVecVal, upLow, hc1_eq, Matrix.cons_val,
          Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e0
        simp only [L, Qv, map_add, map_sub, map_mul, eval_C, eval_X]
        linear_combination e1 - e0
      have hQ : ∀ v x, eval x (Qv v) = 0 := fun v x ↦ by fin_cases v; exact hQ0 x; exact hQ1 x
      funext v s
      have hp1 := hQ v ![0, 0, 1, 0]
      have hp2 := hQ v ![1, 0, 0, 0]
      simp [Qv] at hp1 hp2
      have h0 : κt v 0 = 0 := hp1.resolve_right hc0
      have h1 : κt v 1 = 0 := by
        have : κt v 1 * (c 0 * c 0) = 0 := by linear_combination hp2 - (c 0 * c 0) * h0
        exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero hc0 hc0)
      fin_cases s <;> simp [h0, h1]
    · -- Case 3: `c 1 ≠ 0` and `c 0 + c 1 ≠ 0`. Use pair `(0, 1)`: `z 6` only in `Bup 0` (slot 2),
      -- `z 7` only in `Bup 0` (slot 3).
      let y0 : MvPolynomial (Fin 4) K := C (c 0) * (X 0 - X 2) + C (c 1) * (X 1 - X 2)
      let y1 : MvPolynomial (Fin 4) K := C (c 0) * (X 0 - X 3) + C (c 1) * (X 1 - X 3)
      let y2 : MvPolynomial (Fin 4) K := C (c 0) * (X 0 - X 3) + C (c 1) * (X 2 - X 3)
      let y3 : MvPolynomial (Fin 4) K := C (c 0) * (X 1 - X 3) + C (c 1) * (X 2 - X 3)
      set L : MvPolynomial (Fin 4) K := C cp * (y0 - y3) + C dp * (y1 - y3)
      have hL : L ≠ 0 := by
        intro h0
        have e12 := congrArg (eval ![1, 1, 0, 0]) h0
        have e4 := congrArg (eval ![0, 0, 0, 1]) h0
        simp [L, y0, y1, y3] at e12 e4
        have h1 : cp + dp = 0 := by
          have : c 1 * (cp + dp) = 0 := by linear_combination e12
          exact (mul_eq_zero.mp this).resolve_left hc1
        have h2 : cp = 0 := e4.resolve_right (fun h ↦ hc01 (by linear_combination h))
        rcases hcd with hcp | hdp
        · exact hcp h2
        · exact hdp (by linear_combination h1 - h2)
      let Qv : Fin 2 → MvPolynomial (Fin 4) K := fun v ↦
        C (κt v 0) * y1 * (y0 - y2) + C (κt v 1) * y0 * (y1 - y2)
      have hQ1 : ∀ x : Fin 4 → K, eval x (Qv 1) = 0 := by
        refine quad_eq_zero_of_lin_mul hL fun x ↦ ?_
        have e1 := hBA 0 1 ![0, x 0, x 1, x 2, x 3, 0, 1, 0, 0, 0, 0]
        have e0 := hBA 0 1 ![0, x 0, x 1, x 2, x 3, 0, 0, 0, 0, 0, 0]
        have hy : ∀ m : Fin 4, yLow c ![0, x 0, x 1, x 2, x 3, 0, 1, 0, 0, 0, 0] m =
            yLow c ![0, x 0, x 1, x 2, x 3, 0, 0, 0, 0, 0, 0] m := fun m ↦ by
          fin_cases m <;> simp [yLow, lowerVecVal]
        have hyM : yLow c ![0, x 0, x 1, x 2, x 3, 0, 0, 0, 0, 0, 0] 0 = eval x y0 ∧
            yLow c ![0, x 0, x 1, x 2, x 3, 0, 0, 0, 0, 0, 0] 1 = eval x y1 ∧
            yLow c ![0, x 0, x 1, x 2, x 3, 0, 0, 0, 0, 0, 0] 2 = eval x y2 ∧
            yLow c ![0, x 0, x 1, x 2, x 3, 0, 0, 0, 0, 0, 0] 3 = eval x y3 := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [yLow, lowerVecVal, y0, y1, y2, y3]
        simp only [Bup, Aup, c47D1, c47D2, upLow, Matrix.cons_val, hy, hyM.1, hyM.2.1, hyM.2.2.1,
          hyM.2.2.2] at e1 e0
        simp only [L, Qv, map_add, map_sub, map_mul, eval_C]
        linear_combination e1 - e0
      have hQ01 : ∀ x : Fin 4 → K, eval x (Qv 0 + Qv 1) = 0 := by
        refine quad_eq_zero_of_lin_mul hL fun x ↦ ?_
        have e1 := hBA 0 1 ![0, x 0, x 1, x 2, x 3, 0, 0, 1, 0, 0, 0]
        have e0 := hBA 0 1 ![0, x 0, x 1, x 2, x 3, 0, 0, 0, 0, 0, 0]
        have hy : ∀ m : Fin 4, yLow c ![0, x 0, x 1, x 2, x 3, 0, 0, 1, 0, 0, 0] m =
            yLow c ![0, x 0, x 1, x 2, x 3, 0, 0, 0, 0, 0, 0] m := fun m ↦ by
          fin_cases m <;> simp [yLow, lowerVecVal]
        have hyM : yLow c ![0, x 0, x 1, x 2, x 3, 0, 0, 0, 0, 0, 0] 0 = eval x y0 ∧
            yLow c ![0, x 0, x 1, x 2, x 3, 0, 0, 0, 0, 0, 0] 1 = eval x y1 ∧
            yLow c ![0, x 0, x 1, x 2, x 3, 0, 0, 0, 0, 0, 0] 2 = eval x y2 ∧
            yLow c ![0, x 0, x 1, x 2, x 3, 0, 0, 0, 0, 0, 0] 3 = eval x y3 := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [yLow, lowerVecVal, y0, y1, y2, y3]
        simp only [Bup, Aup, c47D1, c47D2, upLow, Matrix.cons_val, hy, hyM.1, hyM.2.1, hyM.2.2.1,
          hyM.2.2.2] at e1 e0
        simp only [L, Qv, map_add, map_sub, map_mul, eval_C]
        linear_combination -(e1 - e0)
      have hQ : ∀ v x, eval x (Qv v) = 0 := fun v x ↦ by
        fin_cases v
        · have h1 := hQ01 x; rw [map_add, hQ1 x, add_zero] at h1; exact h1
        · exact hQ1 x
      funext v s
      have hp1 := hQ v ![0, 0, 1, 0]
      have hp2 := hQ v ![0, 1, 0, 0]
      simp [Qv, y0, y1, y2] at hp1 hp2
      have h1 : κt v 1 = 0 := by
        rcases hp1 with (h1 | h01) | hc1'
        · exact h1
        · exfalso; exact hc01 (by linear_combination -h01)
        · exact absurd hc1' hc1
      have h0 : κt v 0 = 0 := by
        have : κt v 0 * (c 1 * c 1) = 0 := by linear_combination hp2 - (c 1 * c 1) * h1
        exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero hc1 hc1)
      fin_cases s <;> simp [h0, h1]

end PairLevel

/-! ## Proposition 58.2 at the rule (`Prop58_2R`) -/

section RuleLevel

variable [CharZero K] {R : MvPolynomial (Fin 8) K}

set_option maxHeartbeats 800000 in
/-- **O2F-82. Proposition 58.2 (`Prop58_2R`)**: constant exit, `E₄`, case (U), linear lower rule
give `KZero16 R E`. -/
theorem prop58_2R : Prop58_2R (K := K) := by
  classical
  intro R E y hS hE4 hc hU hL
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hα : TypeAlpha R := hS.ord.1
  have hN := E.eN_eq_of_constAt hS.eD hc
  set S6 : Finset (Fin 8) := {1, 2, 3, 4, 5, 6}
  have hup := aeval_upPt_eD_ne_zero E hS.eD
  set G : MvPolynomial (Fin 3) K := E.eD * ∏ v ∈ S6.filter (fun v ↦ E.lam v ≠ 0), E.lam v with hGd
  have hG0 : G ≠ 0 :=
    mul_ne_zero hS.eD (Finset.prod_ne_zero_iff.mpr fun v hv ↦ (Finset.mem_filter.mp hv).2)
  set F : MvPolynomial (Fin 3) K :=
    E.eD * ∏ v ∈ S6.filter (fun v ↦ aeval E.upPt (E.lam v) ≠ 0), E.lam v with hFd
  have hF0 : aeval E.upPt F ≠ 0 := by
    rw [hFd, map_mul, map_prod]
    exact mul_ne_zero hup (Finset.prod_ne_zero_iff.mpr fun v hv ↦ (Finset.mem_filter.mp hv).2)
  obtain ⟨g, hg, hgen⟩ := exists_generic_exit E hS.eD F hF0
  have hl1 : E.lam 1 = 0 := hE4 1 (by decide)
  have hl2 : E.lam 2 = 0 := hE4 2 (by decide)
  have hAB : Generic3 (fun a ↦ (∀ z : Fin 8 → K, z 7 = 0 → eval z (upJet3 R E a) = 0) ∨
      lowJet R E a = X 7 * lamLin (E.lamAt a)) := by
    have hpt := generic3_and (generic3_and (generic3_and hU (rem47_1Shape R E y hS hc hU)) hL)
      (generic3_ne_zero (mul_ne_zero hg hG0))
    refine generic3_imp (fun a ⟨⟨⟨hUa, κt, hκt⟩, ⟨ℓ, hℓ, hlowL⟩⟩, ha⟩ ↦ ?_) hpt
    rw [map_mul] at ha
    obtain ⟨h1, hFa⟩ := hgen a (left_ne_zero_of_mul ha)
    have hGa := right_ne_zero_of_mul ha
    rw [hGd, map_mul, map_prod] at hGa
    rw [hFd, map_mul, map_prod] at hFa
    have h2 : eval (E.upA a) E.eD ≠ 0 := left_ne_zero_of_mul hFa
    have hlo : ∀ v ∈ S6, E.lam v ≠ 0 → eval a (E.lam v) ≠ 0 := fun v hv hv0 ↦
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hGa) v (Finset.mem_filter.mpr ⟨hv, hv0⟩)
    have hupv : ∀ v ∈ S6, aeval E.upPt (E.lam v) ≠ 0 → eval (E.upA a) (E.lam v) ≠ 0 :=
      fun v hv hv0 ↦ Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hFa) v
        (Finset.mem_filter.mpr ⟨hv, hv0⟩)
    obtain ⟨κ, hκ⟩ := (hess_eq_bRule hS.ma hα E a h1).2
    have hg0 := E.exitGrad_eq_zero_of_eN hN a h1
    have hlow : lowJet R E a = bRule (E.lamAt a) 0 κ := by rw [← hg0]; exact hκ
    have hupp := upJet_eq_of_upTriv hS.ma hα E a h2 hUa
    have hz0 : E.lamAt a 0 = 0 := by simp [ExitData.lamAt, hl1]
    have hz1 : E.lamAt a 1 = 0 := by simp [ExitData.lamAt, hl2]
    have hz0' : E.lamAt (E.upA a) 0 = 0 := by simp [ExitData.lamAt, hl1]
    have hz1' : E.lamAt (E.upA a) 1 = 0 := by simp [ExitData.lamAt, hl2]
    have hl_eq : E.lamAt a = ![0, 0, E.lamAt a 2, E.lamAt a 3] := by
      funext i; fin_cases i <;> simp [hz0, hz1]
    have hl'_eq : E.lamAt (E.upA a) = ![0, 0, E.lamAt (E.upA a) 2, E.lamAt (E.upA a) 3] := by
      funext i; fin_cases i <;> simp [hz0', hz1']
    have hab : E.lamAt a 2 ≠ 0 ∨ E.lamAt a 3 ≠ 0 := by
      rcases lam45_of_notSubC E hS.notC with h4 | h5
      · exact Or.inl (mul_ne_zero h1 (hlo 4 (by decide) h4))
      · exact Or.inr (mul_ne_zero h1 (hlo 5 (by decide) h5))
    have hcd : E.lamAt (E.upA a) 2 ≠ 0 ∨ E.lamAt (E.upA a) 3 ≠ 0 := by
      have hU6 := hS.zup; push Not at hU6
      obtain ⟨v, hv, hv0⟩ := hU6
      have hidx : ∀ k : Fin 6, (![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 8) k ∈ S6 := by decide
      have hk : ∃ k : Fin 6, (![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 8) k = v := by
        simp at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
      obtain ⟨k, rfl⟩ := hk
      have hne := lam6_lamAt E hα (E.upA a) h2 k
      have hnz : lam6 (E.lamAt (E.upA a)) k ≠ 0 := by
        rw [hne]; exact mul_ne_zero h2 (hupv _ (hidx k) hv0)
      by_contra h0; push Not at h0
      rw [hl'_eq, h0.1, h0.2] at hnz
      fin_cases k <;> simp [lam6] at hnz
    have hbd : bRule ![0, 0, E.lamAt a 2, E.lamAt a 3] 0 κ =
        lamLin ![0, 0, E.lamAt a 2, E.lamAt a 3] * ℓ := by
      rw [← hl_eq, ← hlow, hlowL]
    obtain ⟨c, hκ_eq⟩ := kap_of_lowLin_E4 hab hℓ hbd
    by_cases hc0 : c 0 = 0 ∧ c 1 = 0
    · right
      have hκ0 : κ = 0 := by
        funext i j; rw [hκ_eq]; fin_cases i <;> simp [hc0.1, hc0.2]
      rw [hlow, hκ0, bRule_zero_zero]
    · left
      have hcnz : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
        by_contra h0; push Not at h0; exact hc0 h0
      have hall : ∀ i j, crossPolV2
          (tab (bRule ![0, 0, E.lamAt a 2, E.lamAt a 3] 0
            (fun r s ↦ -(c r * (![E.lamAt a 2, E.lamAt a 3] : Fin 2 → K) s))))
          (tab (X 7 * lamForm ![0, 0, E.lamAt (E.upA a) 2, E.lamAt (E.upA a) 3]))
          (tab (c0Form κt)) i j = 0 := by
        intro i j
        have hsp := secondPair16_at_all hS.ma hS.ga hα E a h1 h2 hUa i j
        have h7 : ∀ S, 7 ∉ S → tab (upJet R E a) S = 0 := fun S hS7 ↦ by
          rw [hupp]; exact tab_X7_mul_eq_zero _ S hS7
        rw [crossPolV2_congr_of_seven _ h7 (U' := tab (upJet3 R E a)) (U'' := tab (c0Form κt))
          (fun S hS7 ↦ hκt (boolVec S) (by simp [boolVec, hS7]))] at hsp
        rw [hlow, hupp, hl_eq, hl'_eq, hκ_eq] at hsp
        exact hsp
      have hκt0 := prop58_2_pair hab hcd hcnz hall
      intro z hz
      rw [hκt z hz, hκt0]
      simp [c0Form]
  rcases generic3_or_left (closedGen_c0Zero16 E hS.eD) hAB with hC | hK
  · exact rem47_1K R E y hS hc hU hC
  · exact hK

end RuleLevel

end

end IntegrableSystems.CubeType.O2ConjS1
