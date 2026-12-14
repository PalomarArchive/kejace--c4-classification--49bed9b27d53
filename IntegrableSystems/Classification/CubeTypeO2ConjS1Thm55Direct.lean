module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm55ExclOf
public import IntegrableSystems.Classification.CubeTypeO2ConjS1ClassSigma

/-!
# Direct pole-specialization proof of Theorem 55.1 excluded classes (`Thm55Excl`)

Replaces the 119 generated Nullstellensatz certificate modules (`CubeTypeO2ConjS1Class*`,
18,778 lines) and `CubeTypeO2ConjS1Thm55Excl` with a single direct, conceptual proof of
`thm55Excl_direct : Thm55Excl (K := K)` over characteristic zero.

## Mathematical mechanism

1. **Unconditional cleared pair bridge (`crossCl_eq_zero_of_pairCons`,
   `crossCl_eq_zero_of_allPairs`)**: Because `homog (evalP (bRule l e κ)) N D` is multiaffine
   in the denominator coordinates `D 4, D 5, D 6` and agrees with `N 7 * upAClRaw + upBClRaw`
   whenever `D 4, D 5, D 6 ≠ 0`, the identity holds unconditionally for **all** `D 4, D 5, D 6 : K`,
   including pole points where one or more lower slopes `lowACl l z ℓ` vanish.
2. **Pole-specialization cascade**: At points `z : Fin 11 → K` where one or two lower slopes
   vanish, `lowNegBCl` becomes a pure linear combination of the lower divisibility remainders `r_i`
   (independent of the extra lower parameters `e 0, e 1, e 2, ...`). Thus each of the 7 upper
   unknowns `e' 0, e' 1, e' 2, κ' 0 0, κ' 0 1, κ' 1 0, κ' 1 1` is eliminated sequentially by 1–5
   sparse `{-1, 0, 1}` evaluations, forcing either all upper unknowns to vanish (Case (U)) or
   all lower remainders to vanish (Case (L), `lamLin l ∣ bRule l e κ`).
3. **Assembly (`thm55Excl_direct`)**: Combines the 6 direct representative proofs with the `σ₂`
   symmetry transfers `classRep_16x16_of_34x34` and `classRep_16x1236_of_34x1234` via
   `thm55Excl_of`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2PairTable O2PairTower O2Thm12Pair
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Section 1: Unconditional cleared pair bridge -/

/-- Cleared lower slope `lowA` of `bRule l e κ` at `z`, face `ℓ`. -/
private def lowACl (l : Fin 4 → K) (z : Fin 11 → K) (ℓ : Fin 4) : K :=
  let v := lowerVecVal z 0 ℓ
  l 0 * (v 1 - v 3) + l 1 * (v 2 - v 3) + l 2 * (v 4 - v 6) + l 3 * (v 5 - v 6)

/-- Cleared negated lower constant term `-lowB` of `bRule l e κ` at `z`, face `ℓ`. -/
private def lowNegBCl (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K)
    (z : Fin 11 → K) (ℓ : Fin 4) : K :=
  let v := lowerVecVal z 0 ℓ
  let a := lowACl l z ℓ;
  -((-e 0 * v 0 - e 1 * v 3 - e 2 * v 6) * a -
    e 1 * (l 0 + l 1) * (v 1 - v 3) * (v 2 - v 3) -
    e 2 * (l 2 + l 3) * (v 4 - v 6) * (v 5 - v 6) +
    κ 0 0 * (v 1 - v 3) * (v 4 - v 6) + κ 0 1 * (v 1 - v 3) * (v 5 - v 6) +
    κ 1 0 * (v 2 - v 3) * (v 4 - v 6) + κ 1 1 * (v 2 - v 3) * (v 5 - v 6))

/-- Cleared upper `X₇`-slope of `bRule l e κ` evaluated at `(N, D)` with `D 0..3 = D 7 = 1`. -/
private def upAClRaw (l : Fin 4 → K) (N D : Fin 8 → K) : K :=
  (l 0 * (N 1 - N 3) + l 1 * (N 2 - N 3)) * D 4 * D 5 * D 6 +
    l 2 * (N 4 * D 6 - N 6 * D 4) * D 5 +
    l 3 * (N 5 * D 6 - N 6 * D 5) * D 4

/-- Cleared upper `X₇ = 0` term of `bRule l e κ` evaluated at `(N, D)` with `D 0..3 = D 7 = 1`. -/
private def upBClRaw (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K)
    (N D : Fin 8 → K) : K :=
  (-e 0 * N 0 - e 1 * N 3) * upAClRaw l N D -
    e 2 * N 6 * (l 0 * (N 1 - N 3) + l 1 * (N 2 - N 3)) * D 4 * D 5 +
    e 2 * (-(l 2 + l 3) * N 4 * N 5 * D 6 + l 3 * N 4 * N 6 * D 5 + l 2 * N 5 * N 6 * D 4) -
    e 1 * (l 0 + l 1) * (N 1 - N 3) * (N 2 - N 3) * D 4 * D 5 * D 6 +
    (κ 0 0 * (N 1 - N 3) + κ 1 0 * (N 2 - N 3)) * (N 4 * D 6 - N 6 * D 4) * D 5 +
    (κ 0 1 * (N 1 - N 3) + κ 1 1 * (N 2 - N 3)) * (N 5 * D 6 - N 6 * D 5) * D 4

/-- Upper-face numerator vector with lower solutions cleared. -/
private def upNCl (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K)
    (z : Fin 11 → K) (i : Fin 4) : Fin 8 → K :=
  ![z ((![1, 2, 3, 4] : Fin 4 → Fin 11) i), z ((![5, 5, 6, 7] : Fin 4 → Fin 11) i),
    z ((![6, 8, 8, 9] : Fin 4 → Fin 11) i), z ((![7, 9, 10, 10] : Fin 4 → Fin 11) i),
    lowNegBCl l e κ z (upLow i 0), lowNegBCl l e κ z (upLow i 1),
    lowNegBCl l e κ z (upLow i 2), 0]

/-- Upper-face denominator vector with lower slopes. -/
private def upDCl (l : Fin 4 → K) (z : Fin 11 → K) (i : Fin 4) : Fin 8 → K :=
  ![1, 1, 1, 1, lowACl l z (upLow i 0), lowACl l z (upLow i 1), lowACl l z (upLow i 2), 1]

/-- Cleared pair cross-polynomial evaluation at `z`, faces `(i, j)`. -/
private def crossCl (l l' : Fin 4 → K) (e e' : Fin 3 → K) (κ κ' : Fin 2 → Fin 2 → K)
    (z : Fin 11 → K) (i j : Fin 4) : K :=
  upBClRaw l' e' κ' (upNCl l e κ z i) (upDCl l z i) *
      upAClRaw l' (upNCl l e κ z j) (upDCl l z j) -
    upBClRaw l' e' κ' (upNCl l e κ z j) (upDCl l z j) *
      upAClRaw l' (upNCl l e κ z i) (upDCl l z i)

private lemma lowACl_eq (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K)
    (z : Fin 11 → K) (ℓ : Fin 4) :
    lowA (evalP (bRule l e κ)) z ℓ = lowACl l z ℓ := by
  rw [lowA_bRule]; rfl

private lemma lowNegBCl_eq (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K)
    (z : Fin 11 → K) (ℓ : Fin 4) :
    -lowB (evalP (bRule l e κ)) z ℓ = lowNegBCl l e κ z ℓ := by
  simp only [lowB, evalP_bRule, lowerVecVal_seven, lowNegBCl, lowACl]
  ring

/-- `homog` is affine in each denominator coordinate `d k`. -/
private lemma homog_affine_d (Q : (Fin 8 → K) → K) (n d : Fin 8 → K) (k : Fin 8) (x : K) :
    homog (A := K) Q n (update d k x) =
      (1 - x) * homog (A := K) Q n (update d k 0) +
        x * homog (A := K) Q n (update d k 1) := by
  simp only [homog, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hk : k ∈ S
  · have hmem : ∀ y : K, ∏ j ∈ Sᶜ, (update d k y j - n j) = ∏ j ∈ Sᶜ, (d j - n j) := fun y ↦
      Finset.prod_congr rfl fun j hj ↦ by
        have hjk : j ≠ k := fun h ↦ Finset.mem_compl.mp hj (h ▸ hk)
        simp [hjk]
    rw [hmem x, hmem 0, hmem 1]
    ring
  · have hkc : k ∈ Sᶜ := Finset.mem_compl.mpr hk
    have hsplit : ∀ y : K,
        ∏ j ∈ Sᶜ, (update d k y j - n j) = (y - n k) * ∏ j ∈ Sᶜ.erase k, (d j - n j) := fun y ↦ by
      rw [← Finset.mul_prod_erase Sᶜ _ hkc, update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [(Finset.mem_erase.mp hj).1]
    rw [hsplit x, hsplit 0, hsplit 1]
    ring

/-- Two affine functions on `K` that agree at `1` and `2` are equal everywhere. -/
private lemma affine_eq_of_eq_one_two {f g : K → K}
    (hf : ∀ x, f x = (1 - x) * f 0 + x * f 1)
    (hg : ∀ x, g x = (1 - x) * g 0 + x * g 1)
    (h1 : f 1 = g 1) (h2 : f 2 = g 2) (x : K) : f x = g x := by
  have h0 : f 0 = g 0 := by
    have a := hf 2
    have b := hg 2
    linear_combination a - b - h2 + 2 * h1
  rw [hf x, hg x, h0, h1]

private lemma homog_bRule_of_ne_zero (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K)
    (N D : Fin 8 → K)
    (h0 : D 0 = 1) (h1 : D 1 = 1) (h2 : D 2 = 1) (h3 : D 3 = 1) (h7 : D 7 = 1)
    (h4 : D 4 ≠ 0) (h5 : D 5 ≠ 0) (h6 : D 6 ≠ 0) :
    homog (A := K) (evalP (bRule l e κ)) N D = N 7 * upAClRaw l N D + upBClRaw l e κ N D := by
  have hd : ∀ j : Fin 8, D j ≠ 0 := by
    intro j; fin_cases j <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]
  rw [homog_eq_prod_mul (multiAffine_bRule l e κ) N D hd]
  simp only [Fin.prod_univ_eight, evalP_bRule, upAClRaw, upBClRaw, h0, h1, h2, h3, h7,
    div_one, one_mul, mul_one]
  field_simp [h4, h5, h6]
  ring

private lemma homog_bRule [CharZero K] (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K)
    (N D : Fin 8 → K)
    (h0 : D 0 = 1) (h1 : D 1 = 1) (h2 : D 2 = 1) (h3 : D 3 = 1) (h7 : D 7 = 1) :
    homog (A := K) (evalP (bRule l e κ)) N D = N 7 * upAClRaw l N D + upBClRaw l e κ N D := by
  have h45 : ∀ (D : Fin 8 → K), D 0 = 1 → D 1 = 1 → D 2 = 1 → D 3 = 1 → D 7 = 1 →
      D 4 ≠ 0 → D 5 ≠ 0 →
      homog (A := K) (evalP (bRule l e κ)) N D = N 7 * upAClRaw l N D + upBClRaw l e κ N D := by
    intro D h0 h1 h2 h3 h7 h4 h5
    have hupd : update D 6 (D 6) = D := update_eq_self 6 D
    rw [← hupd]
    refine affine_eq_of_eq_one_two (f := fun x ↦ homog (A := K) (evalP (bRule l e κ)) N (update D 6 x))
      (g := fun x ↦ N 7 * upAClRaw l N (update D 6 x) + upBClRaw l e κ N (update D 6 x))
      (fun x ↦ homog_affine_d _ N D 6 x)
      (fun x ↦ by simp only [upAClRaw, upBClRaw, update_self, update_of_ne (by decide : (4 : Fin 8) ≠ 6),
        update_of_ne (by decide : (5 : Fin 8) ≠ 6)]; ring)
      (homog_bRule_of_ne_zero l e κ N _ (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])
        (by simp [h7]) (by simp [h4]) (by simp [h5]) (by simp))
      (homog_bRule_of_ne_zero l e κ N _ (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])
        (by simp [h7]) (by simp [h4]) (by simp [h5]) (by simp)) (D 6)
  have h4' : ∀ (D : Fin 8 → K), D 0 = 1 → D 1 = 1 → D 2 = 1 → D 3 = 1 → D 7 = 1 →
      D 4 ≠ 0 →
      homog (A := K) (evalP (bRule l e κ)) N D = N 7 * upAClRaw l N D + upBClRaw l e κ N D := by
    intro D h0 h1 h2 h3 h7 h4
    have hupd : update D 5 (D 5) = D := update_eq_self 5 D
    rw [← hupd]
    refine affine_eq_of_eq_one_two (f := fun x ↦ homog (A := K) (evalP (bRule l e κ)) N (update D 5 x))
      (g := fun x ↦ N 7 * upAClRaw l N (update D 5 x) + upBClRaw l e κ N (update D 5 x))
      (fun x ↦ homog_affine_d _ N D 5 x)
      (fun x ↦ by simp only [upAClRaw, upBClRaw, update_self, update_of_ne (by decide : (4 : Fin 8) ≠ 5),
        update_of_ne (by decide : (6 : Fin 8) ≠ 5)]; ring)
      (h45 _ (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])
        (by simp [h7]) (by simp [h4]) (by simp))
      (h45 _ (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])
        (by simp [h7]) (by simp [h4]) (by simp)) (D 5)
  have hupd : update D 4 (D 4) = D := update_eq_self 4 D
  rw [← hupd]
  refine affine_eq_of_eq_one_two (f := fun x ↦ homog (A := K) (evalP (bRule l e κ)) N (update D 4 x))
    (g := fun x ↦ N 7 * upAClRaw l N (update D 4 x) + upBClRaw l e κ N (update D 4 x))
    (fun x ↦ homog_affine_d _ N D 4 x)
    (fun x ↦ by simp only [upAClRaw, upBClRaw, update_self, update_of_ne (by decide : (5 : Fin 8) ≠ 4),
      update_of_ne (by decide : (6 : Fin 8) ≠ 4)]; ring)
    (h4' _ (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3]) (by simp [h7]) (by simp))
    (h4' _ (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3]) (by simp [h7]) (by simp)) (D 4)

private lemma upperNG_bRule_eq (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K)
    (z : Fin 11 → K) (c : K) (i : Fin 4) :
    upperNG (homog (A := K) (evalP (bRule l e κ))) z 1 c i = update (upNCl l e κ z i) 7 c := by
  have hB : ∀ ℓ, lowerBG (homog (A := K) (evalP (bRule l e κ))) z 1 ℓ =
      lowB (evalP (bRule l e κ)) z ℓ := lowerBG_eq (multiAffine_bRule l e κ) z
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [upperNG, upNCl, upLow, hB, lowNegBCl_eq]

private lemma upperDG_bRule_eq (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K)
    (z : Fin 11 → K) (i : Fin 4) :
    upperDG (homog (A := K) (evalP (bRule l e κ))) z 1 1 i = upDCl l z i := by
  have hA : ∀ ℓ, lowerAG (homog (A := K) (evalP (bRule l e κ))) z 1 ℓ =
      lowA (evalP (bRule l e κ)) z ℓ := lowerAG_eq (multiAffine_bRule l e κ) z
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [upperDG, upDCl, upLow, hA, lowACl_eq]

private lemma upperBG2_bRule [CharZero K] (l l' : Fin 4 → K) (e e' : Fin 3 → K)
    (κ κ' : Fin 2 → Fin 2 → K) (z : Fin 11 → K) (i : Fin 4) :
    upperBG2 (homog (A := K) (evalP (bRule l e κ))) (homog (A := K) (evalP (bRule l' e' κ'))) z 1 i =
      upBClRaw l' e' κ' (upNCl l e κ z i) (upDCl l z i) := by
  rw [upperBG2, upperNG_bRule_eq, upperDG_bRule_eq]
  have h0 : update (upNCl l e κ z i) 7 0 = upNCl l e κ z i := by
    rw [update_eq_self_iff]; rfl
  rw [h0, homog_bRule l' e' κ' _ _ rfl rfl rfl rfl rfl]
  have h7 : upNCl l e κ z i 7 = 0 := rfl
  rw [h7]; ring

private lemma upperAG2_bRule [CharZero K] (l l' : Fin 4 → K) (e e' : Fin 3 → K)
    (κ κ' : Fin 2 → Fin 2 → K) (z : Fin 11 → K) (i : Fin 4) :
    upperAG2 (homog (A := K) (evalP (bRule l e κ))) (homog (A := K) (evalP (bRule l' e' κ'))) z 1 i =
      upAClRaw l' (upNCl l e κ z i) (upDCl l z i) := by
  rw [upperAG2]
  have hu := homog_update_seven (evalP (bRule l' e' κ'))
    (upperNG (homog (A := K) (evalP (bRule l e κ))) z 1 0 i)
    (upperDG (homog (A := K) (evalP (bRule l e κ))) z 1 1 i) 1 0
  have e1 := upperNG_update2 (homog (A := K) (evalP (bRule l e κ))) z 1 0 1 i
  have e2 := upperNG_update2 (homog (A := K) (evalP (bRule l e κ))) z 1 0 0 i
  have e3 := upperDG_update2 (homog (A := K) (evalP (bRule l e κ))) z 1 1 1 i
  have e4 := upperDG_update2 (homog (A := K) (evalP (bRule l e κ))) z 1 1 0 i
  rw [← e4, ← e1, hu, e3, e2, e1, upperNG_bRule_eq, upperNG_bRule_eq, upperDG_bRule_eq]
  rw [homog_bRule l' e' κ' _ _ rfl rfl rfl rfl rfl, homog_bRule l' e' κ' _ _ rfl rfl rfl rfl rfl]
  simp only [upAClRaw, upBClRaw, update_self,
    update_of_ne (by decide : (0 : Fin 8) ≠ 7),
    update_of_ne (by decide : (1 : Fin 8) ≠ 7),
    update_of_ne (by decide : (2 : Fin 8) ≠ 7),
    update_of_ne (by decide : (3 : Fin 8) ≠ 7),
    update_of_ne (by decide : (4 : Fin 8) ≠ 7),
    update_of_ne (by decide : (5 : Fin 8) ≠ 7),
    update_of_ne (by decide : (6 : Fin 8) ≠ 7)]
  ring

/-- **Unconditional cleared pair equation** for arbitrary face pairs `(i, j)` (valid at all `z`,
including pole points where lower slopes vanish). -/
private theorem crossCl_eq_zero_of_allPairs [CharZero K] {l l' : Fin 4 → K} {e e' : Fin 3 → K}
    {κ κ' : Fin 2 → Fin 2 → K}
    (h : ∀ i j, crossPolyV2 (tab (bRule l e κ)) (tab (bRule l' e' κ')) i j = 0)
    (i j : Fin 4) (z : Fin 11 → K) :
    crossCl l l' e e' κ κ' z i j = 0 := by
  have hev := congrArg (MvPolynomial.eval z) (h i j)
  rw [map_zero] at hev
  have hbridge := eval_crossPolyV2 (evalP (bRule l e κ)) (evalP (bRule l' e' κ')) z i j
  rw [crossG2, upperBG2_bRule, upperAG2_bRule, upperBG2_bRule, upperAG2_bRule] at hbridge
  exact hbridge.symm.trans hev

/-- **Unconditional cleared pair equation** for face pairs `(0, j)` from `PairCons`. -/
private theorem crossCl_eq_zero_of_pairCons [CharZero K] {l l' : Fin 4 → K} {e e' : Fin 3 → K}
    {κ κ' : Fin 2 → Fin 2 → K}
    (h : PairCons (bRule l e κ) (bRule l' e' κ')) (j : Fin 4) (z : Fin 11 → K) :
    crossCl l l' e e' κ κ' z 0 j = 0 := by
  have hev := congrArg (MvPolynomial.eval z) (h j)
  rw [map_zero] at hev
  have hbridge := eval_crossPolyV2 (evalP (bRule l e κ)) (evalP (bRule l' e' κ')) z 0 j
  rw [crossG2, upperBG2_bRule, upperAG2_bRule, upperBG2_bRule, upperAG2_bRule] at hbridge
  exact hbridge.symm.trans hev

/-! ## Section 2: Case (L) divisibility helpers and evaluation tactic -/

private lemma upper_eq_zero {e' : Fin 3 → K} {κ' : Fin 2 → Fin 2 → K}
    (hf0 : e' 0 = 0) (hf1 : e' 1 = 0) (hf2 : e' 2 = 0)
    (hm00 : κ' 0 0 = 0) (hm01 : κ' 0 1 = 0) (hm10 : κ' 1 0 = 0) (hm11 : κ' 1 1 = 0) :
    e' = 0 ∧ κ' = 0 :=
  ⟨funext fun i ↦ by fin_cases i <;> simp [hf0, hf1, hf2],
    funext fun i ↦ funext fun j ↦ by fin_cases i <;> fin_cases j <;> simp [hm00, hm01, hm10, hm11]⟩

private lemma caseL_34 [CharZero K] {e : Fin 3 → K} {κ : Fin 2 → Fin 2 → K}
    (h0 : κ 1 0 + κ 0 0 = 0) (h1 : κ 1 1 + κ 0 1 = 0) (h2 : κ 0 0 + e 2 = 0) (h3 : κ 0 1 = 0) :
    ∃ ℓ : MvPolynomial (Fin 8) K, ℓ.totalDegree ≤ 1 ∧
      bRule ![1, -1, 0, 1] e κ = lamLin ![1, -1, 0, 1] * ℓ := by
  have hk01 : κ 0 1 = 0 := h3
  have hk11 : κ 1 1 = 0 := by linear_combination h1 - hk01
  have hk00 : κ 0 0 = -e 2 := by linear_combination h2
  have hk10 : κ 1 0 = e 2 := by linear_combination h0 - hk00
  have hq : bRule ![1, -1, 0, 1] e κ = lamLin ![1, -1, 0, 1] *
      (X 7 - C (e 0) * X 0 - C (e 1) * X 3 - C (e 2) * X 6 - C (e 2) * (X 4 - X 6) :
        MvPolynomial (Fin 8) K) := by
    have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
    apply MvPolynomial.funext; intro x
    simp only [bRule, lamLin, hk01, hk11, hk00, hk10, map_add, map_sub, map_mul, eval_X, eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hl0 : (![1, -1, 0, 1] : Fin 4 → K) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  exact ⟨_, deg_of_bRule_eq hl0 hq, hq⟩

private lemma caseL_16 [CharZero K] {e : Fin 3 → K} {κ : Fin 2 → Fin 2 → K}
    (h0 : κ 0 0 + e 1 = 0) (h1 : κ 0 1 - e 1 = 0) (h2 : κ 1 0 = 0) (h3 : κ 1 1 - κ 1 0 = 0) :
    ∃ ℓ : MvPolynomial (Fin 8) K, ℓ.totalDegree ≤ 1 ∧
      bRule ![0, 1, 1, -1] e κ = lamLin ![0, 1, 1, -1] * ℓ := by
  have hk00 : κ 0 0 = -e 1 := by linear_combination h0
  have hk01 : κ 0 1 = e 1 := by linear_combination h1
  have hk10 : κ 1 0 = 0 := h2
  have hk11 : κ 1 1 = 0 := by linear_combination h3 + hk10
  have hq : bRule ![0, 1, 1, -1] e κ = lamLin ![0, 1, 1, -1] *
      (X 7 - C (e 0) * X 0 - C (e 1) * X 3 - C (e 2) * X 6 - C (e 1) * (X 1 - X 3) :
        MvPolynomial (Fin 8) K) := by
    have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
    apply MvPolynomial.funext; intro x
    simp only [bRule, lamLin, hk00, hk01, hk10, hk11, map_add, map_sub, map_mul, eval_X, eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hl0 : (![0, 1, 1, -1] : Fin 4 → K) ≠ 0 := fun h ↦ by simpa using congrFun h 1
  exact ⟨_, deg_of_bRule_eq hl0 hq, hq⟩

private lemma caseL_1234 [CharZero K] {e : Fin 3 → K} {κ : Fin 2 → Fin 2 → K}
    (h0 : κ 0 0 = 0) (h1 : κ 1 0 = 0) :
    ∃ ℓ : MvPolynomial (Fin 8) K, ℓ.totalDegree ≤ 1 ∧
      bRule ![0, 0, 0, 1] e κ = lamLin ![0, 0, 0, 1] * ℓ := by
  have hq : bRule ![0, 0, 0, 1] e κ = lamLin ![0, 0, 0, 1] *
      (X 7 - C (e 0) * X 0 - C (e 1) * X 3 - C (e 2) * X 6 +
        C (κ 0 1) * (X 1 - X 3) + C (κ 1 1) * (X 2 - X 3) - C (e 2) * (X 4 - X 6) :
        MvPolynomial (Fin 8) K) := by
    have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
    apply MvPolynomial.funext; intro x
    simp only [bRule, lamLin, h0, h1, map_add, map_sub, map_mul, eval_X, eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hl0 : (![0, 0, 0, 1] : Fin 4 → K) ≠ 0 := fun h ↦ by simpa using congrFun h 3
  exact ⟨_, deg_of_bRule_eq hl0 hq, hq⟩

private lemma caseL_1236 [CharZero K] {e : Fin 3 → K} {κ : Fin 2 → Fin 2 → K}
    (h0 : κ 0 0 + κ 0 1 = 0) (h1 : κ 1 0 + κ 1 1 = 0) :
    ∃ ℓ : MvPolynomial (Fin 8) K, ℓ.totalDegree ≤ 1 ∧
      bRule ![0, 0, 1, -1] e κ = lamLin ![0, 0, 1, -1] * ℓ := by
  have hk00 : κ 0 0 = -κ 0 1 := by linear_combination h0
  have hk10 : κ 1 0 = -κ 1 1 := by linear_combination h1
  have hq : bRule ![0, 0, 1, -1] e κ = lamLin ![0, 0, 1, -1] *
      (X 7 - C (e 0) * X 0 - C (e 1) * X 3 - C (e 2) * X 6 -
        C (κ 0 1) * (X 1 - X 3) - C (κ 1 1) * (X 2 - X 3) :
        MvPolynomial (Fin 8) K) := by
    have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
    apply MvPolynomial.funext; intro x
    simp only [bRule, lamLin, hk00, hk10, map_add, map_sub, map_mul, eval_X, eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hl0 : (![0, 0, 1, -1] : Fin 4 → K) ≠ 0 := fun h ↦ by simpa using congrFun h 2
  exact ⟨_, deg_of_bRule_eq hl0 hq, hq⟩

local macro "cl_eval" h:term:max "[" rws:Lean.Parser.Tactic.rwRule,* "]" c:term:max : tactic => do
  let hpt := Lean.mkIdent `hpt
  let rwTacs ← rws.getElems.mapM fun r => `(tactic| try rw [$r] at $hpt:ident)
  `(tactic| (
    have $hpt:ident := $h
    simp only [crossCl, upBClRaw, upAClRaw, upNCl, upDCl, lowNegBCl, lowACl, upLow,
      lowerVecVal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at $hpt:ident
    $rwTacs*
    conv at $hpt:ident => lhs; norm_num
    linear_combination ($c : K) * $hpt:ident))

local macro "cl_eval0" h:term:max c:term:max : tactic =>
  `(tactic| (
    have hpt := $h
    simp only [crossCl, upBClRaw, upAClRaw, upNCl, upDCl, lowNegBCl, lowACl, upLow,
      lowerVecVal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpt
    conv at hpt => lhs; norm_num
    linear_combination ($c : K) * hpt))

private lemma cancel_right {a u : K} (h : a * u = 0) (hu : u ≠ 0) : a = 0 :=
  (mul_eq_zero.mp h).resolve_right hu

private lemma cancel_pow_right {a u : K} {n : ℕ} (h : a ^ n * u = 0) (hu : u ≠ 0) : a = 0 :=
  eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_right hu)

/-! ## Section 3: Direct pole-cascade proofs of the six class representatives -/

section Classes
set_option maxHeartbeats 800000

/-- Class `34 | 3456`: `l = ![1, -1, 0, 1]`, `l' = ![1, -1, 0, 0]`. -/
private theorem classRep_34x3456 [CharZero K] :
    ClassRep (K := K) ![1, -1, 0, 1] ![1, -1, 0, 0] := by
  intro e e' κ κ' h
  by_cases hL : κ 1 0 + κ 0 0 = 0 ∧ κ 1 1 + κ 0 1 = 0 ∧ κ 0 0 + e 2 = 0 ∧ κ 0 1 = 0
  · exact Or.inr (caseL_34 hL.1 hL.2.1 hL.2.2.1 hL.2.2.2)
  left
  have hcl := crossCl_eq_zero_of_pairCons h
  set r0 : K := κ 1 0 + κ 0 0
  set r1 : K := κ 1 1 + κ 0 1
  set r2 : K := κ 0 0 + e 2
  set r3 : K := κ 0 1
  have hk01 : κ 0 1 = r3 := rfl
  have hk11 : κ 1 1 = r1 - r3 := by ring
  have hk00 : κ 0 0 = r2 - e 2 := by ring
  have hk10 : κ 1 0 = r0 - r2 + e 2 := by ring
  have hf0 : e' 0 = 0 := by
    cl_eval0 (hcl 1 ![0, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0]) (1 / 32)
  have hm10 : κ' 1 0 = 0 := by
    by_contra hu
    have hr3 : r3 = 0 := cancel_right (by
      cl_eval (hcl 3 ![0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0]) [hf0, hk01, hk11, hk00, hk10] (1 / 4)) hu
    have hr0 : r0 = 0 := cancel_right (by
      cl_eval (hcl 3 ![0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0]) [hf0, hk01, hk11, hk00, hk10] (1 / 4)) hu
    have hr1 : r1 - r3 = 0 := cancel_right (by
      cl_eval (hcl 3 ![0, 0, -1, 0, 0, 0, -1, 0, 0, -1, -1]) [hf0, hk01, hk11, hk00, hk10] (-1 / 4)) hu
    have hr2 : r0 - r1 - r2 + r3 = 0 := cancel_right (by
      cl_eval (hcl 3 ![0, 0, -1, 0, 0, 1, -1, 1, 0, 0, 0]) [hf0, hk01, hk11, hk00, hk10] (1 / 8)) hu
    exact hL ⟨hr0, by linear_combination hr1 + hr3, by linear_combination -hr2 + hr0 - hr1, hr3⟩
  have hm00 : κ' 0 0 = 0 := by
    by_contra hu
    have hr0 : r0 = 0 := cancel_right (by
      cl_eval (hcl 3 ![0, 0, 0, 1, 0, 1, 0, -1, 0, 0, 0]) [hf0, hm10, hk01, hk11, hk00, hk10] (1 / 8)) hu
    have hr3 : r3 = 0 := cancel_right (by
      cl_eval (hcl 3 ![0, -1, 0, 0, 0, -1, 0, 0, -1, 1, 0]) [hf0, hm10, hk01, hk11, hk00, hk10] (1 / 4)) hu
    have hr1 : r1 - r3 = 0 := cancel_right (by
      cl_eval (hcl 3 ![0, 0, 1, 0, 0, 0, 1, -1, 0, 0, 0]) [hf0, hm10, hk01, hk11, hk00, hk10] (1 / 4)) hu
    have hr2 : 2 * r2 + r3 = 0 := cancel_right (by
      cl_eval (hcl 3 ![0, -1, 0, 0, 0, 1, 0, 0, -1, 1, 0]) [hf0, hm10, hk01, hk11, hk00, hk10] (-1 / 4)) hu
    exact hL ⟨hr0, by linear_combination hr1 + hr3, by linear_combination (1 / 2 : K) * (hr2 - hr3), hr3⟩
  have hm01 : κ' 0 1 = 0 := by
    by_contra hu
    have hr0 : r0 = 0 := cancel_right (by
      cl_eval (hcl 2 ![0, 0, 0, -1, -1, -1, 0, 0, 1, 0, 0]) [hf0, hm10, hm00, hk01, hk11, hk00, hk10] 1) hu
    have hr3 : r3 = 0 := cancel_right (by
      cl_eval (hcl 2 ![0, 1, 0, 0, 0, 1, 0, 0, -1, 1, 0]) [hf0, hm10, hm00, hk01, hk11, hk00, hk10] (1 / 4)) hu
    have hr1 : r1 - r3 = 0 := cancel_right (by
      cl_eval (hcl 2 ![0, 0, 1, 0, 0, 0, 1, 1, -1, 0, 0]) [hf0, hm10, hm00, hk01, hk11, hk00, hk10] (1 / 2)) hu
    have hr1' : r1 = 0 := by linear_combination hr1 + hr3
    have hr2ne : r2 ≠ 0 := fun hr2 ↦ hL ⟨hr0, hr1', hr2, hr3⟩
    have hm11 : κ' 1 1 = 0 := by
      have h1 : (r2 + r3) * κ' 1 1 = 0 := by
        cl_eval (hcl 2 ![0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0]) [hf0, hm10, hm00, hk01, hk11, hk00, hk10] (1 / 4)
      rw [hr3, add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hr2ne
    have hr2 : r2 + r3 = 0 := cancel_right (by
      cl_eval (hcl 2 ![0, 0, 1, 0, 0, 1, 0, 0, 0, 0, -1]) [hf0, hm10, hm00, hm11, hk01, hk11, hk00, hk10] 1) hu
    exact hr2ne (by linear_combination hr2 - hr3)
  have hm11 : κ' 1 1 = 0 := by
    by_contra hu
    have hr0 : r0 = 0 := cancel_right (by
      cl_eval (hcl 2 ![0, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0]) [hf0, hm10, hm00, hm01, hk01, hk11, hk00, hk10] 1) hu
    have hr3 : r3 = 0 := cancel_right (by
      cl_eval (hcl 3 ![0, 0, 1, 0, -1, 0, 0, -1, 0, 0, 0]) [hf0, hm10, hm00, hm01, hk01, hk11, hk00, hk10] (1 / 2)) hu
    have hr2 : r2 = 0 := cancel_right (by
      cl_eval (hcl 2 ![0, 1, 0, 0, 0, -1, 0, 1, 0, 0, 1]) [hf0, hm10, hm00, hm01, hk01, hk11, hk00, hk10] (1 / 2)) hu
    have hr1 : r1 - r3 = 0 := cancel_right (by
      cl_eval (hcl 2 ![0, 0, 1, 0, 0, 0, -1, 1, 0, 0, 0]) [hf0, hm10, hm00, hm01, hk01, hk11, hk00, hk10] (-1 / 8)) hu
    exact hL ⟨hr0, by linear_combination hr1 + hr3, hr2, hr3⟩
  have hf2 : e' 2 = 0 := by
    by_contra hu
    have hr3 : r3 = 0 := cancel_right (by
      cl_eval (hcl 2 ![0, 0, 0, 1, 1, 0, -1, 0, 0, 1, 0]) [hf0, hm10, hm00, hm01, hm11, hk01, hk11, hk00, hk10] 1) hu
    have hr0 : r0 = 0 := cancel_right (by
      cl_eval (hcl 1 ![0, 0, 0, 0, 1, -1, 0, 1, 1, 0, 0]) [hf0, hm10, hm00, hm01, hm11, hk01, hk11, hk00, hk10] (1 / 2)) hu
    have hr2 : r2 = 0 := cancel_right (by
      cl_eval (hcl 3 ![0, 1, 0, 0, 0, -1, 0, 1, 0, 0, 1]) [hf0, hm10, hm00, hm01, hm11, hk01, hk11, hk00, hk10] (-1 / 4)) hu
    have hr1 : r1 = 0 := cancel_right (by
      cl_eval (hcl 3 ![0, 1, 0, 0, 1, 1, 0, 0, 0, -1, 0]) [hf0, hm10, hm00, hm01, hm11, hk01, hk11, hk00, hk10] (-1 / 4)) hu
    exact hL ⟨hr0, hr1, hr2, hr3⟩
  have hf1 : e' 1 = 0 := by
    cl_eval (hcl 1 ![0, 1, 0, 0, 0, 1, 0, 0, 0, -1, 0]) [hf0, hm10, hm00, hm01, hm11, hf2] (1 / 4)
  exact upper_eq_zero hf0 hf1 hf2 hm00 hm01 hm10 hm11

/-- Class `16 | 1456`: `l = ![0, 1, 1, -1]`, `l' = ![0, 1, 0, 0]`. -/
private theorem classRep_16x1456 [CharZero K] :
    ClassRep (K := K) ![0, 1, 1, -1] ![0, 1, 0, 0] := by
  intro e e' κ κ' h
  by_cases hL : κ 0 0 + e 1 = 0 ∧ κ 0 1 - e 1 = 0 ∧ κ 1 0 = 0 ∧ κ 1 1 - κ 1 0 = 0
  · exact Or.inr (caseL_16 hL.1 hL.2.1 hL.2.2.1 hL.2.2.2)
  left
  have hcl := crossCl_eq_zero_of_pairCons h
  set r0 : K := κ 0 0 + e 1
  set r1 : K := κ 0 1 - e 1
  set r2 : K := κ 1 0
  set r3 : K := κ 1 1 - κ 1 0
  have hk00 : κ 0 0 = r0 - e 1 := by ring
  have hk01 : κ 0 1 = r1 + e 1 := by ring
  have hk10 : κ 1 0 = r2 := rfl
  have hk11 : κ 1 1 = r3 + r2 := by ring
  have hm01 : κ' 0 1 = 0 := by
    by_contra hu
    have hr2 : r2 = 0 := cancel_right (by
      cl_eval (hcl 2 ![0, 0, -1, 1, 0, 1, 0, 0, 0, 0, -1]) [hk00, hk01, hk10, hk11] 1) hu
    have hr02 : r0 + r2 = 0 := cancel_right (by
      cl_eval (hcl 2 ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1]) [hk00, hk01, hk10, hk11] 1) hu
    have hr123 : r1 + r2 + r3 = 0 := cancel_right (by
      cl_eval (hcl 2 ![0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0]) [hk00, hk01, hk10, hk11] 1) hu
    have hr23 : r2 + r3 = 0 := cancel_right (by
      cl_eval (hcl 3 ![0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0]) [hk00, hk01, hk10, hk11] (-1 / 2)) hu
    exact hL ⟨by linear_combination hr02 - hr2, by linear_combination hr123 - hr23,
      hr2, by linear_combination hr23 - hr2⟩
  have hm11 : κ' 1 1 = 0 := by
    by_contra hu
    have hr2 : r2 = 0 := cancel_right (by
      cl_eval (hcl 2 ![0, 0, 1, 0, 0, -1, 1, 0, -1, 0, 0]) [hm01, hk00, hk01, hk10, hk11] 1) hu
    have hr23 : r2 + r3 = 0 := cancel_right (by
      cl_eval (hcl 2 ![0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0]) [hm01, hk00, hk01, hk10, hk11] 1) hu
    have hr01 : r0 + r1 = 0 := cancel_right (by
      cl_eval (hcl 2 ![0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0]) [hm01, hk00, hk01, hk10, hk11] 1) hu
    have hr123 : r1 + r2 + r3 = 0 := cancel_right (by
      cl_eval (hcl 2 ![0, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0]) [hm01, hk00, hk01, hk10, hk11] 1) hu
    exact hL ⟨by linear_combination hr01 - hr123 + hr23, by linear_combination hr123 - hr23,
      hr2, by linear_combination hr23 - hr2⟩
  have hf0 : e' 0 = 0 := by
    cl_eval (hcl 2 ![0, 0, 0, 1, 0, 0, 0, -1, 0, -1, -1]) [hm01, hm11] (1 / 8)
  have hm00 : κ' 0 0 = 0 := by
    by_contra hu
    have hr2 : r2 = 0 := cancel_right (by
      cl_eval (hcl 3 ![0, 0, 0, 1, 0, 0, 0, -1, -1, 0, 0]) [hm01, hm11, hf0, hk00, hk01, hk10, hk11] (1 / 4)) hu
    have hr02 : r0 + r2 = 0 := cancel_right (by
      cl_eval (hcl 3 ![0, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1]) [hm01, hm11, hf0, hk00, hk01, hk10, hk11] 1) hu
    have hr01 : r0 + r1 = 0 := cancel_right (by
      cl_eval (hcl 1 ![0, -1, 0, 0, 0, 0, -1, -1, 1, 0, 0]) [hm01, hm11, hf0, hk00, hk01, hk10, hk11] 1) hu
    have hr23 : r2 + r3 = 0 := cancel_right (by
      cl_eval (hcl 2 ![0, 0, 0, -1, 0, -1, -1, 0, 0, -1, 0]) [hm01, hm11, hf0, hk00, hk01, hk10, hk11] (1 / 4)) hu
    exact hL ⟨by linear_combination hr02 - hr2, by linear_combination hr01 - hr02 + hr2,
      hr2, by linear_combination hr23 - hr2⟩
  have hm10 : κ' 1 0 = 0 := by
    by_contra hu
    have hr2 : r2 = 0 := cancel_right (by
      cl_eval (hcl 3 ![0, 0, 1, 0, 0, -1, 0, 1, 0, 1, 0]) [hm01, hm11, hf0, hm00, hk00, hk01, hk10, hk11] 1) hu
    have hr23 : r2 + r3 = 0 := cancel_right (by
      cl_eval (hcl 3 ![0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0]) [hm01, hm11, hf0, hm00, hk00, hk01, hk10, hk11] 1) hu
    have hr01 : r0 + r1 = 0 := cancel_right (by
      cl_eval (hcl 3 ![0, 1, 0, 0, 0, 0, 0, -1, -1, 0, -1]) [hm01, hm11, hf0, hm00, hk00, hk01, hk10, hk11] 1) hu
    have hr123 : r1 + r2 + r3 = 0 := cancel_right (by
      cl_eval (hcl 3 ![0, 0, 0, -1, -1, 0, 1, 0, 0, -1, 0]) [hm01, hm11, hf0, hm00, hk00, hk01, hk10, hk11] 1) hu
    exact hL ⟨by linear_combination hr01 - hr123 + hr23, by linear_combination hr123 - hr23,
      hr2, by linear_combination hr23 - hr2⟩
  have hf1 : e' 1 = 0 := by
    cl_eval (hcl 2 ![0, 0, 0, 0, 0, -1, 0, 1, -1, 1, 0]) [hm01, hm11, hf0, hm00, hm10] (1 / 4)
  have hf2 : e' 2 = 0 := by
    by_contra hu
    have hr2 : r2 = 0 := cancel_right (by
      cl_eval (hcl 1 ![0, -1, 0, 0, -1, 0, -1, 0, 1, 0, 0]) [hm01, hm11, hf0, hm00, hm10, hf1, hk00, hk01, hk10, hk11] (1 / 2)) hu
    have hr01 : r0 + r1 = 0 := cancel_right (by
      cl_eval (hcl 2 ![0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 1]) [hm01, hm11, hf0, hm00, hm10, hf1, hk00, hk01, hk10, hk11] (1 / 4)) hu
    have hr23 : r2 + r3 = 0 := cancel_right (by
      cl_eval (hcl 1 ![0, 0, 0, 1, 0, 0, 0, -1, 0, 1, 0]) [hm01, hm11, hf0, hm00, hm10, hf1, hk00, hk01, hk10, hk11] (1 / 2)) hu
    have hr02 : r0 + r2 = 0 := cancel_right (by
      cl_eval (hcl 1 ![0, 0, 0, 0, 1, 0, -1, 0, 1, 0, 0]) [hm01, hm11, hf0, hm00, hm10, hf1, hk00, hk01, hk10, hk11] (1 / 2)) hu
    exact hL ⟨by linear_combination hr02 - hr2, by linear_combination hr01 - hr02 + hr2,
      hr2, by linear_combination hr23 - hr2⟩
  exact upper_eq_zero hf0 hf1 hf2 hm00 hm01 hm10 hm11

/-- Class `1234 | 1234`: `l = ![0, 0, 0, 1]`, `l' = ![0, 0, 0, 1]`. -/
private theorem classRep_1234x1234 [CharZero K] :
    ClassRep (K := K) ![0, 0, 0, 1] ![0, 0, 0, 1] := by
  intro e e' κ κ' h
  by_cases hL : κ 0 0 = 0 ∧ κ 1 0 = 0
  · exact Or.inr (caseL_1234 hL.1 hL.2)
  left
  have hcl := crossCl_eq_zero_of_pairCons h
  set r0 : K := κ 0 0
  set r1 : K := κ 1 0
  have hk00 : κ 0 0 = r0 := rfl
  have hk10 : κ 1 0 = r1 := rfl
  have hf2 : e' 2 = 0 := by
    by_contra hu
    have hr0 : r0 = 0 := cancel_pow_right (n := 3) (by
      cl_eval (hcl 3 ![0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0]) [hk00, hk10] 1) hu
    have h2 : r1 ^ 2 * (r0 + r1) * e' 2 = 0 := by
      cl_eval (hcl 3 ![0, 0, 0, 1, 0, 1, 0, -1, 0, 0, -1]) [hk00, hk10] 1
    have hr1 : r1 = 0 := by
      have := cancel_right h2 hu
      rw [hr0, zero_add] at this
      exact eq_zero_of_pow_eq_zero (show r1 ^ 3 = 0 by linear_combination this)
    exact hL ⟨hr0, hr1⟩
  have hm10 : κ' 1 0 = 0 := by
    by_contra hu
    have hr1 : r1 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 3 ![0, 0, 0, 1, 0, 0, -1, 0, 0, -1, 0]) [hf2, hk00, hk10] 1) hu
    have hd1 : 4 * κ 0 1 * r0 * κ' 1 0 = 0 := by
      cl_eval (hcl 3 ![0, -1, 0, 0, 0, 1, 0, 1, 0, -1, 0]) [hf2, hk00, hk10] 1
    have hd2 : 2 * r0 * (2 * κ 0 1 + r0) * κ' 1 0 = 0 := by
      cl_eval (hcl 3 ![0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1]) [hf2, hk00, hk10] 1
    have hr0 : r0 = 0 := cancel_pow_right (n := 2) (by linear_combination (1 / 2 : K) * (hd2 - hd1)) hu
    exact hL ⟨hr0, hr1⟩
  have hm11 : κ' 1 1 = 0 := by
    by_contra hu
    have hr1 : r1 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 3 ![0, 0, 0, 1, 0, 0, 1, 0, 0, -1, 0]) [hf2, hm10, hk00, hk10] (1 / 2)) hu
    have hr01 : r0 + r1 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 1 ![0, 0, 0, 0, -1, 1, 0, 0, -1, 0, 1]) [hf2, hm10, hk00, hk10] 1) hu
    exact hL ⟨by linear_combination hr01 - hr1, hr1⟩
  have hf0 : e' 0 = 0 := by
    by_contra hu
    have hr0 : r0 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 3 ![0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0]) [hf2, hm10, hm11, hk00, hk10] 1) hu
    have hr1 : r1 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 1 ![0, 0, 1, 0, 0, 0, -1, 1, 0, 1, 0]) [hf2, hm10, hm11, hk00, hk10] 1) hu
    exact hL ⟨hr0, hr1⟩
  have hm00 : κ' 0 0 = 0 := by
    by_contra hu
    have hr1 : r1 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 3 ![0, 0, 1, 0, 0, 0, -1, 1, 0, 1, 0]) [hf2, hm10, hm11, hf0, hk00, hk10] 1) hu
    have hr0 : r0 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 3 ![0, -1, 0, 0, 0, 0, 0, -1, 1, -1, 0]) [hf2, hm10, hm11, hf0, hk00, hk10] 1) hu
    exact hL ⟨hr0, hr1⟩
  have hm01 : κ' 0 1 = 0 := by
    by_contra hu
    have hr0 : r0 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 2 ![0, 1, 0, 0, 0, 0, -1, 0, 0, 1, 0]) [hf2, hm10, hm11, hf0, hm00, hk00, hk10] 1) hu
    have hr1 : r1 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 2 ![0, 0, 0, 1, 0, 0, -1, 0, 0, 1, 0]) [hf2, hm10, hm11, hf0, hm00, hk00, hk10] 1) hu
    exact hL ⟨hr0, hr1⟩
  have hf1 : e' 1 = 0 := by
    by_contra hu
    have hr01 : r0 + r1 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 1 ![0, 0, 0, 0, 1, 0, -1, 0, 0, 1, 0]) [hf2, hm10, hm11, hf0, hm00, hm01, hk00, hk10] 1) hu
    have hd1 : κ 1 1 * r1 * e' 1 = 0 := by
      cl_eval (hcl 1 ![0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0]) [hf2, hm10, hm11, hf0, hm00, hm01, hk00, hk10] 1
    have hd2 : 2 * r1 * (κ 1 1 + r1) * e' 1 = 0 := by
      cl_eval (hcl 1 ![0, 0, 0, 1, 0, 0, 1, -1, 0, 0, -1]) [hf2, hm10, hm11, hf0, hm00, hm01, hk00, hk10] 1
    have hr1 : r1 = 0 := cancel_pow_right (n := 2) (by linear_combination (1 / 2 : K) * (hd2 - 2 * hd1)) hu
    exact hL ⟨by linear_combination hr01 - hr1, hr1⟩
  exact upper_eq_zero hf0 hf1 hf2 hm00 hm01 hm10 hm11

/-- Class `1236 | 1236`: `l = ![0, 0, 1, -1]`, `l' = ![0, 0, 1, -1]`. -/
private theorem classRep_1236x1236 [CharZero K] :
    ClassRep (K := K) ![0, 0, 1, -1] ![0, 0, 1, -1] := by
  intro e e' κ κ' h
  by_cases hL : κ 0 0 + κ 0 1 = 0 ∧ κ 1 0 + κ 1 1 = 0
  · exact Or.inr (caseL_1236 hL.1 hL.2)
  left
  have hcl := crossCl_eq_zero_of_pairCons h
  set r0 : K := κ 0 0 + κ 0 1
  set r1 : K := κ 1 0 + κ 1 1
  have hk00 : κ 0 0 = r0 - κ 0 1 := by ring
  have hk10 : κ 1 0 = r1 - κ 1 1 := by ring
  have hf2 : e' 2 = 0 := by
    by_contra hu
    have hr01 : r0 + r1 = 0 := cancel_pow_right (n := 3) (by
      cl_eval (hcl 1 ![0, 0, 0, 0, -1, 0, 1, 0, 1, 1, 0]) [hk00, hk10] (-1)) hu
    have h1 : r0 * r1 ^ 2 * e' 2 = 0 := by
      cl_eval (hcl 1 ![0, 0, 1, 0, 0, 0, 1, 0, -1, -1, 0]) [hk00, hk10] 1
    have hr1 : r1 = 0 := by
      have := cancel_right h1 hu
      have hr0eq : r0 = -r1 := by linear_combination hr01
      rw [hr0eq] at this
      exact eq_zero_of_pow_eq_zero (show r1 ^ 3 = 0 by linear_combination -this)
    exact hL ⟨by linear_combination hr01 - hr1, hr1⟩
  have hm10 : κ' 1 0 = 0 := by
    by_contra hu
    have hr1 : r1 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 2 ![0, 0, 1, 0, 0, 0, 0, 1, -1, 0, 1]) [hf2, hk00, hk10] 1) hu
    have hr01 : r0 + r1 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 1 ![0, 0, 0, 1, 0, -1, -1, 0, 1, 0, 0]) [hf2, hk00, hk10] (1 / 8)) hu
    exact hL ⟨by linear_combination hr01 - hr1, hr1⟩
  have hm11 : κ' 1 1 = 0 := by
    by_contra hu
    have hr1 : r1 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 3 ![0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0]) [hf2, hm10, hk00, hk10] 1) hu
    have hd1 : 4 * (r0 + r1) * (e 1 - κ 0 1 - κ 1 1) * κ' 1 1 = 0 := by
      cl_eval (hcl 3 ![0, 0, 0, 0, 1, 0, 1, -1, 0, 0, -1]) [hf2, hm10, hk00, hk10] 1
    have hd2 : 2 * (r0 + r1) * (2 * e 1 - 2 * κ 0 1 - 2 * κ 1 1 + r0 + r1) * κ' 1 1 = 0 := by
      cl_eval (hcl 3 ![0, 0, 0, 0, -1, -1, 0, 1, 0, 0, 1]) [hf2, hm10, hk00, hk10] 1
    have hr01 : r0 + r1 = 0 := cancel_pow_right (n := 2) (by linear_combination (1 / 2 : K) * (hd2 - hd1)) hu
    exact hL ⟨by linear_combination hr01 - hr1, hr1⟩
  have hf0 : e' 0 = 0 := by
    by_contra hu
    have hr0 : r0 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 3 ![0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0]) [hf2, hm10, hm11, hk00, hk10] 1) hu
    have hr1 : r1 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 1 ![0, 0, -1, 0, 0, -1, -1, 0, 1, 0, 0]) [hf2, hm10, hm11, hk00, hk10] (1 / 4)) hu
    exact hL ⟨hr0, hr1⟩
  have hf1 : e' 1 = 0 := by
    by_contra hu
    have hr0 : r0 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 2 ![0, -1, 0, 0, 0, 1, 0, 1, 0, -1, 0]) [hf2, hm10, hm11, hf0, hk00, hk10] (1 / 2)) hu
    have hd1 : -r1 * (e 2 + κ 1 1) * e' 1 = 0 := by
      cl_eval (hcl 2 ![0, 0, 1, 0, 0, 0, -1, 0, 0, -1, -1]) [hf2, hm10, hm11, hf0, hk00, hk10] 1
    have hd2 : -r1 * (-e 2 - κ 1 1 + 2 * r1) * e' 1 = 0 := by
      cl_eval (hcl 2 ![0, 0, -1, 0, 0, 1, 0, 1, -1, 0, 0]) [hf2, hm10, hm11, hf0, hk00, hk10] 1
    have hr1 : r1 = 0 := cancel_pow_right (n := 2) (by linear_combination (-1 / 2 : K) * (hd1 + hd2)) hu
    exact hL ⟨hr0, hr1⟩
  have hm00 : κ' 0 0 = 0 := by
    by_contra hu
    have hr0 : r0 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 1 ![0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0]) [hf2, hm10, hm11, hf0, hf1, hk00, hk10] 1) hu
    have hr1 : r1 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 1 ![0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0]) [hf2, hm10, hm11, hf0, hf1, hk00, hk10] 1) hu
    exact hL ⟨hr0, hr1⟩
  have hm01 : κ' 0 1 = 0 := by
    by_contra hu
    have hr0 : r0 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 1 ![0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0]) [hf2, hm10, hm11, hf0, hf1, hm00, hk00, hk10] 1) hu
    have hr1 : r1 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 1 ![0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0]) [hf2, hm10, hm11, hf0, hf1, hm00, hk00, hk10] 1) hu
    exact hL ⟨hr0, hr1⟩
  exact upper_eq_zero hf0 hf1 hf2 hm00 hm01 hm10 hm11

/-- Class `34 | 1234`: `l = ![1, -1, 0, 1]`, `l' = ![0, 0, 0, 1]`. -/
private theorem classRep_34x1234 [CharZero K] :
    ClassRep (K := K) ![1, -1, 0, 1] ![0, 0, 0, 1] := by
  intro e e' κ κ' h
  by_cases hL : κ 1 0 + κ 0 0 = 0 ∧ κ 1 1 + κ 0 1 = 0 ∧ κ 0 0 + e 2 = 0 ∧ κ 0 1 = 0
  · exact Or.inr (caseL_34 hL.1 hL.2.1 hL.2.2.1 hL.2.2.2)
  left
  have hcl := crossCl_eq_zero_of_pairCons h
  set r0 : K := κ 1 0 + κ 0 0
  set r1 : K := κ 1 1 + κ 0 1
  set r2 : K := κ 0 0 + e 2
  set r3 : K := κ 0 1
  have hk01 : κ 0 1 = r3 := rfl
  have hk11 : κ 1 1 = r1 - r3 := by ring
  have hk00 : κ 0 0 = r2 - e 2 := by ring
  have hk10 : κ 1 0 = r0 - r2 + e 2 := by ring
  have hf2 : e' 2 = 0 := by
    by_contra hu
    have hr23 : r2 + r3 = 0 := cancel_pow_right (n := 3) (by
      cl_eval (hcl 3 ![0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1]) [hk01, hk11, hk00, hk10] (-1)) hu
    have hp1 : r3 * (2 * r2 + r3) ^ 2 = 0 := cancel_right (by
      cl_eval (hcl 3 ![0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 1]) [hk01, hk11, hk00, hk10] (-1)) hu
    have hr3 : r3 = 0 := by
      have hr2eq : r2 = -r3 := by linear_combination hr23
      rw [hr2eq] at hp1
      exact eq_zero_of_pow_eq_zero (show r3 ^ 3 = 0 by linear_combination hp1)
    have hr2 : r2 = 0 := by linear_combination hr23 - hr3
    have hp2 : r0 ^ 2 * (r0 - r1 - r2 + r3) = 0 := cancel_right (by
      cl_eval (hcl 3 ![0, -1, 0, -1, 0, -1, 1, 0, 0, 0, 0]) [hk01, hk11, hk00, hk10] 1) hu
    have hp4 : (r1 - r3) ^ 2 * (2 * r0 + 2 * r1 - r2 - r3) = 0 := cancel_right (by
      cl_eval (hcl 3 ![0, 0, -1, 1, 0, 0, 0, 1, 1, 0, 0]) [hk01, hk11, hk00, hk10] (1 / 8)) hu
    rw [hr2, hr3] at hp2 hp4
    rcases mul_eq_zero.mp hp4 with h1 | h1
    · have hr1 : r1 = 0 := by
        have := eq_zero_of_pow_eq_zero h1; linear_combination this
      rw [hr1] at hp2
      have hr0 : r0 = 0 := eq_zero_of_pow_eq_zero (show r0 ^ 3 = 0 by linear_combination hp2)
      exact hL ⟨hr0, hr1, hr2, hr3⟩
    · have hr1eq : r1 = -r0 := by linear_combination (1 / 2 : K) * h1
      rw [hr1eq] at hp2
      have hr0 : r0 = 0 := eq_zero_of_pow_eq_zero (show r0 ^ 3 = 0 by linear_combination (1 / 2 : K) * hp2)
      exact hL ⟨hr0, by linear_combination hr1eq - hr0, hr2, hr3⟩
  have hm00 : κ' 0 0 = 0 := by
    by_contra hu
    have hr3 : r3 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 3 ![0, 1, 0, -1, 0, 0, 0, -1, 0, 0, 0]) [hf2, hk01, hk11, hk00, hk10] 1) hu
    have hr13 : r1 - r3 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 3 ![0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0]) [hf2, hk01, hk11, hk00, hk10] 1) hu
    have hr23 : r2 - r3 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 3 ![0, 1, 0, -1, 0, 1, 0, -1, 0, 0, 0]) [hf2, hk01, hk11, hk00, hk10] 1) hu
    have hr1 : r1 = 0 := by linear_combination hr13 + hr3
    have hr2 : r2 = 0 := by linear_combination hr23 + hr3
    have hp4 : r0 * (r0 - r1 - r2 + r3) = 0 := cancel_right (by
      cl_eval (hcl 3 ![0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 1]) [hf2, hk01, hk11, hk00, hk10] (1 / 2)) hu
    rw [hr1, hr2, hr3] at hp4
    have hr0 : r0 = 0 := eq_zero_of_pow_eq_zero (show r0 ^ 2 = 0 by linear_combination hp4)
    exact hL ⟨hr0, hr1, hr2, hr3⟩
  have hm10 : κ' 1 0 = 0 := by
    by_contra hu
    have hr0 : r0 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 3 ![0, 0, 0, 0, -1, 1, -1, 0, 0, 0, -1]) [hf2, hm00, hk01, hk11, hk00, hk10] 1) hu
    have hr3 : r3 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 3 ![0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0]) [hf2, hm00, hk01, hk11, hk00, hk10] (-1)) hu
    have hp3 : (r1 - r3) * (r1 + r3) = 0 := cancel_right (by
      cl_eval (hcl 3 ![0, -1, 0, 1, 0, 0, 1, 0, 0, 1, 0]) [hf2, hm00, hk01, hk11, hk00, hk10] (1 / 16)) hu
    have hr23 : r2 - r3 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 3 ![0, -1, 0, 0, 0, -1, 0, 1, 0, 0, -1]) [hf2, hm00, hk01, hk11, hk00, hk10] 1) hu
    rw [hr3] at hp3
    have hr1 : r1 = 0 := eq_zero_of_pow_eq_zero (show r1 ^ 2 = 0 by linear_combination hp3)
    exact hL ⟨hr0, hr1, by linear_combination hr23 + hr3, hr3⟩
  have hf0 : e' 0 = 0 := by
    by_contra hu
    have hp1 : r2 * r3 = 0 := cancel_right (by
      cl_eval (hcl 1 ![0, 1, 0, 0, 0, 0, 0, -1, 0, -1, 0]) [hf2, hm00, hm10, hk01, hk11, hk00, hk10] 1) hu
    have hr0 : r0 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 3 ![0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0]) [hf2, hm00, hm10, hk01, hk11, hk00, hk10] (-1)) hu
    have hr23 : r2 + r3 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 1 ![0, 0, 1, -1, -1, 0, 0, 0, 0, 0, 1]) [hf2, hm00, hm10, hk01, hk11, hk00, hk10] (1 / 2)) hu
    have hr3 : r3 = 0 := by
      have hr2eq : r2 = -r3 := by linear_combination hr23
      rw [hr2eq] at hp1
      exact eq_zero_of_pow_eq_zero (show r3 ^ 2 = 0 by linear_combination -hp1)
    have hr2 : r2 = 0 := by linear_combination hr23 - hr3
    have hp4 : r1 * (r0 + r1 - r2 - r3) = 0 := cancel_right (by
      cl_eval (hcl 2 ![0, 0, 1, 1, 0, 0, 0, 0, 0, -1, 0]) [hf2, hm00, hm10, hk01, hk11, hk00, hk10] 1) hu
    rw [hr0, hr2, hr3] at hp4
    have hr1 : r1 = 0 := eq_zero_of_pow_eq_zero (show r1 ^ 2 = 0 by linear_combination hp4)
    exact hL ⟨hr0, hr1, hr2, hr3⟩
  have hm01 : κ' 0 1 = 0 := by
    by_contra hu
    have hr0 : r0 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 2 ![0, 1, 0, 1, 0, 0, -1, 0, -1, 0, 0]) [hf2, hm00, hm10, hf0, hk01, hk11, hk00, hk10] 1) hu
    have hp2 : r2 * (r2 + r3) = 0 := cancel_right (by
      cl_eval (hcl 2 ![0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0]) [hf2, hm00, hm10, hf0, hk01, hk11, hk00, hk10] 1) hu
    have hp3 : r3 * (r1 - r3) = 0 := cancel_right (by
      cl_eval (hcl 2 ![0, -1, 0, 1, 0, -1, 0, 0, 0, -1, 0]) [hf2, hm00, hm10, hf0, hk01, hk11, hk00, hk10] (1 / 4)) hu
    have hp4 : r1 * (2 * r0 + r1 - 2 * r2 - r3) = 0 := cancel_right (by
      cl_eval (hcl 2 ![0, 0, 1, 1, 0, 1, 0, 0, 0, -1, 0]) [hf2, hm00, hm10, hf0, hk01, hk11, hk00, hk10] 1) hu
    have hp5 : r1 * (2 * r0 + r1 + 2 * r2 + r3) = 0 := cancel_right (by
      cl_eval (hcl 2 ![0, -1, 0, 0, 1, 1, 0, 0, 0, -1, 0]) [hf2, hm00, hm10, hf0, hk01, hk11, hk00, hk10] 1) hu
    rw [hr0] at hp4 hp5
    have hr1 : r1 = 0 := eq_zero_of_pow_eq_zero (show r1 ^ 2 = 0 by linear_combination (1 / 2 : K) * (hp4 + hp5))
    rw [hr1] at hp3
    have hr3 : r3 = 0 := eq_zero_of_pow_eq_zero (show r3 ^ 2 = 0 by linear_combination -hp3)
    rw [hr3] at hp2
    have hr2 : r2 = 0 := eq_zero_of_pow_eq_zero (show r2 ^ 2 = 0 by linear_combination hp2)
    exact hL ⟨hr0, hr1, hr2, hr3⟩
  have hm11 : κ' 1 1 = 0 := by
    by_contra hu
    have hr0 : r0 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 2 ![0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0]) [hf2, hm00, hm10, hf0, hm01, hk01, hk11, hk00, hk10] 1) hu
    have hp2 : r3 * (r2 + r3) = 0 := cancel_right (by
      cl_eval (hcl 1 ![0, -1, 1, 0, 0, 0, -1, 0, 0, 0, -1]) [hf2, hm00, hm10, hf0, hm01, hk01, hk11, hk00, hk10] (1 / 36)) hu
    have hp3 : (r0 + r1) * (r1 - r3) = 0 := cancel_right (by
      cl_eval (hcl 1 ![0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1]) [hf2, hm00, hm10, hf0, hm01, hk01, hk11, hk00, hk10] (1 / 4)) hu
    have hp4 : (r0 - r2) * (r2 - r3) = 0 := cancel_right (by
      cl_eval (hcl 1 ![0, 0, 1, 0, 0, 0, 0, -1, 1, -1, 0]) [hf2, hm00, hm10, hf0, hm01, hk01, hk11, hk00, hk10] (1 / 4)) hu
    rw [hr0] at hp3 hp4
    have hr23 : r2 = 0 ∧ r3 = 0 := by
      rcases mul_eq_zero.mp hp2 with hr3 | hr23'
      · rw [hr3] at hp4
        exact ⟨eq_zero_of_pow_eq_zero (show r2 ^ 2 = 0 by linear_combination -hp4), hr3⟩
      · have hr2eq : r2 = -r3 := by linear_combination hr23'
        rw [hr2eq] at hp4
        have hr3 : r3 = 0 := eq_zero_of_pow_eq_zero (show r3 ^ 2 = 0 by linear_combination (-1 / 2 : K) * hp4)
        exact ⟨by linear_combination hr2eq - hr3, hr3⟩
    rw [hr23.2] at hp3
    have hr1 : r1 = 0 := eq_zero_of_pow_eq_zero (show r1 ^ 2 = 0 by linear_combination hp3)
    exact hL ⟨hr0, hr1, hr23.1, hr23.2⟩
  have hf1 : e' 1 = 0 := by
    by_contra hu
    have hr3 : r3 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 1 ![0, 1, 0, 1, 0, 0, 0, -1, 0, 0, 0]) [hf2, hm00, hm10, hf0, hm01, hm11, hk01, hk11, hk00, hk10] 1) hu
    have hr0 : r0 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 1 ![0, 0, 0, 0, 1, 0, -1, 0, 0, 1, 0]) [hf2, hm00, hm10, hf0, hm01, hm11, hk01, hk11, hk00, hk10] 1) hu
    have hp3 : r1 * (2 * r1 - r3) = 0 := cancel_right (by
      cl_eval (hcl 2 ![0, 0, 1, 0, -1, 0, 0, 1, 0, 0, 0]) [hf2, hm00, hm10, hf0, hm01, hm11, hk01, hk11, hk00, hk10] (-1)) hu
    have hr23 : r2 + r3 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 1 ![0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0]) [hf2, hm00, hm10, hf0, hm01, hm11, hk01, hk11, hk00, hk10] 1) hu
    rw [hr3] at hp3
    have hr1 : r1 = 0 := eq_zero_of_pow_eq_zero (show r1 ^ 2 = 0 by linear_combination (1 / 2 : K) * hp3)
    exact hL ⟨hr0, hr1, by linear_combination hr23 - hr3, hr3⟩
  exact upper_eq_zero hf0 hf1 hf2 hm00 hm01 hm10 hm11

/-- Class `34 | 34`: `l = ![1, -1, 0, 1]`, `l' = ![1, -1, 0, 1]`. -/
private theorem classRep_34x34 [CharZero K] :
    ClassRep (K := K) ![1, -1, 0, 1] ![1, -1, 0, 1] := by
  intro e e' κ κ' h
  rcases class34x34_allPairs_or_L h with hAll | hL
  swap
  · exact Or.inr hL
  by_cases hL' : κ 1 0 + κ 0 0 = 0 ∧ κ 1 1 + κ 0 1 = 0 ∧ κ 0 0 + e 2 = 0 ∧ κ 0 1 = 0
  · exact Or.inr (caseL_34 hL'.1 hL'.2.1 hL'.2.2.1 hL'.2.2.2)
  left
  have hcl := crossCl_eq_zero_of_allPairs hAll
  set r0 : K := κ 1 0 + κ 0 0
  set r1 : K := κ 1 1 + κ 0 1
  set r2 : K := κ 0 0 + e 2
  set r3 : K := κ 0 1
  have hk01 : κ 0 1 = r3 := rfl
  have hk11 : κ 1 1 = r1 - r3 := by ring
  have hk00 : κ 0 0 = r2 - e 2 := by ring
  have hk10 : κ 1 0 = r0 - r2 + e 2 := by ring
  have hf0 : e' 0 = 0 := by
    by_contra hu
    have hp1 : r2 * r3 = 0 := cancel_right (by
      cl_eval (hcl 0 2 ![0, 1, 0, 0, 0, 0, 0, -1, 0, 0, -1]) [hk01, hk11, hk00, hk10] 1) hu
    have hp2 : r1 * (2 * r1 - r3) = 0 := cancel_right (by
      cl_eval (hcl 1 2 ![0, 0, 1, 0, -1, 0, 0, 1, 0, 0, 0]) [hk01, hk11, hk00, hk10] (-1)) hu
    have hr23 : r2 + r3 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 0 1 ![0, 0, 1, -1, -1, 0, 0, 0, 0, 0, 1]) [hk01, hk11, hk00, hk10] (1 / 2)) hu
    have hp4 : (r0 + r1) * (r0 + r1 - r2 - r3) = 0 := cancel_right (by
      cl_eval (hcl 0 1 ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, -1]) [hk01, hk11, hk00, hk10] 1) hu
    have hr3 : r3 = 0 := by
      have hr2eq : r2 = -r3 := by linear_combination hr23
      rw [hr2eq] at hp1
      exact eq_zero_of_pow_eq_zero (show r3 ^ 2 = 0 by linear_combination -hp1)
    have hr2 : r2 = 0 := by linear_combination hr23 - hr3
    rw [hr3] at hp2
    have hr1 : r1 = 0 := eq_zero_of_pow_eq_zero (show r1 ^ 2 = 0 by linear_combination (1 / 2 : K) * hp2)
    rw [hr1, hr2, hr3] at hp4
    have hr0 : r0 = 0 := eq_zero_of_pow_eq_zero (show r0 ^ 2 = 0 by linear_combination hp4)
    exact hL' ⟨hr0, hr1, hr2, hr3⟩
  have hf2 : e' 2 = 0 := by
    by_contra hu
    have hp1 : r3 * (2 * r2 + r3) ^ 2 = 0 := cancel_right (by
      cl_eval (hcl 0 3 ![0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 1]) [hf0, hk01, hk11, hk00, hk10] (-1)) hu
    have hp2 : r0 ^ 2 * (r0 - r1 - r2 + r3) = 0 := cancel_right (by
      cl_eval (hcl 0 3 ![0, -1, 0, -1, 0, -1, 1, 0, 0, 0, 0]) [hf0, hk01, hk11, hk00, hk10] 1) hu
    have hr23 : r2 + r3 = 0 := cancel_pow_right (n := 3) (by
      cl_eval (hcl 0 3 ![0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1]) [hf0, hk01, hk11, hk00, hk10] (-1)) hu
    have hp4 : (r1 - r3) ^ 2 * (r1 + r3) = 0 := cancel_right (by
      cl_eval (hcl 1 3 ![0, -1, 0, 1, 0, 0, 1, 0, 0, 1, 0]) [hf0, hk01, hk11, hk00, hk10] (1 / 8)) hu
    have hr3 : r3 = 0 := by
      have hr2eq : r2 = -r3 := by linear_combination hr23
      rw [hr2eq] at hp1
      exact eq_zero_of_pow_eq_zero (show r3 ^ 3 = 0 by linear_combination hp1)
    have hr2 : r2 = 0 := by linear_combination hr23 - hr3
    rw [hr3] at hp4
    have hr1 : r1 = 0 := eq_zero_of_pow_eq_zero (show r1 ^ 3 = 0 by linear_combination hp4)
    rw [hr1, hr2, hr3] at hp2
    have hr0 : r0 = 0 := eq_zero_of_pow_eq_zero (show r0 ^ 3 = 0 by linear_combination hp2)
    exact hL' ⟨hr0, hr1, hr2, hr3⟩
  have hm00 : κ' 0 0 = 0 := by
    by_contra hu
    have hr3 : r3 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 0 3 ![0, 1, 0, -1, 0, 0, 0, -1, 0, 0, 0]) [hf0, hf2, hk01, hk11, hk00, hk10] 1) hu
    have hp2 : r0 * (r3 - 2) = 0 := cancel_right (by
      cl_eval (hcl 0 3 ![0, -1, -1, 0, 0, -1, 0, 0, 0, -1, 0]) [hf0, hf2, hk01, hk11, hk00, hk10] 1) hu
    have hp3 : r1 * (2 * r1 - r3) = 0 := cancel_right (by
      cl_eval (hcl 2 3 ![0, 0, 1, 0, -1, 0, 0, 1, 0, 0, 0]) [hf0, hf2, hk01, hk11, hk00, hk10] 1) hu
    have hr23 : r2 - r3 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 0 3 ![0, 1, 0, -1, 0, 1, 0, -1, 0, 0, 0]) [hf0, hf2, hk01, hk11, hk00, hk10] 1) hu
    rw [hr3] at hp2 hp3
    have hr0 : r0 = 0 := by linear_combination (-1 / 2 : K) * hp2
    have hr1 : r1 = 0 := eq_zero_of_pow_eq_zero (show r1 ^ 2 = 0 by linear_combination (1 / 2 : K) * hp3)
    exact hL' ⟨hr0, hr1, by linear_combination hr23 + hr3, hr3⟩
  have hm01 : κ' 0 1 = 0 := by
    by_contra hu
    have hr0 : r0 = 0 := cancel_right (by
      cl_eval (hcl 1 2 ![0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0]) [hf0, hf2, hm00, hk01, hk11, hk00, hk10] 1) hu
    have hr3 : r3 = 0 := cancel_right (by
      cl_eval (hcl 1 3 ![0, 1, -1, 0, 0, -1, 0, -1, 0, 0, 0]) [hf0, hf2, hm00, hk01, hk11, hk00, hk10] (-1 / 2)) hu
    have hr23 : r2 + r3 = 0 := cancel_right (by
      cl_eval (hcl 0 1 ![0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1]) [hf0, hf2, hm00, hk01, hk11, hk00, hk10] 1) hu
    have hp4 : r1 * (r1 - r3) = 0 := cancel_right (by
      cl_eval (hcl 0 2 ![0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0]) [hf0, hf2, hm00, hk01, hk11, hk00, hk10] 1) hu
    rw [hr3] at hp4
    have hr1 : r1 = 0 := eq_zero_of_pow_eq_zero (show r1 ^ 2 = 0 by linear_combination hp4)
    exact hL' ⟨hr0, hr1, by linear_combination hr23 - hr3, hr3⟩
  have hm10 : κ' 1 0 = 0 := by
    by_contra hu
    have hr0 : r0 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 0 3 ![0, 0, 0, 0, 1, 0, -1, 0, 0, -1, 0]) [hf0, hf2, hm00, hm01, hk01, hk11, hk00, hk10] 1) hu
    have hr3 : r3 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 0 3 ![0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0]) [hf0, hf2, hm00, hm01, hk01, hk11, hk00, hk10] (-1)) hu
    have hp3 : r2 * (r2 + r3) = 0 := cancel_right (by
      cl_eval (hcl 2 3 ![0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0]) [hf0, hf2, hm00, hm01, hk01, hk11, hk00, hk10] 1) hu
    have hp4 : r1 * (r1 - r3) = 0 := cancel_right (by
      cl_eval (hcl 2 3 ![0, 0, 1, 1, 0, -1, 0, 0, 0, -1, 0]) [hf0, hf2, hm00, hm01, hk01, hk11, hk00, hk10] 1) hu
    rw [hr3] at hp3 hp4
    have hr2 : r2 = 0 := eq_zero_of_pow_eq_zero (show r2 ^ 2 = 0 by linear_combination hp3)
    have hr1 : r1 = 0 := eq_zero_of_pow_eq_zero (show r1 ^ 2 = 0 by linear_combination hp4)
    exact hL' ⟨hr0, hr1, hr2, hr3⟩
  have hm11 : κ' 1 1 = 0 := by
    by_contra hu
    have hr3 : r3 = 0 := cancel_right (by
      cl_eval (hcl 0 1 ![0, 0, -1, 0, 0, -1, 0, 1, 0, 1, 0]) [hf0, hf2, hm00, hm01, hm10, hk01, hk11, hk00, hk10] 1) hu
    have hr0 : r0 = 0 := cancel_right (by
      cl_eval (hcl 1 2 ![0, 1, 0, 1, 0, 0, -1, 0, -1, 0, 0]) [hf0, hf2, hm00, hm01, hm10, hk01, hk11, hk00, hk10] 1) hu
    have hr13 : r1 - r3 = 0 := cancel_right (by
      cl_eval (hcl 0 3 ![0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0]) [hf0, hf2, hm00, hm01, hm10, hk01, hk11, hk00, hk10] 1) hu
    have hr23 : 2 * r2 + r3 = 0 := cancel_right (by
      cl_eval (hcl 0 1 ![0, -1, 0, 0, 0, 0, 1, 0, 1, 0, -1]) [hf0, hf2, hm00, hm01, hm10, hk01, hk11, hk00, hk10] 1) hu
    exact hL' ⟨hr0, by linear_combination hr13 + hr3, by linear_combination (1 / 2 : K) * (hr23 - hr3), hr3⟩
  have hf1 : e' 1 = 0 := by
    by_contra hu
    have hr3 : r3 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 0 1 ![0, 1, 0, 1, 0, 0, 0, -1, 0, 0, 0]) [hf0, hf2, hm00, hm01, hm10, hm11, hk01, hk11, hk00, hk10] 1) hu
    have hr0 : r0 = 0 := cancel_pow_right (n := 2) (by
      cl_eval (hcl 1 2 ![0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0]) [hf0, hf2, hm00, hm01, hm10, hm11, hk01, hk11, hk00, hk10] 1) hu
    have hr23 : r2 + r3 = 0 := cancel_right (by
      cl_eval (hcl 1 3 ![0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0]) [hf0, hf2, hm00, hm01, hm10, hm11, hk01, hk11, hk00, hk10] (-1 / 2)) hu
    have hr13 : r1 - r3 = 0 := cancel_right (by
      cl_eval (hcl 0 3 ![0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0]) [hf0, hf2, hm00, hm01, hm10, hm11, hk01, hk11, hk00, hk10] (-1 / 2)) hu
    exact hL' ⟨hr0, by linear_combination hr13 + hr3, by linear_combination hr23 - hr3, hr3⟩
  exact upper_eq_zero hf0 hf1 hf2 hm00 hm01 hm10 hm11

end Classes

/-! ## Section 4: Assembly of `Thm55Excl` -/

/-- **Theorem 55.1 excluded classes (`thm55Excl_direct`)**: direct drop-in replacement for
`CubeTypeO2ConjS1Thm55Excl.thm55Excl` consumed by `CubeTypeO2ConjSProof.lean`. -/
theorem thm55Excl_direct [CharZero K] : Thm55Excl (K := K) :=
  thm55Excl_of
    classRep_34x34
    classRep_34x3456
    classRep_34x1234
    (classRep_16x16_of_34x34 classRep_34x34)
    classRep_16x1456
    (classRep_16x1236_of_34x1234 classRep_34x1234)
    classRep_1234x1234
    classRep_1236x1236

end

end IntegrableSystems.CubeType.O2ConjS1
