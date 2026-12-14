module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17LL
public import IntegrableSystems.Classification.CubeTypeO2ConjS1KZero

/-!
# Lemma 45.1 at the rule in the S1.6/S1.7 setting (O2F-82, lane L34)

Jet tower `docs/conjectures/o2-jet-tower.md` Lemma 45.1, Proposition 45.2 (1), Theorem 64.5 (U).

**`lemma45_1R`** (characteristic zero) proves `Lemma45_1R` (`CubeTypeO2ConjS1S17LU`): in
`S16Setting`, a generically constant exit `y` with `K ≡ 0` (the lower 2-jet is `X₇·λ_a`) gives
`(X₇ − y) | R`; `s1_7_of_steps'` uses it. This is the argument of `kZeroDvd` (`CubeTypeO2ConjS1KZero`, which is stated for the
S1.8 setting with a Möbius exit `ψ`):

* `kzero16_derivs`: at the generic level point with top `y`, `R`, its first derivatives and its
  second derivatives not involving `X₇` vanish;
* `dvd_X7_sub_of_derivs`: these derivative conditions give `(X₇ − y) | R` (`B = R(X₇ = y)` satisfies
  `Ord3`, hence is zero by `eq_zero_of_ord3`).

The helpers on translates are file-local copies of the private ones of `CubeTypeO2ConjS1KZero`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

/-! ## Taylor data of a translate (copies of the private helpers of `CubeTypeO2ConjS1KZero`) -/

private theorem s17k_pderiv_aeval_shift (x : Fin 8 → K) (u : Fin 8) (p : MvPolynomial (Fin 8) K) :
    pderiv u (aeval (fun i ↦ (X i + C (x i) : MvPolynomial (Fin 8) K)) p) =
      aeval (fun i ↦ (X i + C (x i) : MvPolynomial (Fin 8) K)) (pderiv u p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n ih =>
    simp only [map_mul, pderiv_mul, ih, aeval_X, map_add]
    by_cases hn : n = u
    · subst hn; simp
    · simp [pderiv_X_of_ne hn, Pi.single_apply, Ne.symm hn]

private theorem s17k_eval_zero_aeval_shift (x : Fin 8 → K) (p : MvPolynomial (Fin 8) K) :
    eval (0 : Fin 8 → K) (aeval (fun i ↦ (X i + C (x i) : MvPolynomial (Fin 8) K)) p) = eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n ih =>
    simp only [map_mul, aeval_X, map_add, eval_X, eval_C, Pi.zero_apply, zero_add]
    rw [ih]

private theorem s17k_coeff_zero_dd (u v : Fin 8) (T : MvPolynomial (Fin 8) K) :
    (pderiv u (pderiv v T)).coeff 0 =
      T.coeff (Finsupp.single v 1 + Finsupp.single u 1) *
        (((Finsupp.single u 1 : Fin 8 →₀ ℕ) v : K) + 1) := by
  rw [coeff_pderiv, coeff_pderiv]
  simp [add_comm]

private theorem s17k_eval_zero_dd (u v : Fin 8) (T : MvPolynomial (Fin 8) K) :
    eval (0 : Fin 8 → K) (pderiv u (pderiv v T)) =
      eval (0 : Fin 8 → K) (pderiv u (pderiv v (homogeneousComponent 2 T))) := by
  rw [eval_zero, constantCoeff_eq, constantCoeff_eq, s17k_coeff_zero_dd, s17k_coeff_zero_dd,
    coeff_homogeneousComponent]
  have : (Finsupp.single v 1 + Finsupp.single u 1 : Fin 8 →₀ ℕ).degree = 2 := by
    rw [map_add]; simp
  rw [if_pos this]

/-! ## The derivatives at the generic level point -/

variable {R : MvPolynomial (Fin 8) K}

/-- **Derivatives of a constant-exit `K ≡ 0` rule at the generic level point with top `y`.** -/
theorem kzero16_derivs [CharZero K] {E : ExitData R} (hS : S16Setting R E) {y : K}
    (hc : E.ConstAt y) (hK : KZero16 R E) :
    ∃ g : MvPolynomial (Fin 3) K, g ≠ 0 ∧ ∀ a : Fin 3 → K, eval a g ≠ 0 →
      eval (loPt (a 0) (a 1) (a 2) y) R = 0 ∧
      (∀ k, eval (loPt (a 0) (a 1) (a 2) y) (pderiv k R) = 0) ∧
      (∀ u v : Fin 8, u ≠ 7 → v ≠ 7 →
        eval (loPt (a 0) (a 1) (a 2) y) (pderiv u (pderiv v R)) = 0) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hN := E.eN_eq_of_constAt hS.eD hc
  obtain ⟨g, hg, hgen⟩ := hK
  have hα : TypeAlpha R := hS.ord.1
  refine ⟨g * E.eD, mul_ne_zero hg hS.eD, fun a ha ↦ ?_⟩
  rw [map_mul] at ha
  have hga : eval a g ≠ 0 := left_ne_zero_of_mul ha
  have h1 : eval a E.eD ≠ 0 := right_ne_zero_of_mul ha
  have he : E.exitAt a = y := E.exitAt_eq_of_eN hN a h1
  have hjet : homogeneousComponent 2 (trAt (loPt (a 0) (a 1) (a 2) y) R) =
      X 7 * lamLin (E.lamAt a) := by
    have : lowJet R E a = X 7 * lamLin (E.lamAt a) := hgen a hga
    unfold lowJet at this
    rw [he] at this
    exact this
  refine ⟨eval_R_exit hα a y, fun k ↦ ?_, fun u v hu hv ↦ ?_⟩
  · have := eval_pderiv_exit E a h1 k
    rwa [he] at this
  · have hT : trAt (loPt (a 0) (a 1) (a 2) y) R =
        aeval (fun i ↦ (X i + C (loPt (a 0) (a 1) (a 2) y i) : MvPolynomial (Fin 8) K)) R :=
      O2ConjS2.trAt_eq_aeval hS.ma _
    have e1 : eval (loPt (a 0) (a 1) (a 2) y) (pderiv u (pderiv v R)) =
        eval (0 : Fin 8 → K) (pderiv u (pderiv v (trAt (loPt (a 0) (a 1) (a 2) y) R))) := by
      rw [hT, s17k_pderiv_aeval_shift, s17k_pderiv_aeval_shift, s17k_eval_zero_aeval_shift]
    rw [e1, s17k_eval_zero_dd, hjet]
    have h7 : ∀ (w : Fin 8) (q : MvPolynomial (Fin 8) K), w ≠ 7 →
        pderiv w (X 7 * q) = X 7 * pderiv w q := fun w q hw ↦ by
      rw [pderiv_mul, pderiv_X_of_ne (Ne.symm hw)]; simp
    rw [h7 v _ hv, h7 u _ hu]
    simp

/-! ## The factor `X₇ − y` -/

/-- **Lemma 45.1 from the derivatives at the generic level point**: if `R`, its first derivatives
and its second derivatives not involving `X₇` vanish at `(a₀, a₁³, a₂³, y)` for generic `a`, then
`(X₇ − y) | R`. (The tail of `kZeroDvd`.) -/
theorem dvd_X7_sub_of_derivs [Infinite K] (hR : PolyMA R) {g : MvPolynomial (Fin 3) K} (hg : g ≠ 0)
    (y : K)
    (hder : ∀ a : Fin 3 → K, eval a g ≠ 0 →
      eval (loPt (a 0) (a 1) (a 2) y) R = 0 ∧
      (∀ k, eval (loPt (a 0) (a 1) (a 2) y) (pderiv k R) = 0) ∧
      (∀ u v : Fin 8, u ≠ 7 → v ≠ 7 →
        eval (loPt (a 0) (a 1) (a 2) y) (pderiv u (pderiv v R)) = 0)) :
    (X 7 - C y) ∣ R := by
  obtain ⟨hdec, h7a⟩ := (aff_of_degreeOf_le (hR 7)).eq
  set B := R - (X 7 - C y) * pderiv 7 R with hB
  have hBeq : B = C y * pderiv 7 R + zs 7 R := by
    rw [hB]; linear_combination hdec
  have hB7 : (7 : Fin 8) ∉ B.vars := by
    rw [hBeq]
    refine notMem_vars_add ?_ (notMem_vars_zs_self 7 R)
    intro hm
    have := (vars_mul (C y) (pderiv 7 R)) hm
    rw [vars_C] at this
    simpa using h7a (by simpa using this)
  have hBma : PolyMA B := by
    intro v
    by_cases hv : v = 7
    · subst hv
      rw [degreeOf_eq_zero_of_notMem hB7]; exact Nat.zero_le 1
    · rw [hBeq]
      have h1 : (pderiv 7 R).degreeOf v ≤ 1 := (aff_pderiv 7 (aff_of_degreeOf_le (hR v))).degreeOf_le
      have h2 : (zs 7 R).degreeOf v ≤ 1 :=
        (aff_zs (Ne.symm hv) (aff_of_degreeOf_le (hR v))).degreeOf_le
      exact (degreeOf_add_le v _ _).trans (max_le ((degreeOf_C_mul_le _ v _).trans h1) h2)
  have dB : ∀ u : Fin 8, u ≠ 7 → pderiv u B = pderiv u R - (X 7 - C y) * pderiv u (pderiv 7 R) := by
    intro u hu
    rw [hB, map_sub, pderiv_mul, map_sub, pderiv_X_of_ne (Ne.symm hu), pderiv_C]
    simp
  have dB2 : ∀ u v : Fin 8, u ≠ 7 → v ≠ 7 → pderiv u (pderiv v B) =
      pderiv u (pderiv v R) - (X 7 - C y) * pderiv u (pderiv v (pderiv 7 R)) := by
    intro u v hu hv
    rw [dB v hv, map_sub, pderiv_mul, map_sub, pderiv_X_of_ne (Ne.symm hu), pderiv_C]
    simp
  have ev7 : ∀ (a : Fin 3 → K) (q : MvPolynomial (Fin 8) K),
      eval (loPt (a 0) (a 1) (a 2) y) ((X 7 - C y) * q) = 0 := fun a q ↦ by
    simp [loPt]
  have tz : ∀ q : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ q.vars →
      (∀ a : Fin 3 → K, eval a g ≠ 0 → eval (loPt (a 0) (a 1) (a 2) y) q = 0) →
      tauB 1 2 3 (tauB 4 5 6 q) = 0 := fun q hq h ↦ tauBtau_eq_zero_of_eval hq hg y h
  have hB0 : tauB 1 2 3 (tauB 4 5 6 B) = 0 := tz B hB7 fun a ha ↦ by
    rw [hB, map_sub, ev7, sub_zero]; exact (hder a ha).1
  have hB1 : ∀ k, tauB 1 2 3 (tauB 4 5 6 (pderiv k B)) = 0 := fun k ↦ by
    by_cases hk : k = 7
    · rw [hk, pderiv_eq_zero_of_notMem_vars hB7]; simp
    · refine tz _ (notMem_vars_pderiv k hB7) fun a ha ↦ ?_
      rw [dB k hk, map_sub, ev7, sub_zero]; exact (hder a ha).2.1 k
  have hB2 : ∀ k l, tauB 1 2 3 (tauB 4 5 6 (pderiv l (pderiv k B))) = 0 := fun k l ↦ by
    by_cases hk : k = 7
    · rw [hk, pderiv_eq_zero_of_notMem_vars hB7]; simp
    by_cases hl : l = 7
    · rw [hl, pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv k hB7)]; simp
    · refine tz _ (notMem_vars_pderiv l (notMem_vars_pderiv k hB7)) fun a ha ↦ ?_
      rw [dB2 l k hl hk, map_sub, ev7, sub_zero]; exact (hder a ha).2.2 l k hl hk
  have hBzero : B = 0 :=
    eq_zero_of_ord3 hBma ⟨⟨hB0, hB1⟩, fun k ↦ ⟨hB1 k, fun l ↦ hB2 k l⟩⟩
  refine ⟨pderiv 7 R, ?_⟩
  have : R - (X 7 - C y) * pderiv 7 R = 0 := hBzero
  linear_combination this

/-- **Lemma 45.1 at the rule** (S1.6/S1.7 setting). -/
theorem lemma45_1R [CharZero K] : Lemma45_1R (K := K) := by
  intro R E y hS hc hK
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨g, hg, hder⟩ := kzero16_derivs hS hc hK
  exact dvd_X7_sub_of_derivs hS.ma hg y hder

/-- **S1.7 from its remaining named steps** (`Lemma45_1R` discharged by `lemma45_1R`). -/
theorem s1_7_of_steps' [CharZero K] (h55 : Thm55Excl (K := K)) (h452 : Prop45_2U (K := K))
    (h581 : Prop58_1 (K := K)) (h642 : Prop64_2 (K := K)) (hSh : Rem47_1Shape (K := K))
    (hRK : Rem47_1K (K := K)) (h582 : Prop58_2R (K := K))
    (h1 : Thm64L1Reg (K := K)) (h3 : Prop64_3R (K := K)) (h3m : Prop64_3Rm (K := K))
    (h4 : Prop64_4R (K := K)) (h563 : Lemma56_3g (K := K)) (h631 : Thm63_1 (K := K)) :
    S1_7 (K := K) :=
  s1_7_of_steps h55 h452 h581 h642 hSh hRK h582 lemma45_1R h1 h3 h3m h4 h563 h631

end

end IntegrableSystems.CubeType.O2ConjS1
