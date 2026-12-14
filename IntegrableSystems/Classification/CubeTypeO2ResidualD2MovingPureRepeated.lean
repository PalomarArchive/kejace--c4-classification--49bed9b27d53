module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD2MovingPureSimple
public import IntegrableSystems.Classification.CubeTypeO2ResidualD2MovingMixed
public import IntegrableSystems.Classification.CubeTypeO2ResidualD2Lemma151Cert

/-!
# Pure-Level-2 Repeated-Factor Exclusion (`docs/conjectures/o2-rds-astra.md` §§14–15 & Lemma 18.2)

This module proves the algebraic core of **§§14–15** and **Lemma 18.2**:

1. **Lemma 14.1 (`right_diff_quad_eq_zero`)** — 100% unconditional:
   For `T = d₄ Y₄ + d₅ Y₅ + d₆ Y₆ ≠ 0` with `d₄ + d₅ + d₆ = 0`, `u + w + v = 1`, `u v ≠ 0`,
   every pullback `T(V_j)` is nonzero, and any squarefree quadratic `Q` satisfying
   `Q(V_i) T(V_j) = Q(V_j) T(V_i)` for all `i, j : Fin 4` is identically `0`.
2. **Lemma 15.1 (`Lemma151Cert`)** — explicit named Prop matching the 53-row certificate already
   archived in `scripts/cas/o2-rds-astra/results/quadratic-pivot-orbit/certificate.json`
   (see `/tmp/o2-rds-agy/d2-certificate-request.md`).
3. **Lemma 15.2 (`w_zero_poly_invariant`)** — 100% unconditional:
   When `w = 0`, `u + v = 1`, `u v ≠ 0`, any polynomial `N : MvPolynomial (Fin 6) L` with
   `N(V₁) = N(V₂) = N(V₃) = N(V₄)` lies in `L[L_form]` where `L_form = -u v Y₂ + u Y₄ + v Y₆`.
4. **Lemma 15.3 (`pure_quad_eq_smul_of_cross` and `pure_cubic_eq_zero_of_cross`)** — unconditional
   modulo `Lemma151Cert`:
   For any squarefree quadratic `P` with `B_P(τ, -) = 0` and `P(E(s, t)) = c (t - s)²` (`c ≠ 0`):
   - Any squarefree quadratic `Q` with `Q(V_i) P(V_j) = Q(V_j) P(V_i)` is a scalar multiple of `P`.
   - Any multiaffine homogeneous cubic `Q` with `Q(V_i) P(V_j) = Q(V_j) P(V_i)` is identically `0`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualD2Moving

open Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2Thm5Statement
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ConjS
open IntegrableSystems.CubeType.O2ConjS2
open IntegrableSystems.CubeType.O2ConjSInfra
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ResidualFrame
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualWeighted
open IntegrableSystems.CubeType.O2ResidualWeightedCube
open IntegrableSystems.CubeType.O2ResidualWeightedDivisor
open IntegrableSystems.CubeType.O2ResidualD1Reduction
open IntegrableSystems.CubeType.O2ResidualD1DirectBridge

noncomputable section

variable {L : Type*} [Field L] [CharZero L]

private lemma weight_one_eq_degree {σ : Type*} (m : σ →₀ ℕ) :
    Finsupp.weight 1 m = Finsupp.degree m := by
  simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]

private lemma weight_one_le_totalDegree {σ : Type*} {F : MvPolynomial σ L} {m : σ →₀ ℕ}
    (hm : m ∈ F.support) : Finsupp.weight 1 m ≤ F.totalDegree := by
  simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using le_totalDegree hm

private lemma eq_zero_of_weight_one_eq_zero {m : Fin 6 →₀ ℕ} (h0 : Finsupp.weight 1 m = 0) : m = 0 := by
  ext i
  have hsum : ∑ j : Fin 6, m j = 0 := by
    have h1 : m.sum (fun _ k => k) = 0 := by simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using h0
    rwa [Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)] at h1
  have hle := Finset.single_le_sum (f := fun j : Fin 6 => m j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  omega

private lemma isHomogeneous_homogeneousComponent_eq_zero {F : MvPolynomial (Fin 6) L} {d k : ℕ}
    (hF : F.IsHomogeneous d) (hdk : k ≠ d) : homogeneousComponent k F = 0 := by
  ext m
  rw [coeff_homogeneousComponent]
  change (if Finsupp.degree m = k then F.coeff m else 0) = 0
  split_ifs with h
  · by_contra hne
    have hwm := hF hne
    rw [weight_one_eq_degree] at hwm
    omega
  · rfl

private lemma isHomogeneous_homogeneousComponent_eq_self {F : MvPolynomial (Fin 6) L} {d : ℕ}
    (hF : F.IsHomogeneous d) : homogeneousComponent d F = F := by
  ext m
  rw [coeff_homogeneousComponent]
  split_ifs with h
  · rfl
  · by_contra hne
    have hwm := hF (Ne.symm hne)
    rw [weight_one_eq_degree] at hwm
    exact h hwm

private theorem isHomogeneous_of_homog1_mul {A B Q : MvPolynomial (Fin 6) L} {d : ℕ}
    (hA : A.IsHomogeneous 1) (hA_ne : A ≠ 0) (hQ : Q.IsHomogeneous (d + 1)) (hAB : Q = A * B) :
    B.IsHomogeneous d := by
  have hcomp_mul : ∀ k : ℕ, homogeneousComponent (k + 1) Q = A * homogeneousComponent k B := by
    intro k
    have hQ_eq : Q = ∑ i ∈ Finset.range (B.totalDegree + 1), A * homogeneousComponent i B := by
      rw [hAB]; conv_lhs => rw [← sum_homogeneousComponent B]
      rw [Finset.mul_sum]
    rw [hQ_eq, map_sum]
    have hterm : ∀ i : ℕ, homogeneousComponent (k + 1) (A * homogeneousComponent i B) =
        if i = k then A * homogeneousComponent k B else 0 := fun i => by
      have hi : (A * homogeneousComponent i B).IsHomogeneous (i + 1) := by
        simpa [add_comm] using hA.mul (homogeneousComponent_isHomogeneous i B)
      split_ifs with hik
      · subst hik; exact isHomogeneous_homogeneousComponent_eq_self hi
      · exact isHomogeneous_homogeneousComponent_eq_zero hi (by omega)
    by_cases hk : k ∈ Finset.range (B.totalDegree + 1)
    · rw [Finset.sum_eq_single k]
      · rw [hterm, if_pos rfl]
      · intro i _ hik; rw [hterm, if_neg hik]
      · intro hm; exact absurd hk hm
    · rw [homogeneousComponent_eq_zero k B (by simp [Finset.mem_range] at hk; omega), mul_zero]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      rw [hterm, if_neg hik]
  have hB_eq : B = homogeneousComponent d B := by
    conv_lhs => rw [← sum_homogeneousComponent B]
    have hzero : ∀ k : ℕ, k ≠ d → homogeneousComponent k B = 0 := fun k hkd => by
      have hm := hcomp_mul k
      have hQ0 : homogeneousComponent (k + 1) Q = 0 :=
        isHomogeneous_homogeneousComponent_eq_zero hQ (by omega)
      rw [hQ0] at hm
      exact (mul_eq_zero.mp hm.symm).resolve_left hA_ne
    by_cases hd : d ∈ Finset.range (B.totalDegree + 1)
    · rw [Finset.sum_eq_single d]
      · intro k _ hkd; exact hzero k hkd
      · intro hm; exact absurd hd hm
    · rw [homogeneousComponent_eq_zero d B (by simp [Finset.mem_range] at hd; omega)]
      refine Finset.sum_eq_zero fun k hk => hzero k (fun h => hd (h ▸ hk))
  rw [hB_eq]; exact homogeneousComponent_isHomogeneous d B

private lemma isHomogeneous_quadForm15_term (c : L) (i j : Fin 6) :
    (C c * X i * X j : MvPolynomial (Fin 6) L).IsHomogeneous 2 := by
  rw [mul_assoc]
  exact (isHomogeneous_C (Fin 6) c).mul ((isHomogeneous_X L i).mul (isHomogeneous_X L j))

private lemma quadForm15_isHomogeneous (c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 : L) :
    (quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56).IsHomogeneous 2 := by
  dsimp only [quadForm15]
  have h := isHomogeneous_quadForm15_term (L := L)
  exact ((((((((((((((h c12 0 1).add (h c13 0 2)).add (h c23 1 2)).add (h m14 0 3)).add
    (h m15 0 4)).add (h m16 0 5)).add (h m24 1 3)).add (h m25 1 4)).add (h m26 1 5)).add
    (h m34 2 3)).add (h m35 2 4)).add (h m36 2 5)).add (h p45 3 4)).add (h p46 3 5)).add (h p56 4 5)

private lemma degreeOf_quadForm15_term_le (i a b : Fin 6) (c : L) (hab : a < b) :
    (C c * X a * X b : MvPolynomial (Fin 6) L).degreeOf i ≤ 1 := by
  rw [mul_assoc]
  refine le_trans (degreeOf_mul_le _ _ _) ?_
  rw [degreeOf_C, zero_add]
  refine le_trans (degreeOf_mul_le _ _ _) ?_
  rw [degreeOf_X, degreeOf_X]
  by_cases ha : i = a <;> by_cases hb : i = b
  · subst ha; exact absurd hb (ne_of_lt hab)
  · simp [ha, ne_of_lt hab]
  · simp [hb, ne_of_gt hab]
  · simp [ha, hb]

private lemma quadForm15_degreeOf_le_one (c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 : L)
    (i : Fin 6) :
    (quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56).degreeOf i ≤ 1 := by
  dsimp only [quadForm15]
  have h := degreeOf_quadForm15_term_le (L := L) i
  have hadd : ∀ {A B : MvPolynomial (Fin 6) L}, A.degreeOf i ≤ 1 → B.degreeOf i ≤ 1 →
      (A + B).degreeOf i ≤ 1 := fun hA hB => le_trans (degreeOf_add_le _ _ _) (max_le hA hB)
  exact hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd
    (h 0 1 c12 (by decide)) (h 0 2 c13 (by decide))) (h 1 2 c23 (by decide)))
    (h 0 3 m14 (by decide))) (h 0 4 m15 (by decide))) (h 0 5 m16 (by decide)))
    (h 1 3 m24 (by decide))) (h 1 4 m25 (by decide))) (h 1 5 m26 (by decide)))
    (h 2 3 m34 (by decide))) (h 2 4 m35 (by decide))) (h 2 5 m36 (by decide)))
    (h 3 4 p45 (by decide))) (h 3 5 p46 (by decide))) (h 4 5 p56 (by decide))

private lemma coeff_quadTerm_pair_eq_eval (c : L) {a b i j : Fin 6} (hab : a < b) (hij : i < j) :
    (C c * X a * X b : MvPolynomial (Fin 6) L).coeff (Finsupp.single i 1 + Finsupp.single j 1) =
      eval (Pi.single i (1 : L) + Pi.single j 1) (C c * X a * X b) := by
  have hX : (C c * X a * X b : MvPolynomial (Fin 6) L) =
      monomial (Finsupp.single a 1 + Finsupp.single b 1) c := by
    rw [mul_assoc, X, X, monomial_mul_monomial, one_mul, C_mul_monomial, mul_one]
  rw [hX, coeff_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  let v : Fin 6 → L := Pi.single i (1 : L) + Pi.single j 1
  let eab : Fin 6 →₀ ℕ := Finsupp.single a 1 + Finsupp.single b 1
  let eij : Fin 6 →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 1
  change (if eab = eij then c else 0) = c * ∏ k : Fin 6, (v k) ^ (eab k)
  by_cases heq : a = i ∧ b = j
  · rcases heq with ⟨rfl, rfl⟩
    rw [if_pos rfl]
    have hprod : ∏ k : Fin 6, (v k) ^ (eab k) = 1 := by
      refine Finset.prod_eq_one fun k _ => ?_
      by_cases hka : k = a
      · subst hka; simp [v, eab, Pi.single_apply, ne_of_lt hab]
      · by_cases hkb : k = b
        · subst hkb; simp [v, eab, Pi.single_apply, ne_of_gt hab]
        · simp [v, eab, Finsupp.single_apply, Ne.symm hka, Ne.symm hkb]
    rw [hprod, mul_one]
  · have hne : eab ≠ eij := by
      intro h
      have ha1 : eij a ≠ 0 := by
        rw [← h]; simp [eab]
      have hb1 : eij b ≠ 0 := by
        rw [← h]; simp [eab]
      have haij : a = i ∨ a = j := by
        by_contra h'; push Not at h'
        exact ha1 (by simp [eij, Finsupp.single_apply, Ne.symm h'.1, Ne.symm h'.2])
      have hbij : b = i ∨ b = j := by
        by_contra h'; push Not at h'
        exact hb1 (by simp [eij, Finsupp.single_apply, Ne.symm h'.1, Ne.symm h'.2])
      rcases haij with rfl | rfl <;> rcases hbij with rfl | rfl
      · exact lt_irrefl _ hab
      · exact heq ⟨rfl, rfl⟩
      · exact lt_asymm hab hij
      · exact lt_irrefl _ hab
    rw [if_neg hne]
    have hzero : ∃ k : Fin 6, v k = 0 ∧ eab k ≠ 0 := by
      by_cases hai : a = i ∨ a = j
      · rcases hai with rfl | rfl
        · refine ⟨b, ?_, by simp [eab]⟩
          have hbi : b ≠ a := ne_of_gt hab
          have hbj : b ≠ j := fun h => heq ⟨rfl, h⟩
          simp [v, Pi.single_apply, hbi, hbj]
        · refine ⟨b, ?_, by simp [eab]⟩
          have hba : b ≠ a := ne_of_gt hab
          have hbi : b ≠ i := ne_of_gt (lt_trans hij hab)
          simp [v, hbi, hba]
      · push Not at hai
        exact ⟨a, by simp [v, hai.1, hai.2], by simp [eab]⟩
    obtain ⟨k, hk0, hke⟩ := hzero
    have hprod0 : ∏ x : Fin 6, (v x) ^ (eab x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk0, zero_pow hke])
    rw [hprod0, mul_zero]

private lemma coeff_quadForm15_pair_eq_eval
    (c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 : L)
    {i j : Fin 6} (hij : i < j) :
    (quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56).coeff
        (Finsupp.single i 1 + Finsupp.single j 1) =
      eval (Pi.single i (1 : L) + Pi.single j 1)
        (quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56) := by
  dsimp only [quadForm15]
  have hcadd : ∀ P Q : MvPolynomial (Fin 6) L,
      (P + Q).coeff (Finsupp.single i 1 + Finsupp.single j 1) =
      P.coeff (Finsupp.single i 1 + Finsupp.single j 1) +
      Q.coeff (Finsupp.single i 1 + Finsupp.single j 1) :=
    fun P Q => DFunLike.congr_fun (AddMonoidAlgebra.coeff_add P Q) (Finsupp.single i 1 + Finsupp.single j 1)
  simp only [map_add, hcadd]
  have h := fun c {a b : Fin 6} (hab : a < b) => coeff_quadTerm_pair_eq_eval (L := L) c hab hij
  rw [h c12 (by decide), h c13 (by decide), h c23 (by decide),
      h m14 (by decide), h m15 (by decide), h m16 (by decide),
      h m24 (by decide), h m25 (by decide), h m26 (by decide),
      h m34 (by decide), h m35 (by decide), h m36 (by decide),
      h p45 (by decide), h p46 (by decide), h p56 (by decide)]

private lemma pureV_totalDegree_le_one (u w v : L) (j : Fin 4) (i : Fin 6) :
    (pureV u w v j i).totalDegree ≤ 1 := by
  have hX : ∀ k : Fin 6, (X k : MvPolynomial (Fin 6) L).totalDegree ≤ 1 := fun k => (totalDegree_X k).le
  have hCX : ∀ (c : L) (k : Fin 6), (C c * X k : MvPolynomial (Fin 6) L).totalDegree ≤ 1 := fun c k =>
    le_trans (totalDegree_mul _ _) (by rw [totalDegree_C, zero_add]; exact hX k)
  have hadd : ∀ {A B : MvPolynomial (Fin 6) L}, A.totalDegree ≤ 1 → B.totalDegree ≤ 1 →
      (A + B).totalDegree ≤ 1 := fun hA hB => le_trans (totalDegree_add _ _) (max_le hA hB)
  have hlin : ∀ (a b c : L) (k1 k2 k3 : Fin 6),
      (C a * X k1 + C b * X k2 + C c * X k3 : MvPolynomial (Fin 6) L).totalDegree ≤ 1 :=
    fun a b c k1 k2 k3 => hadd (hadd (hCX a k1) (hCX b k2)) (hCX c k3)
  have hp := hlin u w v 0 1 3
  have hq := hlin u w v 0 2 4
  have hr := hlin u w v 1 2 5
  have hs := hlin u w v 3 4 5
  fin_cases j
  · fin_cases i
    · exact hX 0
    · exact hX 1
    · exact hX 2
    · exact hp
    · exact hq
    · exact hr
  · fin_cases i
    · exact hX 0
    · exact hX 3
    · exact hX 4
    · exact hp
    · exact hq
    · exact hs
  · fin_cases i
    · exact hX 1
    · exact hX 3
    · exact hX 5
    · exact hp
    · exact hr
    · exact hs
  · fin_cases i
    · exact hX 2
    · exact hX 4
    · exact hX 5
    · exact hq
    · exact hr
    · exact hs

private lemma pureV_isHomogeneous_one (u w v : L) (j : Fin 4) (i : Fin 6) :
    (pureV u w v j i).IsHomogeneous 1 := by
  have hX : ∀ k : Fin 6, (X k : MvPolynomial (Fin 6) L).IsHomogeneous 1 := isHomogeneous_X L
  have hCX : ∀ (c : L) (k : Fin 6), (C c * X k : MvPolynomial (Fin 6) L).IsHomogeneous 1 := fun c k =>
    (isHomogeneous_C (Fin 6) c).mul (hX k)
  have hlin : ∀ (a b c : L) (k1 k2 k3 : Fin 6),
      (C a * X k1 + C b * X k2 + C c * X k3 : MvPolynomial (Fin 6) L).IsHomogeneous 1 :=
    fun a b c k1 k2 k3 => ((hCX a k1).add (hCX b k2)).add (hCX c k3)
  fin_cases j <;> fin_cases i <;> dsimp only [pureV]
  all_goals first | exact hX _ | exact hlin _ _ _ _ _ _

/-! ## Section 1: Lemma 14.1 — Right-difference denominator -/

/-- **Lemma 14.1** (`docs/conjectures/o2-rds-astra.md` §14.1):
Let `T = d₄ Y₄ + d₅ Y₅ + d₆ Y₆ ≠ 0` (`α = ![0, 0, 0, d₄, d₅, d₆]`) with `d₄ + d₅ + d₆ = 0`,
and `u + w + v = 1`, `u ≠ 0`, `v ≠ 0`. Then:
1. Every pullback `pullLin6 u w v j α` is nonzero (`j : Fin 4`).
2. If a squarefree quadratic `Q = quadForm15 ...` satisfies `Q(V_i) T(V_j) = Q(V_j) T(V_i)`
   for all `i, j : Fin 4`, then `Q = 0`. -/
theorem right_diff_pullLin_ne_zero {u w v d4 d5 d6 : L} (hu : u ≠ 0) (hv : v ≠ 0)
    (hsum0 : d4 + d5 + d6 = 0) (hne : d4 ≠ 0 ∨ d5 ≠ 0 ∨ d6 ≠ 0) (j : Fin 4) :
    pullLin6 u w v j ![0, 0, 0, d4, d5, d6] ≠ 0 := by
  have hα : (![0, 0, 0, d4, d5, d6] : Fin 6 → L) ≠ 0 := by
    intro hz
    rcases hne with h4 | h5 | h6
    · exact h4 (congrFun hz 3)
    · exact h5 (congrFun hz 4)
    · exact h6 (congrFun hz 5)
  fin_cases j
  · exact pullLin6_zero_ne_zero hv hα
  · intro hz
    have c0 : 0 + u * (d4 + d5) = 0 := congrFun hz 0
    have c3 : 0 + v * d4 + u * d6 = 0 := congrFun hz 3
    have c5 : v * d6 = 0 := congrFun hz 5
    have hd6 : d6 = 0 := (mul_eq_zero.mp c5).resolve_left hv
    have hd4 : d4 = 0 := (mul_eq_zero.mp (by rw [hd6] at c3; linear_combination c3)).resolve_left hv
    have hd5 : d5 = 0 := by linear_combination hsum0 - hd4 - hd6
    rcases hne with h | h | h <;> contradiction
  · intro hz
    have c0 : u * d4 = 0 := congrFun hz 0
    have c1 : 0 + w * d4 + u * d5 = 0 := congrFun hz 1
    have c5 : 0 + v * (d5 + d6) = 0 := congrFun hz 5
    have hd4 : d4 = 0 := (mul_eq_zero.mp c0).resolve_left hu
    have hd5 : d5 = 0 := (mul_eq_zero.mp (by rw [hd4] at c1; linear_combination c1)).resolve_left hu
    have hd6 : d6 = 0 := by linear_combination hsum0 - hd4 - hd5
    rcases hne with h | h | h <;> contradiction
  · exact pullLin6_three_ne_zero hu hα

theorem right_diff_quad_eq_zero {u w v d4 d5 d6 : L}
    (hsum : u + w + v = 1) (hu : u ≠ 0) (hv : v ≠ 0)
    (hsum0 : d4 + d5 + d6 = 0) (hne : d4 ≠ 0 ∨ d5 ≠ 0 ∨ d6 ≠ 0)
    {c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 : L}
    (hcr : ∀ i j : Fin 4,
      aeval (pureV u w v i) (quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56) *
        aeval (pureV u w v j) (linForm6 ![0, 0, 0, d4, d5, d6]) =
      aeval (pureV u w v j) (quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56) *
        aeval (pureV u w v i) (linForm6 ![0, 0, 0, d4, d5, d6])) :
    quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 = 0 := by
  set α : Fin 6 → L := ![0, 0, 0, d4, d5, d6]
  set Q := quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
  have hα : α ≠ 0 := by
    intro hz
    rcases hne with h4 | h5 | h6
    · exact h4 (congrFun hz 3)
    · exact h5 (congrFun hz 4)
    · exact h6 (congrFun hz 5)
  by_contra hQ_ne
  have hA0_ne : linForm6 (pullLin6 u w v 0 α) ≠ 0 :=
    linForm6_eq_zero_iff.not.mpr (right_diff_pullLin_ne_zero hu hv hsum0 hne 0)
  by_cases hdvd : linForm6 α ∣ Q
  · -- Divisible case: `Q = linForm6 α * linForm6 β`, every `T(V_j) ≠ 0`, so `β = t • pureL u w v`!
    obtain ⟨D, hD⟩ := hdvd
    have hD_ne : D ≠ 0 := right_ne_zero_of_mul (hD ▸ hQ_ne)
    have hA_hom : (linForm6 α).IsHomogeneous 1 := by
      refine IsHomogeneous.sum _ _ _ fun i _ => ?_
      simpa using (isHomogeneous_C (Fin 6) (α i)).mul (isHomogeneous_X L i)
    have hQ_hom : Q.IsHomogeneous 2 :=
      quadForm15_isHomogeneous c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
    have hD_hom : D.IsHomogeneous 1 :=
      isHomogeneous_of_homog1_mul hA_hom (linForm6_eq_zero_iff.not.mpr hα) hQ_hom hD
    let β : Fin 6 → L := fun i => D.coeff (Finsupp.single i 1)
    have hD_lin : D = linForm6 β := homog1_eq_linForm6 hD_hom
    rw [hD_lin] at hD hD_ne
    have hβ_ne : β ≠ 0 := linForm6_eq_zero_iff.not.mp hD_ne
    have hβ_eq : ∀ j : Fin 4, pullLin6 u w v 0 β = pullLin6 u w v j β := by
      intro j
      have hc := hcr 0 j
      rw [hD, map_mul, map_mul, aeval_pureV_linForm6, aeval_pureV_linForm6,
          aeval_pureV_linForm6, aeval_pureV_linForm6] at hc
      have hAj_ne : linForm6 (pullLin6 u w v j α) ≠ 0 :=
        linForm6_eq_zero_iff.not.mpr (right_diff_pullLin_ne_zero hu hv hsum0 hne j)
      have hmul : (linForm6 (pullLin6 u w v 0 β) - linForm6 (pullLin6 u w v j β)) *
          (linForm6 (pullLin6 u w v 0 α) * linForm6 (pullLin6 u w v j α)) = 0 := by
        linear_combination hc
      exact linForm6_injective (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hA0_ne hAj_ne)))
    obtain ⟨t, ht⟩ := pure_linear_invariant hu hv (hβ_eq 1) (hβ_eq 2) (hβ_eq 3)
    have ht_ne : t ≠ 0 := fun ht0 => hβ_ne (by rw [ht, ht0, zero_smul])
    -- Squarefreeness of `Q = linForm6 α * linForm6 β` at `i = 3, 5` gives `d4 * (t u) = 0`, `d6 * (t v) = 0`!
    have hsq : ∀ i : Fin 6, α i * β i = 0 := fun i => by
      have h := congrArg (MvPolynomial.eval (Pi.single i (1 : L))) hD
      have hQ0 : eval (Pi.single i (1 : L)) Q = 0 := by fin_cases i <;> simp [Q, quadForm15, Pi.single_apply]
      rw [hQ0, map_mul] at h
      have hevL : ∀ γ : Fin 6 → L, eval (Pi.single i (1 : L)) (linForm6 γ) = γ i := fun γ => by
        simp only [linForm6, map_sum, map_mul, eval_C, eval_X]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_apply, hji]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hevL, hevL] at h; exact h.symm
    have hβ3 : β 3 = t * u := by have := congrFun ht 3; simpa [pureL] using this
    have hβ5 : β 5 = t * v := by have := congrFun ht 5; simpa [pureL] using this
    have hd4 : d4 = 0 := (mul_eq_zero.mp (by have := hsq 3; simpa [α, hβ3] using this)).resolve_right (mul_ne_zero ht_ne hu)
    have hd6 : d6 = 0 := (mul_eq_zero.mp (by have := hsq 5; simpa [α, hβ5] using this)).resolve_right (mul_ne_zero ht_ne hv)
    have hd5 : d5 = 0 := by linear_combination hsum0 - hd4 - hd6
    rcases hne with h | h | h <;> contradiction
  · -- Nondivisible case: coprimality after `V₁` + Lemma 13.1(ii) forces `α = t • pureL u w v`,
    -- contradicting `d4 + d5 + d6 = 0` vs `t * (u + w + v) = t ≠ 0`!
    have hA0_deg : (linForm6 (pullLin6 u w v 0 α)).totalDegree = 1 := by
      have hne0 := right_diff_pullLin_ne_zero (w := w) hu hv hsum0 hne 0
      have hex : ∃ i : Fin 6, pullLin6 u w v 0 α i ≠ 0 := by
        by_contra hall; push Not at hall; exact hne0 (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      apply le_antisymm
      · refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
        refine le_trans (totalDegree_mul _ _) ?_; rw [totalDegree_C, zero_add, totalDegree_X]
      · have hmem : Finsupp.single i₀ 1 ∈ (linForm6 (pullLin6 u w v 0 α)).support := by
          rw [mem_support_iff]
          have hval : (linForm6 (pullLin6 u w v 0 α)).coeff (Finsupp.single i₀ 1) = pullLin6 u w v 0 α i₀ := by
            simp only [linForm6, coeff_sum, coeff_C_mul, coeff_X']
            rw [Finset.sum_eq_single i₀]
            · simp
            · intro j _ hji
              have hne' : Finsupp.single j 1 ≠ Finsupp.single i₀ 1 := fun heq =>
                hji (by have := congrArg (fun f : Fin 6 →₀ ℕ => f j) heq; simp [Finsupp.single_apply, hji] at this)
              simp [hne']
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rwa [hval]
        simpa [Finsupp.sum_single_index] using le_totalDegree hmem
    have hA0_prime : Prime (linForm6 (pullLin6 u w v 0 α)) := by
      apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
      refine ⟨fun hu_a => ?_, fun p q hpq => ?_⟩
      · obtain ⟨w', hw'⟩ := hu_a.exists_right_inv
        have hw'_ne : w' ≠ 0 := fun h => by rw [h, mul_zero] at hw'; exact zero_ne_one hw'
        have hd := totalDegree_mul_of_isDomain hA0_ne hw'_ne
        rw [hw', totalDegree_one, hA0_deg] at hd; omega
      · have hp_ne : p ≠ 0 := left_ne_zero_of_mul (hpq ▸ hA0_ne)
        have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hpq ▸ hA0_ne)
        have hd := totalDegree_mul_of_isDomain hp_ne hq_ne
        rw [← hpq, hA0_deg] at hd
        have hconst_unit : ∀ f : MvPolynomial (Fin 6) L, f ≠ 0 → f.totalDegree = 0 → IsUnit f := by
          intro f hf0 hfd
          have hfC : f = C (f.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hfd
          have hc0 : f.coeff 0 ≠ 0 := fun h => hf0 (by rw [hfC, h, map_zero])
          rw [hfC]; exact (isUnit_iff_ne_zero.mpr hc0).map C
        rcases (by omega : p.totalDegree = 0 ∨ q.totalDegree = 0) with hp0 | hq0
        · exact Or.inl (hconst_unit p hp_ne hp0)
        · exact Or.inr (hconst_unit q hq_ne hq0)
    have hndvd0 : ¬ linForm6 (pullLin6 u w v 0 α) ∣ aeval (pureV u w v 0) Q := by
      rintro ⟨q, hq⟩
      obtain ⟨σ, hσ⟩ := pureV0_rightInv (u := u) (w := w) hv
      have h1 := congrArg (aeval σ) hq
      rw [← aeval_pureV_linForm6, map_mul, aeval_aeval_eq, aeval_aeval_eq] at h1
      have hfun : (fun i : Fin 6 => aeval σ (pureV u w v 0 i)) = X := funext hσ
      rw [hfun, aeval_X_left_apply, aeval_X_left_apply] at h1
      exact hdvd ⟨aeval σ q, h1⟩
    have hall_prop : ∀ j : Fin 4, ∃ k : L, pullLin6 u w v j α = k • pullLin6 u w v 0 α := by
      intro j
      have hc := hcr 0 j
      rw [aeval_pureV_linForm6, aeval_pureV_linForm6] at hc
      have hdvd_j : linForm6 (pullLin6 u w v 0 α) ∣ linForm6 (pullLin6 u w v j α) :=
        (hA0_prime.dvd_or_dvd ⟨aeval (pureV u w v j) Q, by linear_combination hc⟩).resolve_left hndvd0
      obtain ⟨q, hq⟩ := hdvd_j
      by_cases hq0 : q = 0
      · rw [hq0, mul_zero] at hq
        exact ⟨0, by rw [zero_smul]; exact linForm6_eq_zero_iff.mp hq⟩
      · have hdeg_le : (linForm6 (pullLin6 u w v j α)).totalDegree ≤ 1 := by
          refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
          refine le_trans (totalDegree_mul _ _) ?_; rw [totalDegree_C, zero_add, totalDegree_X]
        have hd := totalDegree_mul_of_isDomain hA0_ne hq0
        rw [← hq, hA0_deg] at hd
        set c := q.coeff 0
        have hqC : q = C c := totalDegree_eq_zero_iff_eq_C.mp (by omega)
        refine ⟨c, linForm6_injective ?_⟩
        rw [hq, hqC]
        simp only [linForm6, Pi.smul_apply, smul_eq_mul, map_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
    obtain ⟨t, ht_ne, ht⟩ := pure_linear_prop_of_all_prop hsum hu hv hα hall_prop
    have hd4 : d4 = t * u := by have := congrFun ht 3; simpa [α, pureL] using this
    have hd5 : d5 = t * w := by have := congrFun ht 4; simpa [α, pureL] using this
    have hd6 : d6 = t * v := by have := congrFun ht 5; simpa [α, pureL] using this
    exact ht_ne (by linear_combination hsum0 - hd4 - hd5 - hd6 - t * hsum)

/-! ## Section 2: Named certificate Prop for Lemma 15.1 -/

/-- **Lemma 15.1 (`docs/conjectures/o2-rds-astra.md` §15.1)** — named finite-certificate Prop.
The exact 53-row polynomial system and its 33-cofactor `ℚ`-Nullstellensatz certificate are archived
at `scripts/cas/o2-rds-astra/results/quadratic-pivot-orbit/certificate.json`
(documented in `/tmp/o2-rds-agy/d2-certificate-request.md`). -/
def Lemma151Cert (L : Type*) [Field L] [CharZero L] : Prop :=
  ∀ (u w v : L), u + w + v = 1 → u ≠ 0 → v ≠ 0 →
  ∀ (c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 : L),
    -- `B_P(τ, e_k) = 0` for all `k : Fin 6`:
    c12 + c13 + m14 + m15 + m16 = 0 →
    c12 + c23 + m24 + m25 + m26 = 0 →
    c13 + c23 + m34 + m35 + m36 = 0 →
    m14 + m24 + m34 + p45 + p46 = 0 →
    m15 + m25 + m35 + p45 + p56 = 0 →
    m16 + m26 + m36 + p46 + p56 = 0 →
    -- `P(E(s, t)) = -(∑ m_{ij})(t - s)^2 ≠ 0`:
    m14 + m15 + m16 + m24 + m25 + m26 + m34 + m35 + m36 ≠ 0 →
    -- `P(V_j) = r_j * P(V_1)` (`r_j` may be zero):
    (∃ r1 r2 r3 : L,
      aeval (pureV u w v 1) (quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56) =
        C r1 * aeval (pureV u w v 0) (quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56) ∧
      aeval (pureV u w v 2) (quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56) =
        C r2 * aeval (pureV u w v 0) (quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56) ∧
      aeval (pureV u w v 3) (quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56) =
        C r3 * aeval (pureV u w v 0) (quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56)) →
    False

/-- Unconditional proof of `Lemma151Cert` from `CubeTypeO2ResidualD2Lemma151Cert`. -/
theorem lemma151Cert (L : Type*) [Field L] [CharZero L] : Lemma151Cert L :=
  lemma151_mvpoly_false

/-! ## Section 3: Lemma 15.2 — Singular `w = 0` polynomial invariants -/

/-- **Lemma 15.2** (`docs/conjectures/o2-rds-astra.md` §15.2):
When `w = 0`, `u + v = 1`, `u ≠ 0`, `v ≠ 0`, any polynomial `N : MvPolynomial (Fin 6) L` with
`N(V₁) = N(V₂) = N(V₃) = N(V₄)` satisfies `∃ f : Polynomial L, N = Polynomial.aeval (linForm6 (pureL u 0 v)) f`. -/
theorem w_zero_poly_invariant {u v : L} (hu : u ≠ 0) (hv : v ≠ 0)
    {N : MvPolynomial (Fin 6) L}
    (h01 : aeval (pureV u 0 v 0) N = aeval (pureV u 0 v 1) N)
    (h02 : aeval (pureV u 0 v 0) N = aeval (pureV u 0 v 2) N)
    (h03 : aeval (pureV u 0 v 0) N = aeval (pureV u 0 v 3) N) :
    ∃ f : Polynomial L, N = Polynomial.aeval (linForm6 (pureL u 0 v)) f := by
  -- Change coordinates via the invertible linear map `Φ`:
  -- `Y_0 = Z_0, Y_1 = Z_1, Y_2 = Z_2, Y_3 = u⁻¹ (Z_3 + u v Z_1 - v Z_5), Y_4 = Z_4, Y_5 = Z_5`,
  -- so `linForm6 (pureL u 0 v) = -u v Y_1 + u Y_3 + v Y_5` becomes `Z_3`!
  let Φ : Fin 6 → MvPolynomial (Fin 6) L :=
    ![X 0, X 1, X 2, C u⁻¹ * (X 3 + C (u * v) * X 1 - C v * X 5), X 4, X 5]
  let Φinv : Fin 6 → MvPolynomial (Fin 6) L :=
    ![X 0, X 1, X 2, linForm6 (pureL u 0 v), X 4, X 5]
  have hui : (C u * C u⁻¹ : MvPolynomial (Fin 6) L) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hu, map_one]
  have hΦ_inv : ∀ F : MvPolynomial (Fin 6) L, aeval Φinv (aeval Φ F) = F := fun F => by
    rw [aeval_aeval_eq]
    have hfun : (fun i : Fin 6 => aeval Φinv (Φ i)) = X := by
      funext i; fin_cases i
      · simp [Φ, Φinv]
      · simp [Φ, Φinv]
      · simp [Φ, Φinv]
      · change aeval Φinv (C u⁻¹ * (X 3 + C (u * v) * X 1 - C v * X 5)) = X 3
        simp only [Φinv, linForm6, pureL, Fin.sum_univ_six, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, map_add, map_mul, map_sub, map_neg, map_zero,
          aeval_C, aeval_X, MvPolynomial.algebraMap_eq, zero_mul, mul_zero, add_zero, zero_add]
        linear_combination X 3 * hui
      · simp [Φ, Φinv]
      · simp [Φ, Φinv]
    rw [hfun, aeval_X_left_apply]
  set M := aeval Φ N
  -- Show `pderiv i M = 0` for `i ∈ {0, 1, 2, 4, 5}`!
  -- First, from `N(V₁) = N(V₂)` (`V₂` omits `X 1, X 2`): `∂₂ N = 0` and `(∂₁ + u ∂₅) N = 0`!
  -- From `N(V₃) = N(V₄)` (`V₃` omits `X 2, X 4`): `∂₀ N = 0` and `(∂₁ + v ∂₃) N = 0`!
  have hpd_chain : ∀ (V : Fin 6 → MvPolynomial (Fin 6) L) (j : Fin 6) (F : MvPolynomial (Fin 6) L),
      pderiv j (aeval V F) = ∑ i : Fin 6, aeval V (pderiv i F) * pderiv j (V i) := by
    intro V j F
    induction F using MvPolynomial.induction_on with
    | C c => simp
    | add a b ha hb => simp only [map_add, ha, hb, add_mul, Finset.sum_add_distrib]
    | mul_X a k ha =>
      simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, ha]
      have h1 : ∑ i : Fin 6, aeval V a * aeval V (pderiv i (X k : MvPolynomial (Fin 6) L)) * pderiv j (V i) =
          aeval V a * pderiv j (V k) := by
        rw [Finset.sum_eq_single k]
        · simp [pderiv_X, Pi.single_eq_same]
        · intro i _ hik; simp [pderiv_X, Pi.single_eq_of_ne hik.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have h2 : ∑ i : Fin 6, V k * aeval V (pderiv i a) * pderiv j (V i) =
          V k * ∑ i : Fin 6, aeval V (pderiv i a) * pderiv j (V i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      simp only [map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib]
      rw [h1, h2]
  have hV0_inj := aeval_pureV0_injective (u := u) (w := (0 : L)) hv
  -- `pderiv 2 (N(V₁)) = pderiv 2 (N(V₂)) = 0` ⇒ `pderiv 2 N = 0`
  have hpd2_N : pderiv (2 : Fin 6) N = 0 := by
    have h1 := congrArg (pderiv (2 : Fin 6)) h01
    have hR : pderiv (2 : Fin 6) (aeval (pureV u 0 v 1) N) = 0 := by
      rw [hpd_chain]; exact Finset.sum_eq_zero fun i _ => by fin_cases i <;> simp [pureV, pderiv_X]
    have hL : pderiv (2 : Fin 6) (aeval (pureV u 0 v 0) N) = aeval (pureV u 0 v 0) (pderiv 2 N) := by
      rw [hpd_chain, Finset.sum_eq_single (2 : Fin 6)]
      · simp [pureV, pderiv_X]
      · intro i _ hi; fin_cases i <;> simp [pureV, pderiv_X] at hi ⊢
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hL, hR] at h1; exact hV0_inj (h1.trans (map_zero _).symm)
  -- `pderiv 1 (N(V₁)) = pderiv 1 (N(V₂)) = 0` ⇒ `pderiv 1 N + C u * pderiv 5 N = 0`
  have hpd15_N : pderiv (1 : Fin 6) N + C u * pderiv (5 : Fin 6) N = 0 := by
    have h1 := congrArg (pderiv (1 : Fin 6)) h01
    have hR : pderiv (1 : Fin 6) (aeval (pureV u 0 v 1) N) = 0 := by
      rw [hpd_chain]; exact Finset.sum_eq_zero fun i _ => by fin_cases i <;> simp [pureV, pderiv_X]
    have hL : pderiv (1 : Fin 6) (aeval (pureV u 0 v 0) N) =
        aeval (pureV u 0 v 0) (pderiv 1 N + C u * pderiv 5 N) := by
      rw [hpd_chain, Fin.sum_univ_six, map_add, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
      have h0 : pderiv (1 : Fin 6) (pureV u 0 v 0 0) = 0 := by simp [pureV, pderiv_X]
      have h1' : pderiv (1 : Fin 6) (pureV u 0 v 0 1) = 1 := by simp [pureV, pderiv_X]
      have h2 : pderiv (1 : Fin 6) (pureV u 0 v 0 2) = 0 := by simp [pureV, pderiv_X]
      have h3 : pderiv (1 : Fin 6) (pureV u 0 v 0 3) = 0 := by simp [pureV, pderiv_X]
      have h4 : pderiv (1 : Fin 6) (pureV u 0 v 0 4) = 0 := by simp [pureV, pderiv_X]
      have h5 : pderiv (1 : Fin 6) (pureV u 0 v 0 5) = C u := by simp [pureV, pderiv_X]
      rw [h0, h1', h2, h3, h4, h5]; ring
    rw [hL, hR] at h1; exact hV0_inj (h1.trans (map_zero _).symm)
  -- `V₄` is invertible (`u ≠ 0`)! Construct its explicit right inverse:
  have hV3_inj : Function.Injective (aeval (pureV u 0 v 3) : MvPolynomial (Fin 6) L →ₐ[L] MvPolynomial (Fin 6) L) := by
    let σ3 : Fin 6 → MvPolynomial (Fin 6) L :=
      ![C u⁻¹ * (X 3 - C v * X 1), C u⁻¹ * (X 4 - C v * X 2), X 0,
        C u⁻¹ * (X 5 - C v * X 2), X 1, X 2]
    have hcomp : ∀ i : Fin 6, aeval σ3 (pureV u 0 v 3 i) = X i := by
      intro i; fin_cases i
      · simp [pureV, σ3]
      · simp [pureV, σ3]
      · simp [pureV, σ3]
      · change aeval σ3 (C u * X 0 + C 0 * X 2 + C v * X 4) = X 3
        simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, σ3, MvPolynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, zero_mul, add_zero]
        linear_combination (X 3 - C v * X 1) * hui
      · change aeval σ3 (C u * X 1 + C 0 * X 2 + C v * X 5) = X 4
        simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, σ3, MvPolynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, zero_mul, add_zero]
        linear_combination (X 4 - C v * X 2) * hui
      · change aeval σ3 (C u * X 3 + C 0 * X 4 + C v * X 5) = X 5
        simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, σ3, MvPolynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, zero_mul, add_zero]
        linear_combination (X 5 - C v * X 2) * hui
    intro P Q hPQ
    have h1 := congrArg (aeval σ3) hPQ
    rw [aeval_aeval_eq, aeval_aeval_eq] at h1
    have hfun : (fun i : Fin 6 => aeval σ3 (pureV u 0 v 3 i)) = X := funext hcomp
    rwa [hfun, aeval_X_left_apply, aeval_X_left_apply] at h1
  have h23 : aeval (pureV u 0 v 3) N = aeval (pureV u 0 v 2) N := h03.symm.trans h02
  -- `pderiv 2 (N(V₄)) = pderiv 2 (N(V₃)) = 0` ⇒ `pderiv 0 N = 0`
  have hpd0_N : pderiv (0 : Fin 6) N = 0 := by
    have h1 := congrArg (pderiv (2 : Fin 6)) h23
    have hR : pderiv (2 : Fin 6) (aeval (pureV u 0 v 2) N) = 0 := by
      rw [hpd_chain]; exact Finset.sum_eq_zero fun i _ => by fin_cases i <;> simp [pureV, pderiv_X]
    have hL : pderiv (2 : Fin 6) (aeval (pureV u 0 v 3) N) = aeval (pureV u 0 v 3) (pderiv 0 N) := by
      rw [hpd_chain, Finset.sum_eq_single (0 : Fin 6)]
      · simp [pureV, pderiv_X]
      · intro i _ hi; fin_cases i <;> simp [pureV, pderiv_X] at hi ⊢
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hL, hR] at h1; exact hV3_inj (h1.trans (map_zero _).symm)
  -- `pderiv 4 (N(V₄)) = pderiv 4 (N(V₃)) = 0` ⇒ `pderiv 1 N + C v * pderiv 3 N = 0`
  have hpd13_N : pderiv (1 : Fin 6) N + C v * pderiv (3 : Fin 6) N = 0 := by
    have h1 := congrArg (pderiv (4 : Fin 6)) h23
    have hR : pderiv (4 : Fin 6) (aeval (pureV u 0 v 2) N) = 0 := by
      rw [hpd_chain]; exact Finset.sum_eq_zero fun i _ => by fin_cases i <;> simp [pureV, pderiv_X]
    have hL : pderiv (4 : Fin 6) (aeval (pureV u 0 v 3) N) =
        aeval (pureV u 0 v 3) (pderiv 1 N + C v * pderiv 3 N) := by
      rw [hpd_chain, Fin.sum_univ_six, map_add, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
      have h0 : pderiv (4 : Fin 6) (pureV u 0 v 3 0) = 0 := by simp [pureV, pderiv_X]
      have h1' : pderiv (4 : Fin 6) (pureV u 0 v 3 1) = 1 := by simp [pureV, pderiv_X]
      have h2 : pderiv (4 : Fin 6) (pureV u 0 v 3 2) = 0 := by simp [pureV, pderiv_X]
      have h3 : pderiv (4 : Fin 6) (pureV u 0 v 3 3) = C v := by simp [pureV, pderiv_X]
      have h4 : pderiv (4 : Fin 6) (pureV u 0 v 3 4) = 0 := by simp [pureV, pderiv_X]
      have h5 : pderiv (4 : Fin 6) (pureV u 0 v 3 5) = 0 := by simp [pureV, pderiv_X]
      rw [h0, h1', h2, h3, h4, h5]; ring
    rw [hL, hR] at h1; exact hV3_inj (h1.trans (map_zero _).symm)
  -- Compute `pderiv k M = 0` for `k ∈ {0, 1, 2, 5}` from `hpd0_N, hpd2_N, hpd13_N, hpd15_N`!
  have hpdM_0 : pderiv (0 : Fin 6) M = 0 := by
    rw [hpd_chain, Finset.sum_eq_single (0 : Fin 6)]
    · rw [hpd0_N, map_zero, zero_mul]
    · intro i _ hi; fin_cases i <;> simp [Φ, pderiv_X] at hi ⊢
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hpdM_2 : pderiv (2 : Fin 6) M = 0 := by
    rw [hpd_chain, Finset.sum_eq_single (2 : Fin 6)]
    · rw [hpd2_N, map_zero, zero_mul]
    · intro i _ hi; fin_cases i <;> simp [Φ, pderiv_X] at hi ⊢
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hpdM_1 : pderiv (1 : Fin 6) M = 0 := by
    rw [hpd_chain, Fin.sum_univ_six]
    have h1 : aeval Φ (pderiv 1 N + C v * pderiv 3 N) = 0 := by rw [hpd13_N, map_zero]
    simp only [map_add, map_mul, aeval_C, MvPolynomial.algebraMap_eq] at h1
    have h0 : pderiv (1 : Fin 6) (Φ 0) = 0 := by simp [Φ, pderiv_X]
    have h1' : pderiv (1 : Fin 6) (Φ 1) = 1 := by simp [Φ, pderiv_X]
    have h2 : pderiv (1 : Fin 6) (Φ 2) = 0 := by simp [Φ, pderiv_X]
    have h3 : pderiv (1 : Fin 6) (Φ 3) = C u⁻¹ * C (u * v) := by simp [Φ, pderiv_X]
    have h4 : pderiv (1 : Fin 6) (Φ 4) = 0 := by simp [Φ, pderiv_X]
    have h5 : pderiv (1 : Fin 6) (Φ 5) = 0 := by simp [Φ, pderiv_X]
    rw [h0, h1', h2, h3, h4, h5, map_mul]
    linear_combination h1 + C v * aeval Φ (pderiv 3 N) * hui
  have hpdM_5 : pderiv (5 : Fin 6) M = 0 := by
    rw [hpd_chain, Fin.sum_univ_six]
    have h13 : aeval Φ (pderiv 1 N + C v * pderiv 3 N) = 0 := by rw [hpd13_N, map_zero]
    have h15 : aeval Φ (pderiv 1 N + C u * pderiv 5 N) = 0 := by rw [hpd15_N, map_zero]
    simp only [map_add, map_mul, aeval_C, MvPolynomial.algebraMap_eq] at h13 h15
    have h0 : pderiv (5 : Fin 6) (Φ 0) = 0 := by simp [Φ, pderiv_X]
    have h1' : pderiv (5 : Fin 6) (Φ 1) = 0 := by simp [Φ, pderiv_X]
    have h2 : pderiv (5 : Fin 6) (Φ 2) = 0 := by simp [Φ, pderiv_X]
    have h3 : pderiv (5 : Fin 6) (Φ 3) = -(C u⁻¹ * C v) := by simp [Φ, pderiv_X]
    have h4 : pderiv (5 : Fin 6) (Φ 4) = 0 := by simp [Φ, pderiv_X]
    have h5 : pderiv (5 : Fin 6) (Φ 5) = 1 := by simp [Φ, pderiv_X]
    rw [h0, h1', h2, h3, h4, h5]
    linear_combination C u⁻¹ * (h15 - h13) - aeval Φ (pderiv 5 N) * hui
  -- In `CharZero L`, `pderiv k M = 0` ⇒ `M.degreeOf k = 0`!
  have hdeg_zero_of_pderiv : ∀ (k : Fin 6) (P : MvPolynomial (Fin 6) L), pderiv k P = 0 → P.degreeOf k = 0 := by
    intro k P hpd
    refine Nat.eq_zero_of_le_zero ?_
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm => Nat.le_zero.mpr ?_
    by_contra hpos
    have hm_pos : 0 < m k := Nat.pos_of_ne_zero (by omega)
    let m' : Fin 6 →₀ ℕ := m - Finsupp.single k 1
    have hm_eq : m' + Finsupp.single k 1 = m := by
      ext j; by_cases hj : j = k
      · subst hj; simp [m', Finsupp.tsub_apply]; omega
      · simp [m', Finsupp.tsub_apply, hj]
    have hc := congrArg (fun F : MvPolynomial (Fin 6) L => F.coeff m') hpd
    rw [coeff_pderiv, hm_eq] at hc
    change P.coeff m * ((m' k : L) + 1) = 0 at hc
    have hcast : ((m' k : L) + 1) ≠ 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    exact (mem_support_iff.mp hm) ((mul_eq_zero.mp hc).resolve_right hcast)
  have hM_d0 := hdeg_zero_of_pderiv 0 M hpdM_0
  have hM_d1 := hdeg_zero_of_pderiv 1 M hpdM_1
  have hM_d2 := hdeg_zero_of_pderiv 2 M hpdM_2
  have hM_d5 := hdeg_zero_of_pderiv 5 M hpdM_5
  -- Now `M` depends ONLY on `X 3` (`L`) and `X 4` (`Y_5`)!
  -- Compare `M(Φinv ∘ V₁) = M(Φinv ∘ V₃)` (from `h02`):
  -- On `V₁`: `X 3 ↦ u² a + u v d + v² h`, `X 4 ↦ u a + v e` (`e = X 4` is private to `V₁`!)
  -- On `V₃`: `X 3 ↦ u² a + u v d + v² h`, `X 4 ↦ u b + v h` (NO `e = X 4`!)
  -- Differentiate w.r.t. `X 4` (`e`): `v * (pderiv 4 M)(...) = 0` ⇒ `pderiv 4 M = 0`!
  have hM_02 : aeval (fun i => aeval (pureV u 0 v 0) (Φinv i)) M =
      aeval (fun i => aeval (pureV u 0 v 2) (Φinv i)) M := by
    rw [← aeval_aeval_eq, ← aeval_aeval_eq]; simp only [M, hΦ_inv]; exact h02
  have hM_d4 : M.degreeOf 4 = 0 := by
    apply hdeg_zero_of_pderiv 4 M
    have hd := congrArg (pderiv (4 : Fin 6)) hM_02
    have hR : pderiv (4 : Fin 6) (aeval (fun i => aeval (pureV u 0 v 2) (Φinv i)) M) = 0 := by
      rw [hpd_chain, Fin.sum_univ_six]
      simp only [hpdM_0, hpdM_1, hpdM_2, hpdM_5, map_zero, zero_mul, add_zero, zero_add]
      have h3 : pderiv (4 : Fin 6) (aeval (pureV u 0 v 2) (Φinv 3)) = 0 := by
        change pderiv (4 : Fin 6) (aeval (pureV u 0 v 2) (linForm6 (pureL u 0 v))) = 0
        rw [aeval_pureV_linForm6, pullLin6_pureL]
        simp [linForm6, Fin.sum_univ_six, pderiv_X]
      have h4 : pderiv (4 : Fin 6) (aeval (pureV u 0 v 2) (Φinv 4)) = 0 := by
        simp [Φinv, pureV, pderiv_X]
      rw [h3, h4, mul_zero, mul_zero, add_zero]
    have hL : pderiv (4 : Fin 6) (aeval (fun i => aeval (pureV u 0 v 0) (Φinv i)) M) =
        C v * aeval (fun i => aeval (pureV u 0 v 0) (Φinv i)) (pderiv 4 M) := by
      rw [hpd_chain, Fin.sum_univ_six]
      simp only [hpdM_0, hpdM_1, hpdM_2, hpdM_5, map_zero, zero_mul, add_zero, zero_add]
      have h3 : pderiv (4 : Fin 6) (aeval (pureV u 0 v 0) (Φinv 3)) = 0 := by
        change pderiv (4 : Fin 6) (aeval (pureV u 0 v 0) (linForm6 (pureL u 0 v))) = 0
        rw [aeval_pureV_linForm6, pullLin6_pureL]
        simp [linForm6, Fin.sum_univ_six, pderiv_X]
      have h4 : pderiv (4 : Fin 6) (aeval (pureV u 0 v 0) (Φinv 4)) = C v := by
        simp [Φinv, pureV, pderiv_X, pderiv_C]
      rw [h3, h4, mul_zero, zero_add, mul_comm]
    rw [hL, hR] at hd
    have hzero := (mul_eq_zero.mp hd).resolve_left (C_ne_zero.mpr hv)
    -- `aeval (fun i => aeval (pureV 0) (Φinv i))` is injective (composition of `aeval Φinv` and `aeval (pureV 0)`)!
    have h0_eq : aeval (pureV u 0 v 0) (aeval Φinv (pderiv 4 M)) = 0 := by
      rwa [aeval_aeval_eq]
    have h1_eq : aeval Φinv (pderiv 4 M) = 0 := hV0_inj (h0_eq.trans (map_zero _).symm)
    have h2_eq := congrArg (aeval Φ) h1_eq
    have hΦinv_Φ : ∀ F : MvPolynomial (Fin 6) L, aeval Φ (aeval Φinv F) = F := fun F => by
      rw [aeval_aeval_eq]
      have hfun : (fun i : Fin 6 => aeval Φ (Φinv i)) = X := by
        funext i; fin_cases i
        · simp [Φ, Φinv]
        · simp [Φ, Φinv]
        · simp [Φ, Φinv]
        · change aeval Φ (linForm6 (pureL u 0 v)) = X 3
          simp only [Φ, linForm6, pureL, Fin.sum_univ_six, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, map_add, map_mul, map_sub, map_neg, map_zero,
            aeval_C, aeval_X, MvPolynomial.algebraMap_eq, zero_mul, mul_zero, add_zero, zero_add]
          linear_combination (X 3 + C u * C v * X 1 - C v * X 5) * hui
        · simp [Φ, Φinv]
        · simp [Φ, Φinv]
      rw [hfun, aeval_X_left_apply]
    rwa [hΦinv_Φ, map_zero] at h2_eq
  -- Now `M` depends ONLY on `X 3` (`degreeOf k = 0` for all `k ≠ 3`)!
  -- Thus `M = Polynomial.aeval (X 3) f` for `f = aeval (Pi.single 3 Polynomial.X) M`,
  -- and `N = aeval Φinv M = Polynomial.aeval (linForm6 (pureL u 0 v)) f`!
  let f : Polynomial L := aeval (Pi.single (3 : Fin 6) (Polynomial.X : Polynomial L)) M
  have hM_uni : M = Polynomial.aeval (X 3 : MvPolynomial (Fin 6) L) f := by
    have hcomp : ∀ P : MvPolynomial (Fin 6) L,
        Polynomial.aeval (X 3 : MvPolynomial (Fin 6) L) (aeval (Pi.single (3 : Fin 6) (Polynomial.X : Polynomial L)) P) =
        aeval (Pi.single (3 : Fin 6) (X 3 : MvPolynomial (Fin 6) L)) P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a j ha =>
        by_cases hj : j = 3
        · subst hj; simp [ha]
        · simp [ha, Pi.single_apply, hj]
    rw [hcomp M]
    conv_lhs => rw [M.as_sum]
    conv_rhs => rw [M.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [aeval_monomial, monomial_eq, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    refine congrArg (C (M.coeff d) * ·) (Finset.prod_congr rfl fun i _ => ?_)
    have hnot : ∀ r : Fin 6, r ≠ 3 → d r = 0 := fun r hr => by
      have hdeg : M.degreeOf r = 0 := by
        fin_cases r
        · exact hM_d0
        · exact hM_d1
        · exact hM_d2
        · exact absurd rfl hr
        · exact hM_d4
        · exact hM_d5
      exact Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support r hd).trans hdeg.le)
    by_cases hi : i = 3
    · subst hi; simp
    · rw [hnot i hi, pow_zero, pow_zero]
  refine ⟨f, ?_⟩
  have hN_eq : N = aeval Φinv M := (hΦ_inv N).symm
  rw [hN_eq, hM_uni]
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial k a => simp [Φinv]

/-! ## Section 4: Lemma 15.3 — Quadratic and cubic obstruction over a quadratic pivot -/

/-- Helper: if `F : MvPolynomial (Fin 6) L` has `IsHomogeneous d` and `F = A * B` with `A, B ≠ 0`,
then for `d = 2` and `¬ IsUnit A`, `¬ IsUnit B`, both `A` and `B` are `linForm6`. -/
private theorem exists_linForm6_mul_of_reducible_homog2 {P : MvPolynomial (Fin 6) L}
    (hP_hom : P.IsHomogeneous 2) (hP_ne : P ≠ 0) (hred : ¬ Irreducible P) :
    ∃ h t : Fin 6 → L, h ≠ 0 ∧ t ≠ 0 ∧ P = linForm6 h * linForm6 t := by
  have hP_deg : P.totalDegree = 2 := hP_hom.totalDegree hP_ne
  have hP_nu : ¬ IsUnit P := fun hu => by
    obtain ⟨u, hu'⟩ := hu
    have hd := totalDegree_mul_of_isDomain hP_ne (Units.ne_zero u⁻¹)
    rw [← hu', Units.mul_inv, totalDegree_one, hu', hP_deg] at hd; omega
  have hfac : ∃ A B : MvPolynomial (Fin 6) L, P = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
    by_contra h; push Not at h
    exact hred ⟨hP_nu, fun A B hAB => by
      by_cases hA : IsUnit A
      · exact Or.inl hA
      · exact Or.inr (h A B hAB hA)⟩
  obtain ⟨A, B, hAB, hAnu, hBnu⟩ := hfac
  have hA_ne : A ≠ 0 := left_ne_zero_of_mul (hAB ▸ hP_ne)
  have hB_ne : B ≠ 0 := right_ne_zero_of_mul (hAB ▸ hP_ne)
  have hconst_unit : ∀ F : MvPolynomial (Fin 6) L, F ≠ 0 → F.totalDegree = 0 → IsUnit F := fun F hF0 hFd => by
    have hFC : F = C (F.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hFd
    have hc0 : F.coeff 0 ≠ 0 := fun h => hF0 (by rw [hFC, h, map_zero])
    rw [hFC]; exact (isUnit_iff_ne_zero.mpr hc0).map C
  have hAd_pos : 0 < A.totalDegree := Nat.pos_of_ne_zero fun h => hAnu (hconst_unit A hA_ne h)
  have hBd_pos : 0 < B.totalDegree := Nat.pos_of_ne_zero fun h => hBnu (hconst_unit B hB_ne h)
  have hdeg_sum := totalDegree_mul_of_isDomain hA_ne hB_ne
  rw [← hAB, hP_deg] at hdeg_sum
  have hAd : A.totalDegree = 1 := by omega
  have hBd : B.totalDegree = 1 := by omega
  have hA_c0 : A.coeff 0 = 0 := by
    by_contra hA0
    have hB_c0 : B.coeff 0 = 0 := by
      by_contra hB0
      have hc0 : P.coeff 0 = A.coeff 0 * B.coeff 0 := by
        have h := congrArg (MvPolynomial.eval (0 : Fin 6 → L)) hAB
        rw [map_mul, eval_zero] at h
        simpa [constantCoeff_eq] using h
      have hP0 : P.coeff 0 = 0 := by
        by_contra hne
        have := hP_hom hne; simp [Finsupp.weight_apply] at this
      exact mul_ne_zero hA0 hB0 (hc0.symm.trans hP0)
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hB_ne
    have hle : Finsupp.weight 1 m ≤ 1 := by
      have := weight_one_le_totalDegree hm; omega
    have hne0 : Finsupp.weight 1 m ≠ 0 := fun h0 => by
      have hm0 : m = 0 := eq_zero_of_weight_one_eq_zero h0
      rw [hm0] at hm; exact (mem_support_iff.mp hm) hB_c0
    have hm1 : Finsupp.weight 1 m = 1 := by omega
    have hPm : P.coeff m = A.coeff 0 * B.coeff m := by
      rw [hAB, coeff_mul, Finset.sum_eq_single (0, m)]
      · intro p hp hne
        have hps := Finset.mem_antidiagonal.mp hp
        have hw : Finsupp.weight 1 p.1 + Finsupp.weight 1 p.2 = 1 := by
          rw [← map_add, hps, hm1]
        by_cases hp1 : p.1 = 0
        · rw [hp1, zero_add] at hps; exact absurd (Prod.ext hp1 hps) hne
        · have hw1 : 0 < Finsupp.weight 1 p.1 := Nat.pos_of_ne_zero fun h0 => hp1 (eq_zero_of_weight_one_eq_zero h0)
          have hp2 : p.2 = 0 := eq_zero_of_weight_one_eq_zero (by omega)
          rw [hp2, hB_c0, mul_zero]
      · intro h; exact absurd (by simp [Finset.mem_antidiagonal]) h
    have hPm0 : P.coeff m = 0 := by
      by_contra hne; have := hP_hom hne; omega
    exact mul_ne_zero hA0 (mem_support_iff.mp hm) (hPm.symm.trans hPm0)
  have hB_c0 : B.coeff 0 = 0 := by
    by_contra hB0
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hA_ne
    have hle : Finsupp.weight 1 m ≤ 1 := by
      have := weight_one_le_totalDegree hm; omega
    have hne0 : Finsupp.weight 1 m ≠ 0 := fun h0 => by
      have hm0 : m = 0 := eq_zero_of_weight_one_eq_zero h0
      rw [hm0] at hm; exact (mem_support_iff.mp hm) hA_c0
    have hm1 : Finsupp.weight 1 m = 1 := by omega
    have hPm : P.coeff m = A.coeff m * B.coeff 0 := by
      rw [hAB, coeff_mul, Finset.sum_eq_single (m, 0)]
      · intro p hp hne
        have hps := Finset.mem_antidiagonal.mp hp
        have hw : Finsupp.weight 1 p.1 + Finsupp.weight 1 p.2 = 1 := by rw [← map_add, hps, hm1]
        by_cases hp2 : p.2 = 0
        · rw [hp2, add_zero] at hps; exact absurd (Prod.ext hps hp2) hne
        · have hw2 : 0 < Finsupp.weight 1 p.2 := Nat.pos_of_ne_zero fun h0 => hp2 (eq_zero_of_weight_one_eq_zero h0)
          have hp1 : p.1 = 0 := eq_zero_of_weight_one_eq_zero (by omega)
          rw [hp1, hA_c0, zero_mul]
      · intro h; exact absurd (by simp [Finset.mem_antidiagonal]) h
    have hPm0 : P.coeff m = 0 := by
      by_contra hne; have := hP_hom hne; omega
    exact mul_ne_zero (mem_support_iff.mp hm) hB0 (hPm.symm.trans hPm0)
  have hA_hom : A.IsHomogeneous 1 := by
    intro m hm
    have hle : Finsupp.weight 1 m ≤ 1 := by
      have := weight_one_le_totalDegree (mem_support_iff.mpr hm); omega
    have hne0 : Finsupp.weight 1 m ≠ 0 := fun h0 => hm (by rw [eq_zero_of_weight_one_eq_zero h0]; exact hA_c0)
    omega
  have hB_hom : B.IsHomogeneous 1 := by
    intro m hm
    have hle : Finsupp.weight 1 m ≤ 1 := by
      have := weight_one_le_totalDegree (mem_support_iff.mpr hm); omega
    have hne0 : Finsupp.weight 1 m ≠ 0 := fun h0 => hm (by rw [eq_zero_of_weight_one_eq_zero h0]; exact hB_c0)
    omega
  refine ⟨fun i => A.coeff (Finsupp.single i 1), fun i => B.coeff (Finsupp.single i 1), ?_, ?_, ?_⟩
  · intro hz; exact hA_ne (by rw [homog1_eq_linForm6 hA_hom, hz]; simp [linForm6])
  · intro hz; exact hB_ne (by rw [homog1_eq_linForm6 hB_hom, hz]; simp [linForm6])
  · rw [hAB, ← homog1_eq_linForm6 hA_hom, ← homog1_eq_linForm6 hB_hom]

/-- Helper: a squarefree quadratic `P` with `B_P(τ, -) = 0` that is independent of at least 3 variables
must be `0` (in characteristic zero). -/
private theorem quadForm15_eq_zero_of_three_deg_zero
    {c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 : L}
    (hp0 : c12 + c13 + m14 + m15 + m16 = 0)
    (hp1 : c12 + c23 + m24 + m25 + m26 = 0)
    (hp2 : c13 + c23 + m34 + m35 + m36 = 0)
    (hp3 : m14 + m24 + m34 + p45 + p46 = 0)
    (hp4 : m15 + m25 + m35 + p45 + p56 = 0)
    (hp5 : m16 + m26 + m36 + p46 + p56 = 0)
    {S : Finset (Fin 6)} (hScard : 3 ≤ S.card)
    (hS : ∀ i ∈ S, (quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56).degreeOf i = 0) :
    m14 + m15 + m16 + m24 + m25 + m26 + m34 + m35 + m36 = 0 := by
  set P := quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
  have h2 : (2 : L) ≠ 0 := by norm_num
  -- For every `i ∈ S`, every pair coefficient involving `i` is `0`!
  -- Let `A : Fin 6 → Fin 6 → L` be the symmetric matrix of `P` (`A i i = 0`, `A i j = coeff (single i 1 + single j 1)`).
  -- If `i ∈ S`, `A i j = 0` for all `j`. Thus `A` is supported on `Sᶜ × Sᶜ` with `|Sᶜ| ≤ 3`.
  -- For any `a, b, c` covering `Sᶜ`: `A a b + A a c = 0`, `A a b + A b c = 0`, `A a c + A b c = 0` ⇒ all 0!
  have hzero_coeff : ∀ (i j : Fin 6), i < j → (i ∈ S ∨ j ∈ S) →
      P.coeff (Finsupp.single i 1 + Finsupp.single j 1) = 0 := by
    intro i j hij hmem
    by_contra hne
    have hms := mem_support_iff.mpr hne
    rcases hmem with hi | hj
    · have hle := (le_degreeOf_of_mem_support i hms).trans (hS i hi).le
      simp [Finsupp.single_apply, ne_of_lt hij] at hle
    · have hle := (le_degreeOf_of_mem_support j hms).trans (hS j hj).le
      simp [Finsupp.single_apply, ne_of_gt hij] at hle
  -- Define symmetric lookup `M : Fin 6 → Fin 6 → L`
  let M : Fin 6 → Fin 6 → L := fun i j =>
    if i < j then P.coeff (Finsupp.single i 1 + Finsupp.single j 1)
    else if j < i then P.coeff (Finsupp.single j 1 + Finsupp.single i 1)
    else 0
  have hM_symm : ∀ i j, M i j = M j i := fun i j => by
    dsimp only [M]
    by_cases h1 : i < j
    · rw [if_pos h1, if_neg (not_lt.mpr h1.le), if_pos h1]
    · by_cases h2 : j < i
      · rw [if_neg h1, if_pos h2, if_pos h2]
      · have : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        subst this; simp
  have hM_diag : ∀ i, M i i = 0 := fun i => by simp [M]
  have hM_S : ∀ i j, i ∈ S ∨ j ∈ S → M i j = 0 := fun i j hmem => by
    dsimp only [M]
    split_ifs with h1 h2
    · exact hzero_coeff i j h1 hmem
    · exact hzero_coeff j i h2 hmem.symm
    · rfl
  have hM_eq : ∀ i j : Fin 6, i < j →
      M i j = eval (Pi.single i (1 : L) + Pi.single j 1) P := by
    intro i j hij
    dsimp only [M]; rw [if_pos hij]
    exact coeff_quadForm15_pair_eq_eval c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 hij
  have h01 : M 0 1 = c12 := by rw [hM_eq 0 1 (by decide)]; simp [P, quadForm15]
  have h02 : M 0 2 = c13 := by rw [hM_eq 0 2 (by decide)]; simp [P, quadForm15]
  have h03 : M 0 3 = m14 := by rw [hM_eq 0 3 (by decide)]; simp [P, quadForm15]
  have h04 : M 0 4 = m15 := by rw [hM_eq 0 4 (by decide)]; simp [P, quadForm15]
  have h05 : M 0 5 = m16 := by rw [hM_eq 0 5 (by decide)]; simp [P, quadForm15]
  have h12 : M 1 2 = c23 := by rw [hM_eq 1 2 (by decide)]; simp [P, quadForm15]
  have h13 : M 1 3 = m24 := by rw [hM_eq 1 3 (by decide)]; simp [P, quadForm15]
  have h14 : M 1 4 = m25 := by rw [hM_eq 1 4 (by decide)]; simp [P, quadForm15]
  have h15 : M 1 5 = m26 := by rw [hM_eq 1 5 (by decide)]; simp [P, quadForm15]
  have h23 : M 2 3 = m34 := by rw [hM_eq 2 3 (by decide)]; simp [P, quadForm15]
  have h24 : M 2 4 = m35 := by rw [hM_eq 2 4 (by decide)]; simp [P, quadForm15]
  have h25 : M 2 5 = m36 := by rw [hM_eq 2 5 (by decide)]; simp [P, quadForm15]
  have h34 : M 3 4 = p45 := by rw [hM_eq 3 4 (by decide)]; simp [P, quadForm15]
  have h35 : M 3 5 = p46 := by rw [hM_eq 3 5 (by decide)]; simp [P, quadForm15]
  have h45 : M 4 5 = p56 := by rw [hM_eq 4 5 (by decide)]; simp [P, quadForm15]
  have hM_row : ∀ i : Fin 6, ∑ j : Fin 6, M i j = 0 := by
    intro i
    fin_cases i
    · change ∑ j : Fin 6, M 0 j = 0
      rw [Fin.sum_univ_six, hM_diag, h01, h02, h03, h04, h05]; linear_combination hp0
    · change ∑ j : Fin 6, M 1 j = 0
      rw [Fin.sum_univ_six, hM_symm 1 0, hM_diag, h01, h12, h13, h14, h15]; linear_combination hp1
    · change ∑ j : Fin 6, M 2 j = 0
      rw [Fin.sum_univ_six, hM_symm 2 0, hM_symm 2 1, hM_diag, h02, h12, h23, h24, h25]; linear_combination hp2
    · change ∑ j : Fin 6, M 3 j = 0
      rw [Fin.sum_univ_six, hM_symm 3 0, hM_symm 3 1, hM_symm 3 2, hM_diag, h03, h13, h23, h34, h35]; linear_combination hp3
    · change ∑ j : Fin 6, M 4 j = 0
      rw [Fin.sum_univ_six, hM_symm 4 0, hM_symm 4 1, hM_symm 4 2, hM_symm 4 3, hM_diag, h04, h14, h24, h34, h45]; linear_combination hp4
    · change ∑ j : Fin 6, M 5 j = 0
      rw [Fin.sum_univ_six, hM_symm 5 0, hM_symm 5 1, hM_symm 5 2, hM_symm 5 3, hM_symm 5 4, hM_diag, h05, h15, h25, h35, h45]; linear_combination hp5
  -- Now `Sᶜ` has cardinality ≤ 3, so `M i j = 0` for ALL `i, j`!
  have hSc_card : Sᶜ.card ≤ 3 := by
    have := Finset.card_compl S; simp at this; omega
  have hM_all_zero : ∀ i j : Fin 6, M i j = 0 := by
    intro i j
    by_cases hij : i ∈ S ∨ j ∈ S
    · exact hM_S i j hij
    · push Not at hij
      have hi : i ∈ Sᶜ := Finset.mem_compl.mpr hij.1
      have hj : j ∈ Sᶜ := Finset.mem_compl.mpr hij.2
      by_cases heq : i = j
      · subst heq; exact hM_diag i
      · -- `Sᶜ` has at most 3 elements, containing distinct `i, j`, so at most 1 other element `k`!
        have hsum_Sc : ∀ a : Fin 6, ∑ b ∈ Sᶜ, M a b = 0 := fun a => by
          have := hM_row a
          rw [← Finset.sum_subset (Finset.subset_univ Sᶜ)] at this
          · exact this
          · intro b _ hb; exact hM_S a b (Or.inr (Finset.notMem_compl.mp hb))
        by_cases hex : ∃ k ∈ Sᶜ, k ≠ i ∧ k ≠ j
        · obtain ⟨k, hk, hki, hkj⟩ := hex
          have hSc_eq : Sᶜ = {i, j, k} := (Finset.eq_of_subset_of_card_le
            (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
            (by rw [Finset.card_insert_of_notMem (by simp [heq, hki.symm]),
                    Finset.card_insert_of_notMem (by simp [hkj.symm]), Finset.card_singleton]
                exact hSc_card)).symm
          have hri := hsum_Sc i; have hrj := hsum_Sc j; have hrk := hsum_Sc k
          rw [hSc_eq, Finset.sum_insert (by simp [heq, hki.symm]),
              Finset.sum_insert (by simp [hkj.symm]), Finset.sum_singleton] at hri hrj hrk
          rw [hM_diag, zero_add] at hri
          rw [hM_diag, zero_add, hM_symm j i] at hrj
          rw [hM_diag, add_zero, hM_symm k i, hM_symm k j] at hrk
          have h2M : 2 * M i j = 0 := by linear_combination hri + hrj - hrk
          exact (mul_eq_zero.mp h2M).resolve_left h2
        · push Not at hex
          have hSc_eq : Sᶜ = {i, j} := by
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hx; by_contra hnx; push Not at hnx; exact hnx.2 (hex x hx hnx.1)
            · rintro (rfl | rfl) <;> assumption
          have hri := hsum_Sc i
          rw [hSc_eq, Finset.sum_insert (by simp [heq]), Finset.sum_singleton, hM_diag, zero_add] at hri
          exact hri
  -- Finally, `∑ m_{ij} = ∑_{i<3, j≥3} M i j = 0`!
  have hm_eq : m14 + m15 + m16 + m24 + m25 + m26 + m34 + m35 + m36 =
      M 0 3 + M 0 4 + M 0 5 + M 1 3 + M 1 4 + M 1 5 + M 2 3 + M 2 4 + M 2 5 := by
    rw [h03, h04, h05, h13, h14, h15, h23, h24, h25]
  rw [hm_eq]; simp [hM_all_zero]

private theorem linForm6_irreducible (α : Fin 6 → L) (hα : α ≠ 0) : Irreducible (linForm6 α) := by
  have hne : linForm6 α ≠ 0 := fun hz => hα (linForm6_eq_zero_iff.mp hz)
  have hdeg : (linForm6 α).totalDegree = 1 := by
    apply le_antisymm
    · refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
      refine le_trans (totalDegree_mul _ _) ?_; rw [totalDegree_C, zero_add]; exact (totalDegree_X _).le
    · have hex : ∃ i, α i ≠ 0 := by by_contra h; push Not at h; exact hα (funext h)
      obtain ⟨i, hi⟩ := hex
      have hmem : Finsupp.single i 1 ∈ (linForm6 α).support := by
        rw [mem_support_iff]; simp only [linForm6, coeff_sum, coeff_C_mul, coeff_X]
        rw [Finset.sum_eq_single i]
        · simpa using hi
        · intro j _ hji; simp [Finsupp.single_eq_single_iff, hji]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have := le_totalDegree hmem; simpa using this
  have hconst_unit : ∀ F : MvPolynomial (Fin 6) L, F ≠ 0 → F.totalDegree = 0 → IsUnit F := fun F hF0 hFd => by
    have hFC : F = C (F.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hFd
    have hc0 : F.coeff 0 ≠ 0 := fun h => hF0 (by rw [hFC, h, map_zero])
    rw [hFC]; exact (isUnit_iff_ne_zero.mpr hc0).map C
  refine ⟨fun hu' => by
    obtain ⟨u', hu''⟩ := hu'
    have hd := totalDegree_mul_of_isDomain hne (Units.ne_zero u'⁻¹)
    rw [← hu'', Units.mul_inv, totalDegree_one, hu'', hdeg] at hd; omega, fun a b hab => ?_⟩
  have ha_ne : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hne)
  have hb_ne : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hne)
  have hd := totalDegree_mul_of_isDomain ha_ne hb_ne; rw [← hab, hdeg] at hd
  rcases (by omega : a.totalDegree = 0 ∨ b.totalDegree = 0) with ha0 | hb0
  · exact Or.inl (hconst_unit a ha_ne ha0)
  · exact Or.inr (hconst_unit b hb_ne hb0)

private theorem pure_quad_or_cubic_common_factor
    {u w v : L} (hsum : u + w + v = 1) (hu : u ≠ 0) (hv : v ≠ 0)
    {c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 : L}
    (hp0 : c12 + c13 + m14 + m15 + m16 = 0)
    (hp1 : c12 + c23 + m24 + m25 + m26 = 0)
    (hp2 : c13 + c23 + m34 + m35 + m36 = 0)
    (hp3 : m14 + m24 + m34 + p45 + p46 = 0)
    (hp4 : m15 + m25 + m35 + p45 + p56 = 0)
    (hp5 : m16 + m26 + m36 + p46 + p56 = 0)
    (hm_sum : m14 + m15 + m16 + m24 + m25 + m26 + m34 + m35 + m36 ≠ 0)
    {Q : MvPolynomial (Fin 6) L} {d : ℕ} (hd : d = 2 ∨ d = 3)
    (hQ_hom : Q.IsHomogeneous d) (hQ_ma : ∀ i : Fin 6, Q.degreeOf i ≤ 1) (hQ0 : Q ≠ 0)
    (hcr : ∀ i j : Fin 4,
      aeval (pureV u w v i) Q *
        aeval (pureV u w v j) (quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56) =
      aeval (pureV u w v j) Q *
        aeval (pureV u w v i) (quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56))
    (hPQ : ¬ quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 ∣ Q)
    {σ0 : Fin 6 → MvPolynomial (Fin 6) L}
    (hV0_left : ∀ F : MvPolynomial (Fin 6) L, aeval σ0 (aeval (pureV u w v 0) F) = F)
    (hV0_irr_of_irr : ∀ F : MvPolynomial (Fin 6) L, Irreducible F → Irreducible (aeval (pureV u w v 0) F))
    (h t : Fin 6 → L) (hh_ne : h ≠ 0) (ht_ne : t ≠ 0)
    (hP_ht : quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 = linForm6 h * linForm6 t)
    (hdisj : ∀ i : Fin 6, h i * t i = 0)
    (hHQ : linForm6 h ∣ Q) : False := by
  set P := quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
  have hlin_irr := linForm6_irreducible (L := L)
  obtain ⟨N, hQN⟩ := hHQ
  have hN_ne : N ≠ 0 := right_ne_zero_of_mul (hQN ▸ hQ0)
  have hndvd_TN : ¬ linForm6 t ∣ N := fun ⟨R, hR⟩ =>
    hPQ ⟨R, by rw [hQN, hR, hP_ht]; ring⟩
  -- `∑ h i = 0` and `∑ t i = 0` from `B_P(τ, e_i) = 0`!
  have hP_pol_tau : ∀ i : Fin 6, eval (fun k => (1 : L) + (Pi.single i (1 : L) : Fin 6 → L) k) P -
      eval (fun _ => 1) P - eval (Pi.single i 1) P = 0 := by
    intro i; fin_cases i <;>
      (simp [P, quadForm15];
       first | linear_combination hp0 | linear_combination hp1 | linear_combination hp2 |
               linear_combination hp3 | linear_combination hp4 | linear_combination hp5)
  have hht_tau : (∑ i : Fin 6, h i) = 0 ∧ (∑ i : Fin 6, t i) = 0 := by
    have hpol_eq : ∀ i : Fin 6, (∑ k : Fin 6, h k) * t i + (∑ k : Fin 6, t k) * h i = 0 := fun i => by
      have hp := hP_pol_tau i
      rw [hP_ht] at hp
      have h1 : eval (fun _ : Fin 6 => (1 : L)) (linForm6 h) = ∑ k : Fin 6, h k := by simp [linForm6]
      have h2 : eval (fun _ : Fin 6 => (1 : L)) (linForm6 t) = ∑ k : Fin 6, t k := by simp [linForm6]
      have h3 : eval (Pi.single i (1 : L)) (linForm6 h) = h i := by
        simp only [linForm6, map_sum, map_mul, eval_C, eval_X]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have h4 : eval (Pi.single i (1 : L)) (linForm6 t) = t i := by
        simp only [linForm6, map_sum, map_mul, eval_C, eval_X]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have h5 : eval (fun k => (1 : L) + (Pi.single i (1 : L) : Fin 6 → L) k) (linForm6 h) = (∑ k : Fin 6, h k) + h i := by
        simp only [linForm6, map_sum, map_mul, eval_C, eval_X, mul_add, Finset.sum_add_distrib, mul_one]
        congr 1; rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have h6 : eval (fun k => (1 : L) + (Pi.single i (1 : L) : Fin 6 → L) k) (linForm6 t) = (∑ k : Fin 6, t k) + t i := by
        simp only [linForm6, map_sum, map_mul, eval_C, eval_X, mul_add, Finset.sum_add_distrib, mul_one]
        congr 1; rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [map_mul, map_mul, map_mul, h1, h2, h3, h4, h5, h6] at hp
      linear_combination hp
    obtain ⟨i₀, hi₀⟩ : ∃ i, h i ≠ 0 := by by_contra h'; push Not at h'; exact hh_ne (funext h')
    obtain ⟨j₀, hj₀⟩ : ∃ j, t j ≠ 0 := by by_contra h'; push Not at h'; exact ht_ne (funext h')
    have hti₀ : t i₀ = 0 := (mul_eq_zero.mp (hdisj i₀)).resolve_left hi₀
    have hhj₀ : h j₀ = 0 := (mul_eq_zero.mp (hdisj j₀)).resolve_right hj₀
    have hst : ∑ k : Fin 6, t k = 0 := by
      have := hpol_eq i₀; rw [hti₀, mul_zero, zero_add] at this
      exact (mul_eq_zero.mp this).resolve_right hi₀
    have hsh : ∑ k : Fin 6, h k = 0 := by
      have := hpol_eq j₀; rw [hhj₀, mul_zero, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hj₀
    exact ⟨hsh, hst⟩
  -- `H(E(0, 1)) = h 3 + h 4 + h 5 ≠ 0` and `T(E(0, 1)) = t 3 + t 4 + t 5 ≠ 0`!
  have hE01_ne : (h 3 + h 4 + h 5) * (t 3 + t 4 + t 5) ≠ 0 := by
    have hev : eval (![0, 0, 0, 1, 1, 1]) P = (h 3 + h 4 + h 5) * (t 3 + t 4 + t 5) := by
      rw [hP_ht, map_mul]; simp [linForm6, Fin.sum_univ_six]
    rw [← hev]; intro h0
    simp only [P, quadForm15, map_add, map_mul, eval_C, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add, mul_one] at h0
    exact hm_sum (by linear_combination hp3 + hp4 + hp5 - 2 * h0)
  have hhE : h 3 + h 4 + h 5 ≠ 0 := left_ne_zero_of_mul hE01_ne
  have htE : t 3 + t 4 + t 5 ≠ 0 := right_ne_zero_of_mul hE01_ne
  -- `T(V₁)` is prime and `¬ T(V₁) ∣ N(V₁)`!
  have hTV0_prime : Prime (aeval (pureV u w v 0) (linForm6 t)) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (hV0_irr_of_irr _ (hlin_irr t ht_ne))
  have hndvd_TV0 : ¬ aeval (pureV u w v 0) (linForm6 t) ∣ aeval (pureV u w v 0) N := by
    rintro ⟨q, hq⟩
    have h1 := congrArg (aeval σ0) hq
    rw [hV0_left, map_mul, hV0_left] at h1
    exact hndvd_TN ⟨aeval σ0 q, h1⟩
  -- For any `j : Fin 4` with `pullLin6 u w v j h ≠ 0`, we get `N(V₁) T(V_j) = N(V_j) T(V₁)` and hence `T(V₁) ∣ T(V_j)`!
  have hcancel : ∀ j : Fin 4, pullLin6 u w v j h ≠ 0 →
      aeval (pureV u w v 0) N * aeval (pureV u w v j) (linForm6 t) =
      aeval (pureV u w v j) N * aeval (pureV u w v 0) (linForm6 t) := by
    intro j hHj
    have hc := hcr 0 j
    rw [hQN, hP_ht, map_mul, map_mul, map_mul, map_mul] at hc
    have hH0 : aeval (pureV u w v 0) (linForm6 h) ≠ 0 := by
      rw [aeval_pureV_linForm6]; intro hz; exact pullLin6_zero_ne_zero hv hh_ne (linForm6_eq_zero_iff.mp hz)
    have hHj' : aeval (pureV u w v j) (linForm6 h) ≠ 0 := by
      rw [aeval_pureV_linForm6]; intro hz; exact hHj (linForm6_eq_zero_iff.mp hz)
    have hmul : (aeval (pureV u w v 0) (linForm6 h) * aeval (pureV u w v j) (linForm6 h)) *
        (aeval (pureV u w v 0) N * aeval (pureV u w v j) (linForm6 t) -
         aeval (pureV u w v j) N * aeval (pureV u w v 0) (linForm6 t)) = 0 := by linear_combination hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hH0 hHj'))
  have hT_prop_of_H_ne : ∀ j : Fin 4, pullLin6 u w v j h ≠ 0 →
      ∃ k : L, pullLin6 u w v j t = k • pullLin6 u w v 0 t := by
    intro j hHj
    have hc := hcancel j hHj
    have hdvd_j : aeval (pureV u w v 0) (linForm6 t) ∣ aeval (pureV u w v j) (linForm6 t) :=
      (hTV0_prime.dvd_or_dvd ⟨aeval (pureV u w v j) N, by linear_combination hc⟩).resolve_left hndvd_TV0
    rw [aeval_pureV_linForm6, aeval_pureV_linForm6] at hdvd_j
    obtain ⟨q, hq⟩ := hdvd_j
    by_cases hq0 : q = 0
    · exact ⟨0, by rw [hq0, mul_zero] at hq; rw [zero_smul]; exact linForm6_eq_zero_iff.mp hq⟩
    · have hT0_ne : linForm6 (pullLin6 u w v 0 t) ≠ 0 := fun hz =>
        pullLin6_zero_ne_zero hv ht_ne (linForm6_eq_zero_iff.mp hz)
      have hT0_deg : (linForm6 (pullLin6 u w v 0 t)).totalDegree = 1 := by
        have := hlin_irr (pullLin6 u w v 0 t) (pullLin6_zero_ne_zero (u := u) (w := w) hv ht_ne)
        apply le_antisymm
        · refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
          refine le_trans (totalDegree_mul _ _) ?_; rw [totalDegree_C, zero_add]; exact (totalDegree_X _).le
        · by_contra hlt; have h0 : (linForm6 (pullLin6 u w v 0 t)).totalDegree = 0 := by omega
          have hC := totalDegree_eq_zero_iff_eq_C.mp h0
          exact this.not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr (fun hz => hT0_ne (by rw [hC, hz, map_zero]))).map C)
      have hTj_le : (linForm6 (pullLin6 u w v j t)).totalDegree ≤ 1 := by
        refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
        refine le_trans (totalDegree_mul _ _) ?_; rw [totalDegree_C, zero_add]; exact (totalDegree_X _).le
      have hd' := totalDegree_mul_of_isDomain hT0_ne hq0; rw [← hq, hT0_deg] at hd'
      set c := q.coeff 0
      have hqC : q = C c := totalDegree_eq_zero_iff_eq_C.mp (by omega)
      refine ⟨c, linForm6_injective ?_⟩
      rw [hq, hqC]; simp only [linForm6, Pi.smul_apply, smul_eq_mul, map_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
  -- Split on whether both middle pullbacks `H(V₂), H(V₃)` are nonzero!
  by_cases hH12 : pullLin6 u w v 1 h ≠ 0 ∧ pullLin6 u w v 2 h ≠ 0
  · -- All 4 pullbacks of `H` are nonzero!
    have hH3 : pullLin6 u w v 3 h ≠ 0 := pullLin6_three_ne_zero hu hh_ne
    have hall : ∀ j : Fin 4, ∃ k : L, pullLin6 u w v j t = k • pullLin6 u w v 0 t := fun j => by
      fin_cases j
      · exact ⟨1, by simp⟩
      · exact hT_prop_of_H_ne 1 hH12.1
      · exact hT_prop_of_H_ne 2 hH12.2
      · exact hT_prop_of_H_ne 3 hH3
    obtain ⟨c, hc_ne, ht_eq⟩ := pure_linear_prop_of_all_prop hsum hu hv ht_ne hall
    by_cases hw : w = 0
    · -- `w = 0`: all 4 `N(V_j)` are equal ⇒ by Lemma 15.2, `N = f(L)`!
      subst hw
      have hT_eq : ∀ j : Fin 4, aeval (pureV u 0 v j) (linForm6 t) = aeval (pureV u 0 v 0) (linForm6 t) := fun j => by
        rw [aeval_pureV_linForm6, aeval_pureV_linForm6, ht_eq,
            pullLin6_smul, pullLin6_smul, pullLin6_pureL, pullLin6_pureL]
      have hT0_ne : aeval (pureV u 0 v 0) (linForm6 t) ≠ 0 := by
        rw [aeval_pureV_linForm6]; intro hz; exact pullLin6_zero_ne_zero hv ht_ne (linForm6_eq_zero_iff.mp hz)
      have hNeq : ∀ j : Fin 4, aeval (pureV u 0 v 0) N = aeval (pureV u 0 v j) N := fun j => by
        have hHj : pullLin6 u 0 v j h ≠ 0 := by
          fin_cases j
          · exact pullLin6_zero_ne_zero hv hh_ne
          · exact hH12.1
          · exact hH12.2
          · exact hH3
        have hc := hcancel j hHj
        rw [hT_eq j] at hc
        have hmul : aeval (pureV u 0 v 0) (linForm6 t) *
            (aeval (pureV u 0 v 0) N - aeval (pureV u 0 v j) N) = 0 := by linear_combination hc
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hT0_ne)
      obtain ⟨f, hf⟩ := w_zero_poly_invariant hu hv (hNeq 1) (hNeq 2) (hNeq 3)
      -- `N.coeff 0 = 0` since `Q = H * N` is homogeneous of degree `d ≥ 2` and `H` is homogeneous of degree `1`!
      have hf0 : f.coeff 0 = 0 := by
        have hev := congrArg (eval (0 : Fin 6 → L)) hf
        have hN0 : eval (0 : Fin 6 → L) N = 0 := by
          -- `N` has `totalDegree = d - 1 ≥ 1` and `Q = H * N` is homogeneous of degree `d`!
          have hN_c0 : N.coeff 0 = 0 := by
            by_contra h0
            obtain ⟨i₀, hi₀⟩ : ∃ i, h i ≠ 0 := by by_contra h'; push Not at h'; exact hh_ne (funext h')
            have hQ1 : Q.coeff (Finsupp.single i₀ 1) = (linForm6 h).coeff (Finsupp.single i₀ 1) * N.coeff 0 := by
              rw [hQN, coeff_mul, Finset.sum_eq_single (Finsupp.single i₀ 1, 0)]
              · intro p hp hne
                have hps := Finset.mem_antidiagonal.mp hp
                by_cases hp2 : p.2 = 0
                · rw [hp2, add_zero] at hps; exact absurd (Prod.ext hps hp2) hne
                · have hw : Finsupp.weight 1 p.1 + Finsupp.weight 1 p.2 = 1 := by
                    rw [← map_add, hps]; simp [Finsupp.weight_apply]
                  have hw2 : 0 < Finsupp.weight 1 p.2 := Nat.pos_of_ne_zero fun hle => hp2 (eq_zero_of_weight_one_eq_zero hle)
                  have hp1 : p.1 = 0 := eq_zero_of_weight_one_eq_zero (by omega)
                  rw [hp1]; simp [linForm6]
              · intro hm; exact absurd (by simp [Finset.mem_antidiagonal]) hm
            have hQ1_0 : Q.coeff (Finsupp.single i₀ 1) = 0 := by
              by_contra hne'; have := hQ_hom hne'; simp [Finsupp.weight_apply] at this; omega
            have hH1 : (linForm6 h).coeff (Finsupp.single i₀ 1) = h i₀ := by
              simp only [linForm6, coeff_sum, coeff_C_mul, coeff_X']
              rw [Finset.sum_eq_single i₀]
              · simp
              · intro j _ hji; simp [Finsupp.single_eq_single_iff, hji]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            rw [hH1] at hQ1; exact mul_ne_zero hi₀ h0 (hQ1.symm.trans hQ1_0)
          rwa [eval_zero]
        have hL0 : eval (0 : Fin 6 → L) (linForm6 (pureL u 0 v)) = 0 := by simp [linForm6]
        have hev_poly : ∀ p : Polynomial L,
            eval (0 : Fin 6 → L) (Polynomial.aeval (linForm6 (pureL u 0 v)) p) = p.eval 0 := fun p => by
          induction p using Polynomial.induction_on' with
          | add a b ha hb => rw [map_add, map_add, Polynomial.eval_add, ha, hb]
          | monomial n a =>
            rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow,
              MvPolynomial.algebraMap_eq, eval_C, hL0]
        rw [hN0, hev_poly] at hev
        rw [Polynomial.coeff_zero_eq_eval_zero]
        exact hev.symm
      -- Since `f.coeff 0 = 0`, `Polynomial.X ∣ f`, so `linForm6 (pureL u 0 v) ∣ N`, hence `linForm6 t ∣ N`!
      have hXdvd : Polynomial.X ∣ f := Polynomial.X_dvd_iff.mpr hf0
      obtain ⟨g, hg⟩ := hXdvd
      have hLdvd : linForm6 (pureL u 0 v) ∣ N :=
        ⟨Polynomial.aeval (linForm6 (pureL u 0 v)) g, by rw [hf, hg, map_mul, Polynomial.aeval_X]⟩
      obtain ⟨R, hR⟩ := hLdvd
      have hT_eq_cL : linForm6 t = C c * linForm6 (pureL u 0 v) := by
        rw [ht_eq]; simp only [linForm6, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      exact hndvd_TN ⟨C c⁻¹ * R, by
        rw [hR, hT_eq_cL]; have : (C c * C c⁻¹ : MvPolynomial (Fin 6) L) = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hc_ne, map_one]
        linear_combination R * linForm6 (pureL u 0 v) * (1 - this)⟩
    · -- `w ≠ 0`: every entry of `t = c • pureL u w v` is nonzero, contradicting `hdisj` + `h ≠ 0`!
      obtain ⟨i₀, hi₀⟩ : ∃ i, h i ≠ 0 := by by_contra h'; push Not at h'; exact hh_ne (funext h')
      have hti₀ : t i₀ ≠ 0 := by
        rw [ht_eq]; fin_cases i₀ <;>
          simp [pureL, hc_ne, hu, hw, hv, mul_ne_zero, neg_ne_zero]
      exact mul_ne_zero hi₀ hti₀ (hdisj i₀)
  · -- One of `pullLin6 u w v 1 h = 0` or `pullLin6 u w v 2 h = 0` (§15.3)!
    push Not at hH12
    by_cases hH1 : pullLin6 u w v 1 h = 0
    · -- `H(V₂) = 0`: forces `w = 0` and `(a)` or `(b)` of §15.3!
      have hc0 := congrFun hH1 0; have hc1 := congrFun hH1 1; have hc2 := congrFun hH1 2
      have hc3 := congrFun hH1 3; have hc4 := congrFun hH1 4; have hc5 := congrFun hH1 5
      simp only [pullLin6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at hc0 hc1 hc2 hc3 hc4 hc5
      have hh5 : h 5 = 0 := (mul_eq_zero.mp hc5).resolve_left hv
      have hw0 : w = 0 := by
        by_contra hw
        have hh3 : h 3 = 0 := (mul_eq_zero.mp hc1).resolve_left hw
        have hh4 : h 4 = 0 := (mul_eq_zero.mp hc2).resolve_left hw
        exact hhE (by rw [hh3, hh4, hh5]; ring)
      subst hw0
      have hh0 : h 0 = -(u * (h 3 + h 4)) := by linear_combination hc0
      have hh1 : h 1 = -(v * h 3) := by linear_combination hc3 - u * hh5
      have hh2 : h 2 = -(v * h 4) := by linear_combination hc4
      have hh34_ne : h 3 + h 4 ≠ 0 := by rwa [hh5, add_zero] at hhE
      have hh0_ne : h 0 ≠ 0 := by rw [hh0]; exact neg_ne_zero.mpr (mul_ne_zero hu hh34_ne)
      by_cases hh4 : h 4 = 0
      · -- Case (a): `h 4 = 0`, `h 3 ≠ 0` ⇒ `h 0, h 1, h 3 ≠ 0` ⇒ `t 0 = t 1 = t 3 = 0` and `H(V₃) ≠ 0`!
        have hh3_ne : h 3 ≠ 0 := by rwa [hh4, add_zero] at hh34_ne
        have hh1_ne : h 1 ≠ 0 := by rw [hh1]; exact neg_ne_zero.mpr (mul_ne_zero hv hh3_ne)
        have ht0 : t 0 = 0 := (mul_eq_zero.mp (hdisj 0)).resolve_left hh0_ne
        have ht1 : t 1 = 0 := (mul_eq_zero.mp (hdisj 1)).resolve_left hh1_ne
        have ht3 : t 3 = 0 := (mul_eq_zero.mp (hdisj 3)).resolve_left hh3_ne
        have hH2_ne : pullLin6 u 0 v 2 h ≠ 0 := fun hz => by
          have h0 := congrFun hz 0; simp [pullLin6] at h0
          rcases h0 with h | h <;> contradiction
        obtain ⟨k, hk⟩ := hT_prop_of_H_ne 2 hH2_ne
        have hk0 := congrFun hk 0; have hk1 := congrFun hk 1; have hk2 := congrFun hk 2
        have hk3 := congrFun hk 3; have hk4 := congrFun hk 4; have hk5 := congrFun hk 5
        simp only [pullLin6, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, ht0, ht1, ht3, zero_mul, mul_zero, add_zero, zero_add] at hk0 hk1 hk2 hk3 hk4 hk5
        have hk_ne : k ≠ 0 := fun hk0' => by
          rw [hk0', zero_mul] at hk1 hk5
          have ht4 : t 4 = 0 := (mul_eq_zero.mp hk1).resolve_left hu
          have ht25 : t 2 + v * t 5 = 0 := by rwa [ht4, zero_add] at hk5
          have htsum : t 2 + t 4 + t 5 = 0 := by
            have := hht_tau.2; rw [Fin.sum_univ_six, ht0, ht1, ht3] at this; linear_combination this
          have ht5 : t 5 = 0 := by
            have : (1 - v) * t 5 = 0 := by linear_combination htsum - ht25 - ht4
            have h1v : 1 - v = u := by linear_combination -hsum
            rw [h1v] at this; exact (mul_eq_zero.mp this).resolve_left hu
          exact htE (by rw [ht3, ht4, ht5]; ring)
        have ht4 : t 4 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hk4.symm).resolve_left hk_ne)).resolve_left hv
        have ht2 : t 2 = 0 := (mul_eq_zero.mp hk2.symm).resolve_left hk_ne
        have ht5 : t 5 = 0 := by
          have := hht_tau.2; rw [Fin.sum_univ_six, ht0, ht1, ht2, ht3, ht4] at this; linear_combination this
        exact htE (by rw [ht3, ht4, ht5]; ring)
      · by_cases hh3 : h 3 = 0
        · -- Case (b): `h 3 = 0`, `h 4 ≠ 0` ⇒ `h 0, h 2, h 4 ≠ 0` ⇒ `t 0 = t 2 = t 4 = 0`!
          have hh2_ne : h 2 ≠ 0 := by rw [hh2]; exact neg_ne_zero.mpr (mul_ne_zero hv hh4)
          have ht0 : t 0 = 0 := (mul_eq_zero.mp (hdisj 0)).resolve_left hh0_ne
          have ht2 : t 2 = 0 := (mul_eq_zero.mp (hdisj 2)).resolve_left hh2_ne
          have ht4 : t 4 = 0 := (mul_eq_zero.mp (hdisj 4)).resolve_left hh4
          have hH3_ne : pullLin6 u 0 v 3 h ≠ 0 := pullLin6_three_ne_zero hu hh_ne
          obtain ⟨k, hk⟩ := hT_prop_of_H_ne 3 hH3_ne
          have hk0 := congrFun hk 0; have hk1 := congrFun hk 1; have hk3 := congrFun hk 3
          have hk4 := congrFun hk 4; have hk5 := congrFun hk 5
          simp only [pullLin6, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, ht0, ht2, ht4, zero_mul, mul_zero, add_zero, zero_add] at hk0 hk1 hk3 hk4 hk5
          have hk1_eq : k = 1 := by
            by_contra hkne
            have ht3 : t 3 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hk0 : (1 - k) * (u * t 3) = 0)).resolve_left (sub_ne_zero.mpr (Ne.symm hkne)))).resolve_left hu
            have ht5 : t 5 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hk5 : (1 - k) * (v * t 5) = 0)).resolve_left (sub_ne_zero.mpr (Ne.symm hkne)))).resolve_left hv
            exact htE (by rw [ht3, ht4, ht5]; ring)
          subst hk1_eq
          simp only [one_mul] at hk0 hk1 hk3 hk4 hk5
          -- Now `T(V₁) = T(V₄)` ⇒ `N(V₁) = N(V₄)`!
          have hT03 : aeval (pureV u 0 v 3) (linForm6 t) = aeval (pureV u 0 v 0) (linForm6 t) := by
            rw [aeval_pureV_linForm6, aeval_pureV_linForm6, hk]; simp
          have hT0_ne : aeval (pureV u 0 v 0) (linForm6 t) ≠ 0 := by
            rw [aeval_pureV_linForm6]; intro hz; exact pullLin6_zero_ne_zero hv ht_ne (linForm6_eq_zero_iff.mp hz)
          have hN03 : aeval (pureV u 0 v 0) N = aeval (pureV u 0 v 3) N := by
            have hc := hcancel 3 hH3_ne; rw [hT03] at hc
            have hmul : aeval (pureV u 0 v 0) (linForm6 t) *
                (aeval (pureV u 0 v 0) N - aeval (pureV u 0 v 3) N) = 0 := by linear_combination hc
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hT0_ne)
          -- Multiaffinity of `Q = H * N` with `h 0, h 2, h 4 ≠ 0` forces `N.degreeOf 0 = N.degreeOf 2 = N.degreeOf 4 = 0`!
          have hN_deg0 : ∀ i : Fin 6, h i ≠ 0 → N.degreeOf i = 0 := fun i hhi => by
            have hH_di : (linForm6 h).degreeOf i = 1 := by
              apply le_antisymm
              · refine le_trans (degreeOf_sum_le _ _ _) (Finset.sup_le fun j _ => ?_)
                refine le_trans (degreeOf_mul_le _ _ _) ?_; rw [degreeOf_C, zero_add, degreeOf_X]; split_ifs <;> omega
              · have hms : Finsupp.single i 1 ∈ (linForm6 h).support := by
                  rw [mem_support_iff]; simp only [linForm6, coeff_sum, coeff_C_mul, coeff_X']
                  rw [Finset.sum_eq_single i]
                  · simpa using hhi
                  · intro j _ hji; simp [Finsupp.single_eq_single_iff, hji]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                have := le_degreeOf_of_mem_support i hms; simpa using this
            have hle := hQ_ma i
            rw [hQN, degreeOf_mul_eq (fun hz => hh_ne (linForm6_eq_zero_iff.mp hz)) hN_ne, hH_di] at hle; omega
          have hN_d0 := hN_deg0 0 hh0_ne
          have hN_d2 := hN_deg0 2 hh2_ne
          have hN_d4 := hN_deg0 4 hh4
          have hN_ma : ∀ i : Fin 6, N.degreeOf i ≤ 1 := fun i => by
            have hle := hQ_ma i
            rw [hQN, degreeOf_mul_eq (fun hz => hh_ne (linForm6_eq_zero_iff.mp hz)) hN_ne] at hle; omega
          have hN_hom : N.IsHomogeneous (d - 1) := by
            have hH_hom : (linForm6 h).IsHomogeneous 1 := by
              refine IsHomogeneous.sum _ _ _ fun i _ => ?_
              simpa using (isHomogeneous_C (Fin 6) (h i)).mul (isHomogeneous_X L i)
            have hd1 : d - 1 + 1 = d := by omega
            exact isHomogeneous_of_homog1_mul hH_hom (linForm6_eq_zero_iff.not.mpr hh_ne) (hd1.symm ▸ hQ_hom) hQN
          -- Split on `d = 2` vs `d = 3`!
          rcases hd with rfl | rfl
          · -- `d = 2`: `N` is linear in `{1, 3, 5}` with `N(V₁) = N(V₄)` ⇒ `N ∝ L ∝ T`, contradicting `¬ T ∣ N`!
            let ν : Fin 6 → L := fun i => N.coeff (Finsupp.single i 1)
            have hN_eq : N = linForm6 ν := homog1_eq_linForm6 hN_hom
            have hν0 : ν 0 = 0 := by
              by_contra hne; have := (le_degreeOf_of_mem_support 0 (mem_support_iff.mpr hne)).trans hN_d0.le; simp at this
            have hν2 : ν 2 = 0 := by
              by_contra hne; have := (le_degreeOf_of_mem_support 2 (mem_support_iff.mpr hne)).trans hN_d2.le; simp at this
            have hν4 : ν 4 = 0 := by
              by_contra hne; have := (le_degreeOf_of_mem_support 4 (mem_support_iff.mpr hne)).trans hN_d4.le; simp at this
            have hν03 : pullLin6 u 0 v 0 ν = pullLin6 u 0 v 3 ν :=
              linForm6_injective (by rw [← aeval_pureV_linForm6, ← aeval_pureV_linForm6, ← hN_eq]; exact hN03)
            have hν1 := congrFun hν03 1; have hν3 := congrFun hν03 3; have hν4' := congrFun hν03 4
            simp only [pullLin6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              hν0, hν2, hν4, zero_mul, mul_zero, add_zero, zero_add] at hν1 hν3 hν4'
            -- `ν 1 = -u ν 5 = -v ν 3`, `t 1 = -u t 5 = -v t 3`, `v t 3 = u t 5`!
            have ht3_ne : t 3 ≠ 0 := by
              intro h3; have h5 : t 5 = 0 := (mul_eq_zero.mp (by rw [h3, mul_zero] at hk3; exact hk3)).resolve_left hu
              exact htE (by rw [h3, ht4, h5]; ring)
            set c := ν 3 / t 3
            have hν_ct : ν = c • t := by
              funext i; fin_cases i
              · simp [hν0, ht0]
              · change ν 1 = c * t 1; simp only [c]
                have : t 3 * ν 1 = ν 3 * t 1 := by linear_combination t 3 * (-hν4') + ν 3 * (-hk4)
                rw [div_mul_eq_mul_div, ← this, mul_div_cancel_left₀ _ ht3_ne]
              · simp [hν2, ht2]
              · change ν 3 = c * t 3; simp only [c, div_mul_cancel₀ _ ht3_ne]
              · simp [hν4, ht4]
              · change ν 5 = c * t 5; simp only [c]
                have : u * (t 3 * ν 5 - ν 3 * t 5) = 0 := by linear_combination t 3 * (-hν3) - ν 3 * hk3
                have h5 : t 3 * ν 5 = ν 3 * t 5 := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hu)
                rw [div_mul_eq_mul_div, ← h5, mul_div_cancel_left₀ _ ht3_ne]
            exact hndvd_TN ⟨C c, by
              rw [hN_eq, hν_ct]; simp only [linForm6, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring⟩
          · -- `d = 3`: `N` is squarefree quadratic in `{1, 3, 5}` ⇒ `N = a X1 X3 + b X1 X5 + c X3 X5`!
            have hN_q := homog2_sqfree_eq_quadForm15 hN_hom hN_ma
            have hcoeff0 : ∀ (a b : Fin 6), a < b → (a ∈ ({0, 2, 4} : Finset (Fin 6)) ∨ b ∈ ({0, 2, 4} : Finset (Fin 6))) →
                N.coeff (Finsupp.single a 1 + Finsupp.single b 1) = 0 := by
              intro a b hab hmem; by_contra hne
              have hms := mem_support_iff.mpr hne
              rcases hmem with ha | hb
              · have hd0 : N.degreeOf a = 0 := by simp at ha; rcases ha with rfl | rfl | rfl <;> assumption
                have := (le_degreeOf_of_mem_support a hms).trans hd0.le; simp [Finsupp.single_apply, ne_of_lt hab] at this
              · have hd0 : N.degreeOf b = 0 := by simp at hb; rcases hb with rfl | rfl | rfl <;> assumption
                have := (le_degreeOf_of_mem_support b hms).trans hd0.le; simp [Finsupp.single_apply, ne_of_gt hab] at this
            set na := N.coeff (Finsupp.single 1 1 + Finsupp.single 3 1)
            set nb := N.coeff (Finsupp.single 1 1 + Finsupp.single 5 1)
            set nc := N.coeff (Finsupp.single 3 1 + Finsupp.single 5 1)
            have hN_3 : N = C na * X 1 * X 3 + C nb * X 1 * X 5 + C nc * X 3 * X 5 := by
              rw [hN_q]; dsimp only [quadForm15]
              simp only [hcoeff0 0 1 (by decide) (by decide), hcoeff0 0 2 (by decide) (by decide),
                hcoeff0 1 2 (by decide) (by decide), hcoeff0 0 3 (by decide) (by decide),
                hcoeff0 0 4 (by decide) (by decide), hcoeff0 0 5 (by decide) (by decide),
                hcoeff0 1 4 (by decide) (by decide), hcoeff0 2 3 (by decide) (by decide),
                hcoeff0 2 4 (by decide) (by decide), hcoeff0 2 5 (by decide) (by decide),
                hcoeff0 3 4 (by decide) (by decide), hcoeff0 4 5 (by decide) (by decide),
                map_zero, zero_mul, add_zero, zero_add]
              rfl
            -- Evaluate `hN03` at `![0, 1, 0, 0, 0, 0]`, `![0, 0, 0, 0, 1, 0]`, and `![1, 1, 0, 0, 0, 0]`!
            have hev1 := congrArg (eval (![0, 1, 0, 0, 0, 0])) hN03
            have hev4 := congrArg (eval (![0, 0, 0, 0, 1, 0])) hN03
            have hev01 := congrArg (eval (![1, 1, 0, 0, 0, 0])) hN03
            simp only [hN_3, pureV, map_add, map_mul, aeval_C, aeval_X, eval_C, eval_X,
              MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              map_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at hev1 hev4 hev01
            have hnb : nb = 0 := (mul_eq_zero.mp (by linear_combination hev1 : u * nb = 0)).resolve_left hu
            have hna : na = 0 := (mul_eq_zero.mp (by linear_combination -hev4 : v * na = 0)).resolve_left hv
            have hnc : nc = 0 := (mul_eq_zero.mp (by
              rw [hna, hnb] at hev01; linear_combination hev01 : u * u * nc = 0)).resolve_left (mul_ne_zero hu hu)
            exact hN_ne (by rw [hN_3, hna, hnb, hnc]; simp)
        · -- Both `h 3 ≠ 0` and `h 4 ≠ 0` ⇒ `h 0, h 1, h 2, h 3, h 4` all nonzero ⇒ `t = 0`, contradiction!
          have hh1_ne : h 1 ≠ 0 := by rw [hh1]; exact neg_ne_zero.mpr (mul_ne_zero hv hh3)
          have hh2_ne : h 2 ≠ 0 := by rw [hh2]; exact neg_ne_zero.mpr (mul_ne_zero hv hh4)
          have ht0 : t 0 = 0 := (mul_eq_zero.mp (hdisj 0)).resolve_left hh0_ne
          have ht1 : t 1 = 0 := (mul_eq_zero.mp (hdisj 1)).resolve_left hh1_ne
          have ht2 : t 2 = 0 := (mul_eq_zero.mp (hdisj 2)).resolve_left hh2_ne
          have ht3 : t 3 = 0 := (mul_eq_zero.mp (hdisj 3)).resolve_left hh3
          have ht4 : t 4 = 0 := (mul_eq_zero.mp (hdisj 4)).resolve_left hh4
          have ht5 : t 5 = 0 := by
            have := hht_tau.2; rw [Fin.sum_univ_six, ht0, ht1, ht2, ht3, ht4] at this; linear_combination this
          exact htE (by rw [ht3, ht4, ht5]; ring)
    · -- `pullLin6 u w v 1 h ≠ 0` and `pullLin6 u w v 2 h = 0` (`H(V₃) = 0`): mirror of `H(V₂) = 0`!
      have hH2 : pullLin6 u w v 2 h = 0 := hH12 hH1
      have hc0 := congrFun hH2 0; have hc1 := congrFun hH2 1; have hc2 := congrFun hH2 2
      have hc3 := congrFun hH2 3; have hc4 := congrFun hH2 4; have hc5 := congrFun hH2 5
      simp only [pullLin6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at hc0 hc1 hc2 hc3 hc4 hc5
      have hh3 : h 3 = 0 := (mul_eq_zero.mp hc0).resolve_left hu
      have hw0 : w = 0 := by
        by_contra hw
        have hh4 : h 4 = 0 := (mul_eq_zero.mp hc2).resolve_left hw
        have hh5 : h 5 = 0 := (mul_eq_zero.mp hc4).resolve_left hw
        exact hhE (by rw [hh3, hh4, hh5]; ring)
      subst hw0
      have hh0 : h 0 = -(u * h 4) := by linear_combination hc1
      have hh1 : h 1 = -(u * h 5) := by linear_combination hc3 - v * hh3
      have hh2 : h 2 = -(v * (h 4 + h 5)) := by linear_combination hc5
      have hh45_ne : h 4 + h 5 ≠ 0 := by rwa [hh3, zero_add] at hhE
      have hh2_ne : h 2 ≠ 0 := by rw [hh2]; exact neg_ne_zero.mpr (mul_ne_zero hv hh45_ne)
      by_cases hh4 : h 4 = 0
      · -- Mirror Case (a): `h 4 = 0, h 5 ≠ 0` ⇒ `h 1, h 2, h 5 ≠ 0` ⇒ `t 1 = t 2 = t 5 = 0` and `H(V₂) ≠ 0`!
        have hh5_ne : h 5 ≠ 0 := by rwa [hh4, zero_add] at hh45_ne
        have hh1_ne : h 1 ≠ 0 := by rw [hh1]; exact neg_ne_zero.mpr (mul_ne_zero hu hh5_ne)
        have ht1 : t 1 = 0 := (mul_eq_zero.mp (hdisj 1)).resolve_left hh1_ne
        have ht2 : t 2 = 0 := (mul_eq_zero.mp (hdisj 2)).resolve_left hh2_ne
        have ht5 : t 5 = 0 := (mul_eq_zero.mp (hdisj 5)).resolve_left hh5_ne
        -- Use `hT_prop_of_H_ne 1 hH1` (active index `V₂`)!
        obtain ⟨k, hk⟩ := hT_prop_of_H_ne 1 hH1
        have hk0 := congrFun hk 0; have hk3 := congrFun hk 3; have hk4 := congrFun hk 4
        simp only [pullLin6, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, ht1, ht2, ht5, zero_mul, mul_zero, add_zero, zero_add] at hk0 hk3 hk4
        have hk1_eq : k = 1 := by
          by_contra hkne
          -- Wait: `pullLin6 1 t` at slot 3 is `v * t 3` and at slot 4 is `v * t 4`, matching `pullLin6 0 t`!
          -- And at slot 0: `t 0 + u(t 3 + t 4) = k (t 0 + u(t 3 + t 4))`!
          -- At slot 1: `0 = k * 0`, at slot 2: `0 = k * 0`! Wait: `V₂` and `V₁` both have `t 3, t 4`!
          -- So compare `V₂` with `V₄` (`hH1` and `hH3`), OR directly `k = 1` from `hk3, hk4`:
          -- If `k ≠ 1`, `hk3` gives `(1 - k) v t 3 = 0 ⇒ t 3 = 0`, `hk4` gives `(1 - k) v t 4 = 0 ⇒ t 4 = 0` ⇒ `htE`!
          have ht3 : t 3 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hk3 : (1 - k) * (v * t 3) = 0)).resolve_left (sub_ne_zero.mpr (Ne.symm hkne)))).resolve_left hv
          have ht4 : t 4 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hk4 : (1 - k) * (v * t 4) = 0)).resolve_left (sub_ne_zero.mpr (Ne.symm hkne)))).resolve_left hv
          exact htE (by rw [ht3, ht4, ht5]; ring)
        -- Now use `hT_prop_of_H_ne 3` (`V₄`, which is ALWAYS nonzero)!
        obtain ⟨k3, hk3'⟩ := hT_prop_of_H_ne 3 (pullLin6_three_ne_zero hu hh_ne)
        have h3_1 := congrFun hk3' 1; have h3_2 := congrFun hk3' 2
        have h3_3 := congrFun hk3' 3; have h3_4 := congrFun hk3' 4
        simp only [pullLin6, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, ht1, ht2, ht5, zero_mul, mul_zero, add_zero, zero_add] at h3_1 h3_2 h3_3 h3_4
        have ht4 : t 4 = 0 := (mul_eq_zero.mp h3_1).resolve_left hu
        have ht0 : t 0 = 0 := h3_2
        have ht3 : t 3 = 0 := by
          have := hht_tau.2; rw [Fin.sum_univ_six, ht0, ht1, ht2, ht4, ht5] at this; linear_combination this
        exact htE (by rw [ht3, ht4, ht5]; ring)
      · by_cases hh5 : h 5 = 0
        · -- Mirror Case (b): `h 5 = 0, h 4 ≠ 0` ⇒ `h 0, h 2, h 4 ≠ 0` ⇒ `H(V₂) = 0`, contradicting `hH1`!
          exfalso; apply hH1; funext i; fin_cases i <;>
            simp [pullLin6, hh3, hh5, hh0, hh1, hh2] <;> ring
        · -- Both `h 4 ≠ 0` and `h 5 ≠ 0` ⇒ `h 0, h 1, h 2, h 4, h 5` all nonzero ⇒ `t = 0`, contradiction!
          have hh0_ne : h 0 ≠ 0 := by rw [hh0]; exact neg_ne_zero.mpr (mul_ne_zero hu hh4)
          have hh1_ne : h 1 ≠ 0 := by rw [hh1]; exact neg_ne_zero.mpr (mul_ne_zero hu hh5)
          have ht0 : t 0 = 0 := (mul_eq_zero.mp (hdisj 0)).resolve_left hh0_ne
          have ht1 : t 1 = 0 := (mul_eq_zero.mp (hdisj 1)).resolve_left hh1_ne
          have ht2 : t 2 = 0 := (mul_eq_zero.mp (hdisj 2)).resolve_left hh2_ne
          have ht4 : t 4 = 0 := (mul_eq_zero.mp (hdisj 4)).resolve_left hh4
          have ht5 : t 5 = 0 := (mul_eq_zero.mp (hdisj 5)).resolve_left hh5
          have ht3 : t 3 = 0 := by
            have := hht_tau.2; rw [Fin.sum_univ_six, ht0, ht1, ht2, ht4, ht5] at this; linear_combination this
          exact htE (by rw [ht3, ht4, ht5]; ring)

/-- **Lemma 15.3 (degree 2 and degree 3)** (`docs/conjectures/o2-rds-astra.md` §§15.3–15.4):
Given `Lemma151Cert L`, a squarefree quadratic `P` with `B_P(τ, -) = 0` and `P(E(s, t)) ≠ 0`,
and a multiaffine homogeneous polynomial `Q` of degree `d ∈ {2, 3}` with
`Q(V_i) P(V_j) = Q(V_j) P(V_i)` for all `i, j`:
- if `d = 2`, then `∃ c : L, Q = C c * P`;
- if `d = 3`, then `Q = 0`. -/
theorem pure_quad_or_cubic_of_cross (h151 : Lemma151Cert L)
    {u w v : L} (hsum : u + w + v = 1) (hu : u ≠ 0) (hv : v ≠ 0)
    {c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56 : L}
    (hp0 : c12 + c13 + m14 + m15 + m16 = 0)
    (hp1 : c12 + c23 + m24 + m25 + m26 = 0)
    (hp2 : c13 + c23 + m34 + m35 + m36 = 0)
    (hp3 : m14 + m24 + m34 + p45 + p46 = 0)
    (hp4 : m15 + m25 + m35 + p45 + p56 = 0)
    (hp5 : m16 + m26 + m36 + p46 + p56 = 0)
    (hm_sum : m14 + m15 + m16 + m24 + m25 + m26 + m34 + m35 + m36 ≠ 0)
    {Q : MvPolynomial (Fin 6) L} {d : ℕ} (hd : d = 2 ∨ d = 3)
    (hQ_hom : Q.IsHomogeneous d) (hQ_ma : ∀ i : Fin 6, Q.degreeOf i ≤ 1)
    (hcr : ∀ i j : Fin 4,
      aeval (pureV u w v i) Q *
        aeval (pureV u w v j) (quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56) =
      aeval (pureV u w v j) Q *
        aeval (pureV u w v i) (quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56)) :
    (d = 2 → ∃ c : L, Q = C c * quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56) ∧
    (d = 3 → Q = 0) := by
  set P := quadForm15 c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
  have h2 : (2 : L) ≠ 0 := by norm_num
  have hP_ne : P ≠ 0 := by
    intro h0
    have hev := congrArg (eval (![0, 0, 0, 1, 1, 1])) h0
    simp only [P, quadForm15, map_add, map_mul, eval_C, eval_X, map_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add, mul_one] at hev
    exact hm_sum (by linear_combination hp3 + hp4 + hp5 - 2 * hev)
  have hP_hom : P.IsHomogeneous 2 :=
    quadForm15_isHomogeneous c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
  have hP_deg : P.totalDegree = 2 := hP_hom.totalDegree hP_ne
  have hP_sqfree : ∀ i : Fin 6, P.degreeOf i ≤ 1 :=
    quadForm15_degreeOf_le_one c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
  by_cases hQ0 : Q = 0
  · subst hQ0; exact ⟨fun _ => ⟨0, by simp⟩, fun _ => rfl⟩
  -- Auxiliary: `V₁` and `V₄` are injective, and `pureV0_rightInv` gives `V₁⁻¹`
  have hV0_inj := aeval_pureV0_injective (u := u) (w := w) hv
  have hV3_inj : Function.Injective (aeval (pureV u w v 3) : MvPolynomial (Fin 6) L →ₐ[L] MvPolynomial (Fin 6) L) := by
    have hui : (C u * C u⁻¹ : MvPolynomial (Fin 6) L) = 1 := by rw [← map_mul, mul_inv_cancel₀ hu, map_one]
    let σ3 : Fin 6 → MvPolynomial (Fin 6) L :=
      ![C u⁻¹ * (X 3 - C w * X 0 - C v * X 1), C u⁻¹ * (X 4 - C w * X 0 - C v * X 2), X 0,
        C u⁻¹ * (X 5 - C w * X 1 - C v * X 2), X 1, X 2]
    have hcomp : ∀ i : Fin 6, aeval σ3 (pureV u w v 3 i) = X i := fun i => by
      fin_cases i
      · simp [pureV, σ3]
      · simp [pureV, σ3]
      · simp [pureV, σ3]
      · change aeval σ3 (C u * X 0 + C w * X 2 + C v * X 4) = X 3
        simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, σ3, MvPolynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination (X 3 - C w * X 0 - C v * X 1) * hui
      · change aeval σ3 (C u * X 1 + C w * X 2 + C v * X 5) = X 4
        simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, σ3, MvPolynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination (X 4 - C w * X 0 - C v * X 2) * hui
      · change aeval σ3 (C u * X 3 + C w * X 4 + C v * X 5) = X 5
        simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, σ3, MvPolynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination (X 5 - C w * X 1 - C v * X 2) * hui
    intro A B hAB
    have h1 := congrArg (aeval σ3) hAB
    rw [aeval_aeval_eq, aeval_aeval_eq] at h1
    have hfun : (fun i : Fin 6 => aeval σ3 (pureV u w v 3 i)) = X := funext hcomp
    rwa [hfun, aeval_X_left_apply, aeval_X_left_apply] at h1
  -- Helper: `aeval (pureV u w v j) P` has `totalDegree ≤ 2`
  have hPV_deg : ∀ j : Fin 4, (aeval (pureV u w v j) P).totalDegree ≤ 2 := by
    intro j
    have hlin_deg : ∀ i : Fin 6, (pureV u w v j i).totalDegree ≤ 1 := pureV_totalDegree_le_one u w v j
    have hterm : ∀ (a b : Fin 6) (c : L),
        (aeval (pureV u w v j) (C c * X a * X b)).totalDegree ≤ 2 := by
      intro a b c
      simp only [map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]
      refine le_trans (totalDegree_mul _ _) ?_
      refine le_trans (Nat.add_le_add_right (totalDegree_mul _ _) _) ?_
      rw [totalDegree_C, zero_add]; have := hlin_deg a; have := hlin_deg b; omega
    have hadd : ∀ {A B : MvPolynomial (Fin 6) L}, A.totalDegree ≤ 2 → B.totalDegree ≤ 2 →
        (A + B).totalDegree ≤ 2 := fun hA hB => le_trans (totalDegree_add _ _) (max_le hA hB)
    dsimp only [P, quadForm15]; simp only [map_add]
    exact hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd
      (hterm 0 1 c12) (hterm 0 2 c13)) (hterm 1 2 c23))
      (hterm 0 3 m14)) (hterm 0 4 m15)) (hterm 0 5 m16))
      (hterm 1 3 m24)) (hterm 1 4 m25)) (hterm 1 5 m26))
      (hterm 2 3 m34)) (hterm 2 4 m35)) (hterm 2 5 m36))
      (hterm 3 4 p45)) (hterm 3 5 p46)) (hterm 4 5 p56)
  -- Helper: if `P(V₁) ∣ P(V_j)` for all `j : Fin 4`, then `False` by `Lemma151Cert`!
  have hno_all_dvd : (∀ j : Fin 4, aeval (pureV u w v 0) P ∣ aeval (pureV u w v j) P) → False := by
    intro hdvd
    have hPV0_ne : aeval (pureV u w v 0) P ≠ 0 := fun hz => hP_ne (hV0_inj (hz.trans (map_zero _).symm))
    have hPV0_deg : (aeval (pureV u w v 0) P).totalDegree = 2 := by
      have hlin_hom : ∀ i : Fin 6, (pureV u w v 0 i).IsHomogeneous 1 := pureV_isHomogeneous_one u w v 0
      have hPV0_hom : (aeval (pureV u w v 0) P).IsHomogeneous 2 := by
        have hterm : ∀ (a b : Fin 6) (c : L),
            (aeval (pureV u w v 0) (C c * X a * X b)).IsHomogeneous 2 := fun a b c => by
          simp only [map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]
          rw [mul_assoc]; exact (isHomogeneous_C (Fin 6) c).mul ((hlin_hom a).mul (hlin_hom b))
        dsimp only [P, quadForm15]; simp only [map_add]
        exact ((((((((((((((hterm 0 1 c12).add (hterm 0 2 c13)).add (hterm 1 2 c23)).add
          (hterm 0 3 m14)).add (hterm 0 4 m15)).add (hterm 0 5 m16)).add
          (hterm 1 3 m24)).add (hterm 1 4 m25)).add (hterm 1 5 m26)).add
          (hterm 2 3 m34)).add (hterm 2 4 m35)).add (hterm 2 5 m36)).add
          (hterm 3 4 p45)).add (hterm 3 5 p46)).add (hterm 4 5 p56)
      exact hPV0_hom.totalDegree hPV0_ne
    have hex_r : ∀ j : Fin 4, ∃ r : L, aeval (pureV u w v j) P = C r * aeval (pureV u w v 0) P := by
      intro j
      obtain ⟨q, hq⟩ := hdvd j
      by_cases hq0 : q = 0
      · exact ⟨0, by rw [hq, hq0, mul_zero, map_zero, zero_mul]⟩
      · have hd := totalDegree_mul_of_isDomain hPV0_ne hq0
        rw [← hq, hPV0_deg] at hd
        have hqle := hPV_deg j
        set c := q.coeff 0
        have hqC : q = C c := totalDegree_eq_zero_iff_eq_C.mp (by omega)
        exact ⟨c, by rw [hq, hqC, mul_comm]⟩
    obtain ⟨r1, hr1⟩ := hex_r 1
    obtain ⟨r2, hr2⟩ := hex_r 2
    obtain ⟨r3, hr3⟩ := hex_r 3
    exact h151 u w v hsum hu hv c12 c13 c23 m14 m15 m16 m24 m25 m26 m34 m35 m36 p45 p46 p56
      hp0 hp1 hp2 hp3 hp4 hp5 hm_sum ⟨r1, r2, r3, hr1, hr2, hr3⟩
  -- Case 1: `P ∣ Q`!
  by_cases hPQ : P ∣ Q
  · obtain ⟨D, hD⟩ := hPQ
    have hD_ne : D ≠ 0 := right_ne_zero_of_mul (hD ▸ hQ0)
    have hdeg_D := totalDegree_mul_of_isDomain hP_ne hD_ne
    rw [← hD, hP_deg, hQ_hom.totalDegree hQ0] at hdeg_D
    constructor
    · intro hd2
      have hD0 : D.totalDegree = 0 := by omega
      set c := D.coeff 0
      exact ⟨c, by rw [hD, totalDegree_eq_zero_iff_eq_C.mp hD0, mul_comm]⟩
    · intro hd3
      exfalso
      have hD1 : D.totalDegree = 1 := by omega
      -- `D` is homogeneous of degree 1 (`D.coeff 0 = 0` since `Q = P * D` is homogeneous of degree 3)
      have hD_c0 : D.coeff 0 = 0 := by
        by_contra h0
        obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hP_ne
        have hm2 : Finsupp.weight 1 m = 2 := hP_hom (mem_support_iff.mp hm)
        have hQm : Q.coeff m = P.coeff m * D.coeff 0 := by
          rw [hD, coeff_mul, Finset.sum_eq_single (m, 0)]
          · intro p hp hne
            have hps := Finset.mem_antidiagonal.mp hp
            by_cases hp2 : p.2 = 0
            · rw [hp2, add_zero] at hps; exact absurd (Prod.ext hps hp2) hne
            · have hw : Finsupp.weight 1 p.1 + Finsupp.weight 1 p.2 = 2 := by rw [← map_add, hps, hm2]
              have hw2 : 0 < Finsupp.weight 1 p.2 := Nat.pos_of_ne_zero fun h0 => hp2 (eq_zero_of_weight_one_eq_zero h0)
              have hP1 : P.coeff p.1 = 0 := by
                by_contra hne'; have := hP_hom hne'; omega
              rw [hP1, zero_mul]
          · intro h; exact absurd (by simp [Finset.mem_antidiagonal]) h
        have hQm0 : Q.coeff m = 0 := by
          by_contra hne'; have := hQ_hom hne'; omega
        exact mul_ne_zero (mem_support_iff.mp hm) h0 (hQm.symm.trans hQm0)
      have hD_hom : D.IsHomogeneous 1 := by
        intro m hm
        have hle : Finsupp.weight 1 m ≤ 1 := by
          have := weight_one_le_totalDegree (mem_support_iff.mpr hm); omega
        have hne0 : Finsupp.weight 1 m ≠ 0 := fun h0 => hm (by rw [eq_zero_of_weight_one_eq_zero h0]; exact hD_c0)
        omega
      let δ : Fin 6 → L := fun i => D.coeff (Finsupp.single i 1)
      have hD_eq : D = linForm6 δ := homog1_eq_linForm6 hD_hom
      have hδ_ne : δ ≠ 0 := fun hz => hD_ne (by rw [hD_eq, hz]; simp [linForm6])
      -- For every `i : Fin 6` with `δ i ≠ 0`, `P.degreeOf i = 0` (by multiaffinity of `Q = P * D`)!
      have hP_deg0_of_δ : ∀ i : Fin 6, δ i ≠ 0 → P.degreeOf i = 0 := by
        intro i hδi
        have hD_di : D.degreeOf i = 1 := by
          apply le_antisymm
          · rw [hD_eq]; dsimp only [linForm6]
            refine le_trans (degreeOf_sum_le _ _ _) (Finset.sup_le fun j _ => ?_)
            refine le_trans (degreeOf_mul_le _ _ _) ?_; rw [degreeOf_C, zero_add, degreeOf_X]
            split_ifs <;> omega
          · have hms : Finsupp.single i 1 ∈ D.support := mem_support_iff.mpr hδi
            have := le_degreeOf_of_mem_support i hms; simpa using this
        have hQ_le := hQ_ma i
        rw [hD, degreeOf_mul_eq hP_ne hD_ne, hD_di] at hQ_le
        omega
      -- From `hcr 0 3`: `D(V₁) = D(V₄)`!
      have hD_03 : pullLin6 u w v 0 δ = pullLin6 u w v 3 δ := by
        apply linForm6_injective
        rw [← aeval_pureV_linForm6, ← aeval_pureV_linForm6, ← hD_eq]
        have hc := hcr 0 3
        rw [hD, map_mul, map_mul] at hc
        have hP0_ne : aeval (pureV u w v 0) P ≠ 0 := fun hz => hP_ne (hV0_inj (hz.trans (map_zero _).symm))
        have hP3_ne : aeval (pureV u w v 3) P ≠ 0 := fun hz => hP_ne (hV3_inj (hz.trans (map_zero _).symm))
        have hmul : (aeval (pureV u w v 0) P * aeval (pureV u w v 3) P) *
            (aeval (pureV u w v 0) D - aeval (pureV u w v 3) D) = 0 := by linear_combination hc
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hP0_ne hP3_ne))
      -- Show `δ` has at least 3 nonzero entries (`S = Finset.univ.filter (fun i => δ i ≠ 0)` has `3 ≤ S.card`)!
      letI := Classical.decEq L
      let S : Finset (Fin 6) := Finset.univ.filter (fun i => δ i ≠ 0)
      have hS_card : 3 ≤ S.card := by
        by_cases hw : w = 0
        · -- `w = 0`: solve `pullLin6 u 0 v 0 δ = pullLin6 u 0 v 3 δ` directly → (15.3)!
          subst hw
          have hc0 := congrFun hD_03 0; have hc1 := congrFun hD_03 1; have hc2 := congrFun hD_03 2
          have hc3 := congrFun hD_03 3; have hc4 := congrFun hD_03 4; have hc5 := congrFun hD_03 5
          simp only [pullLin6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            zero_mul, add_zero, zero_add] at hc0 hc1 hc2 hc3 hc4 hc5
          -- `hc3`: `v * δ 3 = u * δ 5` ⇒ `δ 3 = u * t, δ 5 = v * t` for `t = δ 3 / u`
          set t := δ 3 / u
          set e := δ 4
          have hd3 : δ 3 = u * t := by simp only [t]; rw [mul_div_cancel₀ _ hu]
          have hd5 : δ 5 = v * t := by
            have : u * (δ 5 - v * t) = 0 := by linear_combination -hc3 + v * hd3
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hu)
          have hd0 : δ 0 = -(u * e) := by linear_combination hc0
          have hd2 : δ 2 = -(v * e) := by linear_combination -hc5
          have hd1_a : δ 1 = -(u * v * t) + v * e := by linear_combination -hc4 - v * hd3
          have hd1_b : δ 1 = -(u * v * t) + u * e := by linear_combination hc1 - u * hd5
          have he_eq : (v - u) * e = 0 := by linear_combination hd1_b - hd1_a
          by_cases he0 : e = 0
          · -- `e = 0`: `t ≠ 0`, so `δ 1 = -u v t ≠ 0, δ 3 = u t ≠ 0, δ 5 = v t ≠ 0` ⇒ `{1, 3, 5} ⊆ S`!
            have ht0 : t ≠ 0 := by
              intro ht; apply hδ_ne; funext i; fin_cases i
              · simp [hd0, he0]
              · simp [hd1_a, ht, he0]
              · simp [hd2, he0]
              · simp [hd3, ht]
              · exact he0
              · simp [hd5, ht]
            have hsub : ({1, 3, 5} : Finset (Fin 6)) ⊆ S := by
              intro i hi; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              simp at hi; rcases hi with rfl | rfl | rfl
              · rw [hd1_a, he0, mul_zero, add_zero]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hu hv) ht0)
              · rw [hd3]; exact mul_ne_zero hu ht0
              · rw [hd5]; exact mul_ne_zero hv ht0
            exact le_trans (by decide : 3 ≤ ({1, 3, 5} : Finset (Fin 6)).card) (Finset.card_le_card hsub)
          · -- `e ≠ 0`: `{0, 2, 4} ⊆ S` (`δ 0 = -u e ≠ 0`, `δ 2 = -v e ≠ 0`, `δ 4 = e ≠ 0`)!
            have hsub : ({0, 2, 4} : Finset (Fin 6)) ⊆ S := by
              intro i hi; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              simp at hi; rcases hi with rfl | rfl | rfl
              · rw [hd0]; exact neg_ne_zero.mpr (mul_ne_zero hu he0)
              · rw [hd2]; exact neg_ne_zero.mpr (mul_ne_zero hv he0)
              · exact he0
            exact le_trans (by decide : 3 ≤ ({0, 2, 4} : Finset (Fin 6)).card) (Finset.card_le_card hsub)
        · -- `w ≠ 0`: all 4 `V_j` are injective ⇒ `D(V₁) = D(V₂) = D(V₃) = D(V₄)` ⇒ `δ = t • pureL u w v` (`t ≠ 0`)!
          have hV1_inj : Function.Injective (aeval (pureV u w v 1) : MvPolynomial (Fin 6) L →ₐ[L] MvPolynomial (Fin 6) L) := by
            have hwi : (C w * C w⁻¹ : MvPolynomial (Fin 6) L) = 1 := by rw [← map_mul, mul_inv_cancel₀ hw, map_one]
            have hvi : (C v * C v⁻¹ : MvPolynomial (Fin 6) L) = 1 := by rw [← map_mul, mul_inv_cancel₀ hv, map_one]
            let σ1 : Fin 6 → MvPolynomial (Fin 6) L :=
              ![X 0, C w⁻¹ * (X 3 - C u * X 0 - C v * X 1), C w⁻¹ * (X 4 - C u * X 0 - C v * X 2),
                X 1, X 2, C v⁻¹ * (X 5 - C u * X 1 - C w * X 2)]
            have hcomp : ∀ i : Fin 6, aeval σ1 (pureV u w v 1 i) = X i := fun i => by
              fin_cases i
              · simp [pureV, σ1]
              · simp [pureV, σ1]
              · simp [pureV, σ1]
              · change aeval σ1 (C u * X 0 + C w * X 1 + C v * X 3) = X 3
                simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, σ1, MvPolynomial.algebraMap_eq,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                linear_combination (X 3 - C u * X 0 - C v * X 1) * hwi
              · change aeval σ1 (C u * X 0 + C w * X 2 + C v * X 4) = X 4
                simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, σ1, MvPolynomial.algebraMap_eq,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                linear_combination (X 4 - C u * X 0 - C v * X 2) * hwi
              · change aeval σ1 (C u * X 3 + C w * X 4 + C v * X 5) = X 5
                simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, σ1, MvPolynomial.algebraMap_eq,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                linear_combination (X 5 - C u * X 1 - C w * X 2) * hvi
            intro A B hAB
            have h1 := congrArg (aeval σ1) hAB
            rw [aeval_aeval_eq, aeval_aeval_eq] at h1
            have hfun : (fun i : Fin 6 => aeval σ1 (pureV u w v 1 i)) = X := funext hcomp
            rwa [hfun, aeval_X_left_apply, aeval_X_left_apply] at h1
          have hV2_inj : Function.Injective (aeval (pureV u w v 2) : MvPolynomial (Fin 6) L →ₐ[L] MvPolynomial (Fin 6) L) := by
            have hwi : (C w * C w⁻¹ : MvPolynomial (Fin 6) L) = 1 := by rw [← map_mul, mul_inv_cancel₀ hw, map_one]
            have hui : (C u * C u⁻¹ : MvPolynomial (Fin 6) L) = 1 := by rw [← map_mul, mul_inv_cancel₀ hu, map_one]
            let σ2 : Fin 6 → MvPolynomial (Fin 6) L :=
              ![C u⁻¹ * (X 3 - C w * X 0 - C v * X 1), X 0, C w⁻¹ * (X 4 - C u * X 0 - C v * X 2),
                X 1, C w⁻¹ * (X 5 - C u * X 1 - C v * X 2), X 2]
            have hcomp : ∀ i : Fin 6, aeval σ2 (pureV u w v 2 i) = X i := fun i => by
              fin_cases i
              · simp [pureV, σ2]
              · simp [pureV, σ2]
              · simp [pureV, σ2]
              · change aeval σ2 (C u * X 0 + C w * X 1 + C v * X 3) = X 3
                simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, σ2, MvPolynomial.algebraMap_eq,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                linear_combination (X 3 - C w * X 0 - C v * X 1) * hui
              · change aeval σ2 (C u * X 1 + C w * X 2 + C v * X 5) = X 4
                simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, σ2, MvPolynomial.algebraMap_eq,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                linear_combination (X 4 - C u * X 0 - C v * X 2) * hwi
              · change aeval σ2 (C u * X 3 + C w * X 4 + C v * X 5) = X 5
                simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, σ2, MvPolynomial.algebraMap_eq,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                linear_combination (X 5 - C u * X 1 - C v * X 2) * hwi
            intro A B hAB
            have h1 := congrArg (aeval σ2) hAB
            rw [aeval_aeval_eq, aeval_aeval_eq] at h1
            have hfun : (fun i : Fin 6 => aeval σ2 (pureV u w v 2 i)) = X := funext hcomp
            rwa [hfun, aeval_X_left_apply, aeval_X_left_apply] at h1
          have hDeq : ∀ j : Fin 4, pullLin6 u w v 0 δ = pullLin6 u w v j δ := by
            intro j
            apply linForm6_injective
            rw [← aeval_pureV_linForm6, ← aeval_pureV_linForm6, ← hD_eq]
            have hc := hcr 0 j; rw [hD, map_mul, map_mul] at hc
            have hP0 : aeval (pureV u w v 0) P ≠ 0 := fun hz => hP_ne (hV0_inj (hz.trans (map_zero _).symm))
            have hPj : aeval (pureV u w v j) P ≠ 0 := by
              fin_cases j
              · exact hP0
              · exact fun hz => hP_ne (hV1_inj (hz.trans (map_zero _).symm))
              · exact fun hz => hP_ne (hV2_inj (hz.trans (map_zero _).symm))
              · exact fun hz => hP_ne (hV3_inj (hz.trans (map_zero _).symm))
            have hmul : (aeval (pureV u w v 0) P * aeval (pureV u w v j) P) *
                (aeval (pureV u w v 0) D - aeval (pureV u w v j) D) = 0 := by linear_combination hc
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hP0 hPj))
          obtain ⟨t, ht⟩ := pure_linear_invariant hu hv (hDeq 1) (hDeq 2) (hDeq 3)
          have ht0 : t ≠ 0 := fun h => hδ_ne (by rw [ht, h, zero_smul])
          have hsub : ({3, 4, 5} : Finset (Fin 6)) ⊆ S := by
            intro i hi; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            simp at hi; rcases hi with rfl | rfl | rfl
            · rw [ht]; simp [pureL, mul_ne_zero ht0 hu]
            · rw [ht]; simp [pureL, mul_ne_zero ht0 hw]
            · rw [ht]; simp [pureL, mul_ne_zero ht0 hv]
          exact le_trans (by decide : 3 ≤ ({3, 4, 5} : Finset (Fin 6)).card) (Finset.card_le_card hsub)
      exact hm_sum (quadForm15_eq_zero_of_three_deg_zero hp0 hp1 hp2 hp3 hp4 hp5 hS_card
        fun i hi => hP_deg0_of_δ i (Finset.mem_filter.mp hi).2)
  -- Case 2: `¬ P ∣ Q`! We derive `False`!
  exfalso
  -- Explicit two-sided inverse `σ0` of `pureV u w v 0`!
  let σ0 : Fin 6 → MvPolynomial (Fin 6) L :=
    ![X 0, X 1, X 2,
      C v⁻¹ * (X 3 - C u * X 0 - C w * X 1),
      C v⁻¹ * (X 4 - C u * X 0 - C w * X 2),
      C v⁻¹ * (X 5 - C u * X 1 - C w * X 2)]
  have hvi : (C v * C v⁻¹ : MvPolynomial (Fin 6) L) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hv, map_one]
  have hV0_left : ∀ F : MvPolynomial (Fin 6) L, aeval σ0 (aeval (pureV u w v 0) F) = F := fun F => by
    rw [aeval_aeval_eq]
    have hfun : (fun i : Fin 6 => aeval σ0 (pureV u w v 0 i)) = X := by
      funext i; fin_cases i
      · simp [pureV, σ0]
      · simp [pureV, σ0]
      · simp [pureV, σ0]
      · change aeval σ0 (C u * X 0 + C w * X 1 + C v * X 3) = X 3
        simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, σ0, MvPolynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination (X 3 - C u * X 0 - C w * X 1) * hvi
      · change aeval σ0 (C u * X 0 + C w * X 2 + C v * X 4) = X 4
        simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, σ0, MvPolynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination (X 4 - C u * X 0 - C w * X 2) * hvi
      · change aeval σ0 (C u * X 1 + C w * X 2 + C v * X 5) = X 5
        simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, σ0, MvPolynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination (X 5 - C u * X 1 - C w * X 2) * hvi
    rw [hfun, aeval_X_left_apply]
  have hV0_right : ∀ F : MvPolynomial (Fin 6) L, aeval (pureV u w v 0) (aeval σ0 F) = F := fun F => by
    rw [aeval_aeval_eq]
    have hfun : (fun i : Fin 6 => aeval (pureV u w v 0) (σ0 i)) = X := by
      funext i; fin_cases i
      · simp [pureV, σ0]
      · simp [pureV, σ0]
      · simp [pureV, σ0]
      · change aeval (pureV u w v 0) (C v⁻¹ * (X 3 - C u * X 0 - C w * X 1)) = X 3
        simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, pureV, MvPolynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination X 3 * hvi
      · change aeval (pureV u w v 0) (C v⁻¹ * (X 4 - C u * X 0 - C w * X 2)) = X 4
        simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, pureV, MvPolynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination X 4 * hvi
      · change aeval (pureV u w v 0) (C v⁻¹ * (X 5 - C u * X 1 - C w * X 2)) = X 5
        simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, pureV, MvPolynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination X 5 * hvi
    rw [hfun, aeval_X_left_apply]
  have hV0_irr_of_irr : ∀ F : MvPolynomial (Fin 6) L, Irreducible F → Irreducible (aeval (pureV u w v 0) F) := by
    intro F hF
    refine ⟨fun hu' => hF.not_isUnit (by
      obtain ⟨w', hw'⟩ := isUnit_iff_exists_inv.mp hu'
      refine isUnit_iff_exists_inv.mpr ⟨aeval σ0 w', ?_⟩
      have h1 := congrArg (aeval σ0) hw'
      rwa [map_mul, map_one, hV0_left] at h1), ?_⟩
    intro a b hab
    have h1 := congrArg (aeval σ0) hab
    rw [hV0_left, map_mul] at h1
    rcases hF.isUnit_or_isUnit h1 with ha | hb
    · left; obtain ⟨wa, hwa⟩ := isUnit_iff_exists_inv.mp ha
      refine isUnit_iff_exists_inv.mpr ⟨aeval (pureV u w v 0) wa, ?_⟩
      have h2 := congrArg (aeval (pureV u w v 0)) hwa
      rwa [map_mul, map_one, hV0_right] at h2
    · right; obtain ⟨wb, hwb⟩ := isUnit_iff_exists_inv.mp hb
      refine isUnit_iff_exists_inv.mpr ⟨aeval (pureV u w v 0) wb, ?_⟩
      have h2 := congrArg (aeval (pureV u w v 0)) hwb
      rwa [map_mul, map_one, hV0_right] at h2
  by_cases hPirr : Irreducible P
  · -- `P` is irreducible ⇒ `P(V₁)` is prime and `¬ P(V₁) ∣ Q(V₁)` ⇒ `P(V₁) ∣ P(V_j)` for all `j` ⇒ contradiction by `hno_all_dvd`!
    have hPV0_prime : Prime (aeval (pureV u w v 0) P) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp (hV0_irr_of_irr P hPirr)
    have hndvd : ¬ aeval (pureV u w v 0) P ∣ aeval (pureV u w v 0) Q := by
      rintro ⟨q, hq⟩
      have h1 := congrArg (aeval σ0) hq
      rw [hV0_left, map_mul, hV0_left] at h1
      exact hPQ ⟨aeval σ0 q, h1⟩
    exact hno_all_dvd fun j =>
      (hPV0_prime.dvd_or_dvd ⟨aeval (pureV u w v j) Q, by linear_combination hcr 0 j⟩).resolve_left hndvd
  · -- `P` is reducible ⇒ `P = linForm6 h * linForm6 t`!
    obtain ⟨h, t, hh_ne, ht_ne, hP_ht⟩ := exists_linForm6_mul_of_reducible_homog2 hP_hom hP_ne hPirr
    -- Disjoint support of `h, t` from squarefreeness of `P = linForm6 h * linForm6 t`!
    have hdisj : ∀ i : Fin 6, h i * t i = 0 := by
      intro i
      have hev := congrArg (eval (Pi.single i (1 : L))) hP_ht
      have hP0 : eval (Pi.single i (1 : L)) P = 0 := by
        fin_cases i <;> simp [P, quadForm15]
      have hevL : ∀ γ : Fin 6 → L, eval (Pi.single i (1 : L)) (linForm6 γ) = γ i := fun γ => by
        simp only [linForm6, map_sum, map_mul, eval_C, eval_X]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hP0, map_mul, hevL, hevL] at hev
      exact hev.symm
    have hlin_irr := linForm6_irreducible (L := L)
    have hcommon_factor : ∀ (h t : Fin 6 → L), h ≠ 0 → t ≠ 0 →
        P = linForm6 h * linForm6 t → (∀ i : Fin 6, h i * t i = 0) →
        linForm6 h ∣ Q → False :=
      pure_quad_or_cubic_common_factor hsum hu hv hp0 hp1 hp2 hp3 hp4 hp5 hm_sum
        hd hQ_hom hQ_ma hQ0 hcr hPQ hV0_left hV0_irr_of_irr
    -- Dispatch on whether `linForm6 h ∣ Q`, `linForm6 t ∣ Q`, or neither!
    by_cases hHQ : linForm6 h ∣ Q
    · exact hcommon_factor h t hh_ne ht_ne hP_ht hdisj hHQ
    · by_cases hTQ : linForm6 t ∣ Q
      · exact hcommon_factor t h ht_ne hh_ne (by rw [hP_ht, mul_comm]) (fun i => by rw [mul_comm]; exact hdisj i) hTQ
      · -- Neither `H` nor `T` divides `Q` ⇒ both `H(V₁)` and `T(V₁)` divide every `P(V_j)`!
        -- Since `H, T` have disjoint support, `H(V₁)` and `T(V₁)` are non-associate primes ⇒ `P(V₁) ∣ P(V_j)`!
        have hHV0_prime : Prime (aeval (pureV u w v 0) (linForm6 h)) :=
          UniqueFactorizationMonoid.irreducible_iff_prime.mp (hV0_irr_of_irr _ (hlin_irr h hh_ne))
        have hTV0_prime : Prime (aeval (pureV u w v 0) (linForm6 t)) :=
          UniqueFactorizationMonoid.irreducible_iff_prime.mp (hV0_irr_of_irr _ (hlin_irr t ht_ne))
        have hndvd_H : ¬ aeval (pureV u w v 0) (linForm6 h) ∣ aeval (pureV u w v 0) Q := by
          rintro ⟨q, hq⟩; have h1 := congrArg (aeval σ0) hq; rw [hV0_left, map_mul, hV0_left] at h1
          exact hHQ ⟨aeval σ0 q, h1⟩
        have hndvd_T : ¬ aeval (pureV u w v 0) (linForm6 t) ∣ aeval (pureV u w v 0) Q := by
          rintro ⟨q, hq⟩; have h1 := congrArg (aeval σ0) hq; rw [hV0_left, map_mul, hV0_left] at h1
          exact hTQ ⟨aeval σ0 q, h1⟩
        have hndvd_TH : ¬ aeval (pureV u w v 0) (linForm6 t) ∣ aeval (pureV u w v 0) (linForm6 h) := by
          rintro ⟨q, hq⟩
          have h1 := congrArg (aeval σ0) hq; rw [hV0_left, map_mul, hV0_left] at h1
          -- `linForm6 h = linForm6 t * aeval σ0 q`: since both have degree 1, `aeval σ0 q = C c`!
          have hq_ne : aeval σ0 q ≠ 0 := fun hz => hh_ne (linForm6_eq_zero_iff.mp (by rw [h1, hz, mul_zero]))
          have hdeg_h : (linForm6 h).totalDegree = 1 := (by
            apply le_antisymm
            · refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
              refine le_trans (totalDegree_mul _ _) ?_; rw [totalDegree_C, zero_add]; exact (totalDegree_X _).le
            · by_contra hlt; have h0 : (linForm6 h).totalDegree = 0 := by omega
              have hC := totalDegree_eq_zero_iff_eq_C.mp h0
              exact (hlin_irr h hh_ne).not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr (fun hz => hh_ne (linForm6_eq_zero_iff.mp (by rw [hC, hz, map_zero])))).map C))
          have hdeg_t : (linForm6 t).totalDegree = 1 := (by
            apply le_antisymm
            · refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
              refine le_trans (totalDegree_mul _ _) ?_; rw [totalDegree_C, zero_add]; exact (totalDegree_X _).le
            · by_contra hlt; have h0 : (linForm6 t).totalDegree = 0 := by omega
              have hC := totalDegree_eq_zero_iff_eq_C.mp h0
              exact (hlin_irr t ht_ne).not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr (fun hz => ht_ne (linForm6_eq_zero_iff.mp (by rw [hC, hz, map_zero])))).map C))
          have hd' := totalDegree_mul_of_isDomain (fun hz => ht_ne (linForm6_eq_zero_iff.mp hz)) hq_ne
          rw [← h1, hdeg_h, hdeg_t] at hd'
          set c := (aeval σ0 q).coeff 0
          have hqC : aeval σ0 q = C c := totalDegree_eq_zero_iff_eq_C.mp (by omega)
          have hct : h = c • t := linForm6_injective (by
            rw [h1, hqC]; simp only [linForm6, Pi.smul_apply, smul_eq_mul, map_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring)
          obtain ⟨i₀, hi₀⟩ : ∃ i, h i ≠ 0 := by by_contra h'; push Not at h'; exact hh_ne (funext h')
          have hti₀ : t i₀ ≠ 0 := fun hz => hi₀ (by rw [hct]; simp [hz])
          exact mul_ne_zero hi₀ hti₀ (hdisj i₀)
        exact hno_all_dvd fun j => by
          have hc := hcr 0 j
          have hc' : aeval (pureV u w v 0) Q * aeval (pureV u w v j) P =
              aeval (pureV u w v j) Q * (aeval (pureV u w v 0) (linForm6 h) * aeval (pureV u w v 0) (linForm6 t)) := by
            conv_rhs at hc => rw [hP_ht, map_mul]
            exact hc
          have hdvd_H : aeval (pureV u w v 0) (linForm6 h) ∣ aeval (pureV u w v j) P :=
            (hHV0_prime.dvd_or_dvd ⟨aeval (pureV u w v j) Q * aeval (pureV u w v 0) (linForm6 t), by
              linear_combination hc'⟩).resolve_left hndvd_H
          have hdvd_T : aeval (pureV u w v 0) (linForm6 t) ∣ aeval (pureV u w v j) P :=
            (hTV0_prime.dvd_or_dvd ⟨aeval (pureV u w v j) Q * aeval (pureV u w v 0) (linForm6 h), by
              linear_combination hc'⟩).resolve_left hndvd_T
          obtain ⟨r, hr⟩ := hdvd_H
          rw [hr] at hdvd_T
          obtain ⟨s, hs⟩ := (hTV0_prime.dvd_or_dvd hdvd_T).resolve_left hndvd_TH
          refine ⟨s, ?_⟩
          rw [hr, hs, hP_ht, map_mul]; ring

/-! ## Section 5: Proposition 14.2 + Theorem 15.4 + Lemma 18.2 — Actual-rule bridge for repeated pure-level-2 -/

section Theorem154

variable {K : Type*} [Field K] [CharZero K] [Algebra K L]

/-- **Proposition 14.2 (Part 2)**: if `A₁ = 0`, `A₂` is squarefree and independent of slot `0`,
`A₂(0,0,0,1,1,1) ≠ 0`, and `C₁` is a right-difference form (`C₁` depends only on slots `4, 5, 6`
with sum of coefficients `0`), then `C₁ = 0`. -/
theorem pure_C1_eq_zero_of_A1_zero_repeated {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hGA : GenericAgree (evalP R))
    {x p q y₀ a₄ g4 g5 g6 : L}
    (hg4 : g4 ≠ 0) (hg6 : g6 ≠ 0) (hκ₂ : g4 + g5 + g6 ≠ 0)
    (ha₀ : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0)
    (hsol : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (const7Free R)) +
        y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) = 0)
    (hgrad : ∀ k : Fin 6,
      eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (const7Free R))) +
      y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (pivot7Free R))) =
      -(eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) *
        (![0, 0, 0, g4, g5, g6] : Fin 6 → L) k))
    (hA0 : homogeneousComponent 0 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) = 0)
    (hA1 : homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) = 0)
    (hC0 : homogeneousComponent 0 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) = 0)
    (hA2_d0 : (homogeneousComponent 2 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R))).degreeOf 0 = 0)
    (hA2_sqfree : ∀ i : Fin 6, (drop0 (homogeneousComponent 2 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R)))).degreeOf i ≤ 1)
    (hA2_right_ne : eval (![0, 0, 0, 1, 1, 1]) (drop0 (homogeneousComponent 2 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R)))) ≠ 0)
    (hC1_left0 : ∀ i : Fin 4, (homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R))).degreeOf (Fin.castAdd 3 i) = 0)
    (hC1_right_zero : eval (![0, 0, 0, 0, 1, 1, 1]) (homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R))) = 0) :
    homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
      C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) = 0 := by
  by_contra hC1_ne
  set κ₂ := g4 + g5 + g6
  set u := g4 / κ₂; set w := g5 / κ₂; set v := g6 / κ₂
  have hsum : u + w + v = 1 := by simp only [u, w, v]; rw [← add_div, ← add_div, div_self hκ₂]
  have hu : u ≠ 0 := div_ne_zero hg4 hκ₂
  have hv : v ≠ 0 := div_ne_zero hg6 hκ₂
  set Ashift := coefficientShift (upperLevel7 p q y₀) (pivot7Free R)
  set Cshift := coefficientShift (upperLevel7 p q y₀) (const7Free R) + C a₄ * Ashift
  have hcr_AC : ∀ l m : Fin 4,
      aeval (upperInputSeries hR ha₀ y₀ l) Ashift * aeval (upperInputSeries hR ha₀ y₀ m) Cshift =
      aeval (upperInputSeries hR ha₀ y₀ m) Ashift * aeval (upperInputSeries hR ha₀ y₀ l) Cshift := fun l m => by
    have h := cross_upperInputSeries hR hGA ha₀ y₀ l m
    simp only [Cshift, Ashift, map_add, map_mul, aeval_C]; linear_combination h
  have hA_low : ∀ d < 2, homogeneousComponent d Ashift = 0 := fun d hd => by
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> assumption
  have hC_low : ∀ d < 1, homogeneousComponent d Cshift = 0 := fun d hd => by
    have hd0 : d = 0 := by omega
    subst hd0; exact hC0
  have hC1_d0 : (homogeneousComponent 1 Cshift).degreeOf 0 = 0 := hC1_left0 0
  have hlead := pure_leading_cross_of_upperInputSeries hR hκ₂ ha₀ hsol hgrad hA_low hC_low hA2_d0 hC1_d0 hcr_AC
  set A2_6 := drop0 (homogeneousComponent 2 Ashift)
  set C1_6 := drop0 (homogeneousComponent 1 Cshift)
  set A2' := aeval (scaleRight6 κ₂) A2_6
  set C1' := aeval (scaleRight6 κ₂) C1_6
  have hA2_6_hom : A2_6.IsHomogeneous 2 := by
    intro d hd
    have := congrArg (fun F => F.coeff (Finsupp.mapDomain Fin.succ d)) (rename_succ_drop0 hA2_d0)
    rw [coeff_rename_mapDomain Fin.succ (Fin.succ_injective _)] at this
    have hhm := homogeneousComponent_isHomogeneous 2 Ashift (by rw [← this]; exact hd)
    rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj (Fin.succ_injective _)] at hhm
    exact hhm
  have hC1_6_hom : C1_6.IsHomogeneous 1 := by
    intro d hd
    have := congrArg (fun F => F.coeff (Finsupp.mapDomain Fin.succ d)) (rename_succ_drop0 hC1_d0)
    rw [coeff_rename_mapDomain Fin.succ (Fin.succ_injective _)] at this
    have hhm := homogeneousComponent_isHomogeneous 1 Cshift (by rw [← this]; exact hd)
    rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj (Fin.succ_injective _)] at hhm
    exact hhm
  have hsc : ∀ j : Fin 6, ∃ s : L, scaleRight6 κ₂ j = C s * X j := fun j => by
    fin_cases j
    · exact ⟨1, by simp [scaleRight6]⟩
    · exact ⟨1, by simp [scaleRight6]⟩
    · exact ⟨1, by simp [scaleRight6]⟩
    · exact ⟨κ₂, by simp [scaleRight6]⟩
    · exact ⟨κ₂, by simp [scaleRight6]⟩
    · exact ⟨κ₂, by simp [scaleRight6]⟩
  have hA2'_hom : A2'.IsHomogeneous 2 := by
    have h2 := homog2_sqfree_eq_quadForm15 hA2_6_hom hA2_sqfree
    have hdeg : ∀ (a b : Fin 6) (c : L), (aeval (scaleRight6 κ₂) (C c * X a * X b) : MvPolynomial (Fin 6) L).IsHomogeneous 2 := by
      intro a b c
      obtain ⟨sa, hsa⟩ := hsc a; obtain ⟨sb, hsb⟩ := hsc b
      simp only [map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq, hsa, hsb]
      have : C c * (C sa * X a) * (C sb * X b) = C (c * sa * sb) * (X a * X b) := by simp only [map_mul]; ring
      rw [this]; exact (isHomogeneous_C (Fin 6) _).mul ((isHomogeneous_X L _).mul (isHomogeneous_X L _))
    rw [show A2' = aeval (scaleRight6 κ₂) A2_6 from rfl, h2]; simp only [quadForm15, map_add]
    exact ((((((((((((((hdeg 0 1 _).add (hdeg 0 2 _)).add (hdeg 1 2 _)).add
      (hdeg 0 3 _)).add (hdeg 0 4 _)).add (hdeg 0 5 _)).add
      (hdeg 1 3 _)).add (hdeg 1 4 _)).add (hdeg 1 5 _)).add
      (hdeg 2 3 _)).add (hdeg 2 4 _)).add (hdeg 2 5 _)).add
      (hdeg 3 4 _)).add (hdeg 3 5 _)).add (hdeg 4 5 _)
  have hA2'_sqfree : ∀ i : Fin 6, A2'.degreeOf i ≤ 1 := by
    intro i; have h2 := homog2_sqfree_eq_quadForm15 hA2_6_hom hA2_sqfree
    have hterm : ∀ (a b : Fin 6) (c : L), a < b → (aeval (scaleRight6 κ₂) (C c * X a * X b) : MvPolynomial (Fin 6) L).degreeOf i ≤ 1 := by
      intro a b c hab
      obtain ⟨sa, hsa⟩ := hsc a; obtain ⟨sb, hsb⟩ := hsc b
      simp only [map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq, hsa, hsb]
      have : C c * (C sa * X a) * (C sb * X b) = C (c * sa * sb) * (X a * X b) := by simp only [map_mul]; ring
      rw [this]; refine le_trans (degreeOf_mul_le _ _ _) ?_; rw [degreeOf_C, zero_add]
      refine le_trans (degreeOf_mul_le _ _ _) ?_; rw [degreeOf_X, degreeOf_X]
      by_cases ha : i = a <;> by_cases hb : i = b
      · subst ha; exact absurd hb (ne_of_lt hab)
      · simp [ha, ne_of_lt hab]
      · simp [hb, ne_of_gt hab]
      · simp [ha, hb]
    have hadd : ∀ {A B : MvPolynomial (Fin 6) L}, A.degreeOf i ≤ 1 → B.degreeOf i ≤ 1 →
        (A + B).degreeOf i ≤ 1 := fun hA hB => le_trans (degreeOf_add_le _ _ _) (max_le hA hB)
    rw [show A2' = aeval (scaleRight6 κ₂) A2_6 from rfl, h2]; simp only [quadForm15, map_add]
    exact hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd
      (hterm 0 1 _ (by decide)) (hterm 0 2 _ (by decide))) (hterm 1 2 _ (by decide)))
      (hterm 0 3 _ (by decide))) (hterm 0 4 _ (by decide))) (hterm 0 5 _ (by decide)))
      (hterm 1 3 _ (by decide))) (hterm 1 4 _ (by decide))) (hterm 1 5 _ (by decide)))
      (hterm 2 3 _ (by decide))) (hterm 2 4 _ (by decide))) (hterm 2 5 _ (by decide)))
      (hterm 3 4 _ (by decide))) (hterm 3 5 _ (by decide))) (hterm 4 5 _ (by decide))
  -- Write `C1' = linForm6 ![0, 0, 0, d4, d5, d6]`!
  let d4 : L := C1'.coeff (Finsupp.single 3 1)
  let d5 : L := C1'.coeff (Finsupp.single 4 1)
  let d6 : L := C1'.coeff (Finsupp.single 5 1)
  have hC1'_hom : C1'.IsHomogeneous 1 := by
    rw [show C1' = aeval (scaleRight6 κ₂) C1_6 from rfl, homog1_eq_linForm6 hC1_6_hom]
    simp only [linForm6, Fin.sum_univ_six, map_add, map_mul, aeval_C, aeval_X,
      MvPolynomial.algebraMap_eq, scaleRight6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hCX : ∀ (c : L) (k : Fin 6), (C c * X k : MvPolynomial (Fin 6) L).IsHomogeneous 1 := fun c k =>
      (isHomogeneous_C (Fin 6) c).mul (isHomogeneous_X L k)
    have hCCX : ∀ (c1 c2 : L) (k : Fin 6), (C c1 * (C c2 * X k) : MvPolynomial (Fin 6) L).IsHomogeneous 1 :=
      fun c1 c2 k => by rw [← mul_assoc, ← map_mul]; exact hCX _ k
    exact (((((hCX _ 0).add (hCX _ 1)).add (hCX _ 2)).add (hCCX _ _ 3)).add (hCCX _ _ 4)).add (hCCX _ _ 5)
  have hC1'_left0 : ∀ i : Fin 3, C1'.coeff (Finsupp.single (Fin.castAdd 3 i) 1) = 0 := by
    intro i
    have h1 : C1_6.coeff (Finsupp.single (Fin.castAdd 3 i) 1) = 0 := by
      by_contra hne
      have := congrArg (fun F => F.coeff (Finsupp.mapDomain Fin.succ (Finsupp.single (Fin.castAdd 3 i) 1))) (rename_succ_drop0 hC1_d0)
      rw [coeff_rename_mapDomain Fin.succ (Fin.succ_injective _), Finsupp.mapDomain_single] at this
      have hms : Finsupp.single (Fin.castAdd 3 i).succ 1 ∈ (homogeneousComponent 1 Cshift).support :=
        mem_support_iff.mpr (by rw [← this]; exact hne)
      have hdeg := hC1_left0 i.succ
      have hle := le_degreeOf_of_mem_support (Fin.castAdd 3 i).succ hms
      have heq_idx : (Fin.castAdd 3 i).succ = Fin.castAdd 3 i.succ := by fin_cases i <;> rfl
      rw [heq_idx] at hle; simp at hle; omega
    -- `C1'` agrees with `C1_6` on slots `0, 1, 2`!
    have hev : C1'.coeff (Finsupp.single (Fin.castAdd 3 i) 1) = C1_6.coeff (Finsupp.single (Fin.castAdd 3 i) 1) := by
      have h1' := congrArg (eval (Pi.single (Fin.castAdd 3 i) (1 : L))) (homog1_eq_linForm6 hC1'_hom)
      have h2' := congrArg (eval (Pi.single (Fin.castAdd 3 i) (1 : L))) (homog1_eq_linForm6 hC1_6_hom)
      have hev_lin : ∀ F : MvPolynomial (Fin 6) L, F.IsHomogeneous 1 →
          eval (Pi.single (Fin.castAdd 3 i) (1 : L)) F = F.coeff (Finsupp.single (Fin.castAdd 3 i) 1) := fun F hF => by
        conv_lhs => rw [homog1_eq_linForm6 hF]
        simp only [linForm6, map_sum, map_mul, eval_C, eval_X]
        rw [Finset.sum_eq_single (Fin.castAdd 3 i)]
        · simp
        · intro b _ hb; simp [Pi.single_apply, hb]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [← hev_lin C1' hC1'_hom, ← hev_lin C1_6 hC1_6_hom]
      have hev_sc : ∀ G : MvPolynomial (Fin 6) L,
          eval (Pi.single (Fin.castAdd 3 i) (1 : L)) (aeval (scaleRight6 κ₂) G) =
          eval (Pi.single (Fin.castAdd 3 i) (1 : L)) G := fun G => by
        induction G using MvPolynomial.induction_on with
        | C c => simp
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
        | mul_X a j ha =>
          simp only [map_mul, ha, aeval_X, eval_X]
          congr 1; fin_cases i <;> fin_cases j <;> simp [scaleRight6, Pi.single_apply]
      exact hev_sc C1_6
    rw [hev, h1]
  have hC1'_eq : C1' = linForm6 ![0, 0, 0, d4, d5, d6] := by
    rw [homog1_eq_linForm6 hC1'_hom]
    congr 1; funext i; fin_cases i
    · exact hC1'_left0 0
    · exact hC1'_left0 1
    · exact hC1'_left0 2
    · rfl
    · rfl
    · rfl
  have hd_sum : d4 + d5 + d6 = 0 := by
    have hev_sc : ∀ G : MvPolynomial (Fin 6) L,
        eval (![0, 0, 0, κ₂⁻¹, κ₂⁻¹, κ₂⁻¹]) (aeval (scaleRight6 κ₂) G) =
        eval (![0, 0, 0, 1, 1, 1]) G := fun G => by
      induction G using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a j ha =>
        simp only [map_mul, ha, aeval_X, eval_X]
        congr 1; fin_cases j <;> simp [scaleRight6, mul_inv_cancel₀ hκ₂]
    have h1 : eval (![0, 0, 0, κ₂⁻¹, κ₂⁻¹, κ₂⁻¹]) C1' = κ₂⁻¹ * (d4 + d5 + d6) := by
      rw [hC1'_eq]; simp [linForm6, Fin.sum_univ_six]; ring
    have h2 : eval (![0, 0, 0, 1, 1, 1]) C1_6 = eval (![0, 0, 0, 0, 1, 1, 1]) (homogeneousComponent 1 Cshift) := by
      have h := congrArg (eval (![0, 0, 0, 0, 1, 1, 1])) (rename_succ_drop0 hC1_d0)
      rw [eval_rename] at h
      have hfn : (![0, 0, 0, 0, 1, 1, 1] : Fin 7 → L) ∘ Fin.succ = ![0, 0, 0, 1, 1, 1] := by
        funext i; fin_cases i <;> rfl
      conv_lhs => rw [← hfn]
      exact h
    rw [show C1' = aeval (scaleRight6 κ₂) C1_6 from rfl, hev_sc, h2, hC1_right_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (inv_ne_zero hκ₂)
  have hd_ne : d4 ≠ 0 ∨ d5 ≠ 0 ∨ d6 ≠ 0 := by
    by_contra h; push Not at h
    have hC1'0 : C1' = 0 := by rw [hC1'_eq, h.1, h.2.1, h.2.2]; simp [linForm6, Fin.sum_univ_six]
    let invS : Fin 6 → MvPolynomial (Fin 6) L := ![X 0, X 1, X 2, C κ₂⁻¹ * X 3, C κ₂⁻¹ * X 4, C κ₂⁻¹ * X 5]
    have hC1_6_0 : C1_6 = 0 := by
      have h1 := congrArg (aeval invS) hC1'0
      rw [map_zero, aeval_aeval_eq] at h1
      have hκi : (C κ₂ * C κ₂⁻¹ : MvPolynomial (Fin 6) L) = 1 := by rw [← map_mul, mul_inv_cancel₀ hκ₂, map_one]
      have hfun : (fun i : Fin 6 => aeval invS (scaleRight6 κ₂ i)) = X := by
        funext i; fin_cases i
        · simp [invS, scaleRight6]
        · simp [invS, scaleRight6]
        · simp [invS, scaleRight6]
        · change aeval invS (C κ₂ * X 3) = X 3
          simp only [invS, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          linear_combination X 3 * hκi
        · change aeval invS (C κ₂ * X 4) = X 4
          simp only [invS, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          linear_combination X 4 * hκi
        · change aeval invS (C κ₂ * X 5) = X 5
          simp only [invS, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          linear_combination X 5 * hκi
      rwa [hfun, aeval_X_left_apply] at h1
    exact hC1_ne (by rw [← rename_succ_drop0 hC1_d0, show drop0 (homogeneousComponent 1 Cshift) = C1_6 from rfl, hC1_6_0, map_zero])
  have hA2'_eq := homog2_sqfree_eq_quadForm15 hA2'_hom hA2'_sqfree
  -- Apply Lemma 14.1 (`right_diff_quad_eq_zero`) ⇒ `A2' = 0`!
  have hA2'0 : A2' = 0 := by
    rw [hA2'_eq]
    refine right_diff_quad_eq_zero hsum hu hv hd_sum hd_ne fun l m => ?_
    rw [← hA2'_eq, ← hC1'_eq]; exact hlead l m
  -- Contradicts `hA2_right_ne`!
  have hev_sc : eval (![0, 0, 0, κ₂⁻¹, κ₂⁻¹, κ₂⁻¹]) A2' = eval (![0, 0, 0, 1, 1, 1]) A2_6 := by
    have h : ∀ G : MvPolynomial (Fin 6) L,
        eval (![0, 0, 0, κ₂⁻¹, κ₂⁻¹, κ₂⁻¹]) (aeval (scaleRight6 κ₂) G) = eval (![0, 0, 0, 1, 1, 1]) G := fun G => by
      induction G using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a j ha => simp only [map_mul, ha, aeval_X, eval_X]; congr 1; fin_cases j <;> simp [scaleRight6, mul_inv_cancel₀ hκ₂]
    exact h A2_6
  rw [hA2'0, map_zero] at hev_sc
  exact hA2_right_ne hev_sc.symm

/-- **Theorem 15.4 + Lemma 18.2** (`docs/conjectures/o2-rds-astra.md` §§15.5, 18.2):
Given `Lemma151Cert L`, in the repeated pure-level-2 setting `G = (0, 0, 0; g4, g5, g6)` with
`g4 ≠ 0`, `g6 ≠ 0`, `κ₂ = g4 + g5 + g6 ≠ 0`, no multiaffine generically agreeing rule `R` can
have `A₁ = C₁ = 0` at `μ = upperLevel7 p q y₀` with `A₂` squarefree, `B_{A₂}(τold, -) = 0`,
`A₂(0,0,0,1,1,1) ≠ 0`, `C₂(0,0,0,1,1,1) = 0`, and `C₃(0,0,0,1,1,1) ≠ 0` (covering both
nonconstant and constant prefactor `M` as in Lemma 18.2). -/
theorem false_of_pureLevel2_repeated_A1_C1_zero (h151 : Lemma151Cert L)
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hGA : GenericAgree (evalP R))
    {x p q y₀ a₄ g4 g5 g6 : L}
    (hg4 : g4 ≠ 0) (hg6 : g6 ≠ 0) (hκ₂ : g4 + g5 + g6 ≠ 0)
    (ha₀ : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0)
    (hsol : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (const7Free R)) +
        y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) = 0)
    (hgrad : ∀ k : Fin 6,
      eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (const7Free R))) +
      y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (pivot7Free R))) =
      -(eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) *
        (![0, 0, 0, g4, g5, g6] : Fin 6 → L) k))
    (hA0 : homogeneousComponent 0 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) = 0)
    (hA1 : homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) = 0)
    (hC0 : homogeneousComponent 0 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) = 0)
    (hC1 : homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) = 0)
    (hA2_d0 : (homogeneousComponent 2 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R))).degreeOf 0 = 0)
    (hC2_d0 : (homogeneousComponent 2 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R))).degreeOf 0 = 0)
    (hA2_sqfree : ∀ i : Fin 6, (drop0 (homogeneousComponent 2 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R)))).degreeOf i ≤ 1)
    (hC2_sqfree : ∀ i : Fin 6, (drop0 (homogeneousComponent 2 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R)))).degreeOf i ≤ 1)
    (hA2_pol_tau : ∀ v : Fin 6 → L,
      let A2 := drop0 (homogeneousComponent 2 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R)))
      let τold : Fin 6 → L := ![1, 1, 1, g4 + g5 + g6, g4 + g5 + g6, g4 + g5 + g6]
      eval (fun i => v i + τold i) A2 - eval v A2 - eval τold A2 = 0)
    (hA2_right_ne : eval (![0, 0, 0, 1, 1, 1]) (drop0 (homogeneousComponent 2 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R)))) ≠ 0)
    (hC2_right_zero : eval (![0, 0, 0, 1, 1, 1]) (drop0 (homogeneousComponent 2 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R)))) = 0)
    (hC3_d0 : homogeneousComponent 2 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) = 0 →
      (homogeneousComponent 3 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R))).degreeOf 0 = 0)
    (hC3_ma : ∀ i : Fin 6, (drop0 (homogeneousComponent 3 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R)))).degreeOf i ≤ 1)
    (hC3_right_ne : eval (![0, 0, 0, 1, 1, 1]) (drop0 (homogeneousComponent 3 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R)))) ≠ 0) :
    False := by
  set κ₂ := g4 + g5 + g6
  set u := g4 / κ₂; set w := g5 / κ₂; set v := g6 / κ₂
  have hsum : u + w + v = 1 := by simp only [u, w, v]; rw [← add_div, ← add_div, div_self hκ₂]
  have hu : u ≠ 0 := div_ne_zero hg4 hκ₂
  have hv : v ≠ 0 := div_ne_zero hg6 hκ₂
  set Ashift := coefficientShift (upperLevel7 p q y₀) (pivot7Free R)
  set Cshift := coefficientShift (upperLevel7 p q y₀) (const7Free R) + C a₄ * Ashift
  have hcr_AC : ∀ l m : Fin 4,
      aeval (upperInputSeries hR ha₀ y₀ l) Ashift * aeval (upperInputSeries hR ha₀ y₀ m) Cshift =
      aeval (upperInputSeries hR ha₀ y₀ m) Ashift * aeval (upperInputSeries hR ha₀ y₀ l) Cshift := fun l m => by
    have h := cross_upperInputSeries hR hGA ha₀ y₀ l m
    simp only [Cshift, Ashift, map_add, map_mul, aeval_C]; linear_combination h
  have hA_low : ∀ d < 2, homogeneousComponent d Ashift = 0 := fun d hd => by
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> assumption
  have hC_low2 : ∀ d < 2, homogeneousComponent d Cshift = 0 := fun d hd => by
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> assumption
  -- Normalize `A2' = aeval (scaleRight6 κ₂) (drop0 A₂)` and `C2' = aeval (scaleRight6 κ₂) (drop0 C₂)`!
  set A2_6 := drop0 (homogeneousComponent 2 Ashift)
  set C2_6 := drop0 (homogeneousComponent 2 Cshift)
  set A2' := aeval (scaleRight6 κ₂) A2_6
  set C2' := aeval (scaleRight6 κ₂) C2_6
  have hsc : ∀ j : Fin 6, ∃ s : L, scaleRight6 κ₂ j = C s * X j := fun j => by
    fin_cases j
    · exact ⟨1, by simp [scaleRight6]⟩
    · exact ⟨1, by simp [scaleRight6]⟩
    · exact ⟨1, by simp [scaleRight6]⟩
    · exact ⟨κ₂, by simp [scaleRight6]⟩
    · exact ⟨κ₂, by simp [scaleRight6]⟩
    · exact ⟨κ₂, by simp [scaleRight6]⟩
  have hscale_hom : ∀ {k : ℕ} (F : MvPolynomial (Fin 7) L), F.IsHomogeneous k → F.degreeOf 0 = 0 →
      (aeval (scaleRight6 κ₂) (drop0 F)).IsHomogeneous k := by
    intro k F hF hF0
    have h6 : (drop0 F).IsHomogeneous k := by
      intro d hd
      have := congrArg (fun P => P.coeff (Finsupp.mapDomain Fin.succ d)) (rename_succ_drop0 hF0)
      rw [coeff_rename_mapDomain Fin.succ (Fin.succ_injective _)] at this
      have hhm := hF (by rw [← this]; exact hd)
      rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj (Fin.succ_injective _)] at hhm
      exact hhm
    -- `scaleRight6 κ₂` scales each variable by a constant, preserving homogeneity!
    choose s hs using hsc
    have heq : aeval (scaleRight6 κ₂) (drop0 F) =
        ∑ m ∈ (drop0 F).support, C ((drop0 F).coeff m * ∏ i : Fin 6, s i ^ m i) * monomial m 1 := by
      conv_lhs => rw [(drop0 F).as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), MvPolynomial.algebraMap_eq]
      simp_rw [hs, mul_pow, Finset.prod_mul_distrib, map_mul, map_prod, map_pow]
      rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]; ring
    rw [heq]
    refine IsHomogeneous.sum _ _ _ fun m hm => ?_
    have hwm := h6 (mem_support_iff.mp hm)
    have hmon : (monomial m (1 : L)).IsHomogeneous k := by
      intro d hd
      rw [coeff_monomial] at hd
      split_ifs at hd with hmd
      · subst hmd; exact hwm
      · exact absurd rfl hd
    have h0k : 0 + k = k := zero_add k
    exact h0k ▸ (isHomogeneous_C (Fin 6) _).mul hmon
  have hscale_ma : ∀ (G : MvPolynomial (Fin 6) L), (∀ i : Fin 6, G.degreeOf i ≤ 1) →
      ∀ i : Fin 6, (aeval (scaleRight6 κ₂) G).degreeOf i ≤ 1 := by
    intro G hG i
    choose s hs using hsc
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm => ?_
    by_contra hgt; push Not at hgt
    apply (mem_support_iff.mp hm)
    rw [G.as_sum, map_sum, coeff_sum]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), MvPolynomial.algebraMap_eq]
    simp_rw [hs, mul_pow, Finset.prod_mul_distrib]
    have hmon : (C (G.coeff n) * ((∏ j : Fin 6, C (s j) ^ n j) * ∏ j : Fin 6, X j ^ n j) : MvPolynomial (Fin 6) L) =
        C (G.coeff n * ∏ j : Fin 6, s j ^ n j) * monomial n 1 := by
      rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_prod]
      simp_rw [map_pow]; ring
    rw [hmon, coeff_C_mul, coeff_monomial]
    have hne : n ≠ m := fun heq => by
      have h1 := (le_degreeOf_of_mem_support i hn).trans (hG i); subst heq; omega
    simp [hne]
  have hA2'_hom := hscale_hom (homogeneousComponent 2 Ashift) (homogeneousComponent_isHomogeneous 2 Ashift) hA2_d0
  have hA2'_sqfree := hscale_ma A2_6 hA2_sqfree
  have hA2'_eq := homog2_sqfree_eq_quadForm15 hA2'_hom hA2'_sqfree
  -- Check polar `B_{A2'}(τ, -) = 0` and `∑ m_{ij} ≠ 0`!
  have heval_sc : ∀ (v : Fin 6 → L) (G : MvPolynomial (Fin 6) L),
      eval v (aeval (scaleRight6 κ₂) G) = eval (fun i : Fin 6 => if i.val < 3 then v i else κ₂ * v i) G := by
    intro v G; induction G using MvPolynomial.induction_on with
    | C c => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a j ha => simp only [map_mul, ha, aeval_X, eval_X]; congr 1; fin_cases j <;> simp [scaleRight6]
  have hA2'_pol : ∀ v : Fin 6 → L, eval (fun i => v i + 1) A2' - eval v A2' - eval (fun _ => 1) A2' = 0 := by
    intro v
    simp only [A2', heval_sc]
    have hadd : (fun i : Fin 6 => if i.val < 3 then v i + 1 else κ₂ * (v i + 1)) =
        (fun i : Fin 6 => (if i.val < 3 then v i else κ₂ * v i) + (![1, 1, 1, κ₂, κ₂, κ₂] : Fin 6 → L) i) := by
      funext i; fin_cases i <;> simp [mul_add]
    have h1 : (fun i : Fin 6 => if i.val < 3 then (1 : L) else κ₂ * 1) = ![1, 1, 1, κ₂, κ₂, κ₂] := by
      funext i; fin_cases i <;> simp
    rw [hadd, h1]; exact hA2_pol_tau _
  let c (a b : Fin 6) : L := A2'.coeff (Finsupp.single a 1 + Finsupp.single b 1)
  have hA2'_eval : ∀ v : Fin 6 → L, eval v A2' =
      c 0 1 * v 0 * v 1 + c 0 2 * v 0 * v 2 + c 1 2 * v 1 * v 2 +
      c 0 3 * v 0 * v 3 + c 0 4 * v 0 * v 4 + c 0 5 * v 0 * v 5 +
      c 1 3 * v 1 * v 3 + c 1 4 * v 1 * v 4 + c 1 5 * v 1 * v 5 +
      c 2 3 * v 2 * v 3 + c 2 4 * v 2 * v 4 + c 2 5 * v 2 * v 5 +
      c 3 4 * v 3 * v 4 + c 3 5 * v 3 * v 5 + c 4 5 * v 4 * v 5 := fun v => by
    have hA2'_eq' : A2' = quadForm15 (c 0 1) (c 0 2) (c 1 2) (c 0 3) (c 0 4) (c 0 5)
        (c 1 3) (c 1 4) (c 1 5) (c 2 3) (c 2 4) (c 2 5) (c 3 4) (c 3 5) (c 4 5) := hA2'_eq
    conv_lhs => rw [hA2'_eq']
    simp [quadForm15, c]
  have hp0 : c 0 1 + c 0 2 + c 0 3 + c 0 4 + c 0 5 = 0 := by
    have h := hA2'_pol (Pi.single 0 1); rw [hA2'_eval, hA2'_eval, hA2'_eval] at h
    simp at h; linear_combination h
  have hp1 : c 0 1 + c 1 2 + c 1 3 + c 1 4 + c 1 5 = 0 := by
    have h := hA2'_pol (Pi.single 1 1); rw [hA2'_eval, hA2'_eval, hA2'_eval] at h
    simp at h; linear_combination h
  have hp2 : c 0 2 + c 1 2 + c 2 3 + c 2 4 + c 2 5 = 0 := by
    have h := hA2'_pol (Pi.single 2 1); rw [hA2'_eval, hA2'_eval, hA2'_eval] at h
    simp at h; linear_combination h
  have hp3 : c 0 3 + c 1 3 + c 2 3 + c 3 4 + c 3 5 = 0 := by
    have h := hA2'_pol (Pi.single 3 1); rw [hA2'_eval, hA2'_eval, hA2'_eval] at h
    simp at h; linear_combination h
  have hp4 : c 0 4 + c 1 4 + c 2 4 + c 3 4 + c 4 5 = 0 := by
    have h := hA2'_pol (Pi.single 4 1); rw [hA2'_eval, hA2'_eval, hA2'_eval] at h
    simp at h; linear_combination h
  have hp5 : c 0 5 + c 1 5 + c 2 5 + c 3 5 + c 4 5 = 0 := by
    have h := hA2'_pol (Pi.single 5 1); rw [hA2'_eval, hA2'_eval, hA2'_eval] at h
    simp at h; linear_combination h
  have hm_sum : c 0 3 + c 0 4 + c 0 5 + c 1 3 + c 1 4 + c 1 5 + c 2 3 + c 2 4 + c 2 5 ≠ 0 := by
    intro h0
    have hps : c 3 4 + c 3 5 + c 4 5 = 0 := by
      have h2 : (2 : L) ≠ 0 := by norm_num
      have : 2 * (c 3 4 + c 3 5 + c 4 5) = 0 := by linear_combination hp3 + hp4 + hp5 - h0
      exact (mul_eq_zero.mp this).resolve_left h2
    have hev : eval (![0, 0, 0, κ₂⁻¹, κ₂⁻¹, κ₂⁻¹]) A2' = κ₂⁻¹ * κ₂⁻¹ * (c 3 4 + c 3 5 + c 4 5) := by
      rw [hA2'_eval]; simp; ring
    have hev2 : eval (![0, 0, 0, κ₂⁻¹, κ₂⁻¹, κ₂⁻¹]) A2' = eval (![0, 0, 0, 1, 1, 1]) A2_6 := by
      rw [show A2' = aeval (scaleRight6 κ₂) A2_6 from rfl, heval_sc]
      refine congrArg (fun f => eval f A2_6) (funext fun i => ?_)
      fin_cases i <;> simp [mul_inv_cancel₀ hκ₂]
    rw [hps, mul_zero] at hev; exact hA2_right_ne (hev2.symm.trans hev)
  -- Step 1 (order 4): apply Lemma 15.3 (`d = 2`) to `(A2', C2')` ⇒ `C2' = C k * A2'` ⇒ `k = 0` ⇒ `C₂ = 0`!
  have hlead4 := pure_leading_cross_of_upperInputSeries hR hκ₂ ha₀ hsol hgrad hA_low hC_low2 hA2_d0 hC2_d0 hcr_AC
  have hC2'_hom := hscale_hom (homogeneousComponent 2 Cshift) (homogeneousComponent_isHomogeneous 2 Cshift) hC2_d0
  have hC2'_ma := hscale_ma C2_6 hC2_sqfree
  obtain ⟨k, hk⟩ := (pure_quad_or_cubic_of_cross h151 hsum hu hv hp0 hp1 hp2 hp3 hp4 hp5 hm_sum
    (Or.inl rfl) hC2'_hom hC2'_ma fun l m => by rw [← hA2'_eq]; linear_combination -(hlead4 l m)).1 rfl
  rw [← hA2'_eq] at hk
  change C2' = C k * A2' at hk
  have hk0 : k = 0 := by
    have hev := congrArg (eval (![0, 0, 0, κ₂⁻¹, κ₂⁻¹, κ₂⁻¹])) hk
    rw [map_mul, eval_C] at hev
    have hA_ev : eval (![0, 0, 0, κ₂⁻¹, κ₂⁻¹, κ₂⁻¹]) A2' = eval (![0, 0, 0, 1, 1, 1]) A2_6 := by
      rw [show A2' = aeval (scaleRight6 κ₂) A2_6 from rfl, heval_sc]
      refine congrArg (fun f => eval f A2_6) (funext fun i => ?_)
      fin_cases i <;> simp [mul_inv_cancel₀ hκ₂]
    have hC_ev : eval (![0, 0, 0, κ₂⁻¹, κ₂⁻¹, κ₂⁻¹]) C2' = eval (![0, 0, 0, 1, 1, 1]) C2_6 := by
      rw [show C2' = aeval (scaleRight6 κ₂) C2_6 from rfl, heval_sc]
      refine congrArg (fun f => eval f C2_6) (funext fun i => ?_)
      fin_cases i <;> simp [mul_inv_cancel₀ hκ₂]
    rw [hA_ev, hC_ev, hC2_right_zero] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_right hA2_right_ne
  have hC2'0 : C2' = 0 := by rw [hk, hk0, map_zero, zero_mul]
  let invS : Fin 6 → MvPolynomial (Fin 6) L := ![X 0, X 1, X 2, C κ₂⁻¹ * X 3, C κ₂⁻¹ * X 4, C κ₂⁻¹ * X 5]
  have hC2_6_0 : C2_6 = 0 := by
    have h1 := congrArg (aeval invS) hC2'0
    rw [map_zero, aeval_aeval_eq] at h1
    have hκi : (C κ₂ * C κ₂⁻¹ : MvPolynomial (Fin 6) L) = 1 := by rw [← map_mul, mul_inv_cancel₀ hκ₂, map_one]
    have hfun : (fun i : Fin 6 => aeval invS (scaleRight6 κ₂ i)) = X := by
      funext i; fin_cases i
      · simp [invS, scaleRight6]
      · simp [invS, scaleRight6]
      · simp [invS, scaleRight6]
      · change aeval invS (C κ₂ * X 3) = X 3
        simp only [invS, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination X 3 * hκi
      · change aeval invS (C κ₂ * X 4) = X 4
        simp only [invS, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination X 4 * hκi
      · change aeval invS (C κ₂ * X 5) = X 5
        simp only [invS, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination X 5 * hκi
    rwa [hfun, aeval_X_left_apply] at h1
  have hC2_0 : homogeneousComponent 2 Cshift = 0 := by
    rw [← rename_succ_drop0 hC2_d0, show drop0 (homogeneousComponent 2 Cshift) = C2_6 from rfl, hC2_6_0, map_zero]
  -- Step 2 (order 5): apply Lemma 15.3 (`d = 3`) to `(A2', C3')` ⇒ `C3' = 0` ⇒ contradicts `hC3_right_ne`!
  have hC3_d0' := hC3_d0 hC2_0
  have hC_low3 : ∀ d < 3, homogeneousComponent d Cshift = 0 := fun d hd => by
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> assumption
  have hlead5 := pure_leading_cross_of_upperInputSeries hR hκ₂ ha₀ hsol hgrad hA_low hC_low3 hA2_d0 hC3_d0' hcr_AC
  set C3_6 := drop0 (homogeneousComponent 3 Cshift)
  set C3' := aeval (scaleRight6 κ₂) C3_6
  have hC3'_hom := hscale_hom (homogeneousComponent 3 Cshift) (homogeneousComponent_isHomogeneous 3 Cshift) hC3_d0'
  have hC3'_ma := hscale_ma C3_6 hC3_ma
  have hC3'0 : C3' = 0 :=
    (pure_quad_or_cubic_of_cross h151 hsum hu hv hp0 hp1 hp2 hp3 hp4 hp5 hm_sum
      (Or.inr rfl) hC3'_hom hC3'_ma fun l m => by rw [← hA2'_eq]; linear_combination -(hlead5 l m)).2 rfl
  have hC3_ev : eval (![0, 0, 0, κ₂⁻¹, κ₂⁻¹, κ₂⁻¹]) C3' = eval (![0, 0, 0, 1, 1, 1]) C3_6 := by
    rw [show C3' = aeval (scaleRight6 κ₂) C3_6 from rfl, heval_sc]
    refine congrArg (fun f => eval f C3_6) (funext fun i => ?_)
    fin_cases i <;> simp [mul_inv_cancel₀ hκ₂]
  rw [hC3'0, map_zero] at hC3_ev
  exact hC3_right_ne hC3_ev.symm

/-- Unconditional form of `false_of_pureLevel2_repeated_A1_C1_zero`, discharging `Lemma151Cert L`
via `lemma151Cert L`. -/
theorem false_of_pureLevel2_repeated_A1_C1_zero_unconditional
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hGA : GenericAgree (evalP R))
    {x p q y₀ a₄ g4 g5 g6 : L}
    (hg4 : g4 ≠ 0) (hg6 : g6 ≠ 0) (hκ₂ : g4 + g5 + g6 ≠ 0)
    (ha₀ : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0)
    (hsol : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (const7Free R)) +
        y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) = 0)
    (hgrad : ∀ k : Fin 6,
      eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (const7Free R))) +
      y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (pivot7Free R))) =
      -(eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) *
        (![0, 0, 0, g4, g5, g6] : Fin 6 → L) k))
    (hA0 : homogeneousComponent 0 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) = 0)
    (hA1 : homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) = 0)
    (hC0 : homogeneousComponent 0 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) = 0)
    (hC1 : homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) = 0)
    (hA2_d0 : (homogeneousComponent 2 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R))).degreeOf 0 = 0)
    (hC2_d0 : (homogeneousComponent 2 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R))).degreeOf 0 = 0)
    (hA2_sqfree : ∀ i : Fin 6, (drop0 (homogeneousComponent 2 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R)))).degreeOf i ≤ 1)
    (hC2_sqfree : ∀ i : Fin 6, (drop0 (homogeneousComponent 2 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R)))).degreeOf i ≤ 1)
    (hA2_pol_tau : ∀ v : Fin 6 → L,
      let A2 := drop0 (homogeneousComponent 2 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R)))
      let τold : Fin 6 → L := ![1, 1, 1, g4 + g5 + g6, g4 + g5 + g6, g4 + g5 + g6]
      eval (fun i => v i + τold i) A2 - eval v A2 - eval τold A2 = 0)
    (hA2_right_ne : eval (![0, 0, 0, 1, 1, 1]) (drop0 (homogeneousComponent 2 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R)))) ≠ 0)
    (hC2_right_zero : eval (![0, 0, 0, 1, 1, 1]) (drop0 (homogeneousComponent 2 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R)))) = 0)
    (hC3_d0 : homogeneousComponent 2 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) = 0 →
      (homogeneousComponent 3 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R))).degreeOf 0 = 0)
    (hC3_ma : ∀ i : Fin 6, (drop0 (homogeneousComponent 3 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R)))).degreeOf i ≤ 1)
    (hC3_right_ne : eval (![0, 0, 0, 1, 1, 1]) (drop0 (homogeneousComponent 3 (coefficientShift (upperLevel7 p q y₀) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R)))) ≠ 0) :
    False :=
  false_of_pureLevel2_repeated_A1_C1_zero (lemma151Cert L) hR hGA hg4 hg6 hκ₂ ha₀ hsol hgrad
    hA0 hA1 hC0 hC1 hA2_d0 hC2_d0 hA2_sqfree hC2_sqfree hA2_pol_tau hA2_right_ne hC2_right_zero
    hC3_d0 hC3_ma hC3_right_ne

end Theorem154

end

end IntegrableSystems.CubeType.O2ResidualD2Moving
