module

public import IntegrableSystems.Classification.O2Pt.PtOrbit
public import IntegrableSystems.Classification.CubeTypeO2SepQuartic

/-!
# O2-pt Separation for Quartic Binomials

We prove complete, sharp `O2-pt` separation for all seven generically agreeing quartic binomials
`B_i(κ) = X_{S_i} - κ X_{S_iᶜ}` (`i ∈ agreeingIndices = {4, 7, 9, 15, 22, 29, 33}`, `κ ≠ 0`):

* `cplBinomial_stabilizer_diag_or_antidiag`: over `[CharZero K]`, every common Möbius stabilizer
  element of `cplBinomial A l` (`A.card = 4` or `A ∈ {∅, univ}`, `l ≠ 0`) is either diagonal
  `(a, 0, 0, d)` or anti-diagonal `(0, b, c, 0)`.
* `cubePull_cplBinomial_gpow_diag` & `cubePull_cplBinomial_gpow_antidiag`: exact closed-form
  formulas for `cubePull (cplBinomial A l) (v ↦ gpow m (vertexWt v))` for diagonal and
  anti-diagonal `m`.
* **Four `LatticeClosed` families** partitioning all GA quartic binomials up to `U0PtEquiv`:
  1. `Wt6NonPmFamily i κ` (`i ∈ {4, 7, 9, 15}`, `κ ≠ 0`, `κ² ≠ 1`): balanced binomials away from
     `±1` are `LatticeClosed` (diagonal stabilizers fix `κ`, no anti-diagonal stabilizer exists).
  2. `Pm15Family` (`i = 15`, `κ² = 1`, together with `∏X - l`): `LatticeClosed`.
  3. `RigidOrbitFamily S` for `S = {1, 4, 5, 7}` (`gaPmClass = 0`, absorbing `{1457, 3567}` for all
     `κ ≠ 0` AND `{0167, 0347}` at `κ = ±1`) and `S = {2, 4, 6, 7}` (`gaPmClass = 1`, absorbing
     `{2467}` for all `κ ≠ 0` AND `{0257}` at `κ = ±1`): `LatticeClosed`!
* **`u0PtEquiv_binomialPoly_iff`** (`[IsAlgClosed K] [CharZero K]`): the complete sharp iff theorem
  characterizing `U0PtEquiv (evalP (binomialPoly i κ)) (evalP (binomialPoly j κ'))` for all
  `i, j ∈ agreeingIndices` and `κ, κ' ≠ 0`!
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Pt

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.QuarticBinomials

noncomputable section

variable {K : Type*} [Field K]

/-! ## Helpers on `cplBinomial` -/

private def oddSet : Finset (Fin 8) := {1, 2, 3, 7}

theorem polyMA_cplBinomial (A : Finset (Fin 8)) (l : K) : PolyMA (cplBinomial A l) := by
  intro v
  unfold cplBinomial
  refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_prod_le v A (fun k ↦ (X k : MvPolynomial (Fin 8) K))).trans ?_
    calc ∑ k ∈ A, (X k : MvPolynomial (Fin 8) K).degreeOf v
        = ∑ k ∈ A, if k = v then 1 else 0 := sum_congr rfl fun k _ ↦ by simp [degreeOf_X, eq_comm]
      _ ≤ 1 := by rw [sum_ite_eq']; split_ifs <;> omega
  · refine (degreeOf_C_mul_le _ v l).trans ?_
    refine (degreeOf_prod_le v Aᶜ (fun k ↦ (X k : MvPolynomial (Fin 8) K))).trans ?_
    calc ∑ k ∈ Aᶜ, (X k : MvPolynomial (Fin 8) K).degreeOf v
        = ∑ k ∈ Aᶜ, if k = v then 1 else 0 := sum_congr rfl fun k _ ↦ by simp [degreeOf_X, eq_comm]
      _ ≤ 1 := by rw [sum_ite_eq']; split_ifs <;> omega

theorem cplBinomial_compl (A : Finset (Fin 8)) {l : K} (hl : l ≠ 0) :
    cplBinomial A l = C (-l) * cplBinomial Aᶜ l⁻¹ := by
  simp only [cplBinomial, compl_compl, mul_sub, ← mul_assoc, ← C_mul]
  have h1 : -l * l⁻¹ = -1 := by field_simp
  rw [h1]
  simp only [map_neg, map_one]
  ring

private theorem coeff_cplBinomial' (A : Finset (Fin 8)) (l : K) (S : Finset (Fin 8)) :
    (cplBinomial A l).coeff (Multiaffine.squarefreeExponent S) =
      (if A = S then 1 else 0) + (if Aᶜ = S then -l else 0) := by
  simp only [cplBinomial, Multiaffine.prod_X_eq_monomial, C_mul_monomial, coeff_sub,
    coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff, mul_one]
  split_ifs <;> ring

private theorem support_injective' : Function.Injective support := by
  intro i j h
  have : ∀ a b : Fin 35, support a = support b → a = b := by decide
  exact this i j h

private theorem exists_support_of_card_four_mem_seven {A : Finset (Fin 8)} (h4 : A.card = 4)
    (h7 : (7 : Fin 8) ∈ A) : ∃ i : Fin 35, support i = A := by
  let S : Finset (Finset (Fin 8)) := Finset.univ.image support
  let T : Finset (Finset (Fin 8)) :=
    (Finset.powersetCard 3 (Finset.univ.erase (7 : Fin 8))).image (insert 7)
  have hsub : S ⊆ T := by
    intro B hB
    rcases mem_image.mp hB with ⟨i, -, rfl⟩
    refine mem_image.mpr ⟨(support i).erase 7, ?_, insert_erase (support_complement i).2.1⟩
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      rcases mem_erase.mp hx with ⟨hx7, _⟩
      exact mem_erase.mpr ⟨hx7, mem_univ x⟩
    · rw [card_erase_of_mem (support_complement i).2.1, (support_complement i).1]
  have hcardS : S.card = 35 := by
    rw [card_image_of_injective _ support_injective', card_univ, Fintype.card_fin]
  have hcardT : T.card = 35 := by
    rw [card_image_of_injOn]
    · rw [card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      decide
    · intro X hX Y hY hXY
      have h7X : (7 : Fin 8) ∉ X := fun h ↦ (mem_erase.mp ((mem_powersetCard.mp hX).1 h)).1 rfl
      have h7Y : (7 : Fin 8) ∉ Y := fun h ↦ (mem_erase.mp ((mem_powersetCard.mp hY).1 h)).1 rfl
      have := congrArg (fun Z ↦ Z.erase (7 : Fin 8)) hXY
      rwa [erase_insert h7X, erase_insert h7Y] at this
  have hST : S = T := eq_of_subset_of_card_le hsub (by omega)
  have hAT : A ∈ T := by
    refine mem_image.mpr ⟨A.erase 7, mem_powersetCard.mpr ⟨?_, ?_⟩, insert_erase h7⟩
    · intro x hx
      exact mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩
    · rw [card_erase_of_mem h7, h4]
  rw [← hST] at hAT
  rcases mem_image.mp hAT with ⟨i, -, hi⟩
  exact ⟨i, hi⟩

/-! ## Stabilizer of `cplBinomial A l` is diagonal or anti-diagonal -/

/-- Shared core: if `cubePull (cplBinomial univ l) (const m)` vanishes on all `T` with
`|T| ∈ {1, 2, 7}`, `l ≠ 0`, and `gdet m ≠ 0`, then `m` is diagonal or anti-diagonal. -/
private theorem univ_diag_or_antidiag_of_coeffs {l : K} (hl : l ≠ 0) {m : K × K × K × K}
    (hm : gdet m ≠ 0)
    (hT : ∀ T : Finset (Fin 8), T.card ∈ ({1, 2, 7} : Finset ℕ) →
      (cubePull (cplBinomial Finset.univ l) (fun _ ↦ m)).coeff
        (Multiaffine.squarefreeExponent T) = 0) :
    (m.2.1 = 0 ∧ m.2.2.1 = 0) ∨ (m.1 = 0 ∧ m.2.2.2 = 0) := by
  obtain ⟨a, b, c, d⟩ := m
  simp only [gdet] at hm
  have hEq : ∀ T : Finset (Fin 8), T.card ∈ ({1, 2, 7} : Finset ℕ) →
      a ^ T.card * b ^ (8 - T.card) - l * (c ^ T.card * d ^ (8 - T.card)) = 0 := by
    intro T hTm
    have hc := hT T hTm
    rw [coeff_cubePull_cplBinomial] at hc
    simp only [univ_inter, compl_univ, empty_inter, empty_sdiff, card_empty, pow_zero,
      mul_one, one_mul] at hc
    have hsdiff : (Finset.univ \ T).card = 8 - T.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, card_univ, Fintype.card_fin]
    rwa [hsdiff] at hc
  have e1 := hEq {0} (by decide)
  have e2 := hEq {0, 1} (by decide)
  have e7 := hEq ({0}ᶜ) (by decide)
  simp only [card_singleton, card_pair (by decide : (0 : Fin 8) ≠ 1),
    show ({0}ᶜ : Finset (Fin 8)).card = 7 by decide] at e1 e2 e7
  have h1 : a * b ^ 7 = l * (c * d ^ 7) := by linear_combination e1
  have h2 : a ^ 2 * b ^ 6 = l * (c ^ 2 * d ^ 6) := by linear_combination e2
  have h4 : (a ^ 2 * b ^ 6) * (l * (c * d ^ 7)) = (l * (c ^ 2 * d ^ 6)) * (a * b ^ 7) := by
    rw [← h1, ← h2]
  have h5 : l * (a * b ^ 6 * c * d ^ 6 * (a * d - b * c)) = 0 := by linear_combination h4
  have habcd : a * b ^ 6 * c * d ^ 6 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp h5).resolve_left hl)).resolve_right hm
  rcases mul_eq_zero.mp habcd with h1' | hd6
  · rcases mul_eq_zero.mp h1' with h2' | hc0
    · rcases mul_eq_zero.mp h2' with ha0 | hb6
      · subst ha0
        have hc0 : c ≠ 0 := fun h ↦ hm (by rw [h]; ring)
        have : (l * c) * d ^ 7 = 0 := by linear_combination -e1
        exact Or.inr ⟨rfl, eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hl hc0))⟩
      · have hb0 : b = 0 := eq_zero_of_pow_eq_zero hb6
        subst hb0
        have hd0 : d ≠ 0 := fun h ↦ hm (by rw [h]; ring)
        have : (l * d) * c ^ 7 = 0 := by linear_combination -e7
        exact Or.inl ⟨rfl, eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hl hd0))⟩
    · subst hc0
      have ha0 : a ≠ 0 := fun h ↦ hm (by rw [h]; ring)
      have : a * b ^ 7 = 0 := by linear_combination e1
      exact Or.inl ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left ha0), rfl⟩
  · have hd0 : d = 0 := eq_zero_of_pow_eq_zero hd6
    subst hd0
    have hb0 : b ≠ 0 := fun h ↦ hm (by rw [h]; ring)
    have : b * a ^ 7 = 0 := by linear_combination e7
    exact Or.inr ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left hb0), rfl⟩

/-- If `A = univ` and `cubePull (cplBinomial univ l) (const m) = C lam * cplBinomial univ l` with
`l ≠ 0` and `gdet m ≠ 0`, then `m` is diagonal or anti-diagonal. -/
theorem univ_stabilizer_diag_or_antidiag {l lam : K} (hl : l ≠ 0) {m : K × K × K × K}
    (hm : gdet m ≠ 0)
    (hstab : cubePull (cplBinomial Finset.univ l) (fun _ ↦ m) = C lam * cplBinomial Finset.univ l) :
    (m.2.1 = 0 ∧ m.2.2.1 = 0) ∨ (m.1 = 0 ∧ m.2.2.2 = 0) := by
  refine univ_diag_or_antidiag_of_coeffs hl hm fun T hTm ↦ ?_
  have hc := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent T)) hstab
  rw [coeff_C_mul, coeff_cplBinomial'] at hc
  have hTu : (Finset.univ : Finset (Fin 8)) ≠ T := fun e ↦ by
    rw [← e, card_univ, Fintype.card_fin] at hTm; revert hTm; decide
  have hTe : (Finset.univ : Finset (Fin 8))ᶜ ≠ T := fun e ↦ by
    rw [compl_univ] at e; rw [← e, card_empty] at hTm; revert hTm; decide
  rw [ite_eq_right hTu, ite_eq_right hTe, add_zero, mul_zero] at hc
  exact hc

/-- **Common Möbius stabilizer of any 4-element or `∅`/`univ` complementary binomial is diagonal
or anti-diagonal** (`CharZero K`). -/
theorem cplBinomial_stabilizer_diag_or_antidiag [CharZero K] {A : Finset (Fin 8)}
    (hA : A.card = 4 ∨ A = ∅ ∨ A = Finset.univ) {l lam : K} (hl : l ≠ 0) {m : K × K × K × K}
    (hm : gdet m ≠ 0)
    (hstab : cubePull (cplBinomial A l) (fun _ ↦ m) = C lam * cplBinomial A l) :
    (m.2.1 = 0 ∧ m.2.2.1 = 0) ∨ (m.1 = 0 ∧ m.2.2.2 = 0) := by
  rcases hA with h4 | rfl | rfl
  · by_cases h7 : (7 : Fin 8) ∈ A
    · obtain ⟨i, rfl⟩ := exists_support_of_card_four_mem_seven h4 h7
      rw [← binomialPoly_eq_cplBinomial] at hstab
      refine diag_or_antidiag_of_coeff i l hm fun T hT ↦ ?_
      have hT4 : T.card ≠ 4 := by simp at hT; omega
      have hc := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent T)) hstab
      conv_rhs at hc => rw [coeff_C_mul, binomialPoly_eq_cplBinomial, coeff_cplBinomial']
      have n1 : support i ≠ T := fun e ↦ hT4 (e ▸ h4)
      have n2 : (support i)ᶜ ≠ T := fun e ↦ hT4 (by
        have := card_add_card_compl (support i); rw [Fintype.card_fin, h4, e] at this; omega)
      simp only [n1, n2, ite_false, add_zero, mul_zero] at hc
      exact hc
    · have h4c : Aᶜ.card = 4 := by
        have := card_add_card_compl A; rw [Fintype.card_fin, h4] at this; omega
      have h7c : (7 : Fin 8) ∈ Aᶜ := mem_compl.mpr h7
      obtain ⟨i, hi⟩ := exists_support_of_card_four_mem_seven h4c h7c
      have hstab' : cubePull (binomialPoly i l⁻¹) (fun _ ↦ m) = C lam * binomialPoly i l⁻¹ := by
        rw [binomialPoly_eq_cplBinomial, hi]
        rw [cplBinomial_compl A hl, cubePull_C_mul] at hstab
        have h1 := congrArg (C (-l)⁻¹ * ·) hstab
        have hnl : -l ≠ 0 := neg_ne_zero.mpr hl
        simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hnl, C_1, one_mul] at h1
        rw [h1]
        congr 2; field_simp
      refine diag_or_antidiag_of_coeff i l⁻¹ hm fun T hT ↦ ?_
      have hT4 : T.card ≠ 4 := by simp at hT; omega
      have hc := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent T)) hstab'
      conv_rhs at hc => rw [coeff_C_mul, binomialPoly_eq_cplBinomial, coeff_cplBinomial']
      have h4i : (support i).card = 4 := by rw [hi]; exact h4c
      have n1 : support i ≠ T := fun e ↦ hT4 (e ▸ h4i)
      have n2 : (support i)ᶜ ≠ T := fun e ↦ hT4 (by
        have := card_add_card_compl (support i); rw [Fintype.card_fin, h4i, e] at this; omega)
      simp only [n1, n2, ite_false, add_zero, mul_zero] at hc
      exact hc
  · have hstab' : cubePull (cplBinomial Finset.univ l⁻¹) (fun _ ↦ m) =
        C lam * cplBinomial Finset.univ l⁻¹ := by
      rw [cplBinomial_compl (∅ : Finset (Fin 8)) hl, compl_empty, cubePull_C_mul] at hstab
      have h1 := congrArg (C (-l)⁻¹ * ·) hstab
      have hnl : -l ≠ 0 := neg_ne_zero.mpr hl
      simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hnl, C_1, one_mul] at h1
      rw [h1]; congr 2; field_simp
    exact univ_stabilizer_diag_or_antidiag (inv_ne_zero hl) hm hstab'
  · exact univ_stabilizer_diag_or_antidiag hl hm hstab

/-! ## Closed-form `gpow` pullbacks on `cplBinomial` -/

private theorem prod_pow_vertexWt (S : Finset (Fin 8)) (x : K) :
    ∏ k ∈ S, x ^ vertexWt k = x ^ setWt S := by
  rw [setWt, Finset.prod_pow_eq_pow_sum]

/-- **Diagonal weight-level power pullback of `cplBinomial A l`**:
scales `l` by `(a^{wt Aᶜ} d^{wt A}) / (a^{wt A} d^{wt Aᶜ})`. -/
theorem cubePull_cplBinomial_gpow_diag [Infinite K] (A : Finset (Fin 8)) (l : K)
    {a d : K} (ha : a ≠ 0) (hd : d ≠ 0) :
    cubePull (cplBinomial A l) (fun v ↦ gpow (a, 0, 0, d) (vertexWt v)) =
      C (a ^ setWt A * d ^ setWt Aᶜ) *
        cplBinomial A (l * (a ^ setWt Aᶜ * d ^ setWt A) / (a ^ setWt A * d ^ setWt Aᶜ)) := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_cubePull, map_mul, eval_C]
  unfold homogC
  simp only [coeff_cplBinomial', add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib,
    sum_ite_eq, mem_univ, ite_true]
  have hp : ∀ S : Finset (Fin 8),
      (∏ k ∈ S, ((gpow (a, 0, 0, d) (vertexWt k)).1 * x k + (gpow (a, 0, 0, d) (vertexWt k)).2.1)) *
      (∏ k ∈ Sᶜ, ((gpow (a, 0, 0, d) (vertexWt k)).2.2.1 * x k + (gpow (a, 0, 0, d) (vertexWt k)).2.2.2)) =
      a ^ setWt S * d ^ setWt Sᶜ * ∏ k ∈ S, x k := by
    intro S
    have h1 : ∀ k : Fin 8, (gpow (a, 0, 0, d) (vertexWt k)) = (a ^ vertexWt k, 0, 0, d ^ vertexWt k) :=
      fun k ↦ by
        induction vertexWt k with
        | zero => simp [gpow]
        | succ n ih => rw [gpow_succ, ih]; simp [gmul]; refine ⟨by ring, by ring⟩
    simp only [h1, add_zero, zero_mul, zero_add, prod_mul_distrib, prod_pow_vertexWt]
    ring
  rw [hp A, hp Aᶜ, compl_compl]
  simp only [cplBinomial, map_sub, map_mul, eval_C, map_prod, eval_X]
  have hden : a ^ setWt A * d ^ setWt Aᶜ ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hd)
  field_simp [hden]
  ring

/-- Helper: `gpow (0, b, c, 0) (vertexWt v)` factors as a scalar times the odd-slot inversion. -/
private def oddInvMu (b c : K) (v : Fin 8) : K × K × K × K :=
  if v ∈ oddSet then (0, b, c, 0) else (1, 0, 0, 1)

private def antiScale (b c : K) (v : Fin 8) : K :=
  if 2 ≤ vertexWt v then b * c else 1

private theorem gpow_antidiag_eq (b c : K) (v : Fin 8) :
    gpow (0, b, c, 0) (vertexWt v) = gsc (antiScale b c v) (oddInvMu b c v) := by
  fin_cases v <;>
    (dsimp [vertexWt, antiScale, oddInvMu, oddSet, gpow, gmul, gsc];
     refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))

private theorem prod_antiScale (b c : K) : ∏ v : Fin 8, antiScale b c v = (b * c) ^ 4 := by
  simp [Fin.prod_univ_eight, antiScale, vertexWt]; ring

/-- **Anti-diagonal weight-level power pullback of `cplBinomial A l`**:
replaces `A` by `symmDiff A {1, 2, 3, 7}` and scales `l` by
`(b^{|Aᶜ ∩ O|} c^{|A ∩ O|}) / (b^{|A ∩ O|} c^{|Aᶜ ∩ O|})`. -/
theorem cubePull_cplBinomial_gpow_antidiag [Infinite K] (A : Finset (Fin 8)) (l : K)
    {b c : K} (hb : b ≠ 0) (hc : c ≠ 0) :
    cubePull (cplBinomial A l) (fun v ↦ gpow (0, b, c, 0) (vertexWt v)) =
      C ((b * c) ^ 4 * b ^ (A ∩ oddSet).card * c ^ (Aᶜ ∩ oddSet).card) *
        cplBinomial (symmDiff A oddSet)
          (l * (b ^ (Aᶜ ∩ oddSet).card * c ^ (A ∩ oddSet).card) /
            (b ^ (A ∩ oddSet).card * c ^ (Aᶜ ∩ oddSet).card)) := by
  have heq : (fun v : Fin 8 ↦ gpow (0, b, c, 0) (vertexWt v)) =
      fun v ↦ gsc (antiScale b c v) (oddInvMu b c v) := funext (gpow_antidiag_eq b c)
  rw [heq, cubePull_gsc, prod_antiScale]
  refine MvPolynomial.funext fun x ↦ ?_
  rw [map_mul, eval_C, eval_cubePull, map_mul, eval_C]
  unfold homogC
  simp only [coeff_cplBinomial', add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib,
    sum_ite_eq, mem_univ, ite_true]
  have hp : ∀ S : Finset (Fin 8),
      (∏ k ∈ S, ((oddInvMu b c k).1 * x k + (oddInvMu b c k).2.1)) *
      (∏ k ∈ Sᶜ, ((oddInvMu b c k).2.2.1 * x k + (oddInvMu b c k).2.2.2)) =
      b ^ (S ∩ oddSet).card * c ^ (Sᶜ ∩ oddSet).card * ∏ k ∈ symmDiff S oddSet, x k := by
    intro S
    have h1 : ∏ k ∈ S, ((oddInvMu b c k).1 * x k + (oddInvMu b c k).2.1) =
        b ^ (S ∩ oddSet).card * ∏ k ∈ S \ oddSet, x k := by
      have hsplit : S = (S \ oddSet) ∪ (S ∩ oddSet) := (Finset.sdiff_union_inter S oddSet).symm
      have hdisj : Disjoint (S \ oddSet) (S ∩ oddSet) := Finset.disjoint_sdiff_inter S oddSet
      conv_lhs => rw [hsplit]
      rw [prod_union hdisj, mul_comm]
      congr 1
      · rw [← prod_const]
        exact prod_congr rfl fun k hk ↦ by simp [oddInvMu, (mem_inter.mp hk).2]
      · exact prod_congr rfl fun k hk ↦ by simp [oddInvMu, (mem_sdiff.mp hk).2]
    have h2 : ∏ k ∈ Sᶜ, ((oddInvMu b c k).2.2.1 * x k + (oddInvMu b c k).2.2.2) =
        c ^ (Sᶜ ∩ oddSet).card * ∏ k ∈ Sᶜ ∩ oddSet, x k := by
      have hsplit : Sᶜ = (Sᶜ \ oddSet) ∪ (Sᶜ ∩ oddSet) := (Finset.sdiff_union_inter Sᶜ oddSet).symm
      have hdisj : Disjoint (Sᶜ \ oddSet) (Sᶜ ∩ oddSet) := Finset.disjoint_sdiff_inter Sᶜ oddSet
      conv_lhs => rw [hsplit]
      rw [prod_union hdisj]
      have h3 : ∏ k ∈ Sᶜ \ oddSet, ((oddInvMu b c k).2.2.1 * x k + (oddInvMu b c k).2.2.2) = 1 :=
        prod_eq_one fun k hk ↦ by simp [oddInvMu, (mem_sdiff.mp hk).2]
      rw [h3, one_mul, ← prod_const, ← prod_mul_distrib]
      exact prod_congr rfl fun k hk ↦ by simp [oddInvMu, (mem_inter.mp hk).2]
    have hsd : symmDiff S oddSet = (S \ oddSet) ∪ (Sᶜ ∩ oddSet) := by
      ext k; simp only [mem_symmDiff, mem_union, mem_sdiff, mem_inter, mem_compl]; tauto
    have hdisj2 : Disjoint (S \ oddSet) (Sᶜ ∩ oddSet) :=
      disjoint_left.mpr fun k hk1 hk2 ↦ (mem_compl.mp (mem_inter.mp hk2).1) (mem_sdiff.mp hk1).1
    rw [h1, h2, hsd, prod_union hdisj2]
    ring
  have hsd_c : symmDiff Aᶜ oddSet = (symmDiff A oddSet)ᶜ := by
    ext k; simp only [mem_symmDiff, mem_compl]; tauto
  rw [hp A, hp Aᶜ, compl_compl, hsd_c]
  simp only [cplBinomial, map_sub, map_mul, eval_C, map_prod, eval_X]
  have hden : b ^ (A ∩ oddSet).card * c ^ (Aᶜ ∩ oddSet).card ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ hc)
  field_simp [hden]
  ring

/-! ## The four `LatticeClosed` binomial families -/

/-- Family 1: Weight-six binomials away from `κ = ±1` (`i ∈ {4, 7, 9, 15}`, `κ ≠ 0`, `κ² ≠ 1`). -/
def Wt6NonPmFamily (i : Fin 35) (κ : K) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ A : Finset (Fin 8), ∃ l : K,
    (A = support i ∨ A = (support i).image (Symmetry.gen 2) ∨
      A = (support i)ᶜ ∨ A = ((support i).image (Symmetry.gen 2))ᶜ) ∧
    (l = κ ∨ l = κ⁻¹) ∧ R = cplBinomial A l

private theorem wt6_balanced : ∀ i ∈ ({4, 7, 9, 15} : Finset (Fin 35)),
    setWt (support i) = setWt (support i)ᶜ ∧
    setWt ((support i).image (Symmetry.gen 2)) = setWt ((support i).image (Symmetry.gen 2))ᶜ := by
  decide

private theorem rho_image_compl' (A : Finset (Fin 8)) :
    Aᶜ.image (Symmetry.gen 2) = (A.image (Symmetry.gen 2))ᶜ := by
  ext j
  obtain ⟨w, rfl⟩ := (Symmetry.gen 2).surjective j
  simp [(Symmetry.gen 2).injective.mem_finset_image]

private theorem rho_image_rho' (A : Finset (Fin 8)) :
    (A.image (Symmetry.gen 2)).image (Symmetry.gen 2) = A := by
  ext j
  rw [Finset.image_image]
  have h : (⇑(Symmetry.gen 2) ∘ ⇑(Symmetry.gen 2)) = id := (Symmetry.gen 2).self_comp_symm
  simp [h]

private theorem wt6_card_four (i : Fin 35) (A : Finset (Fin 8))
    (hA : A = support i ∨ A = (support i).image (Symmetry.gen 2) ∨
      A = (support i)ᶜ ∨ A = ((support i).image (Symmetry.gen 2))ᶜ) : A.card = 4 := by
  have h4 := (support_complement i).1
  have h4r : ((support i).image (Symmetry.gen 2)).card = 4 := by
    rw [card_image_of_injective _ (Symmetry.gen 2).injective]; exact h4
  rcases hA with rfl | rfl | rfl | rfl
  · exact h4
  · exact h4r
  · have := card_add_card_compl (support i); rw [Fintype.card_fin, h4] at this; omega
  · have := card_add_card_compl ((support i).image (Symmetry.gen 2))
    rw [Fintype.card_fin, h4r] at this; omega

/-- **Weight-six binomials away from `κ = ±1` are `LatticeClosed`** (`CharZero K`). -/
theorem latticeClosed_wt6NonPm [CharZero K] {i : Fin 35} (hi : i ∈ ({4, 7, 9, 15} : Finset (Fin 35)))
    {κ : K} (hκ : κ ≠ 0) (hκ2 : κ ^ 2 ≠ 1) :
    LatticeClosed (Wt6NonPmFamily i κ) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  refine latticeClosed_of_stabilizer
    (fun R ⟨A, l, _, _, hR⟩ ↦ hR ▸ polyMA_cplBinomial A l)
    (fun R ⟨A, l, hA, hl, hR⟩ ↦ by
      refine ⟨A.image (Symmetry.gen 2), l, ?_, hl, by rw [hR, rename_rho_cplBinomial]⟩
      rcases hA with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (rho_image_rho' _)
      · exact Or.inr (Or.inr (Or.inr (rho_image_compl' _)))
      · exact Or.inr (Or.inr (Or.inl (by rw [rho_image_compl', rho_image_rho'])))) ?_
  rintro R m lam ⟨A, l, hA, hl_mem, rfl⟩ hm hlam hstab
  have hl : l ≠ 0 := by rcases hl_mem with rfl | rfl; exact hκ; exact inv_ne_zero hκ
  have hl2 : l ^ 2 ≠ 1 := by
    rcases hl_mem with rfl | rfl
    · exact hκ2
    · intro h1; apply hκ2
      have : κ ^ 2 * (κ⁻¹) ^ 2 = 1 := by field_simp
      rw [h1, mul_one] at this; exact this
  have hA4 : A.card = 4 := wt6_card_four i A hA
  rcases cplBinomial_stabilizer_diag_or_antidiag (Or.inl hA4) hl hm hstab with ⟨hb, hc⟩ | ⟨ha, hd⟩
  · -- Diagonal `m = (a, 0, 0, d)`: since `setWt A = setWt Aᶜ`, `l` is unchanged!
    obtain ⟨a, b, c, d⟩ := m
    simp only at hb hc; subst hb hc
    simp only [gdet, mul_zero, sub_zero] at hm
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hm
    have hd0 : d ≠ 0 := right_ne_zero_of_mul hm
    have hbal : setWt A = setWt Aᶜ := by
      obtain ⟨hb1, hb2⟩ := wt6_balanced i hi
      rcases hA with rfl | rfl | rfl | rfl
      · exact hb1
      · exact hb2
      · rw [compl_compl]; exact hb1.symm
      · rw [compl_compl]; exact hb2.symm
    rw [cubePull_cplBinomial_gpow_diag A l ha0 hd0, hbal]
    have hdiv : l * (a ^ setWt Aᶜ * d ^ setWt Aᶜ) / (a ^ setWt Aᶜ * d ^ setWt Aᶜ) = l := by
      have hne : a ^ setWt Aᶜ * d ^ setWt Aᶜ ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ hd0)
      field_simp [hne]
    rw [hdiv]
    refine ⟨cplBinomial A l, ⟨A, l, hA, hl_mem, rfl⟩,
      a ^ setWt Aᶜ * d ^ setWt Aᶜ, mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ hd0),
      false, (1, 0, 0, 1), by simp [gdet],
      by rw [Bool.cond_false, cubePull_id (polyMA_cplBinomial A l)]⟩
  · -- Anti-diagonal `m = (0, b, c, 0)` is IMPOSSIBLE when `l² ≠ 1`!
    exfalso
    obtain ⟨a, b, c, d⟩ := m
    simp only at ha hd; subst ha hd
    simp only [gdet, zero_mul, zero_sub, neg_ne_zero] at hm
    have hb0 : b ≠ 0 := left_ne_zero_of_mul hm
    have hc0 : c ≠ 0 := right_ne_zero_of_mul hm
    rw [cubePull_cplBinomial_antidiag A hl hb0 hc0] at hstab
    have hA4c : Aᶜ.card = 4 := by
      have := card_add_card_compl A; rw [Fintype.card_fin, hA4] at this; omega
    have h1 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent A)) hstab
    have h2 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent Aᶜ)) hstab
    have hne : A ≠ Aᶜ := fun h ↦ by
      have h0 := Finset.ext_iff.mp h 0
      simp at h0
    simp only [coeff_C_mul, coeff_cplBinomial', hne, hne.symm, ite_true, ite_false,
      add_zero, zero_add, mul_one, hA4, hA4c] at h1 h2
    have hbc : b ^ 4 * c ^ 4 ≠ 0 := mul_ne_zero (pow_ne_zero 4 hb0) (pow_ne_zero 4 hc0)
    have hlam_eq : lam = -l * b ^ 4 * c ^ 4 := by linear_combination -h1
    have hl2_eq : b ^ 4 * c ^ 4 * (l ^ 2 - 1) = 0 := by
      have hsimp : -l * b ^ 4 * c ^ 4 * -(b ^ 4 * c ^ 4 / (l * b ^ 4 * c ^ 4)) = b ^ 4 * c ^ 4 := by
        field_simp [hl, hbc]
      rw [hsimp, hlam_eq] at h2
      linear_combination -h2
    exact hl2 (sub_eq_zero.mp ((mul_eq_zero.mp hl2_eq).resolve_left hbc))

/-- Family 2: The `{1, 2, 3, 7}` at `κ = ±1` (and `∏X - l`) family. -/
def Pm15Family (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ A : Finset (Fin 8), ∃ l : K, l ≠ 0 ∧
    (((A = {1, 2, 3, 7} ∨ A = {0, 4, 5, 6}) ∧ l ^ 2 = 1) ∨ (A = ∅ ∨ A = Finset.univ)) ∧
    R = cplBinomial A l

/-- **`Pm15Family` is `LatticeClosed`** (`CharZero K`). -/
theorem latticeClosed_pm15 [CharZero K] : LatticeClosed (Pm15Family (K := K)) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  refine latticeClosed_of_stabilizer
    (fun R ⟨A, l, _, _, hR⟩ ↦ hR ▸ polyMA_cplBinomial A l)
    (fun R ⟨A, l, hl, hcond, hR⟩ ↦ by
      refine ⟨A.image (Symmetry.gen 2), l, hl, ?_, by rw [hR, rename_rho_cplBinomial]⟩
      rcases hcond with ⟨rfl | rfl, hl2⟩ | rfl | rfl
      · exact Or.inl ⟨Or.inl (by decide), hl2⟩
      · exact Or.inl ⟨Or.inr (by decide), hl2⟩
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr (Finset.image_univ_of_surjective (Symmetry.gen 2).surjective))) ?_
  rintro R m lam ⟨A, l, hl, hcond, rfl⟩ hm hlam hstab
  have hA : A.card = 4 ∨ A = ∅ ∨ A = Finset.univ := by
    rcases hcond with ⟨rfl | rfl, -⟩ | rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases cplBinomial_stabilizer_diag_or_antidiag hA hl hm hstab with ⟨hb, hc⟩ | ⟨ha, hd⟩
  · obtain ⟨a, b, c, d⟩ := m
    simp only at hb hc; subst hb hc
    simp only [gdet, mul_zero, sub_zero] at hm
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hm
    have hd0 : d ≠ 0 := right_ne_zero_of_mul hm
    rw [cubePull_cplBinomial_gpow_diag A l ha0 hd0]
    set l' := l * (a ^ setWt Aᶜ * d ^ setWt A) / (a ^ setWt A * d ^ setWt Aᶜ)
    have hl' : l' ≠ 0 := div_ne_zero (mul_ne_zero hl (mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ hd0)))
      (mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ hd0))
    have hcond' : ((A = {1, 2, 3, 7} ∨ A = {0, 4, 5, 6}) ∧ l' ^ 2 = 1) ∨ (A = ∅ ∨ A = Finset.univ) := by
      rcases hcond with ⟨hA1 | hA1, hl2⟩ | hA2
      · left; refine ⟨Or.inl hA1, ?_⟩
        have hbal : setWt A = setWt Aᶜ := by rw [hA1]; decide
        have e : l' = l := by
          simp only [l', hbal]
          have hne : a ^ setWt Aᶜ * d ^ setWt Aᶜ ≠ 0 := mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ hd0)
          field_simp [hne]
        rw [e]; exact hl2
      · left; refine ⟨Or.inr hA1, ?_⟩
        have hbal : setWt A = setWt Aᶜ := by rw [hA1]; decide
        have e : l' = l := by
          simp only [l', hbal]
          have hne : a ^ setWt Aᶜ * d ^ setWt Aᶜ ≠ 0 := mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ hd0)
          field_simp [hne]
        rw [e]; exact hl2
      · exact Or.inr hA2
    refine ⟨cplBinomial A l', ⟨A, l', hl', hcond', rfl⟩,
      a ^ setWt A * d ^ setWt Aᶜ, mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ hd0),
      false, (1, 0, 0, 1), by simp [gdet],
      by rw [Bool.cond_false, cubePull_id (polyMA_cplBinomial A l')]⟩
  · -- Anti-diagonal `m = (0, b, c, 0)`
    obtain ⟨a, b, c, d⟩ := m
    simp only at ha hd; subst ha hd
    simp only [gdet, zero_mul, zero_sub, neg_ne_zero] at hm
    have hb0 : b ≠ 0 := left_ne_zero_of_mul hm
    have hc0 : c ≠ 0 := right_ne_zero_of_mul hm
    rw [cubePull_cplBinomial_gpow_antidiag A l hb0 hc0]
    set l' := l * (b ^ (Aᶜ ∩ oddSet).card * c ^ (A ∩ oddSet).card) /
      (b ^ (A ∩ oddSet).card * c ^ (Aᶜ ∩ oddSet).card)
    have hl' : l' ≠ 0 := div_ne_zero (mul_ne_zero hl (mul_ne_zero (pow_ne_zero _ hb0) (pow_ne_zero _ hc0)))
      (mul_ne_zero (pow_ne_zero _ hb0) (pow_ne_zero _ hc0))
    have hsc0 : (b * c) ^ 4 * b ^ (A ∩ oddSet).card * c ^ (Aᶜ ∩ oddSet).card ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 4 (mul_ne_zero hb0 hc0)) (pow_ne_zero _ hb0))
        (pow_ne_zero _ hc0)
    have hcond' : ((symmDiff A oddSet = {1, 2, 3, 7} ∨ symmDiff A oddSet = {0, 4, 5, 6}) ∧ l' ^ 2 = 1) ∨
        (symmDiff A oddSet = ∅ ∨ symmDiff A oddSet = Finset.univ) := by
      rcases hcond with ⟨rfl | rfl, -⟩ | rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr (by decide))
      · -- `A = ∅`, `symmDiff ∅ oddSet = {1,2,3,7}`, and stabilizer gives `c^8 = l^2 b^8` ⇒ `l'^2 = 1`
        left; refine ⟨Or.inl (by decide), ?_⟩
        rw [cubePull_cplBinomial_antidiag (∅ : Finset (Fin 8)) hl hb0 hc0] at hstab
        have h1 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent ∅)) hstab
        have h2 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent Finset.univ)) hstab
        simp only [coeff_C_mul, coeff_cplBinomial', compl_empty, card_empty, card_univ,
          Fintype.card_fin, pow_zero, mul_one, one_mul,
          show (∅ : Finset (Fin 8)) ≠ Finset.univ by decide,
          show (Finset.univ : Finset (Fin 8)) ≠ ∅ by decide, ite_true, ite_false,
          add_zero, zero_add] at h1 h2
        have hlam_eq : lam = -l * b ^ 8 := by linear_combination -h1
        have hrel : b ^ 8 * l ^ 2 = c ^ 8 := by
          have hb8 : l * b ^ 8 ≠ 0 := mul_ne_zero hl (pow_ne_zero 8 hb0)
          have hsimp : -l * b ^ 8 * -(c ^ 8 / (l * b ^ 8)) = c ^ 8 := by field_simp [hb8]
          rw [hsimp, hlam_eq] at h2
          linear_combination -h2
        have hc1 : ((∅ : Finset (Fin 8)) ∩ oddSet).card = 0 := by decide
        have hc2 : ((∅ : Finset (Fin 8))ᶜ ∩ oddSet).card = 4 := by decide
        simp only [l', hc1, hc2, pow_zero, mul_one, one_mul]
        have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc0
        field_simp [hc4]
        linear_combination hrel
      · -- `A = univ`, `symmDiff univ oddSet = {0,4,5,6}`, and stabilizer gives `b^8 = l^2 c^8` ⇒ `l'^2 = 1`
        left; refine ⟨Or.inr (by decide), ?_⟩
        rw [cubePull_cplBinomial_antidiag Finset.univ hl hb0 hc0] at hstab
        have h1 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent Finset.univ)) hstab
        have h2 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent ∅)) hstab
        simp only [coeff_C_mul, coeff_cplBinomial', compl_univ, card_empty, card_univ,
          Fintype.card_fin, pow_zero, mul_one,
          show (∅ : Finset (Fin 8)) ≠ Finset.univ by decide,
          show (Finset.univ : Finset (Fin 8)) ≠ ∅ by decide, ite_true, ite_false,
          add_zero, zero_add] at h1 h2
        have hlam_eq : lam = -l * c ^ 8 := by linear_combination -h1
        have hrel : c ^ 8 * l ^ 2 = b ^ 8 := by
          have hc8 : l * c ^ 8 ≠ 0 := mul_ne_zero hl (pow_ne_zero 8 hc0)
          have hsimp : -l * c ^ 8 * -(b ^ 8 / (l * c ^ 8)) = b ^ 8 := by field_simp [hc8]
          rw [hsimp, hlam_eq] at h2
          linear_combination -h2
        have hc1 : ((Finset.univ : Finset (Fin 8)) ∩ oddSet).card = 4 := by decide
        have hc2 : ((Finset.univ : Finset (Fin 8))ᶜ ∩ oddSet).card = 0 := by decide
        simp only [l', hc1, hc2, pow_zero, mul_one, one_mul]
        have hb4 : b ^ 4 ≠ 0 := pow_ne_zero 4 hb0
        field_simp [hb4]
        linear_combination hrel
    refine ⟨cplBinomial (symmDiff A oddSet) l', ⟨symmDiff A oddSet, l', hl', hcond', rfl⟩,
      _, hsc0, false, (1, 0, 0, 1), by simp [gdet],
      by rw [Bool.cond_false, cubePull_id (polyMA_cplBinomial _ _)]⟩

/-- Family 3 & 4: The rigid-pair-orbit families for `S₀ = {1,4,5,7}` (`gaPmClass = 0`) and
`S₀ = {2,4,6,7}` (`gaPmClass = 1`), absorbing their `κ = ±1` weight-six merges! -/
def RigidOrbitFamily (S₀ : Finset (Fin 8)) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ A : Finset (Fin 8), ∃ l : K, A ∈ pairOrbit S₀ ∧ l ≠ 0 ∧
    (setWt A = 6 → l ^ 2 = 1) ∧ R = cplBinomial A l

private def orbit0List : Finset (Finset (Fin 8)) :=
  {{1, 4, 5, 7}, {3, 5, 6, 7}, {0, 2, 3, 6}, {0, 1, 2, 4},
   {2, 3, 4, 5}, {1, 2, 5, 6}, {0, 1, 6, 7}, {0, 3, 4, 7}}

private def orbit1List : Finset (Finset (Fin 8)) :=
  {{2, 4, 6, 7}, {0, 1, 3, 5}, {1, 3, 4, 6}, {0, 2, 5, 7}}

private theorem pairOrbit_0_eq : pairOrbit ({1, 4, 5, 7} : Finset (Fin 8)) = orbit0List := by
  unfold pairOrbit orbit0List
  have e1 : ({1, 4, 5, 7} : Finset (Fin 8)).image (Symmetry.gen 2) = {3, 5, 6, 7} := by decide
  have e2 : ({1, 4, 5, 7} : Finset (Fin 8))ᶜ = {0, 2, 3, 6} := by decide
  have e3 : ({3, 5, 6, 7} : Finset (Fin 8))ᶜ = {0, 1, 2, 4} := by decide
  have e4 : symmDiff ({1, 4, 5, 7} : Finset (Fin 8)) {1, 2, 3, 7} = {2, 3, 4, 5} := by decide
  have e5 : symmDiff ({3, 5, 6, 7} : Finset (Fin 8)) {1, 2, 3, 7} = {1, 2, 5, 6} := by decide
  have e6 : symmDiff ({0, 2, 3, 6} : Finset (Fin 8)) {1, 2, 3, 7} = {0, 1, 6, 7} := by decide
  have e7 : symmDiff ({0, 1, 2, 4} : Finset (Fin 8)) {1, 2, 3, 7} = {0, 3, 4, 7} := by decide
  rw [e1, e2, e3, e4, e5, e6, e7]

private theorem pairOrbit_1_eq : pairOrbit ({2, 4, 6, 7} : Finset (Fin 8)) = orbit1List := by
  unfold pairOrbit orbit1List
  have e1 : ({2, 4, 6, 7} : Finset (Fin 8)).image (Symmetry.gen 2) = {2, 4, 6, 7} := by decide
  have e2 : ({2, 4, 6, 7} : Finset (Fin 8))ᶜ = {0, 1, 3, 5} := by decide
  have e3 : symmDiff ({2, 4, 6, 7} : Finset (Fin 8)) {1, 2, 3, 7} = {1, 3, 4, 6} := by decide
  have e4 : symmDiff ({0, 1, 3, 5} : Finset (Fin 8)) {1, 2, 3, 7} = {0, 2, 5, 7} := by decide
  rw [e1, e2, e3, e4]
  ext X; simp only [mem_insert, mem_singleton]; tauto

private theorem rigidOrbit_props_0 :
    ∀ A ∈ pairOrbit ({1, 4, 5, 7} : Finset (Fin 8)),
      A.card = 4 ∧
      (A ∩ oddSet).card = 2 ∧
      (Aᶜ ∩ oddSet).card = 2 ∧
      A.image (Symmetry.gen 2) ∈ pairOrbit ({1, 4, 5, 7} : Finset (Fin 8)) ∧
      symmDiff A oddSet ∈ pairOrbit ({1, 4, 5, 7} : Finset (Fin 8)) ∧
      (setWt A = 6 ↔ setWt A = setWt Aᶜ) ∧
      (setWt (A.image (Symmetry.gen 2)) = 6 ↔ setWt A = 6) ∧
      Aᶜ ∈ pairOrbit ({1, 4, 5, 7} : Finset (Fin 8)) ∧
      (A.image (Symmetry.gen 2))ᶜ ∈ pairOrbit ({1, 4, 5, 7} : Finset (Fin 8)) ∧
      (setWt Aᶜ = 6 ↔ setWt A = 6) ∧
      (setWt (A.image (Symmetry.gen 2))ᶜ = 6 ↔ setWt A = 6) := by
  rw [pairOrbit_0_eq]
  intro A hA
  simp only [orbit0List, mem_insert, mem_singleton] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩

private theorem rigidOrbit_props_1 :
    ∀ A ∈ pairOrbit ({2, 4, 6, 7} : Finset (Fin 8)),
      A.card = 4 ∧
      (A ∩ oddSet).card = 2 ∧
      (Aᶜ ∩ oddSet).card = 2 ∧
      A.image (Symmetry.gen 2) ∈ pairOrbit ({2, 4, 6, 7} : Finset (Fin 8)) ∧
      symmDiff A oddSet ∈ pairOrbit ({2, 4, 6, 7} : Finset (Fin 8)) ∧
      (setWt A = 6 ↔ setWt A = setWt Aᶜ) ∧
      (setWt (A.image (Symmetry.gen 2)) = 6 ↔ setWt A = 6) ∧
      Aᶜ ∈ pairOrbit ({2, 4, 6, 7} : Finset (Fin 8)) ∧
      (A.image (Symmetry.gen 2))ᶜ ∈ pairOrbit ({2, 4, 6, 7} : Finset (Fin 8)) ∧
      (setWt Aᶜ = 6 ↔ setWt A = 6) ∧
      (setWt (A.image (Symmetry.gen 2))ᶜ = 6 ↔ setWt A = 6) := by
  rw [pairOrbit_1_eq]
  intro A hA
  simp only [orbit1List, mem_insert, mem_singleton] at hA
  rcases hA with rfl | rfl | rfl | rfl <;>
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩

private theorem rigidOrbit_props {S₀ : Finset (Fin 8)}
    (hS₀ : S₀ = {1, 4, 5, 7} ∨ S₀ = {2, 4, 6, 7}) :
    ∀ A ∈ pairOrbit S₀,
      A.card = 4 ∧
      (A ∩ oddSet).card = 2 ∧
      (Aᶜ ∩ oddSet).card = 2 ∧
      A.image (Symmetry.gen 2) ∈ pairOrbit S₀ ∧
      symmDiff A oddSet ∈ pairOrbit S₀ ∧
      (setWt A = 6 ↔ setWt A = setWt Aᶜ) ∧
      (setWt (A.image (Symmetry.gen 2)) = 6 ↔ setWt A = 6) ∧
      Aᶜ ∈ pairOrbit S₀ ∧
      (A.image (Symmetry.gen 2))ᶜ ∈ pairOrbit S₀ ∧
      (setWt Aᶜ = 6 ↔ setWt A = 6) ∧
      (setWt (A.image (Symmetry.gen 2))ᶜ = 6 ↔ setWt A = 6) := by
  rcases hS₀ with rfl | rfl
  · exact rigidOrbit_props_0
  · exact rigidOrbit_props_1

/-- **`RigidOrbitFamily S₀` is `LatticeClosed`** for `S₀ ∈ {{1,4,5,7}, {2,4,6,7}}` (`CharZero K`). -/
theorem latticeClosed_rigidOrbit [CharZero K] {S₀ : Finset (Fin 8)}
    (hS₀ : S₀ = {1, 4, 5, 7} ∨ S₀ = {2, 4, 6, 7}) :
    LatticeClosed (RigidOrbitFamily (K := K) S₀) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  refine latticeClosed_of_stabilizer
    (fun R ⟨A, l, _, _, _, hR⟩ ↦ hR ▸ polyMA_cplBinomial A l)
    (fun R ⟨A, l, hA, hl, hbal, hR⟩ ↦ by
      have hp := rigidOrbit_props hS₀ A hA
      exact ⟨A.image (Symmetry.gen 2), l, hp.2.2.2.1, hl, fun h6 ↦ hbal (hp.2.2.2.2.2.2.1.mp h6),
        by rw [hR, rename_rho_cplBinomial]⟩) ?_
  rintro R m lam ⟨A, l, hA, hl, hbal, rfl⟩ hm hlam hstab
  have hp := rigidOrbit_props hS₀ A hA
  have hA4 : A.card = 4 := hp.1
  rcases cplBinomial_stabilizer_diag_or_antidiag (Or.inl hA4) hl hm hstab with ⟨hb, hc⟩ | ⟨ha, hd⟩
  · -- Diagonal `m = (a, 0, 0, d)`:
    obtain ⟨a, b, c, d⟩ := m
    simp only at hb hc; subst hb hc
    simp only [gdet, mul_zero, sub_zero] at hm
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hm
    have hd0 : d ≠ 0 := right_ne_zero_of_mul hm
    rw [cubePull_cplBinomial_gpow_diag A l ha0 hd0]
    set l' := l * (a ^ setWt Aᶜ * d ^ setWt A) / (a ^ setWt A * d ^ setWt Aᶜ)
    have hl' : l' ≠ 0 := div_ne_zero (mul_ne_zero hl (mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ hd0)))
      (mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ hd0))
    have hbal' : setWt A = 6 → l' ^ 2 = 1 := fun h6 ↦ by
      have heq : setWt A = setWt Aᶜ := hp.2.2.2.2.2.1.mp h6
      have el : l' = l := by
        simp only [l', heq]
        have hne : a ^ setWt Aᶜ * d ^ setWt Aᶜ ≠ 0 := mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ hd0)
        field_simp [hne]
      rw [el]; exact hbal h6
    refine ⟨cplBinomial A l', ⟨A, l', hA, hl', hbal', rfl⟩,
      a ^ setWt A * d ^ setWt Aᶜ, mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ hd0),
      false, (1, 0, 0, 1), by simp [gdet],
      by rw [Bool.cond_false, cubePull_id (polyMA_cplBinomial A l')]⟩
  · -- Anti-diagonal `m = (0, b, c, 0)`: forces `l² = 1`, and since `|A ∩ O| = |Aᶜ ∩ O| = 2`, `l' = l`!
    obtain ⟨a, b, c, d⟩ := m
    simp only at ha hd; subst ha hd
    simp only [gdet, zero_mul, zero_sub, neg_ne_zero] at hm
    have hb0 : b ≠ 0 := left_ne_zero_of_mul hm
    have hc0 : c ≠ 0 := right_ne_zero_of_mul hm
    -- First show `l² = 1` from the anti-diagonal stabilizer
    have hl2 : l ^ 2 = 1 := by
      rw [cubePull_cplBinomial_antidiag A hl hb0 hc0] at hstab
      have hA4c : Aᶜ.card = 4 := by
        have := card_add_card_compl A; rw [Fintype.card_fin, hA4] at this; omega
      have h1 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent A)) hstab
      have h2 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent Aᶜ)) hstab
      have hne : A ≠ Aᶜ := fun h ↦ by
        have h0 := Finset.ext_iff.mp h 0
        simp at h0
      simp only [coeff_C_mul, coeff_cplBinomial', hne, hne.symm, ite_true, ite_false,
        add_zero, zero_add, mul_one, hA4, hA4c] at h1 h2
      have hbc : b ^ 4 * c ^ 4 ≠ 0 := mul_ne_zero (pow_ne_zero 4 hb0) (pow_ne_zero 4 hc0)
      have hlam_eq : lam = -l * b ^ 4 * c ^ 4 := by linear_combination -h1
      have hsimp : -l * b ^ 4 * c ^ 4 * -(b ^ 4 * c ^ 4 / (l * b ^ 4 * c ^ 4)) = b ^ 4 * c ^ 4 := by
        field_simp [hl, hbc]
      rw [hsimp, hlam_eq] at h2
      have : b ^ 4 * c ^ 4 * (l ^ 2 - 1) = 0 := by linear_combination -h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hbc)
    rw [cubePull_cplBinomial_gpow_antidiag A l hb0 hc0, hp.2.1, hp.2.2.1]
    have hdiv : l * (b ^ 2 * c ^ 2) / (b ^ 2 * c ^ 2) = l := by
      have hne : b ^ 2 * c ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hb0) (pow_ne_zero 2 hc0)
      field_simp [hne]
    rw [hdiv]
    have hsc0 : (b * c) ^ 4 * b ^ 2 * c ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 4 (mul_ne_zero hb0 hc0)) (pow_ne_zero 2 hb0))
        (pow_ne_zero 2 hc0)
    refine ⟨cplBinomial (symmDiff A oddSet) l,
      ⟨symmDiff A oddSet, l, hp.2.2.2.2.1, hl, fun _ ↦ hl2, rfl⟩,
      _, hsc0, false, (1, 0, 0, 1), by simp [gdet],
      by rw [Bool.cond_false, cubePull_id (polyMA_cplBinomial _ _)]⟩

/-! ## Common-orbit matching between `cplBinomial` and `binomialPoly` -/

private theorem comOrbit_cplBinomial_binomialPoly [CharZero K] {A : Finset (Fin 8)}
    (hA : A.card = 4 ∨ A = ∅ ∨ A = Finset.univ) {l : K} (hl : l ≠ 0) {j : Fin 35} {κ' : K}
    (_hκ' : κ' ≠ 0) (hco : ComOrbit (cplBinomial A l) (binomialPoly j κ')) :
    A.card = 4 ∧
      (support j = A ∨ support j = A.image (Symmetry.gen 2) ∨
        support j = Aᶜ ∨ support j = (A.image (Symmetry.gen 2))ᶜ) ∧
      (κ' = l ∨ κ' * l = 1) := by
  obtain ⟨k, hk, e, g, hg, he⟩ := hco
  have hcond : ∃ A', (A' = A ∨ A' = A.image (Symmetry.gen 2)) ∧
      cond e (rename (Symmetry.gen 2) (cplBinomial A l)) (cplBinomial A l) = cplBinomial A' l := by
    cases e
    · exact ⟨A, Or.inl rfl, rfl⟩
    · exact ⟨A.image (Symmetry.gen 2), Or.inr rfl, rename_rho_cplBinomial A l⟩
  obtain ⟨A', hA'mem, hcs⟩ := hcond
  rw [hcs] at he
  have hA' : A'.card = 4 ∨ A' = ∅ ∨ A' = Finset.univ := by
    rcases hA'mem with rfl | rfl
    · exact hA
    · rcases hA with h4 | rfl | rfl
      · exact Or.inl (by rw [card_image_of_injective _ (Symmetry.gen 2).injective]; exact h4)
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr (Finset.image_univ_of_surjective (Symmetry.gen 2).surjective))
  -- First rule out `A' = ∅` or `A' = univ` (a common pullback of `∏X - l` cannot have only card-4 coeffs)
  have hA'4 : A'.card = 4 := by
    rcases hA' with h4 | h0 | hu
    · exact h4
    · exfalso
      have hdiag : (g.2.1 = 0 ∧ g.2.2.1 = 0) ∨ (g.1 = 0 ∧ g.2.2.2 = 0) := by
        refine univ_diag_or_antidiag_of_coeffs (inv_ne_zero hl) hg fun T hTm ↦ ?_
        have hT4 : T.card ≠ 4 := by simp at hTm; omega
        have h1 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent T)) he
        rw [h0, cplBinomial_compl (∅ : Finset (Fin 8)) hl, compl_empty, cubePull_C_mul,
          ← mul_assoc, ← C_mul, coeff_C_mul] at h1
        rw [binomialPoly_eq_cplBinomial, coeff_cplBinomial'] at h1
        have h4j := (support_complement j).1
        have n1 : support j ≠ T := fun e' ↦ hT4 (e' ▸ h4j)
        have n2 : (support j)ᶜ ≠ T := fun e' ↦ hT4 (by
          have := card_add_card_compl (support j); rw [Fintype.card_fin, h4j, e'] at this; omega)
        simp only [n1, n2, ite_false, add_zero] at h1
        have hkl : k * (-l) ≠ 0 := mul_ne_zero hk (neg_ne_zero.mpr hl)
        set val : K := (cubePull (cplBinomial Finset.univ l⁻¹) (fun _ ↦ g)).coeff
          (Multiaffine.squarefreeExponent T)
        have h0' : (k * (-l)) * val = 0 := h1.symm
        exact (mul_eq_zero.mp h0').resolve_left hkl
      have hcj := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent (support j))) he
      rw [h0, coeff_C_mul, binomialPoly_eq_cplBinomial, coeff_cplBinomial'] at hcj
      have hne : (support j)ᶜ ≠ support j := fun h ↦ by
        have h7s : (7 : Fin 8) ∈ support j := (support_complement j).2.1
        have : (7 : Fin 8) ∈ (support j)ᶜ := h.symm ▸ h7s
        exact (mem_compl.mp this) h7s
      rw [ite_eq_left rfl, ite_eq_right hne, add_zero, coeff_cubePull_cplBinomial] at hcj
      have h4j := (support_complement j).1
      have hsdiff : (Finset.univ \ support j).card = 4 := by
        rw [Finset.card_sdiff, Finset.inter_univ, card_univ, Fintype.card_fin, h4j]
      simp only [empty_inter, empty_sdiff, compl_empty, univ_inter, card_empty, pow_zero,
        one_mul, h4j, hsdiff] at hcj
      rcases hdiag with ⟨hb, hc⟩ | ⟨ha, hd⟩
      · rw [hb, hc] at hcj; simp at hcj
      · rw [ha, hd] at hcj; simp at hcj
    · exfalso
      have hdiag : (g.2.1 = 0 ∧ g.2.2.1 = 0) ∨ (g.1 = 0 ∧ g.2.2.2 = 0) := by
        refine univ_diag_or_antidiag_of_coeffs hl hg fun T hTm ↦ ?_
        have hT4 : T.card ≠ 4 := by simp at hTm; omega
        have h1 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent T)) he
        rw [hu, coeff_C_mul, binomialPoly_eq_cplBinomial, coeff_cplBinomial'] at h1
        have h4j := (support_complement j).1
        have n1 : support j ≠ T := fun e' ↦ hT4 (e' ▸ h4j)
        have n2 : (support j)ᶜ ≠ T := fun e' ↦ hT4 (by
          have := card_add_card_compl (support j); rw [Fintype.card_fin, h4j, e'] at this; omega)
        rw [ite_eq_right n1, ite_eq_right n2, add_zero] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left hk
      have hcj := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent (support j))) he
      rw [hu, coeff_C_mul, binomialPoly_eq_cplBinomial, coeff_cplBinomial'] at hcj
      have hne : (support j)ᶜ ≠ support j := fun h ↦ by
        have h7s : (7 : Fin 8) ∈ support j := (support_complement j).2.1
        have : (7 : Fin 8) ∈ (support j)ᶜ := h.symm ▸ h7s
        exact (mem_compl.mp this) h7s
      rw [ite_eq_left rfl, ite_eq_right hne, add_zero, coeff_cubePull_cplBinomial] at hcj
      have h4j := (support_complement j).1
      have hsdiff : (Finset.univ \ support j).card = 4 := by
        rw [Finset.card_sdiff, Finset.inter_univ, card_univ, Fintype.card_fin, h4j]
      simp only [univ_inter, compl_univ, empty_inter, empty_sdiff, card_empty, pow_zero,
        mul_one, one_mul, h4j, hsdiff] at hcj
      rcases hdiag with ⟨hb, hc⟩ | ⟨ha, hd⟩
      · rw [hb, hc] at hcj; simp at hcj
      · rw [ha, hd] at hcj; simp at hcj
  -- Now `A'.card = 4`, so `A.card = 4` and we apply `eq_of_comOrbit_binomialPoly`!
  have hA4 : A.card = 4 := by
    rcases hA'mem with rfl | rfl
    · exact hA'4
    · rwa [card_image_of_injective _ (Symmetry.gen 2).injective] at hA'4
  refine ⟨hA4, ?_⟩
  by_cases h7 : (7 : Fin 8) ∈ A'
  · obtain ⟨i', hi'⟩ := exists_support_of_card_four_mem_seven hA'4 h7
    rw [← hi', ← binomialPoly_eq_cplBinomial] at he
    have hco' : ComOrbit (binomialPoly i' l) (C 1 * binomialPoly j κ') := by
      rw [C_1, one_mul]; exact ⟨k, hk, false, g, hg, by rw [Bool.cond_false]; exact he⟩
    obtain ⟨hs, hk'⟩ := eq_of_comOrbit_binomialPoly hl one_ne_zero hco'
    -- Actually `e = false` so `support j = support i' = A'` (or `rho`, wait: `eq_of_comOrbit_binomialPoly`
    -- doesn't even lose anything since `A' ∈ {A, ρ A}` and `ρ` is an involution!)
    refine ⟨?_, hk'⟩
    rw [hi'] at hs
    rcases hA'mem with rfl | rfl
    · rcases hs with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · rcases hs with h1 | h2
      · exact Or.inr (Or.inl h1)
      · rw [rho_image_rho'] at h2; exact Or.inl h2
  · have h4c : A'ᶜ.card = 4 := by
      have := card_add_card_compl A'; rw [Fintype.card_fin, hA'4] at this; omega
    obtain ⟨i', hi'⟩ := exists_support_of_card_four_mem_seven h4c (mem_compl.mpr h7)
    rw [cplBinomial_compl A' hl, ← hi', ← binomialPoly_eq_cplBinomial, cubePull_C_mul,
      ← mul_assoc, ← C_mul] at he
    have hco' : ComOrbit (binomialPoly i' l⁻¹) (C 1 * binomialPoly j κ') := by
      rw [C_1, one_mul]
      exact ⟨k * -l, mul_ne_zero hk (neg_ne_zero.mpr hl), false, g, hg, by rw [Bool.cond_false]; exact he⟩
    obtain ⟨hs, hk'⟩ := eq_of_comOrbit_binomialPoly (inv_ne_zero hl) one_ne_zero hco'
    rw [hi'] at hs
    refine ⟨?_, ?_⟩
    · rcases hA'mem with rfl | rfl
      · rcases hs with h1 | h2
        · exact Or.inr (Or.inr (Or.inl h1))
        · rw [rho_image_compl'] at h2; exact Or.inr (Or.inr (Or.inr h2))
      · rcases hs with h1 | h2
        · exact Or.inr (Or.inr (Or.inr h1))
        · rw [rho_image_compl', rho_image_rho'] at h2; exact Or.inr (Or.inr (Or.inl h2))
    · rcases hk' with h1 | h2
      · exact Or.inr (by rw [h1, inv_mul_cancel₀ hl])
      · exact Or.inl (by apply mul_left_cancel₀ (inv_ne_zero hl); rw [mul_comm, h2, inv_mul_cancel₀ hl])

/-! ## Complete `O2-pt` separation and classification of GA quartic binomials -/

/-- Exact `O2-pt` equivalence relation on agreeing quartic binomials `B_i(κ)` (`i ∈ agreeingIndices`,
`κ ≠ 0`).
* When `i ∈ {22, 33}` (or `i ∈ {4, 9}` with `κ² = 1`): class of `B_{22}(1)` (`gaPmClass = 0`).
* When `i = 29` (or `i = 7` with `κ² = 1`): class of `B_{29}(1)` (`gaPmClass = 1`).
* When `i = 15` with `κ² = 1`: class of `B_{15}(1)` (`gaPmClass = 2`, absorbs `∏X - l`).
* When `i ∈ {4, 7, 9, 15}` with `κ² ≠ 1`: `j ∈ {i, ρ(i)}` and `κ' ∈ {κ, κ⁻¹}`. -/
def BinPtRel (i : Fin 35) (κ : K) (j : Fin 35) (κ' : K) : Prop :=
  κ ≠ 0 ∧ κ' ≠ 0 ∧
    ( -- Class 0: rigid `{22, 33}` and `±1` of `{4, 9}`
      ((i ∈ ({22, 33} : Finset (Fin 35)) ∨ (i ∈ ({4, 9} : Finset (Fin 35)) ∧ κ ^ 2 = 1)) ∧
       (j ∈ ({22, 33} : Finset (Fin 35)) ∨ (j ∈ ({4, 9} : Finset (Fin 35)) ∧ κ' ^ 2 = 1))) ∨
      -- Class 1: rigid `29` and `±1` of `7`
      ((i = 29 ∨ (i = 7 ∧ κ ^ 2 = 1)) ∧
       (j = 29 ∨ (j = 7 ∧ κ' ^ 2 = 1))) ∨
      -- Class 2: `15` at `±1`
      (i = 15 ∧ κ ^ 2 = 1 ∧ j = 15 ∧ κ' ^ 2 = 1) ∨
      -- Weight-six away from `±1`
      (i ∈ ({4, 7, 9, 15} : Finset (Fin 35)) ∧ κ ^ 2 ≠ 1 ∧
       (support j = support i ∨ support j = (support i).image (Symmetry.gen 2)) ∧
       (κ' = κ ∨ κ' * κ = 1)) )

private theorem evalP_binomialPoly_eq_binomF (i : Fin 35) (κ : K) :
    evalP (binomialPoly i κ) = binomF (support i) (complement i) κ := by
  funext f; simp [evalP, binomialPoly, binomF]

/-- Every rigid binomial `B_i(κ)` (`i ∈ {22, 29, 33}`, `κ ≠ 0`) is `U0PtEquiv` to `B_i(1)` over an
algebraically closed field. -/
theorem u0PtEquiv_rigid_one [IsAlgClosed K] {i : Fin 35}
    (hi : i ∈ ({22, 29, 33} : Finset (Fin 35))) {κ : K} (hκ : κ ≠ 0) :
    U0PtEquiv (evalP (binomialPoly i κ)) (evalP (binomialPoly i 1)) := by
  obtain ⟨ν, hν⟩ := IsAlgClosed.exists_pow_nat_eq κ (by norm_num : 0 < 4)
  have hν0 : ν ≠ 0 := by rintro rfl; exact hκ (by rw [← hν]; ring)
  rw [← hν, evalP_binomialPoly_eq_binomF, evalP_binomialPoly_eq_binomF]
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact u0PtEquiv_binomF_rigid (by decide) (by decide) (by decide) hν0
  · exact u0PtEquiv_binomF_rigid (by decide) (by decide) (by decide) hν0
  · exact u0PtEquiv_binomF_rigid (by decide) (by decide) (by decide) hν0

/-- **Complete `O2-pt` classification & separation of all GA quartic binomials**
(algebraically closed, char 0). -/
theorem u0PtEquiv_binomialPoly_iff [IsAlgClosed K] [CharZero K] {i j : Fin 35}
    (hi : i ∈ agreeingIndices) (hj : j ∈ agreeingIndices) {κ κ' : K}
    (hκ : κ ≠ 0) (hκ' : κ' ≠ 0) :
    U0PtEquiv (evalP (binomialPoly i κ)) (evalP (binomialPoly j κ')) ↔ BinPtRel i κ j κ' := by
  have : Infinite K := IsAlgClosed.instInfinite
  have hβ : ∃ β : K, β ^ 8 = -1 := IsAlgClosed.exists_pow_nat_eq (-1) (by norm_num)
  constructor
  · intro h
    refine ⟨hκ, hκ', ?_⟩
    -- Case split on which of the 4 `LatticeClosed` families `(i, κ)` belongs to!
    by_cases hi_wt6 : i ∈ ({4, 7, 9, 15} : Finset (Fin 35)) ∧ κ ^ 2 ≠ 1
    · -- Family 1: `Wt6NonPmFamily i κ`
      obtain ⟨R, ⟨A, l, hA, hl_mem, rfl⟩, hco⟩ := comOrbitSet_of_u0PtEquiv
        (fun R ⟨A, l, _, _, hR⟩ ↦ hR ▸ polyMA_cplBinomial A l)
        (latticeClosed_wt6NonPm hi_wt6.1 hκ hi_wt6.2)
        ⟨support i, κ, Or.inl rfl, Or.inl rfl, binomialPoly_eq_cplBinomial i κ⟩ h
      have hA4 : A.card = 4 := wt6_card_four i A hA
      have hl0 : l ≠ 0 := by rcases hl_mem with rfl | rfl; exact hκ; exact inv_ne_zero hκ
      obtain ⟨-, hsupp, hkrel⟩ := comOrbit_cplBinomial_binomialPoly (Or.inl hA4) hl0 hκ' hco
      have h7j : (7 : Fin 8) ∈ support j := (support_complement j).2.1
      have h7i : (7 : Fin 8) ∈ support i := (support_complement i).2.1
      have h7ir : (7 : Fin 8) ∈ (support i).image (Symmetry.gen 2) := mem_image.mpr ⟨7, h7i, rfl⟩
      have hsupp' : support j = support i ∨ support j = (support i).image (Symmetry.gen 2) := by
        rcases hA with rfl | rfl | rfl | rfl
        · rcases hsupp with h1 | h2 | h3 | h4
          · exact Or.inl h1
          · exact Or.inr h2
          · rw [h3, mem_compl] at h7j; exact absurd h7i h7j
          · rw [h4, mem_compl] at h7j; exact absurd h7ir h7j
        · rcases hsupp with h1 | h2 | h3 | h4
          · exact Or.inr h1
          · rw [rho_image_rho'] at h2; exact Or.inl h2
          · rw [h3, mem_compl] at h7j; exact absurd h7ir h7j
          · rw [rho_image_rho'] at h4; rw [h4, mem_compl] at h7j; exact absurd h7i h7j
        · rcases hsupp with h1 | h2 | h3 | h4
          · rw [h1, mem_compl] at h7j; exact absurd h7i h7j
          · rw [rho_image_compl'] at h2; rw [h2, mem_compl] at h7j; exact absurd h7ir h7j
          · rw [compl_compl] at h3; exact Or.inl h3
          · rw [rho_image_compl', compl_compl] at h4; exact Or.inr h4
        · rcases hsupp with h1 | h2 | h3 | h4
          · rw [h1, mem_compl] at h7j; exact absurd h7ir h7j
          · rw [rho_image_compl', rho_image_rho'] at h2; rw [h2, mem_compl] at h7j; exact absurd h7i h7j
          · rw [compl_compl] at h3; exact Or.inr h3
          · rw [rho_image_compl', rho_image_rho', compl_compl] at h4; exact Or.inl h4
      have hkrel' : κ' = κ ∨ κ' * κ = 1 := by
        rcases hl_mem with rfl | rfl
        · exact hkrel
        · rcases hkrel with h1 | h2
          · exact Or.inr (by rw [h1, inv_mul_cancel₀ hκ])
          · exact Or.inl (by apply mul_left_cancel₀ (inv_ne_zero hκ); rw [mul_comm, h2, inv_mul_cancel₀ hκ])
      exact Or.inr (Or.inr (Or.inr ⟨hi_wt6.1, hi_wt6.2, hsupp', hkrel'⟩))
    · -- Not in `Wt6NonPmFamily`: split into the three remaining cases (Classes 0, 1, 2)
      have hsplit : (i ∈ ({22, 33} : Finset (Fin 35)) ∨ (i ∈ ({4, 9} : Finset (Fin 35)) ∧ κ ^ 2 = 1)) ∨
          (i = 29 ∨ (i = 7 ∧ κ ^ 2 = 1)) ∨ (i = 15 ∧ κ ^ 2 = 1) := by
        simp only [agreeingIndices, mem_insert, mem_singleton] at hi
        push Not at hi_wt6
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inr ⟨by decide, hi_wt6 (by decide)⟩)
        · exact Or.inr (Or.inl (Or.inr ⟨rfl, hi_wt6 (by decide)⟩))
        · exact Or.inl (Or.inr ⟨by decide, hi_wt6 (by decide)⟩)
        · exact Or.inr (Or.inr ⟨rfl, hi_wt6 (by decide)⟩)
        · exact Or.inl (Or.inl (by decide))
        · exact Or.inr (Or.inl (Or.inl rfl))
        · exact Or.inl (Or.inl (by decide))
      rcases hsplit with hc0 | hc1 | ⟨rfl, hκ15⟩
      · -- Class 0: `RigidOrbitFamily {1, 4, 5, 7}`
        have hmem0 : RigidOrbitFamily (K := K) {1, 4, 5, 7} (binomialPoly i κ) := by
          refine ⟨support i, κ, ?_, hκ, ?_, binomialPoly_eq_cplBinomial i κ⟩
          · rcases hc0 with h1 | ⟨h1, -⟩ <;>
              (simp only [mem_insert, mem_singleton] at h1; rcases h1 with rfl | rfl <;> decide)
          · intro h6
            rcases hc0 with h1 | ⟨h1, hκ2⟩
            · simp only [mem_insert, mem_singleton] at h1
              rcases h1 with rfl | rfl <;> (exfalso; revert h6; decide)
            · exact hκ2
        obtain ⟨R, ⟨A, l, hA, hl, hbal, rfl⟩, hco⟩ := comOrbitSet_of_u0PtEquiv
          (fun R ⟨A, l, _, _, _, hR⟩ ↦ hR ▸ polyMA_cplBinomial A l)
          (latticeClosed_rigidOrbit (Or.inl rfl)) hmem0 h
        have hpr := rigidOrbit_props (Or.inl rfl) A hA
        obtain ⟨-, hsupp, hkrel⟩ := comOrbit_cplBinomial_binomialPoly (Or.inl hpr.1) hl hκ' hco
        have hj_mem : support j ∈ pairOrbit ({1, 4, 5, 7} : Finset (Fin 8)) := by
          rcases hsupp with h1 | h2 | h3 | h4
          · rwa [h1]
          · rw [h2]; exact hpr.2.2.2.1
          · rw [h3]; exact hpr.2.2.2.2.2.2.2.1
          · rw [h4]; exact hpr.2.2.2.2.2.2.2.2.1
        have hwt_eq : setWt (support j) = 6 → setWt A = 6 := by
          intro h6
          rcases hsupp with h1 | h2 | h3 | h4
          · rwa [← h1]
          · exact hpr.2.2.2.2.2.2.1.mp (h2 ▸ h6)
          · exact hpr.2.2.2.2.2.2.2.2.2.1.mp (h3 ▸ h6)
          · exact hpr.2.2.2.2.2.2.2.2.2.2.mp (h4 ▸ h6)
        have hj_case : j ∈ ({22, 33} : Finset (Fin 35)) ∨ (j ∈ ({4, 9} : Finset (Fin 35)) ∧ κ' ^ 2 = 1) := by
          simp only [agreeingIndices, mem_insert, mem_singleton] at hj
          rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · right; refine ⟨by decide, ?_⟩
            have hl2 : l ^ 2 = 1 := hbal (hwt_eq (by decide))
            rcases hkrel with rfl | h2
            · exact hl2
            · have : κ' ^ 2 * l ^ 2 = 1 := by linear_combination (κ' * l + 1) * h2
              rw [hl2, mul_one] at this; exact this
          · exfalso; revert hj_mem; decide
          · right; refine ⟨by decide, ?_⟩
            have hl2 : l ^ 2 = 1 := hbal (hwt_eq (by decide))
            rcases hkrel with rfl | h2
            · exact hl2
            · have : κ' ^ 2 * l ^ 2 = 1 := by linear_combination (κ' * l + 1) * h2
              rw [hl2, mul_one] at this; exact this
          · exfalso; revert hj_mem; decide
          · exact Or.inl (by decide)
          · exfalso; revert hj_mem; decide
          · exact Or.inl (by decide)
        exact Or.inl ⟨hc0, hj_case⟩
      · -- Class 1: `RigidOrbitFamily {2, 4, 6, 7}`
        have hmem1 : RigidOrbitFamily (K := K) {2, 4, 6, 7} (binomialPoly i κ) := by
          refine ⟨support i, κ, ?_, hκ, ?_, binomialPoly_eq_cplBinomial i κ⟩
          · rcases hc1 with rfl | ⟨rfl, -⟩ <;> decide
          · intro h6
            rcases hc1 with rfl | ⟨rfl, hκ2⟩
            · exfalso; revert h6; decide
            · exact hκ2
        obtain ⟨R, ⟨A, l, hA, hl, hbal, rfl⟩, hco⟩ := comOrbitSet_of_u0PtEquiv
          (fun R ⟨A, l, _, _, _, hR⟩ ↦ hR ▸ polyMA_cplBinomial A l)
          (latticeClosed_rigidOrbit (Or.inr rfl)) hmem1 h
        have hpr := rigidOrbit_props (Or.inr rfl) A hA
        obtain ⟨-, hsupp, hkrel⟩ := comOrbit_cplBinomial_binomialPoly (Or.inl hpr.1) hl hκ' hco
        have hj_mem : support j ∈ pairOrbit ({2, 4, 6, 7} : Finset (Fin 8)) := by
          rcases hsupp with h1 | h2 | h3 | h4
          · rwa [h1]
          · rw [h2]; exact hpr.2.2.2.1
          · rw [h3]; exact hpr.2.2.2.2.2.2.2.1
          · rw [h4]; exact hpr.2.2.2.2.2.2.2.2.1
        have hwt_eq : setWt (support j) = 6 → setWt A = 6 := by
          intro h6
          rcases hsupp with h1 | h2 | h3 | h4
          · rwa [← h1]
          · exact hpr.2.2.2.2.2.2.1.mp (h2 ▸ h6)
          · exact hpr.2.2.2.2.2.2.2.2.2.1.mp (h3 ▸ h6)
          · exact hpr.2.2.2.2.2.2.2.2.2.2.mp (h4 ▸ h6)
        have hj_case : j = 29 ∨ (j = 7 ∧ κ' ^ 2 = 1) := by
          simp only [agreeingIndices, mem_insert, mem_singleton] at hj
          rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exfalso; revert hj_mem; decide
          · right; refine ⟨rfl, ?_⟩
            have hl2 : l ^ 2 = 1 := hbal (hwt_eq (by decide))
            rcases hkrel with rfl | h2
            · exact hl2
            · have : κ' ^ 2 * l ^ 2 = 1 := by linear_combination (κ' * l + 1) * h2
              rw [hl2, mul_one] at this; exact this
          · exfalso; revert hj_mem; decide
          · exfalso; revert hj_mem; decide
          · exfalso; revert hj_mem; decide
          · exact Or.inl rfl
          · exfalso; revert hj_mem; decide
        exact Or.inr (Or.inl ⟨hc1, hj_case⟩)
      · -- Class 2: `Pm15Family`
        have hmem15 : Pm15Family (K := K) (binomialPoly 15 κ) :=
          ⟨{1, 2, 3, 7}, κ, hκ, Or.inl ⟨Or.inl rfl, hκ15⟩,
            by rw [binomialPoly_eq_cplBinomial]; rfl⟩
        obtain ⟨R, ⟨A, l, hl, hcond, rfl⟩, hco⟩ := comOrbitSet_of_u0PtEquiv
          (fun R ⟨A, l, _, _, hR⟩ ↦ hR ▸ polyMA_cplBinomial A l)
          latticeClosed_pm15 hmem15 h
        have hA : A.card = 4 ∨ A = ∅ ∨ A = Finset.univ := by
          rcases hcond with ⟨rfl | rfl, -⟩ | rfl | rfl
          · exact Or.inl (by decide)
          · exact Or.inl (by decide)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        obtain ⟨hA4, hsupp, hkrel⟩ := comOrbit_cplBinomial_binomialPoly hA hl hκ' hco
        rcases hcond with ⟨rfl | rfl, hl2⟩ | rfl | rfl
        · have hj15 : j = 15 := by
            have h7j : (7 : Fin 8) ∈ support j := (support_complement j).2.1
            have h1 : support j = {1, 2, 3, 7} := by
              rcases hsupp with h1 | h2 | h3 | h4
              · exact h1
              · rw [h2]; decide
              · exfalso; rw [h3] at h7j; revert h7j; decide
              · exfalso; rw [h4] at h7j; revert h7j; decide
            have h15 : support (15 : Fin 35) = {1, 2, 3, 7} := by decide
            have : ∀ a b : Fin 35, support a = support b → a = b := by decide
            exact this j 15 (h1.trans h15.symm)
          have hκ'2 : κ' ^ 2 = 1 := by
            rcases hkrel with rfl | h2
            · exact hl2
            · have : κ' ^ 2 * l ^ 2 = 1 := by linear_combination (κ' * l + 1) * h2
              rw [hl2, mul_one] at this; exact this
          exact Or.inr (Or.inr (Or.inl ⟨rfl, hκ15, hj15, hκ'2⟩))
        · have hj15 : j = 15 := by
            have h7j : (7 : Fin 8) ∈ support j := (support_complement j).2.1
            have h1 : support j = {1, 2, 3, 7} := by
              rcases hsupp with h1 | h2 | h3 | h4
              · exfalso; rw [h1] at h7j; revert h7j; decide
              · exfalso; rw [h2] at h7j; revert h7j; decide
              · rw [h3]; decide
              · rw [h4]; decide
            have h15 : support (15 : Fin 35) = {1, 2, 3, 7} := by decide
            have : ∀ a b : Fin 35, support a = support b → a = b := by decide
            exact this j 15 (h1.trans h15.symm)
          have hκ'2 : κ' ^ 2 = 1 := by
            rcases hkrel with rfl | h2
            · exact hl2
            · have : κ' ^ 2 * l ^ 2 = 1 := by linear_combination (κ' * l + 1) * h2
              rw [hl2, mul_one] at this; exact this
          exact Or.inr (Or.inr (Or.inl ⟨rfl, hκ15, hj15, hκ'2⟩))
        · exfalso; revert hA4; decide
        · exfalso; revert hA4; decide
  · -- Sufficiency: `BinPtRel i κ j κ' → U0PtEquiv (evalP (binomialPoly i κ)) (evalP (binomialPoly j κ'))`
    rintro ⟨-, -, ⟨hc0i, hc0j⟩ | ⟨hc1i, hc1j⟩ | ⟨rfl, hκ15, rfl, hκ'15⟩ | ⟨-, hκ2, hs, hk⟩⟩
    · -- Class 0: both connect to `binomialPoly 22 1`!
      have to22 : ∀ (m : Fin 35) (t : K), t ≠ 0 →
          (m ∈ ({22, 33} : Finset (Fin 35)) ∨ (m ∈ ({4, 9} : Finset (Fin 35)) ∧ t ^ 2 = 1)) →
          U0PtEquiv (evalP (binomialPoly m t)) (evalP (binomialPoly 22 1)) := by
        intro m t ht hm
        rcases hm with hm | ⟨hm, ht2⟩
        · have h1 := u0PtEquiv_rigid_one (by
            simp only [mem_insert, mem_singleton] at hm ⊢; tauto) ht
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact h1
          · refine Relation.EqvGen.trans _ _ _ h1 ?_
            exact ((u0DeclEquiv_binomialPoly_pm_iff hβ (by norm_num) one_ne_zero).mpr
              ⟨by norm_num, by decide, fun _ ↦ rfl⟩).toPt
        · -- `m ∈ {4, 9}`, `t^2 = 1`: `B_m(t) ~decl B_22(t) ~pt B_22(1)`!
          have h1 : U0DeclEquiv (evalP (binomialPoly m t)) (evalP (binomialPoly 22 t)) := by
            refine (u0DeclEquiv_binomialPoly_pm_iff hβ ht2 ht).mpr ⟨ht2, ?_, fun _ ↦ rfl⟩
            simp only [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl <;> decide
          exact Relation.EqvGen.trans _ _ _ h1.toPt (u0PtEquiv_rigid_one (by decide) ht)
      exact Relation.EqvGen.trans _ _ _ (to22 i κ hκ hc0i)
        (Relation.EqvGen.symm _ _ (to22 j κ' hκ' hc0j))
    · -- Class 1: both connect to `binomialPoly 29 1`!
      have to29 : ∀ (m : Fin 35) (t : K), t ≠ 0 →
          (m = 29 ∨ (m = 7 ∧ t ^ 2 = 1)) →
          U0PtEquiv (evalP (binomialPoly m t)) (evalP (binomialPoly 29 1)) := by
        intro m t ht hm
        rcases hm with rfl | ⟨rfl, ht2⟩
        · exact u0PtEquiv_rigid_one (by decide) ht
        · have h1 : U0DeclEquiv (evalP (binomialPoly 7 t)) (evalP (binomialPoly 29 t)) :=
            (u0DeclEquiv_binomialPoly_pm_iff hβ ht2 ht).mpr ⟨ht2, by decide, fun _ ↦ rfl⟩
          exact Relation.EqvGen.trans _ _ _ h1.toPt (u0PtEquiv_rigid_one (by decide) ht)
      exact Relation.EqvGen.trans _ _ _ (to29 i κ hκ hc1i)
        (Relation.EqvGen.symm _ _ (to29 j κ' hκ' hc1j))
    · -- Class 2: `15` at `±1`
      exact ((u0DeclEquiv_binomialPoly_pm_iff hβ hκ15 hκ').mpr
        ⟨hκ'15, by decide, fun h ↦ absurd h (by decide)⟩).toPt
    · -- Weight-six away from `±1`
      exact ((u0DeclEquiv_binomialPoly_iff hκ hκ2).mpr ⟨hs, hk⟩).toPt

end

end IntegrableSystems.CubeType.O2Pt
