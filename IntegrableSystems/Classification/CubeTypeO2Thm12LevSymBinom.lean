module

public import IntegrableSystems.Classification.CubeTypeO2Thm12LevSymAff

/-!
# Level symmetries of the GA binomials (T12.10, T12.11, kind `.binom i κ`)

Jet tower `docs/conjectures/o2-jet-tower.md` §13.4, rows `X_A − X_B` and `∏X − 1` of the `LevSym`
table.

For `A = X_S − κ X_{Sᶜ}` (`S = support i`, `i` one of the seven agreeing indices, `κ ≠ 0`):

* **each level map is a scaling or an inverted scaling** (`diag_or_anti`): at a pole (or a zero)
  `p` of the level map at slot `a`, one of the two pulled-back products vanishes and the other is a
  product of one-variable functions, which `X_S − κX_{Sᶜ}` restricted to `x_a = p` is only for
  `p = 0` (the cross-ratio test `binom_cross` at four points);
* **the inversions are common** (`anti_empty_or_univ`): with anti-diagonal maps on the slot set
  `I`, the pullback is `c₁X_{S△I} − c₂X_{Sᶜ△I}`, and the coefficient of `X_S` forces `I = ∅` or
  `I = univ`;
* the twist is a binomial `X_S − κ'X_{Sᶜ}` (no inversion), or, with the common inversion, the
  binomial of `Sᶜ △ {1,2,3,7}` or `∏X − κ'` (for `S = {1,2,3,7}`): **`levSymTwist_binomialPoly`**.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12LevSym

open Function Finset MvPolynomial
open O2MainConditional O2Thm5Statement O2SepIrr O2Thm12 O2Thm12Close QuarticBinomials

noncomputable section

/-- The support of a listed binomial. -/
local notation "𝒮" => QuarticBinomials.support

variable {K : Type*} [Field K]

/-! ## Evaluating the pullback -/

theorem eval_cubePull_binomialPoly (i : Fin 35) (κ : K) (μ : Fin 8 → K × K × K × K)
    (x : Fin 8 → K) :
    eval x (cubePull (binomialPoly i κ) μ) =
      ∏ k, (if k ∈ 𝒮 i then nn (μ k) (x k) else dd (μ k) (x k)) -
        κ * ∏ k, (if k ∈ 𝒮 i then dd (μ k) (x k) else nn (μ k) (x k)) := by
  rw [binomialPoly, MixedVertexComplete.cubePull_sub, cubePull_C_mul, map_sub, map_mul, eval_C,
    HomRedQuartic.cubePull_prod_X, HomRedQuartic.cubePull_prod_X, map_prod, map_prod,
    (support_complement i).2.2]
  congr 1
  · refine prod_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp [nn, dd]
  · congr 1
    refine prod_congr rfl fun k _ ↦ ?_
    by_cases hk : k ∈ 𝒮 i <;> simp [hk, nn, dd]

/-! ## Products at four points -/

/-- The point `1` with the values `p, α, β` at the slots `a, t, u`. -/
def pt (a t u : Fin 8) (p α β : K) : Fin 8 → K :=
  update (update (update (fun _ ↦ (1 : K)) a p) t α) u β

theorem prod_pt (F : Fin 8 → K → K) {a t u : Fin 8} (hat : a ≠ t) (hau : a ≠ u) (htu : t ≠ u)
    (p α β : K) :
    ∏ k, F k (pt a t u p α β k) =
      F a p * F t α * F u β * ∏ k ∈ ((univ.erase a).erase t).erase u, F k 1 := by
  have ht : t ∈ univ.erase a := mem_erase.mpr ⟨hat.symm, mem_univ t⟩
  have hu : u ∈ (univ.erase a).erase t := mem_erase.mpr ⟨htu.symm, mem_erase.mpr ⟨hau.symm, mem_univ u⟩⟩
  rw [← mul_prod_erase univ _ (mem_univ a), ← mul_prod_erase _ _ ht, ← mul_prod_erase _ _ hu]
  have e1 : pt a t u p α β a = p := by simp [pt, update_of_ne hat, update_of_ne hau]
  have e2 : pt a t u p α β t = α := by simp [pt, update_of_ne htu]
  have e3 : pt a t u p α β u = β := by simp [pt]
  rw [e1, e2, e3]
  simp only [mul_assoc]
  congr 3
  refine prod_congr rfl fun k hk ↦ ?_
  simp only [mem_erase] at hk
  simp [pt, update_of_ne hk.1, update_of_ne hk.2.1, update_of_ne hk.2.2.1]

theorem prod_mem_pt (T : Finset (Fin 8)) {a t u : Fin 8} (hat : a ≠ t) (hau : a ≠ u) (htu : t ≠ u)
    (p α β : K) :
    ∏ k ∈ T, pt a t u p α β k =
      (if a ∈ T then p else 1) * (if t ∈ T then α else 1) * (if u ∈ T then β else 1) := by
  have hm := prod_ite_mem univ T (pt a t u p α β)
  rw [univ_inter] at hm
  have hp := prod_pt (fun k (s : K) ↦ if k ∈ T then s else 1) hat hau htu p α β
  rw [← hm, hp]
  simp

/-- **The cross-ratio test**: `X_S − κX_{Sᶜ}` restricted to `x_a = p` is a product of
one-variable functions only for `p = 0`. -/
theorem binom_cross (S : Finset (Fin 8)) {a t u : Fin 8} (ht : t ∈ S) (hu : u ∉ S) (hat : a ≠ t)
    (hau : a ≠ u) {κ : K} (hκ : κ ≠ 0) (F : Fin 8 → K → K) (c p : K)
    (h : ∀ x : Fin 8 → K, x a = p →
      (∏ k ∈ S, x k) - κ * ∏ k ∈ Sᶜ, x k = c * ∏ k, F k (x k)) : p = 0 := by
  have htu : t ≠ u := fun h ↦ hu (h ▸ ht)
  have hx : ∀ α β : K, pt a t u p α β a = p := fun α β ↦ by
    simp [pt, update_of_ne hat, update_of_ne hau]
  have L : ∀ α β : K, (∏ k ∈ S, pt a t u p α β k) - κ * ∏ k ∈ Sᶜ, pt a t u p α β k =
      c * (F a p * F t α * F u β * ∏ k ∈ ((univ.erase a).erase t).erase u, F k 1) := fun α β ↦ by
    rw [h _ (hx α β), prod_pt F hat hau htu]
  have h11 := L 1 1
  have h00 := L 0 0
  have h10 := L 1 0
  have h01 := L 0 1
  rw [prod_mem_pt _ hat hau htu, prod_mem_pt _ hat hau htu] at h11 h00 h10 h01
  have hcross : ((if a ∈ S then p else 1) * 1 * 1 - κ * ((if a ∈ Sᶜ then p else 1) * 1 * 1)) *
      ((if a ∈ S then p else 1) * 0 * 1 - κ * ((if a ∈ Sᶜ then p else 1) * 1 * 0)) =
      ((if a ∈ S then p else 1) * 1 * 1 - κ * ((if a ∈ Sᶜ then p else 1) * 1 * 0)) *
      ((if a ∈ S then p else 1) * 0 * 1 - κ * ((if a ∈ Sᶜ then p else 1) * 1 * 1)) := by
    simp only [ht, hu, mem_compl, not_true_eq_false, not_false_eq_true, if_true, if_false]
      at h11 h00 h10 h01 ⊢
    rw [h11, h00, h10, h01]; ring
  by_cases ha : a ∈ S
  · simp only [ha, mem_compl, not_true_eq_false, if_true, if_false] at hcross
    have : κ * p = 0 := by linear_combination hcross
    exact (mul_eq_zero.mp this).resolve_left hκ
  · simp only [ha, mem_compl, not_false_eq_true, if_true, if_false] at hcross
    have : κ * p = 0 := by linear_combination hcross
    exact (mul_eq_zero.mp this).resolve_left hκ

/-! ## Each level map is a scaling or an inverted scaling -/

/-- Diagonal slot datum `(u, 0, 0, z)`. -/
def IsDiag (g : K × K × K × K) : Prop := g.2.1 = 0 ∧ g.2.2.1 = 0

/-- Anti-diagonal slot datum `(0, v, w, 0)`. -/
def IsAnti (g : K × K × K × K) : Prop := g.1 = 0 ∧ g.2.2.2 = 0

/-- The level symmetry equation of a binomial, evaluated. -/
def BinSym (i : Fin 35) (κ e : K) (σ : Fin 4 → K × K × K × K) : Prop :=
  ∀ x : Fin 8 → K, (∏ k ∈ 𝒮 i, x k) - κ * ∏ k ∈ (𝒮 i)ᶜ, x k =
    e * ((∏ k, (if k ∈ 𝒮 i then nn (σ (levelMap k)) (x k) else dd (σ (levelMap k)) (x k))) -
      κ * ∏ k, (if k ∈ 𝒮 i then dd (σ (levelMap k)) (x k) else nn (σ (levelMap k)) (x k)))

theorem exists_tu {i : Fin 35} (hi : i ∈ agreeingIndices) (a : Fin 8) :
    ∃ t ∈ 𝒮 i, t ≠ a ∧ ∃ u, u ∉ 𝒮 i ∧ u ≠ a := by
  revert a; revert hi; revert i; decide

/-- A vanishing denominator or numerator at `x_a = p` forces `p = 0`. -/
theorem binSym_root {i : Fin 35} (hi : i ∈ agreeingIndices) {κ e : K} (hκ : κ ≠ 0)
    {σ : Fin 4 → K × K × K × K} (H : BinSym i κ e σ) (a : Fin 8) {p : K}
    (hp : dd (σ (levelMap a)) p = 0 ∨ nn (σ (levelMap a)) p = 0) : p = 0 := by
  unfold BinSym at H
  obtain ⟨t, ht, hta, u, hu, hua⟩ := exists_tu hi a
  set S := 𝒮 i
  have key : ∃ (c : K) (F : Fin 8 → K → K), ∀ x : Fin 8 → K, x a = p →
      (∏ k ∈ S, x k) - κ * ∏ k ∈ Sᶜ, x k = c * ∏ k, F k (x k) := by
    by_cases ha : a ∈ S <;> rcases hp with hp | hp
    · refine ⟨e, fun k s ↦ if k ∈ S then nn (σ (levelMap k)) s else dd (σ (levelMap k)) s,
        fun x hx ↦ ?_⟩
      have hz : (∏ k, if k ∈ S then dd (σ (levelMap k)) (x k) else nn (σ (levelMap k)) (x k)) =
          0 := prod_eq_zero (mem_univ a) (by simp [ha, hx, hp])
      rw [H x, hz]; ring
    · refine ⟨-(e * κ), fun k s ↦ if k ∈ S then dd (σ (levelMap k)) s else nn (σ (levelMap k)) s,
        fun x hx ↦ ?_⟩
      have hz : (∏ k, if k ∈ S then nn (σ (levelMap k)) (x k) else dd (σ (levelMap k)) (x k)) =
          0 := prod_eq_zero (mem_univ a) (by simp [ha, hx, hp])
      rw [H x, hz]; ring
    · refine ⟨-(e * κ), fun k s ↦ if k ∈ S then dd (σ (levelMap k)) s else nn (σ (levelMap k)) s,
        fun x hx ↦ ?_⟩
      have hz : (∏ k, if k ∈ S then nn (σ (levelMap k)) (x k) else dd (σ (levelMap k)) (x k)) =
          0 := prod_eq_zero (mem_univ a) (by simp [ha, hx, hp])
      rw [H x, hz]; ring
    · refine ⟨e, fun k s ↦ if k ∈ S then nn (σ (levelMap k)) s else dd (σ (levelMap k)) s,
        fun x hx ↦ ?_⟩
      have hz : (∏ k, if k ∈ S then dd (σ (levelMap k)) (x k) else nn (σ (levelMap k)) (x k)) =
          0 := prod_eq_zero (mem_univ a) (by simp [ha, hx, hp])
      rw [H x, hz]; ring
  obtain ⟨c, F, hF⟩ := key
  exact binom_cross S ht hu hta.symm hua.symm hκ F c p hF

theorem diag_or_anti {i : Fin 35} (hi : i ∈ agreeingIndices) {κ e : K} (hκ : κ ≠ 0)
    {σ : Fin 4 → K × K × K × K} (H : BinSym i κ e σ) (a : Fin 8)
    (hdet : gdet (σ (levelMap a)) ≠ 0) :
    IsDiag (σ (levelMap a)) ∨ IsAnti (σ (levelMap a)) := by
  have P1 : (σ (levelMap a)).2.2.1 ≠ 0 → (σ (levelMap a)).2.2.2 = 0 := fun hw ↦ by
    obtain ⟨s, hs⟩ := exists_dd_eq_zero hw
    have := binSym_root hi hκ H a (Or.inl hs)
    subst this; simpa [dd] using hs
  have P2 : (σ (levelMap a)).1 ≠ 0 → (σ (levelMap a)).2.1 = 0 := fun hu ↦ by
    have hs : nn (σ (levelMap a)) (-(σ (levelMap a)).2.1 / (σ (levelMap a)).1) = 0 := by
      simp only [nn]; field_simp; ring
    have := binSym_root hi hκ H a (Or.inr hs)
    have h0 : (σ (levelMap a)).2.1 = 0 ∨ (σ (levelMap a)).1 = 0 := by
      simpa [neg_div, div_eq_zero_iff] using this
    exact h0.resolve_right hu
  generalize σ (levelMap a) = g at P1 P2 hdet ⊢
  obtain ⟨u, v, w, z⟩ := g
  simp only [IsDiag, IsAnti, gdet] at P1 P2 hdet ⊢
  by_cases hu : u = 0
  · subst hu
    have hw : w ≠ 0 := fun h ↦ hdet (by simp [h])
    exact Or.inr ⟨rfl, P1 hw⟩
  · have hv := P2 hu
    subst hv
    have hz : z ≠ 0 := fun h ↦ hdet (by simp [h])
    exact Or.inl ⟨rfl, by_contra fun hw ↦ hz (P1 hw)⟩

/-! ## Pullbacks of monomials by scalings and inverted scalings -/

/-- The coefficient of a slot in a diagonal or anti-diagonal pullback of `X_T`. -/
def daCoef (T I : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K) (k : Fin 8) : K :=
  if k ∈ T then (if k ∈ I then (μ k).2.1 else (μ k).1)
  else (if k ∈ I then (μ k).2.2.1 else (μ k).2.2.2)

/-- Anti-diagonal on `I`, diagonal off `I`. -/
def DAOn (I : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K) : Prop :=
  ∀ k, (k ∈ I → IsAnti (μ k)) ∧ (k ∉ I → IsDiag (μ k))

theorem cubePull_prod_X_da (T : Finset (Fin 8)) {I : Finset (Fin 8)}
    {μ : Fin 8 → K × K × K × K} (hI : DAOn I μ) :
    cubePull (∏ k ∈ T, X k) μ = C (∏ k, daCoef T I μ k) * ∏ k ∈ symmDiff T I, X k := by
  have hm := prod_ite_mem univ (symmDiff T I) (fun k ↦ (X k : MvPolynomial (Fin 8) K))
  rw [univ_inter] at hm
  rw [HomRedQuartic.cubePull_prod_X, ← hm, map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ ↦ ?_
  obtain ⟨hA, hD⟩ := hI k
  by_cases hT : k ∈ T <;> by_cases hk : k ∈ I
  · obtain ⟨h1, h2⟩ := hA hk
    simp [daCoef, hT, hk, h1, Finset.mem_symmDiff]
  · obtain ⟨h1, h2⟩ := hD hk
    simp [daCoef, hT, hk, h1, h2, Finset.mem_symmDiff]
  · obtain ⟨h1, h2⟩ := hA hk
    simp [daCoef, hT, hk, h2, Finset.mem_symmDiff]
  · obtain ⟨h1, h2⟩ := hD hk
    simp [daCoef, hT, hk, h2, Finset.mem_symmDiff]

theorem daCoef_ne_zero (T : Finset (Fin 8)) {I : Finset (Fin 8)} {μ : Fin 8 → K × K × K × K}
    (hI : DAOn I μ) (hdet : ∀ k, gdet (μ k) ≠ 0) (k : Fin 8) : daCoef T I μ k ≠ 0 := by
  obtain ⟨hA, hD⟩ := hI k
  have h := hdet k
  by_cases hk : k ∈ I
  · obtain ⟨h1, h2⟩ := hA hk
    rw [gdet, h1, zero_mul, zero_sub, neg_ne_zero] at h
    by_cases hT : k ∈ T <;> simp [daCoef, hT, hk, left_ne_zero_of_mul h, right_ne_zero_of_mul h]
  · obtain ⟨h1, h2⟩ := hD hk
    rw [gdet, h1, zero_mul, sub_zero] at h
    by_cases hT : k ∈ T <;> simp [daCoef, hT, hk, left_ne_zero_of_mul h, right_ne_zero_of_mul h]

theorem cubePull_binomialPoly_da (i : Fin 35) (κ : K) {I : Finset (Fin 8)}
    {μ : Fin 8 → K × K × K × K} (hI : DAOn I μ) :
    cubePull (binomialPoly i κ) μ =
      C (∏ k, daCoef (𝒮 i) I μ k) * ∏ k ∈ symmDiff (𝒮 i) I, X k -
        C (κ * ∏ k, daCoef (𝒮 i)ᶜ I μ k) * ∏ k ∈ symmDiff (𝒮 i)ᶜ I, X k := by
  rw [binomialPoly, MixedVertexComplete.cubePull_sub, cubePull_C_mul, (support_complement i).2.2,
    cubePull_prod_X_da _ hI, cubePull_prod_X_da _ hI, C_mul, mul_assoc]

theorem coeff_prod_X (T S : Finset (Fin 8)) :
    (∏ k ∈ T, X k : MvPolynomial (Fin 8) K).coeff (Multiaffine.squarefreeExponent S) =
      if T = S then 1 else 0 := by
  rw [Multiaffine.prod_X_eq_monomial, coeff_monomial]
  by_cases h : T = S
  · simp [h]
  · rw [if_neg (fun h' ↦ h (Multiaffine.squarefreeExponent_injective h')), if_neg h]

/-- **The inversions are common**: a diagonal/anti-diagonal level symmetry is anti-diagonal on
no slot or on every slot. -/
theorem anti_empty_or_univ {i : Fin 35} {κ e : K} {I : Finset (Fin 8)}
    {μ : Fin 8 → K × K × K × K} (hI : DAOn I μ)
    (hsym : binomialPoly i κ = C e * cubePull (binomialPoly i κ) μ) : I = ∅ ∨ I = univ := by
  set S := 𝒮 i
  have hS : Sᶜ ≠ S := fun h ↦ by
    have h7 : (7 : Fin 8) ∈ S := (support_complement i).2.1
    have : (7 : Fin 8) ∈ Sᶜ := by rw [h]; exact h7
    exact (mem_compl.mp this) h7
  have hc := congrArg (fun P : MvPolynomial (Fin 8) K ↦ P.coeff (Multiaffine.squarefreeExponent S))
    hsym
  beta_reduce at hc
  rw [cubePull_binomialPoly_da i κ hI, coeff_C_mul, coeff_sub, coeff_C_mul, coeff_C_mul,
    coeff_prod_X, coeff_prod_X, binomialPoly, coeff_sub, coeff_C_mul, coeff_prod_X,
    coeff_prod_X, (support_complement i).2.2, if_pos rfl, if_neg hS] at hc
  by_contra hne
  rw [not_or] at hne
  have h1 : symmDiff S I ≠ S := fun h ↦ hne.1 (symmDiff_eq_left.mp h)
  have h2 : symmDiff Sᶜ I ≠ S := fun h ↦ hne.2 (by
    rw [← symmDiff_symmDiff_cancel_left Sᶜ I, h, compl_symmDiff_self]; rfl)
  rw [if_neg h1, if_neg h2] at hc
  exact one_ne_zero (by linear_combination hc : (1 : K) = 0)

/-! ## The twist -/

theorem isDiag_gmul {g h : K × K × K × K} (hg : IsDiag g) (hh : IsDiag h) : IsDiag (gmul g h) := by
  obtain ⟨g1, g2⟩ := hg; obtain ⟨h1, h2⟩ := hh
  simp [IsDiag, gmul, g1, g2, h1, h2]

theorem isDiag_gmul_anti {g h : K × K × K × K} (hg : IsAnti g) (hh : IsAnti h) :
    IsDiag (gmul g h) := by
  obtain ⟨g1, g2⟩ := hg; obtain ⟨h1, h2⟩ := hh
  simp [IsDiag, gmul, g1, g2, h1, h2]

theorem isAnti_gmul_anti_diag {g h : K × K × K × K} (hg : IsAnti g) (hh : IsDiag h) :
    IsAnti (gmul g h) := by
  obtain ⟨g1, g2⟩ := hg; obtain ⟨h1, h2⟩ := hh
  simp [IsAnti, gmul, g1, g2, h1, h2]

theorem gdet_twistMaps {σ : Fin 4 → K × K × K × K} (hdet : ∀ k, gdet (σ k) ≠ 0) (k : Fin 4) :
    gdet (twistMaps σ k) ≠ 0 := by
  have := hdet 0; have := hdet 1; have := hdet 2
  fin_cases k <;> simp [twistMaps, gdet_gmul] <;> simp_all [gdet]

theorem binom_odd_twist :
    symmDiff (𝒮 15) ({1, 2, 3, 7} : Finset (Fin 8)) = ∅ ∧
      symmDiff (𝒮 15)ᶜ ({1, 2, 3, 7} : Finset (Fin 8)) = univ := by decide

theorem binom_twist_perm :
    ∀ i ∈ agreeingIndices, i ≠ 15 → ∃ j ∈ agreeingIndices,
      𝒮 j = symmDiff (𝒮 i)ᶜ ({1, 2, 3, 7} : Finset (Fin 8)) ∧
        (𝒮 j)ᶜ = symmDiff (𝒮 i) ({1, 2, 3, 7} : Finset (Fin 8)) := by decide

theorem levelMap_exists (k : Fin 4) : ∃ a : Fin 8, levelMap a = k := by
  fin_cases k
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨4, rfl⟩, ⟨7, rfl⟩]

/-- **`LevSym` completeness and twists for the seven GA binomials.** -/
theorem levSymTwist_binomialPoly [IsAlgClosed K] [CharZero K] {i : Fin 35}
    (hi : i ∈ agreeingIndices) {κ : K} (hκ : κ ≠ 0) : LevSymTwist (binomialPoly i κ) := by
  classical
  intro σ hdet e he hsym
  have H : BinSym i κ e σ := fun x ↦ by
    have := congrArg (MvPolynomial.eval x) hsym
    rw [map_mul, eval_C, eval_cubePull_binomialPoly] at this
    rw [← (support_complement i).2.2]
    simpa [binomialPoly, levelLift, map_sub, map_mul, map_prod] using this
  have hda : ∀ k : Fin 4, IsDiag (σ k) ∨ IsAnti (σ k) := fun k ↦ by
    obtain ⟨a, rfl⟩ := levelMap_exists k
    exact diag_or_anti hi hκ H a (hdet _)
  have hnot : ∀ k : Fin 4, ¬ (IsDiag (σ k) ∧ IsAnti (σ k)) := fun k ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦
    hdet k (by simp [gdet, h1, h2, h3, h4])
  set I : Finset (Fin 8) := univ.filter fun a ↦ IsAnti (σ (levelMap a)) with hIdef
  have hDA : DAOn I (levelLift σ) := fun a ↦
    ⟨fun ha ↦ (mem_filter.mp ha).2, fun ha ↦
      (hda _).resolve_right fun h ↦ ha (mem_filter.mpr ⟨mem_univ a, h⟩)⟩
  have hT := fun {J : Finset (Fin 8)} (hJ : DAOn J (twistLift σ)) ↦
    cubePull_binomialPoly_da i κ hJ
  have hc : ∀ {J : Finset (Fin 8)} (hJ : DAOn J (twistLift σ)) (T : Finset (Fin 8)),
      (∏ k, daCoef T J (twistLift σ) k) ≠ 0 := fun hJ T ↦
    prod_ne_zero_iff.mpr fun k _ ↦ daCoef_ne_zero T hJ (fun v ↦ gdet_twistMaps hdet _) k
  rcases anti_empty_or_univ hDA hsym with hI | hI
  · -- every level map is a scaling
    have hd : ∀ k : Fin 4, IsDiag (σ k) := fun k ↦ by
      obtain ⟨a, rfl⟩ := levelMap_exists k
      refine (hda _).resolve_right fun h ↦ ?_
      have : a ∈ I := mem_filter.mpr ⟨mem_univ a, h⟩
      rw [hI] at this; exact absurd this (Finset.notMem_empty a)
    have hJ : DAOn ∅ (twistLift σ) := fun v ↦ ⟨fun h ↦ absurd h (Finset.notMem_empty v), fun _ ↦ by
      change IsDiag (twistMaps σ (levelMap v))
      generalize levelMap v = k
      fin_cases k
      · simp [IsDiag, twistMaps]
      · exact hd 0
      · exact isDiag_gmul (hd 1) (hd 0)
      · exact isDiag_gmul (hd 2) (isDiag_gmul (hd 1) (hd 0))⟩
    set c1 := ∏ k, daCoef (𝒮 i) ∅ (twistLift σ) k
    set c2 := ∏ k, daCoef (𝒮 i)ᶜ ∅ (twistLift σ) k
    have h1 : c1 ≠ 0 := hc hJ _
    have h2 : c2 ≠ 0 := hc hJ _
    have e0 : ∀ S : Finset (Fin 8), symmDiff S ∅ = S := fun S ↦ by
      rw [← Finset.bot_eq_empty, symmDiff_bot]
    have : cubePull (binomialPoly i κ) (twistLift σ) =
        C c1 * binomialPoly i (κ * c2 / c1) := by
      rw [hT hJ, e0, e0, binomialPoly, (support_complement i).2.2, mul_sub, ← mul_assoc,
        ← C_mul, mul_div_cancel₀ _ h1]
    rw [this]
    exact (twistOK_binomialPoly hi (div_ne_zero (mul_ne_zero hκ h2) h1)).C_mul
      (polyMA_binomialPoly _ _) h1
  · -- every level map is an inverted scaling: the twist inverts the odd levels
    have hn : ∀ k : Fin 4, IsAnti (σ k) := fun k ↦ by
      obtain ⟨a, rfl⟩ := levelMap_exists k
      have : a ∈ I := by rw [hI]; exact mem_univ a
      exact (mem_filter.mp this).2
    have hJ : DAOn {1, 2, 3, 7} (twistLift σ) := fun v ↦ by
      change (v ∈ ({1, 2, 3, 7} : Finset (Fin 8)) → IsAnti (twistMaps σ (levelMap v))) ∧
        (v ∉ ({1, 2, 3, 7} : Finset (Fin 8)) → IsDiag (twistMaps σ (levelMap v)))
      have t0 : IsDiag (twistMaps σ 0) := by simp [IsDiag, twistMaps]
      have t1 : IsAnti (twistMaps σ 1) := hn 0
      have t2 : IsDiag (twistMaps σ 2) := isDiag_gmul_anti (hn 1) (hn 0)
      have t3 : IsAnti (twistMaps σ 3) := isAnti_gmul_anti_diag (hn 2) t2
      fin_cases v <;> simp [levelMap, t0, t1, t2, t3]
    set c1 := ∏ k, daCoef (𝒮 i) {1, 2, 3, 7} (twistLift σ) k
    set c2 := ∏ k, daCoef (𝒮 i)ᶜ {1, 2, 3, 7} (twistLift σ) k
    have h1 : c1 ≠ 0 := hc hJ _
    have h2 : c2 ≠ 0 := hc hJ _
    have hm : -(κ * c2) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hκ h2)
    have hq : c1 / (κ * c2) ≠ 0 := div_ne_zero h1 (mul_ne_zero hκ h2)
    have hk : -(κ * c2) * (c1 / (κ * c2)) = -c1 := by field_simp
    by_cases h15 : i = 15
    · subst h15
      obtain ⟨b1, b2⟩ := binom_odd_twist
      have : cubePull (binomialPoly 15 κ) (twistLift σ) =
          C (-(κ * c2)) * prodPoly (c1 / (κ * c2)) := by
        rw [hT hJ, b1, b2, prodPoly, mul_sub, ← C_mul, hk, prod_empty, mul_one, map_neg,
          map_neg]
        ring
      rw [this]
      exact (twistOK_prodPoly hq).C_mul (O2ProdMerge.polyMA_prodPoly _) hm
    · obtain ⟨j, hj, s1, s2⟩ := binom_twist_perm i hi h15
      have : cubePull (binomialPoly i κ) (twistLift σ) =
          C (-(κ * c2)) * binomialPoly j (c1 / (κ * c2)) := by
        rw [hT hJ, ← s1, ← s2, binomialPoly, (support_complement j).2.2, mul_sub, ← mul_assoc,
          ← C_mul, hk, map_neg, map_neg]
        ring
      rw [this]
      exact (twistOK_binomialPoly hj hq).C_mul (polyMA_binomialPoly _ _) hm

end

end IntegrableSystems.CubeType.O2Thm12LevSym
