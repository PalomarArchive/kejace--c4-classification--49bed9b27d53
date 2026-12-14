module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16LA
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16LB

/-!
# S1.6, case (L): the nine equations at a point (O2F-81, lane L50)

Jet tower `docs/conjectures/o2-jet-tower.md` §57, proof of Theorem 57.1 (L), at one level point, for a
lower rule `λ·(X₇ − ε₀X₀ − ε₁X_{v+1} − ε₂X_{s+4})` and an upper rule of the same support (`c′ = c(a′)`)
with all six pair equations (`PairConsAll`).

* `PZ l S`: the zero pattern of `lam6 l` is `S` (pointwise form of `ZLoEq`, `ZUpEq`);
  `PSig13`, `PSig46`: the pointwise classes of (σ1), (σ3) and (σ4), (σ6).
* **`pointV`** (`c_v ≠ 0`): outside the pointwise classes `ε′₀ = ε′₁ = 0` (the regular upper faces by
  `sing_v1`, `sing_v2`, `sing_v3`, then Lemma 56.2).
* **`pointS`** (`c_v = 0`, `c_s ≠ 0`): outside the pointwise classes `ε′₀ = 0` (faces 1, 2 regular by
  `sing_s4`, `sing_s5`, `sing_s6`, then Lemma 56.2).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open Function MvPolynomial O2PairTable O2PairTower O2Thm12Pair
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

/-- The zero pattern of `lam6 l` (on the indices `1, …, 6`) is `S`. -/
def PZ (l : Fin 4 → K) (S : Finset (Fin 8)) : Prop :=
  ∀ k : Fin 6, lam6 l k = 0 ↔ (![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 8) k ∈ S

/-- The pointwise classes of (σ1), (σ3). -/
def PSig13 (l l' : Fin 4 → K) : Prop :=
  (PZ l' {1, 2, 3, 6} ∧ (PZ l {1} ∨ PZ l {1, 6})) ∨ (PZ l' {1, 2, 3, 4} ∧ (PZ l {3} ∨ PZ l {3, 4}))

/-- The pointwise classes of (σ4), (σ6). -/
def PSig46 (l l' : Fin 4 → K) : Prop :=
  (PZ l' {3, 4} ∧ (PZ l {4} ∨ PZ l {3, 4})) ∨ (PZ l' {1, 6} ∧ (PZ l {6} ∨ PZ l {1, 6}))

/-- A face is regular if `D_i` is nonzero at a unit vector. -/
private theorem s16lc_reg [Infinite K] {l l' : Fin 4 → K} {e0 e0' : K} {c c' : Fin 6 → K}
    (hl : l ≠ 0) (hc : ∀ k, c k * lam6 l k = 0) (hc' : ∀ k, c' k * lam6 l' k = 0) (i : Fin 4)
    (h : ¬ ∀ k, upDv l' e0 c i (Pi.single k 1) = 0) :
    upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) i ≠ 0 := by
  push Not at h
  obtain ⟨k, hk⟩ := h
  exact upperAV2_ne_zero_of_upDv hl hc hc' i _ hk

/-! ## The escapes: a singular face puts the pair in a pointwise class -/

section Esc

variable {l l' : Fin 4 → K}

private theorem s16lc_m2 (hm : l' ≠ 0) (h0 : l' 0 = 0) (h1 : l' 1 = 0) (h3 : l' 3 = -l' 2) :
    l' 2 ≠ 0 := by
  intro h; apply hm; funext k; fin_cases k <;> simp [h0, h1, h, h3]

private theorem s16lc_m3 (hm : l' ≠ 0) (h0 : l' 0 = 0) (h1 : l' 1 = 0) (h2 : l' 2 = 0) :
    l' 3 ≠ 0 := by
  intro h; apply hm; funext k; fin_cases k <;> simp [h0, h1, h, h2]

/-- Escape of `sing_v1` (support `{1, s}`). -/
theorem escV1 (hm : l' ≠ 0) (hsub : ∀ k, lam6 l k = 0 → lam6 l' k = 0) (hl0 : lam6 l 0 = 0)
    (hl1 : lam6 l 1 ≠ 0) {γ : K} (hγ : γ ≠ 0 → lam6 l 5 = 0)
    (h6 : l' 2 + l' 3 = 0) (h3 : -l' 0 - l' 1 = l' 2 * γ) : PSig13 l l' ∨ PSig46 l l' := by
  have h0 : l' 0 = 0 := by simpa [lam6] using hsub 0 hl0
  have e3 : l' 3 = -l' 2 := by linear_combination h6
  have hl3 : lam6 l 3 ≠ 0 := fun h ↦ by
    have := hsub 3 h; simp [lam6] at this
    by_cases hg : γ = 0
    · exact s16lc_m2 hm h0 (by rw [hg] at h3; linear_combination -h3 - h0) e3 this
    · have h1 : l' 1 = 0 := by rw [this] at h3; linear_combination -h3 - h0
      exact s16lc_m2 hm h0 h1 e3 this
  have hl4 : lam6 l 4 ≠ 0 := fun h ↦ hl3 (by
    have := hsub 4 h; simp [lam6] at this
    exfalso
    have h2 : l' 2 = 0 := by linear_combination e3 - this
    have h1 : l' 1 = 0 := by rw [h2] at h3; linear_combination -h3 - h0
    exact s16lc_m2 hm h0 h1 e3 h2)
  simp only [lam6, Matrix.cons_val, Fin.isValue] at hl0 hl1 hl3 hl4 hγ
  by_cases hg : γ = 0
  · have h1 : l' 1 = 0 := by rw [hg] at h3; linear_combination -h3 - h0
    have h2 := s16lc_m2 hm h0 h1 e3
    left; left
    refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k <;> simp [lam6, h0, h1, h2, e3]
    · by_cases h5 : -l 2 - l 3 = 0
      · right; intro k; fin_cases k <;> simp [lam6, hl0, hl1, hl3, hl4, h5]
      · left; intro k; fin_cases k <;> simp [lam6, hl0, hl1, hl3, hl4, h5]
  · have h5 := hγ hg
    have h2 : l' 2 ≠ 0 := fun h2 ↦ s16lc_m2 hm h0 (by rw [h2] at h3; linear_combination -h3 - h0) e3 h2
    have h1 : l' 1 ≠ 0 := fun h1 ↦ by
      rw [h0, h1] at h3; exact mul_ne_zero h2 hg (by linear_combination -h3)
    right; right
    refine ⟨fun k ↦ ?_, Or.inr fun k ↦ ?_⟩
    · fin_cases k <;> simp [lam6, h0, h1, h2, e3]
    · fin_cases k <;> simp [lam6, hl0, hl1, hl3, hl4, h5]

/-- Escape of `sing_v3` (support `{3, s}`). -/
theorem escV3 (hm : l' ≠ 0) (hsub : ∀ k, lam6 l k = 0 → lam6 l' k = 0) (hl2 : lam6 l 2 = 0)
    (hl0 : lam6 l 0 ≠ 0) {γ : K} (hγ : γ ≠ 0 → lam6 l 3 = 0)
    (h4 : l' 2 = 0) (h1 : l' 0 = (-l' 2 - l' 3) * γ) : PSig13 l l' ∨ PSig46 l l' := by
  have h3 : -l' 0 - l' 1 = 0 := by simpa [lam6] using hsub 2 hl2
  rw [h4] at h1
  have hm3 : l' 3 ≠ 0 := fun h ↦ s16lc_m3 hm (by rw [h1, h]; ring)
    (by rw [h] at h1; linear_combination -h3 - h1) h4 h
  have hl4 : lam6 l 4 ≠ 0 := fun h ↦ hm3 (by simpa [lam6] using hsub 4 h)
  have hl5 : lam6 l 5 ≠ 0 := fun h ↦ hm3 (by have := hsub 5 h; simp [lam6, h4] at this; exact this)
  simp only [lam6, Matrix.cons_val, Fin.isValue] at hl0 hl2 hl4 hl5 hγ
  by_cases hg : γ = 0
  · have e0 : l' 0 = 0 := by rw [h1, hg, mul_zero]
    have e1 : l' 1 = 0 := by linear_combination -h3 - e0
    left; right
    refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k <;> simp [lam6, e0, e1, h4, hm3]
    · by_cases h5 : l 2 = 0
      · right; intro k; fin_cases k <;> simp [lam6, hl0, hl2, hl4, h5]; grind
      · left; intro k; fin_cases k <;> simp [lam6, hl0, hl2, hl4, hl5, h5]; grind
  · have h5 := hγ hg
    have e0 : l' 0 ≠ 0 := by rw [h1]; exact mul_ne_zero (by simpa using hm3) hg
    have e1 : l' 1 ≠ 0 := fun h ↦ e0 (by linear_combination -h3 - h)
    right; left
    refine ⟨fun k ↦ ?_, Or.inr fun k ↦ ?_⟩
    · fin_cases k <;> simp [lam6, e0, e1, h4, hm3, h3]
    · fin_cases k <;> simp [lam6, hl0, hl2, hl4, h5]; grind

/-- Escape of `sing_s4` (support `{4}`). -/
theorem escS4 (hm : l' ≠ 0) (hsub : ∀ k, lam6 l k = 0 → lam6 l' k = 0) (hl3 : lam6 l 3 = 0)
    (hl4 : lam6 l 4 ≠ 0) {γ : K} (hg : γ ≠ 0)
    (h3 : -l' 0 - l' 1 = 0) (h1 : l' 0 = (-l' 2 - l' 3) * γ) : PSig46 l l' := by
  have h4 : l' 2 = 0 := by simpa [lam6] using hsub 3 hl3
  rw [h4] at h1
  have hm3 : l' 3 ≠ 0 := fun h ↦ s16lc_m3 hm (by rw [h1, h]; ring)
    (by rw [h] at h1; linear_combination -h3 - h1) h4 h
  have e0 : l' 0 ≠ 0 := by rw [h1]; exact mul_ne_zero (by simpa using hm3) hg
  have e1 : l' 1 ≠ 0 := fun h ↦ e0 (by linear_combination -h3 - h)
  have hl0 : lam6 l 0 ≠ 0 := fun h ↦ e0 (by simpa [lam6] using hsub 0 h)
  have hl1 : lam6 l 1 ≠ 0 := fun h ↦ e1 (by simpa [lam6] using hsub 1 h)
  simp only [lam6, Matrix.cons_val, Fin.isValue] at hl0 hl1 hl3 hl4
  left
  refine ⟨fun k ↦ ?_, ?_⟩
  · fin_cases k <;> simp [lam6, e0, e1, h4, hm3, h3]
  · by_cases h5 : -l 0 - l 1 = 0
    · right; intro k; fin_cases k <;> simp [lam6, hl0, hl1, hl3, hl4, h5]
    · left; intro k; fin_cases k <;> simp [lam6, hl0, hl1, hl3, hl4, h5]

/-- Escape of `sing_s6` (support `{6}`). -/
theorem escS6 (hm : l' ≠ 0) (hsub : ∀ k, lam6 l k = 0 → lam6 l' k = 0) (hl5 : lam6 l 5 = 0)
    (hl3 : lam6 l 3 ≠ 0) (hl4 : lam6 l 4 ≠ 0) {γ : K} (hg : γ ≠ 0)
    (h0 : l' 0 = 0) (h3 : -l' 0 - l' 1 = l' 2 * γ) : PSig46 l l' := by
  have h6 : -l' 2 - l' 3 = 0 := by simpa [lam6] using hsub 5 hl5
  have e3 : l' 3 = -l' 2 := by linear_combination -h6
  have h2 : l' 2 ≠ 0 := fun h2 ↦ s16lc_m2 hm h0 (by rw [h2] at h3; linear_combination -h3 - h0) e3 h2
  have h1 : l' 1 ≠ 0 := fun h1 ↦ by
    rw [h0, h1] at h3; exact mul_ne_zero h2 hg (by linear_combination -h3)
  have hl1 : lam6 l 1 ≠ 0 := fun h ↦ h1 (by simpa [lam6] using hsub 1 h)
  have hl2 : lam6 l 2 ≠ 0 := fun h ↦ h1 (by have := hsub 2 h; simp [lam6, h0] at this; exact this)
  simp only [lam6, Matrix.cons_val, Fin.isValue] at hl1 hl2 hl3 hl4 hl5
  right
  refine ⟨fun k ↦ ?_, ?_⟩
  · fin_cases k <;> simp [lam6, h0, h1, h2, e3]
  · by_cases h5 : l 0 = 0
    · right; intro k; fin_cases k <;> simp [lam6, hl1, hl3, hl4, hl5, h5]
    · left; intro k; fin_cases k <;> simp [lam6, hl1, hl2, hl3, hl4, hl5, h5]

end Esc

/-! ## The nine equations at a point -/

section Point

variable [Infinite K] {l l' : Fin 4 → K} {e0 e1 e2 e0' e1' e2' : K}

/-- **Theorem 57.1 (L), `c_v ≢ 0`, at a point**: outside the pointwise classes of (σ1), (σ3), (σ4),
(σ6), two adjacent upper faces are regular and the nine equations give `ε′₀ = ε′₁ = 0`. -/
theorem pointV (v s : Fin 3) (hl : l ≠ 0) (hm : l' ≠ 0)
    (hlv : ∀ k : Fin 3, k ≠ v → lam6 l (Fin.castLE (by norm_num) k) ≠ 0)
    (hc : ∀ k, cvec v s e1 e2 k * lam6 l k = 0) (hc' : ∀ k, cvec v s e1' e2' k * lam6 l' k = 0)
    (hsub : ∀ k, lam6 l k = 0 → lam6 l' k = 0) (he1 : e1 ≠ 0) (h13 : ¬ PSig13 l l')
    (h46 : ¬ PSig46 l l')
    (hX : PairConsAll (linRule l e0 (cvec v s e1 e2)) (linRule l' e0' (cvec v s e1' e2'))) :
    e0' = 0 ∧ e1' = 0 := by
  obtain ⟨L01, L12, L23⟩ := lemma56_2 l l' e0 e0' _ _ hl hc hc' hX
  have esc : ¬ (PSig13 l l' ∨ PSig46 l l') := fun h ↦ h.elim h13 h46
  have hlv0 := hlv 0; have hlv1 := hlv 1; have hlv2 := hlv 2
  have hc5 := hc 5; have hc3 := hc 3
  fin_cases v
  · have hl0 : lam6 l 0 = 0 := by
      have := hc 0; simp [cvec] at this; exact this.resolve_left he1
    have h0' : l' 0 = 0 := by simpa [lam6] using hsub 0 hl0
    have reg : ∀ i : Fin 4, (i = 2 ∨ i = 3) →
        upperAV2 (tab (linRule l e0 (cvec 0 s e1 e2))) (tab (linRule l' e0' (cvec 0 s e1' e2'))) i ≠ 0 :=
      fun i hi ↦ s16lc_reg hl hc hc' i fun hs ↦ esc (by
        obtain ⟨h6, h3⟩ := sing_v1 (by simpa [cvec] using he1) (by simp [cvec]) (by simp [cvec]) h0'
          hi hs
        exact escV1 hm hsub hl0 (hlv1 (by decide)) (γ := cvec 0 s e1 e2 5)
          (fun hg ↦ (mul_eq_zero.mp hc5).resolve_left hg) h6 h3)
    obtain ⟨a, b, d⟩ := L23 (reg 2 (Or.inl rfl)) (reg 3 (Or.inr rfl))
    fin_cases s <;> simp [cvec] at a b d ⊢ <;> exact ⟨a, b⟩
  · have hl1 : lam6 l 1 = 0 := by
      have := hc 1; simp [cvec] at this; exact this.resolve_left he1
    have h1' : l' 1 = 0 := by simpa [lam6] using hsub 1 hl1
    by_cases h01 : (¬ ∀ k, upDv l' e0 (cvec 1 s e1 e2) 0 (Pi.single k 1) = 0) ∧
        (¬ ∀ k, upDv l' e0 (cvec 1 s e1 e2) 1 (Pi.single k 1) = 0)
    · obtain ⟨a, b, d⟩ := L01 (s16lc_reg hl hc hc' 0 h01.1) (s16lc_reg hl hc hc' 1 h01.2)
      fin_cases s <;> simp [cvec] at a b d ⊢ <;> exact ⟨a, b⟩
    · have hsg : ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧ ∀ k, upDv l' e0 (cvec 1 s e1 e2) i (Pi.single k 1) = 0 := by
        by_cases h0 : ∀ k, upDv l' e0 (cvec 1 s e1 e2) 0 (Pi.single k 1) = 0
        · exact ⟨0, Or.inl rfl, h0⟩
        · exact ⟨1, Or.inr rfl, not_not.mp fun h1 ↦ h01 ⟨h0, h1⟩⟩
      obtain ⟨i, hi, hs⟩ := hsg
      have reg : ∀ j : Fin 4, (j = 2 ∨ j = 3) →
          upperAV2 (tab (linRule l e0 (cvec 1 s e1 e2))) (tab (linRule l' e0' (cvec 1 s e1' e2'))) j ≠
            0 :=
        fun j hj ↦ s16lc_reg hl hc hc' j fun ht ↦
          sing_v2 (by simpa [cvec] using he1) (by simp [cvec]) (by simp [cvec]) h1' hm hi hj hs ht
      obtain ⟨a, b, d⟩ := L23 (reg 2 (Or.inl rfl)) (reg 3 (Or.inr rfl))
      fin_cases s <;> simp [cvec] at a b d ⊢ <;> exact ⟨a, d⟩
  · have hl2 : lam6 l 2 = 0 := by
      have := hc 2; simp [cvec] at this; exact this.resolve_left he1
    have h2' : -l' 0 - l' 1 = 0 := by simpa [lam6] using hsub 2 hl2
    have reg : ∀ i : Fin 4, (i = 0 ∨ i = 1) →
        upperAV2 (tab (linRule l e0 (cvec 2 s e1 e2))) (tab (linRule l' e0' (cvec 2 s e1' e2'))) i ≠ 0 :=
      fun i hi ↦ s16lc_reg hl hc hc' i fun hs ↦ esc (by
        obtain ⟨h4, h1⟩ := sing_v3 (by simpa [cvec] using he1) h2'
          hi hs
        exact escV3 hm hsub hl2 (hlv0 (by decide)) (γ := cvec 2 s e1 e2 3)
          (fun hg ↦ (mul_eq_zero.mp hc3).resolve_left hg) h4 h1)
    obtain ⟨a, b, d⟩ := L01 (reg 0 (Or.inl rfl)) (reg 1 (Or.inr rfl))
    fin_cases s <;> simp [cvec] at a b d ⊢ <;> exact ⟨a, d⟩

/-- **Theorem 57.1 (L), `c_v ≡ 0`, `c_s ≢ 0`, at a point**: outside the pointwise classes of (σ4),
(σ6), the upper faces 1 and 2 are regular and `ε′₀ = 0`. -/
theorem pointS (v s : Fin 3) (hl : l ≠ 0) (hm : l' ≠ 0)
    (hls : ∀ k : Fin 3, k ≠ s → lam6 l (Fin.natAdd 3 k) ≠ 0)
    (hc : ∀ k, cvec v s 0 e2 k * lam6 l k = 0) (hc' : ∀ k, cvec v s e1' e2' k * lam6 l' k = 0)
    (hsub : ∀ k, lam6 l k = 0 → lam6 l' k = 0) (he2 : e2 ≠ 0) (h46 : ¬ PSig46 l l')
    (hX : PairConsAll (linRule l e0 (cvec v s 0 e2)) (linRule l' e0' (cvec v s e1' e2'))) :
    e0' = 0 := by
  obtain ⟨-, L12, -⟩ := lemma56_2 l l' e0 e0' _ _ hl hc hc' hX
  have hls0 := hls 0; have hls1 := hls 1; have hls2 := hls 2
  have hc3 := hc 3; have hc4 := hc 4; have hc5 := hc 5
  have reg : ∀ i : Fin 4, (i = 1 ∨ i = 2) →
      upperAV2 (tab (linRule l e0 (cvec v s 0 e2))) (tab (linRule l' e0' (cvec v s e1' e2'))) i ≠ 0 := by
    intro i hi
    refine s16lc_reg hl hc hc' i fun hs ↦ ?_
    fin_cases s
    · have hl3 : lam6 l 3 = 0 := by simp [cvec] at hc3; exact hc3.resolve_left he2
      have h4 : l' 2 = 0 := by simpa [lam6] using hsub 3 hl3
      obtain ⟨h3, h1⟩ := sing_s4 h4 hi hs
      exact h46 (escS4 hm hsub hl3 (hls1 (by decide)) (γ := cvec v 0 0 e2 3)
        (by simpa [cvec] using he2) h3 h1)
    · have hl4 : lam6 l 4 = 0 := by simp [cvec] at hc4; exact hc4.resolve_left he2
      have h5 : l' 3 = 0 := by simpa [lam6] using hsub 4 hl4
      exact sing_s5 (by simp [cvec])
        (by simpa [cvec] using he2) (by simp [cvec]) h5 hm hi hs
    · have hl5 : lam6 l 5 = 0 := by simp [cvec] at hc5; exact hc5.resolve_left he2
      have h6 : l' 2 + l' 3 = 0 := by
        have := hsub 5 hl5; simp [lam6] at this; linear_combination -this
      obtain ⟨h0, h3⟩ := sing_s6 (by simp [cvec]) (by simp [cvec]) h6 hi hs
      exact h46 (escS6 hm hsub hl5 (hls0 (by decide)) (hls1 (by decide)) (γ := cvec v 2 0 e2 5)
        (by simpa [cvec] using he2) h0 h3)
  obtain ⟨a, -, -⟩ := L12 (reg 1 (Or.inl rfl)) (reg 2 (Or.inr rfl))
  fin_cases v <;> simpa [cvec] using a

end Point

end

end IntegrableSystems.CubeType.O2ConjS1
