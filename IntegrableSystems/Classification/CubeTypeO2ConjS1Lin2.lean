module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lin

/-!
# S1 sub-case (B): linear lower rules, Lemmas 56.1 and 56.4 (O2F-80)

Jet tower `docs/conjectures/o2-jet-tower.md` §56.

* `lemma56_4`: a polynomial in `X₀, X₁, X₂` (degree `≤ 1, ≤ 1, ≤ 2`) in the square of the ideal of
  the diagonal is `c·(X₀ − X₂)(X₁ − X₂)`, and none is in the cube unless zero.
* `lemma56_1`: the pointwise form of Lemma 56.1.

Not claimed: the other statements of §56.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2LevelIdeal

noncomputable section

variable {K : Type*} [Field K]

local notation "R3" => MvPolynomial (Fin 3) K

/-- Restriction to the diagonal `X₀ = X₁ = X₂`. -/
def diagEval : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K := aeval fun _ ↦ X 2

theorem diagEval_eq_zero_of_mem {x : R3}
    (hx : x ∈ (Ideal.span {X 0 - X 2, X 1 - X 2} : Ideal R3)) : diagEval x = 0 := by
  have : (Ideal.span {X 0 - X 2, X 1 - X 2} : Ideal R3) ≤ RingHom.ker (diagEval (K := K)).toRingHom := by
    rw [Ideal.span_le]
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl <;> simp [diagEval]
  exact this hx

theorem free_diag {g : R3} (h0 : (0 : Fin 3) ∉ g.vars) (h1 : (1 : Fin 3) ∉ g.vars) :
    diagEval g = g :=
  aeval_eq_self fun m hm ↦ by
    fin_cases m
    · exact absurd hm h0
    · exact absurd hm h1
    · rfl

theorem decomp2 {f : R3} (h0 : f.degreeOf 0 ≤ 1) (h1 : f.degreeOf 1 ≤ 1) :
    ∃ g11 g10 g01 g00 : R3, (0 : Fin 3) ∉ g11.vars ∧ (1 : Fin 3) ∉ g11.vars ∧
      (0 : Fin 3) ∉ g10.vars ∧ (1 : Fin 3) ∉ g10.vars ∧ (0 : Fin 3) ∉ g01.vars ∧
      (1 : Fin 3) ∉ g01.vars ∧ (0 : Fin 3) ∉ g00.vars ∧ (1 : Fin 3) ∉ g00.vars ∧
      f = X 0 * X 1 * g11 + X 0 * g10 + X 1 * g01 + g00 := by
  have a0 := aff_of_degreeOf_le h0
  have a1 := aff_of_degreeOf_le h1
  obtain ⟨hf, hA⟩ := a0.eq
  have hB : (0 : Fin 3) ∉ (zs 0 f).vars := notMem_vars_zs_self 0 f
  have aA : Aff 1 (pderiv 0 f) := aff_pderiv 0 a1
  have aB : Aff 1 (zs 0 f) := aff_zs (by decide) a1
  obtain ⟨hfA, hA1⟩ := aA.eq
  obtain ⟨hfB, hB1⟩ := aB.eq
  refine ⟨pderiv 1 (pderiv 0 f), zs 1 (pderiv 0 f), pderiv 1 (zs 0 f), zs 1 (zs 0 f),
    notMem_vars_pderiv 1 hA, hA1, notMem_vars_zs hA, notMem_vars_zs_self 1 _,
    notMem_vars_pderiv 1 hB, hB1, notMem_vars_zs hB, notMem_vars_zs_self 1 _, ?_⟩
  conv_lhs => rw [hf, hfA, hfB]
  ring

theorem degreeOf_two_sub (i : Fin 3) (hi : i ≠ 2) : (X i - X 2 : R3).degreeOf 2 = 1 := by
  apply le_antisymm
  · exact (degreeOf_le_totalDegree _ _).trans (by
      refine (totalDegree_sub _ _).trans ?_
      simp)
  · have hc : (X i - X 2 : R3).coeff (Finsupp.single 2 1) = -1 := by
      rw [coeff_sub, coeff_X', coeff_X']
      simp [Finsupp.single_left_inj, hi]
    have hm : Finsupp.single (2 : Fin 3) 1 ∈ (X i - X 2 : R3).support := by
      rw [mem_support_iff, hc]; simp
    simpa using monomial_le_degreeOf 2 hm

theorem lemma56_4 : Lemma56_4 (K := K) := by
  intro f h0 h1 h2 hI
  obtain ⟨g11, g10, g01, g00, a1, a2, b1, b2, c1, c2, d1, d2, hf⟩ := decomp2 h0 h1
  have dI : ∀ x ∈ (Ideal.span {X 0 - X 2, X 1 - X 2} : Ideal R3) ^ 2,
      ∀ k : Fin 3, pderiv k x ∈ (Ideal.span {X 0 - X 2, X 1 - X 2} : Ideal R3) :=
    fun x hx k ↦ by simpa using pderiv_mem_pow k 1 x hx
  have E1 := diagEval_eq_zero_of_mem (dI f hI 0)
  have E2 := diagEval_eq_zero_of_mem (dI f hI 1)
  have E0 := diagEval_eq_zero_of_mem (Ideal.pow_le_self (by norm_num) hI)
  have p0 : pderiv 0 f = X 1 * g11 + g10 := by
    rw [hf]
    simp [pderiv_mul, pderiv_eq_zero_of_notMem_vars a1, pderiv_eq_zero_of_notMem_vars b1,
      pderiv_eq_zero_of_notMem_vars c1, pderiv_eq_zero_of_notMem_vars d1, pderiv_X]
    ring
  have p1 : pderiv 1 f = X 0 * g11 + g01 := by
    rw [hf]
    simp [pderiv_mul, pderiv_eq_zero_of_notMem_vars a2, pderiv_eq_zero_of_notMem_vars b2,
      pderiv_eq_zero_of_notMem_vars c2, pderiv_eq_zero_of_notMem_vars d2, pderiv_X]
    ring
  rw [p0] at E1
  rw [p1] at E2
  rw [hf] at E0
  simp only [map_add, map_mul, free_diag a1 a2, free_diag b1 b2, free_diag c1 c2,
    free_diag d1 d2] at E0 E1 E2
  have dx0 : diagEval (X 0 : R3) = X 2 := by simp [diagEval]
  have dx1 : diagEval (X 1 : R3) = X 2 := by simp [diagEval]
  simp only [dx0, dx1] at E0 E1 E2
  have hmain : f = g11 * ((X 0 - X 2) * (X 1 - X 2)) := by
    linear_combination hf + (X 0 - X 2) * E1 + (X 1 - X 2) * E2 + E0
  -- `g11` is a constant
  have hcst : ∃ c : K, g11 = C c := by
    by_cases hg : g11 = 0
    · exact ⟨0, by simp [hg]⟩
    · have hxne : ∀ i : Fin 3, i ≠ 2 → (X i - X 2 : R3) ≠ 0 := fun i hi h ↦ by
        have := degreeOf_two_sub (K := K) i hi
        rw [h, MvPolynomial.degreeOf_zero] at this; omega
      have hh : ((X 0 - X 2) * (X 1 - X 2) : R3) ≠ 0 :=
        mul_ne_zero (hxne 0 (by decide)) (hxne 1 (by decide))
      have hdeg := degreeOf_mul_eq (n := 2) hg hh
      rw [← hmain, degreeOf_mul_eq (hxne 0 (by decide)) (hxne 1 (by decide)),
        degreeOf_two_sub (K := K) 0 (by decide), degreeOf_two_sub (K := K) 1 (by decide)] at hdeg
      have g2 : g11.degreeOf 2 = 0 := by omega
      have g0 : g11.degreeOf 0 = 0 := degreeOf_eq_zero_of_notMem a1
      have g1 : g11.degreeOf 1 = 0 := degreeOf_eq_zero_of_notMem a2
      refine ⟨g11.coeff 0, ?_⟩
      ext m
      rw [coeff_C]
      by_cases hm : 0 = m
      · rw [if_pos hm, ← hm]
      · rw [if_neg hm]
        by_contra hne
        have hs : m ∈ g11.support := mem_support_iff.mpr hne
        apply hm
        ext i
        have := monomial_le_degreeOf i hs
        fin_cases i <;> simp_all
  obtain ⟨c, hc⟩ := hcst
  refine ⟨⟨c, by rw [hmain, hc]⟩, fun h3 ↦ ?_⟩
  have e1 : pderiv 0 (pderiv 1 f) ∈ (Ideal.span {X 0 - X 2, X 1 - X 2} : Ideal R3) := by
    simpa using pderiv_mem_pow 0 1 _ (pderiv_mem_pow 1 2 f h3)
  have h4 := diagEval_eq_zero_of_mem e1
  have e2 : pderiv 0 (pderiv 1 (C c * ((X 0 - X 2) * (X 1 - X 2)) : R3)) = C c := by
    simp [pderiv_mul, pderiv_X]
  rw [hmain, hc, e2] at h4
  have hc0 : c = 0 := by
    rw [show diagEval (C c : R3) = C c by simp [diagEval]] at h4
    exact C_eq_zero.mp h4
  rw [hmain, hc, hc0]; simp

/-! ## Lemma 56.1 -/

theorem eq_zero_or_single_of_degree_le_one {m : Fin 8 →₀ ℕ} (h : ∑ i ∈ m.support, m i ≤ 1) :
    m = 0 ∨ ∃ v, m = Finsupp.single v 1 := by
  by_cases hm : m = 0
  · exact Or.inl hm
  right
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hm
  have hv1 : 1 ≤ m v := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
  have hsum := Finset.add_sum_erase m.support (fun i ↦ m i) hv
  have hrest : ∑ i ∈ m.support.erase v, m i = 0 := by omega
  refine ⟨v, ?_⟩
  ext i
  by_cases hi : i = v
  · subst hi; simp; omega
  · have : m i = 0 := by
      by_contra hne
      have hmem : i ∈ m.support.erase v := Finset.mem_erase.mpr ⟨hi, Finsupp.mem_support_iff.mpr hne⟩
      have := Finset.single_le_sum (f := fun i ↦ m i) (fun _ _ ↦ Nat.zero_le _) hmem
      omega
    simp [this, Finsupp.single_apply, Ne.symm hi]

theorem affine_of_totalDegree_le_one {q : MvPolynomial (Fin 8) K} (h : q.totalDegree ≤ 1) :
    q = C (q.coeff 0) + ∑ v, C (q.coeff (Finsupp.single v 1)) * X v := by
  ext m
  rw [MvPolynomial.coeff_add, coeff_C, coeff_sum]
  simp only [coeff_C_mul, coeff_X']
  by_cases hm : ∑ i ∈ m.support, m i ≤ 1
  · rcases eq_zero_or_single_of_degree_le_one hm with rfl | ⟨w, rfl⟩
    · simp [Finsupp.single_eq_zero]
    · rw [Finset.sum_eq_single w]
      · simp only [Finsupp.single_eq_same, if_true, mul_one]
        rw [if_neg, zero_add]
        intro h0; have := DFunLike.congr_fun h0 w; simp at this
      · intro b _ hb; simp [Finsupp.single_left_inj, hb]
      · simp
  · have h0 : q.coeff m = 0 := coeff_eq_zero_of_totalDegree_lt (by omega)
    rw [h0]
    have e1 : (0 : Fin 8 →₀ ℕ) ≠ m := by
      rintro rfl; simp at hm
    rw [if_neg e1, zero_add]
    refine (Finset.sum_eq_zero fun b _ ↦ ?_).symm
    rw [if_neg]; · simp
    rintro rfl
    apply hm; simp

section L561

theorem lamLin_ne_zero {l : Fin 4 → K} (hl : l ≠ 0) : lamLin l ≠ 0 := by
  intro h
  apply hl
  have h1 := congrArg (pderiv (1 : Fin 8)) h
  have h2 := congrArg (pderiv (2 : Fin 8)) h
  have h4 := congrArg (pderiv (4 : Fin 8)) h
  have h5 := congrArg (pderiv (5 : Fin 8)) h
  simp [lamLin, pderiv_X, pderiv_mul, Pi.single_apply] at h1 h2 h4 h5
  funext i
  fin_cases i <;> simpa using ‹_›

theorem isHomogeneous_sub_X (i j : Fin 8) : (X i - X j : MvPolynomial (Fin 8) K).IsHomogeneous 1 :=
  (isHomogeneous_X K i).sub (isHomogeneous_X K j)

theorem isHomogeneous_lamLin (l : Fin 4 → K) : (lamLin l).IsHomogeneous 1 := by
  have h : ∀ (c : K) (i j : Fin 8), (C c * (X i - X j) : MvPolynomial (Fin 8) K).IsHomogeneous 1 :=
    fun c i j ↦ by simpa using (isHomogeneous_C (Fin 8) c).mul (isHomogeneous_sub_X (K := K) i j)
  exact (((h _ _ _).add (h _ _ _)).add (h _ _ _)).add (h _ _ _)

theorem isHomogeneous_Z (e : Fin 3 → K) :
    (X 7 - C (e 0) * X 0 - C (e 1) * X 3 - C (e 2) * X 6 : MvPolynomial (Fin 8) K).IsHomogeneous 1 := by
  have h : ∀ (c : K) (i : Fin 8), (C c * X i : MvPolynomial (Fin 8) K).IsHomogeneous 1 :=
    fun c i ↦ by simpa using (isHomogeneous_C (Fin 8) c).mul (isHomogeneous_X K i)
  exact (((isHomogeneous_X K 7).sub (h _ _)).sub (h _ _)).sub (h _ _)

theorem isHomogeneous_bRule (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) :
    (bRule l e κ).IsHomogeneous 2 := by
  have hZ := isHomogeneous_Z e
  have h2 : ∀ (c : K) (i j k m : Fin 8),
      (C c * (X i - X j) * (X k - X m) : MvPolynomial (Fin 8) K).IsHomogeneous 2 := fun c i j k m ↦ by
    simpa using ((isHomogeneous_C (Fin 8) c).mul (isHomogeneous_sub_X (K := K) i j)).mul
      (isHomogeneous_sub_X (K := K) k m)
  have hm : ((X 7 - C (e 0) * X 0 - C (e 1) * X 3 - C (e 2) * X 6) * lamLin l :
      MvPolynomial (Fin 8) K).IsHomogeneous 2 := by simpa using hZ.mul (isHomogeneous_lamLin l)
  have h3 := (((((hm.sub (h2 (e 1 * (l 0 + l 1)) 1 3 2 3)).sub (h2 (e 2 * (l 2 + l 3)) 4 6 5 6)).add
    (h2 (κ 0 0) 1 3 4 6)).add (h2 (κ 0 1) 1 3 5 6)).add (h2 (κ 1 0) 2 3 4 6)).add (h2 (κ 1 1) 2 3 5 6)
  exact h3

/-- A point of `{X₁ = X₂ = X₃, X₄ = X₅ = X₆, X₀ = X₇ = 0}`. -/
def ptDiag (t u : K) : Fin 8 → K := ![0, t, t, t, u, u, u, 0]

theorem lemma56_1 : Lemma56_1 (K := K) := by
  intro l e κ hl hdvd
  obtain ⟨q, hq⟩ := hdvd
  have hlam := lamLin_ne_zero hl
  have hlt : (lamLin l).totalDegree = 1 := (isHomogeneous_lamLin l).totalDegree hlam
  set Z : MvPolynomial (Fin 8) K := X 7 - C (e 0) * X 0 - C (e 1) * X 3 - C (e 2) * X 6 with hZ
  set S : MvPolynomial (Fin 8) K :=
    - C (e 1 * (l 0 + l 1)) * (X 1 - X 3) * (X 2 - X 3) - C (e 2 * (l 2 + l 3)) * (X 4 - X 6) * (X 5 - X 6)
      + C (κ 0 0) * (X 1 - X 3) * (X 4 - X 6) + C (κ 0 1) * (X 1 - X 3) * (X 5 - X 6)
      + C (κ 1 0) * (X 2 - X 3) * (X 4 - X 6) + C (κ 1 1) * (X 2 - X 3) * (X 5 - X 6) with hS
  have hb : bRule l e κ = Z * lamLin l + S := by
    simp only [bRule, hZ, hS, lamLin]; ring
  have hq' : Z * lamLin l + S = lamLin l * q := hb ▸ hq
  have hp7 : pderiv 7 (lamLin l) = 0 ∧ pderiv 0 (lamLin l) = 0 := by
    simp [lamLin, pderiv_X, pderiv_mul, Pi.single_apply]
  have hS7 : pderiv 7 S = 0 ∧ pderiv 0 S = 0 := by
    simp [hS, pderiv_X, pderiv_mul, Pi.single_apply]
  have hZ7 : pderiv 7 Z = 1 := by
    simp [hZ, pderiv_X, pderiv_mul, Pi.single_apply]
  have hZ0 : pderiv 0 Z = -C (e 0) := by
    simp [hZ, pderiv_X, pderiv_mul, Pi.single_apply]
  have hq0 : q ≠ 0 := by
    rintro rfl
    have := congrArg (pderiv (7 : Fin 8)) hq'
    simp [pderiv_mul, hp7.1, hS7.1, hZ7] at this
    exact hlam this
  have hbt : (bRule l e κ).totalDegree ≤ 2 := (isHomogeneous_bRule l e κ).totalDegree_le
  have hqt : q.totalDegree ≤ 1 := by
    have := totalDegree_mul_of_isDomain hlam hq0
    rw [← hq, hlt] at this
    omega
  have hZt : Z.totalDegree ≤ 1 := (isHomogeneous_Z e).totalDegree_le
  obtain ⟨d0, d, hD⟩ : ∃ (d0 : K) (d : Fin 8 → K), q - Z = C d0 + ∑ v, C (d v) * X v :=
    ⟨_, _, affine_of_totalDegree_le_one ((totalDegree_sub _ _).trans (max_le hqt hZt))⟩
  have hlD : lamLin l * (q - Z) = S := by linear_combination -hq'
  have hpD : ∀ v, pderiv v (q - Z) = C (d v) := fun v ↦ by
    rw [hD]; simp [pderiv_X, Pi.single_apply]
  have hd7 : d 7 = 0 := by
    have h := congrArg (pderiv (7 : Fin 8)) hlD
    rw [pderiv_mul, hp7.1, hS7.1, zero_mul, zero_add] at h
    have := (mul_eq_zero.mp h).resolve_left hlam
    rw [hpD] at this
    exact C_eq_zero.mp this
  have hd0 : d 0 = 0 := by
    have h := congrArg (pderiv (0 : Fin 8)) hlD
    rw [pderiv_mul, hp7.2, hS7.2, zero_mul, zero_add] at h
    have := (mul_eq_zero.mp h).resolve_left hlam
    rw [hpD] at this
    exact C_eq_zero.mp this
  have hl1 : pderiv 1 (lamLin l) = C (l 0) := by simp [lamLin, pderiv_X, Pi.single_apply]
  have hl2 : pderiv 2 (lamLin l) = C (l 1) := by simp [lamLin, pderiv_X, Pi.single_apply]
  have hl4 : pderiv 4 (lamLin l) = C (l 2) := by simp [lamLin, pderiv_X, Pi.single_apply]
  have hl5 : pderiv 5 (lamLin l) = C (l 3) := by simp [lamLin, pderiv_X, Pi.single_apply]
  have hevl : ∀ t u : K, eval (ptDiag t u) (lamLin l) = 0 := fun t u ↦ by
    simp [lamLin, ptDiag]
  have hevS : ∀ (v : Fin 8) (t u : K), eval (ptDiag t u) (pderiv v S) = 0 := fun v t u ↦ by
    simp [hS, ptDiag, pderiv_mul, pderiv_X, Pi.single_apply]
  have hkey : ∀ (v : Fin 8) (c : K), pderiv v (lamLin l) = C c → c ≠ 0 →
      ∀ t u : K, eval (ptDiag t u) (q - Z) = 0 := fun v c hv hc t u ↦ by
    have h := congrArg (fun f ↦ eval (ptDiag t u) (pderiv v f)) hlD
    simp only [pderiv_mul, map_add, map_mul, hevl, hevS, hv, eval_C, zero_mul, zero_add] at h
    have h' : c * eval (ptDiag t u) (q - Z) = 0 := by simpa using h
    exact (mul_eq_zero.mp h').resolve_left hc
  have hzero : ∀ t u : K, eval (ptDiag t u) (q - Z) = 0 := by
    by_cases h0 : l 0 = 0
    · by_cases h1 : l 1 = 0
      · by_cases h2 : l 2 = 0
        · by_cases h3 : l 3 = 0
          · exfalso
            apply hl
            funext i
            fin_cases i
            · exact h0
            · exact h1
            · exact h2
            · exact h3
          · exact hkey 5 _ hl5 h3
        · exact hkey 4 _ hl4 h2
      · exact hkey 2 _ hl2 h1
    · exact hkey 1 _ hl1 h0
  have hev : ∀ t u : K, eval (ptDiag t u) (q - Z) =
      d0 + (d 1 + d 2 + d 3) * t + (d 4 + d 5 + d 6) * u := fun t u ↦ by
    rw [hD]
    simp [Fin.sum_univ_eight, ptDiag, hd0, hd7]
    ring
  have z00 := hzero 0 0
  have z10 := hzero 1 0
  have z01 := hzero 0 1
  rw [hev] at z00 z10 z01
  have hd0' : d0 = 0 := by linear_combination z00
  have hs1 : d 1 + d 2 + d 3 = 0 := by linear_combination z10 - z00
  have hs2 : d 4 + d 5 + d 6 = 0 := by linear_combination z01 - z00
  refine ⟨![0, -d 1, -d 2, e 1 - d 3, -d 4, -d 5, e 2 - d 6, 0], rfl, rfl, ?_, ?_, ?_⟩
  · simp; linear_combination -hs1
  · simp; linear_combination -hs2
  · have : bRule l e κ = lamLin l * (Z + (q - Z)) := by
      rw [hb]; linear_combination -hlD
    rw [this, hD, hd0']
    congr 1
    simp [Fin.sum_univ_eight, hZ, hd0, hd7]
    ring

end L561

end

end IntegrableSystems.CubeType.O2ConjS1
