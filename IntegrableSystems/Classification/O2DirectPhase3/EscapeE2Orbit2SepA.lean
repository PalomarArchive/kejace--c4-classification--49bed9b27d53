/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2Orbit2Delta

/-!
# O2 Direct-Proof Phase 3 — orbit 2, case (A): `H` free of `f` gives separated transport (lane P7)

`docs/conjectures/o2-direct-phase3.md` §6.5 (rewritten), Step 3 (A).  `H = o2Hp` is the matrix
`J M₁ᵀ adj(M₀ᵀ) J⁻¹ = adj(M₁) · M₀` with `M₀ = M(x, x₂, x₃, x₂₃)`, `M₁ = M(x, x₂, x₄, x₂₄)` (polynomials
in the 4-cube coordinates `0, 2, 3, 8, 4, 9`).  If all `∂_x`- and `∂_{x₂}`-Wronskians of the entries of
`H` vanish, the ratios of `H` are free of `x, x₂`: `S · H = H_kl · R` with `R` in `x₃, x₂₃, x₄, x₂₄`.
Since `det M₀ · M₁ = M₀ · adj(H)`, specialising `(x₃, x₂₃)` at a generic constant point and reading
`(x, x₂, x₄, x₂₄)` as `(Y₀, Y₁, Y₂, Y₃)` gives `SepTransport` (`o2_sep_of_wr`).

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. The specialisation `(x₃, x₂₃) := (a, b)`, `(x, x₂, x₄, x₂₄) ↦ (Y₀, Y₁, Y₂, Y₃)` -/

/-- The substitution. -/
private def specA (a b : K) : Fin 11 → MvPolynomial (Fin 4) K :=
  ![X 0, 0, X 1, C a, X 2, 0, 0, 0, C b, X 3, 0]

private lemma specA_mu1 (a b : K) (Q : MvPolynomial (Fin 4) K) :
    aeval (specA a b) (rename o2mu1 Q) = Q := by
  rw [aeval_rename]
  conv_rhs => rw [← aeval_X_left_apply Q]
  refine congrArg (fun f ↦ aeval f Q) ?_
  funext i; fin_cases i <;> rfl

private lemma specA_mu0 (a b : K) (Q : MvPolynomial (Fin 4) K) :
    aeval (specA a b) (rename o2mu0 Q) = aeval ![X 0, X 1, C a, C b] Q := by
  rw [aeval_rename]
  refine congrArg (fun f ↦ aeval f Q) ?_
  funext i; fin_cases i <;> rfl

private lemma vars_aeval_sub {σ : Type*} (g : σ → MvPolynomial (Fin 4) K)
    (Q : MvPolynomial σ K) {T : Finset (Fin 4)} (h : ∀ i ∈ Q.vars, (g i).vars ⊆ T) :
    (aeval g Q).vars ⊆ T := by
  classical
  rw [aeval_eq_bind₁]
  refine (vars_bind₁ _ Q).trans ?_
  intro v hv
  obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
  exact h i hi hvi

private lemma vars_specA_mu0 (a b : K) (Q : MvPolynomial (Fin 4) K) :
    (aeval (specA a b) (rename o2mu0 Q)).vars ⊆ {0, 1} := by
  rw [specA_mu0]
  refine vars_aeval_sub _ Q fun i _ ↦ ?_
  fin_cases i <;> simp [vars_C, vars_X]

private lemma vars_specA_R (a b : K) {R : MvPolynomial (Fin 11) K} (hR : R.vars ⊆ {3, 4, 8, 9}) :
    (aeval (specA a b) R).vars ⊆ {2, 3} := by
  refine vars_aeval_sub _ R fun i hi ↦ ?_
  have := hR hi
  fin_cases i <;> simp_all [specA, vars_C, vars_X]

private lemma exists_specA_ne_zero [Infinite K] {F : MvPolynomial (Fin 11) K} (hF : F ≠ 0)
    (hv : F.vars ⊆ {0, 2, 3, 4, 8, 9}) : ∃ a b : K, aeval (specA a b) F ≠ 0 := by
  by_contra h
  push Not at h
  apply hF
  refine MvPolynomial.funext fun x ↦ ?_
  have e := congrArg (MvPolynomial.eval ![x 0, x 2, x 4, x 9]) (h (x 3) (x 8))
  rw [eval_aeval_eq, map_zero] at e
  rw [map_zero, ← e]
  refine eval_congr_vars fun v hv' ↦ ?_
  have := hv hv'
  fin_cases v <;> simp_all [specA]

/-! ## §2. Algebra of `H` -/

private lemma vars_rename_sub' {n : ℕ} {f : Fin n → Fin 11} {Q : MvPolynomial (Fin n) K}
    {T : Finset (Fin 11)} (h : ∀ i, f i ∈ T) : (rename f Q).vars ⊆ T := by
  classical
  intro v hv
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (vars_rename f Q hv)
  exact h i

private lemma hvm {P Q : MvPolynomial (Fin 11) K} {T : Finset (Fin 11)} (hP : P.vars ⊆ T)
    (hQ : Q.vars ⊆ T) : (P * Q).vars ⊆ T := (vars_mul _ _).trans (Finset.union_subset hP hQ)

private lemma hvs {P Q : MvPolynomial (Fin 11) K} {T : Finset (Fin 11)} (hP : P.vars ⊆ T)
    (hQ : Q.vars ⊆ T) : (P - Q).vars ⊆ T :=
  Finset.Subset.trans (vars_sub_subset _) (Finset.union_subset hP hQ)

private lemma hva {P Q : MvPolynomial (Fin 11) K} {T : Finset (Fin 11)} (hP : P.vars ⊆ T)
    (hQ : Q.vars ⊆ T) : (P + Q).vars ⊆ T :=
  (vars_add_subset _ _).trans (Finset.union_subset hP hQ)

theorem vars_o2Hp (aM bM cM dM : MvPolynomial (Fin 4) K) (i j : Fin 2) :
    (o2Hp aM bM cM dM i j).vars ⊆ {0, 2, 3, 4, 8, 9} := by
  have h0 : ∀ a b, (o2Mr o2mu0 aM bM cM dM a b).vars ⊆ {0, 2, 3, 4, 8, 9} := fun a b ↦
    vars_rename_sub' fun i ↦ by fin_cases i <;> decide
  have h1 : ∀ a b, (o2Mr o2mu1 aM bM cM dM a b).vars ⊆ {0, 2, 3, 4, 8, 9} := fun a b ↦
    vars_rename_sub' fun i ↦ by fin_cases i <;> decide
  fin_cases i <;> fin_cases j <;>
    simp only [o2Hp, o2qH, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one]
  · exact hvs (hvm (h0 _ _) (h1 _ _)) (hvm (h1 _ _) (h0 _ _))
  · exact hvs (hvm (h0 _ _) (h1 _ _)) (hvm (h1 _ _) (h0 _ _))
  · exact hva (by rw [vars_neg]; exact hvm (h0 _ _) (h1 _ _)) (hvm (h1 _ _) (h0 _ _))
  · exact hvs (hvm (h1 _ _) (h0 _ _)) (hvm (h0 _ _) (h1 _ _))

/-- `det H = det M₀ · det M₁`. -/
private lemma o2qH_det {R : Type*} [CommRing R] (M0 M1 : Fin 2 → Fin 2 → R) :
    o2qdet (o2qH M0 M1) = o2qdet M0 * o2qdet M1 := by
  simp only [o2qdet, o2qH, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring

/-- `det M₀ · M₁ = M₀ · adj(H)`. -/
private lemma o2qH_inv {R : Type*} [CommRing R] (M0 M1 : Fin 2 → Fin 2 → R) (i j : Fin 2) :
    o2qdet M0 * M1 i j =
      M0 i 0 * ![![o2qH M0 M1 1 1, -o2qH M0 M1 0 1], ![-o2qH M0 M1 1 0, o2qH M0 M1 0 0]] 0 j +
      M0 i 1 * ![![o2qH M0 M1 1 1, -o2qH M0 M1 0 1], ![-o2qH M0 M1 1 0, o2qH M0 M1 0 0]] 1 j := by
  fin_cases i <;> fin_cases j <;>
    simp only [o2qdet, o2qH, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one] <;> ring

/-! ## §3. Case (A) -/

/-- **Case (A).** If all `∂_x`- and `∂_{x₂}`-Wronskians of the entries of `H` vanish, the transport
separates. -/
theorem o2_sep_of_wr [CharZero K] [Infinite K] {aM bM cM dM : MvPolynomial (Fin 4) K}
    (hdet : aM * dM - bM * cM ≠ 0)
    (h : ∀ i j k l, o2sWr 0 (o2Hp aM bM cM dM i j) (o2Hp aM bM cM dM k l) = 0 ∧
      o2sWr 2 (o2Hp aM bM cM dM i j) (o2Hp aM bM cM dM k l) = 0) :
    SepTransport aM bM cM dM := by
  classical
  set H := o2Hp aM bM cM dM
  set M0 := o2Mr o2mu0 aM bM cM dM
  set M1 := o2Mr o2mu1 aM bM cM dM
  have hd0 : o2qdet M0 ≠ 0 := by
    have hm : Injective o2mu0 := by decide
    have : rename o2mu0 (aM * dM - bM * cM) ≠ 0 :=
      fun h ↦ hdet (rename_injective _ hm (h.trans (map_zero _).symm))
    simpa [o2qdet, M0, o2Mr, matM, map_sub, map_mul] using this
  have hd1 : o2qdet M1 ≠ 0 := by
    have hm : Injective o2mu1 := by decide
    have : rename o2mu1 (aM * dM - bM * cM) ≠ 0 :=
      fun h ↦ hdet (rename_injective _ hm (h.trans (map_zero _).symm))
    simpa [o2qdet, M1, o2Mr, matM, map_sub, map_mul] using this
  have hdH : o2qdet H ≠ 0 := by
    rw [show H = o2qH M0 M1 from rfl, o2qH_det]; exact mul_ne_zero hd0 hd1
  obtain ⟨k, l, hkl⟩ : ∃ k l : Fin 2, H k l ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hdH (by simp only [o2qdet, hc]; ring)
  -- ratios free of `x, x₂`
  have hrat : ∀ i j : Fin 2, ∃ r s : MvPolynomial (Fin 11) K, s ≠ 0 ∧ r.vars ⊆ {3, 4, 8, 9} ∧
      s.vars ⊆ {3, 4, 8, 9} ∧ H i j * s = H k l * r := by
    intro i j
    have hfz : ∀ u, u ∉ ({3, 4, 8, 9} : Finset (Fin 11)) →
        pderivFrac u (toRat (H i j) / toRat (H k l)) = 0 := by
      intro u hu
      by_cases h0 : u = 0
      · subst h0
        rw [pderivFrac_div_toRat _ _ _ hkl, ← toRat_mul, ← toRat_mul, ← toRat_sub,
          show pderiv 0 (H i j) * H k l - H i j * pderiv 0 (H k l) = 0 from (h i j k l).1,
          toRat_zero, zero_div]
      by_cases h2 : u = 2
      · subst h2
        rw [pderivFrac_div_toRat _ _ _ hkl, ← toRat_mul, ← toRat_mul, ← toRat_sub,
          show pderiv 2 (H i j) * H k l - H i j * pderiv 2 (H k l) = 0 from (h i j k l).2,
          toRat_zero, zero_div]
      have hu' : u ∉ ({0, 2, 3, 4, 8, 9} : Finset (Fin 11)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        tauto
      exact pderivFrac_eq_zero_of_notMem_vars hkl (fun hm ↦ hu' (vars_o2Hp _ _ _ _ i j hm))
        (fun hm ↦ hu' (vars_o2Hp _ _ _ _ k l hm))
    obtain ⟨r, s, hs0, -, hr, hs, hrs⟩ := exists_vars_subset_of_pderivFrac_eq_zero hfz
    refine ⟨r, s, hs0, hr, hs, toRat_injective ?_⟩
    have hk' : toRat (H k l) ≠ 0 := toRat_ne_zero_iff.mpr hkl
    have hs' : toRat s ≠ 0 := toRat_ne_zero_iff.mpr hs0
    rw [toRat_mul, toRat_mul]
    field_simp at hrs
    linear_combination hrs
  choose r s hs0 hr hs hrs using hrat
  set S := s 0 0 * s 0 1 * s 1 0 * s 1 1
  have hS0 : S ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hs0 0 0) (hs0 0 1)) (hs0 1 0)) (hs0 1 1)
  set R : Fin 2 → Fin 2 → MvPolynomial (Fin 11) K :=
    ![![r 0 0 * s 0 1 * s 1 0 * s 1 1, s 0 0 * r 0 1 * s 1 0 * s 1 1],
      ![s 0 0 * s 0 1 * r 1 0 * s 1 1, s 0 0 * s 0 1 * s 1 0 * r 1 1]]
  have hSH : ∀ i j : Fin 2, S * H i j = H k l * R i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [S, R, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Fin.zero_eta, Fin.mk_one]
    · linear_combination (s 0 1 * s 1 0 * s 1 1) * hrs 0 0
    · linear_combination (s 0 0 * s 1 0 * s 1 1) * hrs 0 1
    · linear_combination (s 0 0 * s 0 1 * s 1 1) * hrs 1 0
    · linear_combination (s 0 0 * s 0 1 * s 1 0) * hrs 1 1
  have hRv : ∀ i j : Fin 2, (R i j).vars ⊆ {3, 4, 8, 9} := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [R, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Fin.zero_eta, Fin.mk_one]
    · exact hvm (hvm (hvm (hr 0 0) (hs 0 1)) (hs 1 0)) (hs 1 1)
    · exact hvm (hvm (hvm (hs 0 0) (hr 0 1)) (hs 1 0)) (hs 1 1)
    · exact hvm (hvm (hvm (hs 0 0) (hs 0 1)) (hr 1 0)) (hs 1 1)
    · exact hvm (hvm (hvm (hs 0 0) (hs 0 1)) (hs 1 0)) (hr 1 1)
  set aR : Fin 2 → Fin 2 → MvPolynomial (Fin 11) K := ![![R 1 1, -R 0 1], ![-R 1 0, R 0 0]]
  have haRv : ∀ i j : Fin 2, (aR i j).vars ⊆ {3, 4, 8, 9} := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [aR, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Fin.zero_eta, Fin.mk_one, vars_neg] <;> exact hRv _ _
  -- the identity in eleven variables
  have hmain : ∀ i j : Fin 2, (S * o2qdet M0) * M1 i j =
      H k l * (M0 i 0 * aR 0 j + M0 i 1 * aR 1 j) := by
    intro i j
    have e := o2qH_inv M0 M1 i j
    have e00 := hSH 0 0
    have e01 := hSH 0 1
    have e10 := hSH 1 0
    have e11 := hSH 1 1
    rw [show o2qH M0 M1 = H from rfl] at e
    fin_cases j <;> simp only [aR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one] at e ⊢
    · linear_combination S * e + (M0 i 0) * e11 - (M0 i 1) * e10
    · linear_combination S * e - (M0 i 0) * e01 + (M0 i 1) * e00
  -- specialise
  have hFv : (S * o2qdet M0 * H k l).vars ⊆ {0, 2, 3, 4, 8, 9} := by
    have hsub : ({3, 4, 8, 9} : Finset (Fin 11)) ⊆ {0, 2, 3, 4, 8, 9} := by decide
    have hM0 : ∀ a b, (M0 a b).vars ⊆ {0, 2, 3, 4, 8, 9} := fun a b ↦
      vars_rename_sub' fun i ↦ by fin_cases i <;> decide
    have hSv : S.vars ⊆ {0, 2, 3, 4, 8, 9} :=
      hvm (hvm (hvm ((hs 0 0).trans hsub) ((hs 0 1).trans hsub)) ((hs 1 0).trans hsub))
        ((hs 1 1).trans hsub)
    exact hvm (hvm hSv (hvs (hvm (hM0 _ _) (hM0 _ _)) (hvm (hM0 _ _) (hM0 _ _))))
      (vars_o2Hp _ _ _ _ k l)
  obtain ⟨a, b, hab⟩ := exists_specA_ne_zero
    (mul_ne_zero (mul_ne_zero hS0 hd0) hkl) hFv
  rw [map_mul] at hab
  set φ : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 4) K := aeval (specA a b)
  have hφ : ∀ i j : Fin 2, φ (S * o2qdet M0) * matM aM bM cM dM i j =
      φ (H k l) * (φ (M0 i 0) * φ (aR 0 j) + φ (M0 i 1) * φ (aR 1 j)) := by
    intro i j
    have := congrArg φ (hmain i j)
    simp only [map_mul, map_add] at this ⊢
    rwa [show φ (M1 i j) = matM aM bM cM dM i j from specA_mu1 a b _] at this
  refine ⟨φ (M0 0 0), φ (M0 0 1), φ (M0 1 0), φ (M0 1 1),
    φ (aR 0 0), φ (aR 0 1), φ (aR 1 0), φ (aR 1 1),
    φ (S * o2qdet M0), φ (H k l), left_ne_zero_of_mul hab, right_ne_zero_of_mul hab,
    vars_specA_mu0 a b _, vars_specA_mu0 a b _, vars_specA_mu0 a b _, vars_specA_mu0 a b _,
    vars_specA_R a b (haRv 0 0), vars_specA_R a b (haRv 0 1), vars_specA_R a b (haRv 1 0),
    vars_specA_R a b (haRv 1 1), ?_, ?_, ?_, ?_⟩
  · have := hφ 0 0; simpa [matM] using this
  · have := hφ 0 1; simpa [matM] using this
  · have := hφ 1 0; simpa [matM] using this
  · have := hφ 1 1; simpa [matM] using this

end

end IntegrableSystems.CubeType.O2DirectPhase3
