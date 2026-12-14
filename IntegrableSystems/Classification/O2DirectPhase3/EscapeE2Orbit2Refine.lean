/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2Orbit2SepA

/-!
# O2 Direct-Proof Phase 3 — orbit 2, case (B): the factorisations (6.3) and (6.4) (lane P7)

`docs/conjectures/o2-direct-phase3.md` §6.5 (rewritten), Steps 4 and 5.

* **Step 4** (`o2_factorH`).  If some `Wr₀(H_ij, H_kl) ≠ 0`, the universal identity
  `num · Wr₀ = den · Wr₂` makes `num / den` free of `x₃₄`; expanding, the three coordinates of
  `tl(∂_{Y₀}M · adj M) / det M` are free of `Y₃` (the coefficients of a quadratic form in `φ(lo)`,
  extracted along `x₂₃`), and the factor lemma gives `λ M = λ' · h(Y₀, Y₁, Y₂) · g(Y₁, Y₂, Y₃)`.
* **Step 5** (`o2_refine`).  With `M ∝ h g`, `Z := adj(H) = adj(M₀) M₁ ∝ Y · g₄`,
  `Y = adj(g₃) adj(h₃) h₄` free of `x₂₄`, and the derivation `D = num ∂_x - den ∂_{x₂}` (coefficients
  free of `x₂₄`) kills the ratios of `Z`.  Hence `det g₄ · tl(adj Y · DY) + det Y · tl(Dg₄ · adj g₄) = 0`,
  `Dg₄ = -den · ∂_{x₂} g₄`, and `tl(∂_{Y₁} g · adj g) / det g` is free of `Y₃`.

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

/-! ## §1. Renaming helpers -/

private lemma pd_ren {n m : ℕ} {f : Fin n → Fin m} (hf : Injective f) {s : Fin m} {i : Fin n}
    (hi : f i = s) (Q : MvPolynomial (Fin n) K) : pderiv s (rename f Q) = rename f (pderiv i Q) := by
  subst hi; rw [rename_pderiv_of_injective hf]

private lemma pd_ren0 {n m : ℕ} {f : Fin n → Fin m} {s : Fin m} (hs : ∀ i, f i ≠ s)
    (Q : MvPolynomial (Fin n) K) : pderiv s (rename f Q) = 0 :=
  pderiv_eq_zero_of_notMem_vars fun h ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename f Q h)
    exact hs i hi

private lemma ren_inj {n m : ℕ} {f : Fin n → Fin m} (hf : Injective f) {Q : MvPolynomial (Fin n) K}
    (h : rename f Q = 0) : Q = 0 :=
  rename_injective f hf (h.trans (map_zero _).symm)

private lemma notMem_vars_wr {u v : Fin 11} {f g : MvPolynomial (Fin 11) K} (hf : v ∉ f.vars)
    (hg : v ∉ g.vars) : v ∉ (o2sWr u f g).vars := by
  classical
  intro h
  rcases Finset.mem_union.mp (vars_sub_subset (pderiv u f * g) h) with h | h
  · rcases Finset.mem_union.mp (vars_mul _ _ h) with h | h
    · exact hf (vars_pderiv_subset _ _ h)
    · exact hg h
  · rcases Finset.mem_union.mp (vars_mul _ _ h) with h | h
    · exact hf h
    · exact hg (vars_pderiv_subset _ _ h)

/-! ## §2. Step 4: the factorisation (6.3) -/

/-- The Wronskian of `num, den` along `x₃₄` vanishes in case (B). -/
private lemma wr10_num_den {N0 D0 aM bM cM dM : MvPolynomial (Fin 4) K} {w0 w2 : MvPolynomial (Fin 11) K}
    (hw0 : w0 ≠ 0) (hp0 : pderiv 10 w0 = 0) (hp2 : pderiv 10 w2 = 0)
    (hU : o2num N0 D0 aM bM cM dM * w0 = o2den N0 D0 aM bM cM dM * w2) :
    o2sWr 10 (o2num N0 D0 aM bM cM dM) (o2den N0 D0 aM bM cM dM) = 0 := by
  have e := congrArg (pderiv 10) hU
  simp only [Derivation.leibniz, smul_eq_mul, hp0, hp2, mul_zero, add_zero] at e
  have : o2sWr 10 (o2num N0 D0 aM bM cM dM) (o2den N0 D0 aM bM cM dM) * w0 = 0 := by
    simp only [o2sWr]
    linear_combination (o2den N0 D0 aM bM cM dM) * e - (pderiv 10 (o2den N0 D0 aM bM cM dM)) * hU
  exact (mul_eq_zero.mp this).resolve_right hw0

/-- **Step 4.** In case (B), `tl(∂_{Y₀}M · adj M) / det M` is free of `Y₃`. -/
theorem o2_rlog0_free [CharZero K] {N0 D0 aM bM cM dM : MvPolynomial (Fin 4) K}
    (hW2 : e2W2 N0 D0 ≠ 0) (hW3 : e2W3 N0 D0 ≠ 0) (hD0 : D0 ≠ 0)
    (hwr : o2sWr 10 (o2num N0 D0 aM bM cM dM) (o2den N0 D0 aM bM cM dM) = 0) (q : Fin 3) :
    o2sWr 3 (o2sRlog 0 (matM aM bM cM dM) q) (o2sDet (matM aM bM cM dM)) = 0 := by
  have hl : Injective o2lo3 := by decide
  have hm : Injective o2mid3 := by decide
  have hl10 : ∀ i, o2lo3 i ≠ 10 := by decide
  have hm3 : o2mid3 3 = 10 := rfl
  have hl8 : ∀ i, o2mid3 i ≠ 8 := by decide
  have hlo3 : o2lo3 3 = 8 := rfl
  set r : Fin 3 → MvPolynomial (Fin 4) K := o2sRlog 0 (matM aM bM cM dM)
  set dt := aM * dM - bM * cM
  have hdt : o2sDet (matM aM bM cM dM) = dt := by
    simp [o2sDet, matM, dt]
  rw [hdt]
  -- the expansion of `Wr₁₀(num, den)`
  set n := rename o2lo3 N0
  set d := rename o2lo3 D0
  have hexp : o2sWr 10 (o2num N0 D0 aM bM cM dM) (o2den N0 D0 aM bM cM dM) =
      rename o2lo3 (e2W2 N0 D0) *
      (rename o2mid3 (o2sWr 3 (r 0) dt) * n ^ 2 - rename o2mid3 (o2sWr 3 (r 1) dt) * n * d -
        rename o2mid3 (o2sWr 3 (r 2) dt) * d ^ 2) := by
    simp only [o2sWr, o2num, o2den, o2Q, Derivation.leibniz, smul_eq_mul, map_add, map_sub,
      map_mul, map_neg, Derivation.leibniz_pow, pd_ren0 hl10, pd_ren hm hm3, n, d, r, dt]
    ring
  have hQ := hwr
  rw [hexp] at hQ
  have hW2' : rename o2lo3 (e2W2 N0 D0) ≠ 0 := fun h ↦ hW2 (ren_inj hl h)
  have hQ' := (mul_eq_zero.mp hQ).resolve_left hW2'
  -- coefficient extraction along `x₂₃`
  have hfree : ∀ f : MvPolynomial (Fin 4) K, pderivFrac 8 (toRat (rename o2mid3 f)) = 0 := by
    intro f; rw [pderivFrac_toRat, pd_ren0 hl8, toRat_zero]
  have hd : toRat d ≠ 0 := toRat_ne_zero_iff.mpr fun h ↦ hD0 (ren_inj hl h)
  have hr : pderivFrac 8 (toRat n / toRat d) ≠ 0 := by
    rw [pderivFrac_div_toRat _ _ _ (fun h ↦ hD0 (ren_inj hl h))]
    refine div_ne_zero ?_ (pow_ne_zero 2 hd)
    rw [← toRat_mul, ← toRat_mul, ← toRat_sub, toRat_ne_zero_iff]
    intro h0
    have e : rename o2lo3 (e2W3 N0 D0) = pderiv 8 n * d - n * pderiv 8 d := by
      simp only [e2W3, map_sub, map_mul, n, d, pd_ren hl hlo3]
    exact hW3 (ren_inj hl (e.trans h0))
  have hQr : toRat (rename o2mid3 (o2sWr 3 (r 0) dt)) * toRat n ^ 2 +
      (-toRat (rename o2mid3 (o2sWr 3 (r 1) dt))) * toRat n * toRat d +
      (-toRat (rename o2mid3 (o2sWr 3 (r 2) dt))) * toRat d ^ 2 = 0 := by
    have := congrArg toRat hQ'
    simp only [toRat_sub, toRat_mul, toRat_zero, map_pow] at this
    linear_combination this
  obtain ⟨h0, h1, h2⟩ := o2coeffs_zero (hfree _) (by rw [pderivFrac_neg, hfree, neg_zero])
    (by rw [pderivFrac_neg, hfree, neg_zero]) hd hr hQr
  have z0 : o2sWr 3 (r 0) dt = 0 := ren_inj hm (toRat_eq_zero_iff.mp h0)
  have z1 : o2sWr 3 (r 1) dt = 0 := ren_inj hm (toRat_eq_zero_iff.mp (neg_eq_zero.mp h1))
  have z2 : o2sWr 3 (r 2) dt = 0 := ren_inj hm (toRat_eq_zero_iff.mp (neg_eq_zero.mp h2))
  fin_cases q
  · exact z0
  · exact z1
  · exact z2

/-- **Step 4** packaged: case (B) gives `λ M = λ' · h · g` with `h` free of `Y₃`, `g` free of `Y₀`. -/
theorem o2_factorH [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K}
    (hB : BilinWit e2Lo2 e2Hi2 P N0 D0 K0 aM bM cM dM) {i j k l : Fin 2}
    (hne : o2sWr 0 (o2Hp aM bM cM dM i j) (o2Hp aM bM cM dM k l) ≠ 0) :
    ∃ (c : K) (R : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K) (lam lam' : MvPolynomial (Fin 4) K),
      lam ≠ 0 ∧ lam' ≠ 0 ∧ o2sDet (fun i j ↦ o2sSpec 3 c (matM aM bM cM dM i j)) ≠ 0 ∧
      o2sDet R ≠ 0 ∧ (∀ i j, (R i j).vars ⊆ Finset.univ.erase 0) ∧
      ∀ i j, lam * matM aM bM cM dM i j =
        lam' * (o2sSpec 3 c (matM aM bM cM dM i 0) * R 0 j +
          o2sSpec 3 c (matM aM bM cM dM i 1) * R 1 j) := by
  have : Infinite K := IsAlgClosed.instInfinite
  have hU := o2_universal hirr hMA hvars hGA hB i j k l
  have hv : ∀ a b, (10 : Fin 11) ∉ (o2Hp aM bM cM dM a b).vars := fun a b h ↦ by
    have := vars_o2Hp aM bM cM dM a b h; revert this; decide
  have hp : ∀ a b c d : Fin 2, ∀ u : Fin 11, (10 : Fin 11) ∉ (o2Hp aM bM cM dM a b).vars →
      (10 : Fin 11) ∉ (o2Hp aM bM cM dM c d).vars →
      pderiv 10 (o2sWr u (o2Hp aM bM cM dM a b) (o2Hp aM bM cM dM c d)) = 0 := by
    intro a b c d u h1 h2
    exact pderiv_eq_zero_of_notMem_vars (notMem_vars_wr h1 h2)
  have hwr := wr10_num_den hne (hp _ _ _ _ 0 (hv _ _) (hv _ _)) (hp _ _ _ _ 2 (hv _ _) (hv _ _)) hU
  have hD0 : D0 ≠ 0 := fun h ↦ hB.hW2 (by rw [h]; simp)
  have hdet : o2sDet (matM aM bM cM dM) ≠ 0 := by
    simpa [o2sDet, matM] using hB.hdet
  exact o2s_factor_of_rlog (s := 0) (t := 3) (by decide) (S := Finset.univ)
    (fun _ _ ↦ Finset.subset_univ _) hdet (o2_rlog0_free hB.hW2 hB.hW3 hD0 hwr)

/-! ## §3. Step 5: the refinement (6.3) ⟹ free `∂_{Y₁}`-log-derivative of `g` -/

section Mat

variable {R : Type*} [CommRing R]

/-- `2 × 2` matrix product. -/
def o2mm (A B : Fin 2 → Fin 2 → R) : Fin 2 → Fin 2 → R := fun i j ↦ A i 0 * B 0 j + A i 1 * B 1 j

/-- Adjugate. -/
def o2adj (A : Fin 2 → Fin 2 → R) : Fin 2 → Fin 2 → R := ![![A 1 1, -A 0 1], ![-A 1 0, A 0 0]]

/-- Trace-free coordinates. -/
def o2tlc (T : Fin 2 → Fin 2 → R) : Fin 3 → R := ![T 0 1, T 0 0 - T 1 1, T 1 0]

theorem o2qdet_mm (A B : Fin 2 → Fin 2 → R) : o2qdet (o2mm A B) = o2qdet A * o2qdet B := by
  simp only [o2qdet, o2mm]; ring

theorem o2qdet_adj (A : Fin 2 → Fin 2 → R) : o2qdet (o2adj A) = o2qdet A := by
  simp only [o2qdet, o2adj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring

/-- Scaling through `adj(A) · B`. -/
theorem o2_scale_adjmul {A B A' B' : Fin 2 → Fin 2 → R} {l l' m m' : R}
    (hA : ∀ i j, l * A i j = l' * A' i j) (hB : ∀ i j, m * B i j = m' * B' i j) (i j : Fin 2) :
    (l * m) * o2mm (o2adj A) B i j = (l' * m') * o2mm (o2adj A') B' i j := by
  fin_cases i <;> simp only [o2mm, o2adj, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Fin.zero_eta, Fin.mk_one]
  · linear_combination (m * B 0 j) * hA 1 1 + (l' * A' 1 1) * hB 0 j - (m * B 1 j) * hA 0 1 -
      (l' * A' 0 1) * hB 1 j
  · linear_combination -(m * B 0 j) * hA 1 0 - (l' * A' 1 0) * hB 0 j + (m * B 1 j) * hA 0 0 +
      (l' * A' 0 0) * hB 1 j

/-- The trace-free certificate: `D(adj G · Y) = μ · adj G · Y` gives
`det G · tl(DY · adj Y) = det Y · tl(DG · adj G)`. -/
theorem o2_tl_cert (Y G X W : Fin 2 → Fin 2 → R) (v dv : R)
    (E : ∀ i j, v * (o2mm (o2adj W) Y i j + o2mm (o2adj G) X i j) - dv * o2mm (o2adj G) Y i j = 0)
    (q : Fin 3) :
    v * (o2qdet G * o2tlc (o2mm X (o2adj Y)) q - o2qdet Y * o2tlc (o2mm W (o2adj G)) q) = 0 := by
  have E00 := E 0 0
  have E01 := E 0 1
  have E10 := E 1 0
  have E11 := E 1 1
  simp only [o2mm, o2adj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at E00 E01 E10 E11
  fin_cases q <;> simp only [o2tlc, o2qdet, o2mm, o2adj, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  · linear_combination (-G 0 0*Y 0 1) * E00 + (G 0 0*Y 0 0) * E01 + (-G 0 1*Y 0 1) * E10 +
      (G 0 1*Y 0 0) * E11
  · linear_combination (G 0 0*Y 1 1 + G 1 0*Y 0 1) * E00 + (-G 0 0*Y 1 0 - G 1 0*Y 0 0) * E01 +
      (G 0 1*Y 1 1 + G 1 1*Y 0 1) * E10 + (-G 0 1*Y 1 0 - G 1 1*Y 0 0) * E11
  · linear_combination (G 1 0*Y 1 1) * E00 + (-G 1 0*Y 1 0) * E01 + (G 1 1*Y 1 1) * E10 +
      (-G 1 1*Y 1 0) * E11

end Mat

/-! ## §4. Free-of-`x₂₄` bookkeeping -/

private lemma n9_mul {f g : MvPolynomial (Fin 11) K} (hf : (9 : Fin 11) ∉ f.vars)
    (hg : (9 : Fin 11) ∉ g.vars) : (9 : Fin 11) ∉ (f * g).vars := fun h ↦ by
  classical
  rcases Finset.mem_union.mp (vars_mul _ _ h) with h | h
  · exact hf h
  · exact hg h

private lemma n9_add {f g : MvPolynomial (Fin 11) K} (hf : (9 : Fin 11) ∉ f.vars)
    (hg : (9 : Fin 11) ∉ g.vars) : (9 : Fin 11) ∉ (f + g).vars := fun h ↦ by
  classical
  rcases Finset.mem_union.mp (vars_add_subset _ _ h) with h | h
  · exact hf h
  · exact hg h

private lemma n9_sub {f g : MvPolynomial (Fin 11) K} (hf : (9 : Fin 11) ∉ f.vars)
    (hg : (9 : Fin 11) ∉ g.vars) : (9 : Fin 11) ∉ (f - g).vars := fun h ↦ by
  classical
  rcases Finset.mem_union.mp (vars_sub_subset f h) with h | h
  · exact hf h
  · exact hg h

private lemma n9_neg {f : MvPolynomial (Fin 11) K} (hf : (9 : Fin 11) ∉ f.vars) :
    (9 : Fin 11) ∉ (-f).vars := by rwa [vars_neg]

private lemma n9_pd (u : Fin 11) {f : MvPolynomial (Fin 11) K} (hf : (9 : Fin 11) ∉ f.vars) :
    (9 : Fin 11) ∉ (pderiv u f).vars := fun h ↦ hf (vars_pderiv_subset _ _ h)

private lemma n9_ren {μ : Fin 4 → Fin 11} {Q : MvPolynomial (Fin 4) K}
    (h : ∀ i ∈ Q.vars, μ i ≠ 9) : (9 : Fin 11) ∉ (rename μ Q).vars := fun hm ↦ by
  obtain ⟨i, hi, hi9⟩ := Finset.mem_image.mp (vars_rename μ Q hm)
  exact h i hi hi9

private lemma n9_mm {A B : Fin 2 → Fin 2 → MvPolynomial (Fin 11) K}
    (hA : ∀ a b, (9 : Fin 11) ∉ (A a b).vars) (hB : ∀ a b, (9 : Fin 11) ∉ (B a b).vars) (i j : Fin 2) :
    (9 : Fin 11) ∉ (o2mm A B i j).vars :=
  n9_add (n9_mul (hA _ _) (hB _ _)) (n9_mul (hA _ _) (hB _ _))

private lemma n9_adj {A : Fin 2 → Fin 2 → MvPolynomial (Fin 11) K}
    (hA : ∀ a b, (9 : Fin 11) ∉ (A a b).vars) (i j : Fin 2) : (9 : Fin 11) ∉ (o2adj A i j).vars := by
  fin_cases i <;> fin_cases j <;> simp only [o2adj, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Fin.zero_eta, Fin.mk_one]
  · exact hA _ _
  · exact n9_neg (hA _ _)
  · exact n9_neg (hA _ _)
  · exact hA _ _

private lemma n9_tlc {A : Fin 2 → Fin 2 → MvPolynomial (Fin 11) K}
    (hA : ∀ a b, (9 : Fin 11) ∉ (A a b).vars) (q : Fin 3) : (9 : Fin 11) ∉ (o2tlc A q).vars := by
  fin_cases q <;> simp only [o2tlc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact hA _ _
  · exact n9_sub (hA _ _) (hA _ _)
  · exact hA _ _

private lemma o2mm_adj_mm {R : Type*} [CommRing R] (A B C : Fin 2 → Fin 2 → R) (i j : Fin 2) :
    o2mm (o2adj (o2mm A B)) C i j = o2mm (o2adj B) (o2mm (o2adj A) C) i j := by
  fin_cases i <;> fin_cases j <;> simp only [o2mm, o2adj, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Fin.zero_eta, Fin.mk_one] <;> ring

/-! ## §5. Step 5 -/

/-- **Step 5.** With `M ∝ h g` (`h` free of `Y₃`, `g` free of `Y₀`), the coordinates of
`tl(∂_{Y₁} g · adj g) / det g` are free of `Y₃`. -/
theorem o2_refine [CharZero K] {N0 D0 aM bM cM dM : MvPolynomial (Fin 4) K}
    (hden : o2den N0 D0 aM bM cM dM ≠ 0)
    (hU : ∀ i j k l, o2num N0 D0 aM bM cM dM * o2sWr 0 (o2Hp aM bM cM dM i j) (o2Hp aM bM cM dM k l) =
      o2den N0 D0 aM bM cM dM * o2sWr 2 (o2Hp aM bM cM dM i j) (o2Hp aM bM cM dM k l))
    {h g : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K} {lam lam' : MvPolynomial (Fin 4) K}
    (hl : lam ≠ 0) (hl' : lam' ≠ 0) (hdh : o2sDet h ≠ 0) (hdg : o2sDet g ≠ 0)
    (hh : ∀ i j, (h i j).vars ⊆ Finset.univ.erase 3) (hg : ∀ i j, (g i j).vars ⊆ Finset.univ.erase 0)
    (hfac : ∀ i j, lam * matM aM bM cM dM i j = lam' * (h i 0 * g 0 j + h i 1 * g 1 j))
    (q : Fin 3) : o2sWr 3 (o2sRlog 1 g q) (o2sDet g) = 0 := by
  classical
  have hm0 : Injective o2mu0 := by decide
  have hm1 : Injective o2mu1 := by decide
  set num := o2num N0 D0 aM bM cM dM
  set den := o2den N0 D0 aM bM cM dM
  set Dd : Derivation K (MvPolynomial (Fin 11) K) (MvPolynomial (Fin 11) K) :=
    num • pderiv 0 - den • pderiv 2
  have hDd : ∀ f, Dd f = num * pderiv 0 f - den * pderiv 2 f := fun f ↦ by
    simp [Dd, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
  set H := o2Hp aM bM cM dM
  set M0 := o2Mr o2mu0 aM bM cM dM
  set M1 := o2Mr o2mu1 aM bM cM dM
  set h3 : Fin 2 → Fin 2 → MvPolynomial (Fin 11) K := fun a b ↦ rename o2mu0 (h a b)
  set g3 : Fin 2 → Fin 2 → MvPolynomial (Fin 11) K := fun a b ↦ rename o2mu0 (g a b)
  set h4 : Fin 2 → Fin 2 → MvPolynomial (Fin 11) K := fun a b ↦ rename o2mu1 (h a b)
  set g4 : Fin 2 → Fin 2 → MvPolynomial (Fin 11) K := fun a b ↦ rename o2mu1 (g a b)
  have hf0 : ∀ i j, rename o2mu0 lam * M0 i j = rename o2mu0 lam' * o2mm h3 g3 i j := by
    intro i j
    have := congrArg (rename o2mu0) (hfac i j)
    simpa [map_mul, map_add, o2mm, M0, o2Mr, h3, g3] using this
  have hf1 : ∀ i j, rename o2mu1 lam * M1 i j = rename o2mu1 lam' * o2mm h4 g4 i j := by
    intro i j
    have := congrArg (rename o2mu1) (hfac i j)
    simpa [map_mul, map_add, o2mm, M1, o2Mr, h4, g4] using this
  have hHm : ∀ i j, H i j = o2mm (o2adj M1) M0 i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [H, o2Hp, o2qH, o2mm, o2adj, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Fin.zero_eta, Fin.mk_one, M0, M1] <;> ring
  set Y : Fin 2 → Fin 2 → MvPolynomial (Fin 11) K := o2mm (o2adj h4) (o2mm h3 g3)
  set V : Fin 2 → Fin 2 → MvPolynomial (Fin 11) K := o2mm (o2adj g4) Y
  set c := rename o2mu1 lam * rename o2mu0 lam
  set c' := rename o2mu1 lam' * rename o2mu0 lam'
  have hc' : c' ≠ 0 := mul_ne_zero (fun h0 ↦ hl' (ren_inj hm1 h0)) (fun h0 ↦ hl' (ren_inj hm0 h0))
  have hHV : ∀ i j, c * H i j = c' * V i j := by
    intro i j
    rw [hHm, o2_scale_adjmul hf1 hf0, o2mm_adj_mm]
  -- `D`-Wronskians
  have hWH : ∀ i j k l, Dd (H i j) * H k l - H i j * Dd (H k l) = 0 := by
    intro i j k l
    rw [hDd, hDd]
    have := hU i j k l
    simp only [o2sWr] at this
    linear_combination this
  have hWV : ∀ i j k l, Dd (V i j) * V k l - V i j * Dd (V k l) = 0 := by
    intro i j k l
    have e1 := hHV i j
    have e2 := hHV k l
    have f1 := congrArg Dd e1
    have f2 := congrArg Dd e2
    simp only [Derivation.leibniz, smul_eq_mul] at f1 f2
    have key : c' ^ 2 * (Dd (V i j) * V k l - V i j * Dd (V k l)) = 0 := by
      linear_combination (Dd (H k l) * c + H k l * Dd c) * e1 - (Dd (H i j) * c + H i j * Dd c) * e2 -
        (V k l * c') * f1 + (V i j * c') * f2 + c ^ 2 * hWH i j k l
    exact (mul_eq_zero.mp key).resolve_left (pow_ne_zero 2 hc')
  -- determinants
  have hdg4 : o2qdet g4 ≠ 0 := by
    have : rename o2mu1 (o2sDet g) ≠ 0 := fun h0 ↦ hdg (ren_inj hm1 h0)
    simpa [o2qdet, o2sDet, g4, map_sub, map_mul] using this
  have hdY : o2qdet Y ≠ 0 := by
    rw [o2qdet_mm, o2qdet_adj, o2qdet_mm]
    have e3 : ∀ μ : Fin 4 → Fin 11, Injective μ → ∀ A : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K,
        o2sDet A ≠ 0 → o2qdet (fun a b ↦ rename μ (A a b)) ≠ 0 := by
      intro μ hμ A hA h0
      apply hA; apply ren_inj hμ
      simpa [o2qdet, o2sDet, map_sub, map_mul] using h0
    exact mul_ne_zero (e3 _ hm1 h hdh) (mul_ne_zero (e3 _ hm0 h hdh) (e3 _ hm0 g hdg))
  have hdV : o2qdet V ≠ 0 := by
    rw [o2qdet_mm, o2qdet_adj]; exact mul_ne_zero hdg4 hdY
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin 2, V a b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hdV (by simp only [o2qdet, hcon]; ring)
  -- the derivative of `V`
  have hDV : ∀ i j, Dd (V i j) = o2mm (o2adj (fun a b ↦ Dd (g4 a b))) Y i j +
      o2mm (o2adj g4) (fun a b ↦ Dd (Y a b)) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [V, o2mm, o2adj, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Derivation.leibniz,
      smul_eq_mul, map_add, map_neg] <;> ring
  have hE : ∀ i j, V a b * (o2mm (o2adj (fun a b ↦ Dd (g4 a b))) Y i j +
      o2mm (o2adj g4) (fun a b ↦ Dd (Y a b)) i j) - Dd (V a b) * o2mm (o2adj g4) Y i j = 0 := by
    intro i j
    have := hWV i j a b
    rw [hDV i j] at this
    linear_combination this
  have hcert := o2_tl_cert Y g4 (fun a b ↦ Dd (Y a b)) (fun a b ↦ Dd (g4 a b)) (V a b)
    (Dd (V a b)) hE q
  have hcert' := (mul_eq_zero.mp hcert).resolve_left hab
  -- `D g₄ = -den · ∂_{x₂} g₄`
  have hDg : ∀ a b, Dd (g4 a b) = -(den * rename o2mu1 (pderiv 1 (g a b))) := by
    intro a b
    rw [hDd]
    have h0 : pderiv 0 (g4 a b) = 0 := by
      simp only [g4]
      rw [pd_ren hm1 (s := 0) (i := 0) rfl, pderiv_eq_zero_of_notMem_vars (fun hm ↦ by
        simpa using hg a b hm), map_zero]
    rw [h0, show g4 a b = rename o2mu1 (g a b) from rfl, pd_ren hm1 (s := 2) (i := 1) rfl]
    ring
  have hRL : o2tlc (o2mm (fun a b ↦ Dd (g4 a b)) (o2adj g4)) q =
      -(den * rename o2mu1 (o2sRlog 1 g q)) := by
    simp only [hDg]
    fin_cases q <;> simp [o2tlc, o2mm, o2adj, o2sRlog, g4, map_sub, map_mul, map_add, map_neg] <;>
      ring
  rw [hRL] at hcert'
  -- free of `x₂₄`
  have hnum9 : (9 : Fin 11) ∉ num.vars := by
    simp only [num, o2num]
    exact n9_mul (n9_ren fun i _ ↦ by fin_cases i <;> decide)
      (n9_ren fun i _ ↦ by fin_cases i <;> decide)
  have hden9 : (9 : Fin 11) ∉ den.vars := by
    simp only [den, o2den, o2Q]
    have l9 : ∀ Q : MvPolynomial (Fin 4) K, (9 : Fin 11) ∉ (rename o2lo3 Q).vars := fun Q ↦
      n9_ren fun i _ ↦ by fin_cases i <;> decide
    have m9 : ∀ Q : MvPolynomial (Fin 4) K, (9 : Fin 11) ∉ (rename o2mid3 Q).vars := fun Q ↦
      n9_ren fun i _ ↦ by fin_cases i <;> decide
    refine n9_add (n9_mul (l9 _) (m9 _)) (n9_add (n9_add (n9_neg (n9_mul (m9 _) ?_))
      (n9_mul (n9_mul (m9 _) (l9 _)) (l9 _))) (n9_mul (m9 _) ?_))
    · rw [pow_two]; exact n9_mul (l9 _) (l9 _)
    · rw [pow_two]; exact n9_mul (l9 _) (l9 _)
  have hY9 : ∀ a b, (9 : Fin 11) ∉ (Y a b).vars := by
    have hh4 : ∀ a b, (9 : Fin 11) ∉ (h4 a b).vars := fun a b ↦ n9_ren fun i hi ↦ by
      have hi3 : i ≠ 3 := fun h0 ↦ by subst h0; simpa using hh a b hi
      fin_cases i <;> simp_all [o2mu1] <;> decide
    have h03 : ∀ A : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K, ∀ a b,
        (9 : Fin 11) ∉ (rename o2mu0 (A a b)).vars := fun A a b ↦
      n9_ren fun i _ ↦ by fin_cases i <;> decide
    exact n9_mm (n9_adj hh4) (n9_mm (h03 h) (h03 g))
  have hDY9 : ∀ a b, (9 : Fin 11) ∉ (Dd (Y a b)).vars := fun a b ↦ by
    rw [hDd]; exact n9_sub (n9_mul hnum9 (n9_pd _ (hY9 a b))) (n9_mul hden9 (n9_pd _ (hY9 a b)))
  have hT9 : pderiv 9 (o2tlc (o2mm (fun a b ↦ Dd (Y a b)) (o2adj Y)) q) = 0 :=
    pderiv_eq_zero_of_notMem_vars (n9_tlc (n9_mm hDY9 (n9_adj hY9)) q)
  have hdY9 : pderiv 9 (o2qdet Y) = 0 := pderiv_eq_zero_of_notMem_vars
    (n9_sub (n9_mul (hY9 _ _) (hY9 _ _)) (n9_mul (hY9 _ _) (hY9 _ _)))
  have hden9' : pderiv 9 den = 0 := pderiv_eq_zero_of_notMem_vars hden9
  -- differentiate along `x₂₄`
  set T := o2tlc (o2mm (fun a b ↦ Dd (Y a b)) (o2adj Y)) q
  set rl := rename o2mu1 (o2sRlog 1 g q)
  have hdg4' : o2qdet g4 = rename o2mu1 (o2sDet g) := by
    simp [o2qdet, o2sDet, g4, map_sub, map_mul]
  have e9 := congrArg (pderiv 9) hcert'
  simp only [Derivation.leibniz, smul_eq_mul, map_sub, map_neg, hT9, hdY9, hden9', mul_zero,
    zero_add, add_zero, map_zero] at e9
  have hfin : (o2qdet Y * den) * o2sWr 9 rl (o2qdet g4) = 0 := by
    simp only [o2sWr]
    linear_combination (o2qdet g4) * e9 - (pderiv 9 (o2qdet g4)) * hcert'
  have hwr9 := (mul_eq_zero.mp hfin).resolve_left (mul_ne_zero hdY hden)
  rw [hdg4'] at hwr9
  apply ren_inj hm1
  rw [show rename o2mu1 (o2sWr 3 (o2sRlog 1 g q) (o2sDet g)) = o2sWr 9 rl (rename o2mu1 (o2sDet g))
    by simp only [o2sWr, map_sub, map_mul, rl, pd_ren hm1 (s := 9) (i := 3) rfl]]
  exact hwr9

end

end IntegrableSystems.CubeType.O2DirectPhase3
