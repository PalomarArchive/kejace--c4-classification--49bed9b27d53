/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2Orbit2Refine
public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2CocycleStep

/-!
# O2 Direct-Proof Phase 3 — orbit 2: the transport always separates (lane P7)

`docs/conjectures/o2-direct-phase3.md` §6.5 (rewritten), Steps 6 and 7 and the assembly.

* **Step 6.** The factor lemma applied to `g` (Step 5) gives `g ∝ κ(Y₁, Y₂) · γ(Y₂, Y₃)`, hence
  `M ∝ m(Y₀, Y₁, Y₂) · γ(Y₂, Y₃)` (6.4).
* **Step 7** (`o2_wr_zero_of_mgamma`).  Then on `T₃(124)`, `T₄(123)` the common factor
  `γ(x₃₄, x₂₃₄)` cancels in `B° = (M₃ · adj M₄)ᵀ`, so `B°` and with it (Lemma 6.3) `H` are
  proportional to a matrix free of `x, x₂`: all `∂_x`-Wronskians of `H` vanish.
* **Assembly** (`e2Orbit2Sep`).  Case (A) of the dichotomy gives `SepTransport` (`o2_sep_of_wr`); in
  case (B) some `∂_x`-Wronskian of `H` is nonzero, and Steps 4–7 contradict it.

Hence `E2Orbit2Sep K`, `E2CocycleStep K` (`e2CocycleStep`) and `EscapeE2 → O2TriRankLE2`
(`o2TriRankLE2_of_escapeE2_direct`) are kernel-checked.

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

/-! ## §1. Algebra -/

section Mat

variable {R : Type*} [CommRing R]

private lemma scale_mmadj {A B A' B' : Fin 2 → Fin 2 → R} {l l' m m' : R}
    (hA : ∀ i j, l * A i j = l' * A' i j) (hB : ∀ i j, m * B i j = m' * B' i j) (i j : Fin 2) :
    (l * m) * o2mm A (o2adj B) i j = (l' * m') * o2mm A' (o2adj B') i j := by
  fin_cases j <;> simp only [o2mm, o2adj, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Fin.zero_eta, Fin.mk_one]
  · linear_combination (m * B 1 1) * hA i 0 + (l' * A' i 0) * hB 1 1 - (m * B 1 0) * hA i 1 -
      (l' * A' i 1) * hB 1 0
  · linear_combination -(m * B 0 1) * hA i 0 - (l' * A' i 0) * hB 0 1 + (m * B 0 0) * hA i 1 +
      (l' * A' i 1) * hB 0 0

private lemma qB_eq (A B : Fin 2 → Fin 2 → R) (i j : Fin 2) :
    o2qB A B i j = o2mm A (o2adj B) j i := by
  fin_cases i <;> fin_cases j <;> simp only [o2qB, o2mm, o2adj, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Fin.zero_eta, Fin.mk_one] <;> ring

private lemma mm_cancel (A B G : Fin 2 → Fin 2 → R) (i j : Fin 2) :
    o2mm (o2mm A G) (o2adj (o2mm B G)) i j = o2qdet G * o2mm A (o2adj B) i j := by
  fin_cases i <;> fin_cases j <;> simp only [o2qdet, o2mm, o2adj, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Fin.zero_eta, Fin.mk_one] <;> ring

end Mat

/-! ## §2. Step 7 -/

private lemma pd_m [Infinite K] (P : MvPolynomial (Fin 8) K) (c : Fin 8) {u : Fin 11}
    {Q : MvPolynomial (Fin 4) K} (hQ : Q.vars ⊆ Finset.univ.erase 3)
    (h0 : pderivFrac u (cubeRestrict P c (bilinMid e2Lo2 e2Hi2 0)) = 0)
    (h1 : pderivFrac u (cubeRestrict P c (bilinMid e2Lo2 e2Hi2 1)) = 0)
    (h2 : pderivFrac u (cubeRestrict P c (bilinMid e2Lo2 e2Hi2 2)) = 0) :
    pderivFrac u (aeval (cubeRestrict P c ∘ bilinMid e2Lo2 e2Hi2) Q) = 0 := by
  rw [pderivFrac_aeval, Fin.sum_univ_four]
  have h3 : pderiv 3 Q = 0 := pderiv_eq_zero_of_notMem_vars fun h ↦ by simpa using hQ h
  simp only [Function.comp, h0, h1, h2, h3, map_zero, mul_zero, zero_mul, add_zero]

private lemma pd_mid6 (P : MvPolynomial (Fin 8) K) {u : Fin 11} (hu : u = 0 ∨ u = 2) (s : Fin 4)
    (hs : s ≠ 3) : pderivFrac u (cubeRestrict P 6 (bilinMid e2Lo2 e2Hi2 s)) = 0 := by
  rcases hu with rfl | rfl <;> fin_cases s <;>
    first
    | exact absurd rfl hs
    | simp [cubeRestrict, cubeVertex, solCoord, bilinMid, e2Lo2, e2Hi2, pderivFrac_X]

private lemma pd_mid7 (P : MvPolynomial (Fin 8) K) {u : Fin 11} (hu : u = 0 ∨ u = 2) (s : Fin 4)
    (hs : s ≠ 3) : pderivFrac u (cubeRestrict P 7 (bilinMid e2Lo2 e2Hi2 s)) = 0 := by
  rcases hu with rfl | rfl <;> fin_cases s <;>
    first
    | exact absurd rfl hs
    | simp [cubeRestrict, cubeVertex, solCoord, bilinMid, e2Lo2, e2Hi2, pderivFrac_X]

/-- **Step 7.** If `λ M = λ' · m · γ` with `m` free of `Y₃` and `γ` free of `Y₀, Y₁`, all
`∂_x`- and `∂_{x₂}`-Wronskians of the entries of `H` vanish. -/
theorem o2_wr_zero_of_mgamma [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K}
    (hB : BilinWit e2Lo2 e2Hi2 P N0 D0 K0 aM bM cM dM)
    {m γ : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K} {lam lam' : MvPolynomial (Fin 4) K}
    (hl : lam ≠ 0) (hm : ∀ i j, (m i j).vars ⊆ Finset.univ.erase 3)
    (hγ : ∀ i j, (γ i j).vars ⊆ (Finset.univ.erase 0).erase 1)
    (hfac : ∀ i j, lam * matM aM bM cM dM i j = lam' * o2mm m γ i j)
    (u : Fin 11) (hu : u = 0 ∨ u = 2) (i j k l : Fin 2) :
    o2sWr u (o2Hp aM bM cM dM i j) (o2Hp aM bM cM dM k l) = 0 := by
  have : Infinite K := IsAlgClosed.instInfinite
  apply toRat_injective
  rw [toRat_zero, o2sWr, toRat_sub, toRat_mul, toRat_mul, ← pderivFrac_toRat, ← pderivFrac_toRat,
    toRat_o2Hp P, toRat_o2Hp P]
  set H := o2qH (o2evM P aM bM cM dM 0) (o2evM P aM bM cM dM 1)
  set B : Fin 2 → Fin 2 → RatF (Fin 11) K := fun a b ↦ aeval (o2Pt P) (cocB aM bM cM dM a b)
  have hrat : ∀ a b c d, B a b * H c d = B c d * H a b := fun a b c d ↦
    o2Lemma63 hirr hMA hvars hGA hB a b c d
  have hdetB : B 0 0 * B 1 1 - B 0 1 * B 1 0 ≠ 0 := by
    have e : B 0 0 * B 1 1 - B 0 1 * B 1 0 =
        o2qdet (o2evM P aM bM cM dM 7) * o2qdet (o2evM P aM bM cM dM 6) := by
      simp only [B, o2_hBe, o2qB, o2qdet, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
      ring
    rw [e]
    exact mul_ne_zero (o2_det_ne hirr hMA hvars hGA hB 7) (o2_det_ne hirr hMA hvars hGA hB 6)
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin 2, B a b ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hdetB (by rw [hc 0 0, hc 0 1]; ring)
  set t := H a b / B a b
  have hH : ∀ c d, H c d = t * B c d := fun c d ↦ by
    simp only [t]; field_simp; linear_combination (hrat c d a b).symm
  -- the factorisation on `T₃(124)` and `T₄(123)`
  set v6 := cubeRestrict P 6 ∘ bilinMid e2Lo2 e2Hi2
  set v7 := cubeRestrict P 7 ∘ bilinMid e2Lo2 e2Hi2
  set m6 : Fin 2 → Fin 2 → RatF (Fin 11) K := fun a b ↦ aeval v6 (m a b)
  set m7 : Fin 2 → Fin 2 → RatF (Fin 11) K := fun a b ↦ aeval v7 (m a b)
  set g6 : Fin 2 → Fin 2 → RatF (Fin 11) K := fun a b ↦ aeval v6 (γ a b)
  have hγ67 : ∀ a b, aeval v7 (γ a b) = g6 a b := by
    intro a b
    refine aeval_congr_vars fun s hs ↦ ?_
    have hs' := hγ a b hs
    have : s = 2 ∨ s = 3 := by fin_cases s <;> simp_all
    rcases this with rfl | rfl <;> rfl
  have e6 : ∀ a b, aeval v6 lam * o2evM P aM bM cM dM 6 a b = aeval v6 lam' * o2mm m6 g6 a b := by
    intro a b
    have := congrArg (aeval v6) (hfac a b)
    simpa [map_mul, map_add, o2mm, m6, g6, o2evM, o2evc] using this
  have e7 : ∀ a b, aeval v7 lam * o2evM P aM bM cM dM 7 a b = aeval v7 lam' * o2mm m7 g6 a b := by
    intro a b
    have := congrArg (aeval v7) (hfac a b)
    simp only [map_mul, map_add, o2mm] at this
    simpa [o2mm, m7, ← hγ67, o2evM, o2evc] using this
  have hl6 : aeval v6 lam ≠ 0 :=
    o2evc_ne_zero hirr hMA hvars hGA 6 (by decide) (s := 1) (by decide) hl
  have hl7 : aeval v7 lam ≠ 0 :=
    o2evc_ne_zero hirr hMA hvars hGA 7 (by decide) (s := 1) (by decide) hl
  set W := o2mm m6 (o2adj m7)
  have hBW : ∀ c d, (aeval v6 lam * aeval v7 lam) * B c d =
      (aeval v6 lam' * aeval v7 lam' * o2qdet g6) * W d c := by
    intro c d
    simp only [B]
    rw [o2_hBe, qB_eq, scale_mmadj e6 e7, mm_cancel]
    ring
  set σ := t * (aeval v6 lam' * aeval v7 lam' * o2qdet g6) / (aeval v6 lam * aeval v7 lam)
  have hHW : ∀ c d, H c d = σ * W d c := by
    intro c d
    rw [hH c d]
    simp only [σ]
    field_simp
    linear_combination t * hBW c d
  -- `W` is free of `x, x₂`
  have hpd6 : ∀ s : Fin 4, s ≠ 3 → pderivFrac u (cubeRestrict P 6 (bilinMid e2Lo2 e2Hi2 s)) = 0 :=
    pd_mid6 P hu
  have hpd7 : ∀ s : Fin 4, s ≠ 3 → pderivFrac u (cubeRestrict P 7 (bilinMid e2Lo2 e2Hi2 s)) = 0 :=
    pd_mid7 P hu
  have hm6 : ∀ a b, pderivFrac u (m6 a b) = 0 := fun a b ↦
    pd_m P 6 (hm a b) (hpd6 0 (by decide)) (hpd6 1 (by decide)) (hpd6 2 (by decide))
  have hm7 : ∀ a b, pderivFrac u (m7 a b) = 0 := fun a b ↦
    pd_m P 7 (hm a b) (hpd7 0 (by decide)) (hpd7 1 (by decide)) (hpd7 2 (by decide))
  have hW : ∀ c d, pderivFrac u (W c d) = 0 := by
    intro c d
    fin_cases c <;> fin_cases d <;> simp only [W, o2mm, o2adj, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Fin.zero_eta, Fin.mk_one, pderivFrac_add,
      pderivFrac_mul, pderivFrac_neg, hm6, hm7] <;> ring
  rw [hHW i j, hHW k l, pderivFrac_mul, pderivFrac_mul, hW, hW]
  ring

/-! ## §3. Assembly -/

/-- **Orbit-2 separation** (kernel-checked): the bilinear representation for
`(0,2,1,4) | (3,6,5,7)` always has separated transport. -/
theorem e2Orbit2Sep [IsAlgClosed K] [CharZero K] : E2Orbit2Sep K := by
  intro P N0 D0 K0 aM bM cM dM hirr hMA hvars hGA hB
  have : Infinite K := IsAlgClosed.instInfinite
  by_cases hA : ∀ i j k l, o2sWr 0 (o2Hp aM bM cM dM i j) (o2Hp aM bM cM dM k l) = 0 ∧
      o2sWr 2 (o2Hp aM bM cM dM i j) (o2Hp aM bM cM dM k l) = 0
  · exact o2_sep_of_wr hB.hdet hA
  exfalso
  have hden := o2den_ne_zero hirr hMA hvars hGA hB
  have hU := o2_universal hirr hMA hvars hGA hB
  obtain ⟨i, j, k, l, hne⟩ : ∃ i j k l : Fin 2,
      o2sWr 0 (o2Hp aM bM cM dM i j) (o2Hp aM bM cM dM k l) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hA
    intro i j k l
    refine ⟨hc i j k l, ?_⟩
    have := hU i j k l
    rw [hc i j k l, mul_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hden
  -- Step 4
  obtain ⟨c, g, lam, lam', hl, hl', hdh, hdg, hgv, hfac⟩ := o2_factorH hirr hMA hvars hGA hB hne
  have hhv : ∀ a b, (o2sSpec 3 c (matM aM bM cM dM a b)).vars ⊆ Finset.univ.erase 3 := fun a b ↦
    (vars_o2sSpec 3 c _).trans (Finset.erase_subset_erase _ (Finset.subset_univ _))
  -- Step 5
  have hWg := o2_refine hden hU hl hl' hdh hdg hhv hgv hfac
  -- Step 6
  obtain ⟨c2, γ, lam2, lam2', hl2, hl2', -, -, hγv, hfac2⟩ :=
    o2s_factor_of_rlog (s := 1) (t := 3) (by decide) hgv hdg hWg
  set κ : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K := fun a b ↦ o2sSpec 3 c2 (g a b)
  set h : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K := fun a b ↦ o2sSpec 3 c (matM aM bM cM dM a b)
  have hmv : ∀ a b, (o2mm h κ a b).vars ⊆ Finset.univ.erase 3 := by
    have hκ : ∀ a b, (κ a b).vars ⊆ Finset.univ.erase 3 := fun a b ↦
      (vars_o2sSpec 3 c2 _).trans (Finset.erase_subset_erase _ (Finset.subset_univ _))
    intro a b
    exact (vars_add_subset _ _).trans (Finset.union_subset
      ((vars_mul _ _).trans (Finset.union_subset (hhv _ _) (hκ _ _)))
      ((vars_mul _ _).trans (Finset.union_subset (hhv _ _) (hκ _ _))))
  have hfac3 : ∀ a b, (lam * lam2) * matM aM bM cM dM a b =
      (lam' * lam2') * o2mm (o2mm h κ) γ a b := by
    intro a b
    have e := hfac a b
    have f0 := hfac2 0 b
    have f1 := hfac2 1 b
    simp only [o2mm]
    linear_combination lam2 * e + (lam' * h a 0) * f0 + (lam' * h a 1) * f1
  -- Step 7
  exact hne (o2_wr_zero_of_mgamma hirr hMA hvars hGA hB (mul_ne_zero hl hl2) hmv hγv hfac3 0
    (Or.inl rfl) i j k l)

/-- **`E2CocycleStep K`** (kernel-checked). -/
theorem e2CocycleStep [IsAlgClosed K] [CharZero K] : E2CocycleStep K :=
  e2CocycleStep_of_orbit2Sep e2Orbit2Sep

/-- **`EscapeE2 P → O2TriRankLE2 P`** (kernel-checked, no open hypothesis). -/
theorem o2TriRankLE2_of_escapeE2_direct [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hE : EscapeE2 P) : O2TriRankLE2 P :=
  o2TriRankLE2_of_escapeE2_of_orbit2Sep e2Orbit2Sep hirr hMA hvars hGA hE

end

end IntegrableSystems.CubeType.O2DirectPhase3
