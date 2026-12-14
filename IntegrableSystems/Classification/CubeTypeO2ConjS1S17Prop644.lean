module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16Sigma
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17Q5
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm631TowerProof

/-!
# S1.7, Proposition 64.4 (`Prop64_4K`, O2F-82): the `κ`-branch

Jet tower `docs/conjectures/o2-jet-tower.md` §64, Proposition 64.4.

Proves **`prop64_4K`** (`Prop64_4K`): in `E₄` with `λ_s = 0` (`s ∈ {4, 5, 6}`), `e = φ(a₂)` nonconstant,
`R_a = λ_a · (X₇ − φ′(a₂) X_s − κ_a (X_p − X_q))` generically and `κ = 0` on upper points, we have `κ ≡ 0`.

## Proof outline
1. `j = 2` (`s = 6`) reduces to `j = 0` (`s = 4`) via `σ₂ = Symmetry.gen 2` (`S16Setting.sigma`).
2. For `j ∈ {0, 1}` (`(s; r, t; p, q, o) = (4; 5, 6; 1, 2, 3)` or `(5; 4, 6; 1, 3, 2)`):
   - By `lemma56_5Mob` and `t631_affine_rep`, `eD = cd0 + cd1 X₂`, `eN = cn0 + cn1 X₂`, `cn0*cd1 - cn1*cd0 ≠ 0`.
   - `W = γ(X_s) R − ∂₇R · (γ(X_s) X₇ + δ(X_s))` decomposes via Taylor splits as
     `W = (X_p − X_q)(X_r − X_t) · k + (X_r − X_s)(X_t − X_s) · w`
     with `k.vars ⊆ {0, o, s}`, `k.degreeOf o ≤ 1`, `w.vars ⊆ {0, 1, 2, 3}`, `w` vanishing on the diagonal,
     `k(a₀, a₁, a₂) = −γ(a₂) κ_a λ_r(a)` generically, and `k(a₁, a₂, φ(a₂)) = 0` generically.
   - On `t631z a₀ a₁ a₂ ξ₀` for a single explicit constant vector `ξ₀`:
     all four lower cubes have `W = 0` identically (`y_c = φ(x_{s(c)})` exactly),
     both `up-1` and `up-2` have `(Y_r − Y_s)(Y_t − Y_s) = 0` identically,
     `up-2` has `k = 0` identically (`W(up-2) = 0`), while `W(up-1) · A(up-2)` has leading `ε⁴` coefficient
     proportional to `lamUp r · φ′(a₂)² · (∂_o k)(a₁, a₂, φ(a₂))`.
   - `family_cross_dom` forces `(∂_o k)(a₁, a₂, φ(a₂)) = 0` generically. Since `k = X_o · kB + kA` with
     `kA, kB` in `(X₀, X_s)` only and `φ` nonconstant, `kB = 0`, then `kA = 0`, so `k = 0` and `κ ≡ 0`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2ConjSInfra O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

local notation "M8" => idealOfVars (Fin 8) K
local notation "PC" => (PowerSeries.C : K →+* PowerSeries K)
local notation "PX" => (PowerSeries.X : PowerSeries K)
local notation "PCC" => (PowerSeries.constantCoeff : PowerSeries K →+* K)
local notation "σ₂" => Symmetry.gen 2

/-! ## Step 1: Decomposition of `W` in the `κ`-branch -/

section WDecomp

variable [CharZero K]

/-- The 6-tuple `(s, r, t, p, q, o)` for `j = 0` (`s = 4`) and `j = 1` (`s = 5`). -/
private structure KIdx where
  s : Fin 8
  r : Fin 8
  t : Fin 8
  p : Fin 8
  q : Fin 8
  o : Fin 8
  hs : s ∈ ({4, 5, 6} : Finset (Fin 8))
  hslot : Slot3 r t s
  hpqo : (p = 1 ∧ q = 2 ∧ o = 3) ∨ (p = 1 ∧ q = 3 ∧ o = 2)
  hl2 : (s = 4 ∧ r = 5 ∧ t = 6) ∨ (s = 5 ∧ r = 4 ∧ t = 6)
  hcfg : (s = 4 ∧ r = 5 ∧ t = 6 ∧ p = 1 ∧ q = 2 ∧ o = 3) ∨
    (s = 5 ∧ r = 4 ∧ t = 6 ∧ p = 1 ∧ q = 3 ∧ o = 2)

private def kIdx0 : KIdx where
  s := 4; r := 5; t := 6; p := 1; q := 2; o := 3
  hs := by decide
  hslot := Or.inl ⟨rfl, rfl, rfl⟩
  hpqo := Or.inl ⟨rfl, rfl, rfl⟩
  hl2 := Or.inl ⟨rfl, rfl, rfl⟩
  hcfg := Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private def kIdx1 : KIdx where
  s := 5; r := 4; t := 6; p := 1; q := 3; o := 2
  hs := by decide
  hslot := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  hpqo := Or.inr ⟨rfl, rfl, rfl⟩
  hl2 := Or.inr ⟨rfl, rfl, rfl⟩
  hcfg := Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private def sbK (i c : Fin 8) (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  zs i P + X c * pderiv i P

private theorem aff_addK {k : Fin 8} {P Q : MvPolynomial (Fin 8) K} (hP : Aff k P) (hQ : Aff k Q) :
    Aff k (P + Q) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hP
  obtain ⟨c, d, hc, hd, rfl⟩ := hQ
  exact ⟨a + c, b + d, notMem_vars_add ha hc, notMem_vars_add hb hd, by ring⟩

private theorem sbK_eq {i c : Fin 8} {P : MvPolynomial (Fin 8) K} (h : Aff i P) :
    P = (X i - X c) * pderiv i P + sbK i c P := by
  rw [sbK]; linear_combination h.eq.1

private theorem sbK_self {i c : Fin 8} (hic : i ≠ c) {P : MvPolynomial (Fin 8) K} (h : Aff i P) :
    i ∉ (sbK i c P).vars :=
  notMem_vars_add (notMem_vars_zs_self i P) (notMem_vars_X_mul hic h.eq.2)

private theorem sbK_free {i c k : Fin 8} (hkc : k ≠ c) {P : MvPolynomial (Fin 8) K}
    (h : k ∉ P.vars) : k ∉ (sbK i c P).vars :=
  notMem_vars_add (notMem_vars_zs h) (notMem_vars_X_mul hkc (notMem_vars_pderiv i h))

private theorem sbK_aff {i c k : Fin 8} (hik : i ≠ k) (hck : c ≠ k) {P : MvPolynomial (Fin 8) K}
    (h : Aff k P) : Aff k (sbK i c P) :=
  aff_addK (aff_zs hik h) (aff_X_mul hck (aff_pderiv i h))

private theorem tauB_subK {I : KIdx} :
    tauB 4 5 6 (X I.r - X I.s : MvPolynomial (Fin 8) K) = 0 ∧
    tauB 4 5 6 (X I.t - X I.s : MvPolynomial (Fin 8) K) = 0 := by
  rcases I.hl2 with ⟨hs, hr, ht⟩ | ⟨hs, hr, ht⟩ <;> simp [hs, hr, ht, tauB, Function.update]

private theorem rename_tauB_K {I : KIdx} {P : MvPolynomial (Fin 8) K}
    (hr : I.r ∉ P.vars) (ht : I.t ∉ P.vars) :
    rename (Equiv.swap (6 : Fin 8) I.s) (tauB 4 5 6 P) = P := by
  have := hom_congr_vars
    (f₁ := ((rename (Equiv.swap (6 : Fin 8) I.s)).comp (tauB 4 5 6) :
      MvPolynomial (Fin 8) K →ₐ[K] _).toRingHom)
    (f₂ := RingHom.id _) (p₁ := P) (p₂ := P) (RingHom.ext fun r ↦ by simp)
    (fun u hu _ ↦ by
      have hur : u ≠ I.r := fun e ↦ hr (e ▸ hu)
      have hut : u ≠ I.t := fun e ↦ ht (e ▸ hu)
      rcases I.hl2 with ⟨hs, hr', ht'⟩ | ⟨hs, hr', ht'⟩ <;>
        (rw [hr'] at hur; rw [ht'] at hut; rw [hs]; revert hur hut; fin_cases u <;>
          simp [tauB, Function.update, Equiv.swap_apply_def])) rfl
  simpa using this

private theorem untangleK {I : KIdx} {P : MvPolynomial (Fin 8) K}
    (hr : I.r ∉ P.vars) (ht : I.t ∉ P.vars) (hP : tauB 1 2 3 (tauB 4 5 6 P) = 0) :
    tauB 1 2 3 P = 0 := by
  have hcomm : tauB 1 2 3 (rename (Equiv.swap (6 : Fin 8) I.s) (tauB 4 5 6 P)) =
      rename (Equiv.swap (6 : Fin 8) I.s) (tauB 1 2 3 (tauB 4 5 6 P)) := by
    have key : ((tauB 1 2 3).comp (rename (Equiv.swap (6 : Fin 8) I.s)) :
        MvPolynomial (Fin 8) K →ₐ[K] _) =
        (rename (Equiv.swap (6 : Fin 8) I.s)).comp (tauB 1 2 3) := by
      apply MvPolynomial.algHom_ext; intro u
      rcases I.hl2 with ⟨hs, _, _⟩ | ⟨hs, _, _⟩ <;>
        (rw [hs]; fin_cases u <;> simp [tauB, Function.update, Equiv.swap_apply_def])
    exact AlgHom.congr_fun key (tauB 4 5 6 P)
  rw [rename_tauB_K hr ht, hP, map_zero] at hcomm
  exact hcomm

private theorem eq_zero_of_tauB123_free {P : MvPolynomial (Fin 8) K} {q : Fin 8}
    (hq : q = 2 ∨ q = 3) (h1 : (1 : Fin 8) ∉ P.vars)
    (hoth : (if q = 2 then (3 : Fin 8) else 2) ∉ P.vars)
    (h0 : tauB 1 2 3 P = 0) : P = 0 := by
  have hren : rename (Equiv.swap (3 : Fin 8) q) (tauB 1 2 3 P) = P := by
    have := hom_congr_vars
      (f₁ := ((rename (Equiv.swap (3 : Fin 8) q)).comp (tauB 1 2 3) :
        MvPolynomial (Fin 8) K →ₐ[K] _).toRingHom)
      (f₂ := RingHom.id _) (p₁ := P) (p₂ := P) (RingHom.ext fun r ↦ by simp)
      (fun u hu _ ↦ by
        have hu1 : u ≠ 1 := fun e ↦ h1 (e ▸ hu)
        rcases hq with rfl | rfl
        · have hu3 : u ≠ 3 := fun e ↦ hoth (by simpa using e ▸ hu)
          revert hu1 hu3; fin_cases u <;> simp [tauB, Function.update, Equiv.swap_apply_def]
        · have hu2 : u ≠ 2 := fun e ↦ hoth (by simpa using e ▸ hu)
          revert hu1 hu2; fin_cases u <;> simp [tauB, Function.update, Equiv.swap_apply_def]) rfl
    simpa using this
  rw [← hren, h0, map_zero]

private theorem degreeOf_sub_X_K {i c : Fin 8} (hic : i ≠ c) :
    (X i - X c : MvPolynomial (Fin 8) K).degreeOf c = 1 := by
  apply le_antisymm
  · exact (degreeOf_le_totalDegree _ _).trans ((totalDegree_sub _ _).trans (by simp))
  · have hc : (X i - X c : MvPolynomial (Fin 8) K).coeff (Finsupp.single c 1) = -1 := by
      rw [coeff_sub, coeff_X, coeff_X]; simp [Finsupp.single_left_inj, hic]
    have hm : Finsupp.single c 1 ∈ (X i - X c : MvPolynomial (Fin 8) K).support := by
      rw [mem_support_iff, hc]; simp
    simpa using monomial_le_degreeOf c hm

private theorem sub_X_ne_zero_K {i c : Fin 8} (hic : i ≠ c) :
    (X i - X c : MvPolynomial (Fin 8) K) ≠ 0 :=
  fun h ↦ by have := degreeOf_sub_X_K (K := K) hic; rw [h, degreeOf_zero] at this; omega

/-- **Algebraic decomposition of `W`** in the `κ`-branch:
`W = (X_p − X_q)(X_r − X_t)·k + (X_r − X_s)(X_t − X_s)·w` with `k` in `{0, o, s}`, `k.degreeOf o ≤ 1`,
`w` in `{0, 1, 2, 3}`, and `tauB 1 2 3 w = 0`. -/
private theorem w_kappa_decomp {I : KIdx} {W : MvPolynomial (Fin 8) K}
    (h7 : (7 : Fin 8) ∉ W.vars)
    (haff : ∀ v : Fin 8, v ≠ I.s → v ≠ 7 → Aff v W)
    (hs2 : W.degreeOf I.s ≤ 2)
    (H0 : tauB 1 2 3 (tauB 4 5 6 W) = 0)
    (H1 : ∀ k, tauB 1 2 3 (tauB 4 5 6 (pderiv k W)) = 0)
    (Hrt : ∀ k : Fin 8, k = 1 ∨ k = 2 →
      tauB 1 2 3 (tauB 4 5 6 (pderiv k (pderiv I.r W + pderiv I.t W))) = 0)
    (Hro : tauB 1 2 3 (tauB 4 5 6 (pderiv I.o (pderiv I.r W))) = 0)
    (H2rt : tauB 1 2 3 (tauB 4 5 6 (pderiv I.r (pderiv I.t W))) = 0) :
    ∃ k w : MvPolynomial (Fin 8) K,
      (∀ v ∈ k.vars, v = 0 ∨ v = I.o ∨ v = I.s) ∧
      k.degreeOf I.o ≤ 1 ∧
      (∀ v : Fin 8, 3 < v → v ∉ w.vars) ∧
      tauB 1 2 3 w = 0 ∧
      W = (X I.p - X I.q) * (X I.r - X I.t) * k + (X I.r - X I.s) * (X I.t - X I.s) * w := by
  have hne : I.r ≠ I.t ∧ I.r ≠ I.s ∧ I.t ≠ I.s ∧ I.r ≠ 7 ∧ I.t ≠ 7 ∧ I.s ≠ 7 ∧
      I.r ≠ 1 ∧ I.r ≠ 2 ∧ I.r ≠ 3 ∧ I.t ≠ 1 ∧ I.t ≠ 2 ∧ I.t ≠ 3 ∧
      I.s ≠ 1 ∧ I.s ≠ 2 ∧ I.s ≠ 3 ∧
      I.p ≠ I.q ∧ I.p ≠ I.o ∧ I.q ≠ I.o ∧ I.p = 1 ∧ (I.q = 2 ∨ I.q = 3) ∧
      I.o = (if I.q = 2 then 3 else 2) ∧ I.o ≠ I.r ∧ I.o ≠ I.t ∧ I.o ≠ I.s ∧
      I.p ≠ I.r ∧ I.p ≠ I.t ∧ I.p ≠ I.s ∧ I.q ≠ I.r ∧ I.q ≠ I.t ∧ I.q ≠ I.s := by
    rcases I.hl2 with ⟨hs, hr, ht⟩ | ⟨hs, hr, ht⟩ <;>
      rcases I.hpqo with ⟨hp, hq, ho⟩ | ⟨hp, hq, ho⟩ <;>
      simp [hs, hr, ht, hp, hq, ho]
  obtain ⟨hrt, hrs, hts, hr7, ht7, hs7, hr1, hr2, hr3, ht1, ht2, ht3, hs1, hs2', hs3,
    hpq, hpo, hqo, hp1, hq23, hoq, hor, hot, hos, hpr, hpt, hps, hqr, hqt, hqs⟩ := hne
  have hAr : Aff I.r W := haff I.r hrs hr7
  have hAt : Aff I.t W := haff I.t hts ht7
  have hA1 : Aff 1 W := haff 1 hs1.symm (by decide)
  have hA2 : Aff 2 W := haff 2 hs2'.symm (by decide)
  have hA3 : Aff 3 W := haff 3 hs3.symm (by decide)
  -- Taylor split `W` in `X_r, X_t` around `X_s`
  set P := pderiv I.r W with hP
  set Q := sbK I.r I.s W with hQ
  have eW : W = (X I.r - X I.s) * P + Q := sbK_eq hAr
  have hPr : I.r ∉ P.vars := hAr.eq.2
  have hQr : I.r ∉ Q.vars := sbK_self hrs hAr
  have hPt : Aff I.t P := aff_pderiv I.r hAt
  have hQt : Aff I.t Q := sbK_aff hrt hts.symm hAt
  set P1 := pderiv I.t P with hP1
  set P0 := sbK I.t I.s P with hP0
  set Q1 := pderiv I.t Q with hQ1
  set Q0 := sbK I.t I.s Q with hQ0
  have eP : P = (X I.t - X I.s) * P1 + P0 := sbK_eq hPt
  have eQ : Q = (X I.t - X I.s) * Q1 + Q0 := sbK_eq hQt
  have fP1r : I.r ∉ P1.vars := notMem_vars_pderiv I.t hPr
  have fP1t : I.t ∉ P1.vars := hPt.eq.2
  have fP0r : I.r ∉ P0.vars := sbK_free hrs hPr
  have fP0t : I.t ∉ P0.vars := sbK_self hts hPt
  have fQ1r : I.r ∉ Q1.vars := notMem_vars_pderiv I.t hQr
  have fQ1t : I.t ∉ Q1.vars := hQt.eq.2
  have fQ0r : I.r ∉ Q0.vars := sbK_free hrs hQr
  have fQ0t : I.t ∉ Q0.vars := sbK_self hts hQt
  have aff3 : ∀ v : Fin 8, I.r ≠ v → I.t ≠ v → I.s ≠ v → Aff v W →
      Aff v P0 ∧ Aff v Q1 ∧ Aff v Q0 := fun v hrv htv hsv hv ↦
    ⟨sbK_aff htv hsv (aff_pderiv I.r hv), aff_pderiv I.t (sbK_aff hrv hsv hv),
      sbK_aff htv hsv (sbK_aff hrv hsv hv)⟩
  obtain ⟨a1P0, a1Q1, a1Q0⟩ := aff3 1 hr1 ht1 hs1 hA1
  obtain ⟨a2P0, a2Q1, a2Q0⟩ := aff3 2 hr2 ht2 hs2' hA2
  obtain ⟨a3P0, a3Q1, a3Q0⟩ := aff3 3 hr3 ht3 hs3 hA3
  obtain ⟨t1, t2⟩ := tauB_subK (K := K) (I := I)
  have coll : ∀ F u v d : MvPolynomial (Fin 8) K,
      F = (X I.r - X I.s) * u + (X I.t - X I.s) * v + d → tauB 4 5 6 F = tauB 4 5 6 d := by
    intro F u v d hF; rw [hF]; simp only [map_add, map_mul, t1, t2, zero_mul, zero_add]
  have hk : ∀ (F u v d : MvPolynomial (Fin 8) K) (m : Fin 8),
      m ≠ I.r → m ≠ I.t → m ≠ I.s →
      F = (X I.r - X I.s) * u + (X I.t - X I.s) * v + d →
      pderiv m F = (X I.r - X I.s) * pderiv m u + (X I.t - X I.s) * pderiv m v + pderiv m d := by
    intro F u v d m hmr hmt hms hF
    rw [hF]
    simp only [map_add, map_sub, pderiv_mul, pderiv_X_of_ne hmr.symm, pderiv_X_of_ne hmt.symm,
      pderiv_X_of_ne hms.symm, sub_self, zero_mul, zero_add]
  -- `Q0 = 0`
  have dW : W = (X I.r - X I.s) * P + (X I.t - X I.s) * Q1 + Q0 := by rw [eW, eQ]; ring
  have zQ0 : Q0 = 0 := by
    have h0 := H0; rw [coll _ _ _ _ dW] at h0
    have h1 := H1 1; rw [coll _ _ _ _ (hk _ _ _ _ 1 hr1.symm ht1.symm hs1.symm dW)] at h1
    have h2 := H1 2; rw [coll _ _ _ _ (hk _ _ _ _ 2 hr2.symm ht2.symm hs2'.symm dW)] at h2
    exact block_zero (i := 1) (j := 2) (c := 3) (by decide) (by decide) (by decide) a1Q0 a2Q0 a3Q0
      (untangleK fQ0r fQ0t h0) (untangleK (notMem_vars_pderiv 1 fQ0r) (notMem_vars_pderiv 1 fQ0t) h1)
      (untangleK (notMem_vars_pderiv 2 fQ0r) (notMem_vars_pderiv 2 fQ0t) h2)
  -- `P0 + Q1 = 0` from `pderiv r W + pderiv t W`
  have dRt : pderiv I.r W + pderiv I.t W =
      (X I.r - X I.s) * P1 + (X I.t - X I.s) * P1 + (P0 + Q1) := by
    have htW : pderiv I.t W = (X I.r - X I.s) * P1 + Q1 := by
      conv_lhs => rw [eW]
      rw [map_add, pderiv_mul, map_sub, pderiv_X_of_ne hrt, pderiv_X_of_ne hts.symm]
      rw [← hP1, ← hQ1]; ring
    rw [← hP, eP, htW]; ring
  have zPQ : P0 + Q1 = 0 := by
    have h0 : tauB 1 2 3 (tauB 4 5 6 (pderiv I.r W + pderiv I.t W)) = 0 := by
      rw [map_add, map_add, H1 I.r, H1 I.t, add_zero]
    rw [coll _ _ _ _ dRt] at h0
    have h1 := Hrt 1 (Or.inl rfl)
    rw [coll _ _ _ _ (hk _ _ _ _ 1 hr1.symm ht1.symm hs1.symm dRt)] at h1
    have h2 := Hrt 2 (Or.inr rfl)
    rw [coll _ _ _ _ (hk _ _ _ _ 2 hr2.symm ht2.symm hs2'.symm dRt)] at h2
    have fPQr : I.r ∉ (P0 + Q1).vars := notMem_vars_add fP0r fQ1r
    have fPQt : I.t ∉ (P0 + Q1).vars := notMem_vars_add fP0t fQ1t
    exact block_zero (i := 1) (j := 2) (c := 3) (by decide) (by decide) (by decide)
      (aff_addK a1P0 a1Q1) (aff_addK a2P0 a2Q1) (aff_addK a3P0 a3Q1)
      (untangleK fPQr fPQt h0) (untangleK (notMem_vars_pderiv 1 fPQr) (notMem_vars_pderiv 1 fPQt) h1)
      (untangleK (notMem_vars_pderiv 2 fPQr) (notMem_vars_pderiv 2 fPQt) h2)
  have hQ1eq : Q1 = -P0 := eq_neg_of_add_eq_zero_right zPQ
  have eW1 : W = (X I.r - X I.t) * P0 + (X I.r - X I.s) * (X I.t - X I.s) * P1 := by
    rw [eW, eP, eQ, zQ0, hQ1eq]; ring
  -- `s ∉ P1.vars` from `zs r (zs t W) = X_s ^ 2 * P1`
  have hzs : zs I.r (zs I.t W) = X I.s ^ 2 * P1 := by
    have h1 : zs I.t W = (X I.r) * P0 + (X I.r - X I.s) * (-X I.s) * P1 := by
      rw [eW1]
      simp only [zs, map_add, map_mul, map_sub, aeval_X, Function.update_self,
        Function.update_of_ne hrt, Function.update_of_ne hts.symm]
      have hzP0 : aeval (update X I.t 0) P0 = P0 := by
        rw [aeval_update_of_notMem fP0t X 0 (X I.t), update_eq_self, aeval_X_left_apply]
      have hzP1 : aeval (update X I.t 0) P1 = P1 := by
        rw [aeval_update_of_notMem fP1t X 0 (X I.t), update_eq_self, aeval_X_left_apply]
      rw [hzP0, hzP1]; ring
    rw [h1]
    simp only [zs, map_add, map_mul, map_sub, map_neg, aeval_X, Function.update_self,
      Function.update_of_ne hrs.symm]
    have hzP0 : aeval (update X I.r 0) P0 = P0 := by
      rw [aeval_update_of_notMem fP0r X 0 (X I.r), update_eq_self, aeval_X_left_apply]
    have hzP1 : aeval (update X I.r 0) P1 = P1 := by
      rw [aeval_update_of_notMem fP1r X 0 (X I.r), update_eq_self, aeval_X_left_apply]
    rw [hzP0, hzP1]; ring
  have fP1s : I.s ∉ P1.vars := by
    by_cases hz : P1 = 0
    · rw [hz]; simp
    · have hxs : (X I.s ^ 2 : MvPolynomial (Fin 8) K) ≠ 0 := pow_ne_zero 2 (X_ne_zero I.s)
      have hd := degreeOf_mul_eq (n := I.s) hxs hz
      rw [← hzs] at hd
      have hds : (zs I.r (zs I.t W)).degreeOf I.s ≤ 2 := by
        have hle : ∀ (u : Fin 8) (F : MvPolynomial (Fin 8) K), u ≠ I.s →
            (zs u F).degreeOf I.s ≤ F.degreeOf I.s := by
          intro u F hus
          have hcoeff : ∀ (G : MvPolynomial (Fin 8) K) (m : Fin 8 →₀ ℕ),
              (zs u G).coeff m = if m u = 0 then G.coeff m else 0 := by
            intro G
            induction G using MvPolynomial.induction_on' with
            | monomial d a =>
              intro m
              simp only [zs, aeval_monomial, algebraMap_eq]
              by_cases hdu : d u = 0
              · have hprod : d.prod (fun i n ↦ Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) u 0 i ^ n) =
                    monomial d (1 : K) := by
                  rw [monomial_eq, C_1, one_mul]
                  refine Finsupp.prod_congr fun i hi ↦ ?_
                  have hiu : i ≠ u := fun h ↦ by subst h; exact (Finsupp.mem_support_iff.mp hi) hdu
                  simp [Function.update_of_ne hiu]
                rw [hprod, C_mul_monomial, mul_one, coeff_monomial]
                by_cases hdm : d = m
                · subst hdm; simp [hdu]
                · simp [hdm]
              · have h0 : d.prod (fun i n ↦ Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) u 0 i ^ n) = 0 := by
                  rw [Finsupp.prod]
                  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hdu) (by simp [zero_pow hdu])
                rw [h0, mul_zero, coeff_monomial]
                simp only [MvPolynomial.coeff_zero]
                split_ifs with hm hdm
                · subst hdm; exact absurd hm hdu
                · rfl
                · rfl
            | add p q hp hq =>
              intro m; rw [map_add]; simp only [MvPolynomial.coeff_add, hp, hq]; split_ifs <;> simp
          rw [degreeOf_le_iff]
          intro m hm
          have hne' : (zs u F).coeff m ≠ 0 := mem_support_iff.mp hm
          rw [hcoeff F m] at hne'
          split_ifs at hne' with hmu
          · exact monomial_le_degreeOf I.s (mem_support_iff.mpr hne')
          · exact absurd rfl hne'
        exact (hle I.r _ hrs).trans ((hle I.t _ hts).trans hs2)
      have hX1 : (X I.s : MvPolynomial (Fin 8) K).degreeOf I.s = 1 := by simp [degreeOf_X]
      rw [sq] at hd
      have h2 : (X I.s * X I.s : MvPolynomial (Fin 8) K).degreeOf I.s = 2 := by
        rw [degreeOf_mul_eq (X_ne_zero I.s) (X_ne_zero I.s), hX1]
      intro hm
      have := mem_vars_iff_degreeOf_ne_zero.mp hm
      omega
  have fP17 : (7 : Fin 8) ∉ P1.vars := notMem_vars_pderiv I.t (notMem_vars_pderiv I.r h7)
  have hP1v : ∀ v : Fin 8, 3 < v → v ∉ P1.vars := fun v hv hv' ↦ by
    have : v ≠ I.r ∧ v ≠ I.t ∧ v ≠ I.s ∧ v ≠ 7 :=
      ⟨fun e ↦ fP1r (e ▸ hv'), fun e ↦ fP1t (e ▸ hv'), fun e ↦ fP1s (e ▸ hv'),
        fun e ↦ fP17 (e ▸ hv')⟩
    rcases I.hl2 with ⟨hs, hr, ht⟩ | ⟨hs, hr, ht⟩ <;>
      (rw [hs, hr, ht] at this; revert this hv; fin_cases v <;> decide)
  have hP1diag : tauB 1 2 3 P1 = 0 := by
    have h2 := H2rt
    rw [ParityPencil.pderiv_comm I.r I.t, ← hP, ← hP1] at h2
    exact untangleK fP1r fP1t h2
  -- Split `P0` in `X_p` around `X_q`: `P0 = (X_p - X_q) * k + R0`, show `R0 = 0`
  have aP0p : Aff I.p P0 := by
    rcases I.hpqo with ⟨hp, _, _⟩ | ⟨hp, _, _⟩ <;> rwa [hp]
  have aP0q : Aff I.q P0 := by
    rcases I.hpqo with ⟨_, hq, _⟩ | ⟨_, hq, _⟩ <;> rwa [hq]
  have aP0o : Aff I.o P0 := by
    rcases I.hpqo with ⟨_, _, ho⟩ | ⟨_, _, ho⟩ <;> rwa [ho]
  set k := pderiv I.p P0 with hkdef
  set R0 := sbK I.p I.q P0 with hR0
  have eP0 : P0 = (X I.p - X I.q) * k + R0 := sbK_eq aP0p
  have fR0p : I.p ∉ R0.vars := sbK_self hpq aP0p
  have aR0o : Aff I.o R0 := sbK_aff hpo hqo aP0o
  have hP0diag : tauB 1 2 3 P0 = 0 := by
    have h1 := H1 I.r
    have dPr : pderiv I.r W = (X I.r - X I.s) * 0 + (X I.t - X I.s) * P1 + P0 := by
      rw [← hP, eP]; ring
    rw [coll _ _ _ _ dPr] at h1
    exact untangleK fP0r fP0t h1
  have hP0o_diag : tauB 1 2 3 (pderiv I.o P0) = 0 := by
    have h1 := Hro
    have dPr : pderiv I.r W = (X I.r - X I.s) * 0 + (X I.t - X I.s) * P1 + P0 := by
      rw [← hP, eP]; ring
    rw [coll _ _ _ _ (hk _ _ _ _ I.o hor hot hos dPr)] at h1
    exact untangleK (notMem_vars_pderiv I.o fP0r) (notMem_vars_pderiv I.o fP0t) h1
  have htauPQ : tauB 1 2 3 (X I.p - X I.q : MvPolynomial (Fin 8) K) = 0 := by
    rcases I.hpqo with ⟨hp, hq, _⟩ | ⟨hp, hq, _⟩ <;> simp [hp, hq, tauB, Function.update]
  have hR0diag : tauB 1 2 3 R0 = 0 := by
    have := congrArg (tauB 1 2 3) eP0
    rw [hP0diag, map_add, map_mul, htauPQ, zero_mul, zero_add] at this
    exact this.symm
  have hR0o_diag : tauB 1 2 3 (pderiv I.o R0) = 0 := by
    have := congrArg (fun F ↦ tauB 1 2 3 (pderiv I.o F)) eP0
    rw [hP0o_diag, map_add, pderiv_mul, map_sub, pderiv_X_of_ne hpo,
      pderiv_X_of_ne hqo, sub_self, zero_mul, zero_add, map_add, map_mul,
      htauPQ, zero_mul, zero_add] at this
    exact this.symm
  have hdoR0 : pderiv I.o R0 = 0 :=
    eq_zero_of_tauB123_free hq23 (hp1 ▸ notMem_vars_pderiv I.o fR0p) (hoq ▸ aR0o.eq.2) hR0o_diag
  have fR0o : I.o ∉ R0.vars := notMem_vars_of_pderiv_eq_zero hdoR0
  have zR0 : R0 = 0 := eq_zero_of_tauB123_free hq23 (hp1 ▸ fR0p) (hoq ▸ fR0o) hR0diag
  have eP0' : P0 = (X I.p - X I.q) * k := by rw [eP0, zR0, add_zero]
  have fkq : I.q ∉ k.vars := by
    by_cases hkz : k = 0
    · rw [hkz]; simp
    · have hd := degreeOf_mul_eq (n := I.q) (sub_X_ne_zero_K hpq) hkz
      rw [← eP0', degreeOf_sub_X_K hpq] at hd
      have hle := aP0q.degreeOf_le
      intro hm; have := mem_vars_iff_degreeOf_ne_zero.mp hm; omega
  have fkp : I.p ∉ k.vars := aP0p.eq.2
  have fkr : I.r ∉ k.vars := notMem_vars_pderiv I.p fP0r
  have fkt : I.t ∉ k.vars := notMem_vars_pderiv I.p fP0t
  have fk7 : (7 : Fin 8) ∉ k.vars :=
    notMem_vars_pderiv I.p (sbK_free hs7.symm (notMem_vars_pderiv I.r h7))
  have hko : k.degreeOf I.o ≤ 1 := (aff_pderiv I.p aP0o).degreeOf_le
  refine ⟨k, P1, fun v hv ↦ ?_, hko, hP1v, hP1diag, by rw [eW1, eP0']; ring⟩
  have hvne : v ≠ I.p ∧ v ≠ I.q ∧ v ≠ I.r ∧ v ≠ I.t ∧ v ≠ 7 :=
    ⟨fun e ↦ fkp (e ▸ hv), fun e ↦ fkq (e ▸ hv), fun e ↦ fkr (e ▸ hv),
      fun e ↦ fkt (e ▸ hv), fun e ↦ fk7 (e ▸ hv)⟩
  rcases I.hcfg with ⟨hs, hr, ht, hp, hq, ho⟩ | ⟨hs, hr, ht, hp, hq, ho⟩ <;>
    (rw [hr, ht, hp, hq] at hvne; rw [hs, ho]; revert hvne; fin_cases v <;> decide)

end WDecomp

/-! ## Step 2: Jet of `W` at a generic point in the `κ`-branch -/

section Jet

variable [CharZero K]

private theorem shift_W_kappa_mem {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hα : TypeAlpha R) (E : ExitData R) (I : KIdx)
    (hD0 : pderiv 0 E.eD = 0) (hD1 : pderiv 1 E.eD = 0)
    (hN0 : pderiv 0 E.eN = 0) (hN1 : pderiv 1 E.eN = 0)
    (a : Fin 3 → K) (ha : eval a E.eD ≠ 0) (κ : K)
    (hH : lowJet R E a = lamLin (E.lamAt a) *
      (X 7 - C (E.exitGrad a 2) * X I.s - C κ * (X I.p - X I.q))) :
    shiftAlg (loPt (a 0) (a 1) (a 2) (E.exitAt a))
      (rename (embS I.s) E.eD * R -
        pderiv 7 R * (rename (embS I.s) E.eD * X 7 + rename (embS I.s) E.eN)) -
      (-C (eval a E.eD * κ) * lamLin (E.lamAt a) * (X I.p - X I.q)) ∈ M8 ^ 3 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hs := I.hs
  set p := loPt (a 0) (a 1) (a 2) (E.exitAt a) with hp
  set γ := rename (embS I.s) E.eD with hγ
  set δ := rename (embS I.s) E.eN with hδ
  set N := γ * X 7 + δ with hN
  have hQ : trAt p R = shiftAlg p R := trAt_eq_shiftAlg hR p
  set Q2 := homogeneousComponent 2 (shiftAlg p R) with hQ2def
  have hlow := (hess_eq_bRule hR hα E a ha).1
  have hP3 : shiftAlg p R - Q2 ∈ M8 ^ 3 := by
    have h := sub_sum_homogeneousComponent_mem_pow 3 (shiftAlg p R)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, ← hQ,
      hlow 0 (by norm_num), hlow 1 (by norm_num), hQ] at h
    simpa using h
  have hQ2 : Q2 ∈ M8 ^ 2 := homogeneousComponent_mem_pow 2 _
  have hA2 : shiftAlg p (pderiv 7 R) - pderiv 7 Q2 ∈ M8 ^ 2 := by
    rw [← pderiv_shiftAlg, ← map_sub]; exact pderiv_mem_pow 7 2 _ hP3
  have hA1 : pderiv 7 Q2 ∈ M8 ^ 1 := pderiv_mem_pow 7 1 _ hQ2
  have hγ1 : shiftAlg p γ - C (eval a E.eD) ∈ M8 ^ 1 := by
    rw [pow_one]
    refine mem_vars_of_eval_zero ?_
    rw [map_sub, eval_zero_shiftAlg, eval_C, hγ, eval_loPt_rename_embS hs, sub_self]
  set L : MvPolynomial (Fin 8) K := ∑ u, C (eval p (pderiv u N)) * X u with hL
  have hNp : eval p N = 0 := by
    rw [hN, map_add, map_mul, hγ, hδ, eval_loPt_rename_embS hs, eval_loPt_rename_embS hs, eval_X]
    have : p 7 = E.exitAt a := rfl
    rw [this, ExitData.exitAt]; field_simp; ring
  have hN2' : shiftAlg p N - L ∈ M8 ^ 2 := by
    refine mem_vars_sq_of ?_ fun u ↦ ?_
    · rw [map_sub, eval_zero_shiftAlg, hNp, hL]; simp
    · rw [map_sub, pderiv_shiftAlg, hL, pderiv_linSum, map_sub, eval_zero_shiftAlg, eval_C, sub_self]
  have hL1 : L ∈ M8 ^ 1 := by
    rw [pow_one]; exact Ideal.sum_mem _ fun u _ ↦ Ideal.mul_mem_left _ _ (X_mem_vars u)
  have k2 : eval a (pderiv 2 E.eD) * E.exitAt a + eval a (pderiv 2 E.eN) =
      -(eval a E.eD * E.exitGrad a 2) := by
    rw [ExitData.exitGrad]; field_simp; ring
  have hLe : L = C (eval a E.eD) * (X 7 - C (E.exitGrad a 2) * X I.s) := by
    have dγ := pderiv_rename_embS hs E.eD hD0 hD1
    have dδ := pderiv_rename_embS hs E.eN hN0 hN1
    have s7 := s_ne_seven hs
    have hc : ∀ u, eval p (pderiv u N) =
        if u = I.s then -(eval a E.eD * E.exitGrad a 2) else if u = 7 then eval a E.eD else 0 := by
      intro u
      rw [hN, map_add, pderiv_mul, hγ, hδ, dγ, dδ, pderiv_X]
      by_cases hus : u = I.s
      · subst hus; rw [hp]
        simp only [ite_true, map_add, map_mul, eval_loPt_rename_embS hs, Pi.single_apply,
          if_neg (Ne.symm s7), if_neg s7, map_zero, mul_zero, add_zero, eval_X]
        have e7 : loPt (a 0) (a 1) (a 2) (E.exitAt a) 7 = E.exitAt a := rfl
        rw [e7]; linear_combination k2
      · by_cases hu7 : u = 7
        · subst hu7; simp [hus, Pi.single_apply, hp, eval_loPt_rename_embS hs]
        · simp [hus, hu7, Pi.single_apply]
    rw [hL]; simp_rw [hc]
    rw [Finset.sum_eq_add (s := Finset.univ) I.s 7 (s_ne_seven hs) ?_ (by simp) (by simp)]
    · simp only [ite_true, if_neg (s_ne_seven hs).symm, map_neg, map_mul]; ring
    · intro b _ hb; rw [if_neg hb.1, if_neg hb.2, map_zero, zero_mul]
  have hp7 : I.p ≠ 7 := by rcases I.hpqo with ⟨hp', _, _⟩ | ⟨hp', _, _⟩ <;> rw [hp'] <;> decide
  have hq7 : I.q ≠ 7 := by rcases I.hpqo with ⟨_, hq', _⟩ | ⟨_, hq', _⟩ <;> rw [hq'] <;> decide
  have hB7 : pderiv 7 Q2 = lamLin (E.lamAt a) := by
    have hB : Q2 = lamLin (E.lamAt a) *
        (X 7 - C (E.exitGrad a 2) * X I.s - C κ * (X I.p - X I.q)) := by
      rw [hQ2def, ← hQ]; exact hH
    rw [hB, pderiv_mul]
    simp [lamLin, pderiv_X, Pi.single_apply, s_ne_seven hs, (s_ne_seven hs).symm,
      hp7, hp7.symm, hq7, hq7.symm]
  have key : C (eval a E.eD) * Q2 - pderiv 7 Q2 * L =
      -C (eval a E.eD * κ) * lamLin (E.lamAt a) * (X I.p - X I.q) := by
    have hB : Q2 = lamLin (E.lamAt a) *
        (X 7 - C (E.exitGrad a 2) * X I.s - C κ * (X I.p - X I.q)) := by
      rw [hQ2def, ← hQ]; exact hH
    rw [hLe, hB7, hB, map_mul]; ring
  have hsplit : shiftAlg p (γ * R - pderiv 7 R * N) -
      (-C (MvPolynomial.eval a E.eD * κ) * lamLin (E.lamAt a) * (X I.p - X I.q)) =
      C (MvPolynomial.eval a E.eD) * (shiftAlg p R - Q2) +
        (shiftAlg p γ - C (MvPolynomial.eval a E.eD)) * Q2 +
        (shiftAlg p γ - C (MvPolynomial.eval a E.eD)) * (shiftAlg p R - Q2) -
        pderiv 7 Q2 * (shiftAlg p N - L) - (shiftAlg p (pderiv 7 R) - pderiv 7 Q2) * L -
        (shiftAlg p (pderiv 7 R) - pderiv 7 Q2) * (shiftAlg p N - L) := by
    rw [map_sub, map_mul, map_mul, ← key]; ring
  rw [hsplit]
  refine sub_mem (sub_mem (sub_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_
  · exact Ideal.mul_mem_left _ _ hP3
  · exact mul_mem_pow hγ1 hQ2
  · exact Ideal.mul_mem_left _ _ hP3
  · exact mul_mem_pow hA1 hN2'
  · exact mul_mem_pow hA2 hL1
  · exact Ideal.pow_le_pow_right (by norm_num) (mul_mem_pow hA2 hN2')

private theorem shiftAlg_zero_eq (G : MvPolynomial (Fin 8) K) : shiftAlg (0 : Fin 8 → K) G = G := by
  have h : (fun v : Fin 8 ↦ X v + C ((0 : Fin 8 → K) v)) = (X : Fin 8 → MvPolynomial (Fin 8) K) := by
    funext v; simp
  rw [shiftAlg, h, aeval_X_left_apply]

private theorem eval_pderiv2_of_shift_sub_mem {p : Fin 8 → K} {F Q : MvPolynomial (Fin 8) K}
    (h : shiftAlg p F - Q ∈ M8 ^ 3) :
    (MvPolynomial.eval p F = MvPolynomial.eval 0 Q) ∧
    (∀ k, MvPolynomial.eval p (pderiv k F) = MvPolynomial.eval 0 (pderiv k Q)) ∧
    (∀ k l, MvPolynomial.eval p (pderiv l (pderiv k F)) =
      MvPolynomial.eval 0 (pderiv l (pderiv k Q))) := by
  obtain ⟨h0, h1, h2⟩ := eval_jet_of_shift_mem (p := 0) (W := shiftAlg p F - Q)
    (by rwa [shiftAlg_zero_eq])
  refine ⟨?_, fun k ↦ ?_, fun k l ↦ ?_⟩
  · rw [map_sub, eval_zero_shiftAlg] at h0; exact sub_eq_zero.mp h0
  · have h1k := h1 k
    rw [map_sub, pderiv_shiftAlg, map_sub, eval_zero_shiftAlg] at h1k
    exact sub_eq_zero.mp h1k
  · have hkl := h2 k l
    rw [map_sub, pderiv_shiftAlg, map_sub, pderiv_shiftAlg, map_sub, eval_zero_shiftAlg] at hkl
    exact sub_eq_zero.mp hkl

end Jet

/-! ## Step 3: Power-series kill of `k` at a single constant `ξ₀` -/

section Kill

private def xi0 : Fin 2 → Fin 11 → K :=
  ![![0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 3],
    ![0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 1]]

private theorem eval_congr_varsK {B : Type*} [CommRing B] [Algebra K B]
    {P : MvPolynomial (Fin 8) K} {u u' : Fin 8 → B}
    (h : ∀ v ∈ P.vars, u v = u' v) : aeval u P = aeval u' P :=
  (hom_congr_vars (by ext; simp) (fun i hi _ ↦ by simp [h i hi]) rfl :
    (aeval u).toRingHom P = (aeval u').toRingHom P)

/-- **Power-series step of Proposition 64.4** for `j = 0` (`s = 4`) and `j = 1` (`s = 5`):
at one fixed constant `ξ₀`, `family_cross_dom` on `(up-1, up-2)` kills `(∂_o k)(a₁, a₂, φ(a₂))`. -/
private theorem prop644_ps_kill [CharZero K] {R k w : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hG : GenericAgree (evalP R)) (I : KIdx)
    (hkv : ∀ v ∈ k.vars, v = 0 ∨ v = I.o ∨ v = I.s)
    (hwv : ∀ v : Fin 8, 3 < v → v ∉ w.vars)
    {d0 d1 n0 n1 : K}
    (hW : (C d0 + C d1 * X I.s) * R -
      pderiv 7 R * ((C d0 + C d1 * X I.s) * X 7 + (C n0 + C n1 * X I.s)) =
      (X I.p - X I.q) * (X I.r - X I.t) * k + (X I.r - X I.s) * (X I.t - X I.s) * w)
    {a0 a1 a2 φ2 : K} (hγ : d0 + d1 * a2 ≠ 0) (hφ : φ2 * (d0 + d1 * a2) = -(n0 + n1 * a2))
    (hκ : n0 * d1 - n1 * d0 ≠ 0)
    {lamLo lamUp : Fin 8 → K}
    (hlo0 : eval (O2MainConditional.loPt a0 a1 a2 0) (pderiv 7 R) = 0)
    (hlo1 : ∀ v, eval (O2MainConditional.loPt a0 a1 a2 0) (pderiv v (pderiv 7 R)) = lamLo v)
    (hloS : lamLo I.s = 0) (hloR : lamLo I.r ≠ 0) (hloT : lamLo I.t = -lamLo I.r)
    (hup0 : eval (O2MainConditional.loPt a1 a2 φ2 0) (pderiv 7 R) = 0)
    (hup1 : ∀ v, eval (O2MainConditional.loPt a1 a2 φ2 0) (pderiv v (pderiv 7 R)) = lamUp v)
    (hupE4 : lamUp 1 = 0 ∧ lamUp 2 = 0 ∧ lamUp 3 = 0)
    (hupS : lamUp I.s = 0) (hupR : lamUp I.r ≠ 0) (hupT : lamUp I.t = -lamUp I.r)
    (hwlo : eval (O2MainConditional.loPt a0 a1 a2 0) w = 0)
    (hkup : eval (O2MainConditional.loPt a1 a2 φ2 0) k = 0) :
    eval (O2MainConditional.loPt a1 a2 φ2 0) (pderiv I.o k) = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set ξ : Fin 11 → K := if I.s = 4 then xi0 0 else xi0 1 with hξdef
  set μ : K := (n0 * d1 - n1 * d0) / (d0 + d1 * a2) ^ 2 with hμ
  have hμ_ne : μ ≠ 0 := div_ne_zero hκ (pow_ne_zero 2 hγ)
  set z := t631z a0 a1 a2 ξ with hz
  set g : K → PowerSeries K := fun c ↦ PC d0 + PC d1 * (PC a2 + PX * PC c) with hg
  set y : Fin 4 → PowerSeries K := fun ℓ ↦
    -(PC n0 + PC n1 * (PC a2 + PX * PC (ξ (loIdx ℓ (t631s7 I.s))))) *
      (g (ξ (loIdx ℓ (t631s7 I.s))))⁻¹ with hy
  set uY : Fin 4 → PowerSeries K := fun ℓ ↦
    PC ((n0 * d1 - n1 * d0) * ξ (loIdx ℓ (t631s7 I.s)) / (d0 + d1 * a2)) *
      (g (ξ (loIdx ℓ (t631s7 I.s))))⁻¹ with huY
  have hyexp : ∀ ℓ, y ℓ = PC φ2 + PX * uY ℓ := fun ℓ ↦ (t631_y_expand hγ hφ _).2
  have hginv : ∀ c, g c * (g c)⁻¹ = 1 := fun c ↦ (t631_y_expand hγ hφ c).1
  have hze : ∀ ℓ, z (loIdx ℓ (t631s7 I.s)) = PC a2 + PX * PC (ξ (loIdx ℓ (t631s7 I.s))) := by
    intro ℓ
    rcases I.hl2 with ⟨hs, _, _⟩ | ⟨hs, _, _⟩ <;>
      (rw [hs]; fin_cases ℓ <;> simp [hz, t631z, loIdx, t631s7])
  have hWv : ∀ v : Fin 8 → PowerSeries K, v 7 = 0 →
      (PC d0 + PC d1 * v I.s) * aeval v R - aeval v (pderiv 7 R) * (PC n0 + PC n1 * v I.s) =
        (v I.p - v I.q) * (v I.r - v I.t) * aeval v k +
        (v I.r - v I.s) * (v I.t - v I.s) * aeval v w := by
    intro v hv
    have := congrArg (aeval v) hW
    simpa [hv, PowerSeries.algebraMap_eq] using this
  -- Lower cubes: `loAR ≠ 0` and `W(lo_ℓ) = 0` identically, so `loBR = -y_ℓ * loAR`
  set uLo : Fin 4 → Fin 8 → PowerSeries K := fun ℓ ↦
    ![0, 0, 0, 0, PC (ξ (loIdx ℓ 4)), PC (ξ (loIdx ℓ 5)), PC (ξ (loIdx ℓ 6)), 0] with huLo
  have hloPt : ∀ ℓ, loPtR z ℓ 0 = fun v ↦ PC (O2MainConditional.loPt a0 a1 a2 0 v) + PX * uLo ℓ v := by
    intro ℓ; funext v
    fin_cases ℓ <;> fin_cases v <;> simp [loPtR, loIdx, hz, t631z, huLo, O2MainConditional.loPt]
  have hloUpd : ∀ ℓ (t : PowerSeries K), loPtR z ℓ t = update (loPtR z ℓ 0) 7 t := by
    intro ℓ t; funext v; fin_cases v <;> simp [loPtR, update]
  have hloA : ∀ ℓ, loAR R z ℓ = aeval (loPtR z ℓ 0) (pderiv 7 R) := by
    intro ℓ; have h := t631_slope hR (loPtR z ℓ 0); rw [← hloUpd, ← hloUpd] at h; rw [loAR, loBR, h]
  have hA : ∀ ℓ, loAR R z ℓ ≠ 0 := by
    intro ℓ
    obtain ⟨g1, hg1⟩ := aeval_ps_first (pderiv 7 R) (O2MainConditional.loPt a0 a1 a2 0) (uLo ℓ)
    rw [hloA, hloPt, hg1, hlo0, map_zero, zero_add]
    have hc : (∑ v, eval (O2MainConditional.loPt a0 a1 a2 0) (pderiv v (pderiv 7 R)) * PCC (uLo ℓ v)) =
        lamLo 4 * ξ (loIdx ℓ 4) + lamLo 5 * ξ (loIdx ℓ 5) + lamLo 6 * ξ (loIdx ℓ 6) := by
      simp [Fin.sum_univ_eight, hlo1, huLo]
    rw [hc]
    refine mul_ne_zero PowerSeries.X_ne_zero fun h0 ↦ ?_
    have h1 := congrArg PCC h0; simp at h1
    rcases I.hl2 with ⟨hs, hr, ht⟩ | ⟨hs, hr, ht⟩
    · rw [hs] at hloS hξdef; rw [hr] at hloR hloT; rw [ht] at hloT
      rw [hloS, hloT, zero_mul, zero_add] at h1
      have hfac : lamLo 5 * (ξ (loIdx ℓ 5) - ξ (loIdx ℓ 6)) = 0 := by linear_combination h1
      have hdiff := (mul_eq_zero.mp hfac).resolve_left hloR
      fin_cases ℓ <;> simp [hξdef, xi0, loIdx] at hdiff <;> norm_num at hdiff
    · rw [hs] at hloS hξdef; rw [hr] at hloR hloT; rw [ht] at hloT
      rw [hloS, hloT, zero_mul, add_zero] at h1
      have hfac : lamLo 4 * (ξ (loIdx ℓ 4) - ξ (loIdx ℓ 6)) = 0 := by linear_combination h1
      have hdiff := (mul_eq_zero.mp hfac).resolve_left hloR
      fin_cases ℓ <;> simp [hξdef, xi0, loIdx] at hdiff <;> norm_num at hdiff
  have hyroot : ∀ ℓ, loBR R z ℓ = -(y ℓ * loAR R z ℓ) := by
    intro ℓ
    have h := hWv (loPtR z ℓ 0) (by simp [loPtR])
    have hs' : loPtR z ℓ 0 I.s = z (loIdx ℓ (t631s7 I.s)) := by
      rcases I.hl2 with ⟨hs, _, _⟩ | ⟨hs, _, _⟩ <;> (rw [hs]; fin_cases ℓ <;> simp [loPtR, loIdx, t631s7])
    have hpq0 : loPtR z ℓ 0 I.p - loPtR z ℓ 0 I.q = 0 := by
      rcases I.hpqo with ⟨hp, hq, _⟩ | ⟨hp, hq, _⟩ <;>
        (rw [hp, hq]; fin_cases ℓ <;> simp [loPtR, loIdx, hz, t631z])
    have hw0 : aeval (loPtR z ℓ 0) w = 0 := by
      rw [t631_aeval_congr_w hwv (u' := fun v ↦ PC (O2MainConditional.loPt a0 a1 a2 0 v)),
        t631_aeval_const, hwlo, map_zero]
      intro v hv; rw [hloPt]
      have hu : uLo ℓ v = 0 := by fin_cases v <;> first | rfl | (exfalso; revert hv; decide)
      simp [hu]
    rw [hpq0, zero_mul, zero_mul, hw0, mul_zero, add_zero, hs', hze, ← hloA] at h
    rw [loBR]; simp only [hy]
    linear_combination (g (ξ (loIdx ℓ (t631s7 I.s))))⁻¹ * h -
      aeval (loPtR z ℓ 0) R * hginv (ξ (loIdx ℓ (t631s7 I.s)))
  -- Upper cubes `i = 0` (`up-1`) and `j = 1` (`up-2`)
  have hupA : ∀ m, aeval (upPtY z y m 1) R - aeval (upPtY z y m 0) R =
      aeval (upPtY z y m 0) (pderiv 7 R) := by
    intro m; have h := t631_slope hR (upPtY z y m 0); rwa [upPtY_update, upPtY_update] at h
  have hcross := family_cross_dom hR hG hyroot hA 0 1
  rw [hupA 0, hupA 1] at hcross
  have hYs : upPtY z y 1 0 I.s = upPtY z y 0 0 I.s := by
    rcases I.hl2 with ⟨hs, _, _⟩ | ⟨hs, _, _⟩ <;> rw [hs] <;> simp [upPtY, upperLow]
  have hYs0 : upPtY z y 0 0 I.s = PC φ2 := by
    rcases I.hcfg with ⟨hs, _, _, _, _, _⟩ | ⟨hs, _, _, _, _, _⟩ <;>
    · rw [hs]; simp [upPtY, upperLow, hyexp, huY, hξdef, hs, xi0, loIdx, t631s7]
  -- Both `up-1` and `up-2` have `(Y_r - Y_s)(Y_t - Y_s) = 0` identically, and `up-2` has `k = 0` identically
  have hPi0 : (upPtY z y 0 0 I.r - upPtY z y 0 0 I.s) * (upPtY z y 0 0 I.t - upPtY z y 0 0 I.s) = 0 := by
    rcases I.hcfg with ⟨hs, hr, ht, _, _, _⟩ | ⟨hs, hr, ht, _, _, _⟩ <;>
      (rw [hs, hr, ht]; simp [upPtY, upperLow, hyexp, huY, loIdx, t631s7, hξdef, hs, xi0])
  have hPi1 : (upPtY z y 1 0 I.r - upPtY z y 1 0 I.s) * (upPtY z y 1 0 I.t - upPtY z y 1 0 I.s) = 0 := by
    rcases I.hcfg with ⟨hs, hr, ht, _, _, _⟩ | ⟨hs, hr, ht, _, _, _⟩ <;>
      (rw [hs, hr, ht]; simp [upPtY, upperLow, hyexp, huY, loIdx, t631s7, hξdef, hs, xi0])
  set q := O2MainConditional.loPt a1 a2 φ2 0 with hq
  have hk1 : aeval (upPtY z y 1 0) k = 0 := by
    rw [eval_congr_varsK (u' := fun v ↦ PC (q v)), t631_aeval_const, hkup, map_zero]
    intro v hv
    rcases hkv v hv with rfl | rfl | rfl
    · simp [upPtY, upIdx, hz, t631z, hq, O2MainConditional.loPt]
    · rcases I.hcfg with ⟨hs, _, _, _, _, ho⟩ | ⟨hs, _, _, _, _, ho⟩ <;>
        simp [ho, hs, upPtY, upIdx, hz, t631z, hq, O2MainConditional.loPt, hξdef, xi0]
    · rw [hYs, hYs0]
      rcases I.hcfg with ⟨hs, _, _, _, _, _⟩ | ⟨hs, _, _, _, _, _⟩ <;>
        simp [hs, hq, O2MainConditional.loPt]
  have hW0 := hWv (upPtY z y 0 0) (by simp [upPtY])
  have hW1 := hWv (upPtY z y 1 0) (by simp [upPtY])
  rw [hPi0, zero_mul, add_zero] at hW0
  rw [hPi1, zero_mul, add_zero, hk1, mul_zero, hYs] at hW1
  have hprod0 : (upPtY z y 0 0 I.p - upPtY z y 0 0 I.q) *
      (upPtY z y 0 0 I.r - upPtY z y 0 0 I.t) * aeval (upPtY z y 0 0) k *
      aeval (upPtY z y 1 0) (pderiv 7 R) = 0 := by
    linear_combination (-(aeval (upPtY z y 1 0) (pderiv 7 R))) * hW0 +
      aeval (upPtY z y 0 0) (pderiv 7 R) * hW1 + (PC d0 + PC d1 * upPtY z y 0 0 I.s) * hcross
  -- Expand each factor to first order in `PX`
  set U : Fin 4 → Fin 8 → PowerSeries K := fun m ↦
    ![0, PC (ξ (upIdx m 1)), PC (ξ (upIdx m 2)), PC (ξ (upIdx m 3)), uY (upperLow m 0),
      uY (upperLow m 1), uY (upperLow m 2), 0] with hU
  have hupPt : ∀ m, upPtY z y m 0 = fun v ↦ PC (q v) + PX * U m v := by
    intro m; funext v
    fin_cases v <;> fin_cases m <;>
      simp [upPtY, hz, t631z, upIdx, hq, O2MainConditional.loPt, hU, hyexp]
  have hccuY : ∀ ℓ, PCC (uY ℓ) = μ * ξ (loIdx ℓ (t631s7 I.s)) := by
    intro ℓ
    simp only [huY, hg, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_inv,
      map_add, PowerSeries.constantCoeff_X, zero_mul, add_zero, hμ]
    field_simp
  obtain ⟨gk, hgk⟩ := aeval_ps_first k q (U 0)
  obtain ⟨gA, hgA⟩ := aeval_ps_first (pderiv 7 R) q (U 1)
  have hke : aeval (upPtY z y 0 0) k =
      PX * (PC (eval q (pderiv I.o k) * PCC (U 0 I.o)) + PX * gk) := by
    rw [hupPt 0, hgk, hkup, map_zero, zero_add]
    have hsum : (∑ v, eval q (pderiv v k) * PCC (U 0 v)) = eval q (pderiv I.o k) * PCC (U 0 I.o) := by
      refine Finset.sum_eq_single I.o (fun v _ hvo ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      by_cases hv : v ∈ k.vars
      · rcases hkv v hv with rfl | h' | rfl
        · simp [hU]
        · exact absurd h' hvo
        · have hUs : PCC (U 0 I.s) = 0 := by
            rcases I.hl2 with ⟨hs, _, _⟩ | ⟨hs, _, _⟩ <;>
              simp [hs, hU, upperLow, hccuY, hξdef, xi0, loIdx, t631s7]
          rw [hUs, mul_zero]
      · rw [pderiv_eq_zero_of_notMem_vars hv, map_zero, zero_mul]
    rw [hsum]
  have hAe : aeval (upPtY z y 1 0) (pderiv 7 R) =
      PX * (PC (lamUp I.r * (PCC (U 1 I.r) - PCC (U 1 I.t))) + PX * gA) := by
    rw [hupPt 1, hgA, hup0, map_zero, zero_add]
    have hsum : (∑ v, eval q (pderiv v (pderiv 7 R)) * PCC (U 1 v)) =
        lamUp I.r * (PCC (U 1 I.r) - PCC (U 1 I.t)) := by
      simp only [Fin.sum_univ_eight, hup1, hU, map_zero, mul_zero, zero_add, add_zero,
        hupE4.1, hupE4.2.1, hupE4.2.2]
      rcases I.hl2 with ⟨hs, hr, ht⟩ | ⟨hs, hr, ht⟩
      · rw [hs] at hupS; rw [hr] at hupT; rw [ht] at hupT
        rw [hupS, hupT, hr, ht]; simp [hU]; ring
      · rw [hs] at hupS; rw [hr] at hupT; rw [ht] at hupT
        rw [hupS, hupT, hr, ht]; simp [hU]; ring
    rw [hsum]
  have hdpq : upPtY z y 0 0 I.p - upPtY z y 0 0 I.q = PX * (U 0 I.p - U 0 I.q) := by
    rw [hupPt 0]; simp only [hq, O2MainConditional.loPt]
    rcases I.hpqo with ⟨hp, hq', _⟩ | ⟨hp, hq', _⟩ <;> (rw [hp, hq']; simp; ring)
  have hdrt : upPtY z y 0 0 I.r - upPtY z y 0 0 I.t = PX * (U 0 I.r - U 0 I.t) := by
    rw [hupPt 0]; simp only [hq, O2MainConditional.loPt]
    rcases I.hl2 with ⟨_, hr, ht⟩ | ⟨_, hr, ht⟩ <;> (rw [hr, ht]; simp; ring)
  rw [hdpq, hdrt, hke, hAe] at hprod0
  have hprod4 : PX ^ 4 * ((U 0 I.p - U 0 I.q) * (U 0 I.r - U 0 I.t) *
      (PC (eval q (pderiv I.o k) * PCC (U 0 I.o)) + PX * gk) *
      (PC (lamUp I.r * (PCC (U 1 I.r) - PCC (U 1 I.t))) + PX * gA)) = 0 := by
    linear_combination hprod0
  have hcc := congrArg PCC ((mul_eq_zero.mp hprod4).resolve_left (pow_ne_zero 4 PowerSeries.X_ne_zero))
  simp only [map_mul, map_sub, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
    zero_mul, add_zero, map_zero] at hcc
  -- Evaluate the four scalar factors at our fixed `ξ₀`
  have hs74 : t631s7 4 = 4 := rfl
  have hs75 : t631s7 5 = 5 := rfl
  rcases I.hcfg with ⟨hs, hr, ht, hp, hq', ho⟩ | ⟨hs, hr, ht, hp, hq', ho⟩
  · -- `s = 4, r = 5, t = 6, p = 1, q = 2, o = 3`
    simp only [hs, hr, ht, hp, hq', ho, hU, upIdx, upperLow, hccuY, hξdef, xi0, loIdx, hs74,
      PowerSeries.constantCoeff_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, ite_true, ite_false] at hcc
    have hfac : ((-2 : K) * lamUp 5 * μ ^ 2) * eval q (pderiv 3 k) = 0 := by
      linear_combination hcc
    rw [hr] at hupR
    have hne : (-2 : K) * lamUp 5 * μ ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hupR) (pow_ne_zero 2 hμ_ne)
    rw [ho]; exact (mul_eq_zero.mp hfac).resolve_left hne
  · -- `s = 5, r = 4, t = 6, p = 1, q = 3, o = 2`
    simp only [hs, hr, ht, hp, hq', ho, hU, upIdx, upperLow, hccuY, hξdef, xi0, loIdx, hs75,
      PowerSeries.constantCoeff_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, show (5 : Fin 8) ≠ 4 by decide, ite_true, ite_false] at hcc
    have hfac : ((8 : K) * lamUp 4 * μ ^ 2) * eval q (pderiv 2 k) = 0 := by
      linear_combination hcc
    rw [hr] at hupR
    have hne : (8 : K) * lamUp 4 * μ ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hupR) (pow_ne_zero 2 hμ_ne)
    rw [ho]; exact (mul_eq_zero.mp hfac).resolve_left hne

end Kill

/-! ## Step 4: Vanishing of a polynomial in `(X₀, X_s)` on `(a₁, φ(a₂))` -/

section MobVanish

variable [CharZero K]

private theorem poly0s_eq_zero_of_mob {s : Fin 8} (hs : s ∈ ({4, 5, 6} : Finset (Fin 8)))
    {F : MvPolynomial (Fin 8) K} (hFv : ∀ v ∈ F.vars, v = 0 ∨ v = s)
    {d0 d1 n0 n1 : K} (hκ : n0 * d1 - n1 * d0 ≠ 0)
    {g : MvPolynomial (Fin 3) K} (hg : g ≠ 0)
    (hvan : ∀ a : Fin 3 → K, eval a g ≠ 0 → d0 + d1 * a 2 ≠ 0 →
      eval (O2MainConditional.loPt (a 1) (a 2) (-(n0 + n1 * a 2) / (d0 + d1 * a 2)) 0) F = 0) :
    F = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hs0 : s ≠ 0 := s_ne_zero hs
  -- Map `F` to `F2 : MvPolynomial (Fin 2) K` (`X 0 ↦ X 0`, `X s ↦ X 1`)
  set F2 : MvPolynomial (Fin 2) K := aeval (fun v : Fin 8 ↦ if v = 0 then X 0 else if v = s then X 1 else 0) F with hF2
  have hback : aeval ![X 0, X s] F2 = F := by
    rw [hF2, ← AlgHom.comp_apply, comp_aeval]
    have := hom_congr_vars
      (f₁ := (aeval (fun v : Fin 8 ↦ aeval ![(X 0 : MvPolynomial (Fin 8) K), X s]
        (if v = 0 then (X 0 : MvPolynomial (Fin 2) K) else if v = s then X 1 else 0))).toRingHom)
      (f₂ := RingHom.id _) (p₁ := F) (p₂ := F) (RingHom.ext fun r ↦ by simp)
      (fun i hi _ ↦ by
        rcases hFv i hi with rfl | rfl
        · simp
        · simp [hs0]) rfl
    simpa using this
  suffices hF2z : F2 = 0 by rw [← hback, hF2z, map_zero]
  by_contra hne
  -- Clear denominators of `F2(X 1, -(n0 + n1 X 2)/(d0 + d1 X 2))` as a polynomial in `Fin 3`
  set d := F2.degreeOf 1
  set cl : MvPolynomial (Fin 3) K :=
    ∑ m ∈ F2.support, C (F2.coeff m) * X 1 ^ (m 0) *
      (-(C n0 + C n1 * X 2)) ^ (m 1) * (C d0 + C d1 * X 2) ^ (d - m 1) with hcl
  have hev_cl : ∀ a : Fin 3 → K, d0 + d1 * a 2 ≠ 0 →
      eval a cl = (d0 + d1 * a 2) ^ d * eval ![a 1, -(n0 + n1 * a 2) / (d0 + d1 * a 2)] F2 := by
    classical
    intro a hda
    rw [hcl, map_sum, eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hle : m 1 ≤ d := (degreeOf_le_iff.mp le_rfl) m hm
    simp only [map_mul, map_pow, map_neg, map_add, eval_C, eval_X, Fin.prod_univ_two, Matrix.cons_val]
    have hpow : (d0 + d1 * a 2) ^ d * (-(n0 + n1 * a 2) / (d0 + d1 * a 2)) ^ m 1 =
        (-(n0 + n1 * a 2)) ^ m 1 * (d0 + d1 * a 2) ^ (d - m 1) := by
      rw [div_pow]
      conv_lhs => rw [show d = (d - m 1) + m 1 by omega, pow_add]
      field_simp [hda]
    linear_combination (F2.coeff m * a 1 ^ m 0) * (-hpow)
  have hcl_zero : cl = 0 := by
    have hden_ne : (C d0 + C d1 * X 2 : MvPolynomial (Fin 3) K) ≠ 0 := by
      intro h0
      have e0 := congrArg (MvPolynomial.eval (0 : Fin 3 → K)) h0
      have e1 := congrArg (MvPolynomial.eval (Pi.single 2 1)) h0
      simp at e0 e1; rw [e0, zero_add] at e1
      exact hκ (by simp [e0, e1])
    refine eq_zero_of_generic (mul_ne_zero hg hden_ne) fun a ha ↦ ?_
    rw [map_mul] at ha
    have hga := left_ne_zero_of_mul ha
    have hda : d0 + d1 * a 2 ≠ 0 := by simpa using right_ne_zero_of_mul ha
    rw [hev_cl a hda]
    have hF0 := hvan a hga hda
    have hF2eq : eval ![a 1, -(n0 + n1 * a 2) / (d0 + d1 * a 2)] F2 =
        eval (O2MainConditional.loPt (a 1) (a 2) (-(n0 + n1 * a 2) / (d0 + d1 * a 2)) 0) F := by
      rw [← hback, ← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
      change (aeval ![a 1, -(n0 + n1 * a 2) / (d0 + d1 * a 2)]) F2 =
        ((aeval (O2MainConditional.loPt (a 1) (a 2) (-(n0 + n1 * a 2) / (d0 + d1 * a 2)) 0)).comp
          (aeval ![X 0, X s])) F2
      rw [comp_aeval]
      refine congrArg (fun f ↦ (aeval f) F2) (funext fun i ↦ ?_)
      match i with
      | 0 => simp [O2MainConditional.loPt]
      | 1 =>
        have hs' : O2MainConditional.loPt (a 1) (a 2) (-(n0 + n1 * a 2) / (d0 + d1 * a 2)) 0 s =
            -(n0 + n1 * a 2) / (d0 + d1 * a 2) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl <;> rfl
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, aeval_X, hs']
    rw [hF2eq, hF0, mul_zero]
  -- Contradict `F2 ≠ 0` by evaluating `cl = 0` at `a 1 = b 0`, `a 2 = r` with `φ(r)` avoiding roots of `F2(b 0, ·)`
  obtain ⟨b, hb⟩ : ∃ b : Fin 2 → K, eval b F2 ≠ 0 := by
    by_contra h; push Not at h; exact hne (MvPolynomial.funext fun b ↦ by simpa using h b)
  set q : Polynomial K := aeval ![Polynomial.C (b 0), Polynomial.X] F2
  have hq_eval : ∀ t : K, q.eval t = eval ![b 0, t] F2 := fun t ↦ by
    have hcomp := congrArg (fun φ : MvPolynomial (Fin 2) K →ₐ[K] K ↦ φ F2)
      (comp_aeval (![Polynomial.C (b 0), Polynomial.X] : Fin 2 → Polynomial K) (Polynomial.aeval t))
    simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at hcomp
    have hf : (fun i : Fin 2 ↦ Polynomial.eval t
        ((![Polynomial.C (b 0), Polynomial.X] : Fin 2 → Polynomial K) i)) = ![b 0, t] := by
      funext i; fin_cases i <;> simp
    rw [hcomp, hf]; exact congrArg (fun φ : MvPolynomial (Fin 2) K →+* K ↦ φ F2)
      (MvPolynomial.coe_aeval_eq_eval ![b 0, t])
  have hq_ne : q ≠ 0 := fun h0 ↦ hb (by
    have e := hq_eval (b 1); rw [h0, Polynomial.eval_zero] at e
    have eb : ![b 0, b 1] = b := by funext i; fin_cases i <;> rfl
    rw [eb] at e; exact e.symm)
  classical
  set S : Finset K := q.roots.toFinset
  have hfin : ({r : K | d0 + d1 * r = 0} ∪
      {r : K | d0 + d1 * r ≠ 0 ∧ -(n0 + n1 * r) / (d0 + d1 * r) ∈ S}).Finite := by
    refine Set.Finite.union ?_ ?_
    · refine Set.Subsingleton.finite fun r1 hr1 r2 hr2 ↦ ?_
      simp only [Set.mem_ofPred_eq] at hr1 hr2
      by_cases hd1 : d1 = 0
      · exfalso; rw [hd1, zero_mul, add_zero] at hr1; exact hκ (by simp [hr1, hd1])
      · have : d1 * (r1 - r2) = 0 := by linear_combination hr1 - hr2
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hd1)
    · refine Set.Finite.of_finite_image (f := fun r ↦ -(n0 + n1 * r) / (d0 + d1 * r))
        (S.finite_toSet.subset fun y hy ↦ by obtain ⟨r, ⟨-, hrS⟩, rfl⟩ := hy; exact hrS) ?_
      intro r1 hr1 r2 hr2 heq
      have h1 := hr1.1; have h2 := hr2.1
      have hc : -(n0 + n1 * r1) * (d0 + d1 * r2) = -(n0 + n1 * r2) * (d0 + d1 * r1) := by
        rwa [div_eq_div_iff h1 h2] at heq
      have hfac : (n0 * d1 - n1 * d0) * (r1 - r2) = 0 := by linear_combination hc
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hκ)
  obtain ⟨r, -, hr⟩ := (Set.infinite_univ.sdiff hfin).nonempty
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hr
  have hr_den : d0 + d1 * r ≠ 0 := hr.1
  have hr_nmem : -(n0 + n1 * r) / (d0 + d1 * r) ∉ S := fun hS ↦ hr.2 ⟨hr_den, hS⟩
  have hcl0 := congrArg (MvPolynomial.eval ![0, b 0, r]) hcl_zero
  rw [hev_cl ![0, b 0, r] hr_den, map_zero] at hcl0
  have hev0 := (mul_eq_zero.mp hcl0).resolve_left (pow_ne_zero d hr_den)
  simp only [Matrix.cons_val_one, Matrix.cons_val] at hev0
  rw [← hq_eval] at hev0
  exact hr_nmem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr hev0))

end MobVanish

/-! ## Step 5: Proof of `Prop64_4K` -/

section Main

variable [CharZero K]

/-- Core proof of `Prop64_4K` for `j = 0` (`s = 4`) and `j = 1` (`s = 5`). -/
private theorem prop64_4K_core (R : MvPolynomial (Fin 8) K) (E : ExitData R) (hS : S16Setting R E)
    (hE4 : E.E4) (j : Fin 3) (hj01 : j = 0 ∨ j = 1) (hj : E.lam (sOf j) = 0)
    (n0 : pderiv 0 E.eN = 0) (d0 : pderiv 0 E.eD = 0)
    (n1 : pderiv 1 E.eN = 0) (d1 : pderiv 1 E.eD = 0)
    (hW2 : pderiv 2 E.eN * E.eD - E.eN * pderiv 2 E.eD ≠ 0)
    (hlowK : Generic3 (fun a ↦ ∃ κ : K, lowJet R E a = lamLin (E.lamAt a) *
      (X 7 - C (E.exitGrad a 2) * X (sOf j) - C κ * (X (pOf j) - X (qOf j)))))
    (hupK : Generic3 (fun a ↦ upJet R E a = lamLin (E.lamAt (E.upA a)) *
      (X 7 - C (E.exitGrad (E.upA a) 2) * X (sOf j)))) :
    Generic3 (fun a ↦ lowJet R E a = (X 7 - C (E.exitGrad a 2) * X (sOf j)) * lamLin (E.lamAt a)) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set I : KIdx := if j = 0 then kIdx0 else kIdx1 with hIdef
  have hIs : I.s = sOf j := by rcases hj01 with rfl | rfl <;> rfl
  have hIp : I.p = pOf j := by rcases hj01 with rfl | rfl <;> rfl
  have hIq : I.q = qOf j := by rcases hj01 with rfl | rfl <;> rfl
  have hD := hS.eD
  have hR := hS.ma
  have hα := hS.ord.1
  obtain ⟨mobN, mobD⟩ := lemma56_5Mob R hR hS.ord hS.notC E hD n0 d0 n1 d1
  obtain ⟨cd0, cd1, hDrep⟩ := t631_affine_rep d0 d1 mobD
  obtain ⟨cn0, cn1, hNrep⟩ := t631_affine_rep n0 n1 mobN
  have hκ : cn0 * cd1 - cn1 * cd0 ≠ 0 := by
    intro h0; apply hW2; rw [hDrep, hNrep]
    have hdD : pderiv (2 : Fin 3) (C cd0 + C cd1 * X 2 : MvPolynomial (Fin 3) K) = C cd1 := by
      simp [Derivation.leibniz, pderiv_X]
    have hdN : pderiv (2 : Fin 3) (C cn0 + C cn1 * X 2 : MvPolynomial (Fin 3) K) = C cn1 := by
      simp [Derivation.leibniz, pderiv_X]
    rw [hdD, hdN]
    have : (C cn1 * (C cd0 + C cd1 * X 2) - (C cn0 + C cn1 * X 2) * C cd1 : MvPolynomial (Fin 3) K) =
        C (-(cn0 * cd1 - cn1 * cd0)) := by simp only [map_neg, map_sub, map_mul]; ring
    rw [this, h0, neg_zero, map_zero]
  obtain ⟨a₀, ha₀⟩ := exists_eval_ne_zero_iff.mpr hD
  have hl7 : E.lam 7 = 0 := lam_eq_zero_of E a₀ ha₀ (lgrad_seven hα)
  have hl6 : E.lam 6 = -E.lam 4 - E.lam 5 := lam_six E hα a₀ ha₀
  have hls : E.lam I.s = 0 := by rwa [hIs]
  have hl1 : E.lam 1 = 0 := hE4 1 (by decide)
  have hl2 : E.lam 2 = 0 := hE4 2 (by decide)
  have hl3 : E.lam 3 = 0 := hE4 3 (by decide)
  have hlamR_ne : E.lam I.r ≠ 0 := by
    intro h0
    rcases hj01 with rfl | rfl
    · exact hS.notC ⟨by rw [E.grad 4, show E.lam 4 = 0 from hj, map_zero, mul_zero],
        by rw [E.grad 5, show E.lam 5 = 0 from h0, map_zero, mul_zero]⟩
    · exact hS.notC ⟨by rw [E.grad 4, show E.lam 4 = 0 from h0, map_zero, mul_zero],
        by rw [E.grad 5, show E.lam 5 = 0 from hj, map_zero, mul_zero]⟩
  have hlamT_eq : E.lam I.t = -E.lam I.r := by
    rcases hj01 with rfl | rfl
    · show E.lam 6 = -E.lam 5; rw [hl6, show E.lam 4 = 0 from hj]; ring
    · show E.lam 6 = -E.lam 4; rw [hl6, show E.lam 5 = 0 from hj]; ring
  have hlamLin_eq : ∀ b : Fin 3 → K,
      lamLin (E.lamAt b) = C (eval b E.eD * eval b (E.lam I.r)) * (X I.r - X I.t) := by
    intro b
    rcases hj01 with rfl | rfl
    · simp only [lamLin, ExitData.lamAt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hl1, hl2, show E.lam 4 = 0 from hj, map_zero, mul_zero, zero_mul, zero_add, add_zero,
        hIdef, ite_true, kIdx0]
    · simp only [lamLin, ExitData.lamAt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hl1, hl2, show E.lam 5 = 0 from hj, map_zero, mul_zero, zero_mul, zero_add, add_zero,
        hIdef, show (1 : Fin 3) ≠ 0 by decide, ite_false, kIdx1]
  -- Define `W`
  set γ := rename (embS I.s) E.eD with hγdef
  set δ := rename (embS I.s) E.eN with hδdef
  set N := γ * X 7 + δ with hNdef
  set W := γ * R - pderiv 7 R * N with hWdef
  have hγrep : γ = C cd0 + C cd1 * X I.s := by
    rw [hγdef, hDrep, map_add, map_mul, rename_C, rename_C, rename_X]
    rcases I.hl2 with ⟨hs, _, _⟩ | ⟨hs, _, _⟩ <;> simp [hs, embS]
  have hδrep : δ = C cn0 + C cn1 * X I.s := by
    rw [hδdef, hNrep, map_add, map_mul, rename_C, rename_C, rename_X]
    rcases I.hl2 with ⟨hs, _, _⟩ | ⟨hs, _, _⟩ <;> simp [hs, embS]
  have hγv : ∀ v : Fin 8, v ≠ I.s → v ∉ γ.vars := fun v hv ↦
    notMem_vars_rename_embS I.hs (notMem_vars_of_pderiv_eq_zero d0) (notMem_vars_of_pderiv_eq_zero d1) hv
  have hδv : ∀ v : Fin 8, v ≠ I.s → v ∉ δ.vars := fun v hv ↦
    notMem_vars_rename_embS I.hs (notMem_vars_of_pderiv_eq_zero n0) (notMem_vars_of_pderiv_eq_zero n1) hv
  have hA : ∀ v, Aff v R := fun v ↦ aff_of_degreeOf_le (hR v)
  obtain ⟨hRe, hA7⟩ := (hA 7).eq
  have hWe : W = γ * (R - X 7 * pderiv 7 R) - δ * pderiv 7 R := by rw [hWdef, hNdef]; ring
  have hB7 : (7 : Fin 8) ∉ (R - X 7 * pderiv 7 R).vars := by
    rw [show R - X 7 * pderiv 7 R = zs 7 R by linear_combination hRe]; exact notMem_vars_zs_self 7 R
  have s7 := s_ne_seven I.hs
  have hW7 : (7 : Fin 8) ∉ W.vars := by
    rw [hWe]
    exact notMem_vars_sub (notMem_vars_mul' (hγv 7 (Ne.symm s7)) hB7)
      (notMem_vars_mul' (hδv 7 (Ne.symm s7)) hA7)
  have hWaff : ∀ v : Fin 8, v ≠ I.s → v ≠ 7 → Aff v W := by
    intro v hvs hv7
    rw [hWe]
    exact aff_sub (aff_mul_free (hγv v hvs) (by
        rw [show R - X 7 * pderiv 7 R = zs 7 R by linear_combination hRe]; exact aff_zs hv7.symm (hA v)))
      (aff_mul_free (hδv v hvs) (aff_pderiv 7 (hA v)))
  have hWs2 : W.degreeOf I.s ≤ 2 := by
    rw [hWe]
    have dγ : γ.degreeOf I.s ≤ 1 := by rw [hγdef, degreeOf_rename_embS I.hs]; exact mobD
    have dδ : δ.degreeOf I.s ≤ 1 := by rw [hδdef, degreeOf_rename_embS I.hs]; exact mobN
    have dB : (R - X 7 * pderiv 7 R).degreeOf I.s ≤ 1 := by
      rw [show R - X 7 * pderiv 7 R = zs 7 R by linear_combination hRe]
      exact (aff_zs s7.symm (hA I.s)).degreeOf_le
    have dA : (pderiv 7 R).degreeOf I.s ≤ 1 := (aff_pderiv 7 (hA I.s)).degreeOf_le
    refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
    · exact (degreeOf_mul_le _ _ _).trans (by omega)
    · exact (degreeOf_mul_le _ _ _).trans (by omega)
  -- Jet identities of `W` at generic points
  obtain ⟨gL, hgL, hgenL⟩ := hlowK
  have hg' : gL * E.eD ≠ 0 := mul_ne_zero hgL hD
  have hjet : ∀ a, eval a (gL * E.eD) ≠ 0 → ∃ c : K,
      eval (loPt (a 0) (a 1) (a 2) (E.exitAt a)) W = 0 ∧
      (∀ v, eval (loPt (a 0) (a 1) (a 2) (E.exitAt a)) (pderiv v W) = 0) ∧
      (∀ u v, eval (loPt (a 0) (a 1) (a 2) (E.exitAt a)) (pderiv v (pderiv u W)) =
        eval 0 (pderiv v (pderiv u (C c * (X I.r - X I.t) * (X I.p - X I.q))))) := by
    intro a ha
    rw [map_mul] at ha
    have hga := left_ne_zero_of_mul ha
    have hDa := right_ne_zero_of_mul ha
    obtain ⟨κ, hκa⟩ := hgenL a hga
    rw [← hIs, ← hIp, ← hIq] at hκa
    have hsh := shift_W_kappa_mem hR hα E I d0 d1 n0 n1 a hDa κ hκa
    set c : K := -(eval a E.eD * κ * (eval a E.eD * eval a (E.lam I.r)))
    have hQeq : (-C (eval a E.eD * κ) * lamLin (E.lamAt a) * (X I.p - X I.q) : MvPolynomial (Fin 8) K) =
        C c * (X I.r - X I.t) * (X I.p - X I.q) := by
      rw [hlamLin_eq a]; simp only [c, map_neg, map_mul]; ring
    rw [hQeq] at hsh
    obtain ⟨e0, e1, e2⟩ := eval_pderiv2_of_shift_sub_mem hsh
    refine ⟨c, ?_, fun v ↦ ?_, fun u v ↦ e2 u v⟩
    · rw [e0]; simp
    · rw [e1 v]; simp [pderiv_mul, pderiv_X]
  have hlev : ∀ F : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ F.vars →
      (∀ a, eval a (gL * E.eD) ≠ 0 → eval (O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a)) F = 0) →
      tauB 1 2 3 (tauB 4 5 6 F) = 0 := by
    intro F hF7 hF
    refine tauB_tauB_eq_zero_of_rename
      (eq_zero_of_generic_level hg' (notMem_three_vars_rename_levelMap hF7)
        (fun a ↦ E.exitAt a) fun a ha ↦ ?_)
    rw [eval_rename, ← loPt_eq_zlev]; exact hF a ha
  -- Apply `w_kappa_decomp`
  have hHrt : ∀ v : Fin 8, v = 1 ∨ v = 2 →
      tauB 1 2 3 (tauB 4 5 6 (pderiv v (pderiv I.r W + pderiv I.t W))) = 0 := by
    intro v hv
    refine hlev _ (notMem_vars_pderiv v (notMem_vars_add (notMem_vars_pderiv I.r hW7)
      (notMem_vars_pderiv I.t hW7))) fun a ha ↦ ?_
    obtain ⟨c, -, -, e2⟩ := hjet a ha
    rw [map_add, map_add, e2 I.r v, e2 I.t v]
    rcases I.hl2 with ⟨_, hr, ht⟩ | ⟨_, hr, ht⟩ <;>
      rcases I.hpqo with ⟨hp, hq', _⟩ | ⟨hp, hq', _⟩ <;>
      rcases hv with rfl | rfl <;>
      simp [hr, ht, hp, hq', pderiv_mul, pderiv_X, Pi.single_apply]
  have hHro : tauB 1 2 3 (tauB 4 5 6 (pderiv I.o (pderiv I.r W))) = 0 := by
    refine hlev _ (notMem_vars_pderiv I.o (notMem_vars_pderiv I.r hW7)) fun a ha ↦ ?_
    obtain ⟨c, -, -, e2⟩ := hjet a ha
    rw [e2 I.r I.o]
    rcases I.hl2 with ⟨_, hr, ht⟩ | ⟨_, hr, ht⟩ <;>
      rcases I.hpqo with ⟨hp, hq', ho⟩ | ⟨hp, hq', ho⟩ <;>
      simp [hr, ht, hp, hq', ho, pderiv_mul, pderiv_X, Pi.single_apply]
  have hH2rt : tauB 1 2 3 (tauB 4 5 6 (pderiv I.r (pderiv I.t W))) = 0 := by
    refine hlev _ (notMem_vars_pderiv I.r (notMem_vars_pderiv I.t hW7)) fun a ha ↦ ?_
    obtain ⟨c, -, -, e2⟩ := hjet a ha
    rw [e2 I.t I.r]
    rcases I.hl2 with ⟨_, hr, ht⟩ | ⟨_, hr, ht⟩ <;>
      rcases I.hpqo with ⟨hp, hq', _⟩ | ⟨hp, hq', _⟩ <;>
      simp [hr, ht, hp, hq', pderiv_mul, pderiv_X, Pi.single_apply]
  obtain ⟨k, w, hkv, hko, hwv, hwdiag, hWdecomp⟩ :=
    w_kappa_decomp (I := I) hW7 hWaff hWs2
      (hlev W hW7 fun a ha ↦ (hjet a ha).choose_spec.1)
      (fun v ↦ hlev _ (notMem_vars_pderiv v hW7) fun a ha ↦ (hjet a ha).choose_spec.2.1 v)
      hHrt hHro hH2rt
  -- Diagonal vanishing of `w`
  have hw_diag : ∀ a0 a1 a2 : K, eval (O2MainConditional.loPt a0 a1 a2 0) w = 0 := by
    intro a0 a1 a2
    have e := congrArg (MvPolynomial.eval (O2MainConditional.loPt a0 a1 a2 0)) hwdiag
    rw [map_zero, tauB, O2ConjSInfra.eval_aeval_subst] at e
    have hpt : (fun v : Fin 8 ↦ MvPolynomial.eval (O2MainConditional.loPt a0 a1 a2 0)
        (Function.update (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 1 (X 3)) 2 (X 3) v)) =
        O2MainConditional.loPt a0 a1 a2 0 := by
      funext v
      match v with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [Function.update, O2MainConditional.loPt]
    rw [hpt] at e; exact e
  -- `k` evaluated at `loPt (a 0) (a 1) (a 2) 0` equals `-(eval a E.eD * κ * lam_r(a))`
  have hpderiv_rp : ∀ (p : Fin 8 → K), p I.t = p I.s → p I.r = p I.s →
      eval p (pderiv I.p (pderiv I.r W)) = eval p k := by
    intro p hts hrs
    have hpr : pderiv I.p (pderiv I.r W) = k + (X I.t - X I.s) * pderiv I.p w := by
      have fkr : I.r ∉ k.vars := fun hm ↦ by
        rcases hkv I.r hm with h | h | h <;>
        · rcases I.hcfg with ⟨hs, hr, ht, hp, hq', ho⟩ | ⟨hs, hr, ht, hp, hq', ho⟩ <;>
            simp [hs, hr, ht, hp, hq', ho] at h
      have fkp : I.p ∉ k.vars := fun hm ↦ by
        rcases hkv I.p hm with h | h | h <;>
        · rcases I.hcfg with ⟨hs, hr, ht, hp, hq', ho⟩ | ⟨hs, hr, ht, hp, hq', ho⟩ <;>
            simp [hs, hr, ht, hp, hq', ho] at h
      have fwr : I.r ∉ w.vars := hwv I.r (by rcases I.hl2 with ⟨_, hr, _⟩ | ⟨_, hr, _⟩ <;> rw [hr] <;> decide)
      rw [hWdecomp]
      rcases I.hcfg with ⟨hs, hr, ht, hp, hq', ho⟩ | ⟨hs, hr, ht, hp, hq', ho⟩ <;>
        (rw [hr] at fkr fwr; rw [hp] at fkp; rw [hs, hr, ht, hp, hq'];
         simp [pderiv_mul, pderiv_X, Pi.single_apply,
           pderiv_eq_zero_of_notMem_vars fkr, pderiv_eq_zero_of_notMem_vars fkp,
           pderiv_eq_zero_of_notMem_vars fwr])
    rw [hpr, map_add, map_mul, map_sub, eval_X, eval_X, hts, sub_self, zero_mul, add_zero]
  have hk_at_up : ∀ a : Fin 3 → K, eval (E.upA a) E.eD ≠ 0 →
      upJet R E a = lamLin (E.lamAt (E.upA a)) * (X 7 - C (E.exitGrad (E.upA a) 2) * X (sOf j)) →
      eval (O2MainConditional.loPt (a 1) (a 2) (E.exitAt a) 0) k = 0 := by
    intro a hDu hup
    have hH : lowJet R E (E.upA a) = lamLin (E.lamAt (E.upA a)) *
        (X 7 - C (E.exitGrad (E.upA a) 2) * X I.s - C (0 : K) * (X I.p - X I.q)) := by
      rw [hIs, map_zero, zero_mul, sub_zero]; exact hup
    have hsh := shift_W_kappa_mem hR hα E I d0 d1 n0 n1 (E.upA a) hDu 0 hH
    simp only [mul_zero, map_zero, neg_zero, zero_mul, sub_zero] at hsh
    have e2 := (eval_jet_of_shift_mem hsh).2.2 I.r I.p
    have heq := hpderiv_rp (O2MainConditional.loPt (E.upA a 0) (E.upA a 1) (E.upA a 2) (E.exitAt (E.upA a)))
      (by rcases I.hl2 with ⟨hs, _, ht⟩ | ⟨hs, _, ht⟩ <;> simp [hs, ht, O2MainConditional.loPt])
      (by rcases I.hl2 with ⟨hs, hr, _⟩ | ⟨hs, hr, _⟩ <;> simp [hs, hr, O2MainConditional.loPt])
    rw [e2] at heq
    rw [heq]
    refine eval_congr_varsK fun v hv ↦ ?_
    rcases hkv v hv with rfl | rfl | rfl
    · simp [ExitData.upA, O2MainConditional.loPt]
    · rcases I.hcfg with ⟨_, _, _, _, _, ho⟩ | ⟨_, _, _, _, _, ho⟩ <;>
        simp [ho, ExitData.upA, O2MainConditional.loPt]
    · rcases I.hcfg with ⟨hs, _, _, _, _, _⟩ | ⟨hs, _, _, _, _, _⟩ <;>
        simp [hs, ExitData.upA, O2MainConditional.loPt]
  -- Nonvanishing of `E.lam I.r` on upper points (since `¬ ∀ v ∈ {1..6}, E.ZUp v`)
  have hZupR : ¬ E.ZUp I.r := by
    intro hZr
    apply hS.zup
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    have hZ123 : ∀ u ∈ ({1, 2, 3} : Finset (Fin 8)), E.ZUp u := fun u hu ↦ by
      show aeval E.upPt (E.lam u) = 0; rw [hE4 u hu, map_zero]
    have hZs : E.ZUp I.s := by show aeval E.upPt (E.lam I.s) = 0; rw [hls, map_zero]
    have hZt : E.ZUp I.t := by
      show aeval E.upPt (E.lam I.t) = 0
      rw [hlamT_eq, map_neg, show aeval E.upPt (E.lam I.r) = 0 from hZr, neg_zero]
    rcases hj01 with rfl | rfl
    · rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hZ123 1 (by decide)
      · exact hZ123 2 (by decide)
      · exact hZ123 3 (by decide)
      · exact hZs
      · exact hZr
      · exact hZt
    · rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hZ123 1 (by decide)
      · exact hZ123 2 (by decide)
      · exact hZ123 3 (by decide)
      · exact hZr
      · exact hZs
      · exact hZt
  -- Generic open set for `prop644_ps_kill`
  have hUpProd : aeval E.upPt (E.eD * E.lam I.r) ≠ 0 :=
    by rw [map_mul]; exact mul_ne_zero (aeval_upPt_eD_ne_zero E hD) hZupR
  obtain ⟨gU, hgU, hgenU⟩ := exists_generic_exit E hD (E.eD * E.lam I.r) hUpProd
  obtain ⟨gUpK, hgUpK, hgenUpK⟩ := hupK
  set gAll : MvPolynomial (Fin 3) K := gU * gUpK * E.eD * E.lam I.r with hgAll
  have hgAll_ne : gAll ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hgU hgUpK) hD) hlamR_ne
  -- Kill `(∂_o k)(a₁, a₂, φ(a₂))` for all `a` with `eval a gAll ≠ 0`
  have hdo_van : ∀ a : Fin 3 → K, eval a gAll ≠ 0 → cd0 + cd1 * a 2 ≠ 0 →
      eval (O2MainConditional.loPt (a 1) (a 2) (-(cn0 + cn1 * a 2) / (cd0 + cd1 * a 2)) 0)
        (pderiv I.o k) = 0 := by
    intro a ha hγa
    simp only [hgAll, map_mul, ne_eq, mul_eq_zero, not_or] at ha
    obtain ⟨⟨⟨hgu, hgupk⟩, hDa⟩, hlra⟩ := ha
    obtain ⟨_, hUpEv⟩ := hgenU a hgu
    rw [map_mul] at hUpEv
    have hDu : eval (E.upA a) E.eD ≠ 0 := left_ne_zero_of_mul hUpEv
    have hlamUp_r : eval (E.upA a) (E.lam I.r) ≠ 0 := right_ne_zero_of_mul hUpEv
    have hφeq : E.exitAt a = -(cn0 + cn1 * a 2) / (cd0 + cd1 * a 2) := by
      simp [ExitData.exitAt, hDrep, hNrep]
    have hφ : E.exitAt a * (cd0 + cd1 * a 2) = -(cn0 + cn1 * a 2) := by
      rw [hφeq, div_mul_cancel₀ _ hγa]
    set lamLo : Fin 8 → K := fun v ↦ eval a E.eD * eval a (E.lam v)
    set lamUp : Fin 8 → K := fun v ↦ eval (E.upA a) E.eD * eval (E.upA a) (E.lam v)
    have hloG := t631_grad hR E hl7 a
    have hupG := t631_grad hR E hl7 (E.upA a)
    have hW_ps : (C cd0 + C cd1 * X I.s) * R -
        pderiv 7 R * ((C cd0 + C cd1 * X I.s) * X 7 + (C cn0 + C cn1 * X I.s)) =
        (X I.p - X I.q) * (X I.r - X I.t) * k + (X I.r - X I.s) * (X I.t - X I.s) * w := by
      rw [← hγrep, ← hδrep]; exact hWdecomp
    rw [← hφeq]
    exact prop644_ps_kill hR hS.ga I hkv hwv hW_ps hγa hφ hκ
      (hloG.1 0) hloG.2
      (by simp [lamLo, hls]) (mul_ne_zero hDa hlra) (by simp [lamLo, hlamT_eq])
      (by simpa [ExitData.upA] using hupG.1 0)
      (fun v ↦ by simpa [ExitData.upA] using hupG.2 v)
      ⟨by simp [lamUp, hl1], by simp [lamUp, hl2], by simp [lamUp, hl3]⟩
      (by simp [lamUp, hls]) (mul_ne_zero hDu hlamUp_r) (by simp [lamUp, hlamT_eq])
      (hw_diag (a 0) (a 1) (a 2))
      (hk_at_up a hDu (hgenUpK a hgupk))
  -- From `∂_o k(a₁, a₂, φ(a₂)) = 0` and `k.degreeOf o ≤ 1`, deduce `∂_o k = 0`, then `k = 0`
  have hs0 : I.s ≠ 0 := s_ne_zero I.hs
  have hdo_vars : ∀ v ∈ (pderiv I.o k).vars, v = 0 ∨ v = I.s := fun v hv ↦ by
    have hvo : v ≠ I.o := fun e ↦ (aff_of_degreeOf_le hko).eq.2 (e ▸ hv)
    have hvk : v ∈ k.vars := by by_contra hnv; exact notMem_vars_pderiv I.o hnv hv
    rcases hkv v hvk with rfl | h | rfl
    · exact Or.inl rfl
    · exact absurd h hvo
    · exact Or.inr rfl
  have hdo_zero : pderiv I.o k = 0 :=
    poly0s_eq_zero_of_mob I.hs hdo_vars hκ hgAll_ne hdo_van
  have hk_vars : ∀ v ∈ k.vars, v = 0 ∨ v = I.s := fun v hv ↦ by
    have hvo : v ≠ I.o := fun e ↦ notMem_vars_of_pderiv_eq_zero hdo_zero (e ▸ hv)
    rcases hkv v hv with rfl | h | rfl
    · exact Or.inl rfl
    · exact absurd h hvo
    · exact Or.inr rfl
  have hk_zero : k = 0 := by
    refine poly0s_eq_zero_of_mob I.hs hk_vars hκ hgAll_ne fun a ha _ ↦ ?_
    simp only [hgAll, map_mul, ne_eq, mul_eq_zero, not_or] at ha
    obtain ⟨⟨⟨hgu, hgupk⟩, _⟩, _⟩ := ha
    obtain ⟨_, hUpEv⟩ := hgenU a hgu
    rw [map_mul] at hUpEv
    have hDu : eval (E.upA a) E.eD ≠ 0 := left_ne_zero_of_mul hUpEv
    have hφeq : E.exitAt a = -(cn0 + cn1 * a 2) / (cd0 + cd1 * a 2) := by
      simp [ExitData.exitAt, hDrep, hNrep]
    rw [← hφeq]
    exact hk_at_up a hDu (hgenUpK a hgupk)
  -- Conclude `κ = 0` at generic points
  refine ⟨gL * E.eD * E.lam I.r, mul_ne_zero (mul_ne_zero hgL hD) hlamR_ne, fun a ha ↦ ?_⟩
  simp only [map_mul, ne_eq, mul_eq_zero, not_or] at ha
  obtain ⟨⟨hga, hDa⟩, hlra⟩ := ha
  obtain ⟨κ, hκa⟩ := hgenL a hga
  have hκa' := hκa; rw [← hIs, ← hIp, ← hIq] at hκa'
  have hsh := shift_W_kappa_mem hR hα E I d0 d1 n0 n1 a hDa κ hκa'
  have hQeq : (-C (eval a E.eD * κ) * lamLin (E.lamAt a) * (X I.p - X I.q) : MvPolynomial (Fin 8) K) =
      C (-(eval a E.eD * κ * (eval a E.eD * eval a (E.lam I.r)))) * (X I.r - X I.t) * (X I.p - X I.q) := by
    rw [hlamLin_eq a]; simp only [map_neg, map_mul]; ring
  rw [hQeq] at hsh
  have e2 := (eval_pderiv2_of_shift_sub_mem hsh).2.2 I.r I.p
  have heq := hpderiv_rp (O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a))
    (by rcases I.hl2 with ⟨hs, _, ht⟩ | ⟨hs, _, ht⟩ <;> simp [hs, ht, O2MainConditional.loPt])
    (by rcases I.hl2 with ⟨hs, hr, _⟩ | ⟨hs, hr, _⟩ <;> simp [hs, hr, O2MainConditional.loPt])
  rw [hk_zero, map_zero] at heq
  rw [heq] at e2
  have hval : MvPolynomial.eval 0 (pderiv I.p (pderiv I.r
      (C (-(MvPolynomial.eval a E.eD * κ * (MvPolynomial.eval a E.eD * MvPolynomial.eval a (E.lam I.r)))) *
        (X I.r - X I.t) * (X I.p - X I.q)))) =
      -(MvPolynomial.eval a E.eD * κ * (MvPolynomial.eval a E.eD * MvPolynomial.eval a (E.lam I.r))) := by
    rcases I.hl2 with ⟨_, hr, ht⟩ | ⟨_, hr, ht⟩ <;>
      rcases I.hpqo with ⟨hp, hq', _⟩ | ⟨hp, hq', _⟩ <;>
      simp [hr, ht, hp, hq', pderiv_mul, pderiv_X, Pi.single_apply]
  rw [hval] at e2
  have hκ0 : κ = 0 := by
    have hmul : (eval a E.eD * eval a E.eD * eval a (E.lam I.r)) * κ = 0 := by linear_combination e2
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (mul_ne_zero hDa hDa) hlra)
  rw [hκa, hκ0, map_zero, zero_mul, sub_zero, mul_comm]

/-- **O2F-82, Proposition 64.4 (`Prop64_4K`)** (characteristic zero). -/
theorem prop64_4K : Prop64_4K (K := K) := by
  intro R E hS hE4 j hj n0 d0 n1 d1 hW2 hlowK hupK
  match j with
  | 0 => exact prop64_4K_core R E hS hE4 0 (Or.inl rfl) hj n0 d0 n1 d1 hW2 hlowK hupK
  | 1 => exact prop64_4K_core R E hS hE4 1 (Or.inr rfl) hj n0 d0 n1 d1 hW2 hlowK hupK
  | 2 =>
    -- `j = 2` (`s = 6`): reduce to `j = 0` (`s = 4`) via `σ₂ = Symmetry.gen 2`
    have hlow0 : Generic3 (fun a ↦ ∃ κ : K, lowJet (rename σ₂ R) E.sigma a =
        lamLin (E.sigma.lamAt a) *
          (X 7 - C (E.sigma.exitGrad a 2) * X (sOf 0) - C κ * (X (pOf 0) - X (qOf 0)))) := by
      refine generic3_imp (fun a ⟨κ, hκ⟩ ↦ ⟨-κ, ?_⟩) hlowK
      rw [lowJet_sigma hS.ma E a, hκ, map_mul, lamLin_sigma hS.eD hS.ord.1 a, ExitData.sigma_exitGrad]
      congr 1
      simp only [sOf, pOf, qOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        map_sub, map_mul, map_neg, rename_C, rename_X,
        gen_two_vals.2.2.1, gen_two_vals.2.2.2.1,
        gen_two_vals.2.2.2.2.1, gen_two_vals.2.2.2.2.2.2.1, gen_two_vals.2.2.2.2.2.2.2]
      ring
    have hup0 : Generic3 (fun a ↦ upJet (rename σ₂ R) E.sigma a =
        lamLin (E.sigma.lamAt (E.sigma.upA a)) *
          (X 7 - C (E.sigma.exitGrad (E.sigma.upA a) 2) * X (sOf 0))) := by
      refine generic3_imp (fun a hup ↦ ?_) hupK
      rw [upJet_sigma hS.ma E a, hup, map_mul, ExitData.sigma_upA,
        lamLin_sigma hS.eD hS.ord.1 (E.upA a), ExitData.sigma_exitGrad]
      congr 1
      simp only [sOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        map_sub, map_mul, rename_C, rename_X,
        gen_two_vals.2.2.2.2.2.2.1, gen_two_vals.2.2.2.2.2.2.2]
    have hj0 : E.sigma.lam (sOf 0) = 0 := by
      show E.lam (σ₂ 4) = 0; rw [gen_two_vals.2.2.2.2.1]; exact hj
    have hres := prop64_4K_core (rename σ₂ R) E.sigma hS.sigma (ExitData.sigma_E4 hE4) 0
      (Or.inl rfl) hj0 n0 d0 n1 d1 hW2 hlow0 hup0
    refine generic3_imp (fun a ha ↦ ?_) hres
    rw [lowJet_sigma hS.ma E a, lamLin_sigma hS.eD hS.ord.1 a, ExitData.sigma_exitGrad] at ha
    have hEq : rename σ₂ (lowJet R E a) =
        rename σ₂ ((X 7 - C (E.exitGrad a 2) * X (sOf 2)) * lamLin (E.lamAt a)) := by
      rw [ha, map_mul, map_sub, map_mul, rename_C, rename_X, rename_X,
        show sOf 2 = 6 from rfl, show sOf 0 = 4 from rfl,
        gen_two_vals.2.2.2.2.2.2.1, gen_two_vals.2.2.2.2.2.2.2]
    exact rename_injective _ (Equiv.injective σ₂) hEq

end Main

end

end IntegrableSystems.CubeType.O2ConjS1
