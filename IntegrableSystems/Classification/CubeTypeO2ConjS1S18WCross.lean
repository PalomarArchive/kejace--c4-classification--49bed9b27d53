module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18WForm

/-!
# S1.8: the cross-ratio family, Proposition 86.11 modulo its GA step (O2F-86r)

Jet tower `docs/conjectures/o2-jet-tower.md` §86.6 (Proposition 86.11), Lemma 47.5; ticket table
`docs/formalization/o2-conjS-S18-tickets.md` §4.

Proposition 86.11 has two parts. The GA part (steps (i)–(iii) of the paper: restriction of the data to
the hyperplanes `{x₁ = x₄}`, `{x₁ = x₂}`, `{x₃ = x₄}`, tops of regular upper cubes, fibre arguments)
shows that `P^{(4)}` and `P^{(5)}` vanish on `S = {t = ψ(X₀)}`, i.e. that `N(X₀, X₆)` divides `P|_{X₅ = X₆}`
and `P|_{X₄ = X₆}`. That part is the named Prop **`Prop86_11Div`** (open). The algebra that follows is
proved here:

* `pi2_of_gZero` (Lemma 47.5, the direction used): `g′ ≡ 0` gives `P = 0` on `Π₂ = {X₄ = X₅ = X₆}`.
* `cross_form`: a multiaffine `P` that vanishes on `Π₂`, with `N(X₀, X₆) ∣ P|_{X₅ = X₆}` and
  `N(X₀, X₆) ∣ P|_{X₄ = X₆}` for a Möbius `ψ`, is `Q⁴·(X₄ − X₆)·N(X₀, X₅) + Q⁵·(X₅ − X₆)·N(X₀, X₄)` with
  `Q⁴, Q⁵` in `X₁, X₂, X₃, X₇` only.
* **`prop86_11_of_div`**: `Prop86_11Div → Prop86_11`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
Not claimed: `Prop86_11Div`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

/-! ## The GA step (open) -/

/-- **Proposition 86.11, GA step** (steps (i)–(iii) of the proof): in the setting of `Prop86_11`,
`P^{(4)}` and `P^{(5)}` vanish on `S = {t = ψ(X₀)}`: `N(X₀, X₆)` divides `P|_{X₅ = X₆}` and
`P|_{X₄ = X₆}`. (The paper shows `P^{(4)}|_S = P^{(6)}|_S = 0`, and `P^{(5)} = −P^{(4)} − P^{(6)}`.) -/
def Prop86_11Div : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K) (v : Fin 8),
  S18Setting R E m → mobDet m ≠ 0 → E.GZero → v ∈ ({1, 2, 3} : Finset (Fin 8)) →
  (∃ w, InD2X0 w ∧ (C (m 0) + C (m 1) * X v) * R =
      pderiv 7 R * nV m v + (X (oth v).1 - X v) * (X (oth v).2 - X v) * w) →
    nX0 m 6 ∣ aeval (Function.update X 5 (X 6)) R ∧ nX0 m 6 ∣ aeval (Function.update X 4 (X 6)) R

/-! ## Lemma 47.5: `g′ ≡ 0` gives `P = 0` on `Π₂` -/

/-- **Lemma 47.5** (the direction `λ₁ ≡ λ₂ ≡ 0 ⇒ P|_{Π₂} = 0`), for a multiaffine rule of type (α). -/
theorem pi2_of_gZero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hα : TypeAlpha R)
    (E : ExitData R) (hg : E.GZero) : tauB 4 5 6 R = 0 := by
  have hA : ∀ k : Fin 8, Aff k R := fun k ↦ aff_of_degreeOf_le (hR k)
  have lg : ∀ k : Fin 8, E.lam k = 0 → rename levelMap (pderiv k R) = 0 := fun k hk ↦ by
    have := E.grad k
    rw [lgrad, hk, map_zero, mul_zero] at this
    exact this
  have h123 : ∀ F : MvPolynomial (Fin 8) K, rename levelMap F = 0 →
      tauB 1 2 3 (tauB 4 5 6 F) = 0 := fun F hF ↦ tauB_tauB_eq_zero_of_rename hF
  have l1 := loc_tauB (K := K) (i := (4 : Fin 8)) (j := 5) (c := 6) (v := (1 : Fin 8)) (by decide) (by decide) (by decide)
  have l2 := loc_tauB (K := K) (i := (4 : Fin 8)) (j := 5) (c := 6) (v := (2 : Fin 8)) (by decide) (by decide) (by decide)
  have l3 := loc_tauB (K := K) (i := (4 : Fin 8)) (j := 5) (c := 6) (v := (3 : Fin 8)) (by decide) (by decide) (by decide)
  refine block_zero (i := 1) (j := 2) (c := 3) (by decide) (by decide) (by decide)
    (aff_aeval l1 (hA 1)) (aff_aeval l2 (hA 2)) (aff_aeval l3 (hA 3)) (h123 R hα) ?_ ?_
  · rw [pderiv_tauB_comm (by decide) (by decide) (by decide)]; exact h123 _ (lg 1 hg.1)
  · rw [pderiv_tauB_comm (by decide) (by decide) (by decide)]; exact h123 _ (lg 2 hg.2)

/-! ## The algebra of the cross-ratio form -/

section Cross

private theorem aff_add'' {k : Fin 8} {p q : MvPolynomial (Fin 8) K} (hp : Aff k p) (hq : Aff k q) :
    Aff k (p + q) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hp
  obtain ⟨c, d, hc, hd, rfl⟩ := hq
  exact ⟨a + c, b + d, notMem_vars_add ha hc, notMem_vars_add hb hd, by ring⟩

/-- Degree exactly one in `X k`. -/
private theorem degreeOf_eq_one {k : Fin 8} {a b : MvPolynomial (Fin 8) K} (ha : k ∉ a.vars)
    (hb : k ∉ b.vars) (ha0 : a ≠ 0) : (X k * a + b).degreeOf k = 1 := by
  apply le_antisymm (Aff.degreeOf_le ⟨a, b, ha, hb, rfl⟩)
  by_contra h
  have h0 : (X k * a + b).degreeOf k = 0 := by omega
  have hk : k ∉ (X k * a + b).vars := fun hm ↦ (mem_vars_iff_degreeOf_ne_zero.mp hm) h0
  have := pderiv_eq_zero_of_notMem_vars hk
  rw [map_add, pderiv_mul, pderiv_X_self, pderiv_eq_zero_of_notMem_vars ha,
    pderiv_eq_zero_of_notMem_vars hb] at this
  exact ha0 (by simpa using this)

private theorem notMem_C {k : Fin 8} (c : K) : k ∉ (C c : MvPolynomial (Fin 8) K).vars := by
  rw [vars_C]; simp

private theorem notMem_X {k u : Fin 8} (h : k ≠ u) : k ∉ (X u : MvPolynomial (Fin 8) K).vars := by
  rw [vars_X]; simpa using h

/-- `C a + C b·X u ≠ 0` when `(a, b) ≠ 0`. -/
private theorem linX_ne_zero {a b : K} (h : a ≠ 0 ∨ b ≠ 0) (u : Fin 8) :
    (C a + C b * X u : MvPolynomial (Fin 8) K) ≠ 0 := by
  intro h0
  have e0 := congrArg (eval (0 : Fin 8 → K)) h0
  have e1 := congrArg (pderiv u) h0
  simp [pderiv_X] at e0 e1
  rcases h with h | h
  · exact h e0
  · exact h e1

/-- One half of the cross-ratio form: `c` affine in `X_s`, free of `X_o`, `X₆`, with
`N(X₀, X₆) ∣ (X_o − X₆)·c|_{X_s = X₆}`, is `N(X₀, X_s)·q` with `q` free of `X₀, X_s, X_o, X₆`. -/
private theorem half {m : Fin 4 → K} (hm : mobDet m ≠ 0) {s o : Fin 8} (hso : s ≠ o) (hs6 : s ≠ 6)
    (ho6 : o ≠ 6) (hs0 : s ≠ 0) (ho0 : o ≠ 0) {cc : MvPolynomial (Fin 8) K} (hs : Aff s cc)
    (ho : o ∉ cc.vars) (h6 : (6 : Fin 8) ∉ cc.vars) (h0 : Aff 0 cc)
    (hdiv : nX0 m 6 ∣ (X o - X 6) * aeval (Function.update X s (X 6)) cc) :
    ∃ q : MvPolynomial (Fin 8) K, (0 : Fin 8) ∉ q.vars ∧ s ∉ q.vars ∧ o ∉ q.vars ∧
      (6 : Fin 8) ∉ q.vars ∧ cc = nX0 m s * q := by
  have m01 : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
    by_contra h; push Not at h; apply hm; rw [mobDet, h.1, h.2]; ring
  have m13 : m 3 ≠ 0 ∨ m 1 ≠ 0 := by
    by_contra h; push Not at h; apply hm; rw [mobDet, h.1, h.2]; ring
  set α := pderiv s cc
  set β := zs s cc
  have fαs : s ∉ α.vars := hs.eq.2
  have fβs : s ∉ β.vars := notMem_vars_zs_self s cc
  have fαo : o ∉ α.vars := notMem_vars_pderiv s ho
  have fβo : o ∉ β.vars := notMem_vars_zs ho
  have fα6 : (6 : Fin 8) ∉ α.vars := notMem_vars_pderiv s h6
  have fβ6 : (6 : Fin 8) ∉ β.vars := notMem_vars_zs h6
  have ecc : cc = X s * α + β := hs.eq.1
  set g := X 6 * α + β with hg
  have eg : aeval (Function.update X s (X 6)) cc = g := by
    conv_lhs => rw [ecc]
    rw [map_add, map_mul, aeval_X, Function.update_self,
      aeval_eq_self fun l hl ↦ Function.update_of_ne (by rintro rfl; exact fαs hl) _ _,
      aeval_eq_self fun l hl ↦ Function.update_of_ne (by rintro rfl; exact fβs hl) _ _]
  rw [eg] at hdiv
  -- `N₆ ∣ g`
  set N := nX0 m 6 with hN
  have hNo : o ∉ N.vars := notMem_vars_add
    (notMem_vars_mul' (notMem_vars_add (notMem_C _) (notMem_vars_mul' (notMem_C _) (notMem_X ho0)))
      (notMem_X ho6))
    (notMem_vars_add (notMem_C _) (notMem_vars_mul' (notMem_C _) (notMem_X ho0)))
  have hNs : s ∉ N.vars := notMem_vars_add
    (notMem_vars_mul' (notMem_vars_add (notMem_C _) (notMem_vars_mul' (notMem_C _) (notMem_X hs0)))
      (notMem_X hs6))
    (notMem_vars_add (notMem_C _) (notMem_vars_mul' (notMem_C _) (notMem_X hs0)))
  have fgo : o ∉ g.vars := notMem_vars_add (notMem_vars_X_mul ho6 fαo) fβo
  have fgs : s ∉ g.vars := notMem_vars_add (notMem_vars_X_mul hs6 fαs) fβs
  obtain ⟨r, hr⟩ := hdiv
  have hq : g = N * pderiv o r := by
    have := congrArg (pderiv o) hr
    rw [pderiv_mul, pderiv_mul, map_sub, pderiv_X_self, pderiv_X_of_ne ho6.symm,
      pderiv_eq_zero_of_notMem_vars fgo, pderiv_eq_zero_of_notMem_vars hNo] at this
    linear_combination this
  set q := pderiv o r
  -- degrees
  have hN6 : N.degreeOf 6 = 1 := by
    rw [show N = X 6 * (C (m 0) + C (m 1) * X 0) + (C (m 2) + C (m 3) * X 0) by rw [hN, nX0]; ring]
    exact degreeOf_eq_one (notMem_vars_add (notMem_C _) (notMem_vars_mul' (notMem_C _)
      (notMem_X (by decide)))) (notMem_vars_add (notMem_C _) (notMem_vars_mul' (notMem_C _)
      (notMem_X (by decide)))) (linX_ne_zero m01 0)
  have hN0 : N.degreeOf 0 = 1 := by
    rw [show N = X 0 * (C (m 3) + C (m 1) * X 6) + (C (m 2) + C (m 0) * X 6) by rw [hN, nX0]; ring]
    exact degreeOf_eq_one (notMem_vars_add (notMem_C _) (notMem_vars_mul' (notMem_C _)
      (notMem_X (by decide)))) (notMem_vars_add (notMem_C _) (notMem_vars_mul' (notMem_C _)
      (notMem_X (by decide)))) (linX_ne_zero m13 6)
  have hNne : N ≠ 0 := fun h ↦ by rw [h, degreeOf_zero] at hN6; omega
  have free : ∀ k : Fin 8, g.degreeOf k ≤ N.degreeOf k → k ∉ q.vars := by
    intro k hk
    by_cases hq0 : q = 0
    · rw [hq0]; simp
    · rw [hq, degreeOf_mul_eq hNne hq0] at hk
      intro hm
      have := mem_vars_iff_degreeOf_ne_zero.mp hm
      omega
  have dg6 : g.degreeOf 6 ≤ 1 := Aff.degreeOf_le ⟨α, β, fα6, fβ6, rfl⟩
  have dg0 : g.degreeOf 0 ≤ 1 :=
    Aff.degreeOf_le (aff_add'' (aff_X_mul (by decide) (aff_pderiv s h0)) (aff_zs hs0 h0))
  refine ⟨q, free 0 (by omega), free s (by rw [degreeOf_eq_zero_of_notMem fgs]; omega),
    free o (by rw [degreeOf_eq_zero_of_notMem fgo]; omega), free 6 (by omega), ?_⟩
  have fq6 : (6 : Fin 8) ∉ q.vars := free 6 (by omega)
  set σ : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
    aeval (Function.update X 6 (X s)) with hσ
  have eq1 : σ g = X s * α + β := by
    rw [hg, hσ, map_add, map_mul, aeval_X, Function.update_self,
      aeval_eq_self fun l hl ↦ Function.update_of_ne (by rintro rfl; exact fα6 hl) _ _,
      aeval_eq_self fun l hl ↦ Function.update_of_ne (by rintro rfl; exact fβ6 hl) _ _]
  have eq2 : σ q = q :=
    aeval_eq_self fun l hl ↦ Function.update_of_ne (by rintro rfl; exact fq6 hl) _ _
  have eN : σ N = nX0 m s := by
    simp [hσ, hN, nX0, Function.update_of_ne (show (0 : Fin 8) ≠ 6 by decide)]
  have e := congrArg σ hq
  rw [eq1, map_mul, eN, eq2] at e
  rw [ecc, e]

private theorem vars_sub_1237 {q : MvPolynomial (Fin 8) K} (h0 : (0 : Fin 8) ∉ q.vars)
    (h4 : (4 : Fin 8) ∉ q.vars) (h5 : (5 : Fin 8) ∉ q.vars) (h6 : (6 : Fin 8) ∉ q.vars) :
    q.vars ⊆ {1, 2, 3, 7} := by
  intro u hu
  fin_cases u <;> simp_all

/-- **The cross-ratio form** (the algebra of Proposition 86.11, step (iii)): a multiaffine `P` that
vanishes on `Π₂`, with `N(X₀, X₆)` dividing `P|_{X₅ = X₆}` and `P|_{X₄ = X₆}` for a Möbius `ψ`, is
`Q⁴(X₁, X₂, X₃; X₇)·(X₄ − X₆)·N(X₀, X₅) + Q⁵(X₁, X₂, X₃; X₇)·(X₅ − X₆)·N(X₀, X₄)`. -/
theorem cross_form {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {m : Fin 4 → K}
    (hm : mobDet m ≠ 0) (h0 : tauB 4 5 6 R = 0)
    (h56 : nX0 m 6 ∣ aeval (Function.update X 5 (X 6)) R)
    (h46 : nX0 m 6 ∣ aeval (Function.update X 4 (X 6)) R) :
    ∃ Q4 Q5 : MvPolynomial (Fin 8) K, Q4.vars ⊆ {1, 2, 3, 7} ∧ Q5.vars ⊆ {1, 2, 3, 7} ∧
      R = Q4 * (X 4 - X 6) * nX0 m 5 + Q5 * (X 5 - X 6) * nX0 m 4 := by
  have hA : ∀ k : Fin 8, Aff k R := fun k ↦ aff_of_degreeOf_le (hR k)
  have bd := block_decomp (i := (4 : Fin 8)) (j := 5) (c := 6) (by decide) (by decide) (by decide)
    (hA 4) (hA 5) (hA 6) h0
  set a := cA 4 5 6 R
  set b := cB 4 5 6 R
  have a4 : (4 : Fin 8) ∉ a.vars := cA_i (by decide) (hA 4)
  have a6 : (6 : Fin 8) ∉ a.vars := cA_c (by decide) (by decide) (hA 6)
  have a5 : Aff 5 a := cA_aff_j (by decide) (hA 5)
  have a0 : Aff 0 a := cA_aff (by decide) (by decide) (by decide) (hA 0)
  have b5 : (5 : Fin 8) ∉ b.vars := cB_j (by decide) (hA 5)
  have b6 : (6 : Fin 8) ∉ b.vars := cB_c (by decide) (by decide) (hA 6)
  have b4 : Aff 4 b := cB_aff_i (hA 4)
  have b0 : Aff 0 b := cB_aff (by decide) (by decide) (by decide) (hA 0)
  have d5 : nX0 m 6 ∣ (X 4 - X 6) * aeval (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (X 6)) a := by
    have e : aeval (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (X 6)) R =
        (X 4 - X 6) * aeval (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (X 6)) a := by
      conv_lhs => rw [bd]
      simp [Function.update_of_ne]
    rwa [e] at h56
  have d4 : nX0 m 6 ∣ (X 5 - X 6) * aeval (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (X 6)) b := by
    have e : aeval (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (X 6)) R =
        (X 5 - X 6) * aeval (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (X 6)) b := by
      conv_lhs => rw [bd]
      simp [Function.update_of_ne]
    rwa [e] at h46
  obtain ⟨q4, f0, f5, f4, f6, ha⟩ := half hm (s := 5) (o := 4) (by decide) (by decide) (by decide)
    (by decide) (by decide) a5 a4 a6 a0 d5
  obtain ⟨q5, g0, g4, g5, g6, hb⟩ := half hm (s := 4) (o := 5) (by decide) (by decide) (by decide)
    (by decide) (by decide) b4 b5 b6 b0 d4
  refine ⟨q4, q5, vars_sub_1237 f0 f4 f5 f6, vars_sub_1237 g0 g4 g5 g6, ?_⟩
  rw [bd, ha, hb]; ring

/-- **O2F-86r, reduced**: Proposition 86.11 from its GA step `Prop86_11Div`. -/
theorem prop86_11_of_div (h : Prop86_11Div (K := K)) : Prop86_11 (K := K) := by
  intro R E m v hS hm hg hv hW
  obtain ⟨h56, h46⟩ := h R E m v hS hm hg hv hW
  exact cross_form hS.ma hm (pi2_of_gZero hS.ma hS.ord.1 E hg) h56 h46

end Cross

end

end IntegrableSystems.CubeType.O2ConjS1
