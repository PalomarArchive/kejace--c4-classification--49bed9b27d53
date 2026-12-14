module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1TopsCfgV3a
public import IntegrableSystems.Classification.CubeTypeO2ConjS1TopsProps

/-!
# S1.8: Proposition 87.3 (`v = 3`, `λ₄ ≡ 0`; lane L53, O2F-86s)

Jet tower `docs/conjectures/o2-jet-tower.md` Proposition 87.3; ticket table
`docs/formalization/o2-conjS-S18-tickets.md` §4. Closes the named Prop `FamCfgV3L4`
(`CubeTypeO2ConjS1TopsProps`), hence `Prop87_3` (`prop87_3`).

When `λ₄ ≡ 0`, `Q⁴` vanishes on the level-one diagonal, so the configurations must use `∂₇Q⁴` on a
coincidence plane of the level-two slots. The W-form `γ(X₃)R = ∂₇R·N₃ + (X₁ − X₃)(X₂ − X₃)·w` splits
along the family on the planes `X₃ = X₁` and `X₃ = X₂`: there `γ·Q⁴ = ∂₇Q⁴·N` (`k3l4_rel`). If
`∂₇Q⁴` vanished on both planes, so would `Q⁴`, and `Q⁴`, affine in `X₃`, would be zero
(`k3l4_plane`). Hence `∂₇Q⁴` is nonzero on the plane `X₃ = X₁` or on `X₃ = X₂`, and one configuration
serves each plane (`scripts/cas/o2-conjS1/s18/tops_config.py` with `Q⁴` allowed on one plane only):

* plane `X₃ = X₁`: the data of V3a (`x₁ = x₂ = x₃`, `x₂₄ = x₁₂`, `x₃₄ = x₁₃`, upper cubes 2, 3), with
  the lower slopes shown nonzero through `ρ∂₇Q⁵` only (`false_k3l4A`);
* plane `X₃ = X₂`: `x₁ = x₂ = x₃`, `x₁₄ = x₁₃`, `x₂₄ = x₂₃`, upper cubes 1, 2, exact tops `ψ(x₁₃)`,
  `ψ(x₂₃)`; slopes `∂₇Q⁴(x₁₂, x₁₃, x₁₃)·(ψ(x₁) − y₁₃₄)·γ(x₁)·(y₁₂₄ − ψ(x₁))` and
  `∂₇Q⁴(x₁₂, x₂₃, x₂₃)·(ψ(x₁) − y₂₃₄)·γ(x₁)·(y₁₂₄ − ψ(x₁))` (`false_k3l4B`).

The hypothesis `ρQ⁴ = 0` itself is not used: the proof only needs `Q⁴ ≠ 0`, `ρ∂₇Q⁵ ≠ 0` and
`ρ∂₇(Q⁴ + Q⁵) ≠ 0`.

* **`k3l4_rel`**, **`k3l4_plane`** (proved).
* **`famCfgV3L4_of`**: `K3L4CfgA → K3L4CfgB → FamCfgV3L4`; **`prop87_3_of_k3l4`**. The two plane
  configurations remain named Props (lane paused).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower
open Function (update update_self update_of_ne)

noncomputable section

variable {K : Type*} [Field K]

/-! ## `∂₇Q⁴` on the planes `X₃ = X₁`, `X₃ = X₂` -/

/-- `X₃ ↦ X_a`. -/
def k3l4s (a : Fin 8) : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
  aeval (update X 3 (X a))

theorem k3l4s_of_notMem {a : Fin 8} {p : MvPolynomial (Fin 8) K} (h : (3 : Fin 8) ∉ p.vars) :
    k3l4s a p = p :=
  aeval_eq_self fun l hl ↦ update_of_ne (by rintro rfl; exact h hl) _ _

theorem k3l4s_famA (a : Fin 8) (m : Fin 4 → K) : k3l4s a (famA m) = famA m := by
  simp [k3l4s, famA, nX0, update]

theorem k3l4s_famB (a : Fin 8) (m : Fin 4 → K) : k3l4s a (famB m) = famB m := by
  simp [k3l4s, famB, nX0, update]

theorem k3l4_u46 {a : Fin 8} (ha : a = 1 ∨ a = 2) {p : MvPolynomial (Fin 8) K} (hp : V1237 p) :
    u46 (k3l4s a p) = k3l4s a p := by
  rw [k3l4s, ← AlgHom.comp_apply, comp_aeval]
  refine aeval_congr_vars8 fun i hi ↦ ?_
  rcases ha with rfl | rfl <;> rcases hp i hi with rfl | rfl | rfl | rfl <;> simp [u46, update]

theorem k3l4_u56 {a : Fin 8} (ha : a = 1 ∨ a = 2) {p : MvPolynomial (Fin 8) K} (hp : V1237 p) :
    u56 (k3l4s a p) = k3l4s a p := by
  rw [k3l4s, ← AlgHom.comp_apply, comp_aeval]
  refine aeval_congr_vars8 fun i hi ↦ ?_
  rcases ha with rfl | rfl <;> rcases hp i hi with rfl | rfl | rfl | rfl <;> simp [u56, update]

/-- **The W-form on the planes `X₃ = X_a`** (`a = 1, 2`): `γ(X_a)·Q⁴ = ∂₇Q⁴·N(X_a, X₇)` there. -/
theorem k3l4_rel {R Q4 Q5 w : MvPolynomial (Fin 8) K} {m : Fin 4 → K} (hm : m 0 ≠ 0 ∨ m 1 ≠ 0)
    (hF : CrossFam R m Q4 Q5)
    (hW : (C (m 0) + C (m 1) * X 3) * R = pderiv 7 R * nV m 3 + (X 1 - X 3) * (X 2 - X 3) * w)
    {a : Fin 8} (ha : a = 1 ∨ a = 2) :
    (C (m 0) + C (m 1) * X a) * k3l4s a Q4 = k3l4s a (pderiv 7 Q4) * nV m a := by
  have h4 := V1237.of_subset hF.v4
  have h5 := V1237.of_subset hF.v5
  have e := congrArg (k3l4s a) hW
  rw [pderiv_seven_fam hF, hF.eq'] at e
  have hX3 : k3l4s a (X 3 : MvPolynomial (Fin 8) K) = X a := by simp [k3l4s]
  have hX1 : k3l4s a (X 1 : MvPolynomial (Fin 8) K) = X 1 := by simp [k3l4s, update]
  have hX2 : k3l4s a (X 2 : MvPolynomial (Fin 8) K) = X 2 := by simp [k3l4s, update]
  have hn : k3l4s a (nV m 3) = nV m a := by simp [k3l4s, nV, update]
  have hD : (X 1 - X a) * (X 2 - X a) = (0 : MvPolynomial (Fin 8) K) := by
    rcases ha with rfl | rfl <;> simp
  have hc : ∀ c : K, k3l4s a (C c : MvPolynomial (Fin 8) K) = C c := fun c ↦ by simp [k3l4s]
  simp only [map_mul, map_add, map_sub, hX3, hX1, hX2, hn, k3l4s_famA, k3l4s_famB, hc] at e
  rw [hD, zero_mul, add_zero] at e
  have key : ((C (m 0) + C (m 1) * X a) * k3l4s a Q4 - k3l4s a (pderiv 7 Q4) * nV m a) * famA m +
      ((C (m 0) + C (m 1) * X a) * k3l4s a Q5 - k3l4s a (pderiv 7 Q5) * nV m a) * famB m = 0 := by
    linear_combination e
  have fix4 : ∀ p : MvPolynomial (Fin 8) K, V1237 p →
      u46 ((C (m 0) + C (m 1) * X a) * k3l4s a p - k3l4s a (pderiv 7 p) * nV m a) =
        (C (m 0) + C (m 1) * X a) * k3l4s a p - k3l4s a (pderiv 7 p) * nV m a := fun p hp ↦ by
    simp only [map_sub, map_mul, k3l4_u46 ha hp, k3l4_u46 ha (hp.pderiv 7)]
    rcases ha with rfl | rfl <;> simp [u46, nV, update]
  have fix5 : ∀ p : MvPolynomial (Fin 8) K, V1237 p →
      u56 ((C (m 0) + C (m 1) * X a) * k3l4s a p - k3l4s a (pderiv 7 p) * nV m a) =
        (C (m 0) + C (m 1) * X a) * k3l4s a p - k3l4s a (pderiv 7 p) * nV m a := fun p hp ↦ by
    simp only [map_sub, map_mul, k3l4_u56 ha hp, k3l4_u56 ha (hp.pderiv 7)]
    rcases ha with rfl | rfl <;> simp [u56, nV, update]
  exact sub_eq_zero.mp (fam_indep hm (fix4 _ h4) (fix5 _ h4) (fix4 _ h5) (fix5 _ h5) key).1

/-- **`∂₇Q⁴` does not vanish on both planes `X₃ = X₁` and `X₃ = X₂`.** -/
theorem k3l4_plane {R Q4 Q5 w : MvPolynomial (Fin 8) K} {m : Fin 4 → K} (hR : PolyMA R)
    (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) (hF : CrossFam R m Q4 Q5)
    (hW : (C (m 0) + C (m 1) * X 3) * R = pderiv 7 R * nV m 3 + (X 1 - X 3) * (X 2 - X 3) * w)
    (hQ : Q4 ≠ 0) : k3l4s 1 (pderiv 7 Q4) ≠ 0 ∨ k3l4s 2 (pderiv 7 Q4) ≠ 0 := by
  by_contra hc
  push Not at hc
  have z : ∀ a : Fin 8, (a = 1 ∨ a = 2) → k3l4s a (pderiv 7 Q4) = 0 → k3l4s a Q4 = 0 :=
    fun a ha h0 ↦ by
      have e := k3l4_rel hm hF hW ha
      rw [h0, zero_mul] at e
      exact (mul_eq_zero.mp e).resolve_left (gam1_ne_zero hm a)
  have z1 := z 1 (Or.inl rfl) hc.1
  have z2 := z 2 (Or.inr rfl) hc.2
  have hG : u56 R = Q4 * ((X 4 - X 6) * nX0 m 6) := by
    have h5 : (5 : Fin 8) ∉ Q4.vars := fun h ↦ by simpa using hF.v4 h
    have h5' : (5 : Fin 8) ∉ Q5.vars := fun h ↦ by simpa using hF.v5 h
    rw [hF.eq', map_add, map_mul, map_mul, u56_famA, u56_famB, u56_of_vars h5, u56_of_vars h5',
      mul_zero, add_zero]
  have hloc : Loc (3 : Fin 8) (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (X 6)) :=
    (loc_X 3).update (by decide) (by simp)
  obtain ⟨A, B, hA, hB, hAB⟩ := aff_aeval hloc (aff_of_degreeOf_le (hR 3))
  have hAB' : u56 R = X 3 * A + B := hAB
  have ev : ∀ a : Fin 8, k3l4s a (u56 R) = X a * A + B := fun a ↦ by
    rw [hAB', map_add, map_mul, k3l4s_of_notMem hA, k3l4s_of_notMem hB]
    simp [k3l4s]
  have e1 := ev 1
  have e2 := ev 2
  rw [hG, map_mul, z1, zero_mul] at e1
  rw [hG, map_mul, z2, zero_mul] at e2
  have hA0 : (X 1 - X 2) * A = 0 := by linear_combination e2 - e1
  have hA0' : A = 0 := (mul_eq_zero.mp hA0).resolve_left (X_sub_X_ne_zero (by decide))
  rw [hA0', mul_zero, zero_add] at e1
  have : Q4 * ((X 4 - X 6) * nX0 m 6) = 0 := by rw [← hG, hAB', hA0', ← e1]; ring
  exact hQ ((mul_eq_zero.mp this).resolve_right
    (mul_ne_zero (X_sub_X_ne_zero (by decide)) (nX0_ne_zero hm 6 (by decide))))


/-! ## Reduction of `FamCfgV3L4` to one configuration per plane -/

/-- **Configuration for the plane `X₃ = X₁`** (open): the data of V3a (`v3aκ`, `v3aF`), lower slopes
nonzero through `ρ∂₇Q⁵` (`famS5_ne_zero` after `X₂ ↦ X₁` and, for faces 0 and 3, `y₈ ↦ y₅`
resp. `y₆ ↦ y₈`); upper slopes `∂₇Q⁴(x₁₂, x₂₃, x₁₂)`, `∂₇Q⁴(x₁₃, x₂₃, x₁₃)` nonzero from `k3l4s 1 ∂₇Q⁴ ≠ 0`. -/
def K3L4CfgA : Prop := Infinite K → ∀ (R Q4 Q5 w : MvPolynomial (Fin 8) K) (m : Fin 4 → K),
  FamGA R Q4 Q5 w m 3 → col1 (pderiv 7 Q5) ≠ 0 → k3l4s 1 (pderiv 7 Q4) ≠ 0 → False

/-- **Configuration for the plane `X₃ = X₂`** (open): `x₁ = x₂ = x₃`, `x₁₄ = x₁₃`, `x₂₄ = x₂₃`
(`κ = ![0, 1, 1, 1, 2, 5, 6, 6, 8, 8, 10]`), upper cubes 0 and 1 (`Fin 4`), exact tops `ψ(y₆)`, `ψ(y₈)`;
lower faces `[y₁,y₁,y₁ | y₅,y₆,y₈]`, `[y₁,y₁,y₂ | y₅,y₆,y₈]`, `[y₁,y₁,y₂ | y₆,y₆,y₁₀]`,
`[y₁,y₁,y₂ | y₈,y₈,y₁₀]`, nonzero via `famS5` (`y₈ ↦ y₅`) and `famS45`; upper slopes
`∂₇Q⁴(y₅,y₆,y₆)·(ψ(y₁) − T₂)·γ(y₁)·(T₁ − ψ(y₁))` and `∂₇Q⁴(y₅,y₈,y₈)·(ψ(y₁) − T₃)·γ(y₁)·(T₁ − ψ(y₁))`. -/
def K3L4CfgB : Prop := Infinite K → ∀ (R Q4 Q5 w : MvPolynomial (Fin 8) K) (m : Fin 4 → K),
  FamGA R Q4 Q5 w m 3 → col1 (pderiv 7 Q5) ≠ 0 → col1 (pderiv 7 Q4 + pderiv 7 Q5) ≠ 0 →
    k3l4s 2 (pderiv 7 Q4) ≠ 0 → False

theorem oth_three : oth (3 : Fin 8) = (1, 2) := by decide

/-- **`FamCfgV3L4` from the two plane configurations.** -/
theorem famCfgV3L4_of (hA : K3L4CfgA (K := K)) (hB : K3L4CfgB (K := K)) :
    FamCfgV3L4 (K := K) := by
  intro hinf R Q4 Q5 w m hG _ hQ d5 d45
  obtain ⟨hR, -, hF, -, hm, -, hW⟩ := id hG
  rw [oth_three] at hW
  rcases k3l4_plane hR hm hF hW hQ with h | h
  · exact hA hinf R Q4 Q5 w m hG d5 h
  · exact hB hinf R Q4 Q5 w m hG d5 d45 h

/-- **Proposition 87.3 from the two plane configurations.** -/
theorem prop87_3_of_k3l4 [Infinite K] (hA : K3L4CfgA (K := K)) (hB : K3L4CfgB (K := K)) :
    Prop87_3 (K := K) :=
  prop87_3_of (famCfgV3L4_of hA hB)

end

end IntegrableSystems.CubeType.O2ConjS1
