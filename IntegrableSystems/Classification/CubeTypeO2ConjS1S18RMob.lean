module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18R86f

/-!
# S1.8, Möbius exit, `g′ ≡ 0`: Propositions 86.8, 87.2, 87.4 (O2F-86m, 86o, 86p, 86p′)

Tickets `docs/formalization/o2-conjS-S18-tickets.md` §4 (86m, 86o, 86p, 86p′) and §6.1. Jet tower
`docs/conjectures/o2-jet-tower.md` §§86.3, 87 (Lemma 87.1, Propositions 86.8, 87.2, 87.4).

Proved here:
* `typeL_shape`: a lower rule of type (L) with a nonzero level-two part of `λ` is
  `λ·(X₇ − pX₃ − c₁Δ₁ − c₂Δ₂)`: the level-two part of `c` is zero (Lemma 56.1, `ε₂ = 0`).
* `typeL_shape_generic`: the same at the generic level point of a rule (from `LowNF`).
* `singleSupp_shape`: the rules of `SingleSupp v` (`v = 1, 2, 3`) are the shape with `c = p·e_v` (`c = 0` for `v = 3`).
* The assemblies `prop86_8R_of`, `prop87_2_of` from the named steps of the paper proofs.

Named steps (open; each is a rule-level statement of one step of the paper):
* `Prop86_8Kp` (§6.1, new route, no CAS): case (L) on `∅`/`{5}` gives `K′ = 0`;
  `Prop86_8Supp`: case (L) with `K′ = 0` gives `v = 2` (the `τ_l` argument of Prop 86.8).
* `Prop87_2S1` (Prop 87.2 Step 1): case (L) on `{1,2,3,4}` gives `K′ = 0`;
  `Prop87_2S2` (Prop 87.2 Step 2, with Lemma 87.1 = 86p′ inside): then `v ∈ {2, 3}`.
* `Prop87_4` (86p) is stated in `CubeTypeO2ConjS1S18` and stays open here (Steps 1–3 of the paper
  and Lemma 87.1 (2) need the part-I identities of Lemma 86.1 (4) at the rule).

Dependence on 86b (`FirstPairMob`): the paper proofs of the steps `Prop86_8Kp`, `Prop87_2S1` use
part I of the first pair on regular cubes, not the statement of `FirstPairMob`; no assembly below
needs `FirstPairMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

private theorem blkMob {a b x y z : K} (h : a ≠ 0 ∨ b ≠ 0) (hA : a = 0 ∨ x = 0)
    (hB : b = 0 ∨ y = 0) (hC : b + a = 0 ∨ z = 0) (hE : b = 0 ∨ x + z = 0)
    (hF : a = 0 ∨ y + z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  rcases h with ha | hb
  · have hx : x = 0 := hA.resolve_left ha
    have hyz : y + z = 0 := hF.resolve_left ha
    by_cases hb : b = 0
    · have hz : z = 0 := hC.resolve_left (by rw [hb, zero_add]; exact ha)
      exact ⟨hx, by linear_combination hyz - hz, hz⟩
    · have hy : y = 0 := hB.resolve_left hb
      exact ⟨hx, hy, by linear_combination hyz - hy⟩
  · have hy : y = 0 := hB.resolve_left hb
    have hxz : x + z = 0 := hE.resolve_left hb
    by_cases ha : a = 0
    · have hz : z = 0 := hC.resolve_left (by rw [ha, add_zero]; exact hb)
      exact ⟨by linear_combination hxz - hz, hy, hz⟩
    · have hx : x = 0 := hA.resolve_left ha
      exact ⟨hx, hy, by linear_combination hxz - hx⟩

/-- **Case (L) with `ε = (0, p, 0)` and a nonzero level-two part of `λ`**: `ℓ = X₇ − pX₃ − c·Δ`. -/
theorem typeL_shape {l : Fin 4 → K} {p : K} {κ : Fin 2 → Fin 2 → K} (h2 : l 2 ≠ 0 ∨ l 3 ≠ 0)
    (hL : TypeL l ![0, p, 0] κ) :
    ∃ c : Fin 2 → K, bRule l ![0, p, 0] κ = lamF l * (X 7 - C p * X 3 - linD c) := by
  obtain ⟨ℓ, -, hℓ⟩ := hL
  have hl : l ≠ 0 := by
    intro h; rcases h2 with h2 | h2 <;> exact h2 (by simp [h])
  obtain ⟨c, hc0, hc7, hc1, -, hb⟩ := lemma56_1 l ![0, p, 0] κ hl ⟨ℓ, hℓ⟩
  have ev : ∀ x : Fin 8 → K, x 7 = 0 → eval x (bRule l ![0, p, 0] κ) =
      -eval x (lamLin l) * ∑ v, c v * x v := by
    intro x hx
    rw [hb]
    simp [hx]
  have e4 := ev ![0, 0, 0, 0, 1, 0, 0, 0] rfl
  have e5 := ev ![0, 0, 0, 0, 0, 1, 0, 0] rfl
  have e6 := ev ![0, 0, 0, 0, 0, 0, 1, 0] rfl
  have e46 := ev ![0, 0, 0, 0, 1, 0, 1, 0] rfl
  have e56 := ev ![0, 0, 0, 0, 0, 1, 1, 0] rfl
  simp [bRule, lamLin, Fin.sum_univ_eight] at e4 e5 e6 e46 e56
  obtain ⟨c4, c5, c6⟩ := blkMob h2 e4 e5 e6 e46 e56
  refine ⟨![c 1, c 2], ?_⟩
  have hc3 : c 3 = p - c 1 - c 2 := by
    have : c 1 + c 2 + c 3 = p := by simpa using hc1
    linear_combination this
  rw [hb, show lamLin l = lamF l from rfl]
  congr 1
  simp only [Fin.sum_univ_eight, hc0, hc7, c4, c5, c6, hc3]
  simp [linD]
  ring

variable {R : MvPolynomial (Fin 8) K}

/-- **Case (L) at the generic level point** (from `LowNF`): `ℓ_a = X₇ − ψ′(a₁)X₃ − c_a·Δ`. -/
theorem typeL_shape_generic (hLow : LowNF (K := K)) {E : ExitData R} {m : Fin 4 → K}
    (S : S18Setting R E m) (hL : IsTypeL R E m) :
    Generic3 (fun a ↦ ∃ c : Fin 2 → K, jet R a (psiV m (a 1)) 2 =
      lamF (E.lamAt a) * (X 7 - C (dpsi m (a 1)) * X 3 - linD c)) := by
  classical
  obtain ⟨hm, -⟩ := S.psi
  have hH : E.lam 4 ≠ 0 ∨ E.lam 5 ≠ 0 := lam45_ne_of_notSubC S.notC
  set p2 : MvPolynomial (Fin 3) K := E.eD * (if E.lam 4 ≠ 0 then E.lam 4 else E.lam 5)
  have hp2 : p2 ≠ 0 := by
    refine mul_ne_zero S.eD ?_
    split_ifs with h
    · exact h
    · exact hH.resolve_left h
  have hp2a : ∀ a, eval a p2 ≠ 0 → E.lamAt a 2 ≠ 0 ∨ E.lamAt a 3 ≠ 0 := by
    intro a ha
    simp only [p2, map_mul] at ha
    split_ifs at ha with h
    · exact Or.inl (by simpa [ExitData.lamAt] using ha)
    · exact Or.inr (by simpa [ExitData.lamAt] using ha)
  obtain ⟨gL, hgL, hLa⟩ := hL
  set lin1 : MvPolynomial (Fin 3) K := C (m 0) + C (m 1) * X 1
  have hl1 : lin1 ≠ 0 := linPsi_ne_zero86 hm 1
  refine ⟨gL * lin1 * p2, mul_ne_zero (mul_ne_zero hgL hl1) hp2, fun a ha ↦ ?_⟩
  simp only [map_mul, ne_eq, mul_eq_zero, not_or] at ha
  obtain ⟨⟨h1, h2⟩, h3⟩ := ha
  have h2' : m 0 + m 1 * a 1 ≠ 0 := by simpa [lin1] using h2
  obtain ⟨κ, hκ⟩ := hLow R E m S a h2'
  obtain ⟨c, hc⟩ := typeL_shape (hp2a a h3) (hLa a h1 κ hκ)
  exact ⟨c, hκ.trans hc⟩

/-- `SingleSupp v` is the shape of `typeL_shape` with `c = p·e_v`. -/
theorem singleSupp_shape (p : K) (l : Fin 4 → K) :
    lamF l * (X 7 - C p * X 1) = lamF l * (X 7 - C p * X 3 - linD ![p, 0]) ∧
    lamF l * (X 7 - C p * X 2) = lamF l * (X 7 - C p * X 3 - linD ![0, p]) ∧
    lamF l * (X 7 - C p * X 3) = lamF l * (X 7 - C p * X 3 - linD ![0, 0]) := by
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> simp [linD] <;> ring

/-! ## Proposition 86.8 (O2F-86m) -/

/-- **Proposition 86.8, `K′ = 0`** (new route of tickets §6.1, no CAS): Möbius exit, `g′ ≡ 0`,
level-two part `∅` or `{5}`, case (L). The rank-one condition `(k₄, k₅) ∥ h′(a₁)` is closed, so it
holds on `Ψ`: `K′ = μ(Δ′)·(k′·Δ)`; part I of the first pair on two regular cubes gives `k′ = 0`. -/
def Prop86_8Kp : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → mobDet m ≠ 0 → E.GZero → E.lam 4 ≠ 0 → E.lam 6 ≠ 0 → IsTypeL R E m →
    KpZero R m

/-- **Proposition 86.8, the support** (paper proof for `K′ = 0`): the `τ_l` of the second pair are
forms in `ξ_{l·}` with coefficient sum `p₂`; at least two cubes are singular, which on `∅`/`{5}`
forces `c = p₁e₂`. -/
def Prop86_8Supp : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → mobDet m ≠ 0 → E.GZero → E.lam 4 ≠ 0 → E.lam 6 ≠ 0 → IsTypeL R E m →
    KpZero R m → SingleSupp R E m 2

/-- **O2F-86m.** `Prop86_8R` from its two steps. -/
theorem prop86_8R_of (hKp : Prop86_8Kp (K := K)) (hS : Prop86_8Supp (K := K)) :
    Prop86_8R (K := K) := by
  intro R E m S hm hG h4 h6 hL
  exact ⟨2, by decide, hS R E m S hm hG h4 h6 hL (hKp R E m S hm hG h4 h6 hL)⟩

/-! ## Proposition 87.2 (O2F-86o, with Lemma 87.1 = O2F-86p′) -/

/-- **Proposition 87.2, Step 1**: on `Z_lo = {1,2,3,4}`, case (L) gives `K′ = 0` (`k₄ ≡ 0` is closed,
so `K′ = k′(Δ)Δ′₂`; part I on two regular cubes gives `k′ = 0`; if only one cube is regular, then
`c ≡ p₁e₂` or `p₁e₃` and `K = −λ(c·Δ)` vanishes on `Ψ`). -/
def Prop87_2S1 : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → mobDet m ≠ 0 → E.GZero → E.lam 4 = 0 → IsTypeL R E m → KpZero R m

/-- **Proposition 87.2, Step 2** (Lemma 87.1: `c = c(a₁)` and `K̇_{a′} = −μ_{a′}(Δ′)(c(a₂)·Δ)`;
then the `τ_l` of the second pair force `c₁ ≡ 0`, `c₂c₃ ≡ 0`). -/
def Prop87_2S2 : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → mobDet m ≠ 0 → E.GZero → E.lam 4 = 0 → IsTypeL R E m → KpZero R m →
    SingleSupp R E m 2 ∨ SingleSupp R E m 3

/-- **O2F-86o.** `Prop87_2` from its two steps. -/
theorem prop87_2_of (h1 : Prop87_2S1 (K := K)) (h2 : Prop87_2S2 (K := K)) :
    Prop87_2 (K := K) := by
  intro R E m S hm hG h4 hL
  have hK := h1 R E m S hm hG h4 hL
  exact ⟨hK, h2 R E m S hm hG h4 hL hK⟩

end

end IntegrableSystems.CubeType.O2ConjS1
