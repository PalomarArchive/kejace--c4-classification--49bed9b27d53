module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18R86h
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lin2

/-!
# S1.8, constant exit: case (L) gives `K ≡ 0` (O2F-86f)

Tickets `docs/formalization/o2-conjS-S18-tickets.md` §4 (86f). Jet tower
`docs/conjectures/o2-jet-tower.md` Theorems 65.5, 65.7 (case (L)), Propositions 65.13, 86.5;
review `o2-jet-tower-review-63-70.md` note 7.

* `typeL0_kappa_eq_zero`: if `λ` has a nonzero level-one part and a nonzero level-two part and
  `λ | X₇λ + K(κ)` (`TypeL l 0 κ`), then `κ = 0` (Lemma 56.1: `c` must vanish in both blocks).
* `prop86_5c_notG` (`g′ ≢ 0`, from `LowNF`): case (L) gives `K ≡ 0` (Theorems 65.5, 65.7).
* The `g′ ≡ 0` case (Proposition 86.5) is split into its two pair steps, stated as named Props:
  `Prop86_5Kp` (first pair: `K′ = 0`) and `Prop86_5C0` (second pair: `C₀ ≡ 0`, from `c_m = 0`).
  Its last step ("`K̃ = 0` on `M` and `K̃` does not depend on `a₂`", note 7) is `rem47_1c_of`.
* **`prop86_5c_of`** (char 0): `LowNF → Prop86_5Kp → Prop86_5C0 → Prop86_5c`.

Not claimed: `LowNF` (O2F-83d), `Prop86_5Kp`, `Prop86_5C0`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

/-! ## The algebraic core -/

private theorem blk86f {a b x y z : K} (h : a ≠ 0 ∨ b ≠ 0) (hA : a = 0 ∨ x = 0)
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

/-- **Case (L) with `ε = 0` and both blocks of `λ` nonzero forces `K = 0`** (Lemma 56.1: `c` is
zero in each block, because `λ⁽ⁱ⁾·(c⁽ⁱ⁾·X)` has no pure block-`i` terms in `X₇λ + K`). -/
theorem typeL0_kappa_eq_zero {l : Fin 4 → K} {κ : Fin 2 → Fin 2 → K} (h1 : l 0 ≠ 0 ∨ l 1 ≠ 0)
    (h2 : l 2 ≠ 0 ∨ l 3 ≠ 0) (hL : TypeL l ![0, 0, 0] κ) : κ = 0 := by
  obtain ⟨ℓ, -, hℓ⟩ := hL
  have hl : l ≠ 0 := by
    intro h; rcases h1 with h1 | h1 <;> exact h1 (by simp [h])
  obtain ⟨c, -, -, -, -, hb⟩ := lemma56_1 l ![0, 0, 0] κ hl ⟨ℓ, hℓ⟩
  have ev : ∀ x : Fin 8 → K, x 7 = 0 → eval x (bRule l ![0, 0, 0] κ) =
      -eval x (lamLin l) * ∑ v, c v * x v := by
    intro x hx
    rw [hb]
    simp [hx]
  have E := fun (x : Fin 8 → K) (hx : x 7 = 0) ↦ ev x hx
  have e1 := E ![0, 1, 0, 0, 0, 0, 0, 0] rfl
  have e2 := E ![0, 0, 1, 0, 0, 0, 0, 0] rfl
  have e3 := E ![0, 0, 0, 1, 0, 0, 0, 0] rfl
  have e13 := E ![0, 1, 0, 1, 0, 0, 0, 0] rfl
  have e23 := E ![0, 0, 1, 1, 0, 0, 0, 0] rfl
  have e4 := E ![0, 0, 0, 0, 1, 0, 0, 0] rfl
  have e5 := E ![0, 0, 0, 0, 0, 1, 0, 0] rfl
  have e6 := E ![0, 0, 0, 0, 0, 0, 1, 0] rfl
  have e46 := E ![0, 0, 0, 0, 1, 0, 1, 0] rfl
  have e56 := E ![0, 0, 0, 0, 0, 1, 1, 0] rfl
  have f14 := E ![0, 1, 0, 0, 1, 0, 0, 0] rfl
  have f15 := E ![0, 1, 0, 0, 0, 1, 0, 0] rfl
  have f24 := E ![0, 0, 1, 0, 1, 0, 0, 0] rfl
  have f25 := E ![0, 0, 1, 0, 0, 1, 0, 0] rfl
  simp [bRule, lamLin, Fin.sum_univ_eight] at e1 e2 e3 e13 e23 e4 e5 e6 e46 e56
  obtain ⟨c1, c2, c3⟩ := blk86f h1 e1 e2 e3 e13 e23
  obtain ⟨c4, c5, c6⟩ := blk86f h2 e4 e5 e6 e46 e56
  simp [bRule, lamLin, Fin.sum_univ_eight, c1, c2, c4, c5] at f14 f15 f24 f25
  ext i j
  fin_cases i <;> fin_cases j <;> simp [f14, f15, f24, f25]

/-! ## The rule level -/

variable {R : MvPolynomial (Fin 8) K}

/-- `¬ SubC` gives a nonzero level-two block of `λ`. -/
theorem lam45_ne_of_notSubC {E : ExitData R} (h : ¬ SubC R) : E.lam 4 ≠ 0 ∨ E.lam 5 ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  refine ⟨?_, ?_⟩
  · rw [E.grad 4, hc.1]; simp
  · rw [E.grad 5, hc.2]; simp

/-- `lamAt a` has a nonzero block at the generic point when the corresponding `λ_v` is nonzero. -/
private theorem lamAt_ne_generic {E : ExitData R} (hD : E.eD ≠ 0) {i : Fin 4} {j : Fin 4}
    (hi : E.lam (![1, 2, 4, 5] i) ≠ 0 ∨ E.lam (![1, 2, 4, 5] j) ≠ 0) :
    ∃ p : MvPolynomial (Fin 3) K, p ≠ 0 ∧ ∀ a, eval a p ≠ 0 → E.lamAt a i ≠ 0 ∨ E.lamAt a j ≠ 0 := by
  rcases hi with hi | hj
  · refine ⟨E.eD * E.lam (![1, 2, 4, 5] i), mul_ne_zero hD hi, fun a ha ↦ Or.inl ?_⟩
    simpa [ExitData.lamAt] using ha
  · refine ⟨E.eD * E.lam (![1, 2, 4, 5] j), mul_ne_zero hD hj, fun a ha ↦ Or.inr ?_⟩
    simpa [ExitData.lamAt] using ha

/-- **Theorems 65.5, 65.7, case (L)** (`g′ ≢ 0`, constant exit, from `LowNF`): `K ≡ 0`. -/
theorem prop86_5c_notG (hLow : LowNF (K := K)) (R : MvPolynomial (Fin 8) K) (E : ExitData R)
    (m : Fin 4 → K) (S : S18Setting R E m) (hd : mobDet m = 0) (hG : ¬ E.GZero)
    (hL : IsTypeL R E m) : KZero R E m := by
  obtain ⟨hm, -⟩ := S.psi
  have hG' : E.lam (![1, 2, 4, 5] 0) ≠ 0 ∨ E.lam (![1, 2, 4, 5] 1) ≠ 0 := by
    simp only [ExitData.GZero, not_and_or] at hG
    simpa using hG
  have hH' : E.lam (![1, 2, 4, 5] 2) ≠ 0 ∨ E.lam (![1, 2, 4, 5] 3) ≠ 0 := by
    simpa using lam45_ne_of_notSubC (E := E) S.notC
  obtain ⟨p1, hp1, hp1a⟩ := lamAt_ne_generic S.eD hG'
  obtain ⟨p2, hp2, hp2a⟩ := lamAt_ne_generic S.eD hH'
  obtain ⟨gL, hgL, hLa⟩ := hL
  set lin1 : MvPolynomial (Fin 3) K := C (m 0) + C (m 1) * X 1
  have hl1 : lin1 ≠ 0 := linPsi_ne_zero86 hm 1
  refine ⟨gL * lin1 * p1 * p2, mul_ne_zero (mul_ne_zero (mul_ne_zero hgL hl1) hp1) hp2,
    fun a ha ↦ ?_⟩
  simp only [map_mul, ne_eq, mul_eq_zero, not_or] at ha
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ha
  have h2' : m 0 + m 1 * a 1 ≠ 0 := by simpa [lin1] using h2
  obtain ⟨κ, hκ⟩ := hLow R E m S a h2'
  have hT := hLa a h1 κ hκ
  rw [dpsi_of_mobDet hd] at hκ hT
  have hκ0 : κ = 0 := typeL0_kappa_eq_zero (hp1a a h3) (hp2a a h4) hT
  rw [hκ, hκ0]
  simp [bRule, lamF]

/-- **Proposition 86.5, first pair** (`g′ ≡ 0`, constant exit, case (L)): `K′ = 0`. Open: the paper
proof writes `K′ = −μ(Δ′)(k′·Δ)` and compares part I of the first pair on two regular cubes. -/
def Prop86_5Kp : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → mobDet m = 0 → E.GZero → IsTypeL R E m → KpZero R m

/-- **Proposition 86.5, second pair** (`g′ ≡ 0`, constant exit, case (L), `K′ = 0`): `C₀ ≡ 0` at
the generic upper point. Open: the paper proof uses `C₀ = −(c_m·Δ)·𝒜⁰` (Proposition 65.13) and
part I of the second pair on two regular cubes, which gives `c_m = 0`. -/
def Prop86_5C0 : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → mobDet m = 0 → E.GZero → IsTypeL R E m → KpZero R m → C0Zero R m

/-- **O2F-86f.** `Prop86_5c` from `LowNF` and the two pair steps of Proposition 86.5; the last step
of 86.5 (note 7) is `rem47_1c_of`. -/
theorem prop86_5c_of [CharZero K] (hLow : LowNF (K := K)) (hKp : Prop86_5Kp (K := K))
    (hC0 : Prop86_5C0 (K := K)) : Prop86_5c (K := K) := by
  intro R E m S hd hL
  by_cases hG : E.GZero
  · have hK := hKp R E m S hd hG hL
    exact rem47_1c_of hLow R E m S hd hK (hC0 R E m S hd hG hL hK)
  · exact prop86_5c_notG hLow R E m S hd hG hL

end

end IntegrableSystems.CubeType.O2ConjS1
