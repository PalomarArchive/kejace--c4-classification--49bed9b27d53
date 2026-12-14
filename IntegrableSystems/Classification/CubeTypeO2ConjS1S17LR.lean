module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17LP
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16LUR

/-!
# S1.7, case (U): Remark 47.1 in the form `Rem47_1Shape`, `Rem47_1K` (O2F-82, lane L34)

Jet tower `docs/conjectures/o2-jet-tower.md` §45 (Proposition 45.2 (2)), §47 (Remark 47.1).

From lane L33's `rem47_1` (`CubeTypeO2ConjS1S16LUR`: at `m = (b₀, b₁³, y³, y)` the `X₇`-free part of
the cubic Taylor form is `c0Form κ̃`, `κ̃ᵢⱼ = ∂_{a₂}κᵢⱼ(b₀, b₁)`) and `kapP_upper_zero`,
`kapP_degreeOf_two` (`CubeTypeO2ConjS1S16LUK`):

* `c0Form_eq_zero_of_vanish`: `c0Form κ̃` vanishes on `{X₇ = 0}` only for `κ̃ = 0`;
* `uData_of`: the setting `UData` of `rem47_1` from `S16Setting`, a constant exit and case (U);
* **`rem47_1Shape`**, **`rem47_1K`** (characteristic zero): the named steps `Rem47_1Shape`,
  `Rem47_1K` of `CubeTypeO2ConjS1S17LU`;
* **`s1_7_of_steps'''`**: `S1_7` from the remaining named steps.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

local notation "R3" => MvPolynomial (Fin 3) K

/-- `c0Form κ̃` vanishes on `{X₇ = 0}` only for `κ̃ = 0`. -/
theorem c0Form_eq_zero_of_vanish {κt : Fin 2 → Fin 2 → K}
    (h : ∀ z : Fin 8 → K, z 7 = 0 → eval z (c0Form κt) = 0) : κt = 0 := by
  have h00 := h ![0, 1, 0, 0, 2, 1, 1, 0] rfl
  have h01 := h ![0, 1, 0, 0, 1, 2, 1, 0] rfl
  have h10 := h ![0, 0, 1, 0, 2, 1, 1, 0] rfl
  have h11 := h ![0, 0, 1, 0, 1, 2, 1, 0] rfl
  simp [c0Form] at h00 h01 h10 h11
  norm_num at h00 h01 h10 h11
  funext i j
  fin_cases i <;> fin_cases j <;> simp_all

private theorem s17r_eval_zs7 (F : MvPolynomial (Fin 8) K) (z : Fin 8 → K) (hz : z 7 = 0) :
    eval z (zs 7 F) = eval z F := by
  rw [zs, eval_aeval_s16]
  have e : (fun i ↦ eval z (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0 i)) = z := by
    funext i
    by_cases hi : i = 7
    · subst hi; simp [hz]
    · simp [Function.update, hi]
  rw [e]

variable [CharZero K] {R : MvPolynomial (Fin 8) K}

private theorem s17r_exists_generic {p : (Fin 3 → K) → Prop} (h : Generic3 p) : ∃ a, p a := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨g, hg, hgen⟩ := h
  by_contra hne
  push_neg at hne
  apply hg
  refine MvPolynomial.funext fun a ↦ ?_
  by_contra ha
  exact hne a (hgen a (by simpa using ha))

/-- The setting of `rem47_1` from `S16Setting`, a constant exit and case (U). -/
theorem uData_of {E : ExitData R} (hS : S16Setting R E) {y : K} (hc : E.ConstAt y)
    (hU : UpTriv R E) : UData R E y := by
  have hcc := exit_const_of_upTriv hS.ma hS.ord.1 E hS.eD hS.zup hU
  have hy : ∀ a, E.exitAt a = y := by
    obtain ⟨a₀, ha₀⟩ := s17r_exists_generic hc
    intro a
    rw [← ha₀]
    simp only [ExitData.exitAt]
    rw [eval_eq_of_pderiv_eq_zero (fun i ↦ (hcc i).1) a a₀,
      eval_eq_of_pderiv_eq_zero (fun i ↦ (hcc i).2) a a₀]
  exact ⟨hS.ma, hS.ord.1, hS.eD, hcc, hy, fun b i j ↦ kapP_upper_zero hS hU hcc hy i j b⟩

/-- **Remark 47.1 (shape)**. -/
theorem rem47_1Shape : Rem47_1Shape (K := K) := by
  intro R E y hS hc hU
  have H := uData_of hS hc hU
  refine ⟨1, one_ne_zero, fun a _ ↦
    ⟨fun i j ↦ eval ![a 1, a 2, y] (pderiv 2 (kapP R y i j)), fun z hz ↦ ?_⟩⟩
  have e : upJet3 R E a = homogeneousComponent 3 (trAt (loPt (a 1) (a 2) y y) R) := by
    simp only [upJet3, H.hy]
  rw [e, ← s17r_eval_zs7 _ z hz, rem47_1 H]

/-- **Remark 47.1 (`C₀ ≡ 0 ⇒ K ≡ 0`)**. -/
theorem rem47_1K : Rem47_1K (K := K) := by
  intro R E y hS hc hU hC
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have H := uData_of hS hc hU
  -- `∂_{a₂}κ` vanishes on the upper points, hence everywhere
  have hd : ∀ i j, pderiv 2 (kapP R y i j) = 0 := by
    intro i j
    have hfree : (2 : Fin 3) ∉ (pderiv 2 (kapP R y i j)).vars :=
      notMem_vars_of_pderiv_eq_zero (pderiv_sq_kapP_eq_zero hS.ma E hS.eD H.hc H.hy i j)
    have hgen : Generic3 (fun a ↦ eval ![a 1, a 2, y] (pderiv 2 (kapP R y i j)) = 0) := by
      refine generic3_imp (fun a ha ↦ ?_) hC
      have h0 := c0Form_eq_zero_of_vanish (κt := fun i j ↦
        eval ![a 1, a 2, y] (pderiv 2 (kapP R y i j))) (fun z hz ↦ by
          rw [← rem47_1 H (a 1) (a 2), s17r_eval_zs7 _ z hz]
          have e : upJet3 R E a = homogeneousComponent 3 (trAt (loPt (a 1) (a 2) y y) R) := by
            simp only [upJet3, H.hy]
          rw [← e]; exact ha z hz)
      exact congrFun (congrFun h0 i) j
    refine MvPolynomial.funext fun b ↦ ?_
    rw [eval_congr_two hfree b y, eval_shift_zero_of_generic y hgen b, map_zero]
  have hk : ∀ i j, kapP R y i j = 0 := by
    intro i j
    have hfree : (2 : Fin 3) ∉ (kapP R y i j).vars := notMem_vars_of_pderiv_eq_zero (hd i j)
    refine MvPolynomial.funext fun b ↦ ?_
    rw [eval_congr_two hfree b y, H.k0 b i j, map_zero]
  refine ⟨1, one_ne_zero, fun a _ ↦ ?_⟩
  show lowJet R E a = X 7 * lamLin (E.lamAt a)
  rw [lowJet_eq_kapP hS.ma hS.ord.1 E H.hc H.hy a (eval_ne_zero_of_const E hS.eD H.hc a)]
  have : (fun i j ↦ eval a (kapP R y i j)) = 0 := by
    funext i j; simp [hk i j]
  rw [this, bRule_zero_zero]

/-- **S1.7 from its remaining named steps.** -/
theorem s1_7_of_steps''' (h55 : Thm55Excl (K := K))
    (h581 : Prop58_1 (K := K)) (h642 : Prop64_2 (K := K)) (h582 : Prop58_2R (K := K))
    (h1 : Thm64L1Reg (K := K)) (h3 : Prop64_3R (K := K)) (h3m : Prop64_3Rm (K := K))
    (h4 : Prop64_4R (K := K)) (h563 : Lemma56_3g (K := K)) (h631 : Thm63_1 (K := K)) :
    S1_7 (K := K) :=
  s1_7_of_steps'' h55 h581 h642 rem47_1Shape rem47_1K h582 h1 h3 h3m h4 h563 h631

end

end IntegrableSystems.CubeType.O2ConjS1
