module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17LK
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16LU

/-!
# S1.7: Proposition 45.2 (2) in the form `Prop45_2U` (O2F-82, lane L34)

Jet tower `docs/conjectures/o2-jet-tower.md` Proposition 45.2 (2), first half.

* **`prop45_2U`** (characteristic zero): `Prop45_2U` (`CubeTypeO2ConjS1S17LU`), from
  `exit_const_of_upTriv` (lane L33, `CubeTypeO2ConjS1S16LU`): in case (U) the exit is a constant.
* **`s1_7_of_steps''`**: `S1_7` from the remaining named steps (`Prop45_2U` and `Lemma45_1R`
  discharged).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- **Proposition 45.2 (2)**: in case (U) the exit is a constant. -/
theorem prop45_2U : Prop45_2U (K := K) := by
  intro R E hS hU
  have hc := exit_const_of_upTriv hS.ma hS.ord.1 E hS.eD hS.zup hU
  refine ⟨E.exitAt 0, ⟨1, one_ne_zero, fun a _ ↦ ?_⟩⟩
  simp only [ExitData.exitAt]
  rw [eval_eq_of_pderiv_eq_zero (fun i ↦ (hc i).1) a 0,
    eval_eq_of_pderiv_eq_zero (fun i ↦ (hc i).2) a 0]

/-- **S1.7 from its remaining named steps.** -/
theorem s1_7_of_steps'' (h55 : Thm55Excl (K := K))
    (h581 : Prop58_1 (K := K)) (h642 : Prop64_2 (K := K)) (hSh : Rem47_1Shape (K := K))
    (hRK : Rem47_1K (K := K)) (h582 : Prop58_2R (K := K))
    (h1 : Thm64L1Reg (K := K)) (h3 : Prop64_3R (K := K)) (h3m : Prop64_3Rm (K := K))
    (h4 : Prop64_4R (K := K)) (h563 : Lemma56_3g (K := K)) (h631 : Thm63_1 (K := K)) :
    S1_7 (K := K) :=
  s1_7_of_steps' h55 prop45_2U h581 h642 hSh hRK h582 h1 h3 h3m h4 h563 h631

end

end IntegrableSystems.CubeType.O2ConjS1
