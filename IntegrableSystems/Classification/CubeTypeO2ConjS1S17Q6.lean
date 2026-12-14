module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17Q5
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17LR
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lin56g

/-!
# S1.7 (Theorem 64.5) from its remaining named steps (O2F-82, lane L52)

**`s1_7_of_steps4`** (characteristic zero): `S1_7` from `Thm55Excl`, `Prop58_1`, `Prop64_2`,
`Prop58_2R` (case (U) and the constant exit of case (L)), the analytic cores `Prop64_3W`,
`Prop64_3Wm` of Proposition 64.3 (`CubeTypeO2ConjS1S17Q3`), the `κ`-branch `Prop64_4K` of
Proposition 64.4 (`CubeTypeO2ConjS1S17Q5`) and `Thm63_1`. `Thm64L1Reg` (`thm64L1Reg`) and
`Lemma56_3g` (`lemma56_3g`) are proved.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

variable {K : Type*} [Field K] [CharZero K]

/-- **S1.7 from its remaining named steps.** -/
theorem s1_7_of_steps4 (h55 : Thm55Excl (K := K)) (h581 : Prop58_1 (K := K))
    (h642 : Prop64_2 (K := K)) (h582 : Prop58_2R (K := K)) (h3 : Prop64_3W (K := K))
    (h3m : Prop64_3Wm (K := K)) (h4 : Prop64_4K (K := K)) (h631 : Thm63_1 (K := K)) :
    S1_7 (K := K) :=
  s1_7_of_steps''' h55 h581 h642 h582 thm64L1Reg (prop64_3R_of h3) (prop64_3Rm_of h3m)
    (prop64_4R_of h4) lemma56_3g h631

end IntegrableSystems.CubeType.O2ConjS1
