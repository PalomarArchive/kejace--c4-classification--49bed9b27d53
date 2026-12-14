module

public import IntegrableSystems.Classification.CubeTypeO2Thm12LevSymMiwa
public import IntegrableSystems.Classification.CubeTypeO2Thm12LevSymEdge
public import IntegrableSystems.Classification.CubeTypeO2Thm12LevSymBinom

/-!
# `Thm12Close` holds (T12.10–T12.12)

Plan `docs/formalization/o2-formalization-plan.md` §5; notes `docs/conjectures/o2-thm12-lean.md`;
jet tower `docs/conjectures/o2-jet-tower.md` §13.4 (the `LevSym` table and "Completeness of the third
column").

* **`levSymTwist_of_T10Rep`**: for every representative that Theorem 10 can produce, every level
  twist by a level symmetry is in `IrrClass` and pole-rich (affine rank-one rules
  `levSymTwist_u0AffPoly`, Miwa forms `levSymTwist_u0MiwaPoly`, edge quadrics
  `levSymTwist_u0EdgeQuad`, binomials `levSymTwist_binomialPoly`).
* **`thm12Close`**: `Thm12Close` holds (algebraically closed, characteristic `0`).
* **`thm12_of_pair`**: the `thm12` input of `O2Thm5Statement.o2_main_decl_irrClass` from
  `Thm12Pair` (Theorem 10) alone.

Not claimed: `Thm12Pair`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12LevSym

open Function Finset MvPolynomial
open O2MainConditional O2Thm5Statement O2SepIrr O2Thm12 O2Thm12Close

variable {K : Type*} [Field K]

/-- **Level twists of the representatives of Theorem 10 are good.** -/
theorem levSymTwist_of_T10Rep [IsAlgClosed K] [CharZero K] {a : IrrRep K} (ha : T10Rep a) :
    LevSymTwist (irrPoly a) := by
  have : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨hv, hs⟩ := ha
  rcases a with (⟨r⟩ | ⟨r⟩ | ⟨l, i⟩ | ⟨k, r⟩ | ⟨p, q, r⟩) | ⟨p, q, r⟩ | _ | ⟨i, κ⟩ | γ
  · exact levSymTwist_u0MiwaPoly hv.1
  · exact levSymTwist_u0EdgeQuad hv.1 0
  · simp [IrrRep.Valid, HomDeclRep.kind] at hv
  · simp [IrrRep.Valid, HomDeclRep.kind] at hv
  · exact levSymTwist_u0AffPoly hv.1.1 hv.1.2.1 hv.1.2.2 0
  · exact levSymTwist_u0AffPoly hv.1 hv.2.1 hv.2.2.1 1
  · exact levSymTwist_u0EdgeQuad (neg_ne_zero.mpr one_ne_zero) 1
  · exact levSymTwist_binomialPoly hv.1 hv.2
  · exact absurd rfl (hs γ)

/-- **`Thm12Close` holds** (algebraically closed, characteristic `0`). -/
theorem thm12Close [IsAlgClosed K] [CharZero K] : Thm12Close (K := K) :=
  thm12Close_of_levSymTwist fun _ ha ↦ levSymTwist_of_T10Rep ha

/-- **The `thm12` input from `Thm12Pair` alone.** -/
theorem thm12_of_pair [IsAlgClosed K] [CharZero K] (hP : Thm12Pair (K := K)) :
    ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → LevelReg R → IrrClass R :=
  thm12_of_pair_close hP thm12Close

end IntegrableSystems.CubeType.O2Thm12LevSym
