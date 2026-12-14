module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD2MovingSetup

/-!
# Vertex Complementation for Constant-Exit D2 Shapes (`docs/conjectures/o2-rds-astra.md` Cor 18.4)

This module proves **Corollary 18.4** unconditionally from any nonconstant-exit D2 exclusion
(`D2MovingExcluded`):

* Vertex complementation `revPoly : k ↦ 7 - k` (`CornerReversal.revPoly`, DISTINCT from
  direction-order reversal `1 ↔ 3, 4 ↔ 6`) preserves `GoodRule` and sends every constant-exit
  D2 shape with `d₁ ≥ 1` (`(1,0)` and `(2,0)`, `IsD2ConstPosD1Shape R`) to a nonconstant-exit
  D2 shape (`(0,1)` or `(0,2)`, `IsD2MovingShape (revPoly R)`).
* Combining `O2ResidualFrame.exists_normal_frame_shapes_of_RReg`, the unconditionally proved
  `O2ResidualRReg.rreg_unconditional`, and `D2MovingExcluded`, every irreducible full-support
  split `GoodRule R` with `¬ TypeAlpha R` reduces via an invertible common Möbius map to either
  a `(D1)` normal shape or a constant-exit `(D2)` shape `(0,0)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualD2Complement

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2Thm5Statement
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ResidualFactors
open IntegrableSystems.CubeType.O2ResidualFrame
open IntegrableSystems.CubeType.O2ResidualRReg
open IntegrableSystems.CubeType.O2ResidualD2Moving
open IntegrableSystems.CubeType.O2ConjS
open IntegrableSystems.CubeType.O2ConjS2
open IntegrableSystems.CubeType.CornerReversal

noncomputable section

variable {K : Type*} [Field K]

/-- Target statement of Theorem 18.3: no `GoodRule` has a nonconstant-exit D2 normal shape. -/
def D2MovingExcluded (K : Type*) [Field K] : Prop :=
  ∀ R : MvPolynomial (Fin 8) K, GoodRule R → IsD2MovingShape R → False

/-- Vertex complementation `revPoly` preserves `GoodRule`. -/
theorem goodRule_revPoly [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : GoodRule R) :
    GoodRule (revPoly R) :=
  ⟨polyMA_revPoly hR.1, irreducible_revPoly hR.2.1, vars_revPoly_eq_univ hR.2.2.1,
    (genericAgree_revPoly_iff hR.2.1 hR.1 hR.2.2.1).mpr hR.2.2.2⟩

/-- Helper: `rename Fin.rev` preserves irreducibility on `MvPolynomial (Fin n) K`. -/
private theorem irreducible_rename_finRev {n : ℕ} {p : MvPolynomial (Fin n) K} (hp : Irreducible p) :
    Irreducible (rename Fin.rev p) := by
  refine ⟨fun hu => hp.not_isUnit ?_, fun u v huv => ?_⟩
  · have := hu.map (rename Fin.rev)
    rwa [rename_rename, Function.Involutive.comp_self Fin.rev_involutive, rename_id] at this
  · have hmul : p = rename Fin.rev u * rename Fin.rev v := by
      have := congrArg (rename Fin.rev) huv
      rwa [rename_rename, Function.Involutive.comp_self Fin.rev_involutive, rename_id, map_mul] at this
    rcases hp.isUnit_or_isUnit hmul with hu | hv
    · left
      have := hu.map (rename Fin.rev)
      rwa [rename_rename, Function.Involutive.comp_self Fin.rev_involutive, rename_id] at this
    · right
      have := hv.map (rename Fin.rev)
      rwa [rename_rename, Function.Involutive.comp_self Fin.rev_involutive, rename_id] at this

/-- **Key complement transport (Corollary 18.4)**: vertex complementation `revPoly` (`k ↦ 7 - k`)
sends every constant-exit D2 shape with `d₁ ≥ 1` (`(1,0)` or `(2,0)`) to a nonconstant-exit D2
shape (`(0,1)` or `(0,2)`). -/
theorem isD2MovingShape_revPoly_of_constPosD1 {R : MvPolynomial (Fin 8) K}
    (h : IsD2ConstPosD1Shape R) : IsD2MovingShape (revPoly R) := by
  obtain ⟨S₀, c₀, ς₂, hfac, hS₀, hS₀_d0, hc₀, hc₀_d2, hς₂_ne,
    S₀₂, c₀₂, ς'', hS₂, hc₂, hnassoc, hdS0, hdc1, he2_0, hd1_pos, hS_eq, hc_eq, hς_eq,
    hb1, hb2, hb3⟩ := h
  have hfac_rev := levelPoly_revPoly_of_coords hfac
  -- Under `revPoly`: `S₀' = rename Fin.rev c₀ = rename midToLeft (rename Fin.rev c₀₂)`,
  -- `c₀' = rename Fin.rev S₀ = rename midToRight (rename Fin.rev S₀₂)`, `ς₂' = rename Fin.rev ς₂`
  let S₀' : MvPolynomial (Fin 3) K := rename Fin.rev c₀
  let c₀' : MvPolynomial (Fin 3) K := rename Fin.rev S₀
  let ς₂' : MvPolynomial (Fin 2) K := rename Fin.rev ς₂
  let S₀₂' : MvPolynomial (Fin 2) K := rename Fin.rev c₀₂
  let c₀₂' : MvPolynomial (Fin 2) K := rename Fin.rev S₀₂
  let ς''' : MvPolynomial (Fin 2) K := rename Fin.rev ς''
  have hS₀'_d0 : S₀'.degreeOf 0 = 1 := by
    have := degreeOf_rename_of_injective (p := c₀) (f := (Fin.rev : Fin 3 → Fin 3)) Fin.rev_injective 2
    simpa [S₀', show Fin.rev (2 : Fin 3) = 0 from rfl, hc₀_d2] using this
  have hc₀'_d2 : c₀'.degreeOf 2 = 1 := by
    have := degreeOf_rename_of_injective (p := S₀) (f := (Fin.rev : Fin 3 → Fin 3)) Fin.rev_injective 0
    simpa [c₀', show Fin.rev (0 : Fin 3) = 2 from rfl, hS₀_d0] using this
  have hς₂'_ne : ς₂' ≠ 0 := fun hz =>
    hς₂_ne (rename_injective Fin.rev Fin.rev_injective (hz.trans (map_zero _).symm))
  have hS₀₂'_d0 : S₀₂'.degreeOf 0 = 1 := by
    have := degreeOf_rename_of_injective (p := c₀₂) (f := (Fin.rev : Fin 2 → Fin 2)) Fin.rev_injective 1
    simpa [S₀₂', show Fin.rev (1 : Fin 2) = 0 from rfl, hdc1] using this
  have hS₀₂'_d1 : S₀₂'.degreeOf 1 = 0 := by
    have := degreeOf_rename_of_injective (p := c₀₂) (f := (Fin.rev : Fin 2 → Fin 2)) Fin.rev_injective 0
    simpa [S₀₂', show Fin.rev (0 : Fin 2) = 1 from rfl, he2_0] using this
  have hc₀₂'_d1 : c₀₂'.degreeOf 1 = 1 := by
    have := degreeOf_rename_of_injective (p := S₀₂) (f := (Fin.rev : Fin 2 → Fin 2)) Fin.rev_injective 0
    simpa [c₀₂', show Fin.rev (0 : Fin 2) = 1 from rfl, hdS0] using this
  have hc₀₂'_d0 : c₀₂'.degreeOf 0 = S₀₂.degreeOf 1 := by
    have := degreeOf_rename_of_injective (p := S₀₂) (f := (Fin.rev : Fin 2 → Fin 2)) Fin.rev_injective 1
    simpa [c₀₂', show Fin.rev (1 : Fin 2) = 0 from rfl] using this
  have hς'''_d0 : ς'''.degreeOf 0 = ς''.degreeOf 1 := by
    have := degreeOf_rename_of_injective (p := ς'') (f := (Fin.rev : Fin 2 → Fin 2)) Fin.rev_injective 1
    simpa [ς''', show Fin.rev (1 : Fin 2) = 0 from rfl] using this
  have hς'''_d1 : ς'''.degreeOf 1 = ς''.degreeOf 0 := by
    have := degreeOf_rename_of_injective (p := ς'') (f := (Fin.rev : Fin 2 → Fin 2)) Fin.rev_injective 0
    simpa [ς''', show Fin.rev (0 : Fin 2) = 1 from rfl] using this
  have hnassoc' : ¬ Associated S₀₂' c₀₂' := fun hass => by
    have h1 := hass.map (rename Fin.rev).toRingHom.toMonoidHom
    simp only [S₀₂', c₀₂', AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      RingHom.coe_coe, rename_rename, Function.Involutive.comp_self Fin.rev_involutive, rename_id] at h1
    exact hnassoc h1.symm
  have hS'_eq : S₀' = rename midToLeft S₀₂' := by
    simp only [S₀', S₀₂', hc_eq, rename_rename]
    congr 2; funext i; fin_cases i <;> rfl
  have hc'_eq : c₀' = rename midToRight c₀₂' := by
    simp only [c₀', c₀₂', hS_eq, rename_rename]
    congr 2; funext i; fin_cases i <;> rfl
  have hς'_eq : ς₂' = S₀₂' * c₀₂' * ς''' := by
    simp only [ς₂', S₀₂', c₀₂', ς''', hς_eq, map_mul]; ring
  refine ⟨S₀', c₀', ς₂', hfac_rev, irreducible_rename_finRev hc₀, hS₀'_d0,
    irreducible_rename_finRev hS₀, hc₀'_d2, hς₂'_ne,
    Or.inr ⟨S₀₂', c₀₂', ς''', irreducible_rename_finRev hc₂, irreducible_rename_finRev hS₂,
      hnassoc', hS₀₂'_d0, hc₀₂'_d1, by omega, hS'_eq, hc'_eq, hς'_eq, by omega, by omega, by omega⟩⟩

/-- **Corollary 18.4**: assuming `D2MovingExcluded K` (Theorem 18.3), no `GoodRule` has a
constant-exit D2 shape `(1,0)` or `(2,0)`. -/
theorem d2_constPosD1_false_of_movingExcluded [Infinite K] (hMov : D2MovingExcluded K)
    {R : MvPolynomial (Fin 8) K} (hR : GoodRule R) (h : IsD2ConstPosD1Shape R) : False :=
  hMov (revPoly R) (goodRule_revPoly hR) (isD2MovingShape_revPoly_of_constPosD1 h)

/-- **Unconditional normal-frame reduction to `(D1)` or constant-exit `(D2)` shape `(0,0)`**,
combining `O2ResidualFrame.exists_normal_frame_shapes_of_RReg`, the unconditionally proved
`O2ResidualRReg.rreg_unconditional`, Theorem 18.3 (`D2MovingExcluded`), and Corollary 18.4. -/
theorem exists_normal_frame_d1_or_d2const00 [CharZero K] [IsAlgClosed K]
    (hMov : D2MovingExcluded K) {R : MvPolynomial (Fin 8) K}
    (hR : GoodRule R) (hsp : SplitLevel R) (hnTA : ¬ TypeAlpha R) :
    ∃ g : K × K × K × K, gdet g ≠ 0 ∧
      GoodRule (cubePull R (fun _ ↦ g)) ∧
      (IrrClass (cubePull R (fun _ ↦ g)) → IrrClass R) ∧
      ((∃ (S₀ c₀ : MvPolynomial (Fin 3) K) (ς₂ : MvPolynomial (Fin 2) K),
          levelPoly (cubePull R (fun _ ↦ g)) =
            rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀ ∧
          Irreducible S₀ ∧ S₀.degreeOf 0 = 1 ∧
          Irreducible c₀ ∧ c₀.degreeOf 2 = 1 ∧
          ς₂ ≠ 0 ∧
          Associated S₀ c₀ ∧ c₀.degreeOf 0 = 1 ∧ c₀.degreeOf 1 ≤ 2 ∧ c₀.degreeOf 2 = 1 ∧
          ς₂.degreeOf 0 + c₀.degreeOf 1 ≤ 2 ∧ ς₂.degreeOf 1 + c₀.degreeOf 1 ≤ 2) ∨
        IsD2Const00Shape (cubePull R (fun _ ↦ g))) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨g, hg, hR', hirr, S₀, c₀, ς₂, hfac, hS₀, hS₀_d0, hc₀, hc₀_d2, hς₂_ne, hshape⟩ :=
    exists_normal_frame_shapes_of_RReg hR hsp hnTA rreg_unconditional
  refine ⟨g, hg, hR', hirr, ?_⟩
  rcases hshape with hd1 | hd2
  · exact Or.inl ⟨S₀, c₀, ς₂, hfac, hS₀, hS₀_d0, hc₀, hc₀_d2, hς₂_ne, hd1⟩
  · rcases d2_shapes_partition hfac hS₀ hS₀_d0 hc₀ hc₀_d2 hς₂_ne hd2 with hmov | hpos | h00
    · exact absurd hmov (hMov _ hR')
    · exact absurd hpos (d2_constPosD1_false_of_movingExcluded hMov hR')
    · exact Or.inr h00

end

end IntegrableSystems.CubeType.O2ResidualD2Complement
