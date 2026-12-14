/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.MiddleFixedGraphReflection
public import IntegrableSystems.Classification.O2DirectPhase3.FixedGraphDiagonal

/-!
# The paired diagonal of the middle fixed-graph reflection

On X2=X1 and X6=X5, the literal reflected vector lies on the fixed05/27
surface. The nonzero scalar reflection identity therefore forces the
original paired diagonal restriction to vanish. Every denominator is
checked in the formal rational-function field.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.MiddleFixedGraphReflection
noncomputable section
open Function Finset MvPolynomial O2Direct FixedGraphTransfer SplitDetMobius
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil
variable {K : Type*} [Field K]

/-- The middle scalar reflection and the exact fixed surface force paired diagonal vanishing. -/
theorem paired_vanish_of_scalar {P : MvPolynomial (Fin 8) K}
    {g : K × K × K × K} (hg : gdet g ≠ 0) (hMA : PolyMA P)
    (hgraph : mobGraph g 0 5 ∣ annihilator P g)
    {c : K} (hc0 : c ≠ 0) (hc : pull P g=C c*P) :
    rename FixedGraphDiagonal.diagMap P=0 := by
  let F := RatF (Fin 8) K
  let z : Fin 8 → F := fun k ↦ toRat (X k)
  let x : Fin 8 → F := z ∘ FixedGraphDiagonal.diagMap
  have hd (k : Fin 8) : den g (z k) ≠ 0 := by
    rw [← toRat_denPoly]
    exact toRat_ne_zero_iff.mpr (denPoly_ne_zero hg k)
  have h0 : den g (x 0) ≠ 0 := hd 0
  have h2 : den g (x 2) ≠ 0 := hd 1
  have h3 : den g (x 3) ≠ 0 := hd 3
  have h6 : den g (x 6) ≠ 0 := hd 5
  let v := input g x
  have hv : aeval v (mobGraph g 0 5)=0 := by
    simp only [mobGraph,map_sub,map_mul,map_add,aeval_C,aeval_X]
    change den g (z 1)*value g (z 1)-
      (algebraMap K F g.1*z 1+algebraMap K F g.2.1)=0
    have hd1 : algebraMap K F g.2.2.1*z 1+algebraMap K F g.2.2.2 ≠ 0 := hd 1
    dsimp only [value,den]
    rw [mul_div_cancel₀ _ hd1,sub_self]
  have hPz : aeval v P=0 := vanish_on_graphs hMA hgraph v hv (hd 5) rfl
  have hQz : aeval x (pull P g)=0 := by
    rw [aeval_pull hMA g x h0 h2 h3 h6,hPz,mul_zero]
  have hPx : aeval x P=0 := by
    rw [hc,map_mul,aeval_C] at hQz
    exact (mul_eq_zero.mp hQz).resolve_left ((map_ne_zero (algebraMap K F)).mpr hc0)
  have hren : aeval z (rename FixedGraphDiagonal.diagMap P)=0 := by
    rw [aeval_rename]
    exact hPx
  have hev (Q : MvPolynomial (Fin 8) K) : aeval z Q=toRat Q := by
    simpa only [rename_id,AlgHom.id_apply,id_eq] using (toRat_rename id Q).symm
  exact toRat_injective (by simpa only [hev,map_zero] using hren)

/-- The actual diagonal-type endpoint follows already from the paired identity and face supports. -/
theorem diagTypeFactor_of_scalar {P : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars=univ)
    (hFS : FaceSupportedSplitDets P) {g : K × K × K × K} (hg : gdet g ≠ 0)
    (hgraph : mobGraph g 0 5 ∣ annihilator P g)
    {c : K} (hc0 : c ≠ 0) (hc : pull P g=C c*P) : DiagTypeFactor P :=
  FixedGraphDiagonal.diagTypeFactor_of_paired_vanish hP hMA hvars hFS
    (paired_vanish_of_scalar hg hMA hgraph hc0 hc)

end
end IntegrableSystems.CubeType.O2DirectPhase3.MiddleFixedGraphReflection
