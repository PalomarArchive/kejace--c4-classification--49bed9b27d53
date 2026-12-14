/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.TwoTermDeterminants

/-!
# Finite root transfer for the fixed-graph normal form

For `P = a * mobGraph g 3 7 + mobGraph g 0 4 * G`, with `a` independent of slot 7,
a point of the input graph has top slope `a * graphDen g 3`. A nonzero actual
slope therefore protects both factors and determines the affine output root.
All statements work over an arbitrary field extension. They are the elementary
algebra used in Lemma 1 of the reviewed fixed-graph reflection round, draft 1;
no diagonal-factor or face-type conclusion is asserted here.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FixedGraphTransfer

open Function Finset MvPolynomial O2Direct
open MobiusGraphFactor TwoTermDeterminants
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The affine value of the coefficient-field Mobius map in an extension field. -/
def value (g : K × K × K × K) (x : L) : L :=
  (algebraMap K L g.1 * x + algebraMap K L g.2.1) /
    (algebraMap K L g.2.2.1 * x + algebraMap K L g.2.2.2)

theorem value_of_graph {g : K × K × K × K} (hg : gdet g ≠ 0) {x y : L}
    (h : (algebraMap K L g.2.2.1 * x + algebraMap K L g.2.2.2) * y -
      (algebraMap K L g.1 * x + algebraMap K L g.2.1) = 0) :
    algebraMap K L g.2.2.1 * x + algebraMap K L g.2.2.2 ≠ 0 ∧ y = value g x := by
  have hdet : algebraMap K L (gdet g) ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hg
  have hn : algebraMap K L g.2.2.1 * x + algebraMap K L g.2.2.2 ≠ 0 := by
    intro hz
    apply hdet
    simp only [gdet, map_sub, map_mul]
    linear_combination algebraMap K L g.2.2.1 * h +
      (algebraMap K L g.1 - algebraMap K L g.2.2.1 * y) * hz
  refine ⟨hn, ?_⟩
  rw [value, eq_div_iff hn]
  linear_combination h

theorem slope_on_graph (v : Fin 8 → L) {P a G : MvPolynomial (Fin 8) K}
    {g : K × K × K × K} (ha7 : pderiv 7 a = 0)
    (he : P = a * mobGraph g 3 7 + mobGraph g 0 4 * G)
    (hinput : aeval v (mobGraph g 0 4) = 0) :
    aeval v (pderiv 7 P) = aeval v a * aeval v (graphDen g 3) := by
  have h04 : pderiv 7 (mobGraph g 0 4) = 0 := by simp [mobGraph]
  have h37 : pderiv 7 (mobGraph g 3 7) = graphDen g 3 := by simp [mobGraph, graphDen]
  simp only [he, map_add, pderiv_mul, ha7, h04, h37, map_mul,
    hinput, zero_mul, zero_add, add_zero]

theorem output_graph_of_input (v : Fin 8 → L) {P a G : MvPolynomial (Fin 8) K}
    {g : K × K × K × K} (ha7 : pderiv 7 a = 0)
    (he : P = a * mobGraph g 3 7 + mobGraph g 0 4 * G)
    (hinput : aeval v (mobGraph g 0 4) = 0)
    (hP : aeval v P = 0) (hA : aeval v (pderiv 7 P) ≠ 0) :
    aeval v (graphDen g 3) ≠ 0 ∧ aeval v (mobGraph g 3 7) = 0 := by
  have hp : aeval v a * aeval v (graphDen g 3) ≠ 0 := by
    rwa [← slope_on_graph v ha7 he hinput]
  have hz : aeval v a * aeval v (mobGraph g 3 7) = 0 := by
    simpa only [he, map_add, map_mul, hinput, zero_mul, add_zero] using hP
  exact ⟨(mul_ne_zero_iff.mp hp).2, (mul_eq_zero.mp hz).resolve_left (mul_ne_zero_iff.mp hp).1⟩

theorem root_on_graph (v : Fin 8 → L) {P a G : MvPolynomial (Fin 8) K}
    {g : K × K × K × K} (hMA : PolyMA P) (ha7 : pderiv 7 a = 0)
    (he : P = a * mobGraph g 3 7 + mobGraph g 0 4 * G)
    (hinput : aeval v (mobGraph g 0 4) = 0)
    (hA : aeval v (pderiv 7 P) ≠ 0) :
    aeval v (graphDen g 3) ≠ 0 ∧
      -aeval v (evalVarZero 7 P) / aeval v (pderiv 7 P) =
        aeval v (graphNum g 3) / aeval v (graphDen g 3) := by
  have hs := slope_on_graph v ha7 he hinput
  have hp : aeval v a * aeval v (graphDen g 3) ≠ 0 := by rwa [← hs]
  have hn := (mul_ne_zero_iff.mp hp).2
  refine ⟨hn, ?_⟩
  have hsplit := congrArg (aeval v) (eq_pderiv_mul_X_add_of_deg_le_one (hMA 7))
  simp only [map_add, map_mul, aeval_X] at hsplit
  have hg : aeval v (mobGraph g 3 7) =
      aeval v (graphDen g 3) * v 7 - aeval v (graphNum g 3) := by
    simp [mobGraph, graphDen, graphNum]
  have hev : aeval v P = aeval v a *
      (aeval v (graphDen g 3) * v 7 - aeval v (graphNum g 3)) := by
    simp only [he, map_add, map_mul, hinput, zero_mul, add_zero, hg]
  have hB : aeval v (evalVarZero 7 P) = -aeval v a * aeval v (graphNum g 3) := by
    rw [hs] at hsplit
    linear_combination hev - hsplit
  rw [div_eq_div_iff hA hn, hB, hs]
  ring

end
end IntegrableSystems.CubeType.O2DirectPhase3.FixedGraphTransfer
