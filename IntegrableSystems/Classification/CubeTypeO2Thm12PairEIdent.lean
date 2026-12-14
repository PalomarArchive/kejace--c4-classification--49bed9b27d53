module

public import IntegrableSystems.Classification.CubeTypeO2Thm12PairEGauge
public import IntegrableSystems.Classification.CubeTypeO2Thm12SharedDefs

/-!
# Theorem 10 (e): the exceptional edge pullback (ticket O2F-23)

`edgeE_pull`: for `β ≠ 0`, `L_{cZe} + β·Q_e(−1) = β⁻¹ · (irrPoly .excEdge)(−β x)`, i.e. the pullback of
the exceptional edge quadric `E_{1,−1,1}` by the constant datum `(−β, 0, 0, 1)`; hence the edge
candidate of the `β ≠ 0` branch is of the form required by `Thm12PairOn`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12PairEIdent

open Function Finset MvPolynomial JetCert TropicalCross
open O2MainConditional O2Thm5Segre O2Thm5Cases O2Thm5Family O2Thm5Normal O2Thm5Ident
  O2Thm5Statement O2Thm5KernelBridge O2Thm5SignCase O2SepIrr O2Thm12 O2Thm12Pair O2Thm5CaseE

noncomputable section

variable {K : Type*} [Field K]

theorem edgeE_pull {β : K} (hβ : β ≠ 0) :
    linP cZe + C β * qeM =
      C β⁻¹ * cubePull (irrPoly (IrrRep.excEdge : IrrRep K)) (fun _ ↦ (-β, 0, 0, 1)) := by
  have hE : PolyMA (irrPoly (IrrRep.excEdge : IrrRep K)) := polyMA_irrPoly _
  have e : (fun _ : Fin 8 ↦ ((-β : K), (0 : K), (0 : K), (1 : K))) =
      frame (fun _ ↦ (0 : Fin 5)) (fun _ ↦ -β) (fun _ ↦ 0) := by
    funext w; rfl
  rw [e, cubePull_frame_eq_aeval hE]
  have h : (C β : MvPolynomial (Fin 8) K) * C β⁻¹ = 1 := by
    rw [← C_mul, mul_inv_cancel₀ hβ, C_1]
  rw [linP_cZe]
  simp only [irrPoly, u0EdgeQuad, affSub, map_sub, map_mul, map_add, aeval_X, map_neg, map_one,
    C_0, add_zero, C_1, one_mul, qeM]
  linear_combination (-(-X 0 + X 1 + X 2 + X 3 - X 4 - X 5 - X 6 + X 7 + C β *
    (-(X 0 * X 7) + X 0 * X 5 + X 2 * X 7 - X 2 * X 5 - X 1 * X 3 + X 1 * X 6 + X 3 * X 4 -
      X 4 * X 6 : MvPolynomial (Fin 8) K))) * h

end

end IntegrableSystems.CubeType.O2Thm12PairEIdent
