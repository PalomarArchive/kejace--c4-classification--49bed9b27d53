/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBDiagTypeCtx

/-!
# A divisor context without a three-variable template

The residue-field and free-derivation part of `DiagTypeAux.DivCtx`, with an arbitrary
hypersurface in the eleven initial coordinates. This permits four-variable face
factors. The generic lower-cube lemmas are the algebra underlying Lemmas 3 and 5
of the reviewed round `o2-face-constant-fibre-20261201`, draft 1.

No cube-classification conclusion, GenericAgree consequence, or face-type reduction
is asserted here. There are no imports from the excluded O2 classification routes.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux
open IntegrableSystems.CubeType.O2DirectPhase3.DiagTypeAux

noncomputable section

/-- A hypersurface residue field, together with the partial derivatives in coordinates
absent from its defining polynomial. -/
structure Context (K L : Type*) [Field K] [Field L] [Algebra K L] where
  h : MvPolynomial (Fin 11) K
  ψ : MvPolynomial (Fin 11) K →ₐ[K] L
  D : Fin 11 → Derivation K L L
  ker : ∀ r, ψ r = 0 ↔ h ∣ r
  hD : ∀ w, w ∉ h.vars → ∀ r, D w (ψ r) = ψ (pderiv w r)

namespace Context

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (C : Context K L)

theorem psi_eq_zero {r : MvPolynomial (Fin 11) K} : C.ψ r = 0 ↔ C.h ∣ r := C.ker r

theorem D_psi {w : Fin 11} (hw : w ∉ C.h.vars) (r : MvPolynomial (Fin 11) K) :
    C.D w (C.ψ r) = C.ψ (pderiv w r) := C.hD w hw r

theorem D_X {w : Fin 11} (hw : w ∉ C.h.vars) (v : Fin 11) :
    C.D w (C.ψ (X v)) = if v = w then 1 else 0 := by
  rw [C.D_psi hw, pderiv_X, Pi.single_apply]
  split_ifs <;> simp

/-- A nonzero polynomial on a lower cube survives on a divisor involving an
omitted coordinate. -/
theorem psi_rename_ne {ℓ : Fin 4} {v : Fin 11} (hv : v ∈ C.h.vars)
    (hout : outB ℓ v = true) {G : MvPolynomial (Fin 8) K}
    (hG : G ≠ 0) (hG7 : (7 : Fin 8) ∉ G.vars) : C.ψ (rename (faceMap ℓ) G) ≠ 0 := by
  intro he
  have hr : rename (faceMap ℓ) G ≠ 0 := fun h0 ↦
    hG (rename_injective _ (faceMap_injective ℓ) (by rw [h0, map_zero]))
  have hs := vars_subset_of_dvd hr (C.psi_eq_zero.mp he)
  obtain ⟨s, hsg, hsf⟩ := Finset.mem_image.mp (vars_rename _ _ (hs hv))
  exact of_decide_eq_true hout s (fun e ↦ hG7 (e ▸ hsg)) hsf

variable (P : MvPolynomial (Fin 8) K)

/-- The lower slope and constant coefficient in the residue field. -/
def aL (ℓ : Fin 4) : L := C.ψ (lowerA (evalP P) ℓ)
def bL (ℓ : Fin 4) : L := C.ψ (lowerB (evalP P) ℓ)

/-- Affine lower root; all uses below that differentiate it prove its slope nonzero. -/
def root (ℓ : Fin 4) : L := -C.bL P ℓ / C.aL P ℓ

variable {P}

private theorem top_deriv_ne (hMA : PolyMA P) (hvars : P.vars = univ) : pderiv 7 P ≠ 0 := by
  intro h0
  have he := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
  rw [h0, zero_mul, zero_add] at he
  have hv : (7 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ _
  rw [he] at hv
  exact notMem_vars_evalVarZero 7 P hv

theorem aL_ne [Infinite K] (hMA : PolyMA P) (hvars : P.vars = univ)
    {ℓ : Fin 4} {v : Fin 11} (hv : v ∈ C.h.vars) (hout : outB ℓ v = true) :
    C.aL P ℓ ≠ 0 := by
  rw [aL, lowerA_eq_rename hMA]
  exact C.psi_rename_ne hv hout (top_deriv_ne hMA hvars)
    (notMem_vars_pderiv_of_deg_le_one (hMA 7))

theorem W_ne [Infinite K] (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) {ℓ : Fin 4} {v w : Fin 11}
    (hv : v ∈ C.h.vars) (hout : outB ℓ v = true) (hin : inB ℓ w = true) :
    C.ψ (lowerW (evalP P) w ℓ) ≠ 0 := by
  obtain ⟨s, hs7, rfl⟩ := of_decide_eq_true hin
  rw [lowerW_eq_rename_splitDet hMA ℓ s]
  exact C.psi_rename_ne hv hout (splitDet_ne_zero_of_irrFull hirr hMA hvars hs7)
    (notMem_vars_splitDet_seven hMA s)

/-- Quotient-rule formula on the divisor. -/
theorem D_root {w : Fin 11} (hw : w ∉ C.h.vars) {ℓ : Fin 4} (ha : C.aL P ℓ ≠ 0) :
    C.D w (C.root P ℓ) = -C.ψ (lowerW (evalP P) w ℓ) / C.aL P ℓ ^ 2 := by
  rw [root, Derivation.leibniz_div, map_neg]
  simp only [aL, bL, D_psi C hw, lowerW, map_sub, map_mul, smul_eq_mul]
  unfold aL at ha
  field_simp
  ring

theorem D_root_ne {w : Fin 11} (hw : w ∉ C.h.vars) {ℓ : Fin 4}
    (ha : C.aL P ℓ ≠ 0) (hW : C.ψ (lowerW (evalP P) w ℓ) ≠ 0) :
    C.D w (C.root P ℓ) ≠ 0 := by
  rw [C.D_root hw ha]
  exact div_ne_zero (neg_ne_zero.mpr hW) (pow_ne_zero 2 ha)

private theorem pderiv_rename_out {ℓ : Fin 4} {w : Fin 11} (hout : outB ℓ w = true)
    {G : MvPolynomial (Fin 8) K} (hG7 : (7 : Fin 8) ∉ G.vars) :
    pderiv w (rename (faceMap ℓ) G) = 0 := by
  refine pderiv_eq_zero_of_notMem_vars fun hw ↦ ?_
  obtain ⟨s, hs, hsw⟩ := Finset.mem_image.mp (vars_rename _ _ hw)
  exact of_decide_eq_true hout s (fun e ↦ hG7 (e ▸ hs)) hsw

theorem D_root_out [Infinite K] (hMA : PolyMA P) {w : Fin 11}
    (hw : w ∉ C.h.vars) {ℓ : Fin 4} (ha : C.aL P ℓ ≠ 0) (hout : outB ℓ w = true) :
    C.D w (C.root P ℓ) = 0 := by
  rw [C.D_root hw ha]
  have he : lowerW (evalP P) w ℓ = 0 := by
    rw [lowerW, lowerA_eq_rename hMA, lowerB_eq_rename hMA,
      pderiv_rename_out hout (notMem_vars_pderiv_of_deg_le_one (hMA 7)),
      pderiv_rename_out hout (notMem_vars_evalVarZero 7 P)]
    ring
  rw [he, map_zero, neg_zero, zero_div]

end Context

variable {K : Type*} [Field K]

open Classical in
/-- Construct the context in the actual residue fraction field, not an assumed
extension with hypothetical derivations. -/
def ofPrime (h : MvPolynomial (Fin 11) K) [(Ideal.span {h}).IsPrime] :
    Context K (resF (Ideal.span {h})) where
  h := h
  ψ := psiAlg _
  D w := if hw : w ∉ h.vars then
      LDer _ (pderiv w) (der_mem_span_of (by
        rw [pderiv_eq_zero_of_notMem_vars hw]; exact Ideal.zero_mem _))
    else 0
  ker r := by rw [psiAlg_apply, psi_eq_zero_iff, Ideal.mem_span_singleton]
  hD w hw r := by
    simp only [dite_eq_left hw, psiAlg_apply]
    exact LDer_psi _ _ _ r

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
