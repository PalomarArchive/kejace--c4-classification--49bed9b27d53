module

public import IntegrableSystems.Classification.CubeTypeO2ListAffineCore

/-! Shared definitions and transport lemmas for `CubeTypeO2ListEdgeQuad`.

The compatibility entry module retains the separate classification and soundness assembly. -/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ListEdgeQuad

open Function Finset MvPolynomial
open O2MainConditional O2ListGA O2ListLattice MixedTwistedOrbit MixedTwistedPole

noncomputable section

variable {K : Type*} [Field K]

/-- A datum where `E_{1,1,0}` is regular with all nineteen values nonzero. -/
def eqCoords : Fin 11 → K := ![5, -1, 1, 4, -5, 3, -2, -5, -3, -4, 1]

private theorem eq_good [CharZero K] :
    (initialOfCoords (eqCoords (K := K))).EightSlopeRegular (evalP (u0EdgeQuad (1 : K) 1 0)) ∧
      ∀ x ∈ (initialOfCoords (eqCoords (K := K))).poleValues (evalP (u0EdgeQuad (1 : K) 1 0)),
        x ≠ 0 := by
  have e : ∀ f : Fin 8 → K, evalP (u0EdgeQuad (1 : K) 1 0) f =
      (f 0 + f 2) * (f 7 + f 5) - (f 1 + f 4) * (f 3 + f 6) := fun f ↦ by
    rw [evalP_u0EdgeQuad]; ring
  constructor
  · norm_num [Initial.EightSlopeRegular, Initial.FacesSat, initialOfCoords, eqCoords, slope,
      solve, e, face, Function.update, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
      Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁, Initial.faceUpper₂,
      Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
      Initial.x₂₃₄]
  · norm_num [Initial.poleValues, initialOfCoords, eqCoords, slope,
      solve, e, face, Function.update, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
      Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, Initial.faceUpper₁, Initial.faceUpper₂,
      Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
      Initial.x₂₃₄, Initial.top₁, Initial.top₂, Initial.top₃, Initial.top₄]

theorem poleRich_u0EdgeQuad_one [CharZero K] : PoleRich (evalP (u0EdgeQuad (1 : K) 1 0)) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact poleRich_of_hom (e := 1) (multiAffine_evalP (polyMA_u0EdgeQuad 1 1 0))
    (fun t f ↦ by rw [evalP_u0EdgeQuad, evalP_u0EdgeQuad]; ring) eq_good.1 eq_good.2

private theorem poleRich_congr {Q Q' : (Fin 8 → K) → K} (h : Q = Q') (hQ : PoleRich Q) :
    PoleRich Q' := h ▸ hQ

/-- **Homogeneous edge quadrics are pole-rich.** -/
theorem poleRich_u0EdgeQuad_hom [CharZero K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    PoleRich (evalP (u0EdgeQuad a b 0)) := by
  -- `E_{a,a,0} = a² E_{1,1,0}`
  have h1 : PoleRich (evalP (u0EdgeQuad a a 0)) := poleRich_congr (by
      funext f; rw [evalP_u0EdgeQuad, evalP_u0EdgeQuad]; ring)
    (poleRich_const_mul (pow_ne_zero 2 ha) poleRich_u0EdgeQuad_one)
  -- the torus `μ = b / a`
  have hμ : b / a ≠ 0 := div_ne_zero hb ha
  have h2 := poleRich_latticeAct (t := 0) hμ (pow_ne_zero 2 hμ)
    (multiAffine_evalP (polyMA_u0EdgeQuad a a 0))
    (fun f ↦ by simp only [add_zero, evalP_u0EdgeQuad]; ring) h1
  rw [latticeAct_zero, twist_u0EdgeQuad, show a * (b / a) = b by field_simp] at h2
  exact poleRich_congr (by funext f; field_simp)
    (poleRich_const_mul (inv_ne_zero (pow_ne_zero 2 hμ)) h2)

/-- **Every edge quadric is pole-rich** (characteristic `0`, `a, b ≠ 0`, any `c`). -/
theorem poleRich_u0EdgeQuad [CharZero K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (c : K) :
    PoleRich (evalP (u0EdgeQuad a b c)) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have h0 := poleRich_u0EdgeQuad_hom ha hb
  by_cases hab : a + b = 0
  · have hb' : b = -a := by linear_combination hab
    subst hb'
    rw [evalP_u0EdgeQuad_exceptional ha, ← latticeAct_one_eq_latShift]
    exact poleRich_latticeAct one_ne_zero one_ne_zero
      (multiAffine_evalP (polyMA_u0EdgeQuad _ _ _))
      (fun f ↦ by simpa using translInv_u0EdgeQuad_anti a f (-c / a)) h0
  · -- a common translation by `c / (a + b)`
    have hMA := polyMA_u0EdgeQuad a b (0 : K)
    have h := (declared_cubePull_of_poleRich hMA h0 (g := (1, c / (a + b), 0, 1))
      (by simp [gdet])).2
    refine poleRich_congr ?_ h
    funext f
    rw [← u0Transl_eq_cubePull hMA]
    have e1 := evalP_u0Transl (c / (a + b)) (u0EdgeQuad a b 0) f
    rw [e1, evalP_u0EdgeQuad, evalP_u0EdgeQuad]
    field_simp
    ring

/-- The expected list closed under all common Möbius images (no witness needed): everything
declared equivalent to a nonzero multiple of an invertible common Möbius image of a multi-affine
base member. -/
def ExpectedListMob (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ (R₀ : MvPolynomial (Fin 8) K) (g : K × K × K × K) (a : K), ExpectedBase R₀ ∧ PolyMA R₀ ∧
    gdet g ≠ 0 ∧ a ≠ 0 ∧ U0DeclEquiv (evalP R) (evalP (C a * cubePull R₀ (fun _ ↦ g)))


end

end IntegrableSystems.CubeType.O2ListEdgeQuad
