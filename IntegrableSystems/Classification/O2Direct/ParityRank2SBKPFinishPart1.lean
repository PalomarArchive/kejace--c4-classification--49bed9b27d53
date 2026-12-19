module

public import IntegrableSystems.Classification.O2Direct.ParityRank2SBKP
public import IntegrableSystems.Classification.O2Direct.MobiusOneForm
public import IntegrableSystems.Classification.CubeTypeConjEBlowup

/-!
# O2-PAR2 Case 3 Completion (`ParityRank2SBKPFinish`)

Zero-Singular, purely algebraic completion of Theorem 4.1 (`IsPivotRank3 d → P = C κ * sBKPγ g`):
1. `mobProp_of_crPencil_genericAgree` (Step A): setting `x₁ = x₃` in `RatF (Fin 11) K` and
   differentiating `up₁` in `x₃₄` forces `MobProp g₇ g₀` in one stroke.
2. `crossPoly_untwisted_of_crPencil` (Step B): diagonal `PGL₂`-invariance of `crE1, crE2` transports
   `crossPoly (evalP P_c^g) i j = 0` to `crossPoly (evalP P_c) i j = 0` in `RatF (Fin 11) K`.
3. `sBKP_coeffs_of_untwisted_crossPoly` (Step C): `O(t)` expansion at `x₁ = t, x₃ = 0, x₁₂ = x₁₃ = 1`
   with free `x₃₄ = r`, plus two concrete integer points `z₁, z₂`, forces `c₁₁ = c₂₂ = c₁₂ + c₂₁ = 0`.
4. `sBKPγ_of_cr_pencil`: combines Steps A–C to give `P = C κ * sBKPγ g₀`.
5. `sBKPγ_of_isPivotRank3`: combines `exists_pivot_space_of_lowerRank4`, `sl2_aut_inner`,
   `sl2_inv_even_span_crE1_crE2`, `sl2_inv_odd_span_crO1_crO2`, and `sBKPγ_of_cr_pencil`.

Zero dependency on `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`, `CubeTypeO2Residual*`, or
`CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial
open ParityPencil ConfluentSBKP O2ListLevelTwist ConjE

noncomputable section

variable {K : Type*} [Field K]

/-! ## 1. Homogenization of twisted cross-ratio pencils -/

/-- The twisted cross-ratio pencil `∑ c_{ij} e_i^{g₀} o_j^{g₇}`. -/
def crPencil (c11 c12 c21 c22 : K) (g0 g7 : K × K × K × K) : MvPolynomial (Fin 8) K :=
  C c11 * crE1Twist g0 * crO1Twist g7 + C c12 * crE1Twist g0 * crO2Twist g7 +
  C c21 * crE2Twist g0 * crO1Twist g7 + C c22 * crE2Twist g0 * crO2Twist g7

theorem polyMA_crPencil (c11 c12 c21 c22 : K) (g0 g7 : K × K × K × K) :
    PolyMA (crPencil c11 c12 c21 c22 g0 g7) := by
  have hE1 : PolyMA (crE1Twist g0) := by
    intro v
    have h1 : ((C g0.2.2.2 * X 0 - C g0.2.1) - X 4 * (C g0.1 - C g0.2.2.1 * X 0) :
        MvPolynomial (Fin 8) K).degreeOf v ≤ if v = 0 ∨ v = 4 then 1 else 0 := by
      refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_sub_le v _ _).trans (max_le ((degreeOf_C_mul_le _ _ _).trans ?_) (by simp))
        rw [degreeOf_X]; split_ifs <;> omega
      · refine (degreeOf_mul_le v _ _).trans ?_
        have hx4 : (X 4 : MvPolynomial (Fin 8) K).degreeOf v = if v = 4 then 1 else 0 := degreeOf_X v 4
        have hx0 : (C g0.1 - C g0.2.2.1 * X 0 : MvPolynomial (Fin 8) K).degreeOf v ≤ if v = 0 then 1 else 0 := by
          refine (degreeOf_sub_le v _ _).trans (max_le (by simp) ((degreeOf_C_mul_le _ _ _).trans ?_))
          rw [degreeOf_X]
        fin_cases v <;> simp at hx4 hx0 ⊢ <;> omega
    have h2 : (X 5 - X 6 : MvPolynomial (Fin 8) K).degreeOf v ≤ if v = 5 ∨ v = 6 then 1 else 0 := by
      refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_) <;> (rw [degreeOf_X]; split_ifs <;> omega)
    refine (degreeOf_mul_le v _ _).trans ?_
    fin_cases v <;> simp at h1 h2 ⊢ <;> omega
  have hE2 : PolyMA (crE2Twist g0) := by
    intro v
    have h1 : ((C g0.2.2.2 * X 0 - C g0.2.1) - X 5 * (C g0.1 - C g0.2.2.1 * X 0) :
        MvPolynomial (Fin 8) K).degreeOf v ≤ if v = 0 ∨ v = 5 then 1 else 0 := by
      refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_sub_le v _ _).trans (max_le ((degreeOf_C_mul_le _ _ _).trans ?_) (by simp))
        rw [degreeOf_X]; split_ifs <;> omega
      · refine (degreeOf_mul_le v _ _).trans ?_
        have hx5 : (X 5 : MvPolynomial (Fin 8) K).degreeOf v = if v = 5 then 1 else 0 := degreeOf_X v 5
        have hx0 : (C g0.1 - C g0.2.2.1 * X 0 : MvPolynomial (Fin 8) K).degreeOf v ≤ if v = 0 then 1 else 0 := by
          refine (degreeOf_sub_le v _ _).trans (max_le (by simp) ((degreeOf_C_mul_le _ _ _).trans ?_))
          rw [degreeOf_X]
        fin_cases v <;> simp at hx5 hx0 ⊢ <;> omega
    have h2 : (X 4 - X 6 : MvPolynomial (Fin 8) K).degreeOf v ≤ if v = 4 ∨ v = 6 then 1 else 0 := by
      refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_) <;> (rw [degreeOf_X]; split_ifs <;> omega)
    refine (degreeOf_mul_le v _ _).trans ?_
    fin_cases v <;> simp at h1 h2 ⊢ <;> omega
  have hO1 : PolyMA (crO1Twist g7) := by
    intro v
    have h1 : (X 1 - X 2 : MvPolynomial (Fin 8) K).degreeOf v ≤ if v = 1 ∨ v = 2 then 1 else 0 := by
      refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_) <;> (rw [degreeOf_X]; split_ifs <;> omega)
    have h2 : (X 3 * (C g7.2.2.1 * X 7 + C g7.2.2.2) - (C g7.1 * X 7 + C g7.2.1) :
        MvPolynomial (Fin 8) K).degreeOf v ≤ if v = 3 ∨ v = 7 then 1 else 0 := by
      refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le v _ _).trans ?_
        have hx3 : (X 3 : MvPolynomial (Fin 8) K).degreeOf v = if v = 3 then 1 else 0 := degreeOf_X v 3
        have hx7 : (C g7.2.2.1 * X 7 + C g7.2.2.2 : MvPolynomial (Fin 8) K).degreeOf v ≤ if v = 7 then 1 else 0 := by
          refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_C_mul_le _ _ _).trans ?_) (by simp))
          rw [degreeOf_X]
        fin_cases v <;> simp at hx3 hx7 ⊢ <;> omega
      · refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_C_mul_le _ _ _).trans ?_) (by simp))
        rw [degreeOf_X]; split_ifs <;> omega
    refine (degreeOf_mul_le v _ _).trans ?_
    fin_cases v <;> simp at h1 h2 ⊢ <;> omega
  have hO2 : PolyMA (crO2Twist g7) := by
    intro v
    have h1 : (X 1 - X 3 : MvPolynomial (Fin 8) K).degreeOf v ≤ if v = 1 ∨ v = 3 then 1 else 0 := by
      refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_) <;> (rw [degreeOf_X]; split_ifs <;> omega)
    have h2 : (X 2 * (C g7.2.2.1 * X 7 + C g7.2.2.2) - (C g7.1 * X 7 + C g7.2.1) :
        MvPolynomial (Fin 8) K).degreeOf v ≤ if v = 2 ∨ v = 7 then 1 else 0 := by
      refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le v _ _).trans ?_
        have hx2 : (X 2 : MvPolynomial (Fin 8) K).degreeOf v = if v = 2 then 1 else 0 := degreeOf_X v 2
        have hx7 : (C g7.2.2.1 * X 7 + C g7.2.2.2 : MvPolynomial (Fin 8) K).degreeOf v ≤ if v = 7 then 1 else 0 := by
          refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_C_mul_le _ _ _).trans ?_) (by simp))
          rw [degreeOf_X]
        fin_cases v <;> simp at hx2 hx7 ⊢ <;> omega
      · refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_C_mul_le _ _ _).trans ?_) (by simp))
        rw [degreeOf_X]; split_ifs <;> omega
    refine (degreeOf_mul_le v _ _).trans ?_
    fin_cases v <;> simp at h1 h2 ⊢ <;> omega
  have hE1v : (crE1Twist g0).vars ⊆ evenSlots := by
    classical
    refine (vars_mul _ _).trans (union_subset ?_ ((vars_sub_subset _).trans (by
      intro v hv; fin_cases v <;> simp_all [evenSlots])))
    refine (vars_sub_subset _).trans (union_subset
      ((vars_sub_subset _).trans (union_subset ((vars_mul _ _).trans (by simp [evenSlots])) (by simp)))
      ((vars_mul _ _).trans (union_subset (by simp [evenSlots])
        ((vars_sub_subset _).trans (union_subset (by simp) ((vars_mul _ _).trans (by simp [evenSlots])))))))
  have hE2v : (crE2Twist g0).vars ⊆ evenSlots := by
    classical
    refine (vars_mul _ _).trans (union_subset ?_ ((vars_sub_subset _).trans (by
      intro v hv; fin_cases v <;> simp_all [evenSlots])))
    refine (vars_sub_subset _).trans (union_subset
      ((vars_sub_subset _).trans (union_subset ((vars_mul _ _).trans (by simp [evenSlots])) (by simp)))
      ((vars_mul _ _).trans (union_subset (by simp [evenSlots])
        ((vars_sub_subset _).trans (union_subset (by simp) ((vars_mul _ _).trans (by simp [evenSlots])))))))
  have hO1v : (crO1Twist g7).vars ⊆ oddSlots := by
    classical
    refine (vars_mul _ _).trans (union_subset ((vars_sub_subset _).trans (by simp [oddSlots])) ?_)
    refine (vars_sub_subset _).trans (union_subset
      ((vars_mul _ _).trans (union_subset (by simp [oddSlots])
        ((vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (by simp [oddSlots])) (by simp)))))
      ((vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (by simp [oddSlots])) (by simp))))
  have hO2v : (crO2Twist g7).vars ⊆ oddSlots := by
    classical
    refine (vars_mul _ _).trans (union_subset ((vars_sub_subset _).trans (by simp [oddSlots])) ?_)
    refine (vars_sub_subset _).trans (union_subset
      ((vars_mul _ _).trans (union_subset (by simp [oddSlots])
        ((vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (by simp [oddSlots])) (by simp)))))
      ((vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (by simp [oddSlots])) (by simp))))
  have hprod : ∀ (c : K) (E O : MvPolynomial (Fin 8) K), PolyMA E → PolyMA O →
      E.vars ⊆ evenSlots → O.vars ⊆ oddSlots → PolyMA (C c * E * O) := by
    intro c E O hE hO hEv hOv v
    refine (degreeOf_mul_le v _ _).trans ?_
    have h1 : (C c * E).degreeOf v ≤ E.degreeOf v := degreeOf_C_mul_le _ _ _
    by_cases hv : v ∈ evenSlots
    · have hO0 : O.degreeOf v = 0 := by
        by_contra hne
        exact disjoint_left.mp disjoint_evenSlots_oddSlots hv (hOv (mem_vars_iff_degreeOf_ne_zero.mpr hne))
      have := hE v; omega
    · have hE0 : E.degreeOf v = 0 := by
        by_contra hne; exact hv (hEv (mem_vars_iff_degreeOf_ne_zero.mpr hne))
      have := hO v; omega
  intro v
  refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_add_le v _ _).trans (max_le
    ((degreeOf_add_le v _ _).trans (max_le
      (hprod c11 _ _ hE1 hO1 hE1v hO1v v) (hprod c12 _ _ hE1 hO2 hE1v hO2v v)))
    (hprod c21 _ _ hE2 hO1 hE2v hO1v v))) (hprod c22 _ _ hE2 hO2 hE2v hO2v v))

/-- Homogenized twisted cross-ratio factors in any `K`-algebra `A`. -/
def crE1H {A : Type*} [CommRing A] [Algebra K A] (g : K × K × K × K) (N D : Fin 8 → A) : A :=
  ((algebraMap K A g.2.2.2 * N 0 - algebraMap K A g.2.1 * D 0) * D 4 -
   N 4 * (algebraMap K A g.1 * D 0 - algebraMap K A g.2.2.1 * N 0)) *
  (N 5 * D 6 - D 5 * N 6)

def crE2H {A : Type*} [CommRing A] [Algebra K A] (g : K × K × K × K) (N D : Fin 8 → A) : A :=
  ((algebraMap K A g.2.2.2 * N 0 - algebraMap K A g.2.1 * D 0) * D 5 -
   N 5 * (algebraMap K A g.1 * D 0 - algebraMap K A g.2.2.1 * N 0)) *
  (N 4 * D 6 - D 4 * N 6)

def crO1H {A : Type*} [CommRing A] [Algebra K A] (g : K × K × K × K) (N D : Fin 8 → A) : A :=
  (N 1 * D 2 - D 1 * N 2) *
  (N 3 * (algebraMap K A g.2.2.1 * N 7 + algebraMap K A g.2.2.2 * D 7) -
   D 3 * (algebraMap K A g.1 * N 7 + algebraMap K A g.2.1 * D 7))

def crO2H {A : Type*} [CommRing A] [Algebra K A] (g : K × K × K × K) (N D : Fin 8 → A) : A :=
  (N 1 * D 3 - D 1 * N 3) *
  (N 2 * (algebraMap K A g.2.2.1 * N 7 + algebraMap K A g.2.2.2 * D 7) -
   D 2 * (algebraMap K A g.1 * N 7 + algebraMap K A g.2.1 * D 7))

def crPencilH {A : Type*} [CommRing A] [Algebra K A]
    (c11 c12 c21 c22 : K) (g0 g7 : K × K × K × K) (N D : Fin 8 → A) : A :=
  algebraMap K A c11 * crE1H g0 N D * crO1H g7 N D +
  algebraMap K A c12 * crE1H g0 N D * crO2H g7 N D +
  algebraMap K A c21 * crE2H g0 N D * crO1H g7 N D +
  algebraMap K A c22 * crE2H g0 N D * crO2H g7 N D

/-- **Exact homogenization identity** in ANY commutative `K`-algebra `A`. -/
theorem homog_crPencil [Infinite K] {A : Type*} [CommRing A] [Algebra K A]
    (c11 c12 c21 c22 : K) (g0 g7 : K × K × K × K) (N D : Fin 8 → A) :
    homog (evalP (crPencil c11 c12 c21 c22 g0 g7)) N D =
      crPencilH c11 c12 c21 c22 g0 g7 N D := by
  let P := crPencil c11 c12 c21 c22 g0 g7
  let N0 : Fin 8 → MvPolynomial (Fin 16) K := fun k ↦ X ⟨k.val, by omega⟩
  let D0 : Fin 8 → MvPolynomial (Fin 16) K := fun k ↦ X ⟨8 + k.val, by omega⟩
  have hpoly : homog (evalP P) N0 D0 = crPencilH c11 c12 c21 c22 g0 g7 N0 D0 := by
    apply toRat_injective
    rw [homog_eq_prod_mul_aeval (polyMA_crPencil c11 c12 c21 c22 g0 g7) N0 D0 (fun k ↦ X_ne_zero _)]
    have hprod : (∏ k : Fin 8, toRat (D0 k)) =
        toRat (D0 0) * toRat (D0 1) * toRat (D0 2) * toRat (D0 3) *
        toRat (D0 4) * toRat (D0 5) * toRat (D0 6) * toRat (D0 7) := Fin.prod_univ_eight _
    have hne : ∀ k : Fin 8, toRat (D0 k) ≠ 0 := fun k ↦ toRat_ne_zero_iff.mpr (X_ne_zero _)
    have h0 := hne 0; have h1 := hne 1; have h2 := hne 2; have h3 := hne 3
    have h4 := hne 4; have h5 := hne 5; have h6 := hne 6; have h7 := hne 7
    have htoC16 : ∀ c : K, toRat (algebraMap K (MvPolynomial (Fin 16) K) c) =
        algebraMap K (RatF (Fin 16) K) c := fun _ ↦ rfl
    simp only [crPencil, crE1Twist, crE2Twist, crO1Twist, crO2Twist, crPencilH,
      crE1H, crE2H, crO1H, crO2H, map_add, map_sub, map_mul, aeval_C, aeval_X, hprod, htoC16]
    field_simp
  let φ : MvPolynomial (Fin 16) K →ₐ[K] A :=
    aeval (fun i : Fin 16 ↦ if h : i.val < 8 then N ⟨i.val, h⟩ else D ⟨i.val - 8, by omega⟩)
  have h1 := congrArg φ hpoly
  rw [map_homog] at h1
  have hφN : ⇑φ ∘ N0 = N := by
    ext k; simp [φ, N0, k.isLt]
  have hφD : ⇑φ ∘ D0 = D := by
    ext k; simp only [Function.comp_apply, φ, D0, aeval_X]
    have hnot : ¬(8 + k.val < 8) := by omega
    rw [dite_eq_right hnot]; congr 1; ext; dsimp; omega
  rw [hφN, hφD] at h1
  rw [h1]
  simp only [crPencilH, crE1H, crE2H, crO1H, crO2H, map_add, map_sub, map_mul, AlgHom.commutes]
  have hN : ∀ k, φ (N0 k) = N k := fun k ↦ congrFun hφN k
  have hD : ∀ k, φ (D0 k) = D k := fun k ↦ congrFun hφD k
  simp only [hN, hD]

theorem aeval_lowerB_crPencil [Infinite K] {A : Type*} [CommRing A] [Algebra K A]
    (c11 c12 c21 c22 : K) (g0 g7 : K × K × K × K) (z : Fin 11 → A) (ℓ : Fin 4) :
    aeval z (lowerB (evalP (crPencil c11 c12 c21 c22 g0 g7)) ℓ) =
      crPencilH c11 c12 c21 c22 g0 g7
        (fun s ↦ if s.val < 7 then z (faceMap ℓ s) else 0)
        (fun _ ↦ 1) := by
  set P := crPencil c11 c12 c21 c22 g0 g7
  rw [lowerB_eq_rename (polyMA_crPencil c11 c12 c21 c22 g0 g7) ℓ, aeval_rename]
  have h7 : aeval (fun s : Fin 8 ↦ if s.val < 7 then z (faceMap ℓ s) else 0) P =
      aeval (z ∘ faceMap ℓ) (evalVarZero 7 P) := by
    have hdecomp := eq_pderiv_mul_X_add_of_deg_le_one (polyMA_crPencil c11 c12 c21 c22 g0 g7 7)
    change aeval _ P = _
    conv_lhs => rw [show P = pderiv 7 P * X 7 + evalVarZero 7 P from hdecomp]
    simp only [map_add, map_mul, aeval_X, show ¬((7 : Fin 8).val < 7) by decide, ↓reduceIte,
      mul_zero, zero_add]
    refine aeval_congr_vars fun v hv ↦ ?_
    have hv7 : v ≠ 7 := fun h ↦ notMem_vars_evalVarZero 7 P (h ▸ hv)
    have hlt : v.val < 7 := by omega
    rw [ite_eq_left hlt]; rfl
  rw [← h7]
  simp only [P, crPencil, crE1Twist, crE2Twist, crO1Twist, crO2Twist, crPencilH,
    crE1H, crE2H, crO1H, crO2H, map_add, map_sub, map_mul, aeval_C, aeval_X]
  ring

theorem aeval_lowerA_crPencil [Infinite K] {A : Type*} [CommRing A] [Algebra K A]
    (c11 c12 c21 c22 : K) (g0 g7 : K × K × K × K) (z : Fin 11 → A) (ℓ : Fin 4) :
    aeval z (lowerA (evalP (crPencil c11 c12 c21 c22 g0 g7)) ℓ) =
      crPencilH c11 c12 c21 c22 g0 g7
        (fun s ↦ if s.val < 7 then z (faceMap ℓ s) else 1)
        (fun s ↦ if s.val < 7 then 1 else 0) := by
  let P := crPencil c11 c12 c21 c22 g0 g7
  rw [lowerA_eq_rename (polyMA_crPencil c11 c12 c21 c22 g0 g7) ℓ, aeval_rename]
  have hpd : pderiv 7 P =
      (C c11 * crE1Twist g0 + C c21 * crE2Twist g0) *
        ((X 1 - X 2) * (X 3 * C g7.2.2.1 - C g7.1)) +
      (C c12 * crE1Twist g0 + C c22 * crE2Twist g0) *
        ((X 1 - X 3) * (X 2 * C g7.2.2.1 - C g7.1)) := by
    simp only [P, crPencil, crE1Twist, crE2Twist, crO1Twist, crO2Twist, map_add, map_sub,
      Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X, Pi.single_apply,
      show (0 : Fin 8) ≠ 7 by decide, show (1 : Fin 8) ≠ 7 by decide,
      show (2 : Fin 8) ≠ 7 by decide, show (3 : Fin 8) ≠ 7 by decide,
      show (4 : Fin 8) ≠ 7 by decide, show (5 : Fin 8) ≠ 7 by decide,
      show (6 : Fin 8) ≠ 7 by decide, ↓reduceIte, mul_one, mul_zero, add_zero, sub_self]
    ring
  rw [hpd]
  simp only [crPencilH, crE1H, crE2H, crO1H, crO2H, crE1Twist, crE2Twist, map_add, map_sub,
    map_mul, aeval_C, aeval_X, Function.comp_apply,
    show (0 : Fin 8).val < 7 by decide, show (1 : Fin 8).val < 7 by decide,
    show (2 : Fin 8).val < 7 by decide, show (3 : Fin 8).val < 7 by decide,
    show (4 : Fin 8).val < 7 by decide, show (5 : Fin 8).val < 7 by decide,
    show (6 : Fin 8).val < 7 by decide, show ¬((7 : Fin 8).val < 7) by decide,
    ↓reduceIte]
  ring

/-- Helper: `crPencilH` at `D = 1` equals `aeval N (crPencil ...)`, and scales homogeneously when
slot `k` `(N k, D k)` is multiplied by `s`. -/
private theorem crPencilH_eq_aeval {A : Type*} [CommRing A] [Algebra K A]
    (c11 c12 c21 c22 : K) (g0 g7 : K × K × K × K) (N : Fin 8 → A) :
    crPencilH c11 c12 c21 c22 g0 g7 N (fun _ ↦ 1) =
      aeval N (crPencil c11 c12 c21 c22 g0 g7) := by
  simp only [crPencilH, crE1H, crE2H, crO1H, crO2H, crPencil, crE1Twist, crE2Twist,
    crO1Twist, crO2Twist, map_add, map_sub, map_mul, aeval_C, aeval_X]
  ring

/-! ## 2. Step A: `x₁ = x₃` in `RatF (Fin 11) K` forces `MobProp g₇ g₀` -/

/-- Helper: `c₁₁ e₁^{g₀}(x₀, x₄, x₅, x₆) + c₂₁ e₂^{g₀}(x₀, x₄, x₅, x₆)` is nonzero in
`RatF (Fin 11) K` whenever `(c₁₁, c₂₁) ≠ (0, 0)`, `gdet g₀ ≠ 0`, and the four indices are distinct. -/
private theorem lin_crE_ne_zero {α β : K} (hab : α ≠ 0 ∨ β ≠ 0) {g0 : K × K × K × K}
    (hg0 : gdet g0 ≠ 0) {i0 i4 i5 i6 : Fin 11}
    (h04 : i0 ≠ i4) (h05 : i0 ≠ i5) (h06 : i0 ≠ i6)
    (h45 : i4 ≠ i5) (h46 : i4 ≠ i6) (h56 : i5 ≠ i6) :
    C α * (((C g0.2.2.2 * X i0 - C g0.2.1) - X i4 * (C g0.1 - C g0.2.2.1 * X i0)) * (X i5 - X i6)) +
    C β * (((C g0.2.2.2 * X i0 - C g0.2.1) - X i5 * (C g0.1 - C g0.2.2.1 * X i0)) * (X i4 - X i6)) ≠
      (0 : MvPolynomial (Fin 11) K) := by
  intro h0
  -- Evaluate at `X i5 = X i6` (kill first term) and `X i4 = X i6` (kill second term)!
  have hev : ∀ (v0 v4 v5 v6 : K),
      α * (((g0.2.2.2 * v0 - g0.2.1) - v4 * (g0.1 - g0.2.2.1 * v0)) * (v5 - v6)) +
      β * (((g0.2.2.2 * v0 - g0.2.1) - v5 * (g0.1 - g0.2.2.1 * v0)) * (v4 - v6)) = 0 := by
    intro v0 v4 v5 v6
    let z : Fin 11 → K := fun k ↦
      if k = i0 then v0 else if k = i4 then v4 else if k = i5 then v5 else if k = i6 then v6 else 0
    have h1 := congrArg (MvPolynomial.eval z) h0
    simp only [map_add, map_sub, map_mul, eval_C, eval_X, map_zero, z, ite_true,
      ite_eq_right h04.symm, ite_eq_right h05.symm, ite_eq_right h06.symm, ite_eq_right h45.symm,
      ite_eq_right h46.symm, ite_eq_right h56.symm] at h1
    exact h1
  -- Set `v5 = v6 = 0, v4 = 1`: `β * (g0.2.2.2 * v0 - g0.2.1) = 0` for all `v0` (and `v5 = v6 = 1, v4 = 0`: `β * (-(d0 v0 - b0) + (a0 - c0 v0)) = 0`)!
  have hβ0 : β = 0 := by
    have h1 := hev 0 1 0 0
    have h2 := hev 1 1 0 0
    have h3 := hev 0 0 1 1
    have h4 := hev 1 0 1 1
    simp only [mul_zero, mul_one, sub_self, sub_zero, zero_sub, zero_mul, zero_add] at h1 h2 h3 h4
    by_contra hβ
    have hb : g0.2.1 = 0 := by apply mul_left_cancel₀ hβ; linear_combination -h1
    have hd : g0.2.2.2 = 0 := by apply mul_left_cancel₀ hβ; linear_combination h2 - h1
    have ha : g0.1 = 0 := by apply mul_left_cancel₀ hβ; linear_combination h3 + h1
    have hc : g0.2.2.1 = 0 := by apply mul_left_cancel₀ hβ; linear_combination -h4 + h3 - h2 + h1
    exact hg0 (by simp [gdet, ha, hb, hc, hd])
  have hα0 : α = 0 := by
    have h1 := hev 0 0 1 0
    have h2 := hev 1 0 1 0
    have h3 := hev 0 1 0 1
    have h4 := hev 1 1 0 1
    simp only [hβ0, mul_zero, mul_one, sub_self, sub_zero, zero_sub, zero_mul, add_zero] at h1 h2 h3 h4
    by_contra hα
    have hb : g0.2.1 = 0 := by apply mul_left_cancel₀ hα; linear_combination -h1
    have hd : g0.2.2.2 = 0 := by apply mul_left_cancel₀ hα; linear_combination h2 - h1
    have ha : g0.1 = 0 := by apply mul_left_cancel₀ hα; linear_combination h3 + h1
    have hc : g0.2.2.1 = 0 := by apply mul_left_cancel₀ hα; linear_combination -h4 + h3 - h2 + h1
    exact hg0 (by simp [gdet, ha, hb, hc, hd])
  rcases hab with h | h <;> exact h (by assumption)

theorem faceMap_eval :
    (faceMap 0 0 = 0 ∧ faceMap 0 1 = 1 ∧ faceMap 0 2 = 2 ∧ faceMap 0 3 = 3 ∧
     faceMap 0 4 = 5 ∧ faceMap 0 5 = 6 ∧ faceMap 0 6 = 8) ∧
    (faceMap 1 0 = 0 ∧ faceMap 1 1 = 1 ∧ faceMap 1 2 = 2 ∧ faceMap 1 3 = 4 ∧
     faceMap 1 4 = 5 ∧ faceMap 1 5 = 7 ∧ faceMap 1 6 = 9) ∧
    (faceMap 2 0 = 0 ∧ faceMap 2 1 = 1 ∧ faceMap 2 2 = 3 ∧ faceMap 2 3 = 4 ∧
     faceMap 2 4 = 6 ∧ faceMap 2 5 = 7 ∧ faceMap 2 6 = 10) ∧
    (faceMap 3 0 = 0 ∧ faceMap 3 1 = 2 ∧ faceMap 3 2 = 3 ∧ faceMap 3 3 = 4 ∧
     faceMap 3 4 = 8 ∧ faceMap 3 5 = 9 ∧ faceMap 3 6 = 10) := by decide

set_option maxHeartbeats 2400000 in
/-- **Step A**: for a twisted cross-ratio pencil with `det c ≠ 0`, `gdet g₀ ≠ 0`, `gdet g₇ ≠ 0`,
`GenericAgree` forces `MobProp g₇ g₀` (`g₇ = k · g₀` for some `k ≠ 0`)! -/
theorem mobProp_of_crPencil_genericAgree [CharZero K]
    {c11 c12 c21 c22 : K} (hdet : c11 * c22 - c12 * c21 ≠ 0)
    {g0 g7 : K × K × K × K} (hg0 : gdet g0 ≠ 0) (hg7 : gdet g7 ≠ 0)
    (hGA : GenericAgree (evalP (crPencil c11 c12 c21 c22 g0 g7))) :
    MobProp g7 g0 := by
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let P := crPencil c11 c12 c21 c22 g0 g7
  have hMA := polyMA_crPencil c11 c12 c21 c22 g0 g7
  have hcr01 : crossPoly (evalP P) 0 1 = 0 := crossPoly_eq_zero_of_genericAgree hMA hGA 0 1
  -- Specialize `x₃ := x₁` inside `RatF (Fin 11) K`!
  let zR : Fin 11 → RatF (Fin 11) K := fun i ↦ toRat (if i = 3 then X 1 else X i)
  let φ : MvPolynomial (Fin 11) K →ₐ[K] RatF (Fin 11) K := aeval zR
  have hcross0 : crossRep (evalP P) zR (fun ℓ ↦ -φ (lowerB (evalP P) ℓ))
      (fun ℓ ↦ φ (lowerA (evalP P) ℓ)) 0 1 = 0 := by
    have h := congrArg φ hcr01
    rw [aeval_crossPoly, map_zero] at h
    simpa only [φ, aeval_X] using h
  -- Let `Q1` be the mismatch quadratic in `X 1`:
  let Q1 : MvPolynomial (Fin 11) K :=
    (C g0.2.2.2 * X 1 - C g0.2.1) * (C g7.1 - C g7.2.2.1 * X 1) -
    (C g7.2.2.2 * X 1 - C g7.2.1) * (C g0.1 - C g0.2.2.1 * X 1)
  by_cases hQ0 : Q1 = 0
  · -- Extract coefficients of `1, X 1, (X 1)²` from `Q1 = 0` to get `MobProp g7 g0`!
    have hq0 : g0.2.1 * g7.1 - g7.2.1 * g0.1 = 0 := by
      have h := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) hQ0
      simp only [Q1, map_sub, map_mul, eval_C, eval_X, map_zero, mul_zero, zero_sub, sub_zero] at h
      linear_combination -h
    have hq1_val : ∀ t : K,
        (g0.2.2.2 * t - g0.2.1) * (g7.1 - g7.2.2.1 * t) -
        (g7.2.2.2 * t - g7.2.1) * (g0.1 - g0.2.2.1 * t) = 0 := fun t ↦ by
      have h := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ t)) hQ0
      simp only [Q1, map_sub, map_mul, eval_C, eval_X, map_zero] at h; exact h
    have h1 := hq1_val 1
    have h2 := hq1_val (-1)
    have hq1 : (g0.2.2.2 * g7.1 + g0.2.1 * g7.2.2.1) - (g7.2.2.2 * g0.1 + g7.2.1 * g0.2.2.1) = 0 := by
      have h2ne : (2 : K) ≠ 0 := by norm_num
      apply mul_left_cancel₀ h2ne; linear_combination h1 - h2
    have hq2 : g0.2.2.2 * g7.2.2.1 - g7.2.2.2 * g0.2.2.1 = 0 := by
      have h2ne : (2 : K) ≠ 0 := by norm_num
      apply mul_left_cancel₀ h2ne; linear_combination -h1 - h2 - 2 * hq0
    let k0 : K := (g7.1 * g0.2.2.2 - g7.2.1 * g0.2.2.1) / gdet g0
    have hprod : gmul g7 (gadj g0) = (k0 * gdet g0, 0, 0, k0 * gdet g0) := by
      simp only [gmul, gadj, k0, div_mul_cancel₀ _ hg0, Prod.mk.injEq]
      refine ⟨by ring, by linear_combination -hq0, by linear_combination hq2, by linear_combination -hq1⟩
    have hrec : ∀ M : K × K × K × K,
        gmul (gmul M (gadj g0)) g0 =
          (gdet g0 * M.1, gdet g0 * M.2.1, gdet g0 * M.2.2.1, gdet g0 * M.2.2.2) := by
      intro ⟨a, b, c, d⟩; simp only [gmul, gadj, gdet, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring, by ring⟩
    have h1' := hrec g7
    rw [hprod] at h1'
    simp only [gmul, zero_mul, add_zero, zero_add, Prod.mk.injEq] at h1'
    have hg7_eq : g7 = (k0 * g0.1, k0 * g0.2.1, k0 * g0.2.2.1, k0 * g0.2.2.2) := by
      rcases g7 with ⟨a7, b7, c7, d7⟩; rcases g0 with ⟨a0, b0, c0, d0⟩
      simp only [Prod.mk.injEq] at h1' ⊢
      exact ⟨mul_left_cancel₀ hg0 (by linear_combination -h1'.1),
        mul_left_cancel₀ hg0 (by linear_combination -h1'.2.1),
        mul_left_cancel₀ hg0 (by linear_combination -h1'.2.2.1),
        mul_left_cancel₀ hg0 (by linear_combination -h1'.2.2.2)⟩
    have hk0 : k0 ≠ 0 := fun hk ↦ hg7 (by rw [hk] at hg7_eq; rw [hg7_eq]; simp [gdet])
    exact ⟨k0, hk0, hg7_eq⟩
  · exfalso
    -- Shorthand for `K`-constants in `RatF (Fin 11) K` and coordinates `x_i = toRat (X i)`:
    let K11 := algebraMap K (RatF (Fin 11) K)
    let x : Fin 11 → RatF (Fin 11) K := fun i ↦ toRat (X i)
    have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 11) K) = K11 c := fun _ ↦ rfl
    have hden7_ne : toRat (C g7.1 - C g7.2.2.1 * X (1 : Fin 11) : MvPolynomial (Fin 11) K) ≠ 0 := by
      apply toRat_ne_zero_iff.mpr; intro h0
      have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) h0
      have h2 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (1 : K))) h0
      simp at h1 h2
      exact hg7 (by simp [gdet, h1, show g7.2.2.1 = 0 by linear_combination h1 - h2])
    let w_eq : RatF (Fin 11) K :=
      (K11 g7.2.2.2 * x 1 - K11 g7.2.1) / (K11 g7.1 - K11 g7.2.2.1 * x 1)
    have hden7_ne' : K11 g7.1 - K11 g7.2.2.1 * x 1 ≠ 0 := by
      simpa only [x, toRat_sub, toRat_mul, htoC] using hden7_ne
    -- Lower cubes 0 and 2 give `w4 = w_eq` and `w2 = w_eq`!
    have hnb : ∀ ℓ : Fin 4, -φ (lowerB (evalP P) ℓ) =
        -crPencilH c11 c12 c21 c22 g0 g7
          (fun s ↦ if s.val < 7 then zR (faceMap ℓ s) else 0) (fun _ ↦ 1) :=
      fun ℓ ↦ congrArg Neg.neg (aeval_lowerB_crPencil c11 c12 c21 c22 g0 g7 zR ℓ)
    have hdb : ∀ ℓ : Fin 4, φ (lowerA (evalP P) ℓ) =
        crPencilH c11 c12 c21 c22 g0 g7
          (fun s ↦ if s.val < 7 then zR (faceMap ℓ s) else 1)
          (fun s ↦ if s.val < 7 then 1 else 0) :=
      fun ℓ ↦ aeval_lowerA_crPencil c11 c12 c21 c22 g0 g7 zR ℓ
    let e1_00 := ((K11 g0.2.2.2 * x 0 - K11 g0.2.1) - x 5 * (K11 g0.1 - K11 g0.2.2.1 * x 0)) * (x 6 - x 8)
    let e2_00 := ((K11 g0.2.2.2 * x 0 - K11 g0.2.1) - x 6 * (K11 g0.1 - K11 g0.2.2.1 * x 0)) * (x 5 - x 8)
    have hB0_form : -φ (lowerB (evalP P) 0) = -((K11 c11 * e1_00 + K11 c21 * e2_00) * ((x 1 - x 2) * (x 1 * K11 g7.2.2.2 - K11 g7.2.1))) := by
      rw [hnb 0]
      simp only [crPencilH, crE1H, crE2H, crO1H, crO2H,
        show (0 : Fin 8).val < 7 by decide, show (1 : Fin 8).val < 7 by decide,
        show (2 : Fin 8).val < 7 by decide, show (3 : Fin 8).val < 7 by decide,
        show (4 : Fin 8).val < 7 by decide, show (5 : Fin 8).val < 7 by decide,
        show (6 : Fin 8).val < 7 by decide, show ¬((7 : Fin 8).val < 7) by decide,
        ↓reduceIte, faceMap_eval.1.1, faceMap_eval.1.2.1, faceMap_eval.1.2.2.1,
        faceMap_eval.1.2.2.2.1, faceMap_eval.1.2.2.2.2.1, faceMap_eval.1.2.2.2.2.2.1,
        faceMap_eval.1.2.2.2.2.2.2, zR,
        show (0 : Fin 11) ≠ 3 by decide, show (1 : Fin 11) ≠ 3 by decide,
        show (2 : Fin 11) ≠ 3 by decide, show (5 : Fin 11) ≠ 3 by decide,
        show (6 : Fin 11) ≠ 3 by decide, show (8 : Fin 11) ≠ 3 by decide,
        mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, sub_self]
      change -(K11 c11 * e1_00 * ((x 1 - x 2) * (x 1 * K11 g7.2.2.2 - K11 g7.2.1)) +
        K11 c21 * e2_00 * ((x 1 - x 2) * (x 1 * K11 g7.2.2.2 - K11 g7.2.1))) = _
      rw [← add_mul]
    have hA0_form : φ (lowerA (evalP P) 0) = (K11 c11 * e1_00 + K11 c21 * e2_00) * ((x 1 - x 2) * (x 1 * K11 g7.2.2.1 - K11 g7.1)) := by
      rw [hdb 0]
      simp only [crPencilH, crE1H, crE2H, crO1H, crO2H,
        show (0 : Fin 8).val < 7 by decide, show (1 : Fin 8).val < 7 by decide,
        show (2 : Fin 8).val < 7 by decide, show (3 : Fin 8).val < 7 by decide,
        show (4 : Fin 8).val < 7 by decide, show (5 : Fin 8).val < 7 by decide,
        show (6 : Fin 8).val < 7 by decide, show ¬((7 : Fin 8).val < 7) by decide,
        ↓reduceIte, faceMap_eval.1.1, faceMap_eval.1.2.1, faceMap_eval.1.2.2.1,
        faceMap_eval.1.2.2.2.1, faceMap_eval.1.2.2.2.2.1, faceMap_eval.1.2.2.2.2.2.1,
        faceMap_eval.1.2.2.2.2.2.2, zR,
        show (0 : Fin 11) ≠ 3 by decide, show (1 : Fin 11) ≠ 3 by decide,
        show (2 : Fin 11) ≠ 3 by decide, show (5 : Fin 11) ≠ 3 by decide,
        show (6 : Fin 11) ≠ 3 by decide, show (8 : Fin 11) ≠ 3 by decide,
        mul_one, one_mul, mul_zero, zero_mul, add_zero, sub_self]
      change K11 c11 * e1_00 * ((x 1 - x 2) * (x 1 * K11 g7.2.2.1 - K11 g7.1)) +
        K11 c21 * e2_00 * ((x 1 - x 2) * (x 1 * K11 g7.2.2.1 - K11 g7.1)) = _
      rw [← add_mul]
    have hlo0_eq : -φ (lowerB (evalP P) 0) = w_eq * φ (lowerA (evalP P) 0) := by
      have ho : -((x 1 - x 2) * (x 1 * K11 g7.2.2.2 - K11 g7.2.1)) =
          w_eq * ((x 1 - x 2) * (x 1 * K11 g7.2.2.1 - K11 g7.1)) := by
        dsimp only [w_eq]
        rw [div_mul_eq_mul_div, eq_div_iff hden7_ne']; ring
      rw [hB0_form, hA0_form]
      linear_combination (K11 c11 * e1_00 + K11 c21 * e2_00) * ho
    let e1_02 := ((K11 g0.2.2.2 * x 0 - K11 g0.2.1) - x 6 * (K11 g0.1 - K11 g0.2.2.1 * x 0)) * (x 7 - x 10)
    let e2_02 := ((K11 g0.2.2.2 * x 0 - K11 g0.2.1) - x 7 * (K11 g0.1 - K11 g0.2.2.1 * x 0)) * (x 6 - x 10)
    have hB2_form : -φ (lowerB (evalP P) 2) = -((K11 c12 * e1_02 + K11 c22 * e2_02) * ((x 1 - x 4) * (x 1 * K11 g7.2.2.2 - K11 g7.2.1))) := by
      rw [hnb 2]
      simp only [crPencilH, crE1H, crE2H, crO1H, crO2H,
        show (0 : Fin 8).val < 7 by decide, show (1 : Fin 8).val < 7 by decide,
        show (2 : Fin 8).val < 7 by decide, show (3 : Fin 8).val < 7 by decide,
        show (4 : Fin 8).val < 7 by decide, show (5 : Fin 8).val < 7 by decide,
        show (6 : Fin 8).val < 7 by decide, show ¬((7 : Fin 8).val < 7) by decide,
        ↓reduceIte, faceMap_eval.2.2.1.1, faceMap_eval.2.2.1.2.1, faceMap_eval.2.2.1.2.2.1,
        faceMap_eval.2.2.1.2.2.2.1, faceMap_eval.2.2.1.2.2.2.2.1, faceMap_eval.2.2.1.2.2.2.2.2.1,
        faceMap_eval.2.2.1.2.2.2.2.2.2, zR,
        show (0 : Fin 11) ≠ 3 by decide, show (1 : Fin 11) ≠ 3 by decide,
        show (4 : Fin 11) ≠ 3 by decide, show (6 : Fin 11) ≠ 3 by decide,
        show (7 : Fin 11) ≠ 3 by decide, show (10 : Fin 11) ≠ 3 by decide,
        mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, sub_self]
      change -(K11 c12 * e1_02 * ((x 1 - x 4) * (x 1 * K11 g7.2.2.2 - K11 g7.2.1)) +
        K11 c22 * e2_02 * ((x 1 - x 4) * (x 1 * K11 g7.2.2.2 - K11 g7.2.1))) = _
      rw [← add_mul]
    have hA2_form : φ (lowerA (evalP P) 2) = (K11 c12 * e1_02 + K11 c22 * e2_02) * ((x 1 - x 4) * (x 1 * K11 g7.2.2.1 - K11 g7.1)) := by
      rw [hdb 2]
      simp only [crPencilH, crE1H, crE2H, crO1H, crO2H,
        show (0 : Fin 8).val < 7 by decide, show (1 : Fin 8).val < 7 by decide,
        show (2 : Fin 8).val < 7 by decide, show (3 : Fin 8).val < 7 by decide,
        show (4 : Fin 8).val < 7 by decide, show (5 : Fin 8).val < 7 by decide,
        show (6 : Fin 8).val < 7 by decide, show ¬((7 : Fin 8).val < 7) by decide,
        ↓reduceIte, faceMap_eval.2.2.1.1, faceMap_eval.2.2.1.2.1, faceMap_eval.2.2.1.2.2.1,
        faceMap_eval.2.2.1.2.2.2.1, faceMap_eval.2.2.1.2.2.2.2.1, faceMap_eval.2.2.1.2.2.2.2.2.1,
        faceMap_eval.2.2.1.2.2.2.2.2.2, zR,
        show (0 : Fin 11) ≠ 3 by decide, show (1 : Fin 11) ≠ 3 by decide,
        show (4 : Fin 11) ≠ 3 by decide, show (6 : Fin 11) ≠ 3 by decide,
        show (7 : Fin 11) ≠ 3 by decide, show (10 : Fin 11) ≠ 3 by decide,
        mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, sub_self]
      change K11 c12 * e1_02 * ((x 1 - x 4) * (x 1 * K11 g7.2.2.1 - K11 g7.1)) +
        K11 c22 * e2_02 * ((x 1 - x 4) * (x 1 * K11 g7.2.2.1 - K11 g7.1)) = _
      rw [← add_mul]
    have hlo2_eq : -φ (lowerB (evalP P) 2) = w_eq * φ (lowerA (evalP P) 2) := by
      have ho : -((x 1 - x 4) * (x 1 * K11 g7.2.2.2 - K11 g7.2.1)) =
          w_eq * ((x 1 - x 4) * (x 1 * K11 g7.2.2.1 - K11 g7.1)) := by
        dsimp only [w_eq]
        rw [div_mul_eq_mul_div, eq_div_iff hden7_ne']; ring
      rw [hB2_form, hA2_form]
      linear_combination (K11 c12 * e1_02 + K11 c22 * e2_02) * ho
    -- Nonvanishing of `lowerA` on all 4 lower cubes at `zR`:
    have hc11_21 : c11 ≠ 0 ∨ c21 ≠ 0 := by
      by_contra h; push Not at h; exact hdet (by simp [h.1, h.2])
    have hc12_22 : c12 ≠ 0 ∨ c22 ≠ 0 := by
      by_contra h; push Not at h; exact hdet (by simp [h.1, h.2])
    have hc11_12 : c11 ≠ 0 ∨ c12 ≠ 0 := by
      by_contra h; push Not at h; exact hdet (by simp [h.1, h.2])
    have hA0_ne : φ (lowerA (evalP P) 0) ≠ 0 := by
      rw [hA0_form]
      have hlin : K11 c11 * e1_00 + K11 c21 * e2_00 ≠ 0 := by
        have h := toRat_ne_zero_iff.mpr (lin_crE_ne_zero hc11_21 hg0 (i0 := 0) (i4 := 5) (i5 := 6) (i6 := 8)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        simpa only [toRat_add, toRat_sub, toRat_mul, htoC, e1_00, e2_00, x] using h
      refine mul_ne_zero hlin (mul_ne_zero (sub_ne_zero.mpr fun h ↦ by
        have := congrArg (MvPolynomial.eval (fun i : Fin 11 ↦ if i = 1 then (1 : K) else 0)) (toRat_injective h); simp at this)
        (fun h ↦ hden7_ne' (by linear_combination -h)))
    have hA2_ne : φ (lowerA (evalP P) 2) ≠ 0 := by
      rw [hA2_form]
      have hlin : K11 c12 * e1_02 + K11 c22 * e2_02 ≠ 0 := by
        have h := toRat_ne_zero_iff.mpr (lin_crE_ne_zero hc12_22 hg0 (i0 := 0) (i4 := 6) (i5 := 7) (i6 := 10)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        simpa only [toRat_add, toRat_sub, toRat_mul, htoC, e1_02, e2_02, x] using h
      refine mul_ne_zero hlin (mul_ne_zero (sub_ne_zero.mpr fun h ↦ by
        have := congrArg (MvPolynomial.eval (fun i : Fin 11 ↦ if i = 1 then (1 : K) else 0)) (toRat_injective h); simp at this)
        (fun h ↦ hden7_ne' (by linear_combination -h)))
    -- Nonvanishing of `lowerA 1` and `lowerA 3` (Notice `lo1` has distinct vars `{0, 1, 2, 4, 5, 7, 9}`,
    -- `lo3` has distinct vars `{0, 2, 1, 4, 8, 9, 10}` — `lo1` and `lo3` do NOT even see `x₁ = x₃` coincidence!):
    have hA_gen_ne : ∀ (i0 i1 i2 i3 i4 i5 i6 : Fin 11),
        i0 ≠ i4 → i0 ≠ i5 → i0 ≠ i6 → i4 ≠ i5 → i4 ≠ i6 → i5 ≠ i6 →
        i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
        ({i0, i4, i5, i6} : Finset (Fin 11)) ∩ {i1, i2, i3} = ∅ →
        crPencilH c11 c12 c21 c22 g0 g7
          (![x i0, x i1, x i2, x i3, x i4, x i5, x i6, 1]) (![1, 1, 1, 1, 1, 1, 1, 0]) ≠ 0 := by
      intro i0 i1 i2 i3 i4 i5 i6 h04 h05 h06 h45 h46 h56 h12 h13 h23 hdisj hzero
      have hdisj' : ∀ a ∈ ({i0, i4, i5, i6} : Finset (Fin 11)), ∀ b ∈ ({i1, i2, i3} : Finset (Fin 11)), a ≠ b :=
        fun a ha b hb hab ↦ Finset.notMem_empty a (hdisj ▸ Finset.mem_inter.mpr ⟨ha, hab ▸ hb⟩)
      -- Pull back to `MvPolynomial (Fin 11) K` and specialize `X i1 = X i3` (killing `o2`!):
      let Q : MvPolynomial (Fin 11) K :=
        (C c11 * (((C g0.2.2.2 * X i0 - C g0.2.1) - X i4 * (C g0.1 - C g0.2.2.1 * X i0)) * (X i5 - X i6)) +
         C c21 * (((C g0.2.2.2 * X i0 - C g0.2.1) - X i5 * (C g0.1 - C g0.2.2.1 * X i0)) * (X i4 - X i6))) *
          ((X i1 - X i2) * (X i3 * C g7.2.2.1 - C g7.1)) +
        (C c12 * (((C g0.2.2.2 * X i0 - C g0.2.1) - X i4 * (C g0.1 - C g0.2.2.1 * X i0)) * (X i5 - X i6)) +
         C c22 * (((C g0.2.2.2 * X i0 - C g0.2.1) - X i5 * (C g0.1 - C g0.2.2.1 * X i0)) * (X i4 - X i6))) *
          ((X i1 - X i3) * (X i2 * C g7.2.2.1 - C g7.1))
      have hQ0 : Q = 0 := toRat_injective (by
        rw [toRat_zero, ← hzero]
        simp only [Q, crPencilH, crE1H, crE2H, crO1H, crO2H, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, toRat_add, toRat_sub, toRat_mul, htoC, K11, x,
          mul_one, one_mul, mul_zero, add_zero]
        ring)
      let f : Fin 11 → MvPolynomial (Fin 11) K := fun k ↦ if k = i3 then X i1 else X k
      have hQ1 := congrArg (aeval f) hQ0
      have hi03 : i0 ≠ i3 := hdisj' i0 (by simp) i3 (by simp)
      have hi43 : i4 ≠ i3 := hdisj' i4 (by simp) i3 (by simp)
      have hi53 : i5 ≠ i3 := hdisj' i5 (by simp) i3 (by simp)
      have hi63 : i6 ≠ i3 := hdisj' i6 (by simp) i3 (by simp)
      simp only [Q, map_add, map_sub, map_mul, aeval_C, MvPolynomial.algebraMap_eq, aeval_X,
        map_zero, f, ite_true, ite_eq_right hi03, ite_eq_right hi43, ite_eq_right hi53,
        ite_eq_right hi63, ite_eq_right h13, ite_eq_right h23, sub_self, zero_mul, mul_zero,
        add_zero] at hQ1
      have hlin := lin_crE_ne_zero hc11_21 hg0 h04 h05 h06 h45 h46 h56
      have h12ne : (X i1 - X i2 : MvPolynomial (Fin 11) K) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        have := congrArg (MvPolynomial.eval (fun k : Fin 11 ↦ if k = i1 then (1 : K) else 0)) h
        simp [h12.symm] at this
      have hc7ne : (X i1 * C g7.2.2.1 - C g7.1 : MvPolynomial (Fin 11) K) ≠ 0 := fun h ↦ by
        have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) h
        have h2 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (1 : K))) h
        simp at h1 h2
        exact hg7 (by simp [gdet, h1, show g7.2.2.1 = 0 by linear_combination h2 + h1])
      exact mul_ne_zero hlin (mul_ne_zero h12ne hc7ne) hQ1
    have hA1_ne : φ (lowerA (evalP P) 1) ≠ 0 := by
      rw [hdb 1]
      have hN1 : (fun s : Fin 8 ↦ if s.val < 7 then zR (faceMap 1 s) else 1) =
          ![x 0, x 1, x 2, x 4, x 5, x 7, x 9, 1] := by
        ext s; fin_cases s <;> simp [faceMap_eval, zR, x]
      have hD1 : (fun s : Fin 8 ↦ if s.val < 7 then (1 : RatF (Fin 11) K) else 0) =
          ![1, 1, 1, 1, 1, 1, 1, 0] := by
        ext s; fin_cases s <;> simp
      rw [hN1, hD1]
      exact hA_gen_ne 0 1 2 4 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
    have hA3_ne : φ (lowerA (evalP P) 3) ≠ 0 := by
      rw [hdb 3]
      have hN3 : (fun s : Fin 8 ↦ if s.val < 7 then zR (faceMap 3 s) else 1) =
          ![x 0, x 2, x 1, x 4, x 8, x 9, x 10, 1] := by
        ext s; fin_cases s <;> simp [faceMap_eval, zR, x]
      have hD3 : (fun s : Fin 8 ↦ if s.val < 7 then (1 : RatF (Fin 11) K) else 0) =
          ![1, 1, 1, 1, 1, 1, 1, 0] := by
        ext s; fin_cases s <;> simp
      rw [hN3, hD3]
      exact hA_gen_ne 0 2 1 4 8 9 10 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
    -- Define the lower solved values `w3, w1` in `RatF (Fin 11) K`:
    let w3 : RatF (Fin 11) K := -φ (lowerB (evalP P) 1) / φ (lowerA (evalP P) 1)
    let w1 : RatF (Fin 11) K := -φ (lowerB (evalP P) 3) / φ (lowerA (evalP P) 3)
    -- Rewrite `upB 0, upA 0, upB 1, upA 1` by factoring out `φ (lowerA ℓ)`:
    -- Since `crPencilH` is homogeneous of degree 1 in each pair `(N k, D k)`, scaling `(N k, D k)` by `1 / D k`!
    have hup_scale : ∀ (i : Fin 4) (cN cD : RatF (Fin 11) K),
        homog (evalP P) (upN zR (fun ℓ ↦ -φ (lowerB (evalP P) ℓ)) cN i)
          (upD (fun ℓ ↦ φ (lowerA (evalP P) ℓ)) cD i) =
        φ (lowerA (evalP P) (upperLow i 0)) * φ (lowerA (evalP P) (upperLow i 1)) *
          φ (lowerA (evalP P) (upperLow i 2)) *
        crPencilH c11 c12 c21 c22 g0 g7
          (![zR (rawIdx i 0), zR (rawIdx i 1), zR (rawIdx i 2), zR (rawIdx i 3),
             -φ (lowerB (evalP P) (upperLow i 0)) / φ (lowerA (evalP P) (upperLow i 0)),
             -φ (lowerB (evalP P) (upperLow i 1)) / φ (lowerA (evalP P) (upperLow i 1)),
             -φ (lowerB (evalP P) (upperLow i 2)) / φ (lowerA (evalP P) (upperLow i 2)), cN])
          (![1, 1, 1, 1, 1, 1, 1, cD]) := by
      intro i cN cD
      rw [homog_crPencil]
      have hne_all : ∀ ℓ : Fin 4, φ (lowerA (evalP P) ℓ) ≠ 0 := fun ℓ ↦ by
        fin_cases ℓ; exact hA0_ne; exact hA1_ne; exact hA2_ne; exact hA3_ne
      have hd0 := hne_all (upperLow i 0); have hd1 := hne_all (upperLow i 1); have hd2 := hne_all (upperLow i 2)
      have hsc_e1 : ∀ (u0 n4 n5 n6 d4 d5 d6 : RatF (Fin 11) K), d4 ≠ 0 → d5 ≠ 0 → d6 ≠ 0 →
          ((K11 g0.2.2.2 * u0 - K11 g0.2.1 * 1) * d4 - n4 * (K11 g0.1 * 1 - K11 g0.2.2.1 * u0)) * (n5 * d6 - d5 * n6) =
          d4 * d5 * d6 *
            (((K11 g0.2.2.2 * u0 - K11 g0.2.1 * 1) * 1 - (n4 / d4) * (K11 g0.1 * 1 - K11 g0.2.2.1 * u0)) *
              ((n5 / d5) * 1 - 1 * (n6 / d6))) := fun u0 n4 n5 n6 d4 d5 d6 h4 h5 h6 ↦ by
        field_simp [h4, h5, h6]
      simp only [crPencilH, crE1H, crE2H, upN, upD, Matrix.cons_val_zero, Matrix.cons_val]
      rw [hsc_e1 _ _ _ _ _ _ _ hd0 hd1 hd2, hsc_e1 _ _ _ _ _ _ _ hd1 hd0 hd2]
      have ho1 : crO1H g7 (upN zR (fun ℓ ↦ -φ (lowerB (evalP P) ℓ)) cN i) (upD (fun ℓ ↦ φ (lowerA (evalP P) ℓ)) cD i) =
          crO1H g7 ![zR (rawIdx i 0), zR (rawIdx i 1), zR (rawIdx i 2), zR (rawIdx i 3),
            -φ (lowerB (evalP P) (upperLow i 0)) / φ (lowerA (evalP P) (upperLow i 0)),
            -φ (lowerB (evalP P) (upperLow i 1)) / φ (lowerA (evalP P) (upperLow i 1)),
            -φ (lowerB (evalP P) (upperLow i 2)) / φ (lowerA (evalP P) (upperLow i 2)), cN]
            ![1, 1, 1, 1, 1, 1, 1, cD] := by
        simp only [crO1H, upN, upD, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have ho2 : crO2H g7 (upN zR (fun ℓ ↦ -φ (lowerB (evalP P) ℓ)) cN i) (upD (fun ℓ ↦ φ (lowerA (evalP P) ℓ)) cD i) =
          crO2H g7 ![zR (rawIdx i 0), zR (rawIdx i 1), zR (rawIdx i 2), zR (rawIdx i 3),
            -φ (lowerB (evalP P) (upperLow i 0)) / φ (lowerA (evalP P) (upperLow i 0)),
            -φ (lowerB (evalP P) (upperLow i 1)) / φ (lowerA (evalP P) (upperLow i 1)),
            -φ (lowerB (evalP P) (upperLow i 2)) / φ (lowerA (evalP P) (upperLow i 2)), cN]
            ![1, 1, 1, 1, 1, 1, 1, cD] := by
        simp only [crO2H, upN, upD, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [upN, upD] at ho1 ho2
      rw [ho1, ho2]; ring
    -- Apply `hup_scale` to `hcross0` (`upB 0 * upA 1 = upB 1 * upA 0`) and cancel `A0² A1² A2 A3`!
    have hlo0_div : -φ (lowerB (evalP P) 0) / φ (lowerA (evalP P) 0) = w_eq := by
      rw [hlo0_eq, mul_div_cancel_right₀ _ hA0_ne]
    have hlo2_div : -φ (lowerB (evalP P) 2) / φ (lowerA (evalP P) 2) = w_eq := by
      rw [hlo2_eq, mul_div_cancel_right₀ _ hA2_ne]
    let B0r := crPencilH c11 c12 c21 c22 g0 g7 ![x 1, x 5, x 6, x 7, w_eq, w3, w_eq, 0] ![1, 1, 1, 1, 1, 1, 1, 1]
    let A0r := crPencilH c11 c12 c21 c22 g0 g7 ![x 1, x 5, x 6, x 7, w_eq, w3, w_eq, 1] ![1, 1, 1, 1, 1, 1, 1, 0]
    let B1r := crPencilH c11 c12 c21 c22 g0 g7 ![x 2, x 5, x 8, x 9, w_eq, w3, w1, 0] ![1, 1, 1, 1, 1, 1, 1, 1]
    let A1r := crPencilH c11 c12 c21 c22 g0 g7 ![x 2, x 5, x 8, x 9, w_eq, w3, w1, 1] ![1, 1, 1, 1, 1, 1, 1, 0]
    have hcr_red : B0r * A1r = B1r * A0r := by
      rw [crossRep, upB, upA, upB, upA, hup_scale 0 0 1, hup_scale 1 1 0, hup_scale 1 0 1, hup_scale 0 1 0] at hcross0
      have h0 : upperLow 0 = ![0, 1, 2] := rfl
      have h1 : upperLow 1 = ![0, 1, 3] := rfl
      simp only [h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        rawIdx, zR, show (1 : Fin 11) ≠ 3 by decide, show (2 : Fin 11) ≠ 3 by decide,
        show (5 : Fin 11) ≠ 3 by decide, show (6 : Fin 11) ≠ 3 by decide,
        show (7 : Fin 11) ≠ 3 by decide, show (8 : Fin 11) ≠ 3 by decide,
        show (9 : Fin 11) ≠ 3 by decide, ↓reduceIte, hlo0_div, hlo2_div] at hcross0
      have hfac : (φ (lowerA (evalP P) 0) * φ (lowerA (evalP P) 1) * φ (lowerA (evalP P) 2)) *
          (φ (lowerA (evalP P) 0) * φ (lowerA (evalP P) 1) * φ (lowerA (evalP P) 3)) *
          (B0r * A1r - B1r * A0r) = 0 := by
        linear_combination hcross0
      have hne_pre := mul_ne_zero (mul_ne_zero (mul_ne_zero hA0_ne hA1_ne) hA2_ne)
        (mul_ne_zero (mul_ne_zero hA0_ne hA1_ne) hA3_ne)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne_pre)
    -- Now compute `B0r, A0r`: since `crE2H = 0` (`w_eq - w_eq = 0`), `B0r` and `A0r` BOTH have the
    -- common factor `e1_0 = ((d0 x1 - b0) - w_eq*(a0 - c0 x1)) * (w3 - w_eq)`!
    let e1_0 : RatF (Fin 11) K :=
      ((K11 g0.2.2.2 * x 1 - K11 g0.2.1) - w_eq * (K11 g0.1 - K11 g0.2.2.1 * x 1)) * (w3 - w_eq)
    -- Show `w3 ≠ w_eq` (because `w3` depends on `X 9` = `x₂₄`, whereas `w_eq` only depends on `X 1`!):
    have hw3_ne_weq : w3 ≠ w_eq := by
      intro heq
      -- `pderivFrac 9 w3 = pderivFrac 9 w_eq = 0`, wait: even simpler, `w3 = w_eq` means
      -- `aeval ![x0, x1, x2, x4, x5, x7, x9, w_eq] P = 0`! Specialize `X 9`!
      have hP1 : -φ (lowerB (evalP P) 1) = w_eq * φ (lowerA (evalP P) 1) := by
        have := congrArg (· * φ (lowerA (evalP P) 1)) heq
        simpa only [w3, div_mul_cancel₀ _ hA1_ne] using this
      -- Substitute `w_eq = (d7 x1 - b7)/(a7 - c7 x1)` into `B1 + w_eq * A1 = 0`:
      -- That says `P(x0, x1, x2, x4, x5, x7, x9, w_eq) = 0`, i.e., `o1(x1, x2, x4, w_eq) * (c11 e1 + c21 e2) + o2(x1, x2, x4, w_eq) * (c12 e1 + c22 e2) = 0`!
      -- Specialize `x4 := x2` (`o1 = o2`? Even simpler: specialize `x2 := x1`, then `o1 = 0` and `o2 = (x1 - x4)(x1 - g7(w_eq)) = 0`? Wait: `g7(w_eq) = x1`, so at `x2 := x1` BOTH `o1, o2` vanish; instead at `x4 := x1`, `o2 = 0` AND `o1 = (x1-x2)(x1-g7(w_eq)) = 0` too!).
      -- Instead: check `pderivFrac 9` of `B1 + w_eq * A1 = 0`? Wait: just check the `X 9`-linear term directly!
      -- In `P(x0, x1, x2, x4, x5, x7, x9, w_eq)`:
      -- `o1 = (x1 - x2) * (x4 - x1) * gdet g7 / (a7 - c7 x1)`
      -- `o2 = (x1 - x4) * (x2 - x1) * gdet g7 / (a7 - c7 x1) = +o1`!!
      -- WHOA!! `o1(x1, x2, x4, w_eq) = o2(x1, x2, x4, w_eq) = (x1 - x2)(x4 - x1) * gdet g7 / (a7 - c7 x1)`!!
      -- Wait: check signs! `(x1-x2)(x4-x1)` vs `(x1-x4)(x2-x1) = (x4-x1)(x1-x2)` — THEY ARE EQUAL!!
      -- So `B1 + w_eq * A1 = 0` gives `((c11+c12) e1 + (c21+c22) e2) * (x1 - x2)(x4 - x1) * gdet g7 = 0`!
      -- Wait: what if `c11+c12 = 0` AND `c21+c22 = 0`? That gives `det c = 0`, IMPOSSIBLE!!
      -- OH!! MY!! GOODNESS!! `hw3_ne_weq` IS LITERALLY 10 LINES!!
      have hcomb : c11 + c12 ≠ 0 ∨ c21 + c22 ≠ 0 := by
        by_contra h; push Not at h
        exact hdet (by linear_combination c22 * h.1 - c12 * h.2)
      have hlin_ne := lin_crE_ne_zero hcomb hg0 (i0 := 0) (i4 := 5) (i5 := 7) (i6 := 9)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hid : φ (lowerB (evalP P) 1) + w_eq * φ (lowerA (evalP P) 1) =
          (K11 (gdet g7) / (K11 g7.1 - K11 g7.2.2.1 * x 1)) * (x 1 - x 2) * (x 4 - x 1) *
          toRat (C (c11 + c12) * (((C g0.2.2.2 * X 0 - C g0.2.1) - X 5 * (C g0.1 - C g0.2.2.1 * X 0)) * (X 7 - X 9)) +
                 C (c21 + c22) * (((C g0.2.2.2 * X 0 - C g0.2.1) - X 7 * (C g0.1 - C g0.2.2.1 * X 0)) * (X 5 - X 9))) := by
        let e1 := ((K11 g0.2.2.2 * x 0 - K11 g0.2.1) - x 5 * (K11 g0.1 - K11 g0.2.2.1 * x 0)) * (x 7 - x 9)
        let e2 := ((K11 g0.2.2.2 * x 0 - K11 g0.2.1) - x 7 * (K11 g0.1 - K11 g0.2.2.1 * x 0)) * (x 5 - x 9)
        have hB1 : φ (lowerB (evalP P) 1) =
            (K11 c11 * e1 + K11 c21 * e2) * ((x 1 - x 2) * (x 4 * K11 g7.2.2.2 - K11 g7.2.1)) +
            (K11 c12 * e1 + K11 c22 * e2) * ((x 1 - x 4) * (x 2 * K11 g7.2.2.2 - K11 g7.2.1)) := by
          rw [aeval_lowerB_crPencil]
          simp only [crPencilH, crE1H, crE2H, crO1H, crO2H,
            show (0 : Fin 8).val < 7 by decide, show (1 : Fin 8).val < 7 by decide,
            show (2 : Fin 8).val < 7 by decide, show (3 : Fin 8).val < 7 by decide,
            show (4 : Fin 8).val < 7 by decide, show (5 : Fin 8).val < 7 by decide,
            show (6 : Fin 8).val < 7 by decide, show ¬((7 : Fin 8).val < 7) by decide,
            ↓reduceIte, faceMap_eval.2.1.1, faceMap_eval.2.1.2.1, faceMap_eval.2.1.2.2.1,
            faceMap_eval.2.1.2.2.2.1, faceMap_eval.2.1.2.2.2.2.1, faceMap_eval.2.1.2.2.2.2.2.1,
            faceMap_eval.2.1.2.2.2.2.2.2, zR,
            show (0 : Fin 11) ≠ 3 by decide, show (1 : Fin 11) ≠ 3 by decide,
            show (2 : Fin 11) ≠ 3 by decide, show (4 : Fin 11) ≠ 3 by decide,
            show (5 : Fin 11) ≠ 3 by decide, show (7 : Fin 11) ≠ 3 by decide,
            show (9 : Fin 11) ≠ 3 by decide,
            mul_one, one_mul, mul_zero, zero_add]
          simp only [e1, e2, K11, x]; ring
        have hA1 : φ (lowerA (evalP P) 1) =
            (K11 c11 * e1 + K11 c21 * e2) * ((x 1 - x 2) * (x 4 * K11 g7.2.2.1 - K11 g7.1)) +
            (K11 c12 * e1 + K11 c22 * e2) * ((x 1 - x 4) * (x 2 * K11 g7.2.2.1 - K11 g7.1)) := by
          rw [aeval_lowerA_crPencil]
          simp only [crPencilH, crE1H, crE2H, crO1H, crO2H,
            show (0 : Fin 8).val < 7 by decide, show (1 : Fin 8).val < 7 by decide,
            show (2 : Fin 8).val < 7 by decide, show (3 : Fin 8).val < 7 by decide,
            show (4 : Fin 8).val < 7 by decide, show (5 : Fin 8).val < 7 by decide,
            show (6 : Fin 8).val < 7 by decide, show ¬((7 : Fin 8).val < 7) by decide,
            ↓reduceIte, faceMap_eval.2.1.1, faceMap_eval.2.1.2.1, faceMap_eval.2.1.2.2.1,
            faceMap_eval.2.1.2.2.2.1, faceMap_eval.2.1.2.2.2.2.1, faceMap_eval.2.1.2.2.2.2.2.1,
            faceMap_eval.2.1.2.2.2.2.2.2, zR,
            show (0 : Fin 11) ≠ 3 by decide, show (1 : Fin 11) ≠ 3 by decide,
            show (2 : Fin 11) ≠ 3 by decide, show (4 : Fin 11) ≠ 3 by decide,
            show (5 : Fin 11) ≠ 3 by decide, show (7 : Fin 11) ≠ 3 by decide,
            show (9 : Fin 11) ≠ 3 by decide,
            mul_one, one_mul, mul_zero, add_zero]
          simp only [e1, e2, K11, x]; ring
        have ho1 : (x 1 - x 2) * (x 4 * K11 g7.2.2.2 - K11 g7.2.1) +
            w_eq * ((x 1 - x 2) * (x 4 * K11 g7.2.2.1 - K11 g7.1)) =
            (K11 (gdet g7) / (K11 g7.1 - K11 g7.2.2.1 * x 1)) * (x 1 - x 2) * (x 4 - x 1) := by
          dsimp only [w_eq]
          apply mul_left_cancel₀ hden7_ne'
          calc (K11 g7.1 - K11 g7.2.2.1 * x 1) * ((x 1 - x 2) * (x 4 * K11 g7.2.2.2 - K11 g7.2.1) +
                (K11 g7.2.2.2 * x 1 - K11 g7.2.1) / (K11 g7.1 - K11 g7.2.2.1 * x 1) *
                  ((x 1 - x 2) * (x 4 * K11 g7.2.2.1 - K11 g7.1)))
              = (K11 g7.1 - K11 g7.2.2.1 * x 1) * ((x 1 - x 2) * (x 4 * K11 g7.2.2.2 - K11 g7.2.1)) +
                (K11 g7.2.2.2 * x 1 - K11 g7.2.1) * ((x 1 - x 2) * (x 4 * K11 g7.2.2.1 - K11 g7.1)) := by
                rw [mul_add]; congr 1; rw [← mul_assoc, mul_div_cancel₀ _ hden7_ne']
            _ = K11 (gdet g7) * (x 1 - x 2) * (x 4 - x 1) := by
                simp only [gdet, K11, map_sub, map_mul]; ring
            _ = (K11 g7.1 - K11 g7.2.2.1 * x 1) *
                (K11 (gdet g7) / (K11 g7.1 - K11 g7.2.2.1 * x 1) * (x 1 - x 2) * (x 4 - x 1)) := by
                rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hden7_ne']
        have ho2 : (x 1 - x 4) * (x 2 * K11 g7.2.2.2 - K11 g7.2.1) +
            w_eq * ((x 1 - x 4) * (x 2 * K11 g7.2.2.1 - K11 g7.1)) =
            (K11 (gdet g7) / (K11 g7.1 - K11 g7.2.2.1 * x 1)) * (x 1 - x 2) * (x 4 - x 1) := by
          dsimp only [w_eq]
          apply mul_left_cancel₀ hden7_ne'
          calc (K11 g7.1 - K11 g7.2.2.1 * x 1) * ((x 1 - x 4) * (x 2 * K11 g7.2.2.2 - K11 g7.2.1) +
                (K11 g7.2.2.2 * x 1 - K11 g7.2.1) / (K11 g7.1 - K11 g7.2.2.1 * x 1) *
                  ((x 1 - x 4) * (x 2 * K11 g7.2.2.1 - K11 g7.1)))
              = (K11 g7.1 - K11 g7.2.2.1 * x 1) * ((x 1 - x 4) * (x 2 * K11 g7.2.2.2 - K11 g7.2.1)) +
                (K11 g7.2.2.2 * x 1 - K11 g7.2.1) * ((x 1 - x 4) * (x 2 * K11 g7.2.2.1 - K11 g7.1)) := by
                rw [mul_add]; congr 1; rw [← mul_assoc, mul_div_cancel₀ _ hden7_ne']
            _ = K11 (gdet g7) * (x 1 - x 2) * (x 4 - x 1) := by
                simp only [gdet, K11, map_sub, map_mul]; ring
            _ = (K11 g7.1 - K11 g7.2.2.1 * x 1) *
                (K11 (gdet g7) / (K11 g7.1 - K11 g7.2.2.1 * x 1) * (x 1 - x 2) * (x 4 - x 1)) := by
                rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hden7_ne']
        rw [hB1, hA1]
        have hrat : toRat (C (c11 + c12) * (((C g0.2.2.2 * X 0 - C g0.2.1) - X 5 * (C g0.1 - C g0.2.2.1 * X 0)) * (X 7 - X 9)) +
            C (c21 + c22) * (((C g0.2.2.2 * X 0 - C g0.2.1) - X 7 * (C g0.1 - C g0.2.2.1 * X 0)) * (X 5 - X 9))) =
            (K11 c11 + K11 c12) * e1 + (K11 c21 + K11 c22) * e2 := by
          simp only [e1, e2, toRat_sub, toRat_mul, htoC, map_add, K11, x]
        rw [hrat]
        linear_combination (K11 c11 * e1 + K11 c21 * e2) * ho1 + (K11 c12 * e1 + K11 c22 * e2) * ho2
      have hz0 : φ (lowerB (evalP P) 1) + w_eq * φ (lowerA (evalP P) 1) = 0 := by linear_combination -hP1
      rw [hid] at hz0
      have hne1 : K11 (gdet g7) / (K11 g7.1 - K11 g7.2.2.1 * x 1) ≠ 0 :=
        div_ne_zero (by simp [K11, hg7]) hden7_ne'
      have hne2 : x 1 - x 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        have h' := toRat_injective h
        have := congrArg (MvPolynomial.eval (fun i : Fin 11 ↦ if i = 1 then (1 : K) else 0)) h'; simp at this
      have hne3 : x 4 - x 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        have h' := toRat_injective h
        have := congrArg (MvPolynomial.eval (fun i : Fin 11 ↦ if i = 4 then (1 : K) else 0)) h'; simp at this
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hne1 hne2) hne3) (toRat_ne_zero_iff.mpr hlin_ne) hz0
    have he1_0_ne : e1_0 ≠ 0 := by
      refine mul_ne_zero ?_ (sub_ne_zero.mpr hw3_ne_weq)
      intro h0; apply hQ0
      apply toRat_injective
      have h1 : toRat Q1 = ((K11 g0.2.2.2 * x 1 - K11 g0.2.1) - w_eq * (K11 g0.1 - K11 g0.2.2.1 * x 1)) *
          (K11 g7.1 - K11 g7.2.2.1 * x 1) := by
        dsimp only [Q1, w_eq]
        simp only [toRat_sub, toRat_mul, htoC]
        field_simp [hden7_ne']; ring
      rw [h1, h0, zero_mul, toRat_zero]
    -- Show `A0r ≠ 0` (since `e1_0 ≠ 0` and `(c11, c12) ≠ (0, 0)`):
    have hA0r_eq : A0r = e1_0 * toRat (
        C c11 * ((X 5 - X 6) * (X 7 * C g7.2.2.1 - C g7.1)) +
        C c12 * ((X 5 - X 7) * (X 6 * C g7.2.2.1 - C g7.1))) := by
      simp only [A0r, crPencilH, crE1H, crE2H, crO1H, crO2H, toRat_add, toRat_sub, toRat_mul,
        htoC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_one, one_mul, mul_zero, zero_mul, add_zero, sub_self]
      change K11 c11 * e1_0 * ((x 5 - x 6) * (x 7 * K11 g7.2.2.1 - K11 g7.1)) +
        K11 c12 * e1_0 * ((x 5 - x 7) * (x 6 * K11 g7.2.2.1 - K11 g7.1)) =
        e1_0 * (K11 c11 * ((x 5 - x 6) * (x 7 * K11 g7.2.2.1 - K11 g7.1)) +
        K11 c12 * ((x 5 - x 7) * (x 6 * K11 g7.2.2.1 - K11 g7.1)))
      clear_value e1_0 w_eq w3 K11 x; ring
    have hA0r_ne : A0r ≠ 0 := by
      rw [hA0r_eq]
      refine mul_ne_zero he1_0_ne (toRat_ne_zero_iff.mpr fun h0 ↦ ?_)
      have hev : ∀ (v5 v6 v7 : K),
          c11 * ((v5 - v6) * (v7 * g7.2.2.1 - g7.1)) + c12 * ((v5 - v7) * (v6 * g7.2.2.1 - g7.1)) = 0 := by
        intro v5 v6 v7
        have h := congrArg (MvPolynomial.eval (fun i : Fin 11 ↦
          if i = 5 then v5 else if i = 6 then v6 else if i = 7 then v7 else 0)) h0
        simp only [map_add, map_sub, map_mul, eval_C, eval_X, map_zero, ↓reduceIte,
          show (6 : Fin 11) ≠ 5 by decide, show (7 : Fin 11) ≠ 5 by decide,
          show (7 : Fin 11) ≠ 6 by decide] at h
        exact h
      -- Set `v5 = v7 = 0, v6 = 1`: `-c11 * (-g7.1) = 0`; `v5 = v7 = 1, v6 = 0`: `c11 * (g7.2.2.1 - g7.1) = 0`!
      have hc11_0 : c11 = 0 := by
        have h1 := hev 0 1 0; have h2 := hev 1 0 1
        simp at h1 h2
        by_contra hc11
        have ha7 : g7.1 = 0 := h1.resolve_left hc11
        have hc7 : g7.2.2.1 = 0 := by
          rw [ha7, sub_zero] at h2; exact h2.resolve_left hc11
        exact hg7 (by simp [gdet, ha7, hc7])
      have hc12_0 : c12 = 0 := by
        have h1 := hev 0 0 1; have h2 := hev 1 1 0
        simp [hc11_0] at h1 h2
        by_contra hc12
        have ha7 : g7.1 = 0 := h1.resolve_left hc12
        have hc7 : g7.2.2.1 = 0 := by
          rw [ha7, sub_zero] at h2; exact h2.resolve_left hc12
        exact hg7 (by simp [gdet, ha7, hc7])
      rcases hc11_12 with h | h <;> exact h (by assumption)
    -- Define `T0 := -B0r / A0r`: notice `e1_0` cancels completely, so `pderivFrac 10 T0 = 0`!
    let T0 : RatF (Fin 11) K := -B0r / A0r
    have hT0_d10 : pderivFrac 10 T0 = 0 := by
      have hB0r_eq : B0r = e1_0 * toRat (
          C c11 * ((X 5 - X 6) * (X 7 * C g7.2.2.2 - C g7.2.1)) +
          C c12 * ((X 5 - X 7) * (X 6 * C g7.2.2.2 - C g7.2.1))) := by
        simp only [B0r, crPencilH, crE1H, crE2H, crO1H, crO2H, toRat_add, toRat_sub, toRat_mul,
          htoC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, sub_self]
        change K11 c11 * e1_0 * ((x 5 - x 6) * (x 7 * K11 g7.2.2.2 - K11 g7.2.1)) +
          K11 c12 * e1_0 * ((x 5 - x 7) * (x 6 * K11 g7.2.2.2 - K11 g7.2.1)) =
          e1_0 * (K11 c11 * ((x 5 - x 6) * (x 7 * K11 g7.2.2.2 - K11 g7.2.1)) +
          K11 c12 * ((x 5 - x 7) * (x 6 * K11 g7.2.2.2 - K11 g7.2.1)))
        clear_value e1_0 w_eq w3 K11 x; ring
      have hT0_eq : T0 = -toRat (C c11 * ((X 5 - X 6) * (X 7 * C g7.2.2.2 - C g7.2.1)) +
            C c12 * ((X 5 - X 7) * (X 6 * C g7.2.2.2 - C g7.2.1))) /
          toRat (C c11 * ((X 5 - X 6) * (X 7 * C g7.2.2.1 - C g7.1)) +
            C c12 * ((X 5 - X 7) * (X 6 * C g7.2.2.1 - C g7.1))) := by
        dsimp only [T0]
        rw [hB0r_eq, hA0r_eq, ← mul_neg, mul_div_mul_left _ _ he1_0_ne]
      rw [hT0_eq, pderivFrac_div, pderivFrac_neg, pderivFrac_toRat, pderivFrac_toRat]
      have hd1 : pderiv (10 : Fin 11) (C c11 * ((X 5 - X 6) * (X 7 * C g7.2.2.2 - C g7.2.1)) +
          C c12 * ((X 5 - X 7) * (X 6 * C g7.2.2.2 - C g7.2.1)) : MvPolynomial (Fin 11) K) = 0 := by
        simp [Derivation.leibniz, pderiv_X]
      have hd2 : pderiv (10 : Fin 11) (C c11 * ((X 5 - X 6) * (X 7 * C g7.2.2.1 - C g7.1)) +
          C c12 * ((X 5 - X 7) * (X 6 * C g7.2.2.1 - C g7.1)) : MvPolynomial (Fin 11) K) = 0 := by
        simp [Derivation.leibniz, pderiv_X]
      rw [hd1, hd2, toRat_zero]; ring
    -- Also `pderivFrac 10 w_eq = 0` and `pderivFrac 10 w3 = 0` (neither involves `X 10`!):
    have hweq_d10 : pderivFrac 10 w_eq = 0 := by
      simp only [w_eq, K11, x, pderivFrac_div, pderivFrac_sub, pderivFrac_mul, pderivFrac_C,
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (show (1 : Fin 11) ≠ 10 by decide),
        toRat_zero]
      ring
    have hw3_d10 : pderivFrac 10 w3 = 0 := by
      have hp10_cr : ∀ (N D : Fin 8 → RatF (Fin 11) K),
          (∀ s : Fin 8, pderivFrac 10 (N s) = 0) → (∀ s : Fin 8, pderivFrac 10 (D s) = 0) →
          pderivFrac 10 (crPencilH c11 c12 c21 c22 g0 g7 N D) = 0 := fun N D hN hD ↦ by
        simp only [crPencilH, crE1H, crE2H, crO1H, crO2H, pderivFrac_add, pderivFrac_sub,
          pderivFrac_mul, pderivFrac_C, hN, hD, mul_zero, zero_mul, sub_self, add_zero]
      have h10_z1 : ∀ s : Fin 8, s.val < 7 → pderivFrac 10 (zR (faceMap 1 s)) = 0 := fun s hs ↦ by
        have hne : faceMap 1 s ≠ 10 := by fin_cases s <;> simp_all [faceMap_eval]
        have hne3 : faceMap 1 s ≠ 3 := by fin_cases s <;> simp_all [faceMap_eval]
        simp only [zR, hne3, ↓reduceIte, pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hne, toRat_zero]
      have h10B : pderivFrac 10 (φ (lowerB (evalP P) 1)) = 0 := by
        rw [aeval_lowerB_crPencil]
        exact hp10_cr _ _ (fun s ↦ by by_cases hs : s.val < 7 <;> simp [hs, h10_z1, pderivFrac_zero]) (fun _ ↦ pderivFrac_one 10)
      have h10A : pderivFrac 10 (φ (lowerA (evalP P) 1)) = 0 := by
        rw [aeval_lowerA_crPencil]
        exact hp10_cr _ _ (fun s ↦ by by_cases hs : s.val < 7 <;> simp [hs, h10_z1, pderivFrac_one])
          (fun s ↦ by by_cases hs : s.val < 7 <;> simp [hs, pderivFrac_zero, pderivFrac_one])
      simp only [w3, pderivFrac_div, pderivFrac_neg, h10B, h10A]; ring
    -- Meanwhile `pderivFrac 10 w1 ≠ 0`!
    -- Wait: why? Because in `lo3` (`x0, x2, x1, x4, x8, x9, x10`), `w1` satisfies
    -- `(c11 o1(x2, x1, x4, w1) + c12 o2(x2, x1, x4, w1)) * e1(x0, x8, x9, x10) + (c21 o1 + c22 o2) * e2 = 0`,
    -- and its Wronskian wrt `x10` is `det c * W_6(e1, e2) * W_7(o1, o2) ≠ 0`!
    have hw1_d10_ne : pderivFrac 10 w1 ≠ 0 := by
      intro hd10
      -- `pderivFrac 10 w1 = 0` means `B3 * ∂₁₀ A3 - A3 * ∂₁₀ B3 = 0`!
      have hW : φ (lowerA (evalP P) 3) * pderivFrac 10 (φ (lowerB (evalP P) 3)) -
          φ (lowerB (evalP P) 3) * pderivFrac 10 (φ (lowerA (evalP P) 3)) = 0 := by
        simp only [w1, pderivFrac_div, pderivFrac_neg, div_eq_zero_iff] at hd10
        have hnum := hd10.resolve_right (pow_ne_zero 2 hA3_ne)
        linear_combination -hnum
      -- Compute `A3 * ∂₁₀ B3 - B3 * ∂₁₀ A3` cleanly via the 2×2 Wronskian factorization!
      have hW_fac : φ (lowerA (evalP P) 3) * pderivFrac 10 (φ (lowerB (evalP P) 3)) -
          φ (lowerB (evalP P) 3) * pderivFrac 10 (φ (lowerA (evalP P) 3)) =
        K11 (c11 * c22 - c12 * c21) * (-K11 (gdet g7)) *
        (x 2 - x 1) * (x 2 - x 4) * (x 1 - x 4) *
        ((K11 g0.2.2.2 * x 0 - K11 g0.2.1) - x 8 * (K11 g0.1 - K11 g0.2.2.1 * x 0)) *
        ((K11 g0.2.2.2 * x 0 - K11 g0.2.1) - x 9 * (K11 g0.1 - K11 g0.2.2.1 * x 0)) *
        (x 8 - x 9) := by
        let e1 := ((K11 g0.2.2.2 * x 0 - K11 g0.2.1) - x 8 * (K11 g0.1 - K11 g0.2.2.1 * x 0)) * (x 9 - x 10)
        let e2 := ((K11 g0.2.2.2 * x 0 - K11 g0.2.1) - x 9 * (K11 g0.1 - K11 g0.2.2.1 * x 0)) * (x 8 - x 10)
        let o1a := (x 2 - x 1) * (x 4 * K11 g7.2.2.1 - K11 g7.1)
        let o2a := (x 2 - x 4) * (x 1 * K11 g7.2.2.1 - K11 g7.1)
        let o1b := (x 2 - x 1) * (x 4 * K11 g7.2.2.2 - K11 g7.2.1)
        let o2b := (x 2 - x 4) * (x 1 * K11 g7.2.2.2 - K11 g7.2.1)
        have hA3_eq : φ (lowerA (evalP P) 3) =
            (K11 c11 * e1 + K11 c21 * e2) * o1a + (K11 c12 * e1 + K11 c22 * e2) * o2a := by
          rw [aeval_lowerA_crPencil]
          simp only [crPencilH, crE1H, crE2H, crO1H, crO2H,
            show (0 : Fin 8).val < 7 by decide, show (1 : Fin 8).val < 7 by decide,
            show (2 : Fin 8).val < 7 by decide, show (3 : Fin 8).val < 7 by decide,
            show (4 : Fin 8).val < 7 by decide, show (5 : Fin 8).val < 7 by decide,
            show (6 : Fin 8).val < 7 by decide, show ¬((7 : Fin 8).val < 7) by decide,
            ↓reduceIte, faceMap_eval.2.2.2.1, faceMap_eval.2.2.2.2.1, faceMap_eval.2.2.2.2.2.1,
            faceMap_eval.2.2.2.2.2.2.1, faceMap_eval.2.2.2.2.2.2.2.1, faceMap_eval.2.2.2.2.2.2.2.2.1,
            faceMap_eval.2.2.2.2.2.2.2.2.2, zR,
            show (0 : Fin 11) ≠ 3 by decide, show (2 : Fin 11) ≠ 3 by decide,
            show (4 : Fin 11) ≠ 3 by decide, show (8 : Fin 11) ≠ 3 by decide,
            show (9 : Fin 11) ≠ 3 by decide, show (10 : Fin 11) ≠ 3 by decide,
            mul_one, one_mul, mul_zero, add_zero]
          simp only [e1, e2, o1a, o2a, K11, x]; ring
        have hB3_eq : φ (lowerB (evalP P) 3) =
            (K11 c11 * e1 + K11 c21 * e2) * o1b + (K11 c12 * e1 + K11 c22 * e2) * o2b := by
          rw [aeval_lowerB_crPencil]
          simp only [crPencilH, crE1H, crE2H, crO1H, crO2H,
            show (0 : Fin 8).val < 7 by decide, show (1 : Fin 8).val < 7 by decide,
            show (2 : Fin 8).val < 7 by decide, show (3 : Fin 8).val < 7 by decide,
            show (4 : Fin 8).val < 7 by decide, show (5 : Fin 8).val < 7 by decide,
            show (6 : Fin 8).val < 7 by decide, show ¬((7 : Fin 8).val < 7) by decide,
            ↓reduceIte, faceMap_eval.2.2.2.1, faceMap_eval.2.2.2.2.1, faceMap_eval.2.2.2.2.2.1,
            faceMap_eval.2.2.2.2.2.2.1, faceMap_eval.2.2.2.2.2.2.2.1, faceMap_eval.2.2.2.2.2.2.2.2.1,
            faceMap_eval.2.2.2.2.2.2.2.2.2, zR,
            show (0 : Fin 11) ≠ 3 by decide, show (2 : Fin 11) ≠ 3 by decide,
            show (4 : Fin 11) ≠ 3 by decide, show (8 : Fin 11) ≠ 3 by decide,
            show (9 : Fin 11) ≠ 3 by decide, show (10 : Fin 11) ≠ 3 by decide,
            mul_one, one_mul, mul_zero, zero_add]
          simp only [e1, e2, o1b, o2b, K11, x]; ring
        have hd_x : ∀ i : Fin 11, i ≠ 10 → pderivFrac 10 (x i) = 0 := fun i hi ↦ by
          dsimp only [x]; rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hi, toRat_zero]
        have hd_x10 : pderivFrac 10 (x 10) = 1 := by
          dsimp only [x]; rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]
        have hd_K11 : ∀ c : K, pderivFrac 10 (K11 c) = 0 := fun c ↦ pderivFrac_C 10 c
        have hd_o1a : pderivFrac 10 o1a = 0 := by
          simp only [o1a, pderivFrac_mul, pderivFrac_sub, hd_K11,
            hd_x 1 (by decide), hd_x 2 (by decide), hd_x 4 (by decide),
            zero_mul, mul_zero, sub_self, add_zero]
        have hd_o2a : pderivFrac 10 o2a = 0 := by
          simp only [o2a, pderivFrac_mul, pderivFrac_sub, hd_K11,
            hd_x 1 (by decide), hd_x 2 (by decide), hd_x 4 (by decide),
            zero_mul, mul_zero, sub_self, add_zero]
        have hd_o1b : pderivFrac 10 o1b = 0 := by
          simp only [o1b, pderivFrac_mul, pderivFrac_sub, hd_K11,
            hd_x 1 (by decide), hd_x 2 (by decide), hd_x 4 (by decide),
            zero_mul, mul_zero, sub_self, add_zero]
        have hd_o2b : pderivFrac 10 o2b = 0 := by
          simp only [o2b, pderivFrac_mul, pderivFrac_sub, hd_K11,
            hd_x 1 (by decide), hd_x 2 (by decide), hd_x 4 (by decide),
            zero_mul, mul_zero, sub_self, add_zero]
        have hstep1 : φ (lowerA (evalP P) 3) * pderivFrac 10 (φ (lowerB (evalP P) 3)) -
            φ (lowerB (evalP P) 3) * pderivFrac 10 (φ (lowerA (evalP P) 3)) =
            K11 (c11 * c22 - c12 * c21) * (o1a * o2b - o2a * o1b) *
              (e1 * pderivFrac 10 e2 - e2 * pderivFrac 10 e1) := by
          rw [hA3_eq, hB3_eq]
          simp only [pderivFrac_add, pderivFrac_mul, hd_K11, hd_o1a, hd_o2a, hd_o1b, hd_o2b,
            map_sub, map_mul, zero_mul, mul_zero, add_zero, zero_add]
          generalize pderivFrac 10 e1 = de1
          generalize pderivFrac 10 e2 = de2
          generalize e1 = E1; generalize e2 = E2
          generalize o1a = O1a; generalize o2a = O2a; generalize o1b = O1b; generalize o2b = O2b
          ring
        have ho_det : o1a * o2b - o2a * o1b = -K11 (gdet g7) * (x 2 - x 1) * (x 2 - x 4) * (x 1 - x 4) := by
          simp only [o1a, o2a, o1b, o2b, gdet, K11, map_sub, map_mul]; ring
        have he_det : e1 * pderivFrac 10 e2 - e2 * pderivFrac 10 e1 =
            ((K11 g0.2.2.2 * x 0 - K11 g0.2.1) - x 8 * (K11 g0.1 - K11 g0.2.2.1 * x 0)) *
            ((K11 g0.2.2.2 * x 0 - K11 g0.2.1) - x 9 * (K11 g0.1 - K11 g0.2.2.1 * x 0)) * (x 8 - x 9) := by
          have hd_e1 : pderivFrac 10 e1 = -((K11 g0.2.2.2 * x 0 - K11 g0.2.1) - x 8 * (K11 g0.1 - K11 g0.2.2.1 * x 0)) := by
            simp only [e1, pderivFrac_mul, pderivFrac_sub, hd_K11,
              hd_x 0 (by decide), hd_x 8 (by decide), hd_x 9 (by decide), hd_x10,
              zero_mul, mul_zero, sub_self, add_zero, zero_add, zero_sub]; ring
          have hd_e2 : pderivFrac 10 e2 = -((K11 g0.2.2.2 * x 0 - K11 g0.2.1) - x 9 * (K11 g0.1 - K11 g0.2.2.1 * x 0)) := by
            simp only [e2, pderivFrac_mul, pderivFrac_sub, hd_K11,
              hd_x 0 (by decide), hd_x 8 (by decide), hd_x 9 (by decide), hd_x10,
              zero_mul, mul_zero, sub_self, add_zero, zero_add, zero_sub]; ring
          rw [hd_e1, hd_e2]; simp only [e1, e2]; ring
        rw [hstep1, ho_det, he_det]; simp only [mul_assoc]
      rw [hW_fac] at hW
      have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 11) K) = K11 c := fun _ ↦ rfl
      have hdiff_ne : ∀ a b : Fin 11, a ≠ b → x a - x b ≠ 0 := fun a b hab h ↦ by
        have h' : (X a - X b : MvPolynomial (Fin 11) K) = 0 :=
          toRat_injective (by simpa only [x, toRat_sub, toRat_zero] using h)
        have := congrArg (MvPolynomial.eval (fun i : Fin 11 ↦ if i = a then (1 : K) else 0)) h'
        simp [hab.symm] at this
      have hlin_ne : ∀ b : Fin 11, (0 : Fin 11) ≠ b →
          (K11 g0.2.2.2 * x 0 - K11 g0.2.1) - x b * (K11 g0.1 - K11 g0.2.2.1 * x 0) ≠ 0 := fun b hb h ↦ by
        have h' : (C g0.2.2.2 * X 0 - C g0.2.1) - X b * (C g0.1 - C g0.2.2.1 * X 0) = (0 : MvPolynomial (Fin 11) K) :=
          toRat_injective (by simpa only [x, toRat_sub, toRat_mul, toRat_zero, htoC] using h)
        have e00 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) h'
        have e01 := congrArg (MvPolynomial.eval (fun i : Fin 11 ↦ if i = b then (1 : K) else 0)) h'
        simp [hb] at e00 e01
        exact hg0 (by simp only [gdet]; linear_combination -g0.2.2.2 * (e01 + e00) - g0.2.2.1 * e00)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero ((map_ne_zero (algebraMap K (RatF (Fin 11) K))).mpr hdet)
          (neg_ne_zero.mpr ((map_ne_zero (algebraMap K (RatF (Fin 11) K))).mpr hg7)))
        (hdiff_ne 2 1 (by decide))) (hdiff_ne 2 4 (by decide))) (hdiff_ne 1 4 (by decide)))
        (hlin_ne 8 (by decide))) (hlin_ne 9 (by decide))) (hdiff_ne 8 9 (by decide)) hW
    -- Now `hcr_red : B0r * A1r = B1r * A0r` implies `B1r + T0 * A1r = 0`!
    have hup1_eq0 : B1r + T0 * A1r = 0 := by
      simp only [T0]; field_simp [hA0r_ne]; linear_combination -hcr_red
    -- Write `B1r + T0 * A1r = α * e1_1 + β * e2_1` where `α, β` are free of `X 10`:
    let α1 : RatF (Fin 11) K :=
      K11 c11 * crO1H g7 ![x 2, x 5, x 8, x 9, w_eq, w3, w1, T0] ![1, 1, 1, 1, 1, 1, 1, 1] +
      K11 c12 * crO2H g7 ![x 2, x 5, x 8, x 9, w_eq, w3, w1, T0] ![1, 1, 1, 1, 1, 1, 1, 1]
    let β1 : RatF (Fin 11) K :=
      K11 c21 * crO1H g7 ![x 2, x 5, x 8, x 9, w_eq, w3, w1, T0] ![1, 1, 1, 1, 1, 1, 1, 1] +
      K11 c22 * crO2H g7 ![x 2, x 5, x 8, x 9, w_eq, w3, w1, T0] ![1, 1, 1, 1, 1, 1, 1, 1]
    let L1 : RatF (Fin 11) K := (K11 g0.2.2.2 * x 2 - K11 g0.2.1) - w_eq * (K11 g0.1 - K11 g0.2.2.1 * x 2)
    let L2 : RatF (Fin 11) K := (K11 g0.2.2.2 * x 2 - K11 g0.2.1) - w3 * (K11 g0.1 - K11 g0.2.2.1 * x 2)
    have hlin_up1 : α1 * (L1 * (w3 - w1)) + β1 * (L2 * (w_eq - w1)) = 0 := by
      rw [← hup1_eq0]
      let O1a := crO1H g7 ![x 2, x 5, x 8, x 9, w_eq, w3, w1, 1] ![1, 1, 1, 1, 1, 1, 1, 0]
      let O2a := crO2H g7 ![x 2, x 5, x 8, x 9, w_eq, w3, w1, 1] ![1, 1, 1, 1, 1, 1, 1, 0]
      let O1b := crO1H g7 ![x 2, x 5, x 8, x 9, w_eq, w3, w1, 0] ![1, 1, 1, 1, 1, 1, 1, 1]
      let O2b := crO2H g7 ![x 2, x 5, x 8, x 9, w_eq, w3, w1, 0] ![1, 1, 1, 1, 1, 1, 1, 1]
      have hO1 : crO1H g7 ![x 2, x 5, x 8, x 9, w_eq, w3, w1, T0] ![1, 1, 1, 1, 1, 1, 1, 1] = O1b + T0 * O1a := by
        simp only [O1b, O1a, crO1H, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          mul_one, one_mul, mul_zero, add_zero, zero_add]
        clear_value w_eq w3 w1 T0 K11 x; ring
      have hO2 : crO2H g7 ![x 2, x 5, x 8, x 9, w_eq, w3, w1, T0] ![1, 1, 1, 1, 1, 1, 1, 1] = O2b + T0 * O2a := by
        simp only [O2b, O2a, crO2H, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          mul_one, one_mul, mul_zero, add_zero, zero_add]
        clear_value w_eq w3 w1 T0 K11 x; ring
      simp only [α1, β1, hO1, hO2, B1r, A1r, crPencilH, crE1H, crE2H,
        Matrix.cons_val_zero, Matrix.cons_val, mul_one, one_mul]
      simp only [O1a, O2a, O1b, O2b, L1, L2, K11, x]
      ring
    -- Differentiate `hlin_up1` wrt `X 10`: ONLY `w1` moves!
    have hd10_x : ∀ i : Fin 11, i ≠ 10 → pderivFrac 10 (x i) = 0 := fun i hi ↦ by
      dsimp only [x]; rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hi, toRat_zero]
    have hd10_K11 : ∀ c : K, pderivFrac 10 (K11 c) = 0 := fun c ↦ pderivFrac_C 10 c
    have hα1_d10 : pderivFrac 10 α1 = 0 := by
      simp only [α1, crO1H, crO2H, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        pderivFrac_add, pderivFrac_sub, pderivFrac_mul, hd10_K11, pderivFrac_C, pderivFrac_one, hT0_d10,
        hd10_x 5 (by decide), hd10_x 8 (by decide), hd10_x 9 (by decide),
        zero_mul, mul_zero, add_zero, sub_self]
    have hβ1_d10 : pderivFrac 10 β1 = 0 := by
      simp only [β1, crO1H, crO2H, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        pderivFrac_add, pderivFrac_sub, pderivFrac_mul, hd10_K11, pderivFrac_C, pderivFrac_one, hT0_d10,
        hd10_x 5 (by decide), hd10_x 8 (by decide), hd10_x 9 (by decide),
        zero_mul, mul_zero, add_zero, sub_self]
    have hL1_d10 : pderivFrac 10 L1 = 0 := by
      simp only [L1, pderivFrac_sub, pderivFrac_mul, hd10_K11, hweq_d10, hd10_x 2 (by decide),
        zero_mul, mul_zero]; ring
    have hL2_d10 : pderivFrac 10 L2 = 0 := by
      simp only [L2, pderivFrac_sub, pderivFrac_mul, hd10_K11, hw3_d10, hd10_x 2 (by decide),
        zero_mul, mul_zero]; ring
    have hlin_d10 : -(α1 * L1 + β1 * L2) * pderivFrac 10 w1 = 0 := by
      have h := congrArg (pderivFrac 10) hlin_up1
      simp only [pderivFrac_add, pderivFrac_mul, pderivFrac_sub, pderivFrac_zero,
        hα1_d10, hβ1_d10, hL1_d10, hL2_d10, hweq_d10, hw3_d10] at h
      linear_combination h
    have hsum_L : α1 * L1 + β1 * L2 = 0 :=
      neg_eq_zero.mp ((mul_eq_zero.mp hlin_d10).resolve_right hw1_d10_ne)
    -- Eliminate `w1`: `(α1 * L1) * (w3 - w_eq) = 0`!
    have hαL1 : α1 * L1 * (w3 - w_eq) = 0 := by
      linear_combination hlin_up1 - (w_eq - w1) * hsum_L
    have htoC11 : ∀ c : K, toRat (C c : MvPolynomial (Fin 11) K) = K11 c := fun _ ↦ rfl
    have hL1_ne : L1 ≠ 0 := by
      intro h0
      -- `L1 = 0` means `(d0 x2 - b0)(a7 - c7 x1) = (d7 x1 - b7)(a0 - c0 x2)` identically in `(x1, x2)`!
      have hpol : (C g0.2.2.2 * X 2 - C g0.2.1) * (C g7.1 - C g7.2.2.1 * X 1) -
          (C g7.2.2.2 * X 1 - C g7.2.1) * (C g0.1 - C g0.2.2.1 * X 2) = (0 : MvPolynomial (Fin 11) K) :=
        toRat_injective (by
          have h1 := congrArg (· * (K11 g7.1 - K11 g7.2.2.1 * x 1)) h0
          simp only [L1, w_eq, zero_mul, sub_mul] at h1
          rw [mul_right_comm _ (K11 g0.1 - K11 g0.2.2.1 * x 2), div_mul_cancel₀ _ hden7_ne'] at h1
          simp only [toRat_sub, toRat_mul, toRat_zero, htoC11]
          change (K11 g0.2.2.2 * x 2 - K11 g0.2.1) * (K11 g7.1 - K11 g7.2.2.1 * x 1) -
            (K11 g7.2.2.2 * x 1 - K11 g7.2.1) * (K11 g0.1 - K11 g0.2.2.1 * x 2) = 0
          linear_combination h1)
      -- Plug `x2 := x1`: gives `Q1 = 0`!
      have hQ1' : Q1 = 0 := by
        have h1 := congrArg (aeval (fun i : Fin 11 ↦ if i = 2 then (X 1 : MvPolynomial (Fin 11) K) else X i)) hpol
        simp only [map_sub, map_mul, aeval_C, MvPolynomial.algebraMap_eq, aeval_X, map_zero, ↓reduceIte,
          show (1 : Fin 11) ≠ 2 by decide] at h1
        exact h1
      exact hQ0 hQ1'
    have hα1_0 : α1 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hαL1).resolve_right (sub_ne_zero.mpr hw3_ne_weq))).resolve_right hL1_ne
    have hL2_ne : L2 ≠ 0 := by
      -- If `L2 = 0`, then `w3 = (d0 x2 - b0)/(a0 - c0 x2)` is independent of `X 9` (`x₂₄`)!
      intro h0
      have hL2_d9 : pderivFrac 9 L2 = 0 := by rw [h0, pderivFrac_zero]
      have hd9_x : ∀ i : Fin 11, i ≠ 9 → pderivFrac 9 (x i) = 0 := fun i hi ↦ by
        dsimp only [x]; rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hi, toRat_zero]
      have hd9_x9 : pderivFrac 9 (x 9) = 1 := by
        dsimp only [x]; rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]
      have hd9_K11 : ∀ c : K, pderivFrac 9 (K11 c) = 0 := fun c ↦ pderivFrac_C 9 c
      have hd9_L2 : pderivFrac 9 L2 = -pderivFrac 9 w3 * (K11 g0.1 - K11 g0.2.2.1 * x 2) := by
        simp only [L2, pderivFrac_sub, pderivFrac_mul, hd9_K11, hd9_x 2 (by decide),
          zero_mul, mul_zero, zero_sub, sub_zero]; ring
      rw [hd9_L2] at hL2_d9
      have hden0_x2 : K11 g0.1 - K11 g0.2.2.1 * x 2 ≠ 0 := by
        intro hz
        have h' : C g0.1 - C g0.2.2.1 * X (2 : Fin 11) = (0 : MvPolynomial (Fin 11) K) :=
          toRat_injective (by simpa only [x, toRat_sub, toRat_mul, toRat_zero, htoC11] using hz)
        have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) h'
        have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (1 : K))) h'
        simp at e0 e1; exact hg0 (by simp [gdet, e0, show g0.2.2.1 = 0 by linear_combination e0 - e1])
      have hw3_d9 : pderivFrac 9 w3 = 0 := neg_eq_zero.mp ((mul_eq_zero.mp hL2_d9).resolve_right hden0_x2)
      -- Compute Wronskian of `lo1` wrt `X 9` (exact mirror of `hw1_d10_ne`)!
      have hW : φ (lowerA (evalP P) 1) * pderivFrac 9 (φ (lowerB (evalP P) 1)) -
          φ (lowerB (evalP P) 1) * pderivFrac 9 (φ (lowerA (evalP P) 1)) = 0 := by
        simp only [w3, pderivFrac_div, pderivFrac_neg, div_eq_zero_iff] at hw3_d9
        linear_combination -(hw3_d9.resolve_right (pow_ne_zero 2 hA1_ne))
      have hW_fac : φ (lowerA (evalP P) 1) * pderivFrac 9 (φ (lowerB (evalP P) 1)) -
          φ (lowerB (evalP P) 1) * pderivFrac 9 (φ (lowerA (evalP P) 1)) =
        K11 (c11 * c22 - c12 * c21) * (-K11 (gdet g7)) *
        (x 1 - x 2) * (x 1 - x 4) * (x 2 - x 4) *
        ((K11 g0.2.2.2 * x 0 - K11 g0.2.1) - x 5 * (K11 g0.1 - K11 g0.2.2.1 * x 0)) *
        ((K11 g0.2.2.2 * x 0 - K11 g0.2.1) - x 7 * (K11 g0.1 - K11 g0.2.2.1 * x 0)) *
        (x 5 - x 7) := by
        let e1 := ((K11 g0.2.2.2 * x 0 - K11 g0.2.1) - x 5 * (K11 g0.1 - K11 g0.2.2.1 * x 0)) * (x 7 - x 9)
        let e2 := ((K11 g0.2.2.2 * x 0 - K11 g0.2.1) - x 7 * (K11 g0.1 - K11 g0.2.2.1 * x 0)) * (x 5 - x 9)
        let o1a := (x 1 - x 2) * (x 4 * K11 g7.2.2.1 - K11 g7.1)
        let o2a := (x 1 - x 4) * (x 2 * K11 g7.2.2.1 - K11 g7.1)
        let o1b := (x 1 - x 2) * (x 4 * K11 g7.2.2.2 - K11 g7.2.1)
        let o2b := (x 1 - x 4) * (x 2 * K11 g7.2.2.2 - K11 g7.2.1)
        have hA1_eq : φ (lowerA (evalP P) 1) =
            (K11 c11 * e1 + K11 c21 * e2) * o1a + (K11 c12 * e1 + K11 c22 * e2) * o2a := by
          rw [aeval_lowerA_crPencil]
          simp only [crPencilH, crE1H, crE2H, crO1H, crO2H,
            show (0 : Fin 8).val < 7 by decide, show (1 : Fin 8).val < 7 by decide,
            show (2 : Fin 8).val < 7 by decide, show (3 : Fin 8).val < 7 by decide,
            show (4 : Fin 8).val < 7 by decide, show (5 : Fin 8).val < 7 by decide,
            show (6 : Fin 8).val < 7 by decide, show ¬((7 : Fin 8).val < 7) by decide,
            ↓reduceIte, faceMap_eval.2.1.1, faceMap_eval.2.1.2.1, faceMap_eval.2.1.2.2.1,
            faceMap_eval.2.1.2.2.2.1, faceMap_eval.2.1.2.2.2.2.1, faceMap_eval.2.1.2.2.2.2.2.1,
            faceMap_eval.2.1.2.2.2.2.2.2, zR,
            show (0 : Fin 11) ≠ 3 by decide, show (1 : Fin 11) ≠ 3 by decide,
            show (2 : Fin 11) ≠ 3 by decide, show (4 : Fin 11) ≠ 3 by decide,
            show (5 : Fin 11) ≠ 3 by decide, show (7 : Fin 11) ≠ 3 by decide,
            show (9 : Fin 11) ≠ 3 by decide,
            mul_one, one_mul, mul_zero, add_zero]
          simp only [e1, e2, o1a, o2a, K11, x]; ring
        have hB1_eq : φ (lowerB (evalP P) 1) =
            (K11 c11 * e1 + K11 c21 * e2) * o1b + (K11 c12 * e1 + K11 c22 * e2) * o2b := by
          rw [aeval_lowerB_crPencil]
          simp only [crPencilH, crE1H, crE2H, crO1H, crO2H,
            show (0 : Fin 8).val < 7 by decide, show (1 : Fin 8).val < 7 by decide,
            show (2 : Fin 8).val < 7 by decide, show (3 : Fin 8).val < 7 by decide,
            show (4 : Fin 8).val < 7 by decide, show (5 : Fin 8).val < 7 by decide,
            show (6 : Fin 8).val < 7 by decide, show ¬((7 : Fin 8).val < 7) by decide,
            ↓reduceIte, faceMap_eval.2.1.1, faceMap_eval.2.1.2.1, faceMap_eval.2.1.2.2.1,
            faceMap_eval.2.1.2.2.2.1, faceMap_eval.2.1.2.2.2.2.1, faceMap_eval.2.1.2.2.2.2.2.1,
            faceMap_eval.2.1.2.2.2.2.2.2, zR,
            show (0 : Fin 11) ≠ 3 by decide, show (1 : Fin 11) ≠ 3 by decide,
            show (2 : Fin 11) ≠ 3 by decide, show (4 : Fin 11) ≠ 3 by decide,
            show (5 : Fin 11) ≠ 3 by decide, show (7 : Fin 11) ≠ 3 by decide,
            show (9 : Fin 11) ≠ 3 by decide,
            mul_one, one_mul, mul_zero, zero_add]
          simp only [e1, e2, o1b, o2b, K11, x]; ring
        have hd_o1a : pderivFrac 9 o1a = 0 := by
          simp only [o1a, pderivFrac_mul, pderivFrac_sub, hd9_K11,
            hd9_x 1 (by decide), hd9_x 2 (by decide), hd9_x 4 (by decide),
            zero_mul, mul_zero, sub_self, add_zero]
        have hd_o2a : pderivFrac 9 o2a = 0 := by
          simp only [o2a, pderivFrac_mul, pderivFrac_sub, hd9_K11,
            hd9_x 1 (by decide), hd9_x 2 (by decide), hd9_x 4 (by decide),
            zero_mul, mul_zero, sub_self, add_zero]
        have hd_o1b : pderivFrac 9 o1b = 0 := by
          simp only [o1b, pderivFrac_mul, pderivFrac_sub, hd9_K11,
            hd9_x 1 (by decide), hd9_x 2 (by decide), hd9_x 4 (by decide),
            zero_mul, mul_zero, sub_self, add_zero]
        have hd_o2b : pderivFrac 9 o2b = 0 := by
          simp only [o2b, pderivFrac_mul, pderivFrac_sub, hd9_K11,
            hd9_x 1 (by decide), hd9_x 2 (by decide), hd9_x 4 (by decide),
            zero_mul, mul_zero, sub_self, add_zero]
        have hstep1 : φ (lowerA (evalP P) 1) * pderivFrac 9 (φ (lowerB (evalP P) 1)) -
            φ (lowerB (evalP P) 1) * pderivFrac 9 (φ (lowerA (evalP P) 1)) =
            K11 (c11 * c22 - c12 * c21) * (o1a * o2b - o2a * o1b) *
              (e1 * pderivFrac 9 e2 - e2 * pderivFrac 9 e1) := by
          rw [hA1_eq, hB1_eq]
          simp only [pderivFrac_add, pderivFrac_mul, hd9_K11, hd_o1a, hd_o2a, hd_o1b, hd_o2b,
            map_sub, map_mul, zero_mul, mul_zero, add_zero, zero_add]
          generalize pderivFrac 9 e1 = de1
          generalize pderivFrac 9 e2 = de2
          generalize e1 = E1; generalize e2 = E2
          generalize o1a = O1a; generalize o2a = O2a; generalize o1b = O1b; generalize o2b = O2b
          ring
        have ho_det : o1a * o2b - o2a * o1b = -K11 (gdet g7) * (x 1 - x 2) * (x 1 - x 4) * (x 2 - x 4) := by
          simp only [o1a, o2a, o1b, o2b, gdet, K11, map_sub, map_mul]; ring
        have he_det : e1 * pderivFrac 9 e2 - e2 * pderivFrac 9 e1 =
            ((K11 g0.2.2.2 * x 0 - K11 g0.2.1) - x 5 * (K11 g0.1 - K11 g0.2.2.1 * x 0)) *
            ((K11 g0.2.2.2 * x 0 - K11 g0.2.1) - x 7 * (K11 g0.1 - K11 g0.2.2.1 * x 0)) * (x 5 - x 7) := by
          have hd_e1 : pderivFrac 9 e1 = -((K11 g0.2.2.2 * x 0 - K11 g0.2.1) - x 5 * (K11 g0.1 - K11 g0.2.2.1 * x 0)) := by
            simp only [e1, pderivFrac_mul, pderivFrac_sub, hd9_K11,
              hd9_x 0 (by decide), hd9_x 5 (by decide), hd9_x 7 (by decide), hd9_x9,
              zero_mul, mul_zero, sub_self, add_zero, zero_add, zero_sub]; ring
          have hd_e2 : pderivFrac 9 e2 = -((K11 g0.2.2.2 * x 0 - K11 g0.2.1) - x 7 * (K11 g0.1 - K11 g0.2.2.1 * x 0)) := by
            simp only [e2, pderivFrac_mul, pderivFrac_sub, hd9_K11,
              hd9_x 0 (by decide), hd9_x 5 (by decide), hd9_x 7 (by decide), hd9_x9,
              zero_mul, mul_zero, sub_self, add_zero, zero_add, zero_sub]; ring
          rw [hd_e1, hd_e2]; simp only [e1, e2]; ring
        rw [hstep1, ho_det, he_det]; simp only [mul_assoc]
      rw [hW_fac] at hW
      have hdiff_ne : ∀ a b : Fin 11, a ≠ b → x a - x b ≠ 0 := fun a b hab h ↦ by
        have h' : (X a - X b : MvPolynomial (Fin 11) K) = 0 :=
          toRat_injective (by simpa only [x, toRat_sub, toRat_zero] using h)
        have := congrArg (MvPolynomial.eval (fun i : Fin 11 ↦ if i = a then (1 : K) else 0)) h'
        simp [hab.symm] at this
      have hlin_ne : ∀ b : Fin 11, (0 : Fin 11) ≠ b →
          (K11 g0.2.2.2 * x 0 - K11 g0.2.1) - x b * (K11 g0.1 - K11 g0.2.2.1 * x 0) ≠ 0 := fun b hb h ↦ by
        have h' : (C g0.2.2.2 * X 0 - C g0.2.1) - X b * (C g0.1 - C g0.2.2.1 * X 0) = (0 : MvPolynomial (Fin 11) K) :=
          toRat_injective (by simpa only [x, toRat_sub, toRat_mul, toRat_zero, htoC11] using h)
        have e00 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) h'
        have e01 := congrArg (MvPolynomial.eval (fun i : Fin 11 ↦ if i = b then (1 : K) else 0)) h'
        simp [hb] at e00 e01
        exact hg0 (by simp only [gdet]; linear_combination -g0.2.2.2 * (e01 + e00) - g0.2.2.1 * e00)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero ((map_ne_zero (algebraMap K (RatF (Fin 11) K))).mpr hdet)
          (neg_ne_zero.mpr ((map_ne_zero (algebraMap K (RatF (Fin 11) K))).mpr hg7)))
        (hdiff_ne 1 2 (by decide))) (hdiff_ne 1 4 (by decide))) (hdiff_ne 2 4 (by decide)))
        (hlin_ne 5 (by decide))) (hlin_ne 7 (by decide))) (hdiff_ne 5 7 (by decide)) hW
    have hβ1_0 : β1 = 0 := by
      rw [hα1_0, zero_mul, zero_add] at hsum_L
      exact (mul_eq_zero.mp hsum_L).resolve_right hL2_ne
    -- From `α1 = 0` and `β1 = 0` and `det c ≠ 0`, BOTH `o1(up1) = 0` and `o2(up1) = 0`!
    let O1u := crO1H g7 ![x 2, x 5, x 8, x 9, w_eq, w3, w1, T0] ![1, 1, 1, 1, 1, 1, 1, 1]
    let O2u := crO2H g7 ![x 2, x 5, x 8, x 9, w_eq, w3, w1, T0] ![1, 1, 1, 1, 1, 1, 1, 1]
    have hO1u : O1u = 0 := by
      have h : K11 (c11 * c22 - c12 * c21) * O1u = 0 := by
        simp only [K11, map_sub, map_mul]
        linear_combination K11 c22 * hα1_0 - K11 c12 * hβ1_0
      exact (mul_eq_zero.mp h).resolve_left ((map_ne_zero (algebraMap K (RatF (Fin 11) K))).mpr hdet)
    have hO2u : O2u = 0 := by
      have h : K11 (c11 * c22 - c12 * c21) * O2u = 0 := by
        simp only [K11, map_sub, map_mul]
        linear_combination -K11 c21 * hα1_0 + K11 c11 * hβ1_0
      exact (mul_eq_zero.mp h).resolve_left ((map_ne_zero (algebraMap K (RatF (Fin 11) K))).mpr hdet)
    -- Now `O1u = (x 5 - x 8) * (x 9 * (c7 T0 + d7) - (a7 T0 + b7)) = 0`
    -- and `O2u = (x 5 - x 9) * (x 8 * (c7 T0 + d7) - (a7 T0 + b7)) = 0`!
    have hdiff_ne : ∀ a b : Fin 11, a ≠ b → x a - x b ≠ 0 := fun a b hab h ↦ by
      have h' : (X a - X b : MvPolynomial (Fin 11) K) = 0 :=
        toRat_injective (by simpa only [x, toRat_sub, toRat_zero] using h)
      have := congrArg (MvPolynomial.eval (fun i : Fin 11 ↦ if i = a then (1 : K) else 0)) h'
      simp [hab.symm] at this
    have h9 : x 9 * (K11 g7.2.2.1 * T0 + K11 g7.2.2.2) - (K11 g7.1 * T0 + K11 g7.2.1) = 0 := by
      have : (x 5 - x 8) * (x 9 * (K11 g7.2.2.1 * T0 + K11 g7.2.2.2) - (K11 g7.1 * T0 + K11 g7.2.1)) = 0 := by
        simpa only [O1u, crO1H, K11, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          mul_one, one_mul] using hO1u
      exact (mul_eq_zero.mp this).resolve_left (hdiff_ne 5 8 (by decide))
    have h8 : x 8 * (K11 g7.2.2.1 * T0 + K11 g7.2.2.2) - (K11 g7.1 * T0 + K11 g7.2.1) = 0 := by
      have : (x 5 - x 9) * (x 8 * (K11 g7.2.2.1 * T0 + K11 g7.2.2.2) - (K11 g7.1 * T0 + K11 g7.2.1)) = 0 := by
        simpa only [O2u, crO2H, K11, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          mul_one, one_mul] using hO2u
      exact (mul_eq_zero.mp this).resolve_left (hdiff_ne 5 9 (by decide))
    have hctd : K11 g7.2.2.1 * T0 + K11 g7.2.2.2 = 0 := by
      have hsub : (x 9 - x 8) * (K11 g7.2.2.1 * T0 + K11 g7.2.2.2) = 0 := by linear_combination h9 - h8
      exact (mul_eq_zero.mp hsub).resolve_left (hdiff_ne 9 8 (by decide))
    have hatb : K11 g7.1 * T0 + K11 g7.2.1 = 0 := by linear_combination -h9 + x 9 * hctd
    have hdet0 : K11 (gdet g7) = 0 := by
      simp only [gdet, K11, map_sub, map_mul]
      linear_combination K11 g7.1 * hctd - K11 g7.2.2.1 * hatb
    exact hg7 (by
      have := (algebraMap K (RatF (Fin 11) K)).injective
      exact this (by simpa only [K11, map_zero] using hdet0))


end

end IntegrableSystems.CubeType.O2Direct
