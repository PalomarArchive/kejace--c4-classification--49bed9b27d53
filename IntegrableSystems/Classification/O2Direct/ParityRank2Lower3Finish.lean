module

public import IntegrableSystems.Classification.O2Direct.ParityRank2Lower3
public import IntegrableSystems.Classification.O2Direct.ParityRank2Pivot2
public import IntegrableSystems.Classification.O2Direct.ParityRank2Sep
public import IntegrableSystems.Classification.O2Direct.IrrClassHelpers
public import IntegrableSystems.Classification.CubeTypeConjEBlowup

/-!
# O2-PAR2 Case 0 (`r₁ = 3`) Finish: Prop 6.3, Universal Slot-0 Pole Lemma, Thm 6.4

Completes the direct, zero-Singular, zero-ODE classification of all irreducible, full-support,
multi-affine generically agreeing parity-rank-2 rules `P` with `d.IsLowerRank3`:

1. **Section 1**: `evenDeriv` chain rules on `mobRat11`, nonvanishing of linear Möbius
   denominators at `X i` and `solCoord P 15`, and upper-cube evaluation of `(B1)`, `(B2)`, `(B3)`
   via `eq_C_mul_of_div_eq_odd`.
2. **Section 2 (Prop 6.3, `match_alt_even_odd`)**: applying `evenDeriv v (d.psiCube (4 + u)) = 0`
   for the explicit kernel vectors `e₃`, `e_A2`, `e₃'` eliminates every pair except:
   - `(A1, B1)` with `h` affine (so `Ψ = m(γ₇(X₇) + lam₇ (X₁ - X₂ + X₃))`), and
   - `(A3, B3)` with `h(t) = κ t^{±1}` (so `Ψ = m(γ₇(X₇) X₁ X₃ / X₂)`).
3. **Section 3 (Universal Slot-0 Pole Lemma, `not_ga_of_slot0_pole`)**: specializing
   `crossPoly (evalP P) 0 1 = 0` at a slot-0 root `t₀` of `d.B` forces `T₀ = T₁` with `y₀`
   independent of `X₅..X₁₀`, hence `pderivFrac 8 T₁ = 0`, hence `W₂(C_p, D)(up₁(y₀, T₁)) = 0`.
4. **Section 4 (Thm 6.4 & `irrClass_of_isLowerRank3`)**: reduces `(A1, B1)` to
   `P.totalDegree ≤ 1` (`irrClass_of_totalDegree_le_one`) and `(A3, B3)` to complementary
   binomials (`irrClass_of_complementary_binomial`), proving `irrClass_of_isLowerRank3`!
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial Matrix
open ParityPencil CornerReversal O2ListLevelTwist O2Thm5Statement O2MainConditional ConjE HomRedFactor

noncomputable section

variable {K : Type*} [Field K]

/-! ## 1. `evenDeriv` on `mobRat11` and upper-cube evaluation of `(B1)`, `(B2)`, `(B3)` -/

theorem evenDeriv_mobRat11 (v : Fin 7 → RatF (Fin 11) K) (m : K × K × K × K) (f : RatF (Fin 11) K) :
    evenDeriv v (mobRat11 m f) =
      algebraMap K (RatF (Fin 11) K) (gdet m) * evenDeriv v f /
        (algebraMap K (RatF (Fin 11) K) m.2.2.1 * f + algebraMap K (RatF (Fin 11) K) m.2.2.2) ^ 2 := by
  simp only [mobRat11, evenDeriv_div, evenDeriv_add, evenDeriv_mul, evenDeriv_C, gdet,
    map_sub, map_mul, zero_mul, zero_add, add_zero]
  ring

theorem evenDeriv_eq_zero_of_mobRat11 {v : Fin 7 → RatF (Fin 11) K} {m : K × K × K × K}
    {f : RatF (Fin 11) K} (hm : gdet m ≠ 0)
    (hden : algebraMap K (RatF (Fin 11) K) m.2.2.1 * f + algebraMap K (RatF (Fin 11) K) m.2.2.2 ≠ 0)
    (h0 : evenDeriv v (mobRat11 m f) = 0) : evenDeriv v f = 0 := by
  rw [evenDeriv_mobRat11, div_eq_zero_iff] at h0
  have hnum := h0.resolve_right (pow_ne_zero 2 hden)
  exact (mul_eq_zero.mp hnum).resolve_left (by simp [hm])

theorem mobDen11_X_ne_zero {h : K × K × K × K} (hh : gdet h ≠ 0) (i : Fin 11) :
    algebraMap K (RatF (Fin 11) K) h.2.2.1 * toRat (X i) +
      algebraMap K (RatF (Fin 11) K) h.2.2.2 ≠ 0 := by
  intro h0
  have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 11) K) = algebraMap K (RatF (Fin 11) K) c := fun _ ↦ rfl
  have hpol : C h.2.2.1 * X i + C h.2.2.2 = (0 : MvPolynomial (Fin 11) K) :=
    toRat_injective (by simpa only [toRat_add, toRat_mul, toRat_zero, htoC] using h0)
  have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) hpol
  have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (1 : K))) hpol
  simp at e0 e1
  exact hh (by simp [gdet, e0, show h.2.2.1 = 0 by linear_combination e1 - e0])

theorem mobNum11_X_ne_zero {h : K × K × K × K} (hh : gdet h ≠ 0) (i : Fin 11) :
    algebraMap K (RatF (Fin 11) K) h.1 * toRat (X i) +
      algebraMap K (RatF (Fin 11) K) h.2.1 ≠ 0 := by
  intro h0
  have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 11) K) = algebraMap K (RatF (Fin 11) K) c := fun _ ↦ rfl
  have hpol : C h.1 * X i + C h.2.1 = (0 : MvPolynomial (Fin 11) K) :=
    toRat_injective (by simpa only [toRat_add, toRat_mul, toRat_zero, htoC] using h0)
  have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) hpol
  have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (1 : K))) hpol
  simp at e0 e1
  exact hh (by simp [gdet, e0, show h.1 = 0 by linear_combination e1 - e0])

theorem mobDen11_solCoord15_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {γ : K × K × K × K} (hγ : gdet γ ≠ 0) :
    algebraMap K (RatF (Fin 11) K) γ.2.2.1 * solCoord P 15 +
      algebraMap K (RatF (Fin 11) K) γ.2.2.2 ≠ 0 := by
  intro h0
  by_cases hc : γ.2.2.1 = 0
  · have hd : γ.2.2.2 ≠ 0 := fun hd ↦ hγ (by simp [gdet, hc, hd])
    rw [hc, map_zero, zero_mul, zero_add] at h0
    exact (by simp [hd] : algebraMap K (RatF (Fin 11) K) γ.2.2.2 ≠ 0) h0
  · apply solCoord_ne_const hirr hMA hvars hGA 15 (-γ.2.2.2 / γ.2.2.1)
    apply mul_left_cancel₀ (by simp [hc] : algebraMap K (RatF (Fin 11) K) γ.2.2.1 ≠ 0)
    rw [map_div₀, map_neg, mul_div_cancel₀ _ (by simp [hc])]
    linear_combination h0

theorem mobNum11_solCoord15_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {γ : K × K × K × K} (hγ : gdet γ ≠ 0) :
    algebraMap K (RatF (Fin 11) K) γ.1 * solCoord P 15 +
      algebraMap K (RatF (Fin 11) K) γ.2.1 ≠ 0 := by
  intro h0
  by_cases ha : γ.1 = 0
  · have hb : γ.2.1 ≠ 0 := fun hb ↦ hγ (by simp [gdet, ha, hb])
    rw [ha, map_zero, zero_mul, zero_add] at h0
    exact (by simp [hb] : algebraMap K (RatF (Fin 11) K) γ.2.1 ≠ 0) h0
  · apply solCoord_ne_const hirr hMA hvars hGA 15 (-γ.2.1 / γ.1)
    apply mul_left_cancel₀ (by simp [ha] : algebraMap K (RatF (Fin 11) K) γ.1 ≠ 0)
    rw [map_div₀, map_neg, mul_div_cancel₀ _ (by simp [ha])]
    linear_combination h0

theorem mobDen8_num_ne_zero {h : K × K × K × K} (hh : gdet h ≠ 0) (s : Fin 8) :
    algebraMap K (RatF (Fin 8) K) h.1 * toRat (X s) +
      algebraMap K (RatF (Fin 8) K) h.2.1 ≠ 0 := by
  intro h0
  have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
  have hpol : C h.1 * X s + C h.2.1 = (0 : MvPolynomial (Fin 8) K) :=
    toRat_injective (by simpa only [toRat_add, toRat_mul, toRat_zero, htoC] using h0)
  have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hpol
  have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (1 : K))) hpol
  simp at e0 e1
  exact hh (by simp [gdet, e0, show h.1 = 0 by linear_combination e1 - e0])

/-- Helper: `PolyMA` and `vars ⊆ oddSlots` for products of disjoint univariate linear factors in `oddSlots`. -/
private theorem polyMA_lin_X (a b : K) (s : Fin 8) : PolyMA (C a * X s + C b : MvPolynomial (Fin 8) K) := by
  intro v
  refine (degreeOf_add_le v _ _).trans (max_le ?_ (by simp))
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add, degreeOf_X]
  split_ifs <;> omega

private theorem vars_lin_X (a b : K) (s : Fin 8) :
    (C a * X s + C b : MvPolynomial (Fin 8) K).vars ⊆ {s} := by
  classical
  refine (vars_add_subset _ _).trans (union_subset ?_ (by simp))
  exact (vars_mul _ _).trans (union_subset (by simp) (by simp))

private theorem polyMA_mul_disj {p q : MvPolynomial (Fin 8) K}
    (hp : PolyMA p) (hq : PolyMA q) (hd : Disjoint p.vars q.vars) : PolyMA (p * q) := by
  intro v
  refine (degreeOf_mul_le v p q).trans ?_
  by_cases hvp : v ∈ p.vars
  · have hvq : v ∉ q.vars := Finset.disjoint_left.mp hd hvp
    have hq0 : q.degreeOf v = 0 := not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr hvq)
    have := hp v; omega
  · have hp0 : p.degreeOf v = 0 := not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr hvp)
    have := hq v; omega

/-- Helper: linear combination of two `PolyMA` polynomials is `PolyMA`. -/
private theorem polyMA_linComb {p q : MvPolynomial (Fin 8) K} (c₁ c₂ : K)
    (hp : PolyMA p) (hq : PolyMA q) : PolyMA (C c₁ * p + C c₂ * q) := by
  intro v
  refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add]; exact hp v)
  · exact (degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add]; exact hq v)

private theorem vars_linComb {p q : MvPolynomial (Fin 8) K} {S : Finset (Fin 8)} (c₁ c₂ : K)
    (hp : p.vars ⊆ S) (hq : q.vars ⊆ S) : (C c₁ * p + C c₂ * q).vars ⊆ S := by
  classical
  refine (vars_add_subset _ _).trans (union_subset ?_ ?_)
  · exact (vars_mul _ _).trans (union_subset (by simp) hp)
  · exact (vars_mul _ _).trans (union_subset (by simp) hq)

/-- Helper: given multiaffine odd `N₀, E₀` with `d.Psi = toRat (m₁ N₀ + m₂ E₀) / toRat (m₃ N₀ + m₄ E₀)`,
evaluate `d.psiCube (4 + u)` as `mobRat11 m (aeval (up_u) N₀ / aeval (up_u) E₀)` and deduce
`evenDeriv v (aeval (up_u) N₀ / aeval (up_u) E₀) = 0` for all `v ∈ ker(d.lowerJac)`! -/
theorem evenDeriv_upper_of_odd_pencil [Infinite K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    (m : K × K × K × K) (hm : gdet m ≠ 0)
    (N₀ E₀ : MvPolynomial (Fin 8) K)
    (hN_MA : PolyMA N₀) (hE_MA : PolyMA E₀)
    (hN_vars : N₀.vars ⊆ oddSlots) (hE_vars : E₀.vars ⊆ oddSlots)
    (hC'_ne : C m.2.2.1 * N₀ + C m.2.2.2 * E₀ ≠ 0)
    (hPsi_eq : d.Psi = toRat (C m.1 * N₀ + C m.2.1 * E₀) / toRat (C m.2.2.1 * N₀ + C m.2.2.2 * E₀))
    (u : Fin 4) (hEu_ne : aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) E₀ ≠ 0)
    {v : Fin 7 → RatF (Fin 11) K} (hv : d.lowerJac.mulVec v = 0) :
    evenDeriv v (aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) N₀ /
      aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) E₀) = 0 := by
  obtain ⟨κ, hκ, hC_eq, hD_eq⟩ := eq_C_mul_of_div_eq_odd d hirr hvars hC'_ne
    (polyMA_linComb m.2.2.1 m.2.2.2 hN_MA hE_MA)
    (polyMA_linComb m.1 m.2.1 hN_MA hE_MA)
    (vars_linComb m.2.2.1 m.2.2.2 hN_vars hE_vars)
    (vars_linComb m.1 m.2.1 hN_vars hE_vars) hPsi_eq
  let cu := cubeRestrict P ⟨4 + u.val, by omega⟩
  have hCu_ne : aeval cu (C m.2.2.1 * N₀ + C m.2.2.2 * E₀) ≠ 0 := by
    rw [hC_eq, map_mul, aeval_C]
    exact mul_ne_zero (by simp [hκ]) (d.aeval_C_cubeRestrict_ne_zero hirr hMA hvars hGA ⟨4 + u.val, by omega⟩)
  have hden_ne : algebraMap K (RatF (Fin 11) K) m.2.2.1 * (aeval cu N₀ / aeval cu E₀) +
      algebraMap K (RatF (Fin 11) K) m.2.2.2 ≠ 0 := by
    have h1 : algebraMap K (RatF (Fin 11) K) m.2.2.1 * (aeval cu N₀ / aeval cu E₀) +
        algebraMap K (RatF (Fin 11) K) m.2.2.2 =
        aeval cu (C m.2.2.1 * N₀ + C m.2.2.2 * E₀) / aeval cu E₀ := by
      simp only [map_add, map_mul, aeval_C]
      rw [eq_div_iff hEu_ne, add_mul, mul_assoc, div_mul_cancel₀ _ hEu_ne]
    rw [h1]; exact div_ne_zero hCu_ne hEu_ne
  have hpsi_eq : d.psiCube ⟨4 + u.val, by omega⟩ = mobRat11 m (aeval cu N₀ / aeval cu E₀) := by
    have hκ_ne : algebraMap K (RatF (Fin 11) K) κ ≠ 0 := by simp [hκ]
    have hCD : d.psiCube ⟨4 + u.val, by omega⟩ =
        aeval cu (C m.1 * N₀ + C m.2.1 * E₀) / aeval cu (C m.2.2.1 * N₀ + C m.2.2.2 * E₀) := by
      dsimp only [cu]
      rw [ParityPencilData.psiCube, ← mul_div_mul_left _ _ hκ_ne, ← aeval_C (cubeRestrict P ⟨4 + u.val, by omega⟩) κ,
        ← map_mul, ← map_mul, ← hD_eq, ← hC_eq]
    rw [hCD, mobRat11]
    simp only [map_add, map_mul, aeval_C]
    have h1 : algebraMap K (RatF (Fin 11) K) m.1 * (aeval cu N₀ / aeval cu E₀) +
        algebraMap K (RatF (Fin 11) K) m.2.1 =
        (algebraMap K (RatF (Fin 11) K) m.1 * aeval cu N₀ +
         algebraMap K (RatF (Fin 11) K) m.2.1 * aeval cu E₀) / aeval cu E₀ := by
      rw [eq_div_iff hEu_ne, add_mul, mul_assoc, div_mul_cancel₀ _ hEu_ne]
    have h2 : algebraMap K (RatF (Fin 11) K) m.2.2.1 * (aeval cu N₀ / aeval cu E₀) +
        algebraMap K (RatF (Fin 11) K) m.2.2.2 =
        (algebraMap K (RatF (Fin 11) K) m.2.2.1 * aeval cu N₀ +
         algebraMap K (RatF (Fin 11) K) m.2.2.2 * aeval cu E₀) / aeval cu E₀ := by
      rw [eq_div_iff hEu_ne, add_mul, mul_assoc, div_mul_cancel₀ _ hEu_ne]
    rw [h1, h2, div_div_div_cancel_right₀ hEu_ne]
  have h0 := evenDeriv_psiCube_upper_eq_zero d hirr hMA hvars hGA hv u
  rw [hpsi_eq] at h0
  exact evenDeriv_eq_zero_of_mobRat11 hm hden_ne h0

/-- Upper-cube coordinates of `cubeRestrict P (4 + u)` on odd slots `1, 2, 3, 7`. -/
private theorem cubeRestrict_upper_odd (P : MvPolynomial (Fin 8) K) :
    (cubeRestrict P 4 1 = toRat (X 5) ∧ cubeRestrict P 4 2 = toRat (X 6) ∧
     cubeRestrict P 4 3 = toRat (X 7) ∧ cubeRestrict P 4 7 = solCoord P 15) ∧
    (cubeRestrict P 5 1 = toRat (X 5) ∧ cubeRestrict P 5 2 = toRat (X 8) ∧
     cubeRestrict P 5 3 = toRat (X 9) ∧ cubeRestrict P 5 7 = solCoord P 15) ∧
    (cubeRestrict P 6 1 = toRat (X 6) ∧ cubeRestrict P 6 2 = toRat (X 8) ∧
     cubeRestrict P 6 3 = toRat (X 10) ∧ cubeRestrict P 6 7 = solCoord P 15) ∧
    (cubeRestrict P 7 1 = toRat (X 7) ∧ cubeRestrict P 7 2 = toRat (X 9) ∧
     cubeRestrict P 7 3 = toRat (X 10) ∧ cubeRestrict P 7 7 = solCoord P 15) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

private lemma div_prod4_B1 {F : Type*} [Field F] (lg mg l1 m1 l2 m2 l3 m3 lam : F)
    (h7 : mg ≠ 0) (h1 : m1 ≠ 0) (h2 : m2 ≠ 0) (h3 : m3 ≠ 0) :
    (lg * m1 * m2 * m3 + lam * (mg * l1 * m2 * m3 - mg * m1 * l2 * m3 + mg * m1 * m2 * l3)) /
      (mg * m1 * m2 * m3) = lg / mg + lam * (l1 / m1 - l2 / m2 + l3 / m3) := by
  field_simp [h7, h1, h2, h3]

private lemma div_prod4_B2 {F : Type*} [Field F] (lg mg l1 m1 l2 m2 l3 m3 t : F)
    (h7 : mg ≠ 0) (h1 : m1 ≠ 0) (h2 : m2 ≠ 0) (h3 : m3 ≠ 0) :
    (lg * l1 * m2 * m3 - lg * m1 * l2 * m3 + lg * m1 * m2 * l3 + t * (lg * m1 * m2 * m3)) /
      (mg * m1 * m2 * m3) = (lg / mg) * (l1 / m1 - l2 / m2 + l3 / m3 + t) := by
  field_simp [h7, h1, h2, h3]

/-- Clear denominators of `(B1)` into multiaffine odd polynomials `N₀, E₀` and deduce
`evenDeriv v (γ₇(T) + lam₇ (h(x₁) - h(x₂) + h(x₃))) = 0` on all 4 upper cubes! -/
theorem evenDeriv_upper_B1 [Infinite K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    {m h γ₇ : K × K × K × K} (hm : gdet m ≠ 0) (hh : gdet h ≠ 0) (hγ₇ : gdet γ₇ ≠ 0)
    {lam₇ : K} (hlam₇ : lam₇ ≠ 0)
    (hPsi : d.Psi = mobRat8 m (mobRat8 γ₇ (toRat (X 7)) +
      algebraMap K (RatF (Fin 8) K) lam₇ *
        (mobRat8 h (toRat (X 1)) - mobRat8 h (toRat (X 2)) + mobRat8 h (toRat (X 3)))))
    {v : Fin 7 → RatF (Fin 11) K} (hv : d.lowerJac.mulVec v = 0) :
    evenDeriv v (mobRat11 γ₇ (solCoord P 15) + algebraMap K (RatF (Fin 11) K) lam₇ *
      (mobRat11 h (toRat (X 5)) - mobRat11 h (toRat (X 6)) + mobRat11 h (toRat (X 7)))) = 0 ∧
    evenDeriv v (mobRat11 γ₇ (solCoord P 15) + algebraMap K (RatF (Fin 11) K) lam₇ *
      (mobRat11 h (toRat (X 5)) - mobRat11 h (toRat (X 8)) + mobRat11 h (toRat (X 9)))) = 0 ∧
    evenDeriv v (mobRat11 γ₇ (solCoord P 15) + algebraMap K (RatF (Fin 11) K) lam₇ *
      (mobRat11 h (toRat (X 6)) - mobRat11 h (toRat (X 8)) + mobRat11 h (toRat (X 10)))) = 0 := by
  let Lh : Fin 8 → MvPolynomial (Fin 8) K := fun s ↦ C h.1 * X s + C h.2.1
  let Mh : Fin 8 → MvPolynomial (Fin 8) K := fun s ↦ C h.2.2.1 * X s + C h.2.2.2
  let Lg : MvPolynomial (Fin 8) K := C γ₇.1 * X 7 + C γ₇.2.1
  let Mg : MvPolynomial (Fin 8) K := C γ₇.2.2.1 * X 7 + C γ₇.2.2.2
  let E₀ : MvPolynomial (Fin 8) K := Mg * Mh 1 * Mh 2 * Mh 3
  let N₀ : MvPolynomial (Fin 8) K :=
    Lg * Mh 1 * Mh 2 * Mh 3 +
    C lam₇ * (Mg * Lh 1 * Mh 2 * Mh 3 - Mg * Mh 1 * Lh 2 * Mh 3 + Mg * Mh 1 * Mh 2 * Lh 3)
  have hMA_prod4 : ∀ (p7 p1 p2 p3 : MvPolynomial (Fin 8) K),
      PolyMA p7 → p7.vars ⊆ {7} → PolyMA p1 → p1.vars ⊆ {1} →
      PolyMA p2 → p2.vars ⊆ {2} → PolyMA p3 → p3.vars ⊆ {3} →
      PolyMA (p7 * p1 * p2 * p3) ∧ (p7 * p1 * p2 * p3).vars ⊆ oddSlots := by
    intro p7 p1 p2 p3 h7 v7 h1 v1 h2 v2 h3 v3
    have h71v : (p7 * p1).vars ⊆ {7, 1} := by
      classical exact (vars_mul _ _).trans (union_subset (v7.trans (by decide)) (v1.trans (by decide)))
    have h712v : (p7 * p1 * p2).vars ⊆ {7, 1, 2} := by
      classical exact (vars_mul _ _).trans (union_subset (h71v.trans (by decide)) (v2.trans (by decide)))
    refine ⟨polyMA_mul_disj (polyMA_mul_disj (polyMA_mul_disj h7 h1
      (Disjoint.mono v7 v1 (by decide))) h2 (Disjoint.mono h71v v2 (by decide))) h3
      (Disjoint.mono h712v v3 (by decide)), ?_⟩
    classical exact (vars_mul _ _).trans (union_subset (h712v.trans (by decide)) (v3.trans (by decide)))
  have hE_p := hMA_prod4 Mg (Mh 1) (Mh 2) (Mh 3) (polyMA_lin_X _ _ 7) (vars_lin_X _ _ 7)
    (polyMA_lin_X _ _ 1) (vars_lin_X _ _ 1) (polyMA_lin_X _ _ 2) (vars_lin_X _ _ 2)
    (polyMA_lin_X _ _ 3) (vars_lin_X _ _ 3)
  have hN1 := hMA_prod4 Lg (Mh 1) (Mh 2) (Mh 3) (polyMA_lin_X _ _ 7) (vars_lin_X _ _ 7)
    (polyMA_lin_X _ _ 1) (vars_lin_X _ _ 1) (polyMA_lin_X _ _ 2) (vars_lin_X _ _ 2)
    (polyMA_lin_X _ _ 3) (vars_lin_X _ _ 3)
  have hN2 := hMA_prod4 Mg (Lh 1) (Mh 2) (Mh 3) (polyMA_lin_X _ _ 7) (vars_lin_X _ _ 7)
    (polyMA_lin_X _ _ 1) (vars_lin_X _ _ 1) (polyMA_lin_X _ _ 2) (vars_lin_X _ _ 2)
    (polyMA_lin_X _ _ 3) (vars_lin_X _ _ 3)
  have hN3 := hMA_prod4 Mg (Mh 1) (Lh 2) (Mh 3) (polyMA_lin_X _ _ 7) (vars_lin_X _ _ 7)
    (polyMA_lin_X _ _ 1) (vars_lin_X _ _ 1) (polyMA_lin_X _ _ 2) (vars_lin_X _ _ 2)
    (polyMA_lin_X _ _ 3) (vars_lin_X _ _ 3)
  have hN4 := hMA_prod4 Mg (Mh 1) (Mh 2) (Lh 3) (polyMA_lin_X _ _ 7) (vars_lin_X _ _ 7)
    (polyMA_lin_X _ _ 1) (vars_lin_X _ _ 1) (polyMA_lin_X _ _ 2) (vars_lin_X _ _ 2)
    (polyMA_lin_X _ _ 3) (vars_lin_X _ _ 3)
  have hN_MA : PolyMA N₀ := by
    have hsub : PolyMA (Mg * Lh 1 * Mh 2 * Mh 3 - Mg * Mh 1 * Lh 2 * Mh 3) := by
      intro s; exact (degreeOf_sub_le s _ _).trans (max_le (hN2.1 s) (hN3.1 s))
    have hsum : PolyMA (Mg * Lh 1 * Mh 2 * Mh 3 - Mg * Mh 1 * Lh 2 * Mh 3 + Mg * Mh 1 * Mh 2 * Lh 3) := by
      intro s; exact (degreeOf_add_le s _ _).trans (max_le (hsub s) (hN4.1 s))
    simpa only [N₀, one_mul, map_one] using polyMA_linComb 1 lam₇ hN1.1 hsum
  have hN_vars : N₀.vars ⊆ oddSlots := by
    classical
    refine (vars_add_subset _ _).trans (union_subset hN1.2 ((vars_mul _ _).trans (union_subset (by simp) ?_)))
    exact (vars_add_subset _ _).trans (union_subset ((vars_sub_subset _).trans (union_subset hN2.2 hN3.2)) hN4.2)
  have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
  have hE8_ne : toRat E₀ ≠ 0 := by
    simp only [E₀, Mg, Mh, toRat_mul, toRat_add, htoC]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mobDen8_ne_zero hγ₇ 7) (mobDen8_ne_zero hh 1))
      (mobDen8_ne_zero hh 2)) (mobDen8_ne_zero hh 3)
  have hNE_ratio : toRat N₀ / toRat E₀ = mobRat8 γ₇ (toRat (X 7)) +
      algebraMap K (RatF (Fin 8) K) lam₇ *
        (mobRat8 h (toRat (X 1)) - mobRat8 h (toRat (X 2)) + mobRat8 h (toRat (X 3))) := by
    have d7 := mobDen8_ne_zero hγ₇ 7; have d1 := mobDen8_ne_zero hh 1
    have d2 := mobDen8_ne_zero hh 2; have d3 := mobDen8_ne_zero hh 3
    simp only [N₀, E₀, Lg, Mg, Lh, Mh, mobRat8, toRat_add, toRat_sub, toRat_mul, htoC]
    exact div_prod4_B1 _ _ _ _ _ _ _ _ _ d7 d1 d2 d3
  have hC'_ne : C m.2.2.1 * N₀ + C m.2.2.2 * E₀ ≠ 0 := by
    intro h0
    have hrat : algebraMap K (RatF (Fin 8) K) m.2.2.1 * (toRat N₀ / toRat E₀) +
        algebraMap K (RatF (Fin 8) K) m.2.2.2 = 0 := by
      have h1 := congrArg toRat h0
      simp only [toRat_add, toRat_mul, toRat_zero, htoC] at h1
      apply mul_right_cancel₀ hE8_ne
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hE8_ne, zero_mul]
      exact h1
    rw [hNE_ratio] at hrat
    have hd := congrArg (pderivFrac 7) hrat
    have hpd7_X : ∀ s : Fin 8, s ≠ 7 → pderivFrac 7 (mobRat8 h (toRat (X s))) = 0 := fun s hs ↦ by
      simp only [mobRat8, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hs, toRat_zero]; ring
    have hpd7_7 : pderivFrac 7 (mobRat8 γ₇ (toRat (X 7))) =
        algebraMap K (RatF (Fin 8) K) (gdet γ₇) /
          (algebraMap K (RatF (Fin 8) K) γ₇.2.2.1 * toRat (X 7) +
           algebraMap K (RatF (Fin 8) K) γ₇.2.2.2) ^ 2 := by
      simp only [mobRat8, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
        pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, gdet, map_sub, map_mul]; ring
    simp only [pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_C, pderivFrac_zero,
      hpd7_X 1 (by decide), hpd7_X 2 (by decide), hpd7_X 3 (by decide), hpd7_7,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero] at hd
    have hne : algebraMap K (RatF (Fin 8) K) (gdet γ₇) /
        (algebraMap K (RatF (Fin 8) K) γ₇.2.2.1 * toRat (X 7) +
         algebraMap K (RatF (Fin 8) K) γ₇.2.2.2) ^ 2 ≠ 0 :=
      div_ne_zero (by simp [hγ₇]) (pow_ne_zero 2 (mobDen8_ne_zero hγ₇ 7))
    have hm3 : m.2.2.1 = 0 := by
      have := (mul_eq_zero.mp hd).resolve_right hne
      exact (map_eq_zero (algebraMap K (RatF (Fin 8) K))).mp this
    rw [hm3, map_zero, zero_mul, zero_add] at hrat
    have hm4 : m.2.2.2 = 0 := (map_eq_zero (algebraMap K (RatF (Fin 8) K))).mp hrat
    exact hm (by simp [gdet, hm3, hm4])
  have hPsi_div : d.Psi = toRat (C m.1 * N₀ + C m.2.1 * E₀) / toRat (C m.2.2.1 * N₀ + C m.2.2.2 * E₀) := by
    rw [hPsi, ← hNE_ratio, mobRat8]
    simp only [toRat_add, toRat_mul, htoC]
    have h1 : algebraMap K (RatF (Fin 8) K) m.1 * (toRat N₀ / toRat E₀) +
        algebraMap K (RatF (Fin 8) K) m.2.1 =
        (algebraMap K (RatF (Fin 8) K) m.1 * toRat N₀ +
         algebraMap K (RatF (Fin 8) K) m.2.1 * toRat E₀) / toRat E₀ := by
      rw [eq_div_iff hE8_ne, add_mul, mul_assoc, div_mul_cancel₀ _ hE8_ne]
    have h2 : algebraMap K (RatF (Fin 8) K) m.2.2.1 * (toRat N₀ / toRat E₀) +
        algebraMap K (RatF (Fin 8) K) m.2.2.2 =
        (algebraMap K (RatF (Fin 8) K) m.2.2.1 * toRat N₀ +
         algebraMap K (RatF (Fin 8) K) m.2.2.2 * toRat E₀) / toRat E₀ := by
      rw [eq_div_iff hE8_ne, add_mul, mul_assoc, div_mul_cancel₀ _ hE8_ne]
    rw [h1, h2, div_div_div_cancel_right₀ hE8_ne]
  have hstep : ∀ (u : Fin 4) (i1 i2 i3 : Fin 11),
      cubeRestrict P ⟨4 + u.val, by omega⟩ 1 = toRat (X i1) →
      cubeRestrict P ⟨4 + u.val, by omega⟩ 2 = toRat (X i2) →
      cubeRestrict P ⟨4 + u.val, by omega⟩ 3 = toRat (X i3) →
      cubeRestrict P ⟨4 + u.val, by omega⟩ 7 = solCoord P 15 →
      evenDeriv v (mobRat11 γ₇ (solCoord P 15) + algebraMap K (RatF (Fin 11) K) lam₇ *
        (mobRat11 h (toRat (X i1)) - mobRat11 h (toRat (X i2)) + mobRat11 h (toRat (X i3)))) = 0 := by
    intro u i1 i2 i3 h1 h2 h3 h7
    have d7 := mobDen11_solCoord15_ne_zero hirr hMA hvars hGA hγ₇
    have d1 := mobDen11_X_ne_zero hh i1
    have d2 := mobDen11_X_ne_zero hh i2
    have d3 := mobDen11_X_ne_zero hh i3
    have hEu : aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) E₀ ≠ 0 := by
      simp only [E₀, Mg, Mh, map_mul, map_add, aeval_C, aeval_X, h1, h2, h3, h7]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero d7 d1) d2) d3
    have h0 := evenDeriv_upper_of_odd_pencil d hirr hMA hvars hGA m hm N₀ E₀ hN_MA hE_p.1
      hN_vars hE_p.2 hC'_ne hPsi_div u hEu hv
    have heq : aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) N₀ /
        aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) E₀ =
        mobRat11 γ₇ (solCoord P 15) + algebraMap K (RatF (Fin 11) K) lam₇ *
          (mobRat11 h (toRat (X i1)) - mobRat11 h (toRat (X i2)) + mobRat11 h (toRat (X i3))) := by
      simp only [N₀, E₀, Lg, Mg, Lh, Mh, mobRat11, map_add, map_sub, map_mul, aeval_C, aeval_X,
        h1, h2, h3, h7]
      exact div_prod4_B1 _ _ _ _ _ _ _ _ _ d7 d1 d2 d3
    rwa [heq] at h0
  have hc := cubeRestrict_upper_odd P
  exact ⟨hstep 0 5 6 7 hc.1.1 hc.1.2.1 hc.1.2.2.1 hc.1.2.2.2,
         hstep 1 5 8 9 hc.2.1.1 hc.2.1.2.1 hc.2.1.2.2.1 hc.2.1.2.2.2,
         hstep 2 6 8 10 hc.2.2.1.1 hc.2.2.1.2.1 hc.2.2.1.2.2.1 hc.2.2.1.2.2.2⟩

/-- Clear denominators of `(B2)` and deduce `evenDeriv v (γ₇(T) * (h(x₁) - h(x₂) + h(x₃) + t₇)) = 0`
on upper cubes `u = 1, 2`! -/
theorem evenDeriv_upper_B2 [Infinite K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    {m h γ₇ : K × K × K × K} (hm : gdet m ≠ 0) (hh : gdet h ≠ 0) (hγ₇ : gdet γ₇ ≠ 0) (t₇ : K)
    (hPsi : d.Psi = mobRat8 m (mobRat8 γ₇ (toRat (X 7)) *
      (mobRat8 h (toRat (X 1)) - mobRat8 h (toRat (X 2)) + mobRat8 h (toRat (X 3)) +
        algebraMap K (RatF (Fin 8) K) t₇)))
    {v : Fin 7 → RatF (Fin 11) K} (hv : d.lowerJac.mulVec v = 0) :
    evenDeriv v (mobRat11 γ₇ (solCoord P 15) *
      (mobRat11 h (toRat (X 5)) - mobRat11 h (toRat (X 8)) + mobRat11 h (toRat (X 9)) +
        algebraMap K (RatF (Fin 11) K) t₇)) = 0 ∧
    evenDeriv v (mobRat11 γ₇ (solCoord P 15) *
      (mobRat11 h (toRat (X 6)) - mobRat11 h (toRat (X 8)) + mobRat11 h (toRat (X 10)) +
        algebraMap K (RatF (Fin 11) K) t₇)) = 0 := by
  let Lh : Fin 8 → MvPolynomial (Fin 8) K := fun s ↦ C h.1 * X s + C h.2.1
  let Mh : Fin 8 → MvPolynomial (Fin 8) K := fun s ↦ C h.2.2.1 * X s + C h.2.2.2
  let Lg : MvPolynomial (Fin 8) K := C γ₇.1 * X 7 + C γ₇.2.1
  let Mg : MvPolynomial (Fin 8) K := C γ₇.2.2.1 * X 7 + C γ₇.2.2.2
  let E₀ : MvPolynomial (Fin 8) K := Mg * Mh 1 * Mh 2 * Mh 3
  let N₀ : MvPolynomial (Fin 8) K :=
    Lg * Lh 1 * Mh 2 * Mh 3 - Lg * Mh 1 * Lh 2 * Mh 3 + Lg * Mh 1 * Mh 2 * Lh 3 +
    C t₇ * (Lg * Mh 1 * Mh 2 * Mh 3)
  have hMA_prod4 : ∀ (p7 p1 p2 p3 : MvPolynomial (Fin 8) K),
      PolyMA p7 → p7.vars ⊆ {7} → PolyMA p1 → p1.vars ⊆ {1} →
      PolyMA p2 → p2.vars ⊆ {2} → PolyMA p3 → p3.vars ⊆ {3} →
      PolyMA (p7 * p1 * p2 * p3) ∧ (p7 * p1 * p2 * p3).vars ⊆ oddSlots := by
    intro p7 p1 p2 p3 h7 v7 h1 v1 h2 v2 h3 v3
    have h71v : (p7 * p1).vars ⊆ {7, 1} := by
      classical exact (vars_mul _ _).trans (union_subset (v7.trans (by decide)) (v1.trans (by decide)))
    have h712v : (p7 * p1 * p2).vars ⊆ {7, 1, 2} := by
      classical exact (vars_mul _ _).trans (union_subset (h71v.trans (by decide)) (v2.trans (by decide)))
    refine ⟨polyMA_mul_disj (polyMA_mul_disj (polyMA_mul_disj h7 h1
      (Disjoint.mono v7 v1 (by decide))) h2 (Disjoint.mono h71v v2 (by decide))) h3
      (Disjoint.mono h712v v3 (by decide)), ?_⟩
    classical exact (vars_mul _ _).trans (union_subset (h712v.trans (by decide)) (v3.trans (by decide)))
  have hE_p := hMA_prod4 Mg (Mh 1) (Mh 2) (Mh 3) (polyMA_lin_X _ _ 7) (vars_lin_X _ _ 7)
    (polyMA_lin_X _ _ 1) (vars_lin_X _ _ 1) (polyMA_lin_X _ _ 2) (vars_lin_X _ _ 2)
    (polyMA_lin_X _ _ 3) (vars_lin_X _ _ 3)
  have hN1 := hMA_prod4 Lg (Lh 1) (Mh 2) (Mh 3) (polyMA_lin_X _ _ 7) (vars_lin_X _ _ 7)
    (polyMA_lin_X _ _ 1) (vars_lin_X _ _ 1) (polyMA_lin_X _ _ 2) (vars_lin_X _ _ 2)
    (polyMA_lin_X _ _ 3) (vars_lin_X _ _ 3)
  have hN2 := hMA_prod4 Lg (Mh 1) (Lh 2) (Mh 3) (polyMA_lin_X _ _ 7) (vars_lin_X _ _ 7)
    (polyMA_lin_X _ _ 1) (vars_lin_X _ _ 1) (polyMA_lin_X _ _ 2) (vars_lin_X _ _ 2)
    (polyMA_lin_X _ _ 3) (vars_lin_X _ _ 3)
  have hN3 := hMA_prod4 Lg (Mh 1) (Mh 2) (Lh 3) (polyMA_lin_X _ _ 7) (vars_lin_X _ _ 7)
    (polyMA_lin_X _ _ 1) (vars_lin_X _ _ 1) (polyMA_lin_X _ _ 2) (vars_lin_X _ _ 2)
    (polyMA_lin_X _ _ 3) (vars_lin_X _ _ 3)
  have hN4 := hMA_prod4 Lg (Mh 1) (Mh 2) (Mh 3) (polyMA_lin_X _ _ 7) (vars_lin_X _ _ 7)
    (polyMA_lin_X _ _ 1) (vars_lin_X _ _ 1) (polyMA_lin_X _ _ 2) (vars_lin_X _ _ 2)
    (polyMA_lin_X _ _ 3) (vars_lin_X _ _ 3)
  have hN_MA : PolyMA N₀ := by
    have h12 : PolyMA (Lg * Lh 1 * Mh 2 * Mh 3 - Lg * Mh 1 * Lh 2 * Mh 3) := fun s ↦
      (degreeOf_sub_le s _ _).trans (max_le (hN1.1 s) (hN2.1 s))
    have h123 : PolyMA (Lg * Lh 1 * Mh 2 * Mh 3 - Lg * Mh 1 * Lh 2 * Mh 3 + Lg * Mh 1 * Mh 2 * Lh 3) := fun s ↦
      (degreeOf_add_le s _ _).trans (max_le (h12 s) (hN3.1 s))
    simpa only [N₀, one_mul, map_one] using polyMA_linComb 1 t₇ h123 hN4.1
  have hN_vars : N₀.vars ⊆ oddSlots := by
    classical
    refine (vars_add_subset _ _).trans (union_subset ?_ ((vars_mul _ _).trans (union_subset (by simp) hN4.2)))
    exact (vars_add_subset _ _).trans (union_subset ((vars_sub_subset _).trans (union_subset hN1.2 hN2.2)) hN3.2)
  have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
  have hE8_ne : toRat E₀ ≠ 0 := by
    simp only [E₀, Mg, Mh, toRat_mul, toRat_add, htoC]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mobDen8_ne_zero hγ₇ 7) (mobDen8_ne_zero hh 1))
      (mobDen8_ne_zero hh 2)) (mobDen8_ne_zero hh 3)
  have hNE_ratio : toRat N₀ / toRat E₀ = mobRat8 γ₇ (toRat (X 7)) *
      (mobRat8 h (toRat (X 1)) - mobRat8 h (toRat (X 2)) + mobRat8 h (toRat (X 3)) +
        algebraMap K (RatF (Fin 8) K) t₇) := by
    have d7 := mobDen8_ne_zero hγ₇ 7; have d1 := mobDen8_ne_zero hh 1
    have d2 := mobDen8_ne_zero hh 2; have d3 := mobDen8_ne_zero hh 3
    simp only [N₀, E₀, Lg, Mg, Lh, Mh, mobRat8, toRat_add, toRat_sub, toRat_mul, htoC]
    exact div_prod4_B2 _ _ _ _ _ _ _ _ _ d7 d1 d2 d3
  have hC'_ne : C m.2.2.1 * N₀ + C m.2.2.2 * E₀ ≠ 0 := by
    intro h0
    have hrat : algebraMap K (RatF (Fin 8) K) m.2.2.1 * (toRat N₀ / toRat E₀) +
        algebraMap K (RatF (Fin 8) K) m.2.2.2 = 0 := by
      have h1 := congrArg toRat h0
      simp only [toRat_add, toRat_mul, toRat_zero, htoC] at h1
      apply mul_right_cancel₀ hE8_ne
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hE8_ne, zero_mul]
      exact h1
    rw [hNE_ratio] at hrat
    have hd1 := congrArg (pderivFrac 1) hrat
    have hpd1_ne : pderivFrac 1 (mobRat8 h (toRat (X 1))) ≠ 0 := by
      have : pderivFrac 1 (mobRat8 h (toRat (X 1))) =
          algebraMap K (RatF (Fin 8) K) (gdet h) /
            (algebraMap K (RatF (Fin 8) K) h.2.2.1 * toRat (X 1) +
             algebraMap K (RatF (Fin 8) K) h.2.2.2) ^ 2 := by
        simp only [mobRat8, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
          pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, gdet, map_sub, map_mul]; ring
      rw [this]; exact div_ne_zero (by simp [hh]) (pow_ne_zero 2 (mobDen8_ne_zero hh 1))
    have hpd1_other : ∀ (u : K × K × K × K) (s : Fin 8), s ≠ 1 → pderivFrac 1 (mobRat8 u (toRat (X s))) = 0 :=
      fun u s hs ↦ by
        simp only [mobRat8, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
          pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hs, toRat_zero]; ring
    simp only [pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_C, pderivFrac_zero,
      hpd1_other γ₇ 7 (by decide), hpd1_other h 2 (by decide), hpd1_other h 3 (by decide),
      zero_mul, mul_zero, add_zero, zero_add, sub_zero] at hd1
    have hg7_ne : mobRat8 γ₇ (toRat (X 7)) ≠ 0 :=
      div_ne_zero (mobDen8_num_ne_zero hγ₇ 7) (mobDen8_ne_zero hγ₇ 7)
    have hm3 : m.2.2.1 = 0 := by
      have hne := mul_ne_zero hg7_ne hpd1_ne
      have := (mul_eq_zero.mp (by linear_combination hd1 : algebraMap K _ m.2.2.1 * (mobRat8 γ₇ (toRat (X 7)) * pderivFrac 1 (mobRat8 h (toRat (X 1)))) = 0)).resolve_right hne
      exact (map_eq_zero (algebraMap K (RatF (Fin 8) K))).mp this
    rw [hm3, map_zero, zero_mul, zero_add] at hrat
    have hm4 : m.2.2.2 = 0 := (map_eq_zero (algebraMap K (RatF (Fin 8) K))).mp hrat
    exact hm (by simp [gdet, hm3, hm4])
  have hPsi_div : d.Psi = toRat (C m.1 * N₀ + C m.2.1 * E₀) / toRat (C m.2.2.1 * N₀ + C m.2.2.2 * E₀) := by
    rw [hPsi, ← hNE_ratio, mobRat8]
    simp only [toRat_add, toRat_mul, htoC]
    have h1 : algebraMap K (RatF (Fin 8) K) m.1 * (toRat N₀ / toRat E₀) +
        algebraMap K (RatF (Fin 8) K) m.2.1 =
        (algebraMap K (RatF (Fin 8) K) m.1 * toRat N₀ +
         algebraMap K (RatF (Fin 8) K) m.2.1 * toRat E₀) / toRat E₀ := by
      rw [eq_div_iff hE8_ne, add_mul, mul_assoc, div_mul_cancel₀ _ hE8_ne]
    have h2 : algebraMap K (RatF (Fin 8) K) m.2.2.1 * (toRat N₀ / toRat E₀) +
        algebraMap K (RatF (Fin 8) K) m.2.2.2 =
        (algebraMap K (RatF (Fin 8) K) m.2.2.1 * toRat N₀ +
         algebraMap K (RatF (Fin 8) K) m.2.2.2 * toRat E₀) / toRat E₀ := by
      rw [eq_div_iff hE8_ne, add_mul, mul_assoc, div_mul_cancel₀ _ hE8_ne]
    rw [h1, h2, div_div_div_cancel_right₀ hE8_ne]
  have hstep : ∀ (u : Fin 4) (i1 i2 i3 : Fin 11),
      cubeRestrict P ⟨4 + u.val, by omega⟩ 1 = toRat (X i1) →
      cubeRestrict P ⟨4 + u.val, by omega⟩ 2 = toRat (X i2) →
      cubeRestrict P ⟨4 + u.val, by omega⟩ 3 = toRat (X i3) →
      cubeRestrict P ⟨4 + u.val, by omega⟩ 7 = solCoord P 15 →
      evenDeriv v (mobRat11 γ₇ (solCoord P 15) *
        (mobRat11 h (toRat (X i1)) - mobRat11 h (toRat (X i2)) + mobRat11 h (toRat (X i3)) +
          algebraMap K (RatF (Fin 11) K) t₇)) = 0 := by
    intro u i1 i2 i3 h1 h2 h3 h7
    have d7 := mobDen11_solCoord15_ne_zero hirr hMA hvars hGA hγ₇
    have d1 := mobDen11_X_ne_zero hh i1; have d2 := mobDen11_X_ne_zero hh i2; have d3 := mobDen11_X_ne_zero hh i3
    have hEu : aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) E₀ ≠ 0 := by
      simp only [E₀, Mg, Mh, map_mul, map_add, aeval_C, aeval_X, h1, h2, h3, h7]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero d7 d1) d2) d3
    have h0 := evenDeriv_upper_of_odd_pencil d hirr hMA hvars hGA m hm N₀ E₀ hN_MA hE_p.1
      hN_vars hE_p.2 hC'_ne hPsi_div u hEu hv
    have heq : aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) N₀ /
        aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) E₀ =
        mobRat11 γ₇ (solCoord P 15) *
          (mobRat11 h (toRat (X i1)) - mobRat11 h (toRat (X i2)) + mobRat11 h (toRat (X i3)) +
            algebraMap K (RatF (Fin 11) K) t₇) := by
      simp only [N₀, E₀, Lg, Mg, Lh, Mh, mobRat11, map_add, map_sub, map_mul, aeval_C, aeval_X,
        h1, h2, h3, h7]
      exact div_prod4_B2 _ _ _ _ _ _ _ _ _ d7 d1 d2 d3
    rwa [heq] at h0
  have hc := cubeRestrict_upper_odd P
  exact ⟨hstep 1 5 8 9 hc.2.1.1 hc.2.1.2.1 hc.2.1.2.2.1 hc.2.1.2.2.2,
         hstep 2 6 8 10 hc.2.2.1.1 hc.2.2.1.2.1 hc.2.2.1.2.2.1 hc.2.2.1.2.2.2⟩

/-- Clear denominators of `(B3)` and deduce `evenDeriv v (γ₇(T) * h(x₁) * h(x₃) / h(x₂)) = 0`
on upper cubes `u = 1, 2`! -/
theorem evenDeriv_upper_B3 [Infinite K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    {m h γ₇ : K × K × K × K} (hm : gdet m ≠ 0) (hh : gdet h ≠ 0) (hγ₇ : gdet γ₇ ≠ 0)
    (hPsi : d.Psi = mobRat8 m (mobRat8 γ₇ (toRat (X 7)) *
      (mobRat8 h (toRat (X 1)) * mobRat8 h (toRat (X 3)) / mobRat8 h (toRat (X 2)))))
    {v : Fin 7 → RatF (Fin 11) K} (hv : d.lowerJac.mulVec v = 0) :
    evenDeriv v (mobRat11 γ₇ (solCoord P 15) *
      (mobRat11 h (toRat (X 5)) * mobRat11 h (toRat (X 9)) / mobRat11 h (toRat (X 8)))) = 0 ∧
    evenDeriv v (mobRat11 γ₇ (solCoord P 15) *
      (mobRat11 h (toRat (X 6)) * mobRat11 h (toRat (X 10)) / mobRat11 h (toRat (X 8)))) = 0 := by
  let Lh : Fin 8 → MvPolynomial (Fin 8) K := fun s ↦ C h.1 * X s + C h.2.1
  let Mh : Fin 8 → MvPolynomial (Fin 8) K := fun s ↦ C h.2.2.1 * X s + C h.2.2.2
  let Lg : MvPolynomial (Fin 8) K := C γ₇.1 * X 7 + C γ₇.2.1
  let Mg : MvPolynomial (Fin 8) K := C γ₇.2.2.1 * X 7 + C γ₇.2.2.2
  let N₀ : MvPolynomial (Fin 8) K := Lg * Lh 1 * Mh 2 * Lh 3
  let E₀ : MvPolynomial (Fin 8) K := Mg * Mh 1 * Lh 2 * Mh 3
  have hMA_prod4 : ∀ (p7 p1 p2 p3 : MvPolynomial (Fin 8) K),
      PolyMA p7 → p7.vars ⊆ {7} → PolyMA p1 → p1.vars ⊆ {1} →
      PolyMA p2 → p2.vars ⊆ {2} → PolyMA p3 → p3.vars ⊆ {3} →
      PolyMA (p7 * p1 * p2 * p3) ∧ (p7 * p1 * p2 * p3).vars ⊆ oddSlots := by
    intro p7 p1 p2 p3 h7 v7 h1 v1 h2 v2 h3 v3
    have h71v : (p7 * p1).vars ⊆ {7, 1} := by
      classical exact (vars_mul _ _).trans (union_subset (v7.trans (by decide)) (v1.trans (by decide)))
    have h712v : (p7 * p1 * p2).vars ⊆ {7, 1, 2} := by
      classical exact (vars_mul _ _).trans (union_subset (h71v.trans (by decide)) (v2.trans (by decide)))
    refine ⟨polyMA_mul_disj (polyMA_mul_disj (polyMA_mul_disj h7 h1
      (Disjoint.mono v7 v1 (by decide))) h2 (Disjoint.mono h71v v2 (by decide))) h3
      (Disjoint.mono h712v v3 (by decide)), ?_⟩
    classical exact (vars_mul _ _).trans (union_subset (h712v.trans (by decide)) (v3.trans (by decide)))
  have hN_p := hMA_prod4 Lg (Lh 1) (Mh 2) (Lh 3) (polyMA_lin_X _ _ 7) (vars_lin_X _ _ 7)
    (polyMA_lin_X _ _ 1) (vars_lin_X _ _ 1) (polyMA_lin_X _ _ 2) (vars_lin_X _ _ 2)
    (polyMA_lin_X _ _ 3) (vars_lin_X _ _ 3)
  have hE_p := hMA_prod4 Mg (Mh 1) (Lh 2) (Mh 3) (polyMA_lin_X _ _ 7) (vars_lin_X _ _ 7)
    (polyMA_lin_X _ _ 1) (vars_lin_X _ _ 1) (polyMA_lin_X _ _ 2) (vars_lin_X _ _ 2)
    (polyMA_lin_X _ _ 3) (vars_lin_X _ _ 3)
  have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
  have hE8_ne : toRat E₀ ≠ 0 := by
    simp only [E₀, Mg, Mh, Lh, toRat_mul, toRat_add, htoC]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mobDen8_ne_zero hγ₇ 7) (mobDen8_ne_zero hh 1))
      (mobDen8_num_ne_zero hh 2)) (mobDen8_ne_zero hh 3)
  have hNE_ratio : toRat N₀ / toRat E₀ = mobRat8 γ₇ (toRat (X 7)) *
      (mobRat8 h (toRat (X 1)) * mobRat8 h (toRat (X 3)) / mobRat8 h (toRat (X 2))) := by
    have d7 := mobDen8_ne_zero hγ₇ 7; have d1 := mobDen8_ne_zero hh 1
    have d2 := mobDen8_ne_zero hh 2; have n2 := mobDen8_num_ne_zero hh 2; have d3 := mobDen8_ne_zero hh 3
    simp only [N₀, E₀, Lg, Mg, Lh, Mh, mobRat8, toRat_add, toRat_mul, htoC]
    field_simp [d7, d1, d2, n2, d3]
  have hC'_ne : C m.2.2.1 * N₀ + C m.2.2.2 * E₀ ≠ 0 := by
    intro h0
    have hrat : algebraMap K (RatF (Fin 8) K) m.2.2.1 * (toRat N₀ / toRat E₀) +
        algebraMap K (RatF (Fin 8) K) m.2.2.2 = 0 := by
      have h1 := congrArg toRat h0
      simp only [toRat_add, toRat_mul, toRat_zero, htoC] at h1
      apply mul_right_cancel₀ hE8_ne
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hE8_ne, zero_mul]
      exact h1
    rw [hNE_ratio] at hrat
    have hd7 := congrArg (pderivFrac 7) hrat
    have hpd7_other : ∀ s : Fin 8, s ≠ 7 → pderivFrac 7 (mobRat8 h (toRat (X s))) = 0 := fun s hs ↦ by
      simp only [mobRat8, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hs, toRat_zero]; ring
    have hpd7_7 : pderivFrac 7 (mobRat8 γ₇ (toRat (X 7))) ≠ 0 := by
      have : pderivFrac 7 (mobRat8 γ₇ (toRat (X 7))) =
          algebraMap K (RatF (Fin 8) K) (gdet γ₇) /
            (algebraMap K (RatF (Fin 8) K) γ₇.2.2.1 * toRat (X 7) +
             algebraMap K (RatF (Fin 8) K) γ₇.2.2.2) ^ 2 := by
        simp only [mobRat8, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
          pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, gdet, map_sub, map_mul]; ring
      rw [this]; exact div_ne_zero (by simp [hγ₇]) (pow_ne_zero 2 (mobDen8_ne_zero hγ₇ 7))
    simp only [pderivFrac_add, pderivFrac_mul, pderivFrac_div, pderivFrac_C, pderivFrac_zero,
      hpd7_other 1 (by decide), hpd7_other 2 (by decide), hpd7_other 3 (by decide),
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_div] at hd7
    have hh_ne : mobRat8 h (toRat (X 1)) * mobRat8 h (toRat (X 3)) / mobRat8 h (toRat (X 2)) ≠ 0 :=
      div_ne_zero (mul_ne_zero (div_ne_zero (mobDen8_num_ne_zero hh 1) (mobDen8_ne_zero hh 1))
        (div_ne_zero (mobDen8_num_ne_zero hh 3) (mobDen8_ne_zero hh 3)))
        (div_ne_zero (mobDen8_num_ne_zero hh 2) (mobDen8_ne_zero hh 2))
    have hm3 : m.2.2.1 = 0 := by
      have := (mul_eq_zero.mp (by linear_combination hd7 :
        algebraMap K _ m.2.2.1 * (pderivFrac 7 (mobRat8 γ₇ (toRat (X 7))) *
          (mobRat8 h (toRat (X 1)) * mobRat8 h (toRat (X 3)) / mobRat8 h (toRat (X 2)))) = 0)).resolve_right
        (mul_ne_zero hpd7_7 hh_ne)
      exact (map_eq_zero (algebraMap K (RatF (Fin 8) K))).mp this
    rw [hm3, map_zero, zero_mul, zero_add] at hrat
    have hm4 : m.2.2.2 = 0 := (map_eq_zero (algebraMap K (RatF (Fin 8) K))).mp hrat
    exact hm (by simp [gdet, hm3, hm4])
  have hPsi_div : d.Psi = toRat (C m.1 * N₀ + C m.2.1 * E₀) / toRat (C m.2.2.1 * N₀ + C m.2.2.2 * E₀) := by
    rw [hPsi, ← hNE_ratio, mobRat8]
    simp only [toRat_add, toRat_mul, htoC]
    have h1 : algebraMap K (RatF (Fin 8) K) m.1 * (toRat N₀ / toRat E₀) +
        algebraMap K (RatF (Fin 8) K) m.2.1 =
        (algebraMap K (RatF (Fin 8) K) m.1 * toRat N₀ +
         algebraMap K (RatF (Fin 8) K) m.2.1 * toRat E₀) / toRat E₀ := by
      rw [eq_div_iff hE8_ne, add_mul, mul_assoc, div_mul_cancel₀ _ hE8_ne]
    have h2 : algebraMap K (RatF (Fin 8) K) m.2.2.1 * (toRat N₀ / toRat E₀) +
        algebraMap K (RatF (Fin 8) K) m.2.2.2 =
        (algebraMap K (RatF (Fin 8) K) m.2.2.1 * toRat N₀ +
         algebraMap K (RatF (Fin 8) K) m.2.2.2 * toRat E₀) / toRat E₀ := by
      rw [eq_div_iff hE8_ne, add_mul, mul_assoc, div_mul_cancel₀ _ hE8_ne]
    rw [h1, h2, div_div_div_cancel_right₀ hE8_ne]
  have hstep : ∀ (u : Fin 4) (i1 i2 i3 : Fin 11),
      cubeRestrict P ⟨4 + u.val, by omega⟩ 1 = toRat (X i1) →
      cubeRestrict P ⟨4 + u.val, by omega⟩ 2 = toRat (X i2) →
      cubeRestrict P ⟨4 + u.val, by omega⟩ 3 = toRat (X i3) →
      cubeRestrict P ⟨4 + u.val, by omega⟩ 7 = solCoord P 15 →
      evenDeriv v (mobRat11 γ₇ (solCoord P 15) *
        (mobRat11 h (toRat (X i1)) * mobRat11 h (toRat (X i3)) / mobRat11 h (toRat (X i2)))) = 0 := by
    intro u i1 i2 i3 h1 h2 h3 h7
    have d7 := mobDen11_solCoord15_ne_zero hirr hMA hvars hGA hγ₇
    have d1 := mobDen11_X_ne_zero hh i1; have d2 := mobDen11_X_ne_zero hh i2
    have n2 := mobNum11_X_ne_zero hh i2; have d3 := mobDen11_X_ne_zero hh i3
    have hEu : aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) E₀ ≠ 0 := by
      simp only [E₀, Mg, Mh, Lh, map_mul, map_add, aeval_C, aeval_X, h1, h2, h3, h7]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero d7 d1) n2) d3
    have h0 := evenDeriv_upper_of_odd_pencil d hirr hMA hvars hGA m hm N₀ E₀ hN_p.1 hE_p.1
      hN_p.2 hE_p.2 hC'_ne hPsi_div u hEu hv
    have heq : aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) N₀ /
        aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) E₀ =
        mobRat11 γ₇ (solCoord P 15) *
          (mobRat11 h (toRat (X i1)) * mobRat11 h (toRat (X i3)) / mobRat11 h (toRat (X i2))) := by
      simp only [N₀, E₀, Lg, Mg, Lh, Mh, mobRat11, map_add, map_mul, aeval_C, aeval_X,
        h1, h2, h3, h7]
      field_simp [d7, d1, d2, n2, d3]
    rwa [heq] at h0
  have hc := cubeRestrict_upper_odd P
  exact ⟨hstep 1 5 8 9 hc.2.1.1 hc.2.1.2.1 hc.2.1.2.2.1 hc.2.1.2.2.2,
         hstep 2 6 8 10 hc.2.2.1.1 hc.2.2.1.2.1 hc.2.2.1.2.2.1 hc.2.2.1.2.2.2⟩

/-! ## 2. Prop 6.3 (`match_alt_even_odd`): exact pairing `(A1, B1)` affine and `(A3, B3)` monomial -/

/-- Explicit kernel vector `e₃ = ∂_{x₅} + ∂_{x₆} + ∂_{x₇}` in `ker(d.lowerJac)` for `(A1)` and `(A2)`. -/
def vecE3 : Fin 7 → RatF (Fin 11) K := ![0, 1, 1, 1, 0, 0, 0]

/-- Explicit kernel vector `e₃' = x₅ ∂_{x₅} + x₆ ∂_{x₆} + x₇ ∂_{x₇}` in `ker(d.lowerJac)` for `(A3)`. -/
def vecE3' : Fin 7 → RatF (Fin 11) K := ![0, toRat (X 5), toRat (X 6), toRat (X 7), 0, 0, 0]

private theorem lowerPhi_eq_of_even [Infinite K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (ℓ : Fin 4) :
    d.lowerPhi ℓ = toRat (rename (faceMap ℓ) d.A) / toRat (rename (faceMap ℓ) d.B) := by
  have hA7 : (7 : Fin 8) ∉ d.A.vars := fun h ↦ absurd (d.hA_vars h) (by decide)
  have hB7 : (7 : Fin 8) ∉ d.B.vars := fun h ↦ absurd (d.hB_vars h) (by decide)
  simp only [ParityPencilData.lowerPhi, ParityPencilData.phiCube, toRat_rename]
  congr 1 <;> exact aeval_congr_vars fun s hs ↦ cubeRestrict_lower_ne_seven P ℓ
    (fun h ↦ by first | exact hA7 (h ▸ hs) | exact hB7 (h ▸ hs))

private theorem lowerJac_mulVec_eq_evenDeriv (d : ParityPencilData P)
    (v : Fin 7 → RatF (Fin 11) K) (ℓ : Fin 4) :
    (d.lowerJac.mulVec v) ℓ = evenDeriv v (d.lowerPhi ℓ) := by
  simp only [Matrix.mulVec, dotProduct, ParityPencilData.lowerJac, evenDeriv]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private theorem evenDeriv_vecE3_X (i : Fin 11) :
    evenDeriv (vecE3 (K := K)) (toRat (X i)) = if i = 5 ∨ i = 6 ∨ i = 7 then 1 else 0 := by
  rw [evenDeriv_toRat_X, Fin.sum_univ_seven]
  fin_cases i <;> simp [vecE3, ParityPencilData.evenCoord7]

private theorem evenDeriv_vecE3'_X (i : Fin 11) :
    evenDeriv (vecE3' (K := K)) (toRat (X i)) = if i = 5 ∨ i = 6 ∨ i = 7 then toRat (X i) else 0 := by
  rw [evenDeriv_toRat_X, Fin.sum_univ_seven]
  fin_cases i <;> simp [vecE3', ParityPencilData.evenCoord7]

private theorem evenDeriv_vecE3_mobRat11 (h : K × K × K × K) (i : Fin 11) :
    evenDeriv (vecE3 (K := K)) (mobRat11 h (toRat (X i))) =
      if i = 5 ∨ i = 6 ∨ i = 7 then mobDeriv11 h (toRat (X i)) else 0 := by
  rw [evenDeriv_mobRat11, evenDeriv_vecE3_X]
  split_ifs <;> simp [mobDeriv11]

private theorem evenDeriv_vecE3'_mobRat11 (h : K × K × K × K) (i : Fin 11) :
    evenDeriv (vecE3' (K := K)) (mobRat11 h (toRat (X i))) =
      if i = 5 ∨ i = 6 ∨ i = 7 then toRat (X i) * mobDeriv11 h (toRat (X i)) else 0 := by
  rw [evenDeriv_mobRat11, evenDeriv_vecE3'_X]
  split_ifs <;> simp [mobDeriv11]; ring

private theorem vecE3_mem_ker_A1 [Infinite K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) {a₁ a₀ c₁ c₀ lam : K} (hdet : a₁ * c₀ - a₀ * c₁ ≠ 0)
    (hA : d.A = (C a₁ * X 0 + C a₀) + C lam * (C c₁ * X 0 + C c₀) * (X 4 - X 5 + X 6))
    (hB : d.B = C c₁ * X 0 + C c₀) : d.lowerJac.mulVec vecE3 = 0 := by
  ext ℓ
  rw [lowerJac_mulVec_eq_evenDeriv, lowerPhi_eq_of_even, hA, hB, Pi.zero_apply]
  have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 11) K) = algebraMap K (RatF (Fin 11) K) c := fun _ ↦ rfl
  have hBne : algebraMap K (RatF (Fin 11) K) c₁ * toRat (X 0) +
      algebraMap K (RatF (Fin 11) K) c₀ ≠ 0 :=
    mobDen11_X_ne_zero (h := (a₁, a₀, c₁, c₀)) hdet 0
  have hphi : toRat (rename (faceMap ℓ) ((C a₁ * X 0 + C a₀) + C lam * (C c₁ * X 0 + C c₀) * (X 4 - X 5 + X 6))) /
      toRat (rename (faceMap ℓ) (C c₁ * X 0 + C c₀)) =
      (algebraMap K _ a₁ * toRat (X 0) + algebraMap K _ a₀) /
        (algebraMap K _ c₁ * toRat (X 0) + algebraMap K _ c₀) +
      algebraMap K _ lam * (toRat (X (faceMap ℓ 4)) - toRat (X (faceMap ℓ 5)) + toRat (X (faceMap ℓ 6))) := by
    have hf0 : faceMap ℓ 0 = 0 := by fin_cases ℓ <;> rfl
    simp only [map_add, map_sub, map_mul, rename_C, rename_X, hf0, toRat_add, toRat_sub, toRat_mul, htoC]
    rw [add_div, mul_right_comm, mul_div_cancel_right₀ _ hBne]
  rw [hphi]
  have h0 : evenDeriv (vecE3 (K := K)) ((algebraMap K _ a₁ * toRat (X 0) + algebraMap K _ a₀) /
      (algebraMap K _ c₁ * toRat (X 0) + algebraMap K _ c₀)) = 0 := by
    simp only [evenDeriv_div, evenDeriv_add, evenDeriv_mul, evenDeriv_C, evenDeriv_vecE3_X]
    simp
  rw [evenDeriv_add, h0, zero_add, evenDeriv_mul, evenDeriv_C, zero_mul, zero_add,
    evenDeriv_add, evenDeriv_sub, evenDeriv_vecE3_X, evenDeriv_vecE3_X, evenDeriv_vecE3_X]
  fin_cases ℓ <;> simp [faceMap]

private theorem vecE3_mem_ker_A2 [Infinite K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) {a₁ a₀ c₁ c₀ t : K}
    (hA : d.A = (C a₁ * X 0 + C a₀) * (X 4 - X 5 + X 6 + C t))
    (hB : d.B = C c₁ * X 0 + C c₀) : d.lowerJac.mulVec vecE3 = 0 := by
  ext ℓ
  rw [lowerJac_mulVec_eq_evenDeriv, lowerPhi_eq_of_even, hA, hB, Pi.zero_apply]
  have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 11) K) = algebraMap K (RatF (Fin 11) K) c := fun _ ↦ rfl
  have hf0 : faceMap ℓ 0 = 0 := by fin_cases ℓ <;> rfl
  simp only [map_add, map_sub, map_mul, rename_C, rename_X, hf0, toRat_add, toRat_sub, toRat_mul, htoC]
  rw [mul_div_right_comm, evenDeriv_mul]
  have h1 : evenDeriv (vecE3 (K := K)) ((algebraMap K _ a₁ * toRat (X 0) + algebraMap K _ a₀) /
      (algebraMap K _ c₁ * toRat (X 0) + algebraMap K _ c₀)) = 0 := by
    simp only [evenDeriv_div, evenDeriv_add, evenDeriv_mul, evenDeriv_C, evenDeriv_vecE3_X]; simp
  have h2 : evenDeriv (vecE3 (K := K)) (toRat (X (faceMap ℓ 4)) - toRat (X (faceMap ℓ 5)) +
      toRat (X (faceMap ℓ 6)) + algebraMap K _ t) = 0 := by
    simp only [evenDeriv_add, evenDeriv_sub, evenDeriv_C, evenDeriv_vecE3_X]
    fin_cases ℓ <;> simp [faceMap]
  rw [h1, h2, zero_mul, mul_zero, add_zero]

private theorem vecE3'_mem_ker_A3 [Infinite K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) {a₁ a₀ c₁ c₀ : K}
    (hA : d.A = (C a₁ * X 0 + C a₀) * (X 4 * X 6))
    (hB : d.B = (C c₁ * X 0 + C c₀) * X 5) : d.lowerJac.mulVec vecE3' = 0 := by
  ext ℓ
  rw [lowerJac_mulVec_eq_evenDeriv, lowerPhi_eq_of_even, hA, hB, Pi.zero_apply]
  have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 11) K) = algebraMap K (RatF (Fin 11) K) c := fun _ ↦ rfl
  have hf0 : faceMap ℓ 0 = 0 := by fin_cases ℓ <;> rfl
  simp only [map_add, map_mul, rename_C, rename_X, hf0, toRat_add, toRat_mul, htoC]
  rw [mul_div_mul_comm, evenDeriv_mul]
  have h1 : evenDeriv (vecE3' (K := K)) ((algebraMap K _ a₁ * toRat (X 0) + algebraMap K _ a₀) /
      (algebraMap K _ c₁ * toRat (X 0) + algebraMap K _ c₀)) = 0 := by
    simp only [evenDeriv_div, evenDeriv_add, evenDeriv_mul, evenDeriv_C, evenDeriv_vecE3'_X]; simp
  have h2 : evenDeriv (vecE3' (K := K)) ((toRat (X (faceMap ℓ 4)) * toRat (X (faceMap ℓ 6))) /
      toRat (X (faceMap ℓ 5))) = 0 := by
    simp only [evenDeriv_div, evenDeriv_mul, evenDeriv_vecE3'_X]
    fin_cases ℓ <;> simp [faceMap] <;> ring
  rw [h1, h2, zero_mul, mul_zero, add_zero]

/-- On `e₃ ∈ ker(d.lowerJac)`, `(B2)` is impossible! -/
private theorem kill_B2_of_vecE3 [Infinite K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    {m h γ₇ : K × K × K × K} (hm : gdet m ≠ 0) (hh : gdet h ≠ 0) (hγ₇ : gdet γ₇ ≠ 0) (t₇ : K)
    (hPsi : d.Psi = mobRat8 m (mobRat8 γ₇ (toRat (X 7)) *
      (mobRat8 h (toRat (X 1)) - mobRat8 h (toRat (X 2)) + mobRat8 h (toRat (X 3)) +
        algebraMap K (RatF (Fin 8) K) t₇)))
    (hv : d.lowerJac.mulVec vecE3 = 0) : False := by
  obtain ⟨hu1, hu2⟩ := evenDeriv_upper_B2 d hirr hMA hvars hGA hm hh hγ₇ t₇ hPsi hv
  simp only [evenDeriv_mul, evenDeriv_add, evenDeriv_sub, evenDeriv_C, evenDeriv_vecE3_mobRat11] at hu1 hu2
  have h1 : evenDeriv (vecE3 (K := K)) (mobRat11 γ₇ (solCoord P 15)) *
      (mobRat11 h (toRat (X 5)) - mobRat11 h (toRat (X 8)) + mobRat11 h (toRat (X 9)) + algebraMap K _ t₇) =
      -(mobRat11 γ₇ (solCoord P 15) * mobDeriv11 h (toRat (X 5))) := by
    simp only [show (5 : Fin 11) = 5 ∨ (5 : Fin 11) = 6 ∨ (5 : Fin 11) = 7 by decide,
      show ¬((8 : Fin 11) = 5 ∨ (8 : Fin 11) = 6 ∨ (8 : Fin 11) = 7) by decide,
      show ¬((9 : Fin 11) = 5 ∨ (9 : Fin 11) = 6 ∨ (9 : Fin 11) = 7) by decide,
      true_or, or_true, ↓reduceIte] at hu1
    linear_combination hu1
  have h2 : evenDeriv (vecE3 (K := K)) (mobRat11 γ₇ (solCoord P 15)) *
      (mobRat11 h (toRat (X 6)) - mobRat11 h (toRat (X 8)) + mobRat11 h (toRat (X 10)) + algebraMap K _ t₇) =
      -(mobRat11 γ₇ (solCoord P 15) * mobDeriv11 h (toRat (X 6))) := by
    simp only [show (6 : Fin 11) = 5 ∨ (6 : Fin 11) = 6 ∨ (6 : Fin 11) = 7 by decide,
      show ¬((8 : Fin 11) = 5 ∨ (8 : Fin 11) = 6 ∨ (8 : Fin 11) = 7) by decide,
      show ¬((10 : Fin 11) = 5 ∨ (10 : Fin 11) = 6 ∨ (10 : Fin 11) = 7) by decide,
      true_or, or_true, ↓reduceIte] at hu2
    linear_combination hu2
  have hg7_ne : mobRat11 γ₇ (solCoord P 15) ≠ 0 :=
    div_ne_zero (mobNum11_solCoord15_ne_zero hirr hMA hvars hGA hγ₇)
      (mobDen11_solCoord15_ne_zero hirr hMA hvars hGA hγ₇)
  have hmd5_ne : mobDeriv11 h (toRat (X 5)) ≠ 0 :=
    div_ne_zero (by simp [hh]) (pow_ne_zero 2 (mobDen11_X_ne_zero hh 5))
  have hmd6_ne : mobDeriv11 h (toRat (X 6)) ≠ 0 :=
    div_ne_zero (by simp [hh]) (pow_ne_zero 2 (mobDen11_X_ne_zero hh 6))
  have hcross : mobDeriv11 h (toRat (X 5)) *
      (mobRat11 h (toRat (X 6)) - mobRat11 h (toRat (X 8)) + mobRat11 h (toRat (X 10)) + algebraMap K _ t₇) =
      mobDeriv11 h (toRat (X 6)) *
      (mobRat11 h (toRat (X 5)) - mobRat11 h (toRat (X 8)) + mobRat11 h (toRat (X 9)) + algebraMap K _ t₇) := by
    have hD_ne : evenDeriv (vecE3 (K := K)) (mobRat11 γ₇ (solCoord P 15)) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at h1
      exact mul_ne_zero hg7_ne hmd5_ne (neg_eq_zero.mp h1.symm)
    apply mul_left_cancel₀ (mul_ne_zero hD_ne hg7_ne)
    linear_combination mobDeriv11 h (toRat (X 5)) * mobRat11 γ₇ (solCoord P 15) * h2 -
      mobDeriv11 h (toRat (X 6)) * mobRat11 γ₇ (solCoord P 15) * h1
  -- Differentiate `hcross` wrt `X 10`!
  have hd10 := congrArg (pderivFrac 10) hcross
  have hpd10_mob : ∀ i : Fin 11, i ≠ 10 → pderivFrac 10 (mobRat11 h (toRat (X i))) = 0 := fun i hi ↦ by
    simp only [mobRat11, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
      pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hi, toRat_zero]; ring
  have hpd10_der : ∀ i : Fin 11, i ≠ 10 → pderivFrac 10 (mobDeriv11 h (toRat (X i))) = 0 := fun i hi ↦ by
    simp only [mobDeriv11, sq, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
      pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hi, toRat_zero]; ring
  have hpd10_10 : pderivFrac 10 (mobRat11 h (toRat (X 10))) = mobDeriv11 h (toRat (X 10)) := by
    simp only [mobRat11, mobDeriv11, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
      pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, gdet, map_sub, map_mul]; ring
  simp only [pderivFrac_mul, pderivFrac_add, pderivFrac_sub, pderivFrac_C,
    hpd10_mob 5 (by decide), hpd10_mob 6 (by decide), hpd10_mob 8 (by decide), hpd10_mob 9 (by decide),
    hpd10_der 5 (by decide), hpd10_der 6 (by decide), hpd10_10,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero] at hd10
  have hmd10_ne : mobDeriv11 h (toRat (X 10)) ≠ 0 :=
    div_ne_zero (by simp [hh]) (pow_ne_zero 2 (mobDen11_X_ne_zero hh 10))
  exact mul_ne_zero hmd5_ne hmd10_ne hd10

/-- On `e₃ ∈ ker(d.lowerJac)`, `(B3)` is impossible! -/
private theorem kill_B3_of_vecE3 [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    {m h γ₇ : K × K × K × K} (hm : gdet m ≠ 0) (hh : gdet h ≠ 0) (hγ₇ : gdet γ₇ ≠ 0)
    (hPsi : d.Psi = mobRat8 m (mobRat8 γ₇ (toRat (X 7)) *
      (mobRat8 h (toRat (X 1)) * mobRat8 h (toRat (X 3)) / mobRat8 h (toRat (X 2)))))
    (hv : d.lowerJac.mulVec vecE3 = 0) : False := by
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨hu1, hu2⟩ := evenDeriv_upper_B3 d hirr hMA hvars hGA hm hh hγ₇ hPsi hv
  simp only [evenDeriv_mul, evenDeriv_div, evenDeriv_vecE3_mobRat11] at hu1 hu2
  have h1 : evenDeriv (vecE3 (K := K)) (mobRat11 γ₇ (solCoord P 15)) * mobRat11 h (toRat (X 5)) =
      -(mobRat11 γ₇ (solCoord P 15) * mobDeriv11 h (toRat (X 5))) := by
    simp only [show (5 : Fin 11) = 5 ∨ (5 : Fin 11) = 6 ∨ (5 : Fin 11) = 7 by decide,
      show ¬((8 : Fin 11) = 5 ∨ (8 : Fin 11) = 6 ∨ (8 : Fin 11) = 7) by decide,
      show ¬((9 : Fin 11) = 5 ∨ (9 : Fin 11) = 6 ∨ (9 : Fin 11) = 7) by decide,
      true_or, or_true, ↓reduceIte, zero_mul, mul_zero, add_zero, sub_zero] at hu1
    have h8 : mobRat11 h (toRat (X 8)) ≠ 0 := div_ne_zero (mobNum11_X_ne_zero hh 8) (mobDen11_X_ne_zero hh 8)
    have h9 : mobRat11 h (toRat (X 9)) ≠ 0 := div_ne_zero (mobNum11_X_ne_zero hh 9) (mobDen11_X_ne_zero hh 9)
    have hclear : (evenDeriv (vecE3 (K := K)) (mobRat11 γ₇ (solCoord P 15)) * mobRat11 h (toRat (X 5)) +
        mobRat11 γ₇ (solCoord P 15) * mobDeriv11 h (toRat (X 5))) * mobRat11 h (toRat (X 9)) /
        mobRat11 h (toRat (X 8)) = 0 := by
      rw [← hu1]; field_simp [h8]
    have hnum := (div_eq_zero_iff.mp hclear).resolve_right h8
    have hsum := (mul_eq_zero.mp hnum).resolve_right h9
    linear_combination hsum
  have h2 : evenDeriv (vecE3 (K := K)) (mobRat11 γ₇ (solCoord P 15)) * mobRat11 h (toRat (X 6)) =
      -(mobRat11 γ₇ (solCoord P 15) * mobDeriv11 h (toRat (X 6))) := by
    simp only [show (6 : Fin 11) = 5 ∨ (6 : Fin 11) = 6 ∨ (6 : Fin 11) = 7 by decide,
      show ¬((8 : Fin 11) = 5 ∨ (8 : Fin 11) = 6 ∨ (8 : Fin 11) = 7) by decide,
      show ¬((10 : Fin 11) = 5 ∨ (10 : Fin 11) = 6 ∨ (10 : Fin 11) = 7) by decide,
      true_or, or_true, ↓reduceIte, zero_mul, mul_zero, add_zero, sub_zero] at hu2
    have h8 : mobRat11 h (toRat (X 8)) ≠ 0 := div_ne_zero (mobNum11_X_ne_zero hh 8) (mobDen11_X_ne_zero hh 8)
    have h10 : mobRat11 h (toRat (X 10)) ≠ 0 := div_ne_zero (mobNum11_X_ne_zero hh 10) (mobDen11_X_ne_zero hh 10)
    have hclear : (evenDeriv (vecE3 (K := K)) (mobRat11 γ₇ (solCoord P 15)) * mobRat11 h (toRat (X 6)) +
        mobRat11 γ₇ (solCoord P 15) * mobDeriv11 h (toRat (X 6))) * mobRat11 h (toRat (X 10)) /
        mobRat11 h (toRat (X 8)) = 0 := by
      rw [← hu2]; field_simp [h8]
    have hnum := (div_eq_zero_iff.mp hclear).resolve_right h8
    have hsum := (mul_eq_zero.mp hnum).resolve_right h10
    linear_combination hsum
  have hg7_ne : mobRat11 γ₇ (solCoord P 15) ≠ 0 :=
    div_ne_zero (mobNum11_solCoord15_ne_zero hirr hMA hvars hGA hγ₇)
      (mobDen11_solCoord15_ne_zero hirr hMA hvars hGA hγ₇)
  have hmd5_ne : mobDeriv11 h (toRat (X 5)) ≠ 0 :=
    div_ne_zero (by simp [hh]) (pow_ne_zero 2 (mobDen11_X_ne_zero hh 5))
  have hD_ne : evenDeriv (vecE3 (K := K)) (mobRat11 γ₇ (solCoord P 15)) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at h1
    exact mul_ne_zero hg7_ne hmd5_ne (neg_eq_zero.mp h1.symm)
  have hcross : mobDeriv11 h (toRat (X 5)) * mobRat11 h (toRat (X 6)) =
      mobDeriv11 h (toRat (X 6)) * mobRat11 h (toRat (X 5)) := by
    apply mul_left_cancel₀ (mul_ne_zero hD_ne hg7_ne)
    linear_combination mobDeriv11 h (toRat (X 5)) * mobRat11 γ₇ (solCoord P 15) * h2 -
      mobDeriv11 h (toRat (X 6)) * mobRat11 γ₇ (solCoord P 15) * h1
  have hpoly : (C h.1 * X 5 + C h.2.1) * (C h.2.2.1 * X 5 + C h.2.2.2) =
      ((C h.1 * X 6 + C h.2.1) * (C h.2.2.1 * X 6 + C h.2.2.2) : MvPolynomial (Fin 11) K) := by
    apply toRat_injective
    have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 11) K) = algebraMap K (RatF (Fin 11) K) c := fun _ ↦ rfl
    simp only [mobDeriv11, mobRat11] at hcross
    have d5 := mobDen11_X_ne_zero hh 5; have d6 := mobDen11_X_ne_zero hh 6
    have hd_ne : algebraMap K (RatF (Fin 11) K) (gdet h) ≠ 0 := by simp [hh]
    rw [div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 d5) d6) (mul_ne_zero (pow_ne_zero 2 d6) d5)] at hcross
    have hmul : (algebraMap K (RatF (Fin 11) K) (gdet h) *
          ((algebraMap K (RatF (Fin 11) K) h.2.2.1 * toRat (X 5) + algebraMap K (RatF (Fin 11) K) h.2.2.2) *
           (algebraMap K (RatF (Fin 11) K) h.2.2.1 * toRat (X 6) + algebraMap K (RatF (Fin 11) K) h.2.2.2))) *
          ((algebraMap K (RatF (Fin 11) K) h.1 * toRat (X 5) + algebraMap K (RatF (Fin 11) K) h.2.1) *
           (algebraMap K (RatF (Fin 11) K) h.2.2.1 * toRat (X 5) + algebraMap K (RatF (Fin 11) K) h.2.2.2)) =
        (algebraMap K (RatF (Fin 11) K) (gdet h) *
          ((algebraMap K (RatF (Fin 11) K) h.2.2.1 * toRat (X 5) + algebraMap K (RatF (Fin 11) K) h.2.2.2) *
           (algebraMap K (RatF (Fin 11) K) h.2.2.1 * toRat (X 6) + algebraMap K (RatF (Fin 11) K) h.2.2.2))) *
          ((algebraMap K (RatF (Fin 11) K) h.1 * toRat (X 6) + algebraMap K (RatF (Fin 11) K) h.2.1) *
           (algebraMap K (RatF (Fin 11) K) h.2.2.1 * toRat (X 6) + algebraMap K (RatF (Fin 11) K) h.2.2.2)) := by
      linear_combination -hcross
    simpa only [toRat_mul, toRat_add, htoC] using mul_left_cancel₀ (mul_ne_zero hd_ne (mul_ne_zero d5 d6)) hmul
  have hev : ∀ t : K, h.1 * h.2.2.1 * t ^ 2 + (h.1 * h.2.2.2 + h.2.1 * h.2.2.1) * t = 0 := fun t ↦ by
    have h1 := congrArg (MvPolynomial.eval (fun i : Fin 11 ↦ if i = 5 then t else 0)) hpoly
    simp only [map_mul, map_add, eval_C, eval_X, ite_true, show (6 : Fin 11) ≠ 5 by decide, ↓reduceIte] at h1
    linear_combination h1
  have h1 := hev 1; have h2 := hev (-1)
  have hprod0 : h.1 * h.2.2.1 = 0 := by
    have h2ne : (2 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2ne; linear_combination h1 + h2
  have hsum0 : h.1 * h.2.2.2 + h.2.1 * h.2.2.1 = 0 := by
    have h2ne : (2 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2ne; linear_combination h1 - h2
  rcases mul_eq_zero.mp hprod0 with h10 | h30
  · rw [h10, zero_mul, zero_add] at hsum0
    exact hh (by simp [gdet, h10, hsum0])
  · rw [h30, mul_zero, add_zero] at hsum0
    exact hh (by simp [gdet, h30, hsum0])

/-- On `e₃ ∈ ker(d.lowerJac)` and `(B1)`, `h` MUST be affine (`h.2.2.1 = 0`)! -/
private theorem affine_h_of_vecE3_B1 [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    {m h γ₇ : K × K × K × K} (hm : gdet m ≠ 0) (hh : gdet h ≠ 0) (hγ₇ : gdet γ₇ ≠ 0)
    {lam₇ : K} (hlam₇ : lam₇ ≠ 0)
    (hPsi : d.Psi = mobRat8 m (mobRat8 γ₇ (toRat (X 7)) +
      algebraMap K (RatF (Fin 8) K) lam₇ *
        (mobRat8 h (toRat (X 1)) - mobRat8 h (toRat (X 2)) + mobRat8 h (toRat (X 3)))))
    (hv : d.lowerJac.mulVec vecE3 = 0) : h.2.2.1 = 0 := by
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨_, hu1, hu2⟩ := evenDeriv_upper_B1 d hirr hMA hvars hGA hm hh hγ₇ hlam₇ hPsi hv
  simp only [evenDeriv_add, evenDeriv_sub, evenDeriv_mul, evenDeriv_C, evenDeriv_vecE3_mobRat11,
    zero_mul, zero_add] at hu1 hu2
  simp only [show (5 : Fin 11) = 5 ∨ (5 : Fin 11) = 6 ∨ (5 : Fin 11) = 7 by decide,
    show (6 : Fin 11) = 5 ∨ (6 : Fin 11) = 6 ∨ (6 : Fin 11) = 7 by decide,
    show ¬((8 : Fin 11) = 5 ∨ (8 : Fin 11) = 6 ∨ (8 : Fin 11) = 7) by decide,
    show ¬((9 : Fin 11) = 5 ∨ (9 : Fin 11) = 6 ∨ (9 : Fin 11) = 7) by decide,
    show ¬((10 : Fin 11) = 5 ∨ (10 : Fin 11) = 6 ∨ (10 : Fin 11) = 7) by decide,
    true_or, or_true, ↓reduceIte, sub_zero, add_zero] at hu1 hu2
  have heq : mobDeriv11 h (toRat (X 5)) = mobDeriv11 h (toRat (X 6)) := by
    apply mul_left_cancel₀ (by simp [hlam₇] : algebraMap K (RatF (Fin 11) K) lam₇ ≠ 0)
    linear_combination hu1 - hu2
  simp only [mobDeriv11] at heq
  have d5 := mobDen11_X_ne_zero hh 5; have d6 := mobDen11_X_ne_zero hh 6
  have hd_ne : algebraMap K (RatF (Fin 11) K) (gdet h) ≠ 0 := by simp [hh]
  rw [div_eq_div_iff (pow_ne_zero 2 d5) (pow_ne_zero 2 d6)] at heq
  have hsq : (C h.2.2.1 * X 5 + C h.2.2.2) ^ 2 = ((C h.2.2.1 * X 6 + C h.2.2.2) ^ 2 : MvPolynomial (Fin 11) K) := by
    apply toRat_injective
    have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 11) K) = algebraMap K (RatF (Fin 11) K) c := fun _ ↦ rfl
    have hmul : algebraMap K (RatF (Fin 11) K) (gdet h) *
          (algebraMap K (RatF (Fin 11) K) h.2.2.1 * toRat (X 5) + algebraMap K (RatF (Fin 11) K) h.2.2.2) ^ 2 =
        algebraMap K (RatF (Fin 11) K) (gdet h) *
          (algebraMap K (RatF (Fin 11) K) h.2.2.1 * toRat (X 6) + algebraMap K (RatF (Fin 11) K) h.2.2.2) ^ 2 := by
      linear_combination -heq
    simpa only [toRat_add, toRat_mul, map_pow, htoC] using mul_left_cancel₀ hd_ne hmul
  have hev : ∀ t : K, h.2.2.1 ^ 2 * t ^ 2 + 2 * h.2.2.1 * h.2.2.2 * t = 0 := fun t ↦ by
    have h1 := congrArg (MvPolynomial.eval (fun i : Fin 11 ↦ if i = 5 then t else 0)) hsq
    simp only [map_pow, map_add, map_mul, eval_C, eval_X, ite_true,
      show (6 : Fin 11) ≠ 5 by decide, ↓reduceIte] at h1
    linear_combination h1
  have h1 := hev 1; have h2 := hev (-1)
  have hsq0 : h.2.2.1 ^ 2 = 0 := by
    have h2ne : (2 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2ne; linear_combination h1 + h2
  exact eq_zero_of_pow_eq_zero hsq0

/-- `(A2)` + `(B1)` with affine `h` (`h.2.2.1 = 0`) is impossible via the scaling vector `e_A2`! -/
private theorem kill_A2_B1_of_affine [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    {a₁ a₀ c₁ c₀ t : K} (hdet0 : a₁ * c₀ - a₀ * c₁ ≠ 0)
    (hA : d.A = (C a₁ * X 0 + C a₀) * (X 4 - X 5 + X 6 + C t))
    (hB : d.B = C c₁ * X 0 + C c₀)
    {m h γ₇ : K × K × K × K} (hm : gdet m ≠ 0) (hh : gdet h ≠ 0) (hγ₇ : gdet γ₇ ≠ 0)
    {lam₇ : K} (hlam₇ : lam₇ ≠ 0) (hh3 : h.2.2.1 = 0)
    (hPsi : d.Psi = mobRat8 m (mobRat8 γ₇ (toRat (X 7)) +
      algebraMap K (RatF (Fin 8) K) lam₇ *
        (mobRat8 h (toRat (X 1)) - mobRat8 h (toRat (X 2)) + mobRat8 h (toRat (X 3))))) : False := by
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let v : Fin 7 → RatF (Fin 11) K := fun j ↦
    if j = 0 then
      -((algebraMap K _ a₁ * toRat (X 0) + algebraMap K _ a₀) *
        (algebraMap K _ c₁ * toRat (X 0) + algebraMap K _ c₀)) /
        algebraMap K _ (a₁ * c₀ - a₀ * c₁)
    else toRat (X (ParityPencilData.evenCoord7 j)) + algebraMap K _ t
  have hvX : ∀ i : Fin 11, i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 →
      evenDeriv v (toRat (X i)) = toRat (X i) + algebraMap K _ t := by
    intro i hi
    rw [evenDeriv_toRat_X, Fin.sum_univ_seven]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [v, ParityPencilData.evenCoord7]
  have hvX0 : evenDeriv v (toRat (X 0)) = v 0 := by
    rw [evenDeriv_toRat_X, Fin.sum_univ_seven]; simp [ParityPencilData.evenCoord7]
  have hv_ker : d.lowerJac.mulVec v = 0 := by
    ext ℓ
    rw [lowerJac_mulVec_eq_evenDeriv, lowerPhi_eq_of_even, hA, hB, Pi.zero_apply]
    have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 11) K) = algebraMap K (RatF (Fin 11) K) c := fun _ ↦ rfl
    have hf0 : faceMap ℓ 0 = 0 := by fin_cases ℓ <;> rfl
    simp only [map_add, map_sub, map_mul, rename_C, rename_X, hf0, toRat_add, toRat_sub, toRat_mul, htoC]
    rw [mul_div_right_comm, evenDeriv_mul]
    have hd_γ0 : evenDeriv v ((algebraMap K _ a₁ * toRat (X 0) + algebraMap K _ a₀) /
        (algebraMap K _ c₁ * toRat (X 0) + algebraMap K _ c₀)) =
        -((algebraMap K _ a₁ * toRat (X 0) + algebraMap K _ a₀) /
          (algebraMap K _ c₁ * toRat (X 0) + algebraMap K _ c₀)) := by
      have hdet_ne : algebraMap K (RatF (Fin 11) K) (a₁ * c₀ - a₀ * c₁) ≠ 0 :=
        (map_ne_zero (algebraMap K (RatF (Fin 11) K))).mpr hdet0
      have hc_ne : algebraMap K (RatF (Fin 11) K) c₁ * toRat (X 0) + algebraMap K (RatF (Fin 11) K) c₀ ≠ 0 :=
        mobDen11_X_ne_zero (h := (a₁, a₀, c₁, c₀)) hdet0 0
      simp only [evenDeriv_div, evenDeriv_add, evenDeriv_mul, evenDeriv_C, hvX0, v, ite_true,
        zero_mul, zero_add, add_zero]
      set A := algebraMap K (RatF (Fin 11) K) a₁ * toRat (X 0) + algebraMap K (RatF (Fin 11) K) a₀
      set B := algebraMap K (RatF (Fin 11) K) c₁ * toRat (X 0) + algebraMap K (RatF (Fin 11) K) c₀
      set D := algebraMap K (RatF (Fin 11) K) (a₁ * c₀ - a₀ * c₁)
      have hnum : algebraMap K (RatF (Fin 11) K) a₁ * (-(A * B) / D) * B -
          A * (algebraMap K (RatF (Fin 11) K) c₁ * (-(A * B) / D)) = -(A * B) := by
        apply mul_right_cancel₀ hdet_ne
        have h1 : -(A * B) / D * D = -(A * B) := div_mul_cancel₀ _ hdet_ne
        have hD_eq : D = algebraMap K (RatF (Fin 11) K) a₁ * algebraMap K (RatF (Fin 11) K) c₀ -
            algebraMap K (RatF (Fin 11) K) a₀ * algebraMap K (RatF (Fin 11) K) c₁ := by
          simp only [D, map_sub, map_mul]
        have hAB : algebraMap K (RatF (Fin 11) K) a₁ * B - algebraMap K (RatF (Fin 11) K) c₁ * A = D := by
          rw [hD_eq]; ring
        linear_combination (algebraMap K (RatF (Fin 11) K) a₁ * B - algebraMap K (RatF (Fin 11) K) c₁ * A) * h1 +
          (-(A * B)) * hAB
      rw [hnum, neg_div, sq, mul_div_mul_right _ _ hc_ne]
    have hd_U : evenDeriv v (toRat (X (faceMap ℓ 4)) - toRat (X (faceMap ℓ 5)) +
        toRat (X (faceMap ℓ 6)) + algebraMap K _ t) =
        toRat (X (faceMap ℓ 4)) - toRat (X (faceMap ℓ 5)) + toRat (X (faceMap ℓ 6)) + algebraMap K _ t := by
      simp only [evenDeriv_add, evenDeriv_sub, evenDeriv_C, add_zero]
      fin_cases ℓ <;>
        (simp only [faceMap]; rw [hvX _ (by decide), hvX _ (by decide), hvX _ (by decide)]; ring)
    rw [hd_γ0, hd_U]; ring
  obtain ⟨hu0, hu1, _⟩ := evenDeriv_upper_B1 d hirr hMA hvars hGA hm hh hγ₇ hlam₇ hPsi hv_ker
  have hh4_ne : h.2.2.2 ≠ 0 := fun h4 ↦ hh (by simp [gdet, hh3, h4])
  have hh1_ne : h.1 ≠ 0 := fun h1 ↦ hh (by simp [gdet, h1, hh3])
  have hd_h : ∀ i : Fin 11, i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 →
      evenDeriv v (mobRat11 h (toRat (X i))) =
        algebraMap K _ (h.1 / h.2.2.2) * (toRat (X i) + algebraMap K _ t) := by
    intro i hi
    rw [evenDeriv_mobRat11, hvX i hi, hh3]
    simp only [gdet, hh3, mul_zero, sub_zero, map_zero, zero_mul, zero_add, map_mul, map_div₀]
    have h4ne : algebraMap K (RatF (Fin 11) K) h.2.2.2 ≠ 0 := by simp [hh4_ne]
    field_simp [h4ne]
  simp only [evenDeriv_add, evenDeriv_sub, evenDeriv_mul, evenDeriv_C, zero_mul, zero_add] at hu0 hu1
  rw [hd_h 5 (by decide), hd_h 6 (by decide), hd_h 7 (by decide)] at hu0
  rw [hd_h 5 (by decide), hd_h 8 (by decide), hd_h 9 (by decide)] at hu1
  have hdiff : algebraMap K (RatF (Fin 11) K) (lam₇ * (h.1 / h.2.2.2)) *
      (-toRat (X 6) + toRat (X 7) + toRat (X 8) - toRat (X 9)) = 0 := by
    rw [map_mul]; linear_combination hu0 - hu1
  have hc_ne : algebraMap K (RatF (Fin 11) K) (lam₇ * (h.1 / h.2.2.2)) ≠ 0 := by
    simp [hlam₇, hh1_ne, hh4_ne]
  have hlin0 : -X 6 + X 7 + X 8 - X 9 = (0 : MvPolynomial (Fin 11) K) := toRat_injective (by
    have h0 := (mul_eq_zero.mp hdiff).resolve_left hc_ne
    simpa only [toRat_add, toRat_sub, map_neg, toRat_zero] using h0)
  have hev := congrArg (MvPolynomial.eval (fun i : Fin 11 ↦ if i = 7 then (1 : K) else 0)) hlin0
  simp at hev

/-- On `e₃' ∈ ker(d.lowerJac)`, `(B1)` is impossible! -/
private theorem kill_B1_of_vecE3' [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    {m h γ₇ : K × K × K × K} (hm : gdet m ≠ 0) (hh : gdet h ≠ 0) (hγ₇ : gdet γ₇ ≠ 0)
    {lam₇ : K} (hlam₇ : lam₇ ≠ 0)
    (hPsi : d.Psi = mobRat8 m (mobRat8 γ₇ (toRat (X 7)) +
      algebraMap K (RatF (Fin 8) K) lam₇ *
        (mobRat8 h (toRat (X 1)) - mobRat8 h (toRat (X 2)) + mobRat8 h (toRat (X 3)))))
    (hv : d.lowerJac.mulVec vecE3' = 0) : False := by
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨_, hu1, hu2⟩ := evenDeriv_upper_B1 d hirr hMA hvars hGA hm hh hγ₇ hlam₇ hPsi hv
  simp only [evenDeriv_add, evenDeriv_sub, evenDeriv_mul, evenDeriv_C, evenDeriv_vecE3'_mobRat11,
    zero_mul, zero_add] at hu1 hu2
  simp only [show (5 : Fin 11) = 5 ∨ (5 : Fin 11) = 6 ∨ (5 : Fin 11) = 7 by decide,
    show (6 : Fin 11) = 5 ∨ (6 : Fin 11) = 6 ∨ (6 : Fin 11) = 7 by decide,
    show ¬((8 : Fin 11) = 5 ∨ (8 : Fin 11) = 6 ∨ (8 : Fin 11) = 7) by decide,
    show ¬((9 : Fin 11) = 5 ∨ (9 : Fin 11) = 6 ∨ (9 : Fin 11) = 7) by decide,
    show ¬((10 : Fin 11) = 5 ∨ (10 : Fin 11) = 6 ∨ (10 : Fin 11) = 7) by decide,
    true_or, or_true, ↓reduceIte, sub_zero, add_zero] at hu1 hu2
  have heq : toRat (X 5) * mobDeriv11 h (toRat (X 5)) = toRat (X 6) * mobDeriv11 h (toRat (X 6)) := by
    apply mul_left_cancel₀ (by simp [hlam₇] : algebraMap K (RatF (Fin 11) K) lam₇ ≠ 0)
    linear_combination hu1 - hu2
  simp only [mobDeriv11] at heq
  have d5 := mobDen11_X_ne_zero hh 5; have d6 := mobDen11_X_ne_zero hh 6
  have hd_ne : algebraMap K (RatF (Fin 11) K) (gdet h) ≠ 0 := by simp [hh]
  rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff (pow_ne_zero 2 d5) (pow_ne_zero 2 d6)] at heq
  have hpoly : X 5 * (C h.2.2.1 * X 6 + C h.2.2.2) ^ 2 =
      (X 6 * (C h.2.2.1 * X 5 + C h.2.2.2) ^ 2 : MvPolynomial (Fin 11) K) := by
    apply toRat_injective
    have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 11) K) = algebraMap K (RatF (Fin 11) K) c := fun _ ↦ rfl
    have hmul : algebraMap K (RatF (Fin 11) K) (gdet h) *
          (toRat (X 5) * (algebraMap K (RatF (Fin 11) K) h.2.2.1 * toRat (X 6) + algebraMap K (RatF (Fin 11) K) h.2.2.2) ^ 2) =
        algebraMap K (RatF (Fin 11) K) (gdet h) *
          (toRat (X 6) * (algebraMap K (RatF (Fin 11) K) h.2.2.1 * toRat (X 5) + algebraMap K (RatF (Fin 11) K) h.2.2.2) ^ 2) := by
      linear_combination heq
    simpa only [toRat_add, toRat_mul, map_pow, htoC] using mul_left_cancel₀ hd_ne hmul
  have e1 := congrArg (MvPolynomial.eval (fun i : Fin 11 ↦ if i = 5 then (1 : K) else 0)) hpoly
  have e2 := congrArg (MvPolynomial.eval (fun i : Fin 11 ↦ if i = 5 then (1 : K) else if i = 6 then (2 : K) else 0)) hpoly
  simp at e1 e2
  have h4 : h.2.2.2 = 0 := e1
  rw [h4, add_zero] at e2
  have h3 : h.2.2.1 = 0 := by
    have hsq : h.2.2.1 ^ 2 = 0 := by
      have h2ne : (2 : K) ≠ 0 := by norm_num
      apply mul_left_cancel₀ h2ne; linear_combination e2
    exact eq_zero_of_pow_eq_zero hsq
  exact hh (by simp [gdet, h3, h4])

/-- On `e₃' ∈ ker(d.lowerJac)`, `(B2)` is impossible! -/
private theorem kill_B2_of_vecE3' [Infinite K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    {m h γ₇ : K × K × K × K} (hm : gdet m ≠ 0) (hh : gdet h ≠ 0) (hγ₇ : gdet γ₇ ≠ 0) (t₇ : K)
    (hPsi : d.Psi = mobRat8 m (mobRat8 γ₇ (toRat (X 7)) *
      (mobRat8 h (toRat (X 1)) - mobRat8 h (toRat (X 2)) + mobRat8 h (toRat (X 3)) +
        algebraMap K (RatF (Fin 8) K) t₇)))
    (hv : d.lowerJac.mulVec vecE3' = 0) : False := by
  obtain ⟨hu1, hu2⟩ := evenDeriv_upper_B2 d hirr hMA hvars hGA hm hh hγ₇ t₇ hPsi hv
  simp only [evenDeriv_mul, evenDeriv_add, evenDeriv_sub, evenDeriv_C, evenDeriv_vecE3'_mobRat11] at hu1 hu2
  have h1 : evenDeriv (vecE3' (K := K)) (mobRat11 γ₇ (solCoord P 15)) *
      (mobRat11 h (toRat (X 5)) - mobRat11 h (toRat (X 8)) + mobRat11 h (toRat (X 9)) + algebraMap K _ t₇) =
      -(mobRat11 γ₇ (solCoord P 15) * (toRat (X 5) * mobDeriv11 h (toRat (X 5)))) := by
    simp only [show (5 : Fin 11) = 5 ∨ (5 : Fin 11) = 6 ∨ (5 : Fin 11) = 7 by decide,
      show ¬((8 : Fin 11) = 5 ∨ (8 : Fin 11) = 6 ∨ (8 : Fin 11) = 7) by decide,
      show ¬((9 : Fin 11) = 5 ∨ (9 : Fin 11) = 6 ∨ (9 : Fin 11) = 7) by decide,
      true_or, or_true, ↓reduceIte] at hu1
    linear_combination hu1
  have h2 : evenDeriv (vecE3' (K := K)) (mobRat11 γ₇ (solCoord P 15)) *
      (mobRat11 h (toRat (X 6)) - mobRat11 h (toRat (X 8)) + mobRat11 h (toRat (X 10)) + algebraMap K _ t₇) =
      -(mobRat11 γ₇ (solCoord P 15) * (toRat (X 6) * mobDeriv11 h (toRat (X 6)))) := by
    simp only [show (6 : Fin 11) = 5 ∨ (6 : Fin 11) = 6 ∨ (6 : Fin 11) = 7 by decide,
      show ¬((8 : Fin 11) = 5 ∨ (8 : Fin 11) = 6 ∨ (8 : Fin 11) = 7) by decide,
      show ¬((10 : Fin 11) = 5 ∨ (10 : Fin 11) = 6 ∨ (10 : Fin 11) = 7) by decide,
      true_or, or_true, ↓reduceIte] at hu2
    linear_combination hu2
  have hg7_ne : mobRat11 γ₇ (solCoord P 15) ≠ 0 :=
    div_ne_zero (mobNum11_solCoord15_ne_zero hirr hMA hvars hGA hγ₇)
      (mobDen11_solCoord15_ne_zero hirr hMA hvars hGA hγ₇)
  have hX5_ne : toRat (X 5 : MvPolynomial (Fin 11) K) ≠ 0 := toRat_ne_zero_iff.mpr (X_ne_zero 5)
  have hmd5_ne : mobDeriv11 h (toRat (X 5)) ≠ 0 :=
    div_ne_zero (by simp [hh]) (pow_ne_zero 2 (mobDen11_X_ne_zero hh 5))
  have hD_ne : evenDeriv (vecE3' (K := K)) (mobRat11 γ₇ (solCoord P 15)) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at h1
    exact mul_ne_zero hg7_ne (mul_ne_zero hX5_ne hmd5_ne) (neg_eq_zero.mp h1.symm)
  have hcross : (toRat (X 5) * mobDeriv11 h (toRat (X 5))) *
      (mobRat11 h (toRat (X 6)) - mobRat11 h (toRat (X 8)) + mobRat11 h (toRat (X 10)) + algebraMap K _ t₇) =
      (toRat (X 6) * mobDeriv11 h (toRat (X 6))) *
      (mobRat11 h (toRat (X 5)) - mobRat11 h (toRat (X 8)) + mobRat11 h (toRat (X 9)) + algebraMap K _ t₇) := by
    apply mul_left_cancel₀ (mul_ne_zero hD_ne hg7_ne)
    linear_combination (toRat (X 5) * mobDeriv11 h (toRat (X 5))) * mobRat11 γ₇ (solCoord P 15) * h2 -
      (toRat (X 6) * mobDeriv11 h (toRat (X 6))) * mobRat11 γ₇ (solCoord P 15) * h1
  have hd10 := congrArg (pderivFrac 10) hcross
  have hpd10_X : ∀ i : Fin 11, i ≠ 10 → pderivFrac 10 (toRat (X i : MvPolynomial (Fin 11) K)) = 0 := fun i hi ↦ by
    rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hi, toRat_zero]
  have hpd10_mob : ∀ i : Fin 11, i ≠ 10 → pderivFrac 10 (mobRat11 h (toRat (X i))) = 0 := fun i hi ↦ by
    simp only [mobRat11, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hpd10_X i hi]; ring
  have hpd10_der : ∀ i : Fin 11, i ≠ 10 → pderivFrac 10 (mobDeriv11 h (toRat (X i))) = 0 := fun i hi ↦ by
    simp only [mobDeriv11, sq, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hpd10_X i hi]; ring
  have hpd10_10 : pderivFrac 10 (mobRat11 h (toRat (X 10))) = mobDeriv11 h (toRat (X 10)) := by
    simp only [mobRat11, mobDeriv11, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
      pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, gdet, map_sub, map_mul]; ring
  simp only [pderivFrac_mul, pderivFrac_add, pderivFrac_sub, pderivFrac_C,
    hpd10_X 5 (by decide), hpd10_X 6 (by decide),
    hpd10_mob 5 (by decide), hpd10_mob 6 (by decide), hpd10_mob 8 (by decide), hpd10_mob 9 (by decide),
    hpd10_der 5 (by decide), hpd10_der 6 (by decide), hpd10_10,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero] at hd10
  have hmd10_ne : mobDeriv11 h (toRat (X 10)) ≠ 0 :=
    div_ne_zero (by simp [hh]) (pow_ne_zero 2 (mobDen11_X_ne_zero hh 10))
  exact mul_ne_zero (mul_ne_zero hX5_ne hmd5_ne) hmd10_ne hd10

/-- On `e₃' ∈ ker(d.lowerJac)` and `(B3)`, `h(t) = κ t` or `κ / t`, i.e.,
`(h.2.1 = 0 ∧ h.2.2.1 = 0) ∨ (h.1 = 0 ∧ h.2.2.2 = 0)`! -/
private theorem monom_h_of_vecE3'_B3 [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    {m h γ₇ : K × K × K × K} (hm : gdet m ≠ 0) (hh : gdet h ≠ 0) (hγ₇ : gdet γ₇ ≠ 0)
    (hPsi : d.Psi = mobRat8 m (mobRat8 γ₇ (toRat (X 7)) *
      (mobRat8 h (toRat (X 1)) * mobRat8 h (toRat (X 3)) / mobRat8 h (toRat (X 2)))))
    (hv : d.lowerJac.mulVec vecE3' = 0) :
    (h.2.1 = 0 ∧ h.2.2.1 = 0) ∨ (h.1 = 0 ∧ h.2.2.2 = 0) := by
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨hu1, hu2⟩ := evenDeriv_upper_B3 d hirr hMA hvars hGA hm hh hγ₇ hPsi hv
  simp only [evenDeriv_mul, evenDeriv_div, evenDeriv_vecE3'_mobRat11] at hu1 hu2
  have h1 : evenDeriv (vecE3' (K := K)) (mobRat11 γ₇ (solCoord P 15)) * mobRat11 h (toRat (X 5)) =
      -(mobRat11 γ₇ (solCoord P 15) * (toRat (X 5) * mobDeriv11 h (toRat (X 5)))) := by
    simp only [show (5 : Fin 11) = 5 ∨ (5 : Fin 11) = 6 ∨ (5 : Fin 11) = 7 by decide,
      show ¬((8 : Fin 11) = 5 ∨ (8 : Fin 11) = 6 ∨ (8 : Fin 11) = 7) by decide,
      show ¬((9 : Fin 11) = 5 ∨ (9 : Fin 11) = 6 ∨ (9 : Fin 11) = 7) by decide,
      true_or, or_true, ↓reduceIte, zero_mul, mul_zero, add_zero, sub_zero] at hu1
    have h8 : mobRat11 h (toRat (X 8)) ≠ 0 := div_ne_zero (mobNum11_X_ne_zero hh 8) (mobDen11_X_ne_zero hh 8)
    have h9 : mobRat11 h (toRat (X 9)) ≠ 0 := div_ne_zero (mobNum11_X_ne_zero hh 9) (mobDen11_X_ne_zero hh 9)
    have hclear : (evenDeriv (vecE3' (K := K)) (mobRat11 γ₇ (solCoord P 15)) * mobRat11 h (toRat (X 5)) +
        mobRat11 γ₇ (solCoord P 15) * (toRat (X 5) * mobDeriv11 h (toRat (X 5)))) *
        mobRat11 h (toRat (X 9)) / mobRat11 h (toRat (X 8)) = 0 := by
      rw [← hu1]; field_simp [h8]
    have hnum := (div_eq_zero_iff.mp hclear).resolve_right h8
    have hsum := (mul_eq_zero.mp hnum).resolve_right h9
    linear_combination hsum
  have h2 : evenDeriv (vecE3' (K := K)) (mobRat11 γ₇ (solCoord P 15)) * mobRat11 h (toRat (X 6)) =
      -(mobRat11 γ₇ (solCoord P 15) * (toRat (X 6) * mobDeriv11 h (toRat (X 6)))) := by
    simp only [show (6 : Fin 11) = 5 ∨ (6 : Fin 11) = 6 ∨ (6 : Fin 11) = 7 by decide,
      show ¬((8 : Fin 11) = 5 ∨ (8 : Fin 11) = 6 ∨ (8 : Fin 11) = 7) by decide,
      show ¬((10 : Fin 11) = 5 ∨ (10 : Fin 11) = 6 ∨ (10 : Fin 11) = 7) by decide,
      true_or, or_true, ↓reduceIte, zero_mul, mul_zero, add_zero, sub_zero] at hu2
    have h8 : mobRat11 h (toRat (X 8)) ≠ 0 := div_ne_zero (mobNum11_X_ne_zero hh 8) (mobDen11_X_ne_zero hh 8)
    have h10 : mobRat11 h (toRat (X 10)) ≠ 0 := div_ne_zero (mobNum11_X_ne_zero hh 10) (mobDen11_X_ne_zero hh 10)
    have hclear : (evenDeriv (vecE3' (K := K)) (mobRat11 γ₇ (solCoord P 15)) * mobRat11 h (toRat (X 6)) +
        mobRat11 γ₇ (solCoord P 15) * (toRat (X 6) * mobDeriv11 h (toRat (X 6)))) *
        mobRat11 h (toRat (X 10)) / mobRat11 h (toRat (X 8)) = 0 := by
      rw [← hu2]; field_simp [h8]
    have hnum := (div_eq_zero_iff.mp hclear).resolve_right h8
    have hsum := (mul_eq_zero.mp hnum).resolve_right h10
    linear_combination hsum
  have hg7_ne : mobRat11 γ₇ (solCoord P 15) ≠ 0 :=
    div_ne_zero (mobNum11_solCoord15_ne_zero hirr hMA hvars hGA hγ₇)
      (mobDen11_solCoord15_ne_zero hirr hMA hvars hGA hγ₇)
  have hX5_ne : toRat (X 5 : MvPolynomial (Fin 11) K) ≠ 0 := toRat_ne_zero_iff.mpr (X_ne_zero 5)
  have hmd5_ne : mobDeriv11 h (toRat (X 5)) ≠ 0 :=
    div_ne_zero (by simp [hh]) (pow_ne_zero 2 (mobDen11_X_ne_zero hh 5))
  have hD_ne : evenDeriv (vecE3' (K := K)) (mobRat11 γ₇ (solCoord P 15)) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at h1
    exact mul_ne_zero hg7_ne (mul_ne_zero hX5_ne hmd5_ne) (neg_eq_zero.mp h1.symm)
  have hcross : (toRat (X 5) * mobDeriv11 h (toRat (X 5))) * mobRat11 h (toRat (X 6)) =
      (toRat (X 6) * mobDeriv11 h (toRat (X 6))) * mobRat11 h (toRat (X 5)) := by
    apply mul_left_cancel₀ (mul_ne_zero hD_ne hg7_ne)
    linear_combination (toRat (X 5) * mobDeriv11 h (toRat (X 5))) * mobRat11 γ₇ (solCoord P 15) * h2 -
      (toRat (X 6) * mobDeriv11 h (toRat (X 6))) * mobRat11 γ₇ (solCoord P 15) * h1
  have hpoly : X 5 * (C h.1 * X 6 + C h.2.1) * (C h.2.2.1 * X 6 + C h.2.2.2) =
      (X 6 * (C h.1 * X 5 + C h.2.1) * (C h.2.2.1 * X 5 + C h.2.2.2) : MvPolynomial (Fin 11) K) := by
    apply toRat_injective
    have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 11) K) = algebraMap K (RatF (Fin 11) K) c := fun _ ↦ rfl
    simp only [mobDeriv11, mobRat11] at hcross
    have d5 := mobDen11_X_ne_zero hh 5; have d6 := mobDen11_X_ne_zero hh 6
    have hd_ne : algebraMap K (RatF (Fin 11) K) (gdet h) ≠ 0 := (map_ne_zero _).mpr hh
    set D5 : RatF (Fin 11) K := algebraMap K (RatF (Fin 11) K) h.2.2.1 * toRat (X 5) + algebraMap K _ h.2.2.2
    set D6 : RatF (Fin 11) K := algebraMap K (RatF (Fin 11) K) h.2.2.1 * toRat (X 6) + algebraMap K _ h.2.2.2
    have hmul : algebraMap K (RatF (Fin 11) K) (gdet h) *
          (toRat (X 5) * (algebraMap K (RatF (Fin 11) K) h.1 * toRat (X 6) + algebraMap K (RatF (Fin 11) K) h.2.1) * D6) =
        algebraMap K (RatF (Fin 11) K) (gdet h) *
          (toRat (X 6) * (algebraMap K (RatF (Fin 11) K) h.1 * toRat (X 5) + algebraMap K (RatF (Fin 11) K) h.2.1) * D5) := by
      have h1 := congrArg ((D5 ^ 2 * D6 ^ 2) * ·) hcross
      have hL : (D5 ^ 2 * D6 ^ 2) * (toRat (X 5) * (algebraMap K _ (gdet h) / D5 ^ 2) *
          ((algebraMap K _ h.1 * toRat (X 6) + algebraMap K _ h.2.1) / D6)) =
          algebraMap K _ (gdet h) * (toRat (X 5) * (algebraMap K _ h.1 * toRat (X 6) + algebraMap K _ h.2.1) * D6) := by
        have h5 : D5 ^ 2 ≠ 0 := pow_ne_zero 2 d5
        field_simp [h5, d6]
      have hR : (D5 ^ 2 * D6 ^ 2) * (toRat (X 6) * (algebraMap K _ (gdet h) / D6 ^ 2) *
          ((algebraMap K _ h.1 * toRat (X 5) + algebraMap K _ h.2.1) / D5)) =
          algebraMap K _ (gdet h) * (toRat (X 6) * (algebraMap K _ h.1 * toRat (X 5) + algebraMap K _ h.2.1) * D5) := by
        have h6 : D6 ^ 2 ≠ 0 := pow_ne_zero 2 d6
        field_simp [d5, h6]
      rw [hL, hR] at h1; exact h1
    simpa only [D5, D6, toRat_mul, toRat_add, htoC] using mul_left_cancel₀ hd_ne hmul
  have e1 := congrArg (MvPolynomial.eval (fun i : Fin 11 ↦ if i = 5 then (1 : K) else 0)) hpoly
  have e2 := congrArg (MvPolynomial.eval (fun i : Fin 11 ↦ if i = 5 then (1 : K) else if i = 6 then (2 : K) else 0)) hpoly
  simp at e1 e2
  have h24 : h.2.1 * h.2.2.2 = 0 := mul_eq_zero.mpr e1
  have h13 : h.1 * h.2.2.1 = 0 := by
    have h2ne : (2 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2ne; linear_combination e2 + h24
  rcases mul_eq_zero.mp h24 with h20 | h40
  · rcases mul_eq_zero.mp h13 with h10 | h30
    · exact absurd (by simp [gdet, h10, h20]) hh
    · exact Or.inl ⟨h20, h30⟩
  · rcases mul_eq_zero.mp h13 with h10 | h30
    · exact Or.inr ⟨h10, h40⟩
    · exact absurd (by simp [gdet, h30, h40]) hh

/-! ## 3. Universal Slot-0 Pole Lemma (`not_ga_of_slot0_pole`) -/

/-- Substitute `X 0 ↦ C t₀` into a polynomial on `Fin 8`. -/
def evalSlot0_8 (t₀ : K) : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
  aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 0 (C t₀))

/-- Substitute `X 0 ↦ C t₀` into a polynomial on `Fin 11`. -/
def evalSlot0_11 (t₀ : K) : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
  aeval (update (X : Fin 11 → MvPolynomial (Fin 11) K) 0 (C t₀))

private theorem evalSlot0_11_rename_faceMap (t₀ : K) (ℓ : Fin 4) (Q : MvPolynomial (Fin 8) K) :
    evalSlot0_11 t₀ (rename (faceMap ℓ) Q) = rename (faceMap ℓ) (evalSlot0_8 t₀ Q) := by
  have hcomp : (evalSlot0_11 t₀).comp (rename (faceMap ℓ)) =
      (rename (faceMap ℓ)).comp (evalSlot0_8 t₀) := by
    apply MvPolynomial.algHom_ext
    intro s
    simp only [AlgHom.comp_apply, rename_X, evalSlot0_11, evalSlot0_8, aeval_X]
    by_cases hs0 : s = 0
    · subst hs0
      have hf0 : faceMap ℓ 0 = 0 := by fin_cases ℓ <;> rfl
      simp [hf0]
    · have hfn0 : faceMap ℓ s ≠ 0 := by fin_cases ℓ <;> fin_cases s <;> simp_all [faceMap]
      simp [hs0, hfn0]
  exact AlgHom.congr_fun hcomp Q

private theorem evalSlot0_8_eq_self_of_odd (t₀ : K) {Q : MvPolynomial (Fin 8) K}
    (hQv : Q.vars ⊆ oddSlots) : evalSlot0_8 t₀ Q = Q := by
  have h0n : (0 : Fin 8) ∉ Q.vars := fun h ↦ absurd (hQv h) (by decide)
  rw [evalSlot0_8]
  conv_rhs => rw [← aeval_X_left_apply Q]
  exact aeval_congr_vars fun s hs ↦ by simp [show s ≠ 0 from fun h ↦ h0n (h ▸ hs)]

private theorem evalSlot0_8_pderiv_of_ne (t₀ : K) {s : Fin 8} (hs : s ≠ 0) (Q : MvPolynomial (Fin 8) K) :
    evalSlot0_8 t₀ (pderiv s Q) = pderiv s (evalSlot0_8 t₀ Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [evalSlot0_8, pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply, map_add, ih]
    have hXi : evalSlot0_8 t₀ (X i) = if i = 0 then C t₀ else X i := by
      simp [evalSlot0_8, Function.update_apply]
    rw [hXi]
    by_cases hi0 : i = 0
    · subst hi0; simp [hs.symm, pderiv_C]
    · simp only [hi0, ↓reduceIte, pderiv_X, Pi.single_apply]
      by_cases his : i = s <;> simp [his]

private theorem evalSlot0_8_evalVarZero_seven (t₀ : K) (Q : MvPolynomial (Fin 8) K) :
    evalSlot0_8 t₀ (evalVarZero 7 Q) = evalVarZero 7 (evalSlot0_8 t₀ Q) := by
  have hcomp : (evalSlot0_8 t₀).comp (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0)) =
      (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0)).comp (evalSlot0_8 t₀) := by
    apply MvPolynomial.algHom_ext
    intro s
    simp only [AlgHom.comp_apply, evalSlot0_8, aeval_X]
    by_cases hs7 : s = 7
    · subst hs7; simp
    · by_cases hs0 : s = 0
      · subst hs0; simp
      · simp [hs7, hs0]
  exact AlgHom.congr_fun hcomp Q

private theorem homog_evalP_one [Infinite K] {A : Type*} [CommRing A] [Algebra K A]
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (f : Fin 8 → A) :
    homog (evalP P) f 1 = aeval f P := by
  have hgen : homog (evalP P) (X : Fin 8 → MvPolynomial (Fin 8) K) 1 = P := by
    apply MvPolynomial.funext
    intro z
    rw [eval_homog]
    simp only [eval_X, Pi.one_apply, map_one]
    exact homog_one (multiAffine_evalP hMA) z
  have h := congrArg (aeval f) hgen
  rw [map_homog] at h
  have h1 : (fun j ↦ aeval f (X j : MvPolynomial (Fin 8) K)) = f := funext fun j ↦ aeval_X f j
  have h2 : (fun j : Fin 8 ↦ aeval f ((1 : Fin 8 → MvPolynomial (Fin 8) K) j)) = 1 :=
    funext fun _ ↦ map_one _
  change homog (evalP P) (fun j ↦ aeval f (X j : MvPolynomial (Fin 8) K))
      (fun j ↦ aeval f ((1 : Fin 8 → MvPolynomial (Fin 8) K) j)) = aeval f P at h
  rwa [h1, h2] at h

private theorem homog_evalP_eq_prod_mul_aeval [Infinite K] {F : Type*} [Field F] [Algebra K F]
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (N D : Fin 8 → F) (hD : ∀ j, D j ≠ 0) :
    homog (evalP P) N D = (∏ j, D j) * aeval (fun j ↦ N j / D j) P := by
  have h := homog_mul (evalP P) D (fun j ↦ N j / D j) 1
  simp only [Pi.one_apply, mul_one, mul_div_cancel₀ _ (hD _)] at h
  rw [h, homog_evalP_one hMA]

private theorem homog_evalP_slot7_one_zero [Infinite K] {F : Type*} [Field F] [Algebra K F]
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (N D : Fin 8 → F)
    (hN7 : N 7 = 1) (hD7 : D 7 = 0) (hD : ∀ j ≠ 7, D j ≠ 0) :
    homog (evalP P) N D =
      (∏ j ∈ Finset.univ.erase (7 : Fin 8), D j) *
        aeval (fun j ↦ if j = 7 then 0 else N j / D j) (pderiv 7 P) := by
  have hupN : update N 7 1 = N := by ext j; by_cases hj : j = 7 <;> simp [hj, hN7]
  have hupD : update D 7 0 = D := by ext j; by_cases hj : j = 7 <;> simp [hj, hD7]
  conv_lhs => rw [← hupN, ← hupD, homog_update_seven]
  simp only [one_mul, zero_sub, neg_mul, ← sub_eq_add_neg]
  have hD1 : ∀ j, update D 7 1 j ≠ 0 := fun j ↦ by
    by_cases hj : j = 7
    · subst hj; simp
    · simp [hj, hD j hj]
  rw [homog_evalP_eq_prod_mul_aeval hMA _ _ hD1, homog_evalP_eq_prod_mul_aeval hMA _ _ hD1, ← mul_sub]
  have hprod : (∏ j : Fin 8, update D 7 1 j) = ∏ j ∈ Finset.univ.erase (7 : Fin 8), D j := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (7 : Fin 8)), Function.update_self, one_mul]
    refine Finset.prod_congr rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  rw [hprod]; congr 1
  have hP := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
  have h7p : (7 : Fin 8) ∉ (pderiv 7 P).vars := notMem_vars_pderiv_of_deg_le_one (hMA 7)
  have h7e : (7 : Fin 8) ∉ (evalVarZero 7 P).vars := notMem_vars_evalVarZero 7 P
  rw [show aeval (fun j ↦ update N 7 1 j / update D 7 1 j) P - aeval (fun j ↦ update N 7 0 j / update D 7 1 j) P =
      aeval (fun j ↦ update N 7 1 j / update D 7 1 j) (pderiv 7 P * X 7 + evalVarZero 7 P) -
      aeval (fun j ↦ update N 7 0 j / update D 7 1 j) (pderiv 7 P * X 7 + evalVarZero 7 P) by rw [← hP]]
  simp only [map_add, map_mul, aeval_X, Function.update_self, div_one, mul_one, zero_div, mul_zero, zero_add]
  have hp1 : aeval (fun j ↦ update N 7 1 j / update D 7 1 j) (pderiv 7 P) =
      aeval (fun j ↦ if j = 7 then 0 else N j / D j) (pderiv 7 P) :=
    aeval_congr_vars fun s hs ↦ by
      have hs7 : s ≠ 7 := fun h ↦ h7p (h ▸ hs)
      simp only [Function.update_of_ne hs7, if_neg hs7]
  have he : aeval (fun j ↦ update N 7 1 j / update D 7 1 j) (evalVarZero 7 P) =
      aeval (fun j ↦ update N 7 0 j / update D 7 1 j) (evalVarZero 7 P) :=
    aeval_congr_vars fun s hs ↦ by
      have hs7 : s ≠ 7 := fun h ↦ h7e (h ▸ hs)
      simp only [Function.update_of_ne hs7]
  rw [hp1, he]; ring

private theorem lowerB_eq_rename_evalVarZero7 [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (ℓ : Fin 4) :
    lowerB (evalP P) ℓ = rename (faceMap ℓ) (evalVarZero 7 P) := by
  apply MvPolynomial.funext; intro z
  rw [eval_lowerB (multiAffine_evalP hMA), eval_rename]
  have hcomp : eval (z ∘ faceMap ℓ) (evalVarZero 7 P) =
      eval (update (z ∘ faceMap ℓ) 7 0) P := by
    have halg : (aeval (z ∘ faceMap ℓ)).comp (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0)) =
        aeval (update (z ∘ faceMap ℓ) 7 0) := by
      apply MvPolynomial.algHom_ext; intro s
      simp only [AlgHom.comp_apply, aeval_X]
      by_cases hs : s = 7 <;> simp [hs]
    exact AlgHom.congr_fun halg P
  rw [hcomp]; congr 1
  fin_cases ℓ <;> ext j <;> fin_cases j <;>
    simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face, initialOfCoords, faceMap]

private theorem lowerA_eq_rename_pderiv7 [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (ℓ : Fin 4) :
    lowerA (evalP P) ℓ = rename (faceMap ℓ) (pderiv 7 P) := by
  apply MvPolynomial.funext; intro z
  rw [eval_lowerA (multiAffine_evalP hMA), slope, eval_rename]
  have hlf : ∀ c : K, update ((initialOfCoords z).lowerFace ℓ) 7 c = update (z ∘ faceMap ℓ) 7 c := fun c ↦ by
    fin_cases ℓ <;> ext j <;> fin_cases j <;>
      simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, face, initialOfCoords, faceMap]
  rw [hlf 1, hlf 0]
  have hP := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
  have h7p : (7 : Fin 8) ∉ (pderiv 7 P).vars := notMem_vars_pderiv_of_deg_le_one (hMA 7)
  have h7e : (7 : Fin 8) ∉ (evalVarZero 7 P).vars := notMem_vars_evalVarZero 7 P
  conv_lhs => rw [hP]
  simp only [evalP, map_add, map_mul, eval_X, Function.update_self, mul_one, mul_zero, zero_add]
  have hp1 : eval (update (z ∘ faceMap ℓ) 7 1) (pderiv 7 P) = eval (z ∘ faceMap ℓ) (pderiv 7 P) :=
    eval_congr_vars fun s hs ↦ by simp [show s ≠ 7 from fun h ↦ h7p (h ▸ hs)]
  have he : eval (update (z ∘ faceMap ℓ) 7 1) (evalVarZero 7 P) =
      eval (update (z ∘ faceMap ℓ) 7 0) (evalVarZero 7 P) :=
    eval_congr_vars fun s hs ↦ by simp [show s ≠ 7 from fun h ↦ h7e (h ▸ hs)]
  rw [hp1, he]; ring

set_option maxHeartbeats 1600000 in
/-- **Universal Slot-0 Pole Lemma (`not_ga_of_slot0_pole`)**:
If `P = A C_p - B D` is GA with `B|_{X₀=t₀} = 0`, `A|_{X₀=t₀} ≠ 0`, `pderiv 7 C_p ≠ 0`, and at the
lower-cube solution `y₀ ℓ = -(evalVarZero 7 C_p / pderiv 7 C_p)(lo_ℓ)` (which is free of `X₅..X₁₀`!)
the upper-cube denominators on `u = 0, 1`, `B(up₁)`, and the odd Wronskian `W₂(C_p, D)(up₁, T₁)`
are all nonzero, then `False`! -/
theorem not_ga_of_slot0_pole [Infinite K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hMA : PolyMA P) (hGA : GenericAgree (evalP P))
    (t₀ : K)
    (hB0 : evalSlot0_8 t₀ d.B = 0)
    (hA0 : evalSlot0_8 t₀ d.A ≠ 0)
    (hC1_ne : pderiv 7 d.C_p ≠ 0)
    (y₀ : Fin 4 → RatF (Fin 11) K)
    (hy₀ : ∀ ℓ : Fin 4, y₀ ℓ = -toRat (rename (faceMap ℓ) (evalVarZero 7 d.C_p)) /
      toRat (rename (faceMap ℓ) (pderiv 7 d.C_p)))
    (upC : Fin 4 → Fin 8 → RatF (Fin 11) K)
    (hupC : ∀ u : Fin 4, upC u = fun s ↦
      if h : s.val < 4 then toRat (X (rawIdx u ⟨s.val, h⟩))
      else if h' : s.val < 7 then y₀ (upperLow u ⟨s.val - 4, by omega⟩)
      else -aeval (fun r : Fin 8 ↦
          if hr : r.val < 4 then toRat (X (rawIdx u ⟨r.val, hr⟩))
          else if hr' : r.val < 7 then y₀ (upperLow u ⟨r.val - 4, by omega⟩)
          else 0) P /
        aeval (fun r : Fin 8 ↦
          if hr : r.val < 4 then toRat (X (rawIdx u ⟨r.val, hr⟩))
          else if hr' : r.val < 7 then y₀ (upperLow u ⟨r.val - 4, by omega⟩)
          else 0) (pderiv 7 P))
    (hAup0_ne : aeval (upC 0) (pderiv 7 P) ≠ 0)
    (hAup1_ne : aeval (upC 1) (pderiv 7 P) ≠ 0)
    (hBup1_ne : aeval (upC 1) d.B ≠ 0)
    (hW2_ne : aeval (upC 1) (d.C_p * pderiv 2 d.D - d.D * pderiv 2 d.C_p) ≠ 0) : False := by
  have hcr := crossPoly_eq_zero_of_genericAgree hMA hGA 0 1
  -- Specialize `crossPoly (evalP P) 0 1 = 0` at `X 0 ↦ C t₀` and embed in `RatF (Fin 11) K`!
  let φ : MvPolynomial (Fin 11) K →ₐ[K] RatF (Fin 11) K :=
    aeval (fun i : Fin 11 ↦ if i = 0 then algebraMap K (RatF (Fin 11) K) t₀ else toRat (X i))
  have hφ_eq : ∀ q : MvPolynomial (Fin 11) K, φ q = toRat (evalSlot0_11 t₀ q) := by
    have hcomp : φ = (IsScalarTower.toAlgHom K (MvPolynomial (Fin 11) K) (RatF (Fin 11) K)).comp (evalSlot0_11 t₀) := by
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, φ, evalSlot0_11, aeval_X, IsScalarTower.coe_toAlgHom']
      by_cases hi0 : i = 0
      · subst hi0; simp [Function.update_self]; rfl
      · simp [hi0]
    intro q; exact AlgHom.congr_fun hcomp q
  have hcr_φ : crossRep (evalP P) (fun i ↦ φ (X i))
      (fun ℓ ↦ -φ (lowerB (evalP P) ℓ)) (fun ℓ ↦ φ (lowerA (evalP P) ℓ)) 0 1 = 0 := by
    rw [← aeval_crossPoly, hcr, map_zero]
  -- Compute `φ (lowerA ℓ)` and `φ (lowerB ℓ)` via `P = A C_p - B D` and `evalSlot0_8 t₀ B = 0`!
  have hA7 : (7 : Fin 8) ∉ d.A.vars := fun h ↦ absurd (d.hA_vars h) (by decide)
  have hB7 : (7 : Fin 8) ∉ d.B.vars := fun h ↦ absurd (d.hB_vars h) (by decide)
  have hP_d7 : pderiv 7 P = d.A * pderiv 7 d.C_p - d.B * pderiv 7 d.D := by
    conv_lhs => rw [d.hP_eq]
    rw [map_sub, Derivation.leibniz, Derivation.leibniz,
      pderiv_eq_zero_of_notMem_vars hA7, pderiv_eq_zero_of_notMem_vars hB7]; simp
  have hev_self : ∀ Q : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ Q.vars → evalVarZero 7 Q = Q := fun Q hQ ↦ by
    rw [evalVarZero]; conv_rhs => rw [← aeval_X_left_apply Q]
    exact aeval_congr_vars fun s hs ↦ by simp [show s ≠ 7 from fun h ↦ hQ (h ▸ hs)]
  have hP_e0 : evalVarZero 7 P = d.A * evalVarZero 7 d.C_p - d.B * evalVarZero 7 d.D := by
    conv_lhs => rw [d.hP_eq]
    rw [evalVarZero, map_sub, map_mul, map_mul]
    have ha : evalVarZero 7 d.A = d.A := hev_self d.A hA7
    have hb : evalVarZero 7 d.B = d.B := hev_self d.B hB7
    exact congrArg₂ (· - ·) (congrArg (· * _) ha) (congrArg (· * _) hb)
  have hloA : ∀ ℓ : Fin 4, φ (lowerA (evalP P) ℓ) =
      toRat (rename (faceMap ℓ) (evalSlot0_8 t₀ d.A)) * toRat (rename (faceMap ℓ) (pderiv 7 d.C_p)) := fun ℓ ↦ by
    rw [hφ_eq, lowerA_eq_rename_pderiv7 hMA ℓ, evalSlot0_11_rename_faceMap, hP_d7,
      map_sub, map_mul, map_mul, hB0, zero_mul, sub_zero,
      evalSlot0_8_eq_self_of_odd t₀ ((vars_pderiv_subset 7 d.C_p).trans d.hC_vars),
      map_mul, toRat_mul]
  have hloB : ∀ ℓ : Fin 4, φ (lowerB (evalP P) ℓ) =
      toRat (rename (faceMap ℓ) (evalSlot0_8 t₀ d.A)) * toRat (rename (faceMap ℓ) (evalVarZero 7 d.C_p)) := fun ℓ ↦ by
    rw [hφ_eq, lowerB_eq_rename_evalVarZero7 hMA ℓ, evalSlot0_11_rename_faceMap, hP_e0,
      map_sub, map_mul, map_mul, hB0, zero_mul, sub_zero,
      evalSlot0_8_eq_self_of_odd t₀ ((vars_evalVarZero_subset 7 d.C_p).trans d.hC_vars),
      map_mul, toRat_mul]
  have hloInj_eq : ∀ (ℓ : Fin 4) (s : Fin 8), s ≠ 7 → loInj ℓ s = faceMap ℓ s := by decide
  have hloA_ne : ∀ ℓ : Fin 4, φ (lowerA (evalP P) ℓ) ≠ 0 := fun ℓ ↦ by
    rw [hloA ℓ]
    have hA0_7 : (7 : Fin 8) ∉ (evalSlot0_8 t₀ d.A).vars := by
      have hA_lin : evalSlot0_8 t₀ d.A = pderiv 0 d.A * C t₀ + evalVarZero 0 d.A := by
        have h1 := eq_pderiv_mul_X_add_of_deg_le_one (d.hA_MA 0)
        have h0p : (0 : Fin 8) ∉ (pderiv 0 d.A).vars := notMem_vars_pderiv_of_deg_le_one (d.hA_MA 0)
        have h0e : (0 : Fin 8) ∉ (evalVarZero 0 d.A).vars := notMem_vars_evalVarZero 0 d.A
        have hev0_self : ∀ Q : MvPolynomial (Fin 8) K, (0 : Fin 8) ∉ Q.vars → evalSlot0_8 t₀ Q = Q := fun Q hQ ↦ by
          rw [evalSlot0_8]; conv_rhs => rw [← aeval_X_left_apply Q]
          exact aeval_congr_vars fun s hs ↦ by simp [show s ≠ 0 from fun h ↦ hQ (h ▸ hs)]
        conv_lhs => rw [h1]
        rw [map_add, map_mul, hev0_self _ h0p, hev0_self _ h0e]
        simp [evalSlot0_8]
      rw [hA_lin]; classical
      intro h7
      have hsub : (pderiv 0 d.A * C t₀ + evalVarZero 0 d.A).vars ⊆ d.A.vars :=
        (vars_add_subset _ _).trans (union_subset
          ((vars_mul _ _).trans (union_subset (vars_pderiv_subset 0 d.A) (by simp)))
          (vars_evalVarZero_subset 0 d.A))
      exact hA7 (hsub h7)
    have hC1_7 : (7 : Fin 8) ∉ (pderiv 7 d.C_p).vars := notMem_vars_pderiv_of_deg_le_one (d.hC_MA 7)
    have hren : ∀ Q : MvPolynomial (Fin 8) K, Q ≠ 0 → (7 : Fin 8) ∉ Q.vars → rename (faceMap ℓ) Q ≠ 0 :=
      fun Q hQ h7Q h0 ↦ by
        have hlo : rename (loInj ℓ) Q = 0 := by
          rw [← h0, rename_eq_aeval, rename_eq_aeval]
          exact aeval_congr_vars fun s hs ↦ congrArg X (hloInj_eq ℓ s (fun h ↦ h7Q (h ▸ hs)))
        exact hQ (rename_injective (loInj ℓ) (loInj_injective ℓ) (hlo.trans (map_zero _).symm))
    exact mul_ne_zero (toRat_ne_zero_iff.mpr (hren _ hA0 hA0_7))
      (toRat_ne_zero_iff.mpr (hren _ hC1_ne hC1_7))
  have hlo_ratio : ∀ ℓ : Fin 4, -φ (lowerB (evalP P) ℓ) = y₀ ℓ * φ (lowerA (evalP P) ℓ) := fun ℓ ↦ by
    rw [hy₀ ℓ, hloB ℓ, hloA ℓ]
    have hA_ne : toRat (rename (faceMap ℓ) (evalSlot0_8 t₀ d.A)) ≠ 0 :=
      (mul_ne_zero_iff.mp (hloA ℓ ▸ hloA_ne ℓ)).1
    have hC1_l_ne : toRat (rename (faceMap ℓ) (pderiv 7 d.C_p)) ≠ 0 :=
      (mul_ne_zero_iff.mp (hloA ℓ ▸ hloA_ne ℓ)).2
    field_simp [hA_ne, hC1_l_ne]
  -- Now evaluate `upB u` and `upA u` using `hlo_ratio` and homogeneity!
  have hraw_ne0 : ∀ (u : Fin 4) (k : Fin 4), rawIdx u k ≠ 0 := by decide
  have hup_ratio : ∀ u : Fin 4,
      upB (evalP P) (fun i ↦ φ (X i)) (fun ℓ ↦ -φ (lowerB (evalP P) ℓ)) (fun ℓ ↦ φ (lowerA (evalP P) ℓ)) u =
        (∏ k : Fin 3, φ (lowerA (evalP P) (upperLow u k))) *
          aeval (fun r : Fin 8 ↦
            if hr : r.val < 4 then toRat (X (rawIdx u ⟨r.val, hr⟩))
            else if hr' : r.val < 7 then y₀ (upperLow u ⟨r.val - 4, by omega⟩)
            else 0) P ∧
      upA (evalP P) (fun i ↦ φ (X i)) (fun ℓ ↦ -φ (lowerB (evalP P) ℓ)) (fun ℓ ↦ φ (lowerA (evalP P) ℓ)) u =
        (∏ k : Fin 3, φ (lowerA (evalP P) (upperLow u k))) *
          aeval (fun r : Fin 8 ↦
            if hr : r.val < 4 then toRat (X (rawIdx u ⟨r.val, hr⟩))
            else if hr' : r.val < 7 then y₀ (upperLow u ⟨r.val - 4, by omega⟩)
            else 0) (pderiv 7 P) := by
    intro u
    have hD_prod : ∀ (c : RatF (Fin 11) K) (s : Fin 8), upD (fun ℓ ↦ φ (lowerA (evalP P) ℓ)) c u s =
        if h : s.val < 4 then 1
        else if h' : s.val < 7 then φ (lowerA (evalP P) (upperLow u ⟨s.val - 4, by omega⟩))
        else c := by
      intro c s; fin_cases s <;> simp [upD]
    have hN_val : ∀ (c : RatF (Fin 11) K) (s : Fin 8),
        upN (fun i ↦ φ (X i)) (fun ℓ ↦ -φ (lowerB (evalP P) ℓ)) c u s =
        if h : s.val < 4 then toRat (X (rawIdx u ⟨s.val, h⟩))
        else if h' : s.val < 7 then y₀ (upperLow u ⟨s.val - 4, by omega⟩) *
            φ (lowerA (evalP P) (upperLow u ⟨s.val - 4, by omega⟩))
        else c := by
      intro c s
      fin_cases s <;> simp [upN, φ, hraw_ne0, hlo_ratio]
    have hDne : ∀ k : Fin 3, φ (lowerA (evalP P) (upperLow u k)) ≠ 0 := fun k ↦ hloA_ne _
    have hprod_eq : (∏ s : Fin 8, (if h : s.val < 4 then (1 : RatF (Fin 11) K)
        else if h' : s.val < 7 then φ (lowerA (evalP P) (upperLow u ⟨s.val - 4, by omega⟩)) else 1)) =
        ∏ k : Fin 3, φ (lowerA (evalP P) (upperLow u k)) := by
      rw [Fin.prod_univ_eight, Fin.prod_univ_three]; simp
    have hprod_er : (∏ s ∈ Finset.univ.erase (7 : Fin 8), upD (fun ℓ ↦ φ (lowerA (evalP P) ℓ)) 0 u s) =
        ∏ k : Fin 3, φ (lowerA (evalP P) (upperLow u k)) := by
      have h1 : (∏ s ∈ Finset.univ.erase (7 : Fin 8), upD (fun ℓ ↦ φ (lowerA (evalP P) ℓ)) 0 u s) =
          (∏ s : Fin 8, if s = 7 then 1 else upD (fun ℓ ↦ φ (lowerA (evalP P) ℓ)) 0 u s) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (7 : Fin 8)), if_pos rfl, one_mul]
        refine Finset.prod_congr rfl fun s hs ↦ (if_neg (Finset.mem_erase.mp hs).1).symm
      rw [h1, Fin.prod_univ_eight, Fin.prod_univ_three]; simp [upD]
    constructor
    · simp only [upB]
      rw [homog_evalP_eq_prod_mul_aeval hMA _ _ (fun s ↦ by rw [hD_prod]; fin_cases s <;> simp [hDne])]
      simp only [hD_prod, hN_val, hprod_eq]
      congr 1; refine aeval_congr_vars fun s _ ↦ ?_
      fin_cases s <;> simp [hDne]
    · simp only [upA]
      rw [homog_evalP_slot7_one_zero hMA _ _ (by simp [upN]) (by simp [upD])
        (fun s hs ↦ by rw [hD_prod]; fin_cases s <;> simp_all [hDne]), hprod_er]
      congr 1; refine aeval_congr_vars fun s _ ↦ ?_
      simp only [hD_prod, hN_val]
      fin_cases s <;> simp [hDne]
  -- Deduce `T₀ = T₁` (`upC 0 7 = upC 1 7`)!
  have hT_eq : upC 0 7 = upC 1 7 := by
    have h0 := hup_ratio 0; have h1 := hup_ratio 1
    rw [crossRep, h0.1, h0.2, h1.1, h1.2] at hcr_φ
    have hP0_ne : (∏ k : Fin 3, φ (lowerA (evalP P) (upperLow 0 k))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ hloA_ne _
    have hP1_ne : (∏ k : Fin 3, φ (lowerA (evalP P) (upperLow 1 k))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ hloA_ne _
    have h7p : (7 : Fin 8) ∉ (pderiv 7 P).vars := notMem_vars_pderiv_of_deg_le_one (hMA 7)
    have hA0_eq : aeval (fun r : Fin 8 ↦
          if hr : r.val < 4 then toRat (X (rawIdx 0 ⟨r.val, hr⟩))
          else if hr' : r.val < 7 then y₀ (upperLow 0 ⟨r.val - 4, by omega⟩) else 0) (pderiv 7 P) =
        aeval (upC 0) (pderiv 7 P) :=
      aeval_congr_vars fun s hs ↦ by
        have hs7 : s ≠ 7 := fun h ↦ h7p (h ▸ hs)
        have h7 : s.val < 7 := by omega
        rw [hupC 0]; by_cases h4 : s.val < 4 <;> simp [h4, h7]
    have hA1_eq : aeval (fun r : Fin 8 ↦
          if hr : r.val < 4 then toRat (X (rawIdx 1 ⟨r.val, hr⟩))
          else if hr' : r.val < 7 then y₀ (upperLow 1 ⟨r.val - 4, by omega⟩) else 0) (pderiv 7 P) =
        aeval (upC 1) (pderiv 7 P) :=
      aeval_congr_vars fun s hs ↦ by
        have hs7 : s ≠ 7 := fun h ↦ h7p (h ▸ hs)
        have h7 : s.val < 7 := by omega
        rw [hupC 1]; by_cases h4 : s.val < 4 <;> simp [h4, h7]
    have hcross' :
        aeval (fun r : Fin 8 ↦ if hr : r.val < 4 then toRat (X (rawIdx 0 ⟨r.val, hr⟩))
          else if hr' : r.val < 7 then y₀ (upperLow 0 ⟨r.val - 4, by omega⟩) else 0) P *
        aeval (upC 1) (pderiv 7 P) =
        aeval (fun r : Fin 8 ↦ if hr : r.val < 4 then toRat (X (rawIdx 1 ⟨r.val, hr⟩))
          else if hr' : r.val < 7 then y₀ (upperLow 1 ⟨r.val - 4, by omega⟩) else 0) P *
        aeval (upC 0) (pderiv 7 P) := by
      rw [hA0_eq, hA1_eq] at hcr_φ
      apply mul_left_cancel₀ (mul_ne_zero hP0_ne hP1_ne)
      linear_combination hcr_φ
    rw [hupC 0, hupC 1]; dsimp only
    simp only [show ¬((7 : Fin 8).val < 4) by decide, show ¬((7 : Fin 8).val < 7) by decide, ↓reduceDIte]
    rw [hA0_eq, hA1_eq]
    field_simp [hAup0_ne, hAup1_ne]; linear_combination -hcross'
  -- Notice `pderivFrac 8 (y₀ ℓ) = 0` for ALL `ℓ : Fin 4` (since `C_p` has `vars ⊆ oddSlots` and
  -- `faceMap ℓ` maps `oddSlots \ {7} = {1, 2, 3}` into `{1, 2, 3, 4}`, NEVER `8`!)
  have hy₀_d8 : ∀ ℓ : Fin 4, pderivFrac 8 (y₀ ℓ) = 0 := fun ℓ ↦ by
    have h8not : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ oddSlots → (7 : Fin 8) ∉ Q.vars →
        (8 : Fin 11) ∉ (rename (faceMap ℓ) Q).vars := by
      intro Q hQv h7Q h8
      rcases Finset.mem_image.mp (vars_rename (faceMap ℓ) Q h8) with ⟨s, hs, hfs⟩
      have hso := hQv hs
      have hs7 : s ≠ 7 := fun h ↦ h7Q (h ▸ hs)
      have hs123 : s = 1 ∨ s = 2 ∨ s = 3 := by
        have : s ∈ ({1, 2, 3, 7} : Finset (Fin 8)) := hso; simp [hs7] at this; tauto
      rcases hs123 with rfl | rfl | rfl <;> fin_cases ℓ <;> simp [faceMap] at hfs
    rw [hy₀ ℓ, pderivFrac_div, pderivFrac_neg, pderivFrac_toRat, pderivFrac_toRat,
      pderiv_eq_zero_of_notMem_vars (h8not _ ((vars_evalVarZero_subset 7 d.C_p).trans d.hC_vars)
        (notMem_vars_evalVarZero 7 d.C_p)),
      pderiv_eq_zero_of_notMem_vars (h8not _ ((vars_pderiv_subset 7 d.C_p).trans d.hC_vars)
        (notMem_vars_pderiv_of_deg_le_one (d.hC_MA 7)))]
    simp
  -- Hence `pderivFrac 8 (upC 0 s) = 0` for all `s < 7`, so `pderivFrac 8 (upC 0 7) = 0`, so `pderivFrac 8 (upC 1 7) = 0`!
  have hup0_d8 : ∀ s : Fin 8, s ≠ 7 → pderivFrac 8 (upC 0 s) = 0 := by
    intro s hs7
    rw [hupC 0]; dsimp only
    by_cases h4 : s.val < 4
    · rw [dif_pos h4, pderivFrac_toRat, pderiv_X]
      have hs4 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by
        have : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 3 := by omega
        rcases this with h | h | h | h <;> [left; (right; left); (right; right; left); (right; right; right)] <;> exact Fin.ext h
      have hne : rawIdx 0 ⟨s.val, h4⟩ ≠ 8 := by rcases hs4 with rfl | rfl | rfl | rfl <;> decide +revert
      rw [Pi.single_eq_of_ne hne, toRat_zero]
    · have h7 : s.val < 7 := by omega
      rw [dif_neg h4, dif_pos h7]; exact hy₀_d8 _
  have hT0_d8 : pderivFrac 8 (upC 0 7) = 0 := by
    have hae : ∀ Q : MvPolynomial (Fin 8) K,
        pderivFrac 8 (aeval (fun r : Fin 8 ↦
          if hr : r.val < 4 then toRat (X (rawIdx 0 ⟨r.val, hr⟩))
          else if hr' : r.val < 7 then y₀ (upperLow 0 ⟨r.val - 4, by omega⟩) else 0) Q) = 0 := by
      intro Q; rw [pderivFrac_aeval]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hds : pderivFrac 8 (if hr : s.val < 4 then toRat (X (rawIdx 0 ⟨s.val, hr⟩))
          else if hr' : s.val < 7 then y₀ (upperLow 0 ⟨s.val - 4, by omega⟩) else 0) = 0 := by
        by_cases h4 : s.val < 4
        · rw [dif_pos h4, pderivFrac_toRat, pderiv_X]
          have hs4 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by
            have : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 3 := by omega
            rcases this with h | h | h | h <;> [left; (right; left); (right; right; left); (right; right; right)] <;> exact Fin.ext h
          have hne : rawIdx 0 ⟨s.val, h4⟩ ≠ 8 := by rcases hs4 with rfl | rfl | rfl | rfl <;> decide +revert
          rw [Pi.single_eq_of_ne hne, toRat_zero]
        · by_cases h7 : s.val < 7
          · rw [dif_neg h4, dif_pos h7]; exact hy₀_d8 _
          · rw [dif_neg h4, dif_neg h7, pderivFrac_zero]
      rw [hds, mul_zero]
    rw [hupC 0]
    simp only [show ¬((7 : Fin 8).val < 4) by decide, show ¬((7 : Fin 8).val < 7) by decide, ↓reduceDIte]
    rw [pderivFrac_div, pderivFrac_neg, hae P, hae (pderiv 7 P)]; simp
  have hT1_d8 : pderivFrac 8 (upC 1 7) = 0 := by rw [← hT_eq]; exact hT0_d8
  -- Compute `aeval (upC 1) P = 0`, then apply `pderivFrac 8` to `aeval (upC 1) P = 0`!
  have hP_up1 : aeval (upC 1) P = 0 := by
    conv_lhs => rw [eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)]
    simp only [map_add, map_mul, aeval_X]
    have h7p : (7 : Fin 8) ∉ (pderiv 7 P).vars := notMem_vars_pderiv_of_deg_le_one (hMA 7)
    have h7e : (7 : Fin 8) ∉ (evalVarZero 7 P).vars := notMem_vars_evalVarZero 7 P
    let f1 : Fin 8 → RatF (Fin 11) K := fun r ↦
      if hr : r.val < 4 then toRat (X (rawIdx 1 ⟨r.val, hr⟩))
      else if hr' : r.val < 7 then y₀ (upperLow 1 ⟨r.val - 4, by omega⟩) else 0
    have he1 : aeval (upC 1) (evalVarZero 7 P) = aeval f1 P := by
      have h0 : aeval f1 (evalVarZero 7 P) = aeval f1 P := by
        have hcomp : (aeval f1).comp (aeval (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0)) = aeval f1 := by
          apply MvPolynomial.algHom_ext; intro s
          by_cases hs7 : s = 7
          · subst hs7; simp [f1]
          · simp [hs7]
        exact AlgHom.congr_fun hcomp P
      rw [← h0]; refine aeval_congr_vars fun s hs ↦ ?_
      have hs7 : s ≠ 7 := fun h ↦ h7e (h ▸ hs)
      have h7 : s.val < 7 := by omega
      rw [hupC 1]; by_cases h4 : s.val < 4 <;> simp [f1, h4, h7]
    have ha1 : aeval (upC 1) (pderiv 7 P) = aeval f1 (pderiv 7 P) :=
      aeval_congr_vars fun s hs ↦ by
        have hs7 : s ≠ 7 := fun h ↦ h7p (h ▸ hs)
        have h7 : s.val < 7 := by omega
        rw [hupC 1]; by_cases h4 : s.val < 4 <;> simp [f1, h4, h7]
    have hup1_7 : upC 1 7 = -aeval f1 P / aeval f1 (pderiv 7 P) := by
      rw [hupC 1]; simp only [show ¬((7 : Fin 8).val < 4) by decide, show ¬((7 : Fin 8).val < 7) by decide, ↓reduceDIte]; rfl
    rw [he1, ha1, hup1_7]
    have hA1' : aeval f1 (pderiv 7 P) ≠ 0 := ha1 ▸ hAup1_ne
    field_simp [hA1']; ring
  -- Look at `pderivFrac 8 (upC 1 s)`: it is `1` ONLY at `s = 2` (`rawIdx 1 2 = 8`) and `0` everywhere else!
  have hup1_d8 : ∀ s : Fin 8, pderivFrac 8 (upC 1 s) = if s = 2 then 1 else 0 := fun s ↦ by
    fin_cases s
    · rw [hupC 1]; simp [rawIdx, pderivFrac_toRat, pderiv_X]
    · rw [hupC 1]; simp [rawIdx, pderivFrac_toRat, pderiv_X]
    · rw [hupC 1]; simp [rawIdx, pderivFrac_toRat, pderiv_X]
    · rw [hupC 1]; simp [rawIdx, pderivFrac_toRat, pderiv_X]
    · rw [hupC 1]; simp [hy₀_d8]
    · rw [hupC 1]; simp [hy₀_d8]
    · rw [hupC 1]; simp [hy₀_d8]
    · simpa using hT1_d8
  -- Therefore `pderivFrac 8 (aeval (upC 1) Q) = aeval (upC 1) (pderiv 2 Q)` for EVERY `Q`!
  have hd8_up1 : ∀ Q : MvPolynomial (Fin 8) K,
      pderivFrac 8 (aeval (upC 1) Q) = aeval (upC 1) (pderiv 2 Q) := fun Q ↦ by
    rw [pderivFrac_aeval, Finset.sum_eq_single 2]
    · rw [hup1_d8 2, if_pos rfl, mul_one]
    · intro s _ hs2; rw [hup1_d8 s, if_neg hs2, mul_zero]
    · intro h; exact absurd (mem_univ 2) h
  -- Differentiate `aeval (upC 1) (A C_p - B D) = 0` wrt `X 8`:
  have h2_A : pderiv 2 d.A = 0 := pderiv_eq_zero_of_notMem_vars (fun h ↦ absurd (d.hA_vars h) (by decide))
  have h2_B : pderiv 2 d.B = 0 := pderiv_eq_zero_of_notMem_vars (fun h ↦ absurd (d.hB_vars h) (by decide))
  have hP2 : aeval (upC 1) (d.A * pderiv 2 d.C_p - d.B * pderiv 2 d.D) = 0 := by
    have h := congrArg (pderivFrac 8) hP_up1
    rw [pderivFrac_zero, hd8_up1, d.hP_eq, map_sub, Derivation.leibniz, Derivation.leibniz,
      h2_A, h2_B] at h
    simpa using h
  -- Combine `A C_p - B D = 0` and `A ∂₂ C_p - B ∂₂ D = 0` at `upC 1` to get `B * (C_p ∂₂ D - D ∂₂ C_p) = 0`!
  rw [d.hP_eq, map_sub, map_mul, map_mul] at hP_up1
  simp only [map_sub, map_mul] at hP2 hW2_ne
  apply hW2_ne
  apply mul_left_cancel₀ hBup1_ne
  linear_combination aeval (upC 1) (pderiv 2 d.C_p) * hP_up1 - aeval (upC 1) d.C_p * hP2

/-! ## 4. Thm 6.4 (`irrClass_of_A1_B1`, `irrClass_of_A3_B3`) and Case 0 Master Theorem -/

set_option maxHeartbeats 2400000 in
/-- Key reduction lemma for `(A1, B1)`: in `(A1, B1)` form, `c₁ = 0` ALWAYS! -/
private theorem c1_eq_zero_of_A1_B1 [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    {a₁ a₀ c₁ c₀ lam : K} (hdet0 : a₁ * c₀ - a₀ * c₁ ≠ 0) (hlam : lam ≠ 0)
    (hA : d.A = (C a₁ * X 0 + C a₀) + C lam * (C c₁ * X 0 + C c₀) * (X 4 - X 5 + X 6))
    (hB : d.B = C c₁ * X 0 + C c₀)
    {m γ₇ : K × K × K × K} (hm : gdet m ≠ 0) (hγ₇ : gdet γ₇ ≠ 0)
    {s₇ : K} (hs₇ : s₇ ≠ 0)
    (κ : K) (hκ : κ ≠ 0)
    (hC_eq : C m.2.2.1 * ((C γ₇.1 * X 7 + C γ₇.2.1) + C s₇ * (C γ₇.2.2.1 * X 7 + C γ₇.2.2.2) * (X 1 - X 2 + X 3)) +
        C m.2.2.2 * (C γ₇.2.2.1 * X 7 + C γ₇.2.2.2) = C κ * d.C_p)
    (hD_eq : C m.1 * ((C γ₇.1 * X 7 + C γ₇.2.1) + C s₇ * (C γ₇.2.2.1 * X 7 + C γ₇.2.2.2) * (X 1 - X 2 + X 3)) +
        C m.2.1 * (C γ₇.2.2.1 * X 7 + C γ₇.2.2.2) = C κ * d.D) : c₁ = 0 := by
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let Uo : MvPolynomial (Fin 8) K := X 1 - X 2 + X 3
  let N₀ : MvPolynomial (Fin 8) K := (C γ₇.1 * X 7 + C γ₇.2.1) + C s₇ * (C γ₇.2.2.1 * X 7 + C γ₇.2.2.2) * Uo
  let E₀ : MvPolynomial (Fin 8) K := C γ₇.2.2.1 * X 7 + C γ₇.2.2.2
  by_contra hc1
  by_cases hC7 : pderiv 7 d.C_p ≠ 0
  · -- Use `not_ga_of_slot0_pole` at `t₀ = -c₀ / c₁`!
    let t₀ : K := -c₀ / c₁
    have hB0 : evalSlot0_8 t₀ d.B = 0 := by
      rw [hB, evalSlot0_8, map_add, map_mul, aeval_C, aeval_C, aeval_X, Function.update_self]
      simp only [MvPolynomial.algebraMap_eq, ← map_mul, ← map_add, t₀]
      have : c₁ * (-c₀ / c₁) + c₀ = 0 := by field_simp [hc1]; ring
      rw [this, map_zero]
    have hA0 : evalSlot0_8 t₀ d.A ≠ 0 := by
      rw [hA, evalSlot0_8]
      have heq : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 0 (C t₀))
          ((C a₁ * X 0 + C a₀) + C lam * (C c₁ * X 0 + C c₀) * (X 4 - X 5 + X 6)) =
          C (a₁ * t₀ + a₀) := by
        simp only [map_add, map_sub, map_mul, aeval_C, aeval_X, Function.update_self,
          MvPolynomial.algebraMap_eq, show (4 : Fin 8) ≠ 0 by decide, show (5 : Fin 8) ≠ 0 by decide,
          show (6 : Fin 8) ≠ 0 by decide, Function.update_of_ne]
        have h1 : C c₁ * C t₀ + C c₀ = (0 : MvPolynomial (Fin 8) K) := by
          rw [← map_mul, ← map_add]; simp only [t₀]
          have : c₁ * (-c₀ / c₁) + c₀ = 0 := by field_simp [hc1]; ring
          rw [this, map_zero]
        rw [h1, mul_zero, zero_mul, add_zero, ← map_mul, ← map_add]
      rw [heq]; refine C_ne_zero.mpr fun h0 ↦ hdet0 ?_
      have h1 : a₁ * (-c₀ / c₁) + a₀ = 0 := h0
      apply mul_left_cancel₀ (inv_ne_zero hc1); field_simp [hc1] at h1 ⊢; linear_combination -h1
    let y₀ : Fin 4 → RatF (Fin 11) K := fun ℓ ↦
      -toRat (rename (faceMap ℓ) (evalVarZero 7 d.C_p)) / toRat (rename (faceMap ℓ) (pderiv 7 d.C_p))
    let upC : Fin 4 → Fin 8 → RatF (Fin 11) K := fun u s ↦
      if h : s.val < 4 then toRat (X (rawIdx u ⟨s.val, h⟩))
      else if h' : s.val < 7 then y₀ (upperLow u ⟨s.val - 4, by omega⟩)
      else -aeval (fun r : Fin 8 ↦
          if hr : r.val < 4 then toRat (X (rawIdx u ⟨r.val, hr⟩))
          else if hr' : r.val < 7 then y₀ (upperLow u ⟨r.val - 4, by omega⟩) else 0) P /
        aeval (fun r : Fin 8 ↦
          if hr : r.val < 4 then toRat (X (rawIdx u ⟨r.val, hr⟩))
          else if hr' : r.val < 7 then y₀ (upperLow u ⟨r.val - 4, by omega⟩) else 0) (pderiv 7 P)
    have hB_up : ∀ u : Fin 4, aeval (upC u) d.B ≠ 0 := fun u ↦ by
      rw [hB, map_add, map_mul, aeval_C, aeval_C, aeval_X]
      have h0 : upC u 0 = toRat (X (rawIdx u 0)) := by simp [upC]
      rw [h0]
      exact mobDen11_X_ne_zero (h := (a₁, a₀, c₁, c₀)) hdet0 (rawIdx u 0)
    -- Compute `y₀ ℓ` explicitly as a Möbius function of `u_ℓ := Uo(lo_ℓ)`:
    let pC1 : MvPolynomial (Fin 8) K := C (m.2.2.1 * γ₇.1 + m.2.2.2 * γ₇.2.2.1) + C (m.2.2.1 * s₇ * γ₇.2.2.1) * Uo
    let pC0 : MvPolynomial (Fin 8) K := C (m.2.2.1 * γ₇.2.1 + m.2.2.2 * γ₇.2.2.2) + C (m.2.2.1 * s₇ * γ₇.2.2.2) * Uo
    have hpC1_eq : C κ * pderiv 7 d.C_p = pC1 := by
      have := congrArg (pderiv 7) hC_eq
      simp only [pC1, Uo, map_add, map_sub, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X,
        Pi.single_apply, show (1 : Fin 8) ≠ 7 by decide, show (2 : Fin 8) ≠ 7 by decide,
        show (3 : Fin 8) ≠ 7 by decide, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add,
        sub_self, map_mul] at this ⊢
      linear_combination -this
    have hpC0_eq : C κ * evalVarZero 7 d.C_p = pC0 := by
      have := congrArg (evalVarZero 7) hC_eq
      simp only [pC0, Uo, evalVarZero, map_add, map_sub, map_mul, aeval_C, aeval_X,
        Function.update_self, Function.update_of_ne (show (1 : Fin 8) ≠ 7 by decide),
        Function.update_of_ne (show (2 : Fin 8) ≠ 7 by decide),
        Function.update_of_ne (show (3 : Fin 8) ≠ 7 by decide),
        MvPolynomial.algebraMap_eq, mul_zero, zero_add] at this ⊢
      linear_combination -this
    have hy₀_mob : ∀ ℓ : Fin 4, y₀ ℓ =
        -(algebraMap K _ (m.2.2.1 * γ₇.2.1 + m.2.2.2 * γ₇.2.2.2) +
          algebraMap K _ (m.2.2.1 * s₇ * γ₇.2.2.2) * toRat (rename (faceMap ℓ) Uo)) /
        (algebraMap K _ (m.2.2.1 * γ₇.1 + m.2.2.2 * γ₇.2.2.1) +
          algebraMap K _ (m.2.2.1 * s₇ * γ₇.2.2.1) * toRat (rename (faceMap ℓ) Uo)) := fun ℓ ↦ by
      have h1 : rename (faceMap ℓ) pC1 = C κ * rename (faceMap ℓ) (pderiv 7 d.C_p) := by
        rw [← hpC1_eq, map_mul, rename_C]
      have h0 : rename (faceMap ℓ) pC0 = C κ * rename (faceMap ℓ) (evalVarZero 7 d.C_p) := by
        rw [← hpC0_eq, map_mul, rename_C]
      have hκ_ne : algebraMap K (RatF (Fin 11) K) κ ≠ 0 := by simp [hκ]
      have hren_eq : y₀ ℓ = -toRat (rename (faceMap ℓ) pC0) / toRat (rename (faceMap ℓ) pC1) := by
        rw [h0, h1, toRat_mul, toRat_mul]
        change _ = -(algebraMap K _ κ * _) / (algebraMap K _ κ * _)
        rw [← mul_neg, mul_div_mul_left _ _ hκ_ne]
      rw [hren_eq]
      simp only [pC0, pC1, map_add, map_mul, rename_C, toRat_add, toRat_mul]; rfl
    -- Core non-cancellation lemma: for `u ∈ {0, 1}` and `(r₁, r₂) ≠ (0, 0)`, `r₁ A(upC u) + r₂ B(upC u) ≠ 0`!
    have hlin_comb_ne : ∀ (u : Fin 4), u = 0 ∨ u = 1 → ∀ (r₁ r₂ : K), (r₁ ≠ 0 ∨ r₂ ≠ 0) →
        algebraMap K (RatF (Fin 11) K) r₁ * aeval (upC u) d.A +
          algebraMap K (RatF (Fin 11) K) r₂ * aeval (upC u) d.B ≠ 0 := by
      intro u hu r₁ r₂ hr hcomb
      by_cases hr1 : r₁ = 0
      · have hr2 : r₂ ≠ 0 := hr.resolve_left (not_not.mpr hr1)
        rw [hr1, map_zero, zero_mul, zero_add] at hcomb
        exact mul_ne_zero (by simp [hr2]) (hB_up u) hcomb
      · -- Divide by `r₁ * B(upC u)`: `(a₁ x_{u+1} + a₀)/(c₁ x_{u+1} + c₀) + r₂/r₁ + lam * (y₀ a - y₀ b + y₀ c) = 0`!
        let xu : Fin 11 := rawIdx u 0
        have hxu_eq : upC u 0 = toRat (X xu) := by simp [upC, xu]
        have hAu_eq : aeval (upC u) d.A =
            (algebraMap K _ a₁ * toRat (X xu) + algebraMap K _ a₀) +
            algebraMap K _ lam * aeval (upC u) d.B *
              (y₀ (upperLow u 0) - y₀ (upperLow u 1) + y₀ (upperLow u 2)) := by
          rw [hA, ← hB]
          simp only [map_add, map_sub, map_mul, aeval_C, aeval_X, hxu_eq]
          have h4 : upC u 4 = y₀ (upperLow u 0) := by simp [upC]
          have h5 : upC u 5 = y₀ (upperLow u 1) := by simp [upC]
          have h6 : upC u 6 = y₀ (upperLow u 2) := by simp [upC]
          rw [h4, h5, h6]
        have hBu_eq : aeval (upC u) d.B = algebraMap K _ c₁ * toRat (X xu) + algebraMap K _ c₀ := by
          rw [hB]; simp only [map_add, map_mul, aeval_C, aeval_X, hxu_eq]
        have hrel : (algebraMap K _ a₁ * toRat (X xu) + algebraMap K _ a₀) /
              (algebraMap K _ c₁ * toRat (X xu) + algebraMap K _ c₀) +
            algebraMap K _ (r₂ / r₁) +
            algebraMap K _ lam * (y₀ (upperLow u 0) - y₀ (upperLow u 1) + y₀ (upperLow u 2)) = 0 := by
          rw [hAu_eq] at hcomb
          have hr1' : algebraMap K (RatF (Fin 11) K) r₁ ≠ 0 := by simp [hr1]
          have hB' : aeval (upC u) d.B ≠ 0 := hB_up u
          rw [← hBu_eq, map_div₀]
          field_simp [hr1', hB']
          linear_combination hcomb
        -- Split on whether `m.2.2.1 * γ₇.2.2.1 = 0`!
        by_cases hmg : m.2.2.1 * γ₇.2.2.1 = 0
        · -- `y₀ ℓ` is AFFINE in `Uo(lo_ℓ)`, so `y₀_0 - y₀_1 + y₀_2 = α * x_{u+1} + β`!
          have hden_const : m.2.2.1 * γ₇.1 + m.2.2.2 * γ₇.2.2.1 ≠ 0 := by
            intro h0; apply hC7
            have h1 : pC1 = 0 := by
              simp only [pC1, show m.2.2.1 * s₇ * γ₇.2.2.1 = s₇ * (m.2.2.1 * γ₇.2.2.1) by ring, hmg, h0]
              simp
            rw [h1] at hpC1_eq
            exact (mul_eq_zero.mp hpC1_eq).resolve_left (C_ne_zero.mpr hκ)
          let α : K := -(m.2.2.1 * s₇ * γ₇.2.2.2) / (m.2.2.1 * γ₇.1 + m.2.2.2 * γ₇.2.2.1)
          let β : K := -(m.2.2.1 * γ₇.2.1 + m.2.2.2 * γ₇.2.2.2) / (m.2.2.1 * γ₇.1 + m.2.2.2 * γ₇.2.2.1)
          have hy_aff : ∀ ℓ : Fin 4, y₀ ℓ =
              algebraMap K _ β + algebraMap K _ α * toRat (rename (faceMap ℓ) Uo) := fun ℓ ↦ by
            rw [hy₀_mob ℓ, show m.2.2.1 * s₇ * γ₇.2.2.1 = s₇ * (m.2.2.1 * γ₇.2.2.1) by ring, hmg]
            simp only [α, β, mul_zero, map_zero, zero_mul, add_zero, map_div₀, map_neg]
            have hd : algebraMap K (RatF (Fin 11) K) (m.2.2.1 * γ₇.1 + m.2.2.2 * γ₇.2.2.1) ≠ 0 :=
              (map_ne_zero _).mpr hden_const
            field_simp [hd]; ring
          have hsum_Uo : toRat (rename (faceMap (upperLow u 0)) Uo) -
              toRat (rename (faceMap (upperLow u 1)) Uo) +
              toRat (rename (faceMap (upperLow u 2)) Uo) = toRat (X xu) := by
            rcases hu with rfl | rfl <;>
              (simp only [Uo, xu, rawIdx, upperLow, faceMap, map_add, map_sub, rename_X,
                toRat_add, toRat_sub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)
          have hsum_y : y₀ (upperLow u 0) - y₀ (upperLow u 1) + y₀ (upperLow u 2) =
              algebraMap K _ β + algebraMap K _ α * toRat (X xu) := by
            rw [hy_aff, hy_aff, hy_aff]
            linear_combination algebraMap K (RatF (Fin 11) K) α * hsum_Uo
          rw [hsum_y] at hrel
          have hden_ne : algebraMap K (RatF (Fin 11) K) c₁ * toRat (X xu) + algebraMap K (RatF (Fin 11) K) c₀ ≠ 0 := by
            rw [← hBu_eq]; exact hB_up u
          have hrel' : (algebraMap K (RatF (Fin 11) K) a₁ * toRat (X xu) + algebraMap K _ a₀) +
              (algebraMap K _ c₁ * toRat (X xu) + algebraMap K _ c₀) *
                (algebraMap K _ (r₂ / r₁ + lam * β) + algebraMap K _ (lam * α) * toRat (X xu)) = 0 := by
            have h1 := congrArg ((algebraMap K (RatF (Fin 11) K) c₁ * toRat (X xu) + algebraMap K _ c₀) * ·) hrel
            rw [mul_zero, mul_add, mul_add, mul_div_cancel₀ _ hden_ne] at h1
            simp only [map_add, map_mul]
            linear_combination h1
          have hpoly : (C a₁ * X xu + C a₀) + (C c₁ * X xu + C c₀) *
              (C (r₂ / r₁ + lam * β) + C (lam * α) * X xu) = (0 : MvPolynomial (Fin 11) K) := by
            apply toRat_injective
            have htoC11 : ∀ c : K, toRat (C c : MvPolynomial (Fin 11) K) = algebraMap K (RatF (Fin 11) K) c := fun _ ↦ rfl
            simp only [toRat_add, toRat_mul, toRat_zero, htoC11]
            exact hrel'
          have hev := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ t₀)) hpoly
          simp only [map_add, map_mul, eval_C, eval_X, map_zero] at hev
          have hc_zero : c₁ * t₀ + c₀ = 0 := by simp only [t₀]; field_simp [hc1]; ring
          rw [hc_zero, zero_mul, add_zero] at hev
          apply hdet0
          apply mul_left_cancel₀ (inv_ne_zero hc1); simp only [t₀] at hev; field_simp [hc1] at hev ⊢
          linear_combination -hev
        · -- `m.2.2.1 ≠ 0 ∧ γ₇.2.2.1 ≠ 0`: differentiate `hrel` wrt `X 4`!
          -- On `u ∈ {0, 1}`, `upperLow u 0 = 0` (`lo0` has NO `X 4`), `upperLow u 1 = 1` (`lo1` has `X 4` with `+1`),
          -- `upperLow u 2 ∈ {2, 3}` (`lo2, lo3` have `X 4` with `+1`), and `xu ∈ {1, 2}` (NO `X 4`)!
          have hm3 : m.2.2.1 ≠ 0 := left_ne_zero_of_mul hmg
          have hg3 : γ₇.2.2.1 ≠ 0 := right_ne_zero_of_mul hmg
          have hd4 := congrArg (pderivFrac 4) hrel
          have hxu_ne4 : xu ≠ 4 := by rcases hu with rfl | rfl <;> decide
          have hpd4_xu : pderivFrac 4 (toRat (X xu : MvPolynomial (Fin 11) K)) = 0 := by
            rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hxu_ne4, toRat_zero]
          have hpd4_γ0 : pderivFrac 4 ((algebraMap K (RatF (Fin 11) K) a₁ * toRat (X xu) + algebraMap K (RatF (Fin 11) K) a₀) /
              (algebraMap K (RatF (Fin 11) K) c₁ * toRat (X xu) + algebraMap K (RatF (Fin 11) K) c₀)) = 0 := by
            simp only [pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hpd4_xu]; ring
          -- Compute `pderivFrac 4 (y₀ ℓ)` for `ℓ = 0, 1, 2, 3`!
          let M : K × K × K × K := (-(m.2.2.1 * s₇ * γ₇.2.2.2), -(m.2.2.1 * γ₇.2.1 + m.2.2.2 * γ₇.2.2.2),
            m.2.2.1 * s₇ * γ₇.2.2.1, m.2.2.1 * γ₇.1 + m.2.2.2 * γ₇.2.2.1)
          have hdetM : gdet M ≠ 0 := by
            have hid : gdet M = -(m.2.2.1 ^ 2 * s₇ * gdet γ₇) := by simp only [M, gdet]; ring
            rw [hid]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hm3) hs₇) hγ₇)
          have hy_M : ∀ ℓ : Fin 4, y₀ ℓ = mobRat11 M (toRat (rename (faceMap ℓ) Uo)) := fun ℓ ↦ by
            rw [hy₀_mob ℓ, mobRat11]; simp only [M, map_neg]; ring
          have hUo_d4 : ∀ ℓ : Fin 4, pderivFrac 4 (toRat (rename (faceMap ℓ) Uo)) = if ℓ = 0 then 0 else 1 := by
            have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
            intro ℓ; rcases hfin4 ℓ with rfl | rfl | rfl | rfl <;>
              (simp only [Uo, faceMap, map_add, map_sub, rename_X, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val, toRat_add, toRat_sub, pderivFrac_add, pderivFrac_sub, pderivFrac_toRat,
                pderiv_X, Pi.single_apply,
                show (0 : Fin 4) = 0 from rfl, show (1 : Fin 4) ≠ 0 by decide,
                show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide,
                show (1 : Fin 11) ≠ 4 by decide, show (2 : Fin 11) ≠ 4 by decide, show (3 : Fin 11) ≠ 4 by decide,
                show (4 : Fin 11) = 4 from rfl, show (5 : Fin 11) ≠ 4 by decide, show (6 : Fin 11) ≠ 4 by decide,
                show (7 : Fin 11) ≠ 4 by decide, show (8 : Fin 11) ≠ 4 by decide, show (9 : Fin 11) ≠ 4 by decide,
                show (10 : Fin 11) ≠ 4 by decide, ↓reduceIte, toRat_zero, toRat_one]; ring)
          have hy_d4 : ∀ ℓ : Fin 4, pderivFrac 4 (y₀ ℓ) =
              if ℓ = 0 then 0 else mobDeriv11 M (toRat (rename (faceMap ℓ) Uo)) := fun ℓ ↦ by
            rw [hy_M ℓ]
            have hpd : pderivFrac 4 (mobRat11 M (toRat (rename (faceMap ℓ) Uo))) =
                mobDeriv11 M (toRat (rename (faceMap ℓ) Uo)) * pderivFrac 4 (toRat (rename (faceMap ℓ) Uo)) := by
              simp only [mobRat11, mobDeriv11, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
                gdet, map_sub, map_mul]; ring
            rw [hpd, hUo_d4 ℓ]; split_ifs <;> simp
          have h12 : mobDeriv11 M (toRat (rename (faceMap (upperLow u 1)) Uo)) =
              mobDeriv11 M (toRat (rename (faceMap (upperLow u 2)) Uo)) := by
            simp only [pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_C, pderivFrac_zero,
              hpd4_γ0, hy_d4, zero_mul, zero_add, add_zero] at hd4
            have h0 : upperLow u 0 = 0 := by rcases hu with rfl | rfl <;> rfl
            have h1ne : upperLow u 1 ≠ 0 := by rcases hu with rfl | rfl <;> decide
            have h2ne : upperLow u 2 ≠ 0 := by rcases hu with rfl | rfl <;> decide
            simp only [h0, h1ne, h2ne, ↓reduceIte, zero_sub] at hd4
            apply mul_left_cancel₀ (by simp [hlam] : algebraMap K (RatF (Fin 11) K) lam ≠ 0)
            linear_combination -hd4
          -- Denominator squares of `M` at `Uo(lo_1)` and `Uo(lo_2 or lo_3)` are equal ⇒ `M.2.2.1 = 0`, contradiction!
          have htoC11 : ∀ c : K, toRat (C c : MvPolynomial (Fin 11) K) = algebraMap K (RatF (Fin 11) K) c := fun _ ↦ rfl
          have hden_ne : ∀ ℓ : Fin 4, algebraMap K (RatF (Fin 11) K) M.2.2.1 * toRat (rename (faceMap ℓ) Uo) +
              algebraMap K (RatF (Fin 11) K) M.2.2.2 ≠ 0 := fun ℓ h0 ↦ by
            have hpol : C M.2.2.1 * rename (faceMap ℓ) Uo + C M.2.2.2 = (0 : MvPolynomial (Fin 11) K) :=
              toRat_injective (by simpa only [toRat_add, toRat_mul, toRat_zero, htoC11] using h0)
            have hM3 : M.2.2.1 ≠ 0 := mul_ne_zero (mul_ne_zero hm3 hs₇) hg3
            have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) hpol
            have e1 := congrArg (MvPolynomial.eval (fun i : Fin 11 ↦ if i = faceMap ℓ 1 then (1 : K) else 0)) hpol
            have hne12 : faceMap ℓ 2 ≠ faceMap ℓ 1 := by fin_cases ℓ <;> decide
            have hne13 : faceMap ℓ 3 ≠ faceMap ℓ 1 := by fin_cases ℓ <;> decide
            simp [Uo, hne12, hne13] at e0 e1
            exact hM3 (by linear_combination e1 - e0)
          simp only [mobDeriv11] at h12
          have hdM : algebraMap K (RatF (Fin 11) K) (gdet M) ≠ 0 := by simp [hdetM]
          field_simp [hden_ne (upperLow u 1), hden_ne (upperLow u 2)] at h12
          have hsq : (C M.2.2.1 * rename (faceMap (upperLow u 1)) Uo + C M.2.2.2) ^ 2 =
              ((C M.2.2.1 * rename (faceMap (upperLow u 2)) Uo + C M.2.2.2) ^ 2 : MvPolynomial (Fin 11) K) := by
            apply toRat_injective
            have hmul : (algebraMap K (RatF (Fin 11) K) M.2.2.1 * toRat (rename (faceMap (upperLow u 1)) Uo) +
                algebraMap K (RatF (Fin 11) K) M.2.2.2) ^ 2 =
              (algebraMap K (RatF (Fin 11) K) M.2.2.1 * toRat (rename (faceMap (upperLow u 2)) Uo) +
                algebraMap K (RatF (Fin 11) K) M.2.2.2) ^ 2 := by linear_combination -h12
            simpa only [toRat_add, toRat_mul, map_pow, htoC11] using hmul
          -- Evaluate `hsq` at `X 2 = t` (others 0) if `u = 0`, or `X 1 = t` (others 0) if `u = 1`!
          have hM3_zero : M.2.2.1 = 0 := by
            rcases hu with rfl | rfl
            · have hev : ∀ t : K, M.2.2.1 ^ 2 * t ^ 2 - 2 * M.2.2.1 * M.2.2.2 * t = 0 := fun t ↦ by
                have h := congrArg (MvPolynomial.eval (fun i : Fin 11 ↦ if i = 2 then t else 0)) hsq
                simp [Uo, upperLow, faceMap] at h; linear_combination h
              have h1 := hev 1; have h2 := hev (-1)
              have h2ne : (2 : K) ≠ 0 := by norm_num
              exact eq_zero_of_pow_eq_zero (n := 2) (mul_left_cancel₀ h2ne (by linear_combination h1 + h2))
            · have hev : ∀ t : K, M.2.2.1 ^ 2 * t ^ 2 + 2 * M.2.2.1 * M.2.2.2 * t = 0 := fun t ↦ by
                have h := congrArg (MvPolynomial.eval (fun i : Fin 11 ↦ if i = 1 then t else 0)) hsq
                simp [Uo, upperLow, faceMap] at h; linear_combination h
              have h1 := hev 1; have h2 := hev (-1)
              have h2ne : (2 : K) ≠ 0 := by norm_num
              exact eq_zero_of_pow_eq_zero (n := 2) (mul_left_cancel₀ h2ne (by linear_combination h1 + h2))
          exact mul_ne_zero (mul_ne_zero hm3 hs₇) hg3 hM3_zero
    -- Now `aeval (upC u) (pderiv 7 P) ≠ 0` for `u ∈ {0, 1}`!
    have hAup_ne : ∀ u : Fin 4, u = 0 ∨ u = 1 → aeval (upC u) (pderiv 7 P) ≠ 0 := by
      intro u hu h0
      have hP7_id : C κ * pderiv 7 P =
          (C m.2.2.1 * d.A - C m.1 * d.B) * (C γ₇.1 + C (s₇ * γ₇.2.2.1) * Uo) +
          (C m.2.2.2 * d.A - C m.2.1 * d.B) * C γ₇.2.2.1 := by
        have hP7 : pderiv 7 P = d.A * pderiv 7 d.C_p - d.B * pderiv 7 d.D := by
          conv_lhs => rw [d.hP_eq]
          rw [map_sub, Derivation.leibniz, Derivation.leibniz,
            pderiv_eq_zero_of_notMem_vars (fun h ↦ absurd (d.hA_vars h) (by decide)),
            pderiv_eq_zero_of_notMem_vars (fun h ↦ absurd (d.hB_vars h) (by decide))]; simp
        have hC7' : C κ * pderiv 7 d.C_p = C m.2.2.1 * (C γ₇.1 + C (s₇ * γ₇.2.2.1) * Uo) + C m.2.2.2 * C γ₇.2.2.1 := by
          have := congrArg (pderiv 7) hC_eq
          simp only [Uo, map_add, map_sub, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X,
            Pi.single_apply, show (1 : Fin 8) ≠ 7 by decide, show (2 : Fin 8) ≠ 7 by decide,
            show (3 : Fin 8) ≠ 7 by decide, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add,
            sub_self, map_mul] at this ⊢
          linear_combination -this
        have hD7' : C κ * pderiv 7 d.D = C m.1 * (C γ₇.1 + C (s₇ * γ₇.2.2.1) * Uo) + C m.2.1 * C γ₇.2.2.1 := by
          have := congrArg (pderiv 7) hD_eq
          simp only [Uo, map_add, map_sub, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X,
            Pi.single_apply, show (1 : Fin 8) ≠ 7 by decide, show (2 : Fin 8) ≠ 7 by decide,
            show (3 : Fin 8) ≠ 7 by decide, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add,
            sub_self, map_mul] at this ⊢
          linear_combination -this
        rw [hP7]; linear_combination d.A * hC7' - d.B * hD7'
      have h0' : aeval (upC u) (C κ * pderiv 7 P) = 0 := by rw [map_mul, h0, mul_zero]
      rw [hP7_id] at h0'
      have hy_dk : ∀ (j : Fin 11), j = 6 ∨ j = 8 → ∀ ℓ : Fin 4, pderivFrac j (y₀ ℓ) = 0 := fun j hj ℓ ↦ by
        have hjn : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ oddSlots → (7 : Fin 8) ∉ Q.vars →
            j ∉ (rename (faceMap ℓ) Q).vars := by
          intro Q hQv h7Q hmem
          rcases Finset.mem_image.mp (vars_rename (faceMap ℓ) Q hmem) with ⟨s, hs, hfs⟩
          have hs7 : s ≠ 7 := fun h ↦ h7Q (h ▸ hs)
          have hs123 : s = 1 ∨ s = 2 ∨ s = 3 := by
            have : s ∈ ({1, 2, 3, 7} : Finset (Fin 8)) := hQv hs; simp [hs7] at this; tauto
          rcases hj with rfl | rfl <;> rcases hs123 with rfl | rfl | rfl <;> fin_cases ℓ <;> simp [faceMap] at hfs
        rw [pderivFrac_div, pderivFrac_neg, pderivFrac_toRat, pderivFrac_toRat,
          pderiv_eq_zero_of_notMem_vars (hjn _ ((vars_evalVarZero_subset 7 d.C_p).trans d.hC_vars)
            (notMem_vars_evalVarZero 7 d.C_p)),
          pderiv_eq_zero_of_notMem_vars (hjn _ ((vars_pderiv_subset 7 d.C_p).trans d.hC_vars)
            (notMem_vars_pderiv_of_deg_le_one (d.hC_MA 7)))]
        simp
      let j : Fin 11 := if u = 0 then 6 else 8
      have hj : j = 6 ∨ j = 8 := by rcases hu with rfl | rfl <;> simp [j]
      have heven_dj : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ evenSlots →
          pderivFrac j (aeval (upC u) Q) = 0 := by
        intro Q hQv; rw [pderivFrac_aeval]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        by_cases hs : s ∈ evenSlots
        · have hse : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
            have : s ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hs; simp at this; tauto
          rcases hse with rfl | rfl | rfl | rfl
          · have h0 : upC u 0 = toRat (X (rawIdx u 0)) := by simp [upC]
            have hne : rawIdx u 0 ≠ j := by rcases hu with rfl | rfl <;> decide
            rw [h0, pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hne, toRat_zero, mul_zero]
          · have h4 : upC u 4 = y₀ (upperLow u 0) := by simp [upC]
            rw [h4, hy_dk j hj, mul_zero]
          · have h5 : upC u 5 = y₀ (upperLow u 1) := by simp [upC]
            rw [h5, hy_dk j hj, mul_zero]
          · have h6 : upC u 6 = y₀ (upperLow u 2) := by simp [upC]
            rw [h6, hy_dk j hj, mul_zero]
        · rw [pderiv_eq_zero_of_notMem_vars (fun hm ↦ hs (hQv hm)), map_zero, zero_mul]
      have hUo_dj : pderivFrac j (aeval (upC u) Uo) = -1 := by
        have h123 : aeval (upC u) Uo = toRat (X (rawIdx u 1)) - toRat (X (rawIdx u 2)) + toRat (X (rawIdx u 3)) := by
          simp [Uo, upC]
        rw [h123]
        rcases hu with rfl | rfl <;>
          simp [j, rawIdx, pderivFrac_add, pderivFrac_sub, pderivFrac_toRat, pderiv_X, Pi.single_apply]
      have hdj := congrArg (pderivFrac j) h0'
      simp only [map_add, map_sub, map_mul, aeval_C, pderivFrac_add, pderivFrac_sub, pderivFrac_mul,
        pderivFrac_C, pderivFrac_zero, heven_dj d.A d.hA_vars, heven_dj d.B d.hB_vars, hUo_dj,
        zero_mul, mul_zero, add_zero, zero_add, sub_zero, mul_neg, mul_one, neg_mul] at hdj
      have hcoef_zero : algebraMap K _ (s₇ * γ₇.2.2.1) *
          (algebraMap K _ m.2.2.1 * aeval (upC u) d.A - algebraMap K _ m.1 * aeval (upC u) d.B) = 0 := by
        rw [map_mul]; linear_combination -hdj
      have hm_ne : m.2.2.1 ≠ 0 ∨ -m.1 ≠ 0 := by
        by_contra h; push Not at h; exact hm (by simp [gdet, h.1, neg_eq_zero.mp h.2])
      rcases mul_eq_zero.mp hcoef_zero with hsg | hmAB
      · have hg3 : γ₇.2.2.1 = 0 :=
          (mul_eq_zero.mp ((map_eq_zero (algebraMap K (RatF (Fin 11) K))).mp hsg)).resolve_left hs₇
        have hg1 : γ₇.1 ≠ 0 := fun h1 ↦ hγ₇ (by simp [gdet, h1, hg3])
        rw [hg3, mul_zero, map_zero, zero_mul, add_zero, mul_zero, add_zero] at h0'
        have hmAB' : algebraMap K _ m.2.2.1 * aeval (upC u) d.A - algebraMap K _ m.1 * aeval (upC u) d.B = 0 :=
          (mul_eq_zero.mp (by simpa only [map_add, map_sub, map_mul, aeval_C] using h0')).resolve_right ((map_ne_zero _).mpr hg1)
        exact hlin_comb_ne u hu m.2.2.1 (-m.1) hm_ne (by rw [map_neg]; linear_combination hmAB')
      · exact hlin_comb_ne u hu m.2.2.1 (-m.1) hm_ne (by rw [map_neg]; linear_combination hmAB)
    -- Also `aeval (upC 1) (d.C_p * pderiv 2 d.D - d.D * pderiv 2 d.C_p) ≠ 0`!
    have hW2_ne : aeval (upC 1) (d.C_p * pderiv 2 d.D - d.D * pderiv 2 d.C_p) ≠ 0 := by
      have hW2_id : C (κ ^ 2) * (d.C_p * pderiv 2 d.D - d.D * pderiv 2 d.C_p) =
          C (-gdet m * s₇) * E₀ ^ 2 := by
        have h1 : (C m.2.2.1 * N₀ + C m.2.2.2 * E₀) * pderiv 2 (C m.1 * N₀ + C m.2.1 * E₀) -
            (C m.1 * N₀ + C m.2.1 * E₀) * pderiv 2 (C m.2.2.1 * N₀ + C m.2.2.2 * E₀) =
            C (gdet m) * (E₀ * pderiv 2 N₀ - N₀ * pderiv 2 E₀) := by
          simp only [gdet, map_add, map_sub, map_mul, Derivation.leibniz, smul_eq_mul, pderiv_C,
            zero_mul, zero_add]; ring
        have hdE : pderiv 2 E₀ = 0 := by simp [E₀, Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_apply]
        have hdN : pderiv 2 N₀ = -(C s₇ * E₀) := by
          simp [N₀, E₀, Uo, Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_apply]
        rw [hdE, hdN] at h1
        have h2 : (C m.2.2.1 * N₀ + C m.2.2.2 * E₀) * pderiv 2 (C m.1 * N₀ + C m.2.1 * E₀) -
            (C m.1 * N₀ + C m.2.1 * E₀) * pderiv 2 (C m.2.2.1 * N₀ + C m.2.2.2 * E₀) =
            C (κ ^ 2) * (d.C_p * pderiv 2 d.D - d.D * pderiv 2 d.C_p) := by
          rw [hC_eq, hD_eq]
          simp only [sq, map_mul, Derivation.leibniz, smul_eq_mul, pderiv_C, zero_mul, zero_add]; ring
        rw [h2] at h1
        rw [h1]; simp only [map_neg, map_mul, sq]; ring
      intro h0
      have hE0 : aeval (upC 1) E₀ = 0 := by
        have h1 := congrArg (aeval (upC 1)) hW2_id
        simp only [map_mul, map_pow, aeval_C, h0, mul_zero] at h1
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1.symm).resolve_left
          (mul_ne_zero ((map_ne_zero _).mpr (neg_ne_zero.mpr hm)) ((map_ne_zero _).mpr hs₇)))
      -- If `E₀(upC 1) = 0`, then `γ₃ ≠ 0` and `N₀(upC 1) = -gdet γ₇ / γ₃ ≠ 0`, so `P(upC 1) = 0` forces `m₃ A - m₁ B = 0`!
      have hg3 : γ₇.2.2.1 ≠ 0 := fun h3 ↦ by
        have hg4 : γ₇.2.2.2 ≠ 0 := fun h4 ↦ hγ₇ (by simp [gdet, h3, h4])
        simp [E₀, h3, hg4] at hE0
      have hN0_ne : aeval (upC 1) N₀ ≠ 0 := by
        have h1 : algebraMap K _ γ₇.2.2.1 * aeval (upC 1) N₀ = algebraMap K _ (-(gdet γ₇)) := by
          have hE' : algebraMap K _ γ₇.2.2.1 * upC 1 7 + algebraMap K _ γ₇.2.2.2 = 0 := by
            simpa only [E₀, map_add, map_mul, aeval_C, aeval_X] using hE0
          simp only [N₀, E₀, map_add, map_mul, aeval_C, aeval_X, hE', mul_zero, zero_mul, add_zero, gdet, map_neg, map_sub]
          linear_combination algebraMap K (RatF (Fin 11) K) γ₇.1 * hE'
        intro hN; rw [hN, mul_zero] at h1
        exact ((map_ne_zero (algebraMap K (RatF (Fin 11) K))).mpr (neg_ne_zero.mpr hγ₇)) h1.symm
      -- `aeval (upC 1) P = 0` since `upC 1 7 = -P(0) / P'(0)`:
      have hP1 : aeval (upC 1) P = 0 := by
        conv_lhs => rw [eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)]
        simp only [map_add, map_mul, aeval_X]
        have h7p : (7 : Fin 8) ∉ (pderiv 7 P).vars := notMem_vars_pderiv_of_deg_le_one (hMA 7)
        have h7e : (7 : Fin 8) ∉ (evalVarZero 7 P).vars := notMem_vars_evalVarZero 7 P
        let f1 : Fin 8 → RatF (Fin 11) K := fun r ↦
          if hr : r.val < 4 then toRat (X (rawIdx 1 ⟨r.val, hr⟩))
          else if hr' : r.val < 7 then y₀ (upperLow 1 ⟨r.val - 4, by omega⟩) else 0
        have he1 : aeval (upC 1) (evalVarZero 7 P) = aeval f1 P := by
          have h0 : aeval f1 (evalVarZero 7 P) = aeval f1 P := by
            have hcomp : (aeval f1).comp (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0)) = aeval f1 := by
              apply MvPolynomial.algHom_ext; intro s
              by_cases hs7 : s = 7
              · subst hs7; simp [f1]
              · simp [hs7]
            exact AlgHom.congr_fun hcomp P
          rw [← h0]; refine aeval_congr_vars fun s hs ↦ ?_
          have hs7 : s ≠ 7 := fun h ↦ h7e (h ▸ hs)
          have h7 : s.val < 7 := by omega
          by_cases h4 : s.val < 4 <;> simp [upC, f1, h4, h7]
        have ha1 : aeval (upC 1) (pderiv 7 P) = aeval f1 (pderiv 7 P) :=
          aeval_congr_vars fun s hs ↦ by
            have hs7 : s ≠ 7 := fun h ↦ h7p (h ▸ hs)
            have h7 : s.val < 7 := by omega
            by_cases h4 : s.val < 4 <;> simp [upC, f1, h4, h7]
        rw [he1]; simp only [upC, show ¬((7 : Fin 8).val < 4) by decide, show ¬((7 : Fin 8).val < 7) by decide, ↓reduceDIte]
        change aeval (upC 1) (pderiv 7 P) * (-aeval f1 P / aeval f1 (pderiv 7 P)) + aeval f1 P = 0
        rw [← ha1]; field_simp [hAup_ne 1 (Or.inr rfl)]; ring
      have hP_id : C κ * P = (C m.2.2.1 * d.A - C m.1 * d.B) * N₀ + (C m.2.2.2 * d.A - C m.2.1 * d.B) * E₀ := by
        conv_lhs => rw [d.hP_eq]
        linear_combination -d.A * hC_eq + d.B * hD_eq
      have h1 := congrArg (aeval (upC 1)) hP_id
      rw [map_mul, hP1, mul_zero, map_add, map_mul (aeval (upC 1)) _ N₀, map_mul (aeval (upC 1)) _ E₀,
        hE0, mul_zero, add_zero] at h1
      have hmAB := (mul_eq_zero.mp h1.symm).resolve_right hN0_ne
      simp only [map_sub, map_mul, aeval_C] at hmAB
      have hm_ne : m.2.2.1 ≠ 0 ∨ -m.1 ≠ 0 := by
        by_contra h; push Not at h; exact hm (by simp [gdet, h.1, neg_eq_zero.mp h.2])
      exact hlin_comb_ne 1 (Or.inr rfl) m.2.2.1 (-m.1) hm_ne (by rw [map_neg]; linear_combination hmAB)
    exact not_ga_of_slot0_pole d hMA hGA t₀ hB0 hA0 hC7 y₀ (fun _ ↦ rfl) upC (fun _ ↦ rfl)
      (hAup_ne 0 (Or.inl rfl)) (hAup_ne 1 (Or.inr rfl)) (hB_up 1) hW2_ne
  · push Not at hC7
    -- `pderiv 7 d.C_p = 0` ⇒ `m.2.2.1 = 0 ∧ γ₇.2.2.1 = 0`!
    have hC7_pol : C (m.2.2.1 * γ₇.1 + m.2.2.2 * γ₇.2.2.1) + C (m.2.2.1 * s₇ * γ₇.2.2.1) * Uo =
        (0 : MvPolynomial (Fin 8) K) := by
      have := congrArg (pderiv 7) hC_eq
      conv_rhs at this => simp only [Derivation.leibniz, smul_eq_mul, pderiv_C, hC7, zero_mul, mul_zero, add_zero]
      simp only [Uo, map_add, map_sub, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X,
        Pi.single_apply, show (1 : Fin 8) ≠ 7 by decide, show (2 : Fin 8) ≠ 7 by decide,
        show (3 : Fin 8) ≠ 7 by decide, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add,
        sub_self, map_mul] at this ⊢
      linear_combination this
    have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hC7_pol
    have e1 := congrArg (MvPolynomial.eval (fun i : Fin 8 ↦ if i = 1 then (1 : K) else 0)) hC7_pol
    simp [Uo] at e0 e1
    have hmg : m.2.2.1 * γ₇.2.2.1 = 0 := by
      have h1 : m.2.2.1 * s₇ * γ₇.2.2.1 = 0 := by linear_combination e1 - e0
      have h2 : s₇ * (m.2.2.1 * γ₇.2.2.1) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h2).resolve_left hs₇
    have hm3_g3 : m.2.2.1 = 0 ∧ γ₇.2.2.1 = 0 := by
      rcases mul_eq_zero.mp hmg with hm3 | hg3
      · rw [hm3, zero_mul, zero_add] at e0
        have hm4 : m.2.2.2 ≠ 0 := fun h4 ↦ hm (by simp [gdet, hm3, h4])
        exact ⟨hm3, (mul_eq_zero.mp e0).resolve_left hm4⟩
      · rw [hg3, mul_zero, add_zero] at e0
        have hg1 : γ₇.1 ≠ 0 := fun h1 ↦ hγ₇ (by simp [gdet, h1, hg3])
        exact ⟨(mul_eq_zero.mp e0).resolve_right hg1, hg3⟩
    -- With `m.2.2.1 = 0 ∧ γ₇.2.2.1 = 0`, `revPoly P` has `totalDegree ≤ 2` and `(pderiv 7 (revPoly P)).coeff (single 6 1) ≠ 0`!
    have hm1 : m.1 ≠ 0 := fun h1 ↦ hm (by simp [gdet, h1, hm3_g3.1])
    have hg4 : γ₇.2.2.2 ≠ 0 := fun h4 ↦ hγ₇ (by simp [gdet, hm3_g3.2, h4])
    have hP_rev_eq : C κ * revPoly P =
        C (m.2.2.2 * γ₇.2.2.2) * ((C a₁ * X 7 + C a₀) + C lam * (C c₁ * X 7 + C c₀) * (X 3 - X 2 + X 1)) -
        (C c₁ * X 7 + C c₀) * (C m.1 * ((C γ₇.1 * X 0 + C γ₇.2.1) + C (s₇ * γ₇.2.2.2) * (X 6 - X 5 + X 4)) +
          C (m.2.1 * γ₇.2.2.2)) := by
      have h1 : C κ * P = C (m.2.2.2 * γ₇.2.2.2) * d.A -
          d.B * (C m.1 * ((C γ₇.1 * X 7 + C γ₇.2.1) + C (s₇ * γ₇.2.2.2) * (X 1 - X 2 + X 3)) +
            C (m.2.1 * γ₇.2.2.2)) := by
        conv_lhs => rw [d.hP_eq]
        have hC' : C κ * d.C_p = C (m.2.2.2 * γ₇.2.2.2) := by
          rw [← hC_eq, hm3_g3.1, hm3_g3.2]; simp only [map_zero, zero_mul, zero_add, map_mul]
        have hD' : C κ * d.D = C m.1 * ((C γ₇.1 * X 7 + C γ₇.2.1) + C (s₇ * γ₇.2.2.2) * (X 1 - X 2 + X 3)) +
            C (m.2.1 * γ₇.2.2.2) := by
          rw [← hD_eq, hm3_g3.2]; simp only [map_zero, zero_mul, zero_add, map_mul]
        linear_combination d.A * hC' - d.B * hD'
      have h2 := congrArg revPoly h1
      rw [hA, hB] at h2
      have h2L : revPoly (C κ * P) = C κ * revPoly P := by simp [revPoly]
      rw [h2L] at h2
      have h2R : revPoly (C (m.2.2.2 * γ₇.2.2.2) * ((C a₁ * X 0 + C a₀) + C lam * (C c₁ * X 0 + C c₀) * (X 4 - X 5 + X 6)) -
          (C c₁ * X 0 + C c₀) * (C m.1 * ((C γ₇.1 * X 7 + C γ₇.2.1) + C (s₇ * γ₇.2.2.2) * (X 1 - X 2 + X 3)) +
            C (m.2.1 * γ₇.2.2.2))) =
          C (m.2.2.2 * γ₇.2.2.2) * ((C a₁ * X 7 + C a₀) + C lam * (C c₁ * X 7 + C c₀) * (X 3 - X 2 + X 1)) -
          (C c₁ * X 7 + C c₀) * (C m.1 * ((C γ₇.1 * X 0 + C γ₇.2.1) + C (s₇ * γ₇.2.2.2) * (X 6 - X 5 + X 4)) +
            C (m.2.1 * γ₇.2.2.2)) := by
        simp only [revPoly, map_mul, map_sub, map_add, rename_C, rename_X]; rfl
      exact h2.trans h2R
    have hdeg_rev : (revPoly P).totalDegree ≤ 2 := by
      have hle_lin : ∀ Q : MvPolynomial (Fin 8) K, Q.totalDegree ≤ 1 → (C c₁ * X 7 + C c₀ : MvPolynomial (Fin 8) K).totalDegree ≤ 1 →
          ((C c₁ * X 7 + C c₀) * Q).totalDegree ≤ 2 := fun Q hQ hL ↦
        (totalDegree_mul _ _).trans (by omega)
      have hL7 : (C c₁ * X 7 + C c₀ : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))
      have hL_a7 : (C a₁ * X 7 + C a₀ : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))
      have h123 : (X 3 - X 2 + X 1 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le (by simp) (by simp))) (by simp))
      have h456 : (X 6 - X 5 + X 4 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le (by simp) (by simp))) (by simp))
      have htd_C : ∀ (c : K) (Q : MvPolynomial (Fin 8) K), (C c * Q).totalDegree ≤ Q.totalDegree :=
        fun c Q ↦ (totalDegree_mul _ _).trans (by simp)
      have hD_lin : (C m.1 * (C γ₇.1 * X 0 + C γ₇.2.1 + C (s₇ * γ₇.2.2.2) * (X 6 - X 5 + X 4)) +
          C (m.2.1 * γ₇.2.2.2) : MvPolynomial (Fin 8) K).totalDegree ≤ 1 := by
        refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_C _).le.trans (by omega)))
        refine (htd_C _ _).trans ?_
        refine (totalDegree_add _ _).trans (max_le
          ((totalDegree_add _ _).trans (max_le ((htd_C _ _).trans (by simp)) (by simp)))
          ((htd_C _ _).trans h456))
      have htd_sc : (C κ * revPoly P).totalDegree ≤ 2 := by
        rw [hP_rev_eq]
        refine (totalDegree_sub _ _).trans (max_le ?_ (hle_lin _ hD_lin hL7))
        refine (htd_C _ _).trans ?_
        refine (totalDegree_add _ _).trans (max_le (hL_a7.trans (by omega)) ?_)
        rw [mul_assoc]; exact (htd_C _ _).trans (hle_lin _ h123 hL7)
      have hne_r : revPoly P ≠ 0 := (irreducible_revPoly hirr).ne_zero
      rwa [totalDegree_mul_eq_add (C_ne_zero.mpr hκ) hne_r, totalDegree_C, zero_add] at htd_sc
    have h0 := slopePoly_coeff_eq_zero_of_ga_deg2 (irreducible_revPoly hirr) (polyMA_revPoly hMA)
      hdeg_rev (vars_revPoly_eq_univ hvars) ((genericAgree_revPoly_iff hirr hMA hvars).mpr hGA)
      (v := 6) (by decide) (by decide)
    rw [slopePoly_eq_pderiv7 (polyMA_revPoly hMA)] at h0
    have hpd7 := congrArg (pderiv 7) hP_rev_eq
    have hval := congrArg (fun Q : MvPolynomial (Fin 8) K ↦ MvPolynomial.eval (0 : Fin 8 → K) (pderiv 6 Q)) hpd7
    have hlhs : MvPolynomial.eval (0 : Fin 8 → K) (pderiv 6 (pderiv 7 (C κ * revPoly P))) = 0 := by
      rw [eval_zero, constantCoeff_eq, coeff_pderiv]
      simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_one,
        Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero, coeff_C_mul, h0]
    rw [hlhs] at hval
    have hrhs : MvPolynomial.eval (0 : Fin 8 → K) (pderiv 6 (pderiv 7
        (C (m.2.2.2 * γ₇.2.2.2) * (C a₁ * X 7 + C a₀ + C lam * (C c₁ * X 7 + C c₀) * (X 3 - X 2 + X 1)) -
        (C c₁ * X 7 + C c₀) * (C m.1 * (C γ₇.1 * X 0 + C γ₇.2.1 + C (s₇ * γ₇.2.2.2) * (X 6 - X 5 + X 4)) +
          C (m.2.1 * γ₇.2.2.2))))) = -(c₁ * m.1 * s₇ * γ₇.2.2.2) := by
      simp [Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_apply, eval_C, eval_X]
      ring
    rw [hrhs] at hval
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc1 hm1) hs₇) hg4 (neg_eq_zero.mp hval.symm)

/-- **Thm 6.4 (`irrClass_of_A1_B1`)**: every `(A1, B1)` GA rule has `totalDegree ≤ 1`, hence `IrrClass P`! -/
theorem irrClass_of_A1_B1 [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    {a₁ a₀ c₁ c₀ lam : K} (hdet0 : a₁ * c₀ - a₀ * c₁ ≠ 0) (hlam : lam ≠ 0)
    (hA : d.A = (C a₁ * X 0 + C a₀) + C lam * (C c₁ * X 0 + C c₀) * (X 4 - X 5 + X 6))
    (hB : d.B = C c₁ * X 0 + C c₀)
    {m γ₇ : K × K × K × K} (hm : gdet m ≠ 0) (hγ₇ : gdet γ₇ ≠ 0)
    {s₇ : K} (hs₇ : s₇ ≠ 0)
    (hPsi : d.Psi = mobRat8 m (mobRat8 γ₇ (toRat (X 7)) +
      algebraMap K (RatF (Fin 8) K) s₇ * (toRat (X 1) - toRat (X 2) + toRat (X 3)))) :
    IrrClass P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  let Uo : MvPolynomial (Fin 8) K := X 1 - X 2 + X 3
  let N₀ : MvPolynomial (Fin 8) K := (C γ₇.1 * X 7 + C γ₇.2.1) + C s₇ * (C γ₇.2.2.1 * X 7 + C γ₇.2.2.2) * Uo
  let E₀ : MvPolynomial (Fin 8) K := C γ₇.2.2.1 * X 7 + C γ₇.2.2.2
  have hUo_MA : PolyMA Uo := fun v ↦ by
    refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_sub_le v _ _).trans (max_le ?_ ?_)) ?_) <;>
      (rw [degreeOf_X]; split_ifs <;> omega)
  have hUo_v : Uo.vars ⊆ {1, 2, 3} := by
    classical exact (vars_add_subset _ _).trans (union_subset ((vars_sub_subset _).trans (by simp)) (by simp))
  have hE₀_MA : PolyMA E₀ := polyMA_lin_X _ _ 7
  have hE₀_v : E₀.vars ⊆ oddSlots := (vars_lin_X _ _ 7).trans (by decide)
  have hN₀_MA : PolyMA N₀ := by
    have hprod : PolyMA (E₀ * Uo) := polyMA_mul_disj hE₀_MA hUo_MA
      (Disjoint.mono (vars_lin_X _ _ 7) hUo_v (by decide))
    simpa only [N₀, E₀, one_mul, map_one, mul_assoc] using polyMA_linComb 1 s₇ (polyMA_lin_X _ _ 7) hprod
  have hN₀_v : N₀.vars ⊆ oddSlots := by
    classical
    refine (vars_add_subset _ _).trans (union_subset ((vars_lin_X _ _ 7).trans (by decide)) ?_)
    exact (vars_mul _ _).trans (union_subset ((vars_mul _ _).trans (union_subset (by simp) hE₀_v))
      (hUo_v.trans (by decide)))
  have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
  have hE8_ne : toRat E₀ ≠ 0 := by
    simpa only [E₀, toRat_add, toRat_mul, htoC] using mobDen8_ne_zero hγ₇ 7
  have hNE_ratio : toRat N₀ / toRat E₀ = mobRat8 γ₇ (toRat (X 7)) +
      algebraMap K (RatF (Fin 8) K) s₇ * (toRat (X 1) - toRat (X 2) + toRat (X 3)) := by
    have hE8' : algebraMap K (RatF (Fin 8) K) γ₇.2.2.1 * toRat (X 7) +
        algebraMap K (RatF (Fin 8) K) γ₇.2.2.2 ≠ 0 := mobDen8_ne_zero hγ₇ 7
    simp only [N₀, E₀, Uo, mobRat8, toRat_add, toRat_sub, toRat_mul, htoC]
    rw [add_div, mul_right_comm, mul_div_cancel_right₀ _ hE8']
  have hC'_ne : C m.2.2.1 * N₀ + C m.2.2.2 * E₀ ≠ 0 := by
    intro h0
    have hrat : algebraMap K (RatF (Fin 8) K) m.2.2.1 * (toRat N₀ / toRat E₀) +
        algebraMap K (RatF (Fin 8) K) m.2.2.2 = 0 := by
      have h1 := congrArg toRat h0
      simp only [toRat_add, toRat_mul, toRat_zero, htoC] at h1
      apply mul_right_cancel₀ hE8_ne
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hE8_ne, zero_mul]
      exact h1
    rw [hNE_ratio] at hrat
    have hd1 := congrArg (pderivFrac 1) hrat
    have hpd1_7 : pderivFrac 1 (mobRat8 γ₇ (toRat (X 7))) = 0 := by
      simp only [mobRat8, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (show (7 : Fin 8) ≠ 1 by decide), toRat_zero]; ring
    simp only [pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_C, pderivFrac_zero, hpd1_7,
      pderivFrac_toRat, pderiv_X, Pi.single_apply, show (2 : Fin 8) ≠ 1 by decide,
      show (3 : Fin 8) ≠ 1 by decide, ↓reduceIte, toRat_one, toRat_zero,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, mul_one] at hd1
    have hm3 : m.2.2.1 = 0 :=
      (map_eq_zero (algebraMap K (RatF (Fin 8) K))).mp ((mul_eq_zero.mp hd1).resolve_right (by simp [hs₇]))
    rw [hm3, map_zero, zero_mul, zero_add] at hrat
    have hm4 : m.2.2.2 = 0 := (map_eq_zero (algebraMap K (RatF (Fin 8) K))).mp hrat
    exact hm (by simp [gdet, hm3, hm4])
  have hPsi_div : d.Psi = toRat (C m.1 * N₀ + C m.2.1 * E₀) / toRat (C m.2.2.1 * N₀ + C m.2.2.2 * E₀) := by
    rw [hPsi, ← hNE_ratio, mobRat8]
    simp only [toRat_add, toRat_mul, htoC]
    have h1 : algebraMap K (RatF (Fin 8) K) m.1 * (toRat N₀ / toRat E₀) +
        algebraMap K (RatF (Fin 8) K) m.2.1 =
        (algebraMap K (RatF (Fin 8) K) m.1 * toRat N₀ +
         algebraMap K (RatF (Fin 8) K) m.2.1 * toRat E₀) / toRat E₀ := by
      rw [eq_div_iff hE8_ne, add_mul, mul_assoc, div_mul_cancel₀ _ hE8_ne]
    have h2 : algebraMap K (RatF (Fin 8) K) m.2.2.1 * (toRat N₀ / toRat E₀) +
        algebraMap K (RatF (Fin 8) K) m.2.2.2 =
        (algebraMap K (RatF (Fin 8) K) m.2.2.1 * toRat N₀ +
         algebraMap K (RatF (Fin 8) K) m.2.2.2 * toRat E₀) / toRat E₀ := by
      rw [eq_div_iff hE8_ne, add_mul, mul_assoc, div_mul_cancel₀ _ hE8_ne]
    rw [h1, h2, div_div_div_cancel_right₀ hE8_ne]
  obtain ⟨κ, hκ, hC_eq, hD_eq⟩ := eq_C_mul_of_div_eq_odd d hirr hvars hC'_ne
    (polyMA_linComb m.2.2.1 m.2.2.2 hN₀_MA hE₀_MA)
    (polyMA_linComb m.1 m.2.1 hN₀_MA hE₀_MA)
    (vars_linComb m.2.2.1 m.2.2.2 hN₀_v hE₀_v)
    (vars_linComb m.1 m.2.1 hN₀_v hE₀_v) hPsi_div
  -- Step 1: `c₁ = 0` directly from `c1_eq_zero_of_A1_B1`!
  have hc1 : c₁ = 0 := c1_eq_zero_of_A1_B1 d hirr hMA hvars hGA hdet0 hlam hA hB hm hγ₇ hs₇ κ hκ hC_eq hD_eq
  -- Step 2: `γ₇.2.2.1 = 0` by applying `c1_eq_zero_of_A1_B1` to `(d.gl2Change (gadj m)).revData`!
  have hg3 : γ₇.2.2.1 = 0 := by
    let g := gadj m
    have hg : gdet g ≠ 0 := by simpa [g, gadj, gdet, mul_comm] using hm
    set dr := (d.gl2Change g).revData
    have hirr_g : Irreducible (C (gdet g) * P) := irreducible_C_mul hirr hg
    have hMA_g : PolyMA (C (gdet g) * P) := fun v ↦ by
      rw [degreeOf_mul_eq_add (C_ne_zero.mpr hg) hirr.ne_zero v, degreeOf_C, zero_add]; exact hMA v
    have hvars_g : (C (gdet g) * P).vars = Finset.univ := by rw [vars_C_mul_eq hg]; exact hvars
    have hGA_g : GenericAgree (evalP (C (gdet g) * P)) := (genericAgree_C_mul_iff hMA hg).mpr hGA
    have hD_g : (d.gl2Change g).D = C (gdet m / κ) * N₀ := by
      apply mul_left_cancel₀ (C_ne_zero.mpr hκ)
      have h1 : C κ * (d.gl2Change g).D = C (gdet m) * N₀ := by
        simp only [ParityPencilData.gl2Change, g, gadj, gdet, map_neg, map_sub, map_mul]
        linear_combination -C m.2.2.2 * hD_eq + C m.2.1 * hC_eq
      rw [h1, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hκ]
    have hC_g : (d.gl2Change g).C_p = C (gdet m / κ) * E₀ := by
      apply mul_left_cancel₀ (C_ne_zero.mpr hκ)
      have h1 : C κ * (d.gl2Change g).C_p = C (gdet m) * E₀ := by
        simp only [ParityPencilData.gl2Change, g, gadj, gdet, map_neg, map_sub, map_mul]
        linear_combination C m.2.2.1 * hD_eq - C m.1 * hC_eq
      rw [h1, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hκ]
    let sc : K := gdet m / κ
    have hsc : sc ≠ 0 := div_ne_zero hm hκ
    have hdrA : dr.A = (C (sc * γ₇.1) * X 0 + C (sc * γ₇.2.1)) +
        C s₇ * (C (sc * γ₇.2.2.1) * X 0 + C (sc * γ₇.2.2.2)) * (X 4 - X 5 + X 6) := by
      change revPoly (d.gl2Change g).D = _
      rw [hD_g]
      simp only [N₀, Uo, revPoly, map_add, map_sub, map_mul, rename_C, rename_X, sc,
        show Fin.rev (1 : Fin 8) = 6 from rfl, show Fin.rev (2 : Fin 8) = 5 from rfl,
        show Fin.rev (3 : Fin 8) = 4 from rfl, show Fin.rev (7 : Fin 8) = 0 from rfl]
      ring
    have hdrB : dr.B = C (sc * γ₇.2.2.1) * X 0 + C (sc * γ₇.2.2.2) := by
      change revPoly (d.gl2Change g).C_p = _
      rw [hC_g]
      simp only [E₀, revPoly, map_add, map_mul, rename_C, rename_X, sc,
        show Fin.rev (7 : Fin 8) = 0 from rfl]
      ring
    have hdet_r : (sc * γ₇.1) * (sc * γ₇.2.2.2) - (sc * γ₇.2.1) * (sc * γ₇.2.2.1) ≠ 0 := by
      have hid : (sc * γ₇.1) * (sc * γ₇.2.2.2) - (sc * γ₇.2.1) * (sc * γ₇.2.2.1) = sc ^ 2 * gdet γ₇ := by
        simp only [gdet]; ring
      rw [hid]; exact mul_ne_zero (pow_ne_zero 2 hsc) hγ₇
    have hdrC : C m.2.2.1 * ((C a₁ * X 7 + C a₀) + C lam * (C c₁ * X 7 + C c₀) * (X 1 - X 2 + X 3)) +
        C (-m.1) * (C c₁ * X 7 + C c₀) = C 1 * dr.C_p := by
      change _ = C 1 * (-revPoly (d.gl2Change g).B)
      simp only [ParityPencilData.gl2Change, g, gadj, revPoly, hA, hB, map_one, one_mul,
        map_add, map_sub, map_mul, map_neg, rename_C, rename_X,
        show Fin.rev (0 : Fin 8) = 7 from rfl, show Fin.rev (4 : Fin 8) = 3 from rfl,
        show Fin.rev (5 : Fin 8) = 2 from rfl, show Fin.rev (6 : Fin 8) = 1 from rfl]
      ring
    have hdrD : C (-m.2.2.2) * ((C a₁ * X 7 + C a₀) + C lam * (C c₁ * X 7 + C c₀) * (X 1 - X 2 + X 3)) +
        C m.2.1 * (C c₁ * X 7 + C c₀) = C 1 * dr.D := by
      change _ = C 1 * (-revPoly (d.gl2Change g).A)
      simp only [ParityPencilData.gl2Change, g, gadj, revPoly, hA, hB, map_one, one_mul,
        map_add, map_sub, map_mul, map_neg, rename_C, rename_X,
        show Fin.rev (0 : Fin 8) = 7 from rfl, show Fin.rev (4 : Fin 8) = 3 from rfl,
        show Fin.rev (5 : Fin 8) = 2 from rfl, show Fin.rev (6 : Fin 8) = 1 from rfl]
      ring
    have hsc_g3 := c1_eq_zero_of_A1_B1 dr (irreducible_revPoly hirr_g) (polyMA_revPoly hMA_g)
      (vars_revPoly_eq_univ hvars_g) ((genericAgree_revPoly_iff hirr_g hMA_g hvars_g).mpr hGA_g)
      hdet_r hs₇ hdrA hdrB (m := (-m.2.2.2, m.2.1, m.2.2.1, -m.1)) (γ₇ := (a₁, a₀, c₁, c₀))
      (by simpa [gdet, mul_comm] using hm) hdet0 hlam 1 one_ne_zero hdrC hdrD
    exact (mul_eq_zero.mp hsc_g3).resolve_left hsc
  -- Step 3: With `c₁ = 0 ∧ γ₇.2.2.1 = 0`, `P.totalDegree ≤ 2`, and `slopePoly` at slot `4` forces `m.2.2.1 = 0`,
  -- giving `P.totalDegree ≤ 1`, hence `IrrClass P`!
  have hc0 : c₀ ≠ 0 := fun h0 ↦ hdet0 (by simp [hc1, h0])
  have hg1 : γ₇.1 ≠ 0 := fun h1 ↦ hγ₇ (by simp [h1, hg3, gdet])
  have hg4 : γ₇.2.2.2 ≠ 0 := fun h4 ↦ hγ₇ (by simp [hg3, h4, gdet])
  have hA_lin : d.A.totalDegree ≤ 1 := by
    rw [hA, hc1]; simp only [map_zero, zero_mul, zero_add]
    refine (totalDegree_add _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))) ?_)
    rw [mul_assoc]
    refine (totalDegree_mul _ _).trans (by
      rw [totalDegree_C, zero_add]
      refine (totalDegree_mul _ _).trans (by
        rw [totalDegree_C, zero_add]
        exact (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le (by simp) (by simp))) (by simp))))
  have hN_lin : N₀.totalDegree ≤ 1 := by
    simp only [N₀, Uo, hg3, map_zero, zero_mul, zero_add]
    refine (totalDegree_add _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))) ?_)
    rw [mul_assoc]
    refine (totalDegree_mul _ _).trans (by
      rw [totalDegree_C, zero_add]
      refine (totalDegree_mul _ _).trans (by
        rw [totalDegree_C, zero_add]
        exact (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le (by simp) (by simp))) (by simp))))
  have hC_lin : d.C_p.totalDegree ≤ 1 := by
    have h1 : (C κ * d.C_p).totalDegree ≤ 1 := by
      rw [← hC_eq]; simp only [E₀, hg3, map_zero, zero_mul, zero_add]
      exact (totalDegree_add _ _).trans (max_le
        ((totalDegree_mul _ _).trans (by simp only [totalDegree_C, zero_add]; exact hN_lin))
        ((totalDegree_mul _ _).trans (by simp)))
    rwa [totalDegree_mul_eq_add (C_ne_zero.mpr hκ) (d.C_ne_zero hirr hvars), totalDegree_C, zero_add] at h1
  have hD_lin : d.D.totalDegree ≤ 1 := by
    have h1 : (C κ * d.D).totalDegree ≤ 1 := by
      rw [← hD_eq]; simp only [E₀, hg3, map_zero, zero_mul, zero_add]
      exact (totalDegree_add _ _).trans (max_le
        ((totalDegree_mul _ _).trans (by simp only [totalDegree_C, zero_add]; exact hN_lin))
        ((totalDegree_mul _ _).trans (by simp)))
    rwa [totalDegree_mul_eq_add (C_ne_zero.mpr hκ) (d.D_ne_zero hirr hvars), totalDegree_C, zero_add] at h1
  have hP_deg2 : P.totalDegree ≤ 2 := by
    rw [d.hP_eq, hB, hc1, map_zero, zero_mul, zero_add]
    exact (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by omega))
      ((totalDegree_mul _ _).trans (by simp only [totalDegree_C, zero_add]; omega)))
  have hm3 : m.2.2.1 = 0 := by
    have h0 := slopePoly_coeff_eq_zero_of_ga_deg2 hirr hMA hP_deg2 hvars hGA
      (v := 4) (by decide) (by decide)
    rw [slopePoly_eq_pderiv7 hMA] at h0
    have hP7 : C κ * pderiv 7 P = C (m.2.2.1 * γ₇.1) * d.A - C (m.1 * γ₇.1 * c₀) := by
      have h1 : C κ * P = d.A * (C m.2.2.1 * N₀ + C (m.2.2.2 * γ₇.2.2.2)) -
          C c₀ * (C m.1 * N₀ + C (m.2.1 * γ₇.2.2.2)) := by
        conv_lhs => rw [d.hP_eq, hB, hc1, map_zero, zero_mul, zero_add]
        have hC' : C κ * d.C_p = C m.2.2.1 * N₀ + C (m.2.2.2 * γ₇.2.2.2) := by
          rw [← hC_eq]; simp only [N₀, E₀, Uo, hg3, map_zero, zero_mul, zero_add, map_mul]
        have hD' : C κ * d.D = C m.1 * N₀ + C (m.2.1 * γ₇.2.2.2) := by
          rw [← hD_eq]; simp only [N₀, E₀, Uo, hg3, map_zero, zero_mul, zero_add, map_mul]
        linear_combination d.A * hC' - C c₀ * hD'
      have h2 := congrArg (pderiv 7) h1
      have hA7 : pderiv 7 d.A = 0 := pderiv_eq_zero_of_notMem_vars (fun h ↦ absurd (d.hA_vars h) (by decide))
      have hN7 : pderiv 7 N₀ = C γ₇.1 := by
        simp [N₀, Uo, hg3, Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_apply]
      simp only [Derivation.leibniz, smul_eq_mul, pderiv_C, map_sub, map_add, hA7, hN7,
        zero_mul, zero_add, add_zero, mul_zero, map_mul] at h2 ⊢
      linear_combination h2
    have hval := congrArg (fun Q : MvPolynomial (Fin 8) K ↦ Q.coeff (Finsupp.single 4 1)) hP7
    rw [coeff_C_mul, h0, mul_zero, hA, hc1] at hval
    have hexp : (C (m.2.2.1 * γ₇.1) * (C a₁ * X 0 + C a₀ + C lam * (C 0 * X 0 + C c₀) * (X 4 - X 5 + X 6)) -
        C (m.1 * γ₇.1 * c₀) : MvPolynomial (Fin 8) K) =
        C (m.2.2.1 * γ₇.1 * a₁) * X 0 + C (m.2.2.1 * γ₇.1 * lam * c₀) * X 4 +
        C (-(m.2.2.1 * γ₇.1 * lam * c₀)) * X 5 + C (m.2.2.1 * γ₇.1 * lam * c₀) * X 6 +
        C (m.2.2.1 * γ₇.1 * a₀ - m.1 * γ₇.1 * c₀) := by simp only [map_mul, map_sub, map_neg, map_zero]; ring
    rw [hexp] at hval
    simp only [MvPolynomial.coeff_add, coeff_C_mul, coeff_C, coeff_X,
      show (0 : Fin 8 →₀ ℕ) ≠ Finsupp.single 4 1 from (Finsupp.single_ne_zero.mpr one_ne_zero).symm,
      show Finsupp.single (0 : Fin 8) 1 ≠ Finsupp.single 4 1 by intro h; exact absurd ((Finsupp.single_left_inj one_ne_zero).mp h) (by decide),
      show Finsupp.single (5 : Fin 8) 1 ≠ Finsupp.single 4 1 by intro h; exact absurd ((Finsupp.single_left_inj one_ne_zero).mp h) (by decide),
      show Finsupp.single (6 : Fin 8) 1 ≠ Finsupp.single 4 1 by intro h; exact absurd ((Finsupp.single_left_inj one_ne_zero).mp h) (by decide),
      ↓reduceIte, mul_zero, mul_one, zero_add, add_zero] at hval
    have hprod : m.2.2.1 * (γ₇.1 * lam * c₀) = 0 := by linear_combination -hval
    exact (mul_eq_zero.mp hprod).resolve_right (mul_ne_zero (mul_ne_zero hg1 hlam) hc0)
  -- Now `C_p = C (m.2.2.2 * γ₇.2.2.2 / κ)` (constant!) and `B = C c₀` (constant!), so `P.totalDegree ≤ 1`!
  have hP_deg1 : P.totalDegree ≤ 1 := by
    have hC_const : d.C_p = C (m.2.2.2 * γ₇.2.2.2 / κ) := by
      apply mul_left_cancel₀ (C_ne_zero.mpr hκ)
      rw [← hC_eq, hm3, ← map_mul, mul_div_cancel₀ _ hκ]
      simp only [E₀, hg3, map_zero, zero_mul, zero_add, map_mul]
    rw [d.hP_eq, hB, hc1, hC_const, map_zero, zero_mul, zero_add]
    exact (totalDegree_sub _ _).trans (max_le
      ((totalDegree_mul _ _).trans (by simp only [totalDegree_C, add_zero]; exact hA_lin))
      ((totalDegree_mul _ _).trans (by simp only [totalDegree_C, zero_add]; exact hD_lin)))
  exact irrClass_of_totalDegree_le_one hP_deg1 hvars hGA

/-! ## 5. Homogeneous `(A3, B3)` normal form and `irrClass_of_A3_B3` -/

/-- Explicit `(A3, B3)` polynomial `A * (m₃ N₀ + m₄ E₀) - B * (m₁ N₀ + m₂ E₀)` where
`A = (a₁ X₀ + a₀) X₄ X₆`, `B = (c₁ X₀ + c₀) X₅`, `N₀ = (γ₁ X₇ + γ₂) X₁ X₃`, `E₀ = (γ₃ X₇ + γ₄) X₂`. -/
def a3b3Poly (a₁ a₀ c₁ c₀ : K) (m γ : K × K × K × K) : MvPolynomial (Fin 8) K :=
  ((C a₁ * X 0 + C a₀) * X 4 * X 6) *
    (C m.2.2.1 * ((C γ.1 * X 7 + C γ.2.1) * X 1 * X 3) + C m.2.2.2 * ((C γ.2.2.1 * X 7 + C γ.2.2.2) * X 2)) -
  ((C c₁ * X 0 + C c₀) * X 5) *
    (C m.1 * ((C γ.1 * X 7 + C γ.2.1) * X 1 * X 3) + C m.2.1 * ((C γ.2.2.1 * X 7 + C γ.2.2.2) * X 2))

/-- Homogenized `(A3, B3)` evaluation in any `K`-algebra `A`. -/
def a3b3H {A : Type*} [CommRing A] [Algebra K A] (a₁ a₀ c₁ c₀ : K) (m γ : K × K × K × K)
    (N D : Fin 8 → A) : A :=
  ((algebraMap K A a₁ * N 0 + algebraMap K A a₀ * D 0) * N 4 * D 5 * N 6) *
    (algebraMap K A m.2.2.1 * ((algebraMap K A γ.1 * N 7 + algebraMap K A γ.2.1 * D 7) * N 1 * D 2 * N 3) +
     algebraMap K A m.2.2.2 * ((algebraMap K A γ.2.2.1 * N 7 + algebraMap K A γ.2.2.2 * D 7) * D 1 * N 2 * D 3)) -
  ((algebraMap K A c₁ * N 0 + algebraMap K A c₀ * D 0) * D 4 * N 5 * D 6) *
    (algebraMap K A m.1 * ((algebraMap K A γ.1 * N 7 + algebraMap K A γ.2.1 * D 7) * N 1 * D 2 * N 3) +
     algebraMap K A m.2.1 * ((algebraMap K A γ.2.2.1 * N 7 + algebraMap K A γ.2.2.2 * D 7) * D 1 * N 2 * D 3))

private theorem polyMA_a3b3Poly (a₁ a₀ c₁ c₀ : K) (m γ : K × K × K × K) :
    PolyMA (a3b3Poly a₁ a₀ c₁ c₀ m γ) := by
  have hX : ∀ i : Fin 8, PolyMA (X i : MvPolynomial (Fin 8) K) := fun i v ↦ by
    rw [degreeOf_X]; split_ifs <;> omega
  have hA : PolyMA (((C a₁ * X 0 + C a₀) * X 4 * X 6) : MvPolynomial (Fin 8) K) := by
    have h04 : PolyMA ((C a₁ * X 0 + C a₀) * X 4) :=
      polyMA_mul_disj (polyMA_lin_X a₁ a₀ 0) (hX 4) (Disjoint.mono (vars_lin_X a₁ a₀ 0) (by rw [vars_X]) (by decide))
    have hv04 : ((C a₁ * X 0 + C a₀) * X 4 : MvPolynomial (Fin 8) K).vars ⊆ {0, 4} := by
      classical exact (vars_mul _ _).trans (union_subset ((vars_lin_X a₁ a₀ 0).trans (by decide)) (by rw [vars_X]; decide))
    exact polyMA_mul_disj h04 (hX 6) (Disjoint.mono hv04 (by rw [vars_X]) (by decide))
  have hB : PolyMA (((C c₁ * X 0 + C c₀) * X 5) : MvPolynomial (Fin 8) K) :=
    polyMA_mul_disj (polyMA_lin_X c₁ c₀ 0) (hX 5) (Disjoint.mono (vars_lin_X c₁ c₀ 0) (by rw [vars_X]) (by decide))
  have hN : PolyMA (((C γ.1 * X 7 + C γ.2.1) * X 1 * X 3) : MvPolynomial (Fin 8) K) := by
    have h71 : PolyMA ((C γ.1 * X 7 + C γ.2.1) * X 1) :=
      polyMA_mul_disj (polyMA_lin_X γ.1 γ.2.1 7) (hX 1) (Disjoint.mono (vars_lin_X γ.1 γ.2.1 7) (by rw [vars_X]) (by decide))
    have hv71 : ((C γ.1 * X 7 + C γ.2.1) * X 1 : MvPolynomial (Fin 8) K).vars ⊆ {1, 7} := by
      classical exact (vars_mul _ _).trans (union_subset ((vars_lin_X γ.1 γ.2.1 7).trans (by decide)) (by rw [vars_X]; decide))
    exact polyMA_mul_disj h71 (hX 3) (Disjoint.mono hv71 (by rw [vars_X]) (by decide))
  have hE : PolyMA (((C γ.2.2.1 * X 7 + C γ.2.2.2) * X 2) : MvPolynomial (Fin 8) K) :=
    polyMA_mul_disj (polyMA_lin_X γ.2.2.1 γ.2.2.2 7) (hX 2) (Disjoint.mono (vars_lin_X γ.2.2.1 γ.2.2.2 7) (by rw [vars_X]) (by decide))
  have hvA : (((C a₁ * X 0 + C a₀) * X 4 * X 6) : MvPolynomial (Fin 8) K).vars ⊆ evenSlots := by
    classical exact (vars_mul _ _).trans (union_subset
      ((vars_mul _ _).trans (union_subset ((vars_lin_X a₁ a₀ 0).trans (by decide)) (by rw [vars_X]; decide)))
      (by rw [vars_X]; decide))
  have hvB : (((C c₁ * X 0 + C c₀) * X 5) : MvPolynomial (Fin 8) K).vars ⊆ evenSlots := by
    classical exact (vars_mul _ _).trans (union_subset ((vars_lin_X c₁ c₀ 0).trans (by decide)) (by rw [vars_X]; decide))
  have hvN : (((C γ.1 * X 7 + C γ.2.1) * X 1 * X 3) : MvPolynomial (Fin 8) K).vars ⊆ oddSlots := by
    classical exact (vars_mul _ _).trans (union_subset
      ((vars_mul _ _).trans (union_subset ((vars_lin_X γ.1 γ.2.1 7).trans (by decide)) (by rw [vars_X]; decide)))
      (by rw [vars_X]; decide))
  have hvE : (((C γ.2.2.1 * X 7 + C γ.2.2.2) * X 2) : MvPolynomial (Fin 8) K).vars ⊆ oddSlots := by
    classical exact (vars_mul _ _).trans (union_subset ((vars_lin_X γ.2.2.1 γ.2.2.2 7).trans (by decide)) (by rw [vars_X]; decide))
  have h1 := polyMA_mul_disj hA (polyMA_linComb m.2.2.1 m.2.2.2 hN hE)
    (Disjoint.mono hvA (vars_linComb m.2.2.1 m.2.2.2 hvN hvE) disjoint_evenSlots_oddSlots)
  have h2 := polyMA_mul_disj hB (polyMA_linComb m.1 m.2.1 hN hE)
    (Disjoint.mono hvB (vars_linComb m.1 m.2.1 hvN hvE) disjoint_evenSlots_oddSlots)
  intro v; exact (degreeOf_sub_le v _ _).trans (max_le (h1 v) (h2 v))

private theorem homog_a3b3Poly [Infinite K] {A : Type*} [CommRing A] [Algebra K A]
    (a₁ a₀ c₁ c₀ : K) (m γ : K × K × K × K) (N D : Fin 8 → A) :
    homog (evalP (a3b3Poly a₁ a₀ c₁ c₀ m γ)) N D = a3b3H a₁ a₀ c₁ c₀ m γ N D := by
  let N0 : Fin 8 → MvPolynomial (Fin 16) K := fun k ↦ X ⟨k.val, by omega⟩
  let D0 : Fin 8 → MvPolynomial (Fin 16) K := fun k ↦ X ⟨k.val + 8, by omega⟩
  let φ : MvPolynomial (Fin 16) K →ₐ[K] A :=
    aeval (fun i : Fin 16 ↦ if h : i.val < 8 then N ⟨i.val, h⟩ else D ⟨i.val - 8, by omega⟩)
  have hgen : homog (evalP (a3b3Poly a₁ a₀ c₁ c₀ m γ)) N0 D0 = a3b3H a₁ a₀ c₁ c₀ m γ N0 D0 := by
    have hD_ne : ∀ k : Fin 8, toRat (D0 k) ≠ 0 := fun k ↦ toRat_ne_zero_iff.mpr (X_ne_zero _)
    apply toRat_injective
    have hhom := homog_evalP_eq_prod_mul_aeval (polyMA_a3b3Poly a₁ a₀ c₁ c₀ m γ)
      (fun k ↦ toRat (N0 k)) (fun k ↦ toRat (D0 k)) hD_ne
    have hmap := map_homog (IsScalarTower.toAlgHom K (MvPolynomial (Fin 16) K) (RatF (Fin 16) K))
      (evalP (a3b3Poly a₁ a₀ c₁ c₀ m γ)) N0 D0
    change IsScalarTower.toAlgHom K (MvPolynomial (Fin 16) K) (RatF (Fin 16) K) _ = _
    rw [hmap]
    change homog (evalP (a3b3Poly a₁ a₀ c₁ c₀ m γ)) (fun k ↦ toRat (N0 k)) (fun k ↦ toRat (D0 k)) = _
    rw [hhom, Fin.prod_univ_eight]
    have htoC16 : ∀ c : K, toRat (C c : MvPolynomial (Fin 16) K) = algebraMap K (RatF (Fin 16) K) c := fun _ ↦ rfl
    have hto16 : ∀ p : MvPolynomial (Fin 16) K, algebraMap (MvPolynomial (Fin 16) K) (RatF (Fin 16) K) p = toRat p := fun _ ↦ rfl
    simp only [a3b3Poly, a3b3H, MvPolynomial.algebraMap_eq, map_sub, map_add, map_mul, aeval_C, aeval_X,
      IsScalarTower.coe_toAlgHom', AlgHom.commutes, hto16, toRat_sub, toRat_add, toRat_mul, htoC16]
    have h0 := hD_ne 0; have h1 := hD_ne 1; have h2 := hD_ne 2; have h3 := hD_ne 3
    have h4 := hD_ne 4; have h5 := hD_ne 5; have h6 := hD_ne 6; have h7 := hD_ne 7
    field_simp [h0, h1, h2, h3, h4, h5, h6, h7]
  have h := congrArg φ hgen
  rw [map_homog] at h
  have hφN : (fun k ↦ φ (N0 k)) = N := by ext k; simp [φ, N0, k.isLt]
  have hφD : (fun k ↦ φ (D0 k)) = D := by
    ext k; simp [φ, D0, show ¬(k.val + 8 < 8) by omega]
  change homog (evalP (a3b3Poly a₁ a₀ c₁ c₀ m γ)) (fun k ↦ φ (N0 k)) (fun k ↦ φ (D0 k)) = _ at h
  rw [hφN, hφD] at h
  rw [h]
  simp only [a3b3H, map_sub, map_add, map_mul, AlgHom.commutes]
  have hφN' : ∀ k, φ (N0 k) = N k := fun k ↦ congrFun hφN k
  have hφD' : ∀ k, φ (D0 k) = D k := fun k ↦ congrFun hφD k
  simp only [hφN', hφD']

private theorem aeval_lowerB_a3b3Poly [Infinite K] {A : Type*} [CommRing A] [Algebra K A]
    (a₁ a₀ c₁ c₀ : K) (m γ : K × K × K × K) (z : Fin 11 → A) (ℓ : Fin 4) :
    aeval z (lowerB (evalP (a3b3Poly a₁ a₀ c₁ c₀ m γ)) ℓ) =
      ((algebraMap K A a₁ * z (faceMap ℓ 0) + algebraMap K A a₀) * z (faceMap ℓ 4) * z (faceMap ℓ 6)) *
        (algebraMap K A m.2.2.1 * (algebraMap K A γ.2.1 * z (faceMap ℓ 1) * z (faceMap ℓ 3)) +
         algebraMap K A m.2.2.2 * (algebraMap K A γ.2.2.2 * z (faceMap ℓ 2))) -
      ((algebraMap K A c₁ * z (faceMap ℓ 0) + algebraMap K A c₀) * z (faceMap ℓ 5)) *
        (algebraMap K A m.1 * (algebraMap K A γ.2.1 * z (faceMap ℓ 1) * z (faceMap ℓ 3)) +
         algebraMap K A m.2.1 * (algebraMap K A γ.2.2.2 * z (faceMap ℓ 2))) := by
  have hMA := polyMA_a3b3Poly a₁ a₀ c₁ c₀ m γ
  rw [lowerB_eq_rename_evalVarZero7 hMA ℓ, aeval_rename, evalVarZero]
  have hcomp : (aeval (z ∘ faceMap ℓ)).comp (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0)) =
      aeval (fun s : Fin 8 ↦ if s = 7 then 0 else z (faceMap ℓ s)) := by
    apply MvPolynomial.algHom_ext; intro s; by_cases hs : s = 7 <;> simp [hs]
  rw [show aeval (z ∘ faceMap ℓ) (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) (a3b3Poly a₁ a₀ c₁ c₀ m γ)) =
      aeval (fun s : Fin 8 ↦ if s = 7 then 0 else z (faceMap ℓ s)) (a3b3Poly a₁ a₀ c₁ c₀ m γ) from
      AlgHom.congr_fun hcomp _]
  simp only [a3b3Poly, map_sub, map_add, map_mul, aeval_C, aeval_X,
    show (0 : Fin 8) ≠ 7 by decide, show (1 : Fin 8) ≠ 7 by decide, show (2 : Fin 8) ≠ 7 by decide,
    show (3 : Fin 8) ≠ 7 by decide, show (4 : Fin 8) ≠ 7 by decide, show (5 : Fin 8) ≠ 7 by decide,
    show (6 : Fin 8) ≠ 7 by decide, ↓reduceIte, mul_zero, zero_add]

private theorem aeval_lowerA_a3b3Poly [Infinite K] {A : Type*} [CommRing A] [Algebra K A]
    (a₁ a₀ c₁ c₀ : K) (m γ : K × K × K × K) (z : Fin 11 → A) (ℓ : Fin 4) :
    aeval z (lowerA (evalP (a3b3Poly a₁ a₀ c₁ c₀ m γ)) ℓ) =
      ((algebraMap K A a₁ * z (faceMap ℓ 0) + algebraMap K A a₀) * z (faceMap ℓ 4) * z (faceMap ℓ 6)) *
        (algebraMap K A m.2.2.1 * (algebraMap K A γ.1 * z (faceMap ℓ 1) * z (faceMap ℓ 3)) +
         algebraMap K A m.2.2.2 * (algebraMap K A γ.2.2.1 * z (faceMap ℓ 2))) -
      ((algebraMap K A c₁ * z (faceMap ℓ 0) + algebraMap K A c₀) * z (faceMap ℓ 5)) *
        (algebraMap K A m.1 * (algebraMap K A γ.1 * z (faceMap ℓ 1) * z (faceMap ℓ 3)) +
         algebraMap K A m.2.1 * (algebraMap K A γ.2.2.1 * z (faceMap ℓ 2))) := by
  have hMA := polyMA_a3b3Poly a₁ a₀ c₁ c₀ m γ
  rw [lowerA_eq_rename_pderiv7 hMA ℓ, aeval_rename]
  have hd7 : pderiv 7 (a3b3Poly a₁ a₀ c₁ c₀ m γ) =
      ((C a₁ * X 0 + C a₀) * X 4 * X 6) *
        (C m.2.2.1 * (C γ.1 * X 1 * X 3) + C m.2.2.2 * (C γ.2.2.1 * X 2)) -
      ((C c₁ * X 0 + C c₀) * X 5) *
        (C m.1 * (C γ.1 * X 1 * X 3) + C m.2.1 * (C γ.2.2.1 * X 2)) := by
    simp only [a3b3Poly, map_sub, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X, Pi.single_apply,
      show (0 : Fin 8) ≠ 7 by decide, show (1 : Fin 8) ≠ 7 by decide, show (2 : Fin 8) ≠ 7 by decide,
      show (3 : Fin 8) ≠ 7 by decide, show (4 : Fin 8) ≠ 7 by decide, show (5 : Fin 8) ≠ 7 by decide,
      show (6 : Fin 8) ≠ 7 by decide, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add, sub_self]; ring
  rw [hd7]
  simp only [map_sub, map_add, map_mul, aeval_C, aeval_X, Function.comp_apply]

set_option maxHeartbeats 2400000 in
/-- Key reduction lemma for `(A3, B3)`: `c₁ * c₀ = 0` ALWAYS! -/
private theorem c1_mul_c0_eq_zero_of_A3_B3 [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    {a₁ a₀ c₁ c₀ : K} (hdet0 : a₁ * c₀ - a₀ * c₁ ≠ 0)
    (hA : d.A = (C a₁ * X 0 + C a₀) * X 4 * X 6)
    (hB : d.B = (C c₁ * X 0 + C c₀) * X 5)
    {m γ : K × K × K × K} (hm : gdet m ≠ 0) (hγ : gdet γ ≠ 0)
    (κ : K) (hκ : κ ≠ 0)
    (hC_eq : C m.2.2.1 * ((C γ.1 * X 7 + C γ.2.1) * X 1 * X 3) +
        C m.2.2.2 * ((C γ.2.2.1 * X 7 + C γ.2.2.2) * X 2) = C κ * d.C_p)
    (hD_eq : C m.1 * ((C γ.1 * X 7 + C γ.2.1) * X 1 * X 3) +
        C m.2.1 * ((C γ.2.2.1 * X 7 + C γ.2.2.2) * X 2) = C κ * d.D) : c₁ * c₀ = 0 := by
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  by_contra hc10
  have hc1 : c₁ ≠ 0 := left_ne_zero_of_mul hc10
  have hc0 : c₀ ≠ 0 := right_ne_zero_of_mul hc10
  let N₀ : MvPolynomial (Fin 8) K := (C γ.1 * X 7 + C γ.2.1) * X 1 * X 3
  let E₀ : MvPolynomial (Fin 8) K := (C γ.2.2.1 * X 7 + C γ.2.2.2) * X 2
  have hP_a3b3 : C κ * P = a3b3Poly a₁ a₀ c₁ c₀ m γ := by
    rw [d.hP_eq, a3b3Poly, ← hA, ← hB]; linear_combination -d.A * hC_eq + d.B * hD_eq
  have hGA_a3b3 : GenericAgree (evalP (a3b3Poly a₁ a₀ c₁ c₀ m γ)) := by
    rw [← hP_a3b3]; exact (genericAgree_C_mul_iff hMA hκ).mpr hGA
  have hcr01 := crossPoly_eq_zero_of_genericAgree (polyMA_a3b3Poly a₁ a₀ c₁ c₀ m γ) hGA_a3b3 0 1
  have hev_cr : ∀ z : Fin 11 → Polynomial K,
      crossRep (evalP (a3b3Poly a₁ a₀ c₁ c₀ m γ)) z
        (fun ℓ ↦ -aeval z (lowerB (evalP (a3b3Poly a₁ a₀ c₁ c₀ m γ)) ℓ))
        (fun ℓ ↦ aeval z (lowerA (evalP (a3b3Poly a₁ a₀ c₁ c₀ m γ)) ℓ)) 0 1 = 0 := fun z ↦ by
    have h := congrArg (aeval z) hcr01
    rw [aeval_crossPoly, map_zero] at h; simpa only [aeval_X] using h
  -- Split into nondegenerate (`pderiv 7 C_p ≠ 0 ∧ evalVarZero 7 C_p ≠ 0`) vs the 4 degenerate subcases!
  by_cases hC7 : pderiv 7 d.C_p ≠ 0
  · by_cases hC0 : evalVarZero 7 d.C_p ≠ 0
    · -- Nondegenerate: use `not_ga_of_slot0_pole` at `t₀ = -c₀ / c₁`!
      let t₀ : K := -c₀ / c₁
      have hB0 : evalSlot0_8 t₀ d.B = 0 := by
        rw [hB, evalSlot0_8]; simp only [map_mul, map_add, aeval_C, aeval_X, Function.update_self,
          Function.update_of_ne (show (5 : Fin 8) ≠ 0 by decide), MvPolynomial.algebraMap_eq]
        rw [← map_mul, ← map_add, show c₁ * t₀ + c₀ = 0 by simp only [t₀]; field_simp [hc1]; ring, map_zero, zero_mul]
      have hA0 : evalSlot0_8 t₀ d.A ≠ 0 := by
        rw [hA, evalSlot0_8]; simp only [map_mul, map_add, aeval_C, aeval_X, Function.update_self,
          Function.update_of_ne (show (4 : Fin 8) ≠ 0 by decide),
          Function.update_of_ne (show (6 : Fin 8) ≠ 0 by decide), MvPolynomial.algebraMap_eq]
        rw [← map_mul, ← map_add]
        have hne_a : a₁ * t₀ + a₀ ≠ 0 := fun h0 ↦ hdet0 (by
          simp only [t₀] at h0; apply mul_left_cancel₀ (inv_ne_zero hc1); field_simp [hc1] at h0 ⊢; linear_combination -h0)
        exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hne_a) (X_ne_zero 4)) (X_ne_zero 6)
      let y₀ : Fin 4 → RatF (Fin 11) K := fun ℓ ↦
        -toRat (rename (faceMap ℓ) (evalVarZero 7 d.C_p)) / toRat (rename (faceMap ℓ) (pderiv 7 d.C_p))
      let upC : Fin 4 → Fin 8 → RatF (Fin 11) K := fun u s ↦
        if h : s.val < 4 then toRat (X (rawIdx u ⟨s.val, h⟩))
        else if h' : s.val < 7 then y₀ (upperLow u ⟨s.val - 4, by omega⟩)
        else -aeval (fun r : Fin 8 ↦
            if hr : r.val < 4 then toRat (X (rawIdx u ⟨r.val, hr⟩))
            else if hr' : r.val < 7 then y₀ (upperLow u ⟨r.val - 4, by omega⟩) else 0) P /
          aeval (fun r : Fin 8 ↦
            if hr : r.val < 4 then toRat (X (rawIdx u ⟨r.val, hr⟩))
            else if hr' : r.val < 7 then y₀ (upperLow u ⟨r.val - 4, by omega⟩) else 0) (pderiv 7 P)
      have hloInj_eq : ∀ (ℓ : Fin 4) (s : Fin 8), s ≠ 7 → loInj ℓ s = faceMap ℓ s := by decide
      have hren_ne : ∀ (ℓ : Fin 4) (Q : MvPolynomial (Fin 8) K), Q ≠ 0 → (7 : Fin 8) ∉ Q.vars →
          rename (faceMap ℓ) Q ≠ 0 := fun ℓ Q hQ h7Q h0 ↦ by
        have hlo : rename (loInj ℓ) Q = 0 := by
          rw [← h0, rename_eq_aeval, rename_eq_aeval]
          exact aeval_congr_vars fun s hs ↦ congrArg X (hloInj_eq ℓ s (fun h ↦ h7Q (h ▸ hs)))
        exact hQ (rename_injective (loInj ℓ) (loInj_injective ℓ) (hlo.trans (map_zero _).symm))
      have hy₀_ne : ∀ ℓ : Fin 4, y₀ ℓ ≠ 0 := fun ℓ ↦
        div_ne_zero (neg_ne_zero.mpr (toRat_ne_zero_iff.mpr (hren_ne ℓ _ hC0 (notMem_vars_evalVarZero 7 d.C_p))))
          (toRat_ne_zero_iff.mpr (hren_ne ℓ _ hC7 (notMem_vars_pderiv_of_deg_le_one (d.hC_MA 7))))
      have hB_up : ∀ u : Fin 4, aeval (upC u) d.B ≠ 0 := fun u ↦ by
        rw [hB, map_mul, map_add, map_mul, aeval_C, aeval_C, aeval_X, aeval_X]
        have h0 : upC u 0 = toRat (X (rawIdx u 0)) := by simp [upC]
        have h5 : upC u 5 = y₀ (upperLow u 1) := by simp [upC]
        rw [h0, h5]
        exact mul_ne_zero (mobDen11_X_ne_zero (h := (a₁, a₀, c₁, c₀)) hdet0 (rawIdx u 0)) (hy₀_ne _)
      -- Explicit formula for `y₀ ℓ`: `y₀ ℓ = -(m₃ γ₂ u_ℓ + m₄ γ₄) / (m₃ γ₁ u_ℓ + m₄ γ₃)` where `u_ℓ = x_{ℓ,1} x_{ℓ,3} / x_{ℓ,2}`!
      let p1 : MvPolynomial (Fin 8) K := C (m.2.2.1 * γ.1) * X 1 * X 3 + C (m.2.2.2 * γ.2.2.1) * X 2
      let p0 : MvPolynomial (Fin 8) K := C (m.2.2.1 * γ.2.1) * X 1 * X 3 + C (m.2.2.2 * γ.2.2.2) * X 2
      have hp1 : C κ * pderiv 7 d.C_p = p1 := by
        have := congrArg (pderiv 7) hC_eq
        simp only [p1, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X, Pi.single_apply,
          show (1 : Fin 8) ≠ 7 by decide, show (2 : Fin 8) ≠ 7 by decide, show (3 : Fin 8) ≠ 7 by decide,
          ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add, map_mul] at this ⊢
        linear_combination -this
      have hp0 : C κ * evalVarZero 7 d.C_p = p0 := by
        have := congrArg (evalVarZero 7) hC_eq
        simp only [p0, evalVarZero, map_add, map_mul, aeval_C, aeval_X, Function.update_self,
          Function.update_of_ne (show (1 : Fin 8) ≠ 7 by decide),
          Function.update_of_ne (show (2 : Fin 8) ≠ 7 by decide),
          Function.update_of_ne (show (3 : Fin 8) ≠ 7 by decide),
          MvPolynomial.algebraMap_eq, mul_zero, zero_add] at this ⊢
        linear_combination -this
      have hy₀_eq : ∀ ℓ : Fin 4, y₀ ℓ = -toRat (rename (faceMap ℓ) p0) / toRat (rename (faceMap ℓ) p1) := fun ℓ ↦ by
        have h1 : rename (faceMap ℓ) p1 = C κ * rename (faceMap ℓ) (pderiv 7 d.C_p) := by rw [← hp1, map_mul, rename_C]
        have h0 : rename (faceMap ℓ) p0 = C κ * rename (faceMap ℓ) (evalVarZero 7 d.C_p) := by rw [← hp0, map_mul, rename_C]
        have hκ' : algebraMap K (RatF (Fin 11) K) κ ≠ 0 := by simp [hκ]
        rw [h0, h1, toRat_mul, toRat_mul]
        change _ = -(algebraMap K _ κ * _) / (algebraMap K _ κ * _)
        rw [← mul_neg, mul_div_mul_left _ _ hκ']
      -- Prove `r₁ A(upC u) + r₂ B(upC u) ≠ 0` for `u ∈ {0, 1}` and `(r₁, r₂) ≠ (0, 0)`!
      have hlin_comb_ne : ∀ (u : Fin 4), u = 0 ∨ u = 1 → ∀ (r₁ r₂ : K), (r₁ ≠ 0 ∨ r₂ ≠ 0) →
          algebraMap K (RatF (Fin 11) K) r₁ * aeval (upC u) d.A +
            algebraMap K (RatF (Fin 11) K) r₂ * aeval (upC u) d.B ≠ 0 := by
        intro u hu r₁ r₂ hr hcomb
        by_cases hr1 : r₁ = 0
        · rw [hr1, map_zero, zero_mul, zero_add] at hcomb
          exact mul_ne_zero (by simp [hr.resolve_left (not_not.mpr hr1)]) (hB_up u) hcomb
        by_cases hr2 : r₂ = 0
        · rw [hr2, map_zero, zero_mul, add_zero] at hcomb
          have hA_ne : aeval (upC u) d.A ≠ 0 := by
            rw [hA, map_mul, map_mul, map_add, map_mul, aeval_C, aeval_C, aeval_X, aeval_X, aeval_X]
            have h0 : upC u 0 = toRat (X (rawIdx u 0)) := by simp [upC]
            have h4 : upC u 4 = y₀ (upperLow u 0) := by simp [upC]
            have h6 : upC u 6 = y₀ (upperLow u 2) := by simp [upC]
            rw [h0, h4, h6]
            exact mul_ne_zero (mul_ne_zero (mobNum11_X_ne_zero (h := (a₁, a₀, c₁, c₀)) hdet0 (rawIdx u 0))
              (hy₀_ne _)) (hy₀_ne _)
          exact mul_ne_zero (by simp [hr1]) hA_ne hcomb
        -- Both `r₁ ≠ 0` and `r₂ ≠ 0`! Clear denominators in `r₁ (a₁ X_u + a₀) y₀(l0) y₀(l2) + r₂ (c₁ X_u + c₀) y₀(l1) = 0`!
        rw [hA, hB] at hcomb
        simp only [map_mul, map_add, aeval_C, aeval_X,
          show upC u 0 = toRat (X (rawIdx u 0)) by simp [upC],
          show upC u 4 = y₀ (upperLow u 0) by simp [upC],
          show upC u 5 = y₀ (upperLow u 1) by simp [upC],
          show upC u 6 = y₀ (upperLow u 2) by simp [upC], hy₀_eq] at hcomb
        have hp1_ne : ∀ ℓ : Fin 4, toRat (rename (faceMap ℓ) p1) ≠ 0 := fun ℓ ↦ by
          have : rename (faceMap ℓ) p1 = C κ * rename (faceMap ℓ) (pderiv 7 d.C_p) := by rw [← hp1, map_mul, rename_C]
          rw [this, toRat_mul]
          exact mul_ne_zero (by simp [hκ]) (toRat_ne_zero_iff.mpr (hren_ne ℓ _ hC7 (notMem_vars_pderiv_of_deg_le_one (d.hC_MA 7))))
        have hpoly : C r₁ * (C a₁ * X (rawIdx u 0) + C a₀) * rename (faceMap (upperLow u 0)) p0 *
            rename (faceMap (upperLow u 2)) p0 * rename (faceMap (upperLow u 1)) p1 -
            C r₂ * (C c₁ * X (rawIdx u 0) + C c₀) * rename (faceMap (upperLow u 1)) p0 *
            rename (faceMap (upperLow u 0)) p1 * rename (faceMap (upperLow u 2)) p1 =
            (0 : MvPolynomial (Fin 11) K) := by
          apply toRat_injective
          have h0 := hp1_ne (upperLow u 0); have h1 := hp1_ne (upperLow u 1); have h2 := hp1_ne (upperLow u 2)
          have htoC11 : ∀ c : K, toRat (C c : MvPolynomial (Fin 11) K) = algebraMap K (RatF (Fin 11) K) c := fun _ ↦ rfl
          field_simp [h0, h1, h2] at hcomb
          simp only [toRat_sub, toRat_mul, toRat_add, toRat_zero, htoC11]
          linear_combination hcomb
        -- Evaluate `hpoly = 0` at `x_3 = t` (for `u = 0`) or `x_4 = t` (for `u = 1`) — no, even simpler:
        -- Substitute `(X 1, X 2, X 3, X 4)` with `(X, 1, 1, 1)` for `u = 0`, or `(1, X, 1, 1)` for `u = 1`,
        -- AND `(X, 1, t, 1)` vs `(1, X, 1, t)`!
        -- Wait: on `u = 0`, `rawIdx 0 0 = 1`, `upperLow 0 = (0, 1, 2)`:
        -- `lo 0` has `(1, 2, 3)`, `lo 1` has `(1, 2, 4)`, `lo 2` has `(1, 3, 4)`!
        -- On `u = 1`, `rawIdx 1 0 = 2`, `upperLow 1 = (0, 1, 3)`:
        -- `lo 0` has `(1, 2, 3)`, `lo 1` has `(1, 2, 4)`, `lo 3` has `(2, 3, 4)`!
        -- In BOTH cases, setting `(x1, x2, x3, x4) ↦ (X, 1, s, 1)` (for `u = 0`) or `(1, X, 1, s)` (for `u = 1`)
        -- makes the `s`-variable enter `lo 0` and `lo 2` (for `u = 0`) or `lo 1` and `lo 3` (for `u = 1`)!
        -- Even better: evaluate `hpoly` in `Polynomial K` at `(x1=X, x2=1, x3=s, x4=1)` for `u=0` (and `x1=1, x2=X, x3=1, x4=s` for `u=1`):
        -- Wait: for ANY `s ≠ 0`, setting `X ↦ t` gives a degree `≤ 2` polynomial in `s`!
        -- Look at the coeff of `s²` and `s⁰` in `p0(lo0)*p0(lo2)*p1(lo1) * r1*(a1*X+a0) - p0(lo1)*p1(lo0)*p1(lo2) * r2*(c1*X+c0)`:
        -- For `u = 0`, set `(x1, x2, x3, x4) = (X, 1, Y, 1)`:
        -- `lo0`: `X 1 * X 3 = X * Y`, `X 2 = 1`
        -- `lo1`: `X 1 * X 3 = X`, `X 2 = 1`
        -- `lo2`: `X 1 * X 3 = X`, `X 2 = Y`!
        -- Notice `lo0` has `(α X Y + β)` and `lo2` has `(α X + β Y)`!
        -- Their product `(α X Y + β)(α X + β Y) = α β X Y² + (α² X² + β²) Y + α β X`!
        -- So:
        --   coeff of `Y²` = `r1*(a1 X + a0) * (m3 γ2 * m4 γ4 * X) * (m3 γ1 X + m4 γ3) - r2*(c1 X + c0) * (m3 γ2 X + m4 γ4) * (m3 γ1 * m4 γ3 * X) = 0`!
        --   coeff of `Y⁰` = SAME!
        --   coeff of `Y¹` = `r1*(a1 X + a0) * ((m3 γ2)^2 X^2 + (m4 γ4)^2) * (m3 γ1 X + m4 γ3) - r2*(c1 X + c0) * (m3 γ2 X + m4 γ4) * ((m3 γ1)^2 X^2 + (m4 γ3)^2) = 0`!
        -- Look at `coeff Y²` at `X = 0` vs `X = t`:
        -- `r1*(a1 X + a0)*(m3 γ2)(m4 γ4)*(m3 γ1 X + m4 γ3) = r2*(c1 X + c0)*(m3 γ2 X + m4 γ4)*(m3 γ1)(m4 γ3)`!
        -- If `m3*m4*γ1*γ2*γ3*γ4 ≠ 0`, setting `X = -m4 γ3 / (m3 γ1)` kills LHS ⇒ `r2 * (c1 * (-m4 γ3/(m3 γ1)) + c0) * (m4/m3) * (-gdet γ / γ1) = 0` (at most 1 value),
        -- wait: JUST USE `X = 0` on `coeff Y⁰` AND `coeff Y¹` AND `deg X`!!
        -- CHECK AT `X = 0` on `coeff Y¹`:
        --   `r1 * a0 * (m4 γ4)^2 * (m4 γ3) - r2 * c0 * (m4 γ4) * (m4 γ3)^2 = m4^3 γ3 γ4 (r1 a0 γ4 - r2 c0 γ3)`!
        -- CHECK `coeff X^4` on `coeff Y¹`:
        --   `r1 * a1 * (m3 γ2)^2 * (m3 γ1) - r2 * c1 * (m3 γ2) * (m3 γ1)^2 = m3^3 γ1 γ2 (r1 a1 γ2 - r2 c1 γ1)`!
        -- Better yet, evaluate `hpoly` at `(x_u0, x_opp, x_s, x_4)`! Let's handle `u = 0` and `u = 1` uniformly!
        let ev : K → K → MvPolynomial (Fin 11) K → K := fun xV sV ↦
          MvPolynomial.eval (fun i : Fin 11 ↦
            if u = 0 then (if i = 1 then xV else if i = 3 then sV else 1)
            else (if i = 1 then xV * xV else if i = 2 then xV else if i = 3 then sV else 1))
        have hev0 : ∀ xV sV : K, ev xV sV
            (C r₁ * (C a₁ * X (rawIdx u 0) + C a₀) * rename (faceMap (upperLow u 0)) p0 *
              rename (faceMap (upperLow u 2)) p0 * rename (faceMap (upperLow u 1)) p1 -
              C r₂ * (C c₁ * X (rawIdx u 0) + C c₀) * rename (faceMap (upperLow u 1)) p0 *
              rename (faceMap (upperLow u 0)) p1 * rename (faceMap (upperLow u 2)) p1) = 0 := fun xV sV ↦ by
          rw [hpoly]; simp [ev]
        let A0 : K := m.2.2.1 * γ.2.1; let B0 : K := m.2.2.2 * γ.2.2.2
        let A1 : K := m.2.2.1 * γ.1; let B1 : K := m.2.2.2 * γ.2.2.1
        have hAB_nz : ∀ xV sV : K, xV ≠ 0 →
            r₁ * (a₁ * xV + a₀) * (A0 * xV * sV + B0) * (A0 * xV + B0 * sV) * (A1 * xV + B1) -
            r₂ * (c₁ * xV + c₀) * (A0 * xV + B0) * (A1 * xV * sV + B1) * (A1 * xV + B1 * sV) = 0 := by
          intro xV sV hxV
          have h := hev0 xV sV
          rcases hu with rfl | rfl
          · simp only [ev, rawIdx, upperLow, faceMap, p0, p1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              map_sub, map_add, map_mul, rename_C, rename_X, eval_C, eval_X, ↓reduceIte,
              show (2 : Fin 11) ≠ 1 by decide, show (2 : Fin 11) ≠ 3 by decide,
              show (3 : Fin 11) ≠ 1 by decide, show (4 : Fin 11) ≠ 1 by decide,
              show (4 : Fin 11) ≠ 3 by decide] at h
            simp only [A0, B0, A1, B1]; linear_combination h
          · simp only [ev, rawIdx, upperLow, faceMap, p0, p1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              map_sub, map_add, map_mul, rename_C, rename_X, eval_C, eval_X, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte,
              show (2 : Fin 11) ≠ 1 by decide, show (3 : Fin 11) ≠ 1 by decide, show (3 : Fin 11) ≠ 2 by decide,
              show (4 : Fin 11) ≠ 1 by decide, show (4 : Fin 11) ≠ 2 by decide, show (4 : Fin 11) ≠ 3 by decide] at h
            apply mul_left_cancel₀ (pow_ne_zero 2 hxV)
            simp only [A0, B0, A1, B1]; linear_combination h
        have hAB_id : ∀ xV sV : K,
            r₁ * (a₁ * xV + a₀) * (A0 * xV * sV + B0) * (A0 * xV + B0 * sV) * (A1 * xV + B1) -
            r₂ * (c₁ * xV + c₀) * (A0 * xV + B0) * (A1 * xV * sV + B1) * (A1 * xV + B1 * sV) = 0 := by
          intro xV sV
          by_cases hxV : xV = 0
          · -- Polynomial in `xV` of degree `≤ 4` vanishing for all `xV ≠ 0` vanishes at `xV = 0`!
            subst hxV
            let q : Polynomial K :=
              Polynomial.C r₁ * (Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀) *
                (Polynomial.C (A0 * sV) * Polynomial.X + Polynomial.C B0) *
                (Polynomial.C A0 * Polynomial.X + Polynomial.C (B0 * sV)) *
                (Polynomial.C A1 * Polynomial.X + Polynomial.C B1) -
              Polynomial.C r₂ * (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀) *
                (Polynomial.C A0 * Polynomial.X + Polynomial.C B0) *
                (Polynomial.C (A1 * sV) * Polynomial.X + Polynomial.C B1) *
                (Polynomial.C A1 * Polynomial.X + Polynomial.C (B1 * sV))
            have hq0 : q = 0 := by
              classical
              by_contra hq
              obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (q.roots.toFinset ∪ {0})
              have ht0 : t ≠ 0 := fun h ↦ ht (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
              have hqt : q.eval t = 0 := by
                simp only [q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
                  Polynomial.eval_C, Polynomial.eval_X]
                linear_combination hAB_nz t sV ht0
              exact ht (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr hqt)))
            have h0 := congrArg (Polynomial.eval 0) hq0
            simp only [q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
              Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at h0
            linear_combination h0
          · exact hAB_nz xV sV hxV
        -- Extract `sV = 0` (`hS0`) and `sV¹` (`hS1`) equations for all `xV`!
        have hS0 : ∀ xV : K, xV ≠ 0 →
            r₁ * (a₁ * xV + a₀) * A0 * B0 * (A1 * xV + B1) -
            r₂ * (c₁ * xV + c₀) * (A0 * xV + B0) * A1 * B1 = 0 := fun xV hxV ↦ by
          apply mul_left_cancel₀ hxV
          linear_combination hAB_id xV 0
        have hS1 : ∀ xV : K,
            r₁ * (a₁ * xV + a₀) * (A0 ^ 2 * xV ^ 2 + B0 ^ 2) * (A1 * xV + B1) -
            r₂ * (c₁ * xV + c₀) * (A0 * xV + B0) * (A1 ^ 2 * xV ^ 2 + B1 ^ 2) = 0 := fun xV ↦ by
          have h2ne : (2 : K) ≠ 0 := by norm_num
          apply mul_left_cancel₀ h2ne
          linear_combination hAB_id xV 1 - hAB_id xV (-1)
        have hAB0_ne : A0 ≠ 0 ∨ B0 ≠ 0 := by
          by_contra h; push Not at h
          apply hC0; apply mul_left_cancel₀ (C_ne_zero.mpr hκ)
          rw [mul_zero, hp0]; simp [p0, show m.2.2.1 * γ.2.1 = 0 from h.1, show m.2.2.2 * γ.2.2.2 = 0 from h.2]
        have hAB1_ne : A1 ≠ 0 ∨ B1 ≠ 0 := by
          by_contra h; push Not at h
          apply hC7; apply mul_left_cancel₀ (C_ne_zero.mpr hκ)
          rw [mul_zero, hp1]; simp [p1, show m.2.2.1 * γ.1 = 0 from h.1, show m.2.2.2 * γ.2.2.1 = 0 from h.2]
        -- Helper: if `α * x + β = 0` for all `x ≠ 0` in `CharZero K`, then `α = 0 ∧ β = 0`!
        have hlin_zero : ∀ α β : K, (∀ x : K, x ≠ 0 → α * x + β = 0) → α = 0 ∧ β = 0 := fun α β h ↦ by
          have h1 := h 1 one_ne_zero; have h2 := h 2 (by norm_num)
          have hα : α = 0 := by linear_combination h2 - h1
          exact ⟨hα, by linear_combination h1 - hα⟩
        by_cases hA0z : A0 = 0
        · have hB0z : B0 ≠ 0 := hAB0_ne.resolve_left (not_not.mpr hA0z)
          by_cases hA1z : A1 = 0
          · have hB1z : B1 ≠ 0 := hAB1_ne.resolve_left (not_not.mpr hA1z)
            have hlin : ∀ x : K, (r₁ * B0 * a₁ - r₂ * B1 * c₁) * x + (r₁ * B0 * a₀ - r₂ * B1 * c₀) = 0 := fun x ↦ by
              apply mul_left_cancel₀ (mul_ne_zero hB0z hB1z)
              have h := hS1 x; rw [hA0z, hA1z] at h; linear_combination h
            have h1 := hlin 0; have h2 := hlin 1
            have hc1' : r₁ * B0 * a₁ = r₂ * B1 * c₁ := by linear_combination h2 - h1
            have hc0' : r₁ * B0 * a₀ = r₂ * B1 * c₀ := by linear_combination h1
            exact mul_ne_zero (mul_ne_zero hr1 hB0z) hdet0
              (by linear_combination c₀ * hc1' - c₁ * hc0')
          · by_cases hB1z : B1 = 0
            · have hq : ∀ x : K, x ≠ 0 → (-r₂ * B0 * A1 ^ 2 * c₁) * x ^ 2 +
                  (r₁ * B0 ^ 2 * A1 * a₁ - r₂ * B0 * A1 ^ 2 * c₀) * x + r₁ * B0 ^ 2 * A1 * a₀ = 0 := fun x hx ↦ by
                apply mul_left_cancel₀ hx
                have h := hS1 x; rw [hA0z, hB1z] at h; linear_combination h
              have e1 := hq 1 one_ne_zero; have e2 := hq 2 (by norm_num); have e3 := hq 3 (by norm_num)
              have hlead : (2 : K) * (-r₂ * B0 * A1 ^ 2 * c₁) = 0 := by linear_combination e3 - 2 * e2 + e1
              exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) ≠ 0) (neg_ne_zero.mpr hr2))
                hB0z) (pow_ne_zero 2 hA1z)) hc1 (by linear_combination hlead)
            · have h1 := hlin_zero (-(r₂ * B0 * A1 * B1 * c₁)) (-(r₂ * B0 * A1 * B1 * c₀))
                (fun x hx ↦ by have h := hS0 x hx; rw [hA0z] at h; linear_combination h)
              exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hr2 hB0z) hA1z) hB1z) hc1
                (neg_eq_zero.mp h1.1)
        · by_cases hB0z : B0 = 0
          · by_cases hB1z : B1 = 0
            · have hA1z : A1 ≠ 0 := hAB1_ne.resolve_right (not_not.mpr hB1z)
              have hlin : ∀ x : K, x ≠ 0 → (r₁ * A0 * a₁ - r₂ * A1 * c₁) * x + (r₁ * A0 * a₀ - r₂ * A1 * c₀) = 0 := fun x hx ↦ by
                apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hA0z hA1z) (pow_ne_zero 3 hx))
                have h := hS1 x; rw [hB0z, hB1z] at h; linear_combination h
              obtain ⟨hc1', hc0'⟩ := hlin_zero _ _ hlin
              exact mul_ne_zero (mul_ne_zero hr1 hA0z) hdet0
                (by linear_combination c₀ * hc1' - c₁ * hc0')
            · by_cases hA1z : A1 = 0
              · have hq : ∀ x : K, x ≠ 0 → (r₁ * A0 ^ 2 * B1 * a₁) * x ^ 2 +
                    (r₁ * A0 ^ 2 * B1 * a₀ - r₂ * A0 * B1 ^ 2 * c₁) * x + (-r₂ * A0 * B1 ^ 2 * c₀) = 0 := fun x hx ↦ by
                  apply mul_left_cancel₀ hx
                  have h := hS1 x; rw [hB0z, hA1z] at h; linear_combination h
                have e1 := hq 1 one_ne_zero; have e2 := hq 2 (by norm_num); have e3 := hq 3 (by norm_num)
                have hconst : -r₂ * A0 * B1 ^ 2 * c₀ = 0 := by linear_combination 3 * e1 - 3 * e2 + e3
                exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hr2) hA0z) (pow_ne_zero 2 hB1z)) hc0 hconst
              · have h1 := hlin_zero (-(r₂ * A0 * A1 * B1 * c₁)) (-(r₂ * A0 * A1 * B1 * c₀))
                  (fun x hx ↦ by apply mul_left_cancel₀ hx; have h := hS0 x hx; rw [hB0z] at h; linear_combination h)
                exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hr2 hA0z) hA1z) hB1z) hc1
                  (neg_eq_zero.mp h1.1)
          · by_cases hA1z : A1 = 0
            · have hB1z : B1 ≠ 0 := hAB1_ne.resolve_left (not_not.mpr hA1z)
              have h1 := hlin_zero (r₁ * A0 * B0 * B1 * a₁) (r₁ * A0 * B0 * B1 * a₀)
                (fun x hx ↦ by have h := hS0 x hx; rw [hA1z] at h; linear_combination h)
              have ha1 : a₁ = 0 := (mul_eq_zero.mp h1.1).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hr1 hA0z) hB0z) hB1z)
              have ha0 : a₀ = 0 := (mul_eq_zero.mp h1.2).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hr1 hA0z) hB0z) hB1z)
              exact hdet0 (by simp [ha1, ha0])
            · by_cases hB1z : B1 = 0
              · have h1 := hlin_zero (r₁ * A0 * B0 * A1 * a₁) (r₁ * A0 * B0 * A1 * a₀)
                  (fun x hx ↦ by apply mul_left_cancel₀ hx; have h := hS0 x hx; rw [hB1z] at h; linear_combination h)
                have ha1 : a₁ = 0 := (mul_eq_zero.mp h1.1).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hr1 hA0z) hB0z) hA1z)
                have ha0 : a₀ = 0 := (mul_eq_zero.mp h1.2).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hr1 hA0z) hB0z) hA1z)
                exact hdet0 (by simp [ha1, ha0])
              · -- All 4 of `A0, B0, A1, B1 ≠ 0`!
                have hdetAB : A0 * B1 - B0 * A1 ≠ 0 := by
                  have hid : A0 * B1 - B0 * A1 = -(m.2.2.1 * m.2.2.2 * gdet γ) := by simp only [A0, B0, A1, B1, gdet]; ring
                  rw [hid]
                  have hm3 : m.2.2.1 ≠ 0 := left_ne_zero_of_mul hA0z
                  have hm4 : m.2.2.2 ≠ 0 := left_ne_zero_of_mul hB0z
                  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hm3 hm4) hγ)
                have h0_eq : r₁ * a₀ * A0 * B0 * B1 - r₂ * c₀ * B0 * A1 * B1 = 0 := by
                  -- `hS0` is degree 2 in `xV`, so `3*e1 - 3*e2 + e3 = constant_term`!
                  have e1 := hS0 1 one_ne_zero; have e2 := hS0 2 (by norm_num); have e3 := hS0 3 (by norm_num)
                  linear_combination 3 * e1 - 3 * e2 + e3
                have hs1_0 : r₁ * a₀ * B0 ^ 2 * B1 - r₂ * c₀ * B0 * B1 ^ 2 = 0 := by
                  have h := hS1 0; linear_combination h
                have ha0_ne : a₀ ≠ 0 := by
                  intro ha0
                  have h1 := hS0 (-B0 / A0) (div_ne_zero (neg_ne_zero.mpr hB0z) hA0z)
                  have hlin0 : A0 * (-B0 / A0) + B0 = 0 := by field_simp [hA0z]; ring
                  rw [ha0, add_zero, hlin0, mul_zero, zero_mul, zero_mul, sub_zero] at h1
                  have hne1 : A1 * (-B0 / A0) + B1 ≠ 0 := fun hz ↦ hdetAB (by
                    have := congrArg (A0 * ·) hz; field_simp [hA0z] at this; linear_combination this)
                  have ha1 : a₁ = 0 := by
                    have hmul : (r₁ * (-B0 / A0) * A0 * B0 * (A1 * (-B0 / A0) + B1)) * a₁ = 0 := by linear_combination h1
                    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hr1
                      (div_ne_zero (neg_ne_zero.mpr hB0z) hA0z)) hA0z) hB0z) hne1)
                  exact hdet0 (by simp [ha0, ha1])
                -- From `h0_eq` and `hs1_0`: `r₁ a₀ A0 = r₂ c₀ A1` AND `r₁ a₀ B0 = r₂ c₀ B1` ⇒ `r₁ a₀ (A0 B1 - B0 A1) = 0`!
                have hA_rel : r₁ * a₀ * A0 = r₂ * c₀ * A1 := by
                  apply mul_left_cancel₀ (mul_ne_zero hB0z hB1z); linear_combination h0_eq
                have hB_rel : r₁ * a₀ * B0 = r₂ * c₀ * B1 := by
                  apply mul_left_cancel₀ (mul_ne_zero hB0z hB1z); linear_combination hs1_0
                exact mul_ne_zero (mul_ne_zero hr1 ha0_ne) hdetAB
                  (by linear_combination B1 * hA_rel - A1 * hB_rel)
      -- Check `aeval (upC u) (pderiv 7 P) ≠ 0` for `u ∈ {0, 1}`!
      have hAup_ne : ∀ u : Fin 4, u = 0 ∨ u = 1 → aeval (upC u) (pderiv 7 P) ≠ 0 := by
        intro u hu h0
        have hP7 : C κ * pderiv 7 P =
            (C m.2.2.1 * d.A - C m.1 * d.B) * (C γ.1 * X 1 * X 3) +
            (C m.2.2.2 * d.A - C m.2.1 * d.B) * (C γ.2.2.1 * X 2) := by
          have h1 : C κ * P = (C m.2.2.1 * d.A - C m.1 * d.B) * N₀ + (C m.2.2.2 * d.A - C m.2.1 * d.B) * E₀ := by
            conv_lhs => rw [d.hP_eq]
            linear_combination -d.A * hC_eq + d.B * hD_eq
          have h2 := congrArg (pderiv 7) h1
          have hA7 : pderiv 7 d.A = 0 := pderiv_eq_zero_of_notMem_vars (fun h ↦ absurd (d.hA_vars h) (by decide))
          have hB7 : pderiv 7 d.B = 0 := pderiv_eq_zero_of_notMem_vars (fun h ↦ absurd (d.hB_vars h) (by decide))
          have hN7 : pderiv 7 N₀ = C γ.1 * X 1 * X 3 := by simp [N₀, Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_apply]; ring
          have hE7 : pderiv 7 E₀ = C γ.2.2.1 * X 2 := by simp [E₀, Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_apply]; ring
          simp only [Derivation.leibniz, smul_eq_mul, pderiv_C, map_add, map_sub, hA7, hB7, hN7, hE7,
            zero_mul, zero_add, add_zero, mul_zero] at h2
          linear_combination h2
        have hev := congrArg (aeval (upC u)) hP7
        rw [map_mul, h0, mul_zero, map_add, map_mul, map_mul] at hev
        -- Look at `upC u 1, upC u 2, upC u 3` = `toRat (X (rawIdx u 1)), toRat (X (rawIdx u 2)), toRat (X (rawIdx u 3))`!
        -- Note `rawIdx u 1, rawIdx u 2, rawIdx u 3 ∈ {5, 6, 7, 8, 9}`, while `A(upC u), B(upC u)` depend ONLY on `{1, 2, 3, 4}`!
        have hraw_gt4 : ∀ k : Fin 3, (rawIdx u ⟨k.val + 1, by omega⟩).val ≥ 5 := by
          rcases hu with rfl | rfl <;> intro k <;> fin_cases k <;> decide
        have hy_d : ∀ (k : Fin 3) (ℓ : Fin 4),
            pderivFrac (rawIdx u ⟨k.val + 1, by omega⟩) (y₀ ℓ) = 0 := fun k ℓ ↦ by
          have hnot : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ oddSlots → (7 : Fin 8) ∉ Q.vars →
              rawIdx u ⟨k.val + 1, by omega⟩ ∉ (rename (faceMap ℓ) Q).vars := by
            intro Q hQv h7Q hm
            obtain ⟨s, hs, hfs⟩ := Finset.mem_image.mp (vars_rename (faceMap ℓ) Q hm)
            have hs123 : s = 1 ∨ s = 2 ∨ s = 3 := by
              have hso : s ∈ ({1, 2, 3, 7} : Finset (Fin 8)) := hQv hs
              have hs7 : s ≠ 7 := fun h ↦ h7Q (h ▸ hs)
              simp [hs7] at hso; tauto
            rcases hu with rfl | rfl <;> rcases hs123 with rfl | rfl | rfl <;> fin_cases ℓ <;> fin_cases k <;> simp [faceMap, rawIdx] at hfs
          have hd0 : pderivFrac (rawIdx u ⟨k.val + 1, by omega⟩) (toRat (rename (faceMap ℓ) (evalVarZero 7 d.C_p))) = 0 := by
            rw [pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars (hnot _ ((vars_evalVarZero_subset 7 d.C_p).trans d.hC_vars)
              (notMem_vars_evalVarZero 7 d.C_p)), toRat_zero]
          have hd1 : pderivFrac (rawIdx u ⟨k.val + 1, by omega⟩) (toRat (rename (faceMap ℓ) (pderiv 7 d.C_p))) = 0 := by
            rw [pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars (hnot _ ((vars_pderiv_subset 7 d.C_p).trans d.hC_vars)
              (notMem_vars_pderiv_of_deg_le_one (d.hC_MA 7))), toRat_zero]
          change pderivFrac _ (-toRat (rename (faceMap ℓ) (evalVarZero 7 d.C_p)) /
            toRat (rename (faceMap ℓ) (pderiv 7 d.C_p))) = 0
          rw [pderivFrac_div, pderivFrac_neg, hd0, hd1]; simp
        have hAB_d : ∀ (k : Fin 3) (Q : MvPolynomial (Fin 8) K), Q.vars ⊆ evenSlots →
            pderivFrac (rawIdx u ⟨k.val + 1, by omega⟩) (aeval (upC u) Q) = 0 := fun k Q hQv ↦ by
          rw [pderivFrac_aeval]; refine Finset.sum_eq_zero fun s _ ↦ ?_
          by_cases hs : s ∈ Q.vars
          · have hse : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
              have h := hQv hs; simp [evenSlots] at h; tauto
            have hs_d : pderivFrac (rawIdx u ⟨k.val + 1, by omega⟩) (upC u s) = 0 := by
              have hne0 : rawIdx u 0 ≠ rawIdx u ⟨k.val + 1, by omega⟩ := by
                rcases hu with rfl | rfl <;> fin_cases k <;> decide
              rcases hse with rfl | rfl | rfl | rfl
              · simp [upC, pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hne0]
              · simp [upC, hy_d]
              · simp [upC, hy_d]
              · simp [upC, hy_d]
            rw [hs_d, mul_zero]
          · rw [pderiv_eq_zero_of_notMem_vars hs, map_zero, zero_mul]
        -- Differentiate `hev` wrt `rawIdx u 2` (which is `X 2` of `upC u` ONLY, NOT `X 1` or `X 3`!):
        have hd2 := congrArg (pderivFrac (rawIdx u 2)) hev
        have hne12 : rawIdx u 1 ≠ rawIdx u 2 := by rcases hu with rfl | rfl <;> decide
        have hne32 : rawIdx u 3 ≠ rawIdx u 2 := by rcases hu with rfl | rfl <;> decide
        have h1_eq : upC u 1 = toRat (X (rawIdx u 1)) := by simp [upC]
        have h2_eq : upC u 2 = toRat (X (rawIdx u 2)) := by simp [upC]
        have h3_eq : upC u 3 = toRat (X (rawIdx u 3)) := by simp [upC]
        simp only [map_mul, aeval_C, aeval_X, h1_eq, h2_eq, h3_eq] at hd2 hev
        have hd_m1 : pderivFrac (rawIdx u 2) (aeval (upC u) (C m.2.2.1 * d.A - C m.1 * d.B)) = 0 :=
          hAB_d 1 _ (by classical exact (vars_sub_subset _).trans (union_subset
            ((vars_mul _ _).trans (union_subset (by simp) d.hA_vars))
            ((vars_mul _ _).trans (union_subset (by simp) d.hB_vars))))
        have hd_m2 : pderivFrac (rawIdx u 2) (aeval (upC u) (C m.2.2.2 * d.A - C m.2.1 * d.B)) = 0 :=
          hAB_d 1 _ (by classical exact (vars_sub_subset _).trans (union_subset
            ((vars_mul _ _).trans (union_subset (by simp) d.hA_vars))
            ((vars_mul _ _).trans (union_subset (by simp) d.hB_vars))))
        simp only [pderivFrac_zero, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hd_m1, hd_m2,
          pderivFrac_toRat, pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne hne12, Pi.single_eq_of_ne hne32,
          toRat_zero, toRat_one, mul_zero, zero_mul, add_zero, zero_add, mul_one] at hd2
        -- So `γ.2.2.1 * (m₄ A - m₂ B)(upC u) = 0`!
        have hm2_ne : m.2.2.2 ≠ 0 ∨ -m.2.1 ≠ 0 := by
          by_contra h; push Not at h; exact hm (by simp [gdet, h.1, neg_eq_zero.mp h.2])
        have hm1_ne : m.2.2.1 ≠ 0 ∨ -m.1 ≠ 0 := by
          by_contra h; push Not at h; exact hm (by simp [gdet, h.1, neg_eq_zero.mp h.2])
        have h2_ne : aeval (upC u) (C m.2.2.2 * d.A - C m.2.1 * d.B) ≠ 0 := by
          simp only [map_sub, map_mul, aeval_C]
          intro hz; exact hlin_comb_ne u hu m.2.2.2 (-m.2.1) hm2_ne (by rw [map_neg]; linear_combination hz)
        have h1_ne : aeval (upC u) (C m.2.2.1 * d.A - C m.1 * d.B) ≠ 0 := by
          simp only [map_sub, map_mul, aeval_C]
          intro hz; exact hlin_comb_ne u hu m.2.2.1 (-m.1) hm1_ne (by rw [map_neg]; linear_combination hz)
        have hg3 : γ.2.2.1 = 0 :=
          (map_eq_zero (algebraMap K (RatF (Fin 11) K))).mp ((mul_eq_zero.mp hd2.symm).resolve_left h2_ne)
        rw [hg3, map_zero, zero_mul, mul_zero, add_zero] at hev
        have hg1 : γ.1 = 0 :=
          (map_eq_zero (algebraMap K (RatF (Fin 11) K))).mp
            ((mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hev.symm).resolve_left h1_ne)).resolve_right
              (toRat_ne_zero_iff.mpr (X_ne_zero _)))).resolve_right (toRat_ne_zero_iff.mpr (X_ne_zero _)))
        exact hγ (by simp [gdet, hg1, hg3])
      -- Check `W₂(upC 1) ≠ 0`:
      have hW2_ne : aeval (upC 1) (d.C_p * pderiv 2 d.D - d.D * pderiv 2 d.C_p) ≠ 0 := by
        have hW2_id : C (κ ^ 2) * (d.C_p * pderiv 2 d.D - d.D * pderiv 2 d.C_p) =
            C (-gdet m) * N₀ * (C γ.2.2.1 * X 7 + C γ.2.2.2) := by
          have h1 : (C m.2.2.1 * N₀ + C m.2.2.2 * E₀) * pderiv 2 (C m.1 * N₀ + C m.2.1 * E₀) -
              (C m.1 * N₀ + C m.2.1 * E₀) * pderiv 2 (C m.2.2.1 * N₀ + C m.2.2.2 * E₀) =
              C (-gdet m) * (N₀ * pderiv 2 E₀ - E₀ * pderiv 2 N₀) := by
            simp only [gdet, map_neg, map_sub, map_add, map_mul, Derivation.leibniz, smul_eq_mul, pderiv_C,
              zero_mul, zero_add]; ring
          have hdN : pderiv 2 N₀ = 0 := by simp [N₀, Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_apply]
          have hdE : pderiv 2 E₀ = C γ.2.2.1 * X 7 + C γ.2.2.2 := by
            simp [E₀, Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_apply]
          rw [hdN, hdE] at h1
          have h2 : (C m.2.2.1 * N₀ + C m.2.2.2 * E₀) * pderiv 2 (C m.1 * N₀ + C m.2.1 * E₀) -
              (C m.1 * N₀ + C m.2.1 * E₀) * pderiv 2 (C m.2.2.1 * N₀ + C m.2.2.2 * E₀) =
              C (κ ^ 2) * (d.C_p * pderiv 2 d.D - d.D * pderiv 2 d.C_p) := by
            rw [hC_eq, hD_eq]
            simp only [sq, map_mul, Derivation.leibniz, smul_eq_mul, pderiv_C, zero_mul, zero_add]; ring
          rw [h2] at h1; rw [h1]; ring
        intro h0
        have h1 := congrArg (aeval (upC 1)) hW2_id
        rw [map_mul, map_mul, map_mul, aeval_C, aeval_C, h0, mul_zero] at h1
        have hfac : aeval (upC 1) N₀ = 0 ∨ aeval (upC 1) (C γ.2.2.1 * X 7 + C γ.2.2.2) = 0 := by
          rw [mul_assoc] at h1
          exact mul_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left (by simp [hm]))
        have hP1 : aeval (upC 1) P = 0 := by
          conv_lhs => rw [eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)]
          simp only [map_add, map_mul, aeval_X]
          have h7p := notMem_vars_pderiv_of_deg_le_one (hMA 7)
          have h7e := notMem_vars_evalVarZero 7 P
          let f1 : Fin 8 → RatF (Fin 11) K := fun r ↦
            if hr : r.val < 4 then toRat (X (rawIdx 1 ⟨r.val, hr⟩))
            else if hr' : r.val < 7 then y₀ (upperLow 1 ⟨r.val - 4, by omega⟩) else 0
          have he1 : aeval (upC 1) (evalVarZero 7 P) = aeval f1 P := by
            have h0' : aeval f1 (evalVarZero 7 P) = aeval f1 P := by
              have hcomp : (aeval f1).comp (aeval (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0)) = aeval f1 := by
                ext s; by_cases hs7 : s = 7 <;> simp [f1, hs7]
              exact AlgHom.congr_fun hcomp P
            rw [← h0']; refine aeval_congr_vars fun s hs ↦ ?_
            have hs7 : s ≠ 7 := fun h ↦ h7e (h ▸ hs)
            have h7 : s.val < 7 := by omega
            by_cases h4 : s.val < 4 <;> simp [upC, f1, h4, h7]
          have ha1 : aeval (upC 1) (pderiv 7 P) = aeval f1 (pderiv 7 P) :=
            aeval_congr_vars fun s hs ↦ by
              have hs7 : s ≠ 7 := fun h ↦ h7p (h ▸ hs)
              have h7 : s.val < 7 := by omega
              by_cases h4 : s.val < 4 <;> simp [upC, f1, h4, h7]
          rw [he1]; simp only [upC, show ¬((7 : Fin 8).val < 4) by decide, show ¬((7 : Fin 8).val < 7) by decide, ↓reduceDIte]
          change aeval (upC 1) (pderiv 7 P) * (-aeval f1 P / aeval f1 (pderiv 7 P)) + aeval f1 P = 0
          rw [← ha1]; field_simp [hAup_ne 1 (Or.inr rfl)]; ring
        have hP_id : C κ * P = (C m.2.2.1 * d.A - C m.1 * d.B) * N₀ + (C m.2.2.2 * d.A - C m.2.1 * d.B) * E₀ := by
          conv_lhs => rw [d.hP_eq]
          linear_combination -d.A * hC_eq + d.B * hD_eq
        have hP1' := congrArg (aeval (upC 1)) hP_id
        rw [map_mul, hP1, mul_zero, map_add, map_mul (aeval (upC 1)) _ N₀, map_mul (aeval (upC 1)) _ E₀] at hP1'
        have hX_up : ∀ k : Fin 3, upC 1 ⟨k.val + 1, by omega⟩ ≠ 0 := fun k ↦ by
          simp only [upC, show k.val + 1 < 4 by omega, ↓reduceDIte]
          exact toRat_ne_zero_iff.mpr (X_ne_zero _)
        rcases hfac with hN0 | hE0
        · -- `N₀(upC 1) = 0` ⇒ `γ₁ T₁ + γ₂ = 0` ⇒ `γ₃ T₁ + γ₄ ≠ 0` ⇒ `E₀(upC 1) ≠ 0` ⇒ `m₄ A - m₂ B = 0`!
          have hlinN : algebraMap K _ γ.1 * upC 1 7 + algebraMap K _ γ.2.1 = 0 := by
            simp only [N₀, map_mul, map_add, aeval_C, aeval_X] at hN0
            exact (mul_eq_zero.mp ((mul_eq_zero.mp hN0).resolve_right (hX_up 2))).resolve_right (hX_up 0)
          have hlinE_ne : algebraMap K _ γ.2.2.1 * upC 1 7 + algebraMap K _ γ.2.2.2 ≠ 0 := fun hE ↦ by
            have hd0 : algebraMap K (RatF (Fin 11) K) (gdet γ) = 0 := by
              simp only [gdet, map_sub, map_mul]
              linear_combination -algebraMap K _ γ.2.2.1 * hlinN + algebraMap K _ γ.1 * hE
            exact hγ ((map_eq_zero (algebraMap K (RatF (Fin 11) K))).mp hd0)
          have hE0_ne : aeval (upC 1) E₀ ≠ 0 := by
            simp only [E₀, map_mul, map_add, aeval_C, aeval_X]; exact mul_ne_zero hlinE_ne (hX_up 1)
          rw [hN0, mul_zero, zero_add] at hP1'
          have hmAB := (mul_eq_zero.mp hP1'.symm).resolve_right hE0_ne
          simp only [map_sub, map_mul, aeval_C] at hmAB
          have hm_ne : m.2.2.2 ≠ 0 ∨ -m.2.1 ≠ 0 := by
            by_contra h; push Not at h; exact hm (by simp [gdet, h.1, neg_eq_zero.mp h.2])
          exact hlin_comb_ne 1 (Or.inr rfl) m.2.2.2 (-m.2.1) hm_ne (by rw [map_neg]; linear_combination hmAB)
        · -- `γ₃ T₁ + γ₄ = 0` ⇒ `E₀(upC 1) = 0` and `N₀(upC 1) ≠ 0` ⇒ `m₃ A - m₁ B = 0`!
          have hlinE : algebraMap K _ γ.2.2.1 * upC 1 7 + algebraMap K _ γ.2.2.2 = 0 := by
            simpa only [map_add, map_mul, aeval_C, aeval_X] using hE0
          have hlinN_ne : algebraMap K _ γ.1 * upC 1 7 + algebraMap K _ γ.2.1 ≠ 0 := fun hN ↦ by
            have hd0 : algebraMap K (RatF (Fin 11) K) (gdet γ) = 0 := by
              simp only [gdet, map_sub, map_mul]
              linear_combination -algebraMap K _ γ.2.2.1 * hN + algebraMap K _ γ.1 * hlinE
            exact hγ ((map_eq_zero (algebraMap K (RatF (Fin 11) K))).mp hd0)
          have hN0_ne : aeval (upC 1) N₀ ≠ 0 := by
            simp only [N₀, map_mul, map_add, aeval_C, aeval_X]
            exact mul_ne_zero (mul_ne_zero hlinN_ne (hX_up 0)) (hX_up 2)
          have hE0' : aeval (upC 1) E₀ = 0 := by
            simp only [E₀, map_mul, map_add, aeval_C, aeval_X, hlinE, zero_mul]
          rw [hE0', mul_zero, add_zero] at hP1'
          have hmAB := (mul_eq_zero.mp hP1'.symm).resolve_right hN0_ne
          simp only [map_sub, map_mul, aeval_C] at hmAB
          have hm_ne : m.2.2.1 ≠ 0 ∨ -m.1 ≠ 0 := by
            by_contra h; push Not at h; exact hm (by simp [gdet, h.1, neg_eq_zero.mp h.2])
          exact hlin_comb_ne 1 (Or.inr rfl) m.2.2.1 (-m.1) hm_ne (by rw [map_neg]; linear_combination hmAB)
      exact not_ga_of_slot0_pole d hMA hGA t₀ hB0 hA0 hC7 y₀ (fun _ ↦ rfl) upC (fun _ ↦ rfl)
        (hAup_ne 0 (Or.inl rfl)) (hAup_ne 1 (Or.inr rfl)) (hB_up 1) hW2_ne
    · -- Degenerate Case 1: `evalVarZero 7 d.C_p = 0` ⇒ `(m₃ = 0 ∧ γ₄ = 0) ∨ (m₄ = 0 ∧ γ₂ = 0)`!
      push Not at hC0
      have h0_pol : C (m.2.2.1 * γ.2.1) * X 1 * X 3 + C (m.2.2.2 * γ.2.2.2) * X 2 = (0 : MvPolynomial (Fin 8) K) := by
        have := congrArg (evalVarZero 7) hC_eq
        conv_rhs at this => rw [evalVarZero, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
        change _ = C κ * evalVarZero 7 d.C_p at this
        rw [hC0, mul_zero] at this
        simp only [evalVarZero, map_add, map_mul, aeval_C, aeval_X, Function.update_self,
          Function.update_of_ne (show (1 : Fin 8) ≠ 7 by decide),
          Function.update_of_ne (show (2 : Fin 8) ≠ 7 by decide),
          Function.update_of_ne (show (3 : Fin 8) ≠ 7 by decide),
          MvPolynomial.algebraMap_eq, mul_zero, zero_add] at this ⊢
        linear_combination this
      have hm4g4 : m.2.2.2 * γ.2.2.2 = 0 := by
        have h := congrArg (MvPolynomial.eval (fun i : Fin 8 ↦ if i = 2 then (1 : K) else 0)) h0_pol
        simpa using h
      have hm3g2 : m.2.2.1 * γ.2.1 = 0 := by
        have h := congrArg (MvPolynomial.eval (fun i : Fin 8 ↦ if i = 1 ∨ i = 3 then (1 : K) else 0)) h0_pol
        simpa using h
      -- Helper: nonzero polynomial in `K[X]` cannot be `0`!
      have hpoly_lin_ne : ∀ α β : K, (α ≠ 0 ∨ β ≠ 0) →
          (Polynomial.C α * Polynomial.X + Polynomial.C β : Polynomial K) ≠ 0 := fun α β hab h0 ↦ by
        have e0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0
        have e1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) h0
        simp at e0 e1; exact hab.elim (fun h ↦ h e1) (fun h ↦ h e0)
      rcases mul_eq_zero.mp hm3g2 with hm3 | hg2
      · -- `m₃ = 0` ⇒ `m₄ ≠ 0`, `m₁ ≠ 0`, `γ₄ = 0` ⇒ `γ₂ ≠ 0`, `γ₃ ≠ 0`, and `hC7` gives `γ₁`? No, check `m₃=0, γ₄=0`!
        have hm4 : m.2.2.2 ≠ 0 := fun h4 ↦ hm (by simp [gdet, hm3, h4])
        have hm1 : m.1 ≠ 0 := fun h1 ↦ hm (by simp [gdet, h1, hm3])
        have hg4 : γ.2.2.2 = 0 := (mul_eq_zero.mp hm4g4).resolve_left hm4
        have hg2 : γ.2.1 ≠ 0 := fun h2 ↦ hγ (by simp [gdet, h2, hg4])
        have hg3 : γ.2.2.1 ≠ 0 := fun h3 ↦ hγ (by simp [gdet, h3, hg4])
        have hg1 : γ.1 ≠ 0 := by
          -- Wait: if `γ.1 = 0`, does `[X, s, 0, 1..1]` vanish? Let's check!
          -- In `m₃ = 0, γ₄ = 0`: `N₀ = (γ₁ X₇ + γ₂) X₁ X₃`, `E₀ = γ₃ X₇ X₂`!
          -- Wait: `γ₁` CAN be `0`! Check `γ₁ = 0` vs `γ₁ ≠ 0`:
          -- If `γ₁ = 0`, `d.C_p = m₄ γ₃ X₇ X₂` and `d.D = m₁ γ₂ X₁ X₃ + m₂ γ₃ X₇ X₂`, so
          -- evaluate at `[X, 1, 2, 1..1]`? No, let's check both `γ₁ = 0` and `γ₁ ≠ 0`!
          by_contra hg1_z
          -- When `m₃ = 0, γ₄ = 0, γ₁ = 0`, evaluate `hev_cr` at `[X, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1]`!
          -- Wait: `P = (a₁ X₀ + a₀) X₄ X₆ (m₄ γ₃ X₇ X₂) - (c₁ X₀ + c₀) X₅ (m₁ γ₂ X₁ X₃ + m₂ γ₃ X₇ X₂)`:
          -- on `lo_ℓ`, `pderiv 7` has `X₂` ONLY; let's evaluate at `z = ![Polynomial.X, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1]`
          -- and `![Polynomial.X, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1]`!
          have hzt : ∀ s : K,
              Polynomial.C (γ.2.1 ^ 4 * γ.2.2.1 ^ 4 * m.1 ^ 4 * m.2.2.2 * s ^ 2 * (s - 1) *
                (a₀ * c₀ + a₁ * c₀ * s + a₁ * c₀ + a₁ * c₁ * s)) *
                (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀) ^ 3 *
                (Polynomial.C (a₁ * m.2.2.2 - c₁ * m.2.1) * Polynomial.X + Polynomial.C (a₀ * m.2.2.2 - c₀ * m.2.1)) ^ 3 =
              (0 : Polynomial K) := by
            intro s
            let z : Fin 11 → Polynomial K := fun i ↦ if i = 0 then Polynomial.X else if i = 2 then Polynomial.C s else 1
            have h := hev_cr z
            let Lc : Polynomial K := Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
            let La : Polynomial K := Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
            have hloB : ∀ ℓ : Fin 4, aeval z (lowerB (evalP (a3b3Poly a₁ a₀ c₁ c₀ m γ)) ℓ) =
                if ℓ = 3 then -(Lc * Polynomial.C (m.1 * γ.2.1 * s)) else -(Lc * Polynomial.C (m.1 * γ.2.1)) := fun ℓ ↦ by
              rw [aeval_lowerB_a3b3Poly]; fin_cases ℓ <;> (simp [z, faceMap, hm3, hg4, hg1_z, Lc, map_mul, map_sub, map_add, map_neg]; try ring; try exact Or.inl trivial)
            have hloA : ∀ ℓ : Fin 4, aeval z (lowerA (evalP (a3b3Poly a₁ a₀ c₁ c₀ m γ)) ℓ) =
                if ℓ = 0 ∨ ℓ = 1 then (La * Polynomial.C m.2.2.2 - Lc * Polynomial.C m.2.1) * Polynomial.C (γ.2.2.1 * s)
                else (La * Polynomial.C m.2.2.2 - Lc * Polynomial.C m.2.1) * Polynomial.C γ.2.2.1 := fun ℓ ↦ by
              rw [aeval_lowerA_a3b3Poly]; fin_cases ℓ <;> (simp [z, faceMap, hm3, hg4, hg1_z, La, Lc, map_mul, map_sub, map_add, map_neg]; try ring; try exact Or.inl trivial)
            simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, hloB, hloA,
              a3b3H, rawIdx, upperLow, hm3, hg4, hg1_z,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              z, Polynomial.algebraMap_eq,
              show (0 : Fin 4) = 0 ∨ (0 : Fin 4) = 1 by decide,
              show (1 : Fin 4) = 0 ∨ (1 : Fin 4) = 1 by decide,
              show ¬((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1) by decide,
              show ¬((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1) by decide,
              show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
              show (1 : Fin 11) ≠ 0 by decide, show (1 : Fin 11) ≠ 2 by decide,
              show (2 : Fin 11) ≠ 0 by decide, show (5 : Fin 11) ≠ 0 by decide, show (5 : Fin 11) ≠ 2 by decide,
              show (6 : Fin 11) ≠ 0 by decide, show (6 : Fin 11) ≠ 2 by decide,
              show (7 : Fin 11) ≠ 0 by decide, show (7 : Fin 11) ≠ 2 by decide,
              show (8 : Fin 11) ≠ 0 by decide, show (8 : Fin 11) ≠ 2 by decide,
              show (9 : Fin 11) ≠ 0 by decide, show (9 : Fin 11) ≠ 2 by decide,
              true_or, or_true, ↓reduceIte,
              map_zero, map_mul, map_sub, map_add, map_neg, map_pow,
              mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, one_mul, mul_one] at h
            have hLm : Polynomial.C (a₁ * m.2.2.2 - c₁ * m.2.1) * Polynomial.X + Polynomial.C (a₀ * m.2.2.2 - c₀ * m.2.1) =
                La * Polynomial.C m.2.2.2 - Lc * Polynomial.C m.2.1 := by
              simp only [La, Lc, map_sub, map_mul]; ring
            have hLc : Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ = Lc := rfl
            rw [hLm, hLc]
            simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_one]
            clear_value La Lc; linear_combination -h
          have hlin_m : (Polynomial.C (a₁ * m.2.2.2 - c₁ * m.2.1) * Polynomial.X +
              Polynomial.C (a₀ * m.2.2.2 - c₀ * m.2.1) : Polynomial K) ≠ 0 :=
            hpoly_lin_ne _ _ (by
              by_contra hz; push Not at hz
              exact mul_ne_zero hm4 hdet0 (by linear_combination c₀ * hz.1 - c₁ * hz.2))
          have hsc : ∀ s : K, s ≠ 0 → s ≠ 1 → a₀ * c₀ + a₁ * c₀ * s + a₁ * c₀ + a₁ * c₁ * s = 0 := fun s hs0 hs1 ↦ by
            have h := hzt s
            have hfac := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pow_ne_zero 3 hlin_m))).resolve_right
              (pow_ne_zero 3 (hpoly_lin_ne c₁ c₀ (Or.inl hc1)))
            have h0 : γ.2.1 ^ 4 * γ.2.2.1 ^ 4 * m.1 ^ 4 * m.2.2.2 * s ^ 2 * (s - 1) *
                (a₀ * c₀ + a₁ * c₀ * s + a₁ * c₀ + a₁ * c₁ * s) = 0 := Polynomial.C_eq_zero.mp hfac
            exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
              (mul_ne_zero (pow_ne_zero 4 hg2) (pow_ne_zero 4 hg3)) (pow_ne_zero 4 hm1)) hm4) (pow_ne_zero 2 hs0))
              (sub_ne_zero.mpr hs1))
          have e2 := hsc 2 (by norm_num) (by norm_num)
          have e3 := hsc 3 (by norm_num) (by norm_num)
          have hlin1 : a₁ * (c₀ + c₁) = 0 := by linear_combination e3 - e2
          have hconst : (a₀ + a₁) * c₀ = 0 := by linear_combination e2 - 2 * hlin1
          have ha_sum : a₀ + a₁ = 0 := (mul_eq_zero.mp hconst).resolve_right hc0
          rcases mul_eq_zero.mp hlin1 with ha1 | hc_sum
          · have ha0 : a₀ = 0 := by linear_combination ha_sum - ha1
            exact hdet0 (by simp [ha0, ha1])
          · exact hdet0 (by linear_combination c₀ * ha_sum - a₀ * hc_sum)
        -- Now `γ₁ ≠ 0`! Use `z = ![Polynomial.X, Polynomial.C s, 0, 1, 1, 1, 1, 1, 1, 1, 1]`!
        have hzt : ∀ s : K,
            Polynomial.C (c₀ * γ.1 ^ 2 * γ.2.1 ^ 4 * γ.2.2.1 ^ 2 * m.1 ^ 6 * m.2.2.2 * s ^ 5 * (a₀ + a₁ * s)) *
              (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀) ^ 5 *
              (Polynomial.C (a₁ * m.2.2.2 - c₁ * m.2.1) * Polynomial.X + Polynomial.C (a₀ * m.2.2.2 - c₀ * m.2.1)) =
            (0 : Polynomial K) := by
          intro s
          let z : Fin 11 → Polynomial K := fun i ↦ if i = 0 then Polynomial.X else if i = 1 then Polynomial.C s else if i = 2 then 0 else 1
          have h := hev_cr z
          simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, aeval_lowerB_a3b3Poly, aeval_lowerA_a3b3Poly,
            a3b3H, rawIdx, upperLow, faceMap, hm3, hg4,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            z, Polynomial.algebraMap_eq,
            show (0 : Fin 11) ≠ 1 by decide, show (0 : Fin 11) ≠ 2 by decide, show (1 : Fin 11) ≠ 0 by decide,
            show (1 : Fin 11) ≠ 2 by decide, show (2 : Fin 11) ≠ 0 by decide, show (2 : Fin 11) ≠ 1 by decide,
            show (3 : Fin 11) ≠ 0 by decide, show (3 : Fin 11) ≠ 1 by decide, show (3 : Fin 11) ≠ 2 by decide,
            show (4 : Fin 11) ≠ 0 by decide, show (4 : Fin 11) ≠ 1 by decide, show (4 : Fin 11) ≠ 2 by decide,
            show (5 : Fin 11) ≠ 0 by decide, show (5 : Fin 11) ≠ 1 by decide, show (5 : Fin 11) ≠ 2 by decide,
            show (6 : Fin 11) ≠ 0 by decide, show (6 : Fin 11) ≠ 1 by decide, show (6 : Fin 11) ≠ 2 by decide,
            show (7 : Fin 11) ≠ 0 by decide, show (7 : Fin 11) ≠ 1 by decide, show (7 : Fin 11) ≠ 2 by decide,
            show (8 : Fin 11) ≠ 0 by decide, show (8 : Fin 11) ≠ 1 by decide, show (8 : Fin 11) ≠ 2 by decide,
            show (9 : Fin 11) ≠ 0 by decide, show (9 : Fin 11) ≠ 1 by decide, show (9 : Fin 11) ≠ 2 by decide,
            show (10 : Fin 11) ≠ 0 by decide, show (10 : Fin 11) ≠ 1 by decide, show (10 : Fin 11) ≠ 2 by decide, ↓reduceIte,
            map_zero, map_mul, map_sub, map_add, map_pow,
            mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, one_mul, mul_one] at h ⊢
          linear_combination h
        have hlin_m : (Polynomial.C (a₁ * m.2.2.2 - c₁ * m.2.1) * Polynomial.X +
            Polynomial.C (a₀ * m.2.2.2 - c₀ * m.2.1) : Polynomial K) ≠ 0 :=
          hpoly_lin_ne _ _ (by
            by_contra hz; push Not at hz
            exact mul_ne_zero hm4 hdet0 (by linear_combination c₀ * hz.1 - c₁ * hz.2))
        have hsc : ∀ s : K, s ≠ 0 → a₀ + a₁ * s = 0 := fun s hs0 ↦ by
          have h := hzt s
          have hfac := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hlin_m)).resolve_right
            (pow_ne_zero 5 (hpoly_lin_ne c₁ c₀ (Or.inl hc1)))
          have h0 := Polynomial.C_eq_zero.mp hfac
          exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            (mul_ne_zero (mul_ne_zero hc0 (pow_ne_zero 2 hg1)) (pow_ne_zero 4 hg2)) (pow_ne_zero 2 hg3))
            (pow_ne_zero 6 hm1)) hm4) (pow_ne_zero 5 hs0))
        have e1 := hsc 1 one_ne_zero; have e2 := hsc 2 (by norm_num)
        have ha1 : a₁ = 0 := by linear_combination e2 - e1
        have ha0 : a₀ = 0 := by linear_combination e1 - ha1
        exact hdet0 (by simp [ha0, ha1])
      · -- `γ₂ = 0` ⇒ `γ₁ ≠ 0`, `γ₄ ≠ 0`! Since `m₄ γ₄ = 0`, `m₄ = 0` ⇒ `m₃ ≠ 0`, `m₂ ≠ 0`!
        have hg1 : γ.1 ≠ 0 := fun h1 ↦ hγ (by simp [gdet, h1, hg2])
        have hg4 : γ.2.2.2 ≠ 0 := fun h4 ↦ hγ (by simp [gdet, hg2, h4])
        have hm4 : m.2.2.2 = 0 := (mul_eq_zero.mp hm4g4).resolve_right hg4
        have hm3 : m.2.2.1 ≠ 0 := fun h3 ↦ hm (by simp [gdet, h3, hm4])
        have hm2 : m.2.1 ≠ 0 := fun h2 ↦ hm (by simp [gdet, h2, hm4])
        by_cases hg3 : γ.2.2.1 = 0
        · -- `m₄ = 0, γ₂ = 0, γ₃ = 0`: `C_p = m₃ γ₁ X₇ X₁ X₃`, `D = m₁ γ₁ X₇ X₁ X₃ + m₂ γ₄ X₂`!
          have hzt : ∀ s : K,
              Polynomial.C (γ.1 ^ 4 * γ.2.2.2 ^ 4 * m.2.1 ^ 4 * m.2.2.1 * s ^ 2 * (s - 1) *
                (a₀ * c₀ + a₀ * c₁ * s + a₀ * c₁ + a₁ * c₁ * s)) *
                (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀) ^ 3 *
                (Polynomial.C (a₁ * m.2.2.1 - c₁ * m.1) * Polynomial.X + Polynomial.C (a₀ * m.2.2.1 - c₀ * m.1)) ^ 3 =
              (0 : Polynomial K) := by
            intro s
            let z : Fin 11 → Polynomial K := fun i ↦ if i = 0 then Polynomial.X else if i = 2 then Polynomial.C s else 1
            have h := hev_cr z
            let Lc : Polynomial K := Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
            let La : Polynomial K := Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
            have hloB : ∀ ℓ : Fin 4, aeval z (lowerB (evalP (a3b3Poly a₁ a₀ c₁ c₀ m γ)) ℓ) =
                if ℓ = 0 ∨ ℓ = 1 then -(Lc * Polynomial.C (m.2.1 * γ.2.2.2 * s)) else -(Lc * Polynomial.C (m.2.1 * γ.2.2.2)) := fun ℓ ↦ by
              rw [aeval_lowerB_a3b3Poly]; fin_cases ℓ <;> (simp [z, faceMap, hm4, hg2, hg3, Lc, map_mul, map_sub, map_add, map_neg]; try ring; try exact Or.inl trivial)
            have hloA : ∀ ℓ : Fin 4, aeval z (lowerA (evalP (a3b3Poly a₁ a₀ c₁ c₀ m γ)) ℓ) =
                if ℓ = 3 then (La * Polynomial.C m.2.2.1 - Lc * Polynomial.C m.1) * Polynomial.C (γ.1 * s)
                else (La * Polynomial.C m.2.2.1 - Lc * Polynomial.C m.1) * Polynomial.C γ.1 := fun ℓ ↦ by
              rw [aeval_lowerA_a3b3Poly]; fin_cases ℓ <;> (simp [z, faceMap, hm4, hg2, hg3, La, Lc, map_mul, map_sub, map_add, map_neg]; try ring; try exact Or.inl trivial)
            simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, hloB, hloA,
              a3b3H, rawIdx, upperLow, hm4, hg2, hg3,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              z, Polynomial.algebraMap_eq,
              show (0 : Fin 4) = 0 ∨ (0 : Fin 4) = 1 by decide,
              show (1 : Fin 4) = 0 ∨ (1 : Fin 4) = 1 by decide,
              show ¬((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1) by decide,
              show ¬((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1) by decide,
              show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
              show (1 : Fin 11) ≠ 0 by decide, show (1 : Fin 11) ≠ 2 by decide,
              show (2 : Fin 11) ≠ 0 by decide, show (5 : Fin 11) ≠ 0 by decide, show (5 : Fin 11) ≠ 2 by decide,
              show (6 : Fin 11) ≠ 0 by decide, show (6 : Fin 11) ≠ 2 by decide,
              show (7 : Fin 11) ≠ 0 by decide, show (7 : Fin 11) ≠ 2 by decide,
              show (8 : Fin 11) ≠ 0 by decide, show (8 : Fin 11) ≠ 2 by decide,
              show (9 : Fin 11) ≠ 0 by decide, show (9 : Fin 11) ≠ 2 by decide,
              true_or, or_true, ↓reduceIte,
              map_zero, map_mul, map_sub, map_add, map_neg, map_pow,
              mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, one_mul, mul_one] at h
            have hLm : Polynomial.C (a₁ * m.2.2.1 - c₁ * m.1) * Polynomial.X + Polynomial.C (a₀ * m.2.2.1 - c₀ * m.1) =
                La * Polynomial.C m.2.2.1 - Lc * Polynomial.C m.1 := by
              simp only [La, Lc, map_sub, map_mul]; ring
            have hLc : Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ = Lc := rfl
            rw [hLm, hLc]
            simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_one]
            clear_value La Lc; linear_combination h
          have hlin_m : (Polynomial.C (a₁ * m.2.2.1 - c₁ * m.1) * Polynomial.X +
              Polynomial.C (a₀ * m.2.2.1 - c₀ * m.1) : Polynomial K) ≠ 0 :=
            hpoly_lin_ne _ _ (by
              by_contra hz; push Not at hz
              exact mul_ne_zero hm3 hdet0 (by linear_combination c₀ * hz.1 - c₁ * hz.2))
          have hsc : ∀ s : K, s ≠ 0 → s ≠ 1 → a₀ * c₀ + a₀ * c₁ * s + a₀ * c₁ + a₁ * c₁ * s = 0 := fun s hs0 hs1 ↦ by
            have h := hzt s
            have hfac := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pow_ne_zero 3 hlin_m))).resolve_right
              (pow_ne_zero 3 (hpoly_lin_ne c₁ c₀ (Or.inl hc1)))
            have h0 := Polynomial.C_eq_zero.mp hfac
            exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
              (mul_ne_zero (pow_ne_zero 4 hg1) (pow_ne_zero 4 hg4)) (pow_ne_zero 4 hm2)) hm3) (pow_ne_zero 2 hs0))
              (sub_ne_zero.mpr hs1))
          have e2 := hsc 2 (by norm_num) (by norm_num)
          have e3 := hsc 3 (by norm_num) (by norm_num)
          have hlin1 : (a₀ + a₁) * c₁ = 0 := by linear_combination e3 - e2
          have ha_sum : a₀ + a₁ = 0 := (mul_eq_zero.mp hlin1).resolve_right hc1
          have hconst : a₀ * (c₀ + c₁) = 0 := by linear_combination e2 - 2 * hlin1
          rcases mul_eq_zero.mp hconst with ha0 | hc_sum
          · have ha1 : a₁ = 0 := by linear_combination ha_sum - ha0
            exact hdet0 (by simp [ha0, ha1])
          · exact hdet0 (by linear_combination c₀ * ha_sum - a₀ * hc_sum)
        · -- `m₄ = 0, γ₂ = 0, γ₃ ≠ 0`: use `z = ![Polynomial.X, 0, Polynomial.C s, 1, 1, 1, 1, 1, 1, 1, 1]`!
          have hzt : ∀ s : K,
              Polynomial.C (γ.1 * γ.2.2.1 ^ 2 * γ.2.2.2 ^ 4 * m.2.1 ^ 6 * m.2.2.1 * s ^ 5) *
                (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀) ^ 5 *
                (Polynomial.C (a₀ * a₁ * c₀ * γ.1 * m.2.2.1 + a₀ * a₁ * c₁ * γ.1 * m.2.2.1 * s -
                    a₀ * c₀ * c₁ * γ.1 * m.1 - a₀ * c₁ ^ 2 * γ.1 * m.1 * s - a₀ * c₁ ^ 2 * γ.2.2.1 * m.2.1 +
                    a₁ * c₀ * c₁ * γ.2.2.1 * m.2.1) * Polynomial.X +
                 Polynomial.C (a₀ ^ 2 * c₀ * γ.1 * m.2.2.1 + a₀ ^ 2 * c₁ * γ.1 * m.2.2.1 * s -
                    a₀ * c₀ ^ 2 * γ.1 * m.1 - a₀ * c₀ * c₁ * γ.1 * m.1 * s - a₀ * c₀ * c₁ * γ.2.2.1 * m.2.1 +
                    a₁ * c₀ ^ 2 * γ.2.2.1 * m.2.1)) =
              (0 : Polynomial K) := by
            intro s
            let z : Fin 11 → Polynomial K := fun i ↦ if i = 0 then Polynomial.X else if i = 1 then 0 else if i = 2 then Polynomial.C s else 1
            have h := hev_cr z
            simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, aeval_lowerB_a3b3Poly, aeval_lowerA_a3b3Poly,
              a3b3H, rawIdx, upperLow, faceMap, hm4, hg2,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              z, Polynomial.algebraMap_eq,
              show (0 : Fin 11) ≠ 1 by decide, show (0 : Fin 11) ≠ 2 by decide, show (1 : Fin 11) ≠ 0 by decide,
              show (1 : Fin 11) ≠ 2 by decide, show (2 : Fin 11) ≠ 0 by decide, show (2 : Fin 11) ≠ 1 by decide,
              show (3 : Fin 11) ≠ 0 by decide, show (3 : Fin 11) ≠ 1 by decide, show (3 : Fin 11) ≠ 2 by decide,
              show (4 : Fin 11) ≠ 0 by decide, show (4 : Fin 11) ≠ 1 by decide, show (4 : Fin 11) ≠ 2 by decide,
              show (5 : Fin 11) ≠ 0 by decide, show (5 : Fin 11) ≠ 1 by decide, show (5 : Fin 11) ≠ 2 by decide,
              show (6 : Fin 11) ≠ 0 by decide, show (6 : Fin 11) ≠ 1 by decide, show (6 : Fin 11) ≠ 2 by decide,
              show (7 : Fin 11) ≠ 0 by decide, show (7 : Fin 11) ≠ 1 by decide, show (7 : Fin 11) ≠ 2 by decide,
              show (8 : Fin 11) ≠ 0 by decide, show (8 : Fin 11) ≠ 1 by decide, show (8 : Fin 11) ≠ 2 by decide,
              show (9 : Fin 11) ≠ 0 by decide, show (9 : Fin 11) ≠ 1 by decide, show (9 : Fin 11) ≠ 2 by decide,
              show (10 : Fin 11) ≠ 0 by decide, show (10 : Fin 11) ≠ 1 by decide, show (10 : Fin 11) ≠ 2 by decide, ↓reduceIte,
              map_zero, map_mul, map_sub, map_add, map_pow,
              mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, one_mul, mul_one] at h ⊢
            linear_combination h
          have hQ0 : ∀ s : K, s ≠ 0 →
              (Polynomial.C (a₀ * a₁ * c₀ * γ.1 * m.2.2.1 + a₀ * a₁ * c₁ * γ.1 * m.2.2.1 * s -
                  a₀ * c₀ * c₁ * γ.1 * m.1 - a₀ * c₁ ^ 2 * γ.1 * m.1 * s - a₀ * c₁ ^ 2 * γ.2.2.1 * m.2.1 +
                  a₁ * c₀ * c₁ * γ.2.2.1 * m.2.1) * Polynomial.X +
               Polynomial.C (a₀ ^ 2 * c₀ * γ.1 * m.2.2.1 + a₀ ^ 2 * c₁ * γ.1 * m.2.2.1 * s -
                  a₀ * c₀ ^ 2 * γ.1 * m.1 - a₀ * c₀ * c₁ * γ.1 * m.1 * s - a₀ * c₀ * c₁ * γ.2.2.1 * m.2.1 +
                  a₁ * c₀ ^ 2 * γ.2.2.1 * m.2.1) : Polynomial K) = 0 := fun s hs0 ↦ by
            have hpre : Polynomial.C (γ.1 * γ.2.2.1 ^ 2 * γ.2.2.2 ^ 4 * m.2.1 ^ 6 * m.2.2.1 * s ^ 5) *
                (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀) ^ 5 ≠ 0 :=
              mul_ne_zero (Polynomial.C_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
                (mul_ne_zero hg1 (pow_ne_zero 2 hg3)) (pow_ne_zero 4 hg4)) (pow_ne_zero 6 hm2)) hm3) (pow_ne_zero 5 hs0)))
                (pow_ne_zero 5 (hpoly_lin_ne c₁ c₀ (Or.inl hc1)))
            exact (mul_eq_zero.mp (hzt s)).resolve_left hpre
          -- Evaluate `hQ0 s` at `t = -c₀ / c₁` (gives `a₀ γ₁ m₃ (c₀ + c₁ s) (a₀ c₁ - a₁ c₀) / c₁ = 0`)!
          have hval : ∀ s : K, s ≠ 0 → a₀ * γ.1 * m.2.2.1 * (c₀ + c₁ * s) * (a₀ * c₁ - a₁ * c₀) = 0 := fun s hs0 ↦ by
            have h := congrArg (Polynomial.eval (-c₀ / c₁)) (hQ0 s hs0)
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at h
            have hmul := congrArg (c₁ * ·) h
            rw [mul_zero] at hmul
            have hdiv : c₁ * (-c₀ / c₁) = -c₀ := mul_div_cancel₀ _ hc1
            linear_combination hmul - (a₀ * a₁ * c₀ * γ.1 * m.2.2.1 + a₀ * a₁ * c₁ * γ.1 * m.2.2.1 * s -
              a₀ * c₀ * c₁ * γ.1 * m.1 - a₀ * c₁ ^ 2 * γ.1 * m.1 * s - a₀ * c₁ ^ 2 * γ.2.2.1 * m.2.1 +
              a₁ * c₀ * c₁ * γ.2.2.1 * m.2.1) * hdiv
          have ha0 : a₀ = 0 := by
            have e1 := hval 1 one_ne_zero; have e2 := hval 2 (by norm_num)
            have hsub : a₀ * (γ.1 * m.2.2.1 * c₁ * (a₀ * c₁ - a₁ * c₀)) = 0 := by linear_combination e2 - e1
            exact (mul_eq_zero.mp hsub).resolve_right (mul_ne_zero (mul_ne_zero (mul_ne_zero hg1 hm3) hc1)
              (fun hz ↦ hdet0 (by linear_combination -hz)))
          have ha1 : a₁ ≠ 0 := fun h1 ↦ hdet0 (by simp [ha0, h1])
          have h0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) (hQ0 1 one_ne_zero)
          simp only [ha0, Polynomial.coeff_add, Polynomial.coeff_mul_X_zero, Polynomial.coeff_C,
            Polynomial.coeff_zero, zero_mul, mul_zero, add_zero, sub_zero, zero_add, ite_true] at h0
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha1 (pow_ne_zero 2 hc0)) hg3) hm2 (by linear_combination h0)
  · -- Degenerate Case 2: `pderiv 7 d.C_p = 0` ⇒ `(m₃ = 0 ∧ γ₃ = 0) ∨ (m₄ = 0 ∧ γ₁ = 0)`!
    push Not at hC7
    have h7_pol : C (m.2.2.1 * γ.1) * X 1 * X 3 + C (m.2.2.2 * γ.2.2.1) * X 2 = (0 : MvPolynomial (Fin 8) K) := by
      have := congrArg (pderiv 7) hC_eq
      conv_rhs at this => simp only [Derivation.leibniz, smul_eq_mul, pderiv_C, hC7, zero_mul, mul_zero, add_zero]
      simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X, Pi.single_apply,
        show (1 : Fin 8) ≠ 7 by decide, show (2 : Fin 8) ≠ 7 by decide, show (3 : Fin 8) ≠ 7 by decide,
        ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add, map_mul] at this ⊢
      linear_combination this
    have hm4g3 : m.2.2.2 * γ.2.2.1 = 0 := by
      have h := congrArg (MvPolynomial.eval (fun i : Fin 8 ↦ if i = 2 then (1 : K) else 0)) h7_pol
      simpa using h
    have hm3g1 : m.2.2.1 * γ.1 = 0 := by
      have h := congrArg (MvPolynomial.eval (fun i : Fin 8 ↦ if i = 1 ∨ i = 3 then (1 : K) else 0)) h7_pol
      simpa using h
    have hpoly_lin_ne : ∀ α β : K, (α ≠ 0 ∨ β ≠ 0) →
        (Polynomial.C α * Polynomial.X + Polynomial.C β : Polynomial K) ≠ 0 := fun α β hab h0 ↦ by
      have e0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0
      have e1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) h0
      simp at e0 e1; exact hab.elim (fun h ↦ h e1) (fun h ↦ h e0)
    rcases mul_eq_zero.mp hm3g1 with hm3 | hg1
    · -- `m₃ = 0, γ₃ = 0`:
      have hm4 : m.2.2.2 ≠ 0 := fun h4 ↦ hm (by simp [gdet, hm3, h4])
      have hm1 : m.1 ≠ 0 := fun h1 ↦ hm (by simp [gdet, h1, hm3])
      have hg3 : γ.2.2.1 = 0 := (mul_eq_zero.mp hm4g3).resolve_left hm4
      have hg1 : γ.1 ≠ 0 := fun h1 ↦ hγ (by simp [gdet, h1, hg3])
      have hg4 : γ.2.2.2 ≠ 0 := fun h4 ↦ hγ (by simp [gdet, hg3, h4])
      by_cases ha0 : a₀ = 0
      · -- `m₃ = 0, γ₃ = 0, a₀ = 0` ⇒ `a₁ ≠ 0`, evaluate at `[X, 1, 2, 1..1]`!
        have ha1 : a₁ ≠ 0 := fun h1 ↦ hdet0 (by simp [ha0, h1])
        let z : Fin 11 → Polynomial K := fun i ↦ if i = 0 then Polynomial.X else if i = 2 then 2 else 1
        have h := hev_cr z
        have hid : Polynomial.C (-2 * a₁ * γ.1 ^ 4 * γ.2.2.2 * m.1 ^ 4 * m.2.2.2) *
            (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀) ^ 3 *
            (Polynomial.C (2 * a₁ * γ.2.2.2 * m.2.2.2 - c₁ * γ.2.1 * m.1 - 2 * c₁ * γ.2.2.2 * m.2.1) * Polynomial.X +
              Polynomial.C (-c₀ * γ.2.1 * m.1 - 2 * c₀ * γ.2.2.2 * m.2.1)) ^ 2 *
            (Polynomial.C (a₁ * c₁ * γ.2.2.2 * m.2.2.2 + c₀ * c₁ * γ.2.1 * m.1 - c₁ ^ 2 * γ.2.2.2 * m.2.1) * Polynomial.X +
              Polynomial.C (c₀ ^ 2 * γ.2.1 * m.1 - c₀ * c₁ * γ.2.2.2 * m.2.1)) = (0 : Polynomial K) := by
          simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, aeval_lowerB_a3b3Poly, aeval_lowerA_a3b3Poly,
            a3b3H, rawIdx, upperLow, faceMap, hm3, hg3, ha0,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            z, Polynomial.algebraMap_eq,
            show (0 : Fin 11) ≠ 2 by decide, show (1 : Fin 11) ≠ 0 by decide, show (1 : Fin 11) ≠ 2 by decide,
            show (2 : Fin 11) ≠ 0 by decide, show (3 : Fin 11) ≠ 0 by decide, show (3 : Fin 11) ≠ 2 by decide,
            show (4 : Fin 11) ≠ 0 by decide, show (4 : Fin 11) ≠ 2 by decide, show (5 : Fin 11) ≠ 0 by decide,
            show (5 : Fin 11) ≠ 2 by decide, show (6 : Fin 11) ≠ 0 by decide, show (6 : Fin 11) ≠ 2 by decide,
            show (7 : Fin 11) ≠ 0 by decide, show (7 : Fin 11) ≠ 2 by decide, show (8 : Fin 11) ≠ 0 by decide,
            show (8 : Fin 11) ≠ 2 by decide, show (9 : Fin 11) ≠ 0 by decide, show (9 : Fin 11) ≠ 2 by decide,
            show (10 : Fin 11) ≠ 0 by decide, show (10 : Fin 11) ≠ 2 by decide, ↓reduceIte,
            map_zero, map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat,
            mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, one_mul, mul_one] at h ⊢
          linear_combination h
        have hf1 : Polynomial.C (2 * a₁ * γ.2.2.2 * m.2.2.2 - c₁ * γ.2.1 * m.1 - 2 * c₁ * γ.2.2.2 * m.2.1) * Polynomial.X +
            Polynomial.C (-c₀ * γ.2.1 * m.1 - 2 * c₀ * γ.2.2.2 * m.2.1) ≠ 0 := fun hz ↦ by
          have hv := congrArg (Polynomial.eval (-c₀ / c₁)) hz
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at hv
          have hmul := congrArg (c₁ * ·) hv
          rw [mul_zero] at hmul
          have hdiv : c₁ * (-c₀ / c₁) = -c₀ := mul_div_cancel₀ _ hc1
          have hres : -2 * a₁ * c₀ * γ.2.2.2 * m.2.2.2 = 0 := by
            linear_combination hmul - (2 * a₁ * γ.2.2.2 * m.2.2.2 - c₁ * γ.2.1 * m.1 - 2 * c₁ * γ.2.2.2 * m.2.1) * hdiv
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-2 : K) ≠ 0) ha1) hc0) hg4) hm4 hres
        have hf2 : Polynomial.C (a₁ * c₁ * γ.2.2.2 * m.2.2.2 + c₀ * c₁ * γ.2.1 * m.1 - c₁ ^ 2 * γ.2.2.2 * m.2.1) * Polynomial.X +
            Polynomial.C (c₀ ^ 2 * γ.2.1 * m.1 - c₀ * c₁ * γ.2.2.2 * m.2.1) ≠ 0 := fun hz ↦ by
          have hv := congrArg (Polynomial.eval (-c₀ / c₁)) hz
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at hv
          have hmul := congrArg (c₁ * ·) hv
          rw [mul_zero] at hmul
          have hdiv : c₁ * (-c₀ / c₁) = -c₀ := mul_div_cancel₀ _ hc1
          have hres : -(a₁ * c₀ * c₁ * γ.2.2.2 * m.2.2.2) = 0 := by
            linear_combination hmul - (a₁ * c₁ * γ.2.2.2 * m.2.2.2 + c₀ * c₁ * γ.2.1 * m.1 - c₁ ^ 2 * γ.2.2.2 * m.2.1) * hdiv
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha1 hc0) hc1) hg4) hm4 (neg_eq_zero.mp hres)
        have hpre : Polynomial.C (-2 * a₁ * γ.1 ^ 4 * γ.2.2.2 * m.1 ^ 4 * m.2.2.2) *
            (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀) ^ 3 ≠ 0 :=
          mul_ne_zero (Polynomial.C_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            (by norm_num : (-2 : K) ≠ 0) ha1) (pow_ne_zero 4 hg1)) hg4) (pow_ne_zero 4 hm1)) hm4))
            (pow_ne_zero 3 (hpoly_lin_ne c₁ c₀ (Or.inl hc1)))
        exact mul_ne_zero (mul_ne_zero hpre (pow_ne_zero 2 hf1)) hf2 hid
      · -- `m₃ = 0, γ₃ = 0, a₀ ≠ 0`: first force `γ₂ = 0` via `[X, s, 0, 1..1]`!
        have hg2 : γ.2.1 = 0 := by
          have hzt : ∀ s : K,
              Polynomial.C (a₀ * γ.1 ^ 4 * γ.2.1 ^ 2 * γ.2.2.2 ^ 2 * m.1 ^ 6 * m.2.2.2 * s ^ 5 * (c₀ + c₁ * s)) *
                (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀) ^ 5 *
                (Polynomial.C (a₁ * m.2.2.2 - c₁ * m.2.1) * Polynomial.X + Polynomial.C (a₀ * m.2.2.2 - c₀ * m.2.1)) =
              (0 : Polynomial K) := by
            intro s
            let z : Fin 11 → Polynomial K := fun i ↦ if i = 0 then Polynomial.X else if i = 1 then Polynomial.C s else if i = 2 then 0 else 1
            have h := hev_cr z
            simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, aeval_lowerB_a3b3Poly, aeval_lowerA_a3b3Poly,
              a3b3H, rawIdx, upperLow, faceMap, hm3, hg3,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              z, Polynomial.algebraMap_eq,
              show (0 : Fin 11) ≠ 1 by decide, show (0 : Fin 11) ≠ 2 by decide, show (1 : Fin 11) ≠ 0 by decide,
              show (1 : Fin 11) ≠ 2 by decide, show (2 : Fin 11) ≠ 0 by decide, show (2 : Fin 11) ≠ 1 by decide,
              show (3 : Fin 11) ≠ 0 by decide, show (3 : Fin 11) ≠ 1 by decide, show (3 : Fin 11) ≠ 2 by decide,
              show (4 : Fin 11) ≠ 0 by decide, show (4 : Fin 11) ≠ 1 by decide, show (4 : Fin 11) ≠ 2 by decide,
              show (5 : Fin 11) ≠ 0 by decide, show (5 : Fin 11) ≠ 1 by decide, show (5 : Fin 11) ≠ 2 by decide,
              show (6 : Fin 11) ≠ 0 by decide, show (6 : Fin 11) ≠ 1 by decide, show (6 : Fin 11) ≠ 2 by decide,
              show (7 : Fin 11) ≠ 0 by decide, show (7 : Fin 11) ≠ 1 by decide, show (7 : Fin 11) ≠ 2 by decide,
              show (8 : Fin 11) ≠ 0 by decide, show (8 : Fin 11) ≠ 1 by decide, show (8 : Fin 11) ≠ 2 by decide,
              show (9 : Fin 11) ≠ 0 by decide, show (9 : Fin 11) ≠ 1 by decide, show (9 : Fin 11) ≠ 2 by decide,
              show (10 : Fin 11) ≠ 0 by decide, show (10 : Fin 11) ≠ 1 by decide, show (10 : Fin 11) ≠ 2 by decide, ↓reduceIte,
              map_zero, map_mul, map_sub, map_add, map_pow,
              mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, one_mul, mul_one] at h ⊢
            linear_combination h
          have hlin_m : (Polynomial.C (a₁ * m.2.2.2 - c₁ * m.2.1) * Polynomial.X +
              Polynomial.C (a₀ * m.2.2.2 - c₀ * m.2.1) : Polynomial K) ≠ 0 :=
            hpoly_lin_ne _ _ (by
              by_contra hz; push Not at hz
              exact mul_ne_zero hm4 hdet0 (by linear_combination c₀ * hz.1 - c₁ * hz.2))
          have hsc : ∀ s : K, s ≠ 0 → γ.2.1 ^ 2 * (c₀ + c₁ * s) = 0 := fun s hs0 ↦ by
            have h := hzt s
            have hfac := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hlin_m)).resolve_right
              (pow_ne_zero 5 (hpoly_lin_ne c₁ c₀ (Or.inl hc1)))
            have h0 := Polynomial.C_eq_zero.mp hfac
            have hpre : a₀ * γ.1 ^ 4 * γ.2.2.2 ^ 2 * m.1 ^ 6 * m.2.2.2 * s ^ 5 ≠ 0 :=
              mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 (pow_ne_zero 4 hg1))
                (pow_ne_zero 2 hg4)) (pow_ne_zero 6 hm1)) hm4) (pow_ne_zero 5 hs0)
            exact (mul_eq_zero.mp (by linear_combination h0 : (a₀ * γ.1 ^ 4 * γ.2.2.2 ^ 2 * m.1 ^ 6 * m.2.2.2 * s ^ 5) *
              (γ.2.1 ^ 2 * (c₀ + c₁ * s)) = 0)).resolve_left hpre
          have e1 := hsc 1 one_ne_zero; have e2 := hsc 2 (by norm_num)
          exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (by linear_combination e2 - e1 : γ.2.1 ^ 2 * c₁ = 0)).resolve_right hc1)
        -- Now `m₃ = 0, γ₃ = 0, γ₂ = 0`! Use `[X, 1, s, 1..1]`!
        have hzt : ∀ s : K,
            Polynomial.C (-(γ.1 ^ 4 * γ.2.2.2 ^ 4 * m.1 ^ 4 * m.2.2.2 * s ^ 2 * (s - 1) *
              (a₀ * c₀ + a₀ * c₁ * s + a₀ * c₁ + a₁ * c₁ * s))) *
              (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀) ^ 3 *
              (Polynomial.C (a₁ * m.2.2.2 - c₁ * m.2.1) * Polynomial.X + Polynomial.C (a₀ * m.2.2.2 - c₀ * m.2.1)) ^ 3 =
            (0 : Polynomial K) := by
          intro s
          let z : Fin 11 → Polynomial K := fun i ↦ if i = 0 then Polynomial.X else if i = 2 then Polynomial.C s else 1
          have h := hev_cr z
          let Lc : Polynomial K := Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
          let La : Polynomial K := Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
          have hloB : ∀ ℓ : Fin 4, aeval z (lowerB (evalP (a3b3Poly a₁ a₀ c₁ c₀ m γ)) ℓ) =
              if ℓ = 0 ∨ ℓ = 1 then (La * Polynomial.C m.2.2.2 - Lc * Polynomial.C m.2.1) * Polynomial.C (γ.2.2.2 * s)
              else (La * Polynomial.C m.2.2.2 - Lc * Polynomial.C m.2.1) * Polynomial.C γ.2.2.2 := fun ℓ ↦ by
            rw [aeval_lowerB_a3b3Poly]; fin_cases ℓ <;> (simp [z, faceMap, hm3, hg3, hg2, La, Lc, map_mul, map_sub, map_add, map_neg]; try ring; try exact Or.inl trivial)
          have hloA : ∀ ℓ : Fin 4, aeval z (lowerA (evalP (a3b3Poly a₁ a₀ c₁ c₀ m γ)) ℓ) =
              if ℓ = 3 then -(Lc * Polynomial.C (m.1 * γ.1 * s)) else -(Lc * Polynomial.C (m.1 * γ.1)) := fun ℓ ↦ by
            rw [aeval_lowerA_a3b3Poly]; fin_cases ℓ <;> (simp [z, faceMap, hm3, hg3, hg2, Lc, map_mul, map_sub, map_add, map_neg]; try ring; try exact Or.inl trivial)
          simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, hloB, hloA,
            a3b3H, rawIdx, upperLow, hm3, hg3, hg2,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            z, Polynomial.algebraMap_eq,
            show (0 : Fin 4) = 0 ∨ (0 : Fin 4) = 1 by decide,
            show (1 : Fin 4) = 0 ∨ (1 : Fin 4) = 1 by decide,
            show ¬((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1) by decide,
            show ¬((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1) by decide,
            show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
            show (1 : Fin 11) ≠ 0 by decide, show (1 : Fin 11) ≠ 2 by decide,
            show (2 : Fin 11) ≠ 0 by decide, show (5 : Fin 11) ≠ 0 by decide, show (5 : Fin 11) ≠ 2 by decide,
            show (6 : Fin 11) ≠ 0 by decide, show (6 : Fin 11) ≠ 2 by decide,
            show (7 : Fin 11) ≠ 0 by decide, show (7 : Fin 11) ≠ 2 by decide,
            show (8 : Fin 11) ≠ 0 by decide, show (8 : Fin 11) ≠ 2 by decide,
            show (9 : Fin 11) ≠ 0 by decide, show (9 : Fin 11) ≠ 2 by decide,
            true_or, or_true, ↓reduceIte,
            map_zero, map_mul, map_sub, map_add, map_neg, map_pow,
            mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, one_mul, mul_one] at h
          have hLm : Polynomial.C (a₁ * m.2.2.2 - c₁ * m.2.1) * Polynomial.X + Polynomial.C (a₀ * m.2.2.2 - c₀ * m.2.1) =
              La * Polynomial.C m.2.2.2 - Lc * Polynomial.C m.2.1 := by
            simp only [La, Lc, map_sub, map_mul]; ring
          have hLc : Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ = Lc := rfl
          rw [hLm, hLc]
          simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_one]
          clear_value La Lc; linear_combination h
        have hlin_m : (Polynomial.C (a₁ * m.2.2.2 - c₁ * m.2.1) * Polynomial.X +
            Polynomial.C (a₀ * m.2.2.2 - c₀ * m.2.1) : Polynomial K) ≠ 0 :=
          hpoly_lin_ne _ _ (by
            by_contra hz; push Not at hz
            exact mul_ne_zero hm4 hdet0 (by linear_combination c₀ * hz.1 - c₁ * hz.2))
        have hsc : ∀ s : K, s ≠ 0 → s ≠ 1 → a₀ * c₀ + a₀ * c₁ * s + a₀ * c₁ + a₁ * c₁ * s = 0 := fun s hs0 hs1 ↦ by
          have h := hzt s
          have hfac := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pow_ne_zero 3 hlin_m))).resolve_right
            (pow_ne_zero 3 (hpoly_lin_ne c₁ c₀ (Or.inl hc1)))
          have h0 := neg_eq_zero.mp (Polynomial.C_eq_zero.mp hfac)
          exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            (mul_ne_zero (pow_ne_zero 4 hg1) (pow_ne_zero 4 hg4)) (pow_ne_zero 4 hm1)) hm4) (pow_ne_zero 2 hs0))
            (sub_ne_zero.mpr hs1))
        have e2 := hsc 2 (by norm_num) (by norm_num); have e3 := hsc 3 (by norm_num) (by norm_num)
        have ha_sum : a₀ + a₁ = 0 := (mul_eq_zero.mp (by linear_combination e3 - e2 : (a₀ + a₁) * c₁ = 0)).resolve_right hc1
        have hc_sum : c₀ + c₁ = 0 := (mul_eq_zero.mp (by linear_combination e2 - 2 * (e3 - e2) : a₀ * (c₀ + c₁) = 0)).resolve_left ha0
        exact hdet0 (by linear_combination c₀ * ha_sum - a₀ * hc_sum)
    · -- `γ₁ = 0` ⇒ `γ₂ ≠ 0`, `γ₃ ≠ 0`, `m₄ = 0`, `m₃ ≠ 0`, `m₂ ≠ 0`!
      have hg2 : γ.2.1 ≠ 0 := fun h2 ↦ hγ (by simp [gdet, hg1, h2])
      have hg3 : γ.2.2.1 ≠ 0 := fun h3 ↦ hγ (by simp [gdet, hg1, h3])
      have hm4 : m.2.2.2 = 0 := (mul_eq_zero.mp hm4g3).resolve_right hg3
      have hm3 : m.2.2.1 ≠ 0 := fun h3 ↦ hm (by simp [gdet, h3, hm4])
      have hm2 : m.2.1 ≠ 0 := fun h2 ↦ hm (by simp [gdet, h2, hm4])
      by_cases hg4 : γ.2.2.2 = 0
      · -- `m₄ = 0, γ₁ = 0, γ₄ = 0`: use `[X, 1, s, 1..1]`!
        have hzt : ∀ s : K,
            Polynomial.C (γ.2.1 ^ 4 * γ.2.2.1 ^ 4 * m.2.1 ^ 4 * m.2.2.1 * s ^ 2 * (s - 1) *
              (a₀ * c₀ + a₁ * c₀ * s + a₁ * c₀ + a₁ * c₁ * s)) *
              (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀) ^ 3 *
              (Polynomial.C (a₁ * m.2.2.1 - c₁ * m.1) * Polynomial.X + Polynomial.C (a₀ * m.2.2.1 - c₀ * m.1)) ^ 3 =
            (0 : Polynomial K) := by
          intro s
          let z : Fin 11 → Polynomial K := fun i ↦ if i = 0 then Polynomial.X else if i = 2 then Polynomial.C s else 1
          have h := hev_cr z
          let Lc : Polynomial K := Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
          let La : Polynomial K := Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
          have hloB : ∀ ℓ : Fin 4, aeval z (lowerB (evalP (a3b3Poly a₁ a₀ c₁ c₀ m γ)) ℓ) =
              if ℓ = 3 then (La * Polynomial.C m.2.2.1 - Lc * Polynomial.C m.1) * Polynomial.C (γ.2.1 * s)
              else (La * Polynomial.C m.2.2.1 - Lc * Polynomial.C m.1) * Polynomial.C γ.2.1 := fun ℓ ↦ by
            rw [aeval_lowerB_a3b3Poly]; fin_cases ℓ <;> (simp [z, faceMap, hm4, hg1, hg4, La, Lc, map_mul, map_sub, map_add, map_neg]; try ring; try exact Or.inl trivial)
          have hloA : ∀ ℓ : Fin 4, aeval z (lowerA (evalP (a3b3Poly a₁ a₀ c₁ c₀ m γ)) ℓ) =
              if ℓ = 0 ∨ ℓ = 1 then -(Lc * Polynomial.C (m.2.1 * γ.2.2.1 * s)) else -(Lc * Polynomial.C (m.2.1 * γ.2.2.1)) := fun ℓ ↦ by
            rw [aeval_lowerA_a3b3Poly]; fin_cases ℓ <;> (simp [z, faceMap, hm4, hg1, hg4, Lc, map_mul, map_sub, map_add, map_neg]; try ring; try exact Or.inl trivial)
          simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, hloB, hloA,
            a3b3H, rawIdx, upperLow, hm4, hg1, hg4,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            z, Polynomial.algebraMap_eq,
            show (0 : Fin 4) = 0 ∨ (0 : Fin 4) = 1 by decide,
            show (1 : Fin 4) = 0 ∨ (1 : Fin 4) = 1 by decide,
            show ¬((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1) by decide,
            show ¬((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1) by decide,
            show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
            show (1 : Fin 11) ≠ 0 by decide, show (1 : Fin 11) ≠ 2 by decide,
            show (2 : Fin 11) ≠ 0 by decide, show (5 : Fin 11) ≠ 0 by decide, show (5 : Fin 11) ≠ 2 by decide,
            show (6 : Fin 11) ≠ 0 by decide, show (6 : Fin 11) ≠ 2 by decide,
            show (7 : Fin 11) ≠ 0 by decide, show (7 : Fin 11) ≠ 2 by decide,
            show (8 : Fin 11) ≠ 0 by decide, show (8 : Fin 11) ≠ 2 by decide,
            show (9 : Fin 11) ≠ 0 by decide, show (9 : Fin 11) ≠ 2 by decide,
            true_or, or_true, ↓reduceIte,
            map_zero, map_mul, map_sub, map_add, map_neg, map_pow,
            mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, one_mul, mul_one] at h
          have hLm : Polynomial.C (a₁ * m.2.2.1 - c₁ * m.1) * Polynomial.X + Polynomial.C (a₀ * m.2.2.1 - c₀ * m.1) =
              La * Polynomial.C m.2.2.1 - Lc * Polynomial.C m.1 := by
            simp only [La, Lc, map_sub, map_mul]; ring
          have hLc : Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ = Lc := rfl
          rw [hLm, hLc]
          simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_one]
          clear_value La Lc; linear_combination h
        have hlin_m : (Polynomial.C (a₁ * m.2.2.1 - c₁ * m.1) * Polynomial.X +
            Polynomial.C (a₀ * m.2.2.1 - c₀ * m.1) : Polynomial K) ≠ 0 :=
          hpoly_lin_ne _ _ (by
            by_contra hz; push Not at hz
            exact mul_ne_zero hm3 hdet0 (by linear_combination c₀ * hz.1 - c₁ * hz.2))
        have hsc : ∀ s : K, s ≠ 0 → s ≠ 1 → a₀ * c₀ + a₁ * c₀ * s + a₁ * c₀ + a₁ * c₁ * s = 0 := fun s hs0 hs1 ↦ by
          have h := hzt s
          have hfac := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pow_ne_zero 3 hlin_m))).resolve_right
            (pow_ne_zero 3 (hpoly_lin_ne c₁ c₀ (Or.inl hc1)))
          have h0 := Polynomial.C_eq_zero.mp hfac
          exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            (mul_ne_zero (pow_ne_zero 4 hg2) (pow_ne_zero 4 hg3)) (pow_ne_zero 4 hm2)) hm3) (pow_ne_zero 2 hs0))
            (sub_ne_zero.mpr hs1))
        have e2 := hsc 2 (by norm_num) (by norm_num); have e3 := hsc 3 (by norm_num) (by norm_num)
        have hlin1 : a₁ * (c₀ + c₁) = 0 := by linear_combination e3 - e2
        have ha_sum : a₀ + a₁ = 0 := (mul_eq_zero.mp (by linear_combination e2 - 2 * hlin1 : (a₀ + a₁) * c₀ = 0)).resolve_right hc0
        rcases mul_eq_zero.mp hlin1 with ha1 | hc_sum
        · have ha0 : a₀ = 0 := by linear_combination ha_sum - ha1
          exact hdet0 (by simp [ha0, ha1])
        · exact hdet0 (by linear_combination c₀ * ha_sum - a₀ * hc_sum)
      · -- `m₄ = 0, γ₁ = 0, γ₄ ≠ 0`: use `[X, 0, s, 1..1]`!
        have hzt : ∀ s : K,
            Polynomial.C (γ.2.1 * γ.2.2.1 ^ 4 * γ.2.2.2 ^ 2 * m.2.1 ^ 6 * m.2.2.1 * s ^ 5) *
              (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀) ^ 5 *
              (Polynomial.C (a₀ * a₁ * c₀ * γ.2.1 * m.2.2.1 - a₀ * c₀ * c₁ * γ.2.1 * m.1 +
                  a₀ * c₁ ^ 2 * γ.2.2.2 * m.2.1 + a₁ ^ 2 * c₀ * γ.2.1 * m.2.2.1 * s -
                  a₁ * c₀ * c₁ * γ.2.1 * m.1 * s - a₁ * c₀ * c₁ * γ.2.2.2 * m.2.1) * Polynomial.X +
               Polynomial.C (a₀ ^ 2 * c₀ * γ.2.1 * m.2.2.1 + a₀ * a₁ * c₀ * γ.2.1 * m.2.2.1 * s -
                  a₀ * c₀ ^ 2 * γ.2.1 * m.1 + a₀ * c₀ * c₁ * γ.2.2.2 * m.2.1 -
                  a₁ * c₀ ^ 2 * γ.2.1 * m.1 * s - a₁ * c₀ ^ 2 * γ.2.2.2 * m.2.1)) =
            (0 : Polynomial K) := by
          intro s
          let z : Fin 11 → Polynomial K := fun i ↦ if i = 0 then Polynomial.X else if i = 1 then 0 else if i = 2 then Polynomial.C s else 1
          have h := hev_cr z
          simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, aeval_lowerB_a3b3Poly, aeval_lowerA_a3b3Poly,
            a3b3H, rawIdx, upperLow, faceMap, hm4, hg1,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            z, Polynomial.algebraMap_eq,
            show (0 : Fin 11) ≠ 1 by decide, show (0 : Fin 11) ≠ 2 by decide, show (1 : Fin 11) ≠ 0 by decide,
            show (1 : Fin 11) ≠ 2 by decide, show (2 : Fin 11) ≠ 0 by decide, show (2 : Fin 11) ≠ 1 by decide,
            show (3 : Fin 11) ≠ 0 by decide, show (3 : Fin 11) ≠ 1 by decide, show (3 : Fin 11) ≠ 2 by decide,
            show (4 : Fin 11) ≠ 0 by decide, show (4 : Fin 11) ≠ 1 by decide, show (4 : Fin 11) ≠ 2 by decide,
            show (5 : Fin 11) ≠ 0 by decide, show (5 : Fin 11) ≠ 1 by decide, show (5 : Fin 11) ≠ 2 by decide,
            show (6 : Fin 11) ≠ 0 by decide, show (6 : Fin 11) ≠ 1 by decide, show (6 : Fin 11) ≠ 2 by decide,
            show (7 : Fin 11) ≠ 0 by decide, show (7 : Fin 11) ≠ 1 by decide, show (7 : Fin 11) ≠ 2 by decide,
            show (8 : Fin 11) ≠ 0 by decide, show (8 : Fin 11) ≠ 1 by decide, show (8 : Fin 11) ≠ 2 by decide,
            show (9 : Fin 11) ≠ 0 by decide, show (9 : Fin 11) ≠ 1 by decide, show (9 : Fin 11) ≠ 2 by decide,
            show (10 : Fin 11) ≠ 0 by decide, show (10 : Fin 11) ≠ 1 by decide, show (10 : Fin 11) ≠ 2 by decide, ↓reduceIte,
            map_zero, map_mul, map_sub, map_add, map_pow,
            mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, one_mul, mul_one] at h ⊢
          linear_combination h
        have hQ0 : ∀ s : K, s ≠ 0 →
            (Polynomial.C (a₀ * a₁ * c₀ * γ.2.1 * m.2.2.1 - a₀ * c₀ * c₁ * γ.2.1 * m.1 +
                a₀ * c₁ ^ 2 * γ.2.2.2 * m.2.1 + a₁ ^ 2 * c₀ * γ.2.1 * m.2.2.1 * s -
                a₁ * c₀ * c₁ * γ.2.1 * m.1 * s - a₁ * c₀ * c₁ * γ.2.2.2 * m.2.1) * Polynomial.X +
             Polynomial.C (a₀ ^ 2 * c₀ * γ.2.1 * m.2.2.1 + a₀ * a₁ * c₀ * γ.2.1 * m.2.2.1 * s -
                a₀ * c₀ ^ 2 * γ.2.1 * m.1 + a₀ * c₀ * c₁ * γ.2.2.2 * m.2.1 -
                a₁ * c₀ ^ 2 * γ.2.1 * m.1 * s - a₁ * c₀ ^ 2 * γ.2.2.2 * m.2.1) : Polynomial K) = 0 := fun s hs0 ↦ by
          have hpre : Polynomial.C (γ.2.1 * γ.2.2.1 ^ 4 * γ.2.2.2 ^ 2 * m.2.1 ^ 6 * m.2.2.1 * s ^ 5) *
              (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀) ^ 5 ≠ 0 :=
            mul_ne_zero (Polynomial.C_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
              (mul_ne_zero hg2 (pow_ne_zero 4 hg3)) (pow_ne_zero 2 hg4)) (pow_ne_zero 6 hm2)) hm3) (pow_ne_zero 5 hs0)))
              (pow_ne_zero 5 (hpoly_lin_ne c₁ c₀ (Or.inl hc1)))
          exact (mul_eq_zero.mp (hzt s)).resolve_left hpre
        -- Evaluate `hQ0 s` at `t = -c₀ / c₁` (gives `c₀ γ₂ m₃ (a₀ + a₁ s) (a₀ c₁ - a₁ c₀) / c₁ = 0`)!
        have hval : ∀ s : K, s ≠ 0 → c₀ * γ.2.1 * m.2.2.1 * (a₀ + a₁ * s) * (a₀ * c₁ - a₁ * c₀) = 0 := fun s hs0 ↦ by
          have h := congrArg (Polynomial.eval (-c₀ / c₁)) (hQ0 s hs0)
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at h
          have hmul := congrArg (c₁ * ·) h
          rw [mul_zero] at hmul
          have hdiv : c₁ * (-c₀ / c₁) = -c₀ := mul_div_cancel₀ _ hc1
          linear_combination hmul - (a₀ * a₁ * c₀ * γ.2.1 * m.2.2.1 - a₀ * c₀ * c₁ * γ.2.1 * m.1 +
            a₀ * c₁ ^ 2 * γ.2.2.2 * m.2.1 + a₁ ^ 2 * c₀ * γ.2.1 * m.2.2.1 * s -
            a₁ * c₀ * c₁ * γ.2.1 * m.1 * s - a₁ * c₀ * c₁ * γ.2.2.2 * m.2.1) * hdiv
        have hsc : ∀ s : K, s ≠ 0 → a₀ + a₁ * s = 0 := fun s hs0 ↦
          (mul_eq_zero.mp ((mul_eq_zero.mp (hval s hs0)).resolve_right (fun hz ↦ hdet0 (by linear_combination -hz)))).resolve_left
            (mul_ne_zero (mul_ne_zero hc0 hg2) hm3)
        have e1 := hsc 1 one_ne_zero; have e2 := hsc 2 (by norm_num)
        have ha1 : a₁ = 0 := by linear_combination e2 - e1
        have ha0 : a₀ = 0 := by linear_combination e1 - ha1
        exact hdet0 (by simp [ha0, ha1])

/-- Helper: `t ↦ 1/t` (`cubePullConst (0, 1, 1, 0)`) + `gl2Change (0, 1, 1, 0)` turns `(a₁, a₀, c₁, c₀)` into
`(c₀, c₁, a₀, a₁)` in `(A3, B3)`, immediately yielding `a₁ * a₀ = 0` from `c1_mul_c0_eq_zero_of_A3_B3`! -/
private theorem a1_mul_a0_eq_zero_of_A3_B3 [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    {a₁ a₀ c₁ c₀ : K} (hdet0 : a₁ * c₀ - a₀ * c₁ ≠ 0)
    (hA : d.A = (C a₁ * X 0 + C a₀) * X 4 * X 6)
    (hB : d.B = (C c₁ * X 0 + C c₀) * X 5)
    {m γ : K × K × K × K} (hm : gdet m ≠ 0) (hγ : gdet γ ≠ 0)
    (κ : K) (hκ : κ ≠ 0)
    (hC_eq : C m.2.2.1 * ((C γ.1 * X 7 + C γ.2.1) * X 1 * X 3) +
        C m.2.2.2 * ((C γ.2.2.1 * X 7 + C γ.2.2.2) * X 2) = C κ * d.C_p)
    (hD_eq : C m.1 * ((C γ.1 * X 7 + C γ.2.1) * X 1 * X 3) +
        C m.2.1 * ((C γ.2.2.1 * X 7 + C γ.2.2.2) * X 2) = C κ * d.D) : a₁ * a₀ = 0 := by
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let invM : K × K × K × K := (0, 1, 1, 0)
  have hinv : gdet invM ≠ 0 := by simp [invM, gdet]
  set d1 := d.cubePullConst invM
  set d2 := d1.gl2Change invM
  have hirr1 := irreducible_cubePull_const hirr hMA hvars hinv
  have hMA1 := polyMA_cubePull P (fun _ : Fin 8 ↦ invM)
  have hvars1 := vars_cubePull_const hirr hMA hvars hinv
  have hGA1 := genericAgree_cubePull_const_of_irred_full hirr hMA hvars hGA hinv
  have hirr2 : Irreducible (C (gdet invM) * cubePull P (fun _ ↦ invM)) := irreducible_C_mul hirr1 hinv
  have hMA2 : PolyMA (C (gdet invM) * cubePull P (fun _ ↦ invM)) := fun v ↦ by
    rw [degreeOf_mul_eq_add (C_ne_zero.mpr hinv) hirr1.ne_zero v, degreeOf_C, zero_add]; exact hMA1 v
  have hvars2 : (C (gdet invM) * cubePull P (fun _ ↦ invM)).vars = Finset.univ := by rw [vars_C_mul_eq hinv]; exact hvars1
  have hGA2 : GenericAgree (evalP (C (gdet invM) * cubePull P (fun _ ↦ invM))) := (genericAgree_C_mul_iff hMA1 hinv).mpr hGA1
  -- Compute `facePull evenSlots (fun _ ↦ invM)` on `d.A, d.B`, and `facePull oddSlots (fun _ ↦ invM)` on `N₀, E₀`!
  have hfp_even : ∀ (Q : MvPolynomial (Fin 8) K), PolyMA Q → Q.vars ⊆ evenSlots →
      toRat (facePull evenSlots (fun _ ↦ invM) Q) =
        toRat (X 0 * X 4 * X 5 * X 6) * aeval (fun s : Fin 8 ↦ (1 : RatF (Fin 8) K) / toRat (X s)) Q := fun Q hQMA hQv ↦ by
    rw [facePull_toRat_eq hQMA hQv hinv]
    have hprod : (∏ k ∈ evenSlots, (algebraMap K (RatF (Fin 8) K) invM.2.2.1 * toRat (X k) +
        algebraMap K (RatF (Fin 8) K) invM.2.2.2)) = toRat (X 0 * X 4 * X 5 * X 6) := by
      have : evenSlots = ({0, 4, 5, 6} : Finset (Fin 8)) := rfl
      rw [this]; simp [invM, toRat_mul]; ring
    rw [hprod]; congr 1; refine aeval_congr_vars fun s _ ↦ by simp [mobCoord8, invM]
  have hfp_odd : ∀ (Q : MvPolynomial (Fin 8) K), PolyMA Q → Q.vars ⊆ oddSlots →
      toRat (facePull oddSlots (fun _ ↦ invM) Q) =
        toRat (X 1 * X 2 * X 3 * X 7) * aeval (fun s : Fin 8 ↦ (1 : RatF (Fin 8) K) / toRat (X s)) Q := fun Q hQMA hQv ↦ by
    rw [facePull_toRat_eq hQMA hQv hinv]
    have hprod : (∏ k ∈ oddSlots, (algebraMap K (RatF (Fin 8) K) invM.2.2.1 * toRat (X k) +
        algebraMap K (RatF (Fin 8) K) invM.2.2.2)) = toRat (X 1 * X 2 * X 3 * X 7) := by
      have : oddSlots = ({1, 2, 3, 7} : Finset (Fin 8)) := rfl
      rw [this]; simp [invM, toRat_mul]; ring
    rw [hprod]; congr 1; refine aeval_congr_vars fun s _ ↦ by simp [mobCoord8, invM]
  have hXne : ∀ s : Fin 8, toRat (X s : MvPolynomial (Fin 8) K) ≠ 0 := fun s ↦ toRat_ne_zero_iff.mpr (X_ne_zero s)
  have htoC8 : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
  have hd2A : d2.A = (C c₀ * X 0 + C c₁) * X 4 * X 6 := by
    change C 0 * facePull evenSlots (fun _ ↦ invM) d.A + C 1 * facePull evenSlots (fun _ ↦ invM) d.B = _
    rw [map_zero, zero_mul, zero_add, map_one, one_mul]
    apply toRat_injective
    rw [hfp_even d.B d.hB_MA d.hB_vars, hB]
    simp only [map_mul, map_add, aeval_C, aeval_X, toRat_mul, toRat_add, htoC8]
    field_simp [hXne 0, hXne 4, hXne 5, hXne 6]; ring
  have hd2B : d2.B = (C a₀ * X 0 + C a₁) * X 5 := by
    change C 1 * facePull evenSlots (fun _ ↦ invM) d.A + C 0 * facePull evenSlots (fun _ ↦ invM) d.B = _
    rw [map_zero, zero_mul, add_zero, map_one, one_mul]
    apply toRat_injective
    rw [hfp_even d.A d.hA_MA d.hA_vars, hA]
    simp only [map_mul, map_add, aeval_C, aeval_X, toRat_mul, toRat_add, htoC8]
    field_simp [hXne 0, hXne 4, hXne 5, hXne 6]; ring
  -- `gl2Change invM` sends `(C_p, D) ↦ (D, C_p)` (ALL PLUS signs in `gl2Change`!).
  -- And `facePull oddSlots invM` sends `N₀ = (γ₁ X₇ + γ₂) X₁ X₃ ↦ (γ₂ X₇ + γ₁) X₂`, `E₀ = (γ₃ X₇ + γ₄) X₂ ↦ (γ₄ X₇ + γ₃) X₁ X₃`!
  have hd2C : C m.2.1 * ((C γ.2.2.2 * X 7 + C γ.2.2.1) * X 1 * X 3) +
      C m.1 * ((C γ.2.1 * X 7 + C γ.1) * X 2) = C κ * d2.C_p := by
    change _ = C κ * (C 0 * facePull oddSlots (fun _ ↦ invM) d.C_p + C 1 * facePull oddSlots (fun _ ↦ invM) d.D)
    rw [map_zero, zero_mul, zero_add, map_one, one_mul]
    apply toRat_injective
    have hD_fp : toRat (C κ * facePull oddSlots (fun _ ↦ invM) d.D) =
        toRat (X 1 * X 2 * X 3 * X 7) * aeval (fun s : Fin 8 ↦ (1 : RatF (Fin 8) K) / toRat (X s)) (C κ * d.D) := by
      rw [toRat_mul, hfp_odd d.D d.hD_MA d.hD_vars, map_mul, aeval_C, htoC8]; ring
    rw [hD_fp, ← hD_eq]
    simp only [map_add, map_mul, aeval_C, aeval_X, toRat_add, toRat_mul, htoC8]
    field_simp [hXne 1, hXne 2, hXne 3, hXne 7]; ring
  have hd2D : C m.2.2.2 * ((C γ.2.2.2 * X 7 + C γ.2.2.1) * X 1 * X 3) +
      C m.2.2.1 * ((C γ.2.1 * X 7 + C γ.1) * X 2) = C κ * d2.D := by
    change _ = C κ * (C 1 * facePull oddSlots (fun _ ↦ invM) d.C_p + C 0 * facePull oddSlots (fun _ ↦ invM) d.D)
    rw [map_zero, zero_mul, add_zero, map_one, one_mul]
    apply toRat_injective
    have hC_fp : toRat (C κ * facePull oddSlots (fun _ ↦ invM) d.C_p) =
        toRat (X 1 * X 2 * X 3 * X 7) * aeval (fun s : Fin 8 ↦ (1 : RatF (Fin 8) K) / toRat (X s)) (C κ * d.C_p) := by
      rw [toRat_mul, hfp_odd d.C_p d.hC_MA d.hC_vars, map_mul, aeval_C, htoC8]; ring
    rw [hC_fp, ← hC_eq]
    simp only [map_add, map_mul, aeval_C, aeval_X, toRat_add, toRat_mul, htoC8]
    field_simp [hXne 1, hXne 2, hXne 3, hXne 7]; ring
  have hres := c1_mul_c0_eq_zero_of_A3_B3 d2 hirr2 hMA2 hvars2 hGA2
    (a₁ := c₀) (a₀ := c₁) (c₁ := a₀) (c₀ := a₁) (by intro h0; exact hdet0 (by linear_combination h0))
    hd2A hd2B (m := (m.2.2.2, m.2.2.1, m.2.1, m.1)) (γ := (γ.2.2.2, γ.2.2.1, γ.2.1, γ.1))
    (by simp only [gdet] at hm ⊢; intro h0; exact hm (by linear_combination h0))
    (by simp only [gdet] at hγ ⊢; intro h0; exact hγ (by linear_combination h0))
    κ hκ hd2C hd2D
  linear_combination hres

set_option maxHeartbeats 800000 in
/-- Monomial `(A3, B3)` classification (`E1 × O1` and `E1 × O2`):
when `P = X₄ X₆ (r M_N + u M_E) - X₀ X₅ (p M_N + q M_E)` with `p u - q r ≠ 0`, GA forces `P` to be
a complementary binomial, hence `IrrClass P`! -/
private theorem irrClass_of_A3_B3_monomial_E1 [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hGA : GenericAgree (evalP P))
    {r u p q κ : K} (hκ : κ ≠ 0) (hdet : p * u - q * r ≠ 0)
    (hform : C κ * P = a3b3Poly 0 1 1 0 (p, q, r, u) (0, 1, 1, 0) ∨
             C κ * P = a3b3Poly 0 1 1 0 (p, q, r, u) (1, 0, 0, 1)) :
    IrrClass P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  have hP_MA : PolyMA P := by
    rcases hform with h | h
    · intro v; have h1 := polyMA_a3b3Poly 0 1 1 0 (p, q, r, u) (0, 1, 1, 0) v
      rw [← h] at h1
      by_cases hP0 : P = 0
      · subst hP0; simp
      · rwa [degreeOf_mul_eq_add (C_ne_zero.mpr hκ) hP0 v, degreeOf_C, zero_add] at h1
    · intro v; have h1 := polyMA_a3b3Poly 0 1 1 0 (p, q, r, u) (1, 0, 0, 1) v
      rw [← h] at h1
      by_cases hP0 : P = 0
      · subst hP0; simp
      · rwa [degreeOf_mul_eq_add (C_ne_zero.mpr hκ) hP0 v, degreeOf_C, zero_add] at h1
  rw [← irrClass_C_mul_iff hP_MA hκ]
  have hGA_c : GenericAgree (evalP (C κ * P)) := (genericAgree_C_mul_iff hP_MA hκ).mpr hGA
  rcases hform with hEq | hEq
  · -- `E1 × O1`: `X₄ X₆ (r X₁ X₃ + u X₂ X₇) - X₀ X₅ (p X₁ X₃ + q X₂ X₇)`!
    rw [hEq] at hGA_c ⊢
    have hcr := crossPoly_eq_zero_of_genericAgree (polyMA_a3b3Poly 0 1 1 0 (p, q, r, u) (0, 1, 1, 0)) hGA_c 0 1
    have hev : ∀ z : Fin 11 → K,
        crossRep (evalP (a3b3Poly 0 1 1 0 (p, q, r, u) (0, 1, 1, 0))) z
          (fun ℓ ↦ -aeval z (lowerB (evalP (a3b3Poly 0 1 1 0 (p, q, r, u) (0, 1, 1, 0))) ℓ))
          (fun ℓ ↦ aeval z (lowerA (evalP (a3b3Poly 0 1 1 0 (p, q, r, u) (0, 1, 1, 0))) ℓ)) 0 1 = 0 := fun z ↦ by
      have h := congrArg (aeval z) hcr; rw [aeval_crossPoly, map_zero] at h; simpa only [aeval_X] using h
    have hru : r * u = 0 := by
      by_contra hru_ne
      have hr : r ≠ 0 := left_ne_zero_of_mul hru_ne
      have hu : u ≠ 0 := right_ne_zero_of_mul hru_ne
      have h1 := hev ![0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1]
      simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, aeval_lowerB_a3b3Poly, aeval_lowerA_a3b3Poly,
        a3b3H, rawIdx, upperLow, faceMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Algebra.algebraMap_self, RingHom.id_apply] at h1
      have h1' : (r ^ 2 * u ^ 3) * ((q + r) * (p * u + r ^ 2)) = 0 := by linear_combination -h1
      have hqr : q + r = 0 ∨ p * u + r ^ 2 = 0 :=
        mul_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left (mul_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 3 hu)))
      -- Also evaluate at `[1,1,1,1,1,1,1,0,1,1,1]` and `[1,1,1,1,1,1,1,0,2,1,1]`!
      have h2 := hev ![1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1]
      have h3 := hev ![1, 1, 1, 1, 1, 1, 1, 0, 2, 1, 1]
      simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, aeval_lowerB_a3b3Poly, aeval_lowerA_a3b3Poly,
        a3b3H, rawIdx, upperLow, faceMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Algebra.algebraMap_self, RingHom.id_apply,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, one_mul, mul_one] at h2 h3
      rcases hqr with hq_eq | hpu_eq
      · have hq' : q = -r := by linear_combination hq_eq
        have hpur_ne : p * u + r ^ 2 ≠ 0 := by intro hz; exact hdet (by rw [hq']; linear_combination hz)
        have h2' : (r ^ 2 * u * (p * u + r ^ 2) ^ 2) * (p + u) = 0 := by rw [hq'] at h2; linear_combination h2
        have h3' : (r ^ 2 * u * (p * u + r ^ 2) ^ 2) * (p + 4 * u) = 0 := by rw [hq'] at h3; linear_combination h3
        have hpre : r ^ 2 * u * (p * u + r ^ 2) ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hr) hu) (pow_ne_zero 2 hpur_ne)
        have hpu1 : p + u = 0 := (mul_eq_zero.mp h2').resolve_left hpre
        have hpu4 : p + 4 * u = 0 := (mul_eq_zero.mp h3').resolve_left hpre
        exact mul_ne_zero (by norm_num : (3 : K) ≠ 0) hu (by linear_combination hpu4 - hpu1)
      · have hqr_ne : q + r ≠ 0 := fun hz ↦ hdet (by linear_combination hpu_eq - r * hz)
        have hpu_s : p = -(r ^ 2) / u := by field_simp [hu]; linear_combination hpu_eq
        have h2c : (r ^ 4 * (q + r) ^ 2) * ((q - r - u) * (q - r - 2 * u)) = 0 := by
          rw [hpu_s] at h2; field_simp [hu] at h2; linear_combination -h2
        -- Also check `h4` at `[1,1,1,1,1,1,1,0,3,1,1]` (`(q - r - 3 u)(q - r - 6 u)`)!
        have h4 := hev ![1, 1, 1, 1, 1, 1, 1, 0, 3, 1, 1]
        simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, aeval_lowerB_a3b3Poly, aeval_lowerA_a3b3Poly,
          a3b3H, rawIdx, upperLow, faceMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Algebra.algebraMap_self, RingHom.id_apply,
          mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, one_mul, mul_one] at h4
        have h4c : (r ^ 4 * (q + r) ^ 2) * ((q - r - 3 * u) * (q - r - 6 * u)) = 0 := by
          rw [hpu_s] at h4; field_simp [hu] at h4; linear_combination -h4
        have hpre : r ^ 4 * (q + r) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 4 hr) (pow_ne_zero 2 hqr_ne)
        have h2d := mul_eq_zero.mp ((mul_eq_zero.mp h2c).resolve_left hpre)
        have h4d := mul_eq_zero.mp ((mul_eq_zero.mp h4c).resolve_left hpre)
        rcases h2d with hz1 | hz2 <;> rcases h4d with hz3 | hz6
        · exact mul_ne_zero (by norm_num : (2 : K) ≠ 0) hu (by linear_combination hz1 - hz3)
        · exact mul_ne_zero (by norm_num : (5 : K) ≠ 0) hu (by linear_combination hz1 - hz6)
        · exact hu (by linear_combination hz2 - hz3)
        · exact mul_ne_zero (by norm_num : (4 : K) ≠ 0) hu (by linear_combination hz2 - hz6)
    -- Now `r = 0 ∨ u = 0`!
    rcases mul_eq_zero.mp hru with rfl | rfl
    · -- `r = 0` ⇒ `p ≠ 0`, `u ≠ 0`! Prove `q = 0` via 3 points!
      have hp : p ≠ 0 := left_ne_zero_of_mul (by simpa using hdet)
      have hu : u ≠ 0 := right_ne_zero_of_mul (by simpa using hdet)
      have hq : q = 0 := by
        by_contra hq_ne
        have h1 := hev ![1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1]
        have h2 := hev ![1, 1, 1, 1, 1, 2, 1, 1, 0, 1, 1]
        have h3 := hev ![1, 1, 1, 1, 1, 1, 2, 1, 0, 1, 1]
        simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, aeval_lowerB_a3b3Poly, aeval_lowerA_a3b3Poly,
          a3b3H, rawIdx, upperLow, faceMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Algebra.algebraMap_self, RingHom.id_apply,
          mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, one_mul, mul_one] at h1 h2 h3
        have h1' : (p ^ 3 * q ^ 2) * ((q - u) * (p * u + q ^ 2)) = 0 := by linear_combination -h1
        have h2' : (2 * (p ^ 3 * q ^ 2)) * (p * q * u - 2 * p * u ^ 2 + q ^ 3 - q ^ 2 * u) = 0 := by linear_combination -h2
        have h3' : (8 * (p ^ 3 * q ^ 2)) * (p * q * u - p * u ^ 2 + q ^ 3 - 2 * q ^ 2 * u) = 0 := by linear_combination -h3
        have hpre : p ^ 3 * q ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 3 hp) (pow_ne_zero 2 hq_ne)
        have h2a : p * q * u - 2 * p * u ^ 2 + q ^ 3 - q ^ 2 * u = 0 :=
          (mul_eq_zero.mp h2').resolve_left (mul_ne_zero (by norm_num) hpre)
        have h3a : p * q * u - p * u ^ 2 + q ^ 3 - 2 * q ^ 2 * u = 0 :=
          (mul_eq_zero.mp h3').resolve_left (mul_ne_zero (by norm_num) hpre)
        have hdiff : u * (q ^ 2 - p * u) = 0 := by linear_combination h2a - h3a
        have hqp : q ^ 2 - p * u = 0 := (mul_eq_zero.mp hdiff).resolve_left hu
        rcases mul_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left hpre) with hqu | hpuq
        · exact mul_ne_zero hp (pow_ne_zero 2 hu) (by linear_combination -(h2a - (p * u + q ^ 2) * hqu))
        · exact mul_ne_zero (by norm_num : (2 : K) ≠ 0) (pow_ne_zero 2 hq_ne) (by linear_combination hpuq + hqp)
      -- Now `r = 0, q = 0`: `a3b3Poly = C u * ∏_{S} X - C p * ∏_{Sᶜ} X` where `S = {2, 4, 6, 7}`!
      have hbin : a3b3Poly 0 1 1 0 (p, 0, 0, u) (0, 1, 1, 0) =
          C u * (∏ v ∈ ({2, 4, 6, 7} : Finset (Fin 8)), X v) +
          C (-p) * (∏ v ∈ ({2, 4, 6, 7} : Finset (Fin 8))ᶜ, X v) := by
        have hc : ({2, 4, 6, 7} : Finset (Fin 8))ᶜ = {0, 1, 3, 5} := by decide
        rw [hc]; simp [a3b3Poly, Finset.prod_insert]; ring
      rw [hq, hbin] at hGA_c ⊢
      exact irrClass_of_complementary_binomial {2, 4, 6, 7} hu (neg_ne_zero.mpr hp) hGA_c
    · -- `u = 0` ⇒ `q ≠ 0`, `r ≠ 0`! Prove `p = 0` via 3 points (`x0 = 1, 2, 3`, `x8 = 0`)!
      have hq : q ≠ 0 := fun h0 ↦ hdet (by simp [h0])
      have hr : r ≠ 0 := fun h0 ↦ hdet (by simp [h0])
      have hp : p = 0 := by
        by_contra hp_ne
        have h1 := hev ![1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1]
        have h2 := hev ![2, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1]
        have h3 := hev ![3, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1]
        simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, aeval_lowerB_a3b3Poly, aeval_lowerA_a3b3Poly,
          a3b3H, rawIdx, upperLow, faceMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Algebra.algebraMap_self, RingHom.id_apply,
          mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, one_mul, mul_one] at h1 h2 h3
        have hpre : p * q ^ 4 ≠ 0 := mul_ne_zero hp_ne (pow_ne_zero 4 hq)
        have h1' : (p - r) * (p * q + p * r - q * r) = 0 :=
          (mul_eq_zero.mp (by linear_combination -h1 : (p * q ^ 4) * ((p - r) * (p * q + p * r - q * r)) = 0)).resolve_left hpre
        have h2' : (2 * p - r) * (2 * p * q + 2 * p * r - q * r) = 0 :=
          (mul_eq_zero.mp (by linear_combination -h2 : (16 * (p * q ^ 4)) * ((2 * p - r) * (2 * p * q + 2 * p * r - q * r)) = 0)).resolve_left
            (mul_ne_zero (by norm_num) hpre)
        have h3' : (3 * p - r) * (3 * p * q + 3 * p * r - q * r) = 0 :=
          (mul_eq_zero.mp (by linear_combination -h3 : (81 * (p * q ^ 4)) * ((3 * p - r) * (3 * p * q + 3 * p * r - q * r)) = 0)).resolve_left
            (mul_ne_zero (by norm_num) hpre)
        rcases mul_eq_zero.mp h1' with e1a | e1b
        · have h2a : 2 * p - r ≠ 0 := fun hz ↦ hp_ne (by linear_combination hz - e1a)
          have h3a : 3 * p - r ≠ 0 := fun hz ↦ mul_ne_zero (by norm_num : (2 : K) ≠ 0) hp_ne (by linear_combination hz - e1a)
          have e2b := (mul_eq_zero.mp h2').resolve_left h2a
          have e3b := (mul_eq_zero.mp h3').resolve_left h3a
          exact mul_ne_zero hq hr (by linear_combination 2 * e3b - 3 * e2b)
        · rcases mul_eq_zero.mp h2' with e2a | e2b
          · have h3a : 3 * p - r ≠ 0 := fun hz ↦ hp_ne (by linear_combination hz - e2a)
            have e3b := (mul_eq_zero.mp h3').resolve_left h3a
            exact mul_ne_zero hq hr (by linear_combination (e3b - 3 * e1b) / 2)
          · exact mul_ne_zero hq hr (by linear_combination e2b - 2 * e1b)
      have hbin : a3b3Poly 0 1 1 0 (0, q, r, 0) (0, 1, 1, 0) =
          C r * (∏ v ∈ ({1, 3, 4, 6} : Finset (Fin 8)), X v) +
          C (-q) * (∏ v ∈ ({1, 3, 4, 6} : Finset (Fin 8))ᶜ, X v) := by
        have hc : ({1, 3, 4, 6} : Finset (Fin 8))ᶜ = {0, 2, 5, 7} := by decide
        rw [hc]; simp [a3b3Poly, Finset.prod_insert]; ring
      rw [hp, hbin] at hGA_c ⊢
      exact irrClass_of_complementary_binomial {1, 3, 4, 6} hr (neg_ne_zero.mpr hq) hGA_c
  · -- `E1 × O2`: `X₄ X₆ (r X₁ X₃ X₇ + u X₂) - X₀ X₅ (p X₁ X₃ X₇ + q X₂)`!
    rw [hEq] at hGA_c ⊢
    have hcr := crossPoly_eq_zero_of_genericAgree (polyMA_a3b3Poly 0 1 1 0 (p, q, r, u) (1, 0, 0, 1)) hGA_c 0 1
    have hev : ∀ z : Fin 11 → K,
        crossRep (evalP (a3b3Poly 0 1 1 0 (p, q, r, u) (1, 0, 0, 1))) z
          (fun ℓ ↦ -aeval z (lowerB (evalP (a3b3Poly 0 1 1 0 (p, q, r, u) (1, 0, 0, 1))) ℓ))
          (fun ℓ ↦ aeval z (lowerA (evalP (a3b3Poly 0 1 1 0 (p, q, r, u) (1, 0, 0, 1))) ℓ)) 0 1 = 0 := fun z ↦ by
      have h := congrArg (aeval z) hcr; rw [aeval_crossPoly, map_zero] at h; simpa only [aeval_X] using h
    have hru : r * u = 0 := by
      by_contra hru_ne
      have hr : r ≠ 0 := left_ne_zero_of_mul hru_ne
      have hu : u ≠ 0 := right_ne_zero_of_mul hru_ne
      have h1 := hev ![0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1]
      have h2 := hev ![0, 2, 1, 1, 1, 1, 1, 0, 1, 1, 1]
      have h3 := hev ![0, 1, 2, 1, 1, 1, 1, 0, 1, 1, 1]
      simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, aeval_lowerB_a3b3Poly, aeval_lowerA_a3b3Poly,
        a3b3H, rawIdx, upperLow, faceMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Algebra.algebraMap_self, RingHom.id_apply] at h1 h2 h3
      have hpre : r ^ 3 * u ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 3 hr) (pow_ne_zero 2 hu)
      have h1' : (p + u) * (q * r + u ^ 2) = 0 :=
        (mul_eq_zero.mp (by linear_combination h1 : (r ^ 3 * u ^ 2) * ((p + u) * (q * r + u ^ 2)) = 0)).resolve_left hpre
      have h2' : (p + u) * (4 * q * r + u ^ 2) = 0 :=
        (mul_eq_zero.mp (by linear_combination h2 : (4 * (r ^ 3 * u ^ 2)) * ((p + u) * (4 * q * r + u ^ 2)) = 0)).resolve_left
          (mul_ne_zero (by norm_num) hpre)
      have h3' : (4 * p + u) * (q * r + u ^ 2) = 0 :=
        (mul_eq_zero.mp (by linear_combination h3 : (4 * (r ^ 3 * u ^ 2)) * ((4 * p + u) * (q * r + u ^ 2)) = 0)).resolve_left
          (mul_ne_zero (by norm_num) hpre)
      rcases mul_eq_zero.mp h1' with hpu | hqru
      · -- `p = -u`, so `4 p + u = -3 u ≠ 0`, hence `q r + u² = 0` ⇒ `p u - q r = -u² - (-u²) = 0`!
        have h4pu : 4 * p + u ≠ 0 := fun hz ↦ mul_ne_zero (by norm_num : (3 : K) ≠ 0) hu (by linear_combination 4 * hpu - hz)
        have hqru' := (mul_eq_zero.mp h3').resolve_left h4pu
        exact hdet (by linear_combination u * hpu - hqru')
      · -- `q r + u² = 0`, so `4 q r + u² = -3 u² ≠ 0`, hence `p + u = 0` ⇒ `p u - q r = 0`!
        have h4qr : 4 * q * r + u ^ 2 ≠ 0 := fun hz ↦ mul_ne_zero (by norm_num : (3 : K) ≠ 0) (pow_ne_zero 2 hu)
          (by linear_combination 4 * hqru - hz)
        have hpu' := (mul_eq_zero.mp h2').resolve_right h4qr
        exact hdet (by linear_combination u * hpu' - hqru)
    rcases mul_eq_zero.mp hru with rfl | rfl
    · have hp : p ≠ 0 := left_ne_zero_of_mul (by simpa using hdet)
      have hu : u ≠ 0 := right_ne_zero_of_mul (by simpa using hdet)
      have hq : q = 0 := by
        by_contra hq_ne
        have h1 := hev ![1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1]
        have h2 := hev ![1, 1, 1, 1, 1, 2, 1, 1, 0, 1, 1]
        have h3 := hev ![1, 1, 1, 1, 1, 1, 2, 1, 0, 1, 1]
        simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, aeval_lowerB_a3b3Poly, aeval_lowerA_a3b3Poly,
          a3b3H, rawIdx, upperLow, faceMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Algebra.algebraMap_self, RingHom.id_apply,
          mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, one_mul, mul_one] at h1 h2 h3
        have hpre : p ^ 4 * q ≠ 0 := mul_ne_zero (pow_ne_zero 4 hp) hq_ne
        have h1' : (p + u) * (q - u) ^ 2 = 0 :=
          (mul_eq_zero.mp (by linear_combination h1 : (p ^ 4 * q) * ((p + u) * (q - u) ^ 2) = 0)).resolve_left hpre
        have h2' : (q - 2 * u) * (p * q - 2 * p * u + q * u - u ^ 2) = 0 :=
          (mul_eq_zero.mp (by linear_combination h2 : (2 * (p ^ 4 * q)) * ((q - 2 * u) * (p * q - 2 * p * u + q * u - u ^ 2)) = 0)).resolve_left
            (mul_ne_zero (by norm_num) hpre)
        have h3' : (q - u) * (p * q - p * u + q * u - 2 * u ^ 2) = 0 :=
          (mul_eq_zero.mp (by linear_combination h3 : (8 * (p ^ 4 * q)) * ((q - u) * (p * q - p * u + q * u - 2 * u ^ 2)) = 0)).resolve_left
            (mul_ne_zero (by norm_num) hpre)
        rcases mul_eq_zero.mp h1' with hpu | hqu2
        · have h2f : p * q - 2 * p * u + q * u - u ^ 2 = u ^ 2 := by linear_combination (q - 2 * u) * hpu
          have h3f : p * q - p * u + q * u - 2 * u ^ 2 = -(u ^ 2) := by linear_combination (q - u) * hpu
          rw [h2f] at h2'; rw [h3f] at h3'
          have hq2u : q - 2 * u = 0 := (mul_eq_zero.mp h2').resolve_right (pow_ne_zero 2 hu)
          have hqu : q - u = 0 := (mul_eq_zero.mp h3').resolve_right (neg_ne_zero.mpr (pow_ne_zero 2 hu))
          exact hu (by linear_combination hqu - hq2u)
        · have hqu : q - u = 0 := eq_zero_of_pow_eq_zero hqu2
          have h2a : q - 2 * u = -u := by linear_combination hqu
          have h2b : p * q - 2 * p * u + q * u - u ^ 2 = -(p * u) := by linear_combination (p + u) * hqu
          rw [h2a, h2b] at h2'
          exact mul_ne_zero (neg_ne_zero.mpr hu) (neg_ne_zero.mpr (mul_ne_zero hp hu)) h2'
      have hbin : a3b3Poly 0 1 1 0 (p, 0, 0, u) (1, 0, 0, 1) =
          C u * (∏ v ∈ ({2, 4, 6} : Finset (Fin 8)), X v) +
          C (-p) * (∏ v ∈ ({2, 4, 6} : Finset (Fin 8))ᶜ, X v) := by
        have hc : ({2, 4, 6} : Finset (Fin 8))ᶜ = {0, 1, 3, 5, 7} := by decide
        rw [hc]; simp [a3b3Poly, Finset.prod_insert]; ring
      rw [hq, hbin] at hGA_c ⊢
      exact irrClass_of_complementary_binomial {2, 4, 6} hu (neg_ne_zero.mpr hp) hGA_c
    · have hq : q ≠ 0 := fun h0 ↦ hdet (by simp [h0])
      have hr : r ≠ 0 := fun h0 ↦ hdet (by simp [h0])
      have hp : p = 0 := by
        by_contra hp_ne
        have h1 := hev ![1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1]
        have h2 := hev ![2, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1]
        have h3 := hev ![3, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1]
        have h4 := hev ![1, 1, 2, 1, 1, 1, 1, 1, 0, 1, 1]
        simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, aeval_lowerB_a3b3Poly, aeval_lowerA_a3b3Poly,
          a3b3H, rawIdx, upperLow, faceMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Algebra.algebraMap_self, RingHom.id_apply,
          mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, one_mul, mul_one] at h1 h2 h3 h4
        have hpre : p * q ^ 3 ≠ 0 := mul_ne_zero hp_ne (pow_ne_zero 3 hq)
        have h1' : (p - r) * (p ^ 3 + p * q * r - q * r ^ 2) = 0 :=
          (mul_eq_zero.mp (by linear_combination h1 : (p * q ^ 3) * ((p - r) * (p ^ 3 + p * q * r - q * r ^ 2)) = 0)).resolve_left hpre
        have h4' : (p - r) * (4 * p ^ 3 + p * q * r - q * r ^ 2) = 0 :=
          (mul_eq_zero.mp (by linear_combination h4 : (4 * (p * q ^ 3)) * ((p - r) * (4 * p ^ 3 + p * q * r - q * r ^ 2)) = 0)).resolve_left
            (mul_ne_zero (by norm_num) hpre)
        have hpr : p - r = 0 := by
          by_contra hpr_ne
          have e1 := (mul_eq_zero.mp h1').resolve_left hpr_ne
          have e4 := (mul_eq_zero.mp h4').resolve_left hpr_ne
          exact mul_ne_zero (by norm_num : (3 : K) ≠ 0) (pow_ne_zero 3 hp_ne) (by linear_combination e4 - e1)
        have hp_eq : p = r := by linear_combination hpr
        rw [hp_eq] at h2 h3
        have h2' : (16 * (r ^ 4 * q ^ 3)) * (2 * r + q) = 0 := by linear_combination h2
        have h3' : (162 * (r ^ 4 * q ^ 3)) * (3 * r + 2 * q) = 0 := by linear_combination h3
        have hrq : r ^ 4 * q ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 4 hr) (pow_ne_zero 3 hq)
        have e2 : 2 * r + q = 0 := (mul_eq_zero.mp h2').resolve_left (mul_ne_zero (by norm_num) hrq)
        have e3 : 3 * r + 2 * q = 0 := (mul_eq_zero.mp h3').resolve_left (mul_ne_zero (by norm_num) hrq)
        exact hr (by linear_combination 2 * e2 - e3)
      have hbin : a3b3Poly 0 1 1 0 (0, q, r, 0) (1, 0, 0, 1) =
          C r * (∏ v ∈ ({1, 3, 4, 6, 7} : Finset (Fin 8)), X v) +
          C (-q) * (∏ v ∈ ({1, 3, 4, 6, 7} : Finset (Fin 8))ᶜ, X v) := by
        have hc : ({1, 3, 4, 6, 7} : Finset (Fin 8))ᶜ = {0, 2, 5} := by decide
        rw [hc]; simp [a3b3Poly, Finset.prod_insert]; ring
      rw [hp, hbin] at hGA_c ⊢
      exact irrClass_of_complementary_binomial {1, 3, 4, 6, 7} hr (neg_ne_zero.mpr hq) hGA_c

set_option maxHeartbeats 1600000 in
/-- **Thm 6.4 (`irrClass_of_A3_B3`)**: every `(A3, B3)` GA rule is a complementary binomial (after
at most `t ↦ 1/t`), hence `IrrClass P`! -/
theorem irrClass_of_A3_B3 [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    {a₁ a₀ c₁ c₀ : K} (hdet0 : a₁ * c₀ - a₀ * c₁ ≠ 0)
    (hA : d.A = (C a₁ * X 0 + C a₀) * X 4 * X 6)
    (hB : d.B = (C c₁ * X 0 + C c₀) * X 5)
    {m h γ₇ : K × K × K × K} (hm : gdet m ≠ 0) (hh : gdet h ≠ 0) (hγ₇ : gdet γ₇ ≠ 0)
    (hmon : (h.2.1 = 0 ∧ h.2.2.1 = 0) ∨ (h.1 = 0 ∧ h.2.2.2 = 0))
    (hPsi : d.Psi = mobRat8 m (mobRat8 γ₇ (toRat (X 7)) *
      (mobRat8 h (toRat (X 1)) * mobRat8 h (toRat (X 3)) / mobRat8 h (toRat (X 2))))) :
    IrrClass P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  -- First reduce BOTH `h = κ t` and `h = κ / t` to `d.Psi = mobRat8 m' (mobRat8 γ' (X 7) * (X 1 * X 3 / X 2))`!
  have hXne : ∀ s : Fin 8, toRat (X s : MvPolynomial (Fin 8) K) ≠ 0 := fun s ↦ toRat_ne_zero_iff.mpr (X_ne_zero s)
  have hPsi_red : ∃ (m' γ' : K × K × K × K), gdet m' ≠ 0 ∧ gdet γ' ≠ 0 ∧
      d.Psi = mobRat8 m' (mobRat8 γ' (toRat (X 7)) * (toRat (X 1) * toRat (X 3) / toRat (X 2))) := by
    rcases hmon with ⟨h2, h3⟩ | ⟨h1, h4⟩
    · have hh1 : h.1 ≠ 0 := fun hz ↦ hh (by simp [gdet, hz, h2])
      have hh4 : h.2.2.2 ≠ 0 := fun hz ↦ hh (by simp [gdet, h3, hz])
      let lam : K := h.1 / h.2.2.2
      have hlam : lam ≠ 0 := div_ne_zero hh1 hh4
      refine ⟨m, (lam * γ₇.1, lam * γ₇.2.1, γ₇.2.2.1, γ₇.2.2.2), hm,
        by simp only [gdet]; rw [show lam * γ₇.1 * γ₇.2.2.2 - lam * γ₇.2.1 * γ₇.2.2.1 = lam * gdet γ₇ by simp only [gdet]; ring]; exact mul_ne_zero hlam hγ₇, ?_⟩
      rw [hPsi]; congr 1
      have hmh : ∀ s : Fin 8, mobRat8 h (toRat (X s)) = algebraMap K _ lam * toRat (X s) := fun s ↦ by
        simp only [mobRat8, h2, h3, lam, map_zero, add_zero, zero_mul, zero_add, map_div₀]
        have h4' : algebraMap K (RatF (Fin 8) K) h.2.2.2 ≠ 0 := by simp [hh4]
        field_simp [h4']
      rw [hmh 1, hmh 2, hmh 3]
      simp only [mobRat8, map_mul]
      have hlam' : algebraMap K (RatF (Fin 8) K) lam ≠ 0 := (map_ne_zero _).mpr hlam
      field_simp [hlam', hXne 2, mobDen8_ne_zero hγ₇ 7]
    · have hh2 : h.2.1 ≠ 0 := fun hz ↦ hh (by simp [gdet, h1, hz])
      have hh3 : h.2.2.1 ≠ 0 := fun hz ↦ hh (by simp [gdet, hz, h4])
      let lam : K := h.2.1 / h.2.2.1
      have hlam : lam ≠ 0 := div_ne_zero hh2 hh3
      refine ⟨(m.2.1, m.1, m.2.2.2, m.2.2.1), (γ₇.2.2.1, γ₇.2.2.2, lam * γ₇.1, lam * γ₇.2.1),
        by simp only [gdet] at hm ⊢; intro h0; exact hm (by linear_combination -h0),
        by simp only [gdet]; rw [show γ₇.2.2.1 * (lam * γ₇.2.1) - γ₇.2.2.2 * (lam * γ₇.1) = -(lam * gdet γ₇) by simp only [gdet]; ring]; exact neg_ne_zero.mpr (mul_ne_zero hlam hγ₇), ?_⟩
      rw [hPsi]
      have hmh : ∀ s : Fin 8, mobRat8 h (toRat (X s)) = algebraMap K _ lam / toRat (X s) := fun s ↦ by
        simp only [mobRat8, h1, h4, lam, map_zero, zero_mul, zero_add, add_zero, map_div₀]
        have h3' : algebraMap K (RatF (Fin 8) K) h.2.2.1 ≠ 0 := (map_ne_zero _).mpr hh3
        field_simp [h3', hXne s]
      rw [hmh 1, hmh 2, hmh 3]
      have hlam' : algebraMap K (RatF (Fin 8) K) lam ≠ 0 := (map_ne_zero _).mpr hlam
      have hnum7 : algebraMap K (RatF (Fin 8) K) γ₇.1 * toRat (X 7) + algebraMap K _ γ₇.2.1 ≠ 0 := by
        have := mobDen8_ne_zero (g := (γ₇.2.2.1, γ₇.2.2.2, γ₇.1, γ₇.2.1))
          (by simp only [gdet] at hγ₇ ⊢; intro h0; exact hγ₇ (by linear_combination -h0)) 7
        simpa using this
      have hden7 := mobDen8_ne_zero hγ₇ 7
      have ht_ne : mobRat8 γ₇ (toRat (X 7)) * (algebraMap K _ lam / toRat (X 1) * (algebraMap K _ lam / toRat (X 3)) /
          (algebraMap K _ lam / toRat (X 2))) ≠ 0 := by
        simp only [mobRat8]
        exact mul_ne_zero (div_ne_zero hnum7 hden7) (div_ne_zero (mul_ne_zero (div_ne_zero hlam' (hXne 1))
          (div_ne_zero hlam' (hXne 3))) (div_ne_zero hlam' (hXne 2)))
      have hmob_inv : ∀ t : RatF (Fin 8) K, t ≠ 0 →
          mobRat8 m t = mobRat8 (m.2.1, m.1, m.2.2.2, m.2.2.1) (1 / t) := fun t ht ↦ by
        simp only [mobRat8]
        conv_rhs => rw [← mul_div_mul_right _ _ ht]
        have h1' : (algebraMap K (RatF (Fin 8) K) m.2.1 * (1 / t) + algebraMap K _ m.1) * t =
            algebraMap K _ m.1 * t + algebraMap K _ m.2.1 := by
          rw [add_mul, mul_assoc, one_div_mul_cancel ht, mul_one, add_comm]
        have h2' : (algebraMap K (RatF (Fin 8) K) m.2.2.2 * (1 / t) + algebraMap K _ m.2.2.1) * t =
            algebraMap K _ m.2.2.1 * t + algebraMap K _ m.2.2.2 := by
          rw [add_mul, mul_assoc, one_div_mul_cancel ht, mul_one, add_comm]
        rw [h1', h2']
      rw [hmob_inv _ ht_ne]; congr 1
      simp only [mobRat8, map_mul]
      field_simp [hlam', hXne 1, hXne 2, hXne 3, hnum7, hden7]
  obtain ⟨m', γ', hm', hγ', hPsi'⟩ := hPsi_red
  let N₀ : MvPolynomial (Fin 8) K := (C γ'.1 * X 7 + C γ'.2.1) * X 1 * X 3
  let E₀ : MvPolynomial (Fin 8) K := (C γ'.2.2.1 * X 7 + C γ'.2.2.2) * X 2
  have hXMA : ∀ i : Fin 8, PolyMA (X i : MvPolynomial (Fin 8) K) := fun i v ↦ by rw [degreeOf_X]; split_ifs <;> omega
  have hN₀_MA : PolyMA N₀ := by
    have h71 : PolyMA ((C γ'.1 * X 7 + C γ'.2.1) * X 1) :=
      polyMA_mul_disj (polyMA_lin_X γ'.1 γ'.2.1 7) (hXMA 1) (Disjoint.mono (vars_lin_X _ _ 7) (by rw [vars_X]) (by decide))
    have hv71 : ((C γ'.1 * X 7 + C γ'.2.1) * X 1 : MvPolynomial (Fin 8) K).vars ⊆ {1, 7} := by
      classical exact (vars_mul _ _).trans (union_subset ((vars_lin_X _ _ 7).trans (by decide)) (by rw [vars_X]; decide))
    exact polyMA_mul_disj h71 (hXMA 3) (Disjoint.mono hv71 (by rw [vars_X]) (by decide))
  have hE₀_MA : PolyMA E₀ :=
    polyMA_mul_disj (polyMA_lin_X γ'.2.2.1 γ'.2.2.2 7) (hXMA 2) (Disjoint.mono (vars_lin_X _ _ 7) (by rw [vars_X]) (by decide))
  have hN₀_v : N₀.vars ⊆ oddSlots := by
    classical exact (vars_mul _ _).trans (union_subset
      ((vars_mul _ _).trans (union_subset ((vars_lin_X _ _ 7).trans (by decide)) (by rw [vars_X]; decide)))
      (by rw [vars_X]; decide))
  have hE₀_v : E₀.vars ⊆ oddSlots := by
    classical exact (vars_mul _ _).trans (union_subset ((vars_lin_X _ _ 7).trans (by decide)) (by rw [vars_X]; decide))
  have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
  have hE8_ne : toRat E₀ ≠ 0 := by
    simp only [E₀, toRat_mul, toRat_add, htoC]; exact mul_ne_zero (mobDen8_ne_zero hγ' 7) (hXne 2)
  have hNE_ratio : toRat N₀ / toRat E₀ = mobRat8 γ' (toRat (X 7)) * (toRat (X 1) * toRat (X 3) / toRat (X 2)) := by
    simp only [N₀, E₀, mobRat8, toRat_mul, toRat_add, htoC]
    field_simp [mobDen8_ne_zero hγ' 7, hXne 2]
  have hC'_ne : C m'.2.2.1 * N₀ + C m'.2.2.2 * E₀ ≠ 0 := by
    intro h0
    have e1 := congrArg (MvPolynomial.eval (fun i : Fin 8 ↦ if i = 1 ∨ i = 3 then (1 : K) else 0)) h0
    have e2 := congrArg (MvPolynomial.eval (fun i : Fin 8 ↦ if i = 1 ∨ i = 3 ∨ i = 7 then (1 : K) else 0)) h0
    have e3 := congrArg (MvPolynomial.eval (fun i : Fin 8 ↦ if i = 2 then (1 : K) else 0)) h0
    have e4 := congrArg (MvPolynomial.eval (fun i : Fin 8 ↦ if i = 2 ∨ i = 7 then (1 : K) else 0)) h0
    simp [N₀, E₀] at e1 e2 e3 e4
    have hm3 : m'.2.2.1 = 0 := by
      by_contra h3
      have hg2 : γ'.2.1 = 0 := e1.resolve_left h3
      have e2' : m'.2.2.1 = 0 ∨ γ'.1 = 0 := by rw [hg2, add_zero] at e2; exact e2
      have hg1 : γ'.1 = 0 := e2'.resolve_left h3
      exact hγ' (by simp [gdet, hg1, hg2])
    have hm4 : m'.2.2.2 = 0 := by
      by_contra h4
      have hg4 : γ'.2.2.2 = 0 := e3.resolve_left h4
      have e4' : m'.2.2.2 = 0 ∨ γ'.2.2.1 = 0 := by rw [hg4, add_zero] at e4; exact e4
      have hg3 : γ'.2.2.1 = 0 := e4'.resolve_left h4
      exact hγ' (by simp [gdet, hg3, hg4])
    exact hm' (by simp [gdet, hm3, hm4])
  have hPsi_div : d.Psi = toRat (C m'.1 * N₀ + C m'.2.1 * E₀) / toRat (C m'.2.2.1 * N₀ + C m'.2.2.2 * E₀) := by
    rw [hPsi', ← hNE_ratio, mobRat8]
    simp only [toRat_add, toRat_mul, htoC]
    have hnum : algebraMap K (RatF (Fin 8) K) m'.1 * (toRat N₀ / toRat E₀) + algebraMap K _ m'.2.1 =
        (algebraMap K _ m'.1 * toRat N₀ + algebraMap K _ m'.2.1 * toRat E₀) / toRat E₀ := by
      rw [eq_div_iff hE8_ne, add_mul, mul_assoc, div_mul_cancel₀ _ hE8_ne]
    have hden : algebraMap K (RatF (Fin 8) K) m'.2.2.1 * (toRat N₀ / toRat E₀) + algebraMap K _ m'.2.2.2 =
        (algebraMap K _ m'.2.2.1 * toRat N₀ + algebraMap K _ m'.2.2.2 * toRat E₀) / toRat E₀ := by
      rw [eq_div_iff hE8_ne, add_mul, mul_assoc, div_mul_cancel₀ _ hE8_ne]
    rw [hnum, hden, div_div_div_cancel_right₀ hE8_ne]
  obtain ⟨κ, hκ, hC_eq, hD_eq⟩ := eq_C_mul_of_div_eq_odd d hirr hvars hC'_ne
    (polyMA_linComb m'.2.2.1 m'.2.2.2 hN₀_MA hE₀_MA)
    (polyMA_linComb m'.1 m'.2.1 hN₀_MA hE₀_MA)
    (vars_linComb m'.2.2.1 m'.2.2.2 hN₀_v hE₀_v)
    (vars_linComb m'.1 m'.2.1 hN₀_v hE₀_v) hPsi_div
  -- Step 1: `c₁ * c₀ = 0` and `a₁ * a₀ = 0`!
  have hc10 : c₁ * c₀ = 0 := c1_mul_c0_eq_zero_of_A3_B3 d hirr hMA hvars hGA hdet0 hA hB hm' hγ' κ hκ hC_eq hD_eq
  have ha10 : a₁ * a₀ = 0 := a1_mul_a0_eq_zero_of_A3_B3 d hirr hMA hvars hGA hdet0 hA hB hm' hγ' κ hκ hC_eq hD_eq
  -- Step 2: `γ'.1 * γ'.2.1 = 0` and `γ'.2.2.1 * γ'.2.2.2 = 0` by applying Step 1 to `(d.gl2Change (gadj m')).revData`!
  have hg12_34 : γ'.1 * γ'.2.1 = 0 ∧ γ'.2.2.1 * γ'.2.2.2 = 0 := by
    let g := gadj m'
    have hg : gdet g ≠ 0 := by simpa [g, gadj, gdet, mul_comm] using hm'
    set dr := (d.gl2Change g).revData
    have hirr_g : Irreducible (C (gdet g) * P) := irreducible_C_mul hirr hg
    have hMA_g : PolyMA (C (gdet g) * P) := fun v ↦ by
      rw [degreeOf_mul_eq_add (C_ne_zero.mpr hg) hirr.ne_zero v, degreeOf_C, zero_add]; exact hMA v
    have hvars_g : (C (gdet g) * P).vars = Finset.univ := by rw [vars_C_mul_eq hg]; exact hvars
    have hGA_g : GenericAgree (evalP (C (gdet g) * P)) := (genericAgree_C_mul_iff hMA hg).mpr hGA
    let sc : K := gdet m' / κ
    have hsc : sc ≠ 0 := div_ne_zero hm' hκ
    have hD_g : (d.gl2Change g).D = C sc * N₀ := by
      apply mul_left_cancel₀ (C_ne_zero.mpr hκ)
      have h1 : C κ * (d.gl2Change g).D = C (gdet m') * N₀ := by
        simp only [ParityPencilData.gl2Change, g, gadj, gdet, map_neg, map_sub, map_mul, N₀]
        linear_combination -C m'.2.2.2 * hD_eq + C m'.2.1 * hC_eq
      rw [h1, ← mul_assoc (C κ) (C sc), ← map_mul, show κ * sc = gdet m' by simp only [sc]; field_simp [hκ]]
    have hC_g : (d.gl2Change g).C_p = C sc * E₀ := by
      apply mul_left_cancel₀ (C_ne_zero.mpr hκ)
      have h1 : C κ * (d.gl2Change g).C_p = C (gdet m') * E₀ := by
        simp only [ParityPencilData.gl2Change, g, gadj, gdet, map_neg, map_sub, map_mul, E₀]
        linear_combination -C m'.1 * hC_eq + C m'.2.2.1 * hD_eq
      rw [h1, ← mul_assoc (C κ) (C sc), ← map_mul, show κ * sc = gdet m' by simp only [sc]; field_simp [hκ]]
    have hdrA : dr.A = (C (sc * γ'.1) * X 0 + C (sc * γ'.2.1)) * X 4 * X 6 := by
      change revPoly (d.gl2Change g).D = _
      rw [hD_g]; simp only [N₀, revPoly, map_add, map_mul, rename_C, rename_X, sc,
        show Fin.rev (1 : Fin 8) = 6 from rfl, show Fin.rev (3 : Fin 8) = 4 from rfl,
        show Fin.rev (7 : Fin 8) = 0 from rfl]; ring
    have hdrB : dr.B = (C (sc * γ'.2.2.1) * X 0 + C (sc * γ'.2.2.2)) * X 5 := by
      change revPoly (d.gl2Change g).C_p = _
      rw [hC_g]; simp only [E₀, revPoly, map_add, map_mul, rename_C, rename_X, sc,
        show Fin.rev (2 : Fin 8) = 5 from rfl, show Fin.rev (7 : Fin 8) = 0 from rfl]; ring
    have hdet_r : (sc * γ'.1) * (sc * γ'.2.2.2) - (sc * γ'.2.1) * (sc * γ'.2.2.1) ≠ 0 := by
      rw [show (sc * γ'.1) * (sc * γ'.2.2.2) - (sc * γ'.2.1) * (sc * γ'.2.2.1) = sc ^ 2 * gdet γ' by simp only [gdet]; ring]
      exact mul_ne_zero (pow_ne_zero 2 hsc) hγ'
    have hdrC : C m'.2.2.1 * ((C a₁ * X 7 + C a₀) * X 1 * X 3) + C (-m'.1) * ((C c₁ * X 7 + C c₀) * X 2) = C 1 * dr.C_p := by
      change _ = C 1 * -revPoly (d.gl2Change g).B
      simp only [ParityPencilData.gl2Change, g, gadj, revPoly, hA, hB, map_one, one_mul,
        map_add, map_mul, map_neg, rename_C, rename_X,
        show Fin.rev (0 : Fin 8) = 7 from rfl, show Fin.rev (4 : Fin 8) = 3 from rfl,
        show Fin.rev (5 : Fin 8) = 2 from rfl, show Fin.rev (6 : Fin 8) = 1 from rfl]; ring
    have hdrD : C (-m'.2.2.2) * ((C a₁ * X 7 + C a₀) * X 1 * X 3) + C m'.2.1 * ((C c₁ * X 7 + C c₀) * X 2) = C 1 * dr.D := by
      change _ = C 1 * -revPoly (d.gl2Change g).A
      simp only [ParityPencilData.gl2Change, g, gadj, revPoly, hA, hB, map_one, one_mul,
        map_add, map_mul, map_neg, rename_C, rename_X,
        show Fin.rev (0 : Fin 8) = 7 from rfl, show Fin.rev (4 : Fin 8) = 3 from rfl,
        show Fin.rev (5 : Fin 8) = 2 from rfl, show Fin.rev (6 : Fin 8) = 1 from rfl]; ring
    have h1 := c1_mul_c0_eq_zero_of_A3_B3 dr (irreducible_revPoly hirr_g) (polyMA_revPoly hMA_g)
      (vars_revPoly_eq_univ hvars_g) ((genericAgree_revPoly_iff hirr_g hMA_g hvars_g).mpr hGA_g)
      hdet_r hdrA hdrB (m := (-m'.2.2.2, m'.2.1, m'.2.2.1, -m'.1)) (γ := (a₁, a₀, c₁, c₀))
      (by simp only [gdet] at hm' ⊢; intro h0; exact hm' (by linear_combination h0)) hdet0 1 one_ne_zero hdrC hdrD
    have h2 := a1_mul_a0_eq_zero_of_A3_B3 dr (irreducible_revPoly hirr_g) (polyMA_revPoly hMA_g)
      (vars_revPoly_eq_univ hvars_g) ((genericAgree_revPoly_iff hirr_g hMA_g hvars_g).mpr hGA_g)
      hdet_r hdrA hdrB (m := (-m'.2.2.2, m'.2.1, m'.2.2.1, -m'.1)) (γ := (a₁, a₀, c₁, c₀))
      (by simp only [gdet] at hm' ⊢; intro h0; exact hm' (by linear_combination h0)) hdet0 1 one_ne_zero hdrC hdrD
    exact ⟨(mul_eq_zero.mp (by linear_combination h2 : sc ^ 2 * (γ'.1 * γ'.2.1) = 0)).resolve_left (pow_ne_zero 2 hsc),
           (mul_eq_zero.mp (by linear_combination h1 : sc ^ 2 * (γ'.2.2.1 * γ'.2.2.2) = 0)).resolve_left (pow_ne_zero 2 hsc)⟩
  -- Step 3: Dispatch the 2 × 2 = 4 monomial cases to `irrClass_of_A3_B3_monomial_E1`
  -- (using `cubePullConst (0, 1, 1, 0)` to convert `E2` into `E1`!)
  have hP_a3b3 : C κ * P = a3b3Poly a₁ a₀ c₁ c₀ m' γ' := by
    rw [d.hP_eq, a3b3Poly, ← hA, ← hB]; linear_combination -d.A * hC_eq + d.B * hD_eq
  rcases mul_eq_zero.mp ha10 with ha1 | ha0
  · -- `a₁ = 0` ⇒ `a₀ ≠ 0`, `c₁ ≠ 0`, `c₀ = 0` (`E1`!)
    have ha0_ne : a₀ ≠ 0 := fun h0 ↦ hdet0 (by simp [ha1, h0])
    have hc1_ne : c₁ ≠ 0 := fun h1 ↦ hdet0 (by simp [ha1, h1])
    have hc0 : c₀ = 0 := (mul_eq_zero.mp hc10).resolve_left hc1_ne
    rcases mul_eq_zero.mp hg12_34.1 with hg1 | hg2
    · -- `γ₁ = 0` ⇒ `γ₂ ≠ 0`, `γ₃ ≠ 0`, `γ₄ = 0` (`E1 × O1`!)
      have hg2_ne : γ'.2.1 ≠ 0 := fun h2 ↦ hγ' (by simp [gdet, hg1, h2])
      have hg3_ne : γ'.2.2.1 ≠ 0 := fun h3 ↦ hγ' (by simp [gdet, hg1, h3])
      have hg4 : γ'.2.2.2 = 0 := (mul_eq_zero.mp hg12_34.2).resolve_left hg3_ne
      refine irrClass_of_A3_B3_monomial_E1 hGA hκ
        (r := a₀ * m'.2.2.1 * γ'.2.1) (u := a₀ * m'.2.2.2 * γ'.2.2.1)
        (p := c₁ * m'.1 * γ'.2.1) (q := c₁ * m'.2.1 * γ'.2.2.1) ?_ (Or.inl ?_)
      · rw [show (c₁ * m'.1 * γ'.2.1) * (a₀ * m'.2.2.2 * γ'.2.2.1) -
          (c₁ * m'.2.1 * γ'.2.2.1) * (a₀ * m'.2.2.1 * γ'.2.1) = a₀ * c₁ * γ'.2.1 * γ'.2.2.1 * gdet m' by simp only [gdet]; ring]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha0_ne hc1_ne) hg2_ne) hg3_ne) hm'
      · rw [hP_a3b3, ha1, hc0]; simp only [a3b3Poly, hg1, hg4, map_zero, map_one, map_mul, zero_mul, one_mul, mul_one, zero_add, add_zero]; ring
    · -- `γ₂ = 0` ⇒ `γ₁ ≠ 0`, `γ₄ ≠ 0`, `γ₃ = 0` (`E1 × O2`!)
      have hg1_ne : γ'.1 ≠ 0 := fun h1 ↦ hγ' (by simp [gdet, h1, hg2])
      have hg4_ne : γ'.2.2.2 ≠ 0 := fun h4 ↦ hγ' (by simp [gdet, hg2, h4])
      have hg3 : γ'.2.2.1 = 0 := (mul_eq_zero.mp hg12_34.2).resolve_right hg4_ne
      refine irrClass_of_A3_B3_monomial_E1 hGA hκ
        (r := a₀ * m'.2.2.1 * γ'.1) (u := a₀ * m'.2.2.2 * γ'.2.2.2)
        (p := c₁ * m'.1 * γ'.1) (q := c₁ * m'.2.1 * γ'.2.2.2) ?_ (Or.inr ?_)
      · rw [show (c₁ * m'.1 * γ'.1) * (a₀ * m'.2.2.2 * γ'.2.2.2) -
          (c₁ * m'.2.1 * γ'.2.2.2) * (a₀ * m'.2.2.1 * γ'.1) = a₀ * c₁ * γ'.1 * γ'.2.2.2 * gdet m' by simp only [gdet]; ring]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha0_ne hc1_ne) hg1_ne) hg4_ne) hm'
      · rw [hP_a3b3, ha1, hc0]; simp only [a3b3Poly, hg2, hg3, map_zero, map_one, map_mul, zero_mul, one_mul, mul_one, zero_add, add_zero]; ring
  · -- `a₀ = 0` ⇒ `a₁ ≠ 0`, `c₀ ≠ 0`, `c₁ = 0` (`E2`!)
    have ha1_ne : a₁ ≠ 0 := fun h1 ↦ hdet0 (by simp [ha0, h1])
    have hc0_ne : c₀ ≠ 0 := fun h0 ↦ hdet0 (by simp [ha0, h0])
    have hc1 : c₁ = 0 := (mul_eq_zero.mp hc10).resolve_right hc0_ne
    rcases mul_eq_zero.mp hg12_34.1 with hg1 | hg2
    · -- `E2 × O1`: `C κ * P = a3b3Poly 1 0 0 1 (p, q, r, u) (0, 1, 1, 0)` directly!
      have hg2_ne : γ'.2.1 ≠ 0 := fun h2 ↦ hγ' (by simp [gdet, hg1, h2])
      have hg3_ne : γ'.2.2.1 ≠ 0 := fun h3 ↦ hγ' (by simp [gdet, hg1, h3])
      have hg4 : γ'.2.2.2 = 0 := (mul_eq_zero.mp hg12_34.2).resolve_left hg3_ne
      set r := a₁ * m'.2.2.1 * γ'.2.1
      set u := a₁ * m'.2.2.2 * γ'.2.2.1
      set p := c₀ * m'.1 * γ'.2.1
      set q := c₀ * m'.2.1 * γ'.2.2.1
      have hdet : p * u - q * r ≠ 0 := by
        rw [show p * u - q * r = a₁ * c₀ * γ'.2.1 * γ'.2.2.1 * gdet m' by simp only [p, q, r, u, gdet]; ring]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha1_ne hc0_ne) hg2_ne) hg3_ne) hm'
      have hEq : C κ * P = a3b3Poly 1 0 0 1 (p, q, r, u) (0, 1, 1, 0) := by
        rw [hP_a3b3, ha0, hc1]
        simp only [a3b3Poly, hg1, hg4, p, q, r, u, map_zero, map_one, map_mul, zero_mul, one_mul, zero_add, add_zero]; ring
      rw [← irrClass_C_mul_iff hMA hκ]
      have hGA_c : GenericAgree (evalP (a3b3Poly 1 0 0 1 (p, q, r, u) (0, 1, 1, 0))) := by
        rw [← hEq]; exact (genericAgree_C_mul_iff hMA hκ).mpr hGA
      rw [hEq]
      let invM : K × K × K × K := (0, 1, 1, 0)
      have hinv : gdet invM ≠ 0 := by simp [invM, gdet]
      have hGA_invP := genericAgree_cubePull_const_of_irred_full hirr hMA hvars hGA hinv
      have hP_inv_eq : C κ * cubePull P (fun _ ↦ invM) =
          C (-1) * a3b3Poly 1 0 0 1 (u, r, q, p) (0, 1, 1, 0) := by
        apply toRat_injective
        have hXne8 : ∀ s : Fin 8, toRat (X s : MvPolynomial (Fin 8) K) ≠ 0 := fun s ↦ toRat_ne_zero_iff.mpr (X_ne_zero s)
        have hcp : toRat (cubePull P (fun _ ↦ invM)) =
            toRat (∏ s : Fin 8, X s) * aeval (fun s : Fin 8 ↦ (1 : RatF (Fin 8) K) / toRat (X s)) P := by
          rw [cubePull_eq_facePull_mul Finset.univ (fun _ ↦ invM) P (fun _ h ↦ absurd (Finset.subset_univ _) h),
            compl_univ, Finset.prod_empty, mul_one, facePull_toRat_eq hMA (Finset.subset_univ _) hinv]
          have hprod : (∏ k : Fin 8, (algebraMap K (RatF (Fin 8) K) invM.2.2.1 * toRat (X k) +
              algebraMap K (RatF (Fin 8) K) invM.2.2.2)) = toRat (∏ s : Fin 8, X s) := by simp [invM, toRat]
          rw [hprod]; congr 1; refine aeval_congr_vars fun s _ ↦ by simp [invM]
        rw [toRat_mul, hcp, htoC]
        have hκ_pull : algebraMap K (RatF (Fin 8) K) κ * aeval (fun s : Fin 8 ↦ (1 : RatF (Fin 8) K) / toRat (X s)) P =
            aeval (fun s : Fin 8 ↦ (1 : RatF (Fin 8) K) / toRat (X s)) (C κ * P) := by rw [map_mul, aeval_C]
        rw [show algebraMap K (RatF (Fin 8) K) κ * (toRat (∏ s : Fin 8, X s) * aeval _ P) =
            toRat (∏ s : Fin 8, X s) * (algebraMap K (RatF (Fin 8) K) κ * aeval _ P) by ring,
          hκ_pull, hEq, Fin.prod_univ_eight]
        simp only [a3b3Poly, map_sub, map_add, map_mul, map_neg, map_one, map_zero, aeval_C, aeval_X, htoC]
        field_simp [hXne8 0, hXne8 1, hXne8 2, hXne8 3, hXne8 4, hXne8 5, hXne8 6, hXne8 7]; ring
      have hGA_sw : GenericAgree (evalP (a3b3Poly 1 0 0 1 (u, r, q, p) (0, 1, 1, 0))) := by
        have hMA_sw := polyMA_a3b3Poly 1 0 0 1 (u, r, q, p) (0, 1, 1, 0)
        have h1 : GenericAgree (evalP (C (-1) * a3b3Poly 1 0 0 1 (u, r, q, p) (0, 1, 1, 0))) := by
          rw [← hP_inv_eq]; exact (genericAgree_C_mul_iff (polyMA_cubePull P (fun _ ↦ invM)) hκ).mpr hGA_invP
        exact (genericAgree_C_mul_iff hMA_sw (neg_ne_zero.mpr one_ne_zero)).mp h1
      have hcr := crossPoly_eq_zero_of_genericAgree (polyMA_a3b3Poly 1 0 0 1 (p, q, r, u) (0, 1, 1, 0)) hGA_c 0 1
      have hcr_sw := crossPoly_eq_zero_of_genericAgree (polyMA_a3b3Poly 1 0 0 1 (u, r, q, p) (0, 1, 1, 0)) hGA_sw 0 1
      have hev : ∀ z : Fin 11 → K,
          crossRep (evalP (a3b3Poly 1 0 0 1 (p, q, r, u) (0, 1, 1, 0))) z
            (fun ℓ ↦ -aeval z (lowerB (evalP (a3b3Poly 1 0 0 1 (p, q, r, u) (0, 1, 1, 0))) ℓ))
            (fun ℓ ↦ aeval z (lowerA (evalP (a3b3Poly 1 0 0 1 (p, q, r, u) (0, 1, 1, 0))) ℓ)) 0 1 = 0 := fun z ↦ by
        have h := congrArg (aeval z) hcr; rw [aeval_crossPoly, map_zero] at h; simpa only [aeval_X] using h
      have hev_sw : ∀ z : Fin 11 → K,
          crossRep (evalP (a3b3Poly 1 0 0 1 (u, r, q, p) (0, 1, 1, 0))) z
            (fun ℓ ↦ -aeval z (lowerB (evalP (a3b3Poly 1 0 0 1 (u, r, q, p) (0, 1, 1, 0))) ℓ))
            (fun ℓ ↦ aeval z (lowerA (evalP (a3b3Poly 1 0 0 1 (u, r, q, p) (0, 1, 1, 0))) ℓ)) 0 1 = 0 := fun z ↦ by
        have h := congrArg (aeval z) hcr_sw; rw [aeval_crossPoly, map_zero] at h; simpa only [aeval_X] using h
      have he0 : p ^ 3 * q ^ 2 * (q + r) * (p * u + q ^ 2) = 0 := by
        have h := hev ![0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1]
        simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, aeval_lowerB_a3b3Poly, aeval_lowerA_a3b3Poly,
          a3b3H, rawIdx, upperLow, faceMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Algebra.algebraMap_self, RingHom.id_apply] at h
        linear_combination h
      have he0_sw : u ^ 3 * r ^ 2 * (r + q) * (u * p + r ^ 2) = 0 := by
        have h := hev_sw ![0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1]
        simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, aeval_lowerB_a3b3Poly, aeval_lowerA_a3b3Poly,
          a3b3H, rawIdx, upperLow, faceMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Algebra.algebraMap_self, RingHom.id_apply] at h
        linear_combination h
      have he1 := hev ![1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1]
      have he2 := hev ![1, 1, 1, 1, 1, 1, 1, 0, 2, 1, 1]
      simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, aeval_lowerB_a3b3Poly, aeval_lowerA_a3b3Poly,
        a3b3H, rawIdx, upperLow, faceMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Algebra.algebraMap_self, RingHom.id_apply] at he1 he2
      have hpu_zero : p = 0 → u = 0 := fun hp0 ↦ by
        have hq0 : q ≠ 0 := fun hq ↦ hdet (by simp [hp0, hq])
        have hr0 : r ≠ 0 := fun hr ↦ hdet (by simp [hp0, hr])
        by_contra hu0
        rw [hp0, mul_zero, zero_add] at he0_sw
        have hqr : r + q = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp he0_sw).resolve_right (pow_ne_zero 2 hr0))).resolve_left
            (mul_ne_zero (pow_ne_zero 3 hu0) (pow_ne_zero 2 hr0))
        have hr_eq : r = -q := by linear_combination hqr
        have h1 : q ^ 6 * u ^ 2 = 0 := by rw [hp0, hr_eq] at he1; linear_combination he1
        exact mul_ne_zero (pow_ne_zero 6 hq0) (pow_ne_zero 2 hu0) h1
      have hqr_zero : q = 0 → r = 0 := fun hq0 ↦ by
        have hp0 : p ≠ 0 := fun hp ↦ hdet (by simp [hp, hq0])
        have hu0 : u ≠ 0 := fun hu ↦ hdet (by simp [hu, hq0])
        by_contra hr0
        rw [hq0, add_zero] at he0_sw
        have hpu : u * p + r ^ 2 = 0 :=
          (mul_eq_zero.mp he0_sw).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hu0) (pow_ne_zero 2 hr0)) hr0)
        have h1 : (r ^ 2 * u ^ 3 * p) * ((p - r) * (p - 2 * r)) = 0 := by
          rw [hq0] at he1; linear_combination he1 - r ^ 2 * u ^ 3 * (p - r) * hpu
        have h2 : (r ^ 2 * u ^ 3 * p) * ((p - 2 * r) * (p - 4 * r)) = 0 := by
          rw [hq0] at he2; linear_combination he2 - r ^ 2 * u ^ 3 * (p - 2 * r) * 4 * hpu
        have hpre : r ^ 2 * u ^ 3 * p ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hr0) (pow_ne_zero 3 hu0)) hp0
        have he3 := hev ![1, 1, 1, 1, 1, 1, 1, 0, 3, 1, 1]
        simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, aeval_lowerB_a3b3Poly, aeval_lowerA_a3b3Poly,
          a3b3H, rawIdx, upperLow, faceMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Algebra.algebraMap_self, RingHom.id_apply] at he3
        have h3 : (r ^ 2 * u ^ 3 * p) * ((p - 3 * r) * (p - 6 * r)) = 0 := by
          rw [hq0] at he3; linear_combination he3 - r ^ 2 * u ^ 3 * (p - 3 * r) * 9 * hpu
        rcases mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hpre) with hz1 | hz2 <;>
        rcases mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hpre) with hz3 | hz6
        · exact mul_ne_zero (by norm_num : (2 : K) ≠ 0) hr0 (by linear_combination hz1 - hz3)
        · exact mul_ne_zero (by norm_num : (5 : K) ≠ 0) hr0 (by linear_combination hz1 - hz6)
        · exact hr0 (by linear_combination hz2 - hz3)
        · exact mul_ne_zero (by norm_num : (4 : K) ≠ 0) hr0 (by linear_combination hz2 - hz6)
      have hpq_zero : p * q = 0 := by
        by_contra hpq
        have hp0 : p ≠ 0 := left_ne_zero_of_mul hpq
        have hq0 : q ≠ 0 := right_ne_zero_of_mul hpq
        by_cases hru0 : r = 0 ∨ u = 0
        · rcases hru0 with hr0 | hu0
          · have hu0 : u ≠ 0 := fun hu ↦ hdet (by simp [hu, hr0])
            rw [hr0, add_zero] at he0
            have hpu : p * u + q ^ 2 = 0 :=
              (mul_eq_zero.mp he0).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hp0) (pow_ne_zero 2 hq0)) hq0)
            have he1_sw := hev_sw ![1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1]
            have he3_sw := hev_sw ![1, 1, 1, 1, 1, 1, 1, 0, 3, 1, 1]
            simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, aeval_lowerB_a3b3Poly, aeval_lowerA_a3b3Poly,
              a3b3H, rawIdx, upperLow, faceMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Algebra.algebraMap_self, RingHom.id_apply] at he1_sw he3_sw
            have h1 : (q ^ 2 * p ^ 3 * u) * ((u - q) * (u - 2 * q)) = 0 := by
              rw [hr0] at he1_sw; linear_combination he1_sw - q ^ 2 * p ^ 3 * (u - q) * hpu
            have h3 : (q ^ 2 * p ^ 3 * u) * ((u - 3 * q) * (u - 6 * q)) = 0 := by
              rw [hr0] at he3_sw; linear_combination he3_sw - q ^ 2 * p ^ 3 * (u - 3 * q) * 9 * hpu
            have hpre : q ^ 2 * p ^ 3 * u ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq0) (pow_ne_zero 3 hp0)) hu0
            rcases mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hpre) with hz1 | hz2 <;>
            rcases mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hpre) with hz3 | hz6
            · exact mul_ne_zero (by norm_num : (2 : K) ≠ 0) hq0 (by linear_combination hz1 - hz3)
            · exact mul_ne_zero (by norm_num : (5 : K) ≠ 0) hq0 (by linear_combination hz1 - hz6)
            · exact hq0 (by linear_combination hz2 - hz3)
            · exact mul_ne_zero (by norm_num : (4 : K) ≠ 0) hq0 (by linear_combination hz2 - hz6)
          · have hr0 : r ≠ 0 := fun hr ↦ hdet (by simp [hu0, hr])
            rw [hu0, mul_zero, zero_add] at he0
            have hqr : q + r = 0 :=
              (mul_eq_zero.mp ((mul_eq_zero.mp he0).resolve_right (pow_ne_zero 2 hq0))).resolve_left
                (mul_ne_zero (pow_ne_zero 3 hp0) (pow_ne_zero 2 hq0))
            have hq_eq : q = -r := by linear_combination hqr
            have he1_sw := hev_sw ![1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1]
            simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, aeval_lowerB_a3b3Poly, aeval_lowerA_a3b3Poly,
              a3b3H, rawIdx, upperLow, faceMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Algebra.algebraMap_self, RingHom.id_apply] at he1_sw
            have h1 : r ^ 6 * p ^ 2 = 0 := by rw [hu0, hq_eq] at he1_sw; linear_combination he1_sw
            exact mul_ne_zero (pow_ne_zero 6 hr0) (pow_ne_zero 2 hp0) h1
        · push Not at hru0
          obtain ⟨hr0, hu0⟩ := hru0
          by_cases hqr : q + r = 0
          · have hr_eq : r = -q := by linear_combination hqr
            have hpu_ne : p * u + q ^ 2 ≠ 0 := fun h ↦ hdet (by rw [hr_eq]; linear_combination h)
            have h1 : (q ^ 2 * u * (p * u + q ^ 2) ^ 2) * (p + u) = 0 := by rw [hr_eq] at he1; linear_combination he1
            have h2 : (q ^ 2 * u * (p * u + q ^ 2) ^ 2) * (p + 4 * u) = 0 := by rw [hr_eq] at he2; linear_combination he2
            have hpre : q ^ 2 * u * (p * u + q ^ 2) ^ 2 ≠ 0 :=
              mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq0) hu0) (pow_ne_zero 2 hpu_ne)
            have hp1 : p + u = 0 := (mul_eq_zero.mp h1).resolve_left hpre
            have hp4 : p + 4 * u = 0 := (mul_eq_zero.mp h2).resolve_left hpre
            exact mul_ne_zero (by norm_num : (3 : K) ≠ 0) hu0 (by linear_combination hp4 - hp1)
          · have hpu1 : p * u + q ^ 2 = 0 :=
              (mul_eq_zero.mp he0).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hp0) (pow_ne_zero 2 hq0)) hqr)
            have hpu2 : u * p + r ^ 2 = 0 :=
              (mul_eq_zero.mp he0_sw).resolve_left
                (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hu0) (pow_ne_zero 2 hr0)) (by rwa [add_comm]))
            have hr_eq : r = q := by
              have hd : (r - q) * (q + r) = 0 := by linear_combination hpu2 - hpu1
              exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hqr)
            have h8 : 8 * p * q ^ 4 * u ^ 3 = 0 := by
              rw [hr_eq] at he1
              linear_combination he1 - q ^ 2 * u * (p * u + q ^ 2 - 2 * q * u) * (p + u) * hpu1 +
                4 * p * q ^ 3 * u ^ 2 * hpu1
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp0) (pow_ne_zero 4 hq0)) (pow_ne_zero 3 hu0) h8
      rcases mul_eq_zero.mp hpq_zero with hp0 | hq0
      · have hu0 := hpu_zero hp0
        have hq_ne : q ≠ 0 := fun hq ↦ hdet (by simp [hp0, hq])
        have hr_ne : r ≠ 0 := fun hr ↦ hdet (by simp [hp0, hr])
        have hbin : a3b3Poly 1 0 0 1 (p, q, r, u) (0, 1, 1, 0) =
            C r * (∏ v ∈ ({0, 1, 3, 4, 6} : Finset (Fin 8)), X v) +
            C (-q) * (∏ v ∈ ({0, 1, 3, 4, 6} : Finset (Fin 8))ᶜ, X v) := by
          rw [show ({0, 1, 3, 4, 6} : Finset (Fin 8))ᶜ = {2, 5, 7} by decide]
          simp only [a3b3Poly, hp0, hu0, map_zero, map_one, map_neg, zero_mul, one_mul, zero_add, add_zero,
            Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
            show (0 : Fin 8) ≠ 1 by decide, show (0 : Fin 8) ≠ 3 by decide, show (0 : Fin 8) ≠ 4 by decide,
            show (0 : Fin 8) ≠ 6 by decide, show (1 : Fin 8) ≠ 3 by decide, show (1 : Fin 8) ≠ 4 by decide,
            show (1 : Fin 8) ≠ 6 by decide, show (3 : Fin 8) ≠ 4 by decide, show (3 : Fin 8) ≠ 6 by decide,
            show (4 : Fin 8) ≠ 6 by decide, show (2 : Fin 8) ≠ 5 by decide, show (2 : Fin 8) ≠ 7 by decide,
            show (5 : Fin 8) ≠ 7 by decide, or_self, not_false_eq_true]
          ring
        rw [hbin] at hGA_c ⊢
        exact irrClass_of_complementary_binomial {0, 1, 3, 4, 6} hr_ne (neg_ne_zero.mpr hq_ne) hGA_c
      · have hr0 := hqr_zero hq0
        have hp_ne : p ≠ 0 := fun hp ↦ hdet (by simp [hp, hq0])
        have hu_ne : u ≠ 0 := fun hu ↦ hdet (by simp [hu, hq0])
        have hbin : a3b3Poly 1 0 0 1 (p, q, r, u) (0, 1, 1, 0) =
            C u * (∏ v ∈ ({0, 2, 4, 6, 7} : Finset (Fin 8)), X v) +
            C (-p) * (∏ v ∈ ({0, 2, 4, 6, 7} : Finset (Fin 8))ᶜ, X v) := by
          rw [show ({0, 2, 4, 6, 7} : Finset (Fin 8))ᶜ = {1, 3, 5} by decide]
          simp only [a3b3Poly, hq0, hr0, map_zero, map_one, map_neg, zero_mul, one_mul, zero_add, add_zero,
            Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
            show (0 : Fin 8) ≠ 2 by decide, show (0 : Fin 8) ≠ 4 by decide, show (0 : Fin 8) ≠ 6 by decide,
            show (0 : Fin 8) ≠ 7 by decide, show (2 : Fin 8) ≠ 4 by decide, show (2 : Fin 8) ≠ 6 by decide,
            show (2 : Fin 8) ≠ 7 by decide, show (4 : Fin 8) ≠ 6 by decide, show (4 : Fin 8) ≠ 7 by decide,
            show (6 : Fin 8) ≠ 7 by decide, show (1 : Fin 8) ≠ 3 by decide, show (1 : Fin 8) ≠ 5 by decide,
            show (3 : Fin 8) ≠ 5 by decide, or_self, not_false_eq_true]
          ring
        rw [hbin] at hGA_c ⊢
        exact irrClass_of_complementary_binomial {0, 2, 4, 6, 7} hu_ne (neg_ne_zero.mpr hp_ne) hGA_c
    · -- `E2 × O2`: `C κ * P = a3b3Poly 1 0 0 1 (p, q, r, u) (1, 0, 0, 1)` directly!
      have hg1_ne : γ'.1 ≠ 0 := fun h1 ↦ hγ' (by simp [gdet, h1, hg2])
      have hg4_ne : γ'.2.2.2 ≠ 0 := fun h4 ↦ hγ' (by simp [gdet, hg2, h4])
      have hg3 : γ'.2.2.1 = 0 := (mul_eq_zero.mp hg12_34.2).resolve_right hg4_ne
      set r := a₁ * m'.2.2.1 * γ'.1
      set u := a₁ * m'.2.2.2 * γ'.2.2.2
      set p := c₀ * m'.1 * γ'.1
      set q := c₀ * m'.2.1 * γ'.2.2.2
      have hdet : p * u - q * r ≠ 0 := by
        rw [show p * u - q * r = a₁ * c₀ * γ'.1 * γ'.2.2.2 * gdet m' by simp only [p, q, r, u, gdet]; ring]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha1_ne hc0_ne) hg1_ne) hg4_ne) hm'
      have hEq : C κ * P = a3b3Poly 1 0 0 1 (p, q, r, u) (1, 0, 0, 1) := by
        rw [hP_a3b3, ha0, hc1]
        simp only [a3b3Poly, hg2, hg3, p, q, r, u, map_zero, map_one, map_mul, zero_mul, one_mul, zero_add, add_zero]; ring
      rw [← irrClass_C_mul_iff hMA hκ]
      have hGA_c : GenericAgree (evalP (a3b3Poly 1 0 0 1 (p, q, r, u) (1, 0, 0, 1))) := by
        rw [← hEq]; exact (genericAgree_C_mul_iff hMA hκ).mpr hGA
      rw [hEq]
      -- Also pullback by `invM = (0, 1, 1, 0)` gives `GenericAgree` for `(u, r, q, p)`!
      let invM : K × K × K × K := (0, 1, 1, 0)
      have hinv : gdet invM ≠ 0 := by simp [invM, gdet]
      have hGA_invP := genericAgree_cubePull_const_of_irred_full hirr hMA hvars hGA hinv
      have hP_inv_eq : C κ * cubePull P (fun _ ↦ invM) =
          C (-1) * a3b3Poly 1 0 0 1 (u, r, q, p) (1, 0, 0, 1) := by
        apply toRat_injective
        have hXne8 : ∀ s : Fin 8, toRat (X s : MvPolynomial (Fin 8) K) ≠ 0 := fun s ↦ toRat_ne_zero_iff.mpr (X_ne_zero s)
        have hcp : toRat (cubePull P (fun _ ↦ invM)) =
            toRat (∏ s : Fin 8, X s) * aeval (fun s : Fin 8 ↦ (1 : RatF (Fin 8) K) / toRat (X s)) P := by
          rw [cubePull_eq_facePull_mul Finset.univ (fun _ ↦ invM) P (fun _ h ↦ absurd (Finset.subset_univ _) h),
            compl_univ, Finset.prod_empty, mul_one, facePull_toRat_eq hMA (Finset.subset_univ _) hinv]
          have hprod : (∏ k : Fin 8, (algebraMap K (RatF (Fin 8) K) invM.2.2.1 * toRat (X k) +
              algebraMap K (RatF (Fin 8) K) invM.2.2.2)) = toRat (∏ s : Fin 8, X s) := by simp [invM, toRat]
          rw [hprod]; congr 1; refine aeval_congr_vars fun s _ ↦ by simp [invM]
        rw [toRat_mul, hcp, htoC]
        have hκ_pull : algebraMap K (RatF (Fin 8) K) κ * aeval (fun s : Fin 8 ↦ (1 : RatF (Fin 8) K) / toRat (X s)) P =
            aeval (fun s : Fin 8 ↦ (1 : RatF (Fin 8) K) / toRat (X s)) (C κ * P) := by rw [map_mul, aeval_C]
        rw [show algebraMap K (RatF (Fin 8) K) κ * (toRat (∏ s : Fin 8, X s) * aeval _ P) =
            toRat (∏ s : Fin 8, X s) * (algebraMap K (RatF (Fin 8) K) κ * aeval _ P) by ring,
          hκ_pull, hEq, Fin.prod_univ_eight]
        simp only [a3b3Poly, map_sub, map_add, map_mul, map_neg, map_one, map_zero, aeval_C, aeval_X, htoC]
        field_simp [hXne8 0, hXne8 1, hXne8 2, hXne8 3, hXne8 4, hXne8 5, hXne8 6, hXne8 7]; ring
      have hGA_sw : GenericAgree (evalP (a3b3Poly 1 0 0 1 (u, r, q, p) (1, 0, 0, 1))) := by
        have hMA_sw := polyMA_a3b3Poly 1 0 0 1 (u, r, q, p) (1, 0, 0, 1)
        have h1 : GenericAgree (evalP (C (-1) * a3b3Poly 1 0 0 1 (u, r, q, p) (1, 0, 0, 1))) := by
          rw [← hP_inv_eq]; exact (genericAgree_C_mul_iff (polyMA_cubePull P (fun _ ↦ invM)) hκ).mpr hGA_invP
        exact (genericAgree_C_mul_iff hMA_sw (neg_ne_zero.mpr one_ne_zero)).mp h1
      have hcr := crossPoly_eq_zero_of_genericAgree (polyMA_a3b3Poly 1 0 0 1 (p, q, r, u) (1, 0, 0, 1)) hGA_c 0 1
      have hcr_sw := crossPoly_eq_zero_of_genericAgree (polyMA_a3b3Poly 1 0 0 1 (u, r, q, p) (1, 0, 0, 1)) hGA_sw 0 1
      have hev : ∀ z : Fin 11 → K,
          crossRep (evalP (a3b3Poly 1 0 0 1 (p, q, r, u) (1, 0, 0, 1))) z
            (fun ℓ ↦ -aeval z (lowerB (evalP (a3b3Poly 1 0 0 1 (p, q, r, u) (1, 0, 0, 1))) ℓ))
            (fun ℓ ↦ aeval z (lowerA (evalP (a3b3Poly 1 0 0 1 (p, q, r, u) (1, 0, 0, 1))) ℓ)) 0 1 = 0 := fun z ↦ by
        have h := congrArg (aeval z) hcr; rw [aeval_crossPoly, map_zero] at h; simpa only [aeval_X] using h
      have hev_sw : ∀ z : Fin 11 → K,
          crossRep (evalP (a3b3Poly 1 0 0 1 (u, r, q, p) (1, 0, 0, 1))) z
            (fun ℓ ↦ -aeval z (lowerB (evalP (a3b3Poly 1 0 0 1 (u, r, q, p) (1, 0, 0, 1))) ℓ))
            (fun ℓ ↦ aeval z (lowerA (evalP (a3b3Poly 1 0 0 1 (u, r, q, p) (1, 0, 0, 1))) ℓ)) 0 1 = 0 := fun z ↦ by
        have h := congrArg (aeval z) hcr_sw; rw [aeval_crossPoly, map_zero] at h; simpa only [aeval_X] using h
      have he0 : p ^ 2 * q ^ 3 * (p + u) * (p ^ 2 + q * r) = 0 := by
        have h := hev ![0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1]
        simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, aeval_lowerB_a3b3Poly, aeval_lowerA_a3b3Poly,
          a3b3H, rawIdx, upperLow, faceMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Algebra.algebraMap_self, RingHom.id_apply] at h
        linear_combination -h
      have he0_sw : u ^ 2 * r ^ 3 * (u + p) * (u ^ 2 + r * q) = 0 := by
        have h := hev_sw ![0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1]
        simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, aeval_lowerB_a3b3Poly, aeval_lowerA_a3b3Poly,
          a3b3H, rawIdx, upperLow, faceMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Algebra.algebraMap_self, RingHom.id_apply] at h
        linear_combination -h
      have he1 := hev ![1, 1, 1, 1, 1, 1, 1, 0, 2, 1, 1]
      have he2 := hev ![1, 1, 1, 1, 1, 1, 1, 0, 3, 1, 1]
      have he3 := hev ![1, 1, 1, 1, 1, 1, 0, 1, 2, 1, 1]
      simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, aeval_lowerB_a3b3Poly, aeval_lowerA_a3b3Poly,
        a3b3H, rawIdx, upperLow, faceMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Algebra.algebraMap_self, RingHom.id_apply] at he1 he2 he3
      -- Helper: if `p = 0`, then `u = 0`!
      have hpu_zero : p = 0 → u = 0 := fun hp0 ↦ by
        have hq0 : q ≠ 0 := fun hq ↦ hdet (by simp [hp0, hq])
        have hr0 : r ≠ 0 := fun hr ↦ hdet (by simp [hp0, hr])
        by_contra hu0
        rw [hp0, add_zero] at he0_sw
        have hqr : u ^ 2 + r * q = 0 :=
          (mul_eq_zero.mp he0_sw).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu0) (pow_ne_zero 3 hr0)) hu0)
        have hqru_ne : q * u ≠ 0 := mul_ne_zero hq0 hu0
        have h1 : (r ^ 3 * u * (q * u)) * (q - 2 * u) ^ 2 = 0 := by
          rw [hp0] at he1; linear_combination -he1 + r ^ 3 * u * (q - 2 * u) ^ 2 * 2 * hqr
        have h2 : (r ^ 3 * u * (q * u)) * (q - 3 * u) ^ 2 = 0 := by
          rw [hp0] at he2; linear_combination -he2 + r ^ 3 * u * (q - 3 * u) ^ 2 * 3 * hqr
        have hpre : r ^ 3 * u * (q * u) ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hr0) hu0) hqru_ne
        have h1' : q - 2 * u = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1).resolve_left hpre)
        have h2' : q - 3 * u = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2).resolve_left hpre)
        exact hu0 (by linear_combination h1' - h2')
      have hqr_zero : q = 0 → r = 0 := fun hq0 ↦ by
        have hp0 : p ≠ 0 := fun hp ↦ hdet (by simp [hp, hq0])
        have hu0 : u ≠ 0 := fun hu ↦ hdet (by simp [hu, hq0])
        by_contra hr0
        rw [hq0, mul_zero, add_zero] at he0_sw
        have hup : u + p = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp he0_sw).resolve_right (pow_ne_zero 2 hu0))).resolve_left
            (mul_ne_zero (pow_ne_zero 2 hu0) (pow_ne_zero 3 hr0))
        have hu_eq : u = -p := by linear_combination hup
        have h1 : (2 * r * p ^ 6) * (p - 4 * r) = 0 := by
          rw [hq0, hu_eq] at he1; linear_combination he1
        have h3 : (16 * p ^ 2 * r * p ^ 4) * (p - r) = 0 := by
          rw [hq0, hu_eq] at he3; linear_combination -he3
        have hpr4 : p - 4 * r = 0 := (mul_eq_zero.mp h1).resolve_left
          (mul_ne_zero (mul_ne_zero (by norm_num) hr0) (pow_ne_zero 6 hp0))
        have hpr1 : p - r = 0 := (mul_eq_zero.mp h3).resolve_left
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hp0)) hr0) (pow_ne_zero 4 hp0))
        exact mul_ne_zero (by norm_num : (3 : K) ≠ 0) hr0 (by linear_combination hpr1 - hpr4)
      have hpq_zero : p * q = 0 := by
        by_contra hpq
        have hp0 : p ≠ 0 := left_ne_zero_of_mul hpq
        have hq0 : q ≠ 0 := right_ne_zero_of_mul hpq
        by_cases hru0 : r = 0 ∨ u = 0
        · rcases hru0 with hr0 | hu0
          · -- `r = 0` ⇒ `p u ≠ 0`, `he0` forces `p + u = 0` (`u = -p`), then `he1`? Wait: `q = 0` by `hqr_zero` on `hev_sw`!
            have he1_sw := hev_sw ![1, 1, 1, 1, 1, 1, 1, 0, 2, 1, 1]
            have he3_sw := hev_sw ![1, 1, 1, 1, 1, 1, 0, 1, 2, 1, 1]
            simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, aeval_lowerB_a3b3Poly, aeval_lowerA_a3b3Poly,
              a3b3H, rawIdx, upperLow, faceMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Algebra.algebraMap_self, RingHom.id_apply] at he1_sw he3_sw
            have hu0 : u ≠ 0 := fun hu ↦ hdet (by simp [hu, hr0])
            rw [hr0, mul_zero, add_zero] at he0
            have hpu : p + u = 0 :=
              (mul_eq_zero.mp ((mul_eq_zero.mp he0).resolve_right (pow_ne_zero 2 hp0))).resolve_left
                (mul_ne_zero (pow_ne_zero 2 hp0) (pow_ne_zero 3 hq0))
            have hp_eq : p = -u := by linear_combination hpu
            have h1 : (2 * q * u ^ 6) * (u - 4 * q) = 0 := by rw [hr0, hp_eq] at he1_sw; linear_combination he1_sw
            have h3 : (16 * u ^ 2 * q * u ^ 4) * (u - q) = 0 := by rw [hr0, hp_eq] at he3_sw; linear_combination -he3_sw
            have huq4 : u - 4 * q = 0 := (mul_eq_zero.mp h1).resolve_left
              (mul_ne_zero (mul_ne_zero (by norm_num) hq0) (pow_ne_zero 6 hu0))
            have huq1 : u - q = 0 := (mul_eq_zero.mp h3).resolve_left
              (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu0)) hq0) (pow_ne_zero 4 hu0))
            exact mul_ne_zero (by norm_num : (3 : K) ≠ 0) hq0 (by linear_combination huq1 - huq4)
          · -- `u = 0` ⇒ `p = 0` by `hpu_zero` on `hev_sw`!
            have hr0 : r ≠ 0 := fun hr ↦ hdet (by simp [hu0, hr])
            rw [hu0, add_zero] at he0
            have hqr : p ^ 2 + q * r = 0 :=
              (mul_eq_zero.mp he0).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hp0) (pow_ne_zero 3 hq0)) hp0)
            have he1_sw := hev_sw ![1, 1, 1, 1, 1, 1, 1, 0, 2, 1, 1]
            have he2_sw := hev_sw ![1, 1, 1, 1, 1, 1, 1, 0, 3, 1, 1]
            simp only [crossRep, upB, upA, upN, upD, homog_a3b3Poly, aeval_lowerB_a3b3Poly, aeval_lowerA_a3b3Poly,
              a3b3H, rawIdx, upperLow, faceMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Algebra.algebraMap_self, RingHom.id_apply] at he1_sw he2_sw
            have h1 : (q ^ 3 * p * (r * p)) * (r - 2 * p) ^ 2 = 0 := by
              rw [hu0] at he1_sw; linear_combination -he1_sw + q ^ 3 * p * (r - 2 * p) ^ 2 * 2 * hqr
            have h2 : (q ^ 3 * p * (r * p)) * (r - 3 * p) ^ 2 = 0 := by
              rw [hu0] at he2_sw; linear_combination -he2_sw + q ^ 3 * p * (r - 3 * p) ^ 2 * 3 * hqr
            have hpre : q ^ 3 * p * (r * p) ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hq0) hp0) (mul_ne_zero hr0 hp0)
            have h1' : r - 2 * p = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1).resolve_left hpre)
            have h2' : r - 3 * p = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2).resolve_left hpre)
            exact hp0 (by linear_combination h1' - h2')
        · push Not at hru0
          obtain ⟨hr0, hu0⟩ := hru0
          by_cases hpu : p + u = 0
          · have hu_eq : u = -p := by linear_combination hpu
            have hqr_ne : p ^ 2 + q * r ≠ 0 := fun h ↦ hdet (by rw [hu_eq]; linear_combination -h)
            have h1 : (2 * p * r * (p ^ 2 + q * r) ^ 2) * (p ^ 2 - 4 * p * r - q * r) = 0 := by
              rw [hu_eq] at he1; linear_combination he1
            have h2 : (3 * p * r * (p ^ 2 + q * r) ^ 2) * (p ^ 2 - 6 * p * r - q * r) = 0 := by
              rw [hu_eq] at he2; linear_combination he2
            have h1' : p ^ 2 - 4 * p * r - q * r = 0 := (mul_eq_zero.mp h1).resolve_left
              (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp0) hr0) (pow_ne_zero 2 hqr_ne))
            have h2' : p ^ 2 - 6 * p * r - q * r = 0 := (mul_eq_zero.mp h2).resolve_left
              (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp0) hr0) (pow_ne_zero 2 hqr_ne))
            exact mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hp0) hr0 (by linear_combination h1' - h2')
          · have hqr1 : p ^ 2 + q * r = 0 :=
              (mul_eq_zero.mp he0).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hp0) (pow_ne_zero 3 hq0)) hpu)
            have hqr2 : u ^ 2 + r * q = 0 :=
              (mul_eq_zero.mp he0_sw).resolve_left
                (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu0) (pow_ne_zero 3 hr0)) (by rwa [add_comm]))
            have hu_eq : u = p := by
              have hd : (u - p) * (p + u) = 0 := by linear_combination hqr2 - hqr1
              exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hpu)
            have hr_s : r = -(p ^ 2) / q := by field_simp [hq0]; linear_combination hqr1
            have h1 : (4 * p ^ 8 * q ^ 6) * (4 * p ^ 2 + q ^ 2) = 0 := by
              rw [hu_eq, hr_s] at he1; field_simp [hq0] at he1; linear_combination he1
            have h2 : (4 * p ^ 8 * q ^ 6) * (9 * p ^ 2 + q ^ 2) = 0 := by
              rw [hu_eq, hr_s] at he2; field_simp [hq0] at he2; linear_combination he2
            have hpre : 4 * p ^ 8 * q ^ 6 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 8 hp0)) (pow_ne_zero 6 hq0)
            have h1' : 4 * p ^ 2 + q ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left hpre
            have h2' : 9 * p ^ 2 + q ^ 2 = 0 := (mul_eq_zero.mp h2).resolve_left hpre
            exact mul_ne_zero (by norm_num : (5 : K) ≠ 0) (pow_ne_zero 2 hp0) (by linear_combination h2' - h1')
      rcases mul_eq_zero.mp hpq_zero with hp0 | hq0
      · have hu0 := hpu_zero hp0
        have hq_ne : q ≠ 0 := fun hq ↦ hdet (by simp [hp0, hq])
        have hr_ne : r ≠ 0 := fun hr ↦ hdet (by simp [hp0, hr])
        have hbin : a3b3Poly 1 0 0 1 (p, q, r, u) (1, 0, 0, 1) =
            C r * (∏ v ∈ ({0, 1, 3, 4, 6, 7} : Finset (Fin 8)), X v) +
            C (-q) * (∏ v ∈ ({0, 1, 3, 4, 6, 7} : Finset (Fin 8))ᶜ, X v) := by
          rw [show ({0, 1, 3, 4, 6, 7} : Finset (Fin 8))ᶜ = {2, 5} by decide]
          simp only [a3b3Poly, hp0, hu0, map_zero, map_one, map_neg, zero_mul, one_mul, zero_add, add_zero,
            Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
            show (0 : Fin 8) ≠ 1 by decide, show (0 : Fin 8) ≠ 3 by decide, show (0 : Fin 8) ≠ 4 by decide,
            show (0 : Fin 8) ≠ 6 by decide, show (0 : Fin 8) ≠ 7 by decide, show (1 : Fin 8) ≠ 3 by decide,
            show (1 : Fin 8) ≠ 4 by decide, show (1 : Fin 8) ≠ 6 by decide, show (1 : Fin 8) ≠ 7 by decide,
            show (3 : Fin 8) ≠ 4 by decide, show (3 : Fin 8) ≠ 6 by decide, show (3 : Fin 8) ≠ 7 by decide,
            show (4 : Fin 8) ≠ 6 by decide, show (4 : Fin 8) ≠ 7 by decide, show (6 : Fin 8) ≠ 7 by decide,
            show (2 : Fin 8) ≠ 5 by decide, or_self, not_false_eq_true]
          ring
        rw [hbin] at hGA_c ⊢
        exact irrClass_of_complementary_binomial {0, 1, 3, 4, 6, 7} hr_ne (neg_ne_zero.mpr hq_ne) hGA_c
      · have hr0 := hqr_zero hq0
        have hp_ne : p ≠ 0 := fun hp ↦ hdet (by simp [hp, hq0])
        have hu_ne : u ≠ 0 := fun hu ↦ hdet (by simp [hu, hq0])
        have hbin : a3b3Poly 1 0 0 1 (p, q, r, u) (1, 0, 0, 1) =
            C u * (∏ v ∈ ({0, 2, 4, 6} : Finset (Fin 8)), X v) +
            C (-p) * (∏ v ∈ ({0, 2, 4, 6} : Finset (Fin 8))ᶜ, X v) := by
          rw [show ({0, 2, 4, 6} : Finset (Fin 8))ᶜ = {1, 3, 5, 7} by decide]
          simp only [a3b3Poly, hq0, hr0, map_zero, map_one, map_neg, zero_mul, one_mul, zero_add, add_zero,
            Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
            show (0 : Fin 8) ≠ 2 by decide, show (0 : Fin 8) ≠ 4 by decide, show (0 : Fin 8) ≠ 6 by decide,
            show (2 : Fin 8) ≠ 4 by decide, show (2 : Fin 8) ≠ 6 by decide, show (4 : Fin 8) ≠ 6 by decide,
            show (1 : Fin 8) ≠ 3 by decide, show (1 : Fin 8) ≠ 5 by decide, show (1 : Fin 8) ≠ 7 by decide,
            show (3 : Fin 8) ≠ 5 by decide, show (3 : Fin 8) ≠ 7 by decide, show (5 : Fin 8) ≠ 7 by decide,
            or_self, not_false_eq_true]
          ring
        rw [hbin] at hGA_c ⊢
        exact irrClass_of_complementary_binomial {0, 2, 4, 6} hu_ne (neg_ne_zero.mpr hp_ne) hGA_c

/-! ## 6. Master Case 0 Theorem (`irrClass_of_isLowerRank3`) -/

/-- **O2-PAR2 Case 0 Master Theorem (`irrClass_of_isLowerRank3`)**:
Every irreducible, full-support, multi-affine GA cube rule `P` of parity-flattening rank `≤ 2`
with lower-cube Jacobian rank `3` (`d.IsLowerRank3`) over `[IsAlgClosed K] [CharZero K]` lies in
`IrrClass P`! (Direct proof — ZERO Singular, ZERO `O2MainProof`/`ConjS`/`Residual` imports!) -/
theorem irrClass_of_isLowerRank3 [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    (hr3 : d.IsLowerRank3) : IrrClass P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨q, S, hq_ne, hq2, hS_ne, -, hW4, hW5, hW6, hH45⟩ :=
    exists_quad_of_isLowerRank3 d hirr hMA hvars hGA hr3
  obtain ⟨g, κ, hg, hκ, hnorm⟩ := exists_mob_norm_quad hq_ne hq2
  have hqn := cubePullConst_quad_norm d hirr hMA hvars hq_ne hq2 hS_ne hW4 hW5 hW6 hH45 hg hκ
  set d1 := d.cubePullConst g
  have hirr1 := irreducible_cubePull_const hirr hMA hvars hg
  have hMA1 := polyMA_cubePull P (fun _ : Fin 8 ↦ g)
  have hvars1 := vars_cubePull_const hirr hMA hvars hg
  have hGA1 := genericAgree_cubePull_const_of_irred_full hirr hMA hvars hGA hg
  rw [← irrClass_cubePull_const_iff hirr hMA hvars hGA hg]
  rcases hnorm with hnorm1 | hnormX
  · obtain ⟨hW45', hW56', hH45'⟩ := hqn.1 hnorm1
    obtain ⟨g2, hg2, hA1 | hA2⟩ := altNormalForm_of_quad_one d1 hirr1 hvars1 hW45' hW56' hH45'
    · obtain ⟨a₁, a₀, c₁, c₀, lam, hdet0, hlam, hA, hB⟩ := hA1
      set d2 := d1.gl2Change g2
      have hirr2 : Irreducible (C (gdet g2) * cubePull P (fun _ ↦ g)) := irreducible_C_mul hirr1 hg2
      have hMA2 : PolyMA (C (gdet g2) * cubePull P (fun _ ↦ g)) := fun v ↦ by
        rw [degreeOf_mul_eq_add (C_ne_zero.mpr hg2) hirr1.ne_zero v, degreeOf_C, zero_add]; exact hMA1 v
      have hvars2 : (C (gdet g2) * cubePull P (fun _ ↦ g)).vars = Finset.univ := by rw [vars_C_mul_eq hg2]; exact hvars1
      have hGA2 : GenericAgree (evalP (C (gdet g2) * cubePull P (fun _ ↦ g))) := (genericAgree_C_mul_iff hMA1 hg2).mpr hGA1
      rw [← irrClass_C_mul_iff hMA1 hg2]
      have hr3_2 : d2.IsLowerRank3 := isLowerRank3_of_A1 d2 hirr2 hMA2 hvars2 hGA2 hA hB
      have hr3_rev := isLowerRank3_revData d2 hirr2 hMA2 hvars2 hGA2 hr3_2
      obtain ⟨m, h, γ₇, hm, hh, hγ₇, ⟨lam₇, hlam₇, hB1⟩ | ⟨t₇, hB2⟩ | hB3⟩ :=
        oddAltForm_of_isLowerRank3 d2 hirr2 hMA2 hvars2 hGA2 hr3_rev
      · have hv := vecE3_mem_ker_A1 d2 hdet0 hA hB
        have hh3 := affine_h_of_vecE3_B1 d2 hirr2 hMA2 hvars2 hGA2 hm hh hγ₇ hlam₇ hB1 hv
        have hh1 : h.1 ≠ 0 := fun h1 ↦ hh (by simp [gdet, h1, hh3])
        have hh4 : h.2.2.2 ≠ 0 := fun h4 ↦ hh (by simp [gdet, hh3, h4])
        -- `mobRat8 h t = (h.1 / h.2.2.2) * t + h.2.1 / h.2.2.2`, so `h(X₁) - h(X₂) + h(X₃) = (h.1 / h.2.2.2) (X₁ - X₂ + X₃) + h.2.1 / h.2.2.2`!
        let s₇ : K := lam₇ * (h.1 / h.2.2.2)
        have hs₇ : s₇ ≠ 0 := mul_ne_zero hlam₇ (div_ne_zero hh1 hh4)
        let δ : K := lam₇ * (h.2.1 / h.2.2.2)
        let γ₇' : K × K × K × K := (γ₇.1 + δ * γ₇.2.2.1, γ₇.2.1 + δ * γ₇.2.2.2, γ₇.2.2.1, γ₇.2.2.2)
        have hγ₇' : gdet γ₇' ≠ 0 := by
          rw [show gdet γ₇' = gdet γ₇ by simp only [γ₇', gdet]; ring]; exact hγ₇
        have hB1' : d2.Psi = mobRat8 m (mobRat8 γ₇' (toRat (X 7)) +
            algebraMap K (RatF (Fin 8) K) s₇ * (toRat (X 1) - toRat (X 2) + toRat (X 3))) := by
          rw [hB1]; congr 1
          have hmh : ∀ s : Fin 8, mobRat8 h (toRat (X s)) =
              algebraMap K _ (h.1 / h.2.2.2) * toRat (X s) + algebraMap K _ (h.2.1 / h.2.2.2) := fun s ↦ by
            simp only [mobRat8, hh3, map_zero, zero_mul, zero_add, map_div₀]
            have h4' : algebraMap K (RatF (Fin 8) K) h.2.2.2 ≠ 0 := by simp [hh4]
            field_simp [h4']
          rw [hmh 1, hmh 2, hmh 3]
          simp only [mobRat8, γ₇', s₇, δ, map_add, map_mul, map_div₀]
          have h4' : algebraMap K (RatF (Fin 8) K) h.2.2.2 ≠ 0 := (map_ne_zero _).mpr hh4
          have hd7 : toRat (X 7) * algebraMap K (RatF (Fin 8) K) γ₇.2.2.1 + algebraMap K _ γ₇.2.2.2 ≠ 0 := by
            rw [mul_comm]; exact mobDen8_ne_zero hγ₇ 7
          field_simp [mobDen8_ne_zero hγ₇ 7, hd7, h4']; ring
        exact irrClass_of_A1_B1 d2 hirr2 hMA2 hvars2 hGA2 hdet0 hlam hA hB hm hγ₇' hs₇ hB1'
      · exact False.elim (kill_B2_of_vecE3 d2 hirr2 hMA2 hvars2 hGA2 hm hh hγ₇ t₇ hB2 (vecE3_mem_ker_A1 d2 hdet0 hA hB))
      · exact False.elim (kill_B3_of_vecE3 d2 hirr2 hMA2 hvars2 hGA2 hm hh hγ₇ hB3 (vecE3_mem_ker_A1 d2 hdet0 hA hB))
    · obtain ⟨a₁, a₀, c₁, c₀, t, hdet0, hA, hB⟩ := hA2
      set d2 := d1.gl2Change g2
      have hirr2 : Irreducible (C (gdet g2) * cubePull P (fun _ ↦ g)) := irreducible_C_mul hirr1 hg2
      have hMA2 : PolyMA (C (gdet g2) * cubePull P (fun _ ↦ g)) := fun v ↦ by
        rw [degreeOf_mul_eq_add (C_ne_zero.mpr hg2) hirr1.ne_zero v, degreeOf_C, zero_add]; exact hMA1 v
      have hvars2 : (C (gdet g2) * cubePull P (fun _ ↦ g)).vars = Finset.univ := by rw [vars_C_mul_eq hg2]; exact hvars1
      have hGA2 : GenericAgree (evalP (C (gdet g2) * cubePull P (fun _ ↦ g))) := (genericAgree_C_mul_iff hMA1 hg2).mpr hGA1
      have hr3_2 : d2.IsLowerRank3 := isLowerRank3_of_A2 d2 hirr2 hMA2 hvars2 hGA2 hA hB
      have hr3_rev := isLowerRank3_revData d2 hirr2 hMA2 hvars2 hGA2 hr3_2
      obtain ⟨m, h, γ₇, hm, hh, hγ₇, ⟨lam₇, hlam₇, hB1⟩ | ⟨t₇, hB2⟩ | hB3⟩ :=
        oddAltForm_of_isLowerRank3 d2 hirr2 hMA2 hvars2 hGA2 hr3_rev
      · have hh3 := affine_h_of_vecE3_B1 d2 hirr2 hMA2 hvars2 hGA2 hm hh hγ₇ hlam₇ hB1 (vecE3_mem_ker_A2 d2 hA hB)
        exact False.elim (kill_A2_B1_of_affine d2 hirr2 hMA2 hvars2 hGA2 hdet0 hA hB hm hh hγ₇ hlam₇ hh3 hB1)
      · exact False.elim (kill_B2_of_vecE3 d2 hirr2 hMA2 hvars2 hGA2 hm hh hγ₇ t₇ hB2 (vecE3_mem_ker_A2 d2 hA hB))
      · exact False.elim (kill_B3_of_vecE3 d2 hirr2 hMA2 hvars2 hGA2 hm hh hγ₇ hB3 (vecE3_mem_ker_A2 d2 hA hB))
  · obtain ⟨hW45', hW56', hH45'⟩ := hqn.2 hnormX
    obtain ⟨g2, hg2, a₁, a₀, c₁, c₀, hdet0, hA, hB⟩ := altNormalForm_of_quad_X d1 hirr1 hvars1 hW45' hW56' hH45'
    set d2 := d1.gl2Change g2
    have hirr2 : Irreducible (C (gdet g2) * cubePull P (fun _ ↦ g)) := irreducible_C_mul hirr1 hg2
    have hMA2 : PolyMA (C (gdet g2) * cubePull P (fun _ ↦ g)) := fun v ↦ by
      rw [degreeOf_mul_eq_add (C_ne_zero.mpr hg2) hirr1.ne_zero v, degreeOf_C, zero_add]; exact hMA1 v
    have hvars2 : (C (gdet g2) * cubePull P (fun _ ↦ g)).vars = Finset.univ := by rw [vars_C_mul_eq hg2]; exact hvars1
    have hGA2 : GenericAgree (evalP (C (gdet g2) * cubePull P (fun _ ↦ g))) := (genericAgree_C_mul_iff hMA1 hg2).mpr hGA1
    rw [← irrClass_C_mul_iff hMA1 hg2]
    have hr3_2 : d2.IsLowerRank3 := isLowerRank3_of_A3 d2 hirr2 hMA2 hvars2 hGA2 hA hB
    have hr3_rev := isLowerRank3_revData d2 hirr2 hMA2 hvars2 hGA2 hr3_2
    obtain ⟨m, h, γ₇, hm, hh, hγ₇, ⟨lam₇, hlam₇, hB1⟩ | ⟨t₇, hB2⟩ | hB3⟩ :=
      oddAltForm_of_isLowerRank3 d2 hirr2 hMA2 hvars2 hGA2 hr3_rev
    · exact False.elim (kill_B1_of_vecE3' d2 hirr2 hMA2 hvars2 hGA2 hm hh hγ₇ hlam₇ hB1 (vecE3'_mem_ker_A3 d2 hA hB))
    · exact False.elim (kill_B2_of_vecE3' d2 hirr2 hMA2 hvars2 hGA2 hm hh hγ₇ t₇ hB2 (vecE3'_mem_ker_A3 d2 hA hB))
    · have hmon := monom_h_of_vecE3'_B3 d2 hirr2 hMA2 hvars2 hGA2 hm hh hγ₇ hB3 (vecE3'_mem_ker_A3 d2 hA hB)
      exact irrClass_of_A3_B3 d2 hirr2 hMA2 hvars2 hGA2 hdet0 (by rw [hA]; ring) hB hm hh hγ₇ hmon hB3

end

end IntegrableSystems.CubeType.O2Direct


