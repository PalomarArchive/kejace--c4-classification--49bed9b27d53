module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm631TowerAlg

/-!
# The tower step of Theorem 63.1: the power-series computation on the data family `G`

Jet tower `docs/conjectures/o2-jet-tower.md` §§56, 63. Data family `G` near a level point
`a = (a₀, a₁, a₂)`: `x = a₀`, `x_i = a₁`, `x_ij = a₂ + ε ξ_ij`, over `B = K⟦ε⟧`. With
`γ(X_s)R − ∂₇R·(γ(X_s)X₇ + δ(X_s)) = Π_s·w` (`γ, δ` affine, `w` in `X₀, …, X₃`, `w` zero on the
diagonal), every lower value is exactly `φ(x_{s(c)})` (`φ = −δ/γ`), the slot-`s` value of every
upper cube is the same, and the cleared top equalities become `Π_i w_i A_j = Π_j w_j A_i`.
Their `ε⁴` coefficients are `μ²·eD′·(P_i Ω_i D_j − P_j Ω_j D_i)` (`CubeTypeO2ConjS1Thm631TowerAlg`).

* **`t631_core`**: the identities `P_i Ω_i D_j = P_j Ω_j D_i` at every `ξ` with nonzero lower
  first-order slopes, from the explicit first-order data of `R` at the lower and upper level
  points.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2ConjSInfra O2MainConditional O2LevelIdeal O2ConjS O2PairTower

noncomputable section

variable {K : Type*} [Field K]

local notation "PC" => (PowerSeries.C : K →+* PowerSeries K)
local notation "PX" => (PowerSeries.X : PowerSeries K)
local notation "PCC" => (PowerSeries.constantCoeff : PowerSeries K →+* K)

theorem t631_aeval_const {σ : Type*} (p : σ → K) (f : MvPolynomial σ K) :
    aeval (fun k ↦ PC (p k)) f = PC (eval p f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [PowerSeries.algebraMap_eq]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

theorem t631_cc_aeval {σ : Type*} (U : σ → PowerSeries K) (f : MvPolynomial σ K) :
    PCC (aeval U f) = eval (fun k ↦ PCC (U k)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [PowerSeries.algebraMap_eq]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

/-- `P = R(…, X₇)` is affine in `X₇`: the difference of the values at `1` and `0` is `∂₇P`. -/
theorem t631_slope {B : Type*} [CommRing B] [Algebra K B] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (v : Fin 8 → B) :
    aeval (update v 7 1) P - aeval (update v 7 0) P = aeval (update v 7 0) (pderiv 7 P) := by
  obtain ⟨he, h7⟩ := (aff_of_degreeOf_le (hP 7)).eq
  have hz : (7 : Fin 8) ∉ (P - X 7 * pderiv 7 P).vars := by
    rw [show P - X 7 * pderiv 7 P = zs 7 P by linear_combination he]
    exact notMem_vars_zs_self 7 P
  have key : ∀ t : B, aeval (update v 7 t) P =
      t * aeval (update v 7 0) (pderiv 7 P) + aeval (update v 7 0) (P - X 7 * pderiv 7 P) := by
    intro t
    rw [← aeval_update_of_notMem h7 v t 0, ← aeval_update_of_notMem hz v t 0]
    simp
  rw [key 1, key 0]; ring

/-- A polynomial in `X₀, …, X₃` only sees the first four coordinates. -/
theorem t631_aeval_congr_w {B : Type*} [CommRing B] [Algebra K B] {w : MvPolynomial (Fin 8) K}
    (hw : ∀ v : Fin 8, 3 < v → v ∉ w.vars) {u u' : Fin 8 → B} (h : ∀ k : Fin 8, k ≤ 3 → u k = u' k) :
    aeval u w = aeval u' w := by
  refine (hom_congr_vars (by ext; simp) (fun i hi _ ↦ ?_) rfl :
    (aeval u).toRingHom w = (aeval u').toRingHom w)
  have : i ≤ 3 := by by_contra hc; exact hw i (lt_of_not_ge hc) hi
  simp [h i this]

/-- **The lower values on `G`.** For `x = a₂ + εc`: `γ(x)` is a unit, and
`φ(x) = −δ(x)/γ(x) = φ(a₂) + ε·(κ c/γ(a₂))·γ(x)⁻¹` with `κ = n₀d₁ − n₁d₀`. -/
theorem t631_y_expand {d0 d1 n0 n1 a2 φ2 : K} (hγ : d0 + d1 * a2 ≠ 0)
    (hφ : φ2 * (d0 + d1 * a2) = -(n0 + n1 * a2)) (c : K) :
    (PC d0 + PC d1 * (PC a2 + PX * PC c)) * (PC d0 + PC d1 * (PC a2 + PX * PC c))⁻¹ = 1 ∧
    -(PC n0 + PC n1 * (PC a2 + PX * PC c)) * (PC d0 + PC d1 * (PC a2 + PX * PC c))⁻¹ =
      PC φ2 + PX * (PC ((n0 * d1 - n1 * d0) * c / (d0 + d1 * a2)) *
        (PC d0 + PC d1 * (PC a2 + PX * PC c))⁻¹) := by
  set g := PC d0 + PC d1 * (PC a2 + PX * PC c) with hg
  have hcc : PCC g = d0 + d1 * a2 := by simp [hg]
  have hinv : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel g (by rw [hcc]; exact hγ)
  refine ⟨hinv, ?_⟩
  have s0 : (PC (n0 + n1 * a2 + φ2 * (d0 + d1 * a2)) : PowerSeries K) = 0 := by
    rw [show n0 + n1 * a2 + φ2 * (d0 + d1 * a2) = 0 by linear_combination hφ, map_zero]
  have s1 : (PC (n1 * c + (n0 * d1 - n1 * d0) * c / (d0 + d1 * a2) + φ2 * d1 * c) :
      PowerSeries K) = 0 := by
    rw [show n1 * c + (n0 * d1 - n1 * d0) * c / (d0 + d1 * a2) + φ2 * d1 * c = 0 by
      field_simp
      linear_combination (d1 * c) * hφ, map_zero]
  simp only [map_add, map_mul] at s0 s1
  linear_combination (-g⁻¹) * s0 - (PX * g⁻¹) * s1 + PC φ2 * hinv

/-- The data family `G` over `K⟦ε⟧`: `x = a₀`, `x_i = a₁`, `x_ij = a₂ + ε ξ_ij`. -/
def t631z (a0 a1 a2 : K) (ξ : Fin 11 → K) : Fin 11 → PowerSeries K :=
  fun k ↦ if k = 0 then PC a0 else if (k : ℕ) ≤ 4 then PC a1 else PC a2 + PX * PC (ξ k)

/-- The gradient of `w` along the level-one slots at a point. -/
def t631ω (w : MvPolynomial (Fin 8) K) (q : Fin 8 → K) : Fin 3 → K :=
  ![eval q (pderiv 1 w), eval q (pderiv 2 w), eval q (pderiv 3 w)]

theorem t631_quad_shift {s : Fin 8} (hs : s ∈ ({4, 5, 6} : Finset (Fin 8))) (q : Fin 8 → K)
    (hq : q 4 = q 5 ∧ q 5 = q 6) (U : Fin 8 → PowerSeries K) :
    aeval (fun k ↦ PC (q k) + PX * U k) (slotQuad (K := K) s) = PX ^ 2 * aeval U (slotQuad (K := K) s) := by
  obtain ⟨h1, h2⟩ := hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl <;> simp [slotQuad, h1, h2] <;> ring

/-- **The power-series core of the tower step.** -/
theorem t631_core [Infinite K] {R w : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hG : GenericAgree (evalP R)) {s : Fin 8} (hs : s ∈ ({4, 5, 6} : Finset (Fin 8)))
    (hw : ∀ v : Fin 8, 3 < v → v ∉ w.vars) {d0 d1 n0 n1 : K}
    (hW : (C d0 + C d1 * X s) * R -
      pderiv 7 R * ((C d0 + C d1 * X s) * X 7 + (C n0 + C n1 * X s)) = slotQuad s * w)
    {a0 a1 a2 φ2 : K} (hγ : d0 + d1 * a2 ≠ 0) (hφ : φ2 * (d0 + d1 * a2) = -(n0 + n1 * a2))
    {lamLo lamUp : Fin 8 → K}
    (hlo0 : eval (O2MainConditional.loPt a0 a1 a2 0) (pderiv 7 R) = 0)
    (hlo1 : ∀ k, eval (O2MainConditional.loPt a0 a1 a2 0) (pderiv k (pderiv 7 R)) = lamLo k)
    (hup0 : eval (O2MainConditional.loPt a1 a2 φ2 0) (pderiv 7 R) = 0)
    (hup1 : ∀ k, eval (O2MainConditional.loPt a1 a2 φ2 0) (pderiv k (pderiv 7 R)) = lamUp k)
    (hwlo : eval (O2MainConditional.loPt a0 a1 a2 0) w = 0) (hwup : eval (O2MainConditional.loPt a1 a2 φ2 0) w = 0)
    {ξ : Fin 11 → K}
    (hξ : ∀ ℓ : Fin 4, lamLo 4 * ξ (loIdx ℓ 4) + lamLo 5 * ξ (loIdx ℓ 5) + lamLo 6 * ξ (loIdx ℓ 6) ≠ 0)
    (i j : Fin 4) :
    ((n0 * d1 - n1 * d0) / (d0 + d1 * a2) ^ 2) ^ 2 *
      eval ξ (t631P s i * t631Om (t631ω w (O2MainConditional.loPt a1 a2 φ2 0)) i *
        t631D lamUp ((n0 * d1 - n1 * d0) / (d0 + d1 * a2) ^ 2) s j) =
    ((n0 * d1 - n1 * d0) / (d0 + d1 * a2) ^ 2) ^ 2 *
      eval ξ (t631P s j * t631Om (t631ω w (O2MainConditional.loPt a1 a2 φ2 0)) j *
        t631D lamUp ((n0 * d1 - n1 * d0) / (d0 + d1 * a2) ^ 2) s i) := by
  set κ := n0 * d1 - n1 * d0 with hκ
  set μ := κ / (d0 + d1 * a2) ^ 2 with hμ
  set z := t631z a0 a1 a2 ξ with hz
  set g : K → PowerSeries K := fun c ↦ PC d0 + PC d1 * (PC a2 + PX * PC c) with hg
  set y : Fin 4 → PowerSeries K := fun ℓ ↦
    -(PC n0 + PC n1 * (PC a2 + PX * PC (ξ (loIdx ℓ (t631s7 s))))) * (g (ξ (loIdx ℓ (t631s7 s))))⁻¹
    with hy
  set uY : Fin 4 → PowerSeries K := fun ℓ ↦
    PC (κ * ξ (loIdx ℓ (t631s7 s)) / (d0 + d1 * a2)) * (g (ξ (loIdx ℓ (t631s7 s))))⁻¹ with huY
  have hyexp : ∀ ℓ, y ℓ = PC φ2 + PX * uY ℓ := fun ℓ ↦ (t631_y_expand hγ hφ _).2
  have hginv : ∀ c, g c * (g c)⁻¹ = 1 := fun c ↦ (t631_y_expand hγ hφ c).1
  have hze : ∀ ℓ, z (loIdx ℓ (t631s7 s)) = PC a2 + PX * PC (ξ (loIdx ℓ (t631s7 s))) := by
    intro ℓ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> fin_cases ℓ <;> simp [hz, t631z, loIdx, t631s7]
  have hWv : ∀ v : Fin 8 → PowerSeries K, v 7 = 0 →
      (PC d0 + PC d1 * v s) * aeval v R - aeval v (pderiv 7 R) * (PC n0 + PC n1 * v s) =
        aeval v (slotQuad (K := K) s) * aeval v w := by
    intro v hv
    have := congrArg (aeval v) hW
    simpa [hv, PowerSeries.algebraMap_eq] using this
  -- lower cubes
  set uLo : Fin 4 → Fin 8 → PowerSeries K := fun ℓ ↦
    ![0, 0, 0, 0, PC (ξ (loIdx ℓ 4)), PC (ξ (loIdx ℓ 5)), PC (ξ (loIdx ℓ 6)), 0] with huLo
  have hloPt : ∀ ℓ, loPtR z ℓ 0 = fun k ↦ PC (O2MainConditional.loPt a0 a1 a2 0 k) + PX * uLo ℓ k := by
    intro ℓ; funext k
    fin_cases ℓ <;> fin_cases k <;> simp [loPtR, loIdx, hz, t631z, huLo, O2MainConditional.loPt]
  have hloUpd : ∀ ℓ (t : PowerSeries K), loPtR z ℓ t = update (loPtR z ℓ 0) 7 t := by
    intro ℓ t; funext k; fin_cases k <;> simp [loPtR, update]
  have hloA : ∀ ℓ, loAR R z ℓ = aeval (loPtR z ℓ 0) (pderiv 7 R) := by
    intro ℓ
    have h := t631_slope hR (loPtR z ℓ 0)
    rw [← hloUpd, ← hloUpd] at h
    rw [loAR, loBR, h]
  have hA : ∀ ℓ, loAR R z ℓ ≠ 0 := by
    intro ℓ
    obtain ⟨g1, hg1⟩ := aeval_ps_first (pderiv 7 R) (O2MainConditional.loPt a0 a1 a2 0) (uLo ℓ)
    rw [hloA, hloPt, hg1, hlo0, map_zero, zero_add]
    have hc : (∑ k, eval (O2MainConditional.loPt a0 a1 a2 0) (pderiv k (pderiv 7 R)) * PCC (uLo ℓ k)) =
        lamLo 4 * ξ (loIdx ℓ 4) + lamLo 5 * ξ (loIdx ℓ 5) + lamLo 6 * ξ (loIdx ℓ 6) := by
      simp [Fin.sum_univ_eight, hlo1, huLo]
    rw [hc]
    refine mul_ne_zero PowerSeries.X_ne_zero fun h0 ↦ hξ ℓ ?_
    have := congrArg PCC h0
    simpa using this
  have hyroot : ∀ ℓ, loBR R z ℓ = -(y ℓ * loAR R z ℓ) := by
    intro ℓ
    have h := hWv (loPtR z ℓ 0) (by simp [loPtR])
    have hs' : loPtR z ℓ 0 s = z (loIdx ℓ (t631s7 s)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> fin_cases ℓ <;> simp [loPtR, loIdx, t631s7]
    have hw0 : aeval (loPtR z ℓ 0) w = 0 := by
      rw [t631_aeval_congr_w hw (u' := fun k ↦ PC (O2MainConditional.loPt a0 a1 a2 0 k)), t631_aeval_const, hwlo,
        map_zero]
      intro k hk
      rw [hloPt]
      have hu : uLo ℓ k = 0 := by
        fin_cases k <;> first | rfl | (exfalso; revert hk; decide)
      simp [hu]
    rw [hw0, mul_zero, hs', hze, ← hloA] at h
    rw [loBR]
    simp only [hy]
    linear_combination (g (ξ (loIdx ℓ (t631s7 s))))⁻¹ * h -
      aeval (loPtR z ℓ 0) R * hginv (ξ (loIdx ℓ (t631s7 s)))
  -- upper cubes
  have hupA : ∀ m, aeval (upPtY z y m 1) R - aeval (upPtY z y m 0) R =
      aeval (upPtY z y m 0) (pderiv 7 R) := by
    intro m
    have h := t631_slope hR (upPtY z y m 0)
    rwa [upPtY_update, upPtY_update] at h
  have hcross := family_cross_dom hR hG hyroot hA i j
  rw [hupA, hupA] at hcross
  set U : Fin 4 → Fin 8 → PowerSeries K := fun m ↦
    ![0, PC (ξ (upIdx m 1)), PC (ξ (upIdx m 2)), PC (ξ (upIdx m 3)), uY (upperLow m 0),
      uY (upperLow m 1), uY (upperLow m 2), 0] with hU
  set q := O2MainConditional.loPt a1 a2 φ2 0 with hq
  have hupPt : ∀ m, upPtY z y m 0 = fun k ↦ PC (q k) + PX * U m k := by
    intro m; funext k
    fin_cases k <;> fin_cases m <;>
      simp [upPtY, hz, t631z, upIdx, hq, O2MainConditional.loPt, hU, hyexp]
  have hYs : ∀ m, upPtY z y m 0 s = upPtY z y 0 0 s := by
    intro m
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> fin_cases m <;> simp [upPtY, upperLow, hy, loIdx, t631s7]
  have hWm : ∀ m, (PC d0 + PC d1 * upPtY z y 0 0 s) * aeval (upPtY z y m 0) R -
      aeval (upPtY z y m 0) (pderiv 7 R) * (PC n0 + PC n1 * upPtY z y 0 0 s) =
        aeval (upPtY z y m 0) (slotQuad (K := K) s) * aeval (upPtY z y m 0) w := by
    intro m
    rw [← hYs m]
    exact hWv _ (by simp [upPtY])
  have key : aeval (upPtY z y i 0) (slotQuad (K := K) s) * aeval (upPtY z y i 0) w *
      aeval (upPtY z y j 0) (pderiv 7 R) - aeval (upPtY z y j 0) (slotQuad (K := K) s) *
      aeval (upPtY z y j 0) w * aeval (upPtY z y i 0) (pderiv 7 R) = 0 := by
    linear_combination (-(aeval (upPtY z y j 0) (pderiv 7 R))) * hWm i +
      aeval (upPtY z y i 0) (pderiv 7 R) * hWm j + (PC d0 + PC d1 * upPtY z y 0 0 s) * hcross
  have hq3 : q 4 = q 5 ∧ q 5 = q 6 := by simp [hq, O2MainConditional.loPt]
  obtain ⟨gAi, hgAi⟩ := aeval_ps_first (pderiv 7 R) q (U i)
  obtain ⟨gAj, hgAj⟩ := aeval_ps_first (pderiv 7 R) q (U j)
  obtain ⟨gwi, hgwi⟩ := aeval_ps_first w q (U i)
  obtain ⟨gwj, hgwj⟩ := aeval_ps_first w q (U j)
  rw [hupPt i, hupPt j, t631_quad_shift hs q hq3, t631_quad_shift hs q hq3, hgAi, hgAj, hgwi,
    hgwj, hup0, hwup, map_zero, zero_add, zero_add] at key
  set αi := ∑ k, eval q (pderiv k (pderiv 7 R)) * PCC (U i k)
  set αj := ∑ k, eval q (pderiv k (pderiv 7 R)) * PCC (U j k)
  set ωi := ∑ k, eval q (pderiv k w) * PCC (U i k)
  set ωj := ∑ k, eval q (pderiv k w) * PCC (U j k)
  have key2 : PX ^ 4 * (aeval (U i) (slotQuad (K := K) s) * (PC ωi + PX * gwi) * (PC αj + PX * gAj) -
      aeval (U j) (slotQuad (K := K) s) * (PC ωj + PX * gwj) * (PC αi + PX * gAi)) = 0 := by
    linear_combination key
  have key3 := congrArg PCC ((mul_eq_zero.mp key2).resolve_left
    (pow_ne_zero 4 PowerSeries.X_ne_zero))
  simp only [map_sub, map_mul, map_add, PowerSeries.coeff_zero_C, PowerSeries.coeff_zero_X,
    zero_mul, add_zero, map_zero, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
    t631_cc_aeval] at key3
  have hccuY : ∀ ℓ, PCC (uY ℓ) = μ * ξ (loIdx ℓ (t631s7 s)) := by
    intro ℓ
    simp only [huY, hg, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_inv,
      map_add, PowerSeries.constantCoeff_X, zero_mul, add_zero, hμ]
    field_simp
  have hcc : ∀ m k, PCC (U m k) = (![0, ξ (upIdx m 1), ξ (upIdx m 2), ξ (upIdx m 3),
      μ * ξ (t631y s m 0), μ * ξ (t631y s m 1), μ * ξ (t631y s m 2), 0] : Fin 8 → K) k := by
    intro m k
    fin_cases k <;> simp [hU, hccuY, t631y]
  have hπ : ∀ m, eval (fun k ↦ PCC (U m k)) (slotQuad (K := K) s) =
      μ ^ 2 * eval ξ (t631P s m) := by
    intro m
    simp only [hcc]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> simp [slotQuad, t631P, t631vY] <;> ring
  have hw4 : pderiv 4 w = 0 := pderiv_eq_zero_of_notMem_vars (hw 4 (by decide))
  have hw5 : pderiv 5 w = 0 := pderiv_eq_zero_of_notMem_vars (hw 5 (by decide))
  have hw6 : pderiv 6 w = 0 := pderiv_eq_zero_of_notMem_vars (hw 6 (by decide))
  have hωe : ∀ m, ∑ k, eval q (pderiv k w) * PCC (U m k) = eval ξ (t631Om (t631ω w q) m) := by
    intro m
    simp [Fin.sum_univ_eight, hcc, hw4, hw5, hw6, t631Om, t631ω] <;> ring
  have hαe : ∀ m, ∑ k, eval q (pderiv k (pderiv 7 R)) * PCC (U m k) =
      eval ξ (t631D lamUp μ s m) := by
    intro m
    simp [Fin.sum_univ_eight, hcc, hup1, t631D] <;> ring
  have e1 : ωi = eval ξ (t631Om (t631ω w q) i) := hωe i
  have e2 : ωj = eval ξ (t631Om (t631ω w q) j) := hωe j
  have e3 : αi = eval ξ (t631D lamUp μ s i) := hαe i
  have e4 : αj = eval ξ (t631D lamUp μ s j) := hαe j
  rw [hπ, hπ, e1, e2, e3, e4] at key3
  simp only [map_mul]
  linear_combination key3

end

end IntegrableSystems.CubeType.O2ConjS1
