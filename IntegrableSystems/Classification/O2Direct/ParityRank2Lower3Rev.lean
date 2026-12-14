module

public import IntegrableSystems.Classification.O2Direct.ParityRank2Mob
public import IntegrableSystems.Classification.O2Direct.ParityRank2Pivot2
public import IntegrableSystems.Classification.O2Direct.ParityRank2Sep

/-!
# O2-PAR2 Case 0 Base (`r₁ = 3`): Reversal Invariance & Alternating Normal Forms

Purely algebraic foundation (ZERO Singular, ZERO ODEs, ZERO `log`/`exp`) for Case 0
(`d.IsLowerRank3`) of `O2-PAR2`:

1. `isLowerRank3_revData`: for any irreducible, full-support, multi-affine GA parity-rank-2 rule,
   `d.IsLowerRank3 → d.revData.IsLowerRank3`.
2. `exists_quad_of_isLowerRank3`: if `d.IsLowerRank3` over `CharZero K`, then there exist a
   nonzero quadratic polynomial `q : Polynomial K` (`q.natDegree ≤ 2`) and a nonzero polynomial
   `S ∈ K[X₀]` such that the even Wronskians satisfy
   `W₄ = S * q(X₅) * q(X₆)`, `W₅ = -S * q(X₄) * q(X₆)`, `W₆ = S * q(X₄) * q(X₅)`,
   and `pderivFrac 4 (pderivFrac 5 (toRat d.delta0 / (q(X₄) q(X₅) q(X₆)))) = 0`.
3. `altNormalForm_of_quad_one` & `altNormalForm_of_quad_X`:
   - When `q = 1`: after a `GL₂` pencil change, `(A, B)` has form `(A1)` (`Φ = γ₀(X₀) + λ (X₄ - X₅ + X₆)`)
     or `(A2)` (`Φ = γ₀(X₀) * (X₄ - X₅ + X₆ + c₁)`).
   - When `q = X`: after a `GL₂` pencil change, `(A, B)` has form `(A3)`
     (`A = (a₀ X₀ + b₀) X₄ X₆`, `B = (c₀ X₀ + d₀) X₅`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial Matrix
open ParityPencil ParityPencilData CornerReversal

noncomputable section

variable {K : Type*} [Field K]

/-! ## 1. Chain rule for derivations on `RatF (Fin 11) K` and `isLowerRank3_revData` -/

/-- Directional derivation along the 7 even coordinates `evenCoord7` on `RatF (Fin 11) K`. -/
def evenDeriv (v : Fin 7 → RatF (Fin 11) K) (f : RatF (Fin 11) K) : RatF (Fin 11) K :=
  ∑ j : Fin 7, v j * pderivFrac (evenCoord7 j) f

theorem evenDeriv_add (v : Fin 7 → RatF (Fin 11) K) (f g : RatF (Fin 11) K) :
    evenDeriv v (f + g) = evenDeriv v f + evenDeriv v g := by
  simp only [evenDeriv, pderivFrac_add, mul_add, Finset.sum_add_distrib]

theorem evenDeriv_sub (v : Fin 7 → RatF (Fin 11) K) (f g : RatF (Fin 11) K) :
    evenDeriv v (f - g) = evenDeriv v f - evenDeriv v g := by
  simp only [evenDeriv, pderivFrac_sub, mul_sub, Finset.sum_sub_distrib]

theorem evenDeriv_mul (v : Fin 7 → RatF (Fin 11) K) (f g : RatF (Fin 11) K) :
    evenDeriv v (f * g) = evenDeriv v f * g + f * evenDeriv v g := by
  simp only [evenDeriv, pderivFrac_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> (refine Finset.sum_congr rfl fun j _ ↦ by ring)

theorem evenDeriv_div (v : Fin 7 → RatF (Fin 11) K) (f g : RatF (Fin 11) K) :
    evenDeriv v (f / g) = (evenDeriv v f * g - f * evenDeriv v g) / g ^ 2 := by
  simp only [evenDeriv, pderivFrac_div]
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem evenDeriv_C (v : Fin 7 → RatF (Fin 11) K) (c : K) :
    evenDeriv v (algebraMap K (RatF (Fin 11) K) c) = 0 := by
  simp [evenDeriv, pderivFrac_C]

theorem evenDeriv_toRat_X (v : Fin 7 → RatF (Fin 11) K) (i : Fin 11) :
    evenDeriv v (toRat (X i : MvPolynomial (Fin 11) K)) =
      ∑ j : Fin 7, if evenCoord7 j = i then v j else 0 := by
  simp only [evenDeriv, pderivFrac_toRat, pderiv_X]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : evenCoord7 j = i
  · subst h; simp
  · rw [Pi.single_eq_of_ne (Ne.symm h), toRat_zero, mul_zero, ite_eq_right h]

/-- Chain rule for `evenDeriv v (aeval g Q)` for any polynomial `Q : MvPolynomial σ K`. -/
theorem evenDeriv_aeval {σ : Type*} [Fintype σ] [DecidableEq σ]
    (v : Fin 7 → RatF (Fin 11) K) (g : σ → RatF (Fin 11) K) (Q : MvPolynomial σ K) :
    evenDeriv v (aeval g Q) = ∑ s : σ, aeval g (pderiv s Q) * evenDeriv v (g s) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [evenDeriv_C]
  | add p q hp hq =>
    simp only [map_add, evenDeriv_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i ih =>
    simp only [map_mul, aeval_X, evenDeriv_mul, ih, Derivation.leibniz, smul_eq_mul, pderiv_X,
      Pi.single_apply, map_add, Finset.sum_mul]
    have hsum : ∑ s : σ, (aeval g p * aeval g (if i = s then (1 : MvPolynomial σ K) else 0) +
          g i * aeval g (pderiv s p)) * evenDeriv v (g s) =
        (∑ s : σ, aeval g (pderiv s p) * evenDeriv v (g s) * g i) +
        aeval g p * evenDeriv v (g i) := by
      simp only [add_mul, Finset.sum_add_distrib]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun s _ ↦ by ring
      · rw [Finset.sum_eq_single i]
        · simp
        · intro s _ hsi; simp [Ne.symm hsi]
        · intro h; exact absurd (mem_univ i) h
    rw [← hsum]

/-- Chain rule for `evenDeriv v` composed with a field embedding `emb : RatF (Fin 11) K →+* RatF (Fin 11) K`
induced by `g : Fin 11 → RatF (Fin 11) K`. -/
theorem evenDeriv_lift (v : Fin 7 → RatF (Fin 11) K)
    {emb : RatF (Fin 11) K →+* RatF (Fin 11) K} {g : Fin 11 → RatF (Fin 11) K}
    (hemb : ∀ q : MvPolynomial (Fin 11) K, emb (toRat q) = aeval g q) (f : RatF (Fin 11) K) :
    evenDeriv v (emb f) = ∑ i : Fin 11, emb (pderivFrac i f) * evenDeriv v (g i) := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 11) K) f
  have hq0 : (q : MvPolynomial (Fin 11) K) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
  have hq_rat : toRat (q : MvPolynomial (Fin 11) K) ≠ 0 := toRat_ne_zero_iff.mpr hq0
  have hemb_q : emb (toRat (q : MvPolynomial (Fin 11) K)) ≠ 0 :=
    (map_ne_zero emb).mpr hq_rat
  change evenDeriv v (emb (toRat p / toRat (q : MvPolynomial (Fin 11) K))) =
    ∑ i : Fin 11, emb (pderivFrac i (toRat p / toRat (q : MvPolynomial (Fin 11) K))) * evenDeriv v (g i)
  rw [map_div₀, hemb p, hemb q, evenDeriv_div, evenDeriv_aeval, evenDeriv_aeval]
  simp only [pderivFrac_div, pderivFrac_toRat, map_div₀, map_sub, map_mul, map_pow, hemb]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hden : aeval g (q : MvPolynomial (Fin 11) K) ≠ 0 := by rwa [← hemb q]
  field_simp [hden]

/-- Helper: if a `4 × 7` matrix over a field `F` has `rank ≤ 3` after mapping by an injective ring
hom `emb : F →+* E`, then its 4 rows are already linearly dependent over `F`. -/
private theorem exists_row_dep_of_ker_dim_ge_four {F E : Type*} [Field F] [Field E]
    (emb : F →+* E) (M : Matrix (Fin 4) (Fin 7) F)
    (hker : 4 ≤ Module.finrank E (LinearMap.ker (Matrix.mulVecLin (M.map emb)))) :
    ∃ lam : Fin 4 → F, (∃ ℓ, lam ℓ ≠ 0) ∧ ∀ j : Fin 7, ∑ ℓ : Fin 4, lam ℓ * M ℓ j = 0 := by
  by_contra hnone
  push Not at hnone
  have hsurj : Function.Surjective (Matrix.mulVecLin M) := by
    have hkerT : LinearMap.ker (Matrix.mulVecLin Mᵀ) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
      by_contra hne
      have hex : ∃ ℓ, c ℓ ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨j, hj⟩ := hnone c hex
      exact hj (by have := congrFun hc j; simpa [Matrix.mulVec, dotProduct, mul_comm] using this)
    -- `M.rank = Mᵀ.rank = 4`, so `finrank (range (mulVecLin M)) = 4 = finrank (Fin 4 → F)`!
    have hrT : Mᵀ.rank = 4 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Mᵀ)
      rw [hkerT, finrank_bot, add_zero, Module.finrank_fin_fun] at h1
      exact h1
    have hrM : Module.finrank F (LinearMap.range (Matrix.mulVecLin M)) = 4 := by
      change M.rank = 4
      rw [← Matrix.rank_transpose, hrT]
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq (by rw [hrM, Module.finrank_fin_fun])
  -- Pick preimages of the 4 standard basis vectors `e_i` of `Fin 4 → F` to form `R : Matrix (Fin 7) (Fin 4) F`!
  choose col hcol using fun i : Fin 4 ↦ hsurj (Pi.single i 1)
  let R : Matrix (Fin 7) (Fin 4) F := Matrix.of fun j i ↦ col i j
  have hMR : M * R = 1 := by
    ext r i
    have h1 := congrFun (hcol i) r
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, R, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
  have hMR_E : M.map emb * R.map emb = 1 := by
    rw [← Matrix.map_mul, hMR, Matrix.map_one emb (map_zero emb) (map_one emb)]
  -- Therefore `mulVecLin (M.map emb) : E^7 → E^4` is SURJECTIVE (`finrank range = 4`), so `finrank ker = 3`!
  have hsurjE : Function.Surjective (Matrix.mulVecLin (M.map emb)) := fun y ↦
    ⟨(R.map emb).mulVec y, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hMR_E, Matrix.one_mulVec]⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (M.map emb))
  rw [LinearMap.range_eq_top.mpr hsurjE, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hdim
  omega

set_option maxHeartbeats 800000 in
/-- **Reversal invariance of `IsLowerRank3`**: for every irreducible, full-support, multi-affine
GA parity-rank-2 rule `P`, `d.IsLowerRank3 → d.revData.IsLowerRank3`! -/
theorem isLowerRank3_revData [Infinite K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    (hr3 : d.IsLowerRank3) : d.revData.IsLowerRank3 := by
  -- Step 1: Lift `aeval (revCoord P)` to a field embedding `embRev : RatF (Fin 11) K →+* RatF (Fin 11) K`.
  have hinj := aeval_revCoord_injective hirr hMA hvars hGA
  obtain ⟨embRev, hemb_toRat⟩ : ∃ embRev : RatF (Fin 11) K →+* RatF (Fin 11) K,
      ∀ q : MvPolynomial (Fin 11) K, embRev (toRat q) = aeval (revCoord P) q :=
    ⟨IsFractionRing.lift hinj, fun q ↦ IsFractionRing.lift_algebraMap hinj q⟩
  -- Step 2: Check `embRev (d.revData.lowerPhi ℓ) = d.phiCube ⟨7 - ℓ.val, _⟩` for all `ℓ : Fin 4`!
  have hemb_phi : ∀ ℓ : Fin 4,
      embRev (d.revData.lowerPhi ℓ) = d.phiCube ⟨7 - ℓ.val, by omega⟩ := by
    intro ℓ
    rw [d.phiCube_eq_psiCube hirr hMA hvars hGA ⟨7 - ℓ.val, by omega⟩]
    have hlower : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ oddSlots →
        embRev (aeval (cubeRestrict (revPoly P) ⟨ℓ.val, by omega⟩) (revPoly Q)) =
          aeval (cubeRestrict P ⟨7 - ℓ.val, by omega⟩) Q := by
      intro Q hQv
      have h7n : (7 : Fin 8) ∉ (revPoly Q).vars := fun h ↦ by
        have h0 := mem_vars_revPoly.mp h
        exact absurd (hQv h0) (by decide)
      have hren : aeval (cubeRestrict (revPoly P) ⟨ℓ.val, by omega⟩) (revPoly Q) =
          toRat (rename (faceMap ℓ) (revPoly Q)) := by
        rw [toRat_rename]
        exact aeval_congr_vars fun s hs ↦ cubeRestrict_lower_ne_seven (revPoly P) ℓ (fun h ↦ h7n (h ▸ hs))
      rw [hren, hemb_toRat, aeval_rename, revPoly, aeval_rename]
      refine aeval_congr_vars fun s hs ↦ ?_
      have hso : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 7 := by
        have : s ∈ ({1, 2, 3, 7} : Finset (Fin 8)) := hQv hs; simp at this; tauto
      rcases hso with rfl | rfl | rfl | rfl <;> fin_cases ℓ <;> rfl
    simp only [ParityPencilData.lowerPhi, ParityPencilData.phiCube, ParityPencilData.psiCube,
      ParityPencilData.revData, map_div₀]
    rw [hlower d.D d.hD_vars, hlower d.C_p d.hC_vars]
  -- Step 3: Every `v ∈ ker (mulVecLin d.lowerJac)` kills `solCoord P (11 + ℓ)` for all `ℓ`,
  -- hence kills `d.phiCube (4 + u)` for all `u`, hence `w(v) ∈ ker (mulVecLin (d.revData.lowerJac.map embRev))`!
  have hkill_y : ∀ v : Fin 7 → RatF (Fin 11) K,
      d.lowerJac.mulVec v = 0 → ∀ ℓ : Fin 4, evenDeriv v (solCoord P ⟨11 + ℓ.val, by omega⟩) = 0 := by
    intro v hv ℓ
    have hDv_phi : evenDeriv v (d.lowerPhi ℓ) = 0 := by
      have h := congrFun hv ℓ
      simpa only [evenDeriv, Matrix.mulVec, dotProduct, ParityPencilData.lowerJac, Pi.zero_apply, mul_comm] using h
    rw [ParityPencilData.lowerPhi, d.phiCube_eq_psiCube hirr hMA hvars hGA ⟨ℓ.val, by omega⟩,
      ParityPencilData.psiCube, evenDeriv_div, evenDeriv_aeval, evenDeriv_aeval] at hDv_phi
    have hC_ne := d.aeval_C_cubeRestrict_ne_zero hirr hMA hvars hGA ⟨ℓ.val, by omega⟩
    have hnum : (∑ s : Fin 8, aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv s d.D) *
          evenDeriv v (cubeRestrict P ⟨ℓ.val, by omega⟩ s)) *
          aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) d.C_p -
        aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) d.D *
          (∑ s : Fin 8, aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv s d.C_p) *
          evenDeriv v (cubeRestrict P ⟨ℓ.val, by omega⟩ s)) = 0 :=
      (div_eq_zero_iff.mp hDv_phi).resolve_right (pow_ne_zero 2 hC_ne)
    -- For `s ∈ {1, 2, 3}`, `cubeRestrict P ⟨ℓ, _⟩ s = toRat (X (faceMap ℓ s))` with `faceMap ℓ s ∈ {1, 2, 3, 4}`,
    -- so `evenDeriv v` vanishes on `{1, 2, 3}`! And for `s ∈ evenSlots`, `pderiv s d.C_p = pderiv s d.D = 0`!
    have hkill_odd3 : ∀ s : Fin 8, s ≠ 7 → s ∈ oddSlots →
        evenDeriv v (cubeRestrict P ⟨ℓ.val, by omega⟩ s) = 0 := by
      intro s hs7 hso
      rw [cubeRestrict_lower_ne_seven P ℓ hs7, evenDeriv_toRat_X]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : evenCoord7 j ≠ faceMap ℓ s := by
        have hso' : s = 1 ∨ s = 2 ∨ s = 3 := by
          have : s ∈ ({1, 2, 3, 7} : Finset (Fin 8)) := hso; simp [hs7] at this; tauto
        rcases hso' with rfl | rfl | rfl <;> fin_cases ℓ <;> fin_cases j <;> decide
      simp [hne]
    have hsumD : ∑ s : Fin 8, aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv s d.D) *
        evenDeriv v (cubeRestrict P ⟨ℓ.val, by omega⟩ s) =
        aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv 7 d.D) *
          evenDeriv v (solCoord P ⟨11 + ℓ.val, by omega⟩) := by
      rw [Finset.sum_eq_single 7]
      · congr 2; fin_cases ℓ <;> rfl
      · intro s _ hs7
        by_cases hso : s ∈ oddSlots
        · rw [hkill_odd3 s hs7 hso, mul_zero]
        · rw [pderiv_eq_zero_of_notMem_vars (fun h ↦ hso (d.hD_vars h)), map_zero, zero_mul]
      · intro h; exact absurd (mem_univ 7) h
    have hsumC : ∑ s : Fin 8, aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv s d.C_p) *
        evenDeriv v (cubeRestrict P ⟨ℓ.val, by omega⟩ s) =
        aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv 7 d.C_p) *
          evenDeriv v (solCoord P ⟨11 + ℓ.val, by omega⟩) := by
      rw [Finset.sum_eq_single 7]
      · congr 2; fin_cases ℓ <;> rfl
      · intro s _ hs7
        by_cases hso : s ∈ oddSlots
        · rw [hkill_odd3 s hs7 hso, mul_zero]
        · rw [pderiv_eq_zero_of_notMem_vars (fun h ↦ hso (d.hC_vars h)), map_zero, zero_mul]
      · intro h; exact absurd (mem_univ 7) h
    rw [hsumD, hsumC] at hnum
    have hfac : aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (d.C_p * pderiv 7 d.D - d.D * pderiv 7 d.C_p) *
        evenDeriv v (solCoord P ⟨11 + ℓ.val, by omega⟩) = 0 := by
      simp only [map_sub, map_mul]; linear_combination hnum
    have hW7_ne : aeval (cubeRestrict P ⟨ℓ.val, by omega⟩)
        (d.C_p * pderiv 7 d.D - d.D * pderiv 7 d.C_p) ≠ 0 := by
      refine ParityPencilData.aeval_cubeRestrict_ne_zero_of_notMem_seven hirr hMA hvars hGA _
        (d.wronskian_odd_ne_zero hirr hvars (by decide)) ?_
      have hW_eq : d.C_p * pderiv 7 d.D - d.D * pderiv 7 d.C_p =
          evalVarZero 7 d.C_p * pderiv 7 d.D - evalVarZero 7 d.D * pderiv 7 d.C_p := by
        have hC := eq_pderiv_mul_X_add_of_deg_le_one (d.hC_MA 7)
        have hD := eq_pderiv_mul_X_add_of_deg_le_one (d.hD_MA 7)
        calc d.C_p * pderiv 7 d.D - d.D * pderiv 7 d.C_p
            = (pderiv 7 d.C_p * X 7 + evalVarZero 7 d.C_p) * pderiv 7 d.D -
              (pderiv 7 d.D * X 7 + evalVarZero 7 d.D) * pderiv 7 d.C_p := by rw [← hC, ← hD]
          _ = evalVarZero 7 d.C_p * pderiv 7 d.D - evalVarZero 7 d.D * pderiv 7 d.C_p := by ring
      rw [hW_eq]
      intro h7
      rcases mem_union.mp (vars_sub_subset _ h7) with h | h
      · rcases mem_union.mp (vars_mul _ _ h) with h1 | h1
        · exact notMem_vars_evalVarZero 7 d.C_p h1
        · exact notMem_vars_pderiv_of_deg_le_one (d.hD_MA 7) h1
      · rcases mem_union.mp (vars_mul _ _ h) with h1 | h1
        · exact notMem_vars_evalVarZero 7 d.D h1
        · exact notMem_vars_pderiv_of_deg_le_one (d.hC_MA 7) h1
    exact (mul_eq_zero.mp hfac).resolve_left hW7_ne
  -- Step 4: Therefore `evenDeriv v (d.phiCube (4 + u)) = 0` for all `u : Fin 4`!
  have hkill_up : ∀ v : Fin 7 → RatF (Fin 11) K,
      d.lowerJac.mulVec v = 0 → ∀ u : Fin 4, evenDeriv v (d.phiCube ⟨4 + u.val, by omega⟩) = 0 := by
    intro v hv u
    rw [ParityPencilData.phiCube, evenDeriv_div, evenDeriv_aeval, evenDeriv_aeval]
    have hkill_ev : ∀ s ∈ evenSlots, evenDeriv v (cubeRestrict P ⟨4 + u.val, by omega⟩ s) = 0 := by
      intro s hs
      have hse : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
        have : s ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hs; simp at this; tauto
      rcases hse with rfl | rfl | rfl | rfl
      · have h0 : cubeRestrict P ⟨4 + u.val, by omega⟩ 0 = toRat (X ⟨1 + u.val, by omega⟩) := by
          fin_cases u <;> rfl
        rw [h0, evenDeriv_toRat_X]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : evenCoord7 j ≠ ⟨1 + u.val, by omega⟩ := by fin_cases u <;> fin_cases j <;> decide
        simp [hne]
      · fin_cases u
        · exact hkill_y v hv 0
        · exact hkill_y v hv 0
        · exact hkill_y v hv 0
        · exact hkill_y v hv 1
      · fin_cases u
        · exact hkill_y v hv 1
        · exact hkill_y v hv 1
        · exact hkill_y v hv 2
        · exact hkill_y v hv 2
      · fin_cases u
        · exact hkill_y v hv 2
        · exact hkill_y v hv 3
        · exact hkill_y v hv 3
        · exact hkill_y v hv 3
    have hsumA : ∑ s : Fin 8, aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) (pderiv s d.A) *
        evenDeriv v (cubeRestrict P ⟨4 + u.val, by omega⟩ s) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by
        by_cases hse : s ∈ evenSlots
        · rw [hkill_ev s hse, mul_zero]
        · rw [pderiv_eq_zero_of_notMem_vars (fun h ↦ hse (d.hA_vars h)), map_zero, zero_mul]
    have hsumB : ∑ s : Fin 8, aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) (pderiv s d.B) *
        evenDeriv v (cubeRestrict P ⟨4 + u.val, by omega⟩ s) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by
        by_cases hse : s ∈ evenSlots
        · rw [hkill_ev s hse, mul_zero]
        · rw [pderiv_eq_zero_of_notMem_vars (fun h ↦ hse (d.hB_vars h)), map_zero, zero_mul]
    rw [hsumA, hsumB]; ring
  -- Step 5: Linear map `w(v) = ![evenDeriv v (solCoord P 15), v 6, v 5, v 4, v 3, v 2, v 1]`
  -- maps `ker (mulVecLin d.lowerJac)` injectively into `ker (mulVecLin (d.revData.lowerJac.map embRev))`!
  let wFun : (Fin 7 → RatF (Fin 11) K) →ₗ[RatF (Fin 11) K] (Fin 7 → RatF (Fin 11) K) :=
    { toFun := fun v ↦ ![evenDeriv v (solCoord P 15), v 6, v 5, v 4, v 3, v 2, v 1]
      map_add' := fun v₁ v₂ ↦ by
        ext j; fin_cases j <;> simp [evenDeriv, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext j; fin_cases j <;> simp [evenDeriv, mul_assoc, ← Finset.mul_sum] }
  have hw_mem : ∀ v ∈ LinearMap.ker (Matrix.mulVecLin d.lowerJac),
      wFun v ∈ LinearMap.ker (Matrix.mulVecLin (d.revData.lowerJac.map embRev)) := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    ext ℓ
    have h0 : evenDeriv v (embRev (d.revData.lowerPhi ℓ)) = 0 := by
      rw [hemb_phi ℓ]
      have hidx : (⟨7 - ℓ.val, by omega⟩ : Fin 8) = ⟨4 + (3 - ℓ.val), by omega⟩ := by ext; simp; omega
      rw [hidx]
      exact hkill_up v hv ⟨3 - ℓ.val, by omega⟩
    rw [evenDeriv_lift v hemb_toRat] at h0
    -- Notice `pderivFrac i (d.revData.lowerPhi ℓ) = 0` for `i ∈ {1, 2, 3, 4}`!
    have hodd0 : ∀ i : Fin 11, i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 →
        pderivFrac i (d.revData.lowerPhi ℓ) = 0 := by
      intro i hi
      have hA7 : (7 : Fin 8) ∉ d.revData.A.vars := fun h ↦ absurd (d.revData.hA_vars h) (by decide)
      have hB7 : (7 : Fin 8) ∉ d.revData.B.vars := fun h ↦ absurd (d.revData.hB_vars h) (by decide)
      have hphi_eq : d.revData.lowerPhi ℓ =
          toRat (rename (faceMap ℓ) d.revData.A) / toRat (rename (faceMap ℓ) d.revData.B) := by
        simp only [ParityPencilData.lowerPhi, ParityPencilData.phiCube, toRat_rename]
        congr 1 <;> exact aeval_congr_vars fun s hs ↦ cubeRestrict_lower_ne_seven (revPoly P) ℓ
          (fun h ↦ (by first | exact hA7 (h ▸ hs) | exact hB7 (h ▸ hs)))
      rw [hphi_eq]
      refine pderivFrac_eq_zero_of_notMem_vars (fun h0' ↦ ?_) ?_ ?_
      · have hBne := d.revData.aeval_B_cubeRestrict_ne_zero (irreducible_revPoly hirr)
          (polyMA_revPoly hMA) (vars_revPoly_eq_univ hvars)
          ((genericAgree_revPoly_iff hirr hMA hvars).mpr hGA) ⟨ℓ.val, by omega⟩
        apply hBne
        rw [show aeval (cubeRestrict (revPoly P) ⟨ℓ.val, by omega⟩) d.revData.B =
            toRat (rename (faceMap ℓ) d.revData.B) by
          rw [toRat_rename]
          exact aeval_congr_vars fun s hs ↦ cubeRestrict_lower_ne_seven (revPoly P) ℓ (fun h ↦ hB7 (h ▸ hs)),
          h0', toRat_zero]
      · intro hm
        obtain ⟨s, hs, hfs⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        have hne : ∀ (ℓ' : Fin 4) (s' : Fin 8) (i' : Fin 11),
            s' ∈ evenSlots → (i' = 1 ∨ i' = 2 ∨ i' = 3 ∨ i' = 4) → faceMap ℓ' s' ≠ i' := by decide
        exact hne ℓ s i (d.revData.hA_vars hs) hi hfs
      · intro hm
        obtain ⟨s, hs, hfs⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        have hne : ∀ (ℓ' : Fin 4) (s' : Fin 8) (i' : Fin 11),
            s' ∈ evenSlots → (i' = 1 ∨ i' = 2 ∨ i' = 3 ∨ i' = 4) → faceMap ℓ' s' ≠ i' := by decide
        exact hne ℓ s i (d.revData.hB_vars hs) hi hfs
    have hDrev : ∀ j : Fin 7, evenDeriv v (revCoord P (evenCoord7 j)) = wFun v j := by
      intro j
      fin_cases j
      · rfl
      · change evenDeriv v (toRat (X (10 : Fin 11))) = v 6
        rw [evenDeriv_toRat_X, Fin.sum_univ_seven]; simp [evenCoord7]
      · change evenDeriv v (toRat (X (9 : Fin 11))) = v 5
        rw [evenDeriv_toRat_X, Fin.sum_univ_seven]; simp [evenCoord7]
      · change evenDeriv v (toRat (X (8 : Fin 11))) = v 4
        rw [evenDeriv_toRat_X, Fin.sum_univ_seven]; simp [evenCoord7]
      · change evenDeriv v (toRat (X (7 : Fin 11))) = v 3
        rw [evenDeriv_toRat_X, Fin.sum_univ_seven]; simp [evenCoord7]
      · change evenDeriv v (toRat (X (6 : Fin 11))) = v 2
        rw [evenDeriv_toRat_X, Fin.sum_univ_seven]; simp [evenCoord7]
      · change evenDeriv v (toRat (X (5 : Fin 11))) = v 1
        rw [evenDeriv_toRat_X, Fin.sum_univ_seven]; simp [evenCoord7]
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_seven]
    rw [show (∑ i : Fin 11, embRev (pderivFrac i (d.revData.lowerPhi ℓ)) * evenDeriv v (revCoord P i)) =
        ∑ j : Fin 7, embRev (d.revData.lowerJac ℓ j) * wFun v j by
      have huniv11 : (Finset.univ : Finset (Fin 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
      rw [huniv11, Fin.sum_univ_seven]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show ¬((0 : Fin 11) = 1 ∨ (0 : Fin 11) = 2 ∨ (0 : Fin 11) = 3 ∨ (0 : Fin 11) = 4 ∨
          (0 : Fin 11) = 5 ∨ (0 : Fin 11) = 6 ∨ (0 : Fin 11) = 7 ∨ (0 : Fin 11) = 8 ∨
          (0 : Fin 11) = 9 ∨ (0 : Fin 11) = 10) by decide,
        show ¬((1 : Fin 11) = 2 ∨ (1 : Fin 11) = 3 ∨ (1 : Fin 11) = 4 ∨ (1 : Fin 11) = 5 ∨
          (1 : Fin 11) = 6 ∨ (1 : Fin 11) = 7 ∨ (1 : Fin 11) = 8 ∨ (1 : Fin 11) = 9 ∨ (1 : Fin 11) = 10) by decide,
        show ¬((2 : Fin 11) = 3 ∨ (2 : Fin 11) = 4 ∨ (2 : Fin 11) = 5 ∨ (2 : Fin 11) = 6 ∨
          (2 : Fin 11) = 7 ∨ (2 : Fin 11) = 8 ∨ (2 : Fin 11) = 9 ∨ (2 : Fin 11) = 10) by decide,
        show ¬((3 : Fin 11) = 4 ∨ (3 : Fin 11) = 5 ∨ (3 : Fin 11) = 6 ∨ (3 : Fin 11) = 7 ∨
          (3 : Fin 11) = 8 ∨ (3 : Fin 11) = 9 ∨ (3 : Fin 11) = 10) by decide,
        show ¬((4 : Fin 11) = 5 ∨ (4 : Fin 11) = 6 ∨ (4 : Fin 11) = 7 ∨ (4 : Fin 11) = 8 ∨
          (4 : Fin 11) = 9 ∨ (4 : Fin 11) = 10) by decide,
        show ¬((5 : Fin 11) = 6 ∨ (5 : Fin 11) = 7 ∨ (5 : Fin 11) = 8 ∨ (5 : Fin 11) = 9 ∨ (5 : Fin 11) = 10) by decide,
        show ¬((6 : Fin 11) = 7 ∨ (6 : Fin 11) = 8 ∨ (6 : Fin 11) = 9 ∨ (6 : Fin 11) = 10) by decide,
        show ¬((7 : Fin 11) = 8 ∨ (7 : Fin 11) = 9 ∨ (7 : Fin 11) = 10) by decide,
        show ¬((8 : Fin 11) = 9 ∨ (8 : Fin 11) = 10) by decide,
        show ¬((9 : Fin 11) = 10) by decide, not_false_eq_true]
      rw [hodd0 1 (Or.inl rfl), hodd0 2 (Or.inr (Or.inl rfl)),
        hodd0 3 (Or.inr (Or.inr (Or.inl rfl))), hodd0 4 (Or.inr (Or.inr (Or.inr rfl)))]
      simp only [map_zero, zero_mul, zero_add, ParityPencilData.lowerJac, ← hDrev, evenCoord7,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring] at h0
    simpa only [Matrix.map_apply, Pi.zero_apply, Fin.sum_univ_seven] using h0
  -- `wFun` is injective on `ker (mulVecLin d.lowerJac)` because `d.lowerJac 0 0 ≠ 0`!
  have hJ00_ne : d.lowerJac 0 0 ≠ 0 := by
    have hA7 : (7 : Fin 8) ∉ d.A.vars := fun h ↦ absurd (d.hA_vars h) (by decide)
    have hB7 : (7 : Fin 8) ∉ d.B.vars := fun h ↦ absurd (d.hB_vars h) (by decide)
    have hphi0 : d.lowerPhi 0 = toRat (rename (faceMap 0) d.A) / toRat (rename (faceMap 0) d.B) := by
      simp only [ParityPencilData.lowerPhi, ParityPencilData.phiCube, toRat_rename]
      congr 1 <;> exact aeval_congr_vars fun s hs ↦ cubeRestrict_lower_ne_seven P 0
        (fun h ↦ (by first | exact hA7 (h ▸ hs) | exact hB7 (h ▸ hs)))
    rw [ParityPencilData.lowerJac, hphi0, pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat]
    have hpd : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ evenSlots →
        pderiv 0 (rename (faceMap 0) Q) = rename (faceMap 0) (pderiv 0 Q) := by
      intro Q hQ
      have hfm0 : ∀ s : Fin 8, s ∈ evenSlots → (faceMap 0 s = 0 ↔ s = 0) := by decide
      have hmain : ∀ R : MvPolynomial (Fin 8) K,
          pderiv 0 (rename (faceMap 0) R) =
            ∑ s : Fin 8, if faceMap 0 s = 0 then rename (faceMap 0) (pderiv s R) else 0 := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C a => simp []
        | add p q hp hq => simp only [map_add, hp, hq, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp
        | mul_X p i ih =>
          simp only [map_mul, rename_X, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply,
            ih, map_add, apply_ite (rename (faceMap 0)), map_one, map_zero]
          have hrhs : (∑ s : Fin 8, if faceMap 0 s = 0 then
              rename (faceMap 0) p * (if i = s then (1 : MvPolynomial (Fin 11) K) else 0) +
              X (faceMap 0 i) * rename (faceMap 0) (pderiv s p) else 0) =
              rename (faceMap 0) p * (if faceMap 0 i = 0 then 1 else 0) +
              X (faceMap 0 i) * ∑ s : Fin 8, if faceMap 0 s = 0 then rename (faceMap 0) (pderiv s p) else 0 := by
            have h1 : ∀ s : Fin 8, (if faceMap 0 s = 0 then
                rename (faceMap 0) p * (if i = s then (1 : MvPolynomial (Fin 11) K) else 0) +
                X (faceMap 0 i) * rename (faceMap 0) (pderiv s p) else 0) =
                (if i = s then rename (faceMap 0) p * (if faceMap 0 s = 0 then 1 else 0) else 0) +
                X (faceMap 0 i) * (if faceMap 0 s = 0 then rename (faceMap 0) (pderiv s p) else 0) := fun s ↦ by
              split_ifs <;> ring
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1
            rw [Finset.sum_eq_single i]
            · simp
            · intro s _ hsi; simp [Ne.symm hsi]
            · intro h; exact absurd (mem_univ i) h
          rw [hrhs]
      rw [hmain Q, Finset.sum_eq_single 0]
      · simp [faceMap]
      · intro s _ hs0
        by_cases hfs : faceMap 0 s = 0
        · rw [ite_eq_left hfs]
          have hs_not : s ∉ evenSlots := fun he ↦ hs0 ((hfm0 s he).mp hfs)
          rw [pderiv_eq_zero_of_notMem_vars (fun hm ↦ hs_not (hQ hm)), map_zero]
        · rw [ite_eq_right hfs]
      · intro h; exact absurd (mem_univ 0) h
    change (toRat (pderiv 0 (rename (faceMap 0) d.A)) * toRat (rename (faceMap 0) d.B) -
        toRat (rename (faceMap 0) d.A) * toRat (pderiv 0 (rename (faceMap 0) d.B))) /
        toRat (rename (faceMap 0) d.B) ^ 2 ≠ 0
    rw [hpd d.A d.hA_vars, hpd d.B d.hB_vars]
    have hnum_eq : toRat (rename (faceMap 0) (pderiv 0 d.A)) * toRat (rename (faceMap 0) d.B) -
        toRat (rename (faceMap 0) d.A) * toRat (rename (faceMap 0) (pderiv 0 d.B)) =
        aeval (cubeRestrict P 0) (d.B * pderiv 0 d.A - d.A * pderiv 0 d.B) := by
      rw [← d.delta0_eq_wronskian0]
      have h7d : (7 : Fin 8) ∉ d.delta0.vars := fun h ↦ absurd (d.delta0_vars_subset h) (by decide)
      have hren : aeval (cubeRestrict P 0) d.delta0 = toRat (rename (faceMap 0) d.delta0) := by
        rw [toRat_rename]
        exact aeval_congr_vars fun s hs ↦ cubeRestrict_lower_ne_seven P 0 (fun h ↦ h7d (h ▸ hs))
      rw [hren, d.delta0_eq_wronskian0, map_sub, map_mul, map_mul, toRat_sub, toRat_mul, toRat_mul]; ring
    have hB_eq : toRat (rename (faceMap 0) d.B) = aeval (cubeRestrict P 0) d.B := by
      rw [toRat_rename]
      exact (aeval_congr_vars fun s hs ↦ cubeRestrict_lower_ne_seven P 0 (fun h ↦ hB7 (h ▸ hs))).symm
    rw [hnum_eq, hB_eq]
    refine div_ne_zero ?_ (pow_ne_zero 2 (d.aeval_B_cubeRestrict_ne_zero hirr hMA hvars hGA 0))
    rw [← d.delta0_eq_wronskian0]
    exact ParityPencilData.aeval_cubeRestrict_ne_zero_of_notMem_seven hirr hMA hvars hGA 0
      (d.delta0_ne_zero hirr hvars) (fun h ↦ absurd (d.delta0_vars_subset h) (by decide))
  let restrW : LinearMap.ker (Matrix.mulVecLin d.lowerJac) →ₗ[RatF (Fin 11) K]
      LinearMap.ker (Matrix.mulVecLin (d.revData.lowerJac.map embRev)) :=
    (wFun.restrict hw_mem)
  have hrestrW_inj : Function.Injective restrW := by
    intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
    have hdiff : wFun (v₁ - v₂) = 0 := by
      rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val heq
    have hv_sub : d.lowerJac.mulVec (v₁ - v₂) = 0 := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv₁ hv₂
      rw [Matrix.mulVec_sub, hv₁, hv₂, sub_self]
    have h16 : ∀ j : Fin 7, j ≠ 0 → (v₁ - v₂) j = 0 := by
      intro j hj
      fin_cases j
      · exact absurd rfl hj
      · exact congrFun hdiff 6
      · exact congrFun hdiff 5
      · exact congrFun hdiff 4
      · exact congrFun hdiff 3
      · exact congrFun hdiff 2
      · exact congrFun hdiff 1
    have h0 : (v₁ - v₂) 0 = 0 := by
      have hrow0 := congrFun hv_sub 0
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0
        (fun j _ hj0 ↦ by rw [h16 j hj0, mul_zero])
        (fun h ↦ absurd (mem_univ 0) h)] at hrow0
      exact (mul_eq_zero.mp hrow0).resolve_left hJ00_ne
    ext j
    have : (v₁ - v₂) j = 0 := if hj : j = 0 then hj ▸ h0 else h16 j hj
    exact sub_eq_zero.mp this
  -- Step 6: Dimension count `4 ≤ finrank ker(lowerJac) ≤ finrank ker(revData.lowerJac.map embRev)`!
  have hker_lo : 4 ≤ Module.finrank (RatF (Fin 11) K) (LinearMap.ker (Matrix.mulVecLin d.lowerJac)) := by
    obtain ⟨lam, ⟨ℓ₀, hℓ₀⟩, hlam⟩ := hr3
    have hnsurj : LinearMap.range (Matrix.mulVecLin d.lowerJac) ≠ ⊤ := by
      intro htop
      have hmem : Pi.single ℓ₀ (1 : RatF (Fin 11) K) ∈ LinearMap.range (Matrix.mulVecLin d.lowerJac) := by
        rw [htop]; trivial
      obtain ⟨u, hu⟩ := hmem
      have hsum : ∑ ℓ : Fin 4, lam ℓ * (d.lowerJac.mulVec u ℓ) = 0 := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hj := hlam j
        calc ∑ ℓ : Fin 4, lam ℓ * (d.lowerJac ℓ j * u j)
            = (∑ ℓ : Fin 4, lam ℓ * d.lowerJac ℓ j) * u j := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
          _ = 0 := by rw [hj, zero_mul]
      rw [show d.lowerJac.mulVec u = Pi.single ℓ₀ 1 from hu] at hsum
      rw [Finset.sum_eq_single ℓ₀ (fun ℓ _ hne ↦ by simp [Pi.single_eq_of_ne hne])
        (fun h ↦ absurd (mem_univ ℓ₀) h), Pi.single_eq_same, mul_one] at hsum
      exact hℓ₀ hsum
    have hlt : Module.finrank (RatF (Fin 11) K) (LinearMap.range (Matrix.mulVecLin d.lowerJac)) < 4 := by
      have hle := Submodule.finrank_lt hnsurj
      simpa [Module.finrank_fin_fun] using hle
    have hdim := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin d.lowerJac)
    rw [Module.finrank_fin_fun] at hdim
    omega
  have hker_rev : 4 ≤ Module.finrank (RatF (Fin 11) K)
      (LinearMap.ker (Matrix.mulVecLin (d.revData.lowerJac.map embRev))) :=
    hker_lo.trans (LinearMap.finrank_le_finrank_of_injective hrestrW_inj)
  exact exists_row_dep_of_ker_dim_ge_four embRev d.revData.lowerJac hker_rev

/-! ## 2. Quadratic factorization of even Wronskians from `d.IsLowerRank3` -/

/-- Helper: univariate evaluation of a polynomial `q : Polynomial K` at variable `X s` in `Fin 8`. -/
def polyAt (q : Polynomial K) (s : Fin 8) : MvPolynomial (Fin 8) K :=
  Polynomial.aeval (X s) q

theorem vars_polyAt_subset (q : Polynomial K) (s : Fin 8) :
    (polyAt q s).vars ⊆ {s} := by
  classical
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [polyAt, map_add] at hp hr ⊢
    exact (vars_add_subset _ _).trans (union_subset hp hr)
  | monomial n a =>
    simp only [polyAt, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    exact (vars_mul _ _).trans (union_subset (by simp)
      ((vars_pow _ _).trans (by simp [vars_X])))

theorem polyAt_ne_zero_iff (q : Polynomial K) (s : Fin 8) :
    polyAt q s ≠ 0 ↔ q ≠ 0 := by
  constructor
  · intro h h0; exact h (by simp [polyAt, h0])
  · intro hq h0
    apply hq
    have hcomp := congrArg (MvPolynomial.aeval (fun i : Fin 8 ↦ if i = s then Polynomial.X else (0 : Polynomial K))) h0
    simp only [map_zero, polyAt] at hcomp
    have hid : ∀ r : Polynomial K,
        MvPolynomial.aeval (fun i : Fin 8 ↦ if i = s then Polynomial.X else (0 : Polynomial K))
          (Polynomial.aeval (X s : MvPolynomial (Fin 8) K) r) = r := by
      intro r
      induction r using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.C_mul_X_pow_eq_monomial]
    rwa [hid q] at hcomp

theorem coeff_polyAt (q : Polynomial K) (s : Fin 8) (m : Fin 8 →₀ ℕ) :
    (polyAt q s).coeff m = if m = Finsupp.single s (m s) then q.coeff (m s) else 0 := by
  classical
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [polyAt, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hp hr ⊢
    rw [hp, hr]; split_ifs <;> simp
  | monomial n a =>
    simp only [polyAt, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      Polynomial.coeff_monomial, Finsupp.single_apply]
    have hmon : C a * (X s : MvPolynomial (Fin 8) K) ^ n = monomial (Finsupp.single s n) a := by
      rw [monomial_eq, Finsupp.prod_single_index (by simp)]
    rw [hmon, coeff_monomial]
    by_cases hm : m = Finsupp.single s (m s)
    · rw [ite_eq_left hm]
      by_cases hmn : n = m s
      · subst hmn; rw [ite_eq_left hm.symm, ite_eq_left rfl]
      · rw [ite_eq_right (fun h ↦ hmn (by have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f s) h; simp at this; exact this)),
          ite_eq_right hmn]
    · rw [ite_eq_right hm, ite_eq_right (fun h ↦ hm (by rw [← h]; simp))]

theorem degreeOf_polyAt_self (q : Polynomial K) (s : Fin 8) :
    (polyAt q s).degreeOf s = q.natDegree := by
  classical
  by_cases hq : q = 0
  · simp [hq, polyAt]
  · apply le_antisymm
    · rw [degreeOf_eq_sup]
      refine Finset.sup_le fun m hm ↦ ?_
      rw [mem_support_iff, coeff_polyAt] at hm
      split_ifs at hm with heq
      · exact Polynomial.le_natDegree_of_ne_zero hm
      · exact absurd rfl hm
    · rw [degreeOf_eq_sup]
      have hmem : Finsupp.single s q.natDegree ∈ (polyAt q s).support := by
        rw [mem_support_iff, coeff_polyAt]
        simp [Polynomial.leadingCoeff_ne_zero.mpr hq]
      have hle := Finset.le_sup (f := fun m : Fin 8 →₀ ℕ ↦ m s) hmem
      simpa using hle

/-- Injective lower-cube variable maps `loInj ℓ : Fin 8 → Fin 11` agreeing with `faceMap ℓ` on
`Fin 8 \ {7}` (hence on `evenSlots`). -/
def loInj : Fin 4 → Fin 8 → Fin 11 :=
  ![![0, 1, 2, 3, 5, 6, 8, 10],
    ![0, 1, 2, 4, 5, 7, 9, 10],
    ![0, 1, 3, 4, 6, 7, 10, 8],
    ![0, 2, 3, 4, 8, 9, 10, 5]]

theorem loInj_injective (ℓ : Fin 4) : Function.Injective (loInj ℓ) := by
  revert ℓ; decide

theorem loInj_eq_faceMap (ℓ : Fin 4) {s : Fin 8} (hs : s ≠ 7) :
    loInj ℓ s = faceMap ℓ s := by
  fin_cases ℓ <;> (fin_cases s <;> first | exact absurd rfl hs | decide)

/-- Field embedding `embLo ℓ : RatF (Fin 8) K →+* RatF (Fin 11) K` induced by `loInj ℓ`. -/
def embLo (ℓ : Fin 4) : RatF (Fin 8) K →+* RatF (Fin 11) K :=
  IsFractionRing.lift (g := (algebraMap (MvPolynomial (Fin 11) K) (RatF (Fin 11) K)).comp (rename (loInj ℓ)).toRingHom)
    (toRat_injective.comp (rename_injective (loInj ℓ) (loInj_injective ℓ)))

theorem embLo_toRat (ℓ : Fin 4) (Q : MvPolynomial (Fin 8) K) :
    embLo ℓ (toRat Q) = toRat (rename (loInj ℓ) Q) :=
  IsFractionRing.lift_algebraMap
    (g := (algebraMap (MvPolynomial (Fin 11) K) (RatF (Fin 11) K)).comp (rename (loInj ℓ)).toRingHom)
    (toRat_injective.comp (rename_injective (loInj ℓ) (loInj_injective ℓ))) Q

theorem embLo_algebraMap (ℓ : Fin 4) (c : K) :
    embLo ℓ (algebraMap K (RatF (Fin 8) K) c) = algebraMap K (RatF (Fin 11) K) c := by
  have h : algebraMap K (RatF (Fin 8) K) c = toRat (C c : MvPolynomial (Fin 8) K) := rfl
  rw [h, embLo_toRat, rename_C]; rfl

theorem pderivFrac_embLo (ℓ : Fin 4) (u : Fin 11) (f : RatF (Fin 8) K) :
    pderivFrac u (embLo ℓ f) =
      if h : ∃ s : Fin 8, loInj ℓ s = u then embLo ℓ (pderivFrac h.choose f) else 0 := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 8) K) f
  change pderivFrac u (embLo ℓ (toRat p / toRat (q : MvPolynomial (Fin 8) K))) = _
  simp only [map_div₀, embLo_toRat, pderivFrac_div, pderivFrac_toRat]
  have hpd : ∀ r : MvPolynomial (Fin 8) K,
      pderiv u (rename (loInj ℓ) r) =
        if h : ∃ s : Fin 8, loInj ℓ s = u then rename (loInj ℓ) (pderiv h.choose r) else 0 := by
    intro r
    split_ifs with h
    · have := rename_pderiv_of_injective (loInj_injective ℓ) h.choose r
      rw [h.choose_spec] at this; exact this.symm
    · have hu : u ∉ (rename (loInj ℓ) r).vars := fun hm ↦ by
        obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        exact h ⟨s, hs⟩
      exact pderiv_eq_zero_of_notMem_vars hu
  rw [hpd p, hpd q]
  split_ifs with h
  · simp only [map_sub, map_mul, map_pow, embLo_toRat]
  · simp

/-- Exact formula for `d.lowerJac ℓ j` via `embLo ℓ`! -/
theorem lowerJac_eq_embLo {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P)
    (ℓ : Fin 4) (j : Fin 7) :
    d.lowerJac ℓ j =
      if h : ∃ s ∈ evenSlots, faceMap ℓ s = evenCoord7 j then
        embLo ℓ (pderivFrac h.choose d.Phi)
      else 0 := by
  have hA7 : (7 : Fin 8) ∉ d.A.vars := fun h ↦ absurd (d.hA_vars h) (by decide)
  have hB7 : (7 : Fin 8) ∉ d.B.vars := fun h ↦ absurd (d.hB_vars h) (by decide)
  have hren_eq : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ evenSlots →
      aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) Q = toRat (rename (loInj ℓ) Q) := by
    intro Q hQ
    rw [toRat_rename]
    refine aeval_congr_vars fun s hs ↦ ?_
    have hs7 : s ≠ 7 := fun h ↦ absurd (h ▸ hQ hs) (by decide)
    rw [cubeRestrict_lower_ne_seven P ℓ hs7, loInj_eq_faceMap ℓ hs7]
  have hphi : d.lowerPhi ℓ = embLo ℓ d.Phi := by
    simp only [ParityPencilData.lowerPhi, ParityPencilData.phiCube, ParityPencilData.Phi,
      map_div₀, embLo_toRat, hren_eq d.A d.hA_vars, hren_eq d.B d.hB_vars]
  rw [ParityPencilData.lowerJac, hphi, pderivFrac_embLo]
  split_ifs with h1 h2 h2
  · have hch_eq : h1.choose = h2.choose := by
      have hs7 : h2.choose ≠ 7 := fun h ↦ absurd (h ▸ h2.choose_spec.1) (by decide)
      exact loInj_injective ℓ (h1.choose_spec.trans (h2.choose_spec.2.symm.trans (loInj_eq_faceMap ℓ hs7).symm))
    rw [hch_eq]
  · by_cases hs : h1.choose ∈ evenSlots
    · exfalso; apply h2
      have hs7 : h1.choose ≠ 7 := fun h ↦ absurd (h ▸ hs) (by decide)
      exact ⟨h1.choose, hs, (loInj_eq_faceMap ℓ hs7).symm.trans h1.choose_spec⟩
    · have hso : h1.choose ∈ oddSlots := by
        have hu : h1.choose ∈ evenSlots ∪ oddSlots := by rw [evenSlots_union_oddSlots]; exact mem_univ _
        exact (mem_union.mp hu).resolve_left hs
      rw [d.pderivFrac_Phi_eq_zero_of_odd hso, map_zero]
  · exfalso; apply h1
    have hs7 : h2.choose ≠ 7 := fun h ↦ absurd (h ▸ h2.choose_spec.1) (by decide)
    exact ⟨h2.choose, (loInj_eq_faceMap ℓ hs7).trans h2.choose_spec.2⟩
  · rfl

/-- Helper: `d.B * pderiv s d.A - d.A * pderiv s d.B` has degree `0` in `X s` and degree `≤ 2` in
every other variable, and vars `⊆ evenSlots.erase s`. -/
theorem wronskian_even_vars_subset {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P)
    {s : Fin 8} (hs : s ∈ evenSlots) :
    (d.B * pderiv s d.A - d.A * pderiv s d.B).vars ⊆ evenSlots.erase s := by
  have hW_eq : d.B * pderiv s d.A - d.A * pderiv s d.B =
      evalVarZero s d.B * pderiv s d.A - evalVarZero s d.A * pderiv s d.B := by
    have hA := eq_pderiv_mul_X_add_of_deg_le_one (d.hA_MA s)
    have hB := eq_pderiv_mul_X_add_of_deg_le_one (d.hB_MA s)
    calc d.B * pderiv s d.A - d.A * pderiv s d.B
        = (pderiv s d.B * X s + evalVarZero s d.B) * pderiv s d.A -
          (pderiv s d.A * X s + evalVarZero s d.A) * pderiv s d.B := by rw [← hA, ← hB]
      _ = evalVarZero s d.B * pderiv s d.A - evalVarZero s d.A * pderiv s d.B := by ring
  rw [hW_eq]
  have hev0 : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ evenSlots → (evalVarZero s Q).vars ⊆ evenSlots := by
    intro Q hQ v hv
    obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
    simp only [mem_support_iff, coeff_evalVarZero] at hm
    split_ifs at hm with hms
    · exact hQ ((mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hm, hmv⟩)
    · exact absurd rfl hm
  classical
  intro v hv
  refine Finset.mem_erase.mpr ⟨?_, ?_⟩
  · intro hvs; subst hvs
    rcases mem_union.mp (vars_sub_subset _ hv) with h | h
    · rcases mem_union.mp (vars_mul _ _ h) with h1 | h1
      · exact notMem_vars_evalVarZero v d.B h1
      · exact notMem_vars_pderiv_of_deg_le_one (d.hA_MA v) h1
    · rcases mem_union.mp (vars_mul _ _ h) with h1 | h1
      · exact notMem_vars_evalVarZero v d.A h1
      · exact notMem_vars_pderiv_of_deg_le_one (d.hB_MA v) h1
  · rcases mem_union.mp (vars_sub_subset _ hv) with h | h
    · rcases mem_union.mp (vars_mul _ _ h) with h1 | h1
      · exact hev0 d.B d.hB_vars h1
      · exact d.hA_vars (vars_pderiv_subset s d.A h1)
    · rcases mem_union.mp (vars_mul _ _ h) with h1 | h1
      · exact hev0 d.A d.hA_vars h1
      · exact d.hB_vars (vars_pderiv_subset s d.B h1)

theorem wronskian_even_deg_le_two {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P)
    (s v : Fin 8) : (d.B * pderiv s d.A - d.A * pderiv s d.B).degreeOf v ≤ 2 := by
  refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_mul_le v _ _).trans ?_
    have h1 := d.hB_MA v
    have h2 := (degreeOf_pderiv_le_self s v d.A).trans (d.hA_MA v)
    omega
  · refine (degreeOf_mul_le v _ _).trans ?_
    have h1 := d.hA_MA v
    have h2 := (degreeOf_pderiv_le_self s v d.B).trans (d.hB_MA v)
    omega

/-- Lift a permutation `σ : Fin 8 ≃ Fin 8` to `RatF (Fin 8) K` (local copy to keep `ParityRank2Lower3Base`
independent of `ParityRank2Case3`). -/
def ratPermL (σ : Fin 8 ≃ Fin 8) : RatF (Fin 8) K →+* RatF (Fin 8) K :=
  IsFractionRing.lift (g := (algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K)).comp (rename σ).toRingHom)
    (toRat_injective.comp (rename_injective σ σ.injective))

theorem ratPermL_toRat (σ : Fin 8 ≃ Fin 8) (p : MvPolynomial (Fin 8) K) :
    ratPermL σ (toRat p) = toRat (rename σ p) :=
  IsFractionRing.lift_algebraMap
    (g := (algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K)).comp (rename σ).toRingHom)
    (toRat_injective.comp (rename_injective σ σ.injective)) p

/-- Helper: if `Q : MvPolynomial (Fin 8) K` has `Q.vars ⊆ {s}`, then `Q = polyAt q s` for a
polynomial `q : Polynomial K` with `q.natDegree = Q.degreeOf s`! -/
theorem exists_polyAt_of_vars_subset_singleton {Q : MvPolynomial (Fin 8) K} {s : Fin 8}
    (hQ : Q.vars ⊆ {s}) :
    ∃ q : Polynomial K, Q = polyAt q s ∧ q.natDegree = Q.degreeOf s := by
  let q : Polynomial K := MvPolynomial.aeval (fun i : Fin 8 ↦ if i = s then Polynomial.X else 0) Q
  have hEq : Q = polyAt q s := by
    have hsup : Q ∈ supported K ({s} : Set (Fin 8)) := mem_supported.mpr (by exact_mod_cast hQ)
    rw [supported_eq_adjoin_X] at hsup
    refine Algebra.adjoin_induction
      (p := fun R _ ↦ R = polyAt (MvPolynomial.aeval (fun i : Fin 8 ↦ if i = s then Polynomial.X else 0) R) s)
      ?_ ?_ ?_ ?_ hsup
    · rintro _ ⟨v, hv, rfl⟩
      have hvs : v = s := hv
      subst hvs; simp [polyAt]
    · intro c; simp [polyAt, MvPolynomial.algebraMap_eq]
    · intro a b _ _ ha hb; simp only [polyAt, map_add] at ha hb ⊢; rw [← ha, ← hb]
    · intro a b _ _ ha hb; simp only [polyAt, map_mul] at ha hb ⊢; rw [← ha, ← hb]
  exact ⟨q, hEq, by rw [← degreeOf_polyAt_self q s, ← hEq]⟩

/-- Helper: two polynomials with disjoint variable sets are coprime (`IsRelPrime`)! -/
theorem isRelPrime_of_disjoint_vars {p q : MvPolynomial (Fin 8) K} (hp : p ≠ 0) (hq : q ≠ 0)
    (hdisj : Disjoint p.vars q.vars) : IsRelPrime p q := by
  intro g hgp hgq
  obtain ⟨a, ha⟩ := hgp
  obtain ⟨b, hb⟩ := hgq
  have hg0 : g ≠ 0 := fun h0 ↦ hp (by rw [ha, h0, zero_mul])
  have ha0 : a ≠ 0 := fun h0 ↦ hp (by rw [ha, h0, mul_zero])
  have hb0 : b ≠ 0 := fun h0 ↦ hq (by rw [hb, h0, mul_zero])
  have hgv : g.vars = ∅ := by
    ext v; simp only [notMem_empty, iff_false]
    intro hv
    have hvp : v ∈ p.vars := by
      rw [mem_vars_iff_degreeOf_ne_zero, ha, degreeOf_mul_eq_add hg0 ha0 v]
      have := mem_vars_iff_degreeOf_ne_zero.mp hv; omega
    have hvq : v ∈ q.vars := by
      rw [mem_vars_iff_degreeOf_ne_zero, hb, degreeOf_mul_eq_add hg0 hb0 v]
      have := mem_vars_iff_degreeOf_ne_zero.mp hv; omega
    exact Finset.disjoint_left.mp hdisj hvp hvq
  have htd : g.totalDegree = 0 := by
    rw [totalDegree_eq_zero_iff]
    intro m hm v; by_contra hmv
    have := (mem_vars_iff_mem_support v).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmv⟩
    rw [hgv] at this; exact notMem_empty v this
  rw [totalDegree_eq_zero_iff_eq_C.mp htd] at hg0 ⊢
  exact (Ne.isUnit (fun h0 ↦ hg0 (by rw [h0, map_zero]))).map C

/-- Helper: if `Q : MvPolynomial (Fin 8) K` is linear in `X 0` (`Q = a * X 0 + b` with `0 ∉ a.vars, 0 ∉ b.vars`,
`a ≠ 0`) and `R = rename (Equiv.swap 4 5) Q` satisfies `IsRelPrime Q R` where `Q.vars ⊆ {0, 4}`, then
`pderivFrac 4 (toRat b / toRat a) ≠ 0`! -/
theorem pderiv_root_ne_zero_of_isRelPrime [CharZero K] {a b : MvPolynomial (Fin 8) K}
    (ha0 : a ≠ 0) (hav : a.vars ⊆ {4}) (hbv : b.vars ⊆ {4})
    (hrp : IsRelPrime (a * X 0 + b) (rename (Equiv.swap 4 5) (a * X 0 + b))) :
    pderivFrac 4 (-toRat b / toRat a) ≠ 0 := by
  intro h0
  -- If `pderivFrac 4 (-b / a) = 0`, since `a, b` depend only on `X 4`, `-b / a = c ∈ K`,
  -- so `b = -C c * a`, hence `a * X 0 + b = a * (X 0 - C c)`, so `X 0 - C c` divides BOTH `Q` and `rename (swap 4 5) Q`!
  have hall : ∀ j : Fin 8, pderivFrac j (-toRat b / toRat a) = 0 := fun j ↦ by
    by_cases hj : j = 4
    · subst hj; exact h0
    · rw [pderivFrac_div, pderivFrac_neg, pderivFrac_toRat, pderivFrac_toRat,
        pderiv_eq_zero_of_notMem_vars (fun hm ↦ hj (mem_singleton.mp (hbv hm))),
        pderiv_eq_zero_of_notMem_vars (fun hm ↦ hj (mem_singleton.mp (hav hm)))]
      simp
  obtain ⟨p, q, hq0, -, hpv, hqv, heq⟩ :=
    exists_vars_subset_of_pderivFrac_eq_zero (S := ∅) (fun j _ ↦ hall j)
  have hconst : ∀ r : MvPolynomial (Fin 8) K, r.vars ⊆ ∅ → r = C (r.coeff 0) := fun r hr ↦ by
    ext e; rw [coeff_C]
    split_ifs with he
    · subst he; simp
    · by_contra hne
      have ⟨i, hi⟩ : ∃ i : Fin 8, e i ≠ 0 := by
        by_contra h'; push Not at h'; exact he (Finsupp.ext fun i ↦ (h' i).symm)
      exact notMem_empty i (hr ((mem_vars_iff_mem_support i).mpr
        ⟨e, mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hi⟩))
  have hpC := hconst p hpv
  have hqC := hconst q hqv
  have hqC0 : q.coeff 0 ≠ 0 := fun h ↦ hq0 (by rw [hqC, h, map_zero])
  set c : K := p.coeff 0 / q.coeff 0
  have hb_eq : b = -(C c * a) := by
    apply toRat_injective
    have ha_rat : toRat a ≠ 0 := toRat_ne_zero_iff.mpr ha0
    have hq_rat : toRat q ≠ 0 := toRat_ne_zero_iff.mpr hq0
    rw [hpC, hqC] at heq
    have h1 : -toRat b = (toRat (C (p.coeff 0)) / toRat (C (q.coeff 0))) * toRat a := by
      rw [← heq, div_mul_cancel₀ _ ha_rat]
    have hc_rat : toRat (C c : MvPolynomial (Fin 8) K) = toRat (C (p.coeff 0)) / toRat (C (q.coeff 0)) := by
      change algebraMap K (RatF (Fin 8) K) (p.coeff 0 / q.coeff 0) = _
      rw [map_div₀]; rfl
    have hneg : toRat (-(C c * a)) = -(toRat (C c) * toRat a) := by
      simp only [toRat, map_neg, map_mul]
    rw [hneg, hc_rat]; linear_combination -h1
  have hdvd1 : (X 0 - C c : MvPolynomial (Fin 8) K) ∣ a * X 0 + b :=
    ⟨a, by rw [hb_eq]; ring⟩
  have hdvd2 : (X 0 - C c : MvPolynomial (Fin 8) K) ∣ rename (Equiv.swap 4 5) (a * X 0 + b) := by
    refine ⟨rename (Equiv.swap 4 5) a, ?_⟩
    rw [hb_eq]; simp only [map_add, map_neg, map_mul, rename_X, rename_C,
      Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 8) ≠ 4 by decide) (show (0 : Fin 8) ≠ 5 by decide)]
    ring
  have hu := hrp hdvd1 hdvd2
  have hv := vars_eq_empty_of_isUnit hu
  have h0in : (0 : Fin 8) ∈ (X 0 - C c : MvPolynomial (Fin 8) K).vars := by
    rw [mem_vars_iff_degreeOf_ne_zero]
    have h1 : (X 0 - C c : MvPolynomial (Fin 8) K).coeff (Finsupp.single 0 1) = 1 := by
      rw [coeff_sub, MvPolynomial.coeff_X, ite_eq_left rfl, coeff_C,
        ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero).symm, sub_zero]
    have hle : (1 : ℕ) ≤ (X 0 - C c : MvPolynomial (Fin 8) K).degreeOf 0 := by
      have := degreeOf_eq_sup 0 (X 0 - C c : MvPolynomial (Fin 8) K) ▸
        Finset.le_sup (f := fun m : Fin 8 →₀ ℕ ↦ m 0) (mem_support_iff.mpr (by rw [h1]; exact one_ne_zero))
      simpa using this
    omega
  rw [hv] at h0in; exact notMem_empty 0 h0in

/-- Step 1a of `exists_quad_of_isLowerRank3`: extract the lower-kernel vector `lam` and the
three triangle identities for `R45 = Φ₄/Φ₅`, `R46 = Φ₄/Φ₆`, `R56 = Φ₅/Φ₆` together with their
vanishing partial derivatives. -/
theorem triangle_ratios_of_isLowerRank3 [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ)
    (hr3 : d.IsLowerRank3) :
    ∃ lam : Fin 4 → RatF (Fin 11) K,
      lam 0 ≠ 0 ∧
      lam 0 * embLo 0 (pderivFrac 4 d.Phi) + lam 1 * embLo 1 (pderivFrac 4 d.Phi) = 0 ∧
      lam 0 * embLo 0 (pderivFrac 5 d.Phi) + lam 2 * embLo 2 (pderivFrac 4 d.Phi) = 0 ∧
      lam 0 * embLo 0 (pderivFrac 6 d.Phi) + lam 3 * embLo 3 (pderivFrac 4 d.Phi) = 0 ∧
      lam 0 * embLo 0 (pderivFrac 0 d.Phi) + lam 1 * embLo 1 (pderivFrac 0 d.Phi) +
        lam 2 * embLo 2 (pderivFrac 0 d.Phi) + lam 3 * embLo 3 (pderivFrac 0 d.Phi) = 0 ∧
      embLo 0 (pderivFrac 4 d.Phi / pderivFrac 5 d.Phi) *
        (embLo 1 (pderivFrac 4 d.Phi / pderivFrac 5 d.Phi))⁻¹ *
        embLo 2 (pderivFrac 4 d.Phi / pderivFrac 5 d.Phi) = -1 ∧
      embLo 0 (pderivFrac 4 d.Phi / pderivFrac 6 d.Phi) *
        (embLo 1 (pderivFrac 4 d.Phi / pderivFrac 6 d.Phi))⁻¹ *
        embLo 3 (pderivFrac 4 d.Phi / pderivFrac 5 d.Phi) = -1 ∧
      embLo 0 (pderivFrac 5 d.Phi / pderivFrac 6 d.Phi) *
        (embLo 2 (pderivFrac 4 d.Phi / pderivFrac 6 d.Phi))⁻¹ *
        embLo 3 (pderivFrac 4 d.Phi / pderivFrac 6 d.Phi) = -1 ∧
      pderivFrac 6 (pderivFrac 4 d.Phi / pderivFrac 5 d.Phi) = 0 ∧
      pderivFrac 5 (pderivFrac 4 d.Phi / pderivFrac 6 d.Phi) = 0 ∧
      pderivFrac 4 (pderivFrac 5 d.Phi / pderivFrac 6 d.Phi) = 0 := by
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨lam, ⟨ℓ₀, hℓ₀⟩, hlam⟩ := hr3
  -- Shorthand for `embLo ℓ (pderivFrac s d.Phi)` (always nonzero for `s ∈ evenSlots`):
  have hΦ_ne : ∀ (ℓ : Fin 4) {s : Fin 8}, s ∈ evenSlots → embLo ℓ (pderivFrac s d.Phi) ≠ 0 :=
    fun ℓ s hs ↦ (map_ne_zero (embLo (K := K) ℓ)).mpr (d.pderivFrac_Phi_ne_zero hirr hvars hs)
  -- Extract the 6 edge equations (`j = 1, 2, 3, 4, 5, 6`) and the `x₀` equation (`j = 0`):
  have hcol : ∀ (j : Fin 7) (ℓ : Fin 4),
      d.lowerJac ℓ j =
        if h : ∃ s ∈ evenSlots, faceMap ℓ s = evenCoord7 j then
          embLo ℓ (pderivFrac h.choose d.Phi)
        else 0 := fun j ℓ ↦ lowerJac_eq_embLo d ℓ j
  have hlj_val : ∀ (ℓ : Fin 4) (j : Fin 7) (s : Fin 8), s ∈ evenSlots → faceMap ℓ s = evenCoord7 j →
      d.lowerJac ℓ j = embLo ℓ (pderivFrac s d.Phi) := by
    intro ℓ j s hs hfs
    rw [lowerJac_eq_embLo d ℓ j, dite_eq_left ⟨s, hs, hfs⟩]
    have hch := (⟨s, hs, hfs⟩ : ∃ s ∈ evenSlots, faceMap ℓ s = evenCoord7 j).choose_spec
    have hs7 : s ≠ 7 := fun h ↦ absurd (h ▸ hs) (by decide)
    have hch7 : (⟨s, hs, hfs⟩ : ∃ s ∈ evenSlots, faceMap ℓ s = evenCoord7 j).choose ≠ 7 :=
      fun h ↦ absurd (h ▸ hch.1) (by decide)
    have heq : (⟨s, hs, hfs⟩ : ∃ s ∈ evenSlots, faceMap ℓ s = evenCoord7 j).choose = s :=
      loInj_injective ℓ ((loInj_eq_faceMap ℓ hch7).trans (hch.2.trans (hfs.symm.trans (loInj_eq_faceMap ℓ hs7).symm)))
    rw [heq]
  have hlj_zero : ∀ (ℓ : Fin 4) (j : Fin 7), (∀ s ∈ evenSlots, faceMap ℓ s ≠ evenCoord7 j) →
      d.lowerJac ℓ j = 0 := by
    intro ℓ j hall
    rw [lowerJac_eq_embLo d ℓ j, dite_eq_right (by push Not; exact hall)]
  have heq_x5 : lam 0 * embLo 0 (pderivFrac 4 d.Phi) + lam 1 * embLo 1 (pderivFrac 4 d.Phi) = 0 := by
    have h := hlam 1
    rw [Fin.sum_univ_four,
      hlj_val 0 1 4 (by decide) rfl, hlj_val 1 1 4 (by decide) rfl,
      hlj_zero 2 1 (by decide), hlj_zero 3 1 (by decide)] at h
    linear_combination h
  have heq_x6 : lam 0 * embLo 0 (pderivFrac 5 d.Phi) + lam 2 * embLo 2 (pderivFrac 4 d.Phi) = 0 := by
    have h := hlam 2
    rw [Fin.sum_univ_four,
      hlj_val 0 2 5 (by decide) rfl, hlj_zero 1 2 (by decide),
      hlj_val 2 2 4 (by decide) rfl, hlj_zero 3 2 (by decide)] at h
    linear_combination h
  have heq_x7 : lam 1 * embLo 1 (pderivFrac 5 d.Phi) + lam 2 * embLo 2 (pderivFrac 5 d.Phi) = 0 := by
    have h := hlam 3
    rw [Fin.sum_univ_four,
      hlj_zero 0 3 (by decide), hlj_val 1 3 5 (by decide) rfl,
      hlj_val 2 3 5 (by decide) rfl, hlj_zero 3 3 (by decide)] at h
    linear_combination h
  have heq_x8 : lam 0 * embLo 0 (pderivFrac 6 d.Phi) + lam 3 * embLo 3 (pderivFrac 4 d.Phi) = 0 := by
    have h := hlam 4
    rw [Fin.sum_univ_four,
      hlj_val 0 4 6 (by decide) rfl, hlj_zero 1 4 (by decide),
      hlj_zero 2 4 (by decide), hlj_val 3 4 4 (by decide) rfl] at h
    linear_combination h
  have heq_x9 : lam 1 * embLo 1 (pderivFrac 6 d.Phi) + lam 3 * embLo 3 (pderivFrac 5 d.Phi) = 0 := by
    have h := hlam 5
    rw [Fin.sum_univ_four,
      hlj_zero 0 5 (by decide), hlj_val 1 5 6 (by decide) rfl,
      hlj_zero 2 5 (by decide), hlj_val 3 5 5 (by decide) rfl] at h
    linear_combination h
  have heq_x10 : lam 2 * embLo 2 (pderivFrac 6 d.Phi) + lam 3 * embLo 3 (pderivFrac 6 d.Phi) = 0 := by
    have h := hlam 6
    rw [Fin.sum_univ_four,
      hlj_zero 0 6 (by decide), hlj_zero 1 6 (by decide),
      hlj_val 2 6 6 (by decide) rfl, hlj_val 3 6 6 (by decide) rfl] at h
    linear_combination h
  have heq_x0 : lam 0 * embLo 0 (pderivFrac 0 d.Phi) + lam 1 * embLo 1 (pderivFrac 0 d.Phi) +
      lam 2 * embLo 2 (pderivFrac 0 d.Phi) + lam 3 * embLo 3 (pderivFrac 0 d.Phi) = 0 := by
    have h := hlam 0
    rw [Fin.sum_univ_four,
      hlj_val 0 0 0 (by decide) rfl, hlj_val 1 0 0 (by decide) rfl,
      hlj_val 2 0 0 (by decide) rfl, hlj_val 3 0 0 (by decide) rfl] at h
    exact h
  -- All 4 `lam ℓ ≠ 0`:
  have hlam0_ne : lam 0 ≠ 0 := by
    intro h0
    have h1 : lam 1 = 0 := (mul_eq_zero.mp (by rw [h0, zero_mul, zero_add] at heq_x5; exact heq_x5)).resolve_right (hΦ_ne 1 (by decide))
    have h2 : lam 2 = 0 := (mul_eq_zero.mp (by rw [h0, zero_mul, zero_add] at heq_x6; exact heq_x6)).resolve_right (hΦ_ne 2 (by decide))
    have h3 : lam 3 = 0 := (mul_eq_zero.mp (by rw [h0, zero_mul, zero_add] at heq_x8; exact heq_x8)).resolve_right (hΦ_ne 3 (by decide))
    fin_cases ℓ₀ <;> exact hℓ₀ (by assumption)
  have hlam1_ne : lam 1 ≠ 0 := fun h1 ↦ hlam0_ne
    ((mul_eq_zero.mp (by rw [h1, zero_mul, add_zero] at heq_x5; exact heq_x5)).resolve_right (hΦ_ne 0 (by decide)))
  have hlam2_ne : lam 2 ≠ 0 := fun h2 ↦ hlam0_ne
    ((mul_eq_zero.mp (by rw [h2, zero_mul, add_zero] at heq_x6; exact heq_x6)).resolve_right (hΦ_ne 0 (by decide)))
  have hlam3_ne : lam 3 ≠ 0 := fun h3 ↦ hlam0_ne
    ((mul_eq_zero.mp (by rw [h3, zero_mul, add_zero] at heq_x8; exact heq_x8)).resolve_right (hΦ_ne 0 (by decide)))
  -- Three triangle identities for `R45 = Φ₄/Φ₅`, `R46 = Φ₄/Φ₆`, `R56 = Φ₅/Φ₆`:
  let R45 : RatF (Fin 8) K := pderivFrac 4 d.Phi / pderivFrac 5 d.Phi
  let R46 : RatF (Fin 8) K := pderivFrac 4 d.Phi / pderivFrac 6 d.Phi
  let R56 : RatF (Fin 8) K := pderivFrac 5 d.Phi / pderivFrac 6 d.Phi
  have hR45_ne : R45 ≠ 0 := div_ne_zero (d.pderivFrac_Phi_ne_zero hirr hvars (by decide))
    (d.pderivFrac_Phi_ne_zero hirr hvars (by decide))
  have hR46_ne : R46 ≠ 0 := div_ne_zero (d.pderivFrac_Phi_ne_zero hirr hvars (by decide))
    (d.pderivFrac_Phi_ne_zero hirr hvars (by decide))
  have hR56_ne : R56 ≠ 0 := div_ne_zero (d.pderivFrac_Phi_ne_zero hirr hvars (by decide))
    (d.pderivFrac_Phi_ne_zero hirr hvars (by decide))
  have htri1 : embLo 0 R45 * (embLo 1 R45)⁻¹ * embLo 2 R45 = -1 := by
    simp only [R45, map_div₀, inv_div]
    have h1 := heq_x5; have h2 := heq_x6; have h3 := heq_x7
    have hn0 := hΦ_ne 0 (by decide : (5 : Fin 8) ∈ evenSlots)
    have hn1 := hΦ_ne 1 (by decide : (4 : Fin 8) ∈ evenSlots)
    have hn2 := hΦ_ne 2 (by decide : (5 : Fin 8) ∈ evenSlots)
    field_simp [hn0, hn1, hn2]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hlam0_ne hlam1_ne) hlam2_ne)
    linear_combination
      lam 1 * lam 2 * embLo 1 (pderivFrac 5 d.Phi) * embLo 2 (pderivFrac 4 d.Phi) * h1 -
      lam 1 * embLo 1 (pderivFrac 4 d.Phi) * lam 1 * embLo 1 (pderivFrac 5 d.Phi) * h2 +
      lam 0 * embLo 0 (pderivFrac 5 d.Phi) * lam 1 * embLo 1 (pderivFrac 4 d.Phi) * h3
  have htri2 : embLo 0 R46 * (embLo 1 R46)⁻¹ * embLo 3 R45 = -1 := by
    simp only [R46, R45, map_div₀, inv_div]
    have hn0 := hΦ_ne 0 (by decide : (6 : Fin 8) ∈ evenSlots)
    have hn1 := hΦ_ne 1 (by decide : (4 : Fin 8) ∈ evenSlots)
    have hn3 := hΦ_ne 3 (by decide : (5 : Fin 8) ∈ evenSlots)
    field_simp [hn0, hn1, hn3]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hlam0_ne hlam1_ne) hlam3_ne)
    linear_combination
      lam 1 * lam 3 * embLo 1 (pderivFrac 6 d.Phi) * embLo 3 (pderivFrac 4 d.Phi) * heq_x5 -
      lam 1 * embLo 1 (pderivFrac 4 d.Phi) * lam 1 * embLo 1 (pderivFrac 6 d.Phi) * heq_x8 +
      lam 0 * embLo 0 (pderivFrac 6 d.Phi) * lam 1 * embLo 1 (pderivFrac 4 d.Phi) * heq_x9
  have htri3 : embLo 0 R56 * (embLo 2 R46)⁻¹ * embLo 3 R46 = -1 := by
    simp only [R56, R46, map_div₀, inv_div]
    have hn0 := hΦ_ne 0 (by decide : (6 : Fin 8) ∈ evenSlots)
    have hn2 := hΦ_ne 2 (by decide : (4 : Fin 8) ∈ evenSlots)
    have hn3 := hΦ_ne 3 (by decide : (6 : Fin 8) ∈ evenSlots)
    field_simp [hn0, hn2, hn3]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hlam0_ne hlam2_ne) hlam3_ne)
    linear_combination
      lam 2 * lam 3 * embLo 2 (pderivFrac 6 d.Phi) * embLo 3 (pderivFrac 4 d.Phi) * heq_x6 -
      lam 2 * embLo 2 (pderivFrac 4 d.Phi) * lam 2 * embLo 2 (pderivFrac 6 d.Phi) * heq_x8 +
      lam 0 * embLo 0 (pderivFrac 6 d.Phi) * lam 2 * embLo 2 (pderivFrac 4 d.Phi) * heq_x10
  -- Helper: `pderivFrac u (embLo ℓ f) = 0` when `u ∉ {faceMap ℓ s | s ∈ evenSlots}` and `f` only uses `evenSlots`:
  have hpd_even : ∀ (f : RatF (Fin 8) K), (∀ s ∈ oddSlots, pderivFrac s f = 0) →
      ∀ (ℓ : Fin 4) (u : Fin 11),
        (∀ s ∈ evenSlots, faceMap ℓ s ≠ u) → pderivFrac u (embLo ℓ f) = 0 := by
    intro f hf ℓ u hall
    rw [pderivFrac_embLo]
    split_ifs with h
    · by_cases hs : h.choose ∈ evenSlots
      · have hs7 : h.choose ≠ 7 := fun hh ↦ absurd (hh ▸ hs) (by decide)
        exact absurd ((loInj_eq_faceMap ℓ hs7).symm.trans h.choose_spec) (hall h.choose hs)
      · have hso : h.choose ∈ oddSlots := by
          have hu : h.choose ∈ evenSlots ∪ oddSlots := by rw [evenSlots_union_oddSlots]; exact mem_univ _
          exact (mem_union.mp hu).resolve_left hs
        rw [hf h.choose hso, map_zero]
    · rfl
  have hpd_even_hit : ∀ (f : RatF (Fin 8) K) (ℓ : Fin 4) (s : Fin 8), s ∈ evenSlots →
      pderivFrac (faceMap ℓ s) (embLo ℓ f) = embLo ℓ (pderivFrac s f) := by
    intro f ℓ s hs
    have hs7 : s ≠ 7 := fun h ↦ absurd (h ▸ hs) (by decide)
    rw [pderivFrac_embLo, dite_eq_left ⟨s, (loInj_eq_faceMap ℓ hs7)⟩]
    have hch : (⟨s, loInj_eq_faceMap ℓ hs7⟩ : ∃ t : Fin 8, loInj ℓ t = faceMap ℓ s).choose = s :=
      loInj_injective ℓ ((⟨s, loInj_eq_faceMap ℓ hs7⟩ : ∃ t : Fin 8, loInj ℓ t = faceMap ℓ s).choose_spec.trans
        (loInj_eq_faceMap ℓ hs7).symm)
    rw [hch]
  have hR_odd : ∀ (a b : Fin 8) (s : Fin 8), s ∈ oddSlots →
      pderivFrac s (pderivFrac a d.Phi / pderivFrac b d.Phi) = 0 := fun a b s hs ↦ by
    rw [pderivFrac_div, pderivFrac_comm s a, pderivFrac_comm s b,
      d.pderivFrac_Phi_eq_zero_of_odd hs, pderivFrac_zero, pderivFrac_zero]; simp
  -- Differentiate `htri1` wrt `x₈` (`lo₀` slot 6 ONLY!) ⇒ `pderivFrac 6 R45 = 0`!
  have hR45_d6 : pderivFrac 6 R45 = 0 := by
    have h := congrArg (pderivFrac 8) htri1
    rw [pderivFrac_mul, pderivFrac_mul, pderivFrac_neg, pderivFrac_one, neg_zero] at h
    have h1 : pderivFrac 8 (embLo 1 R45)⁻¹ = 0 := by
      rw [inv_eq_one_div, pderivFrac_div, pderivFrac_one,
        hpd_even R45 (hR_odd 4 5) 1 8 (by decide)]; simp
    have h2 : pderivFrac 8 (embLo 2 R45) = 0 := hpd_even R45 (hR_odd 4 5) 2 8 (by decide)
    have h06 : pderivFrac 8 (embLo 0 R45) = embLo 0 (pderivFrac 6 R45) := hpd_even_hit R45 0 6 (by decide)
    rw [h1, h2, h06] at h
    have hmul : embLo 0 (pderivFrac 6 R45) * ((embLo 1 R45)⁻¹ * embLo 2 R45) = 0 := by
      linear_combination h
    have hne : (embLo 1 R45)⁻¹ * embLo 2 R45 ≠ 0 :=
      mul_ne_zero (inv_ne_zero ((map_ne_zero (embLo (K := K) 1)).mpr hR45_ne)) ((map_ne_zero (embLo (K := K) 2)).mpr hR45_ne)
    exact (embLo 0).injective (by rw [map_zero]; exact (mul_eq_zero.mp hmul).resolve_right hne)
  -- Differentiate `htri2` wrt `x₆` (`lo₀` slot 5 ONLY!) ⇒ `pderivFrac 5 R46 = 0`!
  have hR46_d5 : pderivFrac 5 R46 = 0 := by
    have h := congrArg (pderivFrac 6) htri2
    rw [pderivFrac_mul, pderivFrac_mul, pderivFrac_neg, pderivFrac_one, neg_zero] at h
    have h1 : pderivFrac 6 (embLo 1 R46)⁻¹ = 0 := by
      rw [inv_eq_one_div, pderivFrac_div, pderivFrac_one,
        hpd_even R46 (hR_odd 4 6) 1 6 (by decide)]; simp
    have h2 : pderivFrac 6 (embLo 3 R45) = 0 := hpd_even R45 (hR_odd 4 5) 3 6 (by decide)
    have h05 : pderivFrac 6 (embLo 0 R46) = embLo 0 (pderivFrac 5 R46) := hpd_even_hit R46 0 5 (by decide)
    rw [h1, h2, h05] at h
    have hmul : embLo 0 (pderivFrac 5 R46) * ((embLo 1 R46)⁻¹ * embLo 3 R45) = 0 := by
      linear_combination h
    have hne : (embLo 1 R46)⁻¹ * embLo 3 R45 ≠ 0 :=
      mul_ne_zero (inv_ne_zero ((map_ne_zero (embLo (K := K) 1)).mpr hR46_ne)) ((map_ne_zero (embLo (K := K) 3)).mpr hR45_ne)
    exact (embLo 0).injective (by rw [map_zero]; exact (mul_eq_zero.mp hmul).resolve_right hne)
  -- Differentiate `htri3` wrt `x₅` (`lo₀` slot 4 ONLY!) ⇒ `pderivFrac 4 R56 = 0`!
  have hR56_d4 : pderivFrac 4 R56 = 0 := by
    have h := congrArg (pderivFrac 5) htri3
    rw [pderivFrac_mul, pderivFrac_mul, pderivFrac_neg, pderivFrac_one, neg_zero] at h
    have h1 : pderivFrac 5 (embLo 2 R46)⁻¹ = 0 := by
      rw [inv_eq_one_div, pderivFrac_div, pderivFrac_one,
        hpd_even R46 (hR_odd 4 6) 2 5 (by decide)]; simp
    have h2 : pderivFrac 5 (embLo 3 R46) = 0 := hpd_even R46 (hR_odd 4 6) 3 5 (by decide)
    have h04 : pderivFrac 5 (embLo 0 R56) = embLo 0 (pderivFrac 4 R56) := hpd_even_hit R56 0 4 (by decide)
    rw [h1, h2, h04] at h
    have hmul : embLo 0 (pderivFrac 4 R56) * ((embLo 2 R46)⁻¹ * embLo 3 R46) = 0 := by
      linear_combination h
    have hne : (embLo 2 R46)⁻¹ * embLo 3 R46 ≠ 0 :=
      mul_ne_zero (inv_ne_zero ((map_ne_zero (embLo (K := K) 2)).mpr hR46_ne)) ((map_ne_zero (embLo (K := K) 3)).mpr hR46_ne)
    exact (embLo 0).injective (by rw [map_zero]; exact (mul_eq_zero.mp hmul).resolve_right hne)
  exact ⟨lam, hlam0_ne, heq_x5, heq_x6, heq_x8, heq_x0, htri1, htri2, htri3, hR45_d6, hR46_d5, hR56_d4⟩


end

end IntegrableSystems.CubeType.O2Direct
