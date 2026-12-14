module

public import IntegrableSystems.Classification.O2Direct.ParityRank2SBKPFinish

/-!
# O2-PAR2 Case 3 (`s₀ = 3` ⇒ `sBKP^γ` ⇒ `IrrClass`)

Direct, zero-Singular, zero-ODE proof of Theorem 4.1:
every irreducible, full-support, multi-affine GA parity-rank-2 rule with `IsLowerRank4 d`,
`IsLowerRank4 d.revData`, and `IsPivotRank3 d` is a nonzero scalar multiple of `sBKPγ g`
for some `g ∈ GL₂(K)`, hence lies in `IrrClass`.

## Proof architecture
1. `ratPerm`: lifts any permutation `σ : Fin 8 ≃ Fin 8` to a field automorphism of `RatF (Fin 8) K`
   commuting with `pderivFrac`. Using permutations `loPerm ℓ` agreeing with `evenCubeMap ℓ` on
   `evenSlots`, `omega0At d ℓ = (d.omega0).map (ratPerm (loPerm ℓ))` is invertible for all `ℓ`.
2. Inverting the `3 × 3` matrix `M₀ r a = (omega0At d 0 *ᵥ U_a) r` converts the 3D pivot space `U`
   from `exists_pivot_space_of_lowerRank4` into `V b m = z_b(X (1 + m))` for a single univariate
   rational function `z_b` in `X 4`.
3. Differentiating `(X₀^b) W₀ + z_b(X₄) W₄ + z_b(X₅) W₅ + z_b(X₆) W₆ = 0` three times wrt `X₄`
   gives `(pderivFrac 4)^3 (z_b(X₄)) = 0`, hence `z_b` is a quadratic polynomial (`∈ sl₂(K)`).
4. Commutators give an injective `sl₂(K)` Lie algebra automorphism `L : u ↦ z_u`; `sl2_aut_inner`
   gives `L = sl2Ad g₀`, and twisting slot `0` by `g₀` reduces `(A, B)` to `sl2_inv_even_span_crE1_crE2`.
5. Evaluating the upper-cube equation of `exists_pivot_space_of_lowerRank4` on `V b` yields
   `z_b(X₁) ∂₁ Ψ + z_b(X₂) ∂₂ Ψ + z_b(X₃) ∂₃ Ψ + q_b(X₇) ∂₇ Ψ = 0`, forcing `q_b` quadratic and
   giving a nonzero (by Vandermonde) hence injective `sl₂(K)` automorphism `L₇ = sl2Ad g₇`,
   reducing `(C_p, D)` to `sl2_inv_odd_span_crO1_crO2`.
6. Expanding `P = A C_p - B D = crPencil c11 c12 c21 c22 g₀' g₇'` (`det c ≠ 0`) and applying
   `sBKPγ_of_cr_pencil` yields `P = C κ * sBKPγ g₀'`, hence `IrrClass P`!
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial Matrix
open ParityPencil ConfluentSBKP O2ListLevelTwist O2Thm5Statement

noncomputable section

variable {K : Type*} [Field K]

/-! ## 1. Variable permutations on `RatF (Fin 8) K` -/

def ratPermHom (σ : Fin 8 ≃ Fin 8) : RatF (Fin 8) K →+* RatF (Fin 8) K :=
  IsFractionRing.lift (g := (algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K)).comp (rename σ).toRingHom)
    (toRat_injective.comp (rename_injective σ σ.injective))

private theorem ratPermHom_toRat (σ : Fin 8 ≃ Fin 8) (p : MvPolynomial (Fin 8) K) :
    ratPermHom σ (toRat p) = toRat (rename σ p) :=
  IsFractionRing.lift_algebraMap
    (g := (algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K)).comp (rename σ).toRingHom)
    (toRat_injective.comp (rename_injective σ σ.injective)) p

/-- Lift a variable permutation `σ : Fin 8 ≃ Fin 8` to a ring automorphism of `RatF (Fin 8) K`. -/
def ratPerm (σ : Fin 8 ≃ Fin 8) : RatF (Fin 8) K ≃+* RatF (Fin 8) K where
  toFun := ratPermHom σ
  invFun := ratPermHom σ.symm
  left_inv x := by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 8) K) x
    change ratPermHom σ.symm (ratPermHom σ (toRat a / toRat b)) = toRat a / toRat b
    simp only [map_div₀, ratPermHom_toRat, rename_rename]
    have hid : (σ.symm : Fin 8 → Fin 8) ∘ σ = id := funext σ.symm_apply_apply
    rw [hid, rename_id]; rfl
  right_inv x := by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 8) K) x
    change ratPermHom σ (ratPermHom σ.symm (toRat a / toRat b)) = toRat a / toRat b
    simp only [map_div₀, ratPermHom_toRat, rename_rename]
    have hid : (σ : Fin 8 → Fin 8) ∘ σ.symm = id := funext σ.apply_symm_apply
    rw [hid, rename_id]; rfl
  map_mul' := map_mul (ratPermHom σ)
  map_add' := map_add (ratPermHom σ)

@[simp]
theorem ratPerm_toRat (σ : Fin 8 ≃ Fin 8) (p : MvPolynomial (Fin 8) K) :
    ratPerm σ (toRat p) = toRat (rename σ p) :=
  ratPermHom_toRat σ p

@[simp]
theorem ratPerm_algebraMap (σ : Fin 8 ≃ Fin 8) (c : K) :
    ratPerm σ (algebraMap K (RatF (Fin 8) K) c) = algebraMap K (RatF (Fin 8) K) c := by
  have h : algebraMap K (RatF (Fin 8) K) c = toRat (C c : MvPolynomial (Fin 8) K) := rfl
  rw [h, ratPerm_toRat, rename_C]

theorem ratPerm_symm (σ : Fin 8 ≃ Fin 8) (f : RatF (Fin 8) K) :
    (ratPerm σ).symm f = ratPerm σ.symm f := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 8) K) f
  apply (ratPerm σ).injective
  rw [RingEquiv.apply_symm_apply]
  change toRat a / toRat b = ratPerm σ (ratPerm σ.symm (toRat a / toRat b))
  simp only [map_div₀, ratPerm_toRat, rename_rename]
  have hid : (σ : Fin 8 → Fin 8) ∘ σ.symm = id := by ext k; simp
  rw [hid, rename_id]; rfl

theorem pderivFrac_ratPerm (σ : Fin 8 ≃ Fin 8) (j : Fin 8) (f : RatF (Fin 8) K) :
    pderivFrac j (ratPerm σ f) = ratPerm σ (pderivFrac (σ.symm j) f) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 8) K) f
  change pderivFrac j (ratPerm σ (toRat a / toRat b)) =
    ratPerm σ (pderivFrac (σ.symm j) (toRat a / toRat b))
  simp only [map_div₀, ratPerm_toRat, pderivFrac_div, pderivFrac_toRat, map_sub, map_mul, map_pow]
  have hpd : ∀ p : MvPolynomial (Fin 8) K, pderiv j (rename σ p) = rename σ (pderiv (σ.symm j) p) := by
    intro p
    have h1 := rename_pderiv_of_injective σ.injective (σ.symm j) p
    rw [σ.apply_symm_apply] at h1
    exact h1.symm
  rw [hpd a, hpd b]

/-- Permutations `loPerm ℓ : Fin 8 ≃ Fin 8` agreeing with `evenCubeMap ⟨ℓ, _⟩` on `evenSlots`. -/
def loPermFun : Fin 4 → Fin 8 → Fin 8 :=
  ![![0, 5, 6, 3, 1, 2, 4, 7],
    ![0, 4, 2, 6, 1, 3, 5, 7],
    ![0, 1, 4, 5, 2, 3, 6, 7],
    id]

def loPermInvFun : Fin 4 → Fin 8 → Fin 8 :=
  ![![0, 4, 5, 3, 6, 1, 2, 7],
    ![0, 4, 2, 5, 1, 6, 3, 7],
    ![0, 1, 4, 5, 2, 3, 6, 7],
    id]

def loPerm (ℓ : Fin 4) : Fin 8 ≃ Fin 8 where
  toFun := loPermFun ℓ
  invFun := loPermInvFun ℓ
  left_inv := by intro x; fin_cases ℓ <;> fin_cases x <;> rfl
  right_inv := by intro x; fin_cases ℓ <;> fin_cases x <;> rfl

theorem loPerm_eq_evenCubeMap_of_even (ℓ : Fin 4) {s : Fin 8} (hs : s ∈ evenSlots) :
    loPerm ℓ s = evenCubeMap ⟨ℓ.val, by omega⟩ s := by
  have hs' : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
    have : s ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hs; simp at this; tauto
  rcases hs' with rfl | rfl | rfl | rfl <;> fin_cases ℓ <;> rfl

theorem loPerm_evenSlot3 (ℓ : Fin 4) (k : Fin 3) :
    loPerm ℓ (ParityPencilData.evenSlot3 k) = ⟨1 + (edgeSlot ℓ k).val, by omega⟩ := by
  fin_cases ℓ <;> fin_cases k <;> rfl

theorem omega0At_eq_map_loPerm {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P) (ℓ : Fin 4) :
    omega0At d ℓ = (d.omega0).map (ratPerm (loPerm ℓ)) := by
  have hwr_vars : ∀ r k : Fin 3, (d.wronskCoeff r k).vars ⊆ evenSlots := by
    intro r k
    have ha1 : d.a1.vars ⊆ evenSlots := (vars_pderiv_subset 0 d.A).trans d.hA_vars
    have hb1 : d.b1.vars ⊆ evenSlots := (vars_pderiv_subset 0 d.B).trans d.hB_vars
    have ha0 : d.a0.vars ⊆ evenSlots := fun v hv ↦ d.hA_vars (by
      obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
      simp only [ParityPencilData.a0, mem_support_iff, coeff_evalVarZero] at hm
      split_ifs at hm with hm0
      · exact (mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hm, hmv⟩
      · exact absurd rfl hm)
    have hb0 : d.b0.vars ⊆ evenSlots := fun v hv ↦ d.hB_vars (by
      obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
      simp only [ParityPencilData.b0, mem_support_iff, coeff_evalVarZero] at hm
      split_ifs at hm with hm0
      · exact (mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hm, hmv⟩
      · exact absurd rfl hm)
    classical
    fin_cases r <;> simp only [ParityPencilData.wronskCoeff]
    · exact (vars_sub_subset _).trans (union_subset
        ((vars_mul _ _).trans (union_subset hb0 ((vars_pderiv_subset _ _).trans ha0)))
        ((vars_mul _ _).trans (union_subset ha0 ((vars_pderiv_subset _ _).trans hb0))))
    · exact (vars_sub_subset _).trans (union_subset
        ((vars_sub_subset _).trans (union_subset
          ((vars_add_subset _ _).trans (union_subset
            ((vars_mul _ _).trans (union_subset hb1 ((vars_pderiv_subset _ _).trans ha0)))
            ((vars_mul _ _).trans (union_subset hb0 ((vars_pderiv_subset _ _).trans ha1)))))
          ((vars_mul _ _).trans (union_subset ha1 ((vars_pderiv_subset _ _).trans hb0)))))
        ((vars_mul _ _).trans (union_subset ha0 ((vars_pderiv_subset _ _).trans hb1))))
    · exact (vars_sub_subset _).trans (union_subset
        ((vars_mul _ _).trans (union_subset hb1 ((vars_pderiv_subset _ _).trans ha1)))
        ((vars_mul _ _).trans (union_subset ha1 ((vars_pderiv_subset _ _).trans hb1))))
  have hd_vars : d.delta0.vars ⊆ evenSlots :=
    d.delta0_vars_subset.trans (by decide)
  ext r k
  simp only [omega0At, ParityPencilData.omega0, Matrix.map_apply, map_div₀, map_neg, ratPerm_toRat]
  have h1 : rename (evenCubeMap ⟨ℓ.val, by omega⟩) (d.wronskCoeff r k) =
      rename (loPerm ℓ) (d.wronskCoeff r k) := by
    rw [rename_eq_aeval, rename_eq_aeval]
    exact aeval_congr_vars fun v hv ↦ congrArg MvPolynomial.X (loPerm_eq_evenCubeMap_of_even ℓ (hwr_vars r k hv)).symm
  have h2 : rename (evenCubeMap ⟨ℓ.val, by omega⟩) d.delta0 =
      rename (loPerm ℓ) d.delta0 := by
    rw [rename_eq_aeval, rename_eq_aeval]
    exact aeval_congr_vars fun v hv ↦ congrArg MvPolynomial.X (loPerm_eq_evenCubeMap_of_even ℓ (hd_vars hv)).symm
  rw [h1, h2]

/-! ## 2. Constants and quadratic functions via `pderivFrac` -/

/-- If `∀ j : Fin 8, pderivFrac j f = 0` in `CharZero K`, then `f` is a constant `∈ K`. -/
theorem exists_const_of_pderivFrac_eq_zero_all [CharZero K] {f : RatF (Fin 8) K}
    (hf : ∀ j : Fin 8, pderivFrac j f = 0) :
    ∃ c : K, f = algebraMap K (RatF (Fin 8) K) c := by
  obtain ⟨p, q, hq0, -, hpv, hqv, hfeq⟩ :=
    exists_vars_subset_of_pderivFrac_eq_zero (S := ∅) (fun j _ ↦ hf j)
  have hconst : ∀ r : MvPolynomial (Fin 8) K, r.vars ⊆ ∅ → r = C (r.coeff 0) := fun r hr ↦ by
    ext e; rw [coeff_C]
    by_cases he : e = 0
    · subst he; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm he)]
      by_contra hne
      have ⟨i, hi⟩ : ∃ i : Fin 8, e i ≠ 0 := by
        by_contra hall; push Not at hall; exact he (Finsupp.ext hall)
      exact Finset.notMem_empty i (hr ((mem_vars_iff_mem_support i).mpr
        ⟨e, mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hi⟩))
  have hp_eq := hconst p hpv
  have hq_eq := hconst q hqv
  have hq_ne : q.coeff 0 ≠ 0 := fun h ↦ hq0 (by rw [hq_eq, h, map_zero])
  refine ⟨p.coeff 0 / q.coeff 0, ?_⟩
  rw [hfeq, map_div₀]; conv_lhs => rw [hp_eq, hq_eq]
  rfl

/-- If `f ∈ RatF (Fin 8) K` depends only on slot `v` and `(pderivFrac v)³ f = 0`, then `f` is
a quadratic polynomial in `X v` with coefficients in `K`! -/
theorem exists_quad_of_pderivFrac_cube_eq_zero [CharZero K] (v : Fin 8) {f : RatF (Fin 8) K}
    (hother : ∀ j : Fin 8, j ≠ v → pderivFrac j f = 0)
    (h3 : pderivFrac v (pderivFrac v (pderivFrac v f)) = 0) :
    ∃ c : Fin 3 → K,
      f = algebraMap K (RatF (Fin 8) K) (c 0) +
          algebraMap K (RatF (Fin 8) K) (c 1) * toRat (X v) +
          algebraMap K (RatF (Fin 8) K) (c 2) * toRat (X v) ^ 2 := by
  have hx : pderivFrac v (toRat (X v : MvPolynomial (Fin 8) K)) = 1 := by
    rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]
  have hx_ne : ∀ j : Fin 8, j ≠ v → pderivFrac j (toRat (X v : MvPolynomial (Fin 8) K)) = 0 :=
    fun j hj ↦ by rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hj.symm, toRat_zero]
  -- Step 1: `f''` has all partial derivatives zero ⇒ `f'' = 2 * c₂`.
  obtain ⟨a2, ha2⟩ := exists_const_of_pderivFrac_eq_zero_all (f := pderivFrac v (pderivFrac v f)) fun j ↦ by
    by_cases hj : j = v
    · subst hj; exact h3
    · rw [pderivFrac_comm j v, pderivFrac_comm j v, hother j hj, pderivFrac_zero, pderivFrac_zero]
  -- Step 2: `f' - a₂ * X v` has all partial derivatives zero ⇒ `f' = c₁ + a₂ * X v`.
  obtain ⟨c1, hc1⟩ := exists_const_of_pderivFrac_eq_zero_all
      (f := pderivFrac v f - algebraMap K (RatF (Fin 8) K) a2 * toRat (X v)) fun j ↦ by
    by_cases hj : j = v
    · subst hj; rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_C, hx, ha2]; ring
    · rw [pderivFrac_sub, pderivFrac_comm j v, hother j hj, pderivFrac_zero,
        pderivFrac_mul, pderivFrac_C, hx_ne j hj]; ring
  have hf1 : pderivFrac v f = algebraMap K (RatF (Fin 8) K) c1 +
      algebraMap K (RatF (Fin 8) K) a2 * toRat (X v) := by linear_combination hc1
  -- Step 3: `f - c₁ * X v - (a₂ / 2) * X v²` has all partial derivatives zero ⇒ constant `c₀`!
  let c2 : K := a2 / 2
  have ha2_eq : algebraMap K (RatF (Fin 8) K) a2 = 2 * algebraMap K (RatF (Fin 8) K) c2 := by
    have : a2 = 2 * c2 := by simp [c2]; field_simp
    rw [this, map_mul, map_ofNat]
  obtain ⟨c0, hc0⟩ := exists_const_of_pderivFrac_eq_zero_all
      (f := f - algebraMap K (RatF (Fin 8) K) c1 * toRat (X v) -
        algebraMap K (RatF (Fin 8) K) c2 * toRat (X v) ^ 2) fun j ↦ by
    by_cases hj : j = v
    · subst hj
      rw [pderivFrac_sub, pderivFrac_sub, hf1, pderivFrac_mul, pderivFrac_C, hx,
        pderivFrac_mul, pderivFrac_C, sq, pderivFrac_mul, hx, ha2_eq]
      ring
    · rw [pderivFrac_sub, pderivFrac_sub, hother j hj, pderivFrac_mul, pderivFrac_C, hx_ne j hj,
        pderivFrac_mul, pderivFrac_C, sq, pderivFrac_mul, hx_ne j hj]
      ring
  refine ⟨![c0, c1, c2], ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination hc0

/-- Degree `≤ 2` in `X v` implies `(pderiv v)³ p = 0`. -/
theorem pderiv_cube_eq_zero_of_deg_le_two (v : Fin 8) {p : MvPolynomial (Fin 8) K}
    (hdeg : p.degreeOf v ≤ 2) : pderiv v (pderiv v (pderiv v p)) = 0 := by
  ext (m : Fin 8 →₀ ℕ)
  simp only [coeff_pderiv, MvPolynomial.coeff_zero]
  let n : Fin 8 →₀ ℕ := m + Finsupp.single v 1 + Finsupp.single v 1 + Finsupp.single v 1
  have hge : 3 ≤ n v := by
    simp only [n, Finsupp.add_apply, Finsupp.single_eq_same]; omega
  have hc0 : p.coeff n = 0 := by
    by_contra hne
    have hle : n v ≤ p.degreeOf v :=
      degreeOf_eq_sup v p ▸ Finset.le_sup (f := fun k : Fin 8 →₀ ℕ ↦ k v) (mem_support_iff.mpr hne)
    omega
  rw [show p.coeff (m + Finsupp.single v 1 + Finsupp.single v 1 + Finsupp.single v 1) = 0 from hc0]
  simp

/-! ## 3. Simplicity of `sl₂(K)`: every nonzero Lie homomorphism is injective -/

/-- Over `CharZero K`, any nonzero `sl₂(K)` endomorphism is injective! -/
theorem sl2_hom_injective_of_ne_zero [CharZero K]
    (L : (Fin 3 → K) →ₗ[K] (Fin 3 → K))
    (hbr : ∀ u v : Fin 3 → K, L (sl2Bracket u v) = sl2Bracket (L u) (L v))
    (hne : L ≠ 0) : Function.Injective L := by
  let E : Fin 3 → K := ![1, 0, 0]
  let H : Fin 3 → K := ![0, 1, 0]
  let F : Fin 3 → K := ![0, 0, 1]
  have hEH : sl2Bracket E H = E := by ext i; fin_cases i <;> simp [E, H, sl2Bracket]
  have hEF : sl2Bracket E F = (2 : K) • H := by ext i; fin_cases i <;> simp [E, F, H, sl2Bracket]
  have hHF : sl2Bracket H F = F := by ext i; fin_cases i <;> simp [H, F, sl2Bracket]
  have hbr_zero_l : ∀ u : Fin 3 → K, sl2Bracket 0 u = 0 := fun u ↦ by
    ext i; fin_cases i <;> simp [sl2Bracket]
  have hbr_zero_r : ∀ u : Fin 3 → K, sl2Bracket u 0 = 0 := fun u ↦ by
    ext i; fin_cases i <;> simp [sl2Bracket]
  have hker_ideal : ∀ u v : Fin 3 → K, L u = 0 → L (sl2Bracket u v) = 0 := fun u v hu ↦ by
    rw [hbr, hu, hbr_zero_l]
  have hker_ideal' : ∀ u v : Fin 3 → K, L v = 0 → L (sl2Bracket u v) = 0 := fun u v hv ↦ by
    rw [hbr, hv, hbr_zero_r]
  have hE0_imp : L E = 0 → L = 0 := fun hE0 ↦ by
    have hH0 : L H = 0 := by
      have h1 := hker_ideal E F hE0
      rw [hEF, map_smul] at h1
      exact (smul_eq_zero.mp h1).resolve_left (by norm_num)
    have hF0 : L F = 0 := by simpa [hHF] using hker_ideal H F hH0
    apply LinearMap.ext; intro u
    have hu : u = u 0 • E + u 1 • H + u 2 • F := by ext i; fin_cases i <;> simp [E, H, F]
    rw [hu, map_add, map_add, map_smul, map_smul, map_smul, hE0, hH0, hF0]; simp
  have hF0_imp : L F = 0 → L = 0 := fun hF0 ↦ by
    have hH0 : L H = 0 := by
      have h1 := hker_ideal' E F hF0
      rw [hEF, map_smul] at h1
      exact (smul_eq_zero.mp h1).resolve_left (by norm_num)
    exact hE0_imp (by simpa [hEH] using hker_ideal' E H hH0)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  -- Compute `[E, [E, u]] = 2 u₂ • E`!
  have hEEu : sl2Bracket E (sl2Bracket E u) = (2 * u 2) • E := by
    ext i; fin_cases i <;> simp [E, sl2Bracket] <;> ring
  have hu2 : u 2 = 0 := by
    have h1 := hker_ideal' E (sl2Bracket E u) (hker_ideal' E u hu)
    rw [hEEu, map_smul] at h1
    rcases smul_eq_zero.mp h1 with h | h
    · exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    · exact absurd (hE0_imp h) hne
  -- Similarly `[F, [F, u]] = 2 u₀ • F`!
  have hFFu : sl2Bracket F (sl2Bracket F u) = (2 * u 0) • F := by
    ext i; fin_cases i <;> simp [F, sl2Bracket] <;> ring
  have hu0 : u 0 = 0 := by
    have h1 := hker_ideal' F (sl2Bracket F u) (hker_ideal' F u hu)
    rw [hFFu, map_smul] at h1
    rcases smul_eq_zero.mp h1 with h | h
    · exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    · exact absurd (hF0_imp h) hne
  -- Now `u = u 1 • H`, so `[E, u] = u 1 • E` ⇒ `u 1 = 0`!
  have hEu : sl2Bracket E u = u 1 • E := by
    ext i; fin_cases i <;> simp [E, sl2Bracket, hu0, hu2]
  have hu1 : u 1 = 0 := by
    have h1 := hker_ideal' E u hu
    rw [hEu, map_smul] at h1
    rcases smul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd (hE0_imp h) hne
  ext i; fin_cases i <;> simp [hu0, hu1, hu2]

/-! ## 4. Commutator of diagonal quadratic derivations -/

/-- Evaluate a quadratic vector `u : Fin 3 → K` at `toRat (X s)` in `RatF (Fin 8) K`. -/
def quadAt (u : Fin 3 → K) (s : Fin 8) : RatF (Fin 8) K :=
  algebraMap K (RatF (Fin 8) K) (u 0) +
  algebraMap K (RatF (Fin 8) K) (u 1) * toRat (X s) +
  algebraMap K (RatF (Fin 8) K) (u 2) * toRat (X s) ^ 2

theorem pderivFrac_quadAt_self (u : Fin 3 → K) (s : Fin 8) :
    pderivFrac s (quadAt u s) =
      algebraMap K (RatF (Fin 8) K) (u 1) +
      2 * algebraMap K (RatF (Fin 8) K) (u 2) * toRat (X s) := by
  have hx : pderivFrac s (toRat (X s : MvPolynomial (Fin 8) K)) = 1 := by
    rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]
  simp only [quadAt, pderivFrac_add, pderivFrac_mul, pderivFrac_C, sq, hx]
  ring

theorem pderivFrac_quadAt_ne (u : Fin 3 → K) {s j : Fin 8} (hjs : j ≠ s) :
    pderivFrac j (quadAt u s) = 0 := by
  have hx : pderivFrac j (toRat (X s : MvPolynomial (Fin 8) K)) = 0 := by
    rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hjs.symm, toRat_zero]
  simp only [quadAt, pderivFrac_add, pderivFrac_mul, pderivFrac_C, sq, hx]
  ring

theorem quadAt_bracket (u v : Fin 3 → K) (s : Fin 8) :
    quadAt u s * pderivFrac s (quadAt v s) - quadAt v s * pderivFrac s (quadAt u s) =
      quadAt (sl2Bracket u v) s := by
  rw [pderivFrac_quadAt_self, pderivFrac_quadAt_self]
  simp only [quadAt, sl2Bracket, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_sub, map_mul, map_ofNat]
  ring

/-- Commutator of two diagonal quadratic derivations `∑_{s ∈ S} quadAt (u s) s * ∂_s`! -/
theorem diag_quad_commutator (S : Finset (Fin 8)) (u v : Fin 8 → Fin 3 → K) (f : RatF (Fin 8) K) :
    (∑ s ∈ S, quadAt (u s) s * pderivFrac s (∑ t ∈ S, quadAt (v t) t * pderivFrac t f)) -
    (∑ s ∈ S, quadAt (v s) s * pderivFrac s (∑ t ∈ S, quadAt (u t) t * pderivFrac t f)) =
    ∑ s ∈ S, quadAt (sl2Bracket (u s) (v s)) s * pderivFrac s f := by
  -- Expand each double sum into diagonal `(t = s)` + off-diagonal symmetric second-derivative terms!
  have hexp : ∀ (a b : Fin 8 → Fin 3 → K),
      ∑ s ∈ S, quadAt (a s) s * pderivFrac s (∑ t ∈ S, quadAt (b t) t * pderivFrac t f) =
      (∑ s ∈ S, quadAt (a s) s * pderivFrac s (quadAt (b s) s) * pderivFrac s f) +
      ∑ s ∈ S, ∑ t ∈ S, quadAt (a s) s * quadAt (b t) t * pderivFrac s (pderivFrac t f) := by
    intro a b
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [pderivFrac_sum, pderivFrac_mul, Finset.mul_sum, mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single s]
      · ring
      · intro t _ hts; rw [pderivFrac_quadAt_ne (b t) (Ne.symm hts), zero_mul, mul_zero]
      · intro h; exact absurd hs h
    · refine Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hexp u v, hexp v u]
  -- The double sums cancel by `Finset.sum_comm` and `pderivFrac_comm`!
  have hsym : ∑ s ∈ S, ∑ t ∈ S, quadAt (v s) s * quadAt (u t) t * pderivFrac s (pderivFrac t f) =
      ∑ s ∈ S, ∑ t ∈ S, quadAt (u s) s * quadAt (v t) t * pderivFrac s (pderivFrac t f) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [pderivFrac_comm t s f]; ring
  rw [hsym]
  have hsub : ∀ x y z : RatF (Fin 8) K, (x + z) - (y + z) = x - y := fun _ _ _ ↦ by ring
  rw [hsub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← quadAt_bracket (u s) (v s) s]; ring

/-! ## 5. Twisting slot `0` (resp. slot `7`) by `g ∈ SL₂(K)` -/

/-- Untwist a multi-affine polynomial `F` on `evenSlots` at slot `0` by `g = (p, q, r, s)`
(`X₀ ↦ (p Y₀ - q) / (s - r Y₀)` cleared by `(s - r Y₀)`):
`twistSlot0 g F = (C p * X 0 - C q) * pderiv 0 F + (C s - C r * X 0) * evalVarZero 0 F`. -/
def twistSlot0 (g : K × K × K × K) (F : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  (C g.1 * X 0 - C g.2.1) * pderiv 0 F + (C g.2.2.2 - C g.2.2.1 * X 0) * evalVarZero 0 F

/-- Untwist a multi-affine polynomial `F` on `oddSlots` at slot `7` by `g = (p, q, r, s)`
(`X₇ ↦ (s Y₇ + q) / (r Y₇ + p)` cleared by `(r Y₇ + p)`):
`twistSlot7 g F = (C s * X 7 + C q) * pderiv 7 F + (C r * X 7 + C p) * evalVarZero 7 F`. -/
def twistSlot7 (g : K × K × K × K) (F : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  (C g.2.2.2 * X 7 + C g.2.1) * pderiv 7 F + (C g.2.2.1 * X 7 + C g.1) * evalVarZero 7 F

private theorem degreeOf_eq_zero_of_notMem_vars {v : Fin 8} {F : MvPolynomial (Fin 8) K}
    (hv : v ∉ F.vars) : F.degreeOf v = 0 := by
  by_contra hne; exact hv (mem_vars_iff_degreeOf_ne_zero.mpr hne)

private theorem degreeOf_pderiv_le_local (v s : Fin 8) (F : MvPolynomial (Fin 8) K) :
    (pderiv s F).degreeOf v ≤ F.degreeOf v := by
  rw [degreeOf_eq_sup, degreeOf_eq_sup]
  refine Finset.sup_le fun (m : Fin 8 →₀ ℕ) hm ↦ ?_
  rw [mem_support_iff, coeff_pderiv] at hm
  have hc : F.coeff (m + Finsupp.single s 1) ≠ 0 := fun h ↦ hm (by simp [h])
  have hle : (m + Finsupp.single s 1 : Fin 8 →₀ ℕ) v ≤ F.support.sup fun n ↦ n v :=
    Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v) (mem_support_iff.mpr hc)
  have hmv : m v ≤ (m + Finsupp.single s 1 : Fin 8 →₀ ℕ) v := by simp [Finsupp.add_apply]
  exact hmv.trans hle

private theorem polyMA_twistSlot0 {g : K × K × K × K} {F : MvPolynomial (Fin 8) K} (hMA : PolyMA F) :
    PolyMA (twistSlot0 g F) := by
  intro v
  have h1 : (pderiv 0 F).degreeOf v ≤ if v = 0 then 0 else 1 := by
    by_cases hv : v = 0
    · subst hv; simp [degreeOf_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_deg_le_one (hMA 0))]
    · simp only [hv, ↓reduceIte]
      exact (degreeOf_pderiv_le_local v 0 F).trans (hMA v)
  have h2 : (evalVarZero 0 F).degreeOf v ≤ if v = 0 then 0 else 1 := by
    by_cases hv : v = 0
    · subst hv; simp [degreeOf_eq_zero_of_notMem_vars (notMem_vars_evalVarZero 0 F)]
    · simp only [hv, ↓reduceIte]
      have hle : (evalVarZero 0 F).degreeOf v ≤ F.degreeOf v := by
        rw [degreeOf_eq_sup, degreeOf_eq_sup]
        refine Finset.sup_le fun m hm ↦ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v) ?_
        rw [mem_support_iff, coeff_evalVarZero] at hm
        split_ifs at hm with h0
        · exact mem_support_iff.mpr hm
        · exact absurd rfl hm
      exact hle.trans (hMA v)
  have hl1 : (C g.1 * X 0 - C g.2.1 : MvPolynomial (Fin 8) K).degreeOf v ≤ if v = 0 then 1 else 0 :=
    (degreeOf_sub_le v _ _).trans (max_le ((degreeOf_C_mul_le _ _ _).trans (by rw [degreeOf_X])) (by simp))
  have hl2 : (C g.2.2.2 - C g.2.2.1 * X 0 : MvPolynomial (Fin 8) K).degreeOf v ≤ if v = 0 then 1 else 0 :=
    (degreeOf_sub_le v _ _).trans (max_le (by simp) ((degreeOf_C_mul_le _ _ _).trans (by rw [degreeOf_X])))
  refine (degreeOf_add_le v _ _).trans (max_le
    ((degreeOf_mul_le v _ _).trans (by split_ifs at h1 hl1 <;> omega))
    ((degreeOf_mul_le v _ _).trans (by split_ifs at h2 hl2 <;> omega)))

private theorem vars_twistSlot0 {g : K × K × K × K} {F : MvPolynomial (Fin 8) K}
    (hF : F.vars ⊆ evenSlots) : (twistSlot0 g F).vars ⊆ evenSlots := by
  classical
  have h1 : (pderiv 0 F).vars ⊆ evenSlots := (vars_pderiv_subset 0 F).trans hF
  have h2 : (evalVarZero 0 F).vars ⊆ evenSlots := fun v hv ↦ hF (by
    obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
    simp only [mem_support_iff, coeff_evalVarZero] at hm
    split_ifs at hm with h0
    · exact (mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hm, hmv⟩
    · exact absurd rfl hm)
  refine (vars_add_subset _ _).trans (union_subset
    ((vars_mul _ _).trans (union_subset ((vars_sub_subset _).trans (union_subset
      ((vars_mul _ _).trans (by simp [evenSlots])) (by simp))) h1))
    ((vars_mul _ _).trans (union_subset ((vars_sub_subset _).trans (union_subset
      (by simp) ((vars_mul _ _).trans (by simp [evenSlots])))) h2)))

private theorem twistSlot0_inv {g : K × K × K × K} (hg : gdet g = 1) {F : MvPolynomial (Fin 8) K}
    (hMA : PolyMA F) :
    twistSlot0 (g.2.2.2, -g.2.1, -g.2.2.1, g.1) (twistSlot0 g F) = F := by
  have hF := eq_pderiv_mul_X_add_of_deg_le_one (hMA 0)
  have hp0 : pderiv 0 (twistSlot0 g F) = C g.1 * pderiv 0 F - C g.2.2.1 * evalVarZero 0 F := by
    have hd1 : pderiv 0 (pderiv 0 F) = 0 :=
      pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_deg_le_one (hMA 0))
    have hd2 : pderiv 0 (evalVarZero 0 F) = 0 :=
      pderiv_eq_zero_of_notMem_vars (notMem_vars_evalVarZero 0 F)
    simp only [twistSlot0, map_add, map_sub, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X,
      Pi.single_eq_same, hd1, hd2, mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one]
    ring
  have hev0 : evalVarZero 0 (twistSlot0 g F) = -C g.2.1 * pderiv 0 F + C g.2.2.2 * evalVarZero 0 F := by
    have h1 := eq_pderiv_mul_X_add_of_deg_le_one (polyMA_twistSlot0 (g := g) hMA 0)
    rw [hp0] at h1
    have : twistSlot0 g F - (C g.1 * pderiv 0 F - C g.2.2.1 * evalVarZero 0 F) * X 0 =
        evalVarZero 0 (twistSlot0 g F) := by linear_combination h1
    rw [← this, twistSlot0]; ring
  rw [twistSlot0, hp0, hev0]
  have hdet : C (g.1 * g.2.2.2 - g.2.1 * g.2.2.1) = (1 : MvPolynomial (Fin 8) K) := by
    change C (gdet g) = 1; rw [hg, map_one]
  calc (C g.2.2.2 * X 0 - C (-g.2.1)) * (C g.1 * pderiv 0 F - C g.2.2.1 * evalVarZero 0 F) +
        (C g.1 - C (-g.2.2.1) * X 0) * (-C g.2.1 * pderiv 0 F + C g.2.2.2 * evalVarZero 0 F)
      = C (g.1 * g.2.2.2 - g.2.1 * g.2.2.1) * (pderiv 0 F * X 0 + evalVarZero 0 F) := by
        simp only [map_neg, map_sub, map_mul]; ring
    _ = F := by rw [hdet, one_mul, ← hF]

private theorem polyMA_twistSlot7 {g : K × K × K × K} {F : MvPolynomial (Fin 8) K} (hMA : PolyMA F) :
    PolyMA (twistSlot7 g F) := by
  intro v
  have h1 : (pderiv 7 F).degreeOf v ≤ if v = 7 then 0 else 1 := by
    by_cases hv : v = 7
    · subst hv; simp [degreeOf_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_deg_le_one (hMA 7))]
    · simp only [hv, ↓reduceIte]
      exact (degreeOf_pderiv_le_local v 7 F).trans (hMA v)
  have h2 : (evalVarZero 7 F).degreeOf v ≤ if v = 7 then 0 else 1 := by
    by_cases hv : v = 7
    · subst hv; simp [degreeOf_eq_zero_of_notMem_vars (notMem_vars_evalVarZero 7 F)]
    · simp only [hv, ↓reduceIte]
      have hle : (evalVarZero 7 F).degreeOf v ≤ F.degreeOf v := by
        rw [degreeOf_eq_sup, degreeOf_eq_sup]
        refine Finset.sup_le fun m hm ↦ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v) ?_
        rw [mem_support_iff, coeff_evalVarZero] at hm
        split_ifs at hm with h0
        · exact mem_support_iff.mpr hm
        · exact absurd rfl hm
      exact hle.trans (hMA v)
  have hl1 : (C g.2.2.2 * X 7 + C g.2.1 : MvPolynomial (Fin 8) K).degreeOf v ≤ if v = 7 then 1 else 0 :=
    (degreeOf_add_le v _ _).trans (max_le ((degreeOf_C_mul_le _ _ _).trans (by rw [degreeOf_X])) (by simp))
  have hl2 : (C g.2.2.1 * X 7 + C g.1 : MvPolynomial (Fin 8) K).degreeOf v ≤ if v = 7 then 1 else 0 :=
    (degreeOf_add_le v _ _).trans (max_le ((degreeOf_C_mul_le _ _ _).trans (by rw [degreeOf_X])) (by simp))
  refine (degreeOf_add_le v _ _).trans (max_le
    ((degreeOf_mul_le v _ _).trans (by split_ifs at h1 hl1 <;> omega))
    ((degreeOf_mul_le v _ _).trans (by split_ifs at h2 hl2 <;> omega)))

private theorem vars_twistSlot7 {g : K × K × K × K} {F : MvPolynomial (Fin 8) K}
    (hF : F.vars ⊆ oddSlots) : (twistSlot7 g F).vars ⊆ oddSlots := by
  classical
  have h1 : (pderiv 7 F).vars ⊆ oddSlots := (vars_pderiv_subset 7 F).trans hF
  have h2 : (evalVarZero 7 F).vars ⊆ oddSlots := fun v hv ↦ hF (by
    obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
    simp only [mem_support_iff, coeff_evalVarZero] at hm
    split_ifs at hm with h0
    · exact (mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hm, hmv⟩
    · exact absurd rfl hm)
  refine (vars_add_subset _ _).trans (union_subset
    ((vars_mul _ _).trans (union_subset ((vars_add_subset _ _).trans (union_subset
      ((vars_mul _ _).trans (by simp [oddSlots])) (by simp))) h1))
    ((vars_mul _ _).trans (union_subset ((vars_add_subset _ _).trans (union_subset
      ((vars_mul _ _).trans (by simp [oddSlots])) (by simp))) h2)))

private theorem twistSlot7_inv {g : K × K × K × K} (hg : gdet g = 1) {F : MvPolynomial (Fin 8) K}
    (hMA : PolyMA F) :
    twistSlot7 (g.2.2.2, -g.2.1, -g.2.2.1, g.1) (twistSlot7 g F) = F := by
  have hF := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
  have hp7 : pderiv 7 (twistSlot7 g F) = C g.2.2.2 * pderiv 7 F + C g.2.2.1 * evalVarZero 7 F := by
    have hd1 : pderiv 7 (pderiv 7 F) = 0 :=
      pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_deg_le_one (hMA 7))
    have hd2 : pderiv 7 (evalVarZero 7 F) = 0 :=
      pderiv_eq_zero_of_notMem_vars (notMem_vars_evalVarZero 7 F)
    simp only [twistSlot7, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X,
      Pi.single_eq_same, hd1, hd2, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    ring
  have hev7 : evalVarZero 7 (twistSlot7 g F) = C g.2.1 * pderiv 7 F + C g.1 * evalVarZero 7 F := by
    have h1 := eq_pderiv_mul_X_add_of_deg_le_one (polyMA_twistSlot7 (g := g) hMA 7)
    rw [hp7] at h1
    have : twistSlot7 g F - (C g.2.2.2 * pderiv 7 F + C g.2.2.1 * evalVarZero 7 F) * X 7 =
        evalVarZero 7 (twistSlot7 g F) := by linear_combination h1
    rw [← this, twistSlot7]; ring
  rw [twistSlot7, hp7, hev7]
  have hdet : C (g.1 * g.2.2.2 - g.2.1 * g.2.2.1) = (1 : MvPolynomial (Fin 8) K) := by
    change C (gdet g) = 1; rw [hg, map_one]
  calc (C g.1 * X 7 + C (-g.2.1)) * (C g.2.2.2 * pderiv 7 F + C g.2.2.1 * evalVarZero 7 F) +
        (C (-g.2.2.1) * X 7 + C g.2.2.2) * (C g.2.1 * pderiv 7 F + C g.1 * evalVarZero 7 F)
      = C (g.1 * g.2.2.2 - g.2.1 * g.2.2.1) * (pderiv 7 F * X 7 + evalVarZero 7 F) := by
        simp only [map_neg, map_sub, map_mul]; ring
    _ = F := by rw [hdet, one_mul, ← hF]

/-- Untwisting `crE1, crE2` at slot `0` produces `crE1Twist, crE2Twist`! -/
private theorem twistSlot0_crE1 (g : K × K × K × K) :
    twistSlot0 (g.2.2.2, -g.2.1, -g.2.2.1, g.1) (crE1 : MvPolynomial (Fin 8) K) =
      crE1Twist (g.1, -g.2.1, -g.2.2.1, g.2.2.2) := by
  have hp : pderiv 0 (crE1 : MvPolynomial (Fin 8) K) = X 5 - X 6 := by
    simp [crE1, Derivation.leibniz, pderiv_X, Pi.single_apply]
  have he : evalVarZero 0 (crE1 : MvPolynomial (Fin 8) K) = -X 4 * (X 5 - X 6) := by
    have h1 := eq_pderiv_mul_X_add_of_deg_le_one (show (crE1 : MvPolynomial (Fin 8) K).degreeOf 0 ≤ 1 by
      refine (degreeOf_mul_le 0 _ _).trans ?_
      have h1 : (X 0 - X 4 : MvPolynomial (Fin 8) K).degreeOf 0 ≤ 1 :=
        (degreeOf_sub_le 0 _ _).trans (max_le (by simp [degreeOf_X]) (by simp [degreeOf_X]))
      have h2 : (X 5 - X 6 : MvPolynomial (Fin 8) K).degreeOf 0 ≤ 0 :=
        (degreeOf_sub_le 0 _ _).trans (max_le (by simp [degreeOf_X]) (by simp [degreeOf_X]))
      omega)
    rw [hp] at h1; rw [crE1] at h1 ⊢; linear_combination -h1
  rw [twistSlot0, hp, he, crE1Twist]; simp only [map_neg]; ring

private theorem twistSlot0_crE2 (g : K × K × K × K) :
    twistSlot0 (g.2.2.2, -g.2.1, -g.2.2.1, g.1) (crE2 : MvPolynomial (Fin 8) K) =
      crE2Twist (g.1, -g.2.1, -g.2.2.1, g.2.2.2) := by
  have hp : pderiv 0 (crE2 : MvPolynomial (Fin 8) K) = X 4 - X 6 := by
    simp [crE2, Derivation.leibniz, pderiv_X, Pi.single_apply]
  have he : evalVarZero 0 (crE2 : MvPolynomial (Fin 8) K) = -X 5 * (X 4 - X 6) := by
    have h1 := eq_pderiv_mul_X_add_of_deg_le_one (show (crE2 : MvPolynomial (Fin 8) K).degreeOf 0 ≤ 1 by
      refine (degreeOf_mul_le 0 _ _).trans ?_
      have h1 : (X 0 - X 5 : MvPolynomial (Fin 8) K).degreeOf 0 ≤ 1 :=
        (degreeOf_sub_le 0 _ _).trans (max_le (by simp [degreeOf_X]) (by simp [degreeOf_X]))
      have h2 : (X 4 - X 6 : MvPolynomial (Fin 8) K).degreeOf 0 ≤ 0 :=
        (degreeOf_sub_le 0 _ _).trans (max_le (by simp [degreeOf_X]) (by simp [degreeOf_X]))
      omega)
    rw [hp] at h1; rw [crE2] at h1 ⊢; linear_combination -h1
  rw [twistSlot0, hp, he, crE2Twist]; simp only [map_neg]; ring

private theorem twistSlot7_crO1 (g : K × K × K × K) :
    twistSlot7 (g.2.2.2, -g.2.1, -g.2.2.1, g.1) (crO1 : MvPolynomial (Fin 8) K) =
      crO1Twist (g.1, -g.2.1, -g.2.2.1, g.2.2.2) := by
  have hp : pderiv 7 (crO1 : MvPolynomial (Fin 8) K) = -(X 1 - X 2) := by
    simp [crO1, Derivation.leibniz, pderiv_X, Pi.single_apply]
  have he : evalVarZero 7 (crO1 : MvPolynomial (Fin 8) K) = (X 1 - X 2) * X 3 := by
    have h1 := eq_pderiv_mul_X_add_of_deg_le_one (show (crO1 : MvPolynomial (Fin 8) K).degreeOf 7 ≤ 1 by
      refine (degreeOf_mul_le 7 _ _).trans ?_
      have h1 : (X 1 - X 2 : MvPolynomial (Fin 8) K).degreeOf 7 ≤ 0 :=
        (degreeOf_sub_le 7 _ _).trans (max_le (by simp [degreeOf_X]) (by simp [degreeOf_X]))
      have h2 : (X 3 - X 7 : MvPolynomial (Fin 8) K).degreeOf 7 ≤ 1 :=
        (degreeOf_sub_le 7 _ _).trans (max_le (by simp [degreeOf_X]) (by simp [degreeOf_X]))
      omega)
    rw [hp] at h1; rw [crO1] at h1 ⊢; linear_combination -h1
  rw [twistSlot7, hp, he, crO1Twist]; simp only [map_neg]; ring

private theorem twistSlot7_crO2 (g : K × K × K × K) :
    twistSlot7 (g.2.2.2, -g.2.1, -g.2.2.1, g.1) (crO2 : MvPolynomial (Fin 8) K) =
      crO2Twist (g.1, -g.2.1, -g.2.2.1, g.2.2.2) := by
  have hp : pderiv 7 (crO2 : MvPolynomial (Fin 8) K) = -(X 1 - X 3) := by
    simp [crO2, Derivation.leibniz, pderiv_X, Pi.single_apply]
  have he : evalVarZero 7 (crO2 : MvPolynomial (Fin 8) K) = (X 1 - X 3) * X 2 := by
    have h1 := eq_pderiv_mul_X_add_of_deg_le_one (show (crO2 : MvPolynomial (Fin 8) K).degreeOf 7 ≤ 1 by
      refine (degreeOf_mul_le 7 _ _).trans ?_
      have h1 : (X 1 - X 3 : MvPolynomial (Fin 8) K).degreeOf 7 ≤ 0 :=
        (degreeOf_sub_le 7 _ _).trans (max_le (by simp [degreeOf_X]) (by simp [degreeOf_X]))
      have h2 : (X 2 - X 7 : MvPolynomial (Fin 8) K).degreeOf 7 ≤ 1 :=
        (degreeOf_sub_le 7 _ _).trans (max_le (by simp [degreeOf_X]) (by simp [degreeOf_X]))
      omega)
    rw [hp] at h1; rw [crO2] at h1 ⊢; linear_combination -h1
  rw [twistSlot7, hp, he, crO2Twist]; simp only [map_neg]; ring

/-- Exact Wronskian transformation under `twistSlot0 g`:
`W_s(twistSlot0 g A, twistSlot0 g B)` evaluated at `X₀ = Y₀` equals the twisted Wronskian of `(A, B)`! -/
private theorem twisted_sl2_even_span [CharZero K] {A B : MvPolynomial (Fin 8) K}
    (hA_MA : PolyMA A) (hB_MA : PolyMA B)
    (hA_vars : A.vars ⊆ evenSlots) (hB_vars : B.vars ⊆ evenSlots)
    (hcop : IsRelPrime A B) (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (hdep : ∀ s ∈ evenSlots, B * pderiv s A - A * pderiv s B ≠ 0)
    {g : K × K × K × K} (hg : gdet g = 1)
    (hinv : ∀ u : Fin 3 → K,
      quadAt u 0 * pderivFrac 0 (toRat A / toRat B) +
      ∑ k : Fin 3, quadAt (sl2Ad g u) (ParityPencilData.evenSlot3 k) *
        pderivFrac (ParityPencilData.evenSlot3 k) (toRat A / toRat B) = 0) :
    let g0 : K × K × K × K := (g.1, -g.2.1, -g.2.2.1, g.2.2.2)
    (∃ α β : K, A = C α * crE1Twist g0 + C β * crE2Twist g0) ∧
    (∃ α β : K, B = C α * crE1Twist g0 + C β * crE2Twist g0) := by
  intro g0
  let A' := twistSlot0 g A
  let B' := twistSlot0 g B
  have hA'_MA : PolyMA A' := polyMA_twistSlot0 hA_MA
  have hB'_MA : PolyMA B' := polyMA_twistSlot0 hB_MA
  have hA'_vars : A'.vars ⊆ evenSlots := vars_twistSlot0 hA_vars
  have hB'_vars : B'.vars ⊆ evenSlots := vars_twistSlot0 hB_vars
  have hg_inv : gdet (g.2.2.2, -g.2.1, -g.2.2.1, g.1) = 1 := by
    simp only [gdet] at hg ⊢; linear_combination hg
  -- `twistSlot0` preserves coprimality and nonvanishing (it is invertible on `PolyMA` polynomials,
  -- and respects divisibility by any `d` with `d ∣ A', B'`, wait: any factor of `A'` has `PolyMA`!).
  have hA'0 : A' ≠ 0 := fun h ↦ hA0 (by
    have := twistSlot0_inv hg hA_MA; rw [show twistSlot0 g A = 0 from h] at this
    simp only [twistSlot0, map_zero, evalVarZero, mul_zero, add_zero] at this; exact this.symm)
  have hB'0 : B' ≠ 0 := fun h ↦ hB0 (by
    have := twistSlot0_inv hg hB_MA; rw [show twistSlot0 g B = 0 from h] at this
    simp only [twistSlot0, map_zero, evalVarZero, mul_zero, add_zero] at this; exact this.symm)
  -- Rational substitution `ψ : MvPolynomial (Fin 8) K →ₐ[K] RatF (Fin 8) K` sending `X 0 ↦ (p X 0 - q) / (s - r X 0)`!
  let K8 := algebraMap K (RatF (Fin 8) K)
  let den0 : MvPolynomial (Fin 8) K := C g.2.2.2 - C g.2.2.1 * X 0
  have hden0_ne : den0 ≠ 0 := fun h0 ↦ by
    have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) h0
    have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (1 : K))) h0
    simp [den0] at e0 e1
    have hr : g.2.2.1 = 0 := by linear_combination e0 - e1
    have : gdet g = 0 := by simp [gdet, e0, hr]
    exact one_ne_zero (hg.symm.trans this)
  let x0sub : RatF (Fin 8) K := (K8 g.1 * toRat (X 0) - K8 g.2.1) / toRat den0
  let sub0 : Fin 8 → RatF (Fin 8) K := fun i ↦ if i = 0 then x0sub else toRat (X i)
  have hpd_den0_ne : ∀ c : Fin 8, c ≠ 0 → pderiv c den0 = 0 := fun c hc ↦ by
    simp [den0, Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_eq_of_ne hc.symm]
  have hsub0_inj : Function.Injective (aeval sub0 : MvPolynomial (Fin 8) K → RatF (Fin 8) K) := by
    refine aeval_injective_of_jac_det_ne_zero sub0 id ?_
    let M : Matrix (Fin 8) (Fin 8) (RatF (Fin 8) K) := Matrix.of fun r c ↦ pderivFrac c (sub0 r)
    have hdiag : ∀ r c : Fin 8, r ≠ c → M r c = 0 := fun r c hrc ↦ by
      simp only [M, Matrix.of_apply, sub0]
      split_ifs with hr
      · subst hr
        have hc0 : c ≠ 0 := hrc.symm
        simp only [x0sub, K8, pderivFrac_div, pderivFrac_sub, pderivFrac_mul, pderivFrac_C,
          pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hc0.symm, hpd_den0_ne c hc0,
          toRat_zero]
        ring
      · rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hrc, toRat_zero]
    have htri : M.BlockTriangular id := fun r c hlt ↦ hdiag r c (ne_of_gt hlt)
    change M.det ≠ 0
    rw [Matrix.det_of_upperTriangular htri]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    simp only [M, Matrix.of_apply, sub0]
    split_ifs with hi
    · subst hi
      have hden_ne : toRat den0 ≠ 0 := toRat_ne_zero_iff.mpr hden0_ne
      have hd : pderivFrac 0 x0sub = 1 / toRat den0 ^ 2 := by
        simp only [x0sub, K8, pderivFrac_div, pderivFrac_sub, pderivFrac_mul, pderivFrac_C,
          pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, toRat_zero,
          show pderiv 0 den0 = -C g.2.2.1 by simp [den0, Derivation.leibniz, pderiv_C, pderiv_X],
          map_neg, show ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K _ c from fun _ ↦ rfl]
        have hdet1 : algebraMap K (RatF (Fin 8) K) g.1 * algebraMap K _ g.2.2.2 -
            algebraMap K _ g.2.1 * algebraMap K _ g.2.2.1 = 1 := by
          rw [← map_mul, ← map_mul, ← map_sub]; change algebraMap K _ (gdet g) = 1; rw [hg, map_one]
        have hden_exp : toRat den0 = algebraMap K (RatF (Fin 8) K) g.2.2.2 - algebraMap K _ g.2.2.1 * toRat (X 0) := by
          simp only [den0, toRat_sub, toRat_mul]; rfl
        field_simp [hden_ne]
        rw [hden_exp]; linear_combination hdet1
      rw [hd]; exact div_ne_zero one_ne_zero (pow_ne_zero 2 hden_ne)
    · rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]; exact one_ne_zero
  -- Key identity: `aeval sub0 F = toRat (twistSlot0 g F) / toRat den0` for ANY `PolyMA F`!
  have haeval_tw : ∀ F : MvPolynomial (Fin 8) K, PolyMA F →
      aeval sub0 F = toRat (twistSlot0 g F) / toRat den0 := fun F hF ↦ by
    have hdec := eq_pderiv_mul_X_add_of_deg_le_one (hF 0)
    have hpd0 : aeval sub0 (pderiv 0 F) = toRat (pderiv 0 F) := by
      have h1 : aeval sub0 (pderiv 0 F) = aeval (fun i : Fin 8 ↦ toRat (X i)) (pderiv 0 F) :=
        aeval_congr_vars fun v hv ↦ by
          have hv0 : v ≠ 0 := fun h ↦ notMem_vars_pderiv_of_deg_le_one (hF 0) (h ▸ hv)
          simp [sub0, hv0]
      rw [h1]
      clear h1; induction pderiv 0 F using MvPolynomial.induction_on with
      | C a => simp [aeval_C]; rfl
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i ih => simp [map_mul, ih]
    have hev0 : aeval sub0 (evalVarZero 0 F) = toRat (evalVarZero 0 F) := by
      have h1 : aeval sub0 (evalVarZero 0 F) = aeval (fun i : Fin 8 ↦ toRat (X i)) (evalVarZero 0 F) :=
        aeval_congr_vars fun v hv ↦ by
          have hv0 : v ≠ 0 := fun h ↦ notMem_vars_evalVarZero 0 F (h ▸ hv)
          simp [sub0, hv0]
      rw [h1]
      clear h1; induction evalVarZero 0 F using MvPolynomial.induction_on with
      | C a => simp [aeval_C]; rfl
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i ih => simp [map_mul, ih]
    conv_lhs => rw [hdec]
    simp only [map_add, map_mul, aeval_X, sub0, ↓reduceIte, x0sub, hpd0, hev0, twistSlot0,
      toRat_add, toRat_sub, toRat_mul,
      show ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = K8 c from fun _ ↦ rfl]
    have hden_ne : toRat den0 ≠ 0 := toRat_ne_zero_iff.mpr hden0_ne
    field_simp [hden_ne]
    simp only [den0, toRat_sub, toRat_mul,
      show ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = K8 c from fun _ ↦ rfl]
    ring
  -- Check `IsRelPrime A' B'`: any common divisor `r` of `A', B'` has `PolyMA r`, so `twistSlot0 g⁻¹ r ∣ A, B`!
  have hcop' : IsRelPrime A' B' := by
    intro r hrA hrB
    have hr_MA : PolyMA r := fun v ↦ by
      obtain ⟨q, hq⟩ := hrA
      have hr0 : r ≠ 0 := fun h ↦ hA'0 (by rw [hq, h, zero_mul])
      have hq0 : q ≠ 0 := fun h ↦ hA'0 (by rw [hq, h, mul_zero])
      have := hA'_MA v; rw [hq, degreeOf_mul_eq_add hr0 hq0 v] at this; omega
    have hdvd_inv : ∀ {F : MvPolynomial (Fin 8) K}, PolyMA F → F ≠ 0 → r ∣ twistSlot0 g F →
        (if r.degreeOf 0 = 0 then r else twistSlot0 (g.2.2.2, -g.2.1, -g.2.2.1, g.1) r) ∣ F := by
      intro F hF hF0 ⟨q, hq⟩
      have htw0 : twistSlot0 g F ≠ 0 := fun h ↦ hF0 (by
        have := twistSlot0_inv hg hF; rw [h] at this
        simp only [twistSlot0, map_zero, evalVarZero, mul_zero, add_zero] at this; exact this.symm)
      have hr0 : r ≠ 0 := fun h ↦ htw0 (by rw [hq, h, zero_mul])
      have hq0 : q ≠ 0 := fun h ↦ htw0 (by rw [hq, h, mul_zero])
      have hdeg := (polyMA_twistSlot0 (g := g) hF) 0
      rw [hq, degreeOf_mul_eq_add hr0 hq0 0] at hdeg
      split_ifs with hrdeg
      · have h0r : (0 : Fin 8) ∉ r.vars := fun h ↦ mem_vars_iff_degreeOf_ne_zero.mp h hrdeg
        have hpr0 : pderiv 0 r = 0 := pderiv_eq_zero_of_notMem_vars h0r
        have hevr : evalVarZero 0 r = r := by
          have := eq_pderiv_mul_X_add_of_deg_le_one (hr_MA 0)
          rw [hpr0, zero_mul, zero_add] at this; exact this.symm
        have hq_MA : PolyMA q := fun v ↦ by
          have := (polyMA_twistSlot0 (g := g) hF) v; rw [hq, degreeOf_mul_eq_add hr0 hq0 v] at this; omega
        refine ⟨twistSlot0 (g.2.2.2, -g.2.1, -g.2.2.1, g.1) q, ?_⟩
        rw [← twistSlot0_inv hg hF, hq]
        have hp_rq : pderiv 0 (r * q) = r * pderiv 0 q := by
          simp [Derivation.leibniz, hpr0]
        have hev_rq : evalVarZero 0 (r * q) = r * evalVarZero 0 q := by
          have h1 := eq_pderiv_mul_X_add_of_deg_le_one (hq ▸ polyMA_twistSlot0 (g := g) hF 0)
          have h2 := eq_pderiv_mul_X_add_of_deg_le_one (hq_MA 0)
          rw [hp_rq] at h1
          linear_combination -h1 + r * h2
        simp only [twistSlot0, hp_rq, hev_rq]; ring
      · have hqdeg : q.degreeOf 0 = 0 := by omega
        have h0q : (0 : Fin 8) ∉ q.vars := fun h ↦ mem_vars_iff_degreeOf_ne_zero.mp h hqdeg
        have hpq0 : pderiv 0 q = 0 := pderiv_eq_zero_of_notMem_vars h0q
        refine ⟨q, ?_⟩
        rw [← twistSlot0_inv hg hF, hq]
        have hp_rq : pderiv 0 (r * q) = pderiv 0 r * q := by
          simp [Derivation.leibniz, hpq0, mul_comm]
        have hev_rq : evalVarZero 0 (r * q) = evalVarZero 0 r * q := by
          have h1 := eq_pderiv_mul_X_add_of_deg_le_one (hq ▸ polyMA_twistSlot0 (g := g) hF 0)
          have h2 := eq_pderiv_mul_X_add_of_deg_le_one (hr_MA 0)
          rw [hp_rq] at h1
          linear_combination -h1 + q * h2
        simp only [twistSlot0, hp_rq, hev_rq]; ring
    have hu := hcop (hdvd_inv hA_MA hA0 hrA) (hdvd_inv hB_MA hB0 hrB)
    split_ifs at hu with hrdeg
    · exact hu
    · exfalso
      have hvu := vars_eq_empty_of_isUnit hu
      have hrc : twistSlot0 (g.2.2.2, -g.2.1, -g.2.2.1, g.1) r =
          C ((twistSlot0 (g.2.2.2, -g.2.1, -g.2.2.1, g.1) r).coeff 0) := by
        ext e; rw [coeff_C]
        by_cases he : e = 0
        · subst he; simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm he)]
          by_contra hne
          have ⟨i, hi⟩ : ∃ i : Fin 8, e i ≠ 0 := by
            by_contra hall; push Not at hall; exact he (Finsupp.ext hall)
          have hmem : i ∈ (twistSlot0 (g.2.2.2, -g.2.1, -g.2.2.1, g.1) r).vars :=
            (mem_vars_iff_mem_support i).mpr ⟨e, mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hi⟩
          rw [hvu] at hmem; exact Finset.notMem_empty _ hmem
      set c0 := (twistSlot0 (g.2.2.2, -g.2.1, -g.2.2.1, g.1) r).coeff 0
      have hc0 : c0 ≠ 0 := fun h ↦ hu.ne_zero (by rw [hrc, h, map_zero])
      have hr_eq : r = C c0 * den0 := by
        have h1 := twistSlot0_inv hg_inv hr_MA
        have h2 : (g.1, -(-g.2.1), -(-g.2.2.1), g.2.2.2) = g := by rcases g with ⟨a,b,c,d⟩; simp
        rw [h2, hrc] at h1
        have hpC : pderiv 0 (C c0 : MvPolynomial (Fin 8) K) = 0 := by simp
        have heC : evalVarZero 0 (C c0 : MvPolynomial (Fin 8) K) = C c0 := by
          have := eq_pderiv_mul_X_add_of_deg_le_one (show (C c0 : MvPolynomial (Fin 8) K).degreeOf 0 ≤ 1 by simp)
          rw [hpC, zero_mul, zero_add] at this; exact this.symm
        rw [twistSlot0, hpC, heC] at h1
        rw [← h1]; simp only [den0]; ring
      have hg221 : g.2.2.1 ≠ 0 := fun h ↦ hrdeg (by
        rw [hr_eq]; simp only [den0, h, map_zero, zero_mul, sub_zero, ← map_mul, degreeOf_C])
      have hpd0_zero : ∀ F : MvPolynomial (Fin 8) K, PolyMA F → r ∣ twistSlot0 g F → pderiv 0 F = 0 := by
        intro F hF ⟨q, hq⟩
        rw [hr_eq] at hq
        let ev : Fin 8 → MvPolynomial (Fin 8) K := fun i ↦ if i = 0 then C (g.2.2.2 / g.2.2.1) else X i
        have h1 := congrArg (aeval ev) hq
        have hden_ev : aeval ev (C g.2.2.2 - C g.2.2.1 * X 0) = 0 := by
          simp only [map_sub, map_mul, aeval_C, aeval_X, ev, ↓reduceIte, MvPolynomial.algebraMap_eq]
          rw [← map_mul, mul_div_cancel₀ _ hg221, sub_self]
        have hpd_ev : aeval ev (pderiv 0 F) = pderiv 0 F := by
          have : aeval ev (pderiv 0 F) = aeval (X : Fin 8 → MvPolynomial (Fin 8) K) (pderiv 0 F) :=
            aeval_congr_vars fun v hv ↦ by
              have hv0 : v ≠ 0 := fun h ↦ notMem_vars_pderiv_of_deg_le_one (hF 0) (h ▸ hv)
              simp [ev, hv0]
          rwa [aeval_X_left_apply] at this
        have hnum_ev : aeval ev (C g.1 * X 0 - C g.2.1) = C (1 / g.2.2.1) := by
          simp only [map_sub, map_mul, aeval_C, aeval_X, ev, ↓reduceIte, MvPolynomial.algebraMap_eq]
          rw [← map_mul, ← map_sub]
          congr 1; field_simp [hg221]
          have hg' : g.1 * g.2.2.2 - g.2.1 * g.2.2.1 = 1 := hg; linear_combination hg'
        simp only [twistSlot0, den0, map_add, map_mul, hden_ev, mul_zero, zero_mul, add_zero, hpd_ev,
          hnum_ev] at h1
        have hinv_ne : (C (1 / g.2.2.1) : MvPolynomial (Fin 8) K) ≠ 0 :=
          fun h ↦ div_ne_zero one_ne_zero hg221 (C_eq_zero.mp h)
        exact (mul_eq_zero.mp h1).resolve_left hinv_ne
      have hA_p0 := hpd0_zero A hA_MA hrA
      have hB_p0 := hpd0_zero B hB_MA hrB
      exact hdep 0 (by decide) (by rw [hA_p0, hB_p0]; ring)
  -- Check `hdep'` and the 3 `sl2` invariance equations on `A' / B' = liftRatEmb sub0 hsub0_inj (A / B)`!
  let emb0 := liftRatEmb sub0 hsub0_inj
  have hAB'_eq : toRat A' / toRat B' = emb0 (toRat A / toRat B) := by
    rw [map_div₀, liftRatEmb_toRat, liftRatEmb_toRat, haeval_tw A hA_MA, haeval_tw B hB_MA]
    have hden_ne : toRat den0 ≠ 0 := toRat_ne_zero_iff.mpr hden0_ne
    rw [div_div_div_cancel_right₀ hden_ne]
  have hpd_chain : ∀ s : Fin 8,
      pderivFrac s (toRat A' / toRat B') =
        (if s = 0 then 1 / toRat den0 ^ 2 else 1) * emb0 (pderivFrac s (toRat A / toRat B)) := by
    intro s
    rw [hAB'_eq, pderivFrac_liftRatEmb]
    rw [Finset.sum_eq_single s]
    · rw [mul_comm]; congr 1
      simp only [sub0]
      split_ifs with hs
      · subst hs
        have hden_ne : toRat den0 ≠ 0 := toRat_ne_zero_iff.mpr hden0_ne
        simp only [x0sub, K8, pderivFrac_div, pderivFrac_sub, pderivFrac_mul, pderivFrac_C,
          pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, toRat_zero,
          show pderiv 0 den0 = -C g.2.2.1 by simp [den0, Derivation.leibniz, pderiv_C, pderiv_X],
          map_neg, show ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K _ c from fun _ ↦ rfl]
        have hdet1 : algebraMap K (RatF (Fin 8) K) g.1 * algebraMap K _ g.2.2.2 -
            algebraMap K _ g.2.1 * algebraMap K _ g.2.2.1 = 1 := by
          rw [← map_mul, ← map_mul, ← map_sub]; change algebraMap K _ (gdet g) = 1; rw [hg, map_one]
        have hden_exp : toRat den0 = algebraMap K (RatF (Fin 8) K) g.2.2.2 - algebraMap K _ g.2.2.1 * toRat (X 0) := by
          simp only [den0, toRat_sub, toRat_mul]; rfl
        field_simp [hden_ne]; rw [hden_exp]; linear_combination hdet1
      · rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]
    · intro i _ his
      have hz : pderivFrac s (sub0 i) = 0 := by
        simp only [sub0]
        split_ifs with hi
        · subst hi
          simp only [x0sub, K8, pderivFrac_div, pderivFrac_sub, pderivFrac_mul, pderivFrac_C,
            pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne his, hpd_den0_ne s his.symm,
            toRat_zero]
          ring
        · rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne his, toRat_zero]
      rw [hz, mul_zero]
    · intro h; exact absurd (mem_univ s) h
  have hdep' : ∀ s ∈ evenSlots, B' * pderiv s A' - A' * pderiv s B' ≠ 0 := by
    intro s hs h0
    have hpd0 : pderivFrac s (toRat A' / toRat B') = 0 := by
      rw [pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat, mul_comm (toRat (pderiv s A')),
        ← toRat_mul, ← toRat_mul, ← toRat_sub, h0, toRat_zero, zero_div]
    rw [hpd_chain s] at hpd0
    have hfac_ne : (if s = 0 then (1 : RatF (Fin 8) K) / toRat den0 ^ 2 else 1) ≠ 0 := by
      split_ifs
      · exact div_ne_zero one_ne_zero (pow_ne_zero 2 (toRat_ne_zero_iff.mpr hden0_ne))
      · exact one_ne_zero
    have hemb0 := (mul_eq_zero.mp hpd0).resolve_left hfac_ne
    have hraw0 : pderivFrac s (toRat A / toRat B) = 0 := emb0.injective (by rw [hemb0, map_zero])
    rw [pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat, mul_comm (toRat (pderiv s A)),
      ← toRat_mul, ← toRat_mul, ← toRat_sub, div_eq_zero_iff] at hraw0
    exact hdep s hs (toRat_injective (by rw [toRat_zero]; exact hraw0.resolve_right (pow_ne_zero 2 (toRat_ne_zero_iff.mpr hB0))))
  -- Key identity: `emb0 (quadAt u 0) = quadAt (sl2Ad g u) 0 / toRat den0 ^ 2`!
  have hquad0_emb : ∀ u : Fin 3 → K,
      emb0 (quadAt u 0) = quadAt (sl2Ad g u) 0 / toRat den0 ^ 2 := by
    intro u
    have hden_ne : toRat den0 ≠ 0 := toRat_ne_zero_iff.mpr hden0_ne
    have htoC : ∀ c : K, emb0 (algebraMap K (RatF (Fin 8) K) c) = K8 c := fun c ↦ by
      change emb0 (toRat (C c)) = K8 c
      rw [liftRatEmb_toRat, aeval_C]
    simp only [quadAt, map_add, map_mul, map_pow, htoC, emb0, liftRatEmb_toRat, aeval_X, sub0, ↓reduceIte,
      x0sub, sl2Ad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_sub, map_neg, map_ofNat]
    field_simp [hden_ne]
    simp only [den0, toRat_sub, toRat_mul,
      show ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = K8 c from fun _ ↦ rfl]
    change _ = _
    simp only [K8]; ring
  -- Transport `hinv u` via `emb0`! Since `sl2Ad g` is surjective (inverse is `sl2Ad (g.2.2.2, -g.2.1, -g.2.2.1, g.1)`!),
  -- `∑_{s ∈ evenSlots} quadAt w s * ∂_s (A' / B') = 0` for ALL `w : Fin 3 → K`!
  have hsl2Ad_surj : ∀ w : Fin 3 → K, ∃ u : Fin 3 → K, sl2Ad g u = w := fun w ↦ by
    refine ⟨sl2Ad (g.2.2.2, -g.2.1, -g.2.2.1, g.1) w, ?_⟩
    have hg' : g.1 * g.2.2.2 - g.2.1 * g.2.2.1 = 1 := hg
    have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    ext i; rcases hfin3 i with rfl | rfl | rfl <;>
      simp only [sl2Ad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · linear_combination (g.1 * g.2.2.2 - g.2.1 * g.2.2.1 + 1) * w 0 * hg'
    · linear_combination (g.1 * g.2.2.2 - g.2.1 * g.2.2.1 + 1) * w 1 * hg'
    · linear_combination (g.1 * g.2.2.2 - g.2.1 * g.2.2.1 + 1) * w 2 * hg'
  have hinv' : ∀ w : Fin 3 → K,
      ∑ s ∈ evenSlots, quadAt w s * pderivFrac s (toRat A' / toRat B') = 0 := by
    intro w
    obtain ⟨u, rfl⟩ := hsl2Ad_surj w
    have h1 := congrArg emb0 (hinv u)
    rw [map_zero, map_add, map_sum] at h1
    have h0_eq : emb0 (quadAt u 0 * pderivFrac 0 (toRat A / toRat B)) =
        quadAt (sl2Ad g u) 0 * pderivFrac 0 (toRat A' / toRat B') := by
      rw [map_mul, hquad0_emb u, hpd_chain 0, if_pos rfl]; ring
    have hk_eq : ∀ k : Fin 3,
        emb0 (quadAt (sl2Ad g u) (ParityPencilData.evenSlot3 k) *
          pderivFrac (ParityPencilData.evenSlot3 k) (toRat A / toRat B)) =
        quadAt (sl2Ad g u) (ParityPencilData.evenSlot3 k) *
          pderivFrac (ParityPencilData.evenSlot3 k) (toRat A' / toRat B') := fun k ↦ by
      have hne0 : ParityPencilData.evenSlot3 k ≠ 0 := by fin_cases k <;> decide
      have hq : emb0 (quadAt (sl2Ad g u) (ParityPencilData.evenSlot3 k)) =
          quadAt (sl2Ad g u) (ParityPencilData.evenSlot3 k) := by
        have htoC : ∀ c : K, emb0 (algebraMap K (RatF (Fin 8) K) c) = algebraMap K (RatF (Fin 8) K) c := fun c ↦ by
          change emb0 (toRat (C c)) = algebraMap K _ c; rw [liftRatEmb_toRat, aeval_C]
        simp only [quadAt, map_add, map_mul, map_pow, htoC, emb0, liftRatEmb_toRat, aeval_X, sub0,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne0)]
      rw [map_mul, hq, hpd_chain _, if_neg hne0, one_mul]
    rw [h0_eq, Fin.sum_univ_three] at h1
    simp only [hk_eq] at h1
    rw [show (evenSlots : Finset (Fin 8)) = {0, 4, 5, 6} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simpa only [ParityPencilData.evenSlot3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, add_assoc] using h1
  -- Specialize `hinv'` to `E, H, F` to get the 3 `sl2D` polynomial equations!
  have hD_from_w : ∀ (w : Fin 3 → K) (D_op : MvPolynomial (Fin 8) K → MvPolynomial (Fin 8) K),
      (∀ F : MvPolynomial (Fin 8) K, toRat (D_op F) = ∑ s ∈ evenSlots, quadAt w s * toRat (pderiv s F)) →
      B' * D_op A' = A' * D_op B' := by
    intro w D_op hDop
    have h1 := hinv' w
    have hB'ne : toRat B' ≠ 0 := toRat_ne_zero_iff.mpr hB'0
    have h2 : (toRat B' * toRat (D_op A') - toRat A' * toRat (D_op B')) / toRat B' ^ 2 = 0 := by
      rw [← h1, hDop A', hDop B', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat]; ring
    have hnum := (div_eq_zero_iff.mp h2).resolve_right (pow_ne_zero 2 hB'ne)
    exact sub_eq_zero.mp (toRat_injective (by simpa only [toRat_sub, toRat_mul, toRat_zero] using hnum))
  have hD0_eq : B' * sl2D0 evenSlots A' = A' * sl2D0 evenSlots B' :=
    hD_from_w ![1, 0, 0] (sl2D0 evenSlots) fun F ↦ by
      simp only [sl2D0, map_sum, quadAt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        map_one, map_zero, zero_mul, add_zero, one_mul]
  have hD1_eq : B' * sl2D1 evenSlots A' = A' * sl2D1 evenSlots B' :=
    hD_from_w ![0, 1, 0] (sl2D1 evenSlots) fun F ↦ by
      simp only [sl2D1, map_sum, toRat_mul, quadAt, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, map_one, map_zero, zero_mul, add_zero, zero_add, one_mul]
  have hD2_eq : B' * sl2D2 evenSlots A' = A' * sl2D2 evenSlots B' :=
    hD_from_w ![0, 0, 1] (sl2D2 evenSlots) fun F ↦ by
      simp only [sl2D2, map_sum, toRat_mul, map_pow, quadAt, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, map_one, map_zero, zero_mul, add_zero, zero_add, one_mul]
  obtain ⟨⟨αA, βA, hA'_span⟩, ⟨αB, βB, hB'_span⟩⟩ :=
    sl2_inv_even_span_crE1_crE2 hA'_MA hB'_MA hA'_vars hB'_vars hcop' hA'0 hB'0 hdep'
      hD0_eq hD1_eq hD2_eq
  -- Untwist back using `twistSlot0_inv`!
  have htw_lin : ∀ (α β : K) (F : MvPolynomial (Fin 8) K), PolyMA F →
      twistSlot0 g F = C α * crE1 + C β * crE2 →
      F = C α * crE1Twist g0 + C β * crE2Twist g0 := by
    intro α β F hF heq
    have h1 := congrArg (twistSlot0 (g.2.2.2, -g.2.1, -g.2.2.1, g.1)) heq
    rw [twistSlot0_inv hg hF] at h1
    rw [h1]
    have hlin : ∀ (c : K) (P Q : MvPolynomial (Fin 8) K),
        twistSlot0 (g.2.2.2, -g.2.1, -g.2.2.1, g.1) (P + Q) =
          twistSlot0 (g.2.2.2, -g.2.1, -g.2.2.1, g.1) P + twistSlot0 (g.2.2.2, -g.2.1, -g.2.2.1, g.1) Q ∧
        twistSlot0 (g.2.2.2, -g.2.1, -g.2.2.1, g.1) (C c * P) =
          C c * twistSlot0 (g.2.2.2, -g.2.1, -g.2.2.1, g.1) P := by
      intro c P Q
      constructor
      · simp only [twistSlot0, map_add, evalVarZero]; ring
      · simp only [twistSlot0, Derivation.leibniz, smul_eq_mul, pderiv_C, zero_mul, zero_add,
          evalVarZero, map_mul, aeval_C, MvPolynomial.algebraMap_eq]; ring
    rw [(hlin α (C α * crE1) (C β * crE2)).1, (hlin α crE1 0).2, (hlin β crE2 0).2,
      twistSlot0_crE1, twistSlot0_crE2]
  exact ⟨⟨αA, βA, htw_lin αA βA A hA_MA hA'_span⟩, ⟨αB, βB, htw_lin αB βB B hB_MA hB'_span⟩⟩

/-- Odd analogue: transport `twisted_sl2_even_span` via `revPoly`! -/
private theorem twisted_sl2_odd_span [CharZero K] {C_p D : MvPolynomial (Fin 8) K}
    (hC_MA : PolyMA C_p) (hD_MA : PolyMA D)
    (hC_vars : C_p.vars ⊆ oddSlots) (hD_vars : D.vars ⊆ oddSlots)
    (hcop : IsRelPrime C_p D) (hC0 : C_p ≠ 0) (hD0 : D ≠ 0)
    (hdep : ∀ s ∈ oddSlots, C_p * pderiv s D - D * pderiv s C_p ≠ 0)
    {g : K × K × K × K} (hg : gdet g = 1)
    (hinv : ∀ w : Fin 3 → K,
      quadAt w 1 * pderivFrac 1 (toRat D / toRat C_p) +
      quadAt w 2 * pderivFrac 2 (toRat D / toRat C_p) +
      quadAt w 3 * pderivFrac 3 (toRat D / toRat C_p) +
      quadAt (sl2Ad g w) 7 * pderivFrac 7 (toRat D / toRat C_p) = 0) :
    let g7 : K × K × K × K := (g.1, -g.2.1, -g.2.2.1, g.2.2.2)
    (∃ α β : K, C_p = C α * crO1Twist g7 + C β * crO2Twist g7) ∧
    (∃ α β : K, D = C α * crO1Twist g7 + C β * crO2Twist g7) := by
  -- Transport to `evenSlots` via `revPoly` (`Fin.rev : 0 ↔ 7, 4 ↔ 3, 5 ↔ 2, 6 ↔ 1`), where
  -- `g⁻¹ = (s, -q, -r, p)` satisfies `sl2Ad g⁻¹ (sl2Ad g w) = w`, so `A = revPoly D, B = revPoly C_p`
  -- satisfies `twisted_sl2_even_span` with `g⁻¹`!
  intro g7
  let A := CornerReversal.revPoly D
  let B := CornerReversal.revPoly C_p
  let revE : Fin 8 ≃ Fin 8 := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have hrev_toRat : ∀ F : MvPolynomial (Fin 8) K, ratPerm revE (toRat F) = toRat (CornerReversal.revPoly F) :=
    fun F ↦ ratPerm_toRat revE F
  have hAB_rev : toRat A / toRat B = ratPerm revE (toRat D / toRat C_p) := by
    rw [map_div₀, hrev_toRat, hrev_toRat]
  have hcopAB : IsRelPrime A B := by
    intro r hrA hrB
    have hrD : CornerReversal.revPoly r ∣ D := by
      obtain ⟨q, hq⟩ := hrA; refine ⟨CornerReversal.revPoly q, ?_⟩
      have h1 := congrArg CornerReversal.revPoly hq
      rwa [CornerReversal.revPoly_revPoly, CornerReversal.revPoly, map_mul] at h1
    have hrC : CornerReversal.revPoly r ∣ C_p := by
      obtain ⟨q, hq⟩ := hrB; refine ⟨CornerReversal.revPoly q, ?_⟩
      have h1 := congrArg CornerReversal.revPoly hq
      rwa [CornerReversal.revPoly_revPoly, CornerReversal.revPoly, map_mul] at h1
    obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv.mp (hcop hrC hrD)
    refine isUnit_iff_exists_inv.mpr ⟨CornerReversal.revPoly u, ?_⟩
    have h1 := congrArg CornerReversal.revPoly hu'
    simp only [CornerReversal.revPoly, map_mul, map_one] at h1
    rwa [show rename Fin.rev (rename Fin.rev r) = r from CornerReversal.revPoly_revPoly r] at h1
  let gi : K × K × K × K := (g.2.2.2, -g.2.1, -g.2.2.1, g.1)
  have hgi : gdet gi = 1 := by simp only [gi, gdet] at hg ⊢; linear_combination hg
  have hsl2_inv : ∀ u : Fin 3 → K, sl2Ad g (sl2Ad gi u) = u := fun u ↦ by
    have hg' : g.1 * g.2.2.2 - g.2.1 * g.2.2.1 = 1 := hg
    have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    ext i; rcases hfin3 i with rfl | rfl | rfl <;>
      simp only [sl2Ad, gi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · linear_combination (g.1 * g.2.2.2 - g.2.1 * g.2.2.1 + 1) * u 0 * hg'
    · linear_combination (g.1 * g.2.2.2 - g.2.1 * g.2.2.1 + 1) * u 1 * hg'
    · linear_combination (g.1 * g.2.2.2 - g.2.1 * g.2.2.1 + 1) * u 2 * hg'
  have hinv_rev : ∀ u : Fin 3 → K,
      quadAt u 0 * pderivFrac 0 (toRat A / toRat B) +
      ∑ k : Fin 3, quadAt (sl2Ad gi u) (ParityPencilData.evenSlot3 k) *
        pderivFrac (ParityPencilData.evenSlot3 k) (toRat A / toRat B) = 0 := by
    intro u
    have h1 := congrArg (ratPerm revE) (hinv (sl2Ad gi u))
    rw [map_zero, hsl2_inv u] at h1
    have hq_rev : ∀ (v : Fin 3 → K) (s : Fin 8), ratPerm revE (quadAt v s) = quadAt v (Fin.rev s) :=
      fun v s ↦ by simp only [quadAt, map_add, map_mul, map_pow, ratPerm_algebraMap, ratPerm_toRat, rename_X]; rfl
    have hpd_rev : ∀ s : Fin 8, ratPerm revE (pderivFrac s (toRat D / toRat C_p)) =
        pderivFrac (Fin.rev s) (toRat A / toRat B) := fun s ↦ by
      rw [hAB_rev, pderivFrac_ratPerm]
      have hsym : revE.symm (Fin.rev s) = s := Fin.rev_rev s
      rw [hsym]
    simp only [map_add, map_mul, hq_rev, hpd_rev] at h1
    rw [Fin.sum_univ_three]
    change quadAt u 0 * pderivFrac 0 (toRat A / toRat B) +
      (quadAt (sl2Ad gi u) 4 * pderivFrac 4 (toRat A / toRat B) +
       quadAt (sl2Ad gi u) 5 * pderivFrac 5 (toRat A / toRat B) +
       quadAt (sl2Ad gi u) 6 * pderivFrac 6 (toRat A / toRat B)) = 0
    have h1' : quadAt (sl2Ad gi u) 6 * pderivFrac 6 (toRat A / toRat B) +
        quadAt (sl2Ad gi u) 5 * pderivFrac 5 (toRat A / toRat B) +
        quadAt (sl2Ad gi u) 4 * pderivFrac 4 (toRat A / toRat B) +
        quadAt u 0 * pderivFrac 0 (toRat A / toRat B) = 0 := h1
    linear_combination h1'
  have hrev_pderiv : ∀ (k : Fin 8) (F : MvPolynomial (Fin 8) K),
      pderiv k (CornerReversal.revPoly F) = CornerReversal.revPoly (pderiv (Fin.rev k) F) := fun k F ↦ by
    have h1 := rename_pderiv_of_injective Fin.rev_injective (Fin.rev k) F
    rw [Fin.rev_rev] at h1; exact h1.symm
  obtain ⟨⟨αD, βD, hA_eq⟩, ⟨αC, βC, hB_eq⟩⟩ := twisted_sl2_even_span
    (CornerReversal.polyMA_revPoly hD_MA) (CornerReversal.polyMA_revPoly hC_MA)
    (fun v hv ↦ by have := hD_vars (CornerReversal.mem_vars_revPoly.mp hv); fin_cases v <;> simp_all [evenSlots, oddSlots, Fin.rev])
    (fun v hv ↦ by have := hC_vars (CornerReversal.mem_vars_revPoly.mp hv); fin_cases v <;> simp_all [evenSlots, oddSlots, Fin.rev])
    hcopAB
    (fun h ↦ hD0 (by rw [← CornerReversal.revPoly_revPoly D, h]; simp [CornerReversal.revPoly]))
    (fun h ↦ hC0 (by rw [← CornerReversal.revPoly_revPoly C_p, h]; simp [CornerReversal.revPoly]))
    (fun s hs h0 ↦ hdep (Fin.rev s) (by fin_cases s <;> simp_all [evenSlots, oddSlots, Fin.rev]) (by
      have h0' : CornerReversal.revPoly C_p * CornerReversal.revPoly (pderiv (Fin.rev s) D) -
          CornerReversal.revPoly D * CornerReversal.revPoly (pderiv (Fin.rev s) C_p) = 0 := by
        simpa only [A, B, hrev_pderiv] using h0
      have h1 := congrArg CornerReversal.revPoly h0'
      simp only [CornerReversal.revPoly, map_sub, map_mul, map_zero] at h1
      simpa only [show rename Fin.rev (rename Fin.rev C_p) = C_p from CornerReversal.revPoly_revPoly C_p,
        show rename Fin.rev (rename Fin.rev D) = D from CornerReversal.revPoly_revPoly D,
        show rename Fin.rev (rename Fin.rev (pderiv (Fin.rev s) D)) = pderiv (Fin.rev s) D from CornerReversal.revPoly_revPoly _,
        show rename Fin.rev (rename Fin.rev (pderiv (Fin.rev s) C_p)) = pderiv (Fin.rev s) C_p from CornerReversal.revPoly_revPoly _] using h1))
    hgi hinv_rev
  -- Note `revPoly (crE1Twist (s, q, r, p)) = crO1Twist (p, -q, -r, s)` and same for `crE2Twist`!
  have hE1_rev : CornerReversal.revPoly (crE1Twist (gi.1, -gi.2.1, -gi.2.2.1, gi.2.2.2)) =
      crO1Twist g7 := by
    simp only [CornerReversal.revPoly, crE1Twist, crO1Twist, gi, g7, map_mul, map_sub, map_add,
      rename_C, rename_X, map_neg]
    have r0 : Fin.rev (0 : Fin 8) = 7 := rfl; have r4 : Fin.rev (4 : Fin 8) = 3 := rfl
    have r5 : Fin.rev (5 : Fin 8) = 2 := rfl; have r6 : Fin.rev (6 : Fin 8) = 1 := rfl
    rw [r0, r4, r5, r6]; ring
  have hE2_rev : CornerReversal.revPoly (crE2Twist (gi.1, -gi.2.1, -gi.2.2.1, gi.2.2.2)) =
      crO2Twist g7 := by
    simp only [CornerReversal.revPoly, crE2Twist, crO2Twist, gi, g7, map_mul, map_sub, map_add,
      rename_C, rename_X, map_neg]
    have r0 : Fin.rev (0 : Fin 8) = 7 := rfl; have r4 : Fin.rev (4 : Fin 8) = 3 := rfl
    have r5 : Fin.rev (5 : Fin 8) = 2 := rfl; have r6 : Fin.rev (6 : Fin 8) = 1 := rfl
    rw [r0, r4, r5, r6]; ring
  refine ⟨⟨αC, βC, ?_⟩, ⟨αD, βD, ?_⟩⟩
  · have h := congrArg CornerReversal.revPoly hB_eq
    rw [CornerReversal.revPoly_revPoly] at h
    simp only [CornerReversal.revPoly, map_add, map_mul, rename_C] at h
    rw [show rename Fin.rev (crE1Twist _) = crO1Twist g7 from hE1_rev,
      show rename Fin.rev (crE2Twist _) = crO2Twist g7 from hE2_rev] at h
    exact h
  · have h := congrArg CornerReversal.revPoly hA_eq
    rw [CornerReversal.revPoly_revPoly] at h
    simp only [CornerReversal.revPoly, map_add, map_mul, rename_C] at h
    rw [show rename Fin.rev (crE1Twist _) = crO1Twist g7 from hE1_rev,
      show rename Fin.rev (crE2Twist _) = crO2Twist g7 from hE2_rev] at h
    exact h

/-! ## 6. Master Case 3 Theorem: `IsPivotRank3 → sBKP^γ` and `IrrClass` -/

set_option maxHeartbeats 2400000 in
/-- **Theorem 4.1 (Case 3, Direct Proof)**:
every irreducible, full-support, multi-affine GA parity-rank-2 rule with `IsLowerRank4 d`,
`IsLowerRank4 d.revData`, and `IsPivotRank3 d` is a nonzero scalar multiple of `sBKPγ g`
for some `g ∈ GL₂(K)`! -/
theorem sBKPγ_of_isPivotRank3 [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hr4 : d.IsLowerRank4) (hr4_rev : d.revData.IsLowerRank4)
    (hp3 : d.IsPivotRank3) :
    ∃ (κ : K) (g : K × K × K × K), κ ≠ 0 ∧ gdet g ≠ 0 ∧ P = C κ * sBKPγ g := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  -- Step 1: Obtain the 3-dimensional pivot space `U` on the 6 edge coordinates!
  obtain ⟨U, hU_li, hU_d0, hU_d7, hU_lo, hU_up⟩ :=
    exists_pivot_space_of_lowerRank4 d hirr hMA hvars hGA hr4 hr4_rev
  -- Step 2: `omega0At d ℓ` is invertible for all `ℓ : Fin 4`!
  have hom_det : ∀ ℓ : Fin 4, (omega0At d ℓ).det ≠ 0 := fun ℓ ↦ by
    rw [omega0At_eq_map_loPerm d ℓ]
    have hmap : ((d.omega0).map (ratPerm (loPerm ℓ))).det = ratPerm (loPerm ℓ) d.omega0.det :=
      ((ratPerm (loPerm ℓ)).toRingHom.map_det d.omega0).symm
    rw [hmap]
    exact (map_ne_zero_iff _ (ratPerm (loPerm ℓ)).injective).mpr hp3
  -- Invert `M0 r a = (omega0At d 0 *ᵥ U_a) r`:
  let M0 : Matrix (Fin 3) (Fin 3) (RatF (Fin 8) K) :=
    Matrix.of fun r a ↦ (omega0At d 0 *ᵥ (fun k ↦ U a (edgeSlot 0 k))) r
  have hM0_det : M0.det ≠ 0 := by
    intro hdet0
    obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hsum_lo : ∀ ℓ : Fin 4,
        omega0At d ℓ *ᵥ (fun k ↦ ∑ a : Fin 3, c a * U a (edgeSlot ℓ k)) = 0 := fun ℓ ↦ by
      ext r
      have hr : (M0 *ᵥ c) r = 0 := congrFun hc0 r
      simp only [Matrix.mulVec, dotProduct, M0, Matrix.of_apply, Pi.zero_apply] at hr ⊢
      calc ∑ k : Fin 3, omega0At d ℓ r k * ∑ a : Fin 3, c a * U a (edgeSlot ℓ k)
          = ∑ a : Fin 3, (omega0At d ℓ *ᵥ (fun k ↦ U a (edgeSlot ℓ k))) r * c a := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
        _ = ∑ a : Fin 3, (omega0At d 0 *ᵥ (fun k ↦ U a (edgeSlot 0 k))) r * c a :=
            Finset.sum_congr rfl fun a _ ↦ by rw [hU_lo a ℓ r]
        _ = 0 := hr
    have hsum_edge : ∀ (ℓ : Fin 4) (k : Fin 3), ∑ a : Fin 3, c a * U a (edgeSlot ℓ k) = 0 := fun ℓ k ↦ by
      have h1 := congrArg ((omega0At d ℓ)⁻¹ *ᵥ ·) (hsum_lo ℓ)
      rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hom_det ℓ)), one_mulVec,
        mulVec_zero] at h1
      exact congrFun h1 k
    have hcov : ∀ m : Fin 6, ∃ ℓ : Fin 4, ∃ k : Fin 3, edgeSlot ℓ k = m := by
      intro m; fin_cases m
      · exact ⟨0, 0, rfl⟩
      · exact ⟨0, 1, rfl⟩
      · exact ⟨1, 1, rfl⟩
      · exact ⟨0, 2, rfl⟩
      · exact ⟨1, 2, rfl⟩
      · exact ⟨2, 2, rfl⟩
    apply hc_ne; ext a
    rw [Fintype.linearIndependent_iff] at hU_li
    exact hU_li c (by
      ext m; obtain ⟨ℓ, k, rfl⟩ := hcov m
      simpa [Finset.sum_apply, smul_eq_mul] using hsum_edge ℓ k) a
  -- Normalized pivot basis `V b m = ∑ a, (M0⁻¹) a b * U a m`:
  let V : Fin 3 → Fin 6 → RatF (Fin 8) K := fun b m ↦ ∑ a : Fin 3, M0⁻¹ a b * U a m
  have hV_eq_inv : ∀ (b : Fin 3) (ℓ : Fin 4) (k : Fin 3),
      V b (edgeSlot ℓ k) = (omega0At d ℓ)⁻¹ k b := by
    intro b ℓ k
    have hmul : omega0At d ℓ *ᵥ (fun k' ↦ V b (edgeSlot ℓ k')) = Pi.single b 1 := by
      ext r
      simp only [Matrix.mulVec, dotProduct, V, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hstep : ∀ a : Fin 3, ∑ x : Fin 3, omega0At d ℓ r x * (M0⁻¹ a b * U a (edgeSlot ℓ x)) =
          M0 r a * M0⁻¹ a b := fun a ↦ by
        calc ∑ x : Fin 3, omega0At d ℓ r x * (M0⁻¹ a b * U a (edgeSlot ℓ x))
            = (omega0At d ℓ *ᵥ (fun x ↦ U a (edgeSlot ℓ x))) r * M0⁻¹ a b := by
              simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ ↦ by ring
          _ = M0 r a * M0⁻¹ a b := by rw [hU_lo a ℓ r]; rfl
      simp_rw [hstep]
      have h1 : (M0 * M0⁻¹) r b = (1 : Matrix (Fin 3) (Fin 3) (RatF (Fin 8) K)) r b := by
        rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM0_det)]
      simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
    have h2 := congrArg ((omega0At d ℓ)⁻¹ *ᵥ ·) hmul
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hom_det ℓ)), one_mulVec] at h2
    have h3 := congrFun h2 k
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h3
  -- Notice `omega0At d ℓ = (d.omega0).map (ratPerm (loPerm ℓ))` implies
  -- `(omega0At d ℓ)⁻¹ = (d.omega0⁻¹).map (ratPerm (loPerm ℓ))`!
  have hinv_map : ∀ ℓ : Fin 4, (omega0At d ℓ)⁻¹ = (d.omega0⁻¹).map (ratPerm (loPerm ℓ)) := fun ℓ ↦ by
    have h1 : omega0At d ℓ * (d.omega0⁻¹).map (ratPerm (loPerm ℓ)) = 1 := by
      rw [omega0At_eq_map_loPerm d ℓ, ← Matrix.map_mul,
        mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp3), Matrix.map_one _ (map_zero _) (map_one _)]
    calc (omega0At d ℓ)⁻¹ = (omega0At d ℓ)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (omega0At d ℓ)⁻¹ * (omega0At d ℓ * (d.omega0⁻¹).map (ratPerm (loPerm ℓ))) := by rw [h1]
      _ = ((omega0At d ℓ)⁻¹ * omega0At d ℓ) * (d.omega0⁻¹).map (ratPerm (loPerm ℓ)) := (Matrix.mul_assoc _ _ _).symm
      _ = (d.omega0⁻¹).map (ratPerm (loPerm ℓ)) := by
          rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hom_det ℓ)), Matrix.one_mul]
  -- Step 3: Show `f b := d.omega0⁻¹ 0 b` depends ONLY on `X 4` and `V b m = ratPerm (swap 4 (1+m)) (f b)`!
  -- First check `(d.omega0)⁻¹ k b` only depends on `{4, 5, 6}`:
  have hom_only456 : ∀ (r k : Fin 3) (j : Fin 8), j ∉ ({4, 5, 6} : Finset (Fin 8)) →
      pderivFrac j (d.omega0 r k) = 0 := by
    intro r k j hj
    have hd_sub := d.delta0_vars_subset
    have hwr_sub : (d.wronskCoeff r k).vars ⊆ {4, 5, 6} := by
      have hsub : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ evenSlots → (0 : Fin 8) ∉ Q.vars →
          Q.vars ⊆ {4, 5, 6} := fun Q hQ h0 v hv ↦ by
        have hve := hQ hv; have hv0 : v ≠ 0 := fun h ↦ h0 (h ▸ hv)
        fin_cases v <;> simp_all [evenSlots]
      have ha1 : d.a1.vars ⊆ {4, 5, 6} :=
        hsub _ ((vars_pderiv_subset 0 d.A).trans d.hA_vars) (notMem_vars_pderiv_of_deg_le_one (d.hA_MA 0))
      have hb1 : d.b1.vars ⊆ {4, 5, 6} :=
        hsub _ ((vars_pderiv_subset 0 d.B).trans d.hB_vars) (notMem_vars_pderiv_of_deg_le_one (d.hB_MA 0))
      have ha0 : d.a0.vars ⊆ {4, 5, 6} := hsub _ (fun v hv ↦ d.hA_vars (by
        obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
        simp only [ParityPencilData.a0, mem_support_iff, coeff_evalVarZero] at hm
        split_ifs at hm with hm0
        · exact (mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hm, hmv⟩
        · exact absurd rfl hm)) (notMem_vars_evalVarZero 0 d.A)
      have hb0 : d.b0.vars ⊆ {4, 5, 6} := hsub _ (fun v hv ↦ d.hB_vars (by
        obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
        simp only [ParityPencilData.b0, mem_support_iff, coeff_evalVarZero] at hm
        split_ifs at hm with hm0
        · exact (mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hm, hmv⟩
        · exact absurd rfl hm)) (notMem_vars_evalVarZero 0 d.B)
      classical
      fin_cases r <;> simp only [ParityPencilData.wronskCoeff]
      · exact (vars_sub_subset _).trans (union_subset
          ((vars_mul _ _).trans (union_subset hb0 ((vars_pderiv_subset _ _).trans ha0)))
          ((vars_mul _ _).trans (union_subset ha0 ((vars_pderiv_subset _ _).trans hb0))))
      · exact (vars_sub_subset _).trans (union_subset
          ((vars_sub_subset _).trans (union_subset
            ((vars_add_subset _ _).trans (union_subset
              ((vars_mul _ _).trans (union_subset hb1 ((vars_pderiv_subset _ _).trans ha0)))
              ((vars_mul _ _).trans (union_subset hb0 ((vars_pderiv_subset _ _).trans ha1)))))
            ((vars_mul _ _).trans (union_subset ha1 ((vars_pderiv_subset _ _).trans hb0)))))
          ((vars_mul _ _).trans (union_subset ha0 ((vars_pderiv_subset _ _).trans hb1))))
      · exact (vars_sub_subset _).trans (union_subset
          ((vars_mul _ _).trans (union_subset hb1 ((vars_pderiv_subset _ _).trans ha1)))
          ((vars_mul _ _).trans (union_subset ha1 ((vars_pderiv_subset _ _).trans hb1))))
    simp only [ParityPencilData.omega0, pderivFrac_div, pderivFrac_neg, pderivFrac_toRat,
      pderiv_eq_zero_of_notMem_vars (fun h ↦ hj (hwr_sub h)),
      pderiv_eq_zero_of_notMem_vars (fun h ↦ hj (hd_sub h)), toRat_zero]
    ring
  have hom_inv_only456 : ∀ (k b : Fin 3) (j : Fin 8), j ∉ ({4, 5, 6} : Finset (Fin 8)) →
      pderivFrac j (d.omega0⁻¹ k b) = 0 := by
    intro k b j hj
    -- Differentiate `d.omega0 * d.omega0⁻¹ = 1` wrt `j`: `d.omega0 * (∂_j d.omega0⁻¹) = 0`!
    let Dinv : Matrix (Fin 3) (Fin 3) (RatF (Fin 8) K) := Matrix.of fun r c ↦ pderivFrac j (d.omega0⁻¹ r c)
    have hmul0 : d.omega0 * Dinv = 0 := by
      ext r c
      have h1 : (d.omega0 * d.omega0⁻¹) r c = (1 : Matrix (Fin 3) (Fin 3) (RatF (Fin 8) K)) r c := by
        rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp3)]
      have hd := congrArg (pderivFrac j) h1
      have h10 : pderivFrac j ((1 : Matrix (Fin 3) (Fin 3) (RatF (Fin 8) K)) r c) = 0 := by
        simp only [Matrix.one_apply]; split_ifs
        · exact pderivFrac_one j
        · exact pderivFrac_zero j
      rw [h10, Matrix.mul_apply, pderivFrac_sum] at hd
      simp only [pderivFrac_mul, hom_only456 _ _ j hj, zero_mul, zero_add] at hd
      simpa [Matrix.mul_apply, Dinv] using hd
    have hD0 : Dinv = 0 := by
      calc Dinv = 1 * Dinv := (Matrix.one_mul _).symm
        _ = (d.omega0⁻¹ * d.omega0) * Dinv := by rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp3)]
        _ = d.omega0⁻¹ * (d.omega0 * Dinv) := Matrix.mul_assoc _ _ _
        _ = 0 := by rw [hmul0, Matrix.mul_zero]
    exact congrFun (congrFun hD0 k) b
  -- From `V b (edgeSlot ℓ k) = ratPerm (loPerm ℓ) (d.omega0⁻¹ k b)`:
  have hV_perm : ∀ (b : Fin 3) (ℓ : Fin 4) (k : Fin 3),
      V b (edgeSlot ℓ k) = ratPerm (loPerm ℓ) (d.omega0⁻¹ k b) := fun b ℓ k ↦ by
    rw [hV_eq_inv b ℓ k, hinv_map ℓ, Matrix.map_apply]
  -- `V b 0` appears in `ℓ = 0, k = 0` (`vars ⊆ {1, 2, 4}`) AND `ℓ = 1, k = 0` (`vars ⊆ {1, 3, 5}`),
  -- so `V b 0` depends ONLY on `X 1`! Hence `d.omega0⁻¹ 0 b = (ratPerm (loPerm 0)).symm (V b 0)` depends ONLY on `X 4`!
  have hV_d_zero : ∀ (b : Fin 3) (ℓ : Fin 4) (k : Fin 3) (j : Fin 8),
      (loPerm ℓ).symm j ∉ ({4, 5, 6} : Finset (Fin 8)) → pderivFrac j (V b (edgeSlot ℓ k)) = 0 := by
    intro b ℓ k j hj
    rw [hV_perm b ℓ k, pderivFrac_ratPerm, hom_inv_only456 k b _ hj, map_zero]
  have hf0_only4 : ∀ (b : Fin 3) (j : Fin 8), j ≠ 4 → pderivFrac j (d.omega0⁻¹ 0 b) = 0 := by
    intro b j hj4
    -- Check `pderivFrac (loPerm 0 j) (V b 0) = 0`!
    have hV0_only1 : ∀ u : Fin 8, u ≠ 1 → pderivFrac u (V b 0) = 0 := fun u hu1 ↦ by
      by_cases h0 : (loPerm 0).symm u ∉ ({4, 5, 6} : Finset (Fin 8))
      · exact hV_d_zero b 0 0 u h0
      · have h1 : (loPerm 1).symm u ∉ ({4, 5, 6} : Finset (Fin 8)) := by
          fin_cases u <;> simp_all [loPerm, loPermInvFun]
        exact hV_d_zero b 1 0 u h1
    have hne1 : loPerm 0 j ≠ 1 := fun h ↦ hj4 ((loPerm 0).injective (by simpa [loPerm, loPermFun] using h))
    have h0 := hV0_only1 (loPerm 0 j) hne1
    rw [show (0 : Fin 6) = edgeSlot 0 0 from rfl, hV_perm b 0 0, pderivFrac_ratPerm,
      Equiv.symm_apply_apply] at h0
    exact (ratPerm (loPerm 0)).injective (by rw [h0, map_zero])
  -- Furthermore, `d.omega0⁻¹ 1 b = ratPerm (swap 4 5) (d.omega0⁻¹ 0 b)` and `d.omega0⁻¹ 2 b = ratPerm (swap 4 6) (d.omega0⁻¹ 0 b)`!
  -- Because `V b 1` (`edgeSlot 0 1` = `edgeSlot 2 0`) and `V b 3` (`edgeSlot 0 2` = `edgeSlot 3 0`), AND `loPerm 3 = id`!
  have hratPerm_eq_of_only4 : ∀ (b : Fin 3) (σ₁ σ₂ : Fin 8 ≃ Fin 8),
      σ₁ 4 = σ₂ 4 → ratPerm σ₁ (d.omega0⁻¹ 0 b) = ratPerm σ₂ (d.omega0⁻¹ 0 b) := by
    intro b σ₁ σ₂ h4
    obtain ⟨p, q, hq0, -, hpv, hqv, heq⟩ :=
      exists_vars_subset_of_pderivFrac_eq_zero (S := {4}) (fun j hj ↦ hf0_only4 b j (by simpa using hj))
    rw [heq, map_div₀, map_div₀, ratPerm_toRat, ratPerm_toRat, ratPerm_toRat, ratPerm_toRat]
    congr 1 <;> (
      apply congrArg toRat
      rw [rename_eq_aeval, rename_eq_aeval]
      exact aeval_congr_vars fun (v : Fin 8) hv ↦ by
        have hv4 : v = 4 := by
          have := (by first | exact hpv hv | exact hqv hv : v ∈ ({4} : Finset (Fin 8)))
          simpa using this
        subst hv4; exact congrArg MvPolynomial.X h4)
  have hratPerm_comp : ∀ (σ₁ σ₂ : Fin 8 ≃ Fin 8) (x : RatF (Fin 8) K),
      ratPerm σ₂ (ratPerm σ₁ x) = ratPerm (σ₁.trans σ₂) x := fun σ₁ σ₂ x ↦ by
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 8) K) x
    change ratPerm σ₂ (ratPerm σ₁ (toRat p / toRat q)) = ratPerm (σ₁.trans σ₂) (toRat p / toRat q)
    simp only [map_div₀, ratPerm_toRat, rename_rename]; rfl
  have hratPerm_lo3 : ∀ x : RatF (Fin 8) K, ratPerm (loPerm 3) x = x := fun x ↦ by
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 8) K) x
    change ratPerm (loPerm 3) (toRat p / toRat q) = toRat p / toRat q
    have hren_id : ∀ F : MvPolynomial (Fin 8) K, rename (loPerm 3) F = F := fun F ↦ by
      change rename id F = F; rw [rename_id]; rfl
    simp only [map_div₀, ratPerm_toRat, hren_id]
  have hV_all_eq : ∀ (b : Fin 3) (m : Fin 6),
      V b m = ratPerm (Equiv.swap (4 : Fin 8) ⟨1 + m.val, by omega⟩) (d.omega0⁻¹ 0 b) := by
    intro b m
    have h1_eq : d.omega0⁻¹ 1 b = ratPerm (Equiv.swap (4 : Fin 8) 5) (d.omega0⁻¹ 0 b) := by
      have h := (hV_perm b 0 1).symm.trans (hV_perm b 2 0)
      apply (ratPerm (loPerm 0)).injective
      rw [h, hratPerm_comp]
      exact hratPerm_eq_of_only4 b _ _ (by decide)
    have h2_eq : d.omega0⁻¹ 2 b = ratPerm (Equiv.swap (4 : Fin 8) 6) (d.omega0⁻¹ 0 b) := by
      have h := (hV_perm b 0 2).symm.trans (hV_perm b 3 0)
      apply (ratPerm (loPerm 0)).injective
      rw [h, hratPerm_comp]
      exact hratPerm_eq_of_only4 b _ _ (by decide)
    have hfin6 : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by decide
    rcases hfin6 m with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (0 : Fin 6) = edgeSlot 0 0 from rfl, hV_perm b 0 0]
      exact hratPerm_eq_of_only4 b _ _ (by decide)
    · rw [show (1 : Fin 6) = edgeSlot 2 0 from rfl, hV_perm b 2 0]
      exact hratPerm_eq_of_only4 b _ _ (by decide)
    · rw [show (2 : Fin 6) = edgeSlot 1 1 from rfl, hV_perm b 1 1, h1_eq, hratPerm_comp]
      exact hratPerm_eq_of_only4 b _ _ (by decide)
    · rw [show (3 : Fin 6) = edgeSlot 3 0 from rfl, hV_perm b 3 0]
      exact hratPerm_eq_of_only4 b _ _ (by decide)
    · rw [show (4 : Fin 6) = edgeSlot 3 1 from rfl, hV_perm b 3 1, h1_eq, hratPerm_comp]
      exact hratPerm_eq_of_only4 b _ _ (by decide)
    · rw [show (5 : Fin 6) = edgeSlot 3 2 from rfl, hV_perm b 3 2, h2_eq, hratPerm_comp]
      exact hratPerm_eq_of_only4 b _ _ (by decide)
  -- Step 4: `z_b = d.omega0⁻¹ 0 b` is a QUADRATIC polynomial in `X 4`!
  -- From `d.omega0 *ᵥ (fun k ↦ d.omega0⁻¹ k b) = Pi.single b 1`, we get the PDE on `d.Phi`:
  have hPhi_pde : ∀ b : Fin 3,
      toRat (X (0 : Fin 8) ^ b.val) * pderivFrac 0 d.Phi +
      ∑ k : Fin 3, d.omega0⁻¹ k b * pderivFrac (ParityPencilData.evenSlot3 k) d.Phi = 0 := by
    intro b
    have hpd0_ne : pderivFrac 0 d.Phi ≠ 0 := d.pderivFrac_Phi_ne_zero hirr hvars (by decide)
    have h1 : ∀ k : Fin 3, pderivFrac (ParityPencilData.evenSlot3 k) d.Phi =
        -pderivFrac 0 d.Phi * (d.omega0 0 k + d.omega0 1 k * toRat (X 0) + d.omega0 2 k * toRat (X 0) ^ 2) := by
      intro k
      have hr := d.neg_pderivFrac_Phi_div_zero hirr hvars k
      field_simp [hpd0_ne] at hr ⊢
      linear_combination -hr
    have hinv_row : ∀ r : Fin 3, ∑ k : Fin 3, d.omega0 r k * d.omega0⁻¹ k b = if r = b then 1 else 0 := by
      intro r
      have h := congrFun (congrFun (mul_nonsing_inv d.omega0 (isUnit_iff_ne_zero.mpr hp3)) r) b
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    simp_rw [h1]
    have hsum : ∑ k : Fin 3, d.omega0⁻¹ k b *
        (-pderivFrac 0 d.Phi * (d.omega0 0 k + d.omega0 1 k * toRat (X 0) + d.omega0 2 k * toRat (X 0) ^ 2)) =
      -pderivFrac 0 d.Phi *
        ((∑ k : Fin 3, d.omega0 0 k * d.omega0⁻¹ k b) +
         (∑ k : Fin 3, d.omega0 1 k * d.omega0⁻¹ k b) * toRat (X 0) +
         (∑ k : Fin 3, d.omega0 2 k * d.omega0⁻¹ k b) * toRat (X 0) ^ 2) := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]; ring
    rw [hsum, hinv_row 0, hinv_row 1, hinv_row 2]
    fin_cases b <;> simp [toRat_one, map_pow] <;> ring
  -- Differentiate the Wronskian form 3 times wrt `X 4` to show `d.omega0⁻¹ 0 b = quadAt (L e_b) 4`!
  have hz_quad : ∀ b : Fin 3, ∃ c : Fin 3 → K, d.omega0⁻¹ 0 b = quadAt c 4 := by
    intro b
    let W : Fin 8 → MvPolynomial (Fin 8) K := fun s ↦ d.B * pderiv s d.A - d.A * pderiv s d.B
    have hW_rel : d.omega0⁻¹ 0 b * toRat (W 4) =
        -(toRat (X (0 : Fin 8) ^ b.val) * toRat (W 0) +
          d.omega0⁻¹ 1 b * toRat (W 5) + d.omega0⁻¹ 2 b * toRat (W 6)) := by
      have h := hPhi_pde b
      rw [Fin.sum_univ_three] at h
      simp only [ParityPencilData.evenSlot3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, d.pderivFrac_Phi_eq] at h
      have hBne : toRat d.B ≠ 0 := toRat_ne_zero_iff.mpr (d.B_ne_zero hirr hvars)
      have h' := congrArg (· * toRat d.B ^ 2) h
      field_simp [hBne] at h'
      simp only [W] at h' ⊢
      linear_combination h'
    have hW4_d4 : pderivFrac 4 (toRat (W 4)) = 0 := by
      have hW4_eq : W 4 = evalVarZero 4 d.B * pderiv 4 d.A - evalVarZero 4 d.A * pderiv 4 d.B := by
        have hA := eq_pderiv_mul_X_add_of_deg_le_one (d.hA_MA 4)
        have hB := eq_pderiv_mul_X_add_of_deg_le_one (d.hB_MA 4)
        calc W 4 = (pderiv 4 d.B * X 4 + evalVarZero 4 d.B) * pderiv 4 d.A -
              (pderiv 4 d.A * X 4 + evalVarZero 4 d.A) * pderiv 4 d.B := by
                simp only [W]; rw [← hA, ← hB]
          _ = _ := by ring
      rw [hW4_eq, pderivFrac_toRat]
      have h4not : (4 : Fin 8) ∉ (evalVarZero 4 d.B * pderiv 4 d.A - evalVarZero 4 d.A * pderiv 4 d.B).vars := by
        intro h4; classical
        rcases mem_union.mp (vars_sub_subset _ h4) with h | h
        · rcases mem_union.mp (vars_mul _ _ h) with h1 | h1
          · exact notMem_vars_evalVarZero 4 d.B h1
          · exact notMem_vars_pderiv_of_deg_le_one (d.hA_MA 4) h1
        · rcases mem_union.mp (vars_mul _ _ h) with h1 | h1
          · exact notMem_vars_evalVarZero 4 d.A h1
          · exact notMem_vars_pderiv_of_deg_le_one (d.hB_MA 4) h1
      rw [pderiv_eq_zero_of_notMem_vars h4not, toRat_zero]
    have hW_deg4 : ∀ s : Fin 8, (W s).degreeOf 4 ≤ 2 := fun s ↦ by
      refine (degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le 4 _ _).trans ?_
        have := d.hB_MA 4; have := (degreeOf_pderiv_le_local 4 s d.A).trans (d.hA_MA 4); omega
      · refine (degreeOf_mul_le 4 _ _).trans ?_
        have := d.hA_MA 4; have := (degreeOf_pderiv_le_local 4 s d.B).trans (d.hB_MA 4); omega
    have h1_d4 : pderivFrac 4 (d.omega0⁻¹ 1 b) = 0 := by
      have h1 : d.omega0⁻¹ 1 b = ratPerm (Equiv.swap (4 : Fin 8) 5) (d.omega0⁻¹ 0 b) := by
        have h := hV_all_eq b 4
        rw [show (4 : Fin 6) = edgeSlot 3 1 from rfl, hV_perm b 3 1, hratPerm_lo3] at h; exact h
      rw [h1, pderivFrac_ratPerm]
      have : (Equiv.swap (4 : Fin 8) 5).symm 4 = 5 := by decide
      rw [this, hf0_only4 b 5 (by decide), map_zero]
    have h2_d4 : pderivFrac 4 (d.omega0⁻¹ 2 b) = 0 := by
      have h2 : d.omega0⁻¹ 2 b = ratPerm (Equiv.swap (4 : Fin 8) 6) (d.omega0⁻¹ 0 b) := by
        have h := hV_all_eq b 5
        rw [show (5 : Fin 6) = edgeSlot 3 2 from rfl, hV_perm b 3 2, hratPerm_lo3] at h; exact h
      rw [h2, pderivFrac_ratPerm]
      have : (Equiv.swap (4 : Fin 8) 6).symm 4 = 6 := by decide
      rw [this, hf0_only4 b 6 (by decide), map_zero]
    have hx0_d4 : pderivFrac 4 (toRat (X (0 : Fin 8) ^ b.val : MvPolynomial (Fin 8) K)) = 0 := by
      rw [pderivFrac_toRat]
      have h0 : pderiv 4 (X (0 : Fin 8) ^ b.val : MvPolynomial (Fin 8) K) = 0 := by
        fin_cases b <;> simp [sq, Derivation.leibniz, pderiv_X, Pi.single_apply]
      rw [h0, toRat_zero]
    have hconst_d4_3 : ∀ (c f : RatF (Fin 8) K), pderivFrac 4 c = 0 →
        pderivFrac 4 (pderivFrac 4 (pderivFrac 4 (c * f))) =
          c * pderivFrac 4 (pderivFrac 4 (pderivFrac 4 f)) := fun c f hc ↦ by
      simp only [pderivFrac_mul, hc, zero_mul, zero_add]
    have h3 : pderivFrac 4 (pderivFrac 4 (pderivFrac 4 (d.omega0⁻¹ 0 b))) * toRat (W 4) = 0 := by
      have h := congrArg (fun t ↦ pderivFrac 4 (pderivFrac 4 (pderivFrac 4 t))) hW_rel
      have hl : pderivFrac 4 (pderivFrac 4 (pderivFrac 4 (d.omega0⁻¹ 0 b * toRat (W 4)))) =
          pderivFrac 4 (pderivFrac 4 (pderivFrac 4 (d.omega0⁻¹ 0 b))) * toRat (W 4) := by
        rw [mul_comm, hconst_d4_3 _ _ hW4_d4, mul_comm]
      have hr : pderivFrac 4 (pderivFrac 4 (pderivFrac 4 (-(toRat (X (0 : Fin 8) ^ b.val) * toRat (W 0) +
          d.omega0⁻¹ 1 b * toRat (W 5) + d.omega0⁻¹ 2 b * toRat (W 6))))) = 0 := by
        simp only [pderivFrac_neg, pderivFrac_add, hconst_d4_3 _ _ hx0_d4, hconst_d4_3 _ _ h1_d4,
          hconst_d4_3 _ _ h2_d4, pderivFrac_toRat,
          pderiv_cube_eq_zero_of_deg_le_two 4 (hW_deg4 0),
          pderiv_cube_eq_zero_of_deg_le_two 4 (hW_deg4 5),
          pderiv_cube_eq_zero_of_deg_le_two 4 (hW_deg4 6), toRat_zero, mul_zero, add_zero, neg_zero]
      rw [hl, hr] at h; exact h
    have hW4_ne : toRat (W 4) ≠ 0 := toRat_ne_zero_iff.mpr (d.wronskian_even_ne_zero hirr hvars (by decide))
    exact exists_quad_of_pderivFrac_cube_eq_zero 4 (hf0_only4 b) ((mul_eq_zero.mp h3).resolve_right hW4_ne)
  -- Assemble the `K`-linear map `L : (Fin 3 → K) →ₗ[K] (Fin 3 → K)` sending `e_b ↦ c_b`!
  let cBasis : Fin 3 → Fin 3 → K := fun b ↦ (hz_quad b).choose
  have hcBasis_eq : ∀ b : Fin 3, d.omega0⁻¹ 0 b = quadAt (cBasis b) 4 := fun b ↦ (hz_quad b).choose_spec
  have hV_quad : ∀ (b : Fin 3) (m : Fin 6), V b m = quadAt (cBasis b) ⟨1 + m.val, by omega⟩ := fun b m ↦ by
    rw [hV_all_eq b m, hcBasis_eq b]
    simp only [quadAt, map_add, map_mul, map_pow, ratPerm_algebraMap, ratPerm_toRat, rename_X,
      Equiv.swap_apply_left]
  have hom_inv_quad : ∀ (b k : Fin 3), d.omega0⁻¹ k b = quadAt (cBasis b) (ParityPencilData.evenSlot3 k) := by
    intro b k
    have h := hV_quad b (edgeSlot 3 k)
    rw [hV_perm b 3 k, hratPerm_lo3] at h
    have hslot : (⟨1 + (edgeSlot 3 k).val, by omega⟩ : Fin 8) = ParityPencilData.evenSlot3 k := by
      fin_cases k <;> rfl
    rwa [hslot] at h
  let L : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
    { toFun := fun u i ↦ u 0 * cBasis 0 i + u 1 * cBasis 1 i + u 2 * cBasis 2 i
      map_add' := fun u v ↦ by ext i; simp only [Pi.add_apply]; ring
      map_smul' := fun c u ↦ by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hPhi_L : ∀ u : Fin 3 → K,
      quadAt u 0 * pderivFrac 0 d.Phi +
      ∑ k : Fin 3, quadAt (L u) (ParityPencilData.evenSlot3 k) *
        pderivFrac (ParityPencilData.evenSlot3 k) d.Phi = 0 := by
    intro u
    have hqL : ∀ s : Fin 8, quadAt (L u) s =
        algebraMap K (RatF (Fin 8) K) (u 0) * quadAt (cBasis 0) s +
        algebraMap K (RatF (Fin 8) K) (u 1) * quadAt (cBasis 1) s +
        algebraMap K (RatF (Fin 8) K) (u 2) * quadAt (cBasis 2) s := fun s ↦ by
      simp only [quadAt, L, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_mul]; ring
    have hq0 : quadAt u 0 =
        algebraMap K (RatF (Fin 8) K) (u 0) * toRat (X (0 : Fin 8) ^ (0 : Fin 3).val) +
        algebraMap K (RatF (Fin 8) K) (u 1) * toRat (X (0 : Fin 8) ^ (1 : Fin 3).val) +
        algebraMap K (RatF (Fin 8) K) (u 2) * toRat (X (0 : Fin 8) ^ (2 : Fin 3).val) := by
      simp [quadAt, toRat_one, map_pow]
    have h0 := hPhi_pde 0; have h1 := hPhi_pde 1; have h2 := hPhi_pde 2
    simp only [hom_inv_quad] at h0 h1 h2
    rw [hq0, Fin.sum_univ_three]
    simp only [hqL]
    rw [Fin.sum_univ_three] at h0 h1 h2
    linear_combination algebraMap K (RatF (Fin 8) K) (u 0) * h0 +
      algebraMap K (RatF (Fin 8) K) (u 1) * h1 + algebraMap K (RatF (Fin 8) K) (u 2) * h2
  -- Step 5: `L` is an injective `sl₂(K)` Lie algebra automorphism ⇒ `L = sl2Ad g0`!
  have hL_inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have h := hPhi_L u
    rw [hu] at h
    have hq0 : ∀ s : Fin 8, quadAt (0 : Fin 3 → K) s = 0 := fun s ↦ by simp [quadAt]
    simp only [hq0, zero_mul, Finset.sum_const_zero, add_zero] at h
    have hq := (mul_eq_zero.mp h).resolve_right (d.pderivFrac_Phi_ne_zero hirr hvars (by decide))
    obtain ⟨c0, c1, c2⟩ := poly_deg2_eq_zero_of_pderivFrac 0 (pderivFrac_C 0 _) (pderivFrac_C 0 _)
      (pderivFrac_C 0 _) hq
    have hinj := (algebraMap K (RatF (Fin 8) K)).injective
    ext i; fin_cases i
    · exact hinj (by simpa using c0)
    · exact hinj (by simpa using c1)
    · exact hinj (by simpa using c2)
  have hL_br : ∀ u v : Fin 3 → K, L (sl2Bracket u v) = sl2Bracket (L u) (L v) := by
    intro u v
    let vec : (Fin 3 → K) → Fin 8 → Fin 3 → K := fun w s ↦ if s = 0 then w else L w
    have hD_ann : ∀ w : Fin 3 → K, ∑ s ∈ evenSlots, quadAt (vec w s) s * pderivFrac s d.Phi = 0 := fun w ↦ by
      rw [show (evenSlots : Finset (Fin 8)) = {0, 4, 5, 6} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      have h := hPhi_L w; rw [Fin.sum_univ_three] at h
      simpa only [vec, ↓reduceIte, show (4 : Fin 8) ≠ 0 by decide, show (5 : Fin 8) ≠ 0 by decide,
        show (6 : Fin 8) ≠ 0 by decide, ParityPencilData.evenSlot3, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, add_assoc] using h
    have hcomm := diag_quad_commutator evenSlots (vec u) (vec v) d.Phi
    rw [hD_ann u, hD_ann v] at hcomm
    simp only [pderivFrac_zero, mul_zero, Finset.sum_const_zero, sub_self] at hcomm
    -- Subtract `hD_ann (sl2Bracket u v)` to cancel slot `0`!
    have hdiff : ∑ k : Fin 3,
        quadAt (L (sl2Bracket u v) - sl2Bracket (L u) (L v)) (ParityPencilData.evenSlot3 k) *
          pderivFrac (ParityPencilData.evenSlot3 k) d.Phi = 0 := by
      have h1 := hD_ann (sl2Bracket u v)
      have h2 := hcomm.symm
      rw [show (evenSlots : Finset (Fin 8)) = {0, 4, 5, 6} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton] at h1 h2
      simp only [vec, ↓reduceIte, show (4 : Fin 8) ≠ 0 by decide, show (5 : Fin 8) ≠ 0 by decide,
        show (6 : Fin 8) ≠ 0 by decide] at h1 h2
      rw [Fin.sum_univ_three]
      simp only [ParityPencilData.evenSlot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hqs : ∀ s : Fin 8, quadAt (L (sl2Bracket u v) - sl2Bracket (L u) (L v)) s =
          quadAt (L (sl2Bracket u v)) s - quadAt (sl2Bracket (L u) (L v)) s := fun s ↦ by
        simp only [quadAt, Pi.sub_apply, map_sub]; ring
      simp only [hqs]
      linear_combination h1 - h2
    -- Divide by `-∂₀ Φ`, compare coefficients of `1, X₀, X₀²`, and invert `d.omega0`!
    set w := L (sl2Bracket u v) - sl2Bracket (L u) (L v)
    have hpd0_ne : pderivFrac 0 d.Phi ≠ 0 := d.pderivFrac_Phi_ne_zero hirr hvars (by decide)
    have hmul0 : d.omega0 *ᵥ (fun k : Fin 3 ↦ quadAt w (ParityPencilData.evenSlot3 k)) = 0 := by
      have h0 : (∑ k : Fin 3, d.omega0 0 k * quadAt w (ParityPencilData.evenSlot3 k)) +
          (∑ k : Fin 3, d.omega0 1 k * quadAt w (ParityPencilData.evenSlot3 k)) * toRat (X 0) +
          (∑ k : Fin 3, d.omega0 2 k * quadAt w (ParityPencilData.evenSlot3 k)) * toRat (X 0) ^ 2 = 0 := by
        have h1 : ∀ k : Fin 3, pderivFrac (ParityPencilData.evenSlot3 k) d.Phi =
            -pderivFrac 0 d.Phi * (d.omega0 0 k + d.omega0 1 k * toRat (X 0) + d.omega0 2 k * toRat (X 0) ^ 2) := by
          intro k; have hr := d.neg_pderivFrac_Phi_div_zero hirr hvars k
          field_simp [hpd0_ne] at hr ⊢; linear_combination -hr
        simp_rw [h1] at hdiff
        have hfac : (-pderivFrac 0 d.Phi) *
            ((∑ k : Fin 3, d.omega0 0 k * quadAt w (ParityPencilData.evenSlot3 k)) +
             (∑ k : Fin 3, d.omega0 1 k * quadAt w (ParityPencilData.evenSlot3 k)) * toRat (X 0) +
             (∑ k : Fin 3, d.omega0 2 k * quadAt w (ParityPencilData.evenSlot3 k)) * toRat (X 0) ^ 2) = 0 := by
          rw [Fin.sum_univ_three] at hdiff
          rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
          linear_combination hdiff
        exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr hpd0_ne)
      have hd0 : ∀ r : Fin 3, pderivFrac 0 (∑ k : Fin 3, d.omega0 r k * quadAt w (ParityPencilData.evenSlot3 k)) = 0 := by
        intro r
        rw [pderivFrac_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [pderivFrac_mul, hom_only456 r k 0 (by decide),
          pderivFrac_quadAt_ne w (show (0 : Fin 8) ≠ ParityPencilData.evenSlot3 k by fin_cases k <;> decide)]
        ring
      obtain ⟨r0, r1, r2⟩ := poly_deg2_eq_zero_of_pderivFrac 0 (hd0 0) (hd0 1) (hd0 2) h0
      ext r; fin_cases r
      · exact r0
      · exact r1
      · exact r2
    have hqw0 := congrArg (d.omega0⁻¹ *ᵥ ·) hmul0
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp3), one_mulVec, mulVec_zero] at hqw0
    have hq4 : quadAt w 4 = 0 := congrFun hqw0 0
    obtain ⟨w0, w1, w2⟩ := poly_deg2_eq_zero_of_pderivFrac 4 (pderivFrac_C 4 _) (pderivFrac_C 4 _)
      (pderivFrac_C 4 _) hq4
    have hinj := (algebraMap K (RatF (Fin 8) K)).injective
    have hw_zero : w = 0 := by
      ext i; fin_cases i
      · exact hinj (by simpa using w0)
      · exact hinj (by simpa using w1)
      · exact hinj (by simpa using w2)
    exact sub_eq_zero.mp hw_zero
  obtain ⟨g0_sl, hg0_det, hL_ad⟩ := sl2_aut_inner L hL_inj hL_br
  have hPhi_ad : ∀ u : Fin 3 → K,
      quadAt u 0 * pderivFrac 0 (toRat d.A / toRat d.B) +
      ∑ k : Fin 3, quadAt (sl2Ad g0_sl u) (ParityPencilData.evenSlot3 k) *
        pderivFrac (ParityPencilData.evenSlot3 k) (toRat d.A / toRat d.B) = 0 := fun u ↦ by
    simpa only [ParityPencilData.Phi, hL_ad u] using hPhi_L u
  obtain ⟨⟨αA, βA, hA_span⟩, ⟨αB, βB, hB_span⟩⟩ := twisted_sl2_even_span
    d.hA_MA d.hB_MA d.hA_vars d.hB_vars (d.isRelPrime_A_B hirr hvars)
    (d.A_ne_zero hirr hvars) (d.B_ne_zero hirr hvars)
    (fun s hs ↦ d.wronskian_even_ne_zero hirr hvars hs) hg0_det hPhi_ad
  -- Step 6: Odd pencil `Ψ` via `hU_up` evaluated on `V b`!
  have hV_up : ∀ (b : Fin 3) (u : Fin 4),
      ∑ k : Fin 3, (evenJac d ⟨4 + u.val, by omega⟩ ⟨1 + (starSlot u k).val, by omega⟩ /
        evenJac d ⟨4 + u.val, by omega⟩ 7) * quadAt (cBasis b) ⟨1 + (starSlot u k).val, by omega⟩ =
      ∑ k : Fin 3, (evenJac d 4 ⟨1 + (starSlot 0 k).val, by omega⟩ /
        evenJac d 4 7) * quadAt (cBasis b) ⟨1 + (starSlot 0 k).val, by omega⟩ := by
    intro b u
    simp_rw [← hV_quad b]
    simp only [V, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    set c : RatF (Fin 8) K := M0⁻¹ a b
    have h1 := hU_up a u
    have hL : ∑ x : Fin 3, evenJac d ⟨4 + u.val, by omega⟩ ⟨1 + (starSlot u x).val, by omega⟩ /
          evenJac d ⟨4 + u.val, by omega⟩ 7 * (c * U a (starSlot u x)) =
        c * ∑ x : Fin 3, (evenJac d ⟨4 + u.val, by omega⟩ ⟨1 + (starSlot u x).val, by omega⟩ /
          evenJac d ⟨4 + u.val, by omega⟩ 7) * U a (starSlot u x) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    have hR : ∑ x : Fin 3, evenJac d 4 ⟨1 + (starSlot 0 x).val, by omega⟩ /
          evenJac d 4 7 * (c * U a (starSlot 0 x)) =
        c * ∑ x : Fin 3, (evenJac d 4 ⟨1 + (starSlot 0 x).val, by omega⟩ /
          evenJac d 4 7) * U a (starSlot 0 x) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hL, hR, h1]
  -- Define `qRat b := -(RHS of hV_up)` (`u = 0` uses `{1, 2, 3, 7}`, `u = 1` uses `{1, 4, 5, 7}`, `u = 2` uses `{2, 4, 6, 7}`,
  -- whose intersection is `{7}`!), so `qRat b` depends ONLY on `X 7`!
  let qRat : Fin 3 → RatF (Fin 8) K := fun b ↦
    -(∑ k : Fin 3, (evenJac d 4 ⟨1 + (starSlot 0 k).val, by omega⟩ / evenJac d 4 7) *
        quadAt (cBasis b) ⟨1 + (starSlot 0 k).val, by omega⟩)
  have hup_vars_only : ∀ (u : Fin 4) (j : Fin 8),
      j ≠ 7 → (∀ k : Fin 3, j ≠ ⟨1 + (starSlot u k).val, by omega⟩) →
      pderivFrac j (evenCubeFun d ⟨4 + u.val, by omega⟩) = 0 := by
    intro u j hj7 hjk
    have hnotin : ∀ s ∈ oddSlots, evenCubeMap ⟨4 + u.val, by omega⟩ s ≠ j := fun s hs heq ↦ by
      have hs' : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 7 := by
        have : s ∈ ({1, 2, 3, 7} : Finset (Fin 8)) := hs; simp at this; tauto
      rcases hs' with rfl | rfl | rfl | rfl
      · exact hjk 0 (by fin_cases u <;> simpa [evenCubeMap, evenCubeSlot, starSlot] using heq.symm)
      · exact hjk 1 (by fin_cases u <;> simpa [evenCubeMap, evenCubeSlot, starSlot] using heq.symm)
      · exact hjk 2 (by fin_cases u <;> simpa [evenCubeMap, evenCubeSlot, starSlot] using heq.symm)
      · exact hj7 (by fin_cases u <;> simpa [evenCubeMap, evenCubeSlot] using heq.symm)
    have hD : j ∉ (rename (evenCubeMap ⟨4 + u.val, by omega⟩) d.D).vars := fun h ↦ by
      obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp (vars_rename _ _ h); exact hnotin s (d.hD_vars hs) heq
    have hC : j ∉ (rename (evenCubeMap ⟨4 + u.val, by omega⟩) d.C_p).vars := fun h ↦ by
      obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp (vars_rename _ _ h); exact hnotin s (d.hC_vars hs) heq
    simp only [evenCubeFun, show ¬((4 + u.val : ℕ) < 4) by omega, ↓reduceIte,
      pderivFrac_div, pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars hD,
      pderiv_eq_zero_of_notMem_vars hC, toRat_zero, zero_mul, mul_zero, sub_self, zero_div]
  have hqRat_only7 : ∀ (b : Fin 3) (j : Fin 8), j ≠ 7 → pderivFrac j (qRat b) = 0 := by
    intro b j hj7
    have hu_ex : ∃ u : Fin 4, ∀ k : Fin 3, j ≠ ⟨1 + (starSlot u k).val, by omega⟩ := by
      fin_cases j
      · exact ⟨0, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact absurd rfl hj7
    obtain ⟨u, hu⟩ := hu_ex
    have hq_u : qRat b = -(∑ k : Fin 3, (evenJac d ⟨4 + u.val, by omega⟩ ⟨1 + (starSlot u k).val, by omega⟩ /
        evenJac d ⟨4 + u.val, by omega⟩ 7) * quadAt (cBasis b) ⟨1 + (starSlot u k).val, by omega⟩) := by
      rw [hV_up b u]
    rw [hq_u, pderivFrac_neg, pderivFrac_sum]
    rw [Finset.sum_eq_zero, neg_zero]
    intro k _
    rw [pderivFrac_mul, pderivFrac_quadAt_ne (cBasis b) (hu k), mul_zero, add_zero,
      pderivFrac_div, evenJac, evenJac, pderivFrac_comm j, hup_vars_only u j hj7 hu,
      pderivFrac_comm j 7, hup_vars_only u j hj7 hu, pderivFrac_zero, pderivFrac_zero]
    ring
  -- Notice `evenCubeFun d 4 = d.Psi` (since `evenCubeMap 4` is the identity on `oddSlots`!)
  have heven4_Psi : evenCubeFun d 4 = d.Psi := by
    have hid : ∀ F : MvPolynomial (Fin 8) K, F.vars ⊆ oddSlots → rename (evenCubeMap 4) F = F := fun F hF ↦ by
      rw [rename_eq]
      have : aeval (X ∘ evenCubeMap 4) F = aeval (X : Fin 8 → MvPolynomial (Fin 8) K) F :=
        aeval_congr_vars fun v hv ↦ by
          have : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 7 := by
            have : v ∈ ({1, 2, 3, 7} : Finset (Fin 8)) := hF hv; simp at this; tauto
          rcases this with rfl | rfl | rfl | rfl <;> rfl
      rwa [aeval_X_left_apply] at this
    simp only [evenCubeFun, show ¬((4 : Fin 8).val < 4) by decide, ↓reduceIte,
      hid d.D d.hD_vars, hid d.C_p d.hC_vars, ParityPencilData.Psi]
  have hPsi_pde_b : ∀ b : Fin 3,
      quadAt (cBasis b) 1 * pderivFrac 1 d.Psi +
      quadAt (cBasis b) 2 * pderivFrac 2 d.Psi +
      quadAt (cBasis b) 3 * pderivFrac 3 d.Psi +
      qRat b * pderivFrac 7 d.Psi = 0 := by
    intro b
    have hpd7 : pderivFrac 7 d.Psi ≠ 0 := d.pderivFrac_Psi_ne_zero hirr hvars (by decide)
    have hJ4 : ∀ s : Fin 8, evenJac d 4 s = pderivFrac s d.Psi := fun s ↦ by
      simp only [evenJac, heven4_Psi]
    simp only [qRat, Fin.sum_univ_three, starSlot, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hJ4]
    change quadAt (cBasis b) 1 * pderivFrac 1 d.Psi +
      quadAt (cBasis b) 2 * pderivFrac 2 d.Psi +
      quadAt (cBasis b) 3 * pderivFrac 3 d.Psi +
      -((pderivFrac 1 d.Psi / pderivFrac 7 d.Psi) * quadAt (cBasis b) 1 +
        (pderivFrac 2 d.Psi / pderivFrac 7 d.Psi) * quadAt (cBasis b) 2 +
        (pderivFrac 3 d.Psi / pderivFrac 7 d.Psi) * quadAt (cBasis b) 3) * pderivFrac 7 d.Psi = 0
    field_simp [hpd7]; ring
  -- Differentiate 3 times wrt `X 7` to show `qRat b = quadAt (qBasis b) 7`!
  have hq_quad : ∀ b : Fin 3, ∃ c : Fin 3 → K, qRat b = quadAt c 7 := by
    intro b
    let W : Fin 8 → MvPolynomial (Fin 8) K := fun s ↦ d.C_p * pderiv s d.D - d.D * pderiv s d.C_p
    have hW_rel : qRat b * toRat (W 7) =
        -(quadAt (cBasis b) 1 * toRat (W 1) + quadAt (cBasis b) 2 * toRat (W 2) +
          quadAt (cBasis b) 3 * toRat (W 3)) := by
      have h := hPsi_pde_b b
      simp only [d.pderivFrac_Psi_eq] at h
      have hC_ne : toRat d.C_p ≠ 0 := toRat_ne_zero_iff.mpr (d.C_ne_zero hirr hvars)
      field_simp [hC_ne] at h
      simp only [W] at h ⊢
      linear_combination h
    have hW7_d7 : pderivFrac 7 (toRat (W 7)) = 0 := by
      have hW7_eq : W 7 = evalVarZero 7 d.C_p * pderiv 7 d.D - evalVarZero 7 d.D * pderiv 7 d.C_p := by
        have hC := eq_pderiv_mul_X_add_of_deg_le_one (d.hC_MA 7)
        have hD := eq_pderiv_mul_X_add_of_deg_le_one (d.hD_MA 7)
        calc W 7 = (pderiv 7 d.C_p * X 7 + evalVarZero 7 d.C_p) * pderiv 7 d.D -
            (pderiv 7 d.D * X 7 + evalVarZero 7 d.D) * pderiv 7 d.C_p := by simp only [W]; rw [← hC, ← hD]
          _ = evalVarZero 7 d.C_p * pderiv 7 d.D - evalVarZero 7 d.D * pderiv 7 d.C_p := by ring
      rw [hW7_eq, pderivFrac_toRat]
      have h7not : (7 : Fin 8) ∉ (evalVarZero 7 d.C_p * pderiv 7 d.D - evalVarZero 7 d.D * pderiv 7 d.C_p).vars := by
        intro h7; classical
        rcases mem_union.mp (vars_sub_subset _ h7) with h | h
        · rcases mem_union.mp (vars_mul _ _ h) with h1 | h1
          · exact notMem_vars_evalVarZero 7 d.C_p h1
          · exact notMem_vars_pderiv_of_deg_le_one (d.hD_MA 7) h1
        · rcases mem_union.mp (vars_mul _ _ h) with h1 | h1
          · exact notMem_vars_evalVarZero 7 d.D h1
          · exact notMem_vars_pderiv_of_deg_le_one (d.hC_MA 7) h1
      rw [pderiv_eq_zero_of_notMem_vars h7not, toRat_zero]
    have hW_deg7 : ∀ s : Fin 8, (W s).degreeOf 7 ≤ 2 := fun s ↦ by
      refine (degreeOf_sub_le 7 _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le 7 _ _).trans ?_
        have := d.hC_MA 7; have := (degreeOf_pderiv_le_local 7 s d.D).trans (d.hD_MA 7); omega
      · refine (degreeOf_mul_le 7 _ _).trans ?_
        have := d.hD_MA 7; have := (degreeOf_pderiv_le_local 7 s d.C_p).trans (d.hC_MA 7); omega
    have hconst_d7_3 : ∀ (c f : RatF (Fin 8) K), pderivFrac 7 c = 0 →
        pderivFrac 7 (pderivFrac 7 (pderivFrac 7 (c * f))) =
          c * pderivFrac 7 (pderivFrac 7 (pderivFrac 7 f)) := fun c f hc ↦ by
      simp only [pderivFrac_mul, hc, zero_mul, zero_add]
    have h3 : pderivFrac 7 (pderivFrac 7 (pderivFrac 7 (qRat b))) * toRat (W 7) = 0 := by
      have h := congrArg (fun t ↦ pderivFrac 7 (pderivFrac 7 (pderivFrac 7 t))) hW_rel
      have hl : pderivFrac 7 (pderivFrac 7 (pderivFrac 7 (qRat b * toRat (W 7)))) =
          pderivFrac 7 (pderivFrac 7 (pderivFrac 7 (qRat b))) * toRat (W 7) := by
        rw [mul_comm, hconst_d7_3 _ _ hW7_d7, mul_comm]
      have hr : pderivFrac 7 (pderivFrac 7 (pderivFrac 7 (-(quadAt (cBasis b) 1 * toRat (W 1) +
          quadAt (cBasis b) 2 * toRat (W 2) + quadAt (cBasis b) 3 * toRat (W 3))))) = 0 := by
        simp only [pderivFrac_neg, pderivFrac_add,
          hconst_d7_3 _ _ (pderivFrac_quadAt_ne (cBasis b) (show (7 : Fin 8) ≠ 1 by decide)),
          hconst_d7_3 _ _ (pderivFrac_quadAt_ne (cBasis b) (show (7 : Fin 8) ≠ 2 by decide)),
          hconst_d7_3 _ _ (pderivFrac_quadAt_ne (cBasis b) (show (7 : Fin 8) ≠ 3 by decide)),
          pderivFrac_toRat,
          pderiv_cube_eq_zero_of_deg_le_two 7 (hW_deg7 1),
          pderiv_cube_eq_zero_of_deg_le_two 7 (hW_deg7 2),
          pderiv_cube_eq_zero_of_deg_le_two 7 (hW_deg7 3), toRat_zero, mul_zero, add_zero, neg_zero]
      rw [hl, hr] at h; exact h
    have hW7_ne : toRat (W 7) ≠ 0 := toRat_ne_zero_iff.mpr (d.wronskian_odd_ne_zero hirr hvars (by decide))
    exact exists_quad_of_pderivFrac_cube_eq_zero 7 (hqRat_only7 b) ((mul_eq_zero.mp h3).resolve_right hW7_ne)
  -- Assemble the linear map `L7 : (Fin 3 → K) →ₗ[K] (Fin 3 → K)` sending `L u ↦ q(u)`!
  let qBasis : Fin 3 → Fin 3 → K := fun b ↦ (hq_quad b).choose
  have hqBasis_eq : ∀ b : Fin 3, qRat b = quadAt (qBasis b) 7 := fun b ↦ (hq_quad b).choose_spec
  let gi0 : K × K × K × K := (g0_sl.2.2.2, -g0_sl.2.1, -g0_sl.2.2.1, g0_sl.1)
  have hL_inv_eq : ∀ w : Fin 3 → K, L (sl2Ad gi0 w) = w := fun w ↦ by
    rw [hL_ad]
    have hg' : g0_sl.1 * g0_sl.2.2.2 - g0_sl.2.1 * g0_sl.2.2.1 = 1 := hg0_det
    have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    ext i; rcases hfin3 i with rfl | rfl | rfl <;>
      simp only [sl2Ad, gi0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · linear_combination (g0_sl.1 * g0_sl.2.2.2 - g0_sl.2.1 * g0_sl.2.2.1 + 1) * w 0 * hg'
    · linear_combination (g0_sl.1 * g0_sl.2.2.2 - g0_sl.2.1 * g0_sl.2.2.1 + 1) * w 1 * hg'
    · linear_combination (g0_sl.1 * g0_sl.2.2.2 - g0_sl.2.1 * g0_sl.2.2.1 + 1) * w 2 * hg'
  let Qmap : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
    { toFun := fun u i ↦ u 0 * qBasis 0 i + u 1 * qBasis 1 i + u 2 * qBasis 2 i
      map_add' := fun u v ↦ by ext i; simp only [Pi.add_apply]; ring
      map_smul' := fun c u ↦ by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let sl2Ad_gi0_lin : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
    { toFun := sl2Ad gi0
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [sl2Ad] <;> ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp [sl2Ad] <;> ring }
  let L7 : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := Qmap.comp sl2Ad_gi0_lin
  have hPsi_L7 : ∀ w : Fin 3 → K,
      quadAt w 1 * pderivFrac 1 d.Psi +
      quadAt w 2 * pderivFrac 2 d.Psi +
      quadAt w 3 * pderivFrac 3 d.Psi +
      quadAt (L7 w) 7 * pderivFrac 7 d.Psi = 0 := by
    intro w
    let u := sl2Ad gi0 w
    have hw_eq : w = L u := (hL_inv_eq w).symm
    have hqL : ∀ s : Fin 8, quadAt w s =
        algebraMap K (RatF (Fin 8) K) (u 0) * quadAt (cBasis 0) s +
        algebraMap K (RatF (Fin 8) K) (u 1) * quadAt (cBasis 1) s +
        algebraMap K (RatF (Fin 8) K) (u 2) * quadAt (cBasis 2) s := fun s ↦ by
      rw [hw_eq]; simp only [quadAt, L, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_mul]; ring
    have hq7 : quadAt (L7 w) 7 =
        algebraMap K (RatF (Fin 8) K) (u 0) * quadAt (qBasis 0) 7 +
        algebraMap K (RatF (Fin 8) K) (u 1) * quadAt (qBasis 1) 7 +
        algebraMap K (RatF (Fin 8) K) (u 2) * quadAt (qBasis 2) 7 := by
      simp only [quadAt, L7, Qmap, sl2Ad_gi0_lin, LinearMap.comp_apply, LinearMap.coe_mk,
        AddHom.coe_mk, u, map_add, map_mul]; ring
    have h0 := hPsi_pde_b 0; have h1 := hPsi_pde_b 1; have h2 := hPsi_pde_b 2
    rw [hqBasis_eq 0] at h0; rw [hqBasis_eq 1] at h1; rw [hqBasis_eq 2] at h2
    rw [hqL 1, hqL 2, hqL 3, hq7]
    linear_combination algebraMap K (RatF (Fin 8) K) (u 0) * h0 +
      algebraMap K (RatF (Fin 8) K) (u 1) * h1 + algebraMap K (RatF (Fin 8) K) (u 2) * h2
  -- Show `L7` is a Lie algebra homomorphism:
  have hL7_br : ∀ u v : Fin 3 → K, L7 (sl2Bracket u v) = sl2Bracket (L7 u) (L7 v) := by
    intro u v
    let vec : (Fin 3 → K) → Fin 8 → Fin 3 → K := fun w s ↦ if s = 7 then L7 w else w
    have hD_ann : ∀ w : Fin 3 → K, ∑ s ∈ oddSlots, quadAt (vec w s) s * pderivFrac s d.Psi = 0 := fun w ↦ by
      rw [show (oddSlots : Finset (Fin 8)) = {1, 2, 3, 7} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simpa only [vec, ↓reduceIte, show (1 : Fin 8) ≠ 7 by decide, show (2 : Fin 8) ≠ 7 by decide,
        show (3 : Fin 8) ≠ 7 by decide, add_assoc] using hPsi_L7 w
    have hcomm := diag_quad_commutator oddSlots (vec u) (vec v) d.Psi
    rw [hD_ann u, hD_ann v] at hcomm
    simp only [pderivFrac_zero, mul_zero, Finset.sum_const_zero, sub_self] at hcomm
    have h1 := hD_ann (sl2Bracket u v)
    have h2 := hcomm.symm
    rw [show (oddSlots : Finset (Fin 8)) = {1, 2, 3, 7} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at h1 h2
    simp only [vec, ↓reduceIte, show (1 : Fin 8) ≠ 7 by decide, show (2 : Fin 8) ≠ 7 by decide,
      show (3 : Fin 8) ≠ 7 by decide] at h1 h2
    have h7 : quadAt (L7 (sl2Bracket u v) - sl2Bracket (L7 u) (L7 v)) 7 * pderivFrac 7 d.Psi = 0 := by
      have hqs : quadAt (L7 (sl2Bracket u v) - sl2Bracket (L7 u) (L7 v)) 7 =
          quadAt (L7 (sl2Bracket u v)) 7 - quadAt (sl2Bracket (L7 u) (L7 v)) 7 := by
        simp only [quadAt, Pi.sub_apply, map_sub]; ring
      rw [hqs]; linear_combination h1 - h2
    have hq7 := (mul_eq_zero.mp h7).resolve_right (d.pderivFrac_Psi_ne_zero hirr hvars (by decide))
    obtain ⟨w0, w1, w2⟩ := poly_deg2_eq_zero_of_pderivFrac 7 (pderivFrac_C 7 _) (pderivFrac_C 7 _)
      (pderivFrac_C 7 _) hq7
    have hinj := (algebraMap K (RatF (Fin 8) K)).injective
    have hw_zero : L7 (sl2Bracket u v) - sl2Bracket (L7 u) (L7 v) = 0 := by
      ext i; fin_cases i
      · exact hinj (by simpa using w0)
      · exact hinj (by simpa using w1)
      · exact hinj (by simpa using w2)
    exact sub_eq_zero.mp hw_zero
  -- Show `L7 ≠ 0` by Vandermonde on `(X 1, X 2, X 3)`!
  have hL7_ne : L7 ≠ 0 := by
    intro h0
    have hE := hPsi_L7 ![1, 0, 0]
    have hH := hPsi_L7 ![0, 1, 0]
    have hF := hPsi_L7 ![0, 0, 1]
    simp only [h0, LinearMap.zero_apply, Pi.zero_apply, quadAt, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, map_one, map_zero, zero_mul, one_mul, add_zero, zero_add] at hE hH hF
    -- Eliminate `∂₂ Ψ, ∂₃ Ψ` to get `(X 2 - X 1) * (X 3 - X 1) * ∂₁ Ψ = 0`!
    have hV : (toRat (X (2 : Fin 8)) - toRat (X 1)) * (toRat (X 3) - toRat (X 1)) * pderivFrac 1 d.Psi = 0 := by
      linear_combination (toRat (X (2 : Fin 8)) * toRat (X 3)) * hE - (toRat (X 2) + toRat (X 3)) * hH + hF
    have hdiff : ∀ a b : Fin 8, a ≠ b → toRat (X a : MvPolynomial (Fin 8) K) - toRat (X b) ≠ 0 :=
      fun a b hab h ↦ by
        have h' : (X a : MvPolynomial (Fin 8) K) - X b = 0 :=
          toRat_injective (by rw [toRat_sub, toRat_zero]; exact h)
        have := congrArg (MvPolynomial.eval (fun i : Fin 8 ↦ if i = a then (1 : K) else 0)) h'
        simp [hab.symm] at this
    exact mul_ne_zero (mul_ne_zero (hdiff 2 1 (by decide)) (hdiff 3 1 (by decide)))
      (d.pderivFrac_Psi_ne_zero hirr hvars (by decide)) hV
  have hL7_inj : Function.Injective L7 := sl2_hom_injective_of_ne_zero L7 hL7_br hL7_ne
  obtain ⟨g7_sl, hg7_det, hL7_ad⟩ := sl2_aut_inner L7 hL7_inj hL7_br
  have hPsi_ad : ∀ w : Fin 3 → K,
      quadAt w 1 * pderivFrac 1 (toRat d.D / toRat d.C_p) +
      quadAt w 2 * pderivFrac 2 (toRat d.D / toRat d.C_p) +
      quadAt w 3 * pderivFrac 3 (toRat d.D / toRat d.C_p) +
      quadAt (sl2Ad g7_sl w) 7 * pderivFrac 7 (toRat d.D / toRat d.C_p) = 0 := fun w ↦ by
    simpa only [ParityPencilData.Psi, hL7_ad w] using hPsi_L7 w
  obtain ⟨⟨γC, δC, hC_span⟩, ⟨γD, δD, hD_span⟩⟩ := twisted_sl2_odd_span
    d.hC_MA d.hD_MA d.hC_vars d.hD_vars (d.isRelPrime_C_D hirr hvars)
    (d.C_ne_zero hirr hvars) (d.D_ne_zero hirr hvars)
    (fun s hs ↦ d.wronskian_odd_ne_zero hirr hvars hs) hg7_det hPsi_ad
  -- Step 7: Combine `A, B` and `C_p, D` into `crPencil` and apply `sBKPγ_of_cr_pencil`!
  let g0' : K × K × K × K := (g0_sl.1, -g0_sl.2.1, -g0_sl.2.2.1, g0_sl.2.2.2)
  let g7' : K × K × K × K := (g7_sl.1, -g7_sl.2.1, -g7_sl.2.2.1, g7_sl.2.2.2)
  have hg0' : gdet g0' ≠ 0 := by
    have : gdet g0' = 1 := by simp only [g0', gdet] at hg0_det ⊢; linear_combination hg0_det
    rw [this]; exact one_ne_zero
  have hg7' : gdet g7' ≠ 0 := by
    have : gdet g7' = 1 := by simp only [g7', gdet] at hg7_det ⊢; linear_combination hg7_det
    rw [this]; exact one_ne_zero
  let c11 := αA * γC - αB * γD
  let c12 := αA * δC - αB * δD
  let c21 := βA * γC - βB * γD
  let c22 := βA * δC - βB * δD
  have hP_cr : P = crPencil c11 c12 c21 c22 g0' g7' := by
    rw [d.hP_eq, hA_span, hB_span, hC_span, hD_span, crPencil]
    simp only [c11, c12, c21, c22, map_sub, map_mul]
    ring
  have hdet_c : c11 * c22 - c12 * c21 ≠ 0 := by
    have hfac : c11 * c22 - c12 * c21 = -((αA * βB - βA * αB) * (γC * δD - δC * γD)) := by
      simp only [c11, c12, c21, c22]; ring
    rw [hfac]
    refine neg_ne_zero.mpr (mul_ne_zero ?_ ?_)
    · intro h0
      -- `αA * βB = βA * αB` ⇒ `W_0(A, B) = 0`!
      have hW0 : d.B * pderiv 0 d.A - d.A * pderiv 0 d.B = 0 := by
        have hA' : d.A = C αA * crE1Twist g0' + C βA * crE2Twist g0' := hA_span
        have hB' : d.B = C αB * crE1Twist g0' + C βB * crE2Twist g0' := hB_span
        rw [hA', hB']
        simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero]
        have h1 : (C αB * crE1Twist g0' + C βB * crE2Twist g0') *
            (C αA * pderiv 0 (crE1Twist g0') + C βA * pderiv 0 (crE2Twist g0')) -
            (C αA * crE1Twist g0' + C βA * crE2Twist g0') *
            (C αB * pderiv 0 (crE1Twist g0') + C βB * pderiv 0 (crE2Twist g0')) =
            C (αA * βB - βA * αB) *
            (crE2Twist g0' * pderiv 0 (crE1Twist g0') - crE1Twist g0' * pderiv 0 (crE2Twist g0')) := by
          simp only [map_sub, map_mul]; ring
        rw [h1, h0, map_zero, zero_mul]
      exact d.wronskian_even_ne_zero hirr hvars (by decide) hW0
    · intro h0
      have hW7 : d.C_p * pderiv 7 d.D - d.D * pderiv 7 d.C_p = 0 := by
        have hC' : d.C_p = C γC * crO1Twist g7' + C δC * crO2Twist g7' := hC_span
        have hD' : d.D = C γD * crO1Twist g7' + C δD * crO2Twist g7' := hD_span
        rw [hC', hD']
        simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero]
        have h1 : (C γC * crO1Twist g7' + C δC * crO2Twist g7') *
            (C γD * pderiv 7 (crO1Twist g7') + C δD * pderiv 7 (crO2Twist g7')) -
            (C γD * crO1Twist g7' + C δD * crO2Twist g7') *
            (C γC * pderiv 7 (crO1Twist g7') + C δC * pderiv 7 (crO2Twist g7')) =
            C (γC * δD - δC * γD) *
            (crO1Twist g7' * pderiv 7 (crO2Twist g7') - crO2Twist g7' * pderiv 7 (crO1Twist g7')) := by
          simp only [map_sub, map_mul]; ring
        rw [h1, h0, map_zero, zero_mul]
      exact d.wronskian_odd_ne_zero hirr hvars (by decide) hW7
  rw [hP_cr] at hGA
  obtain ⟨κ, hκ, hEq⟩ := sBKPγ_of_cr_pencil hdet_c hg0' hg7' hGA
  exact ⟨κ, g0', hκ, hg0', hP_cr.trans hEq⟩

/-- **Case 3 Corollary**: `IsPivotRank3 d → IrrClass P`. -/
theorem irrClass_of_isPivotRank3 [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hr4 : d.IsLowerRank4) (hr4_rev : d.revData.IsLowerRank4)
    (hp3 : d.IsPivotRank3) : IrrClass P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨κ, g, hκ, hg, hP⟩ := sBKPγ_of_isPivotRank3 d hirr hMA hvars hGA hr4 hr4_rev hp3
  rw [hP]
  have h1 := irrClass_of_cubePull_const_sBKPγ hg (g := (1, 0, 0, 1)) (by simp [gdet]) hκ
  have hid : cubePull (sBKPγ g) (fun _ ↦ (1, 0, 0, 1)) = sBKPγ g :=
    cubePull_id (polyMA_sBKPγ g)
  rwa [hid] at h1

end

end IntegrableSystems.CubeType.O2Direct
