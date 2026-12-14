module

public import IntegrableSystems.Classification.O2Direct.ParityRank2Pivot
public import IntegrableSystems.Classification.O2Direct.ParityRank2Mob
public import IntegrableSystems.Classification.CubeTypeReversalTransport

/-!
# Rational calculus, rank-two kernels, and support {4, 6}

Part 1 of `ParityRank2Case2`. Helpers live in `ParityRank2Case2Proof`; the original public theorem
retains its namespace and signature.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial Matrix
open ParityPencil O2ListLevelTwist O2Thm5Statement

noncomputable section

variable {K : Type*} [Field K]

namespace ParityRank2Case2Proof

/-! ## 1. Variable permutations, constants, and quadratics on `RatF (Fin 8) K` -/

/-- Lift a variable permutation `σ : Fin 8 ≃ Fin 8` to a ring endomorphism of `RatF (Fin 8) K`. -/
def ratPerm2 (σ : Fin 8 ≃ Fin 8) : RatF (Fin 8) K →+* RatF (Fin 8) K :=
  IsFractionRing.lift (g := (algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K)).comp (rename σ).toRingHom)
    (toRat_injective.comp (rename_injective σ σ.injective))

@[simp]
theorem ratPerm2_toRat (σ : Fin 8 ≃ Fin 8) (p : MvPolynomial (Fin 8) K) :
    ratPerm2 σ (toRat p) = toRat (rename σ p) :=
  IsFractionRing.lift_algebraMap
    (g := (algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K)).comp (rename σ).toRingHom)
    (toRat_injective.comp (rename_injective σ σ.injective)) p

def ginv (g : K × K × K × K) : K × K × K × K := gadj g

theorem gdet_ginv_ne_zero {g : K × K × K × K} (hg : gdet g ≠ 0) : gdet (ginv g) ≠ 0 := by
  simpa only [ginv, gadj, gdet, mul_neg, neg_mul, neg_neg, mul_comm] using hg

theorem toRat_neg {n : ℕ} (p : MvPolynomial (Fin n) K) : toRat (-p) = -toRat p :=
  map_neg (algebraMap (MvPolynomial (Fin n) K) (RatF (Fin n) K)) p

theorem toRat_pow {n : ℕ} (p : MvPolynomial (Fin n) K) (k : ℕ) : toRat (p ^ k) = toRat p ^ k :=
  map_pow (algebraMap (MvPolynomial (Fin n) K) (RatF (Fin n) K)) p k

theorem fin2_one_eq_zero_iff : ((1 : Fin 2) = 0) ↔ False := by decide

theorem mem_vars_aeval {n m : ℕ} {f : Fin n → MvPolynomial (Fin m) K}
    {P : MvPolynomial (Fin n) K} {v : Fin m} (hv : v ∈ (aeval f P).vars) :
    ∃ s ∈ P.vars, v ∈ (f s).vars := by
  classical
  by_contra hnone; push Not at hnone
  let S : Set (Fin m) := {w | w ≠ v}
  let T : Set (Fin n) := (P.vars : Set (Fin n))
  have hmem : P ∈ supported K T := mem_supported.mpr Subset.rfl
  rw [supported_eq_adjoin_X] at hmem
  have hgen : ∀ Q, Q ∈ Algebra.adjoin K ((X : Fin n → MvPolynomial (Fin n) K) '' T) → aeval f Q ∈ supported K S := fun Q hQ ↦ by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨s, hs, rfl⟩
      rw [aeval_X, mem_supported]
      intro w hw hweq
      subst hweq
      exact hnone s (Finset.mem_coe.mp hs) (Finset.mem_coe.mp hw)
    · intro c; rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
    · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
    · intro x y _ _ hx hy; rw [map_mul]; exact mul_mem hx hy
  have hmem' : aeval f P ∈ supported K S := hgen P hmem
  exact (mem_supported.mp hmem' (Finset.mem_coe.mpr hv)) rfl

@[simp]
theorem ratPerm2_algebraMap (σ : Fin 8 ≃ Fin 8) (c : K) :
    ratPerm2 σ (algebraMap K (RatF (Fin 8) K) c) = algebraMap K (RatF (Fin 8) K) c := by
  have h : algebraMap K (RatF (Fin 8) K) c = toRat (C c : MvPolynomial (Fin 8) K) := rfl
  rw [h, ratPerm2_toRat, rename_C]

theorem pderivFrac_ratPerm2 (σ : Fin 8 ≃ Fin 8) (j : Fin 8) (f : RatF (Fin 8) K) :
    pderivFrac j (ratPerm2 σ f) = ratPerm2 σ (pderivFrac (σ.symm j) f) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 8) K) f
  change pderivFrac j (ratPerm2 σ (toRat a / toRat b)) =
    ratPerm2 σ (pderivFrac (σ.symm j) (toRat a / toRat b))
  simp only [map_div₀, ratPerm2_toRat, pderivFrac_div, pderivFrac_toRat, map_sub, map_mul, map_pow]
  have hpd : ∀ p : MvPolynomial (Fin 8) K, pderiv j (rename σ p) = rename σ (pderiv (σ.symm j) p) := by
    intro p
    have h1 := rename_pderiv_of_injective σ.injective (σ.symm j) p
    rw [σ.apply_symm_apply] at h1
    exact h1.symm
  rw [hpd a, hpd b]

theorem ratPerm2_refl (f : RatF (Fin 8) K) : ratPerm2 (Equiv.refl (Fin 8)) f = f := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 8) K) f
  change ratPerm2 (Equiv.refl (Fin 8)) (toRat a / toRat b) = toRat a / toRat b
  have hid : ∀ p : MvPolynomial (Fin 8) K, rename (Equiv.refl (Fin 8)) p = p := fun p ↦ by
    rw [rename_eq_aeval]; exact aeval_X_left_apply p
  simp only [map_div₀, ratPerm2_toRat, hid]

theorem ratPerm2_comp (σ τ : Fin 8 ≃ Fin 8) (f : RatF (Fin 8) K) :
    ratPerm2 σ (ratPerm2 τ f) = ratPerm2 (τ.trans σ) f := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 8) K) f
  change ratPerm2 σ (ratPerm2 τ (toRat a / toRat b)) = ratPerm2 (τ.trans σ) (toRat a / toRat b)
  simp only [map_div₀, ratPerm2_toRat, rename_rename]
  rfl

theorem ratPerm2_congr_pderiv [CharZero K] {σ τ : Fin 8 ≃ Fin 8} {S : Finset (Fin 8)}
    {f : RatF (Fin 8) K} (hf : ∀ j : Fin 8, j ∉ S → pderivFrac j f = 0)
    (heq : ∀ j ∈ S, σ j = τ j) : ratPerm2 σ f = ratPerm2 τ f := by
  obtain ⟨p, q, hq0, _hrel, hpv, hqv, hf_eq⟩ := exists_vars_subset_of_pderivFrac_eq_zero hf
  rw [hf_eq]
  simp only [map_div₀, ratPerm2_toRat]
  have hr : ∀ r : MvPolynomial (Fin 8) K, r.vars ⊆ S → rename σ r = rename τ r := fun r hr ↦ by
    rw [rename_eq_aeval, rename_eq_aeval]
    exact aeval_congr_vars fun v hv ↦ by simp only [Function.comp_apply, heq v (hr hv)]
  rw [hr p hpv, hr q hqv]

/-- Permutations `loPerm2 ℓ : Fin 8 ≃ Fin 8` agreeing with `evenCubeMap ⟨ℓ, _⟩` on `evenSlots`. -/
def loPerm2Fun : Fin 4 → Fin 8 → Fin 8 :=
  ![![0, 5, 6, 3, 1, 2, 4, 7],
    ![0, 4, 2, 6, 1, 3, 5, 7],
    ![0, 1, 4, 5, 2, 3, 6, 7],
    id]

def loPerm2InvFun : Fin 4 → Fin 8 → Fin 8 :=
  ![![0, 4, 5, 3, 6, 1, 2, 7],
    ![0, 4, 2, 5, 1, 6, 3, 7],
    ![0, 1, 4, 5, 2, 3, 6, 7],
    id]

def loPerm2 (ℓ : Fin 4) : Fin 8 ≃ Fin 8 where
  toFun := loPerm2Fun ℓ
  invFun := loPerm2InvFun ℓ
  left_inv := by intro x; fin_cases ℓ <;> fin_cases x <;> rfl
  right_inv := by intro x; fin_cases ℓ <;> fin_cases x <;> rfl

theorem loPerm2_eq_evenCubeMap_of_even (ℓ : Fin 4) {s : Fin 8} (hs : s ∈ evenSlots) :
    loPerm2 ℓ s = evenCubeMap ⟨ℓ.val, by omega⟩ s := by
  have hs' : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
    have : s ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hs; simp at this; tauto
  rcases hs' with rfl | rfl | rfl | rfl <;> fin_cases ℓ <;> rfl

theorem omega0At_eq_map_loPerm2 {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P) (ℓ : Fin 4) :
    omega0At d ℓ = (d.omega0).map (ratPerm2 (loPerm2 ℓ)) := by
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
  have hd_vars : d.delta0.vars ⊆ evenSlots := d.delta0_vars_subset.trans (by decide)
  ext r k
  simp only [omega0At, ParityPencilData.omega0, Matrix.map_apply, map_div₀, map_neg, ratPerm2_toRat]
  have h1 : rename (evenCubeMap ⟨ℓ.val, by omega⟩) (d.wronskCoeff r k) =
      rename (loPerm2 ℓ) (d.wronskCoeff r k) := by
    rw [rename_eq_aeval, rename_eq_aeval]
    exact aeval_congr_vars fun v hv ↦ by
      simp only [Function.comp_apply, ← loPerm2_eq_evenCubeMap_of_even ℓ (hwr_vars r k hv)]
  have h2 : rename (evenCubeMap ⟨ℓ.val, by omega⟩) d.delta0 =
      rename (loPerm2 ℓ) d.delta0 := by
    rw [rename_eq_aeval, rename_eq_aeval]
    exact aeval_congr_vars fun v hv ↦ by
      simp only [Function.comp_apply, ← loPerm2_eq_evenCubeMap_of_even ℓ (hd_vars hv)]
  rw [h1, h2]

theorem omega0_pderivFrac_eq_zero {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P)
    (hirr : Irreducible P) (hvars : P.vars = Finset.univ)
    (r k : Fin 3) {j : Fin 8} (hj : j ∉ ({4, 5, 6} : Finset (Fin 8))) :
    pderivFrac j (d.omega0 r k) = 0 := by
  have hsub : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ evenSlots → (0 : Fin 8) ∉ Q.vars →
      Q.vars ⊆ ({4, 5, 6} : Finset (Fin 8)) := by
    intro Q hQ h0 v hv
    have hve := hQ hv
    have hv0 : v ≠ 0 := fun h ↦ h0 (h ▸ hv)
    fin_cases v <;> simp_all [evenSlots]
  have ha1 : d.a1.vars ⊆ {4, 5, 6} :=
    hsub _ ((vars_pderiv_subset 0 d.A).trans d.hA_vars) (notMem_vars_pderiv_of_deg_le_one (d.hA_MA 0))
  have hb1 : d.b1.vars ⊆ {4, 5, 6} :=
    hsub _ ((vars_pderiv_subset 0 d.B).trans d.hB_vars) (notMem_vars_pderiv_of_deg_le_one (d.hB_MA 0))
  have ha0 : d.a0.vars ⊆ {4, 5, 6} :=
    hsub _ (fun v hv ↦ d.hA_vars (by
      obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
      simp only [ParityPencilData.a0, mem_support_iff, coeff_evalVarZero] at hm
      split_ifs at hm with hm0
      · exact (mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hm, hmv⟩
      · exact absurd rfl hm)) (notMem_vars_evalVarZero 0 d.A)
  have hb0 : d.b0.vars ⊆ {4, 5, 6} :=
    hsub _ (fun v hv ↦ d.hB_vars (by
      obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
      simp only [ParityPencilData.b0, mem_support_iff, coeff_evalVarZero] at hm
      split_ifs at hm with hm0
      · exact (mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hm, hmv⟩
      · exact absurd rfl hm)) (notMem_vars_evalVarZero 0 d.B)
  have hwr_vars : (d.wronskCoeff r k).vars ⊆ {4, 5, 6} := by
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
  have h1 : j ∉ (d.wronskCoeff r k).vars := fun hm ↦ hj (hwr_vars hm)
  have h2 : j ∉ d.delta0.vars := fun hm ↦ hj (d.delta0_vars_subset hm)
  rw [ParityPencilData.omega0, show -toRat (d.wronskCoeff r k) = toRat (-(d.wronskCoeff r k)) from (map_neg _ _).symm]
  exact pderivFrac_eq_zero_of_notMem_vars (d.delta0_ne_zero hirr hvars) (by rwa [vars_neg]) h2

theorem exists_const_all2 [CharZero K] {f : RatF (Fin 8) K}
    (hf : ∀ j : Fin 8, pderivFrac j f = 0) :
    ∃ c : K, f = algebraMap K (RatF (Fin 8) K) c := by
  obtain ⟨p, q, hq0, _hrel, hpv, hqv, hf_eq⟩ :=
    exists_vars_subset_of_pderivFrac_eq_zero (S := ∅) (fun j _ ↦ hf j)
  rw [hf_eq]
  have hconst : ∀ r : MvPolynomial (Fin 8) K, r.vars ⊆ ∅ → r = C (r.coeff 0) := fun r hr ↦ by
    ext e; rw [coeff_C]
    by_cases he : e = 0
    · subst he; simp
    · rw [ite_eq_right (Ne.symm he)]
      by_contra hne
      have ⟨i, hi⟩ : ∃ i : Fin 8, e i ≠ 0 := by
        by_contra hall; push Not at hall; exact he (Finsupp.ext hall)
      exact Finset.notMem_empty i (hr ((mem_vars_iff_mem_support i).mpr
        ⟨e, mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hi⟩))
  have hp_eq := hconst p hpv
  have hq_eq := hconst q hqv
  have hq_ne : q.coeff 0 ≠ 0 := fun h ↦ hq0 (by rw [hq_eq, h, map_zero])
  refine ⟨p.coeff 0 / q.coeff 0, ?_⟩
  rw [map_div₀]
  conv_lhs => rw [hp_eq, hq_eq]
  rfl

theorem exists_quad_cube2 [CharZero K] (v : Fin 8) {f : RatF (Fin 8) K}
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
  obtain ⟨a2, ha2⟩ := exists_const_all2 (f := pderivFrac v (pderivFrac v f)) fun j ↦ by
    by_cases hj : j = v
    · subst hj; exact h3
    · rw [pderivFrac_comm j v, pderivFrac_comm j v, hother j hj, pderivFrac_zero, pderivFrac_zero]
  obtain ⟨c1, hc1⟩ := exists_const_all2
      (f := pderivFrac v f - algebraMap K (RatF (Fin 8) K) a2 * toRat (X v)) fun j ↦ by
    by_cases hj : j = v
    · subst hj; rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_C, hx, ha2]; ring
    · rw [pderivFrac_sub, pderivFrac_comm j v, hother j hj, pderivFrac_zero,
        pderivFrac_mul, pderivFrac_C, hx_ne j hj]; ring
  have hf1 : pderivFrac v f = algebraMap K (RatF (Fin 8) K) c1 +
      algebraMap K (RatF (Fin 8) K) a2 * toRat (X v) := by linear_combination hc1
  let c2 : K := a2 / 2
  have ha2_eq : algebraMap K (RatF (Fin 8) K) a2 = 2 * algebraMap K (RatF (Fin 8) K) c2 := by
    have : a2 = 2 * c2 := by simp [c2]; field_simp
    rw [this, map_mul, map_ofNat]
  obtain ⟨c0, hc0⟩ := exists_const_all2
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

/-- Every column of `d.omega0` is nonzero (otherwise `W_{evenSlot3 k} = 0`). -/
theorem exists_row_omega0_ne_zero {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P)
    (hirr : Irreducible P) (hvars : P.vars = Finset.univ) (k : Fin 3) :
    ∃ r : Fin 3, d.omega0 r k ≠ 0 := by
  by_contra hall
  push Not at hall
  have hD0 : toRat d.delta0 ≠ 0 := toRat_ne_zero_iff.mpr (d.delta0_ne_zero hirr hvars)
  have hq : ∀ r : Fin 3, d.wronskCoeff r k = 0 := fun r ↦ by
    have hr := hall r
    rw [ParityPencilData.omega0, div_eq_zero_iff, neg_eq_zero] at hr
    exact toRat_injective ((hr.resolve_right hD0).trans (toRat_zero).symm)
  have hW : d.B * pderiv (ParityPencilData.evenSlot3 k) d.A -
      d.A * pderiv (ParityPencilData.evenSlot3 k) d.B = 0 := by
    rw [d.wronskian_even_quad k, hq 0, hq 1, hq 2]; ring
  exact d.wronskian_even_ne_zero hirr hvars (by fin_cases k <;> decide) hW

/-! ## 2. Univariate calculus obstructions (for Case 2B and Case 2C) -/

/-- **Diagonal-derivative identity**: if `f, g₀, g₁ ∈ RatF (Fin 8) K` depend only on `X 4`
with `f ≠ 0`, `pderivFrac 4 g₀ ≠ 0`, and
`(f(X 5) ∂₅ + f(X 6) ∂₆)((g₁(X 5) - g₁(X 6)) / (g₀(X 5) - g₀(X 6))) = 0`,
then `g₁ = c * g₀ + d` for constants `c, d ∈ K`! -/
theorem exists_affine_of_deriv_ratio_annihilated [CharZero K]
    {f g0 g1 : RatF (Fin 8) K}
    (hf_v : ∀ j : Fin 8, j ≠ 4 → pderivFrac j f = 0)
    (hg0_v : ∀ j : Fin 8, j ≠ 4 → pderivFrac j g0 = 0)
    (hg1_v : ∀ j : Fin 8, j ≠ 4 → pderivFrac j g1 = 0)
    (hf_ne : f ≠ 0) (hg0' : pderivFrac 4 g0 ≠ 0)
    (hann :
      let s5 := ratPerm2 (Equiv.swap (4 : Fin 8) 5)
      let s6 := ratPerm2 (Equiv.swap (4 : Fin 8) 6)
      (s5 (f * pderivFrac 4 g1) - s6 (f * pderivFrac 4 g1)) * (s5 g0 - s6 g0) -
      (s5 (f * pderivFrac 4 g0) - s6 (f * pderivFrac 4 g0)) * (s5 g1 - s6 g1) = 0) :
    ∃ c d : K, g1 = algebraMap K (RatF (Fin 8) K) c * g0 + algebraMap K (RatF (Fin 8) K) d := by
  set s5 := ratPerm2 (K := K) (Equiv.swap (4 : Fin 8) 5)
  set s6 := ratPerm2 (K := K) (Equiv.swap (4 : Fin 8) 6)
  set u := f * pderivFrac 4 g0
  set v := f * pderivFrac 4 g1
  have hu_v : ∀ j : Fin 8, j ≠ 4 → pderivFrac j u = 0 := fun j hj ↦ by
    simp only [u, pderivFrac_mul, hf_v j hj, pderivFrac_comm j 4, hg0_v j hj, pderivFrac_zero,
      zero_mul, mul_zero, add_zero]
  have hv_v : ∀ j : Fin 8, j ≠ 4 → pderivFrac j v = 0 := fun j hj ↦ by
    simp only [v, pderivFrac_mul, hf_v j hj, pderivFrac_comm j 4, hg1_v j hj, pderivFrac_zero,
      zero_mul, mul_zero, add_zero]
  have hs5_5 : ∀ h : RatF (Fin 8) K, pderivFrac 5 (s5 h) = s5 (pderivFrac 4 h) := fun h ↦ by
    rw [pderivFrac_ratPerm2]; rfl
  have hs5_6 : ∀ h : RatF (Fin 8) K, (∀ j ≠ 4, pderivFrac j h = 0) → pderivFrac 6 (s5 h) = 0 := fun h hh ↦ by
    rw [pderivFrac_ratPerm2]
    have : (Equiv.swap (4 : Fin 8) 5).symm 6 = 6 := by decide
    rw [this, hh 6 (by decide), map_zero]
  have hs6_6 : ∀ h : RatF (Fin 8) K, pderivFrac 6 (s6 h) = s6 (pderivFrac 4 h) := fun h ↦ by
    rw [pderivFrac_ratPerm2]; rfl
  have hs6_5 : ∀ h : RatF (Fin 8) K, (∀ j ≠ 4, pderivFrac j h = 0) → pderivFrac 5 (s6 h) = 0 := fun h hh ↦ by
    rw [pderivFrac_ratPerm2]
    have : (Equiv.swap (4 : Fin 8) 6).symm 5 = 5 := by decide
    rw [this, hh 5 (by decide), map_zero]
  -- Differentiate `hann` with respect to `5` then `6`!
  have hd56 :
      s5 (pderivFrac 4 v) * s6 (pderivFrac 4 g0) + s6 (pderivFrac 4 v) * s5 (pderivFrac 4 g0) -
      s5 (pderivFrac 4 u) * s6 (pderivFrac 4 g1) - s6 (pderivFrac 4 u) * s5 (pderivFrac 4 g1) = 0 := by
    have h1 := congrArg (pderivFrac 5) hann
    simp only [pderivFrac_sub, pderivFrac_mul, pderivFrac_zero,
      hs5_5, hs6_5 _ hv_v, hs6_5 _ hu_v, hs6_5 _ hg0_v, hs6_5 _ hg1_v, sub_zero] at h1
    have h2 := congrArg (pderivFrac 6) h1
    have hv'_v : ∀ j ≠ 4, pderivFrac j (pderivFrac 4 v) = 0 := fun j hj ↦ by
      rw [pderivFrac_comm j 4, hv_v j hj, pderivFrac_zero]
    have hu'_v : ∀ j ≠ 4, pderivFrac j (pderivFrac 4 u) = 0 := fun j hj ↦ by
      rw [pderivFrac_comm j 4, hu_v j hj, pderivFrac_zero]
    have hg0'_v : ∀ j ≠ 4, pderivFrac j (pderivFrac 4 g0) = 0 := fun j hj ↦ by
      rw [pderivFrac_comm j 4, hg0_v j hj, pderivFrac_zero]
    have hg1'_v : ∀ j ≠ 4, pderivFrac j (pderivFrac 4 g1) = 0 := fun j hj ↦ by
      rw [pderivFrac_comm j 4, hg1_v j hj, pderivFrac_zero]
    simp only [pderivFrac_sub, pderivFrac_add, pderivFrac_mul, pderivFrac_zero, hs6_6, hs5_6 _ hv_v,
      hs5_6 _ hu_v, hs5_6 _ hg0_v, hs5_6 _ hg1_v, hs5_6 _ hv'_v, hs5_6 _ hu'_v, hs5_6 _ hg0'_v,
      hs5_6 _ hg1'_v, zero_sub, zero_mul, mul_zero, add_zero, zero_add] at h2
    linear_combination -h2
  -- Write all 4 functions in `{4}` as polynomial fractions over a common nonzero denominator `Q(X 4)`!
  have h1v : ∀ h : RatF (Fin 8) K, (∀ j ≠ 4, pderivFrac j h = 0) →
      ∃ p q : MvPolynomial (Fin 8) K, q ≠ 0 ∧ p.vars ⊆ {4} ∧ q.vars ⊆ {4} ∧ h = toRat p / toRat q :=
    fun h hh ↦ by
      obtain ⟨p, q, hq, _hr, hpv, hqv, heq⟩ :=
        exists_vars_subset_of_pderivFrac_eq_zero (S := {4}) (fun j hj ↦ hh j (fun h4 ↦ hj (mem_singleton.mpr h4)))
      exact ⟨p, q, hq, hpv, hqv, heq⟩
  obtain ⟨pv, qv, hqv, hvp, hvq, hpv_eq⟩ := h1v (pderivFrac 4 v) (fun j hj ↦ by rw [pderivFrac_comm j 4, hv_v j hj, pderivFrac_zero])
  obtain ⟨pu, qu, hqu, hup, huq, hpu_eq⟩ := h1v (pderivFrac 4 u) (fun j hj ↦ by rw [pderivFrac_comm j 4, hu_v j hj, pderivFrac_zero])
  obtain ⟨p0, q0, hq0, h0p, h0q, hp0_eq⟩ := h1v (pderivFrac 4 g0) (fun j hj ↦ by rw [pderivFrac_comm j 4, hg0_v j hj, pderivFrac_zero])
  obtain ⟨p1, q1, hq1, h1p, h1q, hp1_eq⟩ := h1v (pderivFrac 4 g1) (fun j hj ↦ by rw [pderivFrac_comm j 4, hg1_v j hj, pderivFrac_zero])
  -- Clear denominators in `hd56` to get a polynomial identity in `K[X 5, X 6]`, then evaluate `X 5, X 6 ↦ X 4`!
  let Q := qv * qu * q0 * q1
  have hQ_ne : Q ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hqv hqu) hq0) hq1
  let Av := pv * qu * q0 * q1
  let Au := pu * qv * q0 * q1
  let A0 := p0 * qv * qu * q1
  let A1 := p1 * qv * qu * q0
  have hQ_eq : pderivFrac 4 v = toRat Av / toRat Q ∧ pderivFrac 4 u = toRat Au / toRat Q ∧
      pderivFrac 4 g0 = toRat A0 / toRat Q ∧ pderivFrac 4 g1 = toRat A1 / toRat Q := by
    have hqv' := toRat_ne_zero_iff.mpr hqv; have hqu' := toRat_ne_zero_iff.mpr hqu
    have hq0' := toRat_ne_zero_iff.mpr hq0; have hq1' := toRat_ne_zero_iff.mpr hq1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hpv_eq]; simp only [Av, Q, toRat_mul]; field_simp [hqv', hqu', hq0', hq1']
    · rw [hpu_eq]; simp only [Au, Q, toRat_mul]; field_simp [hqv', hqu', hq0', hq1']
    · rw [hp0_eq]; simp only [A0, Q, toRat_mul]; field_simp [hqv', hqu', hq0', hq1']
    · rw [hp1_eq]; simp only [A1, Q, toRat_mul]; field_simp [hqv', hqu', hq0', hq1']
  have hpoly :
      rename (Equiv.swap (4 : Fin 8) 5) Av * rename (Equiv.swap 4 6) A0 +
      rename (Equiv.swap 4 6) Av * rename (Equiv.swap 4 5) A0 -
      rename (Equiv.swap 4 5) Au * rename (Equiv.swap 4 6) A1 -
      rename (Equiv.swap 4 6) Au * rename (Equiv.swap 4 5) A1 = 0 := by
    rw [hQ_eq.1, hQ_eq.2.1, hQ_eq.2.2.1, hQ_eq.2.2.2] at hd56
    simp only [s5, s6, map_div₀, ratPerm2_toRat] at hd56
    have hQ5 : toRat (rename (Equiv.swap (4 : Fin 8) 5) Q) ≠ 0 :=
      toRat_ne_zero_iff.mpr (fun h0 ↦ hQ_ne (rename_injective _ (Equiv.swap (4 : Fin 8) 5).injective (h0.trans (map_zero _).symm)))
    have hQ6 : toRat (rename (Equiv.swap (4 : Fin 8) 6) Q) ≠ 0 :=
      toRat_ne_zero_iff.mpr (fun h0 ↦ hQ_ne (rename_injective _ (Equiv.swap (4 : Fin 8) 6).injective (h0.trans (map_zero _).symm)))
    apply toRat_injective
    rw [toRat_zero]
    have hnum : (toRat (rename (Equiv.swap (4 : Fin 8) 5) Av * rename (Equiv.swap 4 6) A0 +
        rename (Equiv.swap 4 6) Av * rename (Equiv.swap 4 5) A0 -
        rename (Equiv.swap 4 5) Au * rename (Equiv.swap 4 6) A1 -
        rename (Equiv.swap 4 6) Au * rename (Equiv.swap 4 5) A1)) /
        (toRat (rename (Equiv.swap (4 : Fin 8) 5) Q) * toRat (rename (Equiv.swap (4 : Fin 8) 6) Q)) = 0 := by
      simp only [toRat_sub, toRat_add, toRat_mul]
      rw [← hd56]; field_simp [hQ5, hQ6]
    exact (div_eq_zero_iff.mp hnum).resolve_right (mul_ne_zero hQ5 hQ6)
  -- Apply `aeval (fun i ↦ X 4)` (`X 5 ↦ X 4, X 6 ↦ X 4`): sends `rename (swap 4 5) R` and `rename (swap 4 6) R` back to `R`!
  have hdiag : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ {4} →
      ∀ (a : Fin 8), aeval (fun _ : Fin 8 ↦ (X 4 : MvPolynomial (Fin 8) K)) (rename (Equiv.swap 4 a) R) = R := by
    intro R hR a
    rw [aeval_rename]
    conv_rhs => rw [← aeval_X_left_apply R]
    refine aeval_congr_vars fun v hv ↦ ?_
    have h4 := mem_singleton.mp (hR hv); subst h4; rfl
  have hsub_mul : ∀ R₁ R₂ : MvPolynomial (Fin 8) K, R₁.vars ⊆ {4} → R₂.vars ⊆ {4} → (R₁ * R₂).vars ⊆ {4} := by
    classical exact fun R₁ R₂ h1 h2 ↦ (vars_mul _ _).trans (union_subset h1 h2)
  have hAv_v : Av.vars ⊆ {4} := hsub_mul _ _ (hsub_mul _ _ (hsub_mul _ _ hvp huq) h0q) h1q
  have hAu_v : Au.vars ⊆ {4} := hsub_mul _ _ (hsub_mul _ _ (hsub_mul _ _ hup hvq) h0q) h1q
  have hA0_v : A0.vars ⊆ {4} := hsub_mul _ _ (hsub_mul _ _ (hsub_mul _ _ h0p hvq) huq) h1q
  have hA1_v : A1.vars ⊆ {4} := hsub_mul _ _ (hsub_mul _ _ (hsub_mul _ _ h1p hvq) huq) h0q
  have hev := congrArg (aeval (fun _ : Fin 8 ↦ (X 4 : MvPolynomial (Fin 8) K))) hpoly
  simp only [map_sub, map_add, map_mul, map_zero,
    hdiag Av hAv_v, hdiag Au hAu_v, hdiag A0 hA0_v, hdiag A1 hA1_v] at hev
  have h2eq : (2 : RatF (Fin 8) K) * (pderivFrac 4 v * pderivFrac 4 g0 - pderivFrac 4 u * pderivFrac 4 g1) = 0 := by
    rw [hQ_eq.1, hQ_eq.2.1, hQ_eq.2.2.1, hQ_eq.2.2.2]
    have hQ' := toRat_ne_zero_iff.mpr hQ_ne
    have hto := congrArg (toRat (K := K)) hev
    simp only [toRat_sub, toRat_add, toRat_mul, toRat_zero] at hto
    field_simp [hQ']
    linear_combination hto
  have hv_u : pderivFrac 4 v * pderivFrac 4 g0 - pderivFrac 4 u * pderivFrac 4 g1 = 0 :=
    (mul_eq_zero.mp h2eq).resolve_left (by norm_num)
  -- Expand `v' g0' - u' g1' = f * (g1'' g0' - g0'' g1') = 0`!
  have hwr : pderivFrac 4 (pderivFrac 4 g1) * pderivFrac 4 g0 -
      pderivFrac 4 (pderivFrac 4 g0) * pderivFrac 4 g1 = 0 := by
    have hfac : f * (pderivFrac 4 (pderivFrac 4 g1) * pderivFrac 4 g0 -
        pderivFrac 4 (pderivFrac 4 g0) * pderivFrac 4 g1) = 0 := by
      simp only [u, v, pderivFrac_mul] at hv_u
      linear_combination hv_u
    exact (mul_eq_zero.mp hfac).resolve_left hf_ne
  -- Therefore `pderivFrac j (g1' / g0') = 0` for all `j` ⇒ `g1' / g0' = c` ⇒ `g1 = c * g0 + d`!
  obtain ⟨c, hc⟩ := exists_const_all2 (f := pderivFrac 4 g1 / pderivFrac 4 g0) fun j ↦ by
    by_cases hj : j = 4
    · subst hj
      rw [pderivFrac_div, show pderivFrac 4 (pderivFrac 4 g1) * pderivFrac 4 g0 -
        pderivFrac 4 g1 * pderivFrac 4 (pderivFrac 4 g0) = 0 by linear_combination hwr, zero_div]
    · rw [pderivFrac_div, pderivFrac_comm j 4, pderivFrac_comm j 4, hg1_v j hj, hg0_v j hj,
        pderivFrac_zero, zero_mul, mul_zero, sub_self, zero_div]
  obtain ⟨d, hd⟩ := exists_const_all2 (f := g1 - algebraMap K (RatF (Fin 8) K) c * g0) fun j ↦ by
    by_cases hj : j = 4
    · subst hj
      rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_C, zero_mul, zero_add]
      have h1 : pderivFrac 4 g1 = algebraMap K (RatF (Fin 8) K) c * pderivFrac 4 g0 := by
        rw [← hc, div_mul_cancel₀ _ hg0']
      rw [h1, sub_self]
    · rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_C, hg1_v j hj, hg0_v j hj]; ring
  exact ⟨c, d, by linear_combination hd⟩

/-- **No rational logarithm at a simple root**: over `CharZero K`, if `f ∈ K[X]` has a simple root
`r ∈ K` (`(X - C r) ∣ f` and `¬ (X - C r)² ∣ f`) and `p ∈ RatF (Fin 8) K` depends only on `X 4`,
then `toRat (polyAt f 4) * pderivFrac 4 p = algebraMap K _ κ` (`κ ≠ 0`) is IMPOSSIBLE! -/
theorem not_simple_root_rat_log [CharZero K] {f : Polynomial K} {r κ : K}
    (hκ : κ ≠ 0) (hdvd1 : (Polynomial.X - Polynomial.C r) ∣ f)
    (hndvd2 : ¬ ((Polynomial.X - Polynomial.C r) ^ 2 ∣ f))
    {p : RatF (Fin 8) K} (hpv : ∀ j : Fin 8, j ≠ 4 → pderivFrac j p = 0)
    (heq : toRat (Polynomial.aeval (X (4 : Fin 8)) f) * pderivFrac 4 p =
      algebraMap K (RatF (Fin 8) K) κ) : False := by
  -- Express `p` as `A(X 4) / B(X 4)` with coprime univariate polynomials `A, B ∈ K[X]`!
  obtain ⟨P, Q, hQ0, _hPQ_rel, hPv, hQv, hp_eq⟩ :=
    exists_vars_subset_of_pderivFrac_eq_zero (S := {4}) (f := p)
      (fun j hj ↦ hpv j (fun h4 ↦ hj (mem_singleton.mpr h4)))
  -- Convert `P, Q` (vars ⊆ {4}) to univariate polynomials `A₀, B₀ ∈ K[X]`!
  classical
  let toUni : MvPolynomial (Fin 8) K →ₐ[K] Polynomial K := aeval (fun _ : Fin 8 ↦ Polynomial.X)
  have hback : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ {4} →
      Polynomial.aeval (X (4 : Fin 8)) (toUni R) = R := by
    intro R hR
    have hcomp : (Polynomial.aeval (X (4 : Fin 8) : MvPolynomial (Fin 8) K)).comp toUni =
        MvPolynomial.aeval (fun _ : Fin 8 ↦ (X 4 : MvPolynomial (Fin 8) K)) := by
      apply MvPolynomial.algHom_ext; intro i; simp [toUni]
    rw [← AlgHom.comp_apply, hcomp]
    conv_rhs => rw [← aeval_X_left_apply R]
    refine aeval_congr_vars fun v hv ↦ ?_
    have h4 := mem_singleton.mp (hR hv); subst h4; rfl
  obtain ⟨A0, hA0_def⟩ : ∃ r : Polynomial K, r = toUni P := ⟨_, rfl⟩
  obtain ⟨B0, hB0_def⟩ : ∃ r : Polynomial K, r = toUni Q := ⟨_, rfl⟩
  have hB0_ne : B0 ≠ 0 := fun h ↦ hQ0 (by rw [← hback Q hQv, ← hB0_def, h, map_zero])
  -- Reduce `(A0, B0)` by `g = EuclideanDomain.gcd A0 B0` to get coprime `(A, B)`!
  obtain ⟨g, hg_def⟩ : ∃ r : Polynomial K, r = EuclideanDomain.gcd A0 B0 := ⟨_, rfl⟩
  have hg_ne : g ≠ 0 := fun h ↦ hB0_ne ((EuclideanDomain.gcd_eq_zero_iff.mp (hg_def.symm.trans h)).2)
  obtain ⟨A, hA_eq⟩ := hg_def ▸ EuclideanDomain.gcd_dvd_left A0 B0
  obtain ⟨B, hB_eq⟩ := hg_def ▸ EuclideanDomain.gcd_dvd_right A0 B0
  have hB_ne : B ≠ 0 := fun h ↦ hB0_ne (by rw [hB_eq, h, mul_zero])
  have hcop : IsCoprime A B := by
    refine ⟨EuclideanDomain.gcdA A0 B0, EuclideanDomain.gcdB A0 B0, ?_⟩
    have huv : g = A0 * EuclideanDomain.gcdA A0 B0 + B0 * EuclideanDomain.gcdB A0 B0 :=
      hg_def.trans (EuclideanDomain.gcd_eq_gcd_ab A0 B0)
    have h1 : g * (EuclideanDomain.gcdA A0 B0 * A + EuclideanDomain.gcdB A0 B0 * B) = g * 1 := by
      calc g * (EuclideanDomain.gcdA A0 B0 * A + EuclideanDomain.gcdB A0 B0 * B)
          = (g * A) * EuclideanDomain.gcdA A0 B0 + (g * B) * EuclideanDomain.gcdB A0 B0 := by ring
        _ = A0 * EuclideanDomain.gcdA A0 B0 + B0 * EuclideanDomain.gcdB A0 B0 := by rw [← hA_eq, ← hB_eq]
        _ = g := huv.symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg_ne h1
  -- Transport `p = A(X 4) / B(X 4)` and clear denominators to get `f * (A' B - A B') = C κ * B^2` in `K[X]`!
  have hcomp_all : ∀ r : Polynomial K,
      toUni (Polynomial.aeval (X (4 : Fin 8) : MvPolynomial (Fin 8) K) r) = r := fun r ↦ by
    induction r using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a => simp [toUni, Polynomial.aeval_monomial, Polynomial.C_mul_X_pow_eq_monomial]
  have hp_AB : p = toRat (Polynomial.aeval (X (4 : Fin 8) : MvPolynomial (Fin 8) K) A) /
      toRat (Polynomial.aeval (X (4 : Fin 8) : MvPolynomial (Fin 8) K) B) := by
    rw [hp_eq, ← hback P hPv, ← hback Q hQv, ← hA0_def, ← hB0_def, hA_eq, hB_eq, map_mul, map_mul, toRat_mul, toRat_mul]
    have hg4 : toRat (Polynomial.aeval (X (4 : Fin 8) : MvPolynomial (Fin 8) K) g) ≠ 0 := by
      intro h0
      have h0' : Polynomial.aeval (X (4 : Fin 8) : MvPolynomial (Fin 8) K) g = 0 := toRat_injective (h0.trans toRat_zero.symm)
      have := congrArg toUni h0'
      rw [hcomp_all g, map_zero] at this; exact hg_ne this
    have hB4 : toRat (Polynomial.aeval (X (4 : Fin 8) : MvPolynomial (Fin 8) K) B) ≠ 0 := by
      intro h0
      have h0' : Polynomial.aeval (X (4 : Fin 8) : MvPolynomial (Fin 8) K) B = 0 := toRat_injective (h0.trans toRat_zero.symm)
      have := congrArg toUni h0'
      rw [hcomp_all B, map_zero] at this; exact hB_ne this
    field_simp [hg4, hB4]
  have hpd_uni : ∀ q : Polynomial K,
      pderiv 4 (Polynomial.aeval (X (4 : Fin 8) : MvPolynomial (Fin 8) K) q) =
        Polynomial.aeval (X (4 : Fin 8) : MvPolynomial (Fin 8) K) (Polynomial.derivative q) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Derivation.leibniz, smul_eq_mul]
      rw [Derivation.leibniz_pow, pderiv_X, Pi.single_eq_same, smul_eq_mul, mul_one]
      cases n with
      | zero => simp
      | succ n => simp [map_mul, map_natCast]; ring
  have hB4_ne : toRat (Polynomial.aeval (X (4 : Fin 8) : MvPolynomial (Fin 8) K) B) ≠ 0 := by
    intro h0
    have h0' : Polynomial.aeval (X (4 : Fin 8) : MvPolynomial (Fin 8) K) B = 0 := toRat_injective (h0.trans toRat_zero.symm)
    have := congrArg toUni h0'
    rw [hcomp_all B, map_zero] at this; exact hB_ne this
  rw [hp_AB, pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat, hpd_uni A, hpd_uni B] at heq
  have hpoly_eq : f * (Polynomial.derivative A * B - A * Polynomial.derivative B) =
      Polynomial.C κ * B ^ 2 := by
    have hmul : toRat (Polynomial.aeval (X (4 : Fin 8) : MvPolynomial (Fin 8) K) (f * (Polynomial.derivative A * B - A * Polynomial.derivative B))) =
        toRat (Polynomial.aeval (X (4 : Fin 8) : MvPolynomial (Fin 8) K) (Polynomial.C κ * B ^ 2)) := by
      simp only [map_mul, map_sub, map_pow, Polynomial.aeval_C]
      change toRat (Polynomial.aeval (X (4 : Fin 8) : MvPolynomial (Fin 8) K) f) *
          (toRat (Polynomial.aeval (X (4 : Fin 8) : MvPolynomial (Fin 8) K) (Polynomial.derivative A)) *
            toRat (Polynomial.aeval (X (4 : Fin 8) : MvPolynomial (Fin 8) K) B) -
          toRat (Polynomial.aeval (X (4 : Fin 8) : MvPolynomial (Fin 8) K) A) *
            toRat (Polynomial.aeval (X (4 : Fin 8) : MvPolynomial (Fin 8) K) (Polynomial.derivative B))) =
        algebraMap K (RatF (Fin 8) K) κ * toRat (Polynomial.aeval (X (4 : Fin 8) : MvPolynomial (Fin 8) K) B) ^ 2
      rw [← heq]; field_simp [hB4_ne]
    have hmv := toRat_injective hmul
    have huni := congrArg toUni hmv
    rwa [hcomp_all, hcomp_all] at huni
  -- Now count the multiplicity of the irreducible factor `L := X - C r` on both sides of `hpoly_eq`!
  let L : Polynomial K := Polynomial.X - Polynomial.C r
  have hL_irr : Irreducible L := Polynomial.irreducible_X_sub_C r
  have hL_prime : Prime L := hL_irr.prime
  obtain ⟨f1, hf_eq⟩ := hdvd1
  have hL_ndvd_f1 : ¬ (L ∣ f1) := fun h ↦ hndvd2 (by
    obtain ⟨f2, hf2⟩ := h; exact ⟨f2, by rw [hf_eq, hf2]; ring⟩)
  by_cases hLB : L ∣ B
  · -- Write `B = L^m * B1` with `m ≥ 1` and `¬ L ∣ B1`:
    have hm_ex : ∃ m : ℕ, ∃ B1 : Polynomial K, 1 ≤ m ∧ ¬ (L ∣ B1) ∧ B = L ^ m * B1 := by
      -- Induction on `B.natDegree`
      suffices ∀ n : ℕ, ∀ q : Polynomial K, q.natDegree ≤ n → q ≠ 0 → L ∣ q →
          ∃ m : ℕ, ∃ q1 : Polynomial K, 1 ≤ m ∧ ¬ (L ∣ q1) ∧ q = L ^ m * q1 by
        exact this B.natDegree B le_rfl hB_ne hLB
      intro n
      induction n with
      | zero =>
        intro q hdeg hq0 hLq
        obtain ⟨c, rfl⟩ := hLq
        have hc0 : c ≠ 0 := fun h ↦ hq0 (by rw [h, mul_zero])
        have h1 : (L * c).natDegree = L.natDegree + c.natDegree :=
          Polynomial.natDegree_mul hL_irr.ne_zero hc0
        have hLd : L.natDegree = 1 := Polynomial.natDegree_X_sub_C r
        omega
      | succ n ih =>
        intro q hdeg hq0 hLq
        obtain ⟨c, rfl⟩ := hLq
        have hc0 : c ≠ 0 := fun h ↦ hq0 (by rw [h, mul_zero])
        by_cases hLc : L ∣ c
        · have hcd : c.natDegree ≤ n := by
            have h1 := Polynomial.natDegree_mul hL_irr.ne_zero hc0
            have hLd : L.natDegree = 1 := Polynomial.natDegree_X_sub_C r
            omega
          obtain ⟨m, q1, hm, hnq1, hcq⟩ := ih c hcd hc0 hLc
          exact ⟨m + 1, q1, by omega, hnq1, by rw [hcq, pow_succ']; ring⟩
        · exact ⟨1, c, le_rfl, hLc, by ring⟩
    obtain ⟨m, B1, hm1, hLB1, hB_fac⟩ := hm_ex
    have hL_ndvd_A : ¬ (L ∣ A) := fun hLA ↦ by
      obtain ⟨u, v, huv⟩ := hcop
      have hL1 : L ∣ 1 := by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hLA u) (dvd_mul_of_dvd_right hLB v)
      exact hL_irr.not_isUnit (isUnit_of_dvd_one hL1)
    have hL_deriv : Polynomial.derivative L = 1 := by
      simp only [L, map_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
    have hB_deriv : Polynomial.derivative B =
        L ^ (m - 1) * (Polynomial.C (m : K) * B1 + L * Polynomial.derivative B1) := by
      rw [hB_fac, Polynomial.derivative_mul, Polynomial.derivative_pow, hL_deriv, mul_one]
      have hm_eq : L ^ m = L ^ (m - 1) * L := by
        cases m with
        | zero => omega
        | succ k => simp [pow_succ]
      conv_rhs => rw [mul_add]
      rw [hm_eq]; ring
    -- Substitute `f = L * f1`, `B = L^m * B1` into `hpoly_eq`: `L^(m+1)` divides RHS (`L^(2m)`), so `L ∣ f1 * A * m * B1`!
    have hLm_eq : L ^ m = L ^ (m - 1) * L := by cases m with | zero => omega | succ k => simp [pow_succ]
    have hdiv_lhs : L ^ m * (f1 * (Polynomial.derivative A * (L * B1) -
        A * (Polynomial.C (m : K) * B1 + L * Polynomial.derivative B1))) =
        L ^ m * (Polynomial.C κ * (L ^ m * B1 ^ 2)) := by
      calc L ^ m * (f1 * (Polynomial.derivative A * (L * B1) -
              A * (Polynomial.C (m : K) * B1 + L * Polynomial.derivative B1)))
          = (L * f1) * (Polynomial.derivative A * (L ^ m * B1) -
              A * (L ^ (m - 1) * (Polynomial.C (m : K) * B1 + L * Polynomial.derivative B1))) := by
            rw [hLm_eq]; ring
        _ = f * (Polynomial.derivative A * B - A * Polynomial.derivative B) := by
            rw [← hf_eq, ← hB_fac, ← hB_deriv]
        _ = Polynomial.C κ * B ^ 2 := hpoly_eq
        _ = L ^ m * (Polynomial.C κ * (L ^ m * B1 ^ 2)) := by rw [hB_fac]; ring
    have hcancel := mul_left_cancel₀ (pow_ne_zero m hL_irr.ne_zero) hdiv_lhs
    have hLdvd_rhs : L ∣ Polynomial.C κ * (L ^ m * B1 ^ 2) := by
      rw [hLm_eq]; exact ⟨Polynomial.C κ * (L ^ (m - 1) * B1 ^ 2), by ring⟩
    rw [← hcancel] at hLdvd_rhs
    have hLdvd_term : L ∣ f1 * A * Polynomial.C (m : K) * B1 := by
      have hdecomp : f1 * (Polynomial.derivative A * (L * B1) -
          A * (Polynomial.C (m : K) * B1 + L * Polynomial.derivative B1)) =
          L * (f1 * Polynomial.derivative A * B1 - f1 * A * Polynomial.derivative B1) -
          f1 * A * Polynomial.C (m : K) * B1 := by ring
      rw [hdecomp] at hLdvd_rhs
      have hsub := dvd_sub (dvd_mul_right L (f1 * Polynomial.derivative A * B1 - f1 * A * Polynomial.derivative B1)) hLdvd_rhs
      simpa using hsub
    have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hL_ndvd_m : ¬ (L ∣ Polynomial.C (m : K)) := fun h ↦
      hL_irr.not_isUnit (isUnit_of_dvd_unit h (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hmK)))
    rcases hL_prime.dvd_or_dvd hLdvd_term with h1 | h4
    · rcases hL_prime.dvd_or_dvd h1 with h2 | h3
      · rcases hL_prime.dvd_or_dvd h2 with hf1' | hA'
        · exact hL_ndvd_f1 hf1'
        · exact hL_ndvd_A hA'
      · exact hL_ndvd_m h3
    · exact hLB1 h4
  · -- `¬ L ∣ B`, yet `L ∣ f ∣ Polynomial.C κ * B^2`!
    have hLdvd : L ∣ Polynomial.C κ * B ^ 2 := by
      rw [← hpoly_eq, hf_eq]
      exact ⟨f1 * (Polynomial.derivative A * B - A * Polynomial.derivative B), by ring⟩
    have hL_ndvd_κ : ¬ (L ∣ Polynomial.C κ) := fun h ↦
      hL_irr.not_isUnit (isUnit_of_dvd_unit h (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hκ)))
    rcases hL_prime.dvd_or_dvd hLdvd with h1 | h2
    · exact hL_ndvd_κ h1
    · exact hLB (hL_prime.dvd_of_dvd_pow h2)

/-! ## 3. Rank-2 linear algebra of `d.omega0` and constant left kernel -/

/-- Helper: given `r₁ ≠ r₂` in `Fin 3`, return the unique third index `r₃`. -/
def thirdFin3 (r₁ r₂ : Fin 3) : Fin 3 :=
  if (0 : Fin 3) ≠ r₁ ∧ (0 : Fin 3) ≠ r₂ then 0
  else if (1 : Fin 3) ≠ r₁ ∧ (1 : Fin 3) ≠ r₂ then 1
  else 2

theorem thirdFin3_spec {r₁ r₂ : Fin 3} (hne : r₁ ≠ r₂) :
    thirdFin3 r₁ r₂ ≠ r₁ ∧ thirdFin3 r₁ r₂ ≠ r₂ ∧
      ∀ x : Fin 3, x = r₁ ∨ x = r₂ ∨ x = thirdFin3 r₁ r₂ := by
  fin_cases r₁ <;> fin_cases r₂ <;> simp_all [thirdFin3] <;> decide

/-- From `IsPivotRank2 d`, extract:
- rows `r₁ ≠ r₂` and third row `r₃`, cols `k₁ ≠ k₂` and third col `k₃` with nonzero `2 × 2` minor;
- nonzero right-kernel vector `v : Fin 3 → RatF (Fin 8) K` (`d.omega0 *ᵥ v = 0`), depending only
  on `{4, 5, 6}`, with at least 2 nonzero entries;
- left-kernel scalars `α, β ∈ RatF (Fin 8) K` with `d.omega0 r₃ k = α * d.omega0 r₁ k + β * d.omega0 r₂ k`. -/
theorem rank2_decomp_of_isPivotRank2 {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hvars : P.vars = Finset.univ)
    (h2 : d.IsPivotRank2) :
    ∃ (r₁ r₂ r₃ k₁ k₂ k₃ : Fin 3) (v : Fin 3 → RatF (Fin 8) K) (α β : RatF (Fin 8) K),
      r₁ ≠ r₂ ∧ r₃ ≠ r₁ ∧ r₃ ≠ r₂ ∧
      k₁ ≠ k₂ ∧ k₃ ≠ k₁ ∧ k₃ ≠ k₂ ∧
      d.omega0 r₁ k₁ * d.omega0 r₂ k₂ - d.omega0 r₁ k₂ * d.omega0 r₂ k₁ ≠ 0 ∧
      (∀ r : Fin 3, (d.omega0 *ᵥ v) r = 0) ∧
      (∀ k : Fin 3, ∀ j ∉ ({4, 5, 6} : Finset (Fin 8)), pderivFrac j (v k) = 0) ∧
      (v 0 ≠ 0 ∧ v 1 ≠ 0 ∨ v 0 ≠ 0 ∧ v 2 ≠ 0 ∨ v 1 ≠ 0 ∧ v 2 ≠ 0) ∧
      (∀ k : Fin 3, d.omega0 r₃ k = α * d.omega0 r₁ k + β * d.omega0 r₂ k) ∧
      (∀ j ∉ ({4, 5, 6} : Finset (Fin 8)), pderivFrac j α = 0 ∧ pderivFrac j β = 0) := by
  obtain ⟨hdet0, r₁, r₂, k₁, k₂, hmin⟩ := h2
  have hr12 : r₁ ≠ r₂ := fun h ↦ hmin (by subst h; ring)
  have hk12 : k₁ ≠ k₂ := fun h ↦ hmin (by subst h; ring)
  set r₃ := thirdFin3 r₁ r₂
  set k₃ := thirdFin3 k₁ k₂
  obtain ⟨hr31, hr32, hr_all⟩ := thirdFin3_spec hr12
  obtain ⟨hk31, hk32, hk_all⟩ := thirdFin3_spec hk12
  set M := d.omega0
  set Δ := M r₁ k₁ * M r₂ k₂ - M r₁ k₂ * M r₂ k₁
  -- Right kernel via Cramer's rule on cols `(k₁, k₂)` with `v k₃ = 1`:
  let v : Fin 3 → RatF (Fin 8) K := fun k ↦
    if k = k₁ then -(M r₂ k₂ * M r₁ k₃ - M r₁ k₂ * M r₂ k₃) / Δ
    else if k = k₂ then -(M r₁ k₁ * M r₂ k₃ - M r₂ k₁ * M r₁ k₃) / Δ
    else 1
  have hv_k1 : v k₁ = -(M r₂ k₂ * M r₁ k₃ - M r₁ k₂ * M r₂ k₃) / Δ := by simp [v]
  have hv_k2 : v k₂ = -(M r₁ k₁ * M r₂ k₃ - M r₂ k₁ * M r₁ k₃) / Δ := by simp [v, hk12.symm]
  have hv_k3 : v k₃ = 1 := by simp only [v]; rw [ite_eq_right hk31, ite_eq_right hk32]
  -- Left kernel via Cramer's rule on cols `(k₁, k₂)`:
  let α : RatF (Fin 8) K := (M r₃ k₁ * M r₂ k₂ - M r₃ k₂ * M r₂ k₁) / Δ
  let β : RatF (Fin 8) K := (M r₁ k₁ * M r₃ k₂ - M r₁ k₂ * M r₃ k₁) / Δ
  have hsum3 : ∀ (f : Fin 3 → RatF (Fin 8) K),
      ∑ k : Fin 3, f k = f k₁ + f k₂ + f k₃ := fun f ↦ by
    have hu : (Finset.univ : Finset (Fin 3)) = {k₁, k₂, k₃} := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hk_all k
    rw [hu, Finset.sum_insert (by
        intro h
        rcases Finset.mem_insert.mp h with h | h
        · exact hk12 h
        · exact hk31 (Finset.mem_singleton.mp h).symm),
      Finset.sum_insert (by
        intro h
        exact hk32 (Finset.mem_singleton.mp h).symm), Finset.sum_singleton, add_assoc]
  have hdet_exp :
      M r₁ k₁ * (M r₂ k₂ * M r₃ k₃ - M r₂ k₃ * M r₃ k₂) -
      M r₁ k₂ * (M r₂ k₁ * M r₃ k₃ - M r₂ k₃ * M r₃ k₁) +
      M r₁ k₃ * (M r₂ k₁ * M r₃ k₂ - M r₂ k₂ * M r₃ k₁) = 0 := by
    let eR : Equiv.Perm (Fin 3) :=
      { toFun := ![r₁, r₂, r₃]
        invFun := fun r ↦ if r = r₁ then 0 else if r = r₂ then 1 else 2
        left_inv := fun i ↦ by
          fin_cases i
          · change (if r₁ = r₁ then (0 : Fin 3) else if r₁ = r₂ then 1 else 2) = 0; rw [ite_eq_left rfl]
          · change (if r₂ = r₁ then (0 : Fin 3) else if r₂ = r₂ then 1 else 2) = 1; rw [ite_eq_right hr12.symm, ite_eq_left rfl]
          · change (if r₃ = r₁ then (0 : Fin 3) else if r₃ = r₂ then 1 else 2) = 2; rw [ite_eq_right hr31, ite_eq_right hr32]
        right_inv := fun r ↦ by
          rcases hr_all r with hr | hr | hr
          · rw [hr]; change ![r₁, r₂, r₃] (if r₁ = r₁ then 0 else if r₁ = r₂ then 1 else 2) = r₁; rw [ite_eq_left rfl]; rfl
          · rw [hr]; change ![r₁, r₂, r₃] (if r₂ = r₁ then 0 else if r₂ = r₂ then 1 else 2) = r₂; rw [ite_eq_right hr12.symm, ite_eq_left rfl]; rfl
          · rw [hr]; change ![r₁, r₂, r₃] (if r₃ = r₁ then 0 else if r₃ = r₂ then 1 else 2) = r₃; rw [ite_eq_right hr31, ite_eq_right hr32]; rfl }
    let eC : Equiv.Perm (Fin 3) :=
      { toFun := ![k₁, k₂, k₃]
        invFun := fun k ↦ if k = k₁ then 0 else if k = k₂ then 1 else 2
        left_inv := fun i ↦ by
          fin_cases i
          · change (if k₁ = k₁ then (0 : Fin 3) else if k₁ = k₂ then 1 else 2) = 0; rw [ite_eq_left rfl]
          · change (if k₂ = k₁ then (0 : Fin 3) else if k₂ = k₂ then 1 else 2) = 1; rw [ite_eq_right hk12.symm, ite_eq_left rfl]
          · change (if k₃ = k₁ then (0 : Fin 3) else if k₃ = k₂ then 1 else 2) = 2; rw [ite_eq_right hk31, ite_eq_right hk32]
        right_inv := fun k ↦ by
          rcases hk_all k with hk | hk | hk
          · rw [hk]; change ![k₁, k₂, k₃] (if k₁ = k₁ then 0 else if k₁ = k₂ then 1 else 2) = k₁; rw [ite_eq_left rfl]; rfl
          · rw [hk]; change ![k₁, k₂, k₃] (if k₂ = k₁ then 0 else if k₂ = k₂ then 1 else 2) = k₂; rw [ite_eq_right hk12.symm, ite_eq_left rfl]; rfl
          · rw [hk]; change ![k₁, k₂, k₃] (if k₃ = k₁ then 0 else if k₃ = k₂ then 1 else 2) = k₃; rw [ite_eq_right hk31, ite_eq_right hk32]; rfl }
    have hsub_det : (M.submatrix eR eC).det = 0 := by
      have h2 : (M.submatrix eR eC).det = (Equiv.Perm.sign eC : RatF (Fin 8) K) * (M.submatrix eR id).det := by
        simpa [Matrix.submatrix_submatrix] using Matrix.det_permute' eC (M.submatrix eR id)
      have h3 : (M.submatrix eR id).det = (Equiv.Perm.sign eR : RatF (Fin 8) K) * M.det := by
        rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute', Matrix.det_transpose]
      rw [h2, h3, hdet0, mul_zero, mul_zero]
    rw [Matrix.det_fin_three] at hsub_det
    have heR0 : eR 0 = r₁ := rfl; have heR1 : eR 1 = r₂ := rfl; have heR2 : eR 2 = r₃ := rfl
    have heC0 : eC 0 = k₁ := rfl; have heC1 : eC 1 = k₂ := rfl; have heC2 : eC 2 = k₃ := rfl
    simp only [Matrix.submatrix_apply, heR0, heR1, heR2, heC0, heC1, heC2] at hsub_det
    linear_combination hsub_det
  have hlk : ∀ k : Fin 3, M r₃ k = α * M r₁ k + β * M r₂ k := by
    intro k
    rcases hk_all k with hk | hk | hk
    · rw [hk]; simp only [α, β]; field_simp [hmin]; ring
    · rw [hk]; simp only [α, β]; field_simp [hmin]; ring
    · rw [hk]; change M r₃ k₃ = α * M r₁ k₃ + β * M r₂ k₃; simp only [α, β]; field_simp [hmin]; linear_combination hdet_exp
  have hmv : ∀ r : Fin 3, (M *ᵥ v) r = 0 := by
    intro r
    have h12 : (M *ᵥ v) r₁ = 0 ∧ (M *ᵥ v) r₂ = 0 := by
      constructor <;> (
        simp only [mulVec, dotProduct, hsum3, hv_k1, hv_k2, hv_k3]
        field_simp [hmin]; ring)
    rcases hr_all r with hr | hr | hr
    · rw [hr]; exact h12.1
    · rw [hr]; exact h12.2
    · rw [hr]; change (M *ᵥ v) r₃ = 0; simp only [mulVec, dotProduct, hlk]
      calc ∑ k : Fin 3, (α * M r₁ k + β * M r₂ k) * v k
          = α * (M *ᵥ v) r₁ + β * (M *ᵥ v) r₂ := by
            simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = 0 := by rw [h12.1, h12.2]; ring
  have hpd_M : ∀ r k j, j ∉ ({4, 5, 6} : Finset (Fin 8)) → pderivFrac j (M r k) = 0 :=
    fun r k j hj ↦ omega0_pderivFrac_eq_zero d hirr hvars r k hj
  have hpd_v : ∀ k j, j ∉ ({4, 5, 6} : Finset (Fin 8)) → pderivFrac j (v k) = 0 := by
    intro k j hj
    have hΔ0 : pderivFrac j Δ = 0 := by
      simp only [Δ, pderivFrac_sub, pderivFrac_mul, hpd_M _ _ j hj, zero_mul, mul_zero, add_zero, sub_self]
    simp only [v]
    split_ifs
    · simp only [pderivFrac_div, pderivFrac_neg, pderivFrac_sub, pderivFrac_mul, hpd_M _ _ j hj, hΔ0,
        zero_mul, mul_zero, add_zero, sub_self, neg_zero, zero_div]
    · simp only [pderivFrac_div, pderivFrac_neg, pderivFrac_sub, pderivFrac_mul, hpd_M _ _ j hj, hΔ0,
        zero_mul, mul_zero, add_zero, sub_self, neg_zero, zero_div]
    · exact pderivFrac_one j
  have hpd_ab : ∀ j, j ∉ ({4, 5, 6} : Finset (Fin 8)) → pderivFrac j α = 0 ∧ pderivFrac j β = 0 := by
    intro j hj
    have hΔ0 : pderivFrac j Δ = 0 := by
      simp only [Δ, pderivFrac_sub, pderivFrac_mul, hpd_M _ _ j hj, zero_mul, mul_zero, add_zero, sub_self]
    constructor <;> simp only [α, β, pderivFrac_div, pderivFrac_sub, pderivFrac_mul, hpd_M _ _ j hj, hΔ0,
      zero_mul, mul_zero, add_zero, sub_self, zero_div]
  have hv_supp : v 0 ≠ 0 ∧ v 1 ≠ 0 ∨ v 0 ≠ 0 ∧ v 2 ≠ 0 ∨ v 1 ≠ 0 ∧ v 2 ≠ 0 := by
    -- If at most one entry of `v` is nonzero, then since `v k₃ = 1 ≠ 0`, `v k₁ = v k₂ = 0`, so col `k₃` of `M` is zero!
    by_contra hnone
    have hv3_ne : v k₃ ≠ 0 := by rw [hv_k3]; exact one_ne_zero
    have hzero_other : ∀ k : Fin 3, k ≠ k₃ → v k = 0 := fun k hk ↦ by
      by_contra hvk
      apply hnone
      have hsub : ∀ a b : Fin 3, a ≠ b → v a ≠ 0 → v b ≠ 0 →
          v 0 ≠ 0 ∧ v 1 ≠ 0 ∨ v 0 ≠ 0 ∧ v 2 ≠ 0 ∨ v 1 ≠ 0 ∧ v 2 ≠ 0 := fun a b hab ha hb ↦ by
        fin_cases a <;> fin_cases b
        · exact absurd rfl hab
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr (Or.inl ⟨ha, hb⟩)
        · exact Or.inl ⟨hb, ha⟩
        · exact absurd rfl hab
        · exact Or.inr (Or.inr ⟨ha, hb⟩)
        · exact Or.inr (Or.inl ⟨hb, ha⟩)
        · exact Or.inr (Or.inr ⟨hb, ha⟩)
        · exact absurd rfl hab
      exact hsub k k₃ hk hvk hv3_ne
    have h1 : v k₁ = 0 ∧ v k₂ = 0 := ⟨hzero_other k₁ hk31.symm, hzero_other k₂ hk32.symm⟩
    obtain ⟨r, hr⟩ := exists_row_omega0_ne_zero d hirr hvars k₃
    have h0 := hmv r
    simp only [mulVec, dotProduct, hsum3, h1.1, h1.2, hv_k3, mul_zero, zero_add, mul_one] at h0
    exact hr h0
  exact ⟨r₁, r₂, r₃, k₁, k₂, k₃, v, α, β, hr12, hr31, hr32, hk12, hk31, hk32, hmin,
    hmv, hpd_v, hv_supp, hlk, hpd_ab⟩

/-- **Common-kernel bound**: if `v` spans `ker(d.omega0)` with at least two nonzero entries,
then the subspace `{w ∈ (RatF (Fin 8) K)^6 : ∀ ℓ, omega0At d ℓ *ᵥ π_ℓ(w) = 0}` has dimension `≤ 1`
(specifically, any two vectors in it are linearly dependent!). -/
theorem common_ker_dep_of_rank2 {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P)
    {r₁ r₂ k₁ k₂ : Fin 3} {v : Fin 3 → RatF (Fin 8) K}
    (hmin : d.omega0 r₁ k₁ * d.omega0 r₂ k₂ - d.omega0 r₁ k₂ * d.omega0 r₂ k₁ ≠ 0)
    (hmv : ∀ r : Fin 3, (d.omega0 *ᵥ v) r = 0)
    (hv_supp : v 0 ≠ 0 ∧ v 1 ≠ 0 ∨ v 0 ≠ 0 ∧ v 2 ≠ 0 ∨ v 1 ≠ 0 ∧ v 2 ≠ 0)
    {w₁ w₂ : Fin 6 → RatF (Fin 8) K}
    (hw1 : ∀ ℓ : Fin 4, ∀ r : Fin 3, (omega0At d ℓ *ᵥ (fun k ↦ w₁ (edgeSlot ℓ k))) r = 0)
    (hw2 : ∀ ℓ : Fin 4, ∀ r : Fin 3, (omega0At d ℓ *ᵥ (fun k ↦ w₂ (edgeSlot ℓ k))) r = 0) :
    ∃ a b : RatF (Fin 8) K, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ m : Fin 6, a * w₁ m + b * w₂ m = 0 := by
  -- Helper: on any face `ℓ`, any vector `z` in `ker(omega0At d ℓ)` is proportional to `v_ℓ := ratPerm2 (loPerm2 ℓ) ∘ v`!
  have hprop : ∀ (ℓ : Fin 4) (z : Fin 3 → RatF (Fin 8) K),
      (∀ r : Fin 3, (omega0At d ℓ *ᵥ z) r = 0) →
      ∀ (i j : Fin 3), ratPerm2 (loPerm2 ℓ) (v i) * z j = ratPerm2 (loPerm2 ℓ) (v j) * z i := by
    intro ℓ z hz i j
    set σ := ratPerm2 (K := K) (loPerm2 ℓ)
    have hM_eq : ∀ r k, omega0At d ℓ r k = σ (d.omega0 r k) := fun r k ↦ by
      rw [omega0At_eq_map_loPerm2 d ℓ]; rfl
    have hmin_l : σ (d.omega0 r₁ k₁) * σ (d.omega0 r₂ k₂) - σ (d.omega0 r₁ k₂) * σ (d.omega0 r₂ k₁) ≠ 0 := by
      rw [← map_mul, ← map_mul, ← map_sub]
      exact (map_ne_zero σ).mpr hmin
    have hk12 : k₁ ≠ k₂ := fun h ↦ hmin (by subst h; ring)
    set k₃ := thirdFin3 k₁ k₂
    obtain ⟨hk31, hk32, hk_all⟩ := thirdFin3_spec hk12
    have hsum3 : ∀ (f : Fin 3 → RatF (Fin 8) K), ∑ k : Fin 3, f k = f k₁ + f k₂ + f k₃ := fun f ↦ by
      fin_cases k₁ <;> fin_cases k₂ <;> simp_all [k₃, thirdFin3, Fin.sum_univ_three] <;> ring
    have hmv_l : ∀ r : Fin 3, σ (d.omega0 r k₁) * σ (v k₁) + σ (d.omega0 r k₂) * σ (v k₂) +
        σ (d.omega0 r k₃) * σ (v k₃) = 0 := fun r ↦ by
      have h0 := congrArg σ (hmv r)
      simp only [mulVec, dotProduct, hsum3, map_add, map_mul, map_zero] at h0
      exact h0
    have hz_l : ∀ r : Fin 3, σ (d.omega0 r k₁) * z k₁ + σ (d.omega0 r k₂) * z k₂ +
        σ (d.omega0 r k₃) * z k₃ = 0 := fun r ↦ by
      have h0 := hz r
      simp only [mulVec, dotProduct, hsum3, hM_eq] at h0
      exact h0
    -- Eliminate `k₁, k₂` in terms of `k₃`: `σ(v k₃) * z k = σ(v k) * z k₃`!
    have hrel_k : ∀ k : Fin 3, σ (v k₃) * z k = σ (v k) * z k₃ := by
      intro k
      have heq1 : σ (d.omega0 r₁ k₁) * (σ (v k₃) * z k₁ - σ (v k₁) * z k₃) +
          σ (d.omega0 r₁ k₂) * (σ (v k₃) * z k₂ - σ (v k₂) * z k₃) = 0 := by
        linear_combination σ (v k₃) * hz_l r₁ - z k₃ * hmv_l r₁
      have heq2 : σ (d.omega0 r₂ k₁) * (σ (v k₃) * z k₁ - σ (v k₁) * z k₃) +
          σ (d.omega0 r₂ k₂) * (σ (v k₃) * z k₂ - σ (v k₂) * z k₃) = 0 := by
        linear_combination σ (v k₃) * hz_l r₂ - z k₃ * hmv_l r₂
      rcases hk_all k with hk | hk | hk
      · rw [hk]
        have hfac : (σ (d.omega0 r₁ k₁) * σ (d.omega0 r₂ k₂) - σ (d.omega0 r₁ k₂) * σ (d.omega0 r₂ k₁)) *
            (σ (v k₃) * z k₁ - σ (v k₁) * z k₃) = 0 := by
          linear_combination σ (d.omega0 r₂ k₂) * heq1 - σ (d.omega0 r₁ k₂) * heq2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hmin_l)
      · rw [hk]
        have hfac : (σ (d.omega0 r₁ k₁) * σ (d.omega0 r₂ k₂) - σ (d.omega0 r₁ k₂) * σ (d.omega0 r₂ k₁)) *
            (σ (v k₃) * z k₂ - σ (v k₂) * z k₃) = 0 := by
          linear_combination -σ (d.omega0 r₂ k₁) * heq1 + σ (d.omega0 r₁ k₁) * heq2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hmin_l)
      · rw [hk]
    have hv3_ne : σ (v k₃) ≠ 0 := by
      intro h0
      have hv30 : v k₃ = 0 := σ.injective (h0.trans (map_zero σ).symm)
      have he1 : d.omega0 r₁ k₁ * v k₁ + d.omega0 r₁ k₂ * v k₂ = 0 := by
        have := hmv r₁; simp only [mulVec, dotProduct, hsum3, hv30, mul_zero, add_zero] at this; exact this
      have he2 : d.omega0 r₂ k₁ * v k₁ + d.omega0 r₂ k₂ * v k₂ = 0 := by
        have := hmv r₂; simp only [mulVec, dotProduct, hsum3, hv30, mul_zero, add_zero] at this; exact this
      have hv10 : v k₁ = 0 := (mul_eq_zero.mp (show (d.omega0 r₁ k₁ * d.omega0 r₂ k₂ - d.omega0 r₁ k₂ * d.omega0 r₂ k₁) * v k₁ = 0 by
        linear_combination d.omega0 r₂ k₂ * he1 - d.omega0 r₁ k₂ * he2)).resolve_left hmin
      have hv20 : v k₂ = 0 := (mul_eq_zero.mp (show (d.omega0 r₁ k₁ * d.omega0 r₂ k₂ - d.omega0 r₁ k₂ * d.omega0 r₂ k₁) * v k₂ = 0 by
        linear_combination -d.omega0 r₂ k₁ * he1 + d.omega0 r₁ k₁ * he2)).resolve_left hmin
      have hall0 : ∀ k, v k = 0 := fun k ↦ by rcases hk_all k with rfl | rfl | rfl <;> assumption
      rcases hv_supp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h (hall0 _)
    apply mul_left_cancel₀ hv3_ne
    calc σ (v k₃) * (σ (v i) * z j) = σ (v i) * (σ (v k₃) * z j) := by ring
      _ = σ (v i) * (σ (v j) * z k₃) := by rw [hrel_k j]
      _ = σ (v j) * (σ (v i) * z k₃) := by ring
      _ = σ (v j) * (σ (v k₃) * z i) := by rw [← hrel_k i]
      _ = σ (v k₃) * (σ (v j) * z i) := by ring
  -- Helper: if `w` lies in the common kernel and vanishes at a chosen anchor edge `m₀`, then `w = 0`!
  have hvanish : ∀ (m₀ : Fin 6),
      (m₀ = 0 ∧ (v 0 ≠ 0 ∧ v 1 ≠ 0 ∨ v 0 ≠ 0 ∧ v 2 ≠ 0)) ∨ (m₀ = 4 ∧ v 1 ≠ 0 ∧ v 2 ≠ 0) →
      ∀ w : Fin 6 → RatF (Fin 8) K,
        (∀ ℓ : Fin 4, ∀ r : Fin 3, (omega0At d ℓ *ᵥ (fun k ↦ w (edgeSlot ℓ k))) r = 0) →
        w m₀ = 0 → ∀ m : Fin 6, w m = 0 := by
    intro m₀ hm₀ w hw hwm0
    have hstep : ∀ (ℓ : Fin 4) (i j : Fin 3), v i ≠ 0 → w (edgeSlot ℓ i) = 0 → w (edgeSlot ℓ j) = 0 := by
      intro ℓ i j hvi hwi
      have hp := hprop ℓ (fun k ↦ w (edgeSlot ℓ k)) (hw ℓ) i j
      rw [hwi, mul_zero] at hp
      exact (mul_eq_zero.mp hp).resolve_left ((map_ne_zero (ratPerm2 (K := K) (loPerm2 ℓ))).mpr hvi)
    rcases hm₀ with ⟨rfl, ⟨hv0, hv1⟩ | ⟨hv0, hv2⟩⟩ | ⟨rfl, hv1, hv2⟩
    · have hw1 : w 1 = 0 := hstep 0 0 1 hv0 hwm0
      have hw3 : w 3 = 0 := hstep 0 0 2 hv0 hwm0
      have hw2 : w 2 = 0 := hstep 1 0 1 hv0 hwm0
      have hw4 : w 4 = 0 := hstep 1 0 2 hv0 hwm0
      have hw5 : w 5 = 0 := hstep 2 0 2 hv0 hw1
      intro m; fin_cases m <;> assumption
    · have hw1 : w 1 = 0 := hstep 0 0 1 hv0 hwm0
      have hw3 : w 3 = 0 := hstep 0 0 2 hv0 hwm0
      have hw2 : w 2 = 0 := hstep 1 0 1 hv0 hwm0
      have hw4 : w 4 = 0 := hstep 1 0 2 hv0 hwm0
      have hw5 : w 5 = 0 := hstep 3 0 2 hv0 hw3
      intro m; fin_cases m <;> assumption
    · have hw3 : w 3 = 0 := hstep 3 1 0 hv1 hwm0
      have hw5 : w 5 = 0 := hstep 3 1 2 hv1 hwm0
      have hw0 : w 0 = 0 := hstep 1 2 0 hv2 hwm0
      have hw2 : w 2 = 0 := hstep 1 2 1 hv2 hwm0
      have hw1 : w 1 = 0 := hstep 0 2 1 hv2 hw3
      intro m; fin_cases m <;> assumption
  -- Pick anchor `m₀ = 0` or `4`, then take `a = w₂ m₀, b = -w₁ m₀` (or `(1, 0)` if `w₁ m₀ = 0`)!
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Fin 6,
      (m₀ = 0 ∧ (v 0 ≠ 0 ∧ v 1 ≠ 0 ∨ v 0 ≠ 0 ∧ v 2 ≠ 0)) ∨ (m₀ = 4 ∧ v 1 ≠ 0 ∧ v 2 ≠ 0) := by
    rcases hv_supp with h | h | h
    · exact ⟨0, Or.inl ⟨rfl, Or.inl h⟩⟩
    · exact ⟨0, Or.inl ⟨rfl, Or.inr h⟩⟩
    · exact ⟨4, Or.inr ⟨rfl, h⟩⟩
  by_cases h0 : w₁ m₀ = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, fun m ↦ by rw [one_mul, zero_mul, add_zero]; exact hvanish m₀ hm₀ w₁ hw1 h0 m⟩
  · refine ⟨w₂ m₀, -w₁ m₀, Or.inr (neg_ne_zero.mpr h0), ?_⟩
    refine hvanish m₀ hm₀ (fun m ↦ w₂ m₀ * w₁ m + (-w₁ m₀) * w₂ m) (fun ℓ r ↦ ?_) (by ring)
    have h1 := hw1 ℓ r; have h2 := hw2 ℓ r
    simp only [mulVec, dotProduct] at h1 h2 ⊢
    calc ∑ k : Fin 3, omega0At d ℓ r k * (w₂ m₀ * w₁ (edgeSlot ℓ k) + -w₁ m₀ * w₂ (edgeSlot ℓ k))
        = w₂ m₀ * (∑ k : Fin 3, omega0At d ℓ r k * w₁ (edgeSlot ℓ k)) -
          w₁ m₀ * (∑ k : Fin 3, omega0At d ℓ r k * w₂ (edgeSlot ℓ k)) := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 0 := by rw [h1, h2]; ring

/-- Extract `(w, V₀, V₁)` in the span of `U` (hence free of `X₀, X₇` and satisfying the upper-cube
equation) with `w ≠ 0` in the common kernel of all `omega0At d ℓ`, `omega0At d ℓ *ᵥ π_ℓ(V_i) = e_i`
on rows `(r₁, r₂)`, and prove that the left-kernel ratios `α, β` are CONSTANTS `∈ K`! -/
theorem exists_basis_and_const_leftKer [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hr4 : d.IsLowerRank4) (hr4_rev : d.revData.IsLowerRank4)
    {r₁ r₂ r₃ k₁ k₂ : Fin 3} {v : Fin 3 → RatF (Fin 8) K} {α β : RatF (Fin 8) K}
    (hr31 : r₃ ≠ r₁) (hr32 : r₃ ≠ r₂)
    (hmin : d.omega0 r₁ k₁ * d.omega0 r₂ k₂ - d.omega0 r₁ k₂ * d.omega0 r₂ k₁ ≠ 0)
    (hmv : ∀ r : Fin 3, (d.omega0 *ᵥ v) r = 0)
    (hv_supp : v 0 ≠ 0 ∧ v 1 ≠ 0 ∨ v 0 ≠ 0 ∧ v 2 ≠ 0 ∨ v 1 ≠ 0 ∧ v 2 ≠ 0)
    (hlk : ∀ k : Fin 3, d.omega0 r₃ k = α * d.omega0 r₁ k + β * d.omega0 r₂ k)
    (hpd_ab : ∀ j ∉ ({4, 5, 6} : Finset (Fin 8)), pderivFrac j α = 0 ∧ pderivFrac j β = 0) :
    ∃ (w V0 V1 : Fin 6 → RatF (Fin 8) K) (α0 β0 : K),
      α = algebraMap K (RatF (Fin 8) K) α0 ∧ β = algebraMap K (RatF (Fin 8) K) β0 ∧
      (∃ m : Fin 6, w m ≠ 0) ∧
      (∀ ℓ : Fin 4, ∀ r : Fin 3, (omega0At d ℓ *ᵥ (fun k ↦ w (edgeSlot ℓ k))) r = 0) ∧
      (∀ ℓ : Fin 4, (omega0At d ℓ *ᵥ (fun k ↦ V0 (edgeSlot ℓ k))) r₁ = 1 ∧
                    (omega0At d ℓ *ᵥ (fun k ↦ V0 (edgeSlot ℓ k))) r₂ = 0) ∧
      (∀ ℓ : Fin 4, (omega0At d ℓ *ᵥ (fun k ↦ V1 (edgeSlot ℓ k))) r₁ = 0 ∧
                    (omega0At d ℓ *ᵥ (fun k ↦ V1 (edgeSlot ℓ k))) r₂ = 1) ∧
      (∀ u : Fin 4,
        ∑ k : Fin 3, (evenJac d ⟨4 + u.val, by omega⟩ ⟨1 + (starSlot u k).val, by omega⟩ /
          evenJac d ⟨4 + u.val, by omega⟩ 7) * w (starSlot u k) =
        ∑ k : Fin 3, (evenJac d 4 ⟨1 + (starSlot 0 k).val, by omega⟩ /
          evenJac d 4 7) * w (starSlot 0 k)) ∧
      (∀ u : Fin 4,
        ∑ k : Fin 3, (evenJac d ⟨4 + u.val, by omega⟩ ⟨1 + (starSlot u k).val, by omega⟩ /
          evenJac d ⟨4 + u.val, by omega⟩ 7) * V0 (starSlot u k) =
        ∑ k : Fin 3, (evenJac d 4 ⟨1 + (starSlot 0 k).val, by omega⟩ /
          evenJac d 4 7) * V0 (starSlot 0 k)) ∧
      (∀ u : Fin 4,
        ∑ k : Fin 3, (evenJac d ⟨4 + u.val, by omega⟩ ⟨1 + (starSlot u k).val, by omega⟩ /
          evenJac d ⟨4 + u.val, by omega⟩ 7) * V1 (starSlot u k) =
        ∑ k : Fin 3, (evenJac d 4 ⟨1 + (starSlot 0 k).val, by omega⟩ /
          evenJac d 4 7) * V1 (starSlot 0 k)) := by
  obtain ⟨U, hU_li, -, -, hU_om, hU_up⟩ :=
    exists_pivot_space_of_lowerRank4 d hirr hMA hvars hGA hr4 hr4_rev
  -- Define `C : Fin 2 → Fin 3 → RatF (Fin 8) K` by `C 0 a = (omega0At d 0 *ᵥ π_0(U a)) r₁`, `C 1 a = ... r₂`.
  let c1 : Fin 3 → RatF (Fin 8) K := fun a ↦ (omega0At d 0 *ᵥ (fun k ↦ U a (edgeSlot 0 k))) r₁
  let c2 : Fin 3 → RatF (Fin 8) K := fun a ↦ (omega0At d 0 *ᵥ (fun k ↦ U a (edgeSlot 0 k))) r₂
  let linU : (Fin 3 → RatF (Fin 8) K) → (Fin 6 → RatF (Fin 8) K) :=
    fun t m ↦ t 0 * U 0 m + t 1 * U 1 m + t 2 * U 2 m
  have hlinU_om : ∀ (t : Fin 3 → RatF (Fin 8) K) (ℓ : Fin 4) (r : Fin 3),
      (omega0At d ℓ *ᵥ (fun k ↦ linU t (edgeSlot ℓ k))) r =
      t 0 * (omega0At d 0 *ᵥ (fun k ↦ U 0 (edgeSlot 0 k))) r +
      t 1 * (omega0At d 0 *ᵥ (fun k ↦ U 1 (edgeSlot 0 k))) r +
      t 2 * (omega0At d 0 *ᵥ (fun k ↦ U 2 (edgeSlot 0 k))) r := by
    intro t ℓ r
    rw [← hU_om 0 ℓ r, ← hU_om 1 ℓ r, ← hU_om 2 ℓ r]
    simp only [mulVec, dotProduct, linU, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hlinU_up : ∀ (t : Fin 3 → RatF (Fin 8) K) (u : Fin 4),
      ∑ k : Fin 3, (evenJac d ⟨4 + u.val, by omega⟩ ⟨1 + (starSlot u k).val, by omega⟩ /
        evenJac d ⟨4 + u.val, by omega⟩ 7) * linU t (starSlot u k) =
      ∑ k : Fin 3, (evenJac d 4 ⟨1 + (starSlot 0 k).val, by omega⟩ /
        evenJac d 4 7) * linU t (starSlot 0 k) := by
    intro t u
    simp only [linU]
    have hsplit : ∀ (u' : Fin 4),
        ∑ k : Fin 3, (evenJac d ⟨4 + u'.val, by omega⟩ ⟨1 + (starSlot u' k).val, by omega⟩ /
          evenJac d ⟨4 + u'.val, by omega⟩ 7) *
            (t 0 * U 0 (starSlot u' k) + t 1 * U 1 (starSlot u' k) + t 2 * U 2 (starSlot u' k)) =
        t 0 * (∑ k : Fin 3, (evenJac d ⟨4 + u'.val, by omega⟩ ⟨1 + (starSlot u' k).val, by omega⟩ /
          evenJac d ⟨4 + u'.val, by omega⟩ 7) * U 0 (starSlot u' k)) +
        t 1 * (∑ k : Fin 3, (evenJac d ⟨4 + u'.val, by omega⟩ ⟨1 + (starSlot u' k).val, by omega⟩ /
          evenJac d ⟨4 + u'.val, by omega⟩ 7) * U 1 (starSlot u' k)) +
        t 2 * (∑ k : Fin 3, (evenJac d ⟨4 + u'.val, by omega⟩ ⟨1 + (starSlot u' k).val, by omega⟩ /
          evenJac d ⟨4 + u'.val, by omega⟩ 7) * U 2 (starSlot u' k)) := fun u' ↦ by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit u, hU_up 0 u, hU_up 1 u, hU_up 2 u]
    have hsplit0 := hsplit 0
    exact hsplit0.symm
  have hlinU_ne : ∀ t : Fin 3 → RatF (Fin 8) K, (∃ i, t i ≠ 0) → ∃ m : Fin 6, linU t m ≠ 0 := by
    intro t ⟨i, hi⟩
    by_contra hall; push Not at hall
    have h0 : ∑ a : Fin 3, t a • U a = 0 := by
      ext m; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_three]
      exact hall m
    exact hi (Fintype.linearIndependent_iff.mp hU_li t h0 i)
  have hlk_at : ∀ (ℓ : Fin 4) (z : Fin 3 → RatF (Fin 8) K),
      (omega0At d ℓ *ᵥ z) r₃ =
        ratPerm2 (loPerm2 ℓ) α * (omega0At d ℓ *ᵥ z) r₁ +
        ratPerm2 (loPerm2 ℓ) β * (omega0At d ℓ *ᵥ z) r₂ := by
    intro ℓ z
    have hM : ∀ k, omega0At d ℓ r₃ k =
        ratPerm2 (loPerm2 ℓ) α * omega0At d ℓ r₁ k + ratPerm2 (loPerm2 ℓ) β * omega0At d ℓ r₂ k := fun k ↦ by
      simp only [omega0At_eq_map_loPerm2 d ℓ, Matrix.map_apply, hlk k, map_add, map_mul]
    simp only [mulVec, dotProduct, hM, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  -- Show the `2 × 3` matrix `[c1; c2]` has some nonzero `2 × 2` minor!
  have hminor_ex : ∃ i j : Fin 3, c1 i * c2 j - c1 j * c2 i ≠ 0 := by
    by_contra hnone
    push Not at hnone
    -- Then `ker([c1; c2])` contains TWO linearly independent vectors `t₁, t₂ ∈ (RatF)^3`!
    have hex2 : ∃ t₁ t₂ : Fin 3 → RatF (Fin 8) K,
        (∀ a b : RatF (Fin 8) K, (∀ i, a * t₁ i + b * t₂ i = 0) → a = 0 ∧ b = 0) ∧
        (t₁ 0 * c1 0 + t₁ 1 * c1 1 + t₁ 2 * c1 2 = 0) ∧
        (t₁ 0 * c2 0 + t₁ 1 * c2 1 + t₁ 2 * c2 2 = 0) ∧
        (t₂ 0 * c1 0 + t₂ 1 * c1 1 + t₂ 2 * c1 2 = 0) ∧
        (t₂ 0 * c2 0 + t₂ 1 * c2 1 + t₂ 2 * c2 2 = 0) := by
      -- Since all `2 × 2` minors of `[c1; c2]` vanish, `c1` and `c2` are proportional!
      by_cases hc1 : c1 0 = 0 ∧ c1 1 = 0 ∧ c1 2 = 0
      · by_cases hc2 : c2 0 = 0 ∧ c2 1 = 0 ∧ c2 2 = 0
        · exact ⟨![1, 0, 0], ![0, 1, 0], fun a b h ↦
            ⟨by simpa using h 0, by simpa using h 1⟩,
            by simp [hc1], by simp [hc2], by simp [hc1], by simp [hc2]⟩
        · have hex : ∃ p : Fin 3, c2 p ≠ 0 := by by_contra h; push Not at h; exact hc2 ⟨h 0, h 1, h 2⟩
          obtain ⟨p, hp⟩ := hex
          -- Pick the other two indices `q₁, q₂`!
          have hq : ∃ q₁ q₂ : Fin 3, q₁ ≠ p ∧ q₂ ≠ p ∧ q₁ ≠ q₂ := by
            fin_cases p
            · exact ⟨1, 2, by decide, by decide, by decide⟩
            · exact ⟨0, 2, by decide, by decide, by decide⟩
            · exact ⟨0, 1, by decide, by decide, by decide⟩
          obtain ⟨q₁, q₂, hq1p, hq2p, hq12⟩ := hq
          let t₁ : Fin 3 → RatF (Fin 8) K := fun i ↦ if i = q₁ then c2 p else if i = p then -c2 q₁ else 0
          let t₂ : Fin 3 → RatF (Fin 8) K := fun i ↦ if i = q₂ then c2 p else if i = p then -c2 q₂ else 0
          refine ⟨t₁, t₂, fun a b h ↦ ?_, ?_, ?_, ?_, ?_⟩
          · have h1 := h q₁; have h2 := h q₂
            simp only [t₁, t₂, ite_eq_left rfl, ite_eq_right hq12, ite_eq_right hq12.symm, ite_eq_right hq1p, ite_eq_right hq2p,
              mul_zero, add_zero, zero_add] at h1 h2
            exact ⟨(mul_eq_zero.mp h1).resolve_right hp, (mul_eq_zero.mp h2).resolve_right hp⟩
          · simp [hc1]
          · fin_cases p <;> fin_cases q₁ <;> first | exact absurd rfl hq1p | (simp [t₁]; ring)
          · simp [hc1]
          · fin_cases p <;> fin_cases q₂ <;> first | exact absurd rfl hq2p | (simp [t₂]; ring)
      · have hex : ∃ p : Fin 3, c1 p ≠ 0 := by by_contra h; push Not at h; exact hc1 ⟨h 0, h 1, h 2⟩
        obtain ⟨p, hp⟩ := hex
        have hprop : ∀ i : Fin 3, c2 i = (c2 p / c1 p) * c1 i := fun i ↦ by
          have h0 := hnone p i; field_simp [hp]; linear_combination h0
        have hq : ∃ q₁ q₂ : Fin 3, q₁ ≠ p ∧ q₂ ≠ p ∧ q₁ ≠ q₂ := by
          fin_cases p
          · exact ⟨1, 2, by decide, by decide, by decide⟩
          · exact ⟨0, 2, by decide, by decide, by decide⟩
          · exact ⟨0, 1, by decide, by decide, by decide⟩
        obtain ⟨q₁, q₂, hq1p, hq2p, hq12⟩ := hq
        let t₁ : Fin 3 → RatF (Fin 8) K := fun i ↦ if i = q₁ then c1 p else if i = p then -c1 q₁ else 0
        let t₂ : Fin 3 → RatF (Fin 8) K := fun i ↦ if i = q₂ then c1 p else if i = p then -c1 q₂ else 0
        have ht1 : t₁ 0 * c1 0 + t₁ 1 * c1 1 + t₁ 2 * c1 2 = 0 := by
          fin_cases p <;> fin_cases q₁ <;> first | exact absurd rfl hq1p | (simp [t₁]; ring)
        have ht2 : t₂ 0 * c1 0 + t₂ 1 * c1 1 + t₂ 2 * c1 2 = 0 := by
          fin_cases p <;> fin_cases q₂ <;> first | exact absurd rfl hq2p | (simp [t₂]; ring)
        refine ⟨t₁, t₂, fun a b h ↦ ?_, ht1, ?_, ht2, ?_⟩
        · have h1 := h q₁; have h2 := h q₂
          simp only [t₁, t₂, ite_eq_left rfl, ite_eq_right hq12, ite_eq_right hq12.symm, ite_eq_right hq1p, ite_eq_right hq2p,
            mul_zero, add_zero, zero_add] at h1 h2
          exact ⟨(mul_eq_zero.mp h1).resolve_right hp, (mul_eq_zero.mp h2).resolve_right hp⟩
        · rw [hprop 0, hprop 1, hprop 2]; linear_combination (c2 p / c1 p) * ht1
        · rw [hprop 0, hprop 1, hprop 2]; linear_combination (c2 p / c1 p) * ht2
    obtain ⟨t₁, t₂, hind, ht1c1, ht1c2, ht2c1, ht2c2⟩ := hex2
    have hker_of : ∀ (t : Fin 3 → RatF (Fin 8) K),
        t 0 * c1 0 + t 1 * c1 1 + t 2 * c1 2 = 0 →
        t 0 * c2 0 + t 1 * c2 1 + t 2 * c2 2 = 0 →
        ∀ (ℓ : Fin 4) (r : Fin 3), (omega0At d ℓ *ᵥ (fun k ↦ linU t (edgeSlot ℓ k))) r = 0 := by
      intro t h1 h2 ℓ r
      have hr1 : (omega0At d ℓ *ᵥ (fun k ↦ linU t (edgeSlot ℓ k))) r₁ = 0 := by
        rw [hlinU_om]; exact h1
      have hr2 : (omega0At d ℓ *ᵥ (fun k ↦ linU t (edgeSlot ℓ k))) r₂ = 0 := by
        rw [hlinU_om]; exact h2
      have hr12 : r₁ ≠ r₂ := fun h ↦ hmin (by subst h; ring)
      have hall_r : r = r₁ ∨ r = r₂ ∨ r = r₃ := by
        by_contra hnone; push Not at hnone
        have h1 : r.val ≠ r₁.val := Fin.val_ne_of_ne hnone.1
        have h2 : r.val ≠ r₂.val := Fin.val_ne_of_ne hnone.2.1
        have h3 : r.val ≠ r₃.val := Fin.val_ne_of_ne hnone.2.2
        have h12 : r₁.val ≠ r₂.val := Fin.val_ne_of_ne hr12
        have h31 : r₃.val ≠ r₁.val := Fin.val_ne_of_ne hr31
        have h32 : r₃.val ≠ r₂.val := Fin.val_ne_of_ne hr32
        omega
      rcases hall_r with hr | hr | hr
      · rw [hr]; exact hr1
      · rw [hr]; exact hr2
      · rw [hr, hlk_at, hr1, hr2]; ring
    obtain ⟨a, b, hab, hdep⟩ := common_ker_dep_of_rank2 d hmin hmv hv_supp
      (hker_of t₁ ht1c1 ht1c2) (hker_of t₂ ht2c1 ht2c2)
    have hcomb : linU (fun i ↦ a * t₁ i + b * t₂ i) = fun _ ↦ 0 := by
      ext m; simp only [linU]
      calc (a * t₁ 0 + b * t₂ 0) * U 0 m + (a * t₁ 1 + b * t₂ 1) * U 1 m + (a * t₁ 2 + b * t₂ 2) * U 2 m
          = a * linU t₁ m + b * linU t₂ m := by simp only [linU]; ring
        _ = 0 := hdep m
    have ht0 : ∀ i : Fin 3, a * t₁ i + b * t₂ i = 0 := by
      by_contra hne; push Not at hne
      obtain ⟨m, hm⟩ := hlinU_ne _ hne
      exact hm (congrFun hcomb m)
    obtain ⟨ha0, hb0⟩ := hind a b ht0
    rcases hab with ha | hb
    · exact ha ha0
    · exact hb hb0
  -- Now we have `(i, j)` with `D := c1 i * c2 j - c1 j * c2 i ≠ 0`!
  obtain ⟨i, j, hD⟩ := hminor_ex
  have hij : i ≠ j := fun h ↦ hD (by subst h; ring)
  set l := thirdFin3 i j
  obtain ⟨hli, hlj, hl_all⟩ := thirdFin3_spec hij
  set D := c1 i * c2 j - c1 j * c2 i
  have hsum_t : ∀ (f : Fin 3 → RatF (Fin 8) K), f 0 + f 1 + f 2 = f i + f j + f l := fun f ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [l, thirdFin3] <;> ring
  -- Construct `tw` (in `ker([c1; c2])`, `tw l = 1`), `t0` (`(c1, c2) ↦ (1, 0)`), `t1` (`(c1, c2) ↦ (0, 1)`)!
  let tw : Fin 3 → RatF (Fin 8) K := fun a ↦
    if a = i then -(c2 j * c1 l - c1 j * c2 l) / D
    else if a = j then -(c1 i * c2 l - c2 i * c1 l) / D
    else 1
  let t0 : Fin 3 → RatF (Fin 8) K := fun a ↦
    if a = i then c2 j / D else if a = j then -c2 i / D else 0
  let t1 : Fin 3 → RatF (Fin 8) K := fun a ↦
    if a = i then -c1 j / D else if a = j then c1 i / D else 0
  have htw_eq : tw i = -(c2 j * c1 l - c1 j * c2 l) / D ∧
      tw j = -(c1 i * c2 l - c2 i * c1 l) / D ∧ tw l = 1 :=
    ⟨by simp [tw], by simp [tw, hij.symm], by change (if l = i then _ else if l = j then _ else 1) = 1; rw [ite_eq_right hli, ite_eq_right hlj]⟩
  have ht0_eq : t0 i = c2 j / D ∧ t0 j = -c2 i / D ∧ t0 l = 0 :=
    ⟨by simp [t0], by simp [t0, hij.symm], by change (if l = i then _ else if l = j then _ else 0) = 0; rw [ite_eq_right hli, ite_eq_right hlj]⟩
  have ht1_eq : t1 i = -c1 j / D ∧ t1 j = c1 i / D ∧ t1 l = 0 :=
    ⟨by simp [t1], by simp [t1, hij.symm], by change (if l = i then _ else if l = j then _ else 0) = 0; rw [ite_eq_right hli, ite_eq_right hlj]⟩
  have hr12 : r₁ ≠ r₂ := fun h ↦ hmin (by subst h; ring)
  have hall_r : ∀ r : Fin 3, r = r₁ ∨ r = r₂ ∨ r = r₃ := fun r ↦
    (by decide : ∀ a b c x : Fin 3, a ≠ b → c ≠ a → c ≠ b → x = a ∨ x = b ∨ x = c) r₁ r₂ r₃ r hr12 hr31 hr32
  have hw_om : ∀ (ℓ : Fin 4) (r : Fin 3), (omega0At d ℓ *ᵥ (fun k ↦ linU tw (edgeSlot ℓ k))) r = 0 := by
    intro ℓ r
    have h1 : (omega0At d ℓ *ᵥ (fun k ↦ linU tw (edgeSlot ℓ k))) r₁ = 0 := by
      rw [hlinU_om]; change tw 0 * c1 0 + tw 1 * c1 1 + tw 2 * c1 2 = 0
      rw [hsum_t (fun a ↦ tw a * c1 a), htw_eq.1, htw_eq.2.1, htw_eq.2.2]; field_simp [hD]; ring
    have h2 : (omega0At d ℓ *ᵥ (fun k ↦ linU tw (edgeSlot ℓ k))) r₂ = 0 := by
      rw [hlinU_om]; change tw 0 * c2 0 + tw 1 * c2 1 + tw 2 * c2 2 = 0
      rw [hsum_t (fun a ↦ tw a * c2 a), htw_eq.1, htw_eq.2.1, htw_eq.2.2]; field_simp [hD]; ring
    rcases hall_r r with rfl | rfl | rfl
    · exact h1
    · exact h2
    · rw [hlk_at, h1, h2]; ring
  have hV0_om : ∀ ℓ : Fin 4,
      (omega0At d ℓ *ᵥ (fun k ↦ linU t0 (edgeSlot ℓ k))) r₁ = 1 ∧
      (omega0At d ℓ *ᵥ (fun k ↦ linU t0 (edgeSlot ℓ k))) r₂ = 0 := fun ℓ ↦ by
    constructor
    · rw [hlinU_om]; change t0 0 * c1 0 + t0 1 * c1 1 + t0 2 * c1 2 = 1
      rw [hsum_t (fun a ↦ t0 a * c1 a), ht0_eq.1, ht0_eq.2.1, ht0_eq.2.2]; field_simp [hD]; simp only [D]; ring
    · rw [hlinU_om]; change t0 0 * c2 0 + t0 1 * c2 1 + t0 2 * c2 2 = 0
      rw [hsum_t (fun a ↦ t0 a * c2 a), ht0_eq.1, ht0_eq.2.1, ht0_eq.2.2]; field_simp [hD]; ring
  have hV1_om : ∀ ℓ : Fin 4,
      (omega0At d ℓ *ᵥ (fun k ↦ linU t1 (edgeSlot ℓ k))) r₁ = 0 ∧
      (omega0At d ℓ *ᵥ (fun k ↦ linU t1 (edgeSlot ℓ k))) r₂ = 1 := fun ℓ ↦ by
    constructor
    · rw [hlinU_om]; change t1 0 * c1 0 + t1 1 * c1 1 + t1 2 * c1 2 = 0
      rw [hsum_t (fun a ↦ t1 a * c1 a), ht1_eq.1, ht1_eq.2.1, ht1_eq.2.2]; field_simp [hD]; ring
    · rw [hlinU_om]; change t1 0 * c2 0 + t1 1 * c2 1 + t1 2 * c2 2 = 1
      rw [hsum_t (fun a ↦ t1 a * c2 a), ht1_eq.1, ht1_eq.2.1, ht1_eq.2.2]; field_simp [hD]; ring
  -- Deduce `ratPerm2 (loPerm2 ℓ) α` and `ratPerm2 (loPerm2 ℓ) β` are independent of `ℓ`, hence CONSTANT `∈ K`!
  have hconst_of_loPerm : ∀ f : RatF (Fin 8) K,
      (∀ s ∉ ({4, 5, 6} : Finset (Fin 8)), pderivFrac s f = 0) →
      (∀ ℓ : Fin 4, ratPerm2 (loPerm2 ℓ) f = ratPerm2 (loPerm2 0) f) →
      ∃ c : K, f = algebraMap K (RatF (Fin 8) K) c := by
    intro f hf hinv
    refine exists_const_all2 fun s ↦ ?_
    by_cases hs : s ∈ ({4, 5, 6} : Finset (Fin 8))
    · -- Use `ratPerm2 (loPerm2 3) f = f` vs `loPerm2 0` (maps `{4,5,6} ↦ {1,2,4}`), `loPerm2 1` (`↦ {1,3,5}`), `loPerm2 2` (`↦ {2,3,6}`)!
      have h3 : ratPerm2 (loPerm2 3) f = f := by
        have hid : loPerm2 3 = Equiv.refl (Fin 8) := by ext x; rfl
        rw [hid]; exact ratPerm2_refl f
      have h30 : f = ratPerm2 (loPerm2 0) f := h3.symm.trans (hinv 3)
      have h31 : f = ratPerm2 (loPerm2 1) f := h30.trans (hinv 1).symm
      have h32 : f = ratPerm2 (loPerm2 2) f := h30.trans (hinv 2).symm
      have hs' : s = 4 ∨ s = 5 ∨ s = 6 := by simp at hs; exact hs
      rcases hs' with rfl | rfl | rfl
      · -- `loPerm2 2` has `(loPerm2 2).symm 4 = 2 ∉ {4,5,6}`!
        have h := congrArg (pderivFrac 4) h32
        rw [pderivFrac_ratPerm2] at h
        have hsym : (loPerm2 2).symm 4 = 2 := by decide
        rw [hsym, hf 2 (by decide), map_zero] at h; exact h
      · -- `loPerm2 0` has `(loPerm2 0).symm 5 = 1 ∉ {4,5,6}`!
        have h := congrArg (pderivFrac 5) h30
        rw [pderivFrac_ratPerm2] at h
        have hsym : (loPerm2 0).symm 5 = 1 := by decide
        rw [hsym, hf 1 (by decide), map_zero] at h; exact h
      · -- `loPerm2 0` has `(loPerm2 0).symm 6 = 2 ∉ {4,5,6}`!
        have h := congrArg (pderivFrac 6) h30
        rw [pderivFrac_ratPerm2] at h
        have hsym : (loPerm2 0).symm 6 = 2 := by decide
        rw [hsym, hf 2 (by decide), map_zero] at h; exact h
    · exact hf s hs
  obtain ⟨α0, hα0⟩ := hconst_of_loPerm α (fun s hs ↦ (hpd_ab s hs).1) fun ℓ ↦ by
    have h1 := hlk_at ℓ (fun k ↦ linU t0 (edgeSlot ℓ k))
    have h2 := hlk_at 0 (fun k ↦ linU t0 (edgeSlot 0 k))
    rw [(hV0_om ℓ).1, (hV0_om ℓ).2, mul_one, mul_zero, add_zero] at h1
    rw [(hV0_om 0).1, (hV0_om 0).2, mul_one, mul_zero, add_zero] at h2
    rw [← h1, ← h2, hlinU_om, hlinU_om]
  obtain ⟨β0, hβ0⟩ := hconst_of_loPerm β (fun s hs ↦ (hpd_ab s hs).2) fun ℓ ↦ by
    have h1 := hlk_at ℓ (fun k ↦ linU t1 (edgeSlot ℓ k))
    have h2 := hlk_at 0 (fun k ↦ linU t1 (edgeSlot 0 k))
    rw [(hV1_om ℓ).1, (hV1_om ℓ).2, mul_zero, mul_one, zero_add] at h1
    rw [(hV1_om 0).1, (hV1_om 0).2, mul_zero, mul_one, zero_add] at h2
    rw [← h1, ← h2, hlinU_om, hlinU_om]
  exact ⟨linU tw, linU t0, linU t1, α0, β0, hα0, hβ0,
    hlinU_ne tw ⟨l, by rw [htw_eq.2.2]; exact one_ne_zero⟩,
    hw_om, hV0_om, hV1_om, hlinU_up tw, hlinU_up t0, hlinU_up t1⟩

/-! ## 4. Case 2A (support `{4, 6}`: `v 0 ≠ 0, v 1 = 0, v 2 ≠ 0`) ⇒ `False` -/

theorem false_of_support_46 {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P)
    {r₁ r₂ k₁ k₂ : Fin 3} {v : Fin 3 → RatF (Fin 8) K}
    (hmin : d.omega0 r₁ k₁ * d.omega0 r₂ k₂ - d.omega0 r₁ k₂ * d.omega0 r₂ k₁ ≠ 0)
    (hmv : ∀ r : Fin 3, (d.omega0 *ᵥ v) r = 0)
    (hv0 : v 0 ≠ 0) (hv1 : v 1 = 0) (hv2 : v 2 ≠ 0)
    {w : Fin 6 → RatF (Fin 8) K}
    (hw_ne : ∃ m : Fin 6, w m ≠ 0)
    (hw_om : ∀ ℓ : Fin 4, ∀ r : Fin 3, (omega0At d ℓ *ᵥ (fun k ↦ w (edgeSlot ℓ k))) r = 0) :
    False := by
  -- Helper: on face `ℓ`, `v_ℓ i * w (edgeSlot ℓ j) = v_ℓ j * w (edgeSlot ℓ i)`!
  have hprop : ∀ (ℓ : Fin 4) (i j : Fin 3),
      ratPerm2 (loPerm2 ℓ) (v i) * w (edgeSlot ℓ j) =
      ratPerm2 (loPerm2 ℓ) (v j) * w (edgeSlot ℓ i) := by
    intro ℓ i j
    set σ := ratPerm2 (K := K) (loPerm2 ℓ)
    have hM_eq : ∀ r k, omega0At d ℓ r k = σ (d.omega0 r k) := fun r k ↦ by
      rw [omega0At_eq_map_loPerm2 d ℓ]; rfl
    have hmin_l : σ (d.omega0 r₁ k₁) * σ (d.omega0 r₂ k₂) - σ (d.omega0 r₁ k₂) * σ (d.omega0 r₂ k₁) ≠ 0 := by
      rw [← map_mul, ← map_mul, ← map_sub]; exact (map_ne_zero σ).mpr hmin
    have hk12 : k₁ ≠ k₂ := fun h ↦ hmin (by subst h; ring)
    set k₃ := thirdFin3 k₁ k₂
    obtain ⟨hk31, hk32, hk_all⟩ := thirdFin3_spec hk12
    have hsum3 : ∀ (f : Fin 3 → RatF (Fin 8) K), ∑ k : Fin 3, f k = f k₁ + f k₂ + f k₃ := fun f ↦ by
      fin_cases k₁ <;> fin_cases k₂ <;> simp_all [k₃, thirdFin3, Fin.sum_univ_three] <;> ring
    have hmv_l : ∀ r : Fin 3, σ (d.omega0 r k₁) * σ (v k₁) + σ (d.omega0 r k₂) * σ (v k₂) +
        σ (d.omega0 r k₃) * σ (v k₃) = 0 := fun r ↦ by
      have h0 := congrArg σ (hmv r)
      simp only [mulVec, dotProduct, hsum3, map_add, map_mul, map_zero] at h0; exact h0
    have hz_l : ∀ r : Fin 3, σ (d.omega0 r k₁) * w (edgeSlot ℓ k₁) + σ (d.omega0 r k₂) * w (edgeSlot ℓ k₂) +
        σ (d.omega0 r k₃) * w (edgeSlot ℓ k₃) = 0 := fun r ↦ by
      have h0 := hw_om ℓ r
      simp only [mulVec, dotProduct, hsum3, hM_eq] at h0; exact h0
    have hrel_k : ∀ k : Fin 3, σ (v k₃) * w (edgeSlot ℓ k) = σ (v k) * w (edgeSlot ℓ k₃) := by
      intro k
      have heq1 : σ (d.omega0 r₁ k₁) * (σ (v k₃) * w (edgeSlot ℓ k₁) - σ (v k₁) * w (edgeSlot ℓ k₃)) +
          σ (d.omega0 r₁ k₂) * (σ (v k₃) * w (edgeSlot ℓ k₂) - σ (v k₂) * w (edgeSlot ℓ k₃)) = 0 := by
        linear_combination σ (v k₃) * hz_l r₁ - w (edgeSlot ℓ k₃) * hmv_l r₁
      have heq2 : σ (d.omega0 r₂ k₁) * (σ (v k₃) * w (edgeSlot ℓ k₁) - σ (v k₁) * w (edgeSlot ℓ k₃)) +
          σ (d.omega0 r₂ k₂) * (σ (v k₃) * w (edgeSlot ℓ k₂) - σ (v k₂) * w (edgeSlot ℓ k₃)) = 0 := by
        linear_combination σ (v k₃) * hz_l r₂ - w (edgeSlot ℓ k₃) * hmv_l r₂
      rcases hk_all k with hk | hk | hk
      · rw [hk]
        exact sub_eq_zero.mp ((mul_eq_zero.mp (show (σ (d.omega0 r₁ k₁) * σ (d.omega0 r₂ k₂) -
            σ (d.omega0 r₁ k₂) * σ (d.omega0 r₂ k₁)) * _ = 0 by
          linear_combination σ (d.omega0 r₂ k₂) * heq1 - σ (d.omega0 r₁ k₂) * heq2)).resolve_left hmin_l)
      · rw [hk]
        exact sub_eq_zero.mp ((mul_eq_zero.mp (show (σ (d.omega0 r₁ k₁) * σ (d.omega0 r₂ k₂) -
            σ (d.omega0 r₁ k₂) * σ (d.omega0 r₂ k₁)) * _ = 0 by
          linear_combination -σ (d.omega0 r₂ k₁) * heq1 + σ (d.omega0 r₁ k₁) * heq2)).resolve_left hmin_l)
      · rw [hk]
    have hv3_ne : σ (v k₃) ≠ 0 := by
      intro h0
      have hv30 : v k₃ = 0 := σ.injective (h0.trans (map_zero σ).symm)
      have he1 : d.omega0 r₁ k₁ * v k₁ + d.omega0 r₁ k₂ * v k₂ = 0 := by
        have := hmv r₁; simp only [mulVec, dotProduct, hsum3, hv30, mul_zero, add_zero] at this; exact this
      have he2 : d.omega0 r₂ k₁ * v k₁ + d.omega0 r₂ k₂ * v k₂ = 0 := by
        have := hmv r₂; simp only [mulVec, dotProduct, hsum3, hv30, mul_zero, add_zero] at this; exact this
      have hv10 : v k₁ = 0 := (mul_eq_zero.mp (show (d.omega0 r₁ k₁ * d.omega0 r₂ k₂ - d.omega0 r₁ k₂ * d.omega0 r₂ k₁) * v k₁ = 0 by
        linear_combination d.omega0 r₂ k₂ * he1 - d.omega0 r₁ k₂ * he2)).resolve_left hmin
      have hv20 : v k₂ = 0 := (mul_eq_zero.mp (show (d.omega0 r₁ k₁ * d.omega0 r₂ k₂ - d.omega0 r₁ k₂ * d.omega0 r₂ k₁) * v k₂ = 0 by
        linear_combination -d.omega0 r₂ k₁ * he1 + d.omega0 r₁ k₁ * he2)).resolve_left hmin
      have hall0 : ∀ k, v k = 0 := fun k ↦ by rcases hk_all k with rfl | rfl | rfl <;> assumption
      exact hv0 (hall0 0)
    apply mul_left_cancel₀ hv3_ne
    calc σ (v k₃) * (σ (v i) * w (edgeSlot ℓ j)) = σ (v i) * (σ (v k₃) * w (edgeSlot ℓ j)) := by ring
      _ = σ (v i) * (σ (v j) * w (edgeSlot ℓ k₃)) := by rw [hrel_k j]
      _ = σ (v j) * (σ (v i) * w (edgeSlot ℓ k₃)) := by ring
      _ = σ (v j) * (σ (v k₃) * w (edgeSlot ℓ i)) := by rw [← hrel_k i]
      _ = σ (v k₃) * (σ (v j) * w (edgeSlot ℓ i)) := by ring
  -- Since `v 1 = 0` and `v 0 ≠ 0`, `w (edgeSlot ℓ 1) = 0` for all `ℓ` ⇒ `w 1 = w 2 = w 4 = 0`!
  have hmid : ∀ ℓ : Fin 4, w (edgeSlot ℓ 1) = 0 := fun ℓ ↦ by
    have h := hprop ℓ 0 1
    rw [hv1, map_zero, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left ((map_ne_zero (ratPerm2 (K := K) (loPerm2 ℓ))).mpr hv0)
  have hw1 : w 1 = 0 := hmid 0
  have hw2 : w 2 = 0 := hmid 1
  have hw4 : w 4 = 0 := hmid 3
  -- From `ℓ = 2` (`edgeSlot 2 = ![1, 2, 5]`): `w 1 = 0` ⇒ `w 5 = 0`!
  have hw5 : w 5 = 0 := by
    have h := hprop 2 0 2
    change ratPerm2 (loPerm2 2) (v 0) * w 5 = ratPerm2 (loPerm2 2) (v 2) * w 1 at h
    rw [hw1, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left ((map_ne_zero (ratPerm2 (K := K) (loPerm2 2))).mpr hv0)
  -- From `ℓ = 3` (`edgeSlot 3 = ![3, 4, 5]`): `w 5 = 0` ⇒ `w 3 = 0`!
  have hw3 : w 3 = 0 := by
    have h := hprop 3 2 0
    change ratPerm2 (loPerm2 3) (v 2) * w 3 = ratPerm2 (loPerm2 3) (v 0) * w 5 at h
    rw [hw5, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left ((map_ne_zero (ratPerm2 (K := K) (loPerm2 3))).mpr hv2)
  -- From `ℓ = 0` (`edgeSlot 0 = ![0, 1, 3]`): `w 3 = 0` ⇒ `w 0 = 0`!
  have hw0 : w 0 = 0 := by
    have h := hprop 0 2 0
    change ratPerm2 (loPerm2 0) (v 2) * w 0 = ratPerm2 (loPerm2 0) (v 0) * w 3 at h
    rw [hw3, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left ((map_ne_zero (ratPerm2 (K := K) (loPerm2 0))).mpr hv2)
  obtain ⟨m, hm⟩ := hw_ne
  fin_cases m <;> exact hm ‹_›


end ParityRank2Case2Proof

end

end IntegrableSystems.CubeType.O2Direct
