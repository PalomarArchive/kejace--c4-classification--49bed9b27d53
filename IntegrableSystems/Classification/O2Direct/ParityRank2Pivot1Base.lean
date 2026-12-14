module

public import IntegrableSystems.Classification.O2Direct.ParityRank2Pivot
public import IntegrableSystems.Classification.O2Direct.ParityRank2Mob
public import IntegrableSystems.Classification.O2Direct.ParityRank2Lower3

/-!
# O2-PAR2 Case 1 Base (`s₀ = 1` ⇒ Separated Rational Pencils)

Direct, purely algebraic proof of Steps 1–3 of Case 1 (`IsPivotRank1 d` with `IsLowerRank4 d` and
`IsLowerRank4 d.revData`):

1. **Rank-1 factorization & Subcase A elimination (`alpha_const_of_isPivotRank1`)**:
   Under `IsPivotRank1 d`, `d.omega0 r k = α r * β k` with `∀ k, β k ≠ 0` and `α r₀ = 1`.
   From `exists_pivot_space_of_lowerRank4`, the 3-dimensional pivot space `span U` forces either
   - Subcase A (`∀ a, ∑ k, β_ℓ k * U a (edgeSlot ℓ k) = 0`): impossible via a 10-line purely
     algebraic linear dependence among the 4 upper rows of `evenJac d`, contradicting
     `upperRows_evenJac_indep_of_rev d hr4_rev`; or
   - Subcase B (`∃ a, c a 0 ≠ 0`): forces `α_ℓ r = α_0 r` for all `ℓ : Fin 4`, hence
     `∀ r j, pderivFrac j (α r) = 0`, so `α r = algebraMap K _ (c r)` are **constants**!

2. **Slot-0 separation (`exists_sep_form_of_isPivotRank1`)**:
   Factoring the constant quadratic `q(X₀) = c 0 + c 1 X₀ + c 2 X₀²` over `[IsAlgClosed K]`
   produces an invertible `GL₂` basis change `g_e` (`gdet g_e ≠ 0`) such that `(d.gl2Change g_e).Phi`
   has either:
   - **Additive separated form**: `mobRat8 h₀ (toRat (X 0)) + toRat P_e / toRat Q_e`, or
   - **Multiplicative separated form**: `mobRat8 h₀ (toRat (X 0)) * (toRat P_e / toRat Q_e)`,
   where `gdet h₀ ≠ 0`, `P_e, Q_e` are coprime multi-affine polynomials with variables in `{4, 5, 6}`,
   `Q_e ≠ 0` (and `P_e ≠ 0` in the multiplicative case).

Zero dependency on `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`, `CubeTypeO2Residual*`, or
`CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial Matrix
open ParityPencil ParityPencilData CornerReversal O2ListLevelTwist

noncomputable section

variable {K : Type*} [Field K]

/-! ## 1. Helper lemmas for `rename (evenCubeMap ⟨ℓ.val, _⟩)` and `mobRat8` -/

theorem exists_eq_algebraMap_of_pderivFrac_eq_zero [CharZero K] {n : ℕ} {f : RatF (Fin n) K}
    (hf : ∀ j : Fin n, pderivFrac j f = 0) :
    ∃ c : K, f = algebraMap K (RatF (Fin n) K) c := by
  obtain ⟨p, q, hq0, -, hpv, hqv, rfl⟩ :=
    exists_vars_subset_of_pderivFrac_eq_zero (S := ∅) (fun u _ ↦ hf u)
  have heq_C : ∀ Q : MvPolynomial (Fin n) K, Q.vars ⊆ ∅ → Q = C (MvPolynomial.eval 0 Q) := fun Q hQ ↦ by
    have htd : Q.totalDegree = 0 := by
      rw [totalDegree_eq_zero_iff]
      intro m hm v; by_contra hmv
      exact notMem_empty v (hQ ((mem_vars_iff_mem_support v).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmv⟩))
    rw [totalDegree_eq_zero_iff_eq_C.mp htd, eval_C]
  have hpC := heq_C p hpv
  have hqC := heq_C q hqv
  have hqev : MvPolynomial.eval 0 q ≠ 0 := fun h0 ↦ hq0 (by rw [hqC, h0, map_zero])
  refine ⟨MvPolynomial.eval 0 p / MvPolynomial.eval 0 q, ?_⟩
  have htoC : ∀ x : K, toRat (C x : MvPolynomial (Fin n) K) = algebraMap K (RatF (Fin n) K) x := fun _ ↦ rfl
  conv_lhs => rw [hpC, hqC, htoC, htoC]
  rw [map_div₀]

theorem mobRat8_gmul {g₁ g₂ : K × K × K × K} {t : RatF (Fin 8) K}
    (h2 : algebraMap K (RatF (Fin 8) K) g₂.2.2.1 * t + algebraMap K (RatF (Fin 8) K) g₂.2.2.2 ≠ 0) :
    mobRat8 g₁ (mobRat8 g₂ t) = mobRat8 (gmul g₁ g₂) t := by
  simp only [mobRat8, gmul, map_add, map_mul]
  have hnum : algebraMap K (RatF (Fin 8) K) g₁.1 *
        ((algebraMap K (RatF (Fin 8) K) g₂.1 * t + algebraMap K (RatF (Fin 8) K) g₂.2.1) /
          (algebraMap K (RatF (Fin 8) K) g₂.2.2.1 * t + algebraMap K (RatF (Fin 8) K) g₂.2.2.2)) +
        algebraMap K (RatF (Fin 8) K) g₁.2.1 =
      ((algebraMap K (RatF (Fin 8) K) g₁.1 * algebraMap K (RatF (Fin 8) K) g₂.1 +
          algebraMap K (RatF (Fin 8) K) g₁.2.1 * algebraMap K (RatF (Fin 8) K) g₂.2.2.1) * t +
        (algebraMap K (RatF (Fin 8) K) g₁.1 * algebraMap K (RatF (Fin 8) K) g₂.2.1 +
          algebraMap K (RatF (Fin 8) K) g₁.2.1 * algebraMap K (RatF (Fin 8) K) g₂.2.2.2)) /
        (algebraMap K (RatF (Fin 8) K) g₂.2.2.1 * t + algebraMap K (RatF (Fin 8) K) g₂.2.2.2) := by
    rw [eq_div_iff h2, add_mul, mul_assoc, div_mul_cancel₀ _ h2]; ring
  have hden : algebraMap K (RatF (Fin 8) K) g₁.2.2.1 *
        ((algebraMap K (RatF (Fin 8) K) g₂.1 * t + algebraMap K (RatF (Fin 8) K) g₂.2.1) /
          (algebraMap K (RatF (Fin 8) K) g₂.2.2.1 * t + algebraMap K (RatF (Fin 8) K) g₂.2.2.2)) +
        algebraMap K (RatF (Fin 8) K) g₁.2.2.2 =
      ((algebraMap K (RatF (Fin 8) K) g₁.2.2.1 * algebraMap K (RatF (Fin 8) K) g₂.1 +
          algebraMap K (RatF (Fin 8) K) g₁.2.2.2 * algebraMap K (RatF (Fin 8) K) g₂.2.2.1) * t +
        (algebraMap K (RatF (Fin 8) K) g₁.2.2.1 * algebraMap K (RatF (Fin 8) K) g₂.2.1 +
          algebraMap K (RatF (Fin 8) K) g₁.2.2.2 * algebraMap K (RatF (Fin 8) K) g₂.2.2.2)) /
        (algebraMap K (RatF (Fin 8) K) g₂.2.2.1 * t + algebraMap K (RatF (Fin 8) K) g₂.2.2.2) := by
    rw [eq_div_iff h2, add_mul, mul_assoc, div_mul_cancel₀ _ h2]; ring
  rw [hnum, hden, div_div_div_cancel_right₀ h2]

theorem mobRat8_gadj_cancel {g : K × K × K × K} (hg : gdet g ≠ 0) {t : RatF (Fin 8) K}
    (hden : algebraMap K (RatF (Fin 8) K) g.2.2.1 * t + algebraMap K (RatF (Fin 8) K) g.2.2.2 ≠ 0) :
    mobRat8 (gadj g) (mobRat8 g t) = t := by
  rw [mobRat8_gmul hden]
  have hga : gmul (gadj g) g = (gdet g, 0, 0, gdet g) := by
    rcases g with ⟨a, b, c, d⟩
    simp only [gmul, gadj, gdet, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  rw [hga]
  have hgd : algebraMap K (RatF (Fin 8) K) (gdet g) ≠ 0 := (map_ne_zero _).mpr hg
  simp only [mobRat8, map_zero, zero_mul, add_zero, zero_add]
  exact mul_div_cancel_left₀ t hgd

theorem gl2Change_Phi {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P)
    (hirr : Irreducible P) (hvars : P.vars = Finset.univ)
    {g : K × K × K × K} :
    (d.gl2Change g).Phi = mobRat8 g d.Phi := by
  have hB : toRat d.B ≠ 0 := toRat_ne_zero_iff.mpr (d.B_ne_zero hirr hvars)
  have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
  simp only [ParityPencilData.Phi, ParityPencilData.gl2Change, mobRat8, toRat_add, toRat_mul, htoC]
  field_simp [hB]

theorem gl2Change_Psi {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P)
    (hirr : Irreducible P) (hvars : P.vars = Finset.univ)
    {g : K × K × K × K} :
    (d.gl2Change g).Psi = mobRat8 g d.Psi := by
  have hC : toRat d.C_p ≠ 0 := toRat_ne_zero_iff.mpr (d.C_ne_zero hirr hvars)
  have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
  simp only [ParityPencilData.Psi, ParityPencilData.gl2Change, mobRat8, toRat_add, toRat_mul, htoC]
  field_simp [hC]; ring

private theorem evenCubeMap_lo_inj :
    ∀ (ℓ : Fin 4) (a b : Fin 8), a ∈ evenSlots → b ∈ evenSlots →
      evenCubeMap ⟨ℓ.val, by omega⟩ a = evenCubeMap ⟨ℓ.val, by omega⟩ b → a = b := by decide

private theorem evenCubeMap_up_inj :
    ∀ (u : Fin 4) (a b : Fin 8), a ∈ oddSlots → b ∈ oddSlots →
      evenCubeMap ⟨4 + u.val, by omega⟩ a = evenCubeMap ⟨4 + u.val, by omega⟩ b → a = b := by decide

private theorem evenCubeMap_up_off :
    (∀ s ∈ ({1, 2, 3, 7} : Finset (Fin 8)), evenCubeMap 4 s ≠ 0) ∧
    (∀ s ∈ ({1, 2, 3, 7} : Finset (Fin 8)), evenCubeMap 5 s ≠ 0) ∧
    (∀ s ∈ ({1, 2, 3, 7} : Finset (Fin 8)), evenCubeMap 6 s ≠ 0) ∧
    (∀ s ∈ ({1, 2, 3, 7} : Finset (Fin 8)), evenCubeMap 7 s ≠ 0) ∧
    (∀ s ∈ ({1, 2, 3, 7} : Finset (Fin 8)), evenCubeMap 6 s ≠ 1) ∧
    (∀ s ∈ ({1, 2, 3, 7} : Finset (Fin 8)), evenCubeMap 7 s ≠ 1) ∧
    (∀ s ∈ ({1, 2, 3, 7} : Finset (Fin 8)), evenCubeMap 5 s ≠ 2) ∧
    (∀ s ∈ ({1, 2, 3, 7} : Finset (Fin 8)), evenCubeMap 7 s ≠ 2) ∧
    (∀ s ∈ ({1, 2, 3, 7} : Finset (Fin 8)), evenCubeMap 5 s ≠ 3) ∧
    (∀ s ∈ ({1, 2, 3, 7} : Finset (Fin 8)), evenCubeMap 6 s ≠ 3) ∧
    (∀ s ∈ ({1, 2, 3, 7} : Finset (Fin 8)), evenCubeMap 4 s ≠ 4) ∧
    (∀ s ∈ ({1, 2, 3, 7} : Finset (Fin 8)), evenCubeMap 7 s ≠ 4) ∧
    (∀ s ∈ ({1, 2, 3, 7} : Finset (Fin 8)), evenCubeMap 4 s ≠ 5) ∧
    (∀ s ∈ ({1, 2, 3, 7} : Finset (Fin 8)), evenCubeMap 6 s ≠ 5) ∧
    (∀ s ∈ ({1, 2, 3, 7} : Finset (Fin 8)), evenCubeMap 4 s ≠ 6) ∧
    (∀ s ∈ ({1, 2, 3, 7} : Finset (Fin 8)), evenCubeMap 5 s ≠ 6) := by
  have h : ∀ (c j : Fin 8), evenCubeMap c 1 ≠ j → evenCubeMap c 2 ≠ j →
      evenCubeMap c 3 ≠ j → evenCubeMap c 7 ≠ j →
      ∀ s ∈ ({1, 2, 3, 7} : Finset (Fin 8)), evenCubeMap c s ≠ j := fun c j h1 h2 h3 h7 s hs ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> assumption
  exact ⟨h 4 0 (by decide) (by decide) (by decide) (by decide),
    h 5 0 (by decide) (by decide) (by decide) (by decide),
    h 6 0 (by decide) (by decide) (by decide) (by decide),
    h 7 0 (by decide) (by decide) (by decide) (by decide),
    h 6 1 (by decide) (by decide) (by decide) (by decide),
    h 7 1 (by decide) (by decide) (by decide) (by decide),
    h 5 2 (by decide) (by decide) (by decide) (by decide),
    h 7 2 (by decide) (by decide) (by decide) (by decide),
    h 5 3 (by decide) (by decide) (by decide) (by decide),
    h 6 3 (by decide) (by decide) (by decide) (by decide),
    h 4 4 (by decide) (by decide) (by decide) (by decide),
    h 7 4 (by decide) (by decide) (by decide) (by decide),
    h 4 5 (by decide) (by decide) (by decide) (by decide),
    h 6 5 (by decide) (by decide) (by decide) (by decide),
    h 4 6 (by decide) (by decide) (by decide) (by decide),
    h 5 6 (by decide) (by decide) (by decide) (by decide)⟩

private theorem rename_evenCubeMap_lo_ne_zero (ℓ : Fin 4) {Q : MvPolynomial (Fin 8) K}
    (hQv : Q.vars ⊆ evenSlots) (hQ : Q ≠ 0) :
    rename (evenCubeMap ⟨ℓ.val, by omega⟩) Q ≠ 0 := by
  intro h0; apply hQ
  let f := evenCubeMap ⟨ℓ.val, by omega⟩
  let g : Fin 8 → Fin 8 := fun y ↦
    if y = f 0 then 0 else if y = f 4 then 4 else if y = f 5 then 5 else if y = f 6 then 6 else 0
  have hgf : ∀ s ∈ evenSlots, g (f s) = s := fun s hs ↦ by
    have hinj := evenCubeMap_lo_inj ℓ
    have hso : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
      have : s ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hs; simp at this; tauto
    rcases hso with rfl | rfl | rfl | rfl
    · simp [g]
    · simp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 4 0 (by decide) (by decide) h) (by decide)), ite_true]
    · simp only [g]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 5 0 (by decide) (by decide) h) (by decide)),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 5 4 (by decide) (by decide) h) (by decide)), ite_true]
    · simp only [g]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 6 0 (by decide) (by decide) h) (by decide)),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 6 4 (by decide) (by decide) h) (by decide)),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 6 5 (by decide) (by decide) h) (by decide)), ite_true]
  have hcomp := congrArg (rename g) h0
  rw [map_zero, rename_rename] at hcomp
  have hid : rename (g ∘ f) Q = Q := by
    conv_rhs => rw [← aeval_X_left_apply Q]
    rw [rename_eq_aeval]
    exact aeval_congr_vars fun s hs ↦ by simp only [Function.comp_apply, hgf s (hQv hs)]
  rwa [hid] at hcomp

private theorem wronskCoeff_vars_sub3 {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (r k : Fin 3) :
    (d.wronskCoeff r k).vars ⊆ {4, 5, 6} := by
  have hsub : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ evenSlots → (0 : Fin 8) ∉ Q.vars →
      Q.vars ⊆ {4, 5, 6} := fun Q hQ h0 v hv ↦ by
    have hve := hQ hv; have hv0 : v ≠ 0 := fun h ↦ h0 (h ▸ hv)
    fin_cases v <;> simp_all [evenSlots]
  have ha1 : d.a1.vars ⊆ {4, 5, 6} :=
    hsub _ ((vars_pderiv_subset 0 d.A).trans d.hA_vars) (notMem_vars_pderiv_of_deg_le_one (d.hA_MA 0))
  have ha0 : d.a0.vars ⊆ {4, 5, 6} :=
    hsub _ ((vars_evalVarZero_subset 0 d.A).trans d.hA_vars) (notMem_vars_evalVarZero 0 d.A)
  have hb1 : d.b1.vars ⊆ {4, 5, 6} :=
    hsub _ ((vars_pderiv_subset 0 d.B).trans d.hB_vars) (notMem_vars_pderiv_of_deg_le_one (d.hB_MA 0))
  have hb0 : d.b0.vars ⊆ {4, 5, 6} :=
    hsub _ ((vars_evalVarZero_subset 0 d.B).trans d.hB_vars) (notMem_vars_evalVarZero 0 d.B)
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

private theorem omega0_col_ne_zero {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hvars : P.vars = Finset.univ) (k : Fin 3) :
    ∃ r : Fin 3, d.omega0 r k ≠ 0 := by
  by_contra hall; push Not at hall
  have hD0 : toRat d.delta0 ≠ 0 := toRat_ne_zero_iff.mpr (d.delta0_ne_zero hirr hvars)
  have hw0 : ∀ r : Fin 3, d.wronskCoeff r k = 0 := fun r ↦ by
    have hr := hall r
    simp only [ParityPencilData.omega0, div_eq_zero_iff, neg_eq_zero] at hr
    exact toRat_injective (by rw [toRat_zero]; exact hr.resolve_right hD0)
  have hW := d.wronskian_even_quad k
  rw [hw0 0, hw0 1, hw0 2] at hW
  simp only [zero_mul, add_zero] at hW
  exact d.wronskian_even_ne_zero hirr hvars (by fin_cases k <;> decide) hW

/-! ## 2. Step 1 & 2: `alpha_const_of_isPivotRank1` -/

set_option maxHeartbeats 800000 in
/-- **Steps 1 & 2 of Case 1 (`alpha_const_of_isPivotRank1`)**:
Under `IsPivotRank1 d`, `IsLowerRank4 d`, and `IsLowerRank4 d.revData`, there exists a constant
nonzero triple `c : Fin 3 → K` (with `c r₀ = 1`) such that EVERY column of `d.wronskCoeff` is a
constant multiple of row `r₀`:
`∀ r k : Fin 3, d.wronskCoeff r k = C (c r) * d.wronskCoeff r₀ k`! -/
theorem alpha_const_of_isPivotRank1 [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (hr4 : d.IsLowerRank4) (hr4_rev : d.revData.IsLowerRank4)
    (hp1 : d.IsPivotRank1) :
    ∃ (r₀ : Fin 3) (c : Fin 3 → K), c r₀ = 1 ∧
      (∀ k : Fin 3, d.wronskCoeff r₀ k ≠ 0) ∧
      (∀ r k : Fin 3, d.wronskCoeff r k = C (c r) * d.wronskCoeff r₀ k) := by
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨r₀, hr₀⟩ := omega0_col_ne_zero d hirr hvars 0
  have hD0_ne : d.delta0 ≠ 0 := d.delta0_ne_zero hirr hvars
  have hD0 : toRat d.delta0 ≠ 0 := toRat_ne_zero_iff.mpr hD0_ne
  have hwr₀_ne : d.wronskCoeff r₀ 0 ≠ 0 := fun h0 ↦ hr₀ (by simp [ParityPencilData.omega0, h0])
  -- Polynomial rank-1 identity: `wronskCoeff r k * wronskCoeff r₀ 0 = wronskCoeff r 0 * wronskCoeff r₀ k`!
  have hpol_rk1 : ∀ r k : Fin 3,
      d.wronskCoeff r k * d.wronskCoeff r₀ 0 = d.wronskCoeff r 0 * d.wronskCoeff r₀ k := fun r k ↦ by
    have h := hp1 r₀ r 0 k
    simp only [ParityPencilData.omega0] at h
    field_simp [hD0] at h
    apply toRat_injective
    simp only [toRat_mul]
    linear_combination h
  have hwr₀_k_ne : ∀ k : Fin 3, d.wronskCoeff r₀ k ≠ 0 := fun k h0 ↦ by
    obtain ⟨r, hr⟩ := omega0_col_ne_zero d hirr hvars k
    have h1 := hpol_rk1 r k
    rw [h0, mul_zero] at h1
    have hwk0 : d.wronskCoeff r k = 0 := (mul_eq_zero.mp h1).resolve_right hwr₀_ne
    exact hr (by simp [ParityPencilData.omega0, hwk0])
  -- Define `αAt ℓ r` and `βAt ℓ k` on each lower face `ℓ : Fin 4`:
  let αAt : Fin 4 → Fin 3 → RatF (Fin 8) K := fun ℓ r ↦ omega0At d ℓ r 0 / omega0At d ℓ r₀ 0
  let βAt : Fin 4 → Fin 3 → RatF (Fin 8) K := fun ℓ k ↦ omega0At d ℓ r₀ k
  have hD0_at : ∀ ℓ : Fin 4, toRat (rename (evenCubeMap ⟨ℓ.val, by omega⟩) d.delta0) ≠ 0 := fun ℓ ↦
    toRat_ne_zero_iff.mpr (rename_evenCubeMap_lo_ne_zero ℓ (d.delta0_vars_subset.trans (by decide)) hD0_ne)
  have hβAt_ne : ∀ ℓ k, βAt ℓ k ≠ 0 := fun ℓ k ↦ by
    simp only [βAt, omega0At]
    exact div_ne_zero (neg_ne_zero.mpr (toRat_ne_zero_iff.mpr
      (rename_evenCubeMap_lo_ne_zero ℓ ((wronskCoeff_vars_sub3 d r₀ k).trans (by decide)) (hwr₀_k_ne k))))
      (hD0_at ℓ)
  have hαAt_r₀ : ∀ ℓ : Fin 4, αAt ℓ r₀ = 1 := fun ℓ ↦ div_self (hβAt_ne ℓ 0)
  have hom_fac : ∀ ℓ r k, omega0At d ℓ r k = αAt ℓ r * βAt ℓ k := fun ℓ r k ↦ by
    have hren := congrArg (fun Q ↦ toRat (rename (evenCubeMap ⟨ℓ.val, by omega⟩) Q)) (hpol_rk1 r k)
    simp only [map_mul] at hren
    simp only [αAt, βAt, omega0At]
    have hne0 : toRat (rename (evenCubeMap ⟨ℓ.val, by omega⟩) (d.wronskCoeff r₀ 0)) ≠ 0 :=
      toRat_ne_zero_iff.mpr (rename_evenCubeMap_lo_ne_zero ℓ
        ((wronskCoeff_vars_sub3 d r₀ 0).trans (by decide)) hwr₀_ne)
    field_simp [hD0_at ℓ, hne0]
    linear_combination -hren
  -- Obtain the 3-dimensional pivot space `U` from `exists_pivot_space_of_lowerRank4`:
  obtain ⟨U, hU_li, -, -, hU_lo, hU_up⟩ :=
    exists_pivot_space_of_lowerRank4 d hirr hMA hvars hGA hr4 hr4_rev
  let cDot : Fin 3 → Fin 4 → RatF (Fin 8) K := fun a ℓ ↦ ∑ k : Fin 3, βAt ℓ k * U a (edgeSlot ℓ k)
  have hcDot_eq : ∀ a ℓ, cDot a ℓ = cDot a 0 := fun a ℓ ↦ by
    have h := hU_lo a ℓ r₀
    simp only [Matrix.mulVec, dotProduct, hom_fac, hαAt_r₀, one_mul] at h
    exact h
  have hα_mul_c : ∀ a ℓ r, (αAt ℓ r - αAt 0 r) * cDot a 0 = 0 := fun a ℓ r ↦ by
    have h := hU_lo a ℓ r
    simp only [Matrix.mulVec, dotProduct, hom_fac, mul_assoc, ← Finset.mul_sum] at h
    change αAt ℓ r * cDot a ℓ = αAt 0 r * cDot a 0 at h
    rw [hcDot_eq a ℓ] at h
    linear_combination h
  -- **Kill Subcase A (`∀ a, cDot a 0 = 0`)** via 10-line purely algebraic upper-row dependence!
  have hex_c : ∃ a : Fin 3, cDot a 0 ≠ 0 := by
    by_contra hall; push Not at hall
    have hc0 : ∀ a ℓ, cDot a ℓ = 0 := fun a ℓ ↦ by rw [hcDot_eq a ℓ, hall a]
    -- Build the `4 × 6` incidence matrix `M` with entries `βAt ℓ k` at `(ℓ, edgeSlot ℓ k)`:
    let M : Matrix (Fin 4) (Fin 6) (RatF (Fin 8) K) := fun ℓ m ↦
      ∑ k : Fin 3, if edgeSlot ℓ k = m then βAt ℓ k else 0
    have hM_mul : ∀ (v : Fin 6 → RatF (Fin 8) K) (ℓ : Fin 4),
        (M *ᵥ v) ℓ = ∑ k : Fin 3, βAt ℓ k * v (edgeSlot ℓ k) := fun v ℓ ↦ by
      simp only [Matrix.mulVec, dotProduct, M, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.sum_eq_single (edgeSlot ℓ k)]
        · simp
        · intro m _ hm; rw [ite_eq_right (Ne.symm hm), zero_mul]
        · intro h; exact absurd (mem_univ _) h
    have hU_mem : ∀ a : Fin 3, U a ∈ LinearMap.ker M.mulVecLin := fun a ↦ by
      rw [LinearMap.mem_ker]; ext ℓ; rw [Matrix.mulVecLin_apply, hM_mul]; exact hc0 a ℓ
    -- Rows `0, 1, 2` of `M` are linearly independent (cols `3, 4, 5` are diagonal with `βAt ℓ 2 ≠ 0`!),
    -- so `3 ≤ M.rank`, while `span U ⊆ ker M` has `finrank = 3`, forcing `M.rank = 3` and `span U = ker M`!
    have hM_ge3 : 3 ≤ M.rank := by
      let M3 : Matrix (Fin 3) (Fin 3) (RatF (Fin 8) K) := fun r c ↦ M ⟨r.val, by omega⟩ ⟨3 + c.val, by omega⟩
      have hM3_det : M3.det ≠ 0 := by
        have hval : ∀ r c : Fin 3, M3 r c = if r = c then βAt ⟨r.val, by omega⟩ 2 else 0 := fun r c ↦ by
          fin_cases r <;> fin_cases c <;> simp [M3, M, edgeSlot, Fin.sum_univ_three]
        rw [Matrix.det_fin_three]
        simp only [hval, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
          show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
          show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
          mul_zero, zero_mul, sub_zero, add_zero]
        exact mul_ne_zero (mul_ne_zero (hβAt_ne 0 2) (hβAt_ne 1 2)) (hβAt_ne 2 2)
      -- Rows `0, 1, 2` of `M` are linearly independent:
      let r3 : Fin 3 → (Fin 6 → RatF (Fin 8) K) := fun r m ↦ M ⟨r.val, by omega⟩ m
      have hr3_li : LinearIndependent (RatF (Fin 8) K) r3 := by
        rw [Fintype.linearIndependent_iff]
        intro lam hsum
        have hvec : M3.transpose *ᵥ lam = 0 := by
          ext c
          have hc := congrFun hsum ⟨3 + c.val, by omega⟩
          change ∑ x : Fin 3, M ⟨x.val, by omega⟩ ⟨3 + c.val, by omega⟩ * lam x = 0
          simpa [r3, Finset.sum_apply, smul_eq_mul, mul_comm] using hc
        have hdetT : M3.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
        have hlam0 := congrArg (M3.transpose⁻¹ *ᵥ ·) hvec
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetT),
          Matrix.one_mulVec, Matrix.mulVec_zero] at hlam0
        intro r; exact congrFun hlam0 r
      have hr3_le : Submodule.span (RatF (Fin 8) K) (Set.range r3) ≤ LinearMap.range M.transpose.mulVecLin := by
        rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
        refine ⟨Pi.single ⟨r.val, by omega⟩ 1, ?_⟩
        ext m; simp [r3]
      calc 3 = Fintype.card (Fin 3) := (Fintype.card_fin 3).symm
        _ = Module.finrank (RatF (Fin 8) K) (Submodule.span (RatF (Fin 8) K) (Set.range r3)) :=
            (finrank_span_eq_card hr3_li).symm
        _ ≤ M.transpose.rank := Submodule.finrank_mono hr3_le
        _ = M.rank := Matrix.rank_transpose M
    have hspan_le : Submodule.span (RatF (Fin 8) K) (Set.range U) ≤ LinearMap.ker M.mulVecLin := by
      rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩; exact hU_mem a
    have hker_ge3 : 3 ≤ Module.finrank (RatF (Fin 8) K) (LinearMap.ker M.mulVecLin) := by
      calc 3 = Fintype.card (Fin 3) := (Fintype.card_fin 3).symm
        _ = Module.finrank (RatF (Fin 8) K) (Submodule.span (RatF (Fin 8) K) (Set.range U)) :=
            (finrank_span_eq_card hU_li).symm
        _ ≤ Module.finrank (RatF (Fin 8) K) (LinearMap.ker M.mulVecLin) := Submodule.finrank_mono hspan_le
    have hrk_ker := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fin_fun] at hrk_ker
    change M.rank + Module.finrank (RatF (Fin 8) K) (LinearMap.ker M.mulVecLin) = 6 at hrk_ker
    have hM_rank3 : M.rank = 3 := by omega
    have hspan_eq_ker : Submodule.span (RatF (Fin 8) K) (Set.range U) = LinearMap.ker M.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [finrank_span_eq_card hU_li, Fintype.card_fin]; omega)
    -- Therefore `M.transpose` has a nontrivial kernel vector `lam : Fin 4 → RatF (Fin 8) K`!
    have hkerT_pos : 0 < Module.finrank (RatF (Fin 8) K) (LinearMap.ker M.transpose.mulVecLin) := by
      have h := LinearMap.finrank_range_add_finrank_ker M.transpose.mulVecLin
      rw [Module.finrank_fin_fun] at h
      change M.transpose.rank + Module.finrank (RatF (Fin 8) K) (LinearMap.ker M.transpose.mulVecLin) = 4 at h
      rw [Matrix.rank_transpose, hM_rank3] at h; omega
    have hkerT_ne_bot : LinearMap.ker M.transpose.mulVecLin ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hkerT_pos; exact lt_irrefl 0 hkerT_pos
    obtain ⟨lam, hlam_mem, hlam_ne⟩ : ∃ lam ∈ LinearMap.ker M.transpose.mulVecLin, lam ≠ 0 := by
      by_contra h; push Not at h
      exact hkerT_ne_bot ((Submodule.eq_bot_iff _).mpr h)
    have hlam_col : ∀ m : Fin 6, ∑ ℓ : Fin 4, lam ℓ * M ℓ m = 0 := fun m ↦ by
      have h := congrFun (LinearMap.mem_ker.mp hlam_mem) m
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct] using h
    -- Extract the 6 column equations of `M`:
    have hc_0 : lam 0 * βAt 0 0 + lam 1 * βAt 1 0 = 0 := by
      simpa [M, edgeSlot, Fin.sum_univ_four, Fin.sum_univ_three] using hlam_col 0
    have hc_1 : lam 0 * βAt 0 1 + lam 2 * βAt 2 0 = 0 := by
      simpa [M, edgeSlot, Fin.sum_univ_four, Fin.sum_univ_three] using hlam_col 1
    have hc_2 : lam 1 * βAt 1 1 + lam 2 * βAt 2 1 = 0 := by
      simpa [M, edgeSlot, Fin.sum_univ_four, Fin.sum_univ_three] using hlam_col 2
    have hc_3 : lam 0 * βAt 0 2 + lam 3 * βAt 3 0 = 0 := by
      simpa [M, edgeSlot, Fin.sum_univ_four, Fin.sum_univ_three] using hlam_col 3
    have hc_4 : lam 1 * βAt 1 2 + lam 3 * βAt 3 1 = 0 := by
      simpa [M, edgeSlot, Fin.sum_univ_four, Fin.sum_univ_three] using hlam_col 4
    have hc_5 : lam 2 * βAt 2 2 + lam 3 * βAt 3 2 = 0 := by
      simpa [M, edgeSlot, Fin.sum_univ_four, Fin.sum_univ_three] using hlam_col 5
    have hlam_all_ne : ∀ ℓ : Fin 4, lam ℓ ≠ 0 := by
      have hne_ex : ∃ ℓ : Fin 4, lam ℓ ≠ 0 := by
        by_contra h; push Not at h; exact hlam_ne (funext h)
      obtain ⟨ℓ, hℓ⟩ := hne_ex
      have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
      have h0 : lam 0 ≠ 0 := by
        rcases hfin4 ℓ with rfl | rfl | rfl | rfl
        · exact hℓ
        · intro h0; rw [h0, zero_mul, zero_add] at hc_0
          exact hℓ ((mul_eq_zero.mp hc_0).resolve_right (hβAt_ne 1 0))
        · intro h0; rw [h0, zero_mul, zero_add] at hc_1
          exact hℓ ((mul_eq_zero.mp hc_1).resolve_right (hβAt_ne 2 0))
        · intro h0; rw [h0, zero_mul, zero_add] at hc_3
          exact hℓ ((mul_eq_zero.mp hc_3).resolve_right (hβAt_ne 3 0))
      intro j
      rcases hfin4 j with rfl | rfl | rfl | rfl
      · exact h0
      · intro h1; rw [h1, zero_mul, add_zero] at hc_0
        exact h0 ((mul_eq_zero.mp hc_0).resolve_right (hβAt_ne 0 0))
      · intro h2; rw [h2, zero_mul, add_zero] at hc_1
        exact h0 ((mul_eq_zero.mp hc_1).resolve_right (hβAt_ne 0 1))
      · intro h3; rw [h3, zero_mul, add_zero] at hc_3
        exact h0 ((mul_eq_zero.mp hc_3).resolve_right (hβAt_ne 0 2))
    -- Construct the 3 explicit kernel vectors `v₁, v₂, v₃ ∈ ker M = span U`!
    let w : Fin 6 → RatF (Fin 8) K :=
      ![1 / (lam 0 * βAt 0 0), -1 / (lam 0 * βAt 0 1), 1 / (lam 1 * βAt 1 1),
        1 / (lam 0 * βAt 0 2), -1 / (lam 1 * βAt 1 2), 1 / (lam 2 * βAt 2 2)]
    have hw_ne : ∀ m : Fin 6, w m ≠ 0 := fun m ↦ by
      fin_cases m <;>
        exact div_ne_zero (by norm_num) (mul_ne_zero (hlam_all_ne _) (hβAt_ne _ _))
    let v1 : Fin 6 → RatF (Fin 8) K := ![w 0, w 1, w 2, 0, 0, 0]
    let v2 : Fin 6 → RatF (Fin 8) K := ![w 0, 0, 0, -w 3, -w 4, 0]
    let v3 : Fin 6 → RatF (Fin 8) K := ![0, w 1, 0, w 3, 0, -w 5]
    have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    have hv1_ker : v1 ∈ LinearMap.ker M.mulVecLin := by
      rw [LinearMap.mem_ker]; ext ℓ; rw [Matrix.mulVecLin_apply, hM_mul, Pi.zero_apply]
      rcases hfin4 ℓ with rfl | rfl | rfl | rfl
      · simp only [edgeSlot, v1, w, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
        field_simp [hlam_all_ne 0, hβAt_ne 0 0, hβAt_ne 0 1]; ring
      · simp only [edgeSlot, v1, w, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
        have h1 : βAt 1 0 * (1 / (lam 0 * βAt 0 0)) + βAt 1 1 * (1 / (lam 1 * βAt 1 1)) =
            (lam 0 * βAt 0 0 + lam 1 * βAt 1 0) / (lam 0 * βAt 0 0 * lam 1) := by
          field_simp [hlam_all_ne 0, hlam_all_ne 1, hβAt_ne 0 0, hβAt_ne 1 1]; ring
        rw [h1, hc_0, zero_div]
      · simp only [edgeSlot, v1, w, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
        have h1 : βAt 2 0 * (-1 / (lam 0 * βAt 0 1)) + βAt 2 1 * (1 / (lam 1 * βAt 1 1)) =
            (-βAt 2 0 * (lam 1 * βAt 1 1 + lam 2 * βAt 2 1) +
              βAt 2 1 * (lam 0 * βAt 0 1 + lam 2 * βAt 2 0)) /
            (lam 0 * βAt 0 1 * (lam 1 * βAt 1 1)) := by
          field_simp [hlam_all_ne 0, hlam_all_ne 1, hβAt_ne 0 1, hβAt_ne 1 1]; ring
        rw [h1, hc_2, hc_1]; ring
      · simp only [edgeSlot, v1, w, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
    have hv2_ker : v2 ∈ LinearMap.ker M.mulVecLin := by
      rw [LinearMap.mem_ker]; ext ℓ; rw [Matrix.mulVecLin_apply, hM_mul, Pi.zero_apply]
      rcases hfin4 ℓ with rfl | rfl | rfl | rfl
      · simp only [edgeSlot, v2, w, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
        field_simp [hlam_all_ne 0, hβAt_ne 0 0, hβAt_ne 0 2]; ring
      · simp only [edgeSlot, v2, w, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
        have h1 : βAt 1 0 * (1 / (lam 0 * βAt 0 0)) + βAt 1 2 * -(-1 / (lam 1 * βAt 1 2)) =
            (lam 0 * βAt 0 0 + lam 1 * βAt 1 0) / (lam 0 * βAt 0 0 * lam 1) := by
          field_simp [hlam_all_ne 0, hlam_all_ne 1, hβAt_ne 0 0, hβAt_ne 1 2]; ring
        rw [h1, hc_0, zero_div]
      · simp only [edgeSlot, v2, w, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
      · simp only [edgeSlot, v2, w, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
        have h1 : βAt 3 0 * -(1 / (lam 0 * βAt 0 2)) + βAt 3 1 * -(-1 / (lam 1 * βAt 1 2)) =
            (-βAt 3 0 * (lam 1 * βAt 1 2 + lam 3 * βAt 3 1) +
              βAt 3 1 * (lam 0 * βAt 0 2 + lam 3 * βAt 3 0)) /
            (lam 0 * βAt 0 2 * (lam 1 * βAt 1 2)) := by
          field_simp [hlam_all_ne 0, hlam_all_ne 1, hβAt_ne 0 2, hβAt_ne 1 2]; ring
        rw [h1, hc_4, hc_3]; ring
    have hv3_ker : v3 ∈ LinearMap.ker M.mulVecLin := by
      rw [LinearMap.mem_ker]; ext ℓ; rw [Matrix.mulVecLin_apply, hM_mul, Pi.zero_apply]
      rcases hfin4 ℓ with rfl | rfl | rfl | rfl
      · simp only [edgeSlot, v3, w, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_add]
        field_simp [hlam_all_ne 0, hβAt_ne 0 1, hβAt_ne 0 2]; ring
      · simp only [edgeSlot, v3, w, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
      · simp only [edgeSlot, v3, w, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
        have h1 : βAt 2 0 * (-1 / (lam 0 * βAt 0 1)) + βAt 2 2 * -(1 / (lam 2 * βAt 2 2)) =
            -(lam 0 * βAt 0 1 + lam 2 * βAt 2 0) / (lam 0 * βAt 0 1 * lam 2) := by
          field_simp [hlam_all_ne 0, hlam_all_ne 2, hβAt_ne 0 1, hβAt_ne 2 2]; ring
        rw [h1, hc_1]; ring
      · simp only [edgeSlot, v3, w, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
        have h1 : βAt 3 0 * (1 / (lam 0 * βAt 0 2)) + βAt 3 2 * -(1 / (lam 2 * βAt 2 2)) =
            (βAt 3 0 * (lam 2 * βAt 2 2 + lam 3 * βAt 3 2) -
              βAt 3 2 * (lam 0 * βAt 0 2 + lam 3 * βAt 3 0)) /
            (lam 0 * βAt 0 2 * (lam 2 * βAt 2 2)) := by
          field_simp [hlam_all_ne 0, hlam_all_ne 2, hβAt_ne 0 2, hβAt_ne 2 2]; ring
        rw [h1, hc_5, hc_3]; ring
    -- Any `v ∈ ker M = span U` satisfies the upper-cube equation!
    let rUp : Fin 4 → Fin 6 → RatF (Fin 8) K := fun u m ↦
      evenJac d ⟨4 + u.val, by omega⟩ ⟨1 + m.val, by omega⟩ / evenJac d ⟨4 + u.val, by omega⟩ 7
    have hup_ker : ∀ v ∈ LinearMap.ker M.mulVecLin, ∀ u : Fin 4,
        ∑ k : Fin 3, rUp u (starSlot u k) * v (starSlot u k) =
        ∑ k : Fin 3, rUp 0 (starSlot 0 k) * v (starSlot 0 k) := by
      intro v hv u
      rw [← hspan_eq_ker] at hv
      refine Submodule.span_induction (p := fun x _ ↦
          ∑ k : Fin 3, rUp u (starSlot u k) * x (starSlot u k) =
          ∑ k : Fin 3, rUp 0 (starSlot 0 k) * x (starSlot 0 k)) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨a, rfl⟩; exact hU_up a u
      · simp
      · intro x y _ _ hx hy
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy]
      · intro c x _ hx
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
        have h1 : ∀ (u' : Fin 4), ∑ k : Fin 3, rUp u' (starSlot u' k) * c * x (starSlot u' k) =
            c * ∑ k : Fin 3, rUp u' (starSlot u' k) * x (starSlot u' k) := fun u' ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [h1 u, h1 0, hx]
    -- Apply `hup_ker` to `v1, v2, v3`!
    let a0 := rUp 0 0 * w 0
    let a1 := rUp 0 1 * w 1
    let a2 := rUp 0 2 * w 2
    have h1_1 : rUp 1 0 * w 0 = a0 + a1 + a2 := by
      simpa [v1, starSlot, a0, a1, a2, Fin.sum_univ_three] using hup_ker v1 hv1_ker 1
    have h1_2 : rUp 2 1 * w 1 = a0 + a1 + a2 := by
      simpa [v1, starSlot, a0, a1, a2, Fin.sum_univ_three] using hup_ker v1 hv1_ker 2
    have h1_3 : rUp 3 2 * w 2 = a0 + a1 + a2 := by
      simpa [v1, starSlot, a0, a1, a2, Fin.sum_univ_three] using hup_ker v1 hv1_ker 3
    have h2_1 : rUp 1 0 * w 0 - rUp 1 3 * w 3 - rUp 1 4 * w 4 = a0 := by
      have h := hup_ker v2 hv2_ker 1
      simp only [v2, starSlot, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_zero, add_zero, mul_neg] at h
      linear_combination h
    have h2_2 : -(rUp 2 3 * w 3) = a0 := by
      have h := hup_ker v2 hv2_ker 2
      simp only [v2, starSlot, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_zero, add_zero, zero_add, mul_neg] at h
      linear_combination h
    have h2_3 : -(rUp 3 4 * w 4) = a0 := by
      have h := hup_ker v2 hv2_ker 3
      simp only [v2, starSlot, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_zero, add_zero, zero_add, mul_neg] at h
      linear_combination h
    have h3_1 : rUp 1 3 * w 3 = a1 := by
      have h := hup_ker v3 hv3_ker 1
      simp only [v3, starSlot, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_zero, add_zero, zero_add] at h
      linear_combination h
    have h3_2 : rUp 2 1 * w 1 + rUp 2 3 * w 3 - rUp 2 5 * w 5 = a1 := by
      have h := hup_ker v3 hv3_ker 2
      simp only [v3, starSlot, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_zero, add_zero, zero_add, mul_neg] at h
      linear_combination h
    have h3_3 : -(rUp 3 5 * w 5) = a1 := by
      have h := hup_ker v3 hv3_ker 3
      simp only [v3, starSlot, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_zero, add_zero, zero_add, mul_neg] at h
      linear_combination h
    -- Derived values: `rUp 1 4 * w 4 = a2` and `rUp 2 5 * w 5 = a2`!
    have h14 : rUp 1 4 * w 4 = a2 := by linear_combination h1_1 - h2_1 - h3_1
    have h25 : rUp 2 5 * w 5 = a2 := by linear_combination h1_2 - h2_2 - h3_2
    -- Nonvanishing of `evenJac d (4 + u) 7` and `evenJac d 4 1` (so `a0 ≠ 0`):
    have hup_inj := evenCubeMap_up_inj
    have hren_up_ne : ∀ (u : Fin 4) (Q : MvPolynomial (Fin 8) K), Q.vars ⊆ oddSlots → Q ≠ 0 →
        rename (evenCubeMap ⟨4 + u.val, by omega⟩) Q ≠ 0 := by
      intro u Q hQv hQ0 h0; apply hQ0
      let f := evenCubeMap ⟨4 + u.val, by omega⟩
      let g : Fin 8 → Fin 8 := fun y ↦
        if y = f 1 then 1 else if y = f 2 then 2 else if y = f 3 then 3 else if y = f 7 then 7 else 0
      have hgf : ∀ s ∈ oddSlots, g (f s) = s := fun s hs ↦ by
        have hso : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 7 := by
          have : s ∈ ({1, 2, 3, 7} : Finset (Fin 8)) := hs; simp at this; tauto
        rcases hso with rfl | rfl | rfl | rfl
        · simp [g]
        · simp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hup_inj u 2 1 (by decide) (by decide) h) (by decide)), ite_true]
        · simp only [g]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hup_inj u 3 1 (by decide) (by decide) h) (by decide)),
            ite_eq_right_iff.mpr (fun h ↦ absurd (hup_inj u 3 2 (by decide) (by decide) h) (by decide)), ite_true]
        · simp only [g]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hup_inj u 7 1 (by decide) (by decide) h) (by decide)),
            ite_eq_right_iff.mpr (fun h ↦ absurd (hup_inj u 7 2 (by decide) (by decide) h) (by decide)),
            ite_eq_right_iff.mpr (fun h ↦ absurd (hup_inj u 7 3 (by decide) (by decide) h) (by decide)), ite_true]
      have hcomp := congrArg (rename g) h0
      rw [map_zero, rename_rename] at hcomp
      have hid : rename (g ∘ f) Q = Q := by
        conv_rhs => rw [← aeval_X_left_apply Q]
        rw [rename_eq_aeval]
        exact aeval_congr_vars fun s hs ↦ by simp only [Function.comp_apply, hgf s (hQv hs)]
      rwa [hid] at hcomp
    have hup_slot_ne : ∀ (u : Fin 4) (s : Fin 8), s ∈ oddSlots →
        evenJac d ⟨4 + u.val, by omega⟩ (evenCubeMap ⟨4 + u.val, by omega⟩ s) ≠ 0 := by
      intro u s hs
      have hW_vars : (d.C_p * pderiv s d.D - d.D * pderiv s d.C_p).vars ⊆ oddSlots := by
        classical
        refine (vars_sub_subset _).trans (union_subset ?_ ?_)
        · exact (vars_mul _ _).trans (union_subset d.hC_vars ((vars_pderiv_subset _ _).trans d.hD_vars))
        · exact (vars_mul _ _).trans (union_subset d.hD_vars ((vars_pderiv_subset _ _).trans d.hC_vars))
      have hpdD := pderiv_rename_of_injOn (fun a ha b hb ↦ hup_inj u a b ha hb) d.hD_vars
        (evenCubeMap ⟨4 + u.val, by omega⟩ s)
      have hpdC := pderiv_rename_of_injOn (fun a ha b hb ↦ hup_inj u a b ha hb) d.hC_vars
        (evenCubeMap ⟨4 + u.val, by omega⟩ s)
      rw [Finset.sum_eq_single s (fun x hx hxs ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (hup_inj u x s hx hs h) hxs) (fun h ↦ absurd hs h), ite_eq_left rfl] at hpdD hpdC
      have hnotlt : ¬ (4 + u.val < 4) := by omega
      simp only [evenJac, evenCubeFun, hnotlt, ↓reduceIte, pderivFrac_div, pderivFrac_toRat, hpdD, hpdC]
      have hnum : toRat (rename (evenCubeMap ⟨4 + u.val, by omega⟩) (pderiv s d.D)) *
          toRat (rename (evenCubeMap ⟨4 + u.val, by omega⟩) d.C_p) -
          toRat (rename (evenCubeMap ⟨4 + u.val, by omega⟩) d.D) *
          toRat (rename (evenCubeMap ⟨4 + u.val, by omega⟩) (pderiv s d.C_p)) =
          toRat (rename (evenCubeMap ⟨4 + u.val, by omega⟩) (d.C_p * pderiv s d.D - d.D * pderiv s d.C_p)) := by
        simp only [map_sub, map_mul]; ring
      rw [hnum]
      exact div_ne_zero
        (toRat_ne_zero_iff.mpr (hren_up_ne u _ hW_vars (d.wronskian_odd_ne_zero hirr hvars hs)))
        (pow_ne_zero 2 (toRat_ne_zero_iff.mpr (hren_up_ne u _ d.hC_vars (d.C_ne_zero hirr hvars))))
    have hcol7_ne : ∀ u : Fin 4, evenJac d ⟨4 + u.val, by omega⟩ 7 ≠ 0 := fun u ↦ by
      have h7 : evenCubeMap ⟨4 + u.val, by omega⟩ 7 = 7 := by fin_cases u <;> rfl
      rw [← h7]; exact hup_slot_ne u 7 (by decide)
    have ha0_ne : a0 ≠ 0 := by
      refine mul_ne_zero (div_ne_zero ?_ (hcol7_ne 0)) (hw_ne 0)
      have h1 : evenCubeMap ⟨4 + (0 : Fin 4).val, by omega⟩ 1 = ⟨1 + (0 : Fin 6).val, by omega⟩ := rfl
      rw [← h1]; exact hup_slot_ne 0 1 (by decide)
    -- Off-support entries of `evenJac d c` (`4 ≤ c.val`) vanish!
    have hup_off : ∀ (c : Fin 8), ¬(c.val < 4) → ∀ (j : Fin 8),
        (∀ s ∈ oddSlots, evenCubeMap c s ≠ j) → evenJac d c j = 0 := fun c hc j hj ↦ by
      have hD : j ∉ (rename (evenCubeMap c) d.D).vars := fun hm ↦ by
        obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp (vars_rename _ _ hm); exact hj s (d.hD_vars hs) heq
      have hC : j ∉ (rename (evenCubeMap c) d.C_p).vars := fun hm ↦ by
        obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp (vars_rename _ _ hm); exact hj s (d.hC_vars hs) heq
      simp only [evenJac, evenCubeFun, hc, ↓reduceIte, pderivFrac_div, pderivFrac_toRat,
        pderiv_eq_zero_of_notMem_vars hD, pderiv_eq_zero_of_notMem_vars hC,
        toRat_zero, zero_mul, mul_zero, sub_self, zero_div]
    -- Now contradict `upperRows_evenJac_indep_of_rev d hr4_rev` with
    -- `μ = ![(a0 + a1 + a2)/J₄₇, -a0/J₅₇, -a1/J₆₇, -a2/J₇₇]`!
    let μ : Fin 4 → RatF (Fin 8) K :=
      ![(a0 + a1 + a2) / evenJac d 4 7, -a0 / evenJac d 5 7,
        -a1 / evenJac d 6 7, -a2 / evenJac d 7 7]
    have hμ0 : μ = 0 := upperRows_evenJac_indep_of_rev d hr4_rev μ fun j ↦ by
      rw [Fin.sum_univ_four]
      change ((a0 + a1 + a2) / evenJac d 4 7) * evenJac d 4 j +
        (-a0 / evenJac d 5 7) * evenJac d 5 j +
        (-a1 / evenJac d 6 7) * evenJac d 6 j +
        (-a2 / evenJac d 7 7) * evenJac d 7 j = 0
      have hdiv' : ∀ (a b c : RatF (Fin 8) K), (a / b) * c = a * (c / b) := fun _ _ _ ↦ by ring
      have hfin8 : ∀ x : Fin 8, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
      have hoff := evenCubeMap_up_off
      rcases hfin8 j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hup_off 4 (by decide) 0 hoff.1, hup_off 5 (by decide) 0 hoff.2.1,
          hup_off 6 (by decide) 0 hoff.2.2.1, hup_off 7 (by decide) 0 hoff.2.2.2.1]; ring
      · rw [hup_off 6 (by decide) 1 hoff.2.2.2.2.1, hup_off 7 (by decide) 1 hoff.2.2.2.2.2.1]
        apply mul_right_cancel₀ (hw_ne 0)
        simp only [zero_mul, add_mul, mul_zero, add_zero]
        rw [hdiv', hdiv']
        change (a0 + a1 + a2) * rUp 0 0 * w 0 + -a0 * rUp 1 0 * w 0 = 0
        linear_combination -a0 * h1_1
      · rw [hup_off 5 (by decide) 2 hoff.2.2.2.2.2.2.1, hup_off 7 (by decide) 2 hoff.2.2.2.2.2.2.2.1]
        apply mul_right_cancel₀ (hw_ne 1)
        simp only [zero_mul, add_mul, mul_zero, add_zero]
        rw [hdiv', hdiv']
        change (a0 + a1 + a2) * rUp 0 1 * w 1 + -a1 * rUp 2 1 * w 1 = 0
        linear_combination -a1 * h1_2
      · rw [hup_off 5 (by decide) 3 hoff.2.2.2.2.2.2.2.2.1, hup_off 6 (by decide) 3 hoff.2.2.2.2.2.2.2.2.2.1]
        apply mul_right_cancel₀ (hw_ne 2)
        simp only [zero_mul, add_mul, mul_zero, add_zero]
        rw [hdiv', hdiv']
        change (a0 + a1 + a2) * rUp 0 2 * w 2 + -a2 * rUp 3 2 * w 2 = 0
        linear_combination -a2 * h1_3
      · rw [hup_off 4 (by decide) 4 hoff.2.2.2.2.2.2.2.2.2.2.1, hup_off 7 (by decide) 4 hoff.2.2.2.2.2.2.2.2.2.2.2.1]
        apply mul_right_cancel₀ (hw_ne 3)
        simp only [zero_mul, add_mul, mul_zero, zero_add, add_zero]
        rw [hdiv', hdiv']
        change -a0 * rUp 1 3 * w 3 + -a1 * rUp 2 3 * w 3 = 0
        linear_combination -a0 * h3_1 + a1 * h2_2
      · rw [hup_off 4 (by decide) 5 hoff.2.2.2.2.2.2.2.2.2.2.2.2.1, hup_off 6 (by decide) 5 hoff.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        apply mul_right_cancel₀ (hw_ne 4)
        simp only [zero_mul, add_mul, mul_zero, zero_add, add_zero]
        rw [hdiv', hdiv']
        change -a0 * rUp 1 4 * w 4 + -a2 * rUp 3 4 * w 4 = 0
        linear_combination -a0 * h14 + a2 * h2_3
      · rw [hup_off 4 (by decide) 6 hoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hup_off 5 (by decide) 6 hoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
        apply mul_right_cancel₀ (hw_ne 5)
        simp only [zero_mul, add_mul, mul_zero, zero_add]
        rw [hdiv', hdiv']
        change -a1 * rUp 2 5 * w 5 + -a2 * rUp 3 5 * w 5 = 0
        linear_combination -a1 * h25 + a2 * h3_3
      · have h47 : evenJac d 4 7 ≠ 0 := hcol7_ne 0
        have h57 : evenJac d 5 7 ≠ 0 := hcol7_ne 1
        have h67 : evenJac d 6 7 ≠ 0 := hcol7_ne 2
        have h77 : evenJac d 7 7 ≠ 0 := hcol7_ne 3
        field_simp [h47, h57, h67, h77]; ring
    have hμ1 : -a0 / evenJac d 5 7 = 0 := congrFun hμ0 1
    exact ha0_ne (neg_eq_zero.mp ((div_eq_zero_iff.mp hμ1).resolve_right (hcol7_ne 1)))
  -- **Subcase B (`∃ a, cDot a 0 ≠ 0`)**: `αAt ℓ r = αAt 0 r` for ALL `ℓ, r`, hence `α r` is constant!
  obtain ⟨a, ha⟩ := hex_c
  have hα_eq : ∀ ℓ r, αAt ℓ r = αAt 0 r := fun ℓ r ↦
    sub_eq_zero.mp ((mul_eq_zero.mp (hα_mul_c a ℓ r)).resolve_right ha)
  -- Show `pderivFrac j (αAt 0 r) = 0` for all `j : Fin 8` using `αAt 0 r = αAt 1 r = αAt 3 r`!
  have hαAt_pd : ∀ (ℓ : Fin 4) (r : Fin 3) (j : Fin 8),
      (∀ s ∈ ({4, 5, 6} : Finset (Fin 8)), evenCubeMap ⟨ℓ.val, by omega⟩ s ≠ j) →
      pderivFrac j (αAt ℓ r) = 0 := by
    intro ℓ r j hj
    have hnot : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ {4, 5, 6} →
        j ∉ (rename (evenCubeMap ⟨ℓ.val, by omega⟩) Q).vars := fun Q hQv hm ↦ by
      obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp (vars_rename _ _ hm); exact hj s (hQv hs) heq
    have hd_num := pderiv_eq_zero_of_notMem_vars (hnot _ (wronskCoeff_vars_sub3 d r 0))
    have hd_den := pderiv_eq_zero_of_notMem_vars (hnot _ (wronskCoeff_vars_sub3 d r₀ 0))
    have hd_D := pderiv_eq_zero_of_notMem_vars (hnot _ d.delta0_vars_subset)
    simp only [αAt, omega0At, pderivFrac_div, pderivFrac_neg, pderivFrac_toRat, hd_num, hd_den, hd_D,
      toRat_zero, zero_mul, mul_zero, sub_self, neg_zero, zero_div]
  have hα0_const : ∀ r : Fin 3, ∃ cr : K, αAt 0 r = algebraMap K (RatF (Fin 8) K) cr := fun r ↦ by
    refine exists_eq_algebraMap_of_pderivFrac_eq_zero (fun j ↦ ?_)
    fin_cases j
    · exact hαAt_pd 0 r 0 (by decide)
    · rw [← hα_eq 3 r]; exact hαAt_pd 3 r 1 (by decide)
    · rw [← hα_eq 3 r]; exact hαAt_pd 3 r 2 (by decide)
    · exact hαAt_pd 0 r 3 (by decide)
    · rw [← hα_eq 1 r]; exact hαAt_pd 1 r 4 (by decide)
    · exact hαAt_pd 0 r 5 (by decide)
    · exact hαAt_pd 0 r 6 (by decide)
    · exact hαAt_pd 0 r 7 (by decide)
  choose c hc using hα0_const
  have hcr₀ : c r₀ = 1 := (algebraMap K (RatF (Fin 8) K)).injective (by rw [← hc r₀, hαAt_r₀ 0, map_one])
  refine ⟨r₀, c, hcr₀, hwr₀_k_ne, fun r k ↦ ?_⟩
  -- Pull `αAt 0 r = C (c r)` back from `evenCubeMap 0` to `d.wronskCoeff r 0 = C (c r) * d.wronskCoeff r₀ 0`!
  have h0_eq : d.wronskCoeff r 0 = C (c r) * d.wronskCoeff r₀ 0 := by
    have h1 := hc r
    simp only [αAt, omega0At] at h1
    have hne0 : toRat (rename (evenCubeMap 0) (d.wronskCoeff r₀ 0)) ≠ 0 :=
      toRat_ne_zero_iff.mpr (rename_evenCubeMap_lo_ne_zero 0
        ((wronskCoeff_vars_sub3 d r₀ 0).trans (by decide)) hwr₀_ne)
    have hD0_0 : toRat (rename (evenCubeMap 0) d.delta0) ≠ 0 := hD0_at 0
    have h1' : toRat (rename (evenCubeMap 0) (d.wronskCoeff r 0)) =
        algebraMap K (RatF (Fin 8) K) (c r) * toRat (rename (evenCubeMap 0) (d.wronskCoeff r₀ 0)) := by
      change (-toRat (rename (evenCubeMap 0) (d.wronskCoeff r 0)) / toRat (rename (evenCubeMap 0) d.delta0)) /
        (-toRat (rename (evenCubeMap 0) (d.wronskCoeff r₀ 0)) / toRat (rename (evenCubeMap 0) d.delta0)) = _ at h1
      rw [div_div_div_cancel_right₀ hD0_0, neg_div_neg_eq, div_eq_iff hne0] at h1
      exact h1
    have hren : rename (evenCubeMap 0) (d.wronskCoeff r 0 - C (c r) * d.wronskCoeff r₀ 0) = 0 := by
      apply toRat_injective
      have htoC : toRat (C (c r) : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) (c r) := rfl
      simp only [map_sub, map_mul, rename_C, toRat_zero, htoC]
      linear_combination h1'
    have hsub_vars : (d.wronskCoeff r 0 - C (c r) * d.wronskCoeff r₀ 0).vars ⊆ evenSlots := by
      classical
      refine (vars_sub_subset _).trans (union_subset ((wronskCoeff_vars_sub3 d r 0).trans (by decide)) ?_)
      exact (vars_mul _ _).trans (union_subset (by simp) ((wronskCoeff_vars_sub3 d r₀ 0).trans (by decide)))
    by_contra hne
    exact rename_evenCubeMap_lo_ne_zero 0 hsub_vars (sub_ne_zero.mpr hne) hren
  have hmul := hpol_rk1 r k
  rw [h0_eq] at hmul
  exact mul_right_cancel₀ hwr₀_ne (by linear_combination hmul)

/-! ## 3. Step 3: `exists_sep_form_of_isPivotRank1` -/

/-- Helper: if two polynomials `p, q : MvPolynomial (Fin 8) K` with variables in `{4, 5, 6}`
satisfy `q * pderiv s p - p * pderiv s q = 0` for all `s ∈ {4, 5, 6}` and `q ≠ 0`, then
`∃ κ : K, p = C κ * q`! -/
private theorem eq_C_mul_of_wronsk_even3_eq_zero [CharZero K]
    {p q : MvPolynomial (Fin 8) K} (hp : p.vars ⊆ {4, 5, 6}) (hq : q.vars ⊆ {4, 5, 6}) (hq0 : q ≠ 0)
    (hW : ∀ k : Fin 3, q * pderiv (evenSlot3 k) p - p * pderiv (evenSlot3 k) q = 0) :
    ∃ κ : K, p = C κ * q := by
  have hpd : ∀ j : Fin 8, pderivFrac j (toRat p / toRat q) = 0 := fun j ↦ by
    rw [pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat]
    have hnum : toRat (pderiv j p) * toRat q - toRat p * toRat (pderiv j q) =
        toRat (q * pderiv j p - p * pderiv j q) := by simp only [toRat_sub, toRat_mul]; ring
    rw [hnum]
    have h0 : q * pderiv j p - p * pderiv j q = 0 := by
      fin_cases j
      · rw [pderiv_eq_zero_of_notMem_vars (fun h ↦ absurd (hp h) (by decide)),
            pderiv_eq_zero_of_notMem_vars (fun h ↦ absurd (hq h) (by decide))]; ring
      · rw [pderiv_eq_zero_of_notMem_vars (fun h ↦ absurd (hp h) (by decide)),
            pderiv_eq_zero_of_notMem_vars (fun h ↦ absurd (hq h) (by decide))]; ring
      · rw [pderiv_eq_zero_of_notMem_vars (fun h ↦ absurd (hp h) (by decide)),
            pderiv_eq_zero_of_notMem_vars (fun h ↦ absurd (hq h) (by decide))]; ring
      · rw [pderiv_eq_zero_of_notMem_vars (fun h ↦ absurd (hp h) (by decide)),
            pderiv_eq_zero_of_notMem_vars (fun h ↦ absurd (hq h) (by decide))]; ring
      · exact hW 0
      · exact hW 1
      · exact hW 2
      · rw [pderiv_eq_zero_of_notMem_vars (fun h ↦ absurd (hp h) (by decide)),
            pderiv_eq_zero_of_notMem_vars (fun h ↦ absurd (hq h) (by decide))]; ring
    rw [h0, toRat_zero, zero_div]
  obtain ⟨κ, hκ⟩ := exists_eq_algebraMap_of_pderivFrac_eq_zero hpd
  refine ⟨κ, toRat_injective ?_⟩
  have htoC : toRat (C κ : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) κ := rfl
  rw [toRat_mul, htoC, ← hκ, div_mul_cancel₀ _ (toRat_ne_zero_iff.mpr hq0)]

/-- Helper: if `A = (a₁ X₀ + a₀)` and `B = (b₁ X₀ + b₀)` with `a₁, a₀, b₁, b₀` free of `X₀`, and
`P = A * C_p - B * D` is irreducible with full support, then `A` and `B` are coprime (`IsRelPrime A B`). -/
theorem isRelPrime_A_B_of_irred {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hvars : P.vars = Finset.univ) :
    IsRelPrime d.A d.B := by
  intro u huA huB
  have hA0 : d.A ≠ 0 := d.A_ne_zero hirr hvars
  have hu_vars : u.vars ⊆ evenSlots := fun v hv ↦ by
    obtain ⟨q, hq⟩ := huA
    have hq0 : q ≠ 0 := fun h0 ↦ hA0 (by rw [hq, h0, mul_zero])
    have hu0 : u ≠ 0 := fun h0 ↦ hA0 (by rw [hq, h0, zero_mul])
    have hdeg := mem_vars_iff_degreeOf_ne_zero.mp hv
    have hsum : d.A.degreeOf v = u.degreeOf v + q.degreeOf v := by rw [hq, degreeOf_mul_eq_add hu0 hq0 v]
    exact d.hA_vars (mem_vars_iff_degreeOf_ne_zero.mpr (by omega))
  by_contra hnu
  exact ParityPencilData.not_dvd_of_vars_subset_even hirr hvars hu_vars hnu
    (by rw [d.hP_eq]; exact dvd_sub (dvd_mul_of_dvd_left huA d.C_p) (dvd_mul_of_dvd_left huB d.D))

/-- Helper: `IsRelPrime` of `P_e, Q_e` inherited from `IsRelPrime d'.A d'.B` when `d'.A, d'.B` are
linear combinations of `P_e, Q_e` with invertible `X₀`-coefficients. -/
private theorem isRelPrime_of_linear_comb {A B P_e Q_e : MvPolynomial (Fin 8) K}
    (hAB : IsRelPrime A B)
    (hA : ∀ u, u ∣ P_e → u ∣ Q_e → u ∣ A) (hB : ∀ u, u ∣ P_e → u ∣ Q_e → u ∣ B) :
    IsRelPrime P_e Q_e := fun u huP huQ ↦ hAB (hA u huP huQ) (hB u huP huQ)

/-- **Step 3 of Case 1 (`exists_sep_form_of_isPivotRank1`)**:
Under `IsPivotRank1 d`, `IsLowerRank4 d`, and `IsLowerRank4 d.revData` over `[IsAlgClosed K] [CharZero K]`,
there exist `g_e, h₀ : K × K × K × K` (`gdet g_e ≠ 0`, `gdet h₀ ≠ 0`) and coprime multi-affine
polynomials `P_e, Q_e` with `vars ⊆ {4, 5, 6}` and `Q_e ≠ 0` such that EITHER:
- **Additive**: `(d.gl2Change g_e).Phi = mobRat8 h₀ (toRat (X 0)) + toRat P_e / toRat Q_e`, OR
- **Multiplicative**: `P_e ≠ 0 ∧ (d.gl2Change g_e).Phi = mobRat8 h₀ (toRat (X 0)) * (toRat P_e / toRat Q_e)`! -/
theorem exists_sep_form_of_isPivotRank1 [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (hr4 : d.IsLowerRank4) (hr4_rev : d.revData.IsLowerRank4)
    (hp1 : d.IsPivotRank1) :
    ∃ (g_e h₀ : K × K × K × K) (P_e Q_e : MvPolynomial (Fin 8) K),
      gdet g_e ≠ 0 ∧ gdet h₀ ≠ 0 ∧
      PolyMA P_e ∧ PolyMA Q_e ∧ P_e.vars ⊆ {4, 5, 6} ∧ Q_e.vars ⊆ {4, 5, 6} ∧
      Q_e ≠ 0 ∧ IsRelPrime P_e Q_e ∧
      ((d.gl2Change g_e).Phi = mobRat8 h₀ (toRat (X 0)) + toRat P_e / toRat Q_e ∨
       (P_e ≠ 0 ∧ (d.gl2Change g_e).Phi = mobRat8 h₀ (toRat (X 0)) * (toRat P_e / toRat Q_e))) := by
  obtain ⟨r₀, c, hcr₀, hwr₀_ne, hwc⟩ := alpha_const_of_isPivotRank1 d hirr hMA hvars hGA hr4 hr4_rev hp1
  have hsub3 : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ evenSlots → (0 : Fin 8) ∉ Q.vars →
      Q.vars ⊆ {4, 5, 6} := fun Q hQ h0 v hv ↦ by
    have hve : v ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hQ hv
    have hv0 : v ≠ 0 := fun h ↦ h0 (h ▸ hv)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hve ⊢
    rcases hve with rfl | h4 | h5 | h6
    · exact absurd rfl hv0
    · exact Or.inl h4
    · exact Or.inr (Or.inl h5)
    · exact Or.inr (Or.inr h6)
  have ha1_v : d.a1.vars ⊆ {4, 5, 6} :=
    hsub3 _ ((vars_pderiv_subset 0 d.A).trans d.hA_vars) (notMem_vars_pderiv_of_deg_le_one (d.hA_MA 0))
  have ha0_v : d.a0.vars ⊆ {4, 5, 6} :=
    hsub3 _ ((vars_evalVarZero_subset 0 d.A).trans d.hA_vars) (notMem_vars_evalVarZero 0 d.A)
  have hb1_v : d.b1.vars ⊆ {4, 5, 6} :=
    hsub3 _ ((vars_pderiv_subset 0 d.B).trans d.hB_vars) (notMem_vars_pderiv_of_deg_le_one (d.hB_MA 0))
  have hb0_v : d.b0.vars ⊆ {4, 5, 6} :=
    hsub3 _ ((vars_evalVarZero_subset 0 d.B).trans d.hB_vars) (notMem_vars_evalVarZero 0 d.B)
  have hpolyMA_pd : ∀ (Q : MvPolynomial (Fin 8) K) (i : Fin 8), PolyMA Q → PolyMA (pderiv i Q) := fun Q i hQ v ↦ by
    rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
    rw [mem_support_iff, coeff_pderiv] at hm
    have hnz : Q.coeff (m + Finsupp.single i (1 : ℕ)) ≠ 0 := left_ne_zero_of_mul hm
    have hle : (m + Finsupp.single i (1 : ℕ)) v ≤ Q.degreeOf v :=
      degreeOf_eq_sup v Q ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v) (mem_support_iff.mpr hnz)
    have h1 := hQ v
    rw [Finsupp.add_apply] at hle; omega
  have hpolyMA_ev0 : ∀ (Q : MvPolynomial (Fin 8) K) (i : Fin 8), PolyMA Q → PolyMA (evalVarZero i Q) := fun Q i hQ v ↦ by
    rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
    rw [mem_support_iff, coeff_evalVarZero] at hm
    split_ifs at hm with hmi
    · exact (degreeOf_eq_sup v Q ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v) (mem_support_iff.mpr hm)).trans (hQ v)
    · exact absurd rfl hm
  -- Helper: given `g_e` (`gdet g_e ≠ 0`), `d' := d.gl2Change g_e` has `Irreducible`, `vars = univ`, `IsRelPrime A B`,
  -- `d'.wronskCoeff r k = C (gdet g_e) * d.wronskCoeff r k`, and `d'.delta0 = C (gdet g_e) * d.delta0`!
  have hgl2_props : ∀ g : K × K × K × K, gdet g ≠ 0 →
      let d' := d.gl2Change g
      IsRelPrime d'.A d'.B ∧
      d'.delta0 = C (gdet g) * d.delta0 ∧
      (∀ r k : Fin 3, d'.wronskCoeff r k = C (gdet g) * d.wronskCoeff r k) ∧
      d'.a1 = C g.1 * d.a1 + C g.2.1 * d.b1 ∧
      d'.a0 = C g.1 * d.a0 + C g.2.1 * d.b0 ∧
      d'.b1 = C g.2.2.1 * d.a1 + C g.2.2.2 * d.b1 ∧
      d'.b0 = C g.2.2.1 * d.a0 + C g.2.2.2 * d.b0 := fun g hg ↦ by
    dsimp only
    have hirr' : Irreducible (C (gdet g) * P) := irreducible_C_mul hirr hg
    have hvars' : (C (gdet g) * P).vars = Finset.univ := by
      ext v; rw [vars_C_mul_eq hg, hvars]
    have ha1' : (d.gl2Change g).a1 = C g.1 * d.a1 + C g.2.1 * d.b1 := by
      simp only [ParityPencilData.a1, ParityPencilData.b1, ParityPencilData.gl2Change, map_add,
        Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero]
    have ha0' : (d.gl2Change g).a0 = C g.1 * d.a0 + C g.2.1 * d.b0 := by
      simp only [ParityPencilData.a0, ParityPencilData.b0, ParityPencilData.gl2Change, evalVarZero,
        map_add, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
    have hb1' : (d.gl2Change g).b1 = C g.2.2.1 * d.a1 + C g.2.2.2 * d.b1 := by
      simp only [ParityPencilData.a1, ParityPencilData.b1, ParityPencilData.gl2Change, map_add,
        Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero]
    have hb0' : (d.gl2Change g).b0 = C g.2.2.1 * d.a0 + C g.2.2.2 * d.b0 := by
      simp only [ParityPencilData.a0, ParityPencilData.b0, ParityPencilData.gl2Change, evalVarZero,
        map_add, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
    refine ⟨isRelPrime_A_B_of_irred (d.gl2Change g) hirr' hvars', ?_, ?_, ha1', ha0', hb1', hb0'⟩
    · rw [ParityPencilData.delta0, ha1', ha0', hb1', hb0', ParityPencilData.delta0]
      simp only [gdet, map_sub, map_mul]; ring
    · have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      intro r k; rcases hfin3 r with rfl | rfl | rfl
      · simp only [ParityPencilData.wronskCoeff]; rw [ha0', hb0']
        simp only [gdet, map_sub, map_mul, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero]; ring
      · simp only [ParityPencilData.wronskCoeff]; rw [ha1', ha0', hb1', hb0']
        simp only [gdet, map_sub, map_mul, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero]; ring
      · simp only [ParityPencilData.wronskCoeff]; rw [ha1', hb1']
        simp only [gdet, map_sub, map_mul, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero]; ring
  -- Helper: evaluate `(A, B)` at `X₀ = r` (`A_r = C r * a1 + a0`, `B_r = C r * b1 + b0`) has Wronskian
  -- `B_r ∂_k A_r - A_r ∂_k B_r = (c 0 + c 1 * r + c 2 * r^2) * wronskCoeff r₀ k`!
  have hWr_root : ∀ r : K, c 0 + c 1 * r + c 2 * r ^ 2 = 0 →
      ∀ k : Fin 3, (C r * d.b1 + d.b0) * pderiv (evenSlot3 k) (C r * d.a1 + d.a0) -
        (C r * d.a1 + d.a0) * pderiv (evenSlot3 k) (C r * d.b1 + d.b0) = 0 := fun r hr k ↦ by
    have hcalc : (C r * d.b1 + d.b0) * pderiv (evenSlot3 k) (C r * d.a1 + d.a0) -
        (C r * d.a1 + d.a0) * pderiv (evenSlot3 k) (C r * d.b1 + d.b0) =
        d.wronskCoeff 0 k + C r * d.wronskCoeff 1 k + C (r ^ 2) * d.wronskCoeff 2 k := by
      simp only [ParityPencilData.wronskCoeff, map_add, map_mul, Derivation.leibniz, smul_eq_mul,
        pderiv_C, mul_zero, add_zero, sq]; ring
    have h0 : (C (c 0) + C r * C (c 1) + C (r ^ 2) * C (c 2) : MvPolynomial (Fin 8) K) = 0 := by
      rw [← map_mul, ← map_mul, ← map_add, ← map_add,
        show c 0 + r * c 1 + r ^ 2 * c 2 = c 0 + c 1 * r + c 2 * r ^ 2 by ring, hr, map_zero]
    rw [hcalc]
    calc d.wronskCoeff 0 k + C r * d.wronskCoeff 1 k + C (r ^ 2) * d.wronskCoeff 2 k
        = (C (c 0) + C r * C (c 1) + C (r ^ 2) * C (c 2)) * d.wronskCoeff r₀ k := by
            rw [hwc 0 k, hwc 1 k, hwc 2 k]; ring
      _ = 0 := by rw [h0, zero_mul]
  -- Helper: proportional pair `(p, q)` (not both zero) has a `K`-nonzero linear annihilator `(u, v)`:
  have hprop_pair : ∀ (p q : MvPolynomial (Fin 8) K), p.vars ⊆ {4, 5, 6} → q.vars ⊆ {4, 5, 6} →
      (p ≠ 0 ∨ q ≠ 0) →
      (∀ k : Fin 3, q * pderiv (evenSlot3 k) p - p * pderiv (evenSlot3 k) q = 0) →
      ∃ u v : K, (u ≠ 0 ∨ v ≠ 0) ∧ C u * p + C v * q = 0 := fun p q hp hq hne hW ↦ by
    by_cases hq0 : q = 0
    · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hq0]⟩
    · obtain ⟨κ, hκ⟩ := eq_C_mul_of_wronsk_even3_eq_zero hp hq hq0 hW
      exact ⟨1, -κ, Or.inl one_ne_zero, by rw [hκ, map_neg, map_one]; ring⟩
  -- Helper: `A_r ≠ 0 ∨ B_r ≠ 0` for any `r : K` (since `B_r * a1 - A_r * b1 = delta0 ≠ 0`!)
  have hABr_ne : ∀ r : K, C r * d.a1 + d.a0 ≠ 0 ∨ C r * d.b1 + d.b0 ≠ 0 := fun r ↦ by
    by_contra h; push Not at h
    have hD : d.delta0 = (C r * d.b1 + d.b0) * d.a1 - (C r * d.a1 + d.a0) * d.b1 := by
      simp only [ParityPencilData.delta0]; ring
    rw [h.1, h.2] at hD; simp at hD; exact d.delta0_ne_zero hirr hvars hD
  have hA1B1_ne : d.a1 ≠ 0 ∨ d.b1 ≠ 0 := by
    by_contra h; push Not at h
    have hD : d.delta0 = 0 := by simp [ParityPencilData.delta0, h.1, h.2]
    exact d.delta0_ne_zero hirr hvars hD
  -- Case split on `c 2 = 0` vs `c 2 ≠ 0`!
  by_cases hc2 : c 2 = 0
  · -- `c 2 = 0` ⇒ `wronskCoeff 2 k = 0` for all `k` ⇒ `(a1, b1)` are `K`-proportional!
    have hW2 : ∀ k : Fin 3, d.b1 * pderiv (evenSlot3 k) d.a1 - d.a1 * pderiv (evenSlot3 k) d.b1 = 0 := fun k ↦ by
      have h := hwc 2 k; rw [hc2, map_zero, zero_mul] at h; exact h
    obtain ⟨u, v, huv, hlin1⟩ := hprop_pair d.a1 d.b1 ha1_v hb1_v hA1B1_ne hW2
    by_cases hc1 : c 1 = 0
    · -- **Subcase 3a-i (`c 2 = 0, c 1 = 0`)**: double root at `∞` ⇒ **Additive**!
      -- Pick `g_e = (s, t, u, v)` with `s * v - t * u ≠ 0`:
      have ⟨s, t, hst⟩ : ∃ s t : K, s * v - t * u ≠ 0 := by
        rcases huv with hu | hv
        · exact ⟨0, -1, by simp [hu]⟩
        · exact ⟨1, 0, by simp [hv]⟩
      let g_e : K × K × K × K := (s, t, u, v)
      have hg_e : gdet g_e ≠ 0 := hst
      obtain ⟨hRP', hD0', hwc', ha1', ha0', hb1', hb0'⟩ := hgl2_props g_e hg_e
      have hb1_zero : (d.gl2Change g_e).b1 = 0 := by rw [hb1']; exact hlin1
      have hb0_ne : (d.gl2Change g_e).b0 ≠ 0 := fun h0 ↦ by
        have hD : (d.gl2Change g_e).delta0 = 0 := by simp [ParityPencilData.delta0, hb1_zero, h0]
        rw [hD0'] at hD; exact mul_ne_zero (C_ne_zero.mpr hg_e) (d.delta0_ne_zero hirr hvars) hD
      have hW1' : ∀ k : Fin 3, (d.gl2Change g_e).b0 * pderiv (evenSlot3 k) (d.gl2Change g_e).a1 -
          (d.gl2Change g_e).a1 * pderiv (evenSlot3 k) (d.gl2Change g_e).b0 = 0 := fun k ↦ by
        have h1 := hwc' 1 k
        rw [hwc 1 k, hc1, map_zero, zero_mul, mul_zero] at h1
        simpa [ParityPencilData.wronskCoeff, hb1_zero] using h1
      have ha1'_v : (d.gl2Change g_e).a1.vars ⊆ {4, 5, 6} :=
        hsub3 _ ((vars_pderiv_subset 0 _).trans (d.gl2Change g_e).hA_vars)
          (notMem_vars_pderiv_of_deg_le_one ((d.gl2Change g_e).hA_MA 0))
      have hb0'_v : (d.gl2Change g_e).b0.vars ⊆ {4, 5, 6} :=
        hsub3 _ ((vars_evalVarZero_subset 0 _).trans (d.gl2Change g_e).hB_vars)
          (notMem_vars_evalVarZero 0 _)
      obtain ⟨κ, hκ⟩ := eq_C_mul_of_wronsk_even3_eq_zero ha1'_v hb0'_v hb0_ne hW1'
      have hκ_ne : κ ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero, zero_mul] at hκ
        have hD : (d.gl2Change g_e).delta0 = 0 := by simp [ParityPencilData.delta0, hb1_zero, hκ]
        rw [hD0'] at hD; exact mul_ne_zero (C_ne_zero.mpr hg_e) (d.delta0_ne_zero hirr hvars) hD
      have ha0'_v : (d.gl2Change g_e).a0.vars ⊆ {4, 5, 6} :=
        hsub3 _ ((vars_evalVarZero_subset 0 _).trans (d.gl2Change g_e).hA_vars)
          (notMem_vars_evalVarZero 0 _)
      have hA'_eq : (d.gl2Change g_e).A = C κ * (d.gl2Change g_e).b0 * X 0 + (d.gl2Change g_e).a0 := by
        have h := eq_pderiv_mul_X_add_of_deg_le_one ((d.gl2Change g_e).hA_MA 0)
        change (d.gl2Change g_e).A = (d.gl2Change g_e).a1 * X 0 + (d.gl2Change g_e).a0 at h
        rw [h, hκ]
      have hB'_eq : (d.gl2Change g_e).B = (d.gl2Change g_e).b0 := by
        have h := eq_pderiv_mul_X_add_of_deg_le_one ((d.gl2Change g_e).hB_MA 0)
        change (d.gl2Change g_e).B = (d.gl2Change g_e).b1 * X 0 + (d.gl2Change g_e).b0 at h
        rw [h, hb1_zero, zero_mul, zero_add]
      refine ⟨g_e, (κ, 0, 0, 1), (d.gl2Change g_e).a0, (d.gl2Change g_e).b0,
        hg_e, by simp [gdet, hκ_ne],
        hpolyMA_ev0 _ 0 (d.gl2Change g_e).hA_MA,
        hpolyMA_ev0 _ 0 (d.gl2Change g_e).hB_MA,
        ha0'_v, hb0'_v, hb0_ne, ?_, Or.inl ?_⟩
      · refine isRelPrime_of_linear_comb hRP' ?_ (fun u _ huQ ↦ hB'_eq ▸ huQ)
        intro u huP huQ; rw [hA'_eq]
        exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right huQ _) _) huP
      · have htoC : ∀ x : K, toRat (C x : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) x := fun _ ↦ rfl
        have hB0r : toRat (d.gl2Change g_e).b0 ≠ 0 := toRat_ne_zero_iff.mpr hb0_ne
        simp only [ParityPencilData.Phi, hA'_eq, hB'_eq, mobRat8,
          toRat_add, toRat_mul, htoC, map_zero, map_one, zero_mul, add_zero, zero_add, div_one]
        field_simp [hB0r]
    · -- **Subcase 3b-i (`c 2 = 0, c 1 ≠ 0`)**: distinct roots `r = -c 0 / c 1` and `∞` ⇒ **Multiplicative**!
      set r : K := -c 0 / c 1
      have hr : c 0 + c 1 * r + c 2 * r ^ 2 = 0 := by simp only [r, hc2]; field_simp [hc1]; ring
      have hAr_v : (C r * d.a1 + d.a0).vars ⊆ {4, 5, 6} := by
        classical exact (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (union_subset (by simp) ha1_v)) ha0_v)
      have hBr_v : (C r * d.b1 + d.b0).vars ⊆ {4, 5, 6} := by
        classical exact (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (union_subset (by simp) hb1_v)) hb0_v)
      obtain ⟨s, t, hst, hlin_r⟩ := hprop_pair _ _ hAr_v hBr_v (hABr_ne r) (hWr_root r hr)
      have hdet_stuv : s * v - t * u ≠ 0 := by
        intro h0
        -- If `(s, t)` is proportional to `(u, v)`, then `C u * A_r + C v * B_r = 0` AND `C u * a1 + C v * b1 = 0`,
        -- forcing `(u, v) = (0, 0)` since `B_r * a1 - A_r * b1 = delta0 ≠ 0`!
        have hlin_r' : C u * (C r * d.a1 + d.a0) + C v * (C r * d.b1 + d.b0) = 0 := by
          rcases hst with hs | ht
          · apply mul_left_cancel₀ (C_ne_zero.mpr hs)
            have h1 : C s * (C u * (C r * d.a1 + d.a0) + C v * (C r * d.b1 + d.b0)) =
                C u * (C s * (C r * d.a1 + d.a0) + C t * (C r * d.b1 + d.b0)) +
                C (s * v - t * u) * (C r * d.b1 + d.b0) := by simp only [map_sub, map_mul]; ring
            rw [h1, hlin_r, h0]; simp
          · apply mul_left_cancel₀ (C_ne_zero.mpr ht)
            have h1 : C t * (C u * (C r * d.a1 + d.a0) + C v * (C r * d.b1 + d.b0)) =
                C v * (C s * (C r * d.a1 + d.a0) + C t * (C r * d.b1 + d.b0)) -
                C (s * v - t * u) * (C r * d.a1 + d.a0) := by simp only [map_sub, map_mul]; ring
            rw [h1, hlin_r, h0]; simp
        have hD_u : C u * d.delta0 = 0 := by
          have h : C u * d.delta0 = (C r * d.b1 + d.b0) * (C u * d.a1 + C v * d.b1) -
              d.b1 * (C u * (C r * d.a1 + d.a0) + C v * (C r * d.b1 + d.b0)) := by
            simp only [ParityPencilData.delta0]; ring
          rw [h, hlin1, hlin_r']; ring
        have hD_v : C v * d.delta0 = 0 := by
          have h : C v * d.delta0 = d.a1 * (C u * (C r * d.a1 + d.a0) + C v * (C r * d.b1 + d.b0)) -
              (C r * d.a1 + d.a0) * (C u * d.a1 + C v * d.b1) := by
            simp only [ParityPencilData.delta0]; ring
          rw [h, hlin1, hlin_r']; ring
        rcases huv with hu | hv
        · exact mul_ne_zero (C_ne_zero.mpr hu) (d.delta0_ne_zero hirr hvars) hD_u
        · exact mul_ne_zero (C_ne_zero.mpr hv) (d.delta0_ne_zero hirr hvars) hD_v
      let g_e : K × K × K × K := (s, t, u, v)
      have hg_e : gdet g_e ≠ 0 := hdet_stuv
      obtain ⟨hRP', hD0', -, ha1', ha0', hb1', hb0'⟩ := hgl2_props g_e hg_e
      have hb1_zero : (d.gl2Change g_e).b1 = 0 := by rw [hb1']; exact hlin1
      have hAr_zero : C r * (d.gl2Change g_e).a1 + (d.gl2Change g_e).a0 = 0 := by
        rw [ha1', ha0']; linear_combination hlin_r
      have hA'_eq : (d.gl2Change g_e).A = (X 0 - C r) * (d.gl2Change g_e).a1 := by
        have h := eq_pderiv_mul_X_add_of_deg_le_one ((d.gl2Change g_e).hA_MA 0)
        change (d.gl2Change g_e).A = (d.gl2Change g_e).a1 * X 0 + (d.gl2Change g_e).a0 at h
        rw [h]; linear_combination hAr_zero
      have hB'_eq : (d.gl2Change g_e).B = (d.gl2Change g_e).b0 := by
        have h := eq_pderiv_mul_X_add_of_deg_le_one ((d.gl2Change g_e).hB_MA 0)
        change (d.gl2Change g_e).B = (d.gl2Change g_e).b1 * X 0 + (d.gl2Change g_e).b0 at h
        rw [h, hb1_zero, zero_mul, zero_add]
      have ha1_ne : (d.gl2Change g_e).a1 ≠ 0 := fun h0 ↦ by
        have hD : (d.gl2Change g_e).delta0 = 0 := by simp [ParityPencilData.delta0, hb1_zero, h0]
        rw [hD0'] at hD; exact mul_ne_zero (C_ne_zero.mpr hg_e) (d.delta0_ne_zero hirr hvars) hD
      have hb0_ne : (d.gl2Change g_e).b0 ≠ 0 := fun h0 ↦ by
        have hD : (d.gl2Change g_e).delta0 = 0 := by simp [ParityPencilData.delta0, hb1_zero, h0]
        rw [hD0'] at hD; exact mul_ne_zero (C_ne_zero.mpr hg_e) (d.delta0_ne_zero hirr hvars) hD
      have ha1'_v : (d.gl2Change g_e).a1.vars ⊆ {4, 5, 6} :=
        hsub3 _ ((vars_pderiv_subset 0 _).trans (d.gl2Change g_e).hA_vars)
          (notMem_vars_pderiv_of_deg_le_one ((d.gl2Change g_e).hA_MA 0))
      have hb0'_v : (d.gl2Change g_e).b0.vars ⊆ {4, 5, 6} :=
        hsub3 _ ((vars_evalVarZero_subset 0 _).trans (d.gl2Change g_e).hB_vars)
          (notMem_vars_evalVarZero 0 _)
      refine ⟨g_e, (1, -r, 0, 1), (d.gl2Change g_e).a1, (d.gl2Change g_e).b0,
        hg_e, by simp [gdet],
        hpolyMA_pd _ 0 (d.gl2Change g_e).hA_MA,
        hpolyMA_ev0 _ 0 (d.gl2Change g_e).hB_MA,
        ha1'_v, hb0'_v, hb0_ne, ?_, Or.inr ⟨ha1_ne, ?_⟩⟩
      · exact isRelPrime_of_linear_comb hRP'
          (fun u huP _ ↦ hA'_eq ▸ dvd_mul_of_dvd_right huP _)
          (fun u _ huQ ↦ hB'_eq ▸ huQ)
      · have htoC : ∀ x : K, toRat (C x : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) x := fun _ ↦ rfl
        simp only [ParityPencilData.Phi, hA'_eq, hB'_eq, mobRat8,
          toRat_sub, toRat_mul, htoC, map_zero, map_one, map_neg, zero_mul, one_mul, zero_add, div_one]
        ring
  · -- `c 2 ≠ 0`: extract discriminant square root `δ` over `[IsAlgClosed K]`!
    set D : K := c 1 ^ 2 - 4 * c 0 * c 2
    have hdeg_p : (Polynomial.X ^ 2 - Polynomial.C D : Polynomial K).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C (by norm_num : (0 : ℕ) < 2) D]; decide
    obtain ⟨δ, hδ_root⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C D) hdeg_p
    have hδ : δ ^ 2 = c 1 ^ 2 - 4 * c 0 * c 2 := by
      simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero, D] at hδ_root
      exact hδ_root
    have h2c2 : 2 * c 2 ≠ 0 := mul_ne_zero (by norm_num) hc2
    set r₁ : K := (-c 1 + δ) / (2 * c 2)
    set r₂ : K := (-c 1 - δ) / (2 * c 2)
    have hr₁ : c 0 + c 1 * r₁ + c 2 * r₁ ^ 2 = 0 := by
      have h : c 0 + c 1 * r₁ + c 2 * r₁ ^ 2 = (δ ^ 2 - (c 1 ^ 2 - 4 * c 0 * c 2)) / (4 * c 2) := by
        simp only [r₁]; field_simp [h2c2]; ring
      rw [h, hδ, sub_self, zero_div]
    have hr₂ : c 0 + c 1 * r₂ + c 2 * r₂ ^ 2 = 0 := by
      have h : c 0 + c 1 * r₂ + c 2 * r₂ ^ 2 = (δ ^ 2 - (c 1 ^ 2 - 4 * c 0 * c 2)) / (4 * c 2) := by
        simp only [r₂]; field_simp [h2c2]; ring
      rw [h, hδ, sub_self, zero_div]
    have hAr₁_v : (C r₁ * d.a1 + d.a0).vars ⊆ {4, 5, 6} := by
      classical exact (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (union_subset (by simp) ha1_v)) ha0_v)
    have hBr₁_v : (C r₁ * d.b1 + d.b0).vars ⊆ {4, 5, 6} := by
      classical exact (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (union_subset (by simp) hb1_v)) hb0_v)
    obtain ⟨u, v, huv, hlin_r₁⟩ := hprop_pair _ _ hAr₁_v hBr₁_v (hABr_ne r₁) (hWr_root r₁ hr₁)
    by_cases hδ0 : δ = 0
    · -- **Subcase 3a-ii (`c 2 ≠ 0, δ = 0`)**: double root `r₁ = -c 1 / (2 c 2)` ⇒ **Additive**!
      have hc1_eq : c 1 = -2 * c 2 * r₁ := by simp only [r₁, hδ0]; field_simp [h2c2]; ring
      have hc0_eq : c 0 = c 2 * r₁ ^ 2 := by
        have h1 : 4 * c 0 * c 2 = c 1 ^ 2 := by rw [hδ0] at hδ; linear_combination hδ
        rw [hc1_eq] at h1
        exact mul_right_cancel₀ (mul_ne_zero (by norm_num : (4 : K) ≠ 0) hc2) (by linear_combination h1)
      have ⟨s, t, hst⟩ : ∃ s t : K, s * v - t * u ≠ 0 := by
        rcases huv with hu | hv
        · exact ⟨0, -1, by simp [hu]⟩
        · exact ⟨1, 0, by simp [hv]⟩
      let g_e : K × K × K × K := (s, t, u, v)
      have hg_e : gdet g_e ≠ 0 := hst
      obtain ⟨hRP', hD0', hwc', ha1', ha0', hb1', hb0'⟩ := hgl2_props g_e hg_e
      have hBr_zero : C r₁ * (d.gl2Change g_e).b1 + (d.gl2Change g_e).b0 = 0 := by
        rw [hb1', hb0']; linear_combination hlin_r₁
      have hB'_eq : (d.gl2Change g_e).B = (X 0 - C r₁) * (d.gl2Change g_e).b1 := by
        have h := eq_pderiv_mul_X_add_of_deg_le_one ((d.gl2Change g_e).hB_MA 0)
        change (d.gl2Change g_e).B = (d.gl2Change g_e).b1 * X 0 + (d.gl2Change g_e).b0 at h
        rw [h]; linear_combination hBr_zero
      let Ar' : MvPolynomial (Fin 8) K := C r₁ * (d.gl2Change g_e).a1 + (d.gl2Change g_e).a0
      have hA'_eq : (d.gl2Change g_e).A = (X 0 - C r₁) * (d.gl2Change g_e).a1 + Ar' := by
        have h := eq_pderiv_mul_X_add_of_deg_le_one ((d.gl2Change g_e).hA_MA 0)
        change (d.gl2Change g_e).A = (d.gl2Change g_e).a1 * X 0 + (d.gl2Change g_e).a0 at h
        rw [h]; simp only [Ar']; ring
      have hb1_ne : (d.gl2Change g_e).b1 ≠ 0 := fun h0 ↦ by
        have hb0_z : (d.gl2Change g_e).b0 = 0 := by simpa [h0] using hBr_zero
        have hD : (d.gl2Change g_e).delta0 = 0 := by simp [ParityPencilData.delta0, h0, hb0_z]
        rw [hD0'] at hD; exact mul_ne_zero (C_ne_zero.mpr hg_e) (d.delta0_ne_zero hirr hvars) hD
      -- Wronskian `(X₀ - r₁)` coefficient must vanish: `b1' ∂_k Ar' - Ar' ∂_k b1' = 0`!
      have hW_Ar : ∀ k : Fin 3, (d.gl2Change g_e).b1 * pderiv (evenSlot3 k) Ar' -
          Ar' * pderiv (evenSlot3 k) (d.gl2Change g_e).b1 = 0 := fun k ↦ by
        have h1 : (d.gl2Change g_e).wronskCoeff 1 k + C (2 * r₁) * (d.gl2Change g_e).wronskCoeff 2 k = 0 := by
          rw [hwc' 1 k, hwc' 2 k, hwc 1 k, hwc 2 k, hc1_eq]
          simp only [map_neg, map_mul, map_ofNat]; ring
        have hcalc : (d.gl2Change g_e).b1 * pderiv (evenSlot3 k) Ar' -
            Ar' * pderiv (evenSlot3 k) (d.gl2Change g_e).b1 =
            (d.gl2Change g_e).wronskCoeff 1 k + C (2 * r₁) * (d.gl2Change g_e).wronskCoeff 2 k := by
          simp only [Ar', ParityPencilData.wronskCoeff, map_add, map_mul, Derivation.leibniz,
            smul_eq_mul, pderiv_C]
          have hb0_s : (d.gl2Change g_e).b0 = -(C r₁ * (d.gl2Change g_e).b1) := by linear_combination hBr_zero
          rw [hb0_s, map_neg, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero]
          simp only [map_ofNat]; ring
        rw [hcalc]; exact h1
      have ha1'_v : (d.gl2Change g_e).a1.vars ⊆ {4, 5, 6} :=
        hsub3 _ ((vars_pderiv_subset 0 _).trans (d.gl2Change g_e).hA_vars)
          (notMem_vars_pderiv_of_deg_le_one ((d.gl2Change g_e).hA_MA 0))
      have hb1'_v : (d.gl2Change g_e).b1.vars ⊆ {4, 5, 6} :=
        hsub3 _ ((vars_pderiv_subset 0 _).trans (d.gl2Change g_e).hB_vars)
          (notMem_vars_pderiv_of_deg_le_one ((d.gl2Change g_e).hB_MA 0))
      have hAr'_v : Ar'.vars ⊆ {4, 5, 6} := by
        classical
        have ha0'_v : (d.gl2Change g_e).a0.vars ⊆ {4, 5, 6} :=
          hsub3 _ ((vars_evalVarZero_subset 0 _).trans (d.gl2Change g_e).hA_vars) (notMem_vars_evalVarZero 0 _)
        exact (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (union_subset (by simp) ha1'_v)) ha0'_v)
      obtain ⟨κ, hκ⟩ := eq_C_mul_of_wronsk_even3_eq_zero hAr'_v hb1'_v hb1_ne hW_Ar
      have hκ_ne : κ ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero, zero_mul] at hκ
        have hD : (d.gl2Change g_e).delta0 = 0 := by
          have hb0_s : (d.gl2Change g_e).b0 = -(C r₁ * (d.gl2Change g_e).b1) := by linear_combination hBr_zero
          have ha0_s : (d.gl2Change g_e).a0 = -(C r₁ * (d.gl2Change g_e).a1) := by
            simp only [Ar'] at hκ; linear_combination hκ
          simp only [ParityPencilData.delta0, hb0_s, ha0_s]; ring
        rw [hD0'] at hD; exact mul_ne_zero (C_ne_zero.mpr hg_e) (d.delta0_ne_zero hirr hvars) hD
      refine ⟨g_e, (0, κ, 1, -r₁), (d.gl2Change g_e).a1, (d.gl2Change g_e).b1,
        hg_e, by simp [gdet, hκ_ne],
        hpolyMA_pd _ 0 (d.gl2Change g_e).hA_MA,
        hpolyMA_pd _ 0 (d.gl2Change g_e).hB_MA,
        ha1'_v, hb1'_v, hb1_ne, ?_, Or.inl ?_⟩
      · refine isRelPrime_of_linear_comb hRP' ?_ (fun u _ huQ ↦ hB'_eq ▸ dvd_mul_of_dvd_right huQ _)
        intro u huP huQ; rw [hA'_eq, hκ]
        exact dvd_add (dvd_mul_of_dvd_right huP _) (dvd_mul_of_dvd_right huQ _)
      · have htoC : ∀ x : K, toRat (C x : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) x := fun _ ↦ rfl
        have hX0_ne : toRat (X 0 : MvPolynomial (Fin 8) K) - algebraMap K (RatF (Fin 8) K) r₁ ≠ 0 := fun h0 ↦ by
          have hpol : X 0 - C r₁ = (0 : MvPolynomial (Fin 8) K) :=
            toRat_injective (by simpa only [toRat_sub, toRat_zero, htoC] using h0)
          have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hpol
          have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (1 : K))) hpol
          simp at e0 e1; exact one_ne_zero (by linear_combination e1 + e0)
        have hb1r : toRat (d.gl2Change g_e).b1 ≠ 0 := toRat_ne_zero_iff.mpr hb1_ne
        simp only [ParityPencilData.Phi, hA'_eq, hB'_eq, hκ, mobRat8,
          toRat_add, toRat_sub, toRat_mul, htoC, map_zero, map_one, map_neg, zero_mul, one_mul, zero_add,
          ← sub_eq_add_neg]
        field_simp [hX0_ne, hb1r]; ring
    · -- **Subcase 3b-ii (`c 2 ≠ 0, δ ≠ 0`)**: two distinct roots `r₁ ≠ r₂` ⇒ **Multiplicative**!
      have hr12 : r₁ - r₂ ≠ 0 := by
        have h : r₁ - r₂ = δ / c 2 := by simp only [r₁, r₂]; field_simp [h2c2]; ring
        rw [h]; exact div_ne_zero hδ0 hc2
      have hAr₂_v : (C r₂ * d.a1 + d.a0).vars ⊆ {4, 5, 6} := by
        classical exact (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (union_subset (by simp) ha1_v)) ha0_v)
      have hBr₂_v : (C r₂ * d.b1 + d.b0).vars ⊆ {4, 5, 6} := by
        classical exact (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (union_subset (by simp) hb1_v)) hb0_v)
      obtain ⟨s, t, hst, hlin_r₂⟩ := hprop_pair _ _ hAr₂_v hBr₂_v (hABr_ne r₂) (hWr_root r₂ hr₂)
      have hdet_stuv : s * v - t * u ≠ 0 := by
        intro h0
        have hlin_r₂' : C u * (C r₂ * d.a1 + d.a0) + C v * (C r₂ * d.b1 + d.b0) = 0 := by
          rcases hst with hs | ht
          · apply mul_left_cancel₀ (C_ne_zero.mpr hs)
            have h1 : C s * (C u * (C r₂ * d.a1 + d.a0) + C v * (C r₂ * d.b1 + d.b0)) =
                C u * (C s * (C r₂ * d.a1 + d.a0) + C t * (C r₂ * d.b1 + d.b0)) +
                C (s * v - t * u) * (C r₂ * d.b1 + d.b0) := by simp only [map_sub, map_mul]; ring
            rw [h1, hlin_r₂, h0]; simp
          · apply mul_left_cancel₀ (C_ne_zero.mpr ht)
            have h1 : C t * (C u * (C r₂ * d.a1 + d.a0) + C v * (C r₂ * d.b1 + d.b0)) =
                C v * (C s * (C r₂ * d.a1 + d.a0) + C t * (C r₂ * d.b1 + d.b0)) -
                C (s * v - t * u) * (C r₂ * d.a1 + d.a0) := by simp only [map_sub, map_mul]; ring
            rw [h1, hlin_r₂, h0]; simp
        -- Subtracting `hlin_r₁` and `hlin_r₂'` gives `C (r₁ - r₂) * (C u * a1 + C v * b1) = 0`!
        have h1 : C u * d.a1 + C v * d.b1 = 0 := by
          apply mul_left_cancel₀ (C_ne_zero.mpr hr12)
          rw [mul_zero]; simp only [map_sub]; linear_combination hlin_r₁ - hlin_r₂'
        have hD_u : C u * d.delta0 = 0 := by
          have h : C u * d.delta0 = (C r₁ * d.b1 + d.b0) * (C u * d.a1 + C v * d.b1) -
              d.b1 * (C u * (C r₁ * d.a1 + d.a0) + C v * (C r₁ * d.b1 + d.b0)) := by
            simp only [ParityPencilData.delta0]; ring
          rw [h, h1, hlin_r₁]; ring
        have hD_v : C v * d.delta0 = 0 := by
          have h : C v * d.delta0 = d.a1 * (C u * (C r₁ * d.a1 + d.a0) + C v * (C r₁ * d.b1 + d.b0)) -
              (C r₁ * d.a1 + d.a0) * (C u * d.a1 + C v * d.b1) := by
            simp only [ParityPencilData.delta0]; ring
          rw [h, h1, hlin_r₁]; ring
        rcases huv with hu | hv
        · exact mul_ne_zero (C_ne_zero.mpr hu) (d.delta0_ne_zero hirr hvars) hD_u
        · exact mul_ne_zero (C_ne_zero.mpr hv) (d.delta0_ne_zero hirr hvars) hD_v
      let g_e : K × K × K × K := (s, t, u, v)
      have hg_e : gdet g_e ≠ 0 := hdet_stuv
      obtain ⟨hRP', hD0', -, ha1', ha0', hb1', hb0'⟩ := hgl2_props g_e hg_e
      have hAr₂_zero : C r₂ * (d.gl2Change g_e).a1 + (d.gl2Change g_e).a0 = 0 := by
        rw [ha1', ha0']; linear_combination hlin_r₂
      have hBr₁_zero : C r₁ * (d.gl2Change g_e).b1 + (d.gl2Change g_e).b0 = 0 := by
        rw [hb1', hb0']; linear_combination hlin_r₁
      have hA'_eq : (d.gl2Change g_e).A = (X 0 - C r₂) * (d.gl2Change g_e).a1 := by
        have h := eq_pderiv_mul_X_add_of_deg_le_one ((d.gl2Change g_e).hA_MA 0)
        change (d.gl2Change g_e).A = (d.gl2Change g_e).a1 * X 0 + (d.gl2Change g_e).a0 at h
        rw [h]; linear_combination hAr₂_zero
      have hB'_eq : (d.gl2Change g_e).B = (X 0 - C r₁) * (d.gl2Change g_e).b1 := by
        have h := eq_pderiv_mul_X_add_of_deg_le_one ((d.gl2Change g_e).hB_MA 0)
        change (d.gl2Change g_e).B = (d.gl2Change g_e).b1 * X 0 + (d.gl2Change g_e).b0 at h
        rw [h]; linear_combination hBr₁_zero
      have ha1_ne : (d.gl2Change g_e).a1 ≠ 0 := fun h0 ↦ by
        have ha0_z : (d.gl2Change g_e).a0 = 0 := by simpa [h0] using hAr₂_zero
        have hD : (d.gl2Change g_e).delta0 = 0 := by simp [ParityPencilData.delta0, h0, ha0_z]
        rw [hD0'] at hD; exact mul_ne_zero (C_ne_zero.mpr hg_e) (d.delta0_ne_zero hirr hvars) hD
      have hb1_ne : (d.gl2Change g_e).b1 ≠ 0 := fun h0 ↦ by
        have hb0_z : (d.gl2Change g_e).b0 = 0 := by simpa [h0] using hBr₁_zero
        have hD : (d.gl2Change g_e).delta0 = 0 := by simp [ParityPencilData.delta0, h0, hb0_z]
        rw [hD0'] at hD; exact mul_ne_zero (C_ne_zero.mpr hg_e) (d.delta0_ne_zero hirr hvars) hD
      have ha1'_v : (d.gl2Change g_e).a1.vars ⊆ {4, 5, 6} :=
        hsub3 _ ((vars_pderiv_subset 0 _).trans (d.gl2Change g_e).hA_vars)
          (notMem_vars_pderiv_of_deg_le_one ((d.gl2Change g_e).hA_MA 0))
      have hb1'_v : (d.gl2Change g_e).b1.vars ⊆ {4, 5, 6} :=
        hsub3 _ ((vars_pderiv_subset 0 _).trans (d.gl2Change g_e).hB_vars)
          (notMem_vars_pderiv_of_deg_le_one ((d.gl2Change g_e).hB_MA 0))
      refine ⟨g_e, (1, -r₂, 1, -r₁), (d.gl2Change g_e).a1, (d.gl2Change g_e).b1,
        hg_e, fun h ↦ hr12 (by simp only [gdet] at h; linear_combination -h),
        hpolyMA_pd _ 0 (d.gl2Change g_e).hA_MA,
        hpolyMA_pd _ 0 (d.gl2Change g_e).hB_MA,
        ha1'_v, hb1'_v, hb1_ne, ?_, Or.inr ⟨ha1_ne, ?_⟩⟩
      · exact isRelPrime_of_linear_comb hRP'
          (fun u huP _ ↦ hA'_eq ▸ dvd_mul_of_dvd_right huP _)
          (fun u _ huQ ↦ hB'_eq ▸ dvd_mul_of_dvd_right huQ _)
      · have htoC : ∀ x : K, toRat (C x : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) x := fun _ ↦ rfl
        simp only [ParityPencilData.Phi, hA'_eq, hB'_eq, mobRat8,
          toRat_sub, toRat_mul, htoC, map_one, map_neg, one_mul, ← sub_eq_add_neg]
        rw [mul_div_mul_comm]

end

end IntegrableSystems.CubeType.O2Direct
