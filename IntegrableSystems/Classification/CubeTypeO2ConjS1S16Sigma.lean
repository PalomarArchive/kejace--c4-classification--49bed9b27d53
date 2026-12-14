module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Sigma
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16

/-!
# S1.6 / S1.7: direction reversal `σ₂ = Symmetry.gen 2` (`1 ↔ 3, 4 ↔ 6`)

Transports `S16Setting`, `ExitData.E4`, `ZLo`, `ZUp`, `lowJet`, `upJet`, `lamLin`, `LowLin`,
`L563Hyp`, `T631Hyp`, and `LinFactor` under the involution `σ₂ = Symmetry.gen 2`.

This reduces mirror branches (`Prop64_3Wm`, `Prop64_4K` at `s = 6`, `Prop63_2Sing` part 2,
`Prop63_3Sing` part 2) to their primary counterparts.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

local notation "σ₂" => Symmetry.gen 2

theorem gen_two_vals :
    σ₂ (0 : Fin 8) = 0 ∧ σ₂ 1 = 3 ∧ σ₂ 2 = 2 ∧ σ₂ 3 = 1 ∧
    σ₂ 4 = 6 ∧ σ₂ 5 = 5 ∧ σ₂ 6 = 4 ∧ σ₂ 7 = 7 := by
  decide

theorem loPt_comp_gen_two (a0 a1 a2 y : K) :
    loPt a0 a1 a2 y ∘ (σ₂ : Fin 8 → Fin 8) = loPt a0 a1 a2 y := by
  funext k; fin_cases k <;> rfl

theorem shiftAlg_rename_gen_two (a0 a1 a2 y : K) (P : MvPolynomial (Fin 8) K) :
    shiftAlg (loPt a0 a1 a2 y) (rename σ₂ P) = rename σ₂ (shiftAlg (loPt a0 a1 a2 y) P) := by
  have h : ((shiftAlg (loPt a0 a1 a2 y)).comp (rename σ₂) : MvPolynomial (Fin 8) K →ₐ[K] _) =
      (rename σ₂).comp (shiftAlg (loPt a0 a1 a2 y)) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, rename_X, shiftAlg_X, map_add, rename_C]
    have hk : loPt a0 a1 a2 y (σ₂ k) = loPt a0 a1 a2 y k :=
      congrFun (loPt_comp_gen_two a0 a1 a2 y) k
    rw [hk]
  exact AlgHom.congr_fun h P

theorem homogeneousComponent_rename_equiv {σ : Type*} (e : σ ≃ σ) (n : ℕ)
    (P : MvPolynomial σ K) :
    homogeneousComponent n (rename e P) = rename e (homogeneousComponent n P) := by
  have hmon : ∀ (m : σ →₀ ℕ) (a : K),
      homogeneousComponent n (monomial m a) =
        if m.degree = n then monomial m a else 0 := by
    classical
    intro m a; ext d
    rw [coeff_homogeneousComponent]
    by_cases hmd : m = d
    · subst hmd; split_ifs <;> simp [coeff_monomial]
    · split_ifs <;> simp [coeff_monomial, hmd]
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [rename_monomial, hmon, hmon]
    have hdeg : (Finsupp.mapDomain e m).degree = m.degree := by
      rw [Finsupp.degree_apply, Finsupp.degree_apply]
      exact Finsupp.sum_mapDomain_index (h := fun _ k ↦ k) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    rw [hdeg]
    split_ifs
    · rw [rename_monomial]
    · rw [map_zero]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq]

theorem ExitData.sigma_exitAt {R : MvPolynomial (Fin 8) K} (E : ExitData R) (a : Fin 3 → K) :
    E.sigma.exitAt a = E.exitAt a := rfl

theorem ExitData.sigma_upA {R : MvPolynomial (Fin 8) K} (E : ExitData R) (a : Fin 3 → K) :
    E.sigma.upA a = E.upA a := rfl

theorem ExitData.sigma_exitGrad {R : MvPolynomial (Fin 8) K} (E : ExitData R) (a : Fin 3 → K) :
    E.sigma.exitGrad a = E.exitGrad a := rfl

theorem ExitData.sigma_ZLo {R : MvPolynomial (Fin 8) K} (E : ExitData R) (v : Fin 8) :
    E.sigma.ZLo v ↔ E.ZLo (σ₂ v) := Iff.rfl

theorem ExitData.sigma_ZUp {R : MvPolynomial (Fin 8) K} (E : ExitData R) (v : Fin 8) :
    E.sigma.ZUp v ↔ E.ZUp (σ₂ v) := Iff.rfl

theorem ExitData.sigma_E4 {R : MvPolynomial (Fin 8) K} {E : ExitData R} (h : E.E4) :
    E.sigma.E4 := by
  intro v hv
  have hv' : σ₂ v ∈ ({1, 2, 3} : Finset (Fin 8)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> decide
  exact h (σ₂ v) hv'

/-- `σ₂` preserves `S16Setting`. -/
theorem S16Setting.sigma {R : MvPolynomial (Fin 8) K} {E : ExitData R} (hS : S16Setting R E) :
    S16Setting (rename σ₂ R) E.sigma := by
  have hα : TypeAlpha R := hS.ord.1
  have hα' := typeAlpha_rename_gen_two hα
  have hma' : PolyMA (rename σ₂ R) := polyMA_rename_gen_two hS.ma
  refine ⟨hma', irreducible_rename_gen_two hS.irr, ?_, genericAgree_rename_gen_two hS.ga,
    ⟨hα', ?_⟩, ?_, hS.eD, ?_⟩
  · ext j
    simp only [Finset.mem_univ, iff_true]
    rw [mem_vars_rename_gen_two_iff, hS.full]; exact Finset.mem_univ _
  · rw [inW2_iff_lgrad hma' hα']
    intro hall
    refine hS.ord.2 ((inW2_iff_lgrad hS.ma hα).mpr fun v ↦ ?_)
    have := hall (σ₂ v)
    rwa [lgrad_rename_gen_two, gen_two_apply_apply] at this
  · rintro ⟨h4, h5⟩
    rw [lgrad_rename_gen_two] at h4 h5
    refine hS.notC ⟨?_, h5⟩
    have e := lgrad_sum_two hα
    have h6 : lgrad R 6 = 0 := h4
    have h5' : lgrad R 5 = 0 := h5
    rw [h5', h6, add_zero, add_zero] at e
    exact e
  · intro hall
    refine hS.zup fun v hv ↦ ?_
    have hv' : σ₂ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have := hall (σ₂ v) hv'
    rwa [ExitData.sigma_ZUp, gen_two_apply_apply] at this

theorem lowJet_sigma [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (E : ExitData R)
    (a : Fin 3 → K) :
    lowJet (rename σ₂ R) E.sigma a = rename σ₂ (lowJet R E a) := by
  rw [lowJet, lowJet, ExitData.sigma_exitAt,
    trAt_eq_shiftAlg (polyMA_rename_gen_two hR), trAt_eq_shiftAlg hR,
    shiftAlg_rename_gen_two, homogeneousComponent_rename_equiv]

theorem upJet_sigma [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (E : ExitData R)
    (a : Fin 3 → K) :
    upJet (rename σ₂ R) E.sigma a = rename σ₂ (upJet R E a) := by
  rw [upJet, upJet, ExitData.sigma_exitAt, ExitData.sigma_upA, ExitData.sigma_exitAt,
    trAt_eq_shiftAlg (polyMA_rename_gen_two hR), trAt_eq_shiftAlg hR,
    shiftAlg_rename_gen_two, homogeneousComponent_rename_equiv]

theorem lamLin_sigma {R : MvPolynomial (Fin 8) K} {E : ExitData R} (hD : E.eD ≠ 0)
    (hα : TypeAlpha R) (a : Fin 3 → K) :
    lamLin (E.sigma.lamAt a) = rename σ₂ (lamLin (E.lamAt a)) := by
  have h1 := E.lam_sum_one hD hα
  have h2 := E.lam_sum_two hD hα
  have e3 : eval a (E.lam 3) = -eval a (E.lam 1) - eval a (E.lam 2) := by
    have := congrArg (eval a) h1; simp at this; linear_combination this
  have e6 : eval a (E.lam 6) = -eval a (E.lam 4) - eval a (E.lam 5) := by
    have := congrArg (eval a) h2; simp at this; linear_combination this
  simp only [lamLin, ExitData.lamAt, ExitData.sigma, Matrix.cons_val,
    map_add, map_sub, map_mul, rename_C, rename_X]
  rw [gen_two_vals.2.1, gen_two_vals.2.2.1, gen_two_vals.2.2.2.1,
    gen_two_vals.2.2.2.2.1, gen_two_vals.2.2.2.2.2.1, gen_two_vals.2.2.2.2.2.2.1, e3, e6]
  simp only [mul_neg, mul_sub, map_neg, map_sub]
  ring

theorem rename_gen_two_invol (P : MvPolynomial (Fin 8) K) :
    rename σ₂ (rename σ₂ P) = P := by
  rw [rename_rename]
  have h : (σ₂ : Fin 8 → Fin 8) ∘ σ₂ = id := funext gen_two_apply_apply
  rw [h, rename_id_apply]

theorem linFactor_of_sigma {R : MvPolynomial (Fin 8) K} {S : Finset (Fin 8)}
    (h : LinFactor (rename σ₂ R) S) : LinFactor R (S.image σ₂) := by
  obtain ⟨γ, δ, hv, hγ, ⟨Q, hQ⟩⟩ := h
  refine ⟨rename σ₂ γ, rename σ₂ δ, fun v hvS ↦ ?_, ?_, ⟨rename σ₂ Q, ?_⟩⟩
  · have hv' : σ₂ v ∉ S := fun hm ↦ hvS (Finset.mem_image.mpr ⟨σ₂ v, hm, gen_two_apply_apply v⟩)
    obtain ⟨h1, h2⟩ := hv (σ₂ v) hv'
    constructor <;> intro hm
    · exact h1 ((mem_vars_rename_gen_two_iff _ _).mp hm)
    · exact h2 ((mem_vars_rename_gen_two_iff _ _).mp hm)
  · intro h0
    exact hγ (by rw [← rename_gen_two_invol γ, h0, map_zero])
  · have := congrArg (rename σ₂) hQ
    rw [rename_gen_two_invol, map_mul, map_add, map_mul, rename_X, gen_two_vals.2.2.2.2.2.2.2] at this
    exact this

theorem LowLin.sigma [Infinite K] {R : MvPolynomial (Fin 8) K} {E : ExitData R} (hS : S16Setting R E)
    (hL : LowLin R E) : LowLin (rename σ₂ R) E.sigma := by
  refine generic3_imp (fun a ⟨ℓ, hℓ, hj⟩ ↦ ⟨rename σ₂ ℓ, ?_, ?_⟩) hL
  · exact (totalDegree_rename_le _ ℓ).trans hℓ
  · rw [lowJet_sigma hS.ma, hj, map_mul, lamLin_sigma hS.eD hS.ord.1]

theorem L563Hyp.of_sigma [Infinite K] {R : MvPolynomial (Fin 8) K} {E : ExitData R} (hS : S16Setting R E)
    (h : L563Hyp (rename σ₂ R) E.sigma) : L563Hyp R E := by
  refine generic3_imp (fun a ⟨h1, h2, hj⟩ ↦ ⟨h1, h2, ?_⟩) h
  have hb0 : ∀ (l : Fin 4 → K) (e : Fin 3 → K), e 1 = 0 → e 2 = 0 →
      bRule l e 0 = lamLin l * (X 7 - C (e 0) * X 0) := fun l e he1 he2 ↦ by
    simp [bRule, lamLin, he1, he2]; ring
  have hj' : lowJet (rename σ₂ R) E.sigma a =
      lamLin (E.sigma.lamAt a) * (X 7 - C (E.sigma.exitGrad a 0) * X 0) :=
    hj.trans (hb0 _ _ h1 h2)
  rw [lowJet_sigma hS.ma, lamLin_sigma hS.eD hS.ord.1, ExitData.sigma_exitGrad] at hj'
  have hEq : rename σ₂ (lowJet R E a) =
      rename σ₂ (lamLin (E.lamAt a) * (X 7 - C (E.exitGrad a 0) * X 0)) := by
    rw [hj', map_mul, map_sub, map_mul, rename_C, rename_X, rename_X,
      gen_two_vals.1, gen_two_vals.2.2.2.2.2.2.2]
  have hlow := rename_injective _ (Equiv.injective σ₂) hEq
  rw [hlow, hb0 (E.lamAt a) (E.exitGrad a) h1 h2]

theorem T631Hyp.of_sigma [Infinite K] {R : MvPolynomial (Fin 8) K} {E : ExitData R} (hS : S16Setting R E)
    {s : Fin 8} (h : T631Hyp (rename σ₂ R) E.sigma s) : T631Hyp R E (σ₂ s) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨h0, h1, h2, h3, h4, generic3_imp (fun a hj ↦ ?_) h5⟩
  rw [lowJet_sigma hS.ma, lamLin_sigma hS.eD hS.ord.1, ExitData.sigma_exitGrad] at hj
  have hEq : rename σ₂ (lowJet R E a) =
      rename σ₂ ((X 7 - C (E.exitGrad a 2) * X (σ₂ s)) * lamLin (E.lamAt a)) := by
    rw [hj, map_mul, map_sub, map_mul, rename_C, rename_X, rename_X,
      gen_two_vals.2.2.2.2.2.2.2, gen_two_apply_apply]
  exact rename_injective _ (Equiv.injective σ₂) hEq

end

end IntegrableSystems.CubeType.O2ConjS1
