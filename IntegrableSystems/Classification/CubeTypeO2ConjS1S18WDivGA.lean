module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18WDivAlg

/-!
# Proposition 86.11, GA step: the comparison engine (O2F-86r)

Jet tower `docs/conjectures/o2-jet-tower.md` §86.6, proof of Proposition 86.11, steps (i)–(iii).

`ga_engine`: data `z` in `K(t₀, …, t₁₀)` with nonzero lower slopes; an upper cube `j` whose seven
slots are entries of an algebraically independent family `Y` (`Y ∘ φ`, `φ` injective); an upper
cube `i` on which `P = κ·f` with `f` free of `X₄, X₆`, whose slot `0` is `x₀` and whose slot `5`
is `ψ(x₀)` (slots `1, 2, 3, 5` entries `Y ∘ ρ`, `ρ` injective and avoiding `φ 0`). Then
`f(X₀ := ψ⁻¹(X₅))` vanishes, i.e. `psiClr m` kills both coefficients of `f` in `X₇`.

The proof replaces the paper's fibre argument by separation of variables: the cleared agreement
`B_i A_j = B_j A_i` of `family_cross` is a polynomial identity in the independent entries of `Y`;
the `i`-side is free of the slot-`0` entry of cube `j`, and `SolvedDep` at slot `0` forces the
pivot of cube `i` to vanish (`cross_sep`); then its constant term vanishes too.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2LevelIdeal O2ConjSInfra O2ConjS2

noncomputable section

variable {K : Type*} [Field K]

/-! ## Helpers -/

theorem aeval_congr_vars {L : Type*} [CommRing L] [Algebra K L] {σ : Type*}
    {f : MvPolynomial σ K} {v w : σ → L} (h : ∀ k ∈ f.vars, v k = w k) :
    aeval v f = aeval w f := by
  have := hom_congr_vars (f₁ := (aeval v : MvPolynomial σ K →ₐ[K] L).toRingHom)
    (f₂ := (aeval w : MvPolynomial σ K →ₐ[K] L).toRingHom) (p₁ := f) (p₂ := f)
    (RingHom.ext fun r ↦ by simp) (fun i hi _ ↦ by simp [h i hi]) rfl
  simpa using this

theorem aeval_update_seven {L : Type*} [CommRing L] [Algebra K L] {f : MvPolynomial (Fin 8) K}
    (hf : Aff 7 f) (v : Fin 8 → L) (t : L) :
    aeval (update v 7 t) f = t * aeval v (pderiv 7 f) + aeval v (zs 7 f) := by
  obtain ⟨e, h7⟩ := hf.eq
  conv_lhs => rw [e]
  rw [map_add, map_mul, aeval_X, update_self, aeval_update_eq_self_of_notMem h7,
    aeval_update_eq_self_of_notMem (notMem_vars_zs_self 7 f)]

theorem notMem_vars_rename' {σ τ : Type*} [DecidableEq τ] {e : σ → τ} {k : τ}
    (h : ∀ a, e a ≠ k) (g : MvPolynomial σ K) : k ∉ (rename e g).vars := fun hk ↦ by
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (vars_rename e g hk)
  exact h a ha

theorem rename_ne_zero' {σ τ : Type*} {e : σ → τ} (he : Injective e) {q : MvPolynomial σ K}
    (hq : q ≠ 0) : rename e q ≠ 0 := fun h ↦ hq (rename_injective e he (by rw [h, map_zero]))

/-! ## The engine -/

/-- **Comparison of a degenerate upper cube with a generic one** (Proposition 86.11, steps
(i)–(iii)). -/
theorem ga_engine [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hirr : Irreducible R)
    (hv : R.vars = univ) (hG : GenericAgree (evalP R)) {m : Fin 4 → K} (hm : mobDet m ≠ 0)
    {z : Fin 11 → RatFn (Fin 11) K} (hA : ∀ ℓ, loA R z ℓ ≠ 0) {i j : Fin 4}
    {Y : Fin 9 → RatFn (Fin 11) K} (hY : AlgebraicIndependent K Y)
    {φ ρ : Fin 8 → Fin 9} (hφ : Injective φ) (hρ : Injective ρ) (hρφ : ∀ k, ρ k ≠ φ 0)
    (hj : ∀ t, upPt R z j t = update (fun k ↦ Y (φ k)) 7 t)
    {f : MvPolynomial (Fin 8) K} (hf : f.vars ⊆ {0, 1, 2, 3, 5, 7}) (hf0 : Aff 0 f)
    (hf7 : Aff 7 f) {κ x0 : RatFn (Fin 11) K} (hκ : κ ≠ 0)
    (hi : ∀ t, aeval (upPt R z i t) R = κ * aeval (upPt R z i t) f)
    (hx : ∀ t, upPt R z i t 0 = x0)
    (hsl : ∀ t, ∀ k ∈ ({1, 2, 3, 5} : Finset (Fin 8)), upPt R z i t k = Y (ρ k))
    (hx0 : (algebraMap K _ (m 1) * Y (ρ 5) + algebraMap K _ (m 3)) * x0 =
      -(algebraMap K _ (m 0) * Y (ρ 5) + algebraMap K _ (m 2))) :
    psiClr m (zs 7 f) = 0 ∧ psiClr m (pderiv 7 f) = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set q : Fin 8 → RatFn (Fin 11) K := update (fun k ↦ Y (ρ k)) 0 x0 with hq
  have hpt : ∀ t, aeval (upPt R z i t) f = aeval (update q 7 t) f := by
    intro t
    refine aeval_congr_vars fun k hk ↦ ?_
    have hk' := hf hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk'
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hx, update_of_ne (by decide), hq, update_self]
    · rw [hsl t 1 (by decide), update_of_ne (by decide), hq, update_of_ne (by decide)]
    · rw [hsl t 2 (by decide), update_of_ne (by decide), hq, update_of_ne (by decide)]
    · rw [hsl t 3 (by decide), update_of_ne (by decide), hq, update_of_ne (by decide)]
    · rw [hsl t 5 (by decide), update_of_ne (by decide), hq, update_of_ne (by decide)]
    · rw [update_self]; rfl
  set c : RatFn (Fin 11) K := algebraMap K _ (m 1) * Y (ρ 5) + algebraMap K _ (m 3) with hcdef
  have hc : c ≠ 0 := by
    have hp : (C (m 1) * X (ρ 5) + C (m 3) : MvPolynomial (Fin 9) K) ≠ 0 := by
      intro h0
      have e0 := congrArg (MvPolynomial.eval 0) h0
      have e1 := congrArg (pderiv (ρ 5)) h0
      simp at e0 e1
      apply hm; rw [mobDet, e0, e1]; ring
    have := aeval_ne_zero_of_algInd hY hp
    simpa [hcdef] using this
  have hclr : ∀ h : MvPolynomial (Fin 8) K, Aff 0 h →
      c * aeval q h = aeval Y (rename ρ (psiClr m h)) := by
    intro h h0
    have hq5 : q 5 = Y (ρ 5) := by rw [hq, update_of_ne (by decide)]
    have hq0 : q 0 = x0 := by rw [hq, update_self]
    rw [aeval_rename, hcdef, ← hq5, ← aeval_psiClr m h0 q (by rw [hq5, hq0]; exact hx0), hq,
      aeval_update_eq_self_of_notMem (zero_notMem_psiClr m h0)]
    rfl
  set a0 := aeval q (zs 7 f)
  set a1 := aeval q (pderiv 7 f)
  have hBi : upB R z i = κ * a0 := by
    rw [upB, hi, hpt, aeval_update_seven hf7 q 0]; ring
  have hAi : upA R z i = κ * a1 := by
    rw [upA, hBi, hi, hpt, aeval_update_seven hf7 q 1]; ring
  set A' := rename φ (pderiv 7 R)
  set B' := rename φ (zs 7 R)
  have hR7 : Aff 7 R := aff_of_degreeOf_le (hR 7)
  have hBj : upB R z j = aeval Y B' := by
    rw [upB, hj, aeval_update_seven hR7, zero_mul, zero_add, aeval_rename]; rfl
  have hAj : upA R z j = aeval Y A' := by
    rw [upA, hBj, hj, aeval_update_seven hR7, aeval_rename, aeval_rename, one_mul]
    simp only [comp_def]; ring
  have hcross := family_cross hR hG hA i j
  rw [hBi, hAi, hBj, hAj] at hcross
  have e0 := hclr _ (aff_zs (show (7 : Fin 8) ≠ 0 by decide) hf0)
  have e1 := hclr _ (aff_pderiv 7 hf0)
  set g0 := rename ρ (psiClr m (zs 7 f))
  set g1 := rename ρ (psiClr m (pderiv 7 f))
  have hpoly : g0 * A' = B' * g1 := by
    refine sub_eq_zero.mp (hY.eq_zero_of_aeval_eq_zero _ ?_)
    rw [map_sub, map_mul, map_mul, ← e0, ← e1]
    refine mul_left_cancel₀ hκ ?_
    linear_combination c * hcross
  have hg1 : g1 = 0 :=
    cross_sep hR hirr hv hφ (notMem_vars_rename' hρφ _) (notMem_vars_rename' hρφ _) hpoly
  have ha1 : a1 = 0 := by
    have : c * a1 = 0 := by rw [e1, hg1, map_zero]
    exact (mul_eq_zero.mp this).resolve_left hc
  have hAj0 : aeval Y A' ≠ 0 :=
    aeval_ne_zero_of_algInd hY (rename_ne_zero' hφ (pderiv_seven_ne_zero hR hv))
  have ha0 : a0 = 0 := by
    rw [ha1, mul_zero, mul_zero] at hcross
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_right hAj0)).resolve_left hκ
  have hg0 : g0 = 0 := by
    refine hY.eq_zero_of_aeval_eq_zero _ ?_
    calc aeval Y g0 = c * a0 := e0.symm
      _ = 0 := by rw [ha0, mul_zero]
  exact ⟨rename_injective ρ hρ (by rw [map_zero]; exact hg0),
    rename_injective ρ hρ (by rw [map_zero]; exact hg1)⟩

/-- The engine's conclusion as a divisibility: `N(X₀, X₅) ∣ f`. -/
theorem dvd_of_psiClr7 {m : Fin 4 → K} (hm : mobDet m ≠ 0) {f : MvPolynomial (Fin 8) K}
    (hf0 : Aff 0 f) (hf7 : Aff 7 f) (h : psiClr m (zs 7 f) = 0 ∧ psiClr m (pderiv 7 f) = 0) :
    nX0 m 5 ∣ f := by
  rw [hf7.eq.1]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_of_psiClr hm (aff_pderiv 7 hf0) h.2) _)
    (dvd_of_psiClr hm (aff_zs (show (7 : Fin 8) ≠ 0 by decide) hf0) h.1)

/-! ## Independence of a triangular table -/

/-- Algebraic independence of nine rational functions `Nₖ/Dₖ` in triangular position: the pivot
`jₖ` of entry `k` does not occur (`Sᵢ` bounds the variables) in the later entries. -/
theorem algInd9 [CharZero K] (N D : Fin 9 → MvPolynomial (Fin 11) K) (j : Fin 9 → Fin 11)
    (S : Fin 9 → Finset (Fin 11)) (hS : ∀ i, (N i).vars ⊆ S i ∧ (D i).vars ⊆ S i)
    (hjS : ∀ k i, k < i → j k ∉ S i) (hD : ∀ k, D k ≠ 0)
    (hself : ∀ k, D k * pderiv (j k) (N k) ≠ N k * pderiv (j k) (D k)) :
    AlgebraicIndependent K fun k ↦ ratio (N k) (D k) := by
  refine algebraicIndependent_ratio N D j hD hself fun k i hki ↦ ?_
  rw [pderiv_eq_zero_of_notMem_vars fun h ↦ hjS k i hki ((hS i).1 h),
    pderiv_eq_zero_of_notMem_vars fun h ↦ hjS k i hki ((hS i).2 h), mul_zero, mul_zero]

theorem vars_rename_sub {φ : Fin 8 → Fin 11} {S : Finset (Fin 11)} (h : ∀ a, φ a ∈ S)
    (g : MvPolynomial (Fin 8) K) : (rename φ g).vars ⊆ S := fun x hx ↦ by
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (vars_rename φ g hx)
  exact h a

theorem vars_lin_sub (a b : K) (k : Fin 11) :
    (C a + C b * X k : MvPolynomial (Fin 11) K).vars ⊆ {k} := by
  intro x hx
  rcases Finset.mem_union.mp (vars_add_subset _ _ hx) with h | h
  · rw [vars_C] at h; simp at h
  · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
    · rw [vars_C] at h'; simp at h'
    · rwa [vars_X] at h'

theorem psi_self {m : Fin 4 → K} (hm : mobDet m ≠ 0) (k : Fin 11) :
    (C (m 0) + C (m 1) * X k : MvPolynomial (Fin 11) K) * pderiv k (-(C (m 2) + C (m 3) * X k)) ≠
      -(C (m 2) + C (m 3) * X k) * pderiv k (C (m 0) + C (m 1) * X k) := by
  intro h
  have e := congrArg (MvPolynomial.eval 0) h
  simp [pderiv_X] at e
  apply hm; rw [mobDet]; linear_combination e

theorem lin_ne_zero' {m : Fin 4 → K} (hm : mobDet m ≠ 0) (k : Fin 11) :
    (C (m 0) + C (m 1) * X k : MvPolynomial (Fin 11) K) ≠ 0 := by
  intro h0
  have e0 := congrArg (MvPolynomial.eval 0) h0
  have e1 := congrArg (pderiv k) h0
  simp [pderiv_X] at e0 e1
  apply hm; rw [mobDet, e0, e1]; ring

theorem var_self (k : Fin 11) :
    (1 : MvPolynomial (Fin 11) K) * pderiv k (X k) ≠ X k * pderiv k 1 := by
  simp [pderiv_X]

theorem ratio_X (k : Fin 11) : ratio (X k : MvPolynomial (Fin 11) K) 1 = xvar k := by
  simp [ratio, xvar]

theorem psi_xv_eq_ratio (m : Fin 4 → K) (k : Fin 11) :
    -(algebraMap K (RatFn (Fin 11) K) (m 2) + algebraMap K _ (m 3) * xvar k) /
      (algebraMap K _ (m 0) + algebraMap K _ (m 1) * xvar k) =
      ratio (-(C (m 2) + C (m 3) * X k)) (C (m 0) + C (m 1) * X k) := by
  simp [ratio, xvar, IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (RatFn (Fin 11) K)]

theorem gam_xv_ne_zero {m : Fin 4 → K} (hm : mobDet m ≠ 0) (k : Fin 11) :
    algebraMap K (RatFn (Fin 11) K) (m 0) + algebraMap K _ (m 1) * xvar k ≠ 0 := by
  have := algebraMap_rat_ne_zero (lin_ne_zero' hm k)
  simpa [xvar, IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (RatFn (Fin 11) K)]
    using this

theorem psi_rel {m : Fin 4 → K} (hm : mobDet m ≠ 0) (k : Fin 11) :
    (algebraMap K (RatFn (Fin 11) K) (m 1) *
        (-(algebraMap K _ (m 2) + algebraMap K _ (m 3) * xvar k) /
          (algebraMap K _ (m 0) + algebraMap K _ (m 1) * xvar k)) + algebraMap K _ (m 3)) * xvar k =
      -(algebraMap K _ (m 0) * (-(algebraMap K _ (m 2) + algebraMap K _ (m 3) * xvar k) /
          (algebraMap K _ (m 0) + algebraMap K _ (m 1) * xvar k)) + algebraMap K _ (m 2)) := by
  have h := gam_xv_ne_zero hm k
  field_simp
  ring

end

end IntegrableSystems.CubeType.O2ConjS1
