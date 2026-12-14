module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16

/-!
# Lemma 56.3 with `γ ≠ 0` (O2F-80/81)

Jet tower `docs/conjectures/o2-jet-tower.md` Lemma 56.3. **`lemma56_3g`** (characteristic zero) proves
`Lemma56_3g` (stated in `CubeTypeO2ConjS1S16`): the factor `γ(X₀)X₇ + δ(X₀)` of Lemma 56.3 has
`γ ≠ 0`. The proof is that of `lemma56_3` (`CubeTypeO2ConjS1Lin56`, lane L16), whose `γ = eD(X₀)`
is nonzero; only the last line differs.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTower

noncomputable section

variable {K : Type*} [Field K]

/-- **Lemma 56.3 with `γ ≠ 0`.** -/
theorem lemma56_3g [CharZero K] : Lemma56_3g (K := K) := by
  intro R hR _ _ _ h1 E hD ⟨g, hg, hgen⟩
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hα := h1.1
  have hg' : g * E.eD ≠ 0 := mul_ne_zero hg hD
  have hpt : ∀ a, eval a (g * E.eD) ≠ 0 → eval a g ≠ 0 ∧ eval a E.eD ≠ 0 := fun a ha ↦ by
    rw [map_mul] at ha; exact ⟨left_ne_zero_of_mul ha, right_ne_zero_of_mul ha⟩
  -- the exit does not depend on `a₁, a₂`
  have wr : ∀ i : Fin 3, (∀ a, eval a g ≠ 0 → E.exitGrad a i = 0) →
      pderiv i E.eN * E.eD - E.eN * pderiv i E.eD = 0 := by
    intro i hi
    refine eq_zero_of_generic hg' fun a ha ↦ ?_
    obtain ⟨hga, hDa⟩ := hpt a ha
    have h0 := hi a hga
    rw [ExitData.exitGrad, ExitData.exitAt] at h0
    field_simp at h0
    rw [map_sub, map_mul, map_mul]
    linear_combination -h0
  obtain ⟨n1, d1⟩ := pderiv_eq_zero_of_wr E.cop (wr 1 fun a ha ↦ (hgen a ha).1)
  obtain ⟨n2, d2⟩ := pderiv_eq_zero_of_wr E.cop (wr 2 fun a ha ↦ (hgen a ha).2.1)
  set γ := rename emb036 E.eD with hγ
  set δ := rename emb036 E.eN with hδ
  set N := γ * X 7 + δ with hN
  set W := γ * R - pderiv 7 R * N with hW
  have hγv : ∀ v : Fin 8, v ≠ 0 → v ∉ γ.vars := fun v hv ↦
    notMem_vars_rename_emb036 (notMem_vars_of_pderiv_eq_zero d1)
      (notMem_vars_of_pderiv_eq_zero d2) hv
  have hδv : ∀ v : Fin 8, v ≠ 0 → v ∉ δ.vars := fun v hv ↦
    notMem_vars_rename_emb036 (notMem_vars_of_pderiv_eq_zero n1)
      (notMem_vars_of_pderiv_eq_zero n2) hv
  have hA : ∀ v, Aff v R := fun v ↦ aff_of_degreeOf_le (hR v)
  obtain ⟨hRe, hA7⟩ := (hA 7).eq
  have hWe : W = γ * (R - X 7 * pderiv 7 R) - δ * pderiv 7 R := by rw [hW, hN]; ring
  have hB7 : (7 : Fin 8) ∉ (R - X 7 * pderiv 7 R).vars := by
    rw [show R - X 7 * pderiv 7 R = zs 7 R by linear_combination hRe]
    exact notMem_vars_zs_self 7 R
  have hW7 : (7 : Fin 8) ∉ W.vars := by
    rw [hWe]
    exact notMem_vars_sub (notMem_vars_mul' (hγv 7 (by decide)) hB7)
      (notMem_vars_mul' (hδv 7 (by decide)) hA7)
  have hWaff : ∀ v : Fin 8, v ≠ 0 → v ≠ 7 → Aff v W := by
    intro v hv0 hv7
    rw [hWe]
    exact aff_sub (aff_mul_free (hγv v hv0) (aff_sub (hA v) (aff_X_mul (Ne.symm hv7)
      (aff_pderiv 7 (hA v))))) (aff_mul_free (hδv v hv0) (aff_pderiv 7 (hA v)))
  -- the jet of `W` vanishes at the generic point of `Φ`
  have hjet : ∀ a, eval a (g * E.eD) ≠ 0 →
      eval (loPt (a 0) (a 1) (a 2) (E.exitAt a)) W = 0 ∧
      (∀ k, eval (loPt (a 0) (a 1) (a 2) (E.exitAt a)) (pderiv k W) = 0) ∧
      ∀ k l, eval (loPt (a 0) (a 1) (a 2) (E.exitAt a)) (pderiv l (pderiv k W)) = 0 := by
    intro a ha
    obtain ⟨hga, hDa⟩ := hpt a ha
    obtain ⟨he1, he2, hH⟩ := hgen a hga
    exact eval_jet_of_shift_mem (shift_W_mem hR hα E d1 d2 n1 n2 a hDa he1 he2 hH)
  have hlev : ∀ F : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ F.vars →
      (∀ a, eval a (g * E.eD) ≠ 0 → eval (loPt (a 0) (a 1) (a 2) (E.exitAt a)) F = 0) →
      tauB 1 2 3 (tauB 4 5 6 F) = 0 := by
    intro F hF7 hF
    refine tauB_tauB_eq_zero_of_rename
      (eq_zero_of_generic_level hg' (notMem_three_vars_rename_levelMap hF7) E.exitAt
        fun a ha ↦ ?_)
    rw [eval_rename, ← loPt_eq_zlev]
    exact hF a ha
  have hW0 : W = 0 := eq_zero_of_jet2 hWaff (hlev W hW7 fun a ha ↦ (hjet a ha).1)
    (fun k ↦ hlev _ (notMem_vars_pderiv k hW7) fun a ha ↦ (hjet a ha).2.1 k)
    (fun k l ↦ hlev _ (notMem_vars_pderiv l (notMem_vars_pderiv k hW7))
      fun a ha ↦ (hjet a ha).2.2 k l)
  -- `N ∣ γ·R` and `N` is coprime to `γ`
  have hdvd : N ∣ γ * R := ⟨pderiv 7 R, by linear_combination hW0⟩
  have hcop : IsRelPrime γ δ :=
    (isRelPrime_rename_emb036 hD E.cop.symm (notMem_vars_of_pderiv_eq_zero d1)
      (notMem_vars_of_pderiv_eq_zero d2))
  have hNγ : IsRelPrime N γ := by
    intro d hdN hdγ
    refine hcop hdγ ?_
    have : δ = N - X 7 * γ := by rw [hN]; ring
    rw [this]
    exact dvd_sub hdN (dvd_mul_of_dvd_right hdγ _)
  have hγ0 : γ ≠ 0 := fun h0 ↦ hD (rename_injective _ emb036_injective
    (by rw [← hγ, h0, map_zero]))
  exact ⟨γ, δ, fun v hv ↦ ⟨hγv v hv, hδv v hv⟩, hγ0, hNγ.dvd_of_dvd_mul_left hdvd⟩

end

end IntegrableSystems.CubeType.O2ConjS1
