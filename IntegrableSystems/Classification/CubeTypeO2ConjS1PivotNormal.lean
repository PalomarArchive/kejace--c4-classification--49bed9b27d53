module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1LemmaA

/-!
# S1 sub-case (A): the pivot normalisation (ticket O2F-69, `PivotNormal`)

Jet tower `docs/conjectures/o2-jet-tower.md` Proposition 24.2 (A) and Lemma 39.1 (1), (2).

* `lgrad_eq_zero_of_rename_piOne`: if `R` vanishes on `Π₁ = {X₁ = X₂ = X₃}`, then `H ≡ 0`
  (Lemma 39.1 (1)); so in sub-case (A) the rule does not vanish on `Π₁`.
* `fixedExit_of_fixedExit_inv`: a fixed exit of the inverted rule `x ↦ 1/x` is a fixed exit of the
  rule (the inversion swaps `lg0` and `lg1` up to a nonzero factor). With `lgrad_eq_zero_of_inv`
  (O2F-65) the inversion preserves sub-case (A).
* `rename_piOne_pderiv_seven_inv`: if the upper pivot `∂₇R` vanishes on `Π₁` and `R` does not,
  the upper pivot of the inverted rule does not vanish there (it is the `X₇`-free part of `R`
  at `1/x`).
* **`pivotNormal`** (characteristic zero): `PivotNormal`. The paper uses "a generic common Möbius
  map"; the identity or the inversion suffices, and `GoodRule` transports along it without a
  witness (`goodRule_cubePull_const_of_gdet`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS

noncomputable section

variable {K : Type*} [Field K]

theorem levelMap_comp_piOne : levelMap ∘ piOne = levelMap := by
  funext v; fin_cases v <;> rfl

/-- `∂_v` commutes with the restriction to `Π₁` for `v ∈ {0, 4, 5, 6, 7}`. -/
theorem pderiv_rename_piOne (R : MvPolynomial (Fin 8) K) {v : Fin 8} (hv0 : piOne v = v)
    (hv : ∀ i : Fin 8, piOne i = v → i = v) :
    pderiv v (rename piOne R) = rename piOne (pderiv v R) := by
  rw [pderiv_rename_sum, Finset.sum_eq_single v]
  · simp [hv0]
  · intro b _ hb
    simp only [ite_eq_right_iff]
    exact fun h ↦ absurd (hv b h) hb
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Lemma 39.1 (1)**: a rule vanishing on `Π₁` has `H ≡ 0`. -/
theorem lgrad_eq_zero_of_rename_piOne {R : MvPolynomial (Fin 8) K} (h : rename piOne R = 0)
    {v : Fin 8} (hv0 : piOne v = v) (hv : ∀ i : Fin 8, piOne i = v → i = v) : lgrad R v = 0 := by
  unfold lgrad
  rw [← levelMap_comp_piOne, ← rename_rename, ← pderiv_rename_piOne R hv0 hv, h, map_zero,
    map_zero]

theorem subC_of_rename_piOne {R : MvPolynomial (Fin 8) K} (h : rename piOne R = 0) : SubC R :=
  ⟨lgrad_eq_zero_of_rename_piOne h rfl (by decide), lgrad_eq_zero_of_rename_piOne h rfl (by decide)⟩

/-! ## The inversion and the fixed exit -/

/-- `lgrad = lg0 + y·lg1` at a level point. -/
theorem eval_lgrad_zlev {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (v : Fin 8) (u : Fin 3 → K)
    (s : K) : eval (zlev u s) (lgrad R v) =
      eval (zlev u 0) (lg0 R v) + s * eval (zlev u 0) (lg1 R v) := by
  obtain ⟨L0, L1, h⟩ := exists_split hR v
  rw [lg0_eq h, lg1_eq h, h, map_add, map_mul, eval_X, eval_rename, eval_rename, eval_rename,
    eval_rename, zlev_comp_castSucc, zlev_comp_castSucc]
  rfl

/-- `lg0`, `lg1` do not involve `y`. -/
theorem eval_lg0_eq {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (v : Fin 8) (z : Fin 4 → K) :
    eval z (lg0 R v) = eval (zlev (z ∘ Fin.castSucc) 0) (lg0 R v) := by
  obtain ⟨L0, L1, h⟩ := exists_split hR v
  rw [lg0_eq h, eval_rename, eval_rename, zlev_comp_castSucc]

theorem eval_lg1_eq {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (v : Fin 8) (z : Fin 4 → K) :
    eval z (lg1 R v) = eval (zlev (z ∘ Fin.castSucc) 0) (lg1 R v) := by
  obtain ⟨L0, L1, h⟩ := exists_split hR v
  rw [lg1_eq h, eval_rename, eval_rename, zlev_comp_castSucc]

theorem zlev_inv (u : Fin 3 → K) (s : K) :
    (fun i ↦ (zlev u s i)⁻¹) = zlev (fun i ↦ (u i)⁻¹) s⁻¹ := by
  funext i; fin_cases i <;> rfl

/-- **The inversion on the transverse gradient**: up to a nonzero factor `m`, the gradient of the
inverted rule at `(u, s)` is `s·lg0 + lg1` of the rule at `u⁻¹`. -/
theorem eval_lgrad_inv_swap [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hα : TypeAlpha R) {v : Fin 8} (hv : v ≠ 7) {u : Fin 3 → K} (hu : ∀ i, u i ≠ 0) :
    ∃ m : K, m ≠ 0 ∧ ∀ s : K, s ≠ 0 →
      eval (zlev u s) (lgrad (cubePull R (fun _ ↦ invG)) v) =
        m * (s * eval (zlev (fun i ↦ (u i)⁻¹) 0) (lg0 R v) +
          eval (zlev (fun i ↦ (u i)⁻¹) 0) (lg1 R v)) := by
  have h7 : (7 : Fin 8) ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hv.symm, Finset.mem_univ _⟩
  have hp : ∀ t : K, ∏ k ∈ Finset.univ.erase v, zlev u t (levelMap k) =
      t * ∏ k ∈ (Finset.univ.erase v).erase 7, zlev u 1 (levelMap k) := fun t ↦ by
    rw [← Finset.mul_prod_erase _ _ h7]
    congr 1
    exact Finset.prod_congr rfl fun k hk ↦
      zlev_eq_of_ne _ _ (levelMap_ne_three k (Finset.ne_of_mem_erase hk))
  have hv3 : levelMap v ≠ 3 := levelMap_ne_three v hv
  refine ⟨-(∏ k ∈ (Finset.univ.erase v).erase 7, zlev u 1 (levelMap k)) *
      (zlev u 1 (levelMap v))⁻¹, ?_, fun s hs ↦ ?_⟩
  · refine mul_ne_zero (neg_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ ↦
      zlev_ne_zero hu one_ne_zero _)) (inv_ne_zero (zlev_ne_zero hu one_ne_zero _))
  rw [eval_lgrad_cubePull_inv hR hα v _ (zlev_ne_zero hu hs), zlev_inv, eval_lgrad_zlev hR,
    hp s, zlev_eq_of_ne s 1 hv3]
  field_simp

/-- **A fixed exit of the inverted rule is a fixed exit of the rule.** -/
theorem fixedExit_of_fixedExit_inv [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hα : TypeAlpha R) (h : FixedExit (cubePull R (fun _ ↦ invG))) : FixedExit R := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set R' := cubePull R (fun _ ↦ invG)
  have hR' : PolyMA R' := polyMA_cubePull R _
  intro v hv w hw
  have hv7 : v ≠ 7 := by rintro rfl; revert hv; decide
  have hw7 : w ≠ 7 := by rintro rfl; revert hw; decide
  have hvw := h v hv w hw
  rw [← sub_eq_zero]
  refine eq_zero_of_eval_zero_nonzero fun z hz ↦ ?_
  set u : Fin 3 → K := fun i ↦ (z (Fin.castSucc i))⁻¹
  have hu : ∀ i, u i ≠ 0 := fun i ↦ inv_ne_zero (hz _)
  have hui : (fun i ↦ (u i)⁻¹) = z ∘ Fin.castSucc := by funext i; simp [u]
  -- the coefficients of the inverted rule at `u`
  have coef : ∀ x : Fin 8, x ≠ 7 → ∃ m : K, m ≠ 0 ∧
      eval (zlev u 0) (lg0 R' x) = m * eval z (lg1 R x) ∧
      eval (zlev u 0) (lg1 R' x) = m * eval z (lg0 R x) := fun x hx ↦ by
    obtain ⟨m, hm, hs⟩ := eval_lgrad_inv_swap hR hα hx hu
    refine ⟨m, hm, ?_⟩
    have e1 := hs 1 one_ne_zero
    have e2 := hs 2 two_ne_zero
    rw [eval_lgrad_zlev hR', hui] at e1 e2
    rw [eval_lg0_eq hR x z, eval_lg1_eq hR x z]
    constructor
    · linear_combination 2 * e1 - e2
    · linear_combination e2 - e1
  obtain ⟨mv, hmv, av, bv⟩ := coef v hv7
  obtain ⟨mw, hmw, aw, bw⟩ := coef w hw7
  have := congrArg (eval (zlev u 0)) hvw
  simp only [map_mul, av, bv, aw, bw] at this
  have hne : mv * mw ≠ 0 := mul_ne_zero hmv hmw
  rw [map_sub, map_mul, map_mul]
  refine (mul_eq_zero.mp (?_ : mv * mw * _ = 0)).resolve_left hne
  linear_combination -this

/-- **The inversion makes the upper pivot on `Π₁` nonzero** when the rule does not vanish there. -/
theorem rename_piOne_pderiv_seven_inv [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hR0 : rename piOne R ≠ 0) (h7 : rename piOne (pderiv 7 R) = 0) :
    rename piOne (pderiv 7 (cubePull R (fun _ ↦ invG))) ≠ 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  intro h
  apply hR0
  have hB : rename piOne (R - X 7 * pderiv 7 R) = 0 := by
    refine eq_zero_of_eval_zero_nonzero fun w hw ↦ ?_
    set x : Fin 8 → K := fun k ↦ (w (piOne k))⁻¹
    have hx : ∀ k, x k ≠ 0 := fun k ↦ inv_ne_zero (hw _)
    have e := eval_pderiv_cubePull_inv hR 7 x hx
    have h0 : eval x (pderiv 7 (cubePull R (fun _ ↦ invG))) = 0 := by
      have := congrArg (eval (fun k ↦ (w k)⁻¹)) h
      rwa [eval_rename, map_zero] at this
    rw [h0] at e
    have hxi : (fun k ↦ (x k)⁻¹) = w ∘ piOne := by funext k; simp [x]
    rw [hxi] at e
    have hne : ∏ k ∈ Finset.univ.erase (7 : Fin 8), x k ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ hx k
    rw [eval_rename]
    exact ((mul_eq_zero.mp e.symm).resolve_left hne)
  have : R = (R - X 7 * pderiv 7 R) + X 7 * pderiv 7 R := by ring
  rw [this, map_add, map_mul, hB, h7, rename_X]
  simp

/-- **Pivot normalisation** (Prop 24.2 (A), Lemma 39.1 (2)), characteristic zero. -/
theorem pivotNormal [CharZero K] : PivotNormal (K := K) := by
  intro R hP hI hV hG hO hA
  by_cases h7 : rename piOne (pderiv 7 R) = 0
  · have hR0 : rename piOne R ≠ 0 := fun h ↦ hA.2 (subC_of_rename_piOne h)
    have hgood := O2ConjSInfra.goodRule_cubePull_const_of_gdet (K := K)
      (⟨hP, hI, hV, hG⟩ : O2ConjS2.GoodRule R) gdet_invG
    obtain ⟨hP', hI', hV', hG'⟩ := hgood
    refine ⟨cubePull R (fun _ ↦ invG), hP', hI', hV', hG',
      ⟨(O2ConjSInfra.typeAlpha_cubePull_const_iff hP gdet_invG).mpr hO.1, fun h ↦ hO.2
        ((O2ConjSInfra.inW2_cubePull_const_iff hP gdet_invG).mp h)⟩, ⟨fun h ↦ hA.1
        (fixedExit_of_fixedExit_inv hP hO.1 h), fun ⟨h4, h5⟩ ↦ hA.2
        ⟨lgrad_eq_zero_of_inv hP hO.1 h4, lgrad_eq_zero_of_inv hP hO.1 h5⟩⟩,
      rename_piOne_pderiv_seven_inv hP hR0 h7⟩
  · exact ⟨R, hP, hI, hV, hG, hO, hA, h7⟩

/-- `S1NoA` from Theorem 40 alone (characteristic zero). -/
theorem s1NoA_of_thm40 [CharZero K] (h40 : Thm40 (K := K)) : S1NoA (K := K) :=
  s1NoA_of pivotNormal h40

end

end IntegrableSystems.CubeType.O2ConjS1
