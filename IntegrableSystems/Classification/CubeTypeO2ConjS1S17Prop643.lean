module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16Sigma
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17Q3
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17Prop644
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17Q6
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17P1
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17Prop582
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18WForm

/-!
# S1.7, Proposition 64.3 (`Prop64_3W`, `Prop64_3Wm`) and assembly `s1_7_of_thm55` (O2F-82)

Jet tower `docs/conjectures/o2-jet-tower.md` §64, Proposition 64.3 and Theorem 64.5.

Proves:
* **`prop64_3W`** (`Prop64_3W`): in `E₄` with `4 ∈ Z_up`, `e = e(a₀, a₁)`, `∂₁e ≢ 0`, and
  `R_a = λ_a · (X₇ − ∂₀e · X₀ − ∂₁e · X₃)`, we have `LinFactor R {0, 3}`.
* **`prop64_3Wm`** (`Prop64_3Wm`): mirror (`6 ∈ Z_up`, `X₁`, `LinFactor R {0, 1}`) via `σ₂ = Symmetry.gen 2`.
* **`s1_7_of_thm55`**: full `S1_7` conditional only on `Thm55Excl` (combining `prop58_1`, `prop64_2`,
  `prop58_2R`, `prop64_3W`, `prop64_3Wm`, `prop64_4K`, `thm63_1`, `s1_7_of_steps4`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open Finset MvPolynomial
open IntegrableSystems.CubeType.O2ConjSInfra O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

local notation "M8" => idealOfVars (Fin 8) K
local notation "PC" => (PowerSeries.C : K →+* PowerSeries K)
local notation "PX" => (PowerSeries.X : PowerSeries K)
local notation "PCC" => (PowerSeries.constantCoeff : PowerSeries K →+* K)
local notation "σ₂" => Symmetry.gen 2

/-! ## Embedding `(a₀, a₁) ↦ (X₀, X₃)` and W-form for Proposition 64.3 -/

section WForm643

/-- Embedding `Fin 3 → Fin 8` sending `(a₀, a₁, a₂) ↦ (X₀, X₃, X₄)` (used for `e(a₀, a₁)`). -/
private def emb03 : Fin 3 → Fin 8 := ![0, 3, 4]

private theorem emb03_inj : Function.Injective emb03 := by decide

private theorem loPt_comp_emb03 (a : Fin 3 → K) (y : K) :
    O2MainConditional.loPt (a 0) (a 1) (a 2) y ∘ emb03 = a := by
  funext i; fin_cases i <;> rfl

private theorem eval_loPt_rename_emb03 (a : Fin 3 → K) (y : K) (q : MvPolynomial (Fin 3) K) :
    eval (O2MainConditional.loPt (a 0) (a 1) (a 2) y) (rename emb03 q) = eval a q := by
  rw [eval_rename, loPt_comp_emb03]

private theorem notMem_vars_rename_emb03 {q : MvPolynomial (Fin 3) K} (h2 : (2 : Fin 3) ∉ q.vars)
    {v : Fin 8} (hv0 : v ≠ 0) (hv3 : v ≠ 3) : v ∉ (rename emb03 q).vars := by
  intro h
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ h)
  fin_cases i
  · exact hv0 rfl
  · exact hv3 rfl
  · exact h2 hi

private theorem pderiv_rename_emb03 {q : MvPolynomial (Fin 3) K} (h2 : pderiv 2 q = 0) (u : Fin 8) :
    pderiv u (rename emb03 q) =
      if u = 0 then rename emb03 (pderiv 0 q)
      else if u = 3 then rename emb03 (pderiv 1 q) else 0 := by
  rw [pderiv_rename_sum, Fin.sum_univ_three]
  fin_cases u <;> simp [emb03, h2]

private theorem isRelPrime_rename_emb03 {p q : MvPolynomial (Fin 3) K} (hp : p ≠ 0)
    (hc : IsRelPrime p q) (h2 : (2 : Fin 3) ∉ p.vars) :
    IsRelPrime (rename emb03 p) (rename emb03 q) := by
  intro d hdp hdq
  have hp' : rename emb03 p ≠ 0 := fun h0 ↦ hp (rename_injective _ emb03_inj (by rw [h0, map_zero]))
  have hv : ∀ v ∈ d.vars, v = 0 ∨ v = 3 := by
    intro v hv
    by_contra h
    push Not at h
    obtain ⟨r, hr⟩ := hdp
    have hd0 : d ≠ 0 := by rintro rfl; exact hp' (by rw [hr, zero_mul])
    have hr0 : r ≠ 0 := by rintro rfl; exact hp' (by rw [hr, mul_zero])
    have e := degreeOf_mul_eq (n := v) hd0 hr0
    rw [← hr, degreeOf_eq_zero_of_notMem (notMem_vars_rename_emb03 h2 h.1 h.2)] at e
    exact mem_vars_iff_degreeOf_ne_zero.mp hv (by omega)
  set ρ : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 3) K :=
    aeval fun v ↦ if v = 0 then X 0 else if v = 3 then X 1 else 0 with hρ
  have hρr : ∀ f : MvPolynomial (Fin 3) K, (2 : Fin 3) ∉ f.vars → ρ (rename emb03 f) = f := by
    intro f hf2
    rw [hρ, aeval_rename]
    have := hom_congr_vars
      (f₁ := (aeval ((fun v : Fin 8 ↦ if v = 0 then (X 0 : MvPolynomial (Fin 3) K)
        else if v = 3 then X 1 else 0) ∘ emb03)).toRingHom)
      (f₂ := RingHom.id _) (p₁ := f) (p₂ := f) (RingHom.ext fun r ↦ by simp)
      (fun i hi _ ↦ by
        fin_cases i
        · simp [emb03]
        · simp [emb03]
        · exact absurd hi hf2) rfl
    simpa using this
  -- Generalize: just use `ρ' := aeval fun v ↦ if v = 0 then X 0 else if v = 3 then X 1 else if v = 4 then X 2 else 0`
  set ρ' : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 3) K :=
    aeval fun v ↦ if v = 0 then X 0 else if v = 3 then X 1 else if v = 4 then X 2 else 0 with hρ'
  have hρ'r : ∀ f : MvPolynomial (Fin 3) K, ρ' (rename emb03 f) = f := by
    intro f; rw [hρ', aeval_rename]
    have e : ((fun v : Fin 8 ↦ if v = 0 then (X 0 : MvPolynomial (Fin 3) K)
        else if v = 3 then X 1 else if v = 4 then X 2 else 0) ∘ emb03) = X := by
      funext i; fin_cases i <;> simp [emb03]
    rw [e, aeval_X_left_apply]
  have hu : IsUnit (ρ' d) :=
    hc (by simpa [hρ'r] using map_dvd ρ' hdp) (by simpa [hρ'r] using map_dvd ρ' hdq)
  have hd : rename emb03 (ρ' d) = d := by
    have := hom_congr_vars
      (f₁ := ((rename emb03).comp ρ' : MvPolynomial (Fin 8) K →ₐ[K] _).toRingHom)
      (f₂ := RingHom.id _) (p₁ := d) (p₂ := d) (RingHom.ext fun r ↦ by simp)
      (fun i hi _ ↦ by rcases hv i hi with rfl | rfl <;> simp [hρ', emb03]) rfl
    simpa using this
  rw [← hd]; exact hu.map _

private theorem linFactor03_of_W_zero [CharZero K] {R : MvPolynomial (Fin 8) K} {E : ExitData R}
    (hD : E.eD ≠ 0) (n2 : pderiv 2 E.eN = 0) (d2 : pderiv 2 E.eD = 0)
    (hW0 : rename emb03 E.eD * R - pderiv 7 R * (rename emb03 E.eD * X 7 + rename emb03 E.eN) = 0) :
    LinFactor R {0, 3} := by
  set γ := rename emb03 E.eD with hγdef
  set δ := rename emb03 E.eN with hδdef
  have hγv : ∀ v : Fin 8, v ∉ ({0, 3} : Finset (Fin 8)) → v ∉ γ.vars := fun v hv ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    exact notMem_vars_rename_emb03 (notMem_vars_of_pderiv_eq_zero d2) hv.1 hv.2
  have hδv : ∀ v : Fin 8, v ∉ ({0, 3} : Finset (Fin 8)) → v ∉ δ.vars := fun v hv ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    exact notMem_vars_rename_emb03 (notMem_vars_of_pderiv_eq_zero n2) hv.1 hv.2
  have hγ0 : γ ≠ 0 := fun h ↦ hD (rename_injective _ emb03_inj (by rw [← hγdef, h, map_zero]))
  have hcop : IsRelPrime γ δ :=
    isRelPrime_rename_emb03 hD E.cop.symm (notMem_vars_of_pderiv_eq_zero d2)
  have hcopN : IsRelPrime (γ * X 7 + δ) γ := by
    intro d hd1 hd2
    refine hcop.symm ?_ hd2
    have h1 : d ∣ (γ * X 7 + δ) - γ * X 7 := dvd_sub hd1 (dvd_mul_of_dvd_left hd2 _)
    simpa using h1
  have hdvd : (γ * X 7 + δ) ∣ γ * R := ⟨pderiv 7 R, by linear_combination hW0⟩
  exact ⟨γ, δ, fun v hv ↦ ⟨hγv v hv, hδv v hv⟩, hγ0, hcopN.dvd_of_dvd_mul_left hdvd⟩

private theorem shift_W03_mem [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hα : TypeAlpha R) (E : ExitData R) (d2 : pderiv 2 E.eD = 0) (n2 : pderiv 2 E.eN = 0)
    (a : Fin 3 → K) (ha : eval a E.eD ≠ 0)
    (hH : lowJet R E a = lamLin (E.lamAt a) *
      (X 7 - C (E.exitGrad a 0) * X 0 - C (E.exitGrad a 1) * X 3)) :
    shiftAlg (O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a))
      (rename emb03 E.eD * R - pderiv 7 R * (rename emb03 E.eD * X 7 + rename emb03 E.eN)) ∈
      M8 ^ 3 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set p := O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a) with hp
  set γ := rename emb03 E.eD with hγ
  set δ := rename emb03 E.eN with hδ
  set N := γ * X 7 + δ with hN
  have hQ : trAt p R = shiftAlg p R := trAt_eq_shiftAlg hR p
  set Q2 := homogeneousComponent 2 (shiftAlg p R) with hQ2def
  have hlow := (hess_eq_bRule hR hα E a ha).1
  have hP3 : shiftAlg p R - Q2 ∈ M8 ^ 3 := by
    have h := sub_sum_homogeneousComponent_mem_pow 3 (shiftAlg p R)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, ← hQ,
      hlow 0 (by norm_num), hlow 1 (by norm_num), hQ] at h
    simpa using h
  have hQ2 : Q2 ∈ M8 ^ 2 := homogeneousComponent_mem_pow 2 _
  have hA2 : shiftAlg p (pderiv 7 R) - pderiv 7 Q2 ∈ M8 ^ 2 := by
    rw [← pderiv_shiftAlg, ← map_sub]; exact pderiv_mem_pow 7 2 _ hP3
  have hA1 : pderiv 7 Q2 ∈ M8 ^ 1 := pderiv_mem_pow 7 1 _ hQ2
  have hγ1 : shiftAlg p γ - C (eval a E.eD) ∈ M8 ^ 1 := by
    rw [pow_one]
    refine mem_vars_of_eval_zero ?_
    rw [map_sub, eval_zero_shiftAlg, eval_C, hγ, eval_loPt_rename_emb03, sub_self]
  set L : MvPolynomial (Fin 8) K := ∑ u, C (eval p (pderiv u N)) * X u with hL
  have hNp : eval p N = 0 := by
    rw [hN, map_add, map_mul, hγ, hδ, eval_loPt_rename_emb03, eval_loPt_rename_emb03, eval_X]
    have : p 7 = E.exitAt a := rfl
    rw [this, ExitData.exitAt]; field_simp; ring
  have hN2' : shiftAlg p N - L ∈ M8 ^ 2 := by
    refine mem_vars_sq_of ?_ fun u ↦ ?_
    · rw [map_sub, eval_zero_shiftAlg, hNp, hL]; simp
    · rw [map_sub, pderiv_shiftAlg, hL, pderiv_linSum, map_sub, eval_zero_shiftAlg, eval_C, sub_self]
  have hL1 : L ∈ M8 ^ 1 := by
    rw [pow_one]; exact Ideal.sum_mem _ fun u _ ↦ Ideal.mul_mem_left _ _ (X_mem_vars u)
  have k0 : eval a (pderiv 0 E.eD) * E.exitAt a + eval a (pderiv 0 E.eN) =
      -(eval a E.eD * E.exitGrad a 0) := by
    rw [ExitData.exitGrad]; field_simp; ring
  have k1 : eval a (pderiv 1 E.eD) * E.exitAt a + eval a (pderiv 1 E.eN) =
      -(eval a E.eD * E.exitGrad a 1) := by
    rw [ExitData.exitGrad]; field_simp; ring
  have hLe : L = C (eval a E.eD) * (X 7 - C (E.exitGrad a 0) * X 0 - C (E.exitGrad a 1) * X 3) := by
    have dγ := pderiv_rename_emb03 d2
    have dδ := pderiv_rename_emb03 n2
    have hc : ∀ u, eval p (pderiv u N) =
        if u = 0 then -(eval a E.eD * E.exitGrad a 0)
        else if u = 3 then -(eval a E.eD * E.exitGrad a 1)
        else if u = 7 then eval a E.eD else 0 := by
      intro u
      rw [hN, map_add, pderiv_mul, hγ, hδ, dγ, dδ, pderiv_X]
      match u with
      | 0 => rw [hp]; simp [eval_loPt_rename_emb03, show O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a) 7 = E.exitAt a from rfl]; linear_combination k0
      | 3 => rw [hp]; simp [eval_loPt_rename_emb03, show O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a) 7 = E.exitAt a from rfl]; linear_combination k1
      | 1 | 2 | 4 | 5 | 6 | 7 => rw [hp]; simp [eval_loPt_rename_emb03]
    rw [hL, Fin.sum_univ_eight]
    simp only [hc, show (0 : Fin 8) = 0 from rfl, show (1 : Fin 8) ≠ 0 by decide,
      show (1 : Fin 8) ≠ 3 by decide, show (1 : Fin 8) ≠ 7 by decide,
      show (2 : Fin 8) ≠ 0 by decide, show (2 : Fin 8) ≠ 3 by decide, show (2 : Fin 8) ≠ 7 by decide,
      show (3 : Fin 8) ≠ 0 by decide, show (3 : Fin 8) = 3 from rfl,
      show (4 : Fin 8) ≠ 0 by decide, show (4 : Fin 8) ≠ 3 by decide, show (4 : Fin 8) ≠ 7 by decide,
      show (5 : Fin 8) ≠ 0 by decide, show (5 : Fin 8) ≠ 3 by decide, show (5 : Fin 8) ≠ 7 by decide,
      show (6 : Fin 8) ≠ 0 by decide, show (6 : Fin 8) ≠ 3 by decide, show (6 : Fin 8) ≠ 7 by decide,
      show (7 : Fin 8) ≠ 0 by decide, show (7 : Fin 8) ≠ 3 by decide, show (7 : Fin 8) = 7 from rfl,
      ite_true, ite_false, map_zero, zero_mul, add_zero, zero_add, map_neg, map_mul]
    ring
  have hB7 : pderiv 7 Q2 = lamLin (E.lamAt a) := by
    have hB : Q2 = lamLin (E.lamAt a) *
        (X 7 - C (E.exitGrad a 0) * X 0 - C (E.exitGrad a 1) * X 3) := by
      rw [hQ2def, ← hQ]; exact hH
    rw [hB, pderiv_mul]
    simp [lamLin, pderiv_X, Pi.single_apply]
  have key : C (eval a E.eD) * Q2 - pderiv 7 Q2 * L = 0 := by
    have hB : Q2 = lamLin (E.lamAt a) *
        (X 7 - C (E.exitGrad a 0) * X 0 - C (E.exitGrad a 1) * X 3) := by
      rw [hQ2def, ← hQ]; exact hH
    rw [hLe, hB7, hB]; ring
  have hsplit : shiftAlg p (γ * R - pderiv 7 R * N) =
      (C (eval a E.eD) * Q2 - pderiv 7 Q2 * L) +
      (C (eval a E.eD) * (shiftAlg p R - Q2) + (shiftAlg p γ - C (eval a E.eD)) * Q2 +
        (shiftAlg p γ - C (eval a E.eD)) * (shiftAlg p R - Q2) -
        pderiv 7 Q2 * (shiftAlg p N - L) - (shiftAlg p (pderiv 7 R) - pderiv 7 Q2) * L -
        (shiftAlg p (pderiv 7 R) - pderiv 7 Q2) * (shiftAlg p N - L)) := by
    rw [map_sub, map_mul, map_mul]; ring
  rw [hsplit, key, zero_add]
  refine sub_mem (sub_mem (sub_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_
  · exact Ideal.mul_mem_left _ _ hP3
  · exact mul_mem_pow hγ1 hQ2
  · exact Ideal.mul_mem_left _ _ hP3
  · exact mul_mem_pow hA1 hN2'
  · exact mul_mem_pow hA2 hL1
  · exact Ideal.pow_le_pow_right (by norm_num) (mul_mem_pow hA2 hN2')

private def sb3 (i c : Fin 8) (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  zs i P + X c * pderiv i P

private theorem aff_add3 {k : Fin 8} {P Q : MvPolynomial (Fin 8) K} (hP : Aff k P) (hQ : Aff k Q) :
    Aff k (P + Q) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hP; obtain ⟨c, d, hc, hd, rfl⟩ := hQ
  exact ⟨a + c, b + d, notMem_vars_add ha hc, notMem_vars_add hb hd, by ring⟩

private theorem sb3_eq {i c : Fin 8} {P : MvPolynomial (Fin 8) K} (h : Aff i P) :
    P = (X i - X c) * pderiv i P + sb3 i c P := by rw [sb3]; linear_combination h.eq.1

private theorem sb3_self {i c : Fin 8} (hic : i ≠ c) {P : MvPolynomial (Fin 8) K} (h : Aff i P) :
    i ∉ (sb3 i c P).vars :=
  notMem_vars_add (notMem_vars_zs_self i P) (notMem_vars_X_mul hic h.eq.2)

private theorem sb3_free {i c k : Fin 8} (hkc : k ≠ c) {P : MvPolynomial (Fin 8) K}
    (h : k ∉ P.vars) : k ∉ (sb3 i c P).vars :=
  notMem_vars_add (notMem_vars_zs h) (notMem_vars_X_mul hkc (notMem_vars_pderiv i h))

private theorem sb3_aff {i c k : Fin 8} (hik : i ≠ k) (hck : c ≠ k) {P : MvPolynomial (Fin 8) K}
    (h : Aff k P) : Aff k (sb3 i c P) :=
  aff_add3 (aff_zs hik h) (aff_X_mul hck (aff_pderiv i h))

/-- **W-form without degree bound in `X₃`**: `W = (X₁ − X₃)(X₂ − X₃) · w` with `1, 2, 7 ∉ w.vars`,
`w` multiaffine in `4, 5, 6`, and `tauB 4 5 6 w = 0`. -/
private theorem wform_03 {W : MvPolynomial (Fin 8) K}
    (h1 : Aff 1 W) (h2 : Aff 2 W) (h4 : Aff 4 W) (h5 : Aff 5 W) (h6 : Aff 6 W)
    (h7 : (7 : Fin 8) ∉ W.vars)
    (H0 : tauB 1 2 3 (tauB 4 5 6 W) = 0)
    (H1 : ∀ k, tauB 1 2 3 (tauB 4 5 6 (pderiv k W)) = 0)
    (H2 : ∀ k l, tauB 1 2 3 (tauB 4 5 6 (pderiv l (pderiv k W))) = 0) :
    ∃ w : MvPolynomial (Fin 8) K,
      (1 : Fin 8) ∉ w.vars ∧ (2 : Fin 8) ∉ w.vars ∧ (7 : Fin 8) ∉ w.vars ∧
      Aff 4 w ∧ Aff 5 w ∧ Aff 6 w ∧ tauB 4 5 6 w = 0 ∧
      W = (X 1 - X 3) * (X 2 - X 3) * w := by
  have coll : ∀ F u v d : MvPolynomial (Fin 8) K,
      (1 : Fin 8) ∉ d.vars → (2 : Fin 8) ∉ d.vars →
      F = (X 1 - X 3) * u + (X 2 - X 3) * v + d →
      tauB 1 2 3 (tauB 4 5 6 F) = tauB 4 5 6 d := by
    intro F u v d hd1 hd2 hF
    have e : ∀ k : Fin 8, k ≠ 4 → k ≠ 5 → tauB 4 5 6 (X k : MvPolynomial (Fin 8) K) = X k :=
      fun k h4' h5' ↦ tauB_eq_self (by rw [vars_X]; simpa using Ne.symm h4')
        (by rw [vars_X]; simpa using Ne.symm h5')
    have h12 : ∀ (k : Fin 8), k ≠ 4 → k ≠ 5 → k ≠ 6 → k ∉ d.vars → k ∉ (tauB 4 5 6 d).vars := by
      intro k hk4 hk5 hk6 hkd
      refine notMem_vars_aeval fun i hi hmem ↦ ?_
      have hne : i ≠ k := fun h ↦ hkd (h ▸ hi)
      fin_cases i <;> simp [Function.update, vars_X] at hmem
      all_goals first | exact hk6 hmem | exact hk6 hmem.symm | exact hne hmem | exact hne hmem.symm
    have t1 : tauB 1 2 3 (X 1 : MvPolynomial (Fin 8) K) = X 3 := by simp [tauB, Function.update]
    have t2 : tauB 1 2 3 (X 2 : MvPolynomial (Fin 8) K) = X 3 := by simp [tauB, Function.update]
    have t3 : tauB 1 2 3 (X 3 : MvPolynomial (Fin 8) K) = X 3 := by simp [tauB, Function.update]
    rw [hF]
    simp only [map_add, map_mul, map_sub, e 1 (by decide) (by decide), e 2 (by decide) (by decide),
      e 3 (by decide) (by decide), t1, t2, t3, sub_self, zero_mul, zero_add]
    exact tauB_eq_self (h12 1 (by decide) (by decide) (by decide) hd1)
      (h12 2 (by decide) (by decide) (by decide) hd2)
  have block2 : ∀ F u v d : MvPolynomial (Fin 8) K,
      (1 : Fin 8) ∉ d.vars → (2 : Fin 8) ∉ d.vars →
      F = (X 1 - X 3) * u + (X 2 - X 3) * v + d →
      Aff 4 d → Aff 5 d → Aff 6 d →
      tauB 1 2 3 (tauB 4 5 6 F) = 0 →
      tauB 1 2 3 (tauB 4 5 6 (pderiv 4 F)) = 0 →
      tauB 1 2 3 (tauB 4 5 6 (pderiv 5 F)) = 0 → d = 0 := by
    intro F u v d hd1 hd2 hF a4 a5 a6 h0 h4' h5'
    have hk : ∀ k : Fin 8, k ≠ 1 → k ≠ 2 → k ≠ 3 →
        pderiv k F = (X 1 - X 3) * pderiv k u + (X 2 - X 3) * pderiv k v + pderiv k d := by
      intro k hk1 hk2 hk3; rw [hF]
      simp only [map_add, map_sub, pderiv_mul, pderiv_X_of_ne hk1.symm, pderiv_X_of_ne hk2.symm,
        pderiv_X_of_ne hk3.symm, sub_self, zero_mul, zero_add]
    rw [coll _ _ _ _ hd1 hd2 hF] at h0
    rw [coll _ _ _ _ (notMem_vars_pderiv 4 hd1) (notMem_vars_pderiv 4 hd2)
      (hk 4 (by decide) (by decide) (by decide))] at h4'
    rw [coll _ _ _ _ (notMem_vars_pderiv 5 hd1) (notMem_vars_pderiv 5 hd2)
      (hk 5 (by decide) (by decide) (by decide))] at h5'
    exact block_zero (i := 4) (j := 5) (c := 6) (by decide) (by decide) (by decide) a4 a5 a6 h0 h4' h5'
  set P := pderiv 1 W with hP
  set Q := sb3 1 3 W with hQ
  have eW : W = (X 1 - X 3) * P + Q := sb3_eq h1
  have hP1 : (1 : Fin 8) ∉ P.vars := h1.eq.2
  have hQ1 : (1 : Fin 8) ∉ Q.vars := sb3_self (by decide) h1
  have hP2 : Aff 2 P := aff_pderiv 1 h2
  have hQ2 : Aff 2 Q := sb3_aff (by decide) (by decide) h2
  set P1 := pderiv 2 P with hP1d
  set P0 := sb3 2 3 P with hP0d
  set Q1 := pderiv 2 Q with hQ1d
  set Q0 := sb3 2 3 Q with hQ0d
  have eP : P = (X 2 - X 3) * P1 + P0 := sb3_eq hP2
  have eQ : Q = (X 2 - X 3) * Q1 + Q0 := sb3_eq hQ2
  have fP11 : (1 : Fin 8) ∉ P1.vars := notMem_vars_pderiv 2 hP1
  have fP12 : (2 : Fin 8) ∉ P1.vars := hP2.eq.2
  have fP01 : (1 : Fin 8) ∉ P0.vars := sb3_free (by decide) hP1
  have fP02 : (2 : Fin 8) ∉ P0.vars := sb3_self (by decide) hP2
  have fQ11 : (1 : Fin 8) ∉ Q1.vars := notMem_vars_pderiv 2 hQ1
  have fQ12 : (2 : Fin 8) ∉ Q1.vars := hQ2.eq.2
  have fQ01 : (1 : Fin 8) ∉ Q0.vars := sb3_free (by decide) hQ1
  have fQ02 : (2 : Fin 8) ∉ Q0.vars := sb3_self (by decide) hQ2
  have aff3 : ∀ k : Fin 8, (1 : Fin 8) ≠ k → (2 : Fin 8) ≠ k → (3 : Fin 8) ≠ k → Aff k W →
      Aff k P0 ∧ Aff k Q1 ∧ Aff k Q0 := fun k h1k h2k h3k hk ↦
    ⟨sb3_aff h2k h3k (aff_pderiv 1 hk), aff_pderiv 2 (sb3_aff h1k h3k hk),
      sb3_aff h2k h3k (sb3_aff h1k h3k hk)⟩
  obtain ⟨a4P0, a4Q1, a4Q0⟩ := aff3 4 (by decide) (by decide) (by decide) h4
  obtain ⟨a5P0, a5Q1, a5Q0⟩ := aff3 5 (by decide) (by decide) (by decide) h5
  obtain ⟨a6P0, a6Q1, a6Q0⟩ := aff3 6 (by decide) (by decide) (by decide) h6
  have zQ0 : Q0 = 0 := block2 W P Q1 Q0 fQ01 fQ02 (by rw [eW, eQ]; ring) a4Q0 a5Q0 a6Q0
    H0 (H1 4) (H1 5)
  have zP0 : P0 = 0 := block2 (pderiv 1 W) 0 P1 P0 fP01 fP02 (by rw [← hP, eP]; ring)
    a4P0 a5P0 a6P0 (H1 1) (H2 1 4) (H2 1 5)
  have dQ : pderiv 2 W = (X 1 - X 3) * P1 + (X 2 - X 3) * 0 + Q1 := by
    conv_lhs => rw [eW]
    rw [map_add, pderiv_mul, map_sub, pderiv_X_of_ne (by decide), pderiv_X_of_ne (by decide)]; ring
  have zQ1 : Q1 = 0 := block2 (pderiv 2 W) P1 0 Q1 fQ11 fQ12 dQ a4Q1 a5Q1 a6Q1
    (H1 2) (H2 2 4) (H2 2 5)
  have eW' : W = (X 1 - X 3) * (X 2 - X 3) * P1 := by rw [eW, eP, eQ, zP0, zQ1, zQ0]; ring
  have tP1 : tauB 4 5 6 P1 = 0 := by
    have := H2 1 2
    rwa [← hP, ← hP1d, coll P1 0 0 P1 fP11 fP12 (by ring)] at this
  exact ⟨P1, fP11, fP12, notMem_vars_pderiv 2 (notMem_vars_pderiv 1 h7),
    aff_pderiv 2 (aff_pderiv 1 h4), aff_pderiv 2 (aff_pderiv 1 h5),
    aff_pderiv 2 (aff_pderiv 1 h6), tP1, eW'⟩

end WForm643

/-! ## Second-order power-series expansion via `shiftAlg` -/

section PS2

/-- **Second-order expansion at a power-series point `q + X · (v + X · w)`** when `f(q) = 0`:
`coeff 0 = 0`, `coeff 1 = ∑ ∂_k f(q) · v_k`, and
`coeff 2 = ∑ ∂_k f(q) · PCC (w_k) + eval v (homogeneousComponent 2 (shiftAlg q f))`. -/
theorem aeval_ps_second [CharZero K]
    (f : MvPolynomial (Fin 8) K) (q v : Fin 8 → K) (w : Fin 8 → PowerSeries K) (hfq : eval q f = 0) :
    ∃ g : PowerSeries K,
      aeval (fun k ↦ PC (q k) + PX * (PC (v k) + PX * w k)) f =
        PX * PC (∑ k, eval q (pderiv k f) * v k) +
        PX ^ 2 * PC (∑ k, eval q (pderiv k f) * PCC (w k) +
          eval v (homogeneousComponent 2 (shiftAlg q f))) +
        PX ^ 3 * g := by
  set F := shiftAlg q f with hFdef
  have hshift : aeval (fun k ↦ PC (q k) + PX * (PC (v k) + PX * w k)) f =
      aeval (fun k ↦ PX * (PC (v k) + PX * w k)) F := by
    rw [hFdef, ← AlgHom.comp_apply, shiftAlg, comp_aeval]
    refine congrArg (fun g ↦ aeval g f) (funext fun k ↦ by simp [PowerSeries.algebraMap_eq]; ring)
  rw [hshift]
  have hF0 : homogeneousComponent 0 F = 0 := by
    ext m
    rw [coeff_homogeneousComponent]
    change (if m.degree = 0 then F.coeff m else 0) = 0
    split_ifs with hm
    · have hm0 : m = 0 := by
        ext i; simp only [Finsupp.coe_zero, Pi.zero_apply]
        by_contra hi
        have h1 : m i ≥ 1 := Nat.pos_of_ne_zero hi
        have h2 := Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hi)
        rw [Finsupp.degree_apply] at hm; change (∑ j ∈ m.support, m j) = 0 at hm; omega
      rw [hm0, ← constantCoeff_eq, ← MvPolynomial.eval_zero, hFdef, eval_zero_shiftAlg, hfq]
    · rfl
  have hF1 : homogeneousComponent 1 F = ∑ k, C (eval q (pderiv k f)) * X k := by
    ext m; rw [coeff_homogeneousComponent, MvPolynomial.coeff_sum]
    simp only [coeff_C_mul, coeff_X']
    by_cases hm : m.degree = 1
    · rw [if_pos hm]
      have hex : ∃ k, m = Finsupp.single k 1 := by
        have hne : m.support.Nonempty := by
          by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
          rw [Finsupp.degree_apply] at hm; change (∑ j ∈ m.support, m j) = 1 at hm
          rw [hem, Finset.sum_empty] at hm; omega
        obtain ⟨k, hk⟩ := hne
        have hmk : m k ≥ 1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
        have hle : m k ≤ 1 := by
          have := Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _) hk
          rw [Finsupp.degree_apply] at hm; change (∑ j ∈ m.support, m j) = 1 at hm; omega
        have hmk1 : m k = 1 := by omega
        refine ⟨k, Finsupp.ext fun j ↦ ?_⟩
        by_cases hjk : j = k
        · subst hjk; simp [hmk1]
        · simp only [Finsupp.single_apply, Ne.symm hjk, ↓reduceIte]
          by_contra hmj
          have hj : j ∈ m.support := Finsupp.mem_support_iff.mpr hmj
          have hpair : m k + m j ≤ m.degree := by
            rw [Finsupp.degree_apply]
            exact Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) hk hj (Ne.symm hjk)
          have : m j ≥ 1 := Nat.pos_of_ne_zero hmj
          omega
      obtain ⟨k, rfl⟩ := hex
      rw [Finset.sum_eq_single k]
      · simp only [ite_true, mul_one]
        have hd := congrArg (eval 0) (pderiv_shiftAlg q k f)
        rw [eval_zero_shiftAlg] at hd
        rw [← hd, MvPolynomial.eval_zero, constantCoeff_eq, coeff_pderiv]
        simp [hFdef]
      · intro j _ hjk; simp [Finsupp.single_left_inj (by norm_num : (1 : ℕ) ≠ 0), hjk]
      · intro h; exact absurd (Finset.mem_univ k) h
    · rw [if_neg hm]
      symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : Finsupp.single k 1 ≠ m := fun h ↦ hm (by rw [← h, Finsupp.degree_apply]; simp)
      simp [hne]
  -- Decompose `F = F1 + F2 + R3` where every monomial of `R3` has total degree ≥ 3
  have hsum := sub_sum_homogeneousComponent_mem_pow 3 F
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hF0, zero_add] at hsum
  set R3 := F - (homogeneousComponent 1 F + homogeneousComponent 2 F) with hR3
  have hR3_div : ∃ g3 : PowerSeries K, aeval (fun k ↦ PX * (PC (v k) + PX * w k)) R3 = PX ^ 3 * g3 := by
    have hmem : aeval (fun k ↦ PX * (PC (v k) + PX * w k)) R3 ∈ Ideal.span ({PX ^ 3} : Set (PowerSeries K)) := by
      have hmap : Ideal.map (aeval (fun k ↦ PX * (PC (v k) + PX * w k))).toRingHom (idealOfVars (Fin 8) K ^ 3) ≤
          Ideal.span ({PX ^ 3} : Set (PowerSeries K)) := by
        rw [Ideal.map_pow, ← Ideal.span_singleton_pow]
        have hle : Ideal.map (aeval (fun k ↦ PX * (PC (v k) + PX * w k))).toRingHom (idealOfVars (Fin 8) K) ≤
            Ideal.span ({PX} : Set (PowerSeries K)) := by
          rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
          rintro _ ⟨k, rfl⟩
          simp only [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            aeval_X]
          exact Ideal.mem_span_singleton.mpr ⟨PC (v k) + PX * w k, rfl⟩
        rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
        exact Ideal.mul_mono (Ideal.mul_mono hle hle) hle
      exact hmap (Ideal.mem_map_of_mem _ hsum)
    exact Ideal.mem_span_singleton.mp hmem
  obtain ⟨g3, hg3⟩ := hR3_div
  -- Expand `F1`
  have hF1_ev : ∃ g1 : PowerSeries K,
      aeval (fun k ↦ PX * (PC (v k) + PX * w k)) (homogeneousComponent 1 F) =
        PX * PC (∑ k, eval q (pderiv k f) * v k) +
        PX ^ 2 * PC (∑ k, eval q (pderiv k f) * PCC (w k)) + PX ^ 3 * g1 := by
    set w' : Fin 8 → PowerSeries K := fun k ↦ PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (w k)
    have hw : ∀ k, w k = PC (PCC (w k)) + PX * w' k := fun k ↦ by
      have := PowerSeries.eq_shift_mul_X_add_const (w k); linear_combination this
    refine ⟨∑ k, PC (eval q (pderiv k f)) * w' k, ?_⟩
    rw [hF1, map_sum]
    simp only [map_mul, aeval_C, aeval_X, PowerSeries.algebraMap_eq, map_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    linear_combination (PC (eval q (pderiv k f)) * PX ^ 2) * hw k
  obtain ⟨g1, hg1⟩ := hF1_ev
  -- Expand `F2`
  have hF2_ev : ∃ g2 : PowerSeries K,
      aeval (fun k ↦ PX * (PC (v k) + PX * w k)) (homogeneousComponent 2 F) =
        PX ^ 2 * PC (eval v (homogeneousComponent 2 F)) + PX ^ 3 * g2 := by
    set F2 := homogeneousComponent 2 F with hF2def
    have hhom : F2.IsHomogeneous 2 := homogeneousComponent_isHomogeneous 2 F
    have hfact : aeval (fun k ↦ PX * (PC (v k) + PX * w k)) F2 =
        PX ^ 2 * aeval (fun k ↦ PC (v k) + PX * w k) F2 := by
      rw [F2.as_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hsum' : ∑ x ∈ m.support, m x = 2 := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hhom (mem_support_iff.mp hm)
      rw [aeval_monomial, aeval_monomial]
      simp only [PowerSeries.algebraMap_eq, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      rw [hsum']; ring
    obtain ⟨g2', hg2'⟩ := aeval_ps_first F2 v w
    refine ⟨PC (∑ k, eval v (pderiv k F2) * PCC (w k)) + PX * g2', ?_⟩
    rw [hfact, hg2']; ring
  obtain ⟨g2, hg2⟩ := hF2_ev
  refine ⟨g1 + g2 + g3, ?_⟩
  have hFsplit : F = homogeneousComponent 1 F + homogeneousComponent 2 F + R3 := by
    rw [hR3]; ring
  conv_lhs => rw [hFsplit]
  rw [map_add, map_add, hg1, hg2, hg3]
  simp only [map_add]; ring

end PS2

/-! ## Proof of `Prop64_3W` and `Prop64_3Wm` -/

section Main643

variable [CharZero K]

private theorem exists_eval_ne_zero643 [Infinite K] {σ : Type*} [Fintype σ] {p : MvPolynomial σ K}
    (hp : p ≠ 0) : ∃ x : σ → K, eval x p ≠ 0 := by
  by_contra h; push Not at h; exact hp (MvPolynomial.funext fun x ↦ by simpa using h x)

private theorem diff4_0 {f : K → K} (hf : ∀ s, f s = 0) :
    f 4 - 4 * f 3 + 6 * f 2 - 4 * f 1 + f 0 = 0 := by
  simp only [hf]; ring

private theorem diff2_0_643 {f : K → K} (hf : ∀ s, f s = 0) :
    f 2 - 2 * f 1 + f 0 = 0 := by
  simp only [hf]; ring

private theorem diff1_0_643 {f : K → K} (hf : ∀ s, f s = 0) :
    f 1 - f 0 = 0 := by
  simp only [hf]; ring

/-- Helper: `aeval` of a multiaffine homogeneous-degree-2 polynomial along an affine-in-`t` vector
`(t, c₁, …, c₇)` is affine in `t`. -/
private theorem quad_affine_in_slot0 {F : MvPolynomial (Fin 8) K} (h0 : Aff 0 F)
    (v : Fin 8 → K) (t : K) :
    eval (Function.update v 0 t) F = t * eval (Function.update v 0 0) (pderiv 0 F) + eval (Function.update v 0 0) (zs 0 F) := by
  obtain ⟨he, hp0⟩ := h0.eq
  have h1 := congrArg (eval (Function.update v 0 t)) he
  simp only [map_add, map_mul, eval_X, Function.update_self] at h1
  have hpu : eval (Function.update v 0 t) (pderiv 0 F) = eval (Function.update v 0 0) (pderiv 0 F) :=
    (hom_congr_vars (by ext; simp) (fun i hi _ ↦ by
      simp [Function.update_of_ne (show i ≠ 0 from fun e ↦ hp0 (e ▸ hi))]) rfl :
      (eval (Function.update v 0 t)) (pderiv 0 F) = (eval (Function.update v 0 0)) (pderiv 0 F))
  have hzu : eval (Function.update v 0 t) (zs 0 F) = eval (Function.update v 0 0) (zs 0 F) :=
    (hom_congr_vars (by ext; simp) (fun i hi _ ↦ by
      simp [Function.update_of_ne (show i ≠ 0 from fun e ↦ notMem_vars_zs_self 0 F (e ▸ hi))]) rfl :
      (eval (Function.update v 0 t)) (zs 0 F) = (eval (Function.update v 0 0)) (zs 0 F))
  rw [h1, hpu, hzu]

set_option maxHeartbeats 800000 in
/-- Core point-level contradiction for `Prop64_3W` when `w ≠ 0`:
at any generic `a` with `c₃ ≠ 0`, `λ_a ≠ 0`, `w_a ≠ 0`, `eD(a') ≠ 0`, `λ₅(a') ≠ 0`,
we obtain `E.exitGrad (E.upA a) 1 = 0`. -/
private theorem prop643_exitGrad1_up_eq_zero {R w : MvPolynomial (Fin 8) K} {E : ExitData R}
    (hR : PolyMA R) (hG : GenericAgree (evalP R)) (hα : TypeAlpha R) (hE4 : E.E4)
    (hZ4 : E.ZUp 4) (n2 : pderiv 2 E.eN = 0) (d2 : pderiv 2 E.eD = 0)
    (hw1 : (1 : Fin 8) ∉ w.vars) (hw2 : (2 : Fin 8) ∉ w.vars) (hw7 : (7 : Fin 8) ∉ w.vars)
    (hwdiag : tauB 4 5 6 w = 0)
    (hW : rename emb03 E.eD * R - pderiv 7 R * (rename emb03 E.eD * X 7 + rename emb03 E.eN) =
      (X 1 - X 3) * (X 2 - X 3) * w)
    (a : Fin 3 → K) (hDa : eval a E.eD ≠ 0) (hDu : eval (E.upA a) E.eD ≠ 0)
    (hc3 : E.exitGrad a 1 ≠ 0)
    (hlLo : eval a (E.lam 4) ≠ 0 ∨ eval a (E.lam 5) ≠ 0)
    (hlUp5 : eval (E.upA a) (E.lam 5) ≠ 0)
    (hwa : eval (O2MainConditional.loPt (a 0) (a 1) (a 2) 0) (pderiv 4 w) ≠ 0 ∨
      eval (O2MainConditional.loPt (a 0) (a 1) (a 2) 0) (pderiv 5 w) ≠ 0) :
    E.exitGrad (E.upA a) 1 = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hD : E.eD ≠ 0 := fun h0 ↦ hDa (by rw [h0, map_zero])
  obtain ⟨a₀, ha₀⟩ := exists_eval_ne_zero643 hD
  have hl7 : E.lam 7 = 0 := lam_eq_zero_of E a₀ ha₀ (lgrad_seven hα)
  have hl6 : E.lam 6 = -E.lam 4 - E.lam 5 := lam_six E hα a₀ ha₀
  have hloG := t631_grad hR E hl7 a
  have hupG := t631_grad hR E hl7 (E.upA a)
  set ea := E.exitAt a with hea
  set a' := E.upA a with ha'
  set p := O2MainConditional.loPt (a 0) (a 1) (a 2) 0 with hp
  set q := O2MainConditional.loPt (a 1) (a 2) ea 0 with hq
  set γ := rename emb03 E.eD with hγdef
  set δ := rename emb03 E.eN with hδdef
  set lamLo : Fin 8 → K := fun k ↦ eval a E.eD * eval a (E.lam k) with hlamLo
  set lamUp : Fin 8 → K := fun k ↦ eval a' E.eD * eval a' (E.lam k) with hlamUp
  have hlo0 : eval p (pderiv 7 R) = 0 := hloG.1 0
  have hlo1 : ∀ k, eval p (pderiv k (pderiv 7 R)) = lamLo k := hloG.2
  have hup0 : eval q (pderiv 7 R) = 0 := by
    have := hupG.1 0; rwa [show O2MainConditional.loPt (E.upA a 0) (E.upA a 1) (E.upA a 2) 0 = q from rfl] at this
  have hup1 : ∀ k, eval q (pderiv k (pderiv 7 R)) = lamUp k := fun k ↦ by
    have := hupG.2 k; rwa [show O2MainConditional.loPt (E.upA a 0) (E.upA a 1) (E.upA a 2) 0 = q from rfl] at this
  have hloE4 : lamLo 1 = 0 ∧ lamLo 2 = 0 ∧ lamLo 3 = 0 :=
    ⟨by rw [hlamLo]; dsimp only; rw [show E.lam 1 = 0 from hE4 1 (by decide), map_zero, mul_zero],
      by rw [hlamLo]; dsimp only; rw [show E.lam 2 = 0 from hE4 2 (by decide), map_zero, mul_zero],
      by rw [hlamLo]; dsimp only; rw [show E.lam 3 = 0 from hE4 3 (by decide), map_zero, mul_zero]⟩
  have hupE4 : lamUp 1 = 0 ∧ lamUp 2 = 0 ∧ lamUp 3 = 0 :=
    ⟨by rw [hlamUp]; dsimp only; rw [show E.lam 1 = 0 from hE4 1 (by decide), map_zero, mul_zero],
      by rw [hlamUp]; dsimp only; rw [show E.lam 2 = 0 from hE4 2 (by decide), map_zero, mul_zero],
      by rw [hlamUp]; dsimp only; rw [show E.lam 3 = 0 from hE4 3 (by decide), map_zero, mul_zero]⟩
  have hup4 : lamUp 4 = 0 := by
    simp only [hlamUp, ha', ExitData.upA]
    rw [eval_exit_eq_zero_of_aeval E hD hZ4 a hDa, mul_zero]
  have hup5 : lamUp 5 ≠ 0 := mul_ne_zero hDu hlUp5
  have hup6 : lamUp 6 = -lamUp 5 := by
    have h4 : eval a' (E.lam 4) = 0 := eval_exit_eq_zero_of_aeval E hD hZ4 a hDa
    simp [hlamUp, hl6, h4]
  have hlo0_lam : lamLo 0 = 0 := by
    have h0 : E.lam 0 = 0 := lam_eq_zero_of E a₀ ha₀ (lgrad_zero hα)
    simp [hlamLo, h0]
  have hup0_lam : lamUp 0 = 0 := by
    have h0 : E.lam 0 = 0 := lam_eq_zero_of E a₀ ha₀ (lgrad_zero hα)
    simp [hlamUp, h0]
  -- Derivatives of `w` on `X₄ = X₅ = X₆`: `∂₀w = ∂₃w = 0`, `∂₄w + ∂₅w + ∂₆w = 0`, `w(p) = w(q) = 0`
  have hw_diag : ∀ x0 x1 x2 : K, eval (O2MainConditional.loPt x0 x1 x2 0) w = 0 := fun x0 x1 x2 ↦ by
    have e := congrArg (eval (O2MainConditional.loPt x0 x1 x2 0)) hwdiag
    rw [map_zero, tauB, O2ConjSInfra.eval_aeval_subst] at e
    have hpt : (fun v : Fin 8 ↦ eval (O2MainConditional.loPt x0 x1 x2 0)
        (Function.update (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (X 6)) 5 (X 6) v)) =
        O2MainConditional.loPt x0 x1 x2 0 := by
      funext v; match v with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [Function.update, O2MainConditional.loPt]
    rw [hpt] at e; exact e
  have hw_d03 : ∀ (x0 x1 x2 : K) (k : Fin 8), k = 0 ∨ k = 3 →
      eval (O2MainConditional.loPt x0 x1 x2 0) (pderiv k w) = 0 := by
    intro x0 x1 x2 k hk
    have hcomm : tauB 4 5 6 (pderiv k w) = pderiv k (tauB 4 5 6 w) := by
      have hk4 : k ≠ 4 := by rcases hk with rfl | rfl <;> decide
      have hk5 : k ≠ 5 := by rcases hk with rfl | rfl <;> decide
      have hk6 : k ≠ 6 := by rcases hk with rfl | rfl <;> decide
      have h := pderiv_rename_sum (fun i : Fin 8 ↦ if i = 4 ∨ i = 5 then (6 : Fin 8) else i) k w
      have htau : tauB (K := K) 4 5 6 = rename (R := K) (fun i : Fin 8 ↦ if i = 4 ∨ i = 5 then (6 : Fin 8) else i) := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [tauB, Function.update]
      rw [htau, h, Fin.sum_univ_eight]
      rcases hk with rfl | rfl <;> simp
    rw [hwdiag, map_zero] at hcomm
    have e := congrArg (eval (O2MainConditional.loPt x0 x1 x2 0)) hcomm
    rw [map_zero, tauB, O2ConjSInfra.eval_aeval_subst] at e
    have hpt : (fun v : Fin 8 ↦ eval (O2MainConditional.loPt x0 x1 x2 0)
        (Function.update (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (X 6)) 5 (X 6) v)) =
        O2MainConditional.loPt x0 x1 x2 0 := by
      funext v; match v with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [Function.update, O2MainConditional.loPt]
    rw [hpt] at e; exact e
  have hw_sum456 : ∀ x0 x1 x2 : K,
      eval (O2MainConditional.loPt x0 x1 x2 0) (pderiv 4 w) + eval (O2MainConditional.loPt x0 x1 x2 0) (pderiv 5 w) +
      eval (O2MainConditional.loPt x0 x1 x2 0) (pderiv 6 w) = 0 := by
    intro x0 x1 x2
    have htau : tauB (K := K) 4 5 6 = rename (R := K) (fun i : Fin 8 ↦ if i = 4 ∨ i = 5 then (6 : Fin 8) else i) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [tauB, Function.update]
    have h := pderiv_rename_sum (fun i : Fin 8 ↦ if i = 4 ∨ i = 5 then (6 : Fin 8) else i) 6 w
    rw [← htau, hwdiag, map_zero, Fin.sum_univ_eight] at h
    simp only [ite_true, or_true, true_or, or_false, show (6 : Fin 8) = 6 from rfl,
      show ¬((0 : Fin 8) = 4 ∨ (0 : Fin 8) = 5) by decide,
      show ¬((1 : Fin 8) = 4 ∨ (1 : Fin 8) = 5) by decide,
      show ¬((2 : Fin 8) = 4 ∨ (2 : Fin 8) = 5) by decide,
      show ¬((3 : Fin 8) = 4 ∨ (3 : Fin 8) = 5) by decide,
      show ¬((6 : Fin 8) = 4 ∨ (6 : Fin 8) = 5) by decide,
      show ¬((7 : Fin 8) = 4 ∨ (7 : Fin 8) = 5) by decide,
      show (0 : Fin 8) ≠ 6 by decide, show (1 : Fin 8) ≠ 6 by decide,
      show (2 : Fin 8) ≠ 6 by decide, show (3 : Fin 8) ≠ 6 by decide,
      show (7 : Fin 8) ≠ 6 by decide, if_false, zero_add, add_zero] at h
    have e := congrArg (eval (O2MainConditional.loPt x0 x1 x2 0)) h
    rw [map_zero, map_add, map_add, htau, eval_rename, eval_rename, eval_rename] at e
    have eqc : ∀ f : MvPolynomial (Fin 8) K,
        eval (O2MainConditional.loPt x0 x1 x2 0 ∘ (fun i : Fin 8 ↦ if i = 4 ∨ i = 5 then (6 : Fin 8) else i)) f =
        eval (O2MainConditional.loPt x0 x1 x2 0) f := fun f ↦
      (hom_congr_vars (by ext; simp) (fun i _ _ ↦ by fin_cases i <;> simp [O2MainConditional.loPt]) rfl)
    rw [eqc, eqc, eqc] at e
    exact e.symm
  -- Pick one fixed 6-tuple `ξ₂ : Fin 6 → K` = `(ξ₁₂, ξ₁₃, ξ₁₄, ξ₂₃, ξ₂₄, ξ₃₄)` satisfying 9 nonvanishings
  set w4a := eval p (pderiv 4 w); set w5a := eval p (pderiv 5 w); set w6a := eval p (pderiv 6 w)
  have hws_a : w4a + w5a + w6a = 0 := hw_sum456 (a 0) (a 1) (a 2)
  have hlamLo45 : lamLo 4 ≠ 0 ∨ lamLo 5 ≠ 0 := by
    rcases hlLo with h4 | h5
    · exact Or.inl (mul_ne_zero hDa h4)
    · exact Or.inr (mul_ne_zero hDa h5)
  have hlo6_eq : lamLo 6 = -lamLo 4 - lamLo 5 := by simp [hlamLo, hl6]; ring
  have hlin_ne : ∀ (c4 c5 c6 : K), (c4 ≠ 0 ∨ c5 ≠ 0) → c4 + c5 + c6 = 0 →
      ∀ (i j k : Fin 6), i ≠ j → i ≠ k → j ≠ k →
      (C c4 * X i + C c5 * X j + C c6 * X k : MvPolynomial (Fin 6) K) ≠ 0 := by
    intro c4 c5 c6 hne _ i j k hij hik hjk h0
    rcases hne with h4 | h5
    · have e := congrArg (eval (Pi.single i 1)) h0; simp [hij.symm, hik.symm] at e; exact h4 e
    · have e := congrArg (eval (Pi.single j 1)) h0; simp [hij, hjk.symm] at e; exact h5 e
  have hsub_ne : ∀ (i j : Fin 6), i ≠ j → (X i - X j : MvPolynomial (Fin 6) K) ≠ 0 := by
    intro i j hij h0
    have e := congrArg (eval (Pi.single i 1)) h0; simp [hij.symm] at e
  set Pξ : MvPolynomial (Fin 6) K :=
    (X 1 - X 5) * (X 3 - X 5) * (X 2 - X 4) *
    (C (lamLo 4) * X 0 + C (lamLo 5) * X 1 + C (lamLo 6) * X 3) *
    (C (lamLo 4) * X 0 + C (lamLo 5) * X 2 + C (lamLo 6) * X 4) *
    (C (lamLo 4) * X 1 + C (lamLo 5) * X 2 + C (lamLo 6) * X 5) *
    (C (lamLo 4) * X 3 + C (lamLo 5) * X 4 + C (lamLo 6) * X 5) *
    (C w4a * X 1 + C w5a * X 2 + C w6a * X 5) *
    (C w4a * X 0 + C w5a * X 2 + C w6a * X 4)
  have hPξ : Pξ ≠ 0 := by
    have hl6s : lamLo 4 + lamLo 5 + lamLo 6 = 0 := by rw [hlo6_eq]; ring
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact hsub_ne 1 5 (by decide)
    · exact hsub_ne 3 5 (by decide)
    · exact hsub_ne 2 4 (by decide)
    · exact hlin_ne _ _ _ hlamLo45 hl6s 0 1 3 (by decide) (by decide) (by decide)
    · exact hlin_ne _ _ _ hlamLo45 hl6s 0 2 4 (by decide) (by decide) (by decide)
    · exact hlin_ne _ _ _ hlamLo45 hl6s 1 2 5 (by decide) (by decide) (by decide)
    · exact hlin_ne _ _ _ hlamLo45 hl6s 3 4 5 (by decide) (by decide) (by decide)
    · exact hlin_ne _ _ _ hwa hws_a 1 2 5 (by decide) (by decide) (by decide)
    · exact hlin_ne _ _ _ hwa hws_a 0 2 4 (by decide) (by decide) (by decide)
  obtain ⟨ξ, hξ⟩ := exists_eval_ne_zero643 hPξ
  simp only [Pξ, map_mul, map_sub, map_add, eval_C, eval_X, ne_eq, mul_eq_zero, not_or] at hξ
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hξ15, hξ35⟩, hξ24⟩, hL0⟩, hL1⟩, hL2⟩, hL3⟩, hW2_ne⟩, hW1_ne⟩ := hξ
  -- Shorthand for the lower-cube linear forms `L_c` and `W_c`
  set lc : Fin 4 → K := ![lamLo 4 * ξ 0 + lamLo 5 * ξ 1 + lamLo 6 * ξ 3,
    lamLo 4 * ξ 0 + lamLo 5 * ξ 2 + lamLo 6 * ξ 4,
    lamLo 4 * ξ 1 + lamLo 5 * ξ 2 + lamLo 6 * ξ 5,
    lamLo 4 * ξ 3 + lamLo 5 * ξ 4 + lamLo 6 * ξ 5]
  set wc : Fin 4 → K := ![w4a * ξ 0 + w5a * ξ 1 + w6a * ξ 3,
    w4a * ξ 0 + w5a * ξ 2 + w6a * ξ 4,
    w4a * ξ 1 + w5a * ξ 2 + w6a * ξ 5,
    w4a * ξ 3 + w5a * ξ 4 + w6a * ξ 5]
  have hlc_ne : ∀ c : Fin 4, lc c ≠ 0 := fun c ↦ by fin_cases c <;> assumption
  set η1 : K := -(wc 1) / (eval a E.eD * lc 1)
  set η2 : K := -(wc 2) / (eval a E.eD * lc 2)
  set η3 : K := -(wc 3) / (eval a E.eD * lc 3)
  have hη1_ne : η1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hW1_ne) (mul_ne_zero hDa hL1)
  have hη2_ne : η2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hW2_ne) (mul_ne_zero hDa hL2)
  -- For any `(s1, s2 : K)`, build the power-series family `z(s1, s2)` and extract the `PX^5` identity!
  set w4' : K := eval q (pderiv 4 w)
  set e0' : K := E.exitGrad a' 0
  set e1' : K := E.exitGrad a' 1
  set γ' : K := eval a' E.eD
  -- Helper: given `(s1, s2)` and upper pair `(i, j)`, get the `PX^5` identity from `family_cross_dom`
  -- Let's encapsulate the exact `coeff 5` for `(2, 3)` (i.e. `up-3, up-4`) and `(0, 1)` (i.e. `up-1, up-2`)!
  have hmain : ∀ (s1 s2 : K),
      ∃ (y0 y1 y2 y3 : PowerSeries K) (r0 r1 r2 r3 : PowerSeries K),
        let z : Fin 11 → PowerSeries K :=
          ![PC (a 0), PC (a 1) + PX * PC s1, PC (a 1) + PX * PC s2, PC (a 1) + PX * PC 1, PC (a 1),
            PC (a 2) + PX * PC (ξ 0), PC (a 2) + PX * PC (ξ 1), PC (a 2) + PX * PC (ξ 2),
            PC (a 2) + PX * PC (ξ 3), PC (a 2) + PX * PC (ξ 4), PC (a 2) + PX * PC (ξ 5)]
        let y : Fin 4 → PowerSeries K := ![y0, y1, y2, y3]
        (∀ c, loBR R z c = -(y c * loAR R z c)) ∧
        (∀ c, loAR R z c ≠ 0) ∧
        y0 = PC ea + PX * (PC (E.exitGrad a 1) + PX * r0) ∧
        y1 = PC ea + PX ^ 2 * (PC (s1 * s2 * η1) + PX * r1) ∧
        y2 = PC ea + PX ^ 2 * (PC (s1 * η2) + PX * r2) ∧
        y3 = PC ea + PX ^ 2 * (PC (s2 * η3) + PX * r3) := by
    intro s1 s2
    set z : Fin 11 → PowerSeries K :=
      ![PC (a 0), PC (a 1) + PX * PC s1, PC (a 1) + PX * PC s2, PC (a 1) + PX * PC 1, PC (a 1),
        PC (a 2) + PX * PC (ξ 0), PC (a 2) + PX * PC (ξ 1), PC (a 2) + PX * PC (ξ 2),
        PC (a 2) + PX * PC (ξ 3), PC (a 2) + PX * PC (ξ 4), PC (a 2) + PX * PC (ξ 5)] with hzdef
    set uLo : Fin 4 → Fin 8 → PowerSeries K :=
      ![![0, PC s1, PC s2, PC 1, PC (ξ 0), PC (ξ 1), PC (ξ 3), 0],
        ![0, PC s1, PC s2, 0, PC (ξ 0), PC (ξ 2), PC (ξ 4), 0],
        ![0, PC s1, PC 1, 0, PC (ξ 1), PC (ξ 2), PC (ξ 5), 0],
        ![0, PC s2, PC 1, 0, PC (ξ 3), PC (ξ 4), PC (ξ 5), 0]] with huLo
    have hloPt : ∀ c, loPtR z c 0 = fun k ↦ PC (p k) + PX * uLo c k := fun c ↦ by
      funext k; fin_cases c <;> fin_cases k <;> simp [loPtR, loIdx, hzdef, huLo, hp, O2MainConditional.loPt]
    have hloUpd : ∀ c (t : PowerSeries K), loPtR z c t = Function.update (loPtR z c 0) 7 t := fun c t ↦ by
      funext k; fin_cases k <;> simp [loPtR, Function.update]
    have hloA_eq : ∀ c, loAR R z c = aeval (loPtR z c 0) (pderiv 7 R) := fun c ↦ by
      have h := t631_slope hR (loPtR z c 0); rw [← hloUpd, ← hloUpd] at h; rw [loAR, loBR, h]
    -- Expand `loAR R z c = PX * uA c` with `PCC (uA c) = lc c ≠ 0`
    have hA_exp : ∀ c : Fin 4, ∃ uA : PowerSeries K,
        loAR R z c = PX * uA ∧ PCC uA = lc c ∧ uA * uA⁻¹ = 1 := by
      intro c
      obtain ⟨g1, hg1⟩ := aeval_ps_first (pderiv 7 R) p (uLo c)
      refine ⟨PC (lc c) + PX * g1, ?_, by simp, PowerSeries.mul_inv_cancel _ (by simp [hlc_ne c])⟩
      rw [hloA_eq, hloPt, hg1, hlo0, map_zero, zero_add]
      congr 2
      fin_cases c <;> simp [Fin.sum_univ_eight, hlo1, huLo, hloE4.1, hloE4.2.1, hloE4.2.2, lc]
    choose uA huA_eq huA_cc huA_inv using hA_exp
    -- Expand `aeval (loPtR z c 0) w = PX * uw c` with `PCC (uw c) = wc c`
    have hw_exp : ∀ c : Fin 4, ∃ uw : PowerSeries K,
        aeval (loPtR z c 0) w = PX * uw ∧ PCC uw = wc c := by
      intro c
      obtain ⟨g1, hg1⟩ := aeval_ps_first w p (uLo c)
      refine ⟨PC (wc c) + PX * g1, ?_, by simp⟩
      rw [hloPt, hg1, hw_diag (a 0) (a 1) (a 2), map_zero, zero_add]
      congr 2
      have h1w : eval p (pderiv 1 w) = 0 := by rw [pderiv_eq_zero_of_notMem_vars hw1, map_zero]
      have h2w : eval p (pderiv 2 w) = 0 := by rw [pderiv_eq_zero_of_notMem_vars hw2, map_zero]
      have h3w : eval p (pderiv 3 w) = 0 := hw_d03 (a 0) (a 1) (a 2) 3 (Or.inr rfl)
      fin_cases c <;> simp [Fin.sum_univ_eight, huLo, h1w, h2w, h3w, wc, w4a, w5a, w6a]
    choose uw huw_eq huw_cc using hw_exp
    -- `γ_c` and `δ_c`
    set γc : Fin 4 → PowerSeries K := fun c ↦ aeval (loPtR z c 0) γ
    set δc : Fin 4 → PowerSeries K := fun c ↦ aeval (loPtR z c 0) δ
    have hγc_cc : ∀ c, PCC (γc c) = eval a E.eD := fun c ↦ by
      rw [t631_cc_aeval]
      have hcc : (fun k ↦ PCC (loPtR z c 0 k)) = p := funext fun k ↦ by rw [hloPt]; simp
      rw [hcc, hγdef, hp, eval_loPt_rename_emb03]
    have hγc_inv : ∀ c, γc c * (γc c)⁻¹ = 1 := fun c ↦
      PowerSeries.mul_inv_cancel _ (by rw [hγc_cc]; exact hDa)
    -- `d1_c * d2_c`
    set dd : Fin 4 → K := ![(s1 - 1) * (s2 - 1), s1 * s2, s1, s2]
    have hW_lo : ∀ c, aeval (loPtR z c 0) ((X 1 - X 3) * (X 2 - X 3) * w) =
        PX ^ 3 * (PC (dd c) * uw c) := fun c ↦ by
      rw [map_mul, map_mul, map_sub, map_sub, aeval_X, aeval_X, aeval_X, huw_eq c]
      fin_cases c <;> simp [loPtR, loIdx, hzdef, dd] <;> ring
    set y : Fin 4 → PowerSeries K := fun c ↦
      -δc c * (γc c)⁻¹ - PX ^ 2 * (PC (dd c) * uw c * (γc c)⁻¹ * (uA c)⁻¹)
    have hroot : ∀ c, loBR R z c = -(y c * loAR R z c) := fun c ↦ by
      have h := congrArg (aeval (loPtR z c 0)) hW
      simp only [map_sub, map_mul, map_add, aeval_X, show loPtR z c 0 7 = 0 by simp [loPtR],
        mul_zero, zero_add] at h
      have hW' : γc c * loBR R z c - loAR R z c * δc c = PX ^ 3 * (PC (dd c) * uw c) := by
        rw [← hW_lo c, hloA_eq c]
        change γc c * loBR R z c - aeval (loPtR z c 0) (pderiv 7 R) * δc c = _ at h
        simpa only [map_mul, map_sub, aeval_X] using h
      rw [huA_eq c] at hW' ⊢
      have hinvγ := hγc_inv c
      have hinvA := huA_inv c
      simp only [y]
      linear_combination (γc c)⁻¹ * hW' - loBR R z c * hinvγ -
        (PX ^ 3 * PC (dd c) * uw c * (γc c)⁻¹) * hinvA
    have hAne : ∀ c, loAR R z c ≠ 0 := fun c ↦ by
      rw [huA_eq c]
      exact mul_ne_zero PowerSeries.X_ne_zero fun h0 ↦
        hlc_ne c (by rw [← huA_cc c, h0, map_zero])
    -- Check `-δc c * (γc c)⁻¹` for `c = 1, 2, 3` (exact `PC ea`) and `c = 0` (`PC ea + PX * PC c₃ + O(PX^2)`)
    have hconst_123 : ∀ c : Fin 4, c ≠ 0 → -δc c * (γc c)⁻¹ = PC ea := by
      intro c hc0
      have hγ_eq : γc c = PC (eval a E.eD) := by
        have h1 : eval p γ = eval a E.eD := by rw [hγdef, hp, eval_loPt_rename_emb03]
        rw [← h1, ← t631_aeval_const p γ]
        refine (hom_congr_vars (by ext; simp) (fun v hv _ ↦ ?_) rfl :
          (aeval (loPtR z c 0)).toRingHom γ = (aeval (fun k ↦ PC (p k))).toRingHom γ)
        have hv03 : v = 0 ∨ v = 3 := by
          by_contra h'; push Not at h'
          exact notMem_vars_rename_emb03 (notMem_vars_of_pderiv_eq_zero d2) h'.1 h'.2 hv
        fin_cases c
        · exact absurd rfl hc0
        all_goals rcases hv03 with rfl | rfl <;> simp [loPtR, loIdx, hzdef, hp, O2MainConditional.loPt]
      have hδ_eq : δc c = PC (eval a E.eN) := by
        have h1 : eval p δ = eval a E.eN := by rw [hδdef, hp, eval_loPt_rename_emb03]
        rw [← h1, ← t631_aeval_const p δ]
        refine (hom_congr_vars (by ext; simp) (fun v hv _ ↦ ?_) rfl :
          (aeval (loPtR z c 0)).toRingHom δ = (aeval (fun k ↦ PC (p k))).toRingHom δ)
        have hv03 : v = 0 ∨ v = 3 := by
          by_contra h'; push Not at h'
          exact notMem_vars_rename_emb03 (notMem_vars_of_pderiv_eq_zero n2) h'.1 h'.2 hv
        fin_cases c
        · exact absurd rfl hc0
        all_goals rcases hv03 with rfl | rfl <;> simp [loPtR, loIdx, hzdef, hp, O2MainConditional.loPt]
      have hinv := hγc_inv c
      rw [hγ_eq] at hinv
      have hlin : PC (eval a E.eN + ea * eval a E.eD) = (0 : PowerSeries K) := by
        rw [show eval a E.eN + ea * eval a E.eD = 0 by
          rw [hea, ExitData.exitAt]; field_simp; ring, map_zero]
      simp only [map_add, map_mul] at hlin
      rw [hγ_eq, hδ_eq]
      linear_combination (-(PC (eval a E.eD))⁻¹) * hlin + PC ea * hinv
    -- Expansion of `-δc 0 * (γc 0)⁻¹` to order `PX`
    have h0_exp : ∃ r0 : PowerSeries K, y 0 = PC ea + PX * (PC (E.exitGrad a 1) + PX * r0) := by
      obtain ⟨gγ, hgγ⟩ := aeval_ps_first γ p (uLo 0)
      obtain ⟨gδ, hgδ⟩ := aeval_ps_first δ p (uLo 0)
      have hγ_s : ∑ k, eval p (pderiv k γ) * PCC (uLo 0 k) = eval a (pderiv 1 E.eD) := by
        rw [Fin.sum_univ_eight]
        simp [hγdef, pderiv_rename_emb03 d2, huLo, hp, eval_loPt_rename_emb03]
      have hδ_s : ∑ k, eval p (pderiv k δ) * PCC (uLo 0 k) = eval a (pderiv 1 E.eN) := by
        rw [Fin.sum_univ_eight]
        simp [hδdef, pderiv_rename_emb03 n2, huLo, hp, eval_loPt_rename_emb03]
      have hγ0 : γc 0 = PC (eval a E.eD) + PX * (PC (eval a (pderiv 1 E.eD)) + PX * gγ) := by
        change aeval (loPtR z 0 0) γ = _
        rw [hloPt 0, hgγ, hγ_s, hγdef, hp, eval_loPt_rename_emb03]
      have hδ0 : δc 0 = PC (eval a E.eN) + PX * (PC (eval a (pderiv 1 E.eN)) + PX * gδ) := by
        change aeval (loPtR z 0 0) δ = _
        rw [hloPt 0, hgδ, hδ_s, hδdef, hp, eval_loPt_rename_emb03]
      have hnum : -δc 0 - (PC ea + PX * PC (E.exitGrad a 1)) * γc 0 =
          PX ^ 2 * (-gδ - PC ea * gγ - PC (E.exitGrad a 1) * (PC (eval a (pderiv 1 E.eD)) + PX * gγ)) := by
        rw [hγ0, hδ0]
        have s0 : PC (eval a E.eN + ea * eval a E.eD) = (0 : PowerSeries K) := by
          rw [show eval a E.eN + ea * eval a E.eD = 0 by
            rw [hea, ExitData.exitAt]; field_simp; ring, map_zero]
        have s1 : PC (eval a (pderiv 1 E.eN) + ea * eval a (pderiv 1 E.eD) +
            E.exitGrad a 1 * eval a E.eD) = (0 : PowerSeries K) := by
          rw [show eval a (pderiv 1 E.eN) + ea * eval a (pderiv 1 E.eD) +
            E.exitGrad a 1 * eval a E.eD = 0 by
            rw [hea, ExitData.exitGrad]; field_simp; ring, map_zero]
        simp only [map_add, map_mul] at s0 s1
        linear_combination -s0 - PX * s1
      refine ⟨(-gδ - PC ea * gγ - PC (E.exitGrad a 1) * (PC (eval a (pderiv 1 E.eD)) + PX * gγ)) *
          (γc 0)⁻¹ - PC (dd 0) * uw 0 * (γc 0)⁻¹ * (uA 0)⁻¹, ?_⟩
      have hinv := hγc_inv 0
      simp only [y]
      linear_combination (γc 0)⁻¹ * hnum + (PC ea + PX * PC (E.exitGrad a 1)) * hinv
    -- Expansion of `y 1, y 2, y 3`
    have h123_exp : ∀ (c : Fin 4) (hc0 : c ≠ 0), ∃ rc : PowerSeries K,
        y c = PC ea + PX ^ 2 * (PC (dd c * (-(wc c) / (eval a E.eD * lc c))) + PX * rc) := by
      intro c hc0
      set term := -(uw c * (γc c)⁻¹ * (uA c)⁻¹)
      have hcc : PCC term = -(wc c) / (eval a E.eD * lc c) := by
        simp only [term, map_neg, map_mul, huw_cc c, PowerSeries.constantCoeff_inv, hγc_cc c,
          huA_cc c]
        field_simp [hDa, hlc_ne c]
      set rc' := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) term
      have hterm : term = PC (PCC term) + PX * rc' := by
        have := PowerSeries.eq_shift_mul_X_add_const term; linear_combination this
      refine ⟨PC (dd c) * rc', ?_⟩
      simp only [y, hconst_123 c hc0]
      rw [sub_eq_add_neg, show -(PX ^ 2 * (PC (dd c) * uw c * (γc c)⁻¹ * (uA c)⁻¹)) =
          PX ^ 2 * (PC (dd c) * term) by simp only [term]; ring, hterm, hcc]
      simp only [map_mul]; ring
    obtain ⟨r0, hr0⟩ := h0_exp
    obtain ⟨r1, hr1⟩ := h123_exp 1 (by decide)
    obtain ⟨r2, hr2⟩ := h123_exp 2 (by decide)
    obtain ⟨r3, hr3⟩ := h123_exp 3 (by decide)
    refine ⟨y 0, y 1, y 2, y 3, r0, r1, r2, r3, ?_, hAne, hr0, ?_, ?_, ?_⟩
    · intro c; have hyc : (![y 0, y 1, y 2, y 3] : Fin 4 → PowerSeries K) c = y c := by
        fin_cases c <;> rfl
      rw [hyc]; exact hroot c
    · simpa [dd, η1] using hr1
    · simpa [dd, η2] using hr2
    · simpa [dd, η3] using hr3
  -- Extract the `PX^5` cleared identity for any `(s1, s2)` and any upper pair `(i, j)`
  -- Specifically: Step (1) `(i, j) = (2, 3)` (`up-3, up-4`) with `s2 = 0`, varying `s1` ⇒ `e0' = 0` and `w4' = 0`
  set Q2A := homogeneousComponent 2 (shiftAlg q (pderiv 7 R)) with hQ2A
  set v3 : Fin 8 → K := ![1, ξ 1, ξ 3, ξ 5, E.exitGrad a 1, 0, 0, 0]
  set v4 : Fin 8 → K := ![0, ξ 2, ξ 4, ξ 5, 0, 0, 0, 0]
  set P3 : K := eval v3 Q2A
  set P4 : K := eval v4 Q2A
  have hup34 : ∀ s1 : K,
      -(γ' ^ 2 * e0') * (lamUp 5 * (s1 * η2) + P3) * (lamUp 5 * (s1 * η2) + P4) =
      -(γ' * (ξ 1 - ξ 5) * (ξ 3 - ξ 5) * E.exitGrad a 1 * w4') * (lamUp 5 * (s1 * η2) + P4) := by
    intro s1
    obtain ⟨y0, y1, y2, y3, r0, r1, r2, r3, hroot, hAne, hy0, hy1, hy2, hy3⟩ := hmain s1 0
    set z : Fin 11 → PowerSeries K :=
      ![PC (a 0), PC (a 1) + PX * PC s1, PC (a 1) + PX * PC 0, PC (a 1) + PX * PC 1, PC (a 1),
        PC (a 2) + PX * PC (ξ 0), PC (a 2) + PX * PC (ξ 1), PC (a 2) + PX * PC (ξ 2),
        PC (a 2) + PX * PC (ξ 3), PC (a 2) + PX * PC (ξ 4), PC (a 2) + PX * PC (ξ 5)]
    set y : Fin 4 → PowerSeries K := ![y0, y1, y2, y3]
    have hcross := family_cross_dom hR hG hroot hAne 2 3
    have hupA : ∀ m, aeval (upPtY z y m 1) R - aeval (upPtY z y m 0) R =
        aeval (upPtY z y m 0) (pderiv 7 R) := fun m ↦ by
      have h := t631_slope hR (upPtY z y m 0); rwa [upPtY_update, upPtY_update] at h
    rw [hupA 2, hupA 3] at hcross
    have hWm : ∀ m : Fin 4,
        aeval (upPtY z y m 0) γ * aeval (upPtY z y m 0) R -
          aeval (upPtY z y m 0) (pderiv 7 R) * aeval (upPtY z y m 0) δ =
        aeval (upPtY z y m 0) ((X 1 - X 3) * (X 2 - X 3) * w) := fun m ↦ by
      have h := congrArg (aeval (upPtY z y m 0)) hW
      simpa [upPtY, hγdef, hδdef] using h
    set γ3 := aeval (upPtY z y 2 0) γ; set δ3 := aeval (upPtY z y 2 0) δ
    set γ4 := aeval (upPtY z y 3 0) γ; set δ4 := aeval (upPtY z y 3 0) δ
    set A3 := aeval (upPtY z y 2 0) (pderiv 7 R); set A4 := aeval (upPtY z y 3 0) (pderiv 7 R)
    set W3 := aeval (upPtY z y 2 0) ((X 1 - X 3) * (X 2 - X 3) * w)
    set W4 := aeval (upPtY z y 3 0) ((X 1 - X 3) * (X 2 - X 3) * w)
    have hkey : (δ3 * γ4 - δ4 * γ3) * A3 * A4 = (γ3 * W4) * A3 - (γ4 * W3) * A4 := by
      linear_combination γ3 * γ4 * hcross - (γ4 * A4) * hWm 2 + (γ3 * A3) * hWm 3
    -- Expand `A3`, `A4` via `aeval_ps_second`
    set w3 : Fin 8 → PowerSeries K := ![0, 0, 0, 0, r0, PC (s1 * η2) + PX * r2, PX * r3, 0]
    set w4 : Fin 8 → PowerSeries K := ![0, 0, 0, 0, PX * r1, PC (s1 * η2) + PX * r2, PX * r3, 0]
    have hpt3 : upPtY z y 2 0 = fun k ↦ PC (q k) + PX * (PC (v3 k) + PX * w3 k) := by
      funext k; fin_cases k <;>
        simp [upPtY, upIdx, upperLow, z, y, hy0, hy2, hy3, hq, O2MainConditional.loPt, v3, w3] <;> ring
    have hpt4 : upPtY z y 3 0 = fun k ↦ PC (q k) + PX * (PC (v4 k) + PX * w4 k) := by
      funext k; fin_cases k <;>
        simp [upPtY, upIdx, upperLow, z, y, hy1, hy2, hy3, hq, O2MainConditional.loPt, v4, w4] <;> ring
    obtain ⟨gA3, hgA3⟩ := aeval_ps_second (pderiv 7 R) q v3 w3 hup0
    obtain ⟨gA4, hgA4⟩ := aeval_ps_second (pderiv 7 R) q v4 w4 hup0
    have hA3e : A3 = PX ^ 2 * (PC (lamUp 5 * (s1 * η2) + P3) + PX * gA3) := by
      rw [show A3 = aeval (upPtY z y 2 0) (pderiv 7 R) from rfl, hpt3, hgA3]
      have h1 : ∑ k, eval q (pderiv k (pderiv 7 R)) * v3 k = 0 := by
        simp [Fin.sum_univ_eight, hup1, v3, hup0_lam, hupE4.1, hupE4.2.1, hupE4.2.2, hup4]
      have h2 : ∑ k, eval q (pderiv k (pderiv 7 R)) * PCC (w3 k) = lamUp 5 * (s1 * η2) := by
        simp [Fin.sum_univ_eight, hup1, w3, hup4]
      rw [h1, h2, map_zero, mul_zero, zero_add]; ring
    have hA4e : A4 = PX ^ 2 * (PC (lamUp 5 * (s1 * η2) + P4) + PX * gA4) := by
      rw [show A4 = aeval (upPtY z y 3 0) (pderiv 7 R) from rfl, hpt4, hgA4]
      have h1 : ∑ k, eval q (pderiv k (pderiv 7 R)) * v4 k = 0 := by
        simp [Fin.sum_univ_eight, hup1, v4, hup0_lam, hupE4.1, hupE4.2.1, hupE4.2.2, hup4]
      have h2 : ∑ k, eval q (pderiv k (pderiv 7 R)) * PCC (w4 k) = lamUp 5 * (s1 * η2) := by
        simp [Fin.sum_univ_eight, hup1, w4, hup4]
      rw [h1, h2, map_zero, mul_zero, zero_add]; ring
    -- Expand `W3`, `W4`
    obtain ⟨gw3, hgw3⟩ := aeval_ps_first w q (fun k ↦ PC (v3 k) + PX * w3 k)
    obtain ⟨gw4, hgw4⟩ := aeval_ps_first w q (fun k ↦ PC (v4 k) + PX * w4 k)
    have hW3e : W3 = PX ^ 3 * (PC ((ξ 1 - ξ 5) * (ξ 3 - ξ 5) * (E.exitGrad a 1 * w4')) +
        PX * (PC ((ξ 1 - ξ 5) * (ξ 3 - ξ 5)) * gw3)) := by
      have hprod : aeval (upPtY z y 2 0) (((X 1 - X 3) * (X 2 - X 3)) : MvPolynomial (Fin 8) K) =
          PX ^ 2 * PC ((ξ 1 - ξ 5) * (ξ 3 - ξ 5)) := by
        simp [upPtY, upIdx, z]; ring
      rw [show W3 = aeval (upPtY z y 2 0) (((X 1 - X 3) * (X 2 - X 3)) : MvPolynomial (Fin 8) K) * aeval (upPtY z y 2 0) w by
        simp [W3], hprod, hpt3, hgw3, hw_diag (a 1) (a 2) ea, map_zero, zero_add]
      have h1 : ∑ k, eval q (pderiv k w) * PCC (PC (v3 k) + PX * w3 k) = E.exitGrad a 1 * w4' := by
        have h0w : eval q (pderiv 0 w) = 0 := hw_d03 (a 1) (a 2) ea 0 (Or.inl rfl)
        have h3w : eval q (pderiv 3 w) = 0 := hw_d03 (a 1) (a 2) ea 3 (Or.inr rfl)
        have h1w : eval q (pderiv 1 w) = 0 := by rw [pderiv_eq_zero_of_notMem_vars hw1, map_zero]
        have h2w : eval q (pderiv 2 w) = 0 := by rw [pderiv_eq_zero_of_notMem_vars hw2, map_zero]
        simp [Fin.sum_univ_eight, v3, h0w, h1w, h2w, h3w, w4']; ring
      rw [h1]; simp only [map_mul]; ring
    have hW4e : ∃ gW4 : PowerSeries K, W4 = PX ^ 4 * gW4 := by
      have hprod : aeval (upPtY z y 3 0) (((X 1 - X 3) * (X 2 - X 3)) : MvPolynomial (Fin 8) K) =
          PX ^ 2 * PC ((ξ 2 - ξ 5) * (ξ 4 - ξ 5)) := by
        simp [upPtY, upIdx, z]; ring
      refine ⟨PC ((ξ 2 - ξ 5) * (ξ 4 - ξ 5)) * gw4, ?_⟩
      rw [show W4 = aeval (upPtY z y 3 0) (((X 1 - X 3) * (X 2 - X 3)) : MvPolynomial (Fin 8) K) * aeval (upPtY z y 3 0) w by
        simp [W4], hprod, hpt4, hgw4, hw_diag (a 1) (a 2) ea, map_zero, zero_add]
      have h1 : ∑ k, eval q (pderiv k w) * PCC (PC (v4 k) + PX * w4 k) = 0 := by
        have h0w : eval q (pderiv 0 w) = 0 := hw_d03 (a 1) (a 2) ea 0 (Or.inl rfl)
        have h3w : eval q (pderiv 3 w) = 0 := hw_d03 (a 1) (a 2) ea 3 (Or.inr rfl)
        have h1w : eval q (pderiv 1 w) = 0 := by rw [pderiv_eq_zero_of_notMem_vars hw1, map_zero]
        have h2w : eval q (pderiv 2 w) = 0 := by rw [pderiv_eq_zero_of_notMem_vars hw2, map_zero]
        simp [Fin.sum_univ_eight, v4, h0w, h1w, h2w, h3w]
      rw [h1, map_zero, zero_add]; ring
    obtain ⟨gW4, hgW4⟩ := hW4e
    -- Expand `γ3, δ3, γ4, δ4` to order `PX`
    obtain ⟨gγ3, hgγ3⟩ := aeval_ps_first γ q (fun k ↦ PC (v3 k) + PX * w3 k)
    obtain ⟨gδ3, hgδ3⟩ := aeval_ps_first δ q (fun k ↦ PC (v3 k) + PX * w3 k)
    obtain ⟨gγ4, hgγ4⟩ := aeval_ps_first γ q (fun k ↦ PC (v4 k) + PX * w4 k)
    obtain ⟨gδ4, hgδ4⟩ := aeval_ps_first δ q (fun k ↦ PC (v4 k) + PX * w4 k)
    have hγ3e : γ3 = PC γ' + PX * (PC (eval a' (pderiv 0 E.eD) + eval a' (pderiv 1 E.eD) * ξ 5) + PX * gγ3) := by
      rw [show γ3 = aeval (upPtY z y 2 0) γ from rfl, hpt3, hgγ3, hγdef, hq]
      have hev : eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb03 E.eD) = γ' := by
        simpa [γ', ha', ExitData.upA] using eval_loPt_rename_emb03 a' 0 E.eD
      rw [hev]; congr 3
      rw [Fin.sum_univ_eight]
      simp [pderiv_rename_emb03 d2, v3, show eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb03 (pderiv 0 E.eD)) =
        eval a' (pderiv 0 E.eD) by simpa [ha', ExitData.upA] using eval_loPt_rename_emb03 a' 0 (pderiv 0 E.eD),
        show eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb03 (pderiv 1 E.eD)) =
        eval a' (pderiv 1 E.eD) by simpa [ha', ExitData.upA] using eval_loPt_rename_emb03 a' 0 (pderiv 1 E.eD)]
    have hδ3e : δ3 = PC (eval a' E.eN) + PX * (PC (eval a' (pderiv 0 E.eN) + eval a' (pderiv 1 E.eN) * ξ 5) + PX * gδ3) := by
      rw [show δ3 = aeval (upPtY z y 2 0) δ from rfl, hpt3, hgδ3, hδdef, hq]
      have hev : eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb03 E.eN) = eval a' E.eN := by
        simpa [ha', ExitData.upA] using eval_loPt_rename_emb03 a' 0 E.eN
      rw [hev]; congr 3
      rw [Fin.sum_univ_eight]
      simp [pderiv_rename_emb03 n2, v3, show eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb03 (pderiv 0 E.eN)) =
        eval a' (pderiv 0 E.eN) by simpa [ha', ExitData.upA] using eval_loPt_rename_emb03 a' 0 (pderiv 0 E.eN),
        show eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb03 (pderiv 1 E.eN)) =
        eval a' (pderiv 1 E.eN) by simpa [ha', ExitData.upA] using eval_loPt_rename_emb03 a' 0 (pderiv 1 E.eN)]
    have hγ4e : γ4 = PC γ' + PX * (PC (eval a' (pderiv 1 E.eD) * ξ 5) + PX * gγ4) := by
      rw [show γ4 = aeval (upPtY z y 3 0) γ from rfl, hpt4, hgγ4, hγdef, hq]
      have hev : eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb03 E.eD) = γ' := by
        simpa [γ', ha', ExitData.upA] using eval_loPt_rename_emb03 a' 0 E.eD
      rw [hev]; congr 3
      rw [Fin.sum_univ_eight]
      simp [pderiv_rename_emb03 d2, v4, show eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb03 (pderiv 1 E.eD)) =
        eval a' (pderiv 1 E.eD) by simpa [ha', ExitData.upA] using eval_loPt_rename_emb03 a' 0 (pderiv 1 E.eD)]
    have hδ4e : δ4 = PC (eval a' E.eN) + PX * (PC (eval a' (pderiv 1 E.eN) * ξ 5) + PX * gδ4) := by
      rw [show δ4 = aeval (upPtY z y 3 0) δ from rfl, hpt4, hgδ4, hδdef, hq]
      have hev : eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb03 E.eN) = eval a' E.eN := by
        simpa [ha', ExitData.upA] using eval_loPt_rename_emb03 a' 0 E.eN
      rw [hev]; congr 3
      rw [Fin.sum_univ_eight]
      simp [pderiv_rename_emb03 n2, v4, show eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb03 (pderiv 1 E.eN)) =
        eval a' (pderiv 1 E.eN) by simpa [ha', ExitData.upA] using eval_loPt_rename_emb03 a' 0 (pderiv 1 E.eN)]
    have hdet : ∃ gd : PowerSeries K, δ3 * γ4 - δ4 * γ3 = PX * (PC (-(γ' ^ 2 * e0')) + PX * gd) := by
      have hwr : eval a' (pderiv 0 E.eN) * γ' - eval a' E.eN * eval a' (pderiv 0 E.eD) = -(γ' ^ 2 * e0') := by
        have hDu' : eval a' E.eD ≠ 0 := hDu
        rw [show e0' = E.exitGrad a' 0 from rfl, ExitData.exitGrad, ExitData.exitAt]
        simp only [γ']; field_simp [hDu']; ring
      refine ⟨(PC (eval a' (pderiv 0 E.eN) + eval a' (pderiv 1 E.eN) * ξ 5) + PX * gδ3) *
            (PC (eval a' (pderiv 1 E.eD) * ξ 5) + PX * gγ4) -
          (PC (eval a' (pderiv 1 E.eN) * ξ 5) + PX * gδ4) *
            (PC (eval a' (pderiv 0 E.eD) + eval a' (pderiv 1 E.eD) * ξ 5) + PX * gγ3) +
          PC γ' * gδ3 + PC (eval a' E.eN) * gγ4 - PC γ' * gδ4 - PC (eval a' E.eN) * gγ3, ?_⟩
      rw [hγ3e, hδ3e, hγ4e, hδ4e, ← hwr]
      simp only [map_sub, map_mul, map_add]; ring
    obtain ⟨gd, hgd⟩ := hdet
    rw [hgd, hA3e, hA4e, hgW4, hW3e, hγ4e] at hkey
    have hkey5 : PX ^ 5 * (
        (PC (-(γ' ^ 2 * e0')) + PX * gd) *
          (PC (lamUp 5 * (s1 * η2) + P3) + PX * gA3) *
          (PC (lamUp 5 * (s1 * η2) + P4) + PX * gA4) -
        (γ3 * PX * gW4 * (PC (lamUp 5 * (s1 * η2) + P3) + PX * gA3) -
          (PC γ' + PX * (PC (eval a' (pderiv 1 E.eD) * ξ 5) + PX * gγ4)) *
            (PC ((ξ 1 - ξ 5) * (ξ 3 - ξ 5) * (E.exitGrad a 1 * w4')) +
              PX * (PC ((ξ 1 - ξ 5) * (ξ 3 - ξ 5)) * gw3)) *
            (PC (lamUp 5 * (s1 * η2) + P4) + PX * gA4))) = 0 := by
      linear_combination hkey
    have hcc := congrArg PCC ((mul_eq_zero.mp hkey5).resolve_left (pow_ne_zero 5 PowerSeries.X_ne_zero))
    simp only [map_sub, map_mul, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
      zero_mul, mul_zero, add_zero, zero_sub, map_zero] at hcc
    linear_combination hcc
  -- Deduce `e0' = 0` from `diff2_0` of `hup34`
  have he0' : e0' = 0 := by
    have h := diff2_0_643 (f := fun s ↦
      -(γ' ^ 2 * e0') * (lamUp 5 * (s * η2) + P3) * (lamUp 5 * (s * η2) + P4) +
      (γ' * (ξ 1 - ξ 5) * (ξ 3 - ξ 5) * E.exitGrad a 1 * w4') * (lamUp 5 * (s * η2) + P4))
      (fun s ↦ by linear_combination hup34 s)
    have hfac : (-2 * γ' ^ 2 * (lamUp 5 * η2) ^ 2) * e0' = 0 := by linear_combination h
    exact (mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hDu))
        (pow_ne_zero 2 (mul_ne_zero hup5 hη2_ne)))
  -- Deduce `w4' = 0` from `diff1_0` of `hup34` with `e0' = 0`
  have hw4' : w4' = 0 := by
    have h := diff1_0_643 (f := fun s ↦
      (γ' * (ξ 1 - ξ 5) * (ξ 3 - ξ 5) * E.exitGrad a 1 * w4') * (lamUp 5 * (s * η2) + P4))
      (fun s ↦ by have hs := hup34 s; rw [he0'] at hs; linear_combination hs)
    have hfac : (γ' * (ξ 1 - ξ 5) * (ξ 3 - ξ 5) * E.exitGrad a 1 * lamUp 5 * η2) * w4' = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hDu hξ15) hξ35) hc3) hup5) hη2_ne)
  -- Step (2): `(i, j) = (0, 1)` (`up-1, up-2`) with `s1 = s2 = t`, varying `t` ⇒ `e1' = 0`!
  have hQ2A_aff0 : Aff 0 Q2A := by
    have hMA : PolyMA (shiftAlg q (pderiv 7 R)) := by
      rw [← trAt_eq_shiftAlg (fun v ↦ (aff_pderiv 7 (aff_of_degreeOf_le (hR v))).degreeOf_le)]
      exact polyMA_trAt q (pderiv 7 R)
    exact aff_of_degreeOf_le (O2Thm5Tower.polyMA_homogeneousComponent hMA 2 0)
  set v10 : Fin 8 → K := ![0, ξ 0, ξ 1, ξ 2, E.exitGrad a 1, 0, 0, 0]
  set v20 : Fin 8 → K := ![0, ξ 0, ξ 3, ξ 4, E.exitGrad a 1, 0, 0, 0]
  set B1 : K := eval (Function.update v10 0 0) (pderiv 0 Q2A)
  set C1 : K := eval (Function.update v10 0 0) (zs 0 Q2A)
  set B2 : K := eval (Function.update v20 0 0) (pderiv 0 Q2A)
  set C2 : K := eval (Function.update v20 0 0) (zs 0 Q2A)
  have hup12 : ∀ t : K,
      -(γ' ^ 2 * e1' * (ξ 2 - ξ 4)) *
        (lamUp 5 * (t ^ 2 * η1 - t * η2) + (t * B1 + C1)) *
        (lamUp 5 * (t ^ 2 * η1 - t * η3) + (t * B2 + C2)) = 0 := by
    intro t
    obtain ⟨y0, y1, y2, y3, r0, r1, r2, r3, hroot, hAne, hy0, hy1, hy2, hy3⟩ := hmain t t
    set z : Fin 11 → PowerSeries K :=
      ![PC (a 0), PC (a 1) + PX * PC t, PC (a 1) + PX * PC t, PC (a 1) + PX * PC 1, PC (a 1),
        PC (a 2) + PX * PC (ξ 0), PC (a 2) + PX * PC (ξ 1), PC (a 2) + PX * PC (ξ 2),
        PC (a 2) + PX * PC (ξ 3), PC (a 2) + PX * PC (ξ 4), PC (a 2) + PX * PC (ξ 5)]
    set y : Fin 4 → PowerSeries K := ![y0, y1, y2, y3]
    have hcross := family_cross_dom hR hG hroot hAne 0 1
    have hupA : ∀ m, aeval (upPtY z y m 1) R - aeval (upPtY z y m 0) R =
        aeval (upPtY z y m 0) (pderiv 7 R) := fun m ↦ by
      have h := t631_slope hR (upPtY z y m 0); rwa [upPtY_update, upPtY_update] at h
    rw [hupA 0, hupA 1] at hcross
    have hWm : ∀ m : Fin 4,
        aeval (upPtY z y m 0) γ * aeval (upPtY z y m 0) R -
          aeval (upPtY z y m 0) (pderiv 7 R) * aeval (upPtY z y m 0) δ =
        aeval (upPtY z y m 0) ((X 1 - X 3) * (X 2 - X 3) * w) := fun m ↦ by
      have h := congrArg (aeval (upPtY z y m 0)) hW
      simpa [upPtY, hγdef, hδdef] using h
    set γ1 := aeval (upPtY z y 0 0) γ; set δ1 := aeval (upPtY z y 0 0) δ
    set γ2 := aeval (upPtY z y 1 0) γ; set δ2 := aeval (upPtY z y 1 0) δ
    set A1 := aeval (upPtY z y 0 0) (pderiv 7 R); set A2 := aeval (upPtY z y 1 0) (pderiv 7 R)
    set W1 := aeval (upPtY z y 0 0) ((X 1 - X 3) * (X 2 - X 3) * w)
    set W2 := aeval (upPtY z y 1 0) ((X 1 - X 3) * (X 2 - X 3) * w)
    have hkey : (δ1 * γ2 - δ2 * γ1) * A1 * A2 = (γ1 * W2) * A1 - (γ2 * W1) * A2 := by
      linear_combination γ1 * γ2 * hcross - (γ2 * A2) * hWm 0 + (γ1 * A1) * hWm 1
    set v1 : Fin 8 → K := Function.update v10 0 t
    set v2 : Fin 8 → K := Function.update v20 0 t
    set w1 : Fin 8 → PowerSeries K := ![0, 0, 0, 0, r0, PC (t * t * η1) + PX * r1, PC (t * η2) + PX * r2, 0]
    set w2 : Fin 8 → PowerSeries K := ![0, 0, 0, 0, r0, PC (t * t * η1) + PX * r1, PC (t * η3) + PX * r3, 0]
    have hpt1 : upPtY z y 0 0 = fun k ↦ PC (q k) + PX * (PC (v1 k) + PX * w1 k) := by
      funext k; fin_cases k <;>
        simp [upPtY, upIdx, upperLow, z, y, hy0, hy1, hy2, hq, O2MainConditional.loPt, v1, v10, w1] <;> ring
    have hpt2 : upPtY z y 1 0 = fun k ↦ PC (q k) + PX * (PC (v2 k) + PX * w2 k) := by
      funext k; fin_cases k <;>
        simp [upPtY, upIdx, upperLow, z, y, hy0, hy1, hy3, hq, O2MainConditional.loPt, v2, v20, w2] <;> ring
    obtain ⟨gA1, hgA1⟩ := aeval_ps_second (pderiv 7 R) q v1 w1 hup0
    obtain ⟨gA2, hgA2⟩ := aeval_ps_second (pderiv 7 R) q v2 w2 hup0
    have hA1e : A1 = PX ^ 2 * (PC (lamUp 5 * (t ^ 2 * η1 - t * η2) + (t * B1 + C1)) + PX * gA1) := by
      rw [show A1 = aeval (upPtY z y 0 0) (pderiv 7 R) from rfl, hpt1, hgA1]
      have h1 : ∑ k, eval q (pderiv k (pderiv 7 R)) * v1 k = 0 := by
        simp [Fin.sum_univ_eight, hup1, v1, v10, hup0_lam, hupE4.1, hupE4.2.1, hupE4.2.2, hup4]
      have h2 : ∑ k, eval q (pderiv k (pderiv 7 R)) * PCC (w1 k) = lamUp 5 * (t ^ 2 * η1 - t * η2) := by
        simp [Fin.sum_univ_eight, hup1, w1, hup4, hup6]; ring
      have hq1 : eval v1 Q2A = t * B1 + C1 := quad_affine_in_slot0 hQ2A_aff0 v10 t
      rw [h1, h2, hq1, map_zero, mul_zero, zero_add]; ring
    have hA2e : A2 = PX ^ 2 * (PC (lamUp 5 * (t ^ 2 * η1 - t * η3) + (t * B2 + C2)) + PX * gA2) := by
      rw [show A2 = aeval (upPtY z y 1 0) (pderiv 7 R) from rfl, hpt2, hgA2]
      have h1 : ∑ k, eval q (pderiv k (pderiv 7 R)) * v2 k = 0 := by
        simp [Fin.sum_univ_eight, hup1, v2, v20, hup0_lam, hupE4.1, hupE4.2.1, hupE4.2.2, hup4]
      have h2 : ∑ k, eval q (pderiv k (pderiv 7 R)) * PCC (w2 k) = lamUp 5 * (t ^ 2 * η1 - t * η3) := by
        simp [Fin.sum_univ_eight, hup1, w2, hup4, hup6]; ring
      have hq2 : eval v2 Q2A = t * B2 + C2 := quad_affine_in_slot0 hQ2A_aff0 v20 t
      rw [h1, h2, hq2, map_zero, mul_zero, zero_add]; ring
    -- `W1, W2` are `O(PX^4)` because `w4' = 0`!
    obtain ⟨gw1, hgw1⟩ := aeval_ps_first w q (fun k ↦ PC (v1 k) + PX * w1 k)
    obtain ⟨gw2, hgw2⟩ := aeval_ps_first w q (fun k ↦ PC (v2 k) + PX * w2 k)
    have hW1e : ∃ gW1 : PowerSeries K, W1 = PX ^ 4 * gW1 := by
      have hprod : aeval (upPtY z y 0 0) (((X 1 - X 3) * (X 2 - X 3)) : MvPolynomial (Fin 8) K) =
          PX ^ 2 * PC ((ξ 0 - ξ 2) * (ξ 1 - ξ 2)) := by simp [upPtY, upIdx, z]; ring
      refine ⟨PC ((ξ 0 - ξ 2) * (ξ 1 - ξ 2)) * gw1, ?_⟩
      rw [show W1 = aeval (upPtY z y 0 0) (((X 1 - X 3) * (X 2 - X 3)) : MvPolynomial (Fin 8) K) * aeval (upPtY z y 0 0) w by
        simp [W1], hprod, hpt1, hgw1, hw_diag (a 1) (a 2) ea, map_zero, zero_add]
      have h1 : ∑ k, eval q (pderiv k w) * PCC (PC (v1 k) + PX * w1 k) = 0 := by
        have h0w : eval q (pderiv 0 w) = 0 := hw_d03 (a 1) (a 2) ea 0 (Or.inl rfl)
        have h3w : eval q (pderiv 3 w) = 0 := hw_d03 (a 1) (a 2) ea 3 (Or.inr rfl)
        have h1w : eval q (pderiv 1 w) = 0 := by rw [pderiv_eq_zero_of_notMem_vars hw1, map_zero]
        have h2w : eval q (pderiv 2 w) = 0 := by rw [pderiv_eq_zero_of_notMem_vars hw2, map_zero]
        simp [Fin.sum_univ_eight, v1, v10, h0w, h1w, h2w, h3w, show eval q (pderiv 4 w) = 0 from hw4']
      rw [h1, map_zero, zero_add]; ring
    have hW2e : ∃ gW2 : PowerSeries K, W2 = PX ^ 4 * gW2 := by
      have hprod : aeval (upPtY z y 1 0) (((X 1 - X 3) * (X 2 - X 3)) : MvPolynomial (Fin 8) K) =
          PX ^ 2 * PC ((ξ 0 - ξ 4) * (ξ 3 - ξ 4)) := by simp [upPtY, upIdx, z]; ring
      refine ⟨PC ((ξ 0 - ξ 4) * (ξ 3 - ξ 4)) * gw2, ?_⟩
      rw [show W2 = aeval (upPtY z y 1 0) (((X 1 - X 3) * (X 2 - X 3)) : MvPolynomial (Fin 8) K) * aeval (upPtY z y 1 0) w by
        simp [W2], hprod, hpt2, hgw2, hw_diag (a 1) (a 2) ea, map_zero, zero_add]
      have h1 : ∑ k, eval q (pderiv k w) * PCC (PC (v2 k) + PX * w2 k) = 0 := by
        have h0w : eval q (pderiv 0 w) = 0 := hw_d03 (a 1) (a 2) ea 0 (Or.inl rfl)
        have h3w : eval q (pderiv 3 w) = 0 := hw_d03 (a 1) (a 2) ea 3 (Or.inr rfl)
        have h1w : eval q (pderiv 1 w) = 0 := by rw [pderiv_eq_zero_of_notMem_vars hw1, map_zero]
        have h2w : eval q (pderiv 2 w) = 0 := by rw [pderiv_eq_zero_of_notMem_vars hw2, map_zero]
        simp [Fin.sum_univ_eight, v2, v20, h0w, h1w, h2w, h3w, show eval q (pderiv 4 w) = 0 from hw4']
      rw [h1, map_zero, zero_add]; ring
    obtain ⟨gW1, hgW1⟩ := hW1e
    obtain ⟨gW2, hgW2⟩ := hW2e
    -- Expand `δ1 * γ2 - δ2 * γ1 = PX * (-(γ'^2 * e1' * (ξ 2 - ξ 4)) + PX * gd)`
    obtain ⟨gγ1, hgγ1⟩ := aeval_ps_first γ q (fun k ↦ PC (v1 k) + PX * w1 k)
    obtain ⟨gδ1, hgδ1⟩ := aeval_ps_first δ q (fun k ↦ PC (v1 k) + PX * w1 k)
    obtain ⟨gγ2, hgγ2⟩ := aeval_ps_first γ q (fun k ↦ PC (v2 k) + PX * w2 k)
    obtain ⟨gδ2, hgδ2⟩ := aeval_ps_first δ q (fun k ↦ PC (v2 k) + PX * w2 k)
    have hγ1e : γ1 = PC γ' + PX * (PC (eval a' (pderiv 0 E.eD) * t + eval a' (pderiv 1 E.eD) * ξ 2) + PX * gγ1) := by
      rw [show γ1 = aeval (upPtY z y 0 0) γ from rfl, hpt1, hgγ1, hγdef, hq]
      have hev : eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb03 E.eD) = γ' := by
        simpa [γ', ha', ExitData.upA] using eval_loPt_rename_emb03 a' 0 E.eD
      rw [hev]; congr 3; rw [Fin.sum_univ_eight]
      simp [pderiv_rename_emb03 d2, v1, v10,
        show eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb03 (pderiv 0 E.eD)) =
          eval a' (pderiv 0 E.eD) by simpa [ha', ExitData.upA] using eval_loPt_rename_emb03 a' 0 (pderiv 0 E.eD),
        show eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb03 (pderiv 1 E.eD)) =
          eval a' (pderiv 1 E.eD) by simpa [ha', ExitData.upA] using eval_loPt_rename_emb03 a' 0 (pderiv 1 E.eD)]
    have hδ1e : δ1 = PC (eval a' E.eN) + PX * (PC (eval a' (pderiv 0 E.eN) * t + eval a' (pderiv 1 E.eN) * ξ 2) + PX * gδ1) := by
      rw [show δ1 = aeval (upPtY z y 0 0) δ from rfl, hpt1, hgδ1, hδdef, hq]
      have hev : eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb03 E.eN) = eval a' E.eN := by
        simpa [ha', ExitData.upA] using eval_loPt_rename_emb03 a' 0 E.eN
      rw [hev]; congr 3; rw [Fin.sum_univ_eight]
      simp [pderiv_rename_emb03 n2, v1, v10,
        show eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb03 (pderiv 0 E.eN)) =
          eval a' (pderiv 0 E.eN) by simpa [ha', ExitData.upA] using eval_loPt_rename_emb03 a' 0 (pderiv 0 E.eN),
        show eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb03 (pderiv 1 E.eN)) =
          eval a' (pderiv 1 E.eN) by simpa [ha', ExitData.upA] using eval_loPt_rename_emb03 a' 0 (pderiv 1 E.eN)]
    have hγ2e : γ2 = PC γ' + PX * (PC (eval a' (pderiv 0 E.eD) * t + eval a' (pderiv 1 E.eD) * ξ 4) + PX * gγ2) := by
      rw [show γ2 = aeval (upPtY z y 1 0) γ from rfl, hpt2, hgγ2, hγdef, hq]
      have hev : eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb03 E.eD) = γ' := by
        simpa [γ', ha', ExitData.upA] using eval_loPt_rename_emb03 a' 0 E.eD
      rw [hev]; congr 3; rw [Fin.sum_univ_eight]
      simp [pderiv_rename_emb03 d2, v2, v20,
        show eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb03 (pderiv 0 E.eD)) =
          eval a' (pderiv 0 E.eD) by simpa [ha', ExitData.upA] using eval_loPt_rename_emb03 a' 0 (pderiv 0 E.eD),
        show eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb03 (pderiv 1 E.eD)) =
          eval a' (pderiv 1 E.eD) by simpa [ha', ExitData.upA] using eval_loPt_rename_emb03 a' 0 (pderiv 1 E.eD)]
    have hδ2e : δ2 = PC (eval a' E.eN) + PX * (PC (eval a' (pderiv 0 E.eN) * t + eval a' (pderiv 1 E.eN) * ξ 4) + PX * gδ2) := by
      rw [show δ2 = aeval (upPtY z y 1 0) δ from rfl, hpt2, hgδ2, hδdef, hq]
      have hev : eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb03 E.eN) = eval a' E.eN := by
        simpa [ha', ExitData.upA] using eval_loPt_rename_emb03 a' 0 E.eN
      rw [hev]; congr 3; rw [Fin.sum_univ_eight]
      simp [pderiv_rename_emb03 n2, v2, v20,
        show eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb03 (pderiv 0 E.eN)) =
          eval a' (pderiv 0 E.eN) by simpa [ha', ExitData.upA] using eval_loPt_rename_emb03 a' 0 (pderiv 0 E.eN),
        show eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb03 (pderiv 1 E.eN)) =
          eval a' (pderiv 1 E.eN) by simpa [ha', ExitData.upA] using eval_loPt_rename_emb03 a' 0 (pderiv 1 E.eN)]
    have hdet : ∃ gd : PowerSeries K, δ1 * γ2 - δ2 * γ1 =
        PX * (PC (-(γ' ^ 2 * e1' * (ξ 2 - ξ 4))) + PX * gd) := by
      have hwr1 : eval a' (pderiv 1 E.eN) * γ' - eval a' E.eN * eval a' (pderiv 1 E.eD) = -(γ' ^ 2 * e1') := by
        have hDu' : eval a' E.eD ≠ 0 := hDu
        rw [show e1' = E.exitGrad a' 1 from rfl, ExitData.exitGrad, ExitData.exitAt]
        simp only [γ']; field_simp [hDu']; ring
      refine ⟨(PC (eval a' (pderiv 0 E.eN) * t + eval a' (pderiv 1 E.eN) * ξ 2) + PX * gδ1) *
            (PC (eval a' (pderiv 0 E.eD) * t + eval a' (pderiv 1 E.eD) * ξ 4) + PX * gγ2) -
          (PC (eval a' (pderiv 0 E.eN) * t + eval a' (pderiv 1 E.eN) * ξ 4) + PX * gδ2) *
            (PC (eval a' (pderiv 0 E.eD) * t + eval a' (pderiv 1 E.eD) * ξ 2) + PX * gγ1) +
          PC γ' * gδ1 + PC (eval a' E.eN) * gγ2 - PC γ' * gδ2 - PC (eval a' E.eN) * gγ1, ?_⟩
      rw [hγ1e, hδ1e, hγ2e, hδ2e]
      have h0eq : (PC ((eval a' (pderiv 1 E.eN) * γ' - eval a' E.eN * eval a' (pderiv 1 E.eD)) * (ξ 2 - ξ 4)) :
          PowerSeries K) = PC (-(γ' ^ 2 * e1' * (ξ 2 - ξ 4))) := by
        rw [hwr1]; congr 1; ring
      rw [← h0eq]; simp only [map_sub, map_mul, map_add]; ring
    obtain ⟨gd, hgd⟩ := hdet
    rw [hgd, hA1e, hA2e, hgW1, hgW2] at hkey
    have hkey5 : PX ^ 5 * (
        (PC (-(γ' ^ 2 * e1' * (ξ 2 - ξ 4))) + PX * gd) *
          (PC (lamUp 5 * (t ^ 2 * η1 - t * η2) + (t * B1 + C1)) + PX * gA1) *
          (PC (lamUp 5 * (t ^ 2 * η1 - t * η3) + (t * B2 + C2)) + PX * gA2) -
        (γ1 * PX * gW2 * (PC (lamUp 5 * (t ^ 2 * η1 - t * η2) + (t * B1 + C1)) + PX * gA1) -
          γ2 * PX * gW1 * (PC (lamUp 5 * (t ^ 2 * η1 - t * η3) + (t * B2 + C2)) + PX * gA2))) = 0 := by
      linear_combination hkey
    have hcc := congrArg PCC ((mul_eq_zero.mp hkey5).resolve_left (pow_ne_zero 5 PowerSeries.X_ne_zero))
    simp only [map_sub, map_mul, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
      zero_mul, mul_zero, add_zero, sub_zero, map_zero] at hcc
    exact hcc
  have h4 := diff4_0 (f := fun t ↦
    -(γ' ^ 2 * e1' * (ξ 2 - ξ 4)) *
      (lamUp 5 * (t ^ 2 * η1 - t * η2) + (t * B1 + C1)) *
      (lamUp 5 * (t ^ 2 * η1 - t * η3) + (t * B2 + C2))) hup12
  have hfac : (-24 * γ' ^ 2 * (ξ 2 - ξ 4) * (lamUp 5 * η1) ^ 2) * e1' = 0 := by
    linear_combination h4
  exact (mul_eq_zero.mp hfac).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hDu)) hξ24)
      (pow_ne_zero 2 (mul_ne_zero hup5 hη1_ne)))

/-- **O2F-82, Proposition 64.3 (`Prop64_3W`)** (characteristic zero). -/
theorem prop64_3W : Prop64_3W (K := K) := by
  intro R E hS hE4 hZ4 n2 d2 hW1 hL
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hD := hS.eD; have hR := hS.ma; have hα := hS.ord.1
  set γ := rename emb03 E.eD with hγdef
  set δ := rename emb03 E.eN with hδdef
  set N := γ * X 7 + δ with hNdef
  set W := γ * R - pderiv 7 R * N with hWdef
  have hγv : ∀ v : Fin 8, v ≠ 0 → v ≠ 3 → v ∉ γ.vars := fun v hv0 hv3 ↦
    notMem_vars_rename_emb03 (notMem_vars_of_pderiv_eq_zero d2) hv0 hv3
  have hδv : ∀ v : Fin 8, v ≠ 0 → v ≠ 3 → v ∉ δ.vars := fun v hv0 hv3 ↦
    notMem_vars_rename_emb03 (notMem_vars_of_pderiv_eq_zero n2) hv0 hv3
  have hA : ∀ v, Aff v R := fun v ↦ aff_of_degreeOf_le (hR v)
  obtain ⟨hRe, hA7⟩ := (hA 7).eq
  have hWe : W = γ * (R - X 7 * pderiv 7 R) - δ * pderiv 7 R := by rw [hWdef, hNdef]; ring
  have hB7 : (7 : Fin 8) ∉ (R - X 7 * pderiv 7 R).vars := by
    rw [show R - X 7 * pderiv 7 R = zs 7 R by linear_combination hRe]; exact notMem_vars_zs_self 7 R
  have hW7 : (7 : Fin 8) ∉ W.vars := by
    rw [hWe]
    exact notMem_vars_sub (notMem_vars_mul' (hγv 7 (by decide) (by decide)) hB7)
      (notMem_vars_mul' (hδv 7 (by decide) (by decide)) hA7)
  have hWaff : ∀ v : Fin 8, v ≠ 0 → v ≠ 3 → v ≠ 7 → Aff v W := fun v hv0 hv3 hv7 ↦ by
    rw [hWe]
    exact aff_sub (aff_mul_free (hγv v hv0 hv3) (by
        rw [show R - X 7 * pderiv 7 R = zs 7 R by linear_combination hRe]; exact aff_zs hv7.symm (hA v)))
      (aff_mul_free (hδv v hv0 hv3) (aff_pderiv 7 (hA v)))
  obtain ⟨gL, hgL, hgenL⟩ := hL
  have hg' : gL * E.eD ≠ 0 := mul_ne_zero hgL hD
  have hjet : ∀ a, eval a (gL * E.eD) ≠ 0 →
      eval (O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a)) W = 0 ∧
      (∀ k, eval (O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a)) (pderiv k W) = 0) ∧
      (∀ k l, eval (O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a)) (pderiv l (pderiv k W)) = 0) := by
    intro a ha; rw [map_mul] at ha
    exact eval_jet_of_shift_mem (shift_W03_mem hR hα E d2 n2 a (right_ne_zero_of_mul ha)
      (hgenL a (left_ne_zero_of_mul ha)))
  have hlev : ∀ F : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ F.vars →
      (∀ a, eval a (gL * E.eD) ≠ 0 → eval (O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a)) F = 0) →
      tauB 1 2 3 (tauB 4 5 6 F) = 0 := by
    intro F hF7 hF
    refine tauB_tauB_eq_zero_of_rename
      (eq_zero_of_generic_level hg' (notMem_three_vars_rename_levelMap hF7)
        (fun a ↦ E.exitAt a) fun a ha ↦ ?_)
    rw [eval_rename, ← loPt_eq_zlev]; exact hF a ha
  obtain ⟨w, hw1, hw2, hw7, hw4, hw5, hw6, hwdiag, hWw⟩ :=
    wform_03 (hWaff 1 (by decide) (by decide) (by decide))
      (hWaff 2 (by decide) (by decide) (by decide))
      (hWaff 4 (by decide) (by decide) (by decide))
      (hWaff 5 (by decide) (by decide) (by decide))
      (hWaff 6 (by decide) (by decide) (by decide))
      hW7 (hlev W hW7 fun a ha ↦ (hjet a ha).1)
      (fun k ↦ hlev _ (notMem_vars_pderiv k hW7) fun a ha ↦ (hjet a ha).2.1 k)
      (fun k l ↦ hlev _ (notMem_vars_pderiv l (notMem_vars_pderiv k hW7)) fun a ha ↦ (hjet a ha).2.2 k l)
  by_cases hw0 : w = 0
  · rw [hw0, mul_zero] at hWw
    exact linFactor03_of_W_zero hD n2 d2 hWw
  exfalso
  -- Since `w ≠ 0`, `tauB 4 5 6 (pderiv 4 w) ≠ 0 ∨ tauB 4 5 6 (pderiv 5 w) ≠ 0`
  have hwd : tauB 4 5 6 (pderiv 4 w) ≠ 0 ∨ tauB 4 5 6 (pderiv 5 w) ≠ 0 := by
    by_contra hc; push Not at hc
    exact hw0 (block_zero (i := 4) (j := 5) (c := 6) (by decide) (by decide) (by decide)
      hw4 hw5 hw6 hwdiag hc.1 hc.2)
  set diag3 : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 3) K :=
    aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K) with hdiag3
  have hdiag_inj : ∀ F : MvPolynomial (Fin 8) K,
      (1 : Fin 8) ∉ F.vars → (2 : Fin 8) ∉ F.vars → (7 : Fin 8) ∉ F.vars →
      (4 : Fin 8) ∉ F.vars → (5 : Fin 8) ∉ F.vars → diag3 F = 0 → F = 0 := by
    intro F h1 h2 h7 h4 h5 h0
    have hback : aeval ![X 0, X 3, X 6] (diag3 F) = F := by
      rw [← AlgHom.comp_apply, comp_aeval]
      have := hom_congr_vars
        (f₁ := (aeval (fun v : Fin 8 ↦ aeval ![(X 0 : MvPolynomial (Fin 8) K), X 3, X 6]
          ((![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K) v))).toRingHom)
        (f₂ := RingHom.id _) (p₁ := F) (p₂ := F) (RingHom.ext fun r ↦ by simp)
        (fun i hi _ ↦ by
          fin_cases i
          · simp
          · exact absurd hi h1
          · exact absurd hi h2
          · simp
          · exact absurd hi h4
          · exact absurd hi h5
          · simp
          · exact absurd hi h7) rfl
      simpa using this
    rw [← hback, h0, map_zero]
  have hdiag_tau : ∀ F : MvPolynomial (Fin 8) K, diag3 (tauB 4 5 6 F) = diag3 F := fun F ↦ by
    rw [hdiag3, tauB, ← AlgHom.comp_apply, comp_aeval]
    refine congrArg (fun f ↦ aeval f F) (funext fun i ↦ ?_)
    fin_cases i <;> simp [Function.update]
  have htau45 : ∀ (F : MvPolynomial (Fin 8) K) (v : Fin 8), (v = 4 ∨ v = 5) → v ∉ (tauB 4 5 6 F).vars := by
    intro F v hv
    refine notMem_vars_aeval fun i _ hi ↦ ?_
    rcases hv with rfl | rfl <;> (fin_cases i <;> simp [Function.update, vars_X] at hi)
  obtain ⟨kw, hkw_mem, hkw_ne⟩ : ∃ kw : Fin 8, (kw = 4 ∨ kw = 5) ∧ diag3 (pderiv kw w) ≠ 0 := by
    rcases hwd with h4 | h5
    · refine ⟨4, Or.inl rfl, fun h0 ↦ h4 (hdiag_inj _ ?_ ?_ ?_ ?_ ?_ (by rwa [hdiag_tau]))⟩
      · exact (loc_tauB (by decide) (by decide) (by decide)).notMem (notMem_vars_pderiv 4 hw1)
      · exact (loc_tauB (by decide) (by decide) (by decide)).notMem (notMem_vars_pderiv 4 hw2)
      · exact (loc_tauB (by decide) (by decide) (by decide)).notMem (notMem_vars_pderiv 4 hw7)
      · exact htau45 _ 4 (Or.inl rfl)
      · exact htau45 _ 5 (Or.inr rfl)
    · refine ⟨5, Or.inr rfl, fun h0 ↦ h5 (hdiag_inj _ ?_ ?_ ?_ ?_ ?_ (by rwa [hdiag_tau]))⟩
      · exact (loc_tauB (by decide) (by decide) (by decide)).notMem (notMem_vars_pderiv 5 hw1)
      · exact (loc_tauB (by decide) (by decide) (by decide)).notMem (notMem_vars_pderiv 5 hw2)
      · exact (loc_tauB (by decide) (by decide) (by decide)).notMem (notMem_vars_pderiv 5 hw7)
      · exact htau45 _ 4 (Or.inl rfl)
      · exact htau45 _ 5 (Or.inr rfl)
  -- `¬ E.ZUp 5`
  have hZ5 : ¬ E.ZUp 5 := by
    intro h5
    apply hS.zup
    intro v hv
    obtain ⟨a₀, ha₀⟩ := exists_eval_ne_zero643 hD
    have hl6 := lam_six E hα a₀ ha₀
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · show aeval E.upPt (E.lam 1) = 0; rw [hE4 1 (by decide), map_zero]
    · show aeval E.upPt (E.lam 2) = 0; rw [hE4 2 (by decide), map_zero]
    · show aeval E.upPt (E.lam 3) = 0; rw [hE4 3 (by decide), map_zero]
    · exact hZ4
    · exact h5
    · show aeval E.upPt (E.lam 6) = 0
      rw [hl6, map_sub, map_neg, show aeval E.upPt (E.lam 4) = 0 from hZ4,
        show aeval E.upPt (E.lam 5) = 0 from h5]; ring
  obtain ⟨kL, hkL_mem, hkL_ne⟩ : ∃ kL : Fin 8, (kL = 4 ∨ kL = 5) ∧ E.lam kL ≠ 0 := by
    rcases lam45_of_notSubC E hS.notC with h4 | h5
    · exact ⟨4, Or.inl rfl, h4⟩
    · exact ⟨5, Or.inr rfl, h5⟩
  have hUpProd : aeval E.upPt (E.eD * E.lam 5) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero (aeval_upPt_eD_ne_zero E hD) hZ5
  obtain ⟨gU, hgU, hgenU⟩ := exists_generic_exit E hD (E.eD * E.lam 5) hUpProd
  set W1 : MvPolynomial (Fin 3) K := pderiv 1 E.eN * E.eD - E.eN * pderiv 1 E.eD with hW1def
  set gAll : MvPolynomial (Fin 3) K := gU * E.eD * E.lam kL * diag3 (pderiv kw w) * W1 with hgAll
  have hgAll_ne : gAll ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hgU hD) hkL_ne) hkw_ne) hW1
  -- Show `rename ![1, 2, 0] W1 = 0`, contradicting `W1 ≠ 0`
  have hW1_shift : rename (![1, 2, 0] : Fin 3 → Fin 3) W1 = 0 := by
    refine eq_zero_of_generic hgAll_ne fun a ha ↦ ?_
    simp only [hgAll, map_mul, ne_eq, mul_eq_zero, not_or] at ha
    obtain ⟨⟨⟨⟨hgu, hDa⟩, hkla⟩, hkwa⟩, hW1a⟩ := ha
    obtain ⟨_, hUpEv⟩ := hgenU a hgu
    rw [map_mul] at hUpEv
    have hDu : eval (E.upA a) E.eD ≠ 0 := left_ne_zero_of_mul hUpEv
    have hlUp5 : eval (E.upA a) (E.lam 5) ≠ 0 := right_ne_zero_of_mul hUpEv
    have hc3 : E.exitGrad a 1 ≠ 0 := exitGrad_ne_zero hDa hW1a
    have hlLo : eval a (E.lam 4) ≠ 0 ∨ eval a (E.lam 5) ≠ 0 := by
      rcases hkL_mem with rfl | rfl
      · exact Or.inl hkla
      · exact Or.inr hkla
    have hwa : eval (O2MainConditional.loPt (a 0) (a 1) (a 2) 0) (pderiv 4 w) ≠ 0 ∨
        eval (O2MainConditional.loPt (a 0) (a 1) (a 2) 0) (pderiv 5 w) ≠ 0 := by
      have hev : eval a (diag3 (pderiv kw w)) =
          eval (O2MainConditional.loPt (a 0) (a 1) (a 2) 0) (pderiv kw w) := by
        rw [hdiag3, O2ConjSInfra.eval_aeval_subst]
        refine congrArg (fun f ↦ eval f (pderiv kw w)) (_root_.funext fun i ↦ ?_)
        fin_cases i <;> simp [O2MainConditional.loPt]
      rw [hev] at hkwa
      rcases hkw_mem with rfl | rfl
      · exact Or.inl hkwa
      · exact Or.inr hkwa
    have he1 := prop643_exitGrad1_up_eq_zero hR hS.ga hα hE4 hZ4 n2 d2 hw1 hw2 hw7 hwdiag hWw
      a hDa hDu hc3 hlLo hlUp5 hwa
    have hW1_up : eval (E.upA a) W1 = 0 := wr_eval_of_exitGrad E (E.upA a) hDu 1 he1
    have h2W1 : (2 : Fin 3) ∉ W1.vars :=
      notMem_vars_sub (notMem_vars_mul' (notMem_vars_pderiv 1 (notMem_vars_of_pderiv_eq_zero n2))
        (notMem_vars_of_pderiv_eq_zero d2))
        (notMem_vars_mul' (notMem_vars_of_pderiv_eq_zero n2)
          (notMem_vars_pderiv 1 (notMem_vars_of_pderiv_eq_zero d2)))
    rw [eval_rename, ← hW1_up]
    refine (hom_congr_vars (by ext; simp) (fun i hi _ ↦ ?_) rfl :
      eval (a ∘ ![1, 2, 0]) W1 = eval (E.upA a) W1)
    match i with
    | 0 => simp [ExitData.upA]
    | 1 => simp [ExitData.upA]
    | 2 => exact absurd hi h2W1
  have hinj : Function.Injective (![1, 2, 0] : Fin 3 → Fin 3) := by decide
  exact hW1 (rename_injective _ hinj (by rw [hW1_shift, map_zero]))

/-- **O2F-82, Proposition 64.3 mirror (`Prop64_3Wm`)** via `σ₂ = Symmetry.gen 2`. -/
theorem prop64_3Wm : Prop64_3Wm (K := K) := by
  intro R E hS hE4 hZ6 n2 d2 hW1 hL
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hZ4' : E.sigma.ZUp 4 := by
    rw [ExitData.sigma_ZUp, gen_two_vals.2.2.2.2.1]; exact hZ6
  have hL' : Generic3 (fun a ↦ lowJet (rename σ₂ R) E.sigma a =
      lamLin (E.sigma.lamAt a) *
        (X 7 - C (E.sigma.exitGrad a 0) * X 0 - C (E.sigma.exitGrad a 1) * X 3)) := by
    refine generic3_imp (fun a hj ↦ ?_) hL
    rw [lowJet_sigma hS.ma E a, hj, map_mul, lamLin_sigma hS.eD hS.ord.1 a, ExitData.sigma_exitGrad]
    congr 1
    simp only [map_sub, map_mul, rename_C, rename_X, gen_two_vals.1, gen_two_vals.2.1,
      gen_two_vals.2.2.2.2.2.2.2]
  have hfac := prop64_3W (rename σ₂ R) E.sigma hS.sigma (ExitData.sigma_E4 hE4) hZ4' n2 d2 hW1 hL'
  have him : ({0, 3} : Finset (Fin 8)).image σ₂ = {0, 1} := by decide
  rw [← him]
  exact linFactor_of_sigma hfac

/-- **Full `S1_7` (Theorem 64.5) conditional ONLY on `Thm55Excl`** (characteristic zero). -/
theorem s1_7_of_thm55 (h55 : Thm55Excl (K := K)) : S1_7 (K := K) :=
  s1_7_of_steps4 h55 prop58_1 prop64_2 prop58_2R prop64_3W prop64_3Wm prop64_4K thm63_1

end Main643

end

end IntegrableSystems.CubeType.O2ConjS1
