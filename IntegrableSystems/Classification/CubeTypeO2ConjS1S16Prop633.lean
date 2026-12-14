module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16LE
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16Sigma
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17Prop643

/-!
# S1.6, Proposition 63.3 (`Prop63_3Sing`, lane L59)

Jet tower `docs/conjectures/o2-jet-tower.md` §63, Proposition 63.3 (corrected).

Proves **`prop63_3Sing`** (`Prop63_3Sing`):
* Class `(34, 34)` off `L563Hyp` and `T631Hyp s`:
  1. `emb034 : Fin 3 → Fin 8 := ![0, 3, 4]`, `γ = rename emb034 E.eD`, `δ = rename emb034 E.eN`,
     `N = γ X₇ + δ`, `W = γ R − ∂₇R · N`.
  2. `W` is free of `X₇`, multiaffine in `X₁, X₂, X₅, X₆`, and vanishes to order `≥ 3` along `L₇`.
     Four Taylor splits (`1, 2` around `3` and `5, 6` around `4`) give the global form
     `W = Δ₁Δ₂Π₁ c₁ + Δ₁Δ₂Π₂ c₂ + Δ₁Π₁Π₂ d₁ + Δ₂Π₁Π₂ d₂ + Δ₁Δ₂Π₁Π₂ c₀`
     with `c₁, c₂, d₁, d₂, c₀` free of `1, 2, 5, 6, 7`.
  3. If `W = 0`, then `N ∣ R` gives `LinFactor R {0, 3, 4}`.
  4. If `W ≠ 0` (order `k = 3` if `(c₁, c₂, d₁, d₂) ≠ 0`, else `k = 4` with `c₀ ≠ 0`), then
     `λ_a ∤ W_k^a`: there exist `(Δ₁, Δ₂, Π₁)` with `Δ₁ ≠ 0` and `W_k^a(Δ₁, Δ₂, Π₁, t₀) ≠ 0`
     where `t₀ = Π₁ + (λ₁/λ₅)(Δ₁ − Δ₂)`.
  5. Along the 1-parameter family `z(t)` with `ξ₀ = ξ₃ = ξ₄ = ξ₁₂ = ξ₁₃ = 0`, `ξ₁ = Δ₁`, `ξ₂ = Δ₂`,
     `ξ₁₄ = Π₁`, `ξ₂₄ = t`, `ξ₃₄ = s`:
     - Lower cubes `0, 1, 2` have constant `(X₀, X₃, X₄) = (a₀, a₁, a₂)`, so `y_c = e(a) + X^{k-1} η_c + O(X^k)`.
     - On `up-1`, `W(up-1) = O(X^{k+1})`, while `A(up-1) = f₀ + X^{k-1}(λ'₅(η₁(t) − η₂) + O(X))`
       with `f₀` independent of `t` and `η₁(t)` having a simple pole at `t = t₀`.
     - Comparing `(up-1, up-4)` kills `L₁ − L₄ = ε'₀ Δ₁ + ε'₁(Π₁ − s) = 0` for all good `s`, giving
       `ε'₀ = ε'₁ = 0`.
     - Lemma 56.5 (`lemma56_5`) then yields `∂₀ e = ∂₁ e = 0` ⇒ `L563Hyp ∨ T631Hyp 4`, contradiction.
* Mirror class `(16, 16)` follows immediately via `σ₂ = Symmetry.gen 2` (`CubeTypeO2ConjS1S16Sigma`).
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

/-! ## Embedding `(a₀, a₁, a₂) ↦ (X₀, X₃, X₄)` and global W-form -/

section WForm633

private def emb034 : Fin 3 → Fin 8 := ![0, 3, 4]

private theorem emb034_inj : Function.Injective emb034 := by decide

private theorem loPt_comp_emb034 (a : Fin 3 → K) (y : K) :
    O2MainConditional.loPt (a 0) (a 1) (a 2) y ∘ emb034 = a := by
  funext i; fin_cases i <;> rfl

private theorem eval_loPt_rename_emb034 (a : Fin 3 → K) (y : K) (q : MvPolynomial (Fin 3) K) :
    eval (O2MainConditional.loPt (a 0) (a 1) (a 2) y) (rename emb034 q) = eval a q := by
  rw [eval_rename, loPt_comp_emb034]

private theorem notMem_vars_rename_emb034 {q : MvPolynomial (Fin 3) K}
    {v : Fin 8} (hv0 : v ≠ 0) (hv3 : v ≠ 3) (hv4 : v ≠ 4) :
    v ∉ (rename emb034 q).vars := by
  intro h
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ h)
  fin_cases i
  · exact hv0 rfl
  · exact hv3 rfl
  · exact hv4 rfl

private theorem pderiv_rename_emb034 (q : MvPolynomial (Fin 3) K) (u : Fin 8) :
    pderiv u (rename emb034 q) =
      if u = 0 then rename emb034 (pderiv 0 q)
      else if u = 3 then rename emb034 (pderiv 1 q)
      else if u = 4 then rename emb034 (pderiv 2 q)
      else 0 := by
  rw [pderiv_rename_sum, Fin.sum_univ_three]
  fin_cases u <;> simp [emb034]

private theorem isRelPrime_rename_emb034 {p q : MvPolynomial (Fin 3) K} (hp : p ≠ 0)
    (hc : IsRelPrime p q) : IsRelPrime (rename emb034 p) (rename emb034 q) := by
  intro d hdp hdq
  have hp' : rename emb034 p ≠ 0 := fun h0' ↦ hp (rename_injective _ emb034_inj (by rw [h0', map_zero]))
  have hdv : ∀ v ∈ d.vars, v = 0 ∨ v = 3 ∨ v = 4 := by
    intro v hv
    by_contra h
    push Not at h
    obtain ⟨r, hr⟩ := hdp
    have hd0 : d ≠ 0 := by rintro rfl; exact hp' (by rw [hr, zero_mul])
    have hr0 : r ≠ 0 := by rintro rfl; exact hp' (by rw [hr, mul_zero])
    have e := degreeOf_mul_eq (n := v) hd0 hr0
    rw [← hr, degreeOf_eq_zero_of_notMem (notMem_vars_rename_emb034 h.1 h.2.1 h.2.2)] at e
    exact mem_vars_iff_degreeOf_ne_zero.mp hv (by omega)
  set ρ' : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 3) K :=
    aeval fun v ↦ if v = 0 then X 0 else if v = 3 then X 1 else if v = 4 then X 2 else 0 with hρ'
  have hρ'r : ∀ f : MvPolynomial (Fin 3) K, ρ' (rename emb034 f) = f := by
    intro f; rw [hρ', aeval_rename]
    have e : ((fun v : Fin 8 ↦ if v = 0 then (X 0 : MvPolynomial (Fin 3) K)
        else if v = 3 then X 1 else if v = 4 then X 2 else 0) ∘ emb034) = X := by
      funext i; fin_cases i <;> simp [emb034]
    rw [e, aeval_X_left_apply]
  have hu : IsUnit (ρ' d) :=
    hc (by simpa [hρ'r] using map_dvd ρ' hdp) (by simpa [hρ'r] using map_dvd ρ' hdq)
  have hd : rename emb034 (ρ' d) = d := by
    have := hom_congr_vars
      (f₁ := ((rename emb034).comp ρ' : MvPolynomial (Fin 8) K →ₐ[K] _).toRingHom)
      (f₂ := RingHom.id _) (p₁ := d) (p₂ := d) (RingHom.ext fun r ↦ by simp)
      (fun i hi _ ↦ by rcases hdv i hi with rfl | rfl | rfl <;> simp [hρ', emb034]) rfl
    simpa using this
  rw [← hd]; exact hu.map _

private theorem linFactor034_of_W_zero {R : MvPolynomial (Fin 8) K} {E : ExitData R}
    (hD : E.eD ≠ 0)
    (hW : rename emb034 E.eD * R - pderiv 7 R * (rename emb034 E.eD * X 7 + rename emb034 E.eN) = 0) :
    LinFactor R {0, 3, 4} := by
  set γ := rename emb034 E.eD with hγ
  set δ := rename emb034 E.eN with hδ
  have hγ0 : γ ≠ 0 := fun h0 ↦ hD (rename_injective _ emb034_inj (by rw [← hγ, h0, map_zero]))
  have hvars : ∀ v : Fin 8, v ∉ ({0, 3, 4} : Finset (Fin 8)) → v ∉ γ.vars ∧ v ∉ δ.vars := by
    intro v hv
    have hv0 : v ≠ 0 := fun h ↦ hv (by simp [h])
    have hv3 : v ≠ 3 := fun h ↦ hv (by simp [h])
    have hv4 : v ≠ 4 := fun h ↦ hv (by simp [h])
    exact ⟨notMem_vars_rename_emb034 hv0 hv3 hv4, notMem_vars_rename_emb034 hv0 hv3 hv4⟩
  have hcop : IsRelPrime (γ * X 7 + δ) γ := by
    have hdg : IsRelPrime δ γ := (isRelPrime_rename_emb034 hD E.cop.symm).symm
    intro d hd1 hd2
    exact hdg (by
      obtain ⟨r, hr⟩ := hd1; obtain ⟨s, hs⟩ := hd2
      exact ⟨r - s * X 7, by linear_combination hr - X 7 * hs⟩) hd2
  have hdvd : (γ * X 7 + δ) ∣ γ * R := ⟨pderiv 7 R, by linear_combination hW⟩
  exact ⟨γ, δ, hvars, hγ0, hcop.dvd_of_dvd_mul_left hdvd⟩

private theorem shift_W034_mem [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hα : TypeAlpha R) (E : ExitData R)
    (a : Fin 3 → K) (ha : eval a E.eD ≠ 0)
    (hH : lowJet R E a = lamLin (E.lamAt a) *
      (X 7 - C (E.exitGrad a 0) * X 0 - C (E.exitGrad a 1) * X 3 - C (E.exitGrad a 2) * X 4)) :
    shiftAlg (O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a))
      (rename emb034 E.eD * R - pderiv 7 R * (rename emb034 E.eD * X 7 + rename emb034 E.eN)) ∈ M8 ^ 3 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set p := O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a) with hp
  set γ := rename emb034 E.eD with hγ
  set δ := rename emb034 E.eN with hδ
  set N := γ * X 7 + δ with hN
  have hQ : trAt p R = shiftAlg p R := trAt_eq_shiftAlg hR p
  set Q2 := homogeneousComponent 2 (shiftAlg p R) with hQ2def
  have hlow := (hess_eq_bRule hR hα E a ha).1
  have hP3 : shiftAlg p R - Q2 ∈ M8 ^ 3 := by
    have h := sub_sum_homogeneousComponent_mem_pow 3 (shiftAlg p R)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, ← hQ,
      hlow 0 (by omega), hlow 1 (by omega), hQ] at h
    simpa [Q2] using h
  have hQ2 : Q2 ∈ M8 ^ 2 := homogeneousComponent_mem_pow 2 (shiftAlg p R)
  have hA2 : shiftAlg p (pderiv 7 R) - pderiv 7 Q2 ∈ M8 ^ 2 := by
    rw [← pderiv_shiftAlg, ← map_sub]; exact pderiv_mem_pow 7 2 _ hP3
  have hA1 : pderiv 7 Q2 ∈ M8 ^ 1 := pderiv_mem_pow 7 1 _ hQ2
  have hγ1 : shiftAlg p γ - C (eval a E.eD) ∈ M8 ^ 1 := by
    rw [pow_one]
    refine mem_vars_of_eval_zero ?_
    rw [map_sub, eval_zero_shiftAlg, eval_C, hγ, hp, eval_loPt_rename_emb034, sub_self]
  set L : MvPolynomial (Fin 8) K := ∑ u, C (eval p (pderiv u N)) * X u with hL
  have hNp : eval p N = 0 := by
    rw [hN, map_add, map_mul, hγ, hδ, hp, eval_loPt_rename_emb034, eval_loPt_rename_emb034, eval_X]
    have h7 : O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a) 7 = E.exitAt a := rfl
    rw [h7, ExitData.exitAt]; field_simp; ring
  have hN2' : shiftAlg p N - L ∈ M8 ^ 2 := by
    refine mem_vars_sq_of ?_ fun u ↦ ?_
    · rw [map_sub, eval_zero_shiftAlg, hNp, hL]; simp
    · rw [map_sub, pderiv_shiftAlg, hL, pderiv_linSum, map_sub, eval_zero_shiftAlg, eval_C, sub_self]
  have hL1 : L ∈ M8 ^ 1 := by
    rw [pow_one]; exact Ideal.sum_mem _ fun u _ ↦ Ideal.mul_mem_left _ _ (X_mem_vars u)
  have ki : ∀ j : Fin 3, eval a (pderiv j E.eD) * E.exitAt a + eval a (pderiv j E.eN) =
      -(eval a E.eD * E.exitGrad a j) := fun j ↦ by
    rw [ExitData.exitGrad]; field_simp; ring
  have hLe : L = C (eval a E.eD) *
      (X 7 - C (E.exitGrad a 0) * X 0 - C (E.exitGrad a 1) * X 3 - C (E.exitGrad a 2) * X 4) := by
    have hc : ∀ u, eval p (pderiv u N) =
        if u = 0 then -(eval a E.eD * E.exitGrad a 0)
        else if u = 3 then -(eval a E.eD * E.exitGrad a 1)
        else if u = 4 then -(eval a E.eD * E.exitGrad a 2)
        else if u = 7 then eval a E.eD else 0 := by
      intro u
      rw [hN, map_add, pderiv_mul, hγ, hδ, pderiv_rename_emb034, pderiv_rename_emb034, pderiv_X]
      have h7 : O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a) 7 = E.exitAt a := rfl
      match u with
      | 0 => rw [hp]; simp [eval_loPt_rename_emb034, h7]; linear_combination ki 0
      | 3 => rw [hp]; simp [eval_loPt_rename_emb034, h7]; linear_combination ki 1
      | 4 => rw [hp]; simp [eval_loPt_rename_emb034, h7]; linear_combination ki 2
      | 1 | 2 | 5 | 6 | 7 => rw [hp]; simp [eval_loPt_rename_emb034]
    rw [hL, Fin.sum_univ_eight]
    simp only [hc, show (0 : Fin 8) = 0 from rfl, show (1 : Fin 8) ≠ 0 by decide,
      show (1 : Fin 8) ≠ 3 by decide, show (1 : Fin 8) ≠ 4 by decide, show (1 : Fin 8) ≠ 7 by decide,
      show (2 : Fin 8) ≠ 0 by decide, show (2 : Fin 8) ≠ 3 by decide, show (2 : Fin 8) ≠ 4 by decide,
      show (2 : Fin 8) ≠ 7 by decide, show (3 : Fin 8) ≠ 0 by decide, show (3 : Fin 8) = 3 from rfl,
      show (4 : Fin 8) ≠ 0 by decide, show (4 : Fin 8) ≠ 3 by decide, show (4 : Fin 8) = 4 from rfl,
      show (5 : Fin 8) ≠ 0 by decide, show (5 : Fin 8) ≠ 3 by decide, show (5 : Fin 8) ≠ 4 by decide,
      show (5 : Fin 8) ≠ 7 by decide, show (6 : Fin 8) ≠ 0 by decide, show (6 : Fin 8) ≠ 3 by decide,
      show (6 : Fin 8) ≠ 4 by decide, show (6 : Fin 8) ≠ 7 by decide, show (7 : Fin 8) ≠ 0 by decide,
      show (7 : Fin 8) ≠ 3 by decide, show (7 : Fin 8) ≠ 4 by decide, show (7 : Fin 8) = 7 from rfl,
      ite_true, ite_false, map_zero, zero_mul, add_zero, zero_add, map_neg, map_mul]
    ring
  have hB7 : pderiv 7 Q2 = lamLin (E.lamAt a) := by
    have hB : Q2 = lamLin (E.lamAt a) *
        (X 7 - C (E.exitGrad a 0) * X 0 - C (E.exitGrad a 1) * X 3 - C (E.exitGrad a 2) * X 4) := by
      rw [hQ2def, ← hQ]; exact hH
    rw [hB, pderiv_mul]; simp [lamLin, pderiv_X]
  have key : C (eval a E.eD) * Q2 - pderiv 7 Q2 * L = 0 := by
    have hB : Q2 = lamLin (E.lamAt a) *
        (X 7 - C (E.exitGrad a 0) * X 0 - C (E.exitGrad a 1) * X 3 - C (E.exitGrad a 2) * X 4) := by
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

private def sb4 (i c : Fin 8) (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  zs i P + X c * pderiv i P

private theorem aff_add4 {k : Fin 8} {P Q : MvPolynomial (Fin 8) K} (hP : Aff k P) (hQ : Aff k Q) :
    Aff k (P + Q) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hP; obtain ⟨c, d, hc, hd, rfl⟩ := hQ
  exact ⟨a + c, b + d, notMem_vars_add ha hc, notMem_vars_add hb hd, by ring⟩

private theorem sb4_eq {i c : Fin 8} {P : MvPolynomial (Fin 8) K} (h : Aff i P) :
    P = (X i - X c) * pderiv i P + sb4 i c P := by rw [sb4]; linear_combination h.eq.1

private theorem sb4_self {i c : Fin 8} (hic : i ≠ c) {P : MvPolynomial (Fin 8) K} (h : Aff i P) :
    i ∉ (sb4 i c P).vars :=
  notMem_vars_add (notMem_vars_zs_self i P) (notMem_vars_X_mul hic h.eq.2)

private theorem sb4_free {i c k : Fin 8} (hkc : k ≠ c) {P : MvPolynomial (Fin 8) K}
    (h : k ∉ P.vars) : k ∉ (sb4 i c P).vars :=
  notMem_vars_add (notMem_vars_zs h) (notMem_vars_X_mul hkc (notMem_vars_pderiv i h))

private theorem sb4_aff {i c k : Fin 8} (hik : i ≠ k) (hck : c ≠ k) {P : MvPolynomial (Fin 8) K}
    (h : Aff k P) : Aff k (sb4 i c P) :=
  aff_add4 (aff_zs hik h) (aff_X_mul hck (aff_pderiv i h))

/-- Split a polynomial affine in `i, j` around `c` into 4 pieces free of `i, j`. -/
private theorem split2 {i j c : Fin 8} (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c)
    {F : MvPolynomial (Fin 8) K} (hi : Aff i F) (hj : Aff j F) :
    ∃ A12 A1 A2 A0 : MvPolynomial (Fin 8) K,
      (i ∉ A12.vars ∧ j ∉ A12.vars) ∧ (i ∉ A1.vars ∧ j ∉ A1.vars) ∧
      (i ∉ A2.vars ∧ j ∉ A2.vars) ∧ (i ∉ A0.vars ∧ j ∉ A0.vars) ∧
      (∀ k, k ≠ i → k ≠ j → k ≠ c → k ∉ F.vars →
        k ∉ A12.vars ∧ k ∉ A1.vars ∧ k ∉ A2.vars ∧ k ∉ A0.vars) ∧
      (∀ k, k ≠ i → k ≠ j → k ≠ c → Aff k F →
        Aff k A12 ∧ Aff k A1 ∧ Aff k A2 ∧ Aff k A0) ∧
      F = (X i - X c) * (X j - X c) * A12 + (X i - X c) * A1 + (X j - X c) * A2 + A0 := by
  set P := pderiv i F; set Q := sb4 i c F
  have eF : F = (X i - X c) * P + Q := sb4_eq hi
  have hPj : Aff j P := aff_pderiv i hj
  have hQj : Aff j Q := sb4_aff hij hjc.symm hj
  refine ⟨pderiv j P, sb4 j c P, pderiv j Q, sb4 j c Q,
    ⟨notMem_vars_pderiv j hi.eq.2, hPj.eq.2⟩,
    ⟨sb4_free hic hi.eq.2, sb4_self hjc hPj⟩,
    ⟨notMem_vars_pderiv j (sb4_self hic hi), hQj.eq.2⟩,
    ⟨sb4_free hic (sb4_self hic hi), sb4_self hjc hQj⟩,
    fun k _ _ hkc hk ↦ ⟨notMem_vars_pderiv j (notMem_vars_pderiv i hk),
      sb4_free hkc (notMem_vars_pderiv i hk),
      notMem_vars_pderiv j (sb4_free hkc hk), sb4_free hkc (sb4_free hkc hk)⟩,
    fun k hki hkj hkc hk ↦ ⟨aff_pderiv j (aff_pderiv i hk),
      sb4_aff hkj.symm hkc.symm (aff_pderiv i hk),
      aff_pderiv j (sb4_aff hki.symm hkc.symm hk),
      sb4_aff hkj.symm hkc.symm (sb4_aff hki.symm hkc.symm hk)⟩, ?_⟩
  calc F = (X i - X c) * P + Q := eF
    _ = (X i - X c) * ((X j - X c) * pderiv j P + sb4 j c P) +
        ((X j - X c) * pderiv j Q + sb4 j c Q) := by rw [← sb4_eq hPj, ← sb4_eq hQj]
    _ = _ := by ring

/-- Diagonal collapse `X₁, X₂ ↦ X₃` and `X₅, X₆ ↦ X₄` (fixing `X₀, X₃, X₄, X₇`). -/
private def diag034 : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
  aeval (![X 0, X 3, X 3, X 3, X 4, X 4, X 4, X 7] : Fin 8 → MvPolynomial (Fin 8) K)

private theorem diag034_eq_self {F : MvPolynomial (Fin 8) K}
    (h1 : (1 : Fin 8) ∉ F.vars) (h2 : (2 : Fin 8) ∉ F.vars)
    (h5 : (5 : Fin 8) ∉ F.vars) (h6 : (6 : Fin 8) ∉ F.vars) : diag034 F = F := by
  have := hom_congr_vars (f₁ := (diag034 (K := K)).toRingHom) (f₂ := RingHom.id _)
    (p₁ := F) (p₂ := F) (RingHom.ext fun r ↦ by simp)
    (fun v hv _ ↦ by
      fin_cases v
      · simp [diag034]
      · exact absurd hv h1
      · exact absurd hv h2
      · simp [diag034]
      · simp [diag034]
      · exact absurd hv h5
      · exact absurd hv h6
      · simp [diag034]) rfl
  simpa using this

private theorem diag034_diff (v c : Fin 8)
    (h : (v = 1 ∧ c = 3) ∨ (v = 2 ∧ c = 3) ∨ (v = 5 ∧ c = 4) ∨ (v = 6 ∧ c = 4)) :
    diag034 (X v - X c : MvPolynomial (Fin 8) K) = 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [diag034]

private theorem diag034_eq_zero_of_generic [CharZero K] {g : MvPolynomial (Fin 3) K} (hg : g ≠ 0)
    (E : ExitData R) {F : MvPolynomial (Fin 8) K} (h7 : (7 : Fin 8) ∉ F.vars)
    (hF : ∀ a : Fin 3 → K, eval a g ≠ 0 → eval (O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a)) F = 0) :
    diag034 F = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have h1 : rename levelMap F = 0 := by
    refine eq_zero_of_generic_level hg (notMem_three_vars_rename_levelMap h7) (fun a ↦ E.exitAt a) fun a ha ↦ ?_
    rw [eval_rename, ← loPt_eq_zlev]; exact hF a ha
  have hcomp : diag034 F = aeval (![X 0, X 3, X 4, 0] : Fin 4 → MvPolynomial (Fin 8) K) (rename levelMap F) := by
    rw [← AlgHom.comp_apply, aeval_comp_rename, diag034]
    refine hom_congr_vars (by ext; simp) (fun v hv _ ↦ ?_) rfl
    fin_cases v
    · simp [levelMap]
    · simp [levelMap]
    · simp [levelMap]
    · simp [levelMap]
    · simp [levelMap]
    · simp [levelMap]
    · simp [levelMap]
    · exact absurd hv h7
  rw [hcomp, h1, map_zero]

/-- **Global W-form for `(34, 34)`** (no degree bound on `γ, δ` needed!):
`W = Δ₁Δ₂Π₁ c₁ + Δ₁Δ₂Π₂ c₂ + Δ₁Π₁Π₂ d₁ + Δ₂Π₁Π₂ d₂ + Δ₁Δ₂Π₁Π₂ c₀`
with all 5 coefficients free of `1, 2, 5, 6, 7`. -/
private theorem wform_034 {W : MvPolynomial (Fin 8) K}
    (h1 : Aff 1 W) (h2 : Aff 2 W) (h5 : Aff 5 W) (h6 : Aff 6 W) (h7 : (7 : Fin 8) ∉ W.vars)
    (H0 : diag034 W = 0)
    (H1 : ∀ k, diag034 (pderiv k W) = 0)
    (H2 : ∀ k l, diag034 (pderiv l (pderiv k W)) = 0) :
    ∃ c1 c2 d1 d2 c0 : MvPolynomial (Fin 8) K,
      (∀ f ∈ ([c1, c2, d1, d2, c0] : List (MvPolynomial (Fin 8) K)),
        (1 : Fin 8) ∉ f.vars ∧ (2 : Fin 8) ∉ f.vars ∧ (5 : Fin 8) ∉ f.vars ∧
        (6 : Fin 8) ∉ f.vars ∧ (7 : Fin 8) ∉ f.vars) ∧
      W = (X 1 - X 3) * (X 2 - X 3) * (X 5 - X 4) * c1 +
          (X 1 - X 3) * (X 2 - X 3) * (X 6 - X 4) * c2 +
          (X 1 - X 3) * (X 5 - X 4) * (X 6 - X 4) * d1 +
          (X 2 - X 3) * (X 5 - X 4) * (X 6 - X 4) * d2 +
          (X 1 - X 3) * (X 2 - X 3) * (X 5 - X 4) * (X 6 - X 4) * c0 := by
  obtain ⟨A12, A1, A2, A0, ⟨hA12_1, hA12_2⟩, ⟨hA1_1, hA1_2⟩, ⟨hA2_1, hA2_2⟩, ⟨hA0_1, hA0_2⟩,
    hfreeA, haffA, eW⟩ := split2 (i := 1) (j := 2) (c := 3) (by decide) (by decide) (by decide) h1 h2
  obtain ⟨hA12_7, hA1_7, hA2_7, hA0_7⟩ := hfreeA 7 (by decide) (by decide) (by decide) h7
  obtain ⟨hA12_5, hA1_5, hA2_5, hA0_5⟩ := haffA 5 (by decide) (by decide) (by decide) h5
  obtain ⟨hA12_6, hA1_6, hA2_6, hA0_6⟩ := haffA 6 (by decide) (by decide) (by decide) h6
  obtain ⟨B12_56, B12_5, B12_6, B12_0, ⟨h12_56_5, h12_56_6⟩, ⟨h12_5_5, h12_5_6⟩, ⟨h12_6_5, h12_6_6⟩, ⟨h12_0_5, h12_0_6⟩,
    hf12, _, eA12⟩ := split2 (i := 5) (j := 6) (c := 4) (by decide) (by decide) (by decide) hA12_5 hA12_6
  obtain ⟨B1_56, B1_5, B1_6, B1_0, ⟨h1_56_5, h1_56_6⟩, ⟨h1_5_5, h1_5_6⟩, ⟨h1_6_5, h1_6_6⟩, ⟨h1_0_5, h1_0_6⟩,
    hf1, _, eA1⟩ := split2 (i := 5) (j := 6) (c := 4) (by decide) (by decide) (by decide) hA1_5 hA1_6
  obtain ⟨B2_56, B2_5, B2_6, B2_0, ⟨h2_56_5, h2_56_6⟩, ⟨h2_5_5, h2_5_6⟩, ⟨h2_6_5, h2_6_6⟩, ⟨h2_0_5, h2_0_6⟩,
    hf2, _, eA2⟩ := split2 (i := 5) (j := 6) (c := 4) (by decide) (by decide) (by decide) hA2_5 hA2_6
  obtain ⟨B0_56, B0_5, B0_6, B0_0, ⟨h0_56_5, h0_56_6⟩, ⟨h0_5_5, h0_5_6⟩, ⟨h0_6_5, h0_6_6⟩, ⟨h0_0_5, h0_0_6⟩,
    hf0, _, eA0⟩ := split2 (i := 5) (j := 6) (c := 4) (by decide) (by decide) (by decide) hA0_5 hA0_6
  obtain ⟨h12_56_1, h12_5_1, h12_6_1, h12_0_1⟩ := hf12 1 (by decide) (by decide) (by decide) hA12_1
  obtain ⟨h12_56_2, h12_5_2, h12_6_2, h12_0_2⟩ := hf12 2 (by decide) (by decide) (by decide) hA12_2
  obtain ⟨h12_56_7, h12_5_7, h12_6_7, h12_0_7⟩ := hf12 7 (by decide) (by decide) (by decide) hA12_7
  obtain ⟨h1_56_1, h1_5_1, h1_6_1, h1_0_1⟩ := hf1 1 (by decide) (by decide) (by decide) hA1_1
  obtain ⟨h1_56_2, h1_5_2, h1_6_2, h1_0_2⟩ := hf1 2 (by decide) (by decide) (by decide) hA1_2
  obtain ⟨h1_56_7, h1_5_7, h1_6_7, h1_0_7⟩ := hf1 7 (by decide) (by decide) (by decide) hA1_7
  obtain ⟨h2_56_1, h2_5_1, h2_6_1, h2_0_1⟩ := hf2 1 (by decide) (by decide) (by decide) hA2_1
  obtain ⟨h2_56_2, h2_5_2, h2_6_2, h2_0_2⟩ := hf2 2 (by decide) (by decide) (by decide) hA2_2
  obtain ⟨h2_56_7, h2_5_7, h2_6_7, h2_0_7⟩ := hf2 7 (by decide) (by decide) (by decide) hA2_7
  obtain ⟨h0_56_1, h0_5_1, h0_6_1, h0_0_1⟩ := hf0 1 (by decide) (by decide) (by decide) hA0_1
  obtain ⟨h0_56_2, h0_5_2, h0_6_2, h0_0_2⟩ := hf0 2 (by decide) (by decide) (by decide) hA0_2
  -- Helpers for derivatives of `W` in `1, 2, 5, 6`
  have d1W : pderiv 1 W = (X 2 - X 3) * A12 + A1 := by
    rw [eW]; simp [pderiv_mul, pderiv_X, pderiv_eq_zero_of_notMem_vars hA12_1,
      pderiv_eq_zero_of_notMem_vars hA1_1, pderiv_eq_zero_of_notMem_vars hA2_1,
      pderiv_eq_zero_of_notMem_vars hA0_1]; ring
  have d2W : pderiv 2 W = (X 1 - X 3) * A12 + A2 := by
    rw [eW]; simp [pderiv_mul, pderiv_X, pderiv_eq_zero_of_notMem_vars hA12_2,
      pderiv_eq_zero_of_notMem_vars hA1_2, pderiv_eq_zero_of_notMem_vars hA2_2,
      pderiv_eq_zero_of_notMem_vars hA0_2]; ring
  have d12W : pderiv 2 (pderiv 1 W) = A12 := by
    rw [d1W]; simp [pderiv_mul, pderiv_X, pderiv_eq_zero_of_notMem_vars hA12_2,
      pderiv_eq_zero_of_notMem_vars hA1_2]
  have d5A : ∀ {F C56 C5 C6 C0 : MvPolynomial (Fin 8) K},
      (5 : Fin 8) ∉ C56.vars → (5 : Fin 8) ∉ C5.vars → (5 : Fin 8) ∉ C6.vars → (5 : Fin 8) ∉ C0.vars →
      F = (X 5 - X 4) * (X 6 - X 4) * C56 + (X 5 - X 4) * C5 + (X 6 - X 4) * C6 + C0 →
      pderiv 5 F = (X 6 - X 4) * C56 + C5 := fun h56 h5' h6' h0' hF ↦ by
    rw [hF]; simp [pderiv_mul, pderiv_X, pderiv_eq_zero_of_notMem_vars h56,
      pderiv_eq_zero_of_notMem_vars h5', pderiv_eq_zero_of_notMem_vars h6',
      pderiv_eq_zero_of_notMem_vars h0']; ring
  have d6A : ∀ {F C56 C5 C6 C0 : MvPolynomial (Fin 8) K},
      (6 : Fin 8) ∉ C56.vars → (6 : Fin 8) ∉ C5.vars → (6 : Fin 8) ∉ C6.vars → (6 : Fin 8) ∉ C0.vars →
      F = (X 5 - X 4) * (X 6 - X 4) * C56 + (X 5 - X 4) * C5 + (X 6 - X 4) * C6 + C0 →
      pderiv 6 F = (X 5 - X 4) * C56 + C6 := fun h56 h5' h6' h0' hF ↦ by
    rw [hF]; simp [pderiv_mul, pderiv_X, pderiv_eq_zero_of_notMem_vars h56,
      pderiv_eq_zero_of_notMem_vars h5', pderiv_eq_zero_of_notMem_vars h6',
      pderiv_eq_zero_of_notMem_vars h0']; ring
  have d5W : pderiv 5 W = (X 1 - X 3) * (X 2 - X 3) * pderiv 5 A12 +
      (X 1 - X 3) * pderiv 5 A1 + (X 2 - X 3) * pderiv 5 A2 + pderiv 5 A0 := by
    rw [eW]; simp [pderiv_mul, pderiv_X]
  have d6W : pderiv 6 W = (X 1 - X 3) * (X 2 - X 3) * pderiv 6 A12 +
      (X 1 - X 3) * pderiv 6 A1 + (X 2 - X 3) * pderiv 6 A2 + pderiv 6 A0 := by
    rw [eW]; simp [pderiv_mul, pderiv_X]
  have d56W : pderiv 6 (pderiv 5 W) = (X 1 - X 3) * (X 2 - X 3) * pderiv 6 (pderiv 5 A12) +
      (X 1 - X 3) * pderiv 6 (pderiv 5 A1) + (X 2 - X 3) * pderiv 6 (pderiv 5 A2) + pderiv 6 (pderiv 5 A0) := by
    rw [d5W]; simp [pderiv_mul, pderiv_X]
  have d15W : pderiv 5 (pderiv 1 W) = (X 2 - X 3) * pderiv 5 A12 + pderiv 5 A1 := by
    rw [d1W]; simp [pderiv_mul, pderiv_X]
  have d16W : pderiv 6 (pderiv 1 W) = (X 2 - X 3) * pderiv 6 A12 + pderiv 6 A1 := by
    rw [d1W]; simp [pderiv_mul, pderiv_X]
  have d25W : pderiv 5 (pderiv 2 W) = (X 1 - X 3) * pderiv 5 A12 + pderiv 5 A2 := by
    rw [d2W]; simp [pderiv_mul, pderiv_X]
  have d26W : pderiv 6 (pderiv 2 W) = (X 1 - X 3) * pderiv 6 A12 + pderiv 6 A2 := by
    rw [d2W]; simp [pderiv_mul, pderiv_X]
  have hD1 := diag034_diff (K := K) 1 3 (Or.inl ⟨rfl, rfl⟩)
  have hD2 := diag034_diff (K := K) 2 3 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hD5 := diag034_diff (K := K) 5 4 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hD6 := diag034_diff (K := K) 6 4 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have z0_0 : B0_0 = 0 := by
    have h := H0; rw [eW, eA0] at h
    simp only [map_add, map_mul, hD1, hD2, hD5, hD6, zero_mul, zero_add] at h
    rwa [diag034_eq_self h0_0_1 h0_0_2 h0_0_5 h0_0_6] at h
  have z1_0 : B1_0 = 0 := by
    have h := H1 1; rw [d1W, eA1] at h
    simp only [map_add, map_mul, hD1, hD2, hD5, hD6, zero_mul, zero_add] at h
    rwa [diag034_eq_self h1_0_1 h1_0_2 h1_0_5 h1_0_6] at h
  have z2_0 : B2_0 = 0 := by
    have h := H1 2; rw [d2W, eA2] at h
    simp only [map_add, map_mul, hD1, hD2, hD5, hD6, zero_mul, zero_add] at h
    rwa [diag034_eq_self h2_0_1 h2_0_2 h2_0_5 h2_0_6] at h
  have z0_5 : B0_5 = 0 := by
    have h := H1 5; rw [d5W, d5A h0_56_5 h0_5_5 h0_6_5 h0_0_5 eA0] at h
    simp only [map_add, map_mul, hD1, hD2, hD5, hD6, zero_mul, zero_add] at h
    rwa [diag034_eq_self h0_5_1 h0_5_2 h0_5_5 h0_5_6] at h
  have z0_6 : B0_6 = 0 := by
    have h := H1 6; rw [d6W, d6A h0_56_6 h0_5_6 h0_6_6 h0_0_6 eA0] at h
    simp only [map_add, map_mul, hD1, hD2, hD5, hD6, zero_mul, zero_add] at h
    rwa [diag034_eq_self h0_6_1 h0_6_2 h0_6_5 h0_6_6] at h
  have z12_0 : B12_0 = 0 := by
    have h := H2 1 2; rw [d12W, eA12] at h
    simp only [map_add, map_mul, hD1, hD2, hD5, hD6, zero_mul, zero_add] at h
    rwa [diag034_eq_self h12_0_1 h12_0_2 h12_0_5 h12_0_6] at h
  have z1_5 : B1_5 = 0 := by
    have h := H2 1 5; rw [d15W, d5A h1_56_5 h1_5_5 h1_6_5 h1_0_5 eA1] at h
    simp only [map_add, map_mul, hD1, hD2, hD5, hD6, zero_mul, zero_add] at h
    rwa [diag034_eq_self h1_5_1 h1_5_2 h1_5_5 h1_5_6] at h
  have z1_6 : B1_6 = 0 := by
    have h := H2 1 6; rw [d16W, d6A h1_56_6 h1_5_6 h1_6_6 h1_0_6 eA1] at h
    simp only [map_add, map_mul, hD1, hD2, hD5, hD6, zero_mul, zero_add] at h
    rwa [diag034_eq_self h1_6_1 h1_6_2 h1_6_5 h1_6_6] at h
  have z2_5 : B2_5 = 0 := by
    have h := H2 2 5; rw [d25W, d5A h2_56_5 h2_5_5 h2_6_5 h2_0_5 eA2] at h
    simp only [map_add, map_mul, hD1, hD2, hD5, hD6, zero_mul, zero_add] at h
    rwa [diag034_eq_self h2_5_1 h2_5_2 h2_5_5 h2_5_6] at h
  have z2_6 : B2_6 = 0 := by
    have h := H2 2 6; rw [d26W, d6A h2_56_6 h2_5_6 h2_6_6 h2_0_6 eA2] at h
    simp only [map_add, map_mul, hD1, hD2, hD5, hD6, zero_mul, zero_add] at h
    rwa [diag034_eq_self h2_6_1 h2_6_2 h2_6_5 h2_6_6] at h
  have z0_56 : B0_56 = 0 := by
    have h := H2 5 6
    have d56_0 : pderiv 6 (pderiv 5 A0) = B0_56 := by
      rw [d5A h0_56_5 h0_5_5 h0_6_5 h0_0_5 eA0]
      simp [pderiv_mul, pderiv_X, pderiv_eq_zero_of_notMem_vars h0_56_6,
        pderiv_eq_zero_of_notMem_vars h0_5_6]
    rw [d56W, d56_0] at h
    simp only [map_add, map_mul, hD1, hD2, hD5, hD6, zero_mul, zero_add] at h
    rwa [diag034_eq_self h0_56_1 h0_56_2 h0_56_5 h0_56_6] at h
  refine ⟨B12_5, B12_6, B1_56, B2_56, B12_56, ?_, ?_⟩
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨h12_5_1, h12_5_2, h12_5_5, h12_5_6, h12_5_7⟩
    · exact ⟨h12_6_1, h12_6_2, h12_6_5, h12_6_6, h12_6_7⟩
    · exact ⟨h1_56_1, h1_56_2, h1_56_5, h1_56_6, h1_56_7⟩
    · exact ⟨h2_56_1, h2_56_2, h2_56_5, h2_56_6, h2_56_7⟩
    · exact ⟨h12_56_1, h12_56_2, h12_56_5, h12_56_6, h12_56_7⟩
  · rw [eW, eA12, eA1, eA2, eA0, z0_0, z1_0, z2_0, z0_5, z0_6, z12_0, z1_5, z1_6, z2_5, z2_6, z0_56]
    ring

end WForm633

/-! ## Order-`m` perturbation lemma for `aeval` over `PowerSeries K` -/

section PSShift

/-- If `p_k = PC (q_k) + PX * p'_k`, then for `m ≥ 1`,
`aeval (p + PX^m * u) F = aeval p F + PX^m * (PC (∑ k, eval q (pderiv k F) * PCC (u k)) + PX * g)`. -/
private theorem aeval_add_X_pow (F : MvPolynomial (Fin 8) K) (q : Fin 8 → K)
    (p u : Fin 8 → PowerSeries K) (hp : ∀ k, PCC (p k) = q k) (m : ℕ) (hm : 1 ≤ m) :
    ∃ g : PowerSeries K,
      aeval (fun k ↦ p k + PX ^ m * u k) F =
        aeval p F + PX ^ m * (PC (∑ k, eval q (pderiv k F) * PCC (u k)) + PX * g) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_⟩; simp [pderiv_C]
  | add f₁ f₂ ih₁ ih₂ =>
    obtain ⟨g₁, hg₁⟩ := ih₁; obtain ⟨g₂, hg₂⟩ := ih₂
    refine ⟨g₁ + g₂, ?_⟩
    simp only [map_add, hg₁, hg₂, add_mul, Finset.sum_add_distrib]; ring
  | mul_X f i ih =>
    obtain ⟨g, hg⟩ := ih
    have hp_i : ∃ p' : PowerSeries K, p i = PC (q i) + PX * p' :=
      ⟨PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (p i), by
        rw [← hp i]; have := PowerSeries.eq_shift_mul_X_add_const (p i); linear_combination this⟩
    have hu_i : ∃ u' : PowerSeries K, u i = PC (PCC (u i)) + PX * u' :=
      ⟨PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (u i), by
        have := PowerSeries.eq_shift_mul_X_add_const (u i); linear_combination this⟩
    have hf_cc : PCC (aeval p f) = eval q f := by
      rw [t631_cc_aeval]; exact congrArg (fun x ↦ eval x f) (funext hp)
    have hf_exp : ∃ f' : PowerSeries K, aeval p f = PC (eval q f) + PX * f' :=
      ⟨PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (aeval p f), by
        rw [← hf_cc]; have := PowerSeries.eq_shift_mul_X_add_const (aeval p f); linear_combination this⟩
    obtain ⟨p', hp'⟩ := hp_i; obtain ⟨u', hu'⟩ := hu_i; obtain ⟨f', hf'⟩ := hf_exp
    have hm1 : PX ^ m = PX * PX ^ (m - 1) := by
      cases m with | zero => omega | succ n => simp [pow_succ']
    refine ⟨p' * PC (∑ k, eval q (pderiv k f) * PCC (u k)) + p i * g +
        f' * PC (PCC (u i)) + aeval p f * u' +
        PX ^ (m - 1) * (PC (∑ k, eval q (pderiv k f) * PCC (u k)) + PX * g) * u i, ?_⟩
    have hsum : ∑ k : Fin 8, eval q (pderiv k (f * X i)) * PCC (u k) =
        eval q f * PCC (u i) + q i * ∑ k : Fin 8, eval q (pderiv k f) * PCC (u k) := by
      have h1 : ∀ k : Fin 8, eval q (pderiv k (f * X i)) * PCC (u k) =
          q i * (eval q (pderiv k f) * PCC (u k)) + (if i = k then eval q f * PCC (u k) else 0) := by
        intro k; rw [pderiv_mul, pderiv_X, Pi.single_apply]
        split_ifs with h <;> simp <;> ring
      simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [Finset.sum_ite_eq, add_comm]
    rw [map_mul, map_mul, aeval_X, aeval_X, hg, hsum]
    simp only [map_add, map_mul]
    linear_combination (PX ^ m * PC (∑ k, eval q (pderiv k f) * PCC (u k))) * hp' +
      (PX ^ m * PC (PCC (u i))) * hf' + (PX ^ m * aeval p f) * hu' +
      (PX ^ m * (PC (∑ k, eval q (pderiv k f) * PCC (u k)) + PX * g) * u i) * hm1

end PSShift

/-! ## Step (b) and Step (c): `t = ξ₂₄` contradiction for `W ≠ 0` -/

section Main633

variable [CharZero K]

private theorem exists_eval_ne_zero633 [Infinite K] {σ : Type*} [Fintype σ] {p : MvPolynomial σ K}
    (hp : p ≠ 0) : ∃ x : σ → K, eval x p ≠ 0 := by
  by_contra h; push Not at h; exact hp (MvPolynomial.funext fun x ↦ by simpa using h x)

private theorem exitGrad_eq_epsP633 {R : MvPolynomial (Fin 8) K} (E : ExitData R) (a : Fin 3 → K)
    (ha : eval a E.eD ≠ 0) (i : Fin 3) :
    E.exitGrad a i = eval a (E.epsP i) / (eval a E.eD) ^ 2 := by
  simp only [ExitData.exitGrad, ExitData.exitAt, ExitData.epsP, map_sub, map_mul]
  field_simp [ha]; ring

/-- Step (b) for `k = 3`: if `(c1, c2, d1, d2) ≠ (0, 0, 0, 0)` and `r ≠ 0`, there exist
`(Δ₁, Δ₂, Π₁)` with `Δ₁ ≠ 0` and `W₃(Δ₁, Δ₂, Π₁, Π₁ + r(Δ₁ − Δ₂)) ≠ 0`. -/
private theorem exists_nondiv_k3 [Infinite K] {c1 c2 d1 d2 r : K}
    (hW : c1 ≠ 0 ∨ c2 ≠ 0 ∨ d1 ≠ 0 ∨ d2 ≠ 0) (hr : r ≠ 0) :
    ∃ D1 D2 P1 : K, D1 ≠ 0 ∧
      D1 * D2 * (c1 * P1 + c2 * (P1 + r * (D1 - D2))) +
        P1 * (P1 + r * (D1 - D2)) * (d1 * D1 + d2 * D2) ≠ 0 := by
  set Q : MvPolynomial (Fin 3) K :=
    X 0 * X 1 * (C c1 * X 2 + C c2 * (X 2 + C r * (X 0 - X 1))) +
      X 2 * (X 2 + C r * (X 0 - X 1)) * (C d1 * X 0 + C d2 * X 1)
  have hQ : Q ≠ 0 := by
    intro h0
    have hd1 : d1 = 0 := by
      have h := congrArg (eval ![1, 0, 1]) h0
      have h' := congrArg (eval ![1, 0, -1]) h0
      simp only [Q, map_add, map_mul, map_sub, eval_X, eval_C, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, map_zero] at h h'
      have hfac : (2 : K) * d1 = 0 := by linear_combination h + h'
      exact (mul_eq_zero.mp hfac).resolve_left (by norm_num)
    have hd2 : d2 = 0 := by
      have h := congrArg (eval ![0, 1, 1]) h0
      have h' := congrArg (eval ![0, 1, -1]) h0
      simp only [Q, map_add, map_mul, map_sub, eval_X, eval_C, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, map_zero] at h h'
      have hfac : (2 : K) * d2 = 0 := by linear_combination h + h'
      exact (mul_eq_zero.mp hfac).resolve_left (by norm_num)
    have hc2 : c2 = 0 := by
      have h := congrArg (eval ![2, 1, 0]) h0
      simp only [Q, hd1, hd2, map_add, map_mul, map_sub, eval_X, eval_C, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, map_zero] at h
      have hfac : (2 * r) * c2 = 0 := by linear_combination h
      exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero two_ne_zero hr)
    have hc1 : c1 = 0 := by
      have h := congrArg (eval ![1, 1, 1]) h0
      simp only [Q, hd1, hd2, hc2, map_add, map_mul, map_sub, eval_X, eval_C, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, map_zero] at h
      linear_combination h
    rcases hW with h | h | h | h <;> first | exact h hc1 | exact h hc2 | exact h hd1 | exact h hd2
  have hX0 : (X 0 : MvPolynomial (Fin 3) K) ≠ 0 := fun h ↦ by
    have := congrArg (eval ![1, 0, 0]) h; simp at this
  obtain ⟨v, hv⟩ := exists_eval_ne_zero633 (mul_ne_zero hX0 hQ)
  rw [map_mul, eval_X] at hv
  exact ⟨v 0, v 1, v 2, left_ne_zero_of_mul hv, by
    have hq := right_ne_zero_of_mul hv
    simpa [Q] using hq⟩

/-- Step (b) for `k = 4`: if `c0 ≠ 0` and `r ≠ 0`, there exist `(Δ₁, Δ₂, Π₁)` with `Δ₁ ≠ 0` and
`c0 * Δ₁ * Δ₂ * Π₁ * (Π₁ + r(Δ₁ − Δ₂)) ≠ 0`. -/
private theorem exists_nondiv_k4 {c0 r : K} (hc0 : c0 ≠ 0) (hr : r ≠ 0) :
    ∃ D1 D2 P1 : K, D1 ≠ 0 ∧ c0 * D1 * D2 * P1 * (P1 + r * (D1 - D2)) ≠ 0 := by
  refine ⟨1, 1, 1, one_ne_zero, ?_⟩
  simp [hc0]

/-- Pick an element of an infinite field avoiding a finite list of forbidden values. -/
private theorem exists_avoid [Infinite K] (S : Finset K) : ∃ x : K, x ∉ S :=
  Infinite.exists_notMem_finset S

/-- Degree-1 polynomial `α * t + β` vanishing at two distinct points `t₁ ≠ t₂` vanishes everywhere. -/
private theorem lin_eq_zero_of_two {α β t₁ t₂ : K} (hne : t₁ ≠ t₂)
    (h1 : α * t₁ + β = 0) (h2 : α * t₂ + β = 0) (t : K) : α * t + β = 0 := by
  have hα : α = 0 := by
    have : α * (t₁ - t₂) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne)
  have hβ : β = 0 := by rw [hα, zero_mul, zero_add] at h1; exact h1
  rw [hα, hβ]; ring

set_option maxHeartbeats 2000000 in
/-- Core point-level contradiction for `Prop63_3Sing` when `W ≠ 0` (unified for `k = 3` and `k = 4`):
at a generic point `a` with `(c1, c2, d1, d2) ≠ 0` (if `k = 3`) or `c1=c2=d1=d2=0, c0 ≠ 0` (if `k = 4`),
we obtain `E.exitGrad (E.upA a) 0 = 0 ∧ E.exitGrad (E.upA a) 1 = 0`. -/
private theorem prop633_e01_up_eq_zero {R c1 c2 d1 d2 c0 : MvPolynomial (Fin 8) K} {E : ExitData R}
    (hR : PolyMA R) (hG : GenericAgree (evalP R)) (hα : TypeAlpha R)
    (hU : E.ZUpEq {3, 4}) (hL : E.ZLoEq {3, 4})
    (hfree : ∀ f ∈ ([c1, c2, d1, d2, c0] : List (MvPolynomial (Fin 8) K)),
      (1 : Fin 8) ∉ f.vars ∧ (2 : Fin 8) ∉ f.vars ∧ (5 : Fin 8) ∉ f.vars ∧
      (6 : Fin 8) ∉ f.vars ∧ (7 : Fin 8) ∉ f.vars)
    (hW : rename emb034 E.eD * R - pderiv 7 R * (rename emb034 E.eD * X 7 + rename emb034 E.eN) =
      (X 1 - X 3) * (X 2 - X 3) * (X 5 - X 4) * c1 +
      (X 1 - X 3) * (X 2 - X 3) * (X 6 - X 4) * c2 +
      (X 1 - X 3) * (X 5 - X 4) * (X 6 - X 4) * d1 +
      (X 2 - X 3) * (X 5 - X 4) * (X 6 - X 4) * d2 +
      (X 1 - X 3) * (X 2 - X 3) * (X 5 - X 4) * (X 6 - X 4) * c0)
    (a : Fin 3 → K) (hDa : eval a E.eD ≠ 0) (hDu : eval (E.upA a) E.eD ≠ 0)
    (hlLo1 : eval a (E.lam 1) ≠ 0) (hlLo5 : eval a (E.lam 5) ≠ 0)
    (hlUp1 : eval (E.upA a) (E.lam 1) ≠ 0) (hlUp5 : eval (E.upA a) (E.lam 5) ≠ 0)
    (hk : (eval (O2MainConditional.loPt (a 0) (a 1) (a 2) 0) c1 ≠ 0 ∨
           eval (O2MainConditional.loPt (a 0) (a 1) (a 2) 0) c2 ≠ 0 ∨
           eval (O2MainConditional.loPt (a 0) (a 1) (a 2) 0) d1 ≠ 0 ∨
           eval (O2MainConditional.loPt (a 0) (a 1) (a 2) 0) d2 ≠ 0) ∨
          (c1 = 0 ∧ c2 = 0 ∧ d1 = 0 ∧ d2 = 0 ∧
           eval (O2MainConditional.loPt (a 0) (a 1) (a 2) 0) c0 ≠ 0)) :
    E.exitGrad (E.upA a) 0 = 0 ∧ E.exitGrad (E.upA a) 1 = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  classical
  have hD : E.eD ≠ 0 := fun h0 ↦ hDa (by rw [h0, map_zero])
  obtain ⟨a₀, ha₀⟩ := exists_eval_ne_zero633 hD
  have hl0 : E.lam 0 = 0 := lam_eq_zero_of E a₀ ha₀ (lgrad_zero hα)
  have hl7 : E.lam 7 = 0 := lam_eq_zero_of E a₀ ha₀ (lgrad_seven hα)
  have hl3 : E.lam 3 = 0 := (hL 3 (by decide)).mpr (by decide)
  have hl4 : E.lam 4 = 0 := (hL 4 (by decide)).mpr (by decide)
  have hl2 : E.lam 2 = -E.lam 1 := by
    have := lam_three E hα a₀ ha₀; rw [hl3] at this; linear_combination this
  have hl6 : E.lam 6 = -E.lam 5 := by
    have := lam_six E hα a₀ ha₀; rw [hl4] at this; linear_combination this
  set ea := E.exitAt a with hea
  set a' := E.upA a with ha'
  set p := O2MainConditional.loPt (a 0) (a 1) (a 2) 0 with hp
  set q := O2MainConditional.loPt (a 1) (a 2) ea 0 with hq
  set γ := rename emb034 E.eD with hγdef
  set δ := rename emb034 E.eN with hδdef
  set γa : K := eval a E.eD
  set γ' : K := eval a' E.eD
  have hloG := t631_grad hR E hl7 a
  have hupG := t631_grad hR E hl7 a'
  set lamLo : Fin 8 → K := fun k ↦ γa * eval a (E.lam k) with hlamLo
  set lamUp : Fin 8 → K := fun k ↦ γ' * eval a' (E.lam k) with hlamUp
  have hlo0 : eval p (pderiv 7 R) = 0 := hloG.1 0
  have hlo1 : ∀ k, eval p (pderiv k (pderiv 7 R)) = lamLo k := hloG.2
  have hup0 : eval q (pderiv 7 R) = 0 := by
    have := hupG.1 0; rwa [show O2MainConditional.loPt (a' 0) (a' 1) (a' 2) 0 = q from rfl] at this
  have hup1 : ∀ k, eval q (pderiv k (pderiv 7 R)) = lamUp k := fun k ↦ by
    have := hupG.2 k; rwa [show O2MainConditional.loPt (a' 0) (a' 1) (a' 2) 0 = q from rfl] at this
  have hlo1_ne : lamLo 1 ≠ 0 := mul_ne_zero hDa hlLo1
  have hlo5_ne : lamLo 5 ≠ 0 := mul_ne_zero hDa hlLo5
  have hup1_ne : lamUp 1 ≠ 0 := mul_ne_zero hDu hlUp1
  have hup5_ne : lamUp 5 ≠ 0 := mul_ne_zero hDu hlUp5
  have hlo_0 : lamLo 0 = 0 := by simp [hlamLo, hl0]
  have hlo_3 : lamLo 3 = 0 := by simp [hlamLo, hl3]
  have hlo_4 : lamLo 4 = 0 := by simp [hlamLo, hl4]
  have hlo_7 : lamLo 7 = 0 := by simp [hlamLo, hl7]
  have hlo_2 : lamLo 2 = -lamLo 1 := by simp [hlamLo, hl2]
  have hlo_6 : lamLo 6 = -lamLo 5 := by simp [hlamLo, hl6]
  have hup_0 : lamUp 0 = 0 := by simp [hlamUp, hl0]
  have hup_3 : lamUp 3 = 0 := by simp [hlamUp, hl3]
  have hup_4 : lamUp 4 = 0 := by simp [hlamUp, hl4]
  have hup_7 : lamUp 7 = 0 := by simp [hlamUp, hl7]
  have hup_2 : lamUp 2 = -lamUp 1 := by simp [hlamUp, hl2]
  have hup_6 : lamUp 6 = -lamUp 5 := by simp [hlamUp, hl6]
  set e0' : K := E.exitGrad a' 0
  set e1' : K := E.exitGrad a' 1
  set e2a : K := E.exitGrad a 2
  -- Extract `(D1, D2, P1)` with `D1 ≠ 0` and leading `W_k^a` nonzero at `t0 = P1 + (lamLo 1 / lamLo 5) * (D1 - D2)`
  set r : K := lamLo 1 / lamLo 5
  have hr_ne : r ≠ 0 := div_ne_zero hlo1_ne hlo5_ne
  -- Unify `k = 3` and `k = 4` by splitting on `hk`!
  -- Define `kOrd : ℕ` (`3` or `4`) and the leading value `wk_val (x1 x2 x5 x6 : K) : K` at `p`.
  have hW_case : ∃ (kOrd : ℕ) (hkOrd : kOrd = 3 ∨ kOrd = 4) (D1 D2 P1 : K)
      (Wlead : K → K → K → K → K),
      D1 ≠ 0 ∧
      Wlead D1 D2 P1 (P1 + r * (D1 - D2)) ≠ 0 ∧
      (∀ (t : K), Wlead D1 D2 P1 t =
        Wlead D1 D2 P1 (P1 + r * (D1 - D2)) + (t - (P1 + r * (D1 - D2))) *
          (Wlead D1 D2 P1 (P1 + r * (D1 - D2) + 1) - Wlead D1 D2 P1 (P1 + r * (D1 - D2)))) ∧
      (∀ (x0 x1 x2 x3 x4 x5 x6 : K) (u : Fin 8 → PowerSeries K),
        ∃ g : PowerSeries K,
          aeval (fun m ↦ PC (p m) + PX * (PC (![x0, x1, x2, x3, x4, x5, x6, 0] m) + PX * u m))
            ((X 1 - X 3) * (X 2 - X 3) * (X 5 - X 4) * c1 +
             (X 1 - X 3) * (X 2 - X 3) * (X 6 - X 4) * c2 +
             (X 1 - X 3) * (X 5 - X 4) * (X 6 - X 4) * d1 +
             (X 2 - X 3) * (X 5 - X 4) * (X 6 - X 4) * d2 +
             (X 1 - X 3) * (X 2 - X 3) * (X 5 - X 4) * (X 6 - X 4) * c0) =
          PX ^ kOrd * (PC (Wlead (x1 - x3) (x2 - x3) (x5 - x4) (x6 - x4)) + PX * g)) ∧
      (∀ (w : Fin 8 → PowerSeries K),
        (∀ m, PCC (w m) = q m) →
        (∃ g : PowerSeries K, w 1 - w 3 = PX * g) →
        (∃ g : PowerSeries K, w 2 - w 3 = PX * g) →
        (∃ g : PowerSeries K, w 5 - w 4 = PX ^ (kOrd - 1) * g) →
        (∃ g : PowerSeries K, w 6 - w 4 = PX ^ (kOrd - 1) * g) →
        ∃ g : PowerSeries K,
          aeval w ((X 1 - X 3) * (X 2 - X 3) * (X 5 - X 4) * c1 +
             (X 1 - X 3) * (X 2 - X 3) * (X 6 - X 4) * c2 +
             (X 1 - X 3) * (X 5 - X 4) * (X 6 - X 4) * d1 +
             (X 2 - X 3) * (X 5 - X 4) * (X 6 - X 4) * d2 +
             (X 1 - X 3) * (X 2 - X 3) * (X 5 - X 4) * (X 6 - X 4) * c0) =
          PX ^ (kOrd + 1) * g) ∧
      (∀ (w : Fin 8 → PowerSeries K),
        (∃ g : PowerSeries K, w 1 - w 3 = PX * g) →
        (∃ g : PowerSeries K, w 2 - w 3 = PX * g) →
        (∃ g : PowerSeries K, w 5 - w 4 = PX * g) →
        (∃ g : PowerSeries K, w 6 - w 4 = PX * g) →
        ∃ g : PowerSeries K,
          aeval w ((X 1 - X 3) * (X 2 - X 3) * (X 5 - X 4) * c1 +
             (X 1 - X 3) * (X 2 - X 3) * (X 6 - X 4) * c2 +
             (X 1 - X 3) * (X 5 - X 4) * (X 6 - X 4) * d1 +
             (X 2 - X 3) * (X 5 - X 4) * (X 6 - X 4) * d2 +
             (X 1 - X 3) * (X 2 - X 3) * (X 5 - X 4) * (X 6 - X 4) * c0) =
          PX ^ kOrd * g) := by
    rcases hk with hk3 | ⟨hc1z, hc2z, hd1z, hd2z, hc0ne⟩
    · -- k = 3
      obtain ⟨D1, D2, P1, hD1, hWn⟩ := exists_nondiv_k3 hk3 hr_ne
      refine ⟨3, Or.inl rfl, D1, D2, P1,
        fun a1 a2 b1 b2 ↦ a1 * a2 * (eval p c1 * b1 + eval p c2 * b2) +
          b1 * b2 * (eval p d1 * a1 + eval p d2 * a2),
        hD1, hWn, fun t ↦ by ring, ?_, ?_, ?_⟩
      · intro x0 x1 x2 x3 x4 x5 x6 u
        set pt : Fin 8 → PowerSeries K :=
          fun m ↦ PC (p m) + PX * (PC (![x0, x1, x2, x3, x4, x5, x6, 0] m) + PX * u m)
        have hd1' : pt 1 - pt 3 = PX * (PC (x1 - x3) + PX * (u 1 - u 3)) := by
          simp [pt, hp, O2MainConditional.loPt]; ring
        have hd2' : pt 2 - pt 3 = PX * (PC (x2 - x3) + PX * (u 2 - u 3)) := by
          simp [pt, hp, O2MainConditional.loPt]; ring
        have hp1' : pt 5 - pt 4 = PX * (PC (x5 - x4) + PX * (u 5 - u 4)) := by
          simp [pt, hp, O2MainConditional.loPt]; ring
        have hp2' : pt 6 - pt 4 = PX * (PC (x6 - x4) + PX * (u 6 - u 4)) := by
          simp [pt, hp, O2MainConditional.loPt]; ring
        have hcc_f : ∀ f : MvPolynomial (Fin 8) K, ∃ g : PowerSeries K, aeval pt f = PC (eval p f) + PX * g := by
          intro f
          obtain ⟨g', hg'⟩ := aeval_ps_first f p (fun m ↦ PC (![x0, x1, x2, x3, x4, x5, x6, 0] m) + PX * u m)
          exact ⟨PC (∑ k, eval p (pderiv k f) * PCC (PC (![x0, x1, x2, x3, x4, x5, x6, 0] k) + PX * u k)) + PX * g', hg'⟩
        obtain ⟨gc1, hgc1⟩ := hcc_f c1; obtain ⟨gc2, hgc2⟩ := hcc_f c2
        obtain ⟨gd1, hgd1⟩ := hcc_f d1; obtain ⟨gd2, hgd2⟩ := hcc_f d2
        obtain ⟨gc0, hgc0⟩ := hcc_f c0
        simp only [map_add, map_mul, map_sub, aeval_X, hd1', hd2', hp1', hp2', hgc1, hgc2, hgd1, hgd2, hgc0]
        set A1 := PC x1 - PC x3; set U1 := u 1 - u 3
        set A2 := PC x2 - PC x3; set U2 := u 2 - u 3
        set B1 := PC x5 - PC x4; set V1 := u 5 - u 4
        set B2 := PC x6 - PC x4; set V2 := u 6 - u 4
        refine ⟨(A1 * A2 * V1 + A1 * U2 * (B1 + PX * V1) + U1 * (A2 + PX * U2) * (B1 + PX * V1)) * (PC (eval p c1) + PX * gc1) +
            A1 * A2 * B1 * gc1 +
            (A1 * A2 * V2 + A1 * U2 * (B2 + PX * V2) + U1 * (A2 + PX * U2) * (B2 + PX * V2)) * (PC (eval p c2) + PX * gc2) +
            A1 * A2 * B2 * gc2 +
            (A1 * B1 * V2 + A1 * V1 * (B2 + PX * V2) + U1 * (B1 + PX * V1) * (B2 + PX * V2)) * (PC (eval p d1) + PX * gd1) +
            A1 * B1 * B2 * gd1 +
            (A2 * B1 * V2 + A2 * V1 * (B2 + PX * V2) + U2 * (B1 + PX * V1) * (B2 + PX * V2)) * (PC (eval p d2) + PX * gd2) +
            A2 * B1 * B2 * gd2 +
            (A1 + PX * U1) * (A2 + PX * U2) * (B1 + PX * V1) * (B2 + PX * V2) * (PC (eval p c0) + PX * gc0), ?_⟩
        ring
      · intro w _ ⟨g1, hg1⟩ ⟨g2, hg2⟩ ⟨g5, hg5⟩ ⟨g6, hg6⟩
        simp only [map_add, map_mul, map_sub, aeval_X, hg1, hg2, hg5, hg6]
        refine ⟨g1 * g2 * g5 * aeval w c1 + g1 * g2 * g6 * aeval w c2 +
            PX * (g1 * g5 * g6 * aeval w d1 + g2 * g5 * g6 * aeval w d2) +
            PX ^ 2 * (g1 * g2 * g5 * g6 * aeval w c0), ?_⟩
        ring
      · intro w ⟨g1, hg1⟩ ⟨g2, hg2⟩ ⟨g5, hg5⟩ ⟨g6, hg6⟩
        simp only [map_add, map_mul, map_sub, aeval_X, hg1, hg2, hg5, hg6]
        refine ⟨g1 * g2 * g5 * aeval w c1 + g1 * g2 * g6 * aeval w c2 +
            g1 * g5 * g6 * aeval w d1 + g2 * g5 * g6 * aeval w d2 +
            PX * (g1 * g2 * g5 * g6 * aeval w c0), ?_⟩
        ring
    · -- k = 4
      obtain ⟨D1, D2, P1, hD1, hWn⟩ := exists_nondiv_k4 hc0ne hr_ne
      refine ⟨4, Or.inr rfl, D1, D2, P1, fun a1 a2 b1 b2 ↦ eval p c0 * a1 * a2 * b1 * b2,
        hD1, hWn, fun t ↦ by ring, ?_, ?_, ?_⟩
      · intro x0 x1 x2 x3 x4 x5 x6 u
        set pt : Fin 8 → PowerSeries K :=
          fun m ↦ PC (p m) + PX * (PC (![x0, x1, x2, x3, x4, x5, x6, 0] m) + PX * u m)
        have hd1' : pt 1 - pt 3 = PX * (PC (x1 - x3) + PX * (u 1 - u 3)) := by
          simp [pt, hp, O2MainConditional.loPt]; ring
        have hd2' : pt 2 - pt 3 = PX * (PC (x2 - x3) + PX * (u 2 - u 3)) := by
          simp [pt, hp, O2MainConditional.loPt]; ring
        have hp1' : pt 5 - pt 4 = PX * (PC (x5 - x4) + PX * (u 5 - u 4)) := by
          simp [pt, hp, O2MainConditional.loPt]; ring
        have hp2' : pt 6 - pt 4 = PX * (PC (x6 - x4) + PX * (u 6 - u 4)) := by
          simp [pt, hp, O2MainConditional.loPt]; ring
        obtain ⟨gc0', hgc0'⟩ := aeval_ps_first c0 p (fun m ↦ PC (![x0, x1, x2, x3, x4, x5, x6, 0] m) + PX * u m)
        set gc0 := PC (∑ k, eval p (pderiv k c0) * PCC (PC (![x0, x1, x2, x3, x4, x5, x6, 0] k) + PX * u k)) + PX * gc0'
        have hgc0 : aeval pt c0 = PC (eval p c0) + PX * gc0 := hgc0'
        simp only [hc1z, hc2z, hd1z, hd2z, mul_zero, zero_add, add_zero, map_mul, map_sub, aeval_X,
          hd1', hd2', hp1', hp2', hgc0]
        set A1 := PC x1 - PC x3; set U1 := u 1 - u 3
        set A2 := PC x2 - PC x3; set U2 := u 2 - u 3
        set B1 := PC x5 - PC x4; set V1 := u 5 - u 4
        set B2 := PC x6 - PC x4; set V2 := u 6 - u 4
        refine ⟨(A1 * A2 * B1 * V2 + A1 * A2 * V1 * (B2 + PX * V2) +
            A1 * U2 * (B1 + PX * V1) * (B2 + PX * V2) +
            U1 * (A2 + PX * U2) * (B1 + PX * V1) * (B2 + PX * V2)) * (PC (eval p c0) + PX * gc0) +
            A1 * A2 * B1 * B2 * gc0, ?_⟩
        ring
      · intro w _ ⟨g1, hg1⟩ ⟨g2, hg2⟩ ⟨g5, hg5⟩ ⟨g6, hg6⟩
        simp only [hc1z, hc2z, hd1z, hd2z, mul_zero, zero_add, add_zero, map_mul, map_sub, aeval_X,
          hg1, hg2, hg5, hg6]
        refine ⟨PX ^ 3 * (g1 * g2 * g5 * g6 * aeval w c0), ?_⟩; ring
      · intro w ⟨g1, hg1⟩ ⟨g2, hg2⟩ ⟨g5, hg5⟩ ⟨g6, hg6⟩
        simp only [hc1z, hc2z, hd1z, hd2z, mul_zero, zero_add, add_zero, map_mul, map_sub, aeval_X,
          hg1, hg2, hg5, hg6]
        refine ⟨g1 * g2 * g5 * g6 * aeval w c0, ?_⟩; ring
  obtain ⟨kOrd, hkOrd, D1, D2, P1, Wlead, hD1, hW_t0, hW_aff, hW_lo_ev, hW_up1_ev, hW_up4_ev⟩ := hW_case
  set t0 : K := P1 + r * (D1 - D2) with ht0
  -- Choose `x23` so `L0 = lamLo 1 * (D1 - D2) - lamLo 5 * x23 ≠ 0`
  obtain ⟨x23, hx23_mem⟩ := exists_avoid ({lamLo 1 * (D1 - D2) / lamLo 5} : Finset K)
  have hL0_ne : lamLo 1 * (D1 - D2) - lamLo 5 * x23 ≠ 0 := by
    intro h0; apply hx23_mem; rw [Finset.mem_singleton]
    field_simp [hlo5_ne]; linear_combination -h0
  -- Key claim: for any `s` with `L2(s) = lamLo 1 * D1 + lamLo 5 * (P1 - s) ≠ 0`,
  -- we get `e0' * D1 + e1' * (P1 - s) = 0`!
  have hlin_s : ∀ s : K, lamLo 1 * D1 + lamLo 5 * (P1 - s) ≠ 0 →
      e0' * D1 + e1' * (P1 - s) = 0 := by
    intro s hL2_ne
    -- Base `q0` of `up-1` (completely independent of `t`!)
    set q0 : Fin 8 → PowerSeries K :=
      ![PC (a 1) + PX * PC D1, PC (a 2), PC (a 2), PC (a 2) + PX * PC P1,
        PC ea, PC ea, PC ea, 0] with hq0
    set f0 : PowerSeries K := aeval q0 (pderiv 7 R)
    -- `f0` vanishes to order ≥ 2 (`coeff 0 = 0`, `coeff 1 = 0`)
    have hf0_2 : ∃ (fc2 fc3 : K) (f_rem : PowerSeries K),
        f0 = PX ^ 2 * (PC fc2 + PX * (PC fc3 + PX * f_rem)) := by
      obtain ⟨gf0, hgf0⟩ := aeval_ps_first (pderiv 7 R) q ![PC D1, 0, 0, PC P1, 0, 0, 0, 0]
      have hq0_eq : q0 = fun m ↦ PC (q m) + PX * (![PC D1, 0, 0, PC P1, 0, 0, 0, 0] m) := by
        funext m; fin_cases m <;> simp [hq0, hq, O2MainConditional.loPt]
      have h1_zero : ∑ k : Fin 8, eval q (pderiv k (pderiv 7 R)) *
          PCC ((![PC D1, 0, 0, PC P1, 0, 0, 0, 0] : Fin 8 → PowerSeries K) k) = 0 := by
        rw [Fin.sum_univ_eight]; simp [hup1, hup_0, hup_3]
      have hf0_eq : f0 = PX ^ 2 * gf0 := by
        show aeval q0 (pderiv 7 R) = _
        rw [hq0_eq, hgf0, hup0, h1_zero, map_zero, zero_add]; ring
      set fc2 : K := PCC gf0
      set g1 := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) gf0
      have hg1 : gf0 = PC fc2 + PX * g1 := by
        have := PowerSeries.eq_shift_mul_X_add_const gf0; linear_combination this
      set fc3 : K := PCC g1
      set g2 := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) g1
      have hg2 : g1 = PC fc3 + PX * g2 := by
        have := PowerSeries.eq_shift_mul_X_add_const g1; linear_combination this
      exact ⟨fc2, fc3, g2, by rw [hf0_eq, hg1, hg2]⟩
    obtain ⟨fc2, fc3, f_rem, hf0_eq⟩ := hf0_2
    -- `η2` is independent of `t`
    set η2 : K := -Wlead D1 0 P1 s / (γa * (lamLo 1 * D1 + lamLo 5 * (P1 - s)))
    -- Run `(up-1, up-4)` at any `t` avoiding 3 bad values (`L1(t) = 0`, `L3(t) = 0`, `α4(t) = 0`)
    have h_at_t : ∀ t : K,
        lamLo 1 * (D1 - D2) + lamLo 5 * (P1 - t) ≠ 0 →
        lamLo 1 * D2 + lamLo 5 * (t - s) ≠ 0 →
        lamUp 1 * (P1 - t) - lamUp 5 * (e2a * x23) ≠ 0 →
        (kOrd = 3 → (e0' * D1 + e1' * (P1 - s)) *
          (fc2 + lamUp 5 * (-Wlead D1 D2 P1 t / (γa * (lamLo 1 * (D1 - D2) + lamLo 5 * (P1 - t))) - η2)) = 0) ∧
        (kOrd = 4 → fc2 ≠ 0 → (e0' * D1 + e1' * (P1 - s)) * fc2 = 0) ∧
        (kOrd = 4 → fc2 = 0 → (e0' * D1 + e1' * (P1 - s)) *
          (fc3 + lamUp 5 * (-Wlead D1 D2 P1 t / (γa * (lamLo 1 * (D1 - D2) + lamLo 5 * (P1 - t))) - η2)) = 0) := by
      intro t hL1_ne hL3_ne hα4_ne
      set z : Fin 11 → PowerSeries K :=
        ![PC (a 0), PC (a 1) + PX * PC D1, PC (a 1) + PX * PC D2, PC (a 1), PC (a 1),
          PC (a 2), PC (a 2), PC (a 2) + PX * PC P1, PC (a 2) + PX * PC x23,
          PC (a 2) + PX * PC t, PC (a 2) + PX * PC s] with hzdef
      set uLo : Fin 4 → Fin 8 → K :=
        ![![0, D1, D2, 0, 0, 0, x23, 0],
          ![0, D1, D2, 0, 0, P1, t, 0],
          ![0, D1, 0, 0, 0, P1, s, 0],
          ![0, D2, 0, 0, x23, t, s, 0]] with huLo
      have hloPt : ∀ c, loPtR z c 0 = fun m ↦ PC (p m) + PX * PC (uLo c m) := fun c ↦ by
        funext m; fin_cases c <;> fin_cases m <;> simp [loPtR, loIdx, hzdef, huLo, hp, O2MainConditional.loPt]
      have hloA_eq : ∀ c, loAR R z c = aeval (loPtR z c 0) (pderiv 7 R) := fun c ↦ by
        have h := t631_slope hR (loPtR z c 0)
        rwa [show Function.update (loPtR z c 0) 7 1 = loPtR z c 1 by funext k; fin_cases k <;> simp [loPtR, Function.update],
          show Function.update (loPtR z c 0) 7 0 = loPtR z c 0 by funext k; fin_cases k <;> simp [loPtR, Function.update]] at h
      set lc : Fin 4 → K :=
        ![lamLo 1 * (D1 - D2) - lamLo 5 * x23,
          lamLo 1 * (D1 - D2) + lamLo 5 * (P1 - t),
          lamLo 1 * D1 + lamLo 5 * (P1 - s),
          lamLo 1 * D2 + lamLo 5 * (t - s)]
      have hlc_ne : ∀ c : Fin 4, lc c ≠ 0 := fun c ↦ by
        fin_cases c <;> assumption
      have hA_exp : ∀ c, ∃ u : PowerSeries K, loAR R z c = PX * u ∧ PCC u = lc c := by
        intro c
        obtain ⟨g, hg⟩ := aeval_ps_first (pderiv 7 R) p (fun m ↦ PC (uLo c m))
        refine ⟨PC (∑ k, eval p (pderiv k (pderiv 7 R)) * uLo c k) + PX * g, ?_, ?_⟩
        · rw [hloA_eq c, hloPt c, hg, hlo0, map_zero, zero_add]; simp
        · simp only [map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
            zero_mul, add_zero]
          fin_cases c <;> simp [Fin.sum_univ_eight, hlo1, huLo, hlo_0, hlo_3, hlo_4, hlo_7, hlo_2, hlo_6, lc] <;> ring
      choose uA huA_eq huA_cc using hA_exp
      have huA_inv : ∀ c, uA c * (uA c)⁻¹ = 1 := fun c ↦
        PowerSeries.mul_inv_cancel _ (by rw [huA_cc]; exact hlc_ne c)
      set γc : Fin 4 → PowerSeries K := fun c ↦ aeval (loPtR z c 0) γ
      set δc : Fin 4 → PowerSeries K := fun c ↦ aeval (loPtR z c 0) δ
      have hγc_cc : ∀ c, PCC (γc c) = γa := fun c ↦ by
        rw [t631_cc_aeval]
        have hcc : (fun m ↦ PCC (loPtR z c 0 m)) = p := funext fun m ↦ by rw [hloPt]; simp
        rw [hcc, hγdef, hp, eval_loPt_rename_emb034]
      have hγc_inv : ∀ c, γc c * (γc c)⁻¹ = 1 := fun c ↦
        PowerSeries.mul_inv_cancel _ (by rw [hγc_cc]; exact hDa)
      -- On cubes 0, 1, 2: `(X₀, X₃, X₄) = (a₀, a₁, a₂)` identically, so `-δc c * (γc c)⁻¹ = PC ea`!
      have hconst012 : ∀ c : Fin 4, c ≠ 3 → -δc c * (γc c)⁻¹ = PC ea := by
        intro c hc3
        have hpt034 : ∀ m : Fin 8, m = 0 ∨ m = 3 ∨ m = 4 → loPtR z c 0 m = PC (p m) := fun m hm ↦ by
          fin_cases c
          · rcases hm with rfl | rfl | rfl <;> simp [loPtR, loIdx, hzdef, hp, O2MainConditional.loPt]
          · rcases hm with rfl | rfl | rfl <;> simp [loPtR, loIdx, hzdef, hp, O2MainConditional.loPt]
          · rcases hm with rfl | rfl | rfl <;> simp [loPtR, loIdx, hzdef, hp, O2MainConditional.loPt]
          · exact absurd rfl hc3
        have hγ_eq : γc c = PC γa := by
          have h1 : eval p γ = γa := by rw [hγdef, hp, eval_loPt_rename_emb034]
          rw [← h1, ← t631_aeval_const p γ]
          refine (hom_congr_vars (by ext; simp) (fun v hv _ ↦ ?_) rfl :
            (aeval (loPtR z c 0)).toRingHom γ = (aeval (fun m ↦ PC (p m))).toRingHom γ)
          have h034 : v = 0 ∨ v = 3 ∨ v = 4 := by
            by_contra h'; push Not at h'; exact notMem_vars_rename_emb034 h'.1 h'.2.1 h'.2.2 hv
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]; exact hpt034 v h034
        have hδ_eq : δc c = PC (eval a E.eN) := by
          have h1 : eval p δ = eval a E.eN := by rw [hδdef, hp, eval_loPt_rename_emb034]
          rw [← h1, ← t631_aeval_const p δ]
          refine (hom_congr_vars (by ext; simp) (fun v hv _ ↦ ?_) rfl :
            (aeval (loPtR z c 0)).toRingHom δ = (aeval (fun m ↦ PC (p m))).toRingHom δ)
          have h034 : v = 0 ∨ v = 3 ∨ v = 4 := by
            by_contra h'; push Not at h'; exact notMem_vars_rename_emb034 h'.1 h'.2.1 h'.2.2 hv
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]; exact hpt034 v h034
        have hinv := hγc_inv c; rw [hγ_eq] at hinv
        have hlin : PC (eval a E.eN + ea * γa) = (0 : PowerSeries K) := by
          have hDa' : eval a E.eD ≠ 0 := hDa
          rw [show eval a E.eN + ea * γa = 0 by dsimp only [γa]; rw [hea, ExitData.exitAt]; field_simp [hDa']; ring, map_zero]
        simp only [map_add, map_mul] at hlin
        rw [hγ_eq, hδ_eq]; linear_combination (-(PC γa)⁻¹) * hlin + PC ea * hinv
      -- On cube 3: `-δc 3 * (γc 3)⁻¹ = PC ea + PX * (PC (e2a * x23) + PX * r3)`
      have h3_base : ∃ r3b : PowerSeries K, -δc 3 * (γc 3)⁻¹ = PC ea + PX * (PC (e2a * x23) + PX * r3b) := by
        obtain ⟨gγ, hgγ⟩ := aeval_ps_first γ p (fun m ↦ PC (uLo 3 m))
        obtain ⟨gδ, hgδ⟩ := aeval_ps_first δ p (fun m ↦ PC (uLo 3 m))
        have hγs : ∑ k, eval p (pderiv k γ) * PCC (PC (uLo 3 k)) = eval a (pderiv 2 E.eD) * x23 := by
          rw [Fin.sum_univ_eight]; simp [hγdef, pderiv_rename_emb034, huLo, hp, eval_loPt_rename_emb034]
        have hδs : ∑ k, eval p (pderiv k δ) * PCC (PC (uLo 3 k)) = eval a (pderiv 2 E.eN) * x23 := by
          rw [Fin.sum_univ_eight]; simp [hδdef, pderiv_rename_emb034, huLo, hp, eval_loPt_rename_emb034]
        have hγ3 : γc 3 = PC γa + PX * (PC (eval a (pderiv 2 E.eD) * x23) + PX * gγ) := by
          change aeval (loPtR z 3 0) γ = _
          rw [hloPt 3, hgγ, hγs, hγdef, hp, eval_loPt_rename_emb034]
        have hδ3 : δc 3 = PC (eval a E.eN) + PX * (PC (eval a (pderiv 2 E.eN) * x23) + PX * gδ) := by
          change aeval (loPtR z 3 0) δ = _
          rw [hloPt 3, hgδ, hδs, hδdef, hp, eval_loPt_rename_emb034]
        have hnum : -δc 3 - (PC ea + PX * PC (e2a * x23)) * γc 3 =
            PX ^ 2 * (-gδ - PC ea * gγ - PC (e2a * x23) * (PC (eval a (pderiv 2 E.eD) * x23) + PX * gγ)) := by
          rw [hγ3, hδ3]
          have hDa' : eval a E.eD ≠ 0 := hDa
          have s0 : PC (eval a E.eN + ea * γa) = (0 : PowerSeries K) := by
            rw [show eval a E.eN + ea * γa = 0 by dsimp only [γa]; rw [hea, ExitData.exitAt]; field_simp [hDa']; ring, map_zero]
          have s1 : PC (eval a (pderiv 2 E.eN) * x23 + ea * (eval a (pderiv 2 E.eD) * x23) + e2a * x23 * γa) =
              (0 : PowerSeries K) := by
            rw [show eval a (pderiv 2 E.eN) * x23 + ea * (eval a (pderiv 2 E.eD) * x23) + e2a * x23 * γa = 0 by
              dsimp only [γa]; rw [show e2a = E.exitGrad a 2 from rfl, hea, ExitData.exitGrad, ExitData.exitAt]; field_simp [hDa']; ring,
              map_zero]
          simp only [map_add, map_mul] at s0 s1 ⊢
          linear_combination -s0 - PX * s1
        refine ⟨(-gδ - PC ea * gγ - PC (e2a * x23) * (PC (eval a (pderiv 2 E.eD) * x23) + PX * gγ)) * (γc 3)⁻¹, ?_⟩
        have hinv := hγc_inv 3
        linear_combination (γc 3)⁻¹ * hnum + (PC ea + PX * PC (e2a * x23)) * hinv
      -- Evaluate `W` on lower cubes `c = 0, 1, 2, 3`
      set Wrhs := (X 1 - X 3) * (X 2 - X 3) * (X 5 - X 4) * c1 +
        (X 1 - X 3) * (X 2 - X 3) * (X 6 - X 4) * c2 +
        (X 1 - X 3) * (X 5 - X 4) * (X 6 - X 4) * d1 +
        (X 2 - X 3) * (X 5 - X 4) * (X 6 - X 4) * d2 +
        (X 1 - X 3) * (X 2 - X 3) * (X 5 - X 4) * (X 6 - X 4) * c0
      set wlo : Fin 4 → K :=
        ![Wlead D1 D2 0 x23, Wlead D1 D2 P1 t, Wlead D1 0 P1 s, Wlead D2 0 (t - x23) (s - x23)]
      have hW_lo : ∀ c : Fin 4, ∃ g : PowerSeries K,
          aeval (loPtR z c 0) Wrhs = PX ^ kOrd * (PC (wlo c) + PX * g) := fun c ↦ by
        have hpt' : loPtR z c 0 = fun m ↦ PC (p m) + PX * (PC (![uLo c 0, uLo c 1, uLo c 2, uLo c 3,
            uLo c 4, uLo c 5, uLo c 6, 0] m) + PX * (0 : Fin 8 → PowerSeries K) m) := by
          rw [hloPt c]; funext m; fin_cases c <;> fin_cases m <;> simp [huLo]
        rw [hpt']
        obtain ⟨g, hg⟩ := hW_lo_ev (uLo c 0) (uLo c 1) (uLo c 2) (uLo c 3) (uLo c 4) (uLo c 5) (uLo c 6) 0
        refine ⟨g, ?_⟩; rw [hg]
        fin_cases c <;> simp [huLo, wlo]
      choose gwlo hgwlo using hW_lo
      set y : Fin 4 → PowerSeries K := fun c ↦
        -δc c * (γc c)⁻¹ - PX ^ (kOrd - 1) * ((PC (wlo c) + PX * gwlo c) * (γc c)⁻¹ * (uA c)⁻¹)
      have hroot : ∀ c, loBR R z c = -(y c * loAR R z c) := fun c ↦ by
        have h := congrArg (aeval (loPtR z c 0)) hW
        simp only [map_sub, map_mul, map_add, aeval_X, show loPtR z c 0 7 = 0 by simp [loPtR],
          mul_zero, zero_add] at h
        change γc c * loBR R z c - aeval (loPtR z c 0) (pderiv 7 R) * δc c = aeval (loPtR z c 0) Wrhs at h
        rw [← hloA_eq c, hgwlo c, huA_eq c] at h
        have hpow : PX ^ kOrd = PX ^ (kOrd - 1) * PX := by
          rcases hkOrd with h3 | h4
          · simp [h3, pow_succ]
          · simp [h4, pow_succ]
        rw [hpow] at h
        have hinvγ := hγc_inv c; have hinvA := huA_inv c
        rw [huA_eq c]; simp only [y]
        linear_combination (γc c)⁻¹ * h - loBR R z c * hinvγ -
          (PX ^ (kOrd - 1) * (PC (wlo c) + PX * gwlo c) * (γc c)⁻¹ * PX) * hinvA
      have hAne : ∀ c, loAR R z c ≠ 0 := fun c ↦ by
        rw [huA_eq c]
        exact mul_ne_zero PowerSeries.X_ne_zero fun h0 ↦ hlc_ne c (by rw [← huA_cc c, h0, map_zero])
      -- Expand `y 0, y 1, y 2` as `PC ea + PX^(kOrd - 1) * (PC η_c + PX * r_c)`
      set ηc : Fin 4 → K := fun c ↦ -wlo c / (γa * lc c)
      have hy012 : ∀ c : Fin 4, c ≠ 3 → ∃ rc : PowerSeries K,
          y c = PC ea + PX ^ (kOrd - 1) * (PC (ηc c) + PX * rc) := by
        intro c hc3
        set term := -((PC (wlo c) + PX * gwlo c) * (γc c)⁻¹ * (uA c)⁻¹)
        have hcc : PCC term = ηc c := by
          simp only [term, map_neg, map_mul, map_add, PowerSeries.constantCoeff_C,
            PowerSeries.constantCoeff_X, zero_mul, add_zero, PowerSeries.constantCoeff_inv,
            hγc_cc c, huA_cc c, ηc]
          field_simp [hDa, hlc_ne c]
        refine ⟨PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) term, ?_⟩
        have hsh := PowerSeries.eq_shift_mul_X_add_const term
        rw [hcc] at hsh
        simp only [y, hconst012 c hc3]
        linear_combination PX ^ (kOrd - 1) * hsh
      obtain ⟨r0, hr0⟩ := hy012 0 (by decide)
      obtain ⟨r1, hr1⟩ := hy012 1 (by decide)
      obtain ⟨r2, hr2⟩ := hy012 2 (by decide)
      obtain ⟨r3b, hr3b⟩ := h3_base
      have hy3 : ∃ r3 : PowerSeries K, y 3 = PC ea + PX * (PC (e2a * x23) + PX * r3) := by
        have hpow2 : ∃ p2 : PowerSeries K, PX ^ (kOrd - 1) = PX ^ 2 * p2 := by
          rcases hkOrd with h3 | h4
          · exact ⟨1, by simp [h3]⟩
          · exact ⟨PX, by simp [h4, pow_succ]⟩
        obtain ⟨p2, hp2⟩ := hpow2
        refine ⟨r3b - p2 * ((PC (wlo 3) + PX * gwlo 3) * (γc 3)⁻¹ * (uA 3)⁻¹), ?_⟩
        simp only [y, hr3b, hp2]; ring
      obtain ⟨r3, hr3⟩ := hy3
      -- Now apply `family_cross_dom` to `(up-1, up-4)` = `(0, 3)`!
      have hcross := family_cross_dom hR hG hroot hAne 0 3
      have hupA : ∀ m, aeval (upPtY z y m 1) R - aeval (upPtY z y m 0) R =
          aeval (upPtY z y m 0) (pderiv 7 R) := fun m ↦ by
        have h := t631_slope hR (upPtY z y m 0); rwa [upPtY_update, upPtY_update] at h
      rw [hupA 0, hupA 3] at hcross
      have hWm : ∀ m : Fin 4,
          aeval (upPtY z y m 0) γ * aeval (upPtY z y m 0) R -
            aeval (upPtY z y m 0) (pderiv 7 R) * aeval (upPtY z y m 0) δ =
          aeval (upPtY z y m 0) Wrhs := fun m ↦ by
        have h := congrArg (aeval (upPtY z y m 0)) hW
        simpa [upPtY, hγdef, hδdef, Wrhs] using h
      set γ1 := aeval (upPtY z y 0 0) γ; set δ1 := aeval (upPtY z y 0 0) δ
      set γ4 := aeval (upPtY z y 3 0) γ; set δ4 := aeval (upPtY z y 3 0) δ
      set A1 := aeval (upPtY z y 0 0) (pderiv 7 R); set A4 := aeval (upPtY z y 3 0) (pderiv 7 R)
      set W1 := aeval (upPtY z y 0 0) Wrhs; set W4 := aeval (upPtY z y 3 0) Wrhs
      have hkey : (δ1 * γ4 - δ4 * γ1) * A1 * A4 = (γ1 * W4) * A1 - (γ4 * W1) * A4 := by
        linear_combination γ1 * γ4 * hcross - (γ4 * A4) * hWm 0 + (γ1 * A1) * hWm 3
      -- 1. Expand `A1 = f0 + PX^(kOrd - 1) * (PC (lamUp 5 * (ηc 1 - ηc 2)) + PX * gA1)` via `aeval_add_X_pow`!
      set u1 : Fin 8 → PowerSeries K :=
        ![0, 0, 0, 0, PC (ηc 0) + PX * r0, PC (ηc 1) + PX * r1, PC (ηc 2) + PX * r2, 0]
      have hpt1_eq : upPtY z y 0 0 = fun m ↦ q0 m + PX ^ (kOrd - 1) * u1 m := by
        funext m; fin_cases m <;> simp [upPtY, upIdx, upperLow, hzdef, hr0, hr1, hr2, hq0, u1]
      have hq0_cc : ∀ m, PCC (q0 m) = q m := fun m ↦ by
        fin_cases m <;> simp [hq0, hq, O2MainConditional.loPt]
      have hkm1 : 1 ≤ kOrd - 1 := by rcases hkOrd with h3 | h4 <;> omega
      obtain ⟨gA1, hgA1⟩ := aeval_add_X_pow (pderiv 7 R) q q0 u1 hq0_cc (kOrd - 1) hkm1
      have hA1_eq : A1 = f0 + PX ^ (kOrd - 1) * (PC (lamUp 5 * (ηc 1 - ηc 2)) + PX * gA1) := by
        show aeval (upPtY z y 0 0) (pderiv 7 R) = _
        rw [hpt1_eq, hgA1]
        have hsum : ∑ k : Fin 8, eval q (pderiv k (pderiv 7 R)) * PCC (u1 k) = lamUp 5 * (ηc 1 - ηc 2) := by
          rw [Fin.sum_univ_eight]; simp [hup1, u1, hup_4, hup_6]; ring
        rw [hsum]
      -- 2. Expand `A4 = PX * (PC (lamUp 1 * (P1 - t) - lamUp 5 * (e2a * x23)) + PX * gA4)`
      set u4 : Fin 8 → PowerSeries K :=
        ![0, PC P1, PC t, PC s,
          PX ^ (kOrd - 2) * (PC (ηc 1) + PX * r1),
          PX ^ (kOrd - 2) * (PC (ηc 2) + PX * r2),
          PC (e2a * x23) + PX * r3, 0]
      have hpt4_eq : upPtY z y 3 0 = fun m ↦ PC (q m) + PX * u4 m := by
        have hkm2 : PX * PX ^ (kOrd - 2) = PX ^ (kOrd - 1) := by
          rcases hkOrd with h3 | h4
          · simp [h3, pow_succ']
          · simp [h4, pow_succ']
        funext m; fin_cases m <;>
          simp [upPtY, upIdx, upperLow, hzdef, hr1, hr2, hr3, hq, O2MainConditional.loPt, u4, ← mul_assoc, hkm2]
      obtain ⟨gA4, hgA4⟩ := aeval_ps_first (pderiv 7 R) q u4
      have hA4_eq : A4 = PX * (PC (lamUp 1 * (P1 - t) - lamUp 5 * (e2a * x23)) + PX * gA4) := by
        show aeval (upPtY z y 3 0) (pderiv 7 R) = _
        rw [hpt4_eq, hgA4, hup0, map_zero, zero_add]
        have hkm2_cc : PCC (PX ^ (kOrd - 2) : PowerSeries K) = 0 := by
          rcases hkOrd with h3 | h4
          · simp [h3]
          · simp [h4]
        have hsum : ∑ k : Fin 8, eval q (pderiv k (pderiv 7 R)) * PCC (u4 k) =
            lamUp 1 * (P1 - t) - lamUp 5 * (e2a * x23) := by
          rw [Fin.sum_univ_eight]; simp [hup1, u4, hkm2_cc, hup_0, hup_2, hup_3, hup_4, hup_6]; ring
        rw [hsum]
      -- 3. `W1 = PX^(kOrd + 1) * gW1` and `W4 = PX^kOrd * gW4`
      have hW1_ord : ∃ gW1 : PowerSeries K, W1 = PX ^ (kOrd + 1) * gW1 := by
        refine hW_up1_ev (upPtY z y 0 0) (fun m ↦ by
          rw [hpt1_eq, map_add, hq0_cc m, map_mul]
          have : PCC (PX ^ (kOrd - 1) : PowerSeries K) = 0 := by
            rcases hkOrd with h3 | h4
            · simp [h3]
            · simp [h4]
          rw [this, zero_mul, add_zero])
          ⟨-PC P1, by simp [upPtY, upIdx, hzdef]⟩
          ⟨-PC P1, by simp [upPtY, upIdx, hzdef]⟩
          ⟨(PC (ηc 1) + PX * r1) - (PC (ηc 0) + PX * r0), by simp [upPtY, upperLow, hr0, hr1]; ring⟩
          ⟨(PC (ηc 2) + PX * r2) - (PC (ηc 0) + PX * r0), by simp [upPtY, upperLow, hr0, hr2]; ring⟩
      have hW4_ord : ∃ gW4 : PowerSeries K, W4 = PX ^ kOrd * gW4 := by
        have hpow_ge1 : ∃ p1 : PowerSeries K, PX ^ (kOrd - 1) = PX * p1 := by
          rcases hkOrd with h3 | h4
          · exact ⟨PX, by simp [h3, pow_succ]⟩
          · exact ⟨PX ^ 2, by simp [h4, pow_succ']⟩
        obtain ⟨p1, hp1⟩ := hpow_ge1
        refine hW_up4_ev (upPtY z y 3 0)
          ⟨PC P1 - PC s, by simp [upPtY, upIdx, hzdef]; ring⟩
          ⟨PC t - PC s, by simp [upPtY, upIdx, hzdef]; ring⟩
          ⟨p1 * ((PC (ηc 2) + PX * r2) - (PC (ηc 1) + PX * r1)), by simp [upPtY, upperLow, hr1, hr2, hp1]; ring⟩
          ⟨(PC (e2a * x23) + PX * r3) - p1 * (PC (ηc 1) + PX * r1), by simp [upPtY, upperLow, hr1, hr3, hp1]; ring⟩
      obtain ⟨gW1, hgW1⟩ := hW1_ord; obtain ⟨gW4, hgW4⟩ := hW4_ord
      -- 4. Expand `δ1 * γ4 - δ4 * γ1 = PX * (PC (-(γ'^2 * (e0' * D1 + e1' * (P1 - s)))) + PX * gd)`
      set u1_lin : Fin 8 → PowerSeries K :=
        ![PC D1, 0, 0, PC P1,
          PX ^ (kOrd - 2) * (PC (ηc 0) + PX * r0),
          PX ^ (kOrd - 2) * (PC (ηc 1) + PX * r1),
          PX ^ (kOrd - 2) * (PC (ηc 2) + PX * r2), 0]
      have hpt1_lin : upPtY z y 0 0 = fun m ↦ PC (q m) + PX * u1_lin m := by
        have hkm2 : PX * PX ^ (kOrd - 2) = PX ^ (kOrd - 1) := by
          rcases hkOrd with h3 | h4
          · simp [h3, pow_succ']
          · simp [h4, pow_succ']
        funext m; fin_cases m <;>
          simp [upPtY, upIdx, upperLow, hzdef, hr0, hr1, hr2, hq, O2MainConditional.loPt, u1_lin, ← mul_assoc, hkm2]
      have hkm2_cc : PCC (PX ^ (kOrd - 2) : PowerSeries K) = 0 := by
        rcases hkOrd with h3 | h4
        · simp [h3]
        · simp [h4]
      obtain ⟨gγ1, hgγ1⟩ := aeval_ps_first γ q u1_lin
      obtain ⟨gδ1, hgδ1⟩ := aeval_ps_first δ q u1_lin
      obtain ⟨gγ4, hgγ4⟩ := aeval_ps_first γ q u4
      obtain ⟨gδ4, hgδ4⟩ := aeval_ps_first δ q u4
      have hevq : ∀ f : MvPolynomial (Fin 3) K, eval q (rename emb034 f) = eval a' f := fun f ↦ by
        simpa [hq, ha', ExitData.upA] using eval_loPt_rename_emb034 a' 0 f
      have hγ1e : γ1 = PC γ' + PX * (PC (eval a' (pderiv 0 E.eD) * D1 + eval a' (pderiv 1 E.eD) * P1) + PX * gγ1) := by
        show aeval (upPtY z y 0 0) γ = _
        rw [hpt1_lin, hgγ1, hγdef, hevq]
        congr 3; rw [Fin.sum_univ_eight]
        simp [pderiv_rename_emb034, u1_lin, hkm2_cc, hevq]
      have hδ1e : δ1 = PC (eval a' E.eN) + PX * (PC (eval a' (pderiv 0 E.eN) * D1 + eval a' (pderiv 1 E.eN) * P1) + PX * gδ1) := by
        show aeval (upPtY z y 0 0) δ = _
        rw [hpt1_lin, hgδ1, hδdef, hevq]
        congr 3; rw [Fin.sum_univ_eight]
        simp [pderiv_rename_emb034, u1_lin, hkm2_cc, hevq]
      have hγ4e : γ4 = PC γ' + PX * (PC (eval a' (pderiv 1 E.eD) * s) + PX * gγ4) := by
        show aeval (upPtY z y 3 0) γ = _
        rw [hpt4_eq, hgγ4, hγdef, hevq]
        congr 3; rw [Fin.sum_univ_eight]
        simp [pderiv_rename_emb034, u4, hkm2_cc, hevq]
      have hδ4e : δ4 = PC (eval a' E.eN) + PX * (PC (eval a' (pderiv 1 E.eN) * s) + PX * gδ4) := by
        show aeval (upPtY z y 3 0) δ = _
        rw [hpt4_eq, hgδ4, hδdef, hevq]
        congr 3; rw [Fin.sum_univ_eight]
        simp [pderiv_rename_emb034, u4, hkm2_cc, hevq]
      have hdet : ∃ gd : PowerSeries K, δ1 * γ4 - δ4 * γ1 =
          PX * (PC (-(γ' ^ 2 * (e0' * D1 + e1' * (P1 - s)))) + PX * gd) := by
        have hwr0 : eval a' (pderiv 0 E.eN) * γ' - eval a' E.eN * eval a' (pderiv 0 E.eD) = -(γ' ^ 2 * e0') := by
          have hDu' : eval a' E.eD ≠ 0 := hDu
          rw [show e0' = E.exitGrad a' 0 from rfl, ExitData.exitGrad, ExitData.exitAt]
          simp only [γ']; field_simp [hDu']; ring
        have hwr1 : eval a' (pderiv 1 E.eN) * γ' - eval a' E.eN * eval a' (pderiv 1 E.eD) = -(γ' ^ 2 * e1') := by
          have hDu' : eval a' E.eD ≠ 0 := hDu
          rw [show e1' = E.exitGrad a' 1 from rfl, ExitData.exitGrad, ExitData.exitAt]
          simp only [γ']; field_simp [hDu']; ring
        refine ⟨(PC (eval a' (pderiv 0 E.eN) * D1 + eval a' (pderiv 1 E.eN) * P1) + PX * gδ1) *
              (PC (eval a' (pderiv 1 E.eD) * s) + PX * gγ4) -
            (PC (eval a' (pderiv 1 E.eN) * s) + PX * gδ4) *
              (PC (eval a' (pderiv 0 E.eD) * D1 + eval a' (pderiv 1 E.eD) * P1) + PX * gγ1) +
            PC γ' * gδ1 + PC (eval a' E.eN) * gγ4 - PC γ' * gδ4 - PC (eval a' E.eN) * gγ1, ?_⟩
        rw [hγ1e, hδ1e, hγ4e, hδ4e]
        have hlin : (PC ((eval a' (pderiv 0 E.eN) * γ' - eval a' E.eN * eval a' (pderiv 0 E.eD)) * D1 +
            (eval a' (pderiv 1 E.eN) * γ' - eval a' E.eN * eval a' (pderiv 1 E.eD)) * (P1 - s)) : PowerSeries K) =
            PC (-(γ' ^ 2 * (e0' * D1 + e1' * (P1 - s)))) := by
          rw [hwr0, hwr1]; congr 1; ring
        rw [← hlin]; simp only [map_add, map_sub, map_mul]; ring
      obtain ⟨gd, hgd⟩ := hdet
      -- Extract leading coefficient in each of the 3 branches (`k = 3`; `k = 4, c2 ≠ 0`; `k = 4, c2 = 0`)
      have hη1_eq : ηc 1 = -Wlead D1 D2 P1 t / (γa * (lamLo 1 * (D1 - D2) + lamLo 5 * (P1 - t))) := rfl
      have hη2_eq : ηc 2 = η2 := rfl
      refine ⟨fun h3 ↦ ?_, fun h4 hc2 ↦ ?_, fun h4 hc2 ↦ ?_⟩
      · -- `k = 3`: extract `PX^4`
        rw [h3] at hA1_eq hgW1 hgW4
        rw [hgd, hA1_eq, hf0_eq, hA4_eq, hgW1, hgW4] at hkey
        have hkey4 : PX ^ 4 * (
            (PC (-(γ' ^ 2 * (e0' * D1 + e1' * (P1 - s)))) + PX * gd) *
              (PC (fc2 + lamUp 5 * (ηc 1 - ηc 2)) + PX * (PC fc3 + PX * f_rem + gA1)) *
              (PC (lamUp 1 * (P1 - t) - lamUp 5 * (e2a * x23)) + PX * gA4) -
            PX * (γ1 * gW4 * (PC (fc2 + lamUp 5 * (ηc 1 - ηc 2)) + PX * (PC fc3 + PX * f_rem + gA1)) -
              γ4 * gW1 * (PC (lamUp 1 * (P1 - t) - lamUp 5 * (e2a * x23)) + PX * gA4))) = 0 := by
          simp only [map_add] at hkey ⊢; linear_combination hkey
        have hcc := congrArg PCC ((mul_eq_zero.mp hkey4).resolve_left (pow_ne_zero 4 PowerSeries.X_ne_zero))
        simp only [map_sub, map_mul, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
          zero_mul, mul_zero, add_zero, sub_zero, map_zero] at hcc
        have hfac : (-(γ' ^ 2) * (lamUp 1 * (P1 - t) - lamUp 5 * (e2a * x23))) *
            ((e0' * D1 + e1' * (P1 - s)) * (fc2 + lamUp 5 * (ηc 1 - ηc 2))) = 0 := by
          linear_combination hcc
        rw [hη1_eq, hη2_eq] at hfac
        exact (mul_eq_zero.mp hfac).resolve_left
          (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hDu)) hα4_ne)
      · -- `k = 4, fc2 ≠ 0`: extract `PX^4`
        rw [h4] at hA1_eq hgW1 hgW4
        rw [hgd, hA1_eq, hf0_eq, hA4_eq, hgW1, hgW4] at hkey
        have hkey4 : PX ^ 4 * (
            (PC (-(γ' ^ 2 * (e0' * D1 + e1' * (P1 - s)))) + PX * gd) *
              (PC fc2 + PX * (PC fc3 + PX * f_rem + PC (lamUp 5 * (ηc 1 - ηc 2)) + PX * gA1)) *
              (PC (lamUp 1 * (P1 - t) - lamUp 5 * (e2a * x23)) + PX * gA4) -
            PX ^ 2 * (γ1 * gW4 * (PC fc2 + PX * (PC fc3 + PX * f_rem + PC (lamUp 5 * (ηc 1 - ηc 2)) + PX * gA1)) -
              γ4 * gW1 * (PC (lamUp 1 * (P1 - t) - lamUp 5 * (e2a * x23)) + PX * gA4))) = 0 := by
          linear_combination hkey
        have hcc := congrArg PCC ((mul_eq_zero.mp hkey4).resolve_left (pow_ne_zero 4 PowerSeries.X_ne_zero))
        simp only [map_sub, map_mul, map_add, map_pow, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
          zero_mul, mul_zero, add_zero, sub_zero, map_zero, zero_pow (by norm_num : 2 ≠ 0)] at hcc
        have hfac : (-(γ' ^ 2) * (lamUp 1 * (P1 - t) - lamUp 5 * (e2a * x23))) *
            ((e0' * D1 + e1' * (P1 - s)) * fc2) = 0 := by linear_combination hcc
        exact (mul_eq_zero.mp hfac).resolve_left
          (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hDu)) hα4_ne)
      · -- `k = 4, fc2 = 0`: extract `PX^5`
        rw [h4] at hA1_eq hgW1 hgW4
        rw [hgd, hA1_eq, hf0_eq, hc2, map_zero, zero_add, hA4_eq, hgW1, hgW4] at hkey
        have hkey5 : PX ^ 5 * (
            (PC (-(γ' ^ 2 * (e0' * D1 + e1' * (P1 - s)))) + PX * gd) *
              (PC (fc3 + lamUp 5 * (ηc 1 - ηc 2)) + PX * (f_rem + gA1)) *
              (PC (lamUp 1 * (P1 - t) - lamUp 5 * (e2a * x23)) + PX * gA4) -
            PX * (PX * γ1 * gW4 * (PC (fc3 + lamUp 5 * (ηc 1 - ηc 2)) + PX * (f_rem + gA1)) -
              γ4 * gW1 * (PC (lamUp 1 * (P1 - t) - lamUp 5 * (e2a * x23)) + PX * gA4))) = 0 := by
          simp only [map_add] at hkey ⊢; linear_combination hkey
        have hcc := congrArg PCC ((mul_eq_zero.mp hkey5).resolve_left (pow_ne_zero 5 PowerSeries.X_ne_zero))
        simp only [map_sub, map_mul, map_add, map_pow, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
          zero_mul, mul_zero, add_zero, sub_zero, map_zero] at hcc
        have hfac : (-(γ' ^ 2) * (lamUp 1 * (P1 - t) - lamUp 5 * (e2a * x23))) *
            ((e0' * D1 + e1' * (P1 - s)) * (fc3 + lamUp 5 * (ηc 1 - ηc 2))) = 0 := by
          linear_combination hcc
        rw [hη1_eq, hη2_eq] at hfac
        exact (mul_eq_zero.mp hfac).resolve_left
          (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hDu)) hα4_ne)
    -- Pick two distinct good `t₁, t₂` avoiding the 3 forbidden values!
    set badT : Finset K :=
      {t0, s - lamLo 1 * D2 / lamLo 5, P1 - lamUp 5 * (e2a * x23) / lamUp 1}
    obtain ⟨t1, ht1⟩ := exists_avoid badT
    obtain ⟨t2, ht2⟩ := exists_avoid (insert t1 badT)
    have ht12 : t1 ≠ t2 := fun h ↦ ht2 (by simp [h])
    have hgood : ∀ t, t ∉ badT →
        lamLo 1 * (D1 - D2) + lamLo 5 * (P1 - t) ≠ 0 ∧
        lamLo 1 * D2 + lamLo 5 * (t - s) ≠ 0 ∧
        lamUp 1 * (P1 - t) - lamUp 5 * (e2a * x23) ≠ 0 := by
      intro t ht
      simp only [badT, Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      refine ⟨fun h0 ↦ ht.1 ?_, fun h0 ↦ ht.2.1 ?_, fun h0 ↦ ht.2.2 ?_⟩
      · rw [ht0, show r = lamLo 1 / lamLo 5 from rfl]; field_simp [hlo5_ne]; linear_combination -h0
      · field_simp [hlo5_ne]; linear_combination h0
      · field_simp [hup1_ne]; linear_combination -h0
    obtain ⟨g1a, g1b, g1c⟩ := hgood t1 ht1
    obtain ⟨g2a, g2b, g2c⟩ := hgood t2 (fun h ↦ ht2 (Finset.mem_insert_of_mem h))
    -- Helper: from `(L) * (C_const + lamUp 5 * (-Wlead(t) / (γa * L1(t)) - η2)) = 0` at `t1 ≠ t2`, deduce `L = 0`!
    have kill_L : ∀ Cconst : K,
        ((e0' * D1 + e1' * (P1 - s)) *
          (Cconst + lamUp 5 * (-Wlead D1 D2 P1 t1 / (γa * (lamLo 1 * (D1 - D2) + lamLo 5 * (P1 - t1))) - η2)) = 0) →
        ((e0' * D1 + e1' * (P1 - s)) *
          (Cconst + lamUp 5 * (-Wlead D1 D2 P1 t2 / (γa * (lamLo 1 * (D1 - D2) + lamLo 5 * (P1 - t2))) - η2)) = 0) →
        e0' * D1 + e1' * (P1 - s) = 0 := by
      intro Cconst eq1 eq2
      set w0 := Wlead D1 D2 P1 t0
      set ws := Wlead D1 D2 P1 (t0 + 1) - Wlead D1 D2 P1 t0
      set α : K := (e0' * D1 + e1' * (P1 - s)) * (-lamUp 5 * ws - (Cconst - lamUp 5 * η2) * γa * lamLo 5)
      set β : K := (e0' * D1 + e1' * (P1 - s)) *
        (-lamUp 5 * (w0 - t0 * ws) + (Cconst - lamUp 5 * η2) * γa * (lamLo 1 * (D1 - D2) + lamLo 5 * P1))
      have hclear : ∀ (t : K), lamLo 1 * (D1 - D2) + lamLo 5 * (P1 - t) ≠ 0 →
          ((e0' * D1 + e1' * (P1 - s)) *
            (Cconst + lamUp 5 * (-Wlead D1 D2 P1 t / (γa * (lamLo 1 * (D1 - D2) + lamLo 5 * (P1 - t))) - η2)) = 0) →
          α * t + β = 0 := by
        intro t hL1' heq
        have hd : γa * (lamLo 1 * (D1 - D2) + lamLo 5 * (P1 - t)) ≠ 0 := mul_ne_zero hDa hL1'
        have hw := hW_aff t
        have hmul := congrArg (· * (γa * (lamLo 1 * (D1 - D2) + lamLo 5 * (P1 - t)))) heq
        rw [zero_mul] at hmul
        field_simp [hd] at hmul
        rw [hw] at hmul
        simp only [α, β, w0, ws]
        linear_combination hmul
      have ht0_eq := lin_eq_zero_of_two ht12 (hclear t1 g1a eq1) (hclear t2 g2a eq2) t0
      have hL1_t0 : lamLo 1 * (D1 - D2) + lamLo 5 * (P1 - t0) = 0 := by
        rw [ht0, show r = lamLo 1 / lamLo 5 from rfl]; field_simp [hlo5_ne]; ring
      have hfac : (-lamUp 5 * w0) * (e0' * D1 + e1' * (P1 - s)) = 0 := by
        simp only [α, β] at ht0_eq
        linear_combination ht0_eq - (e0' * D1 + e1' * (P1 - s)) * (Cconst - lamUp 5 * η2) * γa * hL1_t0
      exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (neg_ne_zero.mpr hup5_ne) hW_t0)
    rcases hkOrd with h3 | h4
    · exact kill_L fc2 ((h_at_t t1 g1a g1b g1c).1 h3) ((h_at_t t2 g2a g2b g2c).1 h3)
    · by_cases hc2 : fc2 = 0
      · exact kill_L fc3 ((h_at_t t1 g1a g1b g1c).2.2 h4 hc2) ((h_at_t t2 g2a g2b g2c).2.2 h4 hc2)
      · exact (mul_eq_zero.mp ((h_at_t t1 g1a g1b g1c).2.1 h4 hc2)).resolve_right hc2
  -- Pick two distinct `s₁, s₂` avoiding `L2(s) = 0`, killing `e1' = 0` and then `e0' = 0`!
  set badS : Finset K := {P1 + lamLo 1 * D1 / lamLo 5}
  obtain ⟨s1, hs1⟩ := exists_avoid badS
  obtain ⟨s2, hs2⟩ := exists_avoid (insert s1 badS)
  have hs12 : s1 ≠ s2 := fun h ↦ hs2 (by simp [h])
  have hgoodS : ∀ s, s ∉ badS → lamLo 1 * D1 + lamLo 5 * (P1 - s) ≠ 0 := fun s hs h0 ↦ by
    apply hs; rw [Finset.mem_singleton]; field_simp [hlo5_ne]; linear_combination -h0
  have heq1 := hlin_s s1 (hgoodS s1 hs1)
  have heq2 := hlin_s s2 (hgoodS s2 fun h ↦ hs2 (Finset.mem_insert_of_mem h))
  have he1' : e1' = 0 := by
    have : e1' * (s2 - s1) = 0 := by linear_combination heq1 - heq2
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hs12.symm)
  have he0' : e0' = 0 := by
    rw [he1', zero_mul, add_zero] at heq1
    exact (mul_eq_zero.mp heq1).resolve_right hD1
  exact ⟨he0', he1'⟩

/-- Primary branch of `Prop63_3Sing`: class `(34, 34)` gives `LinFactor R {0, 3, 4}`. -/
private theorem prop63_3Sing_34 (R : MvPolynomial (Fin 8) K) (E : ExitData R) (hS : S16Setting R E)
    (hLow : LowLin R E) (h563 : ¬ L563Hyp R E)
    (h631 : ∀ s ∈ ({4, 5, 6} : Finset (Fin 8)), ¬ T631Hyp R E s)
    (hU : E.ZUpEq {3, 4}) (hL : E.ZLoEq {3, 4}) :
    LinFactor R {0, 3, 4} := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hD := hS.eD; have hR := hS.ma; have hα := hS.ord.1
  have hLo1 : ¬ E.ZLo 1 := fun h ↦ by have := (hL 1 (by decide)).mp h; revert this; decide
  have hLo2 : ¬ E.ZLo 2 := fun h ↦ by have := (hL 2 (by decide)).mp h; revert this; decide
  have hLo5 : ¬ E.ZLo 5 := fun h ↦ by have := (hL 5 (by decide)).mp h; revert this; decide
  have hLo6 : ¬ E.ZLo 6 := fun h ↦ by have := (hL 6 (by decide)).mp h; revert this; decide
  have hUp1 : ¬ E.ZUp 1 := fun h ↦ by have := (hU 1 (by decide)).mp h; revert this; decide
  have hUp5 : ¬ E.ZUp 5 := fun h ↦ by have := (hU 5 (by decide)).mp h; revert this; decide
  have hv : ∀ k : Fin 3, k ≠ 2 → E.lam (![1, 2, 3] k) ≠ 0 := fun k hk ↦ by
    fin_cases k
    · exact hLo1
    · exact hLo2
    · exact absurd rfl hk
  have hs : ∀ k : Fin 3, k ≠ 0 → E.lam (![4, 5, 6] k) ≠ 0 := fun k hk ↦ by
    fin_cases k
    · exact absurd rfl hk
    · exact hLo5
    · exact hLo6
  obtain ⟨g, hg, hgen⟩ := genPt hR hα hS.notC E hD hLow 2 0 hv hs
  -- Build `W = γ R - ∂₇R · (γ X₇ + δ)`
  set γ := rename emb034 E.eD with hγdef
  set δ := rename emb034 E.eN with hδdef
  set N := γ * X 7 + δ with hNdef
  set W := γ * R - pderiv 7 R * N with hWdef
  have hγv : ∀ v : Fin 8, v ≠ 0 → v ≠ 3 → v ≠ 4 → v ∉ γ.vars := fun v hv0 hv3 hv4 ↦
    notMem_vars_rename_emb034 hv0 hv3 hv4
  have hδv : ∀ v : Fin 8, v ≠ 0 → v ≠ 3 → v ≠ 4 → v ∉ δ.vars := fun v hv0 hv3 hv4 ↦
    notMem_vars_rename_emb034 hv0 hv3 hv4
  have hA : ∀ v, Aff v R := fun v ↦ aff_of_degreeOf_le (hR v)
  obtain ⟨hRe, hA7⟩ := (hA 7).eq
  have hWe : W = γ * (R - X 7 * pderiv 7 R) - δ * pderiv 7 R := by rw [hWdef, hNdef]; ring
  have hB7 : (7 : Fin 8) ∉ (R - X 7 * pderiv 7 R).vars := by
    rw [show R - X 7 * pderiv 7 R = zs 7 R by linear_combination hRe]; exact notMem_vars_zs_self 7 R
  have hW7 : (7 : Fin 8) ∉ W.vars := by
    rw [hWe]
    exact notMem_vars_sub (notMem_vars_mul' (hγv 7 (by decide) (by decide) (by decide)) hB7)
      (notMem_vars_mul' (hδv 7 (by decide) (by decide) (by decide)) hA7)
  have hWaff : ∀ v : Fin 8, v ≠ 0 → v ≠ 3 → v ≠ 4 → v ≠ 7 → Aff v W := fun v hv0 hv3 hv4 hv7 ↦ by
    rw [hWe]
    exact aff_sub (aff_mul_free (hγv v hv0 hv3 hv4) (by
        rw [show R - X 7 * pderiv 7 R = zs 7 R by linear_combination hRe]; exact aff_zs hv7.symm (hA v)))
      (aff_mul_free (hδv v hv0 hv3 hv4) (aff_pderiv 7 (hA v)))
  have hg' : g * E.eD ≠ 0 := mul_ne_zero hg hD
  have hjet : ∀ a, eval a (g * E.eD) ≠ 0 →
      eval (O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a)) W = 0 ∧
      (∀ k, eval (O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a)) (pderiv k W) = 0) ∧
      (∀ k l, eval (O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a)) (pderiv l (pderiv k W)) = 0) := by
    intro a ha; rw [map_mul] at ha
    have hga := left_ne_zero_of_mul ha; have hDa := right_ne_zero_of_mul ha
    obtain ⟨-, -, -, -, hLa, -⟩ := hgen a hga
    have hlow : lowJet R E a = lamLin (E.lamAt a) *
        (X 7 - C (E.exitGrad a 0) * X 0 - C (E.exitGrad a 1) * X 3 - C (E.exitGrad a 2) * X 4) := by
      rw [hLa, linRule, linL56]; congr 1; simp [cvec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    exact eval_jet_of_shift_mem (shift_W034_mem hR hα E a hDa hlow)
  obtain ⟨c1, c2, d1, d2, c0, hfree, hWw⟩ := wform_034
    (hWaff 1 (by decide) (by decide) (by decide) (by decide))
    (hWaff 2 (by decide) (by decide) (by decide) (by decide))
    (hWaff 5 (by decide) (by decide) (by decide) (by decide))
    (hWaff 6 (by decide) (by decide) (by decide) (by decide))
    hW7
    (diag034_eq_zero_of_generic hg' E hW7 fun a ha ↦ (hjet a ha).1)
    (fun k ↦ diag034_eq_zero_of_generic hg' E (notMem_vars_pderiv k hW7) fun a ha ↦ (hjet a ha).2.1 k)
    (fun k l ↦ diag034_eq_zero_of_generic hg' E (notMem_vars_pderiv l (notMem_vars_pderiv k hW7)) fun a ha ↦ (hjet a ha).2.2 k l)
  by_cases hAll0 : c1 = 0 ∧ c2 = 0 ∧ d1 = 0 ∧ d2 = 0 ∧ c0 = 0
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hAll0
    simp only [mul_zero, add_zero] at hWw
    exact linFactor034_of_W_zero hD hWw
  exfalso
  -- Map `K[X₀, X₃, X₄] → K[a₀, a₁, a₂]` via `diag3`
  set diag3 : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 3) K :=
    aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K) with hdiag3
  have hdiag_inj : ∀ f : MvPolynomial (Fin 8) K,
      (1 : Fin 8) ∉ f.vars → (2 : Fin 8) ∉ f.vars → (5 : Fin 8) ∉ f.vars →
      (6 : Fin 8) ∉ f.vars → (7 : Fin 8) ∉ f.vars → diag3 f = 0 → f = 0 := by
    intro f hf1 hf2 hf5 hf6 hf7 h0
    have hback : aeval (![X 0, X 3, X 4] : Fin 3 → MvPolynomial (Fin 8) K) (diag3 f) = f := by
      rw [hdiag3, ← AlgHom.comp_apply, comp_aeval]
      have := hom_congr_vars
        (f₁ := (aeval (fun v : Fin 8 ↦ aeval (![X 0, X 3, X 4] : Fin 3 → MvPolynomial (Fin 8) K)
          ((![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K) v))).toRingHom)
        (f₂ := RingHom.id _) (p₁ := f) (p₂ := f) (RingHom.ext fun r ↦ by simp)
        (fun i hi _ ↦ by
          fin_cases i
          · simp
          · exact absurd hi hf1
          · exact absurd hi hf2
          · simp
          · simp
          · exact absurd hi hf5
          · exact absurd hi hf6
          · exact absurd hi hf7) rfl
      simpa using this
    rw [← hback, h0, map_zero]
  have hev_diag3 : ∀ (f : MvPolynomial (Fin 8) K) (a : Fin 3 → K),
      eval a (diag3 f) = eval (O2MainConditional.loPt (a 0) (a 1) (a 2) 0) f := fun f a ↦ by
    rw [hdiag3, O2ConjSInfra.eval_aeval_subst]
    refine congrArg (fun v ↦ eval v f) (funext fun i ↦ ?_)
    fin_cases i <;> simp [O2MainConditional.loPt]
  -- Pick a nonzero coefficient polynomial `gW ≠ 0`
  have hex_gW : ∃ gW : MvPolynomial (Fin 3) K, gW ≠ 0 ∧ ∀ a, eval a gW ≠ 0 →
      (eval (O2MainConditional.loPt (a 0) (a 1) (a 2) 0) c1 ≠ 0 ∨
       eval (O2MainConditional.loPt (a 0) (a 1) (a 2) 0) c2 ≠ 0 ∨
       eval (O2MainConditional.loPt (a 0) (a 1) (a 2) 0) d1 ≠ 0 ∨
       eval (O2MainConditional.loPt (a 0) (a 1) (a 2) 0) d2 ≠ 0) ∨
      (c1 = 0 ∧ c2 = 0 ∧ d1 = 0 ∧ d2 = 0 ∧
       eval (O2MainConditional.loPt (a 0) (a 1) (a 2) 0) c0 ≠ 0) := by
    have hfr := fun f hf ↦ hfree f hf
    by_cases h1' : c1 ≠ 0
    · obtain ⟨a1, a2, a5, a6, a7⟩ := hfr c1 (by simp)
      exact ⟨diag3 c1, fun h0 ↦ h1' (hdiag_inj c1 a1 a2 a5 a6 a7 h0),
        fun a ha ↦ Or.inl (Or.inl (by rwa [← hev_diag3]))⟩
    push Not at h1'
    by_cases h2' : c2 ≠ 0
    · obtain ⟨a1, a2, a5, a6, a7⟩ := hfr c2 (by simp)
      exact ⟨diag3 c2, fun h0 ↦ h2' (hdiag_inj c2 a1 a2 a5 a6 a7 h0),
        fun a ha ↦ Or.inl (Or.inr (Or.inl (by rwa [← hev_diag3])))⟩
    push Not at h2'
    by_cases h3' : d1 ≠ 0
    · obtain ⟨a1, a2, a5, a6, a7⟩ := hfr d1 (by simp)
      exact ⟨diag3 d1, fun h0 ↦ h3' (hdiag_inj d1 a1 a2 a5 a6 a7 h0),
        fun a ha ↦ Or.inl (Or.inr (Or.inr (Or.inl (by rwa [← hev_diag3]))))⟩
    push Not at h3'
    by_cases h4' : d2 ≠ 0
    · obtain ⟨a1, a2, a5, a6, a7⟩ := hfr d2 (by simp)
      exact ⟨diag3 d2, fun h0 ↦ h4' (hdiag_inj d2 a1 a2 a5 a6 a7 h0),
        fun a ha ↦ Or.inl (Or.inr (Or.inr (Or.inr (by rwa [← hev_diag3]))))⟩
    push Not at h4'
    have h0' : c0 ≠ 0 := fun hc0 ↦ hAll0 ⟨h1', h2', h3', h4', hc0⟩
    obtain ⟨a1, a2, a5, a6, a7⟩ := hfr c0 (by simp)
    exact ⟨diag3 c0, fun h0 ↦ h0' (hdiag_inj c0 a1 a2 a5 a6 a7 h0),
      fun a ha ↦ Or.inr ⟨h1', h2', h3', h4', by rwa [← hev_diag3]⟩⟩
  obtain ⟨gW, hgW, hgenW⟩ := hex_gW
  -- Show `Generic3 (fun a ↦ E.exitGrad ![a 1, a 2, E.exitAt a] 0 = 0 ∧ E.exitGrad ![a 1, a 2, E.exitAt a] 1 = 0)`
  have hUpProd : aeval E.upPt (E.eD * E.lam 1 * E.lam 5) ≠ 0 := by
    rw [map_mul, map_mul]
    exact mul_ne_zero (mul_ne_zero (aeval_upPt_eD_ne_zero E hD) hUp1) hUp5
  obtain ⟨gU, hgU, hgenU⟩ := exists_generic_exit E hD (E.eD * E.lam 1 * E.lam 5) hUpProd
  have hup01 : Generic3 (fun a : Fin 3 → K ↦
      E.exitGrad ![a 1, a 2, E.exitAt a] 0 = 0 ∧ E.exitGrad ![a 1, a 2, E.exitAt a] 1 = 0) := by
    refine ⟨gU * E.eD * E.lam 1 * E.lam 5 * gW,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hgU hD) hLo1) hLo5) hgW, fun a ha ↦ ?_⟩
    simp only [map_mul, ne_eq, mul_eq_zero, not_or] at ha
    obtain ⟨⟨⟨⟨hgu, hDa⟩, hl1a⟩, hl5a⟩, hgWa⟩ := ha
    obtain ⟨_, hUpEv⟩ := hgenU a hgu
    simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hUpEv
    obtain ⟨⟨hDu, hlUp1⟩, hlUp5⟩ := hUpEv
    exact prop633_e01_up_eq_zero hR hS.ga hα hU hL hfree hWw a hDa hDu hl1a hl5a hlUp1 hlUp5 (hgenW a hgWa)
  -- Lemma 56.5 gives `∂₀ eN = ∂₀ eD = ∂₁ eN = ∂₁ eD = 0`, contradicting `¬ L563Hyp` and `¬ T631Hyp 4`!
  obtain ⟨n0, d0, n1, d1'⟩ := lemma56_5 R E hD hup01
  have w0 : E.epsP 0 = 0 := by simp [ExitData.epsP, n0, d0]
  have w1 : E.epsP 1 = 0 := by simp [ExitData.epsP, n1, d1']
  by_cases w2 : E.epsP 2 = 0
  · apply h563
    refine ⟨g, hg, fun a ha ↦ ?_⟩
    obtain ⟨hDa, -, -, -, hLa, -⟩ := hgen a ha
    have e1 : E.exitGrad a 1 = 0 := by rw [exitGrad_eq_epsP633 E a hDa, w1, map_zero, zero_div]
    have e2 : E.exitGrad a 2 = 0 := by rw [exitGrad_eq_epsP633 E a hDa, w2, map_zero, zero_div]
    exact ⟨e1, e2, by rw [hLa]; exact linRule_eq_bRule_zero _ _ 2 0 e1 e2⟩
  · apply h631 4 (by decide)
    refine ⟨n0, d0, n1, d1', fun h ↦ w2 (by simp only [ExitData.epsP]; linear_combination -h),
      g, hg, fun a ha ↦ ?_⟩
    obtain ⟨hDa, -, -, -, hLa, -⟩ := hgen a ha
    have e0 : E.exitGrad a 0 = 0 := by rw [exitGrad_eq_epsP633 E a hDa, w0, map_zero, zero_div]
    have e1 : E.exitGrad a 1 = 0 := by rw [exitGrad_eq_epsP633 E a hDa, w1, map_zero, zero_div]
    rw [hLa, e0, e1]; exact linRule_eq_slot _ 2 0 _

/-- **O2F-81, Proposition 63.3 (`Prop63_3Sing`)** (characteristic zero). -/
theorem prop63_3Sing : Prop63_3Sing (K := K) := by
  intro R E hS hLow h563 h631
  refine ⟨fun ⟨hU, hL⟩ ↦ prop63_3Sing_34 R E hS hLow h563 h631 hU hL, fun ⟨hU, hL⟩ ↦ ?_⟩
  -- Mirror `(16, 16)` via `σ₂ = Symmetry.gen 2`
  have hU' : E.sigma.ZUpEq {3, 4} := by
    intro v hv; rw [ExitData.sigma_ZUp]
    have hv' : σ₂ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hU (σ₂ v) hv']; revert hv; fin_cases v <;> decide
  have hL' : E.sigma.ZLoEq {3, 4} := by
    intro v hv; rw [ExitData.sigma_ZLo]
    have hv' : σ₂ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hL (σ₂ v) hv']; revert hv; fin_cases v <;> decide
  have h563' : ¬ L563Hyp (rename σ₂ R) E.sigma := fun h ↦ h563 (L563Hyp.of_sigma hS h)
  have h631' : ∀ s ∈ ({4, 5, 6} : Finset (Fin 8)), ¬ T631Hyp (rename σ₂ R) E.sigma s := fun s hs h ↦ by
    have hs' : σ₂ s ∈ ({4, 5, 6} : Finset (Fin 8)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> decide
    exact h631 (σ₂ s) hs' (T631Hyp.of_sigma hS h)
  have hfac := prop63_3Sing_34 (rename σ₂ R) E.sigma hS.sigma (LowLin.sigma hS hLow) h563' h631' hU' hL'
  have him : ({0, 3, 4} : Finset (Fin 8)).image σ₂ = {0, 1, 6} := by decide
  rw [← him]
  exact linFactor_of_sigma hfac

end Main633

end

end IntegrableSystems.CubeType.O2ConjS1
