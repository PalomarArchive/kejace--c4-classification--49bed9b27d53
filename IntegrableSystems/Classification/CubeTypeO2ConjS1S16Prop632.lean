module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16LE
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16Sigma
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17Prop643

/-!
# S1.6, Proposition 63.2 (`Prop63_2Sing`, lane L58/L59)

Jet tower `docs/conjectures/o2-jet-tower.md` §63, Proposition 63.2.

Proves **`prop63_2Sing`** (`Prop63_2Sing`):
* Classes `(1, 1236)` and `(16, 1236)` off `L563Hyp` and `T631Hyp s`:
  1. `2 ∈ Z_up \ Z_lo` gives `∂₀ eN = ∂₀ eD = 0` (`pderiv0_eq_zero_of_zup_zLo`).
  2. `ε₂ ≡ 0` (`∂₂ eN = ∂₂ eD = 0`): in `(1, 1236)` directly from `c₆ λ₆ = 0`; in `(16, 1236)`
     from `sing_v1` (`-l'₀ - l'₁ = l'₂ ε₂` with `l'₀ = l'₁ = 0`, `l'₂ ≠ 0`), otherwise faces 2 and 3
     are regular and `L23` + Lemma 56.5 give `e = φ(a₂)` (`L563Hyp` or `T631Hyp 6`).
  3. Thus `e = ψ(a₁)` with `∂₁e ≢ 0` (since `¬ L563Hyp`) and `R_a = λ_a · (X₇ − ψ′(a₁) X₁)`.
  4. Put `γ = rename emb1 E.eD`, `δ = rename emb1 E.eN`, `W = γ R − ∂₇R · (γ X₇ + δ)`.
     Taylor-splitting in `(X₂, X₃)` around `X₁` gives `W = (X₂ − X₁)(X₃ − X₁) · w` (`2, 3, 7 ∉ w.vars`,
     `tauB 4 5 6 w = 0`).
  5. If `w = 0`, then `LinFactor R {1}`. If `w ≠ 0`, a 1-parameter power-series family
     `x₁ = a₁ + ε, x₂ = a₁, x₃ = a₁, x₄ = a₁ + ε t` gives `y₂₃₄ = e` identically, kills `w₆(a′) = 0`
     from `(up-1, up-2)` (`diff1` in `t`, where slot 1 is identically `x₁₂` on both cubes!), and then
     kills `ψ′(a₂) = 0` from `(up-1, up-3)` (`diff2` in `t`), contradicting `∂₁e ≢ 0`.
* Mirror classes `(3, 1234)` and `(34, 1234)` follow immediately via `σ₂ = Symmetry.gen 2`.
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

/-! ## Embedding `a₁ ↦ X₁` and W-form `(X₂ − X₁)(X₃ − X₁) · w` -/

section WForm632

private def emb1 : Fin 3 → Fin 8 := ![0, 1, 4]

private theorem emb1_inj : Function.Injective emb1 := by decide

private theorem loPt_comp_emb1 (a : Fin 3 → K) (y : K) :
    O2MainConditional.loPt (a 0) (a 1) (a 2) y ∘ emb1 = a := by
  funext i; fin_cases i <;> rfl

private theorem eval_loPt_rename_emb1 (a : Fin 3 → K) (y : K) (q : MvPolynomial (Fin 3) K) :
    eval (O2MainConditional.loPt (a 0) (a 1) (a 2) y) (rename emb1 q) = eval a q := by
  rw [eval_rename, loPt_comp_emb1]

private theorem notMem_vars_rename_emb1 {q : MvPolynomial (Fin 3) K}
    (h0 : (0 : Fin 3) ∉ q.vars) (h2 : (2 : Fin 3) ∉ q.vars)
    {v : Fin 8} (hv : v ≠ 1) : v ∉ (rename emb1 q).vars := by
  intro h
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ h)
  fin_cases i
  · exact h0 hi
  · exact hv rfl
  · exact h2 hi

private theorem pderiv_rename_emb1 {q : MvPolynomial (Fin 3) K}
    (h0 : pderiv 0 q = 0) (h2 : pderiv 2 q = 0) (u : Fin 8) :
    pderiv u (rename emb1 q) = if u = 1 then rename emb1 (pderiv 1 q) else 0 := by
  rw [pderiv_rename_sum, Fin.sum_univ_three]
  fin_cases u <;> simp [emb1, h0, h2]

private theorem isRelPrime_rename_emb1 {p q : MvPolynomial (Fin 3) K} (hp : p ≠ 0)
    (hc : IsRelPrime p q) (h0 : (0 : Fin 3) ∉ p.vars) (h2 : (2 : Fin 3) ∉ p.vars) :
    IsRelPrime (rename emb1 p) (rename emb1 q) := by
  intro d hdp hdq
  have hp' : rename emb1 p ≠ 0 := fun h0' ↦ hp (rename_injective _ emb1_inj (by rw [h0', map_zero]))
  have hv : ∀ v ∈ d.vars, v = 1 := by
    intro v hv; by_contra hv1
    obtain ⟨r, hr⟩ := hdp
    have hd0 : d ≠ 0 := by rintro rfl; exact hp' (by rw [hr, zero_mul])
    have hr0 : r ≠ 0 := by rintro rfl; exact hp' (by rw [hr, mul_zero])
    have e := degreeOf_mul_eq (n := v) hd0 hr0
    rw [← hr, degreeOf_eq_zero_of_notMem (notMem_vars_rename_emb1 h0 h2 hv1)] at e
    exact mem_vars_iff_degreeOf_ne_zero.mp hv (by omega)
  set ρ : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 3) K :=
    aeval fun v ↦ if v = 0 then X 0 else if v = 1 then X 1 else if v = 4 then X 2 else 0 with hρ
  have hρr : ∀ f : MvPolynomial (Fin 3) K, ρ (rename emb1 f) = f := by
    intro f; rw [hρ, aeval_rename]
    have e : ((fun v : Fin 8 ↦ if v = 0 then (X 0 : MvPolynomial (Fin 3) K)
        else if v = 1 then X 1 else if v = 4 then X 2 else 0) ∘ emb1) = X := by
      funext i; fin_cases i <;> simp [emb1]
    rw [e, aeval_X_left_apply]
  have hu : IsUnit (ρ d) :=
    hc (by simpa [hρr] using map_dvd ρ hdp) (by simpa [hρr] using map_dvd ρ hdq)
  have hd : rename emb1 (ρ d) = d := by
    have := hom_congr_vars
      (f₁ := ((rename emb1).comp ρ : MvPolynomial (Fin 8) K →ₐ[K] _).toRingHom)
      (f₂ := RingHom.id _) (p₁ := d) (p₂ := d) (RingHom.ext fun r ↦ by simp)
      (fun i hi _ ↦ by obtain rfl := hv i hi; simp [hρ, emb1]) rfl
    simpa using this
  rw [← hd]; exact hu.map _

private theorem linFactor1_of_W_zero [CharZero K] {R : MvPolynomial (Fin 8) K} {E : ExitData R}
    (hD : E.eD ≠ 0) (n0 : pderiv 0 E.eN = 0) (d0 : pderiv 0 E.eD = 0)
    (n2 : pderiv 2 E.eN = 0) (d2 : pderiv 2 E.eD = 0)
    (hW0 : rename emb1 E.eD * R - pderiv 7 R * (rename emb1 E.eD * X 7 + rename emb1 E.eN) = 0) :
    LinFactor R {1} := by
  set γ := rename emb1 E.eD with hγ
  set δ := rename emb1 E.eN with hδ
  have hγv : ∀ v : Fin 8, v ∉ ({1} : Finset (Fin 8)) → v ∉ γ.vars := fun v hv ↦
    notMem_vars_rename_emb1 (notMem_vars_of_pderiv_eq_zero d0) (notMem_vars_of_pderiv_eq_zero d2)
      (by simpa using hv)
  have hδv : ∀ v : Fin 8, v ∉ ({1} : Finset (Fin 8)) → v ∉ δ.vars := fun v hv ↦
    notMem_vars_rename_emb1 (notMem_vars_of_pderiv_eq_zero n0) (notMem_vars_of_pderiv_eq_zero n2)
      (by simpa using hv)
  have hγ0 : γ ≠ 0 := fun h ↦ hD (rename_injective _ emb1_inj (by rw [← hγ, h, map_zero]))
  have hcop : IsRelPrime γ δ :=
    isRelPrime_rename_emb1 hD E.cop.symm (notMem_vars_of_pderiv_eq_zero d0) (notMem_vars_of_pderiv_eq_zero d2)
  have hcopN : IsRelPrime (γ * X 7 + δ) γ := by
    intro d hd1 hd2; refine hcop.symm ?_ hd2
    have h1 : d ∣ (γ * X 7 + δ) - γ * X 7 := dvd_sub hd1 (dvd_mul_of_dvd_left hd2 _)
    simpa using h1
  have hdvd : (γ * X 7 + δ) ∣ γ * R := ⟨pderiv 7 R, by linear_combination hW0⟩
  exact ⟨γ, δ, fun v hv ↦ ⟨hγv v hv, hδv v hv⟩, hγ0, hcopN.dvd_of_dvd_mul_left hdvd⟩

private theorem shift_W1_mem [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hα : TypeAlpha R) (E : ExitData R) (d0 : pderiv 0 E.eD = 0) (n0 : pderiv 0 E.eN = 0)
    (d2 : pderiv 2 E.eD = 0) (n2 : pderiv 2 E.eN = 0)
    (a : Fin 3 → K) (ha : eval a E.eD ≠ 0)
    (hH : lowJet R E a = lamLin (E.lamAt a) * (X 7 - C (E.exitGrad a 1) * X 1)) :
    shiftAlg (O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a))
      (rename emb1 E.eD * R - pderiv 7 R * (rename emb1 E.eD * X 7 + rename emb1 E.eN)) ∈
      M8 ^ 3 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set p := O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a) with hp
  set γ := rename emb1 E.eD with hγ
  set δ := rename emb1 E.eN with hδ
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
    rw [pow_one]; refine mem_vars_of_eval_zero ?_
    rw [map_sub, eval_zero_shiftAlg, eval_C, hγ, eval_loPt_rename_emb1, sub_self]
  set L : MvPolynomial (Fin 8) K := ∑ u, C (eval p (pderiv u N)) * X u with hL
  have hNp : eval p N = 0 := by
    rw [hN, map_add, map_mul, hγ, hδ, eval_loPt_rename_emb1, eval_loPt_rename_emb1, eval_X]
    have : p 7 = E.exitAt a := rfl
    rw [this, ExitData.exitAt]; field_simp; ring
  have hN2' : shiftAlg p N - L ∈ M8 ^ 2 := by
    refine mem_vars_sq_of ?_ fun u ↦ ?_
    · rw [map_sub, eval_zero_shiftAlg, hNp, hL]; simp
    · rw [map_sub, pderiv_shiftAlg, hL, pderiv_linSum, map_sub, eval_zero_shiftAlg, eval_C, sub_self]
  have hL1 : L ∈ M8 ^ 1 := by
    rw [pow_one]; exact Ideal.sum_mem _ fun u _ ↦ Ideal.mul_mem_left _ _ (X_mem_vars u)
  have k1 : eval a (pderiv 1 E.eD) * E.exitAt a + eval a (pderiv 1 E.eN) =
      -(eval a E.eD * E.exitGrad a 1) := by
    rw [ExitData.exitGrad]; field_simp; ring
  have hLe : L = C (eval a E.eD) * (X 7 - C (E.exitGrad a 1) * X 1) := by
    have dγ := pderiv_rename_emb1 d0 d2
    have dδ := pderiv_rename_emb1 n0 n2
    have hc : ∀ u, eval p (pderiv u N) =
        if u = 1 then -(eval a E.eD * E.exitGrad a 1)
        else if u = 7 then eval a E.eD else 0 := by
      intro u
      rw [hN, map_add, pderiv_mul, hγ, hδ, dγ, dδ, pderiv_X]
      match u with
      | 1 => rw [hp]; simp [eval_loPt_rename_emb1, show O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a) 7 = E.exitAt a from rfl]; linear_combination k1
      | 0 | 2 | 3 | 4 | 5 | 6 | 7 => rw [hp]; simp [eval_loPt_rename_emb1]
    rw [hL, Fin.sum_univ_eight]
    simp only [hc, show (0 : Fin 8) ≠ 1 by decide, show (0 : Fin 8) ≠ 7 by decide,
      show (1 : Fin 8) = 1 from rfl, show (2 : Fin 8) ≠ 1 by decide, show (2 : Fin 8) ≠ 7 by decide,
      show (3 : Fin 8) ≠ 1 by decide, show (3 : Fin 8) ≠ 7 by decide,
      show (4 : Fin 8) ≠ 1 by decide, show (4 : Fin 8) ≠ 7 by decide,
      show (5 : Fin 8) ≠ 1 by decide, show (5 : Fin 8) ≠ 7 by decide,
      show (6 : Fin 8) ≠ 1 by decide, show (6 : Fin 8) ≠ 7 by decide,
      show (7 : Fin 8) ≠ 1 by decide, show (7 : Fin 8) = 7 from rfl,
      ite_true, ite_false, map_zero, zero_mul, add_zero, zero_add, map_neg, map_mul]
    ring
  have hB7 : pderiv 7 Q2 = lamLin (E.lamAt a) := by
    have hB : Q2 = lamLin (E.lamAt a) * (X 7 - C (E.exitGrad a 1) * X 1) := by
      rw [hQ2def, ← hQ]; exact hH
    rw [hB, pderiv_mul]; simp [lamLin, pderiv_X, Pi.single_apply]
  have key : C (eval a E.eD) * Q2 - pderiv 7 Q2 * L = 0 := by
    have hB : Q2 = lamLin (E.lamAt a) * (X 7 - C (E.exitGrad a 1) * X 1) := by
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

private def sb1 (i c : Fin 8) (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  zs i P + X c * pderiv i P

private theorem aff_add1 {k : Fin 8} {P Q : MvPolynomial (Fin 8) K} (hP : Aff k P) (hQ : Aff k Q) :
    Aff k (P + Q) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hP; obtain ⟨c, d, hc, hd, rfl⟩ := hQ
  exact ⟨a + c, b + d, notMem_vars_add ha hc, notMem_vars_add hb hd, by ring⟩

private theorem sb1_eq {i c : Fin 8} {P : MvPolynomial (Fin 8) K} (h : Aff i P) :
    P = (X i - X c) * pderiv i P + sb1 i c P := by rw [sb1]; linear_combination h.eq.1

private theorem sb1_self {i c : Fin 8} (hic : i ≠ c) {P : MvPolynomial (Fin 8) K} (h : Aff i P) :
    i ∉ (sb1 i c P).vars :=
  notMem_vars_add (notMem_vars_zs_self i P) (notMem_vars_X_mul hic h.eq.2)

private theorem sb1_free {i c k : Fin 8} (hkc : k ≠ c) {P : MvPolynomial (Fin 8) K}
    (h : k ∉ P.vars) : k ∉ (sb1 i c P).vars :=
  notMem_vars_add (notMem_vars_zs h) (notMem_vars_X_mul hkc (notMem_vars_pderiv i h))

private theorem sb1_aff {i c k : Fin 8} (hik : i ≠ k) (hck : c ≠ k) {P : MvPolynomial (Fin 8) K}
    (h : Aff k P) : Aff k (sb1 i c P) :=
  aff_add1 (aff_zs hik h) (aff_X_mul hck (aff_pderiv i h))

/-- **W-form around `X₁`**: `W = (X₂ − X₁)(X₃ − X₁) · w` with `2, 3, 7 ∉ w.vars`,
`w` multiaffine in `4, 5, 6`, and `tauB 4 5 6 w = 0`. -/
private theorem wform_01 {W : MvPolynomial (Fin 8) K}
    (h2 : Aff 2 W) (h3 : Aff 3 W) (h4 : Aff 4 W) (h5 : Aff 5 W) (h6 : Aff 6 W)
    (h7 : (7 : Fin 8) ∉ W.vars)
    (H0 : tauB 2 3 1 (tauB 4 5 6 W) = 0)
    (H1 : ∀ k, tauB 2 3 1 (tauB 4 5 6 (pderiv k W)) = 0)
    (H2 : ∀ k l, tauB 2 3 1 (tauB 4 5 6 (pderiv l (pderiv k W))) = 0) :
    ∃ w : MvPolynomial (Fin 8) K,
      (2 : Fin 8) ∉ w.vars ∧ (3 : Fin 8) ∉ w.vars ∧ (7 : Fin 8) ∉ w.vars ∧
      Aff 4 w ∧ Aff 5 w ∧ Aff 6 w ∧ tauB 4 5 6 w = 0 ∧
      W = (X 2 - X 1) * (X 3 - X 1) * w := by
  have coll : ∀ F u v d : MvPolynomial (Fin 8) K,
      (2 : Fin 8) ∉ d.vars → (3 : Fin 8) ∉ d.vars →
      F = (X 2 - X 1) * u + (X 3 - X 1) * v + d →
      tauB 2 3 1 (tauB 4 5 6 F) = tauB 4 5 6 d := by
    intro F u v d hd2 hd3 hF
    have e : ∀ k : Fin 8, k ≠ 4 → k ≠ 5 → tauB 4 5 6 (X k : MvPolynomial (Fin 8) K) = X k :=
      fun k h4' h5' ↦ tauB_eq_self (by rw [vars_X]; simpa using Ne.symm h4')
        (by rw [vars_X]; simpa using Ne.symm h5')
    have h23 : ∀ (k : Fin 8), k ≠ 4 → k ≠ 5 → k ≠ 6 → k ∉ d.vars → k ∉ (tauB 4 5 6 d).vars := by
      intro k hk4 hk5 hk6 hkd
      refine notMem_vars_aeval fun i hi hmem ↦ ?_
      have hne : i ≠ k := fun h ↦ hkd (h ▸ hi)
      fin_cases i <;> simp [Function.update, vars_X] at hmem
      all_goals first | exact hk6 hmem | exact hk6 hmem.symm | exact hne hmem | exact hne hmem.symm
    have t1 : tauB 2 3 1 (X 1 : MvPolynomial (Fin 8) K) = X 1 := by simp [tauB, Function.update]
    have t2 : tauB 2 3 1 (X 2 : MvPolynomial (Fin 8) K) = X 1 := by simp [tauB, Function.update]
    have t3 : tauB 2 3 1 (X 3 : MvPolynomial (Fin 8) K) = X 1 := by simp [tauB, Function.update]
    rw [hF]
    simp only [map_add, map_mul, map_sub, e 1 (by decide) (by decide), e 2 (by decide) (by decide),
      e 3 (by decide) (by decide), t1, t2, t3, sub_self, zero_mul, zero_add]
    exact tauB_eq_self (h23 2 (by decide) (by decide) (by decide) hd2)
      (h23 3 (by decide) (by decide) (by decide) hd3)
  have block2 : ∀ F u v d : MvPolynomial (Fin 8) K,
      (2 : Fin 8) ∉ d.vars → (3 : Fin 8) ∉ d.vars →
      F = (X 2 - X 1) * u + (X 3 - X 1) * v + d →
      Aff 4 d → Aff 5 d → Aff 6 d →
      tauB 2 3 1 (tauB 4 5 6 F) = 0 →
      tauB 2 3 1 (tauB 4 5 6 (pderiv 4 F)) = 0 →
      tauB 2 3 1 (tauB 4 5 6 (pderiv 5 F)) = 0 → d = 0 := by
    intro F u v d hd2 hd3 hF a4 a5 a6 h0 h4' h5'
    have hk : ∀ k : Fin 8, k ≠ 2 → k ≠ 3 → k ≠ 1 →
        pderiv k F = (X 2 - X 1) * pderiv k u + (X 3 - X 1) * pderiv k v + pderiv k d := by
      intro k hk2 hk3 hk1; rw [hF]
      simp only [map_add, map_sub, pderiv_mul, pderiv_X_of_ne hk2.symm, pderiv_X_of_ne hk3.symm,
        pderiv_X_of_ne hk1.symm, sub_self, zero_mul, zero_add]
    rw [coll _ _ _ _ hd2 hd3 hF] at h0
    rw [coll _ _ _ _ (notMem_vars_pderiv 4 hd2) (notMem_vars_pderiv 4 hd3)
      (hk 4 (by decide) (by decide) (by decide))] at h4'
    rw [coll _ _ _ _ (notMem_vars_pderiv 5 hd2) (notMem_vars_pderiv 5 hd3)
      (hk 5 (by decide) (by decide) (by decide))] at h5'
    exact block_zero (i := 4) (j := 5) (c := 6) (by decide) (by decide) (by decide) a4 a5 a6 h0 h4' h5'
  set P := pderiv 2 W with hP
  set Q := sb1 2 1 W with hQ
  have eW : W = (X 2 - X 1) * P + Q := sb1_eq h2
  have hP2 : (2 : Fin 8) ∉ P.vars := h2.eq.2
  have hQ2 : (2 : Fin 8) ∉ Q.vars := sb1_self (by decide) h2
  have hP3 : Aff 3 P := aff_pderiv 2 h3
  have hQ3 : Aff 3 Q := sb1_aff (by decide) (by decide) h3
  set P1 := pderiv 3 P with hP1d
  set P0 := sb1 3 1 P with hP0d
  set Q1 := pderiv 3 Q with hQ1d
  set Q0 := sb1 3 1 Q with hQ0d
  have eP : P = (X 3 - X 1) * P1 + P0 := sb1_eq hP3
  have eQ : Q = (X 3 - X 1) * Q1 + Q0 := sb1_eq hQ3
  have fP12 : (2 : Fin 8) ∉ P1.vars := notMem_vars_pderiv 3 hP2
  have fP13 : (3 : Fin 8) ∉ P1.vars := hP3.eq.2
  have fP02 : (2 : Fin 8) ∉ P0.vars := sb1_free (by decide) hP2
  have fP03 : (3 : Fin 8) ∉ P0.vars := sb1_self (by decide) hP3
  have fQ12 : (2 : Fin 8) ∉ Q1.vars := notMem_vars_pderiv 3 hQ2
  have fQ13 : (3 : Fin 8) ∉ Q1.vars := hQ3.eq.2
  have fQ02 : (2 : Fin 8) ∉ Q0.vars := sb1_free (by decide) hQ2
  have fQ03 : (3 : Fin 8) ∉ Q0.vars := sb1_self (by decide) hQ3
  have aff3 : ∀ k : Fin 8, (2 : Fin 8) ≠ k → (3 : Fin 8) ≠ k → (1 : Fin 8) ≠ k → Aff k W →
      Aff k P0 ∧ Aff k Q1 ∧ Aff k Q0 := fun k h2k h3k h1k hk ↦
    ⟨sb1_aff h3k h1k (aff_pderiv 2 hk), aff_pderiv 3 (sb1_aff h2k h1k hk),
      sb1_aff h3k h1k (sb1_aff h2k h1k hk)⟩
  obtain ⟨a4P0, a4Q1, a4Q0⟩ := aff3 4 (by decide) (by decide) (by decide) h4
  obtain ⟨a5P0, a5Q1, a5Q0⟩ := aff3 5 (by decide) (by decide) (by decide) h5
  obtain ⟨a6P0, a6Q1, a6Q0⟩ := aff3 6 (by decide) (by decide) (by decide) h6
  have zQ0 : Q0 = 0 := block2 W P Q1 Q0 fQ02 fQ03 (by rw [eW, eQ]; ring) a4Q0 a5Q0 a6Q0
    H0 (H1 4) (H1 5)
  have zP0 : P0 = 0 := block2 (pderiv 2 W) 0 P1 P0 fP02 fP03 (by rw [← hP, eP]; ring)
    a4P0 a5P0 a6P0 (H1 2) (H2 2 4) (H2 2 5)
  have dQ : pderiv 3 W = (X 2 - X 1) * P1 + (X 3 - X 1) * 0 + Q1 := by
    conv_lhs => rw [eW]
    rw [map_add, pderiv_mul, map_sub, pderiv_X_of_ne (by decide), pderiv_X_of_ne (by decide)]; ring
  have zQ1 : Q1 = 0 := block2 (pderiv 3 W) P1 0 Q1 fQ12 fQ13 dQ a4Q1 a5Q1 a6Q1
    (H1 3) (H2 3 4) (H2 3 5)
  have eW' : W = (X 2 - X 1) * (X 3 - X 1) * P1 := by rw [eW, eP, eQ, zP0, zQ1, zQ0]; ring
  have tP1 : tauB 4 5 6 P1 = 0 := by
    have := H2 2 3
    rwa [← hP, ← hP1d, coll P1 0 0 P1 fP12 fP13 (by ring)] at this
  exact ⟨P1, fP12, fP13, notMem_vars_pderiv 3 (notMem_vars_pderiv 2 h7),
    aff_pderiv 3 (aff_pderiv 2 h4), aff_pderiv 3 (aff_pderiv 2 h5),
    aff_pderiv 3 (aff_pderiv 2 h6), tP1, eW'⟩

end WForm632

/-! ## Power-series contradiction when `w ≠ 0` -/

section Main632

variable [CharZero K]

private theorem exists_eval_ne_zero632 [Infinite K] {σ : Type*} [Fintype σ] {p : MvPolynomial σ K}
    (hp : p ≠ 0) : ∃ x : σ → K, eval x p ≠ 0 := by
  by_contra h; push Not at h; exact hp (MvPolynomial.funext fun x ↦ by simpa using h x)

private theorem diff2_0_632 {f : K → K} (hf : ∀ s, f s = 0) :
    f 2 - 2 * f 1 + f 0 = 0 := by simp only [hf]; ring

private theorem diff1_0_632 {f : K → K} (hf : ∀ s, f s = 0) :
    f 1 - f 0 = 0 := by simp only [hf]; ring

private theorem diff3_0_632 {f : K → K} (hf : ∀ s, f s = 0) :
    f 3 - 3 * f 2 + 3 * f 1 - f 0 = 0 := by simp only [hf]; ring

private theorem diff4_0_632 {f : K → K} (hf : ∀ s, f s = 0) :
    f 4 - 4 * f 3 + 6 * f 2 - 4 * f 1 + f 0 = 0 := by simp only [hf]; ring

/-- Homogeneous degree-2 polynomial evaluated at `t • u + v` is quadratic in `t` with leading
coefficient `eval u Q`. -/
private theorem eval_hom2_add_smul {Q : MvPolynomial (Fin 8) K} (hQ : Q.IsHomogeneous 2)
    (u v : Fin 8 → K) :
    ∃ L C0 : K, ∀ t : K, eval (fun k ↦ t * u k + v k) Q = t ^ 2 * eval u Q + t * L + C0 := by
  refine ⟨eval (fun k ↦ u k + v k) Q - eval u Q - eval v Q, eval v Q, fun t ↦ ?_⟩
  rw [eval_eq', eval_eq', eval_eq', eval_eq']
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hsum : ∑ k ∈ m.support, m k = 2 := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hQ (mem_support_iff.mp hm)
  have hne : m.support.Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
    rw [hem, Finset.sum_empty] at hsum; omega
  obtain ⟨i, hi⟩ := hne
  have hmi : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hle : m i ≤ 2 := by
    have := Finset.single_le_sum (f := fun k ↦ m k) (fun _ _ ↦ Nat.zero_le _) hi; omega
  have hcases : (m = Finsupp.single i 2) ∨ (∃ j, i ≠ j ∧ m = Finsupp.single i 1 + Finsupp.single j 1) := by
    by_cases h2 : m i = 2
    · left; refine Finsupp.ext fun k ↦ ?_
      by_cases hki : k = i
      · subst hki; simp [h2]
      · simp only [Finsupp.single_apply, Ne.symm hki, ↓reduceIte]
        by_contra hmk
        have hk : k ∈ m.support := Finsupp.mem_support_iff.mpr hmk
        have hadd := Finset.add_le_sum (f := fun x ↦ m x) (fun _ _ ↦ Nat.zero_le _) hi hk (Ne.symm hki)
        have : 1 ≤ m k := Nat.pos_of_ne_zero hmk; omega
    · right
      have hmi1 : m i = 1 := by omega
      have hexj : ∃ j ∈ m.support, j ≠ i := by
        by_contra hall; push Not at hall
        have hsub : m.support ⊆ {i} := fun j hj ↦ Finset.mem_singleton.mpr (hall j hj)
        have heq : m.support = {i} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hi)
        rw [heq, Finset.sum_singleton] at hsum; omega
      obtain ⟨j, hj, hji⟩ := hexj
      have hmj : 1 ≤ m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      have hadd := Finset.add_le_sum (f := fun x ↦ m x) (fun _ _ ↦ Nat.zero_le _) hi hj hji.symm
      have hmj1 : m j = 1 := by omega
      refine ⟨j, hji.symm, Finsupp.ext fun k ↦ ?_⟩
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      by_cases hki : k = i
      · subst hki; simp [hmi1, hji]
      · by_cases hkj : k = j
        · subst hkj; simp [hmj1, hji.symm]
        · simp only [Ne.symm hki, Ne.symm hkj, ↓reduceIte, add_zero]
          by_contra hmk
          have hk : k ∈ m.support := Finsupp.mem_support_iff.mpr hmk
          have h1 : 1 ≤ m k := Nat.pos_of_ne_zero hmk
          have hsub3 : ({i, j, k} : Finset (Fin 8)) ⊆ m.support := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hsum3 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ m x) hsub3 (fun _ _ _ ↦ Nat.zero_le _)
          rw [Finset.sum_insert (by simp [hji.symm, Ne.symm hki]),
            Finset.sum_insert (by simp [Ne.symm hkj]), Finset.sum_singleton] at hsum3
          omega
  rcases hcases with rfl | ⟨j, hij, rfl⟩
  · have hprod : ∀ f : Fin 8 → K, ∏ k : Fin 8, f k ^ (Finsupp.single i 2) k = f i ^ 2 := fun f ↦ by
      rw [Finset.prod_eq_single i]
      · simp
      · intro b _ hbi; simp [Finsupp.single_apply, hbi]
      · simp
    rw [hprod, hprod, hprod, hprod]; ring
  · have hprod : ∀ f : Fin 8 → K,
        ∏ k : Fin 8, f k ^ ((Finsupp.single i 1 + Finsupp.single j 1 : Fin 8 →₀ ℕ) k) = f i * f j := fun f ↦ by
      rw [← Finset.prod_subset (s₁ := ({i, j} : Finset (Fin 8))) (Finset.subset_univ _) (fun b _ hb ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
        simp [Finsupp.single_apply, Ne.symm hb.1, Ne.symm hb.2]), Finset.prod_pair hij]
      simp [Finsupp.single_apply, hij, hij.symm]
    rw [hprod, hprod, hprod, hprod]; ring

set_option maxHeartbeats 2000000 in
/-- Core point-level contradiction for Proposition 63.2 when `w ≠ 0`:
at any generic `a` with `eD(a), eD(a') ≠ 0`, `c₁ = ∂₁e(a) ≠ 0`, `λ₂(a) ≠ 0`, `λ₄(a) ≠ 0`,
`λ₄(a') ≠ 0`, `w_a ≠ 0`, we obtain `E.exitGrad (E.upA a) 1 = 0`. -/
private theorem prop632_exitGrad1_up_eq_zero {R w : MvPolynomial (Fin 8) K} {E : ExitData R}
    (hR : PolyMA R) (hG : GenericAgree (evalP R)) (hα : TypeAlpha R)
    (hU : E.ZUpEq {1, 2, 3, 6}) (hL1 : E.ZLo 1)
    (n0 : pderiv 0 E.eN = 0) (d0 : pderiv 0 E.eD = 0)
    (n2 : pderiv 2 E.eN = 0) (d2 : pderiv 2 E.eD = 0)
    (hw2 : (2 : Fin 8) ∉ w.vars) (hw3 : (3 : Fin 8) ∉ w.vars) (hw7 : (7 : Fin 8) ∉ w.vars)
    (hwdiag : tauB 4 5 6 w = 0)
    (hW : rename emb1 E.eD * R - pderiv 7 R * (rename emb1 E.eD * X 7 + rename emb1 E.eN) =
      (X 2 - X 1) * (X 3 - X 1) * w)
    (a : Fin 3 → K) (hDa : eval a E.eD ≠ 0) (hDu : eval (E.upA a) E.eD ≠ 0)
    (hc1 : E.exitGrad a 1 ≠ 0)
    (hlLo2 : eval a (E.lam 2) ≠ 0) (hlLo4 : eval a (E.lam 4) ≠ 0)
    (hlUp4 : eval (E.upA a) (E.lam 4) ≠ 0)
    (hwa : eval (O2MainConditional.loPt (a 0) (a 1) (a 2) 0) (pderiv 4 w) ≠ 0 ∨
      eval (O2MainConditional.loPt (a 0) (a 1) (a 2) 0) (pderiv 5 w) ≠ 0) :
    E.exitGrad (E.upA a) 1 = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hD : E.eD ≠ 0 := fun h0 ↦ hDa (by rw [h0, map_zero])
  obtain ⟨a₀, ha₀⟩ := exists_eval_ne_zero632 hD
  have hl7 : E.lam 7 = 0 := lam_eq_zero_of E a₀ ha₀ (lgrad_seven hα)
  have hl0 : E.lam 0 = 0 := lam_eq_zero_of E a₀ ha₀ (lgrad_zero hα)
  have hl3 : E.lam 3 = -E.lam 1 - E.lam 2 := lam_three E hα a₀ ha₀
  have hl6 : E.lam 6 = -E.lam 4 - E.lam 5 := lam_six E hα a₀ ha₀
  have hloG := t631_grad hR E hl7 a
  have hupG := t631_grad hR E hl7 (E.upA a)
  set ea := E.exitAt a with hea
  set a' := E.upA a with ha'
  set p := O2MainConditional.loPt (a 0) (a 1) (a 2) 0 with hp
  set q := O2MainConditional.loPt (a 1) (a 2) ea 0 with hq
  set γ := rename emb1 E.eD with hγdef
  set δ := rename emb1 E.eN with hδdef
  set lamLo : Fin 8 → K := fun k ↦ eval a E.eD * eval a (E.lam k) with hlamLo
  set lamUp : Fin 8 → K := fun k ↦ eval a' E.eD * eval a' (E.lam k) with hlamUp
  have hlo0 : eval p (pderiv 7 R) = 0 := hloG.1 0
  have hlo1 : ∀ k, eval p (pderiv k (pderiv 7 R)) = lamLo k := hloG.2
  have hup0 : eval q (pderiv 7 R) = 0 := by
    have := hupG.1 0; rwa [show O2MainConditional.loPt (E.upA a 0) (E.upA a 1) (E.upA a 2) 0 = q from rfl] at this
  have hup1 : ∀ k, eval q (pderiv k (pderiv 7 R)) = lamUp k := fun k ↦ by
    have := hupG.2 k; rwa [show O2MainConditional.loPt (E.upA a 0) (E.upA a 1) (E.upA a 2) 0 = q from rfl] at this
  have hlo1_0 : lamLo 1 = 0 := by simp [hlamLo, show E.lam 1 = 0 from hL1]
  have hlo2_ne : lamLo 2 ≠ 0 := mul_ne_zero hDa hlLo2
  have hlo3_eq : lamLo 3 = -lamLo 2 := by simp [hlamLo, hl3, show E.lam 1 = 0 from hL1]
  have hlo6_eq : lamLo 6 = -lamLo 4 - lamLo 5 := by simp [hlamLo, hl6]; ring
  have hlo4_ne : lamLo 4 ≠ 0 := mul_ne_zero hDa hlLo4
  have hlo0_lam : lamLo 0 = 0 := by simp [hlamLo, hl0]
  have hup0_lam : lamUp 0 = 0 := by simp [hlamUp, hl0]
  have hupZ : ∀ v ∈ ({1, 2, 3, 6} : Finset (Fin 8)), lamUp v = 0 := fun v hv ↦ by
    have hv6 : v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> decide
    have hzv : E.ZUp v := (hU v hv6).mpr hv
    simp only [hlamUp, ha', ExitData.upA]
    rw [eval_exit_eq_zero_of_aeval E hD hzv a hDa, mul_zero]
  have hup4_ne : lamUp 4 ≠ 0 := mul_ne_zero hDu hlUp4
  have hup5_eq : lamUp 5 = -lamUp 4 := by
    have h6 := hupZ 6 (by decide)
    have hsum : lamUp 4 + lamUp 5 + lamUp 6 = 0 := by simp [hlamUp, hl6]; ring
    linear_combination hsum - h6
  -- Derivatives of `w` on `X₄ = X₅ = X₆`
  have htau456 : tauB (K := K) 4 5 6 = rename (R := K) (fun i : Fin 8 ↦ if i = 4 ∨ i = 5 then (6 : Fin 8) else i) := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [tauB, Function.update]
  have hw_diag : ∀ x0 x1 x2 : K, eval (O2MainConditional.loPt x0 x1 x2 0) w = 0 := fun x0 x1 x2 ↦ by
    have e := congrArg (eval (O2MainConditional.loPt x0 x1 x2 0)) hwdiag
    rw [map_zero, htau456, eval_rename] at e
    refine Eq.trans ?_ e
    exact (hom_congr_vars (by ext; simp) (fun i _ _ ↦ by fin_cases i <;> simp [O2MainConditional.loPt]) rfl)
  have hw_d01 : ∀ (x0 x1 x2 : K) (k : Fin 8), k = 0 ∨ k = 1 →
      eval (O2MainConditional.loPt x0 x1 x2 0) (pderiv k w) = 0 := by
    intro x0 x1 x2 k hk
    have hcomm : tauB 4 5 6 (pderiv k w) = pderiv k (tauB 4 5 6 w) := by
      have h := pderiv_rename_sum (fun i : Fin 8 ↦ if i = 4 ∨ i = 5 then (6 : Fin 8) else i) k w
      rw [htau456, h, Fin.sum_univ_eight]
      rcases hk with rfl | rfl <;> simp
    rw [hwdiag, map_zero] at hcomm
    have e := congrArg (eval (O2MainConditional.loPt x0 x1 x2 0)) hcomm
    rw [map_zero, htau456, eval_rename] at e
    refine Eq.trans ?_ e
    exact (hom_congr_vars (by ext; simp) (fun i _ _ ↦ by fin_cases i <;> simp [O2MainConditional.loPt]) rfl)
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
    rw [eqc, eqc, eqc] at e; exact e.symm
  -- Quadratic constants `K0, K2` of `Q2A` along `u0, u2`
  set Q2A := homogeneousComponent 2 (shiftAlg q (pderiv 7 R)) with hQ2A
  set c1 := E.exitGrad a 1 with hc1def
  set u0 : Fin 8 → K := ![1, 0, 0, 0, c1, c1, c1, 0]
  set u2 : Fin 8 → K := ![0, 0, 0, 0, c1, c1, 0, 0]
  set K0 : K := eval u0 Q2A
  set K2 : K := eval u2 Q2A
  set w4a := eval p (pderiv 4 w); set w5a := eval p (pderiv 5 w); set w6a := eval p (pderiv 6 w)
  -- Polynomials in `Fin 6` for `lc 0..3`, `wc 0..2`, `N1`, `N3`, and `ξ 0 - ξ 1`, `ξ 3 - ξ 0`, `ξ 4 - ξ 0`
  set L0P : MvPolynomial (Fin 6) K := -C (lamLo 2) + C (lamLo 4) * X 0 + C (lamLo 5) * X 1 + C (lamLo 6) * X 3
  set L1P : MvPolynomial (Fin 6) K := C (lamLo 4) * X 0 + C (lamLo 5) * X 2 + C (lamLo 6) * X 4
  set L2P : MvPolynomial (Fin 6) K := C (lamLo 2) + C (lamLo 4) * X 1 + C (lamLo 5) * X 2 + C (lamLo 6) * X 5
  set L3P : MvPolynomial (Fin 6) K := C (lamLo 2) + C (lamLo 4) * X 3 + C (lamLo 5) * X 4 + C (lamLo 6) * X 5
  set W0P : MvPolynomial (Fin 6) K := C w4a * X 0 + C w5a * X 1 + C w6a * X 3
  set W1P : MvPolynomial (Fin 6) K := C w4a * X 0 + C w5a * X 2 + C w6a * X 4
  set W2P : MvPolynomial (Fin 6) K := C w4a * X 1 + C w5a * X 2 + C w6a * X 5
  set N1P : MvPolynomial (Fin 6) K := C (lamUp 4) * (-W0P * L1P + W1P * L0P) + C (K0 * eval a E.eD) * L0P * L1P
  set N3P : MvPolynomial (Fin 6) K := C (lamUp 4) * (-W0P * L2P + W2P * L0P) + C (K2 * eval a E.eD) * L0P * L2P
  have hsub_ne : ∀ (i j : Fin 6), i ≠ j → (X i - X j : MvPolynomial (Fin 6) K) ≠ 0 := fun i j hij h0 ↦ by
    have e := congrArg (eval (Pi.single i 1)) h0; simp [hij.symm] at e
  have hL0P : L0P ≠ 0 := fun h0 ↦ hlo2_ne (by
    have e := congrArg (eval (0 : Fin 6 → K)) h0; simp [L0P] at e; exact e)
  have hL1P : L1P ≠ 0 := fun h0 ↦ hlo4_ne (by
    have e := congrArg (eval (Pi.single 0 1)) h0; simp [L1P] at e; exact e)
  have hL2P : L2P ≠ 0 := fun h0 ↦ hlo2_ne (by
    have e := congrArg (eval (0 : Fin 6 → K)) h0; simp [L2P] at e; exact e)
  have hL3P : L3P ≠ 0 := fun h0 ↦ hlo2_ne (by
    have e := congrArg (eval (0 : Fin 6 → K)) h0; simp [L3P] at e; exact e)
  have hN1P : N1P ≠ 0 := by
    intro h0
    -- Evaluate at `![0, 0, s, 0, 0, 0]` (`W0 = 0`, `L0 = -lamLo 2`, `W1 = w5a * s`, `L1 = lamLo 5 * s`)
    -- and at `![s, 0, 0, 0, 0, 0]` (`W0 = w4a*s`, `W1 = w4a*s`, `L0 = -lamLo 2 + lamLo 4 * s`, `L1 = lamLo 4 * s`)
    -- First at `![s, 0, 0, 0, 0, 0]`: `N1(s,0,0,0,0,0) = s * (-lamLo 2) * (lamUp 4 * w4a + K0 * eD * lamLo 4) + s^2 * (K0 * eD * lamLo 4 ^ 2)`!
    have h2 : K0 * eval a E.eD * lamLo 4 ^ 2 = 0 := by
      have hd := diff2_0_632 (f := fun s ↦ eval ![s, 0, 0, 0, 0, 0] N1P) (fun s ↦ by rw [h0, map_zero])
      simp [N1P, W0P, W1P, L0P, L1P] at hd
      have hfac : (2 : K) * (K0 * eval a E.eD * lamLo 4 ^ 2) = 0 := by linear_combination hd
      exact (mul_eq_zero.mp hfac).resolve_left two_ne_zero
    have hK0 : K0 = 0 := by
      have h1 := (mul_eq_zero.mp h2).resolve_right (pow_ne_zero 2 hlo4_ne)
      exact (mul_eq_zero.mp h1).resolve_right hDa
    rcases hwa with hw4 | hw5
    · have e := congrArg (eval ![1, 0, 0, 0, 0, 0]) h0
      simp only [N1P, W0P, W1P, L0P, L1P, hK0, map_add, map_mul, map_sub, map_neg, map_zero,
        eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero] at e
      have hfac : (-lamUp 4 * lamLo 2) * w4a = 0 := by linear_combination e
      exact hw4 ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (neg_ne_zero.mpr hup4_ne) hlo2_ne))
    · have e := congrArg (eval ![0, 0, 1, 0, 0, 0]) h0
      simp only [N1P, W0P, W1P, L0P, L1P, hK0, map_add, map_mul, map_sub, map_neg, map_zero,
        eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero] at e
      have hfac : (-lamUp 4 * lamLo 2) * w5a = 0 := by linear_combination e
      exact hw5 ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (neg_ne_zero.mpr hup4_ne) hlo2_ne))
  have hN3P : N3P ≠ 0 := by
    intro h0
    have e0 := congrArg (eval (0 : Fin 6 → K)) h0
    simp only [N3P, W0P, W2P, L0P, L2P, map_add, map_mul, map_sub, map_neg, map_zero,
      eval_C, eval_X, Pi.zero_apply, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero] at e0
    have hK2 : K2 = 0 := by
      have hfac : (-(eval a E.eD * lamLo 2 ^ 2)) * K2 = 0 := by linear_combination e0
      exact (mul_eq_zero.mp hfac).resolve_left
        (neg_ne_zero.mpr (mul_ne_zero hDa (pow_ne_zero 2 hlo2_ne)))
    rcases hwa with hw4 | hw5
    · have e := congrArg (eval ![1, 0, 0, 0, 0, 0]) h0
      simp only [N3P, W0P, W2P, L0P, L2P, hK2, map_add, map_mul, map_sub, map_neg, map_zero,
        eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero] at e
      have hfac : (-lamUp 4 * lamLo 2) * w4a = 0 := by linear_combination e
      exact hw4 ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (neg_ne_zero.mpr hup4_ne) hlo2_ne))
    · have e := congrArg (eval ![0, 0, 1, 0, 0, 0]) h0
      simp only [N3P, W0P, W2P, L0P, L2P, hK2, map_add, map_mul, map_sub, map_neg, map_zero,
        eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero] at e
      have hfac : (-lamUp 4 * lamLo 2) * w5a = 0 := by linear_combination e
      exact hw5 ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (neg_ne_zero.mpr hup4_ne) hlo2_ne))
  set Pξ : MvPolynomial (Fin 6) K :=
    (X 0 - X 1) * (X 3 - X 0) * (X 4 - X 0) * L0P * L1P * L2P * L3P * N1P * N3P
  have hPξ : Pξ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (hsub_ne 0 1 (by decide)) (hsub_ne 3 0 (by decide))) (hsub_ne 4 0 (by decide)))
      hL0P) hL1P) hL2P) hL3P) hN1P) hN3P
  obtain ⟨ξ, hξ⟩ := exists_eval_ne_zero632 hPξ
  simp only [Pξ, map_mul, map_sub, eval_X, ne_eq, mul_eq_zero, not_or] at hξ
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hξ01, hξ30⟩, hξ40⟩, hL0⟩, hL1⟩, hL2⟩, hL3⟩, hN1⟩, hN3⟩ := hξ
  set lc : Fin 4 → K := ![eval ξ L0P, eval ξ L1P, eval ξ L2P, eval ξ L3P]
  set wc : Fin 4 → K := ![eval ξ W0P, eval ξ W1P, eval ξ W2P,
    w4a * ξ 3 + w5a * ξ 4 + w6a * ξ 5]
  have hlc_ne : ∀ c : Fin 4, lc c ≠ 0 := fun c ↦ by fin_cases c <;> assumption
  set η0 : K := -(wc 0) / (eval a E.eD * lc 0)
  set η1 : K := -(wc 1) / (eval a E.eD * lc 1)
  set η2 : K := -(wc 2) / (eval a E.eD * lc 2)
  set A1_t2 : K := lamUp 4 * (η0 - η1) + K0
  set A3_t2 : K := lamUp 4 * (η0 - η2) + K2
  have hA1_ne : A1_t2 ≠ 0 := by
    intro h0; apply hN1
    have : eval a E.eD * lc 0 * lc 1 * A1_t2 = eval ξ N1P := by
      simp only [A1_t2, η0, η1, N1P, lc, wc, map_add, map_mul, map_sub, map_neg, eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hDa, hL0, hL1]; ring
    rw [← this, h0, mul_zero]
  have hA3_ne : A3_t2 ≠ 0 := by
    intro h0; apply hN3
    have : eval a E.eD * lc 0 * lc 2 * A3_t2 = eval ξ N3P := by
      simp only [A3_t2, η0, η2, N3P, lc, wc, map_add, map_mul, map_sub, map_neg, eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hDa, hL0, hL2]; ring
    rw [← this, h0, mul_zero]
  -- Extract quadratic-in-`t` coefficients of `Q2A` on `up-1` and `up-3`
  set v0_0 : Fin 8 → K := ![0, ξ 0, ξ 1, ξ 2, 0, 0, 0, 0]
  set v2_0 : Fin 8 → K := ![1, ξ 1, ξ 3, ξ 5, 0, 0, 0, 0]
  obtain ⟨LQ0, CQ0, hQ0_ev⟩ := eval_hom2_add_smul (homogeneousComponent_isHomogeneous 2 _) u0 v0_0
  obtain ⟨LQ2, CQ2, hQ2_ev⟩ := eval_hom2_add_smul (homogeneousComponent_isHomogeneous 2 _) u2 v2_0
  -- Solve all 4 lower cubes at `x₁ = a₁ + ε t, x₂ = a₁, x₃ = a₁ + ε, x₄ = a₁`
  have hmain : ∀ t : K,
      ∃ (ψt r0 r1 r2 : PowerSeries K),
        let z : Fin 11 → PowerSeries K :=
          ![PC (a 0), PC (a 1) + PX * PC t, PC (a 1), PC (a 1) + PX * PC 1, PC (a 1),
            PC (a 2) + PX * PC (ξ 0), PC (a 2) + PX * PC (ξ 1), PC (a 2) + PX * PC (ξ 2),
            PC (a 2) + PX * PC (ξ 3), PC (a 2) + PX * PC (ξ 4), PC (a 2) + PX * PC (ξ 5)]
        let y0 : PowerSeries K := ψt + PX ^ 2 * (PC ((t ^ 2 - t) * η0) + PX * r0)
        let y1 : PowerSeries K := ψt + PX ^ 2 * (PC (t ^ 2 * η1) + PX * r1)
        let y2 : PowerSeries K := ψt + PX ^ 2 * (PC ((t ^ 2 - t) * η2) + PX * r2)
        let y : Fin 4 → PowerSeries K := ![y0, y1, y2, PC ea]
        (∀ c, loBR R z c = -(y c * loAR R z c)) ∧
        (∀ c, loAR R z c ≠ 0) ∧
        (∃ rψ : PowerSeries K, ψt = PC ea + PX * (PC (t * c1) + PX * rψ)) := by
    intro t
    set z : Fin 11 → PowerSeries K :=
      ![PC (a 0), PC (a 1) + PX * PC t, PC (a 1), PC (a 1) + PX * PC 1, PC (a 1),
        PC (a 2) + PX * PC (ξ 0), PC (a 2) + PX * PC (ξ 1), PC (a 2) + PX * PC (ξ 2),
        PC (a 2) + PX * PC (ξ 3), PC (a 2) + PX * PC (ξ 4), PC (a 2) + PX * PC (ξ 5)] with hzdef
    set uLo : Fin 4 → Fin 8 → PowerSeries K :=
      ![![0, PC t, 0, PC 1, PC (ξ 0), PC (ξ 1), PC (ξ 3), 0],
        ![0, PC t, 0, 0, PC (ξ 0), PC (ξ 2), PC (ξ 4), 0],
        ![0, PC t, PC 1, 0, PC (ξ 1), PC (ξ 2), PC (ξ 5), 0],
        ![0, 0, PC 1, 0, PC (ξ 3), PC (ξ 4), PC (ξ 5), 0]] with huLo
    have hloPt : ∀ c, loPtR z c 0 = fun k ↦ PC (p k) + PX * uLo c k := fun c ↦ by
      funext k; fin_cases c <;> fin_cases k <;> simp [loPtR, loIdx, hzdef, huLo, hp, O2MainConditional.loPt]
    have hloUpd : ∀ c (s : PowerSeries K), loPtR z c s = Function.update (loPtR z c 0) 7 s := fun c s ↦ by
      funext k; fin_cases k <;> simp [loPtR, Function.update]
    have hloA_eq : ∀ c, loAR R z c = aeval (loPtR z c 0) (pderiv 7 R) := fun c ↦ by
      have h := t631_slope hR (loPtR z c 0); rw [← hloUpd, ← hloUpd] at h; rw [loAR, loBR, h]
    have hA_exp : ∀ c : Fin 4, ∃ uA : PowerSeries K,
        loAR R z c = PX * uA ∧ PCC uA = lc c ∧ uA * uA⁻¹ = 1 := by
      intro c
      obtain ⟨g1, hg1⟩ := aeval_ps_first (pderiv 7 R) p (uLo c)
      refine ⟨PC (lc c) + PX * g1, ?_, by simp, PowerSeries.mul_inv_cancel _ (by simp [hlc_ne c])⟩
      rw [hloA_eq, hloPt, hg1, hlo0, map_zero, zero_add]
      congr 2
      fin_cases c <;> simp [Fin.sum_univ_eight, hlo1, huLo, hlo1_0, hlo3_eq, lc, L0P, L1P, L2P, L3P] <;> ring
    choose uA huA_eq huA_cc huA_inv using hA_exp
    have hw_exp : ∀ c : Fin 4, ∃ uw : PowerSeries K,
        aeval (loPtR z c 0) w = PX * uw ∧ PCC uw = wc c := by
      intro c
      obtain ⟨g1, hg1⟩ := aeval_ps_first w p (uLo c)
      refine ⟨PC (wc c) + PX * g1, ?_, by simp⟩
      rw [hloPt, hg1, hw_diag (a 0) (a 1) (a 2), map_zero, zero_add]
      congr 2
      have h1w : eval p (pderiv 1 w) = 0 := hw_d01 (a 0) (a 1) (a 2) 1 (Or.inr rfl)
      have h2w : eval p (pderiv 2 w) = 0 := by rw [pderiv_eq_zero_of_notMem_vars hw2, map_zero]
      have h3w : eval p (pderiv 3 w) = 0 := by rw [pderiv_eq_zero_of_notMem_vars hw3, map_zero]
      fin_cases c <;> simp [Fin.sum_univ_eight, huLo, h1w, h2w, h3w, wc, W0P, W1P, W2P, w4a, w5a, w6a]
    choose uw huw_eq huw_cc using hw_exp
    set γc : Fin 4 → PowerSeries K := fun c ↦ aeval (loPtR z c 0) γ
    set δc : Fin 4 → PowerSeries K := fun c ↦ aeval (loPtR z c 0) δ
    have hγc_cc : ∀ c, PCC (γc c) = eval a E.eD := fun c ↦ by
      rw [t631_cc_aeval]
      have hcc : (fun k ↦ PCC (loPtR z c 0 k)) = p := funext fun k ↦ by rw [hloPt]; simp
      rw [hcc, hγdef, hp, eval_loPt_rename_emb1]
    have hγc_inv : ∀ c, γc c * (γc c)⁻¹ = 1 := fun c ↦
      PowerSeries.mul_inv_cancel _ (by rw [hγc_cc]; exact hDa)
    -- `γc 0 = γc 1 = γc 2` and `δc 0 = δc 1 = δc 2`
    have hγ012 : ∀ c : Fin 4, c ≠ 3 → γc c = γc 0 ∧ δc c = δc 0 := by
      intro c hc3
      have heq1 : loPtR z c 0 1 = loPtR z 0 0 1 := by
        fin_cases c <;> first | exact absurd rfl hc3 | simp [loPtR, loIdx, hzdef]
      constructor
      · refine (hom_congr_vars (by ext; simp) (fun v hv _ ↦ ?_) rfl :
          (aeval (loPtR z c 0)).toRingHom γ = (aeval (loPtR z 0 0)).toRingHom γ)
        have hv1 : v = 1 := by
          by_contra hne; exact notMem_vars_rename_emb1 (notMem_vars_of_pderiv_eq_zero d0)
            (notMem_vars_of_pderiv_eq_zero d2) hne hv
        subst hv1; simp [heq1]
      · refine (hom_congr_vars (by ext; simp) (fun v hv _ ↦ ?_) rfl :
          (aeval (loPtR z c 0)).toRingHom δ = (aeval (loPtR z 0 0)).toRingHom δ)
        have hv1 : v = 1 := by
          by_contra hne; exact notMem_vars_rename_emb1 (notMem_vars_of_pderiv_eq_zero n0)
            (notMem_vars_of_pderiv_eq_zero n2) hne hv
        subst hv1; simp [heq1]
    have hconst3 : -δc 3 * (γc 3)⁻¹ = PC ea := by
      have hγ3 : γc 3 = PC (eval a E.eD) := by
        rw [← eval_loPt_rename_emb1 a 0 E.eD, ← hp, ← hγdef, ← t631_aeval_const p γ]
        refine (hom_congr_vars (by ext; simp) (fun v hv _ ↦ ?_) rfl :
          (aeval (loPtR z 3 0)).toRingHom γ = (aeval (fun k ↦ PC (p k))).toRingHom γ)
        have hv1 : v = 1 := by
          by_contra hne; exact notMem_vars_rename_emb1 (notMem_vars_of_pderiv_eq_zero d0)
            (notMem_vars_of_pderiv_eq_zero d2) hne hv
        subst hv1; simp [loPtR, loIdx, hzdef, hp, O2MainConditional.loPt]
      have hδ3 : δc 3 = PC (eval a E.eN) := by
        rw [← eval_loPt_rename_emb1 a 0 E.eN, ← hp, ← hδdef, ← t631_aeval_const p δ]
        refine (hom_congr_vars (by ext; simp) (fun v hv _ ↦ ?_) rfl :
          (aeval (loPtR z 3 0)).toRingHom δ = (aeval (fun k ↦ PC (p k))).toRingHom δ)
        have hv1 : v = 1 := by
          by_contra hne; exact notMem_vars_rename_emb1 (notMem_vars_of_pderiv_eq_zero n0)
            (notMem_vars_of_pderiv_eq_zero n2) hne hv
        subst hv1; simp [loPtR, loIdx, hzdef, hp, O2MainConditional.loPt]
      have hinv := hγc_inv 3; rw [hγ3] at hinv
      have hlin : PC (eval a E.eN + ea * eval a E.eD) = (0 : PowerSeries K) := by
        rw [show eval a E.eN + ea * eval a E.eD = 0 by
          rw [hea, ExitData.exitAt]; field_simp; ring, map_zero]
      simp only [map_add, map_mul] at hlin
      rw [hγ3, hδ3]; linear_combination (-(PC (eval a E.eD))⁻¹) * hlin + PC ea * hinv
    set dd : Fin 4 → K := ![t ^ 2 - t, t ^ 2, t ^ 2 - t, 0]
    have hW_lo : ∀ c, aeval (loPtR z c 0) ((X 2 - X 1) * (X 3 - X 1) * w) =
        PX ^ 3 * (PC (dd c) * uw c) := fun c ↦ by
      rw [map_mul, map_mul, map_sub, map_sub, aeval_X, aeval_X, aeval_X, huw_eq c]
      fin_cases c <;> simp [loPtR, loIdx, hzdef, dd] <;> ring
    set ψt : PowerSeries K := -δc 0 * (γc 0)⁻¹
    have hterm_exp : ∀ c : Fin 4, ∃ rc : PowerSeries K,
        -(uw c * (γc c)⁻¹ * (uA c)⁻¹) = PC (-(wc c) / (eval a E.eD * lc c)) + PX * rc := by
      intro c
      set term := -(uw c * (γc c)⁻¹ * (uA c)⁻¹)
      have hcc : PCC term = -(wc c) / (eval a E.eD * lc c) := by
        simp only [term, map_neg, map_mul, huw_cc c, PowerSeries.constantCoeff_inv, hγc_cc c, huA_cc c]
        field_simp [hDa, hlc_ne c]
      set rc := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) term
      exact ⟨rc, by rw [← hcc]; have := PowerSeries.eq_shift_mul_X_add_const term; linear_combination this⟩
    choose rc hrc using hterm_exp
    have hψ_exp : ∃ rψ : PowerSeries K, ψt = PC ea + PX * (PC (t * c1) + PX * rψ) := by
      obtain ⟨gγ, hgγ⟩ := aeval_ps_first γ p (uLo 0)
      obtain ⟨gδ, hgδ⟩ := aeval_ps_first δ p (uLo 0)
      have hγ_s : ∑ k, eval p (pderiv k γ) * PCC (uLo 0 k) = eval a (pderiv 1 E.eD) * t := by
        rw [Fin.sum_univ_eight]
        simp [hγdef, pderiv_rename_emb1 d0 d2, huLo, hp, eval_loPt_rename_emb1]
      have hδ_s : ∑ k, eval p (pderiv k δ) * PCC (uLo 0 k) = eval a (pderiv 1 E.eN) * t := by
        rw [Fin.sum_univ_eight]
        simp [hδdef, pderiv_rename_emb1 n0 n2, huLo, hp, eval_loPt_rename_emb1]
      have hγ0 : γc 0 = PC (eval a E.eD) + PX * (PC (eval a (pderiv 1 E.eD) * t) + PX * gγ) := by
        change aeval (loPtR z 0 0) γ = _
        rw [hloPt 0, hgγ, hγ_s, hγdef, hp, eval_loPt_rename_emb1]
      have hδ0 : δc 0 = PC (eval a E.eN) + PX * (PC (eval a (pderiv 1 E.eN) * t) + PX * gδ) := by
        change aeval (loPtR z 0 0) δ = _
        rw [hloPt 0, hgδ, hδ_s, hδdef, hp, eval_loPt_rename_emb1]
      have hnum : -δc 0 - (PC ea + PX * PC (t * c1)) * γc 0 =
          PX ^ 2 * (-gδ - PC ea * gγ - PC (t * c1) * (PC (eval a (pderiv 1 E.eD) * t) + PX * gγ)) := by
        rw [hγ0, hδ0]
        have s0 : PC (eval a E.eN + ea * eval a E.eD) = (0 : PowerSeries K) := by
          rw [show eval a E.eN + ea * eval a E.eD = 0 by
            rw [hea, ExitData.exitAt]; field_simp; ring, map_zero]
        have s1 : PC (eval a (pderiv 1 E.eN) * t + ea * (eval a (pderiv 1 E.eD) * t) +
            t * c1 * eval a E.eD) = (0 : PowerSeries K) := by
          rw [show eval a (pderiv 1 E.eN) * t + ea * (eval a (pderiv 1 E.eD) * t) +
            t * c1 * eval a E.eD = 0 by
            rw [hc1def, hea, ExitData.exitGrad, ExitData.exitAt]; field_simp [hDa]; ring, map_zero]
        simp only [map_add, map_mul] at s0 s1 ⊢
        linear_combination -s0 - PX * s1
      refine ⟨(-gδ - PC ea * gγ - PC (t * c1) * (PC (eval a (pderiv 1 E.eD) * t) + PX * gγ)) * (γc 0)⁻¹, ?_⟩
      have hinv := hγc_inv 0
      simp only [ψt]
      linear_combination (γc 0)⁻¹ * hnum + (PC ea + PX * PC (t * c1)) * hinv
    refine ⟨ψt, PC (t ^ 2 - t) * rc 0, PC (t ^ 2) * rc 1, PC (t ^ 2 - t) * rc 2, ?_, ?_, hψ_exp⟩
    · intro c
      have h := congrArg (aeval (loPtR z c 0)) hW
      simp only [map_sub, map_mul, map_add, aeval_X, show loPtR z c 0 7 = 0 by simp [loPtR],
        mul_zero, zero_add] at h
      rw [← hloA_eq c] at h
      have hW' : γc c * loBR R z c - loAR R z c * δc c = PX ^ 3 * (PC (dd c) * uw c) := by
        rw [← hW_lo c]
        change γc c * loBR R z c - loAR R z c * δc c = _ at h
        simpa only [map_mul, map_sub, aeval_X] using h
      rw [huA_eq c] at hW' ⊢
      match c with
      | 0 =>
        have hinvγ := hγc_inv 0; have hinvA := huA_inv 0
        have h0 := hrc 0
        have heq : ψt + PX ^ 2 * (PC ((t ^ 2 - t) * η0) + PX * (PC (t ^ 2 - t) * rc 0)) =
            -δc 0 * (γc 0)⁻¹ - PX ^ 2 * (PC (dd 0) * uw 0 * (γc 0)⁻¹ * (uA 0)⁻¹) := by
          simp only [ψt, dd, η0, Matrix.cons_val_zero, map_mul]; linear_combination -(PX ^ 2 * PC (t ^ 2 - t)) * h0
        simp only [Matrix.cons_val_zero, heq]
        linear_combination (γc 0)⁻¹ * hW' - loBR R z 0 * hinvγ -
          (PX ^ 3 * PC (dd 0) * uw 0 * (γc 0)⁻¹) * hinvA
      | 1 =>
        have hinvγ := hγc_inv 1; have hinvA := huA_inv 1
        have h1 := hrc 1; obtain ⟨hg1, hd1⟩ := hγ012 1 (by decide)
        have heq : ψt + PX ^ 2 * (PC (t ^ 2 * η1) + PX * (PC (t ^ 2) * rc 1)) =
            -δc 1 * (γc 1)⁻¹ - PX ^ 2 * (PC (dd 1) * uw 1 * (γc 1)⁻¹ * (uA 1)⁻¹) := by
          simp only [ψt, hg1, hd1, dd, η1, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul]
          rw [hg1] at h1
          linear_combination -(PX ^ 2 * PC (t ^ 2)) * h1
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, heq]
        linear_combination (γc 1)⁻¹ * hW' - loBR R z 1 * hinvγ -
          (PX ^ 3 * PC (dd 1) * uw 1 * (γc 1)⁻¹) * hinvA
      | 2 =>
        have hinvγ := hγc_inv 2; have hinvA := huA_inv 2
        have h2 := hrc 2; obtain ⟨hg2, hd2⟩ := hγ012 2 (by decide)
        have heq : ψt + PX ^ 2 * (PC ((t ^ 2 - t) * η2) + PX * (PC (t ^ 2 - t) * rc 2)) =
            -δc 2 * (γc 2)⁻¹ - PX ^ 2 * (PC (dd 2) * uw 2 * (γc 2)⁻¹ * (uA 2)⁻¹) := by
          simp only [ψt, hg2, hd2, dd, η2, Matrix.cons_val, map_mul]
          rw [hg2] at h2
          linear_combination -(PX ^ 2 * PC (t ^ 2 - t)) * h2
        simp only [Matrix.cons_val, heq]
        linear_combination (γc 2)⁻¹ * hW' - loBR R z 2 * hinvγ -
          (PX ^ 3 * PC (dd 2) * uw 2 * (γc 2)⁻¹) * hinvA
      | 3 =>
        have hinvγ := hγc_inv 3
        simp only [dd, Matrix.cons_val, map_zero, zero_mul, mul_zero] at hW'
        simp only [Matrix.cons_val, ← hconst3]
        linear_combination (γc 3)⁻¹ * hW' - loBR R z 3 * hinvγ
    · intro c; rw [huA_eq c]
      exact mul_ne_zero PowerSeries.X_ne_zero fun h0 ↦ hlc_ne c (by rw [← huA_cc c, h0, map_zero])
  set γ' : K := eval a' E.eD
  set e1' : K := E.exitGrad a' 1
  set w6' : K := eval q (pderiv 6 w)
  have hw45_eq : eval q (pderiv 4 w) + eval q (pderiv 5 w) = -w6' := by
    have h := hw_sum456 (a 1) (a 2) ea; linear_combination h
  -- Step (1): `(up-1, up-2)` (`i = 0, j = 1`) kills `w6' = 0` via `diff3_0`!
  have hup01 : ∀ t : K,
      γ' * ((ξ 3 - ξ 0) * (ξ 4 - ξ 0) * (-t * c1 * w6')) *
        (t ^ 2 * A1_t2 + t * (LQ0 - lamUp 4 * η0) + CQ0) = 0 := by
    intro t
    obtain ⟨ψt, r0, r1, r2, hroot, hAne, rψ, hψ⟩ := hmain t
    set z : Fin 11 → PowerSeries K :=
      ![PC (a 0), PC (a 1) + PX * PC t, PC (a 1), PC (a 1) + PX * PC 1, PC (a 1),
        PC (a 2) + PX * PC (ξ 0), PC (a 2) + PX * PC (ξ 1), PC (a 2) + PX * PC (ξ 2),
        PC (a 2) + PX * PC (ξ 3), PC (a 2) + PX * PC (ξ 4), PC (a 2) + PX * PC (ξ 5)]
    set y : Fin 4 → PowerSeries K :=
      ![ψt + PX ^ 2 * (PC ((t ^ 2 - t) * η0) + PX * r0),
        ψt + PX ^ 2 * (PC (t ^ 2 * η1) + PX * r1),
        ψt + PX ^ 2 * (PC ((t ^ 2 - t) * η2) + PX * r2), PC ea]
    have hcross := family_cross_dom hR hG hroot hAne 0 1
    have hupA : ∀ m, aeval (upPtY z y m 1) R - aeval (upPtY z y m 0) R =
        aeval (upPtY z y m 0) (pderiv 7 R) := fun m ↦ by
      have h := t631_slope hR (upPtY z y m 0); rwa [upPtY_update, upPtY_update] at h
    rw [hupA 0, hupA 1] at hcross
    have hWm : ∀ m : Fin 4,
        aeval (upPtY z y m 0) γ * aeval (upPtY z y m 0) R -
          aeval (upPtY z y m 0) (pderiv 7 R) * aeval (upPtY z y m 0) δ =
        aeval (upPtY z y m 0) ((X 2 - X 1) * (X 3 - X 1) * w) := fun m ↦ by
      have h := congrArg (aeval (upPtY z y m 0)) hW; simpa [upPtY, hγdef, hδdef] using h
    -- `γ0 = γ1` and `δ0 = δ1` identically (both have slot 1 = `z 5`!)
    have hγ01 : aeval (upPtY z y 0 0) γ = aeval (upPtY z y 1 0) γ := by
      refine (hom_congr_vars (by ext; simp) (fun v hv _ ↦ ?_) rfl :
        (aeval (upPtY z y 0 0)).toRingHom γ = (aeval (upPtY z y 1 0)).toRingHom γ)
      have hv1 : v = 1 := by
        by_contra hne; exact notMem_vars_rename_emb1 (notMem_vars_of_pderiv_eq_zero d0)
          (notMem_vars_of_pderiv_eq_zero d2) hne hv
      subst hv1; simp [upPtY, upIdx]
    have hδ01 : aeval (upPtY z y 0 0) δ = aeval (upPtY z y 1 0) δ := by
      refine (hom_congr_vars (by ext; simp) (fun v hv _ ↦ ?_) rfl :
        (aeval (upPtY z y 0 0)).toRingHom δ = (aeval (upPtY z y 1 0)).toRingHom δ)
      have hv1 : v = 1 := by
        by_contra hne; exact notMem_vars_rename_emb1 (notMem_vars_of_pderiv_eq_zero n0)
          (notMem_vars_of_pderiv_eq_zero n2) hne hv
      subst hv1; simp [upPtY, upIdx]
    set γ0 := aeval (upPtY z y 0 0) γ
    set A0 := aeval (upPtY z y 0 0) (pderiv 7 R); set A1 := aeval (upPtY z y 1 0) (pderiv 7 R)
    set W0 := aeval (upPtY z y 0 0) ((X 2 - X 1) * (X 3 - X 1) * w)
    set W1 := aeval (upPtY z y 1 0) ((X 2 - X 1) * (X 3 - X 1) * w)
    have hkey : γ0 * (W1 * A0 - W0 * A1) = 0 := by
      have h0 := hWm 0; have h1 := hWm 1
      rw [← hγ01, ← hδ01] at h1
      linear_combination -(γ0 * γ0 * hcross - (γ0 * A1) * h0 + (γ0 * A0) * h1)
    have hγ0_ne : γ0 ≠ 0 := by
      intro h0
      have hcc := congrArg PCC h0; rw [map_zero, t631_cc_aeval] at hcc
      have hev : (fun k ↦ PCC (upPtY z y 0 0 k)) 1 = a 2 := by simp [upPtY, upIdx, z]
      have hqeq : eval (fun k ↦ PCC (upPtY z y 0 0 k)) γ = γ' := by
        rw [hγdef, show γ' = eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb1 E.eD) by
          simpa [γ', ha', ExitData.upA] using (eval_loPt_rename_emb1 a' 0 E.eD).symm]
        refine (hom_congr_vars (by ext; simp) (fun v hv _ ↦ ?_) rfl)
        have hv1 : v = 1 := by
          by_contra hne; exact notMem_vars_rename_emb1 (notMem_vars_of_pderiv_eq_zero d0)
            (notMem_vars_of_pderiv_eq_zero d2) hne hv
        subst hv1; simp [hev, O2MainConditional.loPt]
      rw [hqeq] at hcc; exact hDu hcc
    have hkey' : W1 * A0 - W0 * A1 = 0 := (mul_eq_zero.mp hkey).resolve_left hγ0_ne
    -- Expand `A0, A1, W0, W1`
    set v0 : Fin 8 → K := fun k ↦ t * u0 k + v0_0 k
    set v1 : Fin 8 → K := ![0, ξ 0, ξ 3, ξ 4, t * c1, t * c1, 0, 0]
    set w0 : Fin 8 → PowerSeries K := ![0, 0, 0, 0,
      rψ + PC ((t ^ 2 - t) * η0) + PX * r0,
      rψ + PC (t ^ 2 * η1) + PX * r1,
      rψ + PC ((t ^ 2 - t) * η2) + PX * r2, 0]
    set w1 : Fin 8 → PowerSeries K := ![0, 0, 0, 0,
      rψ + PC ((t ^ 2 - t) * η0) + PX * r0,
      rψ + PC (t ^ 2 * η1) + PX * r1, 0, 0]
    have hpt0 : upPtY z y 0 0 = fun k ↦ PC (q k) + PX * (PC (v0 k) + PX * w0 k) := by
      funext k; fin_cases k <;>
        simp [upPtY, upIdx, upperLow, z, y, hψ, hq, O2MainConditional.loPt, v0, u0, v0_0, w0] <;> ring
    have hpt1 : upPtY z y 1 0 = fun k ↦ PC (q k) + PX * (PC (v1 k) + PX * w1 k) := by
      funext k; fin_cases k <;>
        simp [upPtY, upIdx, upperLow, z, y, hψ, hq, O2MainConditional.loPt, v1, w1] <;> ring
    obtain ⟨gA0, hgA0⟩ := aeval_ps_second (pderiv 7 R) q v0 w0 hup0
    obtain ⟨gA1, hgA1⟩ := aeval_ps_second (pderiv 7 R) q v1 w1 hup0
    have hA0e : A0 = PX ^ 2 * (PC (t ^ 2 * A1_t2 + t * (LQ0 - lamUp 4 * η0) + CQ0) + PX * gA0) := by
      rw [show A0 = aeval (upPtY z y 0 0) (pderiv 7 R) from rfl, hpt0, hgA0]
      have h1 : ∑ k, eval q (pderiv k (pderiv 7 R)) * v0 k = 0 := by
        simp [Fin.sum_univ_eight, hup1, v0, u0, v0_0, hup0_lam, hupZ 1 (by decide),
          hupZ 2 (by decide), hupZ 3 (by decide), hupZ 6 (by decide), hup5_eq]
      have h2 : ∑ k, eval q (pderiv k (pderiv 7 R)) * PCC (w0 k) =
          lamUp 4 * ((t ^ 2 - t) * η0 - t ^ 2 * η1) := by
        simp [Fin.sum_univ_eight, hup1, w0, hupZ 6 (by decide), hup5_eq]; ring
      rw [h1, h2, hQ0_ev t, map_zero, mul_zero, zero_add]
      have hsc : lamUp 4 * ((t ^ 2 - t) * η0 - t ^ 2 * η1) + (t ^ 2 * K0 + t * LQ0 + CQ0) =
          t ^ 2 * A1_t2 + t * (LQ0 - lamUp 4 * η0) + CQ0 := by simp [A1_t2]; ring
      rw [hsc]; ring
    have hA1e : ∃ gA1' : PowerSeries K, A1 = PX ^ 2 * gA1' := by
      rw [show A1 = aeval (upPtY z y 1 0) (pderiv 7 R) from rfl, hpt1, hgA1]
      have h1 : ∑ k, eval q (pderiv k (pderiv 7 R)) * v1 k = 0 := by
        simp [Fin.sum_univ_eight, hup1, v1, hup0_lam, hupZ 1 (by decide),
          hupZ 2 (by decide), hupZ 3 (by decide), hupZ 6 (by decide), hup5_eq]
      rw [h1, map_zero, mul_zero, zero_add]
      exact ⟨PC (∑ k, eval q (pderiv k (pderiv 7 R)) * PCC (w1 k) + eval v1 Q2A) + PX * gA1, by ring⟩
    obtain ⟨gA1', hgA1'⟩ := hA1e
    obtain ⟨gw0, hgw0⟩ := aeval_ps_first w q (fun k ↦ PC (v0 k) + PX * w0 k)
    obtain ⟨gw1, hgw1⟩ := aeval_ps_first w q (fun k ↦ PC (v1 k) + PX * w1 k)
    have hW0e : ∃ gW0 : PowerSeries K, W0 = PX ^ 4 * gW0 := by
      have hprod : aeval (upPtY z y 0 0) (((X 2 - X 1) * (X 3 - X 1)) : MvPolynomial (Fin 8) K) =
          PX ^ 2 * PC ((ξ 1 - ξ 0) * (ξ 2 - ξ 0)) := by simp [upPtY, upIdx, z]; ring
      refine ⟨PC ((ξ 1 - ξ 0) * (ξ 2 - ξ 0)) * gw0, ?_⟩
      rw [show W0 = aeval (upPtY z y 0 0) (((X 2 - X 1) * (X 3 - X 1)) : MvPolynomial (Fin 8) K) * aeval (upPtY z y 0 0) w by
        simp [W0], hprod, hpt0, hgw0, hw_diag (a 1) (a 2) ea, map_zero, zero_add]
      have h1 : ∑ k, eval q (pderiv k w) * PCC (PC (v0 k) + PX * w0 k) = 0 := by
        have h0w : eval q (pderiv 0 w) = 0 := hw_d01 (a 1) (a 2) ea 0 (Or.inl rfl)
        have h1w : eval q (pderiv 1 w) = 0 := hw_d01 (a 1) (a 2) ea 1 (Or.inr rfl)
        have h2w : eval q (pderiv 2 w) = 0 := by rw [pderiv_eq_zero_of_notMem_vars hw2, map_zero]
        have h3w : eval q (pderiv 3 w) = 0 := by rw [pderiv_eq_zero_of_notMem_vars hw3, map_zero]
        have hs : eval q (pderiv 4 w) + eval q (pderiv 5 w) + eval q (pderiv 6 w) = 0 := hw_sum456 (a 1) (a 2) ea
        simp only [Fin.sum_univ_eight, v0, u0, v0_0, h0w, h1w, h2w, h3w, map_add,
          PowerSeries.constantCoeff_C, map_mul, PowerSeries.constantCoeff_X,
          zero_mul, add_zero, mul_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        linear_combination (t * c1) * hs
      rw [h1, map_zero, zero_add]; ring
    obtain ⟨gW0, hgW0⟩ := hW0e
    have hW1e : W1 = PX ^ 3 * (PC ((ξ 3 - ξ 0) * (ξ 4 - ξ 0) * (-t * c1 * w6')) +
        PX * (PC ((ξ 3 - ξ 0) * (ξ 4 - ξ 0)) * gw1)) := by
      have hprod : aeval (upPtY z y 1 0) (((X 2 - X 1) * (X 3 - X 1)) : MvPolynomial (Fin 8) K) =
          PX ^ 2 * PC ((ξ 3 - ξ 0) * (ξ 4 - ξ 0)) := by simp [upPtY, upIdx, z]; ring
      rw [show W1 = aeval (upPtY z y 1 0) (((X 2 - X 1) * (X 3 - X 1)) : MvPolynomial (Fin 8) K) * aeval (upPtY z y 1 0) w by
        simp [W1], hprod, hpt1, hgw1, hw_diag (a 1) (a 2) ea, map_zero, zero_add]
      have h1 : ∑ k, eval q (pderiv k w) * PCC (PC (v1 k) + PX * w1 k) = -t * c1 * w6' := by
        have h0w : eval q (pderiv 0 w) = 0 := hw_d01 (a 1) (a 2) ea 0 (Or.inl rfl)
        have h1w : eval q (pderiv 1 w) = 0 := hw_d01 (a 1) (a 2) ea 1 (Or.inr rfl)
        have h2w : eval q (pderiv 2 w) = 0 := by rw [pderiv_eq_zero_of_notMem_vars hw2, map_zero]
        have h3w : eval q (pderiv 3 w) = 0 := by rw [pderiv_eq_zero_of_notMem_vars hw3, map_zero]
        simp only [Fin.sum_univ_eight, v1, h0w, h1w, h2w, h3w, map_add,
          PowerSeries.constantCoeff_C, map_mul, PowerSeries.constantCoeff_X,
          zero_mul, add_zero, mul_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        linear_combination (t * c1) * hw45_eq
      rw [h1]; simp only [map_mul]; ring
    rw [hW1e, hA0e, hgW0, hgA1'] at hkey'
    have hkey5 : PX ^ 5 * (
        (PC ((ξ 3 - ξ 0) * (ξ 4 - ξ 0) * (-t * c1 * w6')) +
          PX * (PC ((ξ 3 - ξ 0) * (ξ 4 - ξ 0)) * gw1)) *
        (PC (t ^ 2 * A1_t2 + t * (LQ0 - lamUp 4 * η0) + CQ0) + PX * gA0) -
        PX * gW0 * gA1') = 0 := by linear_combination hkey'
    have hcc := congrArg PCC ((mul_eq_zero.mp hkey5).resolve_left (pow_ne_zero 5 PowerSeries.X_ne_zero))
    simp only [map_sub, map_mul, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
      zero_mul, mul_zero, add_zero, sub_zero, map_zero] at hcc
    rw [mul_assoc, hcc, mul_zero]
  have hw6' : w6' = 0 := by
    have h3 := diff3_0_632 (f := fun t ↦
      γ' * ((ξ 3 - ξ 0) * (ξ 4 - ξ 0) * (-t * c1 * w6')) *
        (t ^ 2 * A1_t2 + t * (LQ0 - lamUp 4 * η0) + CQ0)) hup01
    have hfac : (-6 * γ' * (ξ 3 - ξ 0) * (ξ 4 - ξ 0) * c1 * A1_t2) * w6' = 0 := by
      linear_combination h3
    exact (mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hDu) hξ30) hξ40) hc1) hA1_ne)
  -- Step (2): `(up-1, up-3)` (`i = 0, j = 2`) kills `e1' = 0` via `diff4_0`!
  have hup02 : ∀ t : K,
      -(γ' ^ 2 * e1' * (ξ 0 - ξ 1)) *
        (t ^ 2 * A1_t2 + t * (LQ0 - lamUp 4 * η0) + CQ0) *
        (t ^ 2 * A3_t2 + t * (LQ2 - lamUp 4 * (η0 - η2)) + CQ2) = 0 := by
    intro t
    obtain ⟨ψt, r0, r1, r2, hroot, hAne, rψ, hψ⟩ := hmain t
    set z : Fin 11 → PowerSeries K :=
      ![PC (a 0), PC (a 1) + PX * PC t, PC (a 1), PC (a 1) + PX * PC 1, PC (a 1),
        PC (a 2) + PX * PC (ξ 0), PC (a 2) + PX * PC (ξ 1), PC (a 2) + PX * PC (ξ 2),
        PC (a 2) + PX * PC (ξ 3), PC (a 2) + PX * PC (ξ 4), PC (a 2) + PX * PC (ξ 5)]
    set y : Fin 4 → PowerSeries K :=
      ![ψt + PX ^ 2 * (PC ((t ^ 2 - t) * η0) + PX * r0),
        ψt + PX ^ 2 * (PC (t ^ 2 * η1) + PX * r1),
        ψt + PX ^ 2 * (PC ((t ^ 2 - t) * η2) + PX * r2), PC ea]
    have hcross := family_cross_dom hR hG hroot hAne 0 2
    have hupA : ∀ m, aeval (upPtY z y m 1) R - aeval (upPtY z y m 0) R =
        aeval (upPtY z y m 0) (pderiv 7 R) := fun m ↦ by
      have h := t631_slope hR (upPtY z y m 0); rwa [upPtY_update, upPtY_update] at h
    rw [hupA 0, hupA 2] at hcross
    have hWm : ∀ m : Fin 4,
        aeval (upPtY z y m 0) γ * aeval (upPtY z y m 0) R -
          aeval (upPtY z y m 0) (pderiv 7 R) * aeval (upPtY z y m 0) δ =
        aeval (upPtY z y m 0) ((X 2 - X 1) * (X 3 - X 1) * w) := fun m ↦ by
      have h := congrArg (aeval (upPtY z y m 0)) hW; simpa [upPtY, hγdef, hδdef] using h
    set γ0 := aeval (upPtY z y 0 0) γ; set δ0 := aeval (upPtY z y 0 0) δ
    set γ2 := aeval (upPtY z y 2 0) γ; set δ2 := aeval (upPtY z y 2 0) δ
    set A0 := aeval (upPtY z y 0 0) (pderiv 7 R); set A2 := aeval (upPtY z y 2 0) (pderiv 7 R)
    set W0 := aeval (upPtY z y 0 0) ((X 2 - X 1) * (X 3 - X 1) * w)
    set W2 := aeval (upPtY z y 2 0) ((X 2 - X 1) * (X 3 - X 1) * w)
    have hkey : (δ0 * γ2 - δ2 * γ0) * A0 * A2 = (γ0 * W2) * A0 - (γ2 * W0) * A2 := by
      linear_combination γ0 * γ2 * hcross - (γ2 * A2) * hWm 0 + (γ0 * A0) * hWm 2
    set v0 : Fin 8 → K := fun k ↦ t * u0 k + v0_0 k
    set v2 : Fin 8 → K := fun k ↦ t * u2 k + v2_0 k
    set w0 : Fin 8 → PowerSeries K := ![0, 0, 0, 0,
      rψ + PC ((t ^ 2 - t) * η0) + PX * r0,
      rψ + PC (t ^ 2 * η1) + PX * r1,
      rψ + PC ((t ^ 2 - t) * η2) + PX * r2, 0]
    set w2 : Fin 8 → PowerSeries K := ![0, 0, 0, 0,
      rψ + PC ((t ^ 2 - t) * η0) + PX * r0,
      rψ + PC ((t ^ 2 - t) * η2) + PX * r2, 0, 0]
    have hpt0 : upPtY z y 0 0 = fun k ↦ PC (q k) + PX * (PC (v0 k) + PX * w0 k) := by
      funext k; fin_cases k <;>
        simp [upPtY, upIdx, upperLow, z, y, hψ, hq, O2MainConditional.loPt, v0, u0, v0_0, w0] <;> ring
    have hpt2 : upPtY z y 2 0 = fun k ↦ PC (q k) + PX * (PC (v2 k) + PX * w2 k) := by
      funext k; fin_cases k <;>
        simp [upPtY, upIdx, upperLow, z, y, hψ, hq, O2MainConditional.loPt, v2, u2, v2_0, w2] <;> ring
    obtain ⟨gA0, hgA0⟩ := aeval_ps_second (pderiv 7 R) q v0 w0 hup0
    obtain ⟨gA2, hgA2⟩ := aeval_ps_second (pderiv 7 R) q v2 w2 hup0
    have hA0e : A0 = PX ^ 2 * (PC (t ^ 2 * A1_t2 + t * (LQ0 - lamUp 4 * η0) + CQ0) + PX * gA0) := by
      rw [show A0 = aeval (upPtY z y 0 0) (pderiv 7 R) from rfl, hpt0, hgA0]
      have h1 : ∑ k, eval q (pderiv k (pderiv 7 R)) * v0 k = 0 := by
        simp [Fin.sum_univ_eight, hup1, v0, u0, v0_0, hup0_lam, hupZ 1 (by decide),
          hupZ 2 (by decide), hupZ 3 (by decide), hupZ 6 (by decide), hup5_eq]
      have h2 : ∑ k, eval q (pderiv k (pderiv 7 R)) * PCC (w0 k) =
          lamUp 4 * ((t ^ 2 - t) * η0 - t ^ 2 * η1) := by
        simp [Fin.sum_univ_eight, hup1, w0, hupZ 6 (by decide), hup5_eq]; ring
      rw [h1, h2, hQ0_ev t, map_zero, mul_zero, zero_add]
      have hsc : lamUp 4 * ((t ^ 2 - t) * η0 - t ^ 2 * η1) + (t ^ 2 * K0 + t * LQ0 + CQ0) =
          t ^ 2 * A1_t2 + t * (LQ0 - lamUp 4 * η0) + CQ0 := by simp [A1_t2]; ring
      rw [hsc]; ring
    have hA2e : A2 = PX ^ 2 * (PC (t ^ 2 * A3_t2 + t * (LQ2 - lamUp 4 * (η0 - η2)) + CQ2) + PX * gA2) := by
      rw [show A2 = aeval (upPtY z y 2 0) (pderiv 7 R) from rfl, hpt2, hgA2]
      have h1 : ∑ k, eval q (pderiv k (pderiv 7 R)) * v2 k = 0 := by
        simp [Fin.sum_univ_eight, hup1, v2, u2, v2_0, hup0_lam, hupZ 1 (by decide),
          hupZ 2 (by decide), hupZ 3 (by decide), hupZ 6 (by decide), hup5_eq]
      have h2 : ∑ k, eval q (pderiv k (pderiv 7 R)) * PCC (w2 k) =
          lamUp 4 * ((t ^ 2 - t) * η0 - (t ^ 2 - t) * η2) := by
        simp [Fin.sum_univ_eight, hup1, w2, hupZ 6 (by decide), hup5_eq]; ring
      rw [h1, h2, hQ2_ev t, map_zero, mul_zero, zero_add]
      have hsc : lamUp 4 * ((t ^ 2 - t) * η0 - (t ^ 2 - t) * η2) + (t ^ 2 * K2 + t * LQ2 + CQ2) =
          t ^ 2 * A3_t2 + t * (LQ2 - lamUp 4 * (η0 - η2)) + CQ2 := by simp [A3_t2]; ring
      rw [hsc]; ring
    obtain ⟨gw0, hgw0⟩ := aeval_ps_first w q (fun k ↦ PC (v0 k) + PX * w0 k)
    obtain ⟨gw2, hgw2⟩ := aeval_ps_first w q (fun k ↦ PC (v2 k) + PX * w2 k)
    have hW0e : ∃ gW0 : PowerSeries K, W0 = PX ^ 4 * gW0 := by
      have hprod : aeval (upPtY z y 0 0) (((X 2 - X 1) * (X 3 - X 1)) : MvPolynomial (Fin 8) K) =
          PX ^ 2 * PC ((ξ 1 - ξ 0) * (ξ 2 - ξ 0)) := by simp [upPtY, upIdx, z]; ring
      refine ⟨PC ((ξ 1 - ξ 0) * (ξ 2 - ξ 0)) * gw0, ?_⟩
      rw [show W0 = aeval (upPtY z y 0 0) (((X 2 - X 1) * (X 3 - X 1)) : MvPolynomial (Fin 8) K) * aeval (upPtY z y 0 0) w by
        simp [W0], hprod, hpt0, hgw0, hw_diag (a 1) (a 2) ea, map_zero, zero_add]
      have h1 : ∑ k, eval q (pderiv k w) * PCC (PC (v0 k) + PX * w0 k) = 0 := by
        have h0w : eval q (pderiv 0 w) = 0 := hw_d01 (a 1) (a 2) ea 0 (Or.inl rfl)
        have h1w : eval q (pderiv 1 w) = 0 := hw_d01 (a 1) (a 2) ea 1 (Or.inr rfl)
        have h2w : eval q (pderiv 2 w) = 0 := by rw [pderiv_eq_zero_of_notMem_vars hw2, map_zero]
        have h3w : eval q (pderiv 3 w) = 0 := by rw [pderiv_eq_zero_of_notMem_vars hw3, map_zero]
        have hs : eval q (pderiv 4 w) + eval q (pderiv 5 w) + eval q (pderiv 6 w) = 0 := hw_sum456 (a 1) (a 2) ea
        simp only [Fin.sum_univ_eight, v0, u0, v0_0, h0w, h1w, h2w, h3w, map_add,
          PowerSeries.constantCoeff_C, map_mul, PowerSeries.constantCoeff_X,
          zero_mul, add_zero, mul_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        linear_combination (t * c1) * hs
      rw [h1, map_zero, zero_add]; ring
    have hW2e : ∃ gW2 : PowerSeries K, W2 = PX ^ 4 * gW2 := by
      have hprod : aeval (upPtY z y 2 0) (((X 2 - X 1) * (X 3 - X 1)) : MvPolynomial (Fin 8) K) =
          PX ^ 2 * PC ((ξ 3 - ξ 1) * (ξ 5 - ξ 1)) := by simp [upPtY, upIdx, z]; ring
      refine ⟨PC ((ξ 3 - ξ 1) * (ξ 5 - ξ 1)) * gw2, ?_⟩
      rw [show W2 = aeval (upPtY z y 2 0) (((X 2 - X 1) * (X 3 - X 1)) : MvPolynomial (Fin 8) K) * aeval (upPtY z y 2 0) w by
        simp [W2], hprod, hpt2, hgw2, hw_diag (a 1) (a 2) ea, map_zero, zero_add]
      have h1 : ∑ k, eval q (pderiv k w) * PCC (PC (v2 k) + PX * w2 k) = 0 := by
        have h0w : eval q (pderiv 0 w) = 0 := hw_d01 (a 1) (a 2) ea 0 (Or.inl rfl)
        have h1w : eval q (pderiv 1 w) = 0 := hw_d01 (a 1) (a 2) ea 1 (Or.inr rfl)
        have h2w : eval q (pderiv 2 w) = 0 := by rw [pderiv_eq_zero_of_notMem_vars hw2, map_zero]
        have h3w : eval q (pderiv 3 w) = 0 := by rw [pderiv_eq_zero_of_notMem_vars hw3, map_zero]
        simp only [Fin.sum_univ_eight, v2, u2, v2_0, h0w, h1w, h2w, h3w, map_add,
          PowerSeries.constantCoeff_C, map_mul, PowerSeries.constantCoeff_X,
          zero_mul, add_zero, mul_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        rw [hw6', neg_zero] at hw45_eq
        linear_combination (t * c1) * hw45_eq
      rw [h1, map_zero, zero_add]; ring
    obtain ⟨gW0, hgW0⟩ := hW0e
    obtain ⟨gW2, hgW2⟩ := hW2e
    obtain ⟨gγ0, hgγ0⟩ := aeval_ps_first γ q (fun k ↦ PC (v0 k) + PX * w0 k)
    obtain ⟨gδ0, hgδ0⟩ := aeval_ps_first δ q (fun k ↦ PC (v0 k) + PX * w0 k)
    obtain ⟨gγ2, hgγ2⟩ := aeval_ps_first γ q (fun k ↦ PC (v2 k) + PX * w2 k)
    obtain ⟨gδ2, hgδ2⟩ := aeval_ps_first δ q (fun k ↦ PC (v2 k) + PX * w2 k)
    have hγ0e : γ0 = PC γ' + PX * (PC (eval a' (pderiv 1 E.eD) * ξ 0) + PX * gγ0) := by
      rw [show γ0 = aeval (upPtY z y 0 0) γ from rfl, hpt0, hgγ0, hγdef, hq]
      have hev : eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb1 E.eD) = γ' := by
        simpa [γ', ha', ExitData.upA] using eval_loPt_rename_emb1 a' 0 E.eD
      rw [hev]; congr 3; rw [Fin.sum_univ_eight]
      simp [pderiv_rename_emb1 d0 d2, v0, u0, v0_0,
        show eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb1 (pderiv 1 E.eD)) =
          eval a' (pderiv 1 E.eD) by simpa [ha', ExitData.upA] using eval_loPt_rename_emb1 a' 0 (pderiv 1 E.eD)]
    have hδ0e : δ0 = PC (eval a' E.eN) + PX * (PC (eval a' (pderiv 1 E.eN) * ξ 0) + PX * gδ0) := by
      rw [show δ0 = aeval (upPtY z y 0 0) δ from rfl, hpt0, hgδ0, hδdef, hq]
      have hev : eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb1 E.eN) = eval a' E.eN := by
        simpa [ha', ExitData.upA] using eval_loPt_rename_emb1 a' 0 E.eN
      rw [hev]; congr 3; rw [Fin.sum_univ_eight]
      simp [pderiv_rename_emb1 n0 n2, v0, u0, v0_0,
        show eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb1 (pderiv 1 E.eN)) =
          eval a' (pderiv 1 E.eN) by simpa [ha', ExitData.upA] using eval_loPt_rename_emb1 a' 0 (pderiv 1 E.eN)]
    have hγ2e : γ2 = PC γ' + PX * (PC (eval a' (pderiv 1 E.eD) * ξ 1) + PX * gγ2) := by
      rw [show γ2 = aeval (upPtY z y 2 0) γ from rfl, hpt2, hgγ2, hγdef, hq]
      have hev : eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb1 E.eD) = γ' := by
        simpa [γ', ha', ExitData.upA] using eval_loPt_rename_emb1 a' 0 E.eD
      rw [hev]; congr 3; rw [Fin.sum_univ_eight]
      simp [pderiv_rename_emb1 d0 d2, v2, u2, v2_0,
        show eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb1 (pderiv 1 E.eD)) =
          eval a' (pderiv 1 E.eD) by simpa [ha', ExitData.upA] using eval_loPt_rename_emb1 a' 0 (pderiv 1 E.eD)]
    have hδ2e : δ2 = PC (eval a' E.eN) + PX * (PC (eval a' (pderiv 1 E.eN) * ξ 1) + PX * gδ2) := by
      rw [show δ2 = aeval (upPtY z y 2 0) δ from rfl, hpt2, hgδ2, hδdef, hq]
      have hev : eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb1 E.eN) = eval a' E.eN := by
        simpa [ha', ExitData.upA] using eval_loPt_rename_emb1 a' 0 E.eN
      rw [hev]; congr 3; rw [Fin.sum_univ_eight]
      simp [pderiv_rename_emb1 n0 n2, v2, u2, v2_0,
        show eval (O2MainConditional.loPt (a 1) (a 2) ea 0) (rename emb1 (pderiv 1 E.eN)) =
          eval a' (pderiv 1 E.eN) by simpa [ha', ExitData.upA] using eval_loPt_rename_emb1 a' 0 (pderiv 1 E.eN)]
    have hdet : ∃ gd : PowerSeries K, δ0 * γ2 - δ2 * γ0 =
        PX * (PC (-(γ' ^ 2 * e1' * (ξ 0 - ξ 1))) + PX * gd) := by
      have hwr1 : eval a' (pderiv 1 E.eN) * γ' - eval a' E.eN * eval a' (pderiv 1 E.eD) = -(γ' ^ 2 * e1') := by
        have hDu' : eval a' E.eD ≠ 0 := hDu
        rw [show e1' = E.exitGrad a' 1 from rfl, ExitData.exitGrad, ExitData.exitAt]
        simp only [γ']; field_simp [hDu']; ring
      refine ⟨(PC (eval a' (pderiv 1 E.eN) * ξ 0) + PX * gδ0) * (PC (eval a' (pderiv 1 E.eD) * ξ 1) + PX * gγ2) -
          (PC (eval a' (pderiv 1 E.eN) * ξ 1) + PX * gδ2) * (PC (eval a' (pderiv 1 E.eD) * ξ 0) + PX * gγ0) +
          PC γ' * gδ0 + PC (eval a' E.eN) * gγ2 - PC γ' * gδ2 - PC (eval a' E.eN) * gγ0, ?_⟩
      rw [hγ0e, hδ0e, hγ2e, hδ2e]
      have h0eq : (PC ((eval a' (pderiv 1 E.eN) * γ' - eval a' E.eN * eval a' (pderiv 1 E.eD)) * (ξ 0 - ξ 1)) :
          PowerSeries K) = PC (-(γ' ^ 2 * e1' * (ξ 0 - ξ 1))) := by rw [hwr1]; congr 1; ring
      rw [← h0eq]; simp only [map_sub, map_mul, map_add]; ring
    obtain ⟨gd, hgd⟩ := hdet
    rw [hgd, hA0e, hA2e, hgW0, hgW2] at hkey
    have hkey5 : PX ^ 5 * (
        (PC (-(γ' ^ 2 * e1' * (ξ 0 - ξ 1))) + PX * gd) *
          (PC (t ^ 2 * A1_t2 + t * (LQ0 - lamUp 4 * η0) + CQ0) + PX * gA0) *
          (PC (t ^ 2 * A3_t2 + t * (LQ2 - lamUp 4 * (η0 - η2)) + CQ2) + PX * gA2) -
        (γ0 * PX * gW2 * (PC (t ^ 2 * A1_t2 + t * (LQ0 - lamUp 4 * η0) + CQ0) + PX * gA0) -
          γ2 * PX * gW0 * (PC (t ^ 2 * A3_t2 + t * (LQ2 - lamUp 4 * (η0 - η2)) + CQ2) + PX * gA2))) = 0 := by
      linear_combination hkey
    have hcc := congrArg PCC ((mul_eq_zero.mp hkey5).resolve_left (pow_ne_zero 5 PowerSeries.X_ne_zero))
    simp only [map_sub, map_mul, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
      zero_mul, mul_zero, add_zero, sub_zero, map_zero] at hcc
    exact hcc
  have h4 := diff4_0_632 (f := fun t ↦
    -(γ' ^ 2 * e1' * (ξ 0 - ξ 1)) *
      (t ^ 2 * A1_t2 + t * (LQ0 - lamUp 4 * η0) + CQ0) *
      (t ^ 2 * A3_t2 + t * (LQ2 - lamUp 4 * (η0 - η2)) + CQ2)) hup02
  have hfac : (-24 * γ' ^ 2 * (ξ 0 - ξ 1) * A1_t2 * A3_t2) * e1' = 0 := by linear_combination h4
  exact (mul_eq_zero.mp hfac).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hDu)) hξ01) hA1_ne) hA3_ne)

private theorem exitGrad_eq_epsP {R : MvPolynomial (Fin 8) K} (E : ExitData R) (a : Fin 3 → K)
    (ha : eval a E.eD ≠ 0) (i : Fin 3) :
    E.exitGrad a i = eval a (E.epsP i) / (eval a E.eD) ^ 2 := by
  simp only [ExitData.exitGrad, ExitData.exitAt, ExitData.epsP, map_sub, map_mul]
  field_simp [ha]; ring

/-- Primary branch of `Prop63_2Sing`: classes `(1, 1236)` and `(16, 1236)` give `LinFactor R {1}`. -/
private theorem prop63_2Sing_1 (R : MvPolynomial (Fin 8) K) (E : ExitData R) (hS : S16Setting R E)
    (hLow : LowLin R E) (h563 : ¬ L563Hyp R E)
    (h631 : ∀ s ∈ ({4, 5, 6} : Finset (Fin 8)), ¬ T631Hyp R E s)
    (hU : E.ZUpEq {1, 2, 3, 6}) (hL : E.ZLoEq {1} ∨ E.ZLoEq {1, 6}) :
    LinFactor R {1} := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hD := hS.eD; have hR := hS.ma; have hα := hS.ord.1
  have hLo1 : E.ZLo 1 := by
    rcases hL with h | h <;> exact (h 1 (by decide)).mpr (by decide)
  have hLo2 : ¬ E.ZLo 2 := by
    intro h2; rcases hL with h | h <;> (have := (h 2 (by decide)).mp h2; revert this; decide)
  have hLo3 : ¬ E.ZLo 3 := by
    intro h3; rcases hL with h | h <;> (have := (h 3 (by decide)).mp h3; revert this; decide)
  have hLo4 : ¬ E.ZLo 4 := by
    intro h4; rcases hL with h | h <;> (have := (h 4 (by decide)).mp h4; revert this; decide)
  have hLo5 : ¬ E.ZLo 5 := by
    intro h5; rcases hL with h | h <;> (have := (h 5 (by decide)).mp h5; revert this; decide)
  have hUp2 : E.ZUp 2 := (hU 2 (by decide)).mpr (by decide)
  have hUp4 : ¬ E.ZUp 4 := fun h4 ↦ by have := (hU 4 (by decide)).mp h4; revert this; decide
  -- 1. `∂₀ eN = ∂₀ eD = 0` from `2 ∈ Z_up \ Z_lo`
  obtain ⟨n0, d0⟩ := pderiv0_eq_zero_of_zup_zLo E hD hLo2 hUp2
  have w0 : E.epsP 0 = 0 := by simp [ExitData.epsP, n0, d0]
  -- 2. Generic point with `v = 0` (`X₁`), `s = 2` (`X₆`)
  have hv : ∀ k : Fin 3, k ≠ 0 → E.lam (![1, 2, 3] k) ≠ 0 := fun k hk ↦ by
    fin_cases k
    · exact absurd rfl hk
    · exact hLo2
    · exact hLo3
  have hs : ∀ k : Fin 3, k ≠ 2 → E.lam (![4, 5, 6] k) ≠ 0 := fun k hk ↦ by
    fin_cases k
    · exact hLo4
    · exact hLo5
    · exact absurd rfl hk
  obtain ⟨g, hg, hgen⟩ := genPt hR hα hS.notC E hD hLow 0 2 hv hs
  -- 3. `ε₁ ≢ 0` (otherwise `L563Hyp` or `T631Hyp 6`)
  have w1_ne : E.epsP 1 ≠ 0 := by
    intro w1
    by_cases w2 : E.epsP 2 = 0
    · apply h563
      refine ⟨g, hg, fun a ha ↦ ?_⟩
      obtain ⟨hDa, -, -, -, hLa, -⟩ := hgen a ha
      have e1 : E.exitGrad a 1 = 0 := by rw [exitGrad_eq_epsP E a hDa, w1, map_zero, zero_div]
      have e2 : E.exitGrad a 2 = 0 := by rw [exitGrad_eq_epsP E a hDa, w2, map_zero, zero_div]
      exact ⟨e1, e2, by rw [hLa]; exact linRule_eq_bRule_zero _ _ 0 2 e1 e2⟩
    · apply h631 6 (by decide)
      have wr1 : pderiv 1 E.eN * E.eD - E.eN * pderiv 1 E.eD = 0 := by
        have : E.eN * pderiv 1 E.eD - E.eD * pderiv 1 E.eN = 0 := w1; linear_combination -this
      obtain ⟨n1, d1⟩ := pderiv_eq_zero_of_wr E.cop wr1
      refine ⟨n0, d0, n1, d1, fun h ↦ w2 (by simp only [ExitData.epsP]; linear_combination -h),
        g, hg, fun a ha ↦ ?_⟩
      obtain ⟨hDa, -, -, -, hLa, -⟩ := hgen a ha
      have e0 : E.exitGrad a 0 = 0 := by rw [exitGrad_eq_epsP E a hDa, w0, map_zero, zero_div]
      have e1 : E.exitGrad a 1 = 0 := by rw [exitGrad_eq_epsP E a hDa, w1, map_zero, zero_div]
      rw [hLa, e0, e1]; exact linRule_eq_slot _ 0 2 _
  -- 4. `ε₂ ≡ 0` (`∂₂ eN = ∂₂ eD = 0`)
  have w2 : E.epsP 2 = 0 := by
    by_contra w2_ne
    -- At generic `a` with `eval a (g * E.epsP 1 * E.epsP 2) ≠ 0`, `sing_v1` fails (since `l' 0 = l' 1 = 0`, `l' 2 ≠ 0`, `e2 ≠ 0`),
    -- so faces 2 and 3 are regular, giving `ε'₀ = ε'₁ = 0` ⇒ `e = φ(a₂)` by Lemma 56.5, contradicting `w1_ne`!
    have hup : Generic3 (fun a : Fin 3 → K ↦ E.exitGrad ![a 1, a 2, E.exitAt a] 0 = 0 ∧
        E.exitGrad ![a 1, a 2, E.exitAt a] 1 = 0) := by
      refine ⟨g * E.epsP 1 * E.epsP 2, mul_ne_zero (mul_ne_zero hg w1_ne) w2_ne, fun a ha ↦ ?_⟩
      simp only [map_mul, ne_eq, mul_eq_zero, not_or] at ha
      obtain ⟨⟨hga, hw1a⟩, hw2a⟩ := ha
      have hpt := hgen a hga
      obtain ⟨hDa, hDu, hZL, hZU, -, -⟩ := id hpt
      obtain ⟨hl, hm, -, -, hc, hc', hX⟩ := hpt.data hS hv hs
      have he1 : E.exitGrad a 1 ≠ 0 := by rw [exitGrad_eq_epsP E a hDa]; exact div_ne_zero hw1a (pow_ne_zero 2 hDa)
      have he2 : E.exitGrad a 2 ≠ 0 := by rw [exitGrad_eq_epsP E a hDa]; exact div_ne_zero hw2a (pow_ne_zero 2 hDa)
      obtain ⟨-, -, L23⟩ := lemma56_2 (E.lamAt a) (E.lamAt (E.upA a)) (E.exitGrad a 0)
        (E.exitGrad (E.upA a) 0) _ _ hl hc hc' hX
      have h0' : E.lamAt (E.upA a) 0 = 0 := by simpa [lam6] using (hZU 0).mp ((hU 1 (by decide)).mpr (by decide))
      have h1' : E.lamAt (E.upA a) 1 = 0 := by simpa [lam6] using (hZU 1).mp ((hU 2 (by decide)).mpr (by decide))
      have h2' : E.lamAt (E.upA a) 2 ≠ 0 := fun h0 ↦ hUp4 ((hZU 3).mpr (by simpa [lam6] using h0))
      have hreg : ∀ i : Fin 4, i = 2 ∨ i = 3 →
          upperAV2 (tab (linRule (E.lamAt a) (E.exitGrad a 0) (cvec 0 2 (E.exitGrad a 1) (E.exitGrad a 2))))
            (tab (linRule (E.lamAt (E.upA a)) (E.exitGrad (E.upA a) 0)
              (cvec 0 2 (E.exitGrad (E.upA a) 1) (E.exitGrad (E.upA a) 2)))) i ≠ 0 := by
        intro i hi
        have hne : ¬ ∀ k, upDv (E.lamAt (E.upA a)) (E.exitGrad a 0)
            (cvec 0 2 (E.exitGrad a 1) (E.exitGrad a 2)) i (Pi.single k 1) = 0 := by
          intro hsing
          obtain ⟨-, h3⟩ := sing_v1 (by simpa [cvec] using he1) (by simp [cvec]) (by simp [cvec]) h0' hi hsing
          simp only [h0', h1', neg_zero, sub_zero, cvec, Matrix.cons_val] at h3
          exact mul_ne_zero h2' he2 h3.symm
        push Not at hne
        obtain ⟨k, hk⟩ := hne
        exact upperAV2_ne_zero_of_upDv hl hc hc' i _ hk
      obtain ⟨e0', e1', -⟩ := L23 (hreg 2 (Or.inl rfl)) (hreg 3 (Or.inr rfl))
      exact ⟨by simpa [ExitData.upA, cvec] using e0', by simpa [ExitData.upA, cvec] using e1'⟩
    obtain ⟨-, -, n1, d1⟩ := lemma56_5 R E hD hup
    exact w1_ne (by simp [ExitData.epsP, n1, d1])
  have wr2 : pderiv 2 E.eN * E.eD - E.eN * pderiv 2 E.eD = 0 := by
    have : E.eN * pderiv 2 E.eD - E.eD * pderiv 2 E.eN = 0 := w2; linear_combination -this
  obtain ⟨n2, d2⟩ := pderiv_eq_zero_of_wr E.cop wr2
  -- 5. Build `W = (X₂ − X₁)(X₃ − X₁) · w`
  set γ := rename emb1 E.eD with hγdef
  set δ := rename emb1 E.eN with hδdef
  set N := γ * X 7 + δ with hNdef
  set W := γ * R - pderiv 7 R * N with hWdef
  have hγv : ∀ v : Fin 8, v ≠ 1 → v ∉ γ.vars := fun v hv1 ↦
    notMem_vars_rename_emb1 (notMem_vars_of_pderiv_eq_zero d0) (notMem_vars_of_pderiv_eq_zero d2) hv1
  have hδv : ∀ v : Fin 8, v ≠ 1 → v ∉ δ.vars := fun v hv1 ↦
    notMem_vars_rename_emb1 (notMem_vars_of_pderiv_eq_zero n0) (notMem_vars_of_pderiv_eq_zero n2) hv1
  have hA : ∀ v, Aff v R := fun v ↦ aff_of_degreeOf_le (hR v)
  obtain ⟨hRe, hA7⟩ := (hA 7).eq
  have hWe : W = γ * (R - X 7 * pderiv 7 R) - δ * pderiv 7 R := by rw [hWdef, hNdef]; ring
  have hB7 : (7 : Fin 8) ∉ (R - X 7 * pderiv 7 R).vars := by
    rw [show R - X 7 * pderiv 7 R = zs 7 R by linear_combination hRe]; exact notMem_vars_zs_self 7 R
  have hW7 : (7 : Fin 8) ∉ W.vars := by
    rw [hWe]
    exact notMem_vars_sub (notMem_vars_mul' (hγv 7 (by decide)) hB7) (notMem_vars_mul' (hδv 7 (by decide)) hA7)
  have hWaff : ∀ v : Fin 8, v ≠ 1 → v ≠ 7 → Aff v W := fun v hv1 hv7 ↦ by
    rw [hWe]
    exact aff_sub (aff_mul_free (hγv v hv1) (by
        rw [show R - X 7 * pderiv 7 R = zs 7 R by linear_combination hRe]; exact aff_zs hv7.symm (hA v)))
      (aff_mul_free (hδv v hv1) (aff_pderiv 7 (hA v)))
  have hg' : g * E.eD ≠ 0 := mul_ne_zero hg hD
  have hjet : ∀ a, eval a (g * E.eD) ≠ 0 →
      eval (O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a)) W = 0 ∧
      (∀ k, eval (O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a)) (pderiv k W) = 0) ∧
      (∀ k l, eval (O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a)) (pderiv l (pderiv k W)) = 0) := by
    intro a ha; rw [map_mul] at ha
    have hga := left_ne_zero_of_mul ha; have hDa := right_ne_zero_of_mul ha
    obtain ⟨-, -, -, -, hLa, -⟩ := hgen a hga
    have e0 : E.exitGrad a 0 = 0 := by rw [exitGrad_eq_epsP E a hDa, w0, map_zero, zero_div]
    have e2 : E.exitGrad a 2 = 0 := by rw [exitGrad_eq_epsP E a hDa, w2, map_zero, zero_div]
    have hlow : lowJet R E a = lamLin (E.lamAt a) * (X 7 - C (E.exitGrad a 1) * X 1) := by
      rw [hLa, e0, e2]; simp [linRule, linL56, cvec]
    exact eval_jet_of_shift_mem (shift_W1_mem hR hα E d0 n0 d2 n2 a hDa hlow)
  have hlev : ∀ F : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ F.vars →
      (∀ a, eval a (g * E.eD) ≠ 0 → eval (O2MainConditional.loPt (a 0) (a 1) (a 2) (E.exitAt a)) F = 0) →
      tauB 2 3 1 (tauB 4 5 6 F) = 0 := by
    intro F hF7 hF
    refine tauB_tauB_eq_zero_of_rename' (i := 2) (j := 3) (c := 1) (Or.inl ⟨rfl, rfl, rfl⟩)
      (eq_zero_of_generic_level hg' (notMem_three_vars_rename_levelMap hF7)
        (fun a ↦ E.exitAt a) fun a ha ↦ ?_)
    rw [eval_rename, ← loPt_eq_zlev]; exact hF a ha
  obtain ⟨w, hw2, hw3, hw7, hw4, hw5, hw6, hwdiag, hWw⟩ :=
    wform_01 (hWaff 2 (by decide) (by decide)) (hWaff 3 (by decide) (by decide))
      (hWaff 4 (by decide) (by decide)) (hWaff 5 (by decide) (by decide))
      (hWaff 6 (by decide) (by decide)) hW7
      (hlev W hW7 fun a ha ↦ (hjet a ha).1)
      (fun k ↦ hlev _ (notMem_vars_pderiv k hW7) fun a ha ↦ (hjet a ha).2.1 k)
      (fun k l ↦ hlev _ (notMem_vars_pderiv l (notMem_vars_pderiv k hW7)) fun a ha ↦ (hjet a ha).2.2 k l)
  by_cases hw0 : w = 0
  · rw [hw0, mul_zero] at hWw
    exact linFactor1_of_W_zero hD n0 d0 n2 d2 hWw
  exfalso
  have hwd : tauB 4 5 6 (pderiv 4 w) ≠ 0 ∨ tauB 4 5 6 (pderiv 5 w) ≠ 0 := by
    by_contra hc; push Not at hc
    exact hw0 (block_zero (i := 4) (j := 5) (c := 6) (by decide) (by decide) (by decide)
      hw4 hw5 hw6 hwdiag hc.1 hc.2)
  set diag3 : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 3) K :=
    aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K) with hdiag3
  have hdiag_inj : ∀ F : MvPolynomial (Fin 8) K,
      (2 : Fin 8) ∉ F.vars → (3 : Fin 8) ∉ F.vars → (7 : Fin 8) ∉ F.vars →
      (4 : Fin 8) ∉ F.vars → (5 : Fin 8) ∉ F.vars → diag3 F = 0 → F = 0 := by
    intro F h2 h3 h7 h4 h5 h0
    have hback : aeval ![X 0, X 1, X 6] (diag3 F) = F := by
      rw [← AlgHom.comp_apply, comp_aeval]
      have := hom_congr_vars
        (f₁ := (aeval (fun v : Fin 8 ↦ aeval ![(X 0 : MvPolynomial (Fin 8) K), X 1, X 6]
          ((![X 0, X 1, X 1, X 1, X 2, X 2, X 2, 0] : Fin 8 → MvPolynomial (Fin 3) K) v))).toRingHom)
        (f₂ := RingHom.id _) (p₁ := F) (p₂ := F) (RingHom.ext fun r ↦ by simp)
        (fun i hi _ ↦ by
          fin_cases i
          · simp
          · simp
          · exact absurd hi h2
          · exact absurd hi h3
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
      · exact (loc_tauB (by decide) (by decide) (by decide)).notMem (notMem_vars_pderiv 4 hw2)
      · exact (loc_tauB (by decide) (by decide) (by decide)).notMem (notMem_vars_pderiv 4 hw3)
      · exact (loc_tauB (by decide) (by decide) (by decide)).notMem (notMem_vars_pderiv 4 hw7)
      · exact htau45 _ 4 (Or.inl rfl)
      · exact htau45 _ 5 (Or.inr rfl)
    · refine ⟨5, Or.inr rfl, fun h0 ↦ h5 (hdiag_inj _ ?_ ?_ ?_ ?_ ?_ (by rwa [hdiag_tau]))⟩
      · exact (loc_tauB (by decide) (by decide) (by decide)).notMem (notMem_vars_pderiv 5 hw2)
      · exact (loc_tauB (by decide) (by decide) (by decide)).notMem (notMem_vars_pderiv 5 hw3)
      · exact (loc_tauB (by decide) (by decide) (by decide)).notMem (notMem_vars_pderiv 5 hw7)
      · exact htau45 _ 4 (Or.inl rfl)
      · exact htau45 _ 5 (Or.inr rfl)
  have hUpProd : aeval E.upPt (E.eD * E.lam 4) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero (aeval_upPt_eD_ne_zero E hD) hUp4
  obtain ⟨gU, hgU, hgenU⟩ := exists_generic_exit E hD (E.eD * E.lam 4) hUpProd
  set W1 : MvPolynomial (Fin 3) K := pderiv 1 E.eN * E.eD - E.eN * pderiv 1 E.eD with hW1def
  have hW1_ne : W1 ≠ 0 := fun h0 ↦ w1_ne (by simp only [ExitData.epsP]; linear_combination -h0)
  set gAll : MvPolynomial (Fin 3) K := gU * E.eD * E.lam 2 * E.lam 4 * diag3 (pderiv kw w) * W1 with hgAll
  have hgAll_ne : gAll ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hgU hD) hLo2) hLo4) hkw_ne) hW1_ne
  have hW1_shift : rename (![1, 2, 0] : Fin 3 → Fin 3) W1 = 0 := by
    refine eq_zero_of_generic hgAll_ne fun a ha ↦ ?_
    simp only [hgAll, map_mul, ne_eq, mul_eq_zero, not_or] at ha
    obtain ⟨⟨⟨⟨⟨hgu, hDa⟩, hl2a⟩, hl4a⟩, hkwa⟩, hW1a⟩ := ha
    obtain ⟨_, hUpEv⟩ := hgenU a hgu
    rw [map_mul] at hUpEv
    have hDu : eval (E.upA a) E.eD ≠ 0 := left_ne_zero_of_mul hUpEv
    have hlUp4 : eval (E.upA a) (E.lam 4) ≠ 0 := right_ne_zero_of_mul hUpEv
    have hc1 : E.exitGrad a 1 ≠ 0 := exitGrad_ne_zero hDa hW1a
    have hwa : eval (O2MainConditional.loPt (a 0) (a 1) (a 2) 0) (pderiv 4 w) ≠ 0 ∨
        eval (O2MainConditional.loPt (a 0) (a 1) (a 2) 0) (pderiv 5 w) ≠ 0 := by
      have hev : eval a (diag3 (pderiv kw w)) = eval (O2MainConditional.loPt (a 0) (a 1) (a 2) 0) (pderiv kw w) := by
        rw [hdiag3, O2ConjSInfra.eval_aeval_subst]
        refine congrArg (fun f ↦ eval f (pderiv kw w)) (funext fun i ↦ ?_)
        fin_cases i <;> simp [O2MainConditional.loPt]
      rw [hev] at hkwa
      rcases hkw_mem with rfl | rfl
      · exact Or.inl hkwa
      · exact Or.inr hkwa
    have he1 := prop632_exitGrad1_up_eq_zero hR hS.ga hα hU hLo1 n0 d0 n2 d2 hw2 hw3 hw7 hwdiag hWw
      a hDa hDu hc1 hl2a hl4a hlUp4 hwa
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
  exact hW1_ne (rename_injective _ (by decide : Function.Injective (![1, 2, 0] : Fin 3 → Fin 3))
    (by rw [hW1_shift, map_zero]))

/-- **O2F-81, Proposition 63.2 (`Prop63_2Sing`)** (characteristic zero). -/
theorem prop63_2Sing : Prop63_2Sing (K := K) := by
  intro R E hS hLow h563 h631
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  refine ⟨fun ⟨hU, hL⟩ ↦ prop63_2Sing_1 R E hS hLow h563 h631 hU hL, fun ⟨hU, hL⟩ ↦ ?_⟩
  -- Mirror `(3, 1234)` / `(34, 1234)` via `σ₂ = Symmetry.gen 2`
  have hU' : E.sigma.ZUpEq {1, 2, 3, 6} := by
    intro v hv
    rw [ExitData.sigma_ZUp]
    have hv' : σ₂ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hU (σ₂ v) hv']
    revert hv; fin_cases v <;> decide
  have hL' : E.sigma.ZLoEq {1} ∨ E.sigma.ZLoEq {1, 6} := by
    rcases hL with hL | hL
    · left; intro v hv; rw [ExitData.sigma_ZLo]
      have hv' : σ₂ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hL (σ₂ v) hv']; revert hv; fin_cases v <;> decide
    · right; intro v hv; rw [ExitData.sigma_ZLo]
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
  have hfac := prop63_2Sing_1 (rename σ₂ R) E.sigma hS.sigma (LowLin.sigma hS hLow) h563' h631' hU' hL'
  have him : ({1} : Finset (Fin 8)).image σ₂ = {3} := by decide
  rw [← him]
  exact linFactor_of_sigma hfac

end Main632

end

end IntegrableSystems.CubeType.O2ConjS1
