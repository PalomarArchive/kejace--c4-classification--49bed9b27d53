module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm55Step
public import IntegrableSystems.Classification.CubeTypeO2ConjS1
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Theorem 55.1 (O2F-75)

Jet tower `docs/conjectures/o2-jet-tower.md` §55. **`thm55_1`**: over any field, `Thm55_1` holds:
in a consistent first pair with `(λ₄, λ₅) ≠ 0`, `λ′ ≠ 0` and the lower pattern neither
`λ₃ = λ₄ = 0` nor `λ₁ = λ₆ = 0`, the upper rule is trivial (`ε′ = 0`, `K′ = 0`), or `λ` divides
the lower rule.

Proof (§55): if `λ_c ∣ S_c` for some cube `c`, pulling back to the eight cube variables gives (L)
(`L_of_dvd`). Otherwise Steps 0–1 (`CubeTypeO2ConjS1Thm55Step`) apply, and
* Step 3 (`c = 123`, slot 4 of `up-1, 2, 3`) gives `n₄ = 0`;
* Step 4 (`c = 124` in `up-1, 2`, `c = 134` in `up-3, 4`, slot 5) gives `n₅ = 0`;
* Step 2 (`c = 234`, slot 6 of `up-2, 3, 4`) gives the coefficients of `X₁, X₂` in `n₆`;
* in the normal form `bRule` this is `κ′ = 0`, `ε′₂ = 0`, and `ε′₀ = ε′₁ = 0` when
  `(λ′₄, λ′₅) ≠ 0`; when `λ′₄ = λ′₅ = 0` the tops no longer involve the lower values and Step 5
  evaluates the cleared relations at four points.

Paper correction: Step 5's first case (`(λ′₄, λ′₅) ≠ 0`, via poles of `D₁`) is not needed for the
§40 normal form: `n₄ = n₅ = 0` already forces `ε′ = 0` and `K′ = 0` there. No characteristic
assumption is used (the ticket's `[CharZero K]` is not needed).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1.T55

open Function MvPolynomial
open SymmetricOctic (lowerVecVal)

set_option linter.unusedSectionVars false

noncomputable section

variable {K : Type*} [Field K] {l l' : Fin 4 → K} {e e' : Fin 3 → K} {κ κ' : Fin 2 → Fin 2 → K}

/-! ## (L) when some `λ_c` divides `S_c` -/

/-- The cube variables of cube `c` in `K[X₀..X₇]`. -/
def pmap : Fin 4 → Fin 11 → MvPolynomial (Fin 8) K :=
  ![![X 0, X 1, X 2, X 3, 0, X 4, X 5, 0, X 6, 0, 0],
    ![X 0, X 1, X 2, 0, X 3, X 4, 0, X 5, 0, X 6, 0],
    ![X 0, X 1, 0, X 2, X 3, 0, X 4, X 5, 0, 0, X 6],
    ![X 0, 0, X 1, X 2, X 3, 0, 0, 0, X 4, X 5, X 6]]

private theorem hom_D (i j : Fin 8) : (X i - X j : MvPolynomial (Fin 8) K).IsHomogeneous 1 :=
  (isHomogeneous_X K i).sub (isHomogeneous_X K j)

private theorem hom_Cm (a : K) {f : MvPolynomial (Fin 8) K} {n : ℕ} (h : f.IsHomogeneous n) :
    (C a * f).IsHomogeneous n := by
  simpa using (isHomogeneous_C (Fin 8) a).mul h

theorem hom_lin (l : Fin 4 → K) :
    (lin55 (C ∘ l) (fun k ↦ (X k : MvPolynomial (Fin 8) K))).IsHomogeneous 1 :=
  (((hom_Cm _ (hom_D 1 3)).add (hom_Cm _ (hom_D 2 3))).add (hom_Cm _ (hom_D 4 6))).add
    (hom_Cm _ (hom_D 5 6))

theorem hom_sv (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) :
    (sv55 (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) (fun k ↦ (X k : MvPolynomial (Fin 8) K))).IsHomogeneous 2 := by
  have h : sv55 (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) (fun k ↦ (X k : MvPolynomial (Fin 8) K)) =
      (C (e 0) * X 0 + C (e 1) * X 3 + C (e 2) * X 6) * lin55 (C ∘ l) (fun k ↦ X k)
        + C (e 1 * (l 0 + l 1)) * ((X 1 - X 3) * (X 2 - X 3))
        + C (e 2 * (l 2 + l 3)) * ((X 4 - X 6) * (X 5 - X 6))
        - (C (κ 0 0) * ((X 1 - X 3) * (X 4 - X 6)) + C (κ 0 1) * ((X 1 - X 3) * (X 5 - X 6))
          + C (κ 1 0) * ((X 2 - X 3) * (X 4 - X 6)) + C (κ 1 1) * ((X 2 - X 3) * (X 5 - X 6))) := by
    simp only [sv55, lin55, comp_apply, map_add, map_mul]; ring
  rw [h]
  refine ((((((hom_Cm _ (isHomogeneous_X K 0)).add (hom_Cm _ (isHomogeneous_X K 3))).add
    (hom_Cm _ (isHomogeneous_X K 6))).mul (hom_lin l)).add
    (hom_Cm _ ((hom_D 1 3).mul (hom_D 2 3)))).add (hom_Cm _ ((hom_D 4 6).mul (hom_D 5 6)))).sub ?_
  exact (((hom_Cm _ ((hom_D 1 3).mul (hom_D 4 6))).add (hom_Cm _ ((hom_D 1 3).mul (hom_D 5 6)))).add
    (hom_Cm _ ((hom_D 2 3).mul (hom_D 4 6)))).add (hom_Cm _ ((hom_D 2 3).mul (hom_D 5 6)))

/-- If `λ_c ∣ S_c` for one cube, `λ` divides the lower rule (case (L)). -/
theorem L_of_dvd (hl : l 2 ≠ 0 ∨ l 3 ≠ 0) (c : Fin 4) (h : Lp l c ∣ Sp l e κ c) :
    ∃ ℓ : MvPolynomial (Fin 8) K, ℓ.totalDegree ≤ 1 ∧
      bRule l e κ = (C (l 0) * (X 1 - X 3) + C (l 1) * (X 2 - X 3) + C (l 2) * (X 4 - X 6) +
        C (l 3) * (X 5 - X 6)) * ℓ := by
  set π : Rz K →ₐ[K] MvPolynomial (Fin 8) K := aeval (pmap c)
  set svX := sv55 (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) (fun k ↦ (X k : MvPolynomial (Fin 8) K))
  set linX := lin55 (C ∘ l) (fun k ↦ (X k : MvPolynomial (Fin 8) K))
  have hS : π (Sp l e κ c) = svX := by
    fin_cases c <;> simp [π, svX, Sp, sv55, lin55, lowerVecVal, pmap]
  have hL : π (Lp l c) = linX := by
    fin_cases c <;> simp [π, linX, Lp, lin55, lowerVecVal, pmap]
  obtain ⟨g, hg⟩ := h
  have hsv : svX = linX * π g := by rw [← hS, ← hL, hg, map_mul]
  have hlin : linX ≠ 0 := by
    intro h0
    rcases hl with h2 | h3
    · have h' := congrArg (MvPolynomial.eval (fun k ↦ if k = 4 then (1 : K) else 0)) h0
      simp [linX, lin55] at h'
      exact h2 h'
    · have h' := congrArg (MvPolynomial.eval (fun k ↦ if k = 5 then (1 : K) else 0)) h0
      simp [linX, lin55] at h'
      exact h3 h'
  refine ⟨X 7 - π g, ?_, ?_⟩
  · by_cases hg0 : π g = 0
    · rw [hg0, sub_zero, totalDegree_X]
    · have h1 : linX.totalDegree = 1 := (hom_lin l).totalDegree hlin
      have hne : svX ≠ 0 := by rw [hsv]; exact mul_ne_zero hlin hg0
      have h2 : svX.totalDegree = 2 := (hom_sv l e κ).totalDegree hne
      rw [hsv, totalDegree_mul_of_isDomain hlin hg0, h1] at h2
      calc (X 7 - π g).totalDegree ≤ max (X 7 : MvPolynomial (Fin 8) K).totalDegree (π g).totalDegree :=
            totalDegree_sub _ _
        _ ≤ 1 := by rw [totalDegree_X]; omega
  · have hb : bRule l e κ = X 7 * linX - svX := by
      simp only [bRule, svX, linX, sv55, lin55, comp_apply, map_add, map_mul]; ring
    rw [hb, hsv]
    simp only [linX, lin55, comp_apply]; ring

/-! ## Steps 2–4 -/

section Steps

variable (H : Hyp l e κ) (hl' : l' ≠ 0)
  (hrel : ∀ i j, Nz l' e' κ' (τz l e κ) i * Dz l' (τz l e κ) j =
      Nz l' e' κ' (τz l e κ) j * Dz l' (τz l e κ) i)
include H hl' hrel

/-- Step 1 at a cube `c`, slot `s`, upper cubes `i`, `i₂`, followed by `onH`. -/
private theorem stepE {c : Fin 4} {s : Fin 8} {i i₂ : Fin 4} {lin : Fin 11 → K} {k : Fin 4 → K}
    (hi : uv (τz l e κ) i s = τz l e κ c) (hi₂ : uv (τz l e κ) i₂ s = τz l e κ c)
    (hv : ∀ ρ, Kills ρ (Lp l c) → ∀ k, k ≠ s → Res ρ (uv (τz l e κ) i k) (ubar l e κ ρ i k))
    (hv₂ : ∀ ρ, Kills ρ (Lp l c) → ∀ k, k ≠ s → Res ρ (uv (τz l e κ) i₂ k) (ubar l e κ ρ i₂ k))
    (hv4 : ∀ ρ, Kills ρ (Lp l c) → ∀ k, Res ρ (uv (τz l e κ) (opp c) k) (ubar l e κ ρ (opp c) k))
    (hk : k c = 0) (heq : nn l' e' κ' (τz l e κ) i s - nn l' e' κ' (τz l e κ) i₂ s = E l e κ lin k) :
    (∀ a, k a = 0) ∧ ∃ t : K, lin = t • cf l c := by
  obtain ⟨j, hj⟩ := cf_ne H.hl c
  have hK := kills_cf (l := l) hj
  have hC := fixC_elim (cf l c) j
  have h := step1 H hl' hK hC hi hi₂ (hv _ hK) (hv₂ _ hK) (hv4 _ hK) hrel
  rw [heq] at h
  exact onH H hK hC hk h

set_option hygiene false in
/-- Discharge the regularity side conditions of `stepE`. -/
local macro "regs" : tactic => `(tactic| (
  first
  | (intro ρ hK k hk; exact res_uv H hK _ k (fun h ↦ by subst h; first | exact absurd rfl hk | simp [upLow])
      (fun h ↦ by subst h; first | exact absurd rfl hk | simp [upLow])
      (fun h ↦ by subst h; first | exact absurd rfl hk | simp [upLow]))
  | (intro ρ hK k; exact res_uv H hK _ k (fun _ ↦ by simp [upLow, opp]) (fun _ ↦ by simp [upLow, opp])
      (fun _ ↦ by simp [upLow, opp]))))

set_option hygiene false in
local macro "nneq" : tactic => `(tactic| (
  simp only [nn, E, uv, sv55, lin55, lf, Fin.sum_univ_succ, Fin.sum_univ_zero, upLow, xz, comp_apply,
    update, Matrix.cons_val, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, map_add, map_mul, map_sub, map_neg, map_zero, RingHom.comp_apply]
  simp
  ring))

/-- Step 3: `n₄ ≡ 0`. -/
theorem step3 : e' 0 * l' 2 = 0 ∧ κ' 0 0 = 0 ∧ κ' 1 0 = 0 ∧ e' 1 * l' 2 = 0 ∧
    e' 2 * (l' 2 + l' 3) = 0 ∧ e' 2 * l' 3 = 0 := by
  have h34 := H.h34; have h16 := H.h16
  simp only [lam6, Fin.isValue, Matrix.cons_val] at h34 h16
  obtain ⟨k1, t1, ht1⟩ := stepE H hl' hrel (c := 0) (s := 4) (i := 0) (i₂ := 1)
    (lin := ![0, e' 0 * l' 2, -(e' 0 * l' 2), 0, 0, 0, -κ' 1 0, e' 1 * l' 2 + κ' 0 0 + κ' 1 0,
      κ' 1 0, -(e' 1 * l' 2 + κ' 0 0 + κ' 1 0), 0])
    (k := ![0, 0, -(e' 2 * l' 3), e' 2 * l' 3])
    (by simp [uv, upLow]) (by simp [uv, upLow]) (by regs) (by regs) (by regs) (by simp) (by nneq)
  obtain ⟨k2, t2, ht2⟩ := stepE H hl' hrel (c := 0) (s := 4) (i := 1) (i₂ := 2)
    (lin := ![0, 0, e' 0 * l' 2, -(e' 0 * l' 2), 0, -κ' 0 0, κ' 0 0, 0, 0,
      e' 1 * l' 2 + κ' 0 0 + κ' 1 0, -(e' 1 * l' 2 + κ' 0 0 + κ' 1 0)])
    (k := ![0, e' 2 * (l' 2 + l' 3), -(e' 2 * (l' 2 + l' 3)), 0])
    (by simp [uv, upLow]) (by simp [uv, upLow]) (by regs) (by regs) (by regs) (by simp) (by nneq)
  have a1 := k1 2; have a2 := k2 1
  have c1 := congrFun ht1 1; have c3 := congrFun ht1 3; have c5 := congrFun ht1 5
  have c6 := congrFun ht1 6; have c7 := congrFun ht1 7
  have d1 := congrFun ht2 1; have d2 := congrFun ht2 2; have d5 := congrFun ht2 5
  have d8 := congrFun ht2 8; have d9 := congrFun ht2 9
  simp [cf, cubeForm, lam6] at a1 a2 c1 c3 c5 c6 c7 d1 d2 d5 d8 d9
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- Step 4: `n₅ ≡ 0`. -/
theorem step4 : e' 0 * l' 3 = 0 ∧ κ' 0 1 = 0 ∧ κ' 1 1 = 0 ∧ e' 1 * l' 3 = 0 := by
  have h34 := H.h34; have h16 := H.h16
  simp only [lam6, Fin.isValue, Matrix.cons_val] at h34 h16
  obtain ⟨k1, t1, ht1⟩ := stepE H hl' hrel (c := 1) (s := 5) (i := 0) (i₂ := 1)
    (lin := ![0, e' 0 * l' 3, -(e' 0 * l' 3), 0, 0, 0, -κ' 1 1, e' 1 * l' 3 + κ' 0 1 + κ' 1 1,
      κ' 1 1, -(e' 1 * l' 3 + κ' 0 1 + κ' 1 1), 0])
    (k := ![0, 0, -(e' 2 * l' 2), e' 2 * l' 2])
    (by simp [uv, upLow]) (by simp [uv, upLow]) (by regs) (by regs) (by regs) (by simp) (by nneq)
  obtain ⟨k2, t2, ht2⟩ := stepE H hl' hrel (c := 2) (s := 5) (i := 2) (i₂ := 3)
    (lin := ![0, 0, 0, e' 0 * l' 3, -(e' 0 * l' 3), 0, -κ' 0 1, κ' 0 1, -κ' 1 1, κ' 1 1, 0])
    (k := ![e' 2 * (l' 2 + l' 3), -(e' 2 * (l' 2 + l' 3)), 0, 0])
    (by simp [uv, upLow]) (by simp [uv, upLow]) (by regs) (by regs) (by regs) (by simp) (by nneq)
  have c1 := congrFun ht1 1; have c4 := congrFun ht1 4; have c5 := congrFun ht1 5
  have c6 := congrFun ht1 6; have c7 := congrFun ht1 7
  have d1 := congrFun ht2 1; have d6 := congrFun ht2 6; have d10 := congrFun ht2 10
  simp [cf, cubeForm, lam6] at c1 c4 c5 c6 c7 d1 d6 d10
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Step 2: the coefficients of `X₁`, `X₂` in `n₆`. -/
theorem step2 : e' 2 * l' 0 + κ' 0 0 + κ' 0 1 = 0 ∧ e' 2 * l' 1 + κ' 1 0 + κ' 1 1 = 0 := by
  have h34 := H.h34; have h16 := H.h16
  simp only [lam6, Fin.isValue, Matrix.cons_val] at h34 h16
  obtain ⟨k1, t1, ht1⟩ := stepE H hl' hrel (c := 3) (s := 6) (i := 1) (i₂ := 2)
    (lin := ![0, 0, -(e' 0 * (l' 2 + l' 3)), e' 0 * (l' 2 + l' 3), 0,
      e' 2 * l' 0 + κ' 0 0 + κ' 0 1, -(e' 2 * l' 0 + κ' 0 0 + κ' 0 1), 0, 0,
      -e' 1 * l' 2 - e' 1 * l' 3 - e' 2 * l' 0 - e' 2 * l' 1 - κ' 0 0 - κ' 0 1 - κ' 1 0 - κ' 1 1,
      -(-e' 1 * l' 2 - e' 1 * l' 3 - e' 2 * l' 0 - e' 2 * l' 1 - κ' 0 0 - κ' 0 1 - κ' 1 0 - κ' 1 1)])
    (k := ![0, -(e' 2 * l' 2), e' 2 * l' 2, 0])
    (by simp [uv, upLow]) (by simp [uv, upLow]) (by regs) (by regs) (by regs) (by simp) (by nneq)
  obtain ⟨k2, t2, ht2⟩ := stepE H hl' hrel (c := 3) (s := 6) (i := 2) (i₂ := 3)
    (lin := ![0, 0, 0, -(e' 0 * (l' 2 + l' 3)), e' 0 * (l' 2 + l' 3), 0,
      e' 2 * l' 0 + κ' 0 0 + κ' 0 1, -(e' 2 * l' 0 + κ' 0 0 + κ' 0 1),
      e' 2 * l' 1 + κ' 1 0 + κ' 1 1, -(e' 2 * l' 1 + κ' 1 0 + κ' 1 1), 0])
    (k := ![-(e' 2 * l' 3), e' 2 * l' 3, 0, 0])
    (by simp [uv, upLow]) (by simp [uv, upLow]) (by regs) (by regs) (by regs) (by simp) (by nneq)
  have c5 := congrFun ht1 5
  have d2 := congrFun ht2 2; have d8 := congrFun ht2 8; have d10 := congrFun ht2 10
  simp [cf, cubeForm, lam6] at c5 d2 d8 d10
  refine ⟨?_, ?_⟩ <;> grind

end Steps


/-! ## Step 5 (`λ′₄ = λ′₅ = 0`) -/

/-- The first four values of upper cube `j` in `K[z]`. -/
def pv (j : Fin 4) : Fin 8 → Rz K :=
  ![X ((![1, 2, 3, 4] : Fin 4 → Fin 11) j), X ((![5, 5, 6, 7] : Fin 4 → Fin 11) j),
    X ((![6, 8, 8, 9] : Fin 4 → Fin 11) j), X ((![7, 9, 10, 10] : Fin 4 → Fin 11) j), 0, 0, 0, 0]

/-- **Step 5**: with `λ′₄ = λ′₅ = 0`, `K′ = 0` and `ε′₂ = 0`, the tops are functions of the
`ξ` alone, and the cleared relations at four points give `ε′₀ = ε′₁ = 0`. -/
theorem step5 (hl' : l' ≠ 0) (h2 : l' 2 = 0) (h3 : l' 3 = 0) (hκ : κ' = 0) (he2 : e' 2 = 0)
    (hrel : ∀ i j, Nz l' e' κ' (τz l e κ) i * Dz l' (τz l e κ) j =
      Nz l' e' κ' (τz l e κ) j * Dz l' (τz l e κ) i) : e' 0 = 0 ∧ e' 1 = 0 := by
  have hN : ∀ j, Nz l' e' κ' (τz l e κ) j =
      αz (sv55 (C ∘ l') (C ∘ e') (fun a b ↦ C (κ' a b)) (pv j)) := by
    intro j; fin_cases j <;> simp [Nz, sv55, lin55, uv, pv, xz, h2, h3, he2, hκ]
  have hD : ∀ j, Dz l' (τz l e κ) j = αz (lin55 (C ∘ l') (pv j)) := by
    intro j; fin_cases j <;> simp [Dz, lin55, uv, pv, xz, h2, h3]
  have hP : ∀ j, sv55 (C ∘ l') (C ∘ e') (fun a b ↦ C (κ' a b)) (pv 0) * lin55 (C ∘ l') (pv j) =
      sv55 (C ∘ l') (C ∘ e') (fun a b ↦ C (κ' a b)) (pv j) * lin55 (C ∘ l') (pv 0) := by
    intro j
    have := hrel 0 j
    rw [hN, hN, hD, hD, ← map_mul, ← map_mul] at this
    exact IsFractionRing.injective (Rz K) (Fz K) this
  have hl01 : l' 0 ≠ 0 ∨ l' 1 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hl'; ext j; fin_cases j <;> simp [h.1, h.2, h2, h3]
  have q1 := congrArg (MvPolynomial.eval ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0]) (hP 2)
  have q2 := congrArg (MvPolynomial.eval ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1]) (hP 2)
  have q3 := congrArg (MvPolynomial.eval ![0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0]) (hP 1)
  have q4 := congrArg (MvPolynomial.eval ![0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0]) (hP 1)
  simp [sv55, lin55, pv, h2, h3, he2, hκ] at q1 q2 q3 q4
  have he1 : e' 1 = 0 := by
    rcases hl01 with h | h
    · exact q1.resolve_right h
    · exact q2.resolve_right h
  refine ⟨?_, he1⟩
  rcases hl01 with h | h
  · exact q3.resolve_right h
  · exact q4.resolve_right h

/-! ## Theorem 55.1 -/

/-- **Theorem 55.1** (O2F-75), over any field (proof). -/
theorem main : Thm55_1 (K := K) := by
  intro l l' e e' κ κ' hl hl' h34 h16 hP
  by_cases hL : ∃ c, Lp l c ∣ Sp l e κ c
  · obtain ⟨c, hc⟩ := hL
    exact Or.inr (L_of_dvd hl c hc)
  · left
    have H : Hyp l e κ := ⟨hl, h34, h16, fun c hc ↦ hL ⟨c, hc⟩⟩
    have hrel := allPairs H hl' hP
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := step3 H hl' hrel
    obtain ⟨b1, b2, b3, b4⟩ := step4 H hl' hrel
    obtain ⟨c1, c2⟩ := step2 H hl' hrel
    have hκ : κ' = 0 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [a2, a3, b2, b3]
    rw [a2, b2] at c1; rw [a3, b3] at c2
    have he2 : e' 2 = 0 := by
      by_contra hne
      apply hl'
      have z0 : l' 0 = 0 := (mul_eq_zero.mp (by linear_combination c1)).resolve_left hne
      have z1 : l' 1 = 0 := (mul_eq_zero.mp (by linear_combination c2)).resolve_left hne
      have z3 : l' 3 = 0 := (mul_eq_zero.mp a6).resolve_left hne
      have z2 : l' 2 = 0 := by
        have := (mul_eq_zero.mp a5).resolve_left hne
        rw [z3, add_zero] at this; exact this
      ext j; fin_cases j <;> simp [z0, z1, z2, z3]
    refine ⟨?_, hκ⟩
    by_cases h23 : l' 2 = 0 ∧ l' 3 = 0
    · obtain ⟨h0, h1⟩ := step5 hl' h23.1 h23.2 hκ he2 hrel
      ext j; fin_cases j <;> simp [h0, h1, he2]
    · have h0 : e' 0 = 0 := by
        by_cases h : l' 2 = 0
        · exact (mul_eq_zero.mp b1).resolve_right (fun h' ↦ h23 ⟨h, h'⟩)
        · exact (mul_eq_zero.mp a1).resolve_right h
      have h1 : e' 1 = 0 := by
        by_cases h : l' 2 = 0
        · exact (mul_eq_zero.mp b4).resolve_right (fun h' ↦ h23 ⟨h, h'⟩)
        · exact (mul_eq_zero.mp a4).resolve_right h
      ext j; fin_cases j <;> simp [h0, h1, he2]

end

end IntegrableSystems.CubeType.O2ConjS1.T55

namespace IntegrableSystems.CubeType.O2ConjS1

/-- **Theorem 55.1** (O2F-75): the first pair dichotomy (U)/(L), over any field (the ticket's
`[CharZero K]` is not needed). -/
theorem thm55_1 {K : Type*} [Field K] : Thm55_1 (K := K) := T55.main

end IntegrableSystems.CubeType.O2ConjS1
