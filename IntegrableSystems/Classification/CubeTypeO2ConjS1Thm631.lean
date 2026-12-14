module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lin56Mob
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lin2

/-!
# S1 sub-case (B): Theorem 63.1, split into named steps (O2F-80)

Jet tower `docs/conjectures/o2-jet-tower.md` §§56, 63 (Theorems 56.6, 63.1). Setting: the exit
`e = φ(a₂)` (`eN`, `eD` free of `a₀, a₁`), `s ∈ {4, 5, 6}`, the Hessian at `(a, e(a))` is
`(X₇ − φ′(a₂)X_s)·λ_a`. Put `γ = eD(X_s)`, `δ = eN(X_s)` (`rename (embS s)`), `N = γX₇ + δ`,
`W = γ·P − ∂₇P·N` (so `γP = A·N + W`, `A = ∂₇P`).

* `shift_W_mem_slot` (proved): `W` vanishes to order three at the generic point of `Φ` (the slot
  version of `shift_W_mem`).
* `wSlot_jet` (proved): the collapsed jets of `W` of order `≤ 2` vanish.
* `WSlotForm` (named, L): Lemma 56.4 in tensor form: such a `W`, of degree `≤ 1` in every slot but
  `X_s` and `≤ 2` in `X_s`, free of `X₇`, is `Π_s·w` with `w` in `X₀, …, X₃` only
  (`Π_s = (X_r − X_s)(X_t − X_s)`, `slotQuad`). Uses `lemma56_4` (`CubeTypeO2ConjS1Lin2`).
* `WSlotTower` (named, **XL**): the `ε²`/`ε³` expansion of the upper tops (§56 proof of 56.6 and §63
  proof of 63.1, through the pair tower) gives `w = 0`.
* **`thm63_1_of`** (proved, characteristic zero): `WSlotForm → WSlotTower → Thm63_1`, with
  `lemma56_5Mob` (`CubeTypeO2ConjS1Lin56Mob`) for the Möbius bound on `γ, δ`.

Not claimed: `WSlotForm`, `WSlotTower`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTower

noncomputable section

variable {K : Type*} [Field K]

local notation "M8" => idealOfVars (Fin 8) K

/-- The slots `(X₀, X₃, X_s)` of the level variables `(a₀, a₁, a₂)`. -/
def embS (s : Fin 8) : Fin 3 → Fin 8 := ![0, 3, s]

/-- `Π_s = (X_r − X_s)(X_t − X_s)`, `{r, s, t} = {4, 5, 6}`. -/
def slotQuad (s : Fin 8) : MvPolynomial (Fin 8) K :=
  if s = 4 then (X 5 - X 4) * (X 6 - X 4)
  else if s = 5 then (X 4 - X 5) * (X 6 - X 5) else (X 4 - X 6) * (X 5 - X 6)

section Slot

variable {s : Fin 8} (hs : s ∈ ({4, 5, 6} : Finset (Fin 8)))
include hs

theorem embS_injective : Function.Injective (embS s) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl <;> decide

theorem loPt_comp_embS (a : Fin 3 → K) (y : K) : loPt (a 0) (a 1) (a 2) y ∘ embS s = a := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl <;> (funext i; fin_cases i <;> rfl)

theorem eval_loPt_rename_embS (a : Fin 3 → K) (y : K) (q : MvPolynomial (Fin 3) K) :
    eval (loPt (a 0) (a 1) (a 2) y) (rename (embS s) q) = eval a q := by
  rw [eval_rename, loPt_comp_embS hs]

theorem pderiv_rename_embS (q : MvPolynomial (Fin 3) K) (h0 : pderiv 0 q = 0)
    (h1 : pderiv 1 q = 0) (u : Fin 8) :
    pderiv u (rename (embS s) q) = if u = s then rename (embS s) (pderiv 2 q) else 0 := by
  rw [pderiv_rename_sum, Fin.sum_univ_three]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl <;> fin_cases u <;> simp [embS, h0, h1]

theorem notMem_vars_rename_embS {q : MvPolynomial (Fin 3) K} (h0 : (0 : Fin 3) ∉ q.vars)
    (h1 : (1 : Fin 3) ∉ q.vars) {v : Fin 8} (hv : v ≠ s) : v ∉ (rename (embS s) q).vars := by
  intro h
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ h)
  fin_cases i
  · exact h0 hi
  · exact h1 hi
  · exact hv rfl

theorem degreeOf_rename_embS (q : MvPolynomial (Fin 3) K) :
    (rename (embS s) q).degreeOf s = q.degreeOf 2 :=
  degreeOf_rename_of_injective (embS_injective hs) 2

theorem s_ne_zero : s ≠ 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl <;> decide

theorem s_ne_seven : s ≠ 7 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl <;> decide

/-- **The jet of `W` at a point of `Φ`, slot `s`.** -/
theorem shift_W_mem_slot [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hα : TypeAlpha R) (E : ExitData R) (hD0 : pderiv 0 E.eD = 0) (hD1 : pderiv 1 E.eD = 0)
    (hN0 : pderiv 0 E.eN = 0) (hN1 : pderiv 1 E.eN = 0) (a : Fin 3 → K) (ha : eval a E.eD ≠ 0)
    (hH : homogeneousComponent 2 (trAt (loPt (a 0) (a 1) (a 2) (E.exitAt a)) R) =
      (X 7 - C (E.exitGrad a 2) * X s) * lamLin (fun i ↦ E.lamPt a (![1, 2, 4, 5] i))) :
    shiftAlg (loPt (a 0) (a 1) (a 2) (E.exitAt a))
      (rename (embS s) E.eD * R -
        pderiv 7 R * (rename (embS s) E.eD * X 7 + rename (embS s) E.eN)) ∈ M8 ^ 3 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set p := loPt (a 0) (a 1) (a 2) (E.exitAt a) with hp
  set γ := rename (embS s) E.eD with hγ
  set δ := rename (embS s) E.eN with hδ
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
    rw [map_sub, eval_zero_shiftAlg, eval_C, hγ, eval_loPt_rename_embS hs, sub_self]
  set L : MvPolynomial (Fin 8) K := ∑ u, C (eval p (pderiv u N)) * X u with hL
  have hNp : eval p N = 0 := by
    rw [hN, map_add, map_mul, hγ, hδ, eval_loPt_rename_embS hs, eval_loPt_rename_embS hs, eval_X]
    have : p 7 = E.exitAt a := rfl
    rw [this, ExitData.exitAt]
    field_simp
    ring
  have hN2' : shiftAlg p N - L ∈ M8 ^ 2 := by
    refine mem_vars_sq_of ?_ fun u ↦ ?_
    · rw [map_sub, eval_zero_shiftAlg, hNp, hL]; simp
    · rw [map_sub, pderiv_shiftAlg, hL, pderiv_linSum, map_sub, eval_zero_shiftAlg, eval_C,
        sub_self]
  have hL1 : L ∈ M8 ^ 1 := by
    rw [pow_one]
    exact Ideal.sum_mem _ fun u _ ↦ Ideal.mul_mem_left _ _ (X_mem_vars u)
  have k2 : eval a (pderiv 2 E.eD) * E.exitAt a + eval a (pderiv 2 E.eN) =
      -(eval a E.eD * E.exitGrad a 2) := by
    rw [ExitData.exitGrad]; field_simp; ring
  have hLe : L = C (eval a E.eD) * (X 7 - C (E.exitGrad a 2) * X s) := by
    have dγ := pderiv_rename_embS hs E.eD hD0 hD1
    have dδ := pderiv_rename_embS hs E.eN hN0 hN1
    have h7 : p 7 = E.exitAt a := rfl
    have s7 := s_ne_seven hs
    have hc : ∀ u, eval p (pderiv u N) =
        if u = s then -(eval a E.eD * E.exitGrad a 2) else if u = 7 then eval a E.eD else 0 := by
      intro u
      rw [hN, map_add, pderiv_mul, hγ, hδ, dγ, dδ, pderiv_X]
      by_cases hus : u = s
      · subst hus
        rw [hp]
        simp only [ite_true, map_add, map_mul, eval_loPt_rename_embS hs, Pi.single_apply,
          if_neg (Ne.symm s7), if_neg s7, map_zero, mul_zero, add_zero, eval_X]
        have e7 : loPt (a 0) (a 1) (a 2) (E.exitAt a) 7 = E.exitAt a := rfl
        rw [e7]
        linear_combination k2
      · by_cases hu7 : u = 7
        · subst hu7
          simp [hus, Pi.single_apply, hp, eval_loPt_rename_embS hs]
        · simp [hus, hu7, Pi.single_apply]
    rw [hL]
    simp_rw [hc]
    rw [Finset.sum_eq_add (s := Finset.univ) s 7 (s_ne_seven hs) ?_ (by simp) (by simp)]
    · simp only [ite_true, if_neg (s_ne_seven hs).symm, map_neg, map_mul]
      ring
    · intro b _ hb
      rw [if_neg hb.1, if_neg hb.2, map_zero, zero_mul]
  have hB7 : pderiv 7 Q2 = lamLin (fun i ↦ E.lamPt a (![1, 2, 4, 5] i)) := by
    have hB : Q2 = (X 7 - C (E.exitGrad a 2) * X s) *
        lamLin (fun i ↦ E.lamPt a (![1, 2, 4, 5] i)) := by rw [hQ2def, ← hQ, hH]
    rw [hB, pderiv_mul]
    simp [lamLin, pderiv_X, Pi.single_apply, s_ne_seven hs, (s_ne_seven hs).symm]
  have key : C (eval a E.eD) * Q2 - pderiv 7 Q2 * L = 0 := by
    rw [hLe, hB7, hQ2def, ← hQ, hH]; ring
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

/-- Coprimality is kept by `rename (embS s)` when the first entry is free of `a₀, a₁`. -/
theorem isRelPrime_rename_embS {p q : MvPolynomial (Fin 3) K} (hp : p ≠ 0) (hc : IsRelPrime p q)
    (h0 : (0 : Fin 3) ∉ p.vars) (h1 : (1 : Fin 3) ∉ p.vars) :
    IsRelPrime (rename (embS s) p) (rename (embS s) q) := by
  intro d hdp hdq
  have hp' : rename (embS s) p ≠ 0 := fun h0' ↦ hp (rename_injective _ (embS_injective hs)
    (by rw [h0', map_zero]))
  have hv : ∀ v ∈ d.vars, v = s := by
    intro v hv
    by_contra hvs
    obtain ⟨r, hr⟩ := hdp
    have hd0 : d ≠ 0 := by rintro rfl; exact hp' (by rw [hr, zero_mul])
    have hr0 : r ≠ 0 := by rintro rfl; exact hp' (by rw [hr, mul_zero])
    have e := degreeOf_mul_eq (n := v) hd0 hr0
    rw [← hr, degreeOf_eq_zero_of_notMem (notMem_vars_rename_embS hs h0 h1 hvs)] at e
    exact mem_vars_iff_degreeOf_ne_zero.mp hv (by omega)
  set ρ : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 3) K :=
    aeval fun v ↦ if v = s then X 2 else if v = 3 then X 1 else if v = 0 then X 0 else 0 with hρ
  have hρr : ∀ f, ρ (rename (embS s) f) = f := by
    intro f
    rw [hρ, aeval_rename]
    have e : ((fun v ↦ if v = s then X 2 else if v = 3 then X 1 else if v = 0 then X 0 else 0) ∘
        embS s : Fin 3 → MvPolynomial (Fin 3) K) = X := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> (funext i; fin_cases i <;> simp [embS])
    rw [e, aeval_X_left_apply]
  have hu : IsUnit (ρ d) :=
    hc (by simpa [hρr] using map_dvd ρ hdp) (by simpa [hρr] using map_dvd ρ hdq)
  have hd : rename (embS s) (ρ d) = d := by
    have := hom_congr_vars
      (f₁ := ((rename (embS s)).comp ρ : MvPolynomial (Fin 8) K →ₐ[K] _).toRingHom)
      (f₂ := RingHom.id _) (p₁ := d) (p₂ := d) (RingHom.ext fun r ↦ by simp)
      (fun i hi _ ↦ by
        obtain rfl := hv i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl <;> simp [hρ, embS]) rfl
    simpa using this
  rw [← hd]; exact hu.map _

end Slot

/-- **Lemma 56.4, tensor form** (named, size L). -/
def WSlotForm : Prop := ∀ s ∈ ({4, 5, 6} : Finset (Fin 8)), ∀ W : MvPolynomial (Fin 8) K,
  (7 : Fin 8) ∉ W.vars → (∀ v, v ≠ s → v ≠ 7 → W.degreeOf v ≤ 1) → W.degreeOf s ≤ 2 →
  tauB 1 2 3 (tauB 4 5 6 W) = 0 → (∀ k, tauB 1 2 3 (tauB 4 5 6 (pderiv k W)) = 0) →
  (∀ k l, tauB 1 2 3 (tauB 4 5 6 (pderiv l (pderiv k W))) = 0) →
  ∃ w : MvPolynomial (Fin 8) K, (∀ v : Fin 8, 3 < v → v ∉ w.vars) ∧ W = slotQuad s * w

/-- **The tower step of Theorems 56.6/63.1** (named, size **XL**): in the setting of `Thm63_1`,
if `W = γ·R − ∂₇R·N` is `Π_s·w` with `w` in `X₀, …, X₃`, then `w = 0`. The proof in the paper
expands the lower values to order `ε²` and the upper tops to order `ε²` (regular cubes, §56) or
`ε^{3−k}` (singular cubes, §63) through the pair tower. -/
def WSlotTower : Prop := ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R →
  R.vars = Finset.univ → GenericAgree (evalP R) → OrderOne R → ¬ SubC R →
  ∀ E : ExitData R, E.eD ≠ 0 → ∀ s ∈ ({4, 5, 6} : Finset (Fin 8)),
  pderiv 0 E.eN = 0 → pderiv 0 E.eD = 0 → pderiv 1 E.eN = 0 → pderiv 1 E.eD = 0 →
  pderiv 2 E.eN * E.eD - E.eN * pderiv 2 E.eD ≠ 0 →
  ¬ (∀ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), E.ZUp v) →
  Generic3 (fun a : Fin 3 → K ↦
    homogeneousComponent 2 (trAt (loPt (a 0) (a 1) (a 2) (E.exitAt a)) R) =
      (X 7 - C (E.exitGrad a 2) * X s) * lamLin (fun i ↦ E.lamPt a (![1, 2, 4, 5] i))) →
  ∀ w : MvPolynomial (Fin 8) K, (∀ v : Fin 8, 3 < v → v ∉ w.vars) →
  rename (embS s) E.eD * R - pderiv 7 R * (rename (embS s) E.eD * X 7 + rename (embS s) E.eN) =
    slotQuad s * w → w = 0

/-- **Theorem 63.1 from the two named steps** (characteristic zero). -/
theorem thm63_1_of [CharZero K] (hF : WSlotForm (K := K)) (hT : WSlotTower (K := K)) :
    Thm63_1 (K := K) := by
  intro R hR hI hv hG h1 hC E hD s hs n0 d0 n1 d1 hWr hU hgen3
  obtain ⟨g, hg, hgen⟩ := hgen3
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hα := h1.1
  have hg' : g * E.eD ≠ 0 := mul_ne_zero hg hD
  have hpt : ∀ a, eval a (g * E.eD) ≠ 0 → eval a g ≠ 0 ∧ eval a E.eD ≠ 0 := fun a ha ↦ by
    rw [map_mul] at ha; exact ⟨left_ne_zero_of_mul ha, right_ne_zero_of_mul ha⟩
  obtain ⟨mobN, mobD⟩ := lemma56_5Mob R hR h1 hC E hD n0 d0 n1 d1
  set γ := rename (embS s) E.eD with hγ
  set δ := rename (embS s) E.eN with hδ
  set N := γ * X 7 + δ with hN
  set W := γ * R - pderiv 7 R * N with hW
  have hγv : ∀ v : Fin 8, v ≠ s → v ∉ γ.vars := fun v hv ↦
    notMem_vars_rename_embS hs (notMem_vars_of_pderiv_eq_zero d0)
      (notMem_vars_of_pderiv_eq_zero d1) hv
  have hδv : ∀ v : Fin 8, v ≠ s → v ∉ δ.vars := fun v hv ↦
    notMem_vars_rename_embS hs (notMem_vars_of_pderiv_eq_zero n0)
      (notMem_vars_of_pderiv_eq_zero n1) hv
  have hA : ∀ v, Aff v R := fun v ↦ aff_of_degreeOf_le (hR v)
  obtain ⟨hRe, hA7⟩ := (hA 7).eq
  have hWe : W = γ * (R - X 7 * pderiv 7 R) - δ * pderiv 7 R := by rw [hW, hN]; ring
  have hB7 : (7 : Fin 8) ∉ (R - X 7 * pderiv 7 R).vars := by
    rw [show R - X 7 * pderiv 7 R = zs 7 R by linear_combination hRe]
    exact notMem_vars_zs_self 7 R
  have s7 := s_ne_seven hs
  have hW7 : (7 : Fin 8) ∉ W.vars := by
    rw [hWe]
    exact notMem_vars_sub (notMem_vars_mul' (hγv 7 (Ne.symm s7)) hB7)
      (notMem_vars_mul' (hδv 7 (Ne.symm s7)) hA7)
  -- degrees
  have hBz : R - X 7 * pderiv 7 R = zs 7 R := by linear_combination hRe
  have dA : ∀ v, (pderiv 7 R).degreeOf v ≤ 1 := fun v ↦ (aff_pderiv 7 (hA v)).degreeOf_le
  have dB : ∀ v, (R - X 7 * pderiv 7 R).degreeOf v ≤ 1 := fun v ↦ by
    by_cases hv7 : v = 7
    · subst hv7; rw [degreeOf_eq_zero_of_notMem hB7]; omega
    · rw [hBz]; exact (aff_zs (Ne.symm hv7) (hA v)).degreeOf_le
  have dγ : ∀ v, γ.degreeOf v ≤ if v = s then 1 else 0 := fun v ↦ by
    split_ifs with hvs
    · subst hvs; rw [hγ, degreeOf_rename_embS hs]; exact mobD
    · rw [degreeOf_eq_zero_of_notMem (hγv v hvs)]
  have dδ : ∀ v, δ.degreeOf v ≤ if v = s then 1 else 0 := fun v ↦ by
    split_ifs with hvs
    · subst hvs; rw [hδ, degreeOf_rename_embS hs]; exact mobN
    · rw [degreeOf_eq_zero_of_notMem (hδv v hvs)]
  have dW : ∀ v, W.degreeOf v ≤ (if v = s then 1 else 0) + 1 := fun v ↦ by
    rw [hWe]
    refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
    · exact (degreeOf_mul_le v _ _).trans (add_le_add (dγ v) (dB v))
    · exact (degreeOf_mul_le v _ _).trans (add_le_add (dδ v) (dA v))
  -- jets
  have hjet : ∀ a, eval a (g * E.eD) ≠ 0 →
      eval (loPt (a 0) (a 1) (a 2) (E.exitAt a)) W = 0 ∧
      (∀ k, eval (loPt (a 0) (a 1) (a 2) (E.exitAt a)) (pderiv k W) = 0) ∧
      ∀ k l, eval (loPt (a 0) (a 1) (a 2) (E.exitAt a)) (pderiv l (pderiv k W)) = 0 := by
    intro a ha
    obtain ⟨hga, hDa⟩ := hpt a ha
    exact eval_jet_of_shift_mem (shift_W_mem_slot hs hR hα E d0 d1 n0 n1 a hDa (hgen a hga))
  have hlev : ∀ F : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ F.vars →
      (∀ a, eval a (g * E.eD) ≠ 0 → eval (loPt (a 0) (a 1) (a 2) (E.exitAt a)) F = 0) →
      tauB 1 2 3 (tauB 4 5 6 F) = 0 := by
    intro F hF7 hF
    refine tauB_tauB_eq_zero_of_rename
      (eq_zero_of_generic_level hg' (notMem_three_vars_rename_levelMap hF7) E.exitAt
        fun a ha ↦ ?_)
    rw [eval_rename, ← loPt_eq_zlev]
    exact hF a ha
  obtain ⟨w, hw, hWq⟩ := hF s hs W hW7
    (fun v hvs _ ↦ by simpa [hvs] using dW v) (by simpa using dW s)
    (hlev W hW7 fun a ha ↦ (hjet a ha).1)
    (fun k ↦ hlev _ (notMem_vars_pderiv k hW7) fun a ha ↦ (hjet a ha).2.1 k)
    (fun k l ↦ hlev _ (notMem_vars_pderiv l (notMem_vars_pderiv k hW7))
      fun a ha ↦ (hjet a ha).2.2 k l)
  have hw0 := hT R hR hI hv hG h1 hC E hD s hs n0 d0 n1 d1 hWr hU ⟨g, hg, hgen⟩ w hw hWq
  have hW0 : W = 0 := by rw [hWq, hw0, mul_zero]
  -- `N ∣ γ·R` and `N` is coprime to `γ`
  have hdvd : N ∣ γ * R := ⟨pderiv 7 R, by linear_combination hW0⟩
  have hcop : IsRelPrime γ δ :=
    isRelPrime_rename_embS hs hD E.cop.symm (notMem_vars_of_pderiv_eq_zero d0)
      (notMem_vars_of_pderiv_eq_zero d1)
  have hNγ : IsRelPrime N γ := by
    intro d hdN hdγ
    refine hcop hdγ ?_
    have : δ = N - X 7 * γ := by rw [hN]; ring
    rw [this]
    exact dvd_sub hdN (dvd_mul_of_dvd_right hdγ _)
  have hγ0 : γ ≠ 0 := fun h0 ↦ hD (rename_injective _ (embS_injective hs)
    (by rw [← hγ, h0, map_zero]))
  exact ⟨γ, δ, fun v hv ↦ ⟨hγv v hv, hδv v hv⟩, hγ0, hNγ.dvd_of_dvd_mul_left hdvd⟩

end

end IntegrableSystems.CubeType.O2ConjS1
