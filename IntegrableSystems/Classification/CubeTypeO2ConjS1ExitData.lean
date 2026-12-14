module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Basic
public import IntegrableSystems.Classification.CubeTypeO2CommonMob

/-!
# S1 sub-case (B): exit data exists, finite exit after a Möbius map (O2F-65)

Ticket `docs/formalization/o2-conjS-tickets.md` §7 (O2F-65); jet tower
`docs/conjectures/o2-jet-tower.md` Proposition 24.2 (B).

* `lgrad_zero`, `lgrad_seven`, `lgrad_three`, `lgrad_six`: for a type (α) rule the transverse
  gradients satisfy the level relations.
* `lgrad_split`: `lgrad R v = L0 + y·L1` with `L0, L1` in the variables `a₀, a₁, a₂`.
* `exitData_of_subB`: a multiaffine rule of order one in sub-case (B) has exit data
  (`lgrad R v = (y·eD + eN)·λ_v`, `eN, eD` coprime), by the gcd of the rank-one `2 × 4` matrix over
  the UFD `K[a₀, a₁, a₂]`.

* The inversion `x ↦ 1/x` (`invG`, `eval_cubePull_inv`, `eval_pderiv_cubePull_inv`,
  `eval_lgrad_cubePull_inv`): off the coordinate hyperplanes
  `lgrad R' v (z) = −∏_{k ≠ v} z_{ℓ(k)}·z_{ℓ(v)}⁻¹·lgrad R v (z⁻¹)`.
* `exists_mob_exit_finite` (characteristic zero): in sub-case (B) a good rule of order one with
  `H ≢ 0` and exit data has, after the identity or the inversion (when `eD = 0`, exit `∞`), a
  pullback that is again a good rule of order one with `H ≢ 0`, with exit data with `eD ≠ 0`
  (`eD = 1`, `eN = 0`: the exit becomes `0`). No generic Möbius map and no pole witness is needed:
  `GoodRule` transports along every invertible common map (`goodRule_cubePull_const_of_gdet`).

Not claimed: the other conclusions of S1 sub-case (B).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS

noncomputable section

variable {K : Type*} [Field K]

local notation "R3" => MvPolynomial (Fin 3) K

/-! ## The level relations of the gradients -/

theorem lgrad_zero {R : MvPolynomial (Fin 8) K} (hα : TypeAlpha R) : lgrad R 0 = 0 := by
  have := lgrad_sum_eq_zero hα 0
  simpa [Fin.sum_univ_succ, levelMap] using this

theorem lgrad_seven {R : MvPolynomial (Fin 8) K} (hα : TypeAlpha R) : lgrad R 7 = 0 := by
  have := lgrad_sum_eq_zero hα 3
  simpa [Fin.sum_univ_succ, levelMap] using this

theorem lgrad_three {R : MvPolynomial (Fin 8) K} (hα : TypeAlpha R) :
    lgrad R 3 = -lgrad R 1 - lgrad R 2 := by
  have := lgrad_sum_eq_zero hα 1
  simp [Fin.sum_univ_succ, levelMap] at this
  linear_combination this

theorem lgrad_six {R : MvPolynomial (Fin 8) K} (hα : TypeAlpha R) :
    lgrad R 6 = -lgrad R 4 - lgrad R 5 := by
  have := lgrad_sum_eq_zero hα 2
  simp [Fin.sum_univ_succ, levelMap] at this
  linear_combination this

/-! ## `lgrad` is affine in `y` -/

theorem aff_lgrad {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (v : Fin 8) :
    Aff (3 : Fin 4) (lgrad R v) := by
  have h7 : Aff (7 : Fin 8) (pderiv v R) := aff_pderiv v (aff_of_degreeOf_le (hR 7))
  obtain ⟨a, b, ha, hb, h⟩ := h7
  have key : ∀ q : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ q.vars →
      (3 : Fin 4) ∉ (rename levelMap q).vars := by
    intro q hq h3
    obtain ⟨u, hu, hu3⟩ := Finset.mem_image.mp (vars_rename levelMap q h3)
    have hall : ∀ u : Fin 8, levelMap u = 3 → u = 7 := by decide
    exact hq (hall u hu3 ▸ hu)
  refine ⟨rename levelMap a, rename levelMap b, key a ha, key b hb, ?_⟩
  unfold lgrad
  rw [h, map_add, map_mul, rename_X]
  rfl

theorem exists_split {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (v : Fin 8) :
    ∃ L0 L1 : R3, lgrad R v = rename Fin.castSucc L0 + X 3 * rename Fin.castSucc L1 := by
  obtain ⟨a, b, ha, hb, h⟩ := aff_lgrad hR v
  have hr : ∀ q : MvPolynomial (Fin 4) K, (3 : Fin 4) ∉ q.vars →
      ∃ L : R3, rename Fin.castSucc L = q := by
    intro q hq
    refine exists_rename_eq_of_vars_subset_range q Fin.castSucc (Fin.castSucc_injective _) ?_
    intro i hi
    have : i ≠ 3 := fun h3 ↦ hq (h3 ▸ hi)
    obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr (show i ≠ Fin.last 3 from this)
    exact ⟨j, hj⟩
  obtain ⟨L1, h1⟩ := hr a ha
  obtain ⟨L0, h0⟩ := hr b hb
  exact ⟨L0, L1, by rw [h, h0, h1, add_comm]⟩

/-! ## The gcd of a rank-one pair -/

theorem lg0_eq {R : MvPolynomial (Fin 8) K} {v : Fin 8} {L0 L1 : R3}
    (h : lgrad R v = rename Fin.castSucc L0 + X 3 * rename Fin.castSucc L1) :
    lg0 R v = rename Fin.castSucc L0 := by
  unfold lg0
  rw [h, map_add, map_mul, aeval_X, aeval_rename, aeval_rename]
  have e : (Function.update X 3 (0 : MvPolynomial (Fin 4) K) ∘ Fin.castSucc) = fun i ↦ X (Fin.castSucc i) := by
    funext i
    rw [Function.comp_apply]
    exact Function.update_of_ne (Fin.castSucc_lt_last i).ne _ _
  rw [e, Function.update_self]
  rw [zero_mul, add_zero, rename_eq_aeval]
  rfl

theorem lg1_eq {R : MvPolynomial (Fin 8) K} {v : Fin 8} {L0 L1 : R3}
    (h : lgrad R v = rename Fin.castSucc L0 + X 3 * rename Fin.castSucc L1) :
    lg1 R v = rename Fin.castSucc L1 := by
  have hz : ∀ L : R3, pderiv (3 : Fin 4) (rename Fin.castSucc L) = 0 := fun L ↦ by
    refine pderiv_eq_zero_of_notMem_vars fun h3 ↦ ?_
    obtain ⟨u, -, hu⟩ := Finset.mem_image.mp (vars_rename Fin.castSucc L h3)
    exact (Fin.castSucc_lt_last u).ne hu
  unfold lg1
  rw [h, map_add, hz, pderiv_mul, pderiv_X_self, hz]
  simp

theorem exists_gcd_split (p q : R3) (h : ¬ (p = 0 ∧ q = 0)) :
    ∃ N D g : R3, g ≠ 0 ∧ p = g * N ∧ q = g * D ∧ IsRelPrime N D := by
  let _ := UniqueFactorizationMonoid.toGCDMonoid R3
  obtain ⟨N, D, hN, hD, hu⟩ := extract_gcd p q
  have hg : gcd p q ≠ 0 := fun h0 ↦ h (gcd_eq_zero_iff p q |>.mp h0)
  exact ⟨N, D, gcd p q, hg, hN, hD, gcd_isUnit_iff_isRelPrime.mp hu⟩

theorem exists_mul_of_cross {N D g p' q' : R3} {p q : R3} (hg : g ≠ 0) (hp : p = g * N)
    (hq : q = g * D) (hcop : IsRelPrime N D) (hx : p' * q = q' * p) :
    ∃ m : R3, p' = N * m ∧ q' = D * m := by
  have hx' : p' * D = q' * N := by
    apply mul_left_cancel₀ hg
    rw [hp, hq] at hx; linear_combination hx
  by_cases hD : D = 0
  · subst hD
    have hNu : IsUnit N := isRelPrime_zero_right.mp hcop
    have hq0 : q' = 0 := by
      have : q' * N = 0 := by rw [← hx']; simp
      exact (mul_eq_zero.mp this).resolve_right hNu.ne_zero
    obtain ⟨u, rfl⟩ := hNu
    exact ⟨↑u⁻¹ * p', by simp, by simp [hq0]⟩
  · have hdvd : D ∣ q' * N := ⟨p', by rw [← hx']; ring⟩
    obtain ⟨m, hm⟩ := hcop.symm.dvd_of_dvd_mul_right hdvd
    refine ⟨m, ?_, hm⟩
    apply mul_left_cancel₀ hD
    rw [hm] at hx'; linear_combination hx'

/-! ## Exit data -/

/-- **Exit data exists in sub-case (B)** (Proposition 24.2 (B)): a multiaffine rule of type (α) with
a rank-one `2 × 4` matrix of `y`-coefficients and `H ≢ 0`. -/
theorem exitData_of_subB {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (h1 : OrderOne R)
    (hB : SubB R) : Nonempty (ExitData R) := by
  obtain ⟨hF, hnC⟩ := hB
  have hα := h1.1
  choose L0 L1 hL using exists_split hR
  have hl0 : ∀ v, lg0 R v = rename Fin.castSucc (L0 v) := fun v ↦ lg0_eq (hL v)
  have hl1 : ∀ v, lg1 R v = rename Fin.castSucc (L1 v) := fun v ↦ lg1_eq (hL v)
  have hcross : ∀ v ∈ ({1, 2, 4, 5} : Finset (Fin 8)), ∀ w ∈ ({1, 2, 4, 5} : Finset (Fin 8)),
      L0 v * L1 w = L1 v * L0 w := by
    intro v hv w hw
    have := hF v hv w hw
    rw [hl0, hl1, hl0, hl1, ← map_mul, ← map_mul] at this
    exact rename_injective _ (Fin.castSucc_injective _) this
  -- a column that is nonzero
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ ({4, 5} : Finset (Fin 8)), ¬ (L0 w = 0 ∧ L1 w = 0) := by
    by_contra hcon
    push Not at hcon
    apply hnC
    have hz : ∀ w ∈ ({4, 5} : Finset (Fin 8)), lgrad R w = 0 := fun w hw ↦ by
      obtain ⟨h0, h1'⟩ := hcon w hw
      rw [hL w, h0, h1']; simp
    exact ⟨hz 4 (by simp), hz 5 (by simp)⟩
  have hwS : w ∈ ({1, 2, 4, 5} : Finset (Fin 8)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
  obtain ⟨N, D, g, hg, hp, hq, hcop⟩ := exists_gcd_split (L0 w) (L1 w) hw0
  have hm : ∀ v : Fin 8, ∃ m : R3, v ∈ ({1, 2, 4, 5} : Finset (Fin 8)) →
      L0 v = N * m ∧ L1 v = D * m := fun v ↦ by
    by_cases hv : v ∈ ({1, 2, 4, 5} : Finset (Fin 8))
    · obtain ⟨m, hm⟩ := exists_mul_of_cross hg hp hq hcop (hcross v hv w hwS)
      exact ⟨m, fun _ ↦ hm⟩
    · exact ⟨0, fun h ↦ absurd h hv⟩
  choose m hm using hm
  refine ⟨⟨N, D, ![0, m 1, m 2, -m 1 - m 2, m 4, m 5, -m 4 - m 5, 0], hcop, fun v ↦ ?_⟩⟩
  have key : ∀ v ∈ ({1, 2, 4, 5} : Finset (Fin 8)), lgrad R v =
      (X 3 * rename Fin.castSucc D + rename Fin.castSucc N) * rename Fin.castSucc (m v) := by
    intro v hv
    obtain ⟨h0, h1'⟩ := hm v hv
    rw [hL v, h0, h1', map_mul, map_mul]; ring
  have k1 := key 1 (by simp)
  have k2 := key 2 (by simp)
  have k4 := key 4 (by simp)
  have k5 := key 5 (by simp)
  fin_cases v
  · simp [lgrad_zero hα]
  · simpa using k1
  · simpa using k2
  · have := lgrad_three hα (K := K)
    simp [this, k1, k2]; ring
  · simpa using k4
  · simpa using k5
  · have := lgrad_six hα (K := K)
    simp [this, k4, k5]; ring
  · simp [lgrad_seven hα]

/-! ## The inversion `x ↦ 1/x` -/

section Inversion

/-- The Möbius map `x ↦ 1/x`, as `(a, b, c, d) = (0, 1, 1, 0)`. -/
def invG : K × K × K × K := (0, 1, 1, 0)

theorem gdet_invG : gdet (invG (K := K)) ≠ 0 := by simp [gdet, invG]

/-- Affine evaluation: a multiaffine polynomial is `t·∂_v Q + (Q − X_v ∂_v Q)` along `x_v = t`. -/
theorem eval_update_aff {Q : MvPolynomial (Fin 8) K} (hQ : Q.degreeOf v ≤ 1) (x : Fin 8 → K)
    (t : K) :
    eval (Function.update x v t) Q =
      t * eval x (pderiv v Q) + eval x (Q - X v * pderiv v Q) := by
  obtain ⟨h1, h2⟩ := (aff_of_degreeOf_le hQ).eq
  have h3 : v ∉ (Q - X v * pderiv v Q).vars := by
    have : Q - X v * pderiv v Q = zs v Q := by rw [eq_sub_of_add_eq h1.symm]; ring
    rw [this]; exact notMem_vars_zs_self v Q
  have hQ' : Q = X v * pderiv v Q + (Q - X v * pderiv v Q) := by ring
  conv_lhs => rw [hQ']
  rw [map_add, map_mul, eval_X, Function.update_self,
    O2ConjSInfra.eval_update_of_notMem_vars h2, O2ConjSInfra.eval_update_of_notMem_vars h3]

theorem eval_cubePull_inv {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (y : Fin 8 → K)
    (hy : ∀ k, y k ≠ 0) :
    eval y (cubePull P (fun _ ↦ invG)) = (∏ k, y k) * eval (fun k ↦ (y k)⁻¹) P := by
  rw [O2ConjSInfra.eval_cubePull_const hP invG y (by simpa [invG] using hy)]
  simp [invG]

/-- **The derivative of the inversion** at a point off the coordinate hyperplanes. -/
theorem eval_pderiv_cubePull_inv [CharZero K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (v : Fin 8) (x : Fin 8 → K) (hx : ∀ k, x k ≠ 0) :
    eval x (pderiv v (cubePull P (fun _ ↦ invG))) =
      (∏ k ∈ Finset.univ.erase v, x k) * eval (fun k ↦ (x k)⁻¹) (P - X v * pderiv v P) := by
  set P' := cubePull P (fun _ ↦ invG) with hP'def
  have hP' : P'.degreeOf v ≤ 1 := polyMA_cubePull P _ v
  set w : Fin 8 → K := fun k ↦ (x k)⁻¹ with hw
  have key : ∀ t : K, t ≠ 0 → t * eval x (pderiv v P') + eval x (P' - X v * pderiv v P') =
      (∏ k ∈ Finset.univ.erase v, x k) *
        (eval w (pderiv v P) + t * eval w (P - X v * pderiv v P)) := by
    intro t ht
    rw [← eval_update_aff hP', hP'def, eval_cubePull_inv hP]
    · have e1 : (fun k ↦ (Function.update x v t k)⁻¹) = Function.update w v t⁻¹ := by
        funext k
        by_cases hk : k = v
        · subst hk; simp [hw]
        · simp [Function.update_of_ne hk, hw]
      have e2 : ∏ k, Function.update x v t k = t * ∏ k ∈ Finset.univ.erase v, x k := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
          Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
      rw [e1, e2, eval_update_aff (hP v)]
      field_simp
    · intro k
      by_cases hk : k = v
      · subst hk; simpa using ht
      · simpa [Function.update_of_ne hk] using hx k
  have h1 := key 1 one_ne_zero
  have h2 := key 2 two_ne_zero
  linear_combination h2 - h1

/-- **The transverse gradient of the inverted rule** (type (α)): at a level point off the
coordinate hyperplanes,
`lgrad R' v (z) = −∏_{k ≠ v} z_{ℓ(k)} · z_{ℓ(v)}⁻¹ · lgrad R v (z⁻¹)`. -/
theorem eval_lgrad_cubePull_inv [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hα : TypeAlpha R) (v : Fin 8) (z : Fin 4 → K) (hz : ∀ i, z i ≠ 0) :
    eval z (lgrad (cubePull R (fun _ ↦ invG)) v) =
      -(∏ k ∈ Finset.univ.erase v, z (levelMap k)) * (z (levelMap v))⁻¹ *
        eval (fun i ↦ (z i)⁻¹) (lgrad R v) := by
  unfold lgrad
  rw [eval_rename, eval_pderiv_cubePull_inv hR v (z ∘ levelMap) (fun k ↦ hz _), map_sub, map_mul,
    eval_X, eval_rename]
  have h0 : eval (fun k ↦ ((z ∘ levelMap) k)⁻¹) R = 0 := by
    have := congrArg (eval (fun i ↦ (z i)⁻¹)) (show rename levelMap R = 0 from hα)
    rwa [eval_rename, map_zero] at this
  rw [h0]
  simp only [Function.comp_apply, zero_sub]
  have e : (fun k ↦ (z (levelMap k))⁻¹) = (fun i ↦ (z i)⁻¹) ∘ levelMap := rfl
  rw [e]
  ring

/-- The level point `(u₀, u₁, u₂, s)`. -/
def zlev (u : Fin 3 → K) (s : K) : Fin 4 → K := ![u 0, u 1, u 2, s]

theorem zlev_comp_castSucc (u : Fin 3 → K) (s : K) : zlev u s ∘ Fin.castSucc = u := by
  funext i; fin_cases i <;> rfl

theorem zlev_ne_zero {u : Fin 3 → K} (hu : ∀ i, u i ≠ 0) {s : K} (hs : s ≠ 0) (i : Fin 4) :
    zlev u s i ≠ 0 := by
  fin_cases i
  · exact hu 0
  · exact hu 1
  · exact hu 2
  · exact hs

theorem zlev_eq_of_ne {u : Fin 3 → K} (s t : K) {i : Fin 4} (hi : i ≠ 3) :
    zlev u s i = zlev u t i := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact absurd rfl hi

theorem levelMap_ne_three : ∀ k : Fin 8, k ≠ 7 → levelMap k ≠ 3 := by decide

/-- **Scaling in `y`**: for a rule `R` of type (α) whose transverse gradient `lgrad R v` does not
involve `y`, the transverse gradient of the inverted rule is divisible by `y` (value at
`(u, s)` is `s` times the value at `(u, 1)`). -/
theorem eval_lgrad_inv_scale [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hα : TypeAlpha R) {v : Fin 8} (hv : v ≠ 7) {F : R3}
    (hF : lgrad R v = rename Fin.castSucc F) {u : Fin 3 → K} (hu : ∀ i, u i ≠ 0) {s : K}
    (hs : s ≠ 0) :
    eval (zlev u s) (lgrad (cubePull R (fun _ ↦ invG)) v) =
      s * eval (zlev u 1) (lgrad (cubePull R (fun _ ↦ invG)) v) := by
  rw [eval_lgrad_cubePull_inv hR hα v _ (zlev_ne_zero hu hs),
    eval_lgrad_cubePull_inv hR hα v _ (zlev_ne_zero hu one_ne_zero), hF, eval_rename, eval_rename]
  have hinv : ∀ t : K, (fun i ↦ (zlev u t i)⁻¹) ∘ Fin.castSucc = fun i ↦ (u i)⁻¹ := fun t ↦ by
    funext i; simp only [Function.comp_apply]; rw [← Function.comp_apply (f := zlev u t) (g := Fin.castSucc), zlev_comp_castSucc]
  rw [hinv, hinv]
  have h7 : (7 : Fin 8) ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hv.symm, Finset.mem_univ _⟩
  have hp : ∀ t : K, ∏ k ∈ Finset.univ.erase v, zlev u t (levelMap k) =
      t * ∏ k ∈ (Finset.univ.erase v).erase 7, zlev u 1 (levelMap k) := fun t ↦ by
    rw [← Finset.mul_prod_erase _ _ h7]
    congr 1
    exact Finset.prod_congr rfl fun k hk ↦
      zlev_eq_of_ne _ _ (levelMap_ne_three k (Finset.ne_of_mem_erase hk))
  have hv3 : levelMap v ≠ 3 := levelMap_ne_three v hv
  rw [hp s, hp 1, zlev_eq_of_ne s 1 hv3]
  ring

/-- The nonzero locus of `X₀ X₁ X₂ X₃`. -/
theorem eq_zero_of_eval_zero_nonzero {n : ℕ} [Infinite K] {p : MvPolynomial (Fin n) K}
    (h : ∀ u : Fin n → K, (∀ i, u i ≠ 0) → eval u p = 0) : p = 0 := by
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus (g := ∏ i, X i) ?_ fun x hx ↦ h x fun i ↦ ?_
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_ne_zero i
  · intro h0
    apply hx
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using h0)

/-- **The inverted rule has exit data with `eD = 1`** when the original exit is at infinity. -/
theorem exists_split_inv [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hα : TypeAlpha R) (E : ExitData R) (hE : E.eD = 0) (v : Fin 8) :
    ∃ M : R3, lgrad (cubePull R (fun _ ↦ invG)) v = X 3 * rename Fin.castSucc M := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hR' := polyMA_cubePull R (fun _ ↦ invG)
  have hα' := (O2ConjSInfra.typeAlpha_cubePull_const_iff hR (gdet_invG (K := K))).mpr hα
  by_cases hv : v = 7
  · subst hv; exact ⟨0, by simp [lgrad_seven hα']⟩
  obtain ⟨L0, L1, h⟩ := exists_split hR' v
  have hF : lgrad R v = rename Fin.castSucc (E.eN * E.lam v) := by
    rw [E.grad v, hE]; simp
  have hL0 : L0 = 0 := by
    refine eq_zero_of_eval_zero_nonzero fun u hu ↦ ?_
    have h2 := eval_lgrad_inv_scale hR hα hv hF hu (s := 2) two_ne_zero
    have ev : ∀ s : K, eval (zlev u s) (lgrad (cubePull R (fun _ ↦ invG)) v) =
        eval u L0 + s * eval u L1 := fun s ↦ by
      rw [h, map_add, map_mul, eval_rename, eval_rename, eval_X, zlev_comp_castSucc]
      rfl
    rw [ev, ev] at h2
    linear_combination -h2
  exact ⟨L1, by rw [h, hL0]; simp⟩

/-- A rule with a vanishing transverse gradient at `z⁻¹` has one at `z`: the inversion preserves
`H ≢ 0`. -/
theorem lgrad_eq_zero_of_inv [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hα : TypeAlpha R) {v : Fin 8} (h : lgrad (cubePull R (fun _ ↦ invG)) v = 0) :
    lgrad R v = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  refine eq_zero_of_eval_zero_nonzero fun w hw ↦ ?_
  have h1 := eval_lgrad_cubePull_inv hR hα v (fun i ↦ (w i)⁻¹) fun i ↦ inv_ne_zero (hw i)
  rw [h, map_zero] at h1
  simp only [inv_inv] at h1
  have hne : (-∏ k ∈ Finset.univ.erase v, (w (levelMap k))⁻¹) * w (levelMap v) ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_)) (hw _)
    exact inv_ne_zero (hw _)
  exact (mul_eq_zero.mp h1.symm).resolve_left hne

/-- **A common Möbius map to a finite exit** (Proposition 24.2 (B)): in sub-case (B) there is an
invertible `g` (the identity, or the inversion `x ↦ 1/x` when the exit is `∞`) such that the pulled
back rule is again a good rule of order one with `H ≢ 0`, and has exit data with `eD ≠ 0`. -/
theorem exists_mob_exit_finite [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : O2ConjS2.GoodRule R)
    (h1 : OrderOne R) (hnC : ¬ SubC R) (E : ExitData R) :
    ∃ g : K × K × K × K, gdet g ≠ 0 ∧ O2ConjS2.GoodRule (cubePull R (fun _ ↦ g)) ∧
      OrderOne (cubePull R (fun _ ↦ g)) ∧ ¬ SubC (cubePull R (fun _ ↦ g)) ∧
      ∃ E' : ExitData (cubePull R (fun _ ↦ g)), E'.eD ≠ 0 := by
  by_cases hE : E.eD = 0
  · refine ⟨invG, gdet_invG, O2ConjSInfra.goodRule_cubePull_const_of_gdet hR gdet_invG,
      ⟨(O2ConjSInfra.typeAlpha_cubePull_const_iff hR.1 gdet_invG).mpr h1.1, fun h ↦ h1.2
        ((O2ConjSInfra.inW2_cubePull_const_iff hR.1 gdet_invG).mp h)⟩, ?_, ?_⟩
    · rintro ⟨h4, h5⟩
      exact hnC ⟨lgrad_eq_zero_of_inv hR.1 h1.1 h4, lgrad_eq_zero_of_inv hR.1 h1.1 h5⟩
    · choose M hM using exists_split_inv hR.1 h1.1 E hE
      exact ⟨⟨0, 1, M, isRelPrime_one_right, fun v ↦ by rw [hM v]; simp⟩, one_ne_zero⟩
  · refine ⟨(1, 0, 0, 1), by simp [gdet], ?_⟩
    rw [cubePull_id hR.1]
    exact ⟨hR, h1, hnC, E, hE⟩

end Inversion

end

end IntegrableSystems.CubeType.O2ConjS1
