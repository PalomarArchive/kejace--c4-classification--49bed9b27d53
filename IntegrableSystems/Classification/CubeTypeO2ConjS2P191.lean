module

public import IntegrableSystems.Classification.CubeTypeO2ConjS2FamilyEval
public import IntegrableSystems.Classification.CubeTypeO2CommonMob
public import IntegrableSystems.Classification.CubeTypeO2ConjS2GraphB

/-!
# Proposition 19.1 (Proposition 17.3): the adjacent transpositions (O2F-42, O2F-43)

Tickets O2F-42, O2F-43 of `docs/formalization/o2-conjS-tickets.md` (§5); jet tower
`docs/conjectures/o2-jet-tower.md` §§17.3, 19.1, 23.

Each transposition is a 4-cube data family `z : Fin 11 → K(t₀, …, t₁₀)` (variables identified),
read through the family restriction of `CubeTypeO2ConjS2FamilyEval` (`family_cross`): the lower
coincidence cubes reduce to `S_i` (`aeval_sigF_20`, `aeval_sigF_02`, Lemma 17.2), the generic
cubes have the solved value `Y` (`lo_generic`), and the independence of the free arguments is
`algInd_cons` (the dense-image lemma of O2F-33, with `Y` depending on `t₀` by `SolvedDep`).

Proved (no regularity hypothesis beyond `GoodRule` and `∂₃S_i ≠ 0`; Lemma 23.1 items 2–4 are
discharged inside the proofs):
* `(12)`: `crossH_S₁_eq_zero` (the root of `S₁` is free of `z₀, z₁`, via `rootFree_of_crossH`)
  and `vanish_V1_of_S₁` (`P|_{V₁} = 0` for `S₁ = (z₃ − β(z₂)) c₁ ≠ 0`);
* `(34)` by the reversal: `crossH_S₃_eq_zero`, `vanish_V3_of_S₃`;
* `(23)`: `crossH_S₁_S₃_eq_zero` (equal roots) and `vanish_V2_of_S₁_S₃`;
* `prop191_of_S₂_eq_zero`: Proposition 19.1 (1) when `S₂ = 0`, with `graphB_factor` (O2F-33/L1)
  and `dvd_of_sameRoot` for the common graph.

**Not proved: the part with `2 ∈ Z`** (`Prop191S2`, `Prop191VS2`, named Props). The paper's
transpositions `(14)`, `(13)`, `(24)` assume that the exchanged lower cubes have equal solved
values (`Y = y₁₂₃ = y₂₃₄`). In the GA convention the cubes are read with increasing directions,
and a non-adjacent transposition maps `123` to `234` with the directions permuted cyclically, so
the claim needs a symmetry GA does not have. An enumeration of all set-partition data of the
4-cube (every lower cube a double coincidence or opaque) finds no datum on which an upper cube
reduces to `S₂`: only `S₁`, `S₃` occur. `prop191_of`, `prop191V_of` (and the ticket forms
`prop191`, `prop191V`) assemble Proposition 19.1 from these open parts.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS2

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ConjSInfra

noncomputable section

variable {K : Type*} [Field K]

/-! ## The two coefficients of a four-variable rule in `z₃` -/

/-- `S⁰(z₀, z₁, z₂) = S(z₀, z₁, z₂, 0)`, in three variables. -/
def lo3 (S : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 3) K := aeval ![X 0, X 1, X 2, 0] S

/-- `S¹ = S(…, 1) − S(…, 0)`, in three variables (the `z₃`-slope of a multi-affine `S`). -/
def hi3 (S : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 3) K :=
  aeval ![X 0, X 1, X 2, 1] S - lo3 S

section Coeff

variable {A : Type*} [CommRing A] [Algebra K A]

theorem aeval_vec4 (S : MvPolynomial (Fin 4) K) (a b c : A) (t : K) :
    aeval ![a, b, c, algebraMap K A t] S = aeval ![a, b, c] (aeval ![X 0, X 1, X 2, C t] S) := by
  rw [← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun v ↦ aeval v S) ?_
  funext k; fin_cases k <;> simp

/-- A polynomial of degree `≤ 1` in `X k` is affine in that slot, at any point. -/
theorem aeval_update_affine {σ : Type*} [DecidableEq σ] {S : MvPolynomial σ K} {k : σ}
    (hk : S.degreeOf k ≤ 1) (v : σ → A) (t : A) :
    aeval (update v k t) S = aeval (update v k 0) S +
      t * (aeval (update v k 1) S - aeval (update v k 0) S) := by
  obtain ⟨he, h7⟩ := (aff_of_degreeOf_le hk).eq
  have hz : k ∉ (zs k S).vars := notMem_vars_zs_self k S
  have key : ∀ s : A, aeval (update v k s) S =
      s * aeval (update v k 0) (pderiv k S) + aeval (update v k 0) (zs k S) := by
    intro s
    conv_lhs => rw [he]
    rw [map_add, map_mul, aeval_X, update_self, aeval_update_of_notMem h7 v s 0,
      aeval_update_of_notMem hz v s 0]
  rw [key t, key 0, key 1]
  ring

/-- `S(a, b, c, t) = S⁰(a, b, c) + t · S¹(a, b, c)`. -/
theorem aeval_four {S : MvPolynomial (Fin 4) K} (hS : MA4 S) (a b c t : A) :
    aeval ![a, b, c, t] S = aeval ![a, b, c] (lo3 S) + t * aeval ![a, b, c] (hi3 S) := by
  have e : ∀ s : A, (![a, b, c, s] : Fin 4 → A) = update ![a, b, c, 0] 3 s := by
    intro s; funext k; fin_cases k <;> simp [update]
  rw [e t, aeval_update_affine (hS 3), ← e 1, ← e 0, hi3, lo3, map_sub,
    show (0 : A) = algebraMap K A 0 by simp, show (1 : A) = algebraMap K A 1 by simp,
    aeval_vec4, aeval_vec4]
  simp

theorem aeval_update_X_self_of_notMem {σ : Type*} [DecidableEq σ] {q : MvPolynomial σ K} {k : σ}
    (h : k ∉ q.vars) (t : MvPolynomial σ K) : aeval (update X k t) q = q := by
  rw [aeval_update_of_notMem h X t (X k), update_eq_self, aeval_X_left_apply]

theorem rename_lo3 (S : MvPolynomial (Fin 4) K) : rename Fin.castSucc (lo3 S) = zs 3 S := by
  rw [lo3, ← AlgHom.comp_apply, comp_aeval, zs]
  refine congrArg (fun v ↦ aeval v S) ?_
  funext k; fin_cases k <;> simp [update]

theorem rename_hi3 {S : MvPolynomial (Fin 4) K} (hS : MA4 S) :
    rename Fin.castSucc (hi3 S) = pderiv 3 S := by
  obtain ⟨he, h3⟩ := (aff_of_degreeOf_le (hS 3)).eq
  rw [hi3, map_sub, rename_lo3, ← AlgHom.comp_apply, comp_aeval]
  have e : (fun i ↦ rename Fin.castSucc ((![X 0, X 1, X 2, 1] : Fin 4 → MvPolynomial (Fin 3) K) i)) =
      update X 3 1 := by
    funext k; fin_cases k <;> simp [update]
  have h1 : aeval (update X 3 1) S = pderiv 3 S + zs 3 S := by
    conv_lhs => rw [he]
    rw [map_add, map_mul, aeval_X, update_self, one_mul, aeval_update_X_self_of_notMem h3,
      aeval_update_X_self_of_notMem (notMem_vars_zs_self 3 S)]
  rw [e, h1]
  ring

theorem hi3_ne_zero {S : MvPolynomial (Fin 4) K} (hS : MA4 S) (h : pderiv 3 S ≠ 0) :
    hi3 S ≠ 0 := by
  intro h0; apply h; rw [← rename_hi3 hS, h0, map_zero]

/-- `RootFree` in the three-variable coefficients. -/
theorem rootFree_iff_lo3 {S : MvPolynomial (Fin 4) K} (hS : MA4 S) (k : Fin 3) :
    RootFree S k.castSucc ↔ lo3 S * pderiv k (hi3 S) = hi3 S * pderiv k (lo3 S) := by
  rw [RootFree, ← rename_lo3, ← rename_hi3 hS, pderiv_rename (Fin.castSucc_injective 3),
    pderiv_rename (Fin.castSucc_injective 3), ← map_mul, ← map_mul,
    (rename_injective _ (Fin.castSucc_injective 3)).eq_iff]

/-- Equal roots, in `z₃`-coefficient form. -/
theorem sameRoot_iff_lo3 {S T : MvPolynomial (Fin 4) K} (hS : MA4 S) (hT : MA4 T) :
    zs 3 S * pderiv 3 T = zs 3 T * pderiv 3 S ↔ lo3 S * hi3 T = lo3 T * hi3 S := by
  rw [← rename_lo3, ← rename_lo3, ← rename_hi3 hS, ← rename_hi3 hT, ← map_mul, ← map_mul,
    (rename_injective _ (Fin.castSucc_injective 3)).eq_iff]

end Coeff

/-! ## The five-variable comparison of two roots -/

/-- `S⁰(a, b, Y) T¹(c, d, Y) − T⁰(c, d, Y) S¹(a, b, Y)` in the variables `(Y, a, b, c, d)`:
the cleared equality of the root of `S` at `(a, b, Y)` and of `T` at `(c, d, Y)`. -/
def crossH (S T : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 5) K :=
  rename ![1, 2, 0] (lo3 S) * rename ![3, 4, 0] (hi3 T) -
    rename ![3, 4, 0] (lo3 T) * rename ![1, 2, 0] (hi3 S)

theorem aeval_crossH {A : Type*} [CommRing A] [Algebra K A] (S T : MvPolynomial (Fin 4) K)
    (ψ : Fin 5 → A) :
    aeval ψ (crossH S T) = aeval ![ψ 1, ψ 2, ψ 0] (lo3 S) * aeval ![ψ 3, ψ 4, ψ 0] (hi3 T) -
      aeval ![ψ 3, ψ 4, ψ 0] (lo3 T) * aeval ![ψ 1, ψ 2, ψ 0] (hi3 S) := by
  have e1 : ψ ∘ (![1, 2, 0] : Fin 3 → Fin 5) = ![ψ 1, ψ 2, ψ 0] := by
    funext k; fin_cases k <;> rfl
  have e2 : ψ ∘ (![3, 4, 0] : Fin 3 → Fin 5) = ![ψ 3, ψ 4, ψ 0] := by
    funext k; fin_cases k <;> rfl
  simp only [crossH, map_sub, map_mul, aeval_rename, e1, e2]

/-- Setting `(c, d) := (a, b)` in `crossH S T = 0`: `S` and `T` have the same root. -/
theorem sameRoot_of_crossH {S T : MvPolynomial (Fin 4) K} (h : crossH S T = 0) :
    lo3 S * hi3 T = lo3 T * hi3 S := by
  have := congrArg (aeval (![X 2, X 0, X 1, X 0, X 1] : Fin 5 → MvPolynomial (Fin 3) K)) h
  rw [aeval_crossH, map_zero] at this
  have e : (![X 0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) K) = X := by
    funext k; fin_cases k <;> rfl
  simp only [Matrix.cons_val, e, aeval_X_left_apply] at this
  linear_combination this

theorem inj_120 : Injective (![1, 2, 0] : Fin 3 → Fin 5) := by decide

/-- Differentiating `crossH S S = 0` in `a` (resp. `b`) and setting `(c, d) := (a, b)`: the root
of `S` is free of `z₀` (resp. `z₁`). -/
theorem rootFree_of_crossH {S : MvPolynomial (Fin 4) K} (hS : MA4 S) (h : crossH S S = 0)
    (k : Fin 2) : RootFree S k.castSucc.castSucc := by
  rw [rootFree_iff_lo3 hS]
  have hk : (![1, 2, 0] : Fin 3 → Fin 5) k.castSucc ≠ 0 ∧
      ∀ a, (![3, 4, 0] : Fin 3 → Fin 5) a ≠ (![1, 2, 0] : Fin 3 → Fin 5) k.castSucc := by
    fin_cases k <;> decide
  have h' := congrArg (pderiv ((![1, 2, 0] : Fin 3 → Fin 5) k.castSucc)) h
  rw [crossH, map_zero, map_sub, pderiv_mul, pderiv_mul, pderiv_rename inj_120,
    pderiv_rename inj_120, pderiv_rename_eq_zero hk.2, pderiv_rename_eq_zero hk.2] at h'
  have := congrArg (aeval (![X 2, X 0, X 1, X 0, X 1] : Fin 5 → MvPolynomial (Fin 3) K)) h'
  have e1 : (![X 2, X 0, X 1, X 0, X 1] : Fin 5 → MvPolynomial (Fin 3) K) ∘
      (![1, 2, 0] : Fin 3 → Fin 5) = X := by
    funext k; fin_cases k <;> rfl
  have e2 : (![X 2, X 0, X 1, X 0, X 1] : Fin 5 → MvPolynomial (Fin 3) K) ∘
      (![3, 4, 0] : Fin 3 → Fin 5) = X := by
    funext k; fin_cases k <;> rfl
  simp only [map_zero, map_sub, map_mul, aeval_rename, e1, e2, aeval_X_left_apply,
    mul_zero, zero_mul, add_zero, zero_add] at this
  linear_combination -this

/-! ## Families in the field `K(t₀, …, t₁₀)` -/

section Rat

/-- The data variable `tₖ` as an element of `K(t₀, …, t₁₀)`. -/
def xvar (k : Fin 11) : RatFn (Fin 11) K := algebraMap (MvPolynomial (Fin 11) K) _ (X k)

theorem aeval_xvar {τ : Type*} (e : τ → Fin 11) (q : MvPolynomial τ K) :
    aeval (fun i ↦ (xvar (e i) : RatFn (Fin 11) K)) q =
      algebraMap (MvPolynomial (Fin 11) K) _ (rename e q) := by
  rw [show algebraMap (MvPolynomial (Fin 11) K) (RatFn (Fin 11) K) (rename e q) =
      (IsScalarTower.toAlgHom K (MvPolynomial (Fin 11) K) (RatFn (Fin 11) K)) (rename e q) from rfl,
    rename_eq_aeval, ← AlgHom.comp_apply, comp_aeval]
  rfl

theorem algebraMap_rat_ne_zero {q : MvPolynomial (Fin 11) K} (hq : q ≠ 0) :
    algebraMap (MvPolynomial (Fin 11) K) (RatFn (Fin 11) K) q ≠ 0 :=
  IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hq)

theorem rename_ne_zero {τ : Type*} {e : τ → Fin 11} (he : Injective e) {q : MvPolynomial τ K}
    (hq : q ≠ 0) : rename e q ≠ 0 := fun h ↦ hq (rename_injective e he (by rw [h, map_zero]))

theorem xv_sub_ne_zero {a b : Fin 11} (h : a ≠ b) : (xvar a - xvar b : RatFn (Fin 11) K) ≠ 0 := by
  rw [xvar, xvar, ← map_sub]
  exact algebraMap_rat_ne_zero (sub_ne_zero.mpr fun e ↦ h (X_injective e))

/-- Two rational functions differ if `∂ₖ` kills one and not the other. -/
theorem ratio_ne_ratio {N D N' D' : MvPolynomial (Fin 11) K} (k : Fin 11) (hD : D ≠ 0)
    (hD' : D' ≠ 0) (h : D * pderiv k N = N * pderiv k D)
    (h' : D' * pderiv k N' ≠ N' * pderiv k D') : ratio N D ≠ ratio N' D' := by
  intro e
  apply h'
  rw [← ratDeriv_ratio_eq_zero_iff _ _ hD', ← e, ratDeriv_ratio_eq_zero_iff _ _ hD]
  exact h

/-- The solved value of a generic cube depends on slot `s` (`SolvedDep`), after an injective
renaming of the slots: the cleared form used by `ratDeriv_ratio_eq_zero_iff`. -/
theorem solvedDep_rename {σ : Type*} {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {φ : Fin 8 → σ}
    (hφ : Injective φ) {s : Fin 8} (h : SolvedDep P s) :
    rename φ (pderiv 7 P) * pderiv (φ s) (-rename φ (zs 7 P)) ≠
      -rename φ (zs 7 P) * pderiv (φ s) (rename φ (pderiv 7 P)) := by
  obtain ⟨he, -⟩ := (aff_of_degreeOf_le (hP 7)).eq
  have hz : P - X 7 * pderiv 7 P = zs 7 P := by linear_combination he
  intro e
  apply h
  rw [hz]
  simp only [map_neg, pderiv_rename hφ] at e
  have e' : rename φ (pderiv 7 P * pderiv s (zs 7 P)) = rename φ (zs 7 P * pderiv s (pderiv 7 P)) := by
    rw [map_mul, map_mul]; linear_combination -e
  have := rename_injective φ hφ e'
  linear_combination -this

/-- **Triangular independence of `(Y, t_{k₁}, …, t_{k_r})`**: if `Y = N / D` depends on `t₀`
and the `kᵢ` are distinct and `≠ 0`, then `Y` and the `t_{kᵢ}` are algebraically independent. -/
theorem algInd_cons [CharZero K] {r : ℕ} {N D : MvPolynomial (Fin 11) K} (hD : D ≠ 0)
    (hdep : D * pderiv 0 N ≠ N * pderiv 0 D) (ks : Fin r → Fin 11) (hks : Injective ks)
    (hk0 : ∀ i, ks i ≠ 0) :
    AlgebraicIndependent K (Matrix.vecCons (ratio N D) (fun i ↦ (xvar (ks i) : RatFn (Fin 11) K))) := by
  have h := algebraicIndependent_ratio (Fin.cons N (fun i ↦ X (ks i)) : Fin (r + 1) → _)
    (Fin.cons D 1) (Fin.cons 0 ks) ?_ ?_ ?_
  · convert h using 1
    funext k
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simp
    · simp [ratio, xvar]
  · intro k
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simpa using hD
    · simp
  · intro k
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simpa using hdep
    · simp
  · intro k i hki
    have hi0 : i ≠ 0 := by rintro rfl; exact absurd hki (Fin.not_lt_zero k)
    obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi0
    have hne : (Fin.cons 0 ks : Fin (r + 1) → Fin 11) k ≠ ks i' := by
      revert hki
      refine Fin.cases ?_ (fun k' ↦ ?_) k <;> intro hk
      · simpa using (hk0 i').symm
      · simp only [Fin.cons_succ]
        intro e
        have := hks e
        subst this
        simp at hk
    simp [pderiv_X, hne.symm]

end Rat

/-! ## Coincidence cubes of a Case Σ rule, and the two comparison engines -/

section Engine

variable {A : Type*} [CommRing A] [Algebra K A]

/-- Pattern `(e₁ + e₂, e₁)` (`X₁ = X₂`, `X₅ = X₆`): the rule is `S₁` (Lemma 17.2). -/
theorem aeval_sigF_20 (f S₁ S₂ S₃ : MvPolynomial (Fin 4) K) (v : Fin 8 → A) (h1 : v 2 = v 1)
    (h2 : v 6 = v 5) :
    aeval v (w2Poly (sigF f S₁ S₂ S₃)) = -((v 3 - v 1) * (v 4 - v 5)) * aeval ![v 0, v 1, v 5, v 7] S₁ := by
  rw [aeval_w2Poly_coinc_pt _ 2 0 v (by simpa [loRep, loU] using h1)
    (by simpa [upRep, upW] using h2)]
  simp [cSign, loOdd, loU, upOdd, upW, muV, sigF, Fin.sum_univ_two]
  ring

/-- Pattern `(e₁, e₁ + e₂)` (`X₂ = X₃`, `X₄ = X₅`): the rule is `S₃` (Lemma 17.2). -/
theorem aeval_sigF_02 (f S₁ S₂ S₃ : MvPolynomial (Fin 4) K) (v : Fin 8 → A) (h1 : v 3 = v 2)
    (h2 : v 5 = v 4) :
    aeval v (w2Poly (sigF f S₁ S₂ S₃)) = -((v 1 - v 2) * (v 6 - v 4)) * aeval ![v 0, v 2, v 4, v 7] S₃ := by
  rw [aeval_w2Poly_coinc_pt _ 0 2 v (by simpa [loRep, loU] using h1)
    (by simpa [upRep, upW] using h2)]
  simp [cSign, loOdd, loU, upOdd, upW, muV, sigF, Fin.sum_univ_two]
  ring

theorem aeval_update_eq_self_of_notMem {σ : Type*} [DecidableEq σ] {q : MvPolynomial σ K} {k : σ}
    (h : k ∉ q.vars) (w : σ → A) (t : A) : aeval (update w k t) q = aeval w q := by
  rw [aeval_update_of_notMem h w t (w k), update_eq_self]

/-- `β`-divisibility: `S = (z₃ − (λ z₂ + τ)) c` with `c` free of `z₃` gives
`S(a, b, Y, t) = (t − (λY + τ)) · c(a, b, Y, 0)`. -/
theorem aeval_four_of_dvd {S c : MvPolynomial (Fin 4) K} {lam τ : K}
    (hS : S = (X 3 - (C lam * X 2 + C τ)) * c) (hc : (3 : Fin 4) ∉ c.vars) (a b Y t : A) :
    aeval ![a, b, Y, t] S =
      (t - (algebraMap K A lam * Y + algebraMap K A τ)) * aeval ![a, b, Y, 0] c := by
  have e : ∀ s : A, (![a, b, Y, s] : Fin 4 → A) = update ![a, b, Y, 0] 3 s := by
    intro s; funext k; fin_cases k <;> simp [update]
  rw [hS, map_mul, e t, aeval_update_eq_self_of_notMem hc]
  simp [update]

/-- `S ≠ 0` divisible by `z₃ − (λ z₂ + τ)`: the cofactor is nonzero and free of `z₃`. -/
theorem cofactor_of_dvd {S : MvPolynomial (Fin 4) K} (hS : MA4 S) (hS0 : S ≠ 0) {lam τ : K}
    (h : (X 3 - (C lam * X 2 + C τ)) ∣ S) :
    ∃ c, S = (X 3 - (C lam * X 2 + C τ)) * c ∧ c ≠ 0 ∧ (3 : Fin 4) ∉ c.vars := by
  obtain ⟨c, hc⟩ := h
  have hc0 : c ≠ 0 := by rintro rfl; exact hS0 (by rw [hc, mul_zero])
  refine ⟨c, hc, hc0, fun hm ↦ ?_⟩
  have hl0 : (X 3 - (C lam * X 2 + C τ) : MvPolynomial (Fin 4) K) ≠ 0 := by
    intro h0
    have := congrArg (fun q ↦ pderiv (3 : Fin 4) q) h0
    simp [pderiv_X] at this
  have hdeg := hS 3
  rw [hc, degreeOf_mul_eq hl0 hc0] at hdeg
  have h1 : 0 < (X 3 - (C lam * X 2 + C τ) : MvPolynomial (Fin 4) K).degreeOf 3 := by
    apply O2ConjSInfra.degreeOf_pos_of_mem_vars
    by_contra hn
    have := pderiv_eq_zero_of_notMem_vars hn
    simp [pderiv_X] at this
  have h2 := O2ConjSInfra.degreeOf_pos_of_mem_vars hm
  omega

variable {L : Type*} [Field L] [Algebra K L]

/-- A coincidence lower cube with reduced rule `S` at `(a, b, w)`: its slope and solved value. -/
theorem lo_of_coinc {P : MvPolynomial (Fin 8) K} {z : Fin 11 → L} {ℓ : Fin 4} {κ a b w : L}
    {S : MvPolynomial (Fin 4) K} (hS : MA4 S)
    (h : ∀ t, aeval (loPt z ℓ t) P = κ * aeval ![a, b, w, t] S) (hκ : κ ≠ 0)
    (hh : aeval ![a, b, w] (hi3 S) ≠ 0) :
    loA P z ℓ ≠ 0 ∧ loVal P z ℓ = -aeval ![a, b, w] (lo3 S) / aeval ![a, b, w] (hi3 S) := by
  have hB : loB P z ℓ = κ * aeval ![a, b, w] (lo3 S) := by
    rw [loB, h, aeval_four hS]; ring
  have hA : loA P z ℓ = κ * aeval ![a, b, w] (hi3 S) := by
    rw [loA, hB, h, aeval_four hS]; ring
  refine ⟨by rw [hA]; exact mul_ne_zero hκ hh, ?_⟩
  rw [loVal, hA, hB]
  field_simp

/-- A coincidence lower cube whose reduced rule is divisible by `z₃ − β(z₂)`: solved value
`β(w)`. -/
theorem lo_of_coinc_dvd {P : MvPolynomial (Fin 8) K} {z : Fin 11 → L} {ℓ : Fin 4} {κ a b w : L}
    {S c : MvPolynomial (Fin 4) K} {lam τ : K} (hSc : S = (X 3 - (C lam * X 2 + C τ)) * c)
    (hc : (3 : Fin 4) ∉ c.vars)
    (h : ∀ t, aeval (loPt z ℓ t) P = κ * aeval ![a, b, w, t] S) (hκ : κ ≠ 0)
    (hh : aeval ![a, b, w, 0] c ≠ 0) :
    loA P z ℓ ≠ 0 ∧ loVal P z ℓ = algebraMap K L lam * w + algebraMap K L τ := by
  have hB : loB P z ℓ = κ * (-(algebraMap K L lam * w + algebraMap K L τ)) *
      aeval ![a, b, w, 0] c := by
    rw [loB, h, aeval_four_of_dvd hSc hc]; ring
  have hA : loA P z ℓ = κ * aeval ![a, b, w, 0] c := by
    rw [loA, hB, h, aeval_four_of_dvd hSc hc]; ring
  refine ⟨by rw [hA]; exact mul_ne_zero hκ hh, ?_⟩
  rw [loVal, hA, hB]
  field_simp

/-- **Comparison of two coincidence upper cubes** (Proposition 17.3, `T₃ = T₄`): if upper cubes
`i`, `j` reduce to `S` at `(a, b, Y)` and to `T` at `(c, d, Y)` with nonzero factors, then the
roots agree in cleared form. -/
theorem cross_of_coinc [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hG : GenericAgree (evalP P)) {z : Fin 11 → L} (hA : ∀ ℓ, loA P z ℓ ≠ 0) {i j : Fin 4}
    {S T : MvPolynomial (Fin 4) K} (hS : MA4 S) (hT : MA4 T) {ci cj a b c d Y : L}
    (hi : ∀ t, aeval (upPt P z i t) P = ci * aeval ![a, b, Y, t] S)
    (hj : ∀ t, aeval (upPt P z j t) P = cj * aeval ![c, d, Y, t] T) (hci : ci ≠ 0)
    (hcj : cj ≠ 0) :
    aeval ![a, b, Y] (lo3 S) * aeval ![c, d, Y] (hi3 T) =
      aeval ![c, d, Y] (lo3 T) * aeval ![a, b, Y] (hi3 S) := by
  have h := family_cross hP hG hA i j
  simp only [upB, upA, hi, hj, aeval_four hS, aeval_four hT] at h
  have : ci * cj * (aeval ![a, b, Y] (lo3 S) * aeval ![c, d, Y] (hi3 T) -
      aeval ![c, d, Y] (lo3 T) * aeval ![a, b, Y] (hi3 S)) = 0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hci hcj))

/-- **Vanishing on the reading cube** (Lemma 23.1 item 4): if upper cube `i` reduces to
`S = (z₃ − β(z₂)) c` at `(a, b, Y)` with `c(a, b, Y) ≠ 0`, then every other upper cube `j`
vanishes at the top `β(Y)`, whether or not its own pivot is zero. -/
theorem vanish_of_coinc [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hG : GenericAgree (evalP P)) {z : Fin 11 → L} (hA : ∀ ℓ, loA P z ℓ ≠ 0) {i : Fin 4}
    (j : Fin 4) {S c : MvPolynomial (Fin 4) K} {lam τ : K}
    (hSc : S = (X 3 - (C lam * X 2 + C τ)) * c) (hc : (3 : Fin 4) ∉ c.vars) {ci a b Y : L}
    (hi : ∀ t, aeval (upPt P z i t) P = ci * aeval ![a, b, Y, t] S) (hci : ci ≠ 0)
    (hcY : aeval ![a, b, Y, 0] c ≠ 0) :
    aeval (upPt P z j (algebraMap K L lam * Y + algebraMap K L τ)) P = 0 := by
  have h := family_cross hP hG hA i j
  simp only [upB, upA, hi, aeval_four_of_dvd hSc hc] at h
  rw [aeval_upPt_affine hP]
  have : ci * aeval ![a, b, Y, 0] c *
      (upB P z j + (algebraMap K L lam * Y + algebraMap K L τ) * upA P z j) = 0 := by
    simp only [upA, upB]; linear_combination -h
  exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hci hcY)

end Engine

/-- A generic lower cube (seven distinct data variables `φ 0, …, φ 6`): its constant term and
slope are renamings of `zs 7 P` and `∂₇ P`. -/
theorem lo_generic {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {z : Fin 11 → RatFn (Fin 11) K}
    {ℓ : Fin 4} {φ : Fin 8 → Fin 11} (hpt : ∀ t, loPt z ℓ t = update (fun j ↦ xvar (φ j)) 7 t) :
    loB P z ℓ = algebraMap _ _ (rename φ (zs 7 P)) ∧
      loA P z ℓ = algebraMap _ _ (rename φ (pderiv 7 P)) := by
  obtain ⟨he, h7⟩ := (aff_of_degreeOf_le (hP 7)).eq
  have hz : (7 : Fin 8) ∉ (zs 7 P).vars := notMem_vars_zs_self 7 P
  have hB : loB P z ℓ = algebraMap _ _ (rename φ (zs 7 P)) := by
    rw [loB, hpt, ← aeval_xvar, zs, ← AlgHom.comp_apply, comp_aeval]
    refine congrArg (fun v ↦ aeval v P) ?_
    funext k; by_cases hk : k = 7
    · subst hk; simp
    · simp [update_of_ne hk]
  refine ⟨hB, ?_⟩
  have h1 : aeval (update (fun j ↦ (xvar (φ j) : RatFn (Fin 11) K)) 7 1) P =
      aeval (fun j ↦ (xvar (φ j) : RatFn (Fin 11) K)) (pderiv 7 P) +
        aeval (fun j ↦ (xvar (φ j) : RatFn (Fin 11) K)) (zs 7 P) := by
    conv_lhs => rw [he]
    rw [map_add, map_mul, aeval_X, update_self, one_mul, aeval_update_eq_self_of_notMem h7,
      aeval_update_eq_self_of_notMem hz]
  rw [loA, hB, hpt, h1, ← aeval_xvar, ← aeval_xvar]
  ring

theorem loVal_eq_ratio {P : MvPolynomial (Fin 8) K} {z : Fin 11 → RatFn (Fin 11) K} {ℓ : Fin 4}
    {N D : MvPolynomial (Fin 11) K} (hB : loB P z ℓ = algebraMap _ _ N)
    (hA : loA P z ℓ = algebraMap _ _ D) : loVal P z ℓ = ratio (-N) D := by
  rw [loVal, hB, hA, ratio, map_neg]

theorem aeval_xv3 (a b c : Fin 11) (q : MvPolynomial (Fin 3) K) :
    aeval ![(xvar a : RatFn (Fin 11) K), xvar b, xvar c] q = algebraMap _ _ (rename ![a, b, c] q) := by
  rw [← aeval_xvar]
  refine congrArg (fun v ↦ aeval v q) ?_
  funext k; fin_cases k <;> rfl

theorem neg_div_eq_ratio (N D : MvPolynomial (Fin 11) K) :
    -(algebraMap (MvPolynomial (Fin 11) K) (RatFn (Fin 11) K) N) / algebraMap _ _ D =
      ratio (-N) D := by
  rw [ratio, map_neg]

theorem aeval_ne_zero_of_algInd {ι L : Type*} [Field L] [Algebra K L] {ψ : ι → L}
    (h : AlgebraicIndependent K ψ) {q : MvPolynomial ι K} (hq : q ≠ 0) : aeval ψ q ≠ 0 :=
  fun e ↦ hq (h.eq_zero_of_aeval_eq_zero _ e)

theorem aeval_zero3_eq {A : Type*} [CommRing A] [Algebra K A] {c : MvPolynomial (Fin 4) K}
    (hc : (3 : Fin 4) ∉ c.vars) (a b w d : A) : aeval ![a, b, w, 0] c = aeval ![a, b, w, d] c := by
  have e : ∀ s : A, (![a, b, w, s] : Fin 4 → A) = update ![a, b, w, 0] 3 s := by
    intro s; funext k; fin_cases k <;> simp [update]
  rw [e d, aeval_update_eq_self_of_notMem hc]

/-- An affine function of one variable `β(t_k) = λ t_k + τ` is free of every other variable. -/
theorem affine_xv_eq_ratio (lam τ : K) (k : Fin 11) :
    algebraMap K (RatFn (Fin 11) K) lam * xvar k + algebraMap K _ τ =
      ratio (C lam * X k + C τ) 1 := by
  rw [ratio, map_one, div_one, xvar]
  simp [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (RatFn (Fin 11) K)]

theorem aeval_xv4 (a b c d : Fin 11) (q : MvPolynomial (Fin 4) K) :
    aeval ![(xvar a : RatFn (Fin 11) K), xvar b, xvar c, xvar d] q =
      algebraMap _ _ (rename ![a, b, c, d] q) := by
  rw [← aeval_xvar]
  refine congrArg (fun v ↦ aeval v q) ?_
  funext k; fin_cases k <;> rfl

/-- The coefficient of a `β`-divisible rule at four distinct variables is nonzero. -/
theorem aeval_cof_xv_ne_zero {c : MvPolynomial (Fin 4) K} (hc0 : c ≠ 0) (hc3 : (3 : Fin 4) ∉ c.vars)
    (a b w d : Fin 11) (h : Injective ![a, b, w, d]) :
    aeval ![(xvar a : RatFn (Fin 11) K), xvar b, xvar w, 0] c ≠ 0 := by
  rw [aeval_zero3_eq hc3 _ _ _ (xvar d), aeval_xv4]
  exact algebraMap_rat_ne_zero (rename_ne_zero h hc0)

/-- Evaluation of the substitution `subV λ τ d` (`P|_{V_d}`). -/
theorem aeval_aeval_subV {A : Type*} [CommRing A] [Algebra K A] (lam τ : K) (d : Fin 3)
    (ψ : Fin 8 → A) (P : MvPolynomial (Fin 8) K) :
    aeval ψ (aeval (subV lam τ d) P) = aeval (fun k ↦ aeval ψ (subV lam τ d k)) P := by
  rw [← AlgHom.comp_apply, comp_aeval]

/-! ## The transposition `(12)` (Proposition 17.3 (1)) -/

section T12

/-- Data of the transposition `(12)`: `x₂ = x₁`, `x₂₃ = x₁₃`, `x₂₄ = x₁₄`. -/
def pi12 : Fin 11 → Fin 11 := ![0, 1, 1, 3, 4, 5, 6, 7, 6, 7, 10]

def z12 : Fin 11 → RatFn (Fin 11) K := fun k ↦ xvar (pi12 k)

/-- The slots of the generic cubes `134 = 234` (slot 7 is a dummy unused variable). -/
def phi12 : Fin 8 → Fin 11 := ![0, 1, 3, 4, 6, 7, 10, 2]

theorem phi12_injective : Injective phi12 := by decide

theorem phi12_zero : phi12 0 = 0 := rfl

theorem phi12_six : phi12 6 = 10 := rfl

theorem inj_3647 : Injective (![3, 6, 4, 7] : Fin 4 → Fin 11) := by decide

theorem ne0_3647 : ∀ i, (![3, 6, 4, 7] : Fin 4 → Fin 11) i ≠ 0 := by decide

theorem z12_lo0 (t : RatFn (Fin 11) K) :
    loPt (z12 (K := K)) 0 t = ![xvar 0, xvar 1, xvar 1, xvar 3, xvar 5, xvar 6, xvar 6, t] := by
  funext j; fin_cases j <;> rfl

theorem z12_lo1 (t : RatFn (Fin 11) K) :
    loPt (z12 (K := K)) 1 t = ![xvar 0, xvar 1, xvar 1, xvar 4, xvar 5, xvar 7, xvar 7, t] := by
  funext j; fin_cases j <;> rfl

theorem z12_lo2 (t : RatFn (Fin 11) K) :
    loPt (z12 (K := K)) 2 t = update (fun j ↦ xvar (phi12 j)) 7 t := by
  funext j; fin_cases j <;> simp [loPt, loIdx, z12, pi12, phi12, update] <;> rfl

theorem z12_lo3 (t : RatFn (Fin 11) K) :
    loPt (z12 (K := K)) 3 t = update (fun j ↦ xvar (phi12 j)) 7 t := by
  funext j; fin_cases j <;> simp [loPt, loIdx, z12, pi12, phi12, update] <;> rfl

theorem z12_loVal3 (P : MvPolynomial (Fin 8) K) : loVal P (z12 (K := K)) 3 = loVal P (z12 (K := K)) 2 := by
  simp only [loVal, loA, loB, z12_lo2, z12_lo3]

theorem z12_up0 (P : MvPolynomial (Fin 8) K) (t : RatFn (Fin 11) K) :
    upPt P (z12 (K := K)) 0 t = ![xvar 1, xvar 5, xvar 6, xvar 7, loVal P (z12 (K := K)) 0, loVal P (z12 (K := K)) 1, loVal P (z12 (K := K)) 2, t] := by
  funext j; fin_cases j <;> rfl

theorem z12_up2 (P : MvPolynomial (Fin 8) K) (t : RatFn (Fin 11) K) :
    upPt P (z12 (K := K)) 2 t = ![xvar 3, xvar 6, xvar 6, xvar 10, loVal P (z12 (K := K)) 0, loVal P (z12 (K := K)) 2, loVal P (z12 (K := K)) 3, t] := by
  funext j; fin_cases j <;> rfl

theorem z12_up3 (P : MvPolynomial (Fin 8) K) (t : RatFn (Fin 11) K) :
    upPt P (z12 (K := K)) 3 t = ![xvar 4, xvar 7, xvar 7, xvar 10, loVal P (z12 (K := K)) 1, loVal P (z12 (K := K)) 2, loVal P (z12 (K := K)) 3, t] := by
  funext j; fin_cases j <;> rfl

/-- The `(12)` family for a Case Σ rule: the lower cubes `123`, `124` reduce to `S₁` at
`(x, x₁, x₁₃)`, `(x, x₁, x₁₄)`; `134 = 234` are generic. -/
theorem z12_lo0_sigF (f S₁ S₂ S₃ : MvPolynomial (Fin 4) K) (t : RatFn (Fin 11) K) :
    aeval (loPt (z12 (K := K)) 0 t) (w2Poly (sigF f S₁ S₂ S₃)) =
      -((xvar 3 - xvar 1) * (xvar 5 - xvar 6)) * aeval ![xvar 0, xvar 1, xvar 6, t] S₁ := by
  rw [z12_lo0, aeval_sigF_20 _ _ _ _ _ rfl rfl]; rfl

theorem z12_lo1_sigF (f S₁ S₂ S₃ : MvPolynomial (Fin 4) K) (t : RatFn (Fin 11) K) :
    aeval (loPt (z12 (K := K)) 1 t) (w2Poly (sigF f S₁ S₂ S₃)) =
      -((xvar 4 - xvar 1) * (xvar 5 - xvar 7)) * aeval ![xvar 0, xvar 1, xvar 7, t] S₁ := by
  rw [z12_lo1, aeval_sigF_20 _ _ _ _ _ rfl rfl]; rfl

theorem z12_up2_sigF (f S₁ S₂ S₃ : MvPolynomial (Fin 4) K) (t : RatFn (Fin 11) K) :
    aeval (upPt (w2Poly (sigF f S₁ S₂ S₃)) (z12 (K := K)) 2 t) (w2Poly (sigF f S₁ S₂ S₃)) =
      -((xvar 10 - xvar 6) * (loVal (w2Poly (sigF f S₁ S₂ S₃)) (z12 (K := K)) 0 -
        loVal (w2Poly (sigF f S₁ S₂ S₃)) (z12 (K := K)) 2)) *
        aeval ![xvar 3, xvar 6, loVal (w2Poly (sigF f S₁ S₂ S₃)) (z12 (K := K)) 2, t] S₁ := by
  rw [z12_up2, aeval_sigF_20 _ _ _ _ _ rfl (z12_loVal3 _)]
  simp only [Matrix.cons_val]

theorem z12_up3_sigF (f S₁ S₂ S₃ : MvPolynomial (Fin 4) K) (t : RatFn (Fin 11) K) :
    aeval (upPt (w2Poly (sigF f S₁ S₂ S₃)) (z12 (K := K)) 3 t) (w2Poly (sigF f S₁ S₂ S₃)) =
      -((xvar 10 - xvar 7) * (loVal (w2Poly (sigF f S₁ S₂ S₃)) (z12 (K := K)) 1 -
        loVal (w2Poly (sigF f S₁ S₂ S₃)) (z12 (K := K)) 2)) *
        aeval ![xvar 4, xvar 7, loVal (w2Poly (sigF f S₁ S₂ S₃)) (z12 (K := K)) 2, t] S₁ := by
  rw [z12_up3, aeval_sigF_20 _ _ _ _ _ rfl (z12_loVal3 _)]
  simp only [Matrix.cons_val]

/-- Common setup of the `(12)` family: the generic solved value `Y` and the regularity of the
generic cubes. -/
theorem z12_generic {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hv : P.vars = univ) :
    loVal P (z12 (K := K)) 2 = ratio (-rename phi12 (zs 7 P)) (rename phi12 (pderiv 7 P)) ∧
      loA P (z12 (K := K)) 2 ≠ 0 ∧ loA P (z12 (K := K)) 3 ≠ 0 ∧ rename phi12 (pderiv 7 P) ≠ 0 := by
  obtain ⟨hB2, hA2⟩ := lo_generic hP z12_lo2
  obtain ⟨-, hA3⟩ := lo_generic hP z12_lo3
  have hD : rename phi12 (pderiv 7 P) ≠ 0 :=
    rename_ne_zero phi12_injective (pderiv_seven_ne_zero hP hv)
  exact ⟨loVal_eq_ratio hB2 hA2, by rw [hA2]; exact algebraMap_rat_ne_zero hD,
    by rw [hA3]; exact algebraMap_rat_ne_zero hD, hD⟩

/-- **Proposition 17.3 (1), first half** (transposition `(12)`): for a good Case Σ rule with
`∂₃S₁ ≠ 0`, the root of `S₁` at `(x₃, x₁₃, Y)` equals its root at `(x₄, x₁₄, Y)` for independent
arguments, i.e. `crossH S₁ S₁ = 0`. -/
theorem crossH_S₁_eq_zero [CharZero K] {f S₁ S₂ S₃ : MvPolynomial (Fin 4) K} (hS₁ : MA4 S₁)
    (hR : GoodRule (w2Poly (sigF f S₁ S₂ S₃))) (h₁ : pderiv 3 S₁ ≠ 0) : crossH S₁ S₁ = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨hP, hirr, hv, hG⟩ := hR
  obtain ⟨hY, hA2, hA3, hD⟩ := z12_generic hP hv
  have hh : hi3 S₁ ≠ 0 := hi3_ne_zero hS₁ h₁
  obtain ⟨hA0, hV0⟩ := lo_of_coinc hS₁ (z12_lo0_sigF f S₁ S₂ S₃)
    (neg_ne_zero.mpr (mul_ne_zero (xv_sub_ne_zero (by decide)) (xv_sub_ne_zero (by decide))))
    (by rw [aeval_xv3]; exact algebraMap_rat_ne_zero (rename_ne_zero (by decide) hh))
  obtain ⟨hA1, hV1⟩ := lo_of_coinc hS₁ (z12_lo1_sigF f S₁ S₂ S₃)
    (neg_ne_zero.mpr (mul_ne_zero (xv_sub_ne_zero (by decide)) (xv_sub_ne_zero (by decide))))
    (by rw [aeval_xv3]; exact algebraMap_rat_ne_zero (rename_ne_zero (by decide) hh))
  have hA : ∀ ℓ, loA (w2Poly (sigF f S₁ S₂ S₃)) (z12 (K := K)) ℓ ≠ 0 := by
    intro ℓ; fin_cases ℓ
    exacts [hA0, hA1, hA2, hA3]
  -- the lower values of the coincidence cubes are free of `x₃₄`, `Y` is not
  have hdep6 := solvedDep_rename hP phi12_injective
    (solvedDep_of_irreducible hP hirr hv (s := 6) (by decide))
  have hne : ∀ e : Fin 3 → Fin 11, Injective e → (∀ a, e a ≠ phi12 6) →
      ratio (-rename e (lo3 S₁)) (rename e (hi3 S₁)) ≠ loVal (w2Poly (sigF f S₁ S₂ S₃)) (z12 (K := K)) 2 := by
    intro e he he6
    rw [hY]
    refine ratio_ne_ratio (phi12 6) (rename_ne_zero he hh) hD ?_ hdep6
    simp [pderiv_rename_eq_zero he6]
  have hc2 : -((xvar 10 - xvar 6) * (loVal (w2Poly (sigF f S₁ S₂ S₃)) (z12 (K := K)) 0 -
      loVal (w2Poly (sigF f S₁ S₂ S₃)) (z12 (K := K)) 2)) ≠ 0 := by
    refine neg_ne_zero.mpr (mul_ne_zero (xv_sub_ne_zero (by decide)) (sub_ne_zero.mpr ?_))
    rw [hV0, aeval_xv3, aeval_xv3, neg_div_eq_ratio]
    exact hne _ (by decide) (by decide)
  have hc3 : -((xvar 10 - xvar 7) * (loVal (w2Poly (sigF f S₁ S₂ S₃)) (z12 (K := K)) 1 -
      loVal (w2Poly (sigF f S₁ S₂ S₃)) (z12 (K := K)) 2)) ≠ 0 := by
    refine neg_ne_zero.mpr (mul_ne_zero (xv_sub_ne_zero (by decide)) (sub_ne_zero.mpr ?_))
    rw [hV1, aeval_xv3, aeval_xv3, neg_div_eq_ratio]
    exact hne _ (by decide) (by decide)
  have hc := cross_of_coinc hP hG hA hS₁ hS₁ (z12_up2_sigF f S₁ S₂ S₃) (z12_up3_sigF f S₁ S₂ S₃)
    hc2 hc3
  have hdep0 := solvedDep_rename hP phi12_injective
    (solvedDep_of_irreducible hP hirr hv (s := 0) (by decide))
  rw [phi12_zero] at hdep0
  have hind := algInd_cons hD hdep0 ![3, 6, 4, 7] inj_3647 ne0_3647
  rw [← hY] at hind
  have hψ : (Matrix.vecCons (loVal (w2Poly (sigF f S₁ S₂ S₃)) (z12 (K := K)) 2)
      fun i ↦ xvar ((![3, 6, 4, 7] : Fin 4 → Fin 11) i)) =
      ![loVal (w2Poly (sigF f S₁ S₂ S₃)) z12 2, xvar 3, xvar 6, xvar 4, xvar 7] := by
    funext k; fin_cases k <;> rfl
  rw [hψ] at hind
  refine hind.eq_zero_of_aeval_eq_zero _ ?_
  rw [aeval_crossH]
  simp only [Matrix.cons_val]
  linear_combination hc

theorem inj_1567_3410 : Injective (![1, 5, 6, 7, 3, 4, 10] : Fin 7 → Fin 11) := by decide

theorem ne0_1567_3410 : ∀ i, (![1, 5, 6, 7, 3, 4, 10] : Fin 7 → Fin 11) i ≠ 0 := by decide

/-- **Proposition 17.3 (1), second half** (Proposition 19.1 (2) on `V₁` when `S₁ ≠ 0`): for a
good Case Σ rule with `S₁ = (z₃ − (λ z₂ + τ)) c₁ ≠ 0`, the rule vanishes on `V₁`. The reading
cube `up-1` need not be regular (Lemma 23.1 item 4). -/
theorem vanish_V1_of_S₁ [CharZero K] {f S₁ S₂ S₃ : MvPolynomial (Fin 4) K} {lam τ : K}
    (hS₁ : MA4 S₁) (hR : GoodRule (w2Poly (sigF f S₁ S₂ S₃))) (hS0 : S₁ ≠ 0)
    (hd : (X 3 - (C lam * X 2 + C τ)) ∣ S₁) :
    aeval (subV lam τ 0) (w2Poly (sigF f S₁ S₂ S₃)) = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨hP, hirr, hv, hG⟩ := hR
  obtain ⟨c₁, hSc, hc0, hc3⟩ := cofactor_of_dvd hS₁ hS0 hd
  obtain ⟨hY, hA2, hA3, hD⟩ := z12_generic hP hv
  obtain ⟨hA0, hV0⟩ := lo_of_coinc_dvd hSc hc3 (z12_lo0_sigF f S₁ S₂ S₃)
    (neg_ne_zero.mpr (mul_ne_zero (xv_sub_ne_zero (by decide)) (xv_sub_ne_zero (by decide))))
    (aeval_cof_xv_ne_zero hc0 hc3 0 1 6 2 (by decide))
  obtain ⟨hA1, hV1⟩ := lo_of_coinc_dvd hSc hc3 (z12_lo1_sigF f S₁ S₂ S₃)
    (neg_ne_zero.mpr (mul_ne_zero (xv_sub_ne_zero (by decide)) (xv_sub_ne_zero (by decide))))
    (aeval_cof_xv_ne_zero hc0 hc3 0 1 7 2 (by decide))
  have hA : ∀ ℓ, loA (w2Poly (sigF f S₁ S₂ S₃)) (z12 (K := K)) ℓ ≠ 0 := by
    intro ℓ; fin_cases ℓ
    exacts [hA0, hA1, hA2, hA3]
  have hdep6 := solvedDep_rename hP phi12_injective
    (solvedDep_of_irreducible hP hirr hv (s := 6) (by decide))
  rw [phi12_six] at hdep6
  have hc2 : -((xvar 10 - xvar 6) * (loVal (w2Poly (sigF f S₁ S₂ S₃)) (z12 (K := K)) 0 -
      loVal (w2Poly (sigF f S₁ S₂ S₃)) z12 2)) ≠ 0 := by
    refine neg_ne_zero.mpr (mul_ne_zero (xv_sub_ne_zero (by decide)) (sub_ne_zero.mpr ?_))
    rw [hV0, affine_xv_eq_ratio, hY]
    refine ratio_ne_ratio 10 one_ne_zero hD ?_ hdep6
    simp [pderiv_X]
  have hdep0 := solvedDep_rename hP phi12_injective
    (solvedDep_of_irreducible hP hirr hv (s := 0) (by decide))
  rw [phi12_zero] at hdep0
  have hind := algInd_cons hD hdep0 _ inj_1567_3410 ne0_1567_3410
  rw [← hY] at hind
  set Y := loVal (w2Poly (sigF f S₁ S₂ S₃)) (z12 (K := K)) 2 with hYdef
  have hT : (Matrix.vecCons Y fun i ↦ xvar ((![1, 5, 6, 7, 3, 4, 10] : Fin 7 → Fin 11) i)) =
      ![Y, xvar 1, xvar 5, xvar 6, xvar 7, xvar 3, xvar 4, xvar 10] := by
    funext k; fin_cases k <;> rfl
  rw [hT] at hind
  have hcY : aeval ![xvar 3, xvar 6, Y, 0] c₁ ≠ 0 := by
    rw [aeval_zero3_eq hc3 _ _ _ (xvar 4)]
    have h' := hind.comp (![5, 3, 0, 6] : Fin 4 → Fin 8) (by decide)
    have e : (![Y, xvar 1, xvar 5, xvar 6, xvar 7, xvar 3, xvar 4, xvar 10] : Fin 8 → RatFn (Fin 11) K) ∘
        (![5, 3, 0, 6] : Fin 4 → Fin 8) = ![xvar 3, xvar 6, Y, xvar 4] := by
      funext k; fin_cases k <;> rfl
    rw [e] at h'
    exact aeval_ne_zero_of_algInd h' hc0
  have hvan := vanish_of_coinc hP hG hA 0 hSc hc3 (z12_up2_sigF f S₁ S₂ S₃) hc2 hcY
  rw [z12_up0, hV0, hV1] at hvan
  have h' := hind.comp (![1, 2, 3, 4, 5, 6, 0, 7] : Fin 8 → Fin 8) (by decide)
  refine h'.eq_zero_of_aeval_eq_zero _ ?_
  rw [aeval_aeval_subV]
  refine (congrArg (fun v ↦ aeval v (w2Poly (sigF f S₁ S₂ S₃))) ?_).trans hvan
  funext k; fin_cases k <;> simp [subV, Y]

end T12

/-! ## The transposition `(23)` (Proposition 17.3 (3)) -/

section T23

/-- Data of the transposition `(23)`: `x₃ = x₂`, `x₁₃ = x₁₂`, `x₃₄ = x₂₄`. -/
def pi23 : Fin 11 → Fin 11 := ![0, 1, 2, 2, 4, 5, 5, 7, 8, 9, 9]

def z23 : Fin 11 → RatFn (Fin 11) K := fun k ↦ xvar (pi23 k)

/-- The slots of the generic cubes `124 = 134` (slot 7 is a dummy unused variable). -/
def phi23 : Fin 8 → Fin 11 := ![0, 1, 2, 4, 5, 7, 9, 3]

theorem phi23_injective : Injective phi23 := by decide

theorem phi23_zero : phi23 0 = 0 := rfl

theorem phi23_five : phi23 5 = 7 := rfl

theorem z23_lo0 (t : RatFn (Fin 11) K) :
    loPt (z23 (K := K)) 0 t = ![xvar 0, xvar 1, xvar 2, xvar 2, xvar 5, xvar 5, xvar 8, t] := by
  funext j; fin_cases j <;> rfl

theorem z23_lo3 (t : RatFn (Fin 11) K) :
    loPt (z23 (K := K)) 3 t = ![xvar 0, xvar 2, xvar 2, xvar 4, xvar 8, xvar 9, xvar 9, t] := by
  funext j; fin_cases j <;> rfl

theorem z23_lo1 (t : RatFn (Fin 11) K) :
    loPt (z23 (K := K)) 1 t = update (fun j ↦ xvar (phi23 j)) 7 t := by
  funext j; fin_cases j <;> simp [loPt, loIdx, z23, pi23, phi23, update] <;> rfl

theorem z23_lo2 (t : RatFn (Fin 11) K) :
    loPt (z23 (K := K)) 2 t = update (fun j ↦ xvar (phi23 j)) 7 t := by
  funext j; fin_cases j <;> simp [loPt, loIdx, z23, pi23, phi23, update] <;> rfl

theorem z23_loVal2 (P : MvPolynomial (Fin 8) K) : loVal P (z23 (K := K)) 2 = loVal P (z23 (K := K)) 1 := by
  simp only [loVal, loA, loB, z23_lo1, z23_lo2]

theorem z23_up0 (P : MvPolynomial (Fin 8) K) (t : RatFn (Fin 11) K) :
    upPt P (z23 (K := K)) 0 t = ![xvar 1, xvar 5, xvar 5, xvar 7, loVal P (z23 (K := K)) 0, loVal P (z23 (K := K)) 1, loVal P (z23 (K := K)) 2, t] := by
  funext j; fin_cases j <;> rfl

theorem z23_up1 (P : MvPolynomial (Fin 8) K) (t : RatFn (Fin 11) K) :
    upPt P (z23 (K := K)) 1 t = ![xvar 2, xvar 5, xvar 8, xvar 9, loVal P (z23 (K := K)) 0, loVal P (z23 (K := K)) 1, loVal P (z23 (K := K)) 3, t] := by
  funext j; fin_cases j <;> rfl

theorem z23_up3 (P : MvPolynomial (Fin 8) K) (t : RatFn (Fin 11) K) :
    upPt P (z23 (K := K)) 3 t = ![xvar 4, xvar 7, xvar 9, xvar 9, loVal P (z23 (K := K)) 1, loVal P (z23 (K := K)) 2, loVal P (z23 (K := K)) 3, t] := by
  funext j; fin_cases j <;> rfl

theorem z23_lo0_sigF (f S₁ S₂ S₃ : MvPolynomial (Fin 4) K) (t : RatFn (Fin 11) K) :
    aeval (loPt (z23 (K := K)) 0 t) (w2Poly (sigF f S₁ S₂ S₃)) =
      -((xvar 1 - xvar 2) * (xvar 8 - xvar 5)) * aeval ![xvar 0, xvar 2, xvar 5, t] S₃ := by
  rw [z23_lo0, aeval_sigF_02 _ _ _ _ _ rfl rfl]; rfl

theorem z23_lo3_sigF (f S₁ S₂ S₃ : MvPolynomial (Fin 4) K) (t : RatFn (Fin 11) K) :
    aeval (loPt (z23 (K := K)) 3 t) (w2Poly (sigF f S₁ S₂ S₃)) =
      -((xvar 4 - xvar 2) * (xvar 8 - xvar 9)) * aeval ![xvar 0, xvar 2, xvar 9, t] S₁ := by
  rw [z23_lo3, aeval_sigF_20 _ _ _ _ _ rfl rfl]; rfl

theorem z23_up0_sigF (f S₁ S₂ S₃ : MvPolynomial (Fin 4) K) (t : RatFn (Fin 11) K) :
    aeval (upPt (w2Poly (sigF f S₁ S₂ S₃)) (z23 (K := K)) 0 t) (w2Poly (sigF f S₁ S₂ S₃)) =
      -((xvar 7 - xvar 5) * (loVal (w2Poly (sigF f S₁ S₂ S₃)) (z23 (K := K)) 0 -
        loVal (w2Poly (sigF f S₁ S₂ S₃)) (z23 (K := K)) 1)) *
        aeval ![xvar 1, xvar 5, loVal (w2Poly (sigF f S₁ S₂ S₃)) (z23 (K := K)) 1, t] S₁ := by
  rw [z23_up0, aeval_sigF_20 _ _ _ _ _ rfl (z23_loVal2 _)]
  simp only [Matrix.cons_val]

theorem z23_up3_sigF (f S₁ S₂ S₃ : MvPolynomial (Fin 4) K) (t : RatFn (Fin 11) K) :
    aeval (upPt (w2Poly (sigF f S₁ S₂ S₃)) (z23 (K := K)) 3 t) (w2Poly (sigF f S₁ S₂ S₃)) =
      -((xvar 7 - xvar 9) * (loVal (w2Poly (sigF f S₁ S₂ S₃)) (z23 (K := K)) 3 -
        loVal (w2Poly (sigF f S₁ S₂ S₃)) (z23 (K := K)) 1)) *
        aeval ![xvar 4, xvar 9, loVal (w2Poly (sigF f S₁ S₂ S₃)) (z23 (K := K)) 1, t] S₃ := by
  rw [z23_up3, aeval_sigF_02 _ _ _ _ _ rfl (z23_loVal2 _)]
  simp only [Matrix.cons_val]

theorem z23_generic {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hv : P.vars = univ) :
    loVal P (z23 (K := K)) 1 = ratio (-rename phi23 (zs 7 P)) (rename phi23 (pderiv 7 P)) ∧
      loA P (z23 (K := K)) 1 ≠ 0 ∧ loA P (z23 (K := K)) 2 ≠ 0 ∧ rename phi23 (pderiv 7 P) ≠ 0 := by
  obtain ⟨hB1, hA1⟩ := lo_generic hP z23_lo1
  obtain ⟨-, hA2⟩ := lo_generic hP z23_lo2
  have hD : rename phi23 (pderiv 7 P) ≠ 0 :=
    rename_ne_zero phi23_injective (pderiv_seven_ne_zero hP hv)
  exact ⟨loVal_eq_ratio hB1 hA1, by rw [hA1]; exact algebraMap_rat_ne_zero hD,
    by rw [hA2]; exact algebraMap_rat_ne_zero hD, hD⟩

theorem inj_1549 : Injective (![1, 5, 4, 9] : Fin 4 → Fin 11) := by decide

theorem ne0_1549 : ∀ i, (![1, 5, 4, 9] : Fin 4 → Fin 11) i ≠ 0 := by decide

/-- **Proposition 17.3 (3), first half** (transposition `(23)`): for a good Case Σ rule with
`∂₃S₁ ≠ 0 ≠ ∂₃S₃`, the root of `S₁` at `(x₁, x₁₂, Y)` equals the root of `S₃` at `(x₄, x₂₄, Y)`
for independent arguments: `crossH S₁ S₃ = 0`. -/
theorem crossH_S₁_S₃_eq_zero [CharZero K] {f S₁ S₂ S₃ : MvPolynomial (Fin 4) K} (hS₁ : MA4 S₁)
    (hS₃ : MA4 S₃) (hR : GoodRule (w2Poly (sigF f S₁ S₂ S₃))) (h₁ : pderiv 3 S₁ ≠ 0)
    (h₃ : pderiv 3 S₃ ≠ 0) : crossH S₁ S₃ = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨hP, hirr, hv, hG⟩ := hR
  obtain ⟨hY, hA1, hA2, hD⟩ := z23_generic hP hv
  have hh1 : hi3 S₁ ≠ 0 := hi3_ne_zero hS₁ h₁
  have hh3 : hi3 S₃ ≠ 0 := hi3_ne_zero hS₃ h₃
  obtain ⟨hA0, hV0⟩ := lo_of_coinc hS₃ (z23_lo0_sigF f S₁ S₂ S₃)
    (neg_ne_zero.mpr (mul_ne_zero (xv_sub_ne_zero (by decide)) (xv_sub_ne_zero (by decide))))
    (by rw [aeval_xv3]; exact algebraMap_rat_ne_zero (rename_ne_zero (by decide) hh3))
  obtain ⟨hA3, hV3⟩ := lo_of_coinc hS₁ (z23_lo3_sigF f S₁ S₂ S₃)
    (neg_ne_zero.mpr (mul_ne_zero (xv_sub_ne_zero (by decide)) (xv_sub_ne_zero (by decide))))
    (by rw [aeval_xv3]; exact algebraMap_rat_ne_zero (rename_ne_zero (by decide) hh1))
  have hA : ∀ ℓ, loA (w2Poly (sigF f S₁ S₂ S₃)) (z23 (K := K)) ℓ ≠ 0 := by
    intro ℓ; fin_cases ℓ
    exacts [hA0, hA1, hA2, hA3]
  have hdep5 := solvedDep_rename hP phi23_injective
    (solvedDep_of_irreducible hP hirr hv (s := 5) (by decide))
  rw [phi23_five] at hdep5
  have hne : ∀ (S : MvPolynomial (Fin 4) K) (e : Fin 3 → Fin 11), hi3 S ≠ 0 → Injective e →
      (∀ a, e a ≠ 7) →
      ratio (-rename e (lo3 S)) (rename e (hi3 S)) ≠ loVal (w2Poly (sigF f S₁ S₂ S₃)) (z23 (K := K)) 1 := by
    intro S e hS he he7
    rw [hY]
    refine ratio_ne_ratio 7 (rename_ne_zero he hS) hD ?_ hdep5
    simp [pderiv_rename_eq_zero he7]
  have hc0 : -((xvar 7 - xvar 5) * (loVal (w2Poly (sigF f S₁ S₂ S₃)) (z23 (K := K)) 0 -
      loVal (w2Poly (sigF f S₁ S₂ S₃)) (z23 (K := K)) 1)) ≠ 0 := by
    refine neg_ne_zero.mpr (mul_ne_zero (xv_sub_ne_zero (by decide)) (sub_ne_zero.mpr ?_))
    rw [hV0, aeval_xv3, aeval_xv3, neg_div_eq_ratio]
    exact hne _ _ hh3 (by decide) (by decide)
  have hc3 : -((xvar 7 - xvar 9) * (loVal (w2Poly (sigF f S₁ S₂ S₃)) (z23 (K := K)) 3 -
      loVal (w2Poly (sigF f S₁ S₂ S₃)) (z23 (K := K)) 1)) ≠ 0 := by
    refine neg_ne_zero.mpr (mul_ne_zero (xv_sub_ne_zero (by decide)) (sub_ne_zero.mpr ?_))
    rw [hV3, aeval_xv3, aeval_xv3, neg_div_eq_ratio]
    exact hne _ _ hh1 (by decide) (by decide)
  have hc := cross_of_coinc hP hG hA hS₁ hS₃ (z23_up0_sigF f S₁ S₂ S₃) (z23_up3_sigF f S₁ S₂ S₃)
    hc0 hc3
  have hdep0 := solvedDep_rename hP phi23_injective
    (solvedDep_of_irreducible hP hirr hv (s := 0) (by decide))
  rw [phi23_zero] at hdep0
  have hind := algInd_cons hD hdep0 ![1, 5, 4, 9] inj_1549 ne0_1549
  rw [← hY] at hind
  have hψ : (Matrix.vecCons (loVal (w2Poly (sigF f S₁ S₂ S₃)) (z23 (K := K)) 1)
      fun i ↦ xvar ((![1, 5, 4, 9] : Fin 4 → Fin 11) i)) =
      ![loVal (w2Poly (sigF f S₁ S₂ S₃)) (z23 (K := K)) 1, xvar 1, xvar 5, xvar 4, xvar 9] := by
    funext k; fin_cases k <;> rfl
  rw [hψ] at hind
  refine hind.eq_zero_of_aeval_eq_zero _ ?_
  rw [aeval_crossH]
  simp only [Matrix.cons_val]
  linear_combination hc

theorem inj_2589_147 : Injective (![2, 5, 8, 9, 1, 4, 7] : Fin 7 → Fin 11) := by decide

theorem ne0_2589_147 : ∀ i, (![2, 5, 8, 9, 1, 4, 7] : Fin 7 → Fin 11) i ≠ 0 := by decide

/-- **Proposition 17.3 (3), second half** (Proposition 19.1 (2) on `V₂` when `S₁, S₃ ≠ 0`):
`T₂ = T₁` with `y₁₂₃ = β(x₁₂)`, `y₂₃₄ = β(x₂₄)`. -/
theorem vanish_V2_of_S₁_S₃ [CharZero K] {f S₁ S₂ S₃ : MvPolynomial (Fin 4) K} {lam τ : K}
    (hS₁ : MA4 S₁) (hS₃ : MA4 S₃) (hR : GoodRule (w2Poly (sigF f S₁ S₂ S₃))) (hS10 : S₁ ≠ 0)
    (hS30 : S₃ ≠ 0) (hd₁ : (X 3 - (C lam * X 2 + C τ)) ∣ S₁)
    (hd₃ : (X 3 - (C lam * X 2 + C τ)) ∣ S₃) :
    aeval (subV lam τ 1) (w2Poly (sigF f S₁ S₂ S₃)) = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨hP, hirr, hv, hG⟩ := hR
  obtain ⟨c₁, hSc₁, hc₁0, hc₁3⟩ := cofactor_of_dvd hS₁ hS10 hd₁
  obtain ⟨c₃, hSc₃, hc₃0, hc₃3⟩ := cofactor_of_dvd hS₃ hS30 hd₃
  obtain ⟨hY, hA1, hA2, hD⟩ := z23_generic hP hv
  obtain ⟨hA0, hV0⟩ := lo_of_coinc_dvd hSc₃ hc₃3 (z23_lo0_sigF f S₁ S₂ S₃)
    (neg_ne_zero.mpr (mul_ne_zero (xv_sub_ne_zero (by decide)) (xv_sub_ne_zero (by decide))))
    (aeval_cof_xv_ne_zero hc₃0 hc₃3 0 2 5 1 (by decide))
  obtain ⟨hA3, hV3⟩ := lo_of_coinc_dvd hSc₁ hc₁3 (z23_lo3_sigF f S₁ S₂ S₃)
    (neg_ne_zero.mpr (mul_ne_zero (xv_sub_ne_zero (by decide)) (xv_sub_ne_zero (by decide))))
    (aeval_cof_xv_ne_zero hc₁0 hc₁3 0 2 9 1 (by decide))
  have hA : ∀ ℓ, loA (w2Poly (sigF f S₁ S₂ S₃)) (z23 (K := K)) ℓ ≠ 0 := by
    intro ℓ; fin_cases ℓ
    exacts [hA0, hA1, hA2, hA3]
  have hdep5 := solvedDep_rename hP phi23_injective
    (solvedDep_of_irreducible hP hirr hv (s := 5) (by decide))
  rw [phi23_five] at hdep5
  have hc0 : -((xvar 7 - xvar 5) * (loVal (w2Poly (sigF f S₁ S₂ S₃)) (z23 (K := K)) 0 -
      loVal (w2Poly (sigF f S₁ S₂ S₃)) (z23 (K := K)) 1)) ≠ 0 := by
    refine neg_ne_zero.mpr (mul_ne_zero (xv_sub_ne_zero (by decide)) (sub_ne_zero.mpr ?_))
    rw [hV0, affine_xv_eq_ratio, hY]
    refine ratio_ne_ratio 7 one_ne_zero hD ?_ hdep5
    simp [pderiv_X]
  have hdep0 := solvedDep_rename hP phi23_injective
    (solvedDep_of_irreducible hP hirr hv (s := 0) (by decide))
  rw [phi23_zero] at hdep0
  have hind := algInd_cons hD hdep0 _ inj_2589_147 ne0_2589_147
  rw [← hY] at hind
  set Y := loVal (w2Poly (sigF f S₁ S₂ S₃)) (z23 (K := K)) 1 with hYdef
  have hT : (Matrix.vecCons Y fun i ↦ xvar ((![2, 5, 8, 9, 1, 4, 7] : Fin 7 → Fin 11) i)) =
      ![Y, xvar 2, xvar 5, xvar 8, xvar 9, xvar 1, xvar 4, xvar 7] := by
    funext k; fin_cases k <;> rfl
  rw [hT] at hind
  have hcY : aeval ![xvar 1, xvar 5, Y, 0] c₁ ≠ 0 := by
    rw [aeval_zero3_eq hc₁3 _ _ _ (xvar 2)]
    have h' := hind.comp (![5, 2, 0, 1] : Fin 4 → Fin 8) (by decide)
    have e : (![Y, xvar 2, xvar 5, xvar 8, xvar 9, xvar 1, xvar 4, xvar 7] : Fin 8 → RatFn (Fin 11) K) ∘
        (![5, 2, 0, 1] : Fin 4 → Fin 8) = ![xvar 1, xvar 5, Y, xvar 2] := by
      funext k; fin_cases k <;> rfl
    rw [e] at h'
    exact aeval_ne_zero_of_algInd h' hc₁0
  have hvan := vanish_of_coinc hP hG hA 1 hSc₁ hc₁3 (z23_up0_sigF f S₁ S₂ S₃) hc0 hcY
  rw [z23_up1, hV0, hV3] at hvan
  have h' := hind.comp (![1, 2, 3, 4, 5, 0, 6, 7] : Fin 8 → Fin 8) (by decide)
  refine h'.eq_zero_of_aeval_eq_zero _ ?_
  rw [aeval_aeval_subV]
  refine (congrArg (fun v ↦ aeval v (w2Poly (sigF f S₁ S₂ S₃))) ?_).trans hvan
  funext k; fin_cases k <;> simp [subV, Y]

end T23

/-! ## The reversal: `(34)` from `(12)`, `V₃` from `V₁` -/

section Reversal

theorem goodRule_reversed {f S₁ S₂ S₃ : MvPolynomial (Fin 4) K} (hf : MA4 f) (h1 : MA4 S₁)
    (h2 : MA4 S₂) (h3 : MA4 S₃) (hR : GoodRule (w2Poly (sigF f S₁ S₂ S₃))) :
    GoodRule (w2Poly (sigF (-(f + S₁ + S₂ + S₃)) S₃ S₂ S₁)) := by
  rw [← rename_gen_two_w2Poly_sigF hf h1 h2 h3]
  exact (goodRule_rename_gen_two_iff _).mpr hR

/-- `V₁` of the reversed rule is the reversal of `V₃`. -/
theorem aeval_subV0_rename_gen_two (lam τ : K) (P : MvPolynomial (Fin 8) K) :
    aeval (subV lam τ 0) (rename (Symmetry.gen 2) P) =
      rename (Symmetry.gen 2) (aeval (subV lam τ 2) P) := by
  rw [aeval_rename, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun v ↦ aeval v P) ?_
  funext k
  fin_cases k <;> simp [subV, Symmetry.gen, Symmetry.genFun, update]

/-- **Proposition 17.3 (2)** (transposition `(34)`, by the reversal): `crossH S₃ S₃ = 0`. -/
theorem crossH_S₃_eq_zero [CharZero K] {f S₁ S₂ S₃ : MvPolynomial (Fin 4) K} (hf : MA4 f)
    (hS₁ : MA4 S₁) (hS₂ : MA4 S₂) (hS₃ : MA4 S₃) (hR : GoodRule (w2Poly (sigF f S₁ S₂ S₃)))
    (h₃ : pderiv 3 S₃ ≠ 0) : crossH S₃ S₃ = 0 :=
  crossH_S₁_eq_zero hS₃ (goodRule_reversed hf hS₁ hS₂ hS₃ hR) h₃

/-- Proposition 19.1 (2) on `V₃` when `S₃ ≠ 0` (the reversal of `vanish_V1_of_S₁`). -/
theorem vanish_V3_of_S₃ [CharZero K] {f S₁ S₂ S₃ : MvPolynomial (Fin 4) K} {lam τ : K}
    (hf : MA4 f) (hS₁ : MA4 S₁) (hS₂ : MA4 S₂) (hS₃ : MA4 S₃)
    (hR : GoodRule (w2Poly (sigF f S₁ S₂ S₃))) (hS0 : S₃ ≠ 0)
    (hd : (X 3 - (C lam * X 2 + C τ)) ∣ S₃) :
    aeval (subV lam τ 2) (w2Poly (sigF f S₁ S₂ S₃)) = 0 := by
  have h := vanish_V1_of_S₁ hS₃ (goodRule_reversed hf hS₁ hS₂ hS₃ hR) hS0 hd
  rw [← rename_gen_two_w2Poly_sigF hf hS₁ hS₂ hS₃, aeval_subV0_rename_gen_two] at h
  exact (map_eq_zero_iff _ (rename_injective _ (Symmetry.gen 2).injective)).mp h

end Reversal

/-! ## A common graph -/

theorem isCoprime_graph {p q r s : K} (h : p * s - q * r ≠ 0 ∨ (p = 0 ∧ r = 0 ∧ q ≠ 0)) :
    IsCoprime (C p * X 2 + C q : MvPolynomial (Fin 4) K) (C r * X 2 + C s) := by
  rcases h with h | ⟨rfl, rfl, hq⟩
  · have hδ : r * q - p * s ≠ 0 := by intro h0; apply h; linear_combination -h0
    refine ⟨C (r / (r * q - p * s)), C (-p / (r * q - p * s)), ?_⟩
    have h1 : r / (r * q - p * s) * q + -p / (r * q - p * s) * s = 1 := by
      field_simp; ring
    have h2 : r / (r * q - p * s) * p + -p / (r * q - p * s) * r = 0 := by ring
    calc (C (r / (r * q - p * s)) : MvPolynomial (Fin 4) K) * (C p * X 2 + C q) +
          C (-p / (r * q - p * s)) * (C r * X 2 + C s)
        = C (r / (r * q - p * s) * p + -p / (r * q - p * s) * r) * X 2 +
            C (r / (r * q - p * s) * q + -p / (r * q - p * s) * s) := by
          simp only [map_add, map_mul]; ring
      _ = 1 := by rw [h1, h2]; simp
  · refine ⟨C q⁻¹, 0, ?_⟩
    simp only [map_zero, zero_mul, zero_add, zero_mul, add_zero, ← map_mul, inv_mul_cancel₀ hq,
      map_one]

/-- **A common root gives a common graph**: if `S = g · b` with `b` a `GraphB` and `g` free of
`z₃`, `S ≠ 0`, and `T` has the same root in `z₃` as `S` (cleared), then `b ∣ T`. -/
theorem dvd_of_sameRoot {S T g b : MvPolynomial (Fin 4) K} (hT : MA4 T) (hb : GraphB b)
    (hS : S = g * b) (hg3 : (3 : Fin 4) ∉ g.vars) (hS0 : S ≠ 0)
    (h : zs 3 S * pderiv 3 T = zs 3 T * pderiv 3 S) : b ∣ T := by
  obtain ⟨p, q, r, s, rfl, hΔ⟩ := hb
  have hg0 : g ≠ 0 := by rintro rfl; exact hS0 (by rw [hS, zero_mul])
  have hzs : zs 3 S = g * (C r * X 2 + C s) := by
    rw [hS, map_mul, zs, aeval_update_X_self_of_notMem hg3]
    simp [update]
  have hpd : pderiv 3 S = g * (C p * X 2 + C q) := by
    rw [hS, pderiv_mul, pderiv_eq_zero_of_notMem_vars hg3]
    simp [pderiv_X]
  rw [hzs, hpd] at h
  have h' : (C r * X 2 + C s) * pderiv 3 T = zs 3 T * (C p * X 2 + C q) := by
    have : g * ((C r * X 2 + C s) * pderiv 3 T - zs 3 T * (C p * X 2 + C q)) = 0 := by
      linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hg0)
  have hb1 : (C p * X 2 + C q : MvPolynomial (Fin 4) K) ≠ 0 := by
    intro h0
    have hp : p = 0 := by
      have := congrArg (pderiv (2 : Fin 4)) h0
      simpa [pderiv_X] using this
    subst hp
    have hq : q = 0 := by simpa using h0
    subst hq
    rcases hΔ with h | h
    · exact h (by ring)
    · exact h.2.2 rfl
  obtain ⟨m, hm⟩ : (C p * X 2 + C q) ∣ pderiv 3 T :=
    (isCoprime_graph hΔ).dvd_of_dvd_mul_left ⟨zs 3 T, by linear_combination h'⟩
  have hz : zs 3 T = (C r * X 2 + C s) * m := by
    rw [hm] at h'
    have : (C p * X 2 + C q) * ((C r * X 2 + C s) * m - zs 3 T) = 0 := by
      linear_combination h'
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb1)).symm
  obtain ⟨he, -⟩ := (aff_of_degreeOf_le (hT 3)).eq
  refine ⟨m, ?_⟩
  rw [he, hm, hz]
  ring

/-! ## Proposition 19.1 for `S₂ = 0`, and the open part -/

/-- **Proposition 19.1 (1) when `S₂ = 0`** (Proposition 17.3; transpositions `(12)`, `(34)`,
`(23)`): the nonzero `S₁`, `S₃` have a common graph factor. -/
theorem prop191_of_S₂_eq_zero [CharZero K] {f S₁ S₂ S₃ : MvPolynomial (Fin 4) K} (hf : MA4 f)
    (hS₁ : MA4 S₁) (hS₂ : MA4 S₂) (hS₃ : MA4 S₃) (hR : GoodRule (w2Poly (sigF f S₁ S₂ S₃)))
    (h₁ : S₁ ≠ 0 → pderiv 3 S₁ ≠ 0) (h₃ : S₃ ≠ 0 → pderiv 3 S₃ ≠ 0) (h₂ : S₂ = 0)
    (hZ : S₁ ≠ 0 ∨ S₃ ≠ 0) : ∃ b, GraphB b ∧ b ∣ S₁ ∧ b ∣ S₂ ∧ b ∣ S₃ := by
  subst h₂
  by_cases hs1 : S₁ = 0
  · subst hs1
    have hs3 : S₃ ≠ 0 := hZ.resolve_left (fun h ↦ h rfl)
    have hc := crossH_S₃_eq_zero hf hS₁ hS₂ hS₃ hR (h₃ hs3)
    obtain ⟨g, b, hgb, hb, -, -⟩ := graphB_factor hS₃ (rootFree_of_crossH hS₃ hc 0)
      (rootFree_of_crossH hS₃ hc 1) (h₃ hs3)
    exact ⟨b, hb, dvd_zero _, dvd_zero _, ⟨g, by rw [hgb, mul_comm]⟩⟩
  · have hc := crossH_S₁_eq_zero hS₁ hR (h₁ hs1)
    obtain ⟨g, b, hgb, hb, hg3, -⟩ := graphB_factor hS₁ (rootFree_of_crossH hS₁ hc 0)
      (rootFree_of_crossH hS₁ hc 1) (h₁ hs1)
    refine ⟨b, hb, ⟨g, by rw [hgb, mul_comm]⟩, dvd_zero _, ?_⟩
    by_cases hs3 : S₃ = 0
    · rw [hs3]; exact dvd_zero _
    · have h13 := sameRoot_of_crossH (crossH_S₁_S₃_eq_zero hS₁ hS₃ hR (h₁ hs1) (h₃ hs3))
      exact dvd_of_sameRoot hS₃ hb hgb hg3 hs1 ((sameRoot_iff_lo3 hS₁ hS₃).mpr h13)

/-- **The part of Proposition 19.1 (1) with `2 ∈ Z` [open, named].** The paper's proof uses the
non-adjacent transpositions `(14)`, `(13)`, `(24)` and the claim that the exchanged lower cubes
(`123 ↔ 234` for `(14)`) have equal solved values. That needs the rule to be invariant under a
cyclic permutation of the cube directions, which GA does not give (only the reversal is a GA
symmetry; `genericAgree_not_invariant_gen_one`). So the upper cubes `up-2`, `up-3` of the `(14)`
family have one coincidence only, and do not reduce to `S₂`. -/
def Prop191S2 : Prop :=
  ∀ f S₁ S₂ S₃ : MvPolynomial (Fin 4) K, MA4 f → MA4 S₁ → MA4 S₂ → MA4 S₃ →
    GoodRule (w2Poly (sigF f S₁ S₂ S₃)) →
    (S₁ ≠ 0 → pderiv 3 S₁ ≠ 0) → (S₂ ≠ 0 → pderiv 3 S₂ ≠ 0) → (S₃ ≠ 0 → pderiv 3 S₃ ≠ 0) →
    S₂ ≠ 0 → ∃ b, GraphB b ∧ b ∣ S₁ ∧ b ∣ S₂ ∧ b ∣ S₃

/-- **Proposition 19.1 (1)** (O2F-42), modulo the open part `Prop191S2` (`2 ∈ Z`). -/
theorem prop191_of [CharZero K] (h : Prop191S2 (K := K)) : Prop191 (K := K) := by
  intro f S₁ S₂ S₃ hf hS₁ hS₂ hS₃ hR h₁ h₂ h₃ hZ
  by_cases hs2 : S₂ = 0
  · exact prop191_of_S₂_eq_zero hf hS₁ hS₂ hS₃ hR h₁ h₃ hs2
      (by rcases hZ with h | h | h <;> tauto)
  · exact h f S₁ S₂ S₃ hf hS₁ hS₂ hS₃ hR h₁ h₂ h₃ hs2

/-- The part of Proposition 19.1 (2) with `2 ∈ Z` [open, named]; same gap as `Prop191S2`. -/
def Prop191VS2 : Prop :=
  ∀ (lam τ : K) (f S₁ S₂ S₃ : MvPolynomial (Fin 4) K), MA4 f → MA4 S₁ → MA4 S₂ → MA4 S₃ →
    GoodRule (w2Poly (sigF f S₁ S₂ S₃)) →
    ((X 3 - (C lam * X 2 + C τ)) ∣ S₁ ∧ (X 3 - (C lam * X 2 + C τ)) ∣ S₂ ∧
      (X 3 - (C lam * X 2 + C τ)) ∣ S₃) → S₂ ≠ 0 →
    aeval (subV lam τ 0) (w2Poly (sigF f S₁ S₂ S₃)) = 0 ∧
      aeval (subV lam τ 2) (w2Poly (sigF f S₁ S₂ S₃)) = 0 ∧
      ((S₁ ≠ 0 ∨ S₃ ≠ 0) → aeval (subV lam τ 1) (w2Poly (sigF f S₁ S₂ S₃)) = 0)

/-- **Proposition 19.1 (2)** (O2F-43), modulo the open part `Prop191VS2` (`2 ∈ Z`). Proved here:
`V₁` if `S₁ ≠ 0`, `V₃` if `S₃ ≠ 0`, `V₂` if `S₁, S₃ ≠ 0`. -/
theorem prop191V_of [CharZero K] (h : Prop191VS2 (K := K)) : Prop191V (K := K) := by
  intro lam τ f S₁ S₂ S₃ hf hS₁ hS₂ hS₃ hR hd
  refine ⟨fun hZ ↦ ?_, fun hZ ↦ ?_, fun hZ ↦ ?_⟩
  · by_cases hs1 : S₁ = 0
    · exact (h lam τ f S₁ S₂ S₃ hf hS₁ hS₂ hS₃ hR hd (hZ.resolve_left (· hs1))).1
    · exact vanish_V1_of_S₁ hS₁ hR hs1 hd.1
  · by_cases hs3 : S₃ = 0
    · exact (h lam τ f S₁ S₂ S₃ hf hS₁ hS₂ hS₃ hR hd (hZ.resolve_left (· hs3))).2.1
    · exact vanish_V3_of_S₃ hf hS₁ hS₂ hS₃ hR hs3 hd.2.2
  · rcases hZ with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
    · exact (h lam τ f S₁ S₂ S₃ hf hS₁ hS₂ hS₃ hR hd h2).2.2 (Or.inl h1)
    · exact vanish_V2_of_S₁_S₃ hS₁ hS₃ hR h1 h3 hd.1 hd.2.2
    · exact (h lam τ f S₁ S₂ S₃ hf hS₁ hS₂ hS₃ hR hd h2).2.2 (Or.inr h3)

/-- Ticket form of O2F-42 (`IsAlgClosed` is not used). -/
theorem prop191 [IsAlgClosed K] [CharZero K] (h : Prop191S2 (K := K)) : Prop191 (K := K) :=
  prop191_of h

/-- Ticket form of O2F-43 (`IsAlgClosed` is not used). -/
theorem prop191V [IsAlgClosed K] [CharZero K] (h : Prop191VS2 (K := K)) : Prop191V (K := K) :=
  prop191V_of h

end

end IntegrableSystems.CubeType.O2ConjS2
