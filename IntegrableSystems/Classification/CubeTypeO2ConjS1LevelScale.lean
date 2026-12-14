module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Pair2
public import IntegrableSystems.Classification.CubeTypeO2Thm12PairGauge

/-!
# S1: `PairCons` is invariant under level scalings (for O2F-84, the "no moduli" reduction)

Ticket O2F-84 (`docs/formalization/o2-conjS-tickets.md` §7.3; gap `o2-conjS-gaps.md` §5); note
`scripts/cas/o2-conjS1/results/class-orbit-note.txt` step 4.

The eight §55 classes are single orbits of the level scalings `x_I ↦ s_{|I|}·x_I` (with nonzero
rule factors). The cleared pair identity `PairCons` is a statement about the vertex tables at the
`0/1` points, so it cannot be rescaled directly; it goes through the tower form:

* `vTab_eq_of_homog2`: the vertex table of a quadratic form `A` is `ε·A(1_S)`.
* `pairTower_iff_pairCons`: for quadratic forms, `PairTower A B ↔ PairCons A B`.
* `cubePull_frame_zero_eq_aeval`: the level scaling `cubePull A (frame lv s 0)` is `A(s·X)`.
* **`pairCons_levelScale`**: if `A`, `B` are multiaffine quadratic forms with `PairCons A B`, then
  `PairCons (c·A(s_lo·X)) (c′·B(s_up·X))` for any level scaling `s : Fin 5 → K` and scalars `c, c′`
  (`s_lo = s ∘ lvLo`, `s_up = s ∘ lvUp`), by `pairTower_levelLift`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2Thm5Segre O2PairTable O2PairTower O2Thm12Pair
  O2Thm12PairGauge O2Thm12

noncomputable section

variable {K : Type*} [Field K]

/-! ## Vertex tables of a quadratic form (local copies of the O2F-25 helpers) -/

private theorem aeval_line_hom2 (b : Fin 8 → K) (k : ℕ) (Q : MvPolynomial (Fin 8) K)
    (hQ : Q.IsHomogeneous k) :
    aeval (fun v ↦ Polynomial.C (b v) * Polynomial.X) Q =
      Polynomial.C (eval b Q) * Polynomial.X ^ k := by
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  simp only [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : (∑ i ∈ d.support, d i) = k := by
    have := hQ (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [aeval_monomial, eval_monomial, Polynomial.algebraMap_eq, map_mul, map_prod, map_pow,
    Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

/-- **The vertex table of a quadratic form** is `ε·A(1_S)`. -/
theorem vTab_eq_of_homog2 {A : MvPolynomial (Fin 8) K} (hA : A.IsHomogeneous 2) (S : Finset (Fin 8)) :
    vTab A 0 S = Polynomial.X * Polynomial.C (tab A S) := by
  have e : linePoly A 0 (boolVec S) = aeval (fun v ↦ Polynomial.C (boolVec S v) * Polynomial.X) A := by
    simp [linePoly]
  rw [vTab, e, aeval_line_hom2 _ 2 A hA]
  ext n
  rw [Polynomial.coeff_divX, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rcases n with _ | _ | n <;> simp [tab, Polynomial.coeff_C]

theorem eval_zero_of_homog2 {A : MvPolynomial (Fin 8) K} (hA : A.IsHomogeneous 2) :
    eval (fun _ ↦ (0 : K)) A = 0 := by
  rw [show (fun _ : Fin 8 ↦ (0 : K)) = 0 from rfl, MvPolynomial.eval_zero, constantCoeff_eq]
  by_contra hc
  have := hA hc
  simp at this

/-- **For quadratic forms the tower is the cleared pair identity.** -/
theorem pairTower_iff_pairCons {A B : MvPolynomial (Fin 8) K} (hA : A.IsHomogeneous 2)
    (hB : B.IsHomogeneous 2) : PairTower A B ↔ PairCons A B := by
  have eA : vTab A 0 = fun S ↦ Polynomial.X * (Polynomial.C ∘ tab A) S :=
    funext (vTab_eq_of_homog2 hA)
  have eB : vTab B 0 = fun S ↦ Polynomial.X * (Polynomial.C ∘ tab B) S :=
    funext (vTab_eq_of_homog2 hB)
  have key : ∀ j, crossPolyV2 (vTab A 0) (vTab B 0) 0 j =
      C (Polynomial.X ^ 6 * Polynomial.X ^ 2) *
        map Polynomial.C (crossPolyV2 (tab A) (tab B) 0 j) := by
    intro j
    rw [eA, eB, crossPolyV2_smul, map_crossPolyV2]
  have hX : (C (Polynomial.X ^ 6 * Polynomial.X ^ 2) : MvPolynomial (Fin 11) (Polynomial K)) ≠ 0 := by
    rw [Ne, C_eq_zero]; exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (pow_ne_zero _ Polynomial.X_ne_zero)
  constructor
  · intro h j
    have h1 := h j
    rw [key, mul_eq_zero] at h1
    have h2 := h1.resolve_left hX
    exact (map_injective _ Polynomial.C_injective) (by rw [h2, map_zero])
  · intro h j
    rw [key, h j, map_zero, mul_zero]

/-- **A level scaling is a linear substitution**: `cubePull A (frame lv s 0) = A(s·X)`. -/
theorem cubePull_frame_zero_eq_aeval [Infinite K] {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (lv : Fin 8 → Fin 5) (s : Fin 5 → K) :
    cubePull A (frame lv s 0) = aeval (fun v ↦ C (s (lv v)) * X v) A := by
  apply MvPolynomial.funext
  intro x
  have key : ∀ F : MvPolynomial (Fin 8) K, eval x (aeval (fun v ↦ C (s (lv v)) * X v) F) =
      eval (fun v ↦ eval x (C (s (lv v)) * X v)) F := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]
  rw [eval_cubePull_frame hA, key]
  congr 2
  funext v
  simp

theorem homog2_C_mul_cubePull [Infinite K] {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (hA2 : A.IsHomogeneous 2) (lv : Fin 8 → Fin 5) (s : Fin 5 → K) (c : K) :
    (C c * cubePull A (frame lv s 0)).IsHomogeneous 2 := by
  rw [cubePull_frame_zero_eq_aeval hA]
  have h := hA2.aeval (fun v ↦ C (s (lv v)) * X v) (n := 1) (fun v ↦ by
    simpa using (isHomogeneous_C (Fin 8) (s (lv v))).mul (isHomogeneous_X K v))
  rw [one_mul] at h
  simpa using (isHomogeneous_C (Fin 8) c).mul h

/-- **O2F-84, step 4 of the "no moduli" reduction: `PairCons` is invariant under the level
scalings.** -/
theorem pairCons_levelScale [Infinite K] {A B : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (hB : PolyMA B) (hA2 : A.IsHomogeneous 2) (hB2 : B.IsHomogeneous 2) (h : PairCons A B)
    (s : Fin 5 → K) (c c' : K) :
    PairCons (C c * cubePull A (frame lvLo s 0)) (C c' * cubePull B (frame lvUp s 0)) := by
  set μ : Fin 5 → K × K × K × K := fun k ↦ (s k, 0, 0, 1)
  have hT := pairTower_levelLift hA hB (eval_zero_of_homog2 hA2) (eval_zero_of_homog2 hB2)
    ((pairTower_iff_pairCons hA2 hB2).mpr h) μ (fun _ ↦ rfl) (fun _ ↦ one_ne_zero) c c'
  have eLo : loLift μ = frame lvLo s 0 := funext fun v ↦ by rw [loLift_apply]; rfl
  have eUp : upLift μ = frame lvUp s 0 := funext fun v ↦ by rw [upLift_apply]; rfl
  rw [eLo, eUp] at hT
  exact (pairTower_iff_pairCons (homog2_C_mul_cubePull hA hA2 _ _ _)
    (homog2_C_mul_cubePull hB hB2 _ _ _)).mp hT

/-- **The level scaling of a (B) normal form** (identity 1 of the "no moduli" note): with
`t = (t₀, t₁, t₂, t₃)` the scalings of the levels `(0; 1, 1, 1; 2, 2, 2; 3)` and `t₃ ≠ 0`,
`c·bRule(l, e, κ)(t·X) = bRule(c t₁t₃ l₁, c t₁t₃ l₂, c t₂t₃ l₄, c t₂t₃ l₅; e₀t₀/t₃, e₁t₁/t₃, e₂t₂/t₃;
c t₁t₂ κ)`. -/
theorem C_mul_aeval_bRule (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) (t : Fin 4 → K)
    (ht : t 3 ≠ 0) (c : K) :
    C c * aeval (fun v ↦ C (t (levelMap v)) * X v) (bRule l e κ) =
      bRule ![c * t 1 * t 3 * l 0, c * t 1 * t 3 * l 1, c * t 2 * t 3 * l 2, c * t 2 * t 3 * l 3]
        ![e 0 * t 0 / t 3, e 1 * t 1 / t 3, e 2 * t 2 / t 3] (fun i j ↦ c * t 1 * t 2 * κ i j) := by
  have h3 : (C (t 3) : MvPolynomial (Fin 8) K) * C (t 3)⁻¹ = 1 := by
    rw [← C_mul, mul_inv_cancel₀ ht, C_1]
  simp only [bRule, map_add, map_sub, map_mul, aeval_X, aeval_C, algebraMap_eq, levelMap,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, div_eq_mul_inv, C_mul, C_add]
  linear_combination (C c * (C (t 1) * C (l 0) * (X 1 - X 3) + C (t 1) * C (l 1) * (X 2 - X 3) +
    C (t 2) * C (l 2) * (X 4 - X 6) + C (t 2) * C (l 3) * (X 5 - X 6)) *
    (C (e 0) * C (t 0) * X 0 + C (e 1) * C (t 1) * X 3 + C (e 2) * C (t 2) * X 6) +
    C c * C (e 1) * C (t 1) ^ 2 * (C (l 0) + C (l 1)) * (X 1 - X 3) * (X 2 - X 3) +
    C c * C (e 2) * C (t 2) ^ 2 * (C (l 2) + C (l 3)) * (X 4 - X 6) * (X 5 - X 6)) * h3

end

end IntegrableSystems.CubeType.O2ConjS1
