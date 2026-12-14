module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Defs

/-!
# S1: the second pair, the next `ε`-coefficient of a pair tower (O2F-77)

Tickets `docs/formalization/o2-conjS-tickets.md` §7 (O2F-77); jet tower
`docs/conjectures/o2-jet-tower.md` §§45–47 (the next order in case 2 of Proposition 45.2,
Remark 47.1, Corollary 47.4).

In the constant-exit case of S1 (B) the leading upper rule is `X₇·λ′`. Its table vanishes on every
vertex `1_S` with `7 ∉ S`, so its upper constant terms `upperBV2` vanish for **every** lower table,
and its pair cross polynomial is zero: the leading pair carries no information. The information
sits one `ε`-order higher. This file proves that the next coefficient is the polarisation of
`crossPolyV2` in the upper table, and that the corrections of the lower table do not enter.

* `homogV_smul_slots`: `homogV` is multihomogeneous of degree one in each slot pair `(n j, d j)`
  (shared with O2F-66).
* `crossPolyV2_smul`: bihomogeneity `(6, 2)` of `crossPolyV2` in (lower table, upper table).
* `crossPolV2`: the polarisation of `crossPolyV2` in the upper table, and
  `crossPolyV2_add_smul`: `crossPolyV2 L (U + c U') = crossPolyV2 L U + c·crossPolV2 L U U' + c²·…`.
* `upperBV2_congr`: `upperBV2` only sees the upper table on the vertices with `7 ∉ S`.
* **`pairTower_next`**: if `crossPolyV2 (ε^p L) (ε^q U) i j = 0` over `K[ε]` and the leading upper
  table `U(0)` vanishes on the vertices with `7 ∉ S`, then
  `crossPolV2 L(0) U(0) U(1) i j = 0` (`L(0)`, `U(k)` the `ε^k` coefficients).
* `c0Form` (Remark 47.1: `C₀ = Σ_i K̃_{i1}Δ_i X₅(X₄ − X₆) + K̃_{i2}Δ_i X₄(X₅ − X₆)`), `lamForm`,
  and `SecondPairCons` (the cleared second-pair identity of §45, with lower rule `bRule l 0 κ`,
  upper leading rule `X₇·λ′`, and next upper form `C₀`); `secondPairCons_of_tower` derives it from
  a vanishing tower with these leading tables.

Check: `scripts/cas/o2-conjS1/pair2_check.py` (exact mirror at integer data): `c0Form` equals
`−Σ κ̃_{vs} X_v ∏_{t ≠ s} X_t`; `SecondPairCons` holds at `κ̃ = 0` and at `κ = 0` and fails at random data.

Not claimed: Corollary 47.4 (O2F-78), and that the second-order upper form of a rule in S1 (B) is
`c0Form` (paper Remark 47.1; it is the input of O2F-78).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2Thm5Segre O2PairTable

noncomputable section

section Ring

variable {A : Type*} [CommRing A]

/-- **`homogV` is multihomogeneous of degree one in each slot pair.** -/
theorem homogV_smul_slots (V : Finset (Fin 8) → A) (s n d : Fin 8 → MvPolynomial (Fin 11) A) :
    homogV V (fun j ↦ s j * n j) (fun j ↦ s j * d j) = (∏ j, s j) * homogV V n d := by
  unfold homogV
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h1 : ∀ j, s j * d j - s j * n j = s j * (d j - n j) := fun j ↦ by ring
  simp only [h1, Finset.prod_mul_distrib]
  rw [← Finset.prod_mul_prod_compl S s]
  ring

theorem homogV_smul_table (V : Finset (Fin 8) → A) (c : A) (n d : Fin 8 → MvPolynomial (Fin 11) A) :
    homogV (fun S ↦ c * V S) n d = C c * homogV V n d := by
  simp only [homogV, Finset.mul_sum, map_mul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  ring

theorem homogV_add_table (V W : Finset (Fin 8) → A) (n d : Fin 8 → MvPolynomial (Fin 11) A) :
    homogV (fun S ↦ V S + W S) n d = homogV V n d + homogV W n d := by
  simp only [homogV, ← Finset.sum_add_distrib, map_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  ring

/-- `homogV` with `n 7 = 0` only sees the table on the vertices with `7 ∉ S`. -/
theorem homogV_congr_of_seven {V W : Finset (Fin 8) → A} {n d : Fin 8 → MvPolynomial (Fin 11) A}
    (h7 : n 7 = 0) (hVW : ∀ S, 7 ∉ S → V S = W S) : homogV V n d = homogV W n d := by
  unfold homogV
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : (7 : Fin 8) ∈ S
  · rw [Finset.prod_eq_zero hS h7, zero_mul, mul_zero, mul_zero]
  · rw [hVW S hS]

theorem lowerBV_smul (V : Finset (Fin 8) → A) (c : A) (ℓ : Fin 4) :
    lowerBV (fun S ↦ c * V S) ℓ = C c * lowerBV V ℓ :=
  homogV_smul_table _ _ _ _

theorem lowerAV_smul (V : Finset (Fin 8) → A) (c : A) (ℓ : Fin 4) :
    lowerAV (fun S ↦ c * V S) ℓ = C c * lowerAV V ℓ := by
  rw [lowerAV, lowerAV, lowerBV_smul, homogV_smul_table, mul_sub]

/-- The slot weights of a lower-table scaling: the slots `4, 5, 6` carry lower values. -/
def loWeight (c : A) : Fin 8 → MvPolynomial (Fin 11) A := ![1, 1, 1, 1, C c, C c, C c, 1]

theorem upperNV_smul (V : Finset (Fin 8) → A) (c : A) (x : MvPolynomial (Fin 11) A) (i : Fin 4) :
    upperNV (fun S ↦ c * V S) x i = fun j ↦ loWeight c j * upperNV V x i j := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [upperNV, loWeight, lowerBV_smul]

theorem upperDV_smul (V : Finset (Fin 8) → A) (c : A) (x : MvPolynomial (Fin 11) A) (i : Fin 4) :
    upperDV (fun S ↦ c * V S) x i = fun j ↦ loWeight c j * upperDV V x i j := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [upperDV, loWeight, lowerAV_smul]

theorem prod_loWeight (c : A) : ∏ j, loWeight c j = C c ^ 3 := by
  simp [Fin.prod_univ_eight, loWeight]; ring

theorem upperBV2_smul (Vlo Vup : Finset (Fin 8) → A) (c d : A) (i : Fin 4) :
    upperBV2 (fun S ↦ c * Vlo S) (fun S ↦ d * Vup S) i = C (c ^ 3 * d) * upperBV2 Vlo Vup i := by
  rw [upperBV2, upperNV_smul, upperDV_smul, homogV_smul_slots, prod_loWeight, homogV_smul_table,
    upperBV2, map_mul, map_pow]
  ring

theorem upperAV2_smul (Vlo Vup : Finset (Fin 8) → A) (c d : A) (i : Fin 4) :
    upperAV2 (fun S ↦ c * Vlo S) (fun S ↦ d * Vup S) i = C (c ^ 3 * d) * upperAV2 Vlo Vup i := by
  rw [upperAV2, upperNV_smul, upperDV_smul, homogV_smul_slots, prod_loWeight, homogV_smul_table,
    upperAV2, map_mul, map_pow]
  ring

/-- **Bihomogeneity `(6, 2)` of the pair cross polynomial.** -/
theorem crossPolyV2_smul (Vlo Vup : Finset (Fin 8) → A) (c d : A) (i j : Fin 4) :
    crossPolyV2 (fun S ↦ c * Vlo S) (fun S ↦ d * Vup S) i j =
      C (c ^ 6 * d ^ 2) * crossPolyV2 Vlo Vup i j := by
  simp only [crossPolyV2, upperBV2_smul, upperAV2_smul, map_mul, map_pow]
  ring

theorem upperBV2_add_smul (Vlo U U' : Finset (Fin 8) → A) (c : A) (i : Fin 4) :
    upperBV2 Vlo (fun S ↦ U S + c * U' S) i = upperBV2 Vlo U i + C c * upperBV2 Vlo U' i := by
  rw [upperBV2, homogV_add_table, homogV_smul_table]; rfl

theorem upperAV2_add_smul (Vlo U U' : Finset (Fin 8) → A) (c : A) (i : Fin 4) :
    upperAV2 Vlo (fun S ↦ U S + c * U' S) i = upperAV2 Vlo U i + C c * upperAV2 Vlo U' i := by
  rw [upperAV2, homogV_add_table, homogV_smul_table]; rfl

/-- **The polarisation of the pair cross polynomial in the upper table.** -/
def crossPolV2 (Vlo U U' : Finset (Fin 8) → A) (i j : Fin 4) : MvPolynomial (Fin 11) A :=
  upperBV2 Vlo U i * upperAV2 Vlo U' j + upperBV2 Vlo U' i * upperAV2 Vlo U j -
    upperBV2 Vlo U j * upperAV2 Vlo U' i - upperBV2 Vlo U' j * upperAV2 Vlo U i

theorem crossPolyV2_add_smul (Vlo U U' : Finset (Fin 8) → A) (c : A) (i j : Fin 4) :
    crossPolyV2 Vlo (fun S ↦ U S + c * U' S) i j =
      crossPolyV2 Vlo U i j + C c * crossPolV2 Vlo U U' i j + C c ^ 2 * crossPolyV2 Vlo U' i j := by
  simp only [crossPolyV2, crossPolV2, upperBV2_add_smul, upperAV2_add_smul]
  ring

variable {B : Type*} [CommRing B] (φ : A →+* B)

theorem map_crossPolV2 (Vlo U U' : Finset (Fin 8) → A) (i j : Fin 4) :
    map φ (crossPolV2 Vlo U U' i j) = crossPolV2 (φ ∘ Vlo) (φ ∘ U) (φ ∘ U') i j := by
  simp only [crossPolV2, map_sub, map_add, map_mul, map_upperBV2, map_upperAV2]

theorem upperNV_zero_seven (V : Finset (Fin 8) → A) (i : Fin 4) : upperNV V 0 i 7 = 0 := by
  fin_cases i <;> rfl

/-- **`upperBV2` only sees the upper table on the vertices with `7 ∉ S`.** -/
theorem upperBV2_congr (Vlo : Finset (Fin 8) → A) {U U' : Finset (Fin 8) → A}
    (h : ∀ S, 7 ∉ S → U S = U' S) (i : Fin 4) : upperBV2 Vlo U i = upperBV2 Vlo U' i :=
  homogV_congr_of_seven (upperNV_zero_seven Vlo i) h

theorem upperBV2_eq_zero_of (Vlo : Finset (Fin 8) → A) {U : Finset (Fin 8) → A}
    (h : ∀ S, 7 ∉ S → U S = 0) (i : Fin 4) : upperBV2 Vlo U i = 0 := by
  rw [upperBV2_congr Vlo (U' := fun _ ↦ 0) h, upperBV2]
  simp [homogV]

theorem crossPolyV2_eq_zero_of (Vlo : Finset (Fin 8) → A) {U : Finset (Fin 8) → A}
    (h : ∀ S, 7 ∉ S → U S = 0) (i j : Fin 4) : crossPolyV2 Vlo U i j = 0 := by
  simp [crossPolyV2, upperBV2_eq_zero_of Vlo h]

/-- With a leading upper table that vanishes off `7 ∈ S`, the polarisation has two terms. -/
theorem crossPolV2_of_seven (Vlo : Finset (Fin 8) → A) {U : Finset (Fin 8) → A} (U' : Finset (Fin 8) → A)
    (h : ∀ S, 7 ∉ S → U S = 0) (i j : Fin 4) :
    crossPolV2 Vlo U U' i j =
      upperBV2 Vlo U' i * upperAV2 Vlo U j - upperBV2 Vlo U' j * upperAV2 Vlo U i := by
  simp [crossPolV2, upperBV2_eq_zero_of Vlo h]

/-- The polarisation only sees the second upper table on the vertices with `7 ∉ S`. -/
theorem crossPolV2_congr_of_seven (Vlo : Finset (Fin 8) → A) {U : Finset (Fin 8) → A}
    {U' U'' : Finset (Fin 8) → A} (h : ∀ S, 7 ∉ S → U S = 0) (h' : ∀ S, 7 ∉ S → U' S = U'' S)
    (i j : Fin 4) : crossPolV2 Vlo U U' i j = crossPolV2 Vlo U U'' i j := by
  rw [crossPolV2_of_seven Vlo U' h, crossPolV2_of_seven Vlo U'' h, upperBV2_congr Vlo h' i,
    upperBV2_congr Vlo h' j]

end Ring

section Field

variable {K : Type*} [Field K]

/-- **The next `ε`-coefficient of a pair tower whose leading upper table vanishes off `7 ∈ S`.**
Tables `ε^p·L` (lower) and `ε^q·U` (upper) over `K[ε]` with vanishing cross polynomial `(i, j)`;
if the leading upper table `U(0)` vanishes on the vertices with `7 ∉ S` (upper leading rule
`X₇·λ′`), then the polarisation `crossPolV2 L(0) U(0) U(1)` vanishes. The `ε`-corrections of the
lower table do not enter. -/
theorem pairTower_next {L U : Finset (Fin 8) → Polynomial K} {p q : ℕ} {i j : Fin 4}
    (h : crossPolyV2 (fun S ↦ Polynomial.X ^ p * L S) (fun S ↦ Polynomial.X ^ q * U S) i j = 0)
    (hU : ∀ S, 7 ∉ S → (U S).coeff 0 = 0) :
    crossPolV2 (fun S ↦ (L S).coeff 0) (fun S ↦ (U S).coeff 0) (fun S ↦ (U S).coeff 1) i j = 0 := by
  rw [crossPolyV2_smul] at h
  have hX : (C (((Polynomial.X : Polynomial K) ^ p) ^ 6 * (Polynomial.X ^ q) ^ 2) :
      MvPolynomial (Fin 11) (Polynomial K)) ≠ 0 := by
    rw [Ne, C_eq_zero]; exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ Polynomial.X_ne_zero))
      (pow_ne_zero _ (pow_ne_zero _ Polynomial.X_ne_zero))
  have h1 : crossPolyV2 L U i j = 0 := (mul_eq_zero.mp h).resolve_left hX
  set U₀ : Finset (Fin 8) → Polynomial K := fun S ↦ Polynomial.C ((U S).coeff 0)
  set U' : Finset (Fin 8) → Polynomial K := fun S ↦ (U S).divX
  have hdec : U = fun S ↦ U₀ S + Polynomial.X * U' S := by
    funext S; simp only [U₀, U']; rw [add_comm, Polynomial.X_mul_divX_add]
  have hU₀ : ∀ S, 7 ∉ S → U₀ S = 0 := fun S hS ↦ by simp [U₀, hU S hS]
  rw [hdec, crossPolyV2_add_smul, crossPolyV2_eq_zero_of L hU₀, zero_add, pow_two, mul_assoc,
    ← mul_add] at h1
  have hX1 : (C (Polynomial.X : Polynomial K) : MvPolynomial (Fin 11) (Polynomial K)) ≠ 0 := by
    rw [Ne, C_eq_zero]; exact Polynomial.X_ne_zero
  have h2 := congrArg (map (Polynomial.constantCoeff (R := K)))
    ((mul_eq_zero.mp h1).resolve_left hX1)
  rw [map_add, map_mul, map_C, Polynomial.constantCoeff_apply, Polynomial.coeff_X_zero, C_0,
    zero_mul, add_zero, map_crossPolV2, map_zero] at h2
  convert h2 using 2
  · funext S; simp [Polynomial.constantCoeff_apply]
  · funext S; simp [U₀, Polynomial.constantCoeff_apply]
  · funext S; simp [U', Polynomial.constantCoeff_apply, Polynomial.coeff_divX]

/-- The linear form `λ(Δ; Δ′) = λ₁Δ₁ + λ₂Δ₂ + λ₄Δ′₁ + λ₅Δ′₂` of `bRule`. -/
def lamForm (l : Fin 4 → K) : MvPolynomial (Fin 8) K :=
  C (l 0) * (X 1 - X 3) + C (l 1) * (X 2 - X 3) + C (l 2) * (X 4 - X 6) + C (l 3) * (X 5 - X 6)

/-- **The cubic form `C₀` of Remark 47.1**: `K̃ = Σ κ̃ i j Δ_i Δ′_j` (same convention as the `κ`
of `bRule`), `C₀ = Σ_i K̃_{i1}Δ_i·X₅(X₄ − X₆) + K̃_{i2}Δ_i·X₄(X₅ − X₆)
= −Σ_{v,s} κ̃_{vs} X_v ∏_{t ≠ s} X_t`. -/
def c0Form (κt : Fin 2 → Fin 2 → K) : MvPolynomial (Fin 8) K :=
  (C (κt 0 0) * (X 1 - X 3) + C (κt 1 0) * (X 2 - X 3)) * (X 5 * (X 4 - X 6)) +
    (C (κt 0 1) * (X 1 - X 3) + C (κt 1 1) * (X 2 - X 3)) * (X 4 * (X 5 - X 6))

/-- **The second pair of §45 (case 2 of Proposition 45.2), cleared form**: lower rule
`bRule l 0 κ` (exit constant, `η = −K/λ`), upper leading rule `X₇·λ′`, next upper form `C₀`. -/
def SecondPairCons (l : Fin 4 → K) (κ : Fin 2 → Fin 2 → K) (l' : Fin 4 → K)
    (κt : Fin 2 → Fin 2 → K) : Prop :=
  ∀ j, crossPolV2 (tab (bRule l 0 κ)) (tab (X 7 * lamForm l')) (tab (c0Form κt)) 0 j = 0

theorem tab_X7_mul_eq_zero (F : MvPolynomial (Fin 8) K) (S : Finset (Fin 8)) (hS : 7 ∉ S) :
    tab (X 7 * F) S = 0 := by
  simp [tab, boolVec, hS]

/-- **The second pair from a pair tower.** If the tables `ε^p·L`, `ε^q·U` have a vanishing cross
polynomial, the leading lower table is that of `bRule l 0 κ`, the leading upper table that of
`X₇·λ′`, and the next upper table agrees with that of `C₀` on the vertices with `7 ∉ S` (only the
`X₇`-free part of the cubic upper form enters), then `SecondPairCons l κ l' κt`. -/
theorem secondPairCons_of_tower {L U : Finset (Fin 8) → Polynomial K} {p q : ℕ}
    {l l' : Fin 4 → K} {κ κt : Fin 2 → Fin 2 → K}
    (h : ∀ j, crossPolyV2 (fun S ↦ Polynomial.X ^ p * L S) (fun S ↦ Polynomial.X ^ q * U S) 0 j = 0)
    (hL : ∀ S, (L S).coeff 0 = tab (bRule l 0 κ) S)
    (hU0 : ∀ S, (U S).coeff 0 = tab (X 7 * lamForm l') S)
    (hU1 : ∀ S, 7 ∉ S → (U S).coeff 1 = tab (c0Form κt) S) :
    SecondPairCons l κ l' κt := by
  intro j
  have hseven : ∀ S, 7 ∉ S → tab (X 7 * lamForm l') S = 0 := fun S hS ↦ tab_X7_mul_eq_zero _ S hS
  have h1 := pairTower_next (h j) (fun S hS ↦ by rw [hU0]; exact hseven S hS)
  rw [crossPolV2_congr_of_seven _ (fun S hS ↦ by rw [hU0]; exact hseven S hS) hU1] at h1
  have eL : (fun S ↦ (L S).coeff 0) = tab (bRule l 0 κ) := funext hL
  have eU : (fun S ↦ (U S).coeff 0) = tab (X 7 * lamForm l') := funext hU0
  rw [eL, eU] at h1
  exact h1

end Field

end

end IntegrableSystems.CubeType.O2ConjS1
