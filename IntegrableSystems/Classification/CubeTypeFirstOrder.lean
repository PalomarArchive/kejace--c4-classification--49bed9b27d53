module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import IntegrableSystems.Classification.CubeTypeCertificates

/-!
# First-order consequences of path agreement on the 4-cube

Differentiating the agreement of the four computed values of `x₁₂₃₄` with respect to an initial
value gives relations that are linear in data of the upper faces, with coefficients that use the
equation on the four lower faces only. This file proves them as identities of polynomials in the
eleven initial values, with all denominators cleared and without assuming that `Q` is multi-affine.

For the octahedron-type equations the corresponding step is Proposition 3 of Adler, Bobenko and
Suris, *Classification of integrable discrete equations of octahedron type* (arXiv:1011.3527).

Notation: `B_ℓ`, `A_ℓ` are `lowerB`, `lowerA`; `Bp_i`, `Ap_i` are `upperB`, `upperA`; `∂` is
`pderiv u` for an initial coordinate `u`.

* `derivation_homog`: the Leibniz rule for the Boolean homogenization `homog`.
* `slotDisc Q n d s`: the `2 × 2` determinant of `homog Q` in the slots `s` and `7`. For
  multi-affine `Q` it is the cleared form of `Q Q_{s7} - Q_s Q_7`.
* `wronskian_homog`: for a derivation `δ` that kills the pair in slot `7`, the Wronskian of the
  slope and constant term in slot `7` is `∑_s (n_s δ d_s - d_s δ n_s) * slotDisc s`.
* `lowerW_eq`: `A_ℓ ∂B_ℓ - B_ℓ ∂A_ℓ` is minus the sum of the `slotDisc` of the slots of lower face
  `ℓ` that hold the coordinate `u`.
* `upperW_eq`: if `u` is none of the four raw entries of upper face `i`, then
  `Ap_i ∂Bp_i - Bp_i ∂Ap_i = ∑_k (A_{ℓ_k} ∂B_{ℓ_k} - B_{ℓ_k} ∂A_{ℓ_k}) * upperDisc i k`, where
  `ℓ_k` are the three lower faces entering upper face `i`.
* `upperW_cross`: a vanishing cross polynomial `crossPoly Q i j` gives
  `upperW u i * Ap_j ^ 2 = upperW u j * Ap_i ^ 2`.
* `firstOrder_agree`, `firstOrderRow_dotProduct`: the resulting relations between the lower
  Wronskians, with the vector `firstOrderVec` of upper-face data as the solution of a linear system
  whose coefficients `firstOrderRow` use the lower faces only.
* `firstOrderVec_eq_zero`, `upperDisc_eq_zero_of_genericAgree`: if twelve of these relations have a
  nonzero determinant, then every `upperDisc Q i k` is zero.

Scope: necessary conditions for generic agreement, of first order only. Nothing here classifies
the `Q` that satisfy them, no particular `Q` is excluded in this file, and nothing here is a
statement about BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial Function

/-! ## The Leibniz rule for the Boolean homogenization -/

section Leibniz

variable {K : Type*} [Field K] {A : Type*} [CommRing A] [Algebra K A]

/-- Product rule for a derivation and a finite product. Project-local Mathlib supplement. -/
theorem derivation_prod (δ : Derivation K A A) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → A) : δ (∏ j ∈ s, g j) = ∑ i ∈ s, (∏ j ∈ s.erase i, g j) * δ (g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia,
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
    ring

/-- The factor of slot `j` in the `S`-term of `homog`. -/
def homogFac (n d : Fin 8 → A) (S : Finset (Fin 8)) (j : Fin 8) : A :=
  if j ∈ S then n j else d j - n j

/-- `homog` as a sum of products over all eight slots. -/
theorem homog_eq_sum_fac (Q : (Fin 8 → K) → K) (n d : Fin 8 → A) :
    homog Q n d =
      ∑ S : Finset (Fin 8), algebraMap K A (Q (boolVec S)) * ∏ j, homogFac n d S j := by
  rw [homog]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.prod_mul_prod_compl S (homogFac n d S)]
  congr 2
  · exact Finset.prod_congr rfl fun j hj ↦ by simp [homogFac, hj]
  · exact Finset.prod_congr rfl fun j hj ↦ by simp [homogFac, Finset.mem_compl.mp hj]

/-- `homog` with the pair in slot `s` replaced by `(a, b)`: the pair enters each term through
one factor, `a` or `b - a`. -/
theorem homog_update_slot_sum_fac (Q : (Fin 8 → K) → K) (n d : Fin 8 → A) (s : Fin 8) (a b : A) :
    homog Q (update n s a) (update d s b) =
      ∑ S : Finset (Fin 8), algebraMap K A (Q (boolVec S)) *
        ((∏ j ∈ Finset.univ.erase s, homogFac n d S j) * if s ∈ S then a else b - a) := by
  rw [homog_eq_sum_fac]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
  have h1 : homogFac (update n s a) (update d s b) S s = if s ∈ S then a else b - a := by
    simp [homogFac]
  have h2 : ∏ j ∈ Finset.univ.erase s, homogFac (update n s a) (update d s b) S j =
      ∏ j ∈ Finset.univ.erase s, homogFac n d S j :=
    Finset.prod_congr rfl fun j hj ↦ by
      have hjs : j ≠ s := Finset.ne_of_mem_erase hj
      simp [homogFac, update_of_ne hjs]
  rw [h1, h2, mul_comm (if s ∈ S then a else b - a)]

/-- `homog` is affine-homogeneous in the pair of every slot (`homog_update_seven` for an
arbitrary slot). -/
theorem homog_affine_slot (Q : (Fin 8 → K) → K) (n d : Fin 8 → A) (s : Fin 8) (a b : A) :
    homog Q (update n s a) (update d s b) =
      a * (homog Q (update n s 1) (update d s 1) - homog Q (update n s 0) (update d s 1)) +
        b * homog Q (update n s 0) (update d s 1) := by
  simp only [homog_update_slot_sum_fac, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  split_ifs <;> ring

/-- `homog` expanded in the pair it already has in slot `s`. -/
theorem homog_self_slot (Q : (Fin 8 → K) → K) (n d : Fin 8 → A) (s : Fin 8) :
    homog Q n d =
      n s * (homog Q (update n s 1) (update d s 1) - homog Q (update n s 0) (update d s 1)) +
        d s * homog Q (update n s 0) (update d s 1) := by
  have h := homog_affine_slot Q n d s (n s) (d s)
  rwa [update_eq_self, update_eq_self] at h

/-- **Leibniz rule for `homog`**: a derivation acts through the pair of each slot. -/
theorem derivation_homog (δ : Derivation K A A) (Q : (Fin 8 → K) → K) (n d : Fin 8 → A) :
    δ (homog Q n d) =
      ∑ s, (δ (n s) * (homog Q (update n s 1) (update d s 1) -
          homog Q (update n s 0) (update d s 1)) +
        δ (d s) * homog Q (update n s 0) (update d s 1)) := by
  have hfac : ∀ (S : Finset (Fin 8)) (s : Fin 8),
      δ (homogFac n d S s) = if s ∈ S then δ (n s) else δ (d s) - δ (n s) := by
    intro S s
    unfold homogFac
    split_ifs <;> simp
  have hterm : ∀ S : Finset (Fin 8),
      δ (algebraMap K A (Q (boolVec S)) * ∏ j, homogFac n d S j) =
        ∑ s, algebraMap K A (Q (boolVec S)) *
          ((∏ j ∈ Finset.univ.erase s, homogFac n d S j) *
            if s ∈ S then δ (n s) else δ (d s) - δ (n s)) := by
    intro S
    rw [← Algebra.smul_def, δ.map_smul, derivation_prod, Algebra.smul_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hfac]
  rw [homog_eq_sum_fac, map_sum]
  simp only [hterm, homog_update_slot_sum_fac]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  split_ifs <;> ring

/-- The `2 × 2` determinant of `homog Q` in the slots `s` and `7`: with `h_{ab}` the value at
slot `s ↦ a`, slot `7 ↦ b` (`a, b ∈ {0, 1}`, denominators `1`, in slot `7` the denominator of
`d`), this is `h₁₁ h₀₀ - h₁₀ h₀₁`. For multi-affine `Q` it is the cleared form of
`Q Q_{s7} - Q_s Q_7`, which does not depend on the values in slots `s` and `7`. -/
def slotDisc (Q : (Fin 8 → K) → K) (n d : Fin 8 → A) (s : Fin 8) : A :=
  homog Q (update (update n 7 1) s 1) (update d s 1) * homog Q (update n s 0) (update d s 1) -
    homog Q (update n s 1) (update d s 1) * homog Q (update (update n 7 1) s 0) (update d s 1)

/-- **Wronskian of the last slot**: if `δ` kills the pair in slot `7`, the Wronskian of
`homog Q (n[7 ↦ 1]) d` and `homog Q n d` is the sum over the slots of the Wronskian of the
slot's pair times `slotDisc`. -/
theorem wronskian_homog (δ : Derivation K A A) (Q : (Fin 8 → K) → K) (n d : Fin 8 → A)
    (hn : δ (n 7) = 0) (hd : δ (d 7) = 0) :
    homog Q (update n 7 1) d * δ (homog Q n d) -
        homog Q n d * δ (homog Q (update n 7 1) d) =
      ∑ s, (n s * δ (d s) - d s * δ (n s)) * slotDisc Q n d s := by
  rw [derivation_homog δ Q n d, derivation_homog δ Q (update n 7 1) d, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : s = 7
  · subst hs
    simp [hn, hd]
  · have hUB := homog_self_slot Q n d s
    have hN1 := homog_self_slot Q (update n 7 1) d s
    rw [update_of_ne hs] at hN1
    simp only [update_of_ne hs]
    unfold slotDisc
    linear_combination
      (δ (n s) * (homog Q (update n s 1) (update d s 1) -
          homog Q (update n s 0) (update d s 1)) +
        δ (d s) * homog Q (update n s 0) (update d s 1)) * hN1 -
      (δ (n s) * (homog Q (update (update n 7 1) s 1) (update d s 1) -
          homog Q (update (update n 7 1) s 0) (update d s 1)) +
        δ (d s) * homog Q (update (update n 7 1) s 0) (update d s 1)) * hUB

end Leibniz

/-! ## The first-order relations on the 4-cube -/

noncomputable section FirstOrder

variable {K : Type*} [Field K] (Q : (Fin 8 → K) → K)

/-- The lower Wronskian `A_ℓ ∂_u B_ℓ - B_ℓ ∂_u A_ℓ`. Where `A_ℓ ≠ 0` it is `-A_ℓ²` times the
derivative of the solved top `-B_ℓ / A_ℓ` of lower face `ℓ` in the initial coordinate `u`. -/
def lowerW (u : Fin 11) (ℓ : Fin 4) : MvPolynomial (Fin 11) K :=
  lowerA Q ℓ * pderiv u (lowerB Q ℓ) - lowerB Q ℓ * pderiv u (lowerA Q ℓ)

/-- The upper Wronskian `Ap_i ∂_u Bp_i - Bp_i ∂_u Ap_i`. Where `Ap_i ≠ 0` it is `-Ap_i²` times
the derivative of the value `-Bp_i / Ap_i` of `x₁₂₃₄` computed through upper face `i`. -/
def upperW (u : Fin 11) (i : Fin 4) : MvPolynomial (Fin 11) K :=
  upperA Q i * pderiv u (upperB Q i) - upperB Q i * pderiv u (upperA Q i)

/-- The slot determinant of upper face `i` in its `k`-th solved entry (slot `4 + k`) and the
top slot. -/
def upperDisc (i : Fin 4) (k : Fin 3) : MvPolynomial (Fin 11) K :=
  slotDisc Q (upperN Q 0 i) (upperD Q 1 i) (![4, 5, 6] k)

/-- The initial coordinates in the four raw (unsolved) slots of upper face `i`. -/
def upperRaw : Fin 4 → Fin 4 → Fin 11 :=
  ![![1, 5, 6, 7], ![2, 5, 8, 9], ![3, 6, 8, 10], ![4, 7, 9, 10]]

private theorem upperN_one (i : Fin 4) : upperN Q 1 i = update (upperN Q 0 i) 7 1 := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [upperN]

private theorem upperD_zero (i : Fin 4) : upperD Q 0 i = update (upperD Q 1 i) 7 0 := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [upperD]

private theorem lowerVec_one (ℓ : Fin 4) :
    lowerVec (K := K) 1 ℓ = update (lowerVec 0 ℓ) 7 1 := by
  fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVec]

/-- The upper slope is the value at top `1` minus the constant term. -/
theorem upperA_eq (i : Fin 4) :
    upperA Q i = homog Q (update (upperN Q 0 i) 7 1) (upperD Q 1 i) - upperB Q i := by
  have hD1 : update (upperD Q 1 i) 7 1 = upperD Q 1 i :=
    update_eq_self_iff.mpr (by fin_cases i <;> simp [upperD])
  have hN0 : update (upperN Q 0 i) 7 0 = upperN Q 0 i :=
    update_eq_self_iff.mpr (by fin_cases i <;> simp [upperN])
  rw [upperA, upperN_one, upperD_zero, homog_affine_slot, hD1, hN0, upperB]
  ring

/-- **Lower Wronskian**: `A_ℓ ∂_u B_ℓ - B_ℓ ∂_u A_ℓ` is minus the sum, over the slots of lower
face `ℓ`, of `∂_u` of the slot's entry times the slot determinant. The entries are coordinates,
so only slots holding `u` contribute. -/
theorem lowerW_eq (u : Fin 11) (ℓ : Fin 4) :
    lowerW Q u ℓ =
      -∑ s, pderiv u (lowerVec (K := K) 0 ℓ s) * slotDisc Q (lowerVec 0 ℓ) 1 s := by
  have hW := wronskian_homog (pderiv u) Q (lowerVec (K := K) 0 ℓ) 1
    (by fin_cases ℓ <;> simp [lowerVec]) (by simp)
  have hA : lowerA Q ℓ = homog Q (update (lowerVec 0 ℓ) 7 1) 1 - lowerB Q ℓ := by
    rw [lowerA, lowerVec_one]
  have hL : lowerW Q u ℓ =
      homog Q (update (lowerVec 0 ℓ) 7 1) 1 * pderiv u (lowerB Q ℓ) -
        lowerB Q ℓ * pderiv u (homog Q (update (lowerVec 0 ℓ) 7 1) 1) := by
    rw [lowerW, hA, map_sub]
    ring
  rw [hL, lowerB, hW, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp

/-- **Upper Wronskian**: if `u` is none of the four raw entries of upper face `i`, then
`Ap_i ∂_u Bp_i - Bp_i ∂_u Ap_i` is the sum over the three solved entries of the lower Wronskian
times the slot determinant. No hypothesis on `Q`. -/
theorem upperW_eq (u : Fin 11) (i : Fin 4) (hu : ∀ s, upperRaw i s ≠ u) :
    upperW Q u i = ∑ k, lowerW Q u (upperLow i k) * upperDisc Q i k := by
  have hW := wronskian_homog (pderiv u) Q (upperN Q 0 i) (upperD Q 1 i)
    (by fin_cases i <;> simp [upperN]) (by fin_cases i <;> simp [upperD])
  have hU : upperW Q u i =
      homog Q (update (upperN Q 0 i) 7 1) (upperD Q 1 i) * pderiv u (upperB Q i) -
        upperB Q i * pderiv u (homog Q (update (upperN Q 0 i) 7 1) (upperD Q 1 i)) := by
    rw [upperW, upperA_eq, map_sub]
    ring
  rw [hU, upperB, hW, Fin.sum_univ_eight, Fin.sum_univ_three]
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  fin_cases i <;> simp [upperRaw] at h0 h1 h2 h3 <;>
    simp [upperN, upperD, upperLow, lowerW, upperDisc, h0, h1, h2, h3] <;>
    ring

/-- A vanishing cross polynomial equates the two upper Wronskians after clearing the slopes:
the derivative of the common value `-Bp / Ap` of `x₁₂₃₄` is the same through both faces. -/
theorem upperW_cross (u : Fin 11) (i j : Fin 4) (h : crossPoly Q i j = 0) :
    upperW Q u i * upperA Q j ^ 2 = upperW Q u j * upperA Q i ^ 2 := by
  have h' := congrArg (pderiv u) h
  simp only [crossPoly, map_sub, Derivation.leibniz, smul_eq_mul, map_zero] at h'
  unfold crossPoly at h
  unfold upperW
  linear_combination (upperA Q i * upperA Q j) * h' -
    (pderiv u (upperA Q i) * upperA Q j + pderiv u (upperA Q j) * upperA Q i) * h

/-- **First-order agreement**: for an initial coordinate `u` that is raw in neither upper face
`i` nor `j`, a vanishing `crossPoly Q i j` gives one relation between the lower Wronskians. -/
theorem firstOrder_agree (u : Fin 11) (i j : Fin 4) (hi : ∀ s, upperRaw i s ≠ u)
    (hj : ∀ s, upperRaw j s ≠ u) (h : crossPoly Q i j = 0) :
    (∑ k, lowerW Q u (upperLow i k) * upperDisc Q i k) * upperA Q j ^ 2 =
      (∑ k, lowerW Q u (upperLow j k) * upperDisc Q j k) * upperA Q i ^ 2 := by
  rw [← upperW_eq Q u i hi, ← upperW_eq Q u j hj]
  exact upperW_cross Q u i j h

/-- The vector of upper-face data solving the first-order linear system: entry `(i, k)` is
`upperDisc Q i k` times the squared slopes of the other three upper faces. -/
def firstOrderVec : Fin 4 × Fin 3 → MvPolynomial (Fin 11) K :=
  fun p ↦ upperDisc Q p.1 p.2 * ∏ m ∈ Finset.univ.erase p.1, upperA Q m ^ 2

/-- The row of the first-order linear system for the coordinate `u` and the upper faces `i`,
`j`. Its entries are lower Wronskians: they use `Q` on the four lower faces only. -/
def firstOrderRow (u : Fin 11) (i j : Fin 4) : Fin 4 × Fin 3 → MvPolynomial (Fin 11) K :=
  fun p ↦ (if p.1 = i then lowerW Q u (upperLow i p.2) else 0) -
    (if p.1 = j then lowerW Q u (upperLow j p.2) else 0)

/-- **The first-order linear system**: each admissible row annihilates `firstOrderVec`. -/
theorem firstOrderRow_dotProduct (u : Fin 11) (i j : Fin 4) (hi : ∀ s, upperRaw i s ≠ u)
    (hj : ∀ s, upperRaw j s ≠ u) (h : crossPoly Q i j = 0) :
    ∑ p, firstOrderRow Q u i j p * firstOrderVec Q p = 0 := by
  have key : ∀ m : Fin 4, ∑ p : Fin 4 × Fin 3,
      (if p.1 = m then lowerW Q u (upperLow m p.2) else 0) * firstOrderVec Q p =
        (∑ k, lowerW Q u (upperLow m k) * upperDisc Q m k) *
          ∏ r ∈ Finset.univ.erase m, upperA Q r ^ 2 := by
    intro m
    rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
    · simp only [ite_true, firstOrderVec, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    · intro b _ hb
      simp [hb]
    · intro hm
      exact absurd (Finset.mem_univ m) hm
  simp only [firstOrderRow, sub_mul, Finset.sum_sub_distrib, key]
  by_cases hij : i = j
  · subst hij
    exact sub_self _
  · have hji : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    have hij' : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    rw [← Finset.mul_prod_erase _ _ hji, ← Finset.mul_prod_erase _ _ hij',
      Finset.erase_right_comm (a := j) (b := i)]
    linear_combination
      (∏ r ∈ (Finset.univ.erase i).erase j, upperA Q r ^ 2) * firstOrder_agree Q u i j hi hj h

/-- **First-order exclusion, polynomial form**: if all cross polynomials vanish and twelve
admissible rows of the first-order system have a nonzero determinant, then `firstOrderVec` is
zero. Scope: a necessary condition only; the determinant uses `Q` on the lower faces only. -/
theorem firstOrderVec_eq_zero (rows : Fin 4 × Fin 3 → Fin 11 × Fin 4 × Fin 4)
    (hrows : ∀ a, (∀ s, upperRaw (rows a).2.1 s ≠ (rows a).1) ∧
      ∀ s, upperRaw (rows a).2.2 s ≠ (rows a).1)
    (hcross : ∀ i j, crossPoly Q i j = 0)
    (hdet : (Matrix.of fun a p ↦
      firstOrderRow Q (rows a).1 (rows a).2.1 (rows a).2.2 p).det ≠ 0) :
    firstOrderVec Q = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero hdet (funext fun a ↦ ?_)
  exact firstOrderRow_dotProduct Q _ _ _ (hrows a).1 (hrows a).2 (hcross _ _)

variable {Q}

/-- **First-order screen for generic agreement**: for a multi-affine `Q` over an infinite field
with generic agreement, if twelve admissible rows of the first-order system have a nonzero
determinant, then every upper slot determinant `upperDisc Q i k` is the zero polynomial.
Scope: a necessary condition for `GenericAgree`, of first order only; it excludes a `Q` only
together with a proof that some `upperDisc Q i k` is nonzero. Not a statement about BHCC. -/
theorem upperDisc_eq_zero_of_genericAgree [Infinite K] (hQ : MultiAffine Q)
    (h : GenericAgree Q) (rows : Fin 4 × Fin 3 → Fin 11 × Fin 4 × Fin 4)
    (hrows : ∀ a, (∀ s, upperRaw (rows a).2.1 s ≠ (rows a).1) ∧
      ∀ s, upperRaw (rows a).2.2 s ≠ (rows a).1)
    (hdet : (Matrix.of fun a p ↦
      firstOrderRow Q (rows a).1 (rows a).2.1 (rows a).2.2 p).det ≠ 0)
    (i : Fin 4) (k : Fin 3) : upperDisc Q i k = 0 := by
  obtain ⟨hG, h1, h2, h3⟩ := (genericAgree_iff hQ).mp h
  have hA : ∀ m, upperA Q m ≠ 0 := fun m hm ↦ hG (by
    rw [regPoly, Finset.prod_eq_zero (Finset.mem_univ m) hm, mul_zero])
  have h0 : ∀ j, crossPoly Q 0 j = 0 := fun j ↦ by
    fin_cases j
    · simp [crossPoly]
    · exact h1
    · exact h2
    · exact h3
  have hcross : ∀ a b, crossPoly Q a b = 0 := fun a b ↦ by
    have ha := h0 a
    have hb := h0 b
    unfold crossPoly at ha hb ⊢
    refine (mul_eq_zero.mp ?_).resolve_left (hA 0)
    linear_combination upperA Q a * hb - upperA Q b * ha
  have hv := congrFun (firstOrderVec_eq_zero Q rows hrows hcross hdet) (i, k)
  rcases mul_eq_zero.mp hv with hd | hp
  · exact hd
  · exact absurd hp (Finset.prod_ne_zero_iff.mpr fun m _ ↦ pow_ne_zero 2 (hA m))

end FirstOrder

end IntegrableSystems.CubeType
