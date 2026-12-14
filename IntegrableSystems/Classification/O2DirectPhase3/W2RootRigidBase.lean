module

public import IntegrableSystems.Classification.O2DirectPhase3.W2BlowupBranch
public import IntegrableSystems.Classification.O2DirectPhase3.NoE3PullCore

/-!
# Phase 3 (`W2RootRigidBase`): the tools of the 4-cube slice argument for root rigidity

Lane P6 (`docs/conjectures/o2-direct-phase3.md` §5.4–5.5). Everything happens in the polynomial ring
`K[z]` of the eleven initial coordinates `z = (x, x₁, x₂, x₃, x₄, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄)`.
Values of the cube equation are handled as pairs `(n, d)` (the value `n / d`), and `P` is evaluated on
pairs through the Boolean homogenization `homog (evalP P) n d`, which is affine in each pair.

## Contents
* `RFree t p` (`p` is fixed by `X_t ↦ 0`, i.e. does not involve `X_t`), `rr_lin_zero`, `rr_quad_zero`,
  `rr_binary`: a quadratic binary form that vanishes on a Möbius function of a fresh coordinate is zero.
* `homog_slot`: `homog (…, (a, b) at k, …) = a · homog(∂_k G) + b · homog(G|_{X_k=0})`.
* `rrDel P u n d`: the homogenized discriminant `Δ_{u7}` of `P` at the six other pairs;
  `homog_bilin`: the bilinear expansion in slots `u` and `7`.
* `rrDel_of_zero` (tool (Δ)(i)), `rrDel_of_moving` (tool (Δ)(ii), with a Möbius moving slot).
* `RMob`, `RChain`, `rrPhi_ne_zero`: tool (Ind) as a substitution lemma — a sum of products of
  homogenized multi-affine polynomials whose product sum is nonzero does not vanish on a Möbius chain.
* `rrDel_ne_zero`: for irreducible full-support `P`, `Δ_{u7}` does not vanish on a Möbius chain.
* `rMob_X`, `rMob_face`, `rMob_root`: the three kinds of chain members (a coordinate, a generic lower
  solve, a diagonal root).

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. Freeness and the binary lemma -/

/-- Setting the coordinate `t` to `0`. -/
def rrEv (t : Fin 11) : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
  aeval (update (X : Fin 11 → MvPolynomial (Fin 11) K) t 0)

/-- `p` does not involve the coordinate `t` (it is fixed by `X_t ↦ 0`). -/
def RFree (t : Fin 11) (p : MvPolynomial (Fin 11) K) : Prop := rrEv t p = p

theorem rrEv_X_self (t : Fin 11) : rrEv t (X t : MvPolynomial (Fin 11) K) = 0 := by
  simp [rrEv]

theorem rFree_of_notMem {t : Fin 11} {p : MvPolynomial (Fin 11) K} (h : t ∉ p.vars) :
    RFree t p := by
  have e : aeval (update (X : Fin 11 → MvPolynomial (Fin 11) K) t 0) p = aeval X p :=
    aeval_congr_vars fun v hv ↦ update_of_ne (fun (e : v = t) ↦ h (e ▸ hv)) _ _
  rw [RFree, rrEv, e, aeval_X_left_apply]

theorem rFree_of_vars {t : Fin 11} {p : MvPolynomial (Fin 11) K} {V : Finset (Fin 11)}
    (hp : p.vars ⊆ V) (ht : t ∉ V) : RFree t p :=
  rFree_of_notMem fun h ↦ ht (hp h)

theorem RFree.mul {t : Fin 11} {p q : MvPolynomial (Fin 11) K} (hp : RFree t p) (hq : RFree t q) :
    RFree t (p * q) := by
  unfold RFree at *; rw [map_mul, hp, hq]

theorem RFree.add {t : Fin 11} {p q : MvPolynomial (Fin 11) K} (hp : RFree t p) (hq : RFree t q) :
    RFree t (p + q) := by
  unfold RFree at *; rw [map_add, hp, hq]

theorem RFree.sub {t : Fin 11} {p q : MvPolynomial (Fin 11) K} (hp : RFree t p) (hq : RFree t q) :
    RFree t (p - q) := by
  unfold RFree at *; rw [map_sub, hp, hq]

theorem RFree.neg {t : Fin 11} {p : MvPolynomial (Fin 11) K} (hp : RFree t p) : RFree t (-p) := by
  unfold RFree at *; rw [map_neg, hp]

theorem rFree_zero (t : Fin 11) : RFree t (0 : MvPolynomial (Fin 11) K) := map_zero _

theorem rFree_one (t : Fin 11) : RFree t (1 : MvPolynomial (Fin 11) K) := map_one _

/-- `A X_t + B = 0` with `A, B` free of `t` forces `A = B = 0`. -/
theorem rr_lin_zero {t : Fin 11} {A B : MvPolynomial (Fin 11) K} (hA : RFree t A) (hB : RFree t B)
    (h : A * X t + B = 0) : A = 0 ∧ B = 0 := by
  have hB0 : B = 0 := by
    have e := congrArg (rrEv t) h
    rwa [map_add, map_mul, rrEv_X_self, hA, hB, mul_zero, zero_add, map_zero] at e
  refine ⟨?_, hB0⟩
  rw [hB0, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_right (X_ne_zero t)

/-- `A X_t² + B X_t + C = 0` with `A, B, C` free of `t` forces `A = B = C = 0`. -/
theorem rr_quad_zero {t : Fin 11} {A B C' : MvPolynomial (Fin 11) K} (hA : RFree t A)
    (hB : RFree t B) (hC : RFree t C') (h : A * X t ^ 2 + B * X t + C' = 0) :
    A = 0 ∧ B = 0 ∧ C' = 0 := by
  have hC0 : C' = 0 := by
    have e := congrArg (rrEv t) h
    rwa [map_add, map_add, map_mul, map_mul, map_pow, rrEv_X_self, hA, hB, hC, zero_pow two_ne_zero,
      mul_zero, mul_zero, zero_add, zero_add, map_zero] at e
  have h' : (A * X t + B) * X t = 0 := by rw [hC0, add_zero] at h; linear_combination h
  have h'' := (mul_eq_zero.mp h').resolve_right (X_ne_zero t)
  obtain ⟨hA0, hB0⟩ := rr_lin_zero hA hB h''
  exact ⟨hA0, hB0, hC0⟩

/-- **Binary lemma.** A binary quadratic form `c₂ Y² + c₁ Y Z + c₀ Z²` (coefficients free of `t`) that
vanishes at `(Y, Z) = (αX_t + β, γX_t + δ)` with `αδ - βγ ≠ 0` (free of `t`) is zero. -/
theorem rr_binary {t : Fin 11} {c2 c1 c0 a b g d : MvPolynomial (Fin 11) K}
    (h2 : RFree t c2) (h1 : RFree t c1) (h0 : RFree t c0) (ha : RFree t a) (hb : RFree t b)
    (hg : RFree t g) (hd : RFree t d) (hdet : a * d - b * g ≠ 0)
    (h : (a * X t + b) ^ 2 * c2 + (a * X t + b) * (g * X t + d) * c1 + (g * X t + d) ^ 2 * c0 = 0) :
    c2 = 0 ∧ c1 = 0 ∧ c0 = 0 := by
  have hq : (a ^ 2 * c2 + a * c1 * g + c0 * g ^ 2) * X t ^ 2 +
      (2 * a * b * c2 + a * c1 * d + b * c1 * g + 2 * c0 * d * g) * X t +
      (b ^ 2 * c2 + b * c1 * d + c0 * d ^ 2) = 0 := by linear_combination h
  have fA : RFree t (a ^ 2 * c2 + a * c1 * g + c0 * g ^ 2) := by
    unfold RFree at *; simp only [map_add, map_mul, map_pow, ha, hg, h2, h1, h0]
  have fB : RFree t (2 * a * b * c2 + a * c1 * d + b * c1 * g + 2 * c0 * d * g) := by
    unfold RFree at *; simp only [map_add, map_mul, map_ofNat, ha, hb, hg, hd, h2, h1, h0]
  have fC : RFree t (b ^ 2 * c2 + b * c1 * d + c0 * d ^ 2) := by
    unfold RFree at *; simp only [map_add, map_mul, map_pow, hb, hd, h2, h1, h0]
  obtain ⟨eA, eB, eC⟩ := rr_quad_zero fA fB fC hq
  have hdet2 : (a * d - b * g) ^ 2 ≠ 0 := pow_ne_zero 2 hdet
  refine ⟨?_, ?_, ?_⟩
  · refine (mul_eq_zero.mp ?_).resolve_left hdet2
    linear_combination d ^ 2 * eA - d * g * eB + g ^ 2 * eC
  · refine (mul_eq_zero.mp ?_).resolve_left hdet2
    linear_combination -2 * b * d * eA + (a * d + b * g) * eB - 2 * a * g * eC
  · refine (mul_eq_zero.mp ?_).resolve_left hdet2
    linear_combination b ^ 2 * eA - a * b * eB + a ^ 2 * eC

/-! ## §2. Homogenization in one slot -/

section Slot

variable {A : Type*} [CommRing A] [Algebra K A]

theorem homog_evalP_add (G H : MvPolynomial (Fin 8) K) (n d : Fin 8 → A) :
    homog (evalP (G + H)) n d = homog (evalP G) n d + homog (evalP H) n d := by
  simp only [homog, ← Finset.sum_add_distrib, evalP, map_add, add_mul]

theorem homog_evalP_neg (G : MvPolynomial (Fin 8) K) (n d : Fin 8 → A) :
    homog (evalP (-G)) n d = -homog (evalP G) n d := by
  simp only [homog, ← Finset.sum_neg_distrib, evalP, map_neg, neg_mul]

theorem homog_evalP_zero (n d : Fin 8 → A) : homog (evalP (0 : MvPolynomial (Fin 8) K)) n d = 0 := by
  simp [homog, evalP]

private theorem homog_X_mul_one (k : Fin 8) (G : MvPolynomial (Fin 8) K) (n d : Fin 8 → A) :
    homog (evalP (X k * G)) (update n k 1) (update d k 1) =
      homog (evalP G) (update n k 1) (update d k 1) := by
  unfold homog
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hk : k ∈ S
  · simp [evalP, boolVec, hk]
  · have h0 : ∏ j ∈ Sᶜ, (update d k (1 : A) j - update n k 1 j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_compl.mpr hk) (by simp)
    simp [h0]

private theorem homog_X_mul_zero (k : Fin 8) (G : MvPolynomial (Fin 8) K) (n d : Fin 8 → A) :
    homog (evalP (X k * G)) (update n k 0) (update d k 1) = 0 := by
  unfold homog
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  by_cases hk : k ∈ S
  · have h0 : ∏ j ∈ S, update n k (0 : A) j = 0 := Finset.prod_eq_zero hk (by simp)
    rw [h0, zero_mul, mul_zero]
  · simp [evalP, boolVec, hk]

/-- **One slot**: for `G` of degree `≤ 1` in `X_k`,
`homog (…, (a, b) at k, …) = a · homog(∂_k G, (0,1) at k) + b · homog(G|_{X_k=0}, (0,1) at k)`. -/
theorem homog_slot {G : MvPolynomial (Fin 8) K} {k : Fin 8} (hdeg : G.degreeOf k ≤ 1)
    (n d : Fin 8 → A) (a b : A) :
    homog (evalP G) (update n k a) (update d k b) =
      a * homog (evalP (pderiv k G)) (update n k 0) (update d k 1) +
        b * homog (evalP (evalVarZero k G)) (update n k 0) (update d k 1) := by
  have hG := eq_pderiv_mul_X_add_of_deg_le_one hdeg
  have h1 : k ∉ (pderiv k G).vars := notMem_vars_pderiv_of_deg_le_one hdeg
  have h0 : k ∉ (evalVarZero k G).vars := notMem_vars_evalVarZero k G
  conv_lhs => rw [hG, mul_comm]
  rw [homog_evalP_add, homog_update_slot, homog_X_mul_one, homog_X_mul_zero,
    homog_evalP_update_of_not_mem h1 n d 1 1, homog_evalP_update_of_not_mem h0 n d a b]
  ring

/-- Homogenization at `(0, 1)` in every slot is the constant term. -/
theorem homog_evalP_zero_one (G : MvPolynomial (Fin 8) K) :
    homog (evalP G) (0 : Fin 8 → A) 1 = algebraMap K A (eval 0 G) := by
  unfold homog
  rw [Finset.sum_eq_single (∅ : Finset (Fin 8))]
  · have hb : boolVec (K := K) (∅ : Finset (Fin 8)) = 0 := by funext j; simp [boolVec]
    simp [hb, evalP]
  · intro S _ hS
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    rw [Finset.prod_eq_zero hj (by simp), zero_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem map_homog_rr {B : Type*} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (Q : (Fin 8 → K) → K) (n d : Fin 8 → A) :
    φ (homog Q n d) = homog Q (φ ∘ n) (φ ∘ d) := by
  simp only [homog, map_sum, map_mul, map_prod, map_sub, AlgHom.commutes, comp_apply]

end Slot

theorem rFree_homog {t : Fin 11} (Q : (Fin 8 → K) → K) {n d : Fin 8 → MvPolynomial (Fin 11) K}
    (hn : ∀ j, RFree t (n j)) (hd : ∀ j, RFree t (d j)) : RFree t (homog Q n d) := by
  unfold RFree
  rw [map_homog_rr]
  congr 1
  · funext j; exact hn j
  · funext j; exact hd j

/-! ## §3. The discriminant `Δ_{u7}` on pairs -/

/-- The four coefficients of `P = α X_u X_7 + β X_u + γ X_7 + δ`. -/
def rrAl (P : MvPolynomial (Fin 8) K) (u : Fin 8) : MvPolynomial (Fin 8) K := pderiv u (pderiv 7 P)
def rrBe (P : MvPolynomial (Fin 8) K) (u : Fin 8) : MvPolynomial (Fin 8) K :=
  pderiv u (evalVarZero 7 P)
def rrGa (P : MvPolynomial (Fin 8) K) (u : Fin 8) : MvPolynomial (Fin 8) K :=
  evalVarZero u (pderiv 7 P)
def rrDe (P : MvPolynomial (Fin 8) K) (u : Fin 8) : MvPolynomial (Fin 8) K :=
  evalVarZero u (evalVarZero 7 P)

/-- The pair vector with slots `u` and `7` reset to `(0, 1)`. -/
def rrN0 (u : Fin 8) (n : Fin 8 → MvPolynomial (Fin 11) K) : Fin 8 → MvPolynomial (Fin 11) K :=
  update (update n u 0) 7 0
def rrD0 (u : Fin 8) (d : Fin 8 → MvPolynomial (Fin 11) K) : Fin 8 → MvPolynomial (Fin 11) K :=
  update (update d u 1) 7 1

/-- The homogenized discriminant `Δ_{u7} = αδ - βγ` at the six pairs other than `u, 7`. -/
def rrDel (P : MvPolynomial (Fin 8) K) (u : Fin 8) (n d : Fin 8 → MvPolynomial (Fin 11) K) :
    MvPolynomial (Fin 11) K :=
  homog (evalP (rrAl P u)) (rrN0 u n) (rrD0 u d) * homog (evalP (rrDe P u)) (rrN0 u n) (rrD0 u d) -
    homog (evalP (rrBe P u)) (rrN0 u n) (rrD0 u d) * homog (evalP (rrGa P u)) (rrN0 u n) (rrD0 u d)

theorem rrDel_congr (P : MvPolynomial (Fin 8) K) (u : Fin 8) {n d n' d' : Fin 8 → MvPolynomial (Fin 11) K}
    (h : ∀ j, j ≠ u → j ≠ 7 → n' j = n j ∧ d' j = d j) : rrDel P u n' d' = rrDel P u n d := by
  have e1 : rrN0 u n' = rrN0 u n := by
    funext j; unfold rrN0
    by_cases h7 : j = 7
    · subst h7; simp
    · by_cases hu : j = u
      · subst hu; simp [update_of_ne h7]
      · simp [update_of_ne h7, update_of_ne hu, (h j hu h7).1]
  have e2 : rrD0 u d' = rrD0 u d := by
    funext j; unfold rrD0
    by_cases h7 : j = 7
    · subst h7; simp
    · by_cases hu : j = u
      · subst hu; simp [update_of_ne h7]
      · simp [update_of_ne h7, update_of_ne hu, (h j hu h7).2]
  rw [rrDel, rrDel, e1, e2]

/-- **Bilinear expansion** in slots `u` and `7`. -/
theorem homog_bilin {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {u : Fin 8} (hu : u ≠ 7)
    (n d : Fin 8 → MvPolynomial (Fin 11) K) (a b m e : MvPolynomial (Fin 11) K) :
    homog (evalP P) (update (update n u a) 7 m) (update (update d u b) 7 e) =
      a * m * homog (evalP (rrAl P u)) (rrN0 u n) (rrD0 u d) +
      a * e * homog (evalP (rrBe P u)) (rrN0 u n) (rrD0 u d) +
      b * m * homog (evalP (rrGa P u)) (rrN0 u n) (rrD0 u d) +
      b * e * homog (evalP (rrDe P u)) (rrN0 u n) (rrD0 u d) := by
  have hA : (pderiv 7 P).degreeOf u ≤ 1 := (degreeOf_pderiv_le_self 7 u P).trans (hMA u)
  have hB : (evalVarZero 7 P).degreeOf u ≤ 1 := by
    rw [evalVarZero_eq_evalSetZero]; exact (degreeOf_evalSetZero_le _ _ _).trans (hMA u)
  have e1 : update (update n 7 (0 : MvPolynomial (Fin 11) K)) u 0 = rrN0 u n :=
    update_comm hu.symm 0 0 n
  have e2 : update (update d 7 (1 : MvPolynomial (Fin 11) K)) u 1 = rrD0 u d :=
    update_comm hu.symm 1 1 d
  rw [homog_slot (hMA 7), update_comm hu a 0 n, update_comm hu b 1 d, homog_slot hA, homog_slot hB,
    e1, e2]
  simp only [rrAl, rrBe, rrGa, rrDe]
  ring

/-- Affine dependence on the last pair: `homog (…, (m, e) at 7) = m · A + e · B`, where `A, B` are the
values at `(1, 0)` and `(0, 1)`. -/
theorem homog_seven {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (n d : Fin 8 → MvPolynomial (Fin 11) K) (m e : MvPolynomial (Fin 11) K) :
    homog (evalP P) (update n 7 m) (update d 7 e) =
      m * homog (evalP P) (update n 7 1) (update d 7 0) +
        e * homog (evalP P) (update n 7 0) (update d 7 1) := by
  rw [homog_slot (hMA 7), homog_slot (hMA 7) n d 1 0, homog_slot (hMA 7) n d 0 1]
  ring

/-- **Tool (Δ)(i).** If the upper vector `(B, A)` of the pair vector vanishes, then `Δ_{u7} = 0` for
every slot `u ≠ 7` whose pair is nonzero. -/
theorem rrDel_of_zero {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {u : Fin 8} (hu : u ≠ 7)
    {n d : Fin 8 → MvPolynomial (Fin 11) K} (hB : homog (evalP P) (update n 7 0) (update d 7 1) = 0)
    (hA : homog (evalP P) (update n 7 1) (update d 7 0) = 0) (hne : ¬(n u = 0 ∧ d u = 0)) :
    rrDel P u n d = 0 := by
  have e : ∀ m e', homog (evalP P) (update n 7 m) (update d 7 e') =
      homog (evalP P) (update (update n u (n u)) 7 m) (update (update d u (d u)) 7 e') := by
    intro m e'; rw [update_eq_self, update_eq_self]
  rw [e, homog_bilin hMA hu] at hB hA
  set al := homog (evalP (rrAl P u)) (rrN0 u n) (rrD0 u d)
  set be := homog (evalP (rrBe P u)) (rrN0 u n) (rrD0 u d)
  set ga := homog (evalP (rrGa P u)) (rrN0 u n) (rrD0 u d)
  set de := homog (evalP (rrDe P u)) (rrN0 u n) (rrD0 u d)
  have h1 : n u * (al * de - be * ga) = 0 := by linear_combination de * hA - ga * hB
  have h2 : d u * (al * de - be * ga) = 0 := by linear_combination -be * hA + al * hB
  show al * de - be * ga = 0
  by_cases hn : n u = 0
  · exact (mul_eq_zero.mp h2).resolve_left fun h ↦ hne ⟨hn, h⟩
  · exact (mul_eq_zero.mp h1).resolve_left hn

theorem rFree_rrN0 {t : Fin 11} {u : Fin 8} {n : Fin 8 → MvPolynomial (Fin 11) K}
    (h : ∀ j, j ≠ u → j ≠ 7 → RFree t (n j)) (j : Fin 8) : RFree t (rrN0 u n j) := by
  unfold rrN0
  by_cases h7 : j = 7
  · subst h7; rw [update_self]; exact rFree_zero t
  · by_cases hu : j = u
    · subst hu; rw [update_of_ne h7, update_self]; exact rFree_zero t
    · rw [update_of_ne h7, update_of_ne hu]; exact h j hu h7

theorem rFree_rrD0 {t : Fin 11} {u : Fin 8} {d : Fin 8 → MvPolynomial (Fin 11) K}
    (h : ∀ j, j ≠ u → j ≠ 7 → RFree t (d j)) (j : Fin 8) : RFree t (rrD0 u d j) := by
  unfold rrD0
  by_cases h7 : j = 7
  · subst h7; rw [update_self]; exact rFree_one t
  · by_cases hu : j = u
    · subst hu; rw [update_of_ne h7, update_self]; exact rFree_one t
    · rw [update_of_ne h7, update_of_ne hu]; exact h j hu h7

/-- **Tool (Δ)(ii).** Let slot `u` carry a Möbius function `(αX_c + β, γX_c + δ)` of a coordinate
`c` (`αδ - βγ ≠ 0`), let all other pairs and a nonzero pair `T` be free of `c`, and let `T` be a root
of the cube: `P(…, T) = 0`. Then `Δ_{u7} = 0`. -/
theorem rrDel_of_moving {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {u : Fin 8} (hu : u ≠ 7)
    {n d : Fin 8 → MvPolynomial (Fin 11) K} {c : Fin 11} {α β γ δ Tn Td : MvPolynomial (Fin 11) K}
    (hα : RFree c α) (hβ : RFree c β) (hγ : RFree c γ) (hδ : RFree c δ)
    (hdet : α * δ - β * γ ≠ 0) (hnu : n u = α * X c + β) (hdu : d u = γ * X c + δ)
    (hn : ∀ j, j ≠ u → j ≠ 7 → RFree c (n j)) (hd : ∀ j, j ≠ u → j ≠ 7 → RFree c (d j))
    (hTn : RFree c Tn) (hTd : RFree c Td) (hT : ¬(Tn = 0 ∧ Td = 0))
    (h : homog (evalP P) (update n 7 Tn) (update d 7 Td) = 0) : rrDel P u n d = 0 := by
  have e : homog (evalP P) (update n 7 Tn) (update d 7 Td) =
      homog (evalP P) (update (update n u (n u)) 7 Tn) (update (update d u (d u)) 7 Td) := by
    rw [update_eq_self, update_eq_self]
  rw [e, homog_bilin hMA hu, hnu, hdu] at h
  have fN := rFree_rrN0 hn
  have fD := rFree_rrD0 hd
  have fal : RFree c (homog (evalP (rrAl P u)) (rrN0 u n) (rrD0 u d)) := rFree_homog _ fN fD
  have fbe : RFree c (homog (evalP (rrBe P u)) (rrN0 u n) (rrD0 u d)) := rFree_homog _ fN fD
  have fga : RFree c (homog (evalP (rrGa P u)) (rrN0 u n) (rrD0 u d)) := rFree_homog _ fN fD
  have fde : RFree c (homog (evalP (rrDe P u)) (rrN0 u n) (rrD0 u d)) := rFree_homog _ fN fD
  set al := homog (evalP (rrAl P u)) (rrN0 u n) (rrD0 u d)
  set be := homog (evalP (rrBe P u)) (rrN0 u n) (rrD0 u d)
  set ga := homog (evalP (rrGa P u)) (rrN0 u n) (rrD0 u d)
  set de := homog (evalP (rrDe P u)) (rrN0 u n) (rrD0 u d)
  set E1 := Tn * al + Td * be
  set E0 := Tn * ga + Td * de
  have fE1 : RFree c E1 := (hTn.mul fal).add (hTd.mul fbe)
  have fE0 : RFree c E0 := (hTn.mul fga).add (hTd.mul fde)
  obtain ⟨h1, h2⟩ := rr_lin_zero (hα.mul fE1 |>.add (hγ.mul fE0)) (hβ.mul fE1 |>.add (hδ.mul fE0))
    (show (α * E1 + γ * E0) * X c + (β * E1 + δ * E0) = 0 by linear_combination h)
  have eE1 : E1 = 0 := (mul_eq_zero.mp (show (α * δ - β * γ) * E1 = 0 by
    linear_combination δ * h1 - γ * h2)).resolve_left hdet
  have eE0 : E0 = 0 := (mul_eq_zero.mp (show (α * δ - β * γ) * E0 = 0 by
    linear_combination -β * h1 + α * h2)).resolve_left hdet
  have k1 : Tn * (al * de - be * ga) = 0 := by linear_combination de * eE1 - be * eE0
  have k2 : Td * (al * de - be * ga) = 0 := by linear_combination -ga * eE1 + al * eE0
  show al * de - be * ga = 0
  by_cases hT0 : Tn = 0
  · exact (mul_eq_zero.mp k2).resolve_left fun h ↦ hT ⟨hT0, h⟩
  · exact (mul_eq_zero.mp k1).resolve_left hT0

/-! ## §4. Tool (Ind): Möbius chains -/

/-- `(a, b)` is a Möbius function `(αX_t + β, γX_t + δ)` of the coordinate `t`, `αδ - βγ ≠ 0`. -/
def RMob (t : Fin 11) (a b : MvPolynomial (Fin 11) K) : Prop :=
  ∃ α β γ δ : MvPolynomial (Fin 11) K, RFree t α ∧ RFree t β ∧ RFree t γ ∧ RFree t δ ∧
    α * δ - β * γ ≠ 0 ∧ a = α * X t + β ∧ b = γ * X t + δ

/-- A **Möbius chain** on the slots `J`: each newly inserted slot is a Möbius function of a coordinate
that occurs in none of the earlier slots (whose variables lie in `V j`). -/
inductive RChain (n d : Fin 8 → MvPolynomial (Fin 11) K) (V : Fin 8 → Finset (Fin 11)) :
    Finset (Fin 8) → Prop
  | nil : RChain n d V ∅
  | cons {J : Finset (Fin 8)} (k : Fin 8) (t : Fin 11) (hk : k ∉ J) (hm : RMob t (n k) (d k))
      (hJ : ∀ j ∈ J, t ∉ V j) (h : RChain n d V J) : RChain n d V (insert k J)

/-- Mask: keep the pairs of `J`, put `(0, 1)` elsewhere. -/
def rrMaskN (J : Finset (Fin 8)) (n : Fin 8 → MvPolynomial (Fin 11) K) : Fin 8 → MvPolynomial (Fin 11) K :=
  fun j ↦ if j ∈ J then n j else 0
def rrMaskD (J : Finset (Fin 8)) (d : Fin 8 → MvPolynomial (Fin 11) K) : Fin 8 → MvPolynomial (Fin 11) K :=
  fun j ↦ if j ∈ J then d j else 1

/-- `Σ_r homog(A_r) · homog(B_r)`. -/
def rrPhi (L : List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K))
    (n d : Fin 8 → MvPolynomial (Fin 11) K) : MvPolynomial (Fin 11) K :=
  (L.map fun p ↦ homog (evalP p.1) n d * homog (evalP p.2) n d).sum

/-- `Σ_r A_r · B_r`. -/
def rrF (L : List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K)) : MvPolynomial (Fin 8) K :=
  (L.map fun p ↦ p.1 * p.2).sum

private def rrL2 (k : Fin 8) (L : List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K)) :
    List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K) :=
  L.map fun p ↦ (pderiv k p.1, pderiv k p.2)
private def rrL1 (k : Fin 8) (L : List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K)) :
    List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K) :=
  L.map (fun p ↦ (pderiv k p.1, evalVarZero k p.2)) ++ L.map (fun p ↦ (evalVarZero k p.1, pderiv k p.2))
private def rrL0 (k : Fin 8) (L : List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K)) :
    List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K) :=
  L.map fun p ↦ (evalVarZero k p.1, evalVarZero k p.2)

private theorem rrF_split (k : Fin 8) (L : List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K))
    (hL : ∀ p ∈ L, p.1.degreeOf k ≤ 1 ∧ p.2.degreeOf k ≤ 1) :
    rrF L = X k ^ 2 * rrF (rrL2 k L) + X k * rrF (rrL1 k L) + rrF (rrL0 k L) := by
  induction L with
  | nil => simp [rrF, rrL2, rrL1, rrL0]
  | cons p L ih =>
    have ih' := ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
    obtain ⟨h1, h2⟩ := hL p List.mem_cons_self
    have e1 := eq_pderiv_mul_X_add_of_deg_le_one h1
    have e2 := eq_pderiv_mul_X_add_of_deg_le_one h2
    simp only [rrF, rrL2, rrL1, rrL0, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append] at ih' ⊢
    rw [ih']
    conv_lhs => rw [e1, e2]
    ring

private theorem rrPhi_split {k : Fin 8} (L : List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K))
    (hL : ∀ p ∈ L, p.1.degreeOf k ≤ 1 ∧ p.2.degreeOf k ≤ 1) (n d : Fin 8 → MvPolynomial (Fin 11) K)
    (a b : MvPolynomial (Fin 11) K) :
    rrPhi L (update n k a) (update d k b) =
      a ^ 2 * rrPhi (rrL2 k L) (update n k 0) (update d k 1) +
        a * b * rrPhi (rrL1 k L) (update n k 0) (update d k 1) +
        b ^ 2 * rrPhi (rrL0 k L) (update n k 0) (update d k 1) := by
  induction L with
  | nil => simp [rrPhi, rrL2, rrL1, rrL0]
  | cons p L ih =>
    have ih' := ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
    obtain ⟨h1, h2⟩ := hL p List.mem_cons_self
    simp only [rrPhi, rrL2, rrL1, rrL0, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append] at ih' ⊢
    rw [homog_slot h1, homog_slot h2]
    linear_combination ih'

private theorem rFree_rrPhi {t : Fin 11} (L : List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K))
    {n d : Fin 8 → MvPolynomial (Fin 11) K} (hn : ∀ j, RFree t (n j)) (hd : ∀ j, RFree t (d j)) :
    RFree t (rrPhi L n d) := by
  induction L with
  | nil => exact rFree_zero t
  | cons p L ih =>
    simp only [rrPhi, List.map_cons, List.sum_cons] at ih ⊢
    exact ((rFree_homog _ hn hd).mul (rFree_homog _ hn hd)).add ih

private theorem rrPhi_zero_one (L : List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K)) :
    rrPhi L (0 : Fin 8 → MvPolynomial (Fin 11) K) 1 =
      algebraMap K (MvPolynomial (Fin 11) K) (eval 0 (rrF L)) := by
  induction L with
  | nil => simp [rrPhi, rrF]
  | cons p L ih =>
    simp only [rrPhi, rrF, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, homog_evalP_zero_one, homog_evalP_zero_one, map_add, map_mul, map_add, map_mul]

private theorem vars_rrF_subset {J : Finset (Fin 8)}
    (L : List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K))
    (hL : ∀ p ∈ L, p.1.vars ⊆ J ∧ p.2.vars ⊆ J) : (rrF L).vars ⊆ J := by
  induction L with
  | nil => simp [rrF]
  | cons p L ih =>
    simp only [rrF, List.map_cons, List.sum_cons] at ih ⊢
    obtain ⟨h1, h2⟩ := hL p List.mem_cons_self
    refine (vars_add_subset _ _).trans (Finset.union_subset ?_ (ih fun q hq ↦
      hL q (List.mem_cons_of_mem _ hq)))
    exact (vars_mul _ _).trans (Finset.union_subset h1 h2)

private theorem polyMA_pderiv' {A : MvPolynomial (Fin 8) K} (h : PolyMA A) (k : Fin 8) :
    PolyMA (pderiv k A) := fun v ↦ (degreeOf_pderiv_le_self k v A).trans (h v)

private theorem polyMA_evalVarZero' {A : MvPolynomial (Fin 8) K} (h : PolyMA A) (k : Fin 8) :
    PolyMA (evalVarZero k A) := fun v ↦ by
  rw [evalVarZero_eq_evalSetZero]; exact (degreeOf_evalSetZero_le _ _ _).trans (h v)

private theorem vars_pderiv_sub {A : MvPolynomial (Fin 8) K} {J : Finset (Fin 8)} {k : Fin 8}
    (h : PolyMA A) (hA : A.vars ⊆ insert k J) : (pderiv k A).vars ⊆ J := by
  intro v hv
  have h1 := hA (vars_pderiv_subset k A hv)
  rcases Finset.mem_insert.mp h1 with h2 | h2
  · subst h2; exact absurd hv (notMem_vars_pderiv_of_deg_le_one (h v))
  · exact h2

private theorem vars_evalVarZero_sub {A : MvPolynomial (Fin 8) K} {J : Finset (Fin 8)} {k : Fin 8}
    (hA : A.vars ⊆ insert k J) : (evalVarZero k A).vars ⊆ J := by
  intro v hv
  have h1 := hA (vars_evalVarZero_subset k A hv)
  rcases Finset.mem_insert.mp h1 with h2 | h2
  · subst h2; exact absurd hv (notMem_vars_evalVarZero v A)
  · exact h2

/-- **Tool (Ind).** On a Möbius chain over `J` (pairs outside `J` masked to `(0, 1)`), the form
`Σ_r homog(A_r) homog(B_r)` of multi-affine `A_r, B_r` in the slots of `J` is nonzero as soon as the
polynomial `Σ_r A_r B_r` is nonzero. -/
theorem rrPhi_ne_zero {n d : Fin 8 → MvPolynomial (Fin 11) K} {V : Fin 8 → Finset (Fin 11)}
    {J : Finset (Fin 8)} (hch : RChain n d V J) :
    (∀ j ∈ J, (n j).vars ⊆ V j ∧ (d j).vars ⊆ V j) →
    ∀ L : List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K),
      (∀ p ∈ L, PolyMA p.1 ∧ PolyMA p.2 ∧ p.1.vars ⊆ J ∧ p.2.vars ⊆ J) → rrF L ≠ 0 →
      rrPhi L (rrMaskN J n) (rrMaskD J d) ≠ 0 := by
  induction hch with
  | nil =>
    intro _ L hL hF h0
    have hm : rrMaskN ∅ n = 0 := by funext j; simp [rrMaskN]
    have hm' : rrMaskD ∅ d = 1 := by funext j; simp [rrMaskD]
    rw [hm, hm', rrPhi_zero_one] at h0
    have h0' : eval 0 (rrF L) = 0 :=
      (algebraMap K (MvPolynomial (Fin 11) K)).injective (by rw [h0, map_zero])
    have hv : (rrF L).vars = ∅ := Finset.subset_empty.mp
      (vars_rrF_subset L fun p hp ↦ ⟨(hL p hp).2.2.1, (hL p hp).2.2.2⟩)
    have hc := eq_C_of_vars_empty hv
    have hc0 : (rrF L).coeff 0 = 0 := by
      rw [hc, eval_C] at h0'; exact h0'
    exact hF (by rw [hc, hc0, C_0])
  | @cons J k t hk hm hJ h ih =>
    intro hV L hL hF h0
    have eN : rrMaskN (insert k J) n = update (rrMaskN J n) k (n k) := by
      funext j; by_cases hj : j = k
      · subst hj; simp [rrMaskN]
      · simp [rrMaskN, hj]
    have eD : rrMaskD (insert k J) d = update (rrMaskD J d) k (d k) := by
      funext j; by_cases hj : j = k
      · subst hj; simp [rrMaskD]
      · simp [rrMaskD, hj]
    have eN0 : update (rrMaskN J n) k 0 = rrMaskN J n := by
      rw [update_eq_self_iff]; simp [rrMaskN, hk]
    have eD0 : update (rrMaskD J d) k 1 = rrMaskD J d := by
      rw [update_eq_self_iff]; simp [rrMaskD, hk]
    have hdeg : ∀ p ∈ L, p.1.degreeOf k ≤ 1 ∧ p.2.degreeOf k ≤ 1 :=
      fun p hp ↦ ⟨(hL p hp).1 k, (hL p hp).2.1 k⟩
    rw [eN, eD, rrPhi_split L hdeg, eN0, eD0] at h0
    obtain ⟨α, β, γ, δ, fα, fβ, fγ, fδ, hdet, ha, hb⟩ := hm
    rw [ha, hb] at h0
    have hfN : ∀ j, RFree t (rrMaskN J n j) := fun j ↦ by
      unfold rrMaskN; split_ifs with hj
      · exact rFree_of_vars (hV j (Finset.mem_insert_of_mem hj)).1 (hJ j hj)
      · exact rFree_zero t
    have hfD : ∀ j, RFree t (rrMaskD J d j) := fun j ↦ by
      unfold rrMaskD; split_ifs with hj
      · exact rFree_of_vars (hV j (Finset.mem_insert_of_mem hj)).2 (hJ j hj)
      · exact rFree_one t
    obtain ⟨c2, c1, c0⟩ := rr_binary (rFree_rrPhi (rrL2 k L) hfN hfD)
      (rFree_rrPhi (rrL1 k L) hfN hfD) (rFree_rrPhi (rrL0 k L) hfN hfD) fα fβ fγ fδ hdet h0
    have hV' : ∀ j ∈ J, (n j).vars ⊆ V j ∧ (d j).vars ⊆ V j :=
      fun j hj ↦ hV j (Finset.mem_insert_of_mem hj)
    have hL2 : ∀ p ∈ rrL2 k L, PolyMA p.1 ∧ PolyMA p.2 ∧ p.1.vars ⊆ J ∧ p.2.vars ⊆ J := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨h1, h2, h3, h4⟩ := hL q hq
      exact ⟨polyMA_pderiv' h1 k, polyMA_pderiv' h2 k, vars_pderiv_sub h1 h3, vars_pderiv_sub h2 h4⟩
    have hL0 : ∀ p ∈ rrL0 k L, PolyMA p.1 ∧ PolyMA p.2 ∧ p.1.vars ⊆ J ∧ p.2.vars ⊆ J := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨h1, h2, h3, h4⟩ := hL q hq
      exact ⟨polyMA_evalVarZero' h1 k, polyMA_evalVarZero' h2 k, vars_evalVarZero_sub h3,
        vars_evalVarZero_sub h4⟩
    have hL1 : ∀ p ∈ rrL1 k L, PolyMA p.1 ∧ PolyMA p.2 ∧ p.1.vars ⊆ J ∧ p.2.vars ⊆ J := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        obtain ⟨h1, h2, h3, h4⟩ := hL q hq
        exact ⟨polyMA_pderiv' h1 k, polyMA_evalVarZero' h2 k, vars_pderiv_sub h1 h3,
          vars_evalVarZero_sub h4⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        obtain ⟨h1, h2, h3, h4⟩ := hL q hq
        exact ⟨polyMA_evalVarZero' h1 k, polyMA_pderiv' h2 k, vars_evalVarZero_sub h3,
          vars_pderiv_sub h2 h4⟩
    have f2 : rrF (rrL2 k L) = 0 := by by_contra hc; exact ih hV' _ hL2 hc c2
    have f1 : rrF (rrL1 k L) = 0 := by by_contra hc; exact ih hV' _ hL1 hc c1
    have f0 : rrF (rrL0 k L) = 0 := by by_contra hc; exact ih hV' _ hL0 hc c0
    exact hF (by rw [rrF_split k L hdeg, f2, f1, f0]; ring)

/-! ## §5. `Δ_{u7}` does not vanish on a Möbius chain -/

theorem rrDel_eq_rrPhi (P : MvPolynomial (Fin 8) K) (u : Fin 8) (n d : Fin 8 → MvPolynomial (Fin 11) K) :
    rrDel P u n d = rrPhi [(rrAl P u, rrDe P u), (-rrBe P u, rrGa P u)] (rrN0 u n) (rrD0 u d) := by
  simp only [rrDel, rrPhi, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    homog_evalP_neg]
  ring

theorem rrF_del {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (u : Fin 8) :
    rrF [(rrAl P u, rrDe P u), (-rrBe P u, rrGa P u)] = -splitDet P u := by
  have hA : (pderiv 7 P).degreeOf u ≤ 1 := (degreeOf_pderiv_le_self 7 u P).trans (hMA u)
  have hB : (evalVarZero 7 P).degreeOf u ≤ 1 := polyMA_evalVarZero' hMA 7 u
  have eA := eq_pderiv_mul_X_add_of_deg_le_one hA
  have eB := eq_pderiv_mul_X_add_of_deg_le_one hB
  simp only [rrF, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rrAl, rrBe, rrGa, rrDe,
    splitDet]
  linear_combination pderiv u (evalVarZero 7 P) * eA - pderiv u (pderiv 7 P) * eB

/-- **`Δ_{u7}` on a Möbius chain.** For irreducible full-support multi-affine `P` and a Möbius chain on
the six slots other than `u, 7`, `Δ_{u7} ≠ 0`. -/
theorem rrDel_ne_zero {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) {u : Fin 8} (hu : u ≠ 7) {n d : Fin 8 → MvPolynomial (Fin 11) K}
    {V : Fin 8 → Finset (Fin 11)} {J : Finset (Fin 8)} (hJ : ∀ j, j ∈ J ↔ (j ≠ u ∧ j ≠ 7))
    (hch : RChain n d V J) (hV : ∀ j ∈ J, (n j).vars ⊆ V j ∧ (d j).vars ⊆ V j) :
    rrDel P u n d ≠ 0 := by
  have eN : rrN0 u n = rrMaskN J n := by
    funext j; unfold rrN0 rrMaskN
    by_cases h7 : j = 7
    · subst h7; simp [(hJ 7).not.mpr (by simp)]
    · by_cases hju : j = u
      · subst hju; simp [update_of_ne h7, (hJ j).not.mpr (by simp)]
      · simp [update_of_ne h7, update_of_ne hju, (hJ j).mpr ⟨hju, h7⟩]
  have eD : rrD0 u d = rrMaskD J d := by
    funext j; unfold rrD0 rrMaskD
    by_cases h7 : j = 7
    · subst h7; simp [(hJ 7).not.mpr (by simp)]
    · by_cases hju : j = u
      · subst hju; simp [update_of_ne h7, (hJ j).not.mpr (by simp)]
      · simp [update_of_ne h7, update_of_ne hju, (hJ j).mpr ⟨hju, h7⟩]
  rw [rrDel_eq_rrPhi, eN, eD]
  have hA : PolyMA (pderiv 7 P) := polyMA_pderiv' hMA 7
  have hB : PolyMA (evalVarZero 7 P) := polyMA_evalVarZero' hMA 7
  have v7A : (7 : Fin 8) ∉ (pderiv 7 P).vars := notMem_vars_pderiv_of_deg_le_one (hMA 7)
  have v7B : (7 : Fin 8) ∉ (evalVarZero 7 P).vars := notMem_vars_evalVarZero 7 P
  have hsub : ∀ {G : MvPolynomial (Fin 8) K}, u ∉ G.vars → (7 : Fin 8) ∉ G.vars → G.vars ⊆ J :=
    fun {G} h1 h2 v hv ↦ (hJ v).mpr ⟨fun e ↦ h1 (e ▸ hv), fun e ↦ h2 (e ▸ hv)⟩
  have mAl : PolyMA (rrAl P u) ∧ (rrAl P u).vars ⊆ J :=
    ⟨polyMA_pderiv' hA u, hsub (notMem_vars_pderiv_of_deg_le_one (hA u))
      (fun h ↦ v7A (vars_pderiv_subset u _ h))⟩
  have mBe : PolyMA (rrBe P u) ∧ (rrBe P u).vars ⊆ J :=
    ⟨polyMA_pderiv' hB u, hsub (notMem_vars_pderiv_of_deg_le_one (hB u))
      (fun h ↦ v7B (vars_pderiv_subset u _ h))⟩
  have mGa : PolyMA (rrGa P u) ∧ (rrGa P u).vars ⊆ J :=
    ⟨polyMA_evalVarZero' hA u, hsub (notMem_vars_evalVarZero u _)
      (fun h ↦ v7A (vars_evalVarZero_subset u _ h))⟩
  have mDe : PolyMA (rrDe P u) ∧ (rrDe P u).vars ⊆ J :=
    ⟨polyMA_evalVarZero' hB u, hsub (notMem_vars_evalVarZero u _)
      (fun h ↦ v7B (vars_evalVarZero_subset u _ h))⟩
  refine rrPhi_ne_zero hch hV _ ?_ ?_
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨mAl.1, mDe.1, mAl.2, mDe.2⟩
    · refine ⟨fun v ↦ ?_, mGa.1, ?_, mGa.2⟩
      · rw [degreeOf_neg]; exact mBe.1 v
      · rw [vars_neg]; exact mBe.2
  · rw [rrF_del hMA u, neg_ne_zero]; exact splitDet_ne_zero_of_irrFull hirr hMA hvars hu

/-! ## §6. Chain members -/

theorem notMem_vars_rename_of {f : Fin 8 → Fin 11} (hf : Injective f) {p : MvPolynomial (Fin 8) K}
    {s : Fin 8} (hs : s ∉ p.vars) : f s ∉ (rename f p).vars := by
  intro h
  obtain ⟨v, hv, hfv⟩ := Finset.mem_image.mp (vars_rename f p h)
  exact hs (hf hfv ▸ hv)

theorem vars_rename_sub {f : Fin 8 → Fin 11} {p : MvPolynomial (Fin 8) K} {W : Finset (Fin 8)}
    {V : Finset (Fin 11)} (hp : p.vars ⊆ W) (hV : ∀ i ∈ W, f i ∈ V) : (rename f p).vars ⊆ V := by
  intro u hu
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename f p hu)
  exact hV v (hp hv)

/-- A coordinate is a chain member. -/
theorem rMob_X (c : Fin 11) : RMob c (X c : MvPolynomial (Fin 11) K) 1 :=
  ⟨1, 0, 0, 1, rFree_one c, rFree_zero c, rFree_zero c, rFree_one c, by simp, by ring, by ring⟩

/-- A renamed pair `(-N, D)` is a Möbius function of the image of a slot `v` on which the root
`-N / D` depends (`w2Wr v N D ≠ 0`). -/
theorem rMob_root {g : Fin 8 → Fin 11} (hg : Injective g) {N D : MvPolynomial (Fin 8) K} {v : Fin 8}
    (hN : N.degreeOf v ≤ 1) (hD : D.degreeOf v ≤ 1) (hW : w2Wr v N D ≠ 0) :
    RMob (g v) (-rename g N) (rename g D) := by
  have eN := eq_pderiv_mul_X_add_of_deg_le_one hN
  have eD := eq_pderiv_mul_X_add_of_deg_le_one hD
  have f1 := notMem_vars_pderiv_of_deg_le_one hN
  have f2 := notMem_vars_evalVarZero v N
  have f3 := notMem_vars_pderiv_of_deg_le_one hD
  have f4 := notMem_vars_evalVarZero v D
  refine ⟨-rename g (pderiv v N), -rename g (evalVarZero v N), rename g (pderiv v D),
    rename g (evalVarZero v D), (rFree_of_notMem (notMem_vars_rename_of hg f1)).neg,
    (rFree_of_notMem (notMem_vars_rename_of hg f2)).neg, rFree_of_notMem (notMem_vars_rename_of hg f3),
    rFree_of_notMem (notMem_vars_rename_of hg f4), ?_, ?_, ?_⟩
  · have hW' : w2Wr v N D = evalVarZero v N * pderiv v D - evalVarZero v D * pderiv v N := by
      unfold w2Wr; linear_combination pderiv v D * eN - pderiv v N * eD
    have e : -rename g (pderiv v N) * rename g (evalVarZero v D) -
        -rename g (evalVarZero v N) * rename g (pderiv v D) = rename g (w2Wr v N D) := by
      rw [hW', map_sub, map_mul, map_mul]; ring
    rw [e]
    exact fun h ↦ hW ((rename_injective g hg) (by rw [h, map_zero]))
  · conv_lhs => rw [eN]
    rw [map_add, map_mul, rename_X]; ring
  · conv_lhs => rw [eD]
    rw [map_add, map_mul, rename_X]

/-- `w2Wr s (P|_{X₇=0}) (∂₇ P) = -splitDet P s`. -/
theorem w2Wr_face (P : MvPolynomial (Fin 8) K) (s : Fin 8) :
    w2Wr s (evalVarZero 7 P) (pderiv 7 P) = -splitDet P s := by
  unfold w2Wr splitDet; ring

/-- A generic lower solve `(-P|_{X₇=0}, ∂₇ P)` renamed injectively is a Möbius function of each of its
seven coordinates. -/
theorem rMob_face {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) {f : Fin 8 → Fin 11} (hf : Injective f) {s : Fin 8} (hs : s ≠ 7) :
    RMob (f s) (-rename f (evalVarZero 7 P)) (rename f (pderiv 7 P)) :=
  rMob_root hf (polyMA_evalVarZero' hMA 7 s) (polyMA_pderiv' hMA 7 s)
    (by rw [w2Wr_face, neg_ne_zero]; exact splitDet_ne_zero_of_irrFull hirr hMA hvars hs)

end

end IntegrableSystems.CubeType.O2DirectPhase3
