module

public import IntegrableSystems.Classification.O2DirectPhase3.W2RootRigidCross

/-!
# Phase 3 (`W2RootRigidSlice`): generic steps of the slice lemmas

Lane P6 (`docs/conjectures/o2-direct-phase3.md` §5.4).

* `RCross.replace`: replace each lower pair by a parallel pair (`λ_ℓ ρ_ℓ = μ_ℓ ρ'_ℓ`, `μ_ℓ ≠ 0`).
* `par_scalars`, `par_trans`, `w2Wr_transfer`: parallel pairs and their Wronskians.
* `rr_moving_coeffs`: a root free of a moving coordinate kills both coefficient forms of that slot.
* `homog_seven_par`: a root may be replaced by a parallel nonzero pair.
* `rrPhi_hyper`: on a pair vector with equal pairs in slots `4, 5` (resp. `5, 6`), the vanishing of
  `homog G` is the vanishing of a product form whose polynomial is `G|_{X₅ = X₄}` (resp. `G|_{X₆=X₅}`).
* `w2_hyper_contra`: `P|_{X_u = X_w} = 0` is impossible for even `u ≠ w`.
* `polyMA_w2N3`, `polyMA_w2N2`: degree bounds of the diagonal pairs.

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. Replacing lower pairs -/

theorem RCross.scale_up {P : MvPolynomial (Fin 8) K} {ξ : Fin 11 → MvPolynomial (Fin 11) K}
    {ρn ρd : Fin 4 → MvPolynomial (Fin 11) K} (h : RCross P ξ ρn ρd)
    (κ : Fin 4 → MvPolynomial (Fin 11) K) :
    RCross P ξ (fun ℓ ↦ κ ℓ * ρn ℓ) (fun ℓ ↦ κ ℓ * ρd ℓ) := by
  intro i j
  have hB : ∀ k, rrWB P ξ (fun ℓ ↦ κ ℓ * ρn ℓ) (fun ℓ ↦ κ ℓ * ρd ℓ) k =
      (∏ m, rrScal κ k m) * rrWB P ξ ρn ρd k := fun k ↦ by
    rw [rrWB, rrWB, rrUN_scale, rrUD_scale, homog_mul]
  have hA : ∀ k, rrWA P ξ (fun ℓ ↦ κ ℓ * ρn ℓ) (fun ℓ ↦ κ ℓ * ρd ℓ) k =
      (∏ m, rrScal κ k m) * rrWA P ξ ρn ρd k := fun k ↦ by
    rw [rrWA, rrWA, rrUN_scale, rrUD_scale, homog_mul]
  rw [hB, hB, hA, hA]
  linear_combination ((∏ m, rrScal κ i m) * ∏ m, rrScal κ j m) * h i j

/-- **Parallel replacement** of lower pairs. -/
theorem RCross.replace {P : MvPolynomial (Fin 8) K} {ξ : Fin 11 → MvPolynomial (Fin 11) K}
    {ρn ρd ρn' ρd' : Fin 4 → MvPolynomial (Fin 11) K} (h : RCross P ξ ρn ρd)
    (l m : Fin 4 → MvPolynomial (Fin 11) K) (hm : ∀ ℓ, m ℓ ≠ 0)
    (hn : ∀ ℓ, l ℓ * ρn ℓ = m ℓ * ρn' ℓ) (hd : ∀ ℓ, l ℓ * ρd ℓ = m ℓ * ρd' ℓ) :
    RCross P ξ ρn' ρd' :=
  (h.scale_up l).scale hm hn hd

/-! ## §2. Parallel pairs -/

/-- Two nonzero parallel pairs are proportional with nonzero factors. -/
theorem par_scalars {R : Type*} [CommRing R] [IsDomain R] {N D n d : R} (hN : ¬(N = 0 ∧ D = 0))
    (hn : ¬(n = 0 ∧ d = 0)) (h : N * d = n * D) :
    ∃ l m : R, l ≠ 0 ∧ m ≠ 0 ∧ l * N = m * n ∧ l * D = m * d := by
  by_cases hd : d = 0
  · have hn0 : n ≠ 0 := fun e ↦ hn ⟨e, hd⟩
    have hD : D = 0 := by
      rw [hd, mul_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hn0
    have hN0 : N ≠ 0 := fun e ↦ hN ⟨e, hD⟩
    exact ⟨n, N, hn0, hN0, by ring, by rw [hD, hd]; ring⟩
  · have hD : D ≠ 0 := by
      intro hD
      rw [hD, mul_zero] at h
      exact hN ⟨(mul_eq_zero.mp h).resolve_right hd, hD⟩
    exact ⟨d, D, hd, hD, by linear_combination h, by ring⟩

theorem par_trans {R : Type*} [CommRing R] [IsDomain R] {N D n d n' d' : R}
    (hn : ¬(n = 0 ∧ d = 0)) (h1 : N * d = n * D) (h2 : n * d' = n' * d) : N * d' = n' * D := by
  by_cases hd : d = 0
  · have hn0 : n ≠ 0 := fun e ↦ hn ⟨e, hd⟩
    have hD : D = 0 := by
      rw [hd, mul_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hn0
    have hd' : d' = 0 := by
      rw [hd, mul_zero] at h2
      exact (mul_eq_zero.mp h2).resolve_left hn0
    rw [hD, hd', mul_zero, mul_zero]
  · have e : d * (N * d' - n' * D) = 0 := by linear_combination d' * h1 + D * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hd)

/-- If `(N, D)` is parallel to a nonzero pair `(n, d)` whose root is free of `X_v`, so is the root of
`(N, D)`. -/
theorem w2Wr_transfer {v : Fin 8} {N D n d : MvPolynomial (Fin 8) K} (hnd : ¬(n = 0 ∧ d = 0))
    (hpar : N * d = n * D) (hn : n.degreeOf v ≤ 1) (hd : d.degreeOf v ≤ 1) (hW : w2Wr v n d = 0) :
    w2Wr v N D = 0 := by
  obtain ⟨n', d', hne', hpar', hnv, hdv, -, -⟩ :=
    exists_parallel_spec {v} n d (fun w hw ↦ by
      rw [Finset.mem_singleton] at hw; subst hw; exact ⟨hn, hd, hW⟩) hnd
  have h3 := par_trans hnd hpar hpar'
  refine w2Wr_eq_zero_of_parallel (n := n') (d := d') ?_ ?_ hne' (by linear_combination h3)
  · intro h; exact (Finset.mem_sdiff.mp (hnv h)).2 (Finset.mem_singleton_self v)
  · intro h; exact (Finset.mem_sdiff.mp (hdv h)).2 (Finset.mem_singleton_self v)

/-! ## §3. Moving coordinates and roots -/

/-- With slot `u` a coordinate `X_c` and everything else (and the root `T`) free of `c`, both
coefficient forms `T_n α + T_d β` and `T_n γ + T_d δ` vanish. -/
theorem rr_moving_coeffs {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {u : Fin 8} (hu : u ≠ 7)
    {n d : Fin 8 → MvPolynomial (Fin 11) K} {c : Fin 11} {Tn Td : MvPolynomial (Fin 11) K}
    (hnu : n u = X c) (hdu : d u = 1)
    (hn : ∀ j, j ≠ u → j ≠ 7 → RFree c (n j)) (hd : ∀ j, j ≠ u → j ≠ 7 → RFree c (d j))
    (hTn : RFree c Tn) (hTd : RFree c Td)
    (h : homog (evalP P) (update n 7 Tn) (update d 7 Td) = 0) :
    Tn * homog (evalP (rrAl P u)) (rrN0 u n) (rrD0 u d) +
        Td * homog (evalP (rrBe P u)) (rrN0 u n) (rrD0 u d) = 0 ∧
      Tn * homog (evalP (rrGa P u)) (rrN0 u n) (rrD0 u d) +
        Td * homog (evalP (rrDe P u)) (rrN0 u n) (rrD0 u d) = 0 := by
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
  exact rr_lin_zero ((hTn.mul fal).add (hTd.mul fbe)) ((hTn.mul fga).add (hTd.mul fde))
    (by linear_combination h)

/-- A root at slot `7` may be replaced by a parallel nonzero pair. -/
theorem homog_seven_par {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {n d : Fin 8 → MvPolynomial (Fin 11) K} {Tn Td Tn' Td' : MvPolynomial (Fin 11) K}
    (hT : ¬(Tn = 0 ∧ Td = 0)) (hpar : Tn * Td' = Tn' * Td)
    (h : homog (evalP P) (update n 7 Tn) (update d 7 Td) = 0) :
    homog (evalP P) (update n 7 Tn') (update d 7 Td') = 0 := by
  rw [homog_seven hMA] at h ⊢
  set A := homog (evalP P) (update n 7 1) (update d 7 0)
  set B := homog (evalP P) (update n 7 0) (update d 7 1)
  have k1 : Tn * (Tn' * A + Td' * B) = 0 := by linear_combination Tn' * h + B * hpar
  have k2 : Td * (Tn' * A + Td' * B) = 0 := by linear_combination Td' * h - A * hpar
  by_cases h0 : Tn = 0
  · exact (mul_eq_zero.mp k2).resolve_left fun e ↦ hT ⟨h0, e⟩
  · exact (mul_eq_zero.mp k1).resolve_left h0

/-! ## §4. Hyperplanes -/

/-- The polynomial of the hyperplane form: `G|_{X_b = X_a}` written as `∂_b G · X_a + G|_{X_b=0}`. -/
def rrHypL (a b : Fin 8) (G : MvPolynomial (Fin 8) K) :
    List (MvPolynomial (Fin 8) K × MvPolynomial (Fin 8) K) :=
  [(pderiv b G, X a), (evalVarZero b G, 1)]

theorem rrF_hypL (a b : Fin 8) (G : MvPolynomial (Fin 8) K) (hG : G.degreeOf b ≤ 1) :
    rrF (rrHypL a b G) = w2Sub b (X a) G := by
  rw [w2Sub_eq (X a) hG]
  simp [rrF, rrHypL, mul_comm]

/-- On a pair vector with equal pairs in slots `a ≠ b`, `homog G = 0` forces the hyperplane form
(with slot `b` reset to `(0, 1)`) to vanish. -/
theorem rrPhi_hyper {G : MvPolynomial (Fin 8) K} {a b : Fin 8} (hab : a ≠ b) (hG : G.degreeOf b ≤ 1)
    {n d : Fin 8 → MvPolynomial (Fin 11) K} (hn : n b = n a) (hd : d b = d a)
    (h : homog (evalP G) n d = 0) :
    rrPhi (rrHypL a b G) (update n b 0) (update d b 1) = 0 := by
  have hX : (X a : MvPolynomial (Fin 8) K).degreeOf a ≤ 1 := by
    rw [degreeOf_X]; simp
  have h1 : (1 : MvPolynomial (Fin 8) K).degreeOf a ≤ 1 := by simp
  have ea : update n b 0 = update (update n b 0) a (n a) :=
    (update_eq_self_iff.mpr (by rw [update_of_ne hab])).symm
  have ed : update d b 1 = update (update d b 1) a (d a) :=
    (update_eq_self_iff.mpr (by rw [update_of_ne hab])).symm
  have hXs : homog (evalP (X a : MvPolynomial (Fin 8) K)) (update n b 0) (update d b 1) =
      n a * homog (evalP (1 : MvPolynomial (Fin 8) K)) (update (update n b 0) a 0)
        (update (update d b 1) a 1) := by
    rw [ea, ed, homog_slot hX, update_idem, update_idem, pderiv_X_self]
    have : evalVarZero a (X a : MvPolynomial (Fin 8) K) = 0 := by simp [evalVarZero]
    rw [this, homog_evalP_zero]; ring
  have h1s : homog (evalP (1 : MvPolynomial (Fin 8) K)) (update n b 0) (update d b 1) =
      d a * homog (evalP (1 : MvPolynomial (Fin 8) K)) (update (update n b 0) a 0)
        (update (update d b 1) a 1) := by
    rw [ea, ed, homog_slot h1, update_idem, update_idem]
    have : evalVarZero a (1 : MvPolynomial (Fin 8) K) = 1 := by simp [evalVarZero]
    have hp1 : pderiv a (1 : MvPolynomial (Fin 8) K) = 0 := (pderiv a).map_one_eq_zero
    rw [this, hp1, homog_evalP_zero]; ring
  have hG' : homog (evalP G) n d = n a * homog (evalP (pderiv b G)) (update n b 0) (update d b 1) +
      d a * homog (evalP (evalVarZero b G)) (update n b 0) (update d b 1) := by
    conv_lhs => rw [show n = update n b (n a) by rw [← hn, update_eq_self],
      show d = update d b (d a) by rw [← hd, update_eq_self]]
    exact homog_slot hG _ _ _ _
  simp only [rrPhi, rrHypL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [hXs, h1s]
  linear_combination homog (evalP (1 : MvPolynomial (Fin 8) K)) (update (update n b 0) a 0)
    (update (update d b 1) a 1) * (hG'.symm.trans h)

/-- `P|_{X_u = X_w} = 0` is impossible for even `u ≠ w` (irreducible, full support). -/
theorem w2_hyper_contra {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) (hMA : PolyMA P) {u w : Fin 8} (huw : u ≠ w)
    (hu : u ∈ evenSlots) (hw : w ∈ evenSlots) (h : w2Sub u (X w) P = 0) : False :=
  not_dvd_X_sub_X_even hirr hvars huw hu hw ⟨_, eq_sub_mul_pderiv_of_w2Sub (hMA u) h⟩

/-- The four slot-`(u, 7)` coefficients of `P` reassemble `P`. -/
theorem w2Sub_of_coeffs {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {u : Fin 8} (hu : u ≠ 7)
    {b w : Fin 8} (hb7 : b ≠ 7) (hbu : b ≠ u) (hwu : w ≠ u) (hw7 : w ≠ 7)
    (h1 : w2Sub b (X w) (rrAl P u) = 0) (h2 : w2Sub b (X w) (rrBe P u) = 0)
    (h3 : w2Sub b (X w) (rrGa P u) = 0) (h4 : w2Sub b (X w) (rrDe P u) = 0) :
    w2Sub b (X w) P = 0 := by
  have hA : (pderiv 7 P).degreeOf u ≤ 1 := (degreeOf_pderiv_le_self 7 u P).trans (hMA u)
  have hB : (evalVarZero 7 P).degreeOf u ≤ 1 := by
    rw [evalVarZero_eq_evalSetZero]; exact (degreeOf_evalSetZero_le _ _ _).trans (hMA u)
  have e7 := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
  have eA := eq_pderiv_mul_X_add_of_deg_le_one hA
  have eB := eq_pderiv_mul_X_add_of_deg_le_one hB
  have hP : P = (rrAl P u * X u + rrGa P u) * X 7 + (rrBe P u * X u + rrDe P u) := by
    simp only [rrAl, rrGa, rrBe, rrDe]
    rw [← eA, ← eB]; exact e7
  rw [hP]
  simp only [map_add, map_mul, h1, h2, h3, h4, w2Sub_X_of_ne hbu.symm,
    w2Sub_X_of_ne (show (7 : Fin 8) ≠ b from hb7.symm)]
  ring

/-! ## §5. Degree bounds -/

theorem pmv_w2N3 {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) :
    PMV {0, 1, 4, 5, 6} (w2A1 P + w2A2 P) ∧ PMV {0, 1, 4, 5, 6} (w2B1 P + w2B2 P) :=
  ⟨(pmv_even_lin (pmv_w2OddCoeff hMA 0) (pmv_w2OddCoeff hMA 1)).add
      (pmv_even_lin (pmv_w2OddCoeff hMA 4) (pmv_w2OddCoeff hMA 5)),
    (pmv_even_lin (pmv_w2OddCoeff hMA 2) (pmv_w2OddCoeff hMA 3)).add
      (pmv_even_lin (pmv_w2OddCoeff hMA 6) (pmv_w2OddCoeff hMA 7))⟩

theorem pmv_w2N2 {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) :
    PMV {0, 1, 4, 5, 6} (w2A2 P) ∧ PMV {0, 1, 4, 5, 6} (w2B2 P) :=
  ⟨pmv_even_lin (pmv_w2OddCoeff hMA 4) (pmv_w2OddCoeff hMA 5),
    pmv_even_lin (pmv_w2OddCoeff hMA 6) (pmv_w2OddCoeff hMA 7)⟩

/-! ## §6. Small facts -/

theorem X_sub_X_ne_zero' {i j : Fin 11} (h : i ≠ j) : (X i - X j : MvPolynomial (Fin 11) K) ≠ 0 :=
  sub_ne_zero.mpr fun e ↦ h (X_injective e)

theorem pair_rename_ne {f : Fin 8 → Fin 11} (hf : Injective f) {n d : MvPolynomial (Fin 8) K}
    (h : ¬(n = 0 ∧ d = 0)) : ¬(-rename f n = 0 ∧ rename f d = 0) := by
  rintro ⟨h1, h2⟩
  refine h ⟨rename_injective f hf ?_, rename_injective f hf ?_⟩
  · rw [map_zero]; exact neg_eq_zero.mp h1
  · rw [map_zero]; exact h2

theorem rFree_of_table {c : Fin 11} {u : Fin 8} {n : Fin 8 → MvPolynomial (Fin 11) K}
    {V : Fin 8 → Finset (Fin 11)} (ht : ∀ j, (n j).vars ⊆ V j)
    (hc : ∀ j, j ≠ u → j ≠ 7 → c ∉ V j) : ∀ j, j ≠ u → j ≠ 7 → RFree c (n j) :=
  fun j h1 h2 ↦ rFree_of_vars (ht j) (hc j h1 h2)

theorem rFree_homog_table {c : Fin 11} {n d : Fin 8 → MvPolynomial (Fin 11) K}
    {V : Fin 8 → Finset (Fin 11)} (htn : ∀ j, (n j).vars ⊆ V j) (htd : ∀ j, (d j).vars ⊆ V j)
    (hc : ∀ j, c ∉ V j) (Q : (Fin 8 → K) → K) : RFree c (homog Q n d) :=
  rFree_homog Q (fun j ↦ rFree_of_vars (htn j) (hc j)) (fun j ↦ rFree_of_vars (htd j) (hc j))

theorem vars_X_sub (c : Fin 11) : (X c : MvPolynomial (Fin 11) K).vars ⊆ {c} := by
  rw [vars_X]

theorem vars_neg_rename_sub {f : Fin 8 → Fin 11} {p : MvPolynomial (Fin 8) K} {W : Finset (Fin 8)}
    {V : Finset (Fin 11)} (hp : p.vars ⊆ W) (hV : W.image f ⊆ V) : (-rename f p).vars ⊆ V := by
  rw [vars_neg]
  exact vars_rename_sub hp fun i hi ↦ hV (Finset.mem_image_of_mem f hi)

theorem vars_rename_sub' {f : Fin 8 → Fin 11} {p : MvPolynomial (Fin 8) K} {W : Finset (Fin 8)}
    {V : Finset (Fin 11)} (hp : p.vars ⊆ W) (hV : W.image f ⊆ V) : (rename f p).vars ⊆ V :=
  vars_rename_sub hp fun i hi ↦ hV (Finset.mem_image_of_mem f hi)

theorem vars_face_B (P : MvPolynomial (Fin 8) K) :
    (evalVarZero 7 P).vars ⊆ ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 8)) := fun v hv ↦ by
  have : v ≠ 7 := fun e ↦ notMem_vars_evalVarZero 7 P (e ▸ hv)
  fin_cases v <;> simp_all

theorem vars_face_A {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) :
    (pderiv 7 P).vars ⊆ ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 8)) := fun v hv ↦ by
  have : v ≠ 7 := fun e ↦ notMem_vars_pderiv_of_deg_le_one (hMA 7) (e ▸ hv)
  fin_cases v <;> simp_all

end

end IntegrableSystems.CubeType.O2DirectPhase3
