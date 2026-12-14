/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.DiagGraphKernel
public import IntegrableSystems.Classification.O2DirectPhase3.DiagRootSpace
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotProjectiveFibres

/-!
# Constant projective roots on diagonal surfaces

The output fibre at a constant projective point is a linear function of the
polynomial. Graph divisibility and the two-edge degree obstruction control
its kernel. These statements include the root at infinity and unreduced
polynomial representatives of a root.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.DiagConstantRoot

open Function Finset MvPolynomial O2Direct ParityPencil
open OneSlotProjectiveFibres DiagGraphKernel DiagRootLinear

noncomputable section

variable {K : Type*} [Field K]

/-- The output fibre at a fixed projective point is a linear map. -/
def fibreMap (n d : K) : MvPolynomial (Fin 8) K →ₗ[K] MvPolynomial (Fin 8) K where
  toFun P := fibre P 7 (n, d)
  map_add' P Q := by simp [fibre, evalVarZero, mul_add]; ring
  map_smul' c P := by simp [fibre, evalVarZero, smul_eq_C_mul]; ring

/-- Forming an output fibre preserves multi-affinity. -/
theorem fibre_polyMA {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (n d : K) :
    PolyMA (fibre P 7 (n, d)) := by
  intro j
  exact (degreeOf_add_le j _ _).trans (max_le
    ((degreeOf_C_mul_le _ _ _).trans (bdPolyMA_pderiv hP 7 j))
    ((degreeOf_C_mul_le _ _ _).trans (bdPolyMA_evalVarZero hP 7 j)))

/-- The output coordinate disappears from every output fibre. -/
theorem vars_fibre_subset {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (n d : K) :
    (fibre P 7 (n, d)).vars ⊆ P.vars \ {7} := by
  classical
  have hA : (pderiv 7 P).vars ⊆ P.vars \ {7} := by
    intro j hj
    exact mem_sdiff.mpr ⟨vars_pderiv_subset 7 P hj,
      by simpa only [mem_singleton] using
        (fun h : j = 7 ↦ notMem_vars_pderiv_of_deg_le_one (hP 7) (h ▸ hj))⟩
  have hB : (evalVarZero 7 P).vars ⊆ P.vars \ {7} := by
    intro j hj
    exact mem_sdiff.mpr ⟨vars_evalVarZero_subset 7 P hj,
      by simpa only [mem_singleton] using
        (fun h : j = 7 ↦ notMem_vars_evalVarZero 7 P (h ▸ hj))⟩
  exact (vars_add_subset _ _).trans (union_subset
    ((vars_mul _ _).trans (by simpa using hA))
    ((vars_mul _ _).trans (by simpa using hB)))

/-- A root represented by a polynomial pair proportional to a constant point
forces the corresponding constant fibre to vanish on the graph. -/
theorem graph_dvd_fibre [Infinite K] {g : K × K × K × K} (hg : gdet g ≠ 0)
    {u v : Fin 8} (huv : u ≠ v) {P : MvPolynomial (Fin 8) K}
    {n d : Polynomial K} (hpair : ¬(n = 0 ∧ d = 0)) {n₀ d₀ : K}
    (hprop : Polynomial.C d₀ * n - Polynomial.C n₀ * d = 0)
    (hr : VanishOnDiagRoot P g u v n d) : mobGraph g u v ∣ fibre P 7 (n₀, d₀) := by
  have hp (a : K) : d₀ * n.eval a - n₀ * d.eval a = 0 := by
    simpa using congrArg (Polynomial.eval a) hprop
  by_cases hn : n = 0
  · have hd : d ≠ 0 := fun hd ↦ hpair ⟨hn, hd⟩
    apply dvd_of_weighted_vanish hg huv hd
    intro x hx
    have hroot := hr x (x u) rfl hx
    have hprop := hp (x u)
    simp only [fibre, map_add, map_mul, eval_C]
    linear_combination d₀ * hroot - MvPolynomial.eval x (pderiv 7 P) * hprop
  · apply dvd_of_weighted_vanish hg huv hn
    intro x hx
    have hroot := hr x (x u) rfl hx
    have hprop := hp (x u)
    simp only [fibre, map_add, map_mul, eval_C]
    linear_combination n₀ * hroot + MvPolynomial.eval x (evalVarZero 7 P) * hprop

/-- If a constant fibre vanishes identically, a different diagonal root forces
both output coefficients to vanish on its graph. -/
theorem graph_dvd_coefficients_of_fibre_zero [Infinite K]
    {g : K × K × K × K} (hg : gdet g ≠ 0) {u v : Fin 8} (huv : u ≠ v)
    {P : MvPolynomial (Fin 8) K} {n d : Polynomial K} {n₀ d₀ : K}
    (hdiff : Polynomial.C d₀ * n - Polynomial.C n₀ * d ≠ 0)
    (hr : VanishOnDiagRoot P g u v n d) (hf : fibre P 7 (n₀, d₀) = 0) :
    mobGraph g u v ∣ pderiv 7 P ∧ mobGraph g u v ∣ evalVarZero 7 P := by
  constructor
  · apply dvd_of_weighted_vanish hg huv hdiff
    intro x hx
    have hroot := hr x (x u) rfl hx
    have hf := congrArg (MvPolynomial.eval x) hf
    simp only [fibre, map_add, map_mul, eval_C, map_zero] at hf
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    linear_combination d₀ * hroot - d.eval (x u) * hf
  · apply dvd_of_weighted_vanish hg huv hdiff
    intro x hx
    have hroot := hr x (x u) rfl hx
    have hf := congrArg (MvPolynomial.eval x) hf
    simp only [fibre, map_add, map_mul, eval_C, map_zero] at hf
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    linear_combination n.eval (x u) * hf - n₀ * hroot

/-- A nonzero constant projective point gives a nonzero fibre of an irreducible,
full-support rule. This includes the point at infinity. -/
theorem fibre_ne_zero {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hP : PolyMA P) (hvars : P.vars = univ) {n d : K} (hnd : ¬(n = 0 ∧ d = 0)) :
    fibre P 7 (n, d) ≠ 0 := by
  have h7 : (7 : Fin 8) ∈ P.vars := hvars ▸ mem_univ 7
  have h0 : (0 : Fin 8) ∈ P.vars := hvars ▸ mem_univ 0
  intro hf
  by_cases hd : d = 0
  · have hn : n ≠ 0 := fun hn ↦ hnd ⟨hn, hd⟩
    have hA : pderiv 7 P ≠ 0 := slope_ne_zero (hP 7) h7
    simp only [fibre, hd, C_0, zero_mul, add_zero] at hf
    exact (mul_ne_zero (by simpa using hn) hA) hf
  · apply eval_update_ne_zero hirr (by decide : (7 : Fin 8) ≠ 0) h0 (hP 7) h7 (n / d)
    have hcd : (C d : MvPolynomial (Fin 8) K) * C (n / d) = C n := by
      rw [← map_mul]
      congr 1
      field_simp
    have hz : C d * (C (n / d) * pderiv 7 P + evalVarZero 7 P) = 0 := by
      calc
        _ = fibre P 7 (n, d) := by unfold fibre; rw [mul_add, ← mul_assoc, hcd]
        _ = 0 := hf
    have hz' := (mul_eq_zero.mp hz).resolve_left (by simpa using hd)
    rw [OneSlotProjectiveFibres.eval_update_affine (hP 7) (n / d)]
    exact hz'

/-- Two other diagonal roots different from a constant point make the fibre
map injective on their joint root space. -/
theorem eq_zero_of_fibre_zero [Infinite K]
    {g13 g23 : K × K × K × K} (h13 : gdet g13 ≠ 0) (h23 : gdet g23 ≠ 0)
    {n₅ d₅ n₆ d₆ : Polynomial K} {n₀ d₀ : K}
    (h5 : Polynomial.C d₀ * n₅ - Polynomial.C n₀ * d₅ ≠ 0)
    (h6 : Polynomial.C d₀ * n₆ - Polynomial.C n₀ * d₆ ≠ 0)
    {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q)
    (hr5 : VanishOnDiagRoot Q g13 1 3 n₅ d₅)
    (hr6 : VanishOnDiagRoot Q g23 2 3 n₆ d₆)
    (hf : fibre Q 7 (n₀, d₀) = 0) : Q = 0 := by
  obtain ⟨hA5, hB5⟩ := graph_dvd_coefficients_of_fibre_zero h13 (by decide) h5 hr5 hf
  obtain ⟨hA6, hB6⟩ := graph_dvd_coefficients_of_fibre_zero h23 (by decide) h6 hr6 hf
  have hA := eq_zero_of_two_graphs_target h13 h23 (by decide : (1 : Fin 8) ≠ 2)
    (by decide) (by decide) (bdPolyMA_pderiv hQ 7) hA5 hA6
  have hB := eq_zero_of_two_graphs_target h13 h23 (by decide : (1 : Fin 8) ≠ 2)
    (by decide) (by decide) (bdPolyMA_evalVarZero hQ 7) hB5 hB6
  rw [eq_pderiv_mul_X_add_of_deg_le_one (hQ 7), hA, hB, zero_mul, add_zero]

/-- The two-dimensional space containing graph multiples with an affine cofactor. -/
def affineGraphMap (g : K × K × K × K) (u v w : Fin 8) :
    K × K →ₗ[K] MvPolynomial (Fin 8) K where
  toFun z := mobGraph g u v * (C z.1 + C z.2 * X w)
  map_add' z z' := by simp; ring
  map_smul' c z := by simp [smul_eq_C_mul]; ring

/-- A graph-divisible constant fibre with trivial kernel bounds the dimension
of any four-slot multi-affine subspace by two. -/
theorem finrank_le_two_of_fibre_graph (U : Submodule K (MvPolynomial (Fin 8) K))
    {g : K × K × K × K} (hg : gdet g ≠ 0) {u v w : Fin 8} (huv : u ≠ v)
    {n d : K} (hMA : ∀ Q ∈ U, PolyMA Q) (hvars : ∀ Q ∈ U, Q.vars ⊆ {u, v, w, 7})
    (hgraph : ∀ Q ∈ U, mobGraph g u v ∣ fibre Q 7 (n, d))
    (hker : ∀ Q ∈ U, fibre Q 7 (n, d) = 0 → Q = 0) : Module.finrank K U ≤ 2 := by
  classical
  let M := affineGraphMap (K := K) g u v w
  let F : U →ₗ[K] MvPolynomial (Fin 8) K := (fibreMap n d).comp U.subtype
  have hmem (Q : U) : F Q ∈ LinearMap.range M := by
    have hv : (fibre Q.val 7 (n, d)).vars ⊆ {u, v, w} := by
      intro j hj
      have hs := mem_sdiff.mp (vars_fibre_subset (hMA Q.val Q.property) n d hj)
      have hQ := hvars Q.val Q.property hs.1
      have h7 := hs.2
      simp only [mem_insert, mem_singleton] at hQ h7 ⊢
      tauto
    obtain ⟨a, b, he⟩ := affine_cofactor hg huv (fibre_polyMA (hMA Q.val Q.property) n d)
      hv (hgraph Q.val Q.property)
    exact ⟨(a, b), he.symm⟩
  let f : U →ₗ[K] LinearMap.range M := F.codRestrict _ hmem
  have hf : Function.Injective f := by
    intro Q R hQR
    apply sub_eq_zero.mp
    apply Subtype.ext
    apply hker (Q - R).val (Q - R).property
    have he : F Q = F R := congrArg Subtype.val hQR
    change F (Q - R) = 0
    rw [map_sub, he, sub_self]
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans
    ((LinearMap.finrank_range_le M).trans (by simp))

/-- If the first root is constant, an irreducible full-support rule with three
diagonal root surfaces has parity rank at most two. No root-degree bound or
cube-consistency assumption is needed in this case. -/
theorem parityRankLE2_of_constant_first [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hP : PolyMA P)
    (hvars : P.vars = univ) {g12 g13 g23 : K × K × K × K}
    (h12 : gdet g12 ≠ 0) (h13 : gdet g13 ≠ 0) (h23 : gdet g23 ≠ 0)
    {n₄ d₄ n₅ d₅ n₆ d₆ : Polynomial K}
    (hn4 : ¬(n₄ = 0 ∧ d₄ = 0)) (hn5 : ¬(n₅ = 0 ∧ d₅ = 0))
    (hn6 : ¬(n₆ = 0 ∧ d₆ = 0)) {n₀ d₀ : K} (hnd : ¬(n₀ = 0 ∧ d₀ = 0))
    (hc : Polynomial.C d₀ * n₄ - Polynomial.C n₀ * d₄ = 0)
    (hr4 : VanishOnDiagRoot P g12 1 2 n₄ d₄)
    (hr5 : VanishOnDiagRoot P g13 1 3 n₅ d₅)
    (hr6 : VanishOnDiagRoot P g23 2 3 n₆ d₆) : ParityRankLE2 P := by
  have hf0 := fibre_ne_zero hirr hP hvars hnd
  have hfMA := fibre_polyMA hP n₀ d₀
  have hgf := graph_dvd_fibre h12 (by decide) hn4 hc hr4
  have hdiff5 : Polynomial.C d₀ * n₅ - Polynomial.C n₀ * d₅ ≠ 0 := by
    intro hz
    exact hf0 (eq_zero_of_two_graphs h12 h13 (by decide : (1 : Fin 8) ≠ 2)
      (by decide) (by decide) hfMA hgf (graph_dvd_fibre h13 (by decide) hn5 hz hr5))
  have hdiff6 : Polynomial.C d₀ * n₆ - Polynomial.C n₀ * d₆ ≠ 0 := by
    intro hz
    exact hf0 (eq_zero_of_two_graphs_chain h12 h23 (by decide : (1 : Fin 8) ≠ 2)
      (by decide) (by decide) hfMA hgf (graph_dvd_fibre h23 (by decide) hn6 hz hr6))
  apply parityRankLE2_of_rootSpace_finrank hP hr4 hr5 hr6
  apply finrank_le_two_of_fibre_graph _ h12 (by decide : (1 : Fin 8) ≠ 2)
    (w := 3) (n := n₀) (d := d₀)
  · intro Q hQ
    exact hQ.1.1.1.1
  · intro Q hQ
    exact hQ.1.1.1.2
  · intro Q hQ
    exact graph_dvd_fibre h12 (by decide) hn4 hc hQ.1.1.2
  · intro Q hQ hf
    exact eq_zero_of_fibre_zero h13 h23 hdiff5 hdiff6 hQ.1.1.1.1 hQ.1.2 hQ.2 hf

/-- The same conclusion when the constant root is on the second diagonal. -/
theorem parityRankLE2_of_constant_second [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hP : PolyMA P)
    (hvars : P.vars = univ) {g12 g13 g23 : K × K × K × K}
    (h12 : gdet g12 ≠ 0) (h13 : gdet g13 ≠ 0) (h23 : gdet g23 ≠ 0)
    {n₄ d₄ n₅ d₅ n₆ d₆ : Polynomial K}
    (hn4 : ¬(n₄ = 0 ∧ d₄ = 0)) (hn5 : ¬(n₅ = 0 ∧ d₅ = 0))
    (hn6 : ¬(n₆ = 0 ∧ d₆ = 0)) {n₀ d₀ : K} (hnd : ¬(n₀ = 0 ∧ d₀ = 0))
    (hc : Polynomial.C d₀ * n₅ - Polynomial.C n₀ * d₅ = 0)
    (hr4 : VanishOnDiagRoot P g12 1 2 n₄ d₄)
    (hr5 : VanishOnDiagRoot P g13 1 3 n₅ d₅)
    (hr6 : VanishOnDiagRoot P g23 2 3 n₆ d₆) : ParityRankLE2 P := by
  have hf0 := fibre_ne_zero hirr hP hvars hnd
  have hfMA := fibre_polyMA hP n₀ d₀
  have hgf := graph_dvd_fibre h13 (by decide) hn5 hc hr5
  have hdiff4 : Polynomial.C d₀ * n₄ - Polynomial.C n₀ * d₄ ≠ 0 := by
    intro hz
    exact hf0 (eq_zero_of_two_graphs h12 h13 (by decide : (1 : Fin 8) ≠ 2)
      (by decide) (by decide) hfMA (graph_dvd_fibre h12 (by decide) hn4 hz hr4) hgf)
  have hdiff6 : Polynomial.C d₀ * n₆ - Polynomial.C n₀ * d₆ ≠ 0 := by
    intro hz
    exact hf0 (eq_zero_of_two_graphs_target h13 h23 (by decide : (1 : Fin 8) ≠ 2)
      (by decide) (by decide) hfMA hgf (graph_dvd_fibre h23 (by decide) hn6 hz hr6))
  apply parityRankLE2_of_rootSpace_finrank hP hr4 hr5 hr6
  apply finrank_le_two_of_fibre_graph _ h13 (by decide : (1 : Fin 8) ≠ 3)
    (w := 2) (n := n₀) (d := d₀)
  · intro Q hQ
    exact hQ.1.1.1.1
  · intro Q hQ
    exact (show oddSlots = ({1, 3, 2, 7} : Finset (Fin 8)) by decide) ▸ hQ.1.1.1.2
  · intro Q hQ
    exact graph_dvd_fibre h13 (by decide) hn5 hc hQ.1.2
  · intro Q hQ hf
    obtain ⟨hA4, hB4⟩ := graph_dvd_coefficients_of_fibre_zero h12 (by decide) hdiff4 hQ.1.1.2 hf
    obtain ⟨hA6, hB6⟩ := graph_dvd_coefficients_of_fibre_zero h23 (by decide) hdiff6 hQ.2 hf
    have hA := eq_zero_of_two_graphs_chain h12 h23 (by decide : (1 : Fin 8) ≠ 2)
      (by decide) (by decide) (bdPolyMA_pderiv hQ.1.1.1.1 7) hA4 hA6
    have hB := eq_zero_of_two_graphs_chain h12 h23 (by decide : (1 : Fin 8) ≠ 2)
      (by decide) (by decide) (bdPolyMA_evalVarZero hQ.1.1.1.1 7) hB4 hB6
    rw [eq_pderiv_mul_X_add_of_deg_le_one (hQ.1.1.1.1 7), hA, hB, zero_mul, add_zero]

/-- The same conclusion when the constant root is on the third diagonal. -/
theorem parityRankLE2_of_constant_third [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hP : PolyMA P)
    (hvars : P.vars = univ) {g12 g13 g23 : K × K × K × K}
    (h12 : gdet g12 ≠ 0) (h13 : gdet g13 ≠ 0) (h23 : gdet g23 ≠ 0)
    {n₄ d₄ n₅ d₅ n₆ d₆ : Polynomial K}
    (hn4 : ¬(n₄ = 0 ∧ d₄ = 0)) (hn5 : ¬(n₅ = 0 ∧ d₅ = 0))
    (hn6 : ¬(n₆ = 0 ∧ d₆ = 0)) {n₀ d₀ : K} (hnd : ¬(n₀ = 0 ∧ d₀ = 0))
    (hc : Polynomial.C d₀ * n₆ - Polynomial.C n₀ * d₆ = 0)
    (hr4 : VanishOnDiagRoot P g12 1 2 n₄ d₄)
    (hr5 : VanishOnDiagRoot P g13 1 3 n₅ d₅)
    (hr6 : VanishOnDiagRoot P g23 2 3 n₆ d₆) : ParityRankLE2 P := by
  have hf0 := fibre_ne_zero hirr hP hvars hnd
  have hfMA := fibre_polyMA hP n₀ d₀
  have hgf := graph_dvd_fibre h23 (by decide) hn6 hc hr6
  have hdiff4 : Polynomial.C d₀ * n₄ - Polynomial.C n₀ * d₄ ≠ 0 := by
    intro hz
    exact hf0 (eq_zero_of_two_graphs_chain h12 h23 (by decide : (1 : Fin 8) ≠ 2)
      (by decide) (by decide) hfMA (graph_dvd_fibre h12 (by decide) hn4 hz hr4) hgf)
  have hdiff5 : Polynomial.C d₀ * n₅ - Polynomial.C n₀ * d₅ ≠ 0 := by
    intro hz
    exact hf0 (eq_zero_of_two_graphs_target h13 h23 (by decide : (1 : Fin 8) ≠ 2)
      (by decide) (by decide) hfMA (graph_dvd_fibre h13 (by decide) hn5 hz hr5) hgf)
  apply parityRankLE2_of_rootSpace_finrank hP hr4 hr5 hr6
  apply finrank_le_two_of_fibre_graph _ h23 (by decide : (2 : Fin 8) ≠ 3)
    (w := 1) (n := n₀) (d := d₀)
  · intro Q hQ
    exact hQ.1.1.1.1
  · intro Q hQ
    exact (show oddSlots = ({2, 3, 1, 7} : Finset (Fin 8)) by decide) ▸ hQ.1.1.1.2
  · intro Q hQ
    exact graph_dvd_fibre h23 (by decide) hn6 hc hQ.2
  · intro Q hQ hf
    obtain ⟨hA4, hB4⟩ := graph_dvd_coefficients_of_fibre_zero h12 (by decide) hdiff4 hQ.1.1.2 hf
    obtain ⟨hA5, hB5⟩ := graph_dvd_coefficients_of_fibre_zero h13 (by decide) hdiff5 hQ.1.2 hf
    have hA := eq_zero_of_two_graphs h12 h13 (by decide : (1 : Fin 8) ≠ 2)
      (by decide) (by decide) (bdPolyMA_pderiv hQ.1.1.1.1 7) hA4 hA5
    have hB := eq_zero_of_two_graphs h12 h13 (by decide : (1 : Fin 8) ≠ 2)
      (by decide) (by decide) (bdPolyMA_evalVarZero hQ.1.1.1.1 7) hB4 hB5
    rw [eq_pderiv_mul_X_add_of_deg_le_one (hQ.1.1.1.1 7), hA, hB, zero_mul, add_zero]

/-- Any constant projective root among three invertible diagonal surfaces
forces parity rank at most two. Polynomial representatives need not be reduced,
and the two remaining roots may have arbitrary degrees. -/
theorem parityRankLE2_of_constant_root [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hP : PolyMA P)
    (hvars : P.vars = univ) {g12 g13 g23 : K × K × K × K}
    (h12 : gdet g12 ≠ 0) (h13 : gdet g13 ≠ 0) (h23 : gdet g23 ≠ 0)
    {n₄ d₄ n₅ d₅ n₆ d₆ : Polynomial K}
    (hn4 : ¬(n₄ = 0 ∧ d₄ = 0)) (hn5 : ¬(n₅ = 0 ∧ d₅ = 0))
    (hn6 : ¬(n₆ = 0 ∧ d₆ = 0))
    (hr4 : VanishOnDiagRoot P g12 1 2 n₄ d₄)
    (hr5 : VanishOnDiagRoot P g13 1 3 n₅ d₅)
    (hr6 : VanishOnDiagRoot P g23 2 3 n₆ d₆)
    (hc : ∃ n₀ d₀ : K, ¬(n₀ = 0 ∧ d₀ = 0) ∧
      (Polynomial.C d₀ * n₄ - Polynomial.C n₀ * d₄ = 0 ∨
       Polynomial.C d₀ * n₅ - Polynomial.C n₀ * d₅ = 0 ∨
       Polynomial.C d₀ * n₆ - Polynomial.C n₀ * d₆ = 0)) : ParityRankLE2 P := by
  obtain ⟨n₀, d₀, hnd, hc | hc | hc⟩ := hc
  · exact parityRankLE2_of_constant_first hirr hP hvars h12 h13 h23 hn4 hn5 hn6 hnd hc hr4 hr5 hr6
  · exact parityRankLE2_of_constant_second hirr hP hvars h12 h13 h23 hn4 hn5 hn6 hnd hc hr4 hr5 hr6
  · exact parityRankLE2_of_constant_third hirr hP hvars h12 h13 h23 hn4 hn5 hn6 hnd hc hr4 hr5 hr6

end

end IntegrableSystems.CubeType.O2DirectPhase3.DiagConstantRoot
