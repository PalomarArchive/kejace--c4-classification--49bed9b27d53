/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBDiagNonAffBase
public import IntegrableSystems.Classification.O2DirectPhase3.NoE3IrreducibleSlope
public import IntegrableSystems.Classification.O2DirectPhase3.DiagFourCoordinates

/-!
# Multi-affine kernels of Möbius graph restriction

An invertible Möbius graph involves both endpoint coordinates. A multi-affine
multiple therefore has a cofactor independent of both endpoints. This supplies
the graph-kernel step of the independently reviewed diagonal-root argument.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.DiagGraphKernel

open Function Finset MvPolynomial O2Direct ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-- Both endpoints of an invertible Möbius graph occur in its polynomial. -/
theorem endpoints_mem_vars {g : K × K × K × K} (hg : gdet g ≠ 0)
    {u v : Fin 8} (huv : u ≠ v) :
    u ∈ (mobGraph g u v).vars ∧ v ∈ (mobGraph g u v).vars := by
  classical
  obtain ⟨p, q, r, s⟩ := g
  constructor
  · by_contra hu
    have hd := pderiv_eq_zero_of_notMem_vars hu
    have h0 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) hd
    have h1 := congrArg (MvPolynomial.eval (fun _ ↦ (1 : K))) hd
    simp [mobGraph, pderiv_X_of_ne huv.symm] at h0 h1
    apply hg
    dsimp [gdet]
    rw [h0]
    simp_all
  · by_contra hv
    have hd := pderiv_eq_zero_of_notMem_vars hv
    have h0 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) hd
    have h1 := congrArg (MvPolynomial.eval (fun _ ↦ (1 : K))) hd
    simp [mobGraph, pderiv_X_of_ne huv] at h0 h1
    apply hg
    dsimp [gdet]
    rw [h0]
    simp_all

/-- The graph polynomial of an invertible Möbius map is nonzero. -/
theorem graph_ne_zero {g : K × K × K × K} (hg : gdet g ≠ 0)
    {u v : Fin 8} (huv : u ≠ v) : mobGraph g u v ≠ 0 := by
  intro hz
  have hu := (endpoints_mem_vars hg huv).1
  simp [hz] at hu

/-- A multi-affine graph multiple has a multi-affine cofactor free of its endpoints. -/
theorem factor_free {g : K × K × K × K} (hg : gdet g ≠ 0)
    {u v : Fin 8} (huv : u ≠ v) {Q : MvPolynomial (Fin 8) K}
    (hMA : PolyMA Q) (hd : mobGraph g u v ∣ Q) :
    ∃ L : MvPolynomial (Fin 8) K, Q = mobGraph g u v * L ∧ PolyMA L ∧
      L.vars ⊆ Q.vars \ {u, v} := by
  classical
  by_cases hQ : Q = 0
  · exact ⟨0, by simp [hQ], by simp [PolyMA], by simp⟩
  obtain ⟨L, hL⟩ := hd
  have hL0 : L ≠ 0 := by intro hz; exact hQ (by simp [hL, hz])
  have hG := graph_ne_zero hg huv
  have hdis := NoE3IrreducibleSlope.factors_disjoint hMA hG hL0 hL
  have huvvars := endpoints_mem_vars hg huv
  refine ⟨L, hL, ?_, ?_⟩
  · intro j
    have hj := hMA j
    rw [hL, degreeOf_mul_eq hG hL0] at hj
    omega
  · intro j hj
    refine mem_sdiff.mpr ⟨FaceLemmaAux.vars_subset_of_dvd hQ
      (by rw [hL]; exact dvd_mul_left L _) hj, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl)
    · exact Finset.disjoint_left.mp hdis huvvars.1 hj
    · exact Finset.disjoint_left.mp hdis huvvars.2 hj

/-- An invertible graph contributes its nonzero determinant to the endpoint commutator. -/
theorem pairDet_graph_mul {g : K × K × K × K} {u v : Fin 8} (huv : u ≠ v)
    {L : MvPolynomial (Fin 8) K} (hu : pderiv u L = 0) (hv : pderiv v L = 0)
    (hdeg : (mobGraph g u v * L).degreeOf u ≤ 1) :
    pairDet u v (mobGraph g u v * L) = C (gdet g) * L ^ 2 := by
  rw [NoE3IrreducibleSlope.pairDet_eq_hessian hdeg huv]
  obtain ⟨p, q, r, s⟩ := g
  simp [mobGraph, gdet, pderiv_X_of_ne huv, pderiv_X_of_ne huv.symm,
    hu, hv]
  ring

/-- A nonzero multi-affine multiple of an invertible graph has a nonzero
commutator on the two graph endpoints. -/
theorem pairDet_ne_zero_of_graph_dvd {g : K × K × K × K} (hg : gdet g ≠ 0)
    {u v : Fin 8} (huv : u ≠ v) {Q : MvPolynomial (Fin 8) K}
    (hMA : PolyMA Q) (hQ : Q ≠ 0) (hd : mobGraph g u v ∣ Q) : pairDet u v Q ≠ 0 := by
  classical
  obtain ⟨L, he, _, hvars⟩ := factor_free hg huv hMA hd
  have hL : L ≠ 0 := by intro hz; exact hQ (by simp [he, hz])
  have huL : u ∉ L.vars := fun hu ↦ (mem_sdiff.mp (hvars hu)).2 (by simp)
  have hvL : v ∉ L.vars := fun hv ↦ (mem_sdiff.mp (hvars hv)).2 (by simp)
  rw [he, pairDet_graph_mul huv (pderiv_eq_zero_of_notMem_vars huL)
    (pderiv_eq_zero_of_notMem_vars hvL) (by rw [← he]; exact hMA u)]
  exact mul_ne_zero (by simpa using hg) (pow_ne_zero 2 hL)

/-- A multi-affine polynomial cannot be divisible by two invertible graph
polynomials on distinct edges with a common endpoint. -/
theorem eq_zero_of_two_graphs {g h : K × K × K × K} (hg : gdet g ≠ 0)
    (hh : gdet h ≠ 0) {u v w : Fin 8} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {Q : MvPolynomial (Fin 8) K} (hMA : PolyMA Q)
    (h1 : mobGraph g u v ∣ Q) (h2 : mobGraph h u w ∣ Q) : Q = 0 := by
  classical
  by_contra hQ
  have hnon := pairDet_ne_zero_of_graph_dvd hg huv hMA hQ h1
  obtain ⟨L, he, _, hvars⟩ := factor_free hh huw hMA h2
  have huL : u ∉ L.vars := fun hu ↦ (mem_sdiff.mp (hvars hu)).2 (by simp)
  have hvG : pderiv v (mobGraph h u w) = 0 := by
    simp [mobGraph, pderiv_X_of_ne huv, pderiv_X_of_ne hvw.symm]
  apply hnon
  rw [he]
  exact NoE3IrreducibleSlope.pairDet_mul_separated (by rw [← he]; exact hMA u) huv
    (pderiv_eq_zero_of_notMem_vars huL) hvG

/-- Restriction to a graph can cancel any nonzero polynomial in its source coordinate.
The finitely many zeros of that polynomial are excluded only inside the density argument. -/
theorem dvd_of_weighted_vanish [Infinite K] {g : K × K × K × K} (hg : gdet g ≠ 0)
    {u v : Fin 8} (huv : u ≠ v) {f : Polynomial K} (hf : f ≠ 0)
    {Q : MvPolynomial (Fin 8) K}
    (h : ∀ x : Fin 8 → K, (g.2.2.1 * x u + g.2.2.2) * x v =
      g.1 * x u + g.2.1 → f.eval (x u) * MvPolynomial.eval x Q = 0) :
    mobGraph g u v ∣ Q := by
  classical
  apply mobGraph_dvd_of_eval hg huv f.roots.toFinset
  intro x hx _ hgraph
  have hfx : f.eval (x u) ≠ 0 := by
    intro hz
    apply hx u huv
    simpa only [Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot] using hz
  exact (mul_eq_zero.mp (h x hgraph)).resolve_left hfx

/-- A graph multiple supported on its two endpoints is a scalar multiple. -/
theorem scalar_multiple {g : K × K × K × K} (hg : gdet g ≠ 0)
    {u v : Fin 8} (huv : u ≠ v) {Q : MvPolynomial (Fin 8) K}
    (hMA : PolyMA Q) (hv : Q.vars ⊆ {u, v}) (hd : mobGraph g u v ∣ Q) :
    ∃ l : K, Q = mobGraph g u v * C l := by
  obtain ⟨L, he, _, hL⟩ := factor_free hg huv hMA hd
  have hLvars : L.vars = ∅ := Finset.eq_empty_of_forall_notMem fun j hj ↦
    (mem_sdiff.mp (hL hj)).2 (hv (mem_sdiff.mp (hL hj)).1)
  exact ⟨L.coeff 0, he.trans (congrArg (fun R ↦ mobGraph g u v * R)
    (vars_eq_empty_iff_eq_C.mp hLvars))⟩

/-- A graph multiple supported on three slots has a two-coordinate affine cofactor. -/
theorem affine_cofactor {g : K × K × K × K} (hg : gdet g ≠ 0)
    {u v w : Fin 8} (huv : u ≠ v) {Q : MvPolynomial (Fin 8) K}
    (hMA : PolyMA Q) (hv : Q.vars ⊆ {u, v, w}) (hd : mobGraph g u v ∣ Q) :
    ∃ a b : K, Q = mobGraph g u v * (C a + C b * X w) := by
  classical
  obtain ⟨L, he, hMA, hL⟩ := factor_free hg huv hMA hd
  have hLv : L.vars ⊆ {w} := by
    intro j hj
    have hjQ := hv (mem_sdiff.mp (hL hj)).1
    have hjnot := (mem_sdiff.mp (hL hj)).2
    simp only [mem_insert, mem_singleton] at hjQ hjnot ⊢
    tauto
  refine ⟨Multiaffine.recover L ∅, Multiaffine.recover L {w}, he.trans ?_⟩
  congr 1
  conv_lhs => rw [DiagTwoSlices.block_expansion hMA hLv]
  have hs : ({w} : Finset (Fin 8)).powerset = {∅, {w}} := by
    simpa using (Finset.powerset_insert (∅ : Finset (Fin 8)) w)
  rw [hs]
  simp [Finset.sum_insert]

/-- Reversing a graph replaces its matrix by the adjugate and changes only its sign. -/
theorem graph_adjugate (g : K × K × K × K) (u v : Fin 8) :
    mobGraph (gadj g) v u = -mobGraph g u v := by
  simp only [mobGraph, gadj, map_neg]
  ring

/-- Graph divisibility is independent of the orientation of the edge. -/
theorem adjugate_dvd_iff (g : K × K × K × K) (u v : Fin 8)
    (Q : MvPolynomial (Fin 8) K) :
    mobGraph (gadj g) v u ∣ Q ↔ mobGraph g u v ∣ Q := by
  rw [graph_adjugate, neg_dvd]

/-- The shared endpoint may be the target of both graph equations. -/
theorem eq_zero_of_two_graphs_target {g h : K × K × K × K} (hg : gdet g ≠ 0)
    (hh : gdet h ≠ 0) {u v w : Fin 8} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {Q : MvPolynomial (Fin 8) K} (hMA : PolyMA Q)
    (h1 : mobGraph g u w ∣ Q) (h2 : mobGraph h v w ∣ Q) : Q = 0 := by
  apply eq_zero_of_two_graphs (g := gadj g) (h := gadj h) (by simpa only [gdet_gadj] using hg)
    (by simpa only [gdet_gadj] using hh) huw.symm hvw.symm huv hMA
  · exact (adjugate_dvd_iff g u w Q).mpr h1
  · exact (adjugate_dvd_iff h v w Q).mpr h2

/-- The shared endpoint may be the target of one graph and the source of the other. -/
theorem eq_zero_of_two_graphs_chain {g h : K × K × K × K} (hg : gdet g ≠ 0)
    (hh : gdet h ≠ 0) {u v w : Fin 8} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {Q : MvPolynomial (Fin 8) K} (hMA : PolyMA Q)
    (h1 : mobGraph g u v ∣ Q) (h2 : mobGraph h v w ∣ Q) : Q = 0 := by
  exact eq_zero_of_two_graphs (g := gadj g) (h := h) (by simpa only [gdet_gadj] using hg)
    hh huv.symm hvw huw hMA ((adjugate_dvd_iff g u v Q).mpr h1) h2

end

end IntegrableSystems.CubeType.O2DirectPhase3.DiagGraphKernel
