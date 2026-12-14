/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBSplit

/-!
# Irreducibility and Activity of Invertible Möbius Graphs

Generic (variable-type polymorphic) and `Fin 8` lemmas showing that the graph polynomial
`(r X_u + s) X_v - (p X_u + q)` of an invertible Möbius map (`gdet g ≠ 0`) on distinct
coordinates `u ≠ v` over an arbitrary field `K` is irreducible and has exact variable support
`{u, v}`.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.MobiusGraphFactor

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2DirectPhase3

noncomputable section

variable {K : Type*} [Field K]

/-- Generic Möbius graph polynomial `(r X_u + s) X_v - (p X_u + q)` on an arbitrary variable
type `σ`. For `σ = Fin 8`, this is definitionally `mobGraph g u v`. -/
def mobGraphGen {σ : Type*} (g : K × K × K × K) (u v : σ) : MvPolynomial σ K :=
  (C g.2.2.1 * X u + C g.2.2.2) * X v - (C g.1 * X u + C g.2.1)

@[simp]
theorem mobGraphGen_fin8 (g : K × K × K × K) (u v : Fin 8) :
    mobGraphGen g u v = mobGraph g u v :=
  rfl

theorem rename_mobGraphGen {σ τ : Type*} (f : σ → τ) (g : K × K × K × K) (u v : σ) :
    rename f (mobGraphGen g u v) = mobGraphGen g (f u) (f v) := by
  simp [mobGraphGen]

/-- The variables of `mobGraphGen g u v` are contained in `{u, v}`. -/
theorem vars_mobGraphGen_subset {σ : Type*} [DecidableEq σ] (g : K × K × K × K) (u v : σ) :
    (mobGraphGen g u v).vars ⊆ {u, v} := by
  classical
  intro w hw
  have hsub : (mobGraphGen g u v).vars ⊆
      ((C g.2.2.1 * X u + C g.2.2.2) * X v).vars ∪ (C g.1 * X u + C g.2.1).vars :=
    vars_sub_subset _
  rcases Finset.mem_union.mp (hsub hw) with h1 | h2
  · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h1a | h1b
    · rcases Finset.mem_union.mp (vars_add_subset _ _ h1a) with h1a1 | h1a2
      · rcases Finset.mem_union.mp (vars_mul _ _ h1a1) with hc | hx
        · simp at hc
        · simp only [vars_X, Finset.mem_singleton] at hx
          simp [hx]
      · simp at h1a2
    · simp only [vars_X, Finset.mem_singleton] at h1b
      simp [h1b]
  · rcases Finset.mem_union.mp (vars_add_subset _ _ h2) with h2a | h2b
    · rcases Finset.mem_union.mp (vars_mul _ _ h2a) with hc | hx
      · simp at hc
      · simp only [vars_X, Finset.mem_singleton] at hx
        simp [hx]
    · simp at h2b

/-- For distinct `u ≠ v`, `mobGraphGen g u v` has degree at most `1` in every variable. -/
theorem degreeOf_mobGraphGen_le_one {σ : Type*} [DecidableEq σ] (g : K × K × K × K)
    {u v : σ} (huv : u ≠ v) (w : σ) : (mobGraphGen g u v).degreeOf w ≤ 1 := by
  classical
  have h1 : (C g.2.2.1 * X u + C g.2.2.2 : MvPolynomial σ K).degreeOf w ≤
      if w = u then 1 else 0 := by
    refine (degreeOf_add_le w _ _).trans (max_le ?_ (by simp))
    refine (degreeOf_mul_le w _ _).trans ?_
    rw [degreeOf_C, zero_add, degreeOf_X]
  have h2 : (C g.1 * X u + C g.2.1 : MvPolynomial σ K).degreeOf w ≤
      if w = u then 1 else 0 := by
    refine (degreeOf_add_le w _ _).trans (max_le ?_ (by simp))
    refine (degreeOf_mul_le w _ _).trans ?_
    rw [degreeOf_C, zero_add, degreeOf_X]
  have h3 : ((C g.2.2.1 * X u + C g.2.2.2) * X v : MvPolynomial σ K).degreeOf w ≤ 1 := by
    refine (degreeOf_mul_le w _ _).trans ?_
    rw [degreeOf_X]
    by_cases hwu : w = u
    · simp only [hwu, ite_true, huv, ite_false] at h1 ⊢
      omega
    · simp only [hwu, ite_false] at h1 ⊢
      split_ifs <;> omega
  refine (degreeOf_sub_le w _ _).trans (max_le h3 ?_)
  split_ifs at h2 <;> omega

/-- Both endpoints of an invertible Möbius graph occur in its variable support. -/
theorem endpoints_mem_vars_gen {σ : Type*} [DecidableEq σ] {g : K × K × K × K} (hg : gdet g ≠ 0)
    {u v : σ} (huv : u ≠ v) :
    u ∈ (mobGraphGen g u v).vars ∧ v ∈ (mobGraphGen g u v).vars := by
  classical
  obtain ⟨p, q, r, s⟩ := g
  constructor
  · by_contra hu
    have hd := pderiv_eq_zero_of_notMem_vars hu
    have h0 := congrArg (MvPolynomial.eval (fun _ : σ ↦ (0 : K))) hd
    have h1 := congrArg (MvPolynomial.eval (fun _ : σ ↦ (1 : K))) hd
    simp [mobGraphGen, pderiv_X_of_ne huv.symm] at h0 h1
    apply hg
    dsimp [gdet]
    rw [h0]
    simp_all
  · by_contra hv
    have hd := pderiv_eq_zero_of_notMem_vars hv
    have h0 := congrArg (MvPolynomial.eval (fun _ : σ ↦ (0 : K))) hd
    have h1 := congrArg (MvPolynomial.eval (fun _ : σ ↦ (1 : K))) hd
    simp [mobGraphGen, pderiv_X_of_ne huv] at h0 h1
    apply hg
    dsimp [gdet]
    rw [h0]
    simp_all

/-- The exact variable support of an invertible Möbius graph on `u ≠ v` is `{u, v}`. -/
theorem vars_mobGraphGen {σ : Type*} [DecidableEq σ] {g : K × K × K × K} (hg : gdet g ≠ 0)
    {u v : σ} (huv : u ≠ v) : (mobGraphGen g u v).vars = {u, v} := by
  apply Finset.Subset.antisymm (vars_mobGraphGen_subset g u v)
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw'
  · exact (endpoints_mem_vars_gen hg huv).1
  · rw [Finset.mem_singleton.mp hw']
    exact (endpoints_mem_vars_gen hg huv).2

/-- The Hessian commutator of `mobGraphGen g u v` equals `C (gdet g)`. -/
theorem hessian_mobGraphGen {σ : Type*} [DecidableEq σ] (g : K × K × K × K)
    {u v : σ} (huv : u ≠ v) :
    mobGraphGen g u v * pderiv v (pderiv u (mobGraphGen g u v)) -
      pderiv u (mobGraphGen g u v) * pderiv v (mobGraphGen g u v) = C (gdet g) := by
  obtain ⟨p, q, r, s⟩ := g
  simp [mobGraphGen, gdet, pderiv_X_of_ne huv, pderiv_X_of_ne huv.symm]
  ring

private theorem pderiv_comm_gen {σ : Type*} [DecidableEq σ] (u v : σ) (F : MvPolynomial σ K) :
    pderiv v (pderiv u F) = pderiv u (pderiv v F) := by
  by_cases huv : u = v
  · subst huv; rfl
  · ext m
    simp only [MvPolynomial.coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply,
      huv, Ne.symm huv, ite_false, add_zero]
    rw [add_right_comm m (Finsupp.single v 1) (Finsupp.single u 1)]
    ring

/-- The Hessian commutator of a separated product `F * G` (with `∂_v F = 0` and `∂_u G = 0`)
vanishes identically. -/
theorem hessian_mul_separated {σ : Type*} [DecidableEq σ] {F G : MvPolynomial σ K} {u v : σ}
    (hvF : pderiv v F = 0) (huG : pderiv u G = 0) :
    (F * G) * pderiv v (pderiv u (F * G)) - pderiv u (F * G) * pderiv v (F * G) = 0 := by
  have huvF : pderiv v (pderiv u F) = 0 := by rw [pderiv_comm_gen u v F, hvF, map_zero]
  simp only [pderiv_mul, hvF, huG, huvF, mul_zero, zero_mul, zero_add, add_zero]
  ring

private theorem exists_active_of_nonunit_gen {σ : Type*} [DecidableEq σ] {Q : MvPolynomial σ K}
    (hQ : Q ≠ 0) (hu : ¬ IsUnit Q) : ∃ i : σ, i ∈ Q.vars := by
  classical
  by_contra hn
  have hv : Q.vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by simpa using hn)
  have he : Q = C (Q.coeff 0) := MvPolynomial.vars_eq_empty_iff_eq_C.mp hv
  have hc : Q.coeff 0 ≠ 0 := by intro hz; exact hQ (by rw [he, hz, C_0])
  exact hu (he ▸ (isUnit_iff_ne_zero.mpr hc).map C)

/-- Over any field `K`, the graph polynomial of an invertible Möbius map (`gdet g ≠ 0`) on
distinct coordinates `u ≠ v` is irreducible. -/
theorem irreducible_mobGraphGen {σ : Type*} [DecidableEq σ] {g : K × K × K × K} (hg : gdet g ≠ 0)
    {u v : σ} (huv : u ≠ v) : Irreducible (mobGraphGen g u v) := by
  classical
  set Q : MvPolynomial σ K := mobGraphGen g u v
  have hQvars : Q.vars = {u, v} := vars_mobGraphGen hg huv
  have hQne : Q ≠ 0 := by
    intro hz
    have hu : u ∈ Q.vars := (endpoints_mem_vars_gen hg huv).1
    simp [hz] at hu
  refine ⟨?_, ?_⟩
  · intro hunit
    obtain ⟨b, hb⟩ := hunit.exists_right_inv
    have hb0 : b ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hb; exact zero_ne_one hb
    have hd := MvPolynomial.degreeOf_mul_eq (n := u) hQne hb0
    rw [hb, degreeOf_one] at hd
    have hu : u ∈ Q.vars := (endpoints_mem_vars_gen hg huv).1
    exact mem_vars_iff_degreeOf_ne_zero.mp hu (by omega)
  · intro A B hAB
    by_contra hnon
    push Not at hnon
    have hA0 : A ≠ 0 := fun hz ↦ hQne (by rw [hAB, hz, zero_mul])
    have hB0 : B ≠ 0 := fun hz ↦ hQne (by rw [hAB, hz, mul_zero])
    obtain ⟨i, hi⟩ := exists_active_of_nonunit_gen hA0 hnon.1
    obtain ⟨j, hj⟩ := exists_active_of_nonunit_gen hB0 hnon.2
    have hsubA : A.vars ⊆ {u, v} := by
      intro w hw
      rw [← hQvars]
      have hd := MvPolynomial.degreeOf_mul_eq (n := w) hA0 hB0
      rw [← hAB] at hd
      have hwa := mem_vars_iff_degreeOf_ne_zero.mp hw
      exact mem_vars_iff_degreeOf_ne_zero.mpr (by omega)
    have hsubB : B.vars ⊆ {u, v} := by
      intro w hw
      rw [← hQvars]
      have hd := MvPolynomial.degreeOf_mul_eq (n := w) hA0 hB0
      rw [← hAB] at hd
      have hwb := mem_vars_iff_degreeOf_ne_zero.mp hw
      exact mem_vars_iff_degreeOf_ne_zero.mpr (by omega)
    have hdisj : Disjoint A.vars B.vars := by
      apply Finset.disjoint_left.mpr
      intro w hwA hwB
      have hd := degreeOf_mobGraphGen_le_one g huv w
      change Q.degreeOf w ≤ 1 at hd
      rw [hAB, MvPolynomial.degreeOf_mul_eq hA0 hB0] at hd
      have ha := mem_vars_iff_degreeOf_ne_zero.mp hwA
      have hb := mem_vars_iff_degreeOf_ne_zero.mp hwB
      omega
    have hhess : C (gdet g) = (0 : MvPolynomial σ K) := by
      rw [← hessian_mobGraphGen g huv]
      change Q * pderiv v (pderiv u Q) - pderiv u Q * pderiv v Q = 0
      rcases Finset.mem_insert.mp (hsubA hi) with hiu | hi'
      · rw [hiu] at hi
        have huB : u ∉ B.vars := Finset.disjoint_left.mp hdisj hi
        have hjv : j = v := by
          rcases Finset.mem_insert.mp (hsubB hj) with hju | hj'
          · rw [hju] at hj
            exact absurd hj huB
          · exact Finset.mem_singleton.mp hj'
        rw [hjv] at hj
        have hvA : v ∉ A.vars := fun hv ↦ Finset.disjoint_left.mp hdisj hv hj
        rw [hAB]
        exact hessian_mul_separated (pderiv_eq_zero_of_notMem_vars hvA)
          (pderiv_eq_zero_of_notMem_vars huB)
      · have hiv : i = v := Finset.mem_singleton.mp hi'
        rw [hiv] at hi
        have hvB : v ∉ B.vars := Finset.disjoint_left.mp hdisj hi
        have hju : j = u := by
          rcases Finset.mem_insert.mp (hsubB hj) with hju | hj'
          · exact hju
          · rw [Finset.mem_singleton.mp hj'] at hj
            exact absurd hj hvB
        rw [hju] at hj
        have huA : u ∉ A.vars := fun hu ↦ Finset.disjoint_left.mp hdisj hu hj
        have hBA : Q = B * A := by rw [hAB, mul_comm]
        rw [hBA]
        exact hessian_mul_separated (pderiv_eq_zero_of_notMem_vars hvB)
          (pderiv_eq_zero_of_notMem_vars huA)
    exact hg (C_injective σ K (by rw [hhess, C_0]))

/-- `Fin 8` specialization: an invertible Möbius graph on distinct slots is irreducible. -/
theorem irreducible_mobGraph {g : K × K × K × K} (hg : gdet g ≠ 0) {u v : Fin 8} (huv : u ≠ v) :
    Irreducible (mobGraph g u v) :=
  irreducible_mobGraphGen hg huv

/-- `Fin 8` specialization: an invertible Möbius graph on distinct slots has exact support `{u, v}`. -/
theorem vars_mobGraph {g : K × K × K × K} (hg : gdet g ≠ 0) {u v : Fin 8} (huv : u ≠ v) :
    (mobGraph g u v).vars = {u, v} :=
  vars_mobGraphGen hg huv

end

end IntegrableSystems.CubeType.O2DirectPhase3.MobiusGraphFactor
