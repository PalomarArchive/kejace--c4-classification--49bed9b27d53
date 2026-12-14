/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.Phase3Main

/-!
# O2 Direct-Proof Phase 3 — `NoE3Face`: the face escape E3 is killed by a generic common Möbius map

The face lemma (Theorem 1 of `docs/conjectures/o2-split-determinant-factorization.md`) excludes the
escape **E3**: `A = ∂₇P` has an `X_t`-root that depends only on the slots of the face `Φ_t` through
vertex `0`. In the form used by its proof (Step 4), E3 at `t = 4` says that `A|_{X₄=0} / ∂₄A` is free of
the slots `3, 5, 6`, i.e. the pair determinants `Δ_{4s}(A)` vanish for `s = 3, 5, 6`. Lane P8 found that
`exists_commonMob_no_e3` (`NoE3Pull`) proves only the different condition `NoE3Factor` (no factor of a
split determinant divides `A`), which does not exclude E3 when `ρ₂ ≠ 0` (dossier §7).

This module proves the condition the face lemma needs, in a strong form: after a generic common
Möbius pullback `P' = cubePull P (fun _ ↦ (t, 1, 1, 0))`, **every** pair determinant `Δ_{uv}(∂₇P')`
(`u ≠ v`, both `≠ 7`) is nonzero. Hence E3 fails at every face.

Mathematics (all pointwise, no factorization):
1. `pairDet u v Q = Q₀₀Q₁₁ − Q₁₀Q₀₁` for `Q = Q₀₀ + Q₁₀X_u + Q₀₁X_v + Q₁₁X_uX_v`, and the cross formula
   `Q(a,b)Q(a',b') − Q(a',b)Q(a,b') = (a'−a)(b'−b)·Δ_{uv}(Q)` (`eval_pairDet_cross`).
2. `Δ_{uv}(P) ≠ 0` for irreducible full-support `P` (`pairDet_ne_zero_of_irrFull`, the proof of
   `splitDet_ne_zero_of_irrFull` with slot `u` in place of `7`).
3. `Δ_{uv}(tA + B)` is `Δ_{uv}(P)` at `X₇ = t` (`eval_pairDet_member`), a nonzero polynomial in `t`
   at a suitable point, so only finitely many `t` are bad (`exists_bad_pairDet_member`).
4. `∂₇P'` at a point with nonzero coordinates is `(∏_{k≠7} y_k)·(tA + B)(t + 1/y)`
   (`eval_pderiv_seven_cubePull`), and the cross formula transports `Δ_{uv} ≠ 0` from `tA + B` to
   `∂₇P'` (`pairDet_pderiv_seven_cubePull_ne_zero`).

Main results:
* `pairDet_ne_zero_of_irrFull`, `eval_pairDet_cross`.
* `exists_commonMob_noE3All` : for an irreducible, full-support, multiaffine GA rule over an infinite
  field there is `t` with all the conclusions of `exists_commonMob_no_e3` **and** `NoE3All P'`.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. Pair determinants and the E3 conditions -/

/-- The **pair determinant** `Δ_{uv}(Q) = Q₀₀Q₁₁ − Q₁₀Q₀₁` of `Q = Q₀₀ + Q₁₀X_u + Q₀₁X_v + Q₁₁X_uX_v`,
written as the `X_v`-Wronskian of `(Q|_{X_u=0}, ∂_uQ)`. -/
def pairDet (u v : Fin 8) (Q : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  evalVarZero u Q * pderiv v (pderiv u Q) - pderiv u Q * pderiv v (evalVarZero u Q)

/-- **Escape E3 at the face `Φ₄ = {0,1,2,4}`** (the form used by Step 4 of the face lemma):
`A|_{X₄=0}/∂₄A` is free of the slots `3, 5, 6`, i.e. `Δ_{4s}(∂₇P) = 0` for `s = 3, 5, 6`. This includes
`A` free of `X₄`. -/
def E3Face4 (P : MvPolynomial (Fin 8) K) : Prop :=
  ∀ s ∈ ({3, 5, 6} : Finset (Fin 8)), pairDet 4 s (pderiv 7 P) = 0

/-- **No E3 anywhere (strong form)**: every pair determinant of `∂₇P` is nonzero. -/
def NoE3All (P : MvPolynomial (Fin 8) K) : Prop :=
  ∀ u v : Fin 8, u ≠ 7 → v ≠ 7 → u ≠ v → pairDet u v (pderiv 7 P) ≠ 0

theorem not_e3Face4_of_noE3All {P : MvPolynomial (Fin 8) K} (h : NoE3All P) : ¬ E3Face4 P :=
  fun hE ↦ h 4 3 (by decide) (by decide) (by decide) (hE 3 (by decide))

/-! ## §2. Pointwise tools -/

private theorem eval_congr_vars' {A : MvPolynomial (Fin 8) K} {f g : Fin 8 → K}
    (h : ∀ s ∈ A.vars, f s = g s) : eval f A = eval g A :=
  hom_congr_vars (RingHom.ext fun c ↦ by simp) (fun s hs _ ↦ by simpa using h s hs) rfl

private theorem eval_update_of_notMem {A : MvPolynomial (Fin 8) K} {s : Fin 8} (hs : s ∉ A.vars)
    (z : Fin 8 → K) (b : K) : eval (update z s b) A = eval z A :=
  eval_congr_vars' fun k hk ↦ by
    have hks : k ≠ s := fun e ↦ hs (e ▸ hk)
    rw [update_of_ne hks]

private theorem degreeOf_evalVarZero_le (s v : Fin 8) (Q : MvPolynomial (Fin 8) K) :
    (evalVarZero s Q).degreeOf v ≤ Q.degreeOf v :=
  MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ by
    rw [MvPolynomial.mem_support_iff, coeff_evalVarZero] at hm
    split_ifs at hm with h0
    · exact MvPolynomial.le_degreeOf_of_mem_support v (MvPolynomial.mem_support_iff.mpr hm)
    · exact absurd rfl hm

private theorem notMem_vars_of_eval_sub {Q : MvPolynomial (Fin 8) K} {s v : Fin 8}
    (h : v ∉ Q.vars) : v ∉ (pderiv s Q).vars := fun hv ↦ h (vars_pderiv_subset s Q hv)

/-- Evaluation of a polynomial of degree `≤ 1` in `s` at a point with `X_s = b`. -/
private theorem eval_update_lin {Q : MvPolynomial (Fin 8) K} {s : Fin 8} (hdeg : Q.degreeOf s ≤ 1)
    (z : Fin 8 → K) (b : K) :
    eval (update z s b) Q = eval z (pderiv s Q) * b + eval z (evalVarZero s Q) := by
  conv_lhs => rw [eq_pderiv_mul_X_add_of_deg_le_one hdeg]
  rw [map_add, map_mul, eval_X, update_self,
    eval_update_of_notMem (notMem_vars_pderiv_of_deg_le_one hdeg),
    eval_update_of_notMem (notMem_vars_evalVarZero s Q)]

/-- **Cross formula** for the pair determinant. -/
theorem eval_pairDet_cross {Q : MvPolynomial (Fin 8) K} {u v : Fin 8} (huv : u ≠ v)
    (hu : Q.degreeOf u ≤ 1) (hv : Q.degreeOf v ≤ 1) (z : Fin 8 → K) (a a' b b' : K) :
    eval z (pairDet u v Q) * ((a' - a) * (b' - b)) =
      eval (update (update z u a) v b) Q * eval (update (update z u a') v b') Q -
        eval (update (update z u a') v b) Q * eval (update (update z u a) v b') Q := by
  set N := evalVarZero u Q with hNdef
  set D := pderiv u Q with hDdef
  have hNv : N.degreeOf v ≤ 1 := (degreeOf_evalVarZero_le u v Q).trans hv
  have hDv : D.degreeOf v ≤ 1 := (degreeOf_pderiv_le_self u v Q).trans hv
  have e1 : ∀ c w : K, eval (update (update z u c) v w) Q =
      (eval z (pderiv v D) * w + eval z (evalVarZero v D)) * c +
        (eval z (pderiv v N) * w + eval z (evalVarZero v N)) := by
    intro c w
    rw [update_comm huv, eval_update_lin hu, eval_update_lin hDv, eval_update_lin hNv]
  have hN := congrArg (MvPolynomial.eval z) (eq_pderiv_mul_X_add_of_deg_le_one hNv)
  have hD := congrArg (MvPolynomial.eval z) (eq_pderiv_mul_X_add_of_deg_le_one hDv)
  simp only [map_add, map_mul, eval_X] at hN hD
  rw [e1, e1, e1, e1]
  show MvPolynomial.eval z (N * pderiv v D - D * pderiv v N) * _ = _
  rw [map_sub, map_mul, map_mul, hN, hD]
  ring

/-! ## §3. `Δ_{uv}(P) ≠ 0` for irreducible full-support `P` -/

private theorem polyMA_evalVarZero'' {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (s : Fin 8) :
    PolyMA (evalVarZero s P) := fun v ↦ (degreeOf_evalVarZero_le s v P).trans (hMA v)

/-- Slot-`u` version of `isUnit_of_dvd_pderiv7_and_evalVarZero7`. -/
private theorem isUnit_of_dvd_pderiv_and_evalVarZero {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) {u : Fin 8} (hu : u ∈ P.vars)
    {d : MvPolynomial (Fin 8) K} (hdA : d ∣ pderiv u P) (hdB : d ∣ evalVarZero u P) :
    IsUnit d := by
  have hdP : d ∣ P := by
    rw [eq_pderiv_mul_X_add_of_deg_le_one (hMA u)]
    exact dvd_add (dvd_mul_of_dvd_left hdA (X u)) hdB
  rcases hirr.dvd_iff.mp hdP with hunit | hassoc
  · exact hunit
  · exfalso
    obtain ⟨q, hq⟩ := dvd_trans hassoc.dvd hdA
    have hA0 : pderiv u P ≠ 0 := by
      intro h0
      have hP := eq_pderiv_mul_X_add_of_deg_le_one (hMA u)
      rw [h0, zero_mul, zero_add] at hP
      exact notMem_vars_evalVarZero u P (hP ▸ hu)
    have hq0 : q ≠ 0 := fun h0 ↦ hA0 (by rw [hq, h0, mul_zero])
    have hdeg : (pderiv u P).degreeOf u = 0 :=
      (mem_vars_iff_degreeOf_ne_zero.not.mp (notMem_vars_pderiv_of_deg_le_one (hMA u))) |> not_not.mp
    have hP_deg : P.degreeOf u = 1 := degreeOf_eq_one_of_mem_vars hMA hu
    have hmul := degreeOf_mul_eq_add (v := u) hirr.ne_zero hq0
    rw [← hq, hdeg, hP_deg] at hmul
    omega

/-- **Tool (Δ)**: every pair determinant of an irreducible, full-support, multi-affine `P` is
nonzero. -/
theorem pairDet_ne_zero_of_irrFull {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    {u v : Fin 8} (huv : u ≠ v) : pairDet u v P ≠ 0 := by
  intro h0
  have heq : evalVarZero u P * pderiv v (pderiv u P) = pderiv u P * pderiv v (evalVarZero u P) :=
    sub_eq_zero.mp h0
  have hu : u ∈ P.vars := by rw [hvars]; exact mem_univ u
  have hv : v ∈ P.vars := by rw [hvars]; exact mem_univ v
  have hA0 : pderiv u P ≠ 0 := fun hz ↦ by
    have hP := eq_pderiv_mul_X_add_of_deg_le_one (hMA u)
    rw [hz, zero_mul, zero_add] at hP
    exact notMem_vars_evalVarZero u P (hP ▸ hu)
  have hA_dvd : pderiv u P ∣ pderiv v (pderiv u P) := by
    have hcop : IsRelPrime (pderiv u P) (evalVarZero u P) := fun d hdA hdB ↦
      isUnit_of_dvd_pderiv_and_evalVarZero hirr hMA hu hdA hdB
    have hdvd : pderiv u P ∣ evalVarZero u P * pderiv v (pderiv u P) :=
      ⟨pderiv v (evalVarZero u P), heq⟩
    exact hcop.dvd_of_dvd_mul_left hdvd
  have hAv0 : pderiv v (pderiv u P) = 0 := by
    by_contra hne
    obtain ⟨q, hq⟩ := hA_dvd
    have hq0 : q ≠ 0 := fun hz ↦ hne (by rw [hq, hz, mul_zero])
    have hA_deg : (pderiv u P).degreeOf v ≤ 1 := (degreeOf_pderiv_le_self u v P).trans (hMA v)
    have hAv_deg : (pderiv v (pderiv u P)).degreeOf v = 0 :=
      (mem_vars_iff_degreeOf_ne_zero.not.mp (notMem_vars_pderiv_of_deg_le_one hA_deg)) |> not_not.mp
    have hmul := degreeOf_mul_eq_add (v := v) hA0 hq0
    rw [← hq, hAv_deg] at hmul
    have hA_v0 : (pderiv u P).degreeOf v = 0 := by omega
    have hv_notA : v ∉ (pderiv u P).vars :=
      mem_vars_iff_degreeOf_ne_zero.not.mpr (not_not.mpr hA_v0)
    exact hne (pderiv_eq_zero_of_notMem_vars hv_notA)
  rw [hAv0, mul_zero] at heq
  have hBv0 : pderiv v (evalVarZero u P) = 0 := (mul_eq_zero.mp heq.symm).resolve_left hA0
  have hPv0 : pderiv v P = 0 := by
    rw [eq_pderiv_mul_X_add_of_deg_le_one (hMA u)]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_eq_of_ne huv,
      mul_zero, zero_add, hAv0, hBv0]
  have hP_v := eq_pderiv_mul_X_add_of_deg_le_one (hMA v)
  rw [hPv0, zero_mul, zero_add] at hP_v
  exact notMem_vars_evalVarZero v P (hP_v ▸ hv)

/-! ## §4. Pencil members: `Δ_{uv}(tA + B) = Δ_{uv}(P)|_{X₇ = t}` -/

/-- The pencil member `tA + B` of `P = A X₇ + B`. -/
abbrev member (t : K) (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  C t * pderiv 7 P + evalVarZero 7 P

private theorem polyMA_member {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (t : K) :
    PolyMA (member t P) := fun v ↦
  (degreeOf_add_le v _ _).trans (max_le ((degreeOf_C_mul_le _ v t).trans
    ((degreeOf_pderiv_le_self 7 v P).trans (hMA v))) ((degreeOf_evalVarZero_le 7 v P).trans (hMA v)))

private theorem eval_update_seven {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (w : Fin 8 → K)
    (t : K) : eval (update w 7 t) P = eval w (member t P) := by
  rw [eval_update_lin (hMA 7), map_add, map_mul, eval_C]; ring

theorem eval_pairDet_member {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {u v : Fin 8}
    (hu7 : u ≠ 7) (hv7 : v ≠ 7) (huv : u ≠ v) (z : Fin 8 → K) (t : K) :
    eval z (pairDet u v (member t P)) = eval (update z 7 t) (pairDet u v P) := by
  have hQ := polyMA_member hMA t
  have h1 := eval_pairDet_cross huv (hQ u) (hQ v) z 0 1 0 1
  have h2 := eval_pairDet_cross huv (hMA u) (hMA v) (update z 7 t) 0 1 0 1
  have hcorner : ∀ a b : K, eval (update (update (update z 7 t) u a) v b) P =
      eval (update (update z u a) v b) (member t P) := by
    intro a b
    rw [update_comm (Ne.symm hu7), update_comm (Ne.symm hv7), eval_update_seven hMA]
  simp only [hcorner, sub_zero, mul_one] at h1 h2
  rw [h1, h2]

/-! ## §5. Finitely many bad `t` -/

private theorem eval_update_eq_eval_poly' (Q : MvPolynomial (Fin 8) K) (z : Fin 8 → K) (s : Fin 8)
    (t : K) :
    Polynomial.eval t (aeval (update (fun k ↦ Polynomial.C (z k)) s Polynomial.X) Q) =
      MvPolynomial.eval (update z s t) Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k ih =>
    simp only [map_mul, Polynomial.eval_mul, ih, aeval_X, eval_X]
    by_cases hk : k = s
    · subst hk; simp
    · simp [update_of_ne hk]

private theorem exists_bad_pair [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ) (p : Fin 8 × Fin 8) :
    ∃ S : Finset K, ∀ t ∉ S, p.1 ≠ 7 → p.2 ≠ 7 → p.1 ≠ p.2 →
      pairDet p.1 p.2 (member t P) ≠ 0 := by
  classical
  by_cases hp : p.1 ≠ 7 ∧ p.2 ≠ 7 ∧ p.1 ≠ p.2
  · obtain ⟨hu7, hv7, huv⟩ := hp
    have hΔ := pairDet_ne_zero_of_irrFull hirr hMA hvars huv
    obtain ⟨z, hz⟩ : ∃ z : Fin 8 → K, eval z (pairDet p.1 p.2 P) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hΔ (MvPolynomial.funext fun z ↦ by rw [hall z, map_zero])
    set f : Polynomial K :=
      aeval (update (fun k ↦ Polynomial.C (z k)) 7 Polynomial.X) (pairDet p.1 p.2 P) with hf
    have hf_eval : ∀ t, f.eval t = eval (update z 7 t) (pairDet p.1 p.2 P) := fun t ↦
      eval_update_eq_eval_poly' _ z 7 t
    have hf0 : f ≠ 0 := by
      intro h0
      have := hf_eval (z 7)
      rw [h0, Polynomial.eval_zero, update_eq_self] at this
      exact hz this.symm
    refine ⟨f.roots.toFinset, fun t ht _ _ _ ↦ ?_⟩
    intro h0
    apply ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0, Polynomial.IsRoot, hf_eval,
      ← eval_pairDet_member hMA hu7 hv7 huv, h0, map_zero]
  · refine ⟨∅, fun t _ h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hp⟩

/-- Only finitely many pencil members `tA + B` have a vanishing pair determinant. -/
theorem exists_bad_pairDet_member [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ) :
    ∃ bad : Finset K, ∀ t ∉ bad, ∀ u v : Fin 8, u ≠ 7 → v ≠ 7 → u ≠ v →
      pairDet u v (member t P) ≠ 0 := by
  classical
  choose S hS using exists_bad_pair hirr hMA hvars
  refine ⟨Finset.univ.biUnion S, fun t ht u v hu hv huv ↦ hS (u, v) t ?_ hu hv huv⟩
  exact fun h ↦ ht (Finset.mem_biUnion.mpr ⟨(u, v), mem_univ _, h⟩)

/-! ## §6. Transport through the common Möbius pullback `(t, 1, 1, 0)` -/

private theorem eval_eq_sum_squarefree' {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (y : Fin 8 → K) :
    MvPolynomial.eval y P =
      ∑ I : Finset (Fin 8), P.coeff (Multiaffine.squarefreeExponent I) * ∏ k ∈ I, y k := by
  classical
  have h1 : MvPolynomial.eval y P =
      ∑ m ∈ P.support, P.coeff m * ∏ k ∈ m.support, y k := by
    conv_lhs => rw [as_sum P, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [eval_monomial]
    congr 1
    rw [Finsupp.prod]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hle : m k ≤ 1 :=
      (degreeOf_eq_sup k P ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n k) hm).trans (hMA k)
    have hne : m k ≠ 0 := Finsupp.mem_support_iff.mp hk
    have h1' : m k = 1 := by omega
    rw [h1', pow_one]
  rw [h1]
  have hsub : P.support ⊆
      Finset.univ.image (fun I : Finset (Fin 8) ↦ Multiaffine.squarefreeExponent I) := by
    intro m hm
    refine Finset.mem_image.mpr ⟨m.support, Finset.mem_univ _, ?_⟩
    ext k
    simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply]
    by_cases hk : k ∈ m.support
    · have hle : m k ≤ 1 :=
        (degreeOf_eq_sup k P ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n k) hm).trans (hMA k)
      have hne : m k ≠ 0 := Finsupp.mem_support_iff.mp hk
      simp [hk]; omega
    · simp [hk, Finsupp.notMem_support_iff.mp hk]
  rw [Finset.sum_subset hsub (fun m _ hm ↦ by simp [MvPolynomial.notMem_support_iff.mp hm])]
  rw [Finset.sum_image (fun I _ J _ hIJ ↦ by
    ext k
    have hk := congrArg (fun f : Fin 8 →₀ ℕ ↦ f k) hIJ
    simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply] at hk
    by_cases hI : k ∈ I <;> by_cases hJ : k ∈ J <;> simp [hI, hJ] at hk ⊢)]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hsupp : (Multiaffine.squarefreeExponent I).support = I := by
    ext k; simp [Multiaffine.squarefreeExponent, Finsupp.mem_support_iff]
  rw [hsupp]

private theorem eval_cubePull_eq_mul' {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (μ : Fin 8 → K × K × K × K) (y : Fin 8 → K)
    (hden : ∀ k : Fin 8, mobDenVal (μ k) (y k) ≠ 0) :
    MvPolynomial.eval y (cubePull P μ) =
      (∏ k : Fin 8, mobDenVal (μ k) (y k)) * MvPolynomial.eval (fun k ↦ mobVal (μ k) (y k)) P := by
  rw [eval_cubePull, eval_eq_sum_squarefree' hMA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hprod_split : (∏ k : Fin 8, mobDenVal (μ k) (y k)) =
      (∏ k ∈ I, mobDenVal (μ k) (y k)) * (∏ k ∈ Iᶜ, mobDenVal (μ k) (y k)) :=
    (Finset.prod_mul_prod_compl I (fun k ↦ mobDenVal (μ k) (y k))).symm
  have hcancel : (∏ k ∈ I, mobDenVal (μ k) (y k)) * (∏ k ∈ I, mobVal (μ k) (y k)) =
      ∏ k ∈ I, ((μ k).1 * y k + (μ k).2.1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ mul_div_cancel₀ _ (hden k)
  rw [hprod_split]
  calc P.coeff (Multiaffine.squarefreeExponent I) *
        ((∏ k ∈ I, ((μ k).1 * y k + (μ k).2.1)) * (∏ k ∈ Iᶜ, ((μ k).2.2.1 * y k + (μ k).2.2.2)))
      = P.coeff (Multiaffine.squarefreeExponent I) *
          (((∏ k ∈ I, mobDenVal (μ k) (y k)) * (∏ k ∈ I, mobVal (μ k) (y k))) *
          (∏ k ∈ Iᶜ, mobDenVal (μ k) (y k))) := by rw [← hcancel]; rfl
    _ = (∏ k ∈ I, mobDenVal (μ k) (y k)) * (∏ k ∈ Iᶜ, mobDenVal (μ k) (y k)) *
          (P.coeff (Multiaffine.squarefreeExponent I) * (∏ k ∈ I, mobVal (μ k) (y k))) := by ring

/-- The common Möbius map `X ↦ t + 1/X`. -/
abbrev gT (t : K) : K × K × K × K := (t, 1, 1, 0)

private theorem mobDenVal_gT (t a : K) : mobDenVal (gT t) a = a := by
  simp [mobDenVal]

private theorem mobVal_gT_mul (t a : K) (ha : a ≠ 0) : a * mobVal (gT t) a = t * a + 1 := by
  simp only [mobVal, one_mul, add_zero]
  field_simp

/-- **`∂₇P'` pointwise**: at a point with nonzero coordinates off slot `7`,
`∂₇P'(y) = (∏_{k≠7} y_k)·(tA + B)(t + 1/y)`. -/
theorem eval_pderiv_seven_cubePull [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (t : K) (y : Fin 8 → K) (hy : ∀ k, k ≠ 7 → y k ≠ 0) :
    eval y (pderiv 7 (cubePull P fun _ ↦ gT t)) =
      (∏ k ∈ Finset.univ.erase 7, y k) * eval (fun k ↦ mobVal (gT t) (y k)) (member t P) := by
  classical
  obtain ⟨c', hc'⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  have hc'0 : c' ≠ 0 := fun h ↦ hc' (by simp [h])
  have hc'1 : c' ≠ 1 := fun h ↦ hc' (by simp [h])
  set P' := cubePull P fun _ ↦ gT t
  have hMA' : PolyMA P' := polyMA_cubePull P _
  set R := ∏ k ∈ Finset.univ.erase 7, y k
  set m : Fin 8 → K := fun k ↦ mobVal (gT t) (y k)
  have hval : ∀ c : K, c ≠ 0 → eval (update y 7 c) P' =
      R * (c * (eval m (pderiv 7 P) * mobVal (gT t) c) + c * eval m (evalVarZero 7 P)) := by
    intro c hc
    have hden : ∀ k : Fin 8, mobDenVal (gT t) (update y 7 c k) ≠ 0 := by
      intro k
      rw [mobDenVal_gT]
      by_cases hk : k = 7
      · subst hk; rw [update_self]; exact hc
      · rw [update_of_ne hk]; exact hy k hk
    rw [eval_cubePull_eq_mul' hMA _ _ hden]
    have hprod : (∏ k : Fin 8, mobDenVal (gT t) (update y 7 c k)) = c * R := by
      rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ 7)]
      simp only [mobDenVal_gT, update_self]
      congr 1
    have hfun : (fun k ↦ mobVal (gT t) (update y 7 c k)) = update m 7 (mobVal (gT t) c) := by
      funext k
      by_cases hk : k = 7
      · subst hk; simp
      · simp [update_of_ne hk, m]
    rw [hprod, hfun, eval_update_lin (hMA 7)]
    ring
  have h1 := hval 1 one_ne_zero
  have h2 := hval c' hc'0
  rw [eval_update_lin (hMA' 7)] at h1 h2
  have e1 := mobVal_gT_mul t 1 one_ne_zero
  have e2 := mobVal_gT_mul t c' hc'0
  have hsub : (c' - 1) * eval y (pderiv 7 P') =
      (c' - 1) * (R * eval m (member t P)) := by
    simp only [member, map_add, map_mul, eval_C]
    linear_combination h2 - h1 + R * eval m (pderiv 7 P) * e2 - R * eval m (pderiv 7 P) * e1
  exact mul_left_cancel₀ (sub_ne_zero.mpr hc'1) hsub

private theorem mobVal_gT_inv (t w : K) (hw : w ≠ t) : mobVal (gT t) (1 / (w - t)) = w := by
  have h : w - t ≠ 0 := sub_ne_zero.mpr hw
  simp only [mobVal, one_mul, add_zero]
  field_simp
  ring

/-- **Transport**: a nonzero pair determinant of the member `tA + B` gives a nonzero pair
determinant of `∂₇P'`, `P' = cubePull P (fun _ ↦ (t, 1, 1, 0))`. -/
theorem pairDet_pderiv_seven_cubePull_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) {u v : Fin 8} (hu7 : u ≠ 7) (hv7 : v ≠ 7) (huv : u ≠ v) (t : K)
    (hQ : pairDet u v (member t P) ≠ 0) :
    pairDet u v (pderiv 7 (cubePull P fun _ ↦ gT t)) ≠ 0 := by
  classical
  set Q := member t P
  have hQMA : PolyMA Q := polyMA_member hMA t
  set P' := cubePull P fun _ ↦ gT t
  have hA'MA : PolyMA (pderiv 7 P') := fun w ↦
    (degreeOf_pderiv_le_self 7 w P').trans (polyMA_cubePull P _ w)
  -- a good point `z` for `Δ_{uv}(Q)` avoiding the pole `t`
  have hprod0 : (∏ k : Fin 8, (X k - C t) : MvPolynomial (Fin 8) K) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ h0 ↦ by
      have := congrArg (MvPolynomial.eval (fun _ ↦ t + 1)) h0
      simp at this
  obtain ⟨z, hz⟩ : ∃ z : Fin 8 → K, eval z (pairDet u v Q * ∏ k : Fin 8, (X k - C t)) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact mul_ne_zero hQ hprod0 (MvPolynomial.funext fun z ↦ by rw [hall z, map_zero])
  rw [map_mul, map_prod] at hz
  have hz1 : eval z (pairDet u v Q) ≠ 0 := left_ne_zero_of_mul hz
  have hzt : ∀ k, z k ≠ t := fun k h ↦ by
    apply right_ne_zero_of_mul hz
    exact Finset.prod_eq_zero (mem_univ k) (by simp [h])
  set y : Fin 8 → K := fun k ↦ 1 / (z k - t)
  have hy0 : ∀ k, y k ≠ 0 := fun k ↦ one_div_ne_zero (sub_ne_zero.mpr (hzt k))
  have hmy : (fun k ↦ mobVal (gT t) (y k)) = z := funext fun k ↦ mobVal_gT_inv t (z k) (hzt k)
  obtain ⟨c', hc'⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  have hc'0 : c' ≠ 0 := fun h ↦ hc' (by simp [h])
  have hc'1 : c' ≠ 1 := fun h ↦ hc' (by simp [h])
  set R0 := ∏ k ∈ ((Finset.univ.erase 7).erase v).erase u, y k
  have hvmem : v ∈ Finset.univ.erase (7 : Fin 8) := Finset.mem_erase.mpr ⟨hv7, mem_univ v⟩
  have humem : u ∈ (Finset.univ.erase (7 : Fin 8)).erase v :=
    Finset.mem_erase.mpr ⟨huv, Finset.mem_erase.mpr ⟨hu7, mem_univ u⟩⟩
  have hR : ∀ a b : K, ∏ k ∈ Finset.univ.erase 7, update (update y u a) v b k = b * (a * R0) := by
    intro a b
    rw [← Finset.mul_prod_erase _ _ hvmem, ← Finset.mul_prod_erase _ _ humem, update_self,
      update_of_ne huv, update_self]
    congr 2
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hku : k ≠ u := Finset.ne_of_mem_erase hk
    have hkv : k ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    rw [update_of_ne hkv, update_of_ne hku]
  have hcorner : ∀ a b : K, a ≠ 0 → b ≠ 0 →
      eval (update (update y u a) v b) (pderiv 7 P') =
        b * (a * R0) * eval (update (update z u (mobVal (gT t) a)) v (mobVal (gT t) b)) Q := by
    intro a b ha hb
    have hy' : ∀ k, k ≠ 7 → update (update y u a) v b k ≠ 0 := by
      intro k _
      by_cases hkv : k = v
      · subst hkv; rw [update_self]; exact hb
      · rw [update_of_ne hkv]
        by_cases hku : k = u
        · subst hku; rw [update_self]; exact ha
        · rw [update_of_ne hku]; exact hy0 k
    rw [eval_pderiv_seven_cubePull hMA t _ hy', hR]
    have hfun : (fun k ↦ mobVal (gT t) (update (update y u a) v b k)) =
        update (update z u (mobVal (gT t) a)) v (mobVal (gT t) b) := by
      funext k
      by_cases hkv : k = v
      · subst hkv; simp
      · by_cases hku : k = u
        · subst hku; simp [update_of_ne huv]
        · simp only [update_of_ne hkv, update_of_ne hku]
          exact congrFun hmy k
    rw [hfun]
  have hcrossA := eval_pairDet_cross huv (hA'MA u) (hA'MA v) y 1 c' 1 c'
  have hcrossQ := eval_pairDet_cross huv (hQMA u) (hQMA v) z
    (mobVal (gT t) 1) (mobVal (gT t) c') (mobVal (gT t) 1) (mobVal (gT t) c')
  rw [hcorner 1 1 one_ne_zero one_ne_zero, hcorner c' c' hc'0 hc'0, hcorner c' 1 hc'0 one_ne_zero,
    hcorner 1 c' one_ne_zero hc'0] at hcrossA
  have hm : mobVal (gT t) c' - mobVal (gT t) 1 ≠ 0 := by
    have e1 := mobVal_gT_mul t 1 one_ne_zero
    have e2 := mobVal_gT_mul t c' hc'0
    intro h0
    have h1' : mobVal (gT t) 1 = t + 1 := by linear_combination e1
    have h2' : c' * (t + 1) = t * c' + 1 := by
      rw [← h1', ← sub_eq_zero.mp h0]; exact e2
    exact hc'1 (by linear_combination h2')
  have hkey : eval y (pairDet u v (pderiv 7 P')) * ((c' - 1) * (c' - 1)) =
      (R0 * R0 * c' * c') * (eval z (pairDet u v Q) *
        ((mobVal (gT t) c' - mobVal (gT t) 1) * (mobVal (gT t) c' - mobVal (gT t) 1))) := by
    rw [hcrossA, hcrossQ]; ring
  intro h0
  rw [h0, map_zero, zero_mul] at hkey
  have hR0 : R0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hy0 k
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hR0 hR0) hc'0) hc'0)
    (mul_ne_zero hz1 (mul_ne_zero hm hm))) hkey.symm

/-! ## §7. The normalisation: `NoE3Factor` and `NoE3All` at once -/

/-- **Generic common Möbius normalisation, strong form.** For an irreducible, full-support,
multi-affine, generically agreeing `P` over an infinite field there is `t` such that
`P' = cubePull P (fun _ ↦ (t, 1, 1, 0))` keeps all standing hypotheses and `O2TriRankLE2`, has no
factor of a split determinant dividing `∂₇P'` (`NoE3Factor`), and has every pair determinant of `∂₇P'`
nonzero (`NoE3All`; in particular E3 fails at every face). -/
theorem exists_commonMob_noE3All [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) :
    ∃ t : K, gdet (gT t) ≠ 0 ∧
      Irreducible (cubePull P fun _ ↦ gT t) ∧ PolyMA (cubePull P fun _ ↦ gT t) ∧
      (cubePull P fun _ ↦ gT t).vars = Finset.univ ∧
      GenericAgree (evalP (cubePull P fun _ ↦ gT t)) ∧
      (O2TriRankLE2 (cubePull P fun _ ↦ gT t) ↔ O2TriRankLE2 P) ∧
      NoE3Factor (cubePull P fun _ ↦ gT t) ∧ NoE3All (cubePull P fun _ ↦ gT t) := by
  classical
  obtain ⟨bad1, h1⟩ := exists_bad_commonMob_no_e3 hirr hMA hvars hGA
  obtain ⟨bad2, h2⟩ := exists_bad_pairDet_member hirr hMA hvars
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (bad1 ∪ bad2)
  obtain ⟨hg, hirr', hMA', hvars', hGA', hiff, hE3⟩ :=
    h1 t fun h ↦ ht (Finset.mem_union_left _ h)
  refine ⟨t, hg, hirr', hMA', hvars', hGA', hiff, hE3, fun u v hu hv huv ↦ ?_⟩
  exact pairDet_pderiv_seven_cubePull_ne_zero hMA hu hv huv t
    (h2 t (fun h ↦ ht (Finset.mem_union_right _ h)) u v hu hv huv)

end

end IntegrableSystems.CubeType.O2DirectPhase3
