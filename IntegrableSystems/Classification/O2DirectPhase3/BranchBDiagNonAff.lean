/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBDiagNonAffBase

/-!
# O2 Direct-Proof Phase 3 — `BranchBDiagNonAff`: Theorems 9.1 and 9.2 for all Möbius maps

Lane P17 (`docs/conjectures/o2-direct-phase3.md` §9.9). Over an algebraically closed field the
non-affine remainders of lane P12 are kernel-checked:

* `diagTripleNonAff : DiagTripleNonAffProp K` and `diagRootsNonAff : DiagRootsNonAffProp K`;
* hence `diagTripleOfDiagFactor : DiagTripleOfDiagFactorProp K` (**Theorem 9.1**) and
  `branchBDiagRoots : BranchBDiagRootsProp K` (**Theorem 9.2**), for `[IsAlgClosed K]`;
* `branchBProp_of_three`: `BranchBProp K` from `BranchBOneSlotProp K`, `BranchBDiagFactorProp K`
  and `BranchBDiagClosedProp K` (the last is unchanged: kernel-checked only for invertible Möbius
  roots).

Method: a non-affine `g` has a fixed point `c`; the common Möbius pullback `X ↦ c + 1/X`
(`cubePull P (fun _ ↦ gT c)`) keeps irreducibility, multi-affinity, full support and `GenericAgree`,
and conjugates `g` to the affine map `conjFix g c`. Graph divisibility of the split determinants is
invariant (`mobGraph_dvd_splitDet_conj_iff`), and root surfaces come back with root pairs of degree
`≤ 2` (`vanishOnDiagRoot_of_conj`).

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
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

/-! ## §1. The reversed quadratic and the transported root pair -/

/-- `X² f(1/X)` for `f` of degree `≤ 2`. -/
def rev2 (f : Polynomial K) : Polynomial K :=
  Polynomial.C (f.coeff 2) + Polynomial.C (f.coeff 1) * Polynomial.X +
    Polynomial.C (f.coeff 0) * Polynomial.X ^ 2

theorem eval_rev2 {f : Polynomial K} (hf : f.natDegree ≤ 2) {a : K} (ha : a ≠ 0) :
    (rev2 f).eval a = a ^ 2 * f.eval (1 / a) := by
  rw [Polynomial.eval_eq_sum_range' (p := f) (n := 3) (by omega)]
  simp only [rev2, Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, zero_add,
    pow_zero, pow_one, mul_one]
  field_simp
  ring

theorem natDegree_rev2_le (f : Polynomial K) : (rev2 f).natDegree ≤ 2 := by
  unfold rev2
  compute_degree

theorem eq_zero_of_rev2_eq_zero {f : Polynomial K} (hf : f.natDegree ≤ 2) (h : rev2 f = 0) :
    f = 0 := by
  have c0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) h
  have c1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) h
  have c2 := congrArg (fun p : Polynomial K ↦ p.coeff 2) h
  simp [rev2, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] at c0 c1 c2
  ext i
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 2 < i) with rfl | rfl | rfl | hi
  · simpa using c2
  · simpa using c1
  · simpa using c0
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (hf.trans_lt hi)]

theorem natDegree_comp_X_sub_C_le (p : Polynomial K) (c : K) :
    (p.comp (Polynomial.X - Polynomial.C c)).natDegree ≤ p.natDegree := by
  refine (Polynomial.natDegree_comp_le).trans ?_
  rw [Polynomial.natDegree_X_sub_C, mul_one]

theorem eq_zero_of_comp_X_sub_C [Infinite K] {p : Polynomial K} {c : K}
    (h : p.comp (Polynomial.X - Polynomial.C c) = 0) : p = 0 := by
  refine Polynomial.funext fun a ↦ ?_
  have := congrArg (Polynomial.eval (a + c)) h
  simpa using this

/-- The numerator of the transported root. -/
def conjRootN (c : K) (n' d' : Polynomial K) : Polynomial K :=
  (Polynomial.C c * rev2 n' + rev2 d').comp (Polynomial.X - Polynomial.C c)

/-- The denominator of the transported root. -/
def conjRootD (c : K) (n' : Polynomial K) : Polynomial K :=
  (rev2 n').comp (Polynomial.X - Polynomial.C c)

theorem conjRoot_natDegree (c : K) (n' d' : Polynomial K) :
    (conjRootN c n' d').natDegree ≤ 2 ∧ (conjRootD c n').natDegree ≤ 2 := by
  refine ⟨(natDegree_comp_X_sub_C_le _ c).trans ?_,
    (natDegree_comp_X_sub_C_le _ c).trans (natDegree_rev2_le _)⟩
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (natDegree_rev2_le _))
  exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_rev2_le _)

theorem conjRoot_ne [Infinite K] {c : K} {n' d' : Polynomial K} (hn : n'.natDegree ≤ 2)
    (hd : d'.natDegree ≤ 2) (h : ¬(n' = 0 ∧ d' = 0)) :
    ¬(conjRootN c n' d' = 0 ∧ conjRootD c n' = 0) := by
  rintro ⟨h1, h2⟩
  have hn0 : n' = 0 := eq_zero_of_rev2_eq_zero hn (eq_zero_of_comp_X_sub_C h2)
  have h1' := eq_zero_of_comp_X_sub_C h1
  rw [hn0] at h1'
  have : rev2 (0 : Polynomial K) = 0 := by simp [rev2]
  rw [this, mul_zero, zero_add] at h1'
  exact h ⟨hn0, eq_zero_of_rev2_eq_zero hd h1'⟩

private theorem eval_aeval_X (x : Fin 8 → K) (u : Fin 8) (n : Polynomial K) :
    MvPolynomial.eval x (Polynomial.aeval (X u : MvPolynomial (Fin 8) K) n) = n.eval (x u) := by
  induction n using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a _ => simp

/-! ## §2. Root surfaces come back -/

/-- **Transport of a root surface.** A root surface of `P' = cubePull P (fun _ ↦ (c,1,1,0))` on
the graph of the conjugate `conjFix g c` gives one of `P` on the graph of `g`. -/
theorem vanishOnDiagRoot_of_conj [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {c : K} (hc : MobFix g c) {u v : Fin 8} (huv : u ≠ v)
    {n' d' : Polynomial K} (hn : n'.natDegree ≤ 2) (hd : d'.natDegree ≤ 2)
    (h : VanishOnDiagRoot (cubePull P fun _ ↦ gT c) (conjFix g c) u v n' d') :
    VanishOnDiagRoot P g u v (conjRootN c n' d') (conjRootD c n') := by
  classical
  set Q : MvPolynomial (Fin 8) K :=
    pderiv 7 P * Polynomial.aeval (X u : MvPolynomial (Fin 8) K) (conjRootN c n' d') +
      evalVarZero 7 P * Polynomial.aeval (X u : MvPolynomial (Fin 8) K) (conjRootD c n')
  have hQ : mobGraph g u v ∣ Q := by
    refine mobGraph_dvd_of_eval hg huv {c} ?_
    intro x hF _ hrel
    have hxc0 : ∀ k, k ≠ v → x k ≠ c := fun k hk h0 ↦ hF k hk (by simp [h0])
    have hxv : x v ≠ c := graph_ne_fix hg hc (hxc0 u huv) hrel
    have hxc : ∀ k, x k ≠ c := fun k ↦ by
      by_cases hk : k = v
      · subst hk; exact hxv
      · exact hxc0 k hk
    set y : Fin 8 → K := fun k ↦ 1 / (x k - c)
    have hy : ∀ k, y k ≠ 0 := fun k ↦ one_div_ne_zero (sub_ne_zero.mpr (hxc k))
    have hmy : (fun k ↦ mobVal (gT c) (y k)) = x := funext fun k ↦ mobVal_gT_inv' c _ (hxc k)
    have hyu : mobVal (gT c) (y u) = x u := mobVal_gT_inv' c _ (hxc u)
    have hyv : mobVal (gT c) (y v) = x v := mobVal_gT_inv' c _ (hxc v)
    have hyu' : y u = 1 / (x u - c) := rfl
    clear_value y
    have hgr := mobGraph_conj_eval hc (hy u) (hy v)
    rw [hyu, hyv] at hgr
    have hrel' : ((conjFix g c).2.2.1 * y u + (conjFix g c).2.2.2) * y v =
        (conjFix g c).1 * y u + (conjFix g c).2.1 := by
      linear_combination hgr - y u * y v * hrel
    have key := h y (y u) rfl hrel'
    obtain ⟨hA, hB⟩ := eval_seven_cubePull_gT hMA c y (fun k _ ↦ hy k)
    rw [hA, hB, hmy] at key
    have hR : (∏ k ∈ univ.erase 7, y k) ≠ 0 := prod_ne_zero_iff.mpr fun k _ ↦ hy k
    have key' : (c * MvPolynomial.eval x (pderiv 7 P) + MvPolynomial.eval x (evalVarZero 7 P)) *
        n'.eval (y u) + MvPolynomial.eval x (pderiv 7 P) * d'.eval (y u) = 0 := by
      have : (∏ k ∈ univ.erase 7, y k) * ((c * MvPolynomial.eval x (pderiv 7 P) +
          MvPolynomial.eval x (evalVarZero 7 P)) * n'.eval (y u) +
            MvPolynomial.eval x (pderiv 7 P) * d'.eval (y u)) = 0 := by
        linear_combination key
      exact (mul_eq_zero.mp this).resolve_left hR
    have hxu : x u - c ≠ 0 := sub_ne_zero.mpr (hxc u)
    have hinv : 1 / (x u - c) = y u := hyu'.symm
    have eN : (conjRootN c n' d').eval (x u) =
        (x u - c) ^ 2 * (c * n'.eval (y u) + d'.eval (y u)) := by
      simp only [conjRootN, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      rw [eval_rev2 hn hxu, eval_rev2 hd hxu, hinv]; ring
    have eD : (conjRootD c n').eval (x u) = (x u - c) ^ 2 * n'.eval (y u) := by
      simp only [conjRootD, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      rw [eval_rev2 hn hxu, hinv]
    simp only [Q, map_add, map_mul, eval_aeval_X, eN, eD]
    linear_combination (x u - c) ^ 2 * key'
  intro x a hu hv
  obtain ⟨M, hM⟩ := hQ
  have h0 := congrArg (MvPolynomial.eval x) hM
  have hz : MvPolynomial.eval x (mobGraph g u v) = 0 := by
    simp only [mobGraph, map_sub, map_add, map_mul, eval_C, eval_X, hu]
    linear_combination hv
  simp only [Q, map_add, map_mul, eval_aeval_X, hz, zero_mul, hu] at h0
  exact h0

/-! ## §3. The pulled-back rule -/

private theorem gdet_gT (c : K) : gdet (gT c) ≠ 0 := by simp [gdet]

private theorem conjFix_affine (g : K × K × K × K) (c : K) : (conjFix g c).2.2.1 = 0 := rfl

/-- From the rho lemmas (affine slice form) to a root surface on an affine graph. -/
private theorem vanish_of_affine {P : MvPolynomial (Fin 8) K} {g : K × K × K × K}
    (hg : gdet g ≠ 0) (hr : g.2.2.1 = 0) {u v : Fin 8} {n d : Polynomial K}
    (e : ∀ x : Fin 8 → K, x v = g.1 / g.2.2.2 * x u + g.2.1 / g.2.2.2 →
      MvPolynomial.eval x (pderiv 7 P) * n.eval (x u) +
        MvPolynomial.eval x (evalVarZero 7 P) * d.eval (x u) = 0) :
    VanishOnDiagRoot P g u v n d := by
  intro x a hu hv
  subst hu
  exact e x (affine_graph_val hg hr hv)

/-! ## §4. The two non-affine Props -/

/-- **Theorem 9.2 for non-affine maps** (kernel-checked over an algebraically closed field). -/
theorem diagRootsNonAff [IsAlgClosed K] : DiagRootsNonAffProp K := by
  intro P hirr hMA hvars hGA g hg hr h4 h5 h6
  obtain ⟨c, hc⟩ := exists_mobFix hr
  set P' := cubePull P fun _ ↦ gT c
  have hμ : ∀ _ : Fin 8, gdet (gT c) ≠ 0 := fun _ ↦ gdet_gT c
  have hirr' : Irreducible P' := irreducible_cubePull_of_det_ne_zero hirr hMA hvars hμ
  have hMA' : PolyMA P' := polyMA_cubePull P _
  have hvars' : P'.vars = Finset.univ := vars_cubePull_of_det_ne_zero hirr hMA hvars hμ
  have hGA' : GenericAgree (evalP P') :=
    genericAgree_cubePull_const_of_irrFull hirr hMA hvars hGA (gdet_gT c)
  set g' := conjFix g c
  have hg' : gdet g' ≠ 0 := by rw [gdet_conjFix hc]; exact hg
  have hr' : g'.2.2.1 = 0 := conjFix_affine g c
  have hl : g'.1 / g'.2.2.2 ≠ 0 :=
    div_ne_zero (affine_p_ne_zero hg' hr') (affine_s_ne_zero hg' hr')
  have h4' := (mobGraph_dvd_splitDet_conj_iff hMA hg hc (by decide) (by decide)).mp h4
  have h5' := (mobGraph_dvd_splitDet_conj_iff hMA hg hc (by decide) (by decide)).mp h5
  have h6' := (mobGraph_dvd_splitDet_conj_iff hMA hg hc (by decide) (by decide)).mp h6
  rw [mobGraph_dvd_iff_bdSl hg' hr' (by decide)] at h4' h5' h6'
  obtain ⟨n₄, d₄, hnd4, hn4, hd4, e4⟩ := rho4_root hirr' hvars' hMA' hGA' hl h4'
  obtain ⟨n₅, d₅, hnd5, hn5, hd5, e5⟩ := rho5_root hirr' hvars' hMA' hGA' hl h5'
  obtain ⟨n₆, d₆, hnd6, hn6, hd6, e6⟩ := rho6_root hirr' hvars' hMA' hGA' hl h6'
  have v4 := vanishOnDiagRoot_of_conj hMA hg hc (by decide) hn4 hd4
    (vanish_of_affine hg' hr' (u := 1) (v := 2) e4)
  have v5 := vanishOnDiagRoot_of_conj hMA hg hc (by decide) hn5 hd5
    (vanish_of_affine hg' hr' (u := 1) (v := 3) e5)
  have v6 := vanishOnDiagRoot_of_conj hMA hg hc (by decide) hn6 hd6
    (vanish_of_affine hg' hr' (u := 2) (v := 3) e6)
  obtain ⟨a4, b4⟩ := conjRoot_natDegree c n₄ d₄
  obtain ⟨a5, b5⟩ := conjRoot_natDegree c n₅ d₅
  obtain ⟨a6, b6⟩ := conjRoot_natDegree c n₆ d₆
  exact ⟨g, _, _, _, _, _, _, hg, conjRoot_ne hn4 hd4 hnd4, conjRoot_ne hn5 hd5 hnd5,
    conjRoot_ne hn6 hd6 hnd6, a4, b4, a5, b5, a6, b6, v4, v5, v6⟩

/-- **Theorem 9.1 for non-affine maps** (kernel-checked over an algebraically closed field). -/
theorem diagTripleNonAff [IsAlgClosed K] : DiagTripleNonAffProp K := by
  intro P hirr hMA hvars hGA g hg hr hd
  obtain ⟨c, hc⟩ := exists_mobFix hr
  set P' := cubePull P fun _ ↦ gT c
  have hμ : ∀ _ : Fin 8, gdet (gT c) ≠ 0 := fun _ ↦ gdet_gT c
  have hirr' : Irreducible P' := irreducible_cubePull_of_det_ne_zero hirr hMA hvars hμ
  have hMA' : PolyMA P' := polyMA_cubePull P _
  have hvars' : P'.vars = Finset.univ := vars_cubePull_of_det_ne_zero hirr hMA hvars hμ
  have hGA' : GenericAgree (evalP P') :=
    genericAgree_cubePull_const_of_irrFull hirr hMA hvars hGA (gdet_gT c)
  set g' := conjFix g c
  have hg' : gdet g' ≠ 0 := by rw [gdet_conjFix hc]; exact hg
  have hr' : g'.2.2.1 = 0 := conjFix_affine g c
  have T : ∀ u v j : Fin 8, u ≠ v → j ≠ 7 →
      (mobGraph g u v ∣ splitDet P j ↔ mobGraph g' u v ∣ splitDet P' j) :=
    fun u v j huv hj ↦ mobGraph_dvd_splitDet_conj_iff hMA hg hc huv hj
  have hd' : mobGraph g' 1 2 ∣ splitDet P' 4 ∨ mobGraph g' 1 3 ∣ splitDet P' 5 ∨
      mobGraph g' 2 3 ∣ splitDet P' 6 ∨ mobGraph g' 5 6 ∣ splitDet P' 4 ∨
      mobGraph g' 4 6 ∣ splitDet P' 5 ∨ mobGraph g' 4 5 ∣ splitDet P' 6 := by
    rcases hd with h | h | h | h | h | h
    · exact Or.inl ((T 1 2 4 (by decide) (by decide)).mp h)
    · exact Or.inr (Or.inl ((T 1 3 5 (by decide) (by decide)).mp h))
    · exact Or.inr (Or.inr (Or.inl ((T 2 3 6 (by decide) (by decide)).mp h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((T 5 6 4 (by decide) (by decide)).mp h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((T 4 6 5 (by decide) (by decide)).mp h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((T 4 5 6 (by decide) (by decide)).mp h)))))
  obtain ⟨h4, h5, h6⟩ := diag_transfer_affine hirr' hvars' hMA' hGA' hg' hr' hd'
  exact ⟨g, hg, (T 1 2 4 (by decide) (by decide)).mpr h4, (T 1 3 5 (by decide) (by decide)).mpr h5,
    (T 2 3 6 (by decide) (by decide)).mpr h6⟩

/-- **Theorem 9.1** (kernel-checked, `K` algebraically closed): a diagonal factor of an
irreducible, multi-affine, full-support, generically agreeing rule gives a diagonal triple. -/
theorem diagTripleOfDiagFactor [IsAlgClosed K] : DiagTripleOfDiagFactorProp K :=
  diagTripleOfDiagFactor_of_nonAff diagTripleNonAff

/-- **Theorem 9.2** (kernel-checked, `K` algebraically closed): a diagonal triple of an
irreducible, multi-affine, full-support, generically agreeing rule gives three root surfaces. -/
theorem branchBDiagRoots [IsAlgClosed K] : BranchBDiagRootsProp K :=
  branchBDiagRoots_of_nonAff diagRootsNonAff


/-- **Branch B from three parts** (`K` algebraically closed, `2 ≠ 0`): with Theorems 9.1 and 9.2
discharged, `BranchBProp K` follows from `BranchBOneSlotProp K`, `BranchBDiagFactorProp K` and
`BranchBDiagClosedProp K`. -/
theorem branchBProp_of_three [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (h1 : BranchBOneSlotProp K)
    (hF : BranchBDiagFactorProp K) (hC : BranchBDiagClosedProp K) : BranchBProp K :=
  branchBProp_of_parts h2 h1 hF diagTripleOfDiagFactor branchBDiagRoots hC

end

end IntegrableSystems.CubeType.O2DirectPhase3
