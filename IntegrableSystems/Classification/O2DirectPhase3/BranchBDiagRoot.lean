/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBDiagPi

/-!
# O2 Direct-Proof Phase 3 — `BranchBDiagRoot`: tools for root rigidity on affine diagonals

Lane P12 (`docs/conjectures/o2-direct-phase3.md` §9.3, Theorem 9.2). On the slice `x_v = g(x_u)`
two lower faces are degenerate with the same root `ρ`; the root is handled as a pair `(N, D)` of
polynomials in the cube slots, parallel on the slice to `(B, A)`:

* `RCross.replace1`: replace one lower pair by a parallel one;
* `bd_cross2`: (★) on the slice with two degenerate faces carrying `(-N, D)`;
* `bdSl_split`, `degreeOf_bdSl_le`, `degreeOf_bdSl_u_le`, `vars_bdSl_sub`: the slice of a
  multi-affine polynomial;
* `bd_aff_mob`: the slice coordinate `l x_{cu} + m` is a Möbius chain member;
* `exists_univariate`: a pair in one slot becomes a pair of one-variable polynomials.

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

/-! ## §1. Replacing one or two lower pairs -/

theorem RCross.replace1 {P : MvPolynomial (Fin 8) K} {ξ : Fin 11 → MvPolynomial (Fin 11) K}
    {ρn ρd : Fin 4 → MvPolynomial (Fin 11) K} (h : RCross P ξ ρn ρd) (ℓ : Fin 4)
    {n d : MvPolynomial (Fin 11) K} (hN : ¬(ρn ℓ = 0 ∧ ρd ℓ = 0)) (hnd : ¬(n = 0 ∧ d = 0))
    (hpar : ρn ℓ * d = n * ρd ℓ) : RCross P ξ (update ρn ℓ n) (update ρd ℓ d) := by
  obtain ⟨lp, mp, hl, hm, e4, e5⟩ := par_scalars hN hnd hpar
  refine h.replace (update (fun _ ↦ 1) ℓ lp) (update (fun _ ↦ 1) ℓ mp) ?_ ?_ ?_
  · intro ℓ'; by_cases h' : ℓ' = ℓ
    · subst h'; simpa using hm
    · simp [update_of_ne h']
  · intro ℓ'; by_cases h' : ℓ' = ℓ
    · subst h'; simpa using e4
    · simp [update_of_ne h']
  · intro ℓ'; by_cases h' : ℓ' = ℓ
    · subst h'; simpa using e5
    · simp [update_of_ne h']

/-- (★) on the slice, generic lower pairs. -/
theorem rCross_slice0 [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) (cu cv : Fin 11) (l m : K) :
    RCross P (bdXi cu cv l m) (bdRn P cu cv l m) (bdRd P cu cv l m) := by
  have h0 := (rCross_of_genericAgree hMA hGA).map (aeval (bdXi cu cv l m))
  have e1 : (aeval (bdXi cu cv l m) : MvPolynomial (Fin 11) K →ₐ[K] _) ∘ X = bdXi cu cv l m :=
    funext fun c ↦ by simp
  have e2 : (aeval (bdXi cu cv l m) : MvPolynomial (Fin 11) K →ₐ[K] _) ∘
      (fun ℓ ↦ -lowerB (evalP P) ℓ) = bdRn P cu cv l m :=
    funext fun ℓ ↦ by
      simp only [comp_apply, bdRn]; rw [lowerB_eq_rename hMA, map_neg, aeval_rename]
  have e3 : (aeval (bdXi cu cv l m) : MvPolynomial (Fin 11) K →ₐ[K] _) ∘
      (fun ℓ ↦ lowerA (evalP P) ℓ) = bdRd P cu cv l m :=
    funext fun ℓ ↦ by
      simp only [comp_apply, bdRd]; rw [lowerA_eq_rename hMA, aeval_rename]
  rw [e1, e2, e3] at h0
  exact h0

/-! ## §2. The slice of a multi-affine polynomial -/

theorem bdSl_of_notMem {u v : Fin 8} {l m : K} {Q : MvPolynomial (Fin 8) K} (hQ : v ∉ Q.vars) :
    bdSl u v l m Q = Q := by
  rw [bdSl]
  conv_rhs => rw [← aeval_X_left_apply Q]
  exact aeval_congr_vars fun w hw ↦ update_of_ne (fun (e : w = v) ↦ hQ (e ▸ hw)) _ _

theorem bdSl_split {u v : Fin 8} (l m : K) {Q : MvPolynomial (Fin 8) K} (hQ : Q.degreeOf v ≤ 1) :
    bdSl u v l m Q = (C l * X u + C m) * pderiv v Q + evalVarZero v Q := by
  conv_lhs => rw [eq_pderiv_mul_X_add_of_deg_le_one hQ]
  rw [map_add, map_mul, bdSl_of_notMem (notMem_vars_pderiv_of_deg_le_one hQ),
    bdSl_of_notMem (notMem_vars_evalVarZero v Q), bdSl, aeval_X, update_self]
  ring

private theorem degreeOf_affX_le (u w : Fin 8) (l m : K) :
    (C l * X u + C m : MvPolynomial (Fin 8) K).degreeOf w ≤ if w = u then 1 else 0 := by
  refine (degreeOf_add_le w _ _).trans ?_
  rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
  refine (degreeOf_C_mul_le _ w l).trans ?_
  rw [degreeOf_X]

theorem degreeOf_bdSl_le {u v w : Fin 8} (hwu : w ≠ u) (l m : K) {Q : MvPolynomial (Fin 8) K}
    (hQ : Q.degreeOf v ≤ 1) : (bdSl u v l m Q).degreeOf w ≤ Q.degreeOf w := by
  rw [bdSl_split l m hQ]
  refine (degreeOf_add_le w _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_mul_le w _ _).trans ?_
    have h1 := degreeOf_affX_le u w l m
    rw [if_neg hwu] at h1
    have h2 := degreeOf_pderiv_le_self v w Q
    omega
  · rw [evalVarZero_eq_evalSetZero]; exact degreeOf_evalSetZero_le _ _ _

theorem degreeOf_bdSl_u_le {u v : Fin 8} (huv : u ≠ v) (l m : K) {Q : MvPolynomial (Fin 8) K}
    (hQv : Q.degreeOf v ≤ 1) (hQu : Q.degreeOf u ≤ 1) : (bdSl u v l m Q).degreeOf u ≤ 2 := by
  rw [bdSl_split l m hQv]
  refine (degreeOf_add_le u _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_mul_le u _ _).trans ?_
    have h1 := degreeOf_affX_le u u l m
    rw [if_pos rfl] at h1
    have h2 := (degreeOf_pderiv_le_self v u Q).trans hQu
    omega
  · rw [evalVarZero_eq_evalSetZero]; exact (degreeOf_evalSetZero_le _ _ _).trans (hQu.trans (by omega))

theorem vars_bdSl_sub {u v : Fin 8} (huv : u ≠ v) (l m : K) {Q : MvPolynomial (Fin 8) K}
    {W : Finset (Fin 8)} (hQ : Q.vars ⊆ W) (hu : u ∈ W) :
    (bdSl u v l m Q).vars ⊆ W.erase v := by
  rw [bdSl]
  refine vars_aeval_sub fun k hk ↦ ?_
  by_cases hkv : k = v
  · subst hkv; rw [update_self]
    intro w hw
    rcases Finset.mem_union.mp (vars_add_subset _ _ hw) with h | h
    · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
      · rw [vars_C] at h'; simp at h'
      · rw [vars_X, Finset.mem_singleton] at h'; subst h'; exact Finset.mem_erase.mpr ⟨huv, hu⟩
    · rw [vars_C] at h; simp at h
  · rw [update_of_ne hkv, vars_X]
    exact Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hkv, hQ hk⟩)

/-! ## §3. Chain members -/

theorem bd_aff_mob {cu cv : Fin 11} {l : K} (hl : l ≠ 0) (m : K) :
    RMob cu (bdXi cu cv l m cv) (1 : MvPolynomial (Fin 11) K) := by
  rw [bdXi, update_self]
  exact ⟨C l, C m, 0, 1, rFree_of_vars (vars_C.trans_subset (Finset.empty_subset ∅))
    (Finset.notMem_empty _), rFree_of_vars (vars_C.trans_subset (Finset.empty_subset ∅))
    (Finset.notMem_empty _), rFree_zero _, rFree_one _, by simpa using hl, rfl, by ring⟩

/-! ## §4. One-variable pairs -/

/-- A polynomial in the single slot `u` is a one-variable polynomial of the same degree. -/
theorem exists_univariate {N : MvPolynomial (Fin 8) K} {u : Fin 8} (hN : N.vars ⊆ {u}) :
    ∃ n : Polynomial K, n.natDegree ≤ N.degreeOf u ∧
      ∀ x : Fin 8 → K, Polynomial.eval (x u) n = MvPolynomial.eval x N := by
  classical
  refine ⟨aeval (fun _ ↦ Polynomial.X) N, ?_, fun x ↦ ?_⟩
  · rw [aeval_def, eval₂_eq]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun mo hmo ↦ ?_
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.algebraMap_eq, Polynomial.natDegree_C, zero_add]
    have hprod : ∏ i ∈ mo.support, (Polynomial.X : Polynomial K) ^ mo i =
        Polynomial.X ^ mo u := by
      rw [Finset.prod_eq_single u]
      · intro i hi hiu
        exfalso
        have : i ∈ N.vars := by
          rw [mem_vars_iff_mem_support]; exact ⟨mo, hmo, hi⟩
        exact hiu (Finset.mem_singleton.mp (hN this))
      · intro hu; rw [Finsupp.notMem_support_iff.mp hu, pow_zero]
    rw [hprod, Polynomial.natDegree_X_pow]
    exact monomial_le_degreeOf u hmo
  · rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval]
    simp only [Polynomial.coe_aeval_eq_eval, Polynomial.eval_X]
    rw [← coe_aeval_eq_eval]
    exact aeval_congr_vars fun i hi ↦ by rw [Finset.mem_singleton.mp (hN hi)]

/-! ## §5. (★) with two degenerate faces carrying the same root -/

/-- **(★) on the slice with two degenerate faces** `ℓ₁, ℓ₂` (same slots `u, v`), both carrying the
root pair `(-N, D)` (any nonzero pair parallel on the slice to `(B, A)`). -/
theorem bd_cross2 [Infinite K] {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) (hMA : PolyMA P) (hGA : GenericAgree (evalP P))
    {cu cv : Fin 11} (l m : K) {ℓ₁ ℓ₂ : Fin 4} (h12 : ℓ₁ ≠ ℓ₂) {u v : Fin 8}
    (hu₁ : faceMap ℓ₁ u = cu) (hv₁ : faceMap ℓ₁ v = cv) (hf₁ : ∀ k, k ≠ v → faceMap ℓ₁ k ≠ cv)
    (hu₂ : faceMap ℓ₂ u = cu) (hv₂ : faceMap ℓ₂ v = cv) (hf₂ : ∀ k, k ≠ v → faceMap ℓ₂ k ≠ cv)
    (huv : u ≠ v) {N D : MvPolynomial (Fin 8) K} (hND : ¬(N = 0 ∧ D = 0))
    (hpar : bdSl u v l m (evalVarZero 7 P) * D = N * bdSl u v l m (pderiv 7 P)) :
    RCross P (bdXi cu cv l m)
      (update (update (bdRn P cu cv l m) ℓ₁ (-rename (faceMap ℓ₁) N)) ℓ₂ (-rename (faceMap ℓ₂) N))
      (update (update (bdRd P cu cv l m) ℓ₁ (rename (faceMap ℓ₁) D)) ℓ₂
        (rename (faceMap ℓ₂) D)) := by
  have key : ∀ ℓ : Fin 4, faceMap ℓ u = cu → faceMap ℓ v = cv → (∀ k, k ≠ v → faceMap ℓ k ≠ cv) →
      ¬(bdRn P cu cv l m ℓ = 0 ∧ bdRd P cu cv l m ℓ = 0) ∧
      ¬(-rename (faceMap ℓ) N = 0 ∧ rename (faceMap ℓ) D = 0) ∧
      bdRn P cu cv l m ℓ * rename (faceMap ℓ) D = -rename (faceMap ℓ) N * bdRd P cu cv l m ℓ := by
    intro ℓ hu hv hf
    have hF := aeval_bdXi_face_deg (K := K) l m hu hv hf
    have hinj := faceMap_injective ℓ
    refine ⟨?_, pair_rename_ne hinj hND, ?_⟩
    · rintro ⟨h1, h2⟩
      simp only [bdRn, bdRd, neg_eq_zero, hF] at h1 h2
      have e1 : bdSl u v l m (evalVarZero 7 P) = 0 := rename_injective _ hinj (by rw [h1, map_zero])
      have e2 : bdSl u v l m (pderiv 7 P) = 0 := rename_injective _ hinj (by rw [h2, map_zero])
      apply bdSl_ne_zero hirr hvars huv l m (P := P)
      rw [eq_pderiv_mul_X_add_of_deg_le_one (hMA 7), map_add, map_mul, e1, e2]; ring
    · have e := congrArg (rename (faceMap ℓ)) hpar
      simp only [map_mul] at e
      simp only [bdRn, bdRd, hF]
      linear_combination -e
  obtain ⟨a1, b1, c1⟩ := key ℓ₁ hu₁ hv₁ hf₁
  obtain ⟨a2, b2, c2⟩ := key ℓ₂ hu₂ hv₂ hf₂
  have h1 := (rCross_slice0 hMA hGA cu cv l m (P := P)).replace1 ℓ₁ a1 b1 c1
  refine h1.replace1 ℓ₂ ?_ b2 ?_
  · rw [update_of_ne h12.symm, update_of_ne h12.symm]; exact a2
  · rw [update_of_ne h12.symm, update_of_ne h12.symm]; exact c2

/-- The variable table with two degenerate faces carrying a root in the slots `W`. -/
def bdV2 (cu cv : Fin 11) (ℓ₁ ℓ₂ : Fin 4) (W : Finset (Fin 8)) : Fin 4 → Fin 8 → Finset (Fin 11) :=
  rrUV (fun c ↦ {bdTau cu cv c})
    (update (update (fun ℓ ↦ bdS7.image (bdTau cu cv ∘ faceMap ℓ)) ℓ₁ (W.image (faceMap ℓ₁))) ℓ₂
      (W.image (faceMap ℓ₂)))

theorem bd_tab2 {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (cu cv : Fin 11) (l m : K)
    (ℓ₁ ℓ₂ : Fin 4) {N D : MvPolynomial (Fin 8) K} {W : Finset (Fin 8)} (hN : N.vars ⊆ W)
    (hD : D.vars ⊆ W) (i : Fin 4) (j : Fin 8) :
    (rrUN (bdXi cu cv l m) (update (update (bdRn P cu cv l m) ℓ₁ (-rename (faceMap ℓ₁) N)) ℓ₂
        (-rename (faceMap ℓ₂) N)) 0 i j).vars ⊆ bdV2 cu cv ℓ₁ ℓ₂ W i j ∧
      (rrUD (update (update (bdRd P cu cv l m) ℓ₁ (rename (faceMap ℓ₁) D)) ℓ₂
        (rename (faceMap ℓ₂) D)) 1 i j).vars ⊆ bdV2 cu cv ℓ₁ ℓ₂ W i j := by
  refine rr_tab (vars_bdXi cu cv l m) (fun ℓ ↦ ?_) (fun ℓ ↦ ?_) i j
  · by_cases h2 : ℓ = ℓ₂
    · subst h2; rw [update_self, update_self]; exact vars_neg_rename_sub hN subset_rfl
    · rw [update_of_ne h2, update_of_ne h2]
      by_cases h1 : ℓ = ℓ₁
      · subst h1; rw [update_self, update_self]; exact vars_neg_rename_sub hN subset_rfl
      · rw [update_of_ne h1, update_of_ne h1, bdRn, vars_neg]
        exact vars_aeval_bdXi_face cu cv l m _ (vars_face_B P)
  · by_cases h2 : ℓ = ℓ₂
    · subst h2; rw [update_self, update_self]; exact vars_rename_sub' hD subset_rfl
    · rw [update_of_ne h2, update_of_ne h2]
      by_cases h1 : ℓ = ℓ₁
      · subst h1; rw [update_self, update_self]; exact vars_rename_sub' hD subset_rfl
      · rw [update_of_ne h1, update_of_ne h1, bdRd]
        exact vars_aeval_bdXi_face cu cv l m _ (vars_face_A hMA)

/-- **The initial root pair** of a degenerate slice: `(bdSl b, bdSl a)` from Lemma 9.0, free of
`X_v, X_j, X₇`, of degree `≤ 1` in the slots other than `u` and `≤ 2` in `u`. -/
theorem bd_root_init {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) (hMA : PolyMA P) {u v j : Fin 8} (huv : u ≠ v) (hju : j ≠ u)
    (hjv : j ≠ v) (hj7 : j ≠ 7) (hv7 : v ≠ 7) (hu7 : u ≠ 7) (l m : K)
    (hD : bdSl u v l m (splitDet P j) = 0) :
    ∃ N D : MvPolynomial (Fin 8) K, ¬(N = 0 ∧ D = 0) ∧
      N.vars ⊆ ((Finset.univ.erase 7).erase j).erase v ∧
      D.vars ⊆ ((Finset.univ.erase 7).erase j).erase v ∧
      (∀ w, w ≠ u → N.degreeOf w ≤ 1 ∧ D.degreeOf w ≤ 1) ∧
      N.degreeOf u ≤ 2 ∧ D.degreeOf u ≤ 2 ∧
      bdSl u v l m (evalVarZero 7 P) * D = N * bdSl u v l m (pderiv 7 P) := by
  obtain ⟨b, a, hbMA, haMA, hb, ha, hne, hpar⟩ :=
    bd_root_choice hirr hvars hMA huv hju hjv hj7 hv7 l m hD
  have hu : u ∈ (Finset.univ.erase 7).erase j :=
    Finset.mem_erase.mpr ⟨hju.symm, Finset.mem_erase.mpr ⟨hu7, Finset.mem_univ _⟩⟩
  refine ⟨bdSl u v l m b, bdSl u v l m a, hne, vars_bdSl_sub huv l m hb hu,
    vars_bdSl_sub huv l m ha hu, fun w hw ↦ ⟨(degreeOf_bdSl_le hw l m (hbMA v)).trans (hbMA w),
      (degreeOf_bdSl_le hw l m (haMA v)).trans (haMA w)⟩,
    degreeOf_bdSl_u_le huv l m (hbMA v) (hbMA u), degreeOf_bdSl_u_le huv l m (haMA v) (haMA u), ?_⟩
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at hpar
  exact hpar

/-- On the diagonal `x_v = l x_u + m` the slice does not change values. -/
theorem eval_bdSl_of {u v : Fin 8} (huv : u ≠ v) {l m : K} {x : Fin 8 → K}
    (hx : x v = l * x u + m) (Q : MvPolynomial (Fin 8) K) :
    MvPolynomial.eval x (bdSl u v l m Q) = MvPolynomial.eval x Q := by
  rw [bdSl, aeval_eq_bind₁]
  show eval₂Hom (RingHom.id K) x _ = eval₂Hom (RingHom.id K) x Q
  rw [eval₂Hom_bind₁]
  congr 2
  funext i
  by_cases hi : i = v
  · subst hi; simp [update_self, hx]
  · simp [update_of_ne hi]

end

end IntegrableSystems.CubeType.O2DirectPhase3
