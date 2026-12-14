module

public import IntegrableSystems.Classification.O2DirectPhase3.W2BlowupBranchAlg

/-!
# Phase 3 (`W2BlowupBranch`): root rigidity ⇒ Case J or parity rank ≤ 2 (Theorem B)

Lane P5o (`docs/conjectures/o2-direct-phase3.md` §5.3; informal proof in the round
`docs/research/rounds/o2-w2-root-rigidity-20261128`, draft 2).

For multi-affine `P ∈ W₂`, irreducible and of full support, with rigid diagonal roots
(`W2RootRigid P`), we prove `IsW2CaseJ P ∨ ParityRankLE2 P` (`w2_caseJ_or_parity_of_rootRigid`).
Hence `W2RootRigidity K → W2NonCaseJClosure K` (`w2NonCaseJClosure_of_rootRigidity`).

Each root `i` is of type D (its own-slot Wronskian is nonzero) or of type N.
* all type D: Case J (`w2_caseJ_of_allD`);
* all type N: the eight coefficients `C_k` span a space of dimension `≤ 2` (`quad_triple_span`),
  hence `ParityRankLE2 P` (`parityRankLE2_of_span`);
* mixed types: contradiction (`w2_mixed_contra_D`, `w2_mixed_contra_N`).

The remaining input, `W2RootRigidity K` (Theorem A, 4-cube slices), is NOT proved here.

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist CornerReversal ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. Multi-affine bookkeeping -/

/-- Multi-affine with variables in `S`. -/
def PMV (S : Finset (Fin 8)) (p : MvPolynomial (Fin 8) K) : Prop := PolyMA p ∧ p.vars ⊆ S

theorem PMV.add {S : Finset (Fin 8)} {p q : MvPolynomial (Fin 8) K} (hp : PMV S p) (hq : PMV S q) :
    PMV S (p + q) :=
  ⟨fun v ↦ (degreeOf_add_le v p q).trans (max_le (hp.1 v) (hq.1 v)),
    (vars_add_subset p q).trans (union_subset hp.2 hq.2)⟩

theorem PMV.sub {S : Finset (Fin 8)} {p q : MvPolynomial (Fin 8) K} (hp : PMV S p) (hq : PMV S q) :
    PMV S (p - q) :=
  ⟨polyMA_sub hp.1 hq.1, fun _ h ↦ union_subset hp.2 hq.2 (vars_sub_subset _ h)⟩

theorem PMV.neg {S : Finset (Fin 8)} {p : MvPolynomial (Fin 8) K} (hp : PMV S p) : PMV S (-p) :=
  ⟨fun v ↦ by rw [degreeOf_neg]; exact hp.1 v, by rw [vars_neg]; exact hp.2⟩

theorem PMV.C_mul {S : Finset (Fin 8)} {p : MvPolynomial (Fin 8) K} (c : K) (hp : PMV S p) :
    PMV S (C c * p) :=
  ⟨fun v ↦ (degreeOf_C_mul_le p v c).trans (hp.1 v),
    (vars_mul _ _).trans (union_subset (by simp) hp.2)⟩

theorem PMV.mono {S T : Finset (Fin 8)} (h : S ⊆ T) {p : MvPolynomial (Fin 8) K} (hp : PMV S p) :
    PMV T p := ⟨hp.1, hp.2.trans h⟩

theorem PMV.mul {S T : Finset (Fin 8)} (hST : Disjoint S T) {p q : MvPolynomial (Fin 8) K}
    (hp : PMV S p) (hq : PMV T q) : PMV (S ∪ T) (p * q) := by
  refine ⟨fun v ↦ (degreeOf_mul_le v p q).trans ?_, (vars_mul p q).trans (union_subset_union hp.2 hq.2)⟩
  by_cases hv : v ∈ p.vars
  · have hq0 : q.degreeOf v = 0 := by
      by_contra h
      exact Finset.disjoint_left.mp hST (hp.2 hv) (hq.2 (mem_vars_iff_degreeOf_ne_zero.mpr h))
    rw [hq0, add_zero]; exact hp.1 v
  · have hp0 : p.degreeOf v = 0 := by
      by_contra h; exact hv (mem_vars_iff_degreeOf_ne_zero.mpr h)
    rw [hp0, zero_add]; exact hq.1 v

theorem PMV.var (i : Fin 8) : PMV {i} (X i : MvPolynomial (Fin 8) K) :=
  ⟨fun v ↦ by rw [degreeOf_X]; split_ifs <;> simp, by rw [vars_X]⟩

theorem PMV.const (S : Finset (Fin 8)) (c : K) : PMV S (C c : MvPolynomial (Fin 8) K) :=
  ⟨fun v ↦ by rw [degreeOf_C]; exact zero_le_one, by simp⟩

theorem PMV.lin (i : Fin 8) (a b : K) : PMV {i} (C a + C b * X i : MvPolynomial (Fin 8) K) := by
  have := (PMV.const (∅ : Finset (Fin 8)) b).mul (Finset.disjoint_empty_left _) (PMV.var (K := K) i)
  rw [Finset.empty_union] at this
  exact (PMV.const _ a).add this

/-- The odd polynomial `Σ c_k m_k` of the `W₂` expansion. -/
def w2OddPoly (c : Fin 8 → K) : MvPolynomial (Fin 8) K :=
  (X 1 - X 3) * ((C (c 0) + C (c 1) * X 2) + (C (c 2) + C (c 3) * X 2) * X 7) +
    (X 2 - X 3) * ((C (c 4) + C (c 5) * X 1) + (C (c 6) + C (c 7) * X 1) * X 7)

theorem pmv_w2OddPoly (c : Fin 8 → K) : PMV oddSlots (w2OddPoly c) := by
  have h13 : PMV {1, 3} (X 1 - X 3 : MvPolynomial (Fin 8) K) :=
    ((PMV.var 1).mono (by decide)).sub ((PMV.var 3).mono (by decide))
  have h23 : PMV {2, 3} (X 2 - X 3 : MvPolynomial (Fin 8) K) :=
    ((PMV.var 2).mono (by decide)).sub ((PMV.var 3).mono (by decide))
  have i1 : PMV ({2} ∪ {7}) ((C (c 0) + C (c 1) * X 2) + (C (c 2) + C (c 3) * X 2) * X 7 :
      MvPolynomial (Fin 8) K) :=
    ((PMV.lin 2 _ _).mono (by decide)).add ((PMV.lin 2 _ _).mul (by decide) (PMV.var 7))
  have i2 : PMV ({1} ∪ {7}) ((C (c 4) + C (c 5) * X 1) + (C (c 6) + C (c 7) * X 1) * X 7 :
      MvPolynomial (Fin 8) K) :=
    ((PMV.lin 1 _ _).mono (by decide)).add ((PMV.lin 1 _ _).mul (by decide) (PMV.var 7))
  exact ((h13.mul (by decide) i1).mono (by decide)).add ((h23.mul (by decide) i2).mono (by decide))

/-- **Span criterion.** If all eight `C_k` lie in `K E₁ + K E₂` with `E₁, E₂` even and multi-affine,
then `P` has parity rank at most two. -/
theorem parityRankLE2_of_span {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (hodd : VanishOddDiag P)
    {E1 E2 : MvPolynomial (Fin 8) K} (hE1 : PMV evenSlots E1) (hE2 : PMV evenSlots E2)
    (h : ∀ k, Sp E1 E2 (w2OddCoeff P k)) : ParityRankLE2 P := by
  choose a b hab using h
  refine ⟨E1, E2, w2OddPoly a, -w2OddPoly b, hE1.1, hE2.1, (pmv_w2OddPoly a).1,
    (pmv_w2OddPoly b).neg.1, hE1.2, hE2.2, (pmv_w2OddPoly a).2, (pmv_w2OddPoly b).neg.2, ?_⟩
  conv_lhs => rw [w2_odd_expansion hMA hodd]
  rw [hab 0, hab 1, hab 2, hab 3, hab 4, hab 5, hab 6, hab 7]
  simp only [w2OddPoly]
  ring

/-! ## §2. Facts about the coefficients of `P ∈ W₂` -/

theorem pmv_w2OddCoeff {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (k : Fin 8) :
    PMV evenSlots (w2OddCoeff P k) :=
  ⟨polyMA_w2OddCoeff hMA k, vars_w2OddCoeff_subset P k⟩

theorem notMem_vars_of_pmv_even {p : MvPolynomial (Fin 8) K} (hp : PMV evenSlots p) {i : Fin 8}
    (hi : i ∉ evenSlots) : i ∉ p.vars := fun h ↦ hi (hp.2 h)

/-- `E + F X₁` with `E, F` even is multi-affine in `X₀, X₁, X₄, X₅, X₆`. -/
theorem pmv_even_lin {E F : MvPolynomial (Fin 8) K} (hE : PMV evenSlots E) (hF : PMV evenSlots F) :
    PMV {0, 1, 4, 5, 6} (E + F * X 1) := by
  have := hF.mul (by decide) (PMV.var (K := K) 1)
  exact (hE.mono (by decide)).add (this.mono (by decide))

private theorem eval_zero_of_vanishEvenDiag [Infinite K] {p : MvPolynomial (Fin 8) K}
    (h : VanishEvenDiag p) : ∀ x : Fin 8 → K, x 5 = x 4 → x 6 = x 4 → MvPolynomial.eval x p = 0 :=
  vanishEvenDiag_iff_eval.mp h

theorem eval_even_lin_zero [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (hW : MemW2 P)
    (i j : Fin 8) : ∀ x : Fin 8 → K, x 5 = x 4 → x 6 = x 4 →
      MvPolynomial.eval x (w2OddCoeff P i + w2OddCoeff P j * X 1) = 0 := by
  intro x h5 h6
  have hi := eval_zero_of_vanishEvenDiag (vanishEvenDiag_w2OddCoeff hMA hW i) x h5 h6
  have hj := eval_zero_of_vanishEvenDiag (vanishEvenDiag_w2OddCoeff hMA hW j) x h5 h6
  simp [hi, hj]

private theorem not_dvd_of_vars_subset {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) {F : MvPolynomial (Fin 8) K} (hF : F.vars ≠ Finset.univ)
    (hnu : ¬ IsUnit F) : ¬ (F ∣ P) := by
  rintro ⟨Q, hQ⟩
  rcases hirr.isUnit_or_isUnit hQ with hu | hu
  · exact hnu hu
  · apply hF
    have hQv := vars_eq_empty_of_isUnit hu
    refine Finset.eq_univ_of_forall fun v ↦ ?_
    have hv : v ∈ P.vars := by rw [hvars]; exact Finset.mem_univ v
    rw [hQ] at hv
    have := vars_mul F Q hv
    rwa [hQv, Finset.union_empty] at this

private theorem not_dvd_of_vars_subset_odd {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) {F : MvPolynomial (Fin 8) K} (hF : F.vars ⊆ oddSlots)
    (hnu : ¬ IsUnit F) : ¬ (F ∣ P) :=
  not_dvd_of_vars_subset hirr hvars (fun h ↦ absurd (hF (h ▸ Finset.mem_univ 0)) (by decide)) hnu

private theorem not_dvd_of_vars_subset_even {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) {F : MvPolynomial (Fin 8) K} (hF : F.vars ⊆ evenSlots)
    (hnu : ¬ IsUnit F) : ¬ (F ∣ P) :=
  not_dvd_of_vars_subset hirr hvars (fun h ↦ absurd (hF (h ▸ Finset.mem_univ 1)) (by decide)) hnu

theorem not_dvd_X_sub_X_odd {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) {i j : Fin 8} (hij : i ≠ j) (hi : i ∈ oddSlots) (hj : j ∈ oddSlots) :
    ¬ (X i - X j ∣ P) := by
  refine not_dvd_of_vars_subset_odd hirr hvars ?_ ?_
  · intro v hv
    rcases Finset.mem_union.mp (vars_sub_subset _ hv) with h | h <;>
      rw [vars_X, Finset.mem_singleton] at h <;> subst h <;> assumption
  · intro hu
    have h := vars_eq_empty_of_isUnit hu
    have hd : Disjoint (X i : MvPolynomial (Fin 8) K).vars (X j : MvPolynomial (Fin 8) K).vars := by
      rw [vars_X, vars_X (n := j)]; exact Finset.disjoint_singleton.mpr hij
    rw [vars_sub_of_disjoint (p := X i) (q := X j) hd, vars_X] at h
    simp at h

theorem not_dvd_X_sub_X_even {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) {i j : Fin 8} (hij : i ≠ j) (hi : i ∈ evenSlots)
    (hj : j ∈ evenSlots) : ¬ (X i - X j ∣ P) := by
  refine not_dvd_of_vars_subset_even hirr hvars ?_ ?_
  · intro v hv
    rcases Finset.mem_union.mp (vars_sub_subset _ hv) with h | h <;>
      rw [vars_X, Finset.mem_singleton] at h <;> subst h <;> assumption
  · intro hu
    have h := vars_eq_empty_of_isUnit hu
    have hd : Disjoint (X i : MvPolynomial (Fin 8) K).vars (X j : MvPolynomial (Fin 8) K).vars := by
      rw [vars_X, vars_X (n := j)]; exact Finset.disjoint_singleton.mpr hij
    rw [vars_sub_of_disjoint (p := X i) (q := X j) hd, vars_X] at h
    simp at h


/-! ## §3. Exclusions from irreducibility and full support -/

private theorem one_notMem {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (k : Fin 8) :
    (1 : Fin 8) ∉ (w2OddCoeff P k).vars :=
  notMem_vars_of_pmv_even (pmv_w2OddCoeff hMA k) (by decide)

private theorem one_notMem_add {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (k l : Fin 8) :
    (1 : Fin 8) ∉ (w2OddCoeff P k + w2OddCoeff P l).vars :=
  notMem_vars_of_pmv_even ((pmv_w2OddCoeff hMA k).add (pmv_w2OddCoeff hMA l)) (by decide)

theorem w2A1_add_w2A2 (P : MvPolynomial (Fin 8) K) : w2A1 P + w2A2 P =
    (w2OddCoeff P 0 + w2OddCoeff P 4) + (w2OddCoeff P 1 + w2OddCoeff P 5) * X 1 := by
  unfold w2A1 w2A2; ring

theorem w2B1_add_w2B2 (P : MvPolynomial (Fin 8) K) : w2B1 P + w2B2 P =
    (w2OddCoeff P 2 + w2OddCoeff P 6) + (w2OddCoeff P 3 + w2OddCoeff P 7) * X 1 := by
  unfold w2B1 w2B2; ring

theorem w2_pair1_ne {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hvars : P.vars = Finset.univ)
    (hMA : PolyMA P) (hodd : VanishOddDiag P) : ¬(w2A1 P = 0 ∧ w2B1 P = 0) := by
  rintro ⟨h1, h2⟩
  obtain ⟨e0, e1⟩ := linear_coeff_eq_zero_of_notMem_vars (one_notMem hMA 0) (one_notMem hMA 1) h1
  obtain ⟨e2, e3⟩ := linear_coeff_eq_zero_of_notMem_vars (one_notMem hMA 2) (one_notMem hMA 3) h2
  refine not_dvd_X_sub_X_odd hirr hvars (i := 2) (j := 3) (by decide) (by decide) (by decide)
    ⟨w2OddCoeff P 4 + w2OddCoeff P 5 * X 1 + w2OddCoeff P 6 * X 7 + w2OddCoeff P 7 * X 1 * X 7, ?_⟩
  conv_lhs => rw [w2_odd_expansion hMA hodd]
  rw [e0, e1, e2, e3]; ring

theorem w2_pair2_ne {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hvars : P.vars = Finset.univ)
    (hMA : PolyMA P) (hodd : VanishOddDiag P) : ¬(w2A2 P = 0 ∧ w2B2 P = 0) := by
  rintro ⟨h1, h2⟩
  obtain ⟨e0, e1⟩ := linear_coeff_eq_zero_of_notMem_vars (one_notMem hMA 4) (one_notMem hMA 5) h1
  obtain ⟨e2, e3⟩ := linear_coeff_eq_zero_of_notMem_vars (one_notMem hMA 6) (one_notMem hMA 7) h2
  refine not_dvd_X_sub_X_odd hirr hvars (i := 1) (j := 3) (by decide) (by decide) (by decide)
    ⟨w2OddCoeff P 0 + w2OddCoeff P 1 * X 2 + w2OddCoeff P 2 * X 7 + w2OddCoeff P 3 * X 2 * X 7, ?_⟩
  conv_lhs => rw [w2_odd_expansion hMA hodd]
  rw [e0, e1, e2, e3]; ring

theorem w2_pair3_ne {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hvars : P.vars = Finset.univ)
    (hMA : PolyMA P) (hodd : VanishOddDiag P) :
    ¬(w2A1 P + w2A2 P = 0 ∧ w2B1 P + w2B2 P = 0) := by
  rintro ⟨h1, h2⟩
  rw [w2A1_add_w2A2] at h1
  rw [w2B1_add_w2B2] at h2
  obtain ⟨e0, e1⟩ := linear_coeff_eq_zero_of_notMem_vars (one_notMem_add hMA 0 4)
    (one_notMem_add hMA 1 5) h1
  obtain ⟨e2, e3⟩ := linear_coeff_eq_zero_of_notMem_vars (one_notMem_add hMA 2 6)
    (one_notMem_add hMA 3 7) h2
  refine not_dvd_X_sub_X_odd hirr hvars (i := 1) (j := 2) (by decide) (by decide) (by decide)
    ⟨w2OddCoeff P 0 + w2OddCoeff P 1 * X 3 + w2OddCoeff P 2 * X 7 + w2OddCoeff P 3 * X 3 * X 7, ?_⟩
  conv_lhs => rw [w2_odd_expansion hMA hodd]
  linear_combination (X 2 - X 3) * e0 + (X 2 - X 3) * X 1 * e1 + (X 2 - X 3) * X 7 * e2 +
    (X 2 - X 3) * X 1 * X 7 * e3

/-- If `X_u ↦ X_w` (`u ≠ w` even) kills all four of `N₁, D₁, N₂, D₂`, then `X_u - X_w ∣ P`. -/
theorem w2_hyperplane_contra {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) (hMA : PolyMA P) (hodd : VanishOddDiag P) {u w : Fin 8}
    (huw : u ≠ w) (hu : u ∈ evenSlots) (hw : w ∈ evenSlots)
    (h1 : w2Sub u (X w) (w2A1 P) = 0) (h2 : w2Sub u (X w) (w2B1 P) = 0)
    (h3 : w2Sub u (X w) (w2A2 P) = 0) (h4 : w2Sub u (X w) (w2B2 P) = 0) : False := by
  have hne : ∀ i ∈ oddSlots, i ≠ u := fun i hi h ↦
    Finset.disjoint_left.mp disjoint_evenSlots_oddSlots hu (h ▸ hi)
  have hw1 : w ≠ 1 := fun h ↦ Finset.disjoint_left.mp disjoint_evenSlots_oddSlots hw (h ▸ by decide)
  have hσ1 : w2Sub u (X w) (X 1 : MvPolynomial (Fin 8) K) = X 1 := w2Sub_X_of_ne (hne 1 (by decide)) _
  have n1 : ∀ k, (1 : Fin 8) ∉ (w2Sub u (X w) (w2OddCoeff P k)).vars := fun k h ↦ by
    have := vars_w2Sub_X_subset ((polyMA_w2OddCoeff hMA k) u) h
    rcases Finset.mem_insert.mp this with h' | h'
    · exact hw1 h'.symm
    · exact one_notMem hMA k (Finset.mem_erase.mp h').2
  have ex : ∀ i j, w2Sub u (X w) (w2OddCoeff P i + w2OddCoeff P j * X 1) = 0 →
      w2Sub u (X w) (w2OddCoeff P i) = 0 ∧ w2Sub u (X w) (w2OddCoeff P j) = 0 := fun i j h ↦ by
    rw [map_add, map_mul, hσ1] at h
    exact linear_coeff_eq_zero_of_notMem_vars (n1 i) (n1 j) h
  obtain ⟨z0, z1⟩ := ex 0 1 h1
  obtain ⟨z2, z3⟩ := ex 2 3 h2
  obtain ⟨z4, z5⟩ := ex 4 5 h3
  obtain ⟨z6, z7⟩ := ex 6 7 h4
  have hP : w2Sub u (X w) P = 0 := by
    have e := congrArg (w2Sub u (X w)) (w2_odd_expansion hMA hodd)
    simp only [map_add, map_mul, map_sub, w2Sub_X_of_ne (hne 1 (by decide)),
      w2Sub_X_of_ne (hne 2 (by decide)), w2Sub_X_of_ne (hne 3 (by decide)),
      w2Sub_X_of_ne (hne 7 (by decide)), z0, z1, z2, z3, z4, z5, z6, z7] at e
    rw [e]; ring
  exact not_dvd_X_sub_X_even hirr hvars huw hu hw
    ⟨pderiv u P, eq_sub_mul_pderiv_of_w2Sub (hMA u) hP⟩

/-- No constant root `(ν : δ)` is common to `L₁` and `L₂`. -/
theorem w2_common_dir_contra {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) (hMA : PolyMA P) (hodd : VanishOddDiag P) {ν δ : K}
    (hne : ¬(ν = 0 ∧ δ = 0))
    (e0 : C δ * w2OddCoeff P 0 = C ν * w2OddCoeff P 2) (e1 : C δ * w2OddCoeff P 1 = C ν * w2OddCoeff P 3)
    (e4 : C δ * w2OddCoeff P 4 = C ν * w2OddCoeff P 6) (e5 : C δ * w2OddCoeff P 5 = C ν * w2OddCoeff P 7) :
    False := by
  by_cases hδ : δ = 0
  · have hν : ν ≠ 0 := fun h ↦ hne ⟨h, hδ⟩
    subst hδ
    have z : ∀ {k l : Fin 8}, C (0 : K) * w2OddCoeff P k = C ν * w2OddCoeff P l → w2OddCoeff P l = 0 :=
      fun h ↦ by
        rw [C_0, zero_mul] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (C_ne_zero.mpr hν)
    have hP : P = (X 1 - X 3) * (w2OddCoeff P 0 + w2OddCoeff P 1 * X 2) +
        (X 2 - X 3) * (w2OddCoeff P 4 + w2OddCoeff P 5 * X 1) := by
      conv_lhs => rw [w2_odd_expansion hMA hodd]
      rw [z e0, z e1, z e4, z e5]; ring
    have h7 : (7 : Fin 8) ∈ P.vars := by rw [hvars]; exact Finset.mem_univ 7
    have hS : ∀ k, PMV (Finset.univ.erase 7) (w2OddCoeff P k) := fun k ↦
      (pmv_w2OddCoeff hMA k).mono (by decide)
    have hX : ∀ i : Fin 8, i ≠ 7 → (X i : MvPolynomial (Fin 8) K).vars ⊆ Finset.univ.erase 7 :=
      fun i hi ↦ by rw [vars_X]; simpa using hi
    have vmul : ∀ {p q : MvPolynomial (Fin 8) K}, p.vars ⊆ Finset.univ.erase 7 →
        q.vars ⊆ Finset.univ.erase 7 → (p * q).vars ⊆ Finset.univ.erase 7 :=
      fun hp hq ↦ (vars_mul _ _).trans (union_subset hp hq)
    have vadd : ∀ {p q : MvPolynomial (Fin 8) K}, p.vars ⊆ Finset.univ.erase 7 →
        q.vars ⊆ Finset.univ.erase 7 → (p + q).vars ⊆ Finset.univ.erase 7 :=
      fun hp hq ↦ (vars_add_subset _ _).trans (union_subset hp hq)
    have vsub : ∀ {p q : MvPolynomial (Fin 8) K}, p.vars ⊆ Finset.univ.erase 7 →
        q.vars ⊆ Finset.univ.erase 7 → (p - q).vars ⊆ Finset.univ.erase 7 :=
      fun hp hq _ h ↦ union_subset hp hq (vars_sub_subset _ h)
    have hsub : P.vars ⊆ Finset.univ.erase 7 := by
      rw [hP]
      exact vadd (vmul (vsub (hX 1 (by decide)) (hX 3 (by decide)))
          (vadd (hS 0).2 (vmul (hS 1).2 (hX 2 (by decide)))))
        (vmul (vsub (hX 2 (by decide)) (hX 3 (by decide)))
          (vadd (hS 4).2 (vmul (hS 5).2 (hX 1 (by decide)))))
    exact absurd (hsub h7) (by simp)
  · have f : ∀ {k l : Fin 8}, C δ * w2OddCoeff P k = C ν * w2OddCoeff P l →
        w2OddCoeff P k = C (δ⁻¹ * ν) * w2OddCoeff P l := fun h ↦ by
      rw [map_mul, mul_assoc, ← h, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hδ, map_one, one_mul]
    refine not_dvd_of_vars_subset_odd hirr hvars (F := X 7 + C (δ⁻¹ * ν)) ?_ ?_
      ⟨(X 1 - X 3) * (w2OddCoeff P 2 + w2OddCoeff P 3 * X 2) +
        (X 2 - X 3) * (w2OddCoeff P 6 + w2OddCoeff P 7 * X 1), ?_⟩
    · intro v hv
      rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with h | h
      · rw [vars_X, Finset.mem_singleton] at h; subst h; decide
      · rw [vars_C] at h; exact absurd h (Finset.notMem_empty v)
    · intro hu
      have h := vars_eq_empty_of_isUnit hu
      rw [vars_add_of_disjoint (by rw [vars_C]; exact Finset.disjoint_empty_right _), vars_X] at h
      simp at h
    · conv_lhs => rw [w2_odd_expansion hMA hodd]
      rw [f e0, f e1, f e4, f e5]; ring


/-! ## §4. All three roots of type D: Case J -/

/-- `P = (X₁ - X₃)·L₁(X₂, X₇) + (X₂ - X₃)·L₂(X₁, X₇)`. -/
theorem w2_expansion_L {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (hodd : VanishOddDiag P) :
    P = (X 1 - X 3) * w2Sub 1 (X 2) (w2A1 P + w2B1 P * X 7) +
      (X 2 - X 3) * (w2A2 P + w2B2 P * X 7) := by
  have hc : ∀ k, w2Sub 1 (X 2) (w2OddCoeff P k) = w2OddCoeff P k := fun k ↦
    w2Sub_of_notMem_vars _ (one_notMem hMA k)
  conv_lhs => rw [w2_odd_expansion hMA hodd]
  simp only [w2A1, w2B1, w2A2, w2B2, map_add, map_mul, hc, w2Sub_X_self,
    w2Sub_X_of_ne (show (7 : Fin 8) ≠ 1 by decide)]
  ring

private theorem pmv_restrict {p : MvPolynomial (Fin 8) K} {S : Finset (Fin 8)} (hp : PMV S p) {a : Fin 8}
    (ha : a ∉ p.vars) : PMV (S.erase a) p :=
  ⟨hp.1, fun v hv ↦ Finset.mem_erase.mpr ⟨fun h ↦ ha (h ▸ hv), hp.2 hv⟩⟩

theorem pmv_pderiv {p : MvPolynomial (Fin 8) K} {S : Finset (Fin 8)} (hp : PMV S p) (u : Fin 8) :
    PMV S (pderiv u p) :=
  ⟨fun v ↦ (degreeOf_pderiv_le_self u v p).trans (hp.1 v), (vars_pderiv_subset u p).trans hp.2⟩

/-- **All roots of type D ⇒ Case J.** -/
theorem w2_caseJ_of_allD {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (hodd : VanishOddDiag P)
    {A B A' B' : MvPolynomial (Fin 8) K}
    (hA : PMV {0, 1, 4, 5, 6} A) (hB : PMV {0, 1, 4, 5, 6} B)
    (hA' : PMV {0, 1, 4, 5, 6} A') (hB' : PMV {0, 1, 4, 5, 6} B')
    (eN1 : w2A1 P = (X 4 - X 5) * A) (eD1 : w2B1 P = (X 4 - X 5) * B)
    (hA4 : 4 ∉ A.vars) (hA5 : 5 ∉ A.vars) (hB4 : 4 ∉ B.vars) (hB5 : 5 ∉ B.vars)
    (eN2 : w2A2 P = (X 4 - X 6) * A') (eD2 : w2B2 P = (X 4 - X 6) * B')
    (hA'4 : 4 ∉ A'.vars) (hA'6 : 6 ∉ A'.vars) (hB'4 : 4 ∉ B'.vars) (hB'6 : 6 ∉ B'.vars)
    (h3N : w2Sub 5 (X 6) (w2A1 P + w2A2 P) = 0) (h3D : w2Sub 5 (X 6) (w2B1 P + w2B2 P) = 0) :
    IsW2CaseJ P := by
  set σ := w2Sub (5 : Fin 8) (X 6 : MvPolynomial (Fin 8) K) with hσ
  have s4 : σ (X 4) = X 4 := w2Sub_X_of_ne (by decide) _
  have s5 : σ (X 5) = X 6 := w2Sub_X_self _ _
  have s6 : σ (X 6) = X 6 := w2Sub_X_of_ne (by decide) _
  have s7 : σ (X 7) = X 7 := w2Sub_X_of_ne (by decide) _
  have hne : (X 4 - X 6 : MvPolynomial (Fin 8) K) ≠ 0 := X_sub_X_ne_zero (by decide)
  have kA : σ A' = -A := by
    rw [eN1, eN2, map_add, map_mul, map_mul, map_sub, map_sub, s4, s5, s6,
      w2Sub_of_notMem_vars _ hA5] at h3N
    have h0 : (X 4 - X 6) * (σ A' + A) = 0 := by linear_combination h3N
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h0).resolve_left hne)
  have kB : σ B' = -B := by
    rw [eD1, eD2, map_add, map_mul, map_mul, map_sub, map_sub, s4, s5, s6,
      w2Sub_of_notMem_vars _ hB5] at h3D
    have h0 : (X 4 - X 6) * (σ B' + B) = 0 := by linear_combination h3D
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h0).resolve_left hne)
  -- the kernel `G₁ = A + B X₇` in `X₀, X₁, X₆, X₇`
  have hA0 : PMV {0, 1, 6} A := by
    have := pmv_restrict (pmv_restrict hA hA4) hA5; exact this.mono (by decide)
  have hB0 : PMV {0, 1, 6} B := by
    have := pmv_restrict (pmv_restrict hB hB4) hB5; exact this.mono (by decide)
  have hG1 : PMV {0, 1, 6, 7} (A + B * X 7) :=
    (hA0.mono (by decide)).add ((hB0.mul (by decide) (PMV.var 7)).mono (by decide))
  have hA'0 : PMV {0, 1, 5} A' := by
    have := pmv_restrict (pmv_restrict hA' hA'4) hA'6; exact this.mono (by decide)
  have hB'0 : PMV {0, 1, 5} B' := by
    have := pmv_restrict (pmv_restrict hB' hB'4) hB'6; exact this.mono (by decide)
  have hG2 : PMV {0, 1, 5, 7} (A' + B' * X 7) :=
    (hA'0.mono (by decide)).add ((hB'0.mul (by decide) (PMV.var 7)).mono (by decide))
  let f : Fin 4 → Fin 8 := ![0, 1, 6, 7]
  have hf : Function.Injective f := by decide
  obtain ⟨F, hF⟩ := exists_rename_eq_of_vars_subset_range (A + B * X 7) f hf (by
    intro v hv
    have h := hG1.2 (Finset.mem_coe.mp hv)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩])
  have hFMA : ∀ j : Fin 4, F.degreeOf j ≤ 1 := fun j ↦ by
    rw [← degreeOf_rename_of_injective hf j, hF]; exact hG1.1 (f j)
  have hF1 : aeval ![X 0, X 2, X 6, X 7] F = w2Sub 1 (X 2) (A + B * X 7) := by
    have e : (![X 0, X 2, X 6, X 7] : Fin 4 → MvPolynomial (Fin 8) K) = (update X 1 (X 2) : Fin 8 → MvPolynomial (Fin 8) K) ∘ f := by
      funext j; fin_cases j <;> simp [f, update]
    rw [← hF, w2Sub, aeval_rename, e]
  have hF2 : aeval ![X 0, X 1, X 5, X 7] F = w2Sub 6 (X 5) (A + B * X 7) := by
    have e : (![X 0, X 1, X 5, X 7] : Fin 4 → MvPolynomial (Fin 8) K) = (update X 6 (X 5) : Fin 8 → MvPolynomial (Fin 8) K) ∘ f := by
      funext j; fin_cases j <;> simp [f, update]
    rw [← hF, w2Sub, aeval_rename, e]
  have hσG2 : σ (A' + B' * X 7) = -(A + B * X 7) := by
    rw [map_add, map_mul, kA, kB, s7]; ring
  have hG2' : w2Sub 6 (X 5) (A + B * X 7) = -(A' + B' * X 7) := by
    have e := w2Sub_w2Sub_back (u := 5) (w := 6) (by decide) (hG2.1 5)
      (fun h ↦ absurd (hG2.2 h) (by decide))
    rw [← hσ, hσG2, map_neg] at e
    rw [← neg_neg (w2Sub 6 (X 5) (A + B * X 7)), e]
  refine ⟨F, hFMA, ?_⟩
  have s12 : w2Sub 1 (X 2) ((X 4 - X 5 : MvPolynomial (Fin 8) K)) = X 4 - X 5 := by
    rw [map_sub, w2Sub_X_of_ne (by decide), w2Sub_X_of_ne (by decide)]
  conv_lhs => rw [w2_expansion_L hMA hodd]
  rw [eN1, eD1, eN2, eD2, hF1, hF2, hG2',
    show (X 4 - X 5) * A + (X 4 - X 5) * B * X 7 = (X 4 - X 5) * (A + B * X 7) by ring, map_mul, s12]
  ring


/-! ## §5. Theorem B -/

/-- Type D from evaluation data. -/
theorem w2_typeD_of_eval [Infinite K] {u w s : Fin 8} (hus : u ≠ s) (hws : w ≠ s) (huw : u ≠ w)
    {S : Finset (Fin 8)} {N D : MvPolynomial (Fin 8) K} (hN : PMV S N) (hD : PMV S D)
    (vN : ∀ x : Fin 8 → K, x 5 = x 4 → x 6 = x 4 → MvPolynomial.eval x N = 0)
    (vD : ∀ x : Fin 8 → K, x 5 = x 4 → x 6 = x 4 → MvPolynomial.eval x D = 0)
    (hz1 : ∀ z : Fin 8 → K, z u = z w → z s = z w → z 5 = z 4 ∧ z 6 = z 4)
    (hz2 : ∀ z : Fin 8 → K, z w = z u → z s = z u → z 5 = z 4 ∧ z 6 = z 4)
    (hWu : w2Wr u N D = 0) (hWw : w2Wr w N D = 0) (hWs : w2Wr s N D ≠ 0) :
    N = (X u - X w) * pderiv u N ∧ D = (X u - X w) * pderiv u D ∧
      u ∉ (pderiv u N).vars ∧ w ∉ (pderiv u N).vars ∧
      u ∉ (pderiv u D).vars ∧ w ∉ (pderiv u D).vars ∧
      w2Wr s (pderiv u N) (pderiv u D) ≠ 0 :=
  w2_typeD_strong hus hws huw hN.1 hD.1 hWu hWw hWs
    (w2Sub_w2Sub_eq_zero vN hws huw hz1) (w2Sub_w2Sub_eq_zero vD hws huw hz1)
    (w2Sub_w2Sub_eq_zero vN hus huw.symm hz2) (w2Sub_w2Sub_eq_zero vD hus huw.symm hz2)

theorem w2Sub_kill {u w : Fin 8} (huw : u ≠ w) {N Nt : MvPolynomial (Fin 8) K}
    (e : N = (X u - X w) * Nt) (hu : u ∉ Nt.vars) (hw : w ∉ Nt.vars) :
    w2Sub u (X w) N = 0 ∧ w2Sub w (X u) N = 0 := by
  rw [e, map_mul, map_mul, w2Sub_X_sub_X_self huw, w2Sub_X_sub_X_self' huw]
  simp

private theorem nm_of_sub1 {n : MvPolynomial (Fin 8) K} (hv : n.vars ⊆ {1}) {i : Fin 8} (hi : i ≠ 1) :
    i ∉ n.vars := fun h ↦ hi (Finset.mem_singleton.mp (hv h))

/-- **Theorem B.** Root rigidity of an irreducible, full-support, multi-affine `P ∈ W₂` gives
Case J or parity rank at most two. -/
theorem w2_caseJ_or_parity_of_rootRigid [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ) (hW : MemW2 P)
    (hR : W2RootRigid P) : IsW2CaseJ P ∨ ParityRankLE2 P := by
  obtain ⟨⟨r1a4, r1a5, r1b⟩, ⟨r2a4, r2a6, r2b⟩, ⟨r3a5, r3a6, r3b⟩⟩ := hR
  have hodd := hW.1
  have pc := pmv_w2OddCoeff hMA
  have pN1 : PMV {0, 1, 4, 5, 6} (w2A1 P) := pmv_even_lin (pc 0) (pc 1)
  have pD1 : PMV {0, 1, 4, 5, 6} (w2B1 P) := pmv_even_lin (pc 2) (pc 3)
  have pN2 : PMV {0, 1, 4, 5, 6} (w2A2 P) := pmv_even_lin (pc 4) (pc 5)
  have pD2 : PMV {0, 1, 4, 5, 6} (w2B2 P) := pmv_even_lin (pc 6) (pc 7)
  have pN3 : PMV {0, 1, 4, 5, 6} (w2A1 P + w2A2 P) := by
    rw [w2A1_add_w2A2]; exact pmv_even_lin ((pc 0).add (pc 4)) ((pc 1).add (pc 5))
  have pD3 : PMV {0, 1, 4, 5, 6} (w2B1 P + w2B2 P) := by
    rw [w2B1_add_w2B2]; exact pmv_even_lin ((pc 2).add (pc 6)) ((pc 3).add (pc 7))
  have vN1 : ∀ x : Fin 8 → K, x 5 = x 4 → x 6 = x 4 → MvPolynomial.eval x (w2A1 P) = 0 :=
    eval_even_lin_zero hMA hW 0 1
  have vD1 : ∀ x : Fin 8 → K, x 5 = x 4 → x 6 = x 4 → MvPolynomial.eval x (w2B1 P) = 0 :=
    eval_even_lin_zero hMA hW 2 3
  have vN2 : ∀ x : Fin 8 → K, x 5 = x 4 → x 6 = x 4 → MvPolynomial.eval x (w2A2 P) = 0 :=
    eval_even_lin_zero hMA hW 4 5
  have vD2 : ∀ x : Fin 8 → K, x 5 = x 4 → x 6 = x 4 → MvPolynomial.eval x (w2B2 P) = 0 :=
    eval_even_lin_zero hMA hW 6 7
  have vN3 : ∀ x : Fin 8 → K, x 5 = x 4 → x 6 = x 4 →
      MvPolynomial.eval x (w2A1 P + w2A2 P) = 0 := fun x h5 h6 ↦ by
    rw [map_add, vN1 x h5 h6, vN2 x h5 h6, add_zero]
  have vD3 : ∀ x : Fin 8 → K, x 5 = x 4 → x 6 = x 4 →
      MvPolynomial.eval x (w2B1 P + w2B2 P) = 0 := fun x h5 h6 ↦ by
    rw [map_add, vD1 x h5 h6, vD2 x h5 h6, add_zero]
  have ne1 := w2_pair1_ne hirr hvars hMA hodd
  have ne2 := w2_pair2_ne hirr hvars hMA hodd
  have ne3 := w2_pair3_ne hirr hvars hMA hodd
  -- type-D data
  have D1 := fun (t : w2Wr 6 (w2A1 P) (w2B1 P) ≠ 0) ↦
    w2_typeD_of_eval (u := 4) (w := 5) (s := 6) (by decide) (by decide) (by decide) pN1 pD1 vN1 vD1
      (fun _ h1 h2 ↦ ⟨h1.symm, h2.trans h1.symm⟩) (fun _ h1 h2 ↦ ⟨h1, h2⟩) r1a4 r1a5 t
  have D2 := fun (t : w2Wr 5 (w2A2 P) (w2B2 P) ≠ 0) ↦
    w2_typeD_of_eval (u := 4) (w := 6) (s := 5) (by decide) (by decide) (by decide) pN2 pD2 vN2 vD2
      (fun _ h1 h2 ↦ ⟨h2.trans h1.symm, h1.symm⟩) (fun _ h1 h2 ↦ ⟨h2, h1⟩) r2a4 r2a6 t
  have D3 := fun (t : w2Wr 4 (w2A1 P + w2A2 P) (w2B1 P + w2B2 P) ≠ 0) ↦
    w2_typeD_of_eval (u := 5) (w := 6) (s := 4) (by decide) (by decide) (by decide) pN3 pD3 vN3 vD3
      (fun _ h1 h2 ↦ ⟨h1.trans h2.symm, h2.symm⟩) (fun _ h1 h2 ↦ ⟨h2.symm, h1.trans h2.symm⟩)
      r3a5 r3a6 t
  -- type-N data
  have N1 := fun (t : w2Wr 6 (w2A1 P) (w2B1 P) = 0) ↦
    w2_typeN_parallel pN1.1 pD1.1 pN1.2 pD1.2 (by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      exacts [r1b t, r1a4, r1a5, t]) ne1
  have N2 := fun (t : w2Wr 5 (w2A2 P) (w2B2 P) = 0) ↦
    w2_typeN_parallel pN2.1 pD2.1 pN2.2 pD2.2 (by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      exacts [r2b t, r2a4, t, r2a6]) ne2
  have N3 := fun (t : w2Wr 4 (w2A1 P + w2A2 P) (w2B1 P + w2B2 P) = 0) ↦
    w2_typeN_parallel pN3.1 pD3.1 pN3.2 pD3.2 (by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      exacts [r3b t, t, r3a5, r3a6]) ne3
  have hyp := fun {u w : Fin 8} (huw : u ≠ w) (hu : u ∈ evenSlots) (hw : w ∈ evenSlots) ↦
    w2_hyperplane_contra (K := K) hirr hvars hMA hodd huw hu hw
  have rel3N : w2A1 P + w2A2 P = C 1 * w2A1 P + C 1 * w2A2 P := by simp
  have rel3D : w2B1 P + w2B2 P = C 1 * w2B1 P + C 1 * w2B2 P := by simp
  have rel2N : w2A2 P = C (-1) * w2A1 P + C 1 * (w2A1 P + w2A2 P) := by simp
  have rel2D : w2B2 P = C (-1) * w2B1 P + C 1 * (w2B1 P + w2B2 P) := by simp
  have rel1N : w2A1 P = C (-1) * w2A2 P + C 1 * (w2A1 P + w2A2 P) := by simp
  have rel1D : w2B1 P = C (-1) * w2B2 P + C 1 * (w2B1 P + w2B2 P) := by simp
  have rel1N' : w2A1 P = C 1 * (w2A1 P + w2A2 P) + C (-1) * w2A2 P := by simp
  have rel1D' : w2B1 P = C 1 * (w2B1 P + w2B2 P) + C (-1) * w2B2 P := by simp
  have hm1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  by_cases t1 : w2Wr 6 (w2A1 P) (w2B1 P) = 0 <;>
  by_cases t2 : w2Wr 5 (w2A2 P) (w2B2 P) = 0 <;>
  by_cases t3 : w2Wr 4 (w2A1 P + w2A2 P) (w2B1 P + w2B2 P) = 0
  · -- N N N : parity rank ≤ 2
    right
    obtain ⟨n1, d1, nd1, par1, nv1, dv1, ndg1, ddg1⟩ := N1 t1
    obtain ⟨n2, d2, nd2, par2, nv2, dv2, ndg2, ddg2⟩ := N2 t2
    obtain ⟨n3, d3, nd3, par3, nv3, dv3, ndg3, ddg3⟩ := N3 t3
    have q1 := quadTN_of_parallel (one_notMem hMA 0) (one_notMem hMA 1) (one_notMem hMA 2)
      (one_notMem hMA 3) nv1 dv1 ndg1 ddg1 nd1 par1
    have q2 := quadTN_of_parallel (one_notMem hMA 4) (one_notMem hMA 5) (one_notMem hMA 6)
      (one_notMem hMA 7) nv2 dv2 ndg2 ddg2 nd2 par2
    rw [w2A1_add_w2A2, w2B1_add_w2B2] at par3
    have q3 := quadTN_of_parallel (one_notMem_add hMA 0 4) (one_notMem_add hMA 1 5)
      (one_notMem_add hMA 2 6) (one_notMem_add hMA 3 7) nv3 dv3 ndg3 ddg3 nd3 par3
    have e3 : (fun m ↦ (![w2OddCoeff P 0, w2OddCoeff P 1, w2OddCoeff P 2, w2OddCoeff P 3] :
        Fin 4 → MvPolynomial (Fin 8) K) m +
        ![w2OddCoeff P 4, w2OddCoeff P 5, w2OddCoeff P 6, w2OddCoeff P 7] m) =
        ![w2OddCoeff P 0 + w2OddCoeff P 4, w2OddCoeff P 1 + w2OddCoeff P 5,
          w2OddCoeff P 2 + w2OddCoeff P 6, w2OddCoeff P 3 + w2OddCoeff P 7] := by
      funext m; fin_cases m <;> rfl
    rw [← e3] at q3
    obtain ⟨E1, E2, hE1, hE2, hs⟩ := quad_triple_span (PMV evenSlots)
      (fun _ _ ↦ PMV.add) (fun c _ h ↦ h.C_mul c)
      (fun m ↦ by fin_cases m; exacts [pc 0, pc 1, pc 2, pc 3])
      (fun m ↦ by fin_cases m; exacts [pc 4, pc 5, pc 6, pc 7]) q1 q2 q3
      (fun ν δ hn c0 c1 c4 c5 ↦ w2_common_dir_contra hirr hvars hMA hodd hn c0 c1 c4 c5)
    refine parityRankLE2_of_span hMA hodd hE1 hE2 fun k ↦ ?_
    fin_cases k
    exacts [(hs 0).1, (hs 1).1, (hs 2).1, (hs 3).1, (hs 0).2, (hs 1).2, (hs 2).2, (hs 3).2]
  · -- N N D : j = 3, i = 1, k = 2 ; σ : X₆ ↦ X₅
    exfalso
    obtain ⟨n1, d1, nd1, par1, nv1, dv1, -, -⟩ := N1 t1
    obtain ⟨n2, d2, nd2, par2, nv2, dv2, -, -⟩ := N2 t2
    obtain ⟨e3N, e3D, a5, a6, b5, b6, -⟩ := D3 t3
    obtain ⟨-, k3N⟩ := w2Sub_kill (by decide) e3N a5 a6
    obtain ⟨-, k3D⟩ := w2Sub_kill (by decide) e3D b5 b6
    exact w2_mixed_contra_N (si := 6) (sk := 5) (sj := 4) one_ne_zero hm1 rel1N' rel1D' k3N k3D
      par1 nd1 (nm_of_sub1 nv1 (by decide)) (nm_of_sub1 dv1 (by decide))
      (nm_of_sub1 nv1 (by decide)) (nm_of_sub1 dv1 (by decide))
      par2 nd2 (nm_of_sub1 nv2 (by decide)) (nm_of_sub1 dv2 (by decide)) t3
      (fun a b c d ↦ hyp (by decide) (by decide) (by decide) a b c d)
  · -- N D N : j = 2, i = 1, k = 3 ; σ : X₆ ↦ X₄
    exfalso
    obtain ⟨n1, d1, nd1, par1, nv1, dv1, -, -⟩ := N1 t1
    obtain ⟨n3, d3, nd3, par3, nv3, dv3, -, -⟩ := N3 t3
    obtain ⟨e2N, e2D, a4, a6, b4, b6, -⟩ := D2 t2
    obtain ⟨-, k2N⟩ := w2Sub_kill (by decide) e2N a4 a6
    obtain ⟨-, k2D⟩ := w2Sub_kill (by decide) e2D b4 b6
    exact w2_mixed_contra_N (si := 6) (sk := 4) (sj := 5) hm1 one_ne_zero rel1N rel1D k2N k2D
      par1 nd1 (nm_of_sub1 nv1 (by decide)) (nm_of_sub1 dv1 (by decide))
      (nm_of_sub1 nv1 (by decide)) (nm_of_sub1 dv1 (by decide))
      par3 nd3 (nm_of_sub1 nv3 (by decide)) (nm_of_sub1 dv3 (by decide)) t2
      (fun a b c d ↦ hyp (by decide) (by decide) (by decide) a b
        (by rw [map_add, a, zero_add] at c; exact c) (by rw [map_add, b, zero_add] at d; exact d))
  · -- N D D : j = 2, i = 1, k = 3 ; σ : X₆ ↦ X₄
    exfalso
    obtain ⟨n1, d1, nd1, par1, nv1, dv1, -, -⟩ := N1 t1
    obtain ⟨e2N, e2D, a4, a6, b4, b6, -⟩ := D2 t2
    obtain ⟨e3N, e3D, c5, c6, f5, f6, w3⟩ := D3 t3
    obtain ⟨-, k2N⟩ := w2Sub_kill (by decide) e2N a4 a6
    obtain ⟨-, k2D⟩ := w2Sub_kill (by decide) e2D b4 b6
    exact w2_mixed_contra_D (si := 6) (sk := 4) one_ne_zero rel1N rel1D k2N k2D
      par1 nd1 (nm_of_sub1 nv1 (by decide)) (nm_of_sub1 dv1 (by decide))
      (nm_of_sub1 nv1 (by decide)) (nm_of_sub1 dv1 (by decide)) e3N e3D
      (by rw [map_sub, w2Sub_X_of_ne (by decide), w2Sub_X_self]; exact X_sub_X_ne_zero (by decide))
      c6 f6 w3
  · -- D N N : j = 1, i = 2, k = 3 ; σ : X₅ ↦ X₄
    exfalso
    obtain ⟨n2, d2, nd2, par2, nv2, dv2, -, -⟩ := N2 t2
    obtain ⟨n3, d3, nd3, par3, nv3, dv3, -, -⟩ := N3 t3
    obtain ⟨e1N, e1D, a4, a5, b4, b5, -⟩ := D1 t1
    obtain ⟨-, k1N⟩ := w2Sub_kill (by decide) e1N a4 a5
    obtain ⟨-, k1D⟩ := w2Sub_kill (by decide) e1D b4 b5
    exact w2_mixed_contra_N (si := 5) (sk := 4) (sj := 6) hm1 one_ne_zero rel2N rel2D k1N k1D
      par2 nd2 (nm_of_sub1 nv2 (by decide)) (nm_of_sub1 dv2 (by decide))
      (nm_of_sub1 nv2 (by decide)) (nm_of_sub1 dv2 (by decide))
      par3 nd3 (nm_of_sub1 nv3 (by decide)) (nm_of_sub1 dv3 (by decide)) t1
      (fun a b c d ↦ hyp (by decide) (by decide) (by decide)
        (by rw [map_add, a, add_zero] at c; exact c) (by rw [map_add, b, add_zero] at d; exact d) a b)
  · -- D N D : j = 1, i = 2, k = 3 ; σ : X₅ ↦ X₄
    exfalso
    obtain ⟨n2, d2, nd2, par2, nv2, dv2, -, -⟩ := N2 t2
    obtain ⟨e1N, e1D, a4, a5, b4, b5, -⟩ := D1 t1
    obtain ⟨e3N, e3D, c5, c6, f5, f6, w3⟩ := D3 t3
    obtain ⟨-, k1N⟩ := w2Sub_kill (by decide) e1N a4 a5
    obtain ⟨-, k1D⟩ := w2Sub_kill (by decide) e1D b4 b5
    exact w2_mixed_contra_D (si := 5) (sk := 4) one_ne_zero rel2N rel2D k1N k1D
      par2 nd2 (nm_of_sub1 nv2 (by decide)) (nm_of_sub1 dv2 (by decide))
      (nm_of_sub1 nv2 (by decide)) (nm_of_sub1 dv2 (by decide)) e3N e3D
      (by rw [map_sub, w2Sub_X_self, w2Sub_X_of_ne (by decide)]; exact X_sub_X_ne_zero (by decide))
      c5 f5 w3
  · -- D D N : j = 1, i = 3, k = 2 ; σ : X₄ ↦ X₅
    exfalso
    obtain ⟨n3, d3, nd3, par3, nv3, dv3, -, -⟩ := N3 t3
    obtain ⟨e1N, e1D, a4, a5, b4, b5, -⟩ := D1 t1
    obtain ⟨e2N, e2D, c4, c6, f4, f6, w2⟩ := D2 t2
    obtain ⟨k1N, -⟩ := w2Sub_kill (by decide) e1N a4 a5
    obtain ⟨k1D, -⟩ := w2Sub_kill (by decide) e1D b4 b5
    exact w2_mixed_contra_D (si := 4) (sk := 5) one_ne_zero rel3N rel3D k1N k1D
      par3 nd3 (nm_of_sub1 nv3 (by decide)) (nm_of_sub1 dv3 (by decide))
      (nm_of_sub1 nv3 (by decide)) (nm_of_sub1 dv3 (by decide)) e2N e2D
      (by rw [map_sub, w2Sub_X_self, w2Sub_X_of_ne (by decide)]; exact X_sub_X_ne_zero (by decide))
      c4 f4 w2
  · -- D D D : Case J
    left
    obtain ⟨e1N, e1D, a4, a5, b4, b5, -⟩ := D1 t1
    obtain ⟨e2N, e2D, c4, c6, f4, f6, -⟩ := D2 t2
    obtain ⟨e3N, e3D, g5, g6, h5, h6, -⟩ := D3 t3
    exact w2_caseJ_of_allD hMA hodd (pmv_pderiv pN1 4) (pmv_pderiv pD1 4) (pmv_pderiv pN2 4)
      (pmv_pderiv pD2 4) e1N e1D a4 a5 b4 b5 e2N e2D c4 c6 f4 f6
      (w2Sub_kill (by decide) e3N g5 g6).1 (w2Sub_kill (by decide) e3D h5 h6).1

/-- **Reduction.** Root rigidity (Theorem A, open) implies the `W₂` non-Case-J closure. -/
theorem w2NonCaseJClosure_of_rootRigidity [Infinite K] (h : W2RootRigidity K) :
    W2NonCaseJClosure K := by
  intro P hirr hMA hvars hGA hW hJ
  rcases w2_caseJ_or_parity_of_rootRigid hirr hMA hvars hW (h P hirr hMA hvars hGA hW) with hc | hc
  · exact absurd hc hJ
  · exact hc

end

end IntegrableSystems.CubeType.O2DirectPhase3
