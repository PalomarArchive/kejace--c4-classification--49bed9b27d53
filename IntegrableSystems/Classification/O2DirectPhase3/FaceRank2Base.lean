module

public import IntegrableSystems.Classification.O2DirectPhase2.Phase2Main

/-!
# Phase 3 (`FaceRank2Base`): Face-Flattening Rank `≤ 2` and Constant-Möbius Coupling

Defines the three face-flattening rank-`≤ 2` predicates on the 3-cube `Fin 8`:
* `Face12RankLE2 P`: `P = A(0,1,2,4) * C(3,5,6,7) - B(0,1,2,4) * D(3,5,6,7)`
* `Face23RankLE2 P`: `P = A(0,2,3,6) * C(1,4,5,7) - B(0,2,3,6) * D(1,4,5,7)`
  (immediately equivalent to `Face12RankLE2 (rename (Symmetry.gen 2) P)`!)
* `Face13RankLE2 P`: `P = A(0,1,3,5) * C(2,4,6,7) - B(0,1,3,5) * D(2,4,6,7)`

Proves:
1. Full invariance of `Face12RankLE2`, `Face23RankLE2`, `Face13RankLE2` under scalar multiplication
   `C κ * P`, arbitrary slotwise Möbius pullbacks `cubePull P μ`, and `Symmetry.gen 2`.
2. **Constant-Möbius Coupling Theorem (`face12_phi_eq_mob_psi` & `face13_phi_eq_mob_psi`)**:
   for any irreducible, full-support, multi-affine, generically agreeing rule `P` in `Face12RankLE2`
   (resp. `Face13RankLE2`), the two opposite-face rational pencils `Φ, Ψ ∈ RatF (Fin 4) K` satisfy
   `Φ = (a * Ψ + b) / (c * Ψ + d)` for a **constant** invertible matrix `[[a, b], [c, d]] ∈ GL₂(K)`.
   Equivalently, after absorbing `[[a, b], [c, d]]` into `(C, D)`, `P` has the symmetric face form
   `P = A(0,1,2,4) * B'(3,5,6,7) - B(0,1,2,4) * A'(3,5,6,7)` with `A', B'` being the exact
   opposite-face translates of `A, B` (up to `GL₂(K)`), i.e., `Φ(lo) = N(Φ(hi))`!

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist Symmetry

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. Face Slot Partitions and Predicates -/

/-- Front-bottom face `{0, 1, 2, 4}` (spanned by directions 1 and 2). -/
def face12Lo : Finset (Fin 8) := {0, 1, 2, 4}
/-- Opposite face `{3, 5, 6, 7}` of `face12Lo`. -/
def face12Hi : Finset (Fin 8) := {3, 5, 6, 7}

/-- Side face `{0, 2, 3, 6}` (spanned by directions 2 and 3; `Symmetry.gen 2` image of `face12Lo`). -/
def face23Lo : Finset (Fin 8) := {0, 2, 3, 6}
/-- Opposite face `{1, 4, 5, 7}` of `face23Lo`. -/
def face23Hi : Finset (Fin 8) := {1, 4, 5, 7}

/-- Front-side face `{0, 1, 3, 5}` (spanned by directions 1 and 3). -/
def face13Lo : Finset (Fin 8) := {0, 1, 3, 5}
/-- Opposite face `{2, 4, 6, 7}` of `face13Lo`. -/
def face13Hi : Finset (Fin 8) := {2, 4, 6, 7}

/-- Generic rank-`≤ 2` flattening predicate across a complementary bipartition `(S, T)` of `Fin 8`. -/
def SplitRankLE2 (S T : Finset (Fin 8)) (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ A B C D : MvPolynomial (Fin 8) K,
    PolyMA A ∧ PolyMA B ∧ PolyMA C ∧ PolyMA D ∧
    A.vars ⊆ S ∧ B.vars ⊆ S ∧ C.vars ⊆ T ∧ D.vars ⊆ T ∧
    P = A * C - B * D

/-- Face-flattening rank `≤ 2` across `{0, 1, 2, 4} | {3, 5, 6, 7}`. -/
def Face12RankLE2 (P : MvPolynomial (Fin 8) K) : Prop := SplitRankLE2 face12Lo face12Hi P

/-- Face-flattening rank `≤ 2` across `{0, 2, 3, 6} | {1, 4, 5, 7}`. -/
def Face23RankLE2 (P : MvPolynomial (Fin 8) K) : Prop := SplitRankLE2 face23Lo face23Hi P

/-- Face-flattening rank `≤ 2` across `{0, 1, 3, 5} | {2, 4, 6, 7}`. -/
def Face13RankLE2 (P : MvPolynomial (Fin 8) K) : Prop := SplitRankLE2 face13Lo face13Hi P

/-- Union of the 3 face-flattening rank-`≤ 2` predicates. -/
def FaceRankLE2 (P : MvPolynomial (Fin 8) K) : Prop :=
  Face12RankLE2 P ∨ Face23RankLE2 P ∨ Face13RankLE2 P

/-! ## §2. Invariance under Scaling, `Symmetry.gen 2`, and Slotwise Möbius Pullbacks -/

private theorem polyMA_C_mul {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q) (c : K) :
    PolyMA (C c * Q) := fun w ↦
  (degreeOf_mul_le w _ _).trans (by rw [degreeOf_C, zero_add]; exact hQ w)

private def mobNum (g : K × K × K × K) (k : Fin 8) : MvPolynomial (Fin 8) K :=
  C g.1 * X k + C g.2.1

private def mobDen (g : K × K × K × K) (k : Fin 8) : MvPolynomial (Fin 8) K :=
  C g.2.2.1 * X k + C g.2.2.2

theorem splitRankLE2_C_mul {S T : Finset (Fin 8)} {P : MvPolynomial (Fin 8) K}
    (h : SplitRankLE2 S T P) (κ : K) :
    SplitRankLE2 S T (C κ * P) := by
  obtain ⟨A, B, C0, D, hA, hB, hC, hD, hvA, hvB, hvC, hvD, rfl⟩ := h
  refine ⟨C κ * A, C κ * B, C0, D,
    polyMA_C_mul hA κ, polyMA_C_mul hB κ, hC, hD, ?_, ?_, hvC, hvD, by ring⟩
  · intro v hv; rcases Finset.mem_union.mp (vars_mul _ _ hv) with h1 | h2
    · simp [vars_C] at h1
    · exact hvA h2
  · intro v hv; rcases Finset.mem_union.mp (vars_mul _ _ hv) with h1 | h2
    · simp [vars_C] at h1
    · exact hvB h2

theorem splitRankLE2_rename {S T S' T' : Finset (Fin 8)} (e : Equiv.Perm (Fin 8))
    (hS : ∀ v ∈ S, e v ∈ S') (hT : ∀ v ∈ T, e v ∈ T')
    {P : MvPolynomial (Fin 8) K} (h : SplitRankLE2 S T P) :
    SplitRankLE2 S' T' (rename e P) := by
  obtain ⟨A, B, C0, D, hA, hB, hC, hD, hvA, hvB, hvC, hvD, rfl⟩ := h
  have hMA_ren : ∀ Q : MvPolynomial (Fin 8) K, PolyMA Q → PolyMA (rename e Q) := by
    intro Q hQ w
    have hdeg := degreeOf_rename_of_injective (p := Q) e.injective (e.symm w)
    rw [Equiv.apply_symm_apply] at hdeg
    rw [hdeg]; exact hQ _
  have hv_ren : ∀ {Q : MvPolynomial (Fin 8) K} {U U' : Finset (Fin 8)},
      (∀ v ∈ U, e v ∈ U') → Q.vars ⊆ U → (rename e Q).vars ⊆ U' := by
    intro Q U U' hU hv w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename e Q hw)
    exact hU u (hv hu)
  refine ⟨rename e A, rename e B, rename e C0, rename e D,
    hMA_ren A hA, hMA_ren B hB, hMA_ren C0 hC, hMA_ren D hD,
    hv_ren hS hvA, hv_ren hS hvB, hv_ren hT hvC, hv_ren hT hvD, ?_⟩
  rw [map_sub, map_mul, map_mul]

theorem face12RankLE2_of_face23RankLE2 {P : MvPolynomial (Fin 8) K} (h : Face23RankLE2 P) :
    Face12RankLE2 (rename (Symmetry.gen 2) P) :=
  splitRankLE2_rename (Symmetry.gen 2) (by decide) (by decide) h

theorem face23RankLE2_of_face12RankLE2 {P : MvPolynomial (Fin 8) K} (h : Face12RankLE2 P) :
    Face23RankLE2 (rename (Symmetry.gen 2) P) :=
  splitRankLE2_rename (Symmetry.gen 2) (by decide) (by decide) h

theorem face13RankLE2_rename_gen_two {P : MvPolynomial (Fin 8) K} (h : Face13RankLE2 P) :
    Face13RankLE2 (rename (Symmetry.gen 2) P) :=
  splitRankLE2_rename (Symmetry.gen 2) (by decide) (by decide) h

/-- Cleared-denominator Möbius pullback of a multi-affine polynomial supported on a subset `S`. -/
private def subsetPull (S : Finset (Fin 8)) (Q : MvPolynomial (Fin 8) K)
    (μ : Fin 8 → K × K × K × K) : MvPolynomial (Fin 8) K :=
  ∑ T ∈ S.powerset,
    C (Q.coeff (∑ j ∈ T, Finsupp.single j 1)) *
      (∏ j ∈ T, mobNum (μ j) j) * (∏ j ∈ S \ T, mobDen (μ j) j)

private theorem polyMA_and_vars_subsetPull {S : Finset (Fin 8)} {Q : MvPolynomial (Fin 8) K}
    (μ : Fin 8 → K × K × K × K) :
    PolyMA (subsetPull S Q μ) ∧ (subsetPull S Q μ).vars ⊆ S := by
  classical
  have hterm : ∀ T ∈ S.powerset,
      PolyMA (C (Q.coeff (∑ j ∈ T, Finsupp.single j 1)) *
        (∏ j ∈ T, mobNum (μ j) j) * (∏ j ∈ S \ T, mobDen (μ j) j)) ∧
      (C (Q.coeff (∑ j ∈ T, Finsupp.single j 1)) *
        (∏ j ∈ T, mobNum (μ j) j) * (∏ j ∈ S \ T, mobDen (μ j) j)).vars ⊆ S := by
    intro T hT
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    have hprod_lin : ∀ (U : Finset (Fin 8)) (f : Fin 8 → MvPolynomial (Fin 8) K),
        (∀ j ∈ U, (f j).degreeOf j ≤ 1 ∧ (f j).vars ⊆ {j}) →
        PolyMA (∏ j ∈ U, f j) ∧ (∏ j ∈ U, f j).vars ⊆ U := by
      intro U f hf
      induction U using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty]
        exact ⟨fun _ ↦ by simp, by simp⟩
      | insert a U ha ih =>
        rw [Finset.prod_insert ha]
        have hih := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        have hfa := hf a (Finset.mem_insert_self a U)
        refine ⟨fun w ↦ ?_, fun w hw ↦ ?_⟩
        · refine (degreeOf_mul_le w _ _).trans ?_
          by_cases hwa : w = a
          · subst hwa
            have hU0 : (∏ j ∈ U, f j).degreeOf w = 0 :=
              not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (fun h ↦ ha (hih.2 h)))
            rw [hU0, add_zero]; exact hfa.1
          · have ha0 : (f a).degreeOf w = 0 :=
              not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (fun h ↦ hwa (Finset.mem_singleton.mp (hfa.2 h))))
            rw [ha0, zero_add]; exact hih.1 w
        · rcases Finset.mem_union.mp (vars_mul _ _ hw) with h1 | h2
          · obtain rfl := Finset.mem_singleton.mp (hfa.2 h1); exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hih.2 h2)
    have hmobN : ∀ j : Fin 8, (mobNum (μ j) j).degreeOf j ≤ 1 ∧ (mobNum (μ j) j).vars ⊆ {j} := fun j ↦ by
      rcases μ j with ⟨a, b, c, d⟩
      unfold mobNum
      refine ⟨(degreeOf_add_le j _ _).trans (max_le ((degreeOf_mul_le j _ _).trans (by simp)) (by simp)),
        fun w hw ↦ ?_⟩
      rcases Finset.mem_union.mp (vars_add_subset _ _ hw) with h1 | h2
      · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h1a | h1b
        · simp [vars_C] at h1a
        · simp [vars_X] at h1b; subst h1b; simp
      · simp [vars_C] at h2
    have hmobD : ∀ j : Fin 8, (mobDen (μ j) j).degreeOf j ≤ 1 ∧ (mobDen (μ j) j).vars ⊆ {j} := fun j ↦ by
      rcases μ j with ⟨a, b, c, d⟩
      unfold mobDen
      refine ⟨(degreeOf_add_le j _ _).trans (max_le ((degreeOf_mul_le j _ _).trans (by simp)) (by simp)),
        fun w hw ↦ ?_⟩
      rcases Finset.mem_union.mp (vars_add_subset _ _ hw) with h1 | h2
      · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h1a | h1b
        · simp [vars_C] at h1a
        · simp [vars_X] at h1b; subst h1b; simp
      · simp [vars_C] at h2
    have hP1 := hprod_lin T (fun j ↦ mobNum (μ j) j) (fun j _ ↦ hmobN j)
    have hP2 := hprod_lin (S \ T) (fun j ↦ mobDen (μ j) j) (fun j _ ↦ hmobD j)
    have hmul : PolyMA ((∏ j ∈ T, mobNum (μ j) j) * (∏ j ∈ S \ T, mobDen (μ j) j)) ∧
        ((∏ j ∈ T, mobNum (μ j) j) * (∏ j ∈ S \ T, mobDen (μ j) j)).vars ⊆ S := by
      refine ⟨fun w ↦ ?_, fun w hw ↦ ?_⟩
      · refine (degreeOf_mul_le w _ _).trans ?_
        by_cases hwT : w ∈ T
        · have h20 : (∏ j ∈ S \ T, mobDen (μ j) j).degreeOf w = 0 :=
            not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (fun h ↦ (Finset.mem_sdiff.mp (hP2.2 h)).2 hwT))
          rw [h20, add_zero]; exact hP1.1 w
        · have h10 : (∏ j ∈ T, mobNum (μ j) j).degreeOf w = 0 :=
            not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (fun h ↦ hwT (hP1.2 h)))
          rw [h10, zero_add]; exact hP2.1 w
      · rcases Finset.mem_union.mp (vars_mul _ _ hw) with h1 | h2
        · exact hTS (hP1.2 h1)
        · exact (Finset.mem_sdiff.mp (hP2.2 h2)).1
    rw [mul_assoc]
    refine ⟨polyMA_C_mul hmul.1 _, fun w hw ↦ ?_⟩
    rcases Finset.mem_union.mp (vars_mul _ _ hw) with h1 | h2
    · simp [vars_C] at h1
    · exact hmul.2 h2
  refine ⟨fun w ↦ ?_, fun w hw ↦ ?_⟩
  · unfold subsetPull
    refine (degreeOf_sum_le w _ _).trans (Finset.sup_le fun T hT ↦ (hterm T hT).1 w)
  · unfold subsetPull at hw
    obtain ⟨T, hT, hwT⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hw)
    exact (hterm T hT).2 hwT

private theorem cubePull_mul_of_disjoint {S T : Finset (Fin 8)} (hdisj : Disjoint S T)
    (hcover : S ∪ T = Finset.univ) {A C0 : MvPolynomial (Fin 8) K}
    (hA : PolyMA A) (hC : PolyMA C0) (hvA : A.vars ⊆ S) (hvC : C0.vars ⊆ T)
    (μ : Fin 8 → K × K × K × K) :
    cubePull (A * C0) μ = subsetPull S A μ * subsetPull T C0 μ := by
  classical
  have hAC_MA : PolyMA (A * C0) := fun w ↦ by
    refine (degreeOf_mul_le w _ _).trans ?_
    by_cases hwS : w ∈ S
    · have hC0 : C0.degreeOf w = 0 :=
        not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (fun h ↦ Finset.disjoint_left.mp hdisj hwS (hvC h)))
      rw [hC0, add_zero]; exact hA w
    · have hA0 : A.degreeOf w = 0 :=
        not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (fun h ↦ hwS (hvA h)))
      rw [hA0, zero_add]; exact hC w
  -- Compare monomial coefficients directly on `cubePull` vs `subsetPull * subsetPull`!
  -- Both equal `∑ U ∈ S.powerset, ∑ V ∈ T.powerset, ...` by the bijection `I ↦ (I ∩ S, I ∩ T)`!
  have hsq : ∀ I : Finset (Fin 8), Multiaffine.squarefreeExponent I = ∑ j ∈ I, Finsupp.single j 1 := fun I ↦ by
    ext w
    simp [Multiaffine.squarefreeExponent, Finsupp.finsetSum_apply, Finsupp.single_apply]
  unfold cubePull subsetPull
  simp_rw [hsq]
  change ∑ I : Finset (Fin 8), C ((A * C0).coeff (∑ j ∈ I, Finsupp.single j 1)) *
      (∏ j ∈ I, mobNum (μ j) j) * (∏ j ∈ Iᶜ, mobDen (μ j) j) = _
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun (I : Finset (Fin 8)) _ ↦ (I ∩ S, I ∩ T)) ?_ ?_ ?_ ?_
  · intro I _
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro I1 _ I2 _ h
    have h1 : I1 ∩ S = I2 ∩ S := congrArg Prod.fst h
    have h2 : I1 ∩ T = I2 ∩ T := congrArg Prod.snd h
    have hrec : ∀ I : Finset (Fin 8), (I ∩ S) ∪ (I ∩ T) = I := fun I ↦ by
      rw [← Finset.inter_union_distrib_left, hcover, Finset.inter_univ]
    rw [← hrec I1, ← hrec I2, h1, h2]
  · rintro ⟨U, V⟩ hUV
    obtain ⟨hUS, hVT⟩ := Finset.mem_product.mp hUV
    have hU : U ⊆ S := Finset.mem_powerset.mp hUS
    have hV : V ⊆ T := Finset.mem_powerset.mp hVT
    refine ⟨U ∪ V, Finset.mem_univ _, Prod.ext ?_ ?_⟩
    · ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hx, hxS⟩ ↦ hx.resolve_right (fun hxV ↦ Finset.disjoint_left.mp hdisj hxS (hV hxV)),
        fun hxU ↦ ⟨Or.inl hxU, hU hxU⟩⟩
    · ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hx, hxT⟩ ↦ hx.resolve_left (fun hxU ↦ Finset.disjoint_left.mp hdisj (hU hxU) hxT),
        fun hxV ↦ ⟨Or.inr hxV, hV hxV⟩⟩
  · intro I _
    have hI_disj : Disjoint (I ∩ S) (I ∩ T) := hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hI_union : (I ∩ S) ∪ (I ∩ T) = I := by
      rw [← Finset.inter_union_distrib_left, hcover, Finset.inter_univ]
    have hIc_disj : Disjoint (S \ (I ∩ S)) (T \ (I ∩ T)) :=
      hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
    have hIc_union : (S \ (I ∩ S)) ∪ (T \ (I ∩ T)) = Iᶜ := by
      ext x
      have hx : x ∈ S ∨ x ∈ T := by
        have : x ∈ S ∪ T := hcover ▸ Finset.mem_univ x
        exact Finset.mem_union.mp this
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl]
      constructor
      · rintro (⟨hxS, h⟩ | ⟨hxT, h⟩) <;> exact fun hxI ↦ h ⟨hxI, by assumption⟩
      · intro hxI; rcases hx with hxS | hxT
        · exact Or.inl ⟨hxS, fun h ↦ hxI h.1⟩
        · exact Or.inr ⟨hxT, fun h ↦ hxI h.1⟩
    -- Factor `(A * C0).coeff (∑ j ∈ I, single j 1) = A.coeff (∑ j ∈ I∩S, single j 1) * C0.coeff (∑ j ∈ I∩T, single j 1)`!
    have hcoeff : (A * C0).coeff (∑ j ∈ I, Finsupp.single j (1 : ℕ)) =
        A.coeff (∑ j ∈ I ∩ S, Finsupp.single j 1) * C0.coeff (∑ j ∈ I ∩ T, Finsupp.single j 1) := by
      rw [coeff_mul]
      let mA : Fin 8 →₀ ℕ := ∑ j ∈ I ∩ S, Finsupp.single j 1
      let mC : Fin 8 →₀ ℕ := ∑ j ∈ I ∩ T, Finsupp.single j 1
      have hsum_eq : mA + mC = ∑ j ∈ I, Finsupp.single j 1 := by
        dsimp only [mA, mC]; rw [← Finset.sum_union hI_disj, hI_union]
      rw [Finset.sum_eq_single (mA, mC)]
      · rintro ⟨a, b⟩ hab hne
        rw [Finset.mem_antidiagonal] at hab
        by_contra hnz
        have ha : a ∈ A.support := mem_support_iff.mpr (left_ne_zero_of_mul hnz)
        have hb : b ∈ C0.support := mem_support_iff.mpr (right_ne_zero_of_mul hnz)
        have ha_sub : ∀ w, a w ≠ 0 → w ∈ S := fun w hw ↦
          hvA ((mem_vars_iff_mem_support w).mpr ⟨a, ha, Finsupp.mem_support_iff.mpr hw⟩)
        have hb_sub : ∀ w, b w ≠ 0 → w ∈ T := fun w hw ↦
          hvC ((mem_vars_iff_mem_support w).mpr ⟨b, hb, Finsupp.mem_support_iff.mpr hw⟩)
        apply hne; ext w
        · have hwab : a w + b w = (∑ j ∈ I, Finsupp.single j 1) w := by
            simpa using congrArg (fun f : Fin 8 →₀ ℕ ↦ f w) hab
          have hwmA : mA w = if w ∈ I ∩ S then 1 else 0 := by
            simp [mA, Finsupp.finsetSum_apply, Finsupp.single_apply]
          have hwI : (∑ j ∈ I, Finsupp.single j 1) w = if w ∈ I then 1 else 0 := by
            simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
          by_cases hwS : w ∈ S
          · have hbw0 : b w = 0 := by_contra fun h ↦ Finset.disjoint_left.mp hdisj hwS (hb_sub w h)
            rw [hbw0, add_zero, hwI] at hwab
            rw [hwab, hwmA]; simp [hwS]
          · have haw0 : a w = 0 := by_contra fun h ↦ hwS (ha_sub w h)
            rw [haw0, hwmA]; simp [hwS]
        · have hwab : a w + b w = (∑ j ∈ I, Finsupp.single j 1) w := by
            simpa using congrArg (fun f : Fin 8 →₀ ℕ ↦ f w) hab
          have hwmC : mC w = if w ∈ I ∩ T then 1 else 0 := by
            simp [mC, Finsupp.finsetSum_apply, Finsupp.single_apply]
          have hwI : (∑ j ∈ I, Finsupp.single j 1) w = if w ∈ I then 1 else 0 := by
            simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
          by_cases hwT : w ∈ T
          · have haw0 : a w = 0 := by_contra fun h ↦ Finset.disjoint_right.mp hdisj hwT (ha_sub w h)
            rw [haw0, zero_add, hwI] at hwab
            rw [hwab, hwmC]; simp [hwT]
          · have hbw0 : b w = 0 := by_contra fun h ↦ hwT (hb_sub w h)
            rw [hbw0, hwmC]; simp [hwT]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr hsum_eq) hnot
    have hprod_I : (∏ j ∈ I, mobNum (μ j) j) =
        (∏ j ∈ I ∩ S, mobNum (μ j) j) * (∏ j ∈ I ∩ T, mobNum (μ j) j) := by
      conv_lhs => rw [← hI_union]
      exact Finset.prod_union hI_disj
    have hprod_Ic : (∏ j ∈ Iᶜ, mobDen (μ j) j) =
        (∏ j ∈ S \ (I ∩ S), mobDen (μ j) j) * (∏ j ∈ T \ (I ∩ T), mobDen (μ j) j) := by
      conv_lhs => rw [← hIc_union]
      exact Finset.prod_union hIc_disj
    rw [hcoeff, map_mul, hprod_I, hprod_Ic]
    ring

theorem splitRankLE2_cubePull {S T : Finset (Fin 8)} (hdisj : Disjoint S T)
    (hcover : S ∪ T = Finset.univ) {P : MvPolynomial (Fin 8) K}
    (h : SplitRankLE2 S T P) (μ : Fin 8 → K × K × K × K) :
    SplitRankLE2 S T (cubePull P μ) := by
  obtain ⟨A, B, C0, D, hA, hB, hC, hD, hvA, hvB, hvC, hvD, rfl⟩ := h
  have h1 := polyMA_and_vars_subsetPull (S := S) (Q := A) μ
  have h2 := polyMA_and_vars_subsetPull (S := S) (Q := B) μ
  have h3 := polyMA_and_vars_subsetPull (S := T) (Q := C0) μ
  have h4 := polyMA_and_vars_subsetPull (S := T) (Q := D) μ
  refine ⟨subsetPull S A μ, subsetPull S B μ, subsetPull T C0 μ, subsetPull T D μ,
    h1.1, h2.1, h3.1, h4.1, h1.2, h2.2, h3.2, h4.2, ?_⟩
  have hsub : cubePull (A * C0 - B * D) μ = cubePull (A * C0) μ - cubePull (B * D) μ := by
    unfold cubePull
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ by rw [coeff_sub, map_sub]; ring
  rw [hsub, cubePull_mul_of_disjoint hdisj hcover hA hC hvA hvC,
    cubePull_mul_of_disjoint hdisj hcover hB hD hvB hvD]

theorem face12RankLE2_cubePull {P : MvPolynomial (Fin 8) K} (h : Face12RankLE2 P)
    (μ : Fin 8 → K × K × K × K) : Face12RankLE2 (cubePull P μ) :=
  splitRankLE2_cubePull (by decide) (by decide) h μ

theorem face23RankLE2_cubePull {P : MvPolynomial (Fin 8) K} (h : Face23RankLE2 P)
    (μ : Fin 8 → K × K × K × K) : Face23RankLE2 (cubePull P μ) :=
  splitRankLE2_cubePull (by decide) (by decide) h μ

theorem face13RankLE2_cubePull {P : MvPolynomial (Fin 8) K} (h : Face13RankLE2 P)
    (μ : Fin 8 → K × K × K × K) : Face13RankLE2 (cubePull P μ) :=
  splitRankLE2_cubePull (by decide) (by decide) h μ

/-! ## §3. Constant-Möbius Coupling `Φ(lo) = N(Φ(hi))` on `Face12` and `Face13` -/

/-- Helper: given a multi-affine polynomial `Q` on `Fin 8` supported in the image of an injective
4-tuple `ι : Fin 4 → Fin 8`, pull it back to `MvPolynomial (Fin 4) K`. -/
def restrictFace (ι : Fin 4 → Fin 8) (Q : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 4) K :=
  aeval (fun s : Fin 8 ↦
    if s = ι 0 then X 0 else if s = ι 1 then X 1 else if s = ι 2 then X 2
    else if s = ι 3 then X 3 else 0) Q

theorem rename_restrictFace {ι : Fin 4 → Fin 8} (hι : Function.Injective ι)
    {Q : MvPolynomial (Fin 8) K} (hQ : Q.vars ⊆ Finset.univ.image ι) :
    rename ι (restrictFace ι Q) = Q := by
  classical
  rw [rename_eq_aeval, restrictFace]
  -- Check by evaluation on generators `X s` for `s ∈ Q.vars`!
  have hQmem : Q ∈ supported K (↑(Finset.univ.image ι) : Set (Fin 8)) :=
    mem_supported.mpr (by exact_mod_cast hQ)
  rw [supported_eq_adjoin_X] at hQmem
  refine Algebra.adjoin_induction
    (p := fun q _ ↦ aeval (X ∘ ι) (aeval (fun s : Fin 8 ↦
      if s = ι 0 then X 0 else if s = ι 1 then X 1 else if s = ι 2 then X 2
      else if s = ι 3 then X 3 else (0 : MvPolynomial (Fin 4) K)) q) = q)
    ?_ ?_ ?_ ?_ hQmem
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
    rw [aeval_X]
    fin_cases j
    · simp [Function.comp_apply]
    · have h10 : ι 1 ≠ ι 0 := fun h ↦ by have := hι h; simp at this
      simp [h10, Function.comp_apply]
    · have h20 : ι 2 ≠ ι 0 := fun h ↦ by have := hι h; simp at this
      have h21 : ι 2 ≠ ι 1 := fun h ↦ by have := hι h; simp at this
      simp [h20, h21, Function.comp_apply]
    · have h30 : ι 3 ≠ ι 0 := fun h ↦ by have := hι h; simp at this
      have h31 : ι 3 ≠ ι 1 := fun h ↦ by have := hι h; simp at this
      have h32 : ι 3 ≠ ι 2 := fun h ↦ by have := hι h; simp at this
      simp [h30, h31, h32, Function.comp_apply]
  · intro r; simp [AlgHom.commutes]
  · intro p q _ _ hp hq; rw [map_add, map_add, hp, hq]
  · intro p q _ _ hp hq; rw [map_mul, map_mul, hp, hq]

theorem degreeOf_restrictFace_le_one {ι : Fin 4 → Fin 8} (hι : Function.Injective ι)
    {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q) (hQv : Q.vars ⊆ Finset.univ.image ι) (j : Fin 4) :
    (restrictFace ι Q).degreeOf j ≤ 1 := by
  have hren := rename_restrictFace hι hQv
  have hdeg := degreeOf_rename_of_injective (p := restrictFace ι Q) hι j
  rw [hren] at hdeg
  rw [← hdeg]; exact hQ (ι j)

/-- Face-12 lower/upper 4-tuples `![0, 1, 2, 4]` and `![3, 5, 6, 7]`. -/
def face12LoMap : Fin 4 → Fin 8 := ![0, 1, 2, 4]
def face12HiMap : Fin 4 → Fin 8 := ![3, 5, 6, 7]

/-- Face-13 lower/upper 4-tuples `![0, 1, 3, 5]` and `![2, 4, 6, 7]`. -/
def face13LoMap : Fin 4 → Fin 8 := ![0, 1, 3, 5]
def face13HiMap : Fin 4 → Fin 8 := ![2, 4, 6, 7]

/-- **Core 4-variable pencil proportionality lemma**:
if `Φ = toRat a / toRat b` and `Ψ = toRat d / toRat c` in `RatF (Fin 4) K` (with `a, b, c, d`
multiaffine, `b ≠ 0`, `c ≠ 0`, `pderivFrac j Φ ≠ 0`, `pderivFrac j Ψ ≠ 0` for all `j : Fin 4`)
satisfy `pderivFrac j Φ * pderivFrac 3 Ψ = pderivFrac 3 Φ * pderivFrac j Ψ` for `j = 0, 1, 2`,
then `Φ = (C_K p * Ψ + C_K q) / (C_K r * Ψ + C_K s)` for some constants `p, q, r, s : K` with
`p * s - q * r ≠ 0`! -/
theorem exists_const_mobius_of_parallel_grad [CharZero K]
    {a b c d : MvPolynomial (Fin 4) K}
    (ha : ∀ j, a.degreeOf j ≤ 1) (hb : ∀ j, b.degreeOf j ≤ 1)
    (hc : ∀ j, c.degreeOf j ≤ 1) (hd : ∀ j, d.degreeOf j ≤ 1)
    (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hΦ3 : pderivFrac (3 : Fin 4) (toRat a / toRat b) ≠ 0)
    (hΨ3 : pderivFrac (3 : Fin 4) (toRat d / toRat c) ≠ 0)
    (hpar : ∀ j : Fin 4,
      pderivFrac j (toRat a / toRat b) * pderivFrac 3 (toRat d / toRat c) =
      pderivFrac 3 (toRat a / toRat b) * pderivFrac j (toRat d / toRat c)) :
    ∃ p q r s : K, p * s - q * r ≠ 0 ∧
      toRat a * (toRat (C r) * toRat d + toRat (C s) * toRat c) =
      toRat b * (toRat (C p) * toRat d + toRat (C q) * toRat c) := by
  classical
  -- Idea: let `Φ := toRat a / toRat b`, `Ψ := toRat d / toRat c`!
  -- Because `a, b` and `c, d` are LINEAR in `X 3`:
  --   `Φ = (a1 * X3 + a0) / (b1 * X3 + b0)` and `Ψ = (d1 * X3 + d0) / (c1 * X3 + c0)`!
  -- Eliminate `X 3` between `Φ` and `Ψ`!
  -- Specifically, `X 3 = (a0 - b0 * Φ) / (b1 * Φ - a1) = (d0 - c0 * Ψ) / (c1 * Ψ - d1)`!
  -- Cross-multiply:
  --   `(a0 - b0 * Φ) * (c1 * Ψ - d1) = (b1 * Φ - a1) * (d0 - c0 * Ψ)`
  -- i.e. `Φ = (U * Ψ + V) / (W * Ψ + Z)` where `U, V, W, Z ∈ MvPolynomial (Fin 4) K` are FREE OF `X 3`!
  -- Specifically:
  --   `U := a0 * c1 - a1 * c0`, `V := a1 * d0 - a0 * d1`,
  --   `W := b0 * c1 - b1 * c0`, `Z := b1 * d0 - b0 * d1`!
  -- CHECK: `U * Z - V * W = (a0 * b1 - a1 * b0) * (c1 * d0 - c0 * d1) ≠ 0` (since `hΦ3 ≠ 0, hΨ3 ≠ 0`!)!
  -- Now differentiate `Φ = (U * Ψ + V) / (W * Ψ + Z)` wrt `j ∈ {0, 1, 2}`:
  --   `pderivFrac j Φ = ((U * Z - V * W) * pderivFrac j Ψ + (W_j ... Ψ^2 + ...)) / (W * Ψ + Z)^2`!
  -- Compare with `pderivFrac j Φ = (pderivFrac 3 Φ / pderivFrac 3 Ψ) * pderivFrac j Ψ`
  --   `= ((U * Z - V * W) / (W * Ψ + Z)^2) * pderivFrac j Ψ`!!
  -- THE `pderivFrac j Ψ` TERMS CANCEL IDENTICALLY, LEAVING:
  --   **`pderivFrac j (U / Z) * Ψ^2 + ... = 0`** as a quadratic in `Ψ` (whose coeffs are FREE of `X 3`, while `pderivFrac 3 Ψ ≠ 0`!)!
  -- HENCE ALL RATIOS `U : V : W : Z` HAVE ZERO DERIVATIVE IN `j = 0, 1, 2` (AND `j = 3`)!
  -- BY `exists_eq_algebraMap_of_pderivFrac_eq_zero`, ALL RATIOS `U : V : W : Z` ARE **CONSTANTS IN `K`**!!
  set a1 := pderiv 3 a; set a0 := evalVarZero 3 a
  set b1 := pderiv 3 b; set b0 := evalVarZero 3 b
  set c1 := pderiv 3 c; set c0 := evalVarZero 3 c
  set d1 := pderiv 3 d; set d0 := evalVarZero 3 d
  have ha_eq : a = a1 * X 3 + a0 := eq_pderiv_mul_X_add_of_deg_le_one (ha 3)
  have hb_eq : b = b1 * X 3 + b0 := eq_pderiv_mul_X_add_of_deg_le_one (hb 3)
  have hc_eq : c = c1 * X 3 + c0 := eq_pderiv_mul_X_add_of_deg_le_one (hc 3)
  have hd_eq : d = d1 * X 3 + d0 := eq_pderiv_mul_X_add_of_deg_le_one (hd 3)
  -- `U, V, W, Z` (all free of `X 3`):
  let U : MvPolynomial (Fin 4) K := a0 * c1 - a1 * c0
  let V : MvPolynomial (Fin 4) K := a1 * d0 - a0 * d1
  let W : MvPolynomial (Fin 4) K := b0 * c1 - b1 * c0
  let Z : MvPolynomial (Fin 4) K := b1 * d0 - b0 * d1
  have h3not : ∀ Q ∈ ({U, V, W, Z} : Finset (MvPolynomial (Fin 4) K)), (3 : Fin 4) ∉ Q.vars := by
    have hna1 : (3 : Fin 4) ∉ a1.vars := notMem_vars_pderiv_of_deg_le_one (ha 3)
    have hna0 : (3 : Fin 4) ∉ a0.vars := notMem_vars_evalVarZero 3 a
    have hnb1 : (3 : Fin 4) ∉ b1.vars := notMem_vars_pderiv_of_deg_le_one (hb 3)
    have hnb0 : (3 : Fin 4) ∉ b0.vars := notMem_vars_evalVarZero 3 b
    have hnc1 : (3 : Fin 4) ∉ c1.vars := notMem_vars_pderiv_of_deg_le_one (hc 3)
    have hnc0 : (3 : Fin 4) ∉ c0.vars := notMem_vars_evalVarZero 3 c
    have hnd1 : (3 : Fin 4) ∉ d1.vars := notMem_vars_pderiv_of_deg_le_one (hd 3)
    have hnd0 : (3 : Fin 4) ∉ d0.vars := notMem_vars_evalVarZero 3 d
    have hsub_mul : ∀ {p1 p2 q1 q2 : MvPolynomial (Fin 4) K},
        (3 : Fin 4) ∉ p1.vars → (3 : Fin 4) ∉ p2.vars →
        (3 : Fin 4) ∉ q1.vars → (3 : Fin 4) ∉ q2.vars →
        (3 : Fin 4) ∉ (p1 * p2 - q1 * q2).vars := fun hp1 hp2 hq1 hq2 h3 ↦ by
      rcases Finset.mem_union.mp (vars_sub_subset _ h3) with hL | hR
      · rcases Finset.mem_union.mp (vars_mul _ _ hL) with h1 | h2
        · exact hp1 h1
        · exact hp2 h2
      · rcases Finset.mem_union.mp (vars_mul _ _ hR) with h1 | h2
        · exact hq1 h1
        · exact hq2 h2
    intro Q hQ; simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl | rfl
    · exact hsub_mul hna0 hnc1 hna1 hnc0
    · exact hsub_mul hna1 hnd0 hna0 hnd1
    · exact hsub_mul hnb0 hnc1 hnb1 hnc0
    · exact hsub_mul hnb1 hnd0 hnb0 hnd1
  -- Key algebraic identity: `a * (W * d + Z * c) = b * (U * d + V * c)`!
  have halg : a * (W * d + Z * c) = b * (U * d + V * c) := by
    rw [ha_eq, hb_eq, hc_eq, hd_eq]; dsimp only [U, V, W, Z]; ring
  -- Non-vanishing of `U * Z - V * W = (a0 * b1 - a1 * b0) * (c1 * d0 - c0 * d1)`:
  have hdet_ab : a1 * b0 - b1 * a0 ≠ 0 := by
    intro h0; apply hΦ3
    rw [pderivFrac_div_toRat 3 a b hb0]
    have hpd_a : pderiv 3 a = a1 := rfl
    have hpd_b : pderiv 3 b = b1 := rfl
    have hnum : pderiv 3 a * b - a * pderiv 3 b = 0 := by
      rw [hpd_a, hpd_b, ha_eq, hb_eq]; linear_combination h0
    rw [← toRat_mul, ← toRat_mul, ← toRat_sub, hnum, toRat_zero, zero_div]
  have hdet_cd : d1 * c0 - c1 * d0 ≠ 0 := by
    intro h0; apply hΨ3
    rw [pderivFrac_div_toRat 3 d c hc0]
    have hpd_c : pderiv 3 c = c1 := rfl
    have hpd_d : pderiv 3 d = d1 := rfl
    have hnum : pderiv 3 d * c - d * pderiv 3 c = 0 := by
      rw [hpd_c, hpd_d, hc_eq, hd_eq]; linear_combination h0
    rw [← toRat_mul, ← toRat_mul, ← toRat_sub, hnum, toRat_zero, zero_div]
  have hUZVW : U * Z - V * W ≠ 0 := by
    have hfac : U * Z - V * W = (a1 * b0 - b1 * a0) * (d1 * c0 - c1 * d0) := by
      dsimp only [U, V, W, Z]; ring
    rw [hfac]; exact mul_ne_zero hdet_ab hdet_cd
  have hW_or_Z : W ≠ 0 ∨ Z ≠ 0 := by
    by_contra h; push Not at h
    apply hUZVW; rw [h.1, h.2]; ring
  have hWdZc_ne : W * d + Z * c ≠ 0 := by
    intro h0
    have h1 : W * d + Z * c = -(d1 * c0 - c1 * d0) * b := by
      rw [hb_eq, hc_eq, hd_eq]; dsimp only [W, Z]; ring
    rw [h1] at h0
    exact (mul_ne_zero (neg_ne_zero.mpr hdet_cd) hb0) h0
  -- Work in `RatF (Fin 4) K`! Let `Φ := toRat a / toRat b`, `Ψ := toRat d / toRat c`!
  set Φ : RatF (Fin 4) K := toRat a / toRat b
  set Ψ : RatF (Fin 4) K := toRat d / toRat c
  have hden_ne : toRat W * Ψ + toRat Z ≠ 0 := by
    have heq : toRat W * Ψ + toRat Z = toRat (W * d + Z * c) / toRat c := by
      dsimp only [Ψ]; rw [toRat_add, toRat_mul, toRat_mul]
      have hc' : toRat c ≠ 0 := toRat_ne_zero_iff.mpr hc0
      field_simp [hc']
    rw [heq]; exact div_ne_zero (toRat_ne_zero_iff.mpr hWdZc_ne) (toRat_ne_zero_iff.mpr hc0)
  have hΦ_mob : Φ = (toRat U * Ψ + toRat V) / (toRat W * Ψ + toRat Z) := by
    have h1 : toRat a * (toRat W * toRat d + toRat Z * toRat c) =
        toRat b * (toRat U * toRat d + toRat V * toRat c) := by
      simpa only [toRat_mul, toRat_add] using congrArg toRat halg
    have hb' : toRat b ≠ 0 := toRat_ne_zero_iff.mpr hb0
    have hc' : toRat c ≠ 0 := toRat_ne_zero_iff.mpr hc0
    dsimp only [Φ, Ψ]
    rw [div_eq_div_iff hb' hden_ne]
    refine mul_right_cancel₀ hc' ?_
    have hmul1 : (toRat W * (toRat d / toRat c) + toRat Z) * toRat c =
        toRat W * toRat d + toRat Z * toRat c := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hc']
    have hmul2 : (toRat U * (toRat d / toRat c) + toRat V) * toRat c =
        toRat U * toRat d + toRat V * toRat c := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hc']
    rw [mul_assoc, hmul1, mul_comm (toRat U * (toRat d / toRat c) + toRat V), mul_assoc, hmul2]
    exact h1
  -- Differentiate `hΦ_mob` wrt ANY `j : Fin 4`!
  have hpd_mob : ∀ j : Fin 4,
      pderivFrac j Φ =
        ((toRat U * toRat Z - toRat V * toRat W) * pderivFrac j Ψ +
         ((pderivFrac j (toRat U) * toRat W - toRat U * pderivFrac j (toRat W)) * Ψ ^ 2 +
          (pderivFrac j (toRat U) * toRat Z - toRat U * pderivFrac j (toRat Z) +
           pderivFrac j (toRat V) * toRat W - toRat V * pderivFrac j (toRat W)) * Ψ +
          (pderivFrac j (toRat V) * toRat Z - toRat V * pderivFrac j (toRat Z)))) /
        (toRat W * Ψ + toRat Z) ^ 2 := by
    intro j
    conv_lhs => rw [hΦ_mob]
    rw [pderivFrac_div j _ _, pderivFrac_add, pderivFrac_add, pderivFrac_mul, pderivFrac_mul]
    congr 1; ring
  -- At `j = 3`: `U, V, W, Z` have zero `pderiv 3`, so `pderivFrac 3 Φ = (UZ - VW) * pderivFrac 3 Ψ / (W Ψ + Z)^2`!
  have hpd3_zero : ∀ Q ∈ ({U, V, W, Z} : Finset (MvPolynomial (Fin 4) K)), pderivFrac 3 (toRat Q) = 0 := by
    intro Q hQ
    rw [pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars (h3not Q hQ), toRat_zero]
  have hpd3_Φ : pderivFrac 3 Φ = (toRat U * toRat Z - toRat V * toRat W) * pderivFrac 3 Ψ /
      (toRat W * Ψ + toRat Z) ^ 2 := by
    rw [hpd_mob 3, hpd3_zero U (by simp), hpd3_zero V (by simp), hpd3_zero W (by simp), hpd3_zero Z (by simp)]
    ring
  -- Combine `hpar j`, `hpd_mob j`, and `hpd3_Φ`: the quadratic polynomial in `Ψ` vanishes identically!
  have hquad0 : ∀ j : Fin 4,
      (pderivFrac j (toRat U) * toRat W - toRat U * pderivFrac j (toRat W)) * Ψ ^ 2 +
      (pderivFrac j (toRat U) * toRat Z - toRat U * pderivFrac j (toRat Z) +
       pderivFrac j (toRat V) * toRat W - toRat V * pderivFrac j (toRat W)) * Ψ +
      (pderivFrac j (toRat V) * toRat Z - toRat V * pderivFrac j (toRat Z)) = 0 := by
    intro j
    have hp := hpar j
    rw [hpd_mob j, hpd3_Φ] at hp
    have hden2 : (toRat W * Ψ + toRat Z) ^ 2 ≠ 0 := pow_ne_zero 2 hden_ne
    have hnum : ((toRat U * toRat Z - toRat V * toRat W) * pderivFrac j Ψ +
         ((pderivFrac j (toRat U) * toRat W - toRat U * pderivFrac j (toRat W)) * Ψ ^ 2 +
          (pderivFrac j (toRat U) * toRat Z - toRat U * pderivFrac j (toRat Z) +
           pderivFrac j (toRat V) * toRat W - toRat V * pderivFrac j (toRat W)) * Ψ +
          (pderivFrac j (toRat V) * toRat Z - toRat V * pderivFrac j (toRat Z)))) * pderivFrac 3 Ψ =
        (toRat U * toRat Z - toRat V * toRat W) * pderivFrac 3 Ψ * pderivFrac j Ψ := by
      have h' := congrArg (· * (toRat W * Ψ + toRat Z) ^ 2) hp
      rw [mul_right_comm, div_mul_cancel₀ _ hden2, mul_right_comm, div_mul_cancel₀ _ hden2] at h'
      exact h'
    refine mul_right_cancel₀ hΨ3 ?_
    linear_combination hnum
  -- Helper: if `α * Ψ^2 + β * Ψ + γ = 0` with `pderivFrac 3 α = pderivFrac 3 β = pderivFrac 3 γ = 0`
  -- and `pderivFrac 3 Ψ ≠ 0`, then `α = β = γ = 0`!
  have hvan_quad : ∀ α β γ : RatF (Fin 4) K,
      pderivFrac 3 α = 0 → pderivFrac 3 β = 0 → pderivFrac 3 γ = 0 →
      α * Ψ ^ 2 + β * Ψ + γ = 0 → α = 0 ∧ β = 0 ∧ γ = 0 := by
    intro α β γ hα3 hβ3 hγ3 h0
    have hd1 := congrArg (pderivFrac 3) h0
    rw [pderivFrac_zero, pderivFrac_add, pderivFrac_add, pderivFrac_mul, pderivFrac_mul,
      hα3, hβ3, hγ3, zero_mul, zero_mul, zero_add, zero_add, add_zero,
      show Ψ ^ 2 = Ψ * Ψ from sq Ψ, pderivFrac_mul] at hd1
    have hlin : 2 * α * Ψ + β = 0 := by
      refine mul_right_cancel₀ hΨ3 ?_
      linear_combination hd1
    have hd2 := congrArg (pderivFrac 3) hlin
    have hpd2 : pderivFrac 3 (2 : RatF (Fin 4) K) = 0 := by
      rw [show (2 : RatF (Fin 4) K) = algebraMap K _ 2 from (map_ofNat (algebraMap K _) 2).symm,
        pderivFrac_C]
    rw [pderivFrac_zero, pderivFrac_add, pderivFrac_mul, pderivFrac_mul,
      hpd2, hα3, hβ3] at hd2
    have h2α : 2 * α = 0 := by
      refine mul_right_cancel₀ hΨ3 ?_
      linear_combination hd2
    have hα0 : α = 0 := (mul_eq_zero.mp h2α).resolve_left two_ne_zero
    have hβ0 : β = 0 := by rw [hα0] at hlin; linear_combination hlin
    have hγ0 : γ = 0 := by rw [hα0, hβ0] at h0; linear_combination h0
    exact ⟨hα0, hβ0, hγ0⟩
  have hpd3_pdj : ∀ (j : Fin 4) (Q : MvPolynomial (Fin 4) K), (3 : Fin 4) ∉ Q.vars →
      pderivFrac 3 (pderivFrac j (toRat Q)) = 0 := by
    intro j Q hQ3
    rw [pderivFrac_toRat, pderivFrac_toRat,
      pderiv_eq_zero_of_notMem_vars (fun h ↦ hQ3 (vars_pderiv_subset j Q h)), toRat_zero]
  have hpd3_comb : ∀ (j : Fin 4) (P1 P2 : MvPolynomial (Fin 4) K),
      (3 : Fin 4) ∉ P1.vars → (3 : Fin 4) ∉ P2.vars →
      pderivFrac 3 (pderivFrac j (toRat P1) * toRat P2 - toRat P1 * pderivFrac j (toRat P2)) = 0 := by
    intro j P1 P2 h1 h2
    rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_mul,
      hpd3_pdj j P1 h1, hpd3_pdj j P2 h2,
      pderivFrac_toRat 3 P1, pderiv_eq_zero_of_notMem_vars h1, toRat_zero,
      pderivFrac_toRat 3 P2, pderiv_eq_zero_of_notMem_vars h2, toRat_zero]
    ring
  -- Deduce `pderivFrac j (toRat P1) * toRat P2 = toRat P1 * pderivFrac j (toRat P2)` for ALL pairs among `{U, V, W, Z}`!
  have hcoeffs : ∀ j : Fin 4,
      (pderivFrac j (toRat U) * toRat W - toRat U * pderivFrac j (toRat W) = 0) ∧
      (pderivFrac j (toRat U) * toRat Z - toRat U * pderivFrac j (toRat Z) +
       pderivFrac j (toRat V) * toRat W - toRat V * pderivFrac j (toRat W) = 0) ∧
      (pderivFrac j (toRat V) * toRat Z - toRat V * pderivFrac j (toRat Z) = 0) := fun j ↦ by
    refine hvan_quad _ _ _
      (hpd3_comb j U W (h3not U (by simp)) (h3not W (by simp)))
      (?_)
      (hpd3_comb j V Z (h3not V (by simp)) (h3not Z (by simp)))
      (hquad0 j)
    have h1 := hpd3_comb j U Z (h3not U (by simp)) (h3not Z (by simp))
    have h2 := hpd3_comb j V W (h3not V (by simp)) (h3not W (by simp))
    have hsum : (pderivFrac j (toRat U) * toRat Z - toRat U * pderivFrac j (toRat Z) +
        pderivFrac j (toRat V) * toRat W - toRat V * pderivFrac j (toRat W)) =
        (pderivFrac j (toRat U) * toRat Z - toRat U * pderivFrac j (toRat Z)) +
        (pderivFrac j (toRat V) * toRat W - toRat V * pderivFrac j (toRat W)) := by ring
    rw [hsum, pderivFrac_add, h1, h2, add_zero]
  -- Pick a nonzero denominator among `{W, Z}` (`hW_or_Z`) and prove ALL 4 ratios are constants in `K`!
  have hconst_of_ratio : ∀ (P1 P2 : MvPolynomial (Fin 4) K), P2 ≠ 0 →
      (∀ j : Fin 4, pderivFrac j (toRat P1) * toRat P2 = toRat P1 * pderivFrac j (toRat P2)) →
      ∃ κ : K, toRat P1 = toRat (C κ) * toRat P2 := by
    intro P1 P2 hP2 hpd
    have hpd0 : ∀ j : Fin 4, pderivFrac j (toRat P1 / toRat P2) = 0 := fun j ↦ by
      rw [pderivFrac_div j _ _, hpd j, sub_self, zero_div]
    obtain ⟨κ, hκ⟩ := exists_eq_algebraMap_of_pderivFrac_eq_zero hpd0
    refine ⟨κ, ?_⟩
    have hP2' : toRat P2 ≠ 0 := toRat_ne_zero_iff.mpr hP2
    rw [div_eq_iff hP2'] at hκ
    rw [hκ]; rfl
  have hWZ_pd : ∀ j : Fin 4, pderivFrac j (toRat W) * toRat Z = toRat W * pderivFrac j (toRat Z) := by
    intro j
    obtain ⟨h1, h2, h3⟩ := hcoeffs j
    have hdet' : toRat U * toRat Z - toRat V * toRat W ≠ 0 := by
      rw [← toRat_mul, ← toRat_mul, ← toRat_sub]
      exact toRat_ne_zero_iff.mpr hUZVW
    have hprod : (toRat U * toRat Z - toRat V * toRat W) *
        (pderivFrac j (toRat W) * toRat Z - toRat W * pderivFrac j (toRat Z)) = 0 := by
      linear_combination -toRat Z ^ 2 * h1 + toRat W * toRat Z * h2 - toRat W ^ 2 * h3
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hdet')
  -- Now get ALL FOUR ratios against the nonzero one (`W ≠ 0` or `Z ≠ 0`)!
  rcases hW_or_Z with hW | hZ
  · obtain ⟨p, hp⟩ := hconst_of_ratio U W hW (fun j ↦ sub_eq_zero.mp (hcoeffs j).1)
    obtain ⟨s, hs⟩ := hconst_of_ratio Z W hW (fun j ↦ by linear_combination -hWZ_pd j)
    have hVW_pd : ∀ j : Fin 4, pderivFrac j (toRat V) * toRat W = toRat V * pderivFrac j (toRat W) := fun j ↦ by
      obtain ⟨h1, h2, _⟩ := hcoeffs j
      have hUZ : pderivFrac j (toRat U) * toRat Z - toRat U * pderivFrac j (toRat Z) = 0 := by
        have hW' : toRat W ≠ 0 := toRat_ne_zero_iff.mpr hW
        refine mul_right_cancel₀ hW' ?_
        linear_combination toRat Z * h1 + toRat U * sub_eq_zero.mpr (hWZ_pd j)
      linear_combination h2 - hUZ
    obtain ⟨q, hq⟩ := hconst_of_ratio V W hW hVW_pd
    refine ⟨p, q, 1, s, ?_, ?_⟩
    · intro h0
      have hdet' : toRat U * toRat Z - toRat V * toRat W ≠ 0 := by
        rw [← toRat_mul, ← toRat_mul, ← toRat_sub]; exact toRat_ne_zero_iff.mpr hUZVW
      apply hdet'
      rw [hp, hq, hs]
      have hC0 : toRat (C (p * s - q * 1) : MvPolynomial (Fin 4) K) = 0 := by rw [h0, map_zero, toRat_zero]
      simp only [map_sub, map_mul, map_one, toRat_sub, toRat_mul, toRat_one] at hC0
      linear_combination toRat W ^ 2 * hC0
    · have h1 : toRat a * (toRat W * toRat d + toRat Z * toRat c) =
          toRat b * (toRat U * toRat d + toRat V * toRat c) := by
        simpa only [toRat_mul, toRat_add] using congrArg toRat halg
      rw [hp, hq, hs] at h1
      have hW' : toRat W ≠ 0 := toRat_ne_zero_iff.mpr hW
      refine mul_right_cancel₀ hW' ?_
      rw [C_1, toRat_one]
      linear_combination h1
  · obtain ⟨q, hq⟩ := hconst_of_ratio V Z hZ (fun j ↦ sub_eq_zero.mp (hcoeffs j).2.2)
    obtain ⟨r, hr⟩ := hconst_of_ratio W Z hZ hWZ_pd
    have hUZ_pd : ∀ j : Fin 4, pderivFrac j (toRat U) * toRat Z = toRat U * pderivFrac j (toRat Z) := fun j ↦ by
      obtain ⟨_, h2, h3⟩ := hcoeffs j
      have hVW : pderivFrac j (toRat V) * toRat W - toRat V * pderivFrac j (toRat W) = 0 := by
        have hZ' : toRat Z ≠ 0 := toRat_ne_zero_iff.mpr hZ
        refine mul_right_cancel₀ hZ' ?_
        linear_combination toRat W * h3 - toRat V * sub_eq_zero.mpr (hWZ_pd j)
      linear_combination h2 - hVW
    obtain ⟨p, hp⟩ := hconst_of_ratio U Z hZ hUZ_pd
    refine ⟨p, q, r, 1, ?_, ?_⟩
    · intro h0
      have hdet' : toRat U * toRat Z - toRat V * toRat W ≠ 0 := by
        rw [← toRat_mul, ← toRat_mul, ← toRat_sub]; exact toRat_ne_zero_iff.mpr hUZVW
      apply hdet'
      rw [hp, hq, hr]
      have hC0 : toRat (C (p * 1 - q * r) : MvPolynomial (Fin 4) K) = 0 := by rw [h0, map_zero, toRat_zero]
      simp only [map_sub, map_mul, map_one, toRat_sub, toRat_mul, toRat_one] at hC0
      linear_combination toRat Z ^ 2 * hC0
    · have h1 : toRat a * (toRat W * toRat d + toRat Z * toRat c) =
          toRat b * (toRat U * toRat d + toRat V * toRat c) := by
        simpa only [toRat_mul, toRat_add] using congrArg toRat halg
      rw [hp, hq, hr] at h1
      have hZ' : toRat Z ≠ 0 := toRat_ne_zero_iff.mpr hZ
      refine mul_right_cancel₀ hZ' ?_
      rw [C_1, toRat_one]
      linear_combination h1

end

end IntegrableSystems.CubeType.O2DirectPhase3
