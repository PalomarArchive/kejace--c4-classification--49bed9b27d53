module

public import IntegrableSystems.Classification.O2Direct.ParityRank2Pivot1Base
public import IntegrableSystems.Classification.O2Direct.ParityRank2Mob

/-!
# Transport and the odd-tuple PDE

Part 1 of `ParityRank2Pivot1`. Helpers live in `ParityRank2Pivot1Proof`; the original public theorem
retains its namespace and signature.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial Matrix
open ParityPencil ParityPencilData CornerReversal O2ListLevelTwist HomRedFactor O2Thm5Statement

noncomputable section

variable {K : Type*} [Field K]

namespace ParityRank2Pivot1Proof

/-! ## 1. Auxiliary lemmas: `ratPerm`, `IsLowerRank4` transport, and coprime multi-affine fractions -/

abbrev rawIdx : Fin 4 → Fin 4 → Fin 11 := upperRaw

theorem toRat_C_eq {σ : Type*} (c : K) :
    toRat (C c : MvPolynomial σ K) = algebraMap K (RatF σ K) c :=
  (IsScalarTower.algebraMap_apply K (MvPolynomial σ K) (RatF σ K) c).symm

omit [Field K] in
theorem rawIdx_123_inj : ∀ (u : Fin 4) (a b : Fin 8),
    a ∈ ({1, 2, 3} : Finset (Fin 8)) → b ∈ ({1, 2, 3} : Finset (Fin 8)) →
    (if a = 1 then rawIdx u 1 else if a = 2 then rawIdx u 2 else if a = 3 then rawIdx u 3 else 0) =
    (if b = 1 then rawIdx u 1 else if b = 2 then rawIdx u 2 else if b = 3 then rawIdx u 3 else 0) →
    a = b := by
  decide

omit [Field K] in
theorem f6_123_inj : ∀ a ∈ ({1, 2, 3} : Finset (Fin 8)), ∀ b ∈ ({1, 2, 3} : Finset (Fin 8)),
    (if a = 1 then (6 : Fin 11) else if a = 2 then 8 else if a = 3 then 10 else 0) =
    (if b = 1 then (6 : Fin 11) else if b = 2 then 8 else if b = 3 then 10 else 0) → a = b := by
  decide

omit [Field K] in
theorem f4_123_inj : ∀ a ∈ ({1, 2, 3} : Finset (Fin 8)), ∀ b ∈ ({1, 2, 3} : Finset (Fin 8)),
    (if a = 1 then (5 : Fin 11) else if a = 2 then 6 else if a = 3 then 7 else 0) =
    (if b = 1 then (5 : Fin 11) else if b = 2 then 6 else if b = 3 then 7 else 0) → a = b := by
  decide

theorem rename_aeval_eq {σ τ : Type*} (e : τ → τ) (g : σ → MvPolynomial τ K) (p : MvPolynomial σ K) :
    rename e (aeval g p) = aeval (fun i ↦ rename e (g i)) p := by
  have h : (rename (R := K) e).comp (aeval g) = aeval (fun i ↦ rename e (g i)) :=
    MvPolynomial.algHom_ext fun i ↦ by simp
  exact AlgHom.congr_fun h p

theorem pderiv_rename_of_injOn_gen {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {f : σ → τ} {S : Finset σ}
    (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    {Q : MvPolynomial σ K} (hQ : Q.vars ⊆ S) {s : σ} (hs : s ∈ S) :
    pderiv (f s) (rename f Q) = rename f (pderiv s Q) := by
  classical
  rw [as_sum Q, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [rename_monomial, pderiv_monomial, pderiv_monomial, rename_monomial]
  have hval : Finsupp.mapDomain f m (f s) = m s := by
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
    by_cases hms : s ∈ m.support
    · rw [Finset.sum_eq_single s
        (fun a ha has ↦ by
          rw [Finsupp.single_eq_of_ne]
          intro hfeq
          exact has (hinj a (hQ ((mem_vars_iff_mem_support a).mpr ⟨m, hm, ha⟩)) s hs hfeq.symm))
        (fun h ↦ absurd hms h), Finsupp.single_eq_same]
    · rw [Finset.sum_eq_zero]
      · exact (Finsupp.notMem_support_iff.mp hms).symm
      · intro a ha
        rw [Finsupp.single_eq_of_ne]
        intro hfeq
        exact hms (hinj a (hQ ((mem_vars_iff_mem_support a).mpr ⟨m, hm, ha⟩)) s hs hfeq.symm ▸ ha)
  rw [hval]
  by_cases hms0 : m s = 0
  · simp [hms0]
  · have hsub : Finsupp.mapDomain f m - Finsupp.single (f s) 1 =
        Finsupp.mapDomain f (m - Finsupp.single s 1) := by
      have hm_eq : m - Finsupp.single s 1 + Finsupp.single s 1 = m := by
        ext a; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases ha : a = s
        · subst ha; simp; omega
        · simp [Ne.symm ha]
      conv_lhs => rw [← hm_eq, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      exact add_tsub_cancel_right _ _
    rw [hsub]

theorem prod_div_sdiff_eq_prod_ite {σ : Type*} [DecidableEq σ] {n : ℕ}
    {T S : Finset σ} (hST : S ⊆ T) (f : σ → RatF (Fin n) K) :
    (∏ v ∈ S, f v) / (∏ v ∈ T \ S, f v) = ∏ v ∈ T, (if v ∈ S then f v else (f v)⁻¹) := by
  have hpart : ∏ v ∈ T, (if v ∈ S then f v else (f v)⁻¹) =
      (∏ v ∈ S, (if v ∈ S then f v else (f v)⁻¹)) * (∏ v ∈ T \ S, (if v ∈ S then f v else (f v)⁻¹)) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hST]
  have h1 : ∏ v ∈ S, (if v ∈ S then f v else (f v)⁻¹) = ∏ v ∈ S, f v :=
    Finset.prod_congr rfl fun v hv ↦ by simp [hv]
  have h2 : ∏ v ∈ T \ S, (if v ∈ S then f v else (f v)⁻¹) = ∏ v ∈ T \ S, (f v)⁻¹ :=
    Finset.prod_congr rfl fun v hv ↦ by simp [(Finset.mem_sdiff.mp hv).2]
  rw [hpart, h1, h2, Finset.prod_inv_distrib, div_eq_mul_inv]

theorem mul_single_supp_of_prod {A B : MvPolynomial (Fin 8) K} (hAB : A * B ≠ 0)
    (hsing : ∀ m₁ ∈ (A * B).support, ∀ m₂ ∈ (A * B).support, m₁ = m₂) :
    (∀ m₁ ∈ A.support, ∀ m₂ ∈ A.support, m₁ = m₂) ∧
    (∀ m₁ ∈ B.support, ∀ m₂ ∈ B.support, m₁ = m₂) := by
  have hbase_inj : ∀ (B₀ : ℕ) (n : ℕ) (f g : ℕ → ℕ),
      (∀ i < n, f i < B₀) → (∀ i < n, g i < B₀) →
      ∑ i ∈ Finset.range n, f i * B₀ ^ i = ∑ i ∈ Finset.range n, g i * B₀ ^ i →
      ∀ i < n, f i = g i := by
    intro B₀ n
    induction n with
    | zero => intro _ _ _ _ _ _ hi; omega
    | succ n ih =>
      intro f g hf hg hsum i hi
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hsum
      simp only [pow_zero, mul_one, pow_succ, ← mul_assoc, ← Finset.sum_mul] at hsum
      have hB0 : 0 < B₀ := by have := hf 0 (by omega); omega
      have h0 : f 0 = g 0 := by
        have hmod := congrArg (· % B₀) hsum
        have hf0 := hf 0 (by omega)
        have hg0 := hg 0 (by omega)
        rw [Nat.mul_comm _ B₀, Nat.mul_comm _ B₀] at hmod
        rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hf0, Nat.mod_eq_of_lt hg0] at hmod
        exact hmod
      have hrest : ∑ x ∈ Finset.range n, f (x + 1) * B₀ ^ x =
          ∑ x ∈ Finset.range n, g (x + 1) * B₀ ^ x := by
        rw [h0] at hsum
        exact Nat.eq_of_mul_eq_mul_right hB0 (Nat.add_right_cancel hsum)
      cases i with
      | zero => exact h0
      | succ k =>
        exact ih (fun j ↦ f (j + 1)) (fun j ↦ g (j + 1))
          (fun j hj ↦ hf (j + 1) (by omega)) (fun j hj ↦ hg (j + 1) (by omega)) hrest k (by omega)
  have hle_one_w : ∀ (U V : MvPolynomial (Fin 8) K) (w : (Fin 8 →₀ ℕ) → ℕ),
      U * V ≠ 0 →
      (∀ m₁ ∈ (U * V).support, ∀ m₂ ∈ (U * V).support, m₁ = m₂) →
      (∀ a b, w (a + b) = w a + w b) →
      (∀ a ∈ U.support, ∀ b ∈ U.support, w a = w b → a = b) →
      (∀ a ∈ V.support, ∀ b ∈ V.support, w a = w b → a = b) →
      ∀ m₁ ∈ U.support, ∀ m₂ ∈ U.support, m₁ = m₂ := by
    intro U V w hUV hUVs hw_add hUinj hVinj
    have hU0 : U ≠ 0 := left_ne_zero_of_mul hUV
    have hV0 : V ≠ 0 := right_ne_zero_of_mul hUV
    have hUw_ne : (U.support.image w).Nonempty :=
      (Finset.nonempty_of_ne_empty (MvPolynomial.support_eq_empty.not.mpr hU0)).image w
    have hVw_ne : (V.support.image w).Nonempty :=
      (Finset.nonempty_of_ne_empty (MvPolynomial.support_eq_empty.not.mpr hV0)).image w
    obtain ⟨uMin, huMin, huMin_w⟩ := Finset.mem_image.mp (Finset.min'_mem _ hUw_ne)
    obtain ⟨uMax, huMax, huMax_w⟩ := Finset.mem_image.mp (Finset.max'_mem _ hUw_ne)
    obtain ⟨vMin, hvMin, hvMin_w⟩ := Finset.mem_image.mp (Finset.min'_mem _ hVw_ne)
    obtain ⟨vMax, hvMax, hvMax_w⟩ := Finset.mem_image.mp (Finset.max'_mem _ hVw_ne)
    have hmin_supp : uMin + vMin ∈ (U * V).support := by
      rw [mem_support_iff, MvPolynomial.coeff_mul, Finset.sum_eq_single (uMin, vMin)]
      · exact mul_ne_zero (mem_support_iff.mp huMin) (mem_support_iff.mp hvMin)
      · rintro ⟨a, b⟩ hab hne; by_contra hnz
        have haM := mem_support_iff.mpr (left_ne_zero_of_mul hnz)
        have hbM := mem_support_iff.mpr (right_ne_zero_of_mul hnz)
        have ha : w uMin ≤ w a := by rw [huMin_w]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ haM)
        have hb : w vMin ≤ w b := by rw [hvMin_w]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hbM)
        have hsum : w a + w b = w uMin + w vMin := by
          rw [← hw_add, ← hw_add, Finset.mem_antidiagonal.mp hab]
        exact hne (Prod.ext (hUinj a haM uMin huMin (by omega)) (hVinj b hbM vMin hvMin (by omega)))
      · intro h; exfalso; exact h (Finset.mem_antidiagonal.mpr rfl)
    have hmax_supp : uMax + vMax ∈ (U * V).support := by
      rw [mem_support_iff, MvPolynomial.coeff_mul, Finset.sum_eq_single (uMax, vMax)]
      · exact mul_ne_zero (mem_support_iff.mp huMax) (mem_support_iff.mp hvMax)
      · rintro ⟨a, b⟩ hab hne; by_contra hnz
        have haM := mem_support_iff.mpr (left_ne_zero_of_mul hnz)
        have hbM := mem_support_iff.mpr (right_ne_zero_of_mul hnz)
        have ha : w a ≤ w uMax := by rw [huMax_w]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ haM)
        have hb : w b ≤ w vMax := by rw [hvMax_w]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hbM)
        have hsum : w a + w b = w uMax + w vMax := by
          rw [← hw_add, ← hw_add, Finset.mem_antidiagonal.mp hab]
        exact hne (Prod.ext (hUinj a haM uMax huMax (by omega)) (hVinj b hbM vMax hvMax (by omega)))
      · intro h; exfalso; exact h (Finset.mem_antidiagonal.mpr rfl)
    have heq_mm := hUVs _ hmin_supp _ hmax_supp
    have hle1 : w uMin ≤ w uMax := by rw [huMin_w]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ huMax)
    have hle2 : w vMin ≤ w vMax := by rw [hvMin_w]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hvMax)
    have hw_eq : w uMin + w vMin = w uMax + w vMax := by rw [← hw_add, ← hw_add, heq_mm]
    intro m₁ hm₁ m₂ hm₂
    have h1a : w uMin ≤ w m₁ := by rw [huMin_w]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hm₁)
    have h1b : w m₁ ≤ w uMax := by rw [huMax_w]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hm₁)
    have h2a : w uMin ≤ w m₂ := by rw [huMin_w]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hm₂)
    have h2b : w m₂ ≤ w uMax := by rw [huMax_w]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hm₂)
    exact hUinj m₁ hm₁ m₂ hm₂ (by omega)
  have hle_one : ∀ (U V : MvPolynomial (Fin 8) K), U * V ≠ 0 →
      (∀ m₁ ∈ (U * V).support, ∀ m₂ ∈ (U * V).support, m₁ = m₂) →
      ∀ m₁ ∈ U.support, ∀ m₂ ∈ U.support, m₁ = m₂ := by
    intro U V hUV hUVs
    let B₀ : ℕ := U.totalDegree + V.totalDegree + 2
    let w : (Fin 8 →₀ ℕ) → ℕ := fun m ↦ ∑ i : Fin 8, m i * B₀ ^ i.val
    have hw_add : ∀ a b, w (a + b) = w a + w b := fun a b ↦ by
      simp only [w, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
    have hlt_U : ∀ m ∈ U.support, ∀ i : Fin 8, m i < B₀ := fun m hm i ↦ by
      have hle : m i ≤ m.sum fun _ k ↦ k := by
        by_cases hi : i ∈ m.support
        · exact Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _) hi
        · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
      have htd : m.sum (fun _ k ↦ k) ≤ U.totalDegree :=
        Finset.le_sup (f := fun s : Fin 8 →₀ ℕ ↦ s.sum fun _ k ↦ k) hm
      omega
    have hlt_V : ∀ m ∈ V.support, ∀ i : Fin 8, m i < B₀ := fun m hm i ↦ by
      have hle : m i ≤ m.sum fun _ k ↦ k := by
        by_cases hi : i ∈ m.support
        · exact Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _) hi
        · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
      have htd : m.sum (fun _ k ↦ k) ≤ V.totalDegree :=
        Finset.le_sup (f := fun s : Fin 8 →₀ ℕ ↦ s.sum fun _ k ↦ k) hm
      omega
    have hw_inj : ∀ a b : Fin 8 →₀ ℕ, (∀ i, a i < B₀) → (∀ i, b i < B₀) → w a = w b → a = b := by
      intro a b ha hb hweq
      let fa : ℕ → ℕ := fun k ↦ if hk : k < 8 then a ⟨k, hk⟩ else 0
      let fb : ℕ → ℕ := fun k ↦ if hk : k < 8 then b ⟨k, hk⟩ else 0
      have hsum_eq : ∀ (m : Fin 8 →₀ ℕ),
          ∑ k ∈ Finset.range 8, (if hk : k < 8 then m ⟨k, hk⟩ else 0) * B₀ ^ k = w m := fun m ↦ by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
      have heq := hbase_inj B₀ 8 fa fb
        (fun i hi ↦ by simp [fa, hi]; exact ha ⟨i, hi⟩)
        (fun i hi ↦ by simp [fb, hi]; exact hb ⟨i, hi⟩)
        (by rw [hsum_eq a, hsum_eq b, hweq])
      ext i; have h1 := heq i.val i.isLt; simpa [fa, fb, i.isLt] using h1
    exact hle_one_w U V w hUV hUVs hw_add
      (fun a ha b hb h ↦ hw_inj a b (hlt_U a ha) (hlt_U b hb) h)
      (fun a ha b hb h ↦ hw_inj a b (hlt_V a ha) (hlt_V b hb) h)
  exact ⟨hle_one A B hAB hsing, hle_one B A (by rwa [mul_comm]) (by simpa [mul_comm] using hsing)⟩

theorem toRat_rename_eq_aeval {σ τ : Type*} (f : σ → τ) (P : MvPolynomial σ K) :
    aeval (fun s ↦ toRat (X (f s))) P = toRat (rename f P) :=
  (toRat_rename f P).symm

theorem liftRatEmb_algebraMap {m n : ℕ} (v : Fin m → RatF (Fin n) K)
    (hinj : Function.Injective (aeval v : MvPolynomial (Fin m) K → RatF (Fin n) K)) (c : K) :
    liftRatEmb v hinj (algebraMap K (RatF (Fin m) K) c) = algebraMap K (RatF (Fin n) K) c := by
  change liftRatEmb v hinj (toRat (C c : MvPolynomial (Fin m) K)) = algebraMap K (RatF (Fin n) K) c
  rw [liftRatEmb_toRat, aeval_C]

theorem toRat_sum {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ K) :
    toRat (∑ i ∈ s, f i) = ∑ i ∈ s, toRat (f i) :=
  map_sum _ _ _

theorem toRat_prod {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ K) :
    toRat (∏ i ∈ s, f i) = ∏ i ∈ s, toRat (f i) :=
  map_prod _ _ _

theorem mem_vars_aeval {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {f : σ → MvPolynomial τ K} {P : MvPolynomial σ K} {v : τ}
    (hv : v ∈ (aeval f P).vars) : ∃ s ∈ P.vars, v ∈ (f s).vars := by
  have h1 : aeval f P = bind₁ f P := rfl
  rw [h1] at hv
  exact Finset.mem_biUnion.mp (MvPolynomial.vars_bind₁ f P hv)

theorem rename_faceMap_even_ne_zero (ℓ : Fin 4) {Q : MvPolynomial (Fin 8) K}
    (hQv : Q.vars ⊆ evenSlots) (hQ0 : Q ≠ 0) : rename (faceMap ℓ) Q ≠ 0 := by
  intro h0
  apply hQ0
  have hinj : ∀ a ∈ evenSlots, ∀ b ∈ evenSlots, faceMap ℓ a = faceMap ℓ b → a = b := by
    intro a ha b hb hab
    have ha' : a = 0 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by
      have : a ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := ha; simp at this; tauto
    have hb' : b = 0 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by
      have : b ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hb; simp at this; tauto
    fin_cases ℓ <;> rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
      first | rfl | (simp [faceMap] at hab)
  let f := faceMap ℓ
  let g : Fin 11 → Fin 8 := fun y ↦
    if y = f 0 then 0 else if y = f 4 then 4 else if y = f 5 then 5 else if y = f 6 then 6 else 0
  have hgf : ∀ x ∈ evenSlots, g (f x) = x := fun x hx ↦ by
    have : x = 0 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by
      have : x ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hx; simp at this; tauto
    rcases this with rfl | rfl | rfl | rfl
    · simp [g]
    · simp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 4 (by decide) 0 (by decide) h) (by decide)), ite_true]
    · simp only [g]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 5 (by decide) 0 (by decide) h) (by decide)),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 5 (by decide) 4 (by decide) h) (by decide)), ite_true]
    · simp only [g]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 6 (by decide) 0 (by decide) h) (by decide)),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 6 (by decide) 4 (by decide) h) (by decide)),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 6 (by decide) 5 (by decide) h) (by decide)), ite_true]
  have hcomp := congrArg (rename g) h0
  rw [map_zero, rename_rename] at hcomp
  have hid : rename (g ∘ f) Q = Q := by
    conv_rhs => rw [← aeval_X_left_apply Q]
    rw [rename_eq_aeval]
    exact aeval_congr_vars fun x hx ↦ by simp only [Function.comp_apply, hgf x (hQv hx)]
  rwa [hid] at hcomp

theorem ParityPencilData.psiCube_eq_phiCube [Infinite K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (c : Fin 8) :
    d.psiCube c = d.phiCube c :=
  (d.phiCube_eq_psiCube hirr hMA hvars hGA c).symm

theorem ParityPencilData.psiCube_den_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (c : Fin 8) :
    aeval (cubeRestrict P c) d.C_p ≠ 0 :=
  d.aeval_C_cubeRestrict_ne_zero hirr hMA hvars hGA c

def ratPerm1 (σ : Fin 8 ≃ Fin 8) : RatF (Fin 8) K →+* RatF (Fin 8) K :=
  IsFractionRing.lift (g := (algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K)).comp (rename σ).toRingHom)
    (toRat_injective.comp (rename_injective σ σ.injective))

theorem ratPerm1_toRat (σ : Fin 8 ≃ Fin 8) (Q : MvPolynomial (Fin 8) K) :
    ratPerm1 σ (toRat Q) = toRat (rename σ Q) :=
  IsFractionRing.lift_algebraMap _ _

theorem ratPerm1_C (σ : Fin 8 ≃ Fin 8) (c : K) :
    ratPerm1 σ (algebraMap K (RatF (Fin 8) K) c) = algebraMap K (RatF (Fin 8) K) c := by
  have h : algebraMap K (RatF (Fin 8) K) c = toRat (C c : MvPolynomial (Fin 8) K) := rfl
  rw [h, ratPerm1_toRat, rename_C]

theorem ratPerm1_mobRat8 (σ : Fin 8 ≃ Fin 8) (g : K × K × K × K) (t : RatF (Fin 8) K) :
    ratPerm1 σ (mobRat8 g t) = mobRat8 g (ratPerm1 σ t) := by
  simp only [mobRat8, map_div₀, map_add, map_mul, ratPerm1_C]

theorem ratPerm1_revPerm_inv (x : RatF (Fin 8) K) :
    ratPerm1 Fin.revPerm (ratPerm1 Fin.revPerm x) = x := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 8) K) x
  change ratPerm1 Fin.revPerm (ratPerm1 Fin.revPerm (toRat a / toRat b)) = toRat a / toRat b
  simp only [map_div₀, ratPerm1_toRat, rename_rename]
  have hid : (Fin.revPerm : Fin 8 → Fin 8) ∘ (Fin.revPerm : Fin 8 → Fin 8) = id := by
    ext i; fin_cases i <;> rfl
  rw [hid, rename_id]; rfl

theorem pderivFrac_ratPerm1 (σ : Fin 8 ≃ Fin 8) (i : Fin 8) (f : RatF (Fin 8) K) :
    pderivFrac i (ratPerm1 σ f) = ratPerm1 σ (pderivFrac (σ.symm i) f) := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 8) K) f
  change pderivFrac i (ratPerm1 σ (toRat a / toRat b)) =
    ratPerm1 σ (pderivFrac (σ.symm i) (toRat a / toRat b))
  have hpd : ∀ Q : MvPolynomial (Fin 8) K, pderiv i (rename σ Q) = rename σ (pderiv (σ.symm i) Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p n hp =>
      simp only [map_mul, rename_X, Derivation.leibniz, smul_eq_mul, pderiv_X, hp, Pi.single_apply]
      have heq : (σ n = i) ↔ (n = σ.symm i) := (Equiv.eq_symm_apply σ).symm
      by_cases h : n = σ.symm i
      · simp [h]
      · simp [mt heq.mp h, h]
  simp only [map_div₀, ratPerm1_toRat, pderivFrac_div, pderivFrac_toRat,
    map_sub, map_mul, map_pow, hpd]

theorem revData_Phi_eq {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P) :
    d.revData.Phi = ratPerm1 Fin.revPerm d.Psi := by
  simp only [ParityPencilData.revData, ParityPencilData.Phi, ParityPencilData.Psi, map_div₀, ratPerm1_toRat]
  rfl

theorem isLowerRank4_gl2Change {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hvars : P.vars = Finset.univ)
    {g : K × K × K × K} (hg : gdet g ≠ 0) (hr4 : d.IsLowerRank4) :
    (d.gl2Change g).IsLowerRank4 := by
  intro ⟨lam, ⟨ℓ₀, hℓ₀⟩, hsum⟩
  apply hr4
  have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 11) K) = algebraMap K (RatF (Fin 11) K) c := fun _ ↦ rfl
  have hK11 : ∀ c : K, c ≠ 0 → algebraMap K (RatF (Fin 11) K) c ≠ 0 :=
    fun c hc ↦ (map_ne_zero (algebraMap K (RatF (Fin 11) K))).mpr hc
  have hB'_ne : ∀ ℓ : Fin 4,
      algebraMap K (RatF (Fin 11) K) g.2.2.1 * d.lowerPhi ℓ + algebraMap K (RatF (Fin 11) K) g.2.2.2 ≠ 0 := by
    intro ℓ h0
    have hB_lo : toRat (rename (faceMap ℓ) d.B) ≠ 0 := by
      have hirr' := hirr
      refine toRat_ne_zero_iff.mpr (rename_faceMap_even_ne_zero ℓ d.hB_vars (d.B_ne_zero hirr hvars))
    have hB'_lo : toRat (rename (faceMap ℓ) (d.gl2Change g).B) ≠ 0 :=
      toRat_ne_zero_iff.mpr (rename_faceMap_even_ne_zero ℓ (d.gl2Change g).hB_vars
        ((d.gl2Change g).B_ne_zero (irreducible_C_mul hirr hg) (by ext v; rw [vars_C_mul_eq hg, hvars])))
    apply hB'_lo
    have hlo_eq : d.lowerPhi ℓ = toRat (rename (faceMap ℓ) d.A) / toRat (rename (faceMap ℓ) d.B) := by
      simp only [ParityPencilData.lowerPhi, ParityPencilData.phiCube]
      have hfm : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ evenSlots →
          aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) Q = toRat (rename (faceMap ℓ) Q) := by
        intro Q hQv
        have h1 : ∀ s ∈ evenSlots, cubeRestrict P ⟨ℓ.val, by omega⟩ s = toRat (X (faceMap ℓ s)) := fun s hs ↦
          cubeRestrict_lower_ne_seven P ℓ (fun h7 ↦ absurd (h7 ▸ hs) (by decide))
        rw [← toRat_rename_eq_aeval]
        exact aeval_congr_vars fun s hs ↦ h1 s (hQv hs)
      rw [hfm d.A d.hA_vars, hfm d.B d.hB_vars]
    rw [hlo_eq] at h0
    have hmul := congrArg (· * toRat (rename (faceMap ℓ) d.B)) h0
    rw [zero_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hB_lo] at hmul
    simp only [ParityPencilData.gl2Change, map_add, map_mul, rename_C, htoC]
    exact hmul
  have hlo_mob : ∀ ℓ : Fin 4, (d.gl2Change g).lowerPhi ℓ = mobRat11 g (d.lowerPhi ℓ) := by
    intro ℓ
    have hfm : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ evenSlots →
        aeval (cubeRestrict (C (gdet g) * P) ⟨ℓ.val, by omega⟩) Q =
        aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) Q := fun Q hQv ↦
      aeval_congr_vars fun s hs ↦ by
        have hs7 : s ≠ 7 := fun h7 ↦ absurd (h7 ▸ hQv hs) (by decide)
        rw [cubeRestrict_lower_ne_seven _ ℓ hs7, cubeRestrict_lower_ne_seven _ ℓ hs7]
    have hB_lo : aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) d.B ≠ 0 := by
      have hfm0 : aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) d.B = toRat (rename (faceMap ℓ) d.B) := by
        rw [← toRat_rename_eq_aeval]
        exact aeval_congr_vars fun s hs ↦
          cubeRestrict_lower_ne_seven P ℓ (fun h7 ↦ absurd (h7 ▸ d.hB_vars hs) (by decide))
      rw [hfm0]
      exact toRat_ne_zero_iff.mpr (rename_faceMap_even_ne_zero ℓ d.hB_vars (d.B_ne_zero hirr hvars))
    simp only [ParityPencilData.lowerPhi, ParityPencilData.phiCube, ParityPencilData.gl2Change,
      mobRat11, map_add, map_mul, aeval_C, hfm d.A d.hA_vars, hfm d.B d.hB_vars]
    field_simp [hB_lo]
  let sc : Fin 4 → RatF (Fin 11) K := fun ℓ ↦
    algebraMap K (RatF (Fin 11) K) (gdet g) /
      (algebraMap K (RatF (Fin 11) K) g.2.2.1 * d.lowerPhi ℓ + algebraMap K (RatF (Fin 11) K) g.2.2.2) ^ 2
  have hsc_ne : ∀ ℓ : Fin 4, sc ℓ ≠ 0 := fun ℓ ↦ div_ne_zero (hK11 _ hg) (pow_ne_zero 2 (hB'_ne ℓ))
  refine ⟨fun ℓ ↦ lam ℓ * sc ℓ, ⟨ℓ₀, mul_ne_zero hℓ₀ (hsc_ne ℓ₀)⟩, fun j ↦ ?_⟩
  have hj := hsum j
  refine (Eq.trans ?_ hj)
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hderiv : pderivFrac (evenCoord7 j) (mobRat11 g (d.lowerPhi ℓ)) = sc ℓ * d.lowerJac ℓ j := by
    simp only [mobRat11, sc, ParityPencilData.lowerJac, pderivFrac_div, pderivFrac_add, pderivFrac_mul,
      pderivFrac_C, gdet, map_sub, map_mul, zero_mul, zero_add, add_zero]
    field_simp [hB'_ne ℓ]; ring
  rw [show (d.gl2Change g).lowerJac ℓ j = pderivFrac (evenCoord7 j) ((d.gl2Change g).lowerPhi ℓ) from rfl,
    hlo_mob ℓ, hderiv]; ring

/-- Helper: Möbius substitution endomorphism `X_i ↦ mobRat g (X_i)` on `RatF (Fin n) K`. -/
def mobEmbN [CharZero K] {n : ℕ} (g : K × K × K × K) (hg : gdet g ≠ 0) :
    RatF (Fin n) K →+* RatF (Fin n) K :=
  liftRatEmb (fun i : Fin n ↦
      (algebraMap K (RatF (Fin n) K) g.1 * toRat (X i) + algebraMap K (RatF (Fin n) K) g.2.1) /
      (algebraMap K (RatF (Fin n) K) g.2.2.1 * toRat (X i) + algebraMap K (RatF (Fin n) K) g.2.2.2)) (by
    have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin n) K) = algebraMap K (RatF (Fin n) K) c := fun _ ↦ rfl
    have hden : ∀ i : Fin n, algebraMap K (RatF (Fin n) K) g.2.2.1 * toRat (X i) +
        algebraMap K (RatF (Fin n) K) g.2.2.2 ≠ 0 := fun i h0 ↦ by
      have hpol : C g.2.2.1 * X i + C g.2.2.2 = (0 : MvPolynomial (Fin n) K) :=
        toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero, htoC, htoC]; exact h0)
      have e0 := congrArg (MvPolynomial.eval (fun _ : Fin n ↦ (0 : K))) hpol
      have e1 := congrArg (MvPolynomial.eval (fun _ : Fin n ↦ (1 : K))) hpol
      simp at e0 e1; exact hg (by simp [gdet, e0, show g.2.2.1 = 0 by linear_combination e1 - e0])
    have hdet_r : algebraMap K (RatF (Fin n) K) (gdet g) ≠ 0 := (map_ne_zero _).mpr hg
    -- Diagonal Jacobian with nonzero diagonal `gdet g / (c X_i + d)^2`!
    refine aeval_injective_of_jac_det_ne_zero _ id ?_
    have hdiag : (Matrix.of fun i j : Fin n ↦ pderivFrac j
        ((algebraMap K (RatF (Fin n) K) g.1 * toRat (X i) + algebraMap K (RatF (Fin n) K) g.2.1) /
         (algebraMap K (RatF (Fin n) K) g.2.2.1 * toRat (X i) + algebraMap K (RatF (Fin n) K) g.2.2.2))) =
        Matrix.diagonal (fun i : Fin n ↦ algebraMap K (RatF (Fin n) K) (gdet g) /
          (algebraMap K (RatF (Fin n) K) g.2.2.1 * toRat (X i) + algebraMap K (RatF (Fin n) K) g.2.2.2) ^ 2) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.diagonal_apply, pderivFrac_div, pderivFrac_add, pderivFrac_mul,
        pderivFrac_C, pderivFrac_toRat, pderiv_X, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, toRat_one, gdet, map_sub, map_mul]; field_simp [hden i]; ring
      · simp only [hij, ↓reduceIte, toRat_zero, zero_mul, mul_zero, add_zero, sub_self, zero_div]
    rw [show (Matrix.of fun i j : Fin n ↦ pderivFrac (id j) _) = _ from hdiag, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ div_ne_zero hdet_r (pow_ne_zero 2 (hden i)))

theorem pderivFrac_mobEmbN [CharZero K] {n : ℕ} (g : K × K × K × K) (hg : gdet g ≠ 0)
    (u : Fin n) (f : RatF (Fin n) K) :
    pderivFrac u (mobEmbN g hg f) =
      (algebraMap K (RatF (Fin n) K) (gdet g) /
        (algebraMap K (RatF (Fin n) K) g.2.2.1 * toRat (X u) + algebraMap K (RatF (Fin n) K) g.2.2.2) ^ 2) *
      mobEmbN g hg (pderivFrac u f) := by
  let mobF : Fin n → RatF (Fin n) K := fun i ↦
    (algebraMap K (RatF (Fin n) K) g.1 * toRat (X i) + algebraMap K (RatF (Fin n) K) g.2.1) /
    (algebraMap K (RatF (Fin n) K) g.2.2.1 * toRat (X i) + algebraMap K (RatF (Fin n) K) g.2.2.2)
  have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin n) K) = algebraMap K (RatF (Fin n) K) c := fun _ ↦ rfl
  have hden : ∀ i : Fin n, algebraMap K (RatF (Fin n) K) g.2.2.1 * toRat (X i) +
      algebraMap K (RatF (Fin n) K) g.2.2.2 ≠ 0 := fun i h0 ↦ by
    have hpol : C g.2.2.1 * X i + C g.2.2.2 = (0 : MvPolynomial (Fin n) K) :=
      toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero, htoC, htoC]; exact h0)
    have e0 := congrArg (MvPolynomial.eval (fun _ : Fin n ↦ (0 : K))) hpol
    have e1 := congrArg (MvPolynomial.eval (fun _ : Fin n ↦ (1 : K))) hpol
    simp at e0 e1; exact hg (by simp [gdet, e0, show g.2.2.1 = 0 by linear_combination e1 - e0])
  have hpd_mob : ∀ i : Fin n, pderivFrac u (mobF i) =
      if i = u then algebraMap K (RatF (Fin n) K) (gdet g) /
        (algebraMap K (RatF (Fin n) K) g.2.2.1 * toRat (X u) + algebraMap K (RatF (Fin n) K) g.2.2.2) ^ 2
      else 0 := fun i ↦ by
    simp only [mobF, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
      pderivFrac_toRat, pderiv_X, Pi.single_apply]
    by_cases h : i = u
    · subst h; simp only [↓reduceIte, toRat_one, gdet, map_sub, map_mul]; field_simp [hden i]; ring
    · simp only [h, ↓reduceIte, toRat_zero, zero_mul, mul_zero, add_zero, sub_self, zero_div]
  have hpol : ∀ Q : MvPolynomial (Fin n) K,
      pderivFrac u (aeval mobF Q) =
      (algebraMap K (RatF (Fin n) K) (gdet g) /
        (algebraMap K (RatF (Fin n) K) g.2.2.1 * toRat (X u) + algebraMap K (RatF (Fin n) K) g.2.2.2) ^ 2) *
      aeval mobF (pderiv u Q) := by
    intro Q
    rw [pderivFrac_aeval, Finset.sum_eq_single u
      (fun j _ hju ↦ by rw [hpd_mob j, ite_eq_right hju, mul_zero])
      (fun hu ↦ absurd (Finset.mem_univ u) hu), hpd_mob u, ite_eq_left rfl, mul_comm]
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) K) f
  change pderivFrac u (mobEmbN g hg (toRat a / toRat b)) =
    _ * mobEmbN g hg (pderivFrac u (toRat a / toRat b))
  have ha := hpol a; have hb := hpol b
  simp only [mobF] at ha hb
  simp only [map_div₀, mobEmbN, liftRatEmb_toRat, pderivFrac_div, pderivFrac_toRat,
    map_sub, map_mul, map_pow, ha, hb]
  ring

theorem mobEmbN_gadj_cancel [CharZero K] {n : ℕ} (g : K × K × K × K) (hg : gdet g ≠ 0)
    (f : RatF (Fin n) K) :
    mobEmbN (gadj g) (by rwa [gdet_gadj]) (mobEmbN g hg f) = f := by
  have hg' : gdet (gadj g) ≠ 0 := by rwa [gdet_gadj]
  have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin n) K) = algebraMap K (RatF (Fin n) K) c := fun _ ↦ rfl
  have hden : ∀ (h : K × K × K × K), gdet h ≠ 0 → ∀ i : Fin n,
      algebraMap K (RatF (Fin n) K) h.2.2.1 * toRat (X i) +
      algebraMap K (RatF (Fin n) K) h.2.2.2 ≠ 0 := fun h hh i h0 ↦ by
    have hpol : C h.2.2.1 * X i + C h.2.2.2 = (0 : MvPolynomial (Fin n) K) :=
      toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero, htoC, htoC]; exact h0)
    have e0 := congrArg (MvPolynomial.eval (fun _ : Fin n ↦ (0 : K))) hpol
    have e1 := congrArg (MvPolynomial.eval (fun _ : Fin n ↦ (1 : K))) hpol
    simp at e0 e1; exact hh (by simp [gdet, e0, show h.2.2.1 = 0 by linear_combination e1 - e0])
  have hX : ∀ i : Fin n, mobEmbN (gadj g) hg' (mobEmbN g hg (toRat (X i))) = toRat (X i) := fun i ↦ by
    simp only [mobEmbN, liftRatEmb_toRat, aeval_X, map_div₀, map_add, map_mul, liftRatEmb_algebraMap]
    have hd1 := hden (gadj g) hg' i
    have hgd : algebraMap K (RatF (Fin n) K) (gdet g) ≠ 0 := (map_ne_zero _).mpr hg
    have hd2 : algebraMap K (RatF (Fin n) K) g.2.2.1 *
        ((algebraMap K (RatF (Fin n) K) (gadj g).1 * toRat (X i) +
          algebraMap K (RatF (Fin n) K) (gadj g).2.1) /
         (algebraMap K (RatF (Fin n) K) (gadj g).2.2.1 * toRat (X i) +
          algebraMap K (RatF (Fin n) K) (gadj g).2.2.2)) +
        algebraMap K (RatF (Fin n) K) g.2.2.2 =
        algebraMap K (RatF (Fin n) K) (gdet g) /
         (algebraMap K (RatF (Fin n) K) (gadj g).2.2.1 * toRat (X i) +
          algebraMap K (RatF (Fin n) K) (gadj g).2.2.2) := by
      rw [eq_div_iff hd1, add_mul, mul_assoc, div_mul_cancel₀ _ hd1]
      simp only [gadj, gdet, map_neg, map_sub, map_mul]; ring
    have hn2 : algebraMap K (RatF (Fin n) K) g.1 *
        ((algebraMap K (RatF (Fin n) K) (gadj g).1 * toRat (X i) +
          algebraMap K (RatF (Fin n) K) (gadj g).2.1) /
         (algebraMap K (RatF (Fin n) K) (gadj g).2.2.1 * toRat (X i) +
          algebraMap K (RatF (Fin n) K) (gadj g).2.2.2)) +
        algebraMap K (RatF (Fin n) K) g.2.1 =
        (algebraMap K (RatF (Fin n) K) (gdet g) * toRat (X i)) /
         (algebraMap K (RatF (Fin n) K) (gadj g).2.2.1 * toRat (X i) +
          algebraMap K (RatF (Fin n) K) (gadj g).2.2.2) := by
      rw [eq_div_iff hd1, add_mul, mul_assoc, div_mul_cancel₀ _ hd1]
      simp only [gadj, gdet, map_neg, map_sub, map_mul]; ring
    rw [hn2, hd2, div_div_div_cancel_right₀ hd1, mul_div_cancel_left₀ _ hgd]
  have hpol : ∀ Q : MvPolynomial (Fin n) K,
      mobEmbN (gadj g) hg' (mobEmbN g hg (toRat Q)) = toRat Q := fun Q ↦ by
    induction Q using MvPolynomial.induction_on with
    | C c =>
      have h : toRat (C c : MvPolynomial (Fin n) K) = algebraMap K (RatF (Fin n) K) c := rfl
      rw [h, mobEmbN, mobEmbN, liftRatEmb_algebraMap, liftRatEmb_algebraMap]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, hX i]
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) K) f
  change mobEmbN (gadj g) hg' (mobEmbN g hg (toRat a / toRat b)) = toRat a / toRat b
  simp only [map_div₀, hpol]

theorem cubePullConst_Phi [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) {g : K × K × K × K} (hg : gdet g ≠ 0) :
    (d.cubePullConst g).Phi = mobEmbN g hg d.Phi := by
  have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
  have hden : ∀ k : Fin 8, algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X k) +
      algebraMap K (RatF (Fin 8) K) g.2.2.2 ≠ 0 := fun k h0 ↦ by
    have hpol : C g.2.2.1 * X k + C g.2.2.2 = (0 : MvPolynomial (Fin 8) K) :=
      toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero, htoC, htoC]; exact h0)
    have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hpol
    have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (1 : K))) hpol
    simp at e0 e1; exact hg (by simp [gdet, e0, show g.2.2.1 = 0 by linear_combination e1 - e0])
  have hprod : (∏ k ∈ evenSlots, (algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X k) +
      algebraMap K (RatF (Fin 8) K) g.2.2.2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hden k
  simp only [ParityPencilData.Phi, ParityPencilData.cubePullConst,
    facePull_toRat_eq d.hA_MA d.hA_vars hg, facePull_toRat_eq d.hB_MA d.hB_vars hg,
    mul_div_mul_left _ _ hprod, map_div₀, mobEmbN, liftRatEmb_toRat]

theorem cubePullConst_Psi [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) {g : K × K × K × K} (hg : gdet g ≠ 0) :
    (d.cubePullConst g).Psi = mobEmbN g hg d.Psi := by
  have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
  have hden : ∀ k : Fin 8, algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X k) +
      algebraMap K (RatF (Fin 8) K) g.2.2.2 ≠ 0 := fun k h0 ↦ by
    have hpol : C g.2.2.1 * X k + C g.2.2.2 = (0 : MvPolynomial (Fin 8) K) :=
      toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero, htoC, htoC]; exact h0)
    have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hpol
    have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (1 : K))) hpol
    simp at e0 e1; exact hg (by simp [gdet, e0, show g.2.2.1 = 0 by linear_combination e1 - e0])
  have hprod : (∏ k ∈ oddSlots, (algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X k) +
      algebraMap K (RatF (Fin 8) K) g.2.2.2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hden k
  simp only [ParityPencilData.Psi, ParityPencilData.cubePullConst,
    facePull_toRat_eq d.hD_MA d.hD_vars hg, facePull_toRat_eq d.hC_MA d.hC_vars hg,
    mul_div_mul_left _ _ hprod, map_div₀, mobEmbN, liftRatEmb_toRat]

theorem isLowerRank4_cubePullConst [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) {g : K × K × K × K} (hg : gdet g ≠ 0) (hr4 : d.IsLowerRank4) :
    (d.cubePullConst g).IsLowerRank4 := by
  intro ⟨lam, ⟨ℓ₀, hℓ₀⟩, hsum⟩
  apply hr4
  have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 11) K) = algebraMap K (RatF (Fin 11) K) c := fun _ ↦ rfl
  have hden : ∀ u : Fin 11, algebraMap K (RatF (Fin 11) K) g.2.2.1 * toRat (X u) +
      algebraMap K (RatF (Fin 11) K) g.2.2.2 ≠ 0 := fun u h0 ↦ by
    have hpol : C g.2.2.1 * X u + C g.2.2.2 = (0 : MvPolynomial (Fin 11) K) :=
      toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero, htoC, htoC]; exact h0)
    have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) hpol
    have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (1 : K))) hpol
    simp at e0 e1; exact hg (by simp [gdet, e0, show g.2.2.1 = 0 by linear_combination e1 - e0])
  have hlo_eq : ∀ ℓ : Fin 4, (d.cubePullConst g).lowerPhi ℓ = mobEmbN g hg (d.lowerPhi ℓ) := by
    intro ℓ
    have hfm : ∀ (R : MvPolynomial (Fin 8) K) (Q : MvPolynomial (Fin 8) K), Q.vars ⊆ evenSlots →
        aeval (cubeRestrict R ⟨ℓ.val, by omega⟩) Q = toRat (rename (faceMap ℓ) Q) := fun R Q hQv ↦ by
      rw [← toRat_rename_eq_aeval]
      refine aeval_congr_vars fun s hs ↦ ?_
      have : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
        have : s ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hQv hs; simp at this; tauto
      fin_cases ℓ <;> rcases this with rfl | rfl | rfl | rfl <;> rfl
    have hfp : ∀ Q : MvPolynomial (Fin 8) K, PolyMA Q → Q.vars ⊆ evenSlots →
        toRat (rename (faceMap ℓ) (facePull evenSlots (fun _ ↦ g) Q)) =
          (∏ k ∈ evenSlots, (algebraMap K (RatF (Fin 11) K) g.2.2.1 * toRat (X (faceMap ℓ k)) +
            algebraMap K (RatF (Fin 11) K) g.2.2.2)) *
          mobEmbN g hg (toRat (rename (faceMap ℓ) Q)) := fun Q hQ hQv ↦ by
      let r11 : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 11) K := rename (faceMap ℓ)
      -- Use `facePull_toRat_eq` via `aeval (fun s ↦ toRat (X (faceMap ℓ s)))`!
      have hsq_mon : ∀ S : Finset (Fin 8),
          (∏ k ∈ S, (X k : MvPolynomial (Fin 8) K)) = monomial (Multiaffine.squarefreeExponent S) 1 := fun S ↦ by
        simp only [Multiaffine.squarefreeExponent, monomial_eq, map_one, one_mul, Finsupp.prod]
        have hsup : (Finsupp.indicator S fun _ _ ↦ (1 : ℕ)).support = S := by
          ext v; simp [Finsupp.mem_support_iff, Finsupp.indicator_apply]
        rw [hsup]; exact Finset.prod_congr rfl fun v hv ↦ by simp [Finsupp.indicator_apply, hv]
      have hQ_sum : Q = ∑ S ∈ evenSlots.powerset, C (Q.coeff (Multiaffine.squarefreeExponent S)) *
          ∏ k ∈ S, X k := by
        ext m; rw [MvPolynomial.coeff_sum]
        by_cases hm : m ∈ evenSlots.powerset.image Multiaffine.squarefreeExponent
        · obtain ⟨S, hSU, rfl⟩ := mem_image.mp hm
          rw [Finset.sum_eq_single S]
          · rw [coeff_C_mul, hsq_mon S, coeff_monomial, ite_eq_left rfl, mul_one]
          · intro T _ hTS; rw [coeff_C_mul, hsq_mon T]
            have hne : Multiaffine.squarefreeExponent T ≠ Multiaffine.squarefreeExponent S := fun h ↦ by
              apply hTS; ext v; have hv := congrFun (congrArg DFunLike.coe h) v
              simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply] at hv
              by_cases h1 : v ∈ T <;> by_cases h2 : v ∈ S <;> simp_all
            rw [coeff_monomial, ite_eq_right hne, mul_zero]
          · intro h; exact absurd hSU h
        · have hm0 : Q.coeff m = 0 := by
            by_contra hne; apply hm
            refine mem_image.mpr ⟨m.support, mem_powerset.mpr fun v hv ↦
              hQv ((mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hne, hv⟩), ?_⟩
            ext v; simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply]
            by_cases hv : v ∈ m.support
            · have h1 := hQ v
              have hle : m v ≤ Q.degreeOf v :=
                degreeOf_eq_sup v Q ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v) (mem_support_iff.mpr hne)
              have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
              simp only [hv, ↓reduceDIte]; omega
            · simp only [hv, ↓reduceDIte]; exact (Finsupp.notMem_support_iff.mp hv).symm
          rw [hm0, Finset.sum_eq_zero]
          intro S hSU; rw [coeff_C_mul, hsq_mon S, coeff_monomial,
            ite_eq_right (fun h ↦ hm (mem_image.mpr ⟨S, hSU, h⟩)), mul_zero]
      simp only [facePull, map_sum, map_mul, map_prod, rename_C, rename_X, map_add, htoC]
      conv_rhs => rw [hQ_sum]
      simp only [map_sum, map_mul, map_prod, rename_C, rename_X, htoC, mobEmbN, liftRatEmb_toRat, aeval_X, liftRatEmb_algebraMap]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hSU ↦ ?_
      have hSU' : S ⊆ evenSlots := mem_powerset.mp hSU
      have hsplit : (∏ k ∈ evenSlots, (algebraMap K (RatF (Fin 11) K) g.2.2.1 * toRat (X (faceMap ℓ k)) +
          algebraMap K (RatF (Fin 11) K) g.2.2.2)) =
          (∏ k ∈ S, (algebraMap K (RatF (Fin 11) K) g.2.2.1 * toRat (X (faceMap ℓ k)) +
            algebraMap K (RatF (Fin 11) K) g.2.2.2)) *
          (∏ k ∈ evenSlots \ S, (algebraMap K (RatF (Fin 11) K) g.2.2.1 * toRat (X (faceMap ℓ k)) +
            algebraMap K (RatF (Fin 11) K) g.2.2.2)) := by
        rw [mul_comm, Finset.prod_sdiff hSU']
      rw [hsplit]
      have hcancel : (∏ k ∈ S, (algebraMap K (RatF (Fin 11) K) g.2.2.1 * toRat (X (faceMap ℓ k)) +
            algebraMap K (RatF (Fin 11) K) g.2.2.2)) *
          (∏ k ∈ S, ((algebraMap K (RatF (Fin 11) K) g.1 * toRat (X (faceMap ℓ k)) +
            algebraMap K (RatF (Fin 11) K) g.2.1) /
           (algebraMap K (RatF (Fin 11) K) g.2.2.1 * toRat (X (faceMap ℓ k)) +
            algebraMap K (RatF (Fin 11) K) g.2.2.2))) =
          ∏ k ∈ S, (algebraMap K (RatF (Fin 11) K) g.1 * toRat (X (faceMap ℓ k)) +
            algebraMap K (RatF (Fin 11) K) g.2.1) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun k _ ↦ mul_div_cancel₀ _ (hden (faceMap ℓ k))
      rw [← hcancel]; ring
    have hprod_ne : (∏ k ∈ evenSlots, (algebraMap K (RatF (Fin 11) K) g.2.2.1 * toRat (X (faceMap ℓ k)) +
        algebraMap K (RatF (Fin 11) K) g.2.2.2)) ≠ 0 := by
      exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hden (faceMap ℓ k)
    simp only [ParityPencilData.lowerPhi, ParityPencilData.phiCube, ParityPencilData.cubePullConst,
      hfm _ _ (vars_facePull_subset _ _ _), hfm _ _ d.hA_vars, hfm _ _ d.hB_vars,
      hfp d.A d.hA_MA d.hA_vars, hfp d.B d.hB_MA d.hB_vars, map_div₀, mul_div_mul_left _ _ hprod_ne]
  have hg' : gdet (gadj g) ≠ 0 := by rwa [gdet_gadj]
  refine ⟨fun ℓ ↦ mobEmbN (gadj g) hg' (lam ℓ),
    ⟨ℓ₀, (map_ne_zero (mobEmbN (gadj g) hg')).mpr hℓ₀⟩, fun j ↦ ?_⟩
  have hj := hsum j
  have hcol_ne : algebraMap K (RatF (Fin 11) K) (gdet g) /
      (algebraMap K (RatF (Fin 11) K) g.2.2.1 * toRat (X (evenCoord7 j)) +
       algebraMap K (RatF (Fin 11) K) g.2.2.2) ^ 2 ≠ 0 :=
    div_ne_zero ((map_ne_zero _).mpr hg) (pow_ne_zero 2 (hden (evenCoord7 j)))
  have hj' : ∑ ℓ : Fin 4, lam ℓ * mobEmbN g hg (d.lowerJac ℓ j) = 0 := by
    apply mul_left_cancel₀ hcol_ne
    rw [mul_zero, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun ℓ _ ↦ ?_).trans hj
    simp only [ParityPencilData.lowerJac, hlo_eq ℓ, pderivFrac_mobEmbN]; ring
  have hback := congrArg (mobEmbN (gadj g) hg') hj'
  simp only [map_sum, map_mul, map_zero, mobEmbN_gadj_cancel] at hback
  exact hback

/-- Cancel the `gcd` of two multi-affine polynomials `P_e, Q_e` with `vars ⊆ S` (`Q_e ≠ 0`),
producing coprime multi-affine polynomials with the same ratio `toRat P' / toRat Q' = toRat P_e / toRat Q_e`. -/
theorem exists_coprime_polyMA_div {S : Finset (Fin 8)} {P_e Q_e : MvPolynomial (Fin 8) K}
    (hPMA : PolyMA P_e) (hQMA : PolyMA Q_e) (hPv : P_e.vars ⊆ S) (hQv : Q_e.vars ⊆ S) (hQ0 : Q_e ≠ 0) :
    ∃ P' Q' : MvPolynomial (Fin 8) K,
      PolyMA P' ∧ PolyMA Q' ∧ P'.vars ⊆ S ∧ Q'.vars ⊆ S ∧ Q' ≠ 0 ∧ IsRelPrime P' Q' ∧
      toRat P' / toRat Q' = toRat P_e / toRat Q_e := by
  obtain ⟨P', Q', hQ'_ne, hRP', heq⟩ := exists_relPrime_rep (toRat P_e / toRat Q_e)
  have hcross : P' * Q_e = Q' * P_e := by
    apply toRat_injective
    have h1 := toRat_ne_zero_iff.mpr hQ0; have h2 := toRat_ne_zero_iff.mpr hQ'_ne
    simp only [toRat_mul]
    rw [div_eq_div_iff h1 h2] at heq; linear_combination -heq
  have hQ'_dvd : Q' ∣ Q_e := hRP'.symm.dvd_of_dvd_mul_left ⟨P_e, hcross⟩
  have hP'_dvd : P' ∣ P_e := hRP'.dvd_of_dvd_mul_left ⟨Q_e, by linear_combination -hcross⟩
  obtain ⟨Dq, hDq⟩ := hQ'_dvd
  obtain ⟨Dp, hDp⟩ := hP'_dvd
  have hdeg_le : ∀ (A B : MvPolynomial (Fin 8) K), A ≠ 0 → B ≠ 0 → ∀ v : Fin 8,
      A.degreeOf v ≤ (A * B).degreeOf v := fun A B hA hB v ↦ by
    rw [degreeOf_mul_eq_add hA hB]; omega
  have hDq_ne : Dq ≠ 0 := fun h0 ↦ hQ0 (by rw [hDq, h0, mul_zero])
  have hPMA' : PolyMA P' := fun v ↦ by
    by_cases hP'0 : P' = 0
    · simp [hP'0]
    · have hDp0 : Dp ≠ 0 := fun h0 ↦ hP'0 (by
        have hPe0 : P_e = 0 := by rw [hDp, h0, mul_zero]
        rw [hPe0, mul_zero] at hcross; exact (mul_eq_zero.mp hcross).resolve_right hQ0)
      exact (hdeg_le P' Dp hP'0 hDp0 v).trans (hDp ▸ hPMA v)
  have hQMA' : PolyMA Q' := fun v ↦ (hdeg_le Q' Dq hQ'_ne hDq_ne v).trans (hDq ▸ hQMA v)
  have hPv' : P'.vars ⊆ S := fun v hv ↦ by
    by_cases hP'0 : P' = 0
    · simp [hP'0] at hv
    · have hDp0 : Dp ≠ 0 := fun h0 ↦ hP'0 (by
        have hPe0 : P_e = 0 := by rw [hDp, h0, mul_zero]
        rw [hPe0, mul_zero] at hcross; exact (mul_eq_zero.mp hcross).resolve_right hQ0)
      apply hPv; rw [mem_vars_iff_degreeOf_ne_zero] at hv ⊢
      have := hdeg_le P' Dp hP'0 hDp0 v; rw [← hDp] at this; omega
  have hQv' : Q'.vars ⊆ S := fun v hv ↦ by
    apply hQv; rw [mem_vars_iff_degreeOf_ne_zero] at hv ⊢
    have := hdeg_le Q' Dq hQ'_ne hDq_ne v; rw [← hDq] at this; omega
  exact ⟨P', Q', hPMA', hQMA', hPv', hQv', hQ'_ne, hRP', heq.symm⟩

/-! ## 2. Step 4: The two-variable `oddTuple` PDE (`step4_c` and `step4_a`) -/

theorem pderivFrac_rename_oddCubeMap_up (u : Fin 4) (s : Fin 8) (hs : s ∈ evenSlots)
    (Q : MvPolynomial (Fin 8) K) (hQv : Q.vars ⊆ evenSlots) :
    pderiv (oddCubeMap ⟨4 + u.val, by omega⟩ s) (rename (oddCubeMap ⟨4 + u.val, by omega⟩) Q) =
      rename (oddCubeMap ⟨4 + u.val, by omega⟩) (pderiv s Q) := by
  have hinj : ∀ (u : Fin 4) (a b : Fin 8), a ∈ evenSlots → b ∈ evenSlots →
      oddCubeMap ⟨4 + u.val, by omega⟩ a = oddCubeMap ⟨4 + u.val, by omega⟩ b → a = b := by decide
  have hpd := pderiv_rename_of_injOn (fun a ha b hb ↦ hinj u a b ha hb) hQv (oddCubeMap ⟨4 + u.val, by omega⟩ s)
  rw [Finset.sum_eq_single s (fun x hx hxs ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (hinj u x s hx hs h) hxs) (fun h ↦ absurd hs h), ite_eq_left rfl] at hpd
  exact hpd

theorem pderivFrac_rename_oddCubeMap_off (u : Fin 4) (j : Fin 8)
    (hj : ∀ s ∈ evenSlots, oddCubeMap ⟨4 + u.val, by omega⟩ s ≠ j)
    (Q : MvPolynomial (Fin 8) K) (hQv : Q.vars ⊆ evenSlots) :
    pderiv j (rename (oddCubeMap ⟨4 + u.val, by omega⟩) Q) = 0 := by
  refine pderiv_eq_zero_of_notMem_vars fun hm ↦ ?_
  obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
  exact hj s (hQv hs) heq

/-- Lift `rename (oddCubeMap c)` for upper cube `c = 4 + u` to `RatF (Fin 8) K` on functions
depending only on `evenSlots`: specifically `oddCubeFun d c = rename_c (d.Phi)`! -/
theorem oddCubeFun_up_pderiv {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (u : Fin 4) (s : Fin 8) (hs : s ∈ evenSlots) :
    pderivFrac (oddCubeMap ⟨4 + u.val, by omega⟩ s) (oddCubeFun d ⟨4 + u.val, by omega⟩) =
      toRat (rename (oddCubeMap ⟨4 + u.val, by omega⟩) (d.B * pderiv s d.A - d.A * pderiv s d.B)) /
      toRat (rename (oddCubeMap ⟨4 + u.val, by omega⟩) d.B) ^ 2 := by
  have hnotlt : ¬ (4 + u.val < 4) := by omega
  simp only [oddCubeFun, hnotlt, ↓reduceIte, pderivFrac_div, pderivFrac_toRat,
    pderivFrac_rename_oddCubeMap_up u s hs d.A d.hA_vars,
    pderivFrac_rename_oddCubeMap_up u s hs d.B d.hB_vars, map_sub, map_mul]
  ring

theorem oddCubeFun_up_pderiv_off {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (u : Fin 4) (j : Fin 8)
    (hj : ∀ s ∈ evenSlots, oddCubeMap ⟨4 + u.val, by omega⟩ s ≠ j) :
    pderivFrac j (oddCubeFun d ⟨4 + u.val, by omega⟩) = 0 := by
  have hnotlt : ¬ (4 + u.val < 4) := by omega
  simp only [oddCubeFun, hnotlt, ↓reduceIte, pderivFrac_div, pderivFrac_toRat,
    pderivFrac_rename_oddCubeMap_off u j hj d.A d.hA_vars,
    pderivFrac_rename_oddCubeMap_off u j hj d.B d.hB_vars,
    toRat_zero, zero_mul, mul_zero, sub_self, zero_div]

theorem oddCubeFun_up_pderiv_ne {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hvars : P.vars = Finset.univ)
    (u : Fin 4) (s : Fin 8) (hs : s ∈ evenSlots) :
    pderivFrac (oddCubeMap ⟨4 + u.val, by omega⟩ s) (oddCubeFun d ⟨4 + u.val, by omega⟩) ≠ 0 := by
  rw [oddCubeFun_up_pderiv d u s hs]
  have hinj : ∀ (u : Fin 4) (a b : Fin 8), a ∈ evenSlots → b ∈ evenSlots →
      oddCubeMap ⟨4 + u.val, by omega⟩ a = oddCubeMap ⟨4 + u.val, by omega⟩ b → a = b := by decide
  have hren_ne : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ evenSlots → Q ≠ 0 →
      rename (oddCubeMap ⟨4 + u.val, by omega⟩) Q ≠ 0 := fun Q hQv hQ0 h0 ↦ by
    apply hQ0
    let f := oddCubeMap ⟨4 + u.val, by omega⟩
    let g : Fin 8 → Fin 8 := fun y ↦
      if y = f 0 then 0 else if y = f 4 then 4 else if y = f 5 then 5 else if y = f 6 then 6 else 0
    have hgf : ∀ x ∈ evenSlots, g (f x) = x := fun x hx ↦ by
      have : x = 0 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by
        have : x ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hx; simp at this; tauto
      rcases this with rfl | rfl | rfl | rfl
      · simp [g]
      · simp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj u 4 0 (by decide) (by decide) h) (by decide)), ite_true]
      · simp only [g]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj u 5 0 (by decide) (by decide) h) (by decide)),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hinj u 5 4 (by decide) (by decide) h) (by decide)), ite_true]
      · simp only [g]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj u 6 0 (by decide) (by decide) h) (by decide)),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hinj u 6 4 (by decide) (by decide) h) (by decide)),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hinj u 6 5 (by decide) (by decide) h) (by decide)), ite_true]
    have hcomp := congrArg (rename g) h0
    rw [map_zero, rename_rename] at hcomp
    have hid : rename (g ∘ f) Q = Q := by
      conv_rhs => rw [← aeval_X_left_apply Q]
      rw [rename_eq_aeval]
      exact aeval_congr_vars fun x hx ↦ by simp only [Function.comp_apply, hgf x (hQv hx)]
    rwa [hid] at hcomp
  have hW_vars : (d.B * pderiv s d.A - d.A * pderiv s d.B).vars ⊆ evenSlots := by
    classical
    refine (vars_sub_subset _).trans (union_subset ?_ ?_)
    · exact (vars_mul _ _).trans (union_subset d.hB_vars ((vars_pderiv_subset _ _).trans d.hA_vars))
    · exact (vars_mul _ _).trans (union_subset d.hA_vars ((vars_pderiv_subset _ _).trans d.hB_vars))
  exact div_ne_zero
    (toRat_ne_zero_iff.mpr (hren_ne _ hW_vars (d.wronskian_even_ne_zero hirr hvars hs)))
    (pow_ne_zero 2 (toRat_ne_zero_iff.mpr (hren_ne _ d.hB_vars (d.B_ne_zero hirr hvars))))

theorem oddCubeFun_up_ne_zero {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hvars : P.vars = Finset.univ)
    (u : Fin 4) : oddCubeFun d ⟨4 + u.val, by omega⟩ ≠ 0 := by
  intro h0
  have := congrArg (pderivFrac (oddCubeMap ⟨4 + u.val, by omega⟩ 0)) h0
  rw [pderivFrac_zero] at this
  exact oddCubeFun_up_pderiv_ne d hirr hvars u 0 (by decide) this

set_option maxHeartbeats 1600000 in
/-- Core Step 4 identity in `RatF (Fin 8) K` for **both** `Add_o` (`d.Psi = X₇ + G`) and
`Mul_o` (`d.Psi = X₇ * G`)!
Returns:
1. `step4_c`: `∂₄(L₅/L₄) * M₇ + ∂₅(L₅/L₄) * M₆ = 0`
2. `step4_a`: `∂₆(M₇/M₆) * L₅ + ∂₇(M₇/M₆) * L₄ = 0`
3. The `∂₃` separation corollary on `d.Phi`:
   `pderivFrac 0 M_Φ = 0 ∨ pderivFrac 0 (pderivFrac 4 L_Φ / L_Φ) = 0`. -/
theorem step4_oddTuple_pde [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hr4 : d.IsLowerRank4)
    {P_o Q_o : MvPolynomial (Fin 8) K} (hPo_v : P_o.vars ⊆ {1, 2, 3}) (hQo_v : Q_o.vars ⊆ {1, 2, 3})
    (hQo_ne : Q_o ≠ 0) (isMul : Bool)
    (hPsi : if isMul then (P_o ≠ 0 ∧ d.Psi = toRat (X 7) * (toRat P_o / toRat Q_o))
            else d.Psi = toRat (X 7) + toRat P_o / toRat Q_o) :
    let Φ₄ := oddCubeFun d 4; let Φ₅ := oddCubeFun d 5
    let Φ₆ := oddCubeFun d 6; let Φ₇ := oddCubeFun d 7
    let L₄ := if isMul then pderivFrac 6 Φ₄ / Φ₄ else pderivFrac 6 Φ₄
    let L₅ := if isMul then pderivFrac 7 Φ₅ / Φ₅ else pderivFrac 7 Φ₅
    let M₆ := if isMul then pderivFrac 4 Φ₆ / Φ₆ else pderivFrac 4 Φ₆
    let M₇ := if isMul then pderivFrac 5 Φ₇ / Φ₇ else pderivFrac 5 Φ₇
    let L_Φ := if isMul then pderivFrac 6 d.Phi / d.Phi else pderivFrac 6 d.Phi
    let M_Φ := if isMul then pderivFrac 4 d.Phi / d.Phi else pderivFrac 4 d.Phi
    (pderivFrac 4 (L₅ / L₄) * M₇ + pderivFrac 5 (L₅ / L₄) * M₆ = 0) ∧
    (pderivFrac 6 (M₇ / M₆) * L₅ + pderivFrac 7 (M₇ / M₆) * L₄ = 0) ∧
    (pderivFrac 0 M_Φ = 0 ∨ pderivFrac 0 (pderivFrac 4 L_Φ / L_Φ) = 0) := by
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hinjO := aeval_oddTuple_injective_of_isLowerRank4 d hirr hMA hvars hGA hr4
  let embO := liftRatEmb (oddTuple P) hinjO
  have hodd_up : ∀ u : Fin 4, embO (oddCubeFun d ⟨4 + u.val, by omega⟩) = d.psiCube ⟨4 + u.val, by omega⟩ := by
    intro u
    have hnotlt : ¬ (4 + u.val < 4) := by omega
    have hmatch : ∀ s ∈ evenSlots, oddTuple P (oddCubeMap ⟨4 + u.val, by omega⟩ s) =
        cubeRestrict P ⟨4 + u.val, by omega⟩ s := fun s hs ↦ by
      have : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
        have : s ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hs; simp at this; tauto
      fin_cases u <;> rcases this with rfl | rfl | rfl | rfl <;> rfl
    have hphi : embO (oddCubeFun d ⟨4 + u.val, by omega⟩) = d.phiCube ⟨4 + u.val, by omega⟩ := by
      simp only [oddCubeFun, hnotlt, ↓reduceIte, embO, map_div₀, liftRatEmb_toRat, aeval_rename,
        ParityPencilData.phiCube]
      congr 1
      · exact aeval_congr_vars fun s hs ↦ hmatch s (d.hA_vars hs)
      · exact aeval_congr_vars fun s hs ↦ hmatch s (d.hB_vars hs)
    rw [hphi, ParityPencilData.psiCube_eq_phiCube d hirr hMA hvars hGA ⟨4 + u.val, by omega⟩]
  -- Evaluate `d.psiCube (4 + u)` using `hPsi`:
  have hpsi_ev : ∀ u : Fin 4,
      let ev := aeval (cubeRestrict P ⟨4 + u.val, by omega⟩)
      ev Q_o ≠ 0 ∧
      (if isMul then ev P_o ≠ 0 ∧ d.psiCube ⟨4 + u.val, by omega⟩ = solCoord P 15 * (ev P_o / ev Q_o)
       else d.psiCube ⟨4 + u.val, by omega⟩ = solCoord P 15 + ev P_o / ev Q_o) := by
    intro u
    have hcr7 : cubeRestrict P ⟨4 + u.val, by omega⟩ 7 = solCoord P 15 := by fin_cases u <;> rfl
    have hren_ne : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ {1, 2, 3} → R ≠ 0 →
        aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) R ≠ 0 := fun R hRv hR0 ↦ by
      let f : Fin 8 → Fin 11 := fun s ↦ if s = 1 then rawIdx u 1 else if s = 2 then rawIdx u 2 else if s = 3 then rawIdx u 3 else 0
      have hfinj : ∀ a ∈ ({1, 2, 3} : Finset (Fin 8)), ∀ b ∈ ({1, 2, 3} : Finset (Fin 8)), f a = f b → a = b := by
        intro a ha b hb hab
        have ha' : a = 1 ∨ a = 2 ∨ a = 3 := by simp at ha; tauto
        have hb' : b = 1 ∨ b = 2 ∨ b = 3 := by simp at hb; tauto
        fin_cases u <;> rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
          first | rfl | (simp [f, rawIdx, upperRaw] at hab)
      have heq : aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) R = toRat (rename f R) := by
        rw [← toRat_rename_eq_aeval]
        refine aeval_congr_vars fun s hs ↦ ?_
        have hs3 := hRv hs
        have h1 : s = 1 ∨ s = 2 ∨ s = 3 := by simp at hs3; tauto
        fin_cases u <;> rcases h1 with rfl | rfl | rfl <;> rfl
      rw [heq]; refine toRat_ne_zero_iff.mpr fun h0 ↦ hR0 ?_
      let g : Fin 11 → Fin 8 := fun y ↦ if y = f 1 then 1 else if y = f 2 then 2 else if y = f 3 then 3 else 0
      have hgf : ∀ s ∈ ({1, 2, 3} : Finset (Fin 8)), g (f s) = s := fun s hs ↦ by
        have : s = 1 ∨ s = 2 ∨ s = 3 := by simp at hs; tauto
        rcases this with rfl | rfl | rfl
        · simp [g]
        · simp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hfinj 2 (by decide) 1 (by decide) h) (by decide)), ite_true]
        · simp only [g]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hfinj 3 (by decide) 1 (by decide) h) (by decide)),
            ite_eq_right_iff.mpr (fun h ↦ absurd (hfinj 3 (by decide) 2 (by decide) h) (by decide)), ite_true]
      have hcomp := congrArg (rename g) h0
      rw [map_zero, rename_rename] at hcomp
      have hid : rename (g ∘ f) R = R := by
        conv_rhs => rw [← aeval_X_left_apply R]
        rw [rename_eq_aeval]
        exact aeval_congr_vars fun s hs ↦ by simp only [Function.comp_apply, hgf s (hRv hs)]
      rwa [hid] at hcomp
    have hQo_ev := hren_ne Q_o hQo_v hQo_ne
    have hC_ev : aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) d.C_p ≠ 0 :=
      ParityPencilData.psiCube_den_ne_zero d hirr hMA hvars hGA ⟨4 + u.val, by omega⟩
    refine ⟨hQo_ev, ?_⟩
    cases isMul
    · simp only [Bool.false_eq_true, ↓reduceIte] at hPsi ⊢
      -- `d.D / d.C_p = X 7 + P_o / Q_o ⇒ Q_o * d.D = (X 7 * Q_o + P_o) * d.C_p` in `MvPolynomial (Fin 8) K`!
      have hpol : Q_o * d.D = (X 7 * Q_o + P_o) * d.C_p := by
        apply toRat_injective
        have hC0 : toRat d.C_p ≠ 0 := toRat_ne_zero_iff.mpr (d.C_ne_zero hirr hvars)
        have hQ0 : toRat Q_o ≠ 0 := toRat_ne_zero_iff.mpr hQo_ne
        simp only [ParityPencilData.Psi] at hPsi
        field_simp [hC0, hQ0] at hPsi
        simp only [toRat_add, toRat_mul]; linear_combination hPsi
      have hev := congrArg (aeval (cubeRestrict P ⟨4 + u.val, by omega⟩)) hpol
      simp only [map_add, map_mul, aeval_X, hcr7] at hev
      simp only [ParityPencilData.psiCube]
      field_simp [hC_ev, hQo_ev]; linear_combination hev
    · simp only [↓reduceIte] at hPsi ⊢
      obtain ⟨hPo_ne, hPsi⟩ := hPsi
      refine ⟨hren_ne P_o hPo_v hPo_ne, ?_⟩
      have hpol : Q_o * d.D = X 7 * P_o * d.C_p := by
        apply toRat_injective
        have hC0 : toRat d.C_p ≠ 0 := toRat_ne_zero_iff.mpr (d.C_ne_zero hirr hvars)
        have hQ0 : toRat Q_o ≠ 0 := toRat_ne_zero_iff.mpr hQo_ne
        simp only [ParityPencilData.Psi] at hPsi
        field_simp [hC0, hQ0] at hPsi
        simp only [toRat_mul]; linear_combination hPsi
      have hev := congrArg (aeval (cubeRestrict P ⟨4 + u.val, by omega⟩)) hpol
      simp only [map_mul, aeval_X, hcr7] at hev
      simp only [ParityPencilData.psiCube]
      field_simp [hC_ev, hQo_ev]; linear_combination hev
  -- Free-variable derivatives of `oddTuple P` wrt `X 10` (`x₃₄`) and `X 5` (`x₁₂`):
  have hd10_odd : ∀ i : Fin 8, i ≠ 6 → i ≠ 7 → pderivFrac 10 (oddTuple P i) = 0 := by
    intro i hi6 hi7
    have hnot : ∀ ℓ : Fin 4, ℓ = 0 ∨ ℓ = 1 → (10 : Fin 11) ∉ (lowerA (evalP P) ℓ).vars ∧
        (10 : Fin 11) ∉ (lowerB (evalP P) ℓ).vars := fun ℓ hℓ ↦ by
      have hfm10 : ∀ s : Fin 8, s ≠ 7 → faceMap ℓ s ≠ 10 := by
        rcases hℓ with rfl | rfl <;> intro s hs <;> fin_cases s <;> simp_all [faceMap]
      constructor
      · rw [lowerA_eq_rename hMA ℓ]; intro hm
        obtain ⟨s, hs, hvs⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        exact hfm10 s (fun h7 ↦ notMem_vars_pderiv_of_deg_le_one (hMA 7) (h7 ▸ hs)) hvs
      · rw [lowerB_eq_rename hMA ℓ]; intro hm
        obtain ⟨s, hs, hvs⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        exact hfm10 s (fun h7 ↦ notMem_vars_evalVarZero 7 P (h7 ▸ hs)) hvs
    have hfin8 : ∀ x : Fin 8, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
    rcases hfin8 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [oddTuple, pderivFrac_toRat, pderiv_X]
    · simp [oddTuple, pderivFrac_toRat, pderiv_X]
    · simp [oddTuple, pderivFrac_toRat, pderiv_X]
    · simp [oddTuple, pderivFrac_toRat, pderiv_X]
    · obtain ⟨hA, hB⟩ := hnot 0 (Or.inl rfl)
      simp [oddTuple, solCoord, pderivFrac_div, pderivFrac_neg, pderivFrac_toRat,
        pderiv_eq_zero_of_notMem_vars hA, pderiv_eq_zero_of_notMem_vars hB]
    · obtain ⟨hA, hB⟩ := hnot 1 (Or.inr rfl)
      simp [oddTuple, solCoord, pderivFrac_div, pderivFrac_neg, pderivFrac_toRat,
        pderiv_eq_zero_of_notMem_vars hA, pderiv_eq_zero_of_notMem_vars hB]
    · exact absurd rfl hi6
    · exact absurd rfl hi7
  have hd5_odd : ∀ i : Fin 8, i ≠ 4 → i ≠ 5 → pderivFrac 5 (oddTuple P i) = 0 := by
    intro i hi4 hi5
    have hnot : ∀ ℓ : Fin 4, ℓ = 2 ∨ ℓ = 3 → (5 : Fin 11) ∉ (lowerA (evalP P) ℓ).vars ∧
        (5 : Fin 11) ∉ (lowerB (evalP P) ℓ).vars := fun ℓ hℓ ↦ by
      have hfm5 : ∀ s : Fin 8, s ≠ 7 → faceMap ℓ s ≠ 5 := by
        rcases hℓ with rfl | rfl <;> intro s hs <;> fin_cases s <;> simp_all [faceMap]
      constructor
      · rw [lowerA_eq_rename hMA ℓ]; intro hm
        obtain ⟨s, hs, hvs⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        exact hfm5 s (fun h7 ↦ notMem_vars_pderiv_of_deg_le_one (hMA 7) (h7 ▸ hs)) hvs
      · rw [lowerB_eq_rename hMA ℓ]; intro hm
        obtain ⟨s, hs, hvs⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        exact hfm5 s (fun h7 ↦ notMem_vars_evalVarZero 7 P (h7 ▸ hs)) hvs
    have hfin8 : ∀ x : Fin 8, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
    rcases hfin8 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [oddTuple, pderivFrac_toRat, pderiv_X]
    · simp [oddTuple, pderivFrac_toRat, pderiv_X]
    · simp [oddTuple, pderivFrac_toRat, pderiv_X]
    · simp [oddTuple, pderivFrac_toRat, pderiv_X]
    · exact absurd rfl hi4
    · exact absurd rfl hi5
    · obtain ⟨hA, hB⟩ := hnot 2 (Or.inl rfl)
      simp [oddTuple, solCoord, pderivFrac_div, pderivFrac_neg, pderivFrac_toRat,
        pderiv_eq_zero_of_notMem_vars hA, pderiv_eq_zero_of_notMem_vars hB]
    · obtain ⟨hA, hB⟩ := hnot 3 (Or.inr rfl)
      simp [oddTuple, solCoord, pderivFrac_div, pderivFrac_neg, pderivFrac_toRat,
        pderiv_eq_zero_of_notMem_vars hA, pderiv_eq_zero_of_notMem_vars hB]
  -- Nonvanishing of `∂₁₀ w₂, ∂₁₀ w₁, ∂₅ w₄, ∂₅ w₃`:
  have hreg : regPoly (evalP P) ≠ 0 := ((genericAgree_iff (multiAffine_evalP hMA)).mp hGA).1
  have hsol_d_ne : ∀ (ℓ : Fin 4) (s : Fin 8), s.val < 7 →
      pderivFrac (faceMap ℓ s) (oddTuple P ⟨4 + ℓ.val, by omega⟩) ≠ 0 := by
    intro ℓ s hs7
    have hs7' : s ≠ 7 := fun h ↦ by subst h; simp at hs7
    have h := pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg ℓ (s := s) hs7'
    fin_cases ℓ <;> exact h
  have hd10_w2 : pderivFrac 10 (oddTuple P 6) ≠ 0 := by
    have := hsol_d_ne 2 6 (by decide); exact this
  have hd10_w1 : pderivFrac 10 (oddTuple P 7) ≠ 0 := by
    have := hsol_d_ne 3 6 (by decide); exact this
  have hd5_w4 : pderivFrac 5 (oddTuple P 4) ≠ 0 := by
    have := hsol_d_ne 0 4 (by decide); exact this
  have hd5_w3 : pderivFrac 5 (oddTuple P 5) ≠ 0 := by
    have := hsol_d_ne 1 4 (by decide); exact this
  -- Chain rule for `embO f` wrt `X 10` and `X 5`:
  have hpd10_embO : ∀ f : RatF (Fin 8) K,
      pderivFrac 10 (embO f) =
        embO (pderivFrac 6 f) * pderivFrac 10 (oddTuple P 6) +
        embO (pderivFrac 7 f) * pderivFrac 10 (oddTuple P 7) := fun f ↦ by
    rw [pderivFrac_liftRatEmb, Fin.sum_univ_eight]
    simp only [hd10_odd 0 (by decide) (by decide), hd10_odd 1 (by decide) (by decide),
      hd10_odd 2 (by decide) (by decide), hd10_odd 3 (by decide) (by decide),
      hd10_odd 4 (by decide) (by decide), hd10_odd 5 (by decide) (by decide),
      mul_zero, zero_add, add_zero]; ring
  have hpd5_embO : ∀ f : RatF (Fin 8) K,
      pderivFrac 5 (embO f) =
        embO (pderivFrac 4 f) * pderivFrac 5 (oddTuple P 4) +
        embO (pderivFrac 5 f) * pderivFrac 5 (oddTuple P 5) := fun f ↦ by
    rw [pderivFrac_liftRatEmb, Fin.sum_univ_eight]
    simp only [hd5_odd 0 (by decide) (by decide), hd5_odd 1 (by decide) (by decide),
      hd5_odd 2 (by decide) (by decide), hd5_odd 3 (by decide) (by decide),
      hd5_odd 6 (by decide) (by decide), hd5_odd 7 (by decide) (by decide),
      mul_zero, zero_add, add_zero]; ring
  -- Free-variable helpers for `aeval (cubeRestrict P (4 + u)) R` when `R.vars ⊆ {1, 2, 3}`:
  have hcr_d10 : ∀ (u : Fin 4) (hu : u = 0 ∨ u = 1) (R : MvPolynomial (Fin 8) K), R.vars ⊆ {1, 2, 3} →
      pderivFrac 10 (aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) R) = 0 := by
    intro u hu R hRv
    rw [pderivFrac_aeval, Finset.sum_eq_zero]
    intro s _
    by_cases hs : s ∈ R.vars
    · have hs3 : s = 1 ∨ s = 2 ∨ s = 3 := by have := hRv hs; simp at this; tauto
      have h0 : pderivFrac 10 (cubeRestrict P ⟨4 + u.val, by omega⟩ s) = 0 := by
        rcases hu with rfl | rfl <;> rcases hs3 with rfl | rfl | rfl <;>
          simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]
      rw [h0, mul_zero]
    · rw [pderiv_eq_zero_of_notMem_vars hs, map_zero, zero_mul]
  have hcr_d5 : ∀ (u : Fin 4) (hu : u = 2 ∨ u = 3) (R : MvPolynomial (Fin 8) K), R.vars ⊆ {1, 2, 3} →
      pderivFrac 5 (aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) R) = 0 := by
    intro u hu R hRv
    rw [pderivFrac_aeval, Finset.sum_eq_zero]
    intro s _
    by_cases hs : s ∈ R.vars
    · have hs3 : s = 1 ∨ s = 2 ∨ s = 3 := by have := hRv hs; simp at this; tauto
      have h0 : pderivFrac 5 (cubeRestrict P ⟨4 + u.val, by omega⟩ s) = 0 := by
        rcases hu with rfl | rfl <;> rcases hs3 with rfl | rfl | rfl <;>
          simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]
      rw [h0, mul_zero]
    · rw [pderiv_eq_zero_of_notMem_vars hs, map_zero, zero_mul]
  -- Define `L₄, L₅, M₆, M₇` and verify nonvanishing and free-variable derivatives:
  let Φ₄ := oddCubeFun d 4; let Φ₅ := oddCubeFun d 5
  let Φ₆ := oddCubeFun d 6; let Φ₇ := oddCubeFun d 7
  let L₄ := if isMul then pderivFrac 6 Φ₄ / Φ₄ else pderivFrac 6 Φ₄
  let L₅ := if isMul then pderivFrac 7 Φ₅ / Φ₅ else pderivFrac 7 Φ₅
  let M₆ := if isMul then pderivFrac 4 Φ₆ / Φ₆ else pderivFrac 4 Φ₆
  let M₇ := if isMul then pderivFrac 5 Φ₇ / Φ₇ else pderivFrac 5 Φ₇
  have hL4_ne : L₄ ≠ 0 := by
    have h6 := oddCubeFun_up_pderiv_ne d hirr hvars 0 6 (by decide)
    cases isMul <;> simp only [L₄, Φ₄, Bool.false_eq_true, ↓reduceIte]
    · exact h6
    · exact div_ne_zero h6 (oddCubeFun_up_ne_zero d hirr hvars 0)
  have hL5_ne : L₅ ≠ 0 := by
    have h7 := oddCubeFun_up_pderiv_ne d hirr hvars 1 6 (by decide)
    cases isMul <;> simp only [L₅, Φ₅, Bool.false_eq_true, ↓reduceIte]
    · exact h7
    · exact div_ne_zero h7 (oddCubeFun_up_ne_zero d hirr hvars 1)
  have hM6_ne : M₆ ≠ 0 := by
    have h4 := oddCubeFun_up_pderiv_ne d hirr hvars 2 4 (by decide)
    cases isMul <;> simp only [M₆, Φ₆, Bool.false_eq_true, ↓reduceIte]
    · exact h4
    · exact div_ne_zero h4 (oddCubeFun_up_ne_zero d hirr hvars 2)
  have hM7_ne : M₇ ≠ 0 := by
    have h5 := oddCubeFun_up_pderiv_ne d hirr hvars 3 4 (by decide)
    cases isMul <;> simp only [M₇, Φ₇, Bool.false_eq_true, ↓reduceIte]
    · exact h5
    · exact div_ne_zero h5 (oddCubeFun_up_ne_zero d hirr hvars 3)
  -- Derive the two ratio equations `(1)` and `(2)` in `RatF (Fin 11) K`:
  have hrat10 : pderivFrac 10 (oddTuple P 6) / pderivFrac 10 (oddTuple P 7) = embO (L₅ / L₄) := by
    have h4_d7 : pderivFrac 7 Φ₄ = 0 := oddCubeFun_up_pderiv_off d 0 7 (by decide)
    have h5_d6 : pderivFrac 6 Φ₅ = 0 := oddCubeFun_up_pderiv_off d 1 6 (by decide)
    have heq : embO L₄ * pderivFrac 10 (oddTuple P 6) = embO L₅ * pderivFrac 10 (oddTuple P 7) := by
      cases isMul
      · simp only [L₄, L₅, Bool.false_eq_true, ↓reduceIte]
        have h4 := hpsi_ev 0; have h5 := hpsi_ev 1
        simp only [Bool.false_eq_true, ↓reduceIte] at h4 h5
        have h4eq : d.psiCube 4 = solCoord P 15 + aeval (cubeRestrict P 4) P_o / aeval (cubeRestrict P 4) Q_o := h4.2
        have h5eq : d.psiCube 5 = solCoord P 15 + aeval (cubeRestrict P 5) P_o / aeval (cubeRestrict P 5) Q_o := h5.2
        have hdiff : embO (Φ₄ - Φ₅) =
            aeval (cubeRestrict P 4) P_o / aeval (cubeRestrict P 4) Q_o -
            aeval (cubeRestrict P 5) P_o / aeval (cubeRestrict P 5) Q_o := by
          have ho4 : embO Φ₄ = d.psiCube 4 := hodd_up 0
          have ho5 : embO Φ₅ = d.psiCube 5 := hodd_up 1
          rw [map_sub, ho4, ho5, h4eq, h5eq]; ring
        have hd := congrArg (pderivFrac 10) hdiff
        have h4P : pderivFrac 10 (aeval (cubeRestrict P 4) P_o) = 0 := hcr_d10 0 (Or.inl rfl) P_o hPo_v
        have h4Q : pderivFrac 10 (aeval (cubeRestrict P 4) Q_o) = 0 := hcr_d10 0 (Or.inl rfl) Q_o hQo_v
        have h5P : pderivFrac 10 (aeval (cubeRestrict P 5) P_o) = 0 := hcr_d10 1 (Or.inr rfl) P_o hPo_v
        have h5Q : pderivFrac 10 (aeval (cubeRestrict P 5) Q_o) = 0 := hcr_d10 1 (Or.inr rfl) Q_o hQo_v
        rw [hpd10_embO, pderivFrac_sub, pderivFrac_sub, h4_d7, h5_d6, sub_zero, zero_sub, map_neg,
          pderivFrac_sub, pderivFrac_div, pderivFrac_div, h4P, h4Q, h5P, h5Q] at hd
        simp only [zero_mul, mul_zero, sub_self, zero_div, neg_mul] at hd
        linear_combination hd
      · simp only [L₄, L₅, ↓reduceIte]
        have h4 := hpsi_ev 0; have h5 := hpsi_ev 1
        simp only [↓reduceIte] at h4 h5
        have h4eq : d.psiCube 4 = solCoord P 15 * (aeval (cubeRestrict P 4) P_o / aeval (cubeRestrict P 4) Q_o) := h4.2.2
        have h5eq : d.psiCube 5 = solCoord P 15 * (aeval (cubeRestrict P 5) P_o / aeval (cubeRestrict P 5) Q_o) := h5.2.2
        have ho4 : embO Φ₄ = d.psiCube 4 := hodd_up 0
        have ho5 : embO Φ₅ = d.psiCube 5 := hodd_up 1
        have hT_ne : solCoord P 15 ≠ 0 := by
          intro h0; have := ho4; rw [h4eq, h0, zero_mul] at this
          exact (map_ne_zero embO).mpr (oddCubeFun_up_ne_zero d hirr hvars 0) this
        have hquot : embO (Φ₄ / Φ₅) =
            (aeval (cubeRestrict P 4) P_o / aeval (cubeRestrict P 4) Q_o) /
            (aeval (cubeRestrict P 5) P_o / aeval (cubeRestrict P 5) Q_o) := by
          rw [map_div₀, ho4, ho5, h4eq, h5eq, mul_div_mul_left _ _ hT_ne]
        have hd := congrArg (pderivFrac 10) hquot
        have h4P : pderivFrac 10 (aeval (cubeRestrict P 4) P_o) = 0 := hcr_d10 0 (Or.inl rfl) P_o hPo_v
        have h4Q : pderivFrac 10 (aeval (cubeRestrict P 4) Q_o) = 0 := hcr_d10 0 (Or.inl rfl) Q_o hQo_v
        have h5P : pderivFrac 10 (aeval (cubeRestrict P 5) P_o) = 0 := hcr_d10 1 (Or.inr rfl) P_o hPo_v
        have h5Q : pderivFrac 10 (aeval (cubeRestrict P 5) Q_o) = 0 := hcr_d10 1 (Or.inr rfl) Q_o hQo_v
        rw [hpd10_embO, pderivFrac_div, pderivFrac_div, h4_d7, h5_d6,
          pderivFrac_div, pderivFrac_div, pderivFrac_div, h4P, h4Q, h5P, h5Q] at hd
        simp only [zero_mul, mul_zero, sub_self, zero_div, sub_zero, zero_sub, neg_div, map_div₀,
          map_neg, map_mul, map_pow] at hd ⊢
        have hΦ4_ne : embO Φ₄ ≠ 0 := (map_ne_zero embO).mpr (oddCubeFun_up_ne_zero d hirr hvars 0)
        have hΦ5_ne : embO Φ₅ ≠ 0 := (map_ne_zero embO).mpr (oddCubeFun_up_ne_zero d hirr hvars 1)
        field_simp [hΦ4_ne, hΦ5_ne] at hd ⊢
        linear_combination hd
    have hL4e : embO L₄ ≠ 0 := (map_ne_zero embO).mpr hL4_ne
    rw [map_div₀]; field_simp [hd10_w1, hL4e]; linear_combination heq
  have hrat5 : pderivFrac 5 (oddTuple P 4) / pderivFrac 5 (oddTuple P 5) = embO (M₇ / M₆) := by
    have h6_d5 : pderivFrac 5 Φ₆ = 0 := oddCubeFun_up_pderiv_off d 2 5 (by decide)
    have h7_d4 : pderivFrac 4 Φ₇ = 0 := oddCubeFun_up_pderiv_off d 3 4 (by decide)
    have heq : embO M₆ * pderivFrac 5 (oddTuple P 4) = embO M₇ * pderivFrac 5 (oddTuple P 5) := by
      cases isMul
      · simp only [M₆, M₇, Bool.false_eq_true, ↓reduceIte]
        have h6 := hpsi_ev 2; have h7 := hpsi_ev 3
        simp only [Bool.false_eq_true, ↓reduceIte] at h6 h7
        have h6eq : d.psiCube 6 = solCoord P 15 + aeval (cubeRestrict P 6) P_o / aeval (cubeRestrict P 6) Q_o := h6.2
        have h7eq : d.psiCube 7 = solCoord P 15 + aeval (cubeRestrict P 7) P_o / aeval (cubeRestrict P 7) Q_o := h7.2
        have ho6 : embO Φ₆ = d.psiCube 6 := hodd_up 2
        have ho7 : embO Φ₇ = d.psiCube 7 := hodd_up 3
        have hdiff : embO (Φ₆ - Φ₇) =
            aeval (cubeRestrict P 6) P_o / aeval (cubeRestrict P 6) Q_o -
            aeval (cubeRestrict P 7) P_o / aeval (cubeRestrict P 7) Q_o := by
          rw [map_sub, ho6, ho7, h6eq, h7eq]; ring
        have hd := congrArg (pderivFrac 5) hdiff
        have h6P : pderivFrac 5 (aeval (cubeRestrict P 6) P_o) = 0 := hcr_d5 2 (Or.inl rfl) P_o hPo_v
        have h6Q : pderivFrac 5 (aeval (cubeRestrict P 6) Q_o) = 0 := hcr_d5 2 (Or.inl rfl) Q_o hQo_v
        have h7P : pderivFrac 5 (aeval (cubeRestrict P 7) P_o) = 0 := hcr_d5 3 (Or.inr rfl) P_o hPo_v
        have h7Q : pderivFrac 5 (aeval (cubeRestrict P 7) Q_o) = 0 := hcr_d5 3 (Or.inr rfl) Q_o hQo_v
        rw [hpd5_embO, pderivFrac_sub, pderivFrac_sub, h6_d5, h7_d4, sub_zero, zero_sub, map_neg,
          pderivFrac_sub, pderivFrac_div, pderivFrac_div, h6P, h6Q, h7P, h7Q] at hd
        simp only [zero_mul, mul_zero, sub_self, zero_div, neg_mul] at hd
        linear_combination hd
      · simp only [M₆, M₇, ↓reduceIte]
        have h6 := hpsi_ev 2; have h7 := hpsi_ev 3
        simp only [↓reduceIte] at h6 h7
        have h6eq : d.psiCube 6 = solCoord P 15 * (aeval (cubeRestrict P 6) P_o / aeval (cubeRestrict P 6) Q_o) := h6.2.2
        have h7eq : d.psiCube 7 = solCoord P 15 * (aeval (cubeRestrict P 7) P_o / aeval (cubeRestrict P 7) Q_o) := h7.2.2
        have ho6 : embO Φ₆ = d.psiCube 6 := hodd_up 2
        have ho7 : embO Φ₇ = d.psiCube 7 := hodd_up 3
        have hT_ne : solCoord P 15 ≠ 0 := by
          intro h0; have := ho6; rw [h6eq, h0, zero_mul] at this
          exact (map_ne_zero embO).mpr (oddCubeFun_up_ne_zero d hirr hvars 2) this
        have hquot : embO (Φ₆ / Φ₇) =
            (aeval (cubeRestrict P 6) P_o / aeval (cubeRestrict P 6) Q_o) /
            (aeval (cubeRestrict P 7) P_o / aeval (cubeRestrict P 7) Q_o) := by
          rw [map_div₀, ho6, ho7, h6eq, h7eq, mul_div_mul_left _ _ hT_ne]
        have hd := congrArg (pderivFrac 5) hquot
        have h6P : pderivFrac 5 (aeval (cubeRestrict P 6) P_o) = 0 := hcr_d5 2 (Or.inl rfl) P_o hPo_v
        have h6Q : pderivFrac 5 (aeval (cubeRestrict P 6) Q_o) = 0 := hcr_d5 2 (Or.inl rfl) Q_o hQo_v
        have h7P : pderivFrac 5 (aeval (cubeRestrict P 7) P_o) = 0 := hcr_d5 3 (Or.inr rfl) P_o hPo_v
        have h7Q : pderivFrac 5 (aeval (cubeRestrict P 7) Q_o) = 0 := hcr_d5 3 (Or.inr rfl) Q_o hQo_v
        rw [hpd5_embO, pderivFrac_div, pderivFrac_div, h6_d5, h7_d4,
          pderivFrac_div, pderivFrac_div, pderivFrac_div, h6P, h6Q, h7P, h7Q] at hd
        simp only [zero_mul, mul_zero, sub_self, zero_div, sub_zero, zero_sub, neg_div, map_div₀,
          map_neg, map_mul, map_pow] at hd ⊢
        have hΦ6_ne : embO Φ₆ ≠ 0 := (map_ne_zero embO).mpr (oddCubeFun_up_ne_zero d hirr hvars 2)
        have hΦ7_ne : embO Φ₇ ≠ 0 := (map_ne_zero embO).mpr (oddCubeFun_up_ne_zero d hirr hvars 3)
        field_simp [hΦ6_ne, hΦ7_ne] at hd ⊢
        linear_combination hd
    have hM6e : embO M₆ ≠ 0 := (map_ne_zero embO).mpr hM6_ne
    rw [map_div₀]; field_simp [hd5_w3, hM6e]; linear_combination heq
  -- Differentiate `hrat10` wrt `X 5` ⇒ `step4_c`!
  have hstep4_c : pderivFrac 4 (L₅ / L₄) * M₇ + pderivFrac 5 (L₅ / L₄) * M₆ = 0 := by
    have hd5_lhs : pderivFrac 5 (pderivFrac 10 (oddTuple P 6) / pderivFrac 10 (oddTuple P 7)) = 0 := by
      rw [pderivFrac_div, pderivFrac_comm 5 10, pderivFrac_comm 5 10,
        hd5_odd 6 (by decide) (by decide), hd5_odd 7 (by decide) (by decide)]
      simp only [pderivFrac_zero, zero_mul, mul_zero, sub_self, zero_div]
    have hd5_rhs := congrArg (pderivFrac 5) hrat10
    rw [hd5_lhs, hpd5_embO] at hd5_rhs
    have hM6e : embO M₆ ≠ 0 := (map_ne_zero embO).mpr hM6_ne
    have hrat5' : pderivFrac 5 (oddTuple P 4) = embO (M₇ / M₆) * pderivFrac 5 (oddTuple P 5) := by
      rw [← hrat5, div_mul_cancel₀ _ hd5_w3]
    rw [hrat5'] at hd5_rhs
    have hfac : embO (pderivFrac 4 (L₅ / L₄) * M₇ + pderivFrac 5 (L₅ / L₄) * M₆) *
        (pderivFrac 5 (oddTuple P 5) / embO M₆) = 0 := by
      simp only [map_add, map_mul, map_div₀] at hd5_rhs ⊢
      field_simp [hM6e] at hd5_rhs ⊢; linear_combination -hd5_rhs
    exact (RingHom.injective embO) (by
      rw [map_zero]
      exact (mul_eq_zero.mp hfac).resolve_right (div_ne_zero hd5_w3 hM6e))
  -- Differentiate `hrat5` wrt `X 10` ⇒ `step4_a`!
  have hstep4_a : pderivFrac 6 (M₇ / M₆) * L₅ + pderivFrac 7 (M₇ / M₆) * L₄ = 0 := by
    have hd10_lhs : pderivFrac 10 (pderivFrac 5 (oddTuple P 4) / pderivFrac 5 (oddTuple P 5)) = 0 := by
      rw [pderivFrac_div, pderivFrac_comm 10 5, pderivFrac_comm 10 5,
        hd10_odd 4 (by decide) (by decide), hd10_odd 5 (by decide) (by decide)]
      simp only [pderivFrac_zero, zero_mul, mul_zero, sub_self, zero_div]
    have hd10_rhs := congrArg (pderivFrac 10) hrat5
    rw [hd10_lhs, hpd10_embO] at hd10_rhs
    have hL4e : embO L₄ ≠ 0 := (map_ne_zero embO).mpr hL4_ne
    have hrat10' : pderivFrac 10 (oddTuple P 6) = embO (L₅ / L₄) * pderivFrac 10 (oddTuple P 7) := by
      rw [← hrat10, div_mul_cancel₀ _ hd10_w1]
    rw [hrat10'] at hd10_rhs
    have hfac : embO (pderivFrac 6 (M₇ / M₆) * L₅ + pderivFrac 7 (M₇ / M₆) * L₄) *
        (pderivFrac 10 (oddTuple P 7) / embO L₄) = 0 := by
      simp only [map_add, map_mul, map_div₀] at hd10_rhs ⊢
      field_simp [hL4e] at hd10_rhs ⊢; linear_combination -hd10_rhs
    exact (RingHom.injective embO) (by
      rw [map_zero]
      exact (mul_eq_zero.mp hfac).resolve_right (div_ne_zero hd10_w1 hL4e))
  -- Differentiate `step4_c` wrt `X 3` ⇒ `∂₃ M₇ = 0 ∨ ∂₀(∂₄ L₄ / L₄) = 0`, then pull back to `d.Phi`!
  refine ⟨hstep4_c, hstep4_a, ?_⟩
  have hd3_L4 : pderivFrac 3 L₄ = 0 := by
    have h3 : pderivFrac 3 Φ₄ = 0 := oddCubeFun_up_pderiv_off d 0 3 (by decide)
    cases isMul <;> simp only [L₄, Bool.false_eq_true, ↓reduceIte]
    · rw [pderivFrac_comm, h3, pderivFrac_zero]
    · rw [pderivFrac_div, pderivFrac_comm 3 6, h3, pderivFrac_zero, zero_mul, mul_zero, sub_self, zero_div]
  have hd3_L5 : pderivFrac 3 L₅ = 0 := by
    have h3 : pderivFrac 3 Φ₅ = 0 := oddCubeFun_up_pderiv_off d 1 3 (by decide)
    cases isMul <;> simp only [L₅, Bool.false_eq_true, ↓reduceIte]
    · rw [pderivFrac_comm, h3, pderivFrac_zero]
    · rw [pderivFrac_div, pderivFrac_comm 3 7, h3, pderivFrac_zero, zero_mul, mul_zero, sub_self, zero_div]
  have hd3_M6 : pderivFrac 3 M₆ = 0 := by
    have h3 : pderivFrac 3 Φ₆ = 0 := oddCubeFun_up_pderiv_off d 2 3 (by decide)
    cases isMul <;> simp only [M₆, Bool.false_eq_true, ↓reduceIte]
    · rw [pderivFrac_comm, h3, pderivFrac_zero]
    · rw [pderivFrac_div, pderivFrac_comm 3 4, h3, pderivFrac_zero, zero_mul, mul_zero, sub_self, zero_div]
  have hd3 := congrArg (pderivFrac 3) hstep4_c
  have hd3_q : pderivFrac 3 (L₅ / L₄) = 0 := by rw [pderivFrac_div, hd3_L5, hd3_L4, zero_mul, mul_zero, sub_self, zero_div]
  rw [pderivFrac_add, pderivFrac_mul, pderivFrac_mul, pderivFrac_zero,
    pderivFrac_comm 3 4, pderivFrac_comm 3 5, hd3_q, hd3_M6] at hd3
  simp only [pderivFrac_zero, zero_mul, mul_zero, zero_add, add_zero] at hd3
  -- Pull back `pderivFrac 3 M₇ = 0` or `pderivFrac 4 (L₅ / L₄) = 0` to `d.Phi`:
  let σ7 : Fin 8 ≃ Fin 8 :=
    { toFun := ![3, 0, 1, 2, 5, 6, 7, 4]
      invFun := ![1, 2, 3, 0, 7, 4, 5, 6]
      left_inv := by intro x; fin_cases x <;> rfl
      right_inv := by intro x; fin_cases x <;> rfl }
  have hΦ7_eq : Φ₇ = ratPerm1 σ7 d.Phi := by
    have hmap : ∀ s ∈ evenSlots, oddCubeMap 7 s = σ7 s := fun s hs ↦ by
      have : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
        have : s ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hs; simp at this; tauto
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    have hren : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ evenSlots →
        rename (oddCubeMap 7) Q = rename σ7 Q := fun Q hQv ↦ by
      rw [rename_eq_aeval, rename_eq_aeval]
      exact aeval_congr_vars fun s hs ↦ by simp only [Function.comp_apply, hmap s (hQv hs)]
    simp only [Φ₇, oddCubeFun, ParityPencilData.Phi, map_div₀, ratPerm1_toRat,
      show ¬((7 : Fin 8).val < 4) by decide, ↓reduceIte, hren d.A d.hA_vars, hren d.B d.hB_vars]
  rcases mul_eq_zero.mp hd3 with h4q | h3M7
  · -- `pderivFrac 4 (L₅ / L₄) = 0`: differentiate wrt `X 0` (`L₅` is free of `X 0`)!
    have hd0_L5 : pderivFrac 0 L₅ = 0 := by
      have h0 : pderivFrac 0 Φ₅ = 0 := oddCubeFun_up_pderiv_off d 1 0 (by decide)
      cases isMul <;> simp only [L₅, Bool.false_eq_true, ↓reduceIte]
      · rw [pderivFrac_comm, h0, pderivFrac_zero]
      · rw [pderivFrac_div, pderivFrac_comm 0 7, h0, pderivFrac_zero, zero_mul, mul_zero, sub_self, zero_div]
    have h4L : pderivFrac 4 L₅ / L₅ - pderivFrac 4 L₄ / L₄ = 0 := by
      rw [pderivFrac_div, div_eq_zero_iff] at h4q
      have hnum := h4q.resolve_right (pow_ne_zero 2 hL4_ne)
      field_simp [hL4_ne, hL5_ne]; linear_combination hnum
    have h04 : pderivFrac 0 (pderivFrac 4 L₄ / L₄) = 0 := by
      have hd0 := congrArg (pderivFrac 0) h4L
      rw [pderivFrac_sub, pderivFrac_div, pderivFrac_comm 0 4, hd0_L5, pderivFrac_zero, pderivFrac_zero,
        zero_mul, mul_zero, sub_self, zero_div, zero_sub, neg_eq_zero] at hd0
      exact hd0
    -- `Φ₄ = d.Phi` literally (since `oddCubeMap 4` is the identity on `evenSlots = {0, 4, 5, 6}`)!
    have hΦ4_eq : Φ₄ = d.Phi := by
      have hren : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ evenSlots → rename (oddCubeMap 4) Q = Q := fun Q hQv ↦ by
        conv_rhs => rw [← aeval_X_left_apply Q]
        rw [rename_eq_aeval]
        refine aeval_congr_vars fun s hs ↦ ?_
        have : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
          have : s ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hQv hs; simp at this; tauto
        rcases this with rfl | rfl | rfl | rfl <;> rfl
      simp only [Φ₄, oddCubeFun, ParityPencilData.Phi, show ¬((4 : Fin 8).val < 4) by decide,
        ↓reduceIte, hren d.A d.hA_vars, hren d.B d.hB_vars]
    right; rwa [← hΦ4_eq]
  · -- `pderivFrac 3 M₇ = 0`: pull back via `σ7` (`σ7 0 = 3, σ7 4 = 5`)!
    left
    have hM7_eq : M₇ = ratPerm1 σ7 (if isMul then pderivFrac 4 d.Phi / d.Phi else pderivFrac 4 d.Phi) := by
      have hs5 : σ7.symm 5 = 4 := rfl
      cases isMul <;> simp only [M₇, hΦ7_eq, pderivFrac_ratPerm1, hs5, map_div₀, Bool.false_eq_true, ↓reduceIte]
    rw [hM7_eq, pderivFrac_ratPerm1] at h3M7
    have hs3 : σ7.symm 3 = 0 := rfl
    rw [hs3] at h3M7
    exact (RingHom.injective (ratPerm1 (K := K) σ7)) (by rw [map_zero]; exact h3M7)


end ParityRank2Pivot1Proof

end

end IntegrableSystems.CubeType.O2Direct
