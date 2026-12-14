module

public import IntegrableSystems.Classification.O2Direct.FracPDeriv
public import IntegrableSystems.Classification.O2Direct.IrrClassHelpers
public import IntegrableSystems.Classification.CubeTypeFirstOrderStarCycle

/-!
# Generic 4-cube solutions in the rational function field `RatF (Fin 11) K`

Shared algebraic infrastructure for the direct O2 classification programme (`ZeroFirstOrderType`
and `ParityRank2`). Zero dependency on `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial
open O2MainConditional O2SepLevelTwist O2ListLevelTwist MixedTwistedPole O2Thm5Statement
open FirstOrderStarCycle HomRedFactor

noncomputable section

variable {K : Type*} [Field K]

/-! ## Small `MvPolynomial` helpers -/

theorem aeval_congr_vars {σ : Type*} {A : Type*} [CommRing A] [Algebra K A]
    {P : MvPolynomial σ K} {f g : σ → A} (h : ∀ v ∈ P.vars, f v = g v) :
    aeval f P = aeval g P := by
  classical
  rw [as_sum P, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [aeval_monomial]
  congr 1
  rw [Finsupp.prod, Finsupp.prod]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  rw [h v ((mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩)]

theorem eval_congr_vars {σ : Type*} {P : MvPolynomial σ K} {f g : σ → K}
    (h : ∀ v ∈ P.vars, f v = g v) : MvPolynomial.eval f P = MvPolynomial.eval g P :=
  aeval_congr_vars h

theorem eval_aeval_eq {σ τ : Type*} (f : σ → MvPolynomial τ K) (z : τ → K)
    (P : MvPolynomial σ K) :
    MvPolynomial.eval z (aeval f P) = MvPolynomial.eval (fun s ↦ MvPolynomial.eval z (f s)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s ih => simp only [map_mul, aeval_X, eval_X, ih]

theorem toRat_rename {σ τ : Type*} (f : σ → τ) (P : MvPolynomial σ K) :
    toRat (rename f P) = aeval (fun s ↦ toRat (X (f s))) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [rename_C, aeval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s ih => simp only [map_mul, rename_X, aeval_X, ih]

theorem vars_pderiv_subset {σ : Type*} [DecidableEq σ] (s : σ) (P : MvPolynomial σ K) :
    (pderiv s P).vars ⊆ P.vars := by
  classical
  intro v hv
  obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
  rw [mem_support_iff, coeff_pderiv] at hm
  have hnz : P.coeff (m + Finsupp.single s 1) ≠ 0 := left_ne_zero_of_mul hm
  have hv' : v ∈ (m + Finsupp.single s 1).support := by
    rw [Finsupp.mem_support_iff] at hmv ⊢
    simp only [Finsupp.add_apply]; omega
  exact (mem_vars_iff_mem_support v).mpr ⟨m + Finsupp.single s 1, mem_support_iff.mpr hnz, hv'⟩

theorem degreeOf_pderiv_le_self {σ : Type*} [DecidableEq σ] (s v : σ)
    (P : MvPolynomial σ K) : (pderiv s P).degreeOf v ≤ P.degreeOf v := by
  classical
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  rw [mem_support_iff, coeff_pderiv] at hm
  have hnz : P.coeff (m + Finsupp.single s 1) ≠ 0 := left_ne_zero_of_mul hm
  have hle : (m + Finsupp.single s 1 : σ →₀ ℕ) v ≤ P.degreeOf v :=
    degreeOf_eq_sup v P ▸ Finset.le_sup (f := fun n : σ →₀ ℕ ↦ n v) (mem_support_iff.mpr hnz)
  simp only [Finsupp.add_apply] at hle
  omega

private theorem coeff_eq_zero_of_degreeOf_lt {σ : Type*} [DecidableEq σ] {P : MvPolynomial σ K}
    {s : σ} {m : σ →₀ ℕ} (hlt : P.degreeOf s < m s) : P.coeff m = 0 := by
  classical
  by_contra hnz
  have hle : m s ≤ P.degreeOf s :=
    degreeOf_eq_sup s P ▸ Finset.le_sup (f := fun n : σ →₀ ℕ ↦ n s) (mem_support_iff.mpr hnz)
  omega

/-- Over a field, `degreeOf v (p * q) = degreeOf v p + degreeOf v q` for nonzero `p, q`. -/
theorem degreeOf_mul_eq_add {σ : Type*} [DecidableEq σ] {p q : MvPolynomial σ K}
    (hp : p ≠ 0) (hq : q ≠ 0) (v : σ) :
    (p * q).degreeOf v = p.degreeOf v + q.degreeOf v := by
  classical
  let φ : MvPolynomial σ K →+* Polynomial (MvPolynomial σ K) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (fun w ↦ if w = v then Polynomial.X else Polynomial.C (X w))
  have hφ_eval : ∀ r : MvPolynomial σ K, Polynomial.eval (X v) (φ r) = r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add a b ha hb => simp only [map_add, Polynomial.eval_add, ha, hb]
    | mul_X a w ih =>
      simp only [map_mul, Polynomial.eval_mul, ih]
      rw [show φ (X w) = if w = v then Polynomial.X else Polynomial.C (X w) from eval₂Hom_X' _ _ w]
      by_cases hw : w = v
      · subst hw; simp
      · simp [hw]
  have hφ_ne : ∀ r : MvPolynomial σ K, r ≠ 0 → φ r ≠ 0 := fun r hr h0 ↦
    hr (by rw [← hφ_eval r, h0, Polynomial.eval_zero])
  have hφ_mon : ∀ (d : σ →₀ ℕ) (a : K),
      φ (monomial d a) = Polynomial.C (monomial (d - Finsupp.single v (d v)) a) * Polynomial.X ^ (d v) := by
    intro d a
    simp only [φ, eval₂Hom_monomial, RingHom.comp_apply]
    have hprod : d.prod (fun w e ↦ (if w = v then (Polynomial.X : Polynomial (MvPolynomial σ K))
        else Polynomial.C (X w)) ^ e) =
        Polynomial.C (monomial (d - Finsupp.single v (d v)) 1) * Polynomial.X ^ (d v) := by
      rw [Finsupp.prod]
      have h1 : ∀ S : Finset σ,
          ∏ w ∈ S, (if w = v then (Polynomial.X : Polynomial (MvPolynomial σ K))
            else Polynomial.C (X w)) ^ d w =
            Polynomial.C (∏ w ∈ S.erase v, (X w : MvPolynomial σ K) ^ d w) *
              if v ∈ S then Polynomial.X ^ d v else 1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert x S hx ih =>
          rw [Finset.prod_insert hx, ih]
          by_cases hxv : x = v
          · subst hxv
            simp only [Finset.erase_insert hx, Finset.erase_eq_of_notMem hx, ↓reduceIte,
              mem_insert_self, hx]
            ring
          · have hmem : v ∈ insert x S ↔ v ∈ S := by simp [Ne.symm hxv]
            simp only [Finset.erase_insert_of_ne hxv,
              Finset.prod_insert (fun h ↦ hx (mem_of_mem_erase h)), hxv, ↓reduceIte, map_mul, hmem,
              ← map_pow]
            split_ifs <;> ring
      rw [h1 d.support]
      by_cases hv : v ∈ d.support
      · rw [ite_eq_left hv]
        congr 2
        rw [monomial_eq, C_1, one_mul, Finsupp.prod]
        have hsupp : (d - Finsupp.single v (d v)).support = d.support.erase v := by
          ext w; simp only [Finsupp.mem_support_iff, Finset.mem_erase, Finsupp.tsub_apply]
          by_cases hwv : w = v
          · subst hwv; simp
          · simp [hwv, Finsupp.single_eq_of_ne hwv]
        rw [hsupp]
        refine Finset.prod_congr rfl fun w hw ↦ ?_
        have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
        simp [Finsupp.single_eq_of_ne hwv]
      · have hdv : d v = 0 := not_not.mp (mt Finsupp.mem_support_iff.mpr hv)
        rw [ite_eq_right hv, hdv, pow_zero, Finsupp.single_zero, tsub_zero]
        congr 2
        rw [monomial_eq, C_1, one_mul, Finsupp.prod, Finset.erase_eq_of_notMem hv]
    rw [hprod, ← mul_assoc, ← Polynomial.C_mul, C_mul_monomial, mul_one]
  have hφ_coeff : ∀ (r : MvPolynomial σ K) (k : ℕ),
      (φ r).coeff k = ∑ m ∈ r.support.filter (fun m ↦ m v = k),
        monomial (m - Finsupp.single v k) (r.coeff m) := by
    intro r k
    conv_lhs => rw [as_sum r, map_sum]
    rw [Polynomial.finsetSum_coeff]
    rw [← Finset.sum_filter_add_sum_filter_not r.support (fun m ↦ m v = k)]
    have h1 : ∀ m ∈ r.support.filter (fun m ↦ m v = k),
        (φ (monomial m (r.coeff m))).coeff k = monomial (m - Finsupp.single v k) (r.coeff m) := by
      intro m hm
      have hmv : m v = k := (Finset.mem_filter.mp hm).2
      rw [hφ_mon, Polynomial.coeff_C_mul_X_pow, ite_eq_left hmv.symm, hmv]
    have h2 : ∀ m ∈ r.support.filter (fun m ↦ ¬ m v = k),
        (φ (monomial m (r.coeff m))).coeff k = 0 := by
      intro m hm
      have hmv : m v ≠ k := (Finset.mem_filter.mp hm).2
      rw [hφ_mon, Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hmv)]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const_zero, add_zero]
  have hφ_deg : ∀ r : MvPolynomial σ K, (φ r).natDegree = r.degreeOf v := by
    intro r
    by_cases hr : r = 0
    · subst hr; simp
    · apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
        rw [hφ_coeff]
        have hempty : r.support.filter (fun m ↦ m v = k) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro m hm heq
          have hle : m v ≤ r.degreeOf v :=
            degreeOf_eq_sup v r ▸ Finset.le_sup (f := fun n : σ →₀ ℕ ↦ n v) hm
          omega
        rw [hempty, Finset.sum_empty]
      · have hne : r.support.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hr)
        obtain ⟨m0, hm0, hmax⟩ := Finset.exists_mem_eq_sup r.support hne (fun m ↦ m v)
        have hm0v : m0 v = r.degreeOf v := by rw [degreeOf_eq_sup, hmax]
        refine Polynomial.le_natDegree_of_ne_zero ?_
        intro h0
        have hce := congrArg (fun f : MvPolynomial σ K ↦ f.coeff (m0 - Finsupp.single v (r.degreeOf v))) h0
        rw [hφ_coeff, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero] at hce
        have hterm : ∀ m ∈ r.support.filter (fun m ↦ m v = r.degreeOf v),
            (monomial (m - Finsupp.single v (r.degreeOf v)) (r.coeff m)).coeff
              (m0 - Finsupp.single v (r.degreeOf v)) = if m = m0 then r.coeff m else 0 := by
          intro m hm
          have hmv : m v = r.degreeOf v := (Finset.mem_filter.mp hm).2
          rw [coeff_monomial]
          have hiff : m - Finsupp.single v (r.degreeOf v) = m0 - Finsupp.single v (r.degreeOf v) ↔
              m = m0 := by
            constructor
            · intro heq
              ext w
              have hw := congrArg (fun f : σ →₀ ℕ ↦ f w) heq
              by_cases hwv : w = v
              · subst hwv; rw [hmv, hm0v]
              · simpa [Finsupp.single_eq_of_ne hwv] using hw
            · intro heq; rw [heq]
          by_cases hmm : m = m0
          · rw [ite_eq_left (hiff.mpr hmm), ite_eq_left hmm]
          · rw [ite_eq_right (mt hiff.mp hmm), ite_eq_right hmm]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_filter.mpr ⟨hm0, hm0v⟩)] at hce
        exact mem_support_iff.mp hm0 hce
  rw [← hφ_deg (p * q), map_mul, Polynomial.natDegree_mul (hφ_ne p hp) (hφ_ne q hq),
    hφ_deg p, hφ_deg q]

theorem vars_eq_empty_of_isUnit {f : MvPolynomial (Fin 8) K} (hf : IsUnit f) :
    f.vars = ∅ := by
  classical
  obtain ⟨g, hfg⟩ := hf.exists_right_inv
  have hf0 : f ≠ 0 := fun h ↦ by rw [h, zero_mul] at hfg; exact zero_ne_one hfg
  have hg0 : g ≠ 0 := fun h ↦ by rw [h, mul_zero] at hfg; exact zero_ne_one hfg
  ext v; simp only [Finset.notMem_empty, iff_false]
  intro hv
  have h1 : f.degreeOf v ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hv
  have h2 := congrArg (degreeOf v) hfg
  rw [degreeOf_mul_eq_add hf0 hg0, degreeOf_one] at h2
  omega

theorem eq_C_of_vars_empty {f : MvPolynomial (Fin 8) K} (hf : f.vars = ∅) :
    f = C (f.coeff 0) := by
  classical
  ext m
  rw [coeff_C]
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right (Ne.symm hm)]
    by_contra hnz
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hm
    have hmem : v ∈ f.vars := (mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hnz, hv⟩
    rw [hf] at hmem; exact Finset.notMem_empty _ hmem

theorem vars_C_mul_eq {c : K} (hc : c ≠ 0) (P : MvPolynomial (Fin 8) K) :
    (C c * P).vars = P.vars := by
  classical
  ext v
  simp [mem_vars_iff_mem_support, mem_support_iff, coeff_C_mul, hc]

/-! ## 4-cube vertex and cube indexing -/

/-- The 8 three-cubes of the 4-cube, giving the global vertex index in `Fin 16` at each local
slot `Fin 8`. -/
def cubeVertex : Fin 8 → Fin 8 → Fin 16 :=
  ![![0, 1, 2, 3, 5, 6, 8, 11],
    ![0, 1, 2, 4, 5, 7, 9, 12],
    ![0, 1, 3, 4, 6, 7, 10, 13],
    ![0, 2, 3, 4, 8, 9, 10, 14],
    ![1, 5, 6, 7, 11, 12, 13, 15],
    ![2, 5, 8, 9, 11, 12, 14, 15],
    ![3, 6, 8, 10, 11, 13, 14, 15],
    ![4, 7, 9, 10, 12, 13, 14, 15]]

/-- The unique pivot initial coordinate for each of the 3 lower faces entering upper cube `i`. -/
def upperPivotCoord : Fin 4 → Fin 3 → Fin 11 :=
  ![![8, 9, 10], ![6, 7, 10], ![5, 7, 9], ![5, 6, 8]]

/-- The local slot in `upperLow i k` holding `upperPivotCoord i k`. -/
def upperPivotSlot : Fin 4 → Fin 3 → Fin 8 :=
  ![![6, 6, 6], ![5, 5, 6], ![4, 5, 5], ![4, 4, 4]]

theorem faceMap_upperPivotSlot (i : Fin 4) (k : Fin 3) :
    faceMap (upperLow i k) (upperPivotSlot i k) = upperPivotCoord i k := by
  fin_cases i <;> fin_cases k <;> decide

theorem upperPivotSlot_ne_seven (i : Fin 4) (k : Fin 3) : upperPivotSlot i k ≠ 7 := by
  fin_cases i <;> fin_cases k <;> decide

theorem upperPivotCoord_not_mem_other (i : Fin 4) (k k' : Fin 3) (hkk : k ≠ k') (s : Fin 8)
    (hs : s ≠ 7) : faceMap (upperLow i k') s ≠ upperPivotCoord i k := by
  fin_cases i <;> fin_cases k <;> fin_cases k' <;> fin_cases s <;> simp_all [upperLow, faceMap,
    upperPivotCoord]

theorem upperPivotCoord_ne_upperRaw (i : Fin 4) (k : Fin 3) (s : Fin 4) :
    upperPivotCoord i k ≠ upperRaw i s := by
  fin_cases i <;> fin_cases k <;> fin_cases s <;> decide

theorem upperPivotCoord_injective (i : Fin 4) : Function.Injective (upperPivotCoord i) := by
  intro a b hab
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [upperPivotCoord]

theorem upperRaw_injective (i : Fin 4) : Function.Injective (upperRaw i) := by
  intro a b hab
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [upperRaw]

/-- The 16 coordinates of the generic 4-cube solution of `P` in `RatF (Fin 11) K`. -/
def solCoord (P : MvPolynomial (Fin 8) K) : Fin 16 → RatF (Fin 11) K :=
  ![toRat (X 0), toRat (X 1), toRat (X 2), toRat (X 3), toRat (X 4),
    toRat (X 5), toRat (X 6), toRat (X 7), toRat (X 8), toRat (X 9), toRat (X 10),
    -toRat (lowerB (evalP P) 0) / toRat (lowerA (evalP P) 0),
    -toRat (lowerB (evalP P) 1) / toRat (lowerA (evalP P) 1),
    -toRat (lowerB (evalP P) 2) / toRat (lowerA (evalP P) 2),
    -toRat (lowerB (evalP P) 3) / toRat (lowerA (evalP P) 3),
    -toRat (upperB (evalP P) 0) / toRat (upperA (evalP P) 0)]

/-- The 8-tuple of coordinates of cube `c : Fin 8` on the generic 4-cube solution. -/
def cubeRestrict (P : MvPolynomial (Fin 8) K) (c : Fin 8) : Fin 8 → RatF (Fin 11) K :=
  fun s ↦ solCoord P (cubeVertex c s)

/-- The gradient of `P` on cube `c` at local slot `s`. -/
def gradP (P : MvPolynomial (Fin 8) K) (c s : Fin 8) : RatF (Fin 11) K :=
  aeval (cubeRestrict P c) (pderiv s P)

theorem solCoord_init (P : MvPolynomial (Fin 8) K) (u : Fin 11) :
    solCoord P ⟨u.val, by omega⟩ = toRat (X u) := by
  fin_cases u <;> rfl

theorem solCoord_lower (P : MvPolynomial (Fin 8) K) (ℓ : Fin 4) :
    solCoord P ⟨11 + ℓ.val, by omega⟩ =
      -toRat (lowerB (evalP P) ℓ) / toRat (lowerA (evalP P) ℓ) := by
  fin_cases ℓ <;> rfl

theorem cubeRestrict_upper_raw (P : MvPolynomial (Fin 8) K) (i : Fin 4) (s : Fin 4) :
    cubeRestrict P ⟨4 + i.val, by omega⟩ ⟨s.val, by omega⟩ = toRat (X (upperRaw i s)) := by
  fin_cases i <;> fin_cases s <;> rfl

theorem cubeRestrict_upper_low (P : MvPolynomial (Fin 8) K) (i : Fin 4) (k : Fin 3) :
    cubeRestrict P ⟨4 + i.val, by omega⟩ ⟨4 + k.val, by omega⟩ =
      solCoord P ⟨11 + (upperLow i k).val, by omega⟩ := by
  fin_cases i <;> fin_cases k <;> rfl

theorem cubeRestrict_upper_seven (P : MvPolynomial (Fin 8) K) (i : Fin 4) :
    cubeRestrict P ⟨4 + i.val, by omega⟩ 7 = solCoord P 15 := by
  fin_cases i <;> rfl

/-! ## Basic nonvanishing and cross identities from `GenericAgree` -/

theorem lowerA_ne_zero_of_reg {P : MvPolynomial (Fin 8) K} (hreg : regPoly (evalP P) ≠ 0)
    (ℓ : Fin 4) : lowerA (evalP P) ℓ ≠ 0 := fun h0 ↦ hreg (by
  rw [regPoly, Finset.prod_eq_zero (mem_univ ℓ) h0, zero_mul])

theorem upperA_ne_zero_of_reg {P : MvPolynomial (Fin 8) K} (hreg : regPoly (evalP P) ≠ 0)
    (i : Fin 4) : upperA (evalP P) i ≠ 0 := fun h0 ↦ hreg (by
  rw [regPoly, Finset.prod_eq_zero (mem_univ i) h0, mul_zero])

theorem crossPoly_eq_zero_of_genericAgree [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) (i j : Fin 4) :
    crossPoly (evalP P) i j = 0 := by
  obtain ⟨hreg, h1, h2, h3⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have hA0 := upperA_ne_zero_of_reg hreg 0
  have h0 : ∀ m : Fin 4, crossPoly (evalP P) 0 m = 0 := fun m ↦ by
    fin_cases m
    · simp [crossPoly]
    · exact h1
    · exact h2
    · exact h3
  have hi := h0 i; have hj := h0 j
  unfold crossPoly at hi hj ⊢
  refine (mul_eq_zero.mp ?_).resolve_left hA0
  linear_combination upperA (evalP P) i * hj - upperA (evalP P) j * hi

theorem solCoord_top_eq [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) (i : Fin 4) :
    solCoord P 15 = -toRat (upperB (evalP P) i) / toRat (upperA (evalP P) i) := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have hA0 : toRat (upperA (evalP P) 0) ≠ 0 := toRat_ne_zero_iff.mpr (upperA_ne_zero_of_reg hreg 0)
  have hAi : toRat (upperA (evalP P) i) ≠ 0 := toRat_ne_zero_iff.mpr (upperA_ne_zero_of_reg hreg i)
  have hc := congrArg toRat (crossPoly_eq_zero_of_genericAgree hMA hGA 0 i)
  simp only [crossPoly, map_sub, map_mul, map_zero] at hc
  change -toRat (upperB (evalP P) 0) / toRat (upperA (evalP P) 0) = _
  rw [div_eq_div_iff hA0 hAi]
  linear_combination -hc

theorem degreeOf_eq_one_of_mem_vars {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {s : Fin 8}
    (hs : s ∈ P.vars) : P.degreeOf s = 1 := by
  have hne : P.degreeOf s ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hs
  have hle := hMA s
  omega

/-! ## Multi-affine linear expansion in any slot -/

/-- Setting variable `s` of `P` to `0`. -/
def evalVarZero {σ : Type*} [DecidableEq σ] (s : σ) (P : MvPolynomial σ K) : MvPolynomial σ K :=
  aeval (update (X : σ → MvPolynomial σ K) s 0) P

theorem coeff_evalVarZero {σ : Type*} [DecidableEq σ] (s : σ) (P : MvPolynomial σ K)
    (m : σ →₀ ℕ) : (evalVarZero s P).coeff m = if m s = 0 then P.coeff m else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial d a =>
    simp only [evalVarZero, aeval_monomial, MvPolynomial.algebraMap_eq]
    by_cases hds : d s = 0
    · have hprod : d.prod (fun i e ↦ update (X : σ → MvPolynomial σ K) s 0 i ^ e) =
          monomial d 1 := by
        rw [Finsupp.prod, monomial_eq, C_1, one_mul, Finsupp.prod]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have his : i ≠ s := fun h ↦ by subst h; exact (Finsupp.mem_support_iff.mp hi) hds
        rw [update_of_ne his]
      rw [hprod, C_mul_monomial, mul_one]
      simp only [coeff_monomial]
      split_ifs with h1 h2 h2
      · rfl
      · subst h1; exact absurd hds h2
      · rfl
      · rfl
    · have hsmem : s ∈ d.support := Finsupp.mem_support_iff.mpr hds
      have hprod : d.prod (fun i e ↦ update (X : σ → MvPolynomial σ K) s 0 i ^ e) = 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_eq_zero hsmem (by simp [zero_pow hds])
      rw [hprod, mul_zero, AddMonoidAlgebra.coeff_zero]
      simp only [coeff_monomial]
      split_ifs with h1 h2
      · subst h2; exact absurd h1 hds
      · rfl
      · rfl
  | add p q hp hq =>
    have hadd : evalVarZero s (p + q) = evalVarZero s p + evalVarZero s q := map_add _ p q
    rw [hadd, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    split_ifs <;> ring

theorem notMem_vars_evalVarZero {σ : Type*} [DecidableEq σ] (s : σ) (P : MvPolynomial σ K) :
    s ∉ (evalVarZero s P).vars := by
  classical
  intro hs
  obtain ⟨m, hm, hms⟩ := (mem_vars_iff_mem_support s).mp hs
  rw [mem_support_iff, coeff_evalVarZero] at hm
  exact hm (by simp [Finsupp.mem_support_iff.mp hms])

theorem vars_evalVarZero_subset {σ : Type*} [DecidableEq σ] (s : σ) (P : MvPolynomial σ K) :
    (evalVarZero s P).vars ⊆ P.vars := by
  classical
  intro v hv
  obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
  rw [mem_support_iff, coeff_evalVarZero] at hm
  split_ifs at hm with hms
  · exact (mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hm, hmv⟩
  · exact absurd rfl hm

theorem notMem_vars_pderiv_of_deg_le_one {σ : Type*} [DecidableEq σ] {P : MvPolynomial σ K} {s : σ}
    (hdeg : P.degreeOf s ≤ 1) : s ∉ (pderiv s P).vars := by
  classical
  intro hs
  obtain ⟨m, hm, hms⟩ := (mem_vars_iff_mem_support s).mp hs
  rw [mem_support_iff, coeff_pderiv] at hm
  have hnz : P.coeff (m + Finsupp.single s 1) ≠ 0 := left_ne_zero_of_mul hm
  have hle : (m + Finsupp.single s 1 : σ →₀ ℕ) s ≤ 1 := by
    by_contra hgt
    push Not at hgt
    exact hnz (coeff_eq_zero_of_degreeOf_lt (hdeg.trans_lt hgt))
  have hpos : 0 < m s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hms)
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
  omega

/-- Linear expansion in a variable `s` of degree `≤ 1`: `P = pderiv s P * X s + evalVarZero s P`. -/
theorem eq_pderiv_mul_X_add_of_deg_le_one {σ : Type*} [DecidableEq σ] {P : MvPolynomial σ K}
    {s : σ} (hdeg : P.degreeOf s ≤ 1) : P = pderiv s P * X s + evalVarZero s P := by
  classical
  ext m
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_mul_X', coeff_evalVarZero]
  by_cases hms : m s = 0
  · have hns : s ∉ m.support := by simp [Finsupp.mem_support_iff, hms]
    simp [hns, hms]
  · have hmem : s ∈ m.support := Finsupp.mem_support_iff.mpr hms
    rw [ite_eq_left hmem, ite_eq_right hms, add_zero, coeff_pderiv]
    have hadd : m - Finsupp.single s 1 + Finsupp.single s 1 = m := by
      ext j
      by_cases hj : j = s
      · subst hj; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj]
    rw [hadd]
    by_cases h1 : m s = 1
    · have hsub : (m - Finsupp.single s 1 : σ →₀ ℕ) s = 0 := by simp [h1]
      rw [hsub]; simp
    · have hgt : P.degreeOf s < m s := hdeg.trans_lt (by omega)
      rw [coeff_eq_zero_of_degreeOf_lt hgt, zero_mul]

/-- Renaming by an injective map commutes with `pderiv`. -/
theorem rename_pderiv_of_injective {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f)
    (s : σ) (P : MvPolynomial σ K) : rename f (pderiv s P) = pderiv (f s) (rename f P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i ih =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, rename_X, pderiv_X, ih,
      Pi.single_apply]
    by_cases hi : i = s
    · subst hi; simp
    · have hfi : f i ≠ f s := fun h ↦ hi (hf h)
      simp [hi, hfi]

/-- Homogenization over a field factors out the product of denominators. -/
theorem homog_eq_prod_mul_field {F : Type*} [Field F] [Algebra K F]
    (Q : (Fin 8 → K) → K) (n d : Fin 8 → F) (hd : ∀ j, d j ≠ 0) :
    homog Q n d = (∏ j : Fin 8, d j) * homog Q (fun j ↦ n j / d j) 1 := by
  simp only [homog, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h1 : ∏ j ∈ S, n j = (∏ j ∈ S, d j) * ∏ j ∈ S, (n j / d j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ (mul_div_cancel₀ (n j) (hd j)).symm
  have h2 : ∏ j ∈ Sᶜ, (d j - n j) = (∏ j ∈ Sᶜ, d j) * ∏ j ∈ Sᶜ, ((1 : Fin 8 → F) j - n j / d j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Pi.one_apply, mul_sub, mul_one, mul_div_cancel₀ (n j) (hd j)]
  have h3 : (∏ j ∈ S, d j) * (∏ j ∈ Sᶜ, d j) = ∏ j : Fin 8, d j := Finset.prod_mul_prod_compl S d
  rw [h1, h2]
  calc algebraMap K F (Q (boolVec S)) *
        (((∏ j ∈ S, d j) * ∏ j ∈ S, n j / d j) *
          ((∏ j ∈ Sᶜ, d j) * ∏ j ∈ Sᶜ, ((1 : Fin 8 → F) j - n j / d j)))
      = ((∏ j ∈ S, d j) * ∏ j ∈ Sᶜ, d j) *
        (algebraMap K F (Q (boolVec S)) *
          ((∏ j ∈ S, n j / d j) * ∏ j ∈ Sᶜ, ((1 : Fin 8 → F) j - n j / d j))) := by ring
    _ = (∏ j : Fin 8, d j) * (algebraMap K F (Q (boolVec S)) *
          ((∏ j ∈ S, n j / d j) * ∏ j ∈ Sᶜ, ((1 : Fin 8 → F) j - n j / d j))) := by rw [h3]

/-- For a multi-affine polynomial `P`, `homog (evalP P) n d` equals
`(∏ j, d j) * aeval (fun j ↦ n j / d j) P` in `RatF σ K`. -/
theorem homog_eq_prod_mul_aeval [Infinite K] {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (n d : Fin 8 → MvPolynomial σ K) (hd : ∀ j, d j ≠ 0) :
    toRat (homog (evalP P) n d) =
      (∏ j : Fin 8, toRat (d j)) * aeval (fun j ↦ toRat (n j) / toRat (d j)) P := by
  have hQ := multiAffine_evalP hMA
  have hP_eq : homog (A := MvPolynomial (Fin 8) K) (evalP P)
      (X : Fin 8 → MvPolynomial (Fin 8) K) (fun _ ↦ 1) = P := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [eval_homog]
    have hx : (fun j ↦ MvPolynomial.eval x (X j : MvPolynomial (Fin 8) K)) = x := by funext j; simp
    have h1 : (fun j ↦ MvPolynomial.eval x ((fun _ : Fin 8 ↦ (1 : MvPolynomial (Fin 8) K)) j)) = 1 := by
      funext j; simp
    rw [hx, h1, homog_one hQ]; rfl
  have hhom_aeval : ∀ f : Fin 8 → RatF σ K, homog (evalP P) f 1 = aeval f P := fun f ↦ by
    conv_rhs => rw [← hP_eq]
    simp only [homog, map_sum, map_mul, map_prod, map_sub, aeval_X, map_one, Pi.one_apply,
      MvPolynomial.algebraMap_eq, aeval_C]
  have htoRat_homog : toRat (homog (evalP P) n d) =
      homog (evalP P) (fun j ↦ toRat (n j)) (fun j ↦ toRat (d j)) := by
    simp only [homog, map_sum, map_mul, map_prod, map_sub]
    rfl
  rw [htoRat_homog, homog_eq_prod_mul_field (evalP P) _ _ (fun j ↦ toRat_ne_zero_iff.mpr (hd j)),
    hhom_aeval]

/-! ## Lower-face identities and vanishing of `P` on all 8 cubes -/

theorem lowerB_eq_rename [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (ℓ : Fin 4) :
    lowerB (evalP P) ℓ = rename (faceMap ℓ) (evalVarZero 7 P) := by
  refine MvPolynomial.funext fun z ↦ ?_
  rw [eval_lowerB (multiAffine_evalP hMA), eval_rename, evalVarZero, eval_aeval_eq]
  have h1 : (fun s : Fin 8 ↦ MvPolynomial.eval (z ∘ faceMap ℓ)
      (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0 s)) =
      update ((initialOfCoords z).lowerFace ℓ) 7 0 := by
    funext s
    by_cases hs : s = 7
    · subst hs; simp
    · simp only [update_of_ne hs, eval_X, Function.comp_apply]
      fin_cases ℓ <;> fin_cases s <;>
        simp_all [faceMap, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
          Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, initialOfCoords]
  exact congrArg (fun f ↦ MvPolynomial.eval f P) h1.symm

theorem lowerA_eq_rename [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (ℓ : Fin 4) :
    lowerA (evalP P) ℓ = rename (faceMap ℓ) (pderiv 7 P) := by
  refine MvPolynomial.funext fun z ↦ ?_
  have h1 := eval_lowerA (multiAffine_evalP hMA) z ℓ
  rw [h1, slope, eval_rename]
  have hP := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
  have hev1 : evalP P (update ((initialOfCoords z).lowerFace ℓ) 7 1) =
      MvPolynomial.eval (z ∘ faceMap ℓ) (pderiv 7 P) +
      MvPolynomial.eval (z ∘ faceMap ℓ) (evalVarZero 7 P) := by
    change MvPolynomial.eval _ P = _
    conv_lhs => rw [hP]
    rw [map_add, map_mul, eval_X, update_self, mul_one]
    have hA_eq : MvPolynomial.eval (update ((initialOfCoords z).lowerFace ℓ) 7 1) (pderiv 7 P) =
        MvPolynomial.eval (z ∘ faceMap ℓ) (pderiv 7 P) := by
      refine eval_congr_vars fun v hv ↦ ?_
      have hv7 : v ≠ 7 := fun h ↦ notMem_vars_pderiv_of_deg_le_one (hMA 7) (h ▸ hv)
      fin_cases ℓ <;> fin_cases v <;> first | exact (hv7 rfl).elim | rfl
    have hB_eq : MvPolynomial.eval (update ((initialOfCoords z).lowerFace ℓ) 7 1) (evalVarZero 7 P) =
        MvPolynomial.eval (z ∘ faceMap ℓ) (evalVarZero 7 P) := by
      refine eval_congr_vars fun v hv ↦ ?_
      have hv7 : v ≠ 7 := fun h ↦ notMem_vars_evalVarZero 7 P (h ▸ hv)
      fin_cases ℓ <;> fin_cases v <;> first | exact (hv7 rfl).elim | rfl
    rw [hA_eq, hB_eq]
  have hev0 : evalP P (update ((initialOfCoords z).lowerFace ℓ) 7 0) =
      MvPolynomial.eval (z ∘ faceMap ℓ) (evalVarZero 7 P) := by
    rw [← eval_lowerB (multiAffine_evalP hMA), lowerB_eq_rename hMA ℓ, eval_rename]
  rw [hev1, hev0]; ring

theorem cubeRestrict_lower_ne_seven (P : MvPolynomial (Fin 8) K) (ℓ : Fin 4) {s : Fin 8}
    (hs : s ≠ 7) : cubeRestrict P ⟨ℓ.val, by omega⟩ s = toRat (X (faceMap ℓ s)) := by
  fin_cases ℓ <;> fin_cases s <;> simp_all [cubeRestrict, cubeVertex, solCoord, faceMap]

theorem cubeRestrict_lower_seven (P : MvPolynomial (Fin 8) K) (ℓ : Fin 4) :
    cubeRestrict P ⟨ℓ.val, by omega⟩ 7 =
      -toRat (lowerB (evalP P) ℓ) / toRat (lowerA (evalP P) ℓ) := by
  fin_cases ℓ <;> rfl

theorem aeval_cubeRestrict_lower_of_notMem (P : MvPolynomial (Fin 8) K) (ℓ : Fin 4)
    {Q : MvPolynomial (Fin 8) K} (h7 : (7 : Fin 8) ∉ Q.vars) :
    aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) Q = toRat (rename (faceMap ℓ) Q) := by
  rw [toRat_rename]
  refine aeval_congr_vars fun v hv ↦ ?_
  have hv7 : v ≠ 7 := fun h ↦ h7 (h ▸ hv)
  exact cubeRestrict_lower_ne_seven P ℓ hv7

/-- **`P` vanishes on all 8 three-cubes** of the generic 4-cube solution. -/
theorem aeval_cubeRestrict_eq_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) (c : Fin 8) :
    aeval (cubeRestrict P c) P = 0 := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  by_cases hc : c.val < 4
  · obtain ⟨ℓ, hce⟩ : ∃ ℓ : Fin 4, c = ⟨ℓ.val, by omega⟩ := ⟨⟨c.val, hc⟩, by ext; rfl⟩
    rw [hce]
    have hP := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
    calc aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) P
        = aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv 7 P * X 7 + evalVarZero 7 P) := by rw [← hP]
      _ = aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv 7 P) *
            cubeRestrict P ⟨ℓ.val, by omega⟩ 7 +
          aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (evalVarZero 7 P) := by
          rw [map_add, map_mul, aeval_X]
      _ = toRat (lowerA (evalP P) ℓ) * (-toRat (lowerB (evalP P) ℓ) / toRat (lowerA (evalP P) ℓ)) +
          toRat (lowerB (evalP P) ℓ) := by
          rw [cubeRestrict_lower_seven,
            aeval_cubeRestrict_lower_of_notMem P ℓ (notMem_vars_pderiv_of_deg_le_one (hMA 7)),
            aeval_cubeRestrict_lower_of_notMem P ℓ (notMem_vars_evalVarZero 7 P),
            ← lowerA_eq_rename hMA ℓ, ← lowerB_eq_rename hMA ℓ]
      _ = 0 := by
          have hA : toRat (lowerA (evalP P) ℓ) ≠ 0 :=
            toRat_ne_zero_iff.mpr (lowerA_ne_zero_of_reg hreg ℓ)
          field_simp; ring
  · obtain ⟨i, hce⟩ : ∃ i : Fin 4, c = ⟨4 + i.val, by omega⟩ :=
      ⟨⟨c.val - 4, by omega⟩, by ext; simp; omega⟩
    rw [hce]
    have hd : ∀ j : Fin 8, update (upperD (evalP P) 1 i) 7 (upperA (evalP P) i) j ≠ 0 := fun j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [upperD, lowerA_ne_zero_of_reg hreg, upperA_ne_zero_of_reg hreg]
    have hnd : (fun j : Fin 8 ↦
        toRat (update (upperN (evalP P) 0 i) 7 (-upperB (evalP P) i) j) /
        toRat (update (upperD (evalP P) 1 i) 7 (upperA (evalP P) i) j)) =
        cubeRestrict P ⟨4 + i.val, by omega⟩ := by
      funext j
      fin_cases i <;> fin_cases j <;>
        simp [upperN, upperD, cubeRestrict, cubeVertex, solCoord] <;>
        exact (solCoord_top_eq hMA hGA _).symm
    have hhom0 : homog (evalP P) (update (upperN (evalP P) 0 i) 7 (-upperB (evalP P) i))
        (update (upperD (evalP P) 1 i) 7 (upperA (evalP P) i)) = 0 := by
      have haff := homog_affine_slot (evalP P) (upperN (evalP P) 0 i) (upperD (evalP P) 1 i) 7
        (-upperB (evalP P) i) (upperA (evalP P) i)
      have hD1 : update (upperD (evalP P) 1 i) 7 1 = upperD (evalP P) 1 i :=
        update_eq_self_iff.mpr (by fin_cases i <;> simp [upperD])
      have hN0 : update (upperN (evalP P) 0 i) 7 0 = upperN (evalP P) 0 i :=
        update_eq_self_iff.mpr (by fin_cases i <;> simp [upperN])
      rw [hD1, hN0] at haff
      rw [haff, ← upperB, ← upperA_eq]
      ring
    have hprod := homog_eq_prod_mul_aeval hMA
      (update (upperN (evalP P) 0 i) 7 (-upperB (evalP P) i))
      (update (upperD (evalP P) 1 i) 7 (upperA (evalP P) i)) hd
    rw [hnd, hhom0, toRat_zero] at hprod
    have hpne : (∏ j : Fin 8, toRat (update (upperD (evalP P) 1 i) 7 (upperA (evalP P) i) j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ toRat_ne_zero_iff.mpr (hd j)
    exact (mul_eq_zero.mp hprod.symm).resolve_left hpne

/-! ## Derivatives of the 4 lower solved vertices -/

theorem pderivFrac_solCoord_lower {P : MvPolynomial (Fin 8) K}
    (hreg : regPoly (evalP P) ≠ 0) (u : Fin 11) (ℓ : Fin 4) :
    pderivFrac u (solCoord P ⟨11 + ℓ.val, by omega⟩) =
      -toRat (lowerW (evalP P) u ℓ) / toRat (lowerA (evalP P) ℓ) ^ 2 := by
  rw [solCoord_lower]
  have hA : toRat (lowerA (evalP P) ℓ) ≠ 0 := toRat_ne_zero_iff.mpr (lowerA_ne_zero_of_reg hreg ℓ)
  rw [pderivFrac_div u (-toRat (lowerB (evalP P) ℓ)) (toRat (lowerA (evalP P) ℓ)),
    pderivFrac_neg, pderivFrac_toRat, pderivFrac_toRat]
  unfold lowerW
  simp only [toRat_sub, toRat_mul]
  field_simp; ring

theorem pderivFrac_solCoord_lower_eq_zero {P : MvPolynomial (Fin 8) K}
    (hreg : regPoly (evalP P) ≠ 0) (u : Fin 11) (ℓ : Fin 4)
    (hu : ∀ s : Fin 8, s ≠ 7 → faceMap ℓ s ≠ u) :
    pderivFrac u (solCoord P ⟨11 + ℓ.val, by omega⟩) = 0 := by
  rw [pderivFrac_solCoord_lower hreg u ℓ]
  have hW0 : lowerW (evalP P) u ℓ = 0 := by
    rw [lowerW_eq]
    have hsum : ∀ s : Fin 8, pderiv u (lowerVec (K := K) 0 ℓ s) = 0 := fun s ↦ by
      by_cases hs : s = 7
      · subst hs; fin_cases ℓ <;> simp [lowerVec]
      · have hne := hu s hs
        fin_cases ℓ <;> fin_cases s <;> simp_all [faceMap, lowerVec, pderiv_X]
    simp [hsum]
  rw [hW0, toRat_zero, neg_zero, zero_div]

theorem pderivFrac_solCoord_lower_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hreg : regPoly (evalP P) ≠ 0) (ℓ : Fin 4) {s : Fin 8} (hs : s ≠ 7) :
    pderivFrac (faceMap ℓ s) (solCoord P ⟨11 + ℓ.val, by omega⟩) ≠ 0 := by
  rw [pderivFrac_solCoord_lower hreg (faceMap ℓ s) ℓ]
  have h7 : P.degreeOf 7 = 1 := degreeOf_eq_one_of_mem_vars hMA (by rw [hvars]; exact mem_univ 7)
  have hsP : s ∈ P.vars := by rw [hvars]; exact mem_univ s
  have hW : lowerW (evalP P) (faceMap ℓ s) ℓ ≠ 0 := lowerW_ne_zero hirr hMA h7 ℓ hs hsP
  exact div_ne_zero (neg_ne_zero.mpr (toRat_ne_zero_iff.mpr hW))
    (pow_ne_zero 2 (toRat_ne_zero_iff.mpr (lowerA_ne_zero_of_reg hreg ℓ)))

/-! ## Every irreducible full-support GA rule is `PoleRich` and Möbius-preserved -/

theorem upperW_eight_zero_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hreg : regPoly (evalP P) ≠ 0) : upperW (evalP P) 8 0 ≠ 0 := by
  have h7 : P.degreeOf 7 = 1 := degreeOf_eq_one_of_mem_vars hMA (by rw [hvars]; exact mem_univ 7)
  have h6 : (6 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 6
  have h4 : (4 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 4
  have hu : ∀ s : Fin 4, upperRaw 0 s ≠ 8 := fun s ↦ by fin_cases s <;> decide
  rw [upperW_eq (evalP P) 8 0 hu, Fin.sum_univ_three]
  have hW1 : lowerW (evalP P) 8 (upperLow 0 1) = 0 := by
    rw [lowerW_eq]
    have h0 : ∀ s : Fin 8, pderiv (8 : Fin 11) (lowerVec (K := K) 0 (upperLow 0 1) s) = 0 := fun s ↦ by
      fin_cases s <;> simp [upperLow, lowerVec, pderiv_X]
    simp [h0]
  have hW2 : lowerW (evalP P) 8 (upperLow 0 2) = 0 := by
    rw [lowerW_eq]
    have h0 : ∀ s : Fin 8, pderiv (8 : Fin 11) (lowerVec (K := K) 0 (upperLow 0 2) s) = 0 := fun s ↦ by
      fin_cases s <;> simp [upperLow, lowerVec, pderiv_X]
    simp [h0]
  rw [hW1, hW2, zero_mul, zero_mul, add_zero, add_zero]
  have hW0 : lowerW (evalP P) 8 0 ≠ 0 := by
    have := lowerW_ne_zero hirr hMA h7 0 (s := 6) (by decide) h6
    simpa [faceMap] using this
  have hD0 : upperDisc (evalP P) 0 0 ≠ 0 := upperDisc_one_ne_zero hirr hMA h7 h6 hreg 0 h4
  exact mul_ne_zero hW0 hD0

/-- **Every irreducible, full-support, multi-affine GA rule is `PoleRich`**. -/
theorem poleRich_of_irrFull [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) : PoleRich (evalP P) := by
  classical
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have h7 : P.degreeOf 7 = 1 := degreeOf_eq_one_of_mem_vars hMA (by rw [hvars]; exact mem_univ 7)
  have h0P : (0 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 0
  have hlow_ne : ∀ (ℓ : Fin 4) (s : K), lowerB (evalP P) ℓ + C s * lowerA (evalP P) ℓ ≠ 0 := by
    intro ℓ s h0
    have hW := lowerW_ne_zero hirr hMA h7 ℓ (s := 0) (by decide) h0P
    have hd := congrArg (pderiv (faceMap ℓ 0)) h0
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero, map_zero] at hd
    have : lowerW (evalP P) (faceMap ℓ 0) ℓ = 0 := by
      unfold lowerW
      linear_combination lowerA (evalP P) ℓ * hd - pderiv (faceMap ℓ 0) (lowerA (evalP P) ℓ) * h0
    exact hW this
  have hup0_ne : ∀ s : K, upperB (evalP P) 0 + C s * upperA (evalP P) 0 ≠ 0 := by
    intro s h0
    have hW := upperW_eight_zero_ne_zero hirr hMA hvars hreg
    have hd := congrArg (pderiv (8 : Fin 11)) h0
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero, map_zero] at hd
    have : upperW (evalP P) 8 0 = 0 := by
      unfold upperW
      linear_combination upperA (evalP P) 0 * hd - pderiv (8 : Fin 11) (upperA (evalP P) 0) * h0
    exact hW this
  have hup_ne : ∀ (i : Fin 4) (s : K), upperB (evalP P) i + C s * upperA (evalP P) i ≠ 0 := by
    intro i s h0
    have hc := crossPoly_eq_zero_of_genericAgree hMA hGA 0 i
    unfold crossPoly at hc
    have hprod : (upperB (evalP P) 0 + C s * upperA (evalP P) 0) * upperA (evalP P) i = 0 := by
      linear_combination hc + upperA (evalP P) 0 * h0
    exact (mul_eq_zero.mp hprod).elim (hup0_ne s) (upperA_ne_zero_of_reg hreg i)
  intro S
  let G : MvPolynomial (Fin 11) K :=
    regPoly (evalP P) *
    (∏ s ∈ S, (∏ u : Fin 11, (X u - C s)) *
      (∏ ℓ : Fin 4, (lowerB (evalP P) ℓ + C s * lowerA (evalP P) ℓ)) *
      (∏ i : Fin 4, (upperB (evalP P) i + C s * upperA (evalP P) i)))
  have hG0 : G ≠ 0 := by
    refine mul_ne_zero hreg (Finset.prod_ne_zero_iff.mpr fun s _ ↦ ?_)
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · refine Finset.prod_ne_zero_iff.mpr fun u _ h0 ↦ ?_
      have h1 := congrArg (MvPolynomial.eval (fun _ ↦ s + 1)) h0
      simp at h1
    · exact Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ hlow_ne ℓ s
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hup_ne i s
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hG0
  have hQ := multiAffine_evalP hMA
  have hreg_z : MvPolynomial.eval z (regPoly (evalP P)) ≠ 0 := by
    simp only [G, map_mul] at hz; exact left_ne_zero_of_mul hz
  have hESR : (initialOfCoords z).EightSlopeRegular (evalP P) :=
    (eval_regPoly_ne_zero_iff hQ z).mp hreg_z
  have hl_slope : ∀ ℓ : Fin 4, slope (evalP P) ((initialOfCoords z).lowerFace ℓ) ≠ 0 :=
    ((eightSlopeRegular_iff (initialOfCoords z)).mp hESR).1
  have hlow_slope : ∀ ℓ : Fin 4, MvPolynomial.eval z (lowerA (evalP P) ℓ) ≠ 0 := fun ℓ ↦ by
    rw [eval_lowerA hQ z ℓ]; exact hl_slope ℓ
  have hup_slope : ∀ i : Fin 4, MvPolynomial.eval z (upperA (evalP P) i) ≠ 0 := fun i ↦ by
    rw [eval_upperA hQ z i (fun k ↦ hl_slope (upperLow i k))]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hl_slope (upperLow i k))
      (((eightSlopeRegular_iff (initialOfCoords z)).mp hESR).2 i)
  refine ⟨initialOfCoords z, hESR, fun x hx hxS ↦ ?_⟩
  simp only [G, map_mul, map_prod] at hz
  have hS_z := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) x hxS
  have hinit_z := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hS_z))
  have hlow_z := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hS_z))
  have hup_z := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hS_z)
  have hlow_val : ∀ ℓ : Fin 4,
      solve (evalP P) ((initialOfCoords z).lowerFace ℓ) ≠ x := fun ℓ heq ↦ by
    have hne := hlow_z ℓ (mem_univ ℓ)
    simp only [map_add, map_mul, eval_C] at hne
    rw [solve, ← eval_lowerB hQ z ℓ, ← eval_lowerA hQ z ℓ] at heq
    have h1 : -(MvPolynomial.eval z (lowerB (evalP P) ℓ)) =
        x * MvPolynomial.eval z (lowerA (evalP P) ℓ) :=
      (div_eq_iff (hlow_slope ℓ)).mp heq
    exact hne (by linear_combination -h1)
  have hup_val : ∀ i : Fin 4,
      solve (evalP P) ((initialOfCoords z).upperFace (evalP P) i) ≠ x := fun i heq ↦ by
    have hne := hup_z i (mem_univ i)
    simp only [map_add, map_mul, eval_C] at hne
    have hB := eval_upperB hQ z i (fun k ↦ hl_slope (upperLow i k))
    have hA := eval_upperA hQ z i (fun k ↦ hl_slope (upperLow i k))
    have hprod_ne : (∏ k : Fin 3, slope (evalP P) ((initialOfCoords z).lowerFace (upperLow i k))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ hl_slope (upperLow i k)
    have hrat : -MvPolynomial.eval z (upperB (evalP P) i) /
        MvPolynomial.eval z (upperA (evalP P) i) = x := by
      rw [hB, hA, ← mul_neg, mul_div_mul_left _ _ hprod_ne]
      exact heq
    have h1 : -MvPolynomial.eval z (upperB (evalP P) i) =
        x * MvPolynomial.eval z (upperA (evalP P) i) :=
      (div_eq_iff (hup_slope i)).mp hrat
    exact hne (by linear_combination -h1)
  simp only [Initial.poleValues, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hinit_z 0 (mem_univ 0) (by simp [initialOfCoords])
  · exact hinit_z 1 (mem_univ 1) (by simp [initialOfCoords])
  · exact hinit_z 2 (mem_univ 2) (by simp [initialOfCoords])
  · exact hinit_z 3 (mem_univ 3) (by simp [initialOfCoords])
  · exact hinit_z 4 (mem_univ 4) (by simp [initialOfCoords])
  · exact hinit_z 5 (mem_univ 5) (by simp [initialOfCoords])
  · exact hinit_z 6 (mem_univ 6) (by simp [initialOfCoords])
  · exact hinit_z 7 (mem_univ 7) (by simp [initialOfCoords])
  · exact hinit_z 8 (mem_univ 8) (by simp [initialOfCoords])
  · exact hinit_z 9 (mem_univ 9) (by simp [initialOfCoords])
  · exact hinit_z 10 (mem_univ 10) (by simp [initialOfCoords])
  · exact hlow_val 0 rfl
  · exact hlow_val 1 rfl
  · exact hlow_val 2 rfl
  · exact hlow_val 3 rfl
  · exact hup_val 0 rfl
  · exact hup_val 1 rfl
  · exact hup_val 2 rfl
  · exact hup_val 3 rfl

theorem u0DeclEquiv_cubePull_const_of_irrFull [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {g : K × K × K × K} (hg : gdet g ≠ 0) :
    U0DeclEquiv (evalP P) (evalP (cubePull P (fun _ ↦ g))) :=
  (declared_cubePull_of_poleRich hMA (poleRich_of_irrFull hirr hMA hvars hGA) hg).1

theorem genericAgree_cubePull_const_of_irrFull [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {g : K × K × K × K} (hg : gdet g ≠ 0) :
    GenericAgree (evalP (cubePull P (fun _ ↦ g))) :=
  (genericAgree_iff_of_u0DeclEquiv (u0DeclEquiv_cubePull_const_of_irrFull hirr hMA hvars hGA hg)).mp hGA

theorem irrClass_iff_cubePull_const_of_irrFull [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {g : K × K × K × K} (hg : gdet g ≠ 0) :
    IrrClass (cubePull P (fun _ ↦ g)) ↔ IrrClass P := by
  have heq := u0DeclEquiv_cubePull_const_of_irrFull hirr hMA hvars hGA hg
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, Relation.EqvGen.trans _ _ _ heq h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ heq) h⟩

/-- Invertible slotwise pullbacks preserve full support on irreducible full-support multi-affine rules. -/
theorem vars_cubePull_of_det_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    {μ : Fin 8 → K × K × K × K} (hμ : ∀ k, gdet (μ k) ≠ 0) :
    (cubePull P μ).vars = Finset.univ := by
  classical
  ext v
  simp only [mem_univ, iff_true]
  by_contra hv
  set Q := cubePull P μ
  have hQMA : PolyMA Q := polyMA_cubePull P μ
  have hQsub : Q.vars ⊆ Finset.univ.erase v := fun w hw ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hv (h ▸ hw), mem_univ w⟩
  have hinv : cubePull Q (fun k ↦ gadj (μ k)) = C (∏ k, gdet (μ k)) * P := by
    rw [cubePull_cubePull hMA]
    simp only [gmul_gadj]
    exact cubePull_scalar_all hMA _
  have hmul := cubePull_mul_of_disjoint hQMA (fun _ ↦ by simp : PolyMA (1 : MvPolynomial (Fin 8) K))
    hQsub (by simp : (1 : MvPolynomial (Fin 8) K).vars ⊆ ∅) (by simp) (fun k ↦ gadj (μ k))
  rw [mul_one, Finset.union_empty] at hmul
  have hcompl : (Finset.univ.erase v)ᶜ = {v} := by ext w; simp
  have hfp1 : facePull ∅ (fun k ↦ gadj (μ k)) (1 : MvPolynomial (Fin 8) K) = 1 := by
    simp [facePull, Multiaffine.squarefreeExponent, coeff_one]
    ext; simp
  rw [hcompl, Finset.prod_singleton, hfp1, mul_one] at hmul
  have hdet_ne : (∏ k, gdet (μ k)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hμ k
  have hfac : C (∏ k, gdet (μ k)) * P =
      facePull (Finset.univ.erase v) (fun k ↦ gadj (μ k)) Q *
        (C (gadj (μ v)).2.2.1 * X v + C (gadj (μ v)).2.2.2) := by
    rw [← hinv, hmul]
  have hFP_vars : (facePull (Finset.univ.erase v) (fun k ↦ gadj (μ k)) Q).vars ⊆ Finset.univ.erase v :=
    vars_facePull_subset _ _ _
  have hL_vars : (C (gadj (μ v)).2.2.1 * X v + C (gadj (μ v)).2.2.2 : MvPolynomial (Fin 8) K).vars ⊆ {v} :=
    (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (by simp [vars_X])) (by simp))
  have hirr_cP : Irreducible (C (∏ k, gdet (μ k)) * P) :=
    (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr hdet_ne).map C)).mpr hirr
  rcases hirr_cP.isUnit_or_isUnit hfac with hu1 | hu2
  · have hF_c : (facePull (Finset.univ.erase v) (fun k ↦ gadj (μ k)) Q).vars = ∅ :=
      vars_eq_empty_of_isUnit hu1
    have hPsub : P.vars ⊆ {v} := by
      rw [← vars_C_mul_eq hdet_ne P, hfac]
      exact (vars_mul _ _).trans (by rw [hF_c, Finset.empty_union]; exact hL_vars)
    have hother : ∃ w : Fin 8, w ≠ v := by
      by_cases hv0 : v = 0
      · exact ⟨1, by rw [hv0]; decide⟩
      · exact ⟨0, Ne.symm hv0⟩
    obtain ⟨w, hw⟩ := hother
    have hmem : w ∈ P.vars := by rw [hvars]; exact mem_univ w
    exact hw (Finset.mem_singleton.mp (hPsub hmem))
  · have hL_c : (C (gadj (μ v)).2.2.1 * X v + C (gadj (μ v)).2.2.2 : MvPolynomial (Fin 8) K).vars = ∅ :=
      vars_eq_empty_of_isUnit hu2
    have hPsub : P.vars ⊆ Finset.univ.erase v := by
      rw [← vars_C_mul_eq hdet_ne P, hfac]
      exact (vars_mul _ _).trans (by rw [hL_c, Finset.union_empty]; exact hFP_vars)
    have hvP : v ∈ P.vars := by rw [hvars]; exact mem_univ v
    exact (Finset.mem_erase.mp (hPsub hvP)).1 rfl

/-- Invertible slotwise pullbacks preserve irreducibility on irreducible full-support multi-affine rules. -/
theorem irreducible_cubePull_of_det_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    {μ : Fin 8 → K × K × K × K} (hμ : ∀ k, gdet (μ k) ≠ 0) :
    Irreducible (cubePull P μ) := by
  classical
  set Q := cubePull P μ
  have hQMA : PolyMA Q := polyMA_cubePull P μ
  have hQvars : Q.vars = Finset.univ := vars_cubePull_of_det_ne_zero hirr hMA hvars hμ
  have hQ0 : Q ≠ 0 := fun h0 ↦ by
    have : (0 : Fin 8) ∈ Q.vars := by rw [hQvars]; exact mem_univ 0
    rw [h0, MvPolynomial.vars_0] at this; exact Finset.notMem_empty _ this
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 : Q.vars = ∅ := vars_eq_empty_of_isUnit hu
    have : (0 : Fin 8) ∈ Q.vars := by rw [hQvars]; exact mem_univ 0
    rw [h0] at this; exact Finset.notMem_empty _ this
  · intro F G hFG
    have hF0 : F ≠ 0 := fun h0 ↦ hQ0 (by rw [hFG, h0, zero_mul])
    have hG0 : G ≠ 0 := fun h0 ↦ hQ0 (by rw [hFG, h0, mul_zero])
    have hdeg : ∀ v : Fin 8, F.degreeOf v + G.degreeOf v ≤ 1 := fun v ↦ by
      have := hQMA v
      rw [hFG, degreeOf_mul_eq_add hF0 hG0] at this
      exact this
    have hFMA : PolyMA F := fun v ↦ by have := hdeg v; omega
    have hGMA : PolyMA G := fun v ↦ by have := hdeg v; omega
    have hdisj : Disjoint F.vars G.vars := Finset.disjoint_left.mpr fun v hvF hvG ↦ by
      have h1 := mem_vars_iff_degreeOf_ne_zero.mp hvF
      have h2 := mem_vars_iff_degreeOf_ne_zero.mp hvG
      have := hdeg v; omega
    have hunion : F.vars ∪ G.vars = Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun v ↦ ?_
      have hv : v ∈ Q.vars := by rw [hQvars]; exact mem_univ v
      rw [hFG] at hv
      exact vars_mul F G hv
    have hinv : cubePull Q (fun k ↦ gadj (μ k)) = C (∏ k, gdet (μ k)) * P := by
      rw [cubePull_cubePull hMA]
      simp only [gmul_gadj]
      exact cubePull_scalar_all hMA _
    have hmul := cubePull_mul_of_disjoint hFMA hGMA subset_rfl subset_rfl hdisj (fun k ↦ gadj (μ k))
    rw [hunion, Finset.compl_univ, Finset.prod_empty, mul_one, ← hFG, hinv] at hmul
    have hdet_ne : (∏ k, gdet (μ k)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hμ k
    have hirr_cP : Irreducible (C (∏ k, gdet (μ k)) * P) :=
      (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr hdet_ne).map C)).mpr hirr
    rcases hirr_cP.isUnit_or_isUnit hmul with hu1 | hu2
    · left
      have hF_c : (facePull F.vars (fun k ↦ gadj (μ k)) F).vars = ∅ := vars_eq_empty_of_isUnit hu1
      have hPsub : P.vars ⊆ G.vars := by
        rw [← vars_C_mul_eq hdet_ne P, hmul]
        exact (vars_mul _ _).trans (by rw [hF_c, Finset.empty_union]; exact vars_facePull_subset _ _ _)
      have hG_univ : G.vars = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun v ↦ hPsub (by rw [hvars]; exact mem_univ v)
      have hF_empty : F.vars = ∅ := by
        ext v; simp only [Finset.notMem_empty, iff_false]
        intro hvF
        exact Finset.disjoint_left.mp hdisj hvF (by rw [hG_univ]; exact mem_univ v)
      have hF_C : F = C (F.coeff 0) := eq_C_of_vars_empty hF_empty
      rw [hF_C]
      exact (isUnit_iff_ne_zero.mpr fun h0 ↦ hF0 (by rw [hF_C, h0, map_zero])).map C
    · right
      have hG_c : (facePull G.vars (fun k ↦ gadj (μ k)) G).vars = ∅ := vars_eq_empty_of_isUnit hu2
      have hPsub : P.vars ⊆ F.vars := by
        rw [← vars_C_mul_eq hdet_ne P, hmul]
        exact (vars_mul _ _).trans (by rw [hG_c, Finset.union_empty]; exact vars_facePull_subset _ _ _)
      have hF_univ : F.vars = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun v ↦ hPsub (by rw [hvars]; exact mem_univ v)
      have hG_empty : G.vars = ∅ := by
        ext v; simp only [Finset.notMem_empty, iff_false]
        intro hvG
        exact Finset.disjoint_left.mp hdisj (by rw [hF_univ]; exact mem_univ v) hvG
      have hG_C : G = C (G.coeff 0) := eq_C_of_vars_empty hG_empty
      rw [hG_C]
      exact (isUnit_iff_ne_zero.mpr fun h0 ↦ hG0 (by rw [hG_C, h0, map_zero])).map C

/-! ## Lower-cube gradient formulas -/

theorem gradP_lower_seven [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (ℓ : Fin 4) :
    gradP P ⟨ℓ.val, by omega⟩ 7 = toRat (lowerA (evalP P) ℓ) := by
  rw [gradP, aeval_cubeRestrict_lower_of_notMem P ℓ (notMem_vars_pderiv_of_deg_le_one (hMA 7)),
    ← lowerA_eq_rename hMA ℓ]

theorem gradP_lower_ne_seven [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hreg : regPoly (evalP P) ≠ 0) (ℓ : Fin 4) {s : Fin 8} (hs : s ≠ 7) :
    gradP P ⟨ℓ.val, by omega⟩ s =
      toRat (lowerW (evalP P) (faceMap ℓ s) ℓ) / toRat (lowerA (evalP P) ℓ) := by
  rw [gradP]
  have hP := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
  have hds : pderiv s P = pderiv s (pderiv 7 P) * X 7 + pderiv s (evalVarZero 7 P) := by
    conv_lhs => rw [hP]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply, Ne.symm hs,
      ↓reduceIte, mul_zero, zero_add]
    ring
  have hnot1 : (7 : Fin 8) ∉ (pderiv s (pderiv 7 P)).vars := fun h ↦
    notMem_vars_pderiv_of_deg_le_one (hMA 7) (vars_pderiv_subset s _ h)
  have hnot2 : (7 : Fin 8) ∉ (pderiv s (evalVarZero 7 P)).vars := fun h ↦
    notMem_vars_evalVarZero 7 P (vars_pderiv_subset s _ h)
  have hA_ren : rename (faceMap ℓ) (pderiv s (pderiv 7 P)) =
      pderiv (faceMap ℓ s) (lowerA (evalP P) ℓ) := by
    rw [rename_pderiv_of_injective (faceMap_injective ℓ), ← lowerA_eq_rename hMA ℓ]
  have hB_ren : rename (faceMap ℓ) (pderiv s (evalVarZero 7 P)) =
      pderiv (faceMap ℓ s) (lowerB (evalP P) ℓ) := by
    rw [rename_pderiv_of_injective (faceMap_injective ℓ), ← lowerB_eq_rename hMA ℓ]
  rw [hds, map_add, map_mul, aeval_X, cubeRestrict_lower_seven,
    aeval_cubeRestrict_lower_of_notMem P ℓ hnot1,
    aeval_cubeRestrict_lower_of_notMem P ℓ hnot2, hA_ren, hB_ren]
  have hA : toRat (lowerA (evalP P) ℓ) ≠ 0 := toRat_ne_zero_iff.mpr (lowerA_ne_zero_of_reg hreg ℓ)
  unfold lowerW
  simp only [toRat_sub, toRat_mul]
  field_simp; ring

theorem gradP_lower_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hreg : regPoly (evalP P) ≠ 0) (ℓ : Fin 4) (s : Fin 8) :
    gradP P ⟨ℓ.val, by omega⟩ s ≠ 0 := by
  by_cases hs : s = 7
  · subst hs; rw [gradP_lower_seven hMA ℓ]; exact toRat_ne_zero_iff.mpr (lowerA_ne_zero_of_reg hreg ℓ)
  · rw [gradP_lower_ne_seven hMA hreg ℓ hs]
    have h7 : P.degreeOf 7 = 1 := degreeOf_eq_one_of_mem_vars hMA (by rw [hvars]; exact mem_univ 7)
    have hsP : s ∈ P.vars := by rw [hvars]; exact mem_univ s
    exact div_ne_zero (toRat_ne_zero_iff.mpr (lowerW_ne_zero hirr hMA h7 ℓ hs hsP))
      (toRat_ne_zero_iff.mpr (lowerA_ne_zero_of_reg hreg ℓ))

/-! ## Zariski density of every upper cube's 7 lower slots and nonvanishing of all 64 `gradP` -/

/-- **Zariski density of upper cube `i`**: if `Q : MvPolynomial (Fin 8) K` is nonzero and does
not depend on `X 7`, then `aeval (cubeRestrict P (4 + i)) Q ≠ 0`. -/
theorem aeval_upper_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hreg : regPoly (evalP P) ≠ 0) (i : Fin 4)
    {Q : MvPolynomial (Fin 8) K} (hQ0 : Q ≠ 0) (h7Q : (7 : Fin 8) ∉ Q.vars) :
    aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) Q ≠ 0 := by
  classical
  have h7P : P.degreeOf 7 = 1 := degreeOf_eq_one_of_mem_vars hMA (by rw [hvars]; exact mem_univ 7)
  let pk : Fin 3 → Fin 11 := upperPivotCoord i
  let lk : Fin 3 → Fin 4 := upperLow i
  let ak : Fin 3 → MvPolynomial (Fin 11) K := fun k ↦ pderiv (pk k) (lowerA (evalP P) (lk k))
  let bk : Fin 3 → MvPolynomial (Fin 11) K := fun k ↦ evalVarZero (pk k) (lowerA (evalP P) (lk k))
  let ck : Fin 3 → MvPolynomial (Fin 11) K := fun k ↦ pderiv (pk k) (lowerB (evalP P) (lk k))
  let dk : Fin 3 → MvPolynomial (Fin 11) K := fun k ↦ evalVarZero (pk k) (lowerB (evalP P) (lk k))
  have hdegA : ∀ k : Fin 3, (lowerA (evalP P) (lk k)).degreeOf (pk k) ≤ 1 := fun k ↦ by
    dsimp only [pk, lk]
    rw [lowerA_eq_rename hMA (upperLow i k), ← faceMap_upperPivotSlot i k,
      degreeOf_rename_of_injective (faceMap_injective (upperLow i k))]
    exact (degreeOf_pderiv_le_self 7 _ P).trans (hMA _)
  have hdegB : ∀ k : Fin 3, (lowerB (evalP P) (lk k)).degreeOf (pk k) ≤ 1 := fun k ↦ by
    dsimp only [pk, lk]
    rw [lowerB_eq_rename hMA (upperLow i k), ← faceMap_upperPivotSlot i k,
      degreeOf_rename_of_injective (faceMap_injective (upperLow i k))]
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    rw [mem_support_iff, coeff_evalVarZero] at hm
    split_ifs at hm with hm7
    · exact (degreeOf_eq_sup _ P ▸
        Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n (upperPivotSlot i k)) (mem_support_iff.mpr hm)).trans (hMA _)
    · exact absurd rfl hm
  have hA_lin : ∀ k : Fin 3, lowerA (evalP P) (lk k) = ak k * X (pk k) + bk k := fun k ↦
    eq_pderiv_mul_X_add_of_deg_le_one (hdegA k)
  have hB_lin : ∀ k : Fin 3, lowerB (evalP P) (lk k) = ck k * X (pk k) + dk k := fun k ↦
    eq_pderiv_mul_X_add_of_deg_le_one (hdegB k)
  have hW_eq : ∀ k : Fin 3, lowerW (evalP P) (pk k) (lk k) = bk k * ck k - ak k * dk k := fun k ↦ by
    unfold lowerW
    have hdA : pderiv (pk k) (lowerA (evalP P) (lk k)) = ak k := rfl
    have hdB : pderiv (pk k) (lowerB (evalP P) (lk k)) = ck k := rfl
    rw [hdA, hdB, hA_lin k, hB_lin k]; ring
  have hW_ne : ∀ k : Fin 3, lowerW (evalP P) (pk k) (lk k) ≠ 0 := fun k ↦ by
    dsimp only [pk, lk]
    rw [← faceMap_upperPivotSlot i k]
    exact lowerW_ne_zero hirr hMA h7P (upperLow i k) (upperPivotSlot_ne_seven i k)
      (by rw [hvars]; exact mem_univ _)
  have hnot_vars_AB : ∀ k k' : Fin 3, k ≠ k' →
      pk k' ∉ (lowerA (evalP P) (lk k)).vars ∧ pk k' ∉ (lowerB (evalP P) (lk k)).vars := by
    intro k k' hkk
    constructor
    · rw [lowerA_eq_rename hMA (lk k)]
      intro hmem
      obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
      have hs7 : s ≠ 7 := fun h ↦ notMem_vars_pderiv_of_deg_le_one (hMA 7) (h ▸ hs)
      exact upperPivotCoord_not_mem_other i k' k (Ne.symm hkk) s hs7 heq
    · rw [lowerB_eq_rename hMA (lk k)]
      intro hmem
      obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
      have hs7 : s ≠ 7 := fun h ↦ notMem_vars_evalVarZero 7 P (h ▸ hs)
      exact upperPivotCoord_not_mem_other i k' k (Ne.symm hkk) s hs7 heq
  have hnot_abcd : ∀ k k' : Fin 3,
      pk k' ∉ (ak k).vars ∧ pk k' ∉ (bk k).vars ∧ pk k' ∉ (ck k).vars ∧ pk k' ∉ (dk k).vars := by
    intro k k'
    by_cases hkk : k = k'
    · subst hkk
      exact ⟨notMem_vars_pderiv_of_deg_le_one (hdegA k), notMem_vars_evalVarZero _ _,
        notMem_vars_pderiv_of_deg_le_one (hdegB k), notMem_vars_evalVarZero _ _⟩
    · obtain ⟨hA, hB⟩ := hnot_vars_AB k k' hkk
      exact ⟨fun h ↦ hA (vars_pderiv_subset _ _ h), fun h ↦ hA (vars_evalVarZero_subset _ _ h),
        fun h ↦ hB (vars_pderiv_subset _ _ h), fun h ↦ hB (vars_evalVarZero_subset _ _ h)⟩
  obtain ⟨m0, hm0⟩ := Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hQ0)
  let m0_hi : Fin 3 →₀ ℕ :=
    Finsupp.single 0 (m0 4) + Finsupp.single 1 (m0 5) + Finsupp.single 2 (m0 6)
  let coeffRaw : MvPolynomial (Fin 11) K :=
    ∑ m ∈ Q.support.filter (fun m ↦ m 4 = m0 4 ∧ m 5 = m0 5 ∧ m 6 = m0 6),
      C (Q.coeff m) * ∏ s : Fin 4, X (upperRaw i s) ^ m ⟨s.val, by omega⟩
  have hcoeffRaw_ne : coeffRaw ≠ 0 := by
    intro h0
    let e0 : Fin 11 →₀ ℕ :=
      ∑ s : Fin 4, Finsupp.single (upperRaw i s) (m0 ⟨s.val, by omega⟩)
    have hce := congrArg (fun p : MvPolynomial (Fin 11) K ↦ p.coeff e0) h0
    rw [AddMonoidAlgebra.coeff_zero] at hce
    have he0_eq : ∀ m ∈ Q.support.filter (fun m ↦ m 4 = m0 4 ∧ m 5 = m0 5 ∧ m 6 = m0 6),
        (C (Q.coeff m) * ∏ s : Fin 4, X (upperRaw i s) ^ m ⟨s.val, by omega⟩).coeff e0 =
          if m = m0 then Q.coeff m else 0 := by
      intro m hm
      have hmf := (Finset.mem_filter.mp hm).2
      have hm7 : m 7 = 0 := by
        by_contra h7
        exact h7Q ((mem_vars_iff_mem_support 7).mpr ⟨m, (Finset.mem_filter.mp hm).1,
          Finsupp.mem_support_iff.mpr h7⟩)
      have hm07 : m0 7 = 0 := by
        by_contra h7
        exact h7Q ((mem_vars_iff_mem_support 7).mpr ⟨m0, hm0, Finsupp.mem_support_iff.mpr h7⟩)
      have hmon : ∀ (S : Finset (Fin 4)),
          ∏ s ∈ S, (X (upperRaw i s) : MvPolynomial (Fin 11) K) ^ m ⟨s.val, by omega⟩ =
            monomial (∑ s ∈ S, Finsupp.single (upperRaw i s) (m ⟨s.val, by omega⟩)) 1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp [monomial_zero']
        | insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, one_mul]
      have hprod : C (Q.coeff m) * ∏ s : Fin 4, X (upperRaw i s) ^ m ⟨s.val, by omega⟩ =
          monomial (∑ s : Fin 4, Finsupp.single (upperRaw i s) (m ⟨s.val, by omega⟩)) (Q.coeff m) := by
        rw [hmon Finset.univ, C_mul_monomial, mul_one]
      rw [hprod, coeff_monomial]
      split_ifs with heq hmeq hmeq
      · rfl
      · exfalso; apply hmeq
        ext j; fin_cases j
        · have := congrArg (fun f : Fin 11 →₀ ℕ ↦ f (upperRaw i 0)) heq
          simp only [e0, Fin.sum_univ_four] at this
          have hinj := upperRaw_injective i
          have h01 : upperRaw i 0 ≠ upperRaw i 1 := fun h ↦ by cases hinj h
          have h02 : upperRaw i 0 ≠ upperRaw i 2 := fun h ↦ by cases hinj h
          have h03 : upperRaw i 0 ≠ upperRaw i 3 := fun h ↦ by cases hinj h
          simpa [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01,
            Finsupp.single_eq_of_ne h02, Finsupp.single_eq_of_ne h03] using this
        · have := congrArg (fun f : Fin 11 →₀ ℕ ↦ f (upperRaw i 1)) heq
          simp only [e0, Fin.sum_univ_four] at this
          have hinj := upperRaw_injective i
          have h10 : upperRaw i 1 ≠ upperRaw i 0 := fun h ↦ by cases hinj h
          have h12 : upperRaw i 1 ≠ upperRaw i 2 := fun h ↦ by cases hinj h
          have h13 : upperRaw i 1 ≠ upperRaw i 3 := fun h ↦ by cases hinj h
          simpa [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h10,
            Finsupp.single_eq_of_ne h12, Finsupp.single_eq_of_ne h13] using this
        · have := congrArg (fun f : Fin 11 →₀ ℕ ↦ f (upperRaw i 2)) heq
          simp only [e0, Fin.sum_univ_four] at this
          have hinj := upperRaw_injective i
          have h20 : upperRaw i 2 ≠ upperRaw i 0 := fun h ↦ by cases hinj h
          have h21 : upperRaw i 2 ≠ upperRaw i 1 := fun h ↦ by cases hinj h
          have h23 : upperRaw i 2 ≠ upperRaw i 3 := fun h ↦ by cases hinj h
          simpa [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h20,
            Finsupp.single_eq_of_ne h21, Finsupp.single_eq_of_ne h23] using this
        · have := congrArg (fun f : Fin 11 →₀ ℕ ↦ f (upperRaw i 3)) heq
          simp only [e0, Fin.sum_univ_four] at this
          have hinj := upperRaw_injective i
          have h30 : upperRaw i 3 ≠ upperRaw i 0 := fun h ↦ by cases hinj h
          have h31 : upperRaw i 3 ≠ upperRaw i 1 := fun h ↦ by cases hinj h
          have h32 : upperRaw i 3 ≠ upperRaw i 2 := fun h ↦ by cases hinj h
          simpa [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h30,
            Finsupp.single_eq_of_ne h31, Finsupp.single_eq_of_ne h32] using this
        · exact hmf.1
        · exact hmf.2.1
        · exact hmf.2.2
        · change m 7 = m0 7; rw [hm7, hm07]
      · exfalso; subst hmeq; exact heq rfl
      · rfl
    rw [MvPolynomial.coeff_sum] at hce
    rw [Finset.sum_congr rfl he0_eq] at hce
    have hm0_in : m0 ∈ Q.support.filter (fun m ↦ m 4 = m0 4 ∧ m 5 = m0 5 ∧ m 6 = m0 6) :=
      Finset.mem_filter.mpr ⟨hm0, rfl, rfl, rfl⟩
    rw [Finset.sum_ite_eq' _ m0, ite_eq_left hm0_in] at hce
    exact mem_support_iff.mp hm0 hce
  have hprod0 : coeffRaw * ∏ k : Fin 3, lowerW (evalP P) (pk k) (lk k) ≠ 0 :=
    mul_ne_zero hcoeffRaw_ne (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hW_ne k)
  obtain ⟨z0, hz0⟩ := exists_eval_ne_zero_iff.mpr hprod0
  rw [map_mul, map_prod] at hz0
  have hcoeff_z0 : MvPolynomial.eval z0 coeffRaw ≠ 0 := left_ne_zero_of_mul hz0
  have hW_z0 : ∀ k : Fin 3, MvPolynomial.eval z0 (lowerW (evalP P) (pk k) (lk k)) ≠ 0 := fun k ↦
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz0) k (mem_univ k)
  let Rmap : Fin 8 → MvPolynomial (Fin 3) K := fun s ↦
    if h : s.val < 4 then C (z0 (upperRaw i ⟨s.val, h⟩))
    else if h7 : s.val < 7 then X ⟨s.val - 4, by omega⟩
    else 0
  let R : MvPolynomial (Fin 3) K := aeval Rmap Q
  have hR_ne : R ≠ 0 := by
    intro hR0
    have hcoeffR : R.coeff m0_hi = MvPolynomial.eval z0 coeffRaw := by
      have hQsum : Q = ∑ m ∈ Q.support, monomial m (Q.coeff m) := as_sum Q
      conv_lhs => rw [show R = aeval Rmap Q from rfl, hQsum, map_sum]
      rw [MvPolynomial.coeff_sum]
      simp only [coeffRaw, map_sum, map_mul, eval_C, map_prod, eval_pow, eval_X]
      rw [← Finset.sum_filter_add_sum_filter_not Q.support
        (fun m ↦ m 4 = m0 4 ∧ m 5 = m0 5 ∧ m 6 = m0 6)]
      have hterm : ∀ m ∈ Q.support,
          (aeval Rmap (monomial m (Q.coeff m))).coeff m0_hi =
            if m 4 = m0 4 ∧ m 5 = m0 5 ∧ m 6 = m0 6 then
              Q.coeff m * ∏ s : Fin 4, z0 (upperRaw i s) ^ m ⟨s.val, by omega⟩
            else 0 := by
        intro m hm
        have hm7 : m 7 = 0 := by
          by_contra h7
          exact h7Q ((mem_vars_iff_mem_support 7).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr h7⟩)
        rw [aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod_of_support_subset _
          (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _), Fin.prod_univ_eight]
        have h0 : Rmap 0 = C (z0 (upperRaw i 0)) := rfl
        have h1 : Rmap 1 = C (z0 (upperRaw i 1)) := rfl
        have h2 : Rmap 2 = C (z0 (upperRaw i 2)) := rfl
        have h3 : Rmap 3 = C (z0 (upperRaw i 3)) := rfl
        have h4 : Rmap 4 = X 0 := rfl
        have h5 : Rmap 5 = X 1 := rfl
        have h6 : Rmap 6 = X 2 := rfl
        rw [h0, h1, h2, h3, h4, h5, h6, hm7, pow_zero, mul_one]
        have hX : (X 0 : MvPolynomial (Fin 3) K) ^ m 4 * X 1 ^ m 5 * X 2 ^ m 6 =
            monomial (Finsupp.single 0 (m 4) + Finsupp.single 1 (m 5) + Finsupp.single 2 (m 6)) 1 := by
          rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul]
        have hC : (C (Q.coeff m) * (C (z0 (upperRaw i 0)) ^ m 0 * C (z0 (upperRaw i 1)) ^ m 1 *
              C (z0 (upperRaw i 2)) ^ m 2 * C (z0 (upperRaw i 3)) ^ m 3) : MvPolynomial (Fin 3) K) =
            C (Q.coeff m * ∏ s : Fin 4, z0 (upperRaw i s) ^ m ⟨s.val, by omega⟩) := by
          rw [Fin.prod_univ_four]
          simp only [map_mul, map_pow]
          rfl
        have hrew : (C (Q.coeff m) *
            (C (z0 (upperRaw i 0)) ^ m 0 * C (z0 (upperRaw i 1)) ^ m 1 *
             C (z0 (upperRaw i 2)) ^ m 2 * C (z0 (upperRaw i 3)) ^ m 3 *
             (X 0 : MvPolynomial (Fin 3) K) ^ m 4 * X 1 ^ m 5 * X 2 ^ m 6) : MvPolynomial (Fin 3) K) =
            monomial (Finsupp.single 0 (m 4) + Finsupp.single 1 (m 5) + Finsupp.single 2 (m 6))
              (Q.coeff m * ∏ s : Fin 4, z0 (upperRaw i s) ^ m ⟨s.val, by omega⟩) := by
          calc _ = (C (Q.coeff m) * (C (z0 (upperRaw i 0)) ^ m 0 * C (z0 (upperRaw i 1)) ^ m 1 *
                  C (z0 (upperRaw i 2)) ^ m 2 * C (z0 (upperRaw i 3)) ^ m 3)) *
                ((X 0 : MvPolynomial (Fin 3) K) ^ m 4 * X 1 ^ m 5 * X 2 ^ m 6) := by ring
            _ = C (Q.coeff m * ∏ s : Fin 4, z0 (upperRaw i s) ^ m ⟨s.val, by omega⟩) *
                monomial (Finsupp.single 0 (m 4) + Finsupp.single 1 (m 5) + Finsupp.single 2 (m 6)) 1 :=
                congrArg₂ (· * ·) hC hX
            _ = _ := by rw [C_mul_monomial, mul_one]
        rw [hrew, coeff_monomial]
        have hiff : Finsupp.single (0 : Fin 3) (m 4) + Finsupp.single 1 (m 5) + Finsupp.single 2 (m 6) = m0_hi ↔
            m 4 = m0 4 ∧ m 5 = m0 5 ∧ m 6 = m0 6 := by
          constructor
          · intro h
            have hc0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
            have hc1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h
            have hc2 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h
            simp [m0_hi] at hc0 hc1 hc2
            exact ⟨hc0, hc1, hc2⟩
          · rintro ⟨ha, hb, hc⟩; simp [m0_hi, ha, hb, hc]
        by_cases hc : m 4 = m0 4 ∧ m 5 = m0 5 ∧ m 6 = m0 6
        · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
        · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
      rw [Finset.sum_congr rfl fun m hm ↦ hterm m (Finset.mem_filter.mp hm).1,
        Finset.sum_congr rfl fun m hm ↦ hterm m (Finset.mem_filter.mp hm).1]
      have h1 : ∀ m ∈ Q.support.filter (fun m ↦ m 4 = m0 4 ∧ m 5 = m0 5 ∧ m 6 = m0 6),
          (if m 4 = m0 4 ∧ m 5 = m0 5 ∧ m 6 = m0 6 then
            Q.coeff m * ∏ s : Fin 4, z0 (upperRaw i s) ^ m ⟨s.val, by omega⟩ else 0) =
            Q.coeff m * ∏ s : Fin 4, z0 (upperRaw i s) ^ m ⟨s.val, by omega⟩ := fun m hm ↦
        ite_eq_left (Finset.mem_filter.mp hm).2
      have h2 : ∀ m ∈ Q.support.filter (fun m ↦ ¬(m 4 = m0 4 ∧ m 5 = m0 5 ∧ m 6 = m0 6)),
          (if m 4 = m0 4 ∧ m 5 = m0 5 ∧ m 6 = m0 6 then
            Q.coeff m * ∏ s : Fin 4, z0 (upperRaw i s) ^ m ⟨s.val, by omega⟩ else 0) = 0 := fun m hm ↦
        ite_eq_right (Finset.mem_filter.mp hm).2
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const_zero, add_zero]
    rw [hR0, AddMonoidAlgebra.coeff_zero] at hcoeffR
    exact hcoeff_z0 hcoeffR.symm
  let α : Fin 3 → K := fun k ↦ MvPolynomial.eval z0 (ak k)
  let β : Fin 3 → K := fun k ↦ MvPolynomial.eval z0 (bk k)
  let γ : Fin 3 → K := fun k ↦ MvPolynomial.eval z0 (ck k)
  let δ : Fin 3 → K := fun k ↦ MvPolynomial.eval z0 (dk k)
  have hdet_k : ∀ k : Fin 3, β k * γ k - α k * δ k ≠ 0 := fun k ↦ by
    have := hW_z0 k
    rw [hW_eq k, map_sub, map_mul, map_mul] at this
    exact this
  have hL_ne : ∀ k : Fin 3, (C (α k) * X k + C (γ k) : MvPolynomial (Fin 3) K) ≠ 0 := by
    intro k h0
    have h00 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0
    have h01 := congrArg (MvPolynomial.eval (fun _ ↦ (1 : K))) h0
    simp at h00 h01
    have hα0 : α k = 0 := by linear_combination h01 - h00
    exact hdet_k k (by rw [h00, hα0]; ring)
  have hRy_ne : R * ∏ k : Fin 3, (C (α k) * X k + C (γ k)) ≠ 0 :=
    mul_ne_zero hR_ne (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hL_ne k)
  obtain ⟨y, hy⟩ := exists_eval_ne_zero_iff.mpr hRy_ne
  rw [map_mul, map_prod] at hy
  have hRy : MvPolynomial.eval y R ≠ 0 := left_ne_zero_of_mul hy
  have hden_y : ∀ k : Fin 3, α k * y k + γ k ≠ 0 := fun k ↦ by
    have := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hy) k (mem_univ k)
    simpa using this
  let tk : Fin 3 → K := fun k ↦ -(β k * y k + δ k) / (α k * y k + γ k)
  let z : Fin 11 → K :=
    update (update (update z0 (pk 0) (tk 0)) (pk 1) (tk 1)) (pk 2) (tk 2)
  have hz_pk : ∀ k : Fin 3, z (pk k) = tk k := fun k ↦ by
    have hinj := upperPivotCoord_injective i
    have h01 : pk 0 ≠ pk 1 := fun h ↦ by cases hinj h
    have h02 : pk 0 ≠ pk 2 := fun h ↦ by cases hinj h
    have h12 : pk 1 ≠ pk 2 := fun h ↦ by cases hinj h
    fin_cases k
    · simp [z, update_of_ne h02, update_of_ne h01]
    · simp [z, update_of_ne h12]
    · simp [z]
  have hz_other : ∀ u : Fin 11, (∀ k : Fin 3, u ≠ pk k) → z u = z0 u := fun u hu ↦ by
    simp [z, update_of_ne (hu 2), update_of_ne (hu 1), update_of_ne (hu 0)]
  have hz_raw : ∀ s : Fin 4, z (upperRaw i s) = z0 (upperRaw i s) := fun s ↦
    hz_other _ fun k ↦ (upperPivotCoord_ne_upperRaw i k s).symm
  have hz_abcd : ∀ k : Fin 3,
      MvPolynomial.eval z (ak k) = α k ∧ MvPolynomial.eval z (bk k) = β k ∧
      MvPolynomial.eval z (ck k) = γ k ∧ MvPolynomial.eval z (dk k) = δ k := by
    intro k
    refine ⟨eval_congr_vars fun u hu ↦ hz_other u fun k' h ↦ (hnot_abcd k k').1 (h ▸ hu),
      eval_congr_vars fun u hu ↦ hz_other u fun k' h ↦ (hnot_abcd k k').2.1 (h ▸ hu),
      eval_congr_vars fun u hu ↦ hz_other u fun k' h ↦ (hnot_abcd k k').2.2.1 (h ▸ hu),
      eval_congr_vars fun u hu ↦ hz_other u fun k' h ↦ (hnot_abcd k k').2.2.2 (h ▸ hu)⟩
  have hAz_ne : ∀ k : Fin 3, MvPolynomial.eval z (lowerA (evalP P) (lk k)) ≠ 0 := fun k ↦ by
    rw [hA_lin k, map_add, map_mul, eval_X, hz_pk k, (hz_abcd k).1, (hz_abcd k).2.1]
    have h1 : α k * tk k + β k = (β k * γ k - α k * δ k) / (α k * y k + γ k) := by
      simp only [tk]; have := hden_y k; field_simp; ring
    rw [h1]
    exact div_ne_zero (hdet_k k) (hden_y k)
  have hBz_eq : ∀ k : Fin 3,
      -MvPolynomial.eval z (lowerB (evalP P) (lk k)) /
        MvPolynomial.eval z (lowerA (evalP P) (lk k)) = y k := fun k ↦ by
    rw [div_eq_iff (hAz_ne k), hA_lin k, hB_lin k]
    simp only [map_add, map_mul, eval_X, hz_pk k, (hz_abcd k).1, (hz_abcd k).2.1,
      (hz_abcd k).2.2.1, (hz_abcd k).2.2.2, tk]
    have hdy := hden_y k
    apply mul_right_cancel₀ hdy
    have hmul : (-(β k * y k + δ k) / (α k * y k + γ k)) * (α k * y k + γ k) = -(β k * y k + δ k) :=
      div_mul_cancel₀ _ hdy
    linear_combination (-γ k - y k * α k) * hmul
  intro hQzero
  let D : MvPolynomial (Fin 11) K := (∏ k : Fin 3, lowerA (evalP P) (lk k)) ^ Q.totalDegree
  have hD_ne : MvPolynomial.eval z D ≠ 0 := by
    simp only [D, map_pow, map_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hAz_ne k)
  have hex_N : ∀ F : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ F.vars →
      ∃ N : MvPolynomial (Fin 11) K,
        toRat ((∏ k : Fin 3, lowerA (evalP P) (lk k)) ^ F.totalDegree) *
          aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) F = toRat N ∧
        MvPolynomial.eval z N =
          MvPolynomial.eval z ((∏ k : Fin 3, lowerA (evalP P) (lk k)) ^ F.totalDegree) *
          MvPolynomial.eval (fun s : Fin 8 ↦
            if h : s.val < 4 then z0 (upperRaw i ⟨s.val, h⟩)
            else if h7 : s.val < 7 then y ⟨s.val - 4, by omega⟩
            else 0) F := by
    intro F h7F
    let prodA : MvPolynomial (Fin 11) K := ∏ k : Fin 3, lowerA (evalP P) (lk k)
    let fvec : Fin 8 → MvPolynomial (Fin 11) K := fun s ↦
      if h : s.val < 4 then X (upperRaw i ⟨s.val, h⟩) * prodA
      else if h7 : s.val < 7 then
        -lowerB (evalP P) (lk ⟨s.val - 4, by omega⟩) *
          ∏ k ∈ Finset.univ.erase ⟨s.val - 4, by omega⟩, lowerA (evalP P) (lk k)
      else 0
    let N : MvPolynomial (Fin 11) K :=
      ∑ m ∈ F.support, C (F.coeff m) * prodA ^ (F.totalDegree - m.sum fun _ e ↦ e) *
        m.prod fun s e ↦ (fvec s) ^ e
    refine ⟨N, ?_, ?_⟩
    · have hf_rat : ∀ s : Fin 8, s ≠ 7 →
          toRat (fvec s) = toRat prodA * cubeRestrict P ⟨4 + i.val, by omega⟩ s := by
        intro s hs
        by_cases h4 : s.val < 4
        · let r : Fin 4 := ⟨s.val, h4⟩
          have hs' : s = ⟨r.val, by omega⟩ := by ext; rfl
          rw [hs', cubeRestrict_upper_raw P i r]
          simp only [fvec, show (⟨r.val, by omega⟩ : Fin 8).val < 4 from h4, ↓reduceDIte, map_mul]
          ring
        · have h7 : s.val < 7 := by omega
          let k : Fin 3 := ⟨s.val - 4, by omega⟩
          have hs' : s = ⟨4 + k.val, by omega⟩ := by ext; simp [k]; omega
          rw [hs', cubeRestrict_upper_low P i k, solCoord_lower P (lk k)]
          have hA : toRat (lowerA (evalP P) (lk k)) ≠ 0 :=
            toRat_ne_zero_iff.mpr (lowerA_ne_zero_of_reg hreg (lk k))
          have hsplit : prodA = lowerA (evalP P) (lk k) *
              ∏ k' ∈ Finset.univ.erase k, lowerA (evalP P) (lk k') :=
            (Finset.mul_prod_erase Finset.univ _ (mem_univ k)).symm
          have hk_eq : (⟨(⟨4 + k.val, by omega⟩ : Fin 8).val - 4, by omega⟩ : Fin 3) = k := by
            ext; simp
          simp only [fvec, show ¬(4 + k.val < 4) by omega, show 4 + k.val < 7 by omega,
            ↓reduceDIte, hk_eq, map_mul, map_neg, hsplit]
          field_simp
      conv_lhs => arg 2; rw [as_sum F, map_sum]
      rw [Finset.mul_sum]
      simp only [N, toRat, map_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hdeg_le : m.sum (fun _ e ↦ e) ≤ F.totalDegree :=
        Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n.sum fun _ e ↦ e) hm
      have hpow_split : toRat prodA ^ F.totalDegree =
          toRat prodA ^ (F.totalDegree - m.sum fun _ e ↦ e) *
          toRat prodA ^ (m.sum fun _ e ↦ e) := by
        rw [← pow_add, Nat.sub_add_cancel hdeg_le]
      have hprod_eq : toRat (m.prod fun s e ↦ fvec s ^ e) =
          toRat prodA ^ (m.sum fun _ e ↦ e) *
            m.prod fun s e ↦ cubeRestrict P ⟨4 + i.val, by omega⟩ s ^ e := by
        rw [Finsupp.prod, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
          ← Finset.prod_mul_distrib]
        simp only [toRat, map_prod]
        refine Finset.prod_congr rfl fun s hs ↦ ?_
        have hs7 : s ≠ 7 := fun h ↦ h7F ((mem_vars_iff_mem_support 7).mpr ⟨m, hm, h ▸ hs⟩)
        rw [map_pow]
        change toRat (fvec s) ^ m s = toRat prodA ^ m s * cubeRestrict P ⟨4 + i.val, by omega⟩ s ^ m s
        rw [hf_rat s hs7, mul_pow]
      rw [aeval_monomial]
      simp only [toRat, map_mul, map_pow] at hpow_split hprod_eq ⊢
      rw [hpow_split, hprod_eq]
      have hC_eq : algebraMap K (RatF (Fin 11) K) (F.coeff m) =
          algebraMap (MvPolynomial (Fin 11) K) (RatF (Fin 11) K) (C (F.coeff m)) := rfl
      rw [hC_eq]; ring
    · have hf_ev : ∀ s : Fin 8, s ≠ 7 →
          MvPolynomial.eval z (fvec s) = MvPolynomial.eval z prodA *
            (if h : s.val < 4 then z0 (upperRaw i ⟨s.val, h⟩)
             else if h7 : s.val < 7 then y ⟨s.val - 4, by omega⟩
             else 0) := by
        intro s hs
        by_cases h4 : s.val < 4
        · simp only [fvec, h4, ↓reduceDIte, map_mul, eval_X, hz_raw]; ring
        · have h7 : s.val < 7 := by omega
          let k : Fin 3 := ⟨s.val - 4, by omega⟩
          have hsplit : prodA = lowerA (evalP P) (lk k) *
              ∏ k' ∈ Finset.univ.erase k, lowerA (evalP P) (lk k') :=
            (Finset.mul_prod_erase Finset.univ _ (mem_univ k)).symm
          have hA := hAz_ne k
          have hB := hBz_eq k
          rw [div_eq_iff hA] at hB
          simp only [fvec, h4, h7, ↓reduceDIte, map_mul, map_neg, hsplit]
          change -(MvPolynomial.eval z (lowerB (evalP P) (lk k))) *
              MvPolynomial.eval z (∏ k' ∈ Finset.univ.erase k, lowerA (evalP P) (lk k')) =
            (MvPolynomial.eval z (lowerA (evalP P) (lk k)) *
              MvPolynomial.eval z (∏ k' ∈ Finset.univ.erase k, lowerA (evalP P) (lk k'))) * y k
          rw [hB]; ring
      conv_rhs => arg 2; rw [as_sum F, map_sum]
      rw [Finset.mul_sum]
      simp only [N, map_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hdeg_le : m.sum (fun _ e ↦ e) ≤ F.totalDegree :=
        Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n.sum fun _ e ↦ e) hm
      have hpow_split : MvPolynomial.eval z prodA ^ F.totalDegree =
          MvPolynomial.eval z prodA ^ (F.totalDegree - m.sum fun _ e ↦ e) *
          MvPolynomial.eval z prodA ^ (m.sum fun _ e ↦ e) := by
        rw [← pow_add, Nat.sub_add_cancel hdeg_le]
      have hprod_eq : MvPolynomial.eval z (m.prod fun s e ↦ fvec s ^ e) =
          MvPolynomial.eval z prodA ^ (m.sum fun _ e ↦ e) *
            m.prod fun s e ↦ (if h : s.val < 4 then z0 (upperRaw i ⟨s.val, h⟩)
              else if h7 : s.val < 7 then y ⟨s.val - 4, by omega⟩ else 0) ^ e := by
        rw [Finsupp.prod, map_prod, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun s hs ↦ ?_
        have hs7 : s ≠ 7 := fun h ↦ h7F ((mem_vars_iff_mem_support 7).mpr ⟨m, hm, h ▸ hs⟩)
        rw [map_pow, hf_ev s hs7, mul_pow]
      rw [eval_monomial]
      change MvPolynomial.eval z (C (F.coeff m) * prodA ^ (F.totalDegree - m.sum fun _ e ↦ e) *
          m.prod fun s e ↦ fvec s ^ e) =
        MvPolynomial.eval z (prodA ^ F.totalDegree) *
          (F.coeff m * m.prod fun s e ↦ (if h : s.val < 4 then z0 (upperRaw i ⟨s.val, h⟩)
            else if h7 : s.val < 7 then y ⟨s.val - 4, by omega⟩ else 0) ^ e)
      simp only [map_mul, map_pow, eval_C]
      rw [hpow_split, hprod_eq]; ring
  obtain ⟨N, hN_rat, hN_ev⟩ := hex_N Q h7Q
  rw [hQzero, mul_zero] at hN_rat
  have hN0 : N = 0 := toRat_injective (by rw [← hN_rat, toRat_zero])
  rw [hN0, map_zero] at hN_ev
  have hev_R : MvPolynomial.eval (fun s : Fin 8 ↦
      if h : s.val < 4 then z0 (upperRaw i ⟨s.val, h⟩)
      else if h7 : s.val < 7 then y ⟨s.val - 4, by omega⟩
      else 0) Q = MvPolynomial.eval y R := by
    simp only [R, eval_aeval_eq]
    refine eval_congr_vars fun s _ ↦ ?_
    simp only [Rmap]
    split_ifs <;> simp
  rw [hev_R] at hN_ev
  exact mul_ne_zero hD_ne hRy hN_ev.symm

/-- **Nonvanishing of all 64 gradient entries** `gradP P c s` on the generic 4-cube solution. -/
theorem gradP_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (c s : Fin 8) : gradP P c s ≠ 0 := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  by_cases hc : c.val < 4
  · obtain ⟨ℓ, hce⟩ : ∃ ℓ : Fin 4, c = ⟨ℓ.val, by omega⟩ := ⟨⟨c.val, hc⟩, by ext; rfl⟩
    rw [hce]; exact gradP_lower_ne_zero hirr hMA hvars hreg ℓ s
  · obtain ⟨i, hce⟩ : ∃ i : Fin 4, c = ⟨4 + i.val, by omega⟩ :=
      ⟨⟨c.val - 4, by omega⟩, by ext; simp; omega⟩
    rw [hce]
    set c4 : Fin 8 := ⟨4 + i.val, by omega⟩
    rw [gradP]
    have h7P : P.degreeOf 7 = 1 := degreeOf_eq_one_of_mem_vars hMA (by rw [hvars]; exact mem_univ 7)
    by_cases hs : s = 7
    · subst hs
      have hp7_ne : pderiv 7 P ≠ 0 := fun h0 ↦ by
        have hA := lowerA_ne_zero_of_reg hreg 0
        rw [lowerA_eq_rename hMA 0, h0, map_zero] at hA; exact hA rfl
      exact aeval_upper_ne_zero hirr hMA hvars hreg i hp7_ne (notMem_vars_pderiv_of_deg_le_one (hMA 7))
    · have hP := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
      have hds : pderiv s P = pderiv s (pderiv 7 P) * X 7 + pderiv s (evalVarZero 7 P) := by
        conv_lhs => rw [hP]
        simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply, Ne.symm hs,
          ↓reduceIte, mul_zero, zero_add]
        ring
      let det7 : MvPolynomial (Fin 8) K :=
        pderiv 7 P * pderiv s (evalVarZero 7 P) - evalVarZero 7 P * pderiv s (pderiv 7 P)
      have h7det : (7 : Fin 8) ∉ det7.vars := by
        intro h
        have hsub := vars_sub_subset _ h
        rcases Finset.mem_union.mp hsub with h1 | h2
        · rcases Finset.mem_union.mp (vars_mul _ _ h1) with ha | hb
          · exact notMem_vars_pderiv_of_deg_le_one (hMA 7) ha
          · exact notMem_vars_evalVarZero 7 P (vars_pderiv_subset s _ hb)
        · rcases Finset.mem_union.mp (vars_mul _ _ h2) with ha | hb
          · exact notMem_vars_evalVarZero 7 P ha
          · exact notMem_vars_pderiv_of_deg_le_one (hMA 7) (vars_pderiv_subset s _ hb)
      have hdet_ne : det7 ≠ 0 := by
        intro h0
        have hW := lowerW_ne_zero hirr hMA h7P 0 hs (by rw [hvars]; exact mem_univ s)
        have hW' : lowerW (evalP P) (faceMap 0 s) 0 = rename (faceMap 0) det7 := by
          unfold lowerW det7
          rw [lowerA_eq_rename hMA 0, lowerB_eq_rename hMA 0,
            ← rename_pderiv_of_injective (faceMap_injective 0),
            ← rename_pderiv_of_injective (faceMap_injective 0),
            map_sub, map_mul, map_mul]
        rw [hW', h0, map_zero] at hW; exact hW rfl
      have hdet_eval := aeval_upper_ne_zero hirr hMA hvars hreg i hdet_ne h7det
      have hP0 := aeval_cubeRestrict_eq_zero hMA hGA c4
      let ev : MvPolynomial (Fin 8) K →+* RatF (Fin 11) K :=
        (aeval (cubeRestrict P c4)).toRingHom
      have hP0' : ev (pderiv 7 P) * ev (X 7) + ev (evalVarZero 7 P) = 0 := by
        have h1 : ev P = 0 := hP0
        rw [hP, map_add, map_mul] at h1
        exact h1
      have hds' : ev (pderiv s P) =
          ev (pderiv s (pderiv 7 P)) * ev (X 7) + ev (pderiv s (evalVarZero 7 P)) := by
        rw [hds, map_add, map_mul]
      have hrel : ev (pderiv 7 P) * ev (pderiv s P) = ev det7 := by
        rw [hds']
        simp only [det7, map_sub, map_mul]
        linear_combination ev (pderiv s (pderiv 7 P)) * hP0'
      intro h0
      have h0' : ev (pderiv s P) = 0 := h0
      rw [h0', mul_zero] at hrel
      exact hdet_eval hrel.symm

/-! ## Upper-cube variable-elimination derivation `upperCubeKillDeriv` -/

/-- The derivation on `RatF (Fin 11) K` along `∂_u` adjusted by the 3 pivot coordinates of upper
cube `i` so that it kills every coordinate of `cubeRestrict P (4 + i)`. -/
def upperCubeKillDeriv (P : MvPolynomial (Fin 8) K) (i : Fin 4) (u : Fin 11)
    (f : RatF (Fin 11) K) : RatF (Fin 11) K :=
  pderivFrac u f - ∑ k : Fin 3,
    (pderivFrac u (solCoord P ⟨11 + (upperLow i k).val, by omega⟩) /
      pderivFrac (upperPivotCoord i k) (solCoord P ⟨11 + (upperLow i k).val, by omega⟩)) *
      pderivFrac (upperPivotCoord i k) f

theorem upperCubeKillDeriv_add (P : MvPolynomial (Fin 8) K) (i : Fin 4) (u : Fin 11)
    (f g : RatF (Fin 11) K) :
    upperCubeKillDeriv P i u (f + g) =
      upperCubeKillDeriv P i u f + upperCubeKillDeriv P i u g := by
  simp only [upperCubeKillDeriv, pderivFrac_add, mul_add, Finset.sum_add_distrib]
  ring

theorem upperCubeKillDeriv_mul (P : MvPolynomial (Fin 8) K) (i : Fin 4) (u : Fin 11)
    (f g : RatF (Fin 11) K) :
    upperCubeKillDeriv P i u (f * g) =
      upperCubeKillDeriv P i u f * g + f * upperCubeKillDeriv P i u g := by
  simp only [upperCubeKillDeriv, pderivFrac_mul]
  have hsum : ∑ k : Fin 3,
      (pderivFrac u (solCoord P ⟨11 + (upperLow i k).val, by omega⟩) /
        pderivFrac (upperPivotCoord i k) (solCoord P ⟨11 + (upperLow i k).val, by omega⟩)) *
        (pderivFrac (upperPivotCoord i k) f * g + f * pderivFrac (upperPivotCoord i k) g) =
      (∑ k : Fin 3, (pderivFrac u (solCoord P ⟨11 + (upperLow i k).val, by omega⟩) /
        pderivFrac (upperPivotCoord i k) (solCoord P ⟨11 + (upperLow i k).val, by omega⟩)) *
          pderivFrac (upperPivotCoord i k) f) * g +
      f * (∑ k : Fin 3, (pderivFrac u (solCoord P ⟨11 + (upperLow i k).val, by omega⟩) /
        pderivFrac (upperPivotCoord i k) (solCoord P ⟨11 + (upperLow i k).val, by omega⟩)) *
          pderivFrac (upperPivotCoord i k) g) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]; ring

theorem upperCubeKillDeriv_div (P : MvPolynomial (Fin 8) K) (i : Fin 4) (u : Fin 11)
    {f g : RatF (Fin 11) K} (hg : g ≠ 0) :
    upperCubeKillDeriv P i u (f / g) =
      (upperCubeKillDeriv P i u f * g - f * upperCubeKillDeriv P i u g) / g ^ 2 := by
  have h1 := upperCubeKillDeriv_mul P i u (f / g) g
  rw [div_mul_cancel₀ f hg] at h1
  rw [eq_div_iff (pow_ne_zero 2 hg)]
  have h2 : upperCubeKillDeriv P i u (f / g) * g ^ 2 =
      (upperCubeKillDeriv P i u (f / g) * g) * g := by ring
  rw [h2, show upperCubeKillDeriv P i u (f / g) * g =
    upperCubeKillDeriv P i u f - (f / g) * upperCubeKillDeriv P i u g by linear_combination -h1]
  field_simp

theorem upperCubeKillDeriv_C (P : MvPolynomial (Fin 8) K) (i : Fin 4) (u : Fin 11) (c : K) :
    upperCubeKillDeriv P i u (algebraMap K (RatF (Fin 11) K) c) = 0 := by
  have h0 : ∀ w : Fin 11, pderivFrac w (algebraMap K (RatF (Fin 11) K) c) = 0 := fun w ↦ by
    change pderivFrac w (toRat (C c)) = 0
    exact pderivFrac_C w c
  simp [upperCubeKillDeriv, h0]

theorem upperCubeKillDeriv_aeval (P : MvPolynomial (Fin 8) K) (i : Fin 4) (u : Fin 11)
    (g : Fin 8 → RatF (Fin 11) K) (Q : MvPolynomial (Fin 8) K) :
    upperCubeKillDeriv P i u (aeval g Q) =
      ∑ s : Fin 8, aeval g (pderiv s Q) * upperCubeKillDeriv P i u (g s) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
    exact upperCubeKillDeriv_C P i u a
  | add p q hp hq =>
    simp only [map_add, upperCubeKillDeriv_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p t ih =>
    simp only [map_mul, aeval_X, upperCubeKillDeriv_mul, ih, Derivation.leibniz, smul_eq_mul,
      map_add, pderiv_X, Pi.single_apply, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ s : Fin 8, aeval g p * aeval g (if t = s then (1 : MvPolynomial (Fin 8) K) else 0) *
        upperCubeKillDeriv P i u (g s) = aeval g p * upperCubeKillDeriv P i u (g t) := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hs; simp [Ne.symm hs]
      · intro ht; exact absurd (mem_univ t) ht
    have h2 : ∑ s : Fin 8, g t * aeval g (pderiv s p) * upperCubeKillDeriv P i u (g s) =
        ∑ s : Fin 8, aeval g (pderiv s p) * upperCubeKillDeriv P i u (g s) * g t :=
      Finset.sum_congr rfl fun s _ ↦ by ring
    rw [h1, h2]; ring

/-- `upperCubeKillDeriv P i u` kills all 8 coordinates of `cubeRestrict P (4 + i)` whenever `u`
is neither a raw coordinate nor a pivot coordinate of upper cube `i`. -/
theorem upperCubeKillDeriv_cubeRestrict [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (i : Fin 4) (u : Fin 11)
    (hu_raw : ∀ s : Fin 4, upperRaw i s ≠ u)
    (hu_piv : ∀ k : Fin 3, upperPivotCoord i k ≠ u) (s : Fin 8) :
    upperCubeKillDeriv P i u (cubeRestrict P ⟨4 + i.val, by omega⟩ s) = 0 := by
  have _ := hu_piv
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have hlow_zero : ∀ s : Fin 8, s ≠ 7 →
      upperCubeKillDeriv P i u (cubeRestrict P ⟨4 + i.val, by omega⟩ s) = 0 := by
    intro s hs7
    by_cases h4 : s.val < 4
    · let r : Fin 4 := ⟨s.val, h4⟩
      have hs : s = ⟨r.val, by omega⟩ := by ext; rfl
      rw [hs, cubeRestrict_upper_raw P i r]
      have hpu : pderivFrac u (toRat (X (upperRaw i r) : MvPolynomial (Fin 11) K)) = 0 := by
        rw [pderivFrac_toRat, pderiv_X, Pi.single_apply, ite_eq_right (hu_raw r), toRat_zero]
      have hpk : ∀ k : Fin 3,
          pderivFrac (upperPivotCoord i k) (toRat (X (upperRaw i r) : MvPolynomial (Fin 11) K)) = 0 :=
        fun k ↦ by
          rw [pderivFrac_toRat, pderiv_X, Pi.single_apply,
            ite_eq_right (upperPivotCoord_ne_upperRaw i k r).symm, toRat_zero]
      simp [upperCubeKillDeriv, hpu, hpk]
    · let k : Fin 3 := ⟨s.val - 4, by omega⟩
      have hs : s = ⟨4 + k.val, by omega⟩ := by ext; simp [k]; omega
      rw [hs, cubeRestrict_upper_low P i k]
      unfold upperCubeKillDeriv
      rw [Finset.sum_eq_single k]
      · have hne : pderivFrac (upperPivotCoord i k)
            (solCoord P ⟨11 + (upperLow i k).val, by omega⟩) ≠ 0 := by
          rw [← faceMap_upperPivotSlot i k]
          exact pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg (upperLow i k)
            (upperPivotSlot_ne_seven i k)
        rw [div_mul_cancel₀ _ hne, sub_self]
      · intro k' _ hk'
        have hz : pderivFrac (upperPivotCoord i k')
            (solCoord P ⟨11 + (upperLow i k).val, by omega⟩) = 0 :=
          pderivFrac_solCoord_lower_eq_zero hreg (upperPivotCoord i k') (upperLow i k)
            (fun t ht ↦ upperPivotCoord_not_mem_other i k' k hk' t ht)
        rw [hz, mul_zero]
      · intro hk; exact absurd (mem_univ k) hk
  by_cases hs7 : s = 7
  · subst hs7
    have hP0 := congrArg (upperCubeKillDeriv P i u)
      (aeval_cubeRestrict_eq_zero hMA hGA ⟨4 + i.val, by omega⟩)
    rw [upperCubeKillDeriv_aeval, show upperCubeKillDeriv P i u 0 = 0 from by
      simpa using upperCubeKillDeriv_C P i u 0] at hP0
    rw [Finset.sum_eq_single 7] at hP0
    · exact (mul_eq_zero.mp hP0).resolve_left (gradP_ne_zero hirr hMA hvars hGA ⟨4 + i.val, by omega⟩ 7)
    · intro t _ ht; rw [hlow_zero t ht, mul_zero]
    · intro h; exact absurd (mem_univ 7) h
  · exact hlow_zero s hs7

theorem upperCubeKillDeriv_eq_pderivFrac (P : MvPolynomial (Fin 8) K) (i : Fin 4) (u : Fin 11)
    {f : RatF (Fin 11) K} (hpiv : ∀ k : Fin 3, pderivFrac (upperPivotCoord i k) f = 0) :
    upperCubeKillDeriv P i u f = pderivFrac u f := by
  simp [upperCubeKillDeriv, hpiv]

/-! ## Divisibility from vanishing on lower cube `0` -/

/-- If `P` is multi-affine, irreducible, contains `X 7`, and has `regPoly ≠ 0`, then any
polynomial `F : MvPolynomial (Fin 8) K` vanishing at `cubeRestrict P 0` is divisible by `P`. -/
theorem dvd_of_aeval_cubeRestrict_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (h7 : (7 : Fin 8) ∈ P.vars)
    (hreg : regPoly (evalP P) ≠ 0) {F : MvPolynomial (Fin 8) K}
    (hF : aeval (cubeRestrict P 0) F = 0) : P ∣ F := by
  classical
  have hP := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
  have hA7_not7 : (7 : Fin 8) ∉ (pderiv 7 P).vars := notMem_vars_pderiv_of_deg_le_one (hMA 7)
  have hB7_not7 : (7 : Fin 8) ∉ (evalVarZero 7 P).vars := notMem_vars_evalVarZero 7 P
  have hdiv : ∀ (d : ℕ) (G : MvPolynomial (Fin 8) K), G.degreeOf 7 ≤ d →
      ∃ Q R : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ R.vars ∧ (pderiv 7 P) ^ d * G = Q * P + R := by
    intro d
    induction d with
    | zero =>
      intro G hG
      refine ⟨0, G, ?_, by simp⟩
      exact mt mem_vars_iff_degreeOf_ne_zero.mp (by omega)
    | succ d ih =>
      intro G hG
      let Glo : MvPolynomial (Fin 8) K := evalVarZero 7 G
      let Ghi : MvPolynomial (Fin 8) K :=
        ∑ m ∈ G.support.filter (fun m ↦ m 7 ≠ 0),
          monomial (m - Finsupp.single 7 1) (G.coeff m)
      have hG_split : G = Ghi * X 7 + Glo := by
        ext m
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_mul_X', coeff_evalVarZero]
        by_cases hm7 : m 7 = 0
        · have hns : (7 : Fin 8) ∉ m.support := by simp [Finsupp.mem_support_iff, hm7]
          simp [hns, hm7]
        · have hmem : (7 : Fin 8) ∈ m.support := Finsupp.mem_support_iff.mpr hm7
          rw [ite_eq_left hmem, ite_eq_right hm7, add_zero]
          simp only [Ghi, MvPolynomial.coeff_sum, coeff_monomial]
          have hsub : ∀ n ∈ G.support.filter (fun n ↦ n 7 ≠ 0),
              (if n - Finsupp.single 7 1 = m - Finsupp.single 7 1 then G.coeff n else 0) =
                if n = m then G.coeff n else 0 := by
            intro n hn
            have hn7 : n 7 ≠ 0 := (Finset.mem_filter.mp hn).2
            have hiff : n - Finsupp.single 7 1 = m - Finsupp.single 7 1 ↔ n = m := by
              constructor
              · intro heq
                ext j
                have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f j) heq
                by_cases hj : j = 7
                · subst hj; simp at this; omega
                · simpa [Finsupp.single_eq_of_ne hj] using this
              · intro heq; rw [heq]
            by_cases hnm : n = m
            · rw [ite_eq_left (hiff.mpr hnm), ite_eq_left hnm]
            · rw [ite_eq_right (mt hiff.mp hnm), ite_eq_right hnm]
          rw [Finset.sum_congr rfl hsub, Finset.sum_ite_eq']
          by_cases hm : m ∈ G.support.filter (fun n ↦ n 7 ≠ 0)
          · rw [ite_eq_left hm]
          · rw [ite_eq_right hm]
            by_contra hnz
            exact hm (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hnz, hm7⟩)
      have hGhi_deg : Ghi.degreeOf 7 ≤ d := by
        rw [degreeOf_eq_sup]
        refine Finset.sup_le fun m hm ↦ ?_
        have hmem : m ∈ (G.support.filter (fun n ↦ n 7 ≠ 0)).biUnion
            (fun n ↦ (monomial (n - Finsupp.single 7 1) (G.coeff n)).support) :=
          MvPolynomial.support_sum hm
        obtain ⟨n, hn, hmn⟩ := Finset.mem_biUnion.mp hmem
        have hn_supp : n ∈ G.support := (Finset.mem_filter.mp hn).1
        have hmn_eq : m = n - Finsupp.single 7 1 :=
          Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmn)
        have hn_le : n 7 ≤ d + 1 :=
          (degreeOf_eq_sup 7 G ▸ Finset.le_sup (f := fun k : Fin 8 →₀ ℕ ↦ k 7) hn_supp).trans hG
        rw [hmn_eq]; simp; omega
      let G' : MvPolynomial (Fin 8) K := pderiv 7 P * Glo - evalVarZero 7 P * Ghi
      have hG'_deg : G'.degreeOf 7 ≤ d := by
        refine (degreeOf_sub_le 7 _ _).trans (max_le ?_ ?_)
        · refine (degreeOf_mul_le 7 _ _).trans ?_
          have h1 : (pderiv 7 P).degreeOf 7 = 0 :=
            not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr hA7_not7)
          have h2 : Glo.degreeOf 7 = 0 :=
            not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (notMem_vars_evalVarZero 7 G))
          omega
        · refine (degreeOf_mul_le 7 _ _).trans ?_
          have h1 : (evalVarZero 7 P).degreeOf 7 = 0 :=
            not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr hB7_not7)
          omega
      obtain ⟨Q', R, h7R, hQR⟩ := ih G' hG'_deg
      refine ⟨pderiv 7 P ^ d * Ghi + Q', R, h7R, ?_⟩
      have hstep : pderiv 7 P * G = Ghi * P + G' := by
        conv_lhs => rw [hG_split]
        conv_rhs => rw [hP]
        simp only [G']; ring
      calc pderiv 7 P ^ (d + 1) * G
          = pderiv 7 P ^ d * (pderiv 7 P * G) := by ring
        _ = pderiv 7 P ^ d * (Ghi * P + G') := by rw [hstep]
        _ = (pderiv 7 P ^ d * Ghi) * P + pderiv 7 P ^ d * G' := by ring
        _ = (pderiv 7 P ^ d * Ghi) * P + (Q' * P + R) := by rw [hQR]
        _ = (pderiv 7 P ^ d * Ghi + Q') * P + R := by ring
  obtain ⟨Q, R, h7R, hQR⟩ := hdiv (F.degreeOf 7) F le_rfl
  have hR0 : R = 0 := by
    have hev := congrArg (aeval (cubeRestrict P 0)) hQR
    have hP0 : aeval (cubeRestrict P 0) P = 0 := by
      have h0eq : (0 : Fin 8) = ⟨(0 : Fin 4).val, by omega⟩ := rfl
      rw [h0eq]
      calc aeval (cubeRestrict P ⟨(0 : Fin 4).val, by omega⟩) P
          = aeval (cubeRestrict P ⟨(0 : Fin 4).val, by omega⟩) (pderiv 7 P * X 7 + evalVarZero 7 P) := by
            rw [← hP]
        _ = aeval (cubeRestrict P ⟨(0 : Fin 4).val, by omega⟩) (pderiv 7 P) *
              cubeRestrict P ⟨(0 : Fin 4).val, by omega⟩ 7 +
            aeval (cubeRestrict P ⟨(0 : Fin 4).val, by omega⟩) (evalVarZero 7 P) := by
            rw [map_add, map_mul, aeval_X]
        _ = toRat (lowerA (evalP P) 0) * (-toRat (lowerB (evalP P) 0) / toRat (lowerA (evalP P) 0)) +
            toRat (lowerB (evalP P) 0) := by
            rw [cubeRestrict_lower_seven P 0,
              aeval_cubeRestrict_lower_of_notMem P 0 hA7_not7,
              aeval_cubeRestrict_lower_of_notMem P 0 hB7_not7,
              ← lowerA_eq_rename hMA 0, ← lowerB_eq_rename hMA 0]
        _ = 0 := by
            have hA : toRat (lowerA (evalP P) 0) ≠ 0 :=
              toRat_ne_zero_iff.mpr (lowerA_ne_zero_of_reg hreg 0)
            field_simp; ring
    have hR_eval : aeval (cubeRestrict P 0) R = toRat (rename (faceMap 0) R) :=
      aeval_cubeRestrict_lower_of_notMem P 0 h7R
    rw [map_mul, hF, mul_zero, map_add, map_mul, hP0, mul_zero, zero_add, hR_eval] at hev
    have hren0 : rename (faceMap 0) R = 0 := toRat_injective (by rw [← hev, toRat_zero])
    exact rename_injective _ (faceMap_injective 0) (by rw [hren0, map_zero])
  rw [hR0, add_zero] at hQR
  have hdvd : P ∣ pderiv 7 P ^ F.degreeOf 7 * F := ⟨Q, by rw [hQR, mul_comm]⟩
  have hnot_dvd : ¬ P ∣ pderiv 7 P := fun ⟨U, hU⟩ ↦ by
    have hp7_ne : pderiv 7 P ≠ 0 := fun h0 ↦ by
      have hA := lowerA_ne_zero_of_reg hreg 0
      rw [lowerA_eq_rename hMA 0, h0, map_zero] at hA; exact hA rfl
    have hU0 : U ≠ 0 := fun h0 ↦ hp7_ne (by rw [hU, h0, mul_zero])
    have hP0 : P ≠ 0 := hirr.ne_zero
    have hdeg := congrArg (degreeOf 7) hU
    rw [degreeOf_mul_eq_add hP0 hU0] at hdeg
    have h1 : (pderiv 7 P).degreeOf 7 = 0 :=
      not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr hA7_not7)
    have h2 : P.degreeOf 7 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp h7
    omega
  rcases hirr.prime.dvd_or_dvd hdvd with hpow | hPF
  · exact absurd (hirr.prime.dvd_of_dvd_pow hpow) hnot_dvd
  · exact hPF

end

end IntegrableSystems.CubeType.O2Direct
