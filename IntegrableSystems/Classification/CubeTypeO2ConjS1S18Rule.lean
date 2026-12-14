module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18
public import IntegrableSystems.Classification.CubeTypeO2ConjS1FirstBridge
public import IntegrableSystems.Classification.CubeTypeO2ConjS1ZupBridge
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lin56Mob

/-!
# S1.8: the rule-level assemblies 86e, 86g, 86l (O2F-86)

Ticket `docs/formalization/o2-conjS-S18-tickets.md` §4. Each assembly takes the pair-level Prop and
the normal forms as hypotheses, so it becomes unconditional once those land.

* **`firstPairR_of`** (O2F-86e): `FirstPairConst`, `FirstPairMob`, `LowNF`, `UpNF`,
  `PatGenericConst`, `PatGenericMob` give `FirstPairR`. Uses the proved `firstPairBridge`.
* **`secondPairConstR_of`** (O2F-86g): `SecondPairConst`, `LowNF`, `UpNF2c`, `PatGenericConst` give
  `SecondPairConstR`. Uses the proved `secondPairBridge`.
* **`secondPairMobR_of`** (O2F-86l): `SecondPairMob`, `LowNF`, `UpNF2m`, `PatGenericMob2` give
  `SecondPairMobR`.
* `PatGenericConst`, `PatGenericMob`, `PatGenericMob2` are the statements of O2F-83j (the patterns
  `Pat1c`, `Pat1`, `Pat2` of `lamAt a` and `muAt a′` at the generic point; `PatGenericMob2` also
  carries the side condition of `SecondPairMob`). They are named Props here, not proved.
* Infrastructure (proved): `polarCons_slope` (`PolarCons` sees only the `X₇`-slope of the third
  argument), `closedGen_jet`, `closedGen_kpZero`, `closedGen_c0Zero` (the conditions `K′ = 0` and
  `C₀ ≡ 0` are closed on a dense open set: the cleared line polynomial `s18Hy`), `generic3_or_left`
  (the dichotomy lemma with one closed alternative), `generic3_and`, `generic3_imp`.

Not claimed: the pair-level Props, the normal forms and `PatGeneric*`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower O2Thm5Segre

noncomputable section

variable {K : Type*} [Field K]

/-! ## `PolarCons` only sees the `X₇`-slope of the third argument -/

theorem homogV_sub_table {A : Type*} [CommRing A] (V W : Finset (Fin 8) → A)
    (n d : Fin 8 → MvPolynomial (Fin 11) A) :
    homogV (fun S ↦ V S - W S) n d = homogV V n d - homogV W n d := by
  simp only [homogV, ← Finset.sum_sub_distrib, map_sub, sub_mul]

theorem upperAV2_congr_slope {A : Type*} [CommRing A] (Vlo : Finset (Fin 8) → A)
    {U U' : Finset (Fin 8) → A}
    (h : ∀ S, 7 ∉ S → U (insert 7 S) - U S = U' (insert 7 S) - U' S) (i : Fin 4) :
    upperAV2 Vlo U i = upperAV2 Vlo U' i := by
  have h0 := upperAV2_eq_zero_of_bit7 Vlo (U := fun S ↦ U S - U' S)
    (fun S hS ↦ by have := h S hS; linear_combination this) i
  unfold upperAV2 at h0 ⊢
  rw [homogV_sub_table] at h0
  exact sub_eq_zero.mp h0

theorem tab_slope {U : MvPolynomial (Fin 8) K} (hU : U.degreeOf 7 ≤ 1) (S : Finset (Fin 8))
    (h7 : 7 ∉ S) : tab U (insert 7 S) - tab U S = eval (boolVec S) (pderiv 7 U) := by
  have e1 : (boolVec (insert 7 S) : Fin 8 → K) = Function.update (boolVec S) 7 1 := by
    funext v
    by_cases hv : v = 7
    · subst hv; simp [boolVec]
    · simp [boolVec, Function.update_of_ne hv, hv]
  have e0 : (boolVec S : Fin 8 → K) = Function.update (boolVec S) 7 0 := by
    funext v
    by_cases hv : v = 7
    · subst hv; simp [boolVec, h7]
    · simp [Function.update_of_ne hv]
  unfold tab
  rw [e1]
  conv_lhs => rw [e0]
  rw [eval_update_aff hU, eval_update_aff hU]
  simp only [one_mul, zero_mul, zero_add]
  rw [← e0]; ring

theorem polarCons_slope {Plo U0 U1 : MvPolynomial (Fin 8) K} (hU : U1.degreeOf 7 ≤ 1)
    (h : PolarCons Plo U0 U1) : PolarCons Plo U0 (X 7 * pderiv 7 U1) := by
  have h7 : (7 : Fin 8) ∉ (pderiv 7 U1).vars := (aff_of_degreeOf_le hU).eq.2
  have hq : (X 7 * pderiv 7 U1 : MvPolynomial (Fin 8) K).degreeOf 7 ≤ 1 :=
    (aff_X_mul_self h7).degreeOf_le
  have hsl : ∀ S : Finset (Fin 8), 7 ∉ S →
      tab U1 (insert 7 S) - tab U1 S = tab (X 7 * pderiv 7 U1) (insert 7 S) - tab (X 7 * pderiv 7 U1) S := by
    intro S hS
    rw [tab_slope hU S hS, tab_slope hq S hS, pderiv_mul, pderiv_X_self, pderiv_eq_zero_of_notMem_vars h7]
    ring
  intro j
  have := h j
  rwa [upperAV2_congr_slope (tab Plo) hsl j, upperAV2_congr_slope (tab Plo) hsl 0] at this

theorem polyMA_homogeneousComponent_s18 {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q) (k : ℕ) :
    PolyMA (homogeneousComponent k Q) := by
  intro i
  rw [homogeneousComponent_polyMA hQ]
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  refine (degreeOf_C_mul_le _ i _).trans ?_
  refine (degreeOf_prod_le i S _).trans ?_
  simp only [degreeOf_X]
  by_cases hi : i ∈ S
  · simp [Finset.sum_ite_eq', hi]
  · simp [Finset.sum_ite_eq', hi]

/-! ## The jets at the generic point are closed conditions -/

local notation "R3" => MvPolynomial (Fin 3) K

/-- Numerators of the point `(a₁; a₂³; ψ(a₁)³; ψ(a₂))`. -/
def s18N (m : Fin 4 → K) : Fin 8 → R3 :=
  ![X 1, X 2, X 2, X 2, -(C (m 2) + C (m 3) * X 1), -(C (m 2) + C (m 3) * X 1),
    -(C (m 2) + C (m 3) * X 1), -(C (m 2) + C (m 3) * X 2)]

/-- Denominators of the point `(a₁; a₂³; ψ(a₁)³; ψ(a₂))`. -/
def s18D (m : Fin 4 → K) : Fin 8 → R3 :=
  ![1, 1, 1, 1, C (m 0) + C (m 1) * X 1, C (m 0) + C (m 1) * X 1, C (m 0) + C (m 1) * X 1,
    C (m 0) + C (m 1) * X 2]

theorem lin_ne_zero_of {m0 m1 : K} (h : m0 ≠ 0 ∨ m1 ≠ 0) (i : Fin 3) :
    (C m0 + C m1 * X i : R3) ≠ 0 := by
  intro h0
  rcases h with h | h
  · have := congrArg (eval (fun _ ↦ (0 : K))) h0
    simp at this
    exact h this
  · have := congrArg (pderiv i) h0
    simp [pderiv_X] at this
    exact h this

theorem loPt_upPt3 (m : Fin 4 → K) (a : Fin 3 → K) (h1 : m 0 + m 1 * a 1 ≠ 0)
    (h2 : m 0 + m 1 * a 2 ≠ 0) :
    loPt ((upPt3 m a) 0) ((upPt3 m a) 1) ((upPt3 m a) 2) (psiV m (a 2)) =
      fun v ↦ eval a (s18N m v) / eval a (s18D m v) := by
  funext v
  fin_cases v <;> simp [loPt, upPt3, s18N, s18D, psiV, h1, h2, neg_div]

theorem s18_aeval_line_hom (b : Fin 8 → K) (k : ℕ) (Q : MvPolynomial (Fin 8) K)
    (hQ : Q.IsHomogeneous k) :
    aeval (fun v ↦ Polynomial.C (b v) * Polynomial.X) Q =
      Polynomial.C (eval b Q) * Polynomial.X ^ k := by
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  simp only [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : (∑ i ∈ d.support, d i) = k := by
    have := hQ (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [aeval_monomial, eval_monomial, Polynomial.algebraMap_eq, map_mul, map_prod, map_pow,
    Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem s18_coeff_linePoly_zero (P : MvPolynomial (Fin 8) K) (b : Fin 8 → K) (k : ℕ) :
    (linePoly P 0 b).coeff k = eval b (homogeneousComponent k P) := by
  have e : linePoly P 0 b = aeval (fun v ↦ Polynomial.C (b v) * Polynomial.X) P := by
    simp [linePoly]
  rw [e]
  conv_lhs => rw [← sum_homogeneousComponent P]
  simp only [map_sum, Polynomial.finsetSum_coeff]
  have h : ∀ i, (aeval (fun v ↦ Polynomial.C (b v) * Polynomial.X) (homogeneousComponent i P)).coeff k
      = if i = k then eval b (homogeneousComponent i P) else 0 := fun i ↦ by
    rw [s18_aeval_line_hom b i _ (homogeneousComponent_isHomogeneous i P),
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hik : i = k
    · simp [hik]
    · simp [hik, Ne.symm hik]
  simp only [h]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · have : homogeneousComponent k P = 0 := by
      refine homogeneousComponent_eq_zero k P ?_
      simpa using hk
    simp [this]


/-- The cleared line polynomial in `s`: `[sᵏ]` of it is `∏ d · [sᵏ] R(p + s·y)` at `a`. -/
def s18Hy (R : MvPolynomial (Fin 8) K) (m : Fin 4 → K) (y : Fin 8 → K) : Polynomial R3 :=
  ∑ T : Finset (Fin 8), Polynomial.C (C (R.coeff (Multiaffine.squarefreeExponent T))) *
    (∏ v ∈ T, (Polynomial.C (s18N m v) + Polynomial.X * Polynomial.C (s18D m v * C (y v)))) *
    ∏ v ∈ Tᶜ, Polynomial.C (s18D m v)

theorem s18Hy_map (R : MvPolynomial (Fin 8) K) (m : Fin 4 → K) (a : Fin 3 → K) (y : Fin 8 → K)
    (hd : ∀ v, eval a (s18D m v) ≠ 0) :
    (s18Hy R m y).map (eval a : R3 →+* K) =
      Polynomial.C (∏ v, eval a (s18D m v)) *
        O2Thm5Segre.linePoly (trAt (fun v ↦ eval a (s18N m v) / eval a (s18D m v)) R) 0 y := by
  have hl : O2Thm5Segre.linePoly (trAt (fun v ↦ eval a (s18N m v) / eval a (s18D m v)) R) 0 y =
      aeval (fun v ↦ Polynomial.C (y v) * Polynomial.X)
        (trAt (fun v ↦ eval a (s18N m v) / eval a (s18D m v)) R) := by
    simp [O2Thm5Segre.linePoly]
  rw [hl, trAt, cubePull, s18Hy]
  simp only [map_sum, Polynomial.map_sum, map_mul, map_prod, Polynomial.map_mul, Polynomial.map_prod,
    Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, map_add, aeval_X, aeval_C,
    Polynomial.coe_mapRingHom, one_mul, map_one, C_1, zero_mul, zero_add, Finset.prod_const_one,
    mul_one, map_zero, C_0]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have h1 : ∏ v ∈ T, (Polynomial.C (eval a (s18N m v)) +
      Polynomial.X * (Polynomial.C (eval a (s18D m v)) * Polynomial.C (y v))) =
      (∏ v ∈ T, Polynomial.C (eval a (s18D m v))) *
        ∏ v ∈ T, (Polynomial.C (y v) * Polynomial.X +
          Polynomial.C (eval a (s18N m v) / eval a (s18D m v))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have := hd v
    have e : Polynomial.C (eval a (s18N m v)) = Polynomial.C (eval a (s18D m v)) *
        Polynomial.C (eval a (s18N m v) / eval a (s18D m v)) := by
      rw [← Polynomial.C_mul, mul_div_cancel₀ _ this]
    rw [e]; ring
  rw [← Finset.prod_mul_prod_compl T (fun x ↦ Polynomial.C (eval a (s18D m x)))]
  simp only [eval_C, Polynomial.algebraMap_eq]
  rw [h1]
  ring

theorem eval_s18Hy_coeff (R : MvPolynomial (Fin 8) K) (m : Fin 4 → K) (a : Fin 3 → K)
    (y : Fin 8 → K) (k : ℕ) (h1 : m 0 + m 1 * a 1 ≠ 0) (h2 : m 0 + m 1 * a 2 ≠ 0) :
    eval a ((s18Hy R m y).coeff k) =
      (∏ v, eval a (s18D m v)) * eval y (jet R (upPt3 m a) (psiV m (a 2)) k) := by
  have hd : ∀ v, eval a (s18D m v) ≠ 0 := fun v ↦ by
    fin_cases v <;> simp [s18D, h1, h2]
  rw [← Polynomial.coeff_map (eval a : R3 →+* K), s18Hy_map R m a y hd, Polynomial.coeff_C_mul,
    s18_coeff_linePoly_zero, jet, loPt_upPt3 m a h1 h2]

/-- **The jet conditions are closed on a dense open set**: for `Y ⊆ K⁸`, "`jetₖ` vanishes on `Y`" at
the upper point `(a₁, a₂, ψ(a₁))` with top `ψ(a₂)` is the common zero set of polynomials in `a`. -/
theorem closedGen_jet (R : MvPolynomial (Fin 8) K) (m : Fin 4 → K) (hm : m 0 ≠ 0 ∨ m 1 ≠ 0)
    (k : ℕ) (Y : Set (Fin 8 → K)) :
    ClosedGen (fun a : Fin 3 → K ↦ ∀ y ∈ Y, eval y (jet R (upPt3 m a) (psiV m (a 2)) k) = 0) := by
  refine ⟨(C (m 0) + C (m 1) * X 1) * (C (m 0) + C (m 1) * X 2),
    mul_ne_zero (lin_ne_zero_of hm 1) (lin_ne_zero_of hm 2),
    {f | ∃ y ∈ Y, f = (s18Hy R m y).coeff k}, fun a ha ↦ ?_⟩
  simp only [map_mul, map_add, eval_C, eval_X, ne_eq, mul_eq_zero, not_or] at ha
  obtain ⟨h1, h2⟩ := ha
  have hd : ∀ v, eval a (s18D m v) ≠ 0 := fun v ↦ by
    fin_cases v <;> simp [s18D, h1, h2]
  have hP : (∏ v, eval a (s18D m v)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ ↦ hd v
  constructor
  · intro hA f hf
    obtain ⟨y, hy, hfy⟩ := hf
    rw [hfy, eval_s18Hy_coeff R m a y k h1 h2, hA y hy, mul_zero]
  · intro h y hy
    have := h _ ⟨y, hy, rfl⟩
    rw [eval_s18Hy_coeff R m a y k h1 h2] at this
    exact (mul_eq_zero.mp this).resolve_left hP

theorem closedGen_congr {A B : (Fin 3 → K) → Prop} (h : ∀ a, A a ↔ B a) (hA : ClosedGen A) :
    ClosedGen B := by
  obtain ⟨g, hg, F, hF⟩ := hA
  exact ⟨g, hg, F, fun a ha ↦ (h a).symm.trans (hF a ha)⟩

theorem eq_zero_iff_forall_eval [Infinite K] {Q : MvPolynomial (Fin 8) K} :
    Q = 0 ↔ ∀ y, eval y Q = 0 :=
  ⟨fun h y ↦ by simp [h], fun h ↦ MvPolynomial.funext fun y ↦ by simpa using h y⟩

theorem eq_X7_mul_iff [Infinite K] {Q : MvPolynomial (Fin 8) K} (hQ : Q.degreeOf 7 ≤ 1) :
    Q = X 7 * pderiv 7 Q ↔ ∀ y : Fin 8 → K, y 7 = 0 → eval y Q = 0 := by
  constructor
  · intro h y hy
    rw [h, map_mul, eval_X, hy, zero_mul]
  · intro h
    have h1 : Q - X 7 * pderiv 7 Q = 0 := by
      rw [eq_zero_iff_forall_eval]
      intro y
      have := h (Function.update y 7 0) (by simp)
      rw [eval_update_aff hQ, zero_mul, zero_add] at this
      simpa using this
    exact sub_eq_zero.mp h1

/-- `KpZero` is a closed condition. -/
theorem closedGen_kpZero [Infinite K] (R : MvPolynomial (Fin 8) K) (m : Fin 4 → K)
    (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) :
    ClosedGen (fun a : Fin 3 → K ↦ jet R (upPt3 m a) (psiV m (a 2)) 2 = 0) :=
  closedGen_congr (fun a ↦ by
    rw [eq_zero_iff_forall_eval]
    exact ⟨fun h y ↦ h y trivial, fun h y _ ↦ h y⟩) (closedGen_jet R m hm 2 Set.univ)

/-- `C0Zero` is a closed condition. -/
theorem closedGen_c0Zero [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (m : Fin 4 → K)
    (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) :
    ClosedGen (fun a : Fin 3 → K ↦ jet R (upPt3 m a) (psiV m (a 2)) 3 =
      X 7 * pderiv 7 (jet R (upPt3 m a) (psiV m (a 2)) 3)) :=
  closedGen_congr (fun a ↦ by
    exact (eq_X7_mul_iff (polyMA_homogeneousComponent_s18 (polyMA_trAt _ R) 3 7)).symm)
    (closedGen_jet R m hm 3 {y | y 7 = 0})

/-- A variant of `generic3_or` that needs `A` closed only: if `A ∨ B` holds generically, then `A`
holds generically or `B` does. -/
theorem generic3_or_left [Infinite K] {A B : (Fin 3 → K) → Prop} (hA : ClosedGen A)
    (h : Generic3 (fun a ↦ A a ∨ B a)) : Generic3 A ∨ Generic3 B := by
  obtain ⟨gA, hgA, FA, hFA⟩ := hA
  obtain ⟨g, hg, hAB⟩ := h
  by_cases hA0 : ∀ f ∈ FA, f = 0
  · exact Or.inl ⟨gA, hgA, fun a ha ↦ (hFA a ha).2 fun f hf ↦ by simp [hA0 f hf]⟩
  push Not at hA0
  obtain ⟨fA, hfA, hfA0⟩ := hA0
  refine Or.inr ⟨gA * g * fA, ?_, fun a ha ↦ ?_⟩
  · simp only [ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨hgA, hg⟩, hfA0⟩
  · simp only [map_mul, ne_eq, mul_eq_zero, not_or] at ha
    obtain ⟨⟨ha1, ha2⟩, ha3⟩ := ha
    rcases hAB a ha2 with hA' | hB'
    · exact absurd (((hFA a ha1).1 hA') fA hfA) ha3
    · exact hB'

theorem generic3_and {p q : (Fin 3 → K) → Prop} (hp : Generic3 p) (hq : Generic3 q) :
    Generic3 (fun a ↦ p a ∧ q a) := by
  obtain ⟨g1, h1, hp⟩ := hp
  obtain ⟨g2, h2, hq⟩ := hq
  refine ⟨g1 * g2, mul_ne_zero h1 h2, fun a ha ↦ ?_⟩
  rw [map_mul] at ha
  exact ⟨hp a (left_ne_zero_of_mul ha), hq a (right_ne_zero_of_mul ha)⟩

theorem generic3_imp {p q : (Fin 3 → K) → Prop} (h : ∀ a, p a → q a) (hp : Generic3 p) :
    Generic3 q := by
  obtain ⟨g, hg, hp⟩ := hp
  exact ⟨g, hg, fun a ha ↦ h a (hp a ha)⟩

theorem generic3_ne_zero {f : MvPolynomial (Fin 3) K} (hf : f ≠ 0) :
    Generic3 (fun a ↦ eval a f ≠ 0) := ⟨f, hf, fun _ h ↦ h⟩

/-! ## Small facts -/

theorem dpsi_eq_zero_of_mobDet {m : Fin 4 → K} (h : mobDet m = 0) (u : K) : dpsi m u = 0 := by
  unfold dpsi
  have : m 1 * m 2 - m 0 * m 3 = 0 := by unfold mobDet at h; linear_combination -h
  rw [this, zero_div]

theorem dpsi_ne_zero_of_mobDet {m : Fin 4 → K} (h : mobDet m ≠ 0) {u : K} (hu : m 0 + m 1 * u ≠ 0) :
    dpsi m u ≠ 0 := by
  unfold dpsi
  refine div_ne_zero (fun h0 ↦ h ?_) (pow_ne_zero 2 hu)
  unfold mobDet; linear_combination -h0

theorem bil_zero : bil (0 : Fin 2 → Fin 2 → K) = 0 := by simp [bil, linD]

theorem c0Z_zero : c0Z (0 : Fin 2 → Fin 2 → K) = 0 := by simp [c0Z]

theorem typeL_congr {l : Fin 4 → K} {e : Fin 3 → K} {κ κ' : Fin 2 → Fin 2 → K}
    (h : bRule l e κ = bRule l e κ') (hL : TypeL l e κ) : TypeL l e κ' := by
  obtain ⟨ℓ, hℓ, hb⟩ := hL
  exact ⟨ℓ, hℓ, h ▸ hb⟩

theorem pderiv_seven_aForm (m : Fin 4 → K) (p : K) (J : Fin 2 → Fin 2 → K) :
    pderiv 7 (aForm m p J) = 0 := by
  simp [aForm, lamF, bil, linD, pderiv_X, pderiv_mul, Pi.single_apply]

theorem pderiv_seven_X7_mul_aForm (m : Fin 4 → K) (p : K) (J : Fin 2 → Fin 2 → K) :
    pderiv 7 (X 7 * aForm m p J) = aForm m p J := by
  rw [pderiv_mul, pderiv_X_self, pderiv_seven_aForm]; ring

theorem m0_ne_zero_of_const {R : MvPolynomial (Fin 8) K} {E : ExitData R} {m : Fin 4 → K}
    (hS : S18Setting R E m) (hm : mobDet m = 0) : m 0 ≠ 0 := by
  intro h0
  obtain ⟨hne, c, hc, hD, hN⟩ := hS.psi
  have h1 : m 1 ≠ 0 := hne.resolve_left (not_not.mpr h0)
  have h2 : m 2 = 0 := by
    unfold mobDet at hm
    rw [h0] at hm
    have : m 1 * m 2 = 0 := by linear_combination -hm
    exact (mul_eq_zero.mp this).resolve_left h1
  have hX : (X 1 : MvPolynomial (Fin 3) K) ∣ E.eN := ⟨C c * C (m 3), by rw [hN, h2]; simp; ring⟩
  have hY : (X 1 : MvPolynomial (Fin 3) K) ∣ E.eD := ⟨C c * C (m 1), by rw [hD, h0]; simp; ring⟩
  have hu := E.cop hX hY
  obtain ⟨c', -, hc'⟩ := (isUnit_iff_eq_C_of_isReduced).mp hu
  have := congrArg (pderiv (1 : Fin 3)) hc'
  simp at this

/-! ## The patterns at the generic point (O2F-83j, statements) -/

/-- **O2F-83j (constant exit).** At the generic level point, `λ_a = lamAt a` and `μ_{a′} = muAt a′`
satisfy `Pat1c` and `Pat2` (Remark 65.2). -/
def PatGenericConst : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → mobDet m = 0 →
    Generic3 (fun a ↦ Pat1c (E.lamAt a) (E.muAt (upPt3 m a)) ∧ Pat2 (E.lamAt a) (E.muAt (upPt3 m a)))

/-- **O2F-83j (Möbius exit).** `Pat1` and `Pat2` at the generic point (Proposition 65.8). -/
def PatGenericMob : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → mobDet m ≠ 0 →
    Generic3 (fun a ↦ Pat1 (E.lamAt a) (E.muAt (upPt3 m a)) ∧ Pat2 (E.lamAt a) (E.muAt (upPt3 m a)))

/-- **O2F-83j (Möbius exit, not `g′ ≡ 0` with level-two zero `{4}`/`{6}`).** Also the side condition
of `SecondPairMob` holds at the generic point. -/
def PatGenericMob2 : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → mobDet m ≠ 0 → ¬ (E.GZero ∧ (E.lam 4 = 0 ∨ E.lam 6 = 0)) →
    Generic3 (fun a ↦ Pat1 (E.lamAt a) (E.muAt (upPt3 m a)) ∧ Pat2 (E.lamAt a) (E.muAt (upPt3 m a)) ∧
      ¬ ((E.lamAt a) 0 = 0 ∧ (E.lamAt a) 1 = 0 ∧
        ((E.lamAt a) 2 = 0 ∨ (E.lamAt a) 2 + (E.lamAt a) 3 = 0)))

theorem generic3_lin_ne (m : Fin 4 → K) (hm : m 0 ≠ 0 ∨ m 1 ≠ 0) (i : Fin 3) :
    Generic3 (fun a : Fin 3 → K ↦ m 0 + m 1 * a i ≠ 0) :=
  generic3_imp (fun a h ↦ by simpa using h) (generic3_ne_zero (lin_ne_zero_of hm i))

theorem infinite_of_charZero' [CharZero K] : Infinite K :=
  Infinite.of_injective _ (Nat.cast_injective (R := K))

/-! ## O2F-86e: the first pair at the rule -/

theorem firstPair_prep {R : MvPolynomial (Fin 8) K} {E : ExitData R} {m : Fin 4 → K}
    (hlow : LowNF (K := K)) (hup : UpNF (K := K)) (hS : S18Setting R E m) (a : Fin 3 → K)
    (h1 : m 0 + m 1 * a 1 ≠ 0) (h2 : m 0 + m 1 * a 2 ≠ 0)
    (hpol : PolarCons (jet R a (psiV m (a 1)) 2) (jet R (upPt3 m a) (psiV m (a 2)) 2)
      (jet R (upPt3 m a) (psiV m (a 2)) 3)) :
    ∃ κ κ' J : Fin 2 → Fin 2 → K,
      jet R a (psiV m (a 1)) 2 = bRule (E.lamAt a) ![0, dpsi m (a 1), 0] κ ∧
      jet R (upPt3 m a) (psiV m (a 2)) 2 = bil κ' ∧
      PolarCons (bRule (E.lamAt a) ![0, dpsi m (a 1), 0] κ) (bil κ')
        (X 7 * aForm (E.muAt (upPt3 m a)) (dpsi m (a 1)) J) := by
  obtain ⟨κ, hκ⟩ := hlow R E m hS a h1
  obtain ⟨κ', J, hu2, hu3⟩ := hup R E m hS (upPt3 m a) (by simpa [upPt3] using h1)
    (by simpa [upPt3] using h2) (by simp [upPt3])
  have hu2' : jet R (upPt3 m a) (psiV m (a 2)) 2 = bil κ' := by simpa [upPt3] using hu2
  have hu3' : pderiv 7 (jet R (upPt3 m a) (psiV m (a 2)) 3) =
      aForm (E.muAt (upPt3 m a)) (dpsi m (a 1)) J := by simpa [upPt3] using hu3
  have hU : (jet R (upPt3 m a) (psiV m (a 2)) 3).degreeOf 7 ≤ 1 :=
    polyMA_homogeneousComponent_s18 (polyMA_trAt _ R) 3 7
  have := polarCons_slope hU hpol
  rw [hκ, hu2', hu3'] at this
  exact ⟨κ, κ', J, hκ, hu2', this⟩

/-- **O2F-86e.** `FirstPairR` from the pair-level Props `FirstPairConst`, `FirstPairMob` and the
normal forms `LowNF`, `UpNF`, `PatGeneric` (the bridge `firstPairBridge` and the dichotomy
lemma are proved). -/
theorem firstPairR_of [CharZero K] (hC : FirstPairConst (K := K)) (hM : FirstPairMob (K := K))
    (hlow : LowNF (K := K)) (hup : UpNF (K := K)) (hpc : PatGenericConst (K := K))
    (hpm : PatGenericMob (K := K)) : FirstPairR (K := K) := by
  have : Infinite K := infinite_of_charZero'
  intro R E m hS
  have hm := hS.psi.1
  have hbr := firstPairBridge R E m hS
  have g12 := generic3_and (generic3_lin_ne m hm 1) (generic3_lin_ne m hm 2)
  by_cases hmd : mobDet m = 0
  · have hG := generic3_and g12 (generic3_and hbr (hpc R E m hS hmd))
    have hAB : Generic3 (fun a : Fin 3 → K ↦
        jet R (upPt3 m a) (psiV m (a 2)) 2 = 0 ∨
        ∀ κ, jet R a (psiV m (a 1)) 2 = bRule (E.lamAt a) ![0, dpsi m (a 1), 0] κ →
          TypeL (E.lamAt a) ![0, dpsi m (a 1), 0] κ) := by
      refine generic3_imp (fun a ⟨⟨h1, h2⟩, hpol, hp1, hp2⟩ ↦ ?_) hG
      obtain ⟨κ, κ', J, hκ, hu2, hpol'⟩ := firstPair_prep hlow hup hS a h1 h2 hpol
      rw [dpsi_eq_zero_of_mobDet hmd] at hκ hpol' ⊢
      rcases hC _ _ κ κ' J hp1 hp2 hpol' with hk | hL
      · exact Or.inl (by rw [hu2, hk, bil_zero])
      · exact Or.inr fun κ'' hκ'' ↦ typeL_congr (hκ.symm.trans hκ'') hL
    exact generic3_or_left (closedGen_kpZero R m hm) hAB
  · have hG := generic3_and g12 (generic3_and hbr (hpm R E m hS hmd))
    have hAB : Generic3 (fun a : Fin 3 → K ↦
        jet R (upPt3 m a) (psiV m (a 2)) 2 = 0 ∨
        ∀ κ, jet R a (psiV m (a 1)) 2 = bRule (E.lamAt a) ![0, dpsi m (a 1), 0] κ →
          TypeL (E.lamAt a) ![0, dpsi m (a 1), 0] κ) := by
      refine generic3_imp (fun a ⟨⟨h1, h2⟩, hpol, hp1, hp2⟩ ↦ ?_) hG
      obtain ⟨κ, κ', J, hκ, hu2, hpol'⟩ := firstPair_prep hlow hup hS a h1 h2 hpol
      rcases hM _ _ _ κ κ' J (dpsi_ne_zero_of_mobDet hmd h1) hp1 hp2 hpol' with hk | hL
      · exact Or.inl (by rw [hu2, hk, bil_zero])
      · exact Or.inr fun κ'' hκ'' ↦ typeL_congr (hκ.symm.trans hκ'') hL
    exact generic3_or_left (closedGen_kpZero R m hm) hAB

/-! ## O2F-86g: the second pair at the rule, constant exit -/

/-- **O2F-86g.** `SecondPairConstR` from `SecondPairConst`, `LowNF`, `UpNF2c`, `PatGeneric`
(the bridge `secondPairBridge` and the dichotomy lemma are proved). -/
theorem secondPairConstR_of [CharZero K] (hC : SecondPairConst (K := K)) (hlow : LowNF (K := K))
    (hup : UpNF2c (K := K)) (hpc : PatGenericConst (K := K)) : SecondPairConstR (K := K) := by
  have : Infinite K := infinite_of_charZero'
  intro R E m hS hmd hKp
  have hm := hS.psi.1
  have hm0 := m0_ne_zero_of_const hS hmd
  have hsec := secondPairBridge R E m hS hKp
  have g12 := generic3_and (generic3_lin_ne m hm 1) (generic3_lin_ne m hm 2)
  have hG := generic3_and g12 (generic3_and hKp (generic3_and hsec (hpc R E m hS hmd)))
  have hAB : Generic3 (fun a : Fin 3 → K ↦
      jet R (upPt3 m a) (psiV m (a 2)) 3 = X 7 * pderiv 7 (jet R (upPt3 m a) (psiV m (a 2)) 3) ∨
      ∀ κ, jet R a (psiV m (a 1)) 2 = bRule (E.lamAt a) ![0, dpsi m (a 1), 0] κ →
        TypeL (E.lamAt a) ![0, dpsi m (a 1), 0] κ) := by
    refine generic3_imp (fun a ⟨⟨h1, h2⟩, hk2, hpair, hp1, hp2⟩ ↦ ?_) hG
    obtain ⟨κ, hκ⟩ := hlow R E m hS a h1
    obtain ⟨J, β, hu3⟩ := hup R E m hS hmd hKp (upPt3 m a) hm0 (by simp [upPt3])
      (by simpa [upPt3] using hk2)
    have hu3' : jet R (upPt3 m a) (psiV m (a 2)) 3 =
        X 7 * aForm (E.muAt (upPt3 m a)) 0 J + c0Z β := by simpa [upPt3] using hu3
    rw [dpsi_eq_zero_of_mobDet hmd] at hκ ⊢
    have hpair' : PairCons (bRule (E.lamAt a) ![0, 0, 0] κ)
        (X 7 * aForm (E.muAt (upPt3 m a)) 0 J + c0Z β) := by
      have := hpair
      rwa [hκ, hu3'] at this
    rcases hC _ _ κ J β hp1 hp2 hpair' with hk | hL
    · refine Or.inl ?_
      rw [hu3', hk, c0Z_zero, add_zero, pderiv_seven_X7_mul_aForm]
    · exact Or.inr fun κ'' hκ'' ↦ typeL_congr (hκ.symm.trans hκ'') hL
  exact generic3_or_left (closedGen_c0Zero hS.ma m hm) hAB

/-! ## O2F-86l: the second pair at the rule, Möbius exit -/

/-- **O2F-86l.** `SecondPairMobR` from `SecondPairMob`, `LowNF`, `UpNF2m`, `PatGeneric`. -/
theorem secondPairMobR_of [CharZero K] (hD : SecondPairMob (K := K)) (hlow : LowNF (K := K))
    (hup : UpNF2m (K := K)) (hpm : PatGenericMob2 (K := K)) : SecondPairMobR (K := K) := by
  have : Infinite K := infinite_of_charZero'
  intro R E m hS hmd hKp hnot
  have hm := hS.psi.1
  have hsec := secondPairBridge R E m hS hKp
  have g12 := generic3_and (generic3_lin_ne m hm 1) (generic3_lin_ne m hm 2)
  have hG := generic3_and g12 (generic3_and hKp (generic3_and hsec (hpm R E m hS hmd hnot)))
  refine generic3_imp (fun a ⟨⟨h1, h2⟩, hk2, hpair, hp1, hp2, hp3⟩ ↦ ?_) hG
  intro κ'' hκ''
  obtain ⟨κ, hκ⟩ := hlow R E m hS a h1
  obtain ⟨J, Kd, hu3⟩ := hup R E m hS hmd hKp (upPt3 m a) (by simpa [upPt3] using h1)
    (by simpa [upPt3] using h2) (by simp [upPt3]) (by simpa [upPt3] using hk2)
  have hu3' : jet R (upPt3 m a) (psiV m (a 2)) 3 =
      (X 7 - C (dpsi m (a 2)) * X 3) * aForm (E.muAt (upPt3 m a)) (dpsi m (a 1)) J +
        u3Form (dpsi m (a 1)) (dpsi m (a 2)) (E.muAt (upPt3 m a)) J Kd := by
    simpa [upPt3] using hu3
  have hpair' : PairCons (bRule (E.lamAt a) ![0, dpsi m (a 1), 0] κ)
      ((X 7 - C (dpsi m (a 2)) * X 3) * aForm (E.muAt (upPt3 m a)) (dpsi m (a 1)) J +
        u3Form (dpsi m (a 1)) (dpsi m (a 2)) (E.muAt (upPt3 m a)) J Kd) := by
    have := hpair
    rwa [hκ, hu3'] at this
  have hL := hD _ _ _ _ κ J Kd (dpsi_ne_zero_of_mobDet hmd h1) (dpsi_ne_zero_of_mobDet hmd h2)
    hp1 hp2 hp3 hpair'
  exact typeL_congr (hκ.symm.trans hκ'') hL

end

end IntegrableSystems.CubeType.O2ConjS1
