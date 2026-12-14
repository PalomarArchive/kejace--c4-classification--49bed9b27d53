module

public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Flatness of polynomial maps away from a Jacobian minor

Algebraic substitute for the formal inverse step in `docs/conjectures/o2-rds-astra.md`
§§31.2, 39.1.

For a polynomial map `U : Fin n → MvPolynomial (Fin m) K` over a commutative ring `K` and an
injection `e : Fin n → Fin m`, let `D = det (fun i j ↦ pderiv (e j) (U i))` be the corresponding
`n × n` Jacobian minor.

* `graphPresentation`: the graph `PreSubmersivePresentation` of `S = MvPolynomial (Fin m) K` over
  `R = MvPolynomial (Fin n) K` (via `Tᵢ ↦ Uᵢ`), with `m` generators, `n` relations
  `map C (U i) - C (X i)`, exact kernel proof (`span_range_graphRelation_eq_ker`), and Jacobian
  equal to `D` (`graphPresentation_jacobian`).
* `locSubmersivePresentation`: composing `graphPresentation` with
  `PreSubmersivePresentation.localizationAway` yields a `SubmersivePresentation` of any
  `IsLocalization.Away h T` with `D ∣ h` (in particular `h = D` or `h = g * D`).
* `isStandardSmooth_of_dvd_away`, `smooth_of_dvd_away`, `flat_of_dvd_away`, and
  `ringHom_flat_locMapHom`: the induced ring map `K[T₁, …, Tₙ] → Localization.Away D` (or
  `Localization.Away h` for any multiple `h` of `D`) is `RingHom.Flat` (and `Algebra.Smooth`),
  ready to supply the flatness hypothesis of `O2ResidualFlat.dvd_of_cross_of_flat_hom` and
  `O2ResidualFlat.false_of_flat_cross_specialization`.

No `D ≠ 0` hypothesis is needed for flatness (the zero ring is flat); `D ≠ 0` is only needed for
nontriviality of the localization.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualJacobian

open Function MvPolynomial Algebra

noncomputable section

variable {K : Type*} [CommRing K]

/-! ## Jacobian minor and induced ring homomorphisms -/

/-- The `n × n` Jacobian minor `det (∂_{e j} U_i)` of a polynomial map
`U : Fin n → MvPolynomial (Fin m) K` along an injection `e : Fin n → Fin m`. -/
def jacobianDet {n m : ℕ} (U : Fin n → MvPolynomial (Fin m) K) (e : Fin n → Fin m) :
    MvPolynomial (Fin m) K :=
  (Matrix.of fun i j : Fin n ↦ pderiv (e j) (U i)).det

/-- The ring homomorphism `K[T₁, …, Tₙ] →+* K[x₁, …, xₘ]` sending `Tᵢ ↦ Uᵢ`. -/
def polyMapHom {n m : ℕ} (U : Fin n → MvPolynomial (Fin m) K) :
    MvPolynomial (Fin n) K →+* MvPolynomial (Fin m) K :=
  (aeval U).toRingHom

/-- The localized ring homomorphism `K[T₁, …, Tₙ] →+* Localization.Away h` sending `Tᵢ ↦ Uᵢ`. -/
def locMapHom {n m : ℕ} (U : Fin n → MvPolynomial (Fin m) K) (h : MvPolynomial (Fin m) K) :
    MvPolynomial (Fin n) K →+* Localization.Away h :=
  (algebraMap (MvPolynomial (Fin m) K) (Localization.Away h)).comp (polyMapHom U)

@[simp]
theorem polyMapHom_X {n m : ℕ} (U : Fin n → MvPolynomial (Fin m) K) (i : Fin n) :
    polyMapHom U (X i) = U i := by
  simp [polyMapHom]

@[simp]
theorem polyMapHom_C {n m : ℕ} (U : Fin n → MvPolynomial (Fin m) K) (c : K) :
    polyMapHom U (C c) = C c := by
  simp [polyMapHom]

@[simp]
theorem locMapHom_X {n m : ℕ} (U : Fin n → MvPolynomial (Fin m) K)
    (h : MvPolynomial (Fin m) K) (i : Fin n) :
    locMapHom U h (X i) = algebraMap (MvPolynomial (Fin m) K) (Localization.Away h) (U i) := by
  simp [locMapHom]

/-! ## Graph presentation and exact kernel -/

section Graph

variable {n m : ℕ} (U : Fin n → MvPolynomial (Fin m) K)

/-- The `i`-th graph relation `map C (U i) - C (X i)` in `(K[T₁, …, Tₙ])[x₁, …, xₘ]`. -/
def graphRelation (i : Fin n) :
    MvPolynomial (Fin m) (MvPolynomial (Fin n) K) :=
  map (C : K →+* MvPolynomial (Fin n) K) (U i) - C (X i)

/-- Auxiliary evaluation identity: under the `polyMapHom U` algebra structure, evaluating `map C f`
at `X` recovers `f`. -/
theorem aeval_X_map_C (f : MvPolynomial (Fin m) K) :
    letI : Algebra (MvPolynomial (Fin n) K) (MvPolynomial (Fin m) K) := (polyMapHom U).toAlgebra
    aeval (X : Fin m → MvPolynomial (Fin m) K)
      (map (C : K →+* MvPolynomial (Fin n) K) f) = f := by
  let : Algebra (MvPolynomial (Fin n) K) (MvPolynomial (Fin m) K) := (polyMapHom U).toAlgebra
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [map_C, aeval_C]
    exact polyMapHom_C U c
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j ih => simp only [map_mul, map_X, aeval_X, ih]

/-- For every `r : K[T₁, …, Tₙ]`, `C r - map C (polyMapHom U r)` lies in the graph ideal. -/
private theorem C_sub_map_C_mem_graphIdeal (r : MvPolynomial (Fin n) K) :
    C r - map (C : K →+* MvPolynomial (Fin n) K) (polyMapHom U r) ∈
      Ideal.span (Set.range (graphRelation U)) := by
  set I := Ideal.span (Set.range (graphRelation U))
  induction r using MvPolynomial.induction_on with
  | C c =>
    rw [polyMapHom_C, map_C, sub_self]
    exact I.zero_mem
  | add p q hp hq =>
    rw [map_add, map_add, map_add]
    have h : C p + C q - (map C (polyMapHom U p) + map C (polyMapHom U q)) =
        (C p - map C (polyMapHom U p)) + (C q - map C (polyMapHom U q)) := by ring
    rw [h]
    exact I.add_mem hp hq
  | mul_X p i ih =>
    rw [map_mul, map_mul, map_mul, polyMapHom_X]
    have h : C p * C (X i) - map C (polyMapHom U p) * map C (U i) =
        (C p - map C (polyMapHom U p)) * C (X i) -
          map C (polyMapHom U p) * graphRelation U i := by
      unfold graphRelation
      ring
    rw [h]
    refine I.sub_mem (I.mul_mem_right _ ih) ?_
    exact I.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩)

/-- For every `F ∈ (K[T₁, …, Tₙ])[x₁, …, xₘ]`, `F - map C (aeval X F)` lies in the graph ideal. -/
private theorem sub_map_C_aeval_mem_graphIdeal
    (F : MvPolynomial (Fin m) (MvPolynomial (Fin n) K)) :
    letI : Algebra (MvPolynomial (Fin n) K) (MvPolynomial (Fin m) K) := (polyMapHom U).toAlgebra
    F - map (C : K →+* MvPolynomial (Fin n) K)
      (aeval (X : Fin m → MvPolynomial (Fin m) K) F) ∈
        Ideal.span (Set.range (graphRelation U)) := by
  let : Algebra (MvPolynomial (Fin n) K) (MvPolynomial (Fin m) K) := (polyMapHom U).toAlgebra
  set I := Ideal.span (Set.range (graphRelation U))
  induction F using MvPolynomial.induction_on with
  | C r =>
    rw [aeval_C]
    exact C_sub_map_C_mem_graphIdeal U r
  | add p q hp hq =>
    rw [map_add, map_add]
    have h : p + q - (map C (aeval X p) + map C (aeval X q)) =
        (p - map C (aeval X p)) + (q - map C (aeval X q)) := by ring
    rw [h]
    exact I.add_mem hp hq
  | mul_X p j ih =>
    rw [map_mul, aeval_X, map_mul, map_X]
    have h : p * X j - map C (aeval X p) * X j = (p - map C (aeval X p)) * X j := by ring
    rw [h]
    exact I.mul_mem_right _ ih

/-- The graph generators of `K[x₁, …, xₘ]` over `K[T₁, …, Tₙ]`. -/
def graphGenerators :
    letI : Algebra (MvPolynomial (Fin n) K) (MvPolynomial (Fin m) K) := (polyMapHom U).toAlgebra
    Algebra.Generators (MvPolynomial (Fin n) K) (MvPolynomial (Fin m) K) (Fin m) :=
  letI : Algebra (MvPolynomial (Fin n) K) (MvPolynomial (Fin m) K) := (polyMapHom U).toAlgebra
  { val := X
    σ' := map (C : K →+* MvPolynomial (Fin n) K)
    aeval_val_σ' := aeval_X_map_C U }

/-- The graph relations `map C (U i) - C (X i)` generate the exact kernel of
`(K[T₁, …, Tₙ])[x₁, …, xₘ] → K[x₁, …, xₘ]`. -/
theorem span_range_graphRelation_eq_ker :
    letI : Algebra (MvPolynomial (Fin n) K) (MvPolynomial (Fin m) K) := (polyMapHom U).toAlgebra
    Ideal.span (Set.range (graphRelation U)) = (graphGenerators U).ker := by
  let : Algebra (MvPolynomial (Fin n) K) (MvPolynomial (Fin m) K) := (polyMapHom U).toAlgebra
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [Generators.ker_eq_ker_aeval_val, SetLike.mem_coe, RingHom.mem_ker]
    change aeval (X : Fin m → MvPolynomial (Fin m) K) (graphRelation U i) = 0
    rw [graphRelation, map_sub, aeval_X_map_C, aeval_C]
    change U i - polyMapHom U (X i) = 0
    rw [polyMapHom_X, sub_self]
  · intro F hF
    rw [Generators.ker_eq_ker_aeval_val, RingHom.mem_ker] at hF
    have h0 : aeval (X : Fin m → MvPolynomial (Fin m) K) F = 0 := hF
    have hmem := sub_map_C_aeval_mem_graphIdeal U F
    simpa [h0] using hmem

/-- The graph `PreSubmersivePresentation` of `K[x₁, …, xₘ]` over `K[T₁, …, Tₙ]` associated to an
injection `e : Fin n → Fin m`. -/
def graphPresentation (e : Fin n → Fin m) (he : Function.Injective e) :
    letI : Algebra (MvPolynomial (Fin n) K) (MvPolynomial (Fin m) K) := (polyMapHom U).toAlgebra
    PreSubmersivePresentation (MvPolynomial (Fin n) K) (MvPolynomial (Fin m) K) (Fin m) (Fin n) :=
  letI : Algebra (MvPolynomial (Fin n) K) (MvPolynomial (Fin m) K) := (polyMapHom U).toAlgebra
  { toGenerators := graphGenerators U
    relation := graphRelation U
    span_range_relation_eq_ker := span_range_graphRelation_eq_ker U
    map := e
    map_inj := he }

/-- The Jacobian of `graphPresentation U e he` equals `jacobianDet U e`. -/
theorem graphPresentation_jacobian (e : Fin n → Fin m) (he : Function.Injective e) :
    letI : Algebra (MvPolynomial (Fin n) K) (MvPolynomial (Fin m) K) := (polyMapHom U).toAlgebra
    (graphPresentation U e he).jacobian = jacobianDet U e := by
  let : Algebra (MvPolynomial (Fin n) K) (MvPolynomial (Fin m) K) := (polyMapHom U).toAlgebra
  rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, RingHom.map_det, jacobianDet,
    ← Matrix.det_transpose]
  congr 1
  ext i j : 1
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
    PreSubmersivePresentation.jacobiMatrix_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [Generators.algebraMap_apply]
  change aeval (X : Fin m → MvPolynomial (Fin m) K) (pderiv (e j) (graphRelation U i)) =
    pderiv (e j) (U i)
  rw [graphRelation, map_sub, pderiv_C, sub_zero, pderiv_map]
  exact aeval_X_map_C U (pderiv (e j) (U i))

end Graph

/-! ## Localization away from (a multiple of) the Jacobian minor is smooth and flat -/

section Localization

variable {n m : ℕ} (U : Fin n → MvPolynomial (Fin m) K) (e : Fin n → Fin m)

/-- Composing `graphPresentation` with `PreSubmersivePresentation.localizationAway` yields a
`SubmersivePresentation` of any localization away from a multiple `h` of `jacobianDet U e`. -/
def locSubmersivePresentation (he : Function.Injective e)
    {h : MvPolynomial (Fin m) K} (hdvd : jacobianDet U e ∣ h)
    (T : Type*) [CommRing T] [Algebra (MvPolynomial (Fin m) K) T] [IsLocalization.Away h T] :
    letI : Algebra (MvPolynomial (Fin n) K) (MvPolynomial (Fin m) K) := (polyMapHom U).toAlgebra
    letI : Algebra (MvPolynomial (Fin n) K) T :=
      ((algebraMap (MvPolynomial (Fin m) K) T).comp (polyMapHom U)).toAlgebra
    SubmersivePresentation (MvPolynomial (Fin n) K) T (Unit ⊕ Fin m) (Unit ⊕ Fin n) := by
  letI : Algebra (MvPolynomial (Fin n) K) (MvPolynomial (Fin m) K) := (polyMapHom U).toAlgebra
  letI : Algebra (MvPolynomial (Fin n) K) T :=
    ((algebraMap (MvPolynomial (Fin m) K) T).comp (polyMapHom U)).toAlgebra
  haveI : IsScalarTower (MvPolynomial (Fin n) K) (MvPolynomial (Fin m) K) T :=
    IsScalarTower.of_algebraMap_eq' rfl
  let P := graphPresentation U e he
  let Q := PreSubmersivePresentation.localizationAway (R := MvPolynomial (Fin m) K) T h
  refine ⟨Q.comp P, ?_⟩
  rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def,
    PreSubmersivePresentation.localizationAway_jacobian, graphPresentation_jacobian]
  have hhU : IsUnit (algebraMap (MvPolynomial (Fin m) K) T h) :=
    IsLocalization.map_units T (⟨h, 1, by simp⟩ : Submonoid.powers h)
  have hDU : IsUnit (algebraMap (MvPolynomial (Fin m) K) T (jacobianDet U e)) :=
    isUnit_of_dvd_unit (map_dvd (algebraMap (MvPolynomial (Fin m) K) T) hdvd) hhU
  exact hDU.mul hhU

/-- Any localization away from a multiple `h` of `jacobianDet U e` is standard smooth over
`K[T₁, …, Tₙ]`. -/
theorem isStandardSmooth_of_dvd_away (he : Function.Injective e)
    {h : MvPolynomial (Fin m) K} (hdvd : jacobianDet U e ∣ h)
    (T : Type*) [CommRing T] [Algebra (MvPolynomial (Fin m) K) T] [IsLocalization.Away h T] :
    letI : Algebra (MvPolynomial (Fin n) K) T :=
      ((algebraMap (MvPolynomial (Fin m) K) T).comp (polyMapHom U)).toAlgebra
    Algebra.IsStandardSmooth (MvPolynomial (Fin n) K) T := by
  let : Algebra (MvPolynomial (Fin n) K) T :=
    ((algebraMap (MvPolynomial (Fin m) K) T).comp (polyMapHom U)).toAlgebra
  exact (locSubmersivePresentation U e he hdvd T).isStandardSmooth

/-- Any localization away from a multiple `h` of `jacobianDet U e` is smooth over
`K[T₁, …, Tₙ]`. -/
theorem smooth_of_dvd_away (he : Function.Injective e)
    {h : MvPolynomial (Fin m) K} (hdvd : jacobianDet U e ∣ h)
    (T : Type*) [CommRing T] [Algebra (MvPolynomial (Fin m) K) T] [IsLocalization.Away h T] :
    letI : Algebra (MvPolynomial (Fin n) K) T :=
      ((algebraMap (MvPolynomial (Fin m) K) T).comp (polyMapHom U)).toAlgebra
    Algebra.Smooth (MvPolynomial (Fin n) K) T := by
  let : Algebra (MvPolynomial (Fin n) K) T :=
    ((algebraMap (MvPolynomial (Fin m) K) T).comp (polyMapHom U)).toAlgebra
  have : Algebra.IsStandardSmooth (MvPolynomial (Fin n) K) T :=
    isStandardSmooth_of_dvd_away U e he hdvd T
  infer_instance

/-- Any localization away from a multiple `h` of `jacobianDet U e` is flat over
`K[T₁, …, Tₙ]`. -/
theorem flat_of_dvd_away (he : Function.Injective e)
    {h : MvPolynomial (Fin m) K} (hdvd : jacobianDet U e ∣ h)
    (T : Type*) [CommRing T] [Algebra (MvPolynomial (Fin m) K) T] [IsLocalization.Away h T] :
    letI : Algebra (MvPolynomial (Fin n) K) T :=
      ((algebraMap (MvPolynomial (Fin m) K) T).comp (polyMapHom U)).toAlgebra
    Module.Flat (MvPolynomial (Fin n) K) T := by
  let : Algebra (MvPolynomial (Fin n) K) T :=
    ((algebraMap (MvPolynomial (Fin m) K) T).comp (polyMapHom U)).toAlgebra
  have : Algebra.Smooth (MvPolynomial (Fin n) K) T :=
    smooth_of_dvd_away U e he hdvd T
  exact Algebra.Smooth.flat (MvPolynomial (Fin n) K) T

/-- **`RingHom.Flat` for `K[T₁, …, Tₙ] →+* Localization.Away h`** whenever `jacobianDet U e ∣ h`
(e.g., `h = g * jacobianDet U e` inverting lower denominators together with the Jacobian minor). -/
theorem ringHom_flat_locMapHom_of_dvd (he : Function.Injective e)
    {h : MvPolynomial (Fin m) K} (hdvd : jacobianDet U e ∣ h) :
    (locMapHom U h).Flat :=
  flat_of_dvd_away U e he hdvd (Localization.Away h)

/-- **`RingHom.Flat` for `K[T₁, …, Tₙ] →+* Localization.Away (jacobianDet U e)`**:
a polynomial map is flat after inverting an `n × n` Jacobian minor. -/
theorem ringHom_flat_locMapHom (he : Function.Injective e) :
    (locMapHom U (jacobianDet U e)).Flat :=
  ringHom_flat_locMapHom_of_dvd U e he dvd_rfl

end Localization

end

end IntegrableSystems.CubeType.O2ResidualJacobian
