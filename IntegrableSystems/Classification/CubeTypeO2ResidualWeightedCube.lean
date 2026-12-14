module

public import IntegrableSystems.Classification.CubeTypeO2ConjSFamily
public import IntegrableSystems.Classification.CubeTypeO2ResidualJacobianRational
public import IntegrableSystems.Classification.CubeTypeO2ResidualWeightedDivisor
public import IntegrableSystems.Classification.CubeTypeO2ResidualInvariantReduced
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Actual formal upper inputs and conditional rule-level exclusion (§38.2)

Notes: `docs/conjectures/o2-rds-astra.md` §§35–38 and §42.

This module bridges an actual multiaffine, irreducible, generically agreeing cube rule
`R : MvPolynomial (Fin 8) K` (`[Field K] [CharZero K]`) with constant-exit zero-gradient quadratic
jet data over a field extension `L` (`[Field L] [CharZero L] [Algebra K L]`) to a contradiction via
`O2ResidualWeightedDivisor.false_of_coefficientShift_weighted_pivot` and
`O2ResidualInvariantReduced`:

1. **All-pairs localization cross identities (`cross_identity_away_all`)**: lifts
   `O2ConjSInfra.crossPoly_eq_zero_of_genericAgree` to all pairs `(l, m) : Fin 4 × Fin 4` in
   `Localization.Away (lowDen R)` for the four actual rational upper maps `upNum R l / lowDen R`.
2. **Actual formal lower solves and translated upper inputs (`initSeries`, `lowSolveSeries`,
   `upperInputSeries`)**: freezes the base coordinate at `x` and perturbs the remaining 10 initial
   coordinates linearly in `ε` inside `PowerSeries (MvPolynomial (Fin 10) L)`. Whenever the lower
   pivot `a₀ = pivot7Free R (x, p, p, p, q, q, q)` is nonzero in `L`, every formal lower pivot is a
   unit in `PowerSeries (MvPolynomial (Fin 10) L)`, yielding actual formal lower solves
   `lowSolveSeries` and translated upper inputs `upperInputSeries`.
3. **Weighted leading terms (`hasWeightedLead_upperInputSeries`)**: under explicit polynomial jet
   hypotheses on `lowerJetPoly R x p q y₀` (degree 0 = 0 for constant exit `y₀`, degree 1 = 0 for
   zero lower gradient, degree 2 = quadratic Hessian normal form `hessianN6`), proves
   `HasWeightedLead ![1, 1, 1, 1, 2, 2, 2] (hessianW a b c d l) (upperInputSeries ... l)` for all
   `l : Fin 4`.
4. **All-pairs formal cross identities (`cross_upperInputSeries`)**: specializes
   `cross_identity_away_all` into `PowerSeries (MvPolynomial (Fin 10) L)` via
   `IsLocalization.Away.lift`.
5. **Conditional rule-level exclusion (`false_of_constantExit_zeroGrad_reducedShape`,
   `false_of_constantExit_zeroGrad_hessianN6_reducedShape`,
   `false_of_constantExit_zeroGrad_flatnessCubicsZero`)**: eliminates the abstract `U`/`hU`/`hcross`
   assumptions of `O2ResidualWeightedDivisor`, leaving only explicit rule-level jet, upper-pivot,
   and `ReducedShape` / `FlatnessCubicsZero ∧ ¬ ExcludedShape` hypotheses. No preservation of
   irreducibility over `L` is assumed.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualWeightedCube

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualJacobianRational
open IntegrableSystems.CubeType.O2ResidualWeighted
open IntegrableSystems.CubeType.O2ResidualWeightedDivisor
open IntegrableSystems.CubeType.O2ResidualHessian
open IntegrableSystems.CubeType.O2ResidualInvariant
open IntegrableSystems.CubeType.O2ResidualInvariantReduced
open IntegrableSystems.CubeType.O2ConjSInfra

noncomputable section

/-! ## 1. All-pairs rational upper maps and localization cross identities from `GenericAgree` -/

section AllPairsCross

variable {K : Type*} [Field K]

/-- Common denominator `q = A₀ A₁ A₂ A₃` of all four lower solves in `MvPolynomial (Fin 11) K`. -/
def lowDen (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 11) K :=
  lowerA (evalP R) 0 * lowerA (evalP R) 1 * lowerA (evalP R) 2 * lowerA (evalP R) 3

/-- Numerators of all four upper cubes `up_l` (`l : Fin 4`) over `lowDen R`. -/
def upNum (R : MvPolynomial (Fin 8) K) : Fin 4 → Fin 7 → MvPolynomial (Fin 11) K :=
  let q := lowDen R
  let A0 := lowerA (evalP R) 0
  let A1 := lowerA (evalP R) 1
  let A2 := lowerA (evalP R) 2
  let A3 := lowerA (evalP R) 3
  let B0 := lowerB (evalP R) 0
  let B1 := lowerB (evalP R) 1
  let B2 := lowerB (evalP R) 2
  let B3 := lowerB (evalP R) 3
  ![![q * X 1, q * X 5, q * X 6, q * X 7,
      -B0 * (A1 * A2 * A3), -B1 * (A0 * A2 * A3), -B2 * (A0 * A1 * A3)],
    ![q * X 2, q * X 5, q * X 8, q * X 9,
      -B0 * (A1 * A2 * A3), -B1 * (A0 * A2 * A3), -B3 * (A0 * A1 * A2)],
    ![q * X 3, q * X 6, q * X 8, q * X 10,
      -B0 * (A1 * A2 * A3), -B2 * (A0 * A1 * A3), -B3 * (A0 * A1 * A2)],
    ![q * X 4, q * X 7, q * X 9, q * X 10,
      -B1 * (A0 * A2 * A3), -B2 * (A0 * A1 * A3), -B3 * (A0 * A1 * A2)]]

/-- Over an infinite field, a polynomial vanishing on the complement of `{h = 0}` (`h ≠ 0`)
is identically zero. -/
private theorem eq_zero_of_eval_eq_zero_on_ne_zero [Infinite K] {n : ℕ}
    {p h : MvPolynomial (Fin n) K} (hh : h ≠ 0)
    (heval : ∀ z : Fin n → K, eval z h ≠ 0 → eval z p = 0) : p = 0 := by
  have hph : p * h = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_mul, map_zero]
    by_cases hz : eval z h = 0
    · rw [hz, mul_zero]
    · rw [heval z hz, zero_mul]
  exact (mul_eq_zero.mp hph).resolve_right hh

/-- For a multiaffine `R` with `GenericAgree (evalP R)` and `lowDen R ≠ 0`, all pairs `(l, m)`
of upper cubes satisfy the cleared cross identity in `Localization.Away (lowDen R)`. -/
theorem cross_identity_away_all [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hGA : GenericAgree (evalP R)) (hq0 : lowDen R ≠ 0) (l m : Fin 4) :
    ratLocMapHom (upNum R l) (dvd_refl (lowDen R)) (pivot7Free R) *
        ratLocMapHom (upNum R m) (dvd_refl (lowDen R)) (const7Free R) =
      ratLocMapHom (upNum R m) (dvd_refl (lowDen R)) (pivot7Free R) *
        ratLocMapHom (upNum R l) (dvd_refl (lowDen R)) (const7Free R) := by
  set Loc := Localization.Away (lowDen R)
  set lhs : Loc := ratLocMapHom (upNum R l) (dvd_refl _) (pivot7Free R) *
    ratLocMapHom (upNum R m) (dvd_refl _) (const7Free R)
  set rhs : Loc := ratLocMapHom (upNum R m) (dvd_refl _) (pivot7Free R) *
    ratLocMapHom (upNum R l) (dvd_refl _) (const7Free R)
  obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, hsurj⟩ := IsLocalization.surj (Submonoid.powers (lowDen R)) (lhs - rhs)
  have hp0 : p = 0 := by
    refine eq_zero_of_eval_eq_zero_on_ne_zero hq0 fun z hz ↦ ?_
    let evZ : Loc →+* K := IsLocalization.Away.lift (lowDen R) (isUnit_iff_ne_zero.mpr hz)
    have hevZ_alg : ∀ f : MvPolynomial (Fin 11) K, evZ (algebraMap _ Loc f) = eval z f := fun f ↦
      IsLocalization.Away.lift_eq (lowDen R) (isUnit_iff_ne_zero.mpr hz) f
    have hA_ne : ∀ ℓ : Fin 4, eval z (lowerA (evalP R) ℓ) ≠ 0 := by
      intro ℓ
      simp only [lowDen, map_mul] at hz
      fin_cases ℓ
      · exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hz))
      · exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hz))
      · exact right_ne_zero_of_mul (left_ne_zero_of_mul hz)
      · exact right_ne_zero_of_mul hz
    have hreg : ∀ ℓ : Fin 4, slope (evalP R) ((initialOfCoords z).lowerFace ℓ) ≠ 0 := fun ℓ ↦ by
      rw [← eval_lowerA (multiAffine_evalP hR) z ℓ]; exact hA_ne ℓ
    have hrat_X : ∀ (k : Fin 4) (i : Fin 7),
        evZ (ratLocMapHom (upNum R k) (dvd_refl _) (X i)) =
          eval z (upNum R k i) / eval z (lowDen R) := fun k i ↦ by
      have hmul := congrArg evZ (ratLocHom_X_mul_q (upNum R k) (dvd_refl (lowDen R)) Loc i)
      rw [map_mul, hevZ_alg, hevZ_alg] at hmul
      exact (eq_div_iff hz).mpr hmul
    have hev_rat : ∀ (k : Fin 4) (P : MvPolynomial (Fin 7) K),
        evZ (ratLocMapHom (upNum R k) (dvd_refl _) P) =
          eval (fun i ↦ eval z (upNum R k i) / eval z (lowDen R)) P := fun k P ↦ by
      have hhom : evZ.comp (ratLocMapHom (upNum R k) (dvd_refl _)) =
          (eval (fun i ↦ eval z (upNum R k i) / eval z (lowDen R)) :
            MvPolynomial (Fin 7) K →+* K) := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, eval_C]
          rw [ratLocMapHom, ratLocHom_C, hevZ_alg, eval_C]
        · intro i
          simp only [RingHom.comp_apply, eval_X]
          exact hrat_X k i
      exact RingHom.congr_fun hhom P
    have hsol : ∀ ℓ : Fin 4, -eval z (lowerB (evalP R) ℓ) / eval z (lowerA (evalP R) ℓ) =
        solve (evalP R) ((initialOfCoords z).lowerFace ℓ) := fun ℓ ↦ by
      rw [solve, eval_lowerA (multiAffine_evalP hR), eval_lowerB (multiAffine_evalP hR)]
    have hup_vec : ∀ k : Fin 4,
        (fun i : Fin 7 ↦ eval z (upNum R k i) / eval z (lowDen R)) =
          (fun i : Fin 7 ↦ (initialOfCoords z).upperFace (evalP R) k i.castSucc) := fun k ↦ by
      funext i
      have h0 := hA_ne 0; have h1 := hA_ne 1; have h2 := hA_ne 2; have h3 := hA_ne 3
      have hf0 : (initialOfCoords z).faceLower₁₂₃ = (initialOfCoords z).lowerFace 0 := rfl
      have hf1 : (initialOfCoords z).faceLower₁₂₄ = (initialOfCoords z).lowerFace 1 := rfl
      have hf2 : (initialOfCoords z).faceLower₁₃₄ = (initialOfCoords z).lowerFace 2 := rfl
      have hf3 : (initialOfCoords z).faceLower₂₃₄ = (initialOfCoords z).lowerFace 3 := rfl
      fin_cases k <;> fin_cases i <;>
        (simp [upNum, lowDen, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂,
          Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄, Initial.x₁₃₄,
          Initial.x₂₃₄, face, hf0, hf1, hf2, hf3, ← hsol];
         try simp only [initialOfCoords];
         field_simp [h0, h1, h2, h3])
    have hup_AB : ∀ k : Fin 4,
        eval (fun i : Fin 7 ↦ (initialOfCoords z).upperFace (evalP R) k i.castSucc) (pivot7Free R) =
          slope (evalP R) ((initialOfCoords z).upperFace (evalP R) k) ∧
        eval (fun i : Fin 7 ↦ (initialOfCoords z).upperFace (evalP R) k i.castSucc) (const7Free R) =
          evalP R (update ((initialOfCoords z).upperFace (evalP R) k) 7 0) := fun k ↦ by
      let uf : Fin 7 → K := fun i ↦ (initialOfCoords z).upperFace (evalP R) k i.castSucc
      have hsnoc : ∀ t : K, update ((initialOfCoords z).upperFace (evalP R) k) 7 t =
          Fin.snoc uf t := fun t ↦ by
        ext j; fin_cases j <;> simp [Fin.snoc, uf]
      have hev : ∀ t : K, evalP R (update ((initialOfCoords z).upperFace (evalP R) k) 7 t) =
          t * eval uf (pivot7Free R) + eval uf (const7Free R) := fun t ↦ by
        rw [evalP, hsnoc t]
        conv_lhs => rw [eq_X7_mul_pivot7Free_add_const7Free hR]
        have hcomp : Fin.snoc uf t ∘ Fin.castSucc = uf := by
          funext i; exact Fin.snoc_castSucc _ _ _
        have h7 : (Fin.snoc uf t : Fin 8 → K) 7 = t := by simp [Fin.snoc]
        rw [map_add, map_mul, eval_X, eval_rename, eval_rename, hcomp, h7]
      exact ⟨by rw [slope, hev 1, hev 0]; ring, by rw [hev 0]; ring⟩
    have hcr := congrArg (MvPolynomial.eval z)
      (O2ConjSInfra.crossPoly_eq_zero_of_genericAgree hR hGA l m)
    rw [crossPoly, map_sub, map_mul, map_mul, map_zero, sub_eq_zero,
      eval_upperB (multiAffine_evalP hR) z l (fun j ↦ hreg _),
      eval_upperA (multiAffine_evalP hR) z l (fun j ↦ hreg _),
      eval_upperB (multiAffine_evalP hR) z m (fun j ↦ hreg _),
      eval_upperA (multiAffine_evalP hR) z m (fun j ↦ hreg _)] at hcr
    have hdl : (∏ j, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow l j))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hreg _
    have hdm : (∏ j, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow m j))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hreg _
    have hcr' : slope (evalP R) ((initialOfCoords z).upperFace (evalP R) l) *
          evalP R (update ((initialOfCoords z).upperFace (evalP R) m) 7 0) =
        slope (evalP R) ((initialOfCoords z).upperFace (evalP R) m) *
          evalP R (update ((initialOfCoords z).upperFace (evalP R) l) 7 0) := by
      have hmul : (∏ j, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow l j))) *
          (∏ j, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow m j))) *
          (slope (evalP R) ((initialOfCoords z).upperFace (evalP R) l) *
            evalP R (update ((initialOfCoords z).upperFace (evalP R) m) 7 0) -
          slope (evalP R) ((initialOfCoords z).upperFace (evalP R) m) *
            evalP R (update ((initialOfCoords z).upperFace (evalP R) l) 7 0)) = 0 := by
        linear_combination -hcr
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hdl hdm))
    have hev_lhs : evZ (lhs - rhs) = 0 := by
      rw [map_sub, map_mul, map_mul, hev_rat, hev_rat, hev_rat, hev_rat, hup_vec, hup_vec,
        (hup_AB l).1, (hup_AB l).2, (hup_AB m).1, (hup_AB m).2, hcr', sub_self]
    have hsurj' := congrArg evZ hsurj
    rw [map_mul, hevZ_alg, hevZ_alg, hev_lhs, zero_mul] at hsurj'
    exact hsurj'.symm
  rw [hp0, map_zero] at hsurj
  have hpow : algebraMap (MvPolynomial (Fin 11) K) Loc ((lowDen R) ^ n) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero n ((map_ne_zero_iff _ (IsLocalization.injective Loc
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hq0)))).mpr hq0)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsurj).resolve_right hpow)

end AllPairsCross

/-! ## 2. Formal initial series, lower jet normal form, and actual upper inputs -/

section FormalUpperInputs

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The 10-variable source ring `S = L[s₁, s₂, s₃, s₄, e, f, g, h, i, j]`. -/
abbrev SrcPoly (L : Type*) [CommRing L] := MvPolynomial (Fin 10) L

/-- The 6-variable bilinear Hessian normal form `N(a, b, c, d)` of (35.2) in variables
`(u, v, w, E, F, H) : Fin 6`. -/
def hessianN6 (a b c d : L) : MvPolynomial (Fin 6) L :=
  C a * (X 0 - X 2) * (X 3 - X 5) + C b * (X 0 - X 2) * (X 4 - X 5) +
    C c * (X 1 - X 2) * (X 3 - X 5) + C d * (X 1 - X 2) * (X 4 - X 5)

/-- The shifted 6-variable lower residual `R_L(x, p + δ₁, p + δ₂, p + δ₃, q + δ₄, q + δ₅, q + δ₆, y₀)`
in `MvPolynomial (Fin 6) L`, capturing the constant-exit (`deg 0`), zero-gradient (`deg 1`), and
quadratic Hessian (`deg 2`) jet of `R` at `(x, p, p, p, q, q, q, y₀)`. -/
def lowerJetPoly (R : MvPolynomial (Fin 8) K) (x p q y₀ : L) : MvPolynomial (Fin 6) L :=
  aeval ![C x, C p + X 0, C p + X 1, C p + X 2, C q + X 3, C q + X 4, C q + X 5, C y₀]
    (MvPolynomial.map (algebraMap K L) R)

/-- Slot embedding of the 6 perturbed coordinates of lower face `ℓ : Fin 4` into `Fin 10`. -/
def lowerFace6 : Fin 4 → Fin 6 → Fin 10 :=
  ![![0, 1, 2, 4, 5, 7],
    ![0, 1, 3, 4, 6, 8],
    ![0, 2, 3, 5, 6, 9],
    ![1, 2, 3, 7, 8, 9]]

/-- The 11 formal initial coordinates in `PowerSeries (SrcPoly L)`: base coordinate `0` frozen at
`x`, singletons `1..4` at `p + ε s_i`, pairs `5..10` at `q + ε p_{ij}`. -/
def initSeries (x p q : L) : Fin 11 → PowerSeries (SrcPoly L) :=
  ![PowerSeries.C (C x),
    PowerSeries.C (C p) + PowerSeries.X * PowerSeries.C (X 0),
    PowerSeries.C (C p) + PowerSeries.X * PowerSeries.C (X 1),
    PowerSeries.C (C p) + PowerSeries.X * PowerSeries.C (X 2),
    PowerSeries.C (C p) + PowerSeries.X * PowerSeries.C (X 3),
    PowerSeries.C (C q) + PowerSeries.X * PowerSeries.C (X 4),
    PowerSeries.C (C q) + PowerSeries.X * PowerSeries.C (X 5),
    PowerSeries.C (C q) + PowerSeries.X * PowerSeries.C (X 6),
    PowerSeries.C (C q) + PowerSeries.X * PowerSeries.C (X 7),
    PowerSeries.C (C q) + PowerSeries.X * PowerSeries.C (X 8),
    PowerSeries.C (C q) + PowerSeries.X * PowerSeries.C (X 9)]

/-- Weights `(1, 1, 1, 1, 2, 2, 2)` on the seven translated upper coordinates. -/
def upperWeights : Fin 7 → ℕ := ![1, 1, 1, 1, 2, 2, 2]

/-- The 11-coordinate lower level point `(x; p, p, p, p; q, q, q, q, q, q)` in `L`. -/
def lowerLevel11 (x p q : L) : Fin 11 → L := ![x, p, p, p, p, q, q, q, q, q, q]

/-- The 7-coordinate lower level point `(x; p, p, p; q, q, q)` in `L`. -/
def lowerLevel7 (x p q : L) : Fin 7 → L := ![x, p, p, p, q, q, q]

/-- The 7-coordinate upper level point `(p; q, q, q; y₀, y₀, y₀)` in `L`. -/
def upperLevel7 (p q y₀ : L) : Fin 7 → L := ![p, q, q, q, y₀, y₀, y₀]

/-- The formal lower pivot `A_ℓ(initSeries x p q)` in `PowerSeries (SrcPoly L)`. -/
def lowASeries (R : MvPolynomial (Fin 8) K) (x p q : L) (ℓ : Fin 4) : PowerSeries (SrcPoly L) :=
  aeval (initSeries x p q) (lowerA (evalP R) ℓ)

/-- The formal lower constant term `B_ℓ(initSeries x p q)` in `PowerSeries (SrcPoly L)`. -/
def lowBSeries (R : MvPolynomial (Fin 8) K) (x p q : L) (ℓ : Fin 4) : PowerSeries (SrcPoly L) :=
  aeval (initSeries x p q) (lowerB (evalP R) ℓ)

/-- Lower face slot map `Fin 7 → Fin 11` matching `CubeTypeCertificates.lowerVec`. -/
def lowerFaceMap : Fin 4 → Fin 7 → Fin 11 :=
  ![![0, 1, 2, 3, 5, 6, 8],
    ![0, 1, 2, 4, 5, 7, 9],
    ![0, 1, 3, 4, 6, 7, 10],
    ![0, 2, 3, 4, 8, 9, 10]]

/-- Relates `lowerA (evalP R) ℓ` to `rename (lowerFaceMap ℓ) (pivot7Free R)`. -/
theorem lowerA_eq_rename [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (ℓ : Fin 4) :
    lowerA (evalP R) ℓ = rename (lowerFaceMap ℓ) (pivot7Free R) := by
  apply MvPolynomial.funext
  intro z
  rw [eval_lowerA (multiAffine_evalP hR) z ℓ]
  have h1 : ∀ t : K, update ((initialOfCoords z).lowerFace ℓ) 7 t =
      Fin.snoc (z ∘ lowerFaceMap ℓ) t := fun t ↦ by
    fin_cases ℓ <;> ext j <;> fin_cases j <;>
      simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, face, initialOfCoords, lowerFaceMap, Fin.snoc] <;> rfl
  have hev : ∀ t : K, evalP R (update ((initialOfCoords z).lowerFace ℓ) 7 t) =
      t * eval (z ∘ lowerFaceMap ℓ) (pivot7Free R) + eval (z ∘ lowerFaceMap ℓ) (const7Free R) :=
    fun t ↦ by
      rw [evalP, h1 t]
      conv_lhs => rw [eq_X7_mul_pivot7Free_add_const7Free hR]
      have hcomp : Fin.snoc (z ∘ lowerFaceMap ℓ) t ∘ Fin.castSucc = z ∘ lowerFaceMap ℓ := by
        funext i; exact Fin.snoc_castSucc _ _ _
      have h7 : (Fin.snoc (z ∘ lowerFaceMap ℓ) t : Fin 8 → K) 7 = t := by simp [Fin.snoc]
      rw [map_add, map_mul, eval_X, eval_rename, eval_rename, hcomp, h7]
  rw [slope, hev 1, hev 0, eval_rename]
  ring

/-- Relates `lowerB (evalP R) ℓ` to `rename (lowerFaceMap ℓ) (const7Free R)`. -/
theorem lowerB_eq_rename [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (ℓ : Fin 4) :
    lowerB (evalP R) ℓ = rename (lowerFaceMap ℓ) (const7Free R) := by
  apply MvPolynomial.funext
  intro z
  rw [eval_lowerB (multiAffine_evalP hR) z ℓ]
  have h1 : update ((initialOfCoords z).lowerFace ℓ) 7 0 =
      Fin.snoc (z ∘ lowerFaceMap ℓ) 0 := by
    fin_cases ℓ <;> ext j <;> fin_cases j <;>
      simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, face, initialOfCoords, lowerFaceMap, Fin.snoc] <;> rfl
  rw [evalP, h1]
  conv_lhs => rw [eq_X7_mul_pivot7Free_add_const7Free hR]
  have hcomp : Fin.snoc (z ∘ lowerFaceMap ℓ) (0 : K) ∘ Fin.castSucc = z ∘ lowerFaceMap ℓ := by
    funext i; exact Fin.snoc_castSucc _ _ _
  have h7 : (Fin.snoc (z ∘ lowerFaceMap ℓ) (0 : K) : Fin 8 → K) 7 = 0 := by simp [Fin.snoc]
  rw [map_add, map_mul, eval_X, eval_rename, eval_rename, hcomp, h7, zero_mul, zero_add,
    eval_rename]

/-- Evaluating `PowerSeries.constantCoeff` on `aeval (initSeries x p q) P` evaluates `P` at the
constant level point `lowerLevel11 x p q`. -/
private theorem constantCoeff_aeval_initSeries (x p q : L) (P : MvPolynomial (Fin 11) K) :
    PowerSeries.constantCoeff (aeval (initSeries x p q) P) =
      C (eval (lowerLevel11 x p q) (MvPolynomial.map (algebraMap K L) P)) := by
  have hhom : (PowerSeries.constantCoeff (R := SrcPoly L)).comp
      (aeval (initSeries x p q) : MvPolynomial (Fin 11) K →ₐ[K] PowerSeries (SrcPoly L)).toRingHom =
      (C : L →+* SrcPoly L).comp
        ((eval (lowerLevel11 x p q) : MvPolynomial (Fin 11) L →+* L).comp
          (MvPolynomial.map (algebraMap K L))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C,
        MvPolynomial.map_C, eval_C]
      rfl
    · intro i
      fin_cases i <;> simp [initSeries, lowerLevel11]
  exact RingHom.congr_fun hhom P

/-- The constant term of `lowASeries R x p q ℓ` is `C a₀` where `a₀ = pivot7Free R (lowerLevel7)`. -/
theorem constantCoeff_lowASeries [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (x p q : L) (ℓ : Fin 4) :
    PowerSeries.constantCoeff (lowASeries R x p q ℓ) =
      C (eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R))) := by
  rw [lowASeries, constantCoeff_aeval_initSeries, lowerA_eq_rename hR ℓ, map_rename, eval_rename]
  have hcomp : lowerLevel11 x p q ∘ lowerFaceMap ℓ = lowerLevel7 x p q := by
    funext i; fin_cases ℓ <;> fin_cases i <;> rfl
  rw [hcomp]

/-- When the lower pivot `a₀` is nonzero at `lowerLevel7 x p q`, every formal lower pivot
`lowASeries R x p q ℓ` is a unit in `PowerSeries (SrcPoly L)`. -/
theorem isUnit_lowASeries [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {x p q : L} (ha₀ : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0)
    (ℓ : Fin 4) :
    IsUnit (lowASeries R x p q ℓ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_lowASeries hR x p q ℓ]
  exact (isUnit_iff_ne_zero.mpr ha₀).map C

/-- When `a₀ ≠ 0`, `lowDen R ≠ 0` in `MvPolynomial (Fin 11) K`. -/
theorem lowDen_ne_zero_of_pivot_ne_zero [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {x p q : L} (ha₀ : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0) :
    lowDen R ≠ 0 := by
  intro h0
  have hunit : IsUnit (aeval (initSeries x p q) (lowDen R)) := by
    simp only [lowDen, map_mul]
    exact (((isUnit_lowASeries hR ha₀ 0).mul (isUnit_lowASeries hR ha₀ 1)).mul
      (isUnit_lowASeries hR ha₀ 2)).mul (isUnit_lowASeries hR ha₀ 3)
  rw [h0, map_zero] at hunit
  exact not_isUnit_zero hunit

/-- The actual formal lower solved value `y_ℓ = -B_ℓ / A_ℓ` in `PowerSeries (SrcPoly L)`. -/
def lowSolveSeries [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {x p q : L} (ha₀ : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0)
    (ℓ : Fin 4) : PowerSeries (SrcPoly L) :=
  -lowBSeries R x p q ℓ *
    (((isUnit_lowASeries hR ha₀ ℓ).unit⁻¹ : (PowerSeries (SrcPoly L))ˣ) : PowerSeries (SrcPoly L))

theorem lowASeries_mul_lowSolveSeries [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {x p q : L} (ha₀ : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0)
    (ℓ : Fin 4) :
    lowASeries R x p q ℓ * lowSolveSeries hR ha₀ ℓ = -lowBSeries R x p q ℓ := by
  unfold lowSolveSeries
  have hu : lowASeries R x p q ℓ *
      (((isUnit_lowASeries hR ha₀ ℓ).unit⁻¹ : (PowerSeries (SrcPoly L))ˣ) :
        PowerSeries (SrcPoly L)) = 1 :=
    (isUnit_lowASeries hR ha₀ ℓ).mul_val_inv
  calc
    lowASeries R x p q ℓ *
        (-lowBSeries R x p q ℓ *
          (((isUnit_lowASeries hR ha₀ ℓ).unit⁻¹ : (PowerSeries (SrcPoly L))ˣ) :
            PowerSeries (SrcPoly L)))
      = -lowBSeries R x p q ℓ *
          (lowASeries R x p q ℓ *
            (((isUnit_lowASeries hR ha₀ ℓ).unit⁻¹ : (PowerSeries (SrcPoly L))ˣ) :
              PowerSeries (SrcPoly L))) := by ring
    _ = -lowBSeries R x p q ℓ * 1 := by rw [hu]
    _ = -lowBSeries R x p q ℓ := mul_one _

/-- The actual translated formal upper input maps `U : Fin 4 → Fin 7 → PowerSeries (SrcPoly L)`
around `upperLevel7 p q y₀`. -/
def upperInputSeries [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {x p q : L} (ha₀ : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0)
    (y₀ : L) : Fin 4 → Fin 7 → PowerSeries (SrcPoly L) :=
  let y : Fin 4 → PowerSeries (SrcPoly L) := fun ℓ ↦ lowSolveSeries hR ha₀ ℓ - PowerSeries.C (C y₀)
  ![![PowerSeries.X * PowerSeries.C (X 0), PowerSeries.X * PowerSeries.C (X 4),
      PowerSeries.X * PowerSeries.C (X 5), PowerSeries.X * PowerSeries.C (X 6),
      y 0, y 1, y 2],
    ![PowerSeries.X * PowerSeries.C (X 1), PowerSeries.X * PowerSeries.C (X 4),
      PowerSeries.X * PowerSeries.C (X 7), PowerSeries.X * PowerSeries.C (X 8),
      y 0, y 1, y 3],
    ![PowerSeries.X * PowerSeries.C (X 2), PowerSeries.X * PowerSeries.C (X 5),
      PowerSeries.X * PowerSeries.C (X 7), PowerSeries.X * PowerSeries.C (X 9),
      y 0, y 2, y 3],
    ![PowerSeries.X * PowerSeries.C (X 3), PowerSeries.X * PowerSeries.C (X 6),
      PowerSeries.X * PowerSeries.C (X 8), PowerSeries.X * PowerSeries.C (X 9),
      y 1, y 2, y 3]]

/-! ## 3. Exact `ε`-degree extraction and `HasWeightedLead` for `upperInputSeries` -/

private theorem algebraMap_L_ps (a : L) :
    algebraMap L (PowerSeries (SrcPoly L)) a = PowerSeries.C (C a) := by
  rw [IsScalarTower.algebraMap_apply L (SrcPoly L) (PowerSeries (SrcPoly L)),
    MvPolynomial.algebraMap_eq]
  rfl

private theorem algebraMap_K_ps (c : K) :
    algebraMap K (PowerSeries (SrcPoly L)) c = PowerSeries.C (C (algebraMap K L c)) := by
  rw [IsScalarTower.algebraMap_apply K L (PowerSeries (SrcPoly L)), algebraMap_L_ps]

/-- Exact `PowerSeries.coeff k` extraction for substituting `ε · u_i` into a polynomial `F`:
it equals `aeval u (homogeneousComponent k F)`. -/
private theorem coeff_aeval_X_mul_C_eq_homogeneousComponent {n : ℕ}
    (u : Fin n → SrcPoly L) (F : MvPolynomial (Fin n) L) (k : ℕ) :
    PowerSeries.coeff k (aeval (fun i ↦ PowerSeries.X * PowerSeries.C (u i)) F) =
      aeval u (MvPolynomial.homogeneousComponent k F) := by
  induction F using MvPolynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, hf, hg]
  | monomial d c =>
    have hpow : ∀ (i : Fin n) (m : ℕ),
        (PowerSeries.X * PowerSeries.C (u i)) ^ m =
          PowerSeries.X ^ m * PowerSeries.C ((u i) ^ m) := fun i m ↦ by
      rw [mul_pow, ← map_pow]
    have hprod : (∏ i ∈ d.support, (PowerSeries.X * PowerSeries.C (u i)) ^ d i) =
        PowerSeries.X ^ (∑ i ∈ d.support, d i) *
          PowerSeries.C (∏ i ∈ d.support, (u i) ^ d i) := by
      simp_rw [hpow]
      rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum, ← map_prod]
    have hlhs : aeval (fun i ↦ PowerSeries.X * PowerSeries.C (u i)) (monomial d c) =
        PowerSeries.X ^ (∑ i ∈ d.support, d i) *
          PowerSeries.C (C c * ∏ i ∈ d.support, (u i) ^ d i) := by
      rw [aeval_monomial, Finsupp.prod, hprod, algebraMap_L_ps, map_mul]
      ring
    rw [hlhs, PowerSeries.coeff_X_pow_mul']
    have hdeg : d.degree = ∑ i ∈ d.support, d i := rfl
    by_cases hdk : (∑ i ∈ d.support, d i) = k
    · have hle : ∑ i ∈ d.support, d i ≤ k := le_of_eq hdk
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), hdk, Nat.sub_self, PowerSeries.coeff_zero_C]
      have hhom : MvPolynomial.homogeneousComponent k (monomial d c) = monomial d c := by
        ext e
        rw [coeff_homogeneousComponent, coeff_monomial]
        by_cases hde : d = e
        · subst hde; simp [hdeg, hdk]
        · split_ifs <;> simp
      rw [hhom, aeval_monomial, Finsupp.prod, algebraMap_eq]
    · have hhom0 : MvPolynomial.homogeneousComponent k (monomial d c) = 0 := by
        ext e
        rw [coeff_homogeneousComponent, coeff_monomial]
        by_cases hde : d = e
        · subst hde; simp [hdeg, hdk]
        · split_ifs <;> simp
      rw [hhom0, map_zero]
      split_ifs with hle
      · have hne : k - ∑ i ∈ d.support, d i ≠ 0 := by omega
        rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      · rfl

/-- Relates `lowBSeries ℓ + y₀ * lowASeries ℓ` directly to substituting `ε · X (lowerFace6 ℓ i)`
into `lowerJetPoly R x p q y₀`. -/
private theorem lowBSeries_add_y0_mul_lowASeries_eq [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (x p q y₀ : L) (ℓ : Fin 4) :
    lowBSeries R x p q ℓ + PowerSeries.C (C y₀) * lowASeries R x p q ℓ =
      aeval (fun i : Fin 6 ↦ PowerSeries.X * PowerSeries.C (X (lowerFace6 ℓ i)))
        (lowerJetPoly R x p q y₀) := by
  rw [lowBSeries, lowASeries, lowerB_eq_rename hR ℓ, lowerA_eq_rename hR ℓ, lowerJetPoly]
  have hL : aeval (fun i : Fin 6 ↦ PowerSeries.X * PowerSeries.C (X (lowerFace6 ℓ i)))
        (aeval ![C x, C p + X 0, C p + X 1, C p + X 2, C q + X 3, C q + X 4, C q + X 5, C y₀]
          (MvPolynomial.map (algebraMap K L) R)) =
      aeval (Fin.snoc (initSeries x p q ∘ lowerFaceMap ℓ) (PowerSeries.C (C y₀))) R := by
    let φ₁ : MvPolynomial (Fin 8) K →+* PowerSeries (SrcPoly L) :=
      (aeval (fun i : Fin 6 ↦ PowerSeries.X * PowerSeries.C (X (lowerFace6 ℓ i)))).toRingHom.comp
        ((aeval ![C x, C p + X 0, C p + X 1, C p + X 2, C q + X 3, C q + X 4, C q + X 5, C y₀]).toRingHom.comp
          (MvPolynomial.map (algebraMap K L)))
    let φ₂ : MvPolynomial (Fin 8) K →+* PowerSeries (SrcPoly L) :=
      (aeval (Fin.snoc (initSeries x p q ∘ lowerFaceMap ℓ) (PowerSeries.C (C y₀)))).toRingHom
    change φ₁ R = φ₂ R
    have hhom : φ₁ = φ₂ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [φ₁, φ₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_C, aeval_C, MvPolynomial.algebraMap_eq, algebraMap_L_ps, algebraMap_K_ps]
      · intro j
        fin_cases ℓ <;> fin_cases j <;>
          (simp [φ₁, φ₂, initSeries, lowerFaceMap, lowerFace6, Fin.snoc, map_add, aeval_X,
            algebraMap_L_ps]; try rfl)
    exact RingHom.congr_fun hhom R
  rw [hL]
  conv_rhs => rw [eq_X7_mul_pivot7Free_add_const7Free hR]
  have hcomp : Fin.snoc (initSeries x p q ∘ lowerFaceMap ℓ) (PowerSeries.C (C y₀)) ∘ Fin.castSucc =
      initSeries x p q ∘ lowerFaceMap ℓ := by
    funext i; exact Fin.snoc_castSucc _ _ _
  have h7 : (Fin.snoc (initSeries x p q ∘ lowerFaceMap ℓ) (PowerSeries.C (C y₀)) :
      Fin 8 → PowerSeries (SrcPoly L)) 7 = PowerSeries.C (C y₀) := by simp [Fin.snoc]
  rw [map_add, map_mul, aeval_X, aeval_rename, aeval_rename, aeval_rename, aeval_rename, hcomp, h7]
  ring

/-- Evaluating `hessianN6 a b c d` on `X ∘ lowerFace6 ℓ` reproduces the `ℓ`-th lower quadratic
polynomial `hessianN a b c d ...`. -/
private theorem aeval_lowerFace6_hessianN6 (a b c d : L) (ℓ : Fin 4) :
    aeval (fun i : Fin 6 ↦ (X (lowerFace6 ℓ i) : SrcPoly L)) (hessianN6 a b c d) =
      match ℓ with
      | 0 => hessianN a b c d (X 0) (X 1) (X 2) (X 4) (X 5) (X 7)
      | 1 => hessianN a b c d (X 0) (X 1) (X 3) (X 4) (X 6) (X 8)
      | 2 => hessianN a b c d (X 0) (X 2) (X 3) (X 5) (X 6) (X 9)
      | 3 => hessianN a b c d (X 1) (X 2) (X 3) (X 7) (X 8) (X 9) := by
  fin_cases ℓ <;>
    simp [hessianN6, hessianN, lowerFace6, map_add, map_sub, map_mul]

/-- **Weighted leading-term theorem (§38.2)**: if `lowerJetPoly R x p q y₀` has vanishing degree `0`
(constant exit `y₀`), vanishing degree `1` (zero lower gradient), and degree `2` equal to
`C (-a₀) * hessianN6 a b c d`, then all four actual translated upper input series
`upperInputSeries hR ha₀ y₀ l` satisfy `HasWeightedLead ![1, 1, 1, 1, 2, 2, 2] (hessianW a b c d l)`. -/
theorem hasWeightedLead_upperInputSeries [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {x p q y₀ a b c d : L}
    (ha₀ : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0)
    (hDeg0 : MvPolynomial.homogeneousComponent 0 (lowerJetPoly R x p q y₀) = 0)
    (hDeg1 : MvPolynomial.homogeneousComponent 1 (lowerJetPoly R x p q y₀) = 0)
    (hDeg2 : MvPolynomial.homogeneousComponent 2 (lowerJetPoly R x p q y₀) =
      C (-eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R))) *
        hessianN6 a b c d)
    (l : Fin 4) :
    HasWeightedLead upperWeights (hessianW a b c d l) (upperInputSeries hR ha₀ y₀ l) := by
  set a₀ := eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R))
  have hy_lead : ∀ ℓ : Fin 4,
      PowerSeries.coeff 0 (lowSolveSeries hR ha₀ ℓ - PowerSeries.C (C y₀)) = 0 ∧
      PowerSeries.coeff 1 (lowSolveSeries hR ha₀ ℓ - PowerSeries.C (C y₀)) = 0 ∧
      PowerSeries.coeff 2 (lowSolveSeries hR ha₀ ℓ - PowerSeries.C (C y₀)) =
        aeval (fun i : Fin 6 ↦ (X (lowerFace6 ℓ i) : SrcPoly L)) (hessianN6 a b c d) := fun ℓ ↦ by
    set A := lowASeries R x p q ℓ
    set Y := lowSolveSeries hR ha₀ ℓ - PowerSeries.C (C y₀)
    set Δ := lowBSeries R x p q ℓ + PowerSeries.C (C y₀) * A
    have hAY : A * Y = -Δ := by
      have hsol := lowASeries_mul_lowSolveSeries hR ha₀ ℓ
      linear_combination hsol
    have hA0 : PowerSeries.coeff 0 A = C a₀ := by
      simpa [A, a₀] using constantCoeff_lowASeries hR x p q ℓ
    have hΔ_coeff : ∀ k : ℕ, PowerSeries.coeff k Δ =
        aeval (fun i : Fin 6 ↦ (X (lowerFace6 ℓ i) : SrcPoly L))
          (MvPolynomial.homogeneousComponent k (lowerJetPoly R x p q y₀)) := fun k ↦ by
      rw [show Δ = aeval (fun i : Fin 6 ↦ PowerSeries.X * PowerSeries.C (X (lowerFace6 ℓ i)))
            (lowerJetPoly R x p q y₀) from lowBSeries_add_y0_mul_lowASeries_eq hR x p q y₀ ℓ]
      exact coeff_aeval_X_mul_C_eq_homogeneousComponent _ _ k
    have hΔ0 : PowerSeries.coeff 0 Δ = 0 := by rw [hΔ_coeff 0, hDeg0, map_zero]
    have hΔ1 : PowerSeries.coeff 1 Δ = 0 := by rw [hΔ_coeff 1, hDeg1, map_zero]
    have hΔ2 : PowerSeries.coeff 2 Δ =
        C (-a₀) * aeval (fun i : Fin 6 ↦ (X (lowerFace6 ℓ i) : SrcPoly L)) (hessianN6 a b c d) := by
      rw [hΔ_coeff 2, hDeg2, map_mul, aeval_C, algebraMap_eq]
    have hCa0 : (C a₀ : SrcPoly L) ≠ 0 := fun h0 ↦ ha₀ (C_eq_zero.mp h0)
    have hY0 : PowerSeries.coeff 0 Y = 0 := by
      have hc0 := congrArg (PowerSeries.coeff 0) hAY
      rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        hA0, map_neg, hΔ0, neg_zero] at hc0
      exact (mul_eq_zero.mp hc0).resolve_left hCa0
    have hY1 : PowerSeries.coeff 1 Y = 0 := by
      have hc1 := congrArg (PowerSeries.coeff 1) hAY
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, hA0, hY0, mul_zero, add_zero, map_neg, hΔ1, neg_zero] at hc1
      exact (mul_eq_zero.mp hc1).resolve_left hCa0
    have hY2 : PowerSeries.coeff 2 Y =
        aeval (fun i : Fin 6 ↦ (X (lowerFace6 ℓ i) : SrcPoly L)) (hessianN6 a b c d) := by
      have hc2 := congrArg (PowerSeries.coeff 2) hAY
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hA0, hY0, hY1, mul_zero, mul_zero,
        add_zero, add_zero, map_neg, hΔ2, map_neg, neg_mul, neg_neg] at hc2
      exact mul_left_cancel₀ hCa0 hc2
    exact ⟨hY0, hY1, hY2⟩
  have hlin : ∀ (v : Fin 10),
      (∀ k < 1, PowerSeries.coeff k (PowerSeries.X * PowerSeries.C (X v : SrcPoly L)) = 0) ∧
        PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C (X v : SrcPoly L)) = X v := fun v ↦ by
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · interval_cases k; simp
    · simp
  have hquad : ∀ (ℓ : Fin 4) (w : SrcPoly L),
      aeval (fun i : Fin 6 ↦ (X (lowerFace6 ℓ i) : SrcPoly L)) (hessianN6 a b c d) = w →
      (∀ k < 2, PowerSeries.coeff k (lowSolveSeries hR ha₀ ℓ - PowerSeries.C (C y₀)) = 0) ∧
        PowerSeries.coeff 2 (lowSolveSeries hR ha₀ ℓ - PowerSeries.C (C y₀)) = w := fun ℓ w hw ↦ by
    refine ⟨fun k hk ↦ ?_, hw ▸ (hy_lead ℓ).2.2⟩
    interval_cases k
    · exact (hy_lead ℓ).1
    · exact (hy_lead ℓ).2.1
  intro i
  match l, i with
  | 0, 0 => exact hlin 0
  | 0, 1 => exact hlin 4
  | 0, 2 => exact hlin 5
  | 0, 3 => exact hlin 6
  | 0, 4 =>
    simpa only [upperWeights, upperInputSeries, hessianW, Matrix.cons_val_zero, Matrix.cons_val]
      using hquad 0 _ (aeval_lowerFace6_hessianN6 a b c d 0)
  | 0, 5 =>
    simpa only [upperWeights, upperInputSeries, hessianW, Matrix.cons_val_zero, Matrix.cons_val]
      using hquad 1 _ (aeval_lowerFace6_hessianN6 a b c d 1)
  | 0, 6 =>
    simpa only [upperWeights, upperInputSeries, hessianW, Matrix.cons_val_zero, Matrix.cons_val]
      using hquad 2 _ (aeval_lowerFace6_hessianN6 a b c d 2)
  | 1, 0 => exact hlin 1
  | 1, 1 => exact hlin 4
  | 1, 2 => exact hlin 7
  | 1, 3 => exact hlin 8
  | 1, 4 =>
    simpa only [upperWeights, upperInputSeries, hessianW, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] using hquad 0 _ (aeval_lowerFace6_hessianN6 a b c d 0)
  | 1, 5 =>
    simpa only [upperWeights, upperInputSeries, hessianW, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] using hquad 1 _ (aeval_lowerFace6_hessianN6 a b c d 1)
  | 1, 6 =>
    simpa only [upperWeights, upperInputSeries, hessianW, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] using hquad 3 _ (aeval_lowerFace6_hessianN6 a b c d 3)
  | 2, 0 => exact hlin 2
  | 2, 1 => exact hlin 5
  | 2, 2 => exact hlin 7
  | 2, 3 => exact hlin 9
  | 2, 4 =>
    simpa only [upperWeights, upperInputSeries, hessianW, Matrix.cons_val_zero, Matrix.cons_val]
      using hquad 0 _ (aeval_lowerFace6_hessianN6 a b c d 0)
  | 2, 5 =>
    simpa only [upperWeights, upperInputSeries, hessianW, Matrix.cons_val_zero, Matrix.cons_val]
      using hquad 2 _ (aeval_lowerFace6_hessianN6 a b c d 2)
  | 2, 6 =>
    simpa only [upperWeights, upperInputSeries, hessianW, Matrix.cons_val_zero, Matrix.cons_val]
      using hquad 3 _ (aeval_lowerFace6_hessianN6 a b c d 3)
  | 3, 0 => exact hlin 3
  | 3, 1 => exact hlin 6
  | 3, 2 => exact hlin 8
  | 3, 3 => exact hlin 9
  | 3, 4 =>
    simpa only [upperWeights, upperInputSeries, hessianW, Matrix.cons_val_zero, Matrix.cons_val]
      using hquad 1 _ (aeval_lowerFace6_hessianN6 a b c d 1)
  | 3, 5 =>
    simpa only [upperWeights, upperInputSeries, hessianW, Matrix.cons_val_zero, Matrix.cons_val]
      using hquad 2 _ (aeval_lowerFace6_hessianN6 a b c d 2)
  | 3, 6 =>
    simpa only [upperWeights, upperInputSeries, hessianW, Matrix.cons_val_zero, Matrix.cons_val]
      using hquad 3 _ (aeval_lowerFace6_hessianN6 a b c d 3)

/-! ## 4. Exact all-pairs formal cross identities from `GenericAgree` -/

/-- **Formal GA cross identities (§38.2)**: for any multiaffine `R` with `GenericAgree (evalP R)`
and nonzero lower pivot `a₀`, the actual translated formal upper inputs `upperInputSeries` satisfy
all-pairs cleared cross identities on `coefficientShift (upperLevel7 p q y₀)` of `pivot7Free R` and
`const7Free R`. -/
theorem cross_upperInputSeries [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hGA : GenericAgree (evalP R)) {x p q : L}
    (ha₀ : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0)
    (y₀ : L) (l m : Fin 4) :
    aeval (upperInputSeries hR ha₀ y₀ l) (coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) *
        aeval (upperInputSeries hR ha₀ y₀ m) (coefficientShift (upperLevel7 p q y₀) (const7Free R)) =
      aeval (upperInputSeries hR ha₀ y₀ m) (coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) *
        aeval (upperInputSeries hR ha₀ y₀ l) (coefficientShift (upperLevel7 p q y₀) (const7Free R)) := by
  have hq0 : lowDen R ≠ 0 := lowDen_ne_zero_of_pivot_ne_zero hR ha₀
  have hunit_q : IsUnit (aeval (initSeries x p q) (lowDen R)) := by
    simp only [lowDen, map_mul]
    exact (((isUnit_lowASeries hR ha₀ 0).mul (isUnit_lowASeries hR ha₀ 1)).mul
      (isUnit_lowASeries hR ha₀ 2)).mul (isUnit_lowASeries hR ha₀ 3)
  let ψ : Localization.Away (lowDen R) →+* PowerSeries (SrcPoly L) :=
    IsLocalization.Away.lift (lowDen R) hunit_q
  have hψ_alg : ∀ f : MvPolynomial (Fin 11) K,
      ψ (algebraMap _ (Localization.Away (lowDen R)) f) = aeval (initSeries x p q) f := fun f ↦
    IsLocalization.Away.lift_eq (lowDen R) hunit_q f
  have hψ_rat : ∀ (k : Fin 4) (P : MvPolynomial (Fin 7) K),
      ψ (ratLocMapHom (upNum R k) (dvd_refl (lowDen R)) P) =
        aeval (upperInputSeries hR ha₀ y₀ k) (coefficientShift (upperLevel7 p q y₀) P) := fun k P ↦ by
    have hhom : ψ.comp (ratLocMapHom (upNum R k) (dvd_refl (lowDen R))) =
        (aeval (upperInputSeries hR ha₀ y₀ k)).toRingHom.comp
          (coefficientShift (upperLevel7 p q y₀)) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          coefficientShift, shiftHom]
        rw [ratLocMapHom, ratLocHom_C, hψ_alg, aeval_C]
        change algebraMap K (PowerSeries (SrcPoly L)) c =
          aeval (upperInputSeries hR ha₀ y₀ k)
            (aeval (fun i ↦ X i + C (upperLevel7 p q y₀ i)) (MvPolynomial.map (algebraMap K L) (C c)))
        rw [MvPolynomial.map_C, aeval_C, MvPolynomial.algebraMap_eq, aeval_C,
          algebraMap_K_ps, algebraMap_L_ps]
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          coefficientShift, shiftHom]
        have hmul := congrArg ψ (ratLocHom_X_mul_q (upNum R k) (dvd_refl (lowDen R))
          (Localization.Away (lowDen R)) i)
        rw [map_mul, hψ_alg, hψ_alg] at hmul
        apply hunit_q.mul_right_cancel
        change ψ (ratLocHom (upNum R k) (dvd_refl (lowDen R)) (Localization.Away (lowDen R)) (X i)) *
          aeval (initSeries x p q) (lowDen R) =
          aeval (upperInputSeries hR ha₀ y₀ k)
            (aeval (fun i ↦ X i + C (upperLevel7 p q y₀ i)) (MvPolynomial.map (algebraMap K L) (X i))) *
          aeval (initSeries x p q) (lowDen R)
        rw [hmul, MvPolynomial.map_X, aeval_X, map_add, aeval_X, aeval_C, algebraMap_L_ps]
        have hA0 := lowASeries_mul_lowSolveSeries hR ha₀ 0
        have hA1 := lowASeries_mul_lowSolveSeries hR ha₀ 1
        have hA2 := lowASeries_mul_lowSolveSeries hR ha₀ 2
        have hA3 := lowASeries_mul_lowSolveSeries hR ha₀ 3
        have hlin_eq : ∀ (u : PowerSeries (SrcPoly L)) (c : L),
            aeval (initSeries x p q) (lowDen R) * (PowerSeries.C (C c) + u) =
              (u + PowerSeries.C (C c)) * aeval (initSeries x p q) (lowDen R) := fun u c ↦ by ring
        have hsol0 : -lowBSeries R x p q 0 * (lowASeries R x p q 1 * lowASeries R x p q 2 * lowASeries R x p q 3) =
            (lowSolveSeries hR ha₀ 0 - PowerSeries.C (C y₀) + PowerSeries.C (C y₀)) *
              (lowASeries R x p q 0 * lowASeries R x p q 1 * lowASeries R x p q 2 * lowASeries R x p q 3) := by
          linear_combination -(lowASeries R x p q 1 * lowASeries R x p q 2 * lowASeries R x p q 3) * hA0
        have hsol1 : -lowBSeries R x p q 1 * (lowASeries R x p q 0 * lowASeries R x p q 2 * lowASeries R x p q 3) =
            (lowSolveSeries hR ha₀ 1 - PowerSeries.C (C y₀) + PowerSeries.C (C y₀)) *
              (lowASeries R x p q 0 * lowASeries R x p q 1 * lowASeries R x p q 2 * lowASeries R x p q 3) := by
          linear_combination -(lowASeries R x p q 0 * lowASeries R x p q 2 * lowASeries R x p q 3) * hA1
        have hsol2 : -lowBSeries R x p q 2 * (lowASeries R x p q 0 * lowASeries R x p q 1 * lowASeries R x p q 3) =
            (lowSolveSeries hR ha₀ 2 - PowerSeries.C (C y₀) + PowerSeries.C (C y₀)) *
              (lowASeries R x p q 0 * lowASeries R x p q 1 * lowASeries R x p q 2 * lowASeries R x p q 3) := by
          linear_combination -(lowASeries R x p q 0 * lowASeries R x p q 1 * lowASeries R x p q 3) * hA2
        have hsol3 : -lowBSeries R x p q 3 * (lowASeries R x p q 0 * lowASeries R x p q 1 * lowASeries R x p q 2) =
            (lowSolveSeries hR ha₀ 3 - PowerSeries.C (C y₀) + PowerSeries.C (C y₀)) *
              (lowASeries R x p q 0 * lowASeries R x p q 1 * lowASeries R x p q 2 * lowASeries R x p q 3) := by
          linear_combination -(lowASeries R x p q 0 * lowASeries R x p q 1 * lowASeries R x p q 2) * hA3
        match k, i with
        | 0, 0 => simpa only [upNum, upperInputSeries, upperLevel7, initSeries, map_mul, aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one] using hlin_eq _ p
        | 0, 1 => simpa only [upNum, upperInputSeries, upperLevel7, initSeries, map_mul, aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hlin_eq _ q
        | 0, 2 => simpa only [upNum, upperInputSeries, upperLevel7, initSeries, map_mul, aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hlin_eq _ q
        | 0, 3 => simpa only [upNum, upperInputSeries, upperLevel7, initSeries, map_mul, aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hlin_eq _ q
        | 0, 4 => simpa only [upNum, lowDen, upperInputSeries, upperLevel7, lowASeries, lowBSeries,
            map_mul, map_neg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hsol0
        | 0, 5 => simpa only [upNum, lowDen, upperInputSeries, upperLevel7, lowASeries, lowBSeries,
            map_mul, map_neg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hsol1
        | 0, 6 => simpa only [upNum, lowDen, upperInputSeries, upperLevel7, lowASeries, lowBSeries,
            map_mul, map_neg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hsol2
        | 1, 0 => simpa only [upNum, upperInputSeries, upperLevel7, initSeries, map_mul, aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hlin_eq _ p
        | 1, 1 => simpa only [upNum, upperInputSeries, upperLevel7, initSeries, map_mul, aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hlin_eq _ q
        | 1, 2 => simpa only [upNum, upperInputSeries, upperLevel7, initSeries, map_mul, aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hlin_eq _ q
        | 1, 3 => simpa only [upNum, upperInputSeries, upperLevel7, initSeries, map_mul, aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hlin_eq _ q
        | 1, 4 => simpa only [upNum, lowDen, upperInputSeries, upperLevel7, lowASeries, lowBSeries,
            map_mul, map_neg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hsol0
        | 1, 5 => simpa only [upNum, lowDen, upperInputSeries, upperLevel7, lowASeries, lowBSeries,
            map_mul, map_neg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hsol1
        | 1, 6 => simpa only [upNum, lowDen, upperInputSeries, upperLevel7, lowASeries, lowBSeries,
            map_mul, map_neg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hsol3
        | 2, 0 => simpa only [upNum, upperInputSeries, upperLevel7, initSeries, map_mul, aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hlin_eq _ p
        | 2, 1 => simpa only [upNum, upperInputSeries, upperLevel7, initSeries, map_mul, aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hlin_eq _ q
        | 2, 2 => simpa only [upNum, upperInputSeries, upperLevel7, initSeries, map_mul, aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hlin_eq _ q
        | 2, 3 => simpa only [upNum, upperInputSeries, upperLevel7, initSeries, map_mul, aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hlin_eq _ q
        | 2, 4 => simpa only [upNum, lowDen, upperInputSeries, upperLevel7, lowASeries, lowBSeries,
            map_mul, map_neg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hsol0
        | 2, 5 => simpa only [upNum, lowDen, upperInputSeries, upperLevel7, lowASeries, lowBSeries,
            map_mul, map_neg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hsol2
        | 2, 6 => simpa only [upNum, lowDen, upperInputSeries, upperLevel7, lowASeries, lowBSeries,
            map_mul, map_neg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hsol3
        | 3, 0 => simpa only [upNum, upperInputSeries, upperLevel7, initSeries, map_mul, aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hlin_eq _ p
        | 3, 1 => simpa only [upNum, upperInputSeries, upperLevel7, initSeries, map_mul, aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hlin_eq _ q
        | 3, 2 => simpa only [upNum, upperInputSeries, upperLevel7, initSeries, map_mul, aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hlin_eq _ q
        | 3, 3 => simpa only [upNum, upperInputSeries, upperLevel7, initSeries, map_mul, aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hlin_eq _ q
        | 3, 4 => simpa only [upNum, lowDen, upperInputSeries, upperLevel7, lowASeries, lowBSeries,
            map_mul, map_neg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hsol1
        | 3, 5 => simpa only [upNum, lowDen, upperInputSeries, upperLevel7, lowASeries, lowBSeries,
            map_mul, map_neg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hsol2
        | 3, 6 => simpa only [upNum, lowDen, upperInputSeries, upperLevel7, lowASeries, lowBSeries,
            map_mul, map_neg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hsol3
    exact RingHom.congr_fun hhom P
  have hcr := congrArg ψ (cross_identity_away_all hR hGA hq0 l m)
  simpa only [map_mul, hψ_rat] using hcr

/-! ## 5. Conditional rule-level exclusion theorems (§38.2) -/

/-- **Conditional rule-level exclusion (§38.2, normalized quadratic jet)**:
an irreducible multiaffine cube rule `R` with `7 ∈ R.vars` and `GenericAgree (evalP R)` cannot
admit a constant-exit zero-gradient datum `(x, p, q, y₀)` in any characteristic-zero field
extension `L` of `K` with nonzero lower pivot, vanishing upper pivot, and reduced-shape quadratic
Hessian `N(a, b, c, d)`. -/
theorem false_of_constantExit_zeroGrad_reducedShape [CharZero K] [CharZero L]
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hIrr : Irreducible R)
    (h7 : (7 : Fin 8) ∈ R.vars) (hGA : GenericAgree (evalP R))
    {x p q y₀ a b c d : L}
    (ha₀ : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0)
    (hUpZero : eval (upperLevel7 p q y₀) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) = 0)
    (hDeg0 : MvPolynomial.homogeneousComponent 0 (lowerJetPoly R x p q y₀) = 0)
    (hDeg1 : MvPolynomial.homogeneousComponent 1 (lowerJetPoly R x p q y₀) = 0)
    (hDeg2 : MvPolynomial.homogeneousComponent 2 (lowerJetPoly R x p q y₀) =
      C (-eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R))) *
        hessianN6 a b c d)
    (hRed : ReducedShape a b c d) : False := by
  have hzero : MvPolynomial.eval (0 : Fin 7 → L)
      (coefficientShift (upperLevel7 p q y₀) (pivot7Free R)) = 0 := by
    have hhom : (MvPolynomial.eval (0 : Fin 7 → L)).comp (coefficientShift (upperLevel7 p q y₀)) =
        (MvPolynomial.eval (upperLevel7 p q y₀)).comp (MvPolynomial.map (algebraMap K L)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [coefficientShift, shiftHom]
      · intro i; simp [coefficientShift, shiftHom]
    rw [← RingHom.comp_apply, hhom, RingHom.comp_apply]
    exact hUpZero
  exact false_of_coefficientShift_weighted_pivot hR hIrr h7 (upperLevel7 p q y₀)
    (hasWeightedLead_upperInputSeries hR ha₀ hDeg0 hDeg1 hDeg2)
    (hessianW_dominant_of_reducedShape hRed)
    (hessianW_commonRatInvariantRigidFrac_of_reducedShape hRed)
    hzero (cross_upperInputSeries hR hGA ha₀ y₀)

/-- Helper: scaling `(a, b, c, d)` by a nonzero scalar preserves `ReducedShape`. -/
theorem reducedShape_mul {μ a b c d : L} (hμ : μ ≠ 0) (h : ReducedShape a b c d) :
    ReducedShape (μ * a) (μ * b) (μ * c) (μ * d) := by
  rcases h with
    ⟨hb, ha, hc, hbd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨hb, ha, hc, hd⟩ | ⟨hb, ha, hc, hd⟩
  · exact Or.inl ⟨mul_ne_zero hμ hb, by rw [ha]; ring, by rw [hc],
      by rw [← mul_add]; exact mul_ne_zero hμ hbd⟩
  · exact Or.inr (Or.inl ⟨mul_ne_zero hμ ha, by simp [hb], by simp [hc], by rw [hd]; ring⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨mul_ne_zero hμ ha, by simp [hb], by rw [hc]; ring, by rw [hd]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨mul_ne_zero hμ hb, by simp [ha], by rw [hc], by rw [hd]; ring⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨mul_ne_zero hμ hb, by rw [ha]; ring, by simp [hc], by rw [hd]; ring⟩)))

/-- **Conditional rule-level exclusion (§38.2, unscaled quadratic jet)**:
same as `false_of_constantExit_zeroGrad_reducedShape`, taking the unnormalized quadratic jet
`homogeneousComponent 2 (lowerJetPoly R x p q y₀) = hessianN6 a b c d` directly (the nonzero
lower-pivot normalization `-a₀⁻¹` is absorbed automatically). -/
theorem false_of_constantExit_zeroGrad_hessianN6_reducedShape [CharZero K] [CharZero L]
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hIrr : Irreducible R)
    (h7 : (7 : Fin 8) ∈ R.vars) (hGA : GenericAgree (evalP R))
    {x p q y₀ a b c d : L}
    (ha₀ : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0)
    (hUpZero : eval (upperLevel7 p q y₀) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) = 0)
    (hDeg0 : MvPolynomial.homogeneousComponent 0 (lowerJetPoly R x p q y₀) = 0)
    (hDeg1 : MvPolynomial.homogeneousComponent 1 (lowerJetPoly R x p q y₀) = 0)
    (hDeg2 : MvPolynomial.homogeneousComponent 2 (lowerJetPoly R x p q y₀) = hessianN6 a b c d)
    (hRed : ReducedShape a b c d) : False := by
  set a₀ := eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R))
  set μ := (-a₀)⁻¹
  have hμ : μ ≠ 0 := inv_ne_zero (neg_ne_zero.mpr ha₀)
  have hDeg2' : MvPolynomial.homogeneousComponent 2 (lowerJetPoly R x p q y₀) =
      C (-a₀) * hessianN6 (μ * a) (μ * b) (μ * c) (μ * d) := by
    rw [hDeg2]
    unfold hessianN6
    simp only [map_mul]
    have hmul : C (-a₀) * C μ = (1 : MvPolynomial (Fin 6) L) := by
      rw [← map_mul, mul_inv_cancel₀ (neg_ne_zero.mpr ha₀), map_one]
    linear_combination -(C a * (X 0 - X 2) * (X 3 - X 5) + C b * (X 0 - X 2) * (X 4 - X 5) +
      C c * (X 1 - X 2) * (X 3 - X 5) + C d * (X 1 - X 2) * (X 4 - X 5)) * hmul
  exact false_of_constantExit_zeroGrad_reducedShape hR hIrr h7 hGA ha₀ hUpZero hDeg0 hDeg1 hDeg2'
    (reducedShape_mul hμ hRed)

/-- **Conditional rule-level exclusion under `FlatnessCubicsZero ∧ ¬ ExcludedShape`**:
combines `excluded_or_reduced_of_cubics` with `false_of_constantExit_zeroGrad_hessianN6_reducedShape`,
keeping the rule-level factor exclusion `¬ ExcludedShape a b c d` explicit. -/
theorem false_of_constantExit_zeroGrad_flatnessCubicsZero [CharZero K] [CharZero L]
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hIrr : Irreducible R)
    (h7 : (7 : Fin 8) ∈ R.vars) (hGA : GenericAgree (evalP R))
    {x p q y₀ a b c d : L}
    (ha₀ : eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0)
    (hUpZero : eval (upperLevel7 p q y₀) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) = 0)
    (hDeg0 : MvPolynomial.homogeneousComponent 0 (lowerJetPoly R x p q y₀) = 0)
    (hDeg1 : MvPolynomial.homogeneousComponent 1 (lowerJetPoly R x p q y₀) = 0)
    (hDeg2 : MvPolynomial.homogeneousComponent 2 (lowerJetPoly R x p q y₀) = hessianN6 a b c d)
    (hcub : FlatnessCubicsZero a b c d) (hnex : ¬ ExcludedShape a b c d) : False :=
  false_of_constantExit_zeroGrad_hessianN6_reducedShape hR hIrr h7 hGA ha₀ hUpZero hDeg0 hDeg1
    hDeg2 ((excluded_or_reduced_of_cubics hcub).resolve_left hnex)

end FormalUpperInputs

end

end IntegrableSystems.CubeType.O2ResidualWeightedCube
