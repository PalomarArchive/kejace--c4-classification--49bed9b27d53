module

public import IntegrableSystems.Classification.O2Direct.FourCubeRat
public import IntegrableSystems.Classification.O2Direct.MobiusOneForm

/-!
# Direct classification of uniform first-order type (`ρ₁ = 0`, Theorem `(T0)`)

Direct, purely algebraic proof of Theorem `(T0)` from `docs/literature-search/o2-global-strategy-fable-2026-11-25.md` §6,
with ZERO dependency on the jet tower (`CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`) and ZERO analytic machinery (`log`, `exp`, ODEs).

Main theorem:
* `irrClass_of_zeroFirstOrderType`: over an algebraically closed field `K` of characteristic `0`,
  every irreducible, full-support, multi-affine GA cube rule `P` of uniform first-order type
  (`ZeroFirstOrderType P`, i.e., `ρ₁(P) = 0`) lies in `IrrClass P` — specifically, it is a common
  Möbius image of a rank-one/essential affine rule, one of the 7 agreeing quartic binomials, or
  `∏ X_v - κ`.

Sanity checks (converse direction):
* `zeroFirstOrderType_u0AffPoly`: every nondegenerate affine rule has `ZeroFirstOrderType`.
* `zeroFirstOrderType_compBinom`: every GA complementary binomial (`prodPoly` and the 7 quartic
  binomials) has `ZeroFirstOrderType`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial
open O2MainConditional O2SepLevelTwist O2ListLevelTwist MixedTwistedPole O2Thm5Statement
open FirstOrderStarCycle HomRedFactor ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-! ## Definition of uniform first-order type `(T0)` -/

/-- **Uniform first-order type (`ρ₁(P) = 0`)**: on the generic 4-cube solution, the 8×16 gradient
matrix of `P` lies in a single gauge orbit `(K(x)^×)⁸ × (K(x)^×)¹⁶ · G⁰` of a constant matrix
`G⁰ : Fin 8 → Fin 8 → K`. -/
def ZeroFirstOrderType (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ (lam : Fin 8 → RatF (Fin 11) K) (mu : Fin 16 → RatF (Fin 11) K) (G0 : Fin 8 → Fin 8 → K),
    ∀ c s, gradP P c s = lam c * mu (cubeVertex c s) * algebraMap K (RatF (Fin 11) K) (G0 c s)

/-! ## Algebraic helpers for univariate rational functions and Möbius pullbacks -/

/-- Lift a univariate polynomial `f ∈ K[T]` to `MvPolynomial (Fin 8) K` at slot `s`. -/
def liftPoly8 (s : Fin 8) (f : Polynomial K) : MvPolynomial (Fin 8) K :=
  Polynomial.aeval (X s : MvPolynomial (Fin 8) K) f

/-- Lift a univariate polynomial `f ∈ K[T]` to `MvPolynomial (Fin 11) K` at coordinate `u`. -/
def liftPoly11 (u : Fin 11) (f : Polynomial K) : MvPolynomial (Fin 11) K :=
  Polynomial.aeval (X u : MvPolynomial (Fin 11) K) f

/-- Extract a univariate polynomial from `p : MvPolynomial σ K` whose variables lie in `{u}`. -/
def extractPoly {σ : Type*} [DecidableEq σ] (u : σ) (p : MvPolynomial σ K) : Polynomial K :=
  MvPolynomial.aeval (fun v ↦ if v = u then Polynomial.X else 0) p

private theorem lift_extractPoly {σ : Type*} [DecidableEq σ] (u : σ) {p : MvPolynomial σ K}
    (hp : p.vars ⊆ {u}) :
    Polynomial.aeval (X u : MvPolynomial σ K) (extractPoly u p) = p := by
  classical
  have hmem : p ∈ supported K (↑({u} : Finset σ) : Set σ) := mem_supported.mpr (by exact_mod_cast hp)
  rw [supported_eq_adjoin_X] at hmem
  refine Algebra.adjoin_induction
    (p := fun q _ ↦ Polynomial.aeval (X u : MvPolynomial σ K) (extractPoly u q) = q)
    ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨v, hv, rfl⟩
    have hvu : v = u := by simpa using hv
    subst hvu
    simp [extractPoly]
  · intro r; simp [extractPoly, MvPolynomial.algebraMap_eq]
  · intro a b _ _ ha hb
    rw [extractPoly, map_add, map_add, ← extractPoly, ← extractPoly, ha, hb]
  · intro a b _ _ ha hb
    rw [extractPoly, map_mul, map_mul, ← extractPoly, ← extractPoly, ha, hb]

private theorem extractPoly_ne_zero {σ : Type*} [DecidableEq σ] (u : σ) {p : MvPolynomial σ K}
    (hp0 : p ≠ 0) (hp : p.vars ⊆ {u}) : extractPoly u p ≠ 0 := fun h0 ↦
  hp0 (by rw [← lift_extractPoly u hp, h0, map_zero])

/-- A rational function `f ∈ RatF (Fin 11) K` with `pderivFrac w f = 0` for all `w ≠ u` is a
univariate rational function `p(X u) / q(X u)` with `p, q : Polynomial K`, `q ≠ 0` (and `p ≠ 0`
if `f ≠ 0`). -/
private theorem exists_univar_of_pderivFrac_eq_zero [CharZero K] (u : Fin 11)
    {f : RatF (Fin 11) K} (hf0 : f ≠ 0) (hf : ∀ w : Fin 11, w ≠ u → pderivFrac w f = 0) :
    ∃ p q : Polynomial K, p ≠ 0 ∧ q ≠ 0 ∧
      f = Polynomial.aeval (toRat (X u)) p / Polynomial.aeval (toRat (X u)) q := by
  obtain ⟨pn, qn, hqn0, -, hpnv, hqnv, hfeq⟩ :=
    exists_vars_subset_of_pderivFrac_eq_zero (S := {u}) (f := f) (fun w hw ↦
      hf w (by simpa using hw))
  have hpn0 : pn ≠ 0 := fun h0 ↦ hf0 (by rw [hfeq, h0, toRat_zero, zero_div])
  refine ⟨extractPoly u pn, extractPoly u qn, extractPoly_ne_zero u hpn0 hpnv,
    extractPoly_ne_zero u hqn0 hqnv, ?_⟩
  have hlift : ∀ r : MvPolynomial (Fin 11) K, r.vars ⊆ {u} →
      Polynomial.aeval (toRat (X u)) (extractPoly u r) = toRat r := fun r hr ↦ by
    have hcomp : Polynomial.aeval (toRat (X u)) (extractPoly u r) =
        toRat (Polynomial.aeval (X u : MvPolynomial (Fin 11) K) (extractPoly u r)) := by
      induction (extractPoly u r) using Polynomial.induction_on' with
      | add a b ha hb => simp [map_add, ha, hb]
      | monomial n a =>
        simp [Polynomial.aeval_monomial, toRat, MvPolynomial.algebraMap_eq,
          IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (RatF (Fin 11) K)]
    rw [hcomp, lift_extractPoly u hr]
  rw [hlift pn hpnv, hlift qn hqnv, hfeq]

/-- Over an algebraically closed field, a nonzero univariate polynomial `f ∈ K[T]` does not vanish
at a nonconstant element `x ∈ RatF (Fin 11) K`. -/
private theorem poly_aeval_ne_zero_of_nonconst [IsAlgClosed K] {f : Polynomial K} (hf : f ≠ 0)
    {x : RatF (Fin 11) K} {u : Fin 11} (hx : pderivFrac u x ≠ 0) :
    Polynomial.aeval x f ≠ 0 := by
  have hsplit := (IsAlgClosed.splits f).eq_prod_roots
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  intro h0
  rw [hsplit, map_mul, Polynomial.aeval_C, map_multiset_prod] at h0
  have halg : algebraMap K (RatF (Fin 11) K) f.leadingCoeff ≠ 0 := by
    intro hc
    have : f.leadingCoeff = 0 := (algebraMap K (RatF (Fin 11) K)).injective (by rw [hc, map_zero])
    exact hlc this
  have hprod0 := (mul_eq_zero.mp h0).resolve_left halg
  rw [Multiset.prod_eq_zero_iff] at hprod0
  obtain ⟨q, hqm, hq0⟩ := Multiset.mem_map.mp hprod0
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hqm
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hq0
  apply hx
  rw [hq0]
  exact pderivFrac_C u r

/-- Field-valued evaluation of `mobPullPoly D g f` at `x ∈ F` when `c * x + d ≠ 0`. -/
private theorem aeval_mobPullPoly_field {F : Type*} [Field F] [Algebra K F]
    {D : ℕ} {f : Polynomial K} (hD : f.natDegree ≤ D) (g : K × K × K × K) {x : F}
    (hden : algebraMap K F g.2.2.1 * x + algebraMap K F g.2.2.2 ≠ 0) :
    Polynomial.aeval x (mobPullPoly D g f) =
      (algebraMap K F g.2.2.1 * x + algebraMap K F g.2.2.2) ^ D *
        Polynomial.aeval ((algebraMap K F g.1 * x + algebraMap K F g.2.1) /
          (algebraMap K F g.2.2.1 * x + algebraMap K F g.2.2.2)) f := by
  conv_rhs => rw [Polynomial.as_sum_range' f (D + 1) (Nat.lt_succ_of_le hD)]
  rw [mobPullPoly, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [map_mul, map_pow, map_add, Polynomial.aeval_C, Polynomial.aeval_X,
    Polynomial.aeval_monomial, div_pow]
  have hp : (algebraMap K F g.2.2.1 * x + algebraMap K F g.2.2.2) ^ D =
      (algebraMap K F g.2.2.1 * x + algebraMap K F g.2.2.2) ^ i *
        (algebraMap K F g.2.2.1 * x + algebraMap K F g.2.2.2) ^ (D - i) := by
    rw [← pow_add, Nat.add_sub_of_le hiD]
  have hpi : (algebraMap K F g.2.2.1 * x + algebraMap K F g.2.2.2) ^ i ≠ 0 := pow_ne_zero i hden
  rw [hp]
  calc algebraMap K F (f.coeff i) * (algebraMap K F g.1 * x + algebraMap K F g.2.1) ^ i *
        (algebraMap K F g.2.2.1 * x + algebraMap K F g.2.2.2) ^ (D - i)
      = algebraMap K F (f.coeff i) *
          ((algebraMap K F g.1 * x + algebraMap K F g.2.1) ^ i /
            (algebraMap K F g.2.2.1 * x + algebraMap K F g.2.2.2) ^ i *
            (algebraMap K F g.2.2.1 * x + algebraMap K F g.2.2.2) ^ i) *
          (algebraMap K F g.2.2.1 * x + algebraMap K F g.2.2.2) ^ (D - i) := by
        rw [div_mul_cancel₀ _ hpi]
    _ = (algebraMap K F g.2.2.1 * x + algebraMap K F g.2.2.2) ^ i *
          (algebraMap K F g.2.2.1 * x + algebraMap K F g.2.2.2) ^ (D - i) *
          (algebraMap K F (f.coeff i) *
            ((algebraMap K F g.1 * x + algebraMap K F g.2.1) ^ i /
              (algebraMap K F g.2.2.1 * x + algebraMap K F g.2.2.2) ^ i)) := by ring

/-- `aeval` of `cubePull P (fun _ ↦ g)` over any `K`-algebra field `F`. -/
private theorem aeval_cubePull_const_field {F : Type*} [Field F] [Algebra K F]
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (g : K × K × K × K) (x : Fin 8 → F)
    (hden : ∀ k, algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2 ≠ 0) :
    aeval x (cubePull P (fun _ ↦ g)) =
      (∏ k : Fin 8, (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2)) *
        aeval (fun k ↦ (algebraMap K F g.1 * x k + algebraMap K F g.2.1) /
          (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2)) P := by
  classical
  conv_rhs => rw [← cubePull_id hMA]
  simp only [cubePull, map_sum, map_mul, map_prod, map_add, aeval_C, aeval_X, map_one, map_zero,
    one_mul, add_zero, zero_mul, zero_add, Finset.prod_const_one, mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.prod_mul_prod_compl S (fun k : Fin 8 ↦ algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2)]
  have hS : (∏ k ∈ S, (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2)) *
      (∏ k ∈ S, (algebraMap K F g.1 * x k + algebraMap K F g.2.1) /
        (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2)) =
      ∏ k ∈ S, (algebraMap K F g.1 * x k + algebraMap K F g.2.1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    exact mul_div_cancel₀ _ (hden k)
  calc algebraMap K F (P.coeff (Multiaffine.squarefreeExponent S)) *
        (∏ k ∈ S, (algebraMap K F g.1 * x k + algebraMap K F g.2.1)) *
        (∏ k ∈ Sᶜ, (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2))
      = algebraMap K F (P.coeff (Multiaffine.squarefreeExponent S)) *
          ((∏ k ∈ S, (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2)) *
            (∏ k ∈ S, (algebraMap K F g.1 * x k + algebraMap K F g.2.1) /
              (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2))) *
          (∏ k ∈ Sᶜ, (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2)) := by rw [hS]
    _ = (∏ k ∈ S, (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2)) *
          (∏ k ∈ Sᶜ, (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2)) *
          (algebraMap K F (P.coeff (Multiaffine.squarefreeExponent S)) *
            (∏ k ∈ S, (algebraMap K F g.1 * x k + algebraMap K F g.2.1) /
              (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2))) := by ring

/-- Partial derivative transformation of `cubePull P (fun _ ↦ g)` on `{cubePull P g = 0}`:
if `aeval x (cubePull P g) = 0`, then
`aeval x (pderiv s (cubePull P g)) = (∏ k, (c x_k + d)) * (gdet g / (c x_s + d)²) * aeval y (pderiv s P)`. -/
private theorem aeval_pderiv_cubePull_of_zero {F : Type*} [Field F] [Algebra K F]
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (g : K × K × K × K) (x : Fin 8 → F)
    (hden : ∀ k, algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2 ≠ 0)
    (hzero : aeval x (cubePull P (fun _ ↦ g)) = 0) (s : Fin 8) :
    aeval x (pderiv s (cubePull P (fun _ ↦ g))) =
      (∏ k : Fin 8, (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2)) *
        (algebraMap K F (gdet g) / (algebraMap K F g.2.2.1 * x s + algebraMap K F g.2.2.2) ^ 2) *
        aeval (fun k ↦ (algebraMap K F g.1 * x k + algebraMap K F g.2.1) /
          (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2)) (pderiv s P) := by
  classical
  let y : Fin 8 → F := fun k ↦
    (algebraMap K F g.1 * x k + algebraMap K F g.2.1) /
      (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2)
  have hP := eq_pderiv_mul_X_add_of_deg_le_one (hMA s)
  -- Pull back `pderiv s P` and `evalVarZero s P` on the remaining 7 slots `univ.erase s`.
  let As : MvPolynomial (Fin 8) K := facePull (Finset.univ.erase s) (fun _ ↦ g) (pderiv s P)
  let Bs : MvPolynomial (Fin 8) K := facePull (Finset.univ.erase s) (fun _ ↦ g) (evalVarZero s P)
  have hA_sub : (pderiv s P).vars ⊆ Finset.univ.erase s := fun v hv ↦
    Finset.mem_erase.mpr ⟨fun h ↦ notMem_vars_pderiv_of_deg_le_one (hMA s) (h ▸ hv), mem_univ v⟩
  have hB_sub : (evalVarZero s P).vars ⊆ Finset.univ.erase s := fun v hv ↦
    Finset.mem_erase.mpr ⟨fun h ↦ notMem_vars_evalVarZero s P (h ▸ hv), mem_univ v⟩
  have hA_MA : PolyMA (pderiv s P) := fun v ↦ (degreeOf_pderiv_le_self s v P).trans (hMA v)
  have hB_MA : PolyMA (evalVarZero s P) := fun v ↦ by
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    rw [mem_support_iff, coeff_evalVarZero] at hm
    split_ifs at hm with hms
    · exact (degreeOf_eq_sup v P ▸
        Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v) (mem_support_iff.mpr hm)).trans (hMA v)
    · exact absurd rfl hm
  have hcp_split : cubePull P (fun _ ↦ g) =
      As * (C g.1 * X s + C g.2.1) + Bs * (C g.2.2.1 * X s + C g.2.2.2) := by
    have hadd : ∀ Q₁ Q₂ : MvPolynomial (Fin 8) K,
        cubePull (Q₁ + Q₂) (fun _ ↦ g) = cubePull Q₁ (fun _ ↦ g) + cubePull Q₂ (fun _ ↦ g) := by
      intro Q₁ Q₂; simp only [cubePull, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    have hmul1 : cubePull (pderiv s P * X s) (fun _ ↦ g) = As * (C g.1 * X s + C g.2.1) := by
      have hm := cubePull_mul_of_disjoint hA_MA
        (fun v ↦ by simp only [degreeOf_X]; split_ifs <;> omega : PolyMA (X s : MvPolynomial (Fin 8) K))
        hA_sub (by simp [vars_X] : (X s : MvPolynomial (Fin 8) K).vars ⊆ {s})
        (by simp) (fun _ ↦ g)
      have hun : Finset.univ.erase s ∪ {s} = Finset.univ := by ext v; by_cases hv : v = s <;> simp [hv]
      have hfpX : facePull {s} (fun _ ↦ g) (X s : MvPolynomial (Fin 8) K) = C g.1 * X s + C g.2.1 := by
        simp [facePull, Multiaffine.squarefreeExponent, MvPolynomial.coeff_X]
        have hne : (0 : Fin 8 →₀ ℕ) ≠ Finsupp.single s 1 :=
          (Finsupp.single_ne_zero.mpr one_ne_zero).symm
        have h0 : Finsupp.indicator (∅ : Finset (Fin 8)) (fun (_ : Fin 8) _ ↦ (1 : ℕ)) = 0 := by ext; simp
        have h1 : Finsupp.indicator {s} (fun _ _ ↦ (1 : ℕ)) = Finsupp.single s 1 := by
          ext v; by_cases hv : v = s <;> simp [hv]
        have hps : ({s} : Finset (Fin 8)).powerset = {∅, {s}} := by
          ext t; simp [Finset.subset_singleton_iff]
        rw [hps, Finset.sum_pair (by simp : (∅ : Finset (Fin 8)) ≠ {s}),
          h0, h1, ite_eq_right hne.symm, ite_eq_left rfl]; simp
      rw [hun, Finset.compl_univ, Finset.prod_empty, mul_one, hfpX] at hm
      exact hm
    have hmul2 : cubePull (evalVarZero s P) (fun _ ↦ g) = Bs * (C g.2.2.1 * X s + C g.2.2.2) := by
      have hm := cubePull_mul_of_disjoint hB_MA (fun _ ↦ by simp : PolyMA (1 : MvPolynomial (Fin 8) K))
        hB_sub (by simp : (1 : MvPolynomial (Fin 8) K).vars ⊆ ∅) (by simp) (fun _ ↦ g)
      have hcompl : (Finset.univ.erase s)ᶜ = {s} := by ext v; simp
      have hfp1 : facePull ∅ (fun _ ↦ g) (1 : MvPolynomial (Fin 8) K) = 1 := by
        simp [facePull, Multiaffine.squarefreeExponent, coeff_one]; ext; simp
      rw [mul_one, Finset.union_empty, hcompl, Finset.prod_singleton, hfp1, mul_one] at hm
      exact hm
    conv_lhs => rw [hP]
    rw [hadd, hmul1, hmul2]
  have hAs_not : s ∉ As.vars := fun h ↦ (Finset.mem_erase.mp (vars_facePull_subset _ _ _ h)).1 rfl
  have hBs_not : s ∉ Bs.vars := fun h ↦ (Finset.mem_erase.mp (vars_facePull_subset _ _ _ h)).1 rfl
  have hdp : pderiv s (cubePull P (fun _ ↦ g)) = C g.1 * As + C g.2.2.1 * Bs := by
    rw [hcp_split]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_eq_zero_of_notMem_vars hAs_not,
      pderiv_eq_zero_of_notMem_vars hBs_not, pderiv_C, pderiv_X, Pi.single_apply,
      ↓reduceIte, mul_one, mul_zero, add_zero]
    ring
  -- Evaluate `As` and `Bs` at `x`: `aeval x As = (∏_{k ≠ s} (c x_k + d)) * aeval y (pderiv s P)`!
  have haeval_fp : ∀ (Q : MvPolynomial (Fin 8) K), PolyMA Q → Q.vars ⊆ Finset.univ.erase s →
      aeval x (facePull (Finset.univ.erase s) (fun _ ↦ g) Q) =
        (∏ k ∈ Finset.univ.erase s, (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2)) *
          aeval y Q := by
    intro Q hQMA hQsub
    have hmul := cubePull_mul_of_disjoint hQMA (fun _ ↦ by simp : PolyMA (1 : MvPolynomial (Fin 8) K))
      hQsub (by simp : (1 : MvPolynomial (Fin 8) K).vars ⊆ ∅) (by simp) (fun _ ↦ g)
    have hcompl : (Finset.univ.erase s)ᶜ = {s} := by ext v; simp
    have hfp1 : facePull ∅ (fun _ ↦ g) (1 : MvPolynomial (Fin 8) K) = 1 := by
      simp [facePull, Multiaffine.squarefreeExponent, coeff_one]; ext; simp
    rw [mul_one, Finset.union_empty, hcompl, Finset.prod_singleton, hfp1, mul_one] at hmul
    have hev := congrArg (aeval x) hmul
    rw [aeval_cubePull_const_field hQMA g x hden, map_mul] at hev
    have hprod_split : ∏ k : Fin 8, (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2) =
        (algebraMap K F g.2.2.1 * x s + algebraMap K F g.2.2.2) *
          ∏ k ∈ Finset.univ.erase s, (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2) :=
      (Finset.mul_prod_erase Finset.univ _ (mem_univ s)).symm
    rw [hprod_split] at hev
    simp only [map_add, map_mul, aeval_C, aeval_X] at hev
    apply mul_right_cancel₀ (hden s)
    linear_combination hev.symm
  have hAe : aeval x As =
      (∏ k ∈ Finset.univ.erase s, (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2)) *
        aeval y (pderiv s P) := haeval_fp (pderiv s P) hA_MA hA_sub
  have hBe : aeval x Bs =
      (∏ k ∈ Finset.univ.erase s, (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2)) *
        aeval y (evalVarZero s P) := haeval_fp (evalVarZero s P) hB_MA hB_sub
  have hyP0 : aeval y P = 0 := by
    rw [aeval_cubePull_const_field hMA g x hden] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hden k)
  have hy_rel : aeval y (evalVarZero s P) = -y s * aeval y (pderiv s P) := by
    have h1 := hyP0
    rw [hP, map_add, map_mul, aeval_X] at h1
    linear_combination h1
  have hprod_split : ∏ k : Fin 8, (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2) =
      (algebraMap K F g.2.2.1 * x s + algebraMap K F g.2.2.2) *
        ∏ k ∈ Finset.univ.erase s, (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2) :=
    (Finset.mul_prod_erase Finset.univ _ (mem_univ s)).symm
  rw [hdp, map_add, map_mul, map_mul, aeval_C, aeval_C, hAe, hBe, hy_rel, hprod_split]
  simp only [y, gdet, map_sub, map_mul]
  have hds := hden s
  field_simp; ring

/-! ## Step 1–2: Variable elimination and 2-face separation on `ℓ = 0` -/

/-- `gradP P ℓ s` on lower cube `ℓ` is killed by `pderivFrac u` for every `u` not in lower face `ℓ`. -/
private theorem pderivFrac_gradP_lower_eq_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hreg : regPoly (evalP P) ≠ 0) (ℓ : Fin 4) (s : Fin 8) (u : Fin 11)
    (hu : ∀ t : Fin 8, t ≠ 7 → faceMap ℓ t ≠ u) :
    pderivFrac u (gradP P ⟨ℓ.val, by omega⟩ s) = 0 := by
  have huA : u ∉ (lowerA (evalP P) ℓ).vars := by
    rw [lowerA_eq_rename hMA ℓ]
    intro hmem
    obtain ⟨t, ht, htu⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
    exact hu t (fun h ↦ notMem_vars_pderiv_of_deg_le_one (hMA 7) (h ▸ ht)) htu
  have huB : u ∉ (lowerB (evalP P) ℓ).vars := by
    rw [lowerB_eq_rename hMA ℓ]
    intro hmem
    obtain ⟨t, ht, htu⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
    exact hu t (fun h ↦ notMem_vars_evalVarZero 7 P (h ▸ ht)) htu
  by_cases hs : s = 7
  · subst hs
    rw [gradP_lower_seven hMA ℓ, pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars huA, toRat_zero]
  · rw [gradP_lower_ne_seven hMA hreg ℓ hs, pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat,
      pderiv_eq_zero_of_notMem_vars huA]
    have huW : u ∉ (lowerW (evalP P) (faceMap ℓ s) ℓ).vars := by
      unfold lowerW
      intro hmem
      rcases Finset.mem_union.mp (vars_sub_subset _ hmem) with h1 | h2
      · rcases Finset.mem_union.mp (vars_mul _ _ h1) with ha | hb
        · exact huA ha
        · exact huB (vars_pderiv_subset _ _ hb)
      · rcases Finset.mem_union.mp (vars_mul _ _ h2) with ha | hb
        · exact huB ha
        · exact huA (vars_pderiv_subset _ _ hb)
    rw [pderiv_eq_zero_of_notMem_vars huW]; simp

/-- Separating a 2-face square `(a, b, c, d)` of vertex multipliers. -/
private theorem sep_square [CharZero K] {a b c d : Fin 11}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {ma mb mc md : RatF (Fin 11) K} (hma : ma ≠ 0) (hmb : mb ≠ 0) (hmc : mc ≠ 0) (hmd : md ≠ 0)
    (h_ab : ∀ u, u ≠ a → u ≠ b → pderivFrac u (ma / mb) = 0)
    (h_ac : ∀ u, u ≠ a → u ≠ c → pderivFrac u (ma / mc) = 0)
    (h_bd : ∀ u, u ≠ b → u ≠ d → pderivFrac u (mb / md) = 0)
    (h_cd : ∀ u, u ≠ c → u ≠ d → pderivFrac u (mc / md) = 0) :
    ∃ fa fb fc fd : RatF (Fin 11) K, fa ≠ 0 ∧ fb ≠ 0 ∧ fc ≠ 0 ∧ fd ≠ 0 ∧
      (∀ u, u ≠ a → pderivFrac u fa = 0) ∧ (∀ u, u ≠ b → pderivFrac u fb = 0) ∧
      (∀ u, u ≠ c → pderivFrac u fc = 0) ∧ (∀ u, u ≠ d → pderivFrac u fd = 0) ∧
      ma / mb = fa / fb ∧ ma / mc = fa / fc ∧ ma / md = fa / fd := by
  have hrat_a : pderivFrac a ((ma / mb) / (ma / mc)) = 0 := by
    have heq : (ma / mb) / (ma / mc) = (mc / md) / (mb / md) := by field_simp
    rw [heq, pderivFrac_div, h_cd a hac had, h_bd a hab had]; simp
  obtain ⟨A, B, hA0, hB0, hAv, hBv, hab_eq⟩ :=
    exists_sep_mul_of_ratio hab hac hbc (div_ne_zero hma hmb) (div_ne_zero hma hmc) h_ab h_ac hrat_a
  -- `ma / mc = A * C` with `C` depending only on `{c}`:
  set C' : RatF (Fin 11) K := (ma / mc) / A
  have hC0 : C' ≠ 0 := div_ne_zero (div_ne_zero hma hmc) hA0
  have hCv : ∀ u, u ≠ c → pderivFrac u C' = 0 := by
    intro u huc
    by_cases hua : u = a
    · subst hua
      have heq : C' = B / ((ma / mb) / (ma / mc)) := by
        simp only [C']; rw [hab_eq]; field_simp
      rw [heq, pderivFrac_div, hBv u hab, hrat_a]; simp
    · rw [show C' = (ma / mc) / A from rfl, pderivFrac_div, h_ac u hua huc, hAv u hua]; simp
  have hac_eq : ma / mc = A * C' := by simp only [C']; field_simp
  -- Separate `mb / md` via `(mb / md) / (mc / md) = C' / B` (independent of `d`):
  have hrat_d : pderivFrac d ((mb / md) / (mc / md)) = 0 := by
    have heq : (mb / md) / (mc / md) = C' / B := by
      have : (ma / mc) / (ma / mb) = C' / B := by rw [hab_eq, hac_eq]; field_simp
      rw [← this]; field_simp
    rw [heq, pderivFrac_div, hCv d hcd.symm, hBv d hbd.symm]; simp
  obtain ⟨D', B', hD0, hB'0, hDv, hB'v, hbd_eq⟩ :=
    exists_sep_mul_of_ratio hbd.symm hcd.symm hbc (div_ne_zero hmb hmd) (div_ne_zero hmc hmd)
      (fun u h1 h2 ↦ h_bd u h2 h1) (fun u h1 h2 ↦ h_cd u h2 h1) hrat_d
  -- Check `B * B'` is independent of ALL variables (it equals `C' * (mc/md)/D'` which has `∂_b = 0`):
  set K_const : RatF (Fin 11) K := B * B'
  have hK0 : K_const ≠ 0 := mul_ne_zero hB0 hB'0
  have hKv : ∀ u, u ≠ d → pderivFrac u (K_const * D') = 0 := by
    intro u hud
    have hK_all : ∀ w, pderivFrac w K_const = 0 := by
      intro w
      by_cases hwb : w = b
      · subst hwb
        have heq : K_const = C' * ((mc / md) / D') := by
          have h1 : (mb / md) / (mc / md) = C' / B := by
            have : (ma / mc) / (ma / mb) = C' / B := by rw [hab_eq, hac_eq]; field_simp
            rw [← this]; field_simp
          rw [hbd_eq] at h1
          simp only [K_const]; field_simp at h1 ⊢; linear_combination h1
        rw [heq, pderivFrac_mul, hCv w hbc, pderivFrac_div, h_cd w hbc hbd, hDv w hbd]; simp
      · simp only [K_const, pderivFrac_mul, hBv w hwb, hB'v w hwb]; simp
    rw [pderivFrac_mul, hK_all u, hDv u hud]; simp
  refine ⟨A, B⁻¹, C'⁻¹, (K_const * D')⁻¹, hA0, inv_ne_zero hB0, inv_ne_zero hC0,
    inv_ne_zero (mul_ne_zero hK0 hD0), hAv,
    fun u hu ↦ by rw [inv_eq_one_div, pderivFrac_div, pderivFrac_one, hBv u hu]; simp,
    fun u hu ↦ by rw [inv_eq_one_div, pderivFrac_div, pderivFrac_one, hCv u hu]; simp,
    fun u hu ↦ by rw [inv_eq_one_div, pderivFrac_div, pderivFrac_one, hKv u hu]; simp,
    ?_, ?_, ?_⟩
  · rw [hab_eq, div_inv_eq_mul]
  · rw [hac_eq, div_inv_eq_mul]
  · rw [div_inv_eq_mul]
    calc ma / md = (ma / mb) * (mb / md) := by field_simp
      _ = (A * B) * (D' * B') := by rw [hab_eq, hbd_eq]
      _ = A * (K_const * D') := by simp only [K_const]; ring

/-- Helper: ratio of two univariate rational functions on independent variables forces each to be
a constant multiple of the other. -/
private theorem sep_univar_eq [CharZero K] {u v : Fin 11} (huv : u ≠ v)
    {p₁ q₁ p₂ q₂ r₁ s₁ r₂ s₂ : Polynomial K}
    (hp₁ : p₁ ≠ 0) (hq₁ : q₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hr₁ : r₁ ≠ 0) (hs₁ : s₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hs₂ : s₂ ≠ 0)
    {k : K} (hk : k ≠ 0)
    (heq : (Polynomial.aeval (toRat (X u)) p₁ / Polynomial.aeval (toRat (X u)) q₁) /
           (Polynomial.aeval (toRat (X v)) p₂ / Polynomial.aeval (toRat (X v)) q₂) =
           algebraMap K (RatF (Fin 11) K) k *
           ((Polynomial.aeval (toRat (X u)) r₁ / Polynomial.aeval (toRat (X u)) s₁) /
            (Polynomial.aeval (toRat (X v)) r₂ / Polynomial.aeval (toRat (X v)) s₂))) :
    (∃ c₁ : K, c₁ ≠ 0 ∧ p₁ * s₁ = Polynomial.C c₁ * (r₁ * q₁)) ∧
    (∃ c₂ : K, c₂ ≠ 0 ∧ p₂ * s₂ = Polynomial.C c₂ * (r₂ * q₂)) := by
  classical
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have haev_ne : ∀ (w : Fin 11) (f : Polynomial K), f ≠ 0 →
      Polynomial.aeval (toRat (X w : MvPolynomial (Fin 11) K)) f ≠ 0 := by
    intro w f hf h0
    have hlift_w : ∀ g : Polynomial K,
        Polynomial.aeval (toRat (X w : MvPolynomial (Fin 11) K)) g =
          toRat (Polynomial.aeval (X w : MvPolynomial (Fin 11) K) g) := by
      intro g
      induction g using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, toRat_add, ha, hb]
      | monomial n a =>
        simp [Polynomial.aeval_monomial, toRat, MvPolynomial.algebraMap_eq,
          IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (RatF (Fin 11) K)]
    have h1 : toRat (Polynomial.aeval (X w : MvPolynomial (Fin 11) K) f) = 0 := by
      rwa [← hlift_w f]
    have h2 : Polynomial.aeval (X w : MvPolynomial (Fin 11) K) f = 0 :=
      toRat_injective (by rw [h1, toRat_zero])
    have h3 : f = 0 := by
      have := congrArg (MvPolynomial.aeval (fun i : Fin 11 ↦ if i = w then (Polynomial.X : Polynomial K) else 0)) h2
      rw [map_zero] at this
      have hid : ∀ g : Polynomial K,
          MvPolynomial.aeval (fun i : Fin 11 ↦ if i = w then (Polynomial.X : Polynomial K) else 0)
            (Polynomial.aeval (X w : MvPolynomial (Fin 11) K) g) = g := by
        intro g
        induction g using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | monomial n a =>
          simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Polynomial.C_mul_X_pow_eq_monomial]
      rwa [hid f] at this
    exact hf h3
  have ha1 := haev_ne u p₁ hp₁; have ha2 := haev_ne u q₁ hq₁
  have hb1 := haev_ne v p₂ hp₂; have hb2 := haev_ne v q₂ hq₂
  have hc1 := haev_ne u r₁ hr₁; have hc2 := haev_ne u s₁ hs₁
  have hd1 := haev_ne v r₂ hr₂; have hd2 := haev_ne v s₂ hs₂
  -- Clear denominators into a polynomial identity in `MvPolynomial (Fin 11) K`.
  have hrat_cross :
      (Polynomial.aeval (toRat (X u : MvPolynomial (Fin 11) K)) (p₁ * s₁)) *
        (Polynomial.aeval (toRat (X v : MvPolynomial (Fin 11) K)) (r₂ * q₂)) =
      algebraMap K (RatF (Fin 11) K) k *
        ((Polynomial.aeval (toRat (X u : MvPolynomial (Fin 11) K)) (r₁ * q₁)) *
          (Polynomial.aeval (toRat (X v : MvPolynomial (Fin 11) K)) (p₂ * s₂))) := by
    simp only [map_mul]
    field_simp at heq ⊢
    linear_combination heq
  have hlift_rat : ∀ (w : Fin 11) (f : Polynomial K),
      Polynomial.aeval (toRat (X w : MvPolynomial (Fin 11) K)) f =
        toRat (Polynomial.aeval (X w : MvPolynomial (Fin 11) K) f) := by
    intro w f
    induction f using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial n a =>
      simp [Polynomial.aeval_monomial, toRat, MvPolynomial.algebraMap_eq,
        IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (RatF (Fin 11) K)]
  have hpoly : Polynomial.aeval (X u : MvPolynomial (Fin 11) K) (p₁ * s₁) *
      Polynomial.aeval (X v : MvPolynomial (Fin 11) K) (r₂ * q₂) =
      C k * (Polynomial.aeval (X u : MvPolynomial (Fin 11) K) (r₁ * q₁) *
        Polynomial.aeval (X v : MvPolynomial (Fin 11) K) (p₂ * s₂)) := by
    apply toRat_injective
    simp only [toRat_mul, ← hlift_rat]
    exact hrat_cross
  have hval_eval : ∀ (w : Fin 11) (f : Polynomial K) (pt : Fin 11 → K),
      MvPolynomial.eval pt (Polynomial.aeval (X w : MvPolynomial (Fin 11) K) f) = f.eval (pt w) := by
    intro w f pt
    induction f using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, Polynomial.eval_add, ha, hb]
    | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]
  have hr2q2_ne : r₂ * q₂ ≠ 0 := mul_ne_zero hr₂ hq₂
  have hp2s2_ne : p₂ * s₂ ≠ 0 := mul_ne_zero hp₂ hs₂
  have hr1q1_ne : r₁ * q₁ ≠ 0 := mul_ne_zero hr₁ hq₁
  have hp1s1_ne : p₁ * s₁ ≠ 0 := mul_ne_zero hp₁ hs₁
  -- Pick `t_v ∈ K` where `(r₂ * q₂)(t_v) ≠ 0` and `(p₂ * s₂)(t_v) ≠ 0`.
  obtain ⟨tv, htv⟩ := Infinite.exists_notMem_finset ((r₂ * q₂).roots.toFinset ∪ (p₂ * s₂).roots.toFinset)
  have htv1 : (r₂ * q₂).eval tv ≠ 0 := fun h ↦
    htv (mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr2q2_ne).mpr h)))
  have htv2 : (p₂ * s₂).eval tv ≠ 0 := fun h ↦
    htv (mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp2s2_ne).mpr h)))
  -- Pick `t_u ∈ K` where `(r₁ * q₁)(t_u) ≠ 0` and `(p₁ * s₁)(t_u) ≠ 0`.
  obtain ⟨tu, htu⟩ := Infinite.exists_notMem_finset ((r₁ * q₁).roots.toFinset ∪ (p₁ * s₁).roots.toFinset)
  have htu1 : (r₁ * q₁).eval tu ≠ 0 := fun h ↦
    htu (mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr1q1_ne).mpr h)))
  have htu2 : (p₁ * s₁).eval tu ≠ 0 := fun h ↦
    htu (mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp1s1_ne).mpr h)))
  refine ⟨⟨k * (p₂ * s₂).eval tv / (r₂ * q₂).eval tv,
      div_ne_zero (mul_ne_zero hk htv2) htv1, ?_⟩,
    ⟨(p₁ * s₁).eval tu / (k * (r₁ * q₁).eval tu),
      div_ne_zero htu2 (mul_ne_zero hk htu1), ?_⟩⟩
  · apply Polynomial.funext; intro t
    have hpt := congrArg (MvPolynomial.eval (update (fun _ ↦ tv) u t)) hpoly
    simp only [map_mul, eval_C, hval_eval, update_self, update_of_ne huv.symm] at hpt
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    have htv1' : r₂.eval tv * q₂.eval tv ≠ 0 := by rwa [← Polynomial.eval_mul]
    rw [div_mul_eq_mul_div, eq_div_iff htv1']
    linear_combination hpt
  · apply Polynomial.funext; intro t
    have hpt := congrArg (MvPolynomial.eval (update (fun _ ↦ tu) v t)) hpoly
    simp only [map_mul, eval_C, hval_eval, update_self, update_of_ne huv] at hpt
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    have htu1' : r₁.eval tu * q₁.eval tu ≠ 0 := by rwa [← Polynomial.eval_mul]
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hk htu1')]
    linear_combination -hpt

/-! ## Step 3: Unifying all 8 slots to a single rational 1-form `(p/q) dt` -/

set_option maxHeartbeats 800000 in
/-- From `ZeroFirstOrderType P`, obtain a single pair of nonzero univariate polynomials `p, q ∈ K[T]`
and nonzero constants `c : Fin 8 → K` (`c 0 = 1`) such that for all `s : Fin 8`,
`P ∣ liftPoly8 s q * liftPoly8 0 p * pderiv s P - C (c s) * liftPoly8 s p * liftPoly8 0 q * pderiv 0 P`. -/
private theorem exists_common_oneForm_of_zeroFirstOrderType [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    (hT0 : ZeroFirstOrderType P) :
    ∃ (p q : Polynomial K) (c : Fin 8 → K), p ≠ 0 ∧ q ≠ 0 ∧ c 0 = 1 ∧ (∀ s, c s ≠ 0) ∧
      ∀ s : Fin 8, P ∣ liftPoly8 s q * liftPoly8 0 p * pderiv s P -
        C (c s) * liftPoly8 s p * liftPoly8 0 q * pderiv 0 P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  obtain ⟨lam, mu, G0, hgrad⟩ := hT0
  have hgrad_ne : ∀ c s, gradP P c s ≠ 0 := gradP_ne_zero hirr hMA hvars hGA
  have hlam_ne : ∀ c, lam c ≠ 0 := fun c h0 ↦
    hgrad_ne c 0 (by rw [hgrad c 0, h0, zero_mul, zero_mul])
  have hG0_ne : ∀ c s, G0 c s ≠ 0 := fun c s h0 ↦
    hgrad_ne c s (by rw [hgrad c s, h0, map_zero, mul_zero])
  have hmu_ne : ∀ v : Fin 16, mu v ≠ 0 := by
    intro v
    -- Every vertex `v : Fin 16` appears on at least one cube `c` at some slot `s`.
    have hex : ∃ c s : Fin 8, cubeVertex c s = v := by
      fin_cases v
      · exact ⟨0, 0, rfl⟩
      · exact ⟨0, 1, rfl⟩
      · exact ⟨0, 2, rfl⟩
      · exact ⟨0, 3, rfl⟩
      · exact ⟨1, 3, rfl⟩
      · exact ⟨0, 4, rfl⟩
      · exact ⟨0, 5, rfl⟩
      · exact ⟨1, 5, rfl⟩
      · exact ⟨0, 6, rfl⟩
      · exact ⟨1, 6, rfl⟩
      · exact ⟨2, 6, rfl⟩
      · exact ⟨0, 7, rfl⟩
      · exact ⟨1, 7, rfl⟩
      · exact ⟨2, 7, rfl⟩
      · exact ⟨3, 7, rfl⟩
      · exact ⟨4, 7, rfl⟩
    obtain ⟨c, s, rfl⟩ := hex
    intro h0
    exact hgrad_ne c s (by rw [hgrad c s, h0, mul_zero, zero_mul])
  -- Helper: ratio of two `mu`s lying in the same cube `c`.
  have hmu_ratio : ∀ (c s₁ s₂ : Fin 8),
      mu (cubeVertex c s₁) / mu (cubeVertex c s₂) =
        algebraMap K (RatF (Fin 11) K) (G0 c s₂ / G0 c s₁) * (gradP P c s₁ / gradP P c s₂) := by
    intro c s₁ s₂
    rw [hgrad c s₁, hgrad c s₂, map_div₀]
    have hl := hlam_ne c
    have hg1 : algebraMap K (RatF (Fin 11) K) (G0 c s₁) ≠ 0 :=
      (map_ne_zero _).mpr (hG0_ne c s₁)
    have hg2 : algebraMap K (RatF (Fin 11) K) (G0 c s₂) ≠ 0 :=
      (map_ne_zero _).mpr (hG0_ne c s₂)
    have hm2 := hmu_ne (cubeVertex c s₂)
    field_simp
  -- Lower-cube elimination helper: if `v₁, v₂` are in lower cube `ℓ`, then `pderivFrac u (mu v₁ / mu v₂) = 0`
  -- for every `u` not in lower face `ℓ`.
  have hlow_kill : ∀ (ℓ : Fin 4) (s₁ s₂ : Fin 8) (v₁ v₂ : Fin 16) (u : Fin 11),
      cubeVertex ⟨ℓ.val, by omega⟩ s₁ = v₁ → cubeVertex ⟨ℓ.val, by omega⟩ s₂ = v₂ →
      (∀ t : Fin 8, t ≠ 7 → faceMap ℓ t ≠ u) →
      pderivFrac u (mu v₁ / mu v₂) = 0 := by
    rintro ℓ s₁ s₂ v₁ v₂ u rfl rfl hu
    rw [hmu_ratio ⟨ℓ.val, by omega⟩ s₁ s₂, pderivFrac_mul, pderivFrac_div,
      show pderivFrac u (algebraMap K (RatF (Fin 11) K) _) = 0 from pderivFrac_C u _,
      pderivFrac_gradP_lower_eq_zero hMA hreg ℓ s₁ u hu,
      pderivFrac_gradP_lower_eq_zero hMA hreg ℓ s₂ u hu]
    simp
  -- Upper-cube elimination helper: if `v₁, v₂` are in upper cube `i`, and `pderivFrac` at all 3
  -- pivot coords of `i` kills `mu v₁ / mu v₂`, then `pderivFrac u` kills it for any `u` not in `upperRaw i`.
  have hup_kill : ∀ (i : Fin 4) (s₁ s₂ : Fin 8) (v₁ v₂ : Fin 16) (u : Fin 11),
      cubeVertex ⟨4 + i.val, by omega⟩ s₁ = v₁ → cubeVertex ⟨4 + i.val, by omega⟩ s₂ = v₂ →
      (∀ r : Fin 4, upperRaw i r ≠ u) →
      (∀ k : Fin 3, upperPivotCoord i k ≠ u) →
      (∀ k : Fin 3, pderivFrac (upperPivotCoord i k) (mu v₁ / mu v₂) = 0) →
      pderivFrac u (mu v₁ / mu v₂) = 0 := by
    rintro i s₁ s₂ v₁ v₂ u rfl rfl hu_raw hu_piv hpiv
    rw [← upperCubeKillDeriv_eq_pderivFrac P i u hpiv,
      hmu_ratio ⟨4 + i.val, by omega⟩ s₁ s₂, upperCubeKillDeriv_mul,
      upperCubeKillDeriv_C, zero_mul, zero_add,
      upperCubeKillDeriv_div P i u (hgrad_ne ⟨4 + i.val, by omega⟩ s₂)]
    have hgk : ∀ s : Fin 8, upperCubeKillDeriv P i u (gradP P ⟨4 + i.val, by omega⟩ s) = 0 := fun s ↦ by
      rw [gradP, upperCubeKillDeriv_aeval]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [upperCubeKillDeriv_cubeRestrict hirr hMA hvars hGA i u hu_raw hu_piv t, mul_zero]
    rw [hgk s₁, hgk s₂]; simp
  -- Establish 2-variable dependence for the 9 lower edges of `ℓ = 0`:
  have h01 : ∀ u : Fin 11, u ≠ 0 → u ≠ 1 → pderivFrac u (mu 0 / mu 1) = 0 := fun u h0 h1 ↦ by
    fin_cases u
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact hlow_kill 2 0 1 0 1 2 rfl rfl (by decide)
    · exact hlow_kill 1 0 1 0 1 3 rfl rfl (by decide)
    · exact hlow_kill 0 0 1 0 1 4 rfl rfl (by decide)
    · exact hlow_kill 2 0 1 0 1 5 rfl rfl (by decide)
    · exact hlow_kill 1 0 1 0 1 6 rfl rfl (by decide)
    · exact hlow_kill 0 0 1 0 1 7 rfl rfl (by decide)
    · exact hlow_kill 1 0 1 0 1 8 rfl rfl (by decide)
    · exact hlow_kill 0 0 1 0 1 9 rfl rfl (by decide)
    · exact hlow_kill 0 0 1 0 1 10 rfl rfl (by decide)
  have h02 : ∀ u : Fin 11, u ≠ 0 → u ≠ 2 → pderivFrac u (mu 0 / mu 2) = 0 := fun u h0 h2 ↦ by
    fin_cases u
    · exact absurd rfl h0
    · exact hlow_kill 3 0 1 0 2 1 rfl rfl (by decide)
    · exact absurd rfl h2
    · exact hlow_kill 1 0 2 0 2 3 rfl rfl (by decide)
    · exact hlow_kill 0 0 2 0 2 4 rfl rfl (by decide)
    · exact hlow_kill 3 0 1 0 2 5 rfl rfl (by decide)
    · exact hlow_kill 1 0 2 0 2 6 rfl rfl (by decide)
    · exact hlow_kill 0 0 2 0 2 7 rfl rfl (by decide)
    · exact hlow_kill 1 0 2 0 2 8 rfl rfl (by decide)
    · exact hlow_kill 0 0 2 0 2 9 rfl rfl (by decide)
    · exact hlow_kill 0 0 2 0 2 10 rfl rfl (by decide)
  have h03 : ∀ u : Fin 11, u ≠ 0 → u ≠ 3 → pderivFrac u (mu 0 / mu 3) = 0 := fun u h0 h3 ↦ by
    fin_cases u
    · exact absurd rfl h0
    · exact hlow_kill 3 0 2 0 3 1 rfl rfl (by decide)
    · exact hlow_kill 2 0 2 0 3 2 rfl rfl (by decide)
    · exact absurd rfl h3
    · exact hlow_kill 0 0 3 0 3 4 rfl rfl (by decide)
    · exact hlow_kill 2 0 2 0 3 5 rfl rfl (by decide)
    · exact hlow_kill 3 0 2 0 3 6 rfl rfl (by decide)
    · exact hlow_kill 0 0 3 0 3 7 rfl rfl (by decide)
    · exact hlow_kill 2 0 2 0 3 8 rfl rfl (by decide)
    · exact hlow_kill 0 0 3 0 3 9 rfl rfl (by decide)
    · exact hlow_kill 0 0 3 0 3 10 rfl rfl (by decide)
  have h15_low : ∀ u : Fin 11, u ≠ 0 → u ≠ 1 → u ≠ 2 → u ≠ 5 → pderivFrac u (mu 1 / mu 5) = 0 := by
    intro u h0 h1 h2 h5
    fin_cases u
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact hlow_kill 1 1 4 1 5 3 rfl rfl (by decide)
    · exact hlow_kill 0 1 4 1 5 4 rfl rfl (by decide)
    · exact absurd rfl h5
    · exact hlow_kill 1 1 4 1 5 6 rfl rfl (by decide)
    · exact hlow_kill 0 1 4 1 5 7 rfl rfl (by decide)
    · exact hlow_kill 1 1 4 1 5 8 rfl rfl (by decide)
    · exact hlow_kill 0 1 4 1 5 9 rfl rfl (by decide)
    · exact hlow_kill 0 1 4 1 5 10 rfl rfl (by decide)
  have h15 : ∀ u : Fin 11, u ≠ 1 → u ≠ 5 → pderivFrac u (mu 1 / mu 5) = 0 := fun u h1 h5 ↦ by
    by_cases h0 : u = 0
    · subst h0
      exact hup_kill 0 0 1 1 5 0 rfl rfl (by decide) (by decide)
        (fun k ↦ by fin_cases k <;> exact h15_low _ (by decide) (by decide) (by decide) (by decide))
    · by_cases h2 : u = 2
      · subst h2
        exact hup_kill 0 0 1 1 5 2 rfl rfl (by decide) (by decide)
          (fun k ↦ by fin_cases k <;> exact h15_low _ (by decide) (by decide) (by decide) (by decide))
      · exact h15_low u h0 h1 h2 h5
  have h25_low : ∀ u : Fin 11, u ≠ 0 → u ≠ 1 → u ≠ 2 → u ≠ 5 → pderivFrac u (mu 2 / mu 5) = 0 := by
    intro u h0 h1 h2 h5
    fin_cases u
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact hlow_kill 1 2 4 2 5 3 rfl rfl (by decide)
    · exact hlow_kill 0 2 4 2 5 4 rfl rfl (by decide)
    · exact absurd rfl h5
    · exact hlow_kill 1 2 4 2 5 6 rfl rfl (by decide)
    · exact hlow_kill 0 2 4 2 5 7 rfl rfl (by decide)
    · exact hlow_kill 1 2 4 2 5 8 rfl rfl (by decide)
    · exact hlow_kill 0 2 4 2 5 9 rfl rfl (by decide)
    · exact hlow_kill 0 2 4 2 5 10 rfl rfl (by decide)
  have h25 : ∀ u : Fin 11, u ≠ 2 → u ≠ 5 → pderivFrac u (mu 2 / mu 5) = 0 := fun u h2 h5 ↦ by
    by_cases h0 : u = 0
    · subst h0
      exact hup_kill 1 0 1 2 5 0 rfl rfl (by decide) (by decide)
        (fun k ↦ by fin_cases k <;> exact h25_low _ (by decide) (by decide) (by decide) (by decide))
    · by_cases h1 : u = 1
      · subst h1
        exact hup_kill 1 0 1 2 5 1 rfl rfl (by decide) (by decide)
          (fun k ↦ by fin_cases k <;> exact h25_low _ (by decide) (by decide) (by decide) (by decide))
      · exact h25_low u h0 h1 h2 h5
  have h16_low : ∀ u : Fin 11, u ≠ 0 → u ≠ 1 → u ≠ 3 → u ≠ 6 → pderivFrac u (mu 1 / mu 6) = 0 := by
    intro u h0 h1 h3 h6
    fin_cases u
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact hlow_kill 2 1 4 1 6 2 rfl rfl (by decide)
    · exact absurd rfl h3
    · exact hlow_kill 0 1 5 1 6 4 rfl rfl (by decide)
    · exact hlow_kill 2 1 4 1 6 5 rfl rfl (by decide)
    · exact absurd rfl h6
    · exact hlow_kill 0 1 5 1 6 7 rfl rfl (by decide)
    · exact hlow_kill 2 1 4 1 6 8 rfl rfl (by decide)
    · exact hlow_kill 0 1 5 1 6 9 rfl rfl (by decide)
    · exact hlow_kill 0 1 5 1 6 10 rfl rfl (by decide)
  have h16 : ∀ u : Fin 11, u ≠ 1 → u ≠ 6 → pderivFrac u (mu 1 / mu 6) = 0 := fun u h1 h6 ↦ by
    by_cases h0 : u = 0
    · subst h0
      exact hup_kill 0 0 2 1 6 0 rfl rfl (by decide) (by decide)
        (fun k ↦ by fin_cases k <;> exact h16_low _ (by decide) (by decide) (by decide) (by decide))
    · by_cases h3 : u = 3
      · subst h3
        exact hup_kill 0 0 2 1 6 3 rfl rfl (by decide) (by decide)
          (fun k ↦ by fin_cases k <;> exact h16_low _ (by decide) (by decide) (by decide) (by decide))
      · exact h16_low u h0 h1 h3 h6
  have h36_low : ∀ u : Fin 11, u ≠ 0 → u ≠ 1 → u ≠ 3 → u ≠ 6 → pderivFrac u (mu 3 / mu 6) = 0 := by
    intro u h0 h1 h3 h6
    fin_cases u
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact hlow_kill 2 2 4 3 6 2 rfl rfl (by decide)
    · exact absurd rfl h3
    · exact hlow_kill 0 3 5 3 6 4 rfl rfl (by decide)
    · exact hlow_kill 2 2 4 3 6 5 rfl rfl (by decide)
    · exact absurd rfl h6
    · exact hlow_kill 0 3 5 3 6 7 rfl rfl (by decide)
    · exact hlow_kill 2 2 4 3 6 8 rfl rfl (by decide)
    · exact hlow_kill 0 3 5 3 6 9 rfl rfl (by decide)
    · exact hlow_kill 0 3 5 3 6 10 rfl rfl (by decide)
  have h36 : ∀ u : Fin 11, u ≠ 3 → u ≠ 6 → pderivFrac u (mu 3 / mu 6) = 0 := fun u h3 h6 ↦ by
    by_cases h0 : u = 0
    · subst h0
      exact hup_kill 2 0 1 3 6 0 rfl rfl (by decide) (by decide)
        (fun k ↦ by fin_cases k <;> exact h36_low _ (by decide) (by decide) (by decide) (by decide))
    · by_cases h1 : u = 1
      · subst h1
        exact hup_kill 2 0 1 3 6 1 rfl rfl (by decide) (by decide)
          (fun k ↦ by fin_cases k <;> exact h36_low _ (by decide) (by decide) (by decide) (by decide))
      · exact h36_low u h0 h1 h3 h6
  have h28_low : ∀ u : Fin 11, u ≠ 0 → u ≠ 2 → u ≠ 3 → u ≠ 8 → pderivFrac u (mu 2 / mu 8) = 0 := by
    intro u h0 h2 h3 h8
    fin_cases u
    · exact absurd rfl h0
    · exact hlow_kill 3 1 4 2 8 1 rfl rfl (by decide)
    · exact absurd rfl h2
    · exact absurd rfl h3
    · exact hlow_kill 0 2 6 2 8 4 rfl rfl (by decide)
    · exact hlow_kill 3 1 4 2 8 5 rfl rfl (by decide)
    · exact hlow_kill 3 1 4 2 8 6 rfl rfl (by decide)
    · exact hlow_kill 0 2 6 2 8 7 rfl rfl (by decide)
    · exact absurd rfl h8
    · exact hlow_kill 0 2 6 2 8 9 rfl rfl (by decide)
    · exact hlow_kill 0 2 6 2 8 10 rfl rfl (by decide)
  have h28 : ∀ u : Fin 11, u ≠ 2 → u ≠ 8 → pderivFrac u (mu 2 / mu 8) = 0 := fun u h2 h8 ↦ by
    by_cases h0 : u = 0
    · subst h0
      exact hup_kill 1 0 2 2 8 0 rfl rfl (by decide) (by decide)
        (fun k ↦ by fin_cases k <;> exact h28_low _ (by decide) (by decide) (by decide) (by decide))
    · by_cases h3 : u = 3
      · subst h3
        exact hup_kill 1 0 2 2 8 3 rfl rfl (by decide) (by decide)
          (fun k ↦ by fin_cases k <;> exact h28_low _ (by decide) (by decide) (by decide) (by decide))
      · exact h28_low u h0 h2 h3 h8
  have h38_low : ∀ u : Fin 11, u ≠ 0 → u ≠ 2 → u ≠ 3 → u ≠ 8 → pderivFrac u (mu 3 / mu 8) = 0 := by
    intro u h0 h2 h3 h8
    fin_cases u
    · exact absurd rfl h0
    · exact hlow_kill 3 2 4 3 8 1 rfl rfl (by decide)
    · exact absurd rfl h2
    · exact absurd rfl h3
    · exact hlow_kill 0 3 6 3 8 4 rfl rfl (by decide)
    · exact hlow_kill 3 2 4 3 8 5 rfl rfl (by decide)
    · exact hlow_kill 3 2 4 3 8 6 rfl rfl (by decide)
    · exact hlow_kill 0 3 6 3 8 7 rfl rfl (by decide)
    · exact absurd rfl h8
    · exact hlow_kill 0 3 6 3 8 9 rfl rfl (by decide)
    · exact hlow_kill 0 3 6 3 8 10 rfl rfl (by decide)
  have h38 : ∀ u : Fin 11, u ≠ 3 → u ≠ 8 → pderivFrac u (mu 3 / mu 8) = 0 := fun u h3 h8 ↦ by
    by_cases h0 : u = 0
    · subst h0
      exact hup_kill 2 0 2 3 8 0 rfl rfl (by decide) (by decide)
        (fun k ↦ by fin_cases k <;> exact h38_low _ (by decide) (by decide) (by decide) (by decide))
    · by_cases h2 : u = 2
      · subst h2
        exact hup_kill 2 0 2 3 8 2 rfl rfl (by decide) (by decide)
          (fun k ↦ by fin_cases k <;> exact h38_low _ (by decide) (by decide) (by decide) (by decide))
      · exact h38_low u h0 h2 h3 h8
  -- Separate the 3 squares `(0, 1, 2, 5)`, `(0, 1, 3, 6)`, `(0, 2, 3, 8)`!
  obtain ⟨f0, f1, f2, f5, hf0, hf1, hf2, hf5, hv0, hv1, hv2, hv5, hr01, hr02, hr05⟩ :=
    sep_square (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hmu_ne 0) (hmu_ne 1) (hmu_ne 2) (hmu_ne 5) h01 h02 h15 h25
  obtain ⟨f0', f1', f3', f6', hf0', hf1', hf3', hf6', hv0', hv1', hv3', hv6', hr01', hr03', hr06'⟩ :=
    sep_square (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hmu_ne 0) (hmu_ne 1) (hmu_ne 3) (hmu_ne 6) h01 h03 h16 h36
  obtain ⟨f0'', f2'', f3'', f8'', hf0'', hf2'', hf3'', hf8'', hv0'', hv2'', hv3'', hv8'', hr02'', hr03'', hr08''⟩ :=
    sep_square (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hmu_ne 0) (hmu_ne 2) (hmu_ne 3) (hmu_ne 8) h02 h03 h28 h38
  -- Re-normalize `f3', f6'` and `f8''` to share the SAME `f0`:
  -- `f0 / f0' = f1 / f1'` is independent of ALL variables (`pderivFrac u = 0` for all `u`),
  -- so `f3 := f3' * (f0 / f0')` depends ONLY on `{3}`, `f6 := f6' * (f0 / f0')` ONLY on `{6}`,
  -- and `f8 := f8'' * (f0 / f0'')` ONLY on `{8}`!
  have h00' : ∀ u : Fin 11, pderivFrac u (f0 / f0') = 0 := fun u ↦ by
    by_cases h0 : u = 0
    · subst h0
      have heq : f0 / f0' = f1 / f1' := by
        have h := hr01.symm.trans hr01'; field_simp at h ⊢; linear_combination h
      rw [heq, pderivFrac_div, hv1 0 (by decide), hv1' 0 (by decide)]; simp
    · rw [pderivFrac_div, hv0 u h0, hv0' u h0]; simp
  have h00'' : ∀ u : Fin 11, pderivFrac u (f0 / f0'') = 0 := fun u ↦ by
    by_cases h0 : u = 0
    · subst h0
      have heq : f0 / f0'' = f2 / f2'' := by
        have h := hr02.symm.trans hr02''; field_simp at h ⊢; linear_combination h
      rw [heq, pderivFrac_div, hv2 0 (by decide), hv2'' 0 (by decide)]; simp
    · rw [pderivFrac_div, hv0 u h0, hv0'' u h0]; simp
  set f3 : RatF (Fin 11) K := f3' * (f0 / f0')
  set f6 : RatF (Fin 11) K := f6' * (f0 / f0')
  set f8 : RatF (Fin 11) K := f8'' * (f0 / f0'')
  have hf3 : f3 ≠ 0 := mul_ne_zero hf3' (div_ne_zero hf0 hf0')
  have hf6 : f6 ≠ 0 := mul_ne_zero hf6' (div_ne_zero hf0 hf0')
  have hf8 : f8 ≠ 0 := mul_ne_zero hf8'' (div_ne_zero hf0 hf0'')
  have hv3 : ∀ u, u ≠ 3 → pderivFrac u f3 = 0 := fun u hu ↦ by
    simp only [f3, pderivFrac_mul, hv3' u hu, h00' u]; simp
  have hv6 : ∀ u, u ≠ 6 → pderivFrac u f6 = 0 := fun u hu ↦ by
    simp only [f6, pderivFrac_mul, hv6' u hu, h00' u]; simp
  have hv8 : ∀ u, u ≠ 8 → pderivFrac u f8 = 0 := fun u hu ↦ by
    simp only [f8, pderivFrac_mul, hv8'' u hu, h00'' u]; simp
  have hr03 : mu 0 / mu 3 = f0 / f3 := by rw [hr03']; simp only [f3]; field_simp
  have hr06 : mu 0 / mu 6 = f0 / f6 := by rw [hr06']; simp only [f6]; field_simp
  have hr08 : mu 0 / mu 8 = f0 / f8 := by rw [hr08'']; simp only [f8]; field_simp
  -- Extract univariate polynomial pairs `(p_s, q_s)` for the 7 slots `0..6` of `ℓ = 0`!
  obtain ⟨p0, q0, hp0, hq0, heq0⟩ := exists_univar_of_pderivFrac_eq_zero 0 hf0 hv0
  obtain ⟨p1, q1, hp1, hq1, heq1⟩ := exists_univar_of_pderivFrac_eq_zero 1 hf1 hv1
  obtain ⟨p2, q2, hp2, hq2, heq2⟩ := exists_univar_of_pderivFrac_eq_zero 2 hf2 hv2
  obtain ⟨p3, q3, hp3, hq3, heq3⟩ := exists_univar_of_pderivFrac_eq_zero 3 hf3 hv3
  obtain ⟨p4, q4, hp4, hq4, heq4⟩ := exists_univar_of_pderivFrac_eq_zero 5 hf5 hv5
  obtain ⟨p5, q5, hp5, hq5, heq5⟩ := exists_univar_of_pderivFrac_eq_zero 6 hf6 hv6
  obtain ⟨p6, q6, hp6, hq6, heq6⟩ := exists_univar_of_pderivFrac_eq_zero 8 hf8 hv8
  let ps : Fin 7 → Polynomial K := ![p0, p1, p2, p3, p4, p5, p6]
  let qs : Fin 7 → Polynomial K := ![q0, q1, q2, q3, q4, q5, q6]
  have hps_ne : ∀ s : Fin 7, ps s ≠ 0 := fun s ↦ by fin_cases s <;> assumption
  have hqs_ne : ∀ s : Fin 7, qs s ≠ 0 := fun s ↦ by fin_cases s <;> assumption
  let cs : Fin 7 → K := fun s ↦ G0 0 ⟨s.val, by omega⟩ / G0 0 0
  have hcs_ne : ∀ s : Fin 7, cs s ≠ 0 := fun s ↦ div_ne_zero (hG0_ne 0 _) (hG0_ne 0 0)
  -- For each `s : Fin 7`, prove `P ∣ liftPoly8 s (qs s) * liftPoly8 0 p0 * pderiv s P - ...`,
  -- hence the ratio formula holds on EVERY cube `c : Fin 8`!
  have hlift_aeval : ∀ (c : Fin 8) (s : Fin 8) (f : Polynomial K),
      aeval (cubeRestrict P c) (liftPoly8 s f) = Polynomial.aeval (cubeRestrict P c s) f := by
    intro c s f
    induction f using Polynomial.induction_on' with
    | add a b ha hb => rw [liftPoly8, map_add, map_add, map_add, ← liftPoly8, ← liftPoly8, ha, hb]
    | monomial n a => simp [liftPoly8, Polynomial.aeval_monomial]
  have hdvd7 : ∀ s : Fin 7,
      P ∣ liftPoly8 ⟨s.val, by omega⟩ (qs s) * liftPoly8 0 p0 * pderiv ⟨s.val, by omega⟩ P -
          C (cs s) * liftPoly8 ⟨s.val, by omega⟩ (ps s) * liftPoly8 0 q0 * pderiv 0 P := by
    intro s
    apply dvd_of_aeval_cubeRestrict_zero hirr hMA (by rw [hvars]; exact mem_univ 7) hreg
    simp only [map_sub, map_mul, aeval_C, hlift_aeval]
    change Polynomial.aeval (cubeRestrict P 0 ⟨s.val, by omega⟩) (qs s) *
        Polynomial.aeval (cubeRestrict P 0 0) p0 * gradP P 0 ⟨s.val, by omega⟩ -
        algebraMap K (RatF (Fin 11) K) (cs s) *
        Polynomial.aeval (cubeRestrict P 0 ⟨s.val, by omega⟩) (ps s) *
        Polynomial.aeval (cubeRestrict P 0 0) q0 * gradP P 0 0 = 0
    have hs_ne7 : (⟨s.val, by omega⟩ : Fin 8) ≠ 7 := Fin.ne_of_val_ne (by simp; omega)
    have hq0_ne : Polynomial.aeval (cubeRestrict P 0 0) q0 ≠ 0 := by
      refine poly_aeval_ne_zero_of_nonconst hq0 (u := 0) ?_
      change pderivFrac 0 (toRat (X 0)) ≠ 0; simp [pderivFrac_toRat, pderiv_X]
    have hp0_ne : Polynomial.aeval (cubeRestrict P 0 0) p0 ≠ 0 := by
      refine poly_aeval_ne_zero_of_nonconst hp0 (u := 0) ?_
      change pderivFrac 0 (toRat (X 0)) ≠ 0; simp [pderivFrac_toRat, pderiv_X]
    have hqs_ev : Polynomial.aeval (cubeRestrict P 0 ⟨s.val, by omega⟩) (qs s) ≠ 0 := by
      refine poly_aeval_ne_zero_of_nonconst (hqs_ne s) (u := faceMap 0 ⟨s.val, by omega⟩) ?_
      change pderivFrac (faceMap 0 ⟨s.val, by omega⟩) (cubeRestrict P ⟨(0 : Fin 4).val, by omega⟩ ⟨s.val, by omega⟩) ≠ 0
      rw [cubeRestrict_lower_ne_seven P 0 hs_ne7]; simp [pderivFrac_toRat, pderiv_X]
    have hps_ev : Polynomial.aeval (cubeRestrict P 0 ⟨s.val, by omega⟩) (ps s) ≠ 0 := by
      refine poly_aeval_ne_zero_of_nonconst (hps_ne s) (u := faceMap 0 ⟨s.val, by omega⟩) ?_
      change pderivFrac (faceMap 0 ⟨s.val, by omega⟩) (cubeRestrict P ⟨(0 : Fin 4).val, by omega⟩ ⟨s.val, by omega⟩) ≠ 0
      rw [cubeRestrict_lower_ne_seven P 0 hs_ne7]; simp [pderivFrac_toRat, pderiv_X]
    have hgrad_rel : gradP P 0 ⟨s.val, by omega⟩ / gradP P 0 0 =
        algebraMap K (RatF (Fin 11) K) (cs s) *
          (Polynomial.aeval (cubeRestrict P 0 ⟨s.val, by omega⟩) (ps s) /
            Polynomial.aeval (cubeRestrict P 0 ⟨s.val, by omega⟩) (qs s)) /
          (Polynomial.aeval (cubeRestrict P 0 0) p0 / Polynomial.aeval (cubeRestrict P 0 0) q0) := by
      have hm := hmu_ratio 0 0 ⟨s.val, by omega⟩
      have h00 : cubeVertex 0 0 = 0 := rfl
      rw [h00] at hm
      have hfs : mu 0 / mu (cubeVertex 0 ⟨s.val, by omega⟩) =
          (Polynomial.aeval (cubeRestrict P 0 0) p0 / Polynomial.aeval (cubeRestrict P 0 0) q0) /
          (Polynomial.aeval (cubeRestrict P 0 ⟨s.val, by omega⟩) (ps s) /
            Polynomial.aeval (cubeRestrict P 0 ⟨s.val, by omega⟩) (qs s)) := by
        fin_cases s
        · change mu 0 / mu 0 =
            (Polynomial.aeval (cubeRestrict P 0 0) p0 / Polynomial.aeval (cubeRestrict P 0 0) q0) /
            (Polynomial.aeval (cubeRestrict P 0 0) p0 / Polynomial.aeval (cubeRestrict P 0 0) q0)
          rw [div_self (hmu_ne 0), div_self (div_ne_zero hp0_ne hq0_ne)]
        · change mu 0 / mu 1 = _; rw [hr01, heq0, heq1]; rfl
        · change mu 0 / mu 2 = _; rw [hr02, heq0, heq2]; rfl
        · change mu 0 / mu 3 = _; rw [hr03, heq0, heq3]; rfl
        · change mu 0 / mu 5 = _; rw [hr05, heq0, heq4]; rfl
        · change mu 0 / mu 6 = _; rw [hr06, heq0, heq5]; rfl
        · change mu 0 / mu 8 = _; rw [hr08, heq0, heq6]; rfl
      rw [hfs] at hm
      have hg0 : gradP P 0 0 ≠ 0 := hgrad_ne 0 0
      have hgs : gradP P 0 ⟨s.val, by omega⟩ ≠ 0 := hgrad_ne 0 _
      have hcs' : algebraMap K (RatF (Fin 11) K) (cs s) ≠ 0 := (map_ne_zero _).mpr (hcs_ne s)
      simp only [cs, map_div₀] at hcs' hm ⊢
      field_simp at hm ⊢
      linear_combination hm
    have hg0 : gradP P 0 0 ≠ 0 := hgrad_ne 0 0
    field_simp at hgrad_rel
    linear_combination hgrad_rel
  -- Transport `hdvd7` to ANY cube `c : Fin 8`!
  have hcube_rel : ∀ (c : Fin 8) (s : Fin 7),
      Polynomial.aeval (cubeRestrict P c ⟨s.val, by omega⟩) (qs s) *
        Polynomial.aeval (cubeRestrict P c 0) p0 * gradP P c ⟨s.val, by omega⟩ =
      algebraMap K (RatF (Fin 11) K) (cs s) *
        Polynomial.aeval (cubeRestrict P c ⟨s.val, by omega⟩) (ps s) *
        Polynomial.aeval (cubeRestrict P c 0) q0 * gradP P c 0 := by
    intro c s
    obtain ⟨U, hU⟩ := hdvd7 s
    have hev := congrArg (aeval (cubeRestrict P c)) hU
    rw [map_mul, aeval_cubeRestrict_eq_zero hMA hGA c, zero_mul] at hev
    simp only [map_sub, map_mul, aeval_C, hlift_aeval] at hev
    exact sub_eq_zero.mp hev
  -- Nonvanishing of `aeval (cubeRestrict P c t) f` for any `c : Fin 8, t ≠ 7, f ≠ 0`!
  have haev_cube_ne : ∀ (c : Fin 8) (t : Fin 8) (f : Polynomial K), t ≠ 7 → f ≠ 0 →
      Polynomial.aeval (cubeRestrict P c t) f ≠ 0 := by
    intro c t f ht7 hf
    by_cases hc : c.val < 4
    · obtain ⟨ℓ, hce⟩ : ∃ ℓ : Fin 4, c = ⟨ℓ.val, by omega⟩ := ⟨⟨c.val, hc⟩, by ext; rfl⟩
      rw [hce, cubeRestrict_lower_ne_seven P ℓ ht7]
      exact poly_aeval_ne_zero_of_nonconst hf (u := faceMap ℓ t) (by simp [pderivFrac_toRat, pderiv_X])
    · obtain ⟨i, hce⟩ : ∃ i : Fin 4, c = ⟨4 + i.val, by omega⟩ :=
        ⟨⟨c.val - 4, by omega⟩, by ext; simp; omega⟩
      rw [hce]
      by_cases ht4 : t.val < 4
      · let r : Fin 4 := ⟨t.val, ht4⟩
        have hte : t = ⟨r.val, by omega⟩ := by ext; rfl
        rw [hte, cubeRestrict_upper_raw P i r]
        exact poly_aeval_ne_zero_of_nonconst hf (u := upperRaw i r) (by simp [pderivFrac_toRat, pderiv_X])
      · let k : Fin 3 := ⟨t.val - 4, by omega⟩
        have hte : t = ⟨4 + k.val, by omega⟩ := by ext; simp [k]; omega
        rw [hte, cubeRestrict_upper_low P i k]
        exact poly_aeval_ne_zero_of_nonconst hf (u := upperPivotCoord i k) (by
          rw [← faceMap_upperPivotSlot i k]
          exact pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg (upperLow i k)
            (upperPivotSlot_ne_seven i k))
  -- Helper: ratio `mu (cubeVertex c s) / mu (cubeVertex c 0)` from `hcube_rel`!
  have hmu_cube : ∀ (c : Fin 8) (s : Fin 7),
      mu (cubeVertex c ⟨s.val, by omega⟩) / mu (cubeVertex c 0) =
        algebraMap K (RatF (Fin 11) K) (G0 c 0 / G0 c ⟨s.val, by omega⟩ * cs s) *
          ((Polynomial.aeval (cubeRestrict P c ⟨s.val, by omega⟩) (ps s) /
            Polynomial.aeval (cubeRestrict P c ⟨s.val, by omega⟩) (qs s)) /
           (Polynomial.aeval (cubeRestrict P c 0) p0 /
            Polynomial.aeval (cubeRestrict P c 0) q0)) := by
    intro c s
    rw [hmu_ratio c ⟨s.val, by omega⟩ 0, map_mul]
    have hrel := hcube_rel c s
    have hq0_ne := haev_cube_ne c 0 q0 (by decide) hq0
    have hp0_ne := haev_cube_ne c 0 p0 (by decide) hp0
    have hqs_ne' := haev_cube_ne c ⟨s.val, by omega⟩ (qs s) (Fin.ne_of_val_ne (by simp; omega)) (hqs_ne s)
    have hg0_ne := hgrad_ne c 0
    have hgrad_div : gradP P c ⟨s.val, by omega⟩ / gradP P c 0 =
        algebraMap K (RatF (Fin 11) K) (cs s) *
          ((Polynomial.aeval (cubeRestrict P c ⟨s.val, by omega⟩) (ps s) /
            Polynomial.aeval (cubeRestrict P c ⟨s.val, by omega⟩) (qs s)) /
           (Polynomial.aeval (cubeRestrict P c 0) p0 /
            Polynomial.aeval (cubeRestrict P c 0) q0)) := by
      field_simp; linear_combination hrel
    rw [hgrad_div]; ring
  -- Now unify `(p_1, q_1), ..., (p_6, q_6)` with `(p0, q0)` using `sep_univar_eq`!
  have hdiv_cancel : ∀ a b : RatF (Fin 11) K, (f0 / a) / (f0 / b) = b / a := fun a b ↦ by
    rw [div_div_div_eq, mul_comm f0 b, mul_div_mul_right b a hf0]
  have hmu_up : ∀ (i : Fin 4) (r : Fin 4) (s : Fin 7) (v₁ v₂ : Fin 16) (u₁ u₂ : Fin 11)
      (p_s q_s : Polynomial K),
      s.val = r.val → cubeVertex ⟨4 + i.val, by omega⟩ ⟨s.val, by omega⟩ = v₁ →
      cubeVertex ⟨4 + i.val, by omega⟩ 0 = v₂ → upperRaw i r = u₁ → upperRaw i 0 = u₂ →
      ps s = p_s → qs s = q_s →
      mu v₁ / mu v₂ =
        algebraMap K (RatF (Fin 11) K)
          (G0 ⟨4 + i.val, by omega⟩ 0 / G0 ⟨4 + i.val, by omega⟩ ⟨s.val, by omega⟩ * cs s) *
          ((Polynomial.aeval (toRat (X u₁)) p_s / Polynomial.aeval (toRat (X u₁)) q_s) /
           (Polynomial.aeval (toRat (X u₂)) p0 / Polynomial.aeval (toRat (X u₂)) q0)) := by
    rintro i r s v₁ v₂ u₁ u₂ p_s q_s hsr rfl rfl rfl rfl rfl rfl
    have h := hmu_cube ⟨4 + i.val, by omega⟩ s
    have hsr' : (⟨s.val, by omega⟩ : Fin 8) = ⟨r.val, by omega⟩ := Fin.ext hsr
    have hcr1 : cubeRestrict P ⟨4 + i.val, by omega⟩ ⟨s.val, by omega⟩ = toRat (X (upperRaw i r)) := by
      rw [hsr']; exact cubeRestrict_upper_raw P i r
    have hcr0 : cubeRestrict P ⟨4 + i.val, by omega⟩ 0 = toRat (X (upperRaw i 0)) :=
      cubeRestrict_upper_raw P i 0
    rwa [hcr1, hcr0] at h
  -- (a) Compare `up 0` (`c = 4`, slots `1, 0` = vertices `5, 1`) with `ℓ = 0` (`mu 5 / mu 1 = f4 / f1`):
  have h_unif_14 : (∃ k₁ : K, k₁ ≠ 0 ∧ p1 * q0 = Polynomial.C k₁ * (p0 * q1)) ∧
      (∃ k₄ : K, k₄ ≠ 0 ∧ p4 * q0 = Polynomial.C k₄ * (p0 * q4)) := by
    have h1' := hmu_up 0 1 1 5 1 5 1 p1 q1 rfl rfl rfl rfl rfl rfl rfl
    have h2 : mu 5 / mu 1 = (Polynomial.aeval (toRat (X 5)) p4 / Polynomial.aeval (toRat (X 5)) q4) /
        (Polynomial.aeval (toRat (X 1)) p1 / Polynomial.aeval (toRat (X 1)) q1) := by
      have : mu 5 / mu 1 = (mu 0 / mu 1) / (mu 0 / mu 5) := by
        have := hmu_ne 0; have := hmu_ne 1; have := hmu_ne 5; field_simp
      rw [this, hr01, hr05, hdiv_cancel, heq1, heq4]
    have hsep := sep_univar_eq (u := 5) (v := 1) (by decide) hp4 hq4 hp1 hq1 hp1 hq1 hp0 hq0
      (mul_ne_zero (div_ne_zero (hG0_ne 4 0) (hG0_ne 4 1)) (hcs_ne 1)) (h2.symm.trans h1')
    obtain ⟨⟨c₁, hc₁, h41⟩, ⟨c₂, hc₂, h10⟩⟩ := hsep
    refine ⟨⟨c₂, hc₂, h10⟩, ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩⟩
    apply mul_right_cancel₀ (mul_ne_zero hp1 hq1)
    rw [map_mul]
    linear_combination (q0 * p1) * h41 + (Polynomial.C c₁ * q4 * p1) * h10
  -- (b) Compare `up 0` (`c = 4`, slots `2, 0` = vertices `6, 1`) with `ℓ = 0` (`mu 6 / mu 1 = f5 / f1`):
  have h_unif_25 : (∃ k₂ : K, k₂ ≠ 0 ∧ p2 * q0 = Polynomial.C k₂ * (p0 * q2)) ∧
      (∃ k₅ : K, k₅ ≠ 0 ∧ p5 * q0 = Polynomial.C k₅ * (p0 * q5)) := by
    have h1' := hmu_up 0 2 2 6 1 6 1 p2 q2 rfl rfl rfl rfl rfl rfl rfl
    have h2 : mu 6 / mu 1 = (Polynomial.aeval (toRat (X 6)) p5 / Polynomial.aeval (toRat (X 6)) q5) /
        (Polynomial.aeval (toRat (X 1)) p1 / Polynomial.aeval (toRat (X 1)) q1) := by
      have : mu 6 / mu 1 = (mu 0 / mu 1) / (mu 0 / mu 6) := by
        have := hmu_ne 0; have := hmu_ne 1; have := hmu_ne 6; field_simp
      rw [this, hr01, hr06, hdiv_cancel, heq1, heq5]
    have hsep := sep_univar_eq (u := 6) (v := 1) (by decide) hp5 hq5 hp1 hq1 hp2 hq2 hp0 hq0
      (mul_ne_zero (div_ne_zero (hG0_ne 4 0) (hG0_ne 4 2)) (hcs_ne 2)) (h2.symm.trans h1')
    obtain ⟨⟨c₁, hc₁, h52⟩, -⟩ := hsep
    -- Also compare `up 1` (`c = 5`, slots `1, 0` = vertices `5, 2`) with `ℓ = 0` (`mu 5 / mu 2 = f4 / f2`):
    have hu1' := hmu_up 1 1 1 5 2 5 2 p1 q1 rfl rfl rfl rfl rfl rfl rfl
    have h2' : mu 5 / mu 2 = (Polynomial.aeval (toRat (X 5)) p4 / Polynomial.aeval (toRat (X 5)) q4) /
        (Polynomial.aeval (toRat (X 2)) p2 / Polynomial.aeval (toRat (X 2)) q2) := by
      have : mu 5 / mu 2 = (mu 0 / mu 2) / (mu 0 / mu 5) := by
        have := hmu_ne 0; have := hmu_ne 2; have := hmu_ne 5; field_simp
      rw [this, hr02, hr05, hdiv_cancel, heq2, heq4]
    obtain ⟨-, ⟨c₂, hc₂, h20⟩⟩ := sep_univar_eq (u := 5) (v := 2) (by decide) hp4 hq4 hp2 hq2 hp1 hq1 hp0 hq0
      (mul_ne_zero (div_ne_zero (hG0_ne 5 0) (hG0_ne 5 1)) (hcs_ne 1)) (h2'.symm.trans hu1')
    refine ⟨⟨c₂, hc₂, h20⟩, ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩⟩
    apply mul_right_cancel₀ (mul_ne_zero hp2 hq2)
    rw [map_mul]
    linear_combination (q0 * p2) * h52 + (Polynomial.C c₁ * q5 * p2) * h20
  -- (c) Compare `up 2` (`c = 6`, slots `1, 0` = vertices `6, 3`) with `ℓ = 0` (`mu 6 / mu 3 = f5 / f3`) -> `p3/q3`:
  have h_unif_3 : ∃ k₃ : K, k₃ ≠ 0 ∧ p3 * q0 = Polynomial.C k₃ * (p0 * q3) := by
    have h1' := hmu_up 2 1 1 6 3 6 3 p1 q1 rfl rfl rfl rfl rfl rfl rfl
    have h2 : mu 6 / mu 3 = (Polynomial.aeval (toRat (X 6)) p5 / Polynomial.aeval (toRat (X 6)) q5) /
        (Polynomial.aeval (toRat (X 3)) p3 / Polynomial.aeval (toRat (X 3)) q3) := by
      have : mu 6 / mu 3 = (mu 0 / mu 3) / (mu 0 / mu 6) := by
        have := hmu_ne 0; have := hmu_ne 3; have := hmu_ne 6; field_simp
      rw [this, hr03, hr06, hdiv_cancel, heq3, heq5]
    exact (sep_univar_eq (u := 6) (v := 3) (by decide) hp5 hq5 hp3 hq3 hp1 hq1 hp0 hq0
      (mul_ne_zero (div_ne_zero (hG0_ne 6 0) (hG0_ne 6 1)) (hcs_ne 1)) (h2.symm.trans h1')).2
  -- (d) Compare `up 1` (`c = 5`, slots `2, 0` = vertices `8, 2`) with `ℓ = 0` (`mu 8 / mu 2 = f6 / f2`) -> `p6/q6`:
  have h_unif_6 : ∃ k₆ : K, k₆ ≠ 0 ∧ p6 * q0 = Polynomial.C k₆ * (p0 * q6) := by
    obtain ⟨⟨k₂, hk₂, h20⟩, -⟩ := h_unif_25
    have h1' := hmu_up 1 2 2 8 2 8 2 p2 q2 rfl rfl rfl rfl rfl rfl rfl
    have h2 : mu 8 / mu 2 = (Polynomial.aeval (toRat (X 8)) p6 / Polynomial.aeval (toRat (X 8)) q6) /
        (Polynomial.aeval (toRat (X 2)) p2 / Polynomial.aeval (toRat (X 2)) q2) := by
      have : mu 8 / mu 2 = (mu 0 / mu 2) / (mu 0 / mu 8) := by
        have := hmu_ne 0; have := hmu_ne 2; have := hmu_ne 8; field_simp
      rw [this, hr02, hr08, hdiv_cancel, heq2, heq6]
    obtain ⟨⟨c₁, hc₁, h62⟩, -⟩ := sep_univar_eq (u := 8) (v := 2) (by decide) hp6 hq6 hp2 hq2 hp2 hq2 hp0 hq0
      (mul_ne_zero (div_ne_zero (hG0_ne 5 0) (hG0_ne 5 2)) (hcs_ne 2)) (h2.symm.trans h1')
    refine ⟨c₁ * k₂, mul_ne_zero hc₁ hk₂, ?_⟩
    apply mul_right_cancel₀ (mul_ne_zero hp2 hq2)
    rw [map_mul]
    linear_combination (q0 * p2) * h62 + (Polynomial.C c₁ * q6 * p2) * h20
  obtain ⟨⟨k₁, hk₁, h10⟩, ⟨k₄, hk₄, h40⟩⟩ := h_unif_14
  obtain ⟨⟨k₂, hk₂, h20⟩, ⟨k₅, hk₅, h50⟩⟩ := h_unif_25
  obtain ⟨k₃, hk₃, h30⟩ := h_unif_3
  obtain ⟨k₆, hk₆, h60⟩ := h_unif_6
  -- Assemble all 7 slot constants `ks : Fin 7 → K` with `ps s * q0 = C (ks s) * (p0 * qs s)`:
  let ks : Fin 7 → K := ![1, k₁, k₂, k₃, k₄, k₅, k₆]
  have hks_ne : ∀ s : Fin 7, ks s ≠ 0 := fun s ↦ by
    fin_cases s <;> first | exact one_ne_zero | assumption
  have hks_eq : ∀ s : Fin 7, ps s * q0 = Polynomial.C (ks s) * (p0 * qs s) := fun s ↦ by
    fin_cases s
    · simp [ks, ps, qs]
    · exact h10
    · exact h20
    · exact h30
    · exact h40
    · exact h50
    · exact h60
  -- Unified divisibility for slots `0..6` with `(p0, q0)` and constant `cs s * ks s`!
  have hdvd_06 : ∀ s : Fin 7,
      P ∣ liftPoly8 ⟨s.val, by omega⟩ q0 * liftPoly8 0 p0 * pderiv ⟨s.val, by omega⟩ P -
          C (cs s * ks s) * liftPoly8 ⟨s.val, by omega⟩ p0 * liftPoly8 0 q0 * pderiv 0 P := by
    intro s
    apply dvd_of_aeval_cubeRestrict_zero hirr hMA (by rw [hvars]; exact mem_univ 7) hreg
    simp only [map_sub, map_mul, aeval_C, hlift_aeval]
    have hrel := hcube_rel 0 s
    have hks_ev := congrArg (Polynomial.aeval (cubeRestrict P 0 ⟨s.val, by omega⟩)) (hks_eq s)
    simp only [map_mul, Polynomial.aeval_C] at hks_ev
    have hqs_ne' := haev_cube_ne 0 ⟨s.val, by omega⟩ (qs s) (Fin.ne_of_val_ne (by simp; omega)) (hqs_ne s)
    apply mul_left_cancel₀ hqs_ne'
    rw [mul_zero]
    change Polynomial.aeval (cubeRestrict P 0 ⟨s.val, by omega⟩) (qs s) *
      (Polynomial.aeval (cubeRestrict P 0 ⟨s.val, by omega⟩) q0 *
        Polynomial.aeval (cubeRestrict P 0 0) p0 * gradP P 0 ⟨s.val, by omega⟩ -
      algebraMap K (RatF (Fin 11) K) (cs s) * algebraMap K (RatF (Fin 11) K) (ks s) *
        Polynomial.aeval (cubeRestrict P 0 ⟨s.val, by omega⟩) p0 *
        Polynomial.aeval (cubeRestrict P 0 0) q0 * gradP P 0 0) = 0
    linear_combination
      Polynomial.aeval (cubeRestrict P 0 ⟨s.val, by omega⟩) q0 * hrel +
      algebraMap K (RatF (Fin 11) K) (cs s) *
        Polynomial.aeval (cubeRestrict P 0 0) q0 * gradP P 0 0 * hks_ev
  -- Finally, slot `7` via `up 0` (`c = 4`, slots `4, 0` = vertices `11, 1`) vs `ℓ = 0` (`slots 7, 1`)!
  let c7 : K := (G0 0 7 / G0 0 1) * (G0 4 0 / G0 4 4) * (cs 4 * ks 4) * (cs 1 * ks 1)
  have hc7_ne : c7 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (hG0_ne 0 7) (hG0_ne 0 1))
      (div_ne_zero (hG0_ne 4 0) (hG0_ne 4 4))) (mul_ne_zero (hcs_ne 4) (hks_ne 4)))
      (mul_ne_zero (hcs_ne 1) (hks_ne 1))
  have hdvd_7 : P ∣ liftPoly8 7 q0 * liftPoly8 0 p0 * pderiv 7 P -
      C c7 * liftPoly8 7 p0 * liftPoly8 0 q0 * pderiv 0 P := by
    apply dvd_of_aeval_cubeRestrict_zero hirr hMA (by rw [hvars]; exact mem_univ 7) hreg
    simp only [map_sub, map_mul, aeval_C, hlift_aeval]
    -- On `up 0` (`c = 4`): `mu 11 / mu 1` via slot `4` vs slot `0`:
    have hu4 := hmu_cube 4 4
    have hks4_ev := congrArg (Polynomial.aeval (solCoord P 11)) (hks_eq 4)
    simp only [map_mul, Polynomial.aeval_C] at hks4_ev
    have hcr44 : cubeRestrict P 4 4 = solCoord P 11 := cubeRestrict_upper_low P 0 0
    have hcr40 : cubeRestrict P 4 0 = toRat (X 1 : MvPolynomial (Fin 11) K) :=
      cubeRestrict_upper_raw P 0 0
    have hcr00 : cubeRestrict P 0 0 = toRat (X 0 : MvPolynomial (Fin 11) K) :=
      cubeRestrict_lower_ne_seven P 0 (by decide)
    have hcr01 : cubeRestrict P 0 1 = toRat (X 1 : MvPolynomial (Fin 11) K) :=
      cubeRestrict_lower_ne_seven P 0 (by decide)
    have hq4_ne : Polynomial.aeval (solCoord P 11) q4 ≠ 0 := by
      rw [← hcr44]; exact haev_cube_ne 4 4 q4 (by decide) hq4
    have hq0_11_ne : Polynomial.aeval (solCoord P 11) q0 ≠ 0 := by
      rw [← hcr44]; exact haev_cube_ne 4 4 q0 (by decide) hq0
    have hq0_1_ne : Polynomial.aeval (toRat (X 1 : MvPolynomial (Fin 11) K)) q0 ≠ 0 := by
      rw [← hcr40]; exact haev_cube_ne 4 0 q0 (by decide) hq0
    have hp0_1_ne : Polynomial.aeval (toRat (X 1 : MvPolynomial (Fin 11) K)) p0 ≠ 0 := by
      rw [← hcr40]; exact haev_cube_ne 4 0 p0 (by decide) hp0
    have hq0_0_ne : Polynomial.aeval (toRat (X 0 : MvPolynomial (Fin 11) K)) q0 ≠ 0 := by
      rw [← hcr00]; exact haev_cube_ne 0 0 q0 (by decide) hq0
    have hp0_0_ne : Polynomial.aeval (toRat (X 0 : MvPolynomial (Fin 11) K)) p0 ≠ 0 := by
      rw [← hcr00]; exact haev_cube_ne 0 0 p0 (by decide) hp0
    have hmu11_1 : mu 11 / mu 1 =
        algebraMap K (RatF (Fin 11) K) (G0 4 0 / G0 4 4 * (cs 4 * ks 4)) *
          ((Polynomial.aeval (solCoord P 11) p0 / Polynomial.aeval (solCoord P 11) q0) /
           (Polynomial.aeval (toRat (X 1)) p0 / Polynomial.aeval (toRat (X 1)) q0)) := by
      have hu4' : mu 11 / mu 1 =
          algebraMap K (RatF (Fin 11) K) (G0 4 0 / G0 4 4 * cs 4) *
            ((Polynomial.aeval (solCoord P 11) p4 / Polynomial.aeval (solCoord P 11) q4) /
             (Polynomial.aeval (toRat (X 1 : MvPolynomial (Fin 11) K)) p0 /
              Polynomial.aeval (toRat (X 1 : MvPolynomial (Fin 11) K)) q0)) := by
        rw [← hcr44, ← hcr40, show (11 : Fin 16) = cubeVertex 4 4 from rfl,
          show (1 : Fin 16) = cubeVertex 4 0 from rfl]
        exact hu4
      rw [hu4']
      have hrat4 : Polynomial.aeval (solCoord P 11) p4 / Polynomial.aeval (solCoord P 11) q4 =
          algebraMap K (RatF (Fin 11) K) (ks 4) *
            (Polynomial.aeval (solCoord P 11) p0 / Polynomial.aeval (solCoord P 11) q0) := by
        change Polynomial.aeval (solCoord P 11) p4 * Polynomial.aeval (solCoord P 11) q0 =
          algebraMap K (RatF (Fin 11) K) (ks 4) *
            (Polynomial.aeval (solCoord P 11) p0 * Polynomial.aeval (solCoord P 11) q4) at hks4_ev
        field_simp; linear_combination hks4_ev
      rw [hrat4, map_mul, map_mul, map_mul]; ring
    -- On `ℓ = 0`: `gradP P 0 7 / gradP P 0 1 = (G0 0 7 / G0 0 1) * (mu 11 / mu 1)`!
    have h71 : gradP P 0 7 / gradP P 0 1 =
        algebraMap K (RatF (Fin 11) K) (G0 0 7 / G0 0 1) * (mu 11 / mu 1) := by
      have hm := hmu_ratio 0 7 1
      have h07 : cubeVertex 0 7 = 11 := rfl
      have h01' : cubeVertex 0 1 = 1 := rfl
      rw [h07, h01'] at hm
      have hg1 : algebraMap K (RatF (Fin 11) K) (G0 0 1) ≠ 0 := (map_ne_zero _).mpr (hG0_ne 0 1)
      have hg7 : algebraMap K (RatF (Fin 11) K) (G0 0 7) ≠ 0 := (map_ne_zero _).mpr (hG0_ne 0 7)
      simp only [map_div₀] at hm ⊢
      field_simp at hm ⊢; linear_combination -hm
    -- And `gradP P 0 1 / gradP P 0 0` from `hdvd_06 1`:
    have h10_grad : gradP P 0 1 / gradP P 0 0 =
        algebraMap K (RatF (Fin 11) K) (cs 1 * ks 1) *
          ((Polynomial.aeval (toRat (X 1)) p0 / Polynomial.aeval (toRat (X 1)) q0) /
           (Polynomial.aeval (toRat (X 0)) p0 / Polynomial.aeval (toRat (X 0)) q0)) := by
      obtain ⟨U, hU⟩ := hdvd_06 1
      have hev := congrArg (aeval (cubeRestrict P 0)) hU
      rw [map_mul (aeval (cubeRestrict P 0)) P U, aeval_cubeRestrict_eq_zero hMA hGA 0, zero_mul] at hev
      simp only [map_sub, map_mul, aeval_C, hlift_aeval] at hev
      have hg0 := hgrad_ne 0 0
      change gradP P 0 1 / gradP P 0 0 = _
      have hev' : Polynomial.aeval (toRat (X 1 : MvPolynomial (Fin 11) K)) q0 *
          Polynomial.aeval (toRat (X 0 : MvPolynomial (Fin 11) K)) p0 * gradP P 0 1 -
          algebraMap K (RatF (Fin 11) K) (cs 1 * ks 1) *
            Polynomial.aeval (toRat (X 1 : MvPolynomial (Fin 11) K)) p0 *
            Polynomial.aeval (toRat (X 0 : MvPolynomial (Fin 11) K)) q0 * gradP P 0 0 = 0 := by
        rw [← hcr01, ← hcr00, map_mul]
        exact hev
      field_simp; linear_combination hev'
    have h70 : gradP P 0 7 / gradP P 0 0 =
        algebraMap K (RatF (Fin 11) K) c7 *
          ((Polynomial.aeval (solCoord P 11) p0 / Polynomial.aeval (solCoord P 11) q0) /
           (Polynomial.aeval (toRat (X 0)) p0 / Polynomial.aeval (toRat (X 0)) q0)) := by
      have hmul : gradP P 0 7 / gradP P 0 0 = (gradP P 0 7 / gradP P 0 1) * (gradP P 0 1 / gradP P 0 0) := by
        have := hgrad_ne 0 1; field_simp
      rw [hmul, h71, hmu11_1, h10_grad]
      simp only [c7, map_mul]
      field_simp
    change Polynomial.aeval (solCoord P 11) q0 * Polynomial.aeval (toRat (X 0)) p0 * gradP P 0 7 -
        algebraMap K (RatF (Fin 11) K) c7 * Polynomial.aeval (solCoord P 11) p0 *
          Polynomial.aeval (toRat (X 0)) q0 * gradP P 0 0 = 0
    have hg0 := hgrad_ne 0 0
    field_simp at h70
    linear_combination h70
  let c : Fin 8 → K := fun s ↦
    if h : s.val < 7 then cs ⟨s.val, h⟩ * ks ⟨s.val, h⟩ else c7
  refine ⟨p0, q0, c, hp0, hq0, ?_, ?_, ?_⟩
  · simp [c, cs, ks, div_self (hG0_ne 0 0)]
  · intro s
    simp only [c]
    split_ifs with h
    · exact mul_ne_zero (hcs_ne _) (hks_ne _)
    · exact hc7_ne
  · intro s
    by_cases h : s.val < 7
    · let s7 : Fin 7 := ⟨s.val, h⟩
      have hse : s = ⟨s7.val, by omega⟩ := by ext; rfl
      have hc_eq : c s = cs s7 * ks s7 := by simp [c, h, s7]
      rw [hc_eq,
        show liftPoly8 s q0 = liftPoly8 ⟨s7.val, by omega⟩ q0 from congrArg (fun t ↦ liftPoly8 t q0) hse,
        show liftPoly8 s p0 = liftPoly8 ⟨s7.val, by omega⟩ p0 from congrArg (fun t ↦ liftPoly8 t p0) hse,
        show pderiv s P = pderiv ⟨s7.val, by omega⟩ P from congrArg (fun t ↦ pderiv t P) hse]
      exact hdvd_06 s7
    · have hs7 : s = 7 := by ext; omega
      subst hs7
      have hc_eq : c 7 = c7 := by simp [c]
      rw [hc_eq]; exact hdvd_7

/-! ## Step 4: Infinite Möbius symmetry family from `s = 1`, dichotomy, and `IrrClass` -/

/-- `rayleigh 0 1 P ≠ 0` for any irreducible full-support multi-affine polynomial `P`. -/
private theorem rayleigh_zero_one_ne_zero {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ) :
    rayleigh 0 1 P ≠ 0 := by
  intro h0
  have hdvd : P ∣ pderiv 0 P * pderiv 1 P :=
    ⟨pderiv 0 (pderiv 1 P), by
      unfold rayleigh at h0; linear_combination h0⟩
  have hnot : ∀ s : Fin 8, ¬ P ∣ pderiv s P := fun s ⟨U, hU⟩ ↦ by
    have hP0 : P ≠ 0 := hirr.ne_zero
    have hsP : s ∈ P.vars := by rw [hvars]; exact mem_univ s
    have hdegP : P.degreeOf s = 1 := degreeOf_eq_one_of_mem_vars hMA hsP
    have hdeg_dp : (pderiv s P).degreeOf s = 0 :=
      not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (notMem_vars_pderiv_of_deg_le_one (hMA s)))
    by_cases hU0 : U = 0
    · rw [hU0, mul_zero] at hU
      have hP_split := eq_pderiv_mul_X_add_of_deg_le_one (hMA s)
      rw [hU, zero_mul, zero_add] at hP_split
      exact notMem_vars_evalVarZero s P (hP_split ▸ hsP)
    · have hd := congrArg (degreeOf s) hU
      rw [degreeOf_mul_eq_add hP0 hU0, hdeg_dp, hdegP] at hd
      omega
  exact (hirr.prime.dvd_or_dvd hdvd).elim (hnot 0) (hnot 1)

/-- Bilinear expansion of a multi-affine `P` in `(X 0, X 1)`:
`P = a * X 0 * X 1 + b * X 0 + c * X 1 + d`, with `a, b, c, d` free of `{0, 1}` and
`rayleigh 0 1 P = b * c - a * d`. -/
private theorem bilinear_zero_one {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) :
    ∃ a b c d : MvPolynomial (Fin 8) K,
      (0 : Fin 8) ∉ a.vars ∧ (1 : Fin 8) ∉ a.vars ∧
      (0 : Fin 8) ∉ b.vars ∧ (1 : Fin 8) ∉ b.vars ∧
      (0 : Fin 8) ∉ c.vars ∧ (1 : Fin 8) ∉ c.vars ∧
      (0 : Fin 8) ∉ d.vars ∧ (1 : Fin 8) ∉ d.vars ∧
      P = a * X 0 * X 1 + b * X 0 + c * X 1 + d ∧
      rayleigh 0 1 P = b * c - a * d := by
  let P1 := pderiv 1 P
  let P0 := evalVarZero 1 P
  have hP1_MA : P1.degreeOf 0 ≤ 1 := (degreeOf_pderiv_le_self 1 0 P).trans (hMA 0)
  have hP0_MA : P0.degreeOf 0 ≤ 1 := by
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    rw [mem_support_iff, coeff_evalVarZero] at hm
    split_ifs at hm with hm1
    · exact (degreeOf_eq_sup 0 P ▸
        Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n 0) (mem_support_iff.mpr hm)).trans (hMA 0)
    · exact absurd rfl hm
  let a := pderiv 0 P1
  let c := evalVarZero 0 P1
  let b := pderiv 0 P0
  let d := evalVarZero 0 P0
  have ha0 : (0 : Fin 8) ∉ a.vars := notMem_vars_pderiv_of_deg_le_one hP1_MA
  have ha1 : (1 : Fin 8) ∉ a.vars := fun h ↦
    notMem_vars_pderiv_of_deg_le_one (hMA 1) (vars_pderiv_subset 0 P1 h)
  have hb0 : (0 : Fin 8) ∉ b.vars := notMem_vars_pderiv_of_deg_le_one hP0_MA
  have hb1 : (1 : Fin 8) ∉ b.vars := fun h ↦
    notMem_vars_evalVarZero 1 P (vars_pderiv_subset 0 P0 h)
  have hc0 : (0 : Fin 8) ∉ c.vars := notMem_vars_evalVarZero 0 P1
  have hc1 : (1 : Fin 8) ∉ c.vars := fun h ↦
    notMem_vars_pderiv_of_deg_le_one (hMA 1) (vars_evalVarZero_subset 0 P1 h)
  have hd0 : (0 : Fin 8) ∉ d.vars := notMem_vars_evalVarZero 0 P0
  have hd1 : (1 : Fin 8) ∉ d.vars := fun h ↦
    notMem_vars_evalVarZero 1 P (vars_evalVarZero_subset 0 P0 h)
  have hP_eq : P = a * X 0 * X 1 + b * X 0 + c * X 1 + d := by
    have h1 := eq_pderiv_mul_X_add_of_deg_le_one (hMA 1)
    have h2 := eq_pderiv_mul_X_add_of_deg_le_one hP1_MA
    have h3 := eq_pderiv_mul_X_add_of_deg_le_one hP0_MA
    change P = P1 * X 1 + P0 at h1
    change P1 = a * X 0 + c at h2
    change P0 = b * X 0 + d at h3
    rw [h1, h2, h3]; ring
  have hd0P : pderiv 0 P = a * X 1 + b := by
    conv_lhs => rw [hP_eq]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_eq_zero_of_notMem_vars ha0,
      pderiv_eq_zero_of_notMem_vars hb0, pderiv_eq_zero_of_notMem_vars hc0,
      pderiv_eq_zero_of_notMem_vars hd0, pderiv_X, Pi.single_apply, ↓reduceIte,
      show (1 : Fin 8) ≠ 0 by decide, mul_one, mul_zero, add_zero, zero_add]
    ring
  have hd1P : pderiv 1 P = a * X 0 + c := by
    conv_lhs => rw [hP_eq]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_eq_zero_of_notMem_vars ha1,
      pderiv_eq_zero_of_notMem_vars hb1, pderiv_eq_zero_of_notMem_vars hc1,
      pderiv_eq_zero_of_notMem_vars hd1, pderiv_X, Pi.single_apply, ↓reduceIte,
      show (0 : Fin 8) ≠ 1 by decide, mul_one, mul_zero, add_zero]
  have hd01P : pderiv 0 (pderiv 1 P) = a := by
    rw [hd1P]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_eq_zero_of_notMem_vars ha0,
      pderiv_eq_zero_of_notMem_vars hc0, pderiv_X, Pi.single_apply, ↓reduceIte,
      mul_one, mul_zero, add_zero]
  refine ⟨a, b, c, d, ha0, ha1, hb0, hb1, hc0, hc1, hd0, hd1, hP_eq, ?_⟩
  unfold rayleigh
  rw [hd01P, hd0P, hd1P]
  conv_lhs => rw [hP_eq]
  ring

/-- **Case A (additive)**: if `PolyMA P̃`, `Irreducible P̃`, `P̃.vars = univ`, `GenericAgree (evalP P̃)`,
and `P̃ ∣ pderiv s P̃ - C (c s) * pderiv 0 P̃` for all `s`, then `P̃.totalDegree ≤ 1`, hence `IrrClass P̃`. -/
private theorem irrClass_of_additive_pde [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    {c : Fin 8 → K} (hdiv : ∀ s : Fin 8, P ∣ pderiv s P - C (c s) * pderiv 0 P) :
    IrrClass P := by
  have hP0 : P ≠ 0 := hirr.ne_zero
  -- First, total degree of `pderiv s P - C (c s) * pderiv 0 P` is strictly `< P.totalDegree`!
  have htd_pderiv : ∀ (s : Fin 8) (Q : MvPolynomial (Fin 8) K),
      (pderiv s Q).totalDegree + 1 ≤ Q.totalDegree ∨ pderiv s Q = 0 := by
    intro s Q
    by_cases h0 : pderiv s Q = 0
    · right; exact h0
    · left
      have hne : (pderiv s Q).support.Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr h0)
      obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup (pderiv s Q).support hne
        (fun n : Fin 8 →₀ ℕ ↦ n.sum fun _ e ↦ e)
      have hdeg_eq : (pderiv s Q).totalDegree = m.sum fun _ e ↦ e := by
        rw [totalDegree, hmax]
      rw [mem_support_iff, coeff_pderiv] at hm
      have hnz : Q.coeff (m + Finsupp.single s 1) ≠ 0 := left_ne_zero_of_mul hm
      have hle : (m + Finsupp.single s 1 : Fin 8 →₀ ℕ).sum (fun _ e ↦ e) ≤ Q.totalDegree :=
        Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n.sum fun _ e ↦ e) (mem_support_iff.mpr hnz)
      have hsum : (m + Finsupp.single s 1 : Fin 8 →₀ ℕ).sum (fun _ e ↦ e) =
          (m.sum fun _ e ↦ e) + 1 := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      omega
  have hpd_eq : ∀ s : Fin 8, pderiv s P = C (c s) * pderiv 0 P := fun s ↦ by
    obtain ⟨Q, hQ⟩ := hdiv s
    by_cases hQ0 : Q = 0
    · rw [hQ0, mul_zero] at hQ; exact sub_eq_zero.mp hQ
    · exfalso
      have htd_lhs : (pderiv s P - C (c s) * pderiv 0 P).totalDegree + 1 ≤ P.totalDegree ∨
          pderiv s P - C (c s) * pderiv 0 P = 0 := by
        by_cases h0 : pderiv s P - C (c s) * pderiv 0 P = 0
        · right; exact h0
        · left
          have hsub : (pderiv s P - C (c s) * pderiv 0 P).totalDegree ≤
              max (pderiv s P).totalDegree (C (c s) * pderiv 0 P).totalDegree :=
            totalDegree_sub _ _
          have h1 : (pderiv s P).totalDegree + 1 ≤ P.totalDegree ∨ pderiv s P = 0 := htd_pderiv s P
          have h2 : (pderiv 0 P).totalDegree + 1 ≤ P.totalDegree ∨ pderiv 0 P = 0 := htd_pderiv 0 P
          have hP_pos : 1 ≤ P.totalDegree := by
            have h0v : (0 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 0
            obtain ⟨m, hm, hm0⟩ := (mem_vars_iff_mem_support 0).mp h0v
            have hle := Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n.sum fun _ e ↦ e) hm
            have h1' : 1 ≤ m.sum fun _ e ↦ e := by
              rw [Finsupp.sum]
              exact (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm0)).trans_le
                (Finset.single_le_sum (f := fun i ↦ m i) (fun _ _ ↦ Nat.zero_le _) hm0)
            exact h1'.trans hle
          have hle1 : (pderiv s P).totalDegree + 1 ≤ P.totalDegree := by
            rcases h1 with h | h
            · exact h
            · rw [h, totalDegree_zero]; exact hP_pos
          have hle2 : (C (c s) * pderiv 0 P).totalDegree + 1 ≤ P.totalDegree := by
            have hC : (C (c s) * pderiv 0 P).totalDegree ≤ (pderiv 0 P).totalDegree :=
              (totalDegree_mul _ _).trans (by simp)
            rcases h2 with h | h
            · omega
            · rw [h, mul_zero, totalDegree_zero]; exact hP_pos
          omega
      rcases htd_lhs with hlt | h0
      · -- `totalDegree (P * Q) ≥ totalDegree P` (in fact `= totalDegree P + totalDegree Q` over a field!)
        -- Wait: we only need `totalDegree (P * Q) ≥ totalDegree P` for `Q ≠ 0`!
        -- Prove via `eval` on a line `t ↦ z * t`: top-degree homogeneous part of `P * Q` is product of
        -- top-degree homogeneous parts of `P` and `Q` (domain!).
        have htd_mul : P.totalDegree ≤ (P * Q).totalDegree := by
          -- Embed `MvPolynomial (Fin 8) K →+* Polynomial (MvPolynomial (Fin 8) K)` via `X i ↦ X i * T`!
          let ψ : MvPolynomial (Fin 8) K →+* Polynomial (MvPolynomial (Fin 8) K) :=
            MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
              (fun i ↦ Polynomial.C (X i) * Polynomial.X)
          have hψ_eval : ∀ r : MvPolynomial (Fin 8) K, Polynomial.eval 1 (ψ r) = r := by
            intro r
            induction r using MvPolynomial.induction_on with
            | C a => simp [ψ]
            | add a b ha hb => simp only [map_add, Polynomial.eval_add, ha, hb]
            | mul_X a i ih =>
              simp only [map_mul, Polynomial.eval_mul, ih]
              rw [show ψ (X i) = Polynomial.C (X i) * Polynomial.X from eval₂Hom_X' _ _ i]
              simp
          have hψ_ne : ∀ r : MvPolynomial (Fin 8) K, r ≠ 0 → ψ r ≠ 0 := fun r hr h0 ↦
            hr (by rw [← hψ_eval r, h0, Polynomial.eval_zero])
          have hψ_mon : ∀ (m : Fin 8 →₀ ℕ) (a : K),
              ψ (monomial m a) = Polynomial.C (monomial m a) * Polynomial.X ^ (m.sum fun _ e ↦ e) := by
            intro m a
            simp only [ψ, eval₂Hom_monomial, RingHom.comp_apply]
            have hprod : m.prod (fun i e ↦ (Polynomial.C (X i : MvPolynomial (Fin 8) K) * Polynomial.X) ^ e) =
                Polynomial.C (monomial m 1) * Polynomial.X ^ (m.sum fun _ e ↦ e) := by
              rw [Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
              simp only [mul_pow, ← map_pow]
              rw [Finset.prod_mul_distrib, ← map_prod, monomial_eq, C_1, one_mul, Finsupp.prod]
            rw [hprod, ← mul_assoc, ← Polynomial.C_mul, C_mul_monomial, mul_one]
          have hψ_deg : ∀ r : MvPolynomial (Fin 8) K, (ψ r).natDegree = r.totalDegree := by
            intro r
            by_cases hr : r = 0
            · subst hr; simp
            · have hcoeff : ∀ k : ℕ, (ψ r).coeff k =
                  ∑ m ∈ r.support.filter (fun m ↦ (m.sum fun _ e ↦ e) = k), monomial m (r.coeff m) := by
                intro k
                conv_lhs => rw [as_sum r, map_sum]
                rw [Polynomial.finsetSum_coeff]
                rw [← Finset.sum_filter_add_sum_filter_not r.support (fun m ↦ (m.sum fun _ e ↦ e) = k)]
                have h1 : ∀ m ∈ r.support.filter (fun m ↦ (m.sum fun _ e ↦ e) = k),
                    (ψ (monomial m (r.coeff m))).coeff k = monomial m (r.coeff m) := fun m hm ↦ by
                  have hmk := (Finset.mem_filter.mp hm).2
                  rw [hψ_mon, Polynomial.coeff_C_mul_X_pow, ite_eq_left hmk.symm]
                have h2 : ∀ m ∈ r.support.filter (fun m ↦ ¬ (m.sum fun _ e ↦ e) = k),
                    (ψ (monomial m (r.coeff m))).coeff k = 0 := fun m hm ↦ by
                  have hmk := (Finset.mem_filter.mp hm).2
                  rw [hψ_mon, Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hmk)]
                rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const_zero, add_zero]
              apply le_antisymm
              · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
                rw [hcoeff]
                have hempty : r.support.filter (fun m ↦ (m.sum fun _ e ↦ e) = k) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  intro m hm heq
                  have hle := Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n.sum fun _ e ↦ e) hm
                  change (m.sum fun _ e ↦ e) ≤ r.totalDegree at hle
                  omega
                rw [hempty, Finset.sum_empty]
              · have hne : r.support.Nonempty :=
                  Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hr)
                obtain ⟨m0, hm0, hmax⟩ := Finset.exists_mem_eq_sup r.support hne
                  (fun m : Fin 8 →₀ ℕ ↦ m.sum fun _ e ↦ e)
                have hm0d : (m0.sum fun _ e ↦ e) = r.totalDegree := by rw [totalDegree, hmax]
                refine Polynomial.le_natDegree_of_ne_zero fun h0 ↦ ?_
                have hce := congrArg (fun f : MvPolynomial (Fin 8) K ↦ f.coeff m0) h0
                rw [hcoeff, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero] at hce
                have hterm : ∀ m ∈ r.support.filter (fun m ↦ (m.sum fun _ e ↦ e) = r.totalDegree),
                    (monomial m (r.coeff m)).coeff m0 = if m = m0 then r.coeff m else 0 := fun m _ ↦ by
                  rw [coeff_monomial]
                rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
                  ite_eq_left (Finset.mem_filter.mpr ⟨hm0, hm0d⟩)] at hce
                exact mem_support_iff.mp hm0 hce
          rw [← hψ_deg (P * Q), map_mul, Polynomial.natDegree_mul (hψ_ne P hP0) (hψ_ne Q hQ0),
            hψ_deg P]
          omega
        rw [hQ] at hlt
        omega
      · rw [h0] at hQ
        exact mul_ne_zero hP0 hQ0 hQ.symm
  -- Now ALL second partial derivatives vanish (`pderiv i (pderiv j P) = 0`), forcing `P.totalDegree ≤ 1`!
  have hpd2 : ∀ i j : Fin 8, pderiv i (pderiv j P) = 0 := fun i j ↦ by
    have h00 : pderiv 0 (pderiv 0 P) = 0 :=
      pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_deg_le_one (hMA 0))
    rw [hpd_eq j]
    simp only [Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero]
    rw [MvPolynomial.pderiv_comm i 0, hpd_eq i]
    simp only [Derivation.leibniz, smul_eq_mul, pderiv_C, h00, mul_zero, add_zero]
  have hdeg1 : P.totalDegree ≤ 1 := by
    rw [totalDegree]
    refine Finset.sup_le fun m hm ↦ ?_
    by_contra hgt
    push Not at hgt
    -- Every `m i ≤ 1` since `PolyMA P`, so `m.sum ≥ 2` means there exist distinct `i ≠ j` in `m.support`!
    have hcard : 2 ≤ m.support.card := by
      have hle : m.sum (fun _ e ↦ e) ≤ ∑ v ∈ m.support, (1 : ℕ) := by
        rw [Finsupp.sum]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        exact (degreeOf_eq_sup v P ▸
          Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v) hm).trans (hMA v)
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle
      omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < m.support.card)
    have hmi : m i = 1 := by
      have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hle := (degreeOf_eq_sup i P ▸
        Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n i) hm).trans (hMA i)
      omega
    have hmj : m j = 1 := by
      have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      have hle := (degreeOf_eq_sup j P ▸
        Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n j) hm).trans (hMA j)
      omega
    let m' : Fin 8 →₀ ℕ := m - Finsupp.single i 1 - Finsupp.single j 1
    have h0 := congrArg (fun f : MvPolynomial (Fin 8) K ↦ f.coeff m') (hpd2 i j)
    rw [AddMonoidAlgebra.coeff_zero, coeff_pderiv, coeff_pderiv] at h0
    have hadd : m' + Finsupp.single i 1 + Finsupp.single j 1 = m := by
      ext v
      by_cases hvi : v = i
      · subst hvi; simp [m', hmi, Finsupp.single_eq_of_ne hij]
      · by_cases hvj : v = j
        · subst hvj; simp [m', hmj, Finsupp.single_eq_of_ne (Ne.symm hij)]
        · simp [m', Finsupp.single_eq_of_ne hvi, Finsupp.single_eq_of_ne hvj]
    have hm'i : m' i = 0 := by simp [m', hmi, Finsupp.single_eq_of_ne hij]
    have hm'j : (m' + Finsupp.single i 1 : Fin 8 →₀ ℕ) j = 0 := by
      simp [m', hmj, Finsupp.single_eq_of_ne (Ne.symm hij)]
    rw [hadd, hm'i, hm'j] at h0
    simp only [Nat.cast_zero, zero_add, mul_one] at h0
    exact mem_support_iff.mp hm h0
  exact irrClass_of_totalDegree_le_one hdeg1 hvars hGA

/-- **Case B (multiplicative)**: if `PolyMA P̃`, `Irreducible P̃`, `P̃.vars = univ`, `GenericAgree (evalP P̃)`,
and `P̃ ∣ X s * pderiv s P̃ - C (c s) * X 0 * pderiv 0 P̃` for all `s`, then `P̃ = C a * compBinom S κ`,
hence `IrrClass P̃`. -/
private theorem irrClass_of_multiplicative_pde [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    {c : Fin 8 → K} (hdiv : ∀ s : Fin 8, P ∣ X s * pderiv s P - C (c s) * (X 0 * pderiv 0 P)) :
    IrrClass P := by
  have hP0 : P ≠ 0 := hirr.ne_zero
  -- Coefficient of `X s * pderiv s P` at `m` is `(m s : K) * P.coeff m`!
  have hcoeff_euler : ∀ (s : Fin 8) (m : Fin 8 →₀ ℕ),
      (X s * pderiv s P).coeff m = (m s : K) * P.coeff m := by
    intro s m
    rw [mul_comm, MvPolynomial.coeff_mul_X']
    by_cases hms : m s = 0
    · have hns : s ∉ m.support := by simp [Finsupp.mem_support_iff, hms]
      rw [ite_eq_right hns, hms, Nat.cast_zero, zero_mul]
    · have hmem : s ∈ m.support := Finsupp.mem_support_iff.mpr hms
      rw [ite_eq_left hmem, coeff_pderiv]
      have hadd : m - Finsupp.single s 1 + Finsupp.single s 1 = m := by
        ext v
        by_cases hv : v = s
        · subst hv; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hv]
      have hsub : ((m - Finsupp.single s 1 : Fin 8 →₀ ℕ) s : K) + 1 = (m s : K) := by
        rw [← Nat.cast_succ]
        congr 1
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      rw [hadd, hsub, mul_comm]
  -- For each `s`, `X s * pderiv s P - C (c s) * (X 0 * pderiv 0 P)` has degree `≤ 1` in every variable
  -- `v` AND `totalDegree ≤ P.totalDegree`, so the quotient `Q` in `= P * Q` MUST be a constant `C (lam s)`!
  have hlam : ∀ s : Fin 8, ∃ lam : K,
      X s * pderiv s P - C (c s) * (X 0 * pderiv 0 P) = C lam * P := by
    intro s
    obtain ⟨Q, hQ⟩ := hdiv s
    by_cases hQ0 : Q = 0
    · refine ⟨0, ?_⟩; rw [hQ, hQ0, mul_zero, map_zero, zero_mul]
    · have hQ_vars : Q.vars = ∅ := by
        ext v; simp only [Finset.notMem_empty, iff_false]
        intro hv
        have hdegQ : 1 ≤ Q.degreeOf v := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hv)
        have hdegP : P.degreeOf v = 1 :=
          degreeOf_eq_one_of_mem_vars hMA (by rw [hvars]; exact mem_univ v)
        have hdeg_lhs : (X s * pderiv s P - C (c s) * (X 0 * pderiv 0 P)).degreeOf v ≤ 1 := by
          rw [degreeOf_eq_sup]
          refine Finset.sup_le fun m hm ↦ ?_
          rw [mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul,
            hcoeff_euler s m, hcoeff_euler 0 m] at hm
          have hPm : P.coeff m ≠ 0 := fun h0 ↦ hm (by rw [h0]; ring)
          exact (degreeOf_eq_sup v P ▸
            Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v) (mem_support_iff.mpr hPm)).trans (hMA v)
        have hdeg_rhs : (P * Q).degreeOf v = P.degreeOf v + Q.degreeOf v :=
          degreeOf_mul_eq_add hP0 hQ0 v
        rw [hQ, hdeg_rhs, hdegP] at hdeg_lhs
        omega
      refine ⟨Q.coeff 0, ?_⟩
      conv_lhs => rw [hQ, eq_C_of_vars_empty hQ_vars, mul_comm]
  -- Read off the support equation: for every `m₁, m₂ ∈ P.support`, `m₁ 0 = m₂ 0 → m₁ = m₂`!
  have hsame0 : ∀ m₁ ∈ P.support, ∀ m₂ ∈ P.support, m₁ 0 = m₂ 0 → m₁ = m₂ := by
    intro m₁ hm₁ m₂ hm₂ h0eq
    ext s
    obtain ⟨lam, hlam_s⟩ := hlam s
    have h1 := congrArg (fun f : MvPolynomial (Fin 8) K ↦ f.coeff m₁) hlam_s
    have h2 := congrArg (fun f : MvPolynomial (Fin 8) K ↦ f.coeff m₂) hlam_s
    simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, hcoeff_euler] at h1 h2
    have hm1_ne : P.coeff m₁ ≠ 0 := mem_support_iff.mp hm₁
    have hm2_ne : P.coeff m₂ ≠ 0 := mem_support_iff.mp hm₂
    have he1 : (m₁ s : K) - c s * (m₁ 0 : K) = lam :=
      mul_right_cancel₀ hm1_ne (by linear_combination h1)
    have he2 : (m₂ s : K) - c s * (m₂ 0 : K) = lam :=
      mul_right_cancel₀ hm2_ne (by linear_combination h2)
    have hcast : (m₁ s : K) = (m₂ s : K) := by rw [h0eq] at he1; linear_combination he1 - he2
    exact Nat.cast_injective hcast
  -- Every `m ∈ P.support` has `m v ≤ 1` for all `v`.
  have hm_le1 : ∀ m ∈ P.support, ∀ v : Fin 8, m v = 0 ∨ m v = 1 := fun m hm v ↦ by
    have hle := (degreeOf_eq_sup v P ▸
      Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v) hm).trans (hMA v)
    omega
  -- `P.support` has an element `m₁` with `m₁ 0 = 1` (since `0 ∈ P.vars`) AND an element `m₀` with
  -- `m₀ 0 = 0` (otherwise `X 0 ∣ P`, contradicting `Irreducible P` since `1 ∈ P.vars`)!
  obtain ⟨m₁, hm₁, hm₁0⟩ : ∃ m₁ ∈ P.support, m₁ 0 = 1 := by
    have h0v : (0 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 0
    obtain ⟨m, hm, hm0⟩ := (mem_vars_iff_mem_support (0 : Fin 8)).mp h0v
    have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm0)
    rcases hm_le1 m hm 0 with h0 | h1
    · omega
    · exact ⟨m, hm, h1⟩
  obtain ⟨m₀, hm₀, hm₀0⟩ : ∃ m₀ ∈ P.support, m₀ 0 = 0 := by
    by_contra hno
    push Not at hno
    have hdvd0 : X (0 : Fin 8) ∣ P := by
      have h0eq : evalVarZero 0 P = 0 := by
        ext m; rw [coeff_evalVarZero, AddMonoidAlgebra.coeff_zero]
        split_ifs with hm0
        · by_contra hnz; exact hno m (mem_support_iff.mpr hnz) hm0
        · rfl
      have hP_split := eq_pderiv_mul_X_add_of_deg_le_one (hMA 0)
      rw [h0eq, add_zero] at hP_split
      exact ⟨pderiv 0 P, by rw [mul_comm]; exact hP_split⟩
    obtain ⟨Q, hQ⟩ := hdvd0
    rcases hirr.isUnit_or_isUnit hQ with hu1 | hu2
    · have := vars_eq_empty_of_isUnit hu1; simp [vars_X] at this
    · have hQ_v := vars_eq_empty_of_isUnit hu2
      have h1 : (1 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 1
      rw [hQ] at h1
      have hsub := vars_mul (X 0) Q h1
      simp [vars_X, hQ_v] at hsub
  have hsupp_eq : P.support = {m₀, m₁} := by
    ext m
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hm
      rcases hm_le1 m hm 0 with h0 | h1
      · left; exact hsame0 m hm m₀ hm₀ (h0.trans hm₀0.symm)
      · right; exact hsame0 m hm m₁ hm₁ (h1.trans hm₁0.symm)
    · rintro (rfl | rfl)
      · exact hm₀
      · exact hm₁
  -- Check `m₀ v` and `m₁ v` are complementary (`m₀ v + m₁ v = 1`) for every `v : Fin 8`!
  have hcomp : ∀ v : Fin 8, m₀ v + m₁ v = 1 := by
    intro v
    rcases hm_le1 m₀ hm₀ v with h0 | h0 <;> rcases hm_le1 m₁ hm₁ v with h1 | h1
    · exfalso
      have hv : v ∈ P.vars := by rw [hvars]; exact mem_univ v
      obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
      rw [hsupp_eq, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact Finsupp.mem_support_iff.mp hmv h0
      · exact Finsupp.mem_support_iff.mp hmv h1
    · omega
    · omega
    · exfalso
      have hdvdv : X v ∣ P := by
        have h0eq : evalVarZero v P = 0 := by
          ext m; rw [coeff_evalVarZero, AddMonoidAlgebra.coeff_zero]
          split_ifs with hmv
          · by_contra hnz
            have hm : m ∈ P.support := mem_support_iff.mpr hnz
            rw [hsupp_eq, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl <;> omega
          · rfl
        have hP_split := eq_pderiv_mul_X_add_of_deg_le_one (hMA v)
        rw [h0eq, add_zero] at hP_split
        exact ⟨pderiv v P, by rw [mul_comm]; exact hP_split⟩
      obtain ⟨Q, hQ⟩ := hdvdv
      rcases hirr.isUnit_or_isUnit hQ with hu1 | hu2
      · have := vars_eq_empty_of_isUnit hu1; simp [vars_X] at this
      · have hQ_v := vars_eq_empty_of_isUnit hu2
        have hother : ∃ w : Fin 8, w ≠ v := by
          by_cases hv0 : v = 0
          · exact ⟨1, by rw [hv0]; decide⟩
          · exact ⟨0, Ne.symm hv0⟩
        obtain ⟨w, hw⟩ := hother
        have hwP : w ∈ P.vars := by rw [hvars]; exact mem_univ w
        rw [hQ] at hwP
        have hsub := vars_mul (X v) Q hwP
        simp [vars_X, hQ_v] at hsub
        exact hw hsub
  -- Pick `S = {v | m_hi v = 1}` where `m_hi ∈ {m₀, m₁}` is the one with `m_hi 7 = 1`!
  have hne01 : m₀ ≠ m₁ := fun h ↦ by have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f 0) h; omega
  have hP_two : P = monomial m₀ (P.coeff m₀) + monomial m₁ (P.coeff m₁) := by
    conv_lhs => rw [as_sum P]
    rw [hsupp_eq, Finset.sum_pair hne01]
  have hmon_prod : ∀ m : Fin 8 →₀ ℕ, (∀ v, m v = 0 ∨ m v = 1) →
      monomial m (1 : K) = ∏ v ∈ Finset.univ.filter (fun v ↦ m v = 1), X v := by
    intro m hm
    rw [monomial_eq, C_1, one_mul, Finsupp.prod]
    have hsupp : m.support = Finset.univ.filter (fun v ↦ m v = 1) := by
      ext v; simp only [Finsupp.mem_support_iff, Finset.mem_filter, mem_univ, true_and]
      rcases hm v with h | h <;> simp [h]
    rw [hsupp]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    rw [(Finset.mem_filter.mp hv).2, pow_one]
  -- Helper: finish from `P = C a * compBinom S κ`!
  have hfinish : ∀ (S : Finset (Fin 8)) (a κ : K), (7 : Fin 8) ∈ S → a ≠ 0 → κ ≠ 0 →
      P = C a * compBinom S κ → IrrClass P := by
    intro S a κ h7S ha hκ hPeq
    have hGA_cb : GenericAgree (evalP (compBinom S κ)) := by
      have heq : U0DeclEquiv (evalP P) (evalP (compBinom S κ)) := by
        rw [hPeq]
        exact Relation.EqvGen.symm _ _ (u0DeclEquiv_C_mul (polyMA_compBinom S κ) ha)
      exact (genericAgree_iff_of_u0DeclEquiv heq).mp hGA
    obtain ⟨rep, hrep, hU⟩ := irrClass_of_compBinom h7S hκ hGA_cb
    refine ⟨rep, hrep, Relation.EqvGen.trans _ _ _ ?_ hU⟩
    rw [hPeq]
    exact Relation.EqvGen.symm _ _ (u0DeclEquiv_C_mul (polyMA_compBinom S κ) ha)
  rcases hm_le1 m₀ hm₀ 7 with h07 | h07
  · have h17 : m₁ 7 = 1 := by have := hcomp 7; omega
    let S : Finset (Fin 8) := Finset.univ.filter (fun v ↦ m₁ v = 1)
    have hSc : Sᶜ = Finset.univ.filter (fun v ↦ m₀ v = 1) := by
      ext v; simp only [S, Finset.mem_compl, Finset.mem_filter, mem_univ, true_and]
      have := hcomp v; rcases hm_le1 m₀ hm₀ v with h | h <;> rcases hm_le1 m₁ hm₁ v with h' | h' <;> omega
    have ha : P.coeff m₁ ≠ 0 := mem_support_iff.mp hm₁
    have hb : P.coeff m₀ ≠ 0 := mem_support_iff.mp hm₀
    refine hfinish S (P.coeff m₁) (-(P.coeff m₀ / P.coeff m₁))
      (Finset.mem_filter.mpr ⟨mem_univ 7, h17⟩) ha (neg_ne_zero.mpr (div_ne_zero hb ha)) ?_
    conv_lhs => rw [hP_two]
    rw [compBinom, hSc, ← hmon_prod m₁ (hm_le1 m₁ hm₁), ← hmon_prod m₀ (hm_le1 m₀ hm₀),
      mul_sub, ← mul_assoc, ← C_mul, C_mul_monomial, C_mul_monomial, mul_one, mul_one]
    have h1 : P.coeff m₁ * -(P.coeff m₀ / P.coeff m₁) = -P.coeff m₀ := by field_simp
    rw [h1, show monomial m₀ (-P.coeff m₀) = -monomial m₀ (P.coeff m₀) by simp, sub_neg_eq_add,
      add_comm]
  · have h17 : m₁ 7 = 0 := by have := hcomp 7; omega
    let S : Finset (Fin 8) := Finset.univ.filter (fun v ↦ m₀ v = 1)
    have hSc : Sᶜ = Finset.univ.filter (fun v ↦ m₁ v = 1) := by
      ext v; simp only [S, Finset.mem_compl, Finset.mem_filter, mem_univ, true_and]
      have := hcomp v; rcases hm_le1 m₀ hm₀ v with h | h <;> rcases hm_le1 m₁ hm₁ v with h' | h' <;> omega
    have ha : P.coeff m₀ ≠ 0 := mem_support_iff.mp hm₀
    have hb : P.coeff m₁ ≠ 0 := mem_support_iff.mp hm₁
    refine hfinish S (P.coeff m₀) (-(P.coeff m₁ / P.coeff m₀))
      (Finset.mem_filter.mpr ⟨mem_univ 7, h07⟩) ha (neg_ne_zero.mpr (div_ne_zero hb ha)) ?_
    conv_lhs => rw [hP_two]
    rw [compBinom, hSc, ← hmon_prod m₀ (hm_le1 m₀ hm₀), ← hmon_prod m₁ (hm_le1 m₁ hm₁),
      mul_sub, ← mul_assoc, ← C_mul, C_mul_monomial, C_mul_monomial, mul_one, mul_one]
    have h1 : P.coeff m₀ * -(P.coeff m₁ / P.coeff m₀) = -P.coeff m₁ := by field_simp
    rw [h1, show monomial m₁ (-P.coeff m₁) = -monomial m₁ (P.coeff m₁) by simp, sub_neg_eq_add]

/-! ## Main Theorem `(T0)`: `ZeroFirstOrderType P → IrrClass P` -/

/-- **Theorem `(T0)` (Uniform First-Order Type Classification)**:
Over an algebraically closed field of characteristic `0`, every irreducible, full-support,
multi-affine GA cube rule `P` of uniform first-order type (`ρ₁(P) = 0`) lies in `IrrClass P`.

Direct proof without the jet tower (`CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`). -/
theorem irrClass_of_zeroFirstOrderType [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    (hT0 : ZeroFirstOrderType P) : IrrClass P := by
  classical
  have _ : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨p, q, c, hp, hq, hc0, hc_ne, hdiv⟩ :=
    exists_common_oneForm_of_zeroFirstOrderType hirr hMA hvars hGA hT0
  obtain ⟨a, b, c', d, ha0, ha1, hb0, hb1, hc0', hc1', hd0, hd1, hP_bil, hray_eq⟩ :=
    bilinear_zero_one hMA
  have hray_ne : rayleigh 0 1 P ≠ 0 := rayleigh_zero_one_ne_zero hirr hMA hvars
  -- For any `z : Fin 8 → K` with `eval z (rayleigh 0 1 P) ≠ 0`, define the Möbius map
  -- `M z := (-eval z b, -eval z d, eval z a, eval z c')` with `gdet (M z) = -eval z (rayleigh 0 1 P)`.
  let M : (Fin 8 → K) → K × K × K × K := fun z ↦
    (-MvPolynomial.eval z b, -MvPolynomial.eval z d, MvPolynomial.eval z a, MvPolynomial.eval z c')
  have hM_det : ∀ z, gdet (M z) = -MvPolynomial.eval z (rayleigh 0 1 P) := fun z ↦ by
    simp only [M, gdet, hray_eq, map_sub, map_mul]; ring
  -- Show that `M z` scales the 1-form `(p/q) dt` by `-(c 1)⁻¹`!
  have hM_scale : ∀ z, gdet (M z) ≠ 0 →
      mobPullPoly (degBound p q - 2) (M z) p * Polynomial.C (gdet (M z)) * q =
        Polynomial.C (-(c 1)⁻¹) * (mobPullPoly (degBound p q) (M z) q * p) := by
    intro z hdet
    set g := M z
    set D := degBound p q
    have hD2 : p.natDegree ≤ D - 2 := by simp only [D, degBound]; omega
    have hDq : q.natDegree ≤ D := by simp only [D, degBound]; omega
    have hD_ge2 : 2 ≤ D := by simp only [D, degBound]; omega
    -- Show the polynomial difference vanishes at all `t ∈ K` outside finitely many points!
    apply sub_eq_zero.mp
    by_contra hne
    let denP : Polynomial K := Polynomial.C g.2.2.1 * Polynomial.X + Polynomial.C g.2.2.2
    have hdenP_ne : denP ≠ 0 := by
      intro h0
      have h00 := congrArg (Polynomial.eval 0) h0
      have h01 := congrArg (Polynomial.eval 1) h0
      simp [denP] at h00 h01
      exact hdet (by simp [gdet, h00, show g.2.2.1 = 0 by linear_combination h01 - h00])
    let bad : Finset K :=
      (mobPullPoly (D - 2) g p * Polynomial.C (gdet g) * q -
        Polynomial.C (-(c 1)⁻¹) * (mobPullPoly D g q * p)).roots.toFinset ∪ denP.roots.toFinset
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    have hdiff_ne : (mobPullPoly (D - 2) g p * Polynomial.C (gdet g) * q -
        Polynomial.C (-(c 1)⁻¹) * (mobPullPoly D g q * p)).eval t ≠ 0 := fun h0 ↦
      ht (mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr h0)))
    have hden_ne : g.2.2.1 * t + g.2.2.2 ≠ 0 := fun h0 ↦
      ht (mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdenP_ne).mpr (by
        simpa [denP] using h0))))
    -- Evaluate `hdiv 1` at `pt := update (update z 0 t) 1 ((g.1 * t + g.2.1) / (g.2.2.1 * t + g.2.2.2))`!
    let s1 : K := (g.1 * t + g.2.1) / (g.2.2.1 * t + g.2.2.2)
    let pt : Fin 8 → K := update (update z 0 t) 1 s1
    have hpt0 : pt 0 = t := by simp [pt]
    have hpt1 : pt 1 = s1 := by simp [pt]
    have hpt_abcd : MvPolynomial.eval pt a = MvPolynomial.eval z a ∧
        MvPolynomial.eval pt b = MvPolynomial.eval z b ∧
        MvPolynomial.eval pt c' = MvPolynomial.eval z c' ∧
        MvPolynomial.eval pt d = MvPolynomial.eval z d := by
      have hcon : ∀ Q : MvPolynomial (Fin 8) K, (0 : Fin 8) ∉ Q.vars → (1 : Fin 8) ∉ Q.vars →
          MvPolynomial.eval pt Q = MvPolynomial.eval z Q := fun Q h0 h1 ↦
        eval_congr_vars fun v hv ↦ by
          have hv0 : v ≠ 0 := fun h ↦ h0 (h ▸ hv)
          have hv1 : v ≠ 1 := fun h ↦ h1 (h ▸ hv)
          simp [pt, update_of_ne hv1, update_of_ne hv0]
      exact ⟨hcon a ha0 ha1, hcon b hb0 hb1, hcon c' hc0' hc1', hcon d hd0 hd1⟩
    have hP_pt : MvPolynomial.eval pt P = 0 := by
      rw [hP_bil]
      simp only [map_add, map_mul, eval_X, hpt0, hpt1, hpt_abcd.1, hpt_abcd.2.1,
        hpt_abcd.2.2.1, hpt_abcd.2.2.2]
      simp only [s1, g, M] at hden_ne ⊢
      field_simp; ring
    have hd1_pt : MvPolynomial.eval pt (pderiv 1 P) = g.2.2.1 * t + g.2.2.2 := by
      have hd1 : pderiv 1 P = a * X 0 + c' := by
        conv_lhs => rw [hP_bil]
        simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_eq_zero_of_notMem_vars ha1,
          pderiv_eq_zero_of_notMem_vars hb1, pderiv_eq_zero_of_notMem_vars hc1',
          pderiv_eq_zero_of_notMem_vars hd1, pderiv_X, Pi.single_apply, ↓reduceIte,
          show (0 : Fin 8) ≠ 1 by decide, mul_one, mul_zero, add_zero]
      rw [hd1]; simp [hpt0, hpt_abcd.1, hpt_abcd.2.2.1, g, M]
    have hd0_pt : MvPolynomial.eval pt (pderiv 0 P) = -gdet g / (g.2.2.1 * t + g.2.2.2) := by
      have hd0' : pderiv 0 P = a * X 1 + b := by
        conv_lhs => rw [hP_bil]
        simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_eq_zero_of_notMem_vars ha0,
          pderiv_eq_zero_of_notMem_vars hb0, pderiv_eq_zero_of_notMem_vars hc0',
          pderiv_eq_zero_of_notMem_vars hd0, pderiv_X, Pi.single_apply, ↓reduceIte,
          show (1 : Fin 8) ≠ 0 by decide, mul_one, mul_zero, add_zero, zero_add]
        ring
      rw [hd0']; simp only [map_add, map_mul, eval_X, hpt1, hpt_abcd.1, hpt_abcd.2.1, s1, g, M, gdet]
      simp only [g, M] at hden_ne
      field_simp; ring
    obtain ⟨U, hU⟩ := hdiv 1
    have hev := congrArg (MvPolynomial.eval pt) hU
    rw [map_mul, hP_pt, zero_mul] at hev
    have hlift_ev : ∀ (s : Fin 8) (f : Polynomial K),
        MvPolynomial.eval pt (liftPoly8 s f) = f.eval (pt s) := fun s f ↦ by
      induction f using Polynomial.induction_on' with
      | add f1 f2 h1 h2 =>
        rw [liftPoly8, map_add, map_add, Polynomial.eval_add, ← liftPoly8, ← liftPoly8, h1, h2]
      | monomial n k => simp [liftPoly8, Polynomial.aeval_monomial, Polynomial.eval_monomial]
    simp only [map_sub, map_mul, eval_C, hlift_ev, hpt0, hpt1, hd1_pt, hd0_pt] at hev
    apply hdiff_ne
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      eval_mobPullPoly hD2 g hden_ne, eval_mobPullPoly hDq g hden_ne]
    have hs1_eq : (t * g.1 + g.2.1) / (g.2.2.1 * t + g.2.2.2) = s1 := by simp [s1, mul_comm]
    have hpow : (g.2.2.1 * t + g.2.2.2) ^ D =
        (g.2.2.1 * t + g.2.2.2) ^ (D - 2) * (g.2.2.1 * t + g.2.2.2) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hD_ge2]
    rw [hpow]
    have hc1 := hc_ne 1
    change _ = 0
    have hev' : q.eval s1 * p.eval t * (g.2.2.1 * t + g.2.2.2) ^ 2 +
        c 1 * p.eval s1 * q.eval t * gdet g = 0 := by
      field_simp at hev; linear_combination hev
    have hmul : (g.2.2.1 * t + g.2.2.2) ^ (D - 2) * (c 1)⁻¹ *
        (q.eval s1 * p.eval t * (g.2.2.1 * t + g.2.2.2) ^ 2 +
          c 1 * p.eval s1 * q.eval t * gdet g) = 0 := by rw [hev', mul_zero]
    rw [show (g.1 * t + g.2.1) / (g.2.2.1 * t + g.2.2.2) = s1 from rfl]
    field_simp at hmul ⊢
    linear_combination hmul
  -- Build an infinite sequence `zseq : ℕ → Fin 8 → K` with `gdet (M (zseq n)) ≠ 0` and pairwise
  -- non-proportional `M (zseq n)`!
  have hnonconst : ∀ g0 : K × K × K × K, gdet g0 ≠ 0 →
      ∃ F : MvPolynomial (Fin 8) K, F ≠ 0 ∧ ∀ z, MvPolynomial.eval z F ≠ 0 → ¬ MobProp (M z) g0 := by
    intro ⟨u, v, w, z0⟩ hg0
    -- Consider the 6 `2×2` minors of `(-b, -d, a, c')` vs `(u, v, w, z0)`.
    let m1 : MvPolynomial (Fin 8) K := (-b) * C v - (-d) * C u
    let m2 : MvPolynomial (Fin 8) K := (-b) * C w - a * C u
    let m3 : MvPolynomial (Fin 8) K := (-b) * C z0 - c' * C u
    let m4 : MvPolynomial (Fin 8) K := (-d) * C w - a * C v
    let m5 : MvPolynomial (Fin 8) K := (-d) * C z0 - c' * C v
    let m6 : MvPolynomial (Fin 8) K := a * C z0 - c' * C w
    have hnot_all : m1 ≠ 0 ∨ m2 ≠ 0 ∨ m3 ≠ 0 ∨ m4 ≠ 0 ∨ m5 ≠ 0 ∨ m6 ≠ 0 := by
      by_contra hall
      push Not at hall
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall
      -- Since `gdet (u, v, w, z0) ≠ 0`, at least one of `u, v, w, z0` is nonzero; deduce `P = H * Q0`!
      have hfac_red : ∀ H : MvPolynomial (Fin 8) K, (0 : Fin 8) ∉ H.vars → (1 : Fin 8) ∉ H.vars →
          P = H * (C w * X 0 * X 1 - C u * X 0 + C z0 * X 1 - C v) → False := by
        intro H hH0 hH1 hPH
        rcases hirr.isUnit_or_isUnit hPH with huH | huQ
        · have hHv := vars_eq_empty_of_isUnit huH
          have h2P : (2 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 2
          rw [hPH] at h2P
          have hsub := vars_mul H _ h2P
          have hQv : (C w * X 0 * X 1 - C u * X 0 + C z0 * X 1 - C v : MvPolynomial (Fin 8) K).vars ⊆ {0, 1} := by
            intro s hs
            by_contra hns
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hns
            have hdeg0 : (C w * X 0 * X 1 - C u * X 0 + C z0 * X 1 - C v : MvPolynomial (Fin 8) K).degreeOf s = 0 := by
              have hp : pderiv s (C w * X 0 * X 1 - C u * X 0 + C z0 * X 1 - C v : MvPolynomial (Fin 8) K) = 0 := by
                simp [Derivation.leibniz, pderiv_X, Ne.symm hns.1, Ne.symm hns.2]
              exact not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (notMem_vars_of_pderiv_eq_zero hp))
            exact mem_vars_iff_degreeOf_ne_zero.mp hs hdeg0
          rcases Finset.mem_union.mp hsub with h | h
          · rw [hHv] at h; exact Finset.notMem_empty _ h
          · have := hQv h; simp at this
        · have hQv := vars_eq_empty_of_isUnit huQ
          have h0P : (0 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 0
          rw [hPH] at h0P
          rcases Finset.mem_union.mp (vars_mul H _ h0P) with h | h
          · exact hH0 h
          · rw [hQv] at h; exact Finset.notMem_empty _ h
      by_cases hu : u ≠ 0
      · refine hfac_red (C u⁻¹ * (-b)) (fun h ↦ hb0 (by rwa [vars_C_mul_eq (inv_ne_zero hu), vars_neg] at h))
          (fun h ↦ hb1 (by rwa [vars_C_mul_eq (inv_ne_zero hu), vars_neg] at h)) ?_
        apply mul_left_cancel₀ (C_ne_zero.mpr hu)
        have h1' : -b * C v = -d * C u := sub_eq_zero.mp h1
        have h2' : -b * C w = a * C u := sub_eq_zero.mp h2
        have h3' : -b * C z0 = c' * C u := sub_eq_zero.mp h3
        have hCu : C u * C u⁻¹ = (1 : MvPolynomial (Fin 8) K) := by rw [← map_mul, mul_inv_cancel₀ hu, map_one]
        rw [hP_bil]
        linear_combination -X 0 * X 1 * h2' - X 1 * h3' + h1' -
          (-b * (C w * X 0 * X 1 - C u * X 0 + C z0 * X 1 - C v)) * hCu
      · push Not at hu
        have hv : v ≠ 0 := fun hv0 ↦ hg0 (by simp [gdet, hu, hv0])
        refine hfac_red (C v⁻¹ * (-d)) (fun h ↦ hd0 (by rwa [vars_C_mul_eq (inv_ne_zero hv), vars_neg] at h))
          (fun h ↦ hd1 (by rwa [vars_C_mul_eq (inv_ne_zero hv), vars_neg] at h)) ?_
        apply mul_left_cancel₀ (C_ne_zero.mpr hv)
        have h1' : -b * C v = -d * C u := sub_eq_zero.mp h1
        have h4' : -d * C w = a * C v := sub_eq_zero.mp h4
        have h5' : -d * C z0 = c' * C v := sub_eq_zero.mp h5
        have hCv : C v * C v⁻¹ = (1 : MvPolynomial (Fin 8) K) := by rw [← map_mul, mul_inv_cancel₀ hv, map_one]
        rw [hP_bil]
        linear_combination -X 0 * X 1 * h4' - X 1 * h5' - X 0 * h1' -
          (-d * (C w * X 0 * X 1 - C u * X 0 + C z0 * X 1 - C v)) * hCv
    have hkill : ∀ (F : MvPolynomial (Fin 8) K), F ≠ 0 →
        (∀ z, MobProp (M z) (u, v, w, z0) → MvPolynomial.eval z F = 0) →
        ∃ F' : MvPolynomial (Fin 8) K, F' ≠ 0 ∧ ∀ z, MvPolynomial.eval z F' ≠ 0 → ¬ MobProp (M z) (u, v, w, z0) :=
      fun F hF hmp ↦ ⟨F, hF, fun z hz hprop ↦ hz (hmp z hprop)⟩
    rcases hnot_all with h | h | h | h | h | h
    · exact hkill m1 h fun z ⟨k, _, hk⟩ ↦ by
        simp only [M, Prod.mk.injEq] at hk; simp only [m1, map_sub, map_mul, map_neg, eval_C]
        rw [hk.1, hk.2.1]; ring
    · exact hkill m2 h fun z ⟨k, _, hk⟩ ↦ by
        simp only [M, Prod.mk.injEq] at hk; simp only [m2, map_sub, map_mul, map_neg, eval_C]
        rw [hk.1, hk.2.2.1]; ring
    · exact hkill m3 h fun z ⟨k, _, hk⟩ ↦ by
        simp only [M, Prod.mk.injEq] at hk; simp only [m3, map_sub, map_mul, map_neg, eval_C]
        rw [hk.1, hk.2.2.2]; ring
    · exact hkill m4 h fun z ⟨k, _, hk⟩ ↦ by
        simp only [M, Prod.mk.injEq] at hk; simp only [m4, map_sub, map_mul, map_neg, eval_C]
        rw [hk.2.1, hk.2.2.1]; ring
    · exact hkill m5 h fun z ⟨k, _, hk⟩ ↦ by
        simp only [M, Prod.mk.injEq] at hk; simp only [m5, map_sub, map_mul, map_neg, eval_C]
        rw [hk.2.1, hk.2.2.2]; ring
    · exact hkill m6 h fun z ⟨k, _, hk⟩ ↦ by
        simp only [M, Prod.mk.injEq] at hk; simp only [m6, map_sub, map_mul, eval_C]
        rw [hk.2.2.1, hk.2.2.2]; ring
  -- Construct an infinite sequence `Ms : ℕ → K × K × K × K` of `M z` with `gdet ≠ 0` and pairwise
  -- non-proportional!
  have hex_seq : ∃ seq : ℕ → Fin 8 → K,
      (∀ n, gdet (M (seq n)) ≠ 0) ∧ (∀ i j, i ≠ j → ¬ MobProp (M (seq i)) (M (seq j))) := by
    have hstep : ∀ (n : ℕ) (prev : Fin n → Fin 8 → K),
        (∀ i : Fin n, gdet (M (prev i)) ≠ 0) →
        ∃ z : Fin 8 → K, gdet (M z) ≠ 0 ∧ ∀ i : Fin n, ¬ MobProp (M z) (M (prev i)) := by
      intro n prev hprev
      choose F hFne hFprop using fun i : Fin n ↦ hnonconst (M (prev i)) (hprev i)
      have hprod_ne : rayleigh 0 1 P * ∏ i : Fin n, F i ≠ 0 :=
        mul_ne_zero hray_ne (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hFne i)
      obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hprod_ne
      rw [map_mul, map_prod] at hz
      refine ⟨z, by rw [hM_det, neg_ne_zero]; exact left_ne_zero_of_mul hz, fun i ↦
        hFprop i z (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) i (mem_univ i))⟩
    -- Extend recursively via `WellFounded.fix` on `Nat.lt_wfRel`:
    let next : ∀ (n : ℕ) (f : Fin n → Fin 8 → K), Fin 8 → K := fun n f ↦
      if h : ∀ i : Fin n, gdet (M (f i)) ≠ 0 then (hstep n f h).choose else fun _ ↦ 0
    let seq : ℕ → Fin 8 → K :=
      WellFounded.fix Nat.lt_wfRel.wf fun n rec ↦ next n (fun i : Fin n ↦ rec i.val i.isLt)
    have hseq_eq : ∀ n, seq n = next n (fun i : Fin n ↦ seq i.val) := fun n ↦
      WellFounded.fix_eq Nat.lt_wfRel.wf (fun n rec ↦ next n (fun i : Fin n ↦ rec i.val i.isLt)) n
    have hseq_ok : ∀ n, gdet (M (seq n)) ≠ 0 ∧ ∀ m < n, ¬ MobProp (M (seq n)) (M (seq m)) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        have hprev : ∀ i : Fin n, gdet (M (seq i.val)) ≠ 0 := fun i ↦ (ih i.val i.isLt).1
        rw [hseq_eq n]
        simp only [next, dite_eq_left hprev]
        have hspec := (hstep n (fun i : Fin n ↦ seq i.val) hprev).choose_spec
        exact ⟨hspec.1, fun m hm ↦ hspec.2 ⟨m, hm⟩⟩
    refine ⟨seq, fun n ↦ (hseq_ok n).1, fun i j hij ↦ ?_⟩
    rcases lt_trichotomy i j with hlt | heq | hgt
    · intro hprop
      obtain ⟨k, hk, hk_eq⟩ := hprop
      apply (hseq_ok j).2 i hlt
      refine ⟨k⁻¹, inv_ne_zero hk, ?_⟩
      rcases hMi : M (seq i) with ⟨a1, b1, c1, d1⟩
      rcases hMj : M (seq j) with ⟨a2, b2, c2, d2⟩
      rw [hMi, hMj] at hk_eq
      simp only [Prod.mk.injEq] at hk_eq ⊢
      refine ⟨by rw [hk_eq.1]; field_simp, by rw [hk_eq.2.1]; field_simp,
        by rw [hk_eq.2.2.1]; field_simp, by rw [hk_eq.2.2.2]; field_simp⟩
    · exact absurd heq hij
    · exact (hseq_ok i).2 j hgt
  obtain ⟨seq, hseq_det, hseq_np⟩ := hex_seq
  -- Compose with `gadj (M (seq 0))` to cancel the scalar `-(c 1)⁻¹` and obtain `OneFormInv p q (G n)`!
  let G : ℕ → K × K × K × K := fun n ↦ gmul (gadj (M (seq 0))) (M (seq n))
  have hG_det : ∀ n, gdet (G n) ≠ 0 := fun n ↦ by
    rw [gdet_gmul, gdet_gadj]; exact mul_ne_zero (hseq_det 0) (hseq_det n)
  have hG_inv : ∀ n, OneFormInv p q (G n) := by
    intro n
    set D := degBound p q
    have hD2 : p.natDegree ≤ D - 2 := by simp only [D, degBound]; omega
    have hDq : q.natDegree ≤ D := by simp only [D, degBound]; omega
    have hD_ge2 : 2 ≤ D := by simp only [D, degBound]; omega
    set g0 := M (seq 0)
    set gn := M (seq n)
    have hg0 : gdet g0 ≠ 0 := hseq_det 0
    have hgn : gdet gn ≠ 0 := hseq_det n
    have hs0 := hM_scale (seq 0) hg0
    have hsn := hM_scale (seq n) hgn
    -- Pull back `hs0` by `gadj g0`: gives `OneFormInv`-style scaling for `gadj g0` with inverse scalar!
    set lam : K := -(c 1)⁻¹
    have hlam_ne : lam ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (hc_ne 1))
    have hpull0 := congrArg (mobPullPoly (2 * D - 2) (gadj g0)) hs0
    have h2D : D - 2 + D = 2 * D - 2 := by omega
    have h2D' : D + (D - 2) = 2 * D - 2 := by omega
    have hgadj_det : gdet (gadj g0) ≠ 0 := by rw [gdet_gadj]; exact hg0
    have hdiag : (gdet g0, (0 : K), (0 : K), gdet g0) =
        (gdet g0 * (1, (0 : K), (0 : K), 1).1, gdet g0 * (1, (0 : K), (0 : K), 1).2.1,
         gdet g0 * (1, (0 : K), (0 : K), 1).2.2.1, gdet g0 * (1, (0 : K), (0 : K), 1).2.2.2) := by
      simp
    have hqC_deg : (q * Polynomial.C (gdet g0)).natDegree ≤ D :=
      (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_C]; omega)
    have hL : mobPullPoly (2 * D - 2) (gadj g0) (mobPullPoly (D - 2) g0 p * Polynomial.C (gdet g0) * q) =
        Polynomial.C (gdet g0 ^ (D - 1)) * (p * mobPullPoly D (gadj g0) q) := by
      rw [mul_assoc, mul_comm (Polynomial.C (gdet g0)) q, ← h2D,
        mobPullPoly_mul (natDegree_mobPullPoly_le (D - 2) g0 p) hqC_deg (gadj g0) hgadj_det,
        mobPullPoly_gmul hD2 hg0 hgadj_det, gmul_gadj, hdiag,
        mobPullPoly_smul (D - 2) (gdet g0) (1, 0, 0, 1) p, mobPullPoly_id hD2]
      have hqC : mobPullPoly D (gadj g0) (q * Polynomial.C (gdet g0)) =
          Polynomial.C (gdet g0) * mobPullPoly D (gadj g0) q := by
        rw [mul_comm, mobPullPoly_C_mul]
      rw [hqC]
      have hpow : gdet g0 ^ (D - 2) * gdet g0 = gdet g0 ^ (D - 1) := by
        rw [← pow_succ]; congr 1; omega
      rw [← hpow, map_mul]; ring
    have hR : mobPullPoly (2 * D - 2) (gadj g0) (Polynomial.C lam * (mobPullPoly D g0 q * p)) =
        Polynomial.C (lam * gdet g0 ^ D) * (q * mobPullPoly (D - 2) (gadj g0) p) := by
      rw [mobPullPoly_C_mul, ← h2D',
        mobPullPoly_mul (natDegree_mobPullPoly_le D g0 q) hD2 (gadj g0) hgadj_det,
        mobPullPoly_gmul hDq hg0 hgadj_det, gmul_gadj, hdiag,
        mobPullPoly_smul D (gdet g0) (1, 0, 0, 1) q, mobPullPoly_id hDq, map_mul]
      ring
    rw [hL, hR] at hpull0
    have hinv0 : Polynomial.C lam * (mobPullPoly (D - 2) (gadj g0) p * Polynomial.C (gdet g0) * q) =
        mobPullPoly D (gadj g0) q * p := by
      apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero (D - 1) hg0))
      have hpow : gdet g0 ^ (D - 1) * gdet g0 = gdet g0 ^ D := by
        rw [← pow_succ]; congr 1; omega
      have h1 : Polynomial.C (gdet g0 ^ (D - 1)) * (Polynomial.C lam *
          (mobPullPoly (D - 2) (gadj g0) p * Polynomial.C (gdet g0) * q)) =
          Polynomial.C (lam * gdet g0 ^ D) * (q * mobPullPoly (D - 2) (gadj g0) p) := by
        rw [← hpow, map_mul, map_mul]; ring
      rw [h1, ← hpull0]; ring
    -- Now pull back `hinv0` by `gn` and combine with `hsn`!
    set Gn := G n
    have hGn_eq : gmul (gadj g0) gn = Gn := rfl
    have hpulln := congrArg (mobPullPoly (2 * D - 2) gn) hinv0
    have hLn : mobPullPoly (2 * D - 2) gn
        (Polynomial.C lam * (mobPullPoly (D - 2) (gadj g0) p * Polynomial.C (gdet g0) * q)) =
        Polynomial.C (lam * gdet g0) * (mobPullPoly (D - 2) Gn p * mobPullPoly D gn q) := by
      rw [mobPullPoly_C_mul, mul_assoc, mul_comm (Polynomial.C (gdet g0)) q,
        ← h2D, mobPullPoly_mul (natDegree_mobPullPoly_le (D - 2) (gadj g0) p) hqC_deg gn hgn,
        mobPullPoly_gmul hD2 hgadj_det hgn, hGn_eq, mul_comm q (Polynomial.C (gdet g0)),
        mobPullPoly_C_mul, map_mul]
      ring
    have hRn : mobPullPoly (2 * D - 2) gn (mobPullPoly D (gadj g0) q * p) =
        mobPullPoly D Gn q * mobPullPoly (D - 2) gn p := by
      rw [← h2D', mobPullPoly_mul (natDegree_mobPullPoly_le D (gadj g0) q) hD2 gn hgn,
        mobPullPoly_gmul hDq hgadj_det hgn, hGn_eq]
    rw [hLn, hRn] at hpulln
    -- Multiply by `Polynomial.C lam * mobPullPoly D gn q ≠ 0` and substitute `hpulln` and `hsn`!
    unfold OneFormInv
    change mobPullPoly (D - 2) Gn p * q * Polynomial.C (gdet Gn) = mobPullPoly D Gn q * p
    have hfac_ne : Polynomial.C lam * mobPullPoly D gn q ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr hlam_ne) (mobPullPoly_ne_zero hq hDq hgn)
    apply mul_left_cancel₀ hfac_ne
    have hgdetG : Polynomial.C (gdet Gn) = Polynomial.C (gdet g0) * Polynomial.C (gdet gn) := by
      rw [← map_mul, ← hGn_eq, gdet_gmul, gdet_gadj]
    rw [hgdetG]
    calc Polynomial.C lam * mobPullPoly D gn q *
          (mobPullPoly (D - 2) Gn p * q * (Polynomial.C (gdet g0) * Polynomial.C (gdet gn)))
        = (Polynomial.C (lam * gdet g0) * (mobPullPoly (D - 2) Gn p * mobPullPoly D gn q)) *
            (Polynomial.C (gdet gn) * q) := by rw [map_mul]; ring
      _ = (mobPullPoly D Gn q * mobPullPoly (D - 2) gn p) * (Polynomial.C (gdet gn) * q) := by
          rw [hpulln]
      _ = mobPullPoly D Gn q * (mobPullPoly (D - 2) gn p * Polynomial.C (gdet gn) * q) := by ring
      _ = mobPullPoly D Gn q * (Polynomial.C lam * (mobPullPoly D gn q * p)) := by rw [hsn]
      _ = Polynomial.C lam * mobPullPoly D gn q * (mobPullPoly D Gn q * p) := by ring
  have hG_np : ∀ i j, i ≠ j → ¬ MobProp (G i) (G j) := by
    intro i j hij ⟨k, hk, hEq⟩
    apply hseq_np i j hij
    have hmul : ∀ X : K × K × K × K, gmul (M (seq 0)) (gmul (gadj (M (seq 0))) X) =
        (gdet (M (seq 0)) * X.1, gdet (M (seq 0)) * X.2.1,
         gdet (M (seq 0)) * X.2.2.1, gdet (M (seq 0)) * X.2.2.2) := by
      intro X; simp only [gmul, gadj, gdet, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
    have h1 := congrArg (gmul (M (seq 0))) hEq
    have hsc : ∀ (A B : K × K × K × K),
        gmul A (k * B.1, k * B.2.1, k * B.2.2.1, k * B.2.2.2) =
          (k * (gmul A B).1, k * (gmul A B).2.1, k * (gmul A B).2.2.1, k * (gmul A B).2.2.2) := by
      intro A B; simp only [gmul, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
    change gmul (M (seq 0)) (gmul (gadj (M (seq 0))) (M (seq i))) =
      gmul (M (seq 0)) (k * (gmul (gadj (M (seq 0))) (M (seq j))).1,
        k * (gmul (gadj (M (seq 0))) (M (seq j))).2.1,
        k * (gmul (gadj (M (seq 0))) (M (seq j))).2.2.1,
        k * (gmul (gadj (M (seq 0))) (M (seq j))).2.2.2) at h1
    rw [hmul, hsc, hmul] at h1
    have hd0 := hseq_det 0
    refine ⟨k, hk, ?_⟩
    rcases hMi : M (seq i) with ⟨a1, b1, c1, d1⟩
    rcases hMj : M (seq j) with ⟨a2, b2, c2, d2⟩
    rw [hMi, hMj] at h1
    simp only [Prod.mk.injEq] at h1 ⊢
    exact ⟨mul_left_cancel₀ hd0 (by linear_combination h1.1),
      mul_left_cancel₀ hd0 (by linear_combination h1.2.1),
      mul_left_cancel₀ hd0 (by linear_combination h1.2.2.1),
      mul_left_cancel₀ hd0 (by linear_combination h1.2.2.2)⟩
  -- Apply the Möbius 1-form dichotomy!
  obtain ⟨β, κ, hβ, hκ, hdich⟩ := mobius_one_form_dichotomy hp hq G hG_det hG_inv hG_np
  set P' : MvPolynomial (Fin 8) K := cubePull P (fun _ ↦ β)
  have hP'_MA : PolyMA P' := polyMA_cubePull P (fun _ ↦ β)
  have hP'_irr : Irreducible P' := irreducible_cubePull_of_det_ne_zero hirr hMA hvars (fun _ ↦ hβ)
  have hP'_vars : P'.vars = Finset.univ := vars_cubePull_of_det_ne_zero hirr hMA hvars (fun _ ↦ hβ)
  have hP'_GA : GenericAgree (evalP P') := genericAgree_cubePull_const_of_irrFull hirr hMA hvars hGA hβ
  rw [← irrClass_iff_cubePull_const_of_irrFull hirr hMA hvars hGA hβ]
  obtain ⟨hreg', -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hP'_MA)).mp hP'_GA
  -- Evaluate on lower cube `0` of `P'`:
  let x : Fin 8 → RatF (Fin 11) K := cubeRestrict P' 0
  have hx_nc : ∀ k : Fin 8, ∃ u : Fin 11, pderivFrac u (x k) ≠ 0 := fun k ↦ by
    by_cases hk : k = 7
    · subst hk
      refine ⟨faceMap 0 0, ?_⟩
      change pderivFrac (faceMap 0 0) (solCoord P' 11) ≠ 0
      exact pderivFrac_solCoord_lower_ne_zero hP'_irr hP'_MA hP'_vars hreg' 0 (by decide)
    · refine ⟨faceMap 0 k, ?_⟩
      have hxk : x k = toRat (X (faceMap 0 k)) := cubeRestrict_lower_ne_seven P' 0 hk
      rw [hxk, pderivFrac_toRat, pderiv_X, Pi.single_apply, ite_eq_left rfl]
      exact toRat_ne_zero_iff.mpr one_ne_zero
  have hden_x : ∀ k : Fin 8,
      algebraMap K (RatF (Fin 11) K) β.2.2.1 * x k + algebraMap K (RatF (Fin 11) K) β.2.2.2 ≠ 0 := by
    intro k h0
    by_cases hbc : β.2.2.1 = 0
    · have hbd : β.2.2.2 ≠ 0 := fun hd0 ↦ hβ (by simp [gdet, hbc, hd0])
      rw [hbc, map_zero, zero_mul, zero_add] at h0
      exact (map_ne_zero _).mpr hbd h0
    · obtain ⟨u, hu⟩ := hx_nc k
      have hxk : x k = algebraMap K (RatF (Fin 11) K) (-β.2.2.2 / β.2.2.1) := by
        rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero _).mpr hbc)]
        linear_combination h0
      apply hu; rw [hxk]; exact pderivFrac_C u _
  let y : Fin 8 → RatF (Fin 11) K := fun k ↦
    (algebraMap K (RatF (Fin 11) K) β.1 * x k + algebraMap K (RatF (Fin 11) K) β.2.1) /
      (algebraMap K (RatF (Fin 11) K) β.2.2.1 * x k + algebraMap K (RatF (Fin 11) K) β.2.2.2)
  have hxP'_zero : aeval x P' = 0 := aeval_cubeRestrict_eq_zero hP'_MA hP'_GA 0
  have hyP_zero : aeval y P = 0 := by
    have h1 := aeval_cubePull_const_field hMA β x hden_x
    rw [show cubePull P (fun _ ↦ β) = P' from rfl, hxP'_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hden_x k)
  set D := degBound p q
  have hD2 : p.natDegree ≤ D - 2 := by simp only [D, degBound]; omega
  have hDq : q.natDegree ≤ D := by simp only [D, degBound]; omega
  have hD_ge2 : 2 ≤ D := by simp only [D, degBound]; omega
  have hqpull_ne : ∀ k : Fin 8, Polynomial.aeval (x k) (mobPullPoly D β q) ≠ 0 := fun k ↦ by
    obtain ⟨u, hu⟩ := hx_nc k
    exact poly_aeval_ne_zero_of_nonconst (mobPullPoly_ne_zero hq hDq hβ) hu
  have hprod_den_ne : (∏ k : Fin 8, (algebraMap K (RatF (Fin 11) K) β.2.2.1 * x k +
      algebraMap K (RatF (Fin 11) K) β.2.2.2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hden_x k
  have hgdet_ne : algebraMap K (RatF (Fin 11) K) (gdet β) ≠ 0 := (map_ne_zero _).mpr hβ
  have hκ_alg : algebraMap K (RatF (Fin 11) K) κ ≠ 0 := (map_ne_zero _).mpr hκ
  -- Master identity on `cubeRestrict P' 0`:
  have hmaster : ∀ s : Fin 8,
      Polynomial.aeval (x s) (mobPullPoly D β q) * Polynomial.aeval (x 0) (mobPullPoly (D - 2) β p) *
        aeval x (pderiv s P') =
      algebraMap K (RatF (Fin 11) K) (c s) *
        Polynomial.aeval (x s) (mobPullPoly (D - 2) β p) * Polynomial.aeval (x 0) (mobPullPoly D β q) *
        aeval x (pderiv 0 P') := by
    intro s
    obtain ⟨U, hU⟩ := hdiv s
    have hyU := congrArg (aeval y) hU
    rw [map_mul, hyP_zero, zero_mul] at hyU
    have hlift_y : ∀ (t : Fin 8) (f : Polynomial K),
        aeval y (liftPoly8 t f) = Polynomial.aeval (y t) f := fun t f ↦ by
      induction f using Polynomial.induction_on' with
      | add a b ha hb => rw [liftPoly8, map_add, map_add, map_add, ← liftPoly8, ← liftPoly8, ha, hb]
      | monomial n a => simp [liftPoly8, Polynomial.aeval_monomial]
    simp only [map_sub, map_mul, aeval_C, hlift_y] at hyU
    have hdp_s := aeval_pderiv_cubePull_of_zero hMA β x hden_x hxP'_zero s
    have hdp_0 := aeval_pderiv_cubePull_of_zero hMA β x hden_x hxP'_zero 0
    have hps := aeval_mobPullPoly_field hD2 β (hden_x s)
    have hp0 := aeval_mobPullPoly_field hD2 β (hden_x 0)
    have hqs := aeval_mobPullPoly_field hDq β (hden_x s)
    have hq0 := aeval_mobPullPoly_field hDq β (hden_x 0)
    change _ = _ * Polynomial.aeval (y s) p at hps
    change _ = _ * Polynomial.aeval (y 0) p at hp0
    change _ = _ * Polynomial.aeval (y s) q at hqs
    change _ = _ * Polynomial.aeval (y 0) q at hq0
    change aeval x (pderiv s P') = _ * _ * aeval y (pderiv s P) at hdp_s
    change aeval x (pderiv 0 P') = _ * _ * aeval y (pderiv 0 P) at hdp_0
    rw [hdp_s, hdp_0, hps, hp0, hqs, hq0]
    have hds := hden_x s
    have hd0 := hden_x 0
    have hpow_s : (algebraMap K (RatF (Fin 11) K) β.2.2.1 * x s +
        algebraMap K (RatF (Fin 11) K) β.2.2.2) ^ D =
        (algebraMap K (RatF (Fin 11) K) β.2.2.1 * x s +
          algebraMap K (RatF (Fin 11) K) β.2.2.2) ^ (D - 2) *
        (algebraMap K (RatF (Fin 11) K) β.2.2.1 * x s +
          algebraMap K (RatF (Fin 11) K) β.2.2.2) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hD_ge2]
    have hpow_0 : (algebraMap K (RatF (Fin 11) K) β.2.2.1 * x 0 +
        algebraMap K (RatF (Fin 11) K) β.2.2.2) ^ D =
        (algebraMap K (RatF (Fin 11) K) β.2.2.1 * x 0 +
          algebraMap K (RatF (Fin 11) K) β.2.2.2) ^ (D - 2) *
        (algebraMap K (RatF (Fin 11) K) β.2.2.1 * x 0 +
          algebraMap K (RatF (Fin 11) K) β.2.2.2) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hD_ge2]
    rw [hpow_s, hpow_0]
    field_simp
    linear_combination hyU
  rcases hdich with hadd | hmul
  · -- **Case A (additive)**: `P' ∣ pderiv s P' - C (c s) * pderiv 0 P'`.
    refine irrClass_of_additive_pde hP'_irr hP'_MA hP'_vars hP'_GA (c := c) fun s ↦ ?_
    apply dvd_of_aeval_cubeRestrict_zero hP'_irr hP'_MA (by rw [hP'_vars]; exact mem_univ 7) hreg'
    simp only [map_sub, map_mul, aeval_C]
    have hm := hmaster s
    have ha_s := congrArg (Polynomial.aeval (x s)) hadd
    have ha_0 := congrArg (Polynomial.aeval (x 0)) hadd
    simp only [map_mul, Polynomial.aeval_C] at ha_s ha_0
    have hfac : Polynomial.aeval (x s) (mobPullPoly D β q) *
        Polynomial.aeval (x 0) (mobPullPoly D β q) * algebraMap K (RatF (Fin 11) K) κ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hqpull_ne s) (hqpull_ne 0)) hκ_alg
    apply mul_left_cancel₀ hfac
    rw [mul_zero]
    apply mul_left_cancel₀ hgdet_ne
    rw [mul_zero]
    have h1 : algebraMap K (RatF (Fin 11) K) (gdet β) *
        (Polynomial.aeval (x s) (mobPullPoly D β q) * Polynomial.aeval (x 0) (mobPullPoly D β q) *
          algebraMap K (RatF (Fin 11) K) κ *
          (aeval x (pderiv s P') - algebraMap K (RatF (Fin 11) K) (c s) * aeval x (pderiv 0 P'))) =
        algebraMap K (RatF (Fin 11) K) (gdet β) *
          (Polynomial.aeval (x s) (mobPullPoly D β q) *
            (algebraMap K (RatF (Fin 11) K) κ * Polynomial.aeval (x 0) (mobPullPoly D β q)) *
            aeval x (pderiv s P') -
          algebraMap K (RatF (Fin 11) K) (c s) *
            (algebraMap K (RatF (Fin 11) K) κ * Polynomial.aeval (x s) (mobPullPoly D β q)) *
            Polynomial.aeval (x 0) (mobPullPoly D β q) * aeval x (pderiv 0 P')) := by ring
    change algebraMap K (RatF (Fin 11) K) (gdet β) *
        (Polynomial.aeval (x s) (mobPullPoly D β q) * Polynomial.aeval (x 0) (mobPullPoly D β q) *
          algebraMap K (RatF (Fin 11) K) κ *
          (aeval x (pderiv s P') - algebraMap K (RatF (Fin 11) K) (c s) * aeval x (pderiv 0 P'))) = 0
    rw [h1, ← ha_0, ← ha_s]
    linear_combination (algebraMap K (RatF (Fin 11) K) (gdet β)) ^ 2 * hm
  · -- **Case B (multiplicative)**: `P' ∣ X s * pderiv s P' - C (c s) * (X 0 * pderiv 0 P')`.
    refine irrClass_of_multiplicative_pde hP'_irr hP'_MA hP'_vars hP'_GA (c := c) fun s ↦ ?_
    apply dvd_of_aeval_cubeRestrict_zero hP'_irr hP'_MA (by rw [hP'_vars]; exact mem_univ 7) hreg'
    simp only [map_sub, map_mul, aeval_C, aeval_X]
    have hm := hmaster s
    have ha_s := congrArg (Polynomial.aeval (x s)) hmul
    have ha_0 := congrArg (Polynomial.aeval (x 0)) hmul
    simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at ha_s ha_0
    have hfac : Polynomial.aeval (x s) (mobPullPoly D β q) *
        Polynomial.aeval (x 0) (mobPullPoly D β q) * algebraMap K (RatF (Fin 11) K) κ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hqpull_ne s) (hqpull_ne 0)) hκ_alg
    apply mul_left_cancel₀ hfac
    rw [mul_zero]
    apply mul_left_cancel₀ hgdet_ne
    rw [mul_zero]
    have h1 : algebraMap K (RatF (Fin 11) K) (gdet β) *
        (Polynomial.aeval (x s) (mobPullPoly D β q) * Polynomial.aeval (x 0) (mobPullPoly D β q) *
          algebraMap K (RatF (Fin 11) K) κ *
          (x s * aeval x (pderiv s P') - algebraMap K (RatF (Fin 11) K) (c s) * (x 0 * aeval x (pderiv 0 P')))) =
        algebraMap K (RatF (Fin 11) K) (gdet β) *
          (Polynomial.aeval (x s) (mobPullPoly D β q) *
            (algebraMap K (RatF (Fin 11) K) κ * Polynomial.aeval (x 0) (mobPullPoly D β q)) *
            x s * aeval x (pderiv s P') -
          algebraMap K (RatF (Fin 11) K) (c s) *
            (algebraMap K (RatF (Fin 11) K) κ * Polynomial.aeval (x s) (mobPullPoly D β q)) *
            Polynomial.aeval (x 0) (mobPullPoly D β q) * x 0 * aeval x (pderiv 0 P')) := by ring
    change algebraMap K (RatF (Fin 11) K) (gdet β) *
        (Polynomial.aeval (x s) (mobPullPoly D β q) * Polynomial.aeval (x 0) (mobPullPoly D β q) *
          algebraMap K (RatF (Fin 11) K) κ *
          (x s * aeval x (pderiv s P') - algebraMap K (RatF (Fin 11) K) (c s) * (x 0 * aeval x (pderiv 0 P')))) = 0
    rw [h1, ← ha_0, ← ha_s]
    linear_combination (algebraMap K (RatF (Fin 11) K) (gdet β)) ^ 2 * (x s * x 0) * hm

/-! ## Converse sanity checks: affine rules and GA complementary binomials have `ZeroFirstOrderType` -/

/-- Every affine rule `P = c₀ + ∑_s a_s X_s` has `ZeroFirstOrderType` (with `lam = 1, mu = 1`). -/
theorem zeroFirstOrderType_u0AffPoly (s p q r c : K) :
    ZeroFirstOrderType (u0AffPoly s p q r c) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ k ↦
    ![s, s * p, s * q, s * r, s * p * q, s * p * r, s * q * r, s * p * q * r] k, fun _ k ↦ ?_⟩
  rw [gradP, one_mul, one_mul]
  fin_cases k <;> simp [u0AffPoly, pderiv_X] <;> ring

end

end IntegrableSystems.CubeType.O2Direct
