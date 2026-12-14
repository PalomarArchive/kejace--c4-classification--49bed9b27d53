/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Irreducible.Lemmas
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Kernel and irreducibility of a rational graph polynomial

For a field `K`, an arbitrary variable type `ι`, and relatively prime polynomials
`a, b ∈ K[ι]` with `b ≠ 0`, the graph polynomial
`graph a b = rename some b * X none - rename some a ∈ K[Option ι]`
corresponds under `MvPolynomial.optionEquivLeft K ι` to `C b * X - C a ∈ K[ι][X]`.

We establish:
1. `optionEquivLeft_graph`: `optionEquivLeft K ι (graph a b) = Polynomial.C b * Polynomial.X - Polynomial.C a`.
2. `irreducible_graph`: `graph a b` is irreducible in `MvPolynomial (Option ι) K`.
3. `aeval_elim_div_eq_zero_iff_graph_dvd` and `ker_aeval_elim_div_eq_span_graph`:
   for any field extension `L / K` and `K`-algebraically independent `t : ι → L`,
   a polynomial `q ∈ K[Option ι]` vanishes at `none ↦ a(t) / b(t)`, `some i ↦ t i`
   if and only if `graph a b ∣ q`.

No characteristic-zero, finiteness, or algebraic-closure assumption is required.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.RationalGraphKernel

open MvPolynomial

noncomputable section

variable {K ι : Type*} [Field K]

/-- The graph polynomial `b(X) * Y - a(X)` in `K[Option ι]` for a rational function `a / b`. -/
def graph (a b : MvPolynomial ι K) : MvPolynomial (Option ι) K :=
  rename some b * X none - rename some a

@[simp]
theorem optionEquivLeft_rename_some (p : MvPolynomial ι K) :
    optionEquivLeft K ι (rename some p) = Polynomial.C p := by
  have h : (optionEquivLeft K ι).toRingEquiv.toRingHom.comp (rename (R := K) some).toRingHom =
      Polynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp
  exact DFunLike.congr_fun h p

/-- Under `optionEquivLeft K ι`, the graph polynomial `b * X_none - a` is `C b * X - C a`. -/
theorem optionEquivLeft_graph (a b : MvPolynomial ι K) :
    optionEquivLeft K ι (graph a b) = Polynomial.C b * Polynomial.X - Polynomial.C a := by
  simp [graph]

/-- The graph polynomial of a reduced rational function `a / b` (`b ≠ 0`, `IsRelPrime a b`)
is irreducible. -/
theorem irreducible_graph {a b : MvPolynomial ι K} (hb : b ≠ 0) (hab : IsRelPrime a b) :
    Irreducible (graph a b) := by
  rw [← MulEquiv.irreducible_iff (optionEquivLeft K ι), optionEquivLeft_graph,
    sub_eq_add_neg, ← map_neg Polynomial.C a]
  refine Polynomial.irreducible_C_mul_X_add_C hb ?_
  intro d hdb hda
  exact hab (dvd_neg.mp hda) hdb

/-- Relative primality of `a` and `b` implies that `C b * X - C a` is primitive over `K[ι]`. -/
theorem isPrimitive_C_mul_X_sub_C {a b : MvPolynomial ι K} (hab : IsRelPrime a b) :
    (Polynomial.C b * Polynomial.X - Polynomial.C a).IsPrimitive := by
  rintro r ⟨q, hq⟩
  have h0 : -a = r * q.coeff 0 := by
    have := congrArg (fun p : Polynomial (MvPolynomial ι K) => p.coeff 0) hq
    simpa [Polynomial.coeff_C_mul] using this
  have h1 : b = r * q.coeff 1 := by
    have := congrArg (fun p : Polynomial (MvPolynomial ι K) => p.coeff 1) hq
    simpa [Polynomial.coeff_C_mul] using this
  exact hab (dvd_neg.mp ⟨q.coeff 0, h0⟩) ⟨q.coeff 1, h1⟩

/-- Over the rational function field `Frac(K[ι])`, `C b * X - C a` factors as `C b * (X - C (a / b))`. -/
theorem map_C_mul_X_sub_C_eq {a b : MvPolynomial ι K} (hb : b ≠ 0) :
    (Polynomial.C b * Polynomial.X - Polynomial.C a).map
        (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))) =
      Polynomial.C (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) b) *
        (Polynomial.X -
          Polynomial.C
            (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) a /
              algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) b)) := by
  have hjb : algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) b ≠ 0 :=
    fun h => hb (IsFractionRing.injective (MvPolynomial ι K)
      (FractionRing (MvPolynomial ι K)) (by simpa using h))
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.map_C, mul_sub, ← Polynomial.C_mul,
    mul_comm (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) b),
    div_mul_cancel₀ _ hjb]

/-- By Gauss's lemma, `C b * X - C a` divides `p ∈ K[ι][X]` if and only if `p` vanishes at
`a / b` in `Frac(K[ι])`. -/
theorem dvd_iff_eval_fraction_div_eq_zero {a b : MvPolynomial ι K}
    (hb : b ≠ 0) (hab : IsRelPrime a b) (p : Polynomial (MvPolynomial ι K)) :
    Polynomial.C b * Polynomial.X - Polynomial.C a ∣ p ↔
      (p.map (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)))).eval
        (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) a /
          algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) b) = 0 := by
  have hjb : algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) b ≠ 0 :=
    fun h => hb (IsFractionRing.injective (MvPolynomial ι K)
      (FractionRing (MvPolynomial ι K)) (by simpa using h))
  have hprim : (Polynomial.C b * Polynomial.X - Polynomial.C a).IsPrimitive :=
    isPrimitive_C_mul_X_sub_C hab
  rw [hprim.dvd_iff_fraction_map_dvd_fraction_map (FractionRing (MvPolynomial ι K)),
    map_C_mul_X_sub_C_eq hb,
    (Polynomial.isUnit_C.mpr hjb.isUnit).mul_left_dvd,
    Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]

section Evaluation

variable {L : Type*} [Field L] [Algebra K L]

/-- The canonical field embedding `Frac(K[ι]) →+* L` induced by an algebraically independent
family `t : ι → L`. -/
def fractionEval (t : ι → L) (ht : AlgebraicIndependent K t) :
    FractionRing (MvPolynomial ι K) →+* L :=
  IsFractionRing.lift (g := (MvPolynomial.aeval t : MvPolynomial ι K →ₐ[K] L).toRingHom) ht

@[simp]
theorem fractionEval_algebraMap (t : ι → L) (ht : AlgebraicIndependent K t)
    (p : MvPolynomial ι K) :
    fractionEval t ht (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) p) =
      MvPolynomial.aeval t p :=
  IsFractionRing.lift_algebraMap ht p

theorem fractionEval_div (t : ι → L) (ht : AlgebraicIndependent K t)
    (a b : MvPolynomial ι K) :
    fractionEval t ht
        (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) a /
          algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) b) =
      MvPolynomial.aeval t a / MvPolynomial.aeval t b := by
  rw [map_div₀, fractionEval_algebraMap, fractionEval_algebraMap]

/-- Separating the `none` variable commutes with evaluating all variables. -/
theorem eval₂_optionEquivLeft (t : ι → L) (z : L) (q : MvPolynomial (Option ι) K) :
    (optionEquivLeft K ι q).eval₂ (MvPolynomial.aeval t).toRingHom z =
      MvPolynomial.aeval (fun o => o.elim z t) q := by
  have h : (Polynomial.eval₂RingHom (MvPolynomial.aeval t).toRingHom z).comp
      (optionEquivLeft K ι).toRingEquiv.toRingHom =
      (MvPolynomial.aeval (fun o => o.elim z t)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro o
      cases o <;> simp
  exact DFunLike.congr_fun h q

/-- Evaluating `q` at `none ↦ a(t) / b(t)` and `some i ↦ t i` equals the image under
`fractionEval t ht` of evaluating `optionEquivLeft K ι q` at `a / b` in `Frac(K[ι])`. -/
theorem fractionEval_eval_optionEquivLeft (t : ι → L) (ht : AlgebraicIndependent K t)
    (a b : MvPolynomial ι K) (q : MvPolynomial (Option ι) K) :
    fractionEval t ht
        (((optionEquivLeft K ι q).map
          (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)))).eval
          (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) a /
            algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) b)) =
      MvPolynomial.aeval
        (fun o => o.elim (MvPolynomial.aeval t a / MvPolynomial.aeval t b) t) q := by
  let j := algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
  let φ := fractionEval t ht
  let rE := j a / j b
  have hcomp : φ.comp j = (MvPolynomial.aeval t : MvPolynomial ι K →ₐ[K] L).toRingHom := by
    apply RingHom.ext
    exact fractionEval_algebraMap t ht
  have hr : φ rE = MvPolynomial.aeval t a / MvPolynomial.aeval t b :=
    fractionEval_div t ht a b
  calc
    φ (((optionEquivLeft K ι q).map j).eval rE)
        = (((optionEquivLeft K ι q).map j).map φ).eval (φ rE) :=
          (Polynomial.eval_map_apply φ rE).symm
    _ = ((optionEquivLeft K ι q).map j).eval₂ φ (φ rE) :=
          Polynomial.eval_map φ (φ rE)
    _ = (optionEquivLeft K ι q).eval₂ (φ.comp j) (φ rE) := by
          rw [Polynomial.eval₂_map]
    _ = (optionEquivLeft K ι q).eval₂ (MvPolynomial.aeval t).toRingHom
          (MvPolynomial.aeval t a / MvPolynomial.aeval t b) := by
          rw [hcomp, hr]
    _ = MvPolynomial.aeval
          (fun o => o.elim (MvPolynomial.aeval t a / MvPolynomial.aeval t b) t) q :=
          eval₂_optionEquivLeft t _ q

/-- For `t : ι → L` algebraically independent over `K` and relatively prime `a, b ∈ K[ι]`
with `b ≠ 0`, a polynomial `q ∈ K[Option ι]` vanishes at `none ↦ a(t) / b(t)`, `some i ↦ t i`
if and only if `graph a b ∣ q`. -/
theorem aeval_elim_div_eq_zero_iff_graph_dvd
    (t : ι → L) (ht : AlgebraicIndependent K t)
    {a b : MvPolynomial ι K} (hb : b ≠ 0) (hab : IsRelPrime a b)
    (q : MvPolynomial (Option ι) K) :
    MvPolynomial.aeval
        (fun o => o.elim (MvPolynomial.aeval t a / MvPolynomial.aeval t b) t) q = 0 ↔
      graph a b ∣ q := by
  rw [← fractionEval_eval_optionEquivLeft t ht a b q,
    map_eq_zero_iff (fractionEval t ht) (fractionEval t ht).injective,
    ← dvd_iff_eval_fraction_div_eq_zero hb hab (optionEquivLeft K ι q),
    ← optionEquivLeft_graph a b,
    map_dvd_iff (optionEquivLeft K ι)]

/-- Ideal form of `aeval_elim_div_eq_zero_iff_graph_dvd`: the kernel of evaluation at
`fun o => o.elim (a(t) / b(t)) t` is the principal ideal generated by `graph a b`. -/
theorem ker_aeval_elim_div_eq_span_graph
    (t : ι → L) (ht : AlgebraicIndependent K t)
    {a b : MvPolynomial ι K} (hb : b ≠ 0) (hab : IsRelPrime a b) :
    RingHom.ker
        (MvPolynomial.aeval
          (fun o => o.elim (MvPolynomial.aeval t a / MvPolynomial.aeval t b) t) :
          MvPolynomial (Option ι) K →ₐ[K] L).toRingHom =
      Ideal.span {graph a b} := by
  ext q
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  exact aeval_elim_div_eq_zero_iff_graph_dvd t ht hb hab q

end Evaluation

end

end IntegrableSystems.CubeType.O2DirectPhase3.RationalGraphKernel
