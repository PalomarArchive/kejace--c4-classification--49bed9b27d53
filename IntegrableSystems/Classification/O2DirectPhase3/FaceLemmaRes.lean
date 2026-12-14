/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceLemmaAlg

/-!
# O2 Direct-Proof Phase 3 — `FaceLemmaRes`: residue field of a prime of a polynomial ring

For a prime ideal `I` of a domain `R` (a `K`-algebra) this module packages:

* the residue field `resF I = Frac(R ⧸ I)` and `ψ : R → resF I` with kernel `I` (`psi_eq_zero_iff`);
* the local ring `R_I = Localization.AtPrime I` with its injective map `ιL` into `Frac R` and its
  residue map `resL` to `resF I`; elements `mk' a s` go to `a / s` in both fields;
* the residue derivation `LDer D` of a derivation `D` of `R` that kills a generator `h` of `I`
  (`LDer_psi`: `LDer D (ψ r) = ψ (D r)`).

These replace the valuations of the paper proof (draft 1, §2.6): `ψ q = 0` iff `h ∣ q`.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux

open Function Finset MvPolynomial

noncomputable section

variable {K R : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
variable (I : Ideal R) [hI : I.IsPrime]

/-- The residue field `Frac(R ⧸ I)`. -/
abbrev resF := FractionRing (R ⧸ I)

/-- The residue map `R → Frac(R ⧸ I)`. -/
def psi : R →+* resF I := (algebraMap (R ⧸ I) (resF I)).comp (Ideal.Quotient.mk I)

theorem psi_eq_zero_iff {r : R} : psi I r = 0 ↔ r ∈ I := by
  rw [psi, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ I) (resF I)),
    Ideal.Quotient.eq_zero_iff_mem]

theorem psi_ne_zero_iff {r : R} : psi I r ≠ 0 ↔ r ∉ I := (psi_eq_zero_iff I).not

/-- The local ring at `I`. -/
abbrev locI := Localization.AtPrime I

omit [IsDomain R] in
private theorem ne_zero_of_primeCompl (y : I.primeCompl) : (y : R) ≠ 0 := fun h0 ↦
  y.2 (h0 ▸ I.zero_mem)

/-- The map `R_I → Frac R`. -/
def iotaL : locI I →+* FractionRing R :=
  IsLocalization.lift (M := I.primeCompl) (g := algebraMap R (FractionRing R)) fun y ↦
    isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr
        (ne_zero_of_primeCompl I y))

/-- The residue map `R_I → Frac(R ⧸ I)`. -/
def resL : locI I →+* resF I :=
  IsLocalization.lift (M := I.primeCompl) (g := psi I) fun y ↦
    isUnit_iff_ne_zero.mpr ((psi_ne_zero_iff I).mpr y.2)

@[simp] theorem iotaL_algebraMap (r : R) :
    iotaL I (algebraMap R (locI I) r) = algebraMap R (FractionRing R) r :=
  IsLocalization.lift_eq _ _

@[simp] theorem resL_algebraMap (r : R) : resL I (algebraMap R (locI I) r) = psi I r :=
  IsLocalization.lift_eq _ _

theorem iotaL_mk' (a : R) (s : I.primeCompl) :
    iotaL I (IsLocalization.mk' (locI I) a s) =
      algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) s := by
  have hs : algebraMap R (FractionRing R) (s : R) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr
      (ne_zero_of_primeCompl I s)
  exact (IsLocalization.lift_mk'_spec _ _ _ _).mpr (by field_simp)

theorem resL_mk' (a : R) (s : I.primeCompl) :
    resL I (IsLocalization.mk' (locI I) a s) = psi I a / psi I s := by
  have hs : psi I (s : R) ≠ 0 := (psi_ne_zero_iff I).mpr s.2
  exact (IsLocalization.lift_mk'_spec _ _ _ _).mpr (by field_simp)

theorem iotaL_injective : Injective (iotaL I) := by
  rw [iotaL, IsLocalization.lift_injective_iff]
  intro x y
  have h1 : Injective (algebraMap R (locI I)) :=
    IsLocalization.injective (locI I) (M := I.primeCompl) fun y hy ↦
      mem_nonZeroDivisors_of_ne_zero (ne_zero_of_primeCompl I ⟨y, hy⟩)
  rw [h1.eq_iff, (IsFractionRing.injective R (FractionRing R)).eq_iff]

theorem iotaL_algebraMap_K (c : K) :
    iotaL I (algebraMap K (locI I) c) = algebraMap K (FractionRing R) c := by
  rw [IsScalarTower.algebraMap_apply K R (locI I), iotaL_algebraMap,
    ← IsScalarTower.algebraMap_apply]

theorem resL_algebraMap_K (c : K) :
    resL I (algebraMap K (locI I) c) = algebraMap K (resF I) c := by
  rw [IsScalarTower.algebraMap_apply K R (locI I), resL_algebraMap, psi, RingHom.comp_apply,
    Ideal.Quotient.mk_algebraMap, ← IsScalarTower.algebraMap_apply]

/-- A ring hom compatible with the `K`-structures commutes with `aeval`. -/
theorem ringHom_aeval {S T : Type*} [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
    (f : S →+* T) (hf : ∀ c : K, f (algebraMap K S c) = algebraMap K T c) {σ : Type*}
    (g : σ → S) (Q : MvPolynomial σ K) : f (aeval g Q) = aeval (f ∘ g) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, hf]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n ih => simp only [map_mul, aeval_X, ih, comp_apply]

/-! ## Residue derivations -/

/-- The residue derivation on `Frac(R ⧸ I)` of a derivation of `R` preserving `I`. -/
def LDer (D : Derivation K R R) (hD : ∀ x ∈ I, D x ∈ I) : Derivation K (resF I) (resF I) :=
  fracDer (quotDer D I hD)

theorem LDer_psi (D : Derivation K R R) (hD : ∀ x ∈ I, D x ∈ I) (r : R) :
    LDer I D hD (psi I r) = psi I (D r) := by
  rw [LDer, psi, RingHom.comp_apply, fracDer_algebraMap, quotDer_mk, RingHom.comp_apply]

/-- Quotient rule for a residue derivation. -/
theorem LDer_psi_div (D : Derivation K R R) (hD : ∀ x ∈ I, D x ∈ I) (a b : R)
    (hb : psi I b ≠ 0) :
    LDer I D hD (psi I a / psi I b) =
      (psi I (D a) * psi I b - psi I a * psi I (D b)) / psi I b ^ 2 := by
  rw [Derivation.leibniz_div, LDer_psi, LDer_psi, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux
