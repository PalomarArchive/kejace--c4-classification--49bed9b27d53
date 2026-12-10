import Mathlib.RingTheory.Extension.Presentation.Submersive
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Flatness of rational maps away from denominator times Jacobian minor

Rational-map version of the Jacobian flatness theorem for R-ds (`docs/conjectures/o2-rds-astra.md`
§§31.2, 39.1), directly applicable to rational cube upper inputs `U_i = N_i / q`.

Over any commutative ring `K`, let `N : Fin n → MvPolynomial (Fin m) K`, `q : MvPolynomial (Fin m) K`,
and let `e : Fin n → Fin m` be an injection. Put
`D = ratJacobianDet N q e = det (fun i j ↦ q * pderiv (e j) (N i) - N i * pderiv (e j) q)`.

* `ratGraphPresentation`: the graph `PreSubmersivePresentation` of `S_q = Localization.Away q`
  over `R = MvPolynomial (Fin n) K` (via `T_i ↦ N_i / q`), with generators `Unit ⊕ Fin m`
  (`t = 1/q` and `x_1, …, x_m`), relations `q * t - 1` and `N_i * t - T_i`, exact kernel
  (`span_range_ratGraphRelation_eq_ker`), and Jacobian equal to `q * (t ^ 2) ^ n * D` in `S_q`
  (`ratGraphPresentation_jacobian`).
* `ratLocSubmersivePresentation`: composing `ratGraphPresentation` with
  `PreSubmersivePresentation.localizationAway` yields a `SubmersivePresentation` of any
  `IsLocalization.Away h T` with `q * D ∣ h` (in particular `h = q * D` or any multiple).
* `isStandardSmooth_rat_of_dvd_away`, `smooth_rat_of_dvd_away`, `flat_rat_of_dvd_away`,
  `ringHom_flat_ratLocMapHom_of_dvd`, and `ringHom_flat_ratLocMapHom`: the actual localization
  ring homomorphism `K[T₁, …, Tₙ] →+* Localization.Away h` sending `T_i ↦ N_i / q` is
  `RingHom.Flat` (and `Algebra.Smooth`) whenever `q * D ∣ h`.

No `q ≠ 0` or `D ≠ 0` assumption is needed for flatness (the zero ring is flat).
-/

namespace IntegrableSystems.CubeType.O2ResidualJacobianRational

open Function MvPolynomial Algebra

noncomputable section

variable {K : Type*} [CommRing K]

/-! ## Cleared rational Jacobian determinant and localization ring homomorphisms -/

/-- The cleared `n × n` rational Jacobian minor
`det (q * ∂_{e j} N_i - N_i * ∂_{e j} q)` for `N_i / q`. -/
def ratJacobianDet {n m : ℕ} (N : Fin n → MvPolynomial (Fin m) K) (q : MvPolynomial (Fin m) K)
    (e : Fin n → Fin m) : MvPolynomial (Fin m) K :=
  (Matrix.of fun i j : Fin n ↦ q * pderiv (e j) (N i) - N i * pderiv (e j) q).det

/-- If `q ∣ h`, then `q` maps to a unit in any localization away from `h`. -/
theorem isUnit_away_of_dvd {S : Type*} [CommRing S] {q h : S} (hq : q ∣ h)
    (T : Type*) [CommRing T] [Algebra S T] [IsLocalization.Away h T] :
    IsUnit (algebraMap S T q) :=
  isUnit_of_dvd_unit (map_dvd (algebraMap S T) hq)
    (IsLocalization.map_units T (⟨h, 1, by simp⟩ : Submonoid.powers h))

/-- The rational ring homomorphism `K[T₁, …, Tₙ] →+* Localization.Away q` sending
`T_i ↦ N_i / q`. -/
def ratAwayQHom {n m : ℕ} (N : Fin n → MvPolynomial (Fin m) K) (q : MvPolynomial (Fin m) K) :
    MvPolynomial (Fin n) K →+* Localization.Away q :=
  eval₂Hom ((algebraMap (MvPolynomial (Fin m) K) (Localization.Away q)).comp C)
    (fun i ↦ algebraMap (MvPolynomial (Fin m) K) (Localization.Away q) (N i) *
      IsLocalization.Away.invSelf (S := Localization.Away q) q)

/-- The rational ring homomorphism `K[T₁, …, Tₙ] →+* T` into any localization `T` away from a
multiple `h` of `q`, sending `T_i ↦ N_i / q`. -/
def ratLocHom {n m : ℕ} (N : Fin n → MvPolynomial (Fin m) K) {q h : MvPolynomial (Fin m) K}
    (hq : q ∣ h) (T : Type*) [CommRing T] [Algebra (MvPolynomial (Fin m) K) T]
    [IsLocalization.Away h T] :
    MvPolynomial (Fin n) K →+* T :=
  eval₂Hom ((algebraMap (MvPolynomial (Fin m) K) T).comp C)
    (fun i ↦ algebraMap (MvPolynomial (Fin m) K) T (N i) *
      ↑(isUnit_away_of_dvd hq T).unit⁻¹)

/-- The rational ring homomorphism `K[T₁, …, Tₙ] →+* Localization.Away h` sending `T_i ↦ N_i / q`
for any multiple `h` of `q`. -/
def ratLocMapHom {n m : ℕ} (N : Fin n → MvPolynomial (Fin m) K) {q h : MvPolynomial (Fin m) K}
    (hq : q ∣ h) :
    MvPolynomial (Fin n) K →+* Localization.Away h :=
  ratLocHom N hq (Localization.Away h)

@[simp]
theorem ratAwayQHom_C {n m : ℕ} (N : Fin n → MvPolynomial (Fin m) K) (q : MvPolynomial (Fin m) K)
    (c : K) :
    ratAwayQHom N q (C c) = algebraMap (MvPolynomial (Fin m) K) (Localization.Away q) (C c) := by
  simp [ratAwayQHom]

@[simp]
theorem ratAwayQHom_X {n m : ℕ} (N : Fin n → MvPolynomial (Fin m) K) (q : MvPolynomial (Fin m) K)
    (i : Fin n) :
    ratAwayQHom N q (X i) =
      algebraMap (MvPolynomial (Fin m) K) (Localization.Away q) (N i) *
        IsLocalization.Away.invSelf (S := Localization.Away q) q := by
  simp [ratAwayQHom]

@[simp]
theorem ratLocHom_C {n m : ℕ} (N : Fin n → MvPolynomial (Fin m) K) {q h : MvPolynomial (Fin m) K}
    (hq : q ∣ h) (T : Type*) [CommRing T] [Algebra (MvPolynomial (Fin m) K) T]
    [IsLocalization.Away h T] (c : K) :
    ratLocHom N hq T (C c) = algebraMap (MvPolynomial (Fin m) K) T (C c) := by
  simp [ratLocHom]

@[simp]
theorem ratLocHom_X {n m : ℕ} (N : Fin n → MvPolynomial (Fin m) K) {q h : MvPolynomial (Fin m) K}
    (hq : q ∣ h) (T : Type*) [CommRing T] [Algebra (MvPolynomial (Fin m) K) T]
    [IsLocalization.Away h T] (i : Fin n) :
    ratLocHom N hq T (X i) =
      algebraMap (MvPolynomial (Fin m) K) T (N i) * ↑(isUnit_away_of_dvd hq T).unit⁻¹ := by
  simp [ratLocHom]

/-- `ratLocHom N hq T (X i)` genuinely represents the fraction `N_i / q` in `T`. -/
theorem ratLocHom_X_mul_q {n m : ℕ} (N : Fin n → MvPolynomial (Fin m) K)
    {q h : MvPolynomial (Fin m) K} (hq : q ∣ h) (T : Type*) [CommRing T]
    [Algebra (MvPolynomial (Fin m) K) T] [IsLocalization.Away h T] (i : Fin n) :
    ratLocHom N hq T (X i) * algebraMap (MvPolynomial (Fin m) K) T q =
      algebraMap (MvPolynomial (Fin m) K) T (N i) := by
  rw [ratLocHom_X, mul_assoc]
  have hinv : (↑(isUnit_away_of_dvd hq T).unit⁻¹ : T) * algebraMap (MvPolynomial (Fin m) K) T q = 1 :=
    IsUnit.val_inv_mul (isUnit_away_of_dvd hq T)
  rw [hinv, mul_one]

/-! ## Graph presentation of `Localization.Away q` over `K[T₁, …, Tₙ]` -/

section Graph

variable {n m : ℕ} (N : Fin n → MvPolynomial (Fin m) K) (q : MvPolynomial (Fin m) K)

/-- Embed `K[x₁, …, xₘ]` into `(K[T₁, …, Tₙ])[t, x₁, …, xₘ]` via `x_j ↦ X (Sum.inr j)`. -/
private def liftS :
    MvPolynomial (Fin m) K →+* MvPolynomial (Unit ⊕ Fin m) (MvPolynomial (Fin n) K) :=
  eval₂Hom (C.comp C) (fun j ↦ X (Sum.inr j))

@[simp]
private theorem liftS_C (c : K) :
    liftS (K := K) (n := n) (m := m) (C c) = C (C c) := by
  simp [liftS]

@[simp]
private theorem liftS_X (j : Fin m) :
    liftS (K := K) (n := n) (m := m) (X j) = X (Sum.inr j) := by
  simp [liftS]

private theorem pderiv_inl_liftS (f : MvPolynomial (Fin m) K) :
    pderiv (Sum.inl ()) (liftS (K := K) (n := n) f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p r hp hr => simp only [map_add, hp, hr, add_zero]
  | mul_X p j ih =>
    simp only [map_mul, liftS_X, pderiv_mul, ih,
      pderiv_X_of_ne (show (Sum.inr j : Unit ⊕ Fin m) ≠ Sum.inl () by simp)]
    simp

private theorem pderiv_inr_liftS (k : Fin m) (f : MvPolynomial (Fin m) K) :
    pderiv (Sum.inr k) (liftS (K := K) (n := n) f) = liftS (pderiv k f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p j ih =>
    simp only [map_mul, liftS_X, pderiv_mul, ih, map_add]
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [pderiv_X_of_ne (show (Sum.inr j : Unit ⊕ Fin m) ≠ Sum.inr k by simp [hjk]),
        pderiv_X_of_ne hjk]
      simp

/-- The generator values in `Localization.Away q`: `inl () ↦ 1/q`, `inr j ↦ X j`. -/
private def ratVal : Unit ⊕ Fin m → Localization.Away q :=
  Sum.elim (fun _ ↦ IsLocalization.Away.invSelf (S := Localization.Away q) q)
    (fun j ↦ algebraMap (MvPolynomial (Fin m) K) (Localization.Away q) (X j))

/-- Evaluating `liftS f` at `ratVal` recovers `algebraMap S (Localization.Away q) f`. -/
private theorem aeval_ratVal_liftS (f : MvPolynomial (Fin m) K) :
    letI : Algebra (MvPolynomial (Fin n) K) (Localization.Away q) := (ratAwayQHom N q).toAlgebra
    aeval (ratVal q) (liftS (K := K) (n := n) f) =
      algebraMap (MvPolynomial (Fin m) K) (Localization.Away q) f := by
  let : Algebra (MvPolynomial (Fin n) K) (Localization.Away q) := (ratAwayQHom N q).toAlgebra
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [liftS_C, aeval_C]
    exact ratAwayQHom_C N q c
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p j ih =>
    rw [map_mul, liftS_X, map_mul, aeval_X, ih, map_mul]
    rfl

/-- Surjectivity of `aeval (ratVal q)` onto `Localization.Away q`. -/
private theorem aeval_ratVal_surjective :
    letI : Algebra (MvPolynomial (Fin n) K) (Localization.Away q) := (ratAwayQHom N q).toAlgebra
    Function.Surjective (aeval (ratVal q) :
      MvPolynomial (Unit ⊕ Fin m) (MvPolynomial (Fin n) K) →ₐ[MvPolynomial (Fin n) K]
        Localization.Away q) := by
  let : Algebra (MvPolynomial (Fin n) K) (Localization.Away q) := (ratAwayQHom N q).toAlgebra
  intro x
  obtain ⟨⟨f, ⟨_, k, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers q) x
  refine ⟨liftS f * (X (Sum.inl ())) ^ k, ?_⟩
  rw [map_mul, map_pow, aeval_ratVal_liftS, aeval_X]
  simp only [ratVal, Sum.elim_inl]
  have hqt : algebraMap (MvPolynomial (Fin m) K) (Localization.Away q) q *
      IsLocalization.Away.invSelf (S := Localization.Away q) q = 1 :=
    IsLocalization.Away.mul_invSelf q
  have hpow : algebraMap (MvPolynomial (Fin m) K) (Localization.Away q) (q ^ k) *
      (IsLocalization.Away.invSelf (S := Localization.Away q) q) ^ k = 1 := by
    rw [map_pow, ← mul_pow, hqt, one_pow]
  calc
    algebraMap (MvPolynomial (Fin m) K) (Localization.Away q) f *
        (IsLocalization.Away.invSelf (S := Localization.Away q) q) ^ k
      = (x * algebraMap (MvPolynomial (Fin m) K) (Localization.Away q) (q ^ k)) *
        (IsLocalization.Away.invSelf (S := Localization.Away q) q) ^ k := by rw [hx]
    _ = x * (algebraMap (MvPolynomial (Fin m) K) (Localization.Away q) (q ^ k) *
        (IsLocalization.Away.invSelf (S := Localization.Away q) q) ^ k) := by ring
    _ = x := by rw [hpow, mul_one]

/-- The graph generators of `Localization.Away q` over `K[T₁, …, Tₙ]`. -/
def ratGraphGenerators :
    letI : Algebra (MvPolynomial (Fin n) K) (Localization.Away q) := (ratAwayQHom N q).toAlgebra
    Algebra.Generators (MvPolynomial (Fin n) K) (Localization.Away q) (Unit ⊕ Fin m) :=
  letI : Algebra (MvPolynomial (Fin n) K) (Localization.Away q) := (ratAwayQHom N q).toAlgebra
  Generators.ofSurjective (ratVal q) (aeval_ratVal_surjective N q)

/-- The graph relations in `(K[T₁, …, Tₙ])[t, x₁, …, xₘ]`:
`inl () ↦ q * t - 1`, `inr i ↦ N_i * t - T_i`. -/
def ratGraphRelation :
    Unit ⊕ Fin n → MvPolynomial (Unit ⊕ Fin m) (MvPolynomial (Fin n) K)
  | Sum.inl () => liftS q * X (Sum.inl ()) - 1
  | Sum.inr i => liftS (N i) * X (Sum.inl ()) - C (X i)

/-- Map `S[t] = MvPolynomial Unit S` into `(K[T₁, …, Tₙ])[t, x₁, …, xₘ]`. -/
private def inclSt :
    MvPolynomial Unit (MvPolynomial (Fin m) K) →+*
      MvPolynomial (Unit ⊕ Fin m) (MvPolynomial (Fin n) K) :=
  eval₂Hom (liftS (K := K) (n := n)) (fun _ ↦ X (Sum.inl ()))

@[simp]
private theorem inclSt_C (f : MvPolynomial (Fin m) K) :
    inclSt (K := K) (n := n) (C f) = liftS f := by
  simp [inclSt]

@[simp]
private theorem inclSt_X :
    inclSt (K := K) (n := n) (m := m) (X ()) = X (Sum.inl ()) := by
  simp [inclSt]

/-- Eliminate `T_i ↦ N_i * t` from `(K[T₁, …, Tₙ])[t, x₁, …, xₘ]` into `S[t]`. -/
private def elimT :
    MvPolynomial (Unit ⊕ Fin m) (MvPolynomial (Fin n) K) →+*
      MvPolynomial Unit (MvPolynomial (Fin m) K) :=
  eval₂Hom
    (eval₂Hom (C.comp C) (fun i ↦ C (N i) * X ()))
    (Sum.elim (fun _ ↦ X ()) (fun j ↦ C (X j)))

private theorem inclSt_elimT_C_sub_mem (r : MvPolynomial (Fin n) K) :
    C r - inclSt (K := K) (n := n) (elimT N (C r)) ∈ Ideal.span (Set.range (ratGraphRelation N q)) := by
  set I := Ideal.span (Set.range (ratGraphRelation N q))
  induction r using MvPolynomial.induction_on with
  | C c =>
    have h0 : inclSt (K := K) (n := n) (elimT N (C (C c))) = C (C c) := by
      simp [elimT, inclSt]
    rw [h0, sub_self]
    exact I.zero_mem
  | add p r hp hr =>
    simp only [map_add]
    have h : C p + C r - (inclSt (elimT N (C p)) + inclSt (elimT N (C r))) =
        (C p - inclSt (elimT N (C p))) + (C r - inclSt (elimT N (C r))) := by ring
    rw [h]
    exact I.add_mem hp hr
  | mul_X p i ih =>
    have hXi : inclSt (K := K) (n := n) (elimT N (C (X i))) = liftS (N i) * X (Sum.inl ()) := by
      simp [elimT, inclSt]
    rw [map_mul, map_mul, map_mul, hXi]
    have h : C p * C (X i) - inclSt (elimT N (C p)) * (liftS (N i) * X (Sum.inl ())) =
        (C p - inclSt (elimT N (C p))) * C (X i) -
          inclSt (elimT N (C p)) * ratGraphRelation N q (Sum.inr i) := by
      unfold ratGraphRelation
      ring
    rw [h]
    exact I.sub_mem (I.mul_mem_right _ ih)
      (I.mul_mem_left _ (Ideal.subset_span ⟨Sum.inr i, rfl⟩))

private theorem sub_inclSt_elimT_mem
    (F : MvPolynomial (Unit ⊕ Fin m) (MvPolynomial (Fin n) K)) :
    F - inclSt (K := K) (n := n) (elimT N F) ∈ Ideal.span (Set.range (ratGraphRelation N q)) := by
  set I := Ideal.span (Set.range (ratGraphRelation N q))
  induction F using MvPolynomial.induction_on with
  | C r => exact inclSt_elimT_C_sub_mem N q r
  | add p r hp hr =>
    simp only [map_add]
    have h : p + r - (inclSt (elimT N p) + inclSt (elimT N r)) =
        (p - inclSt (elimT N p)) + (r - inclSt (elimT N r)) := by ring
    rw [h]
    exact I.add_mem hp hr
  | mul_X p u ih =>
    have hXu : inclSt (K := K) (n := n) (elimT N (X u)) = X u := by
      cases u with
      | inl u => cases u; simp [elimT, inclSt]
      | inr j => simp [elimT, inclSt]
    rw [map_mul, map_mul, hXu]
    have h : p * X u - inclSt (elimT N p) * X u = (p - inclSt (elimT N p)) * X u := by ring
    rw [h]
    exact I.mul_mem_right _ ih

private theorem aeval_ratVal_inclSt (G : MvPolynomial Unit (MvPolynomial (Fin m) K)) :
    letI : Algebra (MvPolynomial (Fin n) K) (Localization.Away q) := (ratAwayQHom N q).toAlgebra
    aeval (ratVal q) (inclSt (K := K) (n := n) G) =
      aeval (fun _ : Unit ↦ IsLocalization.Away.invSelf (S := Localization.Away q) q) G := by
  let : Algebra (MvPolynomial (Fin n) K) (Localization.Away q) := (ratAwayQHom N q).toAlgebra
  induction G using MvPolynomial.induction_on with
  | C f =>
    rw [inclSt_C, aeval_ratVal_liftS, aeval_C]
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p u ih =>
    cases u
    rw [map_mul, inclSt_X, map_mul, aeval_X, ih, map_mul, aeval_X]
    rfl

/-- Exact graph kernel: `ratGraphRelation N q` generates the kernel of
`(K[T₁, …, Tₙ])[t, x₁, …, xₘ] → Localization.Away q`. -/
theorem span_range_ratGraphRelation_eq_ker :
    letI : Algebra (MvPolynomial (Fin n) K) (Localization.Away q) := (ratAwayQHom N q).toAlgebra
    Ideal.span (Set.range (ratGraphRelation N q)) = (ratGraphGenerators N q).ker := by
  let : Algebra (MvPolynomial (Fin n) K) (Localization.Away q) := (ratAwayQHom N q).toAlgebra
  have hval : (ratGraphGenerators N q).val = ratVal q := rfl
  have hle : Ideal.span (Set.range (ratGraphRelation N q)) ≤ (ratGraphGenerators N q).ker := by
    rw [Ideal.span_le]
    rintro _ ⟨u, rfl⟩
    simp only [Generators.ker_eq_ker_aeval_val, SetLike.mem_coe, RingHom.mem_ker, hval]
    cases u with
    | inl u =>
      cases u
      change aeval (ratVal q) (liftS q * X (Sum.inl ()) - 1) = 0
      rw [map_sub, map_mul, map_one, aeval_ratVal_liftS, aeval_X]
      simp only [ratVal, Sum.elim_inl, IsLocalization.Away.mul_invSelf, sub_self]
    | inr i =>
      change aeval (ratVal q) (liftS (N i) * X (Sum.inl ()) - C (X i)) = 0
      rw [map_sub, map_mul, aeval_ratVal_liftS, aeval_X, aeval_C]
      change algebraMap (MvPolynomial (Fin m) K) (Localization.Away q) (N i) *
          IsLocalization.Away.invSelf (S := Localization.Away q) q - ratAwayQHom N q (X i) = 0
      rw [ratAwayQHom_X, sub_self]
  apply le_antisymm hle
  intro F hF
  have hF0 : aeval (ratVal q) F = 0 := by
    rw [Generators.ker_eq_ker_aeval_val, RingHom.mem_ker, hval] at hF
    exact hF
  have hsub : F - inclSt (K := K) (n := n) (elimT N F) ∈
      Ideal.span (Set.range (ratGraphRelation N q)) :=
    sub_inclSt_elimT_mem N q F
  have hsub0 : aeval (ratVal q) (F - inclSt (K := K) (n := n) (elimT N F)) = 0 := by
    have hmem := hle hsub
    rw [Generators.ker_eq_ker_aeval_val, RingHom.mem_ker, hval] at hmem
    exact hmem
  have hG0 : aeval (fun _ : Unit ↦ IsLocalization.Away.invSelf (S := Localization.Away q) q)
      (elimT N F) = 0 := by
    rw [← aeval_ratVal_inclSt N q]
    rw [map_sub, hF0, zero_sub, neg_eq_zero] at hsub0
    exact hsub0
  have hmem_loc : elimT N F ∈ Ideal.span (Set.range
      (Presentation.localizationAway (Localization.Away q) q).relation) := by
    rw [(Presentation.localizationAway (Localization.Away q) q).span_range_relation_eq_ker,
      Generators.ker_eq_ker_aeval_val, RingHom.mem_ker]
    exact hG0
  have hrange : Set.range (Presentation.localizationAway (Localization.Away q) q).relation =
      {C q * X () - 1} := by
    ext x
    simp [Presentation.localizationAway]
  rw [hrange, Ideal.mem_span_singleton] at hmem_loc
  obtain ⟨G, hG⟩ := hmem_loc
  have hincl : inclSt (K := K) (n := n) (elimT N F) ∈
      Ideal.span (Set.range (ratGraphRelation N q)) := by
    rw [hG, map_mul, map_sub, map_mul, map_one, inclSt_C, inclSt_X]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨Sum.inl (), rfl⟩)
  have hFeq : F = (F - inclSt (K := K) (n := n) (elimT N F)) +
      inclSt (K := K) (n := n) (elimT N F) := by ring
  rw [hFeq]
  exact Ideal.add_mem _ hsub hincl

/-- The graph `PreSubmersivePresentation` of `Localization.Away q` over `K[T₁, …, Tₙ]` associated
to an injection `e : Fin n → Fin m`. -/
def ratGraphPresentation (e : Fin n → Fin m) (he : Function.Injective e) :
    letI : Algebra (MvPolynomial (Fin n) K) (Localization.Away q) := (ratAwayQHom N q).toAlgebra
    PreSubmersivePresentation (MvPolynomial (Fin n) K) (Localization.Away q)
      (Unit ⊕ Fin m) (Unit ⊕ Fin n) :=
  letI : Algebra (MvPolynomial (Fin n) K) (Localization.Away q) := (ratAwayQHom N q).toAlgebra
  { toGenerators := ratGraphGenerators N q
    relation := ratGraphRelation N q
    span_range_relation_eq_ker := span_range_ratGraphRelation_eq_ker N q
    map := Sum.map id e
    map_inj := Function.Injective.sumMap injective_id he }

/-- The Jacobian of `ratGraphPresentation N q e he` in `Localization.Away q` equals
`q * (t ^ 2) ^ n * ratJacobianDet N q e`, where `t = invSelf q`. -/
theorem ratGraphPresentation_jacobian (e : Fin n → Fin m) (he : Function.Injective e) :
    letI : Algebra (MvPolynomial (Fin n) K) (Localization.Away q) := (ratAwayQHom N q).toAlgebra
    (ratGraphPresentation N q e he).jacobian =
      algebraMap (MvPolynomial (Fin m) K) (Localization.Away q) q *
        (IsLocalization.Away.invSelf (S := Localization.Away q) q ^ 2) ^ n *
        algebraMap (MvPolynomial (Fin m) K) (Localization.Away q) (ratJacobianDet N q e) := by
  let : Algebra (MvPolynomial (Fin n) K) (Localization.Away q) := (ratAwayQHom N q).toAlgebra
  set S_q := Localization.Away q
  set φ : MvPolynomial (Fin m) K →+* S_q := algebraMap (MvPolynomial (Fin m) K) S_q
  set t : S_q := IsLocalization.Away.invSelf (S := S_q) q
  have hqt : φ q * t = 1 := IsLocalization.Away.mul_invSelf q
  have htq : t * φ q = 1 := by rw [mul_comm, hqt]
  rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, RingHom.map_det]
  set M : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) S_q :=
    (algebraMap (ratGraphPresentation N q e he).Ring S_q).mapMatrix
      (ratGraphPresentation N q e he).jacobiMatrix
  -- Compute the four blocks of `M`.
  let A : Matrix Unit Unit S_q := Matrix.of fun _ _ ↦ φ q
  let B : Matrix Unit (Fin n) S_q := Matrix.of fun _ j ↦ φ (N j)
  let Cmat : Matrix (Fin n) Unit S_q := Matrix.of fun i _ ↦ φ (pderiv (e i) q) * t
  let Dmat : Matrix (Fin n) (Fin n) S_q := Matrix.of fun i j ↦ φ (pderiv (e i) (N j)) * t
  have hM : M = Matrix.fromBlocks A B Cmat Dmat := by
    ext a b : 1
    simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply,
      PreSubmersivePresentation.jacobiMatrix_apply]
    cases a with
    | inl u =>
      cases u
      cases b with
      | inl v =>
        cases v
        change aeval (ratVal q) (pderiv (Sum.inl ()) (liftS q * X (Sum.inl ()) - 1)) = φ q
        rw [map_sub, pderiv_mul, pderiv_inl_liftS, pderiv_X_self, pderiv_one]
        simp only [zero_mul, mul_one, zero_add, sub_zero, aeval_ratVal_liftS]
        rfl
      | inr j =>
        change aeval (ratVal q) (pderiv (Sum.inl ()) (liftS (N j) * X (Sum.inl ()) - C (X j))) =
          φ (N j)
        rw [map_sub, pderiv_mul, pderiv_inl_liftS, pderiv_X_self, pderiv_C]
        simp only [zero_mul, mul_one, zero_add, sub_zero, aeval_ratVal_liftS]
        rfl
    | inr i =>
      cases b with
      | inl v =>
        cases v
        change aeval (ratVal q) (pderiv (Sum.inr (e i)) (liftS q * X (Sum.inl ()) - 1)) =
          φ (pderiv (e i) q) * t
        rw [map_sub, pderiv_mul, pderiv_inr_liftS,
          pderiv_X_of_ne (show (Sum.inl () : Unit ⊕ Fin m) ≠ Sum.inr (e i) by simp), pderiv_one,
          mul_zero, add_zero, sub_zero, map_mul, aeval_ratVal_liftS, aeval_X]
        rfl
      | inr j =>
        change aeval (ratVal q) (pderiv (Sum.inr (e i)) (liftS (N j) * X (Sum.inl ()) - C (X j))) =
          φ (pderiv (e i) (N j)) * t
        rw [map_sub, pderiv_mul, pderiv_inr_liftS,
          pderiv_X_of_ne (show (Sum.inl () : Unit ⊕ Fin m) ≠ Sum.inr (e i) by simp), pderiv_C,
          mul_zero, add_zero, sub_zero, map_mul, aeval_ratVal_liftS, aeval_X]
        rfl
  -- Schur complement via left multiplication by a unit lower-triangular block matrix `L`.
  let tMat : Matrix Unit Unit S_q := Matrix.of fun _ _ ↦ t
  let L : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) S_q :=
    Matrix.fromBlocks (1 : Matrix Unit Unit S_q) 0 (-(Cmat * tMat)) (1 : Matrix (Fin n) (Fin n) S_q)
  have hLdet : L.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hCA : -(Cmat * tMat) * A + (1 : Matrix (Fin n) (Fin n) S_q) * Cmat = 0 := by
    rw [Matrix.one_mul]
    ext i u : 1
    cases u
    simp [Matrix.mul_apply, Cmat, tMat, A, mul_assoc, htq]
  have hLM : L * M = Matrix.fromBlocks A B 0 (Dmat - Cmat * tMat * B) := by
    rw [hM, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero,
      Matrix.one_mul, Matrix.zero_mul, add_zero, hCA, Matrix.one_mul, Matrix.neg_mul,
      neg_add_eq_sub]
  have hdetM : M.det = A.det * (Dmat - Cmat * tMat * B).det := by
    have h1 := congrArg Matrix.det hLM
    rw [Matrix.det_mul, hLdet, one_mul, Matrix.det_fromBlocks_zero₂₁] at h1
    exact h1
  have hAdet : A.det = φ q := by
    simp [A, Matrix.det_unique]
  have hSchur : Dmat - Cmat * tMat * B =
      (t ^ 2) • Matrix.transpose (φ.mapMatrix (Matrix.of fun i j : Fin n ↦
        q * pderiv (e j) (N i) - N i * pderiv (e j) q)) := by
    ext i j : 1
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Fintype.sum_unique, Dmat, Cmat, tMat, B, map_sub, map_mul]
    have hstep : t ^ 2 * (φ q * φ (pderiv (e i) (N j)) - φ (N j) * φ (pderiv (e i) q)) =
        (t * φ q) * (φ (pderiv (e i) (N j)) * t) - φ (pderiv (e i) q) * t * t * φ (N j) := by
      ring
    rw [hstep, htq, one_mul]
  rw [hdetM, hAdet, hSchur, Matrix.det_smul, Matrix.det_transpose, ← RingHom.map_det,
    Fintype.card_fin]
  change φ q * ((t ^ 2) ^ n * φ (ratJacobianDet N q e)) =
    φ q * (t ^ 2) ^ n * φ (ratJacobianDet N q e)
  ring

end Graph

/-! ## Composition with localization away from any multiple `h` of `q * D` -/

section Localization

variable {n m : ℕ} (N : Fin n → MvPolynomial (Fin m) K) (q : MvPolynomial (Fin m) K)
  (e : Fin n → Fin m)

/-- If `T` is a localization of `S` away from `h` and `q ∣ h`, then `T` is also a localization
of `Localization.Away q` away from `algebraMap S (Localization.Away q) h`. -/
private theorem isLocalization_away_of_dvd {S : Type*} [CommRing S] {q h : S} (hq : q ∣ h)
    (T : Type*) [CommRing T] [Algebra S T] [IsLocalization.Away h T] :
    letI : Algebra (Localization.Away q) T :=
      (IsLocalization.Away.lift q (isUnit_away_of_dvd hq T)).toAlgebra
    IsLocalization.Away (algebraMap S (Localization.Away q) h) T := by
  let : Algebra (Localization.Away q) T :=
    (IsLocalization.Away.lift q (isUnit_away_of_dvd hq T)).toAlgebra
  have hcomp : ∀ s : S,
      algebraMap (Localization.Away q) T (algebraMap S (Localization.Away q) s) =
        algebraMap S T s := fun s ↦
    IsLocalization.Away.lift_eq q (isUnit_away_of_dvd hq T) s
  refine IsLocalization.Away.mk (algebraMap S (Localization.Away q) h) ?_ ?_ ?_
  · rw [hcomp]
    exact IsLocalization.map_units T (⟨h, 1, by simp⟩ : Submonoid.powers h)
  · intro z
    obtain ⟨⟨s, ⟨_, k, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers h) z
    refine ⟨k, algebraMap S (Localization.Away q) s, ?_⟩
    simpa [hcomp, map_pow] using hz
  · intro x y hxy
    obtain ⟨⟨s₁, ⟨_, a, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers q) x
    obtain ⟨⟨s₂, ⟨_, b, rfl⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers q) y
    have hST : algebraMap S T (s₁ * q ^ b) = algebraMap S T (s₂ * q ^ a) := by
      have hxT := congrArg (algebraMap (Localization.Away q) T) hx
      have hyT := congrArg (algebraMap (Localization.Away q) T) hy
      simp only [map_mul, hcomp] at hxT hyT
      calc
        algebraMap S T (s₁ * q ^ b)
          = (algebraMap (Localization.Away q) T x * algebraMap S T (q ^ a)) * algebraMap S T (q ^ b) := by
            rw [map_mul, ← hxT]
        _ = (algebraMap (Localization.Away q) T y * algebraMap S T (q ^ b)) * algebraMap S T (q ^ a) := by
            rw [hxy]; ring
        _ = algebraMap S T (s₂ * q ^ a) := by
            rw [hyT, map_mul]
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers h) hST
    refine ⟨k, ?_⟩
    have hk' := congrArg (algebraMap S (Localization.Away q)) hk
    simp only [map_mul, map_pow] at hk'
    have hq_unit : IsUnit (algebraMap S (Localization.Away q) q) :=
      IsLocalization.map_units (Localization.Away q) (⟨q, 1, by simp⟩ : Submonoid.powers q)
    have hqab : IsUnit (algebraMap S (Localization.Away q) (q ^ a) *
        algebraMap S (Localization.Away q) (q ^ b)) := by
      rw [map_pow, map_pow]
      exact (hq_unit.pow a).mul (hq_unit.pow b)
    apply hqab.mul_right_cancel
    calc
      (algebraMap S (Localization.Away q) h ^ k * x) *
          (algebraMap S (Localization.Away q) (q ^ a) * algebraMap S (Localization.Away q) (q ^ b))
        = algebraMap S (Localization.Away q) h ^ k *
            (x * algebraMap S (Localization.Away q) (q ^ a)) *
            algebraMap S (Localization.Away q) (q ^ b) := by ring
      _ = algebraMap S (Localization.Away q) h ^ k *
            (algebraMap S (Localization.Away q) s₁ * algebraMap S (Localization.Away q) (q ^ b)) := by
          rw [hx]; ring
      _ = algebraMap S (Localization.Away q) h ^ k *
            (algebraMap S (Localization.Away q) s₂ * algebraMap S (Localization.Away q) (q ^ a)) := by
          simpa [map_pow] using hk'
      _ = algebraMap S (Localization.Away q) h ^ k *
            (y * algebraMap S (Localization.Away q) (q ^ b)) *
            algebraMap S (Localization.Away q) (q ^ a) := by
          rw [hy]; ring
      _ = (algebraMap S (Localization.Away q) h ^ k * y) *
          (algebraMap S (Localization.Away q) (q ^ a) * algebraMap S (Localization.Away q) (q ^ b)) := by
          ring

/-- Compatibility of `ratLocHom` with `IsLocalization.Away.lift ∘ ratAwayQHom`. -/
private theorem lift_comp_ratAwayQHom {h : MvPolynomial (Fin m) K} (hq : q ∣ h)
    (T : Type*) [CommRing T] [Algebra (MvPolynomial (Fin m) K) T] [IsLocalization.Away h T] :
    (IsLocalization.Away.lift q (isUnit_away_of_dvd hq T)).comp (ratAwayQHom N q) =
      ratLocHom N hq T := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, ratAwayQHom_C, ratLocHom_C,
      IsLocalization.Away.lift_eq]
  · intro i
    simp only [RingHom.comp_apply, ratAwayQHom_X, ratLocHom_X, map_mul,
      IsLocalization.Away.lift_eq]
    congr 1
    apply (isUnit_away_of_dvd hq T).mul_left_cancel
    calc
      algebraMap (MvPolynomial (Fin m) K) T q *
          IsLocalization.Away.lift q (isUnit_away_of_dvd hq T)
            (IsLocalization.Away.invSelf (S := Localization.Away q) q)
        = IsLocalization.Away.lift q (isUnit_away_of_dvd hq T)
            (algebraMap (MvPolynomial (Fin m) K) (Localization.Away q) q *
              IsLocalization.Away.invSelf (S := Localization.Away q) q) := by
          rw [map_mul, IsLocalization.Away.lift_eq]
      _ = 1 := by rw [IsLocalization.Away.mul_invSelf, map_one]
      _ = algebraMap (MvPolynomial (Fin m) K) T q * ↑(isUnit_away_of_dvd hq T).unit⁻¹ := by
          exact (IsUnit.mul_val_inv (isUnit_away_of_dvd hq T)).symm

/-- Composing `ratGraphPresentation` with `PreSubmersivePresentation.localizationAway` yields a
`SubmersivePresentation` of any localization `T` away from a multiple `h` of
`q * ratJacobianDet N q e`. -/
def ratLocSubmersivePresentation (he : Function.Injective e)
    {h : MvPolynomial (Fin m) K} (hdvd : q * ratJacobianDet N q e ∣ h)
    (T : Type*) [CommRing T] [Algebra (MvPolynomial (Fin m) K) T] [IsLocalization.Away h T] :
    letI : Algebra (MvPolynomial (Fin n) K) T :=
      (ratLocHom N (dvd_trans (dvd_mul_right q _) hdvd) T).toAlgebra
    SubmersivePresentation (MvPolynomial (Fin n) K) T (Unit ⊕ (Unit ⊕ Fin m)) (Unit ⊕ (Unit ⊕ Fin n)) := by
  have hq : q ∣ h := dvd_trans (dvd_mul_right q _) hdvd
  have hD : ratJacobianDet N q e ∣ h := dvd_trans (dvd_mul_left _ q) hdvd
  letI : Algebra (MvPolynomial (Fin n) K) (Localization.Away q) := (ratAwayQHom N q).toAlgebra
  letI : Algebra (Localization.Away q) T :=
    (IsLocalization.Away.lift q (isUnit_away_of_dvd hq T)).toAlgebra
  letI : Algebra (MvPolynomial (Fin n) K) T := (ratLocHom N hq T).toAlgebra
  haveI : IsScalarTower (MvPolynomial (Fin n) K) (Localization.Away q) T :=
    IsScalarTower.of_algebraMap_eq' (lift_comp_ratAwayQHom N q hq T).symm
  haveI : IsLocalization.Away (algebraMap (MvPolynomial (Fin m) K) (Localization.Away q) h) T :=
    isLocalization_away_of_dvd hq T
  let P := ratGraphPresentation N q e he
  let Q := PreSubmersivePresentation.localizationAway (R := Localization.Away q) T
    (algebraMap (MvPolynomial (Fin m) K) (Localization.Away q) h)
  refine ⟨Q.comp P, ?_⟩
  rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def,
    PreSubmersivePresentation.localizationAway_jacobian, ratGraphPresentation_jacobian]
  simp only [map_mul, map_pow]
  have hlift : ∀ s : MvPolynomial (Fin m) K,
      algebraMap (Localization.Away q) T (algebraMap (MvPolynomial (Fin m) K) (Localization.Away q) s) =
        algebraMap (MvPolynomial (Fin m) K) T s := fun s ↦
    IsLocalization.Away.lift_eq q (isUnit_away_of_dvd hq T) s
  rw [hlift q, hlift (ratJacobianDet N q e), hlift h]
  have hhU : IsUnit (algebraMap (MvPolynomial (Fin m) K) T h) :=
    IsLocalization.map_units T (⟨h, 1, by simp⟩ : Submonoid.powers h)
  have hqU : IsUnit (algebraMap (MvPolynomial (Fin m) K) T q) :=
    isUnit_away_of_dvd hq T
  have hDU : IsUnit (algebraMap (MvPolynomial (Fin m) K) T (ratJacobianDet N q e)) :=
    isUnit_away_of_dvd hD T
  have htU : IsUnit (algebraMap (Localization.Away q) T
      (IsLocalization.Away.invSelf (S := Localization.Away q) q)) :=
    (isUnit_iff_exists_inv.mpr ⟨algebraMap (MvPolynomial (Fin m) K) (Localization.Away q) q,
      by rw [mul_comm, IsLocalization.Away.mul_invSelf]⟩).map
      (algebraMap (Localization.Away q) T)
  exact ((hqU.mul ((htU.pow 2).pow n)).mul hDU).mul hhU

/-- Any localization away from a multiple `h` of `q * ratJacobianDet N q e` is standard smooth
over `K[T₁, …, Tₙ]`. -/
theorem isStandardSmooth_rat_of_dvd_away (he : Function.Injective e)
    {h : MvPolynomial (Fin m) K} (hdvd : q * ratJacobianDet N q e ∣ h)
    (T : Type*) [CommRing T] [Algebra (MvPolynomial (Fin m) K) T] [IsLocalization.Away h T] :
    letI : Algebra (MvPolynomial (Fin n) K) T :=
      (ratLocHom N (dvd_trans (dvd_mul_right q _) hdvd) T).toAlgebra
    Algebra.IsStandardSmooth (MvPolynomial (Fin n) K) T := by
  let : Algebra (MvPolynomial (Fin n) K) T :=
    (ratLocHom N (dvd_trans (dvd_mul_right q _) hdvd) T).toAlgebra
  exact (ratLocSubmersivePresentation N q e he hdvd T).isStandardSmooth

/-- Any localization away from a multiple `h` of `q * ratJacobianDet N q e` is smooth
over `K[T₁, …, Tₙ]`. -/
theorem smooth_rat_of_dvd_away (he : Function.Injective e)
    {h : MvPolynomial (Fin m) K} (hdvd : q * ratJacobianDet N q e ∣ h)
    (T : Type*) [CommRing T] [Algebra (MvPolynomial (Fin m) K) T] [IsLocalization.Away h T] :
    letI : Algebra (MvPolynomial (Fin n) K) T :=
      (ratLocHom N (dvd_trans (dvd_mul_right q _) hdvd) T).toAlgebra
    Algebra.Smooth (MvPolynomial (Fin n) K) T := by
  let : Algebra (MvPolynomial (Fin n) K) T :=
    (ratLocHom N (dvd_trans (dvd_mul_right q _) hdvd) T).toAlgebra
  have : Algebra.IsStandardSmooth (MvPolynomial (Fin n) K) T :=
    isStandardSmooth_rat_of_dvd_away N q e he hdvd T
  infer_instance

/-- Any localization away from a multiple `h` of `q * ratJacobianDet N q e` is flat
over `K[T₁, …, Tₙ]`. -/
theorem flat_rat_of_dvd_away (he : Function.Injective e)
    {h : MvPolynomial (Fin m) K} (hdvd : q * ratJacobianDet N q e ∣ h)
    (T : Type*) [CommRing T] [Algebra (MvPolynomial (Fin m) K) T] [IsLocalization.Away h T] :
    letI : Algebra (MvPolynomial (Fin n) K) T :=
      (ratLocHom N (dvd_trans (dvd_mul_right q _) hdvd) T).toAlgebra
    Module.Flat (MvPolynomial (Fin n) K) T := by
  let : Algebra (MvPolynomial (Fin n) K) T :=
    (ratLocHom N (dvd_trans (dvd_mul_right q _) hdvd) T).toAlgebra
  have : Algebra.Smooth (MvPolynomial (Fin n) K) T :=
    smooth_rat_of_dvd_away N q e he hdvd T
  exact Algebra.Smooth.flat (MvPolynomial (Fin n) K) T

/-- **`RingHom.Flat` for `K[T₁, …, Tₙ] →+* Localization.Away h`** (sending `T_i ↦ N_i / q`)
whenever `q * ratJacobianDet N q e ∣ h`. -/
theorem ringHom_flat_ratLocMapHom_of_dvd (he : Function.Injective e)
    {h : MvPolynomial (Fin m) K} (hdvd : q * ratJacobianDet N q e ∣ h) :
    (ratLocMapHom N (dvd_trans (dvd_mul_right q _) hdvd)).Flat :=
  flat_rat_of_dvd_away N q e he hdvd (Localization.Away h)

/-- **`RingHom.Flat` for `K[T₁, …, Tₙ] →+* Localization.Away (q * ratJacobianDet N q e)`**:
the rational map `T_i ↦ N_i / q` is flat after inverting `q * D`. -/
theorem ringHom_flat_ratLocMapHom (he : Function.Injective e) :
    (ratLocMapHom N (dvd_mul_right q (ratJacobianDet N q e))).Flat :=
  ringHom_flat_ratLocMapHom_of_dvd N q e he dvd_rfl

end Localization

end

end IntegrableSystems.CubeType.O2ResidualJacobianRational
