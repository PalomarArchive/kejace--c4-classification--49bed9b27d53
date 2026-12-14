module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceRank2Couple

/-!
# Phase 3 (`FaceRank2SingleCube`): Single-Cube Pullback & 4-Variable Slope / Frobenius Engine

Provides the shared algebraic engine for BOTH `FaceRank2_13` and `FaceRank2_12`:

1. **Single-Cube Pullback (`singleCubeCoord`, `embedUpperCube`)**:
   for any irreducible, full-support, multi-affine, generically agreeing `P` and any upper cube
   `i : Fin 4`, constructs the injective `K`-algebra embedding
   `embedUpperCube : RatF (Fin 7) K →ₐ[K] RatF (Fin 11) K`
   sending `singleCubeCoord P s ↦ cubeRestrict P ⟨4 + i, _⟩ s` for all `s : Fin 8`.
2. **Single-Cube Coupled Derivatives (`singleCube_coupled_props`, `singleCube_coupled_pderiv_hi`,
   `singleCube_coupled_pderiv_lo_ratio`, `singleCube_coupled_pderiv_lo_ne_zero`)**:
   explicit chain-rule formulas for `pderivFrac j (singleCubeCoord P 7)` under constant-Möbius
   face coupling `Φ(hi) = N(Φ(lo))`.
3. **4-Variable Slope Frobenius Identity (`frobenius_4var`)**:
   for `w j := toRat (wronsk4 j a b) / toRat (wronsk4 3 a b)`:
   `pderivFrac k (w j) - pderivFrac j (w k) + w j * pderivFrac 3 (w k) - w k * pderivFrac 3 (w j) = 0`.
4. **Pure-Algebra Multiplicative Separation (`sep_mul_of_log_deriv_free`, `sep_mul_2var_of_log_deriv_free`)**:
   zero-integral specialization proofs showing that a nonzero `f : RatF (Fin 4) K` with separated
   log-derivatives factors as `f = F * G`.

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. Single-Cube Coordinates in `RatF (Fin 7) K` and Upper-Cube Embedding -/

/-- Restrict a polynomial `Q ∈ K[X₀..X₇]` (with `7 ∉ Q.vars`) to `K[X₀..X₆]`. -/
def lo7Poly (Q : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 7) K :=
  MvPolynomial.aeval (fun s : Fin 8 ↦ if h : s.val < 7 then (X ⟨s.val, h⟩ : MvPolynomial (Fin 7) K) else 0) Q

/-- Embed `K[X₀..X₆]` into `K[X₀..X₇]` via `Fin.castSucc`. -/
def lift7to8 : MvPolynomial (Fin 7) K →ₐ[K] MvPolynomial (Fin 8) K :=
  MvPolynomial.rename Fin.castSucc

theorem notMem_vars_lift7to8 (q : MvPolynomial (Fin 7) K) :
    (7 : Fin 8) ∉ (lift7to8 q).vars := by
  intro hmem
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (vars_rename Fin.castSucc q hmem)
  have hlt : (Fin.castSucc j : Fin 8).val < 7 := j.isLt
  have h7v : (7 : Fin 8).val = 7 := rfl
  rw [hj, h7v] at hlt; omega

theorem lift7to8_lo7Poly {Q : MvPolynomial (Fin 8) K} (h7 : (7 : Fin 8) ∉ Q.vars) :
    lift7to8 (lo7Poly Q) = Q := by
  conv_lhs => unfold lo7Poly; rw [as_sum Q, map_sum, map_sum]
  conv_rhs => rw [as_sum Q]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm7 : m 7 = 0 := by
    by_contra hne
    exact h7 ((mem_vars_iff_mem_support 7).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩)
  simp only [lift7to8, aeval_monomial, map_mul, rename_C, map_finsuppProd, map_pow,
    MvPolynomial.algebraMap_eq]
  rw [monomial_eq]
  congr 1
  refine Finsupp.prod_congr fun s hs ↦ ?_
  have hs7 : s ≠ 7 := fun h ↦ Finsupp.mem_support_iff.mp hs (h ▸ hm7)
  have hlt : s.val < 7 := by omega
  simp only [hlt, ↓reduceDIte, rename_X]
  have hcast : Fin.castSucc (⟨s.val, hlt⟩ : Fin 7) = s := by ext; rfl
  rw [hcast]

theorem lo7Poly_ne_zero {Q : MvPolynomial (Fin 8) K} (hQ : Q ≠ 0) (h7 : (7 : Fin 8) ∉ Q.vars) :
    lo7Poly Q ≠ 0 := fun h0 ↦ hQ (by rw [← lift7to8_lo7Poly h7, h0, map_zero])

/-- Single-cube coordinate vector `(X₀, ..., X₆, y₇)` in `RatF (Fin 7) K` where `y₇ = -B₇/A₇`. -/
def singleCubeCoord (P : MvPolynomial (Fin 8) K) : Fin 8 → RatF (Fin 7) K :=
  fun s ↦
    if h : s.val < 7 then toRat (X ⟨s.val, h⟩)
    else -toRat (lo7Poly (evalVarZero 7 P)) / toRat (lo7Poly (pderiv 7 P))

theorem singleCubeCoord_lt (P : MvPolynomial (Fin 8) K) (j : Fin 7) :
    singleCubeCoord P j.castSucc = toRat (X j) := by
  simp [singleCubeCoord, j.isLt]

theorem singleCubeCoord_seven (P : MvPolynomial (Fin 8) K) :
    singleCubeCoord P 7 = -toRat (lo7Poly (evalVarZero 7 P)) / toRat (lo7Poly (pderiv 7 P)) := by
  simp [singleCubeCoord]

private theorem aeval_upper_fin7_injective [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hreg : regPoly (evalP P) ≠ 0) (i : Fin 4) :
    Function.Injective
      (aeval (R := K) (fun j : Fin 7 ↦ cubeRestrict P ⟨4 + i.val, by omega⟩ j.castSucc)).toRingHom := by
  intro q1 q2 hq
  rw [← sub_eq_zero]
  by_contra hne
  have h0 : aeval (fun j : Fin 7 ↦ cubeRestrict P ⟨4 + i.val, by omega⟩ j.castSucc) (q1 - q2) = 0 := by
    rw [map_sub, show (aeval (fun j : Fin 7 ↦ cubeRestrict P ⟨4 + i.val, by omega⟩ j.castSucc)) q1 =
      (aeval (fun j : Fin 7 ↦ cubeRestrict P ⟨4 + i.val, by omega⟩ j.castSucc)) q2 from hq, sub_self]
  have hren : aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) (lift7to8 (q1 - q2)) = 0 := by
    have hcomp : ∀ r : MvPolynomial (Fin 7) K,
        aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) (lift7to8 r) =
        aeval (fun j : Fin 7 ↦ cubeRestrict P ⟨4 + i.val, by omega⟩ j.castSucc) r := fun r ↦ by
      induction r using MvPolynomial.induction_on with
      | C a => simp [lift7to8]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a j ih => rw [map_mul, map_mul, map_mul, ih]; simp [lift7to8]
    rw [hcomp]; exact h0
  have hren_ne : lift7to8 (q1 - q2) ≠ 0 := fun hz ↦
    hne (rename_injective Fin.castSucc (Fin.castSucc_injective 7) (hz.trans (map_zero _).symm))
  exact aeval_upper_ne_zero hirr hMA hvars hreg i hren_ne (notMem_vars_lift7to8 _) hren

/-- Injective `K`-algebra embedding `RatF (Fin 7) K →ₐ[K] RatF (Fin 11) K` corresponding to
upper cube `4 + i` (`i : Fin 4`) of the 4-cube! -/
def embedUpperCube [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hreg : regPoly (evalP P) ≠ 0) (i : Fin 4) :
    RatF (Fin 7) K →ₐ[K] RatF (Fin 11) K :=
  IsFractionRing.liftAlgHom
    (g := aeval (fun j : Fin 7 ↦ cubeRestrict P ⟨4 + i.val, by omega⟩ j.castSucc))
    (aeval_upper_fin7_injective hirr hMA hvars hreg i)

theorem embedUpperCube_toRat [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hreg : regPoly (evalP P) ≠ 0) (i : Fin 4) (q : MvPolynomial (Fin 7) K) :
    embedUpperCube hirr hMA hvars hreg i (toRat q) =
      aeval (fun j : Fin 7 ↦ cubeRestrict P ⟨4 + i.val, by omega⟩ j.castSucc) q :=
  IsFractionRing.lift_algebraMap (aeval_upper_fin7_injective hirr hMA hvars hreg i) q

theorem embedUpperCube_injective [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hreg : regPoly (evalP P) ≠ 0) (i : Fin 4) :
    Function.Injective (embedUpperCube hirr hMA hvars hreg i) :=
  (embedUpperCube hirr hMA hvars hreg i).toRingHom.injective

theorem embedUpperCube_singleCubeCoord [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (i : Fin 4) (s : Fin 8) :
    let hreg := ((genericAgree_iff (multiAffine_evalP hMA)).mp hGA).1
    embedUpperCube hirr hMA hvars hreg i (singleCubeCoord P s) =
      cubeRestrict P ⟨4 + i.val, by omega⟩ s := by
  intro hreg
  by_cases hs : s.val < 7
  · let j : Fin 7 := ⟨s.val, hs⟩
    have hse : s = j.castSucc := by ext; rfl
    rw [hse, singleCubeCoord_lt, embedUpperCube_toRat, aeval_X]
  · have hse : s = 7 := by ext; omega
    rw [hse, singleCubeCoord_seven, map_div₀, map_neg, embedUpperCube_toRat, embedUpperCube_toRat]
    have hcomp : ∀ Q : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ Q.vars →
        aeval (fun j : Fin 7 ↦ cubeRestrict P ⟨4 + i.val, by omega⟩ j.castSucc) (lo7Poly Q) =
        aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) Q := fun Q h7Q ↦ by
      have h1 : ∀ r : MvPolynomial (Fin 7) K,
          aeval (fun j : Fin 7 ↦ cubeRestrict P ⟨4 + i.val, by omega⟩ j.castSucc) r =
          aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) (lift7to8 r) := fun r ↦ by
        induction r using MvPolynomial.induction_on with
        | C a => simp [lift7to8]
        | add a b ha hb => simp [lift7to8, ha, hb]
        | mul_X a j ih => simp [lift7to8, ih]
      rw [h1, lift7to8_lo7Poly h7Q]
    have h7A : (7 : Fin 8) ∉ (pderiv 7 P).vars := notMem_vars_pderiv_of_deg_le_one (hMA 7)
    have h7B : (7 : Fin 8) ∉ (evalVarZero 7 P).vars := notMem_vars_evalVarZero 7 P
    rw [hcomp (evalVarZero 7 P) h7B, hcomp (pderiv 7 P) h7A]
    have hA_ne : pderiv 7 P ≠ 0 := by
      intro h0
      have h7mem : (7 : Fin 8) ∈ P.vars := by rw [hvars]; exact Finset.mem_univ 7
      have hsplit := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
      rw [h0, zero_mul, zero_add] at hsplit
      exact notMem_vars_evalVarZero 7 P (hsplit ▸ h7mem)
    have hA_ev : aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) (pderiv 7 P) ≠ 0 :=
      aeval_upper_ne_zero hirr hMA hvars hreg i hA_ne h7A
    have hP0 : aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) (pderiv 7 P) *
        cubeRestrict P ⟨4 + i.val, by omega⟩ 7 +
        aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) (evalVarZero 7 P) = 0 := by
      have h0 := aeval_cubeRestrict_eq_zero hMA hGA ⟨4 + i.val, by omega⟩
      have hsplit := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
      have h0' : aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) (pderiv 7 P * X 7 + evalVarZero 7 P) = 0 := by
        rw [← hsplit]; exact h0
      simpa only [map_add, map_mul, aeval_X] using h0'
    rw [div_eq_iff hA_ev]
    linear_combination -hP0

theorem embedUpperCube_aeval [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (i : Fin 4) (emb : Fin 4 → Fin 8) (q : MvPolynomial (Fin 4) K) :
    let hreg := ((genericAgree_iff (multiAffine_evalP hMA)).mp hGA).1
    embedUpperCube hirr hMA hvars hreg i (aeval (fun j ↦ singleCubeCoord P (emb j)) q) =
      aeval (fun j ↦ cubeRestrict P ⟨4 + i.val, by omega⟩ (emb j)) q := by
  intro hreg
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j ih =>
    simp only [map_mul, aeval_X, ih, embedUpperCube_singleCubeCoord hirr hMA hvars hGA i]

/-! ## §2. Single-Cube Coupled Properties & Partial Derivatives of `y₇` -/

/-- Slope ratios in `RatF (Fin 7) K` evaluated at a 4-tuple `v : Fin 4 → RatF (Fin 7) K`. -/
def slopeP7 (a b : MvPolynomial (Fin 4) K) (v : Fin 4 → RatF (Fin 7) K) : RatF (Fin 7) K :=
  aeval v (wronsk4 0 a b) / aeval v (wronsk4 3 a b)

def slopeQ7 (a b : MvPolynomial (Fin 4) K) (v : Fin 4 → RatF (Fin 7) K) : RatF (Fin 7) K :=
  aeval v (wronsk4 1 a b) / aeval v (wronsk4 3 a b)

def slopeR7 (a b : MvPolynomial (Fin 4) K) (v : Fin 4 → RatF (Fin 7) K) : RatF (Fin 7) K :=
  aeval v (wronsk4 2 a b) / aeval v (wronsk4 3 a b)

theorem embedUpperCube_slopeP7 [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (i : Fin 4) (emb : Fin 4 → Fin 8) (a b : MvPolynomial (Fin 4) K) :
    let hreg := ((genericAgree_iff (multiAffine_evalP hMA)).mp hGA).1
    embedUpperCube hirr hMA hvars hreg i (slopeP7 a b (fun j ↦ singleCubeCoord P (emb j))) =
      slopeP a b (fun j ↦ cubeRestrict P ⟨4 + i.val, by omega⟩ (emb j)) := by
  intro hreg; unfold slopeP7 slopeP
  rw [map_div₀, embedUpperCube_aeval hirr hMA hvars hGA i, embedUpperCube_aeval hirr hMA hvars hGA i]

theorem embedUpperCube_slopeQ7 [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (i : Fin 4) (emb : Fin 4 → Fin 8) (a b : MvPolynomial (Fin 4) K) :
    let hreg := ((genericAgree_iff (multiAffine_evalP hMA)).mp hGA).1
    embedUpperCube hirr hMA hvars hreg i (slopeQ7 a b (fun j ↦ singleCubeCoord P (emb j))) =
      slopeQ a b (fun j ↦ cubeRestrict P ⟨4 + i.val, by omega⟩ (emb j)) := by
  intro hreg; unfold slopeQ7 slopeQ
  rw [map_div₀, embedUpperCube_aeval hirr hMA hvars hGA i, embedUpperCube_aeval hirr hMA hvars hGA i]

theorem embedUpperCube_slopeR7 [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (i : Fin 4) (emb : Fin 4 → Fin 8) (a b : MvPolynomial (Fin 4) K) :
    let hreg := ((genericAgree_iff (multiAffine_evalP hMA)).mp hGA).1
    embedUpperCube hirr hMA hvars hreg i (slopeR7 a b (fun j ↦ singleCubeCoord P (emb j))) =
      slopeR a b (fun j ↦ cubeRestrict P ⟨4 + i.val, by omega⟩ (emb j)) := by
  intro hreg; unfold slopeR7 slopeR
  rw [map_div₀, embedUpperCube_aeval hirr hMA hvars hGA i, embedUpperCube_aeval hirr hMA hvars hGA i]

/-- Chain rule for `pderivFrac u (aeval v a / aeval v b)` in `RatF (Fin 7) K`. -/
theorem pderivFrac_aeval_div7 (u : Fin 7) (v : Fin 4 → RatF (Fin 7) K)
    (a b : MvPolynomial (Fin 4) K) :
    pderivFrac u (aeval v a / aeval v b) =
      (∑ j : Fin 4, aeval v (wronsk4 j a b) * pderivFrac u (v j)) / (aeval v b) ^ 2 := by
  rw [pderivFrac_div, pderivFrac_aeval, pderivFrac_aeval]
  congr 1
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [wronsk4, map_sub, map_mul]; ring

/-- Nonvanishing of `aeval` on any 4-tuple of distinct raw coordinates `< 7` in `RatF (Fin 7) K`. -/
theorem aeval_singleCube_lo_ne_zero {P : MvPolynomial (Fin 8) K}
    {emb : Fin 4 → Fin 8} (hinj : Function.Injective emb) (h7 : ∀ j : Fin 4, emb j ≠ 7)
    {q : MvPolynomial (Fin 4) K} (hq : q ≠ 0) :
    aeval (fun j ↦ singleCubeCoord P (emb j)) q ≠ 0 := by
  let emb7 : Fin 4 → Fin 7 := fun j ↦ ⟨(emb j).val, by have := h7 j; omega⟩
  have hemb7_inj : Function.Injective emb7 := fun j1 j2 heq ↦
    hinj (Fin.ext (show (emb j1).val = (emb j2).val from congrArg (Fin.val : Fin 7 → ℕ) heq))
  have hev : ∀ r : MvPolynomial (Fin 4) K,
      aeval (fun j ↦ singleCubeCoord P (emb j)) r = toRat (rename emb7 r) := fun r ↦ by
    induction r using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, rename_C]
      exact (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 7) K) (RatF (Fin 7) K) a).symm
    | add p q hp hq => rw [map_add, map_add, toRat_add, hp, hq]
    | mul_X p j ih =>
      have hlt : (emb j).val < 7 := by have := h7 j; omega
      rw [map_mul, map_mul, toRat_mul, ih, aeval_X, rename_X]
      congr 1; simp [singleCubeCoord, emb7, hlt]
  rw [hev q]
  exact toRat_ne_zero_iff.mpr fun h0 ↦ hq (rename_injective emb7 hemb7_inj (h0.trans (map_zero _).symm))

/-- Single-cube nonvanishing & constant-Möbius relation pulled back to `RatF (Fin 7) K`! -/
theorem singleCube_coupled_props [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {loEmb hiEmb : Fin 4 → Fin 8}
    (hlo_inj : Function.Injective loEmb) (hhi_inj : Function.Injective hiEmb)
    (hlo7 : ∀ j : Fin 4, loEmb j ≠ 7)
    (hhi3 : hiEmb 3 = 7) (hhi_lo : ∀ j : Fin 4, j ≠ 3 → hiEmb j ≠ 7)
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpd3 : pderivFrac 3 (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename loEmb a * (C p * rename hiEmb b - C r * rename hiEmb a) -
             rename loEmb b * (C s * rename hiEmb a - C q * rename hiEmb b))) :
    let vlo : Fin 4 → RatF (Fin 7) K := fun j ↦ singleCubeCoord P (loEmb j)
    let vhi : Fin 4 → RatF (Fin 7) K := fun j ↦ singleCubeCoord P (hiEmb j)
    aeval vlo b ≠ 0 ∧ aeval vhi b ≠ 0 ∧
    aeval vhi (wronsk4 3 a b) ≠ 0 ∧
    (algebraMap K (RatF (Fin 7) K) r * (aeval vlo a / aeval vlo b) + algebraMap K _ s ≠ 0) ∧
    aeval vhi a / aeval vhi b =
      (algebraMap K (RatF (Fin 7) K) p * (aeval vlo a / aeval vlo b) + algebraMap K _ q) /
      (algebraMap K (RatF (Fin 7) K) r * (aeval vlo a / aeval vlo b) + algebraMap K _ s) := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  intro vlo vhi
  obtain ⟨hlo_b, hhi_b, hhi_W3, hden_ne, hmob⟩ :=
    face_coupled_cube_props hirr hMA hvars hGA hlo_inj hhi_inj hlo7 hhi3 hhi_lo ha hb ha0 hb0
      hpd3 hdet hκ0 hP 4
  let ι := embedUpperCube hirr hMA hvars hreg 0
  have hinj : Function.Injective ι := embedUpperCube_injective hirr hMA hvars hreg 0
  have hne : ∀ x : RatF (Fin 7) K, ι x ≠ 0 → x ≠ 0 := fun x hx h0 ↦ hx (by rw [h0, map_zero])
  have hev_lo : ∀ f : MvPolynomial (Fin 4) K,
      ι (aeval vlo f) = aeval (fun j ↦ cubeRestrict P 4 (loEmb j)) f := fun f ↦
    embedUpperCube_aeval hirr hMA hvars hGA 0 loEmb f
  have hev_hi : ∀ f : MvPolynomial (Fin 4) K,
      ι (aeval vhi f) = aeval (fun j ↦ cubeRestrict P 4 (hiEmb j)) f := fun f ↦
    embedUpperCube_aeval hirr hMA hvars hGA 0 hiEmb f
  refine ⟨hne _ (by rw [hev_lo]; exact hlo_b), hne _ (by rw [hev_hi]; exact hhi_b),
    hne _ (by rw [hev_hi]; exact hhi_W3), hne _ ?_, hinj ?_⟩
  · simp only [map_add, map_mul, map_div₀, AlgHom.commutes, hev_lo]
    exact hden_ne
  · simp only [map_div₀, map_add, map_mul, AlgHom.commutes, hev_lo, hev_hi]
    exact hmob

/-- Partial derivative of `singleCubeCoord P 7` wrt any coordinate `u : Fin 7` in `hiEmb` (`hiEmb k = u.castSucc`, `k ≠ 3`):
`pderivFrac u (singleCubeCoord P 7) = -(aeval vhi (wronsk4 k a b) / aeval vhi (wronsk4 3 a b))`! -/
theorem singleCube_coupled_pderiv_hi [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {loEmb hiEmb : Fin 4 → Fin 8}
    (hlo_inj : Function.Injective loEmb) (hhi_inj : Function.Injective hiEmb)
    (hdisj : ∀ i j : Fin 4, loEmb i ≠ hiEmb j)
    (hlo7 : ∀ j : Fin 4, loEmb j ≠ 7)
    (hhi3 : hiEmb 3 = 7) (hhi_lo : ∀ j : Fin 4, j ≠ 3 → hiEmb j ≠ 7)
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpd3 : pderivFrac 3 (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename loEmb a * (C p * rename hiEmb b - C r * rename hiEmb a) -
             rename loEmb b * (C s * rename hiEmb a - C q * rename hiEmb b)))
    (k : Fin 4) (hk3 : k ≠ 3) (u : Fin 7) (hu : hiEmb k = u.castSucc) :
    let vhi : Fin 4 → RatF (Fin 7) K := fun j ↦ singleCubeCoord P (hiEmb j)
    pderivFrac u (singleCubeCoord P 7) =
      -(aeval vhi (wronsk4 k a b) / aeval vhi (wronsk4 3 a b)) := by
  intro vhi
  set vlo : Fin 4 → RatF (Fin 7) K := fun j ↦ singleCubeCoord P (loEmb j)
  obtain ⟨_, hhi_b, hhi_W3, _, hmob⟩ :=
    singleCube_coupled_props hirr hMA hvars hGA hlo_inj hhi_inj hlo7 hhi3 hhi_lo ha hb ha0 hb0
      hpd3 hdet hκ0 hP
  have hpd_lo : ∀ j : Fin 4, pderivFrac u (vlo j) = 0 := fun j ↦ by
    have hlt : (loEmb j).val < 7 := by have := hlo7 j; omega
    have hne : (⟨(loEmb j).val, hlt⟩ : Fin 7) ≠ u := fun h ↦ by
      have hv : (loEmb j).val = u.val := congrArg (Fin.val : Fin 7 → ℕ) h
      exact hdisj j k (by rw [hu]; exact Fin.ext hv)
    have hcoord : vlo j = toRat (X ⟨(loEmb j).val, hlt⟩) := by simp [vlo, singleCubeCoord, hlt]
    rw [hcoord, pderivFrac_toRat, pderiv_X, Pi.single_apply, if_neg hne, toRat_zero]
  have hpd_Φlo : pderivFrac u (aeval vlo a / aeval vlo b) = 0 := by
    rw [pderivFrac_aeval_div7, Finset.sum_eq_zero (fun j _ ↦ by rw [hpd_lo j, mul_zero]), zero_div]
  have hpd_Φhi : pderivFrac u (aeval vhi a / aeval vhi b) = 0 := by
    rw [hmob, pderivFrac_div, pderivFrac_add, pderivFrac_add, pderivFrac_mul, pderivFrac_mul,
      pderivFrac_C, pderivFrac_C, pderivFrac_C, pderivFrac_C, hpd_Φlo]
    simp
  rw [pderivFrac_aeval_div7, div_eq_zero_iff] at hpd_Φhi
  have hsum := hpd_Φhi.resolve_right (pow_ne_zero 2 hhi_b)
  have hpd_hi : ∀ j : Fin 4, j ≠ 3 → pderivFrac u (vhi j) = if j = k then 1 else 0 := fun j hj3 ↦ by
    have hlt : (hiEmb j).val < 7 := by have := hhi_lo j hj3; omega
    have hcoord : vhi j = toRat (X ⟨(hiEmb j).val, hlt⟩) := by simp [vhi, singleCubeCoord, hlt]
    rw [hcoord, pderivFrac_toRat, pderiv_X, Pi.single_apply]
    by_cases hjk : j = k
    · subst hjk
      have hv : (hiEmb j).val = u.val := congrArg (Fin.val : Fin 8 → ℕ) hu
      have heq : (⟨(hiEmb j).val, hlt⟩ : Fin 7) = u := Fin.ext hv
      simp [heq, toRat_one]
    · have hne : (⟨(hiEmb j).val, hlt⟩ : Fin 7) ≠ u := fun h ↦ by
        have hv : (hiEmb j).val = u.val := congrArg (Fin.val : Fin 7 → ℕ) h
        exact hjk (hhi_inj (by rw [hu]; exact Fin.ext hv))
      simp [hjk, hne, toRat_zero]
  have hsplit : (∑ j : Fin 4, aeval vhi (wronsk4 j a b) * pderivFrac u (vhi j)) =
      aeval vhi (wronsk4 k a b) + aeval vhi (wronsk4 3 a b) * pderivFrac u (singleCubeCoord P 7) := by
    rw [Fin.sum_univ_four, show vhi 3 = singleCubeCoord P 7 from by simp [vhi, hhi3],
      hpd_hi 0 (by decide), hpd_hi 1 (by decide), hpd_hi 2 (by decide)]
    fin_cases k
    · simp
    · simp
    · simp
    · exact absurd rfl hk3
  rw [hsplit] at hsum
  refine mul_right_cancel₀ hhi_W3 ?_
  rw [neg_mul, div_mul_cancel₀ _ hhi_W3]
  linear_combination hsum

/-- Partial derivative of `singleCubeCoord P 7` wrt any coordinate `u : Fin 7` in `loEmb` (`loEmb k = u.castSucc`):
explicit formula + nonvanishing! -/
theorem singleCube_coupled_pderiv_lo [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {loEmb hiEmb : Fin 4 → Fin 8}
    (hlo_inj : Function.Injective loEmb) (hhi_inj : Function.Injective hiEmb)
    (hdisj : ∀ i j : Fin 4, loEmb i ≠ hiEmb j)
    (hlo7 : ∀ j : Fin 4, loEmb j ≠ 7)
    (hhi3 : hiEmb 3 = 7) (hhi_lo : ∀ j : Fin 4, j ≠ 3 → hiEmb j ≠ 7)
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename loEmb a * (C p * rename hiEmb b - C r * rename hiEmb a) -
             rename loEmb b * (C s * rename hiEmb a - C q * rename hiEmb b)))
    (k : Fin 4) (u : Fin 7) (hu : loEmb k = u.castSucc) :
    let vlo : Fin 4 → RatF (Fin 7) K := fun j ↦ singleCubeCoord P (loEmb j)
    let vhi : Fin 4 → RatF (Fin 7) K := fun j ↦ singleCubeCoord P (hiEmb j)
    pderivFrac u (singleCubeCoord P 7) ≠ 0 ∧
    pderivFrac u (singleCubeCoord P 7) * (aeval vhi (wronsk4 3 a b) / (aeval vhi b) ^ 2) =
      algebraMap K (RatF (Fin 7) K) (p * s - q * r) *
        (aeval vlo (wronsk4 k a b) / (aeval vlo b) ^ 2) /
        (algebraMap K (RatF (Fin 7) K) r * (aeval vlo a / aeval vlo b) + algebraMap K _ s) ^ 2 := by
  intro vlo vhi
  obtain ⟨hlo_b, hhi_b, hhi_W3, hden_ne, hmob⟩ :=
    singleCube_coupled_props hirr hMA hvars hGA hlo_inj hhi_inj hlo7 hhi3 hhi_lo ha hb ha0 hb0
      (hpd_all 3) hdet hκ0 hP
  have hpd_hi_raw : ∀ j : Fin 4, j ≠ 3 → pderivFrac u (vhi j) = 0 := fun j hj3 ↦ by
    have hlt : (hiEmb j).val < 7 := by have := hhi_lo j hj3; omega
    have hne : (⟨(hiEmb j).val, hlt⟩ : Fin 7) ≠ u := fun h ↦ by
      have hv : (hiEmb j).val = u.val := congrArg (Fin.val : Fin 7 → ℕ) h
      exact hdisj k j (by rw [hu]; exact (Fin.ext hv).symm)
    have hcoord : vhi j = toRat (X ⟨(hiEmb j).val, hlt⟩) := by simp [vhi, singleCubeCoord, hlt]
    rw [hcoord, pderivFrac_toRat, pderiv_X, Pi.single_apply, if_neg hne, toRat_zero]
  have hpd_lo_raw : ∀ j : Fin 4, pderivFrac u (vlo j) = if j = k then 1 else 0 := fun j ↦ by
    have hlt : (loEmb j).val < 7 := by have := hlo7 j; omega
    have hcoord : vlo j = toRat (X ⟨(loEmb j).val, hlt⟩) := by simp [vlo, singleCubeCoord, hlt]
    rw [hcoord, pderivFrac_toRat, pderiv_X, Pi.single_apply]
    by_cases hjk : j = k
    · subst hjk
      have hv : (loEmb j).val = u.val := congrArg (Fin.val : Fin 8 → ℕ) hu
      have heq : (⟨(loEmb j).val, hlt⟩ : Fin 7) = u := Fin.ext hv
      simp [heq, toRat_one]
    · have hne : (⟨(loEmb j).val, hlt⟩ : Fin 7) ≠ u := fun h ↦ by
        have hv : (loEmb j).val = u.val := congrArg (Fin.val : Fin 7 → ℕ) h
        exact hjk (hlo_inj (by rw [hu]; exact Fin.ext hv))
      simp [hjk, hne, toRat_zero]
  have hΦhi : pderivFrac u (aeval vhi a / aeval vhi b) =
      pderivFrac u (singleCubeCoord P 7) * (aeval vhi (wronsk4 3 a b) / (aeval vhi b) ^ 2) := by
    rw [pderivFrac_aeval_div7, Fin.sum_univ_four,
      show vhi 3 = singleCubeCoord P 7 from by simp [vhi, hhi3],
      hpd_hi_raw 0 (by decide), hpd_hi_raw 1 (by decide), hpd_hi_raw 2 (by decide)]
    ring
  have hΦlo : pderivFrac u (aeval vlo a / aeval vlo b) =
      aeval vlo (wronsk4 k a b) / (aeval vlo b) ^ 2 := by
    rw [pderivFrac_aeval_div7, Fin.sum_univ_four,
      hpd_lo_raw 0, hpd_lo_raw 1, hpd_lo_raw 2, hpd_lo_raw 3]
    fin_cases k <;> simp
  have hmob_pd : pderivFrac u (aeval vhi a / aeval vhi b) =
      algebraMap K (RatF (Fin 7) K) (p * s - q * r) *
        pderivFrac u (aeval vlo a / aeval vlo b) /
        (algebraMap K (RatF (Fin 7) K) r * (aeval vlo a / aeval vlo b) + algebraMap K _ s) ^ 2 := by
    rw [hmob, pderivFrac_div, pderivFrac_add, pderivFrac_add, pderivFrac_mul, pderivFrac_mul,
      pderivFrac_C, pderivFrac_C, pderivFrac_C, pderivFrac_C]
    simp only [map_sub, map_mul]
    congr 1; ring
  have heq : pderivFrac u (singleCubeCoord P 7) * (aeval vhi (wronsk4 3 a b) / (aeval vhi b) ^ 2) =
      algebraMap K (RatF (Fin 7) K) (p * s - q * r) *
        (aeval vlo (wronsk4 k a b) / (aeval vlo b) ^ 2) /
        (algebraMap K (RatF (Fin 7) K) r * (aeval vlo a / aeval vlo b) + algebraMap K _ s) ^ 2 := by
    rw [← hΦhi, ← hΦlo]; exact hmob_pd
  refine ⟨?_, heq⟩
  intro hz
  rw [hz, zero_mul] at heq
  have hWk_ne : aeval vlo (wronsk4 k a b) ≠ 0 :=
    aeval_singleCube_lo_ne_zero hlo_inj hlo7 (wronsk4_ne_zero_of_pderivFrac hb0 (hpd_all k))
  have hdet' : algebraMap K (RatF (Fin 7) K) (p * s - q * r) ≠ 0 := fun h0 ↦
    hdet ((algebraMap K (RatF (Fin 7) K)).injective (h0.trans (map_zero _).symm))
  have hrhs_ne : algebraMap K (RatF (Fin 7) K) (p * s - q * r) *
      (aeval vlo (wronsk4 k a b) / (aeval vlo b) ^ 2) /
      (algebraMap K (RatF (Fin 7) K) r * (aeval vlo a / aeval vlo b) + algebraMap K _ s) ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hdet' (div_ne_zero hWk_ne (pow_ne_zero 2 hlo_b))) (pow_ne_zero 2 hden_ne)
  exact hrhs_ne heq.symm

/-- Ratio of two `loEmb`-derivatives of `singleCubeCoord P 7`:
`pderivFrac u1 y7 * W_{k2}(lo) = pderivFrac u2 y7 * W_{k1}(lo)`! -/
theorem singleCube_coupled_pderiv_lo_ratio [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {loEmb hiEmb : Fin 4 → Fin 8}
    (hlo_inj : Function.Injective loEmb) (hhi_inj : Function.Injective hiEmb)
    (hdisj : ∀ i j : Fin 4, loEmb i ≠ hiEmb j)
    (hlo7 : ∀ j : Fin 4, loEmb j ≠ 7)
    (hhi3 : hiEmb 3 = 7) (hhi_lo : ∀ j : Fin 4, j ≠ 3 → hiEmb j ≠ 7)
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename loEmb a * (C p * rename hiEmb b - C r * rename hiEmb a) -
             rename loEmb b * (C s * rename hiEmb a - C q * rename hiEmb b)))
    (k1 k2 : Fin 4) (u1 u2 : Fin 7) (hu1 : loEmb k1 = u1.castSucc) (hu2 : loEmb k2 = u2.castSucc) :
    let vlo : Fin 4 → RatF (Fin 7) K := fun j ↦ singleCubeCoord P (loEmb j)
    pderivFrac u1 (singleCubeCoord P 7) * aeval vlo (wronsk4 k2 a b) =
      pderivFrac u2 (singleCubeCoord P 7) * aeval vlo (wronsk4 k1 a b) := by
  intro vlo
  set vhi : Fin 4 → RatF (Fin 7) K := fun j ↦ singleCubeCoord P (hiEmb j)
  obtain ⟨_, hhi_b, hhi_W3, _, _⟩ :=
    singleCube_coupled_props hirr hMA hvars hGA hlo_inj hhi_inj hlo7 hhi3 hhi_lo ha hb ha0 hb0
      (hpd_all 3) hdet hκ0 hP
  have h1 := (singleCube_coupled_pderiv_lo hirr hMA hvars hGA hlo_inj hhi_inj hdisj hlo7 hhi3 hhi_lo
    ha hb ha0 hb0 hpd_all hdet hκ0 hP k1 u1 hu1).2
  have h2 := (singleCube_coupled_pderiv_lo hirr hMA hvars hGA hlo_inj hhi_inj hdisj hlo7 hhi3 hhi_lo
    ha hb ha0 hb0 hpd_all hdet hκ0 hP k2 u2 hu2).2
  have hfac : aeval vhi (wronsk4 3 a b) / (aeval vhi b) ^ 2 ≠ 0 :=
    div_ne_zero hhi_W3 (pow_ne_zero 2 hhi_b)
  refine mul_right_cancel₀ hfac ?_
  calc pderivFrac u1 (singleCubeCoord P 7) * aeval vlo (wronsk4 k2 a b) *
        (aeval vhi (wronsk4 3 a b) / (aeval vhi b) ^ 2)
      = (pderivFrac u1 (singleCubeCoord P 7) * (aeval vhi (wronsk4 3 a b) / (aeval vhi b) ^ 2)) *
        aeval vlo (wronsk4 k2 a b) := by ring
    _ = (algebraMap K (RatF (Fin 7) K) (p * s - q * r) * (aeval vlo (wronsk4 k1 a b) / (aeval vlo b) ^ 2) /
          (algebraMap K (RatF (Fin 7) K) r * (aeval vlo a / aeval vlo b) + algebraMap K _ s) ^ 2) *
        aeval vlo (wronsk4 k2 a b) := by rw [h1]
    _ = (algebraMap K (RatF (Fin 7) K) (p * s - q * r) * (aeval vlo (wronsk4 k2 a b) / (aeval vlo b) ^ 2) /
          (algebraMap K (RatF (Fin 7) K) r * (aeval vlo a / aeval vlo b) + algebraMap K _ s) ^ 2) *
        aeval vlo (wronsk4 k1 a b) := by ring
    _ = (pderivFrac u2 (singleCubeCoord P 7) * (aeval vhi (wronsk4 3 a b) / (aeval vhi b) ^ 2)) *
        aeval vlo (wronsk4 k1 a b) := by rw [← h2]
    _ = pderivFrac u2 (singleCubeCoord P 7) * aeval vlo (wronsk4 k1 a b) *
        (aeval vhi (wronsk4 3 a b) / (aeval vhi b) ^ 2) := by ring

/-! ## §3. 4-Variable Slope Frobenius Identity -/

/-- Slope ratio `w j = W_j(a, b) / W_3(a, b)` in `RatF (Fin 4) K`. -/
def slope4 (j : Fin 4) (a b : MvPolynomial (Fin 4) K) : RatF (Fin 4) K :=
  toRat (wronsk4 j a b) / toRat (wronsk4 3 a b)

theorem slope4_eq_pderivFrac_div {a b : MvPolynomial (Fin 4) K} (hb0 : b ≠ 0) (j : Fin 4) :
    slope4 j a b = pderivFrac j (toRat a / toRat b) / pderivFrac 3 (toRat a / toRat b) := by
  have hb2 : toRat b ^ 2 ≠ 0 := pow_ne_zero 2 (toRat_ne_zero_iff.mpr hb0)
  rw [pderivFrac_div_toRat j a b hb0, pderivFrac_div_toRat 3 a b hb0,
    ← toRat_mul, ← toRat_mul, ← toRat_sub, ← toRat_mul, ← toRat_mul, ← toRat_sub]
  change toRat (wronsk4 j a b) / toRat (wronsk4 3 a b) =
    (toRat (wronsk4 j a b) / toRat b ^ 2) / (toRat (wronsk4 3 a b) / toRat b ^ 2)
  rw [div_div_div_cancel_right₀ hb2]

/-- **4-Variable Frobenius Identity**: for any `a, b ∈ K[u₀..u₃]` with `b ≠ 0` and
`pderivFrac 3 (a/b) ≠ 0`, and any `j, k : Fin 4`:
`∂_k (w_j) - ∂_j (w_k) + w_j * ∂_3 (w_k) - w_k * ∂_3 (w_j) = 0`! -/
theorem frobenius_4var {a b : MvPolynomial (Fin 4) K} (hb0 : b ≠ 0)
    (hpd3 : pderivFrac 3 (toRat a / toRat b) ≠ 0) (j k : Fin 4) :
    pderivFrac k (slope4 j a b) - pderivFrac j (slope4 k a b) +
      slope4 j a b * pderivFrac 3 (slope4 k a b) -
      slope4 k a b * pderivFrac 3 (slope4 j a b) = 0 := by
  set Φ := toRat a / toRat b
  set Φ3 := pderivFrac 3 Φ
  have hwj : pderivFrac j Φ = slope4 j a b * Φ3 := by
    rw [slope4_eq_pderivFrac_div hb0 j, div_mul_cancel₀ _ hpd3]
  have hwk : pderivFrac k Φ = slope4 k a b * Φ3 := by
    rw [slope4_eq_pderivFrac_div hb0 k, div_mul_cancel₀ _ hpd3]
  have hcomm_jk : pderivFrac k (pderivFrac j Φ) = pderivFrac j (pderivFrac k Φ) :=
    pderivFrac_comm k j Φ
  have hcomm_k3 : pderivFrac k Φ3 = pderivFrac 3 (slope4 k a b * Φ3) := by
    rw [← hwk]; exact pderivFrac_comm k 3 Φ
  have hcomm_j3 : pderivFrac j Φ3 = pderivFrac 3 (slope4 j a b * Φ3) := by
    rw [← hwj]; exact pderivFrac_comm j 3 Φ
  rw [hwj, hwk, pderivFrac_mul, pderivFrac_mul, hcomm_k3, hcomm_j3,
    pderivFrac_mul, pderivFrac_mul] at hcomm_jk
  refine mul_right_cancel₀ hpd3 ?_
  rw [zero_mul]
  linear_combination hcomm_jk

/-! ## §4. Pure-Algebra Multiplicative Separation in `RatF (Fin 4) K` -/

/-- Specialize a 4-variable polynomial at `u_j0 = c0, u_j1 = c1` (keeping the remaining variables). -/
def specTwo (j0 j1 : Fin 4) (c0 c1 : K) : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
  MvPolynomial.aeval (fun i : Fin 4 ↦ if i = j0 then C c0 else if i = j1 then C c1 else X i)

theorem notMem_vars_specTwo (j0 j1 : Fin 4) (c0 c1 : K) (q : MvPolynomial (Fin 4) K) :
    j0 ∉ (specTwo j0 j1 c0 c1 q).vars ∧ j1 ∉ (specTwo j0 j1 c0 c1 q).vars := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [specTwo, vars_C]
  | add p q hp hq =>
    rw [map_add]
    exact ⟨fun h ↦ (Finset.mem_union.mp (vars_add_subset _ _ h)).elim hp.1 hq.1,
           fun h ↦ (Finset.mem_union.mp (vars_add_subset _ _ h)).elim hp.2 hq.2⟩
  | mul_X p i ih =>
    rw [map_mul]
    have hXi : j0 ∉ (specTwo j0 j1 c0 c1 (X i)).vars ∧ j1 ∉ (specTwo j0 j1 c0 c1 (X i)).vars := by
      simp only [specTwo, aeval_X]
      by_cases hi0 : i = j0
      · subst hi0; simp [vars_C]
      · by_cases hi1 : i = j1
        · subst hi1; simp [hi0, vars_C]
        · simp only [hi0, hi1, ↓reduceIte, vars_X]
          exact ⟨fun h ↦ hi0 (Finset.mem_singleton.mp h).symm,
                 fun h ↦ hi1 (Finset.mem_singleton.mp h).symm⟩
    exact ⟨fun h ↦ (Finset.mem_union.mp (vars_mul _ _ h)).elim ih.1 hXi.1,
           fun h ↦ (Finset.mem_union.mp (vars_mul _ _ h)).elim ih.2 hXi.2⟩

theorem specTwo_id_of_notMem {j0 j1 : Fin 4} {c0 c1 : K} {q : MvPolynomial (Fin 4) K}
    (h0 : j0 ∉ q.vars) (h1 : j1 ∉ q.vars) : specTwo j0 j1 c0 c1 q = q := by
  conv_lhs => rw [as_sum q, map_sum]
  conv_rhs => rw [as_sum q]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [specTwo, aeval_monomial, MvPolynomial.algebraMap_eq]
  rw [monomial_eq]
  congr 1
  refine Finsupp.prod_congr fun i hi ↦ ?_
  have hi_v : i ∈ q.vars := (mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩
  have hne0 : i ≠ j0 := fun h ↦ h0 (h ▸ hi_v)
  have hne1 : i ≠ j1 := fun h ↦ h1 (h ▸ hi_v)
  simp [hne0, hne1]

theorem pderiv_specTwo {j0 j1 i : Fin 4} (hi0 : i ≠ j0) (hi1 : i ≠ j1) (c0 c1 : K)
    (q : MvPolynomial (Fin 4) K) :
    pderiv i (specTwo j0 j1 c0 c1 q) = specTwo j0 j1 c0 c1 (pderiv i q) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [specTwo]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k ih =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, ih, map_add]
    have hX : pderiv i (specTwo j0 j1 c0 c1 (X k)) = specTwo j0 j1 c0 c1 (pderiv i (X k)) := by
      simp only [specTwo, aeval_X, pderiv_X, Pi.single_apply]
      by_cases hk0 : k = j0
      · subst hk0; simp [hi0.symm]
      · by_cases hk1 : k = j1
        · subst hk1; simp [hk0, hi1.symm]
        · by_cases hki : k = i
          · subst hki; simp [hk0, hk1]
          · simp [hk0, hk1, hki]
    rw [hX]

theorem exists_specTwo_ne_zero [Infinite K] (j0 j1 : Fin 4) (h01 : j0 ≠ j1)
    {q : MvPolynomial (Fin 4) K} (hq : q ≠ 0) :
    ∃ c0 c1 : K, specTwo j0 j1 c0 c1 q ≠ 0 := by
  classical
  -- Specialize `j0` first using a univariate polynomial in `X j0`, then `j1`!
  have hspec1 : ∀ (k : Fin 4) (r : MvPolynomial (Fin 4) K), r ≠ 0 →
      ∃ c : K, aeval (Function.update (X : Fin 4 → MvPolynomial (Fin 4) K) k (C c)) r ≠ 0 := by
    intro k r hr
    by_contra hall; push Not at hall
    have hm : ∃ m ∈ r.support, True := by
      obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_nonempty.mpr hr).ne_empty
      exact ⟨m, hm, trivial⟩
    -- Extract univariate polynomial coefficient at an exponent `m'` agreeing with `m` off `k`:
    obtain ⟨m, hm, _⟩ := hm
    let m' : Fin 4 →₀ ℕ := m.erase k
    let poly : Polynomial K :=
      ∑ d ∈ Finset.range (r.degreeOf k + 1), Polynomial.monomial d (r.coeff (m' + Finsupp.single k d))
    have hpoly_ne : poly ≠ 0 := by
      intro h0
      have hmk_le : m k ≤ r.degreeOf k := degreeOf_eq_sup k r ▸ Finset.le_sup (f := fun n : Fin 4 →₀ ℕ ↦ n k) hm
      have hc := congrArg (fun p : Polynomial K ↦ p.coeff (m k)) h0
      simp only [poly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single (m k) (fun d _ hd ↦ by simp [hd]) (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)] at hc
      rw [Finsupp.single_eq_same] at hc
      have hmeq : m' + Finsupp.single k (m k) = m := by
        ext t; by_cases ht : t = k
        · subst ht; simp [m']
        · simp [m', Finsupp.erase_ne ht, Finsupp.single_eq_of_ne ht]
      rw [hmeq] at hc
      exact (mem_support_iff.mp hm) hc
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset poly.roots.toFinset
    have hev_ne : Polynomial.eval c poly ≠ 0 := fun h0 ↦
      hc (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpoly_ne).mpr h0))
    apply hev_ne
    have hcoeff0 : (aeval (Function.update (X : Fin 4 → MvPolynomial (Fin 4) K) k (C c)) r).coeff m' = 0 := by
      rw [hall c]; simp
    have hcoeff_eq : (aeval (Function.update (X : Fin 4 → MvPolynomial (Fin 4) K) k (C c)) r).coeff m' =
        Polynomial.eval c poly := by
      conv_lhs => rw [as_sum r, map_sum, MvPolynomial.coeff_sum]
      simp only [poly, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
      have hterm : ∀ n ∈ r.support,
          (aeval (Function.update (X : Fin 4 → MvPolynomial (Fin 4) K) k (C c)) (monomial n (r.coeff n))).coeff m' =
          if n.erase k = m' then r.coeff n * c ^ n k else 0 := fun n _ ↦ by
        rw [aeval_monomial, MvPolynomial.algebraMap_eq]
        have hprod : (n.prod fun t e ↦ Function.update (X : Fin 4 → MvPolynomial (Fin 4) K) k (C c) t ^ e) =
            C (c ^ n k) * monomial (n.erase k) 1 := by
          rw [monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod]
          have hsupp : n.support = (if n k = 0 then (n.erase k).support else insert k (n.erase k).support) := by
            ext t; by_cases ht : t = k
            · subst ht; by_cases hnk : n t = 0 <;> simp [hnk, Finsupp.mem_support_iff]
            · by_cases hnk : n k = 0 <;> simp [hnk, ht, Finsupp.mem_support_iff]
          by_cases hnk : n k = 0
          · rw [hnk, pow_zero, map_one, one_mul, hsupp, if_pos hnk]
            refine Finset.prod_congr rfl fun t ht ↦ ?_
            have htk : t ≠ k := fun h ↦ by simp [h] at ht
            simp [Function.update_of_ne htk, Finsupp.erase_ne htk]
          · rw [hsupp, if_neg hnk, Finset.prod_insert (by simp)]
            simp only [Function.update_self, ← map_pow]
            congr 1
            refine Finset.prod_congr rfl fun t ht ↦ ?_
            have htk : t ≠ k := fun h ↦ by simp [h] at ht
            simp [Function.update_of_ne htk, Finsupp.erase_ne htk]
        rw [hprod, ← mul_assoc, ← C_mul, C_mul_monomial, mul_one, coeff_monomial]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      let g : ℕ → (Fin 4 →₀ ℕ) := fun d ↦ m' + Finsupp.single k d
      have hg_inj : Function.Injective g := fun d1 d2 h ↦ by
        have hk := congrArg (fun f : Fin 4 →₀ ℕ ↦ f k) h
        simpa [g, m'] using hk
      have hsub : r.support.filter (fun n ↦ n.erase k = m') ⊆ (Finset.range (r.degreeOf k + 1)).image g := by
        intro n hn
        obtain ⟨hns, hne⟩ := Finset.mem_filter.mp hn
        have hle : n k ≤ r.degreeOf k := degreeOf_eq_sup k r ▸ Finset.le_sup (f := fun u : Fin 4 →₀ ℕ ↦ u k) hns
        refine Finset.mem_image.mpr ⟨n k, Finset.mem_range.mpr (by omega), ?_⟩
        ext t; by_cases ht : t = k
        · subst ht; simp [g, m']
        · simp only [g, Finsupp.add_apply, Finsupp.single_eq_of_ne ht, add_zero, ← hne, Finsupp.erase_ne ht]
      rw [Finset.sum_subset hsub (fun n hn hnot ↦ by
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hn
        have hns : g d ∉ r.support := fun hmem ↦ hnot (Finset.mem_filter.mpr ⟨hmem, by
          ext t; by_cases ht : t = k <;> simp [g, m', ht, Finsupp.erase_ne]⟩)
        rw [MvPolynomial.notMem_support_iff.mp hns, zero_mul])]
      rw [Finset.sum_image (fun d1 _ d2 _ h ↦ hg_inj h)]
      refine Finset.sum_congr rfl fun d _ ↦ by simp [g, m']
    rw [← hcoeff_eq]; exact hcoeff0
  obtain ⟨c0, hc0⟩ := hspec1 j0 q hq
  obtain ⟨c1, hc1⟩ := hspec1 j1 _ hc0
  refine ⟨c0, c1, ?_⟩
  have hcomp : ∀ r : MvPolynomial (Fin 4) K, specTwo j0 j1 c0 c1 r =
      aeval (Function.update (X : Fin 4 → MvPolynomial (Fin 4) K) j1 (C c1))
        (aeval (Function.update (X : Fin 4 → MvPolynomial (Fin 4) K) j0 (C c0)) r) := fun r ↦ by
    induction r using MvPolynomial.induction_on with
    | C a => simp [specTwo]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i ih =>
      rw [map_mul, map_mul, map_mul, ih]
      congr 1
      simp only [specTwo, aeval_X]
      by_cases hi0 : i = j0
      · subst hi0; simp
      · by_cases hi1 : i = j1
        · subst hi1; simp [hi0]
        · simp [hi0, hi1]
  rw [hcomp q]; exact hc1

/-- **Pure-Algebra Multiplicative Separation (`{i0, i1} | {j0, j1}`)**:
if `f : RatF (Fin 4) K` (`f ≠ 0`) has `pderivFrac j0 (pderivFrac i0 f / f) = 0`,
`pderivFrac j1 (pderivFrac i0 f / f) = 0`, `pderivFrac j0 (pderivFrac i1 f / f) = 0`,
`pderivFrac j1 (pderivFrac i1 f / f) = 0`, then `f = F * G` with `F` free of `(j0, j1)` and
`G` free of `(i0, i1)`! -/
theorem sep_mul_of_log_deriv_free [CharZero K]
    (i0 i1 j0 j1 : Fin 4) (hj01 : j0 ≠ j1) (hi0j0 : i0 ≠ j0) (hi0j1 : i0 ≠ j1)
    (hi1j0 : i1 ≠ j0) (hi1j1 : i1 ≠ j1)
    {f : RatF (Fin 4) K} (hf0 : f ≠ 0)
    (h00 : pderivFrac j0 (pderivFrac i0 f / f) = 0)
    (h01 : pderivFrac j1 (pderivFrac i0 f / f) = 0)
    (h10 : pderivFrac j0 (pderivFrac i1 f / f) = 0)
    (h11 : pderivFrac j1 (pderivFrac i1 f / f) = 0) :
    ∃ F G : RatF (Fin 4) K,
      F ≠ 0 ∧ G ≠ 0 ∧
      pderivFrac j0 F = 0 ∧ pderivFrac j1 F = 0 ∧
      pderivFrac i0 G = 0 ∧ pderivFrac i1 G = 0 ∧
      f = F * G := by
  obtain ⟨num, den, hden0, hfeq⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 4) K) f
  have hden_ne : den ≠ 0 := nonZeroDivisors.ne_zero hden0
  have hnum0 : num ≠ 0 := fun h0 ↦ hf0 (by rw [← hfeq, h0, map_zero, zero_div])
  -- Represent `pderivFrac i0 f / f` and `pderivFrac i1 f / f` as ratios of polynomials free of `j0, j1`!
  have hfree_log : ∀ (i : Fin 4), i ≠ j0 → i ≠ j1 →
      pderivFrac j0 (pderivFrac i f / f) = 0 → pderivFrac j1 (pderivFrac i f / f) = 0 →
      ∃ P Q : MvPolynomial (Fin 4) K, Q ≠ 0 ∧ j0 ∉ P.vars ∧ j1 ∉ P.vars ∧
        j0 ∉ Q.vars ∧ j1 ∉ Q.vars ∧
        (pderiv i num * den - num * pderiv i den) * Q = (num * den) * P := by
    intro i _ _ hlj0 hlj1
    obtain ⟨P, Q, hQ0, _, hPv, hQv, hPQ⟩ :=
      exists_vars_subset_of_pderivFrac_eq_zero (S := ({j0, j1} : Finset (Fin 4))ᶜ)
        (f := pderivFrac i f / f) (fun v hv ↦ by
          by_cases hv0 : v = j0
          · subst hv0; exact hlj0
          · have hv1 : v = j1 := by simpa [hv0] using hv
            subst hv1; exact hlj1)
    have hP0 : j0 ∉ P.vars := fun h ↦ by have := hPv h; simp at this
    have hP1 : j1 ∉ P.vars := fun h ↦ by have := hPv h; simp at this
    have hQ0' : j0 ∉ Q.vars := fun h ↦ by have := hQv h; simp at this
    have hQ1' : j1 ∉ Q.vars := fun h ↦ by have := hQv h; simp at this
    refine ⟨P, Q, hQ0, hP0, hP1, hQ0', hQ1', ?_⟩
    have hlog_eq : pderivFrac i f / f =
        toRat (pderiv i num * den - num * pderiv i den) / toRat (num * den) := by
      rw [← hfeq, show algebraMap (MvPolynomial (Fin 4) K) (RatF (Fin 4) K) num = toRat num from rfl,
        show algebraMap (MvPolynomial (Fin 4) K) (RatF (Fin 4) K) den = toRat den from rfl,
        pderivFrac_div_toRat i num den hden_ne]
      have hnum' : toRat num ≠ 0 := toRat_ne_zero_iff.mpr hnum0
      have hden' : toRat den ≠ 0 := toRat_ne_zero_iff.mpr hden_ne
      rw [toRat_sub, toRat_mul, toRat_mul, toRat_mul]
      field_simp
    rw [hlog_eq] at hPQ
    have hnd_ne : toRat (num * den) ≠ 0 := toRat_ne_zero_iff.mpr (mul_ne_zero hnum0 hden_ne)
    have hQ_ne : toRat Q ≠ 0 := toRat_ne_zero_iff.mpr hQ0
    rw [div_eq_div_iff hnd_ne hQ_ne, mul_comm (toRat P), ← toRat_mul, ← toRat_mul] at hPQ
    exact toRat_injective hPQ
  obtain ⟨P0, Q0, hQ0, hP0_0, hP0_1, hQ0_0, hQ0_1, hrel0⟩ := hfree_log i0 hi0j0 hi0j1 h00 h01
  obtain ⟨P1, Q1, hQ1, hP1_0, hP1_1, hQ1_0, hQ1_1, hrel1⟩ := hfree_log i1 hi1j0 hi1j1 h10 h11
  -- Pick `(c0, c1) : K × K` where `specTwo j0 j1 c0 c1 (num * den) ≠ 0`!
  obtain ⟨c0, c1, hc⟩ := exists_specTwo_ne_zero j0 j1 hj01 (mul_ne_zero hnum0 hden_ne)
  rw [map_mul] at hc
  have hnum_c : specTwo j0 j1 c0 c1 num ≠ 0 := left_ne_zero_of_mul hc
  have hden_c : specTwo j0 j1 c0 c1 den ≠ 0 := right_ne_zero_of_mul hc
  let F : RatF (Fin 4) K := toRat (specTwo j0 j1 c0 c1 num) / toRat (specTwo j0 j1 c0 c1 den)
  have hF0 : F ≠ 0 := div_ne_zero (toRat_ne_zero_iff.mpr hnum_c) (toRat_ne_zero_iff.mpr hden_c)
  let G : RatF (Fin 4) K := f / F
  have hG0 : G ≠ 0 := div_ne_zero hf0 hF0
  have hFj : ∀ j ∈ ({j0, j1} : Finset (Fin 4)), pderivFrac j F = 0 := by
    intro j hj
    dsimp only [F]
    rw [pderivFrac_div_toRat j _ _ hden_c]
    have hjn : j ∉ (specTwo j0 j1 c0 c1 num).vars := by
      rcases Finset.mem_insert.mp hj with hjj0 | hj'
      · rw [hjj0]; exact (notMem_vars_specTwo j0 j1 c0 c1 num).1
      · rw [Finset.mem_singleton.mp hj']; exact (notMem_vars_specTwo j0 j1 c0 c1 num).2
    have hjd : j ∉ (specTwo j0 j1 c0 c1 den).vars := by
      rcases Finset.mem_insert.mp hj with hjj0 | hj'
      · rw [hjj0]; exact (notMem_vars_specTwo j0 j1 c0 c1 den).1
      · rw [Finset.mem_singleton.mp hj']; exact (notMem_vars_specTwo j0 j1 c0 c1 den).2
    rw [pderiv_eq_zero_of_notMem_vars hjn, pderiv_eq_zero_of_notMem_vars hjd]
    simp [toRat_zero]
  have hGi : ∀ (i : Fin 4) (Pi Qi : MvPolynomial (Fin 4) K), i ≠ j0 → i ≠ j1 →
      Qi ≠ 0 → j0 ∉ Pi.vars → j1 ∉ Pi.vars → j0 ∉ Qi.vars → j1 ∉ Qi.vars →
      (pderiv i num * den - num * pderiv i den) * Qi = (num * den) * Pi →
      pderivFrac i G = 0 := by
    intro i Pi Qi hij0 hij1 hQi hPi0 hPi1 hQi0 hQi1 hreli
    have hsp := congrArg (specTwo j0 j1 c0 c1) hreli
    simp only [map_mul, map_sub, specTwo_id_of_notMem hPi0 hPi1, specTwo_id_of_notMem hQi0 hQi1,
      ← pderiv_specTwo hij0 hij1 c0 c1] at hsp
    have hlog_f : pderivFrac i f / f = toRat Pi / toRat Qi := by
      rw [← hfeq, show algebraMap (MvPolynomial (Fin 4) K) (RatF (Fin 4) K) num = toRat num from rfl,
        show algebraMap (MvPolynomial (Fin 4) K) (RatF (Fin 4) K) den = toRat den from rfl,
        pderivFrac_div_toRat i num den hden_ne]
      have hnum' : toRat num ≠ 0 := toRat_ne_zero_iff.mpr hnum0
      have hden' : toRat den ≠ 0 := toRat_ne_zero_iff.mpr hden_ne
      have hQi' : toRat Qi ≠ 0 := toRat_ne_zero_iff.mpr hQi
      have hrat := congrArg toRat hreli
      simp only [toRat_mul, toRat_sub] at hrat
      field_simp
      linear_combination hrat
    have hlog_F : pderivFrac i F / F = toRat Pi / toRat Qi := by
      dsimp only [F]
      rw [pderivFrac_div_toRat i _ _ hden_c]
      have hnc' : toRat (specTwo j0 j1 c0 c1 num) ≠ 0 := toRat_ne_zero_iff.mpr hnum_c
      have hdc' : toRat (specTwo j0 j1 c0 c1 den) ≠ 0 := toRat_ne_zero_iff.mpr hden_c
      have hQi' : toRat Qi ≠ 0 := toRat_ne_zero_iff.mpr hQi
      have hrat := congrArg toRat hsp
      simp only [toRat_mul, toRat_sub] at hrat
      field_simp
      linear_combination hrat
    have hcross : pderivFrac i f * F - f * pderivFrac i F = 0 := by
      have hEq : pderivFrac i f / f = pderivFrac i F / F := hlog_f.trans hlog_F.symm
      rw [div_eq_div_iff hf0 hF0] at hEq
      linear_combination hEq
    dsimp only [G]
    rw [pderivFrac_div, hcross, zero_div]
  exact ⟨F, G, hF0, hG0, hFj j0 (by simp), hFj j1 (by simp),
    hGi i0 P0 Q0 hi0j0 hi0j1 hQ0 hP0_0 hP0_1 hQ0_0 hQ0_1 hrel0,
    hGi i1 P1 Q1 hi1j0 hi1j1 hQ1 hP1_0 hP1_1 hQ1_0 hQ1_1 hrel1,
    (mul_div_cancel₀ f hF0).symm⟩

/-- **2-Variable Multiplicative Separation**:
if `f : RatF (Fin 4) K` (`f ≠ 0`) is free of `(i0, i1)` and has `pderivFrac j0 (pderivFrac j1 f / f) = 0`,
then `f = g * h` where `g` depends only on `j0` and `h` depends only on `j1`! -/
theorem sep_mul_2var_of_log_deriv_free [CharZero K]
    (i0 i1 j0 j1 : Fin 4) (hi0i1 : i0 ≠ i1) (hi0j0 : i0 ≠ j0) (hi0j1 : i0 ≠ j1)
    (hi1j0 : i1 ≠ j0) (hi1j1 : i1 ≠ j1) (hj0j1 : j0 ≠ j1)
    {f : RatF (Fin 4) K} (hf0 : f ≠ 0)
    (hi0 : pderivFrac i0 f = 0) (hi1 : pderivFrac i1 f = 0)
    (hlog : pderivFrac j0 (pderivFrac j1 f / f) = 0) :
    ∃ g h : RatF (Fin 4) K,
      g ≠ 0 ∧ h ≠ 0 ∧
      (∀ t : Fin 4, t ≠ j0 → pderivFrac t g = 0) ∧
      (∀ t : Fin 4, t ≠ j1 → pderivFrac t h = 0) ∧
      f = g * h := by
  have hlog_i1 : pderivFrac i1 (pderivFrac j1 f / f) = 0 := by
    rw [pderivFrac_div, pderivFrac_comm i1 j1 f, hi1, pderivFrac_zero, zero_mul, mul_zero, sub_self, zero_div]
  obtain ⟨h, g, hh0, hg0, hhi1, hhj0, hgi0, hgj1, hfg⟩ :=
    sep_mul_of_log_deriv_free i0 j1 i1 j0 hi1j0 hi0i1 hi0j0 hi1j1.symm hj0j1.symm hf0
      (by rw [hi0, zero_div, pderivFrac_zero]) (by rw [hi0, zero_div, pderivFrac_zero]) hlog_i1 hlog
  have hhi0 : pderivFrac i0 h = 0 := by
    have h0 := congrArg (pderivFrac i0) hfg
    rw [hi0, pderivFrac_mul, hgi0, mul_zero, add_zero] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_right hg0
  have hgi1 : pderivFrac i1 g = 0 := by
    have h0 := congrArg (pderivFrac i1) hfg
    rw [hi1, pderivFrac_mul, hhi1, zero_mul, zero_add] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left hh0
  have hall : ∀ t : Fin 4, t = i0 ∨ t = i1 ∨ t = j0 ∨ t = j1 := by
    intro t
    have hcard : ({i0, i1, j0, j1} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp [hj0j1]
      · simp [hi1j0, hi1j1]
      · simp [hi0i1, hi0j0, hi0j1]
    have huniv : ({i0, i1, j0, j1} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [hcard])
    have hmem : t ∈ ({i0, i1, j0, j1} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ t
    simpa using hmem
  refine ⟨g, h, hg0, hh0, ?_, ?_, by rw [hfg, mul_comm]⟩
  · intro t ht
    rcases hall t with rfl | rfl | rfl | rfl
    · exact hgi0
    · exact hgi1
    · exact absurd rfl ht
    · exact hgj1
  · intro t ht
    rcases hall t with rfl | rfl | rfl | rfl
    · exact hhi0
    · exact hhi1
    · exact hhj0
    · exact absurd rfl ht

/-! ## §5. Algebraic Independence of Single-Cube 4-Tuples (`(X_{i₀}, X_{i₁}, X_{i₂}, y₇)`) -/

/-- **Algebraic Independence of `(X_{i₀}, X_{i₁}, X_{i₂}, y₇)`**:
if `emb : Fin 4 → Fin 8` is injective with `emb 3 = 7`, and there exists `u : Fin 7` not in
`{emb 0, emb 1, emb 2}` with `pderivFrac u (singleCubeCoord P 7) ≠ 0`, then for every nonzero
`q : MvPolynomial (Fin 4) K`, `aeval (fun j ↦ singleCubeCoord P (emb j)) q ≠ 0`! -/
theorem aeval_singleCube_hi_ne_zero [CharZero K] {P : MvPolynomial (Fin 8) K}
    {emb : Fin 4 → Fin 8} (hinj : Function.Injective emb)
    (h3 : emb 3 = 7) (hlo : ∀ j : Fin 4, j ≠ 3 → emb j ≠ 7)
    (u : Fin 7) (hu_not : ∀ j : Fin 4, j ≠ 3 → emb j ≠ u.castSucc)
    (hy7_u : pderivFrac u (singleCubeCoord P 7) ≠ 0)
    {q : MvPolynomial (Fin 4) K} (hq : q ≠ 0) :
    aeval (fun j ↦ singleCubeCoord P (emb j)) q ≠ 0 := by
  have hmain : ∀ d : ℕ, ∀ f : MvPolynomial (Fin 4) K, f ≠ 0 → f.degreeOf 3 ≤ d →
      aeval (fun j ↦ singleCubeCoord P (emb j)) f ≠ 0 := by
    intro d
    induction d with
    | zero =>
      intro f hf0 hdeg h0
      have h3not : (3 : Fin 4) ∉ f.vars := fun hmem ↦ by
        have := mem_vars_iff_degreeOf_ne_zero.mp hmem; omega
      let emb7 : Fin 4 → Fin 7 := fun j ↦
        if hj : j = 3 then u else ⟨(emb j).val, by have := hlo j hj; omega⟩
      have hev : ∀ r : MvPolynomial (Fin 4) K, (3 : Fin 4) ∉ r.vars →
          aeval (fun j ↦ singleCubeCoord P (emb j)) r = toRat (rename emb7 r) := fun r hr3 ↦ by
        conv_lhs => rw [as_sum r, map_sum]
        conv_rhs => rw [as_sum r, map_sum]; unfold toRat; rw [map_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm3 : m 3 = 0 := by
          by_contra hne
          exact hr3 ((mem_vars_iff_mem_support 3).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩)
        rw [aeval_monomial, rename_monomial]
        change (algebraMap K (RatF (Fin 7) K)) (r.coeff m) *
            m.prod (fun j e ↦ singleCubeCoord P (emb j) ^ e) =
          toRat (monomial (m.mapDomain emb7) (r.coeff m))
        rw [monomial_eq, toRat_mul, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        simp only [toRat, MvPolynomial.algebraMap_eq,
          IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 7) K) (RatF (Fin 7) K),
          map_finsuppProd, map_pow]
        congr 1
        refine Finsupp.prod_congr fun j hj ↦ ?_
        have hj3 : j ≠ 3 := fun h ↦ Finsupp.mem_support_iff.mp hj (h ▸ hm3)
        have hlt : (emb j).val < 7 := by have := hlo j hj3; omega
        simp [singleCubeCoord, emb7, hj3, hlt, toRat]
      rw [hev f h3not] at h0
      have hren0 : rename emb7 f = 0 := toRat_injective (h0.trans toRat_zero.symm)
      apply hf0
      ext m
      by_cases hm3 : m 3 = 0
      · have hmap : (rename emb7 f).coeff (m.mapDomain emb7) = f.coeff m := by
          rw [coeff_rename_mapDomain]
          intro j1 j2 hjeq
          by_cases h1 : j1 = 3 <;> by_cases h2 : j2 = 3
          · rw [h1, h2]
          · exfalso
            have hv : u.val = (emb j2).val := by
              have := congrArg (Fin.val : Fin 7 → ℕ) hjeq; simpa [emb7, h1, h2] using this
            exact hu_not j2 h2 (Fin.ext hv.symm)
          · exfalso
            have hv : (emb j1).val = u.val := by
              have := congrArg (Fin.val : Fin 7 → ℕ) hjeq; simpa [emb7, h1, h2] using this
            exact hu_not j1 h1 (Fin.ext hv)
          · have hv : (emb j1).val = (emb j2).val := by
              have := congrArg (Fin.val : Fin 7 → ℕ) hjeq; simpa [emb7, h1, h2] using this
            exact hinj (Fin.ext hv)
        simp [← hmap, hren0]
      · simp only [MvPolynomial.coeff_zero, Finsupp.zero_apply]
        by_contra hnz
        exact h3not ((mem_vars_iff_mem_support 3).mpr ⟨m, mem_support_iff.mpr hnz, Finsupp.mem_support_iff.mpr hm3⟩)
    | succ d ih =>
      intro f hf0 hdeg h0
      by_cases hdeg0 : f.degreeOf 3 = 0
      · exact ih f hf0 (by omega) h0
      · have hpd := congrArg (pderivFrac u) h0
        rw [pderivFrac_zero, pderivFrac_aeval, Fin.sum_univ_four] at hpd
        have hkill : ∀ j : Fin 4, j ≠ 3 → pderivFrac u (singleCubeCoord P (emb j)) = 0 := fun j hj3 ↦ by
          have hlt : (emb j).val < 7 := by have := hlo j hj3; omega
          have hne : (⟨(emb j).val, hlt⟩ : Fin 7) ≠ u := fun h ↦
            hu_not j hj3 (Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h))
          have hcoord : singleCubeCoord P (emb j) = toRat (X ⟨(emb j).val, hlt⟩) := by
            simp [singleCubeCoord, hlt]
          rw [hcoord, pderivFrac_toRat, pderiv_X, Pi.single_apply, if_neg hne, toRat_zero]
        rw [hkill 0 (by decide), hkill 1 (by decide), hkill 2 (by decide),
          mul_zero, mul_zero, mul_zero, zero_add, zero_add, zero_add, h3] at hpd
        have hpd_eval0 : aeval (fun j ↦ singleCubeCoord P (emb j)) (pderiv 3 f) = 0 :=
          (mul_eq_zero.mp hpd).resolve_right hy7_u
        have hpd_ne : pderiv 3 f ≠ 0 := by
          intro hzero
          have hmem : (3 : Fin 4) ∈ f.vars := mem_vars_iff_degreeOf_ne_zero.mpr hdeg0
          obtain ⟨m, hm, hm3⟩ := (mem_vars_iff_mem_support 3).mp hmem
          have hm3_pos : 0 < m 3 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm3)
          let m' : Fin 4 →₀ ℕ := m - Finsupp.single 3 1
          have hcoeff : (pderiv 3 f).coeff m' = 0 := by rw [hzero]; simp
          rw [coeff_pderiv] at hcoeff
          have hadd : m' + Finsupp.single 3 1 = m := by
            ext t; by_cases ht : t = 3
            · subst ht; simp [m']; omega
            · simp [m', Finsupp.single_eq_of_ne ht]
          rw [hadd] at hcoeff
          have hnat : ((m' 3 : ℕ) + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m' 3)
          exact (mem_support_iff.mp hm) ((mul_eq_zero.mp hcoeff).resolve_right hnat)
        have hpd_deg : (pderiv 3 f).degreeOf 3 ≤ d := by
          rw [degreeOf_eq_sup]
          refine Finset.sup_le fun m hm ↦ ?_
          have hnz : (pderiv 3 f).coeff m ≠ 0 := mem_support_iff.mp hm
          rw [coeff_pderiv] at hnz
          let m1 : Fin 4 →₀ ℕ := m + Finsupp.single 3 1
          have hm1 : m1 ∈ f.support := mem_support_iff.mpr (left_ne_zero_of_mul hnz)
          have hle : m1 3 ≤ d + 1 :=
            (degreeOf_eq_sup 3 f ▸ Finset.le_sup (f := fun n : Fin 4 →₀ ℕ ↦ n 3) hm1).trans hdeg
          have hm1_3 : m1 3 = m 3 + 1 := by simp [m1]
          omega
        exact ih (pderiv 3 f) hpd_ne hpd_deg hpd_eval0
  exact hmain (q.degreeOf 3) q hq le_rfl

end

end IntegrableSystems.CubeType.O2DirectPhase3
