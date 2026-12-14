/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2CocycleBase
public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2SepRank
public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2PairJ
public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2PairSlopes
public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2PairT0

/-!
# O2 Direct-Proof Phase 3 — the two branches of the E2 cocycle dichotomy (lane P4)

`docs/conjectures/o2-direct-phase3.md` §6.2–§6.5.  For a bilinear representation
`K₀(mid) · P = (N₀(lo), D₀(lo)) · M(mid) · (N₀(hi), D₀(hi))ᵀ` (`BilinWit`, the witnesses of
`BilinData`), the cocycle argument ends in one of two branches:

* **(ND) separated transport** `SepTransport`: `λ · M = λ' · C(Y₀, Y₁) · G(Y₂, Y₃)` with nonzero
  scalars `λ, λ'`.  Proved here: `splitRankLE2_of_sepTransport` (via Lemma 6.2,
  `splitRankLE2_of_mul_eq_sub`).
* **(D) base-free slope** `BaseFreeSlope`: `W₂ · V(Y₂) = W₃ · U(Y₃)`, i.e. `κ = W₂/W₃ = U(Y₃)/V(Y₂)`.
  Proved here: `e2PairSlopes_of_baseFreeSlope`, using the exact slope relations
  `bilin_slope_lo`, `bilin_slope_hi` (6.2).

What remains of the three cocycle parts is the dichotomy itself, stated as the exact Props
`E2Orbit1Dichotomy`, `E2Orbit3Dichotomy` (separated or base-free) and `E2Orbit2Sep` (always
separated); `e2Orbit1Cocycle_of_dichotomy`, `e2Orbit2Cocycle_of_sep`, `e2Orbit3Cocycle_of_dichotomy`
reduce the parts of `EscapeE2CocycleBase` to them.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. Witnesses and branches -/

/-- The `mid` variables `(lo₀, lo₁, hi₀, hi₁)` of a bilinear representation. -/
def bilinMid (lo hi : Fin 4 → Fin 8) : Fin 4 → Fin 8 := ![lo 0, lo 1, hi 0, hi 1]

/-- Witnesses of `BilinData lo hi P` (without the slope `nΦ / dΦ`). -/
structure BilinWit (lo hi : Fin 4 → Fin 8) (P : MvPolynomial (Fin 8) K)
    (N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K) : Prop where
  maN : ∀ j : Fin 4, N0.degreeOf j ≤ 1
  maD : ∀ j : Fin 4, D0.degreeOf j ≤ 1
  hW2 : pderiv 2 N0 * D0 - N0 * pderiv 2 D0 ≠ 0
  hW3 : pderiv 3 N0 * D0 - N0 * pderiv 3 D0 ≠ 0
  hK0 : K0 ≠ 0
  hdet : aM * dM - bM * cM ≠ 0
  rep : rename (bilinMid lo hi) K0 * P =
    rename (bilinMid lo hi) aM * rename lo N0 * rename hi N0 +
    rename (bilinMid lo hi) bM * rename lo N0 * rename hi D0 +
    rename (bilinMid lo hi) cM * rename lo D0 * rename hi N0 +
    rename (bilinMid lo hi) dM * rename lo D0 * rename hi D0

theorem exists_bilinWit {lo hi : Fin 4 → Fin 8} {P : MvPolynomial (Fin 8) K}
    (h : BilinData lo hi P) :
    ∃ N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K, BilinWit lo hi P N0 D0 K0 aM bM cM dM := by
  obtain ⟨-, -, -, -, N0, D0, K0, aM, bM, cM, dM, hN, hD, -, -, hW2, hW3, -, hK0, hdet, hrep⟩ := h
  exact ⟨N0, D0, K0, aM, bM, cM, dM, hN, hD, hW2, hW3, hK0, hdet, hrep⟩

/-- **(ND) separated transport**: `λ · M = λ' · C · G` with `C` over `K[Y₀, Y₁]` and `G` over
`K[Y₂, Y₃]` (`M = [[aM, bM], [cM, dM]]`). -/
def SepTransport (aM bM cM dM : MvPolynomial (Fin 4) K) : Prop :=
  ∃ c00 c01 c10 c11 g00 g01 g10 g11 lam lam' : MvPolynomial (Fin 4) K,
    lam ≠ 0 ∧ lam' ≠ 0 ∧
    c00.vars ⊆ {0, 1} ∧ c01.vars ⊆ {0, 1} ∧ c10.vars ⊆ {0, 1} ∧ c11.vars ⊆ {0, 1} ∧
    g00.vars ⊆ {2, 3} ∧ g01.vars ⊆ {2, 3} ∧ g10.vars ⊆ {2, 3} ∧ g11.vars ⊆ {2, 3} ∧
    lam * aM = lam' * (c00 * g00 + c01 * g10) ∧ lam * bM = lam' * (c00 * g01 + c01 * g11) ∧
    lam * cM = lam' * (c10 * g00 + c11 * g10) ∧ lam * dM = lam' * (c10 * g01 + c11 * g11)

/-- **(D) base-free slope**: `W₂ · V(Y₂) = W₃ · U(Y₃)` with `U, V ≠ 0`. -/
def BaseFreeSlope (N0 D0 : MvPolynomial (Fin 4) K) : Prop :=
  ∃ U V : Polynomial K, U ≠ 0 ∧ V ≠ 0 ∧
    (pderiv 2 N0 * D0 - N0 * pderiv 2 D0) * Polynomial.aeval (X 2) V =
      (pderiv 3 N0 * D0 - N0 * pderiv 3 D0) * Polynomial.aeval (X 3) U

/-! ## §2. Helpers -/

private lemma not_dvd_of_mem_vars' {p W : MvPolynomial (Fin 8) K} (hW : W ≠ 0) {v : Fin 8}
    (hv : v ∈ p.vars) (hvW : v ∉ W.vars) : ¬ p ∣ W := by
  rintro ⟨g, rfl⟩
  have hp0 : p ≠ 0 := fun h ↦ hW (by rw [h, zero_mul])
  have hg0 : g ≠ 0 := fun h ↦ hW (by rw [h, mul_zero])
  have h1 := mem_vars_iff_degreeOf_ne_zero.mp hv
  have h2 : (p * g).degreeOf v = 0 := by
    by_contra h; exact hvW (mem_vars_iff_degreeOf_ne_zero.mpr h)
  rw [degreeOf_mul_eq_add hp0 hg0] at h2
  omega

private lemma vars_subset_of_dvd' {p S : MvPolynomial (Fin 8) K} (hS : S ≠ 0) (h : p ∣ S) :
    p.vars ⊆ S.vars := by
  obtain ⟨g, rfl⟩ := h
  have hp0 : p ≠ 0 := fun h ↦ hS (by rw [h, zero_mul])
  have hg0 : g ≠ 0 := fun h ↦ hS (by rw [h, mul_zero])
  intro v hv
  apply mem_vars_iff_degreeOf_ne_zero.mpr
  rw [degreeOf_mul_eq_add hp0 hg0]
  have := mem_vars_iff_degreeOf_ne_zero.mp hv
  omega

private lemma pderiv_rename_eq_zero {f : Fin 4 → Fin 8} {s : Fin 8} (hs : ∀ i, f i ≠ s)
    (Q : MvPolynomial (Fin 4) K) : pderiv s (rename f Q) = 0 :=
  pderiv_eq_zero_of_notMem_vars fun h ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename f Q h)
    exact hs i hi

private lemma vars_rename_sub {f : Fin 4 → Fin 8} {Q : MvPolynomial (Fin 4) K} {S : Finset (Fin 4)}
    (hQ : Q.vars ⊆ S) : (rename f Q).vars ⊆ S.image f :=
  (vars_rename f Q).trans (Finset.image_subset_image hQ)

private lemma rename_ne_zero' {f : Fin 4 → Fin 8} (hf : Injective f) {Q : MvPolynomial (Fin 4) K}
    (hQ : Q ≠ 0) : rename f Q ≠ 0 := fun h ↦
  hQ (rename_injective f hf (h.trans (map_zero _).symm))

private lemma bilinMid_injective {lo hi : Fin 4 → Fin 8} (hlo : Injective lo) (hhi : Injective hi)
    (hdisj : ∀ i j, lo i ≠ hi j) : Injective (bilinMid lo hi) := by
  intro i j h
  have l01 : lo 0 ≠ lo 1 := fun h ↦ by have := hlo h; simp at this
  have h01 : hi 0 ≠ hi 1 := fun h ↦ by have := hhi h; simp at this
  fin_cases i <;> fin_cases j <;> simp [bilinMid] at h ⊢ <;>
    first
    | exact absurd h l01 | exact absurd h.symm l01 | exact absurd h h01 | exact absurd h.symm h01
    | exact absurd h (hdisj _ _) | exact absurd h.symm (hdisj _ _)

private lemma bilinMid_ne_lo {lo hi : Fin 4 → Fin 8} (hlo : Injective lo)
    (hdisj : ∀ i j, lo i ≠ hi j) {k : Fin 4} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (i : Fin 4) :
    bilinMid lo hi i ≠ lo k := by
  fin_cases i <;> simp only [bilinMid, Matrix.cons_val]
  · exact fun h ↦ hk0 (hlo h).symm
  · exact fun h ↦ hk1 (hlo h).symm
  · exact fun h ↦ hdisj _ _ h.symm
  · exact fun h ↦ hdisj _ _ h.symm

private lemma bilinMid_ne_hi {lo hi : Fin 4 → Fin 8} (hhi : Injective hi)
    (hdisj : ∀ i j, lo i ≠ hi j) {k : Fin 4} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (i : Fin 4) :
    bilinMid lo hi i ≠ hi k := by
  fin_cases i <;> simp only [bilinMid, Matrix.cons_val]
  · exact hdisj _ _
  · exact hdisj _ _
  · exact fun h ↦ hk0 (hhi h).symm
  · exact fun h ↦ hk1 (hhi h).symm

/-! ## §3. The slope relations (6.2) -/

/-- **Slope relation on the `lo` side** (exact):
`∂_{lo₂}P · W₃(lo) - ∂_{lo₃}P · W₂(lo) = P · (∂₃N₀ ∂₂D₀ - ∂₂N₀ ∂₃D₀)(lo)`. -/
theorem bilin_slope_lo {lo hi : Fin 4 → Fin 8} (hlo : Injective lo) (hdisj : ∀ i j, lo i ≠ hi j)
    {P : MvPolynomial (Fin 8) K} {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K}
    (hK0 : rename (bilinMid lo hi) K0 ≠ 0)
    (hrep : rename (bilinMid lo hi) K0 * P =
      rename (bilinMid lo hi) aM * rename lo N0 * rename hi N0 +
      rename (bilinMid lo hi) bM * rename lo N0 * rename hi D0 +
      rename (bilinMid lo hi) cM * rename lo D0 * rename hi N0 +
      rename (bilinMid lo hi) dM * rename lo D0 * rename hi D0) :
    pderiv (lo 2) P * rename lo (pderiv 3 N0 * D0 - N0 * pderiv 3 D0) -
      pderiv (lo 3) P * rename lo (pderiv 2 N0 * D0 - N0 * pderiv 2 D0) =
    P * rename lo (pderiv 3 N0 * pderiv 2 D0 - pderiv 2 N0 * pderiv 3 D0) := by
  have hm2 := bilinMid_ne_lo (hi := hi) hlo hdisj (k := 2) (by decide) (by decide)
  have hm3 := bilinMid_ne_lo (hi := hi) hlo hdisj (k := 3) (by decide) (by decide)
  have hh2 : ∀ i, hi i ≠ lo 2 := fun i h ↦ hdisj 2 i h.symm
  have hh3 : ∀ i, hi i ≠ lo 3 := fun i h ↦ hdisj 3 i h.symm
  have e2 := congrArg (pderiv (lo 2)) hrep
  have e3 := congrArg (pderiv (lo 3)) hrep
  simp only [Derivation.leibniz, smul_eq_mul, map_add, pderiv_rename_eq_zero hm2,
    pderiv_rename_eq_zero hh2, ← rename_pderiv_of_injective hlo, mul_zero, zero_add,
    add_zero] at e2
  simp only [Derivation.leibniz, smul_eq_mul, map_add, pderiv_rename_eq_zero hm3,
    pderiv_rename_eq_zero hh3, ← rename_pderiv_of_injective hlo, mul_zero, zero_add,
    add_zero] at e3
  apply mul_left_cancel₀ hK0
  simp only [map_sub, map_mul]
  linear_combination (rename lo (pderiv 3 N0) * rename lo D0 - rename lo N0 * rename lo (pderiv 3 D0)) * e2 -
    (rename lo (pderiv 2 N0) * rename lo D0 - rename lo N0 * rename lo (pderiv 2 D0)) * e3 -
    (rename lo (pderiv 3 N0) * rename lo (pderiv 2 D0) -
      rename lo (pderiv 2 N0) * rename lo (pderiv 3 D0)) * hrep

/-- **Slope relation on the `hi` side** (exact). -/
theorem bilin_slope_hi {lo hi : Fin 4 → Fin 8} (hhi : Injective hi) (hdisj : ∀ i j, lo i ≠ hi j)
    {P : MvPolynomial (Fin 8) K} {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K}
    (hK0 : rename (bilinMid lo hi) K0 ≠ 0)
    (hrep : rename (bilinMid lo hi) K0 * P =
      rename (bilinMid lo hi) aM * rename lo N0 * rename hi N0 +
      rename (bilinMid lo hi) bM * rename lo N0 * rename hi D0 +
      rename (bilinMid lo hi) cM * rename lo D0 * rename hi N0 +
      rename (bilinMid lo hi) dM * rename lo D0 * rename hi D0) :
    pderiv (hi 2) P * rename hi (pderiv 3 N0 * D0 - N0 * pderiv 3 D0) -
      pderiv (hi 3) P * rename hi (pderiv 2 N0 * D0 - N0 * pderiv 2 D0) =
    P * rename hi (pderiv 3 N0 * pderiv 2 D0 - pderiv 2 N0 * pderiv 3 D0) := by
  have hm2 := bilinMid_ne_hi (lo := lo) hhi hdisj (k := 2) (by decide) (by decide)
  have hm3 := bilinMid_ne_hi (lo := lo) hhi hdisj (k := 3) (by decide) (by decide)
  have hl2 : ∀ i, lo i ≠ hi 2 := fun i ↦ hdisj i 2
  have hl3 : ∀ i, lo i ≠ hi 3 := fun i ↦ hdisj i 3
  have e2 := congrArg (pderiv (hi 2)) hrep
  have e3 := congrArg (pderiv (hi 3)) hrep
  simp only [Derivation.leibniz, smul_eq_mul, map_add, pderiv_rename_eq_zero hm2,
    pderiv_rename_eq_zero hl2, ← rename_pderiv_of_injective hhi, mul_zero, zero_add,
    add_zero] at e2
  simp only [Derivation.leibniz, smul_eq_mul, map_add, pderiv_rename_eq_zero hm3,
    pderiv_rename_eq_zero hl3, ← rename_pderiv_of_injective hhi, mul_zero, zero_add,
    add_zero] at e3
  apply mul_left_cancel₀ hK0
  simp only [map_sub, map_mul]
  linear_combination (rename hi (pderiv 3 N0) * rename hi D0 - rename hi N0 * rename hi (pderiv 3 D0)) * e2 -
    (rename hi (pderiv 2 N0) * rename hi D0 - rename hi N0 * rename hi (pderiv 2 D0)) * e3 -
    (rename hi (pderiv 3 N0) * rename hi (pderiv 2 D0) -
      rename hi (pderiv 2 N0) * rename hi (pderiv 3 D0)) * hrep

/-! ## §4. Branch (D): pure pair slopes -/

private lemma rename_aeval_X (f : Fin 4 → Fin 8) (j : Fin 4) (V : Polynomial K) :
    rename f (Polynomial.aeval (X j) V) = liftPoly8 (f j) V := by
  rw [liftPoly8, ← Polynomial.aeval_algHom_apply, rename_X]

/-- One side of branch (D): the slope relation and `W₂ V(Y₂) = W₃ U(Y₃)` give a pure pair
slope on `(f 2, f 3)`. -/
private lemma pairSlope_of_slope {f : Fin 4 → Fin 8} (hf : Injective f)
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hvars : P.vars = Finset.univ)
    {N0 D0 : MvPolynomial (Fin 4) K} (hN : ∀ j : Fin 4, N0.degreeOf j ≤ 1)
    (hD : ∀ j : Fin 4, D0.degreeOf j ≤ 1) (hW3 : pderiv 3 N0 * D0 - N0 * pderiv 3 D0 ≠ 0)
    {U V : Polynomial K}
    (hUV : (pderiv 2 N0 * D0 - N0 * pderiv 2 D0) * Polynomial.aeval (X 2) V =
      (pderiv 3 N0 * D0 - N0 * pderiv 3 D0) * Polynomial.aeval (X 3) U)
    {Z : MvPolynomial (Fin 8) K}
    (hsl : pderiv (f 2) P * rename f (pderiv 3 N0 * D0 - N0 * pderiv 3 D0) -
      pderiv (f 3) P * rename f (pderiv 2 N0 * D0 - N0 * pderiv 2 D0) = P * Z) :
    PairSlope U V (f 2) (f 3) P := by
  have hUV' := congrArg (rename f) hUV
  rw [map_mul, map_mul, rename_aeval_X, rename_aeval_X] at hUV'
  set W3 := rename f (pderiv 3 N0 * D0 - N0 * pderiv 3 D0)
  set W2 := rename f (pderiv 2 N0 * D0 - N0 * pderiv 2 D0)
  have hkey : W3 * (pderiv (f 2) P * liftPoly8 (f 2) V - pderiv (f 3) P * liftPoly8 (f 3) U) =
      P * (Z * liftPoly8 (f 2) V) := by
    linear_combination (liftPoly8 (f 2) V) * hsl + (pderiv (f 3) P) * hUV'
  have hdvd : P ∣ W3 * (pderiv (f 2) P * liftPoly8 (f 2) V - pderiv (f 3) P * liftPoly8 (f 3) U) :=
    hkey ▸ dvd_mul_right P _
  refine (hirr.prime.dvd_or_dvd hdvd).resolve_left ?_
  have hW30 : W3 ≠ 0 := rename_ne_zero' hf hW3
  refine not_dvd_of_mem_vars' hW30 (v := f 3) (hvars ▸ Finset.mem_univ _) fun hm ↦ ?_
  obtain ⟨i, hi, hfi⟩ := Finset.mem_image.mp (vars_rename f _ hm)
  have := hf hfi
  subst this
  exact notMem_vars_wronsk4 hN hD 3 hi

/-- **Branch (D)** gives a common pure pair slope on `(lo₂, lo₃)` and `(hi₂, hi₃)`. -/
theorem e2PairSlopes_of_baseFreeSlope {lo hi : Fin 4 → Fin 8} (hlo : Injective lo)
    (hhi : Injective hi) (hdisj : ∀ i j, lo i ≠ hi j)
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hvars : P.vars = Finset.univ)
    {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K}
    (hB : BilinWit lo hi P N0 D0 K0 aM bM cM dM) (hD : BaseFreeSlope N0 D0) :
    E2PairSlopes (lo 2) (lo 3) (hi 2) (hi 3) P := by
  obtain ⟨U, V, hU, hV, hUV⟩ := hD
  have hK0 := rename_ne_zero' (bilinMid_injective hlo hhi hdisj) hB.hK0
  exact ⟨U, V, hU, hV,
    pairSlope_of_slope hlo hirr hvars hB.maN hB.maD hB.hW3 hUV (bilin_slope_lo hlo hdisj hK0 hB.rep),
    pairSlope_of_slope hhi hirr hvars hB.maN hB.maD hB.hW3 hUV (bilin_slope_hi hhi hdisj hK0 hB.rep)⟩

/-! ## §5. Branch (ND): split rank `≤ 2` -/

/-- **Branch (ND)**: separated transport gives split rank `≤ 2` across `lo | hi`. -/
theorem splitRankLE2_of_sepTransport [Infinite K] {lo hi : Fin 4 → Fin 8} (hlo : Injective lo)
    (hhi : Injective hi) (hdisj : ∀ i j, lo i ≠ hi j)
    (hcov : ∀ v, v ∈ Finset.univ.image lo ∨ v ∈ Finset.univ.image hi)
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ)
    {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K}
    (hB : BilinWit lo hi P N0 D0 K0 aM bM cM dM) (hS : SepTransport aM bM cM dM) :
    SplitRankLE2 (Finset.univ.image lo) (Finset.univ.image hi) P := by
  classical
  obtain ⟨c00, c01, c10, c11, g00, g01, g10, g11, lam, lam', hl, hl', hc00, hc01, hc10, hc11,
    hg00, hg01, hg10, hg11, ea, eb, ec, ed⟩ := hS
  set m := bilinMid lo hi
  have hm : Injective m := bilinMid_injective hlo hhi hdisj
  have hP : Prime P := hirr.prime
  have hP0 : P ≠ 0 := hP.ne_zero
  set L := Finset.univ.image lo
  set H := Finset.univ.image hi
  have hdisjLH : Disjoint L H := by
    rw [Finset.disjoint_left]
    intro v hvL hvH
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hvL
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hvH
    exact hdisj i j hj.symm
  -- vars bookkeeping
  have hloL : ∀ Q : MvPolynomial (Fin 4) K, (rename lo Q).vars ⊆ L := fun Q ↦
    vars_rename_sub (Finset.subset_univ _)
  have hhiH : ∀ Q : MvPolynomial (Fin 4) K, (rename hi Q).vars ⊆ H := fun Q ↦
    vars_rename_sub (Finset.subset_univ _)
  have h01 : ∀ Q : MvPolynomial (Fin 4) K, Q.vars ⊆ {0, 1} → (rename m Q).vars ⊆ L := by
    intro Q hQ v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (vars_rename_sub hQ hv)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
  have h23 : ∀ Q : MvPolynomial (Fin 4) K, Q.vars ⊆ {2, 3} → (rename m Q).vars ⊆ H := by
    intro Q hQ v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (vars_rename_sub hQ hv)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
  have hvM : ∀ Q : MvPolynomial (Fin 4) K, (rename m Q).vars ⊆ Finset.univ.image m := fun Q ↦
    vars_rename_sub (Finset.subset_univ _)
  have hlo2 : lo 2 ∉ Finset.univ.image m := fun h ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    exact bilinMid_ne_lo hlo hdisj (k := 2) (by decide) (by decide) i hi
  have hvLH : ∀ {A B : MvPolynomial (Fin 8) K} {S : Finset (Fin 8)}, A.vars ⊆ S → B.vars ⊆ S →
      (A * B).vars ⊆ S := fun hA hB ↦ (vars_mul _ _).trans (Finset.union_subset hA hB)
  have hvAdd : ∀ {A B : MvPolynomial (Fin 8) K} {S : Finset (Fin 8)}, A.vars ⊆ S → B.vars ⊆ S →
      (A + B).vars ⊆ S := fun hA hB ↦ (vars_add_subset _ _).trans (Finset.union_subset hA hB)
  -- the factors
  set n := rename lo N0
  set d := rename lo D0
  set n' := rename hi N0
  set d' := rename hi D0
  set A' := n * rename m c00 + d * rename m c10
  set B' := n * rename m c01 + d * rename m c11
  set C' := rename m g00 * n' + rename m g01 * d'
  set D' := -(rename m g10 * n' + rename m g11 * d')
  have hA' : A'.vars ⊆ L := hvAdd (hvLH (hloL _) (h01 _ hc00)) (hvLH (hloL _) (h01 _ hc10))
  have hB' : B'.vars ⊆ L := hvAdd (hvLH (hloL _) (h01 _ hc01)) (hvLH (hloL _) (h01 _ hc11))
  have hC' : C'.vars ⊆ H := hvAdd (hvLH (h23 _ hg00) (hhiH _)) (hvLH (h23 _ hg01) (hhiH _))
  have hD' : D'.vars ⊆ H := by
    rw [vars_neg]; exact hvAdd (hvLH (h23 _ hg10) (hhiH _)) (hvLH (h23 _ hg11) (hhiH _))
  -- `λ K₀ P = λ' (A' C' - B' D')`
  have hmain : rename m lam * rename m K0 * P = rename m lam' * (A' * C' - B' * D') := by
    have ea' := congrArg (rename m) ea
    have eb' := congrArg (rename m) eb
    have ec' := congrArg (rename m) ec
    have ed' := congrArg (rename m) ed
    simp only [map_mul, map_add] at ea' eb' ec' ed'
    linear_combination (rename m lam) * hB.rep + (n * n') * ea' + (n * d') * eb' + (d * n') * ec' +
      (d * d') * ed'
  have hl'0 : rename m lam' ≠ 0 := rename_ne_zero' hm hl'
  have hlK : rename m lam * rename m K0 ≠ 0 :=
    mul_ne_zero (rename_ne_zero' hm hl) (rename_ne_zero' hm hB.hK0)
  have hPR : P ∣ A' * C' - B' * D' := by
    have : P ∣ rename m lam' * (A' * C' - B' * D') := hmain ▸ dvd_mul_left P _
    refine (hP.dvd_or_dvd this).resolve_left ?_
    exact not_dvd_of_mem_vars' hl'0 (v := lo 2) (hvars ▸ Finset.mem_univ _)
      fun h ↦ hlo2 (hvM _ h)
  obtain ⟨S, hSdef⟩ := hPR
  have hSl : rename m lam' * S = rename m lam * rename m K0 := by
    apply mul_left_cancel₀ hP0
    rw [← mul_assoc, mul_comm P, mul_assoc, ← hSdef, ← hmain]; ring
  have hS0 : S ≠ 0 := by
    rintro rfl; rw [mul_zero] at hSl; exact hlK hSl.symm
  have hSvars : lo 2 ∉ S.vars := by
    intro h
    have hsub := vars_subset_of_dvd' hlK ⟨rename m lam', by rw [← hSl]; ring⟩ h
    exact hlo2 (hvLH (hvM lam) (hvM K0) hsub)
  -- Wronskian
  have hdetM := hB.hdet
  have hdetC : c00 * c11 - c01 * c10 ≠ 0 := by
    intro h0
    have : lam ^ 2 * (aM * dM - bM * cM) = lam' ^ 2 * (c00 * c11 - c01 * c10) *
        (g00 * g11 - g01 * g10) := by
      linear_combination (lam * dM) * ea + (lam' * (c00 * g00 + c01 * g10)) * ed -
        (lam * cM) * eb - (lam' * (c00 * g01 + c01 * g11)) * ec
    rw [h0, mul_zero, zero_mul] at this
    exact mul_ne_zero (pow_ne_zero 2 hl) hdetM this
  have hW : A' * pderiv (lo 2) B' - pderiv (lo 2) A' * B' ≠ 0 := by
    have hm2 : ∀ i, m i ≠ lo 2 := bilinMid_ne_lo (hi := hi) hlo hdisj (k := 2) (by decide) (by decide)
    have hiden : A' * pderiv (lo 2) B' - pderiv (lo 2) A' * B' =
        -(rename m (c00 * c11 - c01 * c10) * rename lo (pderiv 2 N0 * D0 - N0 * pderiv 2 D0)) := by
      simp only [A', B', n, d, Derivation.leibniz, smul_eq_mul, map_add, map_sub, map_mul,
        pderiv_rename_eq_zero hm2, ← rename_pderiv_of_injective hlo, mul_zero, zero_add, add_zero]
      ring
    rw [hiden, neg_ne_zero]
    exact mul_ne_zero (rename_ne_zero' hm hdetC) (rename_ne_zero' hlo hB.hW2)
  obtain ⟨b0, hb0⟩ : L.Nonempty := ⟨lo 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  exact splitRankLE2_of_mul_eq_sub hirr hMA hvars hcov hdisjLH ⟨b0, hb0⟩
    ⟨hi 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩ hS0 hA' hB' hC' hD'
    (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩) hSvars hW hSdef.symm

/-! ## §6. The open dichotomies and the reduction of the cocycle parts -/

/-- **Orbit 1 dichotomy (open).** The bilinear representation for `{0,1,2,4} | {3,5,6,7}` has
separated transport or a base-free slope (§6.3–§6.4). -/
def E2Orbit1Dichotomy (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] : Prop :=
  ∀ {P : MvPolynomial (Fin 8) K} {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K},
    Irreducible P → PolyMA P → P.vars = Finset.univ → GenericAgree (evalP P) →
    BilinWit face12LoMap face12HiMap P N0 D0 K0 aM bM cM dM →
    SepTransport aM bM cM dM ∨ BaseFreeSlope N0 D0

/-- **Orbit 3 dichotomy (open).** Same for `{0,1,3,5} | {2,4,6,7}`. -/
def E2Orbit3Dichotomy (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] : Prop :=
  ∀ {P : MvPolynomial (Fin 8) K} {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K},
    Irreducible P → PolyMA P → P.vars = Finset.univ → GenericAgree (evalP P) →
    BilinWit face13LoMap face13HiMap P N0 D0 K0 aM bM cM dM →
    SepTransport aM bM cM dM ∨ BaseFreeSlope N0 D0

/-- **Orbit 2 separation (open).** The bilinear representation for `(0,2,1,4) | (3,6,5,7)`
always has separated transport (§6.5). -/
def E2Orbit2Sep (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] : Prop :=
  ∀ {P : MvPolynomial (Fin 8) K} {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K},
    Irreducible P → PolyMA P → P.vars = Finset.univ → GenericAgree (evalP P) →
    BilinWit e2Lo2 e2Hi2 P N0 D0 K0 aM bM cM dM → SepTransport aM bM cM dM

theorem e2Orbit1Cocycle_of_dichotomy [IsAlgClosed K] [CharZero K] (h : E2Orbit1Dichotomy K) :
    E2Orbit1Cocycle K := by
  intro P hirr hMA hvars hGA hBD
  have : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨N0, D0, K0, aM, bM, cM, dM, hB⟩ := exists_bilinWit hBD
  rcases h hirr hMA hvars hGA hB with hS | hD
  · left
    have := splitRankLE2_of_sepTransport (lo := face12LoMap) (hi := face12HiMap) (by decide)
      (by decide) (by decide) (by decide) hirr hMA hvars hB hS
    rwa [show Finset.univ.image face12LoMap = face12Lo by decide,
      show Finset.univ.image face12HiMap = face12Hi by decide] at this
  · right
    exact e2PairSlopes_of_baseFreeSlope (lo := face12LoMap) (hi := face12HiMap) (by decide)
      (by decide) (by decide) hirr hvars hB hD

theorem e2Orbit3Cocycle_of_dichotomy [IsAlgClosed K] [CharZero K] (h : E2Orbit3Dichotomy K) :
    E2Orbit3Cocycle K := by
  intro P hirr hMA hvars hGA hBD
  have : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨N0, D0, K0, aM, bM, cM, dM, hB⟩ := exists_bilinWit hBD
  rcases h hirr hMA hvars hGA hB with hS | hD
  · left
    have := splitRankLE2_of_sepTransport (lo := face13LoMap) (hi := face13HiMap) (by decide)
      (by decide) (by decide) (by decide) hirr hMA hvars hB hS
    rwa [show Finset.univ.image face13LoMap = face13Lo by decide,
      show Finset.univ.image face13HiMap = face13Hi by decide] at this
  · right
    exact e2PairSlopes_of_baseFreeSlope (lo := face13LoMap) (hi := face13HiMap) (by decide)
      (by decide) (by decide) hirr hvars hB hD

theorem e2Orbit2Cocycle_of_sep [IsAlgClosed K] [CharZero K] (h : E2Orbit2Sep K) :
    E2Orbit2Cocycle K := by
  intro P hirr hMA hvars hGA hBD
  have : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨N0, D0, K0, aM, bM, cM, dM, hB⟩ := exists_bilinWit hBD
  have := splitRankLE2_of_sepTransport (lo := e2Lo2) (hi := e2Hi2) (by decide)
    (by decide) (by decide) (by decide) hirr hMA hvars hB (h hirr hMA hvars hGA hB)
  rwa [show Finset.univ.image e2Lo2 = face12Lo by decide,
    show Finset.univ.image e2Hi2 = face12Hi by decide] at this

/-- **`E2CocycleStep` from the three dichotomies** and the proved parts. -/
theorem e2CocycleStep_of_dichotomies [IsAlgClosed K] [CharZero K]
    (h1 : E2Orbit1Dichotomy K) (h2 : E2Orbit2Sep K) (h3 : E2Orbit3Dichotomy K)
    (hE24 : Edge1Extend24 K) (hE35 : Edge1Extend35 K) (hJ : Edge1SlopeProp K)
    (hT0 : Edge1SlopeT0 K) : E2CocycleStep K :=
  e2CocycleStep_of_parts (e2Orbit1Cocycle_of_dichotomy h1) (e2Orbit2Cocycle_of_sep h2)
    (e2Orbit3Cocycle_of_dichotomy h3) hE24 hE35 hJ hT0

/-- **`E2CocycleStep` from the three open dichotomies alone** (the extension, proportionality
and `(T0)` parts are kernel-checked: `edge1Extend24`, `edge1Extend35`, `edge1SlopeProp`,
`edge1SlopeT0`). -/
theorem e2CocycleStep_of_open [IsAlgClosed K] [CharZero K]
    (h1 : E2Orbit1Dichotomy K) (h2 : E2Orbit2Sep K) (h3 : E2Orbit3Dichotomy K) :
    E2CocycleStep K :=
  e2CocycleStep_of_dichotomies h1 h2 h3 edge1Extend24 edge1Extend35 edge1SlopeProp edge1SlopeT0

/-- **`EscapeE2 P → O2TriRankLE2 P`**, conditional on the three open dichotomies only. -/
theorem o2TriRankLE2_of_escapeE2_of_open [IsAlgClosed K] [CharZero K]
    (h1 : E2Orbit1Dichotomy K) (h2 : E2Orbit2Sep K) (h3 : E2Orbit3Dichotomy K)
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hE : EscapeE2 P) : O2TriRankLE2 P :=
  o2TriRankLE2_of_escapeE2 (e2CocycleStep_of_open h1 h2 h3) hirr hMA hvars hGA hE

end

end IntegrableSystems.CubeType.O2DirectPhase3
