/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2Wronsk

/-!
# O2 Direct-Proof Phase 3 — orbit 1: the Wronskian identities from the cocycle (lane P4)

`docs/conjectures/o2-direct-phase3.md` §6.4 and §6.8 step 3, for orbit 1
(`lo = (0,1,2,4)`, `hi = (3,5,6,7)`).

The generic point of the six-variable setting is `(x₃, x₁₃, x₄, x₁₄, x₃₄, x₁₃₄)`, the slots
`(2, 4, 3, 5, 6, 7)` of cube `134` (`o1Pt`).  The cocycle Lemma 6.3 says that `B°` at this point is
projectively equal to a matrix `H` free of `x₃₄` (`E2Orbit1Lemma63`, exact named Prop).  Proved
here: this gives `CocycleWronskP` (`cocycleWronskP_of_lemma63`), because

* along `x₃₄`, `x₁₃₄` moves with slope `∂x₁₃₄/∂x₃₄ = -g₆/g₇ = -W₂/W₃` (cube `134` and the slope
  relation `bilin_slope_hi`), so the ratios of entries of `B°(o1Pt)` are killed by
  `W₃(p) ∂_u - W₂(p) ∂_v` at the point;
* a polynomial in the six variables that vanishes at `o1Pt` is zero (cube `134` is a generic point
  of `{P = 0}` and the polynomial is free of the slot `x`).

Hence `E2Orbit1Wronsk K` follows from `E2Orbit1Lemma63 K`.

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

/-- Slots `(x₃, x₁₃, x₄, x₁₄, x₃₄, x₁₃₄)` of cube `134` (cube index `2`). -/
def o1Emb : Fin 6 → Fin 8 := ![2, 4, 3, 5, 6, 7]

/-- The orbit-1 generic point `(q; p; u, v) = (x₃, x₁₃; x₄, x₁₄; x₃₄, x₁₃₄)`. -/
def o1Pt (P : MvPolynomial (Fin 8) K) : Fin 6 → RatF (Fin 11) K :=
  fun i ↦ cubeRestrict P 2 (o1Emb i)

/-- **Lemma 6.3 for orbit 1 (open).** `B°(e₃, e₄; e₃₄)` is projectively equal to a matrix `H`
free of `x₃₄` (in the paper, `H ∝ g(e; e₃)⁻¹ g(e; e₄)`). -/
def E2Orbit1Lemma63 (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] : Prop :=
  ∀ {P : MvPolynomial (Fin 8) K} {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K},
    Irreducible P → PolyMA P → P.vars = Finset.univ → GenericAgree (evalP P) →
    BilinWit face12LoMap face12HiMap P N0 D0 K0 aM bM cM dM →
    ∃ H : Fin 2 → Fin 2 → RatF (Fin 11) K, (∀ i j, pderivFrac 10 (H i j) = 0) ∧
      (∃ a b, H a b ≠ 0) ∧
      ∀ i j k l, aeval (o1Pt P) (cocB aM bM cM dM i j) * H k l =
        aeval (o1Pt P) (cocB aM bM cM dM k l) * H i j

/-! ## §1. The generic point -/

private lemma o1Emb_injective : Injective o1Emb := by decide

/-- A six-variable polynomial vanishing at `o1Pt` is zero. -/
theorem eq_zero_of_aeval_o1Pt [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {F : MvPolynomial (Fin 6) K}
    (hF : aeval (o1Pt P) F = 0) : F = 0 := by
  have h1 : aeval (cubeRestrict P 2) (rename o1Emb F) = 0 := by
    rw [aeval_rename]; exact hF
  have hdvd := dvd_of_aeval_cubeRestrict_zero_any hirr hMA hvars hGA 2 h1
  have h0 : (0 : Fin 8) ∉ (rename o1Emb F).vars := fun h ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename o1Emb F h)
    revert hi; fin_cases i <;> decide
  have hR : rename o1Emb F = 0 := by
    by_contra hne
    obtain ⟨g, hg⟩ := hdvd
    have hP0 : P ≠ 0 := hirr.ne_zero
    have hg0 : g ≠ 0 := fun h ↦ hne (by rw [hg, h, mul_zero])
    have hd := congrArg (degreeOf 0) hg
    rw [degreeOf_mul_eq_add hP0 hg0] at hd
    have hP : P.degreeOf 0 ≠ 0 :=
      mem_vars_iff_degreeOf_ne_zero.mp (hvars ▸ Finset.mem_univ _)
    have hR0 : (rename o1Emb F).degreeOf 0 = 0 := by
      by_contra h; exact h0 (mem_vars_iff_degreeOf_ne_zero.mpr h)
    omega
  exact rename_injective o1Emb o1Emb_injective (hR.trans (map_zero _).symm)

/-! ## §2. The derivative along `x₃₄` -/

/-- `δ = ∂x₁₃₄/∂x₃₄`. -/
private def o1Del (P : MvPolynomial (Fin 8) K) : RatF (Fin 11) K := pderivFrac 10 (cubeRestrict P 2 7)

private lemma pd10_o1Pt (P : MvPolynomial (Fin 8) K) :
    pderivFrac 10 (o1Pt P 0) = 0 ∧ pderivFrac 10 (o1Pt P 1) = 0 ∧ pderivFrac 10 (o1Pt P 2) = 0 ∧
      pderivFrac 10 (o1Pt P 3) = 0 ∧ pderivFrac 10 (o1Pt P 4) = 1 ∧
      pderivFrac 10 (o1Pt P 5) = o1Del P := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
    simp [o1Pt, o1Emb, cubeRestrict, cubeVertex, solCoord, pderivFrac_X]

/-- Chain rule at the generic point. -/
private lemma pd10_aeval_o1Pt (P : MvPolynomial (Fin 8) K) (F : MvPolynomial (Fin 6) K) :
    pderivFrac 10 (aeval (o1Pt P) F) =
      aeval (o1Pt P) (pderiv 4 F) + aeval (o1Pt P) (pderiv 5 F) * o1Del P := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := pd10_o1Pt P
  rw [pderivFrac_aeval, Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]
  ring

/-- The cube `134` equation along `x₃₄` and the slope relation: `δ · W₃(p) = -W₂(p)` at `o1Pt`. -/
private lemma o1Del_mul [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K}
    (hB : BilinWit face12LoMap face12HiMap P N0 D0 K0 aM bM cM dM) :
    o1Del P * aeval (o1Pt P) (rename cocWp (e2W3 N0 D0)) =
      -aeval (o1Pt P) (rename cocWp (e2W2 N0 D0)) := by
  -- the cube equation, differentiated along `x₃₄`
  have hcube : gradP P 2 6 + gradP P 2 7 * o1Del P = 0 := by
    have h := congrArg (pderivFrac 10) (aeval_cubeRestrict_eq_zero hMA hGA 2)
    rw [pderivFrac_aeval, pderivFrac_zero, Fin.sum_univ_eight] at h
    have e : ∀ s : Fin 8, s ≠ 6 → s ≠ 7 → pderivFrac 10 (cubeRestrict P 2 s) = 0 := by
      intro s h6 h7
      fin_cases s <;> simp_all [cubeRestrict, cubeVertex, solCoord, pderivFrac_X]
    have e6 : pderivFrac 10 (cubeRestrict P 2 6) = 1 := by
      simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_X]
    rw [e 0 (by decide) (by decide), e 1 (by decide) (by decide), e 2 (by decide) (by decide),
      e 3 (by decide) (by decide), e 4 (by decide) (by decide), e 5 (by decide) (by decide), e6] at h
    simp only [gradP, o1Del]
    linear_combination h
  -- the slope relation on cube `134`
  have hK0 : rename (bilinMid face12LoMap face12HiMap) K0 ≠ 0 := fun h ↦
    hB.hK0 (rename_injective _ (by decide) (h.trans (map_zero _).symm))
  have hsl := bilin_slope_hi (lo := face12LoMap) (hi := face12HiMap) (by decide) (by decide)
    hK0 hB.rep
  have hev := congrArg (aeval (cubeRestrict P 2)) hsl
  rw [map_mul (aeval (cubeRestrict P 2)) P, aeval_cubeRestrict_eq_zero hMA hGA 2, zero_mul,
    map_sub, map_mul, map_mul, aeval_rename, aeval_rename] at hev
  have hcomp : cubeRestrict P 2 ∘ face12HiMap = o1Pt P ∘ cocWp := by
    funext i; fin_cases i <;> rfl
  rw [hcomp, ← aeval_rename, ← aeval_rename] at hev
  have h67 : (face12HiMap 2 : Fin 8) = 6 ∧ (face12HiMap 3 : Fin 8) = 7 := ⟨rfl, rfl⟩
  rw [h67.1, h67.2] at hev
  have hg7 : gradP P 2 7 ≠ 0 := gradP_ne_zero hirr hMA hvars hGA 2 7
  change gradP P 2 6 * aeval (o1Pt P) (rename cocWp (e2W3 N0 D0)) -
    gradP P 2 7 * aeval (o1Pt P) (rename cocWp (e2W2 N0 D0)) = 0 at hev
  have : gradP P 2 7 * (o1Del P * aeval (o1Pt P) (rename cocWp (e2W3 N0 D0)) +
      aeval (o1Pt P) (rename cocWp (e2W2 N0 D0))) = 0 := by
    linear_combination (aeval (o1Pt P) (rename cocWp (e2W3 N0 D0))) * hcube - hev
  have := (mul_eq_zero.mp this).resolve_left hg7
  linear_combination this

/-! ## §3. From Lemma 6.3 to the Wronskian identities -/

private lemma aeval_wr6 (g : Fin 6 → RatF (Fin 11) K) (u : Fin 6) (f h : MvPolynomial (Fin 6) K) :
    aeval g (wr6 u f h) = aeval g (pderiv u f) * aeval g h - aeval g f * aeval g (pderiv u h) := by
  simp [wr6, map_sub, map_mul]

/-- **Lemma 6.3 gives the `p`-half of the Wronskian identities** (orbit 1). -/
theorem cocycleWronskP_of_lemma63 [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K}
    (hB : BilinWit face12LoMap face12HiMap P N0 D0 K0 aM bM cM dM)
    {H : Fin 2 → Fin 2 → RatF (Fin 11) K} (hH : ∀ i j, pderivFrac 10 (H i j) = 0)
    (hH0 : ∃ a b, H a b ≠ 0)
    (hrat : ∀ i j k l, aeval (o1Pt P) (cocB aM bM cM dM i j) * H k l =
      aeval (o1Pt P) (cocB aM bM cM dM k l) * H i j) :
    CocycleWronskP N0 D0 aM bM cM dM := by
  intro i j k l
  apply eq_zero_of_aeval_o1Pt hirr hMA hvars hGA
  obtain ⟨a, b, hab⟩ := hH0
  set B := cocB aM bM cM dM
  set lam := aeval (o1Pt P) (B a b) / H a b
  have hb : ∀ i j, aeval (o1Pt P) (B i j) = lam * H i j := fun i j ↦ by
    have := hrat i j a b
    simp only [lam]; field_simp; linear_combination this
  -- `D(b_ij) b_kl - b_ij D(b_kl) = 0`
  have hD : pderivFrac 10 (aeval (o1Pt P) (B i j)) * aeval (o1Pt P) (B k l) -
      aeval (o1Pt P) (B i j) * pderivFrac 10 (aeval (o1Pt P) (B k l)) = 0 := by
    rw [hb i j, hb k l, pderivFrac_mul, pderivFrac_mul, hH i j, hH k l]; ring
  rw [pd10_aeval_o1Pt, pd10_aeval_o1Pt] at hD
  have hdel := o1Del_mul hirr hMA hvars hGA hB
  rw [map_sub, map_mul, map_mul, aeval_wr6, aeval_wr6]
  linear_combination (aeval (o1Pt P) (rename cocWp (e2W3 N0 D0))) * hD -
    (aeval (o1Pt P) (pderiv 5 (B i j)) * aeval (o1Pt P) (B k l) - aeval (o1Pt P) (B i j) * aeval (o1Pt P) (pderiv 5 (B k l))) * hdel

/-- **`E2Orbit1Wronsk` from Lemma 6.3.** -/
theorem e2Orbit1Wronsk_of_lemma63 [IsAlgClosed K] [CharZero K] (h : E2Orbit1Lemma63 K) :
    E2Orbit1Wronsk K := by
  intro P N0 D0 K0 aM bM cM dM hirr hMA hvars hGA hB
  have : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨H, hH, hH0, hrat⟩ := h hirr hMA hvars hGA hB
  exact cocycleWronskP_of_lemma63 hirr hMA hvars hGA hB hH hH0 hrat

end

end IntegrableSystems.CubeType.O2DirectPhase3
