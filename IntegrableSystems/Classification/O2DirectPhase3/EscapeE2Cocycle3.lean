/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2Wronsk

/-!
# O2 Direct-Proof Phase 3 — orbit 3: the Wronskian identities from the cocycle (lane P4)

`docs/conjectures/o2-direct-phase3.md` §6.4 and §6.8 step 3, for orbit 3
(`lo = (0,1,3,5)`, `hi = (2,4,6,7)`).

The generic point of the six-variable setting is `(x₃, x₁₃, x₂, x₁₂, x₂₃, x₁₂₃)`, the slots
`(3, 5, 2, 4, 6, 7)` of cube `123` (`o3Pt`).  The cocycle Lemma 6.3 says that `B°` at this point is
projectively equal to a matrix `H` free of `x₂₃` (`E2Orbit3Lemma63`, exact named Prop).  Proved
here: this gives `CocycleWronskP` (`cocycleWronskP_of_lemma63_o3`), because

* along `x₂₃`, `x₁₂₃` moves with slope `∂x₁₂₃/∂x₂₃ = -g₆/g₇ = -W₂/W₃` (cube `123` and the slope
  relation `bilin_slope_hi`), so the ratios of entries of `B°(o3Pt)` are killed by
  `W₃(p) ∂_u - W₂(p) ∂_v` at the point;
* a polynomial in the six variables that vanishes at `o3Pt` is zero (cube `123` is a generic point
  of `{P = 0}` and the polynomial is free of the slot `x`).

Hence `E2Orbit3Wronsk K` follows from `E2Orbit3Lemma63 K`.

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

/-- Slots `(x₃, x₁₃, x₄, x₁₄, x₂₃, x₁₂₃)` of cube `123` (cube index `2`). -/
def o3Emb : Fin 6 → Fin 8 := ![3, 5, 2, 4, 6, 7]

/-- The orbit-1 generic point `(q; p; u, v) = (x₃, x₁₃; x₄, x₁₄; x₂₃, x₁₂₃)`. -/
def o3Pt (P : MvPolynomial (Fin 8) K) : Fin 6 → RatF (Fin 11) K :=
  fun i ↦ cubeRestrict P 0 (o3Emb i)

/-- **Lemma 6.3 for orbit 3 (open).** `B°(e₃, e₂; e₂₃)` is projectively equal to a matrix `H`
free of `x₂₃` (in the paper, `H ∝ g(e; e₃)⁻¹ g(e; e₂)`). -/
def E2Orbit3Lemma63 (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] : Prop :=
  ∀ {P : MvPolynomial (Fin 8) K} {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K},
    Irreducible P → PolyMA P → P.vars = Finset.univ → GenericAgree (evalP P) →
    BilinWit face13LoMap face13HiMap P N0 D0 K0 aM bM cM dM →
    ∃ H : Fin 2 → Fin 2 → RatF (Fin 11) K, (∀ i j, pderivFrac 8 (H i j) = 0) ∧
      (∃ a b, H a b ≠ 0) ∧
      ∀ i j k l, aeval (o3Pt P) (cocB aM bM cM dM i j) * H k l =
        aeval (o3Pt P) (cocB aM bM cM dM k l) * H i j

/-! ## §1. The generic point -/

private lemma o3Emb_injective : Injective o3Emb := by decide

/-- A six-variable polynomial vanishing at `o3Pt` is zero. -/
theorem eq_zero_of_aeval_o3Pt [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {F : MvPolynomial (Fin 6) K}
    (hF : aeval (o3Pt P) F = 0) : F = 0 := by
  have h1 : aeval (cubeRestrict P 0) (rename o3Emb F) = 0 := by
    rw [aeval_rename]; exact hF
  have hdvd := dvd_of_aeval_cubeRestrict_zero_any hirr hMA hvars hGA 0 h1
  have h0 : (0 : Fin 8) ∉ (rename o3Emb F).vars := fun h ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename o3Emb F h)
    revert hi; fin_cases i <;> decide
  have hR : rename o3Emb F = 0 := by
    by_contra hne
    obtain ⟨g, hg⟩ := hdvd
    have hP0 : P ≠ 0 := hirr.ne_zero
    have hg0 : g ≠ 0 := fun h ↦ hne (by rw [hg, h, mul_zero])
    have hd := congrArg (degreeOf 0) hg
    rw [degreeOf_mul_eq_add hP0 hg0] at hd
    have hP : P.degreeOf 0 ≠ 0 :=
      mem_vars_iff_degreeOf_ne_zero.mp (hvars ▸ Finset.mem_univ _)
    have hR0 : (rename o3Emb F).degreeOf 0 = 0 := by
      by_contra h; exact h0 (mem_vars_iff_degreeOf_ne_zero.mpr h)
    omega
  exact rename_injective o3Emb o3Emb_injective (hR.trans (map_zero _).symm)

/-! ## §2. The derivative along `x₂₃` -/

/-- `δ = ∂x₁₂₃/∂x₂₃`. -/
private def o3Del (P : MvPolynomial (Fin 8) K) : RatF (Fin 11) K := pderivFrac 8 (cubeRestrict P 0 7)

private lemma pd8_o3Pt (P : MvPolynomial (Fin 8) K) :
    pderivFrac 8 (o3Pt P 0) = 0 ∧ pderivFrac 8 (o3Pt P 1) = 0 ∧ pderivFrac 8 (o3Pt P 2) = 0 ∧
      pderivFrac 8 (o3Pt P 3) = 0 ∧ pderivFrac 8 (o3Pt P 4) = 1 ∧
      pderivFrac 8 (o3Pt P 5) = o3Del P := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
    simp [o3Pt, o3Emb, cubeRestrict, cubeVertex, solCoord, pderivFrac_X]

/-- Chain rule at the generic point. -/
private lemma pd8_aeval_o3Pt (P : MvPolynomial (Fin 8) K) (F : MvPolynomial (Fin 6) K) :
    pderivFrac 8 (aeval (o3Pt P) F) =
      aeval (o3Pt P) (pderiv 4 F) + aeval (o3Pt P) (pderiv 5 F) * o3Del P := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := pd8_o3Pt P
  rw [pderivFrac_aeval, Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]
  ring

/-- The cube `123` equation along `x₂₃` and the slope relation: `δ · W₃(p) = -W₂(p)` at `o3Pt`. -/
private lemma o3Del_mul [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K}
    (hB : BilinWit face13LoMap face13HiMap P N0 D0 K0 aM bM cM dM) :
    o3Del P * aeval (o3Pt P) (rename cocWp (e2W3 N0 D0)) =
      -aeval (o3Pt P) (rename cocWp (e2W2 N0 D0)) := by
  -- the cube equation, differentiated along `x₂₃`
  have hcube : gradP P 0 6 + gradP P 0 7 * o3Del P = 0 := by
    have h := congrArg (pderivFrac 8) (aeval_cubeRestrict_eq_zero hMA hGA 0)
    rw [pderivFrac_aeval, pderivFrac_zero, Fin.sum_univ_eight] at h
    have e : ∀ s : Fin 8, s ≠ 6 → s ≠ 7 → pderivFrac 8 (cubeRestrict P 0 s) = 0 := by
      intro s h6 h7
      fin_cases s <;> simp_all [cubeRestrict, cubeVertex, solCoord, pderivFrac_X]
    have e6 : pderivFrac 8 (cubeRestrict P 0 6) = 1 := by
      simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_X]
    rw [e 0 (by decide) (by decide), e 1 (by decide) (by decide), e 2 (by decide) (by decide),
      e 3 (by decide) (by decide), e 4 (by decide) (by decide), e 5 (by decide) (by decide), e6] at h
    simp only [gradP, o3Del]
    linear_combination h
  -- the slope relation on cube `123`
  have hK0 : rename (bilinMid face13LoMap face13HiMap) K0 ≠ 0 := fun h ↦
    hB.hK0 (rename_injective _ (by decide) (h.trans (map_zero _).symm))
  have hsl := bilin_slope_hi (lo := face13LoMap) (hi := face13HiMap) (by decide) (by decide)
    hK0 hB.rep
  have hev := congrArg (aeval (cubeRestrict P 0)) hsl
  rw [map_mul (aeval (cubeRestrict P 0)) P, aeval_cubeRestrict_eq_zero hMA hGA 0, zero_mul,
    map_sub, map_mul, map_mul, aeval_rename, aeval_rename] at hev
  have hcomp : cubeRestrict P 0 ∘ face13HiMap = o3Pt P ∘ cocWp := by
    funext i; fin_cases i <;> rfl
  rw [hcomp, ← aeval_rename, ← aeval_rename] at hev
  have h67 : (face13HiMap 2 : Fin 8) = 6 ∧ (face13HiMap 3 : Fin 8) = 7 := ⟨rfl, rfl⟩
  rw [h67.1, h67.2] at hev
  have hg7 : gradP P 0 7 ≠ 0 := gradP_ne_zero hirr hMA hvars hGA 0 7
  change gradP P 0 6 * aeval (o3Pt P) (rename cocWp (e2W3 N0 D0)) -
    gradP P 0 7 * aeval (o3Pt P) (rename cocWp (e2W2 N0 D0)) = 0 at hev
  have : gradP P 0 7 * (o3Del P * aeval (o3Pt P) (rename cocWp (e2W3 N0 D0)) +
      aeval (o3Pt P) (rename cocWp (e2W2 N0 D0))) = 0 := by
    linear_combination (aeval (o3Pt P) (rename cocWp (e2W3 N0 D0))) * hcube - hev
  have := (mul_eq_zero.mp this).resolve_left hg7
  linear_combination this

/-! ## §3. From Lemma 6.3 to the Wronskian identities -/

private lemma aeval_wr6 (g : Fin 6 → RatF (Fin 11) K) (u : Fin 6) (f h : MvPolynomial (Fin 6) K) :
    aeval g (wr6 u f h) = aeval g (pderiv u f) * aeval g h - aeval g f * aeval g (pderiv u h) := by
  simp [wr6, map_sub, map_mul]

/-- **Lemma 6.3 gives the `p`-half of the Wronskian identities** (orbit 3). -/
theorem cocycleWronskP_of_lemma63_o3 [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K}
    (hB : BilinWit face13LoMap face13HiMap P N0 D0 K0 aM bM cM dM)
    {H : Fin 2 → Fin 2 → RatF (Fin 11) K} (hH : ∀ i j, pderivFrac 8 (H i j) = 0)
    (hH0 : ∃ a b, H a b ≠ 0)
    (hrat : ∀ i j k l, aeval (o3Pt P) (cocB aM bM cM dM i j) * H k l =
      aeval (o3Pt P) (cocB aM bM cM dM k l) * H i j) :
    CocycleWronskP N0 D0 aM bM cM dM := by
  intro i j k l
  apply eq_zero_of_aeval_o3Pt hirr hMA hvars hGA
  obtain ⟨a, b, hab⟩ := hH0
  set B := cocB aM bM cM dM
  set lam := aeval (o3Pt P) (B a b) / H a b
  have hb : ∀ i j, aeval (o3Pt P) (B i j) = lam * H i j := fun i j ↦ by
    have := hrat i j a b
    simp only [lam]; field_simp; linear_combination this
  -- `D(b_ij) b_kl - b_ij D(b_kl) = 0`
  have hD : pderivFrac 8 (aeval (o3Pt P) (B i j)) * aeval (o3Pt P) (B k l) -
      aeval (o3Pt P) (B i j) * pderivFrac 8 (aeval (o3Pt P) (B k l)) = 0 := by
    rw [hb i j, hb k l, pderivFrac_mul, pderivFrac_mul, hH i j, hH k l]; ring
  rw [pd8_aeval_o3Pt, pd8_aeval_o3Pt] at hD
  have hdel := o3Del_mul hirr hMA hvars hGA hB
  rw [map_sub, map_mul, map_mul, aeval_wr6, aeval_wr6]
  linear_combination (aeval (o3Pt P) (rename cocWp (e2W3 N0 D0))) * hD -
    (aeval (o3Pt P) (pderiv 5 (B i j)) * aeval (o3Pt P) (B k l) - aeval (o3Pt P) (B i j) * aeval (o3Pt P) (pderiv 5 (B k l))) * hdel

/-- **`E2Orbit3Wronsk` from Lemma 6.3.** -/
theorem e2Orbit3Wronsk_of_lemma63 [IsAlgClosed K] [CharZero K] (h : E2Orbit3Lemma63 K) :
    E2Orbit3Wronsk K := by
  intro P N0 D0 K0 aM bM cM dM hirr hMA hvars hGA hB
  have : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨H, hH, hH0, hrat⟩ := h hirr hMA hvars hGA hB
  exact cocycleWronskP_of_lemma63_o3 hirr hMA hvars hGA hB hH hH0 hrat

end

end IntegrableSystems.CubeType.O2DirectPhase3
