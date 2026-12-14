module

public import IntegrableSystems.Classification.CubeTypeO2Thm12PairSign

/-!
# Theorem 10 (e): the `G₅` normalisation at the pivots of the class `(1, 1)` (ticket O2F-23)

The stage `M1M1M1S1` normalises the five pivots lower `{0,1}, {0,4}, {1,2}, {1,7}`, upper `{0,7}`
(codes `3, 17, 6, 130, 385`), not those of `PairSign.g5_normalise`.

* `G5PivE`: the five pivot coordinates vanish.
* `g5_normaliseE`: `G₅` solves them when `c₀ ≠ 0`, `c₁ ≠ 0`, `c₁ + c₂ ≠ 0`
  (for `cZe = (−1, 1, 1, 1, −1, −1, −1, 1)` the determinant is `±2`).

Not claimed: any stage fact.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12PairEGauge

open Function Finset MvPolynomial JetCert TropicalCross
open O2MainConditional O2Thm5Segre O2Thm5Cases O2Thm5Family O2Thm5Normal O2Thm5Ident
  O2Thm5Statement O2Thm5KernelBridge O2Thm5SignCase O2Thm5ParamRig O2SepIrr O2PairTower
  O2Thm12Pair O2Thm12 O2Thm12Rigidity O2Thm12PairParam O2Thm12PairGauge O2Thm12PairRig
  O2Thm12PairA O2Thm12PairStage QuarticBinomials O2Thm12PairSign

noncomputable section

variable {K : Type*} [Field K]

/-- The five pivot coordinates of the class `(1, 1)`: lower `{0,1}, {0,4}, {1,2}, {1,7}`,
upper `{0,7}`. -/
def G5PivE (Plo Pup : MvPolynomial (Fin 8) K) : Prop :=
  cf Plo {0, 1} = 0 ∧ cf Plo {0, 4} = 0 ∧ cf Plo {1, 2} = 0 ∧ cf Plo {1, 7} = 0 ∧
    cf Pup {0, 7} = 0

/-- **`G₅` solves the five pivots of the class `(1, 1)`.** -/
theorem g5_normaliseE [Infinite K] {Plo Pup : MvPolynomial (Fin 8) K} (c : Fin 8 → K)
    (hl : PolyMA Plo) (hu : PolyMA Pup)
    (h0l : MvPolynomial.eval (fun _ ↦ (0 : K)) Plo = 0)
    (h0u : MvPolynomial.eval (fun _ ↦ (0 : K)) Pup = 0)
    (gl : ∀ v, grad Plo 0 v = c v) (gu : ∀ v, grad Pup 0 v = c v)
    (hc0 : c 0 ≠ 0) (hc1 : c 1 ≠ 0) (hc12 : c 1 + c 2 ≠ 0) :
    ∃ s : Fin 5 → K,
      G5PivE (cubePull Plo (loLift (mobL s))) (cubePull Pup (upLift (mobL s))) := by
  set v01 := cf Plo {0, 1}
  set v04 := cf Plo {0, 4}
  set v12 := cf Plo {1, 2}
  set v17 := cf Plo {1, 7}
  set u07 := cf Pup {0, 7}
  set s1 := -v12 / (c 1 + c 2) with hs1
  set s0 := -(v01 + s1 * c 0) / c 1 with hs0
  set s2 := -(v04 + s0 * c 4) / c 0 with hs2
  set s3 := -(v17 + s1 * c 7) / c 1 with hs3
  set s4 := -(u07 + s1 * c 7) / c 0 with hs4
  refine ⟨![s0, s1, s2, s3, s4], ?_, ?_, ?_, ?_, ?_⟩
  · rw [cf_lo_mob hl h0l _ (by decide), gl, gl]
    show v01 + s1 * c 0 + s0 * c 1 = 0
    rw [hs0]; field_simp; ring
  · rw [cf_lo_mob hl h0l _ (by decide), gl, gl]
    show v04 + s2 * c 0 + s0 * c 4 = 0
    rw [hs2]; field_simp; ring
  · rw [cf_lo_mob hl h0l _ (by decide), gl, gl]
    show v12 + s1 * c 1 + s1 * c 2 = 0
    rw [hs1]; field_simp; ring
  · rw [cf_lo_mob hl h0l _ (by decide), gl, gl]
    show v17 + s3 * c 1 + s1 * c 7 = 0
    rw [hs3]; field_simp; ring
  · rw [cf_up_mob hu h0u _ (by decide), gu, gu]
    show u07 + s4 * c 0 + s1 * c 7 = 0
    rw [hs4]; field_simp; ring

/-- **Pair rigidity with agreement up to size `4`** (`PairSign.pair_rig` with `n₀ = 4`): used when the
degree-`4` part of the candidate is `0`. -/
theorem pair_rig4 [Infinite K] (hHi : PairKerHi (K := K)) {Plo Pup R Ru : MvPolynomial (Fin 8) K}
    {p q : K} (hN : PairNormN Plo Pup p q) (hR : PairNormN R Ru p q)
    (hag : ∀ T : Finset (Fin 8), T.card ≤ 4 → cf Plo T = cf R T ∧ cf Pup T = cf Ru T) :
    Plo = R ∧ Pup = Ru := by
  have hpq : p * q ≠ 0 := mul_ne_zero hN.2.2.2.2.2.2.1 hN.2.2.2.2.2.2.2.1
  set θ := thetaPQ p q
  have hθ : θ 256 = p ∧ θ 257 = q := by simp [θ, thetaPQ]
  have hgC : ∀ P : MvPolynomial (Fin 8) K, grad P 0 = segreVec p q 1 →
      ∀ v, grad P 0 v = FPoly.eval (segre2F v) θ := fun P h v ↦ by rw [h, eval_segre2F]
  have hgl := hgC _ hR.2.2.2.2.1
  have hgu := hgC _ hR.2.2.2.2.2.1
  have hk : ∀ k, 4 < k → k ≤ 8 → PairKernelZero R Ru k := by
    intro k hk4 hk8
    obtain ⟨piv, hpm, hk⟩ := hHi θ k (by omega) hk8 (by rw [hθ.1, hθ.2]; exact hpq) R Ru hgl hgu
    obtain rfl : piv = [] := by simpa using hpm
    exact pairKernelZero_of_pairKernelPiv hk
  exact pair_eq_of_agree hN.1 hN.2.1 hR.1 hR.2.1 hN.2.2.2.2.2.2.2.2 hR.2.2.2.2.2.2.2.2
    (n₀ := 4) (by norm_num) (hcomp_eq_of_cf hN.1 hR.1 fun T hT ↦ (hag T hT).1)
    (hcomp_eq_of_cf hN.2.1 hR.2.1 fun T hT ↦ (hag T hT).2) hk

end

end IntegrableSystems.CubeType.O2Thm12PairEGauge
