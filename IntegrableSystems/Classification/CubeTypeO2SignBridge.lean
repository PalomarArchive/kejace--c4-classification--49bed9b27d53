module

public import IntegrableSystems.Classification.CubeTypeO2SignDirect
import IntegrableSystems.Classification.CubeTypeO2Thm12PairSign
import IntegrableSystems.Classification.CubeTypeO2Thm12PairLevel
import IntegrableSystems.Classification.CubeTypeO2Thm12PairEGauge
import IntegrableSystems.Classification.CubeTypeO2CandidateAgree
import IntegrableSystems.Classification.CubeTypeO2Thm12PairEIdent
import Mathlib.Tactic

/-!
# The sign-kernel Taylor bridge

`SignKernelSpan` contains only the two homogeneous linear spanning assertions.
The nonlinear tests below use `pairJet` in the truncated dilation parameter.
Sparse point evaluations eliminate the nonlinear obstructions. The D quadratic
row uses an eight-point homogeneous cubature; the other tests use one point
each. Shared dilated families and checked intermediate face values bound the
independent kernels’ working memory.
Frame gauges, candidate matching, and high-degree rigidity then classify C, D, E.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2SignBridge

open MvPolynomial
open O2MainConditional O2Thm5Normal O2Thm12Rigidity O2PairTower
open O2Thm5Segre O2Thm5Tower O2Thm5Ident O2Thm12PairLevel O2Thm12PairSign
open O2Thm12 O2Thm12Pair O2Thm12PairGauge O2Thm12PairA O2SepIrr O2Thm5Statement
open O2Thm5Family O2Thm12PairRig
open O2Thm5KernelBridge
open O2Thm5Cases O2Thm5SignCase O2Thm5ParamRig QuarticBinomials

noncomputable section

variable {K : Type*} [Field K]

/-- The bit mask of a support in the eight local slots. -/
def supportMask (T : Finset (Fin 8)) : ℕ := ∑ v ∈ T, 2 ^ v.val

/-- Pair coefficient with the stored basis convention: upper offset `256`. -/
def pairCoeff (Qlo Qup : MvPolynomial (Fin 8) K) (m : ℕ) : K :=
  if m < 256 then cf Qlo (O2Thm5KernelBridge.decodeSet m)
  else cf Qup (O2Thm5KernelBridge.decodeSet (m - 256))

/-- Interpret an integral stored pair vector as a multiaffine polynomial. -/
def basisPolynomial (F : O2SignDirect.PairForm) (upper : Bool) :
    MvPolynomial (Fin 8) K :=
  Multiaffine.polynomial fun T ↦
    (O2SignDirect.pairCoefficient F (supportMask T + if upper then 256 else 0) : K)

/-- Basis selected by homogeneous degree; the interface only uses degrees 2 and 3. -/
def kernelBasis (s : O2SignDirect.SignFrame) (k : ℕ) : List O2SignDirect.PairForm :=
  if k = 2 then O2SignDirect.quadraticBasis s else O2SignDirect.cubicBasis s

/-- Free coordinates, in the same order as `kernelBasis`. -/
def kernelFree (s : O2SignDirect.SignFrame) (k : ℕ) : List ℕ :=
  if k = 2 then O2SignDirect.quadraticFree s else O2SignDirect.cubicFree s

/-- Reconstruct one side from the pair's own designated free coordinates. -/
def kernelExpansion (s : O2SignDirect.SignFrame) (k : ℕ)
    (Qlo Qup : MvPolynomial (Fin 8) K) (upper : Bool) : MvPolynomial (Fin 8) K :=
  ((List.range (kernelBasis s k).length).map fun i ↦ C (pairCoeff Qlo Qup ((kernelFree s k).getD i 0)) *
      basisPolynomial ((kernelBasis s k).getD i []) upper).sum

/-- The common first jet in the stored sign frame. -/
def frameLinear (s : O2SignDirect.SignFrame) : MvPolynomial (Fin 8) K :=
  O2Thm5Ident.linP fun v ↦ (O2SignDirect.signs s).getD v.val 0

/-- The pair linear kernel, expressed with the existing semantic operator `DL2`. -/
def InLinearKernel (s : O2SignDirect.SignFrame)
    (Qlo Qup : MvPolynomial (Fin 8) K) : Prop :=
  ∀ j m, DL2 (frameLinear s) (frameLinear s) Qlo Qup j m = 0

/-- All five stored quadratic gauge coordinates vanish. -/
def GaugeZeros (s : O2SignDirect.SignFrame)
    (Qlo Qup : MvPolynomial (Fin 8) K) : Prop :=
  ∀ m ∈ O2SignDirect.gaugeMasks s, pairCoeff Qlo Qup m = 0

/-- Clean linear-algebra input for the sign classification.

For each frame and degree 2 or 3, every homogeneous multiaffine kernel pair
is its stored basis expansion, weighted by its own free coordinates. Only
degree 2 requires the five gauge zeros. The kernel is the semantic `DL2`
kernel; the upper coefficient offset in the basis and gauges is `256`.
-/
structure SignKernelSpan (K : Type*) [Field K] : Prop where
  span : ∀ (s : O2SignDirect.SignFrame) (k : ℕ), k = 2 ∨ k = 3 →
    ∀ Qlo Qup : MvPolynomial (Fin 8) K,
      Qlo.IsHomogeneous k → Qup.IsHomogeneous k → PolyMA Qlo → PolyMA Qup →
      InLinearKernel s Qlo Qup → (k = 2 → GaugeZeros s Qlo Qup) →
      Qlo = kernelExpansion s k Qlo Qup false ∧
        Qup = kernelExpansion s k Qlo Qup true

/-- Use the spanning input in degree 2, with its five gauge conditions. -/
theorem quadratic_span (hK : SignKernelSpan K) (s : O2SignDirect.SignFrame)
    {Qlo Qup : MvPolynomial (Fin 8) K}
    (hl : Qlo.IsHomogeneous 2) (hu : Qup.IsHomogeneous 2)
    (hml : PolyMA Qlo) (hmu : PolyMA Qup)
    (hk : InLinearKernel s Qlo Qup) (hg : GaugeZeros s Qlo Qup) :
    Qlo = kernelExpansion s 2 Qlo Qup false ∧
      Qup = kernelExpansion s 2 Qlo Qup true :=
  hK.span s 2 (Or.inl rfl) Qlo Qup hl hu hml hmu hk (fun _ ↦ hg)

/-- Cubic spanning requires no gauge condition. -/
theorem cubic_span (hK : SignKernelSpan K) (s : O2SignDirect.SignFrame)
    {Qlo Qup : MvPolynomial (Fin 8) K}
    (hl : Qlo.IsHomogeneous 3) (hu : Qup.IsHomogeneous 3)
    (hml : PolyMA Qlo) (hmu : PolyMA Qup)
    (hk : InLinearKernel s Qlo Qup) :
    Qlo = kernelExpansion s 3 Qlo Qup false ∧
      Qup = kernelExpansion s 3 Qlo Qup true :=
  hK.span s 3 (Or.inr rfl) Qlo Qup hl hu hml hmu hk (by omega)

/-- The two C frames have zero gauged quadratic kernel. -/
theorem c_quadratic_eq_zero (hK : SignKernelSpan K) (s : O2SignDirect.SignFrame)
    (hs : s = .cPlus ∨ s = .cMinus)
    {Qlo Qup : MvPolynomial (Fin 8) K}
    (hl : Qlo.IsHomogeneous 2) (hu : Qup.IsHomogeneous 2)
    (hml : PolyMA Qlo) (hmu : PolyMA Qup)
    (hk : InLinearKernel s Qlo Qup) (hg : GaugeZeros s Qlo Qup) :
    Qlo = 0 ∧ Qup = 0 := by
  have h := quadratic_span hK s hl hu hml hmu hk hg
  rcases hs with rfl | rfl <;>
    simpa [kernelExpansion, kernelBasis, O2SignDirect.quadraticBasis] using h

/-- Agreement through degree `n` puts the next difference in the pair kernel.

This uses the existing Taylor coefficient theorem for the cleared pair tower.
It does not identify the nonlinear remainder with the sparse obstruction `B`.
-/
theorem next_difference_kernel [Infinite K]
    {Plo Pup Rlo Rup : MvPolynomial (Fin 8) K} {n : ℕ}
    (hn : 1 ≤ n) (hP : PairTower Plo Pup) (hR : PairTower Rlo Rup)
    (hl : ∀ k ≤ n, homogeneousComponent k Plo = homogeneousComponent k Rlo)
    (hu : ∀ k ≤ n, homogeneousComponent k Pup = homogeneousComponent k Rup) :
    ∀ j m, DL2 Rlo Rup
      (homogeneousComponent (n + 1) Plo - homogeneousComponent (n + 1) Rlo)
      (homogeneousComponent (n + 1) Pup - homogeneousComponent (n + 1) Rup) j m = 0 := by
  intro j m
  have h := jet_sub_eq_DL2 hn hl hu j m
  rw [hP j, hR j] at h
  simpa using h.symm


/-- The semantic pair operator depends only on the two first jets. -/
theorem DL2_congr_first [Infinite K]
    {Plo Pup Rlo Rup Qlo Qup : MvPolynomial (Fin 8) K}
    (hl : homogeneousComponent 1 Plo = homogeneousComponent 1 Rlo)
    (hu : homogeneousComponent 1 Pup = homogeneousComponent 1 Rup) (j m) :
    DL2 Plo Pup Qlo Qup j m = DL2 Rlo Rup Qlo Qup j m := by
  have ht : ∀ {P R : MvPolynomial (Fin 8) K},
      homogeneousComponent 1 P = homogeneousComponent 1 R →
      ∀ Q, dTab P Q = dTab R Q := by
    intro P R h Q
    funext S
    simp only [dTab, ← Polynomial.coeff_zero_eq_eval_zero, coeff_vTab_zero]
    rw [h]
  rw [DL2, DL2, ht hl, ht hu]

/-- A support coefficient of a homogeneous component. -/
theorem cf_component (P : MvPolynomial (Fin 8) K) (k : ℕ) (T : Finset (Fin 8)) :
    cf (homogeneousComponent k P) T = if T.card = k then cf P T else 0 := by
  have hd : (Multiaffine.squarefreeExponent T).degree = T.card := by
    simp [Finsupp.degree_eq_sum, Multiaffine.squarefreeExponent_apply]
  simp [cf, coeff_homogeneousComponent, hd]

/-- Equal constant terms and gradients give agreement through degree one. -/
private theorem agree_one [Infinite K] {cZ : Fin 8 → ℤ}
    {Plo Pup Rlo Rup : MvPolynomial (Fin 8) K}
    (hP : StageData cZ Plo Pup) (hR : StageData cZ Rlo Rup) :
    (∀ k ≤ 1, homogeneousComponent k Plo = homogeneousComponent k Rlo) ∧
      (∀ k ≤ 1, homogeneousComponent k Pup = homogeneousComponent k Rup) := by
  have h : ∀ {P R : MvPolynomial (Fin 8) K}, PolyMA P → PolyMA R →
      MvPolynomial.eval (fun _ ↦ 0) P = 0 → MvPolynomial.eval (fun _ ↦ 0) R = 0 →
      (∀ v, grad P 0 v = grad R 0 v) →
      ∀ k ≤ 1, homogeneousComponent k P = homogeneousComponent k R := by
    intro P R hm hn h0 h1 hg
    apply hcomp_eq_of_cf hm hn
    intro T hT
    interval_cases hc : T.card
    · obtain rfl := Finset.card_eq_zero.mp hc
      rw [cf_empty_of_zero hm h0, cf_empty_of_zero hn h1]
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
      simpa only [grad_zero_eq_coeff, cf] using hg v
  exact ⟨h hP.hl hR.hl hP.h0l hR.h0l (fun v ↦ (hP.hgl v).trans (hR.hgl v).symm),
    h hP.hu hR.hu hP.h0u hR.h0u (fun v ↦ (hP.hgu v).trans (hR.hgu v).symm)⟩


/-- Sign gradient, viewed as a function on the eight slots. -/
def frameSigns (s : O2SignDirect.SignFrame) (v : Fin 8) : ℤ :=
  (O2SignDirect.signs s).getD v.val 0
private theorem frame_odd_agree [Infinite K] [CharZero K]
    (s : O2SignDirect.SignFrame) (σ : K) : GenericAgree (evalP (oddP (frameSigns s) σ)) := by
  cases s
  · exact O2CandidateAgree.genericAgree_oddP' (i := 22) (by decide) (by decide)
      (p := -1) (q := 1) (r := 1) (by norm_num) (by norm_num) (by norm_num) (by decide) σ
  · exact O2CandidateAgree.genericAgree_oddP' (i := 9) (by decide) (by decide)
      (p := -1) (q := -1) (r := 1) (by norm_num) (by norm_num) (by norm_num) (by decide) σ
  · exact O2CandidateAgree.genericAgree_oddP' (i := 7) (by decide) (by decide)
      (p := -1) (q := 1) (r := -1) (by norm_num) (by norm_num) (by norm_num) (by decide) σ
  · exact O2CandidateAgree.genericAgree_oddP' (i := 15) (by decide) (by decide)
      (p := -1) (q := -1) (r := -1) (by norm_num) (by norm_num) (by norm_num) (by decide) σ
private theorem odd_stage [IsAlgClosed K] [CharZero K]
    (s : O2SignDirect.SignFrame) (σ : K) :
    StageData (frameSigns s) (oddP (frameSigns s) σ) (oddP (frameSigns s) σ) :=
  ⟨polyMA_oddP _ _, polyMA_oddP _ _, eval_zero_oddP _ _, eval_zero_oddP _ _,
    fun v ↦ by rw [grad_oddP], fun v ↦ by rw [grad_oddP],
    pairTower_diag (polyMA_oddP _ _) (frame_odd_agree s σ) (eval_zero_oddP _ _)⟩
private theorem linear_stage [IsAlgClosed K] [CharZero K]
    (s : O2SignDirect.SignFrame) :
    StageData (frameSigns s) (frameLinear s : MvPolynomial (Fin 8) K) (frameLinear s) := by
  have h := odd_stage s (0 : K)
  unfold frameLinear
  unfold frameSigns at h ⊢
  simpa only [oddP_zero] using h

/-- Every sign-frame linear rule is homogeneous of degree one. -/
theorem frameLinear_homogeneous (s : O2SignDirect.SignFrame) :
    (frameLinear s : MvPolynomial (Fin 8) K).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro v _
  exact isHomogeneous_C_mul_X _ _
private theorem component_linear (s : O2SignDirect.SignFrame) (k : ℕ) :
    homogeneousComponent k (frameLinear s : MvPolynomial (Fin 8) K) =
      if k = 1 then frameLinear s else 0 := by
  exact homogeneousComponent_of_mem (frameLinear_homogeneous s)
private theorem quadratic_jet_kernel [IsAlgClosed K] [CharZero K]
    {s : O2SignDirect.SignFrame} {Plo Pup : MvPolynomial (Fin 8) K}
    (hP : StageData (frameSigns s) Plo Pup) :
    InLinearKernel s (homogeneousComponent 2 Plo) (homogeneousComponent 2 Pup) := by
  have hL := linear_stage (K := K) s
  have hag := agree_one hP hL
  intro j m
  have h := next_difference_kernel (n := 1) le_rfl hP.hT hL.hT hag.1 hag.2 j m
  simpa only [component_linear, show (2 : ℕ) ≠ 1 from by decide, ite_false, sub_zero] using h
private theorem cubic_difference_span [IsAlgClosed K] [CharZero K]
    (hK : SignKernelSpan K) {s : O2SignDirect.SignFrame}
    {Plo Pup Rlo Rup : MvPolynomial (Fin 8) K}
    (hP : StageData (frameSigns s) Plo Pup) (hR : StageData (frameSigns s) Rlo Rup)
    (hl : ∀ k ≤ 2, homogeneousComponent k Plo = homogeneousComponent k Rlo)
    (hu : ∀ k ≤ 2, homogeneousComponent k Pup = homogeneousComponent k Rup) :
    let Qlo := homogeneousComponent 3 Plo - homogeneousComponent 3 Rlo
    let Qup := homogeneousComponent 3 Pup - homogeneousComponent 3 Rup
    Qlo = kernelExpansion s 3 Qlo Qup false ∧ Qup = kernelExpansion s 3 Qlo Qup true := by
  apply cubic_span hK s
    ((homogeneousComponent_isHomogeneous _ _).sub (homogeneousComponent_isHomogeneous _ _))
    ((homogeneousComponent_isHomogeneous _ _).sub (homogeneousComponent_isHomogeneous _ _))
    (polyMA_sub (polyMA_homogeneousComponent hP.hl _) (polyMA_homogeneousComponent hR.hl _))
    (polyMA_sub (polyMA_homogeneousComponent hP.hu _) (polyMA_homogeneousComponent hR.hu _))
  intro j m
  have hf := agree_one hR (linear_stage (K := K) s)
  rw [← DL2_congr_first (hf.1 1 le_rfl) (hf.2 1 le_rfl)]
  exact next_difference_kernel (n := 2) (by omega) hP.hT hR.hT hl hu j m
private theorem gauge_component {s : O2SignDirect.SignFrame}
    {Plo Pup : MvPolynomial (Fin 8) K} (hg : GaugeZeros s Plo Pup) :
    GaugeZeros s (homogeneousComponent 2 Plo) (homogeneousComponent 2 Pup) := by
  intro m hm
  have h := hg m hm
  unfold pairCoeff at h ⊢
  split_ifs at h ⊢
  all_goals
    rw [cf_component]
    split_ifs
    · exact h
    · rfl
private theorem c_quadratic_jet_zero [IsAlgClosed K] [CharZero K]
    (hK : SignKernelSpan K) {s : O2SignDirect.SignFrame}
    (hs : s = .cPlus ∨ s = .cMinus) {Plo Pup : MvPolynomial (Fin 8) K}
    (hP : StageData (frameSigns s) Plo Pup) (hg : GaugeZeros s Plo Pup) :
    homogeneousComponent 2 Plo = 0 ∧ homogeneousComponent 2 Pup = 0 :=
  c_quadratic_eq_zero hK s hs (homogeneousComponent_isHomogeneous _ _)
    (homogeneousComponent_isHomogeneous _ _) (polyMA_homogeneousComponent hP.hl _)
    (polyMA_homogeneousComponent hP.hu _) (quadratic_jet_kernel hP) (gauge_component hg)

/-- Vanishing free coordinates imply a vanishing stored expansion. -/
theorem kernelExpansion_eq_zero (s : O2SignDirect.SignFrame) (k : ℕ)
    {Qlo Qup : MvPolynomial (Fin 8) K}
    (h : ∀ i < (kernelBasis s k).length, pairCoeff Qlo Qup ((kernelFree s k).getD i 0) = 0) (upper : Bool) :
    kernelExpansion s k Qlo Qup upper = 0 := by
  unfold kernelExpansion
  apply List.sum_eq_zero
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  rw [h i (List.mem_range.mp hi), C_0, zero_mul]
private theorem cubic_matching [IsAlgClosed K] [CharZero K]
    (hK : SignKernelSpan K) {s : O2SignDirect.SignFrame}
    {Plo Pup Rlo Rup : MvPolynomial (Fin 8) K}
    (hP : StageData (frameSigns s) Plo Pup) (hR : StageData (frameSigns s) Rlo Rup)
    (hl : ∀ k ≤ 2, homogeneousComponent k Plo = homogeneousComponent k Rlo)
    (hu : ∀ k ≤ 2, homogeneousComponent k Pup = homogeneousComponent k Rup)
    (hfree : ∀ i < (kernelBasis s 3).length, pairCoeff (homogeneousComponent 3 Plo - homogeneousComponent 3 Rlo)
        (homogeneousComponent 3 Pup - homogeneousComponent 3 Rup) ((kernelFree s 3).getD i 0) = 0) :
    homogeneousComponent 3 Plo = homogeneousComponent 3 Rlo ∧
      homogeneousComponent 3 Pup = homogeneousComponent 3 Rup := by
  have h := cubic_difference_span hK hP hR hl hu
  dsimp only at h
  rw [kernelExpansion_eq_zero s 3 hfree false, kernelExpansion_eq_zero s 3 hfree true] at h
  exact ⟨sub_eq_zero.mp h.1, sub_eq_zero.mp h.2⟩
private theorem decode_3 : decodeSet 3 = ({0, 1} : Finset (Fin 8)) := by decide +kernel
private theorem decode_5 : decodeSet 5 = ({0, 2} : Finset (Fin 8)) := by decide +kernel
private theorem decode_7 : decodeSet 7 = ({0, 1, 2} : Finset (Fin 8)) := by decide +kernel
private theorem decode_9 : decodeSet 9 = ({0, 3} : Finset (Fin 8)) := by decide +kernel
private theorem decode_17 : decodeSet 17 = ({0, 4} : Finset (Fin 8)) := by decide +kernel
private theorem decode_129 : decodeSet 129 = ({0, 7} : Finset (Fin 8)) := by decide +kernel
private theorem c_gauge_plus {Plo Pup : MvPolynomial (Fin 8) K}
    (h : G5Piv 2 Plo Pup) : GaugeZeros .cPlus Plo Pup := by
  simpa [GaugeZeros, O2SignDirect.gaugeMasks, pairCoeff, decode_3, decode_5, decode_17, decode_129, G5Piv] using h
private theorem c_gauge_minus {Plo Pup : MvPolynomial (Fin 8) K}
    (h : G5Piv 3 Plo Pup) : GaugeZeros .cMinus Plo Pup := by
  simpa [GaugeZeros, O2SignDirect.gaugeMasks, pairCoeff, decode_3, decode_9, decode_17, decode_129, G5Piv] using h
private theorem odd_quadratic_zero (s : O2SignDirect.SignFrame) (σ : K) :
    homogeneousComponent 2 (oddP (frameSigns s) σ) = 0 := by
  have h := hcomp_eq_of_cf (polyMA_homogeneousComponent (polyMA_oddP (frameSigns s) σ) 2)
    (show PolyMA (0 : MvPolynomial (Fin 8) K) from fun v ↦ by simp) (n := 2)
    (fun T _ ↦ ?_) 2 le_rfl
  · simpa only [homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous _ _), map_zero] using h
  · rw [cf_component, cf_oddP]
    split_ifs with hT
    · norm_num [oddCoef, hT, cf]
    · rfl
private theorem cf_agree_three {Plo Pup Rlo Rup : MvPolynomial (Fin 8) K}
    (hl : ∀ k ≤ 2, homogeneousComponent k Plo = homogeneousComponent k Rlo)
    (hu : ∀ k ≤ 2, homogeneousComponent k Pup = homogeneousComponent k Rup)
    (h3 : homogeneousComponent 3 Plo = homogeneousComponent 3 Rlo ∧ homogeneousComponent 3 Pup = homogeneousComponent 3 Rup) :
    ∀ T : Finset (Fin 8), T.card ≤ 3 → cf Plo T = cf Rlo T ∧ cf Pup T = cf Rup T := by
  intro T hT
  have h : homogeneousComponent T.card Plo = homogeneousComponent T.card Rlo ∧
      homogeneousComponent T.card Pup = homogeneousComponent T.card Rup := by
    rcases eq_or_lt_of_le hT with hT | hT
    · simpa only [hT] using h3
    · exact ⟨hl _ (by omega), hu _ (by omega)⟩
  exact ⟨by simpa [cf_component] using congrArg (fun Q ↦ cf Q T) h.1,
    by simpa [cf_component] using congrArg (fun Q ↦ cf Q T) h.2⟩
private theorem c_odd_matching [IsAlgClosed K] [CharZero K]
    (hK : SignKernelSpan K) {s : O2SignDirect.SignFrame}
    (hs : s = .cPlus ∨ s = .cMinus) {Plo Pup : MvPolynomial (Fin 8) K}
    (hP : StageData (frameSigns s) Plo Pup) (hg : GaugeZeros s Plo Pup) :
    ∃ σ : K, ∀ T : Finset (Fin 8), T.card ≤ 3 →
      cf Plo T = cf (oddP (frameSigns s) σ) T ∧
        cf Pup T = cf (oddP (frameSigns s) σ) T := by
  have h2 := c_quadratic_jet_zero hK hs hP hg
  obtain ⟨σ, hσ⟩ := IsAlgClosed.isSquare (cf Plo {0, 1, 2})
  have hσ' : σ ^ 2 = cf Plo {0, 1, 2} := by rw [hσ]; ring
  have hR := odd_stage s σ
  have h1 := agree_one hP hR
  have hlo : ∀ k ≤ 2, homogeneousComponent k Plo =
      homogeneousComponent k (oddP (frameSigns s) σ) := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk
    · rw [h2.1, odd_quadratic_zero]
    · exact h1.1 k (by omega)
  have hup : ∀ k ≤ 2, homogeneousComponent k Pup =
      homogeneousComponent k (oddP (frameSigns s) σ) := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk
    · rw [h2.2, odd_quadratic_zero]
    · exact h1.2 k (by omega)
  have h3 := cubic_matching hK hP hR hlo hup (fun i hi ↦ ?_)
  · exact ⟨σ, cf_agree_three hlo hup h3⟩
  · have hi0 : i = 0 := by
      rcases hs with rfl | rfl <;>
        norm_num [kernelBasis, O2SignDirect.cubicBasis] at hi <;> omega
    subst i
    rcases hs with rfl | rfl <;>
      simp only [kernelFree, O2SignDirect.cubicFree, show (3 : ℕ) ≠ 2 from by decide, ite_false, List.getD_cons_zero] <;>
      change cf (homogeneousComponent 3 Plo - homogeneousComponent 3 (oddP (frameSigns _) σ)) (decodeSet 7) = 0
    all_goals
      rw [decode_7]
      change cf (homogeneousComponent 3 Plo) {0, 1, 2} -
        cf (homogeneousComponent 3 (oddP (frameSigns _) σ)) {0, 1, 2} = 0
      norm_num [cf_component, cf_oddP, oddCoef, frameSigns, O2SignDirect.signs, hσ']
private theorem c_case [IsAlgClosed K] [CharZero K]
    (hK : SignKernelSpan K) (hHi : PairKerHi (K := K))
    {s : O2SignDirect.SignFrame} (hs : s = .cPlus ∨ s = .cMinus)
    {p q : K} (hseg : ∀ v, segreVec p q 1 v = (frameSigns s v : K))
    {b : Fin 8} (hb : b = 2 ∨ b = 3)
    (hc0 : frameSigns s 0 ≠ 0) (hcb : frameSigns s 1 ≠ frameSigns s b)
    (hgauge : ∀ Qlo Qup : MvPolynomial (Fin 8) K, G5Piv b Qlo Qup → GaugeZeros s Qlo Qup)
    {i : Fin 35} (hi : i ∈ agreeingIndices) (his : SignOf (frameSigns s) i)
    {Plo Pup : MvPolynomial (Fin 8) K} (hN : PairNormN Plo Pup p q) :
    ∃ a : IrrRep K, T10Rep a ∧ ∃ μ : Fin 5 → K × K × K × K, (∀ k, gdet (μ k) ≠ 0) ∧
      ∃ c c' : K, c ≠ 0 ∧ c' ≠ 0 ∧ Plo = C c * cubePull (irrPoly a) (loLift μ) ∧
        Pup = C c' * cubePull (irrPoly a) (upLift μ) := by
  have hp := hN.2.2.2.2.2.2.1
  have hq := hN.2.2.2.2.2.2.2.1
  have hc0' : segreVec p q 1 0 ≠ 0 := by rw [hseg]; exact_mod_cast hc0
  have hcb' : segreVec p q 1 1 ≠ segreVec p q 1 b := by
    rw [hseg, hseg]; exact fun h ↦ hcb (by exact_mod_cast h)
  obtain ⟨g, hpiv⟩ := g5_normalise hN hb hc0' hcb'
  have hN' := pairNormN_mob hN g
  set Qlo := cubePull Plo (loLift (mobL g))
  set Qup := cubePull Pup (upLift (mobL g))
  have hS : StageData (frameSigns s) Qlo Qup :=
    ⟨hN'.1, hN'.2.1, hN'.2.2.1, hN'.2.2.2.1,
      fun v ↦ by rw [hN'.2.2.2.2.1, hseg],
      fun v ↦ by rw [hN'.2.2.2.2.2.1, hseg], hN'.2.2.2.2.2.2.2.2⟩
  obtain ⟨σ, hag⟩ := c_odd_matching hK hs hS (hgauge _ _ hpiv)
  have hNR : PairNormN (oddP (frameSigns s) σ) (oddP (frameSigns s) σ) p q :=
    pairNormN_diag (polyMA_oddP _ _) (frame_odd_agree s σ) (eval_zero_oddP _ _)
      (funext fun v ↦ by rw [grad_oddP, hseg]) hp hq
  obtain ⟨e1, e2⟩ := O2SignDirect.eq_of_agree_through_cubic hHi hN' hNR hag
  obtain ⟨a, ha, μ₀, hμ₀, c, hc, hrep⟩ := oddP_rep hi his hp hq hseg σ
  refine ⟨a, ha, fun k ↦ gmul μ₀ (mobL (-g) k), fun k ↦ ?_, c, c, hc, hc, ?_, ?_⟩
  · rw [gdet_gmul]; exact mul_ne_zero hμ₀ (gdet_mobL _ k)
  · have e : Plo = cubePull Qlo (fun v ↦ ((1 : K), 0, -g (lvLo v), 1)) := by
      dsimp [Qlo]; rw [loLift_mobL, cubePull_mob_inv hN.1]
    rw [e, e1, hrep, cubePull_C_mul, cubePull_cubePull (polyMA_irrPoly a)]
    congr 2
    funext v
    rw [loLift_apply]; rfl
  · have e : Pup = cubePull Qup (fun v ↦ ((1 : K), 0, -g (lvUp v), 1)) := by
      dsimp [Qup]; rw [upLift_mobL, cubePull_mob_inv hN.2.1]
    rw [e, e2, hrep, cubePull_C_mul, cubePull_cubePull (polyMA_irrPoly a)]
    congr 2
    funext v
    rw [upLift_apply]; rfl

/-- Classification of both C sign frames from the clean low and high kernel inputs. -/
theorem thm12PairC_of_kernels [CharZero K] [IsAlgClosed K]
    (hK : SignKernelSpan K) (hHi : O2Thm12PairA.PairKerHi (K := K)) :
    O2Thm12PairCases.Thm12PairC (K := K) := by
  intro Plo Pup p q hN ⟨hp, hq⟩
  have hq' : q = 1 ∨ q = -1 := by
    have h : (q - 1) * (q + 1) = 0 := by linear_combination hq
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  subst p
  rcases hq' with rfl | rfl
  · exact c_case hK hHi (s := .cPlus) (Or.inl rfl)
      (fun v ↦ by fin_cases v <;> norm_num [segreVec, frameSigns, O2SignDirect.signs])
      (b := 2) (Or.inl rfl) (by decide) (by decide)
      (fun _ _ h ↦ c_gauge_plus h) (i := 22) (by decide) (by decide) hN
  · exact c_case hK hHi (s := .cMinus) (Or.inr rfl)
      (fun v ↦ by fin_cases v <;> norm_num [segreVec, frameSigns, O2SignDirect.signs])
      (b := 3) (Or.inr rfl) (by decide) (by decide)
      (fun _ _ h ↦ c_gauge_minus h) (i := 9) (by decide) (by decide) hN


open JetCert TropicalCross O2Thm12PairStage O2Thm5PointJet
private def spanEntry (s : O2SignDirect.SignFrame) (k m : ℕ) : FPoly :=
  psum 8 ((List.range (kernelBasis s k).length).map fun i ↦ O2SignDirect.scale
      (O2SignDirect.pairCoefficient ((kernelBasis s k).getD i []) m) (FPoly.var ((kernelFree s k).getD i 0)))
private def quadraticTable (s : O2SignDirect.SignFrame) : List (ℕ × FPoly) :=
  (O2SignDirect.coefficientMasks 2).map fun m ↦ (m, spanEntry s 2 m)
private def singleJetTest (N : ℕ) (s : O2SignDirect.SignFrame)
    (tbl : List (ℕ × FPoly)) (y : Fin 11 → ℤ) (j : Fin 4) : FPoly :=
  (pairJet N (famOf (frameSigns s) tbl) (famOfU (frameSigns s) tbl) y j).getD N []
private def spanEntryTail (s : O2SignDirect.SignFrame) (start m : ℕ) : FPoly :=
  psum 8 ((List.range (kernelBasis s 2).length).map fun i ↦ if start ≤ i then O2SignDirect.scale
      (O2SignDirect.pairCoefficient ((kernelBasis s 2).getD i []) m) (FPoly.var ((kernelFree s 2).getD i 0)) else [])
private def quadraticTableTail (s : O2SignDirect.SignFrame) (start : ℕ) : List (ℕ × FPoly) :=
  (O2SignDirect.coefficientMasks 2).map fun m ↦ (m, spanEntryTail s start m)
private def miwaCoeff (T : Finset (Fin 8)) : ℤ :=
  (if T = {0, 7} then 1 else 0) - (if T = {1, 6} then 1 else 0) +
    (if T = {2, 5} then 1 else 0) - (if T = {3, 4} then 1 else 0)
private def rCoeff (T : Finset (Fin 8)) : ℤ :=
  (if T = {0, 5} then 1 else 0) + (if T = {2, 7} then 1 else 0) -
    (if T = {1, 3} then 1 else 0) - (if T = {4, 6} then 1 else 0)
private def qeCoeff (T : Finset (Fin 8)) : ℤ :=
  -miwaCoeff T + rCoeff T
private def modelCubic (s : O2SignDirect.SignFrame) (q : Finset (Fin 8) → ℤ)
    (g : Fin 5 → ℤ) (m : ℕ) : ℤ :=
  let T := decodeSet (m % 256)
  ∑ S ∈ T.powerset,
    ((if S.card = 1 then ∑ v ∈ S, frameSigns s v else 0) + q S) *
      ∏ v ∈ T \ S, g (if m < 256 then lvLo v else lvUp v)
private def dCubicEntry (m : ℕ) : FPoly :=
  let A := modelCubic .d miwaCoeff ![0, 0, 0, -1, -1] m
  let E := modelCubic .d (fun T ↦ miwaCoeff T + rCoeff T) ![0, 0, 0, -1, -1] m
  padd (O2SignDirect.scale A [(1, [(66, 2)])])
    (O2SignDirect.scale (A - E) [(1, [(33, 1), (66, 1)])])
private def specializeD (edge : Bool) (p : FPoly) : FPoly :=
  psum 8 (p.map fun t ↦ O2SignDirect.scale t.1
    (O2SignDirect.product (t.2.map fun z ↦
      if z.1 = 33 ∧ !edge then (if z.2 = 0 then [(1, [])] else [])
      else if z.1 = 66 ∧ edge then [( (-1) ^ z.2, [(33, z.2)])]
      else [(1, [z])])) )
private def dMixedTable : List (ℕ × FPoly) :=
  quadraticTable .d ++ (O2SignDirect.coefficientMasks 3).map fun m ↦
    (m, padd (dCubicEntry m) (spanEntry .d 3 m))
private def dMiwaMixedTable : List (ℕ × FPoly) := dMixedTable.map fun p ↦ (p.1, specializeD false p.2)
private def dEdgeMixedTable : List (ℕ × FPoly) := dMixedTable.map fun p ↦ (p.1, specializeD true p.2)
private def eMixedTable : List (ℕ × FPoly) :=
  ((O2SignDirect.coefficientMasks 2).map fun m ↦ (m, O2SignDirect.scale
      (O2SignDirect.pairCoefficient ((O2SignDirect.quadraticBasis .e).getD 4 []) m -
        O2SignDirect.pairCoefficient ((O2SignDirect.quadraticBasis .e).getD 5 []) m) (FPoly.var 33))) ++
  (O2SignDirect.coefficientMasks 3).map fun m ↦
    (m, padd (O2SignDirect.scale (modelCubic .e qeCoeff ![0, 0, 0, 0, -1] m) [(1, [(33, 2)])]) (spanEntry .e 3 m))
private def pureCubicTable (s : O2SignDirect.SignFrame) : List (ℕ × FPoly) :=
  ((O2SignDirect.coefficientMasks 2).map fun m ↦ (m, [])) ++
    (O2SignDirect.coefficientMasks 3).map fun m ↦ (m, spanEntry s 3 m)
private theorem singleJetTest_vanish [Infinite K]
    {s : O2SignDirect.SignFrame} {Plo Pup : MvPolynomial (Fin 8) K}
    (hP : StageData (frameSigns s) Plo Pup) {tbl : List (ℕ × FPoly)}
    (htbl : ∀ p ∈ tbl, FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1)
    (N : ℕ) (y : Fin 11 → ℤ) (j : Fin 4) :
    FPoly.eval (singleJetTest N s tbl y j) (cfOf2 Plo Pup) = 0 := by
  have hlo : evalP Plo = CubicFamilies.sparseEquation
      (famK (famOf (frameSigns s) tbl) (cfOf2 Plo Pup)) := by
    rw [famK_famOf_lo _ htbl]
    exact evalP_eq_famOf hP.hl hP.h0l hP.hgl (by simp)
  have hup : evalP Pup = CubicFamilies.sparseEquation
      (famK (famOfU (frameSigns s) tbl) (cfOf2 Plo Pup)) := by
    rw [famK_famOfU_up _ htbl]
    exact evalP_eq_famOf hP.hu hP.h0u hP.hgu (by simp)
  exact pairJet_eq_zero_of_tower hP.hT hP.h0l hP.h0u (admissible_famOf _ _)
    (admissible_famOfU _ _) hlo hup N y j le_rfl
private theorem kernelExpansion_cf (s : O2SignDirect.SignFrame) (k : ℕ)
    (Qlo Qup : MvPolynomial (Fin 8) K) (upper : Bool) (T : Finset (Fin 8)) :
    cf (kernelExpansion s k Qlo Qup upper) T =
      ((List.range (kernelBasis s k).length).map fun i ↦ pairCoeff Qlo Qup ((kernelFree s k).getD i 0) *
          (O2SignDirect.pairCoefficient ((kernelBasis s k).getD i []) (supportMask T + if upper then 256 else 0) : K)).sum := by
  unfold kernelExpansion
  change (MvPolynomial.lcoeff K (Multiaffine.squarefreeExponent T)) _ = _
  rw [map_list_sum]
  simp only [List.map_map, Function.comp_def, MvPolynomial.lcoeff_apply,
    coeff_C_mul, basisPolynomial, Multiaffine.coeff_polynomial_squarefree]
private theorem quadratic_free_coeff (s : O2SignDirect.SignFrame)
    (Plo Pup : MvPolynomial (Fin 8) K) (i : ℕ) (hi : i < (kernelBasis s 2).length) :
    pairCoeff (homogeneousComponent 2 Plo) (homogeneousComponent 2 Pup)
        ((kernelFree s 2).getD i 0) = cfOf2 Plo Pup ((kernelFree s 2).getD i 0) := by
  have hlen : (kernelBasis s 2).length = (O2SignDirect.quadraticFree s).length := by
    cases s <;> rfl
  have hmeta : ∀ i : Fin (O2SignDirect.quadraticFree s).length,
      (O2SignDirect.quadraticFree s).getD i.val 0 < 256 ∧
      (decodeSet ((O2SignDirect.quadraticFree s).getD i.val 0)).card = 2 := by
    cases s <;> decide +kernel
  have hh := hmeta ⟨i, by omega⟩
  simp only [kernelFree, ite_true]
  rw [pairCoeff, ite_eq_left hh.1, cfOf2, ite_eq_left hh.1, cfOf, cf_component, ite_eq_left hh.2]
private theorem spanEntry_coeff (s : O2SignDirect.SignFrame)
    (Plo Pup : MvPolynomial (Fin 8) K) (b : Bool) (T : Finset (Fin 8)) :
    FPoly.eval (spanEntry s 2 (supportMask T + if b then 256 else 0)) (cfOf2 Plo Pup) =
      cf (kernelExpansion s 2 (homogeneousComponent 2 Plo) (homogeneousComponent 2 Pup) b) T := by
  rw [spanEntry, eval_psum, kernelExpansion_cf]
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.sum; apply List.map_congr_left; intro i hi
  rw [O2SignDirect.eval_scale, O2Thm12PairParam.eval_var, quadratic_free_coeff s Plo Pup i (List.mem_range.mp hi)]
  ring
private theorem quadratic_table_spec [IsAlgClosed K] [CharZero K]
    (hK : SignKernelSpan K) {s : O2SignDirect.SignFrame}
    {Plo Pup : MvPolynomial (Fin 8) K} (hP : StageData (frameSigns s) Plo Pup)
    (hg : GaugeZeros s Plo Pup) :
    ∀ p ∈ quadraticTable s, FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1 := by
  have hspan := quadratic_span hK s (homogeneousComponent_isHomogeneous _ _)
    (homogeneousComponent_isHomogeneous _ _) (polyMA_homogeneousComponent hP.hl _)
    (polyMA_homogeneousComponent hP.hu _) (quadratic_jet_kernel hP) (gauge_component hg)
  have hmeta : (O2SignDirect.coefficientMasks 2).all (fun m ↦ ((decodeSet (if m < 256 then m else m - 256)).card == 2) &&
      ((supportMask (decodeSet (if m < 256 then m else m - 256)) + if m < 256 then 0 else 256) == m)) = true := by decide +kernel
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hmeta
  intro p hp
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
  obtain ⟨hdeg, hmask⟩ := hmeta m hm
  dsimp only
  conv_rhs => unfold cfOf2
  split_ifs with hlt
  · simp only [hlt, ite_true, add_zero] at hdeg hmask
    have hs := spanEntry_coeff s Plo Pup false (decodeSet m)
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero, hmask] at hs
    rw [hs, ← hspan.1, cf_component, ite_eq_left hdeg]
    rfl
  · simp only [hlt, ite_false] at hdeg hmask
    have hs := spanEntry_coeff s Plo Pup true (decodeSet (m - 256))
    simp only [ite_true, hmask] at hs
    rw [hs, ← hspan.2, cf_component, ite_eq_left hdeg]
    rfl
private theorem quadratic_table_tail_spec [IsAlgClosed K] [CharZero K]
    (hK : SignKernelSpan K) {s : O2SignDirect.SignFrame}
    {Plo Pup : MvPolynomial (Fin 8) K} (hP : StageData (frameSigns s) Plo Pup)
    (hg : GaugeZeros s Plo Pup) (start : ℕ)
    (hz : ∀ i < start, cfOf2 Plo Pup ((kernelFree s 2).getD i 0) = 0) :
    ∀ p ∈ quadraticTableTail s start,
      FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1 := by
  have he : ∀ m, FPoly.eval (spanEntryTail s start m) (cfOf2 Plo Pup) =
      FPoly.eval (spanEntry s 2 m) (cfOf2 Plo Pup) := by
    intro m
    rw [spanEntryTail, spanEntry, eval_psum, eval_psum]
    simp only [List.map_map, Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    split_ifs with hi
    · rfl
    · rw [O2SignDirect.eval_scale, O2Thm12PairParam.eval_var, hz i (by omega), mul_zero]
      rfl
  intro p hp
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
  dsimp only
  rw [he]
  exact quadratic_table_spec hK hP hg _ (List.mem_map.mpr ⟨m, hm, rfl⟩)
private theorem pairCoeff_sub (Plo Pup Rlo Rup : MvPolynomial (Fin 8) K) (m : ℕ) :
    pairCoeff (Plo - Rlo) (Pup - Rup) m = pairCoeff Plo Pup m - pairCoeff Rlo Rup m := by
  unfold pairCoeff
  split_ifs <;> simp [cf]
private theorem pairCoeff_component (Plo Pup : MvPolynomial (Fin 8) K) (k m : ℕ)
    (hd : (decodeSet (if m < 256 then m else m - 256)).card = k) :
    pairCoeff (homogeneousComponent k Plo) (homogeneousComponent k Pup) m = cfOf2 Plo Pup m := by
  unfold pairCoeff cfOf2 cfOf
  split_ifs with h
  · simp only [h, ite_true] at hd
    rw [cf_component, ite_eq_left hd]
  · simp only [h, ite_false] at hd
    rw [cf_component, ite_eq_left hd]
private theorem cubic_free_coeff (s : O2SignDirect.SignFrame)
    (Plo Pup : MvPolynomial (Fin 8) K) (i : ℕ) (hi : i < (kernelBasis s 3).length) :
    pairCoeff (homogeneousComponent 3 Plo) (homogeneousComponent 3 Pup)
        ((kernelFree s 3).getD i 0) = cfOf2 Plo Pup ((kernelFree s 3).getD i 0) := by
  apply pairCoeff_component
  have hlen : (kernelBasis s 3).length = (O2SignDirect.cubicFree s).length := by
    cases s <;> rfl
  have hmeta : ∀ i : Fin (O2SignDirect.cubicFree s).length,
      (decodeSet (if (O2SignDirect.cubicFree s).getD i.val 0 < 256 then (O2SignDirect.cubicFree s).getD i.val 0 else
        (O2SignDirect.cubicFree s).getD i.val 0 - 256)).card = 3 := by
    cases s <;> decide +kernel
  exact hmeta ⟨i, by simpa only [hlen] using hi⟩
private theorem cubic_table_spec [IsAlgClosed K] [CharZero K]
    (hK : SignKernelSpan K) {s : O2SignDirect.SignFrame}
    {Plo Pup Rlo Rup : MvPolynomial (Fin 8) K}
    (hP : StageData (frameSigns s) Plo Pup) (hR : StageData (frameSigns s) Rlo Rup)
    (hl : ∀ k ≤ 2, homogeneousComponent k Plo = homogeneousComponent k Rlo)
    (hu : ∀ k ≤ 2, homogeneousComponent k Pup = homogeneousComponent k Rup)
    (hzero : ∀ i < (kernelBasis s 3).length, cfOf2 Rlo Rup ((kernelFree s 3).getD i 0) = 0)
    (entry : ℕ → FPoly)
    (hentry : ∀ m ∈ O2SignDirect.coefficientMasks 3, FPoly.eval (entry m) (cfOf2 Plo Pup) = cfOf2 Rlo Rup m) :
    ∀ p ∈ (O2SignDirect.coefficientMasks 3).map (fun m ↦ (m, padd (entry m) (spanEntry s 3 m))),
      FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1 := by
  let Qlo := homogeneousComponent 3 Plo - homogeneousComponent 3 Rlo
  let Qup := homogeneousComponent 3 Pup - homogeneousComponent 3 Rup
  have hspan := cubic_difference_span hK hP hR hl hu
  change Qlo = kernelExpansion s 3 Qlo Qup false ∧
    Qup = kernelExpansion s 3 Qlo Qup true at hspan
  have hcoord : ∀ i < (kernelBasis s 3).length,
      pairCoeff Qlo Qup ((kernelFree s 3).getD i 0) =
        cfOf2 Plo Pup ((kernelFree s 3).getD i 0) := by
    intro i hi
    rw [pairCoeff_sub, cubic_free_coeff s Plo Pup i hi, cubic_free_coeff s Rlo Rup i hi, hzero i hi, sub_zero]
  have he : ∀ (b : Bool) T, FPoly.eval
      (spanEntry s 3 (supportMask T + if b then 256 else 0)) (cfOf2 Plo Pup) =
      cf (if b then Qup else Qlo) T := by
    intro b T
    rw [spanEntry, eval_psum]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero]
    all_goals
      first | rw [hspan.1, kernelExpansion_cf] | rw [hspan.2, kernelExpansion_cf]
      simp only [List.map_map, Function.comp_def]
      apply congrArg List.sum; apply List.map_congr_left; intro i hi
      rw [O2SignDirect.eval_scale, O2Thm12PairParam.eval_var, hcoord i (List.mem_range.mp hi)]
      simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero]
      ac_rfl
  have hmeta : (O2SignDirect.coefficientMasks 3).all (fun m ↦ ((decodeSet (if m < 256 then m else m - 256)).card == 3) &&
      ((supportMask (decodeSet (if m < 256 then m else m - 256)) + if m < 256 then 0 else 256) == m)) = true := by decide +kernel
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hmeta
  intro p hp
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
  dsimp only
  rw [eval_padd, hentry m hm]
  obtain ⟨hdeg, hmask⟩ := hmeta m hm
  have hs : FPoly.eval (spanEntry s 3 m) (cfOf2 Plo Pup) =
      cfOf2 Plo Pup m - cfOf2 Rlo Rup m := by
    have hcomp := pairCoeff_component Plo Pup 3 m hdeg
    have hrcomp := pairCoeff_component Rlo Rup 3 m hdeg
    rw [← hcomp, ← hrcomp, ← pairCoeff_sub]
    unfold pairCoeff
    split_ifs with hlt
    · simp only [hlt, ite_true, Nat.add_zero] at hmask
      have hh := he false (decodeSet m)
      simpa only [ite_false, Bool.false_eq_true, Nat.add_zero, hmask] using hh
    · simp only [hlt, ite_false] at hmask
      have hh := he true (decodeSet (m - 256))
      simpa only [ite_true, hmask] using hh
  rw [hs]
  ring
private def modelCoeff (s : O2SignDirect.SignFrame) (q : Finset (Fin 8) → ℤ)
    (t : K) (T : Finset (Fin 8)) : K :=
  cfLin (fun v ↦ (frameSigns s v : K)) T + t * (q T : K)
private def modelP (s : O2SignDirect.SignFrame) (q : Finset (Fin 8) → ℤ) (t : K) :
    MvPolynomial (Fin 8) K := Multiaffine.polynomial (modelCoeff s q t)
private theorem cf_modelP (s : O2SignDirect.SignFrame) (q : Finset (Fin 8) → ℤ)
    (t : K) (T : Finset (Fin 8)) : cf (modelP s q t) T = modelCoeff s q t T :=
  Multiaffine.coeff_polynomial_squarefree _ _
private theorem modelP_stage [IsAlgClosed K] [CharZero K]
    (s : O2SignDirect.SignFrame) (q : Finset (Fin 8) → ℤ) (t : K)
    (hq : ∀ T : Finset (Fin 8), T.card ≠ 2 → q T = 0)
    (hG : GenericAgree (evalP (modelP s q t))) :
    StageData (frameSigns s) (modelP s q t) (modelP s q t) := by
  have hMA : PolyMA (modelP s q t) := Multiaffine.degreeOf_polynomial_le_one _
  have h0 : MvPolynomial.eval (fun _ ↦ 0) (modelP s q t) = 0 := by
    rw [eval_zero_eq_cf hMA, cf_modelP]
    simp [modelCoeff, cfLin, hq ∅ (by simp)]
  have hg : ∀ v, grad (modelP s q t) 0 v = (frameSigns s v : K) := by
    intro v
    rw [grad_zero_eq_coeff, ← cf, cf_modelP]
    simp [modelCoeff, cfLin, hq {v} (by simp)]
  exact ⟨hMA, hMA, h0, h0, hg, hg, pairTower_diag hMA hG h0⟩
private theorem model_component_coeff [Infinite K]
    (s : O2SignDirect.SignFrame) (q : Finset (Fin 8) → ℤ)
    (g : Fin 5 → ℤ) (t : K)
    (hq : ∀ T : Finset (Fin 8), T.card ≠ 2 → q T = 0)
    (k : ℕ) (hk : k = 2 ∨ k = 3) (b : Bool) (T : Finset (Fin 8)) (hT : T.card = k) :
    cf (cubePull (modelP s q t) (if b then upLift (mobL (fun k ↦ t * (g k : K))) else loLift (mobL (fun k ↦ t * (g k : K))))) T =
      t ^ (k - 1) * ((∑ S ∈ T.powerset, ((if S.card = 1 then ∑ v ∈ S, frameSigns s v else 0) + q S) *
          ∏ v ∈ T \ S, g (if b then lvUp v else lvLo v) : ℤ) : K) := by
  have hcf : ∀ (lv : Fin 8 → Fin 5),
      cf (cubePull (modelP s q t) (fun v ↦ ((1 : K), 0, t * (g (lv v) : K), 1))) T =
      t ^ (k - 1) * ((∑ S ∈ T.powerset, ((if S.card = 1 then ∑ v ∈ S, frameSigns s v else 0) + q S) * ∏ v ∈ T \ S, g (lv v) : ℤ) : K) := by
    intro lv
    rw [show (cubePull (modelP s q t) (fun v ↦ ((1 : K), 0, t * (g (lv v) : K), 1))) =
      mobV (fun v ↦ t * (g (lv v) : K)) (modelP s q t) from rfl, coeff_mobV, cfMV, Int.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hST := Finset.mem_powerset.mp hS
    rw [cf_modelP, modelCoeff, cfLin, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_sdiff_of_subset hST, hT, Int.cast_mul, Int.cast_add, Int.cast_prod]
    by_cases h1 : S.card = 1
    · rw [ite_eq_left h1, ite_eq_left h1, hq S (by omega), Int.cast_zero, mul_zero, add_zero, add_zero, Int.cast_sum, h1]
      rcases hk with rfl | rfl <;> norm_num <;> ring
    · rw [ite_eq_right h1, ite_eq_right h1, zero_add, Int.cast_zero, zero_add]
      by_cases h2 : S.card = 2
      · rw [h2]; rcases hk with rfl | rfl <;> norm_num <;> ring
      · simp [hq S h2]
  cases b
  · simpa only [Bool.false_eq_true, ite_false, loLift_mobL] using hcf lvLo
  · simpa only [ite_true, upLift_mobL] using hcf lvUp
private theorem eval_modelP (s : O2SignDirect.SignFrame) (q : Finset (Fin 8) → ℤ)
    (t : K) (x : Fin 8 → K) :
    MvPolynomial.eval x (modelP s q t) =
      ∑ v, (frameSigns s v : K) * x v + t * ∑ T : Finset (Fin 8), (q T : K) * ∏ v ∈ T, x v := by
  rw [modelP, Multiaffine.eval_polynomial, Multiaffine.residual]
  simp only [Multiaffine.monomial, modelCoeff, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, sum_cfLin]
private theorem sum_miwaCoeff (x : Fin 8 → K) :
    ∑ T : Finset (Fin 8), (miwaCoeff T : K) * ∏ v ∈ T, x v =
      x 0 * x 7 - x 1 * x 6 + x 2 * x 5 - x 3 * x 4 := by
  simp only [miwaCoeff, Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
    sub_mul, add_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp
private theorem sum_rCoeff (x : Fin 8 → K) :
    ∑ T : Finset (Fin 8), (rCoeff T : K) * ∏ v ∈ T, x v =
      x 0 * x 5 + x 2 * x 7 - x 1 * x 3 - x 4 * x 6 := by
  simp only [rCoeff, Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
    sub_mul, add_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp
private theorem modelP_miwa [Infinite K] (t : K) :
    modelP .d miwaCoeff t = linP cZd + C t * miwaP := by
  apply MvPolynomial.funext; intro x
  rw [eval_modelP, sum_miwaCoeff]
  simp only [map_add, map_mul, eval_C, eval_linP, miwaP, map_sub, eval_X]
  rfl
private theorem modelP_edge [Infinite K] (t : K) :
    modelP .d (fun T ↦ miwaCoeff T + rCoeff T) t = linP cZd + C t * (miwaP + rP) := by
  apply MvPolynomial.funext; intro x
  rw [eval_modelP]
  simp only [Int.cast_add, add_mul, Finset.sum_add_distrib, sum_miwaCoeff, sum_rCoeff]
  simp only [map_add, map_mul, eval_C, eval_linP, miwaP, rP, map_sub, eval_X]
  rfl
private theorem modelP_exc [Infinite K] (t : K) :
    modelP .e qeCoeff t = linP O2Thm5CaseE.cZe + C t * O2Thm5CaseE.qeM := by
  apply MvPolynomial.funext; intro x
  rw [eval_modelP]
  simp only [qeCoeff, Int.cast_add, Int.cast_neg, add_mul, neg_mul,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, sum_miwaCoeff, sum_rCoeff]
  simp only [map_add, map_mul, eval_C, eval_linP, O2Thm5CaseE.qeM, map_sub, map_neg, eval_X]
  change _ + _ = (∑ v, (frameSigns .e v : K) * x v) + _
  ring
private inductive QuadKind where
  | miwa | edge | exc
private def quadFrame : QuadKind → O2SignDirect.SignFrame
  | .miwa | .edge => .d
  | .exc => .e
private def quadCoeffs : QuadKind → Finset (Fin 8) → ℤ
  | .miwa => miwaCoeff
  | .edge => fun T ↦ miwaCoeff T + rCoeff T
  | .exc => qeCoeff
private def quadGauge : QuadKind → Fin 5 → ℤ
  | .miwa | .edge => ![0, 0, 0, -1, -1]
  | .exc => ![0, 0, 0, 0, -1]
private theorem quadDegree (q : QuadKind) :
    ∀ T : Finset (Fin 8), T.card ≠ 2 → quadCoeffs q T = 0 := by
  cases q <;> decide +kernel
private theorem quadAgree [Infinite K] [CharZero K] (q : QuadKind) {t : K} (ht : t ≠ 0) :
    GenericAgree (evalP (modelP (quadFrame q) (quadCoeffs q) t)) := by
  cases q
  · rw [show quadFrame .miwa = .d from rfl, show quadCoeffs .miwa = miwaCoeff from rfl, modelP_miwa, miwaCand_eq ht]
    exact O2CandidateAgree.genericAgree_of_u0Family (k := .miwa)
      ⟨1 / t, t, -t, ht, neg_ne_zero.mpr ht, rfl⟩
  · rw [show quadFrame .edge = .d from rfl, show quadCoeffs .edge = (fun T ↦ miwaCoeff T + rCoeff T) from rfl, modelP_edge, edgeCand_eq ht]
    exact O2CandidateAgree.genericAgree_of_u0Family (k := .edge)
      ⟨t, 1, 1, 1 / t, ht, one_ne_zero, one_ne_zero, rfl⟩
  · rw [show quadFrame .exc = .e from rfl, show quadCoeffs .exc = qeCoeff from rfl, modelP_exc, O2Thm5CaseE.edgeCandE_eq ht]
    exact O2CandidateAgree.genericAgree_of_u0Family (k := .edge)
      ⟨t, -1, 1, 1 / t, ht, neg_ne_zero.mpr one_ne_zero, one_ne_zero, rfl⟩
private def candidateLo (q : QuadKind) (t : K) : MvPolynomial (Fin 8) K :=
  cubePull (modelP (quadFrame q) (quadCoeffs q) t)
    (loLift (mobL (fun k ↦ t * (quadGauge q k : K))))
private def candidateUp (q : QuadKind) (t : K) : MvPolynomial (Fin 8) K :=
  cubePull (modelP (quadFrame q) (quadCoeffs q) t)
    (upLift (mobL (fun k ↦ t * (quadGauge q k : K))))
private theorem candidateStage [IsAlgClosed K] [CharZero K] (q : QuadKind)
    {t : K} (ht : t ≠ 0) :
    StageData (frameSigns (quadFrame q)) (candidateLo q t) (candidateUp q t) :=
  stageData_mob (modelP_stage _ _ _ (quadDegree q) (quadAgree q ht)) _
private theorem candidateCoeff [Infinite K] (q : QuadKind) (t : K) (k : ℕ)
    (hk : k = 2 ∨ k = 3) (m : ℕ) (hm : m ∈ O2SignDirect.coefficientMasks k) :
    cfOf2 (candidateLo q t) (candidateUp q t) m =
      t ^ (k - 1) * (modelCubic (quadFrame q) (quadCoeffs q) (quadGauge q) m : K) := by
  have hmeta : (O2SignDirect.coefficientMasks k).all (fun m ↦ (m < 512) && ((decodeSet (m % 256)).card == k)) = true := by
    rcases hk with rfl | rfl <;> decide +kernel
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmeta
  obtain ⟨hbound, hdeg⟩ := hmeta m hm
  have he : ∀ b : Bool, cf (cubePull (modelP (quadFrame q) (quadCoeffs q) t) (if b then upLift (mobL (fun k ↦ t * (quadGauge q k : K)))
          else loLift (mobL (fun k ↦ t * (quadGauge q k : K))))) (decodeSet (m % 256)) =
      t ^ (k - 1) * ((∑ S ∈ (decodeSet (m % 256)).powerset,
        ((if S.card = 1 then ∑ v ∈ S, frameSigns (quadFrame q) v else 0) + quadCoeffs q S) *
          ∏ v ∈ decodeSet (m % 256) \ S, quadGauge q (if b then lvUp v else lvLo v) : ℤ) : K) := by
    intro b
    exact model_component_coeff _ _ _ t (quadDegree q) k hk b _ hdeg
  unfold cfOf2 cfOf
  split_ifs with hlt
  · have hmod : m % 256 = m := Nat.mod_eq_of_lt hlt
    simpa only [hmod, candidateLo, modelCubic, hlt, ite_true, Bool.false_eq_true, ite_false] using he false
  · have hmod : m % 256 = m - 256 := by omega
    simpa only [hmod, candidateUp, modelCubic, hlt, ite_false, ite_true] using he true
private def quadFree : QuadKind → List ℤ
  | .miwa => [0, -1]
  | .edge => [1, -1]
  | .exc => [0, 0, 0, 0, 1, -1]
private theorem candidate_free [Infinite K] (q : QuadKind) (t : K)
    (i : ℕ) (hi : i < (kernelBasis (quadFrame q) 2).length) :
    cfOf2 (candidateLo q t) (candidateUp q t) ((kernelFree (quadFrame q) 2).getD i 0) =
      t * ((quadFree q).getD i 0 : K) := by
  have hm : ∀ i : Fin (kernelBasis (quadFrame q) 2).length,
      (kernelFree (quadFrame q) 2).getD i.val 0 ∈ O2SignDirect.coefficientMasks 2 ∧
      modelCubic (quadFrame q) (quadCoeffs q) (quadGauge q)
        ((kernelFree (quadFrame q) 2).getD i.val 0) = (quadFree q).getD i.val 0 := by
    cases q <;> decide +kernel
  obtain ⟨hm, he⟩ := hm ⟨i, hi⟩
  rw [candidateCoeff q t 2 (Or.inl rfl) _ hm, he]
  simp
private theorem candidate_cubic_free [Infinite K] (q : QuadKind) (t : K)
    (i : ℕ) (hi : i < (kernelBasis (quadFrame q) 3).length) :
    cfOf2 (candidateLo q t) (candidateUp q t) ((kernelFree (quadFrame q) 3).getD i 0) = 0 := by
  have hm : ∀ i : Fin (kernelBasis (quadFrame q) 3).length,
      (kernelFree (quadFrame q) 3).getD i.val 0 ∈ O2SignDirect.coefficientMasks 3 ∧
      modelCubic (quadFrame q) (quadCoeffs q) (quadGauge q)
        ((kernelFree (quadFrame q) 3).getD i.val 0) = 0 := by
    cases q <;> decide +kernel
  obtain ⟨hm, he⟩ := hm ⟨i, hi⟩
  rw [candidateCoeff q t 3 (Or.inr rfl) _ hm, he, Int.cast_zero, mul_zero]
private theorem candidate_gauge [Infinite K] (q : QuadKind) (t : K) :
    GaugeZeros (quadFrame q) (candidateLo q t) (candidateUp q t) := by
  have hm : ∀ m ∈ O2SignDirect.gaugeMasks (quadFrame q),
      m ∈ O2SignDirect.coefficientMasks 2 ∧
      modelCubic (quadFrame q) (quadCoeffs q) (quadGauge q) m = 0 := by
    cases q <;> simp only [quadFrame, O2SignDirect.gaugeMasks, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq] <;> decide +kernel
  intro m hmem
  change cfOf2 (candidateLo q t) (candidateUp q t) m = 0
  rw [candidateCoeff q t 2 (Or.inl rfl) _ (hm m hmem).1, (hm m hmem).2, Int.cast_zero, mul_zero]
private theorem quadratic_matching [IsAlgClosed K] [CharZero K]
    (hK : SignKernelSpan K) {s : O2SignDirect.SignFrame}
    {Plo Pup Rlo Rup : MvPolynomial (Fin 8) K}
    (hP : StageData (frameSigns s) Plo Pup) (hR : StageData (frameSigns s) Rlo Rup)
    (hgP : GaugeZeros s Plo Pup) (hgR : GaugeZeros s Rlo Rup)
    (hfree : ∀ i < (kernelBasis s 2).length, cfOf2 Plo Pup ((kernelFree s 2).getD i 0) = cfOf2 Rlo Rup ((kernelFree s 2).getD i 0)) :
    (∀ k ≤ 2, homogeneousComponent k Plo = homogeneousComponent k Rlo) ∧
      (∀ k ≤ 2, homogeneousComponent k Pup = homogeneousComponent k Rup) := by
  have hsP := quadratic_span hK s (homogeneousComponent_isHomogeneous _ _)
    (homogeneousComponent_isHomogeneous _ _) (polyMA_homogeneousComponent hP.hl _)
    (polyMA_homogeneousComponent hP.hu _) (quadratic_jet_kernel hP) (gauge_component hgP)
  have hsR := quadratic_span hK s (homogeneousComponent_isHomogeneous _ _)
    (homogeneousComponent_isHomogeneous _ _) (polyMA_homogeneousComponent hR.hl _)
    (polyMA_homogeneousComponent hR.hu _) (quadratic_jet_kernel hR) (gauge_component hgR)
  have he : ∀ b, kernelExpansion s 2 (homogeneousComponent 2 Plo) (homogeneousComponent 2 Pup) b =
      kernelExpansion s 2 (homogeneousComponent 2 Rlo) (homogeneousComponent 2 Rup) b := by
    intro b
    unfold kernelExpansion
    apply congrArg List.sum; apply List.map_congr_left; intro i hi
    rw [quadratic_free_coeff s Plo Pup i (List.mem_range.mp hi),
      quadratic_free_coeff s Rlo Rup i (List.mem_range.mp hi), hfree i (List.mem_range.mp hi)]
  have h2 : homogeneousComponent 2 Plo = homogeneousComponent 2 Rlo ∧
      homogeneousComponent 2 Pup = homogeneousComponent 2 Rup :=
    ⟨hsP.1.trans ((he false).trans hsR.1.symm), hsP.2.trans ((he true).trans hsR.2.symm)⟩
  have h1 := agree_one hP hR
  constructor <;> intro k hk
  · rcases eq_or_lt_of_le hk with rfl | hk
    · exact h2.1
    · exact h1.1 k (by omega)
  · rcases eq_or_lt_of_le hk with rfl | hk
    · exact h2.2
    · exact h1.2 k (by omega)
private theorem eval_pull_transl {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (a : K)
    (x : Fin 8 → K) : MvPolynomial.eval x (cubePull P fun _ ↦ ((1 : K), a, 0, 1)) =
      MvPolynomial.eval (fun i ↦ x i + a) P := by
  rw [eval_cubePull, homogC, eval_eq_sum_coeff hP]
  simp
private theorem model_rep [Infinite K] [CharZero K] (q : QuadKind) {t : K} (ht : t ≠ 0) :
    ∃ a : IrrRep K, T10Rep a ∧ ∃ μ₀ : K × K × K × K, gdet μ₀ ≠ 0 ∧ ∃ c : K,
      c ≠ 0 ∧ modelP (quadFrame q) (quadCoeffs q) t = C c * cubePull (irrPoly a) (fun _ ↦ μ₀) := by
  cases q
  · dsimp only [quadFrame, quadCoeffs]
    refine ⟨.hom (.miwa (-1)), ⟨⟨neg_ne_zero.mpr one_ne_zero, Or.inl rfl⟩, fun γ h ↦ by cases h⟩, (1, t⁻¹, 0, 1), by simp [gdet],
      t, ht, ?_⟩
    apply MvPolynomial.funext; intro x
    rw [modelP_miwa, map_mul, eval_C, eval_pull_transl (polyMA_irrPoly _)]
    simp only [eval_linP, irrPoly, homDeclPoly, u0MiwaPoly, Fin.sum_univ_eight, map_add, map_sub, map_mul, eval_C, eval_X, miwaP, cZd]
    simp
    field_simp
    ring
  · dsimp only [quadFrame, quadCoeffs]
    refine ⟨.hom (.edge 1), ⟨⟨one_ne_zero, Or.inr (Or.inl rfl)⟩, fun γ h ↦ by cases h⟩, (1, (2 * t)⁻¹, 0, 1),
      by simp [gdet], t, ht, ?_⟩
    apply MvPolynomial.funext; intro x
    rw [modelP_edge, map_mul, eval_C, eval_pull_transl (polyMA_irrPoly _)]
    simp only [eval_linP, irrPoly, homDeclPoly, u0EdgeQuad, Fin.sum_univ_eight, map_add, map_sub, map_mul, eval_C, eval_X, miwaP, rP, cZd]
    simp
    field_simp
    ring
  · dsimp only [quadFrame, quadCoeffs]
    exact ⟨.excEdge, ⟨trivial, fun γ h ↦ by cases h⟩, (-t, 0, 0, 1), by simpa [gdet] using neg_ne_zero.mpr ht,
      t⁻¹, inv_ne_zero ht, (modelP_exc t).trans (O2Thm12PairEIdent.edgeE_pull ht)⟩
private abbrev PairRep (Plo Pup : MvPolynomial (Fin 8) K) : Prop :=
  ∃ a : IrrRep K, T10Rep a ∧ ∃ μ : Fin 5 → K × K × K × K, (∀ k, gdet (μ k) ≠ 0) ∧
    ∃ c c' : K, c ≠ 0 ∧ c' ≠ 0 ∧ Plo = C c * cubePull (irrPoly a) (loLift μ) ∧
      Pup = C c' * cubePull (irrPoly a) (upLift μ)
private def levelSigns (k : Fin 5) : K := (-1) ^ k.val
private theorem finish_model [IsAlgClosed K] [CharZero K]
    (hHi : PairKerHi (K := K)) {Plo Pup : MvPolynomial (Fin 8) K} {p q : K}
    (hN : PairNormN Plo Pup p q) (g : Fin 5 → K) (kind : QuadKind) {t : K} (ht : t ≠ 0)
    (hag : ∀ T : Finset (Fin 8), T.card ≤ 3 → cf (stageLo levelSigns (-1) g Plo) T = cf (candidateLo kind t) T ∧
      cf (stageUp levelSigns 1 g Pup) T = cf (candidateUp kind t) T) : PairRep Plo Pup := by
  have hlam : ∀ k, levelSigns k ≠ (0 : K) := fun k ↦ by simp [levelSigns]
  have hR := candidateStage kind ht
  obtain ⟨eL, eU⟩ := pair_transport hHi hN hlam g (c := -1) (c' := 1) (by norm_num)
    one_ne_zero hR.hl hR.hu hR.h0l hR.h0u hR.hT hag
  obtain ⟨a, ha, μ₀, hμ₀, c, hc, hrep⟩ := model_rep kind ht
  have hMA := (modelP_stage _ _ _ (quadDegree kind) (quadAgree kind ht)).hl
  refine ⟨a, ha, fun k ↦ gmul μ₀ (gmul (mobL (fun k ↦ t * (quadGauge kind k : K)) k)
    (invL levelSigns g k)), fun k ↦ ?_, (-1)⁻¹ * c, 1⁻¹ * c,
    mul_ne_zero (inv_ne_zero (by norm_num)) hc, mul_ne_zero (inv_ne_zero one_ne_zero) hc, ?_, ?_⟩
  · rw [gdet_gmul, gdet_gmul]
    exact mul_ne_zero hμ₀ (mul_ne_zero (gdet_mobL _ _) (gdet_invL hlam _ _))
  · rw [eL, candidateLo, cubePull_cubePull hMA, hrep, cubePull_C_mul, cubePull_cubePull (polyMA_irrPoly _), ← mul_assoc, ← C_mul]
    congr 2
  · rw [eU, candidateUp, cubePull_cubePull hMA, hrep, cubePull_C_mul, cubePull_cubePull (polyMA_irrPoly _), ← mul_assoc, ← C_mul]
    congr 2
set_option maxRecDepth 8192
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 0
private def memoFamily0_lo : List (List (Fin 8) × TS) :=
  [([0], [[(1, [])]]),
   ([1], [[(-1, [])]]),
   ([2], [[(1, [])]]),
   ([3], [[(-1, [])]]),
   ([4], [[(-1, [])]]),
   ([5], [[(1, [])]]),
   ([6], [[(-1, [])]]),
   ([7], [[(1, [])]]),
   ([0,1], [[], []]),
   ([0,2], [[], []]),
   ([0,3], [[], []]),
   ([0,4], [[], []]),
   ([0,5], [[], [(1, [(33, 1)])]]),
   ([0,6], [[], []]),
   ([0,7], [[], []]),
   ([1,2], [[], []]),
   ([1,3], [[], [(-1, [(33, 1)])]]),
   ([1,4], [[], []]),
   ([1,5], [[], []]),
   ([1,6], [[], [(1, [(66, 1)])]]),
   ([1,7], [[], [(-1, [(66, 1)])]]),
   ([2,3], [[], []]),
   ([2,4], [[], []]),
   ([2,5], [[], [(-1, [(66, 1)])]]),
   ([2,6], [[], []]),
   ([2,7], [[], [(1, [(33, 1)]), (1, [(66, 1)])]]),
   ([3,4], [[], [(1, [(66, 1)])]]),
   ([3,5], [[], []]),
   ([3,6], [[], []]),
   ([3,7], [[], [(-1, [(66, 1)])]]),
   ([4,5], [[], []]),
   ([4,6], [[], [(-1, [(33, 1)])]]),
   ([4,7], [[], [(-1, [(66, 1)])]]),
   ([5,6], [[], []]),
   ([5,7], [[], [(1, [(66, 1)])]]),
   ([6,7], [[], [(-1, [(66, 1)])]]),
   ([0,1,2], [[], [], [(1, [(7, 1)])]]),
   ([0,1,3], [[], [], [(1, [(11, 1)])]]),
   ([0,1,4], [[], [], [(1, [(19, 1)])]]),
   ([0,1,5], [[], [], [(1, [(35, 1)])]]),
   ([0,1,6], [[], [], [(1, [(67, 1)])]]),
   ([0,1,7], [[], [], [(1, [(131, 1)])]]),
   ([0,2,3], [[], [], [(1, [(13, 1)])]]),
   ([0,2,4], [[], [], [(1, [(21, 1)])]]),
   ([0,2,5], [[], [], [(1, [(37, 1)])]]),
   ([0,2,6], [[], [], [(1, [(69, 1)])]]),
   ([0,2,7], [[], [], [(1, [(133, 1)])]]),
   ([0,3,4], [[], [], [(1, [(25, 1)])]]),
   ([0,3,5], [[], [], [(1, [(41, 1)])]]),
   ([0,3,6], [[], [], [(1, [(73, 1)])]]),
   ([0,3,7], [[], [], [(1, [(137, 1)])]]),
   ([0,4,5], [[], [], [(1, [(49, 1)])]]),
   ([0,4,6], [[], [], [(1, [(81, 1)])]]),
   ([0,4,7], [[], [], [(1, [(145, 1)])]]),
   ([0,5,6], [[], [], [(1, [(97, 1)])]]),
   ([0,5,7], [[], [], [(1, [(161, 1)])]]),
   ([0,6,7], [[], [], [(1, [(193, 1)])]]),
   ([1,2,3], [[], [], [(1, [(14, 1)])]]),
   ([1,2,4], [[], [], [(1, [(22, 1)])]]),
   ([1,2,5], [[], [], [(1, [(38, 1)])]]),
   ([1,2,6], [[], [], [(1, [(70, 1)])]]),
   ([1,2,7], [[], [], [(1, [(134, 1)])]]),
   ([1,3,4], [[], [], [(1, [(26, 1)])]]),
   ([1,3,5], [[], [], [(1, [(42, 1)])]]),
   ([1,3,6], [[], [], [(1, [(74, 1)])]]),
   ([1,3,7], [[], [], [(1, [(138, 1)])]]),
   ([1,4,5], [[], [], [(1, [(50, 1)])]]),
   ([1,4,6], [[], [], [(1, [(82, 1)])]]),
   ([1,4,7], [[], [], [(1, [(146, 1)])]]),
   ([1,5,6], [[], [], [(1, [(98, 1)])]]),
   ([1,5,7], [[], [], [(1, [(162, 1)])]]),
   ([1,6,7], [[], [], [(1, [(194, 1)])]]),
   ([2,3,4], [[], [], [(1, [(28, 1)])]]),
   ([2,3,5], [[], [], [(1, [(44, 1)])]]),
   ([2,3,6], [[], [], [(1, [(76, 1)])]]),
   ([2,3,7], [[], [], [(1, [(140, 1)])]]),
   ([2,4,5], [[], [], [(1, [(52, 1)])]]),
   ([2,4,6], [[], [], [(1, [(84, 1)])]]),
   ([2,4,7], [[], [], [(1, [(148, 1)])]]),
   ([2,5,6], [[], [], [(1, [(100, 1)])]]),
   ([2,5,7], [[], [], [(1, [(164, 1)])]]),
   ([2,6,7], [[], [], [(1, [(196, 1)])]]),
   ([3,4,5], [[], [], [(1, [(56, 1)])]]),
   ([3,4,6], [[], [], [(1, [(88, 1)])]]),
   ([3,4,7], [[], [], [(1, [(152, 1)])]]),
   ([3,5,6], [[], [], [(1, [(104, 1)])]]),
   ([3,5,7], [[], [], [(1, [(168, 1)])]]),
   ([3,6,7], [[], [], [(1, [(200, 1)])]]),
   ([4,5,6], [[], [], [(1, [(112, 1)])]]),
   ([4,5,7], [[], [], [(1, [(176, 1)])]]),
   ([4,6,7], [[], [], [(1, [(208, 1)])]]),
   ([5,6,7], [[], [], [(1, [(224, 1)])]])]
private theorem memoFamily0_lo_eq : dilFam 2 (famOf (frameSigns .d) (quadraticTable .d)) = memoFamily0_lo := by decide +kernel

private def memoFamily0_up : List (List (Fin 8) × TS) :=
  [([0], [[(1, [])]]),
   ([1], [[(-1, [])]]),
   ([2], [[(1, [])]]),
   ([3], [[(-1, [])]]),
   ([4], [[(-1, [])]]),
   ([5], [[(1, [])]]),
   ([6], [[(-1, [])]]),
   ([7], [[(1, [])]]),
   ([0,1], [[], []]),
   ([0,2], [[], []]),
   ([0,3], [[], []]),
   ([0,4], [[], [(1, [(66, 1)])]]),
   ([0,5], [[], [(1, [(33, 1)]), (1, [(66, 1)])]]),
   ([0,6], [[], [(1, [(66, 1)])]]),
   ([0,7], [[], []]),
   ([1,2], [[], []]),
   ([1,3], [[], [(-1, [(33, 1)])]]),
   ([1,4], [[], [(-1, [(66, 1)])]]),
   ([1,5], [[], [(-1, [(66, 1)])]]),
   ([1,6], [[], []]),
   ([1,7], [[], [(-1, [(66, 1)])]]),
   ([2,3], [[], []]),
   ([2,4], [[], [(1, [(66, 1)])]]),
   ([2,5], [[], []]),
   ([2,6], [[], [(1, [(66, 1)])]]),
   ([2,7], [[], [(1, [(33, 1)]), (1, [(66, 1)])]]),
   ([3,4], [[], []]),
   ([3,5], [[], [(-1, [(66, 1)])]]),
   ([3,6], [[], [(-1, [(66, 1)])]]),
   ([3,7], [[], [(-1, [(66, 1)])]]),
   ([4,5], [[], []]),
   ([4,6], [[], [(-1, [(33, 1)]), (-2, [(66, 1)])]]),
   ([4,7], [[], []]),
   ([5,6], [[], []]),
   ([5,7], [[], [(2, [(66, 1)])]]),
   ([6,7], [[], []]),
   ([0,1,2], [[], [], [(1, [(263, 1)])]]),
   ([0,1,3], [[], [], [(1, [(267, 1)])]]),
   ([0,1,4], [[], [], [(1, [(275, 1)])]]),
   ([0,1,5], [[], [], [(1, [(291, 1)])]]),
   ([0,1,6], [[], [], [(1, [(323, 1)])]]),
   ([0,1,7], [[], [], [(1, [(387, 1)])]]),
   ([0,2,3], [[], [], [(1, [(269, 1)])]]),
   ([0,2,4], [[], [], [(1, [(277, 1)])]]),
   ([0,2,5], [[], [], [(1, [(293, 1)])]]),
   ([0,2,6], [[], [], [(1, [(325, 1)])]]),
   ([0,2,7], [[], [], [(1, [(389, 1)])]]),
   ([0,3,4], [[], [], [(1, [(281, 1)])]]),
   ([0,3,5], [[], [], [(1, [(297, 1)])]]),
   ([0,3,6], [[], [], [(1, [(329, 1)])]]),
   ([0,3,7], [[], [], [(1, [(393, 1)])]]),
   ([0,4,5], [[], [], [(1, [(305, 1)])]]),
   ([0,4,6], [[], [], [(1, [(337, 1)])]]),
   ([0,4,7], [[], [], [(1, [(401, 1)])]]),
   ([0,5,6], [[], [], [(1, [(353, 1)])]]),
   ([0,5,7], [[], [], [(1, [(417, 1)])]]),
   ([0,6,7], [[], [], [(1, [(449, 1)])]]),
   ([1,2,3], [[], [], [(1, [(270, 1)])]]),
   ([1,2,4], [[], [], [(1, [(278, 1)])]]),
   ([1,2,5], [[], [], [(1, [(294, 1)])]]),
   ([1,2,6], [[], [], [(1, [(326, 1)])]]),
   ([1,2,7], [[], [], [(1, [(390, 1)])]]),
   ([1,3,4], [[], [], [(1, [(282, 1)])]]),
   ([1,3,5], [[], [], [(1, [(298, 1)])]]),
   ([1,3,6], [[], [], [(1, [(330, 1)])]]),
   ([1,3,7], [[], [], [(1, [(394, 1)])]]),
   ([1,4,5], [[], [], [(1, [(306, 1)])]]),
   ([1,4,6], [[], [], [(1, [(338, 1)])]]),
   ([1,4,7], [[], [], [(1, [(402, 1)])]]),
   ([1,5,6], [[], [], [(1, [(354, 1)])]]),
   ([1,5,7], [[], [], [(1, [(418, 1)])]]),
   ([1,6,7], [[], [], [(1, [(450, 1)])]]),
   ([2,3,4], [[], [], [(1, [(284, 1)])]]),
   ([2,3,5], [[], [], [(1, [(300, 1)])]]),
   ([2,3,6], [[], [], [(1, [(332, 1)])]]),
   ([2,3,7], [[], [], [(1, [(396, 1)])]]),
   ([2,4,5], [[], [], [(1, [(308, 1)])]]),
   ([2,4,6], [[], [], [(1, [(340, 1)])]]),
   ([2,4,7], [[], [], [(1, [(404, 1)])]]),
   ([2,5,6], [[], [], [(1, [(356, 1)])]]),
   ([2,5,7], [[], [], [(1, [(420, 1)])]]),
   ([2,6,7], [[], [], [(1, [(452, 1)])]]),
   ([3,4,5], [[], [], [(1, [(312, 1)])]]),
   ([3,4,6], [[], [], [(1, [(344, 1)])]]),
   ([3,4,7], [[], [], [(1, [(408, 1)])]]),
   ([3,5,6], [[], [], [(1, [(360, 1)])]]),
   ([3,5,7], [[], [], [(1, [(424, 1)])]]),
   ([3,6,7], [[], [], [(1, [(456, 1)])]]),
   ([4,5,6], [[], [], [(1, [(368, 1)])]]),
   ([4,5,7], [[], [], [(1, [(432, 1)])]]),
   ([4,6,7], [[], [], [(1, [(464, 1)])]]),
   ([5,6,7], [[], [], [(1, [(480, 1)])]])]
private theorem memoFamily0_up_eq : dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)) = memoFamily0_up := by decide +kernel

private def memoFamily1_lo : List (List (Fin 8) × TS) :=
  [([0], [[(1, [])]]),
   ([1], [[(-1, [])]]),
   ([2], [[(1, [])]]),
   ([3], [[(-1, [])]]),
   ([4], [[(-1, [])]]),
   ([5], [[(1, [])]]),
   ([6], [[(-1, [])]]),
   ([7], [[(1, [])]]),
   ([0,1], [[], []]),
   ([0,2], [[], []]),
   ([0,3], [[], []]),
   ([0,4], [[], []]),
   ([0,5], [[], [(1, [(33, 1)])]]),
   ([0,6], [[], []]),
   ([0,7], [[], []]),
   ([1,2], [[], []]),
   ([1,3], [[], [(-1, [(33, 1)])]]),
   ([1,4], [[], []]),
   ([1,5], [[], []]),
   ([1,6], [[], [(-1, [(33, 1)])]]),
   ([1,7], [[], [(1, [(33, 1)])]]),
   ([2,3], [[], []]),
   ([2,4], [[], []]),
   ([2,5], [[], [(1, [(33, 1)])]]),
   ([2,6], [[], []]),
   ([2,7], [[], []]),
   ([3,4], [[], [(-1, [(33, 1)])]]),
   ([3,5], [[], []]),
   ([3,6], [[], []]),
   ([3,7], [[], [(1, [(33, 1)])]]),
   ([4,5], [[], []]),
   ([4,6], [[], [(-1, [(33, 1)])]]),
   ([4,7], [[], [(1, [(33, 1)])]]),
   ([5,6], [[], []]),
   ([5,7], [[], [(-1, [(33, 1)])]]),
   ([6,7], [[], [(1, [(33, 1)])]]),
   ([0,1,2], [[], [], [(1, [(7, 1)])]]),
   ([0,1,3], [[], [], [(-1, [(7, 1)])]]),
   ([0,1,4], [[], [], [(-1, [(7, 1)])]]),
   ([0,1,5], [[], [], [(1, [(7, 1)])]]),
   ([0,1,6], [[], [], [(-1, [(7, 1)])]]),
   ([0,1,7], [[], [], [(1, [(7, 1)])]]),
   ([0,2,3], [[], [], [(1, [(7, 1)])]]),
   ([0,2,4], [[], [], [(1, [(7, 1)])]]),
   ([0,2,5], [[], [], [(-1, [(7, 1)])]]),
   ([0,2,6], [[], [], [(1, [(7, 1)])]]),
   ([0,2,7], [[], [], [(-1, [(7, 1)])]]),
   ([0,3,4], [[], [], [(-1, [(7, 1)])]]),
   ([0,3,5], [[], [], [(1, [(7, 1)])]]),
   ([0,3,6], [[], [], [(-1, [(7, 1)])]]),
   ([0,3,7], [[], [], [(1, [(7, 1)])]]),
   ([0,4,5], [[], [], [(1, [(7, 1)])]]),
   ([0,4,6], [[], [], [(-1, [(7, 1)])]]),
   ([0,4,7], [[], [], [(1, [(7, 1)])]]),
   ([0,5,6], [[], [], [(1, [(7, 1)])]]),
   ([0,5,7], [[], [], [(-1, [(7, 1)]), (-1, [(33, 2)])]]),
   ([0,6,7], [[], [], [(1, [(7, 1)])]]),
   ([1,2,3], [[], [], [(-1, [(7, 1)])]]),
   ([1,2,4], [[], [], [(-1, [(7, 1)])]]),
   ([1,2,5], [[], [], [(1, [(7, 1)])]]),
   ([1,2,6], [[], [], [(-1, [(7, 1)])]]),
   ([1,2,7], [[], [], [(1, [(7, 1)])]]),
   ([1,3,4], [[], [], [(1, [(7, 1)])]]),
   ([1,3,5], [[], [], [(-1, [(7, 1)])]]),
   ([1,3,6], [[], [], [(1, [(7, 1)])]]),
   ([1,3,7], [[], [], [(-1, [(7, 1)]), (1, [(33, 2)])]]),
   ([1,4,5], [[], [], [(-1, [(7, 1)])]]),
   ([1,4,6], [[], [], [(1, [(7, 1)])]]),
   ([1,4,7], [[], [], [(-1, [(7, 1)])]]),
   ([1,5,6], [[], [], [(-1, [(7, 1)])]]),
   ([1,5,7], [[], [], [(1, [(7, 1)])]]),
   ([1,6,7], [[], [], [(-1, [(7, 1)]), (1, [(33, 2)])]]),
   ([2,3,4], [[], [], [(-1, [(7, 1)])]]),
   ([2,3,5], [[], [], [(1, [(7, 1)])]]),
   ([2,3,6], [[], [], [(-1, [(7, 1)])]]),
   ([2,3,7], [[], [], [(1, [(7, 1)])]]),
   ([2,4,5], [[], [], [(1, [(7, 1)])]]),
   ([2,4,6], [[], [], [(-1, [(7, 1)])]]),
   ([2,4,7], [[], [], [(1, [(7, 1)])]]),
   ([2,5,6], [[], [], [(1, [(7, 1)])]]),
   ([2,5,7], [[], [], [(-1, [(7, 1)]), (-1, [(33, 2)])]]),
   ([2,6,7], [[], [], [(1, [(7, 1)])]]),
   ([3,4,5], [[], [], [(-1, [(7, 1)])]]),
   ([3,4,6], [[], [], [(1, [(7, 1)])]]),
   ([3,4,7], [[], [], [(-1, [(7, 1)]), (1, [(33, 2)])]]),
   ([3,5,6], [[], [], [(-1, [(7, 1)])]]),
   ([3,5,7], [[], [], [(1, [(7, 1)])]]),
   ([3,6,7], [[], [], [(-1, [(7, 1)])]]),
   ([4,5,6], [[], [], [(-1, [(7, 1)])]]),
   ([4,5,7], [[], [], [(1, [(7, 1)])]]),
   ([4,6,7], [[], [], [(-1, [(7, 1)]), (1, [(33, 2)])]]),
   ([5,6,7], [[], [], [(1, [(7, 1)])]]),
   ([0,1,2,3], [[], [], [], [(1, [(15, 1)])]]),
   ([0,1,2,4], [[], [], [], [(1, [(23, 1)])]]),
   ([0,1,2,5], [[], [], [], [(1, [(39, 1)])]]),
   ([0,1,2,6], [[], [], [], [(1, [(71, 1)])]]),
   ([0,1,2,7], [[], [], [], [(1, [(135, 1)])]]),
   ([0,1,3,4], [[], [], [], [(1, [(27, 1)])]]),
   ([0,1,3,5], [[], [], [], [(1, [(43, 1)])]]),
   ([0,1,3,6], [[], [], [], [(1, [(75, 1)])]]),
   ([0,1,3,7], [[], [], [], [(1, [(139, 1)])]]),
   ([0,1,4,5], [[], [], [], [(1, [(51, 1)])]]),
   ([0,1,4,6], [[], [], [], [(1, [(83, 1)])]]),
   ([0,1,4,7], [[], [], [], [(1, [(147, 1)])]]),
   ([0,1,5,6], [[], [], [], [(1, [(99, 1)])]]),
   ([0,1,5,7], [[], [], [], [(1, [(163, 1)])]]),
   ([0,1,6,7], [[], [], [], [(1, [(195, 1)])]]),
   ([0,2,3,4], [[], [], [], [(1, [(29, 1)])]]),
   ([0,2,3,5], [[], [], [], [(1, [(45, 1)])]]),
   ([0,2,3,6], [[], [], [], [(1, [(77, 1)])]]),
   ([0,2,3,7], [[], [], [], [(1, [(141, 1)])]]),
   ([0,2,4,5], [[], [], [], [(1, [(53, 1)])]]),
   ([0,2,4,6], [[], [], [], [(1, [(85, 1)])]]),
   ([0,2,4,7], [[], [], [], [(1, [(149, 1)])]]),
   ([0,2,5,6], [[], [], [], [(1, [(101, 1)])]]),
   ([0,2,5,7], [[], [], [], [(1, [(165, 1)])]]),
   ([0,2,6,7], [[], [], [], [(1, [(197, 1)])]]),
   ([0,3,4,5], [[], [], [], [(1, [(57, 1)])]]),
   ([0,3,4,6], [[], [], [], [(1, [(89, 1)])]]),
   ([0,3,4,7], [[], [], [], [(1, [(153, 1)])]]),
   ([0,3,5,6], [[], [], [], [(1, [(105, 1)])]]),
   ([0,3,5,7], [[], [], [], [(1, [(169, 1)])]]),
   ([0,3,6,7], [[], [], [], [(1, [(201, 1)])]]),
   ([0,4,5,6], [[], [], [], [(1, [(113, 1)])]]),
   ([0,4,5,7], [[], [], [], [(1, [(177, 1)])]]),
   ([0,4,6,7], [[], [], [], [(1, [(209, 1)])]]),
   ([0,5,6,7], [[], [], [], [(1, [(225, 1)])]]),
   ([1,2,3,4], [[], [], [], [(1, [(30, 1)])]]),
   ([1,2,3,5], [[], [], [], [(1, [(46, 1)])]]),
   ([1,2,3,6], [[], [], [], [(1, [(78, 1)])]]),
   ([1,2,3,7], [[], [], [], [(1, [(142, 1)])]]),
   ([1,2,4,5], [[], [], [], [(1, [(54, 1)])]]),
   ([1,2,4,6], [[], [], [], [(1, [(86, 1)])]]),
   ([1,2,4,7], [[], [], [], [(1, [(150, 1)])]]),
   ([1,2,5,6], [[], [], [], [(1, [(102, 1)])]]),
   ([1,2,5,7], [[], [], [], [(1, [(166, 1)])]]),
   ([1,2,6,7], [[], [], [], [(1, [(198, 1)])]]),
   ([1,3,4,5], [[], [], [], [(1, [(58, 1)])]]),
   ([1,3,4,6], [[], [], [], [(1, [(90, 1)])]]),
   ([1,3,4,7], [[], [], [], [(1, [(154, 1)])]]),
   ([1,3,5,6], [[], [], [], [(1, [(106, 1)])]]),
   ([1,3,5,7], [[], [], [], [(1, [(170, 1)])]]),
   ([1,3,6,7], [[], [], [], [(1, [(202, 1)])]]),
   ([1,4,5,6], [[], [], [], [(1, [(114, 1)])]]),
   ([1,4,5,7], [[], [], [], [(1, [(178, 1)])]]),
   ([1,4,6,7], [[], [], [], [(1, [(210, 1)])]]),
   ([1,5,6,7], [[], [], [], [(1, [(226, 1)])]]),
   ([2,3,4,5], [[], [], [], [(1, [(60, 1)])]]),
   ([2,3,4,6], [[], [], [], [(1, [(92, 1)])]]),
   ([2,3,4,7], [[], [], [], [(1, [(156, 1)])]]),
   ([2,3,5,6], [[], [], [], [(1, [(108, 1)])]]),
   ([2,3,5,7], [[], [], [], [(1, [(172, 1)])]]),
   ([2,3,6,7], [[], [], [], [(1, [(204, 1)])]]),
   ([2,4,5,6], [[], [], [], [(1, [(116, 1)])]]),
   ([2,4,5,7], [[], [], [], [(1, [(180, 1)])]]),
   ([2,4,6,7], [[], [], [], [(1, [(212, 1)])]]),
   ([2,5,6,7], [[], [], [], [(1, [(228, 1)])]]),
   ([3,4,5,6], [[], [], [], [(1, [(120, 1)])]]),
   ([3,4,5,7], [[], [], [], [(1, [(184, 1)])]]),
   ([3,4,6,7], [[], [], [], [(1, [(216, 1)])]]),
   ([3,5,6,7], [[], [], [], [(1, [(232, 1)])]]),
   ([4,5,6,7], [[], [], [], [(1, [(240, 1)])]])]
private theorem memoFamily1_lo_eq : dilFam 3 (famOf (frameSigns .d) (dEdgeMixedTable)) = memoFamily1_lo := by decide +kernel

private def memoFamily1_up : List (List (Fin 8) × TS) :=
  [([0], [[(1, [])]]),
   ([1], [[(-1, [])]]),
   ([2], [[(1, [])]]),
   ([3], [[(-1, [])]]),
   ([4], [[(-1, [])]]),
   ([5], [[(1, [])]]),
   ([6], [[(-1, [])]]),
   ([7], [[(1, [])]]),
   ([0,1], [[], []]),
   ([0,2], [[], []]),
   ([0,3], [[], []]),
   ([0,4], [[], [(-1, [(33, 1)])]]),
   ([0,5], [[], []]),
   ([0,6], [[], [(-1, [(33, 1)])]]),
   ([0,7], [[], []]),
   ([1,2], [[], []]),
   ([1,3], [[], [(-1, [(33, 1)])]]),
   ([1,4], [[], [(1, [(33, 1)])]]),
   ([1,5], [[], [(1, [(33, 1)])]]),
   ([1,6], [[], []]),
   ([1,7], [[], [(1, [(33, 1)])]]),
   ([2,3], [[], []]),
   ([2,4], [[], [(-1, [(33, 1)])]]),
   ([2,5], [[], []]),
   ([2,6], [[], [(-1, [(33, 1)])]]),
   ([2,7], [[], []]),
   ([3,4], [[], []]),
   ([3,5], [[], [(1, [(33, 1)])]]),
   ([3,6], [[], [(1, [(33, 1)])]]),
   ([3,7], [[], [(1, [(33, 1)])]]),
   ([4,5], [[], []]),
   ([4,6], [[], [(1, [(33, 1)])]]),
   ([4,7], [[], []]),
   ([5,6], [[], []]),
   ([5,7], [[], [(-2, [(33, 1)])]]),
   ([6,7], [[], []]),
   ([0,1,2], [[], [], [(1, [(7, 1)])]]),
   ([0,1,3], [[], [], [(-1, [(7, 1)])]]),
   ([0,1,4], [[], [], [(-1, [(7, 1)])]]),
   ([0,1,5], [[], [], [(1, [(7, 1)])]]),
   ([0,1,6], [[], [], [(-1, [(7, 1)])]]),
   ([0,1,7], [[], [], [(1, [(7, 1)])]]),
   ([0,2,3], [[], [], [(1, [(7, 1)])]]),
   ([0,2,4], [[], [], [(1, [(7, 1)])]]),
   ([0,2,5], [[], [], [(-1, [(7, 1)])]]),
   ([0,2,6], [[], [], [(1, [(7, 1)])]]),
   ([0,2,7], [[], [], [(-1, [(7, 1)])]]),
   ([0,3,4], [[], [], [(-1, [(7, 1)])]]),
   ([0,3,5], [[], [], [(1, [(7, 1)])]]),
   ([0,3,6], [[], [], [(-1, [(7, 1)])]]),
   ([0,3,7], [[], [], [(1, [(7, 1)])]]),
   ([0,4,5], [[], [], [(1, [(7, 1)])]]),
   ([0,4,6], [[], [], [(-1, [(7, 1)]), (1, [(33, 2)])]]),
   ([0,4,7], [[], [], [(1, [(7, 1)])]]),
   ([0,5,6], [[], [], [(1, [(7, 1)])]]),
   ([0,5,7], [[], [], [(-1, [(7, 1)]), (-1, [(33, 2)])]]),
   ([0,6,7], [[], [], [(1, [(7, 1)])]]),
   ([1,2,3], [[], [], [(-1, [(7, 1)])]]),
   ([1,2,4], [[], [], [(-1, [(7, 1)])]]),
   ([1,2,5], [[], [], [(1, [(7, 1)])]]),
   ([1,2,6], [[], [], [(-1, [(7, 1)])]]),
   ([1,2,7], [[], [], [(1, [(7, 1)])]]),
   ([1,3,4], [[], [], [(1, [(7, 1)]), (1, [(33, 2)])]]),
   ([1,3,5], [[], [], [(-1, [(7, 1)]), (1, [(33, 2)])]]),
   ([1,3,6], [[], [], [(1, [(7, 1)]), (1, [(33, 2)])]]),
   ([1,3,7], [[], [], [(-1, [(7, 1)]), (1, [(33, 2)])]]),
   ([1,4,5], [[], [], [(-1, [(7, 1)]), (-1, [(33, 2)])]]),
   ([1,4,6], [[], [], [(1, [(7, 1)])]]),
   ([1,4,7], [[], [], [(-1, [(7, 1)]), (-1, [(33, 2)])]]),
   ([1,5,6], [[], [], [(-1, [(7, 1)])]]),
   ([1,5,7], [[], [], [(1, [(7, 1)]), (-1, [(33, 2)])]]),
   ([1,6,7], [[], [], [(-1, [(7, 1)])]]),
   ([2,3,4], [[], [], [(-1, [(7, 1)])]]),
   ([2,3,5], [[], [], [(1, [(7, 1)])]]),
   ([2,3,6], [[], [], [(-1, [(7, 1)])]]),
   ([2,3,7], [[], [], [(1, [(7, 1)])]]),
   ([2,4,5], [[], [], [(1, [(7, 1)])]]),
   ([2,4,6], [[], [], [(-1, [(7, 1)]), (1, [(33, 2)])]]),
   ([2,4,7], [[], [], [(1, [(7, 1)])]]),
   ([2,5,6], [[], [], [(1, [(7, 1)])]]),
   ([2,5,7], [[], [], [(-1, [(7, 1)]), (-1, [(33, 2)])]]),
   ([2,6,7], [[], [], [(1, [(7, 1)])]]),
   ([3,4,5], [[], [], [(-1, [(7, 1)])]]),
   ([3,4,6], [[], [], [(1, [(7, 1)])]]),
   ([3,4,7], [[], [], [(-1, [(7, 1)])]]),
   ([3,5,6], [[], [], [(-1, [(7, 1)]), (-1, [(33, 2)])]]),
   ([3,5,7], [[], [], [(1, [(7, 1)]), (-1, [(33, 2)])]]),
   ([3,6,7], [[], [], [(-1, [(7, 1)]), (-1, [(33, 2)])]]),
   ([4,5,6], [[], [], [(-1, [(7, 1)])]]),
   ([4,5,7], [[], [], [(1, [(7, 1)]), (1, [(33, 2)])]]),
   ([4,6,7], [[], [], [(-1, [(7, 1)])]]),
   ([5,6,7], [[], [], [(1, [(7, 1)]), (1, [(33, 2)])]]),
   ([0,1,2,3], [[], [], [], [(1, [(271, 1)])]]),
   ([0,1,2,4], [[], [], [], [(1, [(279, 1)])]]),
   ([0,1,2,5], [[], [], [], [(1, [(295, 1)])]]),
   ([0,1,2,6], [[], [], [], [(1, [(327, 1)])]]),
   ([0,1,2,7], [[], [], [], [(1, [(391, 1)])]]),
   ([0,1,3,4], [[], [], [], [(1, [(283, 1)])]]),
   ([0,1,3,5], [[], [], [], [(1, [(299, 1)])]]),
   ([0,1,3,6], [[], [], [], [(1, [(331, 1)])]]),
   ([0,1,3,7], [[], [], [], [(1, [(395, 1)])]]),
   ([0,1,4,5], [[], [], [], [(1, [(307, 1)])]]),
   ([0,1,4,6], [[], [], [], [(1, [(339, 1)])]]),
   ([0,1,4,7], [[], [], [], [(1, [(403, 1)])]]),
   ([0,1,5,6], [[], [], [], [(1, [(355, 1)])]]),
   ([0,1,5,7], [[], [], [], [(1, [(419, 1)])]]),
   ([0,1,6,7], [[], [], [], [(1, [(451, 1)])]]),
   ([0,2,3,4], [[], [], [], [(1, [(285, 1)])]]),
   ([0,2,3,5], [[], [], [], [(1, [(301, 1)])]]),
   ([0,2,3,6], [[], [], [], [(1, [(333, 1)])]]),
   ([0,2,3,7], [[], [], [], [(1, [(397, 1)])]]),
   ([0,2,4,5], [[], [], [], [(1, [(309, 1)])]]),
   ([0,2,4,6], [[], [], [], [(1, [(341, 1)])]]),
   ([0,2,4,7], [[], [], [], [(1, [(405, 1)])]]),
   ([0,2,5,6], [[], [], [], [(1, [(357, 1)])]]),
   ([0,2,5,7], [[], [], [], [(1, [(421, 1)])]]),
   ([0,2,6,7], [[], [], [], [(1, [(453, 1)])]]),
   ([0,3,4,5], [[], [], [], [(1, [(313, 1)])]]),
   ([0,3,4,6], [[], [], [], [(1, [(345, 1)])]]),
   ([0,3,4,7], [[], [], [], [(1, [(409, 1)])]]),
   ([0,3,5,6], [[], [], [], [(1, [(361, 1)])]]),
   ([0,3,5,7], [[], [], [], [(1, [(425, 1)])]]),
   ([0,3,6,7], [[], [], [], [(1, [(457, 1)])]]),
   ([0,4,5,6], [[], [], [], [(1, [(369, 1)])]]),
   ([0,4,5,7], [[], [], [], [(1, [(433, 1)])]]),
   ([0,4,6,7], [[], [], [], [(1, [(465, 1)])]]),
   ([0,5,6,7], [[], [], [], [(1, [(481, 1)])]]),
   ([1,2,3,4], [[], [], [], [(1, [(286, 1)])]]),
   ([1,2,3,5], [[], [], [], [(1, [(302, 1)])]]),
   ([1,2,3,6], [[], [], [], [(1, [(334, 1)])]]),
   ([1,2,3,7], [[], [], [], [(1, [(398, 1)])]]),
   ([1,2,4,5], [[], [], [], [(1, [(310, 1)])]]),
   ([1,2,4,6], [[], [], [], [(1, [(342, 1)])]]),
   ([1,2,4,7], [[], [], [], [(1, [(406, 1)])]]),
   ([1,2,5,6], [[], [], [], [(1, [(358, 1)])]]),
   ([1,2,5,7], [[], [], [], [(1, [(422, 1)])]]),
   ([1,2,6,7], [[], [], [], [(1, [(454, 1)])]]),
   ([1,3,4,5], [[], [], [], [(1, [(314, 1)])]]),
   ([1,3,4,6], [[], [], [], [(1, [(346, 1)])]]),
   ([1,3,4,7], [[], [], [], [(1, [(410, 1)])]]),
   ([1,3,5,6], [[], [], [], [(1, [(362, 1)])]]),
   ([1,3,5,7], [[], [], [], [(1, [(426, 1)])]]),
   ([1,3,6,7], [[], [], [], [(1, [(458, 1)])]]),
   ([1,4,5,6], [[], [], [], [(1, [(370, 1)])]]),
   ([1,4,5,7], [[], [], [], [(1, [(434, 1)])]]),
   ([1,4,6,7], [[], [], [], [(1, [(466, 1)])]]),
   ([1,5,6,7], [[], [], [], [(1, [(482, 1)])]]),
   ([2,3,4,5], [[], [], [], [(1, [(316, 1)])]]),
   ([2,3,4,6], [[], [], [], [(1, [(348, 1)])]]),
   ([2,3,4,7], [[], [], [], [(1, [(412, 1)])]]),
   ([2,3,5,6], [[], [], [], [(1, [(364, 1)])]]),
   ([2,3,5,7], [[], [], [], [(1, [(428, 1)])]]),
   ([2,3,6,7], [[], [], [], [(1, [(460, 1)])]]),
   ([2,4,5,6], [[], [], [], [(1, [(372, 1)])]]),
   ([2,4,5,7], [[], [], [], [(1, [(436, 1)])]]),
   ([2,4,6,7], [[], [], [], [(1, [(468, 1)])]]),
   ([2,5,6,7], [[], [], [], [(1, [(484, 1)])]]),
   ([3,4,5,6], [[], [], [], [(1, [(376, 1)])]]),
   ([3,4,5,7], [[], [], [], [(1, [(440, 1)])]]),
   ([3,4,6,7], [[], [], [], [(1, [(472, 1)])]]),
   ([3,5,6,7], [[], [], [], [(1, [(488, 1)])]]),
   ([4,5,6,7], [[], [], [], [(1, [(496, 1)])]])]
private theorem memoFamily1_up_eq : dilFam 3 (famOfU (frameSigns .d) (dEdgeMixedTable)) = memoFamily1_up := by decide +kernel

private def memoFamily2_lo : List (List (Fin 8) × TS) :=
  [([0], [[(1, [])]]),
   ([1], [[(-1, [])]]),
   ([2], [[(1, [])]]),
   ([3], [[(-1, [])]]),
   ([4], [[(-1, [])]]),
   ([5], [[(1, [])]]),
   ([6], [[(-1, [])]]),
   ([7], [[(1, [])]]),
   ([0,1], [[], []]),
   ([0,2], [[], []]),
   ([0,3], [[], []]),
   ([0,4], [[], []]),
   ([0,5], [[], []]),
   ([0,6], [[], []]),
   ([0,7], [[], []]),
   ([1,2], [[], []]),
   ([1,3], [[], []]),
   ([1,4], [[], []]),
   ([1,5], [[], []]),
   ([1,6], [[], [(1, [(66, 1)])]]),
   ([1,7], [[], [(-1, [(66, 1)])]]),
   ([2,3], [[], []]),
   ([2,4], [[], []]),
   ([2,5], [[], [(-1, [(66, 1)])]]),
   ([2,6], [[], []]),
   ([2,7], [[], [(1, [(66, 1)])]]),
   ([3,4], [[], [(1, [(66, 1)])]]),
   ([3,5], [[], []]),
   ([3,6], [[], []]),
   ([3,7], [[], [(-1, [(66, 1)])]]),
   ([4,5], [[], []]),
   ([4,6], [[], []]),
   ([4,7], [[], [(-1, [(66, 1)])]]),
   ([5,6], [[], []]),
   ([5,7], [[], [(1, [(66, 1)])]]),
   ([6,7], [[], [(-1, [(66, 1)])]]),
   ([0,1,2], [[], [], [(1, [(7, 1)])]]),
   ([0,1,3], [[], [], [(-1, [(7, 1)])]]),
   ([0,1,4], [[], [], [(-1, [(7, 1)])]]),
   ([0,1,5], [[], [], [(1, [(7, 1)])]]),
   ([0,1,6], [[], [], [(-1, [(7, 1)])]]),
   ([0,1,7], [[], [], [(1, [(7, 1)])]]),
   ([0,2,3], [[], [], [(1, [(7, 1)])]]),
   ([0,2,4], [[], [], [(1, [(7, 1)])]]),
   ([0,2,5], [[], [], [(-1, [(7, 1)])]]),
   ([0,2,6], [[], [], [(1, [(7, 1)])]]),
   ([0,2,7], [[], [], [(-1, [(7, 1)])]]),
   ([0,3,4], [[], [], [(-1, [(7, 1)])]]),
   ([0,3,5], [[], [], [(1, [(7, 1)])]]),
   ([0,3,6], [[], [], [(-1, [(7, 1)])]]),
   ([0,3,7], [[], [], [(1, [(7, 1)])]]),
   ([0,4,5], [[], [], [(1, [(7, 1)])]]),
   ([0,4,6], [[], [], [(-1, [(7, 1)])]]),
   ([0,4,7], [[], [], [(1, [(7, 1)])]]),
   ([0,5,6], [[], [], [(1, [(7, 1)])]]),
   ([0,5,7], [[], [], [(-1, [(7, 1)])]]),
   ([0,6,7], [[], [], [(1, [(7, 1)])]]),
   ([1,2,3], [[], [], [(-1, [(7, 1)])]]),
   ([1,2,4], [[], [], [(-1, [(7, 1)])]]),
   ([1,2,5], [[], [], [(1, [(7, 1)])]]),
   ([1,2,6], [[], [], [(-1, [(7, 1)])]]),
   ([1,2,7], [[], [], [(1, [(7, 1)])]]),
   ([1,3,4], [[], [], [(1, [(7, 1)])]]),
   ([1,3,5], [[], [], [(-1, [(7, 1)])]]),
   ([1,3,6], [[], [], [(1, [(7, 1)])]]),
   ([1,3,7], [[], [], [(-1, [(7, 1)])]]),
   ([1,4,5], [[], [], [(-1, [(7, 1)])]]),
   ([1,4,6], [[], [], [(1, [(7, 1)])]]),
   ([1,4,7], [[], [], [(-1, [(7, 1)])]]),
   ([1,5,6], [[], [], [(-1, [(7, 1)])]]),
   ([1,5,7], [[], [], [(1, [(7, 1)])]]),
   ([1,6,7], [[], [], [(-1, [(7, 1)]), (1, [(66, 2)])]]),
   ([2,3,4], [[], [], [(-1, [(7, 1)])]]),
   ([2,3,5], [[], [], [(1, [(7, 1)])]]),
   ([2,3,6], [[], [], [(-1, [(7, 1)])]]),
   ([2,3,7], [[], [], [(1, [(7, 1)])]]),
   ([2,4,5], [[], [], [(1, [(7, 1)])]]),
   ([2,4,6], [[], [], [(-1, [(7, 1)])]]),
   ([2,4,7], [[], [], [(1, [(7, 1)])]]),
   ([2,5,6], [[], [], [(1, [(7, 1)])]]),
   ([2,5,7], [[], [], [(-1, [(7, 1)]), (-1, [(66, 2)])]]),
   ([2,6,7], [[], [], [(1, [(7, 1)])]]),
   ([3,4,5], [[], [], [(-1, [(7, 1)])]]),
   ([3,4,6], [[], [], [(1, [(7, 1)])]]),
   ([3,4,7], [[], [], [(-1, [(7, 1)]), (1, [(66, 2)])]]),
   ([3,5,6], [[], [], [(-1, [(7, 1)])]]),
   ([3,5,7], [[], [], [(1, [(7, 1)])]]),
   ([3,6,7], [[], [], [(-1, [(7, 1)])]]),
   ([4,5,6], [[], [], [(-1, [(7, 1)])]]),
   ([4,5,7], [[], [], [(1, [(7, 1)])]]),
   ([4,6,7], [[], [], [(-1, [(7, 1)])]]),
   ([5,6,7], [[], [], [(1, [(7, 1)])]]),
   ([0,1,2,3], [[], [], [], [(1, [(15, 1)])]]),
   ([0,1,2,4], [[], [], [], [(1, [(23, 1)])]]),
   ([0,1,2,5], [[], [], [], [(1, [(39, 1)])]]),
   ([0,1,2,6], [[], [], [], [(1, [(71, 1)])]]),
   ([0,1,2,7], [[], [], [], [(1, [(135, 1)])]]),
   ([0,1,3,4], [[], [], [], [(1, [(27, 1)])]]),
   ([0,1,3,5], [[], [], [], [(1, [(43, 1)])]]),
   ([0,1,3,6], [[], [], [], [(1, [(75, 1)])]]),
   ([0,1,3,7], [[], [], [], [(1, [(139, 1)])]]),
   ([0,1,4,5], [[], [], [], [(1, [(51, 1)])]]),
   ([0,1,4,6], [[], [], [], [(1, [(83, 1)])]]),
   ([0,1,4,7], [[], [], [], [(1, [(147, 1)])]]),
   ([0,1,5,6], [[], [], [], [(1, [(99, 1)])]]),
   ([0,1,5,7], [[], [], [], [(1, [(163, 1)])]]),
   ([0,1,6,7], [[], [], [], [(1, [(195, 1)])]]),
   ([0,2,3,4], [[], [], [], [(1, [(29, 1)])]]),
   ([0,2,3,5], [[], [], [], [(1, [(45, 1)])]]),
   ([0,2,3,6], [[], [], [], [(1, [(77, 1)])]]),
   ([0,2,3,7], [[], [], [], [(1, [(141, 1)])]]),
   ([0,2,4,5], [[], [], [], [(1, [(53, 1)])]]),
   ([0,2,4,6], [[], [], [], [(1, [(85, 1)])]]),
   ([0,2,4,7], [[], [], [], [(1, [(149, 1)])]]),
   ([0,2,5,6], [[], [], [], [(1, [(101, 1)])]]),
   ([0,2,5,7], [[], [], [], [(1, [(165, 1)])]]),
   ([0,2,6,7], [[], [], [], [(1, [(197, 1)])]]),
   ([0,3,4,5], [[], [], [], [(1, [(57, 1)])]]),
   ([0,3,4,6], [[], [], [], [(1, [(89, 1)])]]),
   ([0,3,4,7], [[], [], [], [(1, [(153, 1)])]]),
   ([0,3,5,6], [[], [], [], [(1, [(105, 1)])]]),
   ([0,3,5,7], [[], [], [], [(1, [(169, 1)])]]),
   ([0,3,6,7], [[], [], [], [(1, [(201, 1)])]]),
   ([0,4,5,6], [[], [], [], [(1, [(113, 1)])]]),
   ([0,4,5,7], [[], [], [], [(1, [(177, 1)])]]),
   ([0,4,6,7], [[], [], [], [(1, [(209, 1)])]]),
   ([0,5,6,7], [[], [], [], [(1, [(225, 1)])]]),
   ([1,2,3,4], [[], [], [], [(1, [(30, 1)])]]),
   ([1,2,3,5], [[], [], [], [(1, [(46, 1)])]]),
   ([1,2,3,6], [[], [], [], [(1, [(78, 1)])]]),
   ([1,2,3,7], [[], [], [], [(1, [(142, 1)])]]),
   ([1,2,4,5], [[], [], [], [(1, [(54, 1)])]]),
   ([1,2,4,6], [[], [], [], [(1, [(86, 1)])]]),
   ([1,2,4,7], [[], [], [], [(1, [(150, 1)])]]),
   ([1,2,5,6], [[], [], [], [(1, [(102, 1)])]]),
   ([1,2,5,7], [[], [], [], [(1, [(166, 1)])]]),
   ([1,2,6,7], [[], [], [], [(1, [(198, 1)])]]),
   ([1,3,4,5], [[], [], [], [(1, [(58, 1)])]]),
   ([1,3,4,6], [[], [], [], [(1, [(90, 1)])]]),
   ([1,3,4,7], [[], [], [], [(1, [(154, 1)])]]),
   ([1,3,5,6], [[], [], [], [(1, [(106, 1)])]]),
   ([1,3,5,7], [[], [], [], [(1, [(170, 1)])]]),
   ([1,3,6,7], [[], [], [], [(1, [(202, 1)])]]),
   ([1,4,5,6], [[], [], [], [(1, [(114, 1)])]]),
   ([1,4,5,7], [[], [], [], [(1, [(178, 1)])]]),
   ([1,4,6,7], [[], [], [], [(1, [(210, 1)])]]),
   ([1,5,6,7], [[], [], [], [(1, [(226, 1)])]]),
   ([2,3,4,5], [[], [], [], [(1, [(60, 1)])]]),
   ([2,3,4,6], [[], [], [], [(1, [(92, 1)])]]),
   ([2,3,4,7], [[], [], [], [(1, [(156, 1)])]]),
   ([2,3,5,6], [[], [], [], [(1, [(108, 1)])]]),
   ([2,3,5,7], [[], [], [], [(1, [(172, 1)])]]),
   ([2,3,6,7], [[], [], [], [(1, [(204, 1)])]]),
   ([2,4,5,6], [[], [], [], [(1, [(116, 1)])]]),
   ([2,4,5,7], [[], [], [], [(1, [(180, 1)])]]),
   ([2,4,6,7], [[], [], [], [(1, [(212, 1)])]]),
   ([2,5,6,7], [[], [], [], [(1, [(228, 1)])]]),
   ([3,4,5,6], [[], [], [], [(1, [(120, 1)])]]),
   ([3,4,5,7], [[], [], [], [(1, [(184, 1)])]]),
   ([3,4,6,7], [[], [], [], [(1, [(216, 1)])]]),
   ([3,5,6,7], [[], [], [], [(1, [(232, 1)])]]),
   ([4,5,6,7], [[], [], [], [(1, [(240, 1)])]])]
private theorem memoFamily2_lo_eq : dilFam 3 (famOf (frameSigns .d) (dMiwaMixedTable)) = memoFamily2_lo := by decide +kernel

private def memoFamily2_up : List (List (Fin 8) × TS) :=
  [([0], [[(1, [])]]),
   ([1], [[(-1, [])]]),
   ([2], [[(1, [])]]),
   ([3], [[(-1, [])]]),
   ([4], [[(-1, [])]]),
   ([5], [[(1, [])]]),
   ([6], [[(-1, [])]]),
   ([7], [[(1, [])]]),
   ([0,1], [[], []]),
   ([0,2], [[], []]),
   ([0,3], [[], []]),
   ([0,4], [[], [(1, [(66, 1)])]]),
   ([0,5], [[], [(1, [(66, 1)])]]),
   ([0,6], [[], [(1, [(66, 1)])]]),
   ([0,7], [[], []]),
   ([1,2], [[], []]),
   ([1,3], [[], []]),
   ([1,4], [[], [(-1, [(66, 1)])]]),
   ([1,5], [[], [(-1, [(66, 1)])]]),
   ([1,6], [[], []]),
   ([1,7], [[], [(-1, [(66, 1)])]]),
   ([2,3], [[], []]),
   ([2,4], [[], [(1, [(66, 1)])]]),
   ([2,5], [[], []]),
   ([2,6], [[], [(1, [(66, 1)])]]),
   ([2,7], [[], [(1, [(66, 1)])]]),
   ([3,4], [[], []]),
   ([3,5], [[], [(-1, [(66, 1)])]]),
   ([3,6], [[], [(-1, [(66, 1)])]]),
   ([3,7], [[], [(-1, [(66, 1)])]]),
   ([4,5], [[], []]),
   ([4,6], [[], [(-2, [(66, 1)])]]),
   ([4,7], [[], []]),
   ([5,6], [[], []]),
   ([5,7], [[], [(2, [(66, 1)])]]),
   ([6,7], [[], []]),
   ([0,1,2], [[], [], [(1, [(7, 1)])]]),
   ([0,1,3], [[], [], [(-1, [(7, 1)])]]),
   ([0,1,4], [[], [], [(-1, [(7, 1)])]]),
   ([0,1,5], [[], [], [(1, [(7, 1)])]]),
   ([0,1,6], [[], [], [(-1, [(7, 1)])]]),
   ([0,1,7], [[], [], [(1, [(7, 1)])]]),
   ([0,2,3], [[], [], [(1, [(7, 1)])]]),
   ([0,2,4], [[], [], [(1, [(7, 1)])]]),
   ([0,2,5], [[], [], [(-1, [(7, 1)])]]),
   ([0,2,6], [[], [], [(1, [(7, 1)])]]),
   ([0,2,7], [[], [], [(-1, [(7, 1)])]]),
   ([0,3,4], [[], [], [(-1, [(7, 1)])]]),
   ([0,3,5], [[], [], [(1, [(7, 1)])]]),
   ([0,3,6], [[], [], [(-1, [(7, 1)])]]),
   ([0,3,7], [[], [], [(1, [(7, 1)])]]),
   ([0,4,5], [[], [], [(1, [(7, 1)]), (1, [(66, 2)])]]),
   ([0,4,6], [[], [], [(-1, [(7, 1)]), (1, [(66, 2)])]]),
   ([0,4,7], [[], [], [(1, [(7, 1)])]]),
   ([0,5,6], [[], [], [(1, [(7, 1)]), (1, [(66, 2)])]]),
   ([0,5,7], [[], [], [(-1, [(7, 1)])]]),
   ([0,6,7], [[], [], [(1, [(7, 1)])]]),
   ([1,2,3], [[], [], [(-1, [(7, 1)])]]),
   ([1,2,4], [[], [], [(-1, [(7, 1)])]]),
   ([1,2,5], [[], [], [(1, [(7, 1)])]]),
   ([1,2,6], [[], [], [(-1, [(7, 1)])]]),
   ([1,2,7], [[], [], [(1, [(7, 1)])]]),
   ([1,3,4], [[], [], [(1, [(7, 1)])]]),
   ([1,3,5], [[], [], [(-1, [(7, 1)])]]),
   ([1,3,6], [[], [], [(1, [(7, 1)])]]),
   ([1,3,7], [[], [], [(-1, [(7, 1)])]]),
   ([1,4,5], [[], [], [(-1, [(7, 1)]), (-1, [(66, 2)])]]),
   ([1,4,6], [[], [], [(1, [(7, 1)])]]),
   ([1,4,7], [[], [], [(-1, [(7, 1)]), (-1, [(66, 2)])]]),
   ([1,5,6], [[], [], [(-1, [(7, 1)])]]),
   ([1,5,7], [[], [], [(1, [(7, 1)]), (-1, [(66, 2)])]]),
   ([1,6,7], [[], [], [(-1, [(7, 1)])]]),
   ([2,3,4], [[], [], [(-1, [(7, 1)])]]),
   ([2,3,5], [[], [], [(1, [(7, 1)])]]),
   ([2,3,6], [[], [], [(-1, [(7, 1)])]]),
   ([2,3,7], [[], [], [(1, [(7, 1)])]]),
   ([2,4,5], [[], [], [(1, [(7, 1)])]]),
   ([2,4,6], [[], [], [(-1, [(7, 1)]), (1, [(66, 2)])]]),
   ([2,4,7], [[], [], [(1, [(7, 1)]), (1, [(66, 2)])]]),
   ([2,5,6], [[], [], [(1, [(7, 1)])]]),
   ([2,5,7], [[], [], [(-1, [(7, 1)])]]),
   ([2,6,7], [[], [], [(1, [(7, 1)]), (1, [(66, 2)])]]),
   ([3,4,5], [[], [], [(-1, [(7, 1)])]]),
   ([3,4,6], [[], [], [(1, [(7, 1)])]]),
   ([3,4,7], [[], [], [(-1, [(7, 1)])]]),
   ([3,5,6], [[], [], [(-1, [(7, 1)]), (-1, [(66, 2)])]]),
   ([3,5,7], [[], [], [(1, [(7, 1)]), (-1, [(66, 2)])]]),
   ([3,6,7], [[], [], [(-1, [(7, 1)]), (-1, [(66, 2)])]]),
   ([4,5,6], [[], [], [(-1, [(7, 1)]), (-1, [(66, 2)])]]),
   ([4,5,7], [[], [], [(1, [(7, 1)]), (1, [(66, 2)])]]),
   ([4,6,7], [[], [], [(-1, [(7, 1)]), (-1, [(66, 2)])]]),
   ([5,6,7], [[], [], [(1, [(7, 1)]), (1, [(66, 2)])]]),
   ([0,1,2,3], [[], [], [], [(1, [(271, 1)])]]),
   ([0,1,2,4], [[], [], [], [(1, [(279, 1)])]]),
   ([0,1,2,5], [[], [], [], [(1, [(295, 1)])]]),
   ([0,1,2,6], [[], [], [], [(1, [(327, 1)])]]),
   ([0,1,2,7], [[], [], [], [(1, [(391, 1)])]]),
   ([0,1,3,4], [[], [], [], [(1, [(283, 1)])]]),
   ([0,1,3,5], [[], [], [], [(1, [(299, 1)])]]),
   ([0,1,3,6], [[], [], [], [(1, [(331, 1)])]]),
   ([0,1,3,7], [[], [], [], [(1, [(395, 1)])]]),
   ([0,1,4,5], [[], [], [], [(1, [(307, 1)])]]),
   ([0,1,4,6], [[], [], [], [(1, [(339, 1)])]]),
   ([0,1,4,7], [[], [], [], [(1, [(403, 1)])]]),
   ([0,1,5,6], [[], [], [], [(1, [(355, 1)])]]),
   ([0,1,5,7], [[], [], [], [(1, [(419, 1)])]]),
   ([0,1,6,7], [[], [], [], [(1, [(451, 1)])]]),
   ([0,2,3,4], [[], [], [], [(1, [(285, 1)])]]),
   ([0,2,3,5], [[], [], [], [(1, [(301, 1)])]]),
   ([0,2,3,6], [[], [], [], [(1, [(333, 1)])]]),
   ([0,2,3,7], [[], [], [], [(1, [(397, 1)])]]),
   ([0,2,4,5], [[], [], [], [(1, [(309, 1)])]]),
   ([0,2,4,6], [[], [], [], [(1, [(341, 1)])]]),
   ([0,2,4,7], [[], [], [], [(1, [(405, 1)])]]),
   ([0,2,5,6], [[], [], [], [(1, [(357, 1)])]]),
   ([0,2,5,7], [[], [], [], [(1, [(421, 1)])]]),
   ([0,2,6,7], [[], [], [], [(1, [(453, 1)])]]),
   ([0,3,4,5], [[], [], [], [(1, [(313, 1)])]]),
   ([0,3,4,6], [[], [], [], [(1, [(345, 1)])]]),
   ([0,3,4,7], [[], [], [], [(1, [(409, 1)])]]),
   ([0,3,5,6], [[], [], [], [(1, [(361, 1)])]]),
   ([0,3,5,7], [[], [], [], [(1, [(425, 1)])]]),
   ([0,3,6,7], [[], [], [], [(1, [(457, 1)])]]),
   ([0,4,5,6], [[], [], [], [(1, [(369, 1)])]]),
   ([0,4,5,7], [[], [], [], [(1, [(433, 1)])]]),
   ([0,4,6,7], [[], [], [], [(1, [(465, 1)])]]),
   ([0,5,6,7], [[], [], [], [(1, [(481, 1)])]]),
   ([1,2,3,4], [[], [], [], [(1, [(286, 1)])]]),
   ([1,2,3,5], [[], [], [], [(1, [(302, 1)])]]),
   ([1,2,3,6], [[], [], [], [(1, [(334, 1)])]]),
   ([1,2,3,7], [[], [], [], [(1, [(398, 1)])]]),
   ([1,2,4,5], [[], [], [], [(1, [(310, 1)])]]),
   ([1,2,4,6], [[], [], [], [(1, [(342, 1)])]]),
   ([1,2,4,7], [[], [], [], [(1, [(406, 1)])]]),
   ([1,2,5,6], [[], [], [], [(1, [(358, 1)])]]),
   ([1,2,5,7], [[], [], [], [(1, [(422, 1)])]]),
   ([1,2,6,7], [[], [], [], [(1, [(454, 1)])]]),
   ([1,3,4,5], [[], [], [], [(1, [(314, 1)])]]),
   ([1,3,4,6], [[], [], [], [(1, [(346, 1)])]]),
   ([1,3,4,7], [[], [], [], [(1, [(410, 1)])]]),
   ([1,3,5,6], [[], [], [], [(1, [(362, 1)])]]),
   ([1,3,5,7], [[], [], [], [(1, [(426, 1)])]]),
   ([1,3,6,7], [[], [], [], [(1, [(458, 1)])]]),
   ([1,4,5,6], [[], [], [], [(1, [(370, 1)])]]),
   ([1,4,5,7], [[], [], [], [(1, [(434, 1)])]]),
   ([1,4,6,7], [[], [], [], [(1, [(466, 1)])]]),
   ([1,5,6,7], [[], [], [], [(1, [(482, 1)])]]),
   ([2,3,4,5], [[], [], [], [(1, [(316, 1)])]]),
   ([2,3,4,6], [[], [], [], [(1, [(348, 1)])]]),
   ([2,3,4,7], [[], [], [], [(1, [(412, 1)])]]),
   ([2,3,5,6], [[], [], [], [(1, [(364, 1)])]]),
   ([2,3,5,7], [[], [], [], [(1, [(428, 1)])]]),
   ([2,3,6,7], [[], [], [], [(1, [(460, 1)])]]),
   ([2,4,5,6], [[], [], [], [(1, [(372, 1)])]]),
   ([2,4,5,7], [[], [], [], [(1, [(436, 1)])]]),
   ([2,4,6,7], [[], [], [], [(1, [(468, 1)])]]),
   ([2,5,6,7], [[], [], [], [(1, [(484, 1)])]]),
   ([3,4,5,6], [[], [], [], [(1, [(376, 1)])]]),
   ([3,4,5,7], [[], [], [], [(1, [(440, 1)])]]),
   ([3,4,6,7], [[], [], [], [(1, [(472, 1)])]]),
   ([3,5,6,7], [[], [], [], [(1, [(488, 1)])]]),
   ([4,5,6,7], [[], [], [], [(1, [(496, 1)])]])]
private theorem memoFamily2_up_eq : dilFam 3 (famOfU (frameSigns .d) (dMiwaMixedTable)) = memoFamily2_up := by decide +kernel

private def memoFamily3_lo : List (List (Fin 8) × TS) :=
  [([0], [[(-1, [])]]),
   ([1], [[(1, [])]]),
   ([2], [[(1, [])]]),
   ([3], [[(1, [])]]),
   ([4], [[(-1, [])]]),
   ([5], [[(-1, [])]]),
   ([6], [[(-1, [])]]),
   ([7], [[(1, [])]]),
   ([0,1], [[], []]),
   ([0,2], [[], []]),
   ([0,3], [[], []]),
   ([0,4], [[], []]),
   ([0,5], [[], [(1, [(33, 1)])]]),
   ([0,6], [[], []]),
   ([0,7], [[], [(-1, [(33, 1)])]]),
   ([1,2], [[], []]),
   ([1,3], [[], [(-1, [(33, 1)])]]),
   ([1,4], [[], []]),
   ([1,5], [[], []]),
   ([1,6], [[], [(1, [(33, 1)])]]),
   ([1,7], [[], []]),
   ([2,3], [[], []]),
   ([2,4], [[], []]),
   ([2,5], [[], [(-1, [(33, 1)])]]),
   ([2,6], [[], []]),
   ([2,7], [[], [(1, [(33, 1)])]]),
   ([3,4], [[], [(1, [(33, 1)])]]),
   ([3,5], [[], []]),
   ([3,6], [[], []]),
   ([3,7], [[], []]),
   ([4,5], [[], []]),
   ([4,6], [[], [(-1, [(33, 1)])]]),
   ([4,7], [[], []]),
   ([5,6], [[], []]),
   ([5,7], [[], []]),
   ([6,7], [[], []]),
   ([0,1,2], [[], [], [(1, [(7, 1)])]]),
   ([0,1,3], [[], [], [(1, [(7, 1)])]]),
   ([0,1,4], [[], [], [(1, [(19, 1)])]]),
   ([0,1,5], [[], [], [(1, [(19, 1)])]]),
   ([0,1,6], [[], [], [(-1, [(7, 1)])]]),
   ([0,1,7], [[], [], [(-1, [(19, 1)])]]),
   ([0,2,3], [[], [], [(1, [(7, 1)])]]),
   ([0,2,4], [[], [], [(1, [(19, 1)])]]),
   ([0,2,5], [[], [], [(-1, [(7, 1)])]]),
   ([0,2,6], [[], [], [(1, [(19, 1)])]]),
   ([0,2,7], [[], [], [(-1, [(19, 1)])]]),
   ([0,3,4], [[], [], [(-1, [(7, 1)])]]),
   ([0,3,5], [[], [], [(1, [(19, 1)])]]),
   ([0,3,6], [[], [], [(1, [(19, 1)])]]),
   ([0,3,7], [[], [], [(-1, [(19, 1)])]]),
   ([0,4,5], [[], [], [(-1, [(19, 1)])]]),
   ([0,4,6], [[], [], [(-1, [(19, 1)])]]),
   ([0,4,7], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([0,5,6], [[], [], [(-1, [(19, 1)])]]),
   ([0,5,7], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([0,6,7], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([1,2,3], [[], [], [(-1, [(7, 1)])]]),
   ([1,2,4], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([1,2,5], [[], [], [(-1, [(19, 1)])]]),
   ([1,2,6], [[], [], [(-1, [(19, 1)])]]),
   ([1,2,7], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([1,3,4], [[], [], [(-1, [(19, 1)])]]),
   ([1,3,5], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([1,3,6], [[], [], [(-1, [(19, 1)])]]),
   ([1,3,7], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([1,4,5], [[], [], [(1, [(19, 1)])]]),
   ([1,4,6], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([1,4,7], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([1,5,6], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([1,5,7], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([1,6,7], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([2,3,4], [[], [], [(-1, [(19, 1)])]]),
   ([2,3,5], [[], [], [(-1, [(19, 1)])]]),
   ([2,3,6], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([2,3,7], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([2,4,5], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([2,4,6], [[], [], [(1, [(19, 1)])]]),
   ([2,4,7], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([2,5,6], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([2,5,7], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([2,6,7], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([3,4,5], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([3,4,6], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([3,4,7], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([3,5,6], [[], [], [(1, [(19, 1)])]]),
   ([3,5,7], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([3,6,7], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([4,5,6], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([4,5,7], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([4,6,7], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([5,6,7], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([0,1,2,3], [[], [], [], [(1, [(15, 1)])]]),
   ([0,1,2,4], [[], [], [], [(1, [(23, 1)])]]),
   ([0,1,2,5], [[], [], [], [(1, [(39, 1)])]]),
   ([0,1,2,6], [[], [], [], [(1, [(71, 1)])]]),
   ([0,1,2,7], [[], [], [], [(1, [(135, 1)])]]),
   ([0,1,3,4], [[], [], [], [(1, [(27, 1)])]]),
   ([0,1,3,5], [[], [], [], [(1, [(43, 1)])]]),
   ([0,1,3,6], [[], [], [], [(1, [(75, 1)])]]),
   ([0,1,3,7], [[], [], [], [(1, [(139, 1)])]]),
   ([0,1,4,5], [[], [], [], [(1, [(51, 1)])]]),
   ([0,1,4,6], [[], [], [], [(1, [(83, 1)])]]),
   ([0,1,4,7], [[], [], [], [(1, [(147, 1)])]]),
   ([0,1,5,6], [[], [], [], [(1, [(99, 1)])]]),
   ([0,1,5,7], [[], [], [], [(1, [(163, 1)])]]),
   ([0,1,6,7], [[], [], [], [(1, [(195, 1)])]]),
   ([0,2,3,4], [[], [], [], [(1, [(29, 1)])]]),
   ([0,2,3,5], [[], [], [], [(1, [(45, 1)])]]),
   ([0,2,3,6], [[], [], [], [(1, [(77, 1)])]]),
   ([0,2,3,7], [[], [], [], [(1, [(141, 1)])]]),
   ([0,2,4,5], [[], [], [], [(1, [(53, 1)])]]),
   ([0,2,4,6], [[], [], [], [(1, [(85, 1)])]]),
   ([0,2,4,7], [[], [], [], [(1, [(149, 1)])]]),
   ([0,2,5,6], [[], [], [], [(1, [(101, 1)])]]),
   ([0,2,5,7], [[], [], [], [(1, [(165, 1)])]]),
   ([0,2,6,7], [[], [], [], [(1, [(197, 1)])]]),
   ([0,3,4,5], [[], [], [], [(1, [(57, 1)])]]),
   ([0,3,4,6], [[], [], [], [(1, [(89, 1)])]]),
   ([0,3,4,7], [[], [], [], [(1, [(153, 1)])]]),
   ([0,3,5,6], [[], [], [], [(1, [(105, 1)])]]),
   ([0,3,5,7], [[], [], [], [(1, [(169, 1)])]]),
   ([0,3,6,7], [[], [], [], [(1, [(201, 1)])]]),
   ([0,4,5,6], [[], [], [], [(1, [(113, 1)])]]),
   ([0,4,5,7], [[], [], [], [(1, [(177, 1)])]]),
   ([0,4,6,7], [[], [], [], [(1, [(209, 1)])]]),
   ([0,5,6,7], [[], [], [], [(1, [(225, 1)])]]),
   ([1,2,3,4], [[], [], [], [(1, [(30, 1)])]]),
   ([1,2,3,5], [[], [], [], [(1, [(46, 1)])]]),
   ([1,2,3,6], [[], [], [], [(1, [(78, 1)])]]),
   ([1,2,3,7], [[], [], [], [(1, [(142, 1)])]]),
   ([1,2,4,5], [[], [], [], [(1, [(54, 1)])]]),
   ([1,2,4,6], [[], [], [], [(1, [(86, 1)])]]),
   ([1,2,4,7], [[], [], [], [(1, [(150, 1)])]]),
   ([1,2,5,6], [[], [], [], [(1, [(102, 1)])]]),
   ([1,2,5,7], [[], [], [], [(1, [(166, 1)])]]),
   ([1,2,6,7], [[], [], [], [(1, [(198, 1)])]]),
   ([1,3,4,5], [[], [], [], [(1, [(58, 1)])]]),
   ([1,3,4,6], [[], [], [], [(1, [(90, 1)])]]),
   ([1,3,4,7], [[], [], [], [(1, [(154, 1)])]]),
   ([1,3,5,6], [[], [], [], [(1, [(106, 1)])]]),
   ([1,3,5,7], [[], [], [], [(1, [(170, 1)])]]),
   ([1,3,6,7], [[], [], [], [(1, [(202, 1)])]]),
   ([1,4,5,6], [[], [], [], [(1, [(114, 1)])]]),
   ([1,4,5,7], [[], [], [], [(1, [(178, 1)])]]),
   ([1,4,6,7], [[], [], [], [(1, [(210, 1)])]]),
   ([1,5,6,7], [[], [], [], [(1, [(226, 1)])]]),
   ([2,3,4,5], [[], [], [], [(1, [(60, 1)])]]),
   ([2,3,4,6], [[], [], [], [(1, [(92, 1)])]]),
   ([2,3,4,7], [[], [], [], [(1, [(156, 1)])]]),
   ([2,3,5,6], [[], [], [], [(1, [(108, 1)])]]),
   ([2,3,5,7], [[], [], [], [(1, [(172, 1)])]]),
   ([2,3,6,7], [[], [], [], [(1, [(204, 1)])]]),
   ([2,4,5,6], [[], [], [], [(1, [(116, 1)])]]),
   ([2,4,5,7], [[], [], [], [(1, [(180, 1)])]]),
   ([2,4,6,7], [[], [], [], [(1, [(212, 1)])]]),
   ([2,5,6,7], [[], [], [], [(1, [(228, 1)])]]),
   ([3,4,5,6], [[], [], [], [(1, [(120, 1)])]]),
   ([3,4,5,7], [[], [], [], [(1, [(184, 1)])]]),
   ([3,4,6,7], [[], [], [], [(1, [(216, 1)])]]),
   ([3,5,6,7], [[], [], [], [(1, [(232, 1)])]]),
   ([4,5,6,7], [[], [], [], [(1, [(240, 1)])]])]
private theorem memoFamily3_lo_eq : dilFam 3 (famOf (frameSigns .e) (eMixedTable)) = memoFamily3_lo := by decide +kernel

private def memoFamily3_up : List (List (Fin 8) × TS) :=
  [([0], [[(-1, [])]]),
   ([1], [[(1, [])]]),
   ([2], [[(1, [])]]),
   ([3], [[(1, [])]]),
   ([4], [[(-1, [])]]),
   ([5], [[(-1, [])]]),
   ([6], [[(-1, [])]]),
   ([7], [[(1, [])]]),
   ([0,1], [[], []]),
   ([0,2], [[], []]),
   ([0,3], [[], []]),
   ([0,4], [[], []]),
   ([0,5], [[], [(1, [(33, 1)])]]),
   ([0,6], [[], []]),
   ([0,7], [[], []]),
   ([1,2], [[], []]),
   ([1,3], [[], [(-1, [(33, 1)])]]),
   ([1,4], [[], []]),
   ([1,5], [[], []]),
   ([1,6], [[], [(1, [(33, 1)])]]),
   ([1,7], [[], [(-1, [(33, 1)])]]),
   ([2,3], [[], []]),
   ([2,4], [[], []]),
   ([2,5], [[], [(-1, [(33, 1)])]]),
   ([2,6], [[], []]),
   ([2,7], [[], []]),
   ([3,4], [[], [(1, [(33, 1)])]]),
   ([3,5], [[], []]),
   ([3,6], [[], []]),
   ([3,7], [[], [(-1, [(33, 1)])]]),
   ([4,5], [[], []]),
   ([4,6], [[], [(-1, [(33, 1)])]]),
   ([4,7], [[], [(1, [(33, 1)])]]),
   ([5,6], [[], []]),
   ([5,7], [[], [(1, [(33, 1)])]]),
   ([6,7], [[], [(1, [(33, 1)])]]),
   ([0,1,2], [[], [], [(-1, [(19, 1)])]]),
   ([0,1,3], [[], [], [(-1, [(19, 1)])]]),
   ([0,1,4], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([0,1,5], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([0,1,6], [[], [], [(1, [(19, 1)])]]),
   ([0,1,7], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([0,2,3], [[], [], [(-1, [(19, 1)])]]),
   ([0,2,4], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([0,2,5], [[], [], [(1, [(19, 1)])]]),
   ([0,2,6], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([0,2,7], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([0,3,4], [[], [], [(1, [(19, 1)])]]),
   ([0,3,5], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([0,3,6], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([0,3,7], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([0,4,5], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([0,4,6], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([0,4,7], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([0,5,6], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([0,5,7], [[], [], [(2, [(7, 1)]), (3, [(19, 1)]), (-1, [(33, 2)])]]),
   ([0,6,7], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([1,2,3], [[], [], [(1, [(19, 1)])]]),
   ([1,2,4], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([1,2,5], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([1,2,6], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([1,2,7], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([1,3,4], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([1,3,5], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([1,3,6], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([1,3,7], [[], [], [(2, [(7, 1)]), (3, [(19, 1)]), (1, [(33, 2)])]]),
   ([1,4,5], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([1,4,6], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([1,4,7], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([1,5,6], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([1,5,7], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([1,6,7], [[], [], [(-3, [(7, 1)]), (-4, [(19, 1)]), (-1, [(33, 2)])]]),
   ([2,3,4], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([2,3,5], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([2,3,6], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([2,3,7], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([2,4,5], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([2,4,6], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([2,4,7], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([2,5,6], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([2,5,7], [[], [], [(-3, [(7, 1)]), (-4, [(19, 1)]), (1, [(33, 2)])]]),
   ([2,6,7], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([3,4,5], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([3,4,6], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([3,4,7], [[], [], [(-3, [(7, 1)]), (-4, [(19, 1)]), (-1, [(33, 2)])]]),
   ([3,5,6], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([3,5,7], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([3,6,7], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([4,5,6], [[], [], [(-3, [(7, 1)]), (-4, [(19, 1)])]]),
   ([4,5,7], [[], [], [(3, [(7, 1)]), (4, [(19, 1)])]]),
   ([4,6,7], [[], [], [(3, [(7, 1)]), (4, [(19, 1)]), (1, [(33, 2)])]]),
   ([5,6,7], [[], [], [(3, [(7, 1)]), (4, [(19, 1)])]]),
   ([0,1,2,3], [[], [], [], [(1, [(271, 1)])]]),
   ([0,1,2,4], [[], [], [], [(1, [(279, 1)])]]),
   ([0,1,2,5], [[], [], [], [(1, [(295, 1)])]]),
   ([0,1,2,6], [[], [], [], [(1, [(327, 1)])]]),
   ([0,1,2,7], [[], [], [], [(1, [(391, 1)])]]),
   ([0,1,3,4], [[], [], [], [(1, [(283, 1)])]]),
   ([0,1,3,5], [[], [], [], [(1, [(299, 1)])]]),
   ([0,1,3,6], [[], [], [], [(1, [(331, 1)])]]),
   ([0,1,3,7], [[], [], [], [(1, [(395, 1)])]]),
   ([0,1,4,5], [[], [], [], [(1, [(307, 1)])]]),
   ([0,1,4,6], [[], [], [], [(1, [(339, 1)])]]),
   ([0,1,4,7], [[], [], [], [(1, [(403, 1)])]]),
   ([0,1,5,6], [[], [], [], [(1, [(355, 1)])]]),
   ([0,1,5,7], [[], [], [], [(1, [(419, 1)])]]),
   ([0,1,6,7], [[], [], [], [(1, [(451, 1)])]]),
   ([0,2,3,4], [[], [], [], [(1, [(285, 1)])]]),
   ([0,2,3,5], [[], [], [], [(1, [(301, 1)])]]),
   ([0,2,3,6], [[], [], [], [(1, [(333, 1)])]]),
   ([0,2,3,7], [[], [], [], [(1, [(397, 1)])]]),
   ([0,2,4,5], [[], [], [], [(1, [(309, 1)])]]),
   ([0,2,4,6], [[], [], [], [(1, [(341, 1)])]]),
   ([0,2,4,7], [[], [], [], [(1, [(405, 1)])]]),
   ([0,2,5,6], [[], [], [], [(1, [(357, 1)])]]),
   ([0,2,5,7], [[], [], [], [(1, [(421, 1)])]]),
   ([0,2,6,7], [[], [], [], [(1, [(453, 1)])]]),
   ([0,3,4,5], [[], [], [], [(1, [(313, 1)])]]),
   ([0,3,4,6], [[], [], [], [(1, [(345, 1)])]]),
   ([0,3,4,7], [[], [], [], [(1, [(409, 1)])]]),
   ([0,3,5,6], [[], [], [], [(1, [(361, 1)])]]),
   ([0,3,5,7], [[], [], [], [(1, [(425, 1)])]]),
   ([0,3,6,7], [[], [], [], [(1, [(457, 1)])]]),
   ([0,4,5,6], [[], [], [], [(1, [(369, 1)])]]),
   ([0,4,5,7], [[], [], [], [(1, [(433, 1)])]]),
   ([0,4,6,7], [[], [], [], [(1, [(465, 1)])]]),
   ([0,5,6,7], [[], [], [], [(1, [(481, 1)])]]),
   ([1,2,3,4], [[], [], [], [(1, [(286, 1)])]]),
   ([1,2,3,5], [[], [], [], [(1, [(302, 1)])]]),
   ([1,2,3,6], [[], [], [], [(1, [(334, 1)])]]),
   ([1,2,3,7], [[], [], [], [(1, [(398, 1)])]]),
   ([1,2,4,5], [[], [], [], [(1, [(310, 1)])]]),
   ([1,2,4,6], [[], [], [], [(1, [(342, 1)])]]),
   ([1,2,4,7], [[], [], [], [(1, [(406, 1)])]]),
   ([1,2,5,6], [[], [], [], [(1, [(358, 1)])]]),
   ([1,2,5,7], [[], [], [], [(1, [(422, 1)])]]),
   ([1,2,6,7], [[], [], [], [(1, [(454, 1)])]]),
   ([1,3,4,5], [[], [], [], [(1, [(314, 1)])]]),
   ([1,3,4,6], [[], [], [], [(1, [(346, 1)])]]),
   ([1,3,4,7], [[], [], [], [(1, [(410, 1)])]]),
   ([1,3,5,6], [[], [], [], [(1, [(362, 1)])]]),
   ([1,3,5,7], [[], [], [], [(1, [(426, 1)])]]),
   ([1,3,6,7], [[], [], [], [(1, [(458, 1)])]]),
   ([1,4,5,6], [[], [], [], [(1, [(370, 1)])]]),
   ([1,4,5,7], [[], [], [], [(1, [(434, 1)])]]),
   ([1,4,6,7], [[], [], [], [(1, [(466, 1)])]]),
   ([1,5,6,7], [[], [], [], [(1, [(482, 1)])]]),
   ([2,3,4,5], [[], [], [], [(1, [(316, 1)])]]),
   ([2,3,4,6], [[], [], [], [(1, [(348, 1)])]]),
   ([2,3,4,7], [[], [], [], [(1, [(412, 1)])]]),
   ([2,3,5,6], [[], [], [], [(1, [(364, 1)])]]),
   ([2,3,5,7], [[], [], [], [(1, [(428, 1)])]]),
   ([2,3,6,7], [[], [], [], [(1, [(460, 1)])]]),
   ([2,4,5,6], [[], [], [], [(1, [(372, 1)])]]),
   ([2,4,5,7], [[], [], [], [(1, [(436, 1)])]]),
   ([2,4,6,7], [[], [], [], [(1, [(468, 1)])]]),
   ([2,5,6,7], [[], [], [], [(1, [(484, 1)])]]),
   ([3,4,5,6], [[], [], [], [(1, [(376, 1)])]]),
   ([3,4,5,7], [[], [], [], [(1, [(440, 1)])]]),
   ([3,4,6,7], [[], [], [], [(1, [(472, 1)])]]),
   ([3,5,6,7], [[], [], [], [(1, [(488, 1)])]]),
   ([4,5,6,7], [[], [], [], [(1, [(496, 1)])]])]
private theorem memoFamily3_up_eq : dilFam 3 (famOfU (frameSigns .e) (eMixedTable)) = memoFamily3_up := by decide +kernel

private def memoFamily4_lo : List (List (Fin 8) × TS) :=
  [([0], [[(-1, [])]]),
   ([1], [[(1, [])]]),
   ([2], [[(1, [])]]),
   ([3], [[(1, [])]]),
   ([4], [[(-1, [])]]),
   ([5], [[(-1, [])]]),
   ([6], [[(-1, [])]]),
   ([7], [[(1, [])]]),
   ([0,1], [[], []]),
   ([0,2], [[], []]),
   ([0,3], [[], []]),
   ([0,4], [[], []]),
   ([0,5], [[], []]),
   ([0,6], [[], []]),
   ([0,7], [[], []]),
   ([1,2], [[], []]),
   ([1,3], [[], []]),
   ([1,4], [[], []]),
   ([1,5], [[], []]),
   ([1,6], [[], []]),
   ([1,7], [[], []]),
   ([2,3], [[], []]),
   ([2,4], [[], []]),
   ([2,5], [[], []]),
   ([2,6], [[], []]),
   ([2,7], [[], []]),
   ([3,4], [[], []]),
   ([3,5], [[], []]),
   ([3,6], [[], []]),
   ([3,7], [[], []]),
   ([4,5], [[], []]),
   ([4,6], [[], []]),
   ([4,7], [[], []]),
   ([5,6], [[], []]),
   ([5,7], [[], []]),
   ([6,7], [[], []]),
   ([0,1,2], [[], [], [(1, [(7, 1)])]]),
   ([0,1,3], [[], [], [(1, [(7, 1)])]]),
   ([0,1,4], [[], [], [(1, [(19, 1)])]]),
   ([0,1,5], [[], [], [(1, [(19, 1)])]]),
   ([0,1,6], [[], [], [(-1, [(7, 1)])]]),
   ([0,1,7], [[], [], [(-1, [(19, 1)])]]),
   ([0,2,3], [[], [], [(1, [(7, 1)])]]),
   ([0,2,4], [[], [], [(1, [(19, 1)])]]),
   ([0,2,5], [[], [], [(-1, [(7, 1)])]]),
   ([0,2,6], [[], [], [(1, [(19, 1)])]]),
   ([0,2,7], [[], [], [(-1, [(19, 1)])]]),
   ([0,3,4], [[], [], [(-1, [(7, 1)])]]),
   ([0,3,5], [[], [], [(1, [(19, 1)])]]),
   ([0,3,6], [[], [], [(1, [(19, 1)])]]),
   ([0,3,7], [[], [], [(-1, [(19, 1)])]]),
   ([0,4,5], [[], [], [(-1, [(19, 1)])]]),
   ([0,4,6], [[], [], [(-1, [(19, 1)])]]),
   ([0,4,7], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([0,5,6], [[], [], [(-1, [(19, 1)])]]),
   ([0,5,7], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([0,6,7], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([1,2,3], [[], [], [(-1, [(7, 1)])]]),
   ([1,2,4], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([1,2,5], [[], [], [(-1, [(19, 1)])]]),
   ([1,2,6], [[], [], [(-1, [(19, 1)])]]),
   ([1,2,7], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([1,3,4], [[], [], [(-1, [(19, 1)])]]),
   ([1,3,5], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([1,3,6], [[], [], [(-1, [(19, 1)])]]),
   ([1,3,7], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([1,4,5], [[], [], [(1, [(19, 1)])]]),
   ([1,4,6], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([1,4,7], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([1,5,6], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([1,5,7], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([1,6,7], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([2,3,4], [[], [], [(-1, [(19, 1)])]]),
   ([2,3,5], [[], [], [(-1, [(19, 1)])]]),
   ([2,3,6], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([2,3,7], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([2,4,5], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([2,4,6], [[], [], [(1, [(19, 1)])]]),
   ([2,4,7], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([2,5,6], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([2,5,7], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([2,6,7], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([3,4,5], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([3,4,6], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([3,4,7], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([3,5,6], [[], [], [(1, [(19, 1)])]]),
   ([3,5,7], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([3,6,7], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([4,5,6], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([4,5,7], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([4,6,7], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([5,6,7], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([0,1,2,3], [[], [], [], [(1, [(15, 1)])]]),
   ([0,1,2,4], [[], [], [], [(1, [(23, 1)])]]),
   ([0,1,2,5], [[], [], [], [(1, [(39, 1)])]]),
   ([0,1,2,6], [[], [], [], [(1, [(71, 1)])]]),
   ([0,1,2,7], [[], [], [], [(1, [(135, 1)])]]),
   ([0,1,3,4], [[], [], [], [(1, [(27, 1)])]]),
   ([0,1,3,5], [[], [], [], [(1, [(43, 1)])]]),
   ([0,1,3,6], [[], [], [], [(1, [(75, 1)])]]),
   ([0,1,3,7], [[], [], [], [(1, [(139, 1)])]]),
   ([0,1,4,5], [[], [], [], [(1, [(51, 1)])]]),
   ([0,1,4,6], [[], [], [], [(1, [(83, 1)])]]),
   ([0,1,4,7], [[], [], [], [(1, [(147, 1)])]]),
   ([0,1,5,6], [[], [], [], [(1, [(99, 1)])]]),
   ([0,1,5,7], [[], [], [], [(1, [(163, 1)])]]),
   ([0,1,6,7], [[], [], [], [(1, [(195, 1)])]]),
   ([0,2,3,4], [[], [], [], [(1, [(29, 1)])]]),
   ([0,2,3,5], [[], [], [], [(1, [(45, 1)])]]),
   ([0,2,3,6], [[], [], [], [(1, [(77, 1)])]]),
   ([0,2,3,7], [[], [], [], [(1, [(141, 1)])]]),
   ([0,2,4,5], [[], [], [], [(1, [(53, 1)])]]),
   ([0,2,4,6], [[], [], [], [(1, [(85, 1)])]]),
   ([0,2,4,7], [[], [], [], [(1, [(149, 1)])]]),
   ([0,2,5,6], [[], [], [], [(1, [(101, 1)])]]),
   ([0,2,5,7], [[], [], [], [(1, [(165, 1)])]]),
   ([0,2,6,7], [[], [], [], [(1, [(197, 1)])]]),
   ([0,3,4,5], [[], [], [], [(1, [(57, 1)])]]),
   ([0,3,4,6], [[], [], [], [(1, [(89, 1)])]]),
   ([0,3,4,7], [[], [], [], [(1, [(153, 1)])]]),
   ([0,3,5,6], [[], [], [], [(1, [(105, 1)])]]),
   ([0,3,5,7], [[], [], [], [(1, [(169, 1)])]]),
   ([0,3,6,7], [[], [], [], [(1, [(201, 1)])]]),
   ([0,4,5,6], [[], [], [], [(1, [(113, 1)])]]),
   ([0,4,5,7], [[], [], [], [(1, [(177, 1)])]]),
   ([0,4,6,7], [[], [], [], [(1, [(209, 1)])]]),
   ([0,5,6,7], [[], [], [], [(1, [(225, 1)])]]),
   ([1,2,3,4], [[], [], [], [(1, [(30, 1)])]]),
   ([1,2,3,5], [[], [], [], [(1, [(46, 1)])]]),
   ([1,2,3,6], [[], [], [], [(1, [(78, 1)])]]),
   ([1,2,3,7], [[], [], [], [(1, [(142, 1)])]]),
   ([1,2,4,5], [[], [], [], [(1, [(54, 1)])]]),
   ([1,2,4,6], [[], [], [], [(1, [(86, 1)])]]),
   ([1,2,4,7], [[], [], [], [(1, [(150, 1)])]]),
   ([1,2,5,6], [[], [], [], [(1, [(102, 1)])]]),
   ([1,2,5,7], [[], [], [], [(1, [(166, 1)])]]),
   ([1,2,6,7], [[], [], [], [(1, [(198, 1)])]]),
   ([1,3,4,5], [[], [], [], [(1, [(58, 1)])]]),
   ([1,3,4,6], [[], [], [], [(1, [(90, 1)])]]),
   ([1,3,4,7], [[], [], [], [(1, [(154, 1)])]]),
   ([1,3,5,6], [[], [], [], [(1, [(106, 1)])]]),
   ([1,3,5,7], [[], [], [], [(1, [(170, 1)])]]),
   ([1,3,6,7], [[], [], [], [(1, [(202, 1)])]]),
   ([1,4,5,6], [[], [], [], [(1, [(114, 1)])]]),
   ([1,4,5,7], [[], [], [], [(1, [(178, 1)])]]),
   ([1,4,6,7], [[], [], [], [(1, [(210, 1)])]]),
   ([1,5,6,7], [[], [], [], [(1, [(226, 1)])]]),
   ([2,3,4,5], [[], [], [], [(1, [(60, 1)])]]),
   ([2,3,4,6], [[], [], [], [(1, [(92, 1)])]]),
   ([2,3,4,7], [[], [], [], [(1, [(156, 1)])]]),
   ([2,3,5,6], [[], [], [], [(1, [(108, 1)])]]),
   ([2,3,5,7], [[], [], [], [(1, [(172, 1)])]]),
   ([2,3,6,7], [[], [], [], [(1, [(204, 1)])]]),
   ([2,4,5,6], [[], [], [], [(1, [(116, 1)])]]),
   ([2,4,5,7], [[], [], [], [(1, [(180, 1)])]]),
   ([2,4,6,7], [[], [], [], [(1, [(212, 1)])]]),
   ([2,5,6,7], [[], [], [], [(1, [(228, 1)])]]),
   ([3,4,5,6], [[], [], [], [(1, [(120, 1)])]]),
   ([3,4,5,7], [[], [], [], [(1, [(184, 1)])]]),
   ([3,4,6,7], [[], [], [], [(1, [(216, 1)])]]),
   ([3,5,6,7], [[], [], [], [(1, [(232, 1)])]]),
   ([4,5,6,7], [[], [], [], [(1, [(240, 1)])]]),
   ([0,1,2,3,4], [[], [], [], [], [(1, [(31, 1)])]]),
   ([0,1,2,3,5], [[], [], [], [], [(1, [(47, 1)])]]),
   ([0,1,2,3,6], [[], [], [], [], [(1, [(79, 1)])]]),
   ([0,1,2,3,7], [[], [], [], [], [(1, [(143, 1)])]]),
   ([0,1,2,4,5], [[], [], [], [], [(1, [(55, 1)])]]),
   ([0,1,2,4,6], [[], [], [], [], [(1, [(87, 1)])]]),
   ([0,1,2,4,7], [[], [], [], [], [(1, [(151, 1)])]]),
   ([0,1,2,5,6], [[], [], [], [], [(1, [(103, 1)])]]),
   ([0,1,2,5,7], [[], [], [], [], [(1, [(167, 1)])]]),
   ([0,1,2,6,7], [[], [], [], [], [(1, [(199, 1)])]]),
   ([0,1,3,4,5], [[], [], [], [], [(1, [(59, 1)])]]),
   ([0,1,3,4,6], [[], [], [], [], [(1, [(91, 1)])]]),
   ([0,1,3,4,7], [[], [], [], [], [(1, [(155, 1)])]]),
   ([0,1,3,5,6], [[], [], [], [], [(1, [(107, 1)])]]),
   ([0,1,3,5,7], [[], [], [], [], [(1, [(171, 1)])]]),
   ([0,1,3,6,7], [[], [], [], [], [(1, [(203, 1)])]]),
   ([0,1,4,5,6], [[], [], [], [], [(1, [(115, 1)])]]),
   ([0,1,4,5,7], [[], [], [], [], [(1, [(179, 1)])]]),
   ([0,1,4,6,7], [[], [], [], [], [(1, [(211, 1)])]]),
   ([0,1,5,6,7], [[], [], [], [], [(1, [(227, 1)])]]),
   ([0,2,3,4,5], [[], [], [], [], [(1, [(61, 1)])]]),
   ([0,2,3,4,6], [[], [], [], [], [(1, [(93, 1)])]]),
   ([0,2,3,4,7], [[], [], [], [], [(1, [(157, 1)])]]),
   ([0,2,3,5,6], [[], [], [], [], [(1, [(109, 1)])]]),
   ([0,2,3,5,7], [[], [], [], [], [(1, [(173, 1)])]]),
   ([0,2,3,6,7], [[], [], [], [], [(1, [(205, 1)])]]),
   ([0,2,4,5,6], [[], [], [], [], [(1, [(117, 1)])]]),
   ([0,2,4,5,7], [[], [], [], [], [(1, [(181, 1)])]]),
   ([0,2,4,6,7], [[], [], [], [], [(1, [(213, 1)])]]),
   ([0,2,5,6,7], [[], [], [], [], [(1, [(229, 1)])]]),
   ([0,3,4,5,6], [[], [], [], [], [(1, [(121, 1)])]]),
   ([0,3,4,5,7], [[], [], [], [], [(1, [(185, 1)])]]),
   ([0,3,4,6,7], [[], [], [], [], [(1, [(217, 1)])]]),
   ([0,3,5,6,7], [[], [], [], [], [(1, [(233, 1)])]]),
   ([0,4,5,6,7], [[], [], [], [], [(1, [(241, 1)])]]),
   ([1,2,3,4,5], [[], [], [], [], [(1, [(62, 1)])]]),
   ([1,2,3,4,6], [[], [], [], [], [(1, [(94, 1)])]]),
   ([1,2,3,4,7], [[], [], [], [], [(1, [(158, 1)])]]),
   ([1,2,3,5,6], [[], [], [], [], [(1, [(110, 1)])]]),
   ([1,2,3,5,7], [[], [], [], [], [(1, [(174, 1)])]]),
   ([1,2,3,6,7], [[], [], [], [], [(1, [(206, 1)])]]),
   ([1,2,4,5,6], [[], [], [], [], [(1, [(118, 1)])]]),
   ([1,2,4,5,7], [[], [], [], [], [(1, [(182, 1)])]]),
   ([1,2,4,6,7], [[], [], [], [], [(1, [(214, 1)])]]),
   ([1,2,5,6,7], [[], [], [], [], [(1, [(230, 1)])]]),
   ([1,3,4,5,6], [[], [], [], [], [(1, [(122, 1)])]]),
   ([1,3,4,5,7], [[], [], [], [], [(1, [(186, 1)])]]),
   ([1,3,4,6,7], [[], [], [], [], [(1, [(218, 1)])]]),
   ([1,3,5,6,7], [[], [], [], [], [(1, [(234, 1)])]]),
   ([1,4,5,6,7], [[], [], [], [], [(1, [(242, 1)])]]),
   ([2,3,4,5,6], [[], [], [], [], [(1, [(124, 1)])]]),
   ([2,3,4,5,7], [[], [], [], [], [(1, [(188, 1)])]]),
   ([2,3,4,6,7], [[], [], [], [], [(1, [(220, 1)])]]),
   ([2,3,5,6,7], [[], [], [], [], [(1, [(236, 1)])]]),
   ([2,4,5,6,7], [[], [], [], [], [(1, [(244, 1)])]]),
   ([3,4,5,6,7], [[], [], [], [], [(1, [(248, 1)])]])]
private theorem memoFamily4_lo_eq : dilFam 4 (famOf (frameSigns .e) (pureCubicTable .e)) = memoFamily4_lo := by decide +kernel

private def memoFamily4_up : List (List (Fin 8) × TS) :=
  [([0], [[(-1, [])]]),
   ([1], [[(1, [])]]),
   ([2], [[(1, [])]]),
   ([3], [[(1, [])]]),
   ([4], [[(-1, [])]]),
   ([5], [[(-1, [])]]),
   ([6], [[(-1, [])]]),
   ([7], [[(1, [])]]),
   ([0,1], [[], []]),
   ([0,2], [[], []]),
   ([0,3], [[], []]),
   ([0,4], [[], []]),
   ([0,5], [[], []]),
   ([0,6], [[], []]),
   ([0,7], [[], []]),
   ([1,2], [[], []]),
   ([1,3], [[], []]),
   ([1,4], [[], []]),
   ([1,5], [[], []]),
   ([1,6], [[], []]),
   ([1,7], [[], []]),
   ([2,3], [[], []]),
   ([2,4], [[], []]),
   ([2,5], [[], []]),
   ([2,6], [[], []]),
   ([2,7], [[], []]),
   ([3,4], [[], []]),
   ([3,5], [[], []]),
   ([3,6], [[], []]),
   ([3,7], [[], []]),
   ([4,5], [[], []]),
   ([4,6], [[], []]),
   ([4,7], [[], []]),
   ([5,6], [[], []]),
   ([5,7], [[], []]),
   ([6,7], [[], []]),
   ([0,1,2], [[], [], [(-1, [(19, 1)])]]),
   ([0,1,3], [[], [], [(-1, [(19, 1)])]]),
   ([0,1,4], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([0,1,5], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([0,1,6], [[], [], [(1, [(19, 1)])]]),
   ([0,1,7], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([0,2,3], [[], [], [(-1, [(19, 1)])]]),
   ([0,2,4], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([0,2,5], [[], [], [(1, [(19, 1)])]]),
   ([0,2,6], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([0,2,7], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([0,3,4], [[], [], [(1, [(19, 1)])]]),
   ([0,3,5], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([0,3,6], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([0,3,7], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([0,4,5], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([0,4,6], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([0,4,7], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([0,5,6], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([0,5,7], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([0,6,7], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([1,2,3], [[], [], [(1, [(19, 1)])]]),
   ([1,2,4], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([1,2,5], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([1,2,6], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([1,2,7], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([1,3,4], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([1,3,5], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([1,3,6], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([1,3,7], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([1,4,5], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([1,4,6], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([1,4,7], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([1,5,6], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([1,5,7], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([1,6,7], [[], [], [(-3, [(7, 1)]), (-4, [(19, 1)])]]),
   ([2,3,4], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([2,3,5], [[], [], [(-1, [(7, 1)]), (-2, [(19, 1)])]]),
   ([2,3,6], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([2,3,7], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([2,4,5], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([2,4,6], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([2,4,7], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([2,5,6], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([2,5,7], [[], [], [(-3, [(7, 1)]), (-4, [(19, 1)])]]),
   ([2,6,7], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([3,4,5], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([3,4,6], [[], [], [(2, [(7, 1)]), (3, [(19, 1)])]]),
   ([3,4,7], [[], [], [(-3, [(7, 1)]), (-4, [(19, 1)])]]),
   ([3,5,6], [[], [], [(1, [(7, 1)]), (2, [(19, 1)])]]),
   ([3,5,7], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([3,6,7], [[], [], [(-2, [(7, 1)]), (-3, [(19, 1)])]]),
   ([4,5,6], [[], [], [(-3, [(7, 1)]), (-4, [(19, 1)])]]),
   ([4,5,7], [[], [], [(3, [(7, 1)]), (4, [(19, 1)])]]),
   ([4,6,7], [[], [], [(3, [(7, 1)]), (4, [(19, 1)])]]),
   ([5,6,7], [[], [], [(3, [(7, 1)]), (4, [(19, 1)])]]),
   ([0,1,2,3], [[], [], [], [(1, [(271, 1)])]]),
   ([0,1,2,4], [[], [], [], [(1, [(279, 1)])]]),
   ([0,1,2,5], [[], [], [], [(1, [(295, 1)])]]),
   ([0,1,2,6], [[], [], [], [(1, [(327, 1)])]]),
   ([0,1,2,7], [[], [], [], [(1, [(391, 1)])]]),
   ([0,1,3,4], [[], [], [], [(1, [(283, 1)])]]),
   ([0,1,3,5], [[], [], [], [(1, [(299, 1)])]]),
   ([0,1,3,6], [[], [], [], [(1, [(331, 1)])]]),
   ([0,1,3,7], [[], [], [], [(1, [(395, 1)])]]),
   ([0,1,4,5], [[], [], [], [(1, [(307, 1)])]]),
   ([0,1,4,6], [[], [], [], [(1, [(339, 1)])]]),
   ([0,1,4,7], [[], [], [], [(1, [(403, 1)])]]),
   ([0,1,5,6], [[], [], [], [(1, [(355, 1)])]]),
   ([0,1,5,7], [[], [], [], [(1, [(419, 1)])]]),
   ([0,1,6,7], [[], [], [], [(1, [(451, 1)])]]),
   ([0,2,3,4], [[], [], [], [(1, [(285, 1)])]]),
   ([0,2,3,5], [[], [], [], [(1, [(301, 1)])]]),
   ([0,2,3,6], [[], [], [], [(1, [(333, 1)])]]),
   ([0,2,3,7], [[], [], [], [(1, [(397, 1)])]]),
   ([0,2,4,5], [[], [], [], [(1, [(309, 1)])]]),
   ([0,2,4,6], [[], [], [], [(1, [(341, 1)])]]),
   ([0,2,4,7], [[], [], [], [(1, [(405, 1)])]]),
   ([0,2,5,6], [[], [], [], [(1, [(357, 1)])]]),
   ([0,2,5,7], [[], [], [], [(1, [(421, 1)])]]),
   ([0,2,6,7], [[], [], [], [(1, [(453, 1)])]]),
   ([0,3,4,5], [[], [], [], [(1, [(313, 1)])]]),
   ([0,3,4,6], [[], [], [], [(1, [(345, 1)])]]),
   ([0,3,4,7], [[], [], [], [(1, [(409, 1)])]]),
   ([0,3,5,6], [[], [], [], [(1, [(361, 1)])]]),
   ([0,3,5,7], [[], [], [], [(1, [(425, 1)])]]),
   ([0,3,6,7], [[], [], [], [(1, [(457, 1)])]]),
   ([0,4,5,6], [[], [], [], [(1, [(369, 1)])]]),
   ([0,4,5,7], [[], [], [], [(1, [(433, 1)])]]),
   ([0,4,6,7], [[], [], [], [(1, [(465, 1)])]]),
   ([0,5,6,7], [[], [], [], [(1, [(481, 1)])]]),
   ([1,2,3,4], [[], [], [], [(1, [(286, 1)])]]),
   ([1,2,3,5], [[], [], [], [(1, [(302, 1)])]]),
   ([1,2,3,6], [[], [], [], [(1, [(334, 1)])]]),
   ([1,2,3,7], [[], [], [], [(1, [(398, 1)])]]),
   ([1,2,4,5], [[], [], [], [(1, [(310, 1)])]]),
   ([1,2,4,6], [[], [], [], [(1, [(342, 1)])]]),
   ([1,2,4,7], [[], [], [], [(1, [(406, 1)])]]),
   ([1,2,5,6], [[], [], [], [(1, [(358, 1)])]]),
   ([1,2,5,7], [[], [], [], [(1, [(422, 1)])]]),
   ([1,2,6,7], [[], [], [], [(1, [(454, 1)])]]),
   ([1,3,4,5], [[], [], [], [(1, [(314, 1)])]]),
   ([1,3,4,6], [[], [], [], [(1, [(346, 1)])]]),
   ([1,3,4,7], [[], [], [], [(1, [(410, 1)])]]),
   ([1,3,5,6], [[], [], [], [(1, [(362, 1)])]]),
   ([1,3,5,7], [[], [], [], [(1, [(426, 1)])]]),
   ([1,3,6,7], [[], [], [], [(1, [(458, 1)])]]),
   ([1,4,5,6], [[], [], [], [(1, [(370, 1)])]]),
   ([1,4,5,7], [[], [], [], [(1, [(434, 1)])]]),
   ([1,4,6,7], [[], [], [], [(1, [(466, 1)])]]),
   ([1,5,6,7], [[], [], [], [(1, [(482, 1)])]]),
   ([2,3,4,5], [[], [], [], [(1, [(316, 1)])]]),
   ([2,3,4,6], [[], [], [], [(1, [(348, 1)])]]),
   ([2,3,4,7], [[], [], [], [(1, [(412, 1)])]]),
   ([2,3,5,6], [[], [], [], [(1, [(364, 1)])]]),
   ([2,3,5,7], [[], [], [], [(1, [(428, 1)])]]),
   ([2,3,6,7], [[], [], [], [(1, [(460, 1)])]]),
   ([2,4,5,6], [[], [], [], [(1, [(372, 1)])]]),
   ([2,4,5,7], [[], [], [], [(1, [(436, 1)])]]),
   ([2,4,6,7], [[], [], [], [(1, [(468, 1)])]]),
   ([2,5,6,7], [[], [], [], [(1, [(484, 1)])]]),
   ([3,4,5,6], [[], [], [], [(1, [(376, 1)])]]),
   ([3,4,5,7], [[], [], [], [(1, [(440, 1)])]]),
   ([3,4,6,7], [[], [], [], [(1, [(472, 1)])]]),
   ([3,5,6,7], [[], [], [], [(1, [(488, 1)])]]),
   ([4,5,6,7], [[], [], [], [(1, [(496, 1)])]]),
   ([0,1,2,3,4], [[], [], [], [], [(1, [(287, 1)])]]),
   ([0,1,2,3,5], [[], [], [], [], [(1, [(303, 1)])]]),
   ([0,1,2,3,6], [[], [], [], [], [(1, [(335, 1)])]]),
   ([0,1,2,3,7], [[], [], [], [], [(1, [(399, 1)])]]),
   ([0,1,2,4,5], [[], [], [], [], [(1, [(311, 1)])]]),
   ([0,1,2,4,6], [[], [], [], [], [(1, [(343, 1)])]]),
   ([0,1,2,4,7], [[], [], [], [], [(1, [(407, 1)])]]),
   ([0,1,2,5,6], [[], [], [], [], [(1, [(359, 1)])]]),
   ([0,1,2,5,7], [[], [], [], [], [(1, [(423, 1)])]]),
   ([0,1,2,6,7], [[], [], [], [], [(1, [(455, 1)])]]),
   ([0,1,3,4,5], [[], [], [], [], [(1, [(315, 1)])]]),
   ([0,1,3,4,6], [[], [], [], [], [(1, [(347, 1)])]]),
   ([0,1,3,4,7], [[], [], [], [], [(1, [(411, 1)])]]),
   ([0,1,3,5,6], [[], [], [], [], [(1, [(363, 1)])]]),
   ([0,1,3,5,7], [[], [], [], [], [(1, [(427, 1)])]]),
   ([0,1,3,6,7], [[], [], [], [], [(1, [(459, 1)])]]),
   ([0,1,4,5,6], [[], [], [], [], [(1, [(371, 1)])]]),
   ([0,1,4,5,7], [[], [], [], [], [(1, [(435, 1)])]]),
   ([0,1,4,6,7], [[], [], [], [], [(1, [(467, 1)])]]),
   ([0,1,5,6,7], [[], [], [], [], [(1, [(483, 1)])]]),
   ([0,2,3,4,5], [[], [], [], [], [(1, [(317, 1)])]]),
   ([0,2,3,4,6], [[], [], [], [], [(1, [(349, 1)])]]),
   ([0,2,3,4,7], [[], [], [], [], [(1, [(413, 1)])]]),
   ([0,2,3,5,6], [[], [], [], [], [(1, [(365, 1)])]]),
   ([0,2,3,5,7], [[], [], [], [], [(1, [(429, 1)])]]),
   ([0,2,3,6,7], [[], [], [], [], [(1, [(461, 1)])]]),
   ([0,2,4,5,6], [[], [], [], [], [(1, [(373, 1)])]]),
   ([0,2,4,5,7], [[], [], [], [], [(1, [(437, 1)])]]),
   ([0,2,4,6,7], [[], [], [], [], [(1, [(469, 1)])]]),
   ([0,2,5,6,7], [[], [], [], [], [(1, [(485, 1)])]]),
   ([0,3,4,5,6], [[], [], [], [], [(1, [(377, 1)])]]),
   ([0,3,4,5,7], [[], [], [], [], [(1, [(441, 1)])]]),
   ([0,3,4,6,7], [[], [], [], [], [(1, [(473, 1)])]]),
   ([0,3,5,6,7], [[], [], [], [], [(1, [(489, 1)])]]),
   ([0,4,5,6,7], [[], [], [], [], [(1, [(497, 1)])]]),
   ([1,2,3,4,5], [[], [], [], [], [(1, [(318, 1)])]]),
   ([1,2,3,4,6], [[], [], [], [], [(1, [(350, 1)])]]),
   ([1,2,3,4,7], [[], [], [], [], [(1, [(414, 1)])]]),
   ([1,2,3,5,6], [[], [], [], [], [(1, [(366, 1)])]]),
   ([1,2,3,5,7], [[], [], [], [], [(1, [(430, 1)])]]),
   ([1,2,3,6,7], [[], [], [], [], [(1, [(462, 1)])]]),
   ([1,2,4,5,6], [[], [], [], [], [(1, [(374, 1)])]]),
   ([1,2,4,5,7], [[], [], [], [], [(1, [(438, 1)])]]),
   ([1,2,4,6,7], [[], [], [], [], [(1, [(470, 1)])]]),
   ([1,2,5,6,7], [[], [], [], [], [(1, [(486, 1)])]]),
   ([1,3,4,5,6], [[], [], [], [], [(1, [(378, 1)])]]),
   ([1,3,4,5,7], [[], [], [], [], [(1, [(442, 1)])]]),
   ([1,3,4,6,7], [[], [], [], [], [(1, [(474, 1)])]]),
   ([1,3,5,6,7], [[], [], [], [], [(1, [(490, 1)])]]),
   ([1,4,5,6,7], [[], [], [], [], [(1, [(498, 1)])]]),
   ([2,3,4,5,6], [[], [], [], [], [(1, [(380, 1)])]]),
   ([2,3,4,5,7], [[], [], [], [], [(1, [(444, 1)])]]),
   ([2,3,4,6,7], [[], [], [], [], [(1, [(476, 1)])]]),
   ([2,3,5,6,7], [[], [], [], [], [(1, [(492, 1)])]]),
   ([2,4,5,6,7], [[], [], [], [], [(1, [(500, 1)])]]),
   ([3,4,5,6,7], [[], [], [], [], [(1, [(504, 1)])]])]
private theorem memoFamily4_up_eq : dilFam 4 (famOfU (frameSigns .e) (pureCubicTable .e)) = memoFamily4_up := by decide +kernel

private def memoFamily5_lo : List (List (Fin 8) × TS) :=
  [([0], [[(-1, [])]]),
   ([1], [[(1, [])]]),
   ([2], [[(1, [])]]),
   ([3], [[(1, [])]]),
   ([4], [[(-1, [])]]),
   ([5], [[(-1, [])]]),
   ([6], [[(-1, [])]]),
   ([7], [[(1, [])]]),
   ([0,1], [[], []]),
   ([0,2], [[], [(1, [(5, 1)])]]),
   ([0,3], [[], [(1, [(9, 1)])]]),
   ([0,4], [[], []]),
   ([0,5], [[], [(1, [(33, 1)])]]),
   ([0,6], [[], [(1, [(65, 1)])]]),
   ([0,7], [[], [(1, [(129, 1)])]]),
   ([1,2], [[], []]),
   ([1,3], [[], [(2, [(5, 1)]), (-2, [(9, 1)]), (-1, [(33, 1)])]]),
   ([1,4], [[], [(1, [(18, 1)])]]),
   ([1,5], [[], [(-1, [(5, 1)]), (1, [(9, 1)]), (1, [(18, 1)])]]),
   ([1,6], [[], [(-1, [(5, 1)]), (-1, [(18, 1)]), (-1, [(65, 1)]), (-1, [(129, 1)])]]),
   ([1,7], [[], []]),
   ([2,3], [[], [(-2, [(9, 1)]), (-1, [(65, 1)])]]),
   ([2,4], [[], [(-1, [(5, 1)]), (1, [(18, 1)])]]),
   ([2,5], [[], [(1, [(5, 1)]), (-1, [(18, 1)]), (-2, [(33, 1)]), (1, [(65, 1)]), (-1, [(129, 1)])]]),
   ([2,6], [[], [(-1, [(5, 1)]), (1, [(9, 1)]), (1, [(18, 1)])]]),
   ([2,7], [[], [(1, [(33, 1)]), (-1, [(65, 1)])]]),
   ([3,4], [[], [(-1, [(5, 1)]), (2, [(9, 1)]), (-1, [(18, 1)]), (1, [(65, 1)]), (-1, [(129, 1)])]]),
   ([3,5], [[], [(-1, [(5, 1)]), (1, [(18, 1)])]]),
   ([3,6], [[], [(1, [(18, 1)])]]),
   ([3,7], [[], [(-1, [(65, 1)])]]),
   ([4,5], [[], [(-1, [(5, 1)]), (1, [(18, 1)]), (2, [(33, 1)]), (-1, [(65, 1)]), (2, [(129, 1)])]]),
   ([4,6], [[], [(1, [(5, 1)]), (1, [(18, 1)]), (1, [(33, 1)]), (2, [(129, 1)])]]),
   ([4,7], [[], [(1, [(5, 1)]), (-1, [(9, 1)]), (-1, [(18, 1)]), (-2, [(33, 1)]), (1, [(65, 1)]), (-2, [(129, 1)])]]),
   ([5,6], [[], [(-1, [(5, 1)]), (2, [(9, 1)]), (1, [(18, 1)]), (2, [(33, 1)]), (2, [(129, 1)])]]),
   ([5,7], [[], [(2, [(5, 1)]), (-2, [(9, 1)]), (-1, [(18, 1)]), (-2, [(33, 1)]), (1, [(65, 1)]), (-2, [(129, 1)])]]),
   ([6,7], [[], [(1, [(5, 1)]), (-2, [(9, 1)]), (-1, [(18, 1)]), (-2, [(33, 1)]), (1, [(65, 1)]), (-2, [(129, 1)])]]),
   ([0,1,2], [[], [], [(1, [(7, 1)])]]),
   ([0,1,3], [[], [], [(1, [(11, 1)])]]),
   ([0,1,4], [[], [], [(1, [(19, 1)])]]),
   ([0,1,5], [[], [], [(1, [(35, 1)])]]),
   ([0,1,6], [[], [], [(1, [(67, 1)])]]),
   ([0,1,7], [[], [], [(1, [(131, 1)])]]),
   ([0,2,3], [[], [], [(1, [(13, 1)])]]),
   ([0,2,4], [[], [], [(1, [(21, 1)])]]),
   ([0,2,5], [[], [], [(1, [(37, 1)])]]),
   ([0,2,6], [[], [], [(1, [(69, 1)])]]),
   ([0,2,7], [[], [], [(1, [(133, 1)])]]),
   ([0,3,4], [[], [], [(1, [(25, 1)])]]),
   ([0,3,5], [[], [], [(1, [(41, 1)])]]),
   ([0,3,6], [[], [], [(1, [(73, 1)])]]),
   ([0,3,7], [[], [], [(1, [(137, 1)])]]),
   ([0,4,5], [[], [], [(1, [(49, 1)])]]),
   ([0,4,6], [[], [], [(1, [(81, 1)])]]),
   ([0,4,7], [[], [], [(1, [(145, 1)])]]),
   ([0,5,6], [[], [], [(1, [(97, 1)])]]),
   ([0,5,7], [[], [], [(1, [(161, 1)])]]),
   ([0,6,7], [[], [], [(1, [(193, 1)])]]),
   ([1,2,3], [[], [], [(1, [(14, 1)])]]),
   ([1,2,4], [[], [], [(1, [(22, 1)])]]),
   ([1,2,5], [[], [], [(1, [(38, 1)])]]),
   ([1,2,6], [[], [], [(1, [(70, 1)])]]),
   ([1,2,7], [[], [], [(1, [(134, 1)])]]),
   ([1,3,4], [[], [], [(1, [(26, 1)])]]),
   ([1,3,5], [[], [], [(1, [(42, 1)])]]),
   ([1,3,6], [[], [], [(1, [(74, 1)])]]),
   ([1,3,7], [[], [], [(1, [(138, 1)])]]),
   ([1,4,5], [[], [], [(1, [(50, 1)])]]),
   ([1,4,6], [[], [], [(1, [(82, 1)])]]),
   ([1,4,7], [[], [], [(1, [(146, 1)])]]),
   ([1,5,6], [[], [], [(1, [(98, 1)])]]),
   ([1,5,7], [[], [], [(1, [(162, 1)])]]),
   ([1,6,7], [[], [], [(1, [(194, 1)])]]),
   ([2,3,4], [[], [], [(1, [(28, 1)])]]),
   ([2,3,5], [[], [], [(1, [(44, 1)])]]),
   ([2,3,6], [[], [], [(1, [(76, 1)])]]),
   ([2,3,7], [[], [], [(1, [(140, 1)])]]),
   ([2,4,5], [[], [], [(1, [(52, 1)])]]),
   ([2,4,6], [[], [], [(1, [(84, 1)])]]),
   ([2,4,7], [[], [], [(1, [(148, 1)])]]),
   ([2,5,6], [[], [], [(1, [(100, 1)])]]),
   ([2,5,7], [[], [], [(1, [(164, 1)])]]),
   ([2,6,7], [[], [], [(1, [(196, 1)])]]),
   ([3,4,5], [[], [], [(1, [(56, 1)])]]),
   ([3,4,6], [[], [], [(1, [(88, 1)])]]),
   ([3,4,7], [[], [], [(1, [(152, 1)])]]),
   ([3,5,6], [[], [], [(1, [(104, 1)])]]),
   ([3,5,7], [[], [], [(1, [(168, 1)])]]),
   ([3,6,7], [[], [], [(1, [(200, 1)])]]),
   ([4,5,6], [[], [], [(1, [(112, 1)])]]),
   ([4,5,7], [[], [], [(1, [(176, 1)])]]),
   ([4,6,7], [[], [], [(1, [(208, 1)])]]),
   ([5,6,7], [[], [], [(1, [(224, 1)])]])]
private theorem memoFamily5_lo_eq : dilFam 2 (famOf (frameSigns .e) (quadraticTable .e)) = memoFamily5_lo := by decide +kernel

private def memoFamily5_up : List (List (Fin 8) × TS) :=
  [([0], [[(-1, [])]]),
   ([1], [[(1, [])]]),
   ([2], [[(1, [])]]),
   ([3], [[(1, [])]]),
   ([4], [[(-1, [])]]),
   ([5], [[(-1, [])]]),
   ([6], [[(-1, [])]]),
   ([7], [[(1, [])]]),
   ([0,1], [[], [(-2, [(18, 1)])]]),
   ([0,2], [[], [(1, [(5, 1)]), (-2, [(18, 1)])]]),
   ([0,3], [[], [(1, [(9, 1)]), (-2, [(18, 1)])]]),
   ([0,4], [[], [(2, [(5, 1)]), (-2, [(9, 1)]), (-2, [(33, 1)]), (1, [(65, 1)]), (-2, [(129, 1)])]]),
   ([0,5], [[], [(2, [(5, 1)]), (-2, [(9, 1)]), (-1, [(33, 1)]), (1, [(65, 1)]), (-2, [(129, 1)])]]),
   ([0,6], [[], [(2, [(5, 1)]), (-2, [(9, 1)]), (-2, [(33, 1)]), (2, [(65, 1)]), (-2, [(129, 1)])]]),
   ([0,7], [[], []]),
   ([1,2], [[], [(-1, [(5, 1)]), (3, [(18, 1)])]]),
   ([1,3], [[], [(1, [(5, 1)]), (-2, [(9, 1)]), (3, [(18, 1)]), (-1, [(33, 1)])]]),
   ([1,4], [[], [(-1, [(5, 1)]), (2, [(9, 1)]), (2, [(33, 1)]), (-1, [(65, 1)]), (2, [(129, 1)])]]),
   ([1,5], [[], [(-2, [(5, 1)]), (3, [(9, 1)]), (2, [(33, 1)]), (-1, [(65, 1)]), (2, [(129, 1)])]]),
   ([1,6], [[], [(-2, [(5, 1)]), (2, [(9, 1)]), (-2, [(18, 1)]), (2, [(33, 1)]), (-2, [(65, 1)]), (1, [(129, 1)])]]),
   ([1,7], [[], [(-1, [(5, 1)]), (1, [(18, 1)]), (1, [(129, 1)])]]),
   ([2,3], [[], [(-1, [(5, 1)]), (-2, [(9, 1)]), (3, [(18, 1)]), (-1, [(65, 1)])]]),
   ([2,4], [[], [(-2, [(5, 1)]), (2, [(9, 1)]), (2, [(33, 1)]), (-1, [(65, 1)]), (2, [(129, 1)])]]),
   ([2,5], [[], [(2, [(9, 1)]), (-2, [(18, 1)]), (1, [(129, 1)])]]),
   ([2,6], [[], [(-2, [(5, 1)]), (3, [(9, 1)]), (2, [(33, 1)]), (-1, [(65, 1)]), (2, [(129, 1)])]]),
   ([2,7], [[], [(-1, [(5, 1)]), (1, [(18, 1)]), (1, [(33, 1)]), (-1, [(65, 1)]), (1, [(129, 1)])]]),
   ([3,4], [[], [(-2, [(5, 1)]), (4, [(9, 1)]), (-2, [(18, 1)]), (2, [(33, 1)]), (1, [(129, 1)])]]),
   ([3,5], [[], [(-2, [(5, 1)]), (2, [(9, 1)]), (2, [(33, 1)]), (-1, [(65, 1)]), (2, [(129, 1)])]]),
   ([3,6], [[], [(-1, [(5, 1)]), (2, [(9, 1)]), (2, [(33, 1)]), (-1, [(65, 1)]), (2, [(129, 1)])]]),
   ([3,7], [[], [(-1, [(5, 1)]), (1, [(18, 1)]), (-1, [(65, 1)]), (1, [(129, 1)])]]),
   ([4,5], [[], [(2, [(5, 1)]), (-4, [(9, 1)]), (-2, [(33, 1)]), (1, [(65, 1)]), (-2, [(129, 1)])]]),
   ([4,6], [[], [(4, [(5, 1)]), (-4, [(9, 1)]), (-3, [(33, 1)]), (2, [(65, 1)]), (-2, [(129, 1)])]]),
   ([4,7], [[], [(1, [(9, 1)]), (-1, [(129, 1)])]]),
   ([5,6], [[], [(2, [(5, 1)]), (-2, [(9, 1)]), (-2, [(33, 1)]), (2, [(65, 1)]), (-2, [(129, 1)])]]),
   ([5,7], [[], [(1, [(5, 1)]), (-1, [(129, 1)])]]),
   ([6,7], [[], [(-1, [(129, 1)])]]),
   ([0,1,2], [[], [], [(1, [(263, 1)])]]),
   ([0,1,3], [[], [], [(1, [(267, 1)])]]),
   ([0,1,4], [[], [], [(1, [(275, 1)])]]),
   ([0,1,5], [[], [], [(1, [(291, 1)])]]),
   ([0,1,6], [[], [], [(1, [(323, 1)])]]),
   ([0,1,7], [[], [], [(1, [(387, 1)])]]),
   ([0,2,3], [[], [], [(1, [(269, 1)])]]),
   ([0,2,4], [[], [], [(1, [(277, 1)])]]),
   ([0,2,5], [[], [], [(1, [(293, 1)])]]),
   ([0,2,6], [[], [], [(1, [(325, 1)])]]),
   ([0,2,7], [[], [], [(1, [(389, 1)])]]),
   ([0,3,4], [[], [], [(1, [(281, 1)])]]),
   ([0,3,5], [[], [], [(1, [(297, 1)])]]),
   ([0,3,6], [[], [], [(1, [(329, 1)])]]),
   ([0,3,7], [[], [], [(1, [(393, 1)])]]),
   ([0,4,5], [[], [], [(1, [(305, 1)])]]),
   ([0,4,6], [[], [], [(1, [(337, 1)])]]),
   ([0,4,7], [[], [], [(1, [(401, 1)])]]),
   ([0,5,6], [[], [], [(1, [(353, 1)])]]),
   ([0,5,7], [[], [], [(1, [(417, 1)])]]),
   ([0,6,7], [[], [], [(1, [(449, 1)])]]),
   ([1,2,3], [[], [], [(1, [(270, 1)])]]),
   ([1,2,4], [[], [], [(1, [(278, 1)])]]),
   ([1,2,5], [[], [], [(1, [(294, 1)])]]),
   ([1,2,6], [[], [], [(1, [(326, 1)])]]),
   ([1,2,7], [[], [], [(1, [(390, 1)])]]),
   ([1,3,4], [[], [], [(1, [(282, 1)])]]),
   ([1,3,5], [[], [], [(1, [(298, 1)])]]),
   ([1,3,6], [[], [], [(1, [(330, 1)])]]),
   ([1,3,7], [[], [], [(1, [(394, 1)])]]),
   ([1,4,5], [[], [], [(1, [(306, 1)])]]),
   ([1,4,6], [[], [], [(1, [(338, 1)])]]),
   ([1,4,7], [[], [], [(1, [(402, 1)])]]),
   ([1,5,6], [[], [], [(1, [(354, 1)])]]),
   ([1,5,7], [[], [], [(1, [(418, 1)])]]),
   ([1,6,7], [[], [], [(1, [(450, 1)])]]),
   ([2,3,4], [[], [], [(1, [(284, 1)])]]),
   ([2,3,5], [[], [], [(1, [(300, 1)])]]),
   ([2,3,6], [[], [], [(1, [(332, 1)])]]),
   ([2,3,7], [[], [], [(1, [(396, 1)])]]),
   ([2,4,5], [[], [], [(1, [(308, 1)])]]),
   ([2,4,6], [[], [], [(1, [(340, 1)])]]),
   ([2,4,7], [[], [], [(1, [(404, 1)])]]),
   ([2,5,6], [[], [], [(1, [(356, 1)])]]),
   ([2,5,7], [[], [], [(1, [(420, 1)])]]),
   ([2,6,7], [[], [], [(1, [(452, 1)])]]),
   ([3,4,5], [[], [], [(1, [(312, 1)])]]),
   ([3,4,6], [[], [], [(1, [(344, 1)])]]),
   ([3,4,7], [[], [], [(1, [(408, 1)])]]),
   ([3,5,6], [[], [], [(1, [(360, 1)])]]),
   ([3,5,7], [[], [], [(1, [(424, 1)])]]),
   ([3,6,7], [[], [], [(1, [(456, 1)])]]),
   ([4,5,6], [[], [], [(1, [(368, 1)])]]),
   ([4,5,7], [[], [], [(1, [(432, 1)])]]),
   ([4,6,7], [[], [], [(1, [(464, 1)])]]),
   ([5,6,7], [[], [], [(1, [(480, 1)])]])]
private theorem memoFamily5_up_eq : dilFam 2 (famOfU (frameSigns .e) (quadraticTable .e)) = memoFamily5_up := by decide +kernel

private def memoFamily6_lo : List (List (Fin 8) × TS) :=
  [([0], [[(-1, [])]]),
   ([1], [[(1, [])]]),
   ([2], [[(1, [])]]),
   ([3], [[(1, [])]]),
   ([4], [[(-1, [])]]),
   ([5], [[(-1, [])]]),
   ([6], [[(-1, [])]]),
   ([7], [[(1, [])]]),
   ([0,1], [[], []]),
   ([0,2], [[], []]),
   ([0,3], [[], [(1, [(9, 1)])]]),
   ([0,4], [[], []]),
   ([0,5], [[], [(1, [(33, 1)])]]),
   ([0,6], [[], [(1, [(65, 1)])]]),
   ([0,7], [[], [(1, [(129, 1)])]]),
   ([1,2], [[], []]),
   ([1,3], [[], [(-2, [(9, 1)]), (-1, [(33, 1)])]]),
   ([1,4], [[], [(1, [(18, 1)])]]),
   ([1,5], [[], [(1, [(9, 1)]), (1, [(18, 1)])]]),
   ([1,6], [[], [(-1, [(18, 1)]), (-1, [(65, 1)]), (-1, [(129, 1)])]]),
   ([1,7], [[], []]),
   ([2,3], [[], [(-2, [(9, 1)]), (-1, [(65, 1)])]]),
   ([2,4], [[], [(1, [(18, 1)])]]),
   ([2,5], [[], [(-1, [(18, 1)]), (-2, [(33, 1)]), (1, [(65, 1)]), (-1, [(129, 1)])]]),
   ([2,6], [[], [(1, [(9, 1)]), (1, [(18, 1)])]]),
   ([2,7], [[], [(1, [(33, 1)]), (-1, [(65, 1)])]]),
   ([3,4], [[], [(2, [(9, 1)]), (-1, [(18, 1)]), (1, [(65, 1)]), (-1, [(129, 1)])]]),
   ([3,5], [[], [(1, [(18, 1)])]]),
   ([3,6], [[], [(1, [(18, 1)])]]),
   ([3,7], [[], [(-1, [(65, 1)])]]),
   ([4,5], [[], [(1, [(18, 1)]), (2, [(33, 1)]), (-1, [(65, 1)]), (2, [(129, 1)])]]),
   ([4,6], [[], [(1, [(18, 1)]), (1, [(33, 1)]), (2, [(129, 1)])]]),
   ([4,7], [[], [(-1, [(9, 1)]), (-1, [(18, 1)]), (-2, [(33, 1)]), (1, [(65, 1)]), (-2, [(129, 1)])]]),
   ([5,6], [[], [(2, [(9, 1)]), (1, [(18, 1)]), (2, [(33, 1)]), (2, [(129, 1)])]]),
   ([5,7], [[], [(-2, [(9, 1)]), (-1, [(18, 1)]), (-2, [(33, 1)]), (1, [(65, 1)]), (-2, [(129, 1)])]]),
   ([6,7], [[], [(-2, [(9, 1)]), (-1, [(18, 1)]), (-2, [(33, 1)]), (1, [(65, 1)]), (-2, [(129, 1)])]]),
   ([0,1,2], [[], [], [(1, [(7, 1)])]]),
   ([0,1,3], [[], [], [(1, [(11, 1)])]]),
   ([0,1,4], [[], [], [(1, [(19, 1)])]]),
   ([0,1,5], [[], [], [(1, [(35, 1)])]]),
   ([0,1,6], [[], [], [(1, [(67, 1)])]]),
   ([0,1,7], [[], [], [(1, [(131, 1)])]]),
   ([0,2,3], [[], [], [(1, [(13, 1)])]]),
   ([0,2,4], [[], [], [(1, [(21, 1)])]]),
   ([0,2,5], [[], [], [(1, [(37, 1)])]]),
   ([0,2,6], [[], [], [(1, [(69, 1)])]]),
   ([0,2,7], [[], [], [(1, [(133, 1)])]]),
   ([0,3,4], [[], [], [(1, [(25, 1)])]]),
   ([0,3,5], [[], [], [(1, [(41, 1)])]]),
   ([0,3,6], [[], [], [(1, [(73, 1)])]]),
   ([0,3,7], [[], [], [(1, [(137, 1)])]]),
   ([0,4,5], [[], [], [(1, [(49, 1)])]]),
   ([0,4,6], [[], [], [(1, [(81, 1)])]]),
   ([0,4,7], [[], [], [(1, [(145, 1)])]]),
   ([0,5,6], [[], [], [(1, [(97, 1)])]]),
   ([0,5,7], [[], [], [(1, [(161, 1)])]]),
   ([0,6,7], [[], [], [(1, [(193, 1)])]]),
   ([1,2,3], [[], [], [(1, [(14, 1)])]]),
   ([1,2,4], [[], [], [(1, [(22, 1)])]]),
   ([1,2,5], [[], [], [(1, [(38, 1)])]]),
   ([1,2,6], [[], [], [(1, [(70, 1)])]]),
   ([1,2,7], [[], [], [(1, [(134, 1)])]]),
   ([1,3,4], [[], [], [(1, [(26, 1)])]]),
   ([1,3,5], [[], [], [(1, [(42, 1)])]]),
   ([1,3,6], [[], [], [(1, [(74, 1)])]]),
   ([1,3,7], [[], [], [(1, [(138, 1)])]]),
   ([1,4,5], [[], [], [(1, [(50, 1)])]]),
   ([1,4,6], [[], [], [(1, [(82, 1)])]]),
   ([1,4,7], [[], [], [(1, [(146, 1)])]]),
   ([1,5,6], [[], [], [(1, [(98, 1)])]]),
   ([1,5,7], [[], [], [(1, [(162, 1)])]]),
   ([1,6,7], [[], [], [(1, [(194, 1)])]]),
   ([2,3,4], [[], [], [(1, [(28, 1)])]]),
   ([2,3,5], [[], [], [(1, [(44, 1)])]]),
   ([2,3,6], [[], [], [(1, [(76, 1)])]]),
   ([2,3,7], [[], [], [(1, [(140, 1)])]]),
   ([2,4,5], [[], [], [(1, [(52, 1)])]]),
   ([2,4,6], [[], [], [(1, [(84, 1)])]]),
   ([2,4,7], [[], [], [(1, [(148, 1)])]]),
   ([2,5,6], [[], [], [(1, [(100, 1)])]]),
   ([2,5,7], [[], [], [(1, [(164, 1)])]]),
   ([2,6,7], [[], [], [(1, [(196, 1)])]]),
   ([3,4,5], [[], [], [(1, [(56, 1)])]]),
   ([3,4,6], [[], [], [(1, [(88, 1)])]]),
   ([3,4,7], [[], [], [(1, [(152, 1)])]]),
   ([3,5,6], [[], [], [(1, [(104, 1)])]]),
   ([3,5,7], [[], [], [(1, [(168, 1)])]]),
   ([3,6,7], [[], [], [(1, [(200, 1)])]]),
   ([4,5,6], [[], [], [(1, [(112, 1)])]]),
   ([4,5,7], [[], [], [(1, [(176, 1)])]]),
   ([4,6,7], [[], [], [(1, [(208, 1)])]]),
   ([5,6,7], [[], [], [(1, [(224, 1)])]])]
private theorem memoFamily6_lo_eq : dilFam 2 (famOf (frameSigns .e) (quadraticTableTail .e 1)) = memoFamily6_lo := by decide +kernel

private def memoFamily6_up : List (List (Fin 8) × TS) :=
  [([0], [[(-1, [])]]),
   ([1], [[(1, [])]]),
   ([2], [[(1, [])]]),
   ([3], [[(1, [])]]),
   ([4], [[(-1, [])]]),
   ([5], [[(-1, [])]]),
   ([6], [[(-1, [])]]),
   ([7], [[(1, [])]]),
   ([0,1], [[], [(-2, [(18, 1)])]]),
   ([0,2], [[], [(-2, [(18, 1)])]]),
   ([0,3], [[], [(1, [(9, 1)]), (-2, [(18, 1)])]]),
   ([0,4], [[], [(-2, [(9, 1)]), (-2, [(33, 1)]), (1, [(65, 1)]), (-2, [(129, 1)])]]),
   ([0,5], [[], [(-2, [(9, 1)]), (-1, [(33, 1)]), (1, [(65, 1)]), (-2, [(129, 1)])]]),
   ([0,6], [[], [(-2, [(9, 1)]), (-2, [(33, 1)]), (2, [(65, 1)]), (-2, [(129, 1)])]]),
   ([0,7], [[], []]),
   ([1,2], [[], [(3, [(18, 1)])]]),
   ([1,3], [[], [(-2, [(9, 1)]), (3, [(18, 1)]), (-1, [(33, 1)])]]),
   ([1,4], [[], [(2, [(9, 1)]), (2, [(33, 1)]), (-1, [(65, 1)]), (2, [(129, 1)])]]),
   ([1,5], [[], [(3, [(9, 1)]), (2, [(33, 1)]), (-1, [(65, 1)]), (2, [(129, 1)])]]),
   ([1,6], [[], [(2, [(9, 1)]), (-2, [(18, 1)]), (2, [(33, 1)]), (-2, [(65, 1)]), (1, [(129, 1)])]]),
   ([1,7], [[], [(1, [(18, 1)]), (1, [(129, 1)])]]),
   ([2,3], [[], [(-2, [(9, 1)]), (3, [(18, 1)]), (-1, [(65, 1)])]]),
   ([2,4], [[], [(2, [(9, 1)]), (2, [(33, 1)]), (-1, [(65, 1)]), (2, [(129, 1)])]]),
   ([2,5], [[], [(2, [(9, 1)]), (-2, [(18, 1)]), (1, [(129, 1)])]]),
   ([2,6], [[], [(3, [(9, 1)]), (2, [(33, 1)]), (-1, [(65, 1)]), (2, [(129, 1)])]]),
   ([2,7], [[], [(1, [(18, 1)]), (1, [(33, 1)]), (-1, [(65, 1)]), (1, [(129, 1)])]]),
   ([3,4], [[], [(4, [(9, 1)]), (-2, [(18, 1)]), (2, [(33, 1)]), (1, [(129, 1)])]]),
   ([3,5], [[], [(2, [(9, 1)]), (2, [(33, 1)]), (-1, [(65, 1)]), (2, [(129, 1)])]]),
   ([3,6], [[], [(2, [(9, 1)]), (2, [(33, 1)]), (-1, [(65, 1)]), (2, [(129, 1)])]]),
   ([3,7], [[], [(1, [(18, 1)]), (-1, [(65, 1)]), (1, [(129, 1)])]]),
   ([4,5], [[], [(-4, [(9, 1)]), (-2, [(33, 1)]), (1, [(65, 1)]), (-2, [(129, 1)])]]),
   ([4,6], [[], [(-4, [(9, 1)]), (-3, [(33, 1)]), (2, [(65, 1)]), (-2, [(129, 1)])]]),
   ([4,7], [[], [(1, [(9, 1)]), (-1, [(129, 1)])]]),
   ([5,6], [[], [(-2, [(9, 1)]), (-2, [(33, 1)]), (2, [(65, 1)]), (-2, [(129, 1)])]]),
   ([5,7], [[], [(-1, [(129, 1)])]]),
   ([6,7], [[], [(-1, [(129, 1)])]]),
   ([0,1,2], [[], [], [(1, [(263, 1)])]]),
   ([0,1,3], [[], [], [(1, [(267, 1)])]]),
   ([0,1,4], [[], [], [(1, [(275, 1)])]]),
   ([0,1,5], [[], [], [(1, [(291, 1)])]]),
   ([0,1,6], [[], [], [(1, [(323, 1)])]]),
   ([0,1,7], [[], [], [(1, [(387, 1)])]]),
   ([0,2,3], [[], [], [(1, [(269, 1)])]]),
   ([0,2,4], [[], [], [(1, [(277, 1)])]]),
   ([0,2,5], [[], [], [(1, [(293, 1)])]]),
   ([0,2,6], [[], [], [(1, [(325, 1)])]]),
   ([0,2,7], [[], [], [(1, [(389, 1)])]]),
   ([0,3,4], [[], [], [(1, [(281, 1)])]]),
   ([0,3,5], [[], [], [(1, [(297, 1)])]]),
   ([0,3,6], [[], [], [(1, [(329, 1)])]]),
   ([0,3,7], [[], [], [(1, [(393, 1)])]]),
   ([0,4,5], [[], [], [(1, [(305, 1)])]]),
   ([0,4,6], [[], [], [(1, [(337, 1)])]]),
   ([0,4,7], [[], [], [(1, [(401, 1)])]]),
   ([0,5,6], [[], [], [(1, [(353, 1)])]]),
   ([0,5,7], [[], [], [(1, [(417, 1)])]]),
   ([0,6,7], [[], [], [(1, [(449, 1)])]]),
   ([1,2,3], [[], [], [(1, [(270, 1)])]]),
   ([1,2,4], [[], [], [(1, [(278, 1)])]]),
   ([1,2,5], [[], [], [(1, [(294, 1)])]]),
   ([1,2,6], [[], [], [(1, [(326, 1)])]]),
   ([1,2,7], [[], [], [(1, [(390, 1)])]]),
   ([1,3,4], [[], [], [(1, [(282, 1)])]]),
   ([1,3,5], [[], [], [(1, [(298, 1)])]]),
   ([1,3,6], [[], [], [(1, [(330, 1)])]]),
   ([1,3,7], [[], [], [(1, [(394, 1)])]]),
   ([1,4,5], [[], [], [(1, [(306, 1)])]]),
   ([1,4,6], [[], [], [(1, [(338, 1)])]]),
   ([1,4,7], [[], [], [(1, [(402, 1)])]]),
   ([1,5,6], [[], [], [(1, [(354, 1)])]]),
   ([1,5,7], [[], [], [(1, [(418, 1)])]]),
   ([1,6,7], [[], [], [(1, [(450, 1)])]]),
   ([2,3,4], [[], [], [(1, [(284, 1)])]]),
   ([2,3,5], [[], [], [(1, [(300, 1)])]]),
   ([2,3,6], [[], [], [(1, [(332, 1)])]]),
   ([2,3,7], [[], [], [(1, [(396, 1)])]]),
   ([2,4,5], [[], [], [(1, [(308, 1)])]]),
   ([2,4,6], [[], [], [(1, [(340, 1)])]]),
   ([2,4,7], [[], [], [(1, [(404, 1)])]]),
   ([2,5,6], [[], [], [(1, [(356, 1)])]]),
   ([2,5,7], [[], [], [(1, [(420, 1)])]]),
   ([2,6,7], [[], [], [(1, [(452, 1)])]]),
   ([3,4,5], [[], [], [(1, [(312, 1)])]]),
   ([3,4,6], [[], [], [(1, [(344, 1)])]]),
   ([3,4,7], [[], [], [(1, [(408, 1)])]]),
   ([3,5,6], [[], [], [(1, [(360, 1)])]]),
   ([3,5,7], [[], [], [(1, [(424, 1)])]]),
   ([3,6,7], [[], [], [(1, [(456, 1)])]]),
   ([4,5,6], [[], [], [(1, [(368, 1)])]]),
   ([4,5,7], [[], [], [(1, [(432, 1)])]]),
   ([4,6,7], [[], [], [(1, [(464, 1)])]]),
   ([5,6,7], [[], [], [(1, [(480, 1)])]])]
private theorem memoFamily6_up_eq : dilFam 2 (famOfU (frameSigns .e) (quadraticTableTail .e 1)) = memoFamily6_up := by decide +kernel

private def memoFamily7_lo : List (List (Fin 8) × TS) :=
  [([0], [[(-1, [])]]),
   ([1], [[(1, [])]]),
   ([2], [[(1, [])]]),
   ([3], [[(1, [])]]),
   ([4], [[(-1, [])]]),
   ([5], [[(-1, [])]]),
   ([6], [[(-1, [])]]),
   ([7], [[(1, [])]]),
   ([0,1], [[], []]),
   ([0,2], [[], []]),
   ([0,3], [[], []]),
   ([0,4], [[], []]),
   ([0,5], [[], [(1, [(33, 1)])]]),
   ([0,6], [[], [(1, [(65, 1)])]]),
   ([0,7], [[], [(1, [(129, 1)])]]),
   ([1,2], [[], []]),
   ([1,3], [[], [(-1, [(33, 1)])]]),
   ([1,4], [[], []]),
   ([1,5], [[], []]),
   ([1,6], [[], [(-1, [(65, 1)]), (-1, [(129, 1)])]]),
   ([1,7], [[], []]),
   ([2,3], [[], [(-1, [(65, 1)])]]),
   ([2,4], [[], []]),
   ([2,5], [[], [(-2, [(33, 1)]), (1, [(65, 1)]), (-1, [(129, 1)])]]),
   ([2,6], [[], []]),
   ([2,7], [[], [(1, [(33, 1)]), (-1, [(65, 1)])]]),
   ([3,4], [[], [(1, [(65, 1)]), (-1, [(129, 1)])]]),
   ([3,5], [[], []]),
   ([3,6], [[], []]),
   ([3,7], [[], [(-1, [(65, 1)])]]),
   ([4,5], [[], [(2, [(33, 1)]), (-1, [(65, 1)]), (2, [(129, 1)])]]),
   ([4,6], [[], [(1, [(33, 1)]), (2, [(129, 1)])]]),
   ([4,7], [[], [(-2, [(33, 1)]), (1, [(65, 1)]), (-2, [(129, 1)])]]),
   ([5,6], [[], [(2, [(33, 1)]), (2, [(129, 1)])]]),
   ([5,7], [[], [(-2, [(33, 1)]), (1, [(65, 1)]), (-2, [(129, 1)])]]),
   ([6,7], [[], [(-2, [(33, 1)]), (1, [(65, 1)]), (-2, [(129, 1)])]]),
   ([0,1,2], [[], [], [(1, [(7, 1)])]]),
   ([0,1,3], [[], [], [(1, [(11, 1)])]]),
   ([0,1,4], [[], [], [(1, [(19, 1)])]]),
   ([0,1,5], [[], [], [(1, [(35, 1)])]]),
   ([0,1,6], [[], [], [(1, [(67, 1)])]]),
   ([0,1,7], [[], [], [(1, [(131, 1)])]]),
   ([0,2,3], [[], [], [(1, [(13, 1)])]]),
   ([0,2,4], [[], [], [(1, [(21, 1)])]]),
   ([0,2,5], [[], [], [(1, [(37, 1)])]]),
   ([0,2,6], [[], [], [(1, [(69, 1)])]]),
   ([0,2,7], [[], [], [(1, [(133, 1)])]]),
   ([0,3,4], [[], [], [(1, [(25, 1)])]]),
   ([0,3,5], [[], [], [(1, [(41, 1)])]]),
   ([0,3,6], [[], [], [(1, [(73, 1)])]]),
   ([0,3,7], [[], [], [(1, [(137, 1)])]]),
   ([0,4,5], [[], [], [(1, [(49, 1)])]]),
   ([0,4,6], [[], [], [(1, [(81, 1)])]]),
   ([0,4,7], [[], [], [(1, [(145, 1)])]]),
   ([0,5,6], [[], [], [(1, [(97, 1)])]]),
   ([0,5,7], [[], [], [(1, [(161, 1)])]]),
   ([0,6,7], [[], [], [(1, [(193, 1)])]]),
   ([1,2,3], [[], [], [(1, [(14, 1)])]]),
   ([1,2,4], [[], [], [(1, [(22, 1)])]]),
   ([1,2,5], [[], [], [(1, [(38, 1)])]]),
   ([1,2,6], [[], [], [(1, [(70, 1)])]]),
   ([1,2,7], [[], [], [(1, [(134, 1)])]]),
   ([1,3,4], [[], [], [(1, [(26, 1)])]]),
   ([1,3,5], [[], [], [(1, [(42, 1)])]]),
   ([1,3,6], [[], [], [(1, [(74, 1)])]]),
   ([1,3,7], [[], [], [(1, [(138, 1)])]]),
   ([1,4,5], [[], [], [(1, [(50, 1)])]]),
   ([1,4,6], [[], [], [(1, [(82, 1)])]]),
   ([1,4,7], [[], [], [(1, [(146, 1)])]]),
   ([1,5,6], [[], [], [(1, [(98, 1)])]]),
   ([1,5,7], [[], [], [(1, [(162, 1)])]]),
   ([1,6,7], [[], [], [(1, [(194, 1)])]]),
   ([2,3,4], [[], [], [(1, [(28, 1)])]]),
   ([2,3,5], [[], [], [(1, [(44, 1)])]]),
   ([2,3,6], [[], [], [(1, [(76, 1)])]]),
   ([2,3,7], [[], [], [(1, [(140, 1)])]]),
   ([2,4,5], [[], [], [(1, [(52, 1)])]]),
   ([2,4,6], [[], [], [(1, [(84, 1)])]]),
   ([2,4,7], [[], [], [(1, [(148, 1)])]]),
   ([2,5,6], [[], [], [(1, [(100, 1)])]]),
   ([2,5,7], [[], [], [(1, [(164, 1)])]]),
   ([2,6,7], [[], [], [(1, [(196, 1)])]]),
   ([3,4,5], [[], [], [(1, [(56, 1)])]]),
   ([3,4,6], [[], [], [(1, [(88, 1)])]]),
   ([3,4,7], [[], [], [(1, [(152, 1)])]]),
   ([3,5,6], [[], [], [(1, [(104, 1)])]]),
   ([3,5,7], [[], [], [(1, [(168, 1)])]]),
   ([3,6,7], [[], [], [(1, [(200, 1)])]]),
   ([4,5,6], [[], [], [(1, [(112, 1)])]]),
   ([4,5,7], [[], [], [(1, [(176, 1)])]]),
   ([4,6,7], [[], [], [(1, [(208, 1)])]]),
   ([5,6,7], [[], [], [(1, [(224, 1)])]])]
private theorem memoFamily7_lo_eq : dilFam 2 (famOf (frameSigns .e) (quadraticTableTail .e 3)) = memoFamily7_lo := by decide +kernel

private def memoFamily7_up : List (List (Fin 8) × TS) :=
  [([0], [[(-1, [])]]),
   ([1], [[(1, [])]]),
   ([2], [[(1, [])]]),
   ([3], [[(1, [])]]),
   ([4], [[(-1, [])]]),
   ([5], [[(-1, [])]]),
   ([6], [[(-1, [])]]),
   ([7], [[(1, [])]]),
   ([0,1], [[], []]),
   ([0,2], [[], []]),
   ([0,3], [[], []]),
   ([0,4], [[], [(-2, [(33, 1)]), (1, [(65, 1)]), (-2, [(129, 1)])]]),
   ([0,5], [[], [(-1, [(33, 1)]), (1, [(65, 1)]), (-2, [(129, 1)])]]),
   ([0,6], [[], [(-2, [(33, 1)]), (2, [(65, 1)]), (-2, [(129, 1)])]]),
   ([0,7], [[], []]),
   ([1,2], [[], []]),
   ([1,3], [[], [(-1, [(33, 1)])]]),
   ([1,4], [[], [(2, [(33, 1)]), (-1, [(65, 1)]), (2, [(129, 1)])]]),
   ([1,5], [[], [(2, [(33, 1)]), (-1, [(65, 1)]), (2, [(129, 1)])]]),
   ([1,6], [[], [(2, [(33, 1)]), (-2, [(65, 1)]), (1, [(129, 1)])]]),
   ([1,7], [[], [(1, [(129, 1)])]]),
   ([2,3], [[], [(-1, [(65, 1)])]]),
   ([2,4], [[], [(2, [(33, 1)]), (-1, [(65, 1)]), (2, [(129, 1)])]]),
   ([2,5], [[], [(1, [(129, 1)])]]),
   ([2,6], [[], [(2, [(33, 1)]), (-1, [(65, 1)]), (2, [(129, 1)])]]),
   ([2,7], [[], [(1, [(33, 1)]), (-1, [(65, 1)]), (1, [(129, 1)])]]),
   ([3,4], [[], [(2, [(33, 1)]), (1, [(129, 1)])]]),
   ([3,5], [[], [(2, [(33, 1)]), (-1, [(65, 1)]), (2, [(129, 1)])]]),
   ([3,6], [[], [(2, [(33, 1)]), (-1, [(65, 1)]), (2, [(129, 1)])]]),
   ([3,7], [[], [(-1, [(65, 1)]), (1, [(129, 1)])]]),
   ([4,5], [[], [(-2, [(33, 1)]), (1, [(65, 1)]), (-2, [(129, 1)])]]),
   ([4,6], [[], [(-3, [(33, 1)]), (2, [(65, 1)]), (-2, [(129, 1)])]]),
   ([4,7], [[], [(-1, [(129, 1)])]]),
   ([5,6], [[], [(-2, [(33, 1)]), (2, [(65, 1)]), (-2, [(129, 1)])]]),
   ([5,7], [[], [(-1, [(129, 1)])]]),
   ([6,7], [[], [(-1, [(129, 1)])]]),
   ([0,1,2], [[], [], [(1, [(263, 1)])]]),
   ([0,1,3], [[], [], [(1, [(267, 1)])]]),
   ([0,1,4], [[], [], [(1, [(275, 1)])]]),
   ([0,1,5], [[], [], [(1, [(291, 1)])]]),
   ([0,1,6], [[], [], [(1, [(323, 1)])]]),
   ([0,1,7], [[], [], [(1, [(387, 1)])]]),
   ([0,2,3], [[], [], [(1, [(269, 1)])]]),
   ([0,2,4], [[], [], [(1, [(277, 1)])]]),
   ([0,2,5], [[], [], [(1, [(293, 1)])]]),
   ([0,2,6], [[], [], [(1, [(325, 1)])]]),
   ([0,2,7], [[], [], [(1, [(389, 1)])]]),
   ([0,3,4], [[], [], [(1, [(281, 1)])]]),
   ([0,3,5], [[], [], [(1, [(297, 1)])]]),
   ([0,3,6], [[], [], [(1, [(329, 1)])]]),
   ([0,3,7], [[], [], [(1, [(393, 1)])]]),
   ([0,4,5], [[], [], [(1, [(305, 1)])]]),
   ([0,4,6], [[], [], [(1, [(337, 1)])]]),
   ([0,4,7], [[], [], [(1, [(401, 1)])]]),
   ([0,5,6], [[], [], [(1, [(353, 1)])]]),
   ([0,5,7], [[], [], [(1, [(417, 1)])]]),
   ([0,6,7], [[], [], [(1, [(449, 1)])]]),
   ([1,2,3], [[], [], [(1, [(270, 1)])]]),
   ([1,2,4], [[], [], [(1, [(278, 1)])]]),
   ([1,2,5], [[], [], [(1, [(294, 1)])]]),
   ([1,2,6], [[], [], [(1, [(326, 1)])]]),
   ([1,2,7], [[], [], [(1, [(390, 1)])]]),
   ([1,3,4], [[], [], [(1, [(282, 1)])]]),
   ([1,3,5], [[], [], [(1, [(298, 1)])]]),
   ([1,3,6], [[], [], [(1, [(330, 1)])]]),
   ([1,3,7], [[], [], [(1, [(394, 1)])]]),
   ([1,4,5], [[], [], [(1, [(306, 1)])]]),
   ([1,4,6], [[], [], [(1, [(338, 1)])]]),
   ([1,4,7], [[], [], [(1, [(402, 1)])]]),
   ([1,5,6], [[], [], [(1, [(354, 1)])]]),
   ([1,5,7], [[], [], [(1, [(418, 1)])]]),
   ([1,6,7], [[], [], [(1, [(450, 1)])]]),
   ([2,3,4], [[], [], [(1, [(284, 1)])]]),
   ([2,3,5], [[], [], [(1, [(300, 1)])]]),
   ([2,3,6], [[], [], [(1, [(332, 1)])]]),
   ([2,3,7], [[], [], [(1, [(396, 1)])]]),
   ([2,4,5], [[], [], [(1, [(308, 1)])]]),
   ([2,4,6], [[], [], [(1, [(340, 1)])]]),
   ([2,4,7], [[], [], [(1, [(404, 1)])]]),
   ([2,5,6], [[], [], [(1, [(356, 1)])]]),
   ([2,5,7], [[], [], [(1, [(420, 1)])]]),
   ([2,6,7], [[], [], [(1, [(452, 1)])]]),
   ([3,4,5], [[], [], [(1, [(312, 1)])]]),
   ([3,4,6], [[], [], [(1, [(344, 1)])]]),
   ([3,4,7], [[], [], [(1, [(408, 1)])]]),
   ([3,5,6], [[], [], [(1, [(360, 1)])]]),
   ([3,5,7], [[], [], [(1, [(424, 1)])]]),
   ([3,6,7], [[], [], [(1, [(456, 1)])]]),
   ([4,5,6], [[], [], [(1, [(368, 1)])]]),
   ([4,5,7], [[], [], [(1, [(432, 1)])]]),
   ([4,6,7], [[], [], [(1, [(464, 1)])]]),
   ([5,6,7], [[], [], [(1, [(480, 1)])]])]
private theorem memoFamily7_up_eq : dilFam 2 (famOfU (frameSigns .e) (quadraticTableTail .e 3)) = memoFamily7_up := by decide +kernel

private def memoFamily8_lo : List (List (Fin 8) × TS) :=
  [([0], [[(-1, [])]]),
   ([1], [[(1, [])]]),
   ([2], [[(1, [])]]),
   ([3], [[(1, [])]]),
   ([4], [[(-1, [])]]),
   ([5], [[(-1, [])]]),
   ([6], [[(-1, [])]]),
   ([7], [[(1, [])]]),
   ([0,1], [[], []]),
   ([0,2], [[], []]),
   ([0,3], [[], []]),
   ([0,4], [[], []]),
   ([0,5], [[], [(1, [(33, 1)])]]),
   ([0,6], [[], []]),
   ([0,7], [[], [(1, [(129, 1)])]]),
   ([1,2], [[], []]),
   ([1,3], [[], [(-1, [(33, 1)])]]),
   ([1,4], [[], []]),
   ([1,5], [[], []]),
   ([1,6], [[], [(-1, [(129, 1)])]]),
   ([1,7], [[], []]),
   ([2,3], [[], []]),
   ([2,4], [[], []]),
   ([2,5], [[], [(-2, [(33, 1)]), (-1, [(129, 1)])]]),
   ([2,6], [[], []]),
   ([2,7], [[], [(1, [(33, 1)])]]),
   ([3,4], [[], [(-1, [(129, 1)])]]),
   ([3,5], [[], []]),
   ([3,6], [[], []]),
   ([3,7], [[], []]),
   ([4,5], [[], [(2, [(33, 1)]), (2, [(129, 1)])]]),
   ([4,6], [[], [(1, [(33, 1)]), (2, [(129, 1)])]]),
   ([4,7], [[], [(-2, [(33, 1)]), (-2, [(129, 1)])]]),
   ([5,6], [[], [(2, [(33, 1)]), (2, [(129, 1)])]]),
   ([5,7], [[], [(-2, [(33, 1)]), (-2, [(129, 1)])]]),
   ([6,7], [[], [(-2, [(33, 1)]), (-2, [(129, 1)])]]),
   ([0,1,2], [[], [], [(1, [(7, 1)])]]),
   ([0,1,3], [[], [], [(1, [(11, 1)])]]),
   ([0,1,4], [[], [], [(1, [(19, 1)])]]),
   ([0,1,5], [[], [], [(1, [(35, 1)])]]),
   ([0,1,6], [[], [], [(1, [(67, 1)])]]),
   ([0,1,7], [[], [], [(1, [(131, 1)])]]),
   ([0,2,3], [[], [], [(1, [(13, 1)])]]),
   ([0,2,4], [[], [], [(1, [(21, 1)])]]),
   ([0,2,5], [[], [], [(1, [(37, 1)])]]),
   ([0,2,6], [[], [], [(1, [(69, 1)])]]),
   ([0,2,7], [[], [], [(1, [(133, 1)])]]),
   ([0,3,4], [[], [], [(1, [(25, 1)])]]),
   ([0,3,5], [[], [], [(1, [(41, 1)])]]),
   ([0,3,6], [[], [], [(1, [(73, 1)])]]),
   ([0,3,7], [[], [], [(1, [(137, 1)])]]),
   ([0,4,5], [[], [], [(1, [(49, 1)])]]),
   ([0,4,6], [[], [], [(1, [(81, 1)])]]),
   ([0,4,7], [[], [], [(1, [(145, 1)])]]),
   ([0,5,6], [[], [], [(1, [(97, 1)])]]),
   ([0,5,7], [[], [], [(1, [(161, 1)])]]),
   ([0,6,7], [[], [], [(1, [(193, 1)])]]),
   ([1,2,3], [[], [], [(1, [(14, 1)])]]),
   ([1,2,4], [[], [], [(1, [(22, 1)])]]),
   ([1,2,5], [[], [], [(1, [(38, 1)])]]),
   ([1,2,6], [[], [], [(1, [(70, 1)])]]),
   ([1,2,7], [[], [], [(1, [(134, 1)])]]),
   ([1,3,4], [[], [], [(1, [(26, 1)])]]),
   ([1,3,5], [[], [], [(1, [(42, 1)])]]),
   ([1,3,6], [[], [], [(1, [(74, 1)])]]),
   ([1,3,7], [[], [], [(1, [(138, 1)])]]),
   ([1,4,5], [[], [], [(1, [(50, 1)])]]),
   ([1,4,6], [[], [], [(1, [(82, 1)])]]),
   ([1,4,7], [[], [], [(1, [(146, 1)])]]),
   ([1,5,6], [[], [], [(1, [(98, 1)])]]),
   ([1,5,7], [[], [], [(1, [(162, 1)])]]),
   ([1,6,7], [[], [], [(1, [(194, 1)])]]),
   ([2,3,4], [[], [], [(1, [(28, 1)])]]),
   ([2,3,5], [[], [], [(1, [(44, 1)])]]),
   ([2,3,6], [[], [], [(1, [(76, 1)])]]),
   ([2,3,7], [[], [], [(1, [(140, 1)])]]),
   ([2,4,5], [[], [], [(1, [(52, 1)])]]),
   ([2,4,6], [[], [], [(1, [(84, 1)])]]),
   ([2,4,7], [[], [], [(1, [(148, 1)])]]),
   ([2,5,6], [[], [], [(1, [(100, 1)])]]),
   ([2,5,7], [[], [], [(1, [(164, 1)])]]),
   ([2,6,7], [[], [], [(1, [(196, 1)])]]),
   ([3,4,5], [[], [], [(1, [(56, 1)])]]),
   ([3,4,6], [[], [], [(1, [(88, 1)])]]),
   ([3,4,7], [[], [], [(1, [(152, 1)])]]),
   ([3,5,6], [[], [], [(1, [(104, 1)])]]),
   ([3,5,7], [[], [], [(1, [(168, 1)])]]),
   ([3,6,7], [[], [], [(1, [(200, 1)])]]),
   ([4,5,6], [[], [], [(1, [(112, 1)])]]),
   ([4,5,7], [[], [], [(1, [(176, 1)])]]),
   ([4,6,7], [[], [], [(1, [(208, 1)])]]),
   ([5,6,7], [[], [], [(1, [(224, 1)])]])]
private theorem memoFamily8_lo_eq : dilFam 2 (famOf (frameSigns .e) (quadraticTableTail .e 4)) = memoFamily8_lo := by decide +kernel

private def memoFamily8_up : List (List (Fin 8) × TS) :=
  [([0], [[(-1, [])]]),
   ([1], [[(1, [])]]),
   ([2], [[(1, [])]]),
   ([3], [[(1, [])]]),
   ([4], [[(-1, [])]]),
   ([5], [[(-1, [])]]),
   ([6], [[(-1, [])]]),
   ([7], [[(1, [])]]),
   ([0,1], [[], []]),
   ([0,2], [[], []]),
   ([0,3], [[], []]),
   ([0,4], [[], [(-2, [(33, 1)]), (-2, [(129, 1)])]]),
   ([0,5], [[], [(-1, [(33, 1)]), (-2, [(129, 1)])]]),
   ([0,6], [[], [(-2, [(33, 1)]), (-2, [(129, 1)])]]),
   ([0,7], [[], []]),
   ([1,2], [[], []]),
   ([1,3], [[], [(-1, [(33, 1)])]]),
   ([1,4], [[], [(2, [(33, 1)]), (2, [(129, 1)])]]),
   ([1,5], [[], [(2, [(33, 1)]), (2, [(129, 1)])]]),
   ([1,6], [[], [(2, [(33, 1)]), (1, [(129, 1)])]]),
   ([1,7], [[], [(1, [(129, 1)])]]),
   ([2,3], [[], []]),
   ([2,4], [[], [(2, [(33, 1)]), (2, [(129, 1)])]]),
   ([2,5], [[], [(1, [(129, 1)])]]),
   ([2,6], [[], [(2, [(33, 1)]), (2, [(129, 1)])]]),
   ([2,7], [[], [(1, [(33, 1)]), (1, [(129, 1)])]]),
   ([3,4], [[], [(2, [(33, 1)]), (1, [(129, 1)])]]),
   ([3,5], [[], [(2, [(33, 1)]), (2, [(129, 1)])]]),
   ([3,6], [[], [(2, [(33, 1)]), (2, [(129, 1)])]]),
   ([3,7], [[], [(1, [(129, 1)])]]),
   ([4,5], [[], [(-2, [(33, 1)]), (-2, [(129, 1)])]]),
   ([4,6], [[], [(-3, [(33, 1)]), (-2, [(129, 1)])]]),
   ([4,7], [[], [(-1, [(129, 1)])]]),
   ([5,6], [[], [(-2, [(33, 1)]), (-2, [(129, 1)])]]),
   ([5,7], [[], [(-1, [(129, 1)])]]),
   ([6,7], [[], [(-1, [(129, 1)])]]),
   ([0,1,2], [[], [], [(1, [(263, 1)])]]),
   ([0,1,3], [[], [], [(1, [(267, 1)])]]),
   ([0,1,4], [[], [], [(1, [(275, 1)])]]),
   ([0,1,5], [[], [], [(1, [(291, 1)])]]),
   ([0,1,6], [[], [], [(1, [(323, 1)])]]),
   ([0,1,7], [[], [], [(1, [(387, 1)])]]),
   ([0,2,3], [[], [], [(1, [(269, 1)])]]),
   ([0,2,4], [[], [], [(1, [(277, 1)])]]),
   ([0,2,5], [[], [], [(1, [(293, 1)])]]),
   ([0,2,6], [[], [], [(1, [(325, 1)])]]),
   ([0,2,7], [[], [], [(1, [(389, 1)])]]),
   ([0,3,4], [[], [], [(1, [(281, 1)])]]),
   ([0,3,5], [[], [], [(1, [(297, 1)])]]),
   ([0,3,6], [[], [], [(1, [(329, 1)])]]),
   ([0,3,7], [[], [], [(1, [(393, 1)])]]),
   ([0,4,5], [[], [], [(1, [(305, 1)])]]),
   ([0,4,6], [[], [], [(1, [(337, 1)])]]),
   ([0,4,7], [[], [], [(1, [(401, 1)])]]),
   ([0,5,6], [[], [], [(1, [(353, 1)])]]),
   ([0,5,7], [[], [], [(1, [(417, 1)])]]),
   ([0,6,7], [[], [], [(1, [(449, 1)])]]),
   ([1,2,3], [[], [], [(1, [(270, 1)])]]),
   ([1,2,4], [[], [], [(1, [(278, 1)])]]),
   ([1,2,5], [[], [], [(1, [(294, 1)])]]),
   ([1,2,6], [[], [], [(1, [(326, 1)])]]),
   ([1,2,7], [[], [], [(1, [(390, 1)])]]),
   ([1,3,4], [[], [], [(1, [(282, 1)])]]),
   ([1,3,5], [[], [], [(1, [(298, 1)])]]),
   ([1,3,6], [[], [], [(1, [(330, 1)])]]),
   ([1,3,7], [[], [], [(1, [(394, 1)])]]),
   ([1,4,5], [[], [], [(1, [(306, 1)])]]),
   ([1,4,6], [[], [], [(1, [(338, 1)])]]),
   ([1,4,7], [[], [], [(1, [(402, 1)])]]),
   ([1,5,6], [[], [], [(1, [(354, 1)])]]),
   ([1,5,7], [[], [], [(1, [(418, 1)])]]),
   ([1,6,7], [[], [], [(1, [(450, 1)])]]),
   ([2,3,4], [[], [], [(1, [(284, 1)])]]),
   ([2,3,5], [[], [], [(1, [(300, 1)])]]),
   ([2,3,6], [[], [], [(1, [(332, 1)])]]),
   ([2,3,7], [[], [], [(1, [(396, 1)])]]),
   ([2,4,5], [[], [], [(1, [(308, 1)])]]),
   ([2,4,6], [[], [], [(1, [(340, 1)])]]),
   ([2,4,7], [[], [], [(1, [(404, 1)])]]),
   ([2,5,6], [[], [], [(1, [(356, 1)])]]),
   ([2,5,7], [[], [], [(1, [(420, 1)])]]),
   ([2,6,7], [[], [], [(1, [(452, 1)])]]),
   ([3,4,5], [[], [], [(1, [(312, 1)])]]),
   ([3,4,6], [[], [], [(1, [(344, 1)])]]),
   ([3,4,7], [[], [], [(1, [(408, 1)])]]),
   ([3,5,6], [[], [], [(1, [(360, 1)])]]),
   ([3,5,7], [[], [], [(1, [(424, 1)])]]),
   ([3,6,7], [[], [], [(1, [(456, 1)])]]),
   ([4,5,6], [[], [], [(1, [(368, 1)])]]),
   ([4,5,7], [[], [], [(1, [(432, 1)])]]),
   ([4,6,7], [[], [], [(1, [(464, 1)])]]),
   ([5,6,7], [[], [], [(1, [(480, 1)])]])]
private theorem memoFamily8_up_eq : dilFam 2 (famOfU (frameSigns .e) (quadraticTableTail .e 4)) = memoFamily8_up := by decide +kernel

private def drow0_B : List TS := [[[], [], []], [[(2, [])], [(1, [(33, 1)])], []], [[(2, [])], [(1, [(33, 1)])], []], [[], [], []]]
private def drow0_A : List TS := [[[(1, [])], [(-1, [(66, 1)])], [(1, [(193, 1)])]], [[(1, [])], [(1, [(66, 1)])], [(1, [(161, 1)])]], [[(1, [])], [(1, [(66, 1)])], [(1, [(161, 1)])]], [[(1, [])], [(-1, [(66, 1)])], [(1, [(145, 1)])]]]
private theorem drow0_lower : fLowers (fsparseT 2 (dilFam 2 (famOf (frameSigns .d) (quadraticTable .d)))) (constZ ![1,0,0,0,0,0,0,1,1,0,0]) oneZ =
    (drow0_B, drow0_A) := by
  rw [memoFamily0_lo_eq]
  apply Prod.ext <;> decide +kernel

private theorem drow0_b0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,0,1,1,0,0]) (fun l ↦ drow0_B.getD l []) tzero 0) (fUpperD oneZ (fun l ↦ drow0_A.getD l []) tone 0) = [[(-1, [])], [(3, [(66, 1)])], [(2, [(33, 1), (66, 1)]), (1, [(66, 2)]), (-2, [(161, 1)]), (-1, [(193, 1)]), (4, [(360, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow0_aj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,0,1,1,0,0]) (fun l ↦ drow0_B.getD l []) tone 1) (fUpperD oneZ (fun l ↦ drow0_A.getD l []) tzero 1) = [[(1, [])], [(1, [(33, 1)]), (-4, [(66, 1)])], [(-3, [(33, 1), (66, 1)]), (6, [(66, 2)]), (1, [(145, 1)]), (1, [(161, 1)]), (1, [(193, 1)]), (-2, [(420, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow0_bj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,0,1,1,0,0]) (fun l ↦ drow0_B.getD l []) tzero 1) (fUpperD oneZ (fun l ↦ drow0_A.getD l []) tone 1) = [[(-1, [])], [(-1, [(33, 1)]), (3, [(66, 1)])], [(2, [(33, 1), (66, 1)]), (-3, [(66, 2)]), (-1, [(145, 1)]), (1, [(161, 1)]), (-1, [(193, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow0_a0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,0,1,1,0,0]) (fun l ↦ drow0_B.getD l []) tone 0) (fUpperD oneZ (fun l ↦ drow0_A.getD l []) tzero 0) = [[(1, [])], [(-4, [(66, 1)])], [(-2, [(33, 1), (66, 1)]), (-2, [(66, 2)]), (2, [(161, 1)]), (1, [(193, 1)]), (-2, [(424, 1)]), (-2, [(456, 1)]), (4, [(480, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow0_test : singleJetTest 2 .d (quadraticTable .d) ![1,0,0,0,0,0,0,1,1,0,0] 1 =
    [(-4, [(66, 2)]), (-2, [(161, 1)]), (4, [(360, 1)]), (2, [(420, 1)]), (-2, [(424, 1)]), (-2, [(456, 1)]), (4, [(480, 1)])] := by
  unfold singleJetTest pairJet fCross2
  rw [drow0_lower]
  simp only [fCrossL, fUppers, getD_map_finRange]
  rw [drow0_b0, drow0_aj, drow0_bj, drow0_a0]
  decide +kernel

private def drow1_B : List TS := [[[], [], []], [[], [(-1, [(33, 1)])], []], [[], [(-1, [(33, 1)])], []], [[], [], []]]
private def drow1_A : List TS := [[[(1, [])], [(-1, [(66, 1)])], [(1, [(193, 1)])]], [[(1, [])], [(-1, [(66, 1)])], [(-1, [(161, 1)])]], [[(1, [])], [(-1, [(66, 1)])], [(-1, [(161, 1)])]], [[(1, [])], [(-1, [(66, 1)])], [(1, [(145, 1)])]]]
private theorem drow1_lower : fLowers (fsparseT 2 (dilFam 2 (famOf (frameSigns .d) (quadraticTable .d)))) (constZ ![1,0,0,0,0,0,0,-1,1,0,0]) oneZ =
    (drow1_B, drow1_A) := by
  rw [memoFamily0_lo_eq]
  apply Prod.ext <;> decide +kernel

private theorem drow1_b0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,0,-1,1,0,0]) (fun l ↦ drow1_B.getD l []) tzero 0) (fUpperD oneZ (fun l ↦ drow1_A.getD l []) tone 0) = [[(1, [])], [(-3, [(66, 1)])], [(2, [(33, 1), (66, 1)]), (3, [(66, 2)]), (-2, [(161, 1)]), (1, [(193, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow1_aj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,0,-1,1,0,0]) (fun l ↦ drow1_B.getD l []) tone 1) (fUpperD oneZ (fun l ↦ drow1_A.getD l []) tzero 1) = [[(1, [])], [(1, [(33, 1)]), (-2, [(66, 1)])], [(-1, [(33, 1), (66, 1)]), (1, [(145, 1)]), (-1, [(161, 1)]), (1, [(193, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow1_bj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,0,-1,1,0,0]) (fun l ↦ drow1_B.getD l []) tzero 1) (fUpperD oneZ (fun l ↦ drow1_A.getD l []) tone 1) = [[(1, [])], [(1, [(33, 1)]), (-3, [(66, 1)])], [(-2, [(33, 1), (66, 1)]), (3, [(66, 2)]), (1, [(145, 1)]), (-1, [(161, 1)]), (1, [(193, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow1_a0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,0,-1,1,0,0]) (fun l ↦ drow1_B.getD l []) tone 0) (fUpperD oneZ (fun l ↦ drow1_A.getD l []) tzero 0) = [[(1, [])], [(-2, [(66, 1)])], [(2, [(33, 1), (66, 1)]), (-2, [(161, 1)]), (1, [(193, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow1_test : singleJetTest 2 .d (quadraticTable .d) ![1,0,0,0,0,0,0,-1,1,0,0] 1 =
    [] := by
  unfold singleJetTest pairJet fCross2
  rw [drow1_lower]
  simp only [fCrossL, fUppers, getD_map_finRange]
  rw [drow1_b0, drow1_aj, drow1_bj, drow1_a0]
  decide +kernel

private def drow2_B : List TS := [[[(2, [])], [], []], [[(2, [])], [(1, [(33, 1)])], []], [[(2, [])], [(1, [(33, 1)])], []], [[(2, [])], [], []]]
private def drow2_A : List TS := [[[(1, [])], [(1, [(66, 1)])], [(-1, [(193, 1)])]], [[(1, [])], [(1, [(66, 1)])], [(1, [(161, 1)])]], [[(1, [])], [(1, [(66, 1)])], [(1, [(161, 1)])]], [[(1, [])], [(1, [(66, 1)])], [(-1, [(145, 1)])]]]
private theorem drow2_lower : fLowers (fsparseT 2 (dilFam 2 (famOf (frameSigns .d) (quadraticTable .d)))) (constZ ![1,0,0,0,0,0,0,1,-1,0,0]) oneZ =
    (drow2_B, drow2_A) := by
  rw [memoFamily0_lo_eq]
  apply Prod.ext <;> decide +kernel

private theorem drow2_b0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,0,1,-1,0,0]) (fun l ↦ drow2_B.getD l []) tzero 0) (fUpperD oneZ (fun l ↦ drow2_A.getD l []) tone 0) = [[(1, [])], [(-4, [(33, 1)]), (-3, [(66, 1)])], [(-2, [(33, 2)]), (-6, [(33, 1), (66, 1)]), (-1, [(66, 2)]), (2, [(161, 1)]), (1, [(193, 1)]), (4, [(312, 1)]), (4, [(344, 1)]), (4, [(360, 1)]), (-8, [(368, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow2_aj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,0,1,-1,0,0]) (fun l ↦ drow2_B.getD l []) tone 1) (fUpperD oneZ (fun l ↦ drow2_A.getD l []) tzero 1) = [[(1, [])], [(-1, [(33, 1)]), (-2, [(66, 1)])], [(-5, [(33, 1), (66, 1)]), (-8, [(66, 2)]), (-1, [(145, 1)]), (1, [(161, 1)]), (-1, [(193, 1)]), (2, [(404, 1)]), (2, [(420, 1)]), (4, [(432, 1)]), (2, [(452, 1)]), (4, [(464, 1)]), (4, [(480, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow2_bj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,0,1,-1,0,0]) (fun l ↦ drow2_B.getD l []) tzero 1) (fUpperD oneZ (fun l ↦ drow2_A.getD l []) tone 1) = [[(1, [])], [(-5, [(33, 1)]), (-3, [(66, 1)])], [(-6, [(33, 1), (66, 1)]), (-1, [(66, 2)]), (1, [(145, 1)]), (3, [(161, 1)]), (1, [(193, 1)]), (-4, [(308, 1)]), (-4, [(340, 1)]), (-4, [(356, 1)]), (-8, [(368, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow2_a0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,0,1,-1,0,0]) (fun l ↦ drow2_B.getD l []) tone 0) (fUpperD oneZ (fun l ↦ drow2_A.getD l []) tzero 0) = [[(1, [])], [(-2, [(66, 1)])], [(-2, [(33, 1), (66, 1)]), (-8, [(66, 2)]), (2, [(161, 1)]), (-1, [(193, 1)]), (-2, [(408, 1)]), (-2, [(424, 1)]), (4, [(432, 1)]), (-2, [(456, 1)]), (4, [(464, 1)]), (4, [(480, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow2_test : singleJetTest 2 .d (quadraticTable .d) ![1,0,0,0,0,0,0,1,-1,0,0] 1 =
    [(2, [(33, 2)]), (-2, [(33, 1), (66, 1)]), (-2, [(145, 1)]), (-2, [(161, 1)]), (4, [(308, 1)]), (4, [(312, 1)]), (4, [(340, 1)]), (4, [(344, 1)]), (4, [(356, 1)]), (4, [(360, 1)]), (2, [(404, 1)]), (2, [(408, 1)]), (2, [(420, 1)]), (2, [(424, 1)]), (2, [(452, 1)]), (2, [(456, 1)])] := by
  unfold singleJetTest pairJet fCross2
  rw [drow2_lower]
  simp only [fCrossL, fUppers, getD_map_finRange]
  rw [drow2_b0, drow2_aj, drow2_bj, drow2_a0]
  decide +kernel

private def drow3_B : List TS := [[[(2, [])], [], []], [[], [(-1, [(33, 1)])], []], [[], [(-1, [(33, 1)])], []], [[(2, [])], [], []]]
private def drow3_A : List TS := [[[(1, [])], [(1, [(66, 1)])], [(-1, [(193, 1)])]], [[(1, [])], [(-1, [(66, 1)])], [(-1, [(161, 1)])]], [[(1, [])], [(-1, [(66, 1)])], [(-1, [(161, 1)])]], [[(1, [])], [(1, [(66, 1)])], [(-1, [(145, 1)])]]]
private theorem drow3_lower : fLowers (fsparseT 2 (dilFam 2 (famOf (frameSigns .d) (quadraticTable .d)))) (constZ ![1,0,0,0,0,0,0,-1,-1,0,0]) oneZ =
    (drow3_B, drow3_A) := by
  rw [memoFamily0_lo_eq]
  apply Prod.ext <;> decide +kernel

private theorem drow3_b0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,0,-1,-1,0,0]) (fun l ↦ drow3_B.getD l []) tzero 0) (fUpperD oneZ (fun l ↦ drow3_A.getD l []) tone 0) = [[(3, [])], [(-5, [(66, 1)])], [(2, [(33, 2)]), (6, [(33, 1), (66, 1)]), (1, [(66, 2)]), (-6, [(161, 1)]), (-1, [(193, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow3_aj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,0,-1,-1,0,0]) (fun l ↦ drow3_B.getD l []) tone 1) (fUpperD oneZ (fun l ↦ drow3_A.getD l []) tzero 1) = [[(1, [])], [(-1, [(33, 1)])], [(1, [(33, 1), (66, 1)]), (-2, [(66, 2)]), (-1, [(145, 1)]), (-1, [(161, 1)]), (-1, [(193, 1)]), (2, [(404, 1)]), (2, [(452, 1)]), (4, [(464, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow3_bj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,0,-1,-1,0,0]) (fun l ↦ drow3_B.getD l []) tzero 1) (fUpperD oneZ (fun l ↦ drow3_A.getD l []) tone 1) = [[(3, [])], [(-3, [(33, 1)]), (-5, [(66, 1)])], [(6, [(33, 1), (66, 1)]), (5, [(66, 2)]), (-1, [(145, 1)]), (-3, [(161, 1)]), (-1, [(193, 1)]), (-4, [(340, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow3_a0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,0,-1,-1,0,0]) (fun l ↦ drow3_B.getD l []) tone 0) (fUpperD oneZ (fun l ↦ drow3_A.getD l []) tzero 0) = [[(1, [])], [], [(2, [(33, 1), (66, 1)]), (-2, [(66, 2)]), (-2, [(161, 1)]), (-1, [(193, 1)]), (2, [(408, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow3_test : singleJetTest 2 .d (quadraticTable .d) ![1,0,0,0,0,0,0,-1,-1,0,0] 1 =
    [(2, [(33, 2)]), (2, [(33, 1), (66, 1)]), (-4, [(66, 2)]), (-2, [(145, 1)]), (4, [(340, 1)]), (6, [(404, 1)]), (-6, [(408, 1)]), (6, [(452, 1)]), (12, [(464, 1)])] := by
  unfold singleJetTest pairJet fCross2
  rw [drow3_lower]
  simp only [fCrossL, fUppers, getD_map_finRange]
  rw [drow3_b0, drow3_aj, drow3_bj, drow3_a0]
  decide +kernel

private def drow4_B : List TS := [[[(2, [])], [(1, [(33, 1)])], []], [[], [], []], [[], [], []], [[(2, [])], [(1, [(33, 1)])], []]]
private def drow4_A : List TS := [[[(1, [])], [(1, [(66, 1)])], [(1, [(161, 1)])]], [[(1, [])], [(-1, [(66, 1)])], [(1, [(193, 1)])]], [[(1, [])], [(-1, [(66, 1)])], [(1, [(145, 1)])]], [[(1, [])], [(1, [(66, 1)])], [(1, [(161, 1)])]]]
private theorem drow4_lower : fLowers (fsparseT 2 (dilFam 2 (famOf (frameSigns .d) (quadraticTable .d)))) (constZ ![1,0,0,0,0,0,1,0,0,1,0]) oneZ =
    (drow4_B, drow4_A) := by
  rw [memoFamily0_lo_eq]
  apply Prod.ext <;> decide +kernel

private theorem drow4_b0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,1,0,0,1,0]) (fun l ↦ drow4_B.getD l []) tzero 0) (fUpperD oneZ (fun l ↦ drow4_A.getD l []) tone 0) = [[(3, [])], [(1, [(33, 1)]), (-7, [(66, 1)])], [(-3, [(33, 1), (66, 1)]), (5, [(66, 2)]), (3, [(145, 1)]), (1, [(161, 1)]), (3, [(193, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow4_aj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,1,0,0,1,0]) (fun l ↦ drow4_B.getD l []) tone 1) (fUpperD oneZ (fun l ↦ drow4_A.getD l []) tzero 1) = [[(1, [])], [], [(-2, [(66, 2)]), (2, [(161, 1)]), (1, [(193, 1)]), (-2, [(408, 1)]), (-2, [(456, 1)]), (4, [(464, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow4_bj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,1,0,0,1,0]) (fun l ↦ drow4_B.getD l []) tzero 1) (fUpperD oneZ (fun l ↦ drow4_A.getD l []) tone 1) = [[(3, [])], [(-2, [(33, 1)]), (-7, [(66, 1)])], [(-4, [(33, 2)]), (-3, [(33, 1), (66, 1)]), (5, [(66, 2)]), (2, [(161, 1)]), (3, [(193, 1)]), (4, [(344, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow4_a0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,1,0,0,1,0]) (fun l ↦ drow4_B.getD l []) tone 0) (fUpperD oneZ (fun l ↦ drow4_A.getD l []) tzero 0) = [[(1, [])], [(1, [(33, 1)])], [(-1, [(33, 1), (66, 1)]), (-2, [(66, 2)]), (1, [(145, 1)]), (1, [(161, 1)]), (1, [(193, 1)]), (-2, [(404, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow4_test : singleJetTest 2 .d (quadraticTable .d) ![1,0,0,0,0,0,1,0,0,1,0] 1 =
    [(6, [(33, 2)]), (10, [(33, 1), (66, 1)]), (2, [(161, 1)]), (-4, [(344, 1)]), (6, [(404, 1)]), (-6, [(408, 1)]), (-6, [(456, 1)]), (12, [(464, 1)])] := by
  unfold singleJetTest pairJet fCross2
  rw [drow4_lower]
  simp only [fCrossL, fUppers, getD_map_finRange]
  rw [drow4_b0, drow4_aj, drow4_bj, drow4_a0]
  decide +kernel

private def drow5_B : List TS := [[[(2, [])], [(1, [(33, 1)])], []], [[(2, [])], [], []], [[], [], []], [[], [(-1, [(33, 1)])], []]]
private def drow5_A : List TS := [[[(1, [])], [(1, [(66, 1)])], [(1, [(161, 1)])]], [[(1, [])], [(1, [(66, 1)])], [(-1, [(193, 1)])]], [[(1, [])], [(-1, [(66, 1)])], [(1, [(145, 1)])]], [[(1, [])], [(-1, [(66, 1)])], [(-1, [(161, 1)])]]]
private theorem drow5_lower : fLowers (fsparseT 2 (dilFam 2 (famOf (frameSigns .d) (quadraticTable .d)))) (constZ ![1,0,0,0,0,0,1,0,0,-1,0]) oneZ =
    (drow5_B, drow5_A) := by
  rw [memoFamily0_lo_eq]
  apply Prod.ext <;> decide +kernel

private theorem drow5_b0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,1,0,0,-1,0]) (fun l ↦ drow5_B.getD l []) tzero 0) (fUpperD oneZ (fun l ↦ drow5_A.getD l []) tone 0) = [[(1, [])], [(1, [(33, 1)]), (-1, [(66, 1)])], [(-1, [(33, 1), (66, 1)]), (-1, [(66, 2)]), (1, [(145, 1)]), (-1, [(161, 1)]), (-3, [(193, 1)]), (4, [(308, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow5_aj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,1,0,0,-1,0]) (fun l ↦ drow5_B.getD l []) tone 1) (fUpperD oneZ (fun l ↦ drow5_A.getD l []) tzero 1) = [[(1, [])], [(-2, [(66, 1)])], [(-1, [(193, 1)]), (2, [(408, 1)]), (2, [(424, 1)]), (4, [(432, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow5_bj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,1,0,0,-1,0]) (fun l ↦ drow5_B.getD l []) tzero 1) (fUpperD oneZ (fun l ↦ drow5_A.getD l []) tone 1) = [[(1, [])], [(-1, [(66, 1)])], [(2, [(33, 2)]), (3, [(33, 1), (66, 1)]), (-1, [(66, 2)]), (-2, [(161, 1)]), (-3, [(193, 1)]), (-4, [(312, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow5_a0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,1,0,0,-1,0]) (fun l ↦ drow5_B.getD l []) tone 0) (fUpperD oneZ (fun l ↦ drow5_A.getD l []) tzero 0) = [[(1, [])], [(1, [(33, 1)]), (-2, [(66, 1)])], [(1, [(33, 1), (66, 1)]), (1, [(145, 1)]), (1, [(161, 1)]), (-1, [(193, 1)]), (-2, [(404, 1)]), (-2, [(420, 1)]), (4, [(432, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow5_test : singleJetTest 2 .d (quadraticTable .d) ![1,0,0,0,0,0,1,0,0,-1,0] 1 =
    [(-2, [(33, 2)]), (-6, [(33, 1), (66, 1)]), (4, [(308, 1)]), (4, [(312, 1)]), (2, [(404, 1)]), (2, [(408, 1)]), (2, [(420, 1)]), (2, [(424, 1)])] := by
  unfold singleJetTest pairJet fCross2
  rw [drow5_lower]
  simp only [fCrossL, fUppers, getD_map_finRange]
  rw [drow5_b0, drow5_aj, drow5_bj, drow5_a0]
  decide +kernel

private def drow6_B : List TS := [[[], [(-1, [(33, 1)])], []], [[], [], []], [[(2, [])], [], []], [[(2, [])], [(1, [(33, 1)])], []]]
private def drow6_A : List TS := [[[(1, [])], [(-1, [(66, 1)])], [(-1, [(161, 1)])]], [[(1, [])], [(-1, [(66, 1)])], [(1, [(193, 1)])]], [[(1, [])], [(1, [(66, 1)])], [(-1, [(145, 1)])]], [[(1, [])], [(1, [(66, 1)])], [(1, [(161, 1)])]]]
private theorem drow6_lower : fLowers (fsparseT 2 (dilFam 2 (famOf (frameSigns .d) (quadraticTable .d)))) (constZ ![1,0,0,0,0,0,-1,0,0,1,0]) oneZ =
    (drow6_B, drow6_A) := by
  rw [memoFamily0_lo_eq]
  apply Prod.ext <;> decide +kernel

private theorem drow6_b0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,-1,0,0,1,0]) (fun l ↦ drow6_B.getD l []) tzero 0) (fUpperD oneZ (fun l ↦ drow6_A.getD l []) tone 0) = [[(1, [])], [(-1, [(33, 1)]), (-1, [(66, 1)])], [(2, [(33, 2)]), (3, [(33, 1), (66, 1)]), (-1, [(66, 2)]), (1, [(145, 1)]), (-1, [(161, 1)]), (1, [(193, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow6_aj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,-1,0,0,1,0]) (fun l ↦ drow6_B.getD l []) tone 1) (fUpperD oneZ (fun l ↦ drow6_A.getD l []) tzero 1) = [[(1, [])], [(-2, [(66, 1)])], [(1, [(193, 1)]), (-2, [(456, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow6_bj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,-1,0,0,1,0]) (fun l ↦ drow6_B.getD l []) tzero 1) (fUpperD oneZ (fun l ↦ drow6_A.getD l []) tone 1) = [[(1, [])], [(-1, [(66, 1)])], [(2, [(33, 2)]), (3, [(33, 1), (66, 1)]), (-1, [(66, 2)]), (-2, [(161, 1)]), (1, [(193, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow6_a0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,-1,0,0,1,0]) (fun l ↦ drow6_B.getD l []) tone 0) (fUpperD oneZ (fun l ↦ drow6_A.getD l []) tzero 0) = [[(1, [])], [(-1, [(33, 1)]), (-2, [(66, 1)])], [(1, [(33, 1), (66, 1)]), (-1, [(145, 1)]), (-1, [(161, 1)]), (1, [(193, 1)]), (2, [(452, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow6_test : singleJetTest 2 .d (quadraticTable .d) ![1,0,0,0,0,0,-1,0,0,1,0] 1 =
    [(2, [(145, 1)]), (2, [(161, 1)]), (-2, [(452, 1)]), (-2, [(456, 1)])] := by
  unfold singleJetTest pairJet fCross2
  rw [drow6_lower]
  simp only [fCrossL, fUppers, getD_map_finRange]
  rw [drow6_b0, drow6_aj, drow6_bj, drow6_a0]
  decide +kernel

private def drow7_B : List TS := [[[], [(-1, [(33, 1)])], []], [[(2, [])], [], []], [[(2, [])], [], []], [[], [(-1, [(33, 1)])], []]]
private def drow7_A : List TS := [[[(1, [])], [(-1, [(66, 1)])], [(-1, [(161, 1)])]], [[(1, [])], [(1, [(66, 1)])], [(-1, [(193, 1)])]], [[(1, [])], [(1, [(66, 1)])], [(-1, [(145, 1)])]], [[(1, [])], [(-1, [(66, 1)])], [(-1, [(161, 1)])]]]
private theorem drow7_lower : fLowers (fsparseT 2 (dilFam 2 (famOf (frameSigns .d) (quadraticTable .d)))) (constZ ![1,0,0,0,0,0,-1,0,0,-1,0]) oneZ =
    (drow7_B, drow7_A) := by
  rw [memoFamily0_lo_eq]
  apply Prod.ext <;> decide +kernel

private theorem drow7_b0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,-1,0,0,-1,0]) (fun l ↦ drow7_B.getD l []) tzero 0) (fUpperD oneZ (fun l ↦ drow7_A.getD l []) tone 0) = [[(-1, [])], [(-1, [(33, 1)]), (1, [(66, 1)])], [(2, [(33, 2)]), (1, [(33, 1), (66, 1)]), (1, [(66, 2)]), (3, [(145, 1)]), (1, [(161, 1)]), (-1, [(193, 1)]), (-4, [(356, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow7_aj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,-1,0,0,-1,0]) (fun l ↦ drow7_B.getD l []) tone 1) (fUpperD oneZ (fun l ↦ drow7_A.getD l []) tzero 1) = [[(1, [])], [(-4, [(66, 1)])], [(6, [(66, 2)]), (-2, [(161, 1)]), (-1, [(193, 1)]), (2, [(424, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow7_bj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,-1,0,0,-1,0]) (fun l ↦ drow7_B.getD l []) tzero 1) (fUpperD oneZ (fun l ↦ drow7_A.getD l []) tone 1) = [[(-1, [])], [(-2, [(33, 1)]), (1, [(66, 1)])], [(1, [(33, 1), (66, 1)]), (1, [(66, 2)]), (2, [(161, 1)]), (-1, [(193, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow7_a0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .d) (quadraticTable .d)))) (fUpperN (constZ ![1,0,0,0,0,0,-1,0,0,-1,0]) (fun l ↦ drow7_B.getD l []) tone 0) (fUpperD oneZ (fun l ↦ drow7_A.getD l []) tzero 0) = [[(1, [])], [(-1, [(33, 1)]), (-4, [(66, 1)])], [(-1, [(33, 1), (66, 1)]), (-2, [(66, 2)]), (-1, [(145, 1)]), (-1, [(161, 1)]), (-1, [(193, 1)]), (2, [(420, 1)]), (2, [(452, 1)]), (4, [(480, 1)])]] := by
  rw [memoFamily0_up_eq]
  decide +kernel

private theorem drow7_test : singleJetTest 2 .d (quadraticTable .d) ![1,0,0,0,0,0,-1,0,0,-1,0] 1 =
    [(-4, [(33, 1), (66, 1)]), (-8, [(66, 2)]), (2, [(145, 1)]), (-4, [(356, 1)]), (2, [(420, 1)]), (-2, [(424, 1)]), (2, [(452, 1)]), (4, [(480, 1)])] := by
  unfold singleJetTest pairJet fCross2
  rw [drow7_lower]
  simp only [fCrossL, fUppers, getD_map_finRange]
  rw [drow7_b0, drow7_aj, drow7_bj, drow7_a0]
  decide +kernel

private def higher_d1_B : List TS := [[[], [], [], []], [[], [], [], []], [[(1, [])], [], [], []], [[(2, [])], [], [], []]]
private def higher_d1_A : List TS := [[[(1, [])], [], [(1, [(7, 1)])], []], [[(1, [])], [], [(1, [(7, 1)])], []], [[(1, [])], [], [], []], [[(1, [])], [(-1, [(33, 1)])], [(-1, [(7, 1)])], []]]
private theorem higher_d1_lower : fLowers (fsparseT 3 (dilFam 3 (famOf (frameSigns .d) (dEdgeMixedTable)))) (constZ ![1,0,-1,0,0,0,0,0,0,0,0]) oneZ =
    (higher_d1_B, higher_d1_A) := by
  rw [memoFamily1_lo_eq]
  apply Prod.ext <;> decide +kernel

private theorem higher_d1_b0 : (fsparseT 3 (dilFam 3 (famOfU (frameSigns .d) (dEdgeMixedTable)))) (fUpperN (constZ ![1,0,-1,0,0,0,0,0,0,0,0]) (fun l ↦ higher_d1_B.getD l []) tzero 0) (fUpperD oneZ (fun l ↦ higher_d1_A.getD l []) tone 0) = [[(1, [])], [], [(2, [(7, 1)])], []] := by
  rw [memoFamily1_up_eq]
  decide +kernel

private theorem higher_d1_aj : (fsparseT 3 (dilFam 3 (famOfU (frameSigns .d) (dEdgeMixedTable)))) (fUpperN (constZ ![1,0,-1,0,0,0,0,0,0,0,0]) (fun l ↦ higher_d1_B.getD l []) tone 2) (fUpperD oneZ (fun l ↦ higher_d1_A.getD l []) tzero 2) = [[(1, [])], [(1, [(33, 1)])], [(2, [(7, 1)])], [(-1, [(7, 1), (33, 1)])]] := by
  rw [memoFamily1_up_eq]
  decide +kernel

private theorem higher_d1_bj : (fsparseT 3 (dilFam 3 (famOfU (frameSigns .d) (dEdgeMixedTable)))) (fUpperN (constZ ![1,0,-1,0,0,0,0,0,0,0,0]) (fun l ↦ higher_d1_B.getD l []) tzero 2) (fUpperD oneZ (fun l ↦ higher_d1_A.getD l []) tone 2) = [[(1, [])], [(1, [(33, 1)])], [(2, [(7, 1)])], [(1, [(7, 1), (33, 1)])]] := by
  rw [memoFamily1_up_eq]
  decide +kernel

private theorem higher_d1_a0 : (fsparseT 3 (dilFam 3 (famOfU (frameSigns .d) (dEdgeMixedTable)))) (fUpperN (constZ ![1,0,-1,0,0,0,0,0,0,0,0]) (fun l ↦ higher_d1_B.getD l []) tone 0) (fUpperD oneZ (fun l ↦ higher_d1_A.getD l []) tzero 0) = [[(1, [])], [], [(2, [(7, 1)])], []] := by
  rw [memoFamily1_up_eq]
  decide +kernel

private theorem higher_d1_test : singleJetTest 3 .d (dEdgeMixedTable) ![1,0,-1,0,0,0,0,0,0,0,0] 2 =
    [(-2, [(7, 1), (33, 1)])] := by
  unfold singleJetTest pairJet fCross2
  rw [higher_d1_lower]
  simp only [fCrossL, fUppers, getD_map_finRange]
  rw [higher_d1_b0, higher_d1_aj, higher_d1_bj, higher_d1_a0]
  decide +kernel

private def higher_d2_B : List TS := [[[], [], [], []], [[], [], [], []], [[(1, [])], [], [], []], [[(2, [])], [], [], []]]
private def higher_d2_A : List TS := [[[(1, [])], [(-1, [(66, 1)])], [(1, [(7, 1)])], []], [[(1, [])], [(-1, [(66, 1)])], [(1, [(7, 1)])], []], [[(1, [])], [], [], []], [[(1, [])], [(1, [(66, 1)])], [(-1, [(7, 1)])], []]]
private theorem higher_d2_lower : fLowers (fsparseT 3 (dilFam 3 (famOf (frameSigns .d) (dMiwaMixedTable)))) (constZ ![1,0,-1,0,0,0,0,0,0,0,0]) oneZ =
    (higher_d2_B, higher_d2_A) := by
  rw [memoFamily2_lo_eq]
  apply Prod.ext <;> decide +kernel

private theorem higher_d2_b0 : (fsparseT 3 (dilFam 3 (famOfU (frameSigns .d) (dMiwaMixedTable)))) (fUpperN (constZ ![1,0,-1,0,0,0,0,0,0,0,0]) (fun l ↦ higher_d2_B.getD l []) tzero 0) (fUpperD oneZ (fun l ↦ higher_d2_A.getD l []) tone 0) = [[(1, [])], [(-2, [(66, 1)])], [(2, [(7, 1)]), (1, [(66, 2)])], [(-2, [(7, 1), (66, 1)])]] := by
  rw [memoFamily2_up_eq]
  decide +kernel

private theorem higher_d2_aj : (fsparseT 3 (dilFam 3 (famOfU (frameSigns .d) (dMiwaMixedTable)))) (fUpperN (constZ ![1,0,-1,0,0,0,0,0,0,0,0]) (fun l ↦ higher_d2_B.getD l []) tone 2) (fUpperD oneZ (fun l ↦ higher_d2_A.getD l []) tzero 2) = [[(1, [])], [(-2, [(66, 1)])], [(2, [(7, 1)]), (1, [(66, 2)])], []] := by
  rw [memoFamily2_up_eq]
  decide +kernel

private theorem higher_d2_bj : (fsparseT 3 (dilFam 3 (famOfU (frameSigns .d) (dMiwaMixedTable)))) (fUpperN (constZ ![1,0,-1,0,0,0,0,0,0,0,0]) (fun l ↦ higher_d2_B.getD l []) tzero 2) (fUpperD oneZ (fun l ↦ higher_d2_A.getD l []) tone 2) = [[(1, [])], [(-2, [(66, 1)])], [(2, [(7, 1)]), (1, [(66, 2)])], [(-2, [(7, 1), (66, 1)])]] := by
  rw [memoFamily2_up_eq]
  decide +kernel

private theorem higher_d2_a0 : (fsparseT 3 (dilFam 3 (famOfU (frameSigns .d) (dMiwaMixedTable)))) (fUpperN (constZ ![1,0,-1,0,0,0,0,0,0,0,0]) (fun l ↦ higher_d2_B.getD l []) tone 0) (fUpperD oneZ (fun l ↦ higher_d2_A.getD l []) tzero 0) = [[(1, [])], [(-2, [(66, 1)])], [(2, [(7, 1)]), (1, [(66, 2)])], [(-2, [(7, 1), (66, 1)])]] := by
  rw [memoFamily2_up_eq]
  decide +kernel

private theorem higher_d2_test : singleJetTest 3 .d (dMiwaMixedTable) ![1,0,-1,0,0,0,0,0,0,0,0] 2 =
    [(2, [(7, 1), (66, 1)])] := by
  unfold singleJetTest pairJet fCross2
  rw [higher_d2_lower]
  simp only [fCrossL, fUppers, getD_map_finRange]
  rw [higher_d2_b0, higher_d2_aj, higher_d2_bj, higher_d2_a0]
  decide +kernel

private def higher_e1_B : List TS := [[[(1, [])], [], [], []], [[(1, [])], [], [], []], [[], [], [], []], [[(1, [])], [], [], []]]
private def higher_e1_A : List TS := [[[(1, [])], [(1, [(33, 1)])], [], []], [[(1, [])], [(1, [(33, 1)])], [], []], [[(1, [])], [], [], []], [[(1, [])], [], [], []]]
private theorem higher_e1_lower : fLowers (fsparseT 3 (dilFam 3 (famOf (frameSigns .e) (eMixedTable)))) (constZ ![0,0,1,0,0,0,0,0,0,0,0]) oneZ =
    (higher_e1_B, higher_e1_A) := by
  rw [memoFamily3_lo_eq]
  apply Prod.ext <;> decide +kernel

private theorem higher_e1_b0 : (fsparseT 3 (dilFam 3 (famOfU (frameSigns .e) (eMixedTable)))) (fUpperN (constZ ![0,0,1,0,0,0,0,0,0,0,0]) (fun l ↦ higher_e1_B.getD l []) tzero 0) (fUpperD oneZ (fun l ↦ higher_e1_A.getD l []) tone 0) = [[(2, [])], [(2, [(33, 1)])], [], []] := by
  rw [memoFamily3_up_eq]
  decide +kernel

private theorem higher_e1_aj : (fsparseT 3 (dilFam 3 (famOfU (frameSigns .e) (eMixedTable)))) (fUpperN (constZ ![0,0,1,0,0,0,0,0,0,0,0]) (fun l ↦ higher_e1_B.getD l []) tone 2) (fUpperD oneZ (fun l ↦ higher_e1_A.getD l []) tzero 2) = [[(1, [])], [(-1, [(33, 1)])], [(3, [(7, 1)]), (4, [(19, 1)])], []] := by
  rw [memoFamily3_up_eq]
  decide +kernel

private theorem higher_e1_bj : (fsparseT 3 (dilFam 3 (famOfU (frameSigns .e) (eMixedTable)))) (fUpperN (constZ ![0,0,1,0,0,0,0,0,0,0,0]) (fun l ↦ higher_e1_B.getD l []) tzero 2) (fUpperD oneZ (fun l ↦ higher_e1_A.getD l []) tone 2) = [[(2, [])], [], [], []] := by
  rw [memoFamily3_up_eq]
  decide +kernel

private theorem higher_e1_a0 : (fsparseT 3 (dilFam 3 (famOfU (frameSigns .e) (eMixedTable)))) (fUpperN (constZ ![0,0,1,0,0,0,0,0,0,0,0]) (fun l ↦ higher_e1_B.getD l []) tone 0) (fUpperD oneZ (fun l ↦ higher_e1_A.getD l []) tzero 0) = [[(1, [])], [], [(3, [(7, 1)]), (4, [(19, 1)]), (-1, [(33, 2)])], []] := by
  rw [memoFamily3_up_eq]
  decide +kernel

private theorem higher_e1_test : singleJetTest 3 .e (eMixedTable) ![0,0,1,0,0,0,0,0,0,0,0] 2 =
    [(6, [(7, 1), (33, 1)]), (8, [(19, 1), (33, 1)])] := by
  unfold singleJetTest pairJet fCross2
  rw [higher_e1_lower]
  simp only [fCrossL, fUppers, getD_map_finRange]
  rw [higher_e1_b0, higher_e1_aj, higher_e1_bj, higher_e1_a0]
  decide +kernel

private def higher_e2_B : List TS := [[[(-2, [])], [], [], []], [[(-2, [])], [], [], []], [[(-1, [])], [], [], []], [[(-2, [])], [], [], []]]
private def higher_e2_A : List TS := [[[(1, [])], [(-2, [(33, 1)])], [(1, [(19, 1)])], []], [[(1, [])], [(-2, [(33, 1)])], [(1, [(19, 1)])], []], [[(1, [])], [(-1, [(33, 1)])], [], []], [[(1, [])], [(-1, [(33, 1)])], [(1, [(19, 1)])], []]]
private theorem higher_e2_lower : fLowers (fsparseT 3 (dilFam 3 (famOf (frameSigns .e) (eMixedTable)))) (constZ ![1,0,-1,0,0,0,0,0,0,0,0]) oneZ =
    (higher_e2_B, higher_e2_A) := by
  rw [memoFamily3_lo_eq]
  apply Prod.ext <;> decide +kernel

private theorem higher_e2_b0 : (fsparseT 3 (dilFam 3 (famOfU (frameSigns .e) (eMixedTable)))) (fUpperN (constZ ![1,0,-1,0,0,0,0,0,0,0,0]) (fun l ↦ higher_e2_B.getD l []) tzero 0) (fUpperD oneZ (fun l ↦ higher_e2_A.getD l []) tone 0) = [[(-5, [])], [(14, [(33, 1)])], [(-12, [(7, 1)]), (-22, [(19, 1)]), (-8, [(33, 2)])], [(6, [(19, 1), (33, 1)])]] := by
  rw [memoFamily3_up_eq]
  decide +kernel

private theorem higher_e2_aj : (fsparseT 3 (dilFam 3 (famOfU (frameSigns .e) (eMixedTable)))) (fUpperN (constZ ![1,0,-1,0,0,0,0,0,0,0,0]) (fun l ↦ higher_e2_B.getD l []) tone 2) (fUpperD oneZ (fun l ↦ higher_e2_A.getD l []) tzero 2) = [[(1, [])], [(1, [(33, 1)])], [(24, [(7, 1)]), (34, [(19, 1)]), (-4, [(33, 2)])], [(-30, [(7, 1), (33, 1)]), (-39, [(19, 1), (33, 1)]), (2, [(33, 3)]), (4, [(496, 1)])]] := by
  rw [memoFamily3_up_eq]
  decide +kernel

private theorem higher_e2_bj : (fsparseT 3 (dilFam 3 (famOfU (frameSigns .e) (eMixedTable)))) (fUpperN (constZ ![1,0,-1,0,0,0,0,0,0,0,0]) (fun l ↦ higher_e2_B.getD l []) tzero 2) (fUpperD oneZ (fun l ↦ higher_e2_A.getD l []) tone 2) = [[(-5, [])], [(9, [(33, 1)])], [(-12, [(7, 1)]), (-22, [(19, 1)]), (-4, [(33, 2)])], [(7, [(19, 1), (33, 1)])]] := by
  rw [memoFamily3_up_eq]
  decide +kernel

private theorem higher_e2_a0 : (fsparseT 3 (dilFam 3 (famOfU (frameSigns .e) (eMixedTable)))) (fUpperN (constZ ![1,0,-1,0,0,0,0,0,0,0,0]) (fun l ↦ higher_e2_B.getD l []) tone 0) (fUpperD oneZ (fun l ↦ higher_e2_A.getD l []) tzero 0) = [[(1, [])], [], [(24, [(7, 1)]), (34, [(19, 1)]), (-6, [(33, 2)])], [(-36, [(7, 1), (33, 1)]), (-48, [(19, 1), (33, 1)]), (4, [(33, 3)]), (4, [(496, 1)])]] := by
  rw [memoFamily3_up_eq]
  decide +kernel

private theorem higher_e2_test : singleJetTest 3 .e (eMixedTable) ![1,0,-1,0,0,0,0,0,0,0,0] 2 =
    [(78, [(7, 1), (33, 1)]), (102, [(19, 1), (33, 1)])] := by
  unfold singleJetTest pairJet fCross2
  rw [higher_e2_lower]
  simp only [fCrossL, fUppers, getD_map_finRange]
  rw [higher_e2_b0, higher_e2_aj, higher_e2_bj, higher_e2_a0]
  decide +kernel

private def higher_fifth_B : List TS := [[[(-2, [])], [], [], [], []], [[(-1, [])], [], [], [], []], [[], [], [], [], []], [[(-1, [])], [], [], [], []]]
private def higher_fifth_A : List TS := [[[(1, [])], [], [(2, [(7, 1)]), (3, [(19, 1)])], [], []], [[(1, [])], [], [], [], []], [[(1, [])], [], [], [], []], [[(1, [])], [], [], [], []]]
private theorem higher_fifth_lower : fLowers (fsparseT 4 (dilFam 4 (famOf (frameSigns .e) (pureCubicTable .e)))) (constZ ![0,0,0,0,0,1,0,0,1,0,0]) oneZ =
    (higher_fifth_B, higher_fifth_A) := by
  rw [memoFamily4_lo_eq]
  apply Prod.ext <;> decide +kernel

private theorem higher_fifth_b0 : (fsparseT 4 (dilFam 4 (famOfU (frameSigns .e) (pureCubicTable .e)))) (fUpperN (constZ ![0,0,0,0,0,1,0,0,1,0,0]) (fun l ↦ higher_fifth_B.getD l []) tzero 0) (fUpperD oneZ (fun l ↦ higher_fifth_A.getD l []) tone 0) = [[(-2, [])], [], [(2, [(7, 1)]), (4, [(19, 1)])], [], []] := by
  rw [memoFamily4_up_eq]
  decide +kernel

private theorem higher_fifth_aj : (fsparseT 4 (dilFam 4 (famOfU (frameSigns .e) (pureCubicTable .e)))) (fUpperN (constZ ![0,0,0,0,0,1,0,0,1,0,0]) (fun l ↦ higher_fifth_B.getD l []) tone 3) (fUpperD oneZ (fun l ↦ higher_fifth_A.getD l []) tzero 3) = [[(1, [])], [], [(3, [(7, 1)]), (4, [(19, 1)])], [], []] := by
  rw [memoFamily4_up_eq]
  decide +kernel

private theorem higher_fifth_bj : (fsparseT 4 (dilFam 4 (famOfU (frameSigns .e) (pureCubicTable .e)))) (fUpperN (constZ ![0,0,0,0,0,1,0,0,1,0,0]) (fun l ↦ higher_fifth_B.getD l []) tzero 3) (fUpperD oneZ (fun l ↦ higher_fifth_A.getD l []) tone 3) = [[(-2, [])], [], [], [], []] := by
  rw [memoFamily4_up_eq]
  decide +kernel

private theorem higher_fifth_a0 : (fsparseT 4 (dilFam 4 (famOfU (frameSigns .e) (pureCubicTable .e)))) (fUpperN (constZ ![0,0,0,0,0,1,0,0,1,0,0]) (fun l ↦ higher_fifth_B.getD l []) tone 0) (fUpperD oneZ (fun l ↦ higher_fifth_A.getD l []) tzero 0) = [[(1, [])], [], [(2, [(7, 1)]), (2, [(19, 1)])], [(2, [(434, 1)])], [(-4, [(7, 2)]), (-12, [(7, 1), (19, 1)]), (-9, [(19, 2)])]] := by
  rw [memoFamily4_up_eq]
  decide +kernel

private theorem higher_fifth_test : singleJetTest 4 .e (pureCubicTable .e) ![0,0,0,0,0,1,0,0,1,0,0] 3 =
    [(-2, [(7, 2)]), (-4, [(7, 1), (19, 1)]), (-2, [(19, 2)])] := by
  unfold singleJetTest pairJet fCross2
  rw [higher_fifth_lower]
  simp only [fCrossL, fUppers, getD_map_finRange]
  rw [higher_fifth_b0, higher_fifth_aj, higher_fifth_bj, higher_fifth_a0]
  decide +kernel

private def quad_ec_B : List TS := [[[], [], []], [[(-1, [])], [], []], [[], [(1, [(5, 1)]), (-2, [(9, 1)]), (-1, [(18, 1)]), (-2, [(33, 1)]), (-2, [(129, 1)])], []], [[(1, [])], [], []]]
private def quad_ec_A : List TS := [[[(1, [])], [], []], [[(1, [])], [(2, [(5, 1)]), (-2, [(9, 1)]), (-1, [(18, 1)]), (-2, [(33, 1)]), (1, [(65, 1)]), (-2, [(129, 1)])], []], [[(1, [])], [(1, [(5, 1)])], [(-1, [(224, 1)])]], [[(1, [])], [(-1, [(5, 1)]), (2, [(9, 1)]), (1, [(18, 1)]), (2, [(33, 1)]), (-1, [(65, 1)]), (2, [(129, 1)])], []]]
private theorem quad_ec_lower : fLowers (fsparseT 2 (dilFam 2 (famOf (frameSigns .e) (quadraticTable .e)))) (constZ ![0,0,0,0,0,0,0,1,0,0,-1]) oneZ =
    (quad_ec_B, quad_ec_A) := by
  rw [memoFamily5_lo_eq]
  apply Prod.ext <;> decide +kernel

private theorem quad_ec_b0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .e) (quadraticTable .e)))) (fUpperN (constZ ![0,0,0,0,0,0,0,1,0,0,-1]) (fun l ↦ quad_ec_B.getD l []) tzero 0) (fUpperD oneZ (fun l ↦ quad_ec_A.getD l []) tone 0) = [[], [(1, [(5, 1)]), (-2, [(9, 1)]), (-2, [(18, 1)]), (-2, [(33, 1)]), (-2, [(129, 1)])], [(1, [(5, 2)]), (-4, [(5, 1), (9, 1)]), (-3, [(5, 1), (18, 1)]), (-4, [(5, 1), (33, 1)]), (-4, [(5, 1), (129, 1)]), (4, [(9, 2)]), (4, [(9, 1), (18, 1)]), (8, [(9, 1), (33, 1)]), (8, [(9, 1), (129, 1)]), (1, [(18, 2)]), (4, [(18, 1), (33, 1)]), (4, [(18, 1), (129, 1)]), (4, [(33, 2)]), (8, [(33, 1), (129, 1)]), (4, [(129, 2)])]] := by
  rw [memoFamily5_up_eq]
  decide +kernel

private theorem quad_ec_aj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .e) (quadraticTable .e)))) (fUpperN (constZ ![0,0,0,0,0,0,0,1,0,0,-1]) (fun l ↦ quad_ec_B.getD l []) tone 2) (fUpperD oneZ (fun l ↦ quad_ec_A.getD l []) tzero 2) = [[(1, [])], [(1, [(5, 1)]), (2, [(9, 1)]), (2, [(33, 1)]), (2, [(129, 1)])], [(-2, [(5, 2)]), (6, [(5, 1), (9, 1)]), (3, [(5, 1), (18, 1)]), (6, [(5, 1), (33, 1)]), (-2, [(5, 1), (65, 1)]), (8, [(5, 1), (129, 1)]), (-2, [(9, 1), (18, 1)]), (2, [(9, 1), (65, 1)]), (-4, [(9, 1), (129, 1)]), (-1, [(18, 2)]), (-2, [(18, 1), (33, 1)]), (2, [(18, 1), (65, 1)]), (-4, [(18, 1), (129, 1)]), (2, [(33, 1), (65, 1)]), (-4, [(33, 1), (129, 1)]), (-1, [(65, 2)]), (3, [(65, 1), (129, 1)]), (-4, [(129, 2)]), (-1, [(224, 1)]), (1, [(456, 1)])]] := by
  rw [memoFamily5_up_eq]
  decide +kernel

private theorem quad_ec_bj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .e) (quadraticTable .e)))) (fUpperN (constZ ![0,0,0,0,0,0,0,1,0,0,-1]) (fun l ↦ quad_ec_B.getD l []) tzero 2) (fUpperD oneZ (fun l ↦ quad_ec_A.getD l []) tone 2) = [[], [(1, [(5, 1)]), (-2, [(9, 1)]), (-2, [(18, 1)]), (-2, [(33, 1)]), (-2, [(129, 1)])], [(-1, [(5, 2)]), (4, [(5, 1), (9, 1)]), (1, [(5, 1), (18, 1)]), (4, [(5, 1), (33, 1)]), (4, [(5, 1), (129, 1)]), (-4, [(9, 2)]), (-4, [(9, 1), (18, 1)]), (-8, [(9, 1), (33, 1)]), (-8, [(9, 1), (129, 1)]), (-1, [(18, 2)]), (-4, [(18, 1), (33, 1)]), (-4, [(18, 1), (129, 1)]), (-4, [(33, 2)]), (-8, [(33, 1), (129, 1)]), (-4, [(129, 2)])]] := by
  rw [memoFamily5_up_eq]
  decide +kernel

private theorem quad_ec_a0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .e) (quadraticTable .e)))) (fUpperN (constZ ![0,0,0,0,0,0,0,1,0,0,-1]) (fun l ↦ quad_ec_B.getD l []) tone 0) (fUpperD oneZ (fun l ↦ quad_ec_A.getD l []) tzero 0) = [[(1, [])], [(3, [(5, 1)]), (-2, [(9, 1)]), (-2, [(33, 1)]), (-2, [(129, 1)])], [(3, [(5, 1), (18, 1)]), (-3, [(5, 1), (65, 1)]), (3, [(5, 1), (129, 1)]), (-2, [(9, 1), (18, 1)]), (2, [(9, 1), (65, 1)]), (-4, [(9, 1), (129, 1)]), (-1, [(18, 2)]), (-2, [(18, 1), (33, 1)]), (2, [(18, 1), (65, 1)]), (-4, [(18, 1), (129, 1)]), (2, [(33, 1), (65, 1)]), (-4, [(33, 1), (129, 1)]), (-1, [(65, 2)]), (3, [(65, 1), (129, 1)]), (-4, [(129, 2)]), (-1, [(224, 1)]), (1, [(424, 1)])]] := by
  rw [memoFamily5_up_eq]
  decide +kernel

private theorem quad_ec_test : singleJetTest 2 .e (quadraticTable .e) ![0,0,0,0,0,0,0,1,0,0,-1] 2 =
    [(2, [(18, 2)])] := by
  unfold singleJetTest pairJet fCross2
  rw [quad_ec_lower]
  simp only [fCrossL, fUppers, getD_map_finRange]
  rw [quad_ec_b0, quad_ec_aj, quad_ec_bj, quad_ec_a0]
  decide +kernel

private def quad_ea_B : List TS := [[[], [], []], [[(-1, [])], [], []], [[(1, [])], [], []], [[], [(1, [(5, 1)]), (-2, [(9, 1)]), (-1, [(18, 1)]), (-2, [(33, 1)]), (-2, [(129, 1)])], []]]
private def quad_ea_A : List TS := [[[(1, [])], [], []], [[(1, [])], [(1, [(5, 1)]), (-2, [(9, 1)]), (-1, [(18, 1)]), (-2, [(33, 1)]), (1, [(65, 1)]), (-2, [(129, 1)])], []], [[(1, [])], [(-1, [(5, 1)]), (2, [(9, 1)]), (1, [(18, 1)]), (2, [(33, 1)]), (-1, [(65, 1)]), (2, [(129, 1)])], []], [[(1, [])], [(1, [(5, 1)])], [(-1, [(224, 1)])]]]
private theorem quad_ea_lower : fLowers (fsparseT 2 (dilFam 2 (famOf (frameSigns .e) (quadraticTable .e)))) (constZ ![0,0,0,0,0,0,0,0,0,1,-1]) oneZ =
    (quad_ea_B, quad_ea_A) := by
  rw [memoFamily5_lo_eq]
  apply Prod.ext <;> decide +kernel

private theorem quad_ea_b0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .e) (quadraticTable .e)))) (fUpperN (constZ ![0,0,0,0,0,0,0,0,0,1,-1]) (fun l ↦ quad_ea_B.getD l []) tzero 0) (fUpperD oneZ (fun l ↦ quad_ea_A.getD l []) tone 0) = [[], [(-2, [(9, 1)]), (-2, [(18, 1)]), (-2, [(33, 1)]), (-2, [(129, 1)])], []] := by
  rw [memoFamily5_up_eq]
  decide +kernel

private theorem quad_ea_aj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .e) (quadraticTable .e)))) (fUpperN (constZ ![0,0,0,0,0,0,0,0,0,1,-1]) (fun l ↦ quad_ea_B.getD l []) tone 1) (fUpperD oneZ (fun l ↦ quad_ea_A.getD l []) tzero 1) = [[(1, [])], [(2, [(5, 1)]), (-2, [(9, 1)]), (-2, [(33, 1)]), (-2, [(129, 1)])], [(2, [(5, 1), (18, 1)]), (-2, [(5, 1), (65, 1)]), (2, [(5, 1), (129, 1)]), (-2, [(9, 1), (18, 1)]), (2, [(9, 1), (65, 1)]), (-4, [(9, 1), (129, 1)]), (-1, [(18, 2)]), (-2, [(18, 1), (33, 1)]), (2, [(18, 1), (65, 1)]), (-4, [(18, 1), (129, 1)]), (2, [(33, 1), (65, 1)]), (-4, [(33, 1), (129, 1)]), (-1, [(65, 2)]), (3, [(65, 1), (129, 1)]), (-4, [(129, 2)]), (-1, [(224, 1)]), (1, [(424, 1)])]] := by
  rw [memoFamily5_up_eq]
  decide +kernel

private theorem quad_ea_bj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .e) (quadraticTable .e)))) (fUpperN (constZ ![0,0,0,0,0,0,0,0,0,1,-1]) (fun l ↦ quad_ea_B.getD l []) tzero 1) (fUpperD oneZ (fun l ↦ quad_ea_A.getD l []) tone 1) = [[], [(-2, [(9, 1)]), (-2, [(18, 1)]), (-2, [(33, 1)]), (-2, [(129, 1)])], [(-1, [(5, 2)]), (-2, [(5, 1), (9, 1)]), (-2, [(5, 1), (18, 1)]), (-2, [(5, 1), (33, 1)]), (-2, [(5, 1), (129, 1)]), (4, [(9, 2)]), (4, [(9, 1), (18, 1)]), (8, [(9, 1), (33, 1)]), (8, [(9, 1), (129, 1)]), (1, [(18, 2)]), (4, [(18, 1), (33, 1)]), (4, [(18, 1), (129, 1)]), (4, [(33, 2)]), (8, [(33, 1), (129, 1)]), (4, [(129, 2)])]] := by
  rw [memoFamily5_up_eq]
  decide +kernel

private theorem quad_ea_a0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .e) (quadraticTable .e)))) (fUpperN (constZ ![0,0,0,0,0,0,0,0,0,1,-1]) (fun l ↦ quad_ea_B.getD l []) tone 0) (fUpperD oneZ (fun l ↦ quad_ea_A.getD l []) tzero 0) = [[(1, [])], [(1, [(5, 1)])], [(-2, [(5, 2)]), (6, [(5, 1), (9, 1)]), (3, [(5, 1), (18, 1)]), (6, [(5, 1), (33, 1)]), (-3, [(5, 1), (65, 1)]), (8, [(5, 1), (129, 1)]), (-4, [(9, 2)]), (-4, [(9, 1), (18, 1)]), (-8, [(9, 1), (33, 1)]), (4, [(9, 1), (65, 1)]), (-12, [(9, 1), (129, 1)]), (-1, [(18, 2)]), (-4, [(18, 1), (33, 1)]), (2, [(18, 1), (65, 1)]), (-6, [(18, 1), (129, 1)]), (-4, [(33, 2)]), (4, [(33, 1), (65, 1)]), (-12, [(33, 1), (129, 1)]), (-1, [(65, 2)]), (6, [(65, 1), (129, 1)]), (-8, [(129, 2)]), (-1, [(480, 1)])]] := by
  rw [memoFamily5_up_eq]
  decide +kernel

private theorem quad_ea_test : singleJetTest 2 .e (quadraticTable .e) ![0,0,0,0,0,0,0,0,0,1,-1] 1 =
    [(1, [(5, 2)]), (-1, [(18, 2)])] := by
  unfold singleJetTest pairJet fCross2
  rw [quad_ea_lower]
  simp only [fCrossL, fUppers, getD_map_finRange]
  rw [quad_ea_b0, quad_ea_aj, quad_ea_bj, quad_ea_a0]
  decide +kernel

private def quad_eb1_B : List TS := [[[], [(1, [(9, 1)])], []], [[(-1, [])], [], []], [[], [], []], [[], [], []]]
private def quad_eb1_A : List TS := [[[(1, [])], [(-1, [(65, 1)]), (1, [(129, 1)])], [(1, [(137, 1)])]], [[(1, [])], [(1, [(129, 1)])], []], [[(1, [])], [(1, [(33, 1)]), (-1, [(65, 1)]), (1, [(129, 1)])], [(1, [(133, 1)])]], [[(1, [])], [(1, [(33, 1)]), (-1, [(65, 1)]), (1, [(129, 1)])], [(1, [(133, 1)])]]]
private theorem quad_eb1_lower : fLowers (fsparseT 2 (dilFam 2 (famOf (frameSigns .e) (quadraticTableTail .e 1)))) (constZ ![1,0,0,1,0,0,0,0,0,0,0]) oneZ =
    (quad_eb1_B, quad_eb1_A) := by
  rw [memoFamily6_lo_eq]
  apply Prod.ext <;> decide +kernel

private theorem quad_eb1_b0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .e) (quadraticTableTail .e 1)))) (fUpperN (constZ ![1,0,0,1,0,0,0,0,0,0,0]) (fun l ↦ quad_eb1_B.getD l []) tzero 0) (fUpperD oneZ (fun l ↦ quad_eb1_A.getD l []) tone 0) = [[(-1, [])], [(1, [(9, 1)]), (-1, [(33, 1)]), (2, [(65, 1)]), (-2, [(129, 1)])], [(4, [(9, 2)]), (3, [(9, 1), (33, 1)]), (-2, [(9, 1), (65, 1)]), (4, [(9, 1), (129, 1)]), (1, [(33, 1), (65, 1)]), (-1, [(33, 1), (129, 1)]), (-1, [(65, 2)]), (2, [(65, 1), (129, 1)]), (-1, [(129, 2)]), (-1, [(133, 1)]), (-1, [(137, 1)])]] := by
  rw [memoFamily6_up_eq]
  decide +kernel

private theorem quad_eb1_aj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .e) (quadraticTableTail .e 1)))) (fUpperN (constZ ![1,0,0,1,0,0,0,0,0,0,0]) (fun l ↦ quad_eb1_B.getD l []) tone 2) (fUpperD oneZ (fun l ↦ quad_eb1_A.getD l []) tzero 2) = [[(1, [])], [(2, [(33, 1)]), (-3, [(65, 1)]), (3, [(129, 1)])], [(-1, [(9, 2)]), (1, [(9, 1), (129, 1)]), (1, [(33, 2)]), (-4, [(33, 1), (65, 1)]), (4, [(33, 1), (129, 1)]), (3, [(65, 2)]), (-6, [(65, 1), (129, 1)]), (3, [(129, 2)]), (2, [(133, 1)]), (1, [(137, 1)])]] := by
  rw [memoFamily6_up_eq]
  decide +kernel

private theorem quad_eb1_bj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .e) (quadraticTableTail .e 1)))) (fUpperN (constZ ![1,0,0,1,0,0,0,0,0,0,0]) (fun l ↦ quad_eb1_B.getD l []) tzero 2) (fUpperD oneZ (fun l ↦ quad_eb1_A.getD l []) tone 2) = [[(-1, [])], [(1, [(9, 1)]), (-2, [(33, 1)]), (3, [(65, 1)]), (-3, [(129, 1)])], [(2, [(9, 2)]), (4, [(9, 1), (33, 1)]), (-3, [(9, 1), (65, 1)]), (4, [(9, 1), (129, 1)]), (-1, [(33, 2)]), (4, [(33, 1), (65, 1)]), (-4, [(33, 1), (129, 1)]), (-3, [(65, 2)]), (6, [(65, 1), (129, 1)]), (-3, [(129, 2)]), (-2, [(133, 1)]), (-1, [(137, 1)])]] := by
  rw [memoFamily6_up_eq]
  decide +kernel

private theorem quad_eb1_a0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .e) (quadraticTableTail .e 1)))) (fUpperN (constZ ![1,0,0,1,0,0,0,0,0,0,0]) (fun l ↦ quad_eb1_B.getD l []) tone 0) (fUpperD oneZ (fun l ↦ quad_eb1_A.getD l []) tzero 0) = [[(1, [])], [(1, [(33, 1)]), (-2, [(65, 1)]), (2, [(129, 1)])], [(-1, [(9, 2)]), (1, [(9, 1), (129, 1)]), (-1, [(33, 1), (65, 1)]), (1, [(33, 1), (129, 1)]), (1, [(65, 2)]), (-2, [(65, 1), (129, 1)]), (1, [(129, 2)]), (1, [(133, 1)]), (1, [(137, 1)])]] := by
  rw [memoFamily6_up_eq]
  decide +kernel

private theorem quad_eb1_test : singleJetTest 2 .e (quadraticTableTail .e 1) ![1,0,0,1,0,0,0,0,0,0,0] 2 =
    [(2, [(9, 2)]), (1, [(9, 1), (129, 1)])] := by
  unfold singleJetTest pairJet fCross2
  rw [quad_eb1_lower]
  simp only [fCrossL, fUppers, getD_map_finRange]
  rw [quad_eb1_b0, quad_eb1_aj, quad_eb1_bj, quad_eb1_a0]
  decide +kernel

private def quad_eb2_B : List TS := [[[(-1, [])], [], []], [[], [(2, [(9, 1)]), (-1, [(18, 1)]), (1, [(65, 1)]), (-1, [(129, 1)])], []], [[], [(1, [(18, 1)])], []], [[], [(1, [(18, 1)])], []]]
private def quad_eb2_A : List TS := [[[(1, [])], [(-1, [(9, 1)]), (-1, [(18, 1)]), (-2, [(33, 1)]), (1, [(65, 1)]), (-2, [(129, 1)])], []], [[(1, [])], [(-1, [(9, 1)]), (-1, [(18, 1)]), (-2, [(33, 1)]), (-2, [(129, 1)])], [(1, [(152, 1)])]], [[(1, [])], [(-2, [(9, 1)]), (-1, [(18, 1)]), (-2, [(33, 1)]), (-2, [(129, 1)])], [(1, [(200, 1)])]], [[(1, [])], [(-2, [(9, 1)]), (-1, [(18, 1)]), (-2, [(33, 1)]), (-2, [(129, 1)])], [(1, [(200, 1)])]]]
private theorem quad_eb2_lower : fLowers (fsparseT 2 (dilFam 2 (famOf (frameSigns .e) (quadraticTableTail .e 1)))) (constZ ![0,0,0,0,1,1,0,0,0,0,1]) oneZ =
    (quad_eb2_B, quad_eb2_A) := by
  rw [memoFamily6_lo_eq]
  apply Prod.ext <;> decide +kernel

private theorem quad_eb2_b0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .e) (quadraticTableTail .e 1)))) (fUpperN (constZ ![0,0,0,0,1,1,0,0,0,0,1]) (fun l ↦ quad_eb2_B.getD l []) tzero 0) (fUpperD oneZ (fun l ↦ quad_eb2_A.getD l []) tone 0) = [[], [(3, [(9, 1)]), (-1, [(18, 1)]), (1, [(65, 1)]), (-1, [(129, 1)])], [(-7, [(9, 2)]), (-1, [(9, 1), (18, 1)]), (-12, [(9, 1), (33, 1)]), (-10, [(9, 1), (129, 1)]), (4, [(18, 2)]), (5, [(18, 1), (33, 1)]), (-2, [(18, 1), (65, 1)]), (7, [(18, 1), (129, 1)]), (-4, [(33, 1), (65, 1)]), (4, [(33, 1), (129, 1)]), (1, [(65, 2)]), (-5, [(65, 1), (129, 1)]), (4, [(129, 2)])]] := by
  rw [memoFamily6_up_eq]
  decide +kernel

private theorem quad_eb2_aj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .e) (quadraticTableTail .e 1)))) (fUpperN (constZ ![0,0,0,0,1,1,0,0,0,0,1]) (fun l ↦ quad_eb2_B.getD l []) tone 2) (fUpperD oneZ (fun l ↦ quad_eb2_A.getD l []) tzero 2) = [[(1, [])], [(-4, [(9, 1)]), (-2, [(18, 1)]), (-6, [(33, 1)]), (-6, [(129, 1)])], [(4, [(9, 2)]), (3, [(9, 1), (18, 1)]), (16, [(9, 1), (33, 1)]), (1, [(9, 1), (65, 1)]), (15, [(9, 1), (129, 1)]), (6, [(18, 1), (33, 1)]), (2, [(18, 1), (65, 1)]), (7, [(18, 1), (129, 1)]), (12, [(33, 2)]), (2, [(33, 1), (65, 1)]), (22, [(33, 1), (129, 1)]), (-1, [(65, 2)]), (3, [(65, 1), (129, 1)]), (10, [(129, 2)]), (2, [(200, 1)]), (1, [(408, 1)])]] := by
  rw [memoFamily6_up_eq]
  decide +kernel

private theorem quad_eb2_bj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .e) (quadraticTableTail .e 1)))) (fUpperN (constZ ![0,0,0,0,1,1,0,0,0,0,1]) (fun l ↦ quad_eb2_B.getD l []) tzero 2) (fUpperD oneZ (fun l ↦ quad_eb2_A.getD l []) tone 2) = [[], [(3, [(9, 1)]), (-1, [(18, 1)]), (1, [(65, 1)]), (-1, [(129, 1)])], [(-12, [(9, 2)]), (4, [(9, 1), (18, 1)]), (-12, [(9, 1), (33, 1)]), (-4, [(9, 1), (65, 1)]), (-8, [(9, 1), (129, 1)]), (2, [(18, 2)]), (5, [(18, 1), (33, 1)]), (-1, [(18, 1), (65, 1)]), (6, [(18, 1), (129, 1)]), (-4, [(33, 1), (65, 1)]), (4, [(33, 1), (129, 1)]), (-4, [(65, 1), (129, 1)]), (4, [(129, 2)])]] := by
  rw [memoFamily6_up_eq]
  decide +kernel

private theorem quad_eb2_a0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .e) (quadraticTableTail .e 1)))) (fUpperN (constZ ![0,0,0,0,1,1,0,0,0,0,1]) (fun l ↦ quad_eb2_B.getD l []) tone 0) (fUpperD oneZ (fun l ↦ quad_eb2_A.getD l []) tzero 0) = [[(1, [])], [(-3, [(9, 1)]), (-2, [(18, 1)]), (-6, [(33, 1)]), (1, [(65, 1)]), (-6, [(129, 1)])], [(2, [(9, 2)]), (2, [(9, 1), (18, 1)]), (12, [(9, 1), (33, 1)]), (-3, [(9, 1), (65, 1)]), (13, [(9, 1), (129, 1)]), (6, [(18, 1), (33, 1)]), (-1, [(18, 1), (65, 1)]), (5, [(18, 1), (129, 1)]), (12, [(33, 2)]), (-4, [(33, 1), (65, 1)]), (22, [(33, 1), (129, 1)]), (-2, [(65, 1), (129, 1)]), (9, [(129, 2)]), (1, [(152, 1)]), (1, [(200, 1)]), (1, [(402, 1)])]] := by
  rw [memoFamily6_up_eq]
  decide +kernel

private theorem quad_eb2_test : singleJetTest 2 .e (quadraticTableTail .e 1) ![0,0,0,0,1,1,0,0,0,0,1] 2 =
    [(2, [(9, 2)]), (-4, [(9, 1), (18, 1)]), (-1, [(9, 1), (129, 1)]), (2, [(18, 2)]), (1, [(18, 1), (129, 1)])] := by
  unfold singleJetTest pairJet fCross2
  rw [quad_eb2_lower]
  simp only [fCrossL, fUppers, getD_map_finRange]
  rw [quad_eb2_b0, quad_eb2_aj, quad_eb2_bj, quad_eb2_a0]
  decide +kernel

private def quad_ed_B : List TS := [[[], [(1, [(65, 1)])], []], [[(1, [])], [], []], [[(-1, [])], [], []], [[], [], []]]
private def quad_ed_A : List TS := [[[(1, [])], [(1, [(33, 1)])], [(-1, [(140, 1)])]], [[(1, [])], [(1, [(33, 1)]), (-1, [(65, 1)])], []], [[(1, [])], [(-1, [(33, 1)]), (1, [(65, 1)])], []], [[(1, [])], [(-1, [(33, 1)]), (1, [(65, 1)])], [(-1, [(134, 1)])]]]
private theorem quad_ed_lower : fLowers (fsparseT 2 (dilFam 2 (famOf (frameSigns .e) (quadraticTableTail .e 3)))) (constZ ![0,0,1,-1,0,0,0,0,0,0,0]) oneZ =
    (quad_ed_B, quad_ed_A) := by
  rw [memoFamily7_lo_eq]
  apply Prod.ext <;> decide +kernel

private theorem quad_ed_b0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .e) (quadraticTableTail .e 3)))) (fUpperN (constZ ![0,0,1,-1,0,0,0,0,0,0,0]) (fun l ↦ quad_ed_B.getD l []) tzero 0) (fUpperD oneZ (fun l ↦ quad_ed_A.getD l []) tone 0) = [[], [(1, [(65, 1)]), (2, [(129, 1)])], [(1, [(33, 1), (65, 1)]), (2, [(33, 1), (129, 1)]), (-1, [(65, 2)])]] := by
  rw [memoFamily7_up_eq]
  decide +kernel

private theorem quad_ed_aj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .e) (quadraticTableTail .e 3)))) (fUpperN (constZ ![0,0,1,-1,0,0,0,0,0,0,0]) (fun l ↦ quad_ed_B.getD l []) tone 3) (fUpperD oneZ (fun l ↦ quad_ed_A.getD l []) tzero 3) = [[(1, [])], [(-1, [(33, 1)]), (1, [(65, 1)])], [(-1, [(33, 2)]), (2, [(33, 1), (65, 1)]), (-2, [(33, 1), (129, 1)]), (-1, [(65, 2)]), (2, [(65, 1), (129, 1)]), (-1, [(134, 1)]), (-1, [(432, 1)])]] := by
  rw [memoFamily7_up_eq]
  decide +kernel

private theorem quad_ed_bj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .e) (quadraticTableTail .e 3)))) (fUpperN (constZ ![0,0,1,-1,0,0,0,0,0,0,0]) (fun l ↦ quad_ed_B.getD l []) tzero 3) (fUpperD oneZ (fun l ↦ quad_ed_A.getD l []) tone 3) = [[], [(1, [(65, 1)]), (2, [(129, 1)])], [(-1, [(33, 1), (65, 1)]), (-2, [(33, 1), (129, 1)]), (1, [(65, 2)]), (2, [(65, 1), (129, 1)])]] := by
  rw [memoFamily7_up_eq]
  decide +kernel

private theorem quad_ed_a0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .e) (quadraticTableTail .e 3)))) (fUpperN (constZ ![0,0,1,-1,0,0,0,0,0,0,0]) (fun l ↦ quad_ed_B.getD l []) tone 0) (fUpperD oneZ (fun l ↦ quad_ed_A.getD l []) tzero 0) = [[(1, [])], [(1, [(33, 1)])], [(-1, [(33, 2)]), (2, [(33, 1), (65, 1)]), (-2, [(33, 1), (129, 1)]), (-1, [(65, 2)]), (3, [(65, 1), (129, 1)]), (-1, [(140, 1)]), (-1, [(480, 1)])]] := by
  rw [memoFamily7_up_eq]
  decide +kernel

private theorem quad_ed_test : singleJetTest 2 .e (quadraticTableTail .e 3) ![0,0,1,-1,0,0,0,0,0,0,0] 3 =
    [(-1, [(65, 2)])] := by
  unfold singleJetTest pairJet fCross2
  rw [quad_ed_lower]
  simp only [fCrossL, fUppers, getD_map_finRange]
  rw [quad_ed_b0, quad_ed_aj, quad_ed_bj, quad_ed_a0]
  decide +kernel

private def quad_ev_B : List TS := [[[], [(1, [(33, 1)])], []], [[(1, [])], [], []], [[], [], []], [[(-1, [])], [], []]]
private def quad_ev_A : List TS := [[[(1, [])], [], [(-1, [(138, 1)])]], [[(1, [])], [], []], [[(1, [])], [(-1, [(33, 1)])], [(-1, [(134, 1)])]], [[(1, [])], [(-1, [(33, 1)])], []]]
private theorem quad_ev_lower : fLowers (fsparseT 2 (dilFam 2 (famOf (frameSigns .e) (quadraticTableTail .e 4)))) (constZ ![0,1,0,-1,0,0,0,0,0,0,0]) oneZ =
    (quad_ev_B, quad_ev_A) := by
  rw [memoFamily8_lo_eq]
  apply Prod.ext <;> decide +kernel

private theorem quad_ev_b0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .e) (quadraticTableTail .e 4)))) (fUpperN (constZ ![0,1,0,-1,0,0,0,0,0,0,0]) (fun l ↦ quad_ev_B.getD l []) tzero 0) (fUpperD oneZ (fun l ↦ quad_ev_A.getD l []) tone 0) = [[], [(2, [(33, 1)]), (2, [(129, 1)])], [(-2, [(33, 2)]), (-2, [(33, 1), (129, 1)])]] := by
  rw [memoFamily8_up_eq]
  decide +kernel

private theorem quad_ev_aj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .e) (quadraticTableTail .e 4)))) (fUpperN (constZ ![0,1,0,-1,0,0,0,0,0,0,0]) (fun l ↦ quad_ev_B.getD l []) tone 1) (fUpperD oneZ (fun l ↦ quad_ev_A.getD l []) tzero 1) = [[(1, [])], [(-1, [(33, 1)])], [(-1, [(138, 1)]), (-1, [(480, 1)])]] := by
  rw [memoFamily8_up_eq]
  decide +kernel

private theorem quad_ev_bj : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .e) (quadraticTableTail .e 4)))) (fUpperN (constZ ![0,1,0,-1,0,0,0,0,0,0,0]) (fun l ↦ quad_ev_B.getD l []) tzero 1) (fUpperD oneZ (fun l ↦ quad_ev_A.getD l []) tone 1) = [[], [(2, [(33, 1)]), (2, [(129, 1)])], []] := by
  rw [memoFamily8_up_eq]
  decide +kernel

private theorem quad_ev_a0 : (fsparseT 2 (dilFam 2 (famOfU (frameSigns .e) (quadraticTableTail .e 4)))) (fUpperN (constZ ![0,1,0,-1,0,0,0,0,0,0,0]) (fun l ↦ quad_ev_B.getD l []) tone 0) (fUpperD oneZ (fun l ↦ quad_ev_A.getD l []) tzero 0) = [[(1, [])], [(-1, [(33, 1)]), (1, [(129, 1)])], [(-1, [(134, 1)]), (-1, [(138, 1)]), (-1, [(417, 1)])]] := by
  rw [memoFamily8_up_eq]
  decide +kernel

private theorem quad_ev_test : singleJetTest 2 .e (quadraticTableTail .e 4) ![0,1,0,-1,0,0,0,0,0,0,0] 1 =
    [(-2, [(33, 2)]), (-4, [(33, 1), (129, 1)]), (-2, [(129, 2)])] := by
  unfold singleJetTest pairJet fCross2
  rw [quad_ev_lower]
  simp only [fCrossL, fUppers, getD_map_finRange]
  rw [quad_ev_b0, quad_ev_aj, quad_ev_bj, quad_ev_a0]
  decide +kernel

private def dQuadraticTest : FPoly :=
  psum 8 [O2SignDirect.scale (1) (singleJetTest 2 .d (quadraticTable .d) ![1,0,0,0,0,0,0,1,1,0,0] 1),
    O2SignDirect.scale (-1) (singleJetTest 2 .d (quadraticTable .d) ![1,0,0,0,0,0,0,-1,1,0,0] 1),
    O2SignDirect.scale (-1) (singleJetTest 2 .d (quadraticTable .d) ![1,0,0,0,0,0,0,1,-1,0,0] 1),
    O2SignDirect.scale (1) (singleJetTest 2 .d (quadraticTable .d) ![1,0,0,0,0,0,0,-1,-1,0,0] 1),
    O2SignDirect.scale (-1) (singleJetTest 2 .d (quadraticTable .d) ![1,0,0,0,0,0,1,0,0,1,0] 1),
    O2SignDirect.scale (1) (singleJetTest 2 .d (quadraticTable .d) ![1,0,0,0,0,0,1,0,0,-1,0] 1),
    O2SignDirect.scale (1) (singleJetTest 2 .d (quadraticTable .d) ![1,0,0,0,0,0,-1,0,0,1,0] 1),
    O2SignDirect.scale (-1) (singleJetTest 2 .d (quadraticTable .d) ![1,0,0,0,0,0,-1,0,0,-1,0] 1)]

private theorem d_quadratic_tower_test : dQuadraticTest = [(-8, [(33, 2)]), (-8, [(33, 1), (66, 1)])] := by
  simp only [dQuadraticTest, drow0_test, drow1_test, drow2_test, drow3_test, drow4_test, drow5_test, drow6_test, drow7_test]
  decide +kernel
private structure HigherTowerTests : Prop where
  d1 : singleJetTest 3 .d (dEdgeMixedTable) ![1,0,-1,0,0,0,0,0,0,0,0] 2 = [(-2, [(7, 1), (33, 1)])]
  d2 : singleJetTest 3 .d (dMiwaMixedTable) ![1,0,-1,0,0,0,0,0,0,0,0] 2 = [(2, [(7, 1), (66, 1)])]
  e1 : singleJetTest 3 .e (eMixedTable) ![0,0,1,0,0,0,0,0,0,0,0] 2 = [(6, [(7, 1), (33, 1)]), (8, [(19, 1), (33, 1)])]
  e2 : singleJetTest 3 .e (eMixedTable) ![1,0,-1,0,0,0,0,0,0,0,0] 2 = [(78, [(7, 1), (33, 1)]), (102, [(19, 1), (33, 1)])]
  fifth : singleJetTest 4 .e (pureCubicTable .e) ![0,0,0,0,0,1,0,0,1,0,0] 3 = [(-2, [(7, 2)]), (-4, [(7, 1), (19, 1)]), (-2, [(19, 2)])]
private theorem higher_tower_tests : HigherTowerTests := ⟨higher_d1_test, higher_d2_test, higher_e1_test, higher_e2_test, higher_fifth_test⟩
private structure QuadraticTowerTests : Prop where
  ec : singleJetTest 2 .e (quadraticTable .e) ![0,0,0,0,0,0,0,1,0,0,-1] 2 = [(2, [(18, 2)])]
  ea : singleJetTest 2 .e (quadraticTable .e) ![0,0,0,0,0,0,0,0,0,1,-1] 1 = [(1, [(5, 2)]), (-1, [(18, 2)])]
  eb1 : singleJetTest 2 .e (quadraticTableTail .e 1) ![1,0,0,1,0,0,0,0,0,0,0] 2 = [(2, [(9, 2)]), (1, [(9, 1), (129, 1)])]
  eb2 : singleJetTest 2 .e (quadraticTableTail .e 1) ![0,0,0,0,1,1,0,0,0,0,1] 2 = [(2, [(9, 2)]), (-4, [(9, 1), (18, 1)]), (-1, [(9, 1), (129, 1)]), (2, [(18, 2)]), (1, [(18, 1), (129, 1)])]
  ed : singleJetTest 2 .e (quadraticTableTail .e 3) ![0,0,1,-1,0,0,0,0,0,0,0] 3 = [(-1, [(65, 2)])]
  ev : singleJetTest 2 .e (quadraticTableTail .e 4) ![0,1,0,-1,0,0,0,0,0,0,0] 1 = [(-2, [(33, 2)]), (-4, [(33, 1), (129, 1)]), (-2, [(129, 2)])]
private theorem quadratic_tower_tests : QuadraticTowerTests := ⟨quad_ec_test, quad_ea_test, quad_eb1_test, quad_eb2_test, quad_ed_test, quad_ev_test⟩

private theorem dQuadraticTest_vanish [Infinite K]
    {Plo Pup : MvPolynomial (Fin 8) K} (hP : StageData (frameSigns .d) Plo Pup)
    (ht : ∀ p ∈ quadraticTable .d, FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1) :
    FPoly.eval dQuadraticTest (cfOf2 Plo Pup) = 0 := by
  simp only [dQuadraticTest, eval_psum, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, O2SignDirect.eval_scale, singleJetTest_vanish hP ht, mul_zero, add_zero]

/-- Remove the lower-jet term from the second cleared D quartic row. -/
theorem d_mixed_second_of_taylor [CharZero K] {x y w : K}
    (hq : -2 * x * (x + y) = 0)
    (h4 : -16 * w * x - 16 * w * y + 12 * x ^ 3 - 4 * x ^ 2 * y - 16 * x * y ^ 2 = 0) :
    -4 * (x + y) * w = 0 := by
  linear_combination h4 / 4 + (3 * x - 4 * y) / 2 * hq
private theorem e_reduced_quadratic_spec [IsAlgClosed K] [CharZero K]
    (hK : SignKernelSpan K) {Plo Pup : MvPolynomial (Fin 8) K}
    (hP : StageData (frameSigns .e) Plo Pup) (hg : GaugeZeros .e Plo Pup)
    {t : K} (hfree : ∀ i < (kernelBasis .e 2).length, cfOf2 Plo Pup ((kernelFree .e 2).getD i 0) = t * ((quadFree .exc).getD i 0 : K)) :
    ∀ p ∈ (O2SignDirect.coefficientMasks 2).map (fun m ↦ (m, O2SignDirect.scale
        (O2SignDirect.pairCoefficient ((O2SignDirect.quadraticBasis .e).getD 4 []) m -
          O2SignDirect.pairCoefficient ((O2SignDirect.quadraticBasis .e).getD 5 []) m)
        (FPoly.var 33))), FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1 := by
  have h0 := hfree 0 (by decide); have h1 := hfree 1 (by decide)
  have h2 := hfree 2 (by decide); have h3 := hfree 3 (by decide)
  have h4 := hfree 4 (by decide); have h5 := hfree 5 (by decide)
  norm_num [kernelFree, O2SignDirect.quadraticFree, quadFree] at h0 h1 h2 h3 h4 h5
  intro p hp
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
  have h := quadratic_table_spec hK hP hg _ (List.mem_map.mpr ⟨m, hm, rfl⟩)
  change FPoly.eval (spanEntry .e 2 m) (cfOf2 Plo Pup) = cfOf2 Plo Pup m at h
  rw [spanEntry, eval_psum] at h
  rw [show (kernelBasis .e 2).length = 6 from rfl] at h
  simp only [List.map_map, Function.comp_def] at h
  norm_num [List.range_succ, O2SignDirect.eval_scale, O2Thm12PairParam.eval_var,
    kernelFree, O2SignDirect.quadraticFree, h0, h1, h2, h3, h4, h5] at h
  rw [← h, O2SignDirect.eval_scale, O2Thm12PairParam.eval_var, h4]
  simp only [kernelBasis, ite_true, List.getD_eq_getElem?_getD]
  push_cast
  ring
private theorem mixed_table_spec [IsAlgClosed K] [CharZero K]
    (hK : SignKernelSpan K) (q : QuadKind) {t : K} (ht : t ≠ 0)
    {Plo Pup : MvPolynomial (Fin 8) K} (hP : StageData (frameSigns (quadFrame q)) Plo Pup)
    (hg : GaugeZeros (quadFrame q) Plo Pup)
    (hfree : ∀ i < (kernelBasis (quadFrame q) 2).length,
      cfOf2 Plo Pup ((kernelFree (quadFrame q) 2).getD i 0) = t * ((quadFree q).getD i 0 : K)) :
    (∀ k ≤ 2, homogeneousComponent k Plo = homogeneousComponent k (candidateLo q t)) ∧
    (∀ k ≤ 2, homogeneousComponent k Pup = homogeneousComponent k (candidateUp q t)) ∧
    ∀ p ∈ (match q with | .exc => eMixedTable | _ => dMixedTable),
      FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1 := by
  have hR := candidateStage q ht
  have hag := quadratic_matching hK hP hR hg (candidate_gauge q t)
    (fun i hi ↦ (hfree i hi).trans (candidate_free q t i hi).symm)
  refine ⟨hag.1, hag.2, ?_⟩
  cases q
  · have hx := hfree 0 (by decide); have hy := hfree 1 (by decide)
    norm_num [kernelFree, O2SignDirect.quadraticFree, quadFrame, quadFree] at hx hy
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact quadratic_table_spec hK hP hg p hp
    · apply cubic_table_spec hK hP hR hag.1 hag.2 (candidate_cubic_free .miwa t)
        dCubicEntry ?_ p hp
      intro m hm
      rw [candidateCoeff .miwa t 3 (Or.inr rfl) m hm]
      dsimp only [dCubicEntry]
      rw [eval_padd, O2SignDirect.eval_scale, O2SignDirect.eval_scale]
      simp only [FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil,
        pow_one, mul_one, add_zero, Int.cast_one, Int.cast_sub]
      rw [hx, hy]
      dsimp only [quadFrame, quadCoeffs, quadGauge]
      ring
  · have hx := hfree 0 (by decide); have hy := hfree 1 (by decide)
    norm_num [kernelFree, O2SignDirect.quadraticFree, quadFrame, quadFree] at hx hy
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact quadratic_table_spec hK hP hg p hp
    · apply cubic_table_spec hK hP hR hag.1 hag.2 (candidate_cubic_free .edge t)
        dCubicEntry ?_ p hp
      intro m hm
      rw [candidateCoeff .edge t 3 (Or.inr rfl) m hm]
      dsimp only [dCubicEntry]
      rw [eval_padd, O2SignDirect.eval_scale, O2SignDirect.eval_scale]
      simp only [FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil,
        pow_one, mul_one, add_zero, Int.cast_one, Int.cast_sub]
      rw [hx, hy]
      dsimp only [quadFrame, quadCoeffs, quadGauge]
      ring
  · have hu := hfree 4 (by decide)
    norm_num [kernelFree, O2SignDirect.quadraticFree, quadFrame, quadFree] at hu
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact e_reduced_quadratic_spec hK hP hg hfree p hp
    · apply cubic_table_spec hK hP hR hag.1 hag.2 (candidate_cubic_free .exc t)
        (fun m ↦ O2SignDirect.scale (modelCubic .e qeCoeff ![0, 0, 0, 0, -1] m)
          [(1, [(33, 2)])]) ?_ p hp
      intro m hm
      rw [candidateCoeff .exc t 3 (Or.inr rfl) m hm]
      rw [O2SignDirect.eval_scale]
      simp only [FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero, Int.cast_one, hu]
      dsimp only [quadFrame, quadCoeffs, quadGauge]
      ring
private theorem eval_specializeD (edge : Bool) (p : FPoly) (c : ℕ → K)
    (h : (edge = false ∧ c 33 = 0) ∨ (edge = true ∧ c 66 = -c 33)) :
    FPoly.eval (specializeD edge p) c = FPoly.eval p c := by
  rw [specializeD, eval_psum]
  simp only [List.map_map, Function.comp_def, O2SignDirect.eval_scale, O2SignDirect.eval_product]
  unfold FPoly.eval FMono.eval
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  congr 1
  apply congrArg List.prod
  apply List.map_congr_left
  intro z _
  rcases h with ⟨rfl, hx⟩ | ⟨rfl, hy⟩
  · by_cases hz : z.1 = 33
    · simp only [hz, Bool.not_false, and_self, ↓reduceIte, hx]
      by_cases he : z.2 = 0 <;> simp [he, FPoly.eval, FMono.eval]
    · simp [hz, FPoly.eval, FMono.eval]
  · by_cases hz : z.1 = 66
    · simp only [hz, Bool.not_true, Bool.false_eq_true, and_false, and_true, ite_false, ite_true,
        FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.sum_cons, List.sum_nil, mul_one, add_zero, hy, Int.cast_pow, Int.cast_neg, Int.cast_one]
      conv_rhs => rw [neg_pow]
    · simp [hz, FPoly.eval, FMono.eval]
private theorem d_specialized_spec {Plo Pup : MvPolynomial (Fin 8) K}
    (ht : ∀ p ∈ dMixedTable, FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1)
    (edge : Bool)
    (h : (edge = false ∧ cfOf2 Plo Pup 33 = 0) ∨
      (edge = true ∧ cfOf2 Plo Pup 66 = -cfOf2 Plo Pup 33)) :
    ∀ p ∈ (if edge then dEdgeMixedTable else dMiwaMixedTable),
      FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1 := by
  cases edge <;> simp only [Bool.false_eq_true, ite_false, ite_true, dEdgeMixedTable, dMiwaMixedTable]
  all_goals
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (eval_specializeD _ _ _ h).trans (ht q hq)

private theorem normalized_model_agree [IsAlgClosed K] [CharZero K]
    (hTests : HigherTowerTests) (hK : SignKernelSpan K) (q : QuadKind) {t : K} (ht : t ≠ 0)
    {Plo Pup : MvPolynomial (Fin 8) K} (hP : StageData (frameSigns (quadFrame q)) Plo Pup)
    (hg : GaugeZeros (quadFrame q) Plo Pup)
    (hfree : ∀ i < (kernelBasis (quadFrame q) 2).length,
      cfOf2 Plo Pup ((kernelFree (quadFrame q) 2).getD i 0) = t * ((quadFree q).getD i 0 : K)) :
    ∀ T : Finset (Fin 8), T.card ≤ 3 →
      cf Plo T = cf (candidateLo q t) T ∧ cf Pup T = cf (candidateUp q t) T := by
  have hS := mixed_table_spec hK q ht hP hg hfree
  have hR := candidateStage q ht
  have hz : ∀ i < (kernelBasis (quadFrame q) 3).length,
      cfOf2 Plo Pup ((kernelFree (quadFrame q) 3).getD i 0) = 0 := by
    cases q
    · have hx := hfree 0 (by decide); have hy := hfree 1 (by decide)
      norm_num [kernelFree, O2SignDirect.quadraticFree, quadFree, quadFrame] at hx hy
      have h := singleJetTest_vanish hP (d_specialized_spec hS.2.2 false (Or.inl ⟨rfl, hx⟩)) 3 ![1,0,-1,0,0,0,0,0,0,0,0] 2
      change FPoly.eval (singleJetTest 3 .d dMiwaMixedTable ![1,0,-1,0,0,0,0,0,0,0,0] 2) _ = 0 at h
      rw [hTests.d2] at h
      have hw : cfOf2 Plo Pup 7 = 0 := by
        simpa [FPoly.eval, FMono.eval, hx, hy, mul_eq_zero, ht] using h
      intro i hi
      have hi0 : i = 0 := by norm_num [kernelBasis, quadFrame, O2SignDirect.cubicBasis] at hi; omega
      subst i
      simpa [quadFrame, kernelFree, O2SignDirect.cubicFree] using hw
    · have hx := hfree 0 (by decide); have hy := hfree 1 (by decide)
      norm_num [kernelFree, O2SignDirect.quadraticFree, quadFree, quadFrame] at hx hy
      have h := singleJetTest_vanish hP (d_specialized_spec hS.2.2 true (Or.inr ⟨rfl, hy.trans (congrArg Neg.neg hx).symm⟩)) 3 ![1,0,-1,0,0,0,0,0,0,0,0] 2
      change FPoly.eval (singleJetTest 3 .d dEdgeMixedTable ![1,0,-1,0,0,0,0,0,0,0,0] 2) _ = 0 at h
      rw [hTests.d1] at h
      have hw : cfOf2 Plo Pup 7 = 0 := by
        simpa [FPoly.eval, FMono.eval, hx, mul_eq_zero, ht] using h
      intro i hi
      have hi0 : i = 0 := by norm_num [kernelBasis, quadFrame, O2SignDirect.cubicBasis] at hi; omega
      subst i
      simpa [quadFrame, kernelFree, O2SignDirect.cubicFree] using hw
    · have hu := hfree 4 (by decide)
      norm_num [kernelFree, O2SignDirect.quadraticFree, quadFree, quadFrame] at hu
      have h1 := singleJetTest_vanish hP hS.2.2 3 ![0,0,1,0,0,0,0,0,0,0,0] 2
      have h2 := singleJetTest_vanish hP hS.2.2 3 ![1,0,-1,0,0,0,0,0,0,0,0] 2
      change FPoly.eval (singleJetTest 3 .e eMixedTable ![0,0,1,0,0,0,0,0,0,0,0] 2) _ = 0 at h1
      change FPoly.eval (singleJetTest 3 .e eMixedTable ![1,0,-1,0,0,0,0,0,0,0,0] 2) _ = 0 at h2
      rw [hTests.e1] at h1; rw [hTests.e2] at h2
      simp only [FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, List.sum_cons, List.sum_nil, pow_one, mul_one, add_zero, Int.cast_ofNat, Int.cast_neg, hu] at h1 h2
      have hwz := O2SignDirect.e_mixed_reduce (β := t) (w := cfOf2 Plo Pup 7)
        (z := cfOf2 Plo Pup 19) ht (by linear_combination 4 * h1 - h2 / 3) (by linear_combination 10 * h1 - 2 * h2 / 3)
      intro i hi
      have hi2 : i < 2 := by simpa [kernelBasis, quadFrame, O2SignDirect.cubicBasis] using hi
      interval_cases i
      · simpa [quadFrame, kernelFree, O2SignDirect.cubicFree] using hwz.1
      · simpa [quadFrame, kernelFree, O2SignDirect.cubicFree] using hwz.2
  apply cf_agree_three hS.1 hS.2.1
  apply cubic_matching hK hP hR hS.1 hS.2.1
  intro i hi
  rw [pairCoeff_sub, cubic_free_coeff _ Plo Pup i hi, cubic_free_coeff _ (candidateLo q t) (candidateUp q t) i hi,
    hz i hi, candidate_cubic_free q t i hi, sub_self]
private theorem masks_degree (k : ℕ) (hk : k = 2 ∨ k = 3) :
    ∀ m ∈ O2SignDirect.coefficientMasks k,
      (decodeSet (if m < 256 then m else m - 256)).card = k := by
  have h : (O2SignDirect.coefficientMasks k).all (fun m ↦
      (decodeSet (if m < 256 then m else m - 256)).card == k) = true := by
    rcases hk with rfl | rfl <;> decide +kernel
  simpa only [List.all_eq_true, beq_iff_eq] using h
private theorem quadratic_jet_zero [IsAlgClosed K] [CharZero K]
    (hK : SignKernelSpan K) {s : O2SignDirect.SignFrame}
    {Plo Pup : MvPolynomial (Fin 8) K} (hP : StageData (frameSigns s) Plo Pup)
    (hg : GaugeZeros s Plo Pup)
    (hz : ∀ i < (kernelBasis s 2).length, cfOf2 Plo Pup ((kernelFree s 2).getD i 0) = 0) :
    homogeneousComponent 2 Plo = 0 ∧ homogeneousComponent 2 Pup = 0 := by
  have h := quadratic_span hK s (homogeneousComponent_isHomogeneous _ _)
    (homogeneousComponent_isHomogeneous _ _) (polyMA_homogeneousComponent hP.hl _)
    (polyMA_homogeneousComponent hP.hu _) (quadratic_jet_kernel hP) (gauge_component hg)
  have hf : ∀ i < (kernelBasis s 2).length,
      pairCoeff (homogeneousComponent 2 Plo) (homogeneousComponent 2 Pup)
        ((kernelFree s 2).getD i 0) = 0 := fun i hi ↦ (quadratic_free_coeff s Plo Pup i hi).trans (hz i hi)
  rw [kernelExpansion_eq_zero s 2 hf false, kernelExpansion_eq_zero s 2 hf true] at h
  exact h
private theorem odd_matching_zero [IsAlgClosed K] [CharZero K]
    (hK : SignKernelSpan K) {s : O2SignDirect.SignFrame} (hs : s = .d ∨ s = .e)
    {Plo Pup : MvPolynomial (Fin 8) K} (hP : StageData (frameSigns s) Plo Pup)
    (h2 : homogeneousComponent 2 Plo = 0 ∧ homogeneousComponent 2 Pup = 0)
    (he : s = .e → cf Plo {0, 1, 4} = -cf Plo {0, 1, 2}) :
    ∃ σ : K, ∀ T : Finset (Fin 8), T.card ≤ 3 →
      cf Plo T = cf (oddP (frameSigns s) σ) T ∧ cf Pup T = cf (oddP (frameSigns s) σ) T := by
  obtain ⟨σ, hσ⟩ := IsAlgClosed.isSquare (-cf Plo {0, 1, 2})
  have hσ' : σ ^ 2 = -cf Plo {0, 1, 2} := by rw [hσ]; ring
  have hR := odd_stage s σ
  have h1 := agree_one hP hR
  have hl : ∀ k ≤ 2, homogeneousComponent k Plo = homogeneousComponent k (oddP (frameSigns s) σ) := by
    intro k hk; rcases eq_or_lt_of_le hk with rfl | hk
    · rw [h2.1, odd_quadratic_zero]
    · exact h1.1 k (by omega)
  have hu : ∀ k ≤ 2, homogeneousComponent k Pup = homogeneousComponent k (oddP (frameSigns s) σ) := by
    intro k hk; rcases eq_or_lt_of_le hk with rfl | hk
    · rw [h2.2, odd_quadratic_zero]
    · exact h1.2 k (by omega)
  refine ⟨σ, cf_agree_three hl hu (cubic_matching hK hP hR hl hu (fun i hi ↦ ?_))⟩
  rw [pairCoeff_sub, cubic_free_coeff s Plo Pup i hi, cubic_free_coeff s (oddP (frameSigns s) σ) (oddP (frameSigns s) σ) i hi]
  rcases hs with rfl | rfl
  · have hi0 : i = 0 := by norm_num [kernelBasis, O2SignDirect.cubicBasis] at hi; omega
    subst i
    norm_num [kernelFree, O2SignDirect.cubicFree, cfOf2, cfOf, decode_7, cf_oddP, oddCoef, frameSigns, O2SignDirect.signs, hσ']
  · have hi2 : i < 2 := by simpa [kernelBasis, O2SignDirect.cubicBasis] using hi
    interval_cases i
    · norm_num [kernelFree, O2SignDirect.cubicFree, cfOf2, cfOf, decode_7, cf_oddP, oddCoef, frameSigns, O2SignDirect.signs, hσ']
    · have hd : decodeSet 19 = ({0, 1, 4} : Finset (Fin 8)) := by decide +kernel
      norm_num [kernelFree, O2SignDirect.cubicFree, cfOf2, cfOf, hd, cf_oddP, oddCoef, frameSigns, O2SignDirect.signs, hσ', he rfl]
private theorem pure_cubic_spec [IsAlgClosed K] [CharZero K]
    (hK : SignKernelSpan K) {s : O2SignDirect.SignFrame}
    {Plo Pup : MvPolynomial (Fin 8) K} (hP : StageData (frameSigns s) Plo Pup)
    (h2 : homogeneousComponent 2 Plo = 0 ∧ homogeneousComponent 2 Pup = 0) :
    ∀ p ∈ pureCubicTable s, FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1 := by
  have hR := odd_stage s (0 : K)
  have h1 := agree_one hP hR
  have hl : ∀ k ≤ 2, homogeneousComponent k Plo = homogeneousComponent k (oddP (frameSigns s) 0) := by
    intro k hk; rcases eq_or_lt_of_le hk with rfl | hk
    · rw [h2.1, odd_quadratic_zero]
    · exact h1.1 k (by omega)
  have hu : ∀ k ≤ 2, homogeneousComponent k Pup = homogeneousComponent k (oddP (frameSigns s) 0) := by
    intro k hk; rcases eq_or_lt_of_le hk with rfl | hk
    · rw [h2.2, odd_quadratic_zero]
    · exact h1.2 k (by omega)
  have h3R : homogeneousComponent 3 (oddP (frameSigns s) (0 : K)) = 0 := by
    rw [oddP_zero]
    have h := component_linear (K := K) s 3
    unfold frameLinear at h
    unfold frameSigns
    simpa only [show (3 : ℕ) ≠ 1 from by decide, ite_false] using h
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
    rw [← pairCoeff_component Plo Pup 2 m (masks_degree 2 (Or.inl rfl) m hm), h2.1, h2.2]
    simp [pairCoeff, cf, FPoly.eval]
  · apply cubic_table_spec hK hP hR hl hu ?_ (fun _ ↦ []) ?_ p hp
    · intro i hi
      rw [← cubic_free_coeff s _ _ i hi, h3R]
      simp [pairCoeff, cf]
    · intro m hm
      rw [← pairCoeff_component _ _ 3 m (masks_degree 3 (Or.inr rfl) m hm), h3R]
      simp [pairCoeff, cf, FPoly.eval]
private theorem zero_model_agree [IsAlgClosed K] [CharZero K]
    (hTests : HigherTowerTests) (hK : SignKernelSpan K) {s : O2SignDirect.SignFrame}
    (hs : s = .d ∨ s = .e) {Plo Pup : MvPolynomial (Fin 8) K}
    (hP : StageData (frameSigns s) Plo Pup) (hg : GaugeZeros s Plo Pup)
    (hz : ∀ i < (kernelBasis s 2).length, cfOf2 Plo Pup ((kernelFree s 2).getD i 0) = 0) :
    ∃ σ : K, ∀ T : Finset (Fin 8), T.card ≤ 3 →
      cf Plo T = cf (oddP (frameSigns s) σ) T ∧ cf Pup T = cf (oddP (frameSigns s) σ) T := by
  have h2 := quadratic_jet_zero hK hP hg hz
  apply odd_matching_zero hK hs hP h2
  intro he; subst s
  have h := singleJetTest_vanish hP (pure_cubic_spec hK hP h2) 4 ![0,0,0,0,0,1,0,0,1,0,0] 3
  rw [hTests.fifth] at h
  simp only [FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, List.sum_cons, List.sum_nil, pow_one, mul_one, add_zero, Int.cast_ofNat] at h
  have hz' := O2SignDirect.e_fifth_degree_reduce (w := cfOf2 Plo Pup 7) (z := cfOf2 Plo Pup 19)
    (by linear_combination -h / 2)
  have hd : decodeSet 19 = ({0, 1, 4} : Finset (Fin 8)) := by decide +kernel
  simpa [cfOf2, cfOf, decode_7, hd] using hz'
private theorem e_quadratic_relations [IsAlgClosed K] [CharZero K]
    (hTests : QuadraticTowerTests) (hK : SignKernelSpan K)
    {Plo Pup : MvPolynomial (Fin 8) K} (hP : StageData (frameSigns .e) Plo Pup)
    (hg : GaugeZeros .e Plo Pup) :
    let c := cfOf2 Plo Pup
    c 5 = 0 ∧ c 9 = 0 ∧ c 18 = 0 ∧ c 65 = 0 ∧ c 129 = -c 33 := by
  let c := cfOf2 Plo Pup
  have hv := singleJetTest_vanish hP (quadratic_table_spec hK hP hg) 2
  have hc : c 18 = 0 := by
    have h := hv ![0,0,0,0,0,0,0,1,0,0,-1] 2
    rw [hTests.ec] at h
    simpa [FPoly.eval, FMono.eval, c] using h
  have ha : c 5 = 0 := by
    have h := hv ![0,0,0,0,0,0,0,0,0,1,-1] 1
    rw [hTests.ea] at h
    simpa [FPoly.eval, FMono.eval, ← show c = cfOf2 Plo Pup from rfl, hc] using h
  have ht1 := quadratic_table_tail_spec hK hP hg 1 (by
    intro i hi
    have : i = 0 := by omega
    subst i
    simpa [kernelFree, O2SignDirect.quadraticFree] using ha)
  have hb : c 9 = 0 := by
    have h1 := singleJetTest_vanish hP ht1 2 ![1,0,0,1,0,0,0,0,0,0,0] 2
    have h2 := singleJetTest_vanish hP ht1 2 ![0,0,0,0,1,1,0,0,0,0,1] 2
    rw [hTests.eb1] at h1
    rw [hTests.eb2] at h2
    have hb2 : c 9 ^ 2 = 0 := by
      simp only [FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, List.sum_cons, List.sum_nil, pow_one, mul_one, add_zero,
        Int.cast_ofNat, Int.cast_neg, ← show c = cfOf2 Plo Pup from rfl, hc,
        zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, add_zero, zero_add] at h1 h2
      linear_combination (h1 + h2) / 4
    exact eq_zero_of_pow_eq_zero hb2
  have ht3 := quadratic_table_tail_spec hK hP hg 3 (by
    intro i hi
    interval_cases i <;> simpa [kernelFree, O2SignDirect.quadraticFree] using
      (by first | exact ha | exact hb | exact hc))
  have hd : c 65 = 0 := by
    have h := singleJetTest_vanish hP ht3 2 ![0,0,1,-1,0,0,0,0,0,0,0] 3
    rw [hTests.ed] at h
    simpa [FPoly.eval, FMono.eval, c] using h
  have ht4 := quadratic_table_tail_spec hK hP hg 4 (by
    intro i hi
    interval_cases i <;> simpa [kernelFree, O2SignDirect.quadraticFree] using
      (by first | exact ha | exact hb | exact hc | exact hd))
  have hv : c 129 = -c 33 := by
    have h := singleJetTest_vanish hP ht4 2 ![0,1,0,-1,0,0,0,0,0,0,0] 1
    rw [hTests.ev] at h
    have hs : (c 33 + c 129) ^ 2 = 0 := by
      simp only [FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, List.sum_cons, List.sum_nil, pow_one, mul_one, add_zero,
        Int.cast_ofNat, Int.cast_neg] at h
      linear_combination -h / 2
    exact eq_neg_of_add_eq_zero_right (eq_zero_of_pow_eq_zero hs)
  exact ⟨ha, hb, hc, hd, hv⟩

private theorem odd_rep_de [Infinite K] [CharZero K]
    {s : O2SignDirect.SignFrame} (hs : s = .d ∨ s = .e) (σ : K) :
    ∃ a : IrrRep K, T10Rep a ∧ ∃ μ₀ : K × K × K × K, gdet μ₀ ≠ 0 ∧ ∃ c : K,
      c ≠ 0 ∧ oddP (frameSigns s) σ = C c * cubePull (irrPoly a) (fun _ ↦ μ₀) := by
  by_cases hσ : σ = 0
  · subst σ
    rcases hs with rfl | rfl
    · refine ⟨.hom (.affine (-1) 1 (-1)), t10Rep_affine (by norm_num) one_ne_zero (by norm_num),
        (1, 0, 0, 1), by simp [gdet], 1, one_ne_zero, ?_⟩
      rw [oddP_zero, linP_eq_u0AffPoly (p := -1) (q := 1) (r := -1)
        (by norm_num) (by norm_num) (by norm_num) (by decide), cubePull_id (polyMA_irrPoly _)]
      simp [irrPoly, homDeclPoly]
    · refine ⟨.hom (.affine (-1) (-1) (-1)), t10Rep_affine (by norm_num) (by norm_num) (by norm_num),
        (1, 0, 0, 1), by simp [gdet], -1, by norm_num, ?_⟩
      rw [oddP_zero, linP_eq_u0AffPoly (p := -1) (q := -1) (r := -1)
        (by norm_num) (by norm_num) (by norm_num) (by decide), cubePull_id (polyMA_irrPoly _)]
      simp [irrPoly, homDeclPoly, u0AffPoly]
  · let i : Fin 35 := if s = .d then 7 else 15
    have hi : i ∈ agreeingIndices := by rcases hs with rfl | rfl <;> decide
    have hsign : SignOf (frameSigns s) i := by rcases hs with rfl | rfl <;> decide
    have h2σ : (2 : K) * σ ≠ 0 := mul_ne_zero two_ne_zero hσ
    refine ⟨.binom i 1, ⟨⟨hi, one_ne_zero⟩, fun γ h ↦ by cases h⟩,
      (σ, 1, -σ, 1), ?_, (2 * σ)⁻¹, inv_ne_zero h2σ, ?_⟩
    · simp only [gdet]; intro h; apply h2σ; linear_combination h
    · show _ = C _ * cubePull (binomialPoly i (1 : K)) _
      rw [← two_mul_oddP_eq_cubePull hsign σ, ← mul_assoc, ← C_mul, inv_mul_cancel₀ h2σ, C_1, one_mul]
private theorem finish_odd [IsAlgClosed K] [CharZero K]
    (hHi : PairKerHi (K := K)) {Plo Pup : MvPolynomial (Fin 8) K} {p q : K}
    (hN : PairNormN Plo Pup p q) (g : Fin 5 → K) {s : O2SignDirect.SignFrame}
    (hs : s = .d ∨ s = .e) (σ : K)
    (hag : ∀ T : Finset (Fin 8), T.card ≤ 3 →
      cf (stageLo levelSigns (-1) g Plo) T = cf (oddP (frameSigns s) σ) T ∧
      cf (stageUp levelSigns 1 g Pup) T = cf (oddP (frameSigns s) σ) T) : PairRep Plo Pup := by
  have hlam : ∀ k, levelSigns k ≠ (0 : K) := fun k ↦ by simp [levelSigns]
  have hR := odd_stage s σ
  obtain ⟨eL, eU⟩ := pair_transport hHi hN hlam g (c := -1) (c' := 1) (by norm_num)
    one_ne_zero hR.hl hR.hu hR.h0l hR.h0u hR.hT hag
  obtain ⟨a, ha, μ₀, hμ₀, c, hc, hrep⟩ := odd_rep_de hs σ
  refine ⟨a, ha, fun k ↦ gmul μ₀ (invL levelSigns g k), fun k ↦ ?_,
    (-1)⁻¹ * c, 1⁻¹ * c, by simpa using neg_ne_zero.mpr hc, by simpa using hc, ?_, ?_⟩
  · rw [gdet_gmul]; exact mul_ne_zero hμ₀ (gdet_invL hlam _ _)
  · rw [eL, hrep, cubePull_C_mul, cubePull_cubePull (polyMA_irrPoly _), ← mul_assoc, ← C_mul]
    congr 2
  · rw [eU, hrep, cubePull_C_mul, cubePull_cubePull (polyMA_irrPoly _), ← mul_assoc, ← C_mul]
    congr 2
private theorem normalize_d [IsAlgClosed K] [CharZero K]
    {Plo Pup : MvPolynomial (Fin 8) K} (hN : PairNormN Plo Pup 1 (-1)) :
    ∃ g : Fin 5 → K, StageData (frameSigns .d) (stageLo levelSigns (-1) g Plo)
      (stageUp levelSigns 1 g Pup) ∧
      GaugeZeros .d (stageLo levelSigns (-1) g Plo) (stageUp levelSigns 1 g Pup) := by
  obtain ⟨g, hS, hg⟩ := stage_exists hN levelSigns (-1) 1 (frameSigns .d)
    (fun v ↦ by fin_cases v <;> norm_num [levelSigns, lvLo, segreVec, frameSigns, O2SignDirect.signs])
    (fun v ↦ by fin_cases v <;> norm_num [levelSigns, lvUp, segreVec, frameSigns, O2SignDirect.signs])
    (b := 2) (Or.inl rfl) (by decide) (by decide)
  refine ⟨g, hS, ?_⟩
  change GaugeZeros .cPlus _ _
  exact c_gauge_plus hg
private theorem e_gauge {Plo Pup : MvPolynomial (Fin 8) K}
    (hg : O2Thm12PairEGauge.G5PivE Plo Pup) : GaugeZeros .e Plo Pup := by
  have d6 : decodeSet 6 = ({1, 2} : Finset (Fin 8)) := by decide +kernel
  have d130 : decodeSet 130 = ({1, 7} : Finset (Fin 8)) := by decide +kernel
  simpa [GaugeZeros, O2SignDirect.gaugeMasks, pairCoeff, decode_3, decode_17, decode_129, d6, d130, O2Thm12PairEGauge.G5PivE] using hg
private theorem normalize_e [IsAlgClosed K] [CharZero K]
    {Plo Pup : MvPolynomial (Fin 8) K} (hN : PairNormN Plo Pup 1 1) :
    ∃ g : Fin 5 → K, StageData (frameSigns .e) (stageLo levelSigns (-1) g Plo)
      (stageUp levelSigns 1 g Pup) ∧
      GaugeZeros .e (stageLo levelSigns (-1) g Plo) (stageUp levelSigns 1 g Pup) := by
  have hS := stageData_of_gauge hN.1 hN.2.1 hN.2.2.1 hN.2.2.2.1 hN.2.2.2.2.2.2.2.2
    (fun v ↦ congrFun hN.2.2.2.2.1 v) (fun v ↦ congrFun hN.2.2.2.2.2.1 v)
    levelSigns 0 (-1) 1 (frameSigns .e)
    (fun v ↦ by fin_cases v <;> norm_num [levelSigns, lvLo, segreVec, frameSigns, O2SignDirect.signs])
    (fun v ↦ by fin_cases v <;> norm_num [levelSigns, lvUp, segreVec, frameSigns, O2SignDirect.signs])
  obtain ⟨g, hg⟩ := O2Thm12PairEGauge.g5_normaliseE (fun v ↦ (frameSigns .e v : K))
    hS.hl hS.hu hS.h0l hS.h0u hS.hgl hS.hgu (by norm_num [frameSigns, O2SignDirect.signs])
    (by norm_num [frameSigns, O2SignDirect.signs]) (by norm_num [frameSigns, O2SignDirect.signs])
  refine ⟨g, ?_, ?_⟩
  · rw [stageLo_eq_mob levelSigns (-1) g hN.1, stageUp_eq_mob levelSigns 1 g hN.2.1]
    exact stageData_mob hS g
  · rw [stageLo_eq_mob levelSigns (-1) g hN.1, stageUp_eq_mob levelSigns 1 g hN.2.1]
    exact e_gauge hg
private theorem case_d [IsAlgClosed K] [CharZero K]
    (hTests : HigherTowerTests)
    (hQuad : dQuadraticTest =
      [(-8, [(33, 2)]), (-8, [(33, 1), (66, 1)])])
    (hK : SignKernelSpan K) (hHi : PairKerHi (K := K))
    {Plo Pup : MvPolynomial (Fin 8) K} (hN : PairNormN Plo Pup 1 (-1)) : PairRep Plo Pup := by
  obtain ⟨g, hP, hg⟩ := normalize_d hN
  let c := cfOf2 (stageLo levelSigns (-1) g Plo) (stageUp levelSigns 1 g Pup)
  have h := dQuadraticTest_vanish hP (quadratic_table_spec hK hP hg)
  rw [hQuad] at h
  have hrel : -2 * c 33 * (c 33 + c 66) = 0 := by
    simp only [FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, List.sum_cons, List.sum_nil, pow_one, mul_one, add_zero, Int.cast_neg, Int.cast_ofNat] at h
    linear_combination h / 4
  by_cases hzero : c 33 = 0 ∧ c 66 = 0
  · have hz : ∀ i < (kernelBasis .d 2).length,
        cfOf2 (stageLo levelSigns (-1) g Plo) (stageUp levelSigns 1 g Pup)
          ((kernelFree .d 2).getD i 0) = 0 := by
      intro i hi
      have hi2 : i < 2 := by simpa [kernelBasis, O2SignDirect.quadraticBasis] using hi
      interval_cases i
      · simpa [kernelFree, O2SignDirect.quadraticFree] using hzero.1
      · simpa [kernelFree, O2SignDirect.quadraticFree] using hzero.2
    obtain ⟨σ, hag⟩ := zero_model_agree hTests hK (Or.inl rfl) hP hg hz
    exact finish_odd hHi hN g (Or.inl rfl) σ hag
  · rcases O2SignDirect.d_quadratic_reduce hrel with hx | hy
    · have ht : -c 66 ≠ 0 := neg_ne_zero.mpr (fun hy ↦ hzero ⟨hx, hy⟩)
      apply finish_model hHi hN g .miwa ht
      apply normalized_model_agree hTests hK .miwa ht hP hg
      intro i hi
      have hi2 : i < 2 := by simpa [kernelBasis, quadFrame, O2SignDirect.quadraticBasis] using hi
      interval_cases i
      · simpa [kernelFree, quadFrame, O2SignDirect.quadraticFree, quadFree] using hx
      · simp [kernelFree, quadFrame, O2SignDirect.quadraticFree, quadFree, c]
    · have ht : c 33 ≠ 0 := fun hx ↦ hzero ⟨hx, by simpa [hx] using hy⟩
      apply finish_model hHi hN g .edge ht
      apply normalized_model_agree hTests hK .edge ht hP hg
      intro i hi
      have hi2 : i < 2 := by simpa [kernelBasis, quadFrame, O2SignDirect.quadraticBasis] using hi
      interval_cases i
      · simp [kernelFree, quadFrame, O2SignDirect.quadraticFree, quadFree, c]
      · simpa [kernelFree, quadFrame, O2SignDirect.quadraticFree, quadFree] using hy
private theorem case_e [IsAlgClosed K] [CharZero K]
    (hQuad : QuadraticTowerTests) (hTests : HigherTowerTests)
    (hK : SignKernelSpan K) (hHi : PairKerHi (K := K))
    {Plo Pup : MvPolynomial (Fin 8) K} (hN : PairNormN Plo Pup 1 1) : PairRep Plo Pup := by
  obtain ⟨g, hP, hg⟩ := normalize_e hN
  let c := cfOf2 (stageLo levelSigns (-1) g Plo) (stageUp levelSigns 1 g Pup)
  obtain ⟨ha, hb, hc, hd, hv⟩ := e_quadratic_relations hQuad hK hP hg
  by_cases ht : c 33 = 0
  · have hz : ∀ i < (kernelBasis .e 2).length,
        cfOf2 (stageLo levelSigns (-1) g Plo) (stageUp levelSigns 1 g Pup)
          ((kernelFree .e 2).getD i 0) = 0 := by
      intro i hi
      have hi6 : i < 6 := by simpa [kernelBasis, O2SignDirect.quadraticBasis] using hi
      interval_cases i <;>
        simp [kernelFree, O2SignDirect.quadraticFree, c, ha, hb, hc, hd, ht, hv]
    obtain ⟨σ, hag⟩ := zero_model_agree hTests hK (Or.inr rfl) hP hg hz
    exact finish_odd hHi hN g (Or.inr rfl) σ hag
  · apply finish_model hHi hN g .exc ht
    apply normalized_model_agree hTests hK .exc ht hP hg
    intro i hi
    have hi6 : i < 6 := by simpa [kernelBasis, quadFrame, O2SignDirect.quadraticBasis] using hi
    interval_cases i <;>
      simp [kernelFree, quadFrame, O2SignDirect.quadraticFree, quadFree, c, ha, hb, hc, hd, hv]

/-- The D classification from the low sign kernels and high-degree rigidity. -/
theorem thm12PairD_of_kernels [CharZero K] [IsAlgClosed K]
    (hK : SignKernelSpan K) (hHi : O2Thm12PairA.PairKerHi (K := K)) :
    O2Thm12PairCases.Thm12PairD (K := K) := by
  rintro Plo Pup p q hN ⟨rfl, rfl⟩
  exact case_d higher_tower_tests d_quadratic_tower_test hK hHi hN

/-- The E classification, including the fifth-degree test at zero quadratic jet. -/
theorem thm12PairE_of_kernels [CharZero K] [IsAlgClosed K]
    (hK : SignKernelSpan K) (hHi : O2Thm12PairA.PairKerHi (K := K)) :
    O2Thm12PairCases.Thm12PairE (K := K) := by
  rintro Plo Pup p q hN ⟨rfl, rfl⟩
  exact case_e quadratic_tower_tests higher_tower_tests hK hHi hN

end

end IntegrableSystems.CubeType.O2SignBridge

end
