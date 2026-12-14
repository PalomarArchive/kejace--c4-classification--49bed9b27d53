module

public import IntegrableSystems.Classification.CubeTypeO2SignBridge
import IntegrableSystems.Classification.CubeTypeO2SignKernels
import IntegrableSystems.Classification.CubeTypeO2UniformQuarticBridge
import Mathlib.Tactic
import Mathlib.Data.List.GetD

/-! The semantic sign kernels and the direct C, D, E classification. -/

@[expose] public section
namespace IntegrableSystems.CubeType.O2SignAssembly

open Finset MvPolynomial JetCert TropicalCross
open O2Thm5Segre O2Thm5Tower O2Thm5KernelBridge O2Thm12Rigidity O2Thm12PairParam
open O2UniformQuartic O2SignBridge O2SignDirect O2Thm5Cases

noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def faceResidual3 (p q r : K) (Qlo Qup : MvPolynomial (Fin 8) K) (x : Fin 16 → K)
    (i : Fin 4) : K :=
  let f := fun j ↦ eval (fun k ↦ x (lowerMask j k)) Qlo
  eval (fun j ↦ x (upperMask i j)) Qup -
    ![r * f 0 + q * f 1 + p * f 2, r * f 0 + q * f 1 + p * f 3,
      r * f 0 + q * f 2 + p * f 3, r * f 1 + q * f 2 + p * f 3] i

/-- Exact first-order evaluation on the four upper facets. -/
private theorem upper_first3 (Plo Pup Qlo Qup : MvPolynomial (Fin 8) K)
    (hl : PolyMA Qlo) (hu : PolyMA Qup) (p q r : K)
    (hgl : grad Plo 0 = O2Thm5Cases.segreVec p q r)
    (hgu : grad Pup 0 = O2Thm5Cases.segreVec p q r)
    (x : Fin 16 → K) (hx : LinearCube (O2Thm5Cases.segreVec p q r) x) (i : Fin 4) :
    (upperJetR Plo Pup Qlo Qup x i).coeff 0 = 0 ∧
      (upperJetR Plo Pup Qlo Qup x i).coeff 1 = faceResidual3 p q r Qlo Qup x i := by
  let z : Fin 11 → K := fun j ↦ x (initialMask j)
  let H := homogVF (dTab Plo Qlo)
  have hlo := fun l ↦ lower_first Plo Qlo hl (by simp [hgl, O2Thm5Cases.segreVec]) z l
    (x (lowerMask l 7)) (by rw [← lower_face_initial, hgl]; exact hx.1 l)
  have ha : ∀ l, (lowerAG H (fun j ↦ Polynomial.C (z j)) 1 l).coeff 0 = 1 :=
    fun l ↦ (hlo l).1
  have hb : ∀ l, (lowerBG H (fun j ↦ Polynomial.C (z j)) 1 l).coeff 0 =
      -x (lowerMask l 7) := fun l ↦ (hlo l).2.1
  have hn : ∀ j, (upperNG H (fun j ↦ Polynomial.C (z j)) 1 (Polynomial.C (x 15)) i j).coeff 0 =
      x (upperMask i j) := by
    fin_cases i <;> intro j <;> fin_cases j <;>
      simp [upperNG, hb, upperMask, lowerMask] <;> simp [z, initialMask]
  have hd : ∀ j, (upperDG H (fun j ↦ Polynomial.C (z j)) 1 1 i j).coeff 0 = 1 := by
    fin_cases i <;> intro j <;> fin_cases j <;> simp [upperDG, ha]
  have h0 := homogVF_dTab_zero Pup Qup
    (upperNG H (fun j ↦ Polynomial.C (z j)) 1 (Polynomial.C (x 15)) i) _ hd
  rw [hgu] at h0
  simp only [hn] at h0
  have h1 := homogVF_dTab_first Pup Qup hu
    (upperNG H (fun j ↦ Polynomial.C (z j)) 1 (Polynomial.C (x 15)) i) _ hd (by rw [hgu]; simpa only [hn] using hx.2 i)
  rw [hgu] at h1
  simp only [hn] at h1
  refine ⟨h0.trans (hx.2 i), ?_⟩
  have he (l : Fin 4) := (hlo l).2.2
  have hf (l : Fin 4) : SymmetricOctic.lowerVecVal z (x (lowerMask l 7)) l =
      (fun j ↦ x (lowerMask l j)) := (lower_face_initial x l).symm
  simp only [hf] at he
  change (homogVF (dTab Pup Qup) _ _).coeff 1 = _
  rw [h1]
  have e0 := he 0
  have e1 := he 1
  have e2 := he 2
  have e3 := he 3
  fin_cases i <;>
    simp [upperNG, upperDG, O2Thm5Cases.segreVec, Fin.sum_univ_eight,
      faceResidual3, Polynomial.coeff_one] <;>
    simp [lowerMask, upperMask, lowerJetA, lowerJetB, H] at e0 e1 e2 e3 ⊢
  · linear_combination -r * e0 - q * e1 - p * e2
  · linear_combination -r * e0 - q * e1 - p * e3
  · linear_combination -r * e0 - q * e2 - p * e3
  · linear_combination -r * e1 - q * e2 - p * e3

private def AdjacentKernel3 (p q r : K) (Qlo Qup : MvPolynomial (Fin 8) K) : Prop :=
  ∀ x : Fin 16 → K, LinearCube (segreVec p q r) x → ∀ i : Fin 3,
    eval (fun j ↦ x (upperMask i.castSucc j)) Qup -
      eval (fun j ↦ x (upperMask i.succ j)) Qup +
    (![p,q,r] i) * (eval (fun j ↦ x (lowerMask (3 - i.castSucc) j)) Qlo -
      eval (fun j ↦ x (lowerMask (3 - i.succ) j)) Qlo) = 0

private theorem adjacent3_of_DL2 (Plo Pup Qlo Qup : MvPolynomial (Fin 8) K)
    (hl : PolyMA Qlo) (hu : PolyMA Qup) (p q r : K)
    (hgl : grad Plo 0 = O2Thm5Cases.segreVec p q r)
    (hgu : grad Pup 0 = O2Thm5Cases.segreVec p q r)
    (hDL : ∀ j m, DL2 Plo Pup Qlo Qup j m = 0) : AdjacentKernel3 p q r Qlo Qup := by
  intro x hx i
  have hR := upper_first3 Plo Pup Qlo Qup hl hu p q r hgl hgu x hx
  have he (j : Fin 4) : faceResidual3 p q r Qlo Qup x 0 = faceResidual3 p q r Qlo Qup x j := by
    have hc := first_cross_eq_zero_of_DL2 hDL (fun k ↦ x (initialMask k)) j
    rw [eval_crossPolyV2V, cross_upper_residual _ _ _ (Polynomial.C (x 15))] at hc
    change (upperJetR Plo Pup Qlo Qup x 0 * _ - upperJetR Plo Pup Qlo Qup x j * _).coeff 1 = 0 at hc
    simp only [Polynomial.coeff_sub, Polynomial.mul_coeff_one, (hR 0).1, (hR j).1,
      upper_pivot_zero Plo Pup Qlo Qup (by simp [hgl, O2Thm5Cases.segreVec])
        (by simp [hgu, O2Thm5Cases.segreVec]), zero_mul, zero_add, mul_one,
      (hR 0).2, (hR j).2] at hc
    exact sub_eq_zero.mp hc
  have h := (he i.castSucc).symm.trans (he i.succ)
  fin_cases i <;>
    simp [faceResidual3] at h ⊢ <;> linear_combination h


private def degreeSupports (k : ℕ) : List (List (Fin 8)) :=
  if k = 2 then [[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [2, 4], [3, 4], [0, 5], [1, 5], [2, 5], [3, 5], [4, 5], [0, 6], [1, 6], [2, 6], [3, 6], [4, 6], [5, 6], [0, 7], [1, 7], [2, 7], [3, 7], [4, 7], [5, 7], [6, 7]]
  else [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3], [0, 1, 4], [0, 2, 4], [1, 2, 4], [0, 3, 4], [1, 3, 4], [2, 3, 4], [0, 1, 5], [0, 2, 5], [1, 2, 5], [0, 3, 5], [1, 3, 5], [2, 3, 5], [0, 4, 5], [1, 4, 5], [2, 4, 5], [3, 4, 5], [0, 1, 6], [0, 2, 6], [1, 2, 6], [0, 3, 6], [1, 3, 6], [2, 3, 6], [0, 4, 6], [1, 4, 6], [2, 4, 6], [3, 4, 6], [0, 5, 6], [1, 5, 6], [2, 5, 6], [3, 5, 6], [4, 5, 6], [0, 1, 7], [0, 2, 7], [1, 2, 7], [0, 3, 7], [1, 3, 7], [2, 3, 7], [0, 4, 7], [1, 4, 7], [2, 4, 7], [3, 4, 7], [0, 5, 7], [1, 5, 7], [2, 5, 7], [3, 5, 7], [4, 5, 7], [0, 6, 7], [1, 6, 7], [2, 6, 7], [3, 6, 7], [4, 6, 7], [5, 6, 7]]
private theorem degreeSupports_ok (k : ℕ) (hk : k = 2 ∨ k = 3) : KsOk k (degreeSupports k) := by
  rcases hk with rfl | rfl <;> decide +kernel
private theorem masks_supports (k : ℕ) (hk : k = 2 ∨ k = 3) :
    O2SignKernels.masks k = (degreeSupports k).map O2Thm5KernelBridge.code ++
      (degreeSupports k).map (fun l ↦ 256 + O2Thm5KernelBridge.code l) := by
  rcases hk with rfl | rfl <;> decide +kernel
private theorem support_meta (k : ℕ) (hk : k = 2 ∨ k = 3) :
    ∀ l ∈ degreeSupports k, O2Thm5KernelBridge.code l < 256 ∧ decodeSet (O2Thm5KernelBridge.code l) = l.toFinset ∧
      slots (O2Thm5KernelBridge.code l) = l.map Fin.val ∧ l.Nodup := by
  rcases hk with rfl | rfl <;> decide +kernel
private theorem eval_homogeneous (k : ℕ) (hk : k = 2 ∨ k = 3)
    (Q : MvPolynomial (Fin 8) K) (hQ : PolyMA Q) (hh : Q.IsHomogeneous k) (x : Fin 8 → K) :
    eval x Q = ((degreeSupports k).map fun l ↦
      O2Thm5Normal.cf Q l.toFinset * (l.map x).prod).sum := by
  have he : ((degreeSupports k).map fun l ↦ O2Thm5Normal.cf Q l.toFinset * (l.map x).prod).sum =
      ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = k),
        O2Thm5Normal.cf Q T * ∏ v ∈ T, x v := by
    rw [← sum_ks (degreeSupports_ok k hk)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro l hl
    congr 1
    exact (List.prod_toFinset _ (support_meta k hk l hl).2.2.2).symm
  rw [he, O2Thm5Family.eval_eq_sum_coeff hQ]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro T _ hT
  have hne : T.card ≠ k := by simpa using hT
  change Q.coeff (Multiaffine.squarefreeExponent T) * _ = 0
  rw [coeff_squarefree_eq_zero hh hne, zero_mul]

private def solutionCube (s : SignFrame) (active : List ℕ) (x : ℕ → K) : Fin 16 → K :=
  fun m ↦ FPoly.eval (linearSolution s active m.val) x
private def frameP (s : SignFrame) : K := ((multipliers s).getD 0 0 : ℤ)
private def frameQ (s : SignFrame) : K := ((multipliers s).getD 1 0 : ℤ)
private def frameR (s : SignFrame) : K := ((multipliers s).getD 2 0 : ℤ)
private theorem frame_segre (s : SignFrame) :
    (fun v ↦ (frameSigns s v : K)) = segreVec (frameP s) (frameQ s) (frameR s) := by
  cases s <;> ext v <;> fin_cases v <;>
    norm_num [frameP, frameQ, frameR, multipliers, signs, frameSigns, segreVec]
private theorem grad_frameLinear [Infinite K] (s : SignFrame) :
    grad (frameLinear s : MvPolynomial (Fin 8) K) 0 =
      segreVec (frameP s) (frameQ s) (frameR s) := by
  rw [← frame_segre]
  ext v
  have h := O2Thm5Ident.grad_oddP (K := K) (frameSigns s) 0 v
  rw [O2Thm5Ident.oddP_zero] at h
  change grad (O2Thm5Ident.linP (frameSigns s) : MvPolynomial (Fin 8) K) 0 v = _
  exact h
private theorem solutionCube_linear (s : SignFrame) (active : List ℕ) (x : ℕ → K) :
    LinearCube (segreVec (frameP s) (frameQ s) (frameR s)) (solutionCube s active x) := by
  cases s <;> constructor <;> intro i <;> fin_cases i <;>
    norm_num [LinearCube, frameP, frameQ, frameR, multipliers, signs, segreVec,
      Fin.sum_univ_eight, solutionCube, lowerMask, upperMask, linearSolution,
      linearBelowTop, linearTriple, facet, FPoly.eval_neg, eval_psum, eval_scale,
      List.range_succ, O2Thm12PairParam.eval_var, List.map_map, Function.comp_def] <;> ring

private theorem eval_formAt_single (a : ℕ) (ha : a < 256) (b b' : Bool)
    (X : ℕ → FPoly) (x : ℕ → K) (i : ℕ) :
    FPoly.eval (formAt [(if b then 256 + a else a, 1)] X b' i) x =
      if b = b' then ((slots a).map fun j ↦ FPoly.eval (X ((facet b' i).getD j 0)) x).prod else 0 := by
  have hdiv : (256 + a) / 256 = 1 := by omega
  have hmod : (256 + a) % 256 = a := by omega
  cases b <;> cases b' <;>
    simp [formAt, Nat.div_eq_of_lt ha, Nat.mod_eq_of_lt ha, hdiv, hmod,
      eval_psum, eval_scale, eval_product, List.map_map, Function.comp_def]

private def formContract (s : SignFrame) (k : ℕ) (f : ℕ → K) (active : List ℕ)
    (b : Bool) (i : ℕ) (x : ℕ → K) : K :=
  ((O2SignKernels.masks k).map fun m ↦ f m *
    FPoly.eval (formAt [(m, 1)] (linearSolution s active) b i) x).sum
private theorem formContract_eval (s : SignFrame) (k : ℕ) (hk : k = 2 ∨ k = 3)
    (Qlo Qup : MvPolynomial (Fin 8) K) (hl : PolyMA Qlo) (hu : PolyMA Qup)
    (hhl : Qlo.IsHomogeneous k) (hhu : Qup.IsHomogeneous k)
    (active : List ℕ) (b : Bool) (i : ℕ) (x : ℕ → K) :
    formContract s k (O2SignBridge.pairCoeff Qlo Qup) active b i x =
      eval (fun j ↦ FPoly.eval (linearSolution s active ((facet b i).getD j.val 0)) x)
        (if b then Qup else Qlo) := by
  let X := linearSolution s active
  have hlo (l : List (Fin 8)) (hl : l ∈ degreeSupports k) :=
    eval_formAt_single (O2Thm5KernelBridge.code l) (support_meta k hk l hl).1 false b X x i
  have hup (l : List (Fin 8)) (hl : l ∈ degreeSupports k) :=
    eval_formAt_single (O2Thm5KernelBridge.code l) (support_meta k hk l hl).1 true b X x i
  unfold formContract
  rw [masks_supports k hk, List.map_append, List.sum_append]
  simp only [List.map_map, Function.comp_def]
  have le (l : List (Fin 8)) (hl : l ∈ degreeSupports k) :
      O2SignBridge.pairCoeff Qlo Qup (O2Thm5KernelBridge.code l) = O2Thm5Normal.cf Qlo l.toFinset := by
    simp only [O2SignBridge.pairCoeff, ite_eq_left (support_meta k hk l hl).1,
      (support_meta k hk l hl).2.1]
  have ue (l : List (Fin 8)) (hl : l ∈ degreeSupports k) :
      O2SignBridge.pairCoeff Qlo Qup (256 + O2Thm5KernelBridge.code l) = O2Thm5Normal.cf Qup l.toFinset := by
    have hh := (support_meta k hk l hl).1
    simp [O2SignBridge.pairCoeff, show ¬256 + O2Thm5KernelBridge.code l < 256 from by omega,
      (support_meta k hk l hl).2.1]
  have pe (l : List (Fin 8)) (hl : l ∈ degreeSupports k) :
      ((slots (O2Thm5KernelBridge.code l)).map fun j ↦ FPoly.eval (X ((facet b i).getD j 0)) x).prod =
        (l.map fun j ↦ FPoly.eval (X ((facet b i).getD j.val 0)) x).prod := by
    rw [(support_meta k hk l hl).2.2.1, List.map_map]
    rfl
  cases b
  · simp only [Bool.false_eq_true, eq_self, Bool.true_eq_false, ite_false, ite_true] at *
    rw [eval_homogeneous k hk Qlo hl hhl]
    have hzero : ((degreeSupports k).map (fun l ↦ O2SignBridge.pairCoeff Qlo Qup (256 + O2Thm5KernelBridge.code l) *
        FPoly.eval (formAt [(256 + O2Thm5KernelBridge.code l, 1)] X false i) x)).sum = 0 := by
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
      rw [hup l hl]
      simp
    rw [hzero, add_zero]
    apply congrArg List.sum
    apply List.map_congr_left
    intro l hl
    rw [hlo l hl, le l hl]
    exact congrArg (fun z : K ↦ O2Thm5Normal.cf _ l.toFinset * z) (pe l hl)
  · simp only [Bool.false_eq_true, eq_self, ite_false, ite_true] at *
    rw [eval_homogeneous k hk Qup hu hhu]
    have hzero : ((degreeSupports k).map (fun l ↦ O2SignBridge.pairCoeff Qlo Qup (O2Thm5KernelBridge.code l) *
        FPoly.eval (formAt [(O2Thm5KernelBridge.code l, 1)] X true i) x)).sum = 0 := by
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
      rw [hlo l hl]
      simp
    rw [hzero, zero_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro l hl
    rw [hup l hl, ue l hl]
    exact congrArg (fun z : K ↦ O2Thm5Normal.cf _ l.toFinset * z) (pe l hl)

private theorem facet_eval (s : SignFrame) (active : List ℕ) (x : ℕ → K) (b : Bool) (i : Fin 4) :
    (fun j : Fin 8 ↦ FPoly.eval (linearSolution s active ((facet b i.val).getD j.val 0)) x) =
      (fun j ↦ solutionCube s active x (if b then upperMask i j else lowerMask (3 - i) j)) := by
  cases b <;> fin_cases i <;> ext j <;> fin_cases j <;> rfl
private theorem sum_linear (L : List ℕ) (f a b c d : ℕ → K) (t : K) :
    (L.map fun m ↦ f m * (a m - b m + t * (c m - d m))).sum =
      (L.map fun m ↦ f m * a m).sum - (L.map fun m ↦ f m * b m).sum +
        t * ((L.map fun m ↦ f m * c m).sum - (L.map fun m ↦ f m * d m).sum) := by
  induction L with
  | nil => simp
  | cons m L ih => simp only [List.map_cons, List.sum_cons, ih]; ring
private theorem residual_zero [Infinite K] (s : SignFrame) (k : ℕ) (hk : k = 2 ∨ k = 3)
    (Qlo Qup : MvPolynomial (Fin 8) K) (hl : PolyMA Qlo) (hu : PolyMA Qup)
    (hhl : Qlo.IsHomogeneous k) (hhu : Qup.IsHomogeneous k)
    (hDL : InLinearKernel s Qlo Qup) (active : List ℕ) (i : Fin 3) (x : ℕ → K) :
    ((O2SignKernels.masks k).map fun m ↦ O2SignBridge.pairCoeff Qlo Qup m *
      FPoly.eval (linearResidual s [(m, 1)] active i.val) x).sum = 0 := by
  simp only [linearResidual, delta, eval_padd, FPoly.eval_neg, eval_scale, ← sub_eq_add_neg]
  change ((O2SignKernels.masks k).map fun m ↦ O2SignBridge.pairCoeff Qlo Qup m *
    (FPoly.eval (formAt [(m, 1)] (linearSolution s active) true i.val) x -
      FPoly.eval (formAt [(m, 1)] (linearSolution s active) true (i.val + 1)) x +
      ((multipliers s).getD i.val 0 : K) *
      (FPoly.eval (formAt [(m, 1)] (linearSolution s active) false i.val) x -
      FPoly.eval (formAt [(m, 1)] (linearSolution s active) false (i.val + 1)) x))).sum = 0
  rw [sum_linear]
  change formContract s k (O2SignBridge.pairCoeff Qlo Qup) active true i.val x -
      formContract s k (O2SignBridge.pairCoeff Qlo Qup) active true (i.val + 1) x +
      ((multipliers s).getD i.val 0 : K) *
      (formContract s k (O2SignBridge.pairCoeff Qlo Qup) active false i.val x -
      formContract s k (O2SignBridge.pairCoeff Qlo Qup) active false (i.val + 1) x) = 0
  rw [formContract_eval s k hk Qlo Qup hl hu hhl hhu,
    formContract_eval s k hk Qlo Qup hl hu hhl hhu,
    formContract_eval s k hk Qlo Qup hl hu hhl hhu,
    formContract_eval s k hk Qlo Qup hl hu hhl hhu]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  change eval (fun j ↦ FPoly.eval (linearSolution s active ((facet true i.castSucc.val).getD j.val 0)) x) Qup -
      eval (fun j ↦ FPoly.eval (linearSolution s active ((facet true i.succ.val).getD j.val 0)) x) Qup +
      ((multipliers s).getD i.val 0 : K) *
      (eval (fun j ↦ FPoly.eval (linearSolution s active ((facet false i.castSucc.val).getD j.val 0)) x) Qlo -
      eval (fun j ↦ FPoly.eval (linearSolution s active ((facet false i.succ.val).getD j.val 0)) x) Qlo) = 0
  rw [facet_eval, facet_eval, facet_eval, facet_eval]
  have h := adjacent3_of_DL2 (frameLinear s) (frameLinear s) Qlo Qup hl hu
    (frameP s) (frameQ s) (frameR s) (grad_frameLinear s) (grad_frameLinear s) hDL
    (solutionCube s active x) (solutionCube_linear s active x) i
  simp only [ite_true, Bool.false_eq_true, ite_false]
  fin_cases i <;> simpa [frameP, frameQ, frameR] using h

private theorem coefficient_eval (p : FPoly) (mon : List ℕ) :
    (FPoly.eval p (MvPolynomial.X : ℕ → MvPolynomial ℕ K)).coeff
        (monoExponent (mon.map fun j ↦ (j, 1))) = (coefficient p mon : K) := by
  have hm : FPoly.eval p (MvPolynomial.X : ℕ → MvPolynomial ℕ K) =
      MvPolynomial.map (Int.castRingHom K) (FPoly.eval p (MvPolynomial.X : ℕ → MvPolynomial ℕ ℤ)) := by
    simp [FPoly.eval, FMono.eval, map_list_sum, map_list_prod, List.map_map, Function.comp_def]
  rw [hm, coeff_map, ← coefficient_eq_polynomial_coeff]
  rfl
private theorem semantic_linear_kernel [Infinite K] (s : SignFrame) (k : ℕ) (hk : k = 2 ∨ k = 3)
    (Qlo Qup : MvPolynomial (Fin 8) K) (hl : PolyMA Qlo) (hu : PolyMA Qup)
    (hhl : Qlo.IsHomogeneous k) (hhu : Qup.IsHomogeneous k)
    (hDL : InLinearKernel s Qlo Qup) :
    O2SignKernels.LinearKernel s k (O2SignBridge.pairCoeff Qlo Qup) := by
  intro i hi mon _ _
  let R : MvPolynomial ℕ K := ((O2SignKernels.masks k).map fun m ↦
    C (O2SignBridge.pairCoeff Qlo Qup m) *
      FPoly.eval (linearResidual s [(m, 1)] mon i) (MvPolynomial.X : ℕ → MvPolynomial ℕ K)).sum
  have hR : R = 0 := by
    apply MvPolynomial.funext
    intro x
    change eval x (((O2SignKernels.masks k).map _).sum) = eval x 0
    rw [map_list_sum]
    simp only [List.map_map, Function.comp_def, map_mul, eval_C, map_zero]
    have he (p : FPoly) : eval x (FPoly.eval p (MvPolynomial.X : ℕ → MvPolynomial ℕ K)) = FPoly.eval p x := by
      simp [FPoly.eval, FMono.eval, map_list_sum, map_list_prod, List.map_map, Function.comp_def]
    simp only [he]
    exact residual_zero s k hk Qlo Qup hl hu hhl hhu hDL mon ⟨i, hi⟩ x
  have hc := congrArg (fun P : MvPolynomial ℕ K ↦ P.coeff (monoExponent (mon.map fun j ↦ (j, 1)))) hR
  change (MvPolynomial.lcoeff K (monoExponent (mon.map fun j ↦ (j, 1)))) R = 0 at hc
  simp only [R, map_list_sum, MvPolynomial.lcoeff_apply, coeff_C_mul, coefficient_eval,
    List.map_map, Function.comp_def] at hc
  rw [O2SignKernels.eval_row]
  simpa only [mul_comm] using hc

private theorem mask_meta : ∀ m : Fin 512,
    (decodeSet (if m.val < 256 then m.val else m.val - 256)).card =
      (slots (m.val % 256)).length := by decide +kernel
private theorem supportMask_meta : ∀ T : Finset (Fin 8),
    supportMask T < 256 ∧ decodeSet (supportMask T) = T := by decide +kernel
private theorem free_bound (s : SignFrame) (k : ℕ) (hk : k = 2 ∨ k = 3) :
    ∀ m ∈ kernelFree s k, m < 512 := by
  cases s <;> rcases hk with rfl | rfl <;> decide +kernel
private theorem span_index (s : SignFrame) (k : ℕ) (hk : k = 2 ∨ k = 3)
    (f : ℕ → K) (m : ℕ) :
    O2SignKernels.span s k f m = ((List.range (kernelBasis s k).length).map fun i ↦
      f ((kernelFree s k).getD i 0) *
        (pairCoefficient ((kernelBasis s k).getD i []) m : K)).sum := by
  cases s <;> rcases hk with rfl | rfl <;> rfl
private theorem expansion_cf (s : SignFrame) (k : ℕ)
    (Qlo Qup : MvPolynomial (Fin 8) K) (b : Bool) (T : Finset (Fin 8)) :
    O2Thm5Normal.cf (kernelExpansion s k Qlo Qup b) T =
      ((List.range (kernelBasis s k).length).map fun i ↦ O2SignBridge.pairCoeff Qlo Qup
        ((kernelFree s k).getD i 0) *
        (pairCoefficient ((kernelBasis s k).getD i []) (supportMask T + if b then 256 else 0) : K)).sum := by
  unfold kernelExpansion
  change (MvPolynomial.lcoeff K (Multiaffine.squarefreeExponent T)) _ = _
  rw [map_list_sum]
  simp only [List.map_map, Function.comp_def, MvPolynomial.lcoeff_apply,
    coeff_C_mul, basisPolynomial, Multiaffine.coeff_polynomial_squarefree]
private theorem expansion_ma (s : SignFrame) (k : ℕ)
    (Qlo Qup : MvPolynomial (Fin 8) K) (b : Bool) :
    PolyMA (kernelExpansion s k Qlo Qup b) := by
  have hs : ∀ L : List (MvPolynomial (Fin 8) K), (∀ P ∈ L, PolyMA P) → PolyMA L.sum := by
    intro L
    induction L with
    | nil => simp [PolyMA]
    | cons P L ih =>
      intro h v
      exact (degreeOf_add_le v _ _).trans (max_le (h P (by simp) v)
        (ih (fun Q hQ ↦ h Q (by simp [hQ])) v))
  apply hs
  intro P hP
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hP
  intro v
  exact (degreeOf_C_mul_le _ v _).trans (Multiaffine.degreeOf_polynomial_le_one _ v)

/-- The semantic `DL2` kernels are spanned by the checked direct sign bases. -/
theorem signKernelSpan_of_direct [CharZero K] : SignKernelSpan K := by
  constructor
  intro s k hk Qlo Qup hhl hhu hl hu hDL hg
  let f : ℕ → K := fun m ↦ if m < 512 then O2SignBridge.pairCoeff Qlo Qup m else 0
  have hf : O2SignKernels.Kernel s k f := by
    refine ⟨?_, ?_, ?_⟩
    · intro m hm
      by_cases hm512 : m < 512
      · have hc : (decodeSet (if m < 256 then m else m - 256)).card ≠ k := by
          rw [mask_meta ⟨m, hm512⟩]
          exact fun h ↦ hm (O2SignKernels.mem_masks.mpr ⟨hm512, h⟩)
        dsimp [f]
        rw [ite_eq_left hm512]
        unfold O2SignBridge.pairCoeff
        split_ifs with hm256
        · change Qlo.coeff (Multiaffine.squarefreeExponent (decodeSet m)) = 0
          exact coeff_squarefree_eq_zero hhl (by simpa only [hm256, ite_true] using hc)
        · change Qup.coeff (Multiaffine.squarefreeExponent (decodeSet (m - 256))) = 0
          exact coeff_squarefree_eq_zero hhu (by simpa only [hm256, ite_false] using hc)
      · simp [f, hm512]
    · have hlin := semantic_linear_kernel s k hk Qlo Qup hl hu hhl hhu hDL
      intro i hi mon hm ha
      have hlin' := hlin i hi mon hm ha
      rw [O2SignKernels.eval_row] at hlin' ⊢
      convert hlin' using 1
      apply congrArg List.sum
      apply List.map_congr_left
      intro m hm
      simp only [f, ite_eq_left (O2SignKernels.mem_masks.mp hm).1]
    · intro h2 m hm
      have hb : m < 512 := by
        have hbound : ∀ m ∈ gaugeMasks s, m < 512 := by cases s <;> decide +kernel
        exact hbound m hm
      simpa only [f, ite_eq_left hb] using hg h2 m hm
  have hspan := O2SignKernels.sign_kernel_span_all s k hk f hf
  have he (b : Bool) : (if b then Qup else Qlo) = kernelExpansion s k Qlo Qup b := by
    have hc (T : Finset (Fin 8)) : O2Thm5Normal.cf (if b then Qup else Qlo) T =
        O2Thm5Normal.cf (kernelExpansion s k Qlo Qup b) T := by
      let m := supportMask T + if b then 256 else 0
      have hm : m < 512 := by dsimp [m]; split_ifs <;> have := (supportMask_meta T).1 <;> omega
      have hfm : f m = O2Thm5Normal.cf (if b then Qup else Qlo) T := by
        dsimp [f, m]
        rw [ite_eq_left hm]
        cases b
        · simp [O2SignBridge.pairCoeff, (supportMask_meta T).1, (supportMask_meta T).2]
        · simp [O2SignBridge.pairCoeff, show ¬supportMask T + 256 < 256 from by omega,
            (supportMask_meta T).2]
      have h := congrFun hspan m
      rw [hfm, span_index s k hk] at h
      rw [expansion_cf]
      exact h.trans (by
        apply congrArg List.sum
        apply List.map_congr_left
        intro i hi
        have hb : ((kernelFree s k).getD i 0) < 512 := by
          have hlen : (kernelFree s k).length = (kernelBasis s k).length := by
            cases s <;> rcases hk with rfl | rfl <;> rfl
          rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact List.mem_range.mp hi)]
          exact free_bound s k hk _ (List.getElem_mem _)
        simp only [f, ite_eq_left hb]
        rfl)
    have hma : PolyMA (if b then Qup else Qlo) := by cases b <;> assumption
    calc
      (if b then Qup else Qlo) = Multiaffine.polynomial (Multiaffine.recover (if b then Qup else Qlo)) :=
        (Multiaffine.polynomial_recover _ hma).symm
      _ = Multiaffine.polynomial (Multiaffine.recover (kernelExpansion s k Qlo Qup b)) :=
        congrArg Multiaffine.polynomial (funext hc)
      _ = kernelExpansion s k Qlo Qup b := Multiaffine.polynomial_recover _ (expansion_ma s k Qlo Qup b)
  exact ⟨he false, he true⟩

/-- Unconditional classification of the C sign case from the direct low and uniform high kernels. -/
theorem thm12PairC_direct [CharZero K] [IsAlgClosed K] :
    O2Thm12PairCases.Thm12PairC (K := K) :=
  O2SignBridge.thm12PairC_of_kernels signKernelSpan_of_direct O2UniformQuartic.pairKerHi_uniform

/-- Unconditional classification of the D sign case from the direct low and uniform high kernels. -/
theorem thm12PairD_direct [CharZero K] [IsAlgClosed K] :
    O2Thm12PairCases.Thm12PairD (K := K) :=
  O2SignBridge.thm12PairD_of_kernels signKernelSpan_of_direct O2UniformQuartic.pairKerHi_uniform

/-- Unconditional classification of the E sign case from the direct low and uniform high kernels. -/
theorem thm12PairE_direct [CharZero K] [IsAlgClosed K] :
    O2Thm12PairCases.Thm12PairE (K := K) :=
  O2SignBridge.thm12PairE_of_kernels signKernelSpan_of_direct O2UniformQuartic.pairKerHi_uniform

end
end IntegrableSystems.CubeType.O2SignAssembly
end
