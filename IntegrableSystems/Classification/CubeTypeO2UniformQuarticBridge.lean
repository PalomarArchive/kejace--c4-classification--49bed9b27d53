module

public import IntegrableSystems.Classification.CubeTypeO2UniformQuartic
import Mathlib.Tactic

/-! Bridge from the semantic pair operator to the uniform quartic cut equations. -/

@[expose] public section

namespace IntegrableSystems.CubeType.O2UniformQuartic

open Finset MvPolynomial
open O2Thm5Segre O2Thm5Tower O2Thm5KernelBridge O2Thm12Rigidity O2Thm12PairParam

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

variable {K : Type*} [Field K]

/-- The polynomial obtained by restricting to an affine line. -/
def affineLine (Q : MvPolynomial (Fin 8) K) (x d : Fin 8 → K) : Polynomial K :=
  eval₂ Polynomial.C (fun j ↦ Polynomial.C (x j) + Polynomial.X * Polynomial.C (d j)) Q

theorem eval_affineLine (Q : MvPolynomial (Fin 8) K) (x d : Fin 8 → K) (t : K) :
    Polynomial.eval t (affineLine Q x d) = eval (fun j ↦ x j + t * d j) Q := by
  change (Polynomial.evalRingHom t) (eval₂ Polynomial.C _ Q) = _
  rw [eval₂_comp_left]
  have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by
    ext a
    exact Polynomial.eval_C
  rw [hc]
  congr 1
  funext j
  simp only [Function.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]

theorem affineLine_zero (Q : MvPolynomial (Fin 8) K) (x d : Fin 8 → K) :
    (affineLine Q x d).coeff 0 = eval x Q := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_affineLine]
  simp

theorem affineLine_one (Q : MvPolynomial (Fin 8) K) (x d : Fin 8 → K) :
    (affineLine Q x d).coeff 1 = eval x (directional d Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [affineLine, directional]
  | add P Q hP hQ => simp [affineLine, directional, map_add, mul_add,
      sum_add_distrib] at hP hQ ⊢; exact congrArg₂ (· + ·) hP hQ
  | mul_X P j hP =>
    have hd : directional d (P * X j) = directional d P * X j + C (d j) * P := by
      simp only [directional, pderiv_mul, mul_add, sum_add_distrib, ← mul_assoc,
        ← sum_mul]
      congr 1
      simp [pderiv_X, Pi.single_apply, mul_comm]
    rw [hd, map_add, map_mul, map_mul, eval_X, eval_C]
    simp only [affineLine, eval₂_mul, eval₂_X]
    change (affineLine P x d * (Polynomial.C (x j) +
      Polynomial.X * Polynomial.C (d j))).coeff 1 = _
    rw [Polynomial.mul_coeff_one, affineLine_zero, hP]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_mul_C,
      Polynomial.coeff_X, ite_true, one_ne_zero, ite_false, zero_mul, zero_add, one_mul]
    ring

/-- Pointwise identities on a line give identities of its coefficients. -/
theorem directional_eq_of_line_eq [Infinite K] (P Q : MvPolynomial (Fin 8) K)
    (x y d e : Fin 8 → K)
    (h : ∀ t : K, eval (fun j ↦ x j + t * d j) P =
      eval (fun j ↦ y j + t * e j) Q) :
    eval x (directional d P) = eval y (directional e Q) := by
  have he : affineLine P x d = affineLine Q y e := by
    apply Polynomial.funext
    intro t
    simpa only [eval_affineLine] using h t
  simpa only [affineLine_one] using congrArg (fun F ↦ F.coeff 1) he

/-- Separate the linear rule and its first variation before clearing denominators. -/
theorem homogVF_dTab (P Q : MvPolynomial (Fin 8) K)
    (n d : Fin 8 → Polynomial K) :
    homogVF (dTab P Q) n d =
      homog (linear (grad P 0)) n d + Polynomial.X * homog (evalP Q) n d := by
  simp only [homogVF, dTab, eval_zero_vTab, homog, linear_eq_sum, grad, evalP,
    Polynomial.algebraMap_eq, add_mul, sum_add_distrib, mul_sum, mul_assoc]

theorem homog_coeff_zero (Q : (Fin 8 → K) → K) (n d : Fin 8 → Polynomial K) :
    (homog Q n d).coeff 0 =
      homog Q (fun j ↦ (n j).coeff 0) (fun j ↦ (d j).coeff 0) := by
  simp only [Polynomial.coeff_zero_eq_eval_zero]
  change (Polynomial.evalRingHom 0) (homog Q n d) = _
  simp only [homog, map_sum, map_mul, map_prod, map_sub, Polynomial.algebraMap_eq,
    Polynomial.coe_evalRingHom, Polynomial.eval_C, Algebra.algebraMap_self, RingHom.id_apply]

/-- Evaluation of the perturbation term needs only the constant coordinates. -/
theorem homog_coeff_zero_one {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q)
    (n d : Fin 8 → Polynomial K) (hd : ∀ j, (d j).coeff 0 = 1) :
    (homog (evalP Q) n d).coeff 0 = eval (fun j ↦ (n j).coeff 0) Q := by
  rw [homog_coeff_zero]
  have he : (fun j ↦ (d j).coeff 0) = 1 := funext hd
  rw [he, homog_one (multiAffine_evalP hQ)]
  rfl

theorem coeff_one_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial K) (hf : ∀ j ∈ s, (f j).coeff 0 = 1) :
    (∏ j ∈ s, f j).coeff 1 = ∑ j ∈ s, (f j).coeff 1 := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, sum_empty, Polynomial.coeff_one, one_ne_zero, ite_false]
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, Polynomial.mul_coeff_one,
      hf j (mem_insert_self _ _), ih (fun k hk ↦ hf k (mem_insert_of_mem hk))]
    have hz : (∏ k ∈ s, f k).coeff 0 = 1 := by
      simp only [Polynomial.coeff_zero_eq_eval_zero]
      change (Polynomial.evalRingHom 0) (∏ k ∈ s, f k) = 1
      rw [map_prod]
      exact prod_eq_one fun k hk ↦ (Polynomial.coeff_zero_eq_eval_zero (f k)).symm.trans
        (hf k (mem_insert_of_mem hk))
    rw [hz]
    ring

theorem homog_linear_product (c : Fin 8 → K) (n d : Fin 8 → Polynomial K) :
    homog (linear c) n d = ∑ j, Polynomial.C (c j) *
      (n j * ∏ k ∈ univ.erase j, d k) := by
  rw [homog_linear]
  apply sum_congr rfl
  intro j _
  congr 1
  rw [← mul_prod_erase univ _ (mem_univ j)]
  simp only [ite_true]
  congr 1
  exact prod_congr rfl fun k hk ↦ ite_eq_right (ne_of_mem_erase hk)

theorem coeff_zero_prod_one {ι : Type*} (s : Finset ι) (f : ι → Polynomial K)
    (hf : ∀ j ∈ s, (f j).coeff 0 = 1) : (∏ j ∈ s, f j).coeff 0 = 1 := by
  simp only [Polynomial.coeff_zero_eq_eval_zero]
  change (Polynomial.evalRingHom 0) (∏ j ∈ s, f j) = 1
  rw [map_prod]
  exact prod_eq_one fun j hj ↦ (Polynomial.coeff_zero_eq_eval_zero (f j)).symm.trans (hf j hj)

/-- First-order evaluation of a cleared linear residual at a solution. -/
theorem homog_linear_first (c : Fin 8 → K) (n d : Fin 8 → Polynomial K)
    (hd : ∀ j, (d j).coeff 0 = 1) (hc : ∑ j, c j * (n j).coeff 0 = 0) :
    (homog (linear c) n d).coeff 1 =
      ∑ j, c j * ((n j).coeff 1 - (n j).coeff 0 * (d j).coeff 1) := by
  rw [homog_linear_product, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.mul_coeff_one,
    coeff_zero_prod_one _ d (fun j _ ↦ hd j),
    coeff_one_prod _ d (fun j _ ↦ hd j), mul_one,
    sum_erase_eq_sub (mem_univ _)]
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← mul_assoc, ← sum_mul]
  rw [hc]
  ring

/-- The first-order cleared residual consists of the corrected linear residual
and evaluation of the perturbation on the unperturbed face. -/
theorem homogVF_dTab_first (P Q : MvPolynomial (Fin 8) K) (hQ : PolyMA Q)
    (n d : Fin 8 → Polynomial K) (hd : ∀ j, (d j).coeff 0 = 1)
    (hc : ∑ j, grad P 0 j * (n j).coeff 0 = 0) :
    (homogVF (dTab P Q) n d).coeff 1 =
      (∑ j, grad P 0 j * ((n j).coeff 1 - (n j).coeff 0 * (d j).coeff 1)) +
        eval (fun j ↦ (n j).coeff 0) Q := by
  rw [homogVF_dTab, Polynomial.coeff_add, homog_linear_first _ _ _ hd hc,
    Polynomial.coeff_X_mul, homog_coeff_zero_one hQ _ _ hd]

theorem homog_const (Q : (Fin 8 → K) → K) (x : Fin 8 → K) :
    homog Q (fun j ↦ Polynomial.C (x j)) (1 : Fin 8 → Polynomial K) =
      Polynomial.C (homog Q x 1) := by
  simp only [homog, map_sum, map_mul, map_prod, map_sub, Polynomial.algebraMap_eq,
    Algebra.algebraMap_self, RingHom.id_apply, Pi.one_apply, map_one]

theorem homogVF_dTab_const (P Q : MvPolynomial (Fin 8) K) (hQ : PolyMA Q)
    (x : Fin 8 → K) :
    homogVF (dTab P Q) (fun j ↦ Polynomial.C (x j)) 1 =
      Polynomial.C (∑ j, grad P 0 j * x j) + Polynomial.X * Polynomial.C (eval x Q) := by
  rw [homogVF_dTab, homog_const, homog_const, homog_one (linear_multiAffine _),
    homog_one (multiAffine_evalP hQ)]
  simp only [linear_eq_sum, evalP]
  congr 2
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Lower facets in the order used by the cleared pair table. -/
def lowerMask : Fin 4 → Fin 8 → Fin 16 :=
  ![![0,1,2,4,3,5,6,7], ![0,1,2,8,3,9,10,11],
    ![0,1,4,8,5,9,12,13], ![0,2,4,8,6,10,12,14]]

/-- Upper facets in increasing distinguished-direction order. -/
def upperMask : Fin 4 → Fin 8 → Fin 16 :=
  ![![1,3,5,9,7,11,13,15], ![2,3,6,10,7,11,14,15],
    ![4,5,6,12,7,13,14,15], ![8,9,10,12,11,13,14,15]]

def initialMask : Fin 11 → Fin 16 := ![0,1,2,4,8,3,5,9,6,10,12]

def LinearCube (c : Fin 8 → K) (x : Fin 16 → K) : Prop :=
  (∀ i : Fin 4, ∑ j, c j * x (lowerMask i j) = 0) ∧
    (∀ i : Fin 4, ∑ j, c j * x (upperMask i j) = 0)

omit [Field K] in
theorem lower_face_initial (x : Fin 16 → K) (i : Fin 4) :
    (fun j ↦ x (lowerMask i j)) = SymmetricOctic.lowerVecVal
      (fun k ↦ x (initialMask k)) (x (lowerMask i 7)) i := by
  fin_cases i <;> ext j <;> fin_cases j <;> rfl

/-- The two adjacent residuals, with the lower-face order reversed. -/
def AdjacentKernel (p q : K) (Qlo Qup : MvPolynomial (Fin 8) K) : Prop :=
  ∀ x : Fin 16 → K, LinearCube (O2Thm5Cases.segreVec p q 1) x → ∀ i : Fin 3,
    eval (fun j ↦ x (upperMask i.castSucc j)) Qup -
      eval (fun j ↦ x (upperMask i.succ j)) Qup +
    (![p,q,1] i) * (eval (fun j ↦ x (lowerMask (3 - i.castSucc) j)) Qlo -
      eval (fun j ↦ x (lowerMask (3 - i.succ) j)) Qlo) = 0

section Residual

variable {A : Type*} [CommRing A]

/-- Restoring the last pair in a lower cleared residual. -/
theorem lower_residual (V : Finset (Fin 8) → A) (z : Fin 11 → A) (t : A) (i : Fin 4) :
    homogVF V (SymmetricOctic.lowerVecVal z t i) 1 =
      t * lowerAG (homogVF V) z 1 i + lowerBG (homogVF V) z 1 i := by
  have he := homogVF_update_seven V (SymmetricOctic.lowerVecVal z 0 i)
    (1 : Fin 8 → A) t 1
  have hn : ∀ t : A, Function.update (SymmetricOctic.lowerVecVal z 0 i) 7 t =
      SymmetricOctic.lowerVecVal z t i := by
    intro t; fin_cases i <;> ext j <;> fin_cases j <;> simp [SymmetricOctic.lowerVecVal]
  have hd : Function.update (1 : Fin 8 → A) 7 0 = SymmetricOctic.lowerVecVal 1 0 i := by
    fin_cases i <;> ext j <;> fin_cases j <;> simp [SymmetricOctic.lowerVecVal]
  have h1 : Function.update (1 : Fin 8 → A) 7 1 = 1 := by ext j; simp
  have h2 : SymmetricOctic.lowerVecVal (1 : Fin 11 → A) 1 i = 1 := by
    fin_cases i <;> ext j <;> fin_cases j <;> rfl
  simpa only [hn, hd, h1, h2, Pi.one_apply, one_mul,
    lowerAG, lowerBG] using he

/-- Restoring the last pair in an upper cleared residual. -/
theorem upper_residual (Vl Vu : Finset (Fin 8) → A) (z : Fin 11 → A)
    (t : A) (i : Fin 4) :
    homogVF Vu (upperNG (homogVF Vl) z 1 t i) (upperDG (homogVF Vl) z 1 1 i) =
      t * O2Thm12Pair.upperAG2 (homogVF Vl) (homogVF Vu) z 1 i +
        O2Thm12Pair.upperBG2 (homogVF Vl) (homogVF Vu) z 1 i := by
  have he := homogVF_update_seven Vu (upperNG (homogVF Vl) z 1 0 i)
    (upperDG (homogVF Vl) z 1 1 i) t 1
  have hn : ∀ t : A, Function.update (upperNG (homogVF Vl) z 1 0 i) 7 t =
      upperNG (homogVF Vl) z 1 t i := by
    intro t; fin_cases i <;> ext j <;> fin_cases j <;> simp [upperNG]
  have hd : ∀ t : A, Function.update (upperDG (homogVF Vl) z 1 1 i) 7 t =
      upperDG (homogVF Vl) z 1 t i := by
    intro t; fin_cases i <;> ext j <;> fin_cases j <;> simp [upperDG]
  simpa only [hn, hd, one_mul, O2Thm12Pair.upperAG2, O2Thm12Pair.upperBG2] using he

end Residual

def lowerJetA (P Q : MvPolynomial (Fin 8) K) (z : Fin 11 → K) (i : Fin 4) : Polynomial K :=
  lowerAG (homogVF (dTab P Q)) (fun j ↦ Polynomial.C (z j)) 1 i

def lowerJetB (P Q : MvPolynomial (Fin 8) K) (z : Fin 11 → K) (i : Fin 4) : Polynomial K :=
  lowerBG (homogVF (dTab P Q)) (fun j ↦ Polynomial.C (z j)) 1 i

/-- Lower solves have unit constant pivot; their correction is minus the
perturbation evaluated at the completed lower face. -/
theorem lower_first (P Q : MvPolynomial (Fin 8) K) (hQ : PolyMA Q)
    (h7 : grad P 0 7 = 1) (z : Fin 11 → K) (i : Fin 4) (t : K)
    (ht : ∑ j, grad P 0 j * SymmetricOctic.lowerVecVal z t i j = 0) :
    (lowerJetA P Q z i).coeff 0 = 1 ∧ (lowerJetB P Q z i).coeff 0 = -t ∧
      (lowerJetB P Q z i).coeff 1 + t * (lowerJetA P Q z i).coeff 1 =
        eval (SymmetricOctic.lowerVecVal z t i) Q := by
  have ha : (lowerJetA P Q z i).coeff 0 = 1 := by
    fin_cases i <;>
      simp [lowerJetA, lowerAG, homogVF_dTab, homog_coeff_zero, homog_linear,
        SymmetricOctic.lowerVecVal, Fin.prod_univ_eight, h7]
  have he := lower_residual (dTab P Q) (fun j ↦ Polynomial.C (z j)) (Polynomial.C t) i
  have hn : (fun j ↦ Polynomial.C (SymmetricOctic.lowerVecVal z t i j)) =
      SymmetricOctic.lowerVecVal (fun j ↦ Polynomial.C (z j)) (Polynomial.C t) i := by
    fin_cases i <;> ext j <;> fin_cases j <;> rfl
  rw [← hn, homogVF_dTab_const P Q hQ, ht] at he
  change _ = Polynomial.C t * lowerJetA P Q z i + lowerJetB P Q z i at he
  have h0 := congrArg (fun F : Polynomial K ↦ F.coeff 0) he
  have h1 := congrArg (fun F : Polynomial K ↦ F.coeff 1) he
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
    Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_mul, ha, mul_one,
    ite_true, one_ne_zero, ite_false, zero_add] at h0 h1
  exact ⟨ha, by linear_combination -h0, by linear_combination -h1⟩

theorem homogVF_dTab_zero (P Q : MvPolynomial (Fin 8) K)
    (n d : Fin 8 → Polynomial K) (hd : ∀ j, (d j).coeff 0 = 1) :
    (homogVF (dTab P Q) n d).coeff 0 = ∑ j, grad P 0 j * (n j).coeff 0 := by
  rw [homogVF_dTab, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero,
    add_zero, homog_coeff_zero]
  have he : (fun j ↦ (d j).coeff 0) = 1 := funext hd
  rw [he, homog_one (linear_multiAffine _), linear_eq_sum]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

def upperJetR (Plo Pup Qlo Qup : MvPolynomial (Fin 8) K) (x : Fin 16 → K)
    (i : Fin 4) : Polynomial K :=
  homogVF (dTab Pup Qup)
    (upperNG (homogVF (dTab Plo Qlo)) (fun j ↦ Polynomial.C (x (initialMask j))) 1
      (Polynomial.C (x 15)) i)
    (upperDG (homogVF (dTab Plo Qlo)) (fun j ↦ Polynomial.C (x (initialMask j))) 1 1 i)

def faceResidual (p q : K) (Qlo Qup : MvPolynomial (Fin 8) K) (x : Fin 16 → K)
    (i : Fin 4) : K :=
  let f := fun j ↦ eval (fun k ↦ x (lowerMask j k)) Qlo
  eval (fun j ↦ x (upperMask i j)) Qup -
    ![f 0 + q * f 1 + p * f 2, f 0 + q * f 1 + p * f 3,
      f 0 + q * f 2 + p * f 3, f 1 + q * f 2 + p * f 3] i

/-- Exact first-order evaluation on the four upper facets. -/
theorem upper_first (Plo Pup Qlo Qup : MvPolynomial (Fin 8) K)
    (hl : PolyMA Qlo) (hu : PolyMA Qup) (p q : K)
    (hgl : grad Plo 0 = O2Thm5Cases.segreVec p q 1)
    (hgu : grad Pup 0 = O2Thm5Cases.segreVec p q 1)
    (x : Fin 16 → K) (hx : LinearCube (O2Thm5Cases.segreVec p q 1) x) (i : Fin 4) :
    (upperJetR Plo Pup Qlo Qup x i).coeff 0 = 0 ∧
      (upperJetR Plo Pup Qlo Qup x i).coeff 1 = faceResidual p q Qlo Qup x i := by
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
      faceResidual, Polynomial.coeff_one] <;>
    simp [lowerMask, upperMask, lowerJetA, lowerJetB, H] at e0 e1 e2 e3 ⊢
  · linear_combination -e0 - q * e1 - p * e2
  · linear_combination -e0 - q * e1 - p * e3
  · linear_combination -e0 - q * e2 - p * e3
  · linear_combination -e1 - q * e2 - p * e3

theorem upper_pivot_zero (Plo Pup Qlo Qup : MvPolynomial (Fin 8) K)
    (hl7 : grad Plo 0 7 = 1) (hu7 : grad Pup 0 7 = 1) (z : Fin 11 → K) (i : Fin 4) :
    (O2Thm12Pair.upperAG2 (homogVF (dTab Plo Qlo)) (homogVF (dTab Pup Qup))
      (fun j ↦ Polynomial.C (z j)) 1 i).coeff 0 = 1 := by
  have ha (l : Fin 4) : (lowerAG (homogVF (dTab Plo Qlo))
      (fun j ↦ Polynomial.C (z j)) 1 l).coeff 0 = 1 := by
    fin_cases l <;>
      simp [lowerAG, homogVF_dTab, homog_coeff_zero, homog_linear,
        SymmetricOctic.lowerVecVal, Fin.prod_univ_eight, hl7]
  simp only [O2Thm12Pair.upperAG2, homogVF_dTab, Polynomial.coeff_add,
    Polynomial.coeff_X_mul_zero, add_zero, homog_linear]
  fin_cases i <;> simp [upperNG, upperDG, ha, Fin.prod_univ_eight, hu7]

/-- A cross can be computed using residuals at any common top coordinate. -/
theorem cross_upper_residual {A : Type*} [CommRing A] (Vl Vu : Finset (Fin 8) → A)
    (z : Fin 11 → A) (t : A) (i j : Fin 4) :
    O2Thm12Pair.crossG2 (homogVF Vl) (homogVF Vu) z 1 i j =
      homogVF Vu (upperNG (homogVF Vl) z 1 t i) (upperDG (homogVF Vl) z 1 1 i) *
        O2Thm12Pair.upperAG2 (homogVF Vl) (homogVF Vu) z 1 j -
      homogVF Vu (upperNG (homogVF Vl) z 1 t j) (upperDG (homogVF Vl) z 1 1 j) *
        O2Thm12Pair.upperAG2 (homogVF Vl) (homogVF Vu) z 1 i := by
  rw [upper_residual, upper_residual, O2Thm12Pair.crossG2]
  ring

/-- The exact adjacent-difference equation follows from the semantic pair operator. -/
theorem adjacent_of_DL2 (Plo Pup Qlo Qup : MvPolynomial (Fin 8) K)
    (hl : PolyMA Qlo) (hu : PolyMA Qup) (p q : K)
    (hgl : grad Plo 0 = O2Thm5Cases.segreVec p q 1)
    (hgu : grad Pup 0 = O2Thm5Cases.segreVec p q 1)
    (hDL : ∀ j m, DL2 Plo Pup Qlo Qup j m = 0) : AdjacentKernel p q Qlo Qup := by
  intro x hx i
  have hR := upper_first Plo Pup Qlo Qup hl hu p q hgl hgu x hx
  have he (j : Fin 4) : faceResidual p q Qlo Qup x 0 = faceResidual p q Qlo Qup x j := by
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
    simp [faceResidual] at h ⊢ <;> linear_combination h

/-- Extend two adjacent upper faces by solving the three remaining lower equations.
Only the zero half of `w` is used. -/
def projectCube (p q : K) (i : Fin 3) (y w : Fin 8 → K) : Fin 16 → K :=
  ![(let a := -(q*y 0 + p*w 0 + y 1 + q*y 2 + p*w 2 + y 4) / (p*q)
     let b := -(q*y 0 + p*w 0 + y 1 + q*y 3 + p*w 3 + y 5) / (p*q)
     let c := -(q*y 0 + p*a + p*q*b + y 2 + q*y 3 + y 6) / p
     ![0,y 0,w 0,y 1,a,y 2,w 2,y 4,b,y 3,w 3,y 5,c,y 6,w 6,y 7]),
    (let a := -(p*q*w 0 + p*y 0 + p*y 2 + q*w 1 + y 1 + y 4) / q
     let b := -(p*w 0 + p*w 3 + q*y 0 + q*y 3 + y 2 + y 6) / (p*q)
     let c := -(q*a + p*y 0 + p*q*b + y 1 + p*y 3 + y 5) / q
     ![0,a,y 0,y 1,w 0,w 1,y 2,y 4,b,c,y 3,y 5,w 3,w 5,y 6,y 7]),
    (let a := -(p*q*w 0 + p*y 0 + p*y 3 + q*w 1 + y 1 + y 5) / q
     let b := -(p*q*w 0 + p*y 0 + p*y 3 + q*w 2 + y 2 + y 6) / q
     let c := -(q*a + p*b + p*q*y 0 + q*y 1 + p*y 2 + y 4)
     ![0,a,b,c,y 0,y 1,y 2,y 4,w 0,w 1,w 2,w 4,y 3,y 5,y 6,y 7])] i

def projectLo (p q : K) : Fin 3 → Fin 4 → K :=
  ![![0,0,0,-p⁻¹], ![0,0,-q⁻¹,0], ![0,-1,0,0]]

def projectUp (p q : K) : Fin 3 → Fin 4 → K :=
  ![![0,-1,-1,-1], ![-p/q,0,-1,-1], ![-q,-q,0,-1]]

/-- All eight projection equations reduce to the face equation and equality of
weighted sums on the zero halves. -/
theorem project_rows (p q : K) (hp : p ≠ 0) (hq : q ≠ 0) (i : Fin 3)
    (y w : Fin 8 → K) :
    (∀ l : Fin 4, (∑ j, O2Thm5Cases.segreVec p q 1 j * projectCube p q i y w (lowerMask l j)) =
      projectLo p q i l * ∑ j ∈ cutB i, O2Thm5Cases.segreVec p q 1 j * (y j - w j)) ∧
    (∀ l : Fin 4, (∑ j, O2Thm5Cases.segreVec p q 1 j * projectCube p q i y w (upperMask l j)) =
      (∑ j, O2Thm5Cases.segreVec p q 1 j * y j) +
        projectUp p q i l * ∑ j ∈ cutB i, O2Thm5Cases.segreVec p q 1 j * (y j - w j)) := by
  fin_cases i <;> constructor <;> intro l <;> fin_cases l <;>
    simp [projectCube, projectLo, projectUp, lowerMask, upperMask, cutB,
      O2Thm5Cases.segreVec, Fin.sum_univ_eight] <;> field_simp <;> ring

theorem project_solution (p q : K) (hp : p ≠ 0) (hq : q ≠ 0) (i : Fin 3)
    (y w : Fin 8 → K) (hy : ∑ j, O2Thm5Cases.segreVec p q 1 j * y j = 0)
    (hw : ∑ j ∈ cutB i, O2Thm5Cases.segreVec p q 1 j * (y j - w j) = 0) :
    LinearCube (O2Thm5Cases.segreVec p q 1) (projectCube p q i y w) := by
  obtain ⟨hl, hu⟩ := project_rows p q hp hq i y w
  exact ⟨fun l ↦ by rw [hl l, hw, mul_zero], fun l ↦ by rw [hu l, hy, hw, mul_zero, add_zero]⟩

theorem project_faces (p q : K) (i : Fin 3) (y w : Fin 8 → K) :
    (fun j ↦ projectCube p q i y w (upperMask i.castSucc j)) = y ∧
    (fun j ↦ projectCube p q i y w (upperMask i.succ j)) =
      (fun j ↦ if j ∈ cutB i then w j else y j) := by
  fin_cases i <;> constructor <;> ext j <;> fin_cases j <;>
    simp [projectCube, upperMask, cutB]

def rawD (p : K) : Fin 3 → Fin 8 → K :=
  ![![0,1,0,0,-1,-1,0,1], ![0,0,1,0,-p,0,-1,p], ![0,0,0,1,0,-p,-p,p^2]]

def cubeDirection (p : K) : Fin 3 → Fin 16 → K :=
  ![![0,0,0,1,0,0,0,-1,0,0,0,-1,0,0,0,1],
    ![0,0,0,0,0,0,1,-p,0,0,0,0,0,0,-1,p],
    ![0,0,0,0,0,0,0,0,0,0,0,0,1,-p,-p,p^2]]

theorem cubeDirection_solution (p q : K) (i : Fin 3) :
    LinearCube (O2Thm5Cases.segreVec p q 1) (cubeDirection p i) := by
  fin_cases i <;> constructor <;> intro l <;> fin_cases l <;>
    simp [O2Thm5Cases.segreVec, cubeDirection, lowerMask,
      upperMask, Fin.sum_univ_eight] <;> ring

theorem cubeDirection_faces (p : K) (i : Fin 3) :
    ((fun j ↦ cubeDirection p i (upperMask i.castSucc j)) = rawD p i ∧
      (fun j ↦ cubeDirection p i (upperMask i.succ j)) = rawD p i) ∧
    ((fun j ↦ cubeDirection p i (lowerMask (3 - i.castSucc) j)) = 0 ∧
      (fun j ↦ cubeDirection p i (lowerMask (3 - i.succ) j)) = 0) := by
  fin_cases i <;> constructor <;> constructor <;> ext j <;> fin_cases j <;>
    simp [cubeDirection, rawD, upperMask, lowerMask]

theorem LinearCube.add_smul {c : Fin 8 → K} {x d : Fin 16 → K}
    (hx : LinearCube c x) (hd : LinearCube c d) (t : K) :
    LinearCube c (fun j ↦ x j + t * d j) := by
  constructor <;> intro i
  · simp only [mul_add, sum_add_distrib, mul_left_comm (c _), ← mul_sum, hx.1 i, hd.1 i,
      mul_zero, add_zero]
  · simp only [mul_add, sum_add_distrib, mul_left_comm (c _), ← mul_sum, hx.2 i, hd.2 i,
      mul_zero, add_zero]

/-- Constant terms in a difference disappear on taking the line coefficient. -/
theorem directional_eq_of_line_offset [Infinite K] (Q : MvPolynomial (Fin 8) K)
    (x y d : Fin 8 → K) (r : K)
    (h : ∀ t : K, eval (fun j ↦ x j + t * d j) Q -
      eval (fun j ↦ y j + t * d j) Q + r = 0) :
    eval x (directional d Q) = eval y (directional d Q) := by
  have he : affineLine Q x d - affineLine Q y d + Polynomial.C r = 0 := by
    apply Polynomial.funext
    intro t
    simpa only [Polynomial.eval_add, Polynomial.eval_sub, eval_affineLine,
      Polynomial.eval_C, Polynomial.eval_zero] using h t
  have hc := congrArg (fun F : Polynomial K ↦ F.coeff 1) he
  simpa only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C,
    Polynomial.coeff_zero, one_ne_zero, ite_false, add_zero, affineLine_one,
    sub_eq_zero] using hc

/-- Projection followed by the two independent line variations. -/
theorem mixed_on_hyperplane [Infinite K] (p q : K) (hp : p ≠ 0) (hq : q ≠ 0)
    (Qlo Qup : MvPolynomial (Fin 8) K) (hK : AdjacentKernel p q Qlo Qup)
    (i : Fin 3) (y b : Fin 8 → K)
    (hy : ∑ j, O2Thm5Cases.segreVec p q 1 j * y j = 0)
    (hs : ∀ j, j ∉ cutB i → b j = 0)
    (hb : ∑ j ∈ cutB i, O2Thm5Cases.segreVec p q 1 j * b j = 0) :
    eval y (directional b (directional (rawD p i) Qup)) = 0 := by
  let c := O2Thm5Cases.segreVec p q 1
  have hsum : ∑ j, c j * b j = 0 := by
    rw [← sum_subset (subset_univ (cutB i)) (fun j _ hj ↦ by rw [hs j hj, mul_zero])]
    exact hb
  have hv (s : K) : eval (fun j ↦ y j + s * b j) (directional (rawD p i) Qup) =
      eval y (directional (rawD p i) Qup) := by
    let ys : Fin 8 → K := fun j ↦ y j + s * b j
    have hys : ∑ j, c j * ys j = 0 := by
      simp only [ys, mul_add, sum_add_distrib, mul_left_comm (c _), ← mul_sum, hsum,
        mul_zero, add_zero]
      exact hy
    have hw : ∑ j ∈ cutB i, c j * (ys j - y j) = 0 := by
      simp only [ys, add_sub_cancel_left, mul_left_comm (c _), ← mul_sum]
      change s * (∑ j ∈ cutB i, O2Thm5Cases.segreVec p q 1 j * b j) = 0
      rw [hb, mul_zero]
    let x := projectCube p q i ys y
    have hx := project_solution p q hp hq i ys y hys hw
    have hf := project_faces p q i ys y
    have hf0 (j) : x (upperMask i.castSucc j) = ys j := congrFun hf.1 j
    have hf1 (j) : x (upperMask i.succ j) = y j := by
      rw [show x (upperMask i.succ j) = _ from congrFun hf.2 j]
      by_cases hj : j ∈ cutB i
      · simp [hj]
      · simp [hj, ys, hs j hj]
    have hd := cubeDirection_faces p i
    have du (j) := congrFun hd.1.1 j
    have dv (j) := congrFun hd.1.2 j
    have dl (j) := congrFun hd.2.1 j
    have dr (j) := congrFun hd.2.2 j
    apply directional_eq_of_line_offset Qup ys y (rawD p i)
      ((![p,q,1] i) * (eval (fun j ↦ x (lowerMask (3 - i.castSucc) j)) Qlo -
        eval (fun j ↦ x (lowerMask (3 - i.succ) j)) Qlo))
    intro t
    have ht := hK (fun j ↦ x j + t * cubeDirection p i j)
      (hx.add_smul (cubeDirection_solution p q i) t) i
    simpa only [hf0, hf1, du, dv, dl, dr, Pi.zero_apply, mul_zero, add_zero] using ht
  have he := directional_eq_of_line_eq (directional (rawD p i) Qup)
    (directional (rawD p i) Qup) y y b 0 (by simpa using hv)
  simpa [directional] using he

/-- The weighted differences generating the tangent space of the zero half. -/
def rawB (c : Fin 8 → K) (h j : Fin 8) : Fin 8 → K :=
  fun k ↦ (if k = h then c j else 0) - (if k = j then c h else 0)

theorem rawB_supported (c : Fin 8 → K) (i : Fin 3) (h j : Fin 8)
    (hh : h ∈ cutB i) (hj : j ∈ cutB i) :
    (∀ k, k ∉ cutB i → rawB c h j k = 0) ∧
      (∑ k ∈ cutB i, c k * rawB c h j k) = 0 := by
  constructor
  · intro k hk
    simp [rawB, show k ≠ h by rintro rfl; exact hk hh,
      show k ≠ j by rintro rfl; exact hk hj]
  · simp [rawB, mul_sub, sum_sub_distrib, mul_ite, hh, hj, mul_comm]

/-- Diagonal change of polynomial coordinates. -/
def diagonal (a : Fin 8 → K) (Q : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  eval₂ C (fun j ↦ C (a j) * X j) Q

theorem eval_diagonal (a x : Fin 8 → K) (Q : MvPolynomial (Fin 8) K) :
    eval x (diagonal a Q) = eval (fun j ↦ a j * x j) Q := by
  rw [diagonal, eval_eval₂]
  have hc : (eval x).comp C = RingHom.id K := by ext; simp
  simp only [hc, map_mul, eval_C, eval_X, eval₂_id]

theorem diagonal_recover (a : Fin 8 → K) {Q : MvPolynomial (Fin 8) K}
    (hQ : PolyMA Q) : diagonal a Q = Multiaffine.polynomial
      (fun S ↦ Q.coeff (Multiaffine.squarefreeExponent S) * ∏ j ∈ S, a j) := by
  conv_lhs => rw [← Multiaffine.polynomial_recover Q hQ]
  simp only [diagonal, Multiaffine.polynomial, eval₂_sum, eval₂_mul,
    eval₂_C, eval₂_prod, eval₂_X, prod_mul_distrib, ← map_prod,
    Multiaffine.recover]
  simp only [map_mul, mul_assoc]

theorem diagonal_polyMA (a : Fin 8 → K) {Q : MvPolynomial (Fin 8) K}
    (hQ : PolyMA Q) : PolyMA (diagonal a Q) := by
  rw [diagonal_recover a hQ]
  exact Multiaffine.degreeOf_polynomial_le_one _

theorem diagonal_homogeneous (a : Fin 8 → K) {Q : MvPolynomial (Fin 8) K} {k : ℕ}
    (hQ : Q.IsHomogeneous k) : (diagonal a Q).IsHomogeneous k := by
  simpa only [diagonal, one_mul] using hQ.eval₂ C (fun j ↦ C (a j) * X j)
    (fun _ ↦ isHomogeneous_C _ _) (fun j ↦ isHomogeneous_C_mul_X _ _)

theorem diagonal_injective [Infinite K] (a : Fin 8 → K) (ha : ∀ j, a j ≠ 0)
    {Q : MvPolynomial (Fin 8) K} (h : diagonal a Q = 0) : Q = 0 := by
  apply MvPolynomial.funext
  intro x
  have he := congrArg (eval (fun j ↦ (a j)⁻¹ * x j)) h
  simpa [eval_diagonal, ha, ← mul_assoc] using he

theorem directional_rawB (c : Fin 8 → K) (h j : Fin 8) (Q : MvPolynomial (Fin 8) K) :
    directional (rawB c h j) Q = C (c j) * pderiv h Q - C (c h) * pderiv j Q := by
  have hf (k l : Fin 8) (a : K) :
      (C (if k = l then a else 0) : MvPolynomial (Fin 8) K) =
        if k = l then C a else 0 := by split_ifs <;> simp
  simp only [directional, rawB, map_sub, sub_mul, sum_sub_distrib, hf,
    ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

theorem directional_smul (a : K) (d : Fin 8 → K) (Q : MvPolynomial (Fin 8) K) :
    directional (fun j ↦ a * d j) Q = C a * directional d Q := by
  simp only [directional, map_mul, mul_assoc, mul_sum]

theorem directional_C_mul (a : K) (d : Fin 8 → K) (Q : MvPolynomial (Fin 8) K) :
    directional d (C a * Q) = C a * directional d Q := by
  simp only [directional, pderiv_C_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem directional_diagonal [Infinite K] (a d : Fin 8 → K) (Q : MvPolynomial (Fin 8) K) :
    directional d (diagonal a Q) = diagonal a (directional (fun j ↦ a j * d j) Q) := by
  apply MvPolynomial.funext
  intro x
  rw [eval_diagonal]
  apply directional_eq_of_line_eq (diagonal a Q) Q x (fun j ↦ a j * x j)
    d (fun j ↦ a j * d j)
  intro t
  rw [eval_diagonal]
  apply congrArg (fun v : Fin 8 → K ↦ eval v Q)
  funext j
  ring

theorem segre_support (p q : K) (hp : p ≠ 0) (hq : q ≠ 0) :
    ∀ j, O2Thm5Cases.segreVec p q 1 j ≠ 0 := by
  intro j
  fin_cases j <;> simp [O2Thm5Cases.segreVec, hp, hq]

/-- The precise parameter and coordinate rescaling of both mixed directions. -/
theorem mixed_rescale [Infinite K] (p q : K) (hp : p ≠ 0) (hq : q ≠ 0)
    (Q : MvPolynomial (Fin 8) K) (i : Fin 3) (h j : Fin 8) :
    let c := O2Thm5Cases.segreVec p q 1
    let a := fun k ↦ (c k)⁻¹
    directional (rawB (fun _ ↦ 1) h j)
      (directional (cutD q⁻¹ (p*q⁻¹) i) (diagonal a Q)) =
    diagonal a (C ((c h * c j)⁻¹) * (C (![q⁻¹,p⁻¹,(p*q)⁻¹] i) *
      directional (rawB c h j) (directional (rawD p i) Q))) := by
  let c := O2Thm5Cases.segreVec p q 1
  let a := fun k ↦ (c k)⁻¹
  have hc : ∀ j, c j ≠ 0 := segre_support p q hp hq
  have hd : (fun k ↦ a k * cutD q⁻¹ (p*q⁻¹) i k) =
      (fun k ↦ (![q⁻¹,p⁻¹,(p*q)⁻¹] i) * rawD p i k) := by
    fin_cases i <;> ext k <;> fin_cases k <;>
      simp [a, c, O2Thm5Cases.segreVec, cutD, rawD] <;> field_simp
  have hb : (fun k ↦ a k * rawB (fun _ ↦ 1) h j k) =
      (fun k ↦ (c h * c j)⁻¹ * rawB c h j k) := by
    by_cases hhj : h = j
    · subst j
      simp [rawB]
    ext k
    by_cases hk : k = h
    · subst k
      simp [rawB, a, hhj]
      field_simp [hc]
    by_cases hj : k = j
    · subst k
      simp [rawB, a, Ne.symm hhj]
      field_simp [hc]
    · simp [rawB, hk, hj]
  change directional _ (directional _ (diagonal a Q)) = _
  rw [directional_diagonal, directional_diagonal, hd, hb,
    directional_smul, directional_smul, directional_C_mul]

/-- Every upper perturbation in the adjacent kernel vanishes in degree at least four. -/
theorem upper_zero_of_adjacent [CharZero K] (p q : K) (hp : p ≠ 0) (hq : q ≠ 0)
    (Qlo Qup : MvPolynomial (Fin 8) K) {k : ℕ} (hk : 4 ≤ k)
    (hmu : PolyMA Qup) (hhu : Qup.IsHomogeneous k) (hK : AdjacentKernel p q Qlo Qup) :
    Qup = 0 := by
  let c := O2Thm5Cases.segreVec p q 1
  let a := fun j ↦ (c j)⁻¹
  have hc : ∀ j, c j ≠ 0 := segre_support p q hp hq
  have hcut : CutKernel q⁻¹ (p*q⁻¹) (diagonal a Qup) := by
    apply cutKernel_of_hyperplane hk (diagonal_polyMA a hmu) (diagonal_homogeneous a hhu)
      (c := fun _ ↦ 1) (fun _ ↦ one_ne_zero)
    intro i h hh j hj y hy
    obtain ⟨hs, hb⟩ := rawB_supported c i h j hh hj
    have hhy : ∑ l, c l * (a l * y l) = 0 := by
      simp only [a, ← mul_assoc, mul_inv_cancel₀ (hc _), one_mul]
      simpa using hy
    have hz := mixed_on_hyperplane p q hp hq Qlo Qup hK i
      (fun l ↦ a l * y l) (rawB c h j) hhy hs hb
    have he := mixed_rescale p q hp hq Qup i h j
    have hn : eval y (directional (rawB (fun _ ↦ 1) h j)
        (directional (cutD q⁻¹ (p*q⁻¹) i) (diagonal a Qup))) = 0 := by
      rw [he, eval_diagonal]
      dsimp only [a, c] at hz
      simp only [map_mul, eval_C, hz, mul_zero]
    simpa only [directional_rawB, map_one, one_mul] using hn
  apply diagonal_injective a (fun j ↦ inv_ne_zero (hc j))
  exact cutKernel_zero (inv_ne_zero hq) (mul_ne_zero hp (inv_ne_zero hq)) hk
    (diagonal_polyMA a hmu) (diagonal_homogeneous a hhu) hcut

/-- Complement all three local bits. -/
def reversePoly (Q : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K := rename Fin.rev Q

theorem reverse_polyMA {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q) : PolyMA (reversePoly Q) := by
  intro j
  simpa only [reversePoly, Fin.rev_rev] using
    (degreeOf_rename_of_injective (p := Q) Fin.rev_injective j.rev).le.trans (hQ j.rev)

omit [Field K] in
theorem reverse_faces (x : Fin 16 → K) (i : Fin 4) :
    ((fun j ↦ x ((lowerMask i j).rev)) = fun j ↦ x (upperMask (3 - i) j.rev)) ∧
    ((fun j ↦ x ((upperMask i j).rev)) = fun j ↦ x (lowerMask (3 - i) j.rev)) := by
  fin_cases i <;> constructor <;> ext j <;> fin_cases j <;>
    simp [lowerMask, upperMask, Fin.rev]

theorem reverse_linear (p q : K) (hp : p ≠ 0) (hq : q ≠ 0) (y : Fin 8 → K) :
    (∑ j, O2Thm5Cases.segreVec p q 1 j * y j.rev) =
      p*q * ∑ j, O2Thm5Cases.segreVec p⁻¹ q⁻¹ 1 j * y j := by
  simp [O2Thm5Cases.segreVec, Fin.sum_univ_eight, Fin.rev]
  field_simp
  ring

/-- Complementation swaps lower and upper facets and inverts the parameters. -/
theorem LinearCube.reverse (p q : K) (hp : p ≠ 0) (hq : q ≠ 0) {x : Fin 16 → K}
    (hx : LinearCube (O2Thm5Cases.segreVec p⁻¹ q⁻¹ 1) x) :
    LinearCube (O2Thm5Cases.segreVec p q 1) (fun j ↦ x j.rev) := by
  constructor <;> intro i
  · have hf (j) := congrFun (reverse_faces x i).1 j
    simp only [hf]
    rw [reverse_linear p q hp hq (fun j ↦ x (upperMask (3 - i) j)), hx.2 (3 - i), mul_zero]
  · have hf (j) := congrFun (reverse_faces x i).2 j
    simp only [hf]
    rw [reverse_linear p q hp hq (fun j ↦ x (lowerMask (3 - i) j)), hx.1 (3 - i), mul_zero]

/-- Reversal is used on the linear adjacent equations themselves. -/
theorem AdjacentKernel.reverse (p q : K) (hp : p ≠ 0) (hq : q ≠ 0)
    {Qlo Qup : MvPolynomial (Fin 8) K} (hK : AdjacentKernel p q Qlo Qup) :
    AdjacentKernel p⁻¹ q⁻¹ (reversePoly Qup) (reversePoly Qlo) := by
  intro x hx i
  have hl (l : Fin 4) : eval (fun j ↦ x ((lowerMask l j).rev)) Qlo =
      eval (fun j ↦ x (upperMask (3 - l) j)) (reversePoly Qlo) := by
    rw [reversePoly, eval_rename]
    exact congrArg (fun f : Fin 8 → K ↦ eval f Qlo) (reverse_faces x l).1
  have hu (l : Fin 4) : eval (fun j ↦ x ((upperMask l j).rev)) Qup =
      eval (fun j ↦ x (lowerMask (3 - l) j)) (reversePoly Qup) := by
    rw [reversePoly, eval_rename]
    exact congrArg (fun f : Fin 8 → K ↦ eval f Qup) (reverse_faces x l).2
  have ho := hK (fun j ↦ x j.rev) (hx.reverse p q hp hq) i
  simp only [hl, hu] at ho
  fin_cases i <;> norm_num at ho ⊢
  · linear_combination (norm := (field_simp; ring)) p⁻¹ * ho
  · linear_combination (norm := (field_simp; ring)) q⁻¹ * ho
  · linear_combination ho

/-- Both sides vanish, uniformly throughout the nonzero parameter torus. -/
theorem pair_zero_of_adjacent [CharZero K] (p q : K) (hp : p ≠ 0) (hq : q ≠ 0)
    (Qlo Qup : MvPolynomial (Fin 8) K) {k : ℕ} (hk : 4 ≤ k)
    (hml : PolyMA Qlo) (hmu : PolyMA Qup) (hhl : Qlo.IsHomogeneous k) (hhu : Qup.IsHomogeneous k)
    (hK : AdjacentKernel p q Qlo Qup) : Qlo = 0 ∧ Qup = 0 := by
  have hz := upper_zero_of_adjacent p⁻¹ q⁻¹ (inv_ne_zero hp) (inv_ne_zero hq)
    (reversePoly Qup) (reversePoly Qlo) hk (reverse_polyMA hml) hhl.rename_isHomogeneous
    (hK.reverse p q hp hq)
  exact ⟨(rename_eq_zero_iff_of_injective Qlo Fin.rev_injective).mp hz,
    upper_zero_of_adjacent p q hp hq Qlo Qup hk hmu hhu hK⟩

/-- The symbolic first jet evaluated at an arbitrary parameter valuation. -/
theorem grad_of_segre2F (θ : ℕ → K) (P : MvPolynomial (Fin 8) K)
    (h : ∀ v, grad P 0 v = TropicalCross.FPoly.eval (segre2F v) θ) :
    grad P 0 = O2Thm5Cases.segreVec (θ 256) (θ 257) 1 := by
  funext v
  rw [h v]
  fin_cases v <;> simp [segre2F, O2Thm5Cases.segreVec, TropicalCross.FPoly.eval, TropicalCross.FMono.eval]

/-- Unconditional high-degree pair kernels, uniformly on the parameter torus.
This replaces the five degree-specific pair certificates `PP4` through `PP8`. -/
theorem pairKerHi_uniform [CharZero K] : O2Thm12PairA.PairKerHi (K := K) := by
  intro θ k hk _ hpq Plo Pup hgl hgu
  refine ⟨[], by simp, ?_⟩
  intro Qlo Qup hhl hhu hml hmu hDL _
  have hp := (mul_ne_zero_iff.mp hpq).1
  have hq := (mul_ne_zero_iff.mp hpq).2
  exact pair_zero_of_adjacent (θ 256) (θ 257) hp hq Qlo Qup hk hml hmu hhl hhu
    (adjacent_of_DL2 Plo Pup Qlo Qup hml hmu (θ 256) (θ 257)
      (grad_of_segre2F θ Plo hgl) (grad_of_segre2F θ Pup hgu) hDL)

end

end IntegrableSystems.CubeType.O2UniformQuartic
