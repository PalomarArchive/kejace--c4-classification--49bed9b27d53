module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18SecondConst

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2PairTable
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

theorem eval_sp2Bc (l : Fin 4 → K) (κ β : Fin 2 → Fin 2 → K) (i : Fin 4) (z : Fin 11 → K) :
    eval z (sp2Bc l κ β i) = sp2C β (t48wv z i)
      (fun k ↦ t48SV l ![0, 0, 0] κ (lowerVecVal z 0 (upLow i k)))
      (fun k ↦ t48linV l (lowerVecVal z 0 (upLow i k))) := by
  rw [sp2Bc, show (eval z : MvPolynomial (Fin 11) K → K) = (eval z : MvPolynomial (Fin 11) K →+* K)
    from rfl, map_sp2C, eval_sp2v]
  simp only [Function.comp_def, eval_sp2n, eval_sp2d, eval_C]

theorem eval_sp2Ac (l : Fin 4 → K) (κ : Fin 2 → Fin 2 → K) (μ : Fin 4 → K) (J : Fin 2 → Fin 2 → K)
    (i : Fin 4) (z : Fin 11 → K) :
    eval z (sp2Ac l κ μ J i) = sp2A μ J (t48wv z i)
      (fun k ↦ t48SV l ![0, 0, 0] κ (lowerVecVal z 0 (upLow i k)))
      (fun k ↦ t48linV l (lowerVecVal z 0 (upLow i k))) := by
  rw [sp2Ac, show (eval z : MvPolynomial (Fin 11) K → K) = (eval z : MvPolynomial (Fin 11) K →+* K)
    from rfl, map_sp2A, eval_sp2v]
  simp only [Function.comp_def, eval_sp2n, eval_sp2d, eval_C]

/-- The pair identities `(0, j)` in polynomial form (`sp2_cross_const`). -/
def SpHall (l μ : Fin 4 → K) (κ J β : Fin 2 → Fin 2 → K) : Prop :=
  ∀ j, sp2Bc l κ β 0 * sp2Ac l κ μ J j - sp2Bc l κ β j * sp2Ac l κ μ J 0 = 0

/-- A pair identity at a point `v`, in terms of the lower tops. -/
theorem sp_hv {l μ : Fin 4 → K} {κ J β : Fin 2 → Fin 2 → K} (hall : SpHall l μ κ J β)
    (v : Fin 11 → K) (j : Fin 4) :
    sp2C β (t48wv v 0) (fun k ↦ t48SV l ![0, 0, 0] κ (lowerVecVal v 0 (upLow 0 k)))
        (fun k ↦ t48linV l (lowerVecVal v 0 (upLow 0 k))) *
      sp2A μ J (t48wv v j) (fun k ↦ t48SV l ![0, 0, 0] κ (lowerVecVal v 0 (upLow j k)))
        (fun k ↦ t48linV l (lowerVecVal v 0 (upLow j k))) -
      sp2C β (t48wv v j) (fun k ↦ t48SV l ![0, 0, 0] κ (lowerVecVal v 0 (upLow j k)))
        (fun k ↦ t48linV l (lowerVecVal v 0 (upLow j k))) *
      sp2A μ J (t48wv v 0) (fun k ↦ t48SV l ![0, 0, 0] κ (lowerVecVal v 0 (upLow 0 k)))
        (fun k ↦ t48linV l (lowerVecVal v 0 (upLow 0 k))) = 0 := by
  have h := congrArg (eval v) (hall j)
  simpa only [map_sub, map_mul, eval_sp2Bc, eval_sp2Ac, map_zero] using h

/-- Case (L) for `λ = (0, 0, 0, c)`: `κ₀₀ = κ₁₀ = 0`. -/
theorem typeL_g4 {c : K} {κ : Fin 2 → Fin 2 → K} (hc : c ≠ 0) (h0 : κ 0 0 = 0) (h1 : κ 1 0 = 0) :
    TypeL ![0, 0, 0, c] ![0, 0, 0] κ := by
  refine ⟨X 7 + C (κ 0 1 / c) * (X 1 - X 3) + C (κ 1 1 / c) * (X 2 - X 3), ?_, ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · simp [totalDegree_X]
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> simp [totalDegree_X]
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> simp [totalDegree_X]
  · generalize hu : κ 0 1 / c = u
    generalize hv : κ 1 1 / c = v
    have e0 : κ 0 1 = u * c := by rw [← hu]; field_simp
    have e1 : κ 1 1 = v * c := by rw [← hv]; field_simp
    rw [bRule, lamF, e0, e1, h0, h1]
    simp only [map_mul, map_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    ring

/-- Case (L) for `λ = (0, 0, c, -c)`: `κ₀₁ = -κ₀₀`, `κ₁₁ = -κ₁₀`. -/
theorem typeL_g6 {c : K} {κ : Fin 2 → Fin 2 → K} (hc : c ≠ 0) (h0 : κ 0 1 = -κ 0 0)
    (h1 : κ 1 1 = -κ 1 0) : TypeL ![0, 0, c, -c] ![0, 0, 0] κ := by
  refine ⟨X 7 + C (κ 0 0 / c) * (X 1 - X 3) + C (κ 1 0 / c) * (X 2 - X 3), ?_, ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · simp [totalDegree_X]
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> simp [totalDegree_X]
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> simp [totalDegree_X]
  · generalize hu : κ 0 0 / c = u
    generalize hv : κ 1 0 / c = v
    have e0 : κ 0 0 = u * c := by rw [← hu]; field_simp
    have e1 : κ 1 0 = v * c := by rw [← hv]; field_simp
    rw [bRule, lamF, h0, h1, e0, e1]
    simp only [map_mul, map_neg, map_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    ring


set_option maxHeartbeats 1600000 in
private theorem sp2g4_e0 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    4*c^2*m*(κ 0 0)^2*(κ 0 1)^2*(β 0 0)+8*c^2*m*(κ 0 0)^2*(κ 0 1)^2*(β 1 0) = 0 := by
  have e := sp_hv hall ![-1, -1, 0, 0, 0, 1, 2, 0, 2, 1, 2] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e1 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    324*c^2*m*(κ 0 0)^2*(κ 0 1)^2*(β 0 0)+162*c^2*m*(κ 0 0)^2*(κ 0 1)^2*(β 1 0) = 0 := by
  have e := sp_hv hall ![2, 2, -1, -1, -1, -1, 0, 1, 0, -1, 0] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e2 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -16*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)+16*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)-16*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0) = 0 := by
  have e := sp_hv hall ![2, 2, 0, 0, 2, 2, 1, 0, 1, -1, 0] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e3 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    36*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 0)+36*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 1)-18*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 1 0)-18*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, 2, 1, 2, 2, -1, 2, 1, 2, 1, 2] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e4 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    108*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 0)+108*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 1)+324*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 1 0)+324*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 1 1) = 0 := by
  have e := sp_hv hall ![2, -1, 0, -1, -1, 0, 2, -1, 2, -1, 2] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e5 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -486*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 0)-486*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 1)*(β 1 0)-486*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, 2, 1, 1, 2, -1, 2, -1, 2, 0, 2] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e6 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    5832*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 0 0)+5832*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 0 1)+3888*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 1 0)+3888*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, 2, -1, 2, -1, -1, 0, 2, 0, 2, 0] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e7 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -2916*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 0 0)-2916*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 0 1)-972*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 1 0)-972*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, -1, 2, -1, 2, 2, 0, -1, 0, -1, 0] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e8 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -2187*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 0)-2187*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 1)-2187*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 1)-6561*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![-1, 0, -1, 0, 0, 2, -1, -1, -1, 2, 2] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e9 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -16*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 0)-16*c^2*m*(κ 1 0)^4*(β 1 0)-16*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 0)-16*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 0)-8*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 1)*(β 1 1)-8*c^3*(κ 1 0)^3*(J 1 1)*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, 1, 1, -1, 1, -1, 0, -1, 0, 0, -1] 3
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e10 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    c^2*m*(κ 0 0)^4*(β 0 0)-2*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 0)+c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)+c^2*m*(κ 0 0)^4*(β 0 1)-2*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 1)+c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)+c^2*m*(κ 0 0)^4*(β 1 0)-2*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 0)+c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0) = 0 := by
  have e := sp_hv hall ![-1, 0, 2, 1, 1, 1, 0, 1, 0, 2, 1] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e11 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    2*c^2*m*(κ 0 0)^2*(κ 0 1)^2*(β 0 0)+2*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 0 0)+4*c^2*m*(κ 0 0)^2*(κ 0 1)^2*(β 1 0)-2*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 1 0)-2*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 1 1)-4*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![-1, -1, 0, 0, 0, 1, 2, 0, 2, 1, 2] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e12 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -12*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 0)-12*c^2*m*(κ 0 0)^2*(κ 0 1)^2*(β 1 0)-6*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 0)-6*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 1)*(β 1 0)-12*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 1)-6*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![-1, 1, 0, 0, -1, -1, 0, -1, 0, 2, 0] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e13 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -2187*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 0)-4374*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 1)-6561*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 0 1)-2187*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 1)-6561*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![-1, 0, -1, 0, 0, 2, -1, -1, -1, 2, 2] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e14 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    4*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)+8*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 0)+4*c^2*m*(κ 1 0)^4*(β 0 0)+4*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)+8*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 1)+4*c^2*m*(κ 1 0)^4*(β 0 1)+4*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0)+8*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 0)+4*c^2*m*(κ 1 0)^4*(β 1 0) = 0 := by
  have e := sp_hv hall ![2, 0, -1, 0, 1, 2, 1, 2, 1, 0, 2] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e15 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    4*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)+8*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 0)+4*c^2*m*(κ 1 0)^4*(β 0 0)-4*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)-8*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 1)-4*c^2*m*(κ 1 0)^4*(β 0 1)+4*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0)+8*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 0)+4*c^2*m*(κ 1 0)^4*(β 1 0) = 0 := by
  have e := sp_hv hall ![0, -1, 1, -1, 0, -1, 0, 1, 0, 2, 1] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e16 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    648*c^2*m*(κ 0 0)^2*(κ 0 1)^2*(β 0 0)-216*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 0 0)+324*c^2*m*(κ 0 0)^2*(κ 0 1)^2*(β 1 0)+216*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 1 0)+216*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 1 1)+108*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![2, 2, -1, -1, -1, -1, 0, 1, 0, -1, 0] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e17 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -6*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 1)*(β 0 1)-6*c^3*(κ 1 0)^3*(J 1 1)*(β 0 1)-3*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 0)-3*c^2*m*(κ 1 0)^4*(β 1 0)-3*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 0)-3*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 0)+3*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 1)*(β 1 1)+3*c^3*(κ 1 0)^3*(J 1 1)*(β 1 1) = 0 := by
  have e := sp_hv hall ![1, 1, 1, 2, 1, -1, 2, 1, 2, 2, 1] 3
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e18 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -64*c^2*m*(κ 0 0)^4*(β 0 0)+128*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)-64*c^2*m*(κ 1 0)^4*(β 0 0)-128*c^2*m*(κ 0 0)^4*(β 0 1)+256*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)-128*c^2*m*(κ 1 0)^4*(β 0 1)-64*c^2*m*(κ 0 0)^4*(β 1 0)+128*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0)-64*c^2*m*(κ 1 0)^4*(β 1 0) = 0 := by
  have e := sp_hv hall ![2, 2, 2, 0, 1, 0, 2, 1, 2, -1, 1] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e19 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    32*c^2*m*(κ 0 0)^4*(β 0 0)+32*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 0)+8*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)-16*c^2*m*(κ 0 0)^4*(β 0 1)-16*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 1)-4*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)+32*c^2*m*(κ 0 0)^4*(β 1 0)+32*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 0)+8*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0) = 0 := by
  have e := sp_hv hall ![1, 2, 1, 1, 0, -1, 0, 2, 0, 1, 2] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e20 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    2187*c^2*m*(κ 0 0)^4*(β 1 0)+2187*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 0)+6561*c^3*(κ 0 0)^3*(J 1 0)*(β 1 0)+6561*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 1 0)+6561*c^3*(κ 0 0)^3*(J 1 0)*(β 1 1)+6561*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 1 1)+6561*c^3*(κ 0 0)^3*(J 1 1)*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, -1, 0, 0, 0, 2, -1, 2, 2, -1, 2] 3
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e21 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    2*c^2*m*(κ 0 0)^2*(κ 0 1)^2*(β 0 0)-2*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 0 0)-2*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 1)+2*c^3*(κ 0 0)^3*(J 1 0)*(β 0 1)-2*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 0)+2*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 1 0)-2*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 1)+2*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, 1, 2, 2, 2, 2, 1, 1, 1, 2, 0] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e22 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -8*c^2*m*(κ 0 0)^4*(β 0 0)-32*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 0)-32*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)-4*c^2*m*(κ 0 0)^4*(β 0 1)-16*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 1)-16*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)-8*c^2*m*(κ 0 0)^4*(β 1 0)-32*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 0)-32*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0) = 0 := by
  have e := sp_hv hall ![1, 0, -1, -1, 1, 1, 2, 0, 2, -1, 0] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e23 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    2048*c^2*m*(κ 0 0)^4*(β 1 0)+2048*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 0)-3072*c^3*(κ 0 0)^3*(J 1 0)*(β 1 0)-3072*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 1 0)-3072*c^3*(κ 0 0)^3*(J 1 0)*(β 1 1)-3072*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 1 1)-2048*c^3*(κ 0 0)^3*(J 1 1)*(β 1 1) = 0 := by
  have e := sp_hv hall ![1, 2, 0, 0, 0, 1, -1, 1, 2, -1, 1] 3
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e24 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -18*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 1)*(β 0 1)-18*c^3*(κ 1 0)^3*(J 1 1)*(β 0 1)-27*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 0)-27*c^2*m*(κ 1 0)^4*(β 1 0)-9*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 0)-9*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 0)-27*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 1)*(β 1 1)-27*c^3*(κ 1 0)^3*(J 1 1)*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, 1, 1, 0, 1, 1, 2, -1, 2, 0, -1] 3
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e25 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -16*c^2*m*(κ 0 0)^4*(β 0 0)-48*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 0)-36*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)-16*c^2*m*(κ 0 0)^4*(β 0 1)-48*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 1)-36*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)-16*c^2*m*(κ 0 0)^4*(β 1 0)-48*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 0)-36*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0) = 0 := by
  have e := sp_hv hall ![-1, 0, -1, -1, 2, 0, 1, 0, 1, 2, 0] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e26 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    64*c^2*m*(κ 0 0)^4*(β 0 0)+192*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 0)+144*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)-64*c^2*m*(κ 0 0)^4*(β 0 1)-192*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 1)-144*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)+64*c^2*m*(κ 0 0)^4*(β 1 0)+192*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 0)+144*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0) = 0 := by
  have e := sp_hv hall ![0, 1, 2, -1, -1, 0, 1, 2, 1, 0, 2] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e27 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -72*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)-288*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 0)-288*c^2*m*(κ 1 0)^4*(β 0 0)-108*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)-432*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 1)-432*c^2*m*(κ 1 0)^4*(β 0 1)-72*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0)-288*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 0)-288*c^2*m*(κ 1 0)^4*(β 1 0) = 0 := by
  have e := sp_hv hall ![0, 0, 1, -1, 0, -1, 2, 0, 2, 1, 0] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e28 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -c^3*(κ 0 0)^3*(J 0 0)*(β 0 0)-c^3*(κ 0 0)^3*(J 1 0)*(β 0 0)-c^3*(κ 0 0)^3*(J 0 0)*(β 0 1)-c^3*(κ 0 0)^3*(J 1 0)*(β 0 1)+3*c^2*m*(κ 0 0)^4*(β 1 0)+c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 0)-2*c^3*(κ 0 0)^3*(J 0 0)*(β 1 0)-2*c^3*(κ 0 0)^3*(J 1 0)*(β 1 0)+3*c^2*m*(κ 0 0)^4*(β 1 1)+c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 1)-2*c^3*(κ 0 0)^3*(J 0 0)*(β 1 1)-2*c^3*(κ 0 0)^3*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![2, 1, 2, 2, 2, 0, -1, 1, -1, 1, 2] 3
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e29 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -1944*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 0)+972*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 0)-1944*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 1)+972*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 1)+972*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 0)-486*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 0)+972*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 1)-486*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![1, 2, -1, -1, 0, -1, 2, 1, 2, 1, 2] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e30 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -432*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 0)+216*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 0)-432*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 1)+216*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 1)-864*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 0)+432*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 0)-864*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 1)+432*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![2, -1, 2, 2, 1, 0, 1, -1, 1, -1, 1] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e31 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -128*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 0)-128*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 0)-128*c^3*(κ 1 0)^3*(J 0 0)*(β 0 0)-128*c^3*(κ 1 0)^3*(J 1 0)*(β 0 0)+128*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 1)+128*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 1)-128*c^3*(κ 1 0)^3*(J 0 0)*(β 0 1)-128*c^3*(κ 1 0)^3*(J 1 0)*(β 0 1)+256*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 1)+256*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 1 1) = 0 := by
  have e := sp_hv hall ![-1, -1, 1, -1, -1, 2, 1, 1, 1, 1, -1] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e32 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -96*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 1)-32*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 1)+16*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 1)*(β 0 1)-16*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0)+16*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 1 0)-64*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 0)-96*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 1)-32*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 1)+8*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 1)*(β 1 1) = 0 := by
  have e := sp_hv hall ![2, 2, 0, 0, 2, 2, 1, 0, 1, -1, 0] 3
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e33 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -648*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 0)-648*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 0)+1296*c^3*(κ 1 0)^3*(J 0 0)*(β 0 0)+1296*c^3*(κ 1 0)^3*(J 1 0)*(β 0 0)-1080*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 1)-1080*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 1)+1296*c^3*(κ 1 0)^3*(J 0 0)*(β 0 1)+1296*c^3*(κ 1 0)^3*(J 1 0)*(β 0 1)-432*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 1)-432*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 1 1) = 0 := by
  have e := sp_hv hall ![-1, 0, -1, 0, 0, -1, 2, 2, 2, 2, 0] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e34 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    2048*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 0)+2048*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 0)-2048*c^3*(κ 1 0)^3*(J 0 0)*(β 0 0)-2048*c^3*(κ 1 0)^3*(J 1 0)*(β 0 0)+4096*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 1)+4096*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 1)-2048*c^3*(κ 1 0)^3*(J 0 0)*(β 0 1)-2048*c^3*(κ 1 0)^3*(J 1 0)*(β 0 1)+2048*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 1)+2048*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 1 1) = 0 := by
  have e := sp_hv hall ![2, -1, 1, -1, -1, 2, 0, 0, 0, 0, 2] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e35 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 0 1)+2*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 0 1)+c^3*(κ 1 0)^3*(J 0 0)*(β 0 1)+c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)+2*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 1)+c^2*m*(κ 1 0)^4*(β 1 1)+c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 1)+2*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 1)+c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 1)+c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 1)+2*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 1 1)+c^3*(κ 1 0)^3*(J 0 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![1, 1, 1, 0, 1, 0, 1, 1, 1, 2, 2] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e36 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    24*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 0)+24*c^3*(κ 1 0)^3*(J 0 0)*(β 0 0)+24*c^3*(κ 1 0)^3*(J 1 0)*(β 0 0)+12*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 1)+24*c^3*(κ 1 0)^3*(J 0 0)*(β 0 1)+24*c^3*(κ 1 0)^3*(J 1 0)*(β 0 1)-12*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 1 0)-12*c^3*(κ 1 0)^3*(J 0 0)*(β 1 0)-12*c^3*(κ 1 0)^3*(J 1 0)*(β 1 0)-24*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 1 1)-12*c^3*(κ 1 0)^3*(J 0 0)*(β 1 1)-12*c^3*(κ 1 0)^3*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, 2, 1, 2, 2, -1, 2, 1, 2, 1, 2] 3
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e37 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -24*c^2*m*(κ 0 0)^2*(κ 0 1)^2*(β 0 0)-24*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 0 0)+48*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 1)+48*c^3*(κ 0 0)^3*(J 1 0)*(β 0 1)+24*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 0)-12*c^2*m*(κ 0 0)^2*(κ 0 1)^2*(β 1 0)+24*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 1 0)+48*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 1)+24*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 1 1)+24*c^3*(κ 0 0)^3*(J 1 0)*(β 1 1)+12*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, -1, 0, 0, 0, -1, 0, 1, 0, -1, 2] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e38 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    36*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 0)+60*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0)+28*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 0)+4*c^2*m*(κ 1 0)^4*(β 1 0)+36*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 1 0)+60*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 0)+28*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 0)+4*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 0)+18*c^3*(κ 0 0)^3*(J 1 1)*(β 1 1)+30*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 1)*(β 1 1)+14*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 1)*(β 1 1)+2*c^3*(κ 1 0)^3*(J 1 1)*(β 1 1) = 0 := by
  have e := sp_hv hall ![1, -1, -1, 1, 2, 2, 1, 2, 1, 1, 2] 3
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e39 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -54*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 0)+162*c^3*(κ 1 0)^3*(J 0 0)*(β 0 0)+162*c^3*(κ 1 0)^3*(J 1 0)*(β 0 0)-216*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 1)+162*c^3*(κ 1 0)^3*(J 0 0)*(β 0 1)+162*c^3*(κ 1 0)^3*(J 1 0)*(β 0 1)-162*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 1 0)+486*c^3*(κ 1 0)^3*(J 0 0)*(β 1 0)+486*c^3*(κ 1 0)^3*(J 1 0)*(β 1 0)-324*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 1 1)+486*c^3*(κ 1 0)^3*(J 0 0)*(β 1 1)+486*c^3*(κ 1 0)^3*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![2, -1, 0, -1, -1, 0, 2, -1, 2, -1, 2] 3
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e40 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -216*c^2*m*(κ 0 0)^2*(κ 0 1)^2*(β 0 0)+432*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 0 0)+108*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 1)-216*c^3*(κ 0 0)^3*(J 1 0)*(β 0 1)+72*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 0)-72*c^2*m*(κ 0 0)^2*(κ 0 1)^2*(β 1 0)-432*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 1 0)+108*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 1)-432*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 1 1)-72*c^3*(κ 0 0)^3*(J 1 0)*(β 1 1)-144*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![-1, 0, 1, 1, 1, 2, 0, -1, 0, 2, 1] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e41 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    6*c^2*m*(κ 0 0)^4*(β 0 0)+2*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 0)+3*c^3*(κ 0 0)^3*(J 0 0)*(β 0 0)+3*c^3*(κ 0 0)^3*(J 1 0)*(β 0 0)+6*c^2*m*(κ 0 0)^4*(β 0 1)+2*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 1)+3*c^3*(κ 0 0)^3*(J 0 0)*(β 0 1)+3*c^3*(κ 0 0)^3*(J 1 0)*(β 0 1)+3*c^2*m*(κ 0 0)^4*(β 1 0)+c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 0)+6*c^3*(κ 0 0)^3*(J 0 0)*(β 1 0)+6*c^3*(κ 0 0)^3*(J 1 0)*(β 1 0)+3*c^2*m*(κ 0 0)^4*(β 1 1)+c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 1)+6*c^3*(κ 0 0)^3*(J 0 0)*(β 1 1)+6*c^3*(κ 0 0)^3*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![2, 1, 2, 2, 2, 0, -1, 1, -1, 1, 2] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e42 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -96*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 0)+48*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 0)-16*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 1)+16*c^2*m*(κ 1 0)^4*(β 0 1)-16*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 0 1)+48*c^3*(κ 1 0)^3*(J 0 0)*(β 0 1)+32*c^3*(κ 1 0)^3*(J 1 0)*(β 0 1)-64*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 0)+32*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 1 0)-16*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 1)+16*c^2*m*(κ 1 0)^4*(β 1 1)-16*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 1)+24*c^3*(κ 1 0)^3*(J 0 0)*(β 1 1)+16*c^3*(κ 1 0)^3*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![1, 1, -1, 1, -1, 2, 1, -1, 1, 0, 0] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e43 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -96*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 0)+48*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 0)-32*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 1)+32*c^2*m*(κ 1 0)^4*(β 0 1)-32*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 0 1)+24*c^3*(κ 1 0)^3*(J 0 0)*(β 0 1)+16*c^3*(κ 1 0)^3*(J 1 0)*(β 0 1)-64*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 0)+32*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 1 0)-16*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 1)+16*c^2*m*(κ 1 0)^4*(β 1 1)-16*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 1)+24*c^3*(κ 1 0)^3*(J 0 0)*(β 1 1)+16*c^3*(κ 1 0)^3*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![1, 1, -1, 1, -1, 2, 1, -1, 1, 0, 0] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e44 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -216*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 0)-216*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)-648*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 0 0)-648*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 0 0)+648*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 1)+648*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)+648*c^3*(κ 0 0)^3*(J 0 0)*(β 0 1)+648*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 0 1)+648*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 1)+648*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)+1944*c^3*(κ 0 0)^3*(J 0 0)*(β 1 1)+1944*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![1, 0, 1, 1, 0, 1, -1, -1, -1, 2, 2] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e45 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    2*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 0)-c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 0)-2*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 0)+c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0)-c^2*m*(κ 0 0)^3*(κ 1 1)*(β 1 0)+c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 0)+2*c^2*m*(κ 0 0)^4*(β 1 1)+2*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 1)-4*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 1)-2*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 1)+2*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)-2*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 1 1)+2*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 1)+c^3*(κ 0 0)^3*(J 1 1)*(β 1 1)-c^3*(κ 0 0)^2*(κ 1 0)*(J 1 1)*(β 1 1) = 0 := by
  have e := sp_hv hall ![-1, 0, 2, 1, 1, 1, 0, 1, 0, 2, 1] 3
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e46 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -216*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 0)-216*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)-648*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 0 0)-648*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 0 0)+1080*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 1)+1080*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)+1944*c^3*(κ 0 0)^3*(J 0 0)*(β 0 1)+1944*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 0 1)+648*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 1)+648*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)+1944*c^3*(κ 0 0)^3*(J 0 0)*(β 1 1)+1944*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![1, 0, 1, 1, 0, 1, -1, -1, -1, 2, 2] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e47 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -2*c^2*m*(κ 0 0)^4*(β 0 0)-4*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 0)-2*c^2*m*(κ 0 0)^2*(κ 0 1)^2*(β 0 0)+2*c^3*(κ 0 0)^3*(J 0 0)*(β 0 0)-2*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 0 0)+4*c^3*(κ 0 0)^3*(J 0 0)*(β 0 1)+2*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 0 1)+2*c^3*(κ 0 0)^3*(J 1 0)*(β 0 1)-2*c^2*m*(κ 0 0)^4*(β 1 0)-2*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 0)+2*c^3*(κ 0 0)^3*(J 0 0)*(β 1 0)+2*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 1 0)-2*c^2*m*(κ 0 0)^4*(β 1 1)-2*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 1)+2*c^3*(κ 0 0)^3*(J 0 0)*(β 1 1)+2*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, 1, 2, 2, 2, 2, 1, 1, 1, 2, 0] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e48 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    16*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)+32*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 1)+16*c^2*m*(κ 1 0)^4*(β 0 1)+16*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 0 1)+32*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 1)+16*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 0 1)+16*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)+32*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 1)+16*c^2*m*(κ 1 0)^4*(β 1 1)+16*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 1)+32*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 1)+16*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 1)+8*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 1)+16*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 1 1)+8*c^3*(κ 1 0)^3*(J 0 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, 1, 1, -1, 1, -1, 0, -1, 0, 0, -1] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e49 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 0)+c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 0)-c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 0 0)-c^3*(κ 0 0)*(κ 1 0)^2*(J 1 0)*(β 0 0)-c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 0 1)-c^3*(κ 0 0)*(κ 1 0)^2*(J 1 0)*(β 0 1)+c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0)-c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 1 0)-c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 0)+c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 0)-2*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 1 0)-2*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 0)*(β 1 0)+c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)-c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 1 1)-2*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 1 1)-2*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![2, 0, 1, 0, 1, 0, 1, -1, 1, -1, 0] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e50 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -16*c^2*m*(κ 0 0)^4*(β 0 0)+16*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 0)-24*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 0)+16*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 0)-8*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)+8*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 0 0)+8*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 0 0)-16*c^2*m*(κ 0 0)^4*(β 0 1)-24*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 1)-8*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)+8*c^3*(κ 0 0)^3*(J 0 0)*(β 0 1)+8*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 0 1)-16*c^2*m*(κ 0 0)^4*(β 1 1)-24*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 1)-8*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)-8*c^3*(κ 0 0)^3*(J 0 0)*(β 1 1)-8*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![2, -1, 0, 0, 1, -1, 1, 1, 1, 0, 0] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e51 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -144*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)-48*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 0 0)-16*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 1)+16*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 1)-64*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)+48*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 0 1)+32*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 0 1)-96*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0)-32*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 0)-16*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 1)+16*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 1)-64*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)+24*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 1)+16*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![2, 2, 0, 0, 2, 2, 1, 0, 1, -1, 0] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e52 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)+2*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 1)+c^2*m*(κ 1 0)^4*(β 0 1)+c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 0 1)+2*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 1)+c^2*m*(κ 1 0)^3*(κ 1 1)*(β 0 1)+2*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 0 1)+4*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 0 1)+2*c^3*(κ 1 0)^3*(J 0 0)*(β 0 1)+c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)+2*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 1)+c^2*m*(κ 1 0)^4*(β 1 1)+c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 1)+2*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 1)+c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 1)+c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 1)+2*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 1 1)+c^3*(κ 1 0)^3*(J 0 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![1, 1, 1, 0, 1, 0, 1, 1, 1, 2, 2] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e53 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    8*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 0)+36*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 0)+48*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 0 0)+16*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 0)+8*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 1)+36*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 1)+48*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 0 1)+16*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 1)+4*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 0)+18*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 0)+24*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 1 0)+8*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 1 0)+4*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 1)+18*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 1)+24*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 1 1)+8*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, 1, 0, 2, -1, -1, 0, 1, 0, 1, 0] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e54 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    27*c^2*m*(κ 0 0)^4*(β 1 0)+27*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 0)-36*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 0)-18*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 0)-48*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0)-60*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 1 0)+16*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 0)-24*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 1 0)+16*c^2*m*(κ 1 0)^4*(β 1 0)-18*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 1 0)+12*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 0)+40*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 0)+16*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 0)-9*c^3*(κ 0 0)^3*(J 1 1)*(β 1 1)+6*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 1)*(β 1 1)+20*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 1)*(β 1 1)+8*c^3*(κ 1 0)^3*(J 1 1)*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, 2, -1, 1, -1, 2, 1, 2, 1, 1, 2] 3
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e55 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    288*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 0)+192*c^2*m*(κ 0 0)^2*(κ 0 1)^2*(β 0 0)+288*c^3*(κ 0 0)^3*(J 1 0)*(β 0 0)+192*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 0 0)-288*c^2*m*(κ 0 0)^4*(β 0 1)-192*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 1)-288*c^3*(κ 0 0)^3*(J 0 0)*(β 0 1)-288*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 0 1)+96*c^3*(κ 0 0)^3*(J 1 0)*(β 0 1)-288*c^2*m*(κ 0 0)^4*(β 1 0)-192*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 0)-288*c^3*(κ 0 0)^3*(J 0 0)*(β 1 0)-192*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 1 0)-288*c^2*m*(κ 0 0)^4*(β 1 1)-192*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 1)-288*c^3*(κ 0 0)^3*(J 0 0)*(β 1 1)-192*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![-1, -1, 1, 1, 1, 2, 1, 1, 1, -1, 2] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e56 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    192*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 0)+288*c^2*m*(κ 0 0)^2*(κ 0 1)^2*(β 0 0)-288*c^3*(κ 0 0)^3*(J 1 0)*(β 0 0)-432*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 0 0)-192*c^2*m*(κ 0 0)^4*(β 0 1)-288*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 1)+288*c^3*(κ 0 0)^3*(J 0 0)*(β 0 1)+288*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 0 1)+144*c^3*(κ 0 0)^3*(J 1 0)*(β 0 1)-192*c^2*m*(κ 0 0)^4*(β 1 0)-288*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 0)+288*c^3*(κ 0 0)^3*(J 0 0)*(β 1 0)+432*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 1 0)-192*c^2*m*(κ 0 0)^4*(β 1 1)-288*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 1)+288*c^3*(κ 0 0)^3*(J 0 0)*(β 1 1)+432*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![-1, 1, -1, -1, -1, 1, 2, 2, 2, -1, 1] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e57 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    2048*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)+4096*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 1)+2048*c^2*m*(κ 1 0)^4*(β 0 1)+2048*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 0 1)+4096*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 1)+2048*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 0 1)+2048*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)+4096*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 1)+2048*c^2*m*(κ 1 0)^4*(β 1 1)+2048*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 1)+4096*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 1)+2048*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 1)+2048*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 1)+4096*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 1 1)+2048*c^3*(κ 1 0)^3*(J 0 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, 0, 0, 2, 0, 1, -1, -1, -1, 1, 1] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e58 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -24*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 1)-48*c^2*m*(κ 1 0)^4*(β 0 1)-12*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 1)-24*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 0 1)+12*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 1)*(β 0 1)+24*c^3*(κ 1 0)^3*(J 1 1)*(β 0 1)+24*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0)+12*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 1 0)+24*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 1 0)-96*c^2*m*(κ 1 0)^4*(β 1 0)-24*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 0)-48*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 0)+24*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 1)+48*c^2*m*(κ 1 0)^4*(β 1 1)+12*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 1)+24*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 1)-24*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 1)*(β 1 1)-48*c^3*(κ 1 0)^3*(J 1 1)*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, 0, 1, -1, 0, -1, 2, 0, 2, 1, 0] 3
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e59 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    32*c^2*m*(κ 0 0)^4*(β 0 0)+128*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 0)+96*c^2*m*(κ 0 0)^2*(κ 0 1)^2*(β 0 0)+16*c^3*(κ 0 0)^3*(J 0 0)*(β 0 0)-32*c^3*(κ 0 0)^3*(J 1 0)*(β 0 0)-48*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 0 0)-64*c^2*m*(κ 0 0)^4*(β 0 1)-64*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 1)+64*c^3*(κ 0 0)^3*(J 0 0)*(β 0 1)+48*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 0 1)+16*c^3*(κ 0 0)^3*(J 1 0)*(β 0 1)-32*c^2*m*(κ 0 0)^4*(β 1 0)-32*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 0)+48*c^3*(κ 0 0)^3*(J 0 0)*(β 1 0)+48*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 1 0)-32*c^2*m*(κ 0 0)^4*(β 1 1)-32*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 1)+48*c^3*(κ 0 0)^3*(J 0 0)*(β 1 1)+48*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![-1, 1, -1, -1, -1, 1, 2, 2, 2, -1, 1] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e60 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    8*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 0)+4*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 0)+8*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)+4*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 0 0)+2*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 0)+c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 0)-4*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 0 1)-4*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 0 1)-c^3*(κ 1 0)^3*(J 0 0)*(β 0 1)-4*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 1)-8*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)-5*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 1)-c^2*m*(κ 1 0)^4*(β 1 1)-4*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 1)-4*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 1)-c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 1)-4*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 1)-4*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 1 1)-c^3*(κ 1 0)^3*(J 0 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![2, -1, 0, 1, 0, 2, 1, 1, 1, 0, 0] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e61 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -4*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)-2*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 1)+4*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 1)+2*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 0 1)-4*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 0)*(β 0 1)-2*c^3*(κ 1 0)^3*(J 1 0)*(β 0 1)-4*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0)-4*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 1 0)-10*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 0)-2*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 1 0)-4*c^2*m*(κ 1 0)^4*(β 1 0)-8*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 0)-4*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 0)-4*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)-2*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 1)+4*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 1)+2*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 1)-8*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 0)*(β 1 1)-4*c^3*(κ 1 0)^3*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![1, 1, 2, 1, 0, 0, 1, 0, 1, -1, -1] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e62 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -8*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)-4*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 1)+8*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 1)+4*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 0 1)-8*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 0)*(β 0 1)-4*c^3*(κ 1 0)^3*(J 1 0)*(β 0 1)-4*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0)-4*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 1 0)-10*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 0)-2*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 1 0)-4*c^2*m*(κ 1 0)^4*(β 1 0)-8*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 0)-4*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 0)-4*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)-2*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 1)+4*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 1)+2*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 1)-8*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 0)*(β 1 1)-4*c^3*(κ 1 0)^3*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![1, 1, 2, 1, 0, 0, 1, 0, 1, -1, -1] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e63 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    72*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 0)+36*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 0)+24*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)+12*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 0 0)+24*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 0 0)+24*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 0 0)+72*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 1)+36*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 1)+24*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 0 1)+24*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 0 1)+24*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0)+12*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 0)-12*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 0)-12*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 1 0)-12*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 1)-12*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, 0, -1, 0, -1, 2, -1, 0, -1, 0, 1] 3
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e64 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    5832*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 0)+1458*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 0 0)-1458*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 0 0)-1458*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 0 0)+5832*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 1)-1458*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 0 1)-1458*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 0 1)+2916*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 0)+1458*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 0)-486*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 0)-486*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 1 0)+2916*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 1)-486*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 1)-486*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, -1, 2, -1, 2, 2, 0, -1, 0, -1, 0] 3
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e65 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    144*c^2*m*(κ 0 0)^4*(β 0 1)+48*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 1)+432*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 1)+96*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 1)+288*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)-48*c^3*(κ 0 0)^3*(J 1 0)*(β 0 1)-96*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 0 1)+24*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 0)+48*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 0)+48*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 1 0)+96*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 0)+144*c^2*m*(κ 0 0)^4*(β 1 1)+48*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 1)+432*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 1)+96*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 1)+288*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)-72*c^3*(κ 0 0)^3*(J 1 0)*(β 1 1)-144*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![-1, 0, -1, -1, 1, 1, 2, -1, 2, 1, -1] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e66 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -8*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)-16*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 1)-8*c^2*m*(κ 1 0)^4*(β 0 1)+16*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 0 1)+32*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 1)+16*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 0 1)-8*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)-16*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 1)-8*c^2*m*(κ 1 0)^4*(β 1 1)+16*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 1)+32*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 1)+16*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 1)+16*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 1)+32*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 1 1)+16*c^3*(κ 1 0)^3*(J 0 0)*(β 1 1)+24*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 1 1)+48*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 0)*(β 1 1)+24*c^3*(κ 1 0)^3*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![2, 0, 0, 1, 0, 0, -1, 2, -1, 0, 0] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e67 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -16*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 0)-16*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)-32*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 0 0)-32*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 0 0)-32*c^3*(κ 0 0)^3*(J 0 0)*(β 0 1)-32*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 0 1)-96*c^3*(κ 0 0)^3*(J 1 0)*(β 0 1)-96*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 0 1)-48*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 0)-48*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0)-96*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 1 0)-96*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 0)-64*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 1)-64*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)-32*c^3*(κ 0 0)^3*(J 0 0)*(β 1 1)-32*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 1)-96*c^3*(κ 0 0)^3*(J 1 0)*(β 1 1)-96*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![-1, 0, -1, -1, 0, 1, -1, 2, -1, 0, 0] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e68 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -324*c^2*m*(κ 0 0)^4*(β 0 0)+1134*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 0)-972*c^2*m*(κ 0 0)^2*(κ 0 1)^2*(β 0 0)+108*c^3*(κ 0 0)^3*(J 1 0)*(β 0 0)-216*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 0 0)+162*c^2*m*(κ 0 0)^4*(β 0 1)-324*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 1)+324*c^3*(κ 0 0)^3*(J 0 0)*(β 0 1)-324*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 0 1)+108*c^3*(κ 0 0)^3*(J 1 0)*(β 0 1)-216*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 0 1)-162*c^2*m*(κ 0 0)^4*(β 1 0)+648*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 0)-648*c^2*m*(κ 0 0)^2*(κ 0 1)^2*(β 1 0)-108*c^3*(κ 0 0)^3*(J 0 0)*(β 1 0)+216*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 1 0)+162*c^2*m*(κ 0 0)^4*(β 1 1)-324*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 1)+108*c^3*(κ 0 0)^3*(J 0 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, 2, -1, -1, -1, 2, 1, -1, 1, 1, 0] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e69 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -29160*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 0)-11664*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 0 0)+11664*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 0 0)+11664*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 0 0)-29160*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 1)+11664*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 0 1)+11664*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 0 1)-23328*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 0)-11664*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 0)+7776*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 0)+7776*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 1 0)-23328*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 1)+7776*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 1)+7776*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, 2, -1, 2, -1, -1, 0, 2, 0, 2, 0] 3
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e70 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    256*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 1)+384*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 1)+384*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 0 1)+576*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 0 1)+256*c^3*(κ 0 0)^3*(J 1 1)*(β 0 1)+384*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 1)*(β 0 1)+192*c^2*m*(κ 0 0)^4*(β 1 0)+128*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 0)+288*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 0)+192*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 0)-384*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 1 0)-576*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 0)-128*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 1)-192*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 1)-192*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 1 1)-288*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 1)+128*c^3*(κ 0 0)^3*(J 1 1)*(β 1 1)+192*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 1)*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, 1, 2, -1, -1, 0, 1, 2, 1, 0, 2] 3
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e71 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -256*c^2*m*(κ 0 0)^4*(β 0 1)-512*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 1)-768*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 1)-768*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 1)-576*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)-768*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 0 1)-1152*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 0 1)+512*c^3*(κ 0 0)^3*(J 1 1)*(β 0 1)+768*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 1)*(β 0 1)-1024*c^2*m*(κ 0 0)^4*(β 1 0)-512*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 0)-768*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 0)-768*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 0)+1152*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0)+1536*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 1 0)+2304*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 0)+1024*c^3*(κ 0 0)^3*(J 1 1)*(β 1 1)+1536*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 1)*(β 1 1) = 0 := by
  have e := sp_hv hall ![1, 0, -1, 2, 2, 1, 0, 2, 0, 0, 2] 3
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e72 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    2*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 0)-2*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 0)+c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)-c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 0 0)+c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 0 0)+c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 0 0)+2*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 1)-2*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 1)+c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 0 1)+c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 0 1)+3*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 0)-3*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 0)+c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0)-c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 0)+2*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 0)+2*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 1 0)+3*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 1)-3*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 1)+2*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 1)+2*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![2, 0, 1, 0, 1, 0, 1, -1, 1, -1, 0] 3
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e73 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -18*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 0)-18*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)-9*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 0 0)-9*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 0 0)-54*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 1)-54*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)-9*c^3*(κ 0 0)^3*(J 0 0)*(β 0 1)-9*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 0 1)+18*c^3*(κ 0 0)^3*(J 1 0)*(β 0 1)+18*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 0 1)+36*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 0)+36*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0)+18*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 1 0)+18*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 0)+27*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 1)+27*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)-9*c^3*(κ 0 0)^3*(J 0 0)*(β 1 1)-9*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 1)+18*c^3*(κ 0 0)^3*(J 1 0)*(β 1 1)+18*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![-1, 1, 2, 2, 1, -1, 2, 0, 2, 1, 1] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e74 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    8748*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)+8748*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 0 0)+6561*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 0)+6561*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 0)+2187*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 0 0)+2187*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 0)*(β 0 0)+8748*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)+8748*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 0 1)+2187*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 0 1)+2187*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 0)*(β 0 1)+6561*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0)+6561*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 1 0)+6561*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 0)+6561*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 0)+6561*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)+6561*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, -1, 2, -1, 2, 1, 2, 2, 2, 2, -1] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e75 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -8748*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 0)-8748*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 0)-6561*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)-6561*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 0 0)-2187*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 0 0)-2187*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 0 0)-8748*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 1)-8748*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 1)-2187*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 0 1)-2187*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 0 1)-6561*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 0)-6561*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 0)-6561*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0)-6561*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 0)-6561*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 1)-6561*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, -1, 2, -1, 2, 1, 2, 2, 2, 2, -1] 3
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e76 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -18*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 0)-18*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)-9*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 0 0)-9*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 0 0)+27*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 1)+27*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)+18*c^3*(κ 0 0)^3*(J 0 0)*(β 0 1)+18*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 0 1)-36*c^3*(κ 0 0)^3*(J 1 0)*(β 0 1)-36*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 0 1)+36*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 0)+36*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0)+18*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 1 0)+18*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 0)+27*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 1)+27*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)-9*c^3*(κ 0 0)^3*(J 0 0)*(β 1 1)-9*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 1)+18*c^3*(κ 0 0)^3*(J 1 0)*(β 1 1)+18*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![-1, 1, 2, 2, 1, -1, 2, 0, 2, 1, 1] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e77 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -72*c^2*m*(κ 0 0)^4*(β 0 0)+144*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 0)+288*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 0)-288*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 0)-288*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)-288*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 0 0)+576*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 0 0)-432*c^2*m*(κ 0 0)^4*(β 0 1)-864*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 1)+1728*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 1)+1728*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)-432*c^3*(κ 0 0)^3*(J 0 0)*(β 0 1)+864*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 0 1)-432*c^2*m*(κ 0 0)^4*(β 1 1)-864*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 1)+1728*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 1)+1728*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)-288*c^3*(κ 0 0)^3*(J 0 0)*(β 1 1)+576*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, -1, 2, 2, 0, 2, 1, -1, 1, 1, -1] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e78 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -2*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 0)+8*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 0 0)-8*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 0 0)+4*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 0 0)-16*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 0 0)+16*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 0)+2*c^2*m*(κ 0 0)^4*(β 0 1)-8*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 1)+8*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)+4*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 0 1)-16*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 0 1)+16*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 1)+2*c^2*m*(κ 0 0)^4*(β 1 1)-8*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 1)+8*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)+4*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 1 1)-16*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 1)+16*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 1)-2*c^3*(κ 0 0)^3*(J 0 0)*(β 1 1)+8*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 1)-8*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![1, 2, -1, 1, 1, 0, 1, 1, 1, 0, 0] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e79 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    48*c^2*m*(κ 0 0)^4*(β 0 0)+48*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 0)+12*c^2*m*(κ 0 0)^2*(κ 0 1)^2*(β 0 0)+48*c^3*(κ 0 0)^3*(J 0 0)*(β 0 0)+24*c^3*(κ 0 0)^3*(J 1 0)*(β 0 0)-12*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 0 0)+96*c^3*(κ 0 0)^3*(J 0 0)*(β 0 1)+24*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 0 1)+72*c^3*(κ 0 0)^3*(J 1 0)*(β 0 1)+12*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 0 1)+48*c^2*m*(κ 0 0)^4*(β 1 0)+36*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 0)+6*c^2*m*(κ 0 0)^2*(κ 0 1)^2*(β 1 0)+48*c^3*(κ 0 0)^3*(J 0 0)*(β 1 0)+12*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 1 0)+24*c^3*(κ 0 0)^3*(J 1 0)*(β 1 0)+24*c^2*m*(κ 0 0)^4*(β 1 1)+12*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 1)+72*c^3*(κ 0 0)^3*(J 0 0)*(β 1 1)+24*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 1 1)+48*c^3*(κ 0 0)^3*(J 1 0)*(β 1 1)+12*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![0, -1, 0, 0, 0, -1, 0, 1, 0, -1, 2] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e80 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -c^2*m*(κ 0 0)^3*(κ 1 1)*(β 0 0)-3*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 0 0)+4*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 0 0)+c^2*m*(κ 0 0)^3*(κ 1 0)*(β 0 1)+3*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)-4*c^2*m*(κ 1 0)^4*(β 0 1)-2*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 0 1)-6*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 0 1)+8*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 0 1)-2*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 1 0)-6*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 0)+8*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 0)+c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 1)+3*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)-4*c^2*m*(κ 1 0)^4*(β 1 1)-2*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 1 1)-6*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 1)+8*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 1)-c^3*(κ 0 0)^3*(J 0 0)*(β 1 1)-3*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 1)+4*c^3*(κ 1 0)^3*(J 0 0)*(β 1 1)-2*c^3*(κ 0 0)^3*(J 1 0)*(β 1 1)-6*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 1 1)+8*c^3*(κ 1 0)^3*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![2, 1, 0, 2, 1, 1, 0, 2, 0, 1, 1] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e81 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    32*c^2*m*(κ 0 0)^4*(β 1 0)-64*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 0)+192*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 0)-192*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 0)+360*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0)-144*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 1 0)+216*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 0)+64*c^2*m*(κ 0 0)^4*(β 1 1)+64*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 1)+288*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 1)+192*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 1)+432*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)+144*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 1 1)+216*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 1)+96*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 1 1)+288*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 1)+216*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 1)-64*c^3*(κ 0 0)^3*(J 1 1)*(β 1 1)-192*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 1)*(β 1 1)-144*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 1)*(β 1 1) = 0 := by
  have e := sp_hv hall ![-1, 0, -1, -1, 2, 0, 1, 0, 1, 2, 0] 3
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e82 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    648*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 0)+648*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 0)+864*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0)+1296*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 1 0)-216*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 0)+648*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 1 0)-432*c^2*m*(κ 1 0)^4*(β 1 0)-648*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 0)-1296*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 0)-648*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 0)+216*c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 1)+216*c^2*m*(κ 0 0)^2*(κ 0 1)*(κ 1 0)*(β 1 1)+432*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)+432*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 1 1)+216*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 1)+216*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 1 1)-1296*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 1)*(β 1 1)-2592*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 1)*(β 1 1)-1296*c^3*(κ 1 0)^3*(J 1 1)*(β 1 1) = 0 := by
  have e := sp_hv hall ![2, 0, 1, 0, 1, -1, 1, -1, 1, 2, -1] 3
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e83 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    9*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)+3*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 0 0)-9*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 0)-3*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 0)+3*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 0 0)+3*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 0)*(β 0 0)+18*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)+6*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 0 1)+3*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 0 1)+3*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 0)*(β 0 1)-18*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 0)-6*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 1 0)-9*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 0)-3*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 0)-6*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 1 0)-6*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 0)*(β 1 0)-9*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)-3*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 1 1)-6*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 1 1)-6*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![-1, 0, 1, 1, 0, -1, 2, 0, 2, 0, -1] 3
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e84 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -18*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 0 0)+36*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 0)+9*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 0)-18*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 0 0)-9*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 0 1)+18*c^3*(κ 1 0)^3*(J 0 0)*(β 0 1)-18*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 0)*(β 0 1)+36*c^3*(κ 1 0)^3*(J 1 0)*(β 0 1)-36*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 1 0)+72*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 1 0)+18*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 0)-36*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 0)-18*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)+18*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 1)+36*c^2*m*(κ 1 0)^4*(β 1 1)+27*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 1)-54*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 1)-9*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 1 1)+18*c^3*(κ 1 0)^3*(J 0 0)*(β 1 1)-18*c^3*(κ 0 0)*(κ 1 0)^2*(J 1 0)*(β 1 1)+36*c^3*(κ 1 0)^3*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![-1, 2, -1, 2, 0, 0, 1, -1, 1, 0, 0] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e85 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    96*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)+64*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 0 0)-192*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 0)-64*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 0)+96*c^2*m*(κ 1 0)^4*(β 0 0)-64*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 0)+64*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 0 0)-64*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)+384*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 1)-320*c^2*m*(κ 1 0)^4*(β 0 1)+256*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 1)-256*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 0 1)-192*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 0 1)+192*c^3*(κ 1 0)^3*(J 0 0)*(β 0 1)-64*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)+384*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 1)-320*c^2*m*(κ 1 0)^4*(β 1 1)+256*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 1)-256*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 1)-128*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 1 1)+128*c^3*(κ 1 0)^3*(J 0 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![2, -1, 1, -1, 0, 2, 1, 1, 1, -1, -1] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e86 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    96*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)+64*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 0 0)-192*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 0)-64*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 0)+96*c^2*m*(κ 1 0)^4*(β 0 0)-64*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 0)+64*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 0 0)-32*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)+192*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 1)-160*c^2*m*(κ 1 0)^4*(β 0 1)+128*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 1)-128*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 0 1)-128*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 0 1)+128*c^3*(κ 1 0)^3*(J 0 0)*(β 0 1)-64*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)+384*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 1)-320*c^2*m*(κ 1 0)^4*(β 1 1)+256*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 1)-256*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 1)-128*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 1 1)+128*c^3*(κ 1 0)^3*(J 0 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![2, -1, 1, -1, 0, 2, 1, 1, 1, -1, -1] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e87 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -c^2*m*(κ 0 0)^3*(κ 1 1)*(β 0 0)-3*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 0 0)+4*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 0 0)-c^3*(κ 0 0)^3*(J 0 0)*(β 0 1)-3*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 0 1)+4*c^3*(κ 1 0)^3*(J 0 0)*(β 0 1)-2*c^3*(κ 0 0)^3*(J 1 0)*(β 0 1)-6*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 0 1)+8*c^3*(κ 1 0)^3*(J 1 0)*(β 0 1)-2*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 1 0)-6*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 0)+8*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 0)+c^2*m*(κ 0 0)^3*(κ 1 0)*(β 1 1)+3*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)-4*c^2*m*(κ 1 0)^4*(β 1 1)-2*c^2*m*(κ 0 0)^3*(κ 1 1)*(β 1 1)-6*c^2*m*(κ 0 0)^2*(κ 1 0)*(κ 1 1)*(β 1 1)+8*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 1)-c^3*(κ 0 0)^3*(J 0 0)*(β 1 1)-3*c^3*(κ 0 0)^2*(κ 1 0)*(J 0 0)*(β 1 1)+4*c^3*(κ 1 0)^3*(J 0 0)*(β 1 1)-2*c^3*(κ 0 0)^3*(J 1 0)*(β 1 1)-6*c^3*(κ 0 0)^2*(κ 1 0)*(J 1 0)*(β 1 1)+8*c^3*(κ 1 0)^3*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![2, 1, 0, 2, 1, 1, 0, 2, 0, 1, 1] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e88 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    -16*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)+16*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 0 0)-16*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 0)+16*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 0)+16*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)-16*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 0 1)+32*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 1)-16*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 1)+16*c^2*m*(κ 1 0)^4*(β 0 1)+16*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 1)+16*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 0 1)+16*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 0 1)+16*c^3*(κ 1 0)^3*(J 0 0)*(β 0 1)+16*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)-16*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 1 1)+32*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 1)-16*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 1 1)+16*c^2*m*(κ 1 0)^4*(β 1 1)+16*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 1)+16*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 1)+8*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 1 1)+8*c^3*(κ 1 0)^3*(J 0 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![1, 2, 0, 2, 0, 2, 1, 0, 1, 1, 0] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e89 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    432*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)+144*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 0 0)-1080*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 0)-288*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 0)+432*c^2*m*(κ 1 0)^4*(β 0 0)-72*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 0)+144*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 0 0)+144*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)-468*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 1)+360*c^2*m*(κ 1 0)^4*(β 0 1)-108*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 1)+216*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 0 1)-72*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 0 1)+144*c^3*(κ 1 0)^3*(J 0 0)*(β 0 1)-144*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)+468*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 1)-360*c^2*m*(κ 1 0)^4*(β 1 1)+108*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 1)-216*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 1)-72*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 1 1)+144*c^3*(κ 1 0)^3*(J 0 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![2, -1, 2, -1, 1, 2, 0, 0, 0, -1, -1] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e90 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    12*c^2*m*(κ 0 0)^4*(β 0 0)-48*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 0)-144*c^2*m*(κ 0 0)^2*(κ 0 1)^2*(β 0 0)-72*c^3*(κ 0 0)^3*(J 0 0)*(β 0 0)-24*c^3*(κ 0 0)^3*(J 1 0)*(β 0 0)+96*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 0 0)+48*c^2*m*(κ 0 0)^4*(β 0 1)+96*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 0 1)-144*c^3*(κ 0 0)^3*(J 0 0)*(β 0 1)-144*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 0 1)-96*c^3*(κ 0 0)^3*(J 1 0)*(β 0 1)-48*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 0 1)+12*c^2*m*(κ 0 0)^4*(β 1 0)-48*c^2*m*(κ 0 0)^2*(κ 0 1)^2*(β 1 0)-72*c^3*(κ 0 0)^3*(J 0 0)*(β 1 0)-96*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 1 0)-24*c^3*(κ 0 0)^3*(J 1 0)*(β 1 0)+24*c^2*m*(κ 0 0)^4*(β 1 1)+48*c^2*m*(κ 0 0)^3*(κ 0 1)*(β 1 1)-96*c^3*(κ 0 0)^3*(J 0 0)*(β 1 1)-144*c^3*(κ 0 0)^2*(κ 0 1)*(J 0 0)*(β 1 1)-48*c^3*(κ 0 0)^3*(J 1 0)*(β 1 1)-48*c^3*(κ 0 0)^2*(κ 0 1)*(J 1 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![-1, 0, 1, 1, 1, 2, 0, -1, 0, 2, 1] 2
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private theorem sp2g4_e91 {c m : K} {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) :
    432*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 0)+144*c^2*m*(κ 0 0)*(κ 0 1)*(κ 1 0)^2*(β 0 0)-1080*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 0)-288*c^2*m*(κ 0 1)*(κ 1 0)^3*(β 0 0)+432*c^2*m*(κ 1 0)^4*(β 0 0)-72*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 0)+144*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 0 0)-144*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 0 1)+468*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 0 1)-360*c^2*m*(κ 1 0)^4*(β 0 1)+108*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 0 1)-216*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 0 1)-216*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 0 1)+432*c^3*(κ 1 0)^3*(J 0 0)*(β 0 1)-144*c^2*m*(κ 0 0)^2*(κ 1 0)^2*(β 1 1)+468*c^2*m*(κ 0 0)*(κ 1 0)^3*(β 1 1)-360*c^2*m*(κ 1 0)^4*(β 1 1)+108*c^2*m*(κ 0 0)*(κ 1 0)^2*(κ 1 1)*(β 1 1)-216*c^2*m*(κ 1 0)^3*(κ 1 1)*(β 1 1)-72*c^3*(κ 0 0)*(κ 1 0)^2*(J 0 0)*(β 1 1)+144*c^3*(κ 1 0)^3*(J 0 0)*(β 1 1) = 0 := by
  have e := sp_hv hall ![2, -1, 2, -1, 1, 2, 0, 0, 0, -1, -1] 1
  simp only [sp2C, sp2A, t48wv, t48SV, t48linV, lowerVecVal, upLow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at e
  linear_combination e

set_option maxHeartbeats 3200000 in
/-- The pair equations at the evaluation points force `β = 0` unless the rank condition fails. -/
theorem sp2g4_cert [CharZero K] {c m : K} (hc : c ≠ 0) (hm : m ≠ 0) {κ J β : Fin 2 → Fin 2 → K}
    (hall : SpHall ![0, 0, 0, c] ![0, 0, 0, m] κ J β) (h : (κ 0 0) ≠ 0 ∨ (κ 1 0) ≠ 0) : β = 0 := by
  have e0 := sp2g4_e0 hall
  have e1 := sp2g4_e1 hall
  have e2 := sp2g4_e2 hall
  have e3 := sp2g4_e3 hall
  have e4 := sp2g4_e4 hall
  have e5 := sp2g4_e5 hall
  have e6 := sp2g4_e6 hall
  have e7 := sp2g4_e7 hall
  have e8 := sp2g4_e8 hall
  have e9 := sp2g4_e9 hall
  have e10 := sp2g4_e10 hall
  have e11 := sp2g4_e11 hall
  have e12 := sp2g4_e12 hall
  have e13 := sp2g4_e13 hall
  have e14 := sp2g4_e14 hall
  have e15 := sp2g4_e15 hall
  have e16 := sp2g4_e16 hall
  have e17 := sp2g4_e17 hall
  have e18 := sp2g4_e18 hall
  have e19 := sp2g4_e19 hall
  have e20 := sp2g4_e20 hall
  have e21 := sp2g4_e21 hall
  have e22 := sp2g4_e22 hall
  have e23 := sp2g4_e23 hall
  have e24 := sp2g4_e24 hall
  have e25 := sp2g4_e25 hall
  have e26 := sp2g4_e26 hall
  have e27 := sp2g4_e27 hall
  have e28 := sp2g4_e28 hall
  have e29 := sp2g4_e29 hall
  have e30 := sp2g4_e30 hall
  have e31 := sp2g4_e31 hall
  have e32 := sp2g4_e32 hall
  have e33 := sp2g4_e33 hall
  have e34 := sp2g4_e34 hall
  have e35 := sp2g4_e35 hall
  have e36 := sp2g4_e36 hall
  have e37 := sp2g4_e37 hall
  have e38 := sp2g4_e38 hall
  have e39 := sp2g4_e39 hall
  have e40 := sp2g4_e40 hall
  have e41 := sp2g4_e41 hall
  have e42 := sp2g4_e42 hall
  have e43 := sp2g4_e43 hall
  have e44 := sp2g4_e44 hall
  have e45 := sp2g4_e45 hall
  have e46 := sp2g4_e46 hall
  have e47 := sp2g4_e47 hall
  have e48 := sp2g4_e48 hall
  have e49 := sp2g4_e49 hall
  have e50 := sp2g4_e50 hall
  have e51 := sp2g4_e51 hall
  have e52 := sp2g4_e52 hall
  have e53 := sp2g4_e53 hall
  have e54 := sp2g4_e54 hall
  have e55 := sp2g4_e55 hall
  have e56 := sp2g4_e56 hall
  have e57 := sp2g4_e57 hall
  have e58 := sp2g4_e58 hall
  have e59 := sp2g4_e59 hall
  have e60 := sp2g4_e60 hall
  have e61 := sp2g4_e61 hall
  have e62 := sp2g4_e62 hall
  have e63 := sp2g4_e63 hall
  have e64 := sp2g4_e64 hall
  have e65 := sp2g4_e65 hall
  have e66 := sp2g4_e66 hall
  have e67 := sp2g4_e67 hall
  have e68 := sp2g4_e68 hall
  have e69 := sp2g4_e69 hall
  have e70 := sp2g4_e70 hall
  have e71 := sp2g4_e71 hall
  have e72 := sp2g4_e72 hall
  have e73 := sp2g4_e73 hall
  have e74 := sp2g4_e74 hall
  have e75 := sp2g4_e75 hall
  have e76 := sp2g4_e76 hall
  have e77 := sp2g4_e77 hall
  have e78 := sp2g4_e78 hall
  have e79 := sp2g4_e79 hall
  have e80 := sp2g4_e80 hall
  have e81 := sp2g4_e81 hall
  have e82 := sp2g4_e82 hall
  have e83 := sp2g4_e83 hall
  have e84 := sp2g4_e84 hall
  have e85 := sp2g4_e85 hall
  have e86 := sp2g4_e86 hall
  have e87 := sp2g4_e87 hall
  have e88 := sp2g4_e88 hall
  have e89 := sp2g4_e89 hall
  have e90 := sp2g4_e90 hall
  have e91 := sp2g4_e91 hall
  have hcm : c ^ 2 * m ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc) hm
  have hA0 : (527446080 : K) * (c ^ 2 * m * ((κ 0 0) ^ 4 * β 0 0)) = 0 := by
    linear_combination (-205889040) * e0 + (5797680) * e1 + (5817420) * e2 + (918000) * e3 + (122400) * e4 + (728280) * e5 + (11900) * e6 + (-23800) * e7 + (136515456) * e10 + (-58990680) * e12 + (-19391400) * e19 + (-1221454080) * e21 + (69809040) * e22 + (-43824564) * e25 + (5332635) * e26 + (1013251680) * e28 + (64260) * e29 + (192780) * e30 + (337750560) * e41 + (249842880) * e47 + (-2891700) * e53 + (8096760) * e55 + (11566800) * e56 + (-31230360) * e59
  have hA1 : (5440 : K) * (c ^ 2 * m * ((κ 0 0) ^ 4 * β 0 1)) = 0 := by
    linear_combination (60) * e2 + (1408) * e10 + (-200) * e19 + (720) * e22 + (-452) * e25 + (55) * e26
  have hA2 : (527446080 : K) * (c ^ 2 * m * ((κ 0 0) ^ 4 * β 1 0)) = 0 := by
    linear_combination (205889040) * e0 + (-5797680) * e1 + (-20360970) * e2 + (-918000) * e3 + (-122400) * e4 + (-728280) * e5 + (-11900) * e6 + (23800) * e7 + (-55847232) * e10 + (58990680) * e12 + (34904520) * e19 + (1221454080) * e21 + (-46539360) * e22 + (31414068) * e25 + (-6302205) * e26 + (-1013251680) * e28 + (-64260) * e29 + (-192780) * e30 + (-337750560) * e41 + (-249842880) * e47 + (2891700) * e53 + (-8096760) * e55 + (-11566800) * e56 + (31230360) * e59
  have hA3 : (1318615200 : K) * (c ^ 2 * m * ((κ 0 0) ^ 4 * β 1 1)) = 0 := by
    linear_combination (-202419000) * e0 + (6568800) * e1 + (36358875) * e2 + (2019600) * e3 + (269280) * e4 + (571200) * e5 + (26180) * e6 + (-52360) * e7 + (-201670560) * e10 + (-46267200) * e12 + (-38782800) * e19 + (-1526817600) * e21 + (-58174200) * e22 + (31026240) * e25 + (2423925) * e26 + (1596218400) * e28 + (141372) * e29 + (424116) * e30 + (532072800) * e41 + (312303600) * e47 + (-6361740) * e53 + (10120950) * e55 + (14458500) * e56 + (-39037950) * e59
  have hB0 : (4396600367492448783209371270963200 : K) * (c ^ 2 * m * ((κ 1 0) ^ 4 * β 0 0)) = 0 := by
    linear_combination (-2809326719138423578666257485721600) * e0 + (227009083794907139332844716684800) * e1 + (-1627392010149401871855262642574400) * e2 + (-1169593160201786045830864852569600) * e3 + (-60714061032086205325092243002880) * e4 + (10767306984717066240142282464000) * e5 + (-2856812730324747458860371108480) * e6 + (5181512212594389132383410709760) * e7 + (-1344387255997585370259922329600) * e8 + (-832112687906965737371598928128000) * e9 + (7053028262170960471655377624657920) * e10 + (569955585552053873471966690150400) * e11 + (-872151865762082365451524879584000) * e12 + (944544845759877631112662425600) * e13 + (-4634584195262930329009933519660800) * e14 + (1359520775777626943906471624121600) * e15 + (-123071831115607754615713062412800) * e16 + (548045571978457064993064536064000) * e17 + (290711724099916889947342930783200) * e18 + (-926356078591807817860464610684800) * e19 + (-1540618939489297477912577126400) * e20 + (-4104399636610779031668760880102400) * e21 + (12613511142278164998784671962227200) * e22 + (-3290364863928802328315240405700) * e23 + (-51868926904203774447276360499200) * e24 + (-6576720265199462069033485025762880) * e25 + (627386754018001792174035012111600) * e26 + (-114762434678319911710244136940800) * e27 + (-3958590271814067071723526136166400) * e28 + (-2105081789149240292149058224512) * e29 + (15607014260704876837905231579264) * e30 + (5043432802235803626314873538000) * e31 + (73582273362346076559606647731200) * e32 + (-4607074431902109977809679635200) * e33 + (6911808351999183657023966271900) * e34 + (-5588424163434698006358452336640000) * e35 + (741846834547344483035526126604800) * e36 + (-202043589289533473371016857228800) * e37 + (175305573801691684262600513126400) * e38 + (18317205791292456371247558681600) * e39 + (-128523938885960383856124520012800) * e40 + (-1213000085310930565065164734156800) * e41 + (-97194198119497026337693722470400) * e42 + (198654628622618081619675990720000) * e43 + (-2130543592103132913299377478400) * e44 + (374310782457098701809269954764800) * e45 + (3864012077249355099396569875200) * e46 + (-860406569068846608934641721497600) * e47 + (-138971215086103572998265571622400) * e48 + (-222443137989873463675635508838400) * e49 + (185391003504857092717869235008000) * e50 + (-182748887813591302991746554892800) * e51 + (2871924034941945633397014467020800) * e52 + (728750633842714998960818455098240) * e53 + (56767545263215622495821083955200) * e54 + (-45329180191445430904411725215040) * e55 + (-66822584402745273522049369367040) * e56 + (-1443389993177411043139790342025) * e57 + (98109697816461435412808863641600) * e58 + (175463699508376843629037001097600) * e59 + (-948339284996253730909592645222400) * e60 + (2328402743493483829961547143884800) * e61 + (-1159765720241844996211182457651200) * e62 + (355842436729503789109628972236800) * e63 + (-12927121627915687565552239155200) * e64 + (-17574266862948436903686119270400) * e65 + (194033561957790319163462261990400) * e66 + (35077410662854806375273352454400) * e67 + (-2367333450972410196503940249600) * e68 + (-2658969666566577738803025094400) * e69 + (-832930025143823980384776307200) * e70 + (416465012571911990192388153600) * e71 + (9331838128404364904694741285734400) * e72 + (63878756271627040874470551859200) * e73 + (-203423080009029230613292646400) * e74 + (2608860426420194590078882764800) * e75 + (-177605238497405885096672177049600) * e76 + (2443218220698712098499168819200) * e77 + (62728366708117177896183328512000) * e78 + (-21306001058751691768535462246400) * e79 + (-194388396238994052675387444940800) * e80 + (-477895117019636869583791219200) * e81 + (4472982453799042015976381952000) * e82 + (74147712663291154558545169612800) * e83 + (-1971400668843075008707161907200) * e84 + (59317495123168933576842883075200) * e85 + (-68226849807145360602813723888000) * e86 + (2556663994994239035400694169600) * e87 + (117196883833244579872610178585600) * e88 + (33396138515253171394946054361600) * e89 + (5326500264687922942133865561600) * e90 + (-24354191176980148936158888384000) * e91
  have hB1 : (19584 : K) * (c ^ 2 * m * ((κ 1 0) ^ 4 * β 0 1)) = 0 := by
    linear_combination (3384) * e2 + (-14592) * e10 + (12240) * e14 + (-2448) * e15 + (-612) * e18 + (2184) * e19 + (-23040) * e22 + (12492) * e25 + (-1233) * e26 + (272) * e27
  have hB2 : (258623551028967575482904192409600 : K) * (c ^ 2 * m * ((κ 1 0) ^ 4 * β 1 0)) = 0 := by
    linear_combination (165254512890495504627426910924800) * e0 + (-13353475517347478784284983334400) * e1 + (32499286834426787426731887816000) * e2 + (68799597658928590931227344268800) * e3 + (3571415354828600313240720176640) * e4 + (-633370999101003896478957792000) * e5 + (168047807666161615227080653440) * e6 + (-304794836034964066610788865280) * e7 + (79081603293975610015289548800) * e8 + (48947805170997984551270525184000) * e9 + (-105549964191095280598215237980160) * e10 + (-33526799150120816086586275891200) * e11 + (51303050927181315614795581152000) * e12 + (-55561461515286919477215436800) * e13 + (-50656839064860626470692974649600) * e14 + (-15315922582618514594360518022400) * e15 + (7239519477388691447983121318400) * e16 + (-32237974822262180293709678592000) * e17 + (-4977710698453432543200214850400) * e18 + (12021490115839608017883749424000) * e19 + (90624643499370439877210419200) * e20 + (241435272741810531274632992947200) * e21 + (-304593179423255717861833907673600) * e22 + (193550874348753078136190612100) * e23 + (3051113347306104379251550617600) * e24 + (148209606378384307567377971019840) * e25 + (-13372261677651033755818681734000) * e26 + (-433256076916555492876768531200) * e27 + (232858251283180415983736831539200) * e28 + (123828340538190605420532836736) * e29 + (-918059662394404519876778328192) * e30 + (-296672517778576683900874914000) * e31 + (-4328369021314475091741567513600) * e32 + (271004378347182939871157625600) * e33 + (-406576961882304921001409780700) * e34 + (328730833143217529785791313920000) * e35 + (-43638049091020263707972125094400) * e36 + (11884917017031380786530403366400) * e37 + (-10312092576570099074270618419200) * e38 + (-1077482693605438610073385804800) * e39 + (7560231699174140226830854118400) * e40 + (71352946194760621474421454950400) * e41 + (5717305771735119196334924851200) * e42 + (-11685566389565769507039764160000) * e43 + (125326093653125465488198675200) * e44 + (-22018281321005805988780585574400) * e45 + (-227294828073491476435092345600) * e46 + (50612151121696859349096571852800) * e47 + (8174777358006092529309739507200) * e48 + (13084890469992556686802088755200) * e49 + (-10905353147344534865757013824000) * e50 + (10749934577270076646573326758400) * e51 + (-168936707937761507846883203942400) * e52 + (-42867684343689117585930497358720) * e53 + (-3339267368424448382107122585600) * e54 + (2666422364202672406141866189120) * e55 + (3930740258985016089532315845120) * e56 + (84905293716318296655281784825) * e57 + (-5771158695085966788988756684800) * e58 + (-10321394088728049625237470652800) * e59 + (55784663823309042994681920307200) * e60 + (-136964867264322578233032184934400) * e61 + (68221512955402646835951909273600) * e62 + (-20931908042911987594684057190400) * e63 + (760418919289158092091308185600) * e64 + (1033780403702849229628595251200) * e65 + (-11413738938693548186086015411200) * e66 + (-2063377097814988610310197203200) * e67 + (139254908880730011559055308800) * e68 + (156409980386269278753119123200) * e69 + (48995883831989645904986841600) * e70 + (-24497941915994822952493420800) * e71 + (-548931654612021464982043605043200) * e72 + (-3757573898331002404380620697600) * e73 + (11966063529942895918428979200) * e74 + (-153462378024717328828169574400) * e75 + (10447366970435640299804245708800) * e76 + (-143718718864630123441127577600) * e77 + (-3689903924006892817422548736000) * e78 + (1253294179926570104031497779200) * e79 + (11434611543470238392669849702400) * e80 + (28111477471743345269634777600) * e81 + (-263116614929355412704493056000) * e82 + (-4361630156664185562267362918400) * e83 + (115964745226063235806303641600) * e84 + (-3489264419009937269226051945600) * e85 + (4013344106302668270753748464000) * e86 + (-150391999705543472670629068800) * e87 + (-6893934343132034110153539916800) * e88 + (-1964478736191363023232120844800) * e89 + (-313323544981642526007874444800) * e90 + (1432599480998832290362287552000) * e91
  have hB3 : (5689718122637286660623892233011200 : K) * (c ^ 2 * m * ((κ 1 0) ^ 4 * β 1 1)) = 0 := by
    linear_combination (-8934313605238533818712854997964800) * e0 + (-174533414918499112369077295372800) * e1 + (3187172018005627554480429776232000) * e2 + (725985011084641452622932267686400) * e3 + (61571944918396208441151272977920) * e4 + (38634880070063401344738235872000) * e5 + (8550548587682742652270396072320) * e6 + (-13706254806107044763270230967040) * e7 + (1730822567626233787201709875200) * e8 + (313714275032519366351880619008000) * e9 + (-5927957694461350028769443258019840) * e10 + (1125210120579801060477874309785600) * e11 + (-3129425285675135508923797105632000) * e12 + (-1824253350515397896799108096000) * e13 + (11681919566956100004497132709484800) * e14 + (-1324263456264267467332472802067200) * e15 + (251554526577198097044758401881600) * e16 + (-376600956253033696321739799859200) * e17 + (-431216113968205749492338982506400) * e18 + (189656072187473439593622710179200) * e19 + (1509989079721120513362000384000) * e20 + (-34075918481193957638715375827635200) * e21 + (-14794112084278713576332307193382400) * e22 + (3224947380224697815158881679500) * e23 + (33648223917701523084119365939200) * e24 + (7612823881553594673426323975760960) * e25 + (-601026388122715926363347942386800) * e26 + (253566608029767001406764359648000) * e27 + (38061279312716080259408377746892800) * e28 + (-47108353386869303043852070272) * e29 + (35047281737945914756242040301184) * e30 + (-48661943930249700231345611336400) * e31 + (-51685553343736711325509069132800) * e32 + (13196994153270857065071171936000) * e33 + (4869034986573973188565365041100) * e34 + (6611608100328694169511904572211200) * e35 + (-477151771185981974848664624140800) * e36 + (510060005934376233194883736588800) * e37 + (-157743750470893005669151374950400) * e38 + (-11781525214468690737004064793600) * e39 + (208233453092890046902788135859200) * e40 + (12437541273791722228815193298841600) * e41 + (105942930429271194572385432729600) * e42 + (-5279238298162024894446012633600) * e43 + (9698876665280112849639660806400) * e44 + (-768405573012194645236496247398400) * e45 + (-8098099331888048831287263878400) * e46 + (8093072242982617727999623885670400) * e47 + (729114180734900561275850162803200) * e48 + (78372589678449097176447728025600) * e49 + (451790915310155834207900307417600) * e50 + (186381287398252149404385833510400) * e51 + (-5525078987303994294473073035212800) * e52 + (-1913692827416085907288818652229760) * e53 + (39278641667237059333705630617600) * e54 + (302415644910945177946649821302720) * e55 + (437175110874356037805950366635520) * e56 + (-2796043129825709451841012438425) * e57 + (-68914071124982281767345425510400) * e58 + (-1170723322282771350254547528912000) * e59 + (434821382357347288319118778368000) * e60 + (-890865570949980930851897129472000) * e61 + (448410528169551974945515251916800) * e62 + (91798492998650508190511748403200) * e63 + (18383291160608309859914246502400) * e64 + (44860542557729964241557888460800) * e65 + (-74238797579165077570991427456000) * e66 + (4962977111308687752438049939200) * e67 + (5545596232154915355279984076800) * e68 + (2397209005478810733948117318400) * e69 + (885362509165452878928153139200) * e70 + (-442681254582726439464076569600) * e71 + (-4302417903281893788488047743436800) * e72 + (102400666294834777557284061696000) * e73 + (71671321150845082008639897600) * e74 + (-430291149326176939597575116800) * e75 + (151638017559153497604395767296000) * e76 + (241515730552945271067345254400) * e77 + (-64046671330495758181819969996800) * e78 + (49910366089394238197519856691200) * e79 + (211885860858542389144770865459200) * e80 + (-15608342854106962876098244339200) * e81 + (-957871966359519409635466444800) * e82 + (-26124196559483032392149242675200) * e83 + (-1323441197582893119807416524800) * e84 + (-18224305188858955102495375843200) * e85 + (61837790941249573684374864000) * e86 + (-405768888384356954701732987699200) * e87 + (-97048862495470705566729096576000) * e88 + (-2997634455517033209300520204800) * e89 + (-12477591522348559549379964172800) * e90 + (16290051691721889736489541414400) * e91
  have hD : ∀ (D : ℕ), D ≠ 0 → ∀ y : K, (D : K) * y = 0 → y = 0 := fun D hD y hy ↦
    (mul_eq_zero.mp hy).resolve_left (Nat.cast_ne_zero.mpr hD)
  rcases h with h | h
  · have h4 : (κ 0 0) ^ 4 ≠ 0 := pow_ne_zero 4 h
    have b0 : β 0 0 = 0 :=
      ((mul_eq_zero.mp ((mul_eq_zero.mp (hD 527446080 (by norm_num) _ hA0)).resolve_left hcm)).resolve_left h4)
    have b1 : β 0 1 = 0 :=
      ((mul_eq_zero.mp ((mul_eq_zero.mp (hD 5440 (by norm_num) _ hA1)).resolve_left hcm)).resolve_left h4)
    have b2 : β 1 0 = 0 :=
      ((mul_eq_zero.mp ((mul_eq_zero.mp (hD 527446080 (by norm_num) _ hA2)).resolve_left hcm)).resolve_left h4)
    have b3 : β 1 1 = 0 :=
      ((mul_eq_zero.mp ((mul_eq_zero.mp (hD 1318615200 (by norm_num) _ hA3)).resolve_left hcm)).resolve_left h4)
    funext a b
    fin_cases a <;> fin_cases b <;> first | exact b0 | exact b1 | exact b2 | exact b3
  · have h4 : (κ 1 0) ^ 4 ≠ 0 := pow_ne_zero 4 h
    have b0 : β 0 0 = 0 :=
      ((mul_eq_zero.mp ((mul_eq_zero.mp (hD 4396600367492448783209371270963200 (by norm_num) _ hB0)).resolve_left hcm)).resolve_left h4)
    have b1 : β 0 1 = 0 :=
      ((mul_eq_zero.mp ((mul_eq_zero.mp (hD 19584 (by norm_num) _ hB1)).resolve_left hcm)).resolve_left h4)
    have b2 : β 1 0 = 0 :=
      ((mul_eq_zero.mp ((mul_eq_zero.mp (hD 258623551028967575482904192409600 (by norm_num) _ hB2)).resolve_left hcm)).resolve_left h4)
    have b3 : β 1 1 = 0 :=
      ((mul_eq_zero.mp ((mul_eq_zero.mp (hD 5689718122637286660623892233011200 (by norm_num) _ hB3)).resolve_left hcm)).resolve_left h4)
    funext a b
    fin_cases a <;> fin_cases b <;> first | exact b0 | exact b1 | exact b2 | exact b3

end

end IntegrableSystems.CubeType.O2ConjS1
