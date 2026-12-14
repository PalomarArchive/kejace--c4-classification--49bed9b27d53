module

public import IntegrableSystems.Classification.CubeTypeO2Thm12PairEStage
public import IntegrableSystems.Classification.CubeTypeO2Thm12PairEIdent

/-!
# Theorem 10 (e): the coefficients of size `≤ 4` of a stage-frame pair (ticket O2F-23)

After `chainE` the table entries are linear forms in the free coordinates; evaluating them under the
relations of the two branches gives the coefficients of the candidates:

* `β = c 33 ≠ 0`: `Rb β = L_{cZe} + β·Q_e(−1) = candP cZe β (−1)`. The lower part of the stage-frame pair
  has the coefficients of `Rb β` up to size `3`, the upper part those of the `G₅`-image
  `cubePull (Rb β) (upLift (mobL sE))`, `sE = (0,0,0,0,−β)`, which moves the pivot `{0,7}`
  (`agreeE_pos`).
* `β = 0`: both parts have the coefficients of `oddP cZe σ`, `σ² = −c 7`, up to size `4`
  (`agreeE_zero`).

The checks of the tables are kernel computations (`chk_*`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12PairECoef

open Function Finset MvPolynomial JetCert TropicalCross
open O2MainConditional O2Thm5Segre O2Thm5Cases O2Thm5Family O2Thm5Normal O2Thm5Ident
  O2Thm5Statement O2Thm5KernelBridge O2Thm5SignCase O2Thm5ParamRig O2SepIrr O2PairTower
  O2Thm12Pair O2Thm12 O2Thm12Rigidity O2Thm12PairParam O2Thm12PairGauge O2Thm12PairRig
  O2Thm12PairA O2Thm12PairStage QuarticBinomials O2Thm12PairSign O2Thm12PairEGauge
  O2Thm12PairESub O2Thm12PairEStage O2Thm5CaseE O2Thm12Stage

/-- The integer coefficients of `Q_e(−1)`. -/
def qeZ (T : Finset (Fin 8)) : ℤ :=
  (if T = {0, 7} then -1 else 0) + (if T = {0, 5} then 1 else 0) + (if T = {2, 7} then 1 else 0) +
  (if T = {2, 5} then -1 else 0) + (if T = {1, 3} then -1 else 0) + (if T = {1, 6} then 1 else 0) +
  (if T = {3, 4} then 1 else 0) + (if T = {4, 6} then -1 else 0)

/-- The coefficient of `T` in `L_{cZe} + β Q_e(−1)`, as a formal polynomial in `β = v₃₃`. -/
def candF (T : Finset (Fin 8)) : FPoly :=
  [(if T.card = 1 then ∑ v ∈ T, cZe v else 0, []), (qeZ T, [(33, 1)])]

/-- The coefficient of `T` in the `G₅`-image of the candidate on the upper side. -/
def upF (T : Finset (Fin 8)) : FPoly :=
  if 7 ∈ T then candF T ++ FPoly.neg (FPoly.mul (FPoly.var 33) (candF (T.erase 7))) else candF T

/-- The relations of the branch `β ≠ 0`. -/
def ρp : ℕ → FPoly := fun n ↦
  if n = 5 ∨ n = 9 ∨ n = 18 ∨ n = 65 ∨ n = 7 ∨ n = 19 then []
  else if n = 129 then [(-1, [(33, 1)])] else FPoly.var n

/-- The relations of the branch `β = 0`. -/
def ρz : ℕ → FPoly := fun n ↦
  if n = 5 ∨ n = 9 ∨ n = 18 ∨ n = 65 ∨ n = 33 ∨ n = 129 then []
  else if n = 19 then [(-1, [(7, 1)])] else FPoly.var n

/-- The tables of the stages 1 and 3. -/
def Tab : List (ℕ × FPoly) := M1M1M1S1.tblOut ++ M1M1M1S3.tblOut

set_option maxRecDepth 100000 in
theorem chk_lo : ∀ l ∈ ks2 ++ ks3,
    FPoly.norm (FPoly.sub ρp (subst Tab l)) = FPoly.norm (candF l.toFinset) := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk_up : ∀ l ∈ ks2 ++ ks3,
    FPoly.norm (FPoly.sub ρp (substU Tab l)) = FPoly.norm (upF l.toFinset) := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk_z2 : ∀ l ∈ ks2, FPoly.norm (FPoly.sub ρz (subst Tab l)) = [] ∧
    FPoly.norm (FPoly.sub ρz (substU Tab l)) = [] := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk_z3 : ∀ l ∈ ks3, FPoly.norm (FPoly.sub ρz (subst Tab l)) = FPoly.norm (entry3 cZe l) ∧
    FPoly.norm (FPoly.sub ρz (substU Tab l)) = FPoly.norm (entry3 cZe l) := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk_z4 : ∀ l ∈ ks4, subst (Tab ++ M1M1M1S5.tblOut) l = [] ∧
    substU (Tab ++ M1M1M1S5.tblOut) l = [] := by decide +kernel

theorem code_ks4_lt : ∀ l ∈ ks4, code l < 256 := by decide +kernel

noncomputable section

variable {K : Type*} [Field K]

/-- The candidate `L_{cZe} + β Q_e(−1)`. -/
def Rb (β : K) : MvPolynomial (Fin 8) K := candP (fun v ↦ (cZe v : K)) β (-1)

theorem cf_Rb (β : K) (T : Finset (Fin 8)) :
    cf (Rb β) T = (if T.card = 1 then ∑ v ∈ T, (cZe v : K) else 0) + β * (qeZ T : K) := by
  rw [Rb, cf_candP, cfLin]
  congr 2
  simp only [qeC, qeZ]
  push_cast
  norm_num

theorem cf_Rb_empty (β : K) : cf (Rb β) ∅ = 0 := by
  have : qeZ ∅ = 0 := by decide
  simp [cf_Rb, this]

theorem cf_Rb_single (β : K) (v : Fin 8) : cf (Rb β) {v} = (cZe v : K) := by
  rw [cf_Rb]
  have : qeZ {v} = 0 := by revert v; decide
  simp [this]

theorem eval_candF (c : ℕ → K) (T : Finset (Fin 8)) :
    FPoly.eval (candF T) c =
      (if T.card = 1 then ∑ v ∈ T, (cZe v : K) else 0) + c 33 * (qeZ T : K) := by
  simp only [candF, FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, List.sum_cons, List.sum_nil, pow_one, mul_one, add_zero]
  split_ifs <;> push_cast <;> ring

theorem eval_candF_eq {c : ℕ → K} (T : Finset (Fin 8)) : FPoly.eval (candF T) c = cf (Rb (c 33)) T := by
  rw [eval_candF, cf_Rb]

theorem eval_upF {c : ℕ → K} (T : Finset (Fin 8)) :
    FPoly.eval (upF T) c =
      cf (Rb (c 33)) T + if 7 ∈ T then (-c 33) * cf (Rb (c 33)) (T.erase 7) else 0 := by
  unfold upF
  split_ifs with h
  · rw [← FPoly.add, FPoly.eval_add, FPoly.eval_neg, FPoly.eval_mul, FPoly.eval_var,
      eval_candF_eq, eval_candF_eq]
    ring
  · rw [eval_candF_eq, add_zero]

end

end IntegrableSystems.CubeType.O2Thm12PairECoef
