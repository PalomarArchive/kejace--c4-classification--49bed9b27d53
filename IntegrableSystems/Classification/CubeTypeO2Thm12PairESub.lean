module

public import IntegrableSystems.Classification.CubeTypeO2Thm12PairSign

/-!
# Theorem 10 (e): evaluating stage-table entries under linear relations (ticket O2F-23)

For the classes `(1, ±1)` the stage tables are linear forms in the free coordinates, which are tied by
linear relations (for example `v₁₂₉ = −v₃₃`, `v₁₉ = −v₇`). A relation `ρ : ℕ → FPoly` is applied to a
formal polynomial by `FPoly.sub`; `eval_eq_eval_sub` says that, for a valuation `c` with
`c n = eval (ρ n) c`, evaluating before or after the substitution agrees. The checks that every table
entry reduces to the expected normal form are then kernel computations (`decide +kernel`).

* `cf_low_eq_rel`: the version of `PairSign.cf_low_eq` with the table entries compared after
  substitution of the relations.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12PairESub

open Function Finset MvPolynomial JetCert TropicalCross
open O2MainConditional O2Thm5Segre O2Thm5Cases O2Thm5Family O2Thm5Normal O2Thm5Ident
  O2Thm5Statement O2Thm5KernelBridge O2Thm5SignCase O2Thm5ParamRig O2SepIrr O2PairTower
  O2Thm12Pair O2Thm12 O2Thm12Rigidity O2Thm12PairParam O2Thm12PairGauge O2Thm12PairRig
  O2Thm12PairA O2Thm12PairStage QuarticBinomials O2Thm12PairSign

/-- The `e`-th power of a formal polynomial. -/
def FPoly.pw (q : FPoly) : ℕ → FPoly
  | 0 => [(1, [])]
  | e + 1 => FPoly.mul q (FPoly.pw q e)

/-- Substitution into a monomial. -/
def monoSub (ρ : ℕ → FPoly) : FMono → FPoly
  | [] => [(1, [])]
  | (n, e) :: m => FPoly.mul (FPoly.pw (ρ n) e) (monoSub ρ m)

/-- Substitution of the variables of a formal polynomial by formal polynomials. -/
def FPoly.sub (ρ : ℕ → FPoly) (p : FPoly) : FPoly :=
  p.flatMap fun t ↦ (monoSub ρ t.2).map fun u ↦ (t.1 * u.1, u.2)

section

variable {R : Type*} [CommRing R]

theorem eval_pw (q : FPoly) (e : ℕ) (c : ℕ → R) :
    FPoly.eval (FPoly.pw q e) c = FPoly.eval q c ^ e := by
  induction e with
  | zero => simp [FPoly.pw, FPoly.eval, FMono.eval]
  | succ e ih => rw [FPoly.pw, FPoly.eval_mul, ih, pow_succ]; ring

theorem eval_monoSub (ρ : ℕ → FPoly) (m : FMono) (c : ℕ → R) :
    FPoly.eval (monoSub ρ m) c = FMono.eval m (fun n ↦ FPoly.eval (ρ n) c) := by
  induction m with
  | nil => simp [monoSub, FPoly.eval, FMono.eval]
  | cons t m ih =>
    obtain ⟨n, e⟩ := t
    rw [monoSub, FPoly.eval_mul, eval_pw, ih, FMono.eval_cons]

theorem eval_sub (ρ : ℕ → FPoly) (p : FPoly) (c : ℕ → R) :
    FPoly.eval (FPoly.sub ρ p) c = FPoly.eval p (fun n ↦ FPoly.eval (ρ n) c) := by
  induction p with
  | nil => simp [FPoly.sub]
  | cons t p ih =>
    have h1 : FPoly.eval ((monoSub ρ t.2).map fun u ↦ (t.1 * u.1, u.2)) c =
        (t.1 : R) * FPoly.eval (monoSub ρ t.2) c := by
      generalize monoSub ρ t.2 = q
      induction q with
      | nil => simp
      | cons u q ihq =>
        simp only [List.map_cons, FPoly.eval_cons, ihq, Int.cast_mul]
        ring
    have h2 : FPoly.sub ρ (t :: p) =
        ((monoSub ρ t.2).map fun u ↦ (t.1 * u.1, u.2)) ++ FPoly.sub ρ p := by
      simp [FPoly.sub]
    rw [h2, ← FPoly.add, FPoly.eval_add, h1, ih, FPoly.eval_cons, eval_monoSub]

/-- Evaluating before or after substituting relations that `c` satisfies. -/
theorem eval_eq_eval_norm_sub (ρ : ℕ → FPoly) {c : ℕ → R} (hρ : ∀ n, c n = FPoly.eval (ρ n) c)
    (p : FPoly) : FPoly.eval p c = FPoly.eval (FPoly.norm (FPoly.sub ρ p)) c := by
  rw [FPoly.eval_norm, eval_sub]
  have : (fun n ↦ FPoly.eval (ρ n) c) = c := funext fun n ↦ (hρ n).symm
  rw [this]

end

end IntegrableSystems.CubeType.O2Thm12PairESub
