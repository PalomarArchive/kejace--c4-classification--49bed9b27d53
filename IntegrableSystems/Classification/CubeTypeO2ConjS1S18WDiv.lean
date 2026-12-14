module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18WCross
public import IntegrableSystems.Classification.CubeTypeO2ConjS1RestrictGA

/-!
# Proposition 86.11, GA step: first pieces (O2F-86r)

Jet tower `docs/conjectures/o2-jet-tower.md` §86.6, proof of Proposition 86.11.

* `loVal_eq_psi_of_wform`: with the W-form `γ(X_v)·P = A·N_v + (X_p − X_v)(X_q − X_v)·w`, a lower cube
  whose slots `v` and `p` (or `v` and `q`) carry the same value `u`, with nonzero slope and `γ(u) ≠ 0`,
  has the solved value `ψ(u)` exactly (the cubes `124`, `134` on `{x₁ = x₄}` for `v = 3`; `123`, `124` on
  `{x₁ = x₂}` and `134`, `234` on `{x₃ = x₄}` for `v = 2`).

Not claimed: `Prop86_11Div`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2LevelIdeal O2ConjS O2ConjSInfra

noncomputable section

variable {K : Type*} [Field K]

theorem loPt_ne_seven {L : Type*} [Field L] (z : Fin 11 → L) (ℓ : Fin 4) {t s : L} {k : Fin 8}
    (hk : k ≠ 7) : loPt z ℓ t k = loPt z ℓ s k := by
  fin_cases k <;> simp_all [loPt]

theorem loPt_seven {L : Type*} [Field L] (z : Fin 11 → L) (ℓ : Fin 4) (t : L) : loPt z ℓ t 7 = t := by
  simp [loPt]

/-- At a point of the data whose lower cube `ℓ` has equal values in slots `v` and `s` (`s` one of the
two other level-one slots), the W-form gives `γ(u)·P(cube, t) = A(cube)·N(u, t)`, so the solved value
is `ψ(u)`. -/
theorem loVal_eq_psi_of_wform {L : Type*} [Field L] [Algebra K L] {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) {m : Fin 4 → K} {v : Fin 8} {w : MvPolynomial (Fin 8) K}
    (hW : (C (m 0) + C (m 1) * X v) * R =
      pderiv 7 R * nV m v + (X (oth v).1 - X v) * (X (oth v).2 - X v) * w)
    (z : Fin 11 → L) (ℓ : Fin 4) (hA : loA R z ℓ ≠ 0)
    (hs : loPt z ℓ 0 (oth v).1 = loPt z ℓ 0 v ∨ loPt z ℓ 0 (oth v).2 = loPt z ℓ 0 v)
    (hv7 : v ≠ 7) (hp7 : (oth v).1 ≠ 7) (hq7 : (oth v).2 ≠ 7)
    (hγ : algebraMap K L (m 0) + algebraMap K L (m 1) * loPt z ℓ 0 v ≠ 0) :
    loVal R z ℓ = -(algebraMap K L (m 2) + algebraMap K L (m 3) * loPt z ℓ 0 v) /
      (algebraMap K L (m 0) + algebraMap K L (m 1) * loPt z ℓ 0 v) := by
  set t := loVal R z ℓ
  have hroot := aeval_loPt_loVal hR z hA
  have e := congrArg (aeval (loPt z ℓ t)) hW
  -- the slots of `loPt z ℓ t` other than `7` do not depend on `t`
  have sl : ∀ k : Fin 8, k ≠ 7 → loPt z ℓ t k = loPt z ℓ 0 k := fun k hk ↦ loPt_ne_seven z ℓ hk
  have h7 : loPt z ℓ t 7 = t := loPt_seven z ℓ t
  -- `∂₇R` at the cube is the slope
  have hA' : aeval (loPt z ℓ t) (pderiv 7 R) = loA R z ℓ := by
    obtain ⟨he, h7v⟩ := (aff_of_degreeOf_le (hR 7)).eq
    have hz : (7 : Fin 8) ∉ (zs 7 R).vars := notMem_vars_zs_self 7 R
    have key : ∀ s : L, aeval (loPt z ℓ s) R =
        s * aeval (loPt z ℓ t) (pderiv 7 R) + aeval (loPt z ℓ t) (zs 7 R) := by
      intro s
      rw [← loPt_update z ℓ s, ← loPt_update z ℓ t]
      conv_lhs => rw [he]
      rw [map_add, map_mul, aeval_X, Function.update_self,
        aeval_update_of_notMem h7v _ s t, aeval_update_of_notMem hz _ s t]
    rw [loA, loB, key 1, key 0]; ring
  simp only [map_mul, map_add, map_sub, aeval_X, aeval_C, hroot, mul_zero, nV, hA', sl v hv7,
    sl _ hp7, sl _ hq7, h7] at e
  have hfac : (loPt z ℓ 0 (oth v).1 - loPt z ℓ 0 v) * (loPt z ℓ 0 (oth v).2 - loPt z ℓ 0 v) = 0 := by
    rcases hs with h | h <;> rw [h] <;> ring
  rw [hfac, zero_mul, add_zero] at e
  have hN : (algebraMap K L (m 0) + algebraMap K L (m 1) * loPt z ℓ 0 v) * t +
      (algebraMap K L (m 2) + algebraMap K L (m 3) * loPt z ℓ 0 v) = 0 :=
    (mul_eq_zero.mp (by rw [hroot, mul_zero] at e; exact e.symm)).resolve_left hA
  rw [eq_div_iff hγ]; linear_combination hN

end

end IntegrableSystems.CubeType.O2ConjS1
