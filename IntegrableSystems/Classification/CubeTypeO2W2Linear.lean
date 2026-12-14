module

public import IntegrableSystems.Classification.CubeTypeO2ConjS2Defs
public import IntegrableSystems.Classification.CubeTypeO2ConjSFamily

/-!
# conjS infrastructure: a linear factor `X₇ - c` excludes a good rule

Ticket O2F-34 of `docs/formalization/o2-conjS-tickets.md` (§3). Placed in its own module
(rather than `CubeTypeO2W2Coinc`, the file named in the ticket, which belongs to O2F-31).

* `X7_sub_dvd_w2Poly`: if `X₃ - c` divides every `F a b`, then `X₇ - c` divides `w2Poly F`
  (`levelArgs a b` sends the slot `3` to `7`).
* `not_goodRule_of_X7_sub_dvd`: a good rule (multi-affine, irreducible, full support, generically
  agreeing) is not divisible by any `X₇ - c`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjSInfra

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ConjS2

noncomputable section

variable {K : Type*} [Field K]

theorem X7_sub_dvd_w2Poly {F : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K} {c : K}
    (h : ∀ a b, (X 3 - C c) ∣ F a b) : (X 7 - C c) ∣ w2Poly F := by
  unfold w2Poly
  refine Finset.dvd_sum fun a _ ↦ Finset.dvd_sum fun b _ ↦ ?_
  obtain ⟨G, hG⟩ := h a b
  refine Dvd.dvd.mul_left ?_ _
  refine ⟨rename (levelArgs a b) G, ?_⟩
  rw [hG, map_mul, map_sub, rename_X, rename_C]
  have : levelArgs a b 3 = 7 := rfl
  rw [this]

private theorem degreeOf_eq_zero_of_isUnit {σ : Type*} {q : MvPolynomial σ K} (hq : IsUnit q)
    (v : σ) : q.degreeOf v = 0 := by
  obtain ⟨r, hr⟩ := hq.exists_right_inv
  have hq0 : q ≠ 0 := left_ne_zero_of_mul_eq_one hr
  have hr0 : r ≠ 0 := right_ne_zero_of_mul_eq_one hr
  have := degreeOf_mul_eq (n := v) hq0 hr0
  rw [hr] at this
  simp at this
  omega

private theorem degreeOf_X_sub_C_pos (c : K) : 0 < (X 7 - C c : MvPolynomial (Fin 8) K).degreeOf 7 := by
  have h : (X 7 - C c : MvPolynomial (Fin 8) K).coeff (Finsupp.single 7 1) ≠ 0 := by
    rw [coeff_sub, coeff_X, coeff_C]
    have : (0 : Fin 8 →₀ ℕ) ≠ Finsupp.single 7 1 := fun e ↦ by
      have := congrArg (fun m ↦ m 7) e; simp at this
    simp [this]
  have := monomial_le_degreeOf (7 : Fin 8) (mem_support_iff.mpr h)
  have h1 : 1 ≤ (X 7 - C c : MvPolynomial (Fin 8) K).degreeOf 7 := by simpa using this
  omega

theorem not_goodRule_of_X7_sub_dvd {P : MvPolynomial (Fin 8) K} {c : K} (h : (X 7 - C c) ∣ P) :
    ¬ GoodRule P := by
  rintro ⟨-, hirr, hv, -⟩
  obtain ⟨Q, hQ⟩ := h
  rcases hirr.isUnit_or_isUnit hQ with hu | hu
  · have := degreeOf_le_of_dvd (p := X 7 - C c) (q := 1) (isUnit_iff_dvd_one.mp hu) one_ne_zero 7
    have h1 := degreeOf_X_sub_C_pos c
    simp at this
    omega
  · have h0 : (0 : Fin 8) ∈ P.vars := hv ▸ Finset.mem_univ _
    have hpos := degreeOf_pos_of_mem_vars h0
    have hle : P.degreeOf 0 ≤ (X 7 - C c : MvPolynomial (Fin 8) K).degreeOf 0 + Q.degreeOf 0 := by
      rw [hQ]; exact degreeOf_mul_le _ _ _
    have h2 : (X 7 - C c : MvPolynomial (Fin 8) K).degreeOf 0 = 0 := by
      refine degreeOf_eq_zero_of_notMem ?_
      intro hm
      have := (vars_sub_subset (p := (X 7 : MvPolynomial (Fin 8) K)) (q := C c)) hm
      simp at this
    rw [h2, degreeOf_eq_zero_of_isUnit hu] at hle
    omega

end

end IntegrableSystems.CubeType.O2ConjSInfra
