module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18WDivFam

/-!
# Proposition 86.11, GA step for `v = 1, 3`: the hyperplane `{x₁ = x₄}` (O2F-86r)

Jet tower `docs/conjectures/o2-jet-tower.md` §86.6, proof of Proposition 86.11 (`v = 3`; `v = 1` on the
same hyperplane: the cubes `124`, `134` have `X₁ = X₃`, a coincidence of `v` with another level-one
slot in both cases).

On `{x₁ = x₄}`: `up-1 = (x₄; x₁₂, x₁₃, x₁₄; y₁₂₃, ψ(x₄), ψ(x₄))` carries `a`, `up-4 = (x₄; x₁₄, x₂₄, x₃₄;
ψ(x₄), ψ(x₄), y₂₃₄)` carries `c`, and `up-2 = (x₂; x₁₂, x₂₃, x₂₄; y₁₂₃, ψ(x₄), y₂₃₄)` is generic. With the
independent families `(y₂₃₄, y₁₂₃, ψ(x₄), x₂, x₁₂, x₂₃, x₂₄, x₁₃, x₁₄)` resp. `(y₁₂₃, y₂₃₄, ψ(x₄), x₂, x₁₂,
x₂₃, x₂₄, x₁₄, x₃₄)` the engine gives `N(X₀, X₅) ∣ a` (`dvd_a_z14`) and `N(X₀, X₅) ∣ c` (`dvd_c_z14`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2LevelIdeal O2ConjSInfra O2ConjS2

noncomputable section

variable {K : Type*} [Field K]

theorem z14_up0 (R : MvPolynomial (Fin 8) K) (t : RatFn (Fin 11) K) :
    upPt R (z14 (K := K)) 0 t = ![xvar 4, xvar 5, xvar 6, xvar 7, loVal R z14 0, loVal R z14 1,
      loVal R z14 2, t] := by
  funext j; fin_cases j <;> rfl

theorem z14_up1 (R : MvPolynomial (Fin 8) K) (t : RatFn (Fin 11) K) :
    upPt R (z14 (K := K)) 1 t = ![xvar 2, xvar 5, xvar 8, xvar 9, loVal R z14 0, loVal R z14 1,
      loVal R z14 3, t] := by
  funext j; fin_cases j <;> rfl

theorem z14_up3 (R : MvPolynomial (Fin 8) K) (t : RatFn (Fin 11) K) :
    upPt R (z14 (K := K)) 3 t = ![xvar 4, xvar 7, xvar 9, xvar 10, loVal R z14 1, loVal R z14 2,
      loVal R z14 3, t] := by
  funext j; fin_cases j <;> rfl

theorem update7_eq {L : Type*} (g : Fin 8 → L) (t : L) :
    update g 7 t = ![g 0, g 1, g 2, g 3, g 4, g 5, g 6, t] := by
  funext k; fin_cases k <;> rfl

/-- The common data of `{x₁ = x₄}`: regular lower cubes, the values of the four lower cubes. -/
theorem z14_data {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hirr : Irreducible R)
    (hv : R.vars = univ) {m : Fin 4 → K} (hm : mobDet m ≠ 0) {vv : Fin 8} (hvv : vv = 1 ∨ vv = 3)
    {w : MvPolynomial (Fin 8) K}
    (hW : (C (m 0) + C (m 1) * X vv) * R =
      pderiv 7 R * nV m vv + (X (oth vv).1 - X vv) * (X (oth vv).2 - X vv) * w) :
    (∀ ℓ, loA R (z14 (K := K)) ℓ ≠ 0) ∧ loVal R z14 1 = psiR m 4 ∧ loVal R z14 2 = psiR m 4 := by
  have hA := z14_hA hR hv (coinc13 hR hirr hv hm hvv hW)
  refine ⟨hA, ?_, ?_⟩
  · rcases hvv with rfl | rfl
    · exact loVal_coinc hR hm hW (hA 1) (k := 4) rfl (Or.inr rfl) (by decide) (by decide)
        (by decide)
    · exact loVal_coinc hR hm hW (hA 1) (k := 4) rfl (Or.inl rfl) (by decide) (by decide)
        (by decide)
  · rcases hvv with rfl | rfl
    · exact loVal_coinc hR hm hW (hA 2) (k := 4) rfl (Or.inr rfl) (by decide) (by decide)
        (by decide)
    · exact loVal_coinc hR hm hW (hA 2) (k := 4) rfl (Or.inl rfl) (by decide) (by decide)
        (by decide)

/-! ## Step (i): `up-1` against `up-2` -/

section A

variable (R : MvPolynomial (Fin 8) K) (m : Fin 4 → K)

def NA : Fin 9 → MvPolynomial (Fin 11) K :=
  ![-rename f234a (zs 7 R), -rename f123a (zs 7 R), -(C (m 2) + C (m 3) * X 4), X 2, X 5, X 8, X 9,
    X 6, X 7]

def DA : Fin 9 → MvPolynomial (Fin 11) K :=
  ![rename f234a (pderiv 7 R), rename f123a (pderiv 7 R), C (m 0) + C (m 1) * X 4, 1, 1, 1, 1, 1, 1]

end A

def jA : Fin 9 → Fin 11 := ![10, 3, 4, 2, 5, 8, 9, 6, 7]

def SA : Fin 9 → Finset (Fin 11) :=
  ![{0, 1, 2, 3, 4, 8, 9, 10}, {0, 1, 2, 3, 4, 5, 6, 8}, {4}, {2}, {5}, {8}, {9}, {6}, {7}]

theorem indA [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hirr : Irreducible R)
    (hv : R.vars = univ) {m : Fin 4 → K} (hm : mobDet m ≠ 0) :
    AlgebraicIndependent K fun k ↦ ratio (NA R m k) (DA R m k) := by
  have g0 := tab_gen hR hirr hv (φ := f234a) (by decide) (S := {0, 1, 2, 3, 4, 8, 9, 10})
    (by decide) 6 (by decide)
  have g1 := tab_gen hR hirr hv (φ := f123a) (by decide) (S := {0, 1, 2, 3, 4, 5, 6, 8})
    (by decide) 3 (by decide)
  have g2 := tab_psi hm 4
  refine algInd9 _ _ jA SA ?_ (by decide) ?_ ?_
  · intro i; fin_cases i
    exacts [g0.1, g1.1, g2.1, (tab_var 2).1, (tab_var 5).1, (tab_var 8).1, (tab_var 9).1,
      (tab_var 6).1, (tab_var 7).1]
  · intro i; fin_cases i
    exacts [g0.2.1, g1.2.1, g2.2.1, (tab_var 2).2.1, (tab_var 5).2.1, (tab_var 8).2.1,
      (tab_var 9).2.1, (tab_var 6).2.1, (tab_var 7).2.1]
  · intro i; fin_cases i
    exacts [g0.2.2, g1.2.2, g2.2.2, (tab_var 2).2.2, (tab_var 5).2.2, (tab_var 8).2.2,
      (tab_var 9).2.2, (tab_var 6).2.2, (tab_var 7).2.2]

/-- **Steps (i), (iii) on `{x₁ = x₄}`**: `N(X₀, X₅) ∣ a`. -/
theorem dvd_a_z14 [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hirr : Irreducible R)
    (hv : R.vars = univ) (hG : GenericAgree (evalP R)) (h0 : tauB 4 5 6 R = 0) {m : Fin 4 → K}
    (hm : mobDet m ≠ 0) {vv : Fin 8} (hvv : vv = 1 ∨ vv = 3) {w : MvPolynomial (Fin 8) K}
    (hW : (C (m 0) + C (m 1) * X vv) * R =
      pderiv 7 R * nV m vv + (X (oth vv).1 - X vv) * (X (oth vv).2 - X vv) * w) :
    nX0 m 5 ∣ cA 4 5 6 R := by
  obtain ⟨hA, hu1, hu2⟩ := z14_data (K := K) hR hirr hv hm hvv hW
  have hy0 := loVal_generic hR (z14_lo0 (K := K))
  have hy3 := loVal_generic hR (z14_lo3 (K := K))
  have hY := indA hR hirr hv hm
  set Y : Fin 9 → RatFn (Fin 11) K := fun k ↦ ratio (NA R m k) (DA R m k) with hYdef
  have hf0 := aff_cA hR h0 (k := 0) (by decide)
  refine dvd_of_psiClr7 hm hf0 (aff_cA hR h0 (by decide)) ?_
  refine ga_engine hR hirr hv hG hm hA (i := 0) (j := 1) hY (φ := ![3, 4, 5, 6, 1, 2, 0, 7])
    (ρ := ![0, 4, 7, 8, 1, 2, 5, 6]) (by decide) (by decide) (by decide) ?_ (vars_cA hR h0) hf0
    (aff_cA hR h0 (by decide)) (κ := loVal R z14 0 - loVal R z14 2) (x0 := xvar 4) ?_ ?_
    (fun t ↦ rfl) ?_ ?_
  · intro t
    rw [z14_up1, update7_eq, hy0, hy3, hu1]
    simp only [hYdef, NA, DA, Matrix.cons_val, ratio_X]
    rfl
  · rw [hu2, hy0]
    exact sub_ne_zero_of_algInd hY (a := 1) (b := 2) (by decide)
  · intro t
    rw [z14_up0]
    exact aeval_aType hR h0 _ (by simp [hu1, hu2])
  · intro t k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [z14_up0]
    rcases hk with rfl | rfl | rfl | rfl
    · exact (ratio_X 5).symm
    · exact (ratio_X 6).symm
    · exact (ratio_X 7).symm
    · exact hu1
  · exact psiR_rel hm 4

/-! ## Step (ii): `up-4` against `up-2` -/

section B

variable (R : MvPolynomial (Fin 8) K) (m : Fin 4 → K)

def NB : Fin 9 → MvPolynomial (Fin 11) K :=
  ![-rename f123a (zs 7 R), -rename f234a (zs 7 R), -(C (m 2) + C (m 3) * X 4), X 2, X 5, X 8, X 9,
    X 7, X 10]

def DB : Fin 9 → MvPolynomial (Fin 11) K :=
  ![rename f123a (pderiv 7 R), rename f234a (pderiv 7 R), C (m 0) + C (m 1) * X 4, 1, 1, 1, 1, 1, 1]

end B

def jB : Fin 9 → Fin 11 := ![6, 3, 4, 2, 5, 8, 9, 7, 10]

def SB : Fin 9 → Finset (Fin 11) :=
  ![{0, 1, 2, 3, 4, 5, 6, 8}, {0, 1, 2, 3, 4, 8, 9, 10}, {4}, {2}, {5}, {8}, {9}, {7}, {10}]

theorem indB [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hirr : Irreducible R)
    (hv : R.vars = univ) {m : Fin 4 → K} (hm : mobDet m ≠ 0) :
    AlgebraicIndependent K fun k ↦ ratio (NB R m k) (DB R m k) := by
  have g0 := tab_gen hR hirr hv (φ := f123a) (by decide) (S := {0, 1, 2, 3, 4, 5, 6, 8})
    (by decide) 5 (by decide)
  have g1 := tab_gen hR hirr hv (φ := f234a) (by decide) (S := {0, 1, 2, 3, 4, 8, 9, 10})
    (by decide) 2 (by decide)
  have g2 := tab_psi hm 4
  refine algInd9 _ _ jB SB ?_ (by decide) ?_ ?_
  · intro i; fin_cases i
    exacts [g0.1, g1.1, g2.1, (tab_var 2).1, (tab_var 5).1, (tab_var 8).1, (tab_var 9).1,
      (tab_var 7).1, (tab_var 10).1]
  · intro i; fin_cases i
    exacts [g0.2.1, g1.2.1, g2.2.1, (tab_var 2).2.1, (tab_var 5).2.1, (tab_var 8).2.1,
      (tab_var 9).2.1, (tab_var 7).2.1, (tab_var 10).2.1]
  · intro i; fin_cases i
    exacts [g0.2.2, g1.2.2, g2.2.2, (tab_var 2).2.2, (tab_var 5).2.2, (tab_var 8).2.2,
      (tab_var 9).2.2, (tab_var 7).2.2, (tab_var 10).2.2]

/-- **Steps (ii), (iii) on `{x₁ = x₄}`**: `N(X₀, X₅) ∣ c`. -/
theorem dvd_c_z14 [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hirr : Irreducible R)
    (hv : R.vars = univ) (hG : GenericAgree (evalP R)) (h0 : tauB 4 5 6 R = 0) {m : Fin 4 → K}
    (hm : mobDet m ≠ 0) {vv : Fin 8} (hvv : vv = 1 ∨ vv = 3) {w : MvPolynomial (Fin 8) K}
    (hW : (C (m 0) + C (m 1) * X vv) * R =
      pderiv 7 R * nV m vv + (X (oth vv).1 - X vv) * (X (oth vv).2 - X vv) * w) :
    nX0 m 5 ∣ cC R := by
  obtain ⟨hA, hu1, hu2⟩ := z14_data (K := K) hR hirr hv hm hvv hW
  have hy0 := loVal_generic hR (z14_lo0 (K := K))
  have hy3 := loVal_generic hR (z14_lo3 (K := K))
  have hY := indB hR hirr hv hm
  set Y : Fin 9 → RatFn (Fin 11) K := fun k ↦ ratio (NB R m k) (DB R m k) with hYdef
  have hf0 := aff_cC hR h0 (k := 0) (by decide)
  refine dvd_of_psiClr7 hm hf0 (aff_cC hR h0 (by decide)) ?_
  refine ga_engine hR hirr hv hG hm hA (i := 3) (j := 1) hY (φ := ![3, 4, 5, 6, 0, 2, 1, 7])
    (ρ := ![0, 7, 6, 8, 1, 2, 4, 5]) (by decide) (by decide) (by decide) ?_ (vars_cC hR h0) hf0
    (aff_cC hR h0 (by decide)) (κ := loVal R z14 2 - loVal R z14 3) (x0 := xvar 4) ?_ ?_
    (fun t ↦ rfl) ?_ ?_
  · intro t
    rw [z14_up1, update7_eq, hy0, hy3, hu1]
    simp only [hYdef, NB, DB, Matrix.cons_val, ratio_X]
    rfl
  · rw [hu2, hy3]
    exact sub_ne_zero_of_algInd hY (a := 2) (b := 1) (by decide)
  · intro t
    rw [z14_up3]
    exact aeval_cType hR h0 _ (by simp [hu1, hu2])
  · intro t k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [z14_up3]
    rcases hk with rfl | rfl | rfl | rfl
    · exact (ratio_X 7).symm
    · exact (ratio_X 9).symm
    · exact (ratio_X 10).symm
    · exact hu2
  · exact psiR_rel hm 4

end

end IntegrableSystems.CubeType.O2ConjS1
