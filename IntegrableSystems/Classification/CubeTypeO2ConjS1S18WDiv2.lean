module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18WDiv14

/-!
# Proposition 86.11, GA step for `v = 2`, and the assembly (O2F-86r)

Jet tower `docs/conjectures/o2-jet-tower.md` §86.6, proof of Proposition 86.11 (`v = 2`).

* On `{x₁ = x₂}` (data `zx12`): the cubes `123`, `124` have value `ψ(x₂)`; `up-1 = (x₂; x₁₂, x₁₃, x₁₄;
  ψ(x₂), ψ(x₂), y₁₃₄)` carries `c`; `up-3 = (x₃; x₁₃, x₂₃, x₃₄; ψ(x₂), y₁₃₄, y₂₃₄)` is generic.
  `dvd_c_z12`: `N(X₀, X₅) ∣ c`.
* On `{x₃ = x₄}` (data `zx34`): the cubes `134`, `234` have value `ψ(x₃)`; `up-3 = (x₃; x₁₃, x₂₃, x₃₄;
  y₁₂₃, ψ(x₃), ψ(x₃))` carries `a`; `up-1 = (x₁; x₁₂, x₁₃, x₁₄; y₁₂₃, y₁₂₄, ψ(x₃))` is generic.
  `dvd_a_z34`: `N(X₀, X₅) ∣ a`.
* **`prop86_11Div_of`**: `Prop86_11Div` over a field of characteristic zero; **`prop86_11_of`**:
  Proposition 86.11 (`Prop86_11`).

The paper's fibre arguments (steps (i), (ii)) are replaced by separation of variables against an
algebraically independent family (`ga_engine`); no derivation along the data is needed.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2LevelIdeal O2ConjSInfra O2ConjS2

noncomputable section

variable {K : Type*} [Field K]

/-! ## The hyperplane `{x₁ = x₂}` -/

def px12 : Fin 11 → Fin 11 := ![0, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10]

def zx12 : Fin 11 → RatFn (Fin 11) K := fun k ↦ xvar (px12 k)

def f123c : Fin 8 → Fin 11 := ![0, 2, 2, 3, 5, 6, 8, 4]
def f124c : Fin 8 → Fin 11 := ![0, 2, 2, 4, 5, 7, 9, 3]
def f134c : Fin 8 → Fin 11 := ![0, 2, 3, 4, 6, 7, 10, 1]

theorem zx12_lo0 (t : RatFn (Fin 11) K) :
    loPt (zx12 (K := K)) 0 t = update (fun j ↦ xvar (f123c j)) 7 t := by
  funext j; fin_cases j <;> simp [loPt, loIdx, zx12, px12, f123c, update]

theorem zx12_lo1 (t : RatFn (Fin 11) K) :
    loPt (zx12 (K := K)) 1 t = update (fun j ↦ xvar (f124c j)) 7 t := by
  funext j; fin_cases j <;> simp [loPt, loIdx, zx12, px12, f124c, update]

theorem zx12_lo2 (t : RatFn (Fin 11) K) :
    loPt (zx12 (K := K)) 2 t = update (fun j ↦ xvar (f134c j)) 7 t := by
  funext j; fin_cases j <;> simp [loPt, loIdx, zx12, px12, f134c, update]

theorem zx12_lo3 (t : RatFn (Fin 11) K) :
    loPt (zx12 (K := K)) 3 t = update (fun j ↦ xvar (f234a j)) 7 t := by
  funext j; fin_cases j <;> simp [loPt, loIdx, zx12, px12, f234a, update]

theorem zx12_up0 (R : MvPolynomial (Fin 8) K) (t : RatFn (Fin 11) K) :
    upPt R (zx12 (K := K)) 0 t = ![xvar 2, xvar 5, xvar 6, xvar 7, loVal R zx12 0, loVal R zx12 1,
      loVal R zx12 2, t] := by
  funext j; fin_cases j <;> rfl

theorem zx12_up2 (R : MvPolynomial (Fin 8) K) (t : RatFn (Fin 11) K) :
    upPt R (zx12 (K := K)) 2 t = ![xvar 3, xvar 6, xvar 8, xvar 10, loVal R zx12 0, loVal R zx12 2,
      loVal R zx12 3, t] := by
  funext j; fin_cases j <;> rfl

section C

variable (R : MvPolynomial (Fin 8) K) (m : Fin 4 → K)

def NC : Fin 9 → MvPolynomial (Fin 11) K :=
  ![-rename f234a (zs 7 R), -rename f134c (zs 7 R), -(C (m 2) + C (m 3) * X 2), X 3, X 6, X 8, X 10,
    X 5, X 7]

def DC : Fin 9 → MvPolynomial (Fin 11) K :=
  ![rename f234a (pderiv 7 R), rename f134c (pderiv 7 R), C (m 0) + C (m 1) * X 2, 1, 1, 1, 1, 1, 1]

end C

def jC : Fin 9 → Fin 11 := ![9, 4, 2, 3, 6, 8, 10, 5, 7]

def SC : Fin 9 → Finset (Fin 11) :=
  ![{0, 1, 2, 3, 4, 8, 9, 10}, {0, 1, 2, 3, 4, 6, 7, 10}, {2}, {3}, {6}, {8}, {10}, {5}, {7}]

theorem indC [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hirr : Irreducible R)
    (hv : R.vars = univ) {m : Fin 4 → K} (hm : mobDet m ≠ 0) :
    AlgebraicIndependent K fun k ↦ ratio (NC R m k) (DC R m k) := by
  have g0 := tab_gen hR hirr hv (φ := f234a) (by decide) (S := {0, 1, 2, 3, 4, 8, 9, 10})
    (by decide) 5 (by decide)
  have g1 := tab_gen hR hirr hv (φ := f134c) (by decide) (S := {0, 1, 2, 3, 4, 6, 7, 10})
    (by decide) 3 (by decide)
  have g2 := tab_psi hm 2
  refine algInd9 _ _ jC SC ?_ (by decide) ?_ ?_
  · intro i; fin_cases i
    exacts [g0.1, g1.1, g2.1, (tab_var 3).1, (tab_var 6).1, (tab_var 8).1, (tab_var 10).1,
      (tab_var 5).1, (tab_var 7).1]
  · intro i; fin_cases i
    exacts [g0.2.1, g1.2.1, g2.2.1, (tab_var 3).2.1, (tab_var 6).2.1, (tab_var 8).2.1,
      (tab_var 10).2.1, (tab_var 5).2.1, (tab_var 7).2.1]
  · intro i; fin_cases i
    exacts [g0.2.2, g1.2.2, g2.2.2, (tab_var 3).2.2, (tab_var 6).2.2, (tab_var 8).2.2,
      (tab_var 10).2.2, (tab_var 5).2.2, (tab_var 7).2.2]

/-- **`v = 2` on `{x₁ = x₂}`**: `N(X₀, X₅) ∣ c`. -/
theorem dvd_c_z12 [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hirr : Irreducible R)
    (hv : R.vars = univ) (hG : GenericAgree (evalP R)) (h0 : tauB 4 5 6 R = 0) {m : Fin 4 → K}
    (hm : mobDet m ≠ 0) {w : MvPolynomial (Fin 8) K}
    (hW : (C (m 0) + C (m 1) * X 2) * R =
      pderiv 7 R * nV m 2 + (X (oth 2).1 - X 2) * (X (oth 2).2 - X 2) * w) :
    nX0 m 5 ∣ cC R := by
  have hc := rename_coinc_ne_zero hR hirr hv hm hW (s := 1) (Or.inl rfl) (by decide) (by decide)
    (by decide)
  have hA : ∀ ℓ, loA R (zx12 (K := K)) ℓ ≠ 0 := by
    intro ℓ
    fin_cases ℓ
    · exact loA_coinc_ne_zero hR zx12_lo0 (ρ := ![0, 1, 2, 3, 5, 6, 8, 4]) (by decide) (by decide) hc
    · exact loA_coinc_ne_zero hR zx12_lo1 (ρ := ![0, 1, 2, 4, 5, 7, 9, 3]) (by decide) (by decide) hc
    · exact loA_generic_ne_zero hR hv zx12_lo2 (by decide)
    · exact loA_generic_ne_zero hR hv zx12_lo3 (by decide)
  have hu0 : loVal R zx12 0 = psiR m 2 :=
    loVal_coinc hR hm hW (hA 0) (k := 2) rfl (Or.inl rfl) (by decide) (by decide) (by decide)
  have hu1 : loVal R zx12 1 = psiR m 2 :=
    loVal_coinc hR hm hW (hA 1) (k := 2) rfl (Or.inl rfl) (by decide) (by decide) (by decide)
  have hy2 := loVal_generic hR (zx12_lo2 (K := K))
  have hy3 := loVal_generic hR (zx12_lo3 (K := K))
  have hY := indC hR hirr hv hm
  set Y : Fin 9 → RatFn (Fin 11) K := fun k ↦ ratio (NC R m k) (DC R m k) with hYdef
  have hf0 := aff_cC hR h0 (k := 0) (by decide)
  refine dvd_of_psiClr7 hm hf0 (aff_cC hR h0 (by decide)) ?_
  refine ga_engine hR hirr hv hG hm hA (i := 0) (j := 2) hY (φ := ![3, 4, 5, 6, 2, 1, 0, 7])
    (ρ := ![0, 7, 4, 8, 1, 2, 5, 6]) (by decide) (by decide) (by decide) ?_ (vars_cC hR h0) hf0
    (aff_cC hR h0 (by decide)) (κ := loVal R zx12 1 - loVal R zx12 2) (x0 := xvar 2) ?_ ?_
    (fun t ↦ rfl) ?_ ?_
  · intro t
    rw [zx12_up2, update7_eq, hu0, hy2, hy3]
    simp only [hYdef, NC, DC, Matrix.cons_val, ratio_X]
    rfl
  · rw [hu1, hy2]
    exact sub_ne_zero_of_algInd hY (a := 2) (b := 1) (by decide)
  · intro t
    rw [zx12_up0]
    exact aeval_cType hR h0 _ (by simp [hu0, hu1])
  · intro t k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [zx12_up0]
    rcases hk with rfl | rfl | rfl | rfl
    · exact (ratio_X 5).symm
    · exact (ratio_X 6).symm
    · exact (ratio_X 7).symm
    · exact hu1
  · exact psiR_rel hm 2

/-! ## The hyperplane `{x₃ = x₄}` -/

def px34 : Fin 11 → Fin 11 := ![0, 1, 2, 4, 4, 5, 6, 7, 8, 9, 10]

def zx34 : Fin 11 → RatFn (Fin 11) K := fun k ↦ xvar (px34 k)

def f123d : Fin 8 → Fin 11 := ![0, 1, 2, 4, 5, 6, 8, 3]
def f124d : Fin 8 → Fin 11 := ![0, 1, 2, 4, 5, 7, 9, 3]
def f134d : Fin 8 → Fin 11 := ![0, 1, 4, 4, 6, 7, 10, 2]
def f234d : Fin 8 → Fin 11 := ![0, 2, 4, 4, 8, 9, 10, 1]

theorem zx34_lo0 (t : RatFn (Fin 11) K) :
    loPt (zx34 (K := K)) 0 t = update (fun j ↦ xvar (f123d j)) 7 t := by
  funext j; fin_cases j <;> simp [loPt, loIdx, zx34, px34, f123d, update]

theorem zx34_lo1 (t : RatFn (Fin 11) K) :
    loPt (zx34 (K := K)) 1 t = update (fun j ↦ xvar (f124d j)) 7 t := by
  funext j; fin_cases j <;> simp [loPt, loIdx, zx34, px34, f124d, update]

theorem zx34_lo2 (t : RatFn (Fin 11) K) :
    loPt (zx34 (K := K)) 2 t = update (fun j ↦ xvar (f134d j)) 7 t := by
  funext j; fin_cases j <;> simp [loPt, loIdx, zx34, px34, f134d, update]

theorem zx34_lo3 (t : RatFn (Fin 11) K) :
    loPt (zx34 (K := K)) 3 t = update (fun j ↦ xvar (f234d j)) 7 t := by
  funext j; fin_cases j <;> simp [loPt, loIdx, zx34, px34, f234d, update]

theorem zx34_up0 (R : MvPolynomial (Fin 8) K) (t : RatFn (Fin 11) K) :
    upPt R (zx34 (K := K)) 0 t = ![xvar 1, xvar 5, xvar 6, xvar 7, loVal R zx34 0, loVal R zx34 1,
      loVal R zx34 2, t] := by
  funext j; fin_cases j <;> rfl

theorem zx34_up2 (R : MvPolynomial (Fin 8) K) (t : RatFn (Fin 11) K) :
    upPt R (zx34 (K := K)) 2 t = ![xvar 4, xvar 6, xvar 8, xvar 10, loVal R zx34 0, loVal R zx34 2,
      loVal R zx34 3, t] := by
  funext j; fin_cases j <;> rfl

section D

variable (R : MvPolynomial (Fin 8) K) (m : Fin 4 → K)

def ND : Fin 9 → MvPolynomial (Fin 11) K :=
  ![-rename f124d (zs 7 R), -rename f123d (zs 7 R), -(C (m 2) + C (m 3) * X 4), X 1, X 5, X 6, X 7,
    X 8, X 10]

def DD : Fin 9 → MvPolynomial (Fin 11) K :=
  ![rename f124d (pderiv 7 R), rename f123d (pderiv 7 R), C (m 0) + C (m 1) * X 4, 1, 1, 1, 1, 1, 1]

end D

def jD : Fin 9 → Fin 11 := ![9, 2, 4, 1, 5, 6, 7, 8, 10]

def SD : Fin 9 → Finset (Fin 11) :=
  ![{0, 1, 2, 3, 4, 5, 7, 9}, {0, 1, 2, 3, 4, 5, 6, 8}, {4}, {1}, {5}, {6}, {7}, {8}, {10}]

theorem indD [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hirr : Irreducible R)
    (hv : R.vars = univ) {m : Fin 4 → K} (hm : mobDet m ≠ 0) :
    AlgebraicIndependent K fun k ↦ ratio (ND R m k) (DD R m k) := by
  have g0 := tab_gen hR hirr hv (φ := f124d) (by decide) (S := {0, 1, 2, 3, 4, 5, 7, 9})
    (by decide) 6 (by decide)
  have g1 := tab_gen hR hirr hv (φ := f123d) (by decide) (S := {0, 1, 2, 3, 4, 5, 6, 8})
    (by decide) 2 (by decide)
  have g2 := tab_psi hm 4
  refine algInd9 _ _ jD SD ?_ (by decide) ?_ ?_
  · intro i; fin_cases i
    exacts [g0.1, g1.1, g2.1, (tab_var 1).1, (tab_var 5).1, (tab_var 6).1, (tab_var 7).1,
      (tab_var 8).1, (tab_var 10).1]
  · intro i; fin_cases i
    exacts [g0.2.1, g1.2.1, g2.2.1, (tab_var 1).2.1, (tab_var 5).2.1, (tab_var 6).2.1,
      (tab_var 7).2.1, (tab_var 8).2.1, (tab_var 10).2.1]
  · intro i; fin_cases i
    exacts [g0.2.2, g1.2.2, g2.2.2, (tab_var 1).2.2, (tab_var 5).2.2, (tab_var 6).2.2,
      (tab_var 7).2.2, (tab_var 8).2.2, (tab_var 10).2.2]

/-- **`v = 2` on `{x₃ = x₄}`**: `N(X₀, X₅) ∣ a`. -/
theorem dvd_a_z34 [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hirr : Irreducible R)
    (hv : R.vars = univ) (hG : GenericAgree (evalP R)) (h0 : tauB 4 5 6 R = 0) {m : Fin 4 → K}
    (hm : mobDet m ≠ 0) {w : MvPolynomial (Fin 8) K}
    (hW : (C (m 0) + C (m 1) * X 2) * R =
      pderiv 7 R * nV m 2 + (X (oth 2).1 - X 2) * (X (oth 2).2 - X 2) * w) :
    nX0 m 5 ∣ cA 4 5 6 R := by
  have hc := rename_coinc_ne_zero hR hirr hv hm hW (s := 3) (Or.inr rfl) (by decide) (by decide)
    (by decide)
  have hA : ∀ ℓ, loA R (zx34 (K := K)) ℓ ≠ 0 := by
    intro ℓ
    fin_cases ℓ
    · exact loA_generic_ne_zero hR hv zx34_lo0 (by decide)
    · exact loA_generic_ne_zero hR hv zx34_lo1 (by decide)
    · exact loA_coinc_ne_zero hR zx34_lo2 (ρ := ![0, 1, 4, 3, 6, 7, 10, 2]) (by decide) (by decide) hc
    · exact loA_coinc_ne_zero hR zx34_lo3 (ρ := ![0, 2, 4, 3, 8, 9, 10, 1]) (by decide) (by decide) hc
  have hu2 : loVal R zx34 2 = psiR m 4 :=
    loVal_coinc hR hm hW (hA 2) (k := 4) rfl (Or.inr rfl) (by decide) (by decide) (by decide)
  have hu3 : loVal R zx34 3 = psiR m 4 :=
    loVal_coinc hR hm hW (hA 3) (k := 4) rfl (Or.inr rfl) (by decide) (by decide) (by decide)
  have hy0 := loVal_generic hR (zx34_lo0 (K := K))
  have hy1 := loVal_generic hR (zx34_lo1 (K := K))
  have hY := indD hR hirr hv hm
  set Y : Fin 9 → RatFn (Fin 11) K := fun k ↦ ratio (ND R m k) (DD R m k) with hYdef
  have hf0 := aff_cA hR h0 (k := 0) (by decide)
  refine dvd_of_psiClr7 hm hf0 (aff_cA hR h0 (by decide)) ?_
  refine ga_engine hR hirr hv hG hm hA (i := 2) (j := 0) hY (φ := ![3, 4, 5, 6, 1, 0, 2, 7])
    (ρ := ![0, 5, 7, 8, 1, 2, 4, 6]) (by decide) (by decide) (by decide) ?_ (vars_cA hR h0) hf0
    (aff_cA hR h0 (by decide)) (κ := loVal R zx34 0 - loVal R zx34 3) (x0 := xvar 4) ?_ ?_
    (fun t ↦ rfl) ?_ ?_
  · intro t
    rw [zx34_up0, update7_eq, hy0, hy1, hu2]
    simp only [hYdef, ND, DD, Matrix.cons_val, ratio_X]
    rfl
  · rw [hu3, hy0]
    exact sub_ne_zero_of_algInd hY (a := 1) (b := 2) (by decide)
  · intro t
    rw [zx34_up2]
    exact aeval_aType hR h0 _ (by simp [hu2, hu3])
  · intro t k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [zx34_up2]
    rcases hk with rfl | rfl | rfl | rfl
    · exact (ratio_X 6).symm
    · exact (ratio_X 8).symm
    · exact (ratio_X 10).symm
    · exact hu2
  · exact psiR_rel hm 4

/-! ## Assembly -/

/-- **Proposition 86.11, GA step** (`Prop86_11Div`), over a field of characteristic zero. -/
theorem prop86_11Div_of [CharZero K] : Prop86_11Div (K := K) := by
  intro R E m v hS hm hg hv hWex
  obtain ⟨w, -, hW⟩ := hWex
  have h0 := pi2_of_gZero hS.ma hS.ord.1 E hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact div_of_dvd_ac hS.ma h0
      (dvd_a_z14 hS.ma hS.irr hS.full hS.ga h0 hm (Or.inl rfl) hW)
      (dvd_c_z14 hS.ma hS.irr hS.full hS.ga h0 hm (Or.inl rfl) hW)
  · exact div_of_dvd_ac hS.ma h0 (dvd_a_z34 hS.ma hS.irr hS.full hS.ga h0 hm hW)
      (dvd_c_z12 hS.ma hS.irr hS.full hS.ga h0 hm hW)
  · exact div_of_dvd_ac hS.ma h0
      (dvd_a_z14 hS.ma hS.irr hS.full hS.ga h0 hm (Or.inr rfl) hW)
      (dvd_c_z14 hS.ma hS.irr hS.full hS.ga h0 hm (Or.inr rfl) hW)

/-- **O2F-86r. Proposition 86.11** (the cross-ratio family), over a field of characteristic zero. -/
theorem prop86_11_of [CharZero K] : Prop86_11 (K := K) :=
  prop86_11_of_div prop86_11Div_of

end

end IntegrableSystems.CubeType.O2ConjS1
