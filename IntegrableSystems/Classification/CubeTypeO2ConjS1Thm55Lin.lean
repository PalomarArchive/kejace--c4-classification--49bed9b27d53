module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm55Gen

/-!
# Theorem 55.1: the four forms `λ_c` as vectors (O2F-75, Lemma 55.0 in the form used)

Jet tower `docs/conjectures/o2-jet-tower.md` §55, Lemma 55.0 and Step 0 (c). For `(λ₄, λ₅) ≠ 0`:

* `cf_ne`: each `λ_c` is nonzero;
* `pairInd`: two different `λ_c` are not proportional;
* `tripleInd`: three different `λ_c` are linearly independent, unless `λ₃ = λ₄ = 0` or
  `λ₁ = λ₆ = 0` (Lemma 55.0);
* `avoid`: for `c ≠ a`, `λ_c` has a nonzero coefficient on a variable that is not a variable of
  cube `a` (`idx a`), so solving `λ_c = 0` for it leaves the lower value of `a` unchanged
  (`elim_fix`).

Not claimed: Theorem 55.1 itself.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1.T55

open Function MvPolynomial
open SymmetricOctic (lowerVecVal)

set_option linter.unusedSectionVars false

noncomputable section

variable {K : Type*} [Field K] {l : Fin 4 → K}

/-- The variables of cube `a` (indices of `z`). -/
def idx : Fin 4 → Finset (Fin 11) :=
  ![{0, 1, 2, 3, 5, 6, 8}, {0, 1, 2, 4, 5, 7, 9}, {0, 1, 3, 4, 6, 7, 10}, {0, 2, 3, 4, 8, 9, 10}]

theorem two_ne (hl : l 2 ≠ 0 ∨ l 3 ≠ 0) :
    (l 2 ≠ 0 ∧ l 3 ≠ 0) ∨ (l 2 ≠ 0 ∧ l 2 + l 3 ≠ 0) ∨ (l 3 ≠ 0 ∧ l 2 + l 3 ≠ 0) := by
  by_cases h2 : l 2 = 0
  · have h3 : l 3 ≠ 0 := hl.resolve_left (not_not.mpr h2)
    right; right; exact ⟨h3, by rw [h2, zero_add]; exact h3⟩
  · by_cases h3 : l 3 = 0
    · right; left; exact ⟨h2, by rw [h3, add_zero]; exact h2⟩
    · left; exact ⟨h2, h3⟩

theorem cf_ne (hl : l 2 ≠ 0 ∨ l 3 ≠ 0) (c : Fin 4) : ∃ i, cf l c i ≠ 0 := by
  rcases hl with h | h <;> fin_cases c
  · exact ⟨5, by simpa [cf, cubeForm, lam6] using h⟩
  · exact ⟨5, by simpa [cf, cubeForm, lam6] using h⟩
  · exact ⟨6, by simpa [cf, cubeForm, lam6] using h⟩
  · exact ⟨8, by simpa [cf, cubeForm, lam6] using h⟩
  · exact ⟨6, by simpa [cf, cubeForm, lam6] using h⟩
  · exact ⟨7, by simpa [cf, cubeForm, lam6] using h⟩
  · exact ⟨7, by simpa [cf, cubeForm, lam6] using h⟩
  · exact ⟨9, by simpa [cf, cubeForm, lam6] using h⟩

theorem lf_cf_ne (hl : l 2 ≠ 0 ∨ l 3 ≠ 0) (c : Fin 4) : lf (cf l c) ≠ 0 := by
  obtain ⟨i, hi⟩ := cf_ne hl c
  intro h; exact hi (by rw [eq_zero_of_lf h]; rfl)

theorem pairInd (hl : l 2 ≠ 0 ∨ l 3 ≠ 0) {c x : Fin 4} (hcx : c ≠ x) (t : K) :
    cf l x - t • cf l c ≠ 0 := by
  intro h
  have e := fun j ↦ congrFun h j
  have e5 := e 5; have e6 := e 6; have e7 := e 7; have e8 := e 8; have e9 := e 9
  have e10 := e 10
  fin_cases c <;> fin_cases x <;>
    simp [cf, cubeForm, lam6] at hcx e5 e6 e7 e8 e9 e10 <;> grind

set_option maxHeartbeats 4000000 in
theorem tripleInd (hl : l 2 ≠ 0 ∨ l 3 ≠ 0) (h34 : ¬ (lam6 l 2 = 0 ∧ lam6 l 3 = 0))
    (h16 : ¬ (lam6 l 0 = 0 ∧ lam6 l 5 = 0)) {c a y : Fin 4} (hca : c ≠ a) (hcy : c ≠ y)
    (hay : a ≠ y) (t t' : K) : cf l y - t • cf l c - t' • cf l a ≠ 0 := by
  intro h
  have e := fun j ↦ congrFun h j
  have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4
  have e5 := e 5; have e6 := e 6; have e7 := e 7; have e8 := e 8; have e9 := e 9
  have e10 := e 10
  simp only [lam6, Fin.isValue, Matrix.cons_val] at h34 h16
  fin_cases c <;> fin_cases a <;> fin_cases y <;> simp at hca hcy hay <;>
    simp [cf, cubeForm, lam6] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 <;> grind

theorem avoid (hl : l 2 ≠ 0 ∨ l 3 ≠ 0) {c a : Fin 4} (hca : c ≠ a) :
    ∃ i, cf l c i ≠ 0 ∧ i ∉ idx a := by
  rcases two_ne hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> fin_cases c <;> fin_cases a <;>
    simp at hca <;>
    first
    | exact ⟨5, by simp [cf, cubeForm, lam6]; grind, by decide⟩
    | exact ⟨6, by simp [cf, cubeForm, lam6]; grind, by decide⟩
    | exact ⟨7, by simp [cf, cubeForm, lam6]; grind, by decide⟩
    | exact ⟨8, by simp [cf, cubeForm, lam6]; grind, by decide⟩
    | exact ⟨9, by simp [cf, cubeForm, lam6]; grind, by decide⟩
    | exact ⟨10, by simp [cf, cubeForm, lam6]; grind, by decide⟩

theorem elim_fix (w : Fin 11 → K) {i : Fin 11} {a : Fin 4} (hi : i ∉ idx a) (k : Fin 8) :
    elim w i (lowerVecVal (X : Fin 11 → Rz K) 0 a k) = lowerVecVal X 0 a k := by
  have hX : ∀ j ∈ idx a, elim w i (X j) = X j := fun j hj ↦
    elim_X_ne w (fun h ↦ hi (h ▸ hj))
  fin_cases a <;> fin_cases k <;> simp [lowerVecVal] <;> exact hX _ (by decide)

theorem elim_Sp (w : Fin 11 → K) {i : Fin 11} {a : Fin 4} (hi : i ∉ idx a) (e : Fin 3 → K)
    (κ : Fin 2 → Fin 2 → K) : elim w i (Sp l e κ a) = Sp l e κ a := by
  rw [Sp, ← AlgHom.coe_toRingHom, map_sv55]
  congr 1
  · ext j; simp [elim_C]
  · ext j; simp [elim_C]
  · ext a b; simp [elim_C]
  · funext k; exact elim_fix w hi k

theorem elim_Lp (w : Fin 11 → K) {i : Fin 11} {a : Fin 4} (hi : i ∉ idx a) :
    elim w i (Lp l a) = Lp l a := by
  rw [Lp, ← AlgHom.coe_toRingHom, map_lin55]
  congr 1
  · ext j; simp [elim_C]
  · funext k; exact elim_fix w hi k

end

end IntegrableSystems.CubeType.O2ConjS1.T55
