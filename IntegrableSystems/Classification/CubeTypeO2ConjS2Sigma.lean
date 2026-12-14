module

public import IntegrableSystems.Classification.CubeTypeO2W2Mob
public import IntegrableSystems.Classification.CubeTypeO2W2Linear
public import IntegrableSystems.Classification.CubeTypeO2CommonMob
public import IntegrableSystems.Classification.CubeTypeO2ConjS2

/-!
# Case Σ with a constant exit (Corollary 110.4; ticket O2F-48)

* `aeval_transl_w2Poly`: a common translation `z ↦ z + c` acts on the normal form entrywise.
* `aeval_transl_eq_cubePull`: on multi-affine polynomials it is the cube pullback by
  `(1, c, 0, 1)`; so it preserves `GoodRule` (`goodRule_aeval_transl`).
* `sigmaConst_of`: **Corollary 110.4** from Theorems 110.2 and 110.3 (named Props `Thm1102`,
  `Thm1103`): a Case Σ rule whose `S_i` share the constant exit `c` (`S_i = (z₃ − c) A_i`, some
  `A_i ≠ 0`) is not a `GoodRule`. Translate `c` to `0`; `zs 3 f = 0` gives `X₇ ∣ P`
  (O2F-34); `A₁ ≠ 0` is Theorem 110.2 with `SolvedDep` from O2F-28; `A₃ ≠ 0` is the reversal
  (O2F-30) of that case; `Z = {2}` is Theorem 110.3.

Scope: conditional on `Thm1102`, `Thm1103`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS2

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2LevelIdeal IntegrableSystems.CubeType.O2ConjSInfra

noncomputable section

variable {K : Type*} [Field K]

/-- The translation `z ↦ z + c` of all variables. -/
def transl {σ : Type*} (c : K) : σ → MvPolynomial σ K := fun k ↦ X k + C c

/-- **Translation of the normal form**: `w2Poly F (z + c) = w2Poly (F (z + c))`. -/
theorem aeval_transl_w2Poly (F : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K) (c : K) :
    aeval (transl c) (w2Poly F) = w2Poly (fun a b ↦ aeval (transl c) (F a b)) := by
  simp only [w2Poly, map_sum, map_mul]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  have h1 : aeval (transl c) (dl a : MvPolynomial (Fin 8) K) = dl a := by
    fin_cases a <;> simp [dl, transl]
  have h2 : aeval (transl c) (dl' b : MvPolynomial (Fin 8) K) = dl' b := by
    fin_cases b <;> simp [dl', transl]
  rw [h1, h2, aeval_rename]
  congr 1
  induction F a b using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, aeval_X, aeval_X]
    simp only [transl, Function.comp, map_add, rename_X, rename_C]

/-- **Translation is a cube pullback** on multi-affine polynomials. -/
theorem aeval_transl_eq_cubePull [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (c : K) : aeval (transl c) P = cubePull P (fun _ ↦ ((1 : K), c, 0, 1)) := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_cubePull_const hP _ x (fun _ ↦ by simp), eval_aeval_subst]
  simp [transl, add_comm]

/-- **Translation preserves `GoodRule`** (characteristic zero). -/
theorem goodRule_aeval_transl [CharZero K] {P : MvPolynomial (Fin 8) K} (hP : GoodRule P)
    (c : K) : GoodRule (aeval (transl c) P) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  rw [aeval_transl_eq_cubePull hP.1]
  exact goodRule_cubePull_const_of_gdet hP (by simp [gdet])

/-- Translation is invertible. -/
theorem aeval_transl_transl {σ : Type*} (c d : K) (p : MvPolynomial σ K) :
    aeval (transl c) (aeval (transl d) p) = aeval (transl (d + c)) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, aeval_X, aeval_X]
    simp only [transl, map_add, aeval_X, aeval_C, MvPolynomial.algebraMap_eq, C_add]
    ring

theorem aeval_transl_zero {σ : Type*} (p : MvPolynomial σ K) : aeval (transl 0) p = p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, hp, aeval_X]
    simp [transl]

theorem aeval_transl_injective {σ : Type*} (c : K) :
    Function.Injective (aeval (transl c) : MvPolynomial σ K →ₐ[K] _) := fun p q h ↦ by
  have := congrArg (aeval (transl (-c))) h
  rwa [aeval_transl_transl, aeval_transl_transl, add_neg_cancel, aeval_transl_zero,
    aeval_transl_zero] at this

/-- Translation keeps every variable in place (`vars` can only shrink). -/
theorem notMem_vars_aeval_transl {σ : Type*} {p : MvPolynomial σ K} {k : σ} (h : k ∉ p.vars)
    (c : K) : k ∉ (aeval (transl c) p).vars := by
  classical
  exact notMem_vars_aeval fun l hl ↦ by
    rw [transl]
    intro hk
    have := vars_add_subset (X l) (C c) hk
    simp [vars_X, vars_C] at this
    exact h (this ▸ hl)

/-- Translation preserves multi-affinity. -/
theorem MA4.aeval_transl {f : MvPolynomial (Fin 4) K} (hf : MA4 f) (c : K) :
    MA4 (aeval (transl c) f) := by
  intro v
  have hA := (aff_of_degreeOf_le (hf v)).eq
  obtain ⟨he, hv⟩ := hA
  rw [he, map_add, map_mul, aeval_X]
  refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_mul_le _ _ _).trans ?_
    have h1 : (transl c v : MvPolynomial (Fin 4) K).degreeOf v ≤ 1 := by
      rw [transl]
      refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
      · rw [degreeOf_X]; split_ifs <;> simp
      · simp [degreeOf_C]
    have h2 := degreeOf_eq_zero_of_notMem (notMem_vars_aeval_transl hv c)
    omega
  · exact (degreeOf_eq_zero_of_notMem
      (notMem_vars_aeval_transl (notMem_vars_zs_self v f) c)).le.trans zero_le_one

theorem MA4.X3_mul {A : MvPolynomial (Fin 4) K} (hA : MA4 A) (h3 : 3 ∉ A.vars) :
    MA4 (X 3 * A) := by
  intro v
  by_cases hv : v = 3
  · subst hv
    have := degreeOf_mul_le (3 : Fin 4) (X 3 : MvPolynomial (Fin 4) K) A
    rw [degreeOf_X, degreeOf_eq_zero_of_notMem h3] at this
    simpa using this
  · have := degreeOf_mul_le v (X 3 : MvPolynomial (Fin 4) K) A
    rw [degreeOf_X, if_neg hv] at this
    have := hA v
    omega

theorem aeval_transl_X3_sub_mul (c : K) (A : MvPolynomial (Fin 4) K) :
    aeval (transl c) ((X 3 - C c) * A) = X 3 * aeval (transl c) A := by
  rw [map_mul, map_sub, aeval_X, aeval_C, transl, MvPolynomial.algebraMap_eq,
    add_sub_cancel_right]

theorem zs_X3_mul (A : MvPolynomial (Fin 4) K) : zs 3 (X 3 * A) = 0 := by
  rw [map_mul, zs_X_self, zero_mul]

/-- **Corollary 110.4 at exit `0`**: `S_i = z₃ A_i`. -/
theorem sigmaConst0_of [CharZero K] (h2 : Thm1102 (K := K)) (h3 : Thm1103 (K := K))
    (f A₁ A₂ A₃ : MvPolynomial (Fin 4) K) (hf : MA4 f) (hA₁ : MA4 A₁) (hA₂ : MA4 A₂)
    (hA₃ : MA4 A₃) (n₁ : 3 ∉ A₁.vars) (n₂ : 3 ∉ A₂.vars) (n₃ : 3 ∉ A₃.vars)
    (hne : A₁ ≠ 0 ∨ A₂ ≠ 0 ∨ A₃ ≠ 0) :
    ¬ GoodRule (w2Poly (sigF f (X 3 * A₁) (X 3 * A₂) (X 3 * A₃))) := by
  intro hG
  by_cases hz : zs 3 f = 0
  · obtain ⟨he, -⟩ := (aff_of_degreeOf_le (hf 3)).eq
    rw [hz, add_zero] at he
    refine not_goodRule_of_X7_sub_dvd (c := 0) (X7_sub_dvd_w2Poly fun a b ↦ ?_) hG
    rw [C_0, sub_zero]
    fin_cases a <;> fin_cases b <;> simp only [sigF] <;> rw [he]
    · exact ⟨-pderiv 3 f, by simp⟩
    · exact ⟨pderiv 3 f + A₃, by simp; ring⟩
    · exact ⟨pderiv 3 f + A₁, by simp; ring⟩
    · exact ⟨A₂, by simp⟩
  by_cases h1 : A₁ ≠ 0
  · exact h2 f A₁ A₂ A₃ hf hA₁ hA₂ hA₃ n₁ n₂ n₃ h1 hz
      (solvedDep_of_irreducible hG.1 hG.2.1 hG.2.2.1 (by decide))
      (solvedDep_of_irreducible hG.1 hG.2.1 hG.2.2.1 (by decide)) hG.2.2.2
  push Not at h1
  subst h1
  by_cases h3' : A₃ ≠ 0
  · have hR := (goodRule_rename_gen_two_iff _).mpr hG
    rw [rename_gen_two_w2Poly_sigF hf (MA4.X3_mul hA₁ n₁) (MA4.X3_mul hA₂ n₂)
      (MA4.X3_mul hA₃ n₃)] at hR
    have hf' : MA4 (-(f + X 3 * 0 + X 3 * A₂ + X 3 * A₃)) :=
      MA4.neg (MA4.add (MA4.add (MA4.add hf (MA4.X3_mul hA₁ n₁)) (MA4.X3_mul hA₂ n₂))
        (MA4.X3_mul hA₃ n₃))
    have hz' : zs 3 (-(f + X 3 * 0 + X 3 * A₂ + X 3 * A₃)) ≠ 0 := by
      rw [map_neg, map_add, map_add, map_add, zs_X3_mul, zs_X3_mul, zs_X3_mul]
      simpa using hz
    exact h2 _ A₃ A₂ 0 hf' hA₃ hA₂ hA₁ n₃ n₂ n₁ h3' hz'
      (solvedDep_of_irreducible hR.1 hR.2.1 hR.2.2.1 (by decide))
      (solvedDep_of_irreducible hR.1 hR.2.1 hR.2.2.1 (by decide)) hR.2.2.2
  push Not at h3'
  subst h3'
  have hA₂0 : A₂ ≠ 0 := by
    rcases hne with h | h | h
    · exact absurd rfl h
    · exact h
    · exact absurd rfl h
  rw [mul_zero] at hG
  exact h3 f A₂ hf hA₂ n₂ hA₂0 hz hG

/-- **Corollary 110.4** (Case Σ, constant exit `c`) from Theorems 110.2 and 110.3. -/
theorem sigmaConst_of [CharZero K] (h2 : Thm1102 (K := K)) (h3 : Thm1103 (K := K)) :
    ∀ (f A₁ A₂ A₃ : MvPolynomial (Fin 4) K) (c : K), MA4 f → MA4 A₁ → MA4 A₂ → MA4 A₃ →
      3 ∉ A₁.vars → 3 ∉ A₂.vars → 3 ∉ A₃.vars → (A₁ ≠ 0 ∨ A₂ ≠ 0 ∨ A₃ ≠ 0) →
      ¬ GoodRule (w2Poly (sigF f ((X 3 - C c) * A₁) ((X 3 - C c) * A₂)
        ((X 3 - C c) * A₃))) := by
  intro f A₁ A₂ A₃ c hf hA₁ hA₂ hA₃ n₁ n₂ n₃ hne hG
  have hG' := goodRule_aeval_transl hG c
  rw [aeval_transl_w2Poly] at hG'
  have hent : (fun a b ↦ aeval (transl c) (sigF f ((X 3 - C c) * A₁) ((X 3 - C c) * A₂)
      ((X 3 - C c) * A₃) a b)) = sigF (aeval (transl c) f) (X 3 * aeval (transl c) A₁)
      (X 3 * aeval (transl c) A₂) (X 3 * aeval (transl c) A₃) := by
    funext a b
    fin_cases a <;> fin_cases b <;> simp only [sigF] <;>
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
        Matrix.cons_val_one, map_neg, map_add, aeval_transl_X3_sub_mul]
  rw [hent] at hG'
  have hinj := aeval_transl_injective (σ := Fin 4) c
  refine sigmaConst0_of h2 h3 _ _ _ _ (MA4.aeval_transl hf c) (MA4.aeval_transl hA₁ c)
    (MA4.aeval_transl hA₂ c) (MA4.aeval_transl hA₃ c) (notMem_vars_aeval_transl n₁ c)
    (notMem_vars_aeval_transl n₂ c) (notMem_vars_aeval_transl n₃ c) ?_ hG'
  rcases hne with h | h | h
  · exact Or.inl ((map_ne_zero_iff _ hinj).mpr h)
  · exact Or.inr (Or.inl ((map_ne_zero_iff _ hinj).mpr h))
  · exact Or.inr (Or.inr ((map_ne_zero_iff _ hinj).mpr h))

end

end IntegrableSystems.CubeType.O2ConjS2
