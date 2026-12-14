module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1ClassScale
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16Pair

/-!
# `Thm55Excl` from the eight class representatives (O2F-84)

`thm55Excl_of`: the dichotomy on the eight classes excluded in Theorem 55.1 follows from the dichotomy
`ClassRep` at the eight representatives (`34|34`, `34|3456`, `34|1234`, `16|16`, `16|1456`,
`16|1236`, `1234|1234`, `1236|1236`), by the orbit map `classRep_of_blocks`. The case analysis is on the
two blocks `(λ₁, λ₂, λ₃)`, `(λ₄, λ₅, λ₆)` of `λ`, `λ′` (each has zero sum); in these classes each block is
zero or has exactly one zero.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-- Lower pattern containing `{3, 4}`. -/
theorem thm55Excl_A [CharZero K]
    (h34_34 : ClassRep (K := K) ![1, -1, 0, 1] ![1, -1, 0, 1])
    (h34_3456 : ClassRep (K := K) ![1, -1, 0, 1] ![1, -1, 0, 0])
    (h34_1234 : ClassRep (K := K) ![1, -1, 0, 1] ![0, 0, 0, 1])
    (h1234 : ClassRep (K := K) ![0, 0, 0, 1] ![0, 0, 0, 1]) {l l' : Fin 4 → K} {e e' : Fin 3 → K} {κ κ' : Fin 2 → Fin 2 → K}
    (hl : l 2 ≠ 0 ∨ l 3 ≠ 0) (hl' : l' ≠ 0) (hsub : ∀ k, lam6 l k = 0 → lam6 l' k = 0)
    (h : PairCons (bRule l e κ) (bRule l' e' κ'))
    (hA2 : lam6 l 2 = 0) (hA3 : lam6 l 3 = 0) :
    (e' = 0 ∧ κ' = 0) ∨ ∃ ℓ : MvPolynomial (Fin 8) K, ℓ.totalDegree ≤ 1 ∧
      bRule l e κ = lamLin l * ℓ := by
  have hl0 : l ≠ 0 := fun h0 ↦ hl.elim (fun x ↦ x (by simp [h0])) (fun x ↦ x (by simp [h0]))
  have s0 := hsub 0; have s1' := hsub 1; have s2 := hsub 2; have s3 := hsub 3; have s5 := hsub 5
  simp only [lam6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at s0 s1' s2 s3 s5
  have hl'0 : ¬ (l' 0 = 0 ∧ l' 1 = 0 ∧ l' 2 = 0 ∧ l' 3 = 0) := fun ⟨a, b, c, d⟩ ↦
    hl' (funext fun i ↦ by fin_cases i <;> simpa)
  simp only [lam6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hA2 hA3
  have hl2 : l 2 = 0 := hA3
  have hl1 : l 1 = -l 0 := by linear_combination -hA2
  have hl3 : l 3 ≠ 0 := hl.resolve_left (by simp [hl2])
  have hu2 : l' 2 = 0 := s3 hA3
  have hu1 : l' 1 = -l' 0 := by linear_combination -(s2 hA2)
  by_cases h0 : l 0 = 0
  · have hu0 : l' 0 = 0 := s0 h0
    have hu1' : l' 1 = 0 := by rw [hu1, hu0]; simp
    have hu3 : l' 3 ≠ 0 := fun h3 ↦ hl'0 ⟨hu0, hu1', hu2, h3⟩
    refine classRep_of_blocks (a := ![0, 0]) (b := ![0, 1]) (a' := ![0, 0]) (b' := ![0, 1])
      (by simpa using h1234) hl0 (α := 1) (β := l 3) (α' := 1) (β' := l' 3) one_ne_zero hl3
      one_ne_zero hu3 ?_ ?_ h
    · ext i; fin_cases i <;> simp [h0, hl1, hl2]
    · ext i; fin_cases i <;> simp [hu0, hu1', hu2]
  · by_cases h0' : l' 0 = 0
    · have hu1' : l' 1 = 0 := by rw [hu1, h0']; simp
      have hu3 : l' 3 ≠ 0 := fun h3 ↦ hl'0 ⟨h0', hu1', hu2, h3⟩
      refine classRep_of_blocks (a := ![1, -1]) (b := ![0, 1]) (a' := ![0, 0]) (b' := ![0, 1])
        (by simpa using h34_1234) hl0 (α := l 0) (β := l 3) (α' := 1) (β' := l' 3) h0 hl3
        one_ne_zero hu3 ?_ ?_ h
      · ext i; fin_cases i <;> simp [hl1, hl2]
      · ext i; fin_cases i <;> simp [h0', hu1', hu2]
    · by_cases h3' : l' 3 = 0
      · refine classRep_of_blocks (a := ![1, -1]) (b := ![0, 1]) (a' := ![1, -1]) (b' := ![0, 0])
          (by simpa using h34_3456) hl0 (α := l 0) (β := l 3) (α' := l' 0) (β' := 1) h0 hl3
          h0' one_ne_zero ?_ ?_ h
        · ext i; fin_cases i <;> simp [hl1, hl2]
        · ext i; fin_cases i <;> simp [hu1, hu2, h3']
      · refine classRep_of_blocks (a := ![1, -1]) (b := ![0, 1]) (a' := ![1, -1]) (b' := ![0, 1])
          (by simpa using h34_34) hl0 (α := l 0) (β := l 3) (α' := l' 0) (β' := l' 3) h0 hl3
          h0' h3' ?_ ?_ h
        · ext i; fin_cases i <;> simp [hl1, hl2]
        · ext i; fin_cases i <;> simp [hu1, hu2]

/-- Lower pattern containing `{1, 6}`. -/
theorem thm55Excl_B [CharZero K]
    (h16_16 : ClassRep (K := K) ![0, 1, 1, -1] ![0, 1, 1, -1])
    (h16_1456 : ClassRep (K := K) ![0, 1, 1, -1] ![0, 1, 0, 0])
    (h16_1236 : ClassRep (K := K) ![0, 1, 1, -1] ![0, 0, 1, -1])
    (h1236 : ClassRep (K := K) ![0, 0, 1, -1] ![0, 0, 1, -1]) {l l' : Fin 4 → K} {e e' : Fin 3 → K} {κ κ' : Fin 2 → Fin 2 → K}
    (hl : l 2 ≠ 0 ∨ l 3 ≠ 0) (hl' : l' ≠ 0) (hsub : ∀ k, lam6 l k = 0 → lam6 l' k = 0)
    (h : PairCons (bRule l e κ) (bRule l' e' κ'))
    (hB0 : lam6 l 0 = 0) (hB5 : lam6 l 5 = 0) :
    (e' = 0 ∧ κ' = 0) ∨ ∃ ℓ : MvPolynomial (Fin 8) K, ℓ.totalDegree ≤ 1 ∧
      bRule l e κ = lamLin l * ℓ := by
  have hl0 : l ≠ 0 := fun h0 ↦ hl.elim (fun x ↦ x (by simp [h0])) (fun x ↦ x (by simp [h0]))
  have s0 := hsub 0; have s1' := hsub 1; have s2 := hsub 2; have s3 := hsub 3; have s5 := hsub 5
  simp only [lam6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at s0 s1' s2 s3 s5
  have hl'0 : ¬ (l' 0 = 0 ∧ l' 1 = 0 ∧ l' 2 = 0 ∧ l' 3 = 0) := fun ⟨a, b, c, d⟩ ↦
    hl' (funext fun i ↦ by fin_cases i <;> simpa)
  simp only [lam6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hB0 hB5
  have hl3 : l 3 = -l 2 := by linear_combination -hB5
  have hl2 : l 2 ≠ 0 := hl.elim id (fun x h2 ↦ x (by rw [hl3, h2]; simp))
  have hu0 : l' 0 = 0 := s0 hB0
  have hu3 : l' 3 = -l' 2 := by linear_combination -(s5 hB5)
  by_cases h1 : l 1 = 0
  · have hu1 : l' 1 = 0 := s1' h1
    have hu2 : l' 2 ≠ 0 := fun h2 ↦ hl'0 ⟨hu0, hu1, h2, by rw [hu3, h2]; simp⟩
    refine classRep_of_blocks (a := ![0, 0]) (b := ![1, -1]) (a' := ![0, 0]) (b' := ![1, -1])
      (by simpa using h1236) hl0 (α := 1) (β := l 2) (α' := 1) (β' := l' 2) one_ne_zero hl2
      one_ne_zero hu2 ?_ ?_ h
    · ext i; fin_cases i <;> simp [hB0, h1, hl3]
    · ext i; fin_cases i <;> simp [hu0, hu1, hu3]
  · by_cases ha : l' 1 = 0
    · have hu2 : l' 2 ≠ 0 := fun h2 ↦ hl'0 ⟨hu0, ha, h2, by rw [hu3, h2]; simp⟩
      refine classRep_of_blocks (a := ![0, 1]) (b := ![1, -1]) (a' := ![0, 0]) (b' := ![1, -1])
        (by simpa using h16_1236) hl0 (α := l 1) (β := l 2) (α' := 1) (β' := l' 2) h1 hl2
        one_ne_zero hu2 ?_ ?_ h
      · ext i; fin_cases i <;> simp [hB0, hl3]
      · ext i; fin_cases i <;> simp [hu0, ha, hu3]
    · by_cases hb : l' 2 = 0
      · refine classRep_of_blocks (a := ![0, 1]) (b := ![1, -1]) (a' := ![0, 1]) (b' := ![0, 0])
          (by simpa using h16_1456) hl0 (α := l 1) (β := l 2) (α' := l' 1) (β' := 1) h1 hl2
          ha one_ne_zero ?_ ?_ h
        · ext i; fin_cases i <;> simp [hB0, hl3]
        · ext i; fin_cases i <;> simp [hu0, hu3, hb]
      · refine classRep_of_blocks (a := ![0, 1]) (b := ![1, -1]) (a' := ![0, 1]) (b' := ![1, -1])
          (by simpa using h16_16) hl0 (α := l 1) (β := l 2) (α' := l' 1) (β' := l' 2) h1 hl2
          ha hb ?_ ?_ h
        · ext i; fin_cases i <;> simp [hB0, hl3]
        · ext i; fin_cases i <;> simp [hu0, hu3]

/-- **`Thm55Excl` from the eight representatives.** -/
theorem thm55Excl_of [CharZero K]
    (h34_34 : ClassRep (K := K) ![1, -1, 0, 1] ![1, -1, 0, 1])
    (h34_3456 : ClassRep (K := K) ![1, -1, 0, 1] ![1, -1, 0, 0])
    (h34_1234 : ClassRep (K := K) ![1, -1, 0, 1] ![0, 0, 0, 1])
    (h16_16 : ClassRep (K := K) ![0, 1, 1, -1] ![0, 1, 1, -1])
    (h16_1456 : ClassRep (K := K) ![0, 1, 1, -1] ![0, 1, 0, 0])
    (h16_1236 : ClassRep (K := K) ![0, 1, 1, -1] ![0, 0, 1, -1])
    (h1234 : ClassRep (K := K) ![0, 0, 0, 1] ![0, 0, 0, 1])
    (h1236 : ClassRep (K := K) ![0, 0, 1, -1] ![0, 0, 1, -1]) : Thm55Excl (K := K) := by
  intro l l' e e' κ κ' hl hl' hsub hx h
  rcases hx with ⟨hA2, hA3⟩ | ⟨hB0, hB5⟩
  · exact thm55Excl_A h34_34 h34_3456 h34_1234 h1234 hl hl' hsub h hA2 hA3
  · exact thm55Excl_B h16_16 h16_1456 h16_1236 h1236 hl hl' hsub h hB0 hB5

end

end IntegrableSystems.CubeType.O2ConjS1
