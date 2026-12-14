module

public import IntegrableSystems.Algebra.Pfaffian
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Derivatives of recursive Pfaffians

Hirota–Ohta (1991), *Hierarchies of Coupled Soliton Equations. I*,
equations (3.1) and (3.12), printed pp. 801–802. The differential-algebra
entry rule yields the sum of replacing each ordered index in turn.

The unsimplified index-replacement identity holds even for the upper-entry
recursive polynomial of an arbitrary matrix. Alternation is needed to interpret
it as an alternating form and to cancel repeated-label terms, not for this rule.
-/

@[expose] public section

namespace IntegrableSystems.Pfaffian

open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- First variation of the recursive Pfaffian: each product term has one edge
entry replaced by its variation. The empty and singleton variations vanish. -/
def variation : {n : ℕ} → Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R → R
  | 0, _, _ => 0
  | 1, _, _ => 0
  | n + 2, A, B => ∑ j : Fin (n + 1), (-1 : R) ^ (j : ℕ) *
      (B 0 j.succ * pfaffian (A.submatrix (removePair j) (removePair j)) +
        A 0 j.succ * variation (A.submatrix (removePair j) (removePair j))
          (B.submatrix (removePair j) (removePair j)))

/-- The recursive first variation is the actual derivative for any ring derivation. -/
theorem derivation_pfaffian {C : Type*} [CommRing C] [Algebra C R]
    (D : Derivation C R R) {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    D (pfaffian A) = variation A (A.map D) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [variation]
  | one => simp [variation]
  | more n ih _ =>
    simp only [pfaffian_expand, map_sum, Derivation.leibniz, smul_eq_mul]
    rw [variation]
    apply Finset.sum_congr rfl
    intro j _
    simp [ih, Derivation.leibniz_pow]
    have hm : (A.submatrix (removePair j) (removePair j)).map D =
        (A.map D).submatrix (removePair j) (removePair j) := rfl
    rw [hm]
    ring

private theorem sum_removePair {M : Type*} [AddCommMonoid M] {n : ℕ}
    (F : Fin (n + 2) → M) (j : Fin (n + 1)) :
    ∑ k, F k = F 0 + F j.succ + ∑ k, F (removePair j k) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succAbove _ j]
  simp [removePair, add_assoc]

private theorem removePair_ne_zero {n : ℕ} (j : Fin (n + 1)) (k : Fin n) :
    removePair j k ≠ 0 := Fin.succ_ne_zero _

private theorem removePair_ne_partner {n : ℕ} (j : Fin (n + 1)) (k : Fin n) :
    removePair j k ≠ j.succ :=
  (Fin.succ_injective _).ne (Fin.succAbove_ne j k)

private theorem update_removePair_zero {ι : Type*} {n : ℕ}
    (v : Fin (n + 2) → ι) (j : Fin (n + 1)) (a : ι) :
    Function.update v 0 a ∘ removePair j = v ∘ removePair j :=
  Function.update_comp_eq_of_forall_ne v a (removePair_ne_zero j)

private theorem update_removePair_partner {ι : Type*} {n : ℕ}
    (v : Fin (n + 2) → ι) (j : Fin (n + 1)) (a : ι) :
    Function.update v j.succ a ∘ removePair j = v ∘ removePair j :=
  Function.update_comp_eq_of_forall_ne v a (removePair_ne_partner j)

private theorem update_removePair_retained {ι : Type*} {n : ℕ}
    (v : Fin (n + 2) → ι) (j : Fin (n + 1)) (k : Fin n) (a : ι) :
    Function.update v (removePair j k) a ∘ removePair j =
      Function.update (v ∘ removePair j) k a :=
  Function.update_comp_eq_of_injective v (removePair_strictMono j).injective k a

/-- Expansion of an ordered minor, without assumptions on its labels or entries. -/
theorem minor_expand {ι : Type*} {n : ℕ} (A : Matrix ι ι R) (v : Fin (n + 2) → ι) :
    minor A v = ∑ j : Fin (n + 1), (-1 : R) ^ (j : ℕ) * A (v 0) (v j.succ) *
      minor A (v ∘ removePair j) := rfl

private theorem sum_replacement_expand {ι : Type*} {n : ℕ} (A : Matrix ι ι R)
    (σ : ι → ι) (v : Fin (n + 2) → ι) :
    (∑ k, minor A (Function.update v k (σ (v k)))) =
      ∑ j : Fin (n + 1), (-1 : R) ^ (j : ℕ) *
        ((A (σ (v 0)) (v j.succ) + A (v 0) (σ (v j.succ))) *
            minor A (v ∘ removePair j) +
          A (v 0) (v j.succ) *
            ∑ k, minor A (Function.update (v ∘ removePair j) k (σ (v (removePair j k))))) := by
  simp_rw [minor_expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [sum_removePair _ j]
  simp only [update_removePair_zero, update_removePair_partner, update_removePair_retained]
  have h₀ : ∀ k, (0 : Fin (n + 2)) ≠ removePair j k :=
    fun k ↦ (removePair_ne_zero j k).symm
  have hj : ∀ k, j.succ ≠ removePair j k := fun k ↦ (removePair_ne_partner j k).symm
  simp [h₀, hj, (Fin.succ_ne_zero j).symm]
  rw [← Finset.mul_sum]
  ring

/-- A variation shifting both ends of each entry is the sum of single-position
replacements in the ordered index list. No injectivity of the list is required. -/
theorem variation_index_replacement {ι : Type*} {n : ℕ} (A : Matrix ι ι R)
    (σ : ι → ι) (v : Fin n → ι) :
    variation (A.submatrix v v)
        (fun i j ↦ A (σ (v i)) (v j) + A (v i) (σ (v j))) =
      ∑ k, minor A (Function.update v k (σ (v k))) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [variation]
  | one => simp [variation, minor]
  | more n ih _ =>
    simp only [variation]
    rw [sum_replacement_expand]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.submatrix_apply, Matrix.submatrix_submatrix]
    exact congrArg (fun z ↦ (-1 : R) ^ (j : ℕ) *
      ((A (σ (v 0)) (v j.succ) + A (v 0) (σ (v j.succ))) *
          minor A (v ∘ removePair j) + A (v 0) (v j.succ) * z)) (ih (v ∘ removePair j))

/-- General differential-algebra index-replacement rule. The entry derivative is
assumed, but the derivative of the Pfaffian is proved from Leibniz and the recursion.
The list may have repeated labels and the replacement map may be arbitrary. -/
theorem derivation_minor {C ι : Type*} [CommRing C] [Algebra C R]
    (D : Derivation C R R) (A : Matrix ι ι R) (σ : ι → ι)
    (hD : ∀ i j, D (A i j) = A (σ i) j + A i (σ j))
    {n : ℕ} (v : Fin n → ι) :
    D (minor A v) = ∑ k, minor A (Function.update v k (σ (v k))) := by
  rw [minor, derivation_pfaffian]
  have hmap : (A.submatrix v v).map D =
      fun i j ↦ A (σ (v i)) (v j) + A (v i) (σ (v j)) := by
    ext i j
    exact hD (v i) (v j)
  rw [hmap]
  exact variation_index_replacement A σ v

/-- Hirota–Ohta (3.12), in every order and for every natural index-shift size.
For the source's `∂ₘ`, supply its derivation and dispersion hypothesis (3.1).
This is the unsimplified sum; no repeated-index cancellation is assumed. -/
theorem dispersion {C : Type*} [CommRing C] [Algebra C R]
    (D : Derivation C R R) (A : Matrix ℕ ℕ R) (m : ℕ)
    (hD : ∀ i j, D (A i j) = A (i + m) j + A i (j + m))
    {n : ℕ} (v : Fin n → ℕ) :
    D (minor A v) = ∑ k, minor A (Function.update v k (v k + m)) :=
  derivation_minor D A (fun i ↦ i + m) hD v

end IntegrableSystems.Pfaffian
