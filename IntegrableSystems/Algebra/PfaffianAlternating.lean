module

public import IntegrableSystems.Algebra.PfaffianDerivation
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.Fin.Parity

/-!
# Alternation of recursive Pfaffians

For skew entries, simultaneous permutations of the row and column labels multiply
the recursive Pfaffian by the permutation sign. If the diagonal also vanishes,
repeated labels give zero in every size and every characteristic.

Signed deletion pairs the two removal orders directly, so repeated-label vanishing
does not cancel a factor of two. Adjacent swaps are proved from the recursion and
then extended to arbitrary permutations using mathlib's finite permutation generators.
-/

@[expose] public section

namespace IntegrableSystems.Pfaffian

open scoped BigOperators

variable {R ι : Type*} [CommRing R]

/-- Signed deletion against an arbitrary scalar function on the labels. -/
def contraction {n : ℕ} (p : ι → R) (F : (Fin n → ι) → R) (v : Fin (n + 1) → ι) : R :=
  ∑ i : Fin (n + 1), (-1 : R) ^ (i : ℕ) * p (v i) * F (v ∘ i.succAbove)

/-- The two deletion orders are paired with their actual opposite signs. -/
theorem contraction_contraction {n : ℕ} (p q : ι → R) (F : (Fin n → ι) → R)
    (v : Fin (n + 2) → ι) :
    contraction p (contraction q F) v =
      ∑ i : Fin (n + 1), ∑ j ≥ i, (-1 : R) ^ ((i : ℕ) + (j : ℕ)) *
        (p (v i.castSucc) * q (v j.succ) - p (v j.succ) * q (v i.castSucc)) *
          F (v ∘ i.castSucc.succAbove ∘ j.succAbove) := by
  simp only [contraction, Function.comp_apply, Finset.mul_sum]
  rw [Fin.sum_sum_eq_sum_triangle_add]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Ici] at hj
  have hdel : (v ∘ j.succ.succAbove) ∘ i.succAbove =
      v ∘ i.castSucc.succAbove ∘ j.succAbove := by
    change i.removeNth (j.succ.removeNth v) = j.removeNth (i.castSucc.removeNth v)
    rw [Fin.removeNth_removeNth_eq_swap]
    simp [Fin.predAbove, hj, Fin.succAbove]
  rw [hdel]
  simp only [Fin.val_castSucc, Fin.val_succ, Fin.succAbove_castSucc_of_le _ _ hj,
    Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hj), pow_add, pow_one,
    Function.comp_assoc]
  ring

/-- Repeated contraction vanishes by cancellation in pairs, including characteristic two. -/
theorem contraction_self {n : ℕ} (p : ι → R) (F : (Fin n → ι) → R)
    (v : Fin (n + 2) → ι) : contraction p (contraction p F) v = 0 := by
  simp [contraction_contraction, mul_comm]

/-- Two signed deletion contractions anticommute in every commutative ring. -/
theorem contraction_swap {n : ℕ} (p q : ι → R) (F : (Fin n → ι) → R)
    (v : Fin (n + 2) → ι) :
    contraction p (contraction q F) v = -contraction q (contraction p F) v := by
  rw [contraction_contraction, contraction_contraction]
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem contraction_cons {n : ℕ} (p : ι → R) (F : (Fin (n + 1) → ι) → R)
    (y : ι) (v : Fin (n + 1) → ι) :
    contraction p F (Fin.cons y v) = p y * F v -
      contraction p (fun w ↦ F (Fin.cons y w)) v := by
  rw [contraction, Fin.sum_univ_succ]
  simp [contraction, Fin.cons_comp_succ_succAbove, pow_succ, sub_eq_add_neg]
  rfl

/-- The recursive Pfaffian is signed deletion after fixing its first label. -/
theorem minor_cons {n : ℕ} (A : Matrix ι ι R) (x : ι) (v : Fin (n + 1) → ι) :
    minor A (Fin.cons x v) = contraction (A x) (minor A) v := rfl

private theorem minor_cons_cons {n : ℕ} (A : Matrix ι ι R) (x y : ι)
    (v : Fin (n + 2) → ι) :
    minor A (Fin.cons x (Fin.cons y v)) = A x y * minor A v -
      contraction (A x) (contraction (A y) (minor A)) v := by
  rw [minor_cons, contraction_cons]
  simp only [minor_cons]

/-- Swapping the first two labels negates every recursive Pfaffian of skew entries. -/
theorem minor_swap_first {n : ℕ} (A : Matrix ι ι R)
    (hskew : ∀ i j, A i j = -A j i) (x y : ι) (v : Fin n → ι) :
    minor A (Fin.cons x (Fin.cons y v)) = -minor A (Fin.cons y (Fin.cons x v)) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [minor, pfaffian_two] using hskew x y
  | one => simp [minor, pfaffian_odd (n := 3) (by decide)]
  | more n _ _ =>
    rw [minor_cons_cons, minor_cons_cons, contraction_swap (A x) (A y), hskew x y]
    ring

/-- Equal first labels give zero by paired cancellation, without excluding characteristic two. -/
theorem minor_repeat_first {n : ℕ} (A : Matrix ι ι R) (hdiag : ∀ i, A i i = 0)
    (x : ι) (v : Fin n → ι) : minor A (Fin.cons x (Fin.cons x v)) = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [minor, pfaffian_two] using hdiag x
  | one => simp [minor, pfaffian_odd (n := 3) (by decide)]
  | more n _ _ => simp only [minor_cons_cons, hdiag, zero_mul, contraction_self, sub_self]

private theorem swap_succAbove_adjacent {n : ℕ} (u w : Fin (n + 1))
    (huw : (u : ℕ) + 1 = w) :
    Equiv.swap u w ∘ u.succAbove = w.succAbove := by
  funext k
  apply Fin.ext
  simp only [Function.comp_apply, Equiv.swap_apply_def, Fin.succAbove]
  split_ifs <;> simp_all only [Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] <;>
    omega

private theorem adjacent_of_succAbove {n : ℕ} (j : Fin (n + 1)) (a b : Fin n)
    (h : (j.succAbove a : ℕ) + 1 = j.succAbove b) : (a : ℕ) + 1 = b := by
  simp only [Fin.succAbove] at h
  split_ifs at h <;> simp_all only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] <;> omega

private theorem minor_swap_zero_one {n : ℕ} (A : Matrix ι ι R)
    (hskew : ∀ i j, A i j = -A j i) (v : Fin (n + 2) → ι) :
    minor A (v ∘ Equiv.swap 0 1) = -minor A v := by
  have hs : v ∘ Equiv.swap 0 1 =
      Fin.cons (v 1) (Fin.cons (v 0) (fun k : Fin n ↦ v k.succ.succ)) := by
    funext k
    refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i) k
    · simp
    · simp
    · have h₀ : j.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
      have h₁ : j.succ.succ ≠ (1 : Fin (n + 2)) := by
        intro h
        have hh := congrArg Fin.val h
        simp only [Fin.val_succ, Fin.val_one] at hh
        omega
      simp only [Function.comp_apply, Fin.cons_succ, Equiv.swap_apply_of_ne_of_ne h₀ h₁]
  have hv : Fin.cons (v 0) (Fin.cons (v 1) (fun k : Fin n ↦ v k.succ.succ)) = v := by
    funext k
    refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i) k <;> rfl
  rw [hs, minor_swap_first A hskew, hv]

private theorem swap_removePair_adjacent {n : ℕ} (u w : Fin (n + 1))
    (huw : (u : ℕ) + 1 = w) :
    Equiv.swap u.succ w.succ ∘ removePair u = removePair w := by
  funext k
  change Equiv.swap u.succ w.succ ((u.succAbove k).succ) = (w.succAbove k).succ
  rw [(Fin.succ_injective _).swap_apply]
  exact congrArg Fin.succ (congrFun (swap_succAbove_adjacent u w huw) k)

/-- Every adjacent index transposition negates the Pfaffian in arbitrary order. -/
theorem minor_swap_adjacent {n : ℕ} (A : Matrix ι ι R)
    (hskew : ∀ i j, A i j = -A j i) (v : Fin n → ι)
    (i j : Fin n) (hij : (i : ℕ) + 1 = j) :
    minor A (v ∘ Equiv.swap i j) = -minor A v := by
  induction n using Nat.twoStepInduction with
  | zero => exact Fin.elim0 i
  | one => omega
  | more n ih _ =>
    cases i using Fin.cases with
    | zero =>
      have hj : j = 1 := by
        apply Fin.ext
        simp only [Fin.val_one]
        simp only [Fin.val_zero] at hij
        omega
      subst j
      exact minor_swap_zero_one A hskew v
    | succ u =>
      cases j using Fin.cases with
      | zero => simp only [Fin.val_succ, Fin.val_zero] at hij; omega
      | succ w =>
        have huw : (u : ℕ) + 1 = w := by
          simp only [Fin.val_succ] at hij
          omega
        let τ := Equiv.swap u w
        let T (k : Fin (n + 1)) :=
          (-1 : R) ^ (k : ℕ) * A (v 0) (v k.succ) * minor A (v ∘ removePair k)
        have hsum : (∑ k, -T (τ k)) = -(∑ k, T k) := by
          rw [Finset.sum_neg_distrib, Equiv.sum_comp]
        rw [minor_expand, minor_expand]
        change _ = -(∑ k, T k)
        rw [← hsum]
        apply Finset.sum_congr rfl
        intro k _
        have hz : Equiv.swap u.succ w.succ 0 = 0 :=
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero u).symm (Fin.succ_ne_zero w).symm
        have hs (l : Fin (n + 1)) : Equiv.swap u.succ w.succ l.succ = (τ l).succ :=
          (Fin.succ_injective _).swap_apply u w l
        dsimp only [T, Function.comp_apply]
        rw [hz, hs k]
        have hr₀ := swap_removePair_adjacent u w huw
        have hr₁ : Equiv.swap u.succ w.succ ∘ removePair w = removePair u := by
          funext l
          apply (Equiv.swap u.succ w.succ).injective
          simpa using (congrFun hr₀ l).symm
        have hp : (-1 : R) ^ (w : ℕ) = -(-1 : R) ^ (u : ℕ) := by
          rw [← huw, pow_succ]
          ring
        by_cases hku : k = u
        · subst k
          simp only [τ, Equiv.swap_apply_left, Function.comp_assoc, hr₀]
          rw [hp]
          ring
        by_cases hkw : k = w
        · subst k
          simp only [τ, Equiv.swap_apply_right, Function.comp_assoc, hr₁]
          rw [hp]
          ring
        have hτ : τ k = k := Equiv.swap_apply_of_ne_of_ne hku hkw
        rw [hτ]
        obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (Ne.symm hku)
        obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq (Ne.symm hkw)
        have hab : (a : ℕ) + 1 = b := adjacent_of_succAbove k a b (by rwa [ha, hb])
        have hr : Equiv.swap u.succ w.succ ∘ removePair k =
            removePair k ∘ Equiv.swap a b := by
          simpa only [removePair, ha, hb] using
            (removePair_strictMono k).injective.swap_comp a b
        have hm : minor A ((v ∘ Equiv.swap u.succ w.succ) ∘ removePair k) =
            -minor A (v ∘ removePair k) := by
          rw [Function.comp_assoc, hr]
          exact ih (v ∘ removePair k) a b hab
        rw [hm]
        ring

private def covarianceSubmonoid {n : ℕ} (A : Matrix ι ι R) :
    Submonoid (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ v, minor A (v ∘ σ) = σ.sign • minor A v}
  one_mem' := by intro v; simp
  mul_mem' := by
    intro σ τ hσ hτ v
    change minor A ((v ∘ σ) ∘ τ) = _
    rw [hτ, hσ, Equiv.Perm.sign_mul, smul_smul]
    rw [mul_comm τ.sign σ.sign]

/-- Simultaneous permutation of the ordered labels multiplies the Pfaffian by
the permutation sign. Skew entries suffice for covariance; no characteristic is excluded. -/
theorem minor_perm {n : ℕ} (A : Matrix ι ι R) (hskew : ∀ i j, A i j = -A j i)
    (v : Fin n → ι) (σ : Equiv.Perm (Fin n)) :
    minor A (v ∘ σ) = σ.sign • minor A v := by
  cases n with
  | zero =>
    have hσ : σ = 1 := Subsingleton.elim _ _
    simp [hσ]
  | succ n =>
    have hg : Submonoid.closure
        (Set.range fun i : Fin n ↦ Equiv.swap i.castSucc i.succ) ≤ covarianceSubmonoid A := by
      apply Submonoid.closure_le.mpr
      rintro _ ⟨i, rfl⟩
      change ∀ v, minor A (v ∘ Equiv.swap i.castSucc i.succ) =
        (Equiv.swap i.castSucc i.succ).sign • minor A v
      intro w
      have hi : i.castSucc ≠ i.succ := by
        intro h
        have hh := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_succ] at hh
        omega
      simpa [Equiv.Perm.sign_swap hi] using
        minor_swap_adjacent A hskew w i.castSucc i.succ rfl
    rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hg
    exact hg (show σ ∈ (⊤ : Submonoid (Equiv.Perm (Fin (n + 1)))) from trivial) v

/-- Matrix form of simultaneous row-and-column permutation covariance. -/
theorem pfaffian_perm {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (hskew : ∀ i j, A i j = -A j i) (σ : Equiv.Perm (Fin n)) :
    pfaffian (A.submatrix σ σ) = σ.sign • pfaffian A := by
  simpa [minor] using minor_perm A hskew id σ

private theorem minor_zero_of_first_eq {n : ℕ} (A : Matrix ι ι R)
    (hdiag : ∀ i, A i i = 0) (v : Fin (n + 2) → ι) (hv : v 0 = v 1) :
    minor A v = 0 := by
  have hcons : v = Fin.cons (v 0) (Fin.cons (v 0) (fun k : Fin n ↦ v k.succ.succ)) := by
    funext k
    refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i) k
    · rfl
    · exact hv.symm
    · rfl
  exact (congrArg (minor A) hcons).trans (minor_repeat_first A hdiag _ _)

/-- Any repeated labels annihilate a Pfaffian of alternating entries, in every order
and every characteristic. Zero diagonal is separate from skew symmetry, as required
in characteristic two. The proof transports the pair to the first two positions. -/
theorem minor_eq_zero_of_eq {n : ℕ} (A : Matrix ι ι R)
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i)
    (v : Fin n → ι) (i j : Fin n) (hij : i ≠ j) (hv : v i = v j) :
    minor A v = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => exact Fin.elim0 i
  | one => exact (hij (Subsingleton.elim _ _)).elim
  | more n _ _ =>
    let τ := Equiv.swap (0 : Fin (n + 2)) i
    have hk : τ j ≠ 0 := by
      intro h
      have hji : j = i := by simpa [τ] using congrArg τ h
      exact hij hji.symm
    let σ := τ * Equiv.swap (1 : Fin (n + 2)) (τ j)
    have hσ₀ : σ 0 = i := by
      change τ ((Equiv.swap 1 (τ j)) 0) = i
      rw [Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one (Ne.symm hk)]
      exact Equiv.swap_apply_left _ _
    have hσ₁ : σ 1 = j := by
      change τ ((Equiv.swap 1 (τ j)) 1) = j
      rw [Equiv.swap_apply_left]
      simp [τ]
    have hz : minor A (v ∘ σ) = 0 := minor_zero_of_first_eq A hdiag _ (by
      simpa only [Function.comp_apply, hσ₀, hσ₁] using hv)
    rw [minor_perm A hskew] at hz
    have h := congrArg (fun z : R ↦ σ.sign • z) hz
    simpa [smul_smul] using h

/-- A noninjective ordered index list has zero Pfaffian for alternating entries. -/
theorem minor_eq_zero_of_not_injective {n : ℕ} (A : Matrix ι ι R)
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i)
    (v : Fin n → ι) (hv : ¬ Function.Injective v) : minor A v = 0 := by
  classical
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hv
  exact minor_eq_zero_of_eq A hdiag hskew v i j hne hij

end IntegrableSystems.Pfaffian
