module

public import IntegrableSystems.Classification.CubeTypeO2SepIrr
public import IntegrableSystems.Classification.CubeTypeMixedSectorInvariant

/-!
# The members of the irreducible full-support declared list are irreducible of full support

Notes `docs/conjectures/o2-mixed-content-cover.md` §17; blueprint `thm:o2m_quotient_assembly`.

* `irrFull_of_totalDegree_le_one`: a polynomial of total degree `≤ 1` with full support is
  irreducible of full support (any field).
* `irrFull_irrPoly`: every valid representative of `IrrList` (`CubeTypeO2SepIrr`) is irreducible
  with full support: the homogeneous Miwa and edge forms, the (essential) affine rules, the
  exceptional edge, the seven binomials and every level twist `sBKP^γ` (an invertible cube
  pullback of Schwarzian BKP, `MixedSectorInvariant.irrFull_cubePull`).
* `irrFull_of_irrList`, `polyMA_of_irrList`.

Not claimed: completeness of `IrrList` (Conjecture L), O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2IrrFullList

open Function Finset MvPolynomial
open O2MainConditional O2SepIrr MixedSectorInvariant QuarticBinomials O2ListLevelTwist
  ConfluentSBKP

noncomputable section

variable {K : Type*} [Field K]

/-- A slot is a variable when moving it changes some value. -/
theorem mem_vars_of_eval_update_ne {P : MvPolynomial (Fin 8) K} {i : Fin 8} (y : Fin 8 → K)
    (a b : K) (h : eval (update y i a) P ≠ eval (update y i b) P) : i ∈ P.vars := by
  by_contra hi
  exact h (by rw [eval_update_of_notMem_vars hi, eval_update_of_notMem_vars hi])

/-- **Total degree exactly one is irreducible** (any field). -/
theorem irreducible_of_totalDegree_le_one {P : MvPolynomial (Fin 8) K} (hd : P.totalDegree ≤ 1)
    (hP0 : P.totalDegree ≠ 0) : Irreducible P := by
  have hne : P ≠ 0 := by rintro rfl; exact hP0 (by simp)
  refine ⟨fun hu ↦ hP0 ?_, fun B D hBD ↦ ?_⟩
  · obtain ⟨Q, hQ⟩ := hu.exists_right_inv
    have hQ0 : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hQ; exact zero_ne_one hQ
    have := totalDegree_mul_of_isDomain hne hQ0
    rw [hQ, totalDegree_one] at this
    omega
  · have hB0 : B ≠ 0 := by rintro rfl; rw [zero_mul] at hBD; exact hne hBD
    have hD0 : D ≠ 0 := by rintro rfl; rw [mul_zero] at hBD; exact hne hBD
    have htd := totalDegree_mul_of_isDomain hB0 hD0
    rw [← hBD] at htd
    have hunit : ∀ Q : MvPolynomial (Fin 8) K, Q ≠ 0 → Q.totalDegree = 0 → IsUnit Q := by
      intro Q hQ h0
      rw [totalDegree_eq_zero_iff_eq_C] at h0
      rw [h0] at hQ ⊢
      exact (Ne.isUnit (fun h ↦ hQ (by rw [h, C_0]))).map C
    rcases Nat.eq_zero_or_pos B.totalDegree with h | h
    · exact Or.inl (hunit B hB0 h)
    · exact Or.inr (hunit D hD0 (by omega))

/-- **Degree `≤ 1` with full support is irreducible of full support.** -/
theorem irrFull_of_totalDegree_le_one {P : MvPolynomial (Fin 8) K} (hd : P.totalDegree ≤ 1)
    (hv : P.vars = Finset.univ) : IrrFull P := by
  have hP0 : P.totalDegree ≠ 0 := by
    intro h0
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    have : P.vars = ∅ := by rw [h0, vars_C]
    rw [hv] at this
    exact absurd this (by decide)
  exact ⟨irreducible_of_totalDegree_le_one hd hP0, hv⟩

/-- An affine family member is irreducible of full support. -/
theorem irrFull_of_u0Family_affine {P : MvPolynomial (Fin 8) K} (h : U0Family .affine P) :
    IrrFull P := by
  obtain ⟨hd, -, hb⟩ := h
  refine irrFull_of_totalDegree_le_one hd (eq_univ_iff_forall.mpr fun i ↦ ?_)
  rw [mem_vars_iff_mem_support]
  exact ⟨Finsupp.single i 1, mem_support_iff.mpr (hb i), by simp⟩

/-- The homogeneous Miwa form `M_{1,r}` has full support. -/
theorem vars_u0MiwaPoly_one {r : K} (hr : r ≠ 0) : (u0MiwaPoly 1 r).vars = Finset.univ := by
  classical
  refine eq_univ_iff_forall.mpr fun i ↦ ?_
  have key : ∀ j : Fin 8, eval (update (fun k ↦ if k = j then (1 : K) else 0) i 1)
      (u0MiwaPoly 1 r) ≠ eval (update (fun k ↦ if k = j then (1 : K) else 0) i 0)
      (u0MiwaPoly 1 r) → i ∈ (u0MiwaPoly 1 r).vars :=
    fun j h ↦ mem_vars_of_eval_update_ne _ 1 0 h
  fin_cases i
  · exact key 7 (by simp [u0MiwaPoly])
  · exact key 6 (by simp [u0MiwaPoly, hr])
  · exact key 5 (by simp [u0MiwaPoly, hr])
  · exact key 4 (by simp [u0MiwaPoly, hr])
  · exact key 3 (by simp [u0MiwaPoly, hr])
  · exact key 2 (by simp [u0MiwaPoly, hr])
  · exact key 1 (by simp [u0MiwaPoly, hr])
  · exact key 0 (by simp [u0MiwaPoly])

theorem gdet_ltMu_ne_zero {γ : K × K × K × K} (hγ : gdet γ ≠ 0) (k : Fin 8) :
    gdet (ltMu γ k) ≠ 0 := by
  fin_cases k
  · simpa [ltMu] using (gdet_gadj γ).symm ▸ hγ
  all_goals first | simpa [ltMu] using hγ | simp [ltMu, gdet]

/-- **Every valid representative of `IrrList` is irreducible with full support.** -/
theorem irrFull_irrPoly {a : IrrRep K} (ha : a.Valid) : IrrFull (irrPoly a) := by
  rcases a with (⟨r⟩ | ⟨r⟩ | ⟨l, i⟩ | ⟨k, r⟩ | ⟨p, q, r⟩) | ⟨p, q, r⟩ | _ | ⟨i, κ⟩ | γ
  · exact ⟨irreducible_u0MiwaPoly one_ne_zero ha.1, vars_u0MiwaPoly_one ha.1⟩
  · exact ⟨irreducible_u0EdgeQuad 0 one_ne_zero ha.1, vars_u0EdgeQuad 0 one_ne_zero ha.1⟩
  · exact absurd ha.2 (by simp [HomDeclRep.kind])
  · exact absurd ha.2 (by simp [HomDeclRep.kind])
  · exact irrFull_of_u0Family_affine (u0Family_of_kind ha rfl)
  · exact irrFull_of_u0Family_affine (u0Family_of_kind ha rfl)
  · have h1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    exact ⟨irreducible_u0EdgeQuad 1 one_ne_zero h1, vars_u0EdgeQuad 1 one_ne_zero h1⟩
  · exact ⟨irreducible_binomialPoly i ha.2, vars_binomialPoly i ha.2⟩
  · exact irrFull_cubePull (polyMA_sBKPc 0) ⟨irreducible_sBKPc 0, vars_sBKPc 0⟩
      (gdet_ltMu_ne_zero ha)

theorem irrFull_of_irrList {R : MvPolynomial (Fin 8) K} (h : IrrList R) : IrrFull R := by
  obtain ⟨a, ha, rfl⟩ := h
  exact irrFull_irrPoly ha

theorem polyMA_of_irrList {R : MvPolynomial (Fin 8) K} (h : IrrList R) : PolyMA R := by
  obtain ⟨a, -, rfl⟩ := h
  exact polyMA_irrPoly a

end

end IntegrableSystems.CubeType.O2IrrFullList
