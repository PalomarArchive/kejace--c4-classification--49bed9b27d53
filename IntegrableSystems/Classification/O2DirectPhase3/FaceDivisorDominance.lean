/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorCross

/-!
# Seven-entry face-divisor dominance for upper cube 2

This module formalizes Lemma 6 of the reviewed round
`docs/research/rounds/o2-face-nonconstant-descent-20261201/draft-0.md`.

For a characteristic-zero field `K`, an irreducible multi-affine polynomial `P` of full support,
and an irreducible face factor `h` supported in `{0, 1, 2, 4}` with `4 ∈ h.vars`, `¬ h ∣ pderiv 7 P`
(discharged from `NoE3Factor P` and `h ∣ splitDet P j` for `j ≠ 7`), `¬ h ∣ splitDet P 3`, and
`¬ h.vars ⊆ {2, 4}`:

1. Choosing an active coordinate `t ∈ {0, 1}` of `H = rename (faceMap 0) h`, the unnormalized
   tangent derivations `tanDer H 2 t = H_t ∂_x2 - H_x2 ∂_t` and
   `tanDer H 5 t = H_t ∂_x12 - H_x12 ∂_t` kill `H` and descend to derivations `tanLDer H 2 t`,
   `tanLDer H 5 t` of the actual residue fraction field `resF (Ideal.span {H})`.
2. Combining these two tangent derivations with the five free coordinate derivations
   `∂_x23, ∂_x24, ∂_x3, ∂_x4, ∂_x34` gives a triangular nondegenerate Jacobian `TriOK` along
   `[6, 5, 4, 3, 2, 1, 0]` on `upN P 1 = (x2, x12, x23, x24, y123, y124, y234, 0)`.
3. By `aeval_ne_zero_of_tri`, every nonzero `Q ∈ K[X0, ..., X7]` with `7 ∉ Q.vars` survives
   evaluation at `upN P 1`. Consequently `A(u2)`, the coefficient vector `(B(u2), A(u2))`,
   the cleared upper slope `ψ(upperA 1)`, and every `splitDet P k` (`k ≠ 7`) are nonzero.

No algebraic closure or `GenericAgree` is required for the Jacobian dominance itself.
An optional wrapper combines dominance with `finite_face_common_upper_root_residue` under
`GenericAgree` and `NoE3All` to equate `upRoot P 1 = upRoot P 2`.
No excluded O2 classification route is imported or used.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux
open IntegrableSystems.CubeType.O2DirectPhase3.DiagTypeAux

noncomputable section

section Helpers

variable {K : Type*} [Field K]

private theorem top_deriv_ne {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hvars : P.vars = univ) : pderiv 7 P ≠ 0 := by
  intro h0
  have he := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
  rw [h0, zero_mul, zero_add] at he
  have hv : (7 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ _
  rw [he] at hv
  exact notMem_vars_evalVarZero 7 P hv

/-- In characteristic zero, the partial derivative in an active variable is nonzero. -/
theorem pderiv_ne_zero_of_mem_vars [CharZero K] {σ : Type*} [DecidableEq σ]
    {f : MvPolynomial σ K} {v : σ} (hv : v ∈ f.vars) : pderiv v f ≠ 0 := by
  obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
  intro h0
  have hpos : 1 ≤ m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmv)
  let m' : σ →₀ ℕ := m - Finsupp.single v 1
  have hm' : m' + Finsupp.single v 1 = m := by
    ext u
    simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hu : v = u
    · subst hu; simp; omega
    · simp [hu]
  have hc := congrArg (fun p ↦ p.coeff m') h0
  rw [coeff_pderiv, hm'] at hc
  change f.coeff m * ((m' v : K) + 1) = 0 at hc
  have h1 : f.coeff m ≠ 0 := mem_support_iff.mp hm
  have h2 : (m' v : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m' v)
  exact mul_ne_zero h1 h2 hc

/-- A face factor supported in `{0, 1, 2, 4}` but not in `{2, 4}` uses at least one of
the initial coordinates `x` (`0`) or `x1` (`1`) after first-face placement. -/
theorem firstFace_active_left {h : MvPolynomial (Fin 8) K}
    (hs : h.vars ⊆ {0, 1, 2, 4}) (hnot24 : ¬ h.vars ⊆ {2, 4}) :
    ∃ t : Fin 11, (t = 0 ∨ t = 1) ∧ t ∈ (rename (faceMap 0) h).vars := by
  rw [Finset.not_subset] at hnot24
  obtain ⟨i, hi, hi24⟩ := hnot24
  have hm := hs hi
  simp only [mem_insert, mem_singleton] at hm hi24
  have hmem : faceMap 0 i ∈ (rename (faceMap 0) h).vars := by
    rw [vars_rename_inj (faceMap_injective 0)]
    exact mem_image.mpr ⟨i, hi, rfl⟩
  rcases hm with rfl | rfl | rfl | rfl
  · exact ⟨0, Or.inl rfl, hmem⟩
  · exact ⟨1, Or.inr rfl, hmem⟩
  · exact (hi24 (Or.inl rfl)).elim
  · exact (hi24 (Or.inr rfl)).elim

/-- The unnormalized tangent derivation `H_q ∂_p - H_p ∂_q` descended to the actual
residue fraction field `resF (Ideal.span {H})`. -/
def tanLDer (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime] (p q : Fin 11) :
    Derivation K (resF (Ideal.span {H})) (resF (Ideal.span {H})) :=
  LDer (Ideal.span {H}) (DiagTypeAux.tanDer H p q) (der_mem_span_of (by
    rw [DiagTypeAux.tanDer_apply, mul_comm, sub_self]
    exact Ideal.zero_mem _))

theorem tanLDer_psi (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    (p q : Fin 11) (r : MvPolynomial (Fin 11) K) :
    tanLDer H p q ((ofPrime H).ψ r) =
      (ofPrime H).ψ (pderiv q H * pderiv p r - pderiv p H * pderiv q r) := by
  change LDer _ _ _ (psi _ r) = psi _ _
  rw [LDer_psi, DiagTypeAux.tanDer_apply]

theorem tanLDer_X_diag (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    {p q : Fin 11} (hpq : p ≠ q) :
    tanLDer H p q ((ofPrime H).ψ (X p)) = (ofPrime H).ψ (pderiv q H) := by
  rw [tanLDer_psi, pderiv_X_self, pderiv_X_of_ne hpq, mul_one, mul_zero, sub_zero]

theorem tanLDer_X_zero (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    {p q v : Fin 11} (hvp : v ≠ p) (hvq : v ≠ q) :
    tanLDer H p q ((ofPrime H).ψ (X v)) = 0 := by
  rw [tanLDer_psi, pderiv_X_of_ne hvp, pderiv_X_of_ne hvq,
    mul_zero, mul_zero, sub_self, map_zero]

theorem psi_pderiv_ne_zero [CharZero K] (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    {t : Fin 11} (ht : t ∈ H.vars) : (ofPrime H).ψ (pderiv t H) ≠ 0 := by
  intro h0
  exact not_dvd_pderiv_self (pderiv_ne_zero_of_mem_vars ht) ((ofPrime H).psi_eq_zero.mp h0)

end Helpers

namespace Context

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (C : Context K L)

/-- The seven-row derivation assignment for upper cube 2 (`C.upN P 1`):
slots 0, 1 use the two tangent derivations `τ2, τ12`, and slots 2..6 use the
free coordinate derivations `∂_x23, ∂_x24, ∂_x3, ∂_x4, ∂_x34`. -/
def upperTwoRows (τ2 τ12 : Derivation K L L) : Fin 8 → Derivation K L L :=
  ![τ2, τ12, C.D 8, C.D 9, C.D 3, C.D 4, C.D 10, 0]

variable {P h : MvPolynomial (Fin 8) K}

/-- Triangular nondegenerate Jacobian along `[6, 5, 4, 3, 2, 1, 0]` on `C.upN P 1`,
parametrized by explicit tangent derivations `τ2, τ12` on `L`. -/
theorem upperTwo_tri [Infinite K] (hirrP : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hC : C.h = rename (faceMap 0) h)
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hA : ¬ h ∣ pderiv 7 P) (hD3 : ¬ h ∣ splitDet P 3)
    (τ2 τ12 : Derivation K L L)
    (hτ2 : τ2 (C.ψ (X 2)) ≠ 0) (hτ12 : τ12 (C.ψ (X 5)) ≠ 0) (hτ12_2 : τ12 (C.ψ (X 2)) = 0) :
    TriOK (C.upperTwoRows τ2 τ12) (C.upN P 1) [6, 5, 4, 3, 2, 1, 0] := by
  have hhs : C.h.vars ⊆ {0, 1, 2, 5} := by rw [hC]; exact firstFace_vars hs
  have h5 : (5 : Fin 11) ∈ C.h.vars := by rw [hC]; exact firstFace_active h4
  have hc1 : C.h = rename (faceMap 1) h := hC.trans (firstFace_rename_eq hs)
  have hf : ∀ w : Fin 11, w ∉ ({0, 1, 2, 5} : Finset (Fin 11)) → w ∉ C.h.vars :=
    fun _ hw hm ↦ hw (hhs hm)
  have hx : ∀ w : Fin 11, w ∉ ({0, 1, 2, 5} : Finset (Fin 11)) →
      ∀ v : Fin 11, v ≠ w → C.D w (C.ψ (X v)) = 0 := by
    intro w hw v hv
    rw [C.D_X (hf w hw), ite_eq_right hv]
  have haL : ∀ ℓ : Fin 4, C.aL P ℓ ≠ 0 := C.lower_slopes_ne hMA hvars hC hs h4 hA
  have hW03 : C.ψ (lowerW (evalP P) 3 0) ≠ 0 := by
    change C.ψ (lowerW (evalP P) (faceMap 0 3) 0) ≠ 0
    rw [lowerW_eq_rename_splitDet hMA 0 3, Ne, C.psi_eq_zero, hC]
    exact fun hd ↦ hD3 (dvd_of_rename_dvd_rename (faceMap_injective 0) hd)
  have hW14 : C.ψ (lowerW (evalP P) 4 1) ≠ 0 := by
    change C.ψ (lowerW (evalP P) (faceMap 1 3) 1) ≠ 0
    rw [lowerW_eq_rename_splitDet hMA 1 3, Ne, C.psi_eq_zero, hc1]
    exact fun hd ↦ hD3 (dvd_of_rename_dvd_rename (faceMap_injective 1) hd)
  have hW3_10 : C.ψ (lowerW (evalP P) 10 3) ≠ 0 :=
    C.W_ne hirrP hMA hvars h5 (by decide) (by decide)
  -- Slot 6: ∂_x34 on y234
  refine ⟨C.D_root_ne (hf 10 (by decide)) (haL 3) hW3_10, ?_, ?_⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact C.D_root_out_any hMA (hf 10 (by decide)) (by decide)
    · exact C.D_root_out_any hMA (hf 10 (by decide)) (by decide)
    · exact hx 10 (by decide) 9 (by decide)
    · exact hx 10 (by decide) 8 (by decide)
    · exact hx 10 (by decide) 5 (by decide)
    · exact hx 10 (by decide) 2 (by decide)
  -- Slot 5: ∂_x4 on y124
  refine ⟨C.D_root_ne (hf 4 (by decide)) (haL 1) hW14, ?_, ?_⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact C.D_root_out_any hMA (hf 4 (by decide)) (by decide)
    · exact hx 4 (by decide) 9 (by decide)
    · exact hx 4 (by decide) 8 (by decide)
    · exact hx 4 (by decide) 5 (by decide)
    · exact hx 4 (by decide) 2 (by decide)
  -- Slot 4: ∂_x3 on y123
  refine ⟨C.D_root_ne (hf 3 (by decide)) (haL 0) hW03, ?_, ?_⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact hx 3 (by decide) 9 (by decide)
    · exact hx 3 (by decide) 8 (by decide)
    · exact hx 3 (by decide) 5 (by decide)
    · exact hx 3 (by decide) 2 (by decide)
  -- Slot 3: ∂_x24 on x24
  refine ⟨by simp [upperTwoRows, upN, upEnt, upperRaw, entN, C.D_X (hf 9 (by decide))], ?_, ?_⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact hx 9 (by decide) 8 (by decide)
    · exact hx 9 (by decide) 5 (by decide)
    · exact hx 9 (by decide) 2 (by decide)
  -- Slot 2: ∂_x23 on x23
  refine ⟨by simp [upperTwoRows, upN, upEnt, upperRaw, entN, C.D_X (hf 8 (by decide))], ?_, ?_⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact hx 8 (by decide) 5 (by decide)
    · exact hx 8 (by decide) 2 (by decide)
  -- Slot 1: τ12 on x12
  refine ⟨hτ12, ?_, ?_⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl
    exact hτ12_2
  -- Slot 0: τ2 on x2
  exact ⟨hτ2, by simp, trivial⟩

/-- Every nonzero polynomial in `K[X0, ..., X6]` survives evaluation at `C.upN P 1`,
given explicit tangent derivations `τ2, τ12` on `L`. -/
theorem upperTwo_seven_ne [Infinite K] [CharZero L] (hirrP : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hC : C.h = rename (faceMap 0) h)
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hA : ¬ h ∣ pderiv 7 P) (hD3 : ¬ h ∣ splitDet P 3)
    (τ2 τ12 : Derivation K L L)
    (hτ2 : τ2 (C.ψ (X 2)) ≠ 0) (hτ12 : τ12 (C.ψ (X 5)) ≠ 0) (hτ12_2 : τ12 (C.ψ (X 2)) = 0)
    {Q : MvPolynomial (Fin 8) K} (hQ : Q ≠ 0) (hQ7 : (7 : Fin 8) ∉ Q.vars) :
    aeval (C.upN P 1) Q ≠ 0 := by
  have hv : Q.vars ⊆ ([6, 5, 4, 3, 2, 1, 0] : List (Fin 8)).toFinset := by
    intro k hk
    have hk7 : k ≠ 7 := fun e ↦ hQ7 (e ▸ hk)
    fin_cases k <;> simp_all
  exact aeval_ne_zero_of_tri _ _ _ (by decide)
    (C.upperTwo_tri hirrP hMA hvars hC hs h4 hA hD3 τ2 τ12 hτ2 hτ12 hτ12_2) hQ hv

end Context

section Residue

variable {K : Type*} [Field K] [CharZero K]

/-- **Seven-entry face-divisor dominance (Lemma 6)** in the actual residue fraction field
`resF (Ideal.span {H})`. Every nonzero polynomial `Q ∈ K[X0, ..., X7]` with `7 ∉ Q.vars`
survives evaluation at `upN P 1 = (x2, x12, x23, x24, y123, y124, y234, 0)`.

All derivations (including the two unnormalized tangent derivations `tanLDer H 2 t` and
`tanLDer H 5 t`) are constructed explicitly in `resF (Ideal.span {H})`. -/
theorem upperTwo_seven_ne_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P)
    {j : Fin 8} (hj : j ≠ 7) (hd : h ∣ splitDet P j)
    (hD3 : ¬ h ∣ splitDet P 3) (hnot24 : ¬ h.vars ⊆ {2, 4})
    {Q : MvPolynomial (Fin 8) K} (hQ : Q ≠ 0) (hQ7 : (7 : Fin 8) ∉ Q.vars) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    aeval ((ofPrime H).upN P 1) Q ≠ 0 := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  obtain ⟨t, ht01, htH⟩ := firstFace_active_left hs hnot24
  have ht2 : (2 : Fin 11) ≠ t := by rcases ht01 with rfl | rfl <;> decide
  have ht5 : (5 : Fin 11) ≠ t := by rcases ht01 with rfl | rfl <;> decide
  have hHt : (ofPrime H).ψ (pderiv t H) ≠ 0 := psi_pderiv_ne_zero H htH
  refine (ofPrime H).upperTwo_seven_ne hP hMA hvars rfl hs h4
    (hNo j hj h hirr hd) hD3 (tanLDer H 2 t) (tanLDer H 5 t) ?_ ?_ ?_ hQ hQ7
  · rw [tanLDer_X_diag H ht2]; exact hHt
  · rw [tanLDer_X_diag H ht5]; exact hHt
  · exact tanLDer_X_zero H (by decide) ht2

/-- The affine upper slope `A(u2)` is nonzero in `resF (Ideal.span {H})`. -/
theorem upperTwo_slope_ne_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P)
    {j : Fin 8} (hj : j ≠ 7) (hd : h ∣ splitDet P j)
    (hD3 : ¬ h ∣ splitDet P 3) (hnot24 : ¬ h.vars ⊆ {2, 4}) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    aeval ((ofPrime H).upN P 1) (pderiv 7 P) ≠ 0 :=
  upperTwo_seven_ne_residue P h hP hMA hvars hs h4 hirr hNo hj hd hD3 hnot24
    (top_deriv_ne hMA hvars) (notMem_vars_pderiv_of_deg_le_one (hMA 7))

/-- The affine upper coefficient vector `(B(u2), A(u2))` is nonzero in `resF (Ideal.span {H})`. -/
theorem upperTwo_coeff_vec_ne_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P)
    {j : Fin 8} (hj : j ≠ 7) (hd : h ∣ splitDet P j)
    (hD3 : ¬ h ∣ splitDet P 3) (hnot24 : ¬ h.vars ⊆ {2, 4}) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    ¬(aeval ((ofPrime H).upN P 1) (evalVarZero 7 P) = 0 ∧
      aeval ((ofPrime H).upN P 1) (pderiv 7 P) = 0) :=
  fun h0 ↦ upperTwo_slope_ne_residue P h hP hMA hvars hs h4 hirr hNo hj hd hD3 hnot24 h0.2

/-- Every split determinant `D_k(u2)` (`k ≠ 7`) is nonzero in `resF (Ideal.span {H})`. -/
theorem upperTwo_splitDet_ne_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P)
    {j : Fin 8} (hj : j ≠ 7) (hd : h ∣ splitDet P j)
    (hD3 : ¬ h ∣ splitDet P 3) (hnot24 : ¬ h.vars ⊆ {2, 4})
    {k : Fin 8} (hk : k ≠ 7) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    aeval ((ofPrime H).upN P 1) (splitDet P k) ≠ 0 :=
  upperTwo_seven_ne_residue P h hP hMA hvars hs h4 hirr hNo hj hd hD3 hnot24
    (splitDet_ne_zero_of_irrFull hP hMA hvars hk) (notMem_vars_splitDet_seven hMA k)

/-- The cleared homogeneous upper slope `ψ(upperA 1)` is nonzero in `resF (Ideal.span {H})`,
hence the cleared upper coefficient vector `W2 = (ψ(upperB 1), ψ(upperA 1))` is nonzero. -/
theorem upperTwo_homog_A_ne_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P)
    {j : Fin 8} (hj : j ≠ 7) (hd : h ∣ splitDet P j)
    (hD3 : ¬ h ∣ splitDet P 3) (hnot24 : ¬ h.vars ⊆ {2, 4}) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    (ofPrime H).ψ (upperA (evalP P) 1) ≠ 0 := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  have haL := (ofPrime H).lower_slopes_ne_of_factor hMA hvars rfl hs h4 hirr hNo hj hd
  rw [(ofPrime H).psi_upperA hMA haL 1]
  exact mul_ne_zero ((ofPrime H).upScale_ne_zero haL 1)
    (upperTwo_slope_ne_residue P h hP hMA hvars hs h4 hirr hNo hj hd hD3 hnot24)

/-- Combining seven-entry dominance with `finite_face_common_upper_root_residue` under
`GenericAgree` and `NoE3All`: upper cube 2 has nonzero slope and shares the finite common
upper root `upRoot P 1 = upRoot P 2 = upRoot P 3`. -/
theorem upperTwo_root_eq_of_genericAgree_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    {j : Fin 8} (hj : j ≠ 7) (hd : h ∣ splitDet P j)
    (hD3 : ¬ h ∣ splitDet P 3) (hnot24 : ¬ h.vars ⊆ {2, 4}) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    let C := ofPrime H
    aeval (C.upN P 1) (pderiv 7 P) ≠ 0 ∧ C.upRoot P 1 = C.upRoot P 2 := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  obtain ⟨-, -, hvec⟩ :=
    finite_face_common_upper_root_residue P h hP hMA hvars hGA hs h4 hirr hNo hAll hj hd
  exact hvec 1 (upperTwo_coeff_vec_ne_residue P h hP hMA hvars hs h4 hirr hNo hj hd hD3 hnot24)

end Residue

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
