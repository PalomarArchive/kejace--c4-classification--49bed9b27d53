/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FixedGraphTransfer
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorFixedRoots
public import IntegrableSystems.Classification.O2DirectPhase3.SplitDetMobius

/-!
# The fixed-graph twisted reflection

The cleared substitution `(X1, g(X0), X4, X5, g(X2), g(X3), X7, g(X6))`
is a permutation of a coordinatewise `cubePull`. It is multiaffine, and it is
irreducible when the original rule is irreducible and has full support.
The actual lower-234 divisor chart contracts the parent's H-level identity to
polynomial divisibility, hence to a nonzero scalar multiple of the original rule.

This formalizes Lemma 3 of the independently reviewed fixed-graph reflection
round, draft 1. The wrapper retains its finite-chart hypotheses through
`fixed_face_identity_of_factor`; no arbitrary specialized pivot is cancelled.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FixedGraphReflection

open Function Finset MvPolynomial O2Direct
open FixedGraphTransfer SplitDetMobius
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section
variable {K : Type*} [Field K]

/-- The literal permutation in the twisted reflection. -/
def slotPerm : Equiv.Perm (Fin 8) where
  toFun := ![1, 0, 4, 5, 2, 3, 7, 6]
  invFun := ![1, 0, 4, 5, 2, 3, 7, 6]
  left_inv := by decide
  right_inv := by decide

/-- Apply the Mobius map to exactly the four reflected slots. -/
def frame (g : K × K × K × K) : Fin 8 → K × K × K × K :=
  ![(1, 0, 0, 1), g, (1, 0, 0, 1), (1, 0, 0, 1), g, g, (1, 0, 0, 1), g]

/-- The polynomial obtained by clearing the four reflection denominators. -/
def pull (P : MvPolynomial (Fin 8) K) (g : K × K × K × K) :
    MvPolynomial (Fin 8) K := rename slotPerm (cubePull P (frame g))

/-- Clearing the four denominators preserves separate affine degree. -/
theorem polyMA_pull (P : MvPolynomial (Fin 8) K) (g : K × K × K × K) :
    PolyMA (pull P g) := by
  intro w
  have he := degreeOf_rename_of_injective (p := cubePull P (frame g))
    slotPerm.injective (slotPerm.symm w)
  rw [Equiv.apply_symm_apply] at he
  rw [pull, he]
  exact polyMA_cubePull P (frame g) _

/-- Invertibility preserves irreducibility of a full-support multiaffine rule. -/
theorem irreducible_pull [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    {g : K × K × K × K} (hg : gdet g ≠ 0) : Irreducible (pull P g) := by
  apply (FaceLemmaAux.prime_rename_of_injective slotPerm.injective ?_).irreducible
  apply (irreducible_cubePull_of_det_ne_zero hP hMA hvars ?_).prime
  intro k
  fin_cases k <;> simp [frame, gdet] <;> exact hg

/-- Evaluation of a coordinatewise pullback over any extension field. -/
theorem aeval_cubePull_frame {F : Type*} [Field F] [Algebra K F]
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (μ : Fin 8 → K × K × K × K) (x : Fin 8 → F)
    (hden : ∀ k, algebraMap K F (μ k).2.2.1 * x k + algebraMap K F (μ k).2.2.2 ≠ 0) :
    aeval x (cubePull P μ) =
      (∏ k : Fin 8, (algebraMap K F (μ k).2.2.1 * x k + algebraMap K F (μ k).2.2.2)) *
        aeval (fun k ↦ (algebraMap K F (μ k).1 * x k + algebraMap K F (μ k).2.1) /
          (algebraMap K F (μ k).2.2.1 * x k + algebraMap K F (μ k).2.2.2)) P := by
  classical
  conv_rhs => rw [← cubePull_id hMA]
  simp only [cubePull, map_sum, map_mul, map_prod, map_add, aeval_C, aeval_X, map_one, map_zero,
    one_mul, add_zero, zero_mul, zero_add, Finset.prod_const_one, mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.prod_mul_prod_compl S (fun k : Fin 8 ↦ algebraMap K F (μ k).2.2.1 * x k + algebraMap K F (μ k).2.2.2)]
  have hS : (∏ k ∈ S, (algebraMap K F (μ k).2.2.1 * x k + algebraMap K F (μ k).2.2.2)) *
      (∏ k ∈ S, (algebraMap K F (μ k).1 * x k + algebraMap K F (μ k).2.1) /
        (algebraMap K F (μ k).2.2.1 * x k + algebraMap K F (μ k).2.2.2)) =
      ∏ k ∈ S, (algebraMap K F (μ k).1 * x k + algebraMap K F (μ k).2.1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    exact mul_div_cancel₀ _ (hden k)
  calc algebraMap K F (P.coeff (Multiaffine.squarefreeExponent S)) *
        (∏ k ∈ S, (algebraMap K F (μ k).1 * x k + algebraMap K F (μ k).2.1)) *
        (∏ k ∈ Sᶜ, (algebraMap K F (μ k).2.2.1 * x k + algebraMap K F (μ k).2.2.2))
      = algebraMap K F (P.coeff (Multiaffine.squarefreeExponent S)) *
          ((∏ k ∈ S, (algebraMap K F (μ k).2.2.1 * x k + algebraMap K F (μ k).2.2.2)) *
            (∏ k ∈ S, (algebraMap K F (μ k).1 * x k + algebraMap K F (μ k).2.1) /
              (algebraMap K F (μ k).2.2.1 * x k + algebraMap K F (μ k).2.2.2))) *
          (∏ k ∈ Sᶜ, (algebraMap K F (μ k).2.2.1 * x k + algebraMap K F (μ k).2.2.2)) := by rw [hS]
    _ = (∏ k ∈ S, (algebraMap K F (μ k).2.2.1 * x k + algebraMap K F (μ k).2.2.2)) *
          (∏ k ∈ Sᶜ, (algebraMap K F (μ k).2.2.1 * x k + algebraMap K F (μ k).2.2.2)) *
          (algebraMap K F (P.coeff (Multiaffine.squarefreeExponent S)) *
            (∏ k ∈ S, (algebraMap K F (μ k).1 * x k + algebraMap K F (μ k).2.1) /
              (algebraMap K F (μ k).2.2.1 * x k + algebraMap K F (μ k).2.2.2))) := by ring


variable {L : Type*} [Field L] [Algebra K L]

/-- The affine twisted-reflection input vector. -/
def input (g : K × K × K × K) (x : Fin 8 → L) : Fin 8 → L :=
  ![x 1, value g (x 0), x 4, x 5, value g (x 2), value g (x 3), x 7, value g (x 6)]

/-- The four-denominator evaluation formula, with each denominator protected. -/
theorem aeval_pull {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (g : K × K × K × K) (x : Fin 8 → L)
    (h0 : den g (x 0) ≠ 0) (h2 : den g (x 2) ≠ 0)
    (h3 : den g (x 3) ≠ 0) (h6 : den g (x 6) ≠ 0) :
    aeval x (pull P g) = den g (x 0) * den g (x 2) * den g (x 3) * den g (x 6) *
      aeval (input g x) P := by
  have hd : ∀ k, algebraMap K L (frame g k).2.2.1 * (x ∘ slotPerm) k +
      algebraMap K L (frame g k).2.2.2 ≠ 0 := by
    intro k
    fin_cases k <;> simp [frame, slotPerm] <;> assumption
  rw [pull, aeval_rename, aeval_cubePull_frame hMA (frame g) (x ∘ slotPerm) hd]
  have hv : (fun k ↦ (algebraMap K L (frame g k).1 * (x ∘ slotPerm) k +
      algebraMap K L (frame g k).2.1) /
      (algebraMap K L (frame g k).2.2.1 * (x ∘ slotPerm) k +
      algebraMap K L (frame g k).2.2.2)) = input g x := by
    funext k
    fin_cases k <;> simp [frame, slotPerm, input, value]
  rw [hv]
  simp [Fin.prod_univ_eight, frame, slotPerm, den, mul_assoc]

private theorem aeval_lower (C : FaceDivisor.Context K L) (ell : Fin 4)
    (Q : MvPolynomial (Fin 8) K) :
    aeval (fun k ↦ C.ψ (X (faceMap ell k))) Q = C.ψ (rename (faceMap ell) Q) := by
  have hh : aeval (fun k ↦ C.ψ (X (faceMap ell k))) = C.ψ.comp (rename (faceMap ell)) := by
    ext k
    simp
  exact congrArg (fun f ↦ f Q) hh

/-- Contract an affine relation at lower cube 234 to divisibility by the rule. -/
theorem dvd_of_lower_three_vanish [Infinite K] (C : FaceDivisor.Context K L)
    {P Q : MvPolynomial (Fin 8) K} (hP : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (h5 : (5 : Fin 11) ∈ C.h.vars)
    (hQ7 : Q.degreeOf 7 ≤ 1)
    (hz : aeval (update (fun k ↦ C.ψ (X (faceMap 3 k))) 7 (C.root P 3)) Q = 0) :
    P ∣ Q := by
  let A := pderiv 7 P
  let B := evalVarZero 7 P
  let U := pderiv 7 Q
  let V := evalVarZero 7 Q
  let R := A * V - B * U
  let v : Fin 8 → L := fun k ↦ C.ψ (X (faceMap 3 k))
  have ha : aeval v A = C.aL P 3 := by
    rw [aeval_lower, FaceDivisor.Context.aL, lowerA_eq_rename hMA]
  have hb : aeval v B = C.bL P 3 := by
    rw [aeval_lower, FaceDivisor.Context.bL, lowerB_eq_rename hMA]
  have hA : C.aL P 3 ≠ 0 := C.aL_ne hMA hvars h5 (by decide)
  have he : aeval v U * (-C.bL P 3 / C.aL P 3) + aeval v V = 0 := by
    simpa only [aeval_update_lin hQ7, FaceDivisor.Context.root] using hz
  have hev : aeval v R = 0 := by
    simp only [R, map_sub, map_mul, ha, hb]
    field_simp at he
    linear_combination he
  have hR7 : (7 : Fin 8) ∉ R.vars := by
    intro hv
    rcases mem_union.mp (vars_sub_subset _ hv) with hm | hm
    · rcases mem_union.mp (vars_mul _ _ hm) with hm | hm
      · exact notMem_vars_pderiv_of_deg_le_one (hMA 7) hm
      · exact notMem_vars_evalVarZero 7 Q hm
    · rcases mem_union.mp (vars_mul _ _ hm) with hm | hm
      · exact notMem_vars_evalVarZero 7 P hm
      · exact notMem_vars_pderiv_of_deg_le_one hQ7 hm
  have hr : R = 0 := by
    by_contra hne
    apply C.psi_rename_ne h5 (by decide : DiagTypeAux.outB 3 5 = true) hne hR7
    rwa [aeval_lower] at hev
  have ha0 : A ≠ 0 := by
    intro hz
    apply hA
    rw [← ha, hz, map_zero]
  have hp : P = A * X 7 + B := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
  have hq : Q = U * X 7 + V := eq_pderiv_mul_X_add_of_deg_le_one hQ7
  have hd : P ∣ A * Q := by
    refine ⟨U, ?_⟩
    rw [hq, hp]
    dsimp only [R] at hr
    linear_combination hr
  exact (hP.prime.dvd_or_dvd hd).resolve_left (FaceLemmaAux.not_dvd_pderiv_self ha0)

/-- Divisibility by the original rule makes its irreducible reflection a scalar multiple. -/
theorem scalar_of_dvd [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    {g : K × K × K × K} (hg : gdet g ≠ 0) (hd : P ∣ pull P g) :
    ∃ c : K, c ≠ 0 ∧ pull P g = C c * P := by
  obtain ⟨u, hu⟩ := hP.associated_of_dvd (irreducible_pull hP hMA hvars hg) hd
  obtain ⟨c, hc, hcu⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  exact ⟨c, hc.ne_zero, by rw [← hu, hcu, mul_comm]⟩

/-- The actual fixed-graph face branch has the twisted reflection symmetry. -/
theorem scalar_of_face_factor [Infinite K] [CharZero L] (D : FaceDivisor.Context K L)
    {P a G : MvPolynomial (Fin 8) K} {g : K × K × K × K}
    (hg : gdet g ≠ 0) (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (ha7 : pderiv 7 a = 0)
    (he : P = a * mobGraph g 3 7 + mobGraph g 0 4 * G)
    (hD : D.h = rename (faceMap 0) (mobGraph g 0 4))
    (hNo : NoE3Factor P) (hAll : NoE3All P) {j : Fin 8} (hj : j ≠ 7)
    (hd : mobGraph g 0 4 ∣ splitDet P j) :
    ∃ c : K, c ≠ 0 ∧ pull P g = C c * P := by
  obtain ⟨hid, hden⟩ := D.fixed_face_identity_of_factor hg hP hMA hvars hGA ha7
    he hD hNo hAll hj hd
  have h5 : (5 : Fin 11) ∈ D.h.vars := by
    rw [hD]
    apply FaceDivisor.firstFace_active
    rw [MobiusGraphFactor.vars_mobGraph hg (by decide : (0 : Fin 8) ≠ 4)]
    decide
  apply scalar_of_dvd hP hMA hvars hg
  apply dvd_of_lower_three_vanish D hP hMA hvars h5 (polyMA_pull P g 7)
  let x : Fin 8 → L := update (fun k ↦ D.ψ (X (faceMap 3 k))) 7 (D.root P 3)
  change aeval x (pull P g) = 0
  have h0 : den g (x 0) ≠ 0 := hden 0 (by decide)
  have h2 : den g (x 2) ≠ 0 := hden 3 (by decide)
  have h3 : den g (x 3) ≠ 0 := hden 4 (by decide)
  have h6 : den g (x 6) ≠ 0 := hden 10 (by decide)
  have hv : input g x =
      ![D.ψ (X 2), value g (D.ψ (X 0)), D.ψ (X 8), D.ψ (X 9),
      value g (D.ψ (X 3)), value g (D.ψ (X 4)), D.root P 3,
      value g (D.ψ (X 10))] := by
    funext k
    fin_cases k <;> rfl
  rw [aeval_pull hMA g x h0 h2 h3 h6, hv, hid, mul_zero]

end
end IntegrableSystems.CubeType.O2DirectPhase3.FixedGraphReflection
