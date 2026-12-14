/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.MiddleTwoTermPaths
public import IntegrableSystems.Classification.O2DirectPhase3.TwoTermSeparation

/-!
# Separation for the literal C coefficient pairs

Only a polynomial identity is relabeled to the existing separation algebra.
No GenericAgree premise is transported through this permutation.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.MiddleTwoTermSeparation
noncomputable section
open Function Finset MvPolynomial O2Direct MiddleTwoTermPaths
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil
variable {K : Type*} [Field K]

private def pairSwap : Equiv.Perm (Fin 8) where
  toFun := ![0,1,3,2,5,4,6,7]
  invFun := ![0,1,3,2,5,4,6,7]
  left_inv := by decide
  right_inv := by decide

private theorem rename_twice (Q : MvPolynomial (Fin 8) K) :
    rename pairSwap (rename pairSwap Q)=Q := by
  rw [rename_rename]
  have h : pairSwap ∘ pairSwap=id := by decide
  rw [h,rename_id,AlgHom.id_apply]

private theorem rename_ne {Q : MvPolynomial (Fin 8) K} (hQ : Q ≠ 0) :
    rename pairSwap Q ≠ 0 := fun hz ↦ hQ (by rw [← rename_twice Q,hz,map_zero])

private theorem coeff_copy (Q : MvPolynomial (Fin 8) K)
    (hs : Q.vars ⊆ {1,3,4,6}) (c : Fin 4) :
    rename (TwoTermPaths.coeffMap c) (rename pairSwap Q)=rename (coeffMap c) Q := by
  rw [rename_rename]
  simp only [rename_eq_aeval]
  apply aeval_congr_vars
  intro i hi
  rcases (show i=1 ∨ i=3 ∨ i=4 ∨ i=6 by simpa using hs hi) with
    rfl | rfl | rfl | rfl <;> fin_cases c <;> rfl

private theorem renamed_support {Q : MvPolynomial (Fin 8) K}
    (hs : Q.vars ⊆ {1,3,4,6}) : (rename pairSwap Q).vars ⊆ {1,2,5,6} := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (vars_rename pairSwap Q hj)
  exact (by decide : ∀ i ∈ ({1,3,4,6} : Finset (Fin 8)),
    pairSwap i ∈ ({1,2,5,6} : Finset (Fin 8))) i (hs hi)

/-- The literal C coefficient cross separates into the disjoint pairs13 and46. -/
theorem exists_separated [Infinite K] {q r : MvPolynomial (Fin 8) K}
    (hq : q ≠ 0) (hr : r ≠ 0) (hqs : q.vars ⊆ {1,3,4,6})
    (hrs : r.vars ⊆ {1,3,4,6}) (hf : functionalCross q r=0) :
    ∃ a b c d : MvPolynomial (Fin 8) K,
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      a.vars ⊆ {1,3} ∧ b.vars ⊆ {1,3} ∧
      c.vars ⊆ {4,6} ∧ d.vars ⊆ {4,6} ∧ r*b*d=q*a*c := by
  have hc : TwoTermPaths.functionalCross (rename pairSwap q) (rename pairSwap r)=0 := by
    simpa only [TwoTermPaths.functionalCross,MiddleTwoTermPaths.functionalCross,
      coeff_copy q hqs,coeff_copy r hrs] using hf
  obtain ⟨a,b,c,d,ha,hb,hc0,hd,has,hbs,hcs,hds,he⟩ :=
    TwoTermSeparation.exists_separated (rename_ne hq) (rename_ne hr)
      (renamed_support hqs) (renamed_support hrs) hc
  have hs13 (Q : MvPolynomial (Fin 8) K) (hQ : Q.vars ⊆ {1,2}) :
      (rename pairSwap Q).vars ⊆ {1,3} := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (vars_rename pairSwap Q hj)
    exact (by decide : ∀ i ∈ ({1,2} : Finset (Fin 8)),
      pairSwap i ∈ ({1,3} : Finset (Fin 8))) i (hQ hi)
  have hs46 (Q : MvPolynomial (Fin 8) K) (hQ : Q.vars ⊆ {5,6}) :
      (rename pairSwap Q).vars ⊆ {4,6} := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (vars_rename pairSwap Q hj)
    exact (by decide : ∀ i ∈ ({5,6} : Finset (Fin 8)),
      pairSwap i ∈ ({4,6} : Finset (Fin 8))) i (hQ hi)
  refine ⟨rename pairSwap a,rename pairSwap b,rename pairSwap c,rename pairSwap d,
    rename_ne ha,rename_ne hb,rename_ne hc0,rename_ne hd,
    hs13 a has,hs13 b hbs,hs46 c hcs,hs46 d hds,?_⟩
  simpa only [map_mul,rename_twice] using congrArg (rename pairSwap) he

/-- Original C generic agreement gives the separated coefficient identity. -/
theorem exists_separated_of_rule [CharZero K] {P q r : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars=univ)
    (hGA : GenericAgree (evalP P)) {φ ψ : K × K × K × K}
    (hψ : gdet ψ ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hqs : q.vars ⊆ {1,3,4,6}) (hrs : r.vars ⊆ {1,3,4,6})
    (he : P=mobGraph φ 0 5*q*mobGraph φ 2 7+mobGraph ψ 0 5*r*mobGraph ψ 2 7)
    (hE : ¬ EscapeE2_23_26 P) :
    ∃ a b c d : MvPolynomial (Fin 8) K,
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      a.vars ⊆ {1,3} ∧ b.vars ⊆ {1,3} ∧
      c.vars ⊆ {4,6} ∧ d.vars ⊆ {4,6} ∧ r*b*d=q*a*c := by
  exact exists_separated hq hr hqs hrs
    (functionalCross_eq_zero hP hMA hvars hGA hψ hq hqs hrs he hE)

end
end IntegrableSystems.CubeType.O2DirectPhase3.MiddleTwoTermSeparation
