/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FixedGraphReflection

/-!
# The literal middle-face twisted pullback

This polynomial is the cleared substitution
(X1,X4,X5,psi(X0),X7,psi(X2),psi(X3),psi(X6)).
Only coordinatewise Mobius algebra is reused from the first-face proof.
No symmetry of GenericAgree is assumed.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.MiddleFixedGraphReflection
noncomputable section
open Function Finset MvPolynomial O2Direct FixedGraphTransfer SplitDetMobius
open TwoTermDeterminants
variable {K : Type*} [Field K]

/-- The exact source-slot permutation in the middle reflection. -/
def slotPerm : Equiv.Perm (Fin 8) where
  toFun := ![1,4,5,0,7,2,3,6]
  invFun := ![3,0,5,6,1,2,7,4]
  left_inv := by decide
  right_inv := by decide

/-- Mobius action on precisely the four target slots3,5,6,7. -/
def frame (g : K × K × K × K) : Fin 8 → K × K × K × K :=
  ![(1,0,0,1),(1,0,0,1),(1,0,0,1),g,(1,0,0,1),g,g,g]

/-- The four-denominator-cleared literal middle reflection. -/
def pull (P : MvPolynomial (Fin 8) K) (g : K × K × K × K) :
    MvPolynomial (Fin 8) K := rename slotPerm (cubePull P (frame g))

/-- The cleared reflection is separately affine. -/
theorem polyMA_pull (P : MvPolynomial (Fin 8) K) (g : K × K × K × K) :
    PolyMA (pull P g) := by
  intro w
  have he := degreeOf_rename_of_injective (p := cubePull P (frame g))
    slotPerm.injective (slotPerm.symm w)
  rw [Equiv.apply_symm_apply] at he
  rw [pull,he]
  exact polyMA_cubePull P (frame g) _

/-- Invertibility preserves the original full-support rule's irreducibility. -/
theorem irreducible_pull [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars=univ)
    {g : K × K × K × K} (hg : gdet g ≠ 0) : Irreducible (pull P g) := by
  apply (FaceLemmaAux.prime_rename_of_injective slotPerm.injective ?_).irreducible
  apply (irreducible_cubePull_of_det_ne_zero hP hMA hvars ?_).prime
  intro k
  fin_cases k <;> simp [frame,gdet] <;> exact hg

variable {L : Type*} [Field L] [Algebra K L]

/-- The ordered affine input vector of the middle reflection. -/
def input (g : K × K × K × K) (x : Fin 8 → L) : Fin 8 → L :=
  ![x 1,x 4,x 5,value g (x 0),x 7,value g (x 2),value g (x 3),value g (x 6)]

/-- Evaluation of the literal pullback, with all four finite denominators guarded. -/
theorem aeval_pull {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (g : K × K × K × K) (x : Fin 8 → L)
    (h0 : den g (x 0) ≠ 0) (h2 : den g (x 2) ≠ 0)
    (h3 : den g (x 3) ≠ 0) (h6 : den g (x 6) ≠ 0) :
    aeval x (pull P g)=den g (x 0)*den g (x 2)*den g (x 3)*den g (x 6)*
      aeval (input g x) P := by
  have hd : ∀ k, algebraMap K L (frame g k).2.2.1*(x ∘ slotPerm) k+
      algebraMap K L (frame g k).2.2.2 ≠ 0 := by
    intro k
    fin_cases k <;> simp [frame,slotPerm] <;> assumption
  rw [pull,aeval_rename,
    FixedGraphReflection.aeval_cubePull_frame hMA (frame g) (x ∘ slotPerm) hd]
  have hv : (fun k ↦ (algebraMap K L (frame g k).1*(x ∘ slotPerm) k+
      algebraMap K L (frame g k).2.1)/
      (algebraMap K L (frame g k).2.2.1*(x ∘ slotPerm) k+
        algebraMap K L (frame g k).2.2.2))=input g x := by
    funext k
    fin_cases k <;> simp [frame,slotPerm,input,value]
  rw [hv]
  simp [Fin.prod_univ_eight,frame,slotPerm,den,mul_assoc]

/-- The fixed05/27 graph annihilator, with original top coefficients. -/
def annihilator (P : MvPolynomial (Fin 8) K) (g : K × K × K × K) :=
  graphDen g 2*evalVarZero 7 P+graphNum g 2*pderiv 7 P

/-- At any input-graph point the exact output annihilator vanishes. -/
theorem annihilator_zero {P : MvPolynomial (Fin 8) K} {g : K × K × K × K}
    (hd : mobGraph g 0 5 ∣ annihilator P g) (v : Fin 8 → L)
    (hv : aeval v (mobGraph g 0 5)=0) : aeval v (annihilator P g)=0 := by
  obtain ⟨R,hR⟩ := hd
  rw [hR,map_mul,hv,zero_mul]

/-- A finite top slope on the fixed input graph protects and identifies its Mobius output. -/
theorem root_on_graph {P : MvPolynomial (Fin 8) K} {g : K × K × K × K}
    (hg : gdet g ≠ 0) (hd : mobGraph g 0 5 ∣ annihilator P g) (v : Fin 8 → L)
    (hv : aeval v (mobGraph g 0 5)=0) (hA : aeval v (pderiv 7 P) ≠ 0) :
    den g (v 2) ≠ 0 ∧
      -aeval v (evalVarZero 7 P)/aeval v (pderiv 7 P)=value g (v 2) := by
  have hz := annihilator_zero hd v hv
  have he : den g (v 2)*(-aeval v (evalVarZero 7 P)/aeval v (pderiv 7 P))-
      (algebraMap K L g.1*v 2+algebraMap K L g.2.1)=0 := by
    simp only [annihilator,graphDen,graphNum,map_add,map_mul,aeval_C,aeval_X] at hz
    dsimp only [den]
    field_simp [hA]
    linear_combination -hz
  exact value_of_graph hg he

/-- The fixed two-graph surface remains valid under arbitrary finite substitution. -/
theorem vanish_on_graphs {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {g : K × K × K × K} (hd : mobGraph g 0 5 ∣ annihilator P g) (v : Fin 8 → L)
    (hv : aeval v (mobGraph g 0 5)=0) (hn : den g (v 2) ≠ 0)
    (hy : v 7=value g (v 2)) : aeval v P=0 := by
  have hz := annihilator_zero hd v hv
  have he : den g (v 2)*v 7=algebraMap K L g.1*v 2+algebraMap K L g.2.1 := by
    rw [hy]
    exact mul_div_cancel₀ _ hn
  have hp := congrArg (aeval v) (eq_pderiv_mul_X_add_of_deg_le_one (hMA 7))
  simp only [map_add,map_mul,aeval_X] at hp
  simp only [annihilator,graphDen,graphNum,map_add,map_mul,aeval_C,aeval_X] at hz
  have hz' : den g (v 2)*aeval v P=0 := by
    dsimp only [den] at he ⊢
    linear_combination (algebraMap K L g.2.2.1*v 2+algebraMap K L g.2.2.2)*hp+
      aeval v (pderiv 7 P)*he+hz
  exact (mul_eq_zero.mp hz').resolve_left hn

omit [Field L] [Algebra K L] in
/-- Divisibility makes the irreducible literal reflection a nonzero scalar multiple. -/
theorem scalar_of_dvd [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars=univ)
    {g : K × K × K × K} (hg : gdet g ≠ 0) (hd : P ∣ pull P g) :
    ∃ c : K, c ≠ 0 ∧ pull P g=C c*P := by
  obtain ⟨u,hu⟩ := hP.associated_of_dvd (irreducible_pull hP hMA hvars hg) hd
  obtain ⟨c,hc,hcu⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  exact ⟨c,hc.ne_zero,by rw [← hu,hcu,mul_comm]⟩

end
end IntegrableSystems.CubeType.O2DirectPhase3.MiddleFixedGraphReflection
