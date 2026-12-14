module

public import IntegrableSystems.Classification.O2DirectPhase3.W2RootRigidR2

/-!
# Phase 3 (`W2RootRigid`): root rigidity of `W₂` (Theorem A)

Lane P6 (`docs/conjectures/o2-direct-phase3.md` §5.2, §5.4). The diagonal roots are rigid:

* `r₃`: `w2_r3_rigid` (lemmas G1, G3; `W2RootRigidS12`, `W2RootRigidV`);
* `r₂`: `w2_r2_rigid` (lemmas G2, G4, G5; `W2RootRigidS14`, `W2RootRigidR2`);
* `r₁`: the reversal `ρ = Symmetry.gen 2` (slots `1 ↔ 3`, `4 ↔ 6`) preserves all hypotheses and sends
  `(N₁, D₁)` to `-(N₃, D₃)` of the reversed rule with `X₄ ↔ X₆` (`w2_pair1_rev`), so `r₃`-rigidity of
  the reversed rule is `r₁`-rigidity of `P` (`w2_r1_rigid`).

**Theorem A** (`w2RootRigidity`): over an infinite field, `W2RootRigidity K`. With Theorem B
(`w2NonCaseJClosure_of_rootRigidity`) this gives `W2NonCaseJClosure K` (`w2NonCaseJClosure`).

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-- The swap `X₄ ↔ X₆`. -/
def rrSw : Fin 8 → Fin 8 := ![0, 1, 2, 3, 6, 5, 4, 7]

theorem rrSw_inj : Injective rrSw := by decide

/-- The diagonal substitution `X₂ ↦ X₁` on `Fin 8`. -/
def rrS21 : Fin 8 → Fin 8 := ![0, 1, 1, 3, 4, 5, 6, 7]

theorem rename_fix8 {f : Fin 8 → Fin 8} {p : MvPolynomial (Fin 8) K} (h : ∀ i ∈ p.vars, f i = i) :
    rename f p = p := by
  rw [← aeval_X_left_apply (rename f p), aeval_rename]
  conv_rhs => rw [← aeval_X_left_apply p]
  exact aeval_congr_vars fun i hi ↦ by simp [h i hi]

theorem rename_congr8 {f g : Fin 8 → Fin 8} {p : MvPolynomial (Fin 8) K}
    (h : ∀ i ∈ p.vars, f i = g i) : rename f p = rename g p := by
  rw [← aeval_X_left_apply (rename f p), ← aeval_X_left_apply (rename g p), aeval_rename,
    aeval_rename]
  exact aeval_congr_vars fun i hi ↦ by simp [h i hi]

theorem w2Wr_neg (v : Fin 8) (N D : MvPolynomial (Fin 8) K) : w2Wr v (-N) (-D) = w2Wr v N D := by
  unfold w2Wr; simp only [map_neg]; ring

theorem w2Wr_rename_sw (s : Fin 8) (N D : MvPolynomial (Fin 8) K) :
    w2Wr (rrSw s) (rename rrSw N) (rename rrSw D) = rename rrSw (w2Wr s N D) := by
  unfold w2Wr
  rw [← rename_pderiv_of_injective rrSw_inj, ← rename_pderiv_of_injective rrSw_inj]
  simp only [map_sub, map_mul]

theorem w2Wr_eq_zero_of_rename_sw {s : Fin 8} {N D : MvPolynomial (Fin 8) K}
    (h : w2Wr (rrSw s) (-rename rrSw N) (-rename rrSw D) = 0) : w2Wr s N D = 0 := by
  rw [w2Wr_neg, w2Wr_rename_sw] at h
  exact rename_injective rrSw rrSw_inj (by rw [h, map_zero])

/-- **The reversal on the diagonal pairs**: `(N₃, D₃)` of `ρ(P)` is `-(N₁, D₁)` of `P` with
`X₄ ↔ X₆`. -/
theorem w2_pair1_rev [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (hW : MemW2 P) :
    w2A1 (rename (Symmetry.gen 2) P) + w2A2 (rename (Symmetry.gen 2) P) = -rename rrSw (w2A1 P) ∧
      w2B1 (rename (Symmetry.gen 2) P) + w2B2 (rename (Symmetry.gen 2) P) =
        -rename rrSw (w2B1 P) := by
  set P' := rename (Symmetry.gen 2) P with hP'
  have hMA' : PolyMA P' := O2DirectPhase2.polyMA_rename_gen_two hMA
  have hodd' : VanishOddDiag P' := (memW2_rename_gen_two hW).1
  have eP' := w2_odd_expansion hMA' hodd'
  have eP := w2_odd_expansion hMA hW.1
  have dE : ∀ i ∈ evenSlots, rrS21 i = i := by decide
  have dE' : ∀ i ∈ evenSlots, (rrS21 ∘ Symmetry.gen 2) i = rrSw i := by decide
  have dS : ∀ i ∈ ({0, 1, 4, 5, 6} : Finset (Fin 8)), rrSw i ∈ ({0, 1, 4, 5, 6} : Finset (Fin 8)) := by
    decide
  have hfix : ∀ k, rename rrS21 (w2OddCoeff P' k) = w2OddCoeff P' k := fun k ↦
    rename_fix8 fun i hi ↦ dE i (vars_w2OddCoeff_subset P' k hi)
  have hsw : ∀ k, rename (rrS21 ∘ Symmetry.gen 2) (w2OddCoeff P k) = rename rrSw (w2OddCoeff P k) :=
    fun k ↦ rename_congr8 fun i hi ↦ dE' i (vars_w2OddCoeff_subset P k hi)
  have key : rename rrS21 P' = rename (rrS21 ∘ Symmetry.gen 2) P := by
    rw [hP', rename_rename]
  have k1 : (rrS21 ∘ Symmetry.gen 2) 1 = 3 := rfl
  have k2 : (rrS21 ∘ Symmetry.gen 2) 2 = 1 := rfl
  have k3 : (rrS21 ∘ Symmetry.gen 2) 3 = 1 := rfl
  have k7 : (rrS21 ∘ Symmetry.gen 2) 7 = 7 := rfl
  have l1 : rrS21 1 = 1 := rfl
  have l2 : rrS21 2 = 1 := rfl
  have l3 : rrS21 3 = 3 := rfl
  have l7 : rrS21 7 = 7 := rfl
  have s1 : rrSw 1 = 1 := rfl
  conv_lhs at key => rw [eP']
  conv_rhs at key => rw [eP]
  simp only [map_add, map_mul, map_sub, rename_X, hfix, hsw, k1, k2, k3, k7, l1, l2, l3, l7] at key
  have hσ1 : ∀ k, rename rrSw (w2OddCoeff P k * X 1) = rename rrSw (w2OddCoeff P k) * X 1 :=
    fun k ↦ by rw [map_mul, rename_X, s1]
  have h0 : (X 1 - X 3) * ((w2A1 P' + w2A2 P' + rename rrSw (w2A1 P)) +
      (w2B1 P' + w2B2 P' + rename rrSw (w2B1 P)) * X 7) = 0 := by
    simp only [w2A1, w2A2, w2B1, w2B2, map_add, hσ1]
    linear_combination key
  have h1 := (mul_eq_zero.mp h0).resolve_left (X_sub_X_ne_zero (by decide))
  have v7 : ∀ {p : MvPolynomial (Fin 8) K}, p.vars ⊆ {0, 1, 4, 5, 6} → (7 : Fin 8) ∉ p.vars :=
    fun h e ↦ absurd (h e) (by decide)
  have vσ : ∀ {p : MvPolynomial (Fin 8) K}, p.vars ⊆ {0, 1, 4, 5, 6} →
      (rename rrSw p).vars ⊆ {0, 1, 4, 5, 6} := fun {p} hp u hu ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename rrSw p hu)
    exact dS v (hp hv)
  have hA1 : (w2A1 P).vars ⊆ {0, 1, 4, 5, 6} :=
    (pmv_even_lin (pmv_w2OddCoeff hMA 0) (pmv_w2OddCoeff hMA 1)).2
  have hB1 : (w2B1 P).vars ⊆ {0, 1, 4, 5, 6} :=
    (pmv_even_lin (pmv_w2OddCoeff hMA 2) (pmv_w2OddCoeff hMA 3)).2
  obtain ⟨e1, e2⟩ := linear_coeff_eq_zero_of_notMem_vars (u := 7)
    (v7 ((vars_add_subset _ _).trans (Finset.union_subset (vars_w2N3 P') (vσ hA1))))
    (v7 ((vars_add_subset _ _).trans (Finset.union_subset (vars_w2D3 P') (vσ hB1)))) h1
  exact ⟨by linear_combination e1, by linear_combination e2⟩

section Rigid

variable [Infinite K] {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
  (hvars : P.vars = Finset.univ) (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) (hW : MemW2 P)
include hirr hvars hMA hGA hW

/-- **Rigidity of `r₁`**, by reversal from the rigidity of `r₃`. -/
theorem w2_r1_rigid :
    w2Wr 4 (w2A1 P) (w2B1 P) = 0 ∧ w2Wr 5 (w2A1 P) (w2B1 P) = 0 ∧
      (w2Wr 6 (w2A1 P) (w2B1 P) = 0 → w2Wr 0 (w2A1 P) (w2B1 P) = 0) := by
  have hirr' := O2DirectPhase2.irreducible_rename_gen_two hirr
  have hvars' := O2DirectPhase2.vars_rename_gen_two hvars
  have hMA' := O2DirectPhase2.polyMA_rename_gen_two hMA
  have hGA' := (O2DirectPhase2.genericAgree_rename_gen_two hMA).mpr hGA
  have hW' := memW2_rename_gen_two hW
  obtain ⟨r5, r6, r40⟩ := w2_r3_rigid hirr' hvars' hMA' hGA' hW'
  obtain ⟨eN, eD⟩ := w2_pair1_rev hMA hW
  rw [eN, eD] at r5 r6 r40
  refine ⟨w2Wr_eq_zero_of_rename_sw (s := 4) r6, w2Wr_eq_zero_of_rename_sw (s := 5) r5,
    fun h6 ↦ w2Wr_eq_zero_of_rename_sw (s := 0) (r40 ?_)⟩
  rw [show (4 : Fin 8) = rrSw 6 from rfl, w2Wr_neg, w2Wr_rename_sw, h6, map_zero]

/-- **Root rigidity** of an irreducible, full-support, generically agreeing `P ∈ W₂`. -/
theorem w2RootRigid_of : W2RootRigid P :=
  ⟨w2_r1_rigid hirr hvars hMA hGA hW, w2_r2_rigid hirr hvars hMA hGA hW,
    w2_r3_rigid hirr hvars hMA hGA hW⟩

end Rigid

/-- **Theorem A** (`docs/conjectures/o2-direct-phase3.md` §5.2): over an infinite field, every
irreducible, full-support, multi-affine, generically agreeing `P ∈ W₂` has rigid diagonal roots. -/
theorem w2RootRigidity [Infinite K] : W2RootRigidity K :=
  fun _ hirr hMA hvars hGA hW ↦ w2RootRigid_of hirr hvars hMA hGA hW

/-- **`W₂` blow-up, Branches 1 and 2**, closed: Theorem A with Theorem B. -/
theorem w2NonCaseJClosure [Infinite K] : W2NonCaseJClosure K :=
  w2NonCaseJClosure_of_rootRigidity w2RootRigidity

end

end IntegrableSystems.CubeType.O2DirectPhase3
