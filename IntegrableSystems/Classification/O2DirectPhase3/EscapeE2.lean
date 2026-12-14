/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2Bilin
public import IntegrableSystems.Classification.O2DirectPhase3.FaceRank2

/-!
# O2 Direct-Proof Phase 3 — `EscapeE2`: reduction of the six `EscapeE2` cases to one open step

Proved here (kernel-checked, no `sorry`):

* For each of the three `EscapeE2` orbits, both halves of the escape (the given face and, by
  `EscapeE2Step1`, the opposite face) feed `exists_bilinear_rep_of_opp_dvd`, giving the bilinear
  representation `BilinData lo hi P` (`bilinData_orbit1`, `bilinData_orbit2`, `bilinData_orbit3`).
* The three `Symmetry.gen 2` orbit reductions, and the final assembly
  `o2TriRankLE2_of_escapeE2`, conditional on the named Prop `E2CocycleStep`.

**Open (named Prop `E2CocycleStep`).** The step from the bilinear representation
`K0·P = Σ M_ij(mid) N_i(lo) N_j(hi)` (with GA) to `FaceRankLE2 P ∨ O2TriRankLE2 P` is the
"PGL₂ cocycle" step (A1) of `scripts/cas/o2-direct-p3/check_e2_all4.py`. That script only prints
prose (its `[VERIFIED 100%]` line is a `print`, not a computation) and leaves the case
"`D_2/D_4` free of `X0, X1`" unresolved. It is not a proof, so the step is stated as a Prop.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2

noncomputable section

variable {K : Type*} [Field K]

/-- The bilinear representation delivered by `exists_bilinear_rep_of_opp_dvd` for the partition
`(lo, hi)` and some slope `nΦ / dΦ` (both nonzero). -/
def BilinData (lo hi : Fin 4 → Fin 8) (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ nΦ dΦ : MvPolynomial (Fin 4) K, nΦ ≠ 0 ∧ dΦ ≠ 0 ∧
    ∃ (N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K),
      (∀ j : Fin 4, N0.degreeOf j ≤ 1) ∧ (∀ j : Fin 4, D0.degreeOf j ≤ 1) ∧
      N0 ≠ 0 ∧ D0 ≠ 0 ∧
      pderiv 2 N0 * D0 - N0 * pderiv 2 D0 ≠ 0 ∧
      pderiv 3 N0 * D0 - N0 * pderiv 3 D0 ≠ 0 ∧
      dΦ * (pderiv 2 N0 * D0 - N0 * pderiv 2 D0) = nΦ * (pderiv 3 N0 * D0 - N0 * pderiv 3 D0) ∧
      K0 ≠ 0 ∧ aM * dM - bM * cM ≠ 0 ∧
      rename ![lo 0, lo 1, hi 0, hi 1] K0 * P =
        rename ![lo 0, lo 1, hi 0, hi 1] aM * rename lo N0 * rename hi N0 +
        rename ![lo 0, lo 1, hi 0, hi 1] bM * rename lo N0 * rename hi D0 +
        rename ![lo 0, lo 1, hi 0, hi 1] cM * rename lo D0 * rename hi N0 +
        rename ![lo 0, lo 1, hi 0, hi 1] dM * rename lo D0 * rename hi D0

/-- Orbit 2 partition (face `{0,1,2,4}` with the slope pair `(X1, X4)` in slots 2, 3). -/
def e2Lo2 : Fin 4 → Fin 8 := ![0, 2, 1, 4]
/-- Orbit 2 opposite partition (slope pair `(X5, X7)` in slots 2, 3). -/
def e2Hi2 : Fin 4 → Fin 8 := ![3, 6, 5, 7]

private theorem not_dvd_pderiv_seven {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ) :
    ¬ P ∣ pderiv 7 P := fun ⟨U, hU⟩ ↦ by
  have hP0 : P ≠ 0 := hirr.ne_zero
  have hsP : (7 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 7
  have hdegP : P.degreeOf 7 = 1 := degreeOf_eq_one_of_mem_vars hMA hsP
  have hdeg_dp : (pderiv 7 P).degreeOf 7 = 0 :=
    not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (notMem_vars_pderiv_of_deg_le_one (hMA 7)))
  by_cases hU0 : U = 0
  · rw [hU0, mul_zero] at hU
    have hP_split := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
    rw [hU, zero_mul, zero_add] at hP_split
    exact notMem_vars_evalVarZero 7 P (hP_split ▸ hsP)
  · have hd := congrArg (degreeOf 7) hU
    rw [degreeOf_mul_eq_add hP0 hU0, hdeg_dp, hdegP] at hd
    omega

/-- Both halves of an `EscapeE2` (as `lo`-side split-determinant slope equation and `hi`-side
divisibility) give the bilinear representation. -/
theorem bilinData_of_halves [CharZero K]
    (lo hi : Fin 4 → Fin 8)
    (hlo : Injective lo) (hhi : Injective hi) (hdisj : ∀ i j, lo i ≠ hi j)
    (hl2 : lo 2 ≠ 7) (hl3 : lo 3 ≠ 7)
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    {nΦ dΦ : MvPolynomial (Fin 4) K} (hd0 : dΦ ≠ 0)
    (heq : splitDet P (lo 2) * rename lo dΦ = splitDet P (lo 3) * rename lo nΦ)
    (hHi : P ∣ (pderiv (hi 2) P * rename hi dΦ - pderiv (hi 3) P * rename hi nΦ)) :
    BilinData lo hi P := by
  have hn0 : nΦ ≠ 0 := by
    intro hn
    rw [hn, map_zero, mul_zero] at heq
    have hd' : rename lo dΦ ≠ 0 := fun h ↦
      hd0 ((rename_injective lo hlo) (h.trans (map_zero _).symm))
    exact splitDet_ne_zero_of_irrFull hirr hMA hvars hl2 ((mul_eq_zero.mp heq).resolve_right hd')
  have hLo : P ∣ (pderiv (lo 2) P * rename lo dΦ - pderiv (lo 3) P * rename lo nΦ) := by
    rw [splitDet_eq_pderiv_mul hMA hl2, splitDet_eq_pderiv_mul hMA hl3] at heq
    have hdvd : P ∣ pderiv 7 P *
        (pderiv (lo 2) P * rename lo dΦ - pderiv (lo 3) P * rename lo nΦ) :=
      ⟨pderiv (lo 2) (pderiv 7 P) * rename lo dΦ - pderiv (lo 3) (pderiv 7 P) * rename lo nΦ, by
        linear_combination heq⟩
    exact (hirr.prime.dvd_or_dvd hdvd).resolve_left (not_dvd_pderiv_seven hirr hMA hvars)
  exact ⟨nΦ, dΦ, hn0, hd0,
    exists_bilinear_rep_of_opp_dvd lo hi hlo hhi hdisj hirr hMA hvars hn0 hd0 hLo hHi⟩

/-! ## The three orbits -/

theorem bilinData_orbit1 [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (h : EscapeE2_12_24 P) :
    BilinData face12LoMap face12HiMap P := by
  obtain ⟨nΦ, dΦ, hd0, heq⟩ := h
  have hHi := escapeE2_12_24_opp_dvd hirr hMA hvars hGA hd0 heq
  exact bilinData_of_halves face12LoMap face12HiMap (by decide) (by decide) (by decide)
    (by decide) (by decide) hirr hMA hvars hd0 heq hHi

theorem bilinData_orbit3 [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (h : EscapeE2_13_35 P) :
    BilinData face13LoMap face13HiMap P := by
  obtain ⟨nΦ, dΦ, hd0, heq⟩ := h
  have hHi := escapeE2_13_35_opp_dvd hirr hMA hvars hGA hd0 heq
  exact bilinData_of_halves face13LoMap face13HiMap (by decide) (by decide) (by decide)
    (by decide) (by decide) hirr hMA hvars hd0 heq hHi

theorem bilinData_orbit2 [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (h : EscapeE2_12_14 P) :
    BilinData e2Lo2 e2Hi2 P := by
  obtain ⟨nΦ, dΦ, hd0, heq⟩ := h
  have hHi := escapeE2_12_14_opp_dvd hirr hMA hvars hGA hd0 heq
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  have hlo : ∀ Q : MvPolynomial (Fin 4) K, rename e2Lo2 (rename σ Q) = rename face12LoMap Q := by
    intro Q; rw [rename_rename]
    have : e2Lo2 ∘ σ = face12LoMap := by funext j; fin_cases j <;> decide
    rw [this]
  have hhi : ∀ Q : MvPolynomial (Fin 4) K, rename e2Hi2 (rename σ Q) = rename face12HiMap Q := by
    intro Q; rw [rename_rename]
    have : e2Hi2 ∘ σ = face12HiMap := by funext j; fin_cases j <;> decide
    rw [this]
  have hσ0 : ∀ Q : MvPolynomial (Fin 4) K, rename σ Q ≠ 0 → Q ≠ 0 := fun Q h hQ ↦
    h (by rw [hQ, map_zero])
  refine bilinData_of_halves e2Lo2 e2Hi2 (by decide) (by decide) (by decide)
    (by decide) (by decide) hirr hMA hvars (nΦ := rename σ nΦ) (dΦ := rename σ dΦ) ?_ ?_ ?_
  · intro h0
    apply hd0
    have := congrArg (rename σ) h0
    rwa [rename_rename, show (σ ∘ σ) = id by funext j; fin_cases j <;> decide, rename_id,
      map_zero] at this
  · rw [hlo, hlo]; exact heq
  · rw [hhi, hhi]; exact hHi

/-! ## The open step and the assembly -/

/-- **Open step (A1).** From the bilinear representation of an irreducible full-support GA rule
for one of the three `EscapeE2` orbit partitions, `P` has face rank `≤ 2` across a face
partition, or already satisfies `O2TriRankLE2`.  Not proved: the blueprint
`scripts/cas/o2-direct-p3/check_e2_all4.py` is prose only. -/
def E2CocycleStep (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] : Prop :=
  ∀ {P : MvPolynomial (Fin 8) K}, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) →
    (BilinData face12LoMap face12HiMap P ∨ BilinData e2Lo2 e2Hi2 P ∨
      BilinData face13LoMap face13HiMap P) →
    FaceRankLE2 P ∨ O2TriRankLE2 P

/-- The three orbit representatives (`12_24`, `12_14`, `13_35`) give `O2TriRankLE2`,
given the open step. -/
theorem o2TriRankLE2_of_escapeE2_orbits [IsAlgClosed K] [CharZero K] (hStep : E2CocycleStep K)
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (h : EscapeE2_12_24 P ∨ EscapeE2_12_14 P ∨ EscapeE2_13_35 P) : O2TriRankLE2 P := by
  have hB : BilinData face12LoMap face12HiMap P ∨ BilinData e2Lo2 e2Hi2 P ∨
      BilinData face13LoMap face13HiMap P := by
    rcases h with h | h | h
    · exact Or.inl (bilinData_orbit1 hirr hMA hvars hGA h)
    · exact Or.inr (Or.inl (bilinData_orbit2 hirr hMA hvars hGA h))
    · exact Or.inr (Or.inr (bilinData_orbit3 hirr hMA hvars hGA h))
  rcases hStep hirr hMA hvars hGA hB with hF | hT
  · exact o2TriRankLE2_of_faceRankLE2 hirr hMA hvars hGA hF
  · exact hT

/-- **`EscapeE2 P → O2TriRankLE2 P`** across all six faces, conditional on the open step
`E2CocycleStep`. -/
theorem o2TriRankLE2_of_escapeE2 [IsAlgClosed K] [CharZero K] (hStep : E2CocycleStep K)
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hE : EscapeE2 P) : O2TriRankLE2 P := by
  have hback : ∀ Q : MvPolynomial (Fin 8) K,
      rename (Symmetry.gen 2) (rename (Symmetry.gen 2) Q) = Q := fun Q ↦ by
    rw [rename_rename]
    have hcomp : ((Symmetry.gen 2 : Equiv.Perm (Fin 8)) ∘ Symmetry.gen 2) = id := by
      funext i; fin_cases i <;> rfl
    rw [hcomp, rename_id]; rfl
  have hirr' : Irreducible (rename (Symmetry.gen 2) P) := irreducible_rename_gen_two hirr
  have hMA' : PolyMA (rename (Symmetry.gen 2) P) := polyMA_rename_gen_two hMA
  have hvars' : (rename (Symmetry.gen 2) P).vars = Finset.univ := vars_rename_gen_two hvars
  have hGA' : GenericAgree (evalP (rename (Symmetry.gen 2) P)) :=
    (O2DirectPhase2.genericAgree_rename_gen_two hMA).mpr hGA
  have hflip : (EscapeE2_12_24 (rename (Symmetry.gen 2) P) ∨
      EscapeE2_12_14 (rename (Symmetry.gen 2) P) ∨
      EscapeE2_13_35 (rename (Symmetry.gen 2) P)) → O2TriRankLE2 P := fun h ↦ by
    have := o2TriRankLE2_of_escapeE2_orbits hStep hirr' hMA' hvars' hGA' h
    have h2 := o2TriRankLE2_rename_gen_two this
    rwa [hback] at h2
  rcases hE with h | h | h | h | h | h
  · exact o2TriRankLE2_of_escapeE2_orbits hStep hirr hMA hvars hGA (Or.inl h)
  · exact hflip (Or.inl (escapeE2_12_24_of_23_26 h))
  · exact o2TriRankLE2_of_escapeE2_orbits hStep hirr hMA hvars hGA (Or.inr (Or.inl h))
  · exact hflip (Or.inr (Or.inl (escapeE2_12_14_of_23_36 h)))
  · exact o2TriRankLE2_of_escapeE2_orbits hStep hirr hMA hvars hGA (Or.inr (Or.inr h))
  · exact hflip (Or.inr (Or.inr (escapeE2_13_35_of_13_15 h)))

end

end IntegrableSystems.CubeType.O2DirectPhase3
