/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBFactorAlg

/-!
# O2 Direct-Proof Phase 3 — `BranchBFactor`: `BranchBDiagFactorProp` split into two exact Props

Lane P13 (`docs/conjectures/o2-branchB-diag-type-factors.md`). `BranchBDiagFactorProp K` (module
`BranchBSplit`: in the Branch B setting, a factor of `D₄, D₅, D₆` with at least two slots gives a
diagonal factor) is **not proved**. It is split by the type of the factor:

* `DiagTypeTripleProp K` (**paper proof**, Theorem 1 (a), (b) of the note; round
  `o2-branchB-diag-type-factors-20261129`; no escape and no face-support hypothesis): for an
  irreducible, full-support, multi-affine, generically agreeing `P` and an irreducible template `η`
  that involves both diagonal variables and has one of the six diagonal types
  (`η(X₀,X₁,X₂) ∣ D₄`, `η(X₀,X₁,X₃) ∣ D₅`, `η(X₀,X₂,X₃) ∣ D₆`, `η(X₃,X₅,X₆) ∣ D₄`, `η(X₂,X₄,X₆) ∣ D₅`,
  `η(X₁,X₄,X₅) ∣ D₆`), the placement `η(X₀,X₁,X₂)` divides `D₄` and the three placements
  `η(X₀,X₁,X₂)`, `η(X₀,X₁,X₃)`, `η(X₀,X₂,X₃)` divide `D₅`. Not a theorem of the library.
* `BranchBFaceTypeProp K` (**open**): in the Branch B setting, an irreducible factor of `D_j` with at
  least two slots whose support lies in one of the two faces through `0` that contain the private
  direction (`fFaces j`; type F, including the edge types) gives a diagonal-type factor.

Kernel-checked in this module:

* `diagFactor_of_diagTypeFactor`: `DiagTypeTripleProp K` turns a diagonal-type factor into a
  diagonal factor (through the degree count `diagFactor_of_tripleDvd`);
* `diagTypeFactor_or_faceType`: an irreducible factor of a face-supported `D_j` is of a diagonal
  type or is supported on a face of `fFaces j`;
* **`branchBDiagFactor_of_parts : DiagTypeTripleProp K → BranchBFaceTypeProp K →
  BranchBDiagFactorProp K`**, and `branchBProp_of_factorParts` (Branch B from six parts).

So the three-slot factors of type C and Π and the two-slot factors on a C or Π diagonal that are not
Möbius graphs are excluded by `DiagTypeTripleProp K` alone; what remains open is type F.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. The two exact named Props -/

/-- **Exact obligation (diagonal types): transfer and rigidity for an arbitrary template.** A
template of one of the six diagonal types gives `η(X₀,X₁,X₂) ∣ D₄` and the three placements
`η(X₀,X₁,X₂)`, `η(X₀,X₁,X₃)`, `η(X₀,X₂,X₃)` in `D₅`. Paper proof: Theorem 1 (a), (b) of
`docs/conjectures/o2-branchB-diag-type-factors.md` (characteristic 0; no escape hypothesis). Not a
theorem of the library. -/
def DiagTypeTripleProp (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Fin 8) K, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) → ∀ η : MvPolynomial (Fin 3) K, Irreducible η →
      (1 : Fin 3) ∈ η.vars → (2 : Fin 3) ∈ η.vars → DiagType P η →
      rename tC4 η ∣ splitDet P 4 ∧ rename tC4 η ∣ splitDet P 5 ∧ rename tC5 η ∣ splitDet P 5 ∧
        rename tC6 η ∣ splitDet P 5

/-- The two faces through `0` that contain the private direction of `D_j` (type F): the admissible
slot sets of `faceSets j` other than the common set `C_j` and the private set `Π_j`. -/
def fFaces : Fin 8 → Finset (Finset (Fin 8))
  | 4 => {{0, 1, 3, 5}, {0, 2, 3, 6}}
  | 5 => {{0, 1, 2, 4}, {0, 2, 3, 6}}
  | 6 => {{0, 1, 2, 4}, {0, 1, 3, 5}}
  | _ => ∅

/-- **Exact open obligation (type F).** In the Branch B setting, an irreducible factor of `D_j`
(`j = 4, 5, 6`) with at least two slots that is supported on a face of `fFaces j` gives a
diagonal-type factor. Open mathematics (the note, §6): it contains the four-slot factors, the
three-slot factors on these faces, the F diagonals and all edge types. -/
def BranchBFaceTypeProp (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Fin 8) K, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) → ¬ EscapeE2 P → NoE3Factor P → NoE3All P →
    FaceSupportedSplitDets P → ∀ j ∈ ({4, 5, 6} : Finset (Fin 8)),
      ∀ h : MvPolynomial (Fin 8) K, Irreducible h → h ∣ splitDet P j → 2 ≤ h.vars.card →
        (∃ S ∈ fFaces j, h.vars ⊆ S) → DiagTypeFactor P

/-! ## §2. A diagonal-type factor gives a diagonal factor -/

/-- Under `DiagTypeTripleProp K`, a diagonal-type factor of an irreducible, full-support,
multi-affine, generically agreeing rule gives a diagonal factor: the template is the graph of an
invertible Möbius map on the slots `(1, 2)` and divides `D₄`. -/
theorem diagFactor_of_diagTypeFactor (hT : DiagTypeTripleProp K) {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (h : DiagTypeFactor P) : DiagFactor P := by
  obtain ⟨η, hη, h1, h2, hD⟩ := h
  obtain ⟨h4, h5a, h5b, h5c⟩ := hT P hirr hMA hvars hGA η hη h1 h2 hD
  exact diagFactor_of_tripleDvd hirr hMA hvars hη h1 h2 h4 h5a h5b h5c

/-! ## §3. The case split of the face-supported supports -/

private theorem isUnit_of_isUnit_rename {t : Fin 3 → Fin 8} (ht : Injective t)
    {a : MvPolynomial (Fin 3) K} (h : IsUnit (rename t a)) : IsUnit a := by
  have := h.map (killCompl (R := K) ht)
  rwa [killCompl_rename_app] at this

/-- A polynomial whose variables lie in the image of an injective placement `t` and contain both
diagonal slots `t 1`, `t 2` is the placement of a template. -/
private theorem template_of_vars_subset {t : Fin 3 → Fin 8} (ht : Injective t)
    {h : MvPolynomial (Fin 8) K} (hirr : Irreducible h)
    (hs : ∀ x ∈ h.vars, x = t 0 ∨ x = t 1 ∨ x = t 2) (h1 : t 1 ∈ h.vars) (h2 : t 2 ∈ h.vars) :
    ∃ η : MvPolynomial (Fin 3) K, Irreducible η ∧ (1 : Fin 3) ∈ η.vars ∧ (2 : Fin 3) ∈ η.vars ∧
      rename t η = h := by
  classical
  obtain ⟨η, hη⟩ := exists_rename_eq_of_vars_subset_range h t ht (fun x hx ↦ by
    rcases hs x (Finset.mem_coe.mp hx) with rfl | rfl | rfl <;> exact Set.mem_range_self _)
  have hv : h.vars = η.vars.image t := by rw [← hη]; exact FaceLemmaAux.vars_rename_inj ht η
  refine ⟨η, ⟨fun hu ↦ hirr.not_isUnit (hη ▸ hu.map (rename t)), fun a b hab ↦ ?_⟩, ?_, ?_, hη⟩
  · have hfac : h = rename t a * rename t b := by rw [← hη, hab, map_mul]
    rcases hirr.isUnit_or_isUnit hfac with hu | hu
    · exact Or.inl (isUnit_of_isUnit_rename ht hu)
    · exact Or.inr (isUnit_of_isUnit_rename ht hu)
  · rw [hv] at h1
    obtain ⟨i, hi, hti⟩ := Finset.mem_image.mp h1
    exact ht hti ▸ hi
  · rw [hv] at h2
    obtain ⟨i, hi, hti⟩ := Finset.mem_image.mp h2
    exact ht hti ▸ hi

private theorem split_aux {P : MvPolynomial (Fin 8) K} {t : Fin 3 → Fin 8} (ht : Injective t)
    {h : MvPolynomial (Fin 8) K} (hirr : Irreducible h)
    (hsub : ∀ x ∈ h.vars, x = t 0 ∨ x = t 1 ∨ x = t 2)
    (hdiag : ∀ η : MvPolynomial (Fin 3) K, rename t η = h → DiagType P η)
    {F₁ F₂ : Finset (Fin 8)} (hF₁ : t 0 ∈ F₁ ∧ t 2 ∈ F₁) (hF₂ : t 0 ∈ F₂ ∧ t 1 ∈ F₂) :
    DiagTypeFactor P ∨ h.vars ⊆ F₁ ∨ h.vars ⊆ F₂ := by
  by_cases h1 : t 1 ∈ h.vars
  · by_cases h2 : t 2 ∈ h.vars
    · obtain ⟨η, hη, e1, e2, hr⟩ := template_of_vars_subset ht hirr hsub h1 h2
      exact Or.inl ⟨η, hη, e1, e2, hdiag η hr⟩
    · refine Or.inr (Or.inr fun x hx ↦ ?_)
      rcases hsub x hx with rfl | rfl | rfl
      · exact hF₂.1
      · exact hF₂.2
      · exact absurd hx h2
  · refine Or.inr (Or.inl fun x hx ↦ ?_)
    rcases hsub x hx with rfl | rfl | rfl
    · exact hF₁.1
    · exact absurd hx h1
    · exact hF₁.2

/-- **Case split of the face-supported supports.** An irreducible factor of a face-supported split
determinant `D_j` (`j = 4, 5, 6`) either is of a diagonal type (its support lies in `C_j` or `Π_j` and
contains both diagonal slots), or is supported on one of the two faces of `fFaces j`. -/
theorem diagTypeFactor_or_faceType {P : MvPolynomial (Fin 8) K} (hFS : FaceSupportedSplitDets P)
    {j : Fin 8} (hj : j ∈ ({4, 5, 6} : Finset (Fin 8))) {h : MvPolynomial (Fin 8) K}
    (hirr : Irreducible h) (hd : h ∣ splitDet P j) :
    DiagTypeFactor P ∨ ∃ S ∈ fFaces j, h.vars ⊆ S := by
  obtain ⟨S, hS, hsub⟩ := hFS j hj h hirr hd
  have hj' : j = 4 ∨ j = 5 ∨ j = 6 := by simpa using hj
  rcases hj' with rfl | rfl | rfl
  · have hS' : S = {0, 1, 2} ∨ S = {3, 5, 6} ∨ S = {0, 1, 3, 5} ∨ S = {0, 2, 3, 6} := by
      simpa [faceSets] using hS
    rcases hS' with rfl | rfl | rfl | rfl
    · rcases split_aux (P := P) (F₁ := {0, 2, 3, 6}) (F₂ := {0, 1, 3, 5}) tC4_injective hirr
        (fun x hx ↦ by simpa [tC4] using hsub hx) (fun η hr ↦ Or.inl (hr ▸ hd))
        (by decide) (by decide) with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨_, by simp [fFaces], h'⟩
      · exact Or.inr ⟨_, by simp [fFaces], h'⟩
    · rcases split_aux (P := P) (F₁ := {0, 2, 3, 6}) (F₂ := {0, 1, 3, 5}) tP4_injective hirr
        (fun x hx ↦ by simpa [tP4] using hsub hx)
        (fun η hr ↦ Or.inr (Or.inr (Or.inr (Or.inl (hr ▸ hd)))))
        (by decide) (by decide) with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨_, by simp [fFaces], h'⟩
      · exact Or.inr ⟨_, by simp [fFaces], h'⟩
    · exact Or.inr ⟨_, by simp [fFaces], hsub⟩
    · exact Or.inr ⟨_, by simp [fFaces], hsub⟩
  · have hS' : S = {0, 1, 3} ∨ S = {2, 4, 6} ∨ S = {0, 1, 2, 4} ∨ S = {0, 2, 3, 6} := by
      simpa [faceSets] using hS
    rcases hS' with rfl | rfl | rfl | rfl
    · rcases split_aux (P := P) (F₁ := {0, 2, 3, 6}) (F₂ := {0, 1, 2, 4}) tC5_injective hirr
        (fun x hx ↦ by simpa [tC5] using hsub hx) (fun η hr ↦ Or.inr (Or.inl (hr ▸ hd)))
        (by decide) (by decide) with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨_, by simp [fFaces], h'⟩
      · exact Or.inr ⟨_, by simp [fFaces], h'⟩
    · rcases split_aux (P := P) (F₁ := {0, 2, 3, 6}) (F₂ := {0, 1, 2, 4}) tP5_injective hirr
        (fun x hx ↦ by simpa [tP5] using hsub hx)
        (fun η hr ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hr ▸ hd))))))
        (by decide) (by decide) with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨_, by simp [fFaces], h'⟩
      · exact Or.inr ⟨_, by simp [fFaces], h'⟩
    · exact Or.inr ⟨_, by simp [fFaces], hsub⟩
    · exact Or.inr ⟨_, by simp [fFaces], hsub⟩
  · have hS' : S = {0, 2, 3} ∨ S = {1, 4, 5} ∨ S = {0, 1, 2, 4} ∨ S = {0, 1, 3, 5} := by
      simpa [faceSets] using hS
    rcases hS' with rfl | rfl | rfl | rfl
    · rcases split_aux (P := P) (F₁ := {0, 1, 3, 5}) (F₂ := {0, 1, 2, 4}) tC6_injective hirr
        (fun x hx ↦ by simpa [tC6] using hsub hx)
        (fun η hr ↦ Or.inr (Or.inr (Or.inl (hr ▸ hd))))
        (by decide) (by decide) with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨_, by simp [fFaces], h'⟩
      · exact Or.inr ⟨_, by simp [fFaces], h'⟩
    · rcases split_aux (P := P) (F₁ := {0, 1, 3, 5}) (F₂ := {0, 1, 2, 4}) tP6_injective hirr
        (fun x hx ↦ by simpa [tP6] using hsub hx)
        (fun η hr ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hr ▸ hd))))))
        (by decide) (by decide) with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨_, by simp [fFaces], h'⟩
      · exact Or.inr ⟨_, by simp [fFaces], h'⟩
    · exact Or.inr ⟨_, by simp [fFaces], hsub⟩
    · exact Or.inr ⟨_, by simp [fFaces], hsub⟩

/-! ## §4. The assembly -/

/-- **`BranchBDiagFactorProp` from its two parts**: the diagonal types (`DiagTypeTripleProp K`, paper
proof) and the type F (`BranchBFaceTypeProp K`, open). -/
theorem branchBDiagFactor_of_parts (hT : DiagTypeTripleProp K) (hF : BranchBFaceTypeProp K) :
    BranchBDiagFactorProp K := fun P hirr hMA hvars hGA hE2 hE3 hE3' hFS hO ↦ by
  have hDT : DiagTypeFactor P := by
    unfold OneSlotSplitDets at hO
    push Not at hO
    obtain ⟨j, hj, h, hh, hd, hc⟩ := hO
    rcases diagTypeFactor_or_faceType hFS hj hh hd with h' | h'
    · exact h'
    · exact hF P hirr hMA hvars hGA hE2 hE3 hE3' hFS j hj h hh hd (by omega) h'
  exact diagFactor_of_diagTypeFactor hT hirr hMA hvars hGA hDT

/-- **Branch B from six parts**: `branchBProp_of_parts` with `BranchBDiagFactorProp K` replaced by
its two parts. `BranchBOneSlotProp K` and `BranchBFaceTypeProp K` are open mathematics; the other
four have paper proofs (or follow from pure algebra) and are not theorems of the library here. -/
theorem branchBProp_of_factorParts [Infinite K] (h2 : (2 : K) ≠ 0) (h1 : BranchBOneSlotProp K)
    (hT : DiagTypeTripleProp K) (hF : BranchBFaceTypeProp K)
    (hTr : DiagTripleOfDiagFactorProp K) (hR : BranchBDiagRootsProp K)
    (hC : BranchBDiagClosedProp K) : BranchBProp K :=
  branchBProp_of_parts h2 h1 (branchBDiagFactor_of_parts hT hF) hTr hR hC

end

end IntegrableSystems.CubeType.O2DirectPhase3
