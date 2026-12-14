/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceRank2_12
public import IntegrableSystems.Classification.O2DirectPhase3.FaceRank2_13
public import IntegrableSystems.Classification.O2DirectPhase2.Phase2Main

/-!
# O2 Direct-Proof Phase 3 — Unified `FaceRankLE2 P → O2TriRankLE2 P`

Combines `FaceRank2_13` (`Face13RankLE2 P → O2TriRankLE2 P`), `FaceRank2_12`
(`Face12RankLE2 P → O2TriRankLE2 P`), and the 1-line `Symmetry.gen 2` reduction
(`Face23RankLE2 P → Face12RankLE2 (rename (Symmetry.gen 2) P)`) into the unified theorem:

```lean
theorem o2TriRankLE2_of_faceRankLE2
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hF : FaceRankLE2 P) :
    O2TriRankLE2 P
```
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open MvPolynomial IntegrableSystems.CubeType.O2Direct IntegrableSystems.CubeType.O2DirectPhase2

section

variable {K : Type*} [Field K]

/-- **Unified Face-Rank-≤-2 Theorem**: every irreducible, full-support, multi-affine,
generically agreeing 3D cube rule `P` with `FaceRankLE2 P` (rank ≤ 2 across ANY of the three
opposite-face partitions `{0,1,2,4}|{3,5,6,7}`, `{0,1,3,5}|{2,4,6,7}`, `{0,2,3,6}|{1,4,5,7}`)
satisfies **`O2TriRankLE2 P`**! -/
theorem o2TriRankLE2_of_faceRankLE2 [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hF : FaceRankLE2 P) :
    O2TriRankLE2 P := by
  rcases hF with h12 | h23 | h13
  · exact o2TriRankLE2_of_face12RankLE2 hirr hMA hvars hGA h12
  pick_goal 2
  · exact o2TriRankLE2_of_face13RankLE2 hirr hMA hvars hGA h13
  · -- Conjugate by `Symmetry.gen 2` (`Face23RankLE2 P → Face12RankLE2 (rename (Symmetry.gen 2) P)`)!
    have hF12' : Face12RankLE2 (rename (Symmetry.gen 2) P) := face12RankLE2_of_face23RankLE2 h23
    have hirr' : Irreducible (rename (Symmetry.gen 2) P) := O2DirectPhase2.irreducible_rename_gen_two hirr
    have hMA' : PolyMA (rename (Symmetry.gen 2) P) := O2DirectPhase2.polyMA_rename_gen_two hMA
    have hvars' : (rename (Symmetry.gen 2) P).vars = Finset.univ := vars_rename_gen_two hvars
    have hGA' : GenericAgree (evalP (rename (Symmetry.gen 2) P)) :=
      (O2DirectPhase2.genericAgree_rename_gen_two hMA).mpr hGA
    have hTri' : O2TriRankLE2 (rename (Symmetry.gen 2) P) :=
      o2TriRankLE2_of_face12RankLE2 hirr' hMA' hvars' hGA' hF12'
    have hP_back : rename (Symmetry.gen 2) (rename (Symmetry.gen 2) P) = P := by
      rw [rename_rename]
      have hcomp : ((Symmetry.gen 2 : Equiv.Perm (Fin 8)) ∘ Symmetry.gen 2) = id := by
        funext i; fin_cases i <;> rfl
      rw [hcomp, rename_id]; rfl
    rw [← hP_back]
    exact o2TriRankLE2_rename_gen_two hTri'

end

end IntegrableSystems.CubeType.O2DirectPhase3
