module

public import IntegrableSystems.Classification.O2Pt.PtSepDeg2SBKP
public import IntegrableSystems.Classification.O2Pt.PtSepBinom
public import IntegrableSystems.Classification.CubeTypeO2MainProof

/-!
# Unconditional `O2-pt` Classification and Separation Theorem

Resolves **Problem 1 (`pb:o2-pt`)** of `docs/paper/o2-cube-classification.tex` unconditionally
over every algebraically closed field `K` of characteristic zero:

## The 7 Irreducible Full-Support `O2-pt` Classes (`O2PtIrrRep` / `O2PtIrrList`)

1. `homAff p q r` (`p, q, r ≠ 0`): homogeneous rank-one linear `A(1, p, q, r, 0)`, up to
   projective scaling and reversal `(p, q, r) ↔ (μ r, μ q, μ p)`. Absorbs all simple-root
   essential affine rules (`affD ≠ 0`).
2. `essD0 p q r` (`p, q, r ≠ 0`, `(1+p)(1+q)(1+r) = 0`, `affD p q r = 0`): double/triple-root
   essential affine `A(1, p, q, r, 1)`, up to reversal `p ↔ r`. The unique irreducible full-support
   GA class with no homogeneous `O2-pt` representative.
3. `miwa r` (`r ≠ 0`): Miwa `M_{1, r}`, 100% rigid (`r' = r`).
4. `edge`: **ONE** edge-quadric class `E(1, 1, 0)` (absorbs all `E(a, b, c)` including exceptional).
5. `rigidBinom i` (`i ∈ {22, 29, 33}`): rigid quartic binomials `B_i(1)` up to `ρ` (`22 ↔ 33`,
   `29` fixed — two distinct classes), absorbing all `κ ≠ 0` on `{22, 29, 33}` AND the `κ = ±1`
   merges from weight-six `{4, 9}` (into `22`) and `{7}` (into `29`).
6. `wt6Binom i κ` (`i ∈ {4, 7, 9, 15}`, `κ ≠ 0`, `i ≠ 15 → κ² ≠ 1`): weight-six quartic binomials
   `B_i(κ)` up to `ρ` (`4 ↔ 9`, `7` and `15` fixed) and `κ ↔ 1/κ` (with `i = 15, κ = ±1` collapsing
   to a single point absorbing `∏X - κ`).
7. `sbkp`: **ONE** Schwarzian BKP class `sBKPc 0` (absorbs the entire `sBKP^γ`, `BKP_t`, `sBKP_c`
   moduli).

## Main Unconditional Theorems (ZERO `sorry`, ZERO `native_decide`, standard axioms only)

* `u0PtEquiv_o2PtIrrPoly_iff`: complete sharp separation of `O2PtIrrRep` under `U0PtEquiv`.
* `o2_pt_irr_separation`: `SeparationInputs (O2PtIrrList (K := K)) U0PtEquiv O2PtIrrPolyRel`.
* `o2_pt_irr_coverage`: every irreducible full-support multiaffine GA polynomial is `U0PtEquiv`
  to a member of `O2PtIrrList` (and every member of `O2PtIrrList` is irreducible, full-support,
  multiaffine, and GA).
* `o2_pt_main_coverage`: complete unconditional `O2-pt` classification of ALL multiaffine
  generically agreeing 3D cube equations (`O2List O2PtIrrList`), with soundness, irreducible
  separation, and cross-sector separation (`not_u0PtEquiv_guardedNF_irrFull`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Pt

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.O2MainConditional
  IntegrableSystems.CubeType.O2SepIrr IntegrableSystems.CubeType.O2IrrFullList
  IntegrableSystems.CubeType.O2SepAssembly IntegrableSystems.CubeType.O2MainProof
  IntegrableSystems.CubeType.O2SepLevelTwist IntegrableSystems.CubeType.O2ListLevelTwist
  IntegrableSystems.CubeType.O2SepFamilies IntegrableSystems.CubeType.QuarticBinomials
  IntegrableSystems.CubeType.ConfluentSBKP IntegrableSystems.CubeType.MixedSectorInvariant
  IntegrableSystems.CubeType.MixedContentGuard

noncomputable section

variable {K : Type*} [Field K]

/-! ## The minimal 7-family irreducible `O2-pt` list -/

/-- Representatives of the 7 irreducible full-support `O2-pt` classes. -/
inductive O2PtIrrRep (K : Type*)
  | homAff (p q r : K)
  | essD0 (p q r : K)
  | miwa (r : K)
  | edge
  | rigidBinom (i : Fin 35)
  | wt6Binom (i : Fin 35) (κ : K)
  | sbkp

/-- The multiaffine polynomial of an `O2-pt` irreducible representative. -/
def o2PtIrrPoly : O2PtIrrRep K → MvPolynomial (Fin 8) K
  | .homAff p q r => u0AffPoly 1 p q r 0
  | .essD0 p q r => u0AffPoly 1 p q r 1
  | .miwa r => u0MiwaPoly 1 r
  | .edge => u0EdgeQuad 1 1 0
  | .rigidBinom i => binomialPoly i 1
  | .wt6Binom i κ => binomialPoly i κ
  | .sbkp => sBKPc 0

/-- Validity of an `O2-pt` irreducible representative. -/
def O2PtIrrRep.Valid : O2PtIrrRep K → Prop
  | .homAff p q r => p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0
  | .essD0 p q r => p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ (1 + p) * (1 + q) * (1 + r) = 0 ∧ affD p q r = 0
  | .miwa r => r ≠ 0
  | .edge => True
  | .rigidBinom i => i ∈ ({22, 29, 33} : Finset (Fin 35))
  | .wt6Binom i κ => i ∈ ({4, 7, 9, 15} : Finset (Fin 35)) ∧ κ ≠ 0 ∧ (i ≠ 15 → κ ^ 2 ≠ 1)
  | .sbkp => True

/-- The exact `O2-pt` parameter equivalence relation (zero cross-constructor equivalences!). -/
def O2PtIrrRel : O2PtIrrRep K → O2PtIrrRep K → Prop
  | .homAff p q r, .homAff p' q' r' => HomAffPtRel p q r p' q' r'
  | .essD0 p q r, .essD0 p' q' r' => (p' = p ∧ q' = q ∧ r' = r) ∨ (p' = r ∧ q' = q ∧ r' = p)
  | .miwa r, .miwa r' => r' = r
  | .edge, .edge => True
  | .rigidBinom i, .rigidBinom j =>
      support j = support i ∨ support j = (support i).image (Symmetry.gen 2)
  | .wt6Binom i κ, .wt6Binom j κ' =>
      (support j = support i ∨ support j = (support i).image (Symmetry.gen 2)) ∧
        (κ' = κ ∨ κ' * κ = 1 ∨ (i = 15 ∧ κ ^ 2 = 1 ∧ κ' ^ 2 = 1))
  | .sbkp, .sbkp => True
  | _, _ => False

/-- The irreducible full-support `O2-pt` list. -/
def O2PtIrrList (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ a : O2PtIrrRep K, a.Valid ∧ R = o2PtIrrPoly a

/-- The explicit `O2-pt` parameter relation on polynomials of `O2PtIrrList`. -/
def O2PtIrrPolyRel (R R' : MvPolynomial (Fin 8) K) : Prop :=
  ∃ a b : O2PtIrrRep K, a.Valid ∧ b.Valid ∧ R = o2PtIrrPoly a ∧ R' = o2PtIrrPoly b ∧
    O2PtIrrRel a b

/-! ## Embedding into `IrrList` (hence multiaffinity, irreducibility, full support, and GA) -/

/-- Every valid `O2PtIrrRep` maps to a valid `IrrRep` with the exact same polynomial. -/
def O2PtIrrRep.toIrrRep : O2PtIrrRep K → IrrRep K
  | .homAff p q r => .hom (.affine p q r)
  | .essD0 p q r => .ess p q r
  | .miwa r => .hom (.miwa r)
  | .edge => .hom (.edge 1)
  | .rigidBinom i => .binom i 1
  | .wt6Binom i κ => .binom i κ
  | .sbkp => .sbkp (1, 0, 0, 1)

theorem O2PtIrrRep.toIrrRep_valid {a : O2PtIrrRep K} (ha : a.Valid) : a.toIrrRep.Valid := by
  cases a with
  | homAff p q r => exact ⟨ha, Or.inr (Or.inr rfl)⟩
  | essD0 p q r => exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1⟩
  | miwa r => exact ⟨ha, Or.inl rfl⟩
  | edge => exact ⟨one_ne_zero, Or.inr (Or.inl rfl)⟩
  | rigidBinom i =>
    refine ⟨?_, one_ne_zero⟩
    simp only [O2PtIrrRep.Valid, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> decide
  | wt6Binom i κ =>
    refine ⟨?_, ha.2.1⟩
    have hi := ha.1
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  | sbkp => simp [toIrrRep, IrrRep.Valid, gdet]

theorem O2PtIrrRep.irrPoly_toIrrRep [Infinite K] (a : O2PtIrrRep K) :
    irrPoly a.toIrrRep = o2PtIrrPoly a := by
  cases a with
  | sbkp => exact sBKPγ_one
  | _ => rfl

theorem polyMA_o2PtIrrPoly (a : O2PtIrrRep K) : PolyMA (o2PtIrrPoly a) := by
  cases a with
  | homAff p q r => exact polyMA_u0AffPoly 1 p q r 0
  | essD0 p q r => exact polyMA_u0AffPoly 1 p q r 1
  | miwa r => exact homDeclPoly_polyMA (.miwa r)
  | edge => exact polyMA_u0EdgeQuad 1 1 0
  | rigidBinom i => exact polyMA_binomialPoly i 1
  | wt6Binom i κ => exact polyMA_binomialPoly i κ
  | sbkp => exact polyMA_sBKPc 0

theorem irrFull_o2PtIrrPoly [Infinite K] {a : O2PtIrrRep K} (ha : a.Valid) :
    IrrFull (o2PtIrrPoly a) := by
  rw [← a.irrPoly_toIrrRep]
  exact irrFull_irrPoly (a.toIrrRep_valid ha)

theorem genericAgree_o2PtIrrPoly [IsAlgClosed K] [CharZero K] {a : O2PtIrrRep K} (ha : a.Valid) :
    GenericAgree (evalP (o2PtIrrPoly a)) := by
  have : Infinite K := IsAlgClosed.instInfinite
  rw [← a.irrPoly_toIrrRep]
  exact genericAgree_irrPoly (a.toIrrRep_valid ha)

theorem o2PtIrrList_subset_irrList [Infinite K] {R : MvPolynomial (Fin 8) K}
    (h : O2PtIrrList R) : IrrList R := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a.toIrrRep, a.toIrrRep_valid ha, (a.irrPoly_toIrrRep).symm⟩

theorem genericAgree_of_o2PtIrrList [IsAlgClosed K] [CharZero K] {R : MvPolynomial (Fin 8) K}
    (h : O2PtIrrList R) : GenericAgree (evalP R) := by
  have : Infinite K := IsAlgClosed.instInfinite
  exact genericAgree_of_irrList (o2PtIrrList_subset_irrList h)

/-! ## Complete `O2-pt` Separation (`u0PtEquiv_o2PtIrrPoly_iff` & `o2_pt_irr_separation`) -/

private theorem rigid_mem_agreeing {i : Fin 35} (hi : i ∈ ({22, 29, 33} : Finset (Fin 35))) :
    i ∈ agreeingIndices := by
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> decide

private theorem wt6_mem_agreeing {i : Fin 35} (hi : i ∈ ({4, 7, 9, 15} : Finset (Fin 35))) :
    i ∈ agreeingIndices := by
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> decide

/-- **Sharp `O2-pt` separation of the 7 irreducible families** (`IsAlgClosed K`, `CharZero K`):
two valid representatives of `O2PtIrrRep` are `U0PtEquiv` iff `O2PtIrrRel` holds. -/
theorem u0PtEquiv_o2PtIrrPoly_iff [IsAlgClosed K] [CharZero K] {a b : O2PtIrrRep K}
    (ha : a.Valid) (hb : b.Valid) :
    U0PtEquiv (evalP (o2PtIrrPoly a)) (evalP (o2PtIrrPoly b)) ↔ O2PtIrrRel a b := by
  have : Infinite K := IsAlgClosed.instInfinite
  have hAff : ∀ p q r : K, p ≠ 0 → q ≠ 0 → r ≠ 0 → ∀ c : K, U0Family .affine (u0AffPoly 1 p q r c) :=
    fun p q r hp hq hr c ↦ u0Family_affine_iff.mpr ⟨1, p, q, r, c, one_ne_zero, hp, hq, hr, rfl⟩
  have hMiwa : ∀ r : K, r ≠ 0 → U0Family .miwa (u0MiwaPoly 1 r) :=
    fun r hr ↦ ⟨0, 1, r, one_ne_zero, hr, (u0Transl_zero _).symm⟩
  have hEdge : U0Family .edge (u0EdgeQuad (1 : K) 1 0) :=
    ⟨1, 1, 1, 0, one_ne_zero, one_ne_zero, one_ne_zero, by rw [C_1, one_mul]⟩
  cases a with
  | homAff p q r =>
    cases b with
    | homAff p' q' r' => exact u0PtEquiv_homAff_iff ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1 hb.2.2
    | essD0 p' q' r' =>
      refine iff_of_false (fun h ↦ not_u0PtEquiv_essD0_homAff hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
        hb.2.2.2.2 (Relation.EqvGen.symm _ _ h)) id
    | miwa r' =>
      refine iff_of_false (fun h ↦ absurd (u0Kind_eq_of_u0PtEquiv (hAff p q r ha.1 ha.2.1 ha.2.2 0)
        (hMiwa r' hb) h) (by decide)) id
    | edge =>
      refine iff_of_false (fun h ↦ absurd (u0Kind_eq_of_u0PtEquiv (hAff p q r ha.1 ha.2.1 ha.2.2 0)
        hEdge h) (by decide)) id
    | rigidBinom j =>
      refine iff_of_false (not_u0PtEquiv_homAff_binomialPoly ha.1 ha.2.1 ha.2.2
        (rigid_mem_agreeing hb) one_ne_zero) id
    | wt6Binom j κ' =>
      refine iff_of_false (not_u0PtEquiv_homAff_binomialPoly ha.1 ha.2.1 ha.2.2
        (wt6_mem_agreeing hb.1) hb.2.1) id
    | sbkp =>
      refine iff_of_false (fun h ↦ not_u0PtEquiv_sBKP_u0Family (hAff p q r ha.1 ha.2.1 ha.2.2 0)
        (Relation.EqvGen.symm _ _ h)) id
  | essD0 p q r =>
    cases b with
    | homAff p' q' r' =>
      refine iff_of_false (not_u0PtEquiv_essD0_homAff ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2) id
    | essD0 p' q' r' =>
      exact u0PtEquiv_essD0_iff ha.1 ha.2.1 ha.2.2.1 hb.1 hb.2.1 hb.2.2.1 ha.2.2.2.1 ha.2.2.2.2
    | miwa r' =>
      refine iff_of_false (fun h ↦ absurd (u0Kind_eq_of_u0PtEquiv (hAff p q r ha.1 ha.2.1 ha.2.2.1 1)
        (hMiwa r' hb) h) (by decide)) id
    | edge =>
      refine iff_of_false (fun h ↦ absurd (u0Kind_eq_of_u0PtEquiv (hAff p q r ha.1 ha.2.1 ha.2.2.1 1)
        hEdge h) (by decide)) id
    | rigidBinom j =>
      refine iff_of_false (not_u0PtEquiv_essD0_binomialPoly ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
        (rigid_mem_agreeing hb) one_ne_zero) id
    | wt6Binom j κ' =>
      refine iff_of_false (not_u0PtEquiv_essD0_binomialPoly ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
        (wt6_mem_agreeing hb.1) hb.2.1) id
    | sbkp =>
      refine iff_of_false (fun h ↦ not_u0PtEquiv_sBKP_u0Family (hAff p q r ha.1 ha.2.1 ha.2.2.1 1)
        (Relation.EqvGen.symm _ _ h)) id
  | miwa r =>
    cases b with
    | homAff p' q' r' =>
      refine iff_of_false (fun h ↦ absurd (u0Kind_eq_of_u0PtEquiv (hMiwa r ha)
        (hAff p' q' r' hb.1 hb.2.1 hb.2.2 0) h) (by decide)) id
    | essD0 p' q' r' =>
      refine iff_of_false (fun h ↦ absurd (u0Kind_eq_of_u0PtEquiv (hMiwa r ha)
        (hAff p' q' r' hb.1 hb.2.1 hb.2.2.1 1) h) (by decide)) id
    | miwa r' =>
      rw [o2PtIrrPoly, o2PtIrrPoly, O2PtIrrRel]
      exact (u0PtEquiv_u0MiwaPoly_iff ha hb).trans eq_comm
    | edge =>
      refine iff_of_false (fun h ↦ absurd (u0Kind_eq_of_u0PtEquiv (hMiwa r ha) hEdge h) (by decide)) id
    | rigidBinom j =>
      refine iff_of_false (not_u0PtEquiv_u0Family_binomialPoly (by decide) (hMiwa r ha) j 1) id
    | wt6Binom j κ' =>
      refine iff_of_false (not_u0PtEquiv_u0Family_binomialPoly (by decide) (hMiwa r ha) j κ') id
    | sbkp =>
      refine iff_of_false (fun h ↦ not_u0PtEquiv_sBKP_u0Family (hMiwa r ha)
        (Relation.EqvGen.symm _ _ h)) id
  | edge =>
    cases b with
    | homAff p' q' r' =>
      refine iff_of_false (fun h ↦ absurd (u0Kind_eq_of_u0PtEquiv hEdge
        (hAff p' q' r' hb.1 hb.2.1 hb.2.2 0) h) (by decide)) id
    | essD0 p' q' r' =>
      refine iff_of_false (fun h ↦ absurd (u0Kind_eq_of_u0PtEquiv hEdge
        (hAff p' q' r' hb.1 hb.2.1 hb.2.2.1 1) h) (by decide)) id
    | miwa r' =>
      refine iff_of_false (fun h ↦ absurd (u0Kind_eq_of_u0PtEquiv hEdge (hMiwa r' hb) h) (by decide)) id
    | edge => exact iff_of_true (Relation.EqvGen.refl _) trivial
    | rigidBinom j =>
      refine iff_of_false (not_u0PtEquiv_u0Family_binomialPoly (by decide) hEdge j 1) id
    | wt6Binom j κ' =>
      refine iff_of_false (not_u0PtEquiv_u0Family_binomialPoly (by decide) hEdge j κ') id
    | sbkp =>
      refine iff_of_false (fun h ↦ not_u0PtEquiv_sBKP_u0Family hEdge (Relation.EqvGen.symm _ _ h)) id
  | rigidBinom i =>
    cases b with
    | homAff p' q' r' =>
      refine iff_of_false (fun h ↦ not_u0PtEquiv_homAff_binomialPoly hb.1 hb.2.1 hb.2.2
        (rigid_mem_agreeing ha) one_ne_zero (Relation.EqvGen.symm _ _ h)) id
    | essD0 p' q' r' =>
      refine iff_of_false (fun h ↦ not_u0PtEquiv_essD0_binomialPoly hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
        hb.2.2.2.2 (rigid_mem_agreeing ha) one_ne_zero (Relation.EqvGen.symm _ _ h)) id
    | miwa r' =>
      refine iff_of_false (fun h ↦ not_u0PtEquiv_u0Family_binomialPoly (by decide) (hMiwa r' hb) i 1
        (Relation.EqvGen.symm _ _ h)) id
    | edge =>
      refine iff_of_false (fun h ↦ not_u0PtEquiv_u0Family_binomialPoly (by decide) hEdge i 1
        (Relation.EqvGen.symm _ _ h)) id
    | rigidBinom j =>
      rw [o2PtIrrPoly, o2PtIrrPoly, u0PtEquiv_binomialPoly_iff (rigid_mem_agreeing ha)
        (rigid_mem_agreeing hb) one_ne_zero one_ne_zero]
      simp only [O2PtIrrRel, BinPtRel]
      simp only [O2PtIrrRep.Valid, mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first
        | exact iff_of_true ⟨one_ne_zero, one_ne_zero, Or.inl ⟨Or.inl (by decide), Or.inl (by decide)⟩⟩ (by decide)
        | exact iff_of_true ⟨one_ne_zero, one_ne_zero, Or.inr (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩)⟩ (by decide)
        | exact iff_of_false (by rintro ⟨-, -, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩⟩ <;>
            simp_all) (by decide)
    | wt6Binom j κ' =>
      rw [o2PtIrrPoly, o2PtIrrPoly, u0PtEquiv_binomialPoly_iff (rigid_mem_agreeing ha)
        (wt6_mem_agreeing hb.1) one_ne_zero hb.2.1]
      refine iff_of_false ?_ id
      rintro ⟨-, -, ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩⟩
      · rcases h2 with h2 | ⟨h2, hκ'2⟩
        · have h1 := hb.1
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl | rfl <;> simp at h2
        · have hj15 : j ≠ 15 := by
            simp only [mem_insert, mem_singleton] at h2
            rcases h2 with rfl | rfl <;> decide
          exact hb.2.2 hj15 hκ'2
      · rcases h2 with rfl | ⟨rfl, hκ'2⟩
        · have := hb.1; revert this; decide
        · exact hb.2.2 (by decide) hκ'2
      · subst h1; simp only [O2PtIrrRep.Valid] at ha; revert ha; decide
      · simp only [O2PtIrrRep.Valid, mem_insert, mem_singleton] at ha h1
        rcases ha with rfl | rfl | rfl <;> simp at h1
    | sbkp =>
      refine iff_of_false (fun h ↦ not_u0PtEquiv_sBKP_binomialPoly i one_ne_zero
        (Relation.EqvGen.symm _ _ h)) id
  | wt6Binom i κ =>
    cases b with
    | homAff p' q' r' =>
      refine iff_of_false (fun h ↦ not_u0PtEquiv_homAff_binomialPoly hb.1 hb.2.1 hb.2.2
        (wt6_mem_agreeing ha.1) ha.2.1 (Relation.EqvGen.symm _ _ h)) id
    | essD0 p' q' r' =>
      refine iff_of_false (fun h ↦ not_u0PtEquiv_essD0_binomialPoly hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
        hb.2.2.2.2 (wt6_mem_agreeing ha.1) ha.2.1 (Relation.EqvGen.symm _ _ h)) id
    | miwa r' =>
      refine iff_of_false (fun h ↦ not_u0PtEquiv_u0Family_binomialPoly (by decide) (hMiwa r' hb) i κ
        (Relation.EqvGen.symm _ _ h)) id
    | edge =>
      refine iff_of_false (fun h ↦ not_u0PtEquiv_u0Family_binomialPoly (by decide) hEdge i κ
        (Relation.EqvGen.symm _ _ h)) id
    | rigidBinom j =>
      rw [o2PtIrrPoly, o2PtIrrPoly, u0PtEquiv_binomialPoly_iff (wt6_mem_agreeing ha.1)
        (rigid_mem_agreeing hb) ha.2.1 one_ne_zero]
      refine iff_of_false ?_ id
      rintro ⟨-, -, ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, hj, -⟩ | ⟨-, -, hs, -⟩⟩
      · rcases h1 with h1 | ⟨h1, hκ2⟩
        · have hi := ha.1; simp only [mem_insert, mem_singleton] at hi h1
          rcases hi with rfl | rfl | rfl | rfl <;> simp at h1
        · have hi15 : i ≠ 15 := by
            simp only [mem_insert, mem_singleton] at h1
            rcases h1 with rfl | rfl <;> decide
          exact ha.2.2 hi15 hκ2
      · rcases h1 with rfl | ⟨rfl, hκ2⟩
        · have := ha.1; revert this; decide
        · exact ha.2.2 (by decide) hκ2
      · subst hj; simp only [O2PtIrrRep.Valid] at hb; revert hb; decide
      · have hi := ha.1; simp only [O2PtIrrRep.Valid, mem_insert, mem_singleton] at hi hb
        rcases hi with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          revert hs <;> decide
    | wt6Binom j κ' =>
      rw [o2PtIrrPoly, o2PtIrrPoly, u0PtEquiv_binomialPoly_iff (wt6_mem_agreeing ha.1)
        (wt6_mem_agreeing hb.1) ha.2.1 hb.2.1]
      simp only [O2PtIrrRel, BinPtRel]
      constructor
      · rintro ⟨-, -, ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨rfl, hκ2, rfl, hκ'2⟩ | ⟨-, -, hs, hk⟩⟩
        · exfalso
          rcases h1 with h1 | ⟨h1, hκ2⟩
          · have hi := ha.1; simp only [mem_insert, mem_singleton] at hi h1
            rcases hi with rfl | rfl | rfl | rfl <;> simp at h1
          · have hi15 : i ≠ 15 := by
              simp only [mem_insert, mem_singleton] at h1
              rcases h1 with rfl | rfl <;> decide
            exact ha.2.2 hi15 hκ2
        · exfalso
          rcases h1 with rfl | ⟨rfl, hκ2⟩
          · have := ha.1; revert this; decide
          · exact ha.2.2 (by decide) hκ2
        · exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨rfl, hκ2, hκ'2⟩)⟩
        · exact ⟨hs, hk.imp id Or.inl⟩
      · rintro ⟨hs, hk⟩
        refine ⟨ha.2.1, hb.2.1, ?_⟩
        by_cases hκ2 : κ ^ 2 = 1
        · have hi15 : i = 15 := by
            by_contra hne; exact ha.2.2 hne hκ2
          subst hi15
          have hj15 : j = 15 := by
            have hj := hb.1; simp only [mem_insert, mem_singleton] at hj
            rcases hj with rfl | rfl | rfl | rfl
            · exfalso; revert hs; decide
            · exfalso; revert hs; decide
            · exfalso; revert hs; decide
            · rfl
          subst hj15
          have hκ'2 : κ' ^ 2 = 1 := by
            rcases hk with rfl | h2 | ⟨-, -, h3⟩
            · exact hκ2
            · have : κ' ^ 2 * κ ^ 2 = 1 := by linear_combination (κ' * κ + 1) * h2
              rw [hκ2, mul_one] at this; exact this
            · exact h3
          exact Or.inr (Or.inr (Or.inl ⟨rfl, hκ2, rfl, hκ'2⟩))
        · refine Or.inr (Or.inr (Or.inr ⟨ha.1, hκ2, hs, ?_⟩))
          rcases hk with h1 | h2 | ⟨-, h3, -⟩
          · exact Or.inl h1
          · exact Or.inr h2
          · exact absurd h3 hκ2
    | sbkp =>
      refine iff_of_false (fun h ↦ not_u0PtEquiv_sBKP_binomialPoly i ha.2.1
        (Relation.EqvGen.symm _ _ h)) id
  | sbkp =>
    cases b with
    | homAff p' q' r' =>
      refine iff_of_false (not_u0PtEquiv_sBKP_u0Family (hAff p' q' r' hb.1 hb.2.1 hb.2.2 0)) id
    | essD0 p' q' r' =>
      refine iff_of_false (not_u0PtEquiv_sBKP_u0Family (hAff p' q' r' hb.1 hb.2.1 hb.2.2.1 1)) id
    | miwa r' =>
      refine iff_of_false (not_u0PtEquiv_sBKP_u0Family (hMiwa r' hb)) id
    | edge =>
      refine iff_of_false (not_u0PtEquiv_sBKP_u0Family hEdge) id
    | rigidBinom j =>
      refine iff_of_false (not_u0PtEquiv_sBKP_binomialPoly j one_ne_zero) id
    | wt6Binom j κ' =>
      refine iff_of_false (not_u0PtEquiv_sBKP_binomialPoly j hb.2.1) id
    | sbkp => exact iff_of_true (Relation.EqvGen.refl _) trivial

/-- **`SeparationInputs` for the 7-family irreducible `O2-pt` list** (`IsAlgClosed K`, `CharZero K`). -/
theorem o2_pt_irr_separation [IsAlgClosed K] [CharZero K] :
    SeparationInputs (O2PtIrrList (K := K)) U0PtEquiv O2PtIrrPolyRel := by
  rintro R R' ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  constructor
  · exact fun h ↦ ⟨a, b, ha, hb, rfl, rfl, (u0PtEquiv_o2PtIrrPoly_iff ha hb).mp h⟩
  · rintro ⟨a', b', ha', hb', ea, eb, hr⟩
    rw [ea, eb]
    exact (u0PtEquiv_o2PtIrrPoly_iff ha' hb').mpr hr

/-! ## Unconditional Coverage & Main `O2-pt` Classification Theorems -/

/-- Every valid representative of the declared list `IrrRep` merges under `U0PtEquiv` into a valid
representative of the minimal 7-family list `O2PtIrrRep`. -/
theorem exists_o2PtIrrRep_of_irrRep [IsAlgClosed K] [CharZero K] {a : IrrRep K} (ha : a.Valid) :
    ∃ b : O2PtIrrRep K, b.Valid ∧ U0PtEquiv (evalP (irrPoly a)) (evalP (o2PtIrrPoly b)) := by
  have : Infinite K := IsAlgClosed.instInfinite
  rcases a with (⟨r⟩ | ⟨r⟩ | ⟨l, i⟩ | ⟨k, r⟩ | ⟨p, q, r⟩) | ⟨p, q, r⟩ | _ | ⟨i, κ⟩ | γ
  · exact ⟨.miwa r, ha.1, Relation.EqvGen.refl _⟩
  · exact ⟨.edge, trivial, u0PtEquiv_u0EdgeQuad one_ne_zero ha.1 0⟩
  · exact absurd ha.2 (by simp [HomDeclRep.kind])
  · exact absurd ha.2 (by simp [HomDeclRep.kind])
  · exact ⟨.homAff p q r, ha.1, Relation.EqvGen.refl _⟩
  · by_cases hD : affD p q r = 0
    · exact ⟨.essD0 p q r, ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, hD⟩, Relation.EqvGen.refl _⟩
    · refine ⟨.homAff p q r, ⟨ha.1, ha.2.1, ha.2.2.1⟩, ?_⟩
      exact Relation.EqvGen.symm _ _ (u0PtEquiv_u0AffPoly_ess one_ne_zero ha.2.2.2 hD 1)
  · exact ⟨.edge, trivial, u0PtEquiv_u0EdgeQuad one_ne_zero (neg_ne_zero.mpr one_ne_zero) 1⟩
  · have hi := ha.1; have hκ := ha.2
    simp only [agreeingIndices, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases hκ2 : κ ^ 2 = 1
      · refine ⟨.rigidBinom 22, show (22 : Fin 35) ∈ ({22, 29, 33} : Finset (Fin 35)) by decide, ?_⟩
        exact (u0PtEquiv_binomialPoly_iff (by decide) (by decide) hκ one_ne_zero).mpr
          ⟨hκ, one_ne_zero, Or.inl ⟨Or.inr ⟨by decide, hκ2⟩, Or.inl (by decide)⟩⟩
      · exact ⟨.wt6Binom 4 κ, ⟨by decide, hκ, fun _ ↦ hκ2⟩, Relation.EqvGen.refl _⟩
    · by_cases hκ2 : κ ^ 2 = 1
      · refine ⟨.rigidBinom 29, show (29 : Fin 35) ∈ ({22, 29, 33} : Finset (Fin 35)) by decide, ?_⟩
        exact (u0PtEquiv_binomialPoly_iff (by decide) (by decide) hκ one_ne_zero).mpr
          ⟨hκ, one_ne_zero, Or.inr (Or.inl ⟨Or.inr ⟨rfl, hκ2⟩, Or.inl rfl⟩)⟩
      · exact ⟨.wt6Binom 7 κ, ⟨by decide, hκ, fun _ ↦ hκ2⟩, Relation.EqvGen.refl _⟩
    · by_cases hκ2 : κ ^ 2 = 1
      · refine ⟨.rigidBinom 22, show (22 : Fin 35) ∈ ({22, 29, 33} : Finset (Fin 35)) by decide, ?_⟩
        exact (u0PtEquiv_binomialPoly_iff (by decide) (by decide) hκ one_ne_zero).mpr
          ⟨hκ, one_ne_zero, Or.inl ⟨Or.inr ⟨by decide, hκ2⟩, Or.inl (by decide)⟩⟩
      · exact ⟨.wt6Binom 9 κ, ⟨by decide, hκ, fun _ ↦ hκ2⟩, Relation.EqvGen.refl _⟩
    · exact ⟨.wt6Binom 15 κ, ⟨by decide, hκ, fun h ↦ absurd rfl h⟩, Relation.EqvGen.refl _⟩
    · exact ⟨.rigidBinom 22, show (22 : Fin 35) ∈ ({22, 29, 33} : Finset (Fin 35)) by decide,
        u0PtEquiv_rigid_one (by decide) hκ⟩
    · exact ⟨.rigidBinom 29, show (29 : Fin 35) ∈ ({22, 29, 33} : Finset (Fin 35)) by decide,
        u0PtEquiv_rigid_one (by decide) hκ⟩
    · exact ⟨.rigidBinom 33, show (33 : Fin 35) ∈ ({22, 29, 33} : Finset (Fin 35)) by decide,
        u0PtEquiv_rigid_one (by decide) hκ⟩
  · refine ⟨.sbkp, trivial, ?_⟩
    have h1 := u0PtEquiv_sBKPγ ha
    have hev : schwarzianBKP (K := K) = evalP (sBKPc (0 : K)) := by
      funext f; simp [evalP, eval_sBKPc_zero]
    rw [hev] at h1
    exact Relation.EqvGen.symm _ _ h1

/-- **Unconditional Irreducible `O2-pt` Classification (`o2_pt_irr_coverage`)**:
Over any algebraically closed field `K` of characteristic zero, an irreducible full-support
multiaffine polynomial `R` satisfies `GenericAgree (evalP R)` iff it is `U0PtEquiv` to a member
of the 7-family list `O2PtIrrList` — with full soundness and sharp separation. -/
theorem o2_pt_irr_coverage [IsAlgClosed K] [CharZero K] :
    (∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      (GenericAgree (evalP R) ↔ ∃ S, O2PtIrrList (K := K) S ∧ U0PtEquiv (evalP R) (evalP S))) ∧
    (∀ S, O2PtIrrList (K := K) S → PolyMA S ∧ IrrFull S ∧ GenericAgree (evalP S)) ∧
    SeparationInputs (O2PtIrrList (K := K)) U0PtEquiv O2PtIrrPolyRel := by
  have : Infinite K := IsAlgClosed.instInfinite
  refine ⟨fun R hPM hIrr hvars ↦ ⟨fun hGA ↦ ?_, fun ⟨S, hS, hEq⟩ ↦ ?_⟩, fun S hS ↦ ?_,
    o2_pt_irr_separation⟩
  · obtain ⟨R₁, hR₁, hDecl⟩ := (o2_main_decl.1 R hPM).mp hGA
    rw [o2List_irrList_iff] at hR₁
    rcases hR₁ with hG | ⟨a, ha, rfl⟩
    · exfalso
      exact not_u0DeclEquiv_guardedNF_irrFull hG.1 hG.2 hPM ⟨hIrr, hvars⟩
        (Relation.EqvGen.symm _ _ hDecl)
    · obtain ⟨b, hb, hPt⟩ := exists_o2PtIrrRep_of_irrRep ha
      exact ⟨o2PtIrrPoly b, ⟨b, hb, rfl⟩, Relation.EqvGen.trans _ _ _ hDecl.toPt hPt⟩
  · exact (genericAgree_iff_of_u0PtEquiv hEq).mpr (genericAgree_of_o2PtIrrList hS)
  · obtain ⟨a, ha, rfl⟩ := hS
    exact ⟨polyMA_o2PtIrrPoly a, irrFull_o2PtIrrPoly ha, genericAgree_o2PtIrrPoly ha⟩

/-- **Unconditional Full `O2-pt` Classification Theorem (`o2_pt_main_coverage`)**:
Over any algebraically closed field `K` of characteristic zero, ALL multiaffine generically
agreeing 3D cube equations are classified up to `U0PtEquiv` by `O2List (O2PtIrrList (K := K))`
(guarded normal forms ∪ the 7 irreducible `O2-pt` classes), with:
1. complete coverage & sufficiency (`GenericAgree (evalP P) ↔ ∃ R ∈ O2List O2PtIrrList, P ∼pt R`),
2. soundness (`∀ R ∈ O2List O2PtIrrList, GenericAgree (evalP R)`),
3. sharp separation of all 7 irreducible families (`o2_pt_irr_separation`), and
4. cross-sector separation (`∀ R ∈ GuardList, ∀ S ∈ O2PtIrrList, ¬ U0PtEquiv R S`). -/
theorem o2_pt_main_coverage [IsAlgClosed K] [CharZero K] :
    (∀ P : MvPolynomial (Fin 8) K, PolyMA P →
      (GenericAgree (evalP P) ↔
        ∃ R, O2List (O2PtIrrList (K := K)) R ∧ U0PtEquiv (evalP P) (evalP R))) ∧
    (∀ R, O2List (O2PtIrrList (K := K)) R → GenericAgree (evalP R)) ∧
    SeparationInputs (O2PtIrrList (K := K)) U0PtEquiv O2PtIrrPolyRel ∧
    (∀ R S : MvPolynomial (Fin 8) K, PolyMA R → GuardedNF R → O2PtIrrList (K := K) S →
      ¬ U0PtEquiv (evalP R) (evalP S)) := by
  have : Infinite K := IsAlgClosed.instInfinite
  have hsound : ∀ R, O2List (O2PtIrrList (K := K)) R → GenericAgree (evalP R) := by
    rintro R ⟨hPM, hG | ⟨-, -, hI⟩⟩
    · exact o2_main_decl.2.1 R ⟨hPM, Or.inl hG⟩
    · exact genericAgree_of_o2PtIrrList hI
  refine ⟨fun P hPM ↦ ⟨fun hGA ↦ ?_, fun ⟨R, hR, hEq⟩ ↦
      (genericAgree_iff_of_u0PtEquiv hEq).mpr (hsound R hR)⟩,
    hsound, o2_pt_irr_separation, fun R S hPM hG hS ↦ ?_⟩
  · obtain ⟨R, hR, hDecl⟩ := (o2_main_decl.1 P hPM).mp hGA
    rw [o2List_irrList_iff] at hR
    rcases hR with ⟨hRPM, hG⟩ | ⟨a, ha, rfl⟩
    · exact ⟨R, ⟨hRPM, Or.inl hG⟩, hDecl.toPt⟩
    · obtain ⟨b, hb, hPt⟩ := exists_o2PtIrrRep_of_irrRep ha
      have hIf := irrFull_o2PtIrrPoly hb
      exact ⟨o2PtIrrPoly b, ⟨polyMA_o2PtIrrPoly b, Or.inr ⟨hIf.1, hIf.2, ⟨b, hb, rfl⟩⟩⟩,
        Relation.EqvGen.trans _ _ _ hDecl.toPt hPt⟩
  · obtain ⟨b, hb, rfl⟩ := hS
    exact not_u0PtEquiv_guardedNF_irrFull hPM hG (polyMA_o2PtIrrPoly b) (irrFull_o2PtIrrPoly hb)

end

end IntegrableSystems.CubeType.O2Pt
