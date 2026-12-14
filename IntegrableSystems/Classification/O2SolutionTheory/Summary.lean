module

public import IntegrableSystems.Classification.O2SolutionTheory.AffineSolutions
public import IntegrableSystems.Classification.O2SolutionTheory.EdgeQuadricSolutions
public import IntegrableSystems.Classification.O2SolutionTheory.BinomialSolutions
public import IntegrableSystems.Classification.O2SolutionTheory.MiwaBKPSolutions
public import IntegrableSystems.Classification.O2SolutionTheory.SchwarzianBKPSolutions
public import IntegrableSystems.Classification.O2SolutionTheory.GuardedSolutions

/-!
# Unified Solution Theory for the Unconditional O2 Classification

Imports all six specialized solution-theory modules and gives a single unified interface covering
the entire normal-form list `O2List (IrrList (K := K))` of the unconditional O2 classification
(`O2SepIrr.IrrRep`, `O2SepIrr.IrrList`, `O2GuardQuotient.GuardList`, `O2MainConditional.O2List`):

* **Dichotomy (`O2Regime`)**: partitions every valid irreducible full-support normal form in
  `O2SepIrr.IrrRep` into:
  - `linearizable` (five families: homogeneous rank-one affine, essential resonant affine, generic
    edge quadric, exceptional edge quadric, and all seven complementary quartic binomials — each
    equipped with an explicit kernel-checked `iff` general-solution characterization);
  - `genuinelyIntegrable` (two families: Miwa / discrete BKP `M_{1,r}` and Schwarzian BKP level
    twists `sBKP^γ` — each equipped with gauge/level-twist transport, 3D & 4D soliton solutions,
    Pfaffian / cross-ratio geometric realizations, and 4D auto-Bäcklund lifts).
* **`o2_irrRep_exists_sol3D`**: every valid `a : IrrRep K` over `[IsAlgClosed K] [CharZero K]`
  admits an explicit global `ℤ³` lattice solution.
* **`o2_solution_theory_summary`**: unified master statement establishing solution-theory coverage
  for every normal form `R` in `O2List (IrrList (K := K))`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2SolutionTheory

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2SepIrr
open IntegrableSystems.CubeType.O2GuardQuotient
open IntegrableSystems.CubeType.QuarticBinomials
open IntegrableSystems.CubeType.O2ListLevelTwist

noncomputable section

variable {K : Type*} [Field K]

/-! ## The Linearizability vs. Genuine Integrability Dichotomy -/

/-- Structural solution-theory regime of an irreducible full-support O2 normal form. -/
inductive O2Regime
  | linearizable
  | genuinelyIntegrable
  deriving DecidableEq, Repr

/-- Classification of every constructor of `O2SepIrr.IrrRep` into its solution-theory regime:
only the Miwa (discrete BKP) family `M_{1,r}` and the Schwarzian BKP level twists `sBKP^γ` are
genuinely nonlinearizable; all other five irreducible families are explicitly Darboux- or
log-linearizable with complete `iff` general solutions on `ℤ³`. -/
def irrRepRegime : IrrRep K → O2Regime
  | .hom (.miwa _) => .genuinelyIntegrable
  | .hom (.edge _) => .linearizable
  | .hom (.affine _ _ _) => .linearizable
  | .hom (.face _ _) => .linearizable
  | .hom (.cubic _ _) => .linearizable
  | .ess _ _ _ => .linearizable
  | .excEdge => .linearizable
  | .binom _ _ => .linearizable
  | .sbkp _ => .genuinelyIntegrable

/-- The exact dichotomy: a valid `IrrRep` is `genuinelyIntegrable` iff it is a Miwa rule `M_{1,r}`
or a Schwarzian BKP level twist `sBKP^γ`. -/
theorem irrRepRegime_eq_genuinelyIntegrable_iff {a : IrrRep K} (ha : a.Valid) :
    irrRepRegime a = .genuinelyIntegrable ↔
      (∃ r : K, r ≠ 0 ∧ a = .hom (.miwa r)) ∨ (∃ γ : K × K × K × K, gdet γ ≠ 0 ∧ a = .sbkp γ) := by
  rcases a with (⟨r⟩ | ⟨r⟩ | ⟨l, i⟩ | ⟨k, r⟩ | ⟨p, q, r⟩) | ⟨p, q, r⟩ | _ | ⟨i, κ⟩ | γ
  · simp [irrRepRegime, IrrRep.Valid, HomDeclRep.Valid] at ha ⊢; exact ha.1
  · simp [irrRepRegime]
  · simp [IrrRep.Valid, HomDeclRep.kind] at ha
  · simp [IrrRep.Valid, HomDeclRep.kind] at ha
  · simp [irrRepRegime]
  · simp [irrRepRegime]
  · simp [irrRepRegime]
  · simp [irrRepRegime]
  · simp [irrRepRegime, IrrRep.Valid] at ha ⊢; exact ha

/-! ## Explicit Global 3D Lattice Solution Witness for Every Valid `IrrRep` -/

private theorem agreeingIndices_cases {i : Fin 35} (hi : i ∈ agreeingIndices) :
    i = 4 ∨ i = 7 ∨ i = 9 ∨ i = 15 ∨ i = 22 ∨ i = 29 ∨ i = 33 := by
  simpa only [agreeingIndices, Finset.mem_insert, Finset.mem_singleton] using hi

/-- Every valid agreeing quartic binomial `binomialPoly i κ` (`i ∈ agreeingIndices`, `κ ≠ 0`)
admits an explicit nowhere-vanishing global `ℤ³` lattice solution. -/
theorem exists_nonvanishing_sol3D_of_agreeingBinom {i : Fin 35} (hi : i ∈ agreeingIndices)
    {κ : K} (hκ : κ ≠ 0) :
    ∃ u : ℤ × ℤ × ℤ → K, (∀ p, u p ≠ 0) ∧ IsLatticeSol3D (binomialPoly i κ) u := by
  rcases agreeingIndices_cases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨_, fun p ↦ ?_,
      isLatticeSol3D_binomialPoly_4_closedForm hκ (α := fun _ ↦ (1 : K)) (β := fun _ ↦ (1 : K))
        (γ := fun _ ↦ (1 : K)) (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero)⟩
    by_cases he : Even p.1 <;> simp [he, zpow_ne_zero _ hκ]
  · refine ⟨_, fun p ↦ ?_,
      isLatticeSol3D_binomialPoly_7_closedForm hκ (α := fun _ ↦ (1 : K)) (β := fun _ ↦ (1 : K))
        (γ := fun _ ↦ (1 : K)) (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero)⟩
    by_cases he : Even p.2.1 <;> simp [he, zpow_ne_zero _ hκ]
  · refine ⟨_, fun p ↦ ?_,
      isLatticeSol3D_binomialPoly_9_closedForm hκ (α := fun _ ↦ (1 : K)) (β := fun _ ↦ (1 : K))
        (γ := fun _ ↦ (1 : K)) (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero)⟩
    by_cases he : Even p.2.2 <;> simp [he, zpow_ne_zero _ hκ]
  · refine ⟨fun p ↦ κ ^ (p.1 * p.2.1 * p.2.2), fun p ↦ zpow_ne_zero _ hκ, ?_⟩
    exact (isLatticeSol3D_binomialPoly_15_iff hκ (fun p ↦ zpow_ne_zero _ hκ)).mpr
      ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ one_ne_zero, fun _ ↦ one_ne_zero,
        fun _ ↦ one_ne_zero, fun i j k ↦ by ring⟩
  · have hne : ∀ p : ℤ × ℤ × ℤ,
        (1 : K) * (if Even p.2.1 ∧ Even p.2.2 then κ ^ p.1 else 1) *
          (if Even (p.2.1 + p.2.2) then (1 : K) * 1 else ((1 : K) * 1)⁻¹) ≠ 0 := by
      intro p; split_ifs <;> simp [zpow_ne_zero _ hκ]
    refine ⟨_, hne, (isLatticeSol3D_binomialPoly_22_iff hκ hne).mpr
      ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ one_ne_zero, fun _ ↦ one_ne_zero,
        fun _ ↦ one_ne_zero, fun _ _ _ ↦ rfl⟩⟩
  · have hne : ∀ p : ℤ × ℤ × ℤ,
        (1 : K) * (if Even p.1 ∧ Even p.2.2 then κ ^ p.2.1 else 1) *
          (if Even (p.1 + p.2.2) then (1 : K) * 1 else ((1 : K) * 1)⁻¹) ≠ 0 := by
      intro p; split_ifs <;> simp [zpow_ne_zero _ hκ]
    refine ⟨_, hne, (isLatticeSol3D_binomialPoly_29_iff hκ hne).mpr
      ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ one_ne_zero, fun _ ↦ one_ne_zero,
        fun _ ↦ one_ne_zero, fun _ _ _ ↦ rfl⟩⟩
  · have hne : ∀ p : ℤ × ℤ × ℤ,
        (1 : K) * (if Even p.1 ∧ Even p.2.1 then κ ^ p.2.2 else 1) *
          (if Even (p.1 + p.2.1) then (1 : K) * 1 else ((1 : K) * 1)⁻¹) ≠ 0 := by
      intro p; split_ifs <;> simp [zpow_ne_zero _ hκ]
    refine ⟨_, hne, (isLatticeSol3D_binomialPoly_33_iff hκ hne).mpr
      ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ one_ne_zero, fun _ ↦ one_ne_zero,
        fun _ ↦ one_ne_zero, fun _ _ _ ↦ rfl⟩⟩

/-- **Universal Global 3D Solvability of `IrrList`**: over an algebraically closed field of
characteristic zero, every valid irreducible full-support normal form `irrPoly a` in the O2
classification admits a global `ℤ³` lattice solution (explicitly constructed from the six
specialized solution modules). -/
theorem o2_irrRep_exists_sol3D [IsAlgClosed K] [CharZero K] {a : IrrRep K} (ha : a.Valid) :
    ∃ u : ℤ × ℤ × ℤ → K, IsLatticeSol3D (irrPoly a) u := by
  rcases a with (⟨r⟩ | ⟨r⟩ | ⟨l, i⟩ | ⟨k, r⟩ | ⟨p, q, r⟩) | ⟨p, q, r⟩ | _ | ⟨i, κ⟩ | γ
  · -- Miwa M_{1,r}
    obtain ⟨s, _, _, hgauge⟩ := exists_gauge_u0MiwaPoly_of_isAlgClosed (K := K) ha.1
    exact ⟨_, (hgauge _).mpr (isLatticeSol3D_u0MiwaPoly_exp 1 one_ne_zero one_ne_zero one_ne_zero)⟩
  · -- Generic edge quadric E(1,r,0)
    exact ⟨_, isLatticeSol3D_u0EdgeQuad_generic_exp ha.1 1 1 1 1 (fun _ ↦ 0)⟩
  · exact absurd ha.2 (by simp [HomDeclRep.kind])
  · exact absurd ha.2 (by simp [HomDeclRep.kind])
  · -- Homogeneous rank-one affine A(1,p,q,r,0)
    refine ⟨fun p' ↦ (-p) ^ (-p'.1), ?_⟩
    rw [irrPoly, homDeclPoly,
      isLatticeSol3D_u0AffPoly_hom_iff ha.1.1 ha.1.2.1 ha.1.2.2]
    exact ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun i j k ↦ by ring⟩
  · -- Essential resonant affine A(1,p,q,r,1)
    exact exists_secular_particular_sol ha.2.2.2
  · -- Exceptional edge quadric E(1,-1,1)
    exact ⟨_, isLatticeSol3D_u0EdgeQuad_exceptional_zeroPot (fun _ ↦ 0)⟩
  · -- Seven complementary quartic binomials B_A(κ)
    obtain ⟨u, _, hu⟩ := exists_nonvanishing_sol3D_of_agreeingBinom ha.1 ha.2
    exact ⟨u, hu⟩
  · -- Schwarzian BKP level twists sBKP^γ (nonconstant soliton solutions are obtained via
    -- `exists_gl2_sqrt_sBKPγ` and `isLatticeSol3D_sBKPγ_sq_oneSoliton`)
    obtain ⟨a', b', c', d'⟩ := γ
    refine ⟨fun _ ↦ 0, fun i j k ↦ ?_⟩
    simp [irrPoly, eval_sBKPγ]

/-- **Unified O2 Solution-Theory Coverage Theorem**:
Covers every normal form `R` in `O2List (IrrList (K := K))`:
1. Every member of `GuardList` has an explicit dimensional foliation (`HasGuardedFoliation`).
2. Every member of `IrrList` has a global `ℤ³` lattice solution and falls cleanly into the
   `linearizable` vs. `genuinelyIntegrable` dichotomy.
3. Consequently, every `R` satisfying `O2List (IrrList (K := K)) R` either has an explicit guarded
   foliation (`GuardList`) or is an irreducible normal form with a global `ℤ³` solution (`IrrList`). -/
theorem o2_solution_theory_summary [IsAlgClosed K] [CharZero K] :
    (∀ R, GuardList (K := K) R → HasGuardedFoliation R) ∧
    (∀ R, IrrList (K := K) R → ∃ u : ℤ × ℤ × ℤ → K, IsLatticeSol3D R u) ∧
    (∀ R, O2List (IrrList (K := K)) R →
      HasGuardedFoliation R ∨ (∃ u : ℤ × ℤ × ℤ → K, IsLatticeSol3D R u)) := by
  have hG : ∀ R, GuardList (K := K) R → HasGuardedFoliation R :=
    fun R hR ↦ hasGuardedFoliation_of_guardList hR
  have hI : ∀ R, IrrList (K := K) R → ∃ u : ℤ × ℤ × ℤ → K, IsLatticeSol3D R u := by
    rintro R ⟨a, ha, rfl⟩
    exact o2_irrRep_exists_sol3D ha
  refine ⟨hG, hI, fun R hR ↦ ?_⟩
  rcases hR with ⟨hMA, hgnf | ⟨_, _, hIrr⟩⟩
  · exact Or.inl (hG R ⟨hMA, hgnf⟩)
  · exact Or.inr (hI R hIrr)

end

end IntegrableSystems.CubeType.O2SolutionTheory
