module

public import IntegrableSystems.Classification.O2Direct.ParityRank2Lower3Finish
public import IntegrableSystems.Classification.O2Direct.ParityRank2Case3
public import IntegrableSystems.Classification.O2Direct.ParityRank2Case2
public import IntegrableSystems.Classification.O2Direct.ParityRank2Pivot1

/-!
# O2-PAR2: Direct Classification of Parity-Flattening Rank ≤ 2 GA Cube Rules

**Master Theorem (`irrClass_of_parityRankLE2`):**
Over an algebraically closed field `K` of characteristic `0`, every irreducible, full-support,
multi-affine, generically agreeing 3D cube rule `P ∈ K[X₀, …, X₇]` of parity-flattening rank `≤ 2`
(`ParityRankLE2 P`, i.e., `P = A(X₀, X₄, X₅, X₆) C(X₁, X₂, X₃, X₇) − B(X₀, X₄, X₅, X₆) D(X₁, X₂, X₃, X₇)`)
lies in `IrrClass P`.

## Architecture (Direct Proof — Zero Jet Tower, Zero Singular Certificates)
1. **Parity-pencil data & rank invariants (`ParityRank2Base`)**: from `ParityRankLE2 P`, form the
   rational pencils `Φ = A/B`, `Ψ = D/C`, the lower-cube Jacobian rank `r₁ ∈ {3, 4}`, and the
   `3 × 3` pivot Wronskian matrix `Ω^{(0)}` with pivot rank `s₀ ∈ {1, 2, 3}` (and dual `(r₇, s₇)`
   for `d.revData`).
2. **Case 0 (`r₁ = 3` or `r₇ = 3`, `ParityRank2Lower3Finish`)**: `IsLowerRank3 d` forces a
   alternating normal form (`A1, A2, A3`) paired with `(B1, B2, B3)`; cross vanishing kills all
   mixed pairs and forces `(A1, B1)` to be affine (`totalDegree ≤ 1`) and `(A3, B3)` to be a
   complementary binomial, hence `IrrClass P`.
3. **Case 3 (`r₁ = r₇ = 4` and `s₀ = 3` or `s₇ = 3`, `ParityRank2Case3`)**: the 3-dimensional
   pivot space generates a faithful diagonal `𝔰𝔩₂`-representation on the even/odd triples, forcing
   `P` (or `revPoly P`) to be a scalar multiple of a level-twisted Schwarzian BKP rule `sBKPγ g`,
   hence `IrrClass P`.
4. **Case 2 (`r₁ = r₇ = 4` and `s₀ = 2` or `s₇ = 2`, `ParityRank2Case2`)**: impossible (`False`),
   excluded via the 1-form rank-2 PDE system and 4-cube cross vanishing.
5. **Case 1 (`r₁ = r₇ = 4` and `s₀ = s₇ = 1`, `ParityRank2Pivot1`)**: both pencils separate as
   additive (`mob(X₀) + P_e/Q_e`) or multiplicative (`mob(X₀) · (P_e/Q_e)`); mixed pairs are
   excluded by the odd-tuple PDE, additive × additive forces `totalDegree ≤ 1`, and
   multiplicative × multiplicative forces a complementary binomial, hence `IrrClass P`.

Zero dependency on `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`, `CubeTypeO2Residual*`, or
`CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial
open ParityPencil O2ListLevelTwist CornerReversal O2Thm5Statement

noncomputable section

variable {K : Type*} [Field K]

/-- Reversal of a level-twisted Schwarzian BKP rule: `revPoly (sBKPγ g) = -sBKPγ (gadj g)`. -/
private theorem revPoly_sBKPγ [Infinite K] (g : K × K × K × K) :
    revPoly (sBKPγ g) = -sBKPγ (gadj g) := by
  rcases g with ⟨a, b, c, d⟩
  rw [sBKPγ_eq_pencils a b c d]
  have hgad : gadj (a, b, c, d) = (d, -b, -c, a) := rfl
  rw [hgad, sBKPγ_eq_pencils d (-b) (-c) a]
  simp only [revPoly, map_sub, map_mul, map_add, map_neg, rename_C, rename_X]
  norm_num [Fin.rev]
  ring

/-- `revPoly (revPoly P) = P`. -/
private theorem revPoly_revPoly (P : MvPolynomial (Fin 8) K) :
    revPoly (revPoly P) = P := by
  simp only [revPoly, rename_rename]
  have hid : (Fin.rev : Fin 8 → Fin 8) ∘ Fin.rev = id := funext Fin.rev_rev
  rw [hid, rename_id, AlgHom.id_apply]

/-- Double reversal preserves `IsLowerRank4`: `d.IsLowerRank4 → d.revData.revData.IsLowerRank4`. -/
private theorem isLowerRank4_revData_revData {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hr4 : d.IsLowerRank4) :
    d.revData.revData.IsLowerRank4 := by
  intro ⟨lam, ⟨ℓ₀, hℓ₀⟩, hsum⟩
  apply hr4
  refine ⟨lam, ⟨ℓ₀, hℓ₀⟩, fun j ↦ ?_⟩
  have hphi_eq : ∀ ℓ : Fin 4, d.revData.revData.lowerPhi ℓ = d.lowerPhi ℓ := fun ℓ ↦ by
    have hrev_neg : ∀ Q : MvPolynomial (Fin 8) K, revPoly (-revPoly Q) = -Q := fun Q ↦ by
      simp only [revPoly, map_neg]; exact congrArg Neg.neg (revPoly_revPoly Q)
    simp only [ParityPencilData.lowerPhi, ParityPencilData.phiCube, ParityPencilData.revData,
      revPoly_revPoly, hrev_neg, map_neg, neg_div_neg_eq]
  have hjac : ∀ ℓ : Fin 4, d.revData.revData.lowerJac ℓ j = d.lowerJac ℓ j := fun ℓ ↦ by
    simp only [ParityPencilData.lowerJac, hphi_eq]
  simpa only [hjac] using hsum j

/-- **O2-PAR2 Master Theorem (`irrClass_of_parityRankLE2`)**:
Every irreducible, full-support, multi-affine, generically agreeing 3D cube rule `P` of
parity-flattening rank `≤ 2` (`ParityRankLE2 P`) over an algebraically closed field of
characteristic `0` lies in `IrrClass P`. -/
theorem irrClass_of_parityRankLE2 [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hpar : ParityRankLE2 P) :
    IrrClass P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨A, B, C_p, D, hA_MA, hB_MA, hC_MA, hD_MA, hA_v, hB_v, hC_v, hD_v, hP⟩ := hpar
  let d : ParityPencilData P :=
    ⟨A, B, C_p, D, hA_MA, hB_MA, hC_MA, hD_MA, hA_v, hB_v, hC_v, hD_v, hP⟩
  have hrev_irr : Irreducible (revPoly P) := irreducible_revPoly hirr
  have hrev_MA : PolyMA (revPoly P) := polyMA_revPoly hMA
  have hrev_vars : (revPoly P).vars = Finset.univ := vars_revPoly_eq_univ hvars
  have hrev_GA : GenericAgree (evalP (revPoly P)) := (genericAgree_revPoly_iff hirr hMA hvars).mpr hGA
  -- Dichotomy on lower-cube Jacobian rank `r₁` of `d`:
  rcases d.lowerRank_dichotomy with hr3 | hr4
  · -- Case 0a: `d.IsLowerRank3`
    exact irrClass_of_isLowerRank3 d hirr hMA hvars hGA hr3
  · -- Dichotomy on lower-cube Jacobian rank `r₇` of `d.revData`:
    rcases d.revData.lowerRank_dichotomy with hr3_rev | hr4_rev
    · -- Case 0b: `d.revData.IsLowerRank3` ⇒ `d.IsLowerRank3` via `isLowerRank3_revData`!
      have hr3_rr : d.revData.revData.IsLowerRank3 :=
        isLowerRank3_revData d.revData hrev_irr hrev_MA hrev_vars hrev_GA hr3_rev
      exact False.elim (isLowerRank4_revData_revData d hr4 hr3_rr)
    · -- Now `d.IsLowerRank4` and `d.revData.IsLowerRank4`; trichotomy on pivot ranks `(s₀, s₇)`:
      rcases d.pivotRank_trichotomy with hp3 | hp2 | hp1
      · -- Case 3a: `d.IsPivotRank3` ⇒ `sBKPγ` ⇒ `IrrClass P`
        exact irrClass_of_isPivotRank3 d hirr hMA hvars hGA hr4 hr4_rev hp3
      · -- Case 2a: `d.IsPivotRank2` ⇒ `False`
        exact False.elim (not_isPivotRank2 d hirr hMA hvars hGA hr4 hr4_rev hp2)
      · -- `d.IsPivotRank1`; trichotomy on `d.revData`:
        have hr4_rr : d.revData.revData.IsLowerRank4 := isLowerRank4_revData_revData d hr4
        rcases d.revData.pivotRank_trichotomy with hp3_rev | hp2_rev | hp1_rev
        · -- Case 3b: `d.revData.IsPivotRank3` ⇒ `revPoly P = C κ * sBKPγ g` ⇒ `P = C (-κ) * sBKPγ (gadj g)`!
          obtain ⟨κ, g, hκ, hg, hrevP⟩ :=
            sBKPγ_of_isPivotRank3 d.revData hrev_irr hrev_MA hrev_vars hrev_GA hr4_rev hr4_rr hp3_rev
          have hP_eq : P = C (-κ) * sBKPγ (gadj g) := by
            have h1 := congrArg revPoly hrevP
            rw [revPoly_revPoly, revPoly, map_mul, rename_C] at h1
            change P = C κ * revPoly (sBKPγ g) at h1
            rw [h1, revPoly_sBKPγ, map_neg]; ring
          rw [hP_eq]
          have hgadj : gdet (gadj g) ≠ 0 := by rw [gdet_gadj]; exact hg
          have h1 := irrClass_of_cubePull_const_sBKPγ hgadj (g := (1, 0, 0, 1)) (by simp [gdet])
            (neg_ne_zero.mpr hκ)
          have hid : cubePull (sBKPγ (gadj g)) (fun _ ↦ (1, 0, 0, 1)) = sBKPγ (gadj g) :=
            cubePull_id (polyMA_sBKPγ (gadj g))
          rwa [hid] at h1
        · -- Case 2b: `d.revData.IsPivotRank2` ⇒ `False`
          exact False.elim (not_isPivotRank2 d.revData hrev_irr hrev_MA hrev_vars hrev_GA hr4_rev hr4_rr hp2_rev)
        · -- Case 1: `d.IsPivotRank1 ∧ d.revData.IsPivotRank1` ⇒ `IrrClass P`
          exact irrClass_of_isPivotRank1 d hirr hMA hvars hGA hr4 hr4_rev hp1 hp1_rev

end

end IntegrableSystems.CubeType.O2Direct
