module

public import IntegrableSystems.Classification.O2Direct.ZeroFirstOrderType
public import IntegrableSystems.Classification.O2Direct.ParityRank2
public import IntegrableSystems.Classification.O2DirectPhase2.QuadOrbit
public import IntegrableSystems.Classification.O2DirectPhase2.SymClass
public import IntegrableSystems.Classification.O2DirectPhase2.Edge2Pair
public import IntegrableSystems.Classification.O2DirectPhase2.AntipodalPair

/-!
# O2 Direct-Proof Programme — Phase 1 + Phase 2 Unified Master Entry (`Phase2Main`)

Assembles the complete chart-free, pure-kernel Lean 4 direct-proof classification of the
`O2-TRI` rank-`≤ 2` hierarchy (zero jet-tower imports, zero Singular certificates):

* **Phase 1 (`O2Direct`)**:
  * `(T0)`: `irrClass_of_zeroFirstOrderType` (uniform first-order type `ρ₁ = 0`).
  * `O2-PAR2`: `irrClass_of_parityRankLE2` (parity-flattening rank `≤ 2`, `E₄ × O₄` separation).
* **Phase 2 (`O2DirectPhase2`)**:
  * `QuadOrbit`: `irrClass_of_totalDegree_le_two`, `irrClass_of_mobius_totalDegree_le_two`.
  * `SymClass`: `irrClass_of_miwaTorusInv`, `irrClass_of_edgeQuadInv`,
    `irrClass_of_torusRank7Inv`, and the universal G5 `𝔰𝔩₂`-stabiliser classification
    `irrClass_of_sbkpSL2Inv`.
  * `Edge2Pair`: `irrClass_of_edge2PairRankLE2` (the 4 `e₂`-edge pairs
    `(0,2), (1,5), (3,6), (4,7)`).
  * `AntipodalPair`: `irrClass_of_antipodalPairRankLE2` (the 4 antipodal vertex pairs
    `(0,7), (1,6), (2,5), (3,4)`).

## Headline Theorems
1. **`irrClass_of_o2TriRankLE2`**: over an algebraically closed field `K` of characteristic `0`,
   every irreducible, full-support, multi-affine, generically agreeing 3D cube rule `P` satisfying
   `O2TriRankLE2 P` (`ParityRankLE2 P ∨ Edge2PairRankLE2 P ∨ AntipodalPairRankLE2 P`) lies in
   `IrrClass P`.
2. **`irrRep_o2TriRankLE2`** & **`o2TriRankLE2_of_irrClass`**: every valid representative
   `a : IrrRep K`, every scalar/Möbius image `C κ * cubePull (irrPoly a) (fun _ ↦ g)`, and indeed
   every polynomial `P` in `IrrClass P` satisfies `O2TriRankLE2 P` (100% coverage of the
   irreducible full-support declared list!).
3. **`irrClass_iff_o2TriRankLE2`**: exact intrinsic characterization
   `IrrClass P ↔ ParityRankLE2 P ∨ Edge2PairRankLE2 P ∨ AntipodalPairRankLE2 P`
   for irreducible, full-support, multi-affine, generically agreeing cube rules!
4. **`irrClass_of_o2DirectMaster`**: unified Phase 1 + Phase 2 direct-proof master theorem
   covering `(T0)`, `ParityRankLE2`, `Edge2PairRankLE2`, `AntipodalPairRankLE2`, degree-`≤ 2`
   Möbius orbits, and `SL₂`-stabilised Schwarzian BKP rules.

Zero dependency on `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`, `CubeTypeO2Residual*`, or
`CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase2

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open O2Thm5Statement O2Direct ParityPencil O2SepIrr O2MainConditional QuarticBinomials Symmetry

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. The `O2-TRI` Predicate and Full `U0DeclEquiv` Invariance -/

/-- **The `O2-TRI` rank-`≤ 2` hierarchy**: `P` has either parity-flattening rank `≤ 2`
(`ParityRankLE2 P`), `e₂`-edge-pair rank `≤ 2` (`Edge2PairRankLE2 P`), or antipodal-pair
rank `≤ 2` (`AntipodalPairRankLE2 P`). -/
def O2TriRankLE2 (P : MvPolynomial (Fin 8) K) : Prop :=
  ParityRankLE2 P ∨ Edge2PairRankLE2 P ∨ AntipodalPairRankLE2 P

/-- `AntipodalPairRankLE2` is invariant under the reversal `ρ = Symmetry.gen 2` (which swaps the
antipodal pairs `(1, 6) ↔ (3, 4)` and fixes `(0, 7)` and `(2, 5)`). -/
theorem antipodalPairRankLE2_rename_gen_two {P : MvPolynomial (Fin 8) K}
    (h : AntipodalPairRankLE2 P) :
    AntipodalPairRankLE2 (rename (Symmetry.gen 2) P) := by
  classical
  obtain ⟨Q, A, B, hQ, hAB, hvars, rfl⟩ := h
  have hslot_map : ∀ (k : Fin 4) (v : Fin 8),
      v ∈ antiSlots (swap13 k) → Symmetry.gen 2 v ∈ antiSlots k := by
    decide
  refine ⟨rename swap13 Q,
    fun k ↦ rename (Symmetry.gen 2) (A (swap13 k)),
    fun k ↦ rename (Symmetry.gen 2) (B (swap13 k)),
    fun j ↦ ?_,
    fun k ↦ ⟨polyMA_rename_gen_two (hAB (swap13 k)).1, polyMA_rename_gen_two (hAB (swap13 k)).2⟩,
    fun k ↦ ⟨?_, ?_⟩, ?_⟩
  · have hdeg := degreeOf_rename_of_injective (p := Q) swap13.injective (swap13.symm j)
    rw [Equiv.apply_symm_apply] at hdeg
    rw [hdeg]; exact hQ _
  · refine (vars_rename _ _).trans fun v hv ↦ ?_
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    exact hslot_map k w ((hvars (swap13 k)).1 hw)
  · refine (vars_rename _ _).trans fun v hv ↦ ?_
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    exact hslot_map k w ((hvars (swap13 k)).2 hw)
  · rw [eval4Hom, map_sum, eval4Hom]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.finsetCongr swap13)]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp only [map_mul, rename_C, map_prod]
    have hcoeff : (rename swap13 Q).coeff (∑ k ∈ T.map swap13.toEmbedding, Finsupp.single k 1) =
        Q.coeff (∑ k ∈ T, Finsupp.single k 1) := by
      have hmap : ∑ k ∈ T.map swap13.toEmbedding, Finsupp.single k (1 : ℕ) =
          Finsupp.mapDomain swap13 (∑ k ∈ T, Finsupp.single k 1) := by
        rw [Finset.sum_map, Finsupp.mapDomain_finsetSum]
        refine Finset.sum_congr rfl fun k _ ↦ by simp [Finsupp.mapDomain_single]
      rw [hmap, coeff_rename_mapDomain _ swap13.injective]
    have hsw : ∀ k : Fin 4, swap13 (swap13 k) = k := by decide
    have hprod1 : ∏ k ∈ T.map swap13.toEmbedding, rename (Symmetry.gen 2) (A (swap13 k)) =
        ∏ k ∈ T, rename (Symmetry.gen 2) (A k) := by
      rw [Finset.prod_map]
      exact Finset.prod_congr rfl fun k _ ↦ by simp [hsw]
    have hcompl : (T.map swap13.toEmbedding)ᶜ = Tᶜ.map swap13.toEmbedding := by
      ext k; simp only [mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro hk; exact ⟨swap13.symm k, fun hm ↦ hk ⟨swap13.symm k, hm, swap13.apply_symm_apply k⟩,
          swap13.apply_symm_apply k⟩
      · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩; exact ha (swap13.injective hab ▸ hb)
    have hprod2 : ∏ k ∈ (T.map swap13.toEmbedding)ᶜ, rename (Symmetry.gen 2) (B (swap13 k)) =
        ∏ k ∈ Tᶜ, rename (Symmetry.gen 2) (B k) := by
      rw [hcompl, Finset.prod_map]
      exact Finset.prod_congr rfl fun k _ ↦ by simp [hsw]
    dsimp only [Equiv.finsetCongr_apply]
    rw [hcoeff, hprod1, hprod2]

theorem o2TriRankLE2_C_mul {P : MvPolynomial (Fin 8) K} (h : O2TriRankLE2 P) (κ : K) :
    O2TriRankLE2 (C κ * P) := by
  exact h.imp (fun h ↦ parityRankLE2_C_mul h κ)
    (Or.imp (fun h ↦ edge2PairRankLE2_C_mul h κ) (fun h ↦ antipodalPairRankLE2_C_mul h κ))

theorem o2TriRankLE2_cubePull {P : MvPolynomial (Fin 8) K} (h : O2TriRankLE2 P)
    (μ : Fin 8 → K × K × K × K) : O2TriRankLE2 (cubePull P μ) := by
  exact h.imp (fun h ↦ parityRankLE2_cubePull h μ)
    (Or.imp (fun h ↦ edge2PairRankLE2_cubePull h μ) (fun h ↦ antipodalPairRankLE2_cubePull h μ))

theorem o2TriRankLE2_rename_gen_two {P : MvPolynomial (Fin 8) K} (h : O2TriRankLE2 P) :
    O2TriRankLE2 (rename (Symmetry.gen 2) P) := by
  exact h.imp (fun h ↦ parityRankLE2_rename_gen_two h)
    (Or.imp (fun h ↦ edge2PairRankLE2_rename_gen_two h) (fun h ↦ antipodalPairRankLE2_rename_gen_two h))

/-- `O2TriRankLE2` lifted to functions `(Fin 8 → K) → K` via multi-affine representatives. -/
private def O2TriFn (Q : (Fin 8 → K) → K) : Prop :=
  ∃ P : MvPolynomial (Fin 8) K, PolyMA P ∧ evalP P = Q ∧ O2TriRankLE2 P

private theorem o2TriFn_evalP_iff [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) :
    O2TriFn (evalP P) ↔ O2TriRankLE2 P := by
  constructor
  · rintro ⟨P0, -, h, hr⟩
    rwa [show P0 = P from MvPolynomial.funext fun x ↦ congrFun h x] at hr
  · exact fun hr ↦ ⟨P, hMA, rfl, hr⟩

/-- **Full `U0DeclEquiv` invariance of `O2TriRankLE2`**: declared O2 equivalence preserves
`ParityRankLE2 P ∨ Edge2PairRankLE2 P ∨ AntipodalPairRankLE2 P` in both directions. -/
theorem o2TriRankLE2_iff_of_u0DeclEquiv [Infinite K] {P P' : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hP' : PolyMA P') (heq : U0DeclEquiv (evalP P) (evalP P')) :
    O2TriRankLE2 P ↔ O2TriRankLE2 P' := by
  rw [← o2TriFn_evalP_iff hP, ← o2TriFn_evalP_iff hP']
  have hstep : ∀ {Q Q' : (Fin 8 → K) → K}, U0DeclStep Q Q' → (O2TriFn Q ↔ O2TriFn Q') := by
    intro Q Q' hs
    obtain ⟨R, hR, rfl⟩ := exists_polyMA_evalP_of_multiAffine hs.1
    obtain ⟨R', hR', rfl⟩ := exists_polyMA_evalP_of_multiAffine hs.2.1
    rw [o2TriFn_evalP_iff hR, o2TriFn_evalP_iff hR']
    constructor
    · intro hr
      rcases u0DeclStep_polynomial hR hR' hs with ⟨μ, -, rfl⟩ | rfl
      · exact o2TriRankLE2_cubePull hr μ
      · exact o2TriRankLE2_rename_gen_two hr
    · intro hr
      rcases u0DeclStep_polynomial hR hR' hs with ⟨μ, hμ, rfl⟩ | rfl
      · have hinv : cubePull (cubePull R μ) (fun k ↦ gadj (μ k)) = C (∏ k, gdet (μ k)) * R := by
          rw [cubePull_cubePull hR]
          simp only [gmul_gadj]
          exact cubePull_scalar_all hR _
        have hne : (∏ k, gdet (μ k)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hμ k
        have h1 := o2TriRankLE2_C_mul (o2TriRankLE2_cubePull hr fun k ↦ gadj (μ k))
          (∏ k, gdet (μ k))⁻¹
        rwa [hinv, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hne, C_1, one_mul] at h1
      · have h1 := o2TriRankLE2_rename_gen_two hr
        have h2 : rename (Symmetry.gen 2) (rename (Symmetry.gen 2) R) = R := by
          rw [rename_rename]
          have : (⇑(Symmetry.gen 2) ∘ ⇑(Symmetry.gen 2)) = id := funext fun k ↦ by fin_cases k <;> rfl
          rw [this, rename_id_apply]
        rwa [h2] at h1
  suffices ∀ {Q Q' : (Fin 8 → K) → K}, U0DeclEquiv Q Q' → (O2TriFn Q ↔ O2TriFn Q') from this heq
  intro Q Q' h
  induction h with
  | rel _ _ hs => exact hstep hs
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## §2. 100% Coverage of the Irreducible Full-Support Declared List (`IrrRep`) -/

/-- **100% `IrrRep` coverage**: every valid representative `a : IrrRep K` in the irreducible
full-support declared list satisfies `O2TriRankLE2 (irrPoly a)`:
* `.hom (.miwa r)` → `AntipodalPairRankLE2`
* `.hom (.edge r)` & `.excEdge` → `Edge2PairRankLE2`
* `.hom (.affine p q r)` & `.ess p q r` → `AntipodalPairRankLE2` (and `Edge2PairRankLE2`)
* `.binom i κ` → `AntipodalPairRankLE2` (and `Edge2PairRankLE2`)
* `.sbkp γ` → `ParityRankLE2` -/
theorem irrRep_o2TriRankLE2 [Infinite K] {a : IrrRep K} (ha : a.Valid) :
    O2TriRankLE2 (irrPoly a) := by
  rcases a with (⟨r⟩ | ⟨r⟩ | ⟨l, i⟩ | ⟨k, r⟩ | ⟨p, q, r⟩) | ⟨p, q, r⟩ | _ | ⟨i, κ⟩ | γ
  · -- Miwa `M_{1,r}`
    exact Or.inr (Or.inr (antipodalPairRankLE2_u0MiwaPoly 1 r))
  · -- Generic edge quadric `E_{1,r,0}`
    exact Or.inr (Or.inl (edge2PairRankLE2_u0EdgeQuad 1 r 0))
  · -- `.face` excluded by `a.Valid`
    exact absurd ha.2 (by simp [HomDeclRep.kind])
  · -- `.cubic` excluded by `a.Valid`
    exact absurd ha.2 (by simp [HomDeclRep.kind])
  · -- Homogeneous affine `A_{1,p,q,r,0}`
    exact Or.inr (Or.inr (antipodalPairRankLE2_u0AffPoly 1 p q r 0))
  · -- Essential affine `A_{1,p,q,r,1}`
    exact Or.inr (Or.inr (antipodalPairRankLE2_u0AffPoly 1 p q r 1))
  · -- Exceptional edge quadric `E_{1,-1,1}`
    exact Or.inr (Or.inl (edge2PairRankLE2_u0EdgeQuad 1 (-1) 1))
  · -- Quartic binomial `X_A - κ X_B`
    have hcompl : ∀ j : Fin 35, QuarticBinomials.complement j = (QuarticBinomials.support j)ᶜ := by
      decide
    have hbin : binomialPoly i κ = compBinom (QuarticBinomials.support i) κ := by
      simp only [binomialPoly, compBinom, hcompl i]
    rw [irrPoly, hbin]
    exact Or.inr (Or.inr (antipodalPairRankLE2_compBinom (QuarticBinomials.support i) κ))
  · -- Level-twisted Schwarzian BKP `sBKP^γ`
    exact Or.inl (parityRankLE2_sBKPγ γ)

/-- Every scalar/Möbius image `C κ * cubePull (irrPoly a) (fun _ ↦ g)` of any valid representative
`a : IrrRep K` satisfies `O2TriRankLE2`. -/
theorem irrRep_covered_by_o2DirectMaster [Infinite K] {a : IrrRep K} (ha : a.Valid)
    (κ : K) (g : K × K × K × K) :
    O2TriRankLE2 (C κ * cubePull (irrPoly a) (fun _ ↦ g)) :=
  o2TriRankLE2_C_mul (o2TriRankLE2_cubePull (irrRep_o2TriRankLE2 ha) (fun _ ↦ g)) κ

/-- Every multi-affine polynomial `P` in `IrrClass P` satisfies `O2TriRankLE2 P`. -/
theorem o2TriRankLE2_of_irrClass [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hIrr : IrrClass P) : O2TriRankLE2 P := by
  obtain ⟨a, ha, heq⟩ := hIrr
  exact (o2TriRankLE2_iff_of_u0DeclEquiv hMA (polyMA_irrPoly a) heq).mpr (irrRep_o2TriRankLE2 ha)

/-! ## §3. Unified Phase 1 + Phase 2 Direct-Proof Master Theorems -/

/-- **Global `O2-TRI` Direct-Proof Master Theorem (`irrClass_of_o2TriRankLE2`)**:
Over an algebraically closed field `K` of characteristic `0`, every irreducible, full-support,
multi-affine, generically agreeing 3D cube rule `P ∈ K[X₀, …, X₇]` satisfying
`ParityRankLE2 P ∨ Edge2PairRankLE2 P ∨ AntipodalPairRankLE2 P` lies in `IrrClass P`.

Zero jet-tower imports, zero Singular certificates, pure-kernel Lean 4. -/
theorem irrClass_of_o2TriRankLE2 [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (htri : O2TriRankLE2 P) :
    IrrClass P := by
  rcases htri with hpar | hedge | hanti
  · exact irrClass_of_parityRankLE2 hirr hMA hvars hGA hpar
  · exact irrClass_of_edge2PairRankLE2 hirr hMA hvars hGA hedge
  · exact irrClass_of_antipodalPairRankLE2 hirr hMA hvars hGA hanti

/-- **Exact Intrinsic Characterization of `IrrClass P` (`irrClass_iff_o2TriRankLE2`)**:
Over an algebraically closed field `K` of characteristic `0`, an irreducible, full-support,
multi-affine, generically agreeing 3D cube rule `P ∈ K[X₀, …, X₇]` lies in the declared list
`IrrClass P` **if and only if** it satisfies the `O2-TRI` rank-`≤ 2` condition
`ParityRankLE2 P ∨ Edge2PairRankLE2 P ∨ AntipodalPairRankLE2 P`! -/
theorem irrClass_iff_o2TriRankLE2 [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) :
    IrrClass P ↔ O2TriRankLE2 P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  exact ⟨o2TriRankLE2_of_irrClass hMA, irrClass_of_o2TriRankLE2 hirr hMA hvars hGA⟩

/-- **Unified Phase 1 + Phase 2 Direct-Proof Master Theorem (`irrClass_of_o2DirectMaster`)**:
Combines all direct-proof classification theorems of Phase 1 (`(T0)` + `O2-PAR2`) and Phase 2
(`Edge2Pair`, `AntipodalPair`, `QuadOrbit`) into a single entry point. -/
theorem irrClass_of_o2DirectMaster [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (hdirect :
      ZeroFirstOrderType P ∨
      ParityRankLE2 P ∨
      Edge2PairRankLE2 P ∨
      AntipodalPairRankLE2 P ∨
      (∃ g : K × K × K × K, gdet g ≠ 0 ∧ (cubePull P (fun _ ↦ g)).totalDegree ≤ 2)) :
    IrrClass P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  have h2 : (2 : K) ≠ 0 := by norm_num
  rcases hdirect with hT0 | hpar | hedge | hanti | ⟨g, hg, hdeg2⟩
  · exact irrClass_of_zeroFirstOrderType hirr hMA hvars hGA hT0
  · exact irrClass_of_parityRankLE2 hirr hMA hvars hGA hpar
  · exact irrClass_of_edge2PairRankLE2 hirr hMA hvars hGA hedge
  · exact irrClass_of_antipodalPairRankLE2 hirr hMA hvars hGA hanti
  · exact irrClass_of_mobius_totalDegree_le_two h2 hirr hMA hvars hGA hg hdeg2

end

end IntegrableSystems.CubeType.O2DirectPhase2
