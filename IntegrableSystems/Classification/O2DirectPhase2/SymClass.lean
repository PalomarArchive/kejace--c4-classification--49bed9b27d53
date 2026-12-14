module

public import IntegrableSystems.Classification.O2DirectPhase2.QuadOrbit
public import IntegrableSystems.Classification.CubeTypeCornerReversal

/-!
# Phase 2 Stabiliser-Invariant Classification (`(Class)` & Universal `sBKP^γ` Rigidity)

Direct, chart-free algebraic classification of all four stabiliser-invariant spaces from the
O2 Direct-Proof Programme (Fable §5.3 `(Class)` + universal G5 for all `γ ∈ GL₂(K)`):

* `irrClass_of_miwaTorusInv`: every irreducible full-support multi-affine GA member of the common
  Möbius orbit of `a₀ X₀ X₇ + a₁ X₁ X₆ + a₂ X₂ X₅ + a₃ X₃ X₄` lies in `IrrClass`.
* `irrClass_of_edgeQuadInv`: every irreducible full-support multi-affine GA member of the common
  Möbius orbit of `c₁ (a X₀ + b X₂ + d)(a X₅ + b X₇ + d) + c₂ (a X₁ + b X₄ + d)(a X₃ + b X₆ + d)`
  lies in `IrrClass`.
* `irrClass_of_torusRank7Inv`: every irreducible full-support multi-affine GA member of the common
  Möbius orbit of `a ∏_{v ∈ S} X_v + b ∏_{v ∉ S} X_v` lies in `IrrClass`.
* `irrClass_of_sbkpSL2Inv` (**Universal G5**): for **every** `γ ∈ GL₂(K)` (`gdet γ ≠ 0`) and
  **every** common Möbius map `g ∈ GL₂(K)` (`gdet g ≠ 0`), every irreducible full-support
  multi-affine GA member of the level-twisted `SL₂(even) × SL₂(odd)` invariant space
  `cubePull (cubePull (c₁₁ E₁ O₁ + c₁₂ E₁ O₂ + c₂₁ E₂ O₁ + c₂₂ E₂ O₂) (ltMu γ)) (fun _ ↦ g)`
  satisfies `c₁₁ = 0`, `c₂₂ = 0`, `c₁₂ + c₂₁ = 0`, and lies in `IrrClass` (specifically `sBKP^γ`).

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase2

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open O2MainConditional O2SepIrr O2Thm5Statement O2ListLevelTwist O2ListEdgeQuad CornerReversal ConfluentSBKP

noncomputable section

variable {K : Type*} [Field K]

/-! ## Degree-`≤ 2` and Rank-7 Torus Stabiliser Spaces -/

private theorem totalDegree_C_mul_X_mul_X (a : K) (i j : Fin 8) :
    (C a * X i * X j : MvPolynomial (Fin 8) K).totalDegree ≤ 2 := by
  calc (C a * X i * X j : MvPolynomial (Fin 8) K).totalDegree
      ≤ (C a * X i).totalDegree + (X j : MvPolynomial (Fin 8) K).totalDegree := totalDegree_mul _ _
    _ ≤ ((C a : MvPolynomial (Fin 8) K).totalDegree + (X i : MvPolynomial (Fin 8) K).totalDegree) +
        (X j : MvPolynomial (Fin 8) K).totalDegree := by
        gcongr; exact totalDegree_mul _ _
    _ ≤ (0 + 1) + 1 := by simp [totalDegree_C, totalDegree_X]
    _ = 2 := by norm_num

private theorem totalDegree_lin3 (a b d : K) (i j : Fin 8) :
    (C a * X i + C b * X j + C d : MvPolynomial (Fin 8) K).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])
  · exact (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])

/-- **Miwa torus-invariant space**: any irreducible full-support multi-affine GA member of the
common Möbius orbit of `a₀ X₀ X₇ + a₁ X₁ X₆ + a₂ X₂ X₅ + a₃ X₃ X₄` lies in `IrrClass`. -/
theorem irrClass_of_miwaTorusInv [Infinite K] (h2 : (2 : K) ≠ 0)
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {a0 a1 a2 a3 c : K} {g : K × K × K × K} (hc : c ≠ 0) (hg : gdet g ≠ 0)
    (hP : P = C c * cubePull
      (C a0 * X 0 * X 7 + C a1 * X 1 * X 6 + C a2 * X 2 * X 5 + C a3 * X 3 * X 4)
      (fun _ ↦ g)) :
    IrrClass P := by
  have _ := hc
  set R0 : MvPolynomial (Fin 8) K :=
    C a0 * X 0 * X 7 + C a1 * X 1 * X 6 + C a2 * X 2 * X 5 + C a3 * X 3 * X 4
  have hR0_MA : PolyMA R0 := fun v ↦ by
    have hterm : ∀ (a : K) (i j : Fin 8), i ≠ j →
        (C a * X i * X j : MvPolynomial (Fin 8) K).degreeOf v ≤ 1 := fun a i j hij ↦ by
      refine (degreeOf_mul_le v _ _).trans ?_
      have h1 : (C a * X i : MvPolynomial (Fin 8) K).degreeOf v ≤ (X i : MvPolynomial (Fin 8) K).degreeOf v :=
        degreeOf_C_mul_le (X i) v a
      rw [degreeOf_X] at h1
      rw [degreeOf_X]
      split_ifs at h1 ⊢ with hvi hvj <;> omega
    refine (degreeOf_add_le v _ _).trans (max_le ?_ (hterm a3 3 4 (by decide)))
    refine (degreeOf_add_le v _ _).trans (max_le ?_ (hterm a2 2 5 (by decide)))
    exact (degreeOf_add_le v _ _).trans (max_le (hterm a0 0 7 (by decide)) (hterm a1 1 6 (by decide)))
  have hR0_deg : R0.totalDegree ≤ 2 := by
    refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_C_mul_X_mul_X a3 3 4))
    refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_C_mul_X_mul_X a2 2 5))
    exact (totalDegree_add _ _).trans (max_le (totalDegree_C_mul_X_mul_X a0 0 7)
      (totalDegree_C_mul_X_mul_X a1 1 6))
  have hpull : cubePull P (fun _ ↦ gadj g) = C (c * gdet g ^ 8) * R0 := by
    rw [hP, cubePull_C_mul, cubePull_cubePull hR0_MA]
    have hmul : (fun _ : Fin 8 ↦ gmul g (gadj g)) = fun _ ↦ (gdet g, 0, 0, gdet g) := by
      funext _; exact gmul_gadj g
    rw [hmul, cubePull_scalar_all hR0_MA]
    simp only [prod_const, card_univ, Fintype.card_fin, ← mul_assoc, ← C_mul]
  have hd : (cubePull P (fun _ ↦ gadj g)).totalDegree ≤ 2 := by
    rw [hpull]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hR0_deg)
  exact irrClass_of_mobius_totalDegree_le_two h2 hirr hMA hvars hGA (by rwa [gdet_gadj]) hd

/-- **Edge-quadric invariant space**: any irreducible full-support multi-affine GA member of the
common Möbius orbit of `c₁ (a X₀ + b X₂ + d)(a X₅ + b X₇ + d) + c₂ (a X₁ + b X₄ + d)(a X₃ + b X₆ + d)`
lies in `IrrClass`. -/
theorem irrClass_of_edgeQuadInv [Infinite K] (h2 : (2 : K) ≠ 0)
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {c1 c2 a b d c : K} {g : K × K × K × K} (hc : c ≠ 0) (hg : gdet g ≠ 0)
    (hP : P = C c * cubePull
      (C c1 * (C a * X 0 + C b * X 2 + C d) * (C a * X 5 + C b * X 7 + C d) +
       C c2 * (C a * X 1 + C b * X 4 + C d) * (C a * X 3 + C b * X 6 + C d))
      (fun _ ↦ g)) :
    IrrClass P := by
  have _ := hc
  set L0 := (C a * X 0 + C b * X 2 + C d : MvPolynomial (Fin 8) K)
  set L1 := (C a * X 5 + C b * X 7 + C d : MvPolynomial (Fin 8) K)
  set L2 := (C a * X 1 + C b * X 4 + C d : MvPolynomial (Fin 8) K)
  set L3 := (C a * X 3 + C b * X 6 + C d : MvPolynomial (Fin 8) K)
  set R0 : MvPolynomial (Fin 8) K := C c1 * L0 * L1 + C c2 * L2 * L3
  have hLdeg : ∀ (i j : Fin 8) (v : Fin 8),
      (C a * X i + C b * X j + C d : MvPolynomial (Fin 8) K).degreeOf v ≤
        if v = i ∨ v = j then 1 else 0 := fun i j v ↦ by
    refine (degreeOf_add_le v _ _).trans (max_le ?_ (by rw [degreeOf_C]; exact Nat.zero_le _))
    refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_C_mul_le (X i) v a).trans ?_
      rw [degreeOf_X]; split_ifs <;> simp_all
    · refine (degreeOf_C_mul_le (X j) v b).trans ?_
      rw [degreeOf_X]; split_ifs <;> simp_all
  have hR0_MA : PolyMA R0 := fun v ↦ by
    refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le v _ _).trans ?_
      have h0 : (C c1 * L0).degreeOf v ≤ if v = 0 ∨ v = 2 then 1 else 0 :=
        (degreeOf_C_mul_le L0 v c1).trans (hLdeg 0 2 v)
      have h1 : L1.degreeOf v ≤ if v = 5 ∨ v = 7 then 1 else 0 := hLdeg 5 7 v
      by_cases h02 : v = 0 ∨ v = 2
      · have h57 : ¬(v = 5 ∨ v = 7) := by rcases h02 with rfl | rfl <;> decide
        simp only [h02, ↓reduceIte] at h0; simp only [h57, ↓reduceIte] at h1; omega
      · simp only [h02, ↓reduceIte] at h0; split_ifs at h1 <;> omega
    · refine (degreeOf_mul_le v _ _).trans ?_
      have h2' : (C c2 * L2).degreeOf v ≤ if v = 1 ∨ v = 4 then 1 else 0 :=
        (degreeOf_C_mul_le L2 v c2).trans (hLdeg 1 4 v)
      have h3 : L3.degreeOf v ≤ if v = 3 ∨ v = 6 then 1 else 0 := hLdeg 3 6 v
      by_cases h14 : v = 1 ∨ v = 4
      · have h36 : ¬(v = 3 ∨ v = 6) := by rcases h14 with rfl | rfl <;> decide
        simp only [h14, ↓reduceIte] at h2'; simp only [h36, ↓reduceIte] at h3; omega
      · simp only [h14, ↓reduceIte] at h2'; split_ifs at h3 <;> omega
  have hR0_deg : R0.totalDegree ≤ 2 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · calc (C c1 * L0 * L1).totalDegree
          ≤ (C c1 * L0).totalDegree + L1.totalDegree := totalDegree_mul _ _
        _ ≤ (0 + 1) + 1 := by
            gcongr
            · exact (totalDegree_mul _ _).trans
                (by rw [totalDegree_C]; gcongr; exact totalDegree_lin3 a b d 0 2)
            · exact totalDegree_lin3 a b d 5 7
        _ = 2 := by norm_num
    · calc (C c2 * L2 * L3).totalDegree
          ≤ (C c2 * L2).totalDegree + L3.totalDegree := totalDegree_mul _ _
        _ ≤ (0 + 1) + 1 := by
            gcongr
            · exact (totalDegree_mul _ _).trans
                (by rw [totalDegree_C]; gcongr; exact totalDegree_lin3 a b d 1 4)
            · exact totalDegree_lin3 a b d 3 6
        _ = 2 := by norm_num
  have hpull : cubePull P (fun _ ↦ gadj g) = C (c * gdet g ^ 8) * R0 := by
    rw [hP, cubePull_C_mul, cubePull_cubePull hR0_MA]
    have hmul : (fun _ : Fin 8 ↦ gmul g (gadj g)) = fun _ ↦ (gdet g, 0, 0, gdet g) := by
      funext _; exact gmul_gadj g
    rw [hmul, cubePull_scalar_all hR0_MA]
    simp only [prod_const, card_univ, Fintype.card_fin, ← mul_assoc, ← C_mul]
  have hd : (cubePull P (fun _ ↦ gadj g)).totalDegree ≤ 2 := by
    rw [hpull]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hR0_deg)
  exact irrClass_of_mobius_totalDegree_le_two h2 hirr hMA hvars hGA (by rwa [gdet_gadj]) hd

/-- **Rank-7 torus invariant space (complementary binomial orbits)**: any irreducible full-support
multi-affine GA member of the common Möbius orbit of `a ∏_{v ∈ S} X_v + b ∏_{v ∉ S} X_v` lies in
`IrrClass`. -/
theorem irrClass_of_torusRank7Inv [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (S : Finset (Fin 8)) {a b c : K} {g : K × K × K × K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hg : gdet g ≠ 0)
    (hP : P = C c * cubePull (C a * (∏ v ∈ S, X v) + C b * (∏ v ∈ Sᶜ, X v)) (fun _ ↦ g)) :
    IrrClass P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  set R0 : MvPolynomial (Fin 8) K := C a * (∏ v ∈ S, X v) + C b * (∏ v ∈ Sᶜ, X v)
  have hprod_MA : ∀ T : Finset (Fin 8), PolyMA (∏ v ∈ T, (X v : MvPolynomial (Fin 8) K)) := by
    intro T v
    refine (degreeOf_prod_le v T _).trans ?_
    by_cases hv : v ∈ T
    · rw [Finset.sum_eq_single v]
      · simp []
      · intro w _ hwv; simp [degreeOf_X, Ne.symm hwv]
      · intro h; exact absurd hv h
    · rw [Finset.sum_eq_zero fun w hw ↦ by
        simp [degreeOf_X, show v ≠ w from fun h ↦ hv (h ▸ hw)]]
      exact Nat.zero_le _
  have hR0_MA : PolyMA R0 := fun v ↦
    (degreeOf_add_le v _ _).trans
      (max_le ((degreeOf_C_mul_le _ v a).trans (hprod_MA S v))
        ((degreeOf_C_mul_le _ v b).trans (hprod_MA Sᶜ v)))
  have hpull : cubePull P (fun _ ↦ gadj g) = C (c * gdet g ^ 8) * R0 := by
    rw [hP, cubePull_C_mul, cubePull_cubePull hR0_MA]
    have hmul : (fun _ : Fin 8 ↦ gmul g (gadj g)) = fun _ ↦ (gdet g, 0, 0, gdet g) := by
      funext _; exact gmul_gadj g
    rw [hmul, cubePull_scalar_all hR0_MA]
    simp only [prod_const, card_univ, Fintype.card_fin, ← mul_assoc, ← C_mul]
  have hcg : c * gdet g ^ 8 ≠ 0 := mul_ne_zero hc (pow_ne_zero 8 hg)
  have hGA_pull : GenericAgree (evalP (cubePull P (fun _ ↦ gadj g))) :=
    genericAgree_cubePull_const_of_irrFull hirr hMA hvars hGA (by rwa [gdet_gadj])
  rw [hpull] at hGA_pull
  have hGA_R0 : GenericAgree (evalP R0) :=
    (genericAgree_iff_of_u0DeclEquiv (O2SepLevelTwist.u0DeclEquiv_C_mul hR0_MA hcg)).mpr hGA_pull
  have hIrr_R0 : IrrClass R0 := irrClass_of_complementary_binomial S ha hb hGA_R0
  have hIrr_pull : IrrClass (cubePull P (fun _ ↦ gadj g)) := by
    rw [hpull]
    obtain ⟨rep, hrep, hU⟩ := hIrr_R0
    exact ⟨rep, hrep, Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (O2SepLevelTwist.u0DeclEquiv_C_mul hR0_MA hcg)) hU⟩
  exact (irrClass_iff_cubePull_const_of_irrFull hirr hMA hvars hGA (by rwa [gdet_gadj])).mp hIrr_pull

/-! ## Universal G5: Level-Twisted `SL₂(even) × SL₂(odd)` Invariant Space (`sBKP^γ`) -/

/-- The two `SL₂(even)` invariants on `(X₀, X₄, X₅, X₆)`. -/
def sbkpE1 : MvPolynomial (Fin 8) K := (X 0 - X 4) * (X 5 - X 6)
def sbkpE2 : MvPolynomial (Fin 8) K := (X 0 - X 5) * (X 4 - X 6)

/-- The two `SL₂(odd)` invariants on `(X₁, X₂, X₃, X₇)`. -/
def sbkpO1 : MvPolynomial (Fin 8) K := (X 1 - X 2) * (X 3 - X 7)
def sbkpO2 : MvPolynomial (Fin 8) K := (X 1 - X 3) * (X 2 - X 7)

/-- The 4-dimensional `SL₂(even) × SL₂(odd)` invariant space. -/
def sbkpSpace (c11 c12 c21 c22 : K) : MvPolynomial (Fin 8) K :=
  C c11 * sbkpE1 * sbkpO1 + C c12 * sbkpE1 * sbkpO2 +
  C c21 * sbkpE2 * sbkpO1 + C c22 * sbkpE2 * sbkpO2

private theorem eval_sbkpSpace (c11 c12 c21 c22 : K) (x : Fin 8 → K) :
    evalP (sbkpSpace c11 c12 c21 c22) x =
      (c11 * ((x 0 - x 4) * (x 5 - x 6)) + c21 * ((x 0 - x 5) * (x 4 - x 6))) *
        ((x 1 - x 2) * (x 3 - x 7)) +
      (c12 * ((x 0 - x 4) * (x 5 - x 6)) + c22 * ((x 0 - x 5) * (x 4 - x 6))) *
        ((x 1 - x 3) * (x 2 - x 7)) := by
  simp only [evalP, sbkpSpace, sbkpE1, sbkpE2, sbkpO1, sbkpO2, map_add, map_mul, map_sub,
    eval_C, eval_X]
  ring

theorem polyMA_sbkpSpace (c11 c12 c21 c22 : K) : PolyMA (sbkpSpace c11 c12 c21 c22) := by
  have hsub : ∀ i j v : Fin 8, (X i - X j : MvPolynomial (Fin 8) K).degreeOf v ≤
      if v = i ∨ v = j then 1 else 0 := fun i j v ↦ by
    refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
    · by_cases hvi : v = i <;> simp [degreeOf_X, hvi]
    · by_cases hvj : v = j <;> simp [degreeOf_X, hvj]
  have hE1 : ∀ v : Fin 8, (sbkpE1 : MvPolynomial (Fin 8) K).degreeOf v ≤
      if v = 0 ∨ v = 4 ∨ v = 5 ∨ v = 6 then 1 else 0 := fun v ↦ by
    refine (degreeOf_mul_le v _ _).trans ?_
    have h1 := hsub 0 4 v; have h2 := hsub 5 6 v
    fin_cases v <;> simp at h1 h2 ⊢ <;> omega
  have hE2 : ∀ v : Fin 8, (sbkpE2 : MvPolynomial (Fin 8) K).degreeOf v ≤
      if v = 0 ∨ v = 4 ∨ v = 5 ∨ v = 6 then 1 else 0 := fun v ↦ by
    refine (degreeOf_mul_le v _ _).trans ?_
    have h1 := hsub 0 5 v; have h2 := hsub 4 6 v
    fin_cases v <;> simp at h1 h2 ⊢ <;> omega
  have hO1 : ∀ v : Fin 8, (sbkpO1 : MvPolynomial (Fin 8) K).degreeOf v ≤
      if v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 7 then 1 else 0 := fun v ↦ by
    refine (degreeOf_mul_le v _ _).trans ?_
    have h1 := hsub 1 2 v; have h2 := hsub 3 7 v
    fin_cases v <;> simp at h1 h2 ⊢ <;> omega
  have hO2 : ∀ v : Fin 8, (sbkpO2 : MvPolynomial (Fin 8) K).degreeOf v ≤
      if v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 7 then 1 else 0 := fun v ↦ by
    refine (degreeOf_mul_le v _ _).trans ?_
    have h1 := hsub 1 3 v; have h2 := hsub 2 7 v
    fin_cases v <;> simp at h1 h2 ⊢ <;> omega
  intro v
  have hterm : ∀ (c : K) (E O : MvPolynomial (Fin 8) K),
      E.degreeOf v ≤ (if v = 0 ∨ v = 4 ∨ v = 5 ∨ v = 6 then 1 else 0) →
      O.degreeOf v ≤ (if v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 7 then 1 else 0) →
      (C c * E * O).degreeOf v ≤ 1 := fun c E O hE hO ↦ by
    refine (degreeOf_mul_le v _ _).trans ?_
    have hCE : (C c * E).degreeOf v ≤ (if v = 0 ∨ v = 4 ∨ v = 5 ∨ v = 6 then 1 else 0) :=
      (degreeOf_C_mul_le E v c).trans hE
    by_cases he : v = 0 ∨ v = 4 ∨ v = 5 ∨ v = 6
    · have ho : ¬(v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 7) := by
        rcases he with rfl | rfl | rfl | rfl <;> decide
      simp only [he, ↓reduceIte] at hCE; simp only [ho, ↓reduceIte] at hO; omega
    · simp only [he, ↓reduceIte] at hCE; split_ifs at hO <;> omega
  unfold sbkpSpace
  refine (degreeOf_add_le v _ _).trans (max_le ?_ (hterm c22 _ _ (hE2 v) (hO2 v)))
  refine (degreeOf_add_le v _ _).trans (max_le ?_ (hterm c21 _ _ (hE2 v) (hO1 v)))
  exact (degreeOf_add_le v _ _).trans (max_le (hterm c11 _ _ (hE1 v) (hO1 v))
    (hterm c12 _ _ (hE1 v) (hO2 v)))

/-- Exact identification of `sBKPc 0` inside `sbkpSpace`. -/
theorem sBKPc_zero_eq_sbkpSpace [Infinite K] :
    (sBKPc (0 : K) : MvPolynomial (Fin 8) K) = sbkpSpace 0 (-1) 1 0 := by
  refine MvPolynomial.funext fun x ↦ ?_
  have h1 : eval x (sBKPc (0 : K)) = eval x (sBKPγ ((1, 0, 0, 1) : K × K × K × K)) := by
    rw [sBKPγ_one]
  rw [h1, eval_sBKPγ]
  have h2 := eval_sbkpSpace (0 : K) (-1) 1 0 x
  simp only [evalP] at h2
  rw [h2]; ring

/-- Irreducibility of `sbkpSpace c11 c12 c21 c22` forces `c11 * c22 - c12 * c21 ≠ 0`. -/
theorem det_ne_zero_of_irreducible_sbkpSpace [Infinite K] {c11 c12 c21 c22 : K}
    (hirr : Irreducible (sbkpSpace c11 c12 c21 c22)) :
    c11 * c22 - c12 * c21 ≠ 0 := by
  intro hdet
  have hE_not_unit : ∀ u v : K, ¬ IsUnit (C u * sbkpE1 + C v * sbkpE2 : MvPolynomial (Fin 8) K) := by
    intro u v hu
    have h0 : (C u * sbkpE1 + C v * sbkpE2 : MvPolynomial (Fin 8) K).vars = ∅ :=
      vars_eq_empty_of_isUnit hu
    have hc := eq_C_of_vars_empty h0
    have h0_ev : eval (fun _ ↦ (0 : K)) (C u * sbkpE1 + C v * sbkpE2) = 0 := by
      simp [sbkpE1, sbkpE2]
    have hconst : (C u * sbkpE1 + C v * sbkpE2 : MvPolynomial (Fin 8) K).coeff 0 = 0 := by
      have := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) hc
      rw [h0_ev, eval_C] at this
      exact this.symm
    rw [hconst] at hc
    exact hu.ne_zero (by rwa [map_zero] at hc)
  have hO_not_unit : ∀ u v : K, ¬ IsUnit (C u * sbkpO1 + C v * sbkpO2 : MvPolynomial (Fin 8) K) := by
    intro u v hu
    have h0 : (C u * sbkpO1 + C v * sbkpO2 : MvPolynomial (Fin 8) K).vars = ∅ :=
      vars_eq_empty_of_isUnit hu
    have hc := eq_C_of_vars_empty h0
    have h0_ev : eval (fun _ ↦ (0 : K)) (C u * sbkpO1 + C v * sbkpO2) = 0 := by
      simp [sbkpO1, sbkpO2]
    have hconst : (C u * sbkpO1 + C v * sbkpO2 : MvPolynomial (Fin 8) K).coeff 0 = 0 := by
      have := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) hc
      rw [h0_ev, eval_C] at this
      exact this.symm
    rw [hconst] at hc
    exact hu.ne_zero (by rwa [map_zero] at hc)
  have hfac : ∃ u v p q : K,
      sbkpSpace c11 c12 c21 c22 = (C u * sbkpE1 + C v * sbkpE2) * (C p * sbkpO1 + C q * sbkpO2) := by
    by_cases h11 : c11 ≠ 0
    · refine ⟨1, c21 / c11, c11, c12, ?_⟩
      simp only [sbkpSpace]
      have h22 : c22 = (c21 / c11) * c12 := by
        field_simp [h11]; linear_combination hdet
      have h1 : (C (c21 / c11) * C c11 : MvPolynomial (Fin 8) K) = C c21 := by
        rw [← C_mul, div_mul_cancel₀ _ h11]
      have h2 : (C (c21 / c11) * C c12 : MvPolynomial (Fin 8) K) = C c22 := by
        rw [← C_mul, ← h22]
      rw [map_one, one_mul]
      linear_combination -(sbkpE2 * sbkpO1) * h1 - (sbkpE2 * sbkpO2) * h2
    · push Not at h11
      by_cases h12 : c12 ≠ 0
      · have h21 : c21 = 0 :=
          (mul_eq_zero.mp (by rw [h11, zero_mul, zero_sub, neg_eq_zero] at hdet; exact hdet)).resolve_left h12
        refine ⟨c12, c22, 0, 1, ?_⟩
        simp only [sbkpSpace, h11, h21, map_zero, map_one, zero_mul, zero_add]; ring
      · push Not at h12
        refine ⟨0, 1, c21, c22, ?_⟩
        simp only [sbkpSpace, h11, h12, map_zero, map_one, zero_mul, zero_add]; ring
  obtain ⟨u, v, p, q, hEq⟩ := hfac
  rcases hirr.isUnit_or_isUnit hEq with hu | hv
  · exact hE_not_unit u v hu
  · exact hO_not_unit p q hv

/-- Symmetry of `sbkpSpace` under corner reversal `revPoly`: transposes the coefficient matrix. -/
theorem revPoly_sbkpSpace (c11 c12 c21 c22 : K) :
    revPoly (sbkpSpace c11 c12 c21 c22) = sbkpSpace c11 c21 c12 c22 := by
  simp only [revPoly, sbkpSpace, sbkpE1, sbkpE2, sbkpO1, sbkpO2, map_add, map_mul, map_sub,
    rename_C, rename_X]
  have r0 : Fin.rev (0 : Fin 8) = 7 := rfl
  have r1 : Fin.rev (1 : Fin 8) = 6 := rfl
  have r2 : Fin.rev (2 : Fin 8) = 5 := rfl
  have r3 : Fin.rev (3 : Fin 8) = 4 := rfl
  have r4 : Fin.rev (4 : Fin 8) = 3 := rfl
  have r5 : Fin.rev (5 : Fin 8) = 2 := rfl
  have r6 : Fin.rev (6 : Fin 8) = 1 := rfl
  have r7 : Fin.rev (7 : Fin 8) = 0 := rfl
  rw [r0, r1, r2, r3, r4, r5, r6, r7]
  ring

/-- Symmetry of `sbkpSpace` under `Symmetry.gen 2`: acts by `A · C · Aᵀ` where `A = [[1,0],[-1,-1]]`. -/
theorem rename_gen_two_sbkpSpace (c11 c12 c21 c22 : K) :
    rename (Symmetry.gen 2) (sbkpSpace c11 c12 c21 c22) =
      sbkpSpace c11 (-c11 - c12) (-c11 - c21) (c11 + c12 + c21 + c22) := by
  simp only [sbkpSpace, sbkpE1, sbkpE2, sbkpO1, sbkpO2, map_add, map_mul, map_sub, map_neg,
    rename_C, rename_X]
  have g0 : Symmetry.gen 2 (0 : Fin 8) = 0 := by decide
  have g1 : Symmetry.gen 2 (1 : Fin 8) = 3 := by decide
  have g2 : Symmetry.gen 2 (2 : Fin 8) = 2 := by decide
  have g3 : Symmetry.gen 2 (3 : Fin 8) = 1 := by decide
  have g4 : Symmetry.gen 2 (4 : Fin 8) = 6 := by decide
  have g5 : Symmetry.gen 2 (5 : Fin 8) = 5 := by decide
  have g6 : Symmetry.gen 2 (6 : Fin 8) = 4 := by decide
  have g7 : Symmetry.gen 2 (7 : Fin 8) = 7 := by decide
  rw [g0, g1, g2, g3, g4, g5, g6, g7]
  ring

/-- Explicit evaluation of `cubePull (sbkpSpace ...) (ltMu γ)` at any `x : Fin 8 → K`. -/
private theorem eval_cubePull_sbkpSpace_ltMu [Infinite K] (c11 c12 c21 c22 : K)
    {a b c d : K} (hdet : a * d - b * c ≠ 0) (x : Fin 8 → K) :
    evalP (cubePull (sbkpSpace c11 c12 c21 c22) (ltMu (a, b, c, d))) x =
      (c11 * (((d * x 0 - b) - (-c * x 0 + a) * x 4) * (x 5 - x 6)) +
       c21 * (((d * x 0 - b) - (-c * x 0 + a) * x 5) * (x 4 - x 6))) *
        ((x 1 - x 2) * (x 3 * (c * x 7 + d) - (a * x 7 + b))) +
      (c12 * (((d * x 0 - b) - (-c * x 0 + a) * x 4) * (x 5 - x 6)) +
       c22 * (((d * x 0 - b) - (-c * x 0 + a) * x 5) * (x 4 - x 6))) *
        ((x 1 - x 3) * (x 2 * (c * x 7 + d) - (a * x 7 + b))) := by
  set R := sbkpSpace c11 c12 c21 c22
  set F : MvPolynomial (Fin 8) K :=
    (C c11 * (((C d * X 0 - C b) - (-C c * X 0 + C a) * X 4) * (X 5 - X 6)) +
     C c21 * (((C d * X 0 - C b) - (-C c * X 0 + C a) * X 5) * (X 4 - X 6))) *
      ((X 1 - X 2) * (X 3 * (C c * X 7 + C d) - (C a * X 7 + C b))) +
    (C c12 * (((C d * X 0 - C b) - (-C c * X 0 + C a) * X 4) * (X 5 - X 6)) +
     C c22 * (((C d * X 0 - C b) - (-C c * X 0 + C a) * X 5) * (X 4 - X 6))) *
      ((X 1 - X 3) * (X 2 * (C c * X 7 + C d) - (C a * X 7 + C b)))
  have hD0_ne : (-C c * X 0 + C a : MvPolynomial (Fin 8) K) ≠ 0 := by
    intro h0
    have e0 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0
    have e1 := congrArg (MvPolynomial.eval (fun _ ↦ (1 : K))) h0
    simp only [map_add, map_mul, map_neg, eval_C, eval_X, map_zero] at e0 e1
    have ha : a = 0 := by linear_combination e0
    have hc : c = 0 := by linear_combination -e1 + ha
    exact hdet (by simp [ha, hc])
  have hD7_ne : (C c * X 7 + C d : MvPolynomial (Fin 8) K) ≠ 0 := by
    intro h0
    have e0 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0
    have e1 := congrArg (MvPolynomial.eval (fun _ ↦ (1 : K))) h0
    simp only [map_add, map_mul, eval_C, eval_X, map_zero] at e0 e1
    have hd : d = 0 := by linear_combination e0
    have hc : c = 0 := by linear_combination e1 - hd
    exact hdet (by simp [hd, hc])
  have hprod0 : (cubePull R (ltMu (a, b, c, d)) - F) *
      ((-C c * X 0 + C a) * (C c * X 7 + C d)) = 0 := by
    refine MvPolynomial.funext fun y ↦ ?_
    simp only [map_mul, map_sub, map_add, map_neg, eval_C, eval_X, map_zero]
    by_cases hd0 : -c * y 0 + a = 0
    · rw [hd0, zero_mul, mul_zero]
    by_cases hd7 : c * y 7 + d = 0
    · rw [hd7, mul_zero, mul_zero]
    have hmul0 : eval y (cubePull R (ltMu (a, b, c, d))) = eval y F := by
      have hden_ne : ∀ j : Fin 8, (ltMu (a, b, c, d) j).2.2.1 * y j + (ltMu (a, b, c, d) j).2.2.2 ≠ 0 := by
        intro j
        fin_cases j <;>
          simp only [ltMu, gadj] <;>
          first | exact hd0 | exact hd7 | simp
      have hR_sum : ∀ z : Fin 8 → K,
          eval z R = ∑ S : Finset (Fin 8), R.coeff (Multiaffine.squarefreeExponent S) * ∏ j ∈ S, z j := by
        intro z
        have hMA := polyMA_sbkpSpace c11 c12 c21 c22
        have hle : ∀ m ∈ R.support, ∀ j : Fin 8, m j ≤ 1 := fun m hm j ↦ by
          have h1 : m j ≤ R.degreeOf j :=
            degreeOf_eq_sup j R ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n j) hm
          exact h1.trans (hMA j)
        conv_lhs => rw [as_sum R, map_sum]
        refine Finset.sum_bij_ne_zero (fun m _ _ ↦ m.support) ?_ ?_ ?_ ?_
        · intro _ _ _; exact mem_univ _
        · intro m1 hm1 _ m2 hm2 _ hsupp
          ext j
          have h1 := hle m1 hm1 j
          have h2 := hle m2 hm2 j
          have hiff : j ∈ m1.support ↔ j ∈ m2.support := by rw [hsupp]
          simp only [Finsupp.mem_support_iff] at hiff
          omega
        · intro S _ hS
          have hne : R.coeff (Multiaffine.squarefreeExponent S) ≠ 0 := left_ne_zero_of_mul hS
          refine ⟨Multiaffine.squarefreeExponent S, mem_support_iff.mpr hne, ?_, ?_⟩
          · rw [eval_monomial, Finsupp.prod]
            have hs : (Multiaffine.squarefreeExponent S).support = S := by
              ext j; simp [Multiaffine.squarefreeExponent]
            rw [hs]
            have h1 : (∏ j ∈ S, z j ^ Multiaffine.squarefreeExponent S j) = ∏ j ∈ S, z j :=
              Finset.prod_congr rfl fun j hj ↦ by simp [Multiaffine.squarefreeExponent, hj]
            rw [h1]; exact hS
          · ext j; simp [Multiaffine.squarefreeExponent]
        · intro m hm _
          have hsq : Multiaffine.squarefreeExponent m.support = m := by
            ext j
            have h1 := hle m hm j
            simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply, Finsupp.mem_support_iff]
            split_ifs <;> omega
          rw [hsq, eval_monomial, Finsupp.prod]
          congr 1
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have h1 := hle m hm j
          have hne := Finsupp.mem_support_iff.mp hj
          rw [show m j = 1 by omega, pow_one]
      have hcp_ev : eval y (cubePull R (ltMu (a, b, c, d))) =
          (∏ j : Fin 8, ((ltMu (a, b, c, d) j).2.2.1 * y j + (ltMu (a, b, c, d) j).2.2.2)) *
            eval (fun j ↦ ((ltMu (a, b, c, d) j).1 * y j + (ltMu (a, b, c, d) j).2.1) /
              ((ltMu (a, b, c, d) j).2.2.1 * y j + (ltMu (a, b, c, d) j).2.2.2)) R := by
        rw [hR_sum, Finset.mul_sum]
        simp only [cubePull, map_sum, map_mul, map_prod, map_add, eval_C, eval_X]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [← Finset.prod_mul_prod_compl S (fun j : Fin 8 ↦ (ltMu (a, b, c, d) j).2.2.1 * y j + (ltMu (a, b, c, d) j).2.2.2)]
        have hS : (∏ j ∈ S, ((ltMu (a, b, c, d) j).2.2.1 * y j + (ltMu (a, b, c, d) j).2.2.2)) *
            (∏ j ∈ S, (((ltMu (a, b, c, d) j).1 * y j + (ltMu (a, b, c, d) j).2.1) /
              ((ltMu (a, b, c, d) j).2.2.1 * y j + (ltMu (a, b, c, d) j).2.2.2))) =
            ∏ j ∈ S, ((ltMu (a, b, c, d) j).1 * y j + (ltMu (a, b, c, d) j).2.1) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ ↦ mul_div_cancel₀ _ (hden_ne j)
        calc R.coeff (Multiaffine.squarefreeExponent S) *
              (∏ j ∈ S, ((ltMu (a, b, c, d) j).1 * y j + (ltMu (a, b, c, d) j).2.1)) *
              (∏ j ∈ Sᶜ, ((ltMu (a, b, c, d) j).2.2.1 * y j + (ltMu (a, b, c, d) j).2.2.2))
            = R.coeff (Multiaffine.squarefreeExponent S) *
              ((∏ j ∈ S, ((ltMu (a, b, c, d) j).2.2.1 * y j + (ltMu (a, b, c, d) j).2.2.2)) *
                (∏ j ∈ S, (((ltMu (a, b, c, d) j).1 * y j + (ltMu (a, b, c, d) j).2.1) /
                  ((ltMu (a, b, c, d) j).2.2.1 * y j + (ltMu (a, b, c, d) j).2.2.2)))) *
              (∏ j ∈ Sᶜ, ((ltMu (a, b, c, d) j).2.2.1 * y j + (ltMu (a, b, c, d) j).2.2.2)) := by rw [hS]
          _ = _ := by ring
      rw [hcp_ev, Fin.prod_univ_eight]
      have hR_ev := eval_sbkpSpace c11 c12 c21 c22
        (fun j ↦ ((ltMu (a, b, c, d) j).1 * y j + (ltMu (a, b, c, d) j).2.1) /
          ((ltMu (a, b, c, d) j).2.2.1 * y j + (ltMu (a, b, c, d) j).2.2.2))
      change _ * evalP R _ = _
      rw [hR_ev]
      have hl0 : ltMu (a, b, c, d) 0 = (d, -b, -c, a) := rfl
      have hl1 : ltMu (a, b, c, d) 1 = (1, 0, 0, 1) := rfl
      have hl2 : ltMu (a, b, c, d) 2 = (1, 0, 0, 1) := rfl
      have hl3 : ltMu (a, b, c, d) 3 = (1, 0, 0, 1) := rfl
      have hl4 : ltMu (a, b, c, d) 4 = (1, 0, 0, 1) := rfl
      have hl5 : ltMu (a, b, c, d) 5 = (1, 0, 0, 1) := rfl
      have hl6 : ltMu (a, b, c, d) 6 = (1, 0, 0, 1) := rfl
      have hl7 : ltMu (a, b, c, d) 7 = (a, b, c, d) := rfl
      simp only [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, one_mul, zero_mul, zero_add, mul_one,
        add_zero, div_one, F, map_add, map_mul, map_sub, map_neg, eval_C, eval_X]
      have he4 : (-c * y 0 + a) * ((d * y 0 + -b) / (-c * y 0 + a) - y 4) =
          (d * y 0 - b) - (-c * y 0 + a) * y 4 := by
        rw [mul_sub, mul_div_cancel₀ _ hd0]; ring
      have he5 : (-c * y 0 + a) * ((d * y 0 + -b) / (-c * y 0 + a) - y 5) =
          (d * y 0 - b) - (-c * y 0 + a) * y 5 := by
        rw [mul_sub, mul_div_cancel₀ _ hd0]; ring
      have ho3 : (c * y 7 + d) * (y 3 - (a * y 7 + b) / (c * y 7 + d)) =
          y 3 * (c * y 7 + d) - (a * y 7 + b) := by
        rw [mul_sub, mul_div_cancel₀ _ hd7]; ring
      have ho2 : (c * y 7 + d) * (y 2 - (a * y 7 + b) / (c * y 7 + d)) =
          y 2 * (c * y 7 + d) - (a * y 7 + b) := by
        rw [mul_sub, mul_div_cancel₀ _ hd7]; ring
      calc (-c * y 0 + a) * (c * y 7 + d) *
            ((c11 * (((d * y 0 + -b) / (-c * y 0 + a) - y 4) * (y 5 - y 6)) +
              c21 * (((d * y 0 + -b) / (-c * y 0 + a) - y 5) * (y 4 - y 6))) *
              ((y 1 - y 2) * (y 3 - (a * y 7 + b) / (c * y 7 + d))) +
             (c12 * (((d * y 0 + -b) / (-c * y 0 + a) - y 4) * (y 5 - y 6)) +
              c22 * (((d * y 0 + -b) / (-c * y 0 + a) - y 5) * (y 4 - y 6))) *
              ((y 1 - y 3) * (y 2 - (a * y 7 + b) / (c * y 7 + d))))
          = (c11 * (((-c * y 0 + a) * ((d * y 0 + -b) / (-c * y 0 + a) - y 4)) * (y 5 - y 6)) +
             c21 * (((-c * y 0 + a) * ((d * y 0 + -b) / (-c * y 0 + a) - y 5)) * (y 4 - y 6))) *
              ((y 1 - y 2) * ((c * y 7 + d) * (y 3 - (a * y 7 + b) / (c * y 7 + d)))) +
            (c12 * (((-c * y 0 + a) * ((d * y 0 + -b) / (-c * y 0 + a) - y 4)) * (y 5 - y 6)) +
             c22 * (((-c * y 0 + a) * ((d * y 0 + -b) / (-c * y 0 + a) - y 5)) * (y 4 - y 6))) *
              ((y 1 - y 3) * ((c * y 7 + d) * (y 2 - (a * y 7 + b) / (c * y 7 + d)))) := by ring
        _ = _ := by rw [he4, he5, ho3, ho2]
    rw [hmul0, sub_self, zero_mul]
  have hEq : cubePull R (ltMu (a, b, c, d)) = F :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_right (mul_ne_zero hD0_ne hD7_ne))
  change eval x (cubePull R (ltMu (a, b, c, d))) = _
  rw [hEq]
  simp only [F, map_add, map_mul, map_sub, map_neg, eval_C, eval_X]

private theorem sbkp_ltMu_face_low [Infinite K] {c11 c12 c21 c22 a b c d : K}
    (hdet : a * d - b * c ≠ 0)
    (a0 a1 a2 a3 a4 a5 a6 : K)
    (ha0 : -c * a0 + a ≠ 0)
    (hsl : slope (evalP (cubePull (sbkpSpace c11 c12 c21 c22) (ltMu (a, b, c, d))))
      (face a0 a1 a2 a3 a4 a5 a6) ≠ 0)
    (hden : c * solve (evalP (cubePull (sbkpSpace c11 c12 c21 c22) (ltMu (a, b, c, d))))
      (face a0 a1 a2 a3 a4 a5 a6) + d ≠ 0) :
    slope (evalP (sbkpSpace c11 c12 c21 c22))
      (face ((d * a0 - b) / (-c * a0 + a)) a1 a2 a3 a4 a5 a6) ≠ 0 ∧
    solve (evalP (sbkpSpace c11 c12 c21 c22))
      (face ((d * a0 - b) / (-c * a0 + a)) a1 a2 a3 a4 a5 a6) =
      (a * solve (evalP (cubePull (sbkpSpace c11 c12 c21 c22) (ltMu (a, b, c, d))))
        (face a0 a1 a2 a3 a4 a5 a6) + b) /
      (c * solve (evalP (cubePull (sbkpSpace c11 c12 c21 c22) (ltMu (a, b, c, d))))
        (face a0 a1 a2 a3 a4 a5 a6) + d) := by
  set R := sbkpSpace c11 c12 c21 c22
  set Q' := cubePull R (ltMu (a, b, c, d))
  have hface_eval : ∀ (u0 u1 u2 u3 u4 u5 u6 u7 : K),
      evalP R (update (face u0 u1 u2 u3 u4 u5 u6) 7 u7) =
        (c11 * ((u0 - u4) * (u5 - u6)) + c21 * ((u0 - u5) * (u4 - u6))) * ((u1 - u2) * (u3 - u7)) +
        (c12 * ((u0 - u4) * (u5 - u6)) + c22 * ((u0 - u5) * (u4 - u6))) * ((u1 - u3) * (u2 - u7)) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7; rw [eval_sbkpSpace]; rfl
  have hQ'_eval : ∀ (u0 u1 u2 u3 u4 u5 u6 u7 : K),
      evalP Q' (update (face u0 u1 u2 u3 u4 u5 u6) 7 u7) =
        (c11 * (((d * u0 - b) - (-c * u0 + a) * u4) * (u5 - u6)) +
         c21 * (((d * u0 - b) - (-c * u0 + a) * u5) * (u4 - u6))) *
          ((u1 - u2) * (u3 * (c * u7 + d) - (a * u7 + b))) +
        (c12 * (((d * u0 - b) - (-c * u0 + a) * u4) * (u5 - u6)) +
         c22 * (((d * u0 - b) - (-c * u0 + a) * u5) * (u4 - u6))) *
          ((u1 - u3) * (u2 * (c * u7 + d) - (a * u7 + b))) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7
    rw [eval_cubePull_sbkpSpace_ltMu c11 c12 c21 c22 hdet]; rfl
  clear_value R Q'
  set ψ0 := (d * a0 - b) / (-c * a0 + a)
  set y' := solve (evalP Q') (face a0 a1 a2 a3 a4 a5 a6)
  have hrel : ∀ w : K,
      evalP Q' (update (face a0 a1 a2 a3 a4 a5 a6) 7 w) =
        (-c * a0 + a) *
          ((c * w + d) * evalP R (update (face ψ0 a1 a2 a3 a4 a5 a6) 7 0) +
           (a * w + b) * slope (evalP R) (face ψ0 a1 a2 a3 a4 a5 a6)) := by
    intro w
    rw [hQ'_eval, slope, hface_eval ψ0 a1 a2 a3 a4 a5 a6 1, hface_eval ψ0 a1 a2 a3 a4 a5 a6 0]
    have h4 : (-c * a0 + a) * (ψ0 - a4) = (d * a0 - b) - (-c * a0 + a) * a4 := by
      simp only [ψ0]; rw [mul_sub, mul_div_cancel₀ _ ha0]
    have h5 : (-c * a0 + a) * (ψ0 - a5) = (d * a0 - b) - (-c * a0 + a) * a5 := by
      simp only [ψ0]; rw [mul_sub, mul_div_cancel₀ _ ha0]
    linear_combination
      -((a1 - a2) * (a3 * (c * w + d) - (a * w + b))) *
        (c11 * (a5 - a6) * h4 + c21 * (a4 - a6) * h5) -
      ((a1 - a3) * (a2 * (c * w + d) - (a * w + b))) *
        (c12 * (a5 - a6) * h4 + c22 * (a4 - a6) * h5)
  have hQ'y' : evalP Q' (update (face a0 a1 a2 a3 a4 a5 a6) 7 y') = 0 := by
    have hlin : evalP Q' (update (face a0 a1 a2 a3 a4 a5 a6) 7 y') =
        evalP Q' (update (face a0 a1 a2 a3 a4 a5 a6) 7 0) +
          y' * slope (evalP Q') (face a0 a1 a2 a3 a4 a5 a6) := by
      rw [slope, hrel y', hrel 1, hrel 0]; ring
    rw [hlin]; simp only [y', solve]; rw [div_mul_cancel₀ _ hsl]; ring
  have hR0_eq : (c * y' + d) * evalP R (update (face ψ0 a1 a2 a3 a4 a5 a6) 7 0) +
      (a * y' + b) * slope (evalP R) (face ψ0 a1 a2 a3 a4 a5 a6) = 0 :=
    (mul_eq_zero.mp (by rw [← hrel y']; exact hQ'y')).resolve_left ha0
  have hRsl_ne : slope (evalP R) (face ψ0 a1 a2 a3 a4 a5 a6) ≠ 0 := by
    intro h0
    have hB0 : evalP R (update (face ψ0 a1 a2 a3 a4 a5 a6) 7 0) = 0 :=
      (mul_eq_zero.mp (by rwa [h0, mul_zero, add_zero] at hR0_eq)).resolve_left hden
    have hQ'sl : slope (evalP Q') (face a0 a1 a2 a3 a4 a5 a6) = 0 := by
      rw [slope, hrel 1, hrel 0, h0, hB0]; ring
    exact hsl hQ'sl
  refine ⟨hRsl_ne, ?_⟩
  rw [solve, div_eq_iff hRsl_ne, div_mul_eq_mul_div, eq_div_iff hden]
  linear_combination -hR0_eq

private theorem sbkp_ltMu_face_up [Infinite K] {c11 c12 c21 c22 a b c d : K}
    (hdet : a * d - b * c ≠ 0)
    (a0 a1 a2 a3 a4 a5 a6 : K)
    (ha4 : c * a4 + d ≠ 0) (ha5 : c * a5 + d ≠ 0) (ha6 : c * a6 + d ≠ 0)
    (hsl : slope (evalP (cubePull (sbkpSpace c11 c12 c21 c22) (ltMu (a, b, c, d))))
      (face a0 a1 a2 a3 a4 a5 a6) ≠ 0)
    (hden : c * solve (evalP (cubePull (sbkpSpace c11 c12 c21 c22) (ltMu (a, b, c, d))))
      (face a0 a1 a2 a3 a4 a5 a6) + d ≠ 0) :
    slope (evalP (sbkpSpace c11 c12 c21 c22))
      (face a0 a1 a2 a3 ((a * a4 + b) / (c * a4 + d))
        ((a * a5 + b) / (c * a5 + d)) ((a * a6 + b) / (c * a6 + d))) ≠ 0 ∧
    solve (evalP (sbkpSpace c11 c12 c21 c22))
      (face a0 a1 a2 a3 ((a * a4 + b) / (c * a4 + d))
        ((a * a5 + b) / (c * a5 + d)) ((a * a6 + b) / (c * a6 + d))) =
      (a * solve (evalP (cubePull (sbkpSpace c11 c12 c21 c22) (ltMu (a, b, c, d))))
        (face a0 a1 a2 a3 a4 a5 a6) + b) /
      (c * solve (evalP (cubePull (sbkpSpace c11 c12 c21 c22) (ltMu (a, b, c, d))))
        (face a0 a1 a2 a3 a4 a5 a6) + d) := by
  set R := sbkpSpace c11 c12 c21 c22
  set Q' := cubePull R (ltMu (a, b, c, d))
  have hface_eval : ∀ (u0 u1 u2 u3 u4 u5 u6 u7 : K),
      evalP R (update (face u0 u1 u2 u3 u4 u5 u6) 7 u7) =
        (c11 * ((u0 - u4) * (u5 - u6)) + c21 * ((u0 - u5) * (u4 - u6))) * ((u1 - u2) * (u3 - u7)) +
        (c12 * ((u0 - u4) * (u5 - u6)) + c22 * ((u0 - u5) * (u4 - u6))) * ((u1 - u3) * (u2 - u7)) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7; rw [eval_sbkpSpace]; rfl
  have hQ'_eval : ∀ (u0 u1 u2 u3 u4 u5 u6 u7 : K),
      evalP Q' (update (face u0 u1 u2 u3 u4 u5 u6) 7 u7) =
        (c11 * (((d * u0 - b) - (-c * u0 + a) * u4) * (u5 - u6)) +
         c21 * (((d * u0 - b) - (-c * u0 + a) * u5) * (u4 - u6))) *
          ((u1 - u2) * (u3 * (c * u7 + d) - (a * u7 + b))) +
        (c12 * (((d * u0 - b) - (-c * u0 + a) * u4) * (u5 - u6)) +
         c22 * (((d * u0 - b) - (-c * u0 + a) * u5) * (u4 - u6))) *
          ((u1 - u3) * (u2 * (c * u7 + d) - (a * u7 + b))) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7
    rw [eval_cubePull_sbkpSpace_ltMu c11 c12 c21 c22 hdet]; rfl
  clear_value R Q'
  set φ4 := (a * a4 + b) / (c * a4 + d)
  set φ5 := (a * a5 + b) / (c * a5 + d)
  set φ6 := (a * a6 + b) / (c * a6 + d)
  set y' := solve (evalP Q') (face a0 a1 a2 a3 a4 a5 a6)
  have hprod_ne : (c * a4 + d) * (c * a5 + d) * (c * a6 + d) ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha4 ha5) ha6
  have hrel : ∀ w : K,
      (a * d - b * c) * evalP Q' (update (face a0 a1 a2 a3 a4 a5 a6) 7 w) =
        (c * a4 + d) * (c * a5 + d) * (c * a6 + d) *
          ((c * w + d) * evalP R (update (face a0 a1 a2 a3 φ4 φ5 φ6) 7 0) +
           (a * w + b) * slope (evalP R) (face a0 a1 a2 a3 φ4 φ5 φ6)) := by
    intro w
    rw [hQ'_eval, slope, hface_eval a0 a1 a2 a3 φ4 φ5 φ6 1, hface_eval a0 a1 a2 a3 φ4 φ5 φ6 0]
    have hE1 : (c * a4 + d) * (c * a5 + d) * (c * a6 + d) * ((a0 - φ4) * (φ5 - φ6)) =
        (a * d - b * c) * (((d * a0 - b) - (-c * a0 + a) * a4) * (a5 - a6)) := by
      simp only [φ4, φ5, φ6]; field_simp [ha4, ha5, ha6]; ring
    have hE2 : (c * a4 + d) * (c * a5 + d) * (c * a6 + d) * ((a0 - φ5) * (φ4 - φ6)) =
        (a * d - b * c) * (((d * a0 - b) - (-c * a0 + a) * a5) * (a4 - a6)) := by
      simp only [φ4, φ5, φ6]; field_simp [ha4, ha5, ha6]; ring
    linear_combination
      -((a1 - a2) * (a3 * (c * w + d) - (a * w + b))) * (c11 * hE1 + c21 * hE2) -
      ((a1 - a3) * (a2 * (c * w + d) - (a * w + b))) * (c12 * hE1 + c22 * hE2)
  have hQ'y' : evalP Q' (update (face a0 a1 a2 a3 a4 a5 a6) 7 y') = 0 := by
    have hlin : (a * d - b * c) * evalP Q' (update (face a0 a1 a2 a3 a4 a5 a6) 7 y') =
        (a * d - b * c) * (evalP Q' (update (face a0 a1 a2 a3 a4 a5 a6) 7 0) +
          y' * slope (evalP Q') (face a0 a1 a2 a3 a4 a5 a6)) := by
      rw [slope, mul_add, mul_left_comm, mul_sub, hrel y', hrel 1, hrel 0]; ring
    have hlin' := mul_left_cancel₀ hdet hlin
    rw [hlin']; simp only [y', solve]; rw [div_mul_cancel₀ _ hsl]; ring
  have hR0_eq : (c * y' + d) * evalP R (update (face a0 a1 a2 a3 φ4 φ5 φ6) 7 0) +
      (a * y' + b) * slope (evalP R) (face a0 a1 a2 a3 φ4 φ5 φ6) = 0 := by
    have h := hrel y'
    rw [hQ'y', mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hprod_ne
  have hRsl_ne : slope (evalP R) (face a0 a1 a2 a3 φ4 φ5 φ6) ≠ 0 := by
    intro h0
    have hB0 : evalP R (update (face a0 a1 a2 a3 φ4 φ5 φ6) 7 0) = 0 :=
      (mul_eq_zero.mp (by rwa [h0, mul_zero, add_zero] at hR0_eq)).resolve_left hden
    have hQ'sl : (a * d - b * c) * slope (evalP Q') (face a0 a1 a2 a3 a4 a5 a6) = 0 := by
      rw [slope, mul_sub, hrel 1, hrel 0, h0, hB0]; ring
    exact hsl ((mul_eq_zero.mp hQ'sl).resolve_left hdet)
  refine ⟨hRsl_ne, ?_⟩
  rw [solve, div_eq_iff hRsl_ne, div_mul_eq_mul_div, eq_div_iff hden]
  linear_combination -hR0_eq

private theorem sbkp_ltMu_B_poles_ne [Infinite K] {Q' : MvPolynomial (Fin 8) K}
    {a b c d : K} (hdet : a * d - b * c ≠ 0)
    (hirr : Irreducible Q') (hQ'MA : PolyMA Q') (hvars : Q'.vars = Finset.univ)
    (hGA : GenericAgree (evalP Q')) :
    regPoly (evalP Q') *
    (-C c * X 0 + C a) *
    (∏ i ∈ ({1, 2, 3, 4} : Finset (Fin 11)), (-C c * X i + C a)) *
    (∏ ℓ : Fin 4, (C c * (-lowerB (evalP Q') ℓ) + C d * lowerA (evalP Q') ℓ)) *
    (∏ i : Fin 4, (C c * (-upperB (evalP Q') i) + C d * upperA (evalP Q') i)) ≠ 0 := by
  classical
  have hQQ' := multiAffine_evalP hQ'MA
  let badS : Finset K := if c = 0 then ∅ else {a / c, -d / c}
  obtain ⟨v, hv_reg, hv_avoid⟩ := poleRich_of_irrFull hirr hQ'MA hvars hGA badS
  intro h0
  let z' : Fin 11 → K := ![v.x, v.x₁, v.x₂, v.x₃, v.x₄, v.x₁₂, v.x₁₃, v.x₁₄, v.x₂₃, v.x₂₄, v.x₃₄]
  have hv_eq : initialOfCoords z' = v := by cases v; rfl
  have hev := congrArg (MvPolynomial.eval z') h0
  simp only [map_mul, map_prod, map_add, map_neg, eval_C, eval_X, map_zero] at hev
  have havoid_psi : ∀ t, t ∈ v.poleValues (evalP Q') → -c * t + a ≠ 0 := by
    intro t ht hzero
    by_cases hc0 : c = 0
    · have ha0 : a = 0 := by simpa [hc0] using hzero
      exact hdet (by simp [hc0, ha0])
    · apply hv_avoid t ht
      simp only [badS, hc0, ↓reduceIte, mem_insert, mem_singleton]
      left; field_simp [hc0]; linear_combination -hzero
  have havoid_phi : ∀ t, t ∈ v.poleValues (evalP Q') → c * t + d ≠ 0 := by
    intro t ht hzero
    by_cases hc0 : c = 0
    · have hd0 : d = 0 := by simpa [hc0] using hzero
      exact hdet (by simp [hc0, hd0])
    · apply hv_avoid t ht
      simp only [badS, hc0, ↓reduceIte, mem_insert, mem_singleton]
      right; field_simp [hc0]; linear_combination hzero
  have hz0 : z' 0 = v.x := rfl
  have hz1 : z' 1 = v.x₁ := rfl
  have hz2 : z' 2 = v.x₂ := rfl
  have hz3 : z' 3 = v.x₃ := rfl
  have hz4 : z' 4 = v.x₄ := rfl
  have h1 : eval z' (regPoly (evalP Q')) ≠ 0 := by
    rw [eval_regPoly_ne_zero_iff hQQ', hv_eq]; exact hv_reg
  have h2 : -c * z' 0 + a ≠ 0 := by
    rw [hz0]; exact havoid_psi v.x (by unfold Initial.poleValues; exact List.mem_cons_self)
  have h3 : ∏ i ∈ ({1, 2, 3, 4} : Finset (Fin 11)), (-c * z' i + a) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · rw [hz1]; exact havoid_psi v.x₁ (by unfold Initial.poleValues; exact List.mem_cons_of_mem _ List.mem_cons_self)
    · rw [hz2]; exact havoid_psi v.x₂ (by unfold Initial.poleValues; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · rw [hz3]; exact havoid_psi v.x₃ (by unfold Initial.poleValues; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · rw [hz4]; exact havoid_psi v.x₄ (by unfold Initial.poleValues; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hreg_parts := (eightSlopeRegular_iff v).mp hv_reg
  have h4 : ∏ ℓ : Fin 4, (c * -eval z' (lowerB (evalP Q') ℓ) + d * eval z' (lowerA (evalP Q') ℓ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ ?_
    rw [eval_lowerA hQQ', eval_lowerB hQQ', hv_eq]
    have hsl := hreg_parts.1 ℓ
    have hmem : solve (evalP Q') (v.lowerFace ℓ) ∈ v.poleValues (evalP Q') := by
      fin_cases ℓ <;> simp [Initial.poleValues, Initial.lowerFace, Initial.x₁₂₃, Initial.x₁₂₄,
        Initial.x₁₃₄, Initial.x₂₃₄]
    have hphi := havoid_phi _ hmem
    rw [solve] at hphi
    have heq : c * -evalP Q' (update (v.lowerFace ℓ) 7 0) + d * slope (evalP Q') (v.lowerFace ℓ) =
        (c * (-evalP Q' (update (v.lowerFace ℓ) 7 0) / slope (evalP Q') (v.lowerFace ℓ)) + d) *
          slope (evalP Q') (v.lowerFace ℓ) := by field_simp
    rw [heq]; exact mul_ne_zero hphi hsl
  have h5 : ∏ i : Fin 4, (c * -eval z' (upperB (evalP Q') i) + d * eval z' (upperA (evalP Q') i)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    have hlow : ∀ k : Fin 3, slope (evalP Q') ((initialOfCoords z').lowerFace (upperLow i k)) ≠ 0 :=
      fun k ↦ by rw [hv_eq]; exact hreg_parts.1 _
    rw [eval_upperA hQQ' z' i hlow, eval_upperB hQQ' z' i hlow, hv_eq]
    have hsl_up := hreg_parts.2 i
    have hprod_low : ∏ k : Fin 3, slope (evalP Q') (v.lowerFace (upperLow i k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ hreg_parts.1 _
    have hmem : solve (evalP Q') (v.upperFace (evalP Q') i) ∈ v.poleValues (evalP Q') := by
      fin_cases i <;> simp [Initial.poleValues, Initial.upperFace, Initial.top₁, Initial.top₂,
        Initial.top₃, Initial.top₄]
    have hphi := havoid_phi _ hmem
    rw [solve] at hphi
    have heq : c * -((∏ k : Fin 3, slope (evalP Q') (v.lowerFace (upperLow i k))) *
          evalP Q' (update (v.upperFace (evalP Q') i) 7 0)) +
        d * ((∏ k : Fin 3, slope (evalP Q') (v.lowerFace (upperLow i k))) *
          slope (evalP Q') (v.upperFace (evalP Q') i)) =
        (∏ k : Fin 3, slope (evalP Q') (v.lowerFace (upperLow i k))) *
          (c * (-evalP Q' (update (v.upperFace (evalP Q') i) 7 0) /
            slope (evalP Q') (v.upperFace (evalP Q') i)) + d) *
          slope (evalP Q') (v.upperFace (evalP Q') i) := by field_simp [hsl_up]
    rw [heq]
    exact mul_ne_zero (mul_ne_zero hprod_low hphi) hsl_up
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5 hev

/-- **Level-twist invariance of `GenericAgree` on `sbkpSpace`**: for ANY `γ ∈ GL₂(K)` (`gdet γ ≠ 0`)
and any irreducible full-support `Q' = cubePull (sbkpSpace c11 c12 c21 c22) (ltMu γ)`,
`GenericAgree (evalP Q')` implies `GenericAgree (evalP (sbkpSpace c11 c12 c21 c22))`. -/
theorem genericAgree_sbkpSpace_of_ltMu [Infinite K] {c11 c12 c21 c22 : K}
    {γ : K × K × K × K} (hγ : gdet γ ≠ 0)
    (hirr : Irreducible (cubePull (sbkpSpace c11 c12 c21 c22) (ltMu γ)))
    (hvars : (cubePull (sbkpSpace c11 c12 c21 c22) (ltMu γ)).vars = Finset.univ)
    (hGA : GenericAgree (evalP (cubePull (sbkpSpace c11 c12 c21 c22) (ltMu γ)))) :
    GenericAgree (evalP (sbkpSpace c11 c12 c21 c22)) := by
  obtain ⟨a, b, c, d⟩ := γ
  have hdet : a * d - b * c ≠ 0 := hγ
  set R := sbkpSpace c11 c12 c21 c22
  set Q' := cubePull R (ltMu (a, b, c, d))
  have hQ'MA : PolyMA Q' := polyMA_cubePull R (ltMu (a, b, c, d))
  have hQQ' := multiAffine_evalP hQ'MA
  let φ (t : K) : K := (a * t + b) / (c * t + d)
  let ψ (t : K) : K := (d * t - b) / (-c * t + a)
  have hface_low : ∀ (a0 a1 a2 a3 a4 a5 a6 : K),
      -c * a0 + a ≠ 0 →
      slope (evalP Q') (face a0 a1 a2 a3 a4 a5 a6) ≠ 0 →
      c * solve (evalP Q') (face a0 a1 a2 a3 a4 a5 a6) + d ≠ 0 →
      slope (evalP R) (face (ψ a0) a1 a2 a3 a4 a5 a6) ≠ 0 ∧
      solve (evalP R) (face (ψ a0) a1 a2 a3 a4 a5 a6) =
        φ (solve (evalP Q') (face a0 a1 a2 a3 a4 a5 a6)) :=
    sbkp_ltMu_face_low hdet
  have hface_up : ∀ (a0 a1 a2 a3 a4 a5 a6 : K),
      c * a4 + d ≠ 0 → c * a5 + d ≠ 0 → c * a6 + d ≠ 0 →
      slope (evalP Q') (face a0 a1 a2 a3 a4 a5 a6) ≠ 0 →
      c * solve (evalP Q') (face a0 a1 a2 a3 a4 a5 a6) + d ≠ 0 →
      slope (evalP R) (face a0 a1 a2 a3 (φ a4) (φ a5) (φ a6)) ≠ 0 ∧
      solve (evalP R) (face a0 a1 a2 a3 (φ a4) (φ a5) (φ a6)) =
        φ (solve (evalP Q') (face a0 a1 a2 a3 a4 a5 a6)) :=
    sbkp_ltMu_face_up hdet
  let B_poles : MvPolynomial (Fin 11) K :=
    regPoly (evalP Q') *
    (-C c * X 0 + C a) *
    (∏ i ∈ ({1, 2, 3, 4} : Finset (Fin 11)), (-C c * X i + C a)) *
    (∏ ℓ : Fin 4, (C c * (-lowerB (evalP Q') ℓ) + C d * lowerA (evalP Q') ℓ)) *
    (∏ i : Fin 4, (C c * (-upperB (evalP Q') i) + C d * upperA (evalP Q') i))
  have hB_ne : B_poles ≠ 0 := sbkp_ltMu_B_poles_ne hdet hirr hQ'MA hvars hGA
  clear_value R Q'
  have hψφ : ∀ t : K, c * t + d ≠ 0 → -c * φ t + a ≠ 0 ∧ ψ (φ t) = t := by
    intro t ht
    have h1 : -c * φ t + a = (a * d - b * c) / (c * t + d) := by
      simp only [φ]; rw [eq_div_iff ht, add_mul, mul_assoc, div_mul_cancel₀ _ ht]; ring
    have hne : -c * φ t + a ≠ 0 := by rw [h1]; exact div_ne_zero hdet ht
    refine ⟨hne, ?_⟩
    simp only [ψ, h1]
    have hnum : d * φ t - b = t * (a * d - b * c) / (c * t + d) := by
      simp only [φ]; rw [eq_div_iff ht, sub_mul, mul_assoc, div_mul_cancel₀ _ ht]; ring
    rw [hnum, div_div_div_cancel_right₀ ht, mul_div_cancel_right₀ t hdet]
  have hφψ : ∀ t : K, -c * t + a ≠ 0 → c * ψ t + d ≠ 0 ∧ φ (ψ t) = t := by
    intro t ht
    have h1 : c * ψ t + d = (a * d - b * c) / (-c * t + a) := by
      simp only [ψ]; rw [eq_div_iff ht, add_mul, mul_assoc, div_mul_cancel₀ _ ht]; ring
    have hne : c * ψ t + d ≠ 0 := by rw [h1]; exact div_ne_zero hdet ht
    refine ⟨hne, ?_⟩
    simp only [φ, h1]
    have hnum : a * ψ t + b = t * (a * d - b * c) / (-c * t + a) := by
      simp only [ψ]; rw [eq_div_iff ht, add_mul, mul_assoc, div_mul_cancel₀ _ ht]; ring
    rw [hnum, div_div_div_cancel_right₀ ht, mul_div_cancel_right₀ t hdet]
  -- For EVERY `z'` with `eval z' B_poles ≠ 0`, `z := update z' 0 (ψ (z' 0))` is `EightSlopeRegular (evalP R)`
  -- and satisfies `Agree (evalP R)`!
  have hgood : ∀ z' : Fin 11 → K, eval z' B_poles ≠ 0 →
      (initialOfCoords (update z' 0 (ψ (z' 0)))).EightSlopeRegular (evalP R) ∧
      (initialOfCoords (update z' 0 (ψ (z' 0)))).Agree (evalP R) := by
    intro z' hz'
    simp only [B_poles, map_mul, map_prod, map_add, map_neg, eval_C, eval_X] at hz'
    have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hz')))
    have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hz')))
    have h4 := right_ne_zero_of_mul (left_ne_zero_of_mul hz')
    have h5 := right_ne_zero_of_mul hz'
    have hESR' : (initialOfCoords z').EightSlopeRegular (evalP Q') :=
      (eval_regPoly_ne_zero_iff hQQ' z').mp h1
    have hreg' := (eightSlopeRegular_iff (initialOfCoords z')).mp hESR'
    have hAgree' : (initialOfCoords z').Agree (evalP Q') := by
      have hc01 := O2Direct.crossPoly_eq_zero_of_genericAgree hQ'MA hGA 0 1
      have hc02 := O2Direct.crossPoly_eq_zero_of_genericAgree hQ'MA hGA 0 2
      have hc03 := O2Direct.crossPoly_eq_zero_of_genericAgree hQ'MA hGA 0 3
      exact (agree_iff_cross_eval hQQ' h1).mpr
        ⟨by rw [hc01, map_zero], by rw [hc02, map_zero], by rw [hc03, map_zero]⟩
    have hlow_den : ∀ ℓ : Fin 4, c * solve (evalP Q') ((initialOfCoords z').lowerFace ℓ) + d ≠ 0 := by
      intro ℓ
      have hℓ := Finset.prod_ne_zero_iff.mp h4 ℓ (mem_univ ℓ)
      rw [eval_lowerA hQQ', eval_lowerB hQQ'] at hℓ
      have hsl := hreg'.1 ℓ
      intro h0; apply hℓ
      rw [solve] at h0
      have := congrArg (· * slope (evalP Q') ((initialOfCoords z').lowerFace ℓ)) h0
      field_simp [hsl] at this
      linear_combination this
    have hup_den : ∀ i : Fin 4, c * solve (evalP Q') ((initialOfCoords z').upperFace (evalP Q') i) + d ≠ 0 := by
      intro i
      have hi := Finset.prod_ne_zero_iff.mp h5 i (mem_univ i)
      have hlow : ∀ k : Fin 3, slope (evalP Q') ((initialOfCoords z').lowerFace (upperLow i k)) ≠ 0 :=
        fun k ↦ hreg'.1 _
      rw [eval_upperA hQQ' z' i hlow, eval_upperB hQQ' z' i hlow] at hi
      have hsl := hreg'.2 i
      intro h0; apply hi
      rw [solve] at h0
      have h1' : c * -evalP Q' (update ((initialOfCoords z').upperFace (evalP Q') i) 7 0) +
          d * slope (evalP Q') ((initialOfCoords z').upperFace (evalP Q') i) = 0 := by
        have := congrArg (· * slope (evalP Q') ((initialOfCoords z').upperFace (evalP Q') i)) h0
        field_simp [hsl] at this
        linear_combination this
      linear_combination (∏ k : Fin 3, slope (evalP Q') ((initialOfCoords z').lowerFace (upperLow i k))) * h1'
    let z : Fin 11 → K := update z' 0 (ψ (z' 0))
    have hlf : ∀ (F : (Fin 8 → K) → K),
        (initialOfCoords z').lowerFace 0 = face (z' 0) (z' 1) (z' 2) (z' 3) (z' 5) (z' 6) (z' 8) ∧
        (initialOfCoords z').lowerFace 1 = face (z' 0) (z' 1) (z' 2) (z' 4) (z' 5) (z' 7) (z' 9) ∧
        (initialOfCoords z').lowerFace 2 = face (z' 0) (z' 1) (z' 3) (z' 4) (z' 6) (z' 7) (z' 10) ∧
        (initialOfCoords z').lowerFace 3 = face (z' 0) (z' 2) (z' 3) (z' 4) (z' 8) (z' 9) (z' 10) :=
      fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩
    have huf : ∀ (F : (Fin 8 → K) → K),
        (initialOfCoords z').upperFace F 0 =
          face (z' 1) (z' 5) (z' 6) (z' 7) ((initialOfCoords z').x₁₂₃ F) ((initialOfCoords z').x₁₂₄ F) ((initialOfCoords z').x₁₃₄ F) ∧
        (initialOfCoords z').upperFace F 1 =
          face (z' 2) (z' 5) (z' 8) (z' 9) ((initialOfCoords z').x₁₂₃ F) ((initialOfCoords z').x₁₂₄ F) ((initialOfCoords z').x₂₃₄ F) ∧
        (initialOfCoords z').upperFace F 2 =
          face (z' 3) (z' 6) (z' 8) (z' 10) ((initialOfCoords z').x₁₂₃ F) ((initialOfCoords z').x₁₃₄ F) ((initialOfCoords z').x₂₃₄ F) ∧
        (initialOfCoords z').upperFace F 3 =
          face (z' 4) (z' 7) (z' 9) (z' 10) ((initialOfCoords z').x₁₂₄ F) ((initialOfCoords z').x₁₃₄ F) ((initialOfCoords z').x₂₃₄ F) :=
      fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩
    have hlf' := hlf (evalP Q')
    have huf' := huf (evalP Q')
    have hl0 := hface_low (z' 0) (z' 1) (z' 2) (z' 3) (z' 5) (z' 6) (z' 8) h2
      (hlf'.1 ▸ hreg'.1 0) (hlf'.1 ▸ hlow_den 0)
    have hl1 := hface_low (z' 0) (z' 1) (z' 2) (z' 4) (z' 5) (z' 7) (z' 9) h2
      (hlf'.2.1 ▸ hreg'.1 1) (hlf'.2.1 ▸ hlow_den 1)
    have hl2 := hface_low (z' 0) (z' 1) (z' 3) (z' 4) (z' 6) (z' 7) (z' 10) h2
      (hlf'.2.2.1 ▸ hreg'.1 2) (hlf'.2.2.1 ▸ hlow_den 2)
    have hl3 := hface_low (z' 0) (z' 2) (z' 3) (z' 4) (z' 8) (z' 9) (z' 10) h2
      (hlf'.2.2.2 ▸ hreg'.1 3) (hlf'.2.2.2 ▸ hlow_den 3)
    have hlow_x : ∀ (F : (Fin 8 → K) → K),
        solve F ((initialOfCoords z').lowerFace 0) = (initialOfCoords z').x₁₂₃ F ∧
        solve F ((initialOfCoords z').lowerFace 1) = (initialOfCoords z').x₁₂₄ F ∧
        solve F ((initialOfCoords z').lowerFace 2) = (initialOfCoords z').x₁₃₄ F ∧
        solve F ((initialOfCoords z').lowerFace 3) = (initialOfCoords z').x₂₃₄ F :=
      fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩
    have hld0 : c * (initialOfCoords z').x₁₂₃ (evalP Q') + d ≠ 0 := (hlow_x (evalP Q')).1 ▸ hlow_den 0
    have hld1 : c * (initialOfCoords z').x₁₂₄ (evalP Q') + d ≠ 0 := (hlow_x (evalP Q')).2.1 ▸ hlow_den 1
    have hld2 : c * (initialOfCoords z').x₁₃₄ (evalP Q') + d ≠ 0 := (hlow_x (evalP Q')).2.2.1 ▸ hlow_den 2
    have hld3 : c * (initialOfCoords z').x₂₃₄ (evalP Q') + d ≠ 0 := (hlow_x (evalP Q')).2.2.2 ▸ hlow_den 3
    have hu0 := hface_up (z' 1) (z' 5) (z' 6) (z' 7)
      ((initialOfCoords z').x₁₂₃ (evalP Q')) ((initialOfCoords z').x₁₂₄ (evalP Q'))
      ((initialOfCoords z').x₁₃₄ (evalP Q'))
      hld0 hld1 hld2 (huf'.1 ▸ hreg'.2 0) (huf'.1 ▸ hup_den 0)
    have hu1 := hface_up (z' 2) (z' 5) (z' 8) (z' 9)
      ((initialOfCoords z').x₁₂₃ (evalP Q')) ((initialOfCoords z').x₁₂₄ (evalP Q'))
      ((initialOfCoords z').x₂₃₄ (evalP Q'))
      hld0 hld1 hld3 (huf'.2.1 ▸ hreg'.2 1) (huf'.2.1 ▸ hup_den 1)
    have hu2 := hface_up (z' 3) (z' 6) (z' 8) (z' 10)
      ((initialOfCoords z').x₁₂₃ (evalP Q')) ((initialOfCoords z').x₁₃₄ (evalP Q'))
      ((initialOfCoords z').x₂₃₄ (evalP Q'))
      hld0 hld2 hld3 (huf'.2.2.1 ▸ hreg'.2 2) (huf'.2.2.1 ▸ hup_den 2)
    have hu3 := hface_up (z' 4) (z' 7) (z' 9) (z' 10)
      ((initialOfCoords z').x₁₂₄ (evalP Q')) ((initialOfCoords z').x₁₃₄ (evalP Q'))
      ((initialOfCoords z').x₂₃₄ (evalP Q'))
      hld1 hld2 hld3 (huf'.2.2.2 ▸ hreg'.2 3) (huf'.2.2.2 ▸ hup_den 3)
    have hz0 : z 0 = ψ (z' 0) := update_self 0 _ z'
    have hz_ne : ∀ i : Fin 11, i ≠ 0 → z i = z' i := fun i hi ↦ update_of_ne hi _ z'
    have hz1 : z 1 = z' 1 := hz_ne 1 (by decide)
    have hz2 : z 2 = z' 2 := hz_ne 2 (by decide)
    have hz3 : z 3 = z' 3 := hz_ne 3 (by decide)
    have hz4 : z 4 = z' 4 := hz_ne 4 (by decide)
    have hz5 : z 5 = z' 5 := hz_ne 5 (by decide)
    have hz6 : z 6 = z' 6 := hz_ne 6 (by decide)
    have hz7 : z 7 = z' 7 := hz_ne 7 (by decide)
    have hz8 : z 8 = z' 8 := hz_ne 8 (by decide)
    have hz9 : z 9 = z' 9 := hz_ne 9 (by decide)
    have hz10 : z 10 = z' 10 := hz_ne 10 (by decide)
    have hz_x123 : (initialOfCoords z).x₁₂₃ (evalP R) = φ ((initialOfCoords z').x₁₂₃ (evalP Q')) := by
      simp only [initialOfCoords, Initial.x₁₂₃, Initial.faceLower₁₂₃, hz0, hz1, hz2, hz3, hz5, hz6, hz8]
      exact hl0.2
    have hz_x124 : (initialOfCoords z).x₁₂₄ (evalP R) = φ ((initialOfCoords z').x₁₂₄ (evalP Q')) := by
      simp only [initialOfCoords, Initial.x₁₂₄, Initial.faceLower₁₂₄, hz0, hz1, hz2, hz4, hz5, hz7, hz9]
      exact hl1.2
    have hz_x134 : (initialOfCoords z).x₁₃₄ (evalP R) = φ ((initialOfCoords z').x₁₃₄ (evalP Q')) := by
      simp only [initialOfCoords, Initial.x₁₃₄, Initial.faceLower₁₃₄, hz0, hz1, hz3, hz4, hz6, hz7, hz10]
      exact hl2.2
    have hz_x234 : (initialOfCoords z).x₂₃₄ (evalP R) = φ ((initialOfCoords z').x₂₃₄ (evalP Q')) := by
      simp only [initialOfCoords, Initial.x₂₃₄, Initial.faceLower₂₃₄, hz0, hz2, hz3, hz4, hz8, hz9, hz10]
      exact hl3.2
    have hESR_z : (initialOfCoords z).EightSlopeRegular (evalP R) := by
      rw [eightSlopeRegular_iff]
      refine ⟨fun ℓ ↦ ?_, fun i ↦ ?_⟩
      · fin_cases ℓ
        · change slope (evalP R) ((initialOfCoords z).faceLower₁₂₃) ≠ 0
          simp only [Initial.faceLower₁₂₃, initialOfCoords, hz0, hz1, hz2, hz3, hz5, hz6, hz8]; exact hl0.1
        · change slope (evalP R) ((initialOfCoords z).faceLower₁₂₄) ≠ 0
          simp only [Initial.faceLower₁₂₄, initialOfCoords, hz0, hz1, hz2, hz4, hz5, hz7, hz9]; exact hl1.1
        · change slope (evalP R) ((initialOfCoords z).faceLower₁₃₄) ≠ 0
          simp only [Initial.faceLower₁₃₄, initialOfCoords, hz0, hz1, hz3, hz4, hz6, hz7, hz10]; exact hl2.1
        · change slope (evalP R) ((initialOfCoords z).faceLower₂₃₄) ≠ 0
          simp only [Initial.faceLower₂₃₄, initialOfCoords, hz0, hz2, hz3, hz4, hz8, hz9, hz10]; exact hl3.1
      · fin_cases i
        · change slope (evalP R) ((initialOfCoords z).faceUpper₁ (evalP R)) ≠ 0
          rw [Initial.faceUpper₁, hz_x123, hz_x124, hz_x134]
          simp only [initialOfCoords, hz1, hz5, hz6, hz7]; exact hu0.1
        · change slope (evalP R) ((initialOfCoords z).faceUpper₂ (evalP R)) ≠ 0
          rw [Initial.faceUpper₂, hz_x123, hz_x124, hz_x234]
          simp only [initialOfCoords, hz2, hz5, hz8, hz9]; exact hu1.1
        · change slope (evalP R) ((initialOfCoords z).faceUpper₃ (evalP R)) ≠ 0
          rw [Initial.faceUpper₃, hz_x123, hz_x134, hz_x234]
          simp only [initialOfCoords, hz3, hz6, hz8, hz10]; exact hu2.1
        · change slope (evalP R) ((initialOfCoords z).faceUpper₄ (evalP R)) ≠ 0
          rw [Initial.faceUpper₄, hz_x124, hz_x134, hz_x234]
          simp only [initialOfCoords, hz4, hz7, hz9, hz10]; exact hu3.1
    refine ⟨hESR_z, ?_⟩
    have ht0 : (initialOfCoords z).top₁ (evalP R) = φ ((initialOfCoords z').top₁ (evalP Q')) := by
      rw [Initial.top₁, Initial.faceUpper₁, hz_x123, hz_x124, hz_x134]
      simp only [initialOfCoords, hz1, hz5, hz6, hz7]; exact hu0.2
    have ht1 : (initialOfCoords z).top₂ (evalP R) = φ ((initialOfCoords z').top₂ (evalP Q')) := by
      rw [Initial.top₂, Initial.faceUpper₂, hz_x123, hz_x124, hz_x234]
      simp only [initialOfCoords, hz2, hz5, hz8, hz9]; exact hu1.2
    have ht2 : (initialOfCoords z).top₃ (evalP R) = φ ((initialOfCoords z').top₃ (evalP Q')) := by
      rw [Initial.top₃, Initial.faceUpper₃, hz_x123, hz_x134, hz_x234]
      simp only [initialOfCoords, hz3, hz6, hz8, hz10]; exact hu2.2
    have ht3 : (initialOfCoords z).top₄ (evalP R) = φ ((initialOfCoords z').top₄ (evalP Q')) := by
      rw [Initial.top₄, Initial.faceUpper₄, hz_x124, hz_x134, hz_x234]
      simp only [initialOfCoords, hz4, hz7, hz9, hz10]; exact hu3.2
    exact ⟨by rw [ht0, ht1, hAgree'.1], by rw [ht0, ht2, hAgree'.2.1], by rw [ht0, ht3, hAgree'.2.2]⟩
  -- Pull `B_poles` back along `z ↦ update z 0 (φ (z 0))` (clearing `(c * X 0 + d)^D`) to get a nonzero
  -- Zariski-open witness polynomial `H` on `z` directly!
  let D := B_poles.degreeOf 0
  let H_pull : MvPolynomial (Fin 11) K :=
    ∑ m ∈ B_poles.support,
      C (B_poles.coeff m) * (C a * X 0 + C b) ^ (m 0) * (C c * X 0 + C d) ^ (D - m 0) *
        ∏ j ∈ m.support.erase 0, (X j : MvPolynomial (Fin 11) K) ^ (m j)
  let H : MvPolynomial (Fin 11) K := H_pull * (C c * X 0 + C d)
  have hH_eval : ∀ z : Fin 11 → K, c * z 0 + d ≠ 0 →
      eval z H_pull = (c * z 0 + d) ^ D * eval (update z 0 (φ (z 0))) B_poles := by
    intro z hz0
    conv_rhs => rw [as_sum B_poles, map_sum, Finset.mul_sum]
    simp only [H_pull, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hle : m 0 ≤ D := by
      rw [show D = B_poles.degreeOf 0 from rfl, degreeOf_eq_sup]
      exact Finset.le_sup (f := fun n : Fin 11 →₀ ℕ ↦ n 0) hm
    simp only [eval_monomial, map_mul, map_pow, map_add, eval_C, eval_X, map_prod]
    have hprod : m.prod (fun j e ↦ update z 0 (φ (z 0)) j ^ e) =
        (φ (z 0)) ^ (m 0) * ∏ j ∈ m.support.erase 0, z j ^ (m j) := by
      rw [Finsupp.prod]
      by_cases h0m : (0 : Fin 11) ∈ m.support
      · rw [← Finset.mul_prod_erase m.support _ h0m, update_self]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
      · have hm0 : m 0 = 0 := not_not.mp (mt Finsupp.mem_support_iff.mpr h0m)
        rw [hm0, pow_zero, one_mul, Finset.erase_eq_of_notMem h0m]
        refine Finset.prod_congr rfl fun j hj ↦
          by rw [update_of_ne (fun h : j = 0 ↦ h0m (h ▸ hj))]
    rw [hprod]
    simp only [φ]
    have hpow : (c * z 0 + d) ^ D = (c * z 0 + d) ^ (D - m 0) * (c * z 0 + d) ^ (m 0) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hcancel : (c * z 0 + d) ^ (m 0) * ((a * z 0 + b) / (c * z 0 + d)) ^ (m 0) =
        (a * z 0 + b) ^ (m 0) := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hz0)]
    rw [hpow]
    linear_combination -(B_poles.coeff m * (c * z 0 + d) ^ (D - m 0) *
      ∏ j ∈ m.support.erase 0, z j ^ m j) * hcancel
  have hH_ne : H ≠ 0 := by
    obtain ⟨z', hz'⟩ := exists_eval_ne_zero_iff.mpr hB_ne
    have h2 : -c * z' 0 + a ≠ 0 := by
      simp only [B_poles, map_mul, map_add, map_neg, eval_C, eval_X] at hz'
      exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hz')))
    let z : Fin 11 → K := update z' 0 (ψ (z' 0))
    have hφ_ok := hφψ (z' 0) h2
    have hcz : c * z 0 + d ≠ 0 := by simpa [z] using hφ_ok.1
    have hupd : update z 0 (φ (z 0)) = z' := by
      funext j
      by_cases hj : j = 0
      · subst hj; simp [z, hφ_ok.2]
      · simp [z, hj]
    intro hH0
    have hev := congrArg (MvPolynomial.eval z) hH0
    simp only [H, map_mul, map_add, eval_C, eval_X, map_zero] at hev
    rw [hH_eval z hcz, hupd] at hev
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero D hcz) hz') hcz hev
  refine ⟨H, hH_ne, fun z hz ↦ ?_⟩
  simp only [H, map_mul, map_add, eval_C, eval_X] at hz
  have hcz : c * z 0 + d ≠ 0 := right_ne_zero_of_mul hz
  have hpull_ne : eval z H_pull ≠ 0 := left_ne_zero_of_mul hz
  rw [hH_eval z hcz] at hpull_ne
  have hB_ok : eval (update z 0 (φ (z 0))) B_poles ≠ 0 := right_ne_zero_of_mul hpull_ne
  have hret : update (update z 0 (φ (z 0))) 0 (ψ ((update z 0 (φ (z 0))) 0)) = z := by
    funext j
    by_cases hj : j = 0
    · subst hj; simp [(hψφ (z 0) hcz).2]
    · simp [hj]
  have hg := hgood (update z 0 (φ (z 0))) hB_ok
  rwa [hret] at hg

/-! ## Explicit `crossPoly` Evaluation Witnesses on `sbkpSpace` -/

private def sFaceA (c11 c12 c21 c22 a0 a1 a2 a3 a4 a5 a6 : K) : K :=
  -(c11 * ((a0 - a4) * (a5 - a6)) + c21 * ((a0 - a5) * (a4 - a6))) * (a1 - a2) -
  (c12 * ((a0 - a4) * (a5 - a6)) + c22 * ((a0 - a5) * (a4 - a6))) * (a1 - a3)

private def sFaceB (c11 c12 c21 c22 a0 a1 a2 a3 a4 a5 a6 : K) : K :=
  (c11 * ((a0 - a4) * (a5 - a6)) + c21 * ((a0 - a5) * (a4 - a6))) * (a1 - a2) * a3 +
  (c12 * ((a0 - a4) * (a5 - a6)) + c22 * ((a0 - a5) * (a4 - a6))) * (a1 - a3) * a2

private def sUpA (c11 c12 c21 c22 a0 a1 a2 a3 n4 d4 n5 d5 n6 d6 : K) : K :=
  -(c11 * ((a0 * d4 - n4) * (n5 * d6 - n6 * d5)) +
    c21 * ((a0 * d5 - n5) * (n4 * d6 - n6 * d4))) * (a1 - a2) -
  (c12 * ((a0 * d4 - n4) * (n5 * d6 - n6 * d5)) +
   c22 * ((a0 * d5 - n5) * (n4 * d6 - n6 * d4))) * (a1 - a3)

private def sUpB (c11 c12 c21 c22 a0 a1 a2 a3 n4 d4 n5 d5 n6 d6 : K) : K :=
  (c11 * ((a0 * d4 - n4) * (n5 * d6 - n6 * d5)) +
   c21 * ((a0 * d5 - n5) * (n4 * d6 - n6 * d4))) * (a1 - a2) * a3 +
  (c12 * ((a0 * d4 - n4) * (n5 * d6 - n6 * d5)) +
   c22 * ((a0 * d5 - n5) * (n4 * d6 - n6 * d4))) * (a1 - a3) * a2

private theorem slope_sbkpSpace_face (c11 c12 c21 c22 a0 a1 a2 a3 a4 a5 a6 : K) :
    slope (evalP (sbkpSpace c11 c12 c21 c22)) (face a0 a1 a2 a3 a4 a5 a6) =
      sFaceA c11 c12 c21 c22 a0 a1 a2 a3 a4 a5 a6 := by
  rw [slope, eval_sbkpSpace, eval_sbkpSpace]
  have h1 : ∀ u7 : K,
      update (face a0 a1 a2 a3 a4 a5 a6) 7 u7 0 = a0 ∧
      update (face a0 a1 a2 a3 a4 a5 a6) 7 u7 1 = a1 ∧
      update (face a0 a1 a2 a3 a4 a5 a6) 7 u7 2 = a2 ∧
      update (face a0 a1 a2 a3 a4 a5 a6) 7 u7 3 = a3 ∧
      update (face a0 a1 a2 a3 a4 a5 a6) 7 u7 4 = a4 ∧
      update (face a0 a1 a2 a3 a4 a5 a6) 7 u7 5 = a5 ∧
      update (face a0 a1 a2 a3 a4 a5 a6) 7 u7 6 = a6 ∧
      update (face a0 a1 a2 a3 a4 a5 a6) 7 u7 7 = u7 :=
    fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [(h1 1).1, (h1 1).2.1, (h1 1).2.2.1, (h1 1).2.2.2.1, (h1 1).2.2.2.2.1,
    (h1 1).2.2.2.2.2.1, (h1 1).2.2.2.2.2.2.1, (h1 1).2.2.2.2.2.2.2,
    (h1 0).1, (h1 0).2.1, (h1 0).2.2.1, (h1 0).2.2.2.1, (h1 0).2.2.2.2.1,
    (h1 0).2.2.2.2.2.1, (h1 0).2.2.2.2.2.2.1, (h1 0).2.2.2.2.2.2.2]
  simp only [sFaceA]; ring

private theorem val0_sbkpSpace_face (c11 c12 c21 c22 a0 a1 a2 a3 a4 a5 a6 : K) :
    evalP (sbkpSpace c11 c12 c21 c22) (update (face a0 a1 a2 a3 a4 a5 a6) 7 0) =
      sFaceB c11 c12 c21 c22 a0 a1 a2 a3 a4 a5 a6 := by
  rw [eval_sbkpSpace]
  have h0 : update (face a0 a1 a2 a3 a4 a5 a6) 7 0 0 = a0 := rfl
  have h1 : update (face a0 a1 a2 a3 a4 a5 a6) 7 0 1 = a1 := rfl
  have h2 : update (face a0 a1 a2 a3 a4 a5 a6) 7 0 2 = a2 := rfl
  have h3 : update (face a0 a1 a2 a3 a4 a5 a6) 7 0 3 = a3 := rfl
  have h4 : update (face a0 a1 a2 a3 a4 a5 a6) 7 0 4 = a4 := rfl
  have h5 : update (face a0 a1 a2 a3 a4 a5 a6) 7 0 5 = a5 := rfl
  have h6 : update (face a0 a1 a2 a3 a4 a5 a6) 7 0 6 = a6 := rfl
  have h7 : update (face a0 a1 a2 a3 a4 a5 a6) 7 0 7 = 0 := rfl
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [sFaceB]; ring

/-- Closed-form polynomial evaluation of `crossPoly (evalP (sbkpSpace ...)) 0 j` at EVERY
`z : Fin 11 → K` (including points where some lower slopes vanish!). -/
private theorem eval_crossPoly_sbkpSpace [Infinite K] {c11 c12 c21 c22 : K}
    (hdet : c11 * c22 - c12 * c21 ≠ 0) (z : Fin 11 → K) :
    let n0 := -sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 8)
    let d0 := sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 8)
    let n1 := -sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 9)
    let d1 := sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 9)
    let n2 := -sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 3) (z 4) (z 6) (z 7) (z 10)
    let d2 := sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 3) (z 4) (z 6) (z 7) (z 10)
    let n3 := -sFaceB c11 c12 c21 c22 (z 0) (z 2) (z 3) (z 4) (z 8) (z 9) (z 10)
    let d3 := sFaceA c11 c12 c21 c22 (z 0) (z 2) (z 3) (z 4) (z 8) (z 9) (z 10)
    let u0n := -sUpB c11 c12 c21 c22 (z 1) (z 5) (z 6) (z 7) n0 d0 n1 d1 n2 d2
    let u0d := sUpA c11 c12 c21 c22 (z 1) (z 5) (z 6) (z 7) n0 d0 n1 d1 n2 d2
    let u1n := -sUpB c11 c12 c21 c22 (z 2) (z 5) (z 8) (z 9) n0 d0 n1 d1 n3 d3
    let u1d := sUpA c11 c12 c21 c22 (z 2) (z 5) (z 8) (z 9) n0 d0 n1 d1 n3 d3
    let u2n := -sUpB c11 c12 c21 c22 (z 3) (z 6) (z 8) (z 10) n0 d0 n2 d2 n3 d3
    let u2d := sUpA c11 c12 c21 c22 (z 3) (z 6) (z 8) (z 10) n0 d0 n2 d2 n3 d3
    let u3n := -sUpB c11 c12 c21 c22 (z 4) (z 7) (z 9) (z 10) n1 d1 n2 d2 n3 d3
    let u3d := sUpA c11 c12 c21 c22 (z 4) (z 7) (z 9) (z 10) n1 d1 n2 d2 n3 d3
    eval z (crossPoly (evalP (sbkpSpace c11 c12 c21 c22)) 0 1) = u1n * u0d - u0n * u1d ∧
    eval z (crossPoly (evalP (sbkpSpace c11 c12 c21 c22)) 0 2) = u2n * u0d - u0n * u2d ∧
    eval z (crossPoly (evalP (sbkpSpace c11 c12 c21 c22)) 0 3) = u3n * u0d - u0n * u3d := by
  set R := sbkpSpace c11 c12 c21 c22
  have hQ := multiAffine_evalP (polyMA_sbkpSpace c11 c12 c21 c22)
  -- Polynomial versions of `sUpA, sUpB` for each upper face `i : Fin 4`:
  let mkUpA (i : Fin 4) : MvPolynomial (Fin 11) K :=
    -(C c11 * ((X (upperRaw i 0) * lowerA (evalP R) (upperLow i 0) -
          (-lowerB (evalP R) (upperLow i 0))) *
        ((-lowerB (evalP R) (upperLow i 1)) * lowerA (evalP R) (upperLow i 2) -
          (-lowerB (evalP R) (upperLow i 2)) * lowerA (evalP R) (upperLow i 1))) +
      C c21 * ((X (upperRaw i 0) * lowerA (evalP R) (upperLow i 1) -
          (-lowerB (evalP R) (upperLow i 1))) *
        ((-lowerB (evalP R) (upperLow i 0)) * lowerA (evalP R) (upperLow i 2) -
          (-lowerB (evalP R) (upperLow i 2)) * lowerA (evalP R) (upperLow i 0)))) *
      (X (upperRaw i 1) - X (upperRaw i 2)) -
    (C c12 * ((X (upperRaw i 0) * lowerA (evalP R) (upperLow i 0) -
          (-lowerB (evalP R) (upperLow i 0))) *
        ((-lowerB (evalP R) (upperLow i 1)) * lowerA (evalP R) (upperLow i 2) -
          (-lowerB (evalP R) (upperLow i 2)) * lowerA (evalP R) (upperLow i 1))) +
      C c22 * ((X (upperRaw i 0) * lowerA (evalP R) (upperLow i 1) -
          (-lowerB (evalP R) (upperLow i 1))) *
        ((-lowerB (evalP R) (upperLow i 0)) * lowerA (evalP R) (upperLow i 2) -
          (-lowerB (evalP R) (upperLow i 2)) * lowerA (evalP R) (upperLow i 0)))) *
      (X (upperRaw i 1) - X (upperRaw i 3))
  let mkUpB (i : Fin 4) : MvPolynomial (Fin 11) K :=
    (C c11 * ((X (upperRaw i 0) * lowerA (evalP R) (upperLow i 0) -
          (-lowerB (evalP R) (upperLow i 0))) *
        ((-lowerB (evalP R) (upperLow i 1)) * lowerA (evalP R) (upperLow i 2) -
          (-lowerB (evalP R) (upperLow i 2)) * lowerA (evalP R) (upperLow i 1))) +
      C c21 * ((X (upperRaw i 0) * lowerA (evalP R) (upperLow i 1) -
          (-lowerB (evalP R) (upperLow i 1))) *
        ((-lowerB (evalP R) (upperLow i 0)) * lowerA (evalP R) (upperLow i 2) -
          (-lowerB (evalP R) (upperLow i 2)) * lowerA (evalP R) (upperLow i 0)))) *
      (X (upperRaw i 1) - X (upperRaw i 2)) * X (upperRaw i 3) +
    (C c12 * ((X (upperRaw i 0) * lowerA (evalP R) (upperLow i 0) -
          (-lowerB (evalP R) (upperLow i 0))) *
        ((-lowerB (evalP R) (upperLow i 1)) * lowerA (evalP R) (upperLow i 2) -
          (-lowerB (evalP R) (upperLow i 2)) * lowerA (evalP R) (upperLow i 1))) +
      C c22 * ((X (upperRaw i 0) * lowerA (evalP R) (upperLow i 1) -
          (-lowerB (evalP R) (upperLow i 1))) *
        ((-lowerB (evalP R) (upperLow i 0)) * lowerA (evalP R) (upperLow i 2) -
          (-lowerB (evalP R) (upperLow i 2)) * lowerA (evalP R) (upperLow i 0)))) *
      (X (upperRaw i 1) - X (upperRaw i 3)) * X (upperRaw i 2)
  -- First show `lowerA (evalP R) ℓ ≠ 0` for every `ℓ : Fin 4` (since `c11, c12, c21, c22` not all 0):
  have hlowA_ne : ∀ ℓ : Fin 4, lowerA (evalP R) ℓ ≠ 0 := by
    intro ℓ h0
    have hcoeff_zero : ∀ a0 a1 a2 a3 a4 a5 a6 : K,
        sFaceA c11 c12 c21 c22 a0 a1 a2 a3 a4 a5 a6 = 0 := by
      intro a0 a1 a2 a3 a4 a5 a6
      let w : Fin 11 → K := fun idx ↦
        if idx = faceMap ℓ 0 then a0
        else if idx = faceMap ℓ 1 then a1
        else if idx = faceMap ℓ 2 then a2
        else if idx = faceMap ℓ 3 then a3
        else if idx = faceMap ℓ 4 then a4
        else if idx = faceMap ℓ 5 then a5
        else if idx = faceMap ℓ 6 then a6
        else 0
      have hev := congrArg (MvPolynomial.eval w) h0
      rw [eval_lowerA hQ, map_zero] at hev
      have hface : (initialOfCoords w).lowerFace ℓ = face a0 a1 a2 a3 a4 a5 a6 := by
        fin_cases ℓ <;> funext j <;> fin_cases j <;>
          simp [w, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
            Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, faceMap]
      rw [hface, slope_sbkpSpace_face] at hev
      exact hev
    have hc11 : c11 = 0 := by
      have := hcoeff_zero 1 1 0 1 0 1 0; simp [sFaceA] at this; exact this
    have hc12 : c12 = 0 := by
      have := hcoeff_zero 1 1 1 0 0 1 0; simp [sFaceA] at this; exact this
    exact hdet (by simp [hc11, hc12])
  -- Prove `upperA (evalP R) i = mkUpA i` and `upperB (evalP R) i = mkUpB i` as polynomials!
  have hupAB : ∀ i : Fin 4, upperA (evalP R) i = mkUpA i ∧ upperB (evalP R) i = mkUpB i := by
    intro i
    let Pden : MvPolynomial (Fin 11) K := ∏ k : Fin 3, lowerA (evalP R) (upperLow i k)
    have hPden_ne : Pden ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hlowA_ne _
    have hA_mul : (upperA (evalP R) i - mkUpA i) * Pden = 0 := by
      refine MvPolynomial.funext fun w ↦ ?_
      simp only [map_mul, map_sub, map_zero]
      by_cases hdw : eval w Pden = 0
      · rw [hdw, mul_zero]
      · have hlow : ∀ k : Fin 3, slope (evalP R) ((initialOfCoords w).lowerFace (upperLow i k)) ≠ 0 := by
          intro k
          have hk := Finset.prod_ne_zero_iff.mp (by simpa [Pden, map_prod] using hdw) k (mem_univ k)
          rwa [eval_lowerA hQ] at hk
        rw [eval_upperA hQ w i hlow]
        have hstep : ∀ (a0 a1 a2 a3 n4 d4 n5 d5 n6 d6 : K), d4 ≠ 0 → d5 ≠ 0 → d6 ≠ 0 →
            d4 * d5 * d6 * sFaceA c11 c12 c21 c22 a0 a1 a2 a3 (n4 / d4) (n5 / d5) (n6 / d6) =
              sUpA c11 c12 c21 c22 a0 a1 a2 a3 n4 d4 n5 d5 n6 d6 := by
          intro a0 a1 a2 a3 n4 d4 n5 d5 n6 d6 hd4 hd5 hd6
          simp only [sFaceA, sUpA]; field_simp [hd4, hd5, hd6]
        have heq : (∏ k : Fin 3, slope (evalP R) ((initialOfCoords w).lowerFace (upperLow i k))) *
            slope (evalP R) ((initialOfCoords w).upperFace (evalP R) i) = eval w (mkUpA i) := by
          have h0 := hlow 0; have h1 := hlow 1; have h2 := hlow 2
          rw [Fin.prod_univ_three]
          fin_cases i
          · change (slope (evalP R) (initialOfCoords w).faceLower₁₂₃ *
              slope (evalP R) (initialOfCoords w).faceLower₁₂₄ *
              slope (evalP R) (initialOfCoords w).faceLower₁₃₄) *
              slope (evalP R) (face (w 1) (w 5) (w 6) (w 7)
                (-evalP R (update (initialOfCoords w).faceLower₁₂₃ 7 0) / slope (evalP R) (initialOfCoords w).faceLower₁₂₃)
                (-evalP R (update (initialOfCoords w).faceLower₁₂₄ 7 0) / slope (evalP R) (initialOfCoords w).faceLower₁₂₄)
                (-evalP R (update (initialOfCoords w).faceLower₁₃₄ 7 0) / slope (evalP R) (initialOfCoords w).faceLower₁₃₄)) =
              eval w (mkUpA 0)
            rw [slope_sbkpSpace_face, hstep]
            · simp only [mkUpA, sUpA, map_sub, map_add, map_mul, map_neg, eval_C, eval_X]
              simp only [show eval w (lowerA (evalP R) (upperLow 0 0)) = slope (evalP R) (initialOfCoords w).faceLower₁₂₃ from eval_lowerA hQ w 0,
                show eval w (lowerA (evalP R) (upperLow 0 1)) = slope (evalP R) (initialOfCoords w).faceLower₁₂₄ from eval_lowerA hQ w 1,
                show eval w (lowerA (evalP R) (upperLow 0 2)) = slope (evalP R) (initialOfCoords w).faceLower₁₃₄ from eval_lowerA hQ w 2,
                show eval w (lowerB (evalP R) (upperLow 0 0)) = evalP R (update (initialOfCoords w).faceLower₁₂₃ 7 0) from eval_lowerB hQ w 0,
                show eval w (lowerB (evalP R) (upperLow 0 1)) = evalP R (update (initialOfCoords w).faceLower₁₂₄ 7 0) from eval_lowerB hQ w 1,
                show eval w (lowerB (evalP R) (upperLow 0 2)) = evalP R (update (initialOfCoords w).faceLower₁₃₄ 7 0) from eval_lowerB hQ w 2]; rfl
            · exact h0
            · exact h1
            · exact h2
          · change (slope (evalP R) (initialOfCoords w).faceLower₁₂₃ *
              slope (evalP R) (initialOfCoords w).faceLower₁₂₄ *
              slope (evalP R) (initialOfCoords w).faceLower₂₃₄) *
              slope (evalP R) (face (w 2) (w 5) (w 8) (w 9)
                (-evalP R (update (initialOfCoords w).faceLower₁₂₃ 7 0) / slope (evalP R) (initialOfCoords w).faceLower₁₂₃)
                (-evalP R (update (initialOfCoords w).faceLower₁₂₄ 7 0) / slope (evalP R) (initialOfCoords w).faceLower₁₂₄)
                (-evalP R (update (initialOfCoords w).faceLower₂₃₄ 7 0) / slope (evalP R) (initialOfCoords w).faceLower₂₃₄)) =
              eval w (mkUpA 1)
            rw [slope_sbkpSpace_face, hstep]
            · simp only [mkUpA, sUpA, map_sub, map_add, map_mul, map_neg, eval_C, eval_X]
              simp only [show eval w (lowerA (evalP R) (upperLow 1 0)) = slope (evalP R) (initialOfCoords w).faceLower₁₂₃ from eval_lowerA hQ w 0,
                show eval w (lowerA (evalP R) (upperLow 1 1)) = slope (evalP R) (initialOfCoords w).faceLower₁₂₄ from eval_lowerA hQ w 1,
                show eval w (lowerA (evalP R) (upperLow 1 2)) = slope (evalP R) (initialOfCoords w).faceLower₂₃₄ from eval_lowerA hQ w 3,
                show eval w (lowerB (evalP R) (upperLow 1 0)) = evalP R (update (initialOfCoords w).faceLower₁₂₃ 7 0) from eval_lowerB hQ w 0,
                show eval w (lowerB (evalP R) (upperLow 1 1)) = evalP R (update (initialOfCoords w).faceLower₁₂₄ 7 0) from eval_lowerB hQ w 1,
                show eval w (lowerB (evalP R) (upperLow 1 2)) = evalP R (update (initialOfCoords w).faceLower₂₃₄ 7 0) from eval_lowerB hQ w 3]; rfl
            · exact h0
            · exact h1
            · exact h2
          · change (slope (evalP R) (initialOfCoords w).faceLower₁₂₃ *
              slope (evalP R) (initialOfCoords w).faceLower₁₃₄ *
              slope (evalP R) (initialOfCoords w).faceLower₂₃₄) *
              slope (evalP R) (face (w 3) (w 6) (w 8) (w 10)
                (-evalP R (update (initialOfCoords w).faceLower₁₂₃ 7 0) / slope (evalP R) (initialOfCoords w).faceLower₁₂₃)
                (-evalP R (update (initialOfCoords w).faceLower₁₃₄ 7 0) / slope (evalP R) (initialOfCoords w).faceLower₁₃₄)
                (-evalP R (update (initialOfCoords w).faceLower₂₃₄ 7 0) / slope (evalP R) (initialOfCoords w).faceLower₂₃₄)) =
              eval w (mkUpA 2)
            rw [slope_sbkpSpace_face, hstep]
            · simp only [mkUpA, sUpA, map_sub, map_add, map_mul, map_neg, eval_C, eval_X]
              simp only [show eval w (lowerA (evalP R) (upperLow 2 0)) = slope (evalP R) (initialOfCoords w).faceLower₁₂₃ from eval_lowerA hQ w 0,
                show eval w (lowerA (evalP R) (upperLow 2 1)) = slope (evalP R) (initialOfCoords w).faceLower₁₃₄ from eval_lowerA hQ w 2,
                show eval w (lowerA (evalP R) (upperLow 2 2)) = slope (evalP R) (initialOfCoords w).faceLower₂₃₄ from eval_lowerA hQ w 3,
                show eval w (lowerB (evalP R) (upperLow 2 0)) = evalP R (update (initialOfCoords w).faceLower₁₂₃ 7 0) from eval_lowerB hQ w 0,
                show eval w (lowerB (evalP R) (upperLow 2 1)) = evalP R (update (initialOfCoords w).faceLower₁₃₄ 7 0) from eval_lowerB hQ w 2,
                show eval w (lowerB (evalP R) (upperLow 2 2)) = evalP R (update (initialOfCoords w).faceLower₂₃₄ 7 0) from eval_lowerB hQ w 3]; rfl
            · exact h0
            · exact h1
            · exact h2
          · change (slope (evalP R) (initialOfCoords w).faceLower₁₂₄ *
              slope (evalP R) (initialOfCoords w).faceLower₁₃₄ *
              slope (evalP R) (initialOfCoords w).faceLower₂₃₄) *
              slope (evalP R) (face (w 4) (w 7) (w 9) (w 10)
                (-evalP R (update (initialOfCoords w).faceLower₁₂₄ 7 0) / slope (evalP R) (initialOfCoords w).faceLower₁₂₄)
                (-evalP R (update (initialOfCoords w).faceLower₁₃₄ 7 0) / slope (evalP R) (initialOfCoords w).faceLower₁₃₄)
                (-evalP R (update (initialOfCoords w).faceLower₂₃₄ 7 0) / slope (evalP R) (initialOfCoords w).faceLower₂₃₄)) =
              eval w (mkUpA 3)
            rw [slope_sbkpSpace_face, hstep]
            · simp only [mkUpA, sUpA, map_sub, map_add, map_mul, map_neg, eval_C, eval_X]
              simp only [show eval w (lowerA (evalP R) (upperLow 3 0)) = slope (evalP R) (initialOfCoords w).faceLower₁₂₄ from eval_lowerA hQ w 1,
                show eval w (lowerA (evalP R) (upperLow 3 1)) = slope (evalP R) (initialOfCoords w).faceLower₁₃₄ from eval_lowerA hQ w 2,
                show eval w (lowerA (evalP R) (upperLow 3 2)) = slope (evalP R) (initialOfCoords w).faceLower₂₃₄ from eval_lowerA hQ w 3,
                show eval w (lowerB (evalP R) (upperLow 3 0)) = evalP R (update (initialOfCoords w).faceLower₁₂₄ 7 0) from eval_lowerB hQ w 1,
                show eval w (lowerB (evalP R) (upperLow 3 1)) = evalP R (update (initialOfCoords w).faceLower₁₃₄ 7 0) from eval_lowerB hQ w 2,
                show eval w (lowerB (evalP R) (upperLow 3 2)) = evalP R (update (initialOfCoords w).faceLower₂₃₄ 7 0) from eval_lowerB hQ w 3]; rfl
            · exact h0
            · exact h1
            · exact h2
        rw [heq, sub_self, zero_mul]
    have hB_mul : (upperB (evalP R) i - mkUpB i) * Pden = 0 := by
      refine MvPolynomial.funext fun w ↦ ?_
      simp only [map_mul, map_sub, map_zero]
      by_cases hdw : eval w Pden = 0
      · rw [hdw, mul_zero]
      · have hlow : ∀ k : Fin 3, slope (evalP R) ((initialOfCoords w).lowerFace (upperLow i k)) ≠ 0 := by
          intro k
          have hk := Finset.prod_ne_zero_iff.mp (by simpa [Pden, map_prod] using hdw) k (mem_univ k)
          rwa [eval_lowerA hQ] at hk
        rw [eval_upperB hQ w i hlow]
        have hstep : ∀ (a0 a1 a2 a3 n4 d4 n5 d5 n6 d6 : K), d4 ≠ 0 → d5 ≠ 0 → d6 ≠ 0 →
            d4 * d5 * d6 * sFaceB c11 c12 c21 c22 a0 a1 a2 a3 (n4 / d4) (n5 / d5) (n6 / d6) =
              sUpB c11 c12 c21 c22 a0 a1 a2 a3 n4 d4 n5 d5 n6 d6 := by
          intro a0 a1 a2 a3 n4 d4 n5 d5 n6 d6 hd4 hd5 hd6
          simp only [sFaceB, sUpB]; field_simp [hd4, hd5, hd6]
        have heq : (∏ k : Fin 3, slope (evalP R) ((initialOfCoords w).lowerFace (upperLow i k))) *
            evalP R (update ((initialOfCoords w).upperFace (evalP R) i) 7 0) = eval w (mkUpB i) := by
          have h0 := hlow 0; have h1 := hlow 1; have h2 := hlow 2
          rw [Fin.prod_univ_three]
          fin_cases i
          · change (slope (evalP R) (initialOfCoords w).faceLower₁₂₃ *
              slope (evalP R) (initialOfCoords w).faceLower₁₂₄ *
              slope (evalP R) (initialOfCoords w).faceLower₁₃₄) *
              evalP R (update (face (w 1) (w 5) (w 6) (w 7)
                (-evalP R (update (initialOfCoords w).faceLower₁₂₃ 7 0) / slope (evalP R) (initialOfCoords w).faceLower₁₂₃)
                (-evalP R (update (initialOfCoords w).faceLower₁₂₄ 7 0) / slope (evalP R) (initialOfCoords w).faceLower₁₂₄)
                (-evalP R (update (initialOfCoords w).faceLower₁₃₄ 7 0) / slope (evalP R) (initialOfCoords w).faceLower₁₃₄)) 7 0) =
              eval w (mkUpB 0)
            rw [val0_sbkpSpace_face, hstep]
            · simp only [mkUpB, sUpB, map_sub, map_add, map_mul, map_neg, eval_C, eval_X]
              simp only [show eval w (lowerA (evalP R) (upperLow 0 0)) = slope (evalP R) (initialOfCoords w).faceLower₁₂₃ from eval_lowerA hQ w 0,
                show eval w (lowerA (evalP R) (upperLow 0 1)) = slope (evalP R) (initialOfCoords w).faceLower₁₂₄ from eval_lowerA hQ w 1,
                show eval w (lowerA (evalP R) (upperLow 0 2)) = slope (evalP R) (initialOfCoords w).faceLower₁₃₄ from eval_lowerA hQ w 2,
                show eval w (lowerB (evalP R) (upperLow 0 0)) = evalP R (update (initialOfCoords w).faceLower₁₂₃ 7 0) from eval_lowerB hQ w 0,
                show eval w (lowerB (evalP R) (upperLow 0 1)) = evalP R (update (initialOfCoords w).faceLower₁₂₄ 7 0) from eval_lowerB hQ w 1,
                show eval w (lowerB (evalP R) (upperLow 0 2)) = evalP R (update (initialOfCoords w).faceLower₁₃₄ 7 0) from eval_lowerB hQ w 2]; rfl
            · exact h0
            · exact h1
            · exact h2
          · change (slope (evalP R) (initialOfCoords w).faceLower₁₂₃ *
              slope (evalP R) (initialOfCoords w).faceLower₁₂₄ *
              slope (evalP R) (initialOfCoords w).faceLower₂₃₄) *
              evalP R (update (face (w 2) (w 5) (w 8) (w 9)
                (-evalP R (update (initialOfCoords w).faceLower₁₂₃ 7 0) / slope (evalP R) (initialOfCoords w).faceLower₁₂₃)
                (-evalP R (update (initialOfCoords w).faceLower₁₂₄ 7 0) / slope (evalP R) (initialOfCoords w).faceLower₁₂₄)
                (-evalP R (update (initialOfCoords w).faceLower₂₃₄ 7 0) / slope (evalP R) (initialOfCoords w).faceLower₂₃₄)) 7 0) =
              eval w (mkUpB 1)
            rw [val0_sbkpSpace_face, hstep]
            · simp only [mkUpB, sUpB, map_sub, map_add, map_mul, map_neg, eval_C, eval_X]
              simp only [show eval w (lowerA (evalP R) (upperLow 1 0)) = slope (evalP R) (initialOfCoords w).faceLower₁₂₃ from eval_lowerA hQ w 0,
                show eval w (lowerA (evalP R) (upperLow 1 1)) = slope (evalP R) (initialOfCoords w).faceLower₁₂₄ from eval_lowerA hQ w 1,
                show eval w (lowerA (evalP R) (upperLow 1 2)) = slope (evalP R) (initialOfCoords w).faceLower₂₃₄ from eval_lowerA hQ w 3,
                show eval w (lowerB (evalP R) (upperLow 1 0)) = evalP R (update (initialOfCoords w).faceLower₁₂₃ 7 0) from eval_lowerB hQ w 0,
                show eval w (lowerB (evalP R) (upperLow 1 1)) = evalP R (update (initialOfCoords w).faceLower₁₂₄ 7 0) from eval_lowerB hQ w 1,
                show eval w (lowerB (evalP R) (upperLow 1 2)) = evalP R (update (initialOfCoords w).faceLower₂₃₄ 7 0) from eval_lowerB hQ w 3]; rfl
            · exact h0
            · exact h1
            · exact h2
          · change (slope (evalP R) (initialOfCoords w).faceLower₁₂₃ *
              slope (evalP R) (initialOfCoords w).faceLower₁₃₄ *
              slope (evalP R) (initialOfCoords w).faceLower₂₃₄) *
              evalP R (update (face (w 3) (w 6) (w 8) (w 10)
                (-evalP R (update (initialOfCoords w).faceLower₁₂₃ 7 0) / slope (evalP R) (initialOfCoords w).faceLower₁₂₃)
                (-evalP R (update (initialOfCoords w).faceLower₁₃₄ 7 0) / slope (evalP R) (initialOfCoords w).faceLower₁₃₄)
                (-evalP R (update (initialOfCoords w).faceLower₂₃₄ 7 0) / slope (evalP R) (initialOfCoords w).faceLower₂₃₄)) 7 0) =
              eval w (mkUpB 2)
            rw [val0_sbkpSpace_face, hstep]
            · simp only [mkUpB, sUpB, map_sub, map_add, map_mul, map_neg, eval_C, eval_X]
              simp only [show eval w (lowerA (evalP R) (upperLow 2 0)) = slope (evalP R) (initialOfCoords w).faceLower₁₂₃ from eval_lowerA hQ w 0,
                show eval w (lowerA (evalP R) (upperLow 2 1)) = slope (evalP R) (initialOfCoords w).faceLower₁₃₄ from eval_lowerA hQ w 2,
                show eval w (lowerA (evalP R) (upperLow 2 2)) = slope (evalP R) (initialOfCoords w).faceLower₂₃₄ from eval_lowerA hQ w 3,
                show eval w (lowerB (evalP R) (upperLow 2 0)) = evalP R (update (initialOfCoords w).faceLower₁₂₃ 7 0) from eval_lowerB hQ w 0,
                show eval w (lowerB (evalP R) (upperLow 2 1)) = evalP R (update (initialOfCoords w).faceLower₁₃₄ 7 0) from eval_lowerB hQ w 2,
                show eval w (lowerB (evalP R) (upperLow 2 2)) = evalP R (update (initialOfCoords w).faceLower₂₃₄ 7 0) from eval_lowerB hQ w 3]; rfl
            · exact h0
            · exact h1
            · exact h2
          · change (slope (evalP R) (initialOfCoords w).faceLower₁₂₄ *
              slope (evalP R) (initialOfCoords w).faceLower₁₃₄ *
              slope (evalP R) (initialOfCoords w).faceLower₂₃₄) *
              evalP R (update (face (w 4) (w 7) (w 9) (w 10)
                (-evalP R (update (initialOfCoords w).faceLower₁₂₄ 7 0) / slope (evalP R) (initialOfCoords w).faceLower₁₂₄)
                (-evalP R (update (initialOfCoords w).faceLower₁₃₄ 7 0) / slope (evalP R) (initialOfCoords w).faceLower₁₃₄)
                (-evalP R (update (initialOfCoords w).faceLower₂₃₄ 7 0) / slope (evalP R) (initialOfCoords w).faceLower₂₃₄)) 7 0) =
              eval w (mkUpB 3)
            rw [val0_sbkpSpace_face, hstep]
            · simp only [mkUpB, sUpB, map_sub, map_add, map_mul, map_neg, eval_C, eval_X]
              simp only [show eval w (lowerA (evalP R) (upperLow 3 0)) = slope (evalP R) (initialOfCoords w).faceLower₁₂₄ from eval_lowerA hQ w 1,
                show eval w (lowerA (evalP R) (upperLow 3 1)) = slope (evalP R) (initialOfCoords w).faceLower₁₃₄ from eval_lowerA hQ w 2,
                show eval w (lowerA (evalP R) (upperLow 3 2)) = slope (evalP R) (initialOfCoords w).faceLower₂₃₄ from eval_lowerA hQ w 3,
                show eval w (lowerB (evalP R) (upperLow 3 0)) = evalP R (update (initialOfCoords w).faceLower₁₂₄ 7 0) from eval_lowerB hQ w 1,
                show eval w (lowerB (evalP R) (upperLow 3 1)) = evalP R (update (initialOfCoords w).faceLower₁₃₄ 7 0) from eval_lowerB hQ w 2,
                show eval w (lowerB (evalP R) (upperLow 3 2)) = evalP R (update (initialOfCoords w).faceLower₂₃₄ 7 0) from eval_lowerB hQ w 3]; rfl
            · exact h0
            · exact h1
            · exact h2
        rw [heq, sub_self, zero_mul]
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hA_mul).resolve_right hPden_ne),
      sub_eq_zero.mp ((mul_eq_zero.mp hB_mul).resolve_right hPden_ne)⟩
  have hlow_ev : ∀ ℓ : Fin 4,
      eval z (lowerA (evalP R) ℓ) =
        ![sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 8),
          sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 9),
          sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 3) (z 4) (z 6) (z 7) (z 10),
          sFaceA c11 c12 c21 c22 (z 0) (z 2) (z 3) (z 4) (z 8) (z 9) (z 10)] ℓ ∧
      eval z (lowerB (evalP R) ℓ) =
        ![sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 8),
          sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 9),
          sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 3) (z 4) (z 6) (z 7) (z 10),
          sFaceB c11 c12 c21 c22 (z 0) (z 2) (z 3) (z 4) (z 8) (z 9) (z 10)] ℓ := by
    intro ℓ
    rw [eval_lowerA hQ, eval_lowerB hQ]
    fin_cases ℓ <;>
      simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
        Initial.faceLower₂₃₄, initialOfCoords, slope_sbkpSpace_face, val0_sbkpSpace_face]
  have hlow0A : eval z (lowerA (evalP R) 0) = sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 8) := (hlow_ev 0).1
  have hlow0B : eval z (lowerB (evalP R) 0) = sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 8) := (hlow_ev 0).2
  have hlow1A : eval z (lowerA (evalP R) 1) = sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 9) := (hlow_ev 1).1
  have hlow1B : eval z (lowerB (evalP R) 1) = sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 9) := (hlow_ev 1).2
  have hlow2A : eval z (lowerA (evalP R) 2) = sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 3) (z 4) (z 6) (z 7) (z 10) := (hlow_ev 2).1
  have hlow2B : eval z (lowerB (evalP R) 2) = sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 3) (z 4) (z 6) (z 7) (z 10) := (hlow_ev 2).2
  have hlow3A : eval z (lowerA (evalP R) 3) = sFaceA c11 c12 c21 c22 (z 0) (z 2) (z 3) (z 4) (z 8) (z 9) (z 10) := (hlow_ev 3).1
  have hlow3B : eval z (lowerB (evalP R) 3) = sFaceB c11 c12 c21 c22 (z 0) (z 2) (z 3) (z 4) (z 8) (z 9) (z 10) := (hlow_ev 3).2
  have hev_mkA0 : eval z (mkUpA 0) = sUpA c11 c12 c21 c22 (z 1) (z 5) (z 6) (z 7)
      (-sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 8)) (sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 8))
      (-sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 9)) (sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 9))
      (-sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 3) (z 4) (z 6) (z 7) (z 10)) (sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 3) (z 4) (z 6) (z 7) (z 10)) := by
    change eval z (-(C c11 * ((X 1 * lowerA (evalP R) 0 - (-lowerB (evalP R) 0)) * ((-lowerB (evalP R) 1) * lowerA (evalP R) 2 - (-lowerB (evalP R) 2) * lowerA (evalP R) 1)) + C c21 * ((X 1 * lowerA (evalP R) 1 - (-lowerB (evalP R) 1)) * ((-lowerB (evalP R) 0) * lowerA (evalP R) 2 - (-lowerB (evalP R) 2) * lowerA (evalP R) 0))) * (X 5 - X 6) - (C c12 * ((X 1 * lowerA (evalP R) 0 - (-lowerB (evalP R) 0)) * ((-lowerB (evalP R) 1) * lowerA (evalP R) 2 - (-lowerB (evalP R) 2) * lowerA (evalP R) 1)) + C c22 * ((X 1 * lowerA (evalP R) 1 - (-lowerB (evalP R) 1)) * ((-lowerB (evalP R) 0) * lowerA (evalP R) 2 - (-lowerB (evalP R) 2) * lowerA (evalP R) 0))) * (X 5 - X 7)) = _
    simp only [map_sub, map_add, map_mul, map_neg, eval_C, eval_X, hlow0A, hlow0B, hlow1A, hlow1B, hlow2A, hlow2B, sUpA]
  have hev_mkB0 : eval z (mkUpB 0) = sUpB c11 c12 c21 c22 (z 1) (z 5) (z 6) (z 7)
      (-sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 8)) (sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 8))
      (-sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 9)) (sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 9))
      (-sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 3) (z 4) (z 6) (z 7) (z 10)) (sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 3) (z 4) (z 6) (z 7) (z 10)) := by
    change eval z ((C c11 * ((X 1 * lowerA (evalP R) 0 - (-lowerB (evalP R) 0)) * ((-lowerB (evalP R) 1) * lowerA (evalP R) 2 - (-lowerB (evalP R) 2) * lowerA (evalP R) 1)) + C c21 * ((X 1 * lowerA (evalP R) 1 - (-lowerB (evalP R) 1)) * ((-lowerB (evalP R) 0) * lowerA (evalP R) 2 - (-lowerB (evalP R) 2) * lowerA (evalP R) 0))) * (X 5 - X 6) * X 7 + (C c12 * ((X 1 * lowerA (evalP R) 0 - (-lowerB (evalP R) 0)) * ((-lowerB (evalP R) 1) * lowerA (evalP R) 2 - (-lowerB (evalP R) 2) * lowerA (evalP R) 1)) + C c22 * ((X 1 * lowerA (evalP R) 1 - (-lowerB (evalP R) 1)) * ((-lowerB (evalP R) 0) * lowerA (evalP R) 2 - (-lowerB (evalP R) 2) * lowerA (evalP R) 0))) * (X 5 - X 7) * X 6) = _
    simp only [map_sub, map_add, map_mul, map_neg, eval_C, eval_X, hlow0A, hlow0B, hlow1A, hlow1B, hlow2A, hlow2B, sUpB]
  have hev_mkA1 : eval z (mkUpA 1) = sUpA c11 c12 c21 c22 (z 2) (z 5) (z 8) (z 9)
      (-sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 8)) (sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 8))
      (-sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 9)) (sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 9))
      (-sFaceB c11 c12 c21 c22 (z 0) (z 2) (z 3) (z 4) (z 8) (z 9) (z 10)) (sFaceA c11 c12 c21 c22 (z 0) (z 2) (z 3) (z 4) (z 8) (z 9) (z 10)) := by
    change eval z (-(C c11 * ((X 2 * lowerA (evalP R) 0 - (-lowerB (evalP R) 0)) * ((-lowerB (evalP R) 1) * lowerA (evalP R) 3 - (-lowerB (evalP R) 3) * lowerA (evalP R) 1)) + C c21 * ((X 2 * lowerA (evalP R) 1 - (-lowerB (evalP R) 1)) * ((-lowerB (evalP R) 0) * lowerA (evalP R) 3 - (-lowerB (evalP R) 3) * lowerA (evalP R) 0))) * (X 5 - X 8) - (C c12 * ((X 2 * lowerA (evalP R) 0 - (-lowerB (evalP R) 0)) * ((-lowerB (evalP R) 1) * lowerA (evalP R) 3 - (-lowerB (evalP R) 3) * lowerA (evalP R) 1)) + C c22 * ((X 2 * lowerA (evalP R) 1 - (-lowerB (evalP R) 1)) * ((-lowerB (evalP R) 0) * lowerA (evalP R) 3 - (-lowerB (evalP R) 3) * lowerA (evalP R) 0))) * (X 5 - X 9)) = _
    simp only [map_sub, map_add, map_mul, map_neg, eval_C, eval_X, hlow0A, hlow0B, hlow1A, hlow1B, hlow3A, hlow3B, sUpA]
  have hev_mkB1 : eval z (mkUpB 1) = sUpB c11 c12 c21 c22 (z 2) (z 5) (z 8) (z 9)
      (-sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 8)) (sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 8))
      (-sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 9)) (sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 9))
      (-sFaceB c11 c12 c21 c22 (z 0) (z 2) (z 3) (z 4) (z 8) (z 9) (z 10)) (sFaceA c11 c12 c21 c22 (z 0) (z 2) (z 3) (z 4) (z 8) (z 9) (z 10)) := by
    change eval z ((C c11 * ((X 2 * lowerA (evalP R) 0 - (-lowerB (evalP R) 0)) * ((-lowerB (evalP R) 1) * lowerA (evalP R) 3 - (-lowerB (evalP R) 3) * lowerA (evalP R) 1)) + C c21 * ((X 2 * lowerA (evalP R) 1 - (-lowerB (evalP R) 1)) * ((-lowerB (evalP R) 0) * lowerA (evalP R) 3 - (-lowerB (evalP R) 3) * lowerA (evalP R) 0))) * (X 5 - X 8) * X 9 + (C c12 * ((X 2 * lowerA (evalP R) 0 - (-lowerB (evalP R) 0)) * ((-lowerB (evalP R) 1) * lowerA (evalP R) 3 - (-lowerB (evalP R) 3) * lowerA (evalP R) 1)) + C c22 * ((X 2 * lowerA (evalP R) 1 - (-lowerB (evalP R) 1)) * ((-lowerB (evalP R) 0) * lowerA (evalP R) 3 - (-lowerB (evalP R) 3) * lowerA (evalP R) 0))) * (X 5 - X 9) * X 8) = _
    simp only [map_sub, map_add, map_mul, map_neg, eval_C, eval_X, hlow0A, hlow0B, hlow1A, hlow1B, hlow3A, hlow3B, sUpB]
  have hev_mkA2 : eval z (mkUpA 2) = sUpA c11 c12 c21 c22 (z 3) (z 6) (z 8) (z 10)
      (-sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 8)) (sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 8))
      (-sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 3) (z 4) (z 6) (z 7) (z 10)) (sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 3) (z 4) (z 6) (z 7) (z 10))
      (-sFaceB c11 c12 c21 c22 (z 0) (z 2) (z 3) (z 4) (z 8) (z 9) (z 10)) (sFaceA c11 c12 c21 c22 (z 0) (z 2) (z 3) (z 4) (z 8) (z 9) (z 10)) := by
    change eval z (-(C c11 * ((X 3 * lowerA (evalP R) 0 - (-lowerB (evalP R) 0)) * ((-lowerB (evalP R) 2) * lowerA (evalP R) 3 - (-lowerB (evalP R) 3) * lowerA (evalP R) 2)) + C c21 * ((X 3 * lowerA (evalP R) 2 - (-lowerB (evalP R) 2)) * ((-lowerB (evalP R) 0) * lowerA (evalP R) 3 - (-lowerB (evalP R) 3) * lowerA (evalP R) 0))) * (X 6 - X 8) - (C c12 * ((X 3 * lowerA (evalP R) 0 - (-lowerB (evalP R) 0)) * ((-lowerB (evalP R) 2) * lowerA (evalP R) 3 - (-lowerB (evalP R) 3) * lowerA (evalP R) 2)) + C c22 * ((X 3 * lowerA (evalP R) 2 - (-lowerB (evalP R) 2)) * ((-lowerB (evalP R) 0) * lowerA (evalP R) 3 - (-lowerB (evalP R) 3) * lowerA (evalP R) 0))) * (X 6 - X 10)) = _
    simp only [map_sub, map_add, map_mul, map_neg, eval_C, eval_X, hlow0A, hlow0B, hlow2A, hlow2B, hlow3A, hlow3B, sUpA]
  have hev_mkB2 : eval z (mkUpB 2) = sUpB c11 c12 c21 c22 (z 3) (z 6) (z 8) (z 10)
      (-sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 8)) (sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 3) (z 5) (z 6) (z 8))
      (-sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 3) (z 4) (z 6) (z 7) (z 10)) (sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 3) (z 4) (z 6) (z 7) (z 10))
      (-sFaceB c11 c12 c21 c22 (z 0) (z 2) (z 3) (z 4) (z 8) (z 9) (z 10)) (sFaceA c11 c12 c21 c22 (z 0) (z 2) (z 3) (z 4) (z 8) (z 9) (z 10)) := by
    change eval z ((C c11 * ((X 3 * lowerA (evalP R) 0 - (-lowerB (evalP R) 0)) * ((-lowerB (evalP R) 2) * lowerA (evalP R) 3 - (-lowerB (evalP R) 3) * lowerA (evalP R) 2)) + C c21 * ((X 3 * lowerA (evalP R) 2 - (-lowerB (evalP R) 2)) * ((-lowerB (evalP R) 0) * lowerA (evalP R) 3 - (-lowerB (evalP R) 3) * lowerA (evalP R) 0))) * (X 6 - X 8) * X 10 + (C c12 * ((X 3 * lowerA (evalP R) 0 - (-lowerB (evalP R) 0)) * ((-lowerB (evalP R) 2) * lowerA (evalP R) 3 - (-lowerB (evalP R) 3) * lowerA (evalP R) 2)) + C c22 * ((X 3 * lowerA (evalP R) 2 - (-lowerB (evalP R) 2)) * ((-lowerB (evalP R) 0) * lowerA (evalP R) 3 - (-lowerB (evalP R) 3) * lowerA (evalP R) 0))) * (X 6 - X 10) * X 8) = _
    simp only [map_sub, map_add, map_mul, map_neg, eval_C, eval_X, hlow0A, hlow0B, hlow2A, hlow2B, hlow3A, hlow3B, sUpB]
  have hev_mkA3 : eval z (mkUpA 3) = sUpA c11 c12 c21 c22 (z 4) (z 7) (z 9) (z 10)
      (-sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 9)) (sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 9))
      (-sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 3) (z 4) (z 6) (z 7) (z 10)) (sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 3) (z 4) (z 6) (z 7) (z 10))
      (-sFaceB c11 c12 c21 c22 (z 0) (z 2) (z 3) (z 4) (z 8) (z 9) (z 10)) (sFaceA c11 c12 c21 c22 (z 0) (z 2) (z 3) (z 4) (z 8) (z 9) (z 10)) := by
    change eval z (-(C c11 * ((X 4 * lowerA (evalP R) 1 - (-lowerB (evalP R) 1)) * ((-lowerB (evalP R) 2) * lowerA (evalP R) 3 - (-lowerB (evalP R) 3) * lowerA (evalP R) 2)) + C c21 * ((X 4 * lowerA (evalP R) 2 - (-lowerB (evalP R) 2)) * ((-lowerB (evalP R) 1) * lowerA (evalP R) 3 - (-lowerB (evalP R) 3) * lowerA (evalP R) 1))) * (X 7 - X 9) - (C c12 * ((X 4 * lowerA (evalP R) 1 - (-lowerB (evalP R) 1)) * ((-lowerB (evalP R) 2) * lowerA (evalP R) 3 - (-lowerB (evalP R) 3) * lowerA (evalP R) 2)) + C c22 * ((X 4 * lowerA (evalP R) 2 - (-lowerB (evalP R) 2)) * ((-lowerB (evalP R) 1) * lowerA (evalP R) 3 - (-lowerB (evalP R) 3) * lowerA (evalP R) 1))) * (X 7 - X 10)) = _
    simp only [map_sub, map_add, map_mul, map_neg, eval_C, eval_X, hlow1A, hlow1B, hlow2A, hlow2B, hlow3A, hlow3B, sUpA]
  have hev_mkB3 : eval z (mkUpB 3) = sUpB c11 c12 c21 c22 (z 4) (z 7) (z 9) (z 10)
      (-sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 9)) (sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 2) (z 4) (z 5) (z 7) (z 9))
      (-sFaceB c11 c12 c21 c22 (z 0) (z 1) (z 3) (z 4) (z 6) (z 7) (z 10)) (sFaceA c11 c12 c21 c22 (z 0) (z 1) (z 3) (z 4) (z 6) (z 7) (z 10))
      (-sFaceB c11 c12 c21 c22 (z 0) (z 2) (z 3) (z 4) (z 8) (z 9) (z 10)) (sFaceA c11 c12 c21 c22 (z 0) (z 2) (z 3) (z 4) (z 8) (z 9) (z 10)) := by
    change eval z ((C c11 * ((X 4 * lowerA (evalP R) 1 - (-lowerB (evalP R) 1)) * ((-lowerB (evalP R) 2) * lowerA (evalP R) 3 - (-lowerB (evalP R) 3) * lowerA (evalP R) 2)) + C c21 * ((X 4 * lowerA (evalP R) 2 - (-lowerB (evalP R) 2)) * ((-lowerB (evalP R) 1) * lowerA (evalP R) 3 - (-lowerB (evalP R) 3) * lowerA (evalP R) 1))) * (X 7 - X 9) * X 10 + (C c12 * ((X 4 * lowerA (evalP R) 1 - (-lowerB (evalP R) 1)) * ((-lowerB (evalP R) 2) * lowerA (evalP R) 3 - (-lowerB (evalP R) 3) * lowerA (evalP R) 2)) + C c22 * ((X 4 * lowerA (evalP R) 2 - (-lowerB (evalP R) 2)) * ((-lowerB (evalP R) 1) * lowerA (evalP R) 3 - (-lowerB (evalP R) 3) * lowerA (evalP R) 1))) * (X 7 - X 10) * X 9) = _
    simp only [map_sub, map_add, map_mul, map_neg, eval_C, eval_X, hlow1A, hlow1B, hlow2A, hlow2B, hlow3A, hlow3B, sUpB]
  refine ⟨?_, ?_, ?_⟩
  · unfold crossPoly
    rw [(hupAB 0).1, (hupAB 0).2, (hupAB 1).1, (hupAB 1).2, map_sub, map_mul, map_mul,
      hev_mkA0, hev_mkB0, hev_mkA1, hev_mkB1]
    ring
  · unfold crossPoly
    rw [(hupAB 0).1, (hupAB 0).2, (hupAB 2).1, (hupAB 2).2, map_sub, map_mul, map_mul,
      hev_mkA0, hev_mkB0, hev_mkA2, hev_mkB2]
    ring
  · unfold crossPoly
    rw [(hupAB 0).1, (hupAB 0).2, (hupAB 3).1, (hupAB 3).2, map_sub, map_mul, map_mul,
      hev_mkA0, hev_mkB0, hev_mkA3, hev_mkB3]
    ring

/-- First 4-way linear dichotomy on `sbkpSpace` from just TWO sparse points `za(3)` and `za(4)`. -/
private theorem sbkpSpace_four_lines [CharZero K] {c11 c12 c21 c22 : K}
    (hdet : c11 * c22 - c12 * c21 ≠ 0)
    (hGA : GenericAgree (evalP (sbkpSpace c11 c12 c21 c22))) :
    c21 = 0 ∨ c22 = 0 ∨ c11 + c12 = 0 ∨ c21 + c22 = 0 := by
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hc01 := O2Direct.crossPoly_eq_zero_of_genericAgree (polyMA_sbkpSpace c11 c12 c21 c22) hGA 0 1
  have h3 := congrArg (MvPolynomial.eval (![0, 0, 1, 2, 3, 0, 1, 2, 1, 2, 1] : Fin 11 → K)) hc01
  have h4 := congrArg (MvPolynomial.eval (![0, 0, 1, 2, 4, 0, 1, 2, 1, 2, 1] : Fin 11 → K)) hc01
  rw [(eval_crossPoly_sbkpSpace hdet _).1, map_zero] at h3
  rw [(eval_crossPoly_sbkpSpace hdet _).1, map_zero] at h4
  have hf3 : -384 * c21 * c22 * (c11 + c12) * (c21 + c22) * (c11 * c22 - c12 * c21) *
      (c11 * c21 + 4 * c11 * c22 - c12 * c21 + 3 * c12 * c22) = 0 := by
    norm_num [sFaceA, sFaceB, sUpA, sUpB] at h3
    linear_combination h3
  have hf4 : -3072 * c21 * c22 * (c11 + c12) * (c21 + c22) * (c11 * c22 - c12 * c21) *
      (c11 * c21 + 3 * c11 * c22 - c12 * c21 + 2 * c12 * c22) = 0 := by
    norm_num [sFaceA, sFaceB, sUpA, sUpB] at h4
    linear_combination h4
  by_contra hnone
  push Not at hnone
  obtain ⟨h21, h22, h1112, h2122⟩ := hnone
  have hcommon : ∀ k : K, k ≠ 0 →
      k * c21 * c22 * (c11 + c12) * (c21 + c22) * (c11 * c22 - c12 * c21) ≠ 0 := fun k hk ↦
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hk h21) h22) h1112) h2122) hdet
  have hl3 : c11 * c21 + 4 * c11 * c22 - c12 * c21 + 3 * c12 * c22 = 0 :=
    (mul_eq_zero.mp hf3).resolve_left (hcommon (-384) (by norm_num))
  have hl4 : c11 * c21 + 3 * c11 * c22 - c12 * c21 + 2 * c12 * c22 = 0 :=
    (mul_eq_zero.mp hf4).resolve_left (hcommon (-3072) (by norm_num))
  have hsub : (c11 + c12) * c22 = 0 := by linear_combination hl3 - hl4
  exact mul_ne_zero h1112 h22 hsub

/-- **Rigidity of `sbkpSpace`**: any irreducible full-support GA element of `sbkpSpace` is a
nonzero scalar multiple of `sBKPc 0` (`c₁₁ = 0`, `c₂₂ = 0`, `c₁₂ + c₂₁ = 0`). -/
theorem sbkpSpace_rigidity [CharZero K] {c11 c12 c21 c22 : K}
    (hirr : Irreducible (sbkpSpace c11 c12 c21 c22))
    (hvars : (sbkpSpace c11 c12 c21 c22).vars = Finset.univ)
    (hGA : GenericAgree (evalP (sbkpSpace c11 c12 c21 c22))) :
    c11 = 0 ∧ c22 = 0 ∧ c12 + c21 = 0 ∧ c21 ≠ 0 := by
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hdet : c11 * c22 - c12 * c21 ≠ 0 := det_ne_zero_of_irreducible_sbkpSpace hirr
  have hMA := polyMA_sbkpSpace c11 c12 c21 c22
  -- Apply `sbkpSpace_four_lines` to the 4 symmetry images `{C, Cᵀ, C_g2, C_g2ᵀ}`!
  have hGA_rev : GenericAgree (evalP (sbkpSpace c11 c21 c12 c22)) := by
    rw [← revPoly_sbkpSpace]
    exact (genericAgree_revPoly_iff hirr hMA hvars).mpr hGA
  have hGA_g2 : GenericAgree (evalP (sbkpSpace c11 (-c11 - c12) (-c11 - c21) (c11 + c12 + c21 + c22))) := by
    rw [← rename_gen_two_sbkpSpace]
    exact (genericAgree_rename_gen_two hMA).mpr hGA
  have hGA_g2_rev : GenericAgree (evalP (sbkpSpace c11 (-c11 - c21) (-c11 - c12) (c11 + c12 + c21 + c22))) := by
    rw [← revPoly_sbkpSpace, ← rename_gen_two_sbkpSpace]
    exact (genericAgree_revPoly_iff (irreducible_rename_gen_two hirr)
      (polyMA_rename_gen_two hMA) (vars_rename_gen_two hvars)).mpr
      ((genericAgree_rename_gen_two hMA).mpr hGA)
  have hdet_rev : c11 * c22 - c21 * c12 ≠ 0 := fun h ↦ hdet (by linear_combination h)
  have hdet_g2 : c11 * (c11 + c12 + c21 + c22) - (-c11 - c12) * (-c11 - c21) ≠ 0 :=
    fun h ↦ hdet (by linear_combination h)
  have hdet_g2_rev : c11 * (c11 + c12 + c21 + c22) - (-c11 - c21) * (-c11 - c12) ≠ 0 :=
    fun h ↦ hdet (by linear_combination h)
  have hL0 := sbkpSpace_four_lines hdet hGA
  have hL1 := sbkpSpace_four_lines hdet_rev hGA_rev
  have hL2 := sbkpSpace_four_lines hdet_g2 hGA_g2
  have hL3 := sbkpSpace_four_lines hdet_g2_rev hGA_g2_rev
  -- Three sparse witness points `z_p`, `z_r`, `z_q`:
  have hc01 := O2Direct.crossPoly_eq_zero_of_genericAgree hMA hGA 0 1
  have hc02 := O2Direct.crossPoly_eq_zero_of_genericAgree hMA hGA 0 2
  have hc03 := O2Direct.crossPoly_eq_zero_of_genericAgree hMA hGA 0 3
  let zp : Fin 11 → K := ![0, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2]
  let zr : Fin 11 → K := ![0, 0, 1, 2, 3, 0, 1, 2, 2, 2, 1]
  let zq : Fin 11 → K := ![3, 0, 1, 2, 3, 1, 0, 1, 2, 0, 2]
  have hp0 := congrArg (MvPolynomial.eval zp) hc01
  have hp1 := congrArg (MvPolynomial.eval zp) hc02
  have hr1 := congrArg (MvPolynomial.eval zr) hc02
  have hq0 := congrArg (MvPolynomial.eval zq) hc01
  have hq1 := congrArg (MvPolynomial.eval zq) hc02
  have hq2 := congrArg (MvPolynomial.eval zq) hc03
  rw [(eval_crossPoly_sbkpSpace hdet zp).1, map_zero] at hp0
  rw [(eval_crossPoly_sbkpSpace hdet zp).2.1, map_zero] at hp1
  rw [(eval_crossPoly_sbkpSpace hdet zr).2.1, map_zero] at hr1
  rw [(eval_crossPoly_sbkpSpace hdet zq).1, map_zero] at hq0
  rw [(eval_crossPoly_sbkpSpace hdet zq).2.1, map_zero] at hq1
  rw [(eval_crossPoly_sbkpSpace hdet zq).2.2, map_zero] at hq2
  norm_num [sFaceA, sFaceB, sUpA, sUpB, zp, zr, zq] at hp0 hp1 hr1 hq0 hq1 hq2
  -- Helper lemmas for the few non-sBKP linear families:
  have kill_diag : c12 = 0 → c21 = 0 → False := by
    intro h12 h21; rw [h12, h21] at hdet hr1
    have h11 : c11 ≠ 0 := left_ne_zero_of_mul (by simpa using hdet)
    have h22 : c22 ≠ 0 := right_ne_zero_of_mul (by simpa using hdet)
    have heq : 6144 * c11 ^ 4 * c22 ^ 4 = 0 := by linear_combination hr1
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 h11)) (pow_ne_zero 4 h22) heq
  have kill_upper : c21 = 0 → c12 = -c22 → False := by
    intro h21 h12; rw [h21, h12] at hdet hr1 hq2
    have h11 : c11 ≠ 0 := left_ne_zero_of_mul (by simpa using hdet)
    have h22 : c22 ≠ 0 := right_ne_zero_of_mul (by simpa using hdet)
    have er : 1152 * c11 ^ 3 * c22 ^ 4 * (4 * c11 - 3 * c22) = 0 := by linear_combination hr1
    have eq2 : 288 * c11 ^ 3 * c22 ^ 4 * (4 * c11 - c22) = 0 := by linear_combination hq2
    have f1 : 4 * c11 - 3 * c22 = 0 :=
      (mul_eq_zero.mp er).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 h11)) (pow_ne_zero 4 h22))
    have f2 : 4 * c11 - c22 = 0 :=
      (mul_eq_zero.mp eq2).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 h11)) (pow_ne_zero 4 h22))
    exact h22 (by linear_combination (f2 - f1) / 2)
  have kill_lower : c12 = 0 → c21 = -c22 → False := by
    intro h12 h21; rw [h12, h21] at hdet hp1 hq1
    have h11 : c11 ≠ 0 := left_ne_zero_of_mul (by simpa using hdet)
    have h22 : c22 ≠ 0 := right_ne_zero_of_mul (by simpa using hdet)
    have ep : 1536 * c11 ^ 3 * c22 ^ 3 * (c11 + 3 * c22) * (5 * c11 - c22) = 0 := by
      linear_combination hp1
    have eq1 : -3456 * c11 ^ 4 * c22 ^ 3 * (20 * c11 - 11 * c22) = 0 := by
      linear_combination hq1
    have f2 : 20 * c11 - 11 * c22 = 0 :=
      (mul_eq_zero.mp eq1).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 h11)) (pow_ne_zero 3 h22))
    have hpre : 1536 * c11 ^ 3 * c22 ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 h11)) (pow_ne_zero 3 h22)
    have f1 : (c11 + 3 * c22) * (5 * c11 - c22) = 0 := by
      have : (1536 * c11 ^ 3 * c22 ^ 3) * ((c11 + 3 * c22) * (5 * c11 - c22)) = 0 := by
        linear_combination ep
      exact (mul_eq_zero.mp this).resolve_left hpre
    rcases mul_eq_zero.mp f1 with ha | hb
    · exact h22 (by linear_combination (20 * ha - f2) / 71)
    · exact h22 (by linear_combination (f2 - 4 * hb) / (-7))
  have kill_bot_sum : c11 = -c21 → c12 = c21 → False := by
    intro h11 h12; rw [h11, h12] at hdet hq1
    have hdet' : -c21 * (c21 + c22) ≠ 0 := fun h ↦ hdet (by linear_combination h)
    have h21 : c21 ≠ 0 := neg_ne_zero.mp (left_ne_zero_of_mul hdet')
    have hsum : c21 + c22 ≠ 0 := right_ne_zero_of_mul hdet'
    have eq1 : 1152 * c21 ^ 5 * (c21 + c22) ^ 3 = 0 := by linear_combination hq1
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 5 h21)) (pow_ne_zero 3 hsum) eq1
  have kill_row1 : c11 = c22 → c12 = -c22 → False := by
    intro h11 h12; rw [h11, h12] at hdet hr1 hq2
    have hdet' : c22 * (c21 + c22) ≠ 0 := fun h ↦ hdet (by linear_combination h)
    have h22 : c22 ≠ 0 := left_ne_zero_of_mul hdet'
    have hsum : c21 + c22 ≠ 0 := right_ne_zero_of_mul hdet'
    have er : 384 * c22 ^ 2 * (c21 + c22) ^ 5 * (c21 + 3 * c22) = 0 := by linear_combination hr1
    have f1 : c21 + 3 * c22 = 0 :=
      (mul_eq_zero.mp er).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h22)) (pow_ne_zero 5 hsum))
    have hc21 : c21 = -3 * c22 := by linear_combination f1
    rw [hc21] at hq2
    have eq2 : -525312 * c22 ^ 8 = 0 := by linear_combination hq2
    exact mul_ne_zero (by norm_num) (pow_ne_zero 8 h22) eq2
  have kill_col1 : c11 = c22 → c21 = -c22 → False := by
    intro h11 h21; rw [h11, h21] at hdet hq0
    have hdet' : c22 * (c12 + c22) ≠ 0 := fun h ↦ hdet (by linear_combination h)
    have h22 : c22 ≠ 0 := left_ne_zero_of_mul hdet'
    have hsum : c12 + c22 ≠ 0 := right_ne_zero_of_mul hdet'
    have eq0 : 2592 * c22 ^ 3 * (c12 + c22) ^ 5 = 0 := by linear_combination hq0
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 h22)) (pow_ne_zero 5 hsum) eq0
  have kill_off : c12 = -c22 → c21 = -c22 → False := by
    intro h12 h21; rw [h12, h21] at hdet hp1 hq1
    have hdet' : c22 * (c11 - c22) ≠ 0 := fun h ↦ hdet (by linear_combination h)
    have h22 : c22 ≠ 0 := left_ne_zero_of_mul hdet'
    have hdiff : c11 - c22 ≠ 0 := right_ne_zero_of_mul hdet'
    have ep : 6144 * c11 ^ 2 * c22 ^ 3 * (c11 - c22) ^ 3 = 0 := by linear_combination hp1
    have h11 : c11 = 0 := by
      have h1 : (6144 * c22 ^ 3 * (c11 - c22) ^ 3) * c11 ^ 2 = 0 := by linear_combination ep
      have hpre : 6144 * c22 ^ 3 * (c11 - c22) ^ 3 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 h22)) (pow_ne_zero 3 hdiff)
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1).resolve_left hpre)
    rw [h11] at hq1
    have eq1 : 38400 * c22 ^ 8 = 0 := by linear_combination hq1
    exact mul_ne_zero (by norm_num) (pow_ne_zero 8 h22) eq1
  have finish_c22_zero : c22 = 0 → c11 + c12 + c21 = 0 →
      c11 = 0 ∧ c22 = 0 ∧ c12 + c21 = 0 ∧ c21 ≠ 0 := by
    intro h22 hsum
    have hc11 : c11 = -c12 - c21 := by linear_combination hsum
    have hdet' : -(c12 * c21) ≠ 0 := fun h ↦ hdet (by rw [h22]; linear_combination h)
    have h12 : c12 ≠ 0 := left_ne_zero_of_mul (neg_ne_zero.mp hdet')
    have h21 : c21 ≠ 0 := right_ne_zero_of_mul (neg_ne_zero.mp hdet')
    rw [h22, hc11] at hq0
    have eq0 : -1536 * c12 ^ 2 * c21 ^ 5 * (c12 + c21) = 0 := by linear_combination hq0
    have h1221 : c12 + c21 = 0 :=
      (mul_eq_zero.mp eq0).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h12)) (pow_ne_zero 5 h21))
    exact ⟨by linear_combination hsum - h1221, h22, h1221, h21⟩
  -- Cleanly dispatch the 4 × 4 × 4 × 4 linear disjunctions!
  rcases hL0 with h21 | h22 | h1112 | h2122
  · -- `c21 = 0`
    rcases hL1 with h12 | h22 | h1121 | h1222
    · exact (kill_diag h12 h21).elim
    · exact (hdet (by simp [h21, h22])).elim
    · have hc11 : c11 = 0 := by linear_combination h1121 - h21
      exact (hdet (by simp [hc11, h21])).elim
    · exact (kill_upper h21 (by linear_combination h1222)).elim
  · -- `c22 = 0`
    rcases hL2 with h1121 | htot | hm12 | h1222
    · have hc11 : c11 = -c21 := by linear_combination -h1121
      rcases hL3 with h1112 | htot' | hm21 | h2122
      · have hc12 : c12 = c21 := by linear_combination -h1112 - hc11
        exact (kill_bot_sum hc11 hc12).elim
      · exact finish_c22_zero h22 (by linear_combination htot' - h22)
      · exact (hdet (by simp [h22, show c21 = 0 by linear_combination -hm21])).elim
      · exact (hdet (by simp [h22, show c21 = 0 by linear_combination h2122 - h22])).elim
    · exact finish_c22_zero h22 (by linear_combination htot - h22)
    · exact (hdet (by simp [h22, show c12 = 0 by linear_combination -hm12])).elim
    · exact (hdet (by simp [h22, show c12 = 0 by linear_combination h1222 - h22])).elim
  · -- `c11 + c12 = 0`
    rcases hL1 with h12 | h22 | h1121 | h1222
    · have hc11 : c11 = 0 := by linear_combination h1112 - h12
      exact (hdet (by simp [hc11, h12])).elim
    · rcases hL2 with h1121 | htot | hm12 | h1222
      · exact (kill_bot_sum (by linear_combination -h1121) (by linear_combination h1112 + h1121)).elim
      · exact finish_c22_zero h22 (by linear_combination htot - h22)
      · exact (hdet (by simp [h22, show c12 = 0 by linear_combination -hm12])).elim
      · exact (hdet (by simp [h22, show c12 = 0 by linear_combination h1222 - h22])).elim
    · exact (kill_bot_sum (by linear_combination h1121) (by linear_combination h1112 - h1121)).elim
    · exact (kill_row1 (by linear_combination h1112 - h1222) (by linear_combination h1222)).elim
  · -- `c21 + c22 = 0`
    rcases hL1 with h12 | h22 | h1121 | h1222
    · exact (kill_lower h12 (by linear_combination h2122)).elim
    · exact (hdet (by simp [h22, show c21 = 0 by linear_combination h2122 - h22])).elim
    · exact (kill_col1 (by linear_combination h1121 - h2122) (by linear_combination h2122)).elim
    · exact (kill_off (by linear_combination h1222) (by linear_combination h2122)).elim

/-- **Universal G5 (`irrClass_of_sbkpSL2Inv`)**: for EVERY `γ ∈ GL₂(K)` (`gdet γ ≠ 0`) and EVERY
common Möbius map `g ∈ GL₂(K)` (`gdet g ≠ 0`), any irreducible full-support multi-affine GA member
`P = C c * cubePull (cubePull (sbkpSpace c11 c12 c21 c22) (ltMu γ)) (fun _ ↦ g)` satisfies
`c₁₁ = 0 ∧ c₂₂ = 0 ∧ c₁₂ + c₂₁ = 0 ∧ c₂₁ ≠ 0` and lies in `IrrClass P` (specifically `sBKP^γ`). -/
theorem irrClass_of_sbkpSL2Inv [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {c11 c12 c21 c22 c : K} {γ g : K × K × K × K}
    (hc : c ≠ 0) (hγ : gdet γ ≠ 0) (hg : gdet g ≠ 0)
    (hP : P = C c * cubePull (cubePull (sbkpSpace c11 c12 c21 c22) (ltMu γ)) (fun _ ↦ g)) :
    (c11 = 0 ∧ c22 = 0 ∧ c12 + c21 = 0 ∧ c21 ≠ 0) ∧ IrrClass P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  set R := sbkpSpace c11 c12 c21 c22
  set Q' := cubePull R (ltMu γ)
  have hRMA : PolyMA R := polyMA_sbkpSpace c11 c12 c21 c22
  have hQ'MA : PolyMA Q' := polyMA_cubePull R (ltMu γ)
  have hpull : cubePull P (fun _ ↦ gadj g) = C (c * gdet g ^ 8) * Q' := by
    rw [hP, cubePull_C_mul, cubePull_cubePull hQ'MA]
    have hmul : (fun _ : Fin 8 ↦ gmul g (gadj g)) = fun _ ↦ (gdet g, 0, 0, gdet g) := by
      funext _; exact gmul_gadj g
    rw [hmul, cubePull_scalar_all hQ'MA]
    simp only [prod_const, card_univ, Fintype.card_fin, ← mul_assoc, ← C_mul]
  have hcg : c * gdet g ^ 8 ≠ 0 := mul_ne_zero hc (pow_ne_zero 8 hg)
  have hQ'irr : Irreducible Q' := by
    have hirr' := irreducible_cubePull_of_det_ne_zero hirr hMA hvars (fun _ ↦ by rwa [gdet_gadj])
    rw [hpull] at hirr'
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr hcg).map C)).mp hirr'
  have hQ'vars : Q'.vars = Finset.univ := by
    have hv' := vars_cubePull_of_det_ne_zero hirr hMA hvars (fun _ ↦ by rwa [gdet_gadj])
    rw [hpull, vars_C_mul_eq hcg Q'] at hv'
    exact hv'
  have hQ'GA : GenericAgree (evalP Q') := by
    have hGA' := genericAgree_cubePull_const_of_irrFull hirr hMA hvars hGA (by rwa [gdet_gadj])
    rw [hpull] at hGA'
    exact (genericAgree_iff_of_u0DeclEquiv (O2SepLevelTwist.u0DeclEquiv_C_mul hQ'MA hcg)).mpr hGA'
  -- Step 1: Drop the level twist `ltMu γ` by `SL₂` invariance!
  have hRGA : GenericAgree (evalP R) := genericAgree_sbkpSpace_of_ltMu hγ hQ'irr hQ'vars hQ'GA
  have hlt_det : ∀ k : Fin 8, gdet (gadj (ltMu γ k)) ≠ 0 := fun k ↦ by
    rw [gdet_gadj]
    fin_cases k
    · change gdet (gadj γ) ≠ 0; rwa [gdet_gadj]
    · simp [ltMu, gdet]
    · simp [ltMu, gdet]
    · simp [ltMu, gdet]
    · simp [ltMu, gdet]
    · simp [ltMu, gdet]
    · simp [ltMu, gdet]
    · exact hγ
  have hRpull : cubePull Q' (fun k ↦ gadj (ltMu γ k)) = C (∏ k : Fin 8, gdet (ltMu γ k)) * R := by
    rw [cubePull_cubePull hRMA]
    simp only [gmul_gadj]
    exact cubePull_scalar_all hRMA _
  have hdet_prod : (∏ k : Fin 8, gdet (ltMu γ k)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    fin_cases k
    · change gdet (gadj γ) ≠ 0; rwa [gdet_gadj]
    · simp [ltMu, gdet]
    · simp [ltMu, gdet]
    · simp [ltMu, gdet]
    · simp [ltMu, gdet]
    · simp [ltMu, gdet]
    · simp [ltMu, gdet]
    · exact hγ
  have hRirr : Irreducible R := by
    have hi := irreducible_cubePull_of_det_ne_zero hQ'irr hQ'MA hQ'vars hlt_det
    rw [hRpull] at hi
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr hdet_prod).map C)).mp hi
  have hRvars : R.vars = Finset.univ := by
    have hv := vars_cubePull_of_det_ne_zero hQ'irr hQ'MA hQ'vars hlt_det
    rw [hRpull, vars_C_mul_eq hdet_prod R] at hv
    exact hv
  -- Step 2: Apply rigidity on `R = sbkpSpace c11 c12 c21 c22`!
  have hrig := sbkpSpace_rigidity hRirr hRvars hRGA
  obtain ⟨h11, h22, h1221, h21⟩ := hrig
  refine ⟨⟨h11, h22, h1221, h21⟩, ?_⟩
  -- Step 3: Identify `P = C (c * c21) * cubePull (sBKPγ γ) (fun _ ↦ g)` and conclude `IrrClass P`!
  have hR_eq : R = C c21 * sBKPc 0 := by
    rw [sBKPc_zero_eq_sbkpSpace]
    have h12 : c12 = -c21 := by linear_combination h1221
    simp only [R, sbkpSpace, h11, h22, h12, map_zero, map_neg, map_one, zero_mul, zero_add, add_zero]
    ring
  have hP_eq : P = C (c * c21) * cubePull (sBKPγ γ) (fun _ ↦ g) := by
    rw [hP]
    change C c * cubePull (cubePull R (ltMu γ)) (fun _ ↦ g) = _
    rw [hR_eq, cubePull_C_mul, cubePull_C_mul, ← mul_assoc, ← C_mul, sBKPγ]
  rw [hP_eq]
  exact irrClass_of_cubePull_const_sBKPγ hγ hg (mul_ne_zero hc h21)

end

end IntegrableSystems.CubeType.O2DirectPhase2
