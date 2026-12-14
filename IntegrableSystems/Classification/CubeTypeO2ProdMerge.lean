module

public import IntegrableSystems.Classification.CubeTypeO2SepQuartic
public import IntegrableSystems.Classification.CubeTypeHomRedQuartic
public import IntegrableSystems.Classification.CubeTypeMixedVertexComplete

/-!
# `∏_v X_v − κ` is declared equivalent to the binomial `X₁X₂X₃X₇ − X₀X₄X₅X₆`

Notes `docs/conjectures/o2-mixed-content-cover.md` §15; blueprint `thm:o2e_prod_merge`.

With `g = (x + 1)/(x − 1)` one has `g(−x) = 1/g(x)`, so the checkerboard twist (a declared step on
sign-homogeneous rules) becomes, after conjugating by `g`, the inversion of the odd slots. The
inversion of the odd slots maps `X₁X₂X₃X₇ − εX₀X₄X₅X₆` (`ε = ±1`) to a multiple of `∏X − ε`.

* `u0DeclEquiv_binom1237_prodPoly_one`: `B_{1237}(1) ∼decl ∏X − 1` (three declared steps with pole
  witnesses: common `g`, checkerboard, common `g⁻¹`; then a scalar).
* `u0DeclEquiv_prodPoly_one`: `∏X − κ ∼decl ∏X − 1` for every `κ ≠ 0` (common dilation, algebraically
  closed field).
* `u0DeclEquiv_prodPoly_binom1237`: hence `∏X − κ ∼decl B_{1237}(1)`, in particular `∼pt`.

So `∏X − κ` is not a separate family of the declared (or pt) list: it lies in the class of the
binomial `B_{1237}(1)`. Not claimed: O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ProdMerge

open Function Finset MvPolynomial
open O2MainConditional O2ListGA QuarticBinomials MixedTwistedPole O2SepLevelTwist
open O2ListPoleRich O2ListLattice

noncomputable section

variable {K : Type*} [Field K]

/-- The squarefree product over a finite set, pulled back and evaluated. -/
private theorem eval_cubePull_prod (S : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K)
    (x : Fin 8 → K) :
    eval x (cubePull (∏ k ∈ S, X k) μ) =
      ∏ k, (if k ∈ S then (μ k).1 * x k + (μ k).2.1 else (μ k).2.2.1 * x k + (μ k).2.2.2) := by
  rw [HomRedQuartic.cubePull_prod_X, map_prod]
  refine prod_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

/-- Evaluation of a cube pullback of `B_{1237}(κ) = X₁X₂X₃X₇ − κ X₀X₄X₅X₆`. -/
theorem eval_cubePull_binom15 (κ : K) (μ : Fin 8 → K × K × K × K) (x : Fin 8 → K) :
    eval x (cubePull (binomialPoly 15 κ) μ) =
      ((μ 1).1 * x 1 + (μ 1).2.1) * ((μ 2).1 * x 2 + (μ 2).2.1) * ((μ 3).1 * x 3 + (μ 3).2.1) *
          ((μ 7).1 * x 7 + (μ 7).2.1) * ((μ 0).2.2.1 * x 0 + (μ 0).2.2.2) *
          ((μ 4).2.2.1 * x 4 + (μ 4).2.2.2) * ((μ 5).2.2.1 * x 5 + (μ 5).2.2.2) *
          ((μ 6).2.2.1 * x 6 + (μ 6).2.2.2) -
        κ * (((μ 0).1 * x 0 + (μ 0).2.1) * ((μ 4).1 * x 4 + (μ 4).2.1) *
          ((μ 5).1 * x 5 + (μ 5).2.1) * ((μ 6).1 * x 6 + (μ 6).2.1) *
          ((μ 1).2.2.1 * x 1 + (μ 1).2.2.2) * ((μ 2).2.2.1 * x 2 + (μ 2).2.2.2) *
          ((μ 3).2.2.1 * x 3 + (μ 3).2.2.2) * ((μ 7).2.2.1 * x 7 + (μ 7).2.2.2)) := by
  have hs : support 15 = ({1, 2, 3, 7} : Finset (Fin 8)) := by decide
  have hc : complement 15 = ({0, 4, 5, 6} : Finset (Fin 8)) := by decide
  rw [binomialPoly, MixedVertexComplete.cubePull_sub, cubePull_C_mul, map_sub, map_mul, eval_C,
    eval_cubePull_prod, eval_cubePull_prod, hs, hc]
  simp only [Fin.prod_univ_eight]
  simp [Finset.mem_insert]
  ring

/-- Evaluation of a cube pullback of `∏ X − κ`. -/
theorem eval_cubePull_prodPoly (κ : K) (μ : Fin 8 → K × K × K × K) (x : Fin 8 → K) :
    eval x (cubePull (prodPoly κ) μ) =
      ∏ k, ((μ k).1 * x k + (μ k).2.1) - κ * ∏ k, ((μ k).2.2.1 * x k + (μ k).2.2.2) := by
  have e : prodPoly κ = (∏ k ∈ univ, X k) - C κ * ∏ k ∈ (∅ : Finset (Fin 8)), X k := by
    simp [prodPoly]
  rw [e, MixedVertexComplete.cubePull_sub, cubePull_C_mul, map_sub, map_mul, eval_C,
    eval_cubePull_prod, eval_cubePull_prod]
  simp

/-- The conjugating map `g = (x + 1)/(x − 1)`. -/
def gC : K × K × K × K := (1, 1, 1, -1)

theorem gdet_gC [CharZero K] : gdet (gC : K × K × K × K) ≠ 0 := by
  simp [gdet, gC]; norm_num

theorem polyMA_prodPoly (κ : K) : PolyMA (prodPoly κ) := by
  intro v
  unfold prodPoly
  refine (degreeOf_sub_le v _ _).trans (max_le ?_ (by simp [degreeOf_C]))
  refine (degreeOf_prod_le v univ (fun j ↦ (X j : MvPolynomial (Fin 8) K))).trans ?_
  simp [degreeOf_X]

private theorem polyMA_C_mul {S : MvPolynomial (Fin 8) K} (hS : PolyMA S) (c : K) :
    PolyMA (C c * S) := fun v ↦ (degreeOf_C_mul_le _ v _).trans (hS v)

/-- `B_{1237}(1) ∘ g` is sign-homogeneous with sign `−1`. -/
theorem cubePull_neg_S₁ [Infinite K] :
    cubePull (cubePull (binomialPoly 15 (1 : K)) (fun _ ↦ gC)) (fun _ ↦ ((-1 : K), 0, 0, 1)) =
      C (-1) * cubePull (binomialPoly 15 (1 : K)) (fun _ ↦ gC) := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [cubePull_cubePull (polyMA_binomialPoly 15 1), map_mul, eval_C, eval_cubePull_binom15,
    eval_cubePull_binom15]
  simp only [gmul, gC]
  ring

/-- `g⁻¹ ∘ checkerboard ∘ g` inverts the odd slots: the result is `−256 (∏ X − 1)`. -/
theorem cubePull_S₂ [Infinite K] :
    cubePull (cubePull (cubePull (binomialPoly 15 (1 : K)) (fun _ ↦ gC)) checkerMu)
        (fun _ ↦ gadj (gC : K × K × K × K)) = C (-256) * prodPoly 1 := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [cubePull_cubePull (polyMA_cubePull _ _), cubePull_cubePull (polyMA_binomialPoly 15 1),
    map_mul, eval_C, eval_cubePull_binom15]
  simp only [gmul, gC, gadj, checkerMu, checkerboard, prodPoly, map_sub, map_mul, eval_X,
    eval_C, Fin.prod_univ_eight, Matrix.cons_val]
  ring

/-- **`B_{1237}(1)` is declared equivalent to `∏ X − 1`** (characteristic `0`). -/
theorem u0DeclEquiv_binom1237_prodPoly_one [CharZero K] :
    U0DeclEquiv (evalP (binomialPoly 15 (1 : K))) (evalP (prodPoly (1 : K))) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hB : PolyMA (binomialPoly 15 (1 : K)) := polyMA_binomialPoly 15 1
  have hprB : PoleRich (evalP (binomialPoly 15 (1 : K))) :=
    poleRich_binomialPoly (by decide) one_ne_zero
  obtain ⟨E1, hpr1⟩ := declared_cubePull_of_poleRich hB hprB gdet_gC
  have hS₁ : PolyMA (cubePull (binomialPoly 15 (1 : K)) (fun _ ↦ gC)) := polyMA_cubePull _ _
  have hodd : ∀ f, evalP (cubePull (binomialPoly 15 (1 : K)) (fun _ ↦ gC)) (fun j ↦ -f j) =
      -1 * evalP (cubePull (binomialPoly 15 (1 : K)) (fun _ ↦ gC)) f := fun f ↦ by
    have h1 := congrFun (twist_evalP_eq_evalP_cubePull hS₁ (fun _ ↦ (-1 : K))) f
    simp only [twist, neg_one_mul] at h1
    rw [h1, cubePull_neg_S₁]
    simp [evalP]
  have E2 : U0DeclStep (evalP (cubePull (binomialPoly 15 (1 : K)) (fun _ ↦ gC)))
      (twist checkerboard (evalP (cubePull (binomialPoly 15 (1 : K)) (fun _ ↦ gC)))) :=
    ⟨multiAffine_evalP hS₁, multiAffine_twist _ (multiAffine_evalP hS₁),
      Or.inr (Or.inr (Or.inr ⟨rfl, -1, by norm_num, hodd⟩))⟩
  have e2 := twist_evalP_eq_evalP_cubePull hS₁ checkerboard
  have hpr2 : PoleRich (evalP (cubePull (cubePull (binomialPoly 15 (1 : K)) (fun _ ↦ gC))
      (fun k ↦ ((checkerboard k : K), 0, 0, 1)))) := by
    rw [← e2, ← latticeAct_neg_one_zero]
    exact poleRich_latticeAct (κ := -1) (by norm_num) (by norm_num) (multiAffine_evalP hS₁)
      (fun f ↦ by simpa using hodd f) hpr1
  rw [e2] at E2
  obtain ⟨E3, -⟩ := declared_cubePull_of_poleRich (polyMA_cubePull _ _) hpr2 (g := gadj gC)
    (by rw [gdet_gadj]; exact gdet_gC)
  have key : cubePull (cubePull (cubePull (binomialPoly 15 (1 : K)) (fun _ ↦ gC))
      (fun k ↦ ((checkerboard k : K), 0, 0, 1))) (fun _ ↦ gadj (gC : K × K × K × K)) =
      C (-256) * prodPoly 1 := cubePull_S₂
  rw [key] at E3
  have E4 : U0DeclEquiv (evalP (prodPoly (1 : K))) (evalP (C (-256) * prodPoly (1 : K))) :=
    u0DeclEquiv_C_mul (polyMA_prodPoly 1) (by norm_num)
  exact Relation.EqvGen.trans _ _ _ E1 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ E2)
    (Relation.EqvGen.trans _ _ _ E3 (Relation.EqvGen.symm _ _ E4)))

/-- The common dilation by an eighth root `l⁸ = κ` takes `∏ X − κ` to `κ (∏ X − 1)`. -/
theorem cubePull_dilate_prodPoly [Infinite K] {κ l : K} (hl : l ^ 8 = κ) :
    cubePull (prodPoly κ) (fun _ ↦ (l, 0, 0, 1)) = C κ * prodPoly 1 := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_cubePull_prodPoly, map_mul, eval_C]
  simp only [prodPoly, map_sub, map_mul, eval_X, eval_C, Fin.prod_univ_eight]
  rw [← hl]
  ring

/-- **All `∏ X − κ` (`κ ≠ 0`) are declared equivalent** (algebraically closed, characteristic `0`). -/
theorem u0DeclEquiv_prodPoly_one [IsAlgClosed K] [CharZero K] {κ : K} (hκ : κ ≠ 0) :
    U0DeclEquiv (evalP (prodPoly κ)) (evalP (prodPoly (1 : K))) := by
  have : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq κ (by norm_num : 0 < 8)
  have hl0 : l ≠ 0 := by rintro rfl; exact hκ (by rw [← hl]; ring)
  have hpr : PoleRich (evalP (prodPoly κ)) := by rw [evalP_prodPoly]; exact poleRich_prodModel hκ
  have E := (declared_cubePull_of_poleRich (polyMA_prodPoly κ) hpr (g := (l, 0, 0, 1))
    (by simpa [gdet] using hl0)).1
  rw [cubePull_dilate_prodPoly hl] at E
  exact Relation.EqvGen.trans _ _ _ E
    (Relation.EqvGen.symm _ _ (u0DeclEquiv_C_mul (polyMA_prodPoly 1) hκ))

/-- **`∏ X − κ` is declared equivalent to `X₁X₂X₃X₇ − X₀X₄X₅X₆`** for every `κ ≠ 0`. -/
theorem u0DeclEquiv_prodPoly_binom1237 [IsAlgClosed K] [CharZero K] {κ : K} (hκ : κ ≠ 0) :
    U0DeclEquiv (evalP (prodPoly κ)) (evalP (binomialPoly 15 (1 : K))) :=
  Relation.EqvGen.trans _ _ _ (u0DeclEquiv_prodPoly_one hκ)
    (Relation.EqvGen.symm _ _ u0DeclEquiv_binom1237_prodPoly_one)

/-- The same under `U0PtEquiv`. -/
theorem u0PtEquiv_prodPoly_binom1237 [IsAlgClosed K] [CharZero K] {κ : K} (hκ : κ ≠ 0) :
    U0PtEquiv (evalP (prodPoly κ)) (evalP (binomialPoly 15 (1 : K))) :=
  (u0DeclEquiv_prodPoly_binom1237 hκ).toPt

end

end IntegrableSystems.CubeType.O2ProdMerge
