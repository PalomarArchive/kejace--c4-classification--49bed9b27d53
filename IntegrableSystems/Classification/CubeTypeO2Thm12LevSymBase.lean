module

public import IntegrableSystems.Classification.CubeTypeO2Thm12Close
public import IntegrableSystems.Classification.CubeTypeO2Thm5Ident
public import IntegrableSystems.Classification.CubeTypeO2ListAffineCore
public import IntegrableSystems.Classification.CubeTypeO2ListMiwaCore

/-!
# Level symmetries: tools (T12.10, T12.11)

Notes `docs/conjectures/o2-thm12-lean.md`; jet tower `docs/conjectures/o2-jet-tower.md` §13.4.

* `nn`, `dd`: numerator and denominator of a slot datum; `eval_cubePull_monoSum`: the evaluated
  cube pullback of a sum of squarefree monomials (used at points where some denominators vanish,
  the pole arguments of §13.4).
* `eval_cubePull_aff`: for affine slot data `(a, b, 0, 1)` the pullback is the substitution
  `x ↦ a x + b`.
* `levSym_smul`, `twistOK_smul`: rescaling every level map by a nonzero scalar changes the level
  symmetry equation and the twist only by nonzero constants.
* `twistOK_u0AffPoly`, `twistOK_u0MiwaPoly`, `twistOK_u0EdgeQuad`, `twistOK_binomialPoly`,
  `twistOK_prodPoly`: the targets of the level twists (§13.4, last column) are in `IrrClass` and
  pole-rich.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12LevSym

open Function Finset MvPolynomial
open O2MainConditional O2Thm5Statement O2SepIrr O2Thm12 MixedTwistedPole O2Thm5Cases
open O2SepLevelTwist O2Thm12Close O2Thm5Ident O2ListAffine O2ListMiwa O2ListEdgeQuad
open O2ListPoleRich QuarticBinomials O2ProdMerge

noncomputable section

variable {K : Type*} [Field K]

/-! ## Evaluating cube pullbacks -/

/-- Numerator of a slot datum at `t`. -/
def nn (g : K × K × K × K) (t : K) : K := g.1 * t + g.2.1

/-- Denominator of a slot datum at `t`. -/
def dd (g : K × K × K × K) (t : K) : K := g.2.2.1 * t + g.2.2.2

theorem cubePull_add' (P Q : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K) :
    cubePull (P + Q) μ = cubePull P μ + cubePull Q μ := by
  simp [cubePull, add_mul, sum_add_distrib]

theorem cubePull_sum' {m : ℕ} (f : Fin m → MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K) :
    cubePull (∑ j, f j) μ = ∑ j, cubePull (f j) μ := by
  simp only [cubePull, coeff_sum, map_sum, sum_mul]
  exact sum_comm

/-- **Evaluated pullback of a sum of squarefree monomials.** -/
theorem eval_cubePull_monoSum {m : ℕ} (a : Fin m → K) (S : Fin m → Finset (Fin 8))
    (μ : Fin 8 → K × K × K × K) (x : Fin 8 → K) :
    eval x (cubePull (∑ j, C (a j) * ∏ k ∈ S j, X k) μ) =
      ∑ j, a j * ∏ k, (if k ∈ S j then nn (μ k) (x k) else dd (μ k) (x k)) := by
  rw [cubePull_sum', map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [cubePull_C_mul, map_mul, eval_C, HomRedQuartic.cubePull_prod_X, map_prod]
  congr 1
  refine prod_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp [nn, dd]

/-- **Affine slot data substitute**: `cubePull P (a, b, 0, 1)` evaluates as `P(a x + b)`. -/
theorem eval_cubePull_aff {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (a b : Fin 8 → K)
    (x : Fin 8 → K) :
    eval x (cubePull P (fun v ↦ (a v, b v, 0, 1))) = eval (fun v ↦ a v * x v + b v) P := by
  conv_rhs => rw [← cubePull_id hP]
  rw [eval_cubePull, eval_cubePull]
  simp

/-! ## Rescaling the level maps -/

/-- The level scalars of the twist of a rescaled `σ`. -/
def twScal (s : Fin 4 → K) : Fin 4 → K := ![1, s 0, s 1 * s 0, s 2 * (s 1 * s 0)]

theorem twistMaps_smul (σ : Fin 4 → K × K × K × K) (s : Fin 4 → K) (k : Fin 4) :
    twistMaps (fun k ↦ gmul (σ k) (s k, 0, 0, s k)) k =
      gmul (twistMaps σ k) (twScal s k, 0, 0, twScal s k) := by
  fin_cases k <;> simp only [twistMaps, twScal] <;>
    simp [gmul] <;>
    generalize σ 0 = m0 <;> generalize σ 1 = m1 <;> generalize σ 2 = m2 <;>
    obtain ⟨a0, b0, c0, d0⟩ := m0 <;> obtain ⟨a1, b1, c1, d1⟩ := m1 <;>
    obtain ⟨a2, b2, c2, d2⟩ := m2 <;>
    simp only [] <;> (try refine ⟨?_, ?_, ?_, ?_⟩) <;> ring

theorem cubePull_levelLift_smul {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (σ : Fin 4 → K × K × K × K) (s : Fin 4 → K) :
    cubePull A (levelLift fun k ↦ gmul (σ k) (s k, 0, 0, s k)) =
      C (∏ v, s (levelMap v)) * cubePull A (levelLift σ) := by
  rw [← cubePull_scalar_all (polyMA_cubePull A _), cubePull_cubePull hA]
  rfl

theorem cubePull_twistLift_smul {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (σ : Fin 4 → K × K × K × K) (s : Fin 4 → K) :
    cubePull A (twistLift fun k ↦ gmul (σ k) (s k, 0, 0, s k)) =
      C (∏ v, twScal s (levelMap v)) * cubePull A (twistLift σ) := by
  rw [← cubePull_scalar_all (polyMA_cubePull A _), cubePull_cubePull hA]
  congr 1
  funext v
  exact twistMaps_smul σ s (levelMap v)

theorem twScal_ne_zero {s : Fin 4 → K} (hs : ∀ k, s k ≠ 0) (k : Fin 4) : twScal s k ≠ 0 := by
  have := hs 0; have := hs 1; have := hs 2
  fin_cases k <;> simp [twScal] <;> simp_all

/-- **Rescaling** `σ_k = σ'_k · s_k`: the level symmetry equation and the twist pass to `σ'`. -/
theorem twistOK_of_smul {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    {σ σ' : Fin 4 → K × K × K × K} {s : Fin 4 → K} (hs : ∀ k, s k ≠ 0)
    (hσ : σ = fun k ↦ gmul (σ' k) (s k, 0, 0, s k)) {e : K} (he : e ≠ 0)
    (hsym : A = C e * cubePull A (levelLift σ))
    (h : ∀ e' : K, e' ≠ 0 → A = C e' * cubePull A (levelLift σ') →
      TwistOK (cubePull A (twistLift σ'))) :
    TwistOK (cubePull A (twistLift σ)) := by
  have hP : (∏ v, s (levelMap v)) ≠ 0 := prod_ne_zero_iff.mpr fun v _ ↦ hs _
  have hQ : (∏ v, twScal s (levelMap v)) ≠ 0 := prod_ne_zero_iff.mpr fun v _ ↦ twScal_ne_zero hs _
  subst hσ
  rw [cubePull_levelLift_smul hA, ← mul_assoc, ← C_mul] at hsym
  rw [cubePull_twistLift_smul hA]
  exact (h _ (mul_ne_zero he hP) hsym).C_mul (polyMA_cubePull _ _) hQ

/-! ## Affine level maps -/

/-- The scalings of the twist of affine level maps. -/
def twLam (lam : Fin 4 → K) : Fin 4 → K := ![1, lam 0, lam 1 * lam 0, lam 2 * (lam 1 * lam 0)]

/-- The translations of the twist of affine level maps. -/
def twT (lam t : Fin 4 → K) : Fin 4 → K :=
  ![0, t 0, lam 1 * t 0 + t 1, lam 2 * (lam 1 * t 0 + t 1) + t 2]

theorem twistMaps_aff (lam t : Fin 4 → K) (k : Fin 4) :
    twistMaps (fun k ↦ (lam k, t k, 0, 1)) k = (twLam lam k, twT lam t k, 0, 1) := by
  fin_cases k <;> simp [twistMaps, twLam, twT, gmul] <;> ring

theorem twistLift_aff (lam t : Fin 4 → K) :
    twistLift (fun k ↦ (lam k, t k, 0, 1)) =
      fun v ↦ (twLam lam (levelMap v), twT lam t (levelMap v), 0, 1) := by
  funext v; exact twistMaps_aff lam t (levelMap v)

/-- **Reduction to normalised affine level maps**: if every level map is affine, the level
symmetry equation reads `A(x) = e·A(λx + t)`, and the twist is a substitution. -/
theorem twistOK_of_affine {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    {σ : Fin 4 → K × K × K × K} (hdet : ∀ k, gdet (σ k) ≠ 0) (hw : ∀ k, (σ k).2.2.1 = 0)
    {e : K} (he : e ≠ 0) (hsym : A = C e * cubePull A (levelLift σ))
    (h : ∀ lam t : Fin 4 → K, (∀ k, lam k ≠ 0) → ∀ e' : K, e' ≠ 0 →
      (∀ x, eval x A = e' * eval (fun v ↦ lam (levelMap v) * x v + t (levelMap v)) A) →
      TwistOK (cubePull A (twistLift fun k ↦ (lam k, t k, 0, 1)))) :
    TwistOK (cubePull A (twistLift σ)) := by
  have hs : ∀ k, (σ k).2.2.2 ≠ 0 ∧ (σ k).1 ≠ 0 := fun k ↦ by
    have h := hdet k
    rw [gdet, hw k, mul_zero, sub_zero] at h
    exact ⟨right_ne_zero_of_mul h, left_ne_zero_of_mul h⟩
  refine twistOK_of_smul hA (σ' := fun k ↦ ((σ k).1 / (σ k).2.2.2, (σ k).2.1 / (σ k).2.2.2, 0, 1))
    (s := fun k ↦ (σ k).2.2.2) (fun k ↦ (hs k).1) ?_ he hsym ?_
  · funext k
    have h1 := (hs k).1
    have hc := hw k
    generalize σ k = g at h1 hc ⊢
    obtain ⟨a, b, c, d⟩ := g
    simp only at h1 hc ⊢
    subst hc
    simp only [gmul, mul_zero, add_zero, zero_mul, one_mul, zero_add, Prod.mk.injEq]
    refine ⟨(div_mul_cancel₀ a h1).symm, (div_mul_cancel₀ b h1).symm, ?_⟩ <;> trivial
  · intro e' he' hsym'
    refine h (fun k ↦ (σ k).1 / (σ k).2.2.2) (fun k ↦ (σ k).2.1 / (σ k).2.2.2)
      (fun k ↦ div_ne_zero (hs k).2 (hs k).1) e' he' fun x ↦ ?_
    have := congrArg (MvPolynomial.eval x) hsym'
    rw [map_mul, eval_C] at this
    rw [this]
    congr 1
    exact eval_cubePull_aff hA _ _ x

/-! ## The targets of the level twists -/

theorem twistOK_u0AffPoly [Infinite K] {p q r : K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (c : K) : TwistOK (u0AffPoly 1 p q r c) := by
  have e : u0AffPoly 1 p q r c = u0AffPoly 1 p q r 0 + C c := by simp [u0AffPoly]
  refine ⟨irrClass_of_u0Family (k := .affine) (by
    rw [e]; exact u0Family_affine_add_C (u0Family_affine_u0AffPoly hp hq hr) c), ?_⟩
  have ev : evalP (u0AffPoly 1 p q r c) =
      fun f ↦ c + linear ![1, p, q, r, p * q, p * r, q * r, p * q * r] f := by
    funext f; simp [evalP, u0AffPoly, linear]; ring
  rw [ev]
  refine poleRich_affine (by simp [hp, hq, hr]) ?_ (by simp [hp, hq]) (by simp [hp, hr])
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

theorem twistOK_u0MiwaPoly [CharZero K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    TwistOK (u0MiwaPoly a b) := by
  refine ⟨irrClass_of_u0Family (k := .miwa) ⟨0, a, b, ha, hb, (u0Transl_zero _).symm⟩, ?_⟩
  have ev : evalP (u0MiwaPoly a b) = evalP (miwaPoly a b) := by
    funext f; rw [evalP_miwaPoly]; simp [evalP, u0MiwaPoly]
  rw [ev]; exact poleRich_miwaPoly ha hb

theorem twistOK_u0EdgeQuad [CharZero K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (c : K) :
    TwistOK (u0EdgeQuad a b c) :=
  ⟨irrClass_of_u0Family (k := .edge) (u0Family_edge a b c ha hb), poleRich_u0EdgeQuad ha hb c⟩

theorem twistOK_binomialPoly [CharZero K] {i : Fin 35} (hi : i ∈ agreeingIndices) {κ : K}
    (hκ : κ ≠ 0) : TwistOK (binomialPoly i κ) :=
  ⟨⟨.binom i κ, ⟨hi, hκ⟩, Relation.EqvGen.refl _⟩, poleRich_binomialPoly hi hκ⟩

theorem twistOK_prodPoly [IsAlgClosed K] [CharZero K] {κ : K} (hκ : κ ≠ 0) :
    TwistOK (prodPoly κ) := by
  have : Infinite K := IsAlgClosed.instInfinite
  refine ⟨⟨.binom 15 1, ⟨by decide, one_ne_zero⟩, u0DeclEquiv_prodPoly_binom1237 hκ⟩, ?_⟩
  rw [evalP_prodPoly]; exact poleRich_prodModel hκ

end

end IntegrableSystems.CubeType.O2Thm12LevSym
