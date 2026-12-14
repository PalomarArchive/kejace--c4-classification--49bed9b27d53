module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18SecondForm

/-!
# S1.8, second pair, Möbius exit: the cross polynomial as homogenized tops (O2F-86d infra)

Pair-level Prop 86d of `docs/formalization/o2-conjS-S18-tickets.md` (`SecondPairMob`). The upper rule
is `(X₇ − p₂X₃)·aForm μ p₁ J + u3Form p₁ p₂ μ J Kd` (`spmUp`), the lower rule `bRule l (0, p₁, 0) κ`.
As for the constant exit (`CubeTypeO2ConjS1S18SecondForm`), the cross polynomial of the pair is
written exactly through homogenized upper values on the upper faces:

* `spmA`: the homogenized `aForm μ p J` (`sp2A` minus `p·v₀` times the homogenized `λ_μ`);
* `spmB`: the homogenized upper constant term. Its `Kd` part is `sp2C Kd` (`X₆·bil Kd +
  Δ′₁Δ′₂·Kd(Δ; u) = c0Z Kd`);
* **`spm_cross`**: `crossPolyV2 (tab (bRule l (0,p₁,0) κ)) (tab spmUp) i j = B_i A_j − B_j A_i`;
* **`spm_allPairs`**: all pairs from the pairs `(0, j)` once the slope of face `0` is nonzero;
* case (L) witnesses for `e = (0, p, 0)`: `typeL_mob_c0` (`λ₁ = 0`), `typeL_mob_c1` (`λ₂ = 0`),
  `typeL_mob_zero` (`λ₁ + λ₂ = 0`, `κ = 0`), `typeL_mob_g0` (`λ₁ = λ₂ = 0`, rows of `κ` proportional to
  `(λ₄, λ₅)`).

Not claimed: `SecondPairMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2PairTable O2PairTower O2Thm12Pair
open SymmetricOctic (lowerVecVal)

noncomputable section

section Ring

variable {R : Type*} [CommRing R]

/-- The homogenized `λ_μ = μ(Δ; Δ′)` on an upper face (slots `4, 5, 6` are `(n_k : d_k)`). -/
def spmLam (μ : Fin 4 → R) (v : Fin 4 → R) (n d : Fin 3 → R) : R :=
  (μ 0 * (v 1 - v 3) + μ 1 * (v 2 - v 3)) * (d 0 * d 1 * d 2) +
    μ 2 * (n 0 * d 1 * d 2 - d 0 * d 1 * n 2) + μ 3 * (d 0 * n 1 * d 2 - d 0 * d 1 * n 2)

/-- The homogenized `𝒜 = aForm μ p J` on an upper face. -/
def spmA (μ : Fin 4 → R) (p : R) (J : Fin 2 → Fin 2 → R) (v : Fin 4 → R) (n d : Fin 3 → R) : R :=
  sp2A μ J v n d - p * v 0 * spmLam μ v n d

/-- The homogenized upper constant term of `(X₇ − p₂X₃)·aForm μ p₁ J + u3Form p₁ p₂ μ J Kd`. -/
def spmB (p₁ p₂ : R) (μ : Fin 4 → R) (J Kd : Fin 2 → Fin 2 → R) (v : Fin 4 → R) (n d : Fin 3 → R) :
    R :=
  -(p₂ * v 3) * spmA μ p₁ J v n d + sp2C Kd v n d -
    p₁ * v 0 * ((Kd 0 0 * (v 1 - v 3) + Kd 1 0 * (v 2 - v 3)) * (n 0 * d 1 * d 2 - d 0 * d 1 * n 2) +
      (Kd 0 1 * (v 1 - v 3) + Kd 1 1 * (v 2 - v 3)) * (d 0 * n 1 * d 2 - d 0 * d 1 * n 2)) +
    p₂ * (-μ 0 - μ 1) * (v 1 - v 3) * (v 2 - v 3) * (d 0 * d 1 * n 2 - p₁ * v 0 * (d 0 * d 1 * d 2)) +
    (v 1 - v 3) * (v 2 - v 3) * (-(p₂ * (J 0 0 + J 1 0)) * (n 0 * d 1 * d 2 - d 0 * d 1 * n 2) +
      -(p₂ * (J 0 1 + J 1 1)) * (d 0 * n 1 * d 2 - d 0 * d 1 * n 2))

theorem map_spmA {S : Type*} [CommRing S] (φ : R →+* S) (μ : Fin 4 → R) (p : R)
    (J : Fin 2 → Fin 2 → R) (v : Fin 4 → R) (n d : Fin 3 → R) :
    φ (spmA μ p J v n d) = spmA (φ ∘ μ) (φ p) (fun a b ↦ φ (J a b)) (φ ∘ v) (φ ∘ n) (φ ∘ d) := by
  simp [spmA, spmLam, sp2A]

theorem map_spmB {S : Type*} [CommRing S] (φ : R →+* S) (p₁ p₂ : R) (μ : Fin 4 → R)
    (J Kd : Fin 2 → Fin 2 → R) (v : Fin 4 → R) (n d : Fin 3 → R) :
    φ (spmB p₁ p₂ μ J Kd v n d) = spmB (φ p₁) (φ p₂) (φ ∘ μ) (fun a b ↦ φ (J a b))
      (fun a b ↦ φ (Kd a b)) (φ ∘ v) (φ ∘ n) (φ ∘ d) := by
  simp [spmB, spmA, spmLam, sp2A, sp2C]

end Ring

variable {K : Type*} [Field K]

/-- The upper rule of the second pair with a Möbius exit. -/
def spmUp (p₁ p₂ : K) (μ : Fin 4 → K) (J Kd : Fin 2 → Fin 2 → K) : MvPolynomial (Fin 8) K :=
  (X 7 - C p₂ * X 3) * aForm μ p₁ J + u3Form p₁ p₂ μ J Kd

theorem multiAffine_spmUp (p₁ p₂ : K) (μ : Fin 4 → K) (J Kd : Fin 2 → Fin 2 → K) :
    MultiAffine (evalP (spmUp p₁ p₂ μ J Kd)) := by
  intro f i y
  fin_cases i <;> simp [evalP, spmUp, aForm, u3Form, lamF, bil, linD] <;> ring

theorem spmB_eq (p₁ p₂ : K) (μ : Fin 4 → K) (J Kd : Fin 2 → Fin 2 → K) (v : Fin 4 → K)
    (n d : Fin 3 → K) (hd : ∀ k, d k ≠ 0) :
    spmB p₁ p₂ μ J Kd v n d = d 0 * d 1 * d 2 * evalP (spmUp p₁ p₂ μ J Kd)
      ![v 0, v 1, v 2, v 3, n 0 / d 0, n 1 / d 1, n 2 / d 2, 0] := by
  have h0 := hd 0; have h1 := hd 1; have h2 := hd 2
  simp [spmB, spmA, spmLam, sp2A, sp2C, evalP, spmUp, aForm, u3Form, lamF, bil, linD]
  field_simp
  ring

theorem spmA_eq (p₁ p₂ : K) (μ : Fin 4 → K) (J Kd : Fin 2 → Fin 2 → K) (v : Fin 4 → K)
    (n d : Fin 3 → K) (hd : ∀ k, d k ≠ 0) : spmA μ p₁ J v n d = d 0 * d 1 * d 2 *
      (evalP (spmUp p₁ p₂ μ J Kd) ![v 0, v 1, v 2, v 3, n 0 / d 0, n 1 / d 1, n 2 / d 2, 1] -
        evalP (spmUp p₁ p₂ μ J Kd) ![v 0, v 1, v 2, v 3, n 0 / d 0, n 1 / d 1, n 2 / d 2, 0]) := by
  have h0 := hd 0; have h1 := hd 1; have h2 := hd 2
  simp [spmA, spmLam, sp2A, evalP, spmUp, aForm, u3Form, lamF, bil, linD]
  field_simp
  ring

/-- The homogenized upper constant term of face `i` (Möbius exit). -/
def spmBf (l : Fin 4 → K) (κ : Fin 2 → Fin 2 → K) (p₁ p₂ : K) (μ : Fin 4 → K)
    (J Kd : Fin 2 → Fin 2 → K) (i : Fin 4) : MvPolynomial (Fin 11) K :=
  spmB (C p₁) (C p₂) (C ∘ μ) (fun a b ↦ C (J a b)) (fun a b ↦ C (Kd a b)) (sp2v i)
    (fun k ↦ sp2n l ![0, p₁, 0] κ (upLow i k)) (fun k ↦ sp2d l (upLow i k))

/-- The homogenized upper slope of face `i` (Möbius exit). -/
def spmAf (l : Fin 4 → K) (κ : Fin 2 → Fin 2 → K) (p₁ : K) (μ : Fin 4 → K)
    (J : Fin 2 → Fin 2 → K) (i : Fin 4) : MvPolynomial (Fin 11) K :=
  spmA (C ∘ μ) (C p₁) (fun a b ↦ C (J a b)) (sp2v i)
    (fun k ↦ sp2n l ![0, p₁, 0] κ (upLow i k)) (fun k ↦ sp2d l (upLow i k))

/-- **The cross polynomial of the second pair with a Möbius exit.** -/
theorem spm_cross [Infinite K] (l μ : Fin 4 → K) (κ J Kd : Fin 2 → Fin 2 → K) (p₁ p₂ : K)
    (hD : ∀ c, sp2d l c ≠ 0) (i j : Fin 4) :
    crossPolyV2 (tab (bRule l ![0, p₁, 0] κ)) (tab (spmUp p₁ p₂ μ J Kd)) i j =
      spmBf l κ p₁ p₂ μ J Kd i * spmAf l κ p₁ μ J j -
        spmBf l κ p₁ p₂ μ J Kd j * spmAf l κ p₁ μ J i := by
  refine sp2_cross (multiAffine_spmUp p₁ p₂ μ J Kd) _ _ hD (fun z hz i ↦ ?_) (fun z hz i ↦ ?_) i j
  · have hd : ∀ k, t48linV l (lowerVecVal z 0 (upLow i k)) ≠ 0 := fun k ↦ by
      rw [← eval_sp2d]; exact hz _
    rw [spmBf, show (eval z : MvPolynomial (Fin 11) K → K) = (eval z : MvPolynomial (Fin 11) K →+* K)
      from rfl, map_spmB, eval_sp2v, sp2_upVec]
    simp only [comp_def, eval_sp2n, eval_sp2d, eval_C]
    rw [spmB_eq _ _ _ _ _ _ _ _ hd]
    simp only [dProd, t48lowA_bRule]
  · have hd : ∀ k, t48linV l (lowerVecVal z 0 (upLow i k)) ≠ 0 := fun k ↦ by
      rw [← eval_sp2d]; exact hz _
    rw [spmAf, show (eval z : MvPolynomial (Fin 11) K → K) = (eval z : MvPolynomial (Fin 11) K →+* K)
      from rfl, map_spmA, eval_sp2v, sp2_upVec, sp2_upVec]
    simp only [comp_def, eval_sp2n, eval_sp2d, eval_C]
    rw [spmA_eq _ p₂ _ _ Kd _ _ _ hd]
    simp only [dProd, t48lowA_bRule]

section Aeval

variable {σ : Type*}

theorem aeval_spmBf (l : Fin 4 → K) (κ : Fin 2 → Fin 2 → K) (p₁ p₂ : K) (μ : Fin 4 → K)
    (J Kd : Fin 2 → Fin 2 → K) (i : Fin 4) (z : Fin 11 → MvPolynomial σ K) :
    aeval z (spmBf l κ p₁ p₂ μ J Kd i) = spmB (C p₁) (C p₂) (C ∘ μ) (fun a b ↦ C (J a b))
      (fun a b ↦ C (Kd a b)) (t48wv z i)
      (fun k ↦ aeval z (sp2n l ![0, p₁, 0] κ (upLow i k))) (fun k ↦ aeval z (sp2d l (upLow i k))) := by
  rw [spmBf, ← AlgHom.coe_toRingHom, map_spmB]
  congr 1
  · simp
  · simp
  · ext j; simp
  · ext a b; simp
  · ext a b; simp
  · ext j; fin_cases i <;> fin_cases j <;> simp [sp2v, t48wv]

theorem aeval_spmAf (l : Fin 4 → K) (κ : Fin 2 → Fin 2 → K) (p₁ : K) (μ : Fin 4 → K)
    (J : Fin 2 → Fin 2 → K) (i : Fin 4) (z : Fin 11 → MvPolynomial σ K) :
    aeval z (spmAf l κ p₁ μ J i) = spmA (C ∘ μ) (C p₁) (fun a b ↦ C (J a b)) (t48wv z i)
      (fun k ↦ aeval z (sp2n l ![0, p₁, 0] κ (upLow i k))) (fun k ↦ aeval z (sp2d l (upLow i k))) := by
  rw [spmAf, ← AlgHom.coe_toRingHom, map_spmA]
  congr 1
  · ext j; simp
  · simp
  · ext a b; simp
  · ext j; fin_cases i <;> fin_cases j <;> simp [sp2v, t48wv]

end Aeval

/-- **All pairs** from the pairs `(0, j)`, once the homogenized slope of face `0` is nonzero. -/
theorem spm_allPairs [Infinite K] {l μ : Fin 4 → K} {κ J Kd : Fin 2 → Fin 2 → K} {p₁ p₂ : K}
    (hl : l 2 ≠ 0 ∨ l 3 ≠ 0)
    (h : PairCons (bRule l ![0, p₁, 0] κ) ((X 7 - C p₂ * X 3) * aForm μ p₁ J + u3Form p₁ p₂ μ J Kd))
    (hA : spmAf l κ p₁ μ J 0 ≠ 0) (i j : Fin 4) :
    spmBf l κ p₁ p₂ μ J Kd i * spmAf l κ p₁ μ J j - spmBf l κ p₁ p₂ μ J Kd j * spmAf l κ p₁ μ J i = 0 := by
  have hD := sp2d_ne_zero hl
  have e : ∀ j, spmBf l κ p₁ p₂ μ J Kd 0 * spmAf l κ p₁ μ J j -
      spmBf l κ p₁ p₂ μ J Kd j * spmAf l κ p₁ μ J 0 = 0 := fun j ↦ by
    rw [← spm_cross l μ κ J Kd p₁ p₂ hD]; exact h j
  have key : spmAf l κ p₁ μ J 0 * (spmBf l κ p₁ p₂ μ J Kd i * spmAf l κ p₁ μ J j -
      spmBf l κ p₁ p₂ μ J Kd j * spmAf l κ p₁ μ J i) = 0 := by
    linear_combination spmAf l κ p₁ μ J i * e j - spmAf l κ p₁ μ J j * e i
  exact (mul_eq_zero.mp key).resolve_left hA

/-! ## Case (L) for `e = (0, p, 0)` -/

private theorem totalDegree_lin_le (u v : K) (w : MvPolynomial (Fin 8) K) (hw : w.totalDegree ≤ 1) :
    (w + C u * (X 1 - X 3) + C v * (X 2 - X 3)).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le hw ?_)) ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> simp [totalDegree_X]
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> simp [totalDegree_X]

private theorem totalDegree_X7_sub_le (p : K) : (X 7 - C p * X 3 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 := by
  refine (totalDegree_sub _ _).trans (max_le (by simp [totalDegree_X]) ?_)
  refine (totalDegree_mul _ _).trans ?_
  simp [totalDegree_X]

/-- The general witness: `bRule l (0,p,0) κ = λ·(X₇ − pX₃ + uΔ₁ + vΔ₂)` when `κ_{0j} = u·λ_{4+j}`,
`κ_{1j} = v·λ_{4+j}` and the `Δ₁²`, `Δ₂²`, `Δ₁Δ₂` terms match. -/
theorem typeL_mob_of (l : Fin 4 → K) (p u v : K) (κ : Fin 2 → Fin 2 → K) (h1 : l 0 * u = 0)
    (h2 : l 1 * v = 0) (h3 : l 0 * v + l 1 * u = -(p * (l 0 + l 1))) (h00 : κ 0 0 = u * l 2)
    (h01 : κ 0 1 = u * l 3) (h10 : κ 1 0 = v * l 2) (h11 : κ 1 1 = v * l 3) :
    TypeL l ![0, p, 0] κ := by
  refine ⟨X 7 - C p * X 3 + C u * (X 1 - X 3) + C v * (X 2 - X 3),
    totalDegree_lin_le u v _ (totalDegree_X7_sub_le p), ?_⟩
  rw [bRule, lamF, h00, h01, h10, h11]
  simp only [map_mul, map_zero, map_add, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  have e1 : C (l 0) * C u = (0 : MvPolynomial (Fin 8) K) := by rw [← map_mul, h1, map_zero]
  have e2 : C (l 1) * C v = (0 : MvPolynomial (Fin 8) K) := by rw [← map_mul, h2, map_zero]
  have e3 : C (l 0) * C v + C (l 1) * C u = -(C p * (C (l 0) + C (l 1)) : MvPolynomial (Fin 8) K) := by
    simp only [← map_mul, ← map_add, ← map_neg, h3]
  linear_combination -(X 1 - X 3) * (X 1 - X 3) * e1 - (X 2 - X 3) * (X 2 - X 3) * e2 -
    (X 1 - X 3) * (X 2 - X 3) * e3

/-- Case (L), `λ₁ = 0`: `κ_{0j} = −p·λ_{4+j}`, `κ_{1j} = 0`. -/
theorem typeL_mob_c0 (l : Fin 4 → K) (p : K) (κ : Fin 2 → Fin 2 → K) (h0 : l 0 = 0)
    (h00 : κ 0 0 = -p * l 2) (h01 : κ 0 1 = -p * l 3) (h10 : κ 1 0 = 0) (h11 : κ 1 1 = 0) :
    TypeL l ![0, p, 0] κ :=
  typeL_mob_of l p (-p) 0 κ (by rw [h0, zero_mul]) (mul_zero _) (by rw [h0]; ring) h00 h01
    (by rw [h10, zero_mul]) (by rw [h11, zero_mul])

/-- Case (L), `λ₂ = 0`: `κ_{1j} = −p·λ_{4+j}`, `κ_{0j} = 0`. -/
theorem typeL_mob_c1 (l : Fin 4 → K) (p : K) (κ : Fin 2 → Fin 2 → K) (h1 : l 1 = 0)
    (h00 : κ 0 0 = 0) (h01 : κ 0 1 = 0) (h10 : κ 1 0 = -p * l 2) (h11 : κ 1 1 = -p * l 3) :
    TypeL l ![0, p, 0] κ :=
  typeL_mob_of l p 0 (-p) κ (mul_zero _) (by rw [h1, zero_mul]) (by rw [h1]; ring)
    (by rw [h00, zero_mul]) (by rw [h01, zero_mul]) h10 h11

/-- Case (L), `λ₁ + λ₂ = 0`, `κ = 0`. -/
theorem typeL_mob_zero (l : Fin 4 → K) (p : K) (κ : Fin 2 → Fin 2 → K) (h : l 0 + l 1 = 0)
    (h00 : κ 0 0 = 0) (h01 : κ 0 1 = 0) (h10 : κ 1 0 = 0) (h11 : κ 1 1 = 0) :
    TypeL l ![0, p, 0] κ :=
  typeL_mob_of l p 0 0 κ (mul_zero _) (mul_zero _) (by rw [h]; ring) (by rw [h00, zero_mul])
    (by rw [h01, zero_mul]) (by rw [h10, zero_mul]) (by rw [h11, zero_mul])

/-- Case (L), `λ₁ = λ₂ = 0`: the rows of `κ` are proportional to `(λ₄, λ₅)`. -/
theorem typeL_mob_g0 (l : Fin 4 → K) (p : K) (κ : Fin 2 → Fin 2 → K) (h0 : l 0 = 0) (h1 : l 1 = 0)
    (h2 : l 2 ≠ 0) (e0 : κ 0 1 * l 2 = κ 0 0 * l 3) (e1 : κ 1 1 * l 2 = κ 1 0 * l 3) :
    TypeL l ![0, p, 0] κ :=
  typeL_mob_of l p (κ 0 0 / l 2) (κ 1 0 / l 2) κ (by rw [h0, zero_mul]) (by rw [h1, zero_mul])
    (by rw [h0, h1]; ring) (by field_simp) (by field_simp; linear_combination e0) (by field_simp)
    (by field_simp; linear_combination e1)

end

end IntegrableSystems.CubeType.O2ConjS1
