module

public import IntegrableSystems.Classification.CubeTypeO2Thm12FirstJet
public import IntegrableSystems.Classification.CubeTypeO2Thm5Cases

/-!
# The `thm12` input: skeleton (O2F-18) and the normalisation `Thm12Norm` (T12.2)

Plan `docs/formalization/o2-formalization-plan.md` §5.2; notes `docs/conjectures/o2-thm12-lean.md`;
jet tower `docs/conjectures/o2-jet-tower.md` §8.2, §13 (Theorems 8.2, 10, 12).

Definitions as in the plan: `trAt` (from `O2PairTower`), `levelLift`, `loLift`, `upLift`,
`PairTower` (from `O2PairTower`), `PairNormN`, `T10Rep`, and the three named statements

* `Thm12Norm`: normalisation (Proposition 8.1 and Theorem 8.2);
* `Thm12Pair`: Theorem 10 (consistent pairs with a non-degenerate first jet);
* `Thm12Close`: the closing step of Theorem 12 (Lemma 11 and the `LevSym` table of §13.4).

Proved here:

* **`thm12Norm`**: `Thm12Norm` holds (`K` infinite). From `LevelReg` the level-datum pair tower
  vanishes (`pairTower_level`), Theorem 8.2 holds (`pairJetOne_of_pairTower`), and the five level
  scalings and two scalars bring both first jets to `segreVec p q 1`; the normalised pair is a
  scaled level frame of `R`, so its tower vanishes (`pairTower_frame`).
* **`thm12_of`**: the `thm12` input of `o2_main_decl_irrClass` from `Thm12Pair` and `Thm12Close`
  (with `thm12Norm`); the glue inverts the level lift by the adjugates.
* `thm12_of'`: the same with `Thm12Norm` as a hypothesis (the signature of the plan).

Not claimed: `Thm12Pair`, `Thm12Close`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12

open Function Finset MvPolynomial
open O2MainConditional O2Thm5Statement O2Thm5Segre O2Thm5Cases O2SepIrr
open O2PairTable O2Thm12Pair O2PairTower O2Thm12FirstJet

noncomputable section

variable {K : Type*} [Field K]

/-- A slot datum that depends on the level only. -/
def levelLift (h : Fin 4 → K × K × K × K) : Fin 8 → K × K × K × K := fun v ↦ h (levelMap v)

/-- Lower level lift of five level maps `μ₀ … μ₄`. -/
def loLift (μ : Fin 5 → K × K × K × K) : Fin 8 → K × K × K × K :=
  levelLift fun k ↦ μ k.castSucc

/-- Upper level lift of five level maps `μ₀ … μ₄`. -/
def upLift (μ : Fin 5 → K × K × K × K) : Fin 8 → K × K × K × K :=
  levelLift fun k ↦ μ k.succ

/-- The pair form (N): both rules vanish at `0`, both first jets are `L_{p,q,1}`, consistent. -/
def PairNormN (Plo Pup : MvPolynomial (Fin 8) K) (p q : K) : Prop :=
  PolyMA Plo ∧ PolyMA Pup ∧ eval (fun _ ↦ (0 : K)) Plo = 0 ∧ eval (fun _ ↦ (0 : K)) Pup = 0 ∧
    grad Plo 0 = segreVec p q 1 ∧ grad Pup 0 = segreVec p q 1 ∧ p ≠ 0 ∧ q ≠ 0 ∧
    PairTower Plo Pup

/-- Representatives that Theorem 10 can produce (everything but Schwarzian BKP). -/
def T10Rep (a : IrrRep K) : Prop := a.Valid ∧ ∀ γ, a ≠ .sbkp γ

/-- Normalisation (Proposition 8.1 + Theorem 8.2). -/
def Thm12Norm : Prop :=
  ∀ R : MvPolynomial (Fin 8) K, PolyMA R → GenericAgree (evalP R) → LevelReg R →
    ∃ ν : Fin 5 → K × K × K × K, (∀ k, gdet (ν k) ≠ 0) ∧ ∃ c c' p q : K, c ≠ 0 ∧ c' ≠ 0 ∧
      PairNormN (C c * cubePull R (loLift ν)) (C c' * cubePull R (upLift ν)) p q

/-- Theorem 10 (consistent pairs with a non-degenerate first jet). -/
def Thm12Pair : Prop :=
  ∀ (Plo Pup : MvPolynomial (Fin 8) K) (p q : K), PairNormN Plo Pup p q →
    ∃ a : IrrRep K, T10Rep a ∧ ∃ μ : Fin 5 → K × K × K × K, (∀ k, gdet (μ k) ≠ 0) ∧
      ∃ c c' : K, c ≠ 0 ∧ c' ≠ 0 ∧ Plo = C c * cubePull (irrPoly a) (loLift μ) ∧
        Pup = C c' * cubePull (irrPoly a) (upLift μ)

/-- Closing (proof of Theorem 12, Lemma 11 and the `LevSym` table of §13.4). -/
def Thm12Close : Prop :=
  ∀ (R : MvPolynomial (Fin 8) K) (a : IrrRep K) (μ : Fin 5 → K × K × K × K),
    PolyMA R → GenericAgree (evalP R) → T10Rep a → (∀ k, gdet (μ k) ≠ 0) →
    (∃ c, c ≠ 0 ∧ R = C c * cubePull (irrPoly a) (loLift μ)) →
    (∃ c', c' ≠ 0 ∧ R = C c' * cubePull (irrPoly a) (upLift μ)) → IrrClass R

/-! ## Frames as level lifts -/

/-- The affine level maps `x ↦ λ_k x + β_k`. -/
def affLev (lam β : Fin 5 → K) : Fin 5 → K × K × K × K := fun k ↦ (lam k, β k, 0, 1)

theorem loLift_affLev (lam β : Fin 5 → K) : loLift (affLev lam β) = frame lvLo lam β := by
  funext v; fin_cases v <;> rfl

theorem upLift_affLev (lam β : Fin 5 → K) : upLift (affLev lam β) = frame lvUp lam β := by
  funext v; fin_cases v <;> rfl

/-! ## Gradients of frames -/

/-- The affine substitution of a frame. -/
def affSub (lv : Fin 8 → Fin 5) (α β : Fin 5 → K) : Fin 8 → MvPolynomial (Fin 8) K :=
  fun w ↦ C (α (lv w)) * X w + C (β (lv w))

theorem cubePull_frame_eq_aeval {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (lv : Fin 8 → Fin 5) (α β : Fin 5 → K) :
    cubePull R (frame lv α β) = aeval (affSub lv α β) R := by
  conv_rhs => rw [← Multiaffine.polynomial_recover R hR]
  simp [cubePull, frame, affSub, Multiaffine.polynomial, Multiaffine.recover, map_sum, map_prod]

theorem pderiv_aeval_affSub (lv : Fin 8 → Fin 5) (α β : Fin 5 → K) (v : Fin 8)
    (R : MvPolynomial (Fin 8) K) :
    pderiv v (aeval (affSub lv α β) R) = C (α (lv v)) * aeval (affSub lv α β) (pderiv v R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, hp,
      affSub, pderiv_C, Derivation.leibniz, mul_zero, add_zero]
    by_cases h : v = n
    · subst h; simp; ring
    · simp [Pi.single_apply, Ne.symm h, h]; ring

theorem grad_frame {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (lv : Fin 8 → Fin 5)
    (α β : Fin 5 → K) (c : K) (v : Fin 8) :
    grad (C c * cubePull R (frame lv α β)) 0 v =
      c * (α (lv v) * eval (fun w ↦ β (lv w)) (pderiv v R)) := by
  rw [grad, cubePull_frame_eq_aeval hR, Derivation.leibniz, pderiv_C, smul_zero, add_zero,
    smul_eq_mul, map_mul, eval_C, pderiv_aeval_affSub, map_mul, eval_C,
    O2GuardPoleSquare.eval_aeval_gen]
  congr 3
  exact congrArg _ (funext fun w ↦ by simp [affSub])

theorem eval_zero_frame {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (lv : Fin 8 → Fin 5)
    (α β : Fin 5 → K) (c : K) :
    eval (fun _ ↦ (0 : K)) (C c * cubePull R (frame lv α β)) =
      c * eval (fun w ↦ β (lv w)) R := by
  rw [map_mul, eval_C, eval_cubePull_frame hR]; simp

theorem polyMA_C_mul_cubePull (c : K) (R : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K) :
    PolyMA (C c * cubePull R μ) := fun v ↦
  (degreeOf_C_mul_le _ v _).trans (polyMA_cubePull R μ v)

/-! ## The normalisation -/

/-- The level scalings bringing the pair of first jets `(g, h)` to `(L_{p,q,1}, L_{p,q,1})`. -/
def normLam (g h : Fin 8 → K) : Fin 5 → K :=
  ![g 5 * g 6 * g 7 / (g 4 ^ 2 * g 0), g 5 * g 7 / (g 4 * g 1), g 7 / g 4, 1, h 4 / h 7]

theorem normLam_ne_zero {g h : Fin 8 → K} (hg : ∀ v, g v ≠ 0) (hh : ∀ v, h v ≠ 0) (k : Fin 5) :
    normLam g h k ≠ 0 := by
  have := hg 0; have := hg 1; have := hg 4; have := hg 5; have := hg 6; have := hg 7
  have := hh 4; have := hh 7
  fin_cases k <;> simp [normLam] <;> simp_all

/-- **Theorem 8.2, normal form**: the first-jet equations with all entries nonzero give the
normalised gradients. -/
theorem normal_grads {g h : Fin 8 → K} (hg : ∀ v, g v ≠ 0) (hh : ∀ v, h v ≠ 0)
    (hJ : PairJetOne g h) :
    (fun v ↦ (g 7)⁻¹ * (normLam g h (lvLo v) * g v)) = segreVec (g 6 / g 4) (g 5 / g 4) 1 ∧
      (fun v ↦ (h 4)⁻¹ * (normLam g h (lvUp v) * h v)) = segreVec (g 6 / g 4) (g 5 / g 4) 1 := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := hJ
  have g0 := hg 0; have g1 := hg 1; have g4 := hg 4; have g7 := hg 7
  have h4 := hh 4; have h7 := hh 7
  have L1 : g 5 * g 2 = g 6 * g 1 := mul_left_cancel₀ h4 (by
    linear_combination -g 2 * r5 - g 4 * r2 + g 1 * r7)
  have L2 : g 3 * g 4 = g 6 * g 1 := mul_left_cancel₀ h4 (by
    linear_combination -g 4 * (r2 + r3) + g 1 * r7)
  refine ⟨funext fun v ↦ ?_, funext fun v ↦ ?_⟩ <;> fin_cases v <;>
    simp [normLam, segreVec, lvLo, lvUp] <;> field_simp
  all_goals first
    | ring1
    | linear_combination g 5 * g 7 * L1
    | linear_combination g 5 * g 7 * L2
    | linear_combination g 5 * L2
    | linear_combination L1
    | linear_combination g 4 * r1 + g 1 * r7
    | linear_combination g 5 * (g 4 * r1 + g 1 * r7)
    | linear_combination r4 + r5
    | linear_combination r6 + r7
    | linear_combination g 4 * r8 + g 5 * r7
    | linear_combination r5
    | linear_combination r7

theorem grad_trAt_frame {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (lv : Fin 8 → Fin 5)
    (β : Fin 5 → K) (v : Fin 8) :
    grad (trAt (fun w ↦ β (lv w)) R) 0 v = eval (fun w ↦ β (lv w)) (pderiv v R) := by
  have h := grad_frame hR lv (fun _ ↦ 1) β 1 v
  rw [C_1, one_mul] at h
  rw [trAt_eq_frame, h]; ring

/-- **`Thm12Norm` holds** (T12.2): Proposition 8.1, Theorem 8.2 and the level scalings. -/
theorem thm12Norm [Infinite K] : Thm12Norm (K := K) := by
  rintro R hR hG ⟨a₀, a₁, a₂, hs1, hs2, hlo, hup⟩
  set a₃ := solve (evalP R) (loPt a₀ a₁ a₂ 0) with ha₃
  set a₄ := solve (evalP R) (loPt a₁ a₂ a₃ 0) with ha₄
  have e0 := eval_loPt_solve hR hs1
  have e1 := eval_loPt_solve hR hs2
  have hT := pairTower_level hR hG hs1 rfl hs2 rfl
  rw [loPt_eq a₀ a₁ a₂ a₃ a₄] at hlo e0 hT
  rw [loPt_eq_up a₀ a₁ a₂ a₃ a₄] at hup e1 hT
  set β : Fin 5 → K := ![a₀, a₁, a₂, a₃, a₄] with hβ
  set g : Fin 8 → K := fun v ↦ eval (fun w ↦ β (lvLo w)) (pderiv v R) with hgdef
  set h : Fin 8 → K := fun v ↦ eval (fun w ↦ β (lvUp w)) (pderiv v R) with hhdef
  have hg : ∀ v, g v ≠ 0 := hlo
  have hh : ∀ v, h v ≠ 0 := hup
  have hgr : grad (trAt (fun w ↦ β (lvLo w)) R) 0 = g := funext (grad_trAt_frame hR lvLo β)
  have hhr : grad (trAt (fun w ↦ β (lvUp w)) R) 0 = h := funext (grad_trAt_frame hR lvUp β)
  have hJ := pairJetOne_of_pairTower hT (by rw [hgr]; exact hg 7) (by rw [hhr]; exact hh 7)
  rw [hgr, hhr] at hJ
  obtain ⟨n1, n2⟩ := normal_grads hg hh hJ
  refine ⟨affLev (normLam g h) β, fun k ↦ ?_, (g 7)⁻¹, (h 4)⁻¹, g 6 / g 4, g 5 / g 4,
    inv_ne_zero (hg 7), inv_ne_zero (hh 4), ?_⟩
  · simpa [affLev, gdet] using normLam_ne_zero hg hh k
  rw [loLift_affLev, upLift_affLev]
  refine ⟨polyMA_C_mul_cubePull _ _ _, polyMA_C_mul_cubePull _ _ _, ?_, ?_, ?_, ?_,
    div_ne_zero (hg 6) (hg 4), div_ne_zero (hg 5) (hg 4), pairTower_frame hR hG _ β _ _ e0 e1⟩
  · rw [eval_zero_frame hR, e0, mul_zero]
  · rw [eval_zero_frame hR, e1, mul_zero]
  · funext v; rw [grad_frame hR]; exact congrFun n1 v
  · funext v; rw [grad_frame hR]; exact congrFun n2 v

/-! ## The glue -/

/-- **Inverting a level lift**: from `c · R∘(f) = d · A∘(g)` (level lifts), `R` is a nonzero
multiple of `A∘(g · f⁻¹)`. -/
theorem inv_levelLift {R A : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hA : PolyMA A)
    {f g : Fin 4 → K × K × K × K} (hf : ∀ k, gdet (f k) ≠ 0) {c d : K} (hc : c ≠ 0)
    (hd : d ≠ 0) (h : C c * cubePull R (levelLift f) = C d * cubePull A (levelLift g)) :
    ∃ e : K, e ≠ 0 ∧ R = C e * cubePull A (levelLift fun k ↦ gmul (g k) (gadj (f k))) := by
  have h1 := congrArg (fun P ↦ cubePull P (levelLift fun k ↦ gadj (f k))) h
  simp only [cubePull_C_mul] at h1
  rw [cubePull_cubePull hR, cubePull_cubePull hA] at h1
  have hs : (fun k ↦ gmul (levelLift f k) (levelLift (fun k ↦ gadj (f k)) k)) =
      fun k ↦ (gdet (f (levelMap k)), 0, 0, gdet (f (levelMap k))) :=
    funext fun k ↦ gmul_gadj _
  rw [hs, cubePull_scalar_all hR] at h1
  set D := ∏ k, gdet (f (levelMap k)) with hDdef
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hf _
  refine ⟨d / (c * D), div_ne_zero hd (mul_ne_zero hc hD), ?_⟩
  calc R = C ((c * D)⁻¹) * (C c * (C D * R)) := by
        simp only [← mul_assoc, ← C_mul]
        rw [show (c * D)⁻¹ * c * D = 1 by field_simp, C_1, one_mul]
    _ = C ((c * D)⁻¹) * (C d * cubePull A
          (fun k ↦ gmul (levelLift g k) (levelLift (fun k ↦ gadj (f k)) k))) := by rw [h1]
    _ = C (d / (c * D)) * cubePull A (levelLift fun k ↦ gmul (g k) (gadj (f k))) := by
        rw [← mul_assoc, ← C_mul, div_eq_inv_mul]; rfl

/-- **The `thm12` input from the three named statements** (signature of the plan). -/
theorem thm12_of [IsAlgClosed K] [CharZero K] (hN : Thm12Norm (K := K)) (hP : Thm12Pair (K := K))
    (hC : Thm12Close (K := K)) :
    ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → LevelReg R → IrrClass R := by
  intro R hR _ _ hG hL
  obtain ⟨ν, hν, c, c', p, q, hc, hc', hNN⟩ := hN R hR hG hL
  obtain ⟨a, ha, μ, hμ, d, d', hd, hd', hlo, hup⟩ := hP _ _ p q hNN
  have hA := polyMA_irrPoly a
  obtain ⟨e, he, hRe⟩ := inv_levelLift hR hA (f := fun k ↦ ν k.castSucc)
    (g := fun k ↦ μ k.castSucc) (fun k ↦ hν _) hc hd hlo
  obtain ⟨e', he', hRe'⟩ := inv_levelLift hR hA (f := fun k ↦ ν k.succ)
    (g := fun k ↦ μ k.succ) (fun k ↦ hν _) hc' hd' hup
  refine hC R a (fun k ↦ gmul (μ k) (gadj (ν k))) hR hG ha
    (fun k ↦ by rw [gdet_gmul, gdet_gadj]; exact mul_ne_zero (hμ k) (hν k))
    ⟨e, he, hRe⟩ ⟨e', he', hRe'⟩

/-- **The `thm12` input from `Thm12Pair` and `Thm12Close`** (`Thm12Norm` is proved). -/
theorem thm12_of_pair_close [IsAlgClosed K] [CharZero K] (hP : Thm12Pair (K := K))
    (hC : Thm12Close (K := K)) :
    ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → LevelReg R → IrrClass R :=
  have : Infinite K := IsAlgClosed.instInfinite
  thm12_of thm12Norm hP hC

end

end IntegrableSystems.CubeType.O2Thm12
