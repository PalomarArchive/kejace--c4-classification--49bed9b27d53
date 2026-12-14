module

public import IntegrableSystems.Classification.CubeTypeO2Thm12Statement

/-!
# Theorem 12: level gauges preserve the pair tower (T12.4)

Notes `docs/conjectures/o2-thm12-lean.md`; jet tower `docs/conjectures/o2-jet-tower.md` §13.1 (the level
group `𝓖` acts on pairs and preserves consistency).

* `homog_evalP_eq_homogC`, **`homog_homogC_affine`**, **`homog_evalP_cubePull`**: the homogenization of
  a cube pullback is the homogenization of the rule at the slot-wise substituted pairs.
* `dil ε P = ε⁻¹ P(ε X)` (the dilation at the root `0`), and **`pairTower_iff`**: for rules vanishing at
  `0`, the pair tower vanishes iff the pair cross values of all dilations vanish at every point.
* `crossG2_pair_mul`: pair scaling of the data of a pair cross value.
* **`pairTower_levelLift`**: level maps fixing `0` (`μ_k = (a_k, 0, c_k, d_k)`, `d_k ≠ 0`) and nonzero
  scalars preserve `PairTower`:
  `PairTower Plo Pup → PairTower (C c * cubePull Plo (loLift μ)) (C c' * cubePull Pup (upLift μ))`.

Not claimed: any classification.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12PairGauge

open Function Finset MvPolynomial
open SymmetricOctic (lowerVecVal lowerWeight upperWeightVec upperWeight)
open O2MainConditional O2Thm5Segre O2PairTable O2Thm12Pair O2PairTower O2Thm12

noncomputable section

variable {K : Type*} [Field K]

/-! ## Homogenizations of cube pullbacks -/

theorem evalP_eq_homogC {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (x : Fin 8 → K) :
    evalP P x = homogC (fun S ↦ P.coeff (Multiaffine.squarefreeExponent S)) x 1 := by
  rw [evalP]
  conv_lhs => rw [← Multiaffine.polynomial_recover P hP]
  rw [Multiaffine.eval_polynomial]
  simp [homogC, Multiaffine.residual, Multiaffine.monomial, Multiaffine.recover]

theorem homog_evalP_eq_homogC {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (n d : Fin 8 → K) :
    homog (A := K) (evalP P) n d =
      homogC (fun S ↦ P.coeff (Multiaffine.squarefreeExponent S)) n d := by
  have e : evalP P = Multiaffine.residual (Multiaffine.recover P) := by
    funext x
    rw [evalP, ← Multiaffine.eval_polynomial, Multiaffine.polynomial_recover P hP]
  rw [e, homog_residual]
  rfl

theorem sum_prod_compl (A B : Fin 8 → K) :
    ∑ S : Finset (Fin 8), (∏ i ∈ S, A i) * ∏ i ∈ Sᶜ, B i = ∏ i, (A i + B i) := by
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [compl_eq_univ_sdiff]

/-- **Slot-wise affine substitution in `homogC`** commutes with the homogenization. -/
theorem homog_homogC_affine (c : Finset (Fin 8) → K) (u v w z n d : Fin 8 → K) :
    homog (A := K) (fun x ↦ homogC c (fun i ↦ u i * x i + v i) (fun i ↦ w i * x i + z i)) n d =
      homogC c (fun i ↦ u i * n i + v i * d i) (fun i ↦ w i * n i + z i * d i) := by
  simp only [homog, homogC, Algebra.algebraMap_self, RingHom.id_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun T _ ↦ ?_
  set F : Fin 8 → K → K := fun i x ↦ if i ∈ T then u i * x + v i else w i * x + z i
  have hT : ∀ x : Fin 8 → K, (∏ i ∈ T, (u i * x i + v i)) * ∏ i ∈ Tᶜ, (w i * x i + z i) =
      ∏ i, F i (x i) := fun x ↦ by
    rw [prod_ite_mem_compl]
  have hS : ∀ S : Finset (Fin 8), (∏ i, F i (boolVec S i)) * ((∏ i ∈ S, n i) * ∏ i ∈ Sᶜ, (d i - n i))
      = (∏ i ∈ S, F i 1 * n i) * ∏ i ∈ Sᶜ, (F i 0 * (d i - n i)) := fun S ↦ by
    have e1 : ∏ i ∈ S, F i (boolVec S i) = ∏ i ∈ S, F i 1 := prod_congr rfl fun i hi ↦ by
      rw [show (boolVec S i : K) = 1 by simp [boolVec, hi]]
    have e2 : ∏ i ∈ Sᶜ, F i (boolVec S i) = ∏ i ∈ Sᶜ, F i 0 := prod_congr rfl fun i hi ↦ by
      rw [show (boolVec S i : K) = 0 by simp [boolVec, mem_compl.mp hi]]
    rw [← prod_mul_prod_compl S (fun i ↦ F i (boolVec S i)), e1, e2, prod_mul_distrib,
      prod_mul_distrib]
    ring
  calc ∑ S : Finset (Fin 8), c T * ((∏ i ∈ T, (u i * boolVec S i + v i)) *
          ∏ i ∈ Tᶜ, (w i * boolVec S i + z i)) * ((∏ j ∈ S, n j) * ∏ j ∈ Sᶜ, (d j - n j))
        = c T * ∑ S : Finset (Fin 8), (∏ i ∈ S, F i 1 * n i) * ∏ i ∈ Sᶜ, (F i 0 * (d i - n i)) := by
          rw [mul_sum]
          refine sum_congr rfl fun S _ ↦ ?_
          rw [hT, mul_assoc, hS]
    _ = c T * ∏ i, (F i 1 * n i + F i 0 * (d i - n i)) := by rw [sum_prod_compl]
    _ = c T * ((∏ i ∈ T, (u i * n i + v i * d i)) * ∏ i ∈ Tᶜ, (w i * n i + z i * d i)) := by
          rw [prod_ite_mem_compl]
          congr 1
          refine prod_congr rfl fun i _ ↦ ?_
          by_cases h : i ∈ T <;> simp [F, h] <;> ring

/-- **The homogenization of a cube pullback.** -/
theorem homog_evalP_cubePull {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q)
    (μ : Fin 8 → K × K × K × K) (n d : Fin 8 → K) :
    homog (A := K) (evalP (cubePull Q μ)) n d =
      homog (A := K) (evalP Q) (fun i ↦ (μ i).1 * n i + (μ i).2.1 * d i)
        (fun i ↦ (μ i).2.2.1 * n i + (μ i).2.2.2 * d i) := by
  have e : evalP (cubePull Q μ) = fun x ↦ homogC (fun S ↦ Q.coeff (Multiaffine.squarefreeExponent S))
      (fun i ↦ (μ i).1 * x i + (μ i).2.1) (fun i ↦ (μ i).2.2.1 * x i + (μ i).2.2.2) := by
    funext x; rw [evalP, eval_cubePull]
  rw [e, homog_homogC_affine, homog_evalP_eq_homogC hQ]

/-! ## Dilations and the tower -/

/-- The dilation `ε⁻¹ P(ε X)`. -/
def dil (ε : K) (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  C ε⁻¹ * cubePull P (fun _ ↦ (ε, 0, 0, 1))

theorem eval_dil {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (ε : K) (x : Fin 8 → K) :
    eval x (dil ε P) = ε⁻¹ * eval (fun v ↦ ε * x v) P := by
  have h := eval_cubePull_frame hP lvLo (fun _ ↦ ε) (fun _ ↦ 0) x
  simp only [add_zero] at h
  rw [dil, map_mul, eval_C,
    show (fun _ : Fin 8 ↦ ((ε, 0, 0, 1) : K × K × K × K)) = frame lvLo (fun _ ↦ ε) (fun _ ↦ 0)
      from rfl, h]

theorem vTab_eval_eq_dil {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h0 : eval (fun _ ↦ (0 : K)) P = 0) {ε : K} (hε : ε ≠ 0) (S : Finset (Fin 8)) :
    (vTab P 0 S).eval ε = evalP (dil ε P) (boolVec S) := by
  rw [eval_vTab h0 S hε, evalP, eval_dil hP,
    show (fun v ↦ 0 + boolVec S v * ε) = fun v ↦ ε * boolVec S v from funext fun v ↦ by ring]

/-- **The pair tower through dilations.** -/
theorem pairTower_iff [Infinite K] {Plo Pup : MvPolynomial (Fin 8) K} (hl : PolyMA Plo)
    (hu : PolyMA Pup) (h0l : eval (fun _ ↦ (0 : K)) Plo = 0)
    (h0u : eval (fun _ ↦ (0 : K)) Pup = 0) :
    PairTower Plo Pup ↔ ∀ ε : K, ε ≠ 0 → ∀ (z : Fin 11 → K) (j : Fin 4),
      crossG2 (homog (A := K) (evalP (dil ε Plo))) (homog (A := K) (evalP (dil ε Pup))) z 1 0 j
        = 0 := by
  have htab : ∀ {P : MvPolynomial (Fin 8) K}, PolyMA P → eval (fun _ ↦ (0 : K)) P = 0 →
      ∀ {ε : K}, ε ≠ 0 → (Polynomial.evalRingHom ε) ∘ vTab P 0 =
        fun S ↦ evalP (dil ε P) (boolVec S) := fun hP h0 ε hε ↦
    funext fun S ↦ vTab_eval_eq_dil hP h0 hε S
  constructor
  · intro hT ε hε z j
    have h := congrArg (fun F ↦ eval z (map (Polynomial.evalRingHom ε) F)) (hT j)
    simp only [map_zero] at h
    rw [map_crossPolyV2, htab hl h0l hε, htab hu h0u hε, eval_crossPolyV2] at h
    exact h
  · intro h j
    refine eq_zero_of_forall_ne_map_eval fun ε hε ↦ ?_
    rw [map_crossPolyV2, htab hl h0l hε, htab hu h0u hε]
    refine MvPolynomial.funext fun z ↦ ?_
    rw [map_zero, eval_crossPolyV2]
    exact h ε hε z j

/-! ## Scaling the data of a pair cross value -/

section PairMul

variable {A : Type*} [CommRing A] {Hl Hu : (Fin 8 → A) → (Fin 8 → A) → A}

theorem upperG2_pair (hl : PairHomog Hl) (hu : PairHomog Hu) (n e w : Fin 11 → A) (x y : A)
    (i : Fin 4) :
    Hu (upperNG Hl (fun k ↦ w k * n k) (fun k ↦ w k * e k) x i)
        (upperDG Hl (fun k ↦ w k * n k) (fun k ↦ w k * e k) y i) =
      upperWeight w i * Hu (upperNG Hl n e x i) (upperDG Hl n e y i) := by
  have hB : ∀ ℓ, lowerBG Hl (fun k ↦ w k * n k) (fun k ↦ w k * e k) ℓ =
      lowerWeight w ℓ * lowerBG Hl n e ℓ := fun ℓ ↦ by
    rw [lowerBG, lowerBG, lowerWeight, ← hl]
    congr 1 <;> fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]
  have hA : ∀ ℓ, lowerAG Hl (fun k ↦ w k * n k) (fun k ↦ w k * e k) ℓ =
      lowerWeight w ℓ * lowerAG Hl n e ℓ := fun ℓ ↦ by
    rw [lowerAG, lowerAG, lowerWeight, ← hl]
    congr 1 <;> fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]
  rw [upperWeight, ← hu]
  congr 1 <;> fin_cases i <;> ext j <;> fin_cases j <;>
    simp [upperNG, upperDG, upperWeightVec, hB, hA]

/-- **Pair scaling of the pair cross value.** -/
theorem crossG2_pair_mul (hl : PairHomog Hl) (hu : PairHomog Hu) (n e w : Fin 11 → A)
    (i j : Fin 4) :
    crossG2 Hl Hu (fun k ↦ w k * n k) (fun k ↦ w k * e k) i j =
      upperWeight w i * upperWeight w j * crossG2 Hl Hu n e i j := by
  simp only [crossG2, upperBG2, upperAG2, upperG2_pair hl hu n e w]
  ring

end PairMul

/-! ## Level maps fixing `0` preserve the tower -/

theorem loLift_apply (μ : Fin 5 → K × K × K × K) (v : Fin 8) : loLift μ v = μ (lvLo v) := by
  fin_cases v <;> rfl

theorem upLift_apply (μ : Fin 5 → K × K × K × K) (v : Fin 8) : upLift μ v = μ (lvUp v) := by
  fin_cases v <;> rfl

theorem evalP_C_mul (c : K) (P : MvPolynomial (Fin 8) K) :
    evalP (C c * P) = fun x ↦ c * evalP P x := by
  funext x; simp [evalP]

/-- The dilated level image: `homog (dil ε (C c · P∘μ))` is `c` times the level image of
`homog (dil ε P)` by `(a_k, 0, ε c_k, d_k)`. -/
theorem homog_dil_lift {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (lv : Fin 8 → Fin 5)
    (μ : Fin 5 → K × K × K × K) (hb : ∀ k, (μ k).2.1 = 0) (c ε : K) (n d : Fin 8 → K) :
    homog (A := K) (evalP (dil ε (C c * cubePull P fun v ↦ μ (lv v)))) n d =
      c * homog (A := K) (evalP (dil ε P)) (fun i ↦ (μ (lv i)).1 * n i + 0 * d i)
        (fun i ↦ (ε * (μ (lv i)).2.2.1) * n i + (μ (lv i)).2.2.2 * d i) := by
  have e1 : dil ε (C c * cubePull P fun v ↦ μ (lv v)) =
      C c * (C ε⁻¹ * cubePull P fun v ↦ gmul (μ (lv v)) (ε, 0, 0, 1)) := by
    rw [dil, cubePull_C_mul, cubePull_cubePull hP]; ring
  rw [e1, evalP_C_mul, homog_smul, evalP_C_mul, homog_smul, dil, evalP_C_mul, homog_smul,
    homog_evalP_cubePull hP, homog_evalP_cubePull hP]
  congr 2
  congr 1 <;> funext i <;> simp only [gmul, hb] <;> ring

theorem polyMA_C_mul_cubePull' (c : K) (P : MvPolynomial (Fin 8) K)
    (μ : Fin 8 → K × K × K × K) : PolyMA (C c * cubePull P μ) := fun v ↦
  (degreeOf_C_mul_le _ v _).trans (polyMA_cubePull P μ v)

theorem eval_zero_C_mul_cubePull {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h0 : eval (fun _ ↦ (0 : K)) P = 0) (μ : Fin 8 → K × K × K × K) (hb : ∀ k, (μ k).2.1 = 0)
    (c : K) : eval (fun _ ↦ (0 : K)) (C c * cubePull P μ) = 0 := by
  have h1 : eval (fun _ ↦ (0 : K)) (cubePull P μ) =
      homog (A := K) (evalP (cubePull P μ)) (fun _ ↦ 0) 1 :=
    (homog_one (multiAffine_evalP (polyMA_cubePull P μ)) _).symm
  rw [homog_evalP_cubePull hP] at h1
  have h2 : homog (A := K) (evalP P) (fun i ↦ (μ i).1 * 0 + (μ i).2.1 * (1 : Fin 8 → K) i)
      (fun i ↦ (μ i).2.2.1 * 0 + (μ i).2.2.2 * (1 : Fin 8 → K) i) =
      homog (A := K) (evalP P) (fun i ↦ (μ i).2.2.2 * 0) (fun i ↦ (μ i).2.2.2 * 1) := by
    congr 1 <;> funext i <;> simp [hb]
  rw [h2, pairHomog_homog, show (fun _ : Fin 8 ↦ (0 : K)) = fun i ↦ (0 : Fin 8 → K) i from rfl,
    show (fun _ : Fin 8 ↦ (1 : K)) = (1 : Fin 8 → K) from rfl,
    homog_one (multiAffine_evalP hP)] at h1
  simp only [map_mul, eval_C]
  refine mul_eq_zero_of_right _ (h1.trans ?_)
  refine mul_eq_zero_of_right _ ?_
  exact h0

/-- **Level maps fixing `0` preserve the pair tower** (with nonzero scalars or not). -/
theorem pairTower_levelLift [Infinite K] {Plo Pup : MvPolynomial (Fin 8) K} (hl : PolyMA Plo)
    (hu : PolyMA Pup) (h0l : eval (fun _ ↦ (0 : K)) Plo = 0)
    (h0u : eval (fun _ ↦ (0 : K)) Pup = 0) (hT : PairTower Plo Pup)
    (μ : Fin 5 → K × K × K × K) (hb : ∀ k, (μ k).2.1 = 0) (hd : ∀ k, (μ k).2.2.2 ≠ 0)
    (c c' : K) :
    PairTower (C c * cubePull Plo (loLift μ)) (C c' * cubePull Pup (upLift μ)) := by
  have eLo : loLift μ = fun v ↦ μ (lvLo v) := funext (loLift_apply μ)
  have eUp : upLift μ = fun v ↦ μ (lvUp v) := funext (upLift_apply μ)
  have hT' := (pairTower_iff hl hu h0l h0u).mp hT
  rw [eLo, eUp]
  refine (pairTower_iff (polyMA_C_mul_cubePull' _ _ _) (polyMA_C_mul_cubePull' _ _ _)
    (eval_zero_C_mul_cubePull hl h0l _ (fun k ↦ hb _) c)
    (eval_zero_C_mul_cubePull hu h0u _ (fun k ↦ hb _) c')).mpr ?_
  intro ε hε z j
  set Hl := homog (A := K) (evalP (dil ε Plo))
  set Hu := homog (A := K) (evalP (dil ε Pup))
  -- the cross values of the dilated pair vanish wherever all denominators are nonzero
  have hv : ∀ n e : Fin 11 → K, (∀ k, e k ≠ 0) → crossG2 Hl Hu n e 0 j = 0 := by
    intro n e he
    have h := crossG2_pair_mul (Hl := Hl) (Hu := Hu) (pairHomog_homog _) (pairHomog_homog _)
      (fun k ↦ n k / e k) 1 e 0 j
    rw [show (fun k ↦ e k * (n k / e k)) = n from funext fun k ↦ mul_div_cancel₀ _ (he k),
      show (fun k ↦ e k * (1 : Fin 11 → K) k) = e from funext fun k ↦ by simp] at h
    rw [h, hT' ε hε _ j, mul_zero]
  set a : Fin 5 → K := fun k ↦ (μ k).1
  set cc : Fin 5 → K := fun k ↦ ε * (μ k).2.2.1
  set dd : Fin 5 → K := fun k ↦ (μ k).2.2.2
  set Hl' : (Fin 8 → K) → (Fin 8 → K) → K := fun n e ↦
    Hl (fun i ↦ a (lvLo i) * n i + 0 * e i) (fun i ↦ cc (lvLo i) * n i + dd (lvLo i) * e i)
  set Hu' : (Fin 8 → K) → (Fin 8 → K) → K := fun n e ↦
    Hu (fun i ↦ a (lvUp i) * n i + 0 * e i) (fun i ↦ cc (lvUp i) * n i + dd (lvUp i) * e i)
  have hHu' : PairHomog Hu' := by
    intro w n e
    simp only [Hu']
    rw [← pairHomog_homog]
    congr 1 <;> funext i <;> ring
  have hlo : ∀ n e, homog (A := K) (evalP (dil ε (C c * cubePull Plo fun v ↦ μ (lvLo v)))) n e =
      c * Hl' n e := fun n e ↦ homog_dil_lift hl lvLo μ hb c ε n e
  have hup : ∀ n e, homog (A := K) (evalP (dil ε (C c' * cubePull Pup fun v ↦ μ (lvUp v)))) n e =
      c' * Hu' n e := fun n e ↦ homog_dil_lift hu lvUp μ hb c' ε n e
  have hcross : ∀ z : Fin 11 → K,
      crossG2 (homog (A := K) (evalP (dil ε (C c * cubePull Plo fun v ↦ μ (lvLo v)))))
        (homog (A := K) (evalP (dil ε (C c' * cubePull Pup fun v ↦ μ (lvUp v))))) z 1 0 j =
      c ^ 6 * c' ^ 2 * ((a 3 * dd 3 - 0 * cc 3) ^ 6 * (a 4 * dd 4 - 0 * cc 4) *
        crossG2 Hl Hu (gN a 0 z 1) (gE cc dd z 1) 0 j) := by
    intro z
    rw [show homog (A := K) (evalP (dil ε (C c * cubePull Plo fun v ↦ μ (lvLo v)))) =
        fun n e ↦ c * Hl' n e from funext fun n ↦ funext fun e ↦ hlo n e,
      show homog (A := K) (evalP (dil ε (C c' * cubePull Pup fun v ↦ μ (lvUp v)))) =
        fun n e ↦ c' * Hu' n e from funext fun n ↦ funext fun e ↦ hup n e,
      crossG2_coeff_smul z 1 hHu' c c' 0 j,
      crossG2_level (a := a) (b := 0) (c := cc) (d := dd) (Hl := Hl) (Hu := Hu) (Hl' := Hl')
        (Hu' := Hu') (pairAffine_homog _) (pairAffine_homog _) (pairHomog_homog _)
        (fun n e ↦ rfl) (fun n e ↦ rfl), Pi.zero_apply, Pi.zero_apply]
  -- the evaluated cross is a polynomial in the data; it vanishes off a hypersurface
  set G := crossPolyV2
    (fun S ↦ evalP (dil ε (C c * cubePull Plo fun v ↦ μ (lvLo v))) (boolVec S))
    (fun S ↦ evalP (dil ε (C c' * cubePull Pup fun v ↦ μ (lvUp v))) (boolVec S)) 0 j
  set g : MvPolynomial (Fin 11) K := ∏ k : Fin 11, (C (cc (lv11 k)) * X k + C (dd (lv11 k)))
  have hg : g ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0
    simp only [g, map_prod, map_add, map_mul, eval_C, eval_X, mul_zero, zero_add, map_zero] at this
    exact Finset.prod_ne_zero_iff.mpr (fun k _ ↦ hd _) this
  have hG : G = 0 := by
    refine eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun x hx ↦ ?_
    rw [eval_crossPolyV2, hcross]
    have he : ∀ k, gE cc dd x 1 k ≠ 0 := by
      intro k
      have := Finset.prod_ne_zero_iff.mp (by simpa only [g, map_prod] using hx) k (mem_univ _)
      simpa [gE] using this
    rw [hv _ _ he]
    ring
  have := congrArg (MvPolynomial.eval z) hG
  rw [eval_crossPolyV2, map_zero] at this
  exact this

end

end IntegrableSystems.CubeType.O2Thm12PairGauge
