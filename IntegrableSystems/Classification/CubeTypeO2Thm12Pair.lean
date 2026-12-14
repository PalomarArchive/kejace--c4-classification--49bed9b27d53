module

public import IntegrableSystems.Classification.CubeTypeO2Thm5PointJet

/-!
# Theorem 12, layer 1: two-rule systems, level gauges, and the level dilation tower

Notes `docs/conjectures/o2-thm12-lean.md` (layer 1); jet tower `docs/conjectures/o2-jet-tower.md`
§8.2, §13.1.

A *two-rule system* (pair) `(H^{lo}, H^{up})` has one rule on the four lower cubes and one on the four
upper cubes of a single 4-cube. Its cross value `crossG2 Hl Hu n e i j` is the cross value
`crossG` of the Gauge module with the lower values computed from `Hl` and the upper values from `Hu`
(`crossG2_self`: the autonomous pair `(H, H)` has the old cross value).

* **`crossG2_level`** (level gauge covariance): a level gauge `x_I ↦ g_{|I|}(x_I)`,
  `g_k = (a_k, b_k; c_k, d_k)` (`k = 0..4`), acts on pairs by `X_v ↦ g_{lvLo v}` on the lower rule
  and `X_v ↦ g_{lvUp v}` on the upper rule (`LevelRel`), and on the data by `g_{lv11 k}`. The cross
  value changes by the factor `Δ₃⁶ Δ₄`. This is Lemma 11 of the jet tower in pair form, and
  contains the common gauge (`crossG_gauge`, all `g_k` equal) as a special case.
* **`homog_affine`**: an affine change of each slot is a `LevelRel`-type identity for `homog`.
* **`crossG2_frame_eq_zero`**: for a GA multi-affine `P` and any level-affine frame
  `x_I = β_{|I|} + α_{|I|} ξ_I` the pair `(P∘frame_lo, P∘frame_up)` (`pLo`, `pUp`) has vanishing
  cross values at every point. No hypothesis on `α`, `β`.
* **Pair point jets** `pairJet`, `pairGens` (computable, `CubeTypeJetCertificate` series), with
  `coeff_pairJet` and **`pairJet_eq_zero`** / **`pairGens_eval_eq_zero`**: if `pLo P α β` and
  `pUp P α β` are the members of two families at the same parameters `c`, and both vanish at `0`,
  every point jet of the dilated pair vanishes at `c`. This is the level analogue of
  `O2Thm5PointJet.pointJet_eq_zero` (the dilation acts on both rules).

Not claimed: any classification; Theorem 8.2, 9, 10, 12 (see the notes).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12Pair

open Function Finset MvPolynomial
open SymmetricOctic (lowerVecVal)

/-! ## The cross value of a pair -/

section Generic

variable {A : Type*} [CommRing A] (Hl Hu : (Fin 8 → A) → (Fin 8 → A) → A) (n e : Fin 11 → A)

/-- Upper constant term of a pair: lower values from `Hl`, the upper rule `Hu`. -/
def upperBG2 (i : Fin 4) : A := Hu (upperNG Hl n e 0 i) (upperDG Hl n e 1 i)

/-- Upper slope of a pair. -/
def upperAG2 (i : Fin 4) : A := Hu (upperNG Hl n e 1 i) (upperDG Hl n e 0 i)

/-- **The cross value of a pair** `b'_i a'_j − b'_j a'_i`. -/
def crossG2 (i j : Fin 4) : A :=
  upperBG2 Hl Hu n e i * upperAG2 Hl Hu n e j - upperBG2 Hl Hu n e j * upperAG2 Hl Hu n e i

theorem crossG2_self (H : (Fin 8 → A) → (Fin 8 → A) → A) (i j : Fin 4) :
    crossG2 H H n e i j = crossG H n e i j := rfl

theorem crossG2_zero_zero : crossG2 Hl Hu n e 0 0 = 0 := by simp [crossG2]

omit [CommRing A] in
theorem lowerVecVal_update2 [CommRing A] (z : Fin 11 → A) (c c' : A) (ℓ : Fin 4) :
    update (lowerVecVal z c ℓ) 7 c' = lowerVecVal z c' ℓ := by
  fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]

theorem upperNG_update2 (c c' : A) (i : Fin 4) :
    update (upperNG Hl n e c i) 7 c' = upperNG Hl n e c' i := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [upperNG]

theorem upperDG_update2 (c c' : A) (i : Fin 4) :
    update (upperDG Hl n e c i) 7 c' = upperDG Hl n e c' i := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [upperDG]

/-- **Naturality** of the pair cross value under ring homomorphisms. -/
theorem crossG2_map {B : Type*} [CommRing B] (f : A →+* B)
    {HBl HBu : (Fin 8 → B) → (Fin 8 → B) → B}
    (hl : ∀ n d : Fin 8 → A, f (Hl n d) = HBl (fun k ↦ f (n k)) (fun k ↦ f (d k)))
    (hu : ∀ n d : Fin 8 → A, f (Hu n d) = HBu (fun k ↦ f (n k)) (fun k ↦ f (d k)))
    (i j : Fin 4) :
    f (crossG2 Hl Hu n e i j) =
      crossG2 HBl HBu (fun k ↦ f (n k)) (fun k ↦ f (e k)) i j := by
  have hB : ∀ ℓ, f (lowerBG Hl n e ℓ) = lowerBG HBl (fun k ↦ f (n k)) (fun k ↦ f (e k)) ℓ :=
    fun ℓ ↦ by
      rw [lowerBG, lowerBG, hl]
      congr 1 <;> fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]
  have hA : ∀ ℓ, f (lowerAG Hl n e ℓ) = lowerAG HBl (fun k ↦ f (n k)) (fun k ↦ f (e k)) ℓ :=
    fun ℓ ↦ by
      rw [lowerAG, lowerAG, hl]
      congr 1 <;> fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]
  have key : ∀ (x y : A) (i : Fin 4),
      f (Hu (upperNG Hl n e x i) (upperDG Hl n e y i)) =
        HBu (upperNG HBl (fun k ↦ f (n k)) (fun k ↦ f (e k)) (f x) i)
          (upperDG HBl (fun k ↦ f (n k)) (fun k ↦ f (e k)) (f y) i) := by
    intro x y i
    rw [hu]
    congr 1 <;> fin_cases i <;> ext j <;> fin_cases j <;> simp [upperNG, upperDG, hB, hA]
  simp only [crossG2, upperBG2, upperAG2, map_sub, map_mul, key, map_zero, map_one]

/-- The pair weights `(1, 1, 1, 1, s, s, s, 1)` of an upper face. -/
def upperW2 (s : A) : Fin 8 → A := ![1, 1, 1, 1, s, s, s, 1]

theorem prod_upperW2 (s : A) : ∏ j, upperW2 s j = s ^ 3 := by
  simp [upperW2, Fin.prod_univ_eight]; ring

/-- **Coefficient scaling of a pair**: `crossG2 (u Hl) (u' Hu) = u⁶ u'² crossG2 Hl Hu`. -/
theorem crossG2_coeff_smul {Hl Hu : (Fin 8 → A) → (Fin 8 → A) → A} (hHu : PairHomog Hu)
    (u u' : A) (i j : Fin 4) :
    crossG2 (fun n d ↦ u * Hl n d) (fun n d ↦ u' * Hu n d) n e i j =
      u ^ 6 * u' ^ 2 * crossG2 Hl Hu n e i j := by
  have hB : ∀ ℓ, lowerBG (fun n d ↦ u * Hl n d) n e ℓ = u * lowerBG Hl n e ℓ := fun _ ↦ rfl
  have hA : ∀ ℓ, lowerAG (fun n d ↦ u * Hl n d) n e ℓ = u * lowerAG Hl n e ℓ := fun _ ↦ rfl
  have key : ∀ (x y : A) (i : Fin 4),
      u' * Hu (upperNG (fun n d ↦ u * Hl n d) n e x i)
        (upperDG (fun n d ↦ u * Hl n d) n e y i) =
        u ^ 3 * u' * Hu (upperNG Hl n e x i) (upperDG Hl n e y i) := by
    intro x y i
    rw [mul_comm (u ^ 3) u', mul_assoc, ← prod_upperW2, ← hHu]
    congr 2 <;> fin_cases i <;> ext j <;> fin_cases j <;>
      simp [upperNG, upperDG, upperW2, hB, hA]
  simp only [crossG2, upperBG2, upperAG2, key]
  ring

end Generic

/-! ## Level gauges -/

/-- Levels of the eight slots of a lower cube. -/
def lvLo : Fin 8 → Fin 5 := ![0, 1, 1, 1, 2, 2, 2, 3]

/-- Levels of the eight slots of an upper cube. -/
def lvUp : Fin 8 → Fin 5 := ![1, 2, 2, 2, 3, 3, 3, 4]

/-- Levels of the eleven initial values `x, x₁..x₄, x₁₂..x₃₄`. -/
def lv11 : Fin 11 → Fin 5 := ![0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]

section LevelGauge

variable {A : Type*} [CommRing A] (a b c d : Fin 5 → A)

/-- **Level relation of forms**: `H' (n, e) = H (g_{lv v}(n_v, e_v))`, `g_k = (a_k, b_k; c_k, d_k)`. -/
def LevelRel (lv : Fin 8 → Fin 5) (H H' : (Fin 8 → A) → (Fin 8 → A) → A) : Prop :=
  ∀ n e : Fin 8 → A, H' n e = H (fun i ↦ a (lv i) * n i + b (lv i) * e i)
    (fun i ↦ c (lv i) * n i + d (lv i) * e i)

/-- Transformed numerators of the data. -/
def gN (n e : Fin 11 → A) : Fin 11 → A := fun k ↦ a (lv11 k) * n k + b (lv11 k) * e k

/-- Transformed denominators of the data. -/
def gE (n e : Fin 11 → A) : Fin 11 → A := fun k ↦ c (lv11 k) * n k + d (lv11 k) * e k

variable {a b c d} {Hl Hu Hl' Hu' : (Fin 8 → A) → (Fin 8 → A) → A}
  (hA : PairAffine Hl) (hAu : PairAffine Hu) (hHu : PairHomog Hu)
  (hl : LevelRel a b c d lvLo Hl Hl') (hu : LevelRel a b c d lvUp Hu Hu') (n e : Fin 11 → A)

include hA hl in
theorem lowerBG_level (ℓ : Fin 4) :
    lowerBG Hl' n e ℓ = d 3 * lowerBG Hl (gN a b n e) (gE c d n e) ℓ +
      b 3 * lowerAG Hl (gN a b n e) (gE c d n e) ℓ := by
  rw [lowerBG, hl, lowerBG, lowerAG]
  have h := hA (lowerVecVal (gN a b n e) 0 ℓ) (lowerVecVal (gE c d n e) 0 ℓ) (b 3) (d 3)
  rw [lowerVecVal_update2, lowerVecVal_update2, lowerVecVal_update2, lowerVecVal_update2,
    lowerVecVal_update2, lowerVecVal_update2] at h
  rw [show (fun i ↦ a (lvLo i) * lowerVecVal n 0 ℓ i + b (lvLo i) * lowerVecVal e 1 ℓ i) =
      lowerVecVal (gN a b n e) (b 3) ℓ by
        fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal, gN, lvLo, lv11],
    show (fun i ↦ c (lvLo i) * lowerVecVal n 0 ℓ i + d (lvLo i) * lowerVecVal e 1 ℓ i) =
      lowerVecVal (gE c d n e) (d 3) ℓ by
        fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal, gE, lvLo, lv11], h]
  ring

include hA hl in
theorem lowerAG_level (ℓ : Fin 4) :
    lowerAG Hl' n e ℓ = c 3 * lowerBG Hl (gN a b n e) (gE c d n e) ℓ +
      a 3 * lowerAG Hl (gN a b n e) (gE c d n e) ℓ := by
  rw [lowerAG, hl, lowerBG, lowerAG]
  have h := hA (lowerVecVal (gN a b n e) 0 ℓ) (lowerVecVal (gE c d n e) 0 ℓ) (a 3) (c 3)
  rw [lowerVecVal_update2, lowerVecVal_update2, lowerVecVal_update2, lowerVecVal_update2,
    lowerVecVal_update2, lowerVecVal_update2] at h
  rw [show (fun i ↦ a (lvLo i) * lowerVecVal n 1 ℓ i + b (lvLo i) * lowerVecVal e 0 ℓ i) =
      lowerVecVal (gN a b n e) (a 3) ℓ by
        fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal, gN, lvLo, lv11],
    show (fun i ↦ c (lvLo i) * lowerVecVal n 1 ℓ i + d (lvLo i) * lowerVecVal e 0 ℓ i) =
      lowerVecVal (gE c d n e) (c 3) ℓ by
        fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal, gE, lvLo, lv11], h]
  ring

include hA hHu hl hu in
theorem upperG_level (x y : A) (i : Fin 4) :
    Hu' (upperNG Hl' n e x i) (upperDG Hl' n e y i) =
      (a 3 * d 3 - b 3 * c 3) ^ 3 *
        Hu (upperNG Hl (gN a b n e) (gE c d n e) (a 4 * x + b 4 * y) i)
          (upperDG Hl (gN a b n e) (gE c d n e) (c 4 * x + d 4 * y) i) := by
  rw [hu, ← prod_upperW2, ← hHu]
  congr 1 <;> fin_cases i <;> ext j <;> fin_cases j <;>
    simp [upperNG, upperDG, upperW2, lowerBG_level hA hl n e, lowerAG_level hA hl n e, gN, gE,
      lvUp, lv11] <;> ring

include hA hAu hHu hl hu in
/-- **Level gauge covariance of the pair cross value**: under level gauges `g_k`,
`crossG2 Hl' Hu' n e = Δ₃⁶ Δ₄ · crossG2 Hl Hu (g n e)`. -/
theorem crossG2_level (i j : Fin 4) :
    crossG2 Hl' Hu' n e i j = (a 3 * d 3 - b 3 * c 3) ^ 6 * (a 4 * d 4 - b 4 * c 4) *
      crossG2 Hl Hu (gN a b n e) (gE c d n e) i j := by
  have key : ∀ (x y : A) (i : Fin 4),
      Hu' (upperNG Hl' n e x i) (upperDG Hl' n e y i) =
        (a 3 * d 3 - b 3 * c 3) ^ 3 * ((a 4 * x + b 4 * y) *
          upperAG2 Hl Hu (gN a b n e) (gE c d n e) i +
          (c 4 * x + d 4 * y) * upperBG2 Hl Hu (gN a b n e) (gE c d n e) i) := by
    intro x y i
    rw [upperG_level hA hHu hl hu, upperAG2, upperBG2,
      ← upperNG_update2 _ _ _ 0 (a 4 * x + b 4 * y),
      ← upperDG_update2 _ _ _ 0 (c 4 * x + d 4 * y), hAu, upperNG_update2,
      upperNG_update2, upperDG_update2, upperDG_update2]
  simp only [crossG2, upperBG2, upperAG2, key]
  ring

end LevelGauge

/-! ## Affine slot changes of `homog` -/

section Affine

variable {K : Type*} [Field K]

theorem prod_ite_mem_compl {M : Type*} [CommMonoid M] (S : Finset (Fin 8)) (f g : Fin 8 → M) :
    (∏ j ∈ S, f j) * ∏ j ∈ Sᶜ, g j = ∏ j, if j ∈ S then f j else g j := by
  rw [← Finset.prod_mul_prod_compl S (fun j ↦ if j ∈ S then f j else g j)]
  congr 1
  · exact Finset.prod_congr rfl fun j hj ↦ by simp [hj]
  · exact Finset.prod_congr rfl fun j hj ↦ by simp [Finset.mem_compl.mp hj]

/-- **Affine slot changes**: for multi-affine `Q`,
`homog Q (α n + β d) d = homog (x ↦ Q (α x + β)) n d`. -/
theorem homog_affine {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) (α β : Fin 8 → K)
    (n d : Fin 8 → K) :
    homog (A := K) Q (fun j ↦ α j * n j + β j * d j) d =
      homog (A := K) (fun x ↦ Q (fun j ↦ α j * x j + β j)) n d := by
  simp only [homog, Algebra.algebraMap_self, RingHom.id_apply]
  have hx : ∀ T : Finset (Fin 8), Q (fun j ↦ α j * boolVec T j + β j) =
      ∑ S : Finset (Fin 8), Q (boolVec S) *
        ∏ j, if j ∈ S then α j * boolVec T j + β j else 1 - (α j * boolVec T j + β j) := by
    intro T
    rw [← homog_one hQ, homog]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Pi.one_apply]
    rw [prod_ite_mem_compl]
  simp_rw [hx, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [prod_ite_mem_compl]
  -- expand `∏_j (u_j + w_j)` over subsets
  have hsplit : ∀ j, (if j ∈ S then α j * n j + β j * d j else d j - (α j * n j + β j * d j)) =
      (if j ∈ S then α j + β j else 1 - (α j + β j)) * n j +
        (if j ∈ S then β j else 1 - β j) * (d j - n j) := by
    intro j; split_ifs <;> ring
  simp_rw [hsplit]
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [← Finset.compl_eq_univ_sdiff, prod_ite_mem_compl, prod_ite_mem_compl,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hT : j ∈ T <;> by_cases hS : j ∈ S <;> simp [hT, hS, boolVec]

/-- The homogenization of a scalar multiple. -/
theorem homog_smul (Q : (Fin 8 → K) → K) (u : K) (n d : Fin 8 → K) :
    homog (A := K) (fun x ↦ u * Q x) n d = u * homog (A := K) Q n d := by
  simp only [homog, Algebra.algebraMap_self, RingHom.id_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end Affine

/-! ## Level frames of a rule -/

noncomputable section Frame

variable {K : Type*} [Field K]

/-- The level-affine slot data `x_v ↦ α_{lv v} x_v + β_{lv v}`. -/
def frame (lv : Fin 8 → Fin 5) (α β : Fin 5 → K) : Fin 8 → K × K × K × K :=
  fun v ↦ (α (lv v), β (lv v), 0, 1)

/-- The lower rule of the level frame `x_I = β_{|I|} + α_{|I|} ξ_I`. -/
def pLo (P : MvPolynomial (Fin 8) K) (α β : Fin 5 → K) : MvPolynomial (Fin 8) K :=
  cubePull P (frame lvLo α β)

/-- The upper rule of the level frame. -/
def pUp (P : MvPolynomial (Fin 8) K) (α β : Fin 5 → K) : MvPolynomial (Fin 8) K :=
  cubePull P (frame lvUp α β)

theorem eval_cubePull_frame {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (lv : Fin 8 → Fin 5)
    (α β : Fin 5 → K) (x : Fin 8 → K) :
    eval x (cubePull P (frame lv α β)) = eval (fun v ↦ α (lv v) * x v + β (lv v)) P := by
  conv_rhs => rw [← cubePull_id hP]
  rw [eval_cubePull, eval_cubePull]
  simp [frame]

theorem levelRel_frame {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (lv : Fin 8 → Fin 5)
    (α β : Fin 5 → K) :
    LevelRel α β 0 1 lv (homog (A := K) (evalP P))
      (homog (A := K) (evalP (cubePull P (frame lv α β)))) := by
  intro n e
  have hQ := multiAffine_evalP hP
  have h := homog_affine hQ (fun v ↦ α (lv v)) (fun v ↦ β (lv v)) n e
  simp only [Pi.zero_apply, zero_mul, Pi.one_apply, one_mul, zero_add]
  refine Eq.trans ?_ h.symm
  congr 1
  funext x
  simp only [evalP, eval_cubePull_frame hP]

/-- **A GA rule gives consistent pairs in every level frame**: the pair cross values of
`(pLo P α β, pUp P α β)` vanish at every point (no hypothesis on `α`, `β`). -/
theorem crossG2_frame_eq_zero [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hG : GenericAgree (evalP P)) (α β : Fin 5 → K) (z : Fin 11 → K) (j : Fin 4) :
    crossG2 (homog (A := K) (evalP (pLo P α β))) (homog (A := K) (evalP (pUp P α β))) z 1 0 j
      = 0 := by
  simp only [pLo, pUp]
  rw [crossG2_level (pairAffine_homog _) (pairAffine_homog _) (pairHomog_homog _)
    (levelRel_frame hP lvLo α β) (levelRel_frame hP lvUp α β), crossG2_self]
  have he : gE (0 : Fin 5 → K) 1 z 1 = 1 := by funext k; simp [gE]
  rw [he, ← eval_crossPoly_eq_crossG]
  have h := cross_eval_eq_zero_of_genericAgree (multiAffine_evalP hP) hG (gN α β z 1)
  fin_cases j
  · simp [crossPoly]
  · simp [h.1]
  · simp [h.2.1]
  · simp [h.2.2]

end Frame

/-! ## Pair point jets -/

section PairJet

open Polynomial
open JetCert TropicalCross O2Thm5PointJet
open CubicFamilies (sparseForm sparseEquation)

variable (FL FU : (Fin 8 → TS) → (Fin 8 → TS) → TS) (N : ℕ) (z e : Fin 11 → TS)

/-- The formal cross of a pair: lower values from `FL`, upper values from `FU`. -/
def fCross2 (i j : Fin 4) : TS :=
  let lw := fLowers FL z e
  let up := fUppers FU z e (fun ℓ ↦ lw.1.getD ℓ []) (fun ℓ ↦ lw.2.getD ℓ [])
  fCrossL N (fun k ↦ up.1.getD k []) (fun k ↦ up.2.getD k []) i j

variable {R : Type*} [CommRing R] (c : ℕ → R)
  (HBl HBu : (Fin 8 → R[X] ⧸ I (R := R) N) → (Fin 8 → R[X] ⧸ I (R := R) N) → R[X] ⧸ I (R := R) N)

theorem φ_upper2 (hu : ∀ n d : Fin 8 → TS,
      φ N c (FU n d) = HBu (fun k ↦ φ N c (n k)) (fun k ↦ φ N c (d k)))
    {lB lA : Fin 4 → TS}
    (hB : ∀ ℓ, φ N c (lB ℓ) = lowerBG HBl (fun k ↦ φ N c (z k)) (fun k ↦ φ N c (e k)) ℓ)
    (hA : ∀ ℓ, φ N c (lA ℓ) = lowerAG HBl (fun k ↦ φ N c (z k)) (fun k ↦ φ N c (e k)) ℓ)
    (x y : TS) (i : Fin 4) :
    φ N c (FU (fUpperN z lB x i) (fUpperD e lA y i)) =
      HBu (upperNG HBl (fun k ↦ φ N c (z k)) (fun k ↦ φ N c (e k)) (φ N c x) i)
        (upperDG HBl (fun k ↦ φ N c (z k)) (fun k ↦ φ N c (e k)) (φ N c y) i) := by
  rw [hu]
  congr 1 <;> fin_cases i <;> ext j <;> fin_cases j <;>
    simp [fUpperN, fUpperD, upperNG, upperDG, hB, hA, φ_tneg]

/-- **The formal pair cross computes the pair cross modulo `t^{N+1}`**. -/
theorem φ_fCross2 (hl : ∀ n d : Fin 8 → TS,
      φ N c (FL n d) = HBl (fun k ↦ φ N c (n k)) (fun k ↦ φ N c (d k)))
    (hu : ∀ n d : Fin 8 → TS,
      φ N c (FU n d) = HBu (fun k ↦ φ N c (n k)) (fun k ↦ φ N c (d k))) (i j : Fin 4) :
    φ N c (fCross2 FL FU N z e i j) =
      crossG2 HBl HBu (fun k ↦ φ N c (z k)) (fun k ↦ φ N c (e k)) i j := by
  have hB : ∀ ℓ : Fin 4, φ N c ((fLowers FL z e).1.getD ℓ []) =
      lowerBG HBl (fun k ↦ φ N c (z k)) (fun k ↦ φ N c (e k)) ℓ := fun ℓ ↦ by
    rw [fLowers, getD_map_finRange, fLowerB, hl, lowerBG]
    congr 1 <;> fin_cases ℓ <;> ext j <;> fin_cases j <;>
      simp [lowerVecVal, φ_tzero, φ_tone]
  have hA : ∀ ℓ : Fin 4, φ N c ((fLowers FL z e).2.getD ℓ []) =
      lowerAG HBl (fun k ↦ φ N c (z k)) (fun k ↦ φ N c (e k)) ℓ := fun ℓ ↦ by
    rw [fLowers, getD_map_finRange, fLowerA, hl, lowerAG]
    congr 1 <;> fin_cases ℓ <;> ext j <;> fin_cases j <;>
      simp [lowerVecVal, φ_tzero, φ_tone]
  have key := φ_upper2 FU N z e c HBl HBu hu hB hA
  simp only [fCross2, fCrossL, fUppers, getD_map_finRange, φ_tadd, φ_tneg, φ_tmul, key, φ_tzero,
    φ_tone, crossG2, upperBG2, upperAG2]
  ring

/-- **Pair point jet**: the coefficients of `ε⁰ … ε^N` of the pair cross `C₀ⱼ` of the dilated
pair of families `(Llo, Lup)` at the point `y`. -/
def pairJet (N : ℕ) (Llo Lup : List (List (Fin 8) × FPoly)) (y : Fin 11 → ℤ) (j : Fin 4) : TS :=
  fCross2 (fsparseT N (dilFam N Llo)) (fsparseT N (dilFam N Lup)) N (constZ y) oneZ 0 j

/-- The pair point-jet generators of one point, `j = 1, 2, 3`, orders `0 … N`. -/
def pairJets (N : ℕ) (Llo Lup : List (List (Fin 8) × FPoly)) (y : Fin 11 → ℤ) : List FPoly :=
  [1, 2, 3].flatMap fun j : Fin 4 ↦ (pairJet N Llo Lup y j).take (N + 1)

/-- The pair point-jet generators of a list of points. -/
def pairGens (N : ℕ) (Llo Lup : List (List (Fin 8) × FPoly)) (points : List (Fin 11 → ℤ)) :
    List FPoly :=
  points.flatMap (pairJets N Llo Lup)

end PairJet

section PairBridge

open Polynomial
open JetCert TropicalCross O2Thm5PointJet
open CubicFamilies (sparseForm sparseEquation)

variable {K : Type*} [Field K]

/-- **The pair point jet computes the cross of the weighted pair of families.** -/
theorem coeff_pairJet (Llo Lup : List (List (Fin 8) × FPoly)) (c : ℕ → K) (N : ℕ)
    (y : Fin 11 → ℤ) (j : Fin 4) {k : ℕ} (hk : k ≤ N) :
    FPoly.eval ((pairJet N Llo Lup y j).getD k []) c =
      (crossG2 (sparseForm (famE Llo c)) (sparseForm (famE Lup c)) (fun k ↦ C (y k : K)) 1 0
        j).coeff k := by
  set zA : Fin 11 → K[X] := fun k ↦ C (y k : K) with hzA
  have hmap : ∀ L : List (List (Fin 8) × FPoly), ∀ n d : Fin 8 → K[X],
      π (R := K) N (sparseForm (famE L c) n d) =
        sparseForm (famW N c L) (fun k ↦ π N (n k)) (fun k ↦ π N (d k)) := fun L n d ↦ by
    rw [JetCert.sparseForm_map]
    congr 1
    simp [famE, famW, List.map_map, Function.comp_def]
  have hπ := crossG2_map (sparseForm (famE Llo c)) (sparseForm (famE Lup c)) zA 1 (π (R := K) N)
    (hmap Llo) (hmap Lup) 0 j
  have hF := φ_fCross2 (fsparseT N (dilFam N Llo)) (fsparseT N (dilFam N Lup)) N (constZ y) oneZ c
    (sparseForm (famW N c Llo)) (sparseForm (famW N c Lup)) (φ_fsparseT N c Llo)
    (φ_fsparseT N c Lup) 0 j
  have hone : (fun k ↦ φ N c (oneZ k)) = fun k ↦ π (R := K) N ((1 : Fin 11 → K[X]) k) := by
    funext k; simp [oneZ, φ_tone]
  have hz : (fun k ↦ φ N c (constZ y k)) = fun k ↦ π (R := K) N (zA k) := by
    funext k
    by_cases hy : y k = 0
    · simp [constZ, hy, hzA, φ_tzero]
    · simp [constZ, hy, hzA, φ, FPoly.const, FPoly.eval, FMono.eval]
  rw [hone, hz] at hF
  have h1 : φ N c (pairJet N Llo Lup y j) =
      π (R := K) N (crossG2 (sparseForm (famE Llo c)) (sparseForm (famE Lup c)) zA 1 0 j) := by
    rw [pairJet, hF, hπ]
  have hdvd := (π_eq_iff (N := N)).mp h1
  rw [← TS.coeff_eval]
  have := (Polynomial.X_pow_dvd_iff.mp hdvd) k (Nat.lt_succ_of_le hk)
  rwa [Polynomial.coeff_sub, sub_eq_zero] at this

theorem pairHomog_sparseForm (L : List (Finset (Fin 8) × K)) : PairHomog (sparseForm L) := by
  rw [← CubicFamilies.homog_sparseEquation]
  exact pairHomog_homog _

/-- **The level dilation**: at `ε ≠ 0`, the pair cross of the scaled families vanishes. -/
theorem crossG2_famS_eq_zero [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hG : GenericAgree (evalP P)) (α β : Fin 5 → K)
    {Llo Lup : List (List (Fin 8) × FPoly)} (hLlo : Admissible Llo) (hLup : Admissible Lup)
    {c : ℕ → K} (hlo : evalP (pLo P α β) = sparseEquation (famK Llo c))
    (hup : evalP (pUp P α β) = sparseEquation (famK Lup c)) {ε : K} (hε : ε ≠ 0)
    (z : Fin 11 → K) (j : Fin 4) :
    crossG2 (sparseForm (famS Llo c ε)) (sparseForm (famS Lup c ε)) z 1 0 j = 0 := by
  have hscale : ∀ (lv : Fin 8 → Fin 5) (L : List (List (Fin 8) × FPoly)), Admissible L →
      evalP (cubePull P (frame lv α β)) = sparseEquation (famK L c) →
      homog (A := K) (evalP (cubePull P (frame lv (fun k ↦ ε * α k) β))) =
        fun n d ↦ ε * sparseForm (famS L c ε) n d := by
    intro lv L hL hPL
    have hfun : evalP (cubePull P (frame lv (fun k ↦ ε * α k) β)) =
        fun x ↦ ε * sparseEquation (famS L c ε) x := by
      funext x
      rw [sparseEquation_famS hL c hε, ← mul_assoc, mul_inv_cancel₀ hε, one_mul, ← hPL]
      simp only [evalP, eval_cubePull_frame hP]
      congr 2
      funext v
      ring
    funext n d
    rw [hfun, homog_smul, CubicFamilies.homog_sparseEquation]
  have h := crossG2_frame_eq_zero hP hG (fun k ↦ ε * α k) β z j
  rw [pLo, pUp, hscale lvLo Llo hLlo hlo, hscale lvUp Lup hLup hup,
    crossG2_coeff_smul _ _ (pairHomog_sparseForm _)] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (pow_ne_zero _ hε) (pow_ne_zero _ hε))

/-- **The dilated pair cross vanishes over `K[ε]`**, at any data `zA` (polynomials in `ε`). -/
theorem crossG2_famE_eq_zero [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hG : GenericAgree (evalP P)) (α β : Fin 5 → K)
    {Llo Lup : List (List (Fin 8) × FPoly)} (hLlo : Admissible Llo) (hLup : Admissible Lup)
    {c : ℕ → K} (hlo : evalP (pLo P α β) = sparseEquation (famK Llo c))
    (hup : evalP (pUp P α β) = sparseEquation (famK Lup c)) (zA : Fin 11 → K[X]) (j : Fin 4) :
    crossG2 (sparseForm (famE Llo c)) (sparseForm (famE Lup c)) zA 1 0 j = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
  refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono fun ε hε ↦ ?_
  have hε' : ε ≠ 0 := fun e ↦ hε.2 e
  show IsRoot _ ε
  have hmap : ∀ L : List (List (Fin 8) × FPoly), ∀ n d : Fin 8 → K[X],
      (Polynomial.evalRingHom ε) (sparseForm (famE L c) n d) =
        sparseForm (famS L c ε) (fun k ↦ (Polynomial.evalRingHom ε) (n k))
          (fun k ↦ (Polynomial.evalRingHom ε) (d k)) := fun L n d ↦ by
    rw [JetCert.sparseForm_map]
    congr 1
    simp [famE, famS, List.map_map, Function.comp_def]
  have hm := crossG2_map (sparseForm (famE Llo c)) (sparseForm (famE Lup c)) zA 1
    (Polynomial.evalRingHom ε) (hmap Llo) (hmap Lup) 0 j
  rw [coe_evalRingHom] at hm
  rw [IsRoot, hm]
  have h1 : (fun k ↦ Polynomial.eval ε ((1 : Fin 11 → K[X]) k)) = 1 := by
    funext k; simp
  rw [h1]
  exact crossG2_famS_eq_zero hP hG α β hLlo hLup hlo hup hε' _ j

/-- **GA forces every pair point jet to vanish**: if the lower and upper rules of a level frame
of a GA rule are the members at `c` of the admissible families `Llo`, `Lup`, every coefficient
`ε^k`, `k ≤ N`, of every pair point jet vanishes at `c`. -/
theorem pairJet_eq_zero [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hG : GenericAgree (evalP P)) (α β : Fin 5 → K)
    {Llo Lup : List (List (Fin 8) × FPoly)} (hLlo : Admissible Llo) (hLup : Admissible Lup)
    {c : ℕ → K} (hlo : evalP (pLo P α β) = sparseEquation (famK Llo c))
    (hup : evalP (pUp P α β) = sparseEquation (famK Lup c)) (N : ℕ) (y : Fin 11 → ℤ)
    (j : Fin 4) {k : ℕ} (hk : k ≤ N) : FPoly.eval ((pairJet N Llo Lup y j).getD k []) c = 0 := by
  rw [coeff_pairJet Llo Lup c N y j hk,
    crossG2_famE_eq_zero hP hG α β hLlo hLup hlo hup _ j, Polynomial.coeff_zero]

/-- **All pair point-jet generators vanish** at a GA rule in a level frame. -/
theorem pairGens_eval_eq_zero [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hG : GenericAgree (evalP P)) (α β : Fin 5 → K)
    {Llo Lup : List (List (Fin 8) × FPoly)} (hLlo : Admissible Llo) (hLup : Admissible Lup)
    {c : ℕ → K} (hlo : evalP (pLo P α β) = sparseEquation (famK Llo c))
    (hup : evalP (pUp P α β) = sparseEquation (famK Lup c)) (N : ℕ)
    (points : List (Fin 11 → ℤ)) :
    ∀ g ∈ pairGens N Llo Lup points, FPoly.eval g c = 0 := by
  intro g hg
  simp only [pairGens, pairJets, List.mem_flatMap] at hg
  obtain ⟨y, -, j, -, hgj⟩ := hg
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgj
  have hkN : k ≤ N := by
    rw [List.length_take] at hk; omega
  have := pairJet_eq_zero hP hG α β hLlo hLup hlo hup N y j hkN
  rw [List.getElem_take]
  have hk' : k < (pairJet N Llo Lup y j).length := by
    rw [List.length_take] at hk; omega
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some] at this

end PairBridge

end IntegrableSystems.CubeType.O2Thm12Pair
