module

public import IntegrableSystems.Classification.CubeTypeO2ConjSFamily
public import IntegrableSystems.Classification.CubeTypeO2ConjS1DataLine
public import IntegrableSystems.Classification.CubeTypeO2W2Coinc

/-!
# Family restriction of a generically agreeing rule (O2F-42 infrastructure)

Shared tool for the "special data" arguments of the jet tower (Proposition 17.3 / 19.1,
Theorem 17, §110): restrict the generic-agreement identity of a multi-affine rule `P` to a
point `z : Fin 11 → L` of the 4-cube data, with `L` any field over `K` (in practice the field of
rational functions in the free coordinates of a data family, `O2ConjSInfra.RatFn`).

* `loPt z ℓ t`, `loB`, `loA`, `loVal`: the lower cube `ℓ` (`123, 124, 134, 234`) at `z` with top
  `t`; its constant term `P(…, 0)`, slope `P(…, 1) − P(…, 0)` and solved value `−loB / loA`.
* `upPt z i t`, `upB`, `upA`: the upper cube `i` (shift direction `i + 1`), whose three lower
  slots are the solved values `loVal`, with top `t`.
* **`family_cross`**: if every lower slope is nonzero at `z`, then
  `upB i · upA j = upB j · upA i` (the cleared agreement of the tops of the upper cubes `i`, `j`;
  Lemma 23.1 item 4). No regularity of the upper cubes is assumed.
* `aeval_w2Poly_coinc_pt`: the double-coincidence reduction (Lemma 17.1, `w2Poly_coinc2`) at a
  point of any commutative `K`-algebra.

Not claimed: any statement of Proposition 19.1 itself (see `CubeTypeO2ConjS2P191`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjSInfra

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ConjS2

noncomputable section

variable {K : Type*} [Field K]

/-! ## Index tables of the 4-cube (the conventions of `lowerVec`, `upperN`) -/

/-- The seven data coordinates of lower cube `ℓ` (`123, 124, 134, 234`); slot 7 is unused. -/
def loIdx : Fin 4 → Fin 7 → Fin 11 :=
  ![![0, 1, 2, 3, 5, 6, 8], ![0, 1, 2, 4, 5, 7, 9], ![0, 1, 3, 4, 6, 7, 10],
    ![0, 2, 3, 4, 8, 9, 10]]

/-- The four data coordinates (slots 0–3) of upper cube `i`. -/
def upIdx : Fin 4 → Fin 4 → Fin 11 :=
  ![![1, 5, 6, 7], ![2, 5, 8, 9], ![3, 6, 8, 10], ![4, 7, 9, 10]]

section Pts

variable {L : Type*} [Field L] [Algebra K L]

/-- Lower cube `ℓ` at the data `z`, with top value `t`. -/
def loPt (z : Fin 11 → L) (ℓ : Fin 4) (t : L) : Fin 8 → L :=
  ![z (loIdx ℓ 0), z (loIdx ℓ 1), z (loIdx ℓ 2), z (loIdx ℓ 3), z (loIdx ℓ 4), z (loIdx ℓ 5),
    z (loIdx ℓ 6), t]

variable (P : MvPolynomial (Fin 8) K)

/-- Constant term `P(lower cube, 0)`. -/
def loB (z : Fin 11 → L) (ℓ : Fin 4) : L := aeval (loPt z ℓ 0) P

/-- Slope `P(lower cube, 1) − P(lower cube, 0)`. -/
def loA (z : Fin 11 → L) (ℓ : Fin 4) : L := aeval (loPt z ℓ 1) P - loB P z ℓ

/-- Solved value of lower cube `ℓ`. -/
def loVal (z : Fin 11 → L) (ℓ : Fin 4) : L := -loB P z ℓ / loA P z ℓ

/-- Upper cube `i` with the solved lower values and top `t`. -/
def upPt (z : Fin 11 → L) (i : Fin 4) (t : L) : Fin 8 → L :=
  ![z (upIdx i 0), z (upIdx i 1), z (upIdx i 2), z (upIdx i 3), loVal P z (upperLow i 0),
    loVal P z (upperLow i 1), loVal P z (upperLow i 2), t]

/-- Constant term of upper cube `i`. -/
def upB (z : Fin 11 → L) (i : Fin 4) : L := aeval (upPt P z i 0) P

/-- Slope of upper cube `i`. -/
def upA (z : Fin 11 → L) (i : Fin 4) : L := aeval (upPt P z i 1) P - upB P z i

end Pts

/-! ## The cleared agreement on a family -/

section Cross

variable {L : Type*} [Field L] [Algebra K L]

/-- **Homogenisation as a cleared evaluation**: if `n j = d j · v j` with `d j ≠ 0` for
`j ≠ 7`, then `homog (evalP P) (n[7 ↦ t]) (d[7 ↦ 1]) = (∏_{j} d[7 ↦ 1] j) · P(v[7 ↦ t])`. -/
theorem homog_update_eq_aeval [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (n d v : Fin 8 → L) (hn : ∀ j, j ≠ 7 → n j = d j * v j) (t : L) :
    homog (evalP P) (update n 7 t) (update d 7 1) =
      (∏ j, update d 7 1 j) * aeval (update v 7 t) P := by
  have e1 : (update n 7 t) = fun j ↦ update d 7 1 j * update v 7 t j := by
    funext j
    by_cases hj : j = 7
    · subst hj; simp
    · simp [update_of_ne hj, hn j hj]
  have hm := homog_mul (evalP P) (update d 7 1) (update v 7 t) (1 : Fin 8 → L)
  simp only [Pi.one_apply, mul_one] at hm
  rw [e1, hm, O2ConjS1.aeval_eq_homog hP]

theorem aeval_lowerVec (z : Fin 11 → L) (c : MvPolynomial (Fin 11) K) (ℓ : Fin 4) :
    (fun j ↦ aeval z (lowerVec c ℓ j)) = loPt z ℓ (aeval z c) := by
  funext j; fin_cases ℓ <;> fin_cases j <;> simp [lowerVec, loPt, loIdx]

theorem aeval_lowerB_fam [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (z : Fin 11 → L) (ℓ : Fin 4) : aeval z (lowerB (evalP P) ℓ) = loB P z ℓ := by
  rw [lowerB, O2ConjS1.map_homog_alg, aeval_lowerVec, map_zero]
  simp only [Pi.one_apply, map_one]
  rw [show (fun _ : Fin 8 ↦ (1 : L)) = 1 from rfl, ← O2ConjS1.aeval_eq_homog hP]
  rfl

theorem aeval_lowerA_fam [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (z : Fin 11 → L) (ℓ : Fin 4) : aeval z (lowerA (evalP P) ℓ) = loA P z ℓ := by
  rw [lowerA, map_sub, aeval_lowerB_fam hP, O2ConjS1.map_homog_alg, aeval_lowerVec, map_one]
  simp only [Pi.one_apply, map_one]
  rw [show (fun _ : Fin 8 ↦ (1 : L)) = 1 from rfl, ← O2ConjS1.aeval_eq_homog hP]
  rfl

/-- The numerators of upper cube `i` at `z`, before the last slot. -/
def upNv (P : MvPolynomial (Fin 8) K) (z : Fin 11 → L) (i : Fin 4) : Fin 8 → L :=
  ![z (upIdx i 0), z (upIdx i 1), z (upIdx i 2), z (upIdx i 3), -loB P z (upperLow i 0),
    -loB P z (upperLow i 1), -loB P z (upperLow i 2), 0]

/-- The denominators of upper cube `i` at `z`, before the last slot. -/
def upDv (P : MvPolynomial (Fin 8) K) (z : Fin 11 → L) (i : Fin 4) : Fin 8 → L :=
  ![1, 1, 1, 1, loA P z (upperLow i 0), loA P z (upperLow i 1), loA P z (upperLow i 2), 0]

theorem aeval_upperN_fam [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (z : Fin 11 → L) (c : MvPolynomial (Fin 11) K) (i : Fin 4) :
    (fun j ↦ aeval z (upperN (evalP P) c i j)) = update (upNv P z i) 7 (aeval z c) := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [upperN, upNv, upIdx, upperLow, aeval_lowerB_fam hP, update]

theorem aeval_upperD_fam [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (z : Fin 11 → L) (c : MvPolynomial (Fin 11) K) (i : Fin 4) :
    (fun j ↦ aeval z (upperD (evalP P) c i j)) = update (upDv P z i) 7 (aeval z c) := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [upperD, upDv, upperLow, aeval_lowerA_fam hP, update]

/-- The common clearing factor of upper cube `i`: the product of its three lower slopes. -/
def upDen (P : MvPolynomial (Fin 8) K) (z : Fin 11 → L) (i : Fin 4) : L :=
  ∏ j, update (upDv P z i) 7 1 j

theorem upDen_ne_zero {P : MvPolynomial (Fin 8) K} {z : Fin 11 → L}
    (hA : ∀ ℓ, loA P z ℓ ≠ 0) (i : Fin 4) : upDen P z i ≠ 0 := by
  rw [upDen, Finset.prod_ne_zero_iff]
  intro j _
  fin_cases j <;> simp [update, upDv, hA]

theorem upNv_eq {P : MvPolynomial (Fin 8) K} {z : Fin 11 → L} (hA : ∀ ℓ, loA P z ℓ ≠ 0)
    (i : Fin 4) : ∀ j, j ≠ 7 → upNv P z i j = upDv P z i j * upPt P z i 0 j := by
  intro j hj
  fin_cases j <;> simp [upNv, upDv, upPt, loVal, mul_div_cancel₀ _ (hA _)]

theorem upPt_update {P : MvPolynomial (Fin 8) K} {z : Fin 11 → L} (i : Fin 4) (t : L) :
    update (upPt P z i 0) 7 t = upPt P z i t := by
  funext j; fin_cases j <;> simp [upPt, update]

theorem aeval_upperB_fam [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {z : Fin 11 → L} (hA : ∀ ℓ, loA P z ℓ ≠ 0) (i : Fin 4) :
    aeval z (upperB (evalP P) i) = upDen P z i * upB P z i := by
  rw [upperB, O2ConjS1.map_homog_alg, aeval_upperN_fam hP, aeval_upperD_fam hP, map_zero, map_one,
    homog_update_eq_aeval hP _ _ _ (upNv_eq hA i), upPt_update, upDen, upB]

theorem aeval_upperA_fam [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {z : Fin 11 → L} (hA : ∀ ℓ, loA P z ℓ ≠ 0) (i : Fin 4) :
    aeval z (upperA (evalP P) i) = upDen P z i * upA P z i := by
  rw [upperA, O2ConjS1.map_homog_alg, aeval_upperN_fam hP, aeval_upperD_fam hP, map_zero, map_one,
    homog_update_seven, homog_update_eq_aeval hP _ _ _ (upNv_eq hA i),
    homog_update_eq_aeval hP _ _ _ (upNv_eq hA i), upPt_update, upPt_update, upDen, upA, upB]
  ring

/-- **The cleared agreement on a family** (Lemma 23.1 item 4): for a multi-affine generically
agreeing `P` and data `z` in a field `L ⊇ K` at which every lower slope is nonzero, the tops of
any two upper cubes agree in cleared form, `upB i · upA j = upB j · upA i`. -/
theorem family_cross [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hG : GenericAgree (evalP P)) {z : Fin 11 → L} (hA : ∀ ℓ, loA P z ℓ ≠ 0) (i j : Fin 4) :
    upB P z i * upA P z j = upB P z j * upA P z i := by
  have h := aeval_crossPoly_eq_zero hP hG z i j
  rw [crossPoly, map_sub, map_mul, map_mul, aeval_upperB_fam hP hA, aeval_upperA_fam hP hA,
    aeval_upperB_fam hP hA, aeval_upperA_fam hP hA] at h
  have hd : upDen P z i * upDen P z j ≠ 0 := mul_ne_zero (upDen_ne_zero hA i) (upDen_ne_zero hA j)
  have : upDen P z i * upDen P z j * (upB P z i * upA P z j - upB P z j * upA P z i) = 0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hd)

/-- Evaluation ignores a variable that does not occur. -/
theorem aeval_update_of_notMem {σ : Type*} [DecidableEq σ] {A : Type*} [CommRing A] [Algebra K A]
    {q : MvPolynomial σ K} {k : σ} (h : k ∉ q.vars) (v : σ → A) (a b : A) :
    aeval (update v k a) q = aeval (update v k b) q := by
  refine (hom_congr_vars (by ext; simp) (fun i hi _ ↦ ?_) rfl :
    (aeval (update v k a)).toRingHom q = (aeval (update v k b)).toRingHom q)
  have hik : i ≠ k := fun e ↦ h (e ▸ hi)
  simp [update_of_ne hik]

/-- A multi-affine `P` is affine in its top slot, at any point of any `K`-algebra. -/
theorem aeval_update_seven_affine {A : Type*} [CommRing A] [Algebra K A]
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (v : Fin 8 → A) (t : A) :
    aeval (update v 7 t) P = aeval (update v 7 0) P +
      t * (aeval (update v 7 1) P - aeval (update v 7 0) P) := by
  obtain ⟨he, h7⟩ := (aff_of_degreeOf_le (hP 7)).eq
  have hz : (7 : Fin 8) ∉ (zs 7 P).vars := notMem_vars_zs_self 7 P
  have key : ∀ s : A, aeval (update v 7 s) P =
      s * aeval (update v 7 0) (pderiv 7 P) + aeval (update v 7 0) (zs 7 P) := by
    intro s
    conv_lhs => rw [he]
    rw [map_add, map_mul, aeval_X, update_self, aeval_update_of_notMem h7 v s 0,
      aeval_update_of_notMem hz v s 0]
  rw [key t, key 0, key 1]
  ring

theorem upPt_eq_update {P : MvPolynomial (Fin 8) K} (z : Fin 11 → L) (i : Fin 4) (t : L) :
    upPt P z i t = update (upPt P z i 0) 7 t := (upPt_update i t).symm

/-- `P(upper cube i, t) = upB i + t · upA i`. -/
theorem aeval_upPt_affine {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (z : Fin 11 → L)
    (i : Fin 4) (t : L) : aeval (upPt P z i t) P = upB P z i + t * upA P z i := by
  rw [upB, upA, upPt_eq_update z i t, upPt_eq_update z i 1,
    aeval_update_seven_affine hP _ t]
  simp only [upPt_update]; rfl

end Cross

/-! ## Coincidence reductions at a point -/

section Coinc

variable {A : Type*} [CommRing A] [Algebra K A]

/-- **Lemma 17.1 at a point**: at a point `v` of any `K`-algebra with the double coincidence
`(p, q)` (`v (loRep p) = v (loU p)`, `v (upRep q) = v (upW q)`), the normal form reduces to the
four-variable rule `μᵀ F μ′` at `(v₀, v (loU p), v (upW q), v₇)`. -/
theorem aeval_w2Poly_coinc_pt (F : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K) (p q : Fin 3)
    (v : Fin 8 → A) (h1 : v (loRep p) = v (loU p)) (h2 : v (upRep q) = v (upW q)) :
    aeval v (w2Poly F) = algebraMap K A (cSign p * cSign q) * (v (loOdd p) - v (loU p)) *
      (v (upOdd q) - v (upW q)) *
        aeval ![v 0, v (loU p), v (upW q), v 7] (∑ a, ∑ b, C (muV p a * muV q b) * F a b) := by
  set σ : Fin 8 → MvPolynomial (Fin 8) K :=
    Function.update (Function.update X (loRep p) (X (loU p))) (upRep q) (X (upW q)) with hσ
  have hv : v = fun k ↦ aeval v (σ k) := by
    funext k
    simp only [hσ, Function.update_apply]
    split_ifs with ha hb
    · subst ha; simp [h2]
    · subst hb; simp [h1]
    · simp
  have hc : aeval v (w2Poly F) = aeval v (aeval σ (w2Poly F)) := by
    rw [← AlgHom.comp_apply, comp_aeval, ← hv]
  rw [hc, hσ, w2Poly_coinc2]
  simp only [map_mul, map_sub, aeval_X, aeval_rename, algHom_C]
  congr 3
  funext k; fin_cases k <;> rfl

end Coinc


end

end IntegrableSystems.CubeType.O2ConjSInfra
