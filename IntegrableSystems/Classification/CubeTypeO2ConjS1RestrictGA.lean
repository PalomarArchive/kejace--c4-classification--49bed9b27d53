module

public import IntegrableSystems.Classification.CubeTypeO2ConjS2FamilyEval

/-!
# Generic agreement restricted to a subvariety of the data

Shared tool for the "restrict GA to special data" steps of the jet tower (Proposition 86.11,
steps (i)–(iii); Propositions 86.9, 87.3; Theorem 56.6). It packages `family_cross`
(`CubeTypeO2ConjS2FamilyEval`) as statements about **tops** at a point `z : Fin 11 → L` of the 4-cube
data in a field `L ⊇ K`, and gives the generic point of a subvariety parametrised by polynomials.

At `z` (all four lower slopes nonzero), for upper cubes `i`, `j`:

* `upTop P z i = −upB/upA`: the top of upper cube `i`; `aeval_upPt_upTop`: it solves the cube;
  `eq_upTop_of_root`: it is the only root when `upA ≠ 0`.
* **`upTop_eq`**: if `upA i ≠ 0` and `upA j ≠ 0`, the tops agree (`T_i = T_j`).
* **`upB_eq_zero_of_upA`**: if `upA i = 0` and `upA j ≠ 0`, then `upB i = 0`
  (where the pivot of cube `i` vanishes identically, so does its constant term).
* Lower cubes: `aeval_loPt_affine`, `aeval_loPt_loVal`, `eq_loVal_of_root`.

Subvarieties. For a polynomial parametrisation `φ : Fin 11 → K[t₀, …, t_{n−1}]` of a subvariety of
the data, `polyZ φ` is its generic point in `K(t)`. `aeval_polyZ` evaluates a polynomial there;
`loA_polyZ_ne_zero_iff`: the lower slope at the generic point is nonzero iff the polynomial slope
`loAPoly` (the slope of `P` on the parametrised cube) is not identically zero. `hypPar a b` is the
parametrisation of the hyperplane `{z_a = z_b}` (coordinate `a` replaced by `t_b`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjSInfra

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ConjS2

noncomputable section

variable {K : Type*} [Field K]

/-! ## Tops at a point of the data -/

section Tops

variable {L : Type*} [Field L] [Algebra K L] {P : MvPolynomial (Fin 8) K}

/-- The top (solved value) of upper cube `i` at `z`: `−upB / upA`. -/
def upTop (P : MvPolynomial (Fin 8) K) (z : Fin 11 → L) (i : Fin 4) : L := -upB P z i / upA P z i

theorem aeval_upPt_upTop (hP : PolyMA P) (z : Fin 11 → L) {i : Fin 4} (hi : upA P z i ≠ 0) :
    aeval (upPt P z i (upTop P z i)) P = 0 := by
  rw [aeval_upPt_affine hP, upTop]; field_simp; ring

/-- The top is the only root of an upper cube with nonzero pivot. -/
theorem eq_upTop_of_root (hP : PolyMA P) (z : Fin 11 → L) {i : Fin 4} (hi : upA P z i ≠ 0) {t : L}
    (ht : aeval (upPt P z i t) P = 0) : t = upTop P z i := by
  rw [aeval_upPt_affine hP] at ht
  rw [upTop, eq_div_iff hi]; linear_combination ht

/-- **Tops agree** at a point where the lower slopes and both pivots are nonzero. -/
theorem upTop_eq [Infinite K] (hP : PolyMA P) (hG : GenericAgree (evalP P)) {z : Fin 11 → L}
    (hA : ∀ ℓ, loA P z ℓ ≠ 0) {i j : Fin 4} (hi : upA P z i ≠ 0) (hj : upA P z j ≠ 0) :
    upTop P z i = upTop P z j := by
  have h := family_cross hP hG hA i j
  rw [upTop, upTop, div_eq_div_iff hi hj]; linear_combination -h

/-- **A vanishing pivot forces a vanishing constant term** when some other pivot is nonzero. -/
theorem upB_eq_zero_of_upA [Infinite K] (hP : PolyMA P) (hG : GenericAgree (evalP P))
    {z : Fin 11 → L} (hA : ∀ ℓ, loA P z ℓ ≠ 0) {i j : Fin 4} (hi : upA P z i = 0)
    (hj : upA P z j ≠ 0) : upB P z i = 0 := by
  have h := family_cross hP hG hA i j
  rw [hi, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_right hj

/-- If the pivot of cube `i` vanishes and cube `j` is regular, then cube `i` vanishes for every top. -/
theorem aeval_upPt_eq_zero_of_upA [Infinite K] (hP : PolyMA P) (hG : GenericAgree (evalP P))
    {z : Fin 11 → L} (hA : ∀ ℓ, loA P z ℓ ≠ 0) {i j : Fin 4} (hi : upA P z i = 0)
    (hj : upA P z j ≠ 0) (t : L) : aeval (upPt P z i t) P = 0 := by
  rw [aeval_upPt_affine hP, upB_eq_zero_of_upA hP hG hA hi hj, hi]; ring

theorem loPt_update (z : Fin 11 → L) (ℓ : Fin 4) (t : L) : update (loPt z ℓ 0) 7 t = loPt z ℓ t := by
  funext j; fin_cases j <;> simp [loPt, update]

/-- `P(lower cube ℓ, t) = loB ℓ + t · loA ℓ`. -/
theorem aeval_loPt_affine (hP : PolyMA P) (z : Fin 11 → L) (ℓ : Fin 4) (t : L) :
    aeval (loPt z ℓ t) P = loB P z ℓ + t * loA P z ℓ := by
  rw [loA, loB, ← loPt_update z ℓ t, ← loPt_update z ℓ 1, aeval_update_seven_affine hP _ t]
  simp only [loPt_update]

theorem aeval_loPt_loVal (hP : PolyMA P) (z : Fin 11 → L) {ℓ : Fin 4} (h : loA P z ℓ ≠ 0) :
    aeval (loPt z ℓ (loVal P z ℓ)) P = 0 := by
  rw [aeval_loPt_affine hP, loVal]; field_simp; ring

/-- The solved value is the only root of a lower cube with nonzero slope. -/
theorem eq_loVal_of_root (hP : PolyMA P) (z : Fin 11 → L) {ℓ : Fin 4} (h : loA P z ℓ ≠ 0) {t : L}
    (ht : aeval (loPt z ℓ t) P = 0) : t = loVal P z ℓ := by
  rw [aeval_loPt_affine hP] at ht
  rw [loVal, eq_div_iff h]; linear_combination ht

end Tops

/-! ## The generic point of a parametrised subvariety -/

section Sub

variable {n : ℕ}

/-- The generic point of the subvariety parametrised by `φ`, in `K(t₀, …, t_{n−1})`. -/
def polyZ (φ : Fin 11 → MvPolynomial (Fin n) K) : Fin 11 → FractionRing (MvPolynomial (Fin n) K) :=
  fun k ↦ algebraMap _ _ (φ k)

theorem aeval_algebraMap_frac {τ : Type*} (v : τ → MvPolynomial (Fin n) K) (q : MvPolynomial τ K) :
    aeval (fun j ↦ algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (v j)) q =
      algebraMap _ _ (aeval v q) := by
  rw [show algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (aeval v q) =
      (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)))
        (aeval v q) from rfl, ← AlgHom.comp_apply, comp_aeval]
  rfl

theorem algebraMap_frac_ne_zero {q : MvPolynomial (Fin n) K} (hq : q ≠ 0) :
    algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) q ≠ 0 :=
  IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hq)

theorem algebraMap_frac_eq_zero_iff {q : MvPolynomial (Fin n) K} :
    algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) q = 0 ↔ q = 0 :=
  ⟨fun h ↦ by_contra fun hq ↦ algebraMap_frac_ne_zero hq h, fun h ↦ by rw [h, map_zero]⟩

/-- The lower cube `ℓ` on the parametrised subvariety, with top `t`, as polynomials. -/
def loPtPoly (φ : Fin 11 → MvPolynomial (Fin n) K) (ℓ : Fin 4) (t : MvPolynomial (Fin n) K) :
    Fin 8 → MvPolynomial (Fin n) K :=
  ![φ (loIdx ℓ 0), φ (loIdx ℓ 1), φ (loIdx ℓ 2), φ (loIdx ℓ 3), φ (loIdx ℓ 4), φ (loIdx ℓ 5),
    φ (loIdx ℓ 6), t]

/-- The slope of `P` on the parametrised lower cube `ℓ`. -/
def loAPoly (P : MvPolynomial (Fin 8) K) (φ : Fin 11 → MvPolynomial (Fin n) K) (ℓ : Fin 4) :
    MvPolynomial (Fin n) K :=
  aeval (loPtPoly φ ℓ 1) P - aeval (loPtPoly φ ℓ 0) P

/-- The constant term of `P` on the parametrised lower cube `ℓ`. -/
def loBPoly (P : MvPolynomial (Fin 8) K) (φ : Fin 11 → MvPolynomial (Fin n) K) (ℓ : Fin 4) :
    MvPolynomial (Fin n) K :=
  aeval (loPtPoly φ ℓ 0) P

theorem loPt_polyZ (φ : Fin 11 → MvPolynomial (Fin n) K) (ℓ : Fin 4) (t : MvPolynomial (Fin n) K) :
    loPt (polyZ φ) ℓ (algebraMap _ _ t) = fun j ↦ algebraMap _ _ (loPtPoly φ ℓ t j) := by
  funext j; fin_cases j <;> rfl

theorem loB_polyZ (P : MvPolynomial (Fin 8) K) (φ : Fin 11 → MvPolynomial (Fin n) K) (ℓ : Fin 4) :
    loB P (polyZ φ) ℓ = algebraMap _ _ (loBPoly P φ ℓ) := by
  rw [loB, loBPoly, ← map_zero (algebraMap (MvPolynomial (Fin n) K) _), loPt_polyZ,
    aeval_algebraMap_frac]

theorem loA_polyZ (P : MvPolynomial (Fin 8) K) (φ : Fin 11 → MvPolynomial (Fin n) K) (ℓ : Fin 4) :
    loA P (polyZ φ) ℓ = algebraMap _ _ (loAPoly P φ ℓ) := by
  rw [loA, loB_polyZ, loAPoly, loBPoly, map_sub, ← map_one (algebraMap (MvPolynomial (Fin n) K) _),
    loPt_polyZ, aeval_algebraMap_frac]

/-- The lower slope at the generic point of the subvariety is nonzero iff the polynomial slope is
not identically zero there. -/
theorem loA_polyZ_ne_zero_iff (P : MvPolynomial (Fin 8) K) (φ : Fin 11 → MvPolynomial (Fin n) K)
    (ℓ : Fin 4) : loA P (polyZ φ) ℓ ≠ 0 ↔ loAPoly P φ ℓ ≠ 0 := by
  rw [loA_polyZ, Ne, Ne, algebraMap_frac_eq_zero_iff]

/-- The hyperplane `{z_a = z_b}`: coordinate `a` is replaced by `t_b`. -/
def hypPar (a b : Fin 11) : Fin 11 → MvPolynomial (Fin 11) K := fun k ↦ if k = a then X b else X k

end Sub

end

end IntegrableSystems.CubeType.O2ConjSInfra
