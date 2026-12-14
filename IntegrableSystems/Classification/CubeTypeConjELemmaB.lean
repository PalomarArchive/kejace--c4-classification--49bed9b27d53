module

public import IntegrableSystems.Classification.CubeTypeN2T0Global
public import IntegrableSystems.Classification.CubeTypeTorusDegeneration

/-!
# Conjecture E, Lemma B: cross vanishing is generic agreement for rules with `X₄, …, X₇`

Lemma B of `docs/conjectures/o2-conjecture-E.md` (§2.2): let `R` be an irreducible
multi-affine polynomial in `X₀, …, X₇` that depends on `X₄, X₅, X₆, X₇`. Then the regularity
polynomial `regPoly (evalP R)` is nonzero, and hence (over an infinite field) generic agreement
of `R` is equivalent to the vanishing of the cross polynomials.

* `splitDet R t`: the split determinant `D_t = A₀ B₁ - A₁ B₀` of `R` at `t`.
* `lowerCoord`, `upperCoord`: the coordinates of `K¹¹` read by the lower and upper faces.
* `lowerA_ne_zero`: every lower slope polynomial is nonzero (`R` depends on `X₇`).
* `stage`: one sweep step — a free coordinate entering a single lower face through a slot `m`
  with `D_m ≠ 0` sweeps the solved entry of an upper face over a cofinite set.
* `upperA_ne_zero`: every upper slope polynomial is nonzero.
* `regPoly_ne_zero` (**Lemma B**, first half), `genericAgree_iff_cross` and
  `genericAgree_iff_crossVanish` (**Lemma B**, second half).

The proof follows the note: each solved entry of an upper face is swept by a face variable
(slot `4`, `5` or `6` of one lower face) that occurs in no other entry, and the sweep is
injective because the split determinant `D₄`, `D₅` or `D₆` does not vanish there
(`splitDet_ne_zero`). Instead of algebraic independence of the seven entries, the proof
shows directly that the slope polynomial would vanish on all of `K⁸` otherwise.

Scope: Lemma B only. No classification statement, no O2 or BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.ConjE

open Function MvPolynomial

variable {K : Type*} [Field K]

/-- The split determinant `D_t = A₀ B₁ - A₁ B₀` of `R` at the variable `t`
(`= ∂₇R ∂_tR - R ∂_t∂₇R` for multi-affine `R`). -/
noncomputable abbrev splitDet (R : MvPolynomial (Fin 8) K) (t : Fin 8) : MvPolynomial (Fin 8) K :=
  splitA₀ R t * splitB₁ R t - splitA₁ R t * splitB₀ R t

theorem seven_not_mem_vars_splitDet {R : MvPolynomial (Fin 8) K} {t : Fin 8} :
    (7 : Fin 8) ∉ (splitDet R t).vars := fun hv ↦ (mem_vars_splitDet hv).2.1 rfl

/-- Coordinates of `K¹¹` read by lower face `ℓ` at slots `0 … 6`; slot `7` goes to the one
coordinate the face does not read (so the map is injective). -/
def lowerCoord : Fin 4 → Fin 8 → Fin 11 :=
  ![![0, 1, 2, 3, 5, 6, 8, 4], ![0, 1, 2, 4, 5, 7, 9, 3], ![0, 1, 3, 4, 6, 7, 10, 2],
    ![0, 2, 3, 4, 8, 9, 10, 1]]

theorem lowerCoord_injective (ℓ : Fin 4) : Injective (lowerCoord ℓ) := by
  fin_cases ℓ <;> decide

theorem lowerFace_apply (z : Fin 11 → K) (ℓ : Fin 4) {j : Fin 8} (hj : j ≠ 7) :
    (initialOfCoords z).lowerFace ℓ j = z (lowerCoord ℓ j) := by
  fin_cases ℓ <;> fin_cases j <;>
    first
    | exact absurd rfl hj
    | simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
        Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, initialOfCoords, lowerCoord]

/-- A polynomial without `X₇`, renamed along `lowerCoord ℓ`, evaluates to its value at lower
face `ℓ`. -/
theorem eval_rename_lowerCoord {P : MvPolynomial (Fin 8) K} (hP : (7 : Fin 8) ∉ P.vars)
    (z : Fin 11 → K) (ℓ : Fin 4) :
    eval z (rename (lowerCoord ℓ) P) = eval ((initialOfCoords z).lowerFace ℓ) P := by
  refine eval_rename_of_eq fun v hv ↦ ?_
  have hv7 : v ≠ 7 := fun h ↦ hP (h ▸ hv)
  exact (lowerFace_apply z ℓ hv7).symm

/-- `eval` of a slope polynomial ignores the entry at slot `7`. -/
theorem eval_slopePoly_congr (R : MvPolynomial (Fin 8) K) {f g : Fin 8 → K}
    (h : ∀ v, v ≠ 7 → f v = g v) : eval f (slopePoly R) = eval g (slopePoly R) := by
  rw [eval_slopePoly, eval_slopePoly]
  exact slope_congr_vars fun v _ hv ↦ h v hv

/-- **Lower slopes are nonzero**: for multi-affine `R` involving `X₇`, every lower slope
polynomial `lowerA (evalP R) ℓ` is nonzero. -/
theorem lowerA_ne_zero [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (h7 : (7 : Fin 8) ∈ R.vars) (ℓ : Fin 4) : lowerA (evalP R) ℓ ≠ 0 := by
  intro h0
  apply slopePoly_ne_zero_of_mem hR h7
  refine eq_zero_of_forall_eval_comp one_ne_zero Finset.univ (lowerCoord_injective ℓ)
    fun z _ p hp ↦ ?_
  have e := congrArg (MvPolynomial.eval z) h0
  rw [eval_lowerA (multiAffine_evalP hR), map_zero, ← eval_slopePoly] at e
  rw [← e]
  exact eval_slopePoly_congr R fun v hv ↦ by
    rw [hp v (Finset.mem_univ _), lowerFace_apply z ℓ hv]

/-- The product of the lower slope polynomials is nonzero. -/
theorem prod_lowerA_ne_zero [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (h7 : (7 : Fin 8) ∈ R.vars) : ∏ ℓ, lowerA (evalP R) ℓ ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ lowerA_ne_zero hR h7 ℓ

/-- **One sweep step.** Let `F z` be a lower face and `V z` a vector whose entry at `p` is
the solved value of `F z`. If moving the coordinate `k` of `z` moves only slot `m` of `F z`
and only entry `p` of `V z`, and on `{H ≠ 0}` the face is regular with `D_m(F z) ≠ 0`, then
a polynomial `S` vanishing at `V z` on `{H ≠ 0}` vanishes at `V z` with entry `p` replaced by
any value. -/
theorem stage [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {m : Fin 8}
    (hm : m ≠ 7) {S : MvPolynomial (Fin 8) K} {H : MvPolynomial (Fin 11) K} {k : Fin 11}
    {p : Fin 8} {V F : (Fin 11 → K) → Fin 8 → K}
    (hF : ∀ z s, F (update z k s) = update (F z) m s)
    (hV : ∀ z s, V (update z k s) = update (V z) p (solve (evalP R) (F (update z k s))))
    (hgood : ∀ z, eval z H ≠ 0 → slope (evalP R) (F z) ≠ 0 ∧ eval (F z) (splitDet R m) ≠ 0)
    (h : ∀ z, eval z H ≠ 0 → eval (V z) S = 0) :
    ∀ z, eval z H ≠ 0 → ∀ a, eval (update (V z) p a) S = 0 := by
  intro z hz a
  refine eval_update_eq_zero_of_injOn (infinite_update_eval_ne_zero hz k)
    (φ := fun s ↦ solve (evalP R) (update (F z) m s)) ?_ (fun s hs ↦ ?_) a
  · intro s hs s' hs' he
    have hr := (hgood _ hs).1
    have hr' := (hgood _ hs').1
    rw [hF] at hr hr'
    exact solve_update_split_inj hR hm (hgood z hz).2 hr hr' he
  · have := h _ hs
    rw [hV, hF] at this
    exact this

/-- The coordinates of `K¹¹` read by upper face `i` at slots `0 … 3`, completed injectively. -/
def upperCoord : Fin 4 → Fin 8 → Fin 11 :=
  ![![1, 5, 6, 7, 0, 2, 3, 4], ![2, 5, 8, 9, 0, 1, 3, 4], ![3, 6, 8, 10, 0, 1, 2, 4],
    ![4, 7, 9, 10, 0, 1, 2, 3]]

theorem upperCoord_injective (i : Fin 4) : Injective (upperCoord i) := by
  fin_cases i <;> decide

/-- The upper face of `z`, abbreviated. -/
noncomputable abbrev upFace (R : MvPolynomial (Fin 8) K) (i : Fin 4) (z : Fin 11 → K) :
    Fin 8 → K :=
  (initialOfCoords z).upperFace (evalP R) i

/-- **Upper slopes are nonzero (generic form).** The hypotheses `hF*`, `hV*`, `hraw` are the
coordinate bookkeeping of one upper face: coordinate `kₚ` enters the lower face feeding slot
`p` of the upper face through slot `mₚ`, and no other entry. -/
theorem upperA_ne_zero_aux [Infinite K] {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R)
    (hR : PolyMA R) (h7 : (7 : Fin 8) ∈ R.vars) (i : Fin 4) (k₄ k₅ k₆ : Fin 11)
    (m₄ m₅ m₆ : Fin 8) (hm₄ : m₄ ≠ 7) (hm₅ : m₅ ≠ 7) (hm₆ : m₆ ≠ 7) (hm₄R : m₄ ∈ R.vars)
    (hm₅R : m₅ ∈ R.vars) (hm₆R : m₆ ∈ R.vars)
    (hF₄ : ∀ (z : Fin 11 → K) s, (initialOfCoords (update z k₄ s)).lowerFace (upperLow i 0) =
      update ((initialOfCoords z).lowerFace (upperLow i 0)) m₄ s)
    (hF₅ : ∀ (z : Fin 11 → K) s, (initialOfCoords (update z k₅ s)).lowerFace (upperLow i 1) =
      update ((initialOfCoords z).lowerFace (upperLow i 1)) m₅ s)
    (hF₆ : ∀ (z : Fin 11 → K) s, (initialOfCoords (update z k₆ s)).lowerFace (upperLow i 2) =
      update ((initialOfCoords z).lowerFace (upperLow i 2)) m₆ s)
    (hV₄ : ∀ (z : Fin 11 → K) s, upFace R i (update z k₄ s) = update (upFace R i z) 4
      (solve (evalP R) ((initialOfCoords (update z k₄ s)).lowerFace (upperLow i 0))))
    (hV₅ : ∀ (z : Fin 11 → K) s, upFace R i (update z k₅ s) = update (upFace R i z) 5
      (solve (evalP R) ((initialOfCoords (update z k₅ s)).lowerFace (upperLow i 1))))
    (hV₆ : ∀ (z : Fin 11 → K) s, upFace R i (update z k₆ s) = update (upFace R i z) 6
      (solve (evalP R) ((initialOfCoords (update z k₆ s)).lowerFace (upperLow i 2))))
    (hraw : ∀ (z : Fin 11 → K) (j : Fin 8), j ∈ ({0, 1, 2, 3} : Finset (Fin 8)) →
      upFace R i z j = z (upperCoord i j)) :
    upperA (evalP R) i ≠ 0 := by
  have hQ := multiAffine_evalP hR
  have hdeg : R.degreeOf 7 = 1 := by
    have := hR 7
    have := mem_vars_iff_degreeOf_ne_zero.mp h7
    omega
  have hD : ∀ m, m ≠ 7 → m ∈ R.vars → splitDet R m ≠ 0 := fun m hm hmR ↦
    splitDet_ne_zero hirr hR hdeg hm hmR
  intro h0
  obtain ⟨H, hH_def⟩ : ∃ H, H = (∏ ℓ, lowerA (evalP R) ℓ) *
      rename (lowerCoord (upperLow i 0)) (splitDet R m₄) *
      rename (lowerCoord (upperLow i 1)) (splitDet R m₅) *
      rename (lowerCoord (upperLow i 2)) (splitDet R m₆) := ⟨_, rfl⟩
  have hH : H ≠ 0 := by
    rw [hH_def]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (prod_lowerA_ne_zero hR h7) ?_) ?_) ?_
    · exact rename_ne_zero_of_injective (lowerCoord_injective _) (hD _ hm₄ hm₄R)
    · exact rename_ne_zero_of_injective (lowerCoord_injective _) (hD _ hm₅ hm₅R)
    · exact rename_ne_zero_of_injective (lowerCoord_injective _) (hD _ hm₆ hm₆R)
  have hgood : ∀ z, MvPolynomial.eval z H ≠ 0 →
      (∀ ℓ, slope (evalP R) ((initialOfCoords z).lowerFace ℓ) ≠ 0) ∧
      eval ((initialOfCoords z).lowerFace (upperLow i 0)) (splitDet R m₄) ≠ 0 ∧
      eval ((initialOfCoords z).lowerFace (upperLow i 1)) (splitDet R m₅) ≠ 0 ∧
      eval ((initialOfCoords z).lowerFace (upperLow i 2)) (splitDet R m₆) ≠ 0 := by
    intro z hz
    rw [hH_def, map_mul, map_mul, map_mul] at hz
    have h6 := right_ne_zero_of_mul hz
    have hz1 := left_ne_zero_of_mul hz
    have h5 := right_ne_zero_of_mul hz1
    have hz2 := left_ne_zero_of_mul hz1
    have h4 := right_ne_zero_of_mul hz2
    have hl := left_ne_zero_of_mul hz2
    rw [eval_rename_lowerCoord seven_not_mem_vars_splitDet] at h4 h5 h6
    rw [map_prod] at hl
    refine ⟨fun ℓ ↦ ?_, h4, h5, h6⟩
    rw [← eval_lowerA hQ]
    exact (Finset.prod_ne_zero_iff.mp hl) ℓ (Finset.mem_univ _)
  -- Step 0: the slope of the upper face vanishes on `{H ≠ 0}`.
  have step0 : ∀ z, MvPolynomial.eval z H ≠ 0 → eval (upFace R i z) (slopePoly R) = 0 := by
    intro z hz
    have hl := (hgood z hz).1
    have e := congrArg (MvPolynomial.eval z) h0
    rw [eval_upperA hQ z i fun k ↦ hl _, map_zero] at e
    rw [eval_slopePoly]
    exact (mul_eq_zero.mp e).resolve_left (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hl _)
  -- Three sweeps.
  have step1 := stage hR hm₄ (V := upFace R i)
    (F := fun z ↦ (initialOfCoords z).lowerFace (upperLow i 0)) (p := 4) hF₄ hV₄
    (fun z hz ↦ ⟨(hgood z hz).1 _, (hgood z hz).2.1⟩) step0
  have step2 : ∀ a, ∀ z, MvPolynomial.eval z H ≠ 0 → ∀ b,
      eval (update (update (upFace R i z) 4 a) 5 b) (slopePoly R) = 0 := fun a ↦
    stage hR hm₅ (V := fun z ↦ update (upFace R i z) 4 a)
      (F := fun z ↦ (initialOfCoords z).lowerFace (upperLow i 1)) (p := 5) hF₅
      (fun z s ↦ by rw [hV₅, update_comm (by decide : (5 : Fin 8) ≠ 4)])
      (fun z hz ↦ ⟨(hgood z hz).1 _, (hgood z hz).2.2.1⟩) fun z hz ↦ step1 z hz a
  have step3 : ∀ a b, ∀ z, MvPolynomial.eval z H ≠ 0 → ∀ c,
      eval (update (update (update (upFace R i z) 4 a) 5 b) 6 c) (slopePoly R) = 0 :=
    fun a b ↦ stage hR hm₆ (V := fun z ↦ update (update (upFace R i z) 4 a) 5 b)
      (F := fun z ↦ (initialOfCoords z).lowerFace (upperLow i 2)) (p := 6) hF₆
      (fun z s ↦ by
        rw [hV₆, update_comm (by decide : (6 : Fin 8) ≠ 4),
          update_comm (by decide : (6 : Fin 8) ≠ 5)])
      (fun z hz ↦ ⟨(hgood z hz).1 _, (hgood z hz).2.2.2⟩) fun z hz ↦ step2 a z hz b
  -- The good-locus argument: the slope polynomial vanishes identically.
  apply slopePoly_ne_zero_of_mem hR h7
  refine eq_zero_of_forall_eval_comp hH {0, 1, 2, 3} (upperCoord_injective i)
    fun z hz p hp ↦ ?_
  rw [← step3 (p 4) (p 5) z hz (p 6)]
  refine eval_slopePoly_congr R fun v hv ↦ ?_
  by_cases e4 : v = 4
  · subst e4
    rw [update_of_ne (by decide), update_of_ne (by decide), update_self]
  by_cases e5 : v = 5
  · subst e5
    rw [update_of_ne (by decide), update_self]
  by_cases e6 : v = 6
  · subst e6
    rw [update_self]
  have hv' : v ∈ ({0, 1, 2, 3} : Finset (Fin 8)) := by
    revert hv e4 e5 e6; revert v; decide
  rw [update_of_ne e6, update_of_ne e5, update_of_ne e4, hraw z v hv', hp v hv']

/-- Coordinate bookkeeping for `upperA_ne_zero_aux`. -/
local macro "conjE_book" : tactic => `(tactic| first
  | (intro z s; funext j; fin_cases j <;>
      simp [upFace, Initial.lowerFace, Initial.upperFace, upperLow, Initial.faceUpper₁,
        Initial.faceUpper₂, Initial.faceUpper₃, Initial.faceUpper₄, Initial.x₁₂₃, Initial.x₁₂₄,
        Initial.x₁₃₄, Initial.x₂₃₄, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄,
        Initial.faceLower₁₃₄, Initial.faceLower₂₃₄, face, initialOfCoords])
  | (intro z j hj
     revert hj
     fin_cases j <;>
      simp [upFace, Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂,
        Initial.faceUpper₃, Initial.faceUpper₄, face, initialOfCoords, upperCoord]))

/-- **Upper slopes are nonzero**: for irreducible multi-affine `R` with `X₄, X₅, X₆, X₇`,
every upper slope polynomial `upperA (evalP R) i` is nonzero. -/
theorem upperA_ne_zero [Infinite K] {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R)
    (hR : PolyMA R) (h4 : (4 : Fin 8) ∈ R.vars) (h5 : (5 : Fin 8) ∈ R.vars)
    (h6 : (6 : Fin 8) ∈ R.vars) (h7 : (7 : Fin 8) ∈ R.vars) (i : Fin 4) :
    upperA (evalP R) i ≠ 0 := by
  fin_cases i
  · exact upperA_ne_zero_aux hirr hR h7 0 8 9 10 6 6 6 (by decide) (by decide) (by decide)
      h6 h6 h6 (by conjE_book) (by conjE_book) (by conjE_book) (by conjE_book) (by conjE_book)
      (by conjE_book) (by conjE_book)
  · exact upperA_ne_zero_aux hirr hR h7 1 6 7 10 5 5 6 (by decide) (by decide) (by decide)
      h5 h5 h6 (by conjE_book) (by conjE_book) (by conjE_book) (by conjE_book) (by conjE_book)
      (by conjE_book) (by conjE_book)
  · exact upperA_ne_zero_aux hirr hR h7 2 5 7 9 4 5 5 (by decide) (by decide) (by decide)
      h4 h5 h5 (by conjE_book) (by conjE_book) (by conjE_book) (by conjE_book) (by conjE_book)
      (by conjE_book) (by conjE_book)
  · exact upperA_ne_zero_aux hirr hR h7 3 5 6 8 4 4 4 (by decide) (by decide) (by decide)
      h4 h4 h4 (by conjE_book) (by conjE_book) (by conjE_book) (by conjE_book) (by conjE_book)
      (by conjE_book) (by conjE_book)

/-- **Lemma B, first half** (`o2-conjecture-E.md` §2.2): for an irreducible multi-affine `R`
depending on `X₄, X₅, X₆, X₇`, over an infinite field, the regularity polynomial is nonzero. -/
theorem regPoly_ne_zero [Infinite K] {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R)
    (hR : PolyMA R) (h4 : (4 : Fin 8) ∈ R.vars) (h5 : (5 : Fin 8) ∈ R.vars)
    (h6 : (6 : Fin 8) ∈ R.vars) (h7 : (7 : Fin 8) ∈ R.vars) : regPoly (evalP R) ≠ 0 :=
  mul_ne_zero (prod_lowerA_ne_zero hR h7)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ upperA_ne_zero hirr hR h4 h5 h6 h7 i)

/-- **Lemma B** (`o2-conjecture-E.md` §2.2): for an irreducible multi-affine `R` depending on
`X₄, X₅, X₆, X₇`, over an infinite field, generic agreement is equivalent to the vanishing of
the three defining cross polynomials `C₁₂, C₁₃, C₁₄`. -/
theorem genericAgree_iff_cross [Infinite K] {R : MvPolynomial (Fin 8) K} (hirr : Irreducible R)
    (hR : PolyMA R) (h4 : (4 : Fin 8) ∈ R.vars) (h5 : (5 : Fin 8) ∈ R.vars)
    (h6 : (6 : Fin 8) ∈ R.vars) (h7 : (7 : Fin 8) ∈ R.vars) :
    GenericAgree (evalP R) ↔ crossPoly (evalP R) 0 1 = 0 ∧ crossPoly (evalP R) 0 2 = 0 ∧
      crossPoly (evalP R) 0 3 = 0 := by
  rw [genericAgree_iff (multiAffine_evalP hR)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨regPoly_ne_zero hirr hR h4 h5 h6 h7, h⟩⟩

/-- **Lemma B, `CV` form**: under the hypotheses of `genericAgree_iff_cross`, generic agreement
is equivalent to `CrossVanish` (all twelve cross polynomials vanish). -/
theorem genericAgree_iff_crossVanish [Infinite K] {R : MvPolynomial (Fin 8) K}
    (hirr : Irreducible R) (hR : PolyMA R) (h4 : (4 : Fin 8) ∈ R.vars)
    (h5 : (5 : Fin 8) ∈ R.vars) (h6 : (6 : Fin 8) ∈ R.vars) (h7 : (7 : Fin 8) ∈ R.vars) :
    GenericAgree (evalP R) ↔ CrossVanish (evalP R) := by
  refine ⟨crossVanish_of_genericAgree (multiAffine_evalP hR), fun h ↦ ?_⟩
  exact (genericAgree_iff_cross hirr hR h4 h5 h6 h7).mpr ⟨h 0 1, h 0 2, h 0 3⟩

end IntegrableSystems.CubeType.ConjE
