module

public import IntegrableSystems.Classification.CubeTypeO2GuardQuotient
public import IntegrableSystems.Classification.CubeTypeMixedSquareGuard

/-!
# Pole-richness of guarded sources from top certificates; the edge kernels

Notes `docs/conjectures/o2-mixed-content-cover.md` §17; blueprint `thm:o2m_quotient_assembly`.

* `poleRich_of_cert`: a GA multi-affine `P` is pole-rich as soon as `P(X₇ = s) ≠ 0` for every
  `s` and, for every `s`, a nonzero polynomial in the eleven coordinates certifies (at regular data)
  that the top differs from `s`. The eleven coordinates and the four lower solved values are
  handled once and for all: the lower faces are seven distinct coordinates (tables `kapL`).
* `topCert_of_solvedSlot`: for a kernel `R` whose variables other than `X₇` lie in one solved
  slot `e ∈ {4, 5, 6}` and content `A` free of `X₇` and `X_e`, the cleared polynomial
  `hPoly R R_s 0 j e` (`R_s = R(X₇ = s)`, `MixedSquareGuard.hPoly`) is such a certificate. It is
  nonzero by the graph lemma (`MixedSquareGuard.hPoly_ne_zero`): `R` does not divide `R_s(X₇)`.
* **`poleRich_guardedAt_edge`**: every guarded source with an edge kernel (`u = 4, 5, 6`, every
  `EdgeForm`, parabolic included, any content) is pole-rich. Hence its declared class is its
  twisted class (`u0DeclEquiv_iff_twClass_edge`).
* `nonVertexPoleRich_of_squares`: `NonVertexPoleRich` reduces to the square strata
  `u = 1, 2, 3` (`SquarePoleRich`).

`SquarePoleRich` is proved in `CubeTypeO2GuardPoleSquare`. Not claimed: O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2GuardPoleEdge

open Function Finset MvPolynomial
open MixedContentCover MixedContentGuard MixedSectorInvariant MixedTwistedOrbit MixedTwistedPole
  MixedSquareGuard O2MainConditional O2GuardQuotient

noncomputable section

variable {K : Type*} [Field K]

/-! ## Lower faces realise any point -/

/-- Inverse coordinate tables of the lower faces (`kapL j (lowF j k) = k` for `k ≠ 7`). -/
def kapL : Fin 4 → Fin 11 → Fin 8 :=
  ![![0, 1, 2, 3, 0, 4, 5, 0, 6, 0, 0], ![0, 1, 2, 0, 3, 4, 0, 5, 0, 6, 0],
    ![0, 1, 0, 2, 3, 0, 4, 5, 0, 0, 6], ![0, 0, 1, 2, 3, 0, 0, 0, 4, 5, 6]]

theorem kapL_lowF : ∀ (j : Fin 4) (k : Fin 8), k ≠ 7 → kapL j (lowF j k) = k := by decide

theorem lowSub_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K} {s : K} (h : aeval (sub7 s) P ≠ 0)
    (j : Fin 4) : aeval (lowSub j s) P ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_eval_ne_zero_iff.mpr h
  rw [eval_sub7] at hx
  intro h0
  apply hx
  have e := eval_lowSub (fun c ↦ x (kapL j c)) j s P
  rw [h0, map_zero] at e
  rw [evalP] at e
  have hfx : update ((initialOfCoords fun c ↦ x (kapL j c)).lowerFace j) 7 s = update x 7 s := by
    funext k
    by_cases hk : k = 7
    · subst hk; simp
    · rw [update_of_ne hk, update_of_ne hk, lowerFace_apply _ j k hk, kapL_lowF j k hk]
  rw [hfx] at e
  exact e.symm

theorem solve_ne_of {Q : (Fin 8 → K) → K} (hQ : MultiAffine Q) {F : Fin 8 → K} {s : K}
    (hs : slope Q F ≠ 0) (h : Q (update F 7 s) ≠ 0) : solve Q F ≠ s := fun he ↦
  h ((solve_spec hQ F hs s).mpr he.symm)

theorem X_sub_C_ne_zero' (c : Fin 11) (s : K) : (X c - C s : MvPolynomial (Fin 11) K) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ ↦ s + 1)) h
  simp at this

/-- **Pole-richness from top certificates.** -/
theorem poleRich_of_cert [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hG : GenericAgree (evalP P)) (hlow : ∀ s : K, aeval (sub7 s) P ≠ 0)
    (htop : ∀ s : K, ∃ T : MvPolynomial (Fin 11) K, T ≠ 0 ∧ ∀ z : Fin 11 → K,
      (initialOfCoords z).EightSlopeRegular (evalP P) → eval z T ≠ 0 →
        (initialOfCoords z).top₁ (evalP P) ≠ s) :
    PoleRich (evalP P) := by
  classical
  intro S
  choose T hT0 hTspec using htop
  obtain ⟨g, hg, hgood⟩ := hG
  have hM := multiAffine_evalP hP
  have h1 : (∏ c : Fin 11, ∏ s ∈ S, (X c - C s : MvPolynomial (Fin 11) K)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun c _ ↦ prod_ne_zero_iff.mpr fun s _ ↦ X_sub_C_ne_zero' c s
  have h2 : (∏ j : Fin 4, ∏ s ∈ S, aeval (lowSub j s) P) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ prod_ne_zero_iff.mpr fun s _ ↦ lowSub_ne_zero (hlow s) j
  have h3 : (∏ s ∈ S, T s) ≠ 0 := prod_ne_zero_iff.mpr fun s _ ↦ hT0 s
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hg h1) h2) h3)
  simp only [map_mul, map_prod] at hz
  have hgz : eval z g ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hz))
  have hc : ∀ c : Fin 11, z c ∉ S := fun c hcS ↦ by
    have := prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul hz))) c (mem_univ c)
    have := prod_ne_zero_iff.mp this (z c) hcS
    simp at this
  have hl : ∀ j : Fin 4, ∀ s ∈ S,
      evalP P (update ((initialOfCoords z).lowerFace j) 7 s) ≠ 0 := fun j s hs ↦ by
    have := prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hz)) j (mem_univ j)
    have := prod_ne_zero_iff.mp this s hs
    rwa [eval_lowSub] at this
  have ht : ∀ s ∈ S, eval z (T s) ≠ 0 := fun s hs ↦
    prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) s hs
  obtain ⟨hreg, hag⟩ := hgood z hgz
  have hlo : ∀ j : Fin 4, solve (evalP P) ((initialOfCoords z).lowerFace j) ∉ S := fun j hjS ↦
    solve_ne_of hM (slope_lowerFace_ne_zero hreg j) (hl j _ hjS) rfl
  have htp : (initialOfCoords z).top₁ (evalP P) ∉ S := fun hS ↦
    hTspec _ z hreg (ht _ hS) rfl
  refine ⟨initialOfCoords z, hreg, ?_⟩
  simp only [Initial.poleValues, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl)
  · exact hc 0
  · exact hc 1
  · exact hc 2
  · exact hc 3
  · exact hc 4
  · exact hc 5
  · exact hc 6
  · exact hc 7
  · exact hc 8
  · exact hc 9
  · exact hc 10
  · exact hlo 0
  · exact hlo 1
  · exact hlo 2
  · exact hlo 3
  · exact htp
  · rw [← hag.1]; exact htp
  · rw [← hag.2.1]; exact htp
  · rw [← hag.2.2]; exact htp

/-! ## Certificates from a single solved slot -/

theorem upperFace_mul_eq {A R : MvPolynomial (Fin 8) K} (hA7 : (7 : Fin 8) ∉ A.vars)
    {v : Initial K} (hv : v.EightSlopeRegular (evalP (A * R))) (u : Fin 4) :
    v.upperFace (evalP (A * R)) u = v.upperFace (evalP R) u := by
  have hA7' : A.degreeOf 7 = 0 := by
    by_contra h0; exact hA7 (mem_vars_iff_degreeOf_ne_zero.mpr h0)
  have hA : ∀ f y, evalP A (update f 7 y) = evalP A f := evalP_update_seven hA7'
  have hm : evalP (A * R) = fun f ↦ evalP A f * evalP R f := evalP_mul A R
  rw [hm] at hv ⊢
  have e1 : v.x₁₂₃ (fun f ↦ evalP A f * evalP R f) = v.x₁₂₃ (evalP R) :=
    solve_mul_of_slope_ne_zero hA hv.1
  have e2 : v.x₁₂₄ (fun f ↦ evalP A f * evalP R f) = v.x₁₂₄ (evalP R) :=
    solve_mul_of_slope_ne_zero hA hv.2.1
  have e3 : v.x₁₃₄ (fun f ↦ evalP A f * evalP R f) = v.x₁₃₄ (evalP R) :=
    solve_mul_of_slope_ne_zero hA hv.2.2.1
  have e4 : v.x₂₃₄ (fun f ↦ evalP A f * evalP R f) = v.x₂₃₄ (evalP R) :=
    solve_mul_of_slope_ne_zero hA hv.2.2.2.1
  fin_cases u <;>
    simp only [Initial.upperFace, Initial.faceUpper₁, Initial.faceUpper₂, Initial.faceUpper₃,
      Initial.faceUpper₄, e1, e2, e3, e4]

/-- The polynomial `R(X₇ = s)` is nonzero for an irreducible multi-affine `R` with a variable
other than `X₇`. -/
theorem sub7_ne_zero [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : Irreducible R) (hRMA : PolyMA R)
    {k : Fin 8} (hk : k ∈ R.vars) (hk7 : k ≠ 7) (s : K) : aeval (sub7 s) R ≠ 0 := by
  intro h0
  have hM := multiAffine_evalP hRMA
  have hdec : R = slope7P R * (X 7 - C s) := by
    refine MvPolynomial.funext fun x ↦ ?_
    have h1 := congrArg (MvPolynomial.eval x) h0
    rw [eval_sub7, map_zero] at h1
    have h2 := hM x 7 (x 7)
    rw [update_eq_self] at h2
    have h3 := hM x 7 s
    rw [map_mul, eval_slope7P, map_sub, eval_X, eval_C]
    change evalP R x = _
    rw [h2]
    change evalP R (update x 7 s) = 0 at h1
    rw [h3] at h1
    unfold slope
    linear_combination h1
  rcases hR.isUnit_or_isUnit hdec with hu | hu
  · obtain ⟨c, -, hc⟩ : ∃ c : K, c ≠ 0 ∧ slope7P R = C c := by
      obtain ⟨Q, hQ⟩ := hu.exists_right_inv
      have hS0 : slope7P R ≠ 0 := hu.ne_zero
      have hQ0 : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hQ; exact zero_ne_one hQ
      have := totalDegree_mul_of_isDomain hS0 hQ0
      rw [hQ, totalDegree_one] at this
      have h0' : (slope7P R).totalDegree = 0 := by omega
      rw [totalDegree_eq_zero_iff_eq_C] at h0'
      exact ⟨_, fun h ↦ hS0 (by rw [h0', h, C_0]), h0'⟩
    have hsub : R.vars ⊆ {7} := by
      rw [hdec, hc]
      refine (vars_mul _ _).trans (union_subset (by rw [vars_C]; exact empty_subset _) ?_)
      intro v hv
      rcases mem_union.mp (vars_sub_subset (X 7 : MvPolynomial (Fin 8) K) hv) with h | h
      · rwa [vars_X] at h
      · rw [vars_C] at h; exact absurd h (Finset.notMem_empty v)
    exact hk7 (mem_singleton.mp (hsub hk))
  · have : (X 7 - C s : MvPolynomial (Fin 8) K).totalDegree = 0 := by
      obtain ⟨Q, hQ⟩ := hu.exists_right_inv
      have hQ0 : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hQ; exact zero_ne_one hQ
      have := totalDegree_mul_of_isDomain hu.ne_zero hQ0
      rw [hQ, totalDegree_one] at this
      omega
    rw [totalDegree_eq_zero_iff_eq_C] at this
    have e1 := congrArg (MvPolynomial.eval (fun _ ↦ s + 1)) this
    have e2 := congrArg (MvPolynomial.eval (fun _ ↦ s)) this
    simp only [map_sub, eval_X, eval_C] at e1 e2
    exact one_ne_zero (by linear_combination e1 - e2)

/-! ## The edge kernels -/

theorem sub7_eq_self [Infinite K] {A : MvPolynomial (Fin 8) K} (hA7 : (7 : Fin 8) ∉ A.vars)
    (s : K) : aeval (sub7 s) A = A :=
  MvPolynomial.funext fun x ↦ by rw [eval_sub7, eval_update_of_notMem_vars hA7]

theorem upperFace_zero_solved {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) (z : Fin 11 → K)
    (Q : (Fin 8 → K) → K) :
    (initialOfCoords z).upperFace Q 0 e =
      solve Q ((initialOfCoords z).lowerFace (upLowF 0 e)) := by
  rcases he with rfl | rfl | rfl <;> rfl

/-- The edge kernel `a X_e X₇ + b X₇ + c X_e + d`. -/
def edgeK (e : Fin 8) (a b c d : K) : MvPolynomial (Fin 8) K :=
  C a * X e * X 7 + C b * X 7 + C c * X e + C d

theorem sub7_edgeK {e : Fin 8} (he7 : e ≠ 7) (a b c d s : K) :
    aeval (sub7 s) (edgeK e a b c d) = C (a * s + c) * X e + C (b * s + d) := by
  simp only [edgeK, map_add, map_mul, aeval_C, aeval_X, algebraMap_eq, sub7, if_neg he7,
    if_true]
  ring

theorem sub7_edgeK_ne_zero {e : Fin 8} (he7 : e ≠ 7) {a b c d : K} (hdet : a * d - b * c ≠ 0)
    (s : K) : C (a * s + c) * X e + C (b * s + d) ≠ (0 : MvPolynomial (Fin 8) K) := by
  intro h0
  have e0 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0
  have e1 := congrArg (MvPolynomial.eval (fun _ ↦ (1 : K))) h0
  simp only [map_add, map_mul, eval_C, eval_X, map_zero, mul_zero, zero_add, mul_one] at e0 e1
  apply hdet
  linear_combination a * e0 - b * (e1 - e0)
theorem polyMA_lin (e : Fin 8) (α β : K) : PolyMA (C α * X e + C β : MvPolynomial (Fin 8) K) :=
  fun v ↦ (degreeOf_add_le v _ _).trans (max_le ((degreeOf_C_mul_le _ v α).trans
    (by rw [degreeOf_X]; split_ifs <;> omega)) (by rw [degreeOf_C]; omega))

theorem vars_lin_subset (e : Fin 8) (α β : K) :
    (C α * X e + C β : MvPolynomial (Fin 8) K).vars ⊆ {e} := by
  intro v hv
  rcases mem_union.mp (vars_add_subset _ _ hv) with h | h
  · rcases mem_union.mp (vars_mul _ _ h) with h' | h'
    · rw [vars_C] at h'; exact absurd h' (Finset.notMem_empty v)
    · rwa [vars_X] at h'
  · rw [vars_C] at h; exact absurd h (Finset.notMem_empty v)

/-- **The top certificate of an edge kernel.** -/
theorem topCert_edge [Infinite K] {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6) {a b c d : K}
    (hdet : a * d - b * c ≠ 0) {A : MvPolynomial (Fin 8) K} (hA7 : (7 : Fin 8) ∉ A.vars)
    (hR : Irreducible (edgeK e a b c d)) (hRMA : PolyMA (edgeK e a b c d))
    (hRe : e ∈ (edgeK e a b c d).vars) (hPMA : PolyMA (A * edgeK e a b c d))
    (hex : ∃ x, slope (evalP (edgeK e a b c d)) x ≠ 0) (s : K) :
    ∃ T : MvPolynomial (Fin 11) K, T ≠ 0 ∧ ∀ z : Fin 11 → K,
      (initialOfCoords z).EightSlopeRegular (evalP (A * edgeK e a b c d)) → eval z T ≠ 0 →
        (initialOfCoords z).top₁ (evalP (A * edgeK e a b c d)) ≠ s := by
  have he7 : e ≠ 7 := by rcases he with rfl | rfl | rfl <;> decide
  set R := edgeK e a b c d with hRdef
  set Rs : MvPolynomial (Fin 8) K := C (a * s + c) * X e + C (b * s + d) with hRsdef
  have hRs : aeval (sub7 s) R = Rs := sub7_edgeK he7 a b c d s
  have hRsMA : PolyMA Rs := polyMA_lin e _ _
  have hRsv : ∀ t ∈ Rs.vars, t = e := fun t ht ↦ mem_singleton.mp (vars_lin_subset e _ _ ht)
  have hRs0 : Rs ≠ 0 := sub7_edgeK_ne_zero he7 hdet s
  set j := upLowF 0 e
  have hπ : Involutive (Equiv.swap e 7) := Equiv.swap_apply_self e 7
  have hC : ∀ t ∈ Rs.vars, t ≠ e → (t : ℕ) < 4 := fun t ht hte ↦ absurd (hRsv t ht) hte
  have hsol := upperFace_zero_solved (K := K) he
  refine ⟨hPoly R Rs 0 j e, ?_, fun z hreg hz ↦ ?_⟩
  · refine hPoly_ne_zero hR hRMA hRsMA hex (π := Equiv.swap e 7) (κ := kapL j) hπ
      (Equiv.swap_apply_right e 7) (fun k _ hk7 ↦ kapL_lowF j k hk7)
      (fun t ht hte ↦ absurd (hRsv t ht) hte) hC hsol ?_
    refine not_dvd_of_unshared hπ hRs0 hRe fun t ht h ↦ ?_
    rw [hRsv t ht, Equiv.swap_apply_left] at h
    exact he7 h.symm
  · have hA7' : A.degreeOf 7 = 0 := by
      by_contra h0; exact hA7 (mem_vars_iff_degreeOf_ne_zero.mpr h0)
    have hAi : ∀ f y, evalP A (update f 7 y) = evalP A f := evalP_update_seven hA7'
    have hm : evalP (A * R) = fun f ↦ evalP A f * evalP R f := evalP_mul A R
    set v := initialOfCoords z
    have hsP := slope_lowerFace_ne_zero hreg j
    rw [hm, slope_mul_of_indep hAi] at hsP
    have hsR : slope (evalP R) (v.lowerFace j) ≠ 0 := right_ne_zero_of_mul hsP
    have hev := eval_hPoly hRsMA hC hsol z hsR
    have hU : evalP Rs (v.upperFace (evalP R) 0) ≠ 0 := by
      intro h0; apply hz; rw [hev, h0, mul_zero]
    rw [← hRs, evalP, eval_sub7, ← upperFace_mul_eq hA7 hreg 0] at hU
    have hsU : slope (evalP (A * R)) (v.upperFace (evalP (A * R)) 0) ≠ 0 := hreg.2.2.2.2.1
    intro htop
    have hzero : evalP (A * R) (update (v.upperFace (evalP (A * R)) 0) 7 s) = 0 :=
      (solve_spec (multiAffine_evalP hPMA) _ hsU s).mpr htop.symm
    rw [hm] at hzero hsU hU
    beta_reduce at hzero
    rw [hAi] at hzero
    rw [slope_mul_of_indep hAi] at hsU
    exact hU ((mul_eq_zero.mp hzero).resolve_left (left_ne_zero_of_mul hsU))

/-- **Guarded sources with an edge kernel are pole-rich** (every `EdgeForm`, any content). -/
theorem poleRich_guardedAt_edge [Infinite K] {e : Fin 8} (he : e = 4 ∨ e = 5 ∨ e = 6)
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hG : GenericAgree (evalP P))
    (h : GuardedAt e P) : PoleRich (evalP P) := by
  have he7 : e ≠ 7 := by rcases he with rfl | rfl | rfl <;> decide
  obtain ⟨A, R, -, rfl, hA7, -, hR, hRMA, hRv, hform, -⟩ := h
  have hE : EdgeForm e R := by rcases he with rfl | rfl | rfl <;> exact hform
  obtain ⟨a, b, c, d, hdet, hReq⟩ := hE
  have hRk : R = edgeK e a b c d := hReq
  subst hRk
  have hRe : e ∈ (edgeK e a b c d).vars := by
    rw [hRv]; rcases he with rfl | rfl | rfl <;> decide
  have hex := exists_slope_ne_zero_of_genericAgree
    (genericAgree_of_edgeForm he ⟨a, b, c, d, hdet, rfl⟩)
  refine poleRich_of_cert hP hG (fun s ↦ ?_) (topCert_edge he hdet hA7 hR hRMA hRe hP hex)
  have hA0 : A ≠ 0 := left_ne_zero_of_mul (ne_zero_of_genericAgree_evalP hG)
  rw [map_mul, sub7_eq_self hA7, sub7_edgeK he7]
  exact mul_ne_zero hA0 (sub7_edgeK_ne_zero he7 hdet s)

/-- **The declared class of an edge-kernel guarded source is its twisted class.** -/
theorem u0DeclEquiv_iff_twClass_edge [IsAlgClosed K] [CharZero K] {e : Fin 8}
    (he : e = 4 ∨ e = 5 ∨ e = 6) {P P' : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h : GuardedAt e P) : U0DeclEquiv (evalP P) (evalP P') ↔ TwClass P P' := by
  have : Infinite K := IsAlgClosed.instInfinite
  have hG := genericAgree_of_guardedNF hP ⟨e, h⟩
  exact u0DeclEquiv_iff_twClass hP (ne_zero_of_genericAgree_evalP hG)
    (poleRich_guardedAt_edge he hP hG h)

/-- **Named input, squares only**: guarded sources on the squares `u = 1, 2, 3` are pole-rich. -/
def SquarePoleRich (K : Type*) [Field K] : Prop :=
  ∀ u : Fin 8, (u = 1 ∨ u = 2 ∨ u = 3) → ∀ P : MvPolynomial (Fin 8) K, PolyMA P →
    GuardedAt u P → PoleRich (evalP P)

/-- **`NonVertexPoleRich` reduces to the squares.** -/
theorem nonVertexPoleRich_of_squares [IsAlgClosed K] [CharZero K] (h : SquarePoleRich K) :
    NonVertexPoleRich K := by
  have : Infinite K := IsAlgClosed.instInfinite
  intro P hP hg hV
  obtain ⟨u, hu⟩ := hg
  have hG := genericAgree_of_guardedNF hP ⟨u, hu⟩
  have hu0 : u ≠ 0 := by obtain ⟨-, -, h0, -⟩ := hu; exact h0
  fin_cases u
  · exact absurd rfl hu0
  · exact h 1 (Or.inl rfl) P hP hu
  · exact h 2 (Or.inr (Or.inl rfl)) P hP hu
  · exact h 3 (Or.inr (Or.inr rfl)) P hP hu
  · exact poleRich_guardedAt_edge (Or.inl rfl) hP hG hu
  · exact poleRich_guardedAt_edge (Or.inr (Or.inl rfl)) hP hG hu
  · exact poleRich_guardedAt_edge (Or.inr (Or.inr rfl)) hP hG hu
  · exact absurd (vtxSrc_of_guardedAt_seven hu) hV

end

end IntegrableSystems.CubeType.O2GuardPoleEdge
