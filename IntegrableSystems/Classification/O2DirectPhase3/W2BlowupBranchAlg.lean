module

public import IntegrableSystems.Classification.O2DirectPhase3.W2BlowupBranchBase

/-!
# Phase 3 (`W2BlowupBranchAlg`): the algebra of root rigidity (Theorem B, generic part)

Lane P5o (`docs/conjectures/o2-direct-phase3.md` §5.3). Generic lemmas about pairs `(N, D)` of
multi-affine polynomials and the Wronskian `w2Wr`, used in `W2BlowupBranch` to prove that root
rigidity of `P ∈ W₂` gives `IsW2CaseJ P ∨ ParityRankLE2 P`.

## Contents
* `w2Wr_eq_zero_of_parallel`: a pair parallel to a pair free of `X_v` has zero `X_v`-Wronskian.
* `eq_sub_mul_pderiv_of_w2Sub`: vanishing on `X_u = X_w` gives the factor `X_u - X_w`.
* `w2_typeD_weak`, `w2_typeD_strong`: a root depending on its own slot `s` and free of an off slot
  `u` (and vanishing on the even diagonal) has `N, D` divisible by `X_u - X_w`, with cofactors free of
  `X_u, X_w` and still depending on `X_s`.
* `QuadTN`, `quad_one_or_beta`, `quad_span_of_TN`, `quad_triple_span`: the coefficient linear
  algebra of three type-N roots `L₁, L₂, L₃ = L₁ + L₂`.
* `w2_mixed_contra_D`, `w2_mixed_contra_N`: a type-D root and a type-N root cannot coexist.

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist CornerReversal ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. Parallel pairs and the factor lemma -/

/-- If `d * N = n * D` for a nonzero pair `(n, d)` free of `X_v`, then `w2Wr v N D = 0`. -/
theorem w2Wr_eq_zero_of_parallel {v : Fin 8} {N D n d : MvPolynomial (Fin 8) K}
    (hn : v ∉ n.vars) (hd : v ∉ d.vars) (hnd : ¬(n = 0 ∧ d = 0)) (h : d * N = n * D) :
    w2Wr v N D = 0 := by
  have hn' : pderiv v n = 0 := pderiv_eq_zero_of_notMem_vars hn
  have hd' : pderiv v d = 0 := pderiv_eq_zero_of_notMem_vars hd
  have h' : d * pderiv v N = n * pderiv v D := by
    have := congrArg (pderiv v) h
    simp only [Derivation.leibniz, smul_eq_mul, hn', hd', mul_zero, add_zero] at this
    exact this
  have h1 : d * w2Wr v N D = 0 := by
    unfold w2Wr; linear_combination (pderiv v D) * h - D * h'
  have h2 : n * w2Wr v N D = 0 := by
    unfold w2Wr; linear_combination (-N) * h' + (pderiv v N) * h
  by_cases hd0 : d = 0
  · have hn0 : n ≠ 0 := fun h0 ↦ hnd ⟨h0, hd0⟩
    exact (mul_eq_zero.mp h2).resolve_left hn0
  · exact (mul_eq_zero.mp h1).resolve_left hd0

/-- Vanishing on `X_u = X_w` of a polynomial affine in `X_u` gives the factor `X_u - X_w`. -/
theorem eq_sub_mul_pderiv_of_w2Sub {u w : Fin 8} {p : MvPolynomial (Fin 8) K}
    (hdeg : p.degreeOf u ≤ 1) (h : w2Sub u (X w) p = 0) : p = (X u - X w) * pderiv u p := by
  have e := eq_pderiv_mul_X_add_of_deg_le_one hdeg
  rw [w2Sub_eq (X w) hdeg] at h
  linear_combination e + h

theorem X_sub_X_ne_zero {i j : Fin 8} (h : i ≠ j) : (X i - X j : MvPolynomial (Fin 8) K) ≠ 0 :=
  sub_ne_zero.mpr fun e ↦ h (X_injective e)

theorem w2Sub_X_sub_X_self {u w : Fin 8} (h : u ≠ w) :
    w2Sub u (X w) (X u - X w : MvPolynomial (Fin 8) K) = 0 := by
  rw [map_sub, w2Sub_X_self, w2Sub_X_of_ne h.symm, sub_self]

theorem w2Sub_X_sub_X_self' {u w : Fin 8} (h : u ≠ w) :
    w2Sub w (X u) (X u - X w : MvPolynomial (Fin 8) K) = 0 := by
  rw [map_sub, w2Sub_X_self, w2Sub_X_of_ne h, sub_self]

theorem degreeOf_w2Sub_X_le {u w v : Fin 8} (hvw : v ≠ w) {p : MvPolynomial (Fin 8) K}
    (hdeg : p.degreeOf u ≤ 1) : (w2Sub u (X w) p).degreeOf v ≤ p.degreeOf v := by
  rw [w2Sub_eq (X w) hdeg]
  refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_mul_le v _ _).trans ?_
    rw [degreeOf_X_of_ne hvw, zero_add]
    exact degreeOf_pderiv_le_self u v p
  · rw [evalVarZero_eq_evalSetZero]; exact degreeOf_evalSetZero_le _ _ _

theorem vars_w2Sub_X_subset {u w : Fin 8} {p : MvPolynomial (Fin 8) K}
    (hdeg : p.degreeOf u ≤ 1) : (w2Sub u (X w) p).vars ⊆ insert w (p.vars.erase u) := by
  rw [w2Sub_eq (X w) hdeg]
  intro v hv
  rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with h | h
  · rcases Finset.mem_union.mp (vars_mul _ _ h) with h1 | h1
    · rw [vars_X, Finset.mem_singleton] at h1
      exact h1 ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun e ↦ notMem_vars_pderiv_of_deg_le_one hdeg (e ▸ h1), vars_pderiv_subset u p h1⟩)
  · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨fun e ↦ notMem_vars_evalVarZero u p (e ▸ h), vars_evalVarZero_subset u p h⟩)

/-- Substituting `X_u ↦ X_w` and back is the identity on polynomials free of `X_w`. -/
theorem w2Sub_w2Sub_back {u w : Fin 8} (huw : u ≠ w) {p : MvPolynomial (Fin 8) K}
    (hdeg : p.degreeOf u ≤ 1) (hw : w ∉ p.vars) : w2Sub w (X u) (w2Sub u (X w) p) = p := by
  rw [w2Sub_eq (X w) hdeg, map_add, map_mul, w2Sub_X_self,
    w2Sub_of_notMem_vars _ (fun h ↦ hw (vars_pderiv_subset u p h)),
    w2Sub_of_notMem_vars _ (fun h ↦ hw (vars_evalVarZero_subset u p h))]
  conv_rhs => rw [eq_pderiv_mul_X_add_of_deg_le_one hdeg]
  ring

private theorem eval_aeval_w2 (x : Fin 8 → K) (f : Fin 8 → MvPolynomial (Fin 8) K)
    (p : MvPolynomial (Fin 8) K) :
    MvPolynomial.eval x (aeval f p) = MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul_X a j ha => rw [map_mul, map_mul, map_mul, ha, aeval_X, eval_X]

theorem eval_w2Sub (x : Fin 8 → K) (v : Fin 8) (q p : MvPolynomial (Fin 8) K) :
    MvPolynomial.eval x (w2Sub v q p) = MvPolynomial.eval (update x v (MvPolynomial.eval x q)) p := by
  rw [w2Sub, eval_aeval_w2]
  have hf : (fun i ↦ MvPolynomial.eval x (update (X : Fin 8 → MvPolynomial (Fin 8) K) v q i)) =
      update x v (MvPolynomial.eval x q) := by
    funext i
    by_cases hi : i = v
    · subst hi; simp
    · simp [update_of_ne hi]
  rw [hf]

/-- A polynomial vanishing on `X₄ = X₅ = X₆` is killed by the composite substitution
`X_u ↦ X_w`, `X_s ↦ X_w`, whenever that composite lands in the diagonal. -/
theorem w2Sub_w2Sub_eq_zero [Infinite K] {p : MvPolynomial (Fin 8) K}
    (h : ∀ x : Fin 8 → K, x 5 = x 4 → x 6 = x 4 → MvPolynomial.eval x p = 0) {u w s : Fin 8}
    (hws : w ≠ s) (huw : u ≠ w)
    (hz : ∀ z : Fin 8 → K, z u = z w → z s = z w → z 5 = z 4 ∧ z 6 = z 4) :
    w2Sub s (X w) (w2Sub u (X w) p) = 0 := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_w2Sub, eval_w2Sub, map_zero]
  simp only [eval_X]
  set z := update (update x s (x w)) u (update x s (x w) w)
  have hzw : z w = x w := by simp [z, update_of_ne huw.symm, update_of_ne hws]
  have hzu : z u = x w := by simp [z, update_of_ne hws]
  have hzs : z s = x w := by
    by_cases hsu : s = u
    · exact hsu ▸ hzu
    · simp [z, update_of_ne hsu]
  obtain ⟨h5, h6⟩ := hz z (hzu.trans hzw.symm) (hzs.trans hzw.symm)
  exact h z h5 h6

/-! ## §2. Type D roots -/

/-- **Weak type D.** If `w2Wr u N D = 0`, `w2Wr s N D ≠ 0`, and `N, D` vanish under
`X_u ↦ X_w, X_s ↦ X_w`, then `N, D` vanish under `X_u ↦ X_w`. -/
theorem w2_typeD_weak {u w s : Fin 8} (hus : u ≠ s) (hws : w ≠ s)
    {N D : MvPolynomial (Fin 8) K} (hN : ∀ v, N.degreeOf v ≤ 1) (hD : ∀ v, D.degreeOf v ≤ 1)
    (hWu : w2Wr u N D = 0) (hWs : w2Wr s N D ≠ 0)
    (hdN : w2Sub s (X w) (w2Sub u (X w) N) = 0) (hdD : w2Sub s (X w) (w2Sub u (X w) D) = 0) :
    w2Sub u (X w) N = 0 ∧ w2Sub u (X w) D = 0 := by
  have hpar := w2Sub_parallel (X w) (hN u) (hD u) hWu
  have hN's : (w2Sub u (X w) N).degreeOf s ≤ 1 := (degreeOf_w2Sub_X_le hws.symm (hN u)).trans (hN s)
  have hD's : (w2Sub u (X w) D).degreeOf s ≤ 1 := (degreeOf_w2Sub_X_le hws.symm (hD u)).trans (hD s)
  have eN := eq_sub_mul_pderiv_of_w2Sub hN's hdN
  have eD := eq_sub_mul_pderiv_of_w2Sub hD's hdD
  have hne : (X s - X w : MvPolynomial (Fin 8) K) ≠ 0 := X_sub_X_ne_zero hws.symm
  have hpar' : pderiv s (w2Sub u (X w) D) * N = pderiv s (w2Sub u (X w) N) * D := by
    have h0 : (X s - X w) * (pderiv s (w2Sub u (X w) D) * N - pderiv s (w2Sub u (X w) N) * D) = 0 := by
      linear_combination hpar - N * eD + D * eN
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hne)
  have hz : pderiv s (w2Sub u (X w) N) = 0 ∧ pderiv s (w2Sub u (X w) D) = 0 := by
    by_contra hc
    exact hWs (w2Wr_eq_zero_of_parallel (notMem_vars_pderiv_of_deg_le_one hN's)
      (notMem_vars_pderiv_of_deg_le_one hD's) hc hpar')
  refine ⟨?_, ?_⟩
  · rw [eN, hz.1, mul_zero]
  · rw [eD, hz.2, mul_zero]

/-- **Strong type D.** With both off-slot Wronskians zero and the own-slot Wronskian nonzero, `N` and
`D` are `(X_u - X_w)` times cofactors free of `X_u, X_w` whose `X_s`-Wronskian is nonzero. -/
theorem w2_typeD_strong {u w s : Fin 8} (hus : u ≠ s) (hws : w ≠ s) (huw : u ≠ w)
    {N D : MvPolynomial (Fin 8) K} (hN : ∀ v, N.degreeOf v ≤ 1) (hD : ∀ v, D.degreeOf v ≤ 1)
    (hWu : w2Wr u N D = 0) (hWw : w2Wr w N D = 0) (hWs : w2Wr s N D ≠ 0)
    (hdN : w2Sub s (X w) (w2Sub u (X w) N) = 0) (hdD : w2Sub s (X w) (w2Sub u (X w) D) = 0)
    (hdN' : w2Sub s (X u) (w2Sub w (X u) N) = 0) (hdD' : w2Sub s (X u) (w2Sub w (X u) D) = 0) :
    N = (X u - X w) * pderiv u N ∧ D = (X u - X w) * pderiv u D ∧
      u ∉ (pderiv u N).vars ∧ w ∉ (pderiv u N).vars ∧
      u ∉ (pderiv u D).vars ∧ w ∉ (pderiv u D).vars ∧
      w2Wr s (pderiv u N) (pderiv u D) ≠ 0 := by
  obtain ⟨h1N, h1D⟩ := w2_typeD_weak hus hws hN hD hWu hWs hdN hdD
  obtain ⟨h2N, h2D⟩ := w2_typeD_weak hws hus hN hD hWw hWs hdN' hdD'
  have eN := eq_sub_mul_pderiv_of_w2Sub (hN u) h1N
  have eD := eq_sub_mul_pderiv_of_w2Sub (hD u) h1D
  have eN' := eq_sub_mul_pderiv_of_w2Sub (hN w) h2N
  have eD' := eq_sub_mul_pderiv_of_w2Sub (hD w) h2D
  have hne : (X u - X w : MvPolynomial (Fin 8) K) ≠ 0 := X_sub_X_ne_zero huw
  have kN : pderiv u N = -pderiv w N := by
    have h0 : (X u - X w) * (pderiv u N + pderiv w N) = 0 := by linear_combination eN' - eN
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h0).resolve_left hne)
  have kD : pderiv u D = -pderiv w D := by
    have h0 : (X u - X w) * (pderiv u D + pderiv w D) = 0 := by linear_combination eD' - eD
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h0).resolve_left hne)
  refine ⟨eN, eD, notMem_vars_pderiv_of_deg_le_one (hN u), ?_,
    notMem_vars_pderiv_of_deg_le_one (hD u), ?_, ?_⟩
  · rw [kN, vars_neg]; exact notMem_vars_pderiv_of_deg_le_one (hN w)
  · rw [kD, vars_neg]; exact notMem_vars_pderiv_of_deg_le_one (hD w)
  · intro h0
    apply hWs
    have hlam : pderiv s (X u - X w : MvPolynomial (Fin 8) K) = 0 := by
      rw [map_sub, pderiv_X_of_ne hus, pderiv_X_of_ne hws, sub_self]
    have dN : pderiv s N = (X u - X w) * pderiv s (pderiv u N) := by
      conv_lhs => rw [eN]
      rw [Derivation.leibniz, hlam, smul_zero, add_zero, smul_eq_mul]
    have dD : pderiv s D = (X u - X w) * pderiv s (pderiv u D) := by
      conv_lhs => rw [eD]
      rw [Derivation.leibniz, hlam, smul_zero, add_zero, smul_eq_mul]
    unfold w2Wr at h0 ⊢
    rw [dN, dD]
    linear_combination (X u - X w) ^ 2 * h0 + ((X u - X w) * pderiv s (pderiv u D)) * eN -
      ((X u - X w) * pderiv s (pderiv u N)) * eD


private theorem hgadd' {G : MvPolynomial (Fin 8) K → Prop}
    (hGadd : ∀ x y, G x → G y → G (x + y)) (hGC : ∀ (c : K) x, G x → G (C c * x))
    {x y : MvPolynomial (Fin 8) K} {a b : K} (hx : G x) (hy : G y) : G (C a * x - C b * y) := by
  have := hGadd _ _ (hGC a x hx) (hGC (-b) y hy)
  rwa [map_neg, neg_mul, ← sub_eq_add_neg] at this

/-! ## §3. Type N roots: coefficient linear algebra -/

/-- The coefficient form of `(d₀ + d₁a)(N₀ + N₁a) = (n₀ + n₁a)(D₀ + D₁a)` for a nonzero scalar pair,
with `Q = ![N₀, N₁, D₀, D₁]`. -/
def QuadTN (Q : Fin 4 → MvPolynomial (Fin 8) K) : Prop :=
  ∃ n0 n1 d0 d1 : K, ¬(n0 = 0 ∧ n1 = 0 ∧ d0 = 0 ∧ d1 = 0) ∧
    C d0 * Q 0 = C n0 * Q 2 ∧ C d0 * Q 1 + C d1 * Q 0 = C n0 * Q 3 + C n1 * Q 2 ∧
    C d1 * Q 1 = C n1 * Q 3

/-- A constant root `(ν : δ)`: `δ N = ν D`. -/
def QuadBeta (Q : Fin 4 → MvPolynomial (Fin 8) K) : Prop :=
  ∃ ν δ : K, ¬(ν = 0 ∧ δ = 0) ∧ C δ * Q 0 = C ν * Q 2 ∧ C δ * Q 1 = C ν * Q 3

/-- All four coefficients are scalar multiples of one `g` satisfying `G`. -/
def QuadOne (G : MvPolynomial (Fin 8) K → Prop) (Q : Fin 4 → MvPolynomial (Fin 8) K) : Prop :=
  ∃ g, G g ∧ ∀ m, ∃ c : K, Q m = C c * g

/-- `x ∈ K E₁ + K E₂`. -/
def Sp (E1 E2 x : MvPolynomial (Fin 8) K) : Prop := ∃ a b : K, x = C a * E1 + C b * E2

theorem Sp.lin {E1 E2 x y : MvPolynomial (Fin 8) K} (hx : Sp E1 E2 x) (hy : Sp E1 E2 y) (a b : K) :
    Sp E1 E2 (C a * x + C b * y) := by
  obtain ⟨a1, b1, rfl⟩ := hx
  obtain ⟨a2, b2, rfl⟩ := hy
  exact ⟨a * a1 + b * a2, a * b1 + b * b2, by simp only [map_add, map_mul]; ring⟩

theorem Sp.add {E1 E2 x y : MvPolynomial (Fin 8) K} (hx : Sp E1 E2 x) (hy : Sp E1 E2 y) :
    Sp E1 E2 (x + y) := by
  simpa using hx.lin hy 1 1

theorem Sp.sub {E1 E2 x y : MvPolynomial (Fin 8) K} (hx : Sp E1 E2 x) (hy : Sp E1 E2 y) :
    Sp E1 E2 (x - y) := by
  have := hx.lin hy 1 (-1)
  simpa [sub_eq_add_neg] using this

theorem Sp.cancel {E1 E2 x : MvPolynomial (Fin 8) K} {c : K} (hc : c ≠ 0)
    (h : Sp E1 E2 (C c * x)) : Sp E1 E2 x := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨c⁻¹ * a, c⁻¹ * b, ?_⟩
  have : x = C c⁻¹ * (C c * x) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  rw [this, hab]; simp only [map_mul]; ring

theorem Sp.left (E1 E2 : MvPolynomial (Fin 8) K) : Sp E1 E2 E1 := ⟨1, 0, by simp⟩

theorem Sp.right (E1 E2 : MvPolynomial (Fin 8) K) : Sp E1 E2 E2 := ⟨0, 1, by simp⟩

theorem quad_one_or_beta (G : MvPolynomial (Fin 8) K → Prop)
    (hGadd : ∀ x y, G x → G y → G (x + y)) (hGC : ∀ (c : K) x, G x → G (C c * x))
    {Q : Fin 4 → MvPolynomial (Fin 8) K} (hQ : ∀ m, G (Q m)) (h : QuadTN Q) :
    QuadOne G Q ∨ QuadBeta Q := by
  obtain ⟨n0, n1, d0, d1, hne, E0, E1, E2⟩ := h
  by_cases hΔ : n0 * d1 - n1 * d0 = 0
  · right
    have hΔ' : (C n0 * C d1 : MvPolynomial (Fin 8) K) = C n1 * C d0 := by
      rw [← map_mul, ← map_mul, sub_eq_zero.mp hΔ]
    by_cases h00 : n0 = 0 ∧ d0 = 0
    · obtain ⟨rfl, rfl⟩ := h00
      refine ⟨n1, d1, fun h ↦ hne ⟨rfl, h.1, rfl, h.2⟩, ?_, E2⟩
      simpa using E1
    · refine ⟨n0, d0, fun h ↦ h00 ⟨h.1, h.2⟩, E0, ?_⟩
      have hX0 : C n0 * (C n1 * Q 2 - C d1 * Q 0) = 0 := by
        linear_combination (-(C n1)) * E0 - Q 0 * hΔ'
      have hX1 : C d0 * (C n1 * Q 2 - C d1 * Q 0) = 0 := by
        linear_combination (-(C d1)) * E0 - Q 2 * hΔ'
      have hX : C n1 * Q 2 - C d1 * Q 0 = 0 := by
        by_cases hn0 : n0 = 0
        · have hd0 : d0 ≠ 0 := fun h ↦ h00 ⟨hn0, h⟩
          exact (mul_eq_zero.mp hX1).resolve_left (C_ne_zero.mpr hd0)
        · exact (mul_eq_zero.mp hX0).resolve_left (C_ne_zero.mpr hn0)
      linear_combination E1 + hX
  · left
    have hC : (C (n0 * d1 - n1 * d0) : MvPolynomial (Fin 8) K) = C n0 * C d1 - C n1 * C d0 := by
      simp only [map_sub, map_mul]
    set g0 := C d1 * Q 0 - C n1 * Q 2 with hg0
    have h0 : C (n0 * d1 - n1 * d0) * Q 0 = C n0 * g0 := by
      rw [hC, hg0]; linear_combination (-(C n1)) * E0
    have h1 : C (n0 * d1 - n1 * d0) * Q 1 = C n1 * g0 := by
      rw [hC, hg0]; linear_combination C n0 * E2 - C n1 * E1
    have h2 : C (n0 * d1 - n1 * d0) * Q 2 = C d0 * g0 := by
      rw [hC, hg0]; linear_combination (-(C d1)) * E0
    have h3 : C (n0 * d1 - n1 * d0) * Q 3 = C d1 * g0 := by
      rw [hC, hg0]; linear_combination C d0 * E2 - C d1 * E1
    have hinv : ∀ y : MvPolynomial (Fin 8) K, y = C (n0 * d1 - n1 * d0)⁻¹ * (C (n0 * d1 - n1 * d0) * y) :=
      fun y ↦ by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hΔ, map_one, one_mul]
    refine ⟨C (n0 * d1 - n1 * d0)⁻¹ * g0,
      hGC _ _ (hgadd' hGadd hGC (hQ 0) (hQ 2)), fun m ↦ ?_⟩
    fin_cases m
    · exact ⟨n0, by show Q 0 = _; rw [hinv (Q 0), h0]; ring⟩
    · exact ⟨n1, by show Q 1 = _; rw [hinv (Q 1), h1]; ring⟩
    · exact ⟨d0, by show Q 2 = _; rw [hinv (Q 2), h2]; ring⟩
    · exact ⟨d1, by show Q 3 = _; rw [hinv (Q 3), h3]; ring⟩


theorem quad_span_of_TN (G : MvPolynomial (Fin 8) K → Prop)
    (hGadd : ∀ x y, G x → G y → G (x + y)) (hGC : ∀ (c : K) x, G x → G (C c * x))
    {Q : Fin 4 → MvPolynomial (Fin 8) K} (hQ : ∀ m, G (Q m)) (h : QuadTN Q) :
    ∃ E1 E2, G E1 ∧ G E2 ∧ ∀ m, Sp E1 E2 (Q m) := by
  rcases quad_one_or_beta G hGadd hGC hQ h with ⟨g, hg, hc⟩ | ⟨ν, δ, hne, e0, e1⟩
  · refine ⟨g, g, hg, hg, fun m ↦ ?_⟩
    obtain ⟨c, hc⟩ := hc m
    exact ⟨c, 0, by rw [hc]; simp⟩
  · by_cases hδ : δ = 0
    · have hν : ν ≠ 0 := fun h ↦ hne ⟨h, hδ⟩
      subst hδ
      have h2 : Q 2 = 0 := by
        have := e0.symm; rw [C_0, zero_mul] at this
        exact (mul_eq_zero.mp this).resolve_left (C_ne_zero.mpr hν)
      have h3 : Q 3 = 0 := by
        have := e1.symm; rw [C_0, zero_mul] at this
        exact (mul_eq_zero.mp this).resolve_left (C_ne_zero.mpr hν)
      refine ⟨Q 0, Q 1, hQ 0, hQ 1, fun m ↦ ?_⟩
      fin_cases m
      · exact Sp.left _ _
      · exact Sp.right _ _
      · exact ⟨0, 0, by show Q 2 = _; rw [h2]; simp⟩
      · exact ⟨0, 0, by show Q 3 = _; rw [h3]; simp⟩
    · refine ⟨Q 2, Q 3, hQ 2, hQ 3, fun m ↦ ?_⟩
      fin_cases m
      · exact Sp.cancel hδ ⟨ν, 0, by show C δ * Q 0 = _; rw [e0]; simp⟩
      · exact Sp.cancel hδ ⟨0, ν, by show C δ * Q 1 = _; rw [e1]; simp⟩
      · exact Sp.left _ _
      · exact Sp.right _ _

/-- Two quadruples each spanned by one element: everything lies in the span of the two. -/
theorem quad_alpha_pair (G : MvPolynomial (Fin 8) K → Prop)
    {Qa Qb Qc : Fin 4 → MvPolynomial (Fin 8) K} {ea eb : K}
    (ha : QuadOne G Qa) (hb : QuadOne G Qb) (hrel : ∀ m, Qc m = C ea * Qa m + C eb * Qb m) :
    ∃ E1 E2, G E1 ∧ G E2 ∧ ∀ m, Sp E1 E2 (Qa m) ∧ Sp E1 E2 (Qb m) ∧ Sp E1 E2 (Qc m) := by
  obtain ⟨g, hg, hcg⟩ := ha
  obtain ⟨g', hg', hcg'⟩ := hb
  refine ⟨g, g', hg, hg', fun m ↦ ?_⟩
  obtain ⟨c, hc⟩ := hcg m
  obtain ⟨c', hc'⟩ := hcg' m
  have h1 : Sp g g' (Qa m) := ⟨c, 0, by rw [hc]; simp⟩
  have h2 : Sp g g' (Qb m) := ⟨0, c', by rw [hc']; simp⟩
  exact ⟨h1, h2, by rw [hrel m]; exact h1.lin h2 ea eb⟩

private theorem beta_transfer {νa δa νb δb : K} (hθ : νa * δb = νb * δa) (hb : ¬(νb = 0 ∧ δb = 0))
    {x y : MvPolynomial (Fin 8) K} (E : C δb * x = C νb * y) : C δa * x = C νa * y := by
  have hθ' : (C νa * C δb : MvPolynomial (Fin 8) K) = C νb * C δa := by
    rw [← map_mul, ← map_mul, hθ]
  have h1 : C δb * (C δa * x - C νa * y) = 0 := by
    linear_combination (C δa) * E - y * hθ'
  have h2 : C νb * (C δa * x - C νa * y) = 0 := by
    linear_combination (C νa) * E - x * hθ'
  refine sub_eq_zero.mp ?_
  by_cases hδ : δb = 0
  · exact (mul_eq_zero.mp h2).resolve_left (C_ne_zero.mpr fun h ↦ hb ⟨h, hδ⟩)
  · exact (mul_eq_zero.mp h1).resolve_left (C_ne_zero.mpr hδ)

private theorem beta_solve {νa δa νb δb ea eb : K} (hθ : νa * δb - νb * δa ≠ 0)
    (hea : ea ≠ 0) (heb : eb ≠ 0) {a b c e z0 z2 E1 E2 : MvPolynomial (Fin 8) K}
    (Ea : C δa * a = C νa * b) (Eb : C δb * c = C νb * e)
    (hN : z0 = C ea * a + C eb * c) (hD : z2 = C ea * b + C eb * e)
    (h0 : Sp E1 E2 z0) (h2 : Sp E1 E2 z2) :
    Sp E1 E2 a ∧ Sp E1 E2 b ∧ Sp E1 E2 c ∧ Sp E1 E2 e := by
  have hA : C (ea * (νa * δb - νb * δa)) * a = C νa * (C δb * z0 + C (-νb) * z2) := by
    rw [hN, hD]; simp only [map_mul, map_sub, map_neg]
    linear_combination (-(C ea * C νb)) * Ea - (C νa * C eb) * Eb
  have hB : C (ea * (νa * δb - νb * δa)) * b = C δa * (C δb * z0 + C (-νb) * z2) := by
    rw [hN, hD]; simp only [map_mul, map_sub, map_neg]
    linear_combination (-(C ea * C δb)) * Ea - (C δa * C eb) * Eb
  have hC' : C (eb * (νa * δb - νb * δa)) * c = C (-νb) * (C δa * z0 + C (-νa) * z2) := by
    rw [hN, hD]; simp only [map_mul, map_sub, map_neg]
    linear_combination (C νb * C ea) * Ea + (C eb * C νa) * Eb
  have hE : C (eb * (νa * δb - νb * δa)) * e = C (-δb) * (C δa * z0 + C (-νa) * z2) := by
    rw [hN, hD]; simp only [map_mul, map_sub, map_neg]
    linear_combination (C δb * C ea) * Ea + (C eb * C δa) * Eb
  have s1 : Sp E1 E2 (C δb * z0 + C (-νb) * z2) := h0.lin h2 _ _
  have s2 : Sp E1 E2 (C δa * z0 + C (-νa) * z2) := h0.lin h2 _ _
  have hz : ∀ {x : MvPolynomial (Fin 8) K} (k : K), Sp E1 E2 x → Sp E1 E2 (C k * x) := fun k hx ↦ by
    simpa using hx.lin hx k 0
  refine ⟨Sp.cancel (mul_ne_zero hea hθ) (hA ▸ hz _ s1), Sp.cancel (mul_ne_zero hea hθ) (hB ▸ hz _ s1),
    Sp.cancel (mul_ne_zero heb hθ) (hC' ▸ hz _ s2), Sp.cancel (mul_ne_zero heb hθ) (hE ▸ hz _ s2)⟩

/-- Two constant roots: either all three quadruples share one constant root, or everything lies in
the coefficient span of the third quadruple. -/
theorem quad_beta_pair (G : MvPolynomial (Fin 8) K → Prop)
    (hGadd : ∀ x y, G x → G y → G (x + y)) (hGC : ∀ (c : K) x, G x → G (C c * x))
    {Qa Qb Qc : Fin 4 → MvPolynomial (Fin 8) K} {ea eb : K} (hea : ea ≠ 0) (heb : eb ≠ 0)
    (ha : QuadBeta Qa) (hb : QuadBeta Qb) (hc : QuadTN Qc) (hQc : ∀ m, G (Qc m))
    (hrel : ∀ m, Qc m = C ea * Qa m + C eb * Qb m)
    (hnc : ∀ ν δ : K, ¬(ν = 0 ∧ δ = 0) → C δ * Qa 0 = C ν * Qa 2 → C δ * Qa 1 = C ν * Qa 3 →
      C δ * Qb 0 = C ν * Qb 2 → C δ * Qb 1 = C ν * Qb 3 →
      C δ * Qc 0 = C ν * Qc 2 → C δ * Qc 1 = C ν * Qc 3 → False) :
    ∃ E1 E2, G E1 ∧ G E2 ∧ ∀ m, Sp E1 E2 (Qa m) ∧ Sp E1 E2 (Qb m) ∧ Sp E1 E2 (Qc m) := by
  obtain ⟨νa, δa, hna, ea0, ea1⟩ := ha
  obtain ⟨νb, δb, hnb, eb0, eb1⟩ := hb
  by_cases hθ : νa * δb - νb * δa = 0
  · exfalso
    have hθ' := sub_eq_zero.mp hθ
    have fb0 := beta_transfer hθ' hnb eb0
    have fb1 := beta_transfer hθ' hnb eb1
    refine hnc νa δa hna ea0 ea1 fb0 fb1 ?_ ?_
    · rw [hrel 0, hrel 2]; linear_combination (C ea) * ea0 + (C eb) * fb0
    · rw [hrel 1, hrel 3]; linear_combination (C ea) * ea1 + (C eb) * fb1
  · obtain ⟨E1, E2, hE1, hE2, hsp⟩ := quad_span_of_TN G hGadd hGC hQc hc
    obtain ⟨s0, s2, s0', s2'⟩ := beta_solve hθ hea heb ea0 eb0 (hrel 0) (hrel 2) (hsp 0) (hsp 2)
    obtain ⟨s1, s3, s1', s3'⟩ := beta_solve hθ hea heb ea1 eb1 (hrel 1) (hrel 3) (hsp 1) (hsp 3)
    refine ⟨E1, E2, hE1, hE2, fun m ↦ ⟨?_, ?_, hsp m⟩⟩
    · fin_cases m
      exacts [s0, s1, s2, s3]
    · fin_cases m
      exacts [s0', s1', s2', s3']

/-- **All three roots of type N.** With `Q₃ = Q₁ + Q₂`, if no constant root is common to all
three, then all coefficients of `Q₁, Q₂` lie in a two-dimensional span. -/
theorem quad_triple_span (G : MvPolynomial (Fin 8) K → Prop)
    (hGadd : ∀ x y, G x → G y → G (x + y)) (hGC : ∀ (c : K) x, G x → G (C c * x))
    {Q1 Q2 : Fin 4 → MvPolynomial (Fin 8) K} (hG1 : ∀ m, G (Q1 m)) (hG2 : ∀ m, G (Q2 m))
    (h1 : QuadTN Q1) (h2 : QuadTN Q2) (h3 : QuadTN (fun m ↦ Q1 m + Q2 m))
    (hnc : ∀ ν δ : K, ¬(ν = 0 ∧ δ = 0) → C δ * Q1 0 = C ν * Q1 2 → C δ * Q1 1 = C ν * Q1 3 →
      C δ * Q2 0 = C ν * Q2 2 → C δ * Q2 1 = C ν * Q2 3 → False) :
    ∃ E1 E2, G E1 ∧ G E2 ∧ ∀ m, Sp E1 E2 (Q1 m) ∧ Sp E1 E2 (Q2 m) := by
  have hG3 : ∀ m, G (Q1 m + Q2 m) := fun m ↦ hGadd _ _ (hG1 m) (hG2 m)
  have r12 : ∀ m, Q1 m + Q2 m = C 1 * Q1 m + C 1 * Q2 m := fun m ↦ by simp
  have r13 : ∀ m, Q2 m = C (-1) * Q1 m + C 1 * (Q1 m + Q2 m) := fun m ↦ by simp
  have r23 : ∀ m, Q1 m = C (-1) * Q2 m + C 1 * (Q1 m + Q2 m) := fun m ↦ by simp
  have hne1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rcases quad_one_or_beta G hGadd hGC hG1 h1 with o1 | b1 <;>
  rcases quad_one_or_beta G hGadd hGC hG2 h2 with o2 | b2 <;>
  rcases quad_one_or_beta G hGadd hGC hG3 h3 with o3 | b3
  · obtain ⟨E1, E2, a, b, s⟩ := quad_alpha_pair G o1 o2 r12
    exact ⟨E1, E2, a, b, fun m ↦ ⟨(s m).1, (s m).2.1⟩⟩
  · obtain ⟨E1, E2, a, b, s⟩ := quad_alpha_pair G o1 o2 r12
    exact ⟨E1, E2, a, b, fun m ↦ ⟨(s m).1, (s m).2.1⟩⟩
  · obtain ⟨E1, E2, a, b, s⟩ := quad_alpha_pair G o1 o3 r13
    exact ⟨E1, E2, a, b, fun m ↦ ⟨(s m).1, (s m).2.2⟩⟩
  · obtain ⟨E1, E2, a, b, s⟩ := quad_beta_pair G hGadd hGC hne1 one_ne_zero b2 b3 h1 hG1 r23
      (fun ν δ hn a0 a1 _ _ c0 c1 ↦ hnc ν δ hn c0 c1 a0 a1)
    exact ⟨E1, E2, a, b, fun m ↦ ⟨(s m).2.2, (s m).1⟩⟩
  · obtain ⟨E1, E2, a, b, s⟩ := quad_alpha_pair G o2 o3 r23
    exact ⟨E1, E2, a, b, fun m ↦ ⟨(s m).2.2, (s m).1⟩⟩
  · obtain ⟨E1, E2, a, b, s⟩ := quad_beta_pair G hGadd hGC hne1 one_ne_zero b1 b3 h2 hG2 r13
      (fun ν δ hn c0 c1 _ _ d0 d1 ↦ hnc ν δ hn c0 c1 d0 d1)
    exact ⟨E1, E2, a, b, fun m ↦ ⟨(s m).1, (s m).2.2⟩⟩
  · obtain ⟨E1, E2, a, b, s⟩ := quad_beta_pair G hGadd hGC one_ne_zero one_ne_zero b1 b2 h3 hG3 r12
      (fun ν δ hn c0 c1 d0 d1 _ _ ↦ hnc ν δ hn c0 c1 d0 d1)
    exact ⟨E1, E2, a, b, fun m ↦ ⟨(s m).1, (s m).2.1⟩⟩
  · obtain ⟨E1, E2, a, b, s⟩ := quad_beta_pair G hGadd hGC one_ne_zero one_ne_zero b1 b2 h3 hG3 r12
      (fun ν δ hn c0 c1 d0 d1 _ _ ↦ hnc ν δ hn c0 c1 d0 d1)
    exact ⟨E1, E2, a, b, fun m ↦ ⟨(s m).1, (s m).2.1⟩⟩


/-! ## §4. From Wronskians to scalar data -/

/-- A type-N root: if `N/D` is free of `X₀, X₄, X₅, X₆` and `N, D` live in `X₀, X₁, X₄, X₅, X₆`,
then `(N, D)` is parallel to a nonzero pair in `K[X₁]` of degree `≤ 1`. -/
theorem w2_typeN_parallel {N D : MvPolynomial (Fin 8) K}
    (hN : ∀ v, N.degreeOf v ≤ 1) (hD : ∀ v, D.degreeOf v ≤ 1)
    (hNv : N.vars ⊆ {0, 1, 4, 5, 6}) (hDv : D.vars ⊆ {0, 1, 4, 5, 6})
    (hW : ∀ v ∈ ({0, 4, 5, 6} : Finset (Fin 8)), w2Wr v N D = 0) (hne : ¬(N = 0 ∧ D = 0)) :
    ∃ n d : MvPolynomial (Fin 8) K, ¬(n = 0 ∧ d = 0) ∧ d * N = n * D ∧
      n.vars ⊆ {1} ∧ d.vars ⊆ {1} ∧ n.degreeOf 1 ≤ 1 ∧ d.degreeOf 1 ≤ 1 := by
  obtain ⟨N', D', hne', hpar, hNv', hDv', hNd, hDd⟩ :=
    exists_parallel_spec ({0, 4, 5, 6} : Finset (Fin 8)) N D
      (fun v hv ↦ ⟨hN v, hD v, hW v hv⟩) hne
  have hsub : ∀ {S : Finset (Fin 8)}, S ⊆ {0, 1, 4, 5, 6} → S \ {0, 4, 5, 6} ⊆ {1} := by
    intro S hS v hv
    have h1 := Finset.mem_sdiff.mp hv
    have h2 := hS h1.1
    fin_cases v <;> simp_all
  refine ⟨N', D', hne', ?_, (hNv'.trans (Finset.sdiff_subset_sdiff hNv le_rfl)).trans (hsub le_rfl),
    (hDv'.trans (Finset.sdiff_subset_sdiff hDv le_rfl)).trans (hsub le_rfl),
    (hNd 1).trans (hN 1), (hDd 1).trans (hD 1)⟩
  linear_combination hpar

theorem eq_C_add_C_mul_X_one {n : MvPolynomial (Fin 8) K} (hv : n.vars ⊆ {1})
    (hd : n.degreeOf 1 ≤ 1) : ∃ a b : K, n = C a + C b * X 1 := by
  have e := eq_pderiv_mul_X_add_of_deg_le_one hd
  have h1 : (pderiv 1 n).vars = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun v hv' ↦ ?_
    have h := hv (vars_pderiv_subset 1 n hv')
    rw [Finset.mem_singleton] at h; subst h
    exact notMem_vars_pderiv_of_deg_le_one hd hv'
  have h0 : (evalVarZero 1 n).vars = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun v hv' ↦ ?_
    have h := hv (vars_evalVarZero_subset 1 n hv')
    rw [Finset.mem_singleton] at h; subst h
    exact notMem_vars_evalVarZero 1 n hv'
  refine ⟨(evalVarZero 1 n).coeff 0, (pderiv 1 n).coeff 0, ?_⟩
  rw [← vars_eq_empty_iff_eq_C.mp h1, ← vars_eq_empty_iff_eq_C.mp h0]
  linear_combination e

private theorem notMem_vars_lin {u : Fin 8} {a b x y : MvPolynomial (Fin 8) K} (ha : u ∉ a.vars)
    (hb : u ∉ b.vars) (hx : u ∉ x.vars) (hy : u ∉ y.vars) : u ∉ (a * x - b * y).vars := by
  intro h
  rcases Finset.mem_union.mp (vars_sub_subset _ h) with h1 | h1
  · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h2 | h2
    exacts [ha h2, hx h2]
  · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h2 | h2
    exacts [hb h2, hy h2]

/-- Scalarization: a parallel pair in `K[X₁]` gives `QuadTN` of the coefficient quadruple. -/
theorem quadTN_of_parallel {A0 A1 B0 B1 n d : MvPolynomial (Fin 8) K}
    (hA0 : 1 ∉ A0.vars) (hA1 : 1 ∉ A1.vars) (hB0 : 1 ∉ B0.vars) (hB1 : 1 ∉ B1.vars)
    (hnv : n.vars ⊆ {1}) (hdv : d.vars ⊆ {1}) (hnd1 : n.degreeOf 1 ≤ 1) (hdd1 : d.degreeOf 1 ≤ 1)
    (hnd : ¬(n = 0 ∧ d = 0)) (h : d * (A0 + A1 * X 1) = n * (B0 + B1 * X 1)) :
    QuadTN ![A0, A1, B0, B1] := by
  obtain ⟨n0, n1, rfl⟩ := eq_C_add_C_mul_X_one hnv hnd1
  obtain ⟨d0, d1, rfl⟩ := eq_C_add_C_mul_X_one hdv hdd1
  have hC : ∀ c : K, (1 : Fin 8) ∉ (C c : MvPolynomial (Fin 8) K).vars := fun c ↦ by simp
  have hz : (1 : Fin 8) ∉ (0 : MvPolynomial (Fin 8) K).vars := by simp
  obtain ⟨e0, e1, e2, -⟩ := cubic_coeff_eq_zero_of_notMem_vars
    (notMem_vars_lin (hC d0) (hC n0) hA0 hB0)
    (by
      have := notMem_vars_lin (hC d0) (hC n0) hA1 hB1
      have := notMem_vars_lin (hC d1) (hC n1) hA0 hB0
      intro hh
      rcases Finset.mem_union.mp (vars_add_subset _ _ (show (1 : Fin 8) ∈
        ((C d0 * A1 - C n0 * B1) + (C d1 * A0 - C n1 * B0)).vars by
          convert hh using 2; ring)) with h1 | h1
      · exact (notMem_vars_lin (hC d0) (hC n0) hA1 hB1) h1
      · exact (notMem_vars_lin (hC d1) (hC n1) hA0 hB0) h1)
    (notMem_vars_lin (hC d1) (hC n1) hA1 hB1) hz
    (show (C d0 * A0 - C n0 * B0) + (C d0 * A1 + C d1 * A0 - (C n0 * B1 + C n1 * B0)) * X 1 +
        (C d1 * A1 - C n1 * B1) * X 1 ^ 2 + 0 * X 1 ^ 3 = 0 by linear_combination h)
  refine ⟨n0, n1, d0, d1, ?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; exact hnd ⟨by simp, by simp⟩
  · simpa [sub_eq_zero] using e0
  · simpa [sub_eq_zero] using e1
  · simpa [sub_eq_zero] using e2

/-! ## §5. Mixed types are impossible -/

/-- Type-D root `j`, type-N root `i`, type-D root `k`: contradiction. Here `σ` substitutes
`X_{s_i} ↦ X_{s_k}`, which kills `L_j`. -/
theorem w2_mixed_contra_D {si sk : Fin 8}
    {Nj Dj Ni Di Nk Dk n d Nt Dt lam : MvPolynomial (Fin 8) K} {a b : K} (hb : b ≠ 0)
    (hrelN : Ni = C a * Nj + C b * Nk) (hrelD : Di = C a * Dj + C b * Dk)
    (hσN : w2Sub si (X sk) Nj = 0) (hσD : w2Sub si (X sk) Dj = 0)
    (hpar : d * Ni = n * Di) (hnd : ¬(n = 0 ∧ d = 0)) (hn : si ∉ n.vars) (hd : si ∉ d.vars)
    (hnk : sk ∉ n.vars) (hdk : sk ∉ d.vars)
    (hNk : Nk = lam * Nt) (hDk : Dk = lam * Dt) (hlam : w2Sub si (X sk) lam ≠ 0)
    (hNt : si ∉ Nt.vars) (hDt : si ∉ Dt.vars) (hWk : w2Wr sk Nt Dt ≠ 0) : False := by
  have h := congrArg (w2Sub si (X sk)) hpar
  rw [map_mul, map_mul, w2Sub_of_notMem_vars _ hn, w2Sub_of_notMem_vars _ hd, hrelN, hrelD] at h
  simp only [map_add, map_mul, hσN, hσD, hNk, hDk, w2Sub_of_notMem_vars _ hNt,
    w2Sub_of_notMem_vars _ hDt, w2Sub_of_notMem_vars _ (show si ∉ (C b : MvPolynomial (Fin 8) K).vars by simp),
    w2Sub_of_notMem_vars _ (show si ∉ (C a : MvPolynomial (Fin 8) K).vars by simp), mul_zero, zero_add] at h
  have h0 : (C b * w2Sub si (X sk) lam) * (d * Nt - n * Dt) = 0 := by linear_combination h
  have h1 : d * Nt = n * Dt :=
    sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero (C_ne_zero.mpr hb) hlam))
  exact hWk (w2Wr_eq_zero_of_parallel hnk hdk hnd h1)

/-- Type-D root `j`, type-N roots `i` and `k`: either `L_j` has the common root of `L_i, L_k`
(contradicting type D), or `σ` kills all three forms (`hall`). -/
theorem w2_mixed_contra_N {si sk sj : Fin 8}
    {Nj Dj Ni Di Nk Dk n d n' d' : MvPolynomial (Fin 8) K} {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hrelN : Ni = C a * Nj + C b * Nk) (hrelD : Di = C a * Dj + C b * Dk)
    (hσN : w2Sub si (X sk) Nj = 0) (hσD : w2Sub si (X sk) Dj = 0)
    (hpar : d * Ni = n * Di) (hnd : ¬(n = 0 ∧ d = 0)) (hn : si ∉ n.vars) (hd : si ∉ d.vars)
    (hnj : sj ∉ n.vars) (hdj : sj ∉ d.vars)
    (hpar' : d' * Nk = n' * Dk) (hnd' : ¬(n' = 0 ∧ d' = 0)) (hn' : si ∉ n'.vars) (hd' : si ∉ d'.vars)
    (hWj : w2Wr sj Nj Dj ≠ 0)
    (hall : w2Sub si (X sk) Ni = 0 → w2Sub si (X sk) Di = 0 → w2Sub si (X sk) Nk = 0 →
      w2Sub si (X sk) Dk = 0 → False) : False := by
  by_cases hθ : n * d' = n' * d
  · have hk : d * Nk = n * Dk := by
      have h1 : d' * (d * Nk - n * Dk) = 0 := by linear_combination d * hpar' - Dk * hθ
      have h2 : n' * (d * Nk - n * Dk) = 0 := by linear_combination n * hpar' - Nk * hθ
      refine sub_eq_zero.mp ?_
      by_cases hd0 : d' = 0
      · exact (mul_eq_zero.mp h2).resolve_left fun h ↦ hnd' ⟨h, hd0⟩
      · exact (mul_eq_zero.mp h1).resolve_left hd0
    have hj : d * Nj = n * Dj := by
      have h0 : C a * (d * Nj - n * Dj) = 0 := by
        rw [hrelN, hrelD] at hpar
        linear_combination hpar - C b * hk
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (C_ne_zero.mpr ha))
    exact hWj (w2Wr_eq_zero_of_parallel hnj hdj hnd hj)
  · set σ := w2Sub si (X sk : MvPolynomial (Fin 8) K)
    have hCb : σ (C b) = C b := w2Sub_of_notMem_vars _ (by simp)
    have hσi_N : σ Ni = C b * σ Nk := by rw [hrelN, map_add, map_mul, map_mul, hσN, hCb]; ring
    have hσi_D : σ Di = C b * σ Dk := by rw [hrelD, map_add, map_mul, map_mul, hσD, hCb]; ring
    have e1 : d * σ Nk = n * σ Dk := by
      have h := congrArg σ hpar
      rw [map_mul, map_mul, w2Sub_of_notMem_vars _ hn, w2Sub_of_notMem_vars _ hd, hσi_N, hσi_D] at h
      have h0 : C b * (d * σ Nk - n * σ Dk) = 0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (C_ne_zero.mpr hb))
    have e2 : d' * σ Nk = n' * σ Dk := by
      have h := congrArg σ hpar'
      rwa [map_mul, map_mul, w2Sub_of_notMem_vars _ hn', w2Sub_of_notMem_vars _ hd'] at h
    have hne : n * d' - n' * d ≠ 0 := sub_ne_zero.mpr hθ
    have hD0 : σ Dk = 0 := by
      have h0 : (n * d' - n' * d) * σ Dk = 0 := by linear_combination d * e2 - d' * e1
      exact (mul_eq_zero.mp h0).resolve_left hne
    have hN0 : σ Nk = 0 := by
      have h0 : (n * d' - n' * d) * σ Nk = 0 := by linear_combination n * e2 - n' * e1
      exact (mul_eq_zero.mp h0).resolve_left hne
    exact hall (by rw [hσi_N, hN0, mul_zero]) (by rw [hσi_D, hD0, mul_zero]) hN0 hD0

end

end IntegrableSystems.CubeType.O2DirectPhase3
