/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBSplit
public import IntegrableSystems.Classification.O2DirectPhase3.W2RootRigidS12
public import IntegrableSystems.Classification.O2DirectPhase3.FaceLemmaAlg

/-!
# O2 Direct-Proof Phase 3 — `BranchBDiagBase`: tools for the diagonal slices of Branch B

Lane P12 (`docs/conjectures/o2-direct-phase3.md` §9.2–9.3). Tools for the slice proofs of
Theorems 9.1 (transfer) and 9.2 (root rigidity) on an **affine** diagonal `X_v = λ X_u + μ`
(a Möbius map `g` with `g.2.2.1 = 0`):

* `bdSl u v l m`: the substitution `X_v ↦ l X_u + m` on `K[X₀..X₇]`; `bdSl_eq_zero_iff`: it kills
  `Q` iff `X_v - (l X_u + m)` divides `Q`; `mobGraph_dvd_iff_bdSl` for affine `g`;
* `aeval_pderiv_comm`, `evalVarZero_aeval_comm`: substitutions not touching slot `j` commute with
  `∂_j` and `X_j ↦ 0`;
* `splitDet_root_ident0`, `splitDet_root_ident1`: the slice root pairs (the Fin-8 form of
  Lemma 9.0): `B·A|_{X_j=0} - B|_{X_j=0}·A = X_j D_j` and `B·∂_jA - ∂_jB·A = -D_j`;
* `RLin`, `RLChain`, `rrHom_ne_zero`: the linear form of tool (Ind) — a multi-affine `G ≠ 0` does
  not vanish on a chain whose members are non-constant (of any degree) in a fresh coordinate;
* `rMob_aeval`: a generic lower solve under an injective substitution is a Möbius chain member;
* `irr_root_ne`: tool (Irr) — an irreducible full-support `P` does not vanish on `X_s = n/d` with
  `(n, d)` free of `X_s, X₇`.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. Substitutions and divisibility -/

section Subst

variable {σ : Type*}

/-- If `h` divides every `X_w - φ(w)`, it divides `Q - aeval φ Q`. -/
theorem dvd_sub_aeval {h : MvPolynomial σ K} {φ : σ → MvPolynomial σ K}
    (hφ : ∀ w, h ∣ X w - φ w) (Q : MvPolynomial σ K) : h ∣ Q - aeval φ Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, show p + q - (aeval φ p + aeval φ q) = (p - aeval φ p) + (q - aeval φ q) by ring]
    exact dvd_add hp hq
  | mul_X p w hp =>
    rw [map_mul, aeval_X,
      show p * X w - aeval φ p * φ w = (p - aeval φ p) * X w + aeval φ p * (X w - φ w) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (hφ w) _)

/-- Substitutions that fix `X_j` and introduce no `X_j` commute with `∂_j`. -/
theorem aeval_pderiv_comm [DecidableEq σ] {φ : σ → MvPolynomial σ K} {j : σ} (hj : φ j = X j)
    (hφ : ∀ w, w ≠ j → pderiv j (φ w) = 0) (Q : MvPolynomial σ K) :
    aeval φ (pderiv j Q) = pderiv j (aeval φ Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p w hp =>
    simp only [Derivation.leibniz, map_add, map_mul, aeval_X, smul_eq_mul, ← hp, pderiv_X]
    by_cases hw : w = j
    · subst hw; rw [hj, pderiv_X]; simp
    · rw [hφ w hw, Pi.single_eq_of_ne hw]; simp

/-- Substitutions that fix `X_j` and introduce no `X_j` commute with `X_j ↦ 0`. -/
theorem evalVarZero_aeval_comm [DecidableEq σ] {φ : σ → MvPolynomial σ K} {j : σ} (hj : φ j = X j)
    (hφ : ∀ w, w ≠ j → evalVarZero j (φ w) = φ w) (Q : MvPolynomial σ K) :
    evalVarZero j (aeval φ Q) = aeval φ (evalVarZero j Q) := by
  unfold evalVarZero
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun w ↦ ?_
  simp only [AlgHom.comp_apply, aeval_X]
  by_cases hw : w = j
  · subst hw; rw [hj, aeval_X, update_self, map_zero]
  · rw [update_of_ne hw, aeval_X]; exact hφ w hw

/-- A substitution with a left inverse is injective. -/
theorem aeval_injective_of_leftInv {τ : Type*} {φ : σ → MvPolynomial τ K}
    {ψ : τ → MvPolynomial σ K} (h : ∀ w, aeval ψ (φ w) = X w) :
    Injective (aeval φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) := by
  have e : (aeval ψ).comp (aeval φ) = AlgHom.id K (MvPolynomial σ K) :=
    MvPolynomial.algHom_ext fun w ↦ by simpa using h w
  intro p q hpq
  have := congrArg (aeval ψ) hpq
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, e, AlgHom.id_apply, AlgHom.id_apply] at this

end Subst

/-! ## §2. The affine slice on `K[X₀..X₇]` -/

/-- The substitution `X_v ↦ l X_u + m`. -/
def bdSl (u v : Fin 8) (l m : K) : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
  aeval (update X v (C l * X u + C m))

/-- The affine graph polynomial `X_v - (l X_u + m)`. -/
def bdH (u v : Fin 8) (l m : K) : MvPolynomial (Fin 8) K := X v - (C l * X u + C m)

theorem bdSl_bdH {u v : Fin 8} (huv : u ≠ v) (l m : K) : bdSl u v l m (bdH u v l m) = 0 := by
  simp [bdSl, bdH, update_of_ne huv]

/-- **The slice kills exactly the multiples of the graph polynomial.** -/
theorem bdSl_eq_zero_iff {u v : Fin 8} (huv : u ≠ v) (l m : K) (Q : MvPolynomial (Fin 8) K) :
    bdSl u v l m Q = 0 ↔ bdH u v l m ∣ Q := by
  constructor
  · intro h
    have hd := dvd_sub_aeval (h := bdH u v l m) (φ := update X v (C l * X u + C m)) (fun w ↦ by
      by_cases hw : w = v
      · subst hw; rw [update_self]; exact dvd_rfl
      · rw [update_of_ne hw, sub_self]; exact dvd_zero _) Q
    rw [show aeval (update X v (C l * X u + C m)) Q = bdSl u v l m Q from rfl, h, sub_zero] at hd
    exact hd
  · rintro ⟨k, rfl⟩
    rw [map_mul, bdSl_bdH huv, zero_mul]

/-- For an affine Möbius map (`r = 0`, `s ≠ 0`) the graph polynomial is `s · (X_v - (p/s X_u + q/s))`. -/
theorem mobGraph_affine {g : K × K × K × K} (hr : g.2.2.1 = 0) (hs : g.2.2.2 ≠ 0) (u v : Fin 8) :
    mobGraph g u v = C g.2.2.2 * bdH u v (g.1 / g.2.2.2) (g.2.1 / g.2.2.2) := by
  unfold mobGraph bdH
  rw [hr, C_0, zero_mul, zero_add]
  have e1 : C g.2.2.2 * C (g.1 / g.2.2.2) = (C g.1 : MvPolynomial (Fin 8) K) := by
    rw [← C_mul, mul_div_cancel₀ _ hs]
  have e2 : C g.2.2.2 * C (g.2.1 / g.2.2.2) = (C g.2.1 : MvPolynomial (Fin 8) K) := by
    rw [← C_mul, mul_div_cancel₀ _ hs]
  linear_combination (X u : MvPolynomial (Fin 8) K) * e1 + e2

/-- `gdet g ≠ 0` and `r = 0` force `s ≠ 0`. -/
theorem affine_s_ne_zero {g : K × K × K × K} (hg : gdet g ≠ 0) (hr : g.2.2.1 = 0) :
    g.2.2.2 ≠ 0 := by
  intro hs; apply hg; simp [gdet, hr, hs]

/-- `gdet g ≠ 0` and `r = 0` force `p ≠ 0`. -/
theorem affine_p_ne_zero {g : K × K × K × K} (hg : gdet g ≠ 0) (hr : g.2.2.1 = 0) :
    g.1 ≠ 0 := by
  intro hp; apply hg; simp [gdet, hr, hp]

/-- **Divisibility by an affine graph is the vanishing of the slice.** -/
theorem mobGraph_dvd_iff_bdSl {g : K × K × K × K} (hg : gdet g ≠ 0) (hr : g.2.2.1 = 0)
    {u v : Fin 8} (huv : u ≠ v) (Q : MvPolynomial (Fin 8) K) :
    mobGraph g u v ∣ Q ↔ bdSl u v (g.1 / g.2.2.2) (g.2.1 / g.2.2.2) Q = 0 := by
  have hs := affine_s_ne_zero hg hr
  rw [bdSl_eq_zero_iff huv, mobGraph_affine hr hs]
  have hu : IsUnit (C g.2.2.2 : MvPolynomial (Fin 8) K) := (isUnit_iff_ne_zero.mpr hs).map C
  exact hu.mul_left_dvd

theorem bdH_ne_zero {u v : Fin 8} (huv : u ≠ v) (l m : K) : bdH u v l m ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (update (0 : Fin 8 → K) v (m + 1))) h
  simp [bdH, update_of_ne huv] at this

/-- `X_v - (l X_u + m)` does not divide an irreducible full-support `P`, so the slice of `P` is
nonzero. -/
theorem bdSl_ne_zero {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) {u v : Fin 8} (huv : u ≠ v) (l m : K) : bdSl u v l m P ≠ 0 := by
  intro h0
  obtain ⟨Q, hQ⟩ := (bdSl_eq_zero_iff huv l m P).mp h0
  have hsub : (bdH u v l m).vars ⊆ {u, v} := by
    intro w hw
    unfold bdH at hw
    rcases Finset.mem_union.mp (vars_sub_subset _ hw) with h | h
    · rw [vars_X, Finset.mem_singleton] at h; simp [h]
    · rcases Finset.mem_union.mp (vars_add_subset _ _ h) with h' | h'
      · rcases Finset.mem_union.mp (vars_mul _ _ h') with h'' | h''
        · rw [vars_C] at h''; simp at h''
        · rw [vars_X, Finset.mem_singleton] at h''; simp [h'']
      · rw [vars_C] at h'; simp at h'
  rcases hirr.isUnit_or_isUnit hQ with hu | hu
  · have he := vars_eq_empty_of_isUnit hu
    have hc := eq_C_of_vars_empty he
    have h1 := bdSl_bdH huv l m
    rw [hc, bdSl, aeval_C, MvPolynomial.algebraMap_eq, C_eq_zero] at h1
    exact bdH_ne_zero huv l m (by rw [hc, h1, C_0])
  · have hQv := vars_eq_empty_of_isUnit hu
    have hall : ∀ w : Fin 8, w ∈ ({u, v} : Finset (Fin 8)) := fun w ↦ by
      have hw : w ∈ P.vars := by rw [hvars]; exact Finset.mem_univ w
      rw [hQ] at hw
      have := vars_mul _ Q hw
      rw [hQv, Finset.union_empty] at this
      exact hsub this
    have hc : (Finset.univ : Finset (Fin 8)).card ≤ ({u, v} : Finset (Fin 8)).card :=
      Finset.card_le_card fun w _ ↦ hall w
    have h2 : ({u, v} : Finset (Fin 8)).card ≤ 2 := Finset.card_le_two
    simp at hc; omega

/-! ## §3. The slice root pairs (Lemma 9.0 in polynomial form) -/

/-- `B · A|_{X_j=0} - B|_{X_j=0} · A = X_j · D_j` (`B = P|_{X₇=0}`, `A = ∂₇P`). -/
theorem splitDet_root_ident0 {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (j : Fin 8) :
    evalVarZero 7 P * evalVarZero j (pderiv 7 P) - evalVarZero j (evalVarZero 7 P) * pderiv 7 P =
      X j * splitDet P j := by
  have hA : (pderiv 7 P).degreeOf j ≤ 1 := (degreeOf_pderiv_le_self 7 j P).trans (hMA j)
  have hB : (evalVarZero 7 P).degreeOf j ≤ 1 := by
    rw [evalVarZero_eq_evalSetZero]; exact (degreeOf_evalSetZero_le _ _ _).trans (hMA j)
  have eA := eq_pderiv_mul_X_add_of_deg_le_one hA
  have eB := eq_pderiv_mul_X_add_of_deg_le_one hB
  unfold splitDet
  linear_combination (-(evalVarZero 7 P)) * eA + (pderiv 7 P) * eB

/-- `B · ∂_jA - ∂_jB · A = -D_j`. -/
theorem splitDet_root_ident1 (P : MvPolynomial (Fin 8) K) (j : Fin 8) :
    evalVarZero 7 P * pderiv j (pderiv 7 P) - pderiv j (evalVarZero 7 P) * pderiv 7 P =
      -splitDet P j := by
  unfold splitDet; ring

/-! ## §4. Tool (Ind), linear form -/

/-- Setting the coordinate `t` to the constant `c`. -/
def rrEvC (t : Fin 11) (c : K) : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
  aeval (update (X : Fin 11 → MvPolynomial (Fin 11) K) t (C c))

theorem rrEvC_of_rFree {t : Fin 11} {p : MvPolynomial (Fin 11) K} (h : RFree t p) (c : K) :
    rrEvC t c p = p := by
  have e : (rrEvC t c).comp (rrEv t) = (rrEv t : MvPolynomial (Fin 11) K →ₐ[K] _) :=
    MvPolynomial.algHom_ext fun w ↦ by
      by_cases hw : w = t
      · subst hw; simp [rrEvC, rrEv]
      · simp [rrEvC, rrEv, update_of_ne hw]
  conv_lhs => rw [← h]
  rw [← AlgHom.comp_apply, e]; exact h

theorem rrEvC_X_self (t : Fin 11) (c : K) : rrEvC t c (X t) = C c := by simp [rrEvC]

/-- The pair `(a, b)` is non-constant in the coordinate `t`: it is not parallel to one of its
specializations `t ↦ c`. -/
def RLin (t : Fin 11) (a b : MvPolynomial (Fin 11) K) : Prop :=
  ∃ c : K, a * rrEvC t c b - b * rrEvC t c a ≠ 0

/-- The linear step of tool (Ind). -/
theorem rLin_step {t : Fin 11} {a b α β : MvPolynomial (Fin 11) K} (h : RLin t a b)
    (hα : RFree t α) (hβ : RFree t β) (e : α * a + β * b = 0) : α = 0 ∧ β = 0 := by
  obtain ⟨c, hc⟩ := h
  have e' := congrArg (rrEvC t c) e
  rw [map_add, map_mul, map_mul, rrEvC_of_rFree hα, rrEvC_of_rFree hβ, map_zero] at e'
  have h1 : α * (a * rrEvC t c b - b * rrEvC t c a) = 0 := by
    linear_combination rrEvC t c b * e - b * e'
  have h2 : β * (a * rrEvC t c b - b * rrEvC t c a) = 0 := by
    linear_combination -(rrEvC t c a) * e + a * e'
  exact ⟨(mul_eq_zero.mp h1).resolve_right hc, (mul_eq_zero.mp h2).resolve_right hc⟩

/-- A Möbius member is non-constant. -/
theorem rLin_of_rMob {t : Fin 11} {a b : MvPolynomial (Fin 11) K} (h : RMob t a b) : RLin t a b := by
  obtain ⟨α, β, γ, δ, fα, fβ, fγ, fδ, hdet, rfl, rfl⟩ := h
  refine ⟨0, ?_⟩
  simp only [map_add, map_mul, rrEvC_of_rFree fα, rrEvC_of_rFree fβ, rrEvC_of_rFree fγ,
    rrEvC_of_rFree fδ, rrEvC_X_self, C_0, mul_zero, zero_add]
  have : (α * X t + β) * δ - (γ * X t + δ) * β = (α * δ - β * γ) * X t := by ring
  rw [this]
  exact mul_ne_zero hdet (X_ne_zero t)

/-- A **linear chain**: each new slot is non-constant in a coordinate absent from the earlier slots. -/
inductive RLChain (n d : Fin 8 → MvPolynomial (Fin 11) K) (V : Fin 8 → Finset (Fin 11)) :
    Finset (Fin 8) → Prop
  | nil : RLChain n d V ∅
  | cons {J : Finset (Fin 8)} (k : Fin 8) (t : Fin 11) (hk : k ∉ J) (hm : RLin t (n k) (d k))
      (hJ : ∀ j ∈ J, t ∉ V j) (h : RLChain n d V J) : RLChain n d V (insert k J)

theorem bdPolyMA_pderiv {A : MvPolynomial (Fin 8) K} (h : PolyMA A) (k : Fin 8) :
    PolyMA (pderiv k A) := fun v ↦ (degreeOf_pderiv_le_self k v A).trans (h v)

theorem bdPolyMA_evalVarZero {A : MvPolynomial (Fin 8) K} (h : PolyMA A) (k : Fin 8) :
    PolyMA (evalVarZero k A) := fun v ↦ by
  rw [evalVarZero_eq_evalSetZero]; exact (degreeOf_evalSetZero_le _ _ _).trans (h v)

/-- **Tool (Ind), linear form.** On a linear chain over `J` (other pairs masked to `(0, 1)`), a
nonzero multi-affine `G` in the slots of `J` does not vanish. -/
theorem rrHom_ne_zero {n d : Fin 8 → MvPolynomial (Fin 11) K} {V : Fin 8 → Finset (Fin 11)}
    {J : Finset (Fin 8)} (hch : RLChain n d V J) :
    (∀ j ∈ J, (n j).vars ⊆ V j ∧ (d j).vars ⊆ V j) →
    ∀ G : MvPolynomial (Fin 8) K, PolyMA G → G.vars ⊆ J → G ≠ 0 →
      homog (evalP G) (rrMaskN J n) (rrMaskD J d) ≠ 0 := by
  induction hch with
  | nil =>
    intro _ G _ hGv hG h0
    have hm : rrMaskN ∅ n = 0 := by funext j; simp [rrMaskN]
    have hm' : rrMaskD ∅ d = 1 := by funext j; simp [rrMaskD]
    rw [hm, hm', homog_evalP_zero_one] at h0
    have h0' : eval 0 G = 0 :=
      (algebraMap K (MvPolynomial (Fin 11) K)).injective (by rw [h0, map_zero])
    have hc := eq_C_of_vars_empty (Finset.subset_empty.mp hGv)
    have hc0 : G.coeff 0 = 0 := by rw [hc, eval_C] at h0'; exact h0'
    exact hG (by rw [hc, hc0, C_0])
  | @cons J k t hk hm hJ h ih =>
    intro hV G hMA hGv hG h0
    have eN : rrMaskN (insert k J) n = update (rrMaskN J n) k (n k) := by
      funext j; by_cases hj : j = k
      · subst hj; simp [rrMaskN]
      · simp [rrMaskN, hj]
    have eD : rrMaskD (insert k J) d = update (rrMaskD J d) k (d k) := by
      funext j; by_cases hj : j = k
      · subst hj; simp [rrMaskD]
      · simp [rrMaskD, hj]
    have eN0 : update (rrMaskN J n) k 0 = rrMaskN J n := by
      rw [update_eq_self_iff]; simp [rrMaskN, hk]
    have eD0 : update (rrMaskD J d) k 1 = rrMaskD J d := by
      rw [update_eq_self_iff]; simp [rrMaskD, hk]
    rw [eN, eD, homog_slot (hMA k), eN0, eD0] at h0
    have hfN : ∀ j, RFree t (rrMaskN J n j) := fun j ↦ by
      unfold rrMaskN; split_ifs with hj
      · exact rFree_of_vars (hV j (Finset.mem_insert_of_mem hj)).1 (hJ j hj)
      · exact rFree_zero t
    have hfD : ∀ j, RFree t (rrMaskD J d j) := fun j ↦ by
      unfold rrMaskD; split_ifs with hj
      · exact rFree_of_vars (hV j (Finset.mem_insert_of_mem hj)).2 (hJ j hj)
      · exact rFree_one t
    obtain ⟨c1, c0⟩ := rLin_step hm (α := homog (evalP (pderiv k G)) (rrMaskN J n) (rrMaskD J d))
      (β := homog (evalP (evalVarZero k G)) (rrMaskN J n) (rrMaskD J d))
      (rFree_homog _ hfN hfD) (rFree_homog _ hfN hfD) (by linear_combination h0)
    have hV' : ∀ j ∈ J, (n j).vars ⊆ V j ∧ (d j).vars ⊆ V j :=
      fun j hj ↦ hV j (Finset.mem_insert_of_mem hj)
    have hsub1 : (pderiv k G).vars ⊆ J := fun v hv ↦ by
      have h1 := hGv (vars_pderiv_subset k G hv)
      rcases Finset.mem_insert.mp h1 with h2 | h2
      · subst h2; exact absurd hv (notMem_vars_pderiv_of_deg_le_one (hMA v))
      · exact h2
    have hsub0 : (evalVarZero k G).vars ⊆ J := fun v hv ↦ by
      have h1 := hGv (vars_evalVarZero_subset k G hv)
      rcases Finset.mem_insert.mp h1 with h2 | h2
      · subst h2; exact absurd hv (notMem_vars_evalVarZero v G)
      · exact h2
    have f1 : pderiv k G = 0 := by
      by_contra hc; exact ih hV' _ (bdPolyMA_pderiv hMA k) hsub1 hc c1
    have f0 : evalVarZero k G = 0 := by
      by_contra hc; exact ih hV' _ (bdPolyMA_evalVarZero hMA k) hsub0 hc c0
    exact hG (by rw [eq_pderiv_mul_X_add_of_deg_le_one (hMA k), f1, f0]; ring)

/-! ## §5. Tool (Irr) -/

/-- **Tool (Irr).** An irreducible full-support `P` does not vanish on `X_s = n/d` (read
homogeneously: `n ∂_sP + d P|_{X_s=0}`) for a nonzero pair `(n, d)` free of `X_s` and `X₇`. -/
theorem irr_root_ne {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ) (hMA : PolyMA P) {s : Fin 8} (hs : s ≠ 7)
    {n d : MvPolynomial (Fin 8) K} (hnd : ¬(n = 0 ∧ d = 0)) (hns : s ∉ n.vars) (hds : s ∉ d.vars)
    (hn7 : (7 : Fin 8) ∉ n.vars) (hd7 : (7 : Fin 8) ∉ d.vars) :
    n * pderiv s P + d * evalVarZero s P ≠ 0 := by
  intro hE
  have eP := eq_pderiv_mul_X_add_of_deg_le_one (hMA s)
  have hP1 : pderiv s P ≠ 0 := by
    intro h0
    have hsP : s ∈ P.vars := by rw [hvars]; exact Finset.mem_univ s
    rw [eP, h0, zero_mul, zero_add] at hsP
    exact notMem_vars_evalVarZero s P hsP
  by_cases hd : d = 0
  · have hn : n ≠ 0 := fun h ↦ hnd ⟨h, hd⟩
    rw [hd, zero_mul, add_zero] at hE
    exact hP1 ((mul_eq_zero.mp hE).resolve_left hn)
  · have key : d * P = (d * X s - n) * pderiv s P := by
      conv_lhs => rw [eP]
      linear_combination hE
    have hdvd : P ∣ (d * X s - n) * pderiv s P := ⟨d, by rw [← key]; ring⟩
    rcases hirr.prime.dvd_or_dvd hdvd with h1 | h1
    · have hne : d * X s - n ≠ 0 := by
        intro h0
        have := congrArg (pderiv s) h0
        rw [map_sub, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hds,
          pderiv_eq_zero_of_notMem_vars hns] at this
        simp at this; exact hd this
      have hv := FaceLemmaAux.vars_subset_of_dvd hne h1
      have h7 : (7 : Fin 8) ∈ P.vars := by rw [hvars]; exact Finset.mem_univ 7
      have h7' := hv h7
      rcases Finset.mem_union.mp (vars_sub_subset _ h7') with h | h
      · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
        · exact hd7 h'
        · rw [vars_X, Finset.mem_singleton] at h'; exact hs h'.symm
      · exact hn7 h
    · exact FaceLemmaAux.not_dvd_pderiv_self hP1 h1

/-! ## §6. Chain members from substitutions -/

theorem rFree_aeval {σ : Fin 8 → MvPolynomial (Fin 11) K} {s : Fin 8} {c : Fin 11}
    (hσ : ∀ k, k ≠ s → RFree c (σ k)) {Q : MvPolynomial (Fin 8) K} (hQ : s ∉ Q.vars) :
    RFree c (aeval σ Q) := by
  unfold RFree
  rw [← AlgHom.comp_apply, comp_aeval]
  exact aeval_congr_vars fun k hk ↦ hσ k (fun e ↦ hQ (e ▸ hk))

/-- A pair `(-σ N, σ D)` is a Möbius function of the coordinate `c = σ s` when the other slots
are free of `c` and `σ` does not kill the Wronskian. -/
theorem rMob_aeval {σ : Fin 8 → MvPolynomial (Fin 11) K} {s : Fin 8} {c : Fin 11}
    (hσs : σ s = X c) (hσ : ∀ k, k ≠ s → RFree c (σ k)) {N D : MvPolynomial (Fin 8) K}
    (hN : N.degreeOf s ≤ 1) (hD : D.degreeOf s ≤ 1) (hW : aeval σ (w2Wr s N D) ≠ 0) :
    RMob c (-aeval σ N) (aeval σ D) := by
  have eN := eq_pderiv_mul_X_add_of_deg_le_one hN
  have eD := eq_pderiv_mul_X_add_of_deg_le_one hD
  have f1 := notMem_vars_pderiv_of_deg_le_one hN
  have f2 := notMem_vars_evalVarZero s N
  have f3 := notMem_vars_pderiv_of_deg_le_one hD
  have f4 := notMem_vars_evalVarZero s D
  refine ⟨-aeval σ (pderiv s N), -aeval σ (evalVarZero s N), aeval σ (pderiv s D),
    aeval σ (evalVarZero s D), (rFree_aeval hσ f1).neg, (rFree_aeval hσ f2).neg,
    rFree_aeval hσ f3, rFree_aeval hσ f4, ?_, ?_, ?_⟩
  · have hW' : w2Wr s N D = evalVarZero s N * pderiv s D - evalVarZero s D * pderiv s N := by
      unfold w2Wr; linear_combination pderiv s D * eN - pderiv s N * eD
    rw [hW', map_sub, map_mul, map_mul] at hW
    intro h; apply hW; linear_combination h
  · conv_lhs => rw [eN]
    rw [map_add, map_mul, aeval_X, hσs]; ring
  · conv_lhs => rw [eD]
    rw [map_add, map_mul, aeval_X, hσs]

/-- `homog` of a multi-affine `G` at denominators `1` is the substitution `aeval n G`. -/
theorem homog_one_eq_aeval {A : Type*} [CommRing A] [Algebra K A] [Infinite K]
    {G : MvPolynomial (Fin 8) K} (hMA : PolyMA G) (f : Fin 8 → A) :
    homog (evalP G) f 1 = aeval f G := by
  have hQ := multiAffine_evalP hMA
  have hP_eq : homog (A := MvPolynomial (Fin 8) K) (evalP G)
      (X : Fin 8 → MvPolynomial (Fin 8) K) (fun _ ↦ 1) = G := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [eval_homog]
    have hx : (fun j ↦ MvPolynomial.eval x (X j : MvPolynomial (Fin 8) K)) = x := by funext j; simp
    have h1 : (fun j ↦ MvPolynomial.eval x ((fun _ : Fin 8 ↦ (1 : MvPolynomial (Fin 8) K)) j)) =
        1 := by funext j; simp
    rw [hx, h1, homog_one hQ]; rfl
  conv_rhs => rw [← hP_eq]
  simp only [homog, map_sum, map_mul, map_prod, map_sub, aeval_X, map_one, Pi.one_apply,
    MvPolynomial.algebraMap_eq, aeval_C]

/-- A slot not involved in `G` contributes its denominator. -/
theorem homog_free_slot {A : Type*} [CommRing A] [Algebra K A] {G : MvPolynomial (Fin 8) K}
    {k : Fin 8} (hk : k ∉ G.vars) (n d : Fin 8 → A) :
    homog (evalP G) n d = d k * homog (evalP G) (update n k 0) (update d k 1) := by
  have hdeg : G.degreeOf k ≤ 1 := by
    rw [show G.degreeOf k = 0 from by
      by_contra h; exact hk (mem_vars_iff_degreeOf_ne_zero.mpr h)]; omega
  have e := homog_slot hdeg n d (n k) (d k)
  rw [update_eq_self, update_eq_self, pderiv_eq_zero_of_notMem_vars hk, homog_evalP_zero,
    mul_zero, zero_add] at e
  have e2 : evalVarZero k G = G := by
    have e' : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) k 0) G = aeval X G :=
      aeval_congr_vars fun w hw ↦ update_of_ne (fun (e : w = k) ↦ hk (e ▸ hw)) _ _
    rw [evalVarZero, e', aeval_X_left_apply]
  rw [e2] at e; exact e

/-- Replacing a pair by a parallel one in a linear relation. -/
theorem par_lin {R : Type*} [CommRing R] [IsDomain R] {N D n d x y : R}
    (hN : ¬(N = 0 ∧ D = 0)) (hpar : N * d = n * D) (h : N * x + D * y = 0) : n * x + d * y = 0 := by
  by_cases hN0 : N = 0
  · have hD : D ≠ 0 := fun e ↦ hN ⟨hN0, e⟩
    rw [hN0, zero_mul] at hpar
    have hn : n = 0 := (mul_eq_zero.mp hpar.symm).resolve_right hD
    rw [hN0, zero_mul, zero_add] at h
    have hy : y = 0 := (mul_eq_zero.mp h).resolve_left hD
    rw [hn, hy]; ring
  · have e : N * (n * x + d * y) = 0 := by linear_combination n * h + y * hpar
    exact (mul_eq_zero.mp e).resolve_left hN0

end

end IntegrableSystems.CubeType.O2DirectPhase3
