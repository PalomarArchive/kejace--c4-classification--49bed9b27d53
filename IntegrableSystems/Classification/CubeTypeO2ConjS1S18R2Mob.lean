module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18R2Second
public import IntegrableSystems.Classification.CubeTypeO2ConjS1ZupNFUp
public import IntegrableSystems.Classification.CubeTypeO2ConjS1ZupNFUp2

/-!
# S1.8, Möbius exit, case (L), `K′ = 0`: the support `c = ψ′(a₁)e₂` (lane L32; Proposition 86.8)

`docs/conjectures/o2-jet-tower.md` Proposition 86.8 (proof for `K′ = 0`); tickets
`docs/formalization/o2-conjS-S18-tickets.md` §4 (86m).

With a Möbius exit, `g′ ≡ 0`, `K′ = 0` and a lower rule of type (L), `λ_a(Δ′)·(X₇ − p₁X₃ − c·Δ)`, the second
pair (upper 3-jet `(X₇ − p₂X₃)·𝒜 + U₃` of `UpNF2m`) holds at every point (`relM_eq_zero`). On the slice
`Δ^j = 0` of an upper cube `j` the upper value `U₃(u_j)` is zero, so `𝒜(u_j)·[U₃(u_i) − p₂(X₃^i − X₃^j)𝒜(u_i)] = 0`:
an equation linear in the unknown upper data `(J, K̇)`. Six such equations (slices of the cubes `1` and `2`)
eliminate `(J, K̇)` and leave `μ₄p₂c₃² = 0` resp. `μ₆p₂c₁² = 0` (`supp2_of_relM`; certificates found with `sympy`,
`scripts/cas/o2-conjS1/s18/` is not needed: the six identities are checked by `ring` below). Hence `c = p₁e₂`
(the paper's `τ_l` argument, without part I).

* **`prop86_8Supp_of`**: `UpNF2m → Prop86_8Supp`.
* Unconditional (char 0, with `upNF`, `upNF2c`, `upNF2m`): `prop86_5Kp`, `prop86_5C0`, `prop86_5c`, `prop86_8Kp`,
  `prop86_8Supp`, `prop86_8R`, `prop87_2S1`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower
open O2Thm5Segre O2Thm12Pair
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

/-- The value at `X₇ = 0` of the Möbius upper 3-jet `(X₇ − p₂X₃)·𝒜 + U₃` at a vertex vector. -/
def u0MV (μ : Fin 4 → K) (p₁ p₂ : K) (J Kd : Fin 2 → Fin 2 → K) (v : Fin 8 → K) : K :=
  -(p₂ * v 3) * s18aV μ p₁ J v + s18u3V p₁ p₂ μ J Kd v

/-- The cleared second pair (Möbius exit) of upper faces `i`, `j` with the lower tops `tauL p₁ c`. -/
def relM (μ : Fin 4 → K) (p₁ p₂ : K) (J Kd : Fin 2 → Fin 2 → K) (c : Fin 2 → K)
    (z : Fin 11 → K) (i j : Fin 4) : K :=
  u0MV μ p₁ p₂ J Kd (t48upv z (tauL p₁ c z) i) * s18aV μ p₁ J (t48upv z (tauL p₁ c z) j) -
    u0MV μ p₁ p₂ J Kd (t48upv z (tauL p₁ c z) j) * s18aV μ p₁ J (t48upv z (tauL p₁ c z) i)

private theorem hτ_of_shapeM {l : Fin 4 → K} {p : K} {c : Fin 2 → K} {κ : Fin 2 → Fin 2 → K}
    (hshape : bRule l ![0, p, 0] κ = lamF l * (X 7 - C p * X 3 - linD c)) (z : Fin 11 → K)
    (ℓ : Fin 4) :
    t48SV l ![0, p, 0] κ (lowerVecVal z 0 ℓ) = tauL p c z ℓ * t48linV l (lowerVecVal z 0 ℓ) := by
  have h := congrArg (evalP · (lowerVecVal z 0 ℓ)) hshape
  rw [t48evalP_bRule] at h
  have h7 : lowerVecVal z 0 ℓ 7 = 0 := by fin_cases ℓ <;> rfl
  rw [h7, zero_mul, zero_sub] at h
  simp only [evalP, map_mul, map_sub, map_add, eval_X, eval_C, lamF, linD, h7] at h
  simp only [tauL, t48linV]
  linear_combination -h

/-- The second pair (Möbius exit) at a point with nonzero lower slopes. -/
theorem relM_eq_zero_of_lin {l μ : Fin 4 → K} {p₁ p₂ : K} {c : Fin 2 → K}
    {κ J Kd : Fin 2 → Fin 2 → K}
    (hshape : bRule l ![0, p₁, 0] κ = lamF l * (X 7 - C p₁ * X 3 - linD c))
    (h : PairConsAll (bRule l ![0, p₁, 0] κ)
      ((X 7 - C p₂ * X 3) * aForm μ p₁ J + u3Form p₁ p₂ μ J Kd)) (z : Fin 11 → K)
    (hlin : ∀ ℓ, t48linV l (lowerVecVal z 0 ℓ) ≠ 0) (i j : Fin 4) :
    relM μ p₁ p₂ J Kd c z i j = 0 := by
  have hlow : ∀ i k, lowA (evalP (bRule l ![0, p₁, 0] κ)) z (upLow i k) ≠ 0 :=
    fun i k ↦ by rw [t48lowA_bRule]; exact hlin _
  have key := t48pairRelGen (multiAffine_bRule _ _ _) (s18multiAffine_u3 μ p₁ p₂ J Kd) h z i j
    (hlow i) (hlow j)
  have hτ := hτ_of_shapeM hshape z
  have ev : ∀ (v : Fin 8 → K) (t : K),
      evalP ((X 7 - C p₂ * X 3) * aForm μ p₁ J + u3Form p₁ p₂ μ J Kd) (update v 7 t) =
        t * s18aV μ p₁ J v + u0MV μ p₁ p₂ J Kd v := fun v t ↦ by
    have e1 := s18evalP_aForm μ p₁ J (update v 7 t)
    have e2 := s18evalP_u3Form μ p₁ p₂ J Kd (update v 7 t)
    simp only [evalP] at e1 e2 ⊢
    rw [map_add, map_mul, map_sub, map_mul, eval_X, eval_X, eval_C, e1, e2]
    simp [u0MV, s18aV, s18bilV, t48linV, s18u3V, update]
    ring
  simp only [t48upVec_eq z (tauL p₁ c z) hlin hτ, ev] at key
  simp only [relM]
  linear_combination key

/-- **The second pair (Möbius exit) for a lower rule of type (L) holds at every point**. -/
theorem relM_eq_zero [Infinite K] {l μ : Fin 4 → K} {p₁ p₂ : K} {c : Fin 2 → K}
    {κ J Kd : Fin 2 → Fin 2 → K} (hl : l 2 ≠ 0 ∨ l 3 ≠ 0)
    (hshape : bRule l ![0, p₁, 0] κ = lamF l * (X 7 - C p₁ * X 3 - linD c))
    (h : PairConsAll (bRule l ![0, p₁, 0] κ)
      ((X 7 - C p₂ * X 3) * aForm μ p₁ J + u3Form p₁ p₂ μ J Kd)) (z : Fin 11 → K)
    (i j : Fin 4) : relM μ p₁ p₂ J Kd c z i j = 0 := by
  classical
  set τP : Fin 4 → MvPolynomial (Fin 11) K := tauL (C p₁) (C ∘ c) X
  set aP := fun k ↦ s18aV (C ∘ μ) (C p₁) (fun a b ↦ C (J a b)) (t48upv X τP k)
  set uP := fun k ↦ -(C p₂ * t48upv X τP k 3) * aP k +
    s18u3V (C p₁) (C p₂) (C ∘ μ) (fun a b ↦ C (J a b)) (fun a b ↦ C (Kd a b)) (t48upv X τP k)
  set G : MvPolynomial (Fin 11) K := uP i * aP j - uP j * aP i
  have evτ : ∀ w : Fin 11 → K, (MvPolynomial.eval w) ∘ τP = tauL p₁ c w := fun w ↦ by
    funext ℓ; fin_cases ℓ <;> simp [τP, tauL, lowerVecVal]
  have evu : ∀ (w : Fin 11 → K) (k : Fin 4),
      (MvPolynomial.eval w) ∘ t48upv X τP k = t48upv w (tauL p₁ c w) k := fun w k ↦ by
    rw [← evτ w]; funext q; fin_cases k <;> fin_cases q <;> simp [t48upv, t48wv]
  have eA : ∀ w k, MvPolynomial.eval w (aP k) = s18aV μ p₁ J (t48upv w (tauL p₁ c w) k) :=
    fun w k ↦ by
      rw [← evu w k]; simp [aP, s18aV, s18bilV, t48linV]
  have eU : ∀ w k, MvPolynomial.eval w (uP k) = u0MV μ p₁ p₂ J Kd (t48upv w (tauL p₁ c w) k) :=
    fun w k ↦ by
      have e3 : MvPolynomial.eval w (t48upv X τP k 3) = t48upv w (tauL p₁ c w) k 3 := by
        rw [← evu w k]; rfl
      simp only [uP, map_add, map_neg, map_mul, eval_C, eA, e3, u0MV]
      congr 1
      rw [← evu w k]; simp [s18u3V, s18bilV]
  have evG : ∀ w : Fin 11 → K, MvPolynomial.eval w G = relM μ p₁ p₂ J Kd c w i j := fun w ↦ by
    simp only [G, map_sub, map_mul, eA, eU, relM]
  set g : MvPolynomial (Fin 11) K := ∏ ℓ, t48linV (C ∘ l) (lowerVecVal X 0 ℓ)
  have evg : ∀ w : Fin 11 → K, MvPolynomial.eval w g = ∏ ℓ, t48linV l (lowerVecVal w 0 ℓ) :=
    fun w ↦ by
      simp only [g, map_prod]
      refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
      fin_cases ℓ <;> simp [t48linV, lowerVecVal]
  have hg : g ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun ℓ _ h0 ↦ ?_
    rcases hl with h2 | h3
    · have := congrArg (MvPolynomial.eval (Pi.single ((![5, 5, 6, 8] : Fin 4 → Fin 11) ℓ) (1 : K))) h0
      fin_cases ℓ <;> simp [t48linV, lowerVecVal, Pi.single_apply] at this <;> exact h2 this
    · have := congrArg (MvPolynomial.eval (Pi.single ((![6, 7, 7, 9] : Fin 4 → Fin 11) ℓ) (1 : K))) h0
      fin_cases ℓ <;> simp [t48linV, lowerVecVal, Pi.single_apply] at this <;> exact h3 this
  have hG : G = 0 := eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun w hw ↦ by
    rw [evG]
    rw [evg, Finset.prod_ne_zero_iff] at hw
    exact relM_eq_zero_of_lin hshape h w (fun ℓ ↦ hw ℓ (Finset.mem_univ _)) i j
  rw [← evG, hG, map_zero]

/-! ## Slices of the Möbius second pair -/

section WitnessM

variable (μ : Fin 4 → K) (p₁ p₂ : K) (J Kd : Fin 2 → Fin 2 → K) (c : Fin 2 → K)

theorem relM_wa (h0 : μ 0 = 0) (h1 : μ 1 = 0) :
    relM μ p₁ p₂ J Kd c ![0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0] 0 1 =
      (-(μ 2) * (p₁ - c 0 - c 1) ^ 2) * (-(Kd 0 0 * (p₁ - c 0 - c 1) ^ 2) -
        J 0 0 * p₂ * (p₁ - c 0 - c 1) - μ 2 * p₂ * (p₁ - c 0 - c 1) ^ 2) := by
  simp [relM, u0MV, s18u3V, s18aV, s18bilV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow,
    h0, h1]; ring

theorem relM_wb (h0 : μ 0 = 0) (h1 : μ 1 = 0) :
    relM μ p₁ p₂ J Kd c ![0, 0, 0, 0, 2, 1, 0, 0, 1, 1, 0] 0 1 =
      (-4 * μ 2 * (p₁ - c 0 - c 1) ^ 2) * (-2 * J 0 0 * p₂ * (p₁ - c 0 - c 1) -
        4 * Kd 0 0 * (p₁ - c 0 - c 1) ^ 2 - 4 * μ 2 * p₂ * (p₁ - c 0 - c 1) ^ 2) := by
  simp [relM, u0MV, s18u3V, s18aV, s18bilV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow,
    h0, h1]; ring

theorem relM_wc (h0 : μ 0 = 0) (h1 : μ 1 = 0) :
    relM μ p₁ p₂ J Kd c ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0] 0 2 =
      (-(μ 2) * (p₁ - c 0 - c 1) ^ 2) * (-(Kd 0 0 * (p₁ - c 0 - c 1) ^ 2)) := by
  simp [relM, u0MV, s18u3V, s18aV, s18bilV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow,
    h0, h1]; ring

theorem relM_wd (h0 : μ 0 = 0) (h1 : μ 1 = 0) :
    relM μ p₁ p₂ J Kd c ![0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0] 3 1 =
      (c 0 ^ 2 * (μ 2 + μ 3)) * (c 0 * (p₂ * (J 1 0 + J 1 1) + c 0 * (Kd 1 0 + Kd 1 1) +
        c 0 * p₂ * (μ 2 + μ 3))) := by
  simp [relM, u0MV, s18u3V, s18aV, s18bilV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow,
    h0, h1]; ring

theorem relM_we (h0 : μ 0 = 0) (h1 : μ 1 = 0) :
    relM μ p₁ p₂ J Kd c ![0, 2, 0, 0, 0, 1, 0, 0, 1, 1, 0] 3 1 =
      (4 * c 0 ^ 2 * (μ 2 + μ 3)) * (2 * c 0 * (p₂ * (J 1 0 + J 1 1) + 2 * c 0 * (Kd 1 0 + Kd 1 1) +
        2 * c 0 * p₂ * (μ 2 + μ 3))) := by
  simp [relM, u0MV, s18u3V, s18aV, s18bilV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow,
    h0, h1]; ring

theorem relM_wf (h0 : μ 0 = 0) (h1 : μ 1 = 0) :
    relM μ p₁ p₂ J Kd c ![0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 2 =
      (c 0 ^ 2 * (μ 2 + μ 3)) * (c 0 ^ 2 * (Kd 1 0 + Kd 1 1)) := by
  simp [relM, u0MV, s18u3V, s18aV, s18bilV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow,
    h0, h1]; ring

end WitnessM

/-- **The support of a type-(L) rule with `K′ = 0` (Möbius exit)**: `c = p₁e₂`, i.e. `c₀ = 0`, `c₁ = p₁`
(pair level; `μ` without level-one part, `μ₄ ≠ 0`, `μ₆ ≠ 0`, `p₂ ≠ 0`). -/
theorem supp2_of_relM [CharZero K] {μ : Fin 4 → K} {p₁ p₂ : K} {J Kd : Fin 2 → Fin 2 → K} {c : Fin 2 → K}
    (hrel : ∀ z i j, relM μ p₁ p₂ J Kd c z i j = 0) (h0 : μ 0 = 0) (h1 : μ 1 = 0)
    (h2 : μ 2 ≠ 0) (h6 : μ 2 + μ 3 ≠ 0) (hp : p₂ ≠ 0) : c 0 = 0 ∧ c 1 = p₁ := by
  by_cases h3 : p₁ - c 0 - c 1 = 0
  · by_cases hc0 : c 0 = 0
    · exact ⟨hc0, by linear_combination -h3 - hc0⟩
    · exfalso
      have hA : c 0 ^ 2 * (μ 2 + μ 3) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc0) h6
      have hA4 : 4 * c 0 ^ 2 * (μ 2 + μ 3) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num : (4 : K) ≠ 0) (pow_ne_zero 2 hc0)) h6
      have ed := (mul_eq_zero.mp ((relM_wd μ p₁ p₂ J Kd c h0 h1).symm.trans
        (hrel _ 3 1))).resolve_left hA
      have ee := (mul_eq_zero.mp ((relM_we μ p₁ p₂ J Kd c h0 h1).symm.trans
        (hrel _ 3 1))).resolve_left hA4
      have ef := (mul_eq_zero.mp ((relM_wf μ p₁ p₂ J Kd c h0 h1).symm.trans
        (hrel _ 3 2))).resolve_left hA
      have : 2 * (c 0 ^ 2 * p₂ * (μ 2 + μ 3)) = 0 := by linear_combination -2 * ed + ee - 2 * ef
      exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hc0) hp) h6) this
  · exfalso
    have hA : -(μ 2) * (p₁ - c 0 - c 1) ^ 2 ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr h2) (pow_ne_zero 2 h3)
    have hA4 : -4 * μ 2 * (p₁ - c 0 - c 1) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by norm_num : (4 : K) ≠ 0)) h2) (pow_ne_zero 2 h3)
    have ea := (mul_eq_zero.mp ((relM_wa μ p₁ p₂ J Kd c h0 h1).symm.trans
      (hrel _ 0 1))).resolve_left hA
    have eb := (mul_eq_zero.mp ((relM_wb μ p₁ p₂ J Kd c h0 h1).symm.trans
      (hrel _ 0 1))).resolve_left hA4
    have ec := (mul_eq_zero.mp ((relM_wc μ p₁ p₂ J Kd c h0 h1).symm.trans
      (hrel _ 0 2))).resolve_left hA
    have : 2 * (μ 2 * p₂ * (p₁ - c 0 - c 1) ^ 2) = 0 := by linear_combination 2 * ea - eb + 2 * ec
    exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero h2 hp) (pow_ne_zero 2 h3)) this

/-- **Proposition 86.8, the support** (Möbius exit, `g′ ≡ 0`, `∅`/`{5}`, case (L), `K′ = 0`):
`ℓ_a = X₇ − ψ′(a₁)X₂`, from `UpNF2m`. -/
theorem prop86_8Supp_of [CharZero K] (hup2 : UpNF2m (K := K)) : Prop86_8Supp (K := K) := by
  intro R E m S hmob hG h4 h6 hL hKp
  have : Infinite K := infinite_of_charZero'
  have hm := S.psi.1
  obtain ⟨w, hw, hwM, -⟩ := lemma65_1b R E m S
  have hw4 : E.lam 4 = nPoly m * w 4 := hw 4 (by decide)
  have hw5 : E.lam 5 = nPoly m * w 5 := hw 5 (by decide)
  have hv4 : (2 : Fin 3) ∉ (w 4).vars := fun h ↦ by
    have := ((hwM hmob).2 4 (by decide)).1 h; simp at this
  have hv5 : (2 : Fin 3) ∉ (w 5).vars := fun h ↦ by
    have := ((hwM hmob).2 5 (by decide)).1 h; simp at this
  have hw40 : w 4 ≠ 0 := fun h ↦ h4 (by rw [hw4, h, mul_zero])
  have hw450 : w 4 + w 5 ≠ 0 := fun h ↦ h6 (by
    have := E.lam_sum_two S.eD S.ord.1
    linear_combination this - hw4 - hw5 - nPoly m * h)
  have hv45 : (2 : Fin 3) ∉ (w 4 + w 5).vars := fun h ↦ by
    rcases Finset.mem_union.mp (vars_add_subset _ _ h) with h' | h'
    · exact hv4 h'
    · exact hv5 h'
  have hshapeG := typeL_shape_generic lowNF S hL
  obtain ⟨gK, hgK, hgKa⟩ := hKp
  have hG' := generic3_and (generic3_and (generic3_lin_ne m hm 1) (generic3_lin_ne m hm 2))
    (generic3_and (generic3_and (secondPairBridgeAll R E m S ⟨gK, hgK, hgKa⟩) hshapeG)
      (generic3_and (generic_lamAt_two S) (generic3_and (generic3_up_ne hv4 hw40 m)
        (generic3_and (generic3_up_ne hv45 hw450 m) ⟨gK, hgK, hgKa⟩))))
  refine generic3_imp (fun a ⟨⟨h1, h2⟩, ⟨hbr, hsh⟩, hl2, hw4a, hw45a, hk0⟩ ↦ ?_) hG'
  obtain ⟨J, Kd, h3⟩ := hup2 R E m S hmob ⟨gK, hgK, hgKa⟩ (upPt3 m a)
    (by simpa [upPt3] using h1) (by simpa [upPt3] using h2) (by simp [upPt3])
    (by simpa [upPt3] using hk0)
  have h3' : jet R (upPt3 m a) (psiV m (a 2)) 3 =
      (X 7 - C (dpsi m (a 2)) * X 3) * aForm (E.muAt (upPt3 m a)) (dpsi m (a 1)) J +
        u3Form (dpsi m (a 1)) (dpsi m (a 2)) (E.muAt (upPt3 m a)) J Kd := by
    simpa [upPt3] using h3
  obtain ⟨κ, hκ⟩ := lowNF R E m S a h1
  obtain ⟨c, hc⟩ := hsh
  have hshape := hκ.symm.trans hc
  have hpc : PairConsAll (bRule (E.lamAt a) ![0, dpsi m (a 1), 0] κ)
      ((X 7 - C (dpsi m (a 2)) * X 3) * aForm (E.muAt (upPt3 m a)) (dpsi m (a 1)) J +
        u3Form (dpsi m (a 1)) (dpsi m (a 2)) (E.muAt (upPt3 m a)) J Kd) := by
    rw [← hκ, ← h3']; exact hbr
  have hrel := relM_eq_zero hl2 hshape hpc
  set μ := E.muAt (upPt3 m a)
  have hED := eD_up_ne S.psi a h2
  have mu0 : μ 0 = 0 := by simp [μ, ExitData.muAt, hG.1]
  have mu1 : μ 1 = 0 := by simp [μ, ExitData.muAt, hG.2]
  have mu2 : μ 2 = eval (upPt3 m a) E.eD * ((m 0 + m 1 * a 1) * eval (upPt3 m a) (w 4)) :=
    muAt_up (i := 2) rfl hw4 hv4 a
  have mu3 : μ 3 = eval (upPt3 m a) E.eD * ((m 0 + m 1 * a 1) * eval (upPt3 m a) (w 5)) :=
    muAt_up (i := 3) rfl hw5 hv5 a
  have hμ2 : μ 2 ≠ 0 := by rw [mu2]; exact mul_ne_zero hED (mul_ne_zero h1 hw4a)
  have hμ6 : μ 2 + μ 3 ≠ 0 := by
    rw [mu2, mu3, show ∀ x y z u : K, x * (y * z) + x * (y * u) = x * (y * (z + u)) by
      intros; ring, ← map_add]
    exact mul_ne_zero hED (mul_ne_zero h1 hw45a)
  obtain ⟨hc0, hc1⟩ := supp2_of_relM hrel mu0 mu1 hμ2 hμ6 (dpsi_ne_zero_of_mobDet hmob h2)
  rw [hc]
  congr 1
  simp only [linD, hc0, hc1, map_zero, zero_mul, zero_add]
  ring

/-! ## The named steps, unconditionally (normal forms `upNF`, `upNF2c`, `upNF2m` of lane L36) -/

/-- **Proposition 86.5, first pair** (characteristic zero). -/
theorem prop86_5Kp [CharZero K] : Prop86_5Kp (K := K) := prop86_5Kp_of upNF

/-- **Proposition 86.5, second pair** (characteristic zero). -/
theorem prop86_5C0 [CharZero K] : Prop86_5C0 (K := K) := prop86_5C0_of upNF2c

/-- **O2F-86f. Proposition 86.5 / Theorems 65.5, 65.7, case (L)** (characteristic zero). -/
theorem prop86_5c [CharZero K] : Prop86_5c (K := K) := prop86_5c_of_upNF upNF upNF2c

/-- **Proposition 86.8, `K′ = 0`** (characteristic zero). -/
theorem prop86_8Kp [CharZero K] : Prop86_8Kp (K := K) := prop86_8Kp_of upNF

/-- **Proposition 86.8, the support** (characteristic zero). -/
theorem prop86_8Supp [CharZero K] : Prop86_8Supp (K := K) := prop86_8Supp_of upNF2m

/-- **O2F-86m. Proposition 86.8** (characteristic zero). -/
theorem prop86_8R [CharZero K] : Prop86_8R (K := K) := prop86_8R_of prop86_8Kp prop86_8Supp

/-- **Proposition 87.2, Step 1** (characteristic zero). -/
theorem prop87_2S1 [CharZero K] : Prop87_2S1 (K := K) := prop87_2S1_of upNF

end

end IntegrableSystems.CubeType.O2ConjS1
