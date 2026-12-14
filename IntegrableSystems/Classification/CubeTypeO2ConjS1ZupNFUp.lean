module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1ZupNFLow
public import IntegrableSystems.Classification.CubeTypeO2ConjS1ZupNFLam

/-!
# S1.8: the upper normal form at `Z_up = {1, …, 6}` (O2F-83e, Lemma 59.1 (2))

Ticket `docs/formalization/o2-conjS-S18-tickets.md` §2 (83e). Jet tower
`docs/conjectures/o2-jet-tower.md` Lemma 59.1 (2), Lemma 65.1.

Let `b ∈ Ψ` (`b₂ = ψ(b₀)`) and `T = ψ(b₁)`, so that `P = (b₀; b₁³; b₂³; T)` is a level point on the
exit (`lin(b, T) = 0`) where all `λ_v(b) = N(b₀, b₂)·w_v(b)` vanish (Lemma 65.1 (2)).

* `psiPt_lam`, `psiPt_dlam`, `psiPt_lin`, `psiPt_dlin`: the values at `P` of `λ_v`, `∇λ_v`
  (`= (−ψ′(b₀), 0, 1)·∂₂λ_v(b)`), `lin` and `∇lin` (`= eD(b)·(0, −ψ′(b₁), 0, 1)`).
* **`third_level_sum`**: the second level derivatives of `lgrad R v = lin·λ_v` at a level point
  where `lin` and `λ_v` vanish: `Σ_{u ∈ fibre j, w ∈ fibre k} ∂_u∂_w∂_vR(P) =
  ∂_k lin·∂_jλ_v + ∂_j lin·∂_kλ_v`.
* **`psiPt_third`**: at `P` this is `μ_v·(ℓ̂_k n̂_j + ℓ̂_j n̂_k)`, `μ_v = eD(b)·∂₂λ_v(b)`,
  `ℓ̂ = (0, −ψ′(b₁), 0, 1)`, `n̂ = (−ψ′(b₀), 0, 1, 0)`.
* `pderiv_homogeneousComponent`: `∂ᵢ` lowers the homogeneous components by one.
* **`upNF`** (O2F-83e): `UpNF`. The 2-jet is `bRule 0 _ κ′ = bil κ′` (`lowNF` with `λ(b) = 0`); the
  `X₇`-slope of the 3-jet is the 2-jet of `∂₇R`, whose Hessian rows are `μ_v·(−ψ′(b₀), 0, 1)` by
  `psiPt_third` (`k = y`); `core_quadratic` (O2F-70) with an added `X₇`-column `μ` gives
  `aForm (muAt b) (ψ′(b₀)) J`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

local notation "R3" => MvPolynomial (Fin 3) K

/-- `∂ᵢ` maps the homogeneous component of degree `n + 1` to that of degree `n`. -/
theorem pderiv_homogeneousComponent {σ : Type*} [DecidableEq σ] (i : σ) (n : ℕ)
    (f : MvPolynomial σ K) :
    pderiv i (homogeneousComponent (n + 1) f) = homogeneousComponent n (pderiv i f) := by
  ext d
  rw [coeff_pderiv, coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_pderiv]
  have hdeg : (d + Finsupp.single i 1).degree = d.degree + 1 := by
    rw [map_add, Finsupp.degree_single]
  rw [hdeg]
  by_cases h : d.degree = n
  · simp [h]
  · rw [if_neg (by omega), if_neg h, zero_mul]

/-- The derivative of a multiaffine polynomial is multiaffine. -/
theorem polyMA_pderiv {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (u : Fin 8) :
    PolyMA (pderiv u R) := fun v ↦
  Aff.degreeOf_le (aff_pderiv u (aff_of_degreeOf_le (hR v)))

/-! ## The second level derivatives of `lgrad` -/

/-- **Second level derivatives of `lgrad R v = lin·λ_v`** at a level point `(b, t)` where `lin` and
`λ_v` vanish. -/
theorem third_level_sum {R : MvPolynomial (Fin 8) K} (E : ExitData R) (b : Fin 3 → K) (t : K)
    (v : Fin 8) (hlin : eval (zlev b t) E.lin = 0) (hlam : eval b (E.lam v) = 0) (j k : Fin 4) :
    ∑ w : Fin 8, (if levelMap w = k then ∑ u : Fin 8, (if levelMap u = j then
      eval (loPt (b 0) (b 1) (b 2) t) (pderiv u (pderiv w (pderiv v R))) else 0) else 0) =
      eval (zlev b t) (pderiv k E.lin) * eval (zlev b t) (pderiv j (rename Fin.castSucc (E.lam v))) +
      eval (zlev b t) (pderiv j E.lin) * eval (zlev b t) (pderiv k (rename Fin.castSucc (E.lam v))) := by
  have e := congrArg (fun q ↦ eval (zlev b t) (pderiv j (pderiv k q))) (E.grad v)
  have hL : pderiv j (pderiv k (lgrad R v)) = ∑ w : Fin 8, (if levelMap w = k then
      ∑ u : Fin 8, (if levelMap u = j then
        rename levelMap (pderiv u (pderiv w (pderiv v R))) else 0) else 0) := by
    rw [lgrad, pderiv_rename_sum, map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs
    · rw [pderiv_rename_sum]
    · rw [map_zero]
  have hlam' : eval (zlev b t) (rename Fin.castSucc (E.lam v)) = 0 := by
    rw [eval_zlev_rename]; exact hlam
  have hlin' : eval (zlev b t) (X 3 * rename Fin.castSucc E.eD + rename Fin.castSucc E.eN) = 0 :=
    hlin
  rw [hL] at e
  rw [map_sum] at e
  rw [← ExitData.lin] at e
  simp only [pderiv_mul, map_add, map_mul, hlin, hlam', zero_mul, mul_zero, zero_add,
    add_zero] at e
  rw [← e]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs
  · rw [map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs
    · rw [eval_rename, ← loPt_eq_zlev]
    · rw [map_zero]
  · rw [map_zero]

/-! ## The level point `(b, ψ(b₁))` with `b ∈ Ψ` -/

section PsiPt

variable [CharZero K] {R : MvPolynomial (Fin 8) K} {E : ExitData R} {m : Fin 4 → K}

/-- `ℓ̂ = (0, −ψ′(b₁), 0, 1)`: `∇lin = eD(b)·ℓ̂` at `(b, ψ(b₁))`. -/
def lhat (m : Fin 4 → K) (b : Fin 3 → K) : Fin 4 → K := ![0, -dpsi m (b 1), 0, 1]

/-- `n̂ = (−ψ′(b₀), 0, 1, 0)`: `∇λ_v = ∂₂λ_v(b)·n̂` at `b ∈ Ψ`. -/
def nhat (m : Fin 4 → K) (b : Fin 3 → K) : Fin 4 → K := ![-dpsi m (b 0), 0, 1, 0]

/-- `μ_v = eD(b)·∂₂λ_v(b)` for all eight `v`. -/
def muVec (E : ExitData R) (b : Fin 3 → K) (v : Fin 8) : K :=
  eval b E.eD * eval b (pderiv 2 (E.lam v))

theorem eval_nPoly_psi (m : Fin 4 → K) (b : Fin 3 → K) (h0 : m 0 + m 1 * b 0 ≠ 0)
    (hb : b 2 = psiV m (b 0)) : eval b (nPoly m) = 0 := by
  simp only [nPoly, map_add, map_mul, eval_C, eval_X]
  rw [hb, psiV]
  field_simp
  ring

theorem lam_zero_of_S18 (hS : S18Setting R E m) : E.lam 0 = 0 ∧ E.lam 7 = 0 := by
  obtain ⟨a, ha⟩ : ∃ a : Fin 3 → K, eval a E.eD ≠ 0 := by
    have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
    by_contra h
    push Not at h
    exact hS.eD (MvPolynomial.funext fun x ↦ by simpa using h x)
  exact ⟨lam_eq_zero_of E a ha (lgrad_zero hS.ord.1), lam_eq_zero_of E a ha (lgrad_seven hS.ord.1)⟩

/-- At `b ∈ Ψ`: `λ_v(b) = 0` and `∂ᵢλ_v(b) = n̂ᵢ·∂₂λ_v(b)`. -/
theorem psiPt_lam (hS : S18Setting R E m) (b : Fin 3 → K) (h0 : m 0 + m 1 * b 0 ≠ 0)
    (hb : b 2 = psiV m (b 0)) (v : Fin 8) :
    eval b (E.lam v) = 0 ∧ ∀ i : Fin 3,
      eval b (pderiv i (E.lam v)) = nhat m b (Fin.castSucc i) * eval b (pderiv 2 (E.lam v)) := by
  obtain ⟨w, hw, -, -⟩ := lemma65_1b R E m hS
  obtain ⟨hl0, hl7⟩ := lam_zero_of_S18 hS
  have hN := eval_nPoly_psi m b h0 hb
  by_cases hv : v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8))
  · rw [hw v hv]
    refine ⟨by rw [map_mul, hN, zero_mul], fun i ↦ ?_⟩
    simp only [pderiv_mul, map_add, map_mul, hN, zero_mul, add_zero]
    have hd : ∀ i : Fin 3, pderiv i (nPoly m) =
        (if i = 0 then C (m 1) * X 2 + C (m 3) else 0) +
          (if i = 2 then C (m 0) + C (m 1) * X 0 else 0) := fun i ↦ by
      fin_cases i <;> simp [nPoly, pderiv_X] <;> ring
    rw [hd, hd 2]
    fin_cases i
    · simp only [nhat, dpsi, Fin.isValue, Fin.zero_eta, Fin.castSucc_zero, Matrix.cons_val_zero,
        if_true, if_neg (show (0 : Fin 3) ≠ 2 by decide), add_zero, map_add, map_mul, eval_C,
        eval_X, map_zero, zero_add, if_neg (show (2 : Fin 3) ≠ 0 by decide), if_true]
      rw [hb, psiV]
      field_simp
      ring
    · simp [nhat]
    · simp [nhat]
  · have hv' : v = 0 ∨ v = 7 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv; omega
    rcases hv' with rfl | rfl
    · simp [hl0]
    · simp [hl7]

theorem psiPt_lin (hS : S18Setting R E m) (b : Fin 3 → K) (h1 : m 0 + m 1 * b 1 ≠ 0) :
    eval b E.eD ≠ 0 ∧ eval (zlev b (psiV m (b 1))) E.lin = 0 ∧
      ∀ j : Fin 4, eval (zlev b (psiV m (b 1))) (pderiv j E.lin) = eval b E.eD * lhat m b j := by
  obtain ⟨-, c, hc, hD, -⟩ := hS.psi
  have hne : eval b E.eD ≠ 0 := by rw [hD]; simpa using mul_ne_zero hc h1
  obtain ⟨e1, e2⟩ := exitAt_isPsi hS.psi b h1
  refine ⟨hne, by rw [← e1]; exact eval_lin_exit E b hne, fun j ↦ ?_⟩
  rw [← e1]
  fin_cases j
  · rw [show ((⟨0, by decide⟩ : Fin 4)) = Fin.castSucc (0 : Fin 3) from rfl,
      eval_pderiv_lin_castSucc E b hne, e2]
    simp [lhat]
  · rw [show ((⟨1, by decide⟩ : Fin 4)) = Fin.castSucc (1 : Fin 3) from rfl,
      eval_pderiv_lin_castSucc E b hne, e2]
    simp [lhat]
  · rw [show ((⟨2, by decide⟩ : Fin 4)) = Fin.castSucc (2 : Fin 3) from rfl,
      eval_pderiv_lin_castSucc E b hne, e2]
    simp [lhat]
  · rw [show ((⟨3, by decide⟩ : Fin 4)) = (3 : Fin 4) from rfl, eval_pderiv_lin_last]
    simp [lhat]

/-- `∂ⱼ` of the lifted `λ_v` at `(b, t)`, `b ∈ Ψ`. -/
theorem psiPt_dlam (hS : S18Setting R E m) (b : Fin 3 → K) (h0 : m 0 + m 1 * b 0 ≠ 0)
    (hb : b 2 = psiV m (b 0)) (t : K) (v : Fin 8) (j : Fin 4) :
    eval (zlev b t) (pderiv j (rename Fin.castSucc (E.lam v))) =
      nhat m b j * eval b (pderiv 2 (E.lam v)) := by
  obtain ⟨-, hd⟩ := psiPt_lam hS b h0 hb v
  fin_cases j
  · rw [show ((⟨0, by decide⟩ : Fin 4)) = Fin.castSucc (0 : Fin 3) from rfl,
      pderiv_castSucc_rename, eval_zlev_rename]
    exact hd _
  · rw [show ((⟨1, by decide⟩ : Fin 4)) = Fin.castSucc (1 : Fin 3) from rfl,
      pderiv_castSucc_rename, eval_zlev_rename]
    exact hd _
  · rw [show ((⟨2, by decide⟩ : Fin 4)) = Fin.castSucc (2 : Fin 3) from rfl,
      pderiv_castSucc_rename, eval_zlev_rename]
    exact hd _
  · rw [show ((⟨3, by decide⟩ : Fin 4)) = (3 : Fin 4) from rfl, pderiv_last_rename]
    simp [nhat]

/-- **The third derivatives of `R` at `(b; ψ(b₁))`, `b ∈ Ψ`, summed over two level fibres.** -/
theorem psiPt_third (hS : S18Setting R E m) (b : Fin 3 → K) (h0 : m 0 + m 1 * b 0 ≠ 0)
    (h1 : m 0 + m 1 * b 1 ≠ 0) (hb : b 2 = psiV m (b 0)) (v : Fin 8) (j k : Fin 4) :
    ∑ w : Fin 8, (if levelMap w = k then ∑ u : Fin 8, (if levelMap u = j then
      eval (loPt (b 0) (b 1) (b 2) (psiV m (b 1))) (pderiv u (pderiv w (pderiv v R))) else 0)
        else 0) =
      muVec E b v * (lhat m b k * nhat m b j + lhat m b j * nhat m b k) := by
  obtain ⟨-, hlin, hdlin⟩ := psiPt_lin hS b h1
  rw [third_level_sum E b _ v hlin (psiPt_lam hS b h0 hb v).1 j k, hdlin, hdlin,
    psiPt_dlam hS b h0 hb, psiPt_dlam hS b h0 hb, muVec]
  ring

theorem muVec_rel (hS : S18Setting R E m) (b : Fin 3 → K) (h1 : m 0 + m 1 * b 1 ≠ 0) :
    muVec E b 0 = 0 ∧ muVec E b 7 = 0 ∧ muVec E b 3 = -muVec E b 1 - muVec E b 2 ∧
      muVec E b 6 = -muVec E b 4 - muVec E b 5 := by
  obtain ⟨hl0, hl7⟩ := lam_zero_of_S18 hS
  have hne := (psiPt_lin hS b h1).1
  have h3 := lam_three E hS.ord.1 b hne
  have h6 := lam_six E hS.ord.1 b hne
  refine ⟨by simp [muVec, hl0], by simp [muVec, hl7], ?_, ?_⟩
  · simp only [muVec, h3, map_sub, map_neg]; ring
  · simp only [muVec, h6, map_sub, map_neg]; ring

end PsiPt

/-! ## O2F-83e -/

theorem bRule_zero_lam (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) : bRule 0 e κ = bil κ := by
  simp only [bRule, bil, linD, Pi.zero_apply, map_zero, mul_zero, zero_mul, add_zero, sub_zero]
  ring

variable [CharZero K] in
/-- **O2F-83e. Lemma 59.1 (2).** -/
theorem upNF : UpNF (K := K) := by
  intro R E m hS b h0 h1 hb
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hR := hS.ma
  -- the 2-jet
  obtain ⟨κ, hκ⟩ := lowNF R E m hS b h1
  have hlam0 : E.lamAt b = 0 := by
    funext i; simp [ExitData.lamAt, (psiPt_lam hS b h0 hb _).1]
  refine ⟨κ, ?_⟩
  -- the `X₇`-slope of the 3-jet
  set P := loPt (b 0) (b 1) (b 2) (psiV m (b 1)) with hP
  set F := pderiv 7 R with hFdef
  have hF : PolyMA F := polyMA_pderiv hR 7
  have hjet : pderiv 7 (jet R b (psiV m (b 1)) 3) = homogeneousComponent 2 (trAt P F) := by
    rw [jet, ← hP, pderiv_homogeneousComponent, trAt_eq_shiftAlg hR, pderiv_shiftAlg,
      ← trAt_eq_shiftAlg hF]
  set h : Fin 8 → Fin 8 → K := fun v u ↦ eval P (pderiv u (pderiv v F)) with hh
  have hpoly : PolyMA (trAt P F) := polyMA_trAt P F
  have hsq : ∀ u v : Fin 8, u ≠ v → sqc (trAt P F) {u, v} = h u v := fun u v huv ↦ by
    rw [sqc_pair _ huv, trAt_eq_shiftAlg hF, pderiv_shiftAlg, pderiv_shiftAlg, eval_shiftAlg]
    simp only [hh, Pi.zero_apply, zero_add]
    rw [IntegrableSystems.CubeType.ParityPencil.pderiv_comm]
  have hA : ∀ v, Aff v R := fun v ↦ aff_of_degreeOf_le (hR v)
  have h77 : ∀ u, h u 7 = 0 := fun u ↦ by
    simp only [hh, hFdef]
    rw [IntegrableSystems.CubeType.ParityPencil.pderiv_comm u 7,
      pderiv_eq_zero_of_notMem_vars (aff_pderiv u (hA 7)).eq.2, map_zero]
  have hsym : ∀ u v, h u v = h v u := fun u v ↦ by
    simp only [hh]; rw [IntegrableSystems.CubeType.ParityPencil.pderiv_comm]
  have hdiag : ∀ u, h u u = 0 := fun u ↦ by
    simp only [hh]
    rw [pderiv_eq_zero_of_notMem_vars (aff_pderiv 7 (hA u)).eq.2, map_zero]
  have hcomm : ∀ u v, eval P (pderiv u (pderiv 7 (pderiv v R))) = h v u := fun u v ↦ by
    simp only [hh, hFdef]; rw [IntegrableSystems.CubeType.ParityPencil.pderiv_comm 7 v]
  have hrow : ∀ v j, (∑ u : Fin 8, if levelMap u = j then h v u else 0) =
      muVec E b v * nhat m b j := fun v j ↦ by
    have := psiPt_third hS b h0 h1 hb v j 3
    rw [Finset.sum_eq_single (7 : Fin 8)] at this
    · rw [if_pos (show levelMap 7 = 3 from rfl)] at this
      rw [← hP] at this
      simp only [hcomm] at this
      rw [this]
      simp [lhat, nhat]
    · intro w _ hw
      rw [if_neg]
      revert hw; revert w; decide
    · simp
  obtain ⟨hm0, hm7, hm3, hm6⟩ := muVec_rel hS b h1
  set μ := muVec E b with hμ
  set p := dpsi m (b 0) with hp
  set g : Fin 8 → Fin 8 → K := fun u v ↦
    if u = 7 then μ v else if v = 7 then μ u else h u v with hg
  have r0 : ∀ v, v ≠ 7 → h v 0 = μ v * (-p) := fun v _ ↦ by
    have := hrow v 0
    simp [Fin.sum_univ_eight, levelMap, nhat] at this
    rw [this, hp]; ring
  have r1 : ∀ v, h v 1 + h v 2 + h v 3 = 0 := fun v ↦ by
    have := hrow v 1
    simp [Fin.sum_univ_eight, levelMap, nhat] at this
    linear_combination this
  have r2 : ∀ v, h v 4 + h v 5 + h v 6 = μ v := fun v ↦ by
    have := hrow v 2
    simp [Fin.sum_univ_eight, levelMap, nhat] at this
    linear_combination this
  obtain ⟨J, hJ⟩ := core_quadratic g
    (fun u v ↦ by
      simp only [hg]
      by_cases hu : u = 7 <;> by_cases hv : v = 7 <;> simp [hu, hv, hsym u v])
    (fun u ↦ by by_cases hu : u = 7 <;> simp [hg, hu, hdiag, hm7])
    μ 1 ![p, 0, -1] hm0 hm7 hm3 hm6
    (fun v ↦ by
      by_cases hv : v = 7
      · subst hv; simp [hg, hm0, hm7]
      · simp [hg, hv, r0 v hv])
    (fun v ↦ by
      by_cases hv : v = 7
      · subst hv; simp [hg, hm3, hm7]
      · simp [hg, hv, r1 v])
    (fun v ↦ by
      by_cases hv : v = 7
      · subst hv; simp [hg, hm6, hm7]
      · simp [hg, hv, r2 v])
    (fun v ↦ by
      by_cases hv : v = 7
      · subst hv; simp [hg, hm7]
      · simp [hg, hv])
  refine ⟨J, by rw [hκ, hlam0, bRule_zero_lam], ?_⟩
  rw [hjet, homogeneousComponent_polyMA hpoly, sum_card_two]
  rw [hsq 0 1 (by decide), Finset.prod_pair (show (0 : Fin 8) ≠ 1 by decide), hsq 0 2 (by decide), Finset.prod_pair (show (0 : Fin 8) ≠ 2 by decide), hsq 0 3 (by decide), Finset.prod_pair (show (0 : Fin 8) ≠ 3 by decide), hsq 0 4 (by decide), Finset.prod_pair (show (0 : Fin 8) ≠ 4 by decide), hsq 0 5 (by decide), Finset.prod_pair (show (0 : Fin 8) ≠ 5 by decide), hsq 0 6 (by decide), Finset.prod_pair (show (0 : Fin 8) ≠ 6 by decide), hsq 0 7 (by decide), Finset.prod_pair (show (0 : Fin 8) ≠ 7 by decide), hsq 1 2 (by decide), Finset.prod_pair (show (1 : Fin 8) ≠ 2 by decide), hsq 1 3 (by decide), Finset.prod_pair (show (1 : Fin 8) ≠ 3 by decide), hsq 1 4 (by decide), Finset.prod_pair (show (1 : Fin 8) ≠ 4 by decide), hsq 1 5 (by decide), Finset.prod_pair (show (1 : Fin 8) ≠ 5 by decide), hsq 1 6 (by decide), Finset.prod_pair (show (1 : Fin 8) ≠ 6 by decide), hsq 1 7 (by decide), Finset.prod_pair (show (1 : Fin 8) ≠ 7 by decide), hsq 2 3 (by decide), Finset.prod_pair (show (2 : Fin 8) ≠ 3 by decide), hsq 2 4 (by decide), Finset.prod_pair (show (2 : Fin 8) ≠ 4 by decide), hsq 2 5 (by decide), Finset.prod_pair (show (2 : Fin 8) ≠ 5 by decide), hsq 2 6 (by decide), Finset.prod_pair (show (2 : Fin 8) ≠ 6 by decide), hsq 2 7 (by decide), Finset.prod_pair (show (2 : Fin 8) ≠ 7 by decide), hsq 3 4 (by decide), Finset.prod_pair (show (3 : Fin 8) ≠ 4 by decide), hsq 3 5 (by decide), Finset.prod_pair (show (3 : Fin 8) ≠ 5 by decide), hsq 3 6 (by decide), Finset.prod_pair (show (3 : Fin 8) ≠ 6 by decide), hsq 3 7 (by decide), Finset.prod_pair (show (3 : Fin 8) ≠ 7 by decide), hsq 4 5 (by decide), Finset.prod_pair (show (4 : Fin 8) ≠ 5 by decide), hsq 4 6 (by decide), Finset.prod_pair (show (4 : Fin 8) ≠ 6 by decide), hsq 4 7 (by decide), Finset.prod_pair (show (4 : Fin 8) ≠ 7 by decide), hsq 5 6 (by decide), Finset.prod_pair (show (5 : Fin 8) ≠ 6 by decide), hsq 5 7 (by decide), Finset.prod_pair (show (5 : Fin 8) ≠ 7 by decide), hsq 6 7 (by decide), Finset.prod_pair (show (6 : Fin 8) ≠ 7 by decide)]
  simp only [h77, hg, Fin.reduceEq, reduceIte] at hJ ⊢
  have hmu : E.muAt b = ![μ 1, μ 2, μ 4, μ 5] := by
    funext i; fin_cases i <;> rfl
  rw [hmu]
  rw [hm0, hm3, hm6] at hJ
  simp only [bRule, aForm, lamF, bil, linD, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, one_mul, map_mul, map_neg, map_add, map_sub, map_zero, map_one] at hJ ⊢
  linear_combination hJ

end

end IntegrableSystems.CubeType.O2ConjS1
