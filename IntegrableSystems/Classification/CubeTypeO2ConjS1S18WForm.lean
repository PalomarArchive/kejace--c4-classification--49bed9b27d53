module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lin56

/-!
# S1.8: the W-form for a single level-one support (O2F-86q)

Jet tower `docs/conjectures/o2-jet-tower.md` Lemma 56.4, mirrored to a level-one slot `v`, as used in
Theorem 56.6 and Proposition 86.9; ticket table `docs/formalization/o2-conjS-S18-tickets.md` §4.

Setting: `S18Setting R E m` (exit `ψ = −δ/γ`, `γ(u) = m₀ + m₁u`, `δ(u) = m₂ + m₃u`) and a single
level-one support `SingleSupp R E m v`: at the generic level point the lower 2-jet is
`λ·(X₇ − ψ′(a₁)X_v)`. Put `N_v = γ(X_v)X₇ + δ(X_v)` and `W = γ(X_v)·R − ∂₇R·N_v`.

* `shift_Wv_mem`: `W` vanishes to order three at the level point `(a, ψ(a₁))`.
* `wform_core`: a polynomial of degree `≤ 1` in `X_p, X_q, X₄, X₅, X₆`, `≤ 2` in `X_v`, free of `X₇`,
  whose 2-jet vanishes on the level subspace, is `(X_p − X_v)(X_q − X_v)·w` with `w ∈ D₂ ⊗ K[X₀]`
  (Lemma 56.4 for the level-one block; the level-two block has no order two, `block_zero`).
* **`wFormV`** (characteristic zero): `WFormV`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

local notation "M8" => idealOfVars (Fin 8) K

/-! ## The Taylor split in one variable around another -/

section Split

/-- `p(X_i := X_c)` for `p` affine in `X_i`. -/
private def sb (i c : Fin 8) (p : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  zs i p + X c * pderiv i p

private theorem aff_add' {k : Fin 8} {p q : MvPolynomial (Fin 8) K} (hp : Aff k p) (hq : Aff k q) :
    Aff k (p + q) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hp
  obtain ⟨c, d, hc, hd, rfl⟩ := hq
  exact ⟨a + c, b + d, notMem_vars_add ha hc, notMem_vars_add hb hd, by ring⟩

private theorem sb_eq {i c : Fin 8} {p : MvPolynomial (Fin 8) K} (h : Aff i p) :
    p = (X i - X c) * pderiv i p + sb i c p := by
  rw [sb]; linear_combination h.eq.1

private theorem sb_self {i c : Fin 8} (hic : i ≠ c) {p : MvPolynomial (Fin 8) K} (h : Aff i p) :
    i ∉ (sb i c p).vars :=
  notMem_vars_add (notMem_vars_zs_self i p) (notMem_vars_X_mul hic h.eq.2)

private theorem sb_free {i c k : Fin 8} (hkc : k ≠ c) {p : MvPolynomial (Fin 8) K}
    (h : k ∉ p.vars) : k ∉ (sb i c p).vars :=
  notMem_vars_add (notMem_vars_zs h) (notMem_vars_X_mul hkc (notMem_vars_pderiv i h))

private theorem sb_aff {i c k : Fin 8} (hik : i ≠ k) (hck : c ≠ k) {p : MvPolynomial (Fin 8) K}
    (h : Aff k p) : Aff k (sb i c p) :=
  aff_add' (aff_zs hik h) (aff_X_mul hck (aff_pderiv i h))

end Split

/-! ## The level-one block with one slot of degree two -/

section Core

/-- The three level-one triples `(p, q, v)`. -/
def L1Trip (i j c : Fin 8) : Prop :=
  (i = 2 ∧ j = 3 ∧ c = 1) ∨ (i = 1 ∧ j = 3 ∧ c = 2) ∨ (i = 1 ∧ j = 2 ∧ c = 3)

theorem L1Trip.ne {i j c : Fin 8} (h : L1Trip i j c) :
    i ≠ j ∧ i ≠ c ∧ j ≠ c ∧ i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 6 ∧ j ≠ 4 ∧ j ≠ 5 ∧ j ≠ 6 ∧ c ≠ 4 ∧ c ≠ 5 ∧
      c ≠ 6 ∧ i ≠ 0 ∧ j ≠ 0 ∧ c ≠ 0 ∧ i ≠ 7 ∧ j ≠ 7 ∧ c ≠ 7 := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide

theorem l1Trip_oth {v : Fin 8} (hv : v ∈ ({1, 2, 3} : Finset (Fin 8))) :
    L1Trip (oth v).1 (oth v).2 v := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> simp [oth, L1Trip]

/-- Both collapses through the level map. -/
theorem tauB_tauB_eq_rename {i j c : Fin 8} (h : L1Trip i j c) (p : MvPolynomial (Fin 8) K) :
    tauB i j c (tauB 4 5 6 p) = rename (![0, c, 6, 7] ∘ levelMap) p := by
  have key : ((tauB i j c).comp (tauB 4 5 6) : MvPolynomial (Fin 8) K →ₐ[K] _) =
      rename (![0, c, 6, 7] ∘ levelMap) := by
    apply MvPolynomial.algHom_ext
    intro u
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      fin_cases u <;> simp [tauB, levelMap, Function.update]
  exact AlgHom.congr_fun key p

theorem tauB_tauB_eq_zero_of_rename' {i j c : Fin 8} (h : L1Trip i j c)
    {p : MvPolynomial (Fin 8) K} (hp : rename levelMap p = 0) : tauB i j c (tauB 4 5 6 p) = 0 := by
  rw [tauB_tauB_eq_rename h, ← rename_rename, hp, map_zero]

private theorem coll {i j c : Fin 8} (h : L1Trip i j c) {F u w d : MvPolynomial (Fin 8) K}
    (hdi : i ∉ d.vars) (hdj : j ∉ d.vars) (hF : F = (X i - X c) * u + (X j - X c) * w + d) :
    tauB i j c (tauB 4 5 6 F) = tauB 4 5 6 d := by
  obtain ⟨hij, hic, hjc, hi4, hi5, -, hj4, hj5, -, hc4, hc5, -⟩ := h.ne
  have e : ∀ k : Fin 8, k ≠ 4 → k ≠ 5 → tauB 4 5 6 (X k : MvPolynomial (Fin 8) K) = X k :=
    fun k h4 h5 ↦ tauB_eq_self (by rw [vars_X]; simpa using Ne.symm h4)
      (by rw [vars_X]; simpa using Ne.symm h5)
  have l4 := loc_tauB (K := K) (i := 4) (j := 5) (c := 6) hi4.symm hi5.symm (by
    obtain ⟨-, -, -, -, -, hi6, -⟩ := h.ne; exact Ne.symm hi6)
  have l5 := loc_tauB (K := K) (i := 4) (j := 5) (c := 6) hj4.symm hj5.symm (by
    obtain ⟨-, -, -, -, -, -, -, -, hj6, -⟩ := h.ne; exact Ne.symm hj6)
  rw [hF]
  simp only [map_add, map_mul, map_sub, e i hi4 hi5, e j hj4 hj5, e c hc4 hc5, tauB_X_i hij,
    tauB_X_j, tauB_X_c hic hjc, sub_self, zero_mul, zero_add]
  exact tauB_eq_self (l4.notMem hdi) (l5.notMem hdj)

private theorem coll_k {i j c : Fin 8} (h : L1Trip i j c) {F u w d : MvPolynomial (Fin 8) K}
    (hdi : i ∉ d.vars) (hdj : j ∉ d.vars) (hF : F = (X i - X c) * u + (X j - X c) * w + d)
    {k : Fin 8} (hki : k ≠ i) (hkj : k ≠ j) (hkc : k ≠ c) :
    tauB i j c (tauB 4 5 6 (pderiv k F)) = tauB 4 5 6 (pderiv k d) := by
  refine coll h (notMem_vars_pderiv k hdi) (notMem_vars_pderiv k hdj)
    (u := pderiv k u) (w := pderiv k w) ?_
  rw [hF]
  simp only [map_add, map_sub, pderiv_mul, pderiv_X_of_ne hki.symm, pderiv_X_of_ne hkj.symm,
    pderiv_X_of_ne hkc.symm, sub_self, zero_mul, zero_add]

private theorem block2_zero {i j c : Fin 8} (h : L1Trip i j c) {F u w d : MvPolynomial (Fin 8) K}
    (hdi : i ∉ d.vars) (hdj : j ∉ d.vars) (hF : F = (X i - X c) * u + (X j - X c) * w + d)
    (h4 : Aff 4 d) (h5 : Aff 5 d) (h6 : Aff 6 d) (h0 : tauB i j c (tauB 4 5 6 F) = 0)
    (h1 : tauB i j c (tauB 4 5 6 (pderiv 4 F)) = 0)
    (h2 : tauB i j c (tauB 4 5 6 (pderiv 5 F)) = 0) : d = 0 := by
  obtain ⟨-, -, -, hi4, hi5, -, hj4, hj5, -, hc4, hc5, -⟩ := h.ne
  rw [coll h hdi hdj hF] at h0
  rw [coll_k h hdi hdj hF hi4.symm hj4.symm hc4.symm] at h1
  rw [coll_k h hdi hdj hF hi5.symm hj5.symm hc5.symm] at h2
  exact block_zero (i := 4) (j := 5) (c := 6) (by decide) (by decide) (by decide) h4 h5 h6 h0 h1 h2

private theorem degreeOf_sub_X {i c : Fin 8} (hic : i ≠ c) :
    (X i - X c : MvPolynomial (Fin 8) K).degreeOf c = 1 := by
  apply le_antisymm
  · exact (degreeOf_le_totalDegree _ _).trans ((totalDegree_sub _ _).trans (by simp))
  · have hc : (X i - X c : MvPolynomial (Fin 8) K).coeff (Finsupp.single c 1) = -1 := by
      rw [coeff_sub, coeff_X, coeff_X]
      simp [Finsupp.single_left_inj, hic]
    have hm : Finsupp.single c 1 ∈ (X i - X c : MvPolynomial (Fin 8) K).support := by
      rw [mem_support_iff, hc]; simp
    simpa using monomial_le_degreeOf c hm

private theorem sub_X_ne_zero {i c : Fin 8} (hic : i ≠ c) : (X i - X c : MvPolynomial (Fin 8) K) ≠ 0 :=
  fun h ↦ by have := degreeOf_sub_X (K := K) hic; rw [h, degreeOf_zero] at this; omega

/-- The collapse `X₅, X₆ ↦ X₄` is the collapse `X₄, X₅ ↦ X₆` followed by `X₄ ↔ X₆`. -/
theorem rename_D2_eq (p : MvPolynomial (Fin 8) K) :
    rename (fun i : Fin 8 ↦ if i = 5 ∨ i = 6 then (4 : Fin 8) else i) p =
      rename (Equiv.swap (4 : Fin 8) 6) (tauB 4 5 6 p) := by
  have key : (rename (fun i : Fin 8 ↦ if i = 5 ∨ i = 6 then (4 : Fin 8) else i) :
      MvPolynomial (Fin 8) K →ₐ[K] _) = (rename (Equiv.swap (4 : Fin 8) 6)).comp (tauB 4 5 6) := by
    apply MvPolynomial.algHom_ext
    intro u
    fin_cases u <;> simp [tauB, Function.update, Equiv.swap_apply_def]
  exact AlgHom.congr_fun key p

/-- **Lemma 56.4 for a level-one slot.** Let `(i, j, c)` be a level-one triple. A polynomial of degree
`≤ 1` in `X_i, X_j, X₄, X₅, X₆` and `≤ 2` in `X_c`, free of `X₇`, whose value, gradient and Hessian
vanish after collapsing both blocks, is `(X_i − X_c)(X_j − X_c)·w` with `w ∈ D₂ ⊗ K[X₀]`. -/
theorem wform_core {i j c : Fin 8} (h : L1Trip i j c) {W : MvPolynomial (Fin 8) K}
    (hi : Aff i W) (hj : Aff j W) (h4 : Aff 4 W) (h5 : Aff 5 W) (h6 : Aff 6 W)
    (h7 : (7 : Fin 8) ∉ W.vars) (hc : W.degreeOf c ≤ 2)
    (H0 : tauB i j c (tauB 4 5 6 W) = 0) (H1 : ∀ k, tauB i j c (tauB 4 5 6 (pderiv k W)) = 0)
    (H2 : ∀ k l, tauB i j c (tauB 4 5 6 (pderiv l (pderiv k W))) = 0) :
    ∃ w, InD2X0 w ∧ W = (X i - X c) * (X j - X c) * w := by
  obtain ⟨hij, hic, hjc, hi4, hi5, hi6, hj4, hj5, hj6, hc4, hc5, hc6, hi0, hj0, hc0, hi7, hj7,
    hc7⟩ := h.ne
  -- `W = (X_i − X_c)·P + Q`, `P = (X_j − X_c)·P1 + P0`, `Q = (X_j − X_c)·Q1 + Q0`
  set P := pderiv i W with hP
  set Q := sb i c W with hQ
  have eW : W = (X i - X c) * P + Q := sb_eq hi
  have hPi : i ∉ P.vars := hi.eq.2
  have hQi : i ∉ Q.vars := sb_self hic hi
  have hPj : Aff j P := aff_pderiv i hj
  have hQj : Aff j Q := sb_aff hij hjc.symm hj
  set P1 := pderiv j P with hP1
  set P0 := sb j c P with hP0
  set Q1 := pderiv j Q with hQ1
  set Q0 := sb j c Q with hQ0
  have eP : P = (X j - X c) * P1 + P0 := sb_eq hPj
  have eQ : Q = (X j - X c) * Q1 + Q0 := sb_eq hQj
  -- freeness
  have fP1i : i ∉ P1.vars := notMem_vars_pderiv j hPi
  have fP1j : j ∉ P1.vars := hPj.eq.2
  have fP0i : i ∉ P0.vars := sb_free hic hPi
  have fP0j : j ∉ P0.vars := sb_self hjc hPj
  have fQ1i : i ∉ Q1.vars := notMem_vars_pderiv j hQi
  have fQ1j : j ∉ Q1.vars := hQj.eq.2
  have fQ0i : i ∉ Q0.vars := sb_free hic hQi
  have fQ0j : j ∉ Q0.vars := sb_self hjc hQj
  -- affinity in the level-two block
  have aff3 : ∀ k : Fin 8, i ≠ k → j ≠ k → c ≠ k → Aff k W →
      Aff k P0 ∧ Aff k Q1 ∧ Aff k Q0 := fun k hik hjk hck hk ↦
    ⟨sb_aff hjk hck (aff_pderiv i hk), aff_pderiv j (sb_aff hik hck hk),
      sb_aff hjk hck (sb_aff hik hck hk)⟩
  obtain ⟨a4P0, a4Q1, a4Q0⟩ := aff3 4 hi4 hj4 hc4 h4
  obtain ⟨a5P0, a5Q1, a5Q0⟩ := aff3 5 hi5 hj5 hc5 h5
  obtain ⟨a6P0, a6Q1, a6Q0⟩ := aff3 6 hi6 hj6 hc6 h6
  -- `Q0 = 0` (order one of `W`)
  have dW : W = (X i - X c) * P + (X j - X c) * Q1 + Q0 := by rw [eW, eQ]; ring
  have zQ0 : Q0 = 0 := block2_zero h fQ0i fQ0j dW a4Q0 a5Q0 a6Q0 H0 (H1 4) (H1 5)
  -- `P0 = 0` (order two, `∂_i W = P`)
  have dP : pderiv i W = (X i - X c) * 0 + (X j - X c) * P1 + P0 := by rw [← hP, eP]; ring
  have zP0 : P0 = 0 := block2_zero h fP0i fP0j dP a4P0 a5P0 a6P0 (H1 i) (H2 i 4) (H2 i 5)
  -- `Q1 = 0` (order two, `∂_j W = (X_i − X_c)·P1 + Q1`)
  have dQ : pderiv j W = (X i - X c) * P1 + (X j - X c) * 0 + Q1 := by
    conv_lhs => rw [eW]
    rw [map_add, pderiv_mul, map_sub, pderiv_X_of_ne hij, pderiv_X_of_ne hjc.symm]
    ring
  have zQ1 : Q1 = 0 := block2_zero h fQ1i fQ1j dQ a4Q1 a5Q1 a6Q1 (H1 j) (H2 j 4) (H2 j 5)
  have eW' : W = (X i - X c) * (X j - X c) * P1 := by
    rw [eW, eP, eQ, zP0, zQ1, zQ0]; ring
  -- `P1` is free of `X_c`
  have fP1c : c ∉ P1.vars := by
    by_cases hz : P1 = 0
    · rw [hz]; simp
    · have hne : ((X i - X c) * (X j - X c) : MvPolynomial (Fin 8) K) ≠ 0 :=
        mul_ne_zero (sub_X_ne_zero hic) (sub_X_ne_zero hjc)
      have hd := degreeOf_mul_eq (n := c) hne hz
      rw [← eW', degreeOf_mul_eq (sub_X_ne_zero hic) (sub_X_ne_zero hjc), degreeOf_sub_X hic,
        degreeOf_sub_X hjc] at hd
      intro hm
      have := mem_vars_iff_degreeOf_ne_zero.mp hm
      omega
  have fP17 : (7 : Fin 8) ∉ P1.vars :=
    notMem_vars_pderiv j (notMem_vars_pderiv i h7)
  -- `P1` vanishes on the level-two diagonal (order three)
  have tP1 : tauB 4 5 6 P1 = 0 := by
    have := H2 i j
    rwa [← hP, ← hP1, coll h fP1i fP1j (u := 0) (w := 0) (by ring)] at this
  refine ⟨P1, ⟨fun u hu ↦ ?_, by rw [rename_D2_eq, tP1, map_zero]⟩, eW'⟩
  have hvars : u ≠ i ∧ u ≠ j ∧ u ≠ c ∧ u ≠ 7 :=
    ⟨fun e ↦ fP1i (e ▸ hu), fun e ↦ fP1j (e ▸ hu), fun e ↦ fP1c (e ▸ hu),
      fun e ↦ fP17 (e ▸ hu)⟩
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    fin_cases u <;> revert hvars <;> decide

end Core

/-! ## The jet of `W` at a level point -/

section Shift

/-- `γ(X_v) = m₀ + m₁X_v`. -/
def gamV (m : Fin 4 → K) (v : Fin 8) : MvPolynomial (Fin 8) K := C (m 0) + C (m 1) * X v

theorem eval_loPt_v {v : Fin 8} (hv : v ∈ ({1, 2, 3} : Finset (Fin 8))) (a₀ a₁ a₂ y : K) :
    loPt a₀ a₁ a₂ y v = a₁ := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> rfl

/-- **The jet of `W = γ(X_v)·R − ∂₇R·N_v`** at the level point `(a, ψ(a₁))`: order three, when the
lower 2-jet there is `λ·(X₇ − ψ′(a₁)X_v)` (proof of Lemma 56.3, Theorem 56.6, mirrored). -/
theorem shift_Wv_mem [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hα : TypeAlpha R)
    (E : ExitData R) (m : Fin 4 → K) {v : Fin 8} (hv : v ∈ ({1, 2, 3} : Finset (Fin 8)))
    (a : Fin 3 → K) (ha : eval a E.eD ≠ 0) (hγ : m 0 + m 1 * a 1 ≠ 0)
    (hex : E.exitAt a = psiV m (a 1)) (l : Fin 4 → K)
    (hJ : jet R a (psiV m (a 1)) 2 = lamF l * (X 7 - C (dpsi m (a 1)) * X v)) :
    shiftAlg (loPt (a 0) (a 1) (a 2) (psiV m (a 1)))
      (gamV m v * R - pderiv 7 R * nV m v) ∈ M8 ^ 3 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hv7 : v ≠ 7 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> decide
  set p := loPt (a 0) (a 1) (a 2) (psiV m (a 1)) with hp
  set N := nV m v with hN
  have hpv : p v = a 1 := eval_loPt_v hv _ _ _ _
  have hp7 : p 7 = psiV m (a 1) := rfl
  have hQ : trAt p R = shiftAlg p R := trAt_eq_shiftAlg hR p
  set Q2 := homogeneousComponent 2 (shiftAlg p R) with hQ2def
  have hlow := (hess_eq_bRule hR hα E a ha).1
  rw [hex] at hlow
  have hP3 : shiftAlg p R - Q2 ∈ M8 ^ 3 := by
    have h := sub_sum_homogeneousComponent_mem_pow 3 (shiftAlg p R)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, ← hQ,
      hlow 0 (by norm_num), hlow 1 (by norm_num), hQ] at h
    simpa using h
  have hQ2 : Q2 ∈ M8 ^ 2 := homogeneousComponent_mem_pow 2 _
  have hA2 : shiftAlg p (pderiv 7 R) - pderiv 7 Q2 ∈ M8 ^ 2 := by
    rw [← pderiv_shiftAlg, ← map_sub]; exact pderiv_mem_pow 7 2 _ hP3
  have hA1 : pderiv 7 Q2 ∈ M8 ^ 1 := pderiv_mem_pow 7 1 _ hQ2
  have hγ1 : shiftAlg p (gamV m v) - C (m 0 + m 1 * a 1) ∈ M8 ^ 1 := by
    rw [pow_one]
    refine mem_vars_of_eval_zero ?_
    rw [map_sub, eval_zero_shiftAlg, eval_C, gamV]
    simp [hpv]
  set L : MvPolynomial (Fin 8) K := ∑ u, C (eval p (pderiv u N)) * X u with hL
  have hNp : eval p N = 0 := by
    rw [hN, nV]
    simp only [map_add, map_mul, eval_C, eval_X, hpv, hp7, psiV]
    field_simp
    ring
  have hN2' : shiftAlg p N - L ∈ M8 ^ 2 := by
    refine mem_vars_sq_of ?_ fun u ↦ ?_
    · rw [map_sub, eval_zero_shiftAlg, hNp, hL]; simp
    · rw [map_sub, pderiv_shiftAlg, hL, pderiv_linSum, map_sub, eval_zero_shiftAlg, eval_C,
        sub_self]
  have hL1 : L ∈ M8 ^ 1 := by
    rw [pow_one]
    exact Ideal.sum_mem _ fun u _ ↦ Ideal.mul_mem_left _ _ (X_mem_vars u)
  have hLe : L = C (m 0 + m 1 * a 1) * (X 7 - C (dpsi m (a 1)) * X v) := by
    have hd : m 1 * psiV m (a 1) + m 3 = -((m 0 + m 1 * a 1) * dpsi m (a 1)) := by
      rw [psiV, dpsi]; field_simp; ring
    rw [hL]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;>
    · rw [Fin.sum_univ_eight]
      simp [hN, nV, pderiv_X, hp, loPt]
      have e : (C (psiV m (a 1)) * C (m 1) + C (m 3) : MvPolynomial (Fin 8) K) =
          -(C (m 0 + m 1 * a 1) * C (dpsi m (a 1))) := by
        rw [← C_mul, ← C_mul, ← C_add, ← C_neg, ← hd]; ring_nf
      rw [e]; simp only [map_add, map_mul]; ring
  have hB7 : pderiv 7 Q2 = lamF l := by
    rw [hQ2def, ← hQ, ← jet, hJ, pderiv_mul]
    simp [lamF, pderiv_X, hv7]
  have key : C (m 0 + m 1 * a 1) * Q2 - pderiv 7 Q2 * L = 0 := by
    rw [hLe, hB7, hQ2def, ← hQ, ← jet, hJ]; ring
  have hsplit : shiftAlg p (gamV m v * R - pderiv 7 R * N) =
      (C (m 0 + m 1 * a 1) * Q2 - pderiv 7 Q2 * L) +
      (C (m 0 + m 1 * a 1) * (shiftAlg p R - Q2) + (shiftAlg p (gamV m v) - C (m 0 + m 1 * a 1)) * Q2 +
        (shiftAlg p (gamV m v) - C (m 0 + m 1 * a 1)) * (shiftAlg p R - Q2) -
        pderiv 7 Q2 * (shiftAlg p N - L) - (shiftAlg p (pderiv 7 R) - pderiv 7 Q2) * L -
        (shiftAlg p (pderiv 7 R) - pderiv 7 Q2) * (shiftAlg p N - L)) := by
    rw [map_sub, map_mul, map_mul]; ring
  rw [hsplit, key, zero_add]
  refine sub_mem (sub_mem (sub_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_
  · exact Ideal.mul_mem_left _ _ hP3
  · exact mul_mem_pow hγ1 hQ2
  · exact Ideal.mul_mem_left _ _ hP3
  · exact mul_mem_pow hA1 hN2'
  · exact mul_mem_pow hA2 hL1
  · exact Ideal.pow_le_pow_right (by norm_num) (mul_mem_pow hA2 hN2')

end Shift

/-! ## Lemma 56.4 for the level-one slot: `WFormV` -/

section Main

private theorem gamV_free {m : Fin 4 → K} {v k : Fin 8} (hk : k ≠ v) : k ∉ (gamV m v).vars :=
  notMem_vars_add (by rw [vars_C]; simp)
    (notMem_vars_mul' (by rw [vars_C]; simp) (by rw [vars_X]; simpa using hk))

private theorem delV_free {m : Fin 4 → K} {v k : Fin 8} (hk : k ≠ v) :
    k ∉ (C (m 2) + C (m 3) * X v : MvPolynomial (Fin 8) K).vars :=
  notMem_vars_add (by rw [vars_C]; simp)
    (notMem_vars_mul' (by rw [vars_C]; simp) (by rw [vars_X]; simpa using hk))

private theorem nV_free {m : Fin 4 → K} {v k : Fin 8} (hk : k ≠ v) (hk7 : k ≠ 7) :
    k ∉ (nV m v).vars :=
  notMem_vars_add (notMem_vars_mul' (gamV_free hk) (by rw [vars_X]; simpa using hk7))
    (delV_free hk)

private theorem aff_gamV (m : Fin 4 → K) (v : Fin 8) : Aff v (gamV m v) :=
  ⟨C (m 1), C (m 0), by rw [vars_C]; simp, by rw [vars_C]; simp, by rw [gamV]; ring⟩

private theorem aff_nV (m : Fin 4 → K) {v : Fin 8} (hv7 : v ≠ 7) : Aff v (nV m v) :=
  ⟨C (m 1) * X 7 + C (m 3), C (m 0) * X 7 + C (m 2),
    notMem_vars_add (notMem_vars_mul' (by rw [vars_C]; simp) (by rw [vars_X]; simpa using hv7))
      (by rw [vars_C]; simp),
    notMem_vars_add (notMem_vars_mul' (by rw [vars_C]; simp) (by rw [vars_X]; simpa using hv7))
      (by rw [vars_C]; simp), by rw [nV]; ring⟩

/-- **O2F-86q. Lemma 56.4 for a level-one slot** (characteristic zero): a single level-one support
`ℓ_a = X₇ − ψ′(a₁)X_v` gives `γ(X_v)·R = ∂₇R·N_v + (X_p − X_v)(X_q − X_v)·w`, `w ∈ D₂ ⊗ K[X₀]`. -/
theorem wFormV [CharZero K] : WFormV (K := K) := by
  intro R E m v hS _ hv ⟨g, hg, hgen⟩
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨-, c, hc, heD, heN⟩ := hS.psi
  have hR := hS.ma
  have hα := hS.ord.1
  have hD := hS.eD
  have hv7 : v ≠ 7 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> decide
  have hv0 : v ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> decide
  have htr := l1Trip_oth hv
  set i := (oth v).1
  set j := (oth v).2
  obtain ⟨hij, hic, hjc, hi4, hi5, hi6, hj4, hj5, hj6, hc4, hc5, hc6, hi0, hj0, hc0, hi7, hj7,
    hc7⟩ := htr.ne
  -- the generic point
  have hpt : ∀ a, eval a E.eD ≠ 0 → m 0 + m 1 * a 1 ≠ 0 ∧ E.exitAt a = psiV m (a 1) := by
    intro a ha
    have e : eval a E.eD = c * (m 0 + m 1 * a 1) := by rw [heD]; simp
    have hγ : m 0 + m 1 * a 1 ≠ 0 := fun h0 ↦ ha (by rw [e, h0, mul_zero])
    refine ⟨hγ, ?_⟩
    rw [ExitData.exitAt, e, heN, psiV]
    simp only [map_mul, map_add, eval_C, eval_X]
    field_simp
  have hg' : g * E.eD ≠ 0 := mul_ne_zero hg hD
  set W := gamV m v * R - pderiv 7 R * nV m v with hW
  have hjet : ∀ a, eval a (g * E.eD) ≠ 0 →
      eval (loPt (a 0) (a 1) (a 2) (psiV m (a 1))) W = 0 ∧
      (∀ k, eval (loPt (a 0) (a 1) (a 2) (psiV m (a 1))) (pderiv k W) = 0) ∧
      ∀ k l, eval (loPt (a 0) (a 1) (a 2) (psiV m (a 1))) (pderiv l (pderiv k W)) = 0 := by
    intro a ha
    rw [map_mul] at ha
    have hga : eval a g ≠ 0 := left_ne_zero_of_mul ha
    have hDa : eval a E.eD ≠ 0 := right_ne_zero_of_mul ha
    obtain ⟨hγ, hex⟩ := hpt a hDa
    exact eval_jet_of_shift_mem (shift_Wv_mem hR hα E m hv a hDa hγ hex _ (hgen a hga))
  have hlev : ∀ F : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ F.vars →
      (∀ a, eval a (g * E.eD) ≠ 0 → eval (loPt (a 0) (a 1) (a 2) (psiV m (a 1))) F = 0) →
      tauB i j v (tauB 4 5 6 F) = 0 := by
    intro F hF7 hF
    refine tauB_tauB_eq_zero_of_rename' htr
      (eq_zero_of_generic_level hg' (notMem_three_vars_rename_levelMap hF7)
        (fun a ↦ psiV m (a 1)) fun a ha ↦ ?_)
    rw [eval_rename, ← loPt_eq_zlev]
    exact hF a ha
  -- the shape of `W`
  have hA : ∀ k, Aff k R := fun k ↦ aff_of_degreeOf_le (hR k)
  have hWaff : ∀ k : Fin 8, k ≠ v → k ≠ 7 → Aff k W := by
    intro k hkv hk7
    rw [hW, mul_comm (pderiv 7 R)]
    exact aff_sub (aff_mul_free (gamV_free hkv) (hA k))
      (aff_mul_free (nV_free hkv hk7) (aff_pderiv 7 (hA k)))
  obtain ⟨hRe, hA7⟩ := (hA 7).eq
  have hWe : W = gamV m v * (R - X 7 * pderiv 7 R) -
      (C (m 2) + C (m 3) * X v) * pderiv 7 R := by rw [hW, nV, gamV]; ring
  have hB7 : (7 : Fin 8) ∉ (R - X 7 * pderiv 7 R).vars := by
    rw [show R - X 7 * pderiv 7 R = zs 7 R by linear_combination hRe]
    exact notMem_vars_zs_self 7 R
  have hW7 : (7 : Fin 8) ∉ W.vars := by
    rw [hWe]
    exact notMem_vars_sub (notMem_vars_mul' (gamV_free (Ne.symm hv7)) hB7)
      (notMem_vars_mul' (delV_free (Ne.symm hv7)) hA7)
  have hWv : W.degreeOf v ≤ 2 := by
    rw [hW]
    refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
    · exact (degreeOf_mul_le _ _ _).trans
        (by have := (aff_gamV m v).degreeOf_le; have := hR v; omega)
    · exact (degreeOf_mul_le _ _ _).trans
        (by have := (aff_pderiv 7 (hA v)).degreeOf_le; have := (aff_nV m hv7).degreeOf_le; omega)
  obtain ⟨w, hw, hWw⟩ := wform_core htr (hWaff i hic hi7) (hWaff j hjc hj7)
    (hWaff 4 hc4.symm (by decide)) (hWaff 5 hc5.symm (by decide)) (hWaff 6 hc6.symm (by decide))
    hW7 hWv (hlev W hW7 fun a ha ↦ (hjet a ha).1)
    (fun k ↦ hlev _ (notMem_vars_pderiv k hW7) fun a ha ↦ (hjet a ha).2.1 k)
    (fun k l ↦ hlev _ (notMem_vars_pderiv l (notMem_vars_pderiv k hW7))
      fun a ha ↦ (hjet a ha).2.2 k l)
  refine ⟨w, hw, ?_⟩
  have e : gamV m v * R = pderiv 7 R * nV m v + W := by rw [hW]; ring
  rw [gamV] at e
  rw [e, hWw]

end Main

end

end IntegrableSystems.CubeType.O2ConjS1
