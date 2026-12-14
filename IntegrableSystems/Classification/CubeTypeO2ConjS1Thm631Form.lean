module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm631

/-!
# Theorem 63.1: the slot form of Lemma 56.4 (`WSlotForm`, O2F-80)

Jet tower `docs/conjectures/o2-jet-tower.md` §56 (Lemma 56.4, tensor form), §63.

`W` free of `X₇`, of degree `≤ 1` in every slot except `X_s` and `≤ 2` in `X_s` (`s ∈ {4, 5, 6}`),
whose collapsed jets of order `≤ 2` vanish, is `Π_s·w` with `w ∈ K[X₀, …, X₃]`. The proof is the
mirror of `wform_core` (`CubeTypeO2ConjS1S18WForm`): Taylor-split `W` in the two other slots
`X_i, X_j` of the block `{4, 5, 6}` around `X_s`; the three remainders are affine in `X₁, X₂, X₃`
and have vanishing jets under the collapse of `X₁, X₂ ↦ X₃`, so they vanish (`block_zero`).

* `wSlotForm` (proved, any field): `WSlotForm`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2LevelIdeal

noncomputable section

variable {K : Type*} [Field K]

/-- The triples `(i, j, c)` of slots of block two, `c = s`. -/
def Slot3 (i j c : Fin 8) : Prop :=
  (i = 5 ∧ j = 6 ∧ c = 4) ∨ (i = 4 ∧ j = 6 ∧ c = 5) ∨ (i = 4 ∧ j = 5 ∧ c = 6)

private theorem Slot3.ne {i j c : Fin 8} (h : Slot3 i j c) :
    i ≠ j ∧ i ≠ c ∧ j ≠ c ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 3 ∧ c ≠ 1 ∧ c ≠ 2 ∧
      c ≠ 3 ∧ i ≠ 7 ∧ j ≠ 7 ∧ c ≠ 7 := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide

private theorem tauB_sub {i j c : Fin 8} (h : Slot3 i j c) :
    tauB 4 5 6 (X i - X c : MvPolynomial (Fin 8) K) = 0 ∧
      tauB 4 5 6 (X j - X c : MvPolynomial (Fin 8) K) = 0 := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp [tauB, Function.update]

/-- `tauB 4 5 6` is injective on polynomials free of `X_i, X_j`, with left inverse the renaming
`X₆ ↦ X_c`. -/
private theorem rename_tauB {i j c : Fin 8} (h : Slot3 i j c) {p : MvPolynomial (Fin 8) K}
    (hi : i ∉ p.vars) (hj : j ∉ p.vars) :
    rename (Equiv.swap (6 : Fin 8) c) (tauB 4 5 6 p) = p := by
  have := hom_congr_vars
    (f₁ := ((rename (Equiv.swap (6 : Fin 8) c)).comp (tauB 4 5 6) :
      MvPolynomial (Fin 8) K →ₐ[K] _).toRingHom)
    (f₂ := RingHom.id _) (p₁ := p) (p₂ := p) (RingHom.ext fun r ↦ by simp)
    (fun u hu _ ↦ by
      have hui : u ≠ i := fun e ↦ hi (e ▸ hu)
      have huj : u ≠ j := fun e ↦ hj (e ▸ hu)
      revert hui huj
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        fin_cases u <;> intro hui huj <;>
        simp_all [tauB, Function.update, Equiv.swap_apply_def]) rfl
  simpa using this

private theorem tauB123_rename {c : Fin 8} (hc : c = 4 ∨ c = 5 ∨ c = 6)
    (p : MvPolynomial (Fin 8) K) :
    tauB 1 2 3 (rename (Equiv.swap (6 : Fin 8) c) p) =
      rename (Equiv.swap (6 : Fin 8) c) (tauB 1 2 3 p) := by
  have key : ((tauB 1 2 3).comp (rename (Equiv.swap (6 : Fin 8) c)) :
      MvPolynomial (Fin 8) K →ₐ[K] _) =
      (rename (Equiv.swap (6 : Fin 8) c)).comp (tauB 1 2 3) := by
    apply MvPolynomial.algHom_ext
    intro u
    rcases hc with rfl | rfl | rfl <;>
      fin_cases u <;> simp [tauB, Function.update, Equiv.swap_apply_def]
  exact AlgHom.congr_fun key p

/-- Untangling the two collapses on a polynomial free of `X_i, X_j`. -/
private theorem untangle {i j c : Fin 8} (h : Slot3 i j c) {p : MvPolynomial (Fin 8) K}
    (hi : i ∉ p.vars) (hj : j ∉ p.vars) (hp : tauB 1 2 3 (tauB 4 5 6 p) = 0) :
    tauB 1 2 3 p = 0 := by
  have hc : c = 4 ∨ c = 5 ∨ c = 6 := by
    rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp
  have e := rename_tauB h hi hj
  have := tauB123_rename hc (tauB 4 5 6 p)
  rw [hp, map_zero] at this
  rw [e] at this
  exact this

/-- Taylor split of `p`, affine in `X_i`, around `X_c`. -/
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

private theorem sub_X_ne_zero {i c : Fin 8} (hic : i ≠ c) :
    (X i - X c : MvPolynomial (Fin 8) K) ≠ 0 :=
  fun h ↦ by have := degreeOf_sub_X (K := K) hic; rw [h, degreeOf_zero] at this; omega

/-- A remainder affine in `X₁, X₂, X₃` and free of `X_i, X_j`, whose jets vanish after the collapse
of both blocks, is zero. -/
private theorem blockz {i j c : Fin 8} (h : Slot3 i j c) {F u w d : MvPolynomial (Fin 8) K}
    (hdi : i ∉ d.vars) (hdj : j ∉ d.vars) (hF : F = (X i - X c) * u + (X j - X c) * w + d)
    (a1 : Aff 1 d) (a2 : Aff 2 d) (a3 : Aff 3 d) (h0 : tauB 1 2 3 (tauB 4 5 6 F) = 0)
    (h1 : tauB 1 2 3 (tauB 4 5 6 (pderiv 1 F)) = 0)
    (h2 : tauB 1 2 3 (tauB 4 5 6 (pderiv 2 F)) = 0) : d = 0 := by
  obtain ⟨hij, hic, hjc, hi1, hi2, hi3, hj1, hj2, hj3, hc1, hc2, hc3⟩ := h.ne
  obtain ⟨t1, t2⟩ := tauB_sub (K := K) h
  have coll : ∀ F' u' w' d' : MvPolynomial (Fin 8) K,
      F' = (X i - X c) * u' + (X j - X c) * w' + d' → tauB 4 5 6 F' = tauB 4 5 6 d' := by
    intro F' u' w' d' hF'
    rw [hF']; simp only [map_add, map_mul, t1, t2, zero_mul, zero_add]
  have hk : ∀ k : Fin 8, k ≠ i → k ≠ j → k ≠ c →
      pderiv k F = (X i - X c) * pderiv k u + (X j - X c) * pderiv k w + pderiv k d := by
    intro k hki hkj hkc
    rw [hF]
    simp only [map_add, map_sub, pderiv_mul, pderiv_X_of_ne hki.symm, pderiv_X_of_ne hkj.symm,
      pderiv_X_of_ne hkc.symm, sub_self, zero_mul, zero_add]
  rw [coll F u w d hF] at h0
  rw [coll _ _ _ _ (hk 1 hi1.symm hj1.symm hc1.symm)] at h1
  rw [coll _ _ _ _ (hk 2 hi2.symm hj2.symm hc2.symm)] at h2
  exact block_zero (i := 1) (j := 2) (c := 3) (by decide) (by decide) (by decide) a1 a2 a3
    (untangle h hdi hdj h0) (untangle h (notMem_vars_pderiv 1 hdi) (notMem_vars_pderiv 1 hdj) h1)
    (untangle h (notMem_vars_pderiv 2 hdi) (notMem_vars_pderiv 2 hdj) h2)

/-- **Lemma 56.4, slot form, one slot.** -/
theorem wslot_core {i j c : Fin 8} (h : Slot3 i j c) {W : MvPolynomial (Fin 8) K}
    (hi : Aff i W) (hj : Aff j W) (h1 : Aff 1 W) (h2 : Aff 2 W) (h3 : Aff 3 W)
    (h7 : (7 : Fin 8) ∉ W.vars) (hc : W.degreeOf c ≤ 2)
    (H0 : tauB 1 2 3 (tauB 4 5 6 W) = 0) (H1 : ∀ k, tauB 1 2 3 (tauB 4 5 6 (pderiv k W)) = 0)
    (H2 : ∀ k l, tauB 1 2 3 (tauB 4 5 6 (pderiv l (pderiv k W))) = 0) :
    ∃ w : MvPolynomial (Fin 8) K, (∀ v : Fin 8, 3 < v → v ∉ w.vars) ∧
      W = (X i - X c) * (X j - X c) * w := by
  obtain ⟨hij, hic, hjc, hi1, hi2, hi3, hj1, hj2, hj3, hc1, hc2, hc3, hi7, hj7, hc7⟩ := h.ne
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
  have fP1i : i ∉ P1.vars := notMem_vars_pderiv j hPi
  have fP1j : j ∉ P1.vars := hPj.eq.2
  have fP0i : i ∉ P0.vars := sb_free hic hPi
  have fP0j : j ∉ P0.vars := sb_self hjc hPj
  have fQ1i : i ∉ Q1.vars := notMem_vars_pderiv j hQi
  have fQ1j : j ∉ Q1.vars := hQj.eq.2
  have fQ0i : i ∉ Q0.vars := sb_free hic hQi
  have fQ0j : j ∉ Q0.vars := sb_self hjc hQj
  have aff3 : ∀ k : Fin 8, i ≠ k → j ≠ k → c ≠ k → Aff k W →
      Aff k P0 ∧ Aff k Q1 ∧ Aff k Q0 := fun k hik hjk hck hk ↦
    ⟨sb_aff hjk hck (aff_pderiv i hk), aff_pderiv j (sb_aff hik hck hk),
      sb_aff hjk hck (sb_aff hik hck hk)⟩
  obtain ⟨a1P0, a1Q1, a1Q0⟩ := aff3 1 hi1 hj1 hc1 h1
  obtain ⟨a2P0, a2Q1, a2Q0⟩ := aff3 2 hi2 hj2 hc2 h2
  obtain ⟨a3P0, a3Q1, a3Q0⟩ := aff3 3 hi3 hj3 hc3 h3
  have dW : W = (X i - X c) * P + (X j - X c) * Q1 + Q0 := by rw [eW, eQ]; ring
  have zQ0 : Q0 = 0 := blockz h fQ0i fQ0j dW a1Q0 a2Q0 a3Q0 H0 (H1 1) (H1 2)
  have dP : pderiv i W = (X i - X c) * 0 + (X j - X c) * P1 + P0 := by rw [← hP, eP]; ring
  have zP0 : P0 = 0 := blockz h fP0i fP0j dP a1P0 a2P0 a3P0 (H1 i) (H2 i 1) (H2 i 2)
  have dQ : pderiv j W = (X i - X c) * P1 + (X j - X c) * 0 + Q1 := by
    conv_lhs => rw [eW]
    rw [map_add, pderiv_mul, map_sub, pderiv_X_of_ne hij, pderiv_X_of_ne hjc.symm]
    ring
  have zQ1 : Q1 = 0 := blockz h fQ1i fQ1j dQ a1Q1 a2Q1 a3Q1 (H1 j) (H2 j 1) (H2 j 2)
  have eW' : W = (X i - X c) * (X j - X c) * P1 := by
    rw [eW, eP, eQ, zP0, zQ1, zQ0]; ring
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
  have fP17 : (7 : Fin 8) ∉ P1.vars := notMem_vars_pderiv j (notMem_vars_pderiv i h7)
  refine ⟨P1, fun u hu ↦ ?_, eW'⟩
  intro hu'
  have hvars : u ≠ i ∧ u ≠ j ∧ u ≠ c ∧ u ≠ 7 :=
    ⟨fun e ↦ fP1i (e ▸ hu'), fun e ↦ fP1j (e ▸ hu'), fun e ↦ fP1c (e ▸ hu'),
      fun e ↦ fP17 (e ▸ hu')⟩
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    fin_cases u <;> revert hvars hu <;> decide

/-- **`WSlotForm`** (any field). -/
theorem wSlotForm : WSlotForm (K := K) := by
  intro s hs W h7 hdeg hs2 H0 H1 H2
  have hA : ∀ v : Fin 8, v ≠ s → v ≠ 7 → Aff v W := fun v h1 h2 ↦
    aff_of_degreeOf_le (hdeg v h1 h2)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  have key : ∀ {i j : Fin 8}, Slot3 i j s → ∃ w : MvPolynomial (Fin 8) K,
      (∀ v : Fin 8, 3 < v → v ∉ w.vars) ∧ W = slotQuad s * w := by
    intro i j hT
    obtain ⟨hij, hic, hjc, hi1, hi2, hi3, hj1, hj2, hj3, hc1, hc2, hc3, hi7, hj7, hc7⟩ := hT.ne
    have hsq : (slotQuad s : MvPolynomial (Fin 8) K) = (X i - X s) * (X j - X s) := by
      rcases hT with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [slotQuad]
    obtain ⟨w, hw, e⟩ := wslot_core hT (hA i hic hi7) (hA j hjc hj7) (hA 1 hc1.symm (by decide))
      (hA 2 hc2.symm (by decide)) (hA 3 hc3.symm (by decide)) h7 hs2 H0 H1 H2
    exact ⟨w, hw, by rw [hsq, e]⟩
  rcases hs with rfl | rfl | rfl
  · exact key (i := 5) (j := 6) (Or.inl ⟨rfl, rfl, rfl⟩)
  · exact key (i := 4) (j := 6) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  · exact key (i := 4) (j := 5) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

end

end IntegrableSystems.CubeType.O2ConjS1
