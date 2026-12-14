module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16LC
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lin56g

/-!
# S1.6: Theorem 57.1, case (L), off the singular sub-branches (`Thm57LReg`; O2F-81, lane L50)

Jet tower `docs/conjectures/o2-jet-tower.md` §57, Theorem 57.1 (L).

* The supports: outside `E₄` at most one level-one `λ_v ≡ 0`, and (not (C)) at most one level-two
  `λ_s ≡ 0`; `linAt_of_lowLin`, `linAt_up` give `R_a = λ_a·(X₇ − ε₀X₀ − ε₁X_v − ε₂X_s)` at generic `a`
  and at the upper point `a′`.
* `GenPt R E v s a`: the generic point (finite exits at `a`, `a′`, the zero patterns of `λ` at `a` and
  `a′` are `Z_lo` and `Z_up`, `LinAt` at `a` and `a′`).
* **`thm57LReg`** (characteristic zero): `Thm57LReg`. `ε₁ ≡ ε₂ ≡ 0` is the hypothesis of Lemma 56.3;
  `ε₁ ≢ 0` contradicts `pointV` and Lemma 56.5; `ε₁ ≡ 0`, `ε₂ ≢ 0` gives by `pointS` and Lemma 56.5
  `e = φ(a₂)`, the hypotheses of Theorem 63.1.
* **`s1_6_of_L`**: `S1_6` from `Thm55Excl`, `Thm57U`, `Prop63_2R`, `Prop63_3R`, `Thm63_1` (with
  `thm57LReg` and `lemma56_3g`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

local notation "R3" => MvPolynomial (Fin 3) K

/-! ## Pointwise algebra -/

private theorem s16ld_bRule_single (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) (w : Fin 8) :
    eval (Pi.single w 1) (bRule l e κ) = 0 := by
  fin_cases w <;> simp [bRule] <;> ring

/-- A linear rule equal to a `bRule` has no squares: `c_w λ_w = 0`. -/
theorem cvec_mul_lam6 {l : Fin 4 → K} {e : Fin 3 → K} {κ : Fin 2 → Fin 2 → K} {e0 : K}
    {c : Fin 6 → K} (h : bRule l e κ = linRule l e0 c) (k : Fin 6) : c k * lam6 l k = 0 := by
  have hw : ∀ w : Fin 8, eval (Pi.single w 1) (linRule l e0 c) = 0 := fun w ↦ by
    rw [← h, s16ld_bRule_single]
  have := hw (Fin.succ (Fin.castSucc k))
  fin_cases k <;> simp [linRule, linL56, lamLin, lam6] at this ⊢ <;> grind

theorem linRule_eq_bRule_zero (l : Fin 4 → K) (e : Fin 3 → K) (v s : Fin 3) (h1 : e 1 = 0)
    (h2 : e 2 = 0) : linRule l (e 0) (cvec v s (e 1) (e 2)) = bRule l e 0 := by
  rw [h1, h2]
  have hc : cvec v s (0 : K) 0 = 0 := by
    funext k; fin_cases v <;> fin_cases s <;> fin_cases k <;> simp [cvec]
  rw [hc]
  simp [linRule, linL56, lamLin, bRule, h1, h2]
  ring

theorem linRule_eq_slot (l : Fin 4 → K) (v s : Fin 3) (e2 : K) :
    linRule l 0 (cvec v s 0 e2) = (X 7 - C e2 * X (![4, 5, 6] s)) * lamLin l := by
  fin_cases v <;> fin_cases s <;> simp [linRule, linL56, cvec] <;> ring

/-! ## The generic point -/

section Gen

variable {R : MvPolynomial (Fin 8) K}

/-- The generic point of Theorem 57.1 (L). -/
def GenPt (R : MvPolynomial (Fin 8) K) (E : ExitData R) (v s : Fin 3) (a : Fin 3 → K) : Prop :=
  eval a E.eD ≠ 0 ∧ eval (E.upA a) E.eD ≠ 0 ∧
    (∀ k : Fin 6, E.ZLo ((![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 8) k) ↔ lam6 (E.lamAt a) k = 0) ∧
    (∀ k : Fin 6, E.ZUp ((![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 8) k) ↔
      lam6 (E.lamAt (E.upA a)) k = 0) ∧
    LinAt R E v s a ∧ LinAt R E v s (E.upA a)

private theorem s16ld_mem (k : Fin 6) :
    (![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 8) k ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) := by
  fin_cases k <;> decide

open Classical in
theorem genPt [CharZero K] (hR : PolyMA R) (hα : TypeAlpha R) (hC : ¬ SubC R) (E : ExitData R)
    (hD : E.eD ≠ 0) (hL : LowLin R E) (v s : Fin 3)
    (hv : ∀ k : Fin 3, k ≠ v → E.lam (![1, 2, 3] k) ≠ 0)
    (hs : ∀ k : Fin 3, k ≠ s → E.lam (![4, 5, 6] k) ≠ 0) : Generic3 (GenPt R E v s) := by
  have hLA := linAt_of_lowLin hR hα hC E hD hL v s hv hs
  obtain ⟨g2, hg2, h2⟩ := linAt_up E hD hLA
  obtain ⟨g1, hg1, h1⟩ := hLA
  set S : Finset (Fin 8) := {1, 2, 3, 4, 5, 6}
  set F : R3 := E.eD * ∏ w ∈ S.filter (fun w ↦ aeval E.upPt (E.lam w) ≠ 0), E.lam w with hFd
  have hF0 : aeval E.upPt F ≠ 0 := by
    rw [hFd, map_mul, map_prod]
    exact mul_ne_zero (aeval_upPt_eD_ne_zero E hD)
      (Finset.prod_ne_zero_iff.mpr fun v hv ↦ (Finset.mem_filter.mp hv).2)
  obtain ⟨g3, hg3, hgen⟩ := exists_generic_exit E hD F hF0
  refine ⟨g1 * g2 * g3 * E.gLam, mul_ne_zero (mul_ne_zero (mul_ne_zero hg1 hg2) hg3)
    (E.gLam_ne hD), fun a ha ↦ ?_⟩
  simp only [map_mul] at ha
  have ha1 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
  have ha2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
  have ha3 := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
  obtain ⟨hDa, hlo⟩ := E.eval_gLam (right_ne_zero_of_mul ha)
  obtain ⟨-, hFa⟩ := hgen a ha3
  rw [hFd, map_mul, map_prod] at hFa
  have hDu : eval (E.upA a) E.eD ≠ 0 := left_ne_zero_of_mul hFa
  have hup : ∀ w ∈ S, aeval E.upPt (E.lam w) ≠ 0 → eval (E.upA a) (E.lam w) ≠ 0 :=
    fun w hw hw0 ↦ Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hFa) w
      (Finset.mem_filter.mpr ⟨hw, hw0⟩)
  refine ⟨hDa, hDu, fun k ↦ ?_, fun k ↦ ?_, h1 a ha1, h2 a ha2⟩
  · rw [lam6_lamAt E hα a hDa, ExitData.lamPt, ExitData.ZLo]
    constructor
    · intro h; rw [h, map_zero, mul_zero]
    · intro h
      by_contra h0
      exact mul_ne_zero hDa (hlo _ (s16ld_mem k) h0) h
  · rw [lam6_lamAt E hα _ hDu, ExitData.lamPt, ExitData.ZUp]
    constructor
    · intro h
      rw [show E.upA a = ![a 1, a 2, E.exitAt a] from rfl, eval_exit_eq_zero_of_aeval E hD h a hDa,
        mul_zero]
    · intro h
      by_contra h0
      exact mul_ne_zero hDu (hup _ (s16ld_mem k) h0) h

end Gen

/-! ## Consequences at the generic point -/

section AtPt

variable {R : MvPolynomial (Fin 8) K} {E : ExitData R} {v s : Fin 3} {a : Fin 3 → K}

private theorem s16ld_eq {P : Fin 8 → Prop} {Q : Fin 6 → Prop} {S : Finset (Fin 8)}
    (hZ : ∀ k, P ((![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 8) k) ↔ Q k)
    (h : ∀ k, Q k ↔ (![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 8) k ∈ S) :
    ∀ w ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), P w ↔ w ∈ S := by
  intro w hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [(hZ 0).trans (h 0), (hZ 1).trans (h 1), (hZ 2).trans (h 2), (hZ 3).trans (h 3),
    (hZ 4).trans (h 4), (hZ 5).trans (h 5)]

theorem sigma13_of (hg : GenPt R E v s a) (h : PSig13 (E.lamAt a) (E.lamAt (E.upA a))) :
    E.Sigma13 := by
  obtain ⟨-, -, hZL, hZU, -⟩ := hg
  rcases h with ⟨hu, hl | hl⟩ | ⟨hu, hl | hl⟩
  · exact Or.inl ⟨s16ld_eq hZU hu, Or.inl (s16ld_eq hZL hl)⟩
  · exact Or.inl ⟨s16ld_eq hZU hu, Or.inr (s16ld_eq hZL hl)⟩
  · exact Or.inr ⟨s16ld_eq hZU hu, Or.inl (s16ld_eq hZL hl)⟩
  · exact Or.inr ⟨s16ld_eq hZU hu, Or.inr (s16ld_eq hZL hl)⟩

theorem sigma46_of (hg : GenPt R E v s a) (h : PSig46 (E.lamAt a) (E.lamAt (E.upA a))) :
    E.Sigma46 := by
  obtain ⟨-, -, hZL, hZU, -⟩ := hg
  rcases h with ⟨hu, hl | hl⟩ | ⟨hu, hl | hl⟩
  · exact Or.inl ⟨s16ld_eq hZU hu, Or.inl (s16ld_eq hZL hl)⟩
  · exact Or.inl ⟨s16ld_eq hZU hu, Or.inr (s16ld_eq hZL hl)⟩
  · exact Or.inr ⟨s16ld_eq hZU hu, Or.inl (s16ld_eq hZL hl)⟩
  · exact Or.inr ⟨s16ld_eq hZU hu, Or.inr (s16ld_eq hZL hl)⟩

theorem GenPt.sub (hg : GenPt R E v s a) (k : Fin 6) :
    lam6 (E.lamAt a) k = 0 → lam6 (E.lamAt (E.upA a)) k = 0 := fun h ↦ by
  obtain ⟨-, -, hZL, hZU, -⟩ := hg
  refine (hZU k).mp ?_
  have h0 : E.lam _ = 0 := (hZL k).mpr h
  rw [ExitData.ZUp, h0, map_zero]

theorem GenPt.up_ne (hg : GenPt R E v s a)
    (hz : ¬ ∀ w ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), E.ZUp w) : E.lamAt (E.upA a) ≠ 0 := by
  obtain ⟨-, -, -, hZU, -⟩ := hg
  intro h0
  apply hz
  intro w hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [(hZU 0).mpr (by rw [h0]; simp [lam6]), (hZU 1).mpr (by rw [h0]; simp [lam6]),
    (hZU 2).mpr (by rw [h0]; simp [lam6]), (hZU 3).mpr (by rw [h0]; simp [lam6]),
    (hZU 4).mpr (by rw [h0]; simp [lam6]), (hZU 5).mpr (by rw [h0]; simp [lam6])]

/-- The hypotheses of `pointV`, `pointS` at the generic point. -/
theorem GenPt.data [CharZero K] (hS : S16Setting R E) (hv : ∀ k : Fin 3, k ≠ v → E.lam (![1, 2, 3] k) ≠ 0)
    (hs : ∀ k : Fin 3, k ≠ s → E.lam (![4, 5, 6] k) ≠ 0) (hg : GenPt R E v s a) :
    E.lamAt a ≠ 0 ∧ E.lamAt (E.upA a) ≠ 0 ∧
    (∀ k : Fin 3, k ≠ v → lam6 (E.lamAt a) (Fin.castLE (by norm_num) k) ≠ 0) ∧
    (∀ k : Fin 3, k ≠ s → lam6 (E.lamAt a) (Fin.natAdd 3 k) ≠ 0) ∧
    (∀ k, cvec v s (E.exitGrad a 1) (E.exitGrad a 2) k * lam6 (E.lamAt a) k = 0) ∧
    (∀ k, cvec v s (E.exitGrad (E.upA a) 1) (E.exitGrad (E.upA a) 2) k *
      lam6 (E.lamAt (E.upA a)) k = 0) ∧
    PairConsAll (linRule (E.lamAt a) (E.exitGrad a 0) (cvec v s (E.exitGrad a 1) (E.exitGrad a 2)))
      (linRule (E.lamAt (E.upA a)) (E.exitGrad (E.upA a) 0)
        (cvec v s (E.exitGrad (E.upA a) 1) (E.exitGrad (E.upA a) 2))) := by
  have hα : TypeAlpha R := hS.ord.1
  have hup := hg.up_ne hS.zup
  obtain ⟨hDa, hDu, hZL, hZU, hLa, hLu⟩ := hg
  refine ⟨?_, hup, fun k hk ↦ ?_, fun k hk ↦ ?_, ?_, ?_, ?_⟩
  · intro h0
    rcases lam45_of_notSubC E hS.notC with h4 | h5
    · exact h4 ((hZL 3).mpr (by rw [h0]; simp [lam6]))
    · exact h5 ((hZL 4).mpr (by rw [h0]; simp [lam6]))
  · intro h0
    have := hv k hk
    fin_cases k
    · exact this ((hZL 0).mpr h0)
    · exact this ((hZL 1).mpr h0)
    · exact this ((hZL 2).mpr h0)
  · intro h0
    have := hs k hk
    fin_cases k
    · exact this ((hZL 3).mpr h0)
    · exact this ((hZL 4).mpr h0)
    · exact this ((hZL 5).mpr h0)
  · obtain ⟨κ, hκ⟩ := (hess_eq_bRule hS.ma hα E a hDa).2
    exact cvec_mul_lam6 (hκ.symm.trans hLa)
  · obtain ⟨κ, hκ⟩ := (hess_eq_bRule hS.ma hα E (E.upA a) hDu).2
    exact cvec_mul_lam6 (hκ.symm.trans hLu)
  · have h := pairConsAll_at hS.ma hS.ga hα E a hDa hDu
    have e : upJet R E a = lowJet R E (E.upA a) := rfl
    rw [e, hLu, hLa] at h
    exact h

end AtPt

/-! ## Theorem 57.1 (L) -/

section Main

variable [CharZero K]

private theorem s16ld_grad_zero {R : MvPolynomial (Fin 8) K} (E : ExitData R) {i : Fin 3}
    (h : E.epsP i = 0) (b : Fin 3 → K) (hb : eval b E.eD ≠ 0) : E.exitGrad b i = 0 := by
  rw [E.exitGrad_eq b hb, h, map_zero, zero_div]

private theorem s16ld_grad_ne {R : MvPolynomial (Fin 8) K} (E : ExitData R) {i : Fin 3}
    {b : Fin 3 → K} (h : eval b (E.epsP i) ≠ 0) (hb : eval b E.eD ≠ 0) : E.exitGrad b i ≠ 0 := by
  rw [E.exitGrad_eq b hb]; exact div_ne_zero h (pow_ne_zero _ hb)

/-- **Theorem 57.1, case (L), off the singular sub-branches.** -/
theorem thm57LReg : Thm57LReg (K := K) := by
  intro R E hS hE4 h13 h46 hLow
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hα : TypeAlpha R := hS.ord.1
  have hD := hS.eD
  obtain ⟨a0, ha0⟩ : ∃ a, eval a E.eD ≠ 0 := by
    by_contra h
    push Not at h
    exact hD (MvPolynomial.funext fun a ↦ by simp [h a])
  have h3p := lam_three E hα a0 ha0
  have h6p := lam_six E hα a0 ha0
  -- the supports
  obtain ⟨v, hv⟩ : ∃ v : Fin 3, ∀ k : Fin 3, k ≠ v → E.lam (![1, 2, 3] k) ≠ 0 := by
    by_cases l1 : E.lam 1 = 0
    · have l2 : E.lam 2 ≠ 0 := fun l2 ↦ hE4 (by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact l1
        · exact l2
        · show E.lam 3 = 0; rw [h3p, l1, l2]; ring)
      refine ⟨0, fun k hk ↦ ?_⟩
      fin_cases k
      · exact absurd rfl hk
      · exact l2
      · simp only [Fin.reduceFinMk, Matrix.cons_val]; rw [h3p, l1]; simpa using l2
    by_cases l2 : E.lam 2 = 0
    · refine ⟨1, fun k hk ↦ ?_⟩
      fin_cases k
      · exact l1
      · exact absurd rfl hk
      · simp only [Fin.reduceFinMk, Matrix.cons_val]; rw [h3p, l2]; simpa using l1
    · refine ⟨2, fun k hk ↦ ?_⟩
      fin_cases k
      · exact l1
      · exact l2
      · exact absurd rfl hk
  obtain ⟨s, hs⟩ : ∃ s : Fin 3, ∀ k : Fin 3, k ≠ s → E.lam (![4, 5, 6] k) ≠ 0 := by
    have h45 := lam45_of_notSubC E hS.notC
    by_cases l4 : E.lam 4 = 0
    · have l5 := h45.resolve_left (not_not.mpr l4)
      refine ⟨0, fun k hk ↦ ?_⟩
      fin_cases k
      · exact absurd rfl hk
      · exact l5
      · simp only [Fin.reduceFinMk, Matrix.cons_val]; rw [h6p, l4]; simpa using l5
    by_cases l5 : E.lam 5 = 0
    · refine ⟨1, fun k hk ↦ ?_⟩
      fin_cases k
      · exact l4
      · exact absurd rfl hk
      · simp only [Fin.reduceFinMk, Matrix.cons_val]; rw [h6p, l5]; simpa using l4
    · refine ⟨2, fun k hk ↦ ?_⟩
      fin_cases k
      · exact l4
      · exact l5
      · exact absurd rfl hk
  obtain ⟨g, hg, hgen⟩ := genPt hS.ma hα hS.notC E hD hLow v s hv hs
  by_cases w1 : E.epsP 1 = 0
  · by_cases w2 : E.epsP 2 = 0
    · -- `ε₁ ≡ ε₂ ≡ 0`: Lemma 56.3
      left
      refine ⟨g, hg, fun a ha ↦ ?_⟩
      obtain ⟨hDa, -, -, -, hLa, -⟩ := hgen a ha
      have e1 := s16ld_grad_zero E w1 a hDa
      have e2 := s16ld_grad_zero E w2 a hDa
      refine ⟨e1, e2, ?_⟩
      rw [hLa]
      exact linRule_eq_bRule_zero _ _ v s e1 e2
    · -- `ε₁ ≡ 0`, `ε₂ ≢ 0`: Theorem 63.1
      right
      have hup : Generic3 (fun a : Fin 3 → K ↦ E.exitGrad ![a 1, a 2, E.exitAt a] 0 = 0 ∧
          E.exitGrad ![a 1, a 2, E.exitAt a] 1 = 0) := by
        refine ⟨g * E.epsP 2, mul_ne_zero hg w2, fun a ha ↦ ?_⟩
        rw [map_mul] at ha
        have hga := hgen a (left_ne_zero_of_mul ha)
        obtain ⟨hl, hm, -, hls, hc, hc', hX⟩ := hga.data hS hv hs
        obtain ⟨hDa, hDu, -, -, -, -⟩ := id hga
        have e1 := s16ld_grad_zero E w1 a hDa
        have e2 := s16ld_grad_ne E (right_ne_zero_of_mul ha) hDa
        rw [e1] at hc hX
        exact ⟨pointS v s hl hm hls hc hc' hga.sub e2 (fun h ↦ h46 (sigma46_of hga h)) hX,
          s16ld_grad_zero E w1 _ hDu⟩
      obtain ⟨p0N, p0D, p1N, p1D⟩ := lemma56_5 R E hD hup
      have w0 : E.epsP 0 = 0 := by simp [ExitData.epsP, p0N, p0D]
      refine ⟨![4, 5, 6] s, by fin_cases s <;> decide, p0N, p0D, p1N, p1D, fun h ↦ w2 ?_, g, hg,
        fun a ha ↦ ?_⟩
      · simp only [ExitData.epsP]; linear_combination -h
      · obtain ⟨hDa, -, -, -, hLa, -⟩ := hgen a ha
        rw [hLa, s16ld_grad_zero E w0 a hDa, s16ld_grad_zero E w1 a hDa]
        exact linRule_eq_slot _ v s _
  · -- `ε₁ ≢ 0`: contradiction with Lemma 56.5
    exfalso
    have hup : Generic3 (fun a : Fin 3 → K ↦ E.exitGrad ![a 1, a 2, E.exitAt a] 0 = 0 ∧
        E.exitGrad ![a 1, a 2, E.exitAt a] 1 = 0) := by
      refine ⟨g * E.epsP 1, mul_ne_zero hg w1, fun a ha ↦ ?_⟩
      rw [map_mul] at ha
      have hga := hgen a (left_ne_zero_of_mul ha)
      obtain ⟨hl, hm, hlv, -, hc, hc', hX⟩ := hga.data hS hv hs
      obtain ⟨hDa, -, -, -, -, -⟩ := id hga
      have e1 := s16ld_grad_ne E (right_ne_zero_of_mul ha) hDa
      exact pointV v s hl hm hlv hc hc' hga.sub e1 (fun h ↦ h13 (sigma13_of hga h))
        (fun h ↦ h46 (sigma46_of hga h)) hX
    obtain ⟨-, -, p1N, p1D⟩ := lemma56_5 R E hD hup
    exact w1 (by simp [ExitData.epsP, p1N, p1D])

/-- **S1.6 from its remaining named steps** (`Thm57LReg` and `Lemma56_3g` discharged). -/
theorem s1_6_of_L (h55 : Thm55Excl (K := K)) (hU : Thm57U (K := K)) (h632 : Prop63_2R (K := K))
    (h633 : Prop63_3R (K := K)) (h631 : Thm63_1 (K := K)) : S1_6 (K := K) :=
  s1_6_of h55 hU thm57LReg h632 h633 lemma56_3g h631

end Main

end

end IntegrableSystems.CubeType.O2ConjS1
