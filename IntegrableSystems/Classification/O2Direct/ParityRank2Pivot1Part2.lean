module

public import IntegrableSystems.Classification.O2Direct.ParityRank2Pivot1Part1

/-!
# Additive obstructions and linear classification

Part 2 of `ParityRank2Pivot1`. Helpers live in `ParityRank2Pivot1Proof`; the original public theorem
retains its namespace and signature.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial Matrix
open ParityPencil ParityPencilData CornerReversal O2ListLevelTwist HomRedFactor O2Thm5Statement

noncomputable section

variable {K : Type*} [Field K]

namespace ParityRank2Pivot1Proof

/-! ## 3. Consequences of Step 4: killing `Add × Mul` and reducing `m` -/

theorem pderivFrac_mobRat8_X0 (h : K × K × K × K) (hg : gdet h ≠ 0) :
    pderivFrac 0 (mobRat8 h (toRat (X 0))) ≠ 0 := by
  have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
  have hden : algebraMap K (RatF (Fin 8) K) h.2.2.1 * toRat (X 0) + algebraMap K (RatF (Fin 8) K) h.2.2.2 ≠ 0 := by
    intro h0
    have hpol : C h.2.2.1 * X 0 + C h.2.2.2 = (0 : MvPolynomial (Fin 8) K) :=
      toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero, htoC, htoC]; exact h0)
    have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hpol
    have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (1 : K))) hpol
    simp at e0 e1; exact hg (by simp [gdet, e0, show h.2.2.1 = 0 by linear_combination e1 - e0])
  intro hz
  simp only [mobRat8, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
    pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, zero_mul, mul_one, zero_add, add_zero] at hz
  have hnum := (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero 2 hden)
  have hd : algebraMap K (RatF (Fin 8) K) (gdet h) = 0 := by
    simp only [gdet, map_sub, map_mul]; linear_combination hnum
  exact hg ((algebraMap K (RatF (Fin 8) K)).injective (hd.trans (map_zero _).symm))

theorem pderivFrac_free_of_vars_sub3 {Q : MvPolynomial (Fin 8) K}
    (hQv : Q.vars ⊆ {4, 5, 6}) (j : Fin 8) (hj : j ∉ ({4, 5, 6} : Finset (Fin 8))) :
    pderivFrac j (toRat Q) = 0 := by
  rw [pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars (fun hm ↦ hj (hQv hm)), toRat_zero]

theorem pderivFrac_mobRat8_X0_free (h : K × K × K × K) {j : Fin 8} (hj : j ≠ 0) :
    pderivFrac j (mobRat8 h (toRat (X 0))) = 0 := by
  simp only [mobRat8, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
    pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hj.symm, toRat_zero,
    zero_mul, mul_zero, add_zero, sub_self, zero_div]

theorem mobRat8_den_ne_of_nonconst {m : K × K × K × K} (hm : gdet m ≠ 0)
    {t : RatF (Fin 8) K} (ht : pderivFrac 0 t ≠ 0) :
    algebraMap K (RatF (Fin 8) K) m.2.2.1 * t + algebraMap K (RatF (Fin 8) K) m.2.2.2 ≠ 0 := by
  intro h0
  have hd := congrArg (pderivFrac 0) h0
  simp only [pderivFrac_add, pderivFrac_mul, pderivFrac_C, pderivFrac_zero, zero_mul, zero_add, add_zero] at hd
  have hc : m.2.2.1 = 0 := (algebraMap K (RatF (Fin 8) K)).injective
    (((mul_eq_zero.mp hd).resolve_right ht).trans (map_zero _).symm)
  rw [hc, map_zero, zero_mul, zero_add] at h0
  have hd0 : m.2.2.2 = 0 := (algebraMap K (RatF (Fin 8) K)).injective (h0.trans (map_zero _).symm)
  exact hm (by simp [gdet, hc, hd0])

theorem mobRat8_num_ne_of_nonconst {m : K × K × K × K} (hm : gdet m ≠ 0)
    {t : RatF (Fin 8) K} (ht : pderivFrac 0 t ≠ 0) :
    algebraMap K (RatF (Fin 8) K) m.1 * t + algebraMap K (RatF (Fin 8) K) m.2.1 ≠ 0 := by
  intro h0
  have hd := congrArg (pderivFrac 0) h0
  simp only [pderivFrac_add, pderivFrac_mul, pderivFrac_C, pderivFrac_zero, zero_mul, zero_add, add_zero] at hd
  have ha : m.1 = 0 := (algebraMap K (RatF (Fin 8) K)).injective
    (((mul_eq_zero.mp hd).resolve_right ht).trans (map_zero _).symm)
  rw [ha, map_zero, zero_mul, zero_add] at h0
  have hb : m.2.1 = 0 := (algebraMap K (RatF (Fin 8) K)).injective (h0.trans (map_zero _).symm)
  exact hm (by simp [gdet, ha, hb])

/-- **Step 4 kills `Add_e × Mul_o` unconditionally** (over `CharZero K`)! -/
theorem not_add_mul [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hr4 : d.IsLowerRank4)
    {m h₀ : K × K × K × K} (hm : gdet m ≠ 0) (hh₀ : gdet h₀ ≠ 0)
    {P_e Q_e P_o Q_o : MvPolynomial (Fin 8) K}
    (hPe_v : P_e.vars ⊆ {4, 5, 6}) (hQe_v : Q_e.vars ⊆ {4, 5, 6}) (hQe_ne : Q_e ≠ 0)
    (hPo_v : P_o.vars ⊆ {1, 2, 3}) (hQo_v : Q_o.vars ⊆ {1, 2, 3}) (hPo_ne : P_o ≠ 0) (hQo_ne : Q_o ≠ 0)
    (hPhi : d.Phi = mobRat8 m (mobRat8 h₀ (toRat (X 0)) + toRat P_e / toRat Q_e))
    (hPsi : d.Psi = toRat (X 7) * (toRat P_o / toRat Q_o)) : False := by
  have _ := hQe_ne
  have hcor := (step4_oddTuple_pde d hirr hMA hvars hGA hr4 hPo_v hQo_v hQo_ne true ⟨hPo_ne, hPsi⟩).2.2
  simp only [↓reduceIte] at hcor
  let H := mobRat8 h₀ (toRat (X 0))
  let F := toRat P_e / toRat Q_e
  let t := H + F
  have hF0 : pderivFrac 0 F = 0 := by
    simp only [F, pderivFrac_div, pderivFrac_free_of_vars_sub3 hPe_v 0 (by decide),
      pderivFrac_free_of_vars_sub3 hQe_v 0 (by decide), zero_mul, mul_zero, sub_self, zero_div]
  have hH0 : pderivFrac 0 H ≠ 0 := pderivFrac_mobRat8_X0 h₀ hh₀
  have ht0 : pderivFrac 0 t ≠ 0 := by simp only [t, pderivFrac_add, hF0, add_zero]; exact hH0
  have hH4 : pderivFrac 4 H = 0 := pderivFrac_mobRat8_X0_free h₀ (by decide)
  have hH6 : pderivFrac 6 H = 0 := pderivFrac_mobRat8_X0_free h₀ (by decide)
  have hden := mobRat8_den_ne_of_nonconst hm ht0
  have hnum := mobRat8_num_ne_of_nonconst hm ht0
  have hdet_r : algebraMap K (RatF (Fin 8) K) (gdet m) ≠ 0 := (map_ne_zero _).mpr hm
  let A := algebraMap K (RatF (Fin 8) K) m.1 * t + algebraMap K (RatF (Fin 8) K) m.2.1
  let B := algebraMap K (RatF (Fin 8) K) m.2.2.1 * t + algebraMap K (RatF (Fin 8) K) m.2.2.2
  have hAB : ∀ j : Fin 8, j = 4 ∨ j = 6 →
      pderivFrac j d.Phi / d.Phi = algebraMap K (RatF (Fin 8) K) (gdet m) * pderivFrac j F / (A * B) := by
    intro j hj
    have hHj : pderivFrac j H = 0 := by rcases hj with rfl | rfl; exact hH4; exact hH6
    have hPhi_eq : d.Phi = A / B := hPhi
    rw [hPhi_eq, pderivFrac_div]
    have hA : pderivFrac j A = algebraMap K (RatF (Fin 8) K) m.1 * pderivFrac j F := by
      simp only [A, t, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hHj, zero_mul, zero_add, add_zero]
    have hB : pderivFrac j B = algebraMap K (RatF (Fin 8) K) m.2.2.1 * pderivFrac j F := by
      simp only [B, t, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hHj, zero_mul, zero_add, add_zero]
    rw [hA, hB]; simp only [A, B, gdet, map_sub, map_mul]
    field_simp [hnum, hden]; ring
  have hF4 : pderivFrac 4 F ≠ 0 := fun h0 ↦ by
    have := d.pderivFrac_Phi_ne_zero hirr hvars (by decide : (4 : Fin 8) ∈ evenSlots)
    have h1 := hAB 4 (Or.inl rfl)
    rw [h0, mul_zero, zero_div] at h1
    exact this ((div_eq_zero_iff.mp h1).resolve_right (by rw [hPhi]; exact div_ne_zero hnum hden))
  have hF6 : pderivFrac 6 F ≠ 0 := fun h0 ↦ by
    have := d.pderivFrac_Phi_ne_zero hirr hvars (by decide : (6 : Fin 8) ∈ evenSlots)
    have h1 := hAB 6 (Or.inr rfl)
    rw [h0, mul_zero, zero_div] at h1
    exact this ((div_eq_zero_iff.mp h1).resolve_right (by rw [hPhi]; exact div_ne_zero hnum hden))
  have hA0 : pderivFrac 0 A = algebraMap K (RatF (Fin 8) K) m.1 * pderivFrac 0 t := by
    simp only [A, pderivFrac_add, pderivFrac_mul, pderivFrac_C, zero_mul, zero_add, add_zero]
  have hB0 : pderivFrac 0 B = algebraMap K (RatF (Fin 8) K) m.2.2.1 * pderivFrac 0 t := by
    simp only [B, pderivFrac_add, pderivFrac_mul, pderivFrac_C, zero_mul, zero_add, add_zero]
  rcases hcor with hM0 | hL0
  · -- `pderivFrac 0 (gdet m * ∂₄ F / (A * B)) = 0` ⇒ `a B + c A = 0` ⇒ `a c = 0 ∧ a d + b c = 0` ⇒ `gdet m = 0`!
    rw [hAB 4 (Or.inl rfl)] at hM0
    have hF40 : pderivFrac 0 (pderivFrac 4 F) = 0 := by rw [pderivFrac_comm, hF0, pderivFrac_zero]
    rw [pderivFrac_div, pderivFrac_mul, pderivFrac_C, hF40, zero_mul, mul_zero, add_zero, zero_mul, zero_sub,
      pderivFrac_mul, hA0, hB0, div_eq_zero_iff] at hM0
    have hlin : algebraMap K (RatF (Fin 8) K) m.1 * B + algebraMap K (RatF (Fin 8) K) m.2.2.1 * A = 0 := by
      have hnum0 := neg_eq_zero.mp (hM0.resolve_right (pow_ne_zero 2 (mul_ne_zero hnum hden)))
      have hfac : (algebraMap K (RatF (Fin 8) K) (gdet m) * pderivFrac 4 F * pderivFrac 0 t) *
          (algebraMap K (RatF (Fin 8) K) m.1 * B + algebraMap K (RatF (Fin 8) K) m.2.2.1 * A) = 0 := by
        linear_combination hnum0
      exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero hdet_r hF4) ht0)
    have hlin_d := congrArg (pderivFrac 0) hlin
    rw [pderivFrac_add, pderivFrac_mul, pderivFrac_mul, pderivFrac_C, pderivFrac_C, pderivFrac_zero,
      hA0, hB0, zero_mul, zero_mul, zero_add, zero_add] at hlin_d
    have hac : m.1 * m.2.2.1 = 0 := by
      have h1 : (2 * algebraMap K (RatF (Fin 8) K) (m.1 * m.2.2.1)) * pderivFrac 0 t = 0 := by
        rw [map_mul]; linear_combination hlin_d
      have h2 := (mul_eq_zero.mp h1).resolve_right ht0
      have h3 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
      exact (algebraMap K (RatF (Fin 8) K)).injective (h3.trans (map_zero _).symm)
    have hadbc : m.1 * m.2.2.2 + m.2.1 * m.2.2.1 = 0 := by
      have h1 : algebraMap K (RatF (Fin 8) K) (2 * (m.1 * m.2.2.1)) * t +
          algebraMap K (RatF (Fin 8) K) (m.1 * m.2.2.2 + m.2.1 * m.2.2.1) = 0 := by
        simp only [A, B, map_add, map_mul, map_ofNat] at hlin ⊢; linear_combination hlin
      rw [hac, mul_zero, map_zero, zero_mul, zero_add] at h1
      exact (algebraMap K (RatF (Fin 8) K)).injective (h1.trans (map_zero _).symm)
    rcases mul_eq_zero.mp hac with ha | hc
    · rw [ha, zero_mul, zero_add] at hadbc; exact hm (by simp [gdet, ha, hadbc])
    · rw [hc, mul_zero, add_zero] at hadbc; exact hm (by simp [gdet, hc, hadbc])
  · -- `pderivFrac 0 (pderivFrac 4 L_Φ / L_Φ) = 0` ⇒ `a^2 B^2 + c^2 A^2 = 0` ⇒ `a c = 0` ⇒ `a^2 d^2 + b^2 c^2 = 0` ⇒ `gdet m = 0`!
    have hL_eq : pderivFrac 4 (pderivFrac 6 d.Phi / d.Phi) / (pderivFrac 6 d.Phi / d.Phi) =
        pderivFrac 4 (pderivFrac 6 F) / pderivFrac 6 F -
        pderivFrac 4 F * (algebraMap K (RatF (Fin 8) K) m.1 / A + algebraMap K (RatF (Fin 8) K) m.2.2.1 / B) := by
      rw [hAB 6 (Or.inr rfl)]
      have hA4 : pderivFrac 4 A = algebraMap K (RatF (Fin 8) K) m.1 * pderivFrac 4 F := by
        simp only [A, t, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hH4, zero_mul, zero_add, add_zero]
      have hB4 : pderivFrac 4 B = algebraMap K (RatF (Fin 8) K) m.2.2.1 * pderivFrac 4 F := by
        simp only [B, t, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hH4, zero_mul, zero_add, add_zero]
      have hA_ne : A ≠ 0 := hnum
      have hB_ne : B ≠ 0 := hden
      simp only [pderivFrac_div, pderivFrac_mul, pderivFrac_C, hA4, hB4, zero_mul, zero_add]
      field_simp [hdet_r, hF6, hA_ne, hB_ne]
    rw [hL_eq] at hL0
    have hF60 : pderivFrac 0 (pderivFrac 6 F) = 0 := by rw [pderivFrac_comm, hF0, pderivFrac_zero]
    have hF460 : pderivFrac 0 (pderivFrac 4 (pderivFrac 6 F)) = 0 := by rw [pderivFrac_comm, hF60, pderivFrac_zero]
    have hF40 : pderivFrac 0 (pderivFrac 4 F) = 0 := by rw [pderivFrac_comm, hF0, pderivFrac_zero]
    simp only [pderivFrac_sub, pderivFrac_div, hF460, hF60, zero_mul, mul_zero, sub_self, zero_div, zero_sub, neg_eq_zero,
      pderivFrac_mul, hF40, zero_add, pderivFrac_add, pderivFrac_C, hA0, hB0] at hL0
    have hsum_sq : algebraMap K (RatF (Fin 8) K) m.1 ^ 2 * B ^ 2 +
        algebraMap K (RatF (Fin 8) K) m.2.2.1 ^ 2 * A ^ 2 = 0 := by
      have h1 := (mul_eq_zero.mp hL0).resolve_left hF4
      have hA_ne : A ≠ 0 := hnum
      have hB_ne : B ≠ 0 := hden
      field_simp [hA_ne, hB_ne] at h1
      have h2 : -(pderivFrac 0 t) * (algebraMap K (RatF (Fin 8) K) m.1 ^ 2 * B ^ 2 +
          algebraMap K (RatF (Fin 8) K) m.2.2.1 ^ 2 * A ^ 2) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr ht0)
    -- Differentiate twice wrt `0` to get `4 * a^2 * c^2 = 0 ⇒ a * c = 0`!
    have hd1 := congrArg (pderivFrac 0) hsum_sq
    have hd2 := congrArg (pderivFrac 0) hd1
    have hA0_2 : pderivFrac 0 (A ^ 2) = 2 * A * (algebraMap K (RatF (Fin 8) K) m.1 * pderivFrac 0 t) := by
      rw [sq, pderivFrac_mul, hA0]; ring
    have hB0_2 : pderivFrac 0 (B ^ 2) = 2 * B * (algebraMap K (RatF (Fin 8) K) m.2.2.1 * pderivFrac 0 t) := by
      rw [sq, pderivFrac_mul, hB0]; ring
    have hC2 : ∀ c : K, pderivFrac 0 (algebraMap K (RatF (Fin 8) K) c ^ 2) = 0 := fun c ↦ by
      rw [sq, pderivFrac_mul, pderivFrac_C, zero_mul, mul_zero, add_zero]
    rw [pderivFrac_add, pderivFrac_mul, pderivFrac_mul, pderivFrac_zero, hC2, hC2, hA0_2, hB0_2,
      zero_mul, zero_add, zero_mul, zero_add] at hd1
    have hlin : algebraMap K (RatF (Fin 8) K) m.1 ^ 2 * algebraMap K (RatF (Fin 8) K) m.2.2.1 * B +
        algebraMap K (RatF (Fin 8) K) m.2.2.1 ^ 2 * algebraMap K (RatF (Fin 8) K) m.1 * A = 0 := by
      have h1 : (2 * pderivFrac 0 t) * (algebraMap K (RatF (Fin 8) K) m.1 ^ 2 * algebraMap K (RatF (Fin 8) K) m.2.2.1 * B +
          algebraMap K (RatF (Fin 8) K) m.2.2.1 ^ 2 * algebraMap K (RatF (Fin 8) K) m.1 * A) = 0 := by
        linear_combination hd1
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) ht0)
    have hlin_d := congrArg (pderivFrac 0) hlin
    simp only [pderivFrac_add, pderivFrac_mul, sq, pderivFrac_C, pderivFrac_zero,
      zero_mul, mul_zero, add_zero, zero_add, hA0, hB0] at hlin_d
    have hac : m.1 * m.2.2.1 = 0 := by
      have h1 : (2 * algebraMap K (RatF (Fin 8) K) (m.1 * m.2.2.1) ^ 2) * pderivFrac 0 t = 0 := by
        rw [map_mul]; linear_combination hlin_d
      have h2 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right ht0)).resolve_left (by norm_num))
      exact (algebraMap K (RatF (Fin 8) K)).injective (h2.trans (map_zero _).symm)
    rcases mul_eq_zero.mp hac with ha | hc
    · rw [ha, map_zero, zero_pow (by norm_num), zero_mul, zero_add] at hsum_sq
      simp only [A, ha, map_zero, zero_mul, zero_add] at hsum_sq
      have hbc : m.2.2.1 * m.2.1 = 0 := by
        have h1 : algebraMap K (RatF (Fin 8) K) (m.2.2.1 * m.2.1) ^ 2 = 0 := by
          rw [map_mul]; linear_combination hsum_sq
        exact (algebraMap K (RatF (Fin 8) K)).injective ((eq_zero_of_pow_eq_zero h1).trans (map_zero _).symm)
      exact hm (by simp only [gdet, ha, zero_mul, zero_sub, neg_eq_zero]; linear_combination hbc)
    · rw [hc, map_zero, zero_pow (by norm_num), zero_mul, add_zero] at hsum_sq
      simp only [B, hc, map_zero, zero_mul, zero_add] at hsum_sq
      have had : m.1 * m.2.2.2 = 0 := by
        have h1 : algebraMap K (RatF (Fin 8) K) (m.1 * m.2.2.2) ^ 2 = 0 := by
          rw [map_mul]; linear_combination hsum_sq
        exact (algebraMap K (RatF (Fin 8) K)).injective ((eq_zero_of_pow_eq_zero h1).trans (map_zero _).symm)
      exact hm (by simp [gdet, hc, had])

/-- **Step 4 forces `m.2.2.1 = 0` in `Add_e × Add_o`**! -/
theorem m3_eq_zero_of_add_add [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hr4 : d.IsLowerRank4)
    {m h₀ : K × K × K × K} (hm : gdet m ≠ 0) (hh₀ : gdet h₀ ≠ 0)
    {P_e Q_e P_o Q_o : MvPolynomial (Fin 8) K}
    (hPe_v : P_e.vars ⊆ {4, 5, 6}) (hQe_v : Q_e.vars ⊆ {4, 5, 6}) (hQe_ne : Q_e ≠ 0)
    (hPo_v : P_o.vars ⊆ {1, 2, 3}) (hQo_v : Q_o.vars ⊆ {1, 2, 3}) (hQo_ne : Q_o ≠ 0)
    (hPhi : d.Phi = mobRat8 m (mobRat8 h₀ (toRat (X 0)) + toRat P_e / toRat Q_e))
    (hPsi : d.Psi = toRat (X 7) + toRat P_o / toRat Q_o) : m.2.2.1 = 0 := by
  have _ := hQe_ne
  have hcor := (step4_oddTuple_pde d hirr hMA hvars hGA hr4 hPo_v hQo_v hQo_ne false hPsi).2.2
  simp only [Bool.false_eq_true, ↓reduceIte] at hcor
  let H := mobRat8 h₀ (toRat (X 0))
  let F := toRat P_e / toRat Q_e
  let t := H + F
  have hF0 : pderivFrac 0 F = 0 := by
    simp only [F, pderivFrac_div, pderivFrac_free_of_vars_sub3 hPe_v 0 (by decide),
      pderivFrac_free_of_vars_sub3 hQe_v 0 (by decide), zero_mul, mul_zero, sub_self, zero_div]
  have hH0 : pderivFrac 0 H ≠ 0 := pderivFrac_mobRat8_X0 h₀ hh₀
  have ht0 : pderivFrac 0 t ≠ 0 := by simp only [t, pderivFrac_add, hF0, add_zero]; exact hH0
  have hH4 : pderivFrac 4 H = 0 := pderivFrac_mobRat8_X0_free h₀ (by decide)
  have hH6 : pderivFrac 6 H = 0 := pderivFrac_mobRat8_X0_free h₀ (by decide)
  have hden := mobRat8_den_ne_of_nonconst hm ht0
  have hdet_r : algebraMap K (RatF (Fin 8) K) (gdet m) ≠ 0 := (map_ne_zero _).mpr hm
  let B := algebraMap K (RatF (Fin 8) K) m.2.2.1 * t + algebraMap K (RatF (Fin 8) K) m.2.2.2
  have hB_ne : B ≠ 0 := hden
  have hpd_Phi : ∀ j : Fin 8, j = 4 ∨ j = 6 →
      pderivFrac j d.Phi = algebraMap K (RatF (Fin 8) K) (gdet m) * pderivFrac j F / B ^ 2 := fun j hj ↦ by
    have hHj : pderivFrac j H = 0 := by rcases hj with rfl | rfl; exact hH4; exact hH6
    have hPhi_eq : d.Phi = (algebraMap K (RatF (Fin 8) K) m.1 * t + algebraMap K (RatF (Fin 8) K) m.2.1) / B := hPhi
    have ht_j : pderivFrac j t = pderivFrac j F := by simp [t, pderivFrac_add, hHj]
    have hB_j : pderivFrac j B = algebraMap K (RatF (Fin 8) K) m.2.2.1 * pderivFrac j F := by
      simp only [B, pderivFrac_add, pderivFrac_mul, pderivFrac_C, ht_j, zero_mul, zero_add, add_zero]
    rw [hPhi_eq, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C, pderivFrac_C, ht_j, hB_j]
    simp only [B, gdet, map_sub, map_mul, zero_mul, zero_add, add_zero]
    field_simp [hden]; ring
  have hF4 : pderivFrac 4 F ≠ 0 := fun h0 ↦ by
    have := d.pderivFrac_Phi_ne_zero hirr hvars (by decide : (4 : Fin 8) ∈ evenSlots)
    rw [hpd_Phi 4 (Or.inl rfl), h0, mul_zero, zero_div] at this; exact this rfl
  have hF6 : pderivFrac 6 F ≠ 0 := fun h0 ↦ by
    have := d.pderivFrac_Phi_ne_zero hirr hvars (by decide : (6 : Fin 8) ∈ evenSlots)
    rw [hpd_Phi 6 (Or.inr rfl), h0, mul_zero, zero_div] at this; exact this rfl
  have hB0 : pderivFrac 0 B = algebraMap K (RatF (Fin 8) K) m.2.2.1 * pderivFrac 0 t := by
    simp only [B, pderivFrac_add, pderivFrac_mul, pderivFrac_C, zero_mul, zero_add, add_zero]
  have hF40 : pderivFrac 0 (pderivFrac 4 F) = 0 := by rw [pderivFrac_comm, hF0, pderivFrac_zero]
  rcases hcor with hM0 | hL0
  · rw [hpd_Phi 4 (Or.inl rfl), pderivFrac_div, pderivFrac_mul, pderivFrac_C, hF40,
      zero_mul, mul_zero, add_zero, zero_mul, zero_sub, sq, pderivFrac_mul, hB0, div_eq_zero_iff] at hM0
    have hnum0 := neg_eq_zero.mp (hM0.resolve_right (pow_ne_zero 2 (mul_ne_zero hden hden)))
    have hfac : (2 * algebraMap K (RatF (Fin 8) K) (gdet m) * pderivFrac 4 F * B * pderivFrac 0 t) *
        algebraMap K (RatF (Fin 8) K) m.2.2.1 = 0 := by linear_combination hnum0
    have hc := (mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hdet_r) hF4) hden) ht0)
    exact (algebraMap K (RatF (Fin 8) K)).injective (hc.trans (map_zero _).symm)
  · have hL_eq : pderivFrac 4 (pderivFrac 6 d.Phi) / pderivFrac 6 d.Phi =
        pderivFrac 4 (pderivFrac 6 F) / pderivFrac 6 F -
        2 * algebraMap K (RatF (Fin 8) K) m.2.2.1 * pderivFrac 4 F / B := by
      rw [hpd_Phi 6 (Or.inr rfl)]
      have hB4 : pderivFrac 4 B = algebraMap K (RatF (Fin 8) K) m.2.2.1 * pderivFrac 4 F := by
        simp only [B, t, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hH4, zero_mul, zero_add, add_zero]
      rw [pderivFrac_div, pderivFrac_mul, pderivFrac_C, sq, pderivFrac_mul, hB4, zero_mul, zero_add]
      field_simp [hdet_r, hF6, hB_ne]; ring
    rw [hL_eq] at hL0
    have hF60 : pderivFrac 0 (pderivFrac 6 F) = 0 := by rw [pderivFrac_comm, hF0, pderivFrac_zero]
    have hF460 : pderivFrac 0 (pderivFrac 4 (pderivFrac 6 F)) = 0 := by rw [pderivFrac_comm, hF60, pderivFrac_zero]
    have h2C : pderivFrac 0 (2 : RatF (Fin 8) K) = 0 := by
      rw [show (2 : RatF (Fin 8) K) = algebraMap K _ 2 from (map_ofNat _ 2).symm]; exact pderivFrac_C 0 2
    simp only [pderivFrac_sub, pderivFrac_div, hF460, hF60, zero_mul, mul_zero, sub_self, zero_div, zero_sub, neg_eq_zero,
      pderivFrac_mul, pderivFrac_C, h2C, hF40, hB0, add_zero, div_eq_zero_iff] at hL0
    have hnum0 := hL0.resolve_right (pow_ne_zero 2 hden)
    have hfac : (2 * pderivFrac 4 F * pderivFrac 0 t) * algebraMap K (RatF (Fin 8) K) m.2.2.1 ^ 2 = 0 := by
      linear_combination hnum0
    have hc2 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hF4) ht0)
    exact (algebraMap K (RatF (Fin 8) K)).injective ((eq_zero_of_pow_eq_zero hc2).trans (map_zero _).symm)

/-- **Step 4 forces `(m.2.1 = 0 ∧ m.2.2.1 = 0) ∨ (m.1 = 0 ∧ m.2.2.2 = 0)` in `Mul_e × Mul_o`**! -/
theorem m_monomial_of_mul_mul [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hr4 : d.IsLowerRank4)
    {m h₀ : K × K × K × K} (hm : gdet m ≠ 0) (hh₀ : gdet h₀ ≠ 0)
    {P_e Q_e P_o Q_o : MvPolynomial (Fin 8) K}
    (hPe_v : P_e.vars ⊆ {4, 5, 6}) (hQe_v : Q_e.vars ⊆ {4, 5, 6}) (hPe_ne : P_e ≠ 0) (hQe_ne : Q_e ≠ 0)
    (hPo_v : P_o.vars ⊆ {1, 2, 3}) (hQo_v : Q_o.vars ⊆ {1, 2, 3}) (hPo_ne : P_o ≠ 0) (hQo_ne : Q_o ≠ 0)
    (hPhi : d.Phi = mobRat8 m (mobRat8 h₀ (toRat (X 0)) * (toRat P_e / toRat Q_e)))
    (hPsi : d.Psi = toRat (X 7) * (toRat P_o / toRat Q_o)) :
    (m.2.1 = 0 ∧ m.2.2.1 = 0) ∨ (m.1 = 0 ∧ m.2.2.2 = 0) := by
  have hcor := (step4_oddTuple_pde d hirr hMA hvars hGA hr4 hPo_v hQo_v hQo_ne true ⟨hPo_ne, hPsi⟩).2.2
  simp only [↓reduceIte] at hcor
  let H := mobRat8 h₀ (toRat (X 0))
  let F := toRat P_e / toRat Q_e
  let t := H * F
  have hF_ne : F ≠ 0 := div_ne_zero (toRat_ne_zero_iff.mpr hPe_ne) (toRat_ne_zero_iff.mpr hQe_ne)
  have hF0 : pderivFrac 0 F = 0 := by
    simp only [F, pderivFrac_div, pderivFrac_free_of_vars_sub3 hPe_v 0 (by decide),
      pderivFrac_free_of_vars_sub3 hQe_v 0 (by decide), zero_mul, mul_zero, sub_self, zero_div]
  have hH0 : pderivFrac 0 H ≠ 0 := pderivFrac_mobRat8_X0 h₀ hh₀
  have hH_ne : H ≠ 0 := fun h0 ↦ hH0 (by rw [h0, pderivFrac_zero])
  have ht0 : pderivFrac 0 t ≠ 0 := by
    simp only [t, pderivFrac_mul, hF0, mul_zero, add_zero]; exact mul_ne_zero hH0 hF_ne
  have hH4 : pderivFrac 4 H = 0 := pderivFrac_mobRat8_X0_free h₀ (by decide)
  have hH6 : pderivFrac 6 H = 0 := pderivFrac_mobRat8_X0_free h₀ (by decide)
  have hden := mobRat8_den_ne_of_nonconst hm ht0
  have hnum := mobRat8_num_ne_of_nonconst hm ht0
  have hdet_r : algebraMap K (RatF (Fin 8) K) (gdet m) ≠ 0 := (map_ne_zero _).mpr hm
  let A := algebraMap K (RatF (Fin 8) K) m.1 * t + algebraMap K (RatF (Fin 8) K) m.2.1
  let B := algebraMap K (RatF (Fin 8) K) m.2.2.1 * t + algebraMap K (RatF (Fin 8) K) m.2.2.2
  have hAB : ∀ j : Fin 8, j = 4 ∨ j = 6 →
      pderivFrac j d.Phi / d.Phi = algebraMap K (RatF (Fin 8) K) (gdet m) * H * pderivFrac j F / (A * B) := by
    intro j hj
    have hHj : pderivFrac j H = 0 := by rcases hj with rfl | rfl; exact hH4; exact hH6
    have hPhi_eq : d.Phi = A / B := hPhi
    rw [hPhi_eq, pderivFrac_div]
    have hA : pderivFrac j A = algebraMap K (RatF (Fin 8) K) m.1 * (H * pderivFrac j F) := by
      simp only [A, t, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hHj, zero_mul, zero_add, add_zero]
    have hB : pderivFrac j B = algebraMap K (RatF (Fin 8) K) m.2.2.1 * (H * pderivFrac j F) := by
      simp only [B, t, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hHj, zero_mul, zero_add, add_zero]
    rw [hA, hB]; simp only [A, B, gdet, map_sub, map_mul]
    field_simp [hnum, hden]; ring
  have hF4 : pderivFrac 4 F ≠ 0 := fun h0 ↦ by
    have := d.pderivFrac_Phi_ne_zero hirr hvars (by decide : (4 : Fin 8) ∈ evenSlots)
    have h1 := hAB 4 (Or.inl rfl); rw [h0, mul_zero, zero_div] at h1
    exact this ((div_eq_zero_iff.mp h1).resolve_right (by rw [hPhi]; exact div_ne_zero hnum hden))
  have hF6 : pderivFrac 6 F ≠ 0 := fun h0 ↦ by
    have := d.pderivFrac_Phi_ne_zero hirr hvars (by decide : (6 : Fin 8) ∈ evenSlots)
    have h1 := hAB 6 (Or.inr rfl); rw [h0, mul_zero, zero_div] at h1
    exact this ((div_eq_zero_iff.mp h1).resolve_right (by rw [hPhi]; exact div_ne_zero hnum hden))
  have hA0 : pderivFrac 0 A = algebraMap K (RatF (Fin 8) K) m.1 * pderivFrac 0 t := by
    simp only [A, pderivFrac_add, pderivFrac_mul, pderivFrac_C, zero_mul, zero_add, add_zero]
  have hB0 : pderivFrac 0 B = algebraMap K (RatF (Fin 8) K) m.2.2.1 * pderivFrac 0 t := by
    simp only [B, pderivFrac_add, pderivFrac_mul, pderivFrac_C, zero_mul, zero_add, add_zero]
  have hF40 : pderivFrac 0 (pderivFrac 4 F) = 0 := by rw [pderivFrac_comm, hF0, pderivFrac_zero]
  -- Both disjuncts yield `m.1 * m.2.2.1 = 0 ∧ m.2.1 * m.2.2.2 = 0`:
  suffices hpair : m.1 * m.2.2.1 = 0 ∧ m.2.1 * m.2.2.2 = 0 by
    rcases mul_eq_zero.mp hpair.1 with ha | hc <;> rcases mul_eq_zero.mp hpair.2 with hb | hd
    · exact absurd (by simp [gdet, ha, hb]) hm
    · exact Or.inr ⟨ha, hd⟩
    · exact Or.inl ⟨hb, hc⟩
    · exact absurd (by simp [gdet, hc, hd]) hm
  -- Helper: `α * t^2 + β = 0` with `∂₀ t ≠ 0` forces `α = 0 ∧ β = 0`:
  have hquad0 : ∀ α β : K,
      algebraMap K (RatF (Fin 8) K) α * t ^ 2 + algebraMap K (RatF (Fin 8) K) β = 0 →
      α = 0 ∧ β = 0 := fun α β hq ↦ by
    have hd1 := congrArg (pderivFrac 0) hq
    rw [pderivFrac_add, pderivFrac_mul, pderivFrac_C, pderivFrac_C, pderivFrac_zero,
      sq, pderivFrac_mul, zero_mul, zero_add, add_zero] at hd1
    have hαt : (2 * algebraMap K (RatF (Fin 8) K) α) * (t * pderivFrac 0 t) = 0 := by linear_combination hd1
    have ht_ne : t ≠ 0 := mul_ne_zero hH_ne hF_ne
    have hα : α = 0 := (algebraMap K (RatF (Fin 8) K)).injective
      ((((mul_eq_zero.mp ((mul_eq_zero.mp hαt).resolve_right (mul_ne_zero ht_ne ht0))).resolve_left (by norm_num))).trans (map_zero _).symm)
    rw [hα, map_zero, zero_mul, zero_add] at hq
    exact ⟨hα, (algebraMap K (RatF (Fin 8) K)).injective (hq.trans (map_zero _).symm)⟩
  rcases hcor with hM0 | hL0
  · rw [hAB 4 (Or.inl rfl), pderivFrac_div, pderivFrac_mul, pderivFrac_mul, pderivFrac_C, hF40,
      pderivFrac_mul, hA0, hB0, zero_mul, mul_zero, zero_add, add_zero, div_eq_zero_iff] at hM0
    have hnum0 := hM0.resolve_right (pow_ne_zero 2 (mul_ne_zero hnum hden))
    have ht0_eq : pderivFrac 0 t = pderivFrac 0 H * F := by simp only [t, pderivFrac_mul, hF0, mul_zero, add_zero]
    have hfac : (algebraMap K (RatF (Fin 8) K) (gdet m) * pderivFrac 4 F * pderivFrac 0 H) *
        (algebraMap K (RatF (Fin 8) K) (-(m.1 * m.2.2.1)) * t ^ 2 +
         algebraMap K (RatF (Fin 8) K) (m.2.1 * m.2.2.2)) = 0 := by
      simp only [A, B, t, ht0_eq, map_neg, map_mul] at hnum0 ⊢; linear_combination hnum0
    have hq := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero hdet_r hF4) hH0)
    have ⟨h1, h2⟩ := hquad0 _ _ hq
    exact ⟨neg_eq_zero.mp h1, h2⟩
  · have hL_eq : pderivFrac 4 (pderivFrac 6 d.Phi / d.Phi) / (pderivFrac 6 d.Phi / d.Phi) =
        pderivFrac 4 (pderivFrac 6 F) / pderivFrac 6 F -
        H * pderivFrac 4 F * (algebraMap K (RatF (Fin 8) K) m.1 / A + algebraMap K (RatF (Fin 8) K) m.2.2.1 / B) := by
      rw [hAB 6 (Or.inr rfl)]
      have hA_ne : A ≠ 0 := hnum
      have hB_ne : B ≠ 0 := hden
      have hA4 : pderivFrac 4 A = algebraMap K (RatF (Fin 8) K) m.1 * (H * pderivFrac 4 F) := by
        simp only [A, t, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hH4, zero_mul, zero_add, add_zero]
      have hB4 : pderivFrac 4 B = algebraMap K (RatF (Fin 8) K) m.2.2.1 * (H * pderivFrac 4 F) := by
        simp only [B, t, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hH4, zero_mul, zero_add, add_zero]
      simp only [pderivFrac_div, pderivFrac_mul, pderivFrac_C, hH4, hA4, hB4,
        zero_mul, mul_zero, zero_add, add_zero]
      field_simp [hdet_r, hH_ne, hF6, hA_ne, hB_ne]
    rw [hL_eq] at hL0
    have hF60 : pderivFrac 0 (pderivFrac 6 F) = 0 := by rw [pderivFrac_comm, hF0, pderivFrac_zero]
    have hF460 : pderivFrac 0 (pderivFrac 4 (pderivFrac 6 F)) = 0 := by rw [pderivFrac_comm, hF60, pderivFrac_zero]
    rw [pderivFrac_sub, pderivFrac_div, hF460, hF60, zero_mul, mul_zero, sub_self, zero_div, zero_sub, neg_eq_zero] at hL0
    have hA_ne : A ≠ 0 := hnum
    have hB_ne : B ≠ 0 := hden
    have hderiv : pderivFrac 0 (H * pderivFrac 4 F * (algebraMap K (RatF (Fin 8) K) m.1 / A +
        algebraMap K (RatF (Fin 8) K) m.2.2.1 / B)) =
        pderivFrac 4 F * pderivFrac 0 H *
        (algebraMap K (RatF (Fin 8) K) (m.1 * m.2.1) / A ^ 2 +
         algebraMap K (RatF (Fin 8) K) (m.2.2.1 * m.2.2.2) / B ^ 2) := by
      have ht0_eq : pderivFrac 0 t = pderivFrac 0 H * F := by simp only [t, pderivFrac_mul, hF0, mul_zero, add_zero]
      simp only [pderivFrac_mul, hF40, pderivFrac_add, pderivFrac_div, pderivFrac_C, hA0, hB0,
        mul_zero, add_zero, zero_mul, zero_sub]
      field_simp [hA_ne, hB_ne]
      simp only [A, B, t, ht0_eq, map_mul]; ring
    rw [hderiv] at hL0
    have hsum_0 := (mul_eq_zero.mp hL0).resolve_left (mul_ne_zero hF4 hH0)
    have hsum_0' : algebraMap K (RatF (Fin 8) K) (m.1 * m.2.1) * B ^ 2 +
        algebraMap K (RatF (Fin 8) K) (m.2.2.1 * m.2.2.2) * A ^ 2 = 0 := by
      field_simp [hA_ne, hB_ne] at hsum_0; linear_combination hsum_0
    -- `a*b*B^2 + c*d*A^2 = (a*c*(a*d + b*c)) t^2 + 4*a*b*c*d * t + b*d*(a*d + b*c) = 0`!
    -- Differentiate twice wrt `0` to get `a*c*(a*d+b*c) = 0`, then once to get `a*b*c*d = 0`, then `b*d*(a*d+b*c) = 0`!
    have hpoly : algebraMap K (RatF (Fin 8) K) (m.1 * m.2.2.1 * (m.1 * m.2.2.2 + m.2.1 * m.2.2.1)) * t ^ 2 +
        algebraMap K (RatF (Fin 8) K) (4 * m.1 * m.2.1 * m.2.2.1 * m.2.2.2) * t +
        algebraMap K (RatF (Fin 8) K) (m.2.1 * m.2.2.2 * (m.1 * m.2.2.2 + m.2.1 * m.2.2.1)) = 0 := by
      simp only [A, B, map_add, map_mul, map_ofNat] at hsum_0' ⊢; linear_combination hsum_0'
    have hq_coeff : ∀ α β γ : K,
        algebraMap K (RatF (Fin 8) K) α * t ^ 2 + algebraMap K (RatF (Fin 8) K) β * t +
        algebraMap K (RatF (Fin 8) K) γ = 0 → α = 0 ∧ β = 0 ∧ γ = 0 := fun α β γ hq ↦ by
      have hd1 := congrArg (pderivFrac 0) hq
      rw [pderivFrac_add, pderivFrac_add, pderivFrac_mul, pderivFrac_mul, pderivFrac_C, pderivFrac_C,
        pderivFrac_C, pderivFrac_zero, sq, pderivFrac_mul, zero_mul, zero_add, add_zero] at hd1
      have hlin : (2 * algebraMap K (RatF (Fin 8) K) α) * t + algebraMap K (RatF (Fin 8) K) β = 0 := by
        have h1 : ((2 * algebraMap K (RatF (Fin 8) K) α) * t + algebraMap K (RatF (Fin 8) K) β) *
            pderivFrac 0 t = 0 := by linear_combination hd1
        exact (mul_eq_zero.mp h1).resolve_right ht0
      have hd2 := congrArg (pderivFrac 0) hlin
      have h2C : pderivFrac 0 (2 : RatF (Fin 8) K) = 0 := by
        rw [show (2 : RatF (Fin 8) K) = algebraMap K _ 2 from (map_ofNat _ 2).symm]; exact pderivFrac_C 0 2
      rw [pderivFrac_add, pderivFrac_mul, pderivFrac_mul, h2C, pderivFrac_C, pderivFrac_C,
        pderivFrac_zero, zero_mul, mul_zero, add_zero, zero_add] at hd2
      have hd2' : (2 : RatF (Fin 8) K) * algebraMap K (RatF (Fin 8) K) α * pderivFrac 0 t = 0 := by
        linear_combination hd2
      have hα : α = 0 := (algebraMap K (RatF (Fin 8) K)).injective
        (((mul_eq_zero.mp ((mul_eq_zero.mp hd2').resolve_right ht0)).resolve_left (by norm_num)).trans (map_zero _).symm)
      rw [hα, map_zero, mul_zero, zero_mul, zero_add] at hlin
      have hβ : β = 0 := (algebraMap K (RatF (Fin 8) K)).injective (hlin.trans (map_zero _).symm)
      rw [hα, hβ, map_zero, zero_mul, zero_mul, add_zero, zero_add] at hq
      exact ⟨hα, hβ, (algebraMap K (RatF (Fin 8) K)).injective (hq.trans (map_zero _).symm)⟩
    obtain ⟨hc2, hc1, hc0⟩ := hq_coeff _ _ _ hpoly
    have hsum_ne : m.1 * m.2.2.2 + m.2.1 * m.2.2.1 ≠ 0 := by
      intro h0
      have hprod : (m.1 * m.2.2.2) * (m.2.1 * m.2.2.1) = 0 := by
        have h1 : (4 : K) * ((m.1 * m.2.2.2) * (m.2.1 * m.2.2.1)) = 0 := by linear_combination hc1
        exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
      rcases mul_eq_zero.mp hprod with had | hbc
      · rw [had, zero_add] at h0; exact hm (by simp [gdet, had, h0])
      · rw [hbc, add_zero] at h0; exact hm (by simp [gdet, hbc, h0])
    exact ⟨(mul_eq_zero.mp hc2).resolve_right hsum_ne, (mul_eq_zero.mp hc0).resolve_right hsum_ne⟩

/-! ## 4. Step 5A (`Add_e × Add_o` ⇒ `totalDegree ≤ 1` ⇒ `IrrClass P`) -/

theorem totalDegree_pderiv_lt {Q : MvPolynomial (Fin 8) K} {v : Fin 8} (hpd : pderiv v Q ≠ 0) :
    (pderiv v Q).totalDegree < Q.totalDegree := by
  rw [MvPolynomial.totalDegree, Finset.sup_lt_iff (Nat.pos_of_ne_zero fun h0 ↦ by
    have hQ := totalDegree_eq_zero_iff_eq_C.mp h0
    rw [hQ, pderiv_C] at hpd; exact hpd rfl)]
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have hnz : Q.coeff (m + Finsupp.single v (1 : ℕ)) ≠ 0 := left_ne_zero_of_mul hm
  have hle : (m + Finsupp.single v (1 : ℕ)).sum (fun _ e ↦ e) ≤ Q.totalDegree :=
    Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n.sum fun _ e ↦ e) (mem_support_iff.mpr hnz)
  have hsum : (m + Finsupp.single v (1 : ℕ)).sum (fun _ e ↦ e) = m.sum (fun _ e ↦ e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  omega

theorem pderiv_pderiv_eq_zero_of_deg_le_one {Q : MvPolynomial (Fin 8) K} {v : Fin 8}
    (h : Q.degreeOf v ≤ 1) : pderiv v (pderiv v Q) = 0 := by
  ext (m : Fin 8 →₀ ℕ); rw [coeff_pderiv, coeff_pderiv, AddMonoidAlgebra.coeff_zero]
  have h0 : Q.coeff (m + Finsupp.single v (1 : ℕ) + Finsupp.single v (1 : ℕ)) = 0 := by
    by_contra hne
    have hle : (m + Finsupp.single v (1 : ℕ) + Finsupp.single v (1 : ℕ) : Fin 8 →₀ ℕ) v ≤ Q.degreeOf v :=
      degreeOf_eq_sup v Q ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v) (mem_support_iff.mpr hne)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
  rw [h0, zero_mul, zero_mul]; rfl

theorem degreeOf_eq_zero_of_pderiv_eq_zero [CharZero K] {Q : MvPolynomial (Fin 8) K} {v : Fin 8}
    (h : pderiv v Q = 0) : Q.degreeOf v = 0 := by
  rw [degreeOf_eq_sup]; refine Finset.sup_eq_zero.mpr fun (m : Fin 8 →₀ ℕ) hm ↦ ?_
  by_contra hmv
  have h1 : 1 ≤ m v := Nat.pos_of_ne_zero hmv
  have hle : Finsupp.single v (1 : ℕ) ≤ m := fun w ↦ by
    simp only [Finsupp.single_apply]; split_ifs with hw
    · subst hw; exact h1
    · exact Nat.zero_le _
  have hc := congrArg (fun R : MvPolynomial (Fin 8) K ↦ R.coeff (m - Finsupp.single v (1 : ℕ))) h
  rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, tsub_add_cancel_of_le hle] at hc
  have hnz : (((m - Finsupp.single v (1 : ℕ) : Fin 8 →₀ ℕ) v : K) + 1) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero ((m - Finsupp.single v (1 : ℕ) : Fin 8 →₀ ℕ) v)
  exact (mem_support_iff.mp hm) ((mul_eq_zero.mp hc).resolve_right hnz)

omit [Field K] in
theorem oddCubeMap_up_injOn : ∀ (u : Fin 4), ∀ a ∈ evenSlots, ∀ b ∈ evenSlots,
    oddCubeMap ⟨4 + u.val, by omega⟩ a = oddCubeMap ⟨4 + u.val, by omega⟩ b → a = b := by decide

omit [Field K] in
theorem oddCubeMap_up_ne_zero_slot : ∀ (u : Fin 4) (s : Fin 8), (s = 4 ∨ s = 6) →
    oddCubeMap ⟨4 + u.val, by omega⟩ 0 ≠ oddCubeMap ⟨4 + u.val, by omega⟩ s := by decide

/-- Every multi-affine polynomial `Q` in `{4, 5, 6}` satisfying `(∂₄ + ∂₅ + ∂₆) Q = C κ` is
at most linear (`Q = C q₀ + C q₄ * X 4 + C q₅ * X 5 + C q₆ * X 6`) with `q₄ + q₅ + q₆ = κ`! -/
theorem eq_linear_of_sum_pderiv_eq_C [CharZero K] {Q : MvPolynomial (Fin 8) K}
    (hQMA : PolyMA Q) (hQv : Q.vars ⊆ {4, 5, 6}) {κ : K}
    (hD : pderiv 4 Q + pderiv 5 Q + pderiv 6 Q = C κ) :
    ∃ q₀ q₄ q₅ q₆ : K, q₄ + q₅ + q₆ = κ ∧
      Q = C q₀ + C q₄ * X 4 + C q₅ * X 5 + C q₆ * X 6 := by
  -- Express `Q` in the 8 squarefree monomials on `{4, 5, 6}`:
  let c : Finset (Fin 8) → K := fun S ↦ Q.coeff (Multiaffine.squarefreeExponent S)
  have hQ_exp : Q = C (c ∅) + C (c {4}) * X 4 + C (c {5}) * X 5 + C (c {6}) * X 6 +
      C (c {4, 5}) * X 4 * X 5 + C (c {4, 6}) * X 4 * X 6 + C (c {5, 6}) * X 5 * X 6 +
      C (c {4, 5, 6}) * X 4 * X 5 * X 6 := by
    ext m
    have hm_zero : (∃ v, v ∉ ({4, 5, 6} : Finset (Fin 8)) ∧ m v ≠ 0) ∨ (∃ v, 2 ≤ m v) → Q.coeff m = 0 := by
      intro h; by_contra hne
      rcases h with ⟨v, hv, hmv⟩ | ⟨v, hv⟩
      · exact hv (hQv ((mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hmv⟩))
      · have hle : m v ≤ Q.degreeOf v :=
          degreeOf_eq_sup v Q ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v) (mem_support_iff.mpr hne)
        have := hQMA v; omega
    have hC_mon : ∀ k : K, (C k : MvPolynomial (Fin 8) K) = monomial (Multiaffine.squarefreeExponent ∅) k := by
      intro k
      rw [show Multiaffine.squarefreeExponent (∅ : Finset (Fin 8)) = 0 by
        ext v; simp [Multiaffine.squarefreeExponent, Finsupp.indicator_apply]]
      rfl
    have h1 : ∀ (k : K) (a : Fin 8),
        (C k * X a : MvPolynomial (Fin 8) K) = monomial (Multiaffine.squarefreeExponent {a}) k := fun k a ↦ by
      rw [show (C k : MvPolynomial (Fin 8) K) = monomial 0 k from rfl,
        show (X a : MvPolynomial (Fin 8) K) = monomial (Finsupp.single a 1) 1 from rfl,
        MvPolynomial.monomial_mul_monomial, mul_one, zero_add]
      refine congrArg (fun e ↦ monomial e k) (Finsupp.ext fun v ↦ ?_)
      simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply, Finsupp.single_apply, Finset.mem_singleton]
      by_cases hv : v = a
      · subst hv; simp
      · simp [hv, Ne.symm hv]
    have h2 : ∀ (k : K) (a b : Fin 8), a ≠ b →
        (C k * X a * X b : MvPolynomial (Fin 8) K) = monomial (Multiaffine.squarefreeExponent {a, b}) k := fun k a b hab ↦ by
      rw [h1 k a, show (X b : MvPolynomial (Fin 8) K) = monomial (Finsupp.single b 1) 1 from rfl,
        MvPolynomial.monomial_mul_monomial, mul_one]
      refine congrArg (fun e ↦ monomial e k) (Finsupp.ext fun v ↦ ?_)
      simp only [Multiaffine.squarefreeExponent, Finsupp.add_apply, Finsupp.indicator_apply,
        Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
      by_cases hva : v = a
      · subst hva; simp [hab, hab.symm]
      · by_cases hvb : v = b
        · subst hvb; simp [hab.symm]
        · simp [hva, hvb, Ne.symm hvb]
    have h3 : ∀ k : K,
        (C k * X 4 * X 5 * X 6 : MvPolynomial (Fin 8) K) = monomial (Multiaffine.squarefreeExponent {4, 5, 6}) k := fun k ↦ by
      rw [h2 k 4 5 (by decide), show (X (6 : Fin 8) : MvPolynomial (Fin 8) K) = monomial (Finsupp.single 6 1) 1 from rfl,
        MvPolynomial.monomial_mul_monomial, mul_one]
      refine congrArg (fun e ↦ monomial e k) (Finsupp.ext fun v ↦ ?_)
      fin_cases v <;> simp [Multiaffine.squarefreeExponent, Finsupp.indicator_apply]
    by_cases hbad : (∃ v, v ∉ ({4, 5, 6} : Finset (Fin 8)) ∧ m v ≠ 0) ∨ (∃ v, 2 ≤ m v)
    · rw [hm_zero hbad]
      symm
      have hmc : ∀ S : Finset (Fin 8), S ⊆ {4, 5, 6} → Multiaffine.squarefreeExponent S ≠ m := fun S hS heq ↦ by
        rcases hbad with ⟨v, hv, hmv⟩ | ⟨v, hv⟩
        · have : Multiaffine.squarefreeExponent S v = 0 := by
            simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply,
              show v ∉ S from fun h ↦ hv (hS h), ↓reduceDIte]
          exact hmv (heq ▸ this)
        · have : Multiaffine.squarefreeExponent S v ≤ 1 := by
            simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply]; split_ifs <;> omega
          rw [heq] at this; omega
      rw [hC_mon, h1 _ 4, h1 _ 5, h1 _ 6, h2 _ 4 5 (by decide), h2 _ 4 6 (by decide), h2 _ 5 6 (by decide), h3]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
        ite_eq_right (hmc ∅ (by decide)), ite_eq_right (hmc {4} (by decide)), ite_eq_right (hmc {5} (by decide)),
        ite_eq_right (hmc {6} (by decide)), ite_eq_right (hmc {4, 5} (by decide)), ite_eq_right (hmc {4, 6} (by decide)),
        ite_eq_right (hmc {5, 6} (by decide)), ite_eq_right (hmc {4, 5, 6} (by decide)), add_zero]
    · push Not at hbad
      obtain ⟨hsupp, hdeg⟩ := hbad
      have hm_eq : m = Multiaffine.squarefreeExponent m.support := by
        ext v; simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply]
        by_cases hv : v ∈ m.support
        · simp only [hv, ↓reduceDIte]; have := hdeg v; have := Finsupp.mem_support_iff.mp hv; omega
        · simp only [hv, ↓reduceDIte]; exact Finsupp.notMem_support_iff.mp hv
      have hsub : m.support ⊆ ({4, 5, 6} : Finset (Fin 8)) := fun v hv ↦ by
        by_contra hnot; exact Finsupp.mem_support_iff.mp hv (hsupp v hnot)
      rw [hm_eq]
      have hcases : m.support ∈ ({4, 5, 6} : Finset (Fin 8)).powerset := mem_powerset.mpr hsub
      have hpow : ({4, 5, 6} : Finset (Fin 8)).powerset =
          {∅, {4}, {5}, {6}, {4, 5}, {4, 6}, {5, 6}, {4, 5, 6}} := by decide
      rw [hpow] at hcases
      rw [hC_mon, h1 _ 4, h1 _ 5, h1 _ 6, h2 _ 4 5 (by decide), h2 _ 4 6 (by decide), h2 _ 5 6 (by decide), h3]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
      have hne : ∀ S T : Finset (Fin 8), S ≠ T →
          Multiaffine.squarefreeExponent S ≠ Multiaffine.squarefreeExponent T := fun S T hST h ↦ by
        apply hST; ext v; have hv := congrFun (congrArg DFunLike.coe h) v
        simp only [Multiaffine.squarefreeExponent, Finsupp.indicator_apply] at hv
        by_cases h1 : v ∈ S <;> by_cases h2 : v ∈ T <;> simp only [h1, h2, ↓reduceDIte] at hv <;>
          first | exact iff_of_true h1 h2 | exact iff_of_false h1 h2 | exact absurd hv (by decide)
      have hcoeff_m : ∀ S T : Finset (Fin 8),
          (monomial (Multiaffine.squarefreeExponent S) (c S)).coeff (Multiaffine.squarefreeExponent T) =
            if S = T then c S else 0 := fun S T ↦ by
        rw [coeff_monomial]; by_cases h : S = T
        · subst h; simp
        · rw [ite_eq_right (hne S T h), ite_eq_right h]
      rcases hcases with he | he | he | he | he | he | he | he <;>
        (rw [he]; simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hcoeff_m, ↓reduceIte,
          show (∅ : Finset (Fin 8)) ≠ {4} by decide, show (∅ : Finset (Fin 8)) ≠ {5} by decide,
          show (∅ : Finset (Fin 8)) ≠ {6} by decide, show (∅ : Finset (Fin 8)) ≠ {4, 5} by decide,
          show (∅ : Finset (Fin 8)) ≠ {4, 6} by decide, show (∅ : Finset (Fin 8)) ≠ {5, 6} by decide,
          show (∅ : Finset (Fin 8)) ≠ {4, 5, 6} by decide,
          show ({4} : Finset (Fin 8)) ≠ ∅ by decide, show ({4} : Finset (Fin 8)) ≠ {5} by decide,
          show ({4} : Finset (Fin 8)) ≠ {6} by decide, show ({4} : Finset (Fin 8)) ≠ {4, 5} by decide,
          show ({4} : Finset (Fin 8)) ≠ {4, 6} by decide, show ({4} : Finset (Fin 8)) ≠ {5, 6} by decide,
          show ({4} : Finset (Fin 8)) ≠ {4, 5, 6} by decide,
          show ({5} : Finset (Fin 8)) ≠ ∅ by decide, show ({5} : Finset (Fin 8)) ≠ {4} by decide,
          show ({5} : Finset (Fin 8)) ≠ {6} by decide, show ({5} : Finset (Fin 8)) ≠ {4, 5} by decide,
          show ({5} : Finset (Fin 8)) ≠ {4, 6} by decide, show ({5} : Finset (Fin 8)) ≠ {5, 6} by decide,
          show ({5} : Finset (Fin 8)) ≠ {4, 5, 6} by decide,
          show ({6} : Finset (Fin 8)) ≠ ∅ by decide, show ({6} : Finset (Fin 8)) ≠ {4} by decide,
          show ({6} : Finset (Fin 8)) ≠ {5} by decide, show ({6} : Finset (Fin 8)) ≠ {4, 5} by decide,
          show ({6} : Finset (Fin 8)) ≠ {4, 6} by decide, show ({6} : Finset (Fin 8)) ≠ {5, 6} by decide,
          show ({6} : Finset (Fin 8)) ≠ {4, 5, 6} by decide,
          show ({4, 5} : Finset (Fin 8)) ≠ ∅ by decide, show ({4, 5} : Finset (Fin 8)) ≠ {4} by decide,
          show ({4, 5} : Finset (Fin 8)) ≠ {5} by decide, show ({4, 5} : Finset (Fin 8)) ≠ {6} by decide,
          show ({4, 5} : Finset (Fin 8)) ≠ {4, 6} by decide, show ({4, 5} : Finset (Fin 8)) ≠ {5, 6} by decide,
          show ({4, 5} : Finset (Fin 8)) ≠ {4, 5, 6} by decide,
          show ({4, 6} : Finset (Fin 8)) ≠ ∅ by decide, show ({4, 6} : Finset (Fin 8)) ≠ {4} by decide,
          show ({4, 6} : Finset (Fin 8)) ≠ {5} by decide, show ({4, 6} : Finset (Fin 8)) ≠ {6} by decide,
          show ({4, 6} : Finset (Fin 8)) ≠ {4, 5} by decide, show ({4, 6} : Finset (Fin 8)) ≠ {5, 6} by decide,
          show ({4, 6} : Finset (Fin 8)) ≠ {4, 5, 6} by decide,
          show ({5, 6} : Finset (Fin 8)) ≠ ∅ by decide, show ({5, 6} : Finset (Fin 8)) ≠ {4} by decide,
          show ({5, 6} : Finset (Fin 8)) ≠ {5} by decide, show ({5, 6} : Finset (Fin 8)) ≠ {6} by decide,
          show ({5, 6} : Finset (Fin 8)) ≠ {4, 5} by decide, show ({5, 6} : Finset (Fin 8)) ≠ {4, 6} by decide,
          show ({5, 6} : Finset (Fin 8)) ≠ {4, 5, 6} by decide,
          show ({4, 5, 6} : Finset (Fin 8)) ≠ ∅ by decide, show ({4, 5, 6} : Finset (Fin 8)) ≠ {4} by decide,
          show ({4, 5, 6} : Finset (Fin 8)) ≠ {5} by decide, show ({4, 5, 6} : Finset (Fin 8)) ≠ {6} by decide,
          show ({4, 5, 6} : Finset (Fin 8)) ≠ {4, 5} by decide, show ({4, 5, 6} : Finset (Fin 8)) ≠ {4, 6} by decide,
          show ({4, 5, 6} : Finset (Fin 8)) ≠ {5, 6} by decide, add_zero, zero_add, c])
  -- Compute `(∂₄ + ∂₅ + ∂₆) Q` and extract coefficients!
  rw [hQ_exp] at hD
  have hD_eval : ∀ v4 v5 v6 : K,
      (c {4} + c {5} + c {6}) +
      (c {4, 5} + c {4, 6}) * v4 + (c {4, 5} + c {5, 6}) * v5 + (c {4, 6} + c {5, 6}) * v6 +
      c {4, 5, 6} * (v4 * v5 + v4 * v6 + v5 * v6) = κ := fun v4 v5 v6 ↦ by
    have h := congrArg (MvPolynomial.eval (fun i : Fin 8 ↦ if i = 4 then v4 else if i = 5 then v5 else if i = 6 then v6 else 0)) hD
    simp only [map_add, map_mul, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X,
      Pi.single_apply, eval_C, eval_X, show (4 : Fin 8) ≠ 5 by decide, show (4 : Fin 8) ≠ 6 by decide,
      show (5 : Fin 8) ≠ 4 by decide, show (5 : Fin 8) ≠ 6 by decide,
      show (6 : Fin 8) ≠ 4 by decide, show (6 : Fin 8) ≠ 5 by decide, ↓reduceIte,
      mul_zero, add_zero, zero_add, mul_one] at h
    linear_combination h
  have e000 := hD_eval 0 0 0
  have e100 := hD_eval 1 0 0
  have e010 := hD_eval 0 1 0
  have e001 := hD_eval 0 0 1
  have e110 := hD_eval 1 1 0
  have hc456 : c {4, 5, 6} = 0 := by linear_combination e110 - e100 - e010 + e000
  have hc45 : c {4, 5} = 0 := by
    have h2 : (2 : K) * c {4, 5} = 0 := by linear_combination (e100 - e000) + (e010 - e000) - (e001 - e000)
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hc46 : c {4, 6} = 0 := by linear_combination (e100 - e000) - hc45
  have hc56 : c {5, 6} = 0 := by linear_combination (e010 - e000) - hc45
  refine ⟨c ∅, c {4}, c {5}, c {6}, by linear_combination e000, ?_⟩
  rw [hQ_exp, hc45, hc46, hc56, hc456]; simp

set_option maxHeartbeats 1600000 in
theorem irrClass_of_add_add_lin [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (h₀ : K × K × K × K) (hh₀ : gdet h₀ ≠ 0)
    (P_e Q_e P_o Q_o : MvPolynomial (Fin 8) K)
    (hPo_v : P_o.vars ⊆ {1, 2, 3}) (hQo_v : Q_o.vars ⊆ {1, 2, 3}) (hQo_ne : Q_o ≠ 0)
    (hPhi : d.Phi = mobRat8 h₀ (toRat (X 0)) + toRat P_e / toRat Q_e)
    (hPsi : d.Psi = toRat (X 7) + toRat P_o / toRat Q_o)
    (hinjO : Function.Injective (aeval (oddTuple P)))
    (p₀ p₄ p₅ p₆ q₀ : K) (hq0_ne : q₀ ≠ 0)
    (hPe_eq : P_e = C p₀ + C p₄ * X 4 + C p₅ * X 5 + C p₆ * X 6)
    (hQe_C : Q_e = C q₀)
    (hlo_sol : ∀ ℓ : Fin 4,
      let ev := aeval (cubeRestrict P ⟨ℓ.val, by omega⟩)
      ev Q_e ≠ 0 ∧ ev Q_o ≠ 0 ∧
      oddTuple P ⟨4 + ℓ.val, by omega⟩ = mobRat11 h₀ (toRat (X 0)) + ev P_e / ev Q_e - ev P_o / ev Q_o)
    (hodd_up : ∀ u : Fin 4, liftRatEmb (oddTuple P) hinjO (oddCubeFun d ⟨4 + u.val, by omega⟩) = d.psiCube ⟨4 + u.val, by omega⟩)
    (hΦ_rn : ∀ u : Fin 4, oddCubeFun d ⟨4 + u.val, by omega⟩ =
      mobRat8 h₀ (toRat (X (oddCubeMap ⟨4 + u.val, by omega⟩ 0))) +
      toRat (rename (oddCubeMap ⟨4 + u.val, by omega⟩) P_e) / toRat (rename (oddCubeMap ⟨4 + u.val, by omega⟩) Q_e)) :
    IrrClass P := by
  let embO : RatF (Fin 8) K →+* RatF (Fin 11) K := liftRatEmb (oddTuple P) hinjO
  let rn : Fin 4 → MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
    fun u ↦ rename (oddCubeMap ⟨4 + u.val, by omega⟩)
  let F := toRat P_e / toRat Q_e
  let c₀ := p₀ / q₀; let c₄ := p₄ / q₀; let c₅ := p₅ / q₀; let c₆ := p₆ / q₀
  have htoC11 : ∀ c : K, toRat (C c : MvPolynomial (Fin 11) K) = algebraMap K (RatF (Fin 11) K) c := toRat_C_eq
  have hF_lin : F = algebraMap K _ c₀ + algebraMap K _ c₄ * toRat (X 4) +
      algebraMap K _ c₅ * toRat (X 5) + algebraMap K _ c₆ * toRat (X 6) := by
    simp only [F, hPe_eq, hQe_C, c₀, c₄, c₅, c₆, toRat_add, toRat_mul, toRat_C_eq, map_div₀]
    field_simp [(map_ne_zero (algebraMap K (RatF (Fin 8) K))).mpr hq0_ne]
  -- Step 6: Plug linear `F` into `oddCubeFun 4 - oddCubeFun 5` and `oddCubeFun 6 - oddCubeFun 7` to force
  -- `G` linear (`∂₁ G, ∂₂ G, ∂₃ G` constant) AND `h₀` linear (`h₀.2.2.1 = 0`)!
  let G := toRat P_o / toRat Q_o
  have hG_ev : ∀ u : Fin 4,
      let ev := aeval (cubeRestrict P ⟨4 + u.val, by omega⟩)
      d.psiCube ⟨4 + u.val, by omega⟩ = solCoord P 15 + ev P_o / ev Q_o := by
    intro u
    have hpolO : Q_o * d.D = (X 7 * Q_o + P_o) * d.C_p := by
      apply toRat_injective
      have hC0 : toRat d.C_p ≠ 0 := toRat_ne_zero_iff.mpr (d.C_ne_zero hirr hvars)
      have hQ0 : toRat Q_o ≠ 0 := toRat_ne_zero_iff.mpr hQo_ne
      simp only [ParityPencilData.Psi] at hPsi
      field_simp [hC0, hQ0] at hPsi; simp only [toRat_add, toRat_mul]; linear_combination hPsi
    have hcr7 : cubeRestrict P ⟨4 + u.val, by omega⟩ 7 = solCoord P 15 := by fin_cases u <;> rfl
    have hC_ev := ParityPencilData.psiCube_den_ne_zero d hirr hMA hvars hGA ⟨4 + u.val, by omega⟩
    have hQo_ev : aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) Q_o ≠ 0 := by
      let f : Fin 8 → Fin 11 := fun s ↦ if s = 1 then rawIdx u 1 else if s = 2 then rawIdx u 2 else if s = 3 then rawIdx u 3 else 0
      have heq : aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) Q_o = toRat (rename f Q_o) := by
        rw [← toRat_rename_eq_aeval]
        refine aeval_congr_vars fun s hs ↦ ?_
        have : s = 1 ∨ s = 2 ∨ s = 3 := by have := hQo_v hs; simp at this; tauto
        fin_cases u <;> rcases this with rfl | rfl | rfl <;> rfl
      rw [heq]; refine toRat_ne_zero_iff.mpr fun h0 ↦ hQo_ne ?_
      have hfinj : ∀ a ∈ ({1, 2, 3} : Finset (Fin 8)), ∀ b ∈ ({1, 2, 3} : Finset (Fin 8)), f a = f b → a = b :=
        fun a ha b hb hab ↦ rawIdx_123_inj u a b ha hb hab
      let g : Fin 11 → Fin 8 := fun y ↦ if y = f 1 then 1 else if y = f 2 then 2 else if y = f 3 then 3 else 0
      have hgf : ∀ s ∈ ({1, 2, 3} : Finset (Fin 8)), g (f s) = s := fun s hs ↦ by
        have : s = 1 ∨ s = 2 ∨ s = 3 := by simp at hs; tauto
        rcases this with rfl | rfl | rfl
        · simp [g]
        · simp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hfinj 2 (by decide) 1 (by decide) h) (by decide)), ite_true]
        · simp only [g]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hfinj 3 (by decide) 1 (by decide) h) (by decide)),
            ite_eq_right_iff.mpr (fun h ↦ absurd (hfinj 3 (by decide) 2 (by decide) h) (by decide)), ite_true]
      have hcomp := congrArg (rename g) h0; rw [map_zero, rename_rename] at hcomp
      have hid : rename (g ∘ f) Q_o = Q_o := by
        conv_rhs => rw [← aeval_X_left_apply Q_o]
        rw [rename_eq_aeval]
        exact aeval_congr_vars fun s hs ↦ by simp only [Function.comp_apply, hgf s (hQo_v hs)]
      rwa [hid] at hcomp
    have hevO := congrArg (aeval (cubeRestrict P ⟨4 + u.val, by omega⟩)) hpolO
    simp only [map_add, map_mul, aeval_X, hcr7] at hevO
    simp only [ParityPencilData.psiCube]; field_simp [hC_ev, hQo_ev]; linear_combination hevO
  -- Compute `aeval (cubeRestrict P (4 + u)) R` as `toRat (rename f R)` for `u = 0, 1, 2, 3`:
  have hup45 : mobRat11 h₀ (toRat (X 1)) - mobRat11 h₀ (toRat (X 2)) +
      algebraMap K _ c₆ * (algebraMap K _ c₄ * (toRat (X 6) - toRat (X 8)) +
        algebraMap K _ c₅ * (toRat (X 7) - toRat (X 9)) -
        (aeval (cubeRestrict P 2) P_o / aeval (cubeRestrict P 2) Q_o -
         aeval (cubeRestrict P 3) P_o / aeval (cubeRestrict P 3) Q_o)) =
      aeval (cubeRestrict P 4) P_o / aeval (cubeRestrict P 4) Q_o -
      aeval (cubeRestrict P 5) P_o / aeval (cubeRestrict P 5) Q_o := by
    have h45_id : oddCubeFun d 4 - oddCubeFun d 5 =
        mobRat8 h₀ (toRat (X 0)) - mobRat8 h₀ (toRat (X 1)) +
        algebraMap K _ c₆ * (toRat (X 6) - toRat (X 7)) := by
      have hΦ4 : oddCubeFun d 4 = mobRat8 h₀ (toRat (X 0)) + toRat (rn 0 P_e) / toRat (rn 0 Q_e) := hΦ_rn 0
      have hΦ5 : oddCubeFun d 5 = mobRat8 h₀ (toRat (X 1)) + toRat (rn 1 P_e) / toRat (rn 1 Q_e) := hΦ_rn 1
      have hP0 : rn 0 P_e = C p₀ + C p₄ * X 4 + C p₅ * X 5 + C p₆ * X 6 := by
        simp only [rn, hPe_eq, map_add, map_mul, rename_C, rename_X]; rfl
      have hP1 : rn 1 P_e = C p₀ + C p₄ * X 4 + C p₅ * X 5 + C p₆ * X 7 := by
        simp only [rn, hPe_eq, map_add, map_mul, rename_C, rename_X]; rfl
      have hQ0 : rn 0 Q_e = C q₀ := by simp only [rn, hQe_C, rename_C]
      have hQ1 : rn 1 Q_e = C q₀ := by simp only [rn, hQe_C, rename_C]
      rw [hΦ4, hΦ5, hP0, hP1, hQ0, hQ1]
      simp only [c₆, map_div₀, toRat_add, toRat_mul, toRat_C_eq]
      field_simp [(map_ne_zero (algebraMap K (RatF (Fin 8) K))).mpr hq0_ne]; ring
    have he := congrArg embO h45_id
    have hu0 : embO (oddCubeFun d 4) = d.psiCube 4 := hodd_up 0
    have hu1 : embO (oddCubeFun d 5) = d.psiCube 5 := hodd_up 1
    have hg0 : d.psiCube 4 = solCoord P 15 + aeval (cubeRestrict P 4) P_o / aeval (cubeRestrict P 4) Q_o := hG_ev 0
    have hg1 : d.psiCube 5 = solCoord P 15 + aeval (cubeRestrict P 5) P_o / aeval (cubeRestrict P 5) Q_o := hG_ev 1
    rw [map_sub, hu0, hu1, hg0, hg1, add_sub_add_left_eq_sub] at he
    have he_mob : ∀ i : Fin 4, embO (mobRat8 h₀ (toRat (X ⟨i.val, by omega⟩))) =
        mobRat11 h₀ (toRat (X ⟨1 + i.val, by omega⟩)) := fun i ↦ by
      simp only [mobRat8, mobRat11, map_div₀, map_add, map_mul, embO, liftRatEmb_algebraMap, liftRatEmb_toRat,
        aeval_X]
      fin_cases i <;> rfl
    have he_w : ∀ ℓ : Fin 4, embO (toRat (X ⟨4 + ℓ.val, by omega⟩)) = oddTuple P ⟨4 + ℓ.val, by omega⟩ := fun ℓ ↦ by
      simp only [embO, liftRatEmb_toRat, aeval_X]
    simp only [map_add, map_sub, map_mul, embO, liftRatEmb_algebraMap] at he
    have he0 : liftRatEmb (oddTuple P) hinjO (mobRat8 h₀ (toRat (X 0))) = mobRat11 h₀ (toRat (X 1)) := he_mob 0
    have he1 : liftRatEmb (oddTuple P) hinjO (mobRat8 h₀ (toRat (X 1))) = mobRat11 h₀ (toRat (X 2)) := he_mob 1
    have hw2 : liftRatEmb (oddTuple P) hinjO (toRat (X 6)) = oddTuple P 6 := he_w 2
    have hw3 : liftRatEmb (oddTuple P) hinjO (toRat (X 7)) = oddTuple P 7 := he_w 3
    have hlo2 : oddTuple P 6 = mobRat11 h₀ (toRat (X 0)) + aeval (cubeRestrict P 2) P_e / aeval (cubeRestrict P 2) Q_e -
        aeval (cubeRestrict P 2) P_o / aeval (cubeRestrict P 2) Q_o := (hlo_sol 2).2.2
    have hlo3 : oddTuple P 7 = mobRat11 h₀ (toRat (X 0)) + aeval (cubeRestrict P 3) P_e / aeval (cubeRestrict P 3) Q_e -
        aeval (cubeRestrict P 3) P_o / aeval (cubeRestrict P 3) Q_o := (hlo_sol 3).2.2
    rw [he0, he1, hw2, hw3, hlo2, hlo3] at he
    have hF_lo : ∀ ℓ : Fin 4, aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) P_e / aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) Q_e =
        algebraMap K _ c₀ + algebraMap K _ c₄ * toRat (X (faceMap ℓ 4)) +
        algebraMap K _ c₅ * toRat (X (faceMap ℓ 5)) + algebraMap K _ c₆ * toRat (X (faceMap ℓ 6)) := fun ℓ ↦ by
      have hcr : ∀ s ∈ ({4, 5, 6} : Finset (Fin 8)),
          cubeRestrict P ⟨ℓ.val, by omega⟩ s = toRat (X (faceMap ℓ s)) := fun s hs ↦ by
        have : s = 4 ∨ s = 5 ∨ s = 6 := by simp at hs; tauto
        fin_cases ℓ <;> rcases this with rfl | rfl | rfl <;> rfl
      simp only [hPe_eq, hQe_C, c₀, c₄, c₅, c₆, map_add, map_mul, map_div₀, aeval_C, aeval_X,
        hcr 4 (by decide), hcr 5 (by decide), hcr 6 (by decide)]
      field_simp [(map_ne_zero (algebraMap K (RatF (Fin 11) K))).mpr hq0_ne]
    have hFl2 : aeval (cubeRestrict P 2) P_e / aeval (cubeRestrict P 2) Q_e =
        algebraMap K _ c₀ + algebraMap K _ c₄ * toRat (X 6) +
        algebraMap K _ c₅ * toRat (X 7) + algebraMap K _ c₆ * toRat (X 10) := hF_lo 2
    have hFl3 : aeval (cubeRestrict P 3) P_e / aeval (cubeRestrict P 3) Q_e =
        algebraMap K _ c₀ + algebraMap K _ c₄ * toRat (X 8) +
        algebraMap K _ c₅ * toRat (X 9) + algebraMap K _ c₆ * toRat (X 10) := hF_lo 3
    rw [hFl2, hFl3] at he
    linear_combination -he
  have hup67 : mobRat11 h₀ (toRat (X 3)) - mobRat11 h₀ (toRat (X 4)) +
      algebraMap K _ c₄ * (algebraMap K _ c₅ * (toRat (X 6) - toRat (X 7)) +
        algebraMap K _ c₆ * (toRat (X 8) - toRat (X 9)) -
        (aeval (cubeRestrict P 0) P_o / aeval (cubeRestrict P 0) Q_o -
         aeval (cubeRestrict P 1) P_o / aeval (cubeRestrict P 1) Q_o)) =
      aeval (cubeRestrict P 6) P_o / aeval (cubeRestrict P 6) Q_o -
      aeval (cubeRestrict P 7) P_o / aeval (cubeRestrict P 7) Q_o := by
    have h67_id : oddCubeFun d 6 - oddCubeFun d 7 =
        mobRat8 h₀ (toRat (X 2)) - mobRat8 h₀ (toRat (X 3)) +
        algebraMap K _ c₄ * (toRat (X 4) - toRat (X 5)) := by
      have hΦ6 : oddCubeFun d 6 = mobRat8 h₀ (toRat (X 2)) + toRat (rn 2 P_e) / toRat (rn 2 Q_e) := hΦ_rn 2
      have hΦ7 : oddCubeFun d 7 = mobRat8 h₀ (toRat (X 3)) + toRat (rn 3 P_e) / toRat (rn 3 Q_e) := hΦ_rn 3
      have hP2 : rn 2 P_e = C p₀ + C p₄ * X 4 + C p₅ * X 6 + C p₆ * X 7 := by
        simp only [rn, hPe_eq, map_add, map_mul, rename_C, rename_X]; rfl
      have hP3 : rn 3 P_e = C p₀ + C p₄ * X 5 + C p₅ * X 6 + C p₆ * X 7 := by
        simp only [rn, hPe_eq, map_add, map_mul, rename_C, rename_X]; rfl
      have hQ2 : rn 2 Q_e = C q₀ := by simp only [rn, hQe_C, rename_C]
      have hQ3 : rn 3 Q_e = C q₀ := by simp only [rn, hQe_C, rename_C]
      rw [hΦ6, hΦ7, hP2, hP3, hQ2, hQ3]
      simp only [c₄, map_div₀, toRat_add, toRat_mul, toRat_C_eq]
      field_simp [(map_ne_zero (algebraMap K (RatF (Fin 8) K))).mpr hq0_ne]; ring
    have he := congrArg embO h67_id
    have hu2 : embO (oddCubeFun d 6) = d.psiCube 6 := hodd_up 2
    have hu3 : embO (oddCubeFun d 7) = d.psiCube 7 := hodd_up 3
    have hg2 : d.psiCube 6 = solCoord P 15 + aeval (cubeRestrict P 6) P_o / aeval (cubeRestrict P 6) Q_o := hG_ev 2
    have hg3 : d.psiCube 7 = solCoord P 15 + aeval (cubeRestrict P 7) P_o / aeval (cubeRestrict P 7) Q_o := hG_ev 3
    rw [map_sub, hu2, hu3, hg2, hg3, add_sub_add_left_eq_sub] at he
    have he_mob : ∀ i : Fin 4, embO (mobRat8 h₀ (toRat (X ⟨i.val, by omega⟩))) =
        mobRat11 h₀ (toRat (X ⟨1 + i.val, by omega⟩)) := fun i ↦ by
      simp only [mobRat8, mobRat11, map_div₀, map_add, map_mul, embO, liftRatEmb_algebraMap, liftRatEmb_toRat,
        aeval_X]
      fin_cases i <;> rfl
    have he_w : ∀ ℓ : Fin 4, embO (toRat (X ⟨4 + ℓ.val, by omega⟩)) = oddTuple P ⟨4 + ℓ.val, by omega⟩ := fun ℓ ↦ by
      simp only [embO, liftRatEmb_toRat, aeval_X]
    simp only [map_add, map_sub, map_mul, embO, liftRatEmb_algebraMap] at he
    have he2 : liftRatEmb (oddTuple P) hinjO (mobRat8 h₀ (toRat (X 2))) = mobRat11 h₀ (toRat (X 3)) := he_mob 2
    have he3 : liftRatEmb (oddTuple P) hinjO (mobRat8 h₀ (toRat (X 3))) = mobRat11 h₀ (toRat (X 4)) := he_mob 3
    have hw0 : liftRatEmb (oddTuple P) hinjO (toRat (X 4)) = oddTuple P 4 := he_w 0
    have hw1 : liftRatEmb (oddTuple P) hinjO (toRat (X 5)) = oddTuple P 5 := he_w 1
    have hlo0 : oddTuple P 4 = mobRat11 h₀ (toRat (X 0)) + aeval (cubeRestrict P 0) P_e / aeval (cubeRestrict P 0) Q_e -
        aeval (cubeRestrict P 0) P_o / aeval (cubeRestrict P 0) Q_o := (hlo_sol 0).2.2
    have hlo1 : oddTuple P 5 = mobRat11 h₀ (toRat (X 0)) + aeval (cubeRestrict P 1) P_e / aeval (cubeRestrict P 1) Q_e -
        aeval (cubeRestrict P 1) P_o / aeval (cubeRestrict P 1) Q_o := (hlo_sol 1).2.2
    rw [he2, he3, hw0, hw1, hlo0, hlo1] at he
    have hF_lo : ∀ ℓ : Fin 4, aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) P_e / aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) Q_e =
        algebraMap K _ c₀ + algebraMap K _ c₄ * toRat (X (faceMap ℓ 4)) +
        algebraMap K _ c₅ * toRat (X (faceMap ℓ 5)) + algebraMap K _ c₆ * toRat (X (faceMap ℓ 6)) := fun ℓ ↦ by
      have hcr : ∀ s ∈ ({4, 5, 6} : Finset (Fin 8)),
          cubeRestrict P ⟨ℓ.val, by omega⟩ s = toRat (X (faceMap ℓ s)) := fun s hs ↦ by
        have : s = 4 ∨ s = 5 ∨ s = 6 := by simp at hs; tauto
        fin_cases ℓ <;> rcases this with rfl | rfl | rfl <;> rfl
      simp only [hPe_eq, hQe_C, c₀, c₄, c₅, c₆, map_add, map_mul, map_div₀, aeval_C, aeval_X,
        hcr 4 (by decide), hcr 5 (by decide), hcr 6 (by decide)]
      field_simp [(map_ne_zero (algebraMap K (RatF (Fin 11) K))).mpr hq0_ne]
    have hFl0 : aeval (cubeRestrict P 0) P_e / aeval (cubeRestrict P 0) Q_e =
        algebraMap K _ c₀ + algebraMap K _ c₄ * toRat (X 5) +
        algebraMap K _ c₅ * toRat (X 6) + algebraMap K _ c₆ * toRat (X 8) := hF_lo 0
    have hFl1 : aeval (cubeRestrict P 1) P_e / aeval (cubeRestrict P 1) Q_e =
        algebraMap K _ c₀ + algebraMap K _ c₄ * toRat (X 5) +
        algebraMap K _ c₅ * toRat (X 7) + algebraMap K _ c₆ * toRat (X 9) := hF_lo 1
    rw [hFl0, hFl1] at he
    linear_combination -he
  -- Extract `∂₁ G = c₄ * c₅`, `∂₂ G = c₆ * c₄`, `∂₃ G = c₆ * c₅` by differentiating `hup45` wrt `6, 7` and `hup67` wrt `6`!
  have hG_pd : ∀ (s : Fin 8) (val : K),
      (s = 1 ∧ val = c₄ * c₅) ∨ (s = 2 ∧ val = c₆ * c₄) ∨ (s = 3 ∧ val = c₆ * c₅) →
      pderivFrac s G = algebraMap K (RatF (Fin 8) K) val := by
    intro s val hsv
    -- Helper: lift `aeval (cubeRestrict P c)` on `{1, 2, 3}` to `RatF (Fin 8) K →+* RatF (Fin 11) K`!
    have hpull : ∀ (f : Fin 8 → Fin 11),
        (∀ a ∈ ({1, 2, 3} : Finset (Fin 8)), ∀ b ∈ ({1, 2, 3} : Finset (Fin 8)), f a = f b → a = b) →
        pderivFrac (f s) (toRat (rename f P_o) / toRat (rename f Q_o)) = algebraMap K (RatF (Fin 11) K) val →
        pderivFrac s G = algebraMap K (RatF (Fin 8) K) val := by
      intro f hfinj heq
      have hpd_ren : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ {1, 2, 3} →
          pderiv (f s) (rename f R) = rename f (pderiv s R) := fun R hRv ↦ by
        have hs3 : s ∈ ({1, 2, 3} : Finset (Fin 8)) := by rcases hsv with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
        exact pderiv_rename_of_injOn_gen hfinj hRv hs3
      have hpol : rename f (Q_o * pderiv s P_o - P_o * pderiv s Q_o - C val * Q_o ^ 2) = 0 := by
        apply toRat_injective
        rw [pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat, hpd_ren P_o hPo_v, hpd_ren Q_o hQo_v] at heq
        have hQr : toRat (rename f Q_o) ≠ 0 := by
          refine toRat_ne_zero_iff.mpr fun h0 ↦ hQo_ne ?_
          let g : Fin 11 → Fin 8 := fun y ↦ if y = f 1 then 1 else if y = f 2 then 2 else if y = f 3 then 3 else 0
          have hgf : ∀ x ∈ ({1, 2, 3} : Finset (Fin 8)), g (f x) = x := fun x hx ↦ by
            have : x = 1 ∨ x = 2 ∨ x = 3 := by simp at hx; tauto
            rcases this with rfl | rfl | rfl
            · simp [g]
            · simp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hfinj 2 (by decide) 1 (by decide) h) (by decide)), ite_true]
            · simp only [g]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hfinj 3 (by decide) 1 (by decide) h) (by decide)),
                ite_eq_right_iff.mpr (fun h ↦ absurd (hfinj 3 (by decide) 2 (by decide) h) (by decide)), ite_true]
          have hcomp := congrArg (rename g) h0; rw [map_zero, rename_rename] at hcomp
          have hid : rename (g ∘ f) Q_o = Q_o := by
            conv_rhs => rw [← aeval_X_left_apply Q_o]
            rw [rename_eq_aeval]
            exact aeval_congr_vars fun x hx ↦ by simp only [Function.comp_apply, hgf x (hQo_v hx)]
          rwa [hid] at hcomp
        field_simp [hQr] at heq
        simp only [map_sub, map_mul, map_pow, rename_C, toRat_zero, toRat_C_eq]
        linear_combination heq
      have hpol8 : Q_o * pderiv s P_o - P_o * pderiv s Q_o - C val * Q_o ^ 2 = 0 := by
        let g : Fin 11 → Fin 8 := fun y ↦ if y = f 1 then 1 else if y = f 2 then 2 else if y = f 3 then 3 else 0
        have hgf : ∀ x ∈ ({1, 2, 3} : Finset (Fin 8)), g (f x) = x := fun x hx ↦ by
          have : x = 1 ∨ x = 2 ∨ x = 3 := by simp at hx; tauto
          rcases this with rfl | rfl | rfl
          · simp [g]
          · simp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hfinj 2 (by decide) 1 (by decide) h) (by decide)), ite_true]
          · simp only [g]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hfinj 3 (by decide) 1 (by decide) h) (by decide)),
              ite_eq_right_iff.mpr (fun h ↦ absurd (hfinj 3 (by decide) 2 (by decide) h) (by decide)), ite_true]
        have hcomp := congrArg (rename g) hpol; rw [map_zero, rename_rename] at hcomp
        have hv : (Q_o * pderiv s P_o - P_o * pderiv s Q_o - C val * Q_o ^ 2).vars ⊆ {1, 2, 3} := by
          classical
          refine (vars_sub_subset _).trans (union_subset ((vars_sub_subset _).trans (union_subset
            ((vars_mul _ _).trans (union_subset hQo_v ((vars_pderiv_subset _ _).trans hPo_v)))
            ((vars_mul _ _).trans (union_subset hPo_v ((vars_pderiv_subset _ _).trans hQo_v)))))
            ((vars_mul _ _).trans (union_subset (by simp) ((vars_pow _ _).trans hQo_v))))
        have hid : rename (g ∘ f) (Q_o * pderiv s P_o - P_o * pderiv s Q_o - C val * Q_o ^ 2) =
            Q_o * pderiv s P_o - P_o * pderiv s Q_o - C val * Q_o ^ 2 := by
          conv_rhs => rw [← aeval_X_left_apply (Q_o * pderiv s P_o - P_o * pderiv s Q_o - C val * Q_o ^ 2)]
          rw [rename_eq_aeval]
          exact aeval_congr_vars fun x hx ↦ by simp only [Function.comp_apply, hgf x (hv hx)]
        rwa [hid] at hcomp
      have hr := congrArg toRat hpol8
      simp only [toRat_sub, toRat_mul, map_pow, toRat_zero, toRat_C_eq] at hr
      simp only [G, pderivFrac_div, pderivFrac_toRat]
      field_simp [toRat_ne_zero_iff.mpr hQo_ne]; linear_combination hr
    have hfree11 : ∀ (c : Fin 8) (u : Fin 11) (R : MvPolynomial (Fin 8) K), R.vars ⊆ {1, 2, 3} →
        (∀ x ∈ ({1, 2, 3} : Finset (Fin 8)), pderivFrac u (cubeRestrict P c x) = 0) →
        pderivFrac u (aeval (cubeRestrict P c) R) = 0 := fun c u R hRv h0 ↦ by
      rw [pderivFrac_aeval, Finset.sum_eq_zero]
      intro x _; by_cases hx : x ∈ R.vars
      · rw [h0 x (hRv hx), mul_zero]
      · rw [pderiv_eq_zero_of_notMem_vars hx, map_zero, zero_mul]
    have hmob11_free : ∀ (i u : Fin 11), i ≠ u → pderivFrac u (mobRat11 h₀ (toRat (X i))) = 0 := fun i u hiu ↦ by
      simp only [mobRat11, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hiu, toRat_zero,
        zero_mul, mul_zero, add_zero, sub_self, zero_div]
    rcases hsv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- `s = 1`, `val = c₄ * c₅`: differentiate `hup67` wrt `X 6` (`cubeRestrict P 6` sends `1,2,3 ↦ 6,8,10`)!
      have hd6 := congrArg (pderivFrac 6) hup67
      rw [pderivFrac_add, pderivFrac_sub, hmob11_free 3 6 (by decide), hmob11_free 4 6 (by decide),
        sub_self, zero_add, pderivFrac_mul, pderivFrac_C, zero_mul, zero_add,
        pderivFrac_sub, pderivFrac_add, pderivFrac_mul, pderivFrac_mul, pderivFrac_C, pderivFrac_C,
        pderivFrac_sub, pderivFrac_sub, pderivFrac_toRat, pderivFrac_toRat, pderivFrac_toRat, pderivFrac_toRat,
        pderiv_X, pderiv_X, pderiv_X, pderiv_X, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (7 : Fin 11) ≠ 6),
        Pi.single_eq_of_ne (by decide : (8 : Fin 11) ≠ 6),
        Pi.single_eq_of_ne (by decide : (9 : Fin 11) ≠ 6),
        pderivFrac_sub, pderivFrac_div, pderivFrac_div, pderivFrac_sub, pderivFrac_div, pderivFrac_div,
        hfree11 0 6 P_o hPo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
        hfree11 0 6 Q_o hQo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
        hfree11 1 6 P_o hPo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
        hfree11 1 6 Q_o hQo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
        hfree11 7 6 P_o hPo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
        hfree11 7 6 Q_o hQo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X])] at hd6
      simp only [toRat_one, toRat_zero, sub_zero, sub_self, zero_mul, mul_zero, add_zero, zero_add, mul_one, zero_div] at hd6
      let f6 : Fin 8 → Fin 11 := fun x ↦ if x = 1 then 6 else if x = 2 then 8 else if x = 3 then 10 else 0
      refine hpull f6 f6_123_inj ?_
      have hcr6 : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ {1, 2, 3} →
          aeval (cubeRestrict P 6) R = toRat (rename f6 R) := fun R hRv ↦ by
        rw [← toRat_rename_eq_aeval]; refine aeval_congr_vars fun x hx ↦ ?_
        have : x = 1 ∨ x = 2 ∨ x = 3 := by have := hRv hx; simp at this; tauto
        rcases this with rfl | rfl | rfl <;> rfl
      rw [hcr6 P_o hPo_v, hcr6 Q_o hQo_v] at hd6
      dsimp only [f6]; rw [pderivFrac_div, map_mul]; exact hd6.symm
    · -- `s = 2`, `val = c₆ * c₄`: differentiate `hup45` wrt `X 6` (`cubeRestrict P 4` sends `1,2,3 ↦ 5,6,7`)!
      have hd6 := congrArg (pderivFrac 6) hup45
      rw [pderivFrac_add, pderivFrac_sub, hmob11_free 1 6 (by decide), hmob11_free 2 6 (by decide),
        sub_self, zero_add, pderivFrac_mul, pderivFrac_C, zero_mul, zero_add,
        pderivFrac_sub, pderivFrac_add, pderivFrac_mul, pderivFrac_mul, pderivFrac_C, pderivFrac_C,
        pderivFrac_sub, pderivFrac_sub, pderivFrac_toRat, pderivFrac_toRat, pderivFrac_toRat, pderivFrac_toRat,
        pderiv_X, pderiv_X, pderiv_X, pderiv_X, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (8 : Fin 11) ≠ 6),
        Pi.single_eq_of_ne (by decide : (7 : Fin 11) ≠ 6),
        Pi.single_eq_of_ne (by decide : (9 : Fin 11) ≠ 6),
        pderivFrac_sub, pderivFrac_div, pderivFrac_div, pderivFrac_sub, pderivFrac_div, pderivFrac_div,
        hfree11 2 6 P_o hPo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
        hfree11 2 6 Q_o hQo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
        hfree11 3 6 P_o hPo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
        hfree11 3 6 Q_o hQo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
        hfree11 5 6 P_o hPo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
        hfree11 5 6 Q_o hQo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X])] at hd6
      simp only [toRat_one, toRat_zero, sub_zero, sub_self, zero_mul, mul_zero, add_zero, zero_add, mul_one, zero_div] at hd6
      let f4 : Fin 8 → Fin 11 := fun x ↦ if x = 1 then 5 else if x = 2 then 6 else if x = 3 then 7 else 0
      refine hpull f4 f4_123_inj ?_
      have hcr4 : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ {1, 2, 3} →
          aeval (cubeRestrict P 4) R = toRat (rename f4 R) := fun R hRv ↦ by
        rw [← toRat_rename_eq_aeval]; refine aeval_congr_vars fun x hx ↦ ?_
        have : x = 1 ∨ x = 2 ∨ x = 3 := by have := hRv hx; simp at this; tauto
        rcases this with rfl | rfl | rfl <;> rfl
      rw [hcr4 P_o hPo_v, hcr4 Q_o hQo_v] at hd6
      dsimp only [f4]; rw [pderivFrac_div, map_mul]; exact hd6.symm
    · -- `s = 3`, `val = c₆ * c₅`: differentiate `hup45` wrt `X 7`!
      have hd7 := congrArg (pderivFrac 7) hup45
      rw [pderivFrac_add, pderivFrac_sub, hmob11_free 1 7 (by decide), hmob11_free 2 7 (by decide),
        sub_self, zero_add, pderivFrac_mul, pderivFrac_C, zero_mul, zero_add,
        pderivFrac_sub, pderivFrac_add, pderivFrac_mul, pderivFrac_mul, pderivFrac_C, pderivFrac_C,
        pderivFrac_sub, pderivFrac_sub, pderivFrac_toRat, pderivFrac_toRat, pderivFrac_toRat, pderivFrac_toRat,
        pderiv_X, pderiv_X, pderiv_X, pderiv_X, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (6 : Fin 11) ≠ 7),
        Pi.single_eq_of_ne (by decide : (8 : Fin 11) ≠ 7),
        Pi.single_eq_of_ne (by decide : (9 : Fin 11) ≠ 7),
        pderivFrac_sub, pderivFrac_div, pderivFrac_div, pderivFrac_sub, pderivFrac_div, pderivFrac_div,
        hfree11 2 7 P_o hPo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
        hfree11 2 7 Q_o hQo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
        hfree11 3 7 P_o hPo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
        hfree11 3 7 Q_o hQo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
        hfree11 5 7 P_o hPo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
        hfree11 5 7 Q_o hQo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X])] at hd7
      simp only [toRat_one, toRat_zero, sub_zero, sub_self, zero_mul, mul_zero, add_zero, zero_add, mul_one, zero_div] at hd7
      let f4 : Fin 8 → Fin 11 := fun x ↦ if x = 1 then 5 else if x = 2 then 6 else if x = 3 then 7 else 0
      refine hpull f4 f4_123_inj ?_
      have hcr4 : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ {1, 2, 3} →
          aeval (cubeRestrict P 4) R = toRat (rename f4 R) := fun R hRv ↦ by
        rw [← toRat_rename_eq_aeval]; refine aeval_congr_vars fun x hx ↦ ?_
        have : x = 1 ∨ x = 2 ∨ x = 3 := by have := hRv hx; simp at this; tauto
        rcases this with rfl | rfl | rfl <;> rfl
      rw [hcr4 P_o hPo_v, hcr4 Q_o hQo_v] at hd7
      dsimp only [f4]; rw [pderivFrac_div, map_mul]; exact hd7.symm
  -- Hence `G` is linear: `G = g₀ + (c₄ c₅) X₁ + (c₆ c₄) X₂ + (c₆ c₅) X₃`!
  have hG_lin : ∃ g₀ : K, G = algebraMap K _ g₀ + algebraMap K _ (c₄ * c₅) * toRat (X 1) +
      algebraMap K _ (c₆ * c₄) * toRat (X 2) + algebraMap K _ (c₆ * c₅) * toRat (X 3) := by
    have hdiff0 : ∀ j : Fin 8, pderivFrac j (G - (algebraMap K _ (c₄ * c₅) * toRat (X 1) +
        algebraMap K _ (c₆ * c₄) * toRat (X 2) + algebraMap K _ (c₆ * c₅) * toRat (X 3))) = 0 := by
      intro j
      have hG_free : ∀ v : Fin 8, v ∉ ({1, 2, 3} : Finset (Fin 8)) → pderivFrac v G = 0 := fun v hv ↦ by
        have hPv : pderiv v P_o = 0 := pderiv_eq_zero_of_notMem_vars (fun hm ↦ hv (hPo_v hm))
        have hQv : pderiv v Q_o = 0 := pderiv_eq_zero_of_notMem_vars (fun hm ↦ hv (hQo_v hm))
        simp only [G, pderivFrac_div, pderivFrac_toRat, hPv, hQv, toRat_zero, zero_mul, mul_zero, sub_self, zero_div]
      rw [pderivFrac_sub, pderivFrac_add, pderivFrac_add, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul,
        pderivFrac_C, pderivFrac_C, pderivFrac_C, pderivFrac_toRat, pderivFrac_toRat, pderivFrac_toRat,
        pderiv_X, pderiv_X, pderiv_X]
      have hfin8 : ∀ x : Fin 8, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
      rcases hfin8 j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hG_free 0 (by decide)]; simp
      · rw [hG_pd 1 (c₄ * c₅) (Or.inl ⟨rfl, rfl⟩)]; simp
      · rw [hG_pd 2 (c₆ * c₄) (Or.inr (Or.inl ⟨rfl, rfl⟩))]; simp
      · rw [hG_pd 3 (c₆ * c₅) (Or.inr (Or.inr ⟨rfl, rfl⟩))]; simp
      · rw [hG_free 4 (by decide)]; simp
      · rw [hG_free 5 (by decide)]; simp
      · rw [hG_free 6 (by decide)]; simp
      · rw [hG_free 7 (by decide)]; simp
    obtain ⟨g₀, hg₀⟩ := exists_eq_algebraMap_of_pderivFrac_eq_zero hdiff0
    exact ⟨g₀, by linear_combination hg₀⟩
  obtain ⟨g₀, hG_eq⟩ := hG_lin
  -- Differentiate `hup45` wrt `X 1`: gives `mobDeriv11 h₀ (X 1) = c₆ * c₄ * c₅`, forcing `h₀.2.2.1 = 0`!
  have hh₀_lin : h₀.2.2.1 = 0 := by
    have hd1 := congrArg (pderivFrac 1) hup45
    have hG_lo2 : aeval (cubeRestrict P 2) P_o / aeval (cubeRestrict P 2) Q_o =
        algebraMap K _ g₀ + algebraMap K _ (c₄ * c₅) * toRat (X 1) +
        algebraMap K _ (c₆ * c₄) * toRat (X 3) + algebraMap K _ (c₆ * c₅) * toRat (X 4) := by
      have hpol : P_o = (C g₀ + C (c₄ * c₅) * X 1 + C (c₆ * c₄) * X 2 + C (c₆ * c₅) * X 3) * Q_o := by
        apply toRat_injective
        simp only [G] at hG_eq; field_simp [toRat_ne_zero_iff.mpr hQo_ne] at hG_eq
        simp only [toRat_add, toRat_C_eq, map_mul] at hG_eq ⊢; linear_combination hG_eq
      have hev := congrArg (aeval (cubeRestrict P 2)) hpol
      simp only [map_add, map_mul, aeval_C, aeval_X, cubeRestrict, cubeVertex, solCoord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hev
      have hQ2 : aeval (cubeRestrict P 2) Q_o ≠ 0 := (hlo_sol 2).2.1
      field_simp [hQ2]; simp only [map_mul] at hev ⊢; linear_combination hev
    have hfree1 : ∀ (c : Fin 8) (R : MvPolynomial (Fin 8) K), R.vars ⊆ {1, 2, 3} →
        (∀ x ∈ ({1, 2, 3} : Finset (Fin 8)), pderivFrac 1 (cubeRestrict P c x) = 0) →
        pderivFrac 1 (aeval (cubeRestrict P c) R) = 0 := fun c R hRv h0 ↦ by
      rw [pderivFrac_aeval, Finset.sum_eq_zero]
      intro x _; by_cases hx : x ∈ R.vars
      · rw [h0 x (hRv hx), mul_zero]
      · rw [pderiv_eq_zero_of_notMem_vars hx, map_zero, zero_mul]
    rw [hG_lo2] at hd1
    have hmob1 : pderivFrac 1 (mobRat11 h₀ (toRat (X 1))) = mobDeriv11 h₀ (toRat (X 1)) := by
      simp only [mobRat11, mobDeriv11, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
        pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, gdet, map_sub, map_mul,
        zero_mul, mul_one, zero_add, add_zero]; ring
    have hmob2 : pderivFrac 1 (mobRat11 h₀ (toRat (X 2))) = 0 := by
      simp only [mobRat11, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide : (2 : Fin 11) ≠ 1), toRat_zero,
        zero_mul, mul_zero, add_zero, sub_self, zero_div]
    rw [pderivFrac_add, pderivFrac_sub, hmob1, hmob2, sub_zero, pderivFrac_mul, pderivFrac_C, zero_mul, zero_add,
      pderivFrac_sub, pderivFrac_add, pderivFrac_mul, pderivFrac_mul, pderivFrac_C, pderivFrac_C,
      pderivFrac_sub, pderivFrac_sub, pderivFrac_sub, pderivFrac_add, pderivFrac_add, pderivFrac_add,
      pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_C, pderivFrac_C, pderivFrac_C, pderivFrac_C,
      pderivFrac_div, pderivFrac_sub, pderivFrac_div, pderivFrac_div,
      hfree1 3 P_o hPo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
      hfree1 3 Q_o hQo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
      hfree1 4 P_o hPo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
      hfree1 4 Q_o hQo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
      hfree1 5 P_o hPo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
      hfree1 5 Q_o hQo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X])] at hd1
    simp only [pderivFrac_toRat, pderiv_X, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (3 : Fin 11) ≠ 1), Pi.single_eq_of_ne (by decide : (4 : Fin 11) ≠ 1),
      Pi.single_eq_of_ne (by decide : (6 : Fin 11) ≠ 1), Pi.single_eq_of_ne (by decide : (7 : Fin 11) ≠ 1),
      Pi.single_eq_of_ne (by decide : (8 : Fin 11) ≠ 1), Pi.single_eq_of_ne (by decide : (9 : Fin 11) ≠ 1),
      toRat_one, toRat_zero, zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, sub_self, zero_div, mul_one] at hd1
    have hconst : mobDeriv11 h₀ (toRat (X 1)) = algebraMap K _ (c₆ * (c₄ * c₅)) := by
      rw [map_mul]; linear_combination hd1
    have hd1_c := congrArg (pderivFrac 1) hconst
    rw [pderivFrac_C] at hd1_c
    have hden1 : algebraMap K (RatF (Fin 11) K) h₀.2.2.1 * toRat (X 1) +
        algebraMap K (RatF (Fin 11) K) h₀.2.2.2 ≠ 0 := by
      intro h0
      have hp : C h₀.2.2.1 * X 1 + C h₀.2.2.2 = (0 : MvPolynomial (Fin 11) K) :=
        toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero, htoC11, htoC11]; exact h0)
      have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) hp
      have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (1 : K))) hp
      simp at e0 e1; exact hh₀ (by simp [gdet, e0, show h₀.2.2.1 = 0 by linear_combination e1 - e0])
    simp only [mobDeriv11, pderivFrac_div, pderivFrac_C, sq, pderivFrac_mul, pderivFrac_add,
      pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, zero_mul, mul_one, zero_add, add_zero,
      zero_sub, neg_eq_zero, div_eq_zero_iff] at hd1_c
    have hnum0 := hd1_c.resolve_right (mul_ne_zero (mul_ne_zero hden1 hden1) (mul_ne_zero hden1 hden1))
    have hfac : (2 * algebraMap K (RatF (Fin 11) K) (gdet h₀) *
        (algebraMap K (RatF (Fin 11) K) h₀.2.2.1 * toRat (X 1) + algebraMap K (RatF (Fin 11) K) h₀.2.2.2)) *
        algebraMap K (RatF (Fin 11) K) h₀.2.2.1 = 0 := by linear_combination hnum0
    have hc := (mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) ((map_ne_zero _).mpr hh₀)) hden1)
    exact (algebraMap K (RatF (Fin 11) K)).injective (hc.trans (map_zero _).symm)
  -- Step 7: Both `d.Phi` and `d.Psi` are linear polynomials ⇒ `d.B, d.C_p` are nonzero constants ⇒ `P.totalDegree ≤ 1`!
  have hh₀_d : h₀.2.2.2 ≠ 0 := fun h4 ↦ hh₀ (by simp [gdet, hh₀_lin, h4])
  let Le : MvPolynomial (Fin 8) K := C (h₀.1 / h₀.2.2.2) * X 0 + C (h₀.2.1 / h₀.2.2.2 + c₀) +
    C c₄ * X 4 + C c₅ * X 5 + C c₆ * X 6
  let Lo : MvPolynomial (Fin 8) K := X 7 + C g₀ + C (c₄ * c₅) * X 1 + C (c₆ * c₄) * X 2 + C (c₆ * c₅) * X 3
  have hA_eq : d.A = Le * d.B := by
    apply toRat_injective
    have hB0 : toRat d.B ≠ 0 := toRat_ne_zero_iff.mpr (d.B_ne_zero hirr hvars)
    have hPhi_L : d.Phi = toRat Le := by
      simp only [F] at hF_lin
      rw [hPhi, hF_lin]; simp only [mobRat8, hh₀_lin, Le, map_zero, zero_mul, zero_add,
        toRat_mul, toRat_C_eq, map_div₀, map_add]
      field_simp [(map_ne_zero (algebraMap K (RatF (Fin 8) K))).mpr hh₀_d]; ring
    simp only [ParityPencilData.Phi] at hPhi_L
    rw [toRat_mul, ← hPhi_L, div_mul_cancel₀ _ hB0]
  have hD_eq : d.D = Lo * d.C_p := by
    apply toRat_injective
    have hC0 : toRat d.C_p ≠ 0 := toRat_ne_zero_iff.mpr (d.C_ne_zero hirr hvars)
    have hPsi_L : d.Psi = toRat Lo := by
      simp only [G] at hG_eq
      rw [hPsi, hG_eq]; simp only [Lo, toRat_add, toRat_mul, toRat_C_eq]; ring
    simp only [ParityPencilData.Psi] at hPsi_L
    rw [toRat_mul, ← hPsi_L, div_mul_cancel₀ _ hC0]
  have hB_unit : IsUnit d.B := (isRelPrime_A_B_of_irred d hirr hvars) ⟨Le, by rw [hA_eq, mul_comm]⟩ dvd_rfl
  have hC_unit : IsUnit d.C_p := (d.isRelPrime_C_D hirr hvars) dvd_rfl ⟨Lo, by rw [hD_eq, mul_comm]⟩
  have hB_deg : d.B.totalDegree = 0 := by
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hB_unit
    have hu0 : u ≠ 0 := fun hz ↦ by rw [hz, mul_zero] at hu; exact zero_ne_one hu
    have h0 := totalDegree_mul_eq_add (d.B_ne_zero hirr hvars) hu0
    rw [hu, totalDegree_one] at h0; omega
  have hC_deg : d.C_p.totalDegree = 0 := by
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hC_unit
    have hu0 : u ≠ 0 := fun hz ↦ by rw [hz, mul_zero] at hu; exact zero_ne_one hu
    have h0 := totalDegree_mul_eq_add (d.C_ne_zero hirr hvars) hu0
    rw [hu, totalDegree_one] at h0; omega
  have hLe_deg : Le.totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
        ((totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]))
        (by rw [totalDegree_C]; exact Nat.zero_le 1)))
        ((totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]))))
      ((totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]))))
      ((totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])))
  have hLo_deg : Lo.totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
        (by rw [totalDegree_X]) (by rw [totalDegree_C]; exact Nat.zero_le 1)))
        ((totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]))))
      ((totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]))))
      ((totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])))
  have hP_deg : P.totalDegree ≤ 1 := by
    rw [d.hP_eq, hA_eq, hD_eq]
    have hBC : (d.B * d.C_p).totalDegree = 0 := by
      have h := totalDegree_mul_eq_add (d.B_ne_zero hirr hvars) (d.C_ne_zero hirr hvars); omega
    have hfac : Le * d.B * d.C_p - d.B * (Lo * d.C_p) = (d.B * d.C_p) * (Le - Lo) := by ring
    rw [hfac]
    exact (totalDegree_mul _ _).trans (by rw [hBC, zero_add]; exact (totalDegree_sub _ _).trans (max_le hLe_deg hLo_deg))
  exact irrClass_of_totalDegree_le_one hP_deg hvars hGA



end ParityRank2Pivot1Proof

end

end IntegrableSystems.CubeType.O2Direct
