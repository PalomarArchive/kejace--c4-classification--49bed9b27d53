module

public import IntegrableSystems.Classification.O2Direct.ParityRank2Lower3Rev

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial Matrix
open ParityPencil ParityPencilData CornerReversal

noncomputable section

variable {K : Type*} [Field K]

/-- Step 1b-i of `exists_quad_of_isLowerRank3`: extract `u5` with `R45 = -Q5 / Q4` and `Q5 ∣ W4`, `IsRelPrime Q4 Q5`. -/
private theorem exists_u5_of_isLowerRank3 [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ)
    (hr3 : d.IsLowerRank3) :
    ∃ (u5 : MvPolynomial (Fin 8) K) (lam : Fin 4 → RatF (Fin 11) K),
      lam 0 ≠ 0 ∧
      lam 0 * embLo 0 (pderivFrac 4 d.Phi) + lam 1 * embLo 1 (pderivFrac 4 d.Phi) = 0 ∧
      lam 0 * embLo 0 (pderivFrac 5 d.Phi) + lam 2 * embLo 2 (pderivFrac 4 d.Phi) = 0 ∧
      lam 0 * embLo 0 (pderivFrac 6 d.Phi) + lam 3 * embLo 3 (pderivFrac 4 d.Phi) = 0 ∧
      lam 0 * embLo 0 (pderivFrac 0 d.Phi) + lam 1 * embLo 1 (pderivFrac 0 d.Phi) +
        lam 2 * embLo 2 (pderivFrac 0 d.Phi) + lam 3 * embLo 3 (pderivFrac 0 d.Phi) = 0 ∧
      embLo 0 (pderivFrac 4 d.Phi / pderivFrac 6 d.Phi) *
        (embLo 1 (pderivFrac 4 d.Phi / pderivFrac 6 d.Phi))⁻¹ *
        embLo 3 (pderivFrac 4 d.Phi / pderivFrac 5 d.Phi) = -1 ∧
      embLo 0 (pderivFrac 5 d.Phi / pderivFrac 6 d.Phi) *
        (embLo 2 (pderivFrac 4 d.Phi / pderivFrac 6 d.Phi))⁻¹ *
        embLo 3 (pderivFrac 4 d.Phi / pderivFrac 6 d.Phi) = -1 ∧
      pderivFrac 5 (pderivFrac 4 d.Phi / pderivFrac 6 d.Phi) = 0 ∧
      pderivFrac 4 (pderivFrac 5 d.Phi / pderivFrac 6 d.Phi) = 0 ∧
      u5 ≠ 0 ∧ u5.vars ⊆ {0, 4} ∧
      IsRelPrime (-rename (Equiv.swap 4 5) u5) u5 ∧
      (-rename (Equiv.swap 4 5) u5) ∣ (d.B * pderiv 4 d.A - d.A * pderiv 4 d.B) ∧
      pderivFrac 4 d.Phi / pderivFrac 5 d.Phi = -toRat (rename (Equiv.swap 4 5) u5) / toRat u5 := by
  obtain ⟨lam, hlam0_ne, heq_x5, heq_x6, heq_x8, heq_x0, htri1, htri2, htri3,
    hR45_d6, hR46_d5, hR56_d4⟩ := triangle_ratios_of_isLowerRank3 d hirr hvars hr3
  let R45 : RatF (Fin 8) K := pderivFrac 4 d.Phi / pderivFrac 5 d.Phi
  let R46 : RatF (Fin 8) K := pderivFrac 4 d.Phi / pderivFrac 6 d.Phi
  let R56 : RatF (Fin 8) K := pderivFrac 5 d.Phi / pderivFrac 6 d.Phi
  have hR45_ne : R45 ≠ 0 := div_ne_zero (d.pderivFrac_Phi_ne_zero hirr hvars (by decide))
    (d.pderivFrac_Phi_ne_zero hirr hvars (by decide))
  have hR46_ne : R46 ≠ 0 := div_ne_zero (d.pderivFrac_Phi_ne_zero hirr hvars (by decide))
    (d.pderivFrac_Phi_ne_zero hirr hvars (by decide))
  have hR56_ne : R56 ≠ 0 := div_ne_zero (d.pderivFrac_Phi_ne_zero hirr hvars (by decide))
    (d.pderivFrac_Phi_ne_zero hirr hvars (by decide))
  have hR_odd : ∀ (a b : Fin 8) (s : Fin 8), s ∈ oddSlots →
      pderivFrac s (pderivFrac a d.Phi / pderivFrac b d.Phi) = 0 := fun a b s hs ↦ by
    rw [pderivFrac_div, pderivFrac_comm s a, pderivFrac_comm s b,
      d.pderivFrac_Phi_eq_zero_of_odd hs, pderivFrac_zero, pderivFrac_zero]; simp
  -- Now write `R45 = W₄ / W₅ = u₄ / u₅` in lowest terms (`IsRelPrime u₄ u₅`):
  let W4 := d.B * pderiv 4 d.A - d.A * pderiv 4 d.B
  let W5 := d.B * pderiv 5 d.A - d.A * pderiv 5 d.B
  let W6 := d.B * pderiv 6 d.A - d.A * pderiv 6 d.B
  have hW4_ne : W4 ≠ 0 := d.wronskian_even_ne_zero hirr hvars (by decide)
  have hW5_ne : W5 ≠ 0 := d.wronskian_even_ne_zero hirr hvars (by decide)
  have hW6_ne : W6 ≠ 0 := d.wronskian_even_ne_zero hirr hvars (by decide)
  have hR45_W : R45 = toRat W4 / toRat W5 := by
    simp only [R45, d.pderivFrac_Phi_eq, W4, W5]
    have hB : toRat d.B ≠ 0 := toRat_ne_zero_iff.mpr (d.B_ne_zero hirr hvars)
    field_simp [hB]
  have hR46_W : R46 = toRat W4 / toRat W6 := by
    simp only [R46, d.pderivFrac_Phi_eq, W4, W6]
    have hB : toRat d.B ≠ 0 := toRat_ne_zero_iff.mpr (d.B_ne_zero hirr hvars)
    field_simp [hB]
  have hR56_W : R56 = toRat W5 / toRat W6 := by
    simp only [R56, d.pderivFrac_Phi_eq, W5, W6]
    have hB : toRat d.B ≠ 0 := toRat_ne_zero_iff.mpr (d.B_ne_zero hirr hvars)
    field_simp [hB]
  obtain ⟨u4, u5, hu5_ne, hu45_rp, hu4_v0, hu5_v0, hR45_eq⟩ :=
    exists_vars_subset_of_pderivFrac_eq_zero (S := {0, 4, 5}) (f := R45) fun s hs ↦ by
      fin_cases s
      · exact absurd (by decide) hs
      · exact hR_odd 4 5 1 (by decide)
      · exact hR_odd 4 5 2 (by decide)
      · exact hR_odd 4 5 3 (by decide)
      · exact absurd (by decide) hs
      · exact absurd (by decide) hs
      · exact hR45_d6
      · exact hR_odd 4 5 7 (by decide)
  have hu4_ne : u4 ≠ 0 := fun h0 ↦ hR45_ne (by rw [hR45_eq, h0, toRat_zero, zero_div])
  have hcross45 : u4 * W5 = u5 * W4 := toRat_injective (by
    have h1 : toRat u4 / toRat u5 = toRat W4 / toRat W5 := hR45_eq.symm.trans hR45_W
    rw [div_eq_div_iff (toRat_ne_zero_iff.mpr hu5_ne) (toRat_ne_zero_iff.mpr hW5_ne)] at h1
    rw [mul_comm (toRat W4)] at h1
    simpa only [toRat_mul] using h1)
  have hu4_dvd_W4 : u4 ∣ W4 := hu45_rp.dvd_of_dvd_mul_left ⟨W5, hcross45.symm⟩
  have hu5_dvd_W5 : u5 ∣ W5 := hu45_rp.symm.dvd_of_dvd_mul_left ⟨W4, hcross45⟩
  have hu4_vars : u4.vars ⊆ {0, 5} := by
    obtain ⟨q, hq⟩ := hu4_dvd_W4
    have hq0 : q ≠ 0 := fun h ↦ hW4_ne (by rw [hq, h, mul_zero])
    intro v hv
    have hv0 := hu4_v0 hv
    have hvW : v ∈ W4.vars := by
      rw [mem_vars_iff_degreeOf_ne_zero, hq, degreeOf_mul_eq_add hu4_ne hq0 v]
      have := mem_vars_iff_degreeOf_ne_zero.mp hv; omega
    have h4n : v ≠ 4 := (Finset.mem_erase.mp (wronskian_even_vars_subset d (s := 4) (by decide) hvW)).1
    rcases Finset.mem_insert.mp hv0 with rfl | hv0'
    · exact Finset.mem_insert_self 0 _
    · rcases Finset.mem_insert.mp hv0' with rfl | hv0''
      · exact absurd rfl h4n
      · exact Finset.mem_insert_of_mem hv0''
  have hu5_vars : u5.vars ⊆ {0, 4} := by
    obtain ⟨q, hq⟩ := hu5_dvd_W5
    have hq0 : q ≠ 0 := fun h ↦ hW5_ne (by rw [hq, h, mul_zero])
    intro v hv
    have hv0 := hu5_v0 hv
    have hvW : v ∈ W5.vars := by
      rw [mem_vars_iff_degreeOf_ne_zero, hq, degreeOf_mul_eq_add hu5_ne hq0 v]
      have := mem_vars_iff_degreeOf_ne_zero.mp hv; omega
    have h5n : v ≠ 5 := (Finset.mem_erase.mp (wronskian_even_vars_subset d (s := 5) (by decide) hvW)).1
    rcases Finset.mem_insert.mp hv0 with rfl | hv0'
    · exact Finset.mem_insert_self 0 _
    · rcases Finset.mem_insert.mp hv0' with rfl | hv0''
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self 4)
      · exact absurd (Finset.mem_singleton.mp hv0'') h5n
  -- Plug `R45 = toRat u4 / toRat u5` into `htri1` ⇒ `u4 = -rename (swap 4 5) u5`!
  have hu4_eq_neg_u5 : u4 = -rename (Equiv.swap 4 5) u5 := by
    -- In `htri1`:
    -- `lo0`: `u4(x0, x6) / u5(x0, x5)`
    -- `lo1⁻¹`: `u5(x0, x5) / u4(x0, x7)`
    -- `lo2`: `u4(x0, x7) / u5(x0, x6)`
    -- Product = `u4(x0, x6) / u5(x0, x6) = -1`!
    have heq_u : rename (loInj 0) u4 = -rename (loInj 2) u5 := by
      change embLo 0 R45 * (embLo 1 R45)⁻¹ * embLo 2 R45 = -1 at htri1
      rw [hR45_eq] at htri1
      simp only [map_div₀, embLo_toRat, inv_div] at htri1
      have h5_01 : rename (loInj 0) u5 = rename (loInj 1) u5 := by
        rw [MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
        have : s = 0 ∨ s = 4 := by have := hu5_vars hs; simp at this; exact this
        rcases this with rfl | rfl <;> exact congrArg MvPolynomial.X (by decide)
      have h7_12 : rename (loInj 1) u4 = rename (loInj 2) u4 := by
        rw [MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
        have : s = 0 ∨ s = 5 := by have := hu4_vars hs; simp at this; exact this
        rcases this with rfl | rfl <;> exact congrArg MvPolynomial.X (by decide)
      have h6_02 : rename (loInj 0) u4 = rename (loInj 2) (rename (Equiv.swap 4 5) u4) := by
        rw [rename_rename, MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
        have : s = 0 ∨ s = 5 := by have := hu4_vars hs; simp at this; exact this
        rcases this with rfl | rfl <;> exact congrArg MvPolynomial.X (by decide)
      rw [h5_01, h7_12] at htri1
      obtain ⟨x0, hx0⟩ : ∃ x, x = toRat (rename (loInj 0) u4) := ⟨_, rfl⟩
      obtain ⟨x1, hx1⟩ : ∃ x, x = toRat (rename (loInj 1) u5) := ⟨_, rfl⟩
      obtain ⟨x2, hx2⟩ : ∃ x, x = toRat (rename (loInj 2) u4) := ⟨_, rfl⟩
      obtain ⟨x3, hx3⟩ : ∃ x, x = toRat (rename (loInj 2) u5) := ⟨_, rfl⟩
      rw [← hx0, ← hx1, ← hx2, ← hx3] at htri1
      have hne1 : x1 ≠ 0 := hx1 ▸ toRat_ne_zero_iff.mpr (fun h0 ↦ hu5_ne (rename_injective _ (loInj_injective 1) (h0.trans (map_zero _).symm)))
      have hne2 : x2 ≠ 0 := hx2 ▸ toRat_ne_zero_iff.mpr (fun h0 ↦ hu4_ne (rename_injective _ (loInj_injective 2) (h0.trans (map_zero _).symm)))
      have hne3 : x3 ≠ 0 := hx3 ▸ toRat_ne_zero_iff.mpr (fun h0 ↦ hu5_ne (rename_injective _ (loInj_injective 2) (h0.trans (map_zero _).symm)))
      have hsimp : x0 / x3 = -1 := by
        field_simp [hne1, hne2, hne3] at htri1 ⊢; linear_combination htri1
      apply toRat_injective
      rw [show toRat (-(rename (loInj 2) u5)) = -toRat (rename (loInj 2) u5) from map_neg _ _, ← hx0, ← hx3]
      rw [div_eq_iff hne3] at hsimp; linear_combination hsimp
    -- Now `rename (loInj 0) u4 = rename (loInj 0) (-rename (swap 4 5) u5)`!
    apply rename_injective (loInj 0) (loInj_injective 0)
    rw [heq_u, map_neg, rename_rename]
    congr 1
    rw [MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]
    refine aeval_congr_vars fun s hs ↦ ?_
    have : s = 0 ∨ s = 4 := by have := hu5_vars hs; simp at this; exact this
    rcases this with rfl | rfl <;> exact congrArg MvPolynomial.X (by decide)
  exact ⟨u5, lam, hlam0_ne, heq_x5, heq_x6, heq_x8, heq_x0, htri2, htri3, hR46_d5, hR56_d4,
    hu5_ne, hu5_vars, hu4_eq_neg_u5 ▸ hu45_rp, hu4_eq_neg_u5 ▸ hu4_dvd_W4,
    by change R45 = _; rw [hR45_eq, hu4_eq_neg_u5, show toRat (-rename (Equiv.swap 4 5) u5) = -toRat (rename (Equiv.swap 4 5) u5) from RingHom.map_neg _ _]⟩

/-- Helper for `exists_Q4_S_of_isLowerRank3`: deduce `R46 = toRat Q6 / toRat Q4` from the triangle
cocycle identities `htri2`, `htri3`, `hR46_d5`, `hR56_d4`. -/
private theorem R46_eq_Q6_div_Q4 [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hvars : P.vars = Finset.univ)
    {u5 Q4 Q5 Q6 : MvPolynomial (Fin 8) K}
    (hu5_ne : u5 ≠ 0) (hu5_vars : u5.vars ⊆ {0, 4})
    (hQ4_def : Q4 = u5)
    (hQ5_def : Q5 = rename (Equiv.swap 4 5) u5)
    (hQ6_def : Q6 = rename (Equiv.swap 4 6) u5)
    (hQ4_ne : Q4 ≠ 0) (hQ5_ne : Q5 ≠ 0) (hQ6_ne : Q6 ≠ 0)
    (hQ4_vars : Q4.vars ⊆ {0, 4}) (hQ5_vars : Q5.vars ⊆ {0, 5}) (hQ6_vars : Q6.vars ⊆ {0, 6})
    (hR45_Q : pderivFrac 4 d.Phi / pderivFrac 5 d.Phi = -toRat Q5 / toRat Q4)
    (htri2 : embLo 0 (pderivFrac 4 d.Phi / pderivFrac 6 d.Phi) *
        (embLo 1 (pderivFrac 4 d.Phi / pderivFrac 6 d.Phi))⁻¹ *
        embLo 3 (pderivFrac 4 d.Phi / pderivFrac 5 d.Phi) = -1)
    (htri3 : embLo 0 (pderivFrac 5 d.Phi / pderivFrac 6 d.Phi) *
        (embLo 2 (pderivFrac 4 d.Phi / pderivFrac 6 d.Phi))⁻¹ *
        embLo 3 (pderivFrac 4 d.Phi / pderivFrac 6 d.Phi) = -1)
    (hR46_d5 : pderivFrac 5 (pderivFrac 4 d.Phi / pderivFrac 6 d.Phi) = 0)
    (hR56_d4 : pderivFrac 4 (pderivFrac 5 d.Phi / pderivFrac 6 d.Phi) = 0) :
    pderivFrac 4 d.Phi / pderivFrac 6 d.Phi = toRat Q6 / toRat Q4 := by
  have _ := hu5_ne
  let R45 : RatF (Fin 8) K := pderivFrac 4 d.Phi / pderivFrac 5 d.Phi
  let R46 : RatF (Fin 8) K := pderivFrac 4 d.Phi / pderivFrac 6 d.Phi
  let R56 : RatF (Fin 8) K := pderivFrac 5 d.Phi / pderivFrac 6 d.Phi
  have hR46_ne : R46 ≠ 0 := div_ne_zero (d.pderivFrac_Phi_ne_zero hirr hvars (by decide))
    (d.pderivFrac_Phi_ne_zero hirr hvars (by decide))
  have hR_odd : ∀ (a b : Fin 8) (s : Fin 8), s ∈ oddSlots →
      pderivFrac s (pderivFrac a d.Phi / pderivFrac b d.Phi) = 0 := fun a b s hs ↦ by
    rw [pderivFrac_div, pderivFrac_comm s a, pderivFrac_comm s b,
      d.pderivFrac_Phi_eq_zero_of_odd hs, pderivFrac_zero, pderivFrac_zero]; simp
  have hpd_even : ∀ (f : RatF (Fin 8) K), (∀ s ∈ oddSlots, pderivFrac s f = 0) →
      ∀ (ℓ : Fin 4) (u : Fin 11),
        (∀ s ∈ evenSlots, faceMap ℓ s ≠ u) → pderivFrac u (embLo ℓ f) = 0 := by
    intro f hf ℓ u hall
    rw [pderivFrac_embLo]
    split_ifs with h
    · by_cases hs : h.choose ∈ evenSlots
      · have hs7 : h.choose ≠ 7 := fun hh ↦ absurd (hh ▸ hs) (by decide)
        exact absurd ((loInj_eq_faceMap ℓ hs7).symm.trans h.choose_spec) (hall h.choose hs)
      · have hso : h.choose ∈ oddSlots := by
          have hu : h.choose ∈ evenSlots ∪ oddSlots := by rw [evenSlots_union_oddSlots]; exact mem_univ _
          exact (mem_union.mp hu).resolve_left hs
        rw [hf h.choose hso, map_zero]
    · rfl
  have hpd_even_hit : ∀ (f : RatF (Fin 8) K) (ℓ : Fin 4) (s : Fin 8), s ∈ evenSlots →
      pderivFrac (faceMap ℓ s) (embLo ℓ f) = embLo ℓ (pderivFrac s f) := by
    intro f ℓ s hs
    have hs7 : s ≠ 7 := fun h ↦ absurd (h ▸ hs) (by decide)
    rw [pderivFrac_embLo, dite_eq_left ⟨s, (loInj_eq_faceMap ℓ hs7)⟩]
    have hch : (⟨s, loInj_eq_faceMap ℓ hs7⟩ : ∃ t : Fin 8, loInj ℓ t = faceMap ℓ s).choose = s :=
      loInj_injective ℓ ((⟨s, loInj_eq_faceMap ℓ hs7⟩ : ∃ t : Fin 8, loInj ℓ t = faceMap ℓ s).choose_spec.trans
        (loInj_eq_faceMap ℓ hs7).symm)
    rw [hch]
  obtain ⟨T, hT_def⟩ : ∃ x : RatF (Fin 8) K, x = R46 * toRat Q4 / toRat Q6 := ⟨_, rfl⟩
  have hT_ne : T ≠ 0 := hT_def ▸ div_ne_zero (mul_ne_zero hR46_ne (toRat_ne_zero_iff.mpr hQ4_ne)) (toRat_ne_zero_iff.mpr hQ6_ne)
  have hT_01 : embLo 0 T = embLo 1 T := by
    rw [hT_def]
    simp only [map_div₀, map_mul, embLo_toRat]
    change embLo 0 R46 * (embLo 1 R46)⁻¹ * embLo 3 (pderivFrac 4 d.Phi / pderivFrac 5 d.Phi) = -1 at htri2
    rw [hR45_Q] at htri2
    simp only [map_div₀, map_neg, embLo_toRat] at htri2
    have hQ4_01 : rename (loInj 0) Q4 = rename (loInj 1) Q4 := by
      rw [MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
      have : s = 0 ∨ s = 4 := by have := hQ4_vars hs; simp at this; exact this
      rcases this with rfl | rfl <;> exact congrArg MvPolynomial.X (by decide)
    have hQ6_03 : rename (loInj 3) Q4 = rename (loInj 0) Q6 := by
      rw [hQ4_def, hQ6_def, rename_rename]; rw [MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
      have : s = 0 ∨ s = 4 := by have := hu5_vars hs; simp at this; exact this
      rcases this with rfl | rfl <;> exact congrArg MvPolynomial.X (by decide)
    have hQ6_13 : rename (loInj 3) Q5 = rename (loInj 1) Q6 := by
      rw [hQ5_def, hQ6_def, rename_rename, rename_rename]; rw [MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
      have : s = 0 ∨ s = 4 := by have := hu5_vars hs; simp at this; exact this
      rcases this with rfl | rfl <;> exact congrArg MvPolynomial.X (by decide)
    rw [hQ4_01]
    rw [hQ6_03, hQ6_13] at htri2
    obtain ⟨a0, ha0⟩ : ∃ x, x = embLo 0 R46 := ⟨_, rfl⟩
    obtain ⟨a1, ha1⟩ : ∃ x, x = embLo 1 R46 := ⟨_, rfl⟩
    obtain ⟨q0, hq0⟩ : ∃ x, x = toRat (rename (loInj 0) Q6) := ⟨_, rfl⟩
    obtain ⟨q1, hq1⟩ : ∃ x, x = toRat (rename (loInj 1) Q6) := ⟨_, rfl⟩
    obtain ⟨p1, hp1⟩ : ∃ x, x = toRat (rename (loInj 1) Q4) := ⟨_, rfl⟩
    rw [← ha0, ← ha1, ← hq0, ← hq1] at htri2
    rw [← ha0, ← ha1, ← hq0, ← hq1, ← hp1]
    have hne1 : a1 ≠ 0 := ha1 ▸ (map_ne_zero (embLo (K := K) 1)).mpr hR46_ne
    have hne2 : q0 ≠ 0 := hq0 ▸ toRat_ne_zero_iff.mpr (fun h0 ↦ hQ6_ne (rename_injective _ (loInj_injective 0) (h0.trans (map_zero _).symm)))
    have hne3 : q1 ≠ 0 := hq1 ▸ toRat_ne_zero_iff.mpr (fun h0 ↦ hQ6_ne (rename_injective _ (loInj_injective 1) (h0.trans (map_zero _).symm)))
    rw [div_eq_div_iff hne2 hne3]
    have htri2' : a0 * q1 = a1 * q0 := by
      have h2 := congrArg (· * (a1 * q0)) htri2
      have h3 : a0 * a1⁻¹ * (-q1 / q0) * (a1 * q0) = -(a0 * q1) := by field_simp [hne1, hne2]
      rw [h3] at h2; linear_combination -h2
    linear_combination p1 * htri2'
  have hT_odd : ∀ s ∈ oddSlots, pderivFrac s T = 0 := fun s hs ↦ by
    have hs0 : s ≠ 0 := fun h ↦ absurd (h ▸ hs) (by decide)
    have hs4 : s ≠ 4 := fun h ↦ absurd (h ▸ hs) (by decide)
    have hs6 : s ≠ 6 := fun h ↦ absurd (h ▸ hs) (by decide)
    have hQ4_s : s ∉ Q4.vars := fun hm ↦ by
      have := hQ4_vars hm; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h
      · exact hs0 h
      · exact hs4 h
    have hQ6_s : s ∉ Q6.vars := fun hm ↦ by
      have := hQ6_vars hm; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h
      · exact hs0 h
      · exact hs6 h
    have hR46_s : pderivFrac s R46 = 0 := hR_odd 4 6 s hs
    rw [hT_def, pderivFrac_div, pderivFrac_mul, hR46_s,
      pderivFrac_toRat, pderivFrac_toRat,
      pderiv_eq_zero_of_notMem_vars hQ4_s, pderiv_eq_zero_of_notMem_vars hQ6_s, toRat_zero]
    simp only [zero_mul, mul_zero, add_zero, sub_self, zero_div]
  have hT_d6 : pderivFrac 6 T = 0 := by
    have h := congrArg (pderivFrac 8) hT_01
    rw [show pderivFrac 8 (embLo 0 T) = embLo 0 (pderivFrac 6 T) from hpd_even_hit T 0 6 (by decide),
      hpd_even T hT_odd 1 8 (by decide)] at h
    exact (embLo 0).injective (by rw [map_zero]; exact h)
  have hT_d4 : pderivFrac 4 T = 0 := by
    have hR56_T : R56 = -T * toRat Q6 / toRat Q5 := by
      have h1 : R56 = R46 / (pderivFrac 4 d.Phi / pderivFrac 5 d.Phi) := by
        simp only [R56, R46]
        have h4 := d.pderivFrac_Phi_ne_zero hirr hvars (by decide : (4 : Fin 8) ∈ evenSlots)
        have h5 := d.pderivFrac_Phi_ne_zero hirr hvars (by decide : (5 : Fin 8) ∈ evenSlots)
        have h6 := d.pderivFrac_Phi_ne_zero hirr hvars (by decide : (6 : Fin 8) ∈ evenSlots)
        field_simp [h4, h5, h6]
      rw [h1, hR45_Q, hT_def]
      have hq4 := toRat_ne_zero_iff.mpr hQ4_ne
      have hq5 := toRat_ne_zero_iff.mpr hQ5_ne
      have hq6 := toRat_ne_zero_iff.mpr hQ6_ne
      field_simp [hq4, hq5, hq6]
    have hd4 : pderivFrac 4 R56 = 0 := hR56_d4
    have hQ6_4 : (4 : Fin 8) ∉ Q6.vars := fun hm ↦ by have := hQ6_vars hm; simp at this
    have hQ5_4 : (4 : Fin 8) ∉ Q5.vars := fun hm ↦ by have := hQ5_vars hm; simp at this
    rw [hR56_T, pderivFrac_div, pderivFrac_mul, pderivFrac_neg, pderivFrac_toRat, pderivFrac_toRat,
      pderiv_eq_zero_of_notMem_vars hQ6_4, pderiv_eq_zero_of_notMem_vars hQ5_4, toRat_zero] at hd4
    have hq5 := toRat_ne_zero_iff.mpr hQ5_ne
    have hq6 := toRat_ne_zero_iff.mpr hQ6_ne
    have hnum : -(pderivFrac 4 T) * toRat Q6 * toRat Q5 = 0 := by
      have := (div_eq_zero_iff.mp hd4).resolve_right (pow_ne_zero 2 hq5)
      linear_combination this
    exact neg_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_right hq5)).resolve_right hq6)
  have hT_d5 : pderivFrac 5 T = 0 := by
    have hQ4_5 : (5 : Fin 8) ∉ Q4.vars := fun hm ↦ by have := hQ4_vars hm; simp at this
    have hQ6_5 : (5 : Fin 8) ∉ Q6.vars := fun hm ↦ by have := hQ6_vars hm; simp at this
    have hR46_5 : pderivFrac 5 R46 = 0 := hR46_d5
    rw [hT_def, pderivFrac_div, pderivFrac_mul, hR46_5,
      pderivFrac_toRat, pderivFrac_toRat,
      pderiv_eq_zero_of_notMem_vars hQ4_5, pderiv_eq_zero_of_notMem_vars hQ6_5, toRat_zero]
    simp only [zero_mul, mul_zero, add_zero, sub_self, zero_div]
  obtain ⟨tn, td, htd0, -, htnv, htdv, hT_eq⟩ :=
    exists_vars_subset_of_pderivFrac_eq_zero (S := {0}) (f := T) fun s hs ↦ by
      fin_cases s
      · exact absurd (by decide) hs
      · exact hT_odd 1 (by decide)
      · exact hT_odd 2 (by decide)
      · exact hT_odd 3 (by decide)
      · exact hT_d4
      · exact hT_d5
      · exact hT_d6
      · exact hT_odd 7 (by decide)
  have hT_eq_lo : ∀ ℓ₁ ℓ₂ : Fin 4, embLo ℓ₁ T = embLo ℓ₂ T := fun ℓ₁ ℓ₂ ↦ by
    rw [hT_eq]; simp only [map_div₀, embLo_toRat]
    have h1 : ∀ r : MvPolynomial (Fin 8) K, r.vars ⊆ {0} → rename (loInj ℓ₁) r = rename (loInj ℓ₂) r := fun r hr ↦ by
      rw [MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
      have h0 : s = 0 := mem_singleton.mp (hr hs); subst h0; fin_cases ℓ₁ <;> fin_cases ℓ₂ <;> exact congrArg MvPolynomial.X (by decide)
    rw [h1 tn htnv, h1 td htdv]
  have hR46_T : R46 = T * toRat Q6 / toRat Q4 := by
    rw [hT_def]
    have hq4 := toRat_ne_zero_iff.mpr hQ4_ne
    have hq6 := toRat_ne_zero_iff.mpr hQ6_ne
    field_simp [hq4, hq6]
  have hR56_T : R56 = -T * toRat Q6 / toRat Q5 := by
    have h1 : R56 = R46 / (pderivFrac 4 d.Phi / pderivFrac 5 d.Phi) := by
      simp only [R56, R46]
      have h4 := d.pderivFrac_Phi_ne_zero hirr hvars (by decide : (4 : Fin 8) ∈ evenSlots)
      have h5 := d.pderivFrac_Phi_ne_zero hirr hvars (by decide : (5 : Fin 8) ∈ evenSlots)
      have h6 := d.pderivFrac_Phi_ne_zero hirr hvars (by decide : (6 : Fin 8) ∈ evenSlots)
      field_simp [h4, h5, h6]
    rw [h1, hR46_T, hR45_Q]
    have hq4 := toRat_ne_zero_iff.mpr hQ4_ne
    have hq5 := toRat_ne_zero_iff.mpr hQ5_ne
    have hq6 := toRat_ne_zero_iff.mpr hQ6_ne
    field_simp [hq4, hq5, hq6]
  change embLo 0 R56 * (embLo 2 R46)⁻¹ * embLo 3 R46 = -1 at htri3
  rw [hR56_T, hR46_T] at htri3
  simp only [map_div₀, map_mul, map_neg, embLo_toRat, inv_div, hT_eq_lo 2 0, hT_eq_lo 3 0] at htri3
  have hQ5_02 : rename (loInj 0) Q5 = rename (loInj 2) Q4 := by
    rw [hQ4_def, hQ5_def, rename_rename]; rw [MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
    have : s = 0 ∨ s = 4 := by have := hu5_vars hs; simp at this; exact this
    rcases this with rfl | rfl <;> exact congrArg MvPolynomial.X (by decide)
  have hQ6_03 : rename (loInj 0) Q6 = rename (loInj 3) Q4 := by
    rw [hQ4_def, hQ6_def, rename_rename]; rw [MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
    have : s = 0 ∨ s = 4 := by have := hu5_vars hs; simp at this; exact this
    rcases this with rfl | rfl <;> exact congrArg MvPolynomial.X (by decide)
  have hQ6_23 : rename (loInj 2) Q6 = rename (loInj 3) Q6 := by
    rw [hQ6_def, rename_rename, rename_rename]; rw [MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
    have : s = 0 ∨ s = 4 := by have := hu5_vars hs; simp at this; exact this
    rcases this with rfl | rfl <;> exact congrArg MvPolynomial.X (by decide)
  rw [hQ5_02, hQ6_03, hQ6_23] at htri3
  obtain ⟨t0, ht0⟩ : ∃ x, x = embLo 0 T := ⟨_, rfl⟩
  obtain ⟨y1, hy1⟩ : ∃ x, x = toRat (rename (loInj 2) Q4) := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ x, x = toRat (rename (loInj 3) Q4) := ⟨_, rfl⟩
  obtain ⟨y3, hy3⟩ : ∃ x, x = toRat (rename (loInj 3) Q6) := ⟨_, rfl⟩
  rw [← ht0, ← hy1, ← hy2, ← hy3] at htri3
  have hT0_ne : t0 ≠ 0 := ht0 ▸ (map_ne_zero (embLo (K := K) 0)).mpr hT_ne
  have hne1 : y1 ≠ 0 := hy1 ▸ toRat_ne_zero_iff.mpr (fun h0 ↦ hQ4_ne (rename_injective _ (loInj_injective 2) (h0.trans (map_zero _).symm)))
  have hne2 : y2 ≠ 0 := hy2 ▸ toRat_ne_zero_iff.mpr (fun h0 ↦ hQ4_ne (rename_injective _ (loInj_injective 3) (h0.trans (map_zero _).symm)))
  have hne3 : y3 ≠ 0 := hy3 ▸ toRat_ne_zero_iff.mpr (fun h0 ↦ hQ6_ne (rename_injective _ (loInj_injective 3) (h0.trans (map_zero _).symm)))
  have hT0_one : embLo 0 T = 1 := by
    rw [← ht0]
    have hsimp : -t0 * y2 / y1 * (y1 / (t0 * y3)) * (t0 * y3 / y2) = -t0 := by
      field_simp [hT0_ne, hne1, hne2, hne3]
    rw [hsimp] at htri3
    linear_combination -htri3
  have hT1 : T = 1 := (embLo 0).injective (by rw [map_one]; exact hT0_one)
  change R46 = _; rw [hR46_T, hT1, one_mul]

/-- Step 1b-ii of `exists_quad_of_isLowerRank3`: from `exists_u5_of_isLowerRank3`, factor `W₄ = S Q₅ Q₆`,
`W₅ = -S Q₄ Q₆`, `W₆ = S Q₄ Q₅` with `IsRelPrime Q4 Q5`. -/
private theorem exists_Q4_S_of_isLowerRank3 [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ)
    (hr3 : d.IsLowerRank3) :
    ∃ (Q4 S : MvPolynomial (Fin 8) K) (lam : Fin 4 → RatF (Fin 11) K),
      lam 0 ≠ 0 ∧
      lam 0 * embLo 0 (pderivFrac 4 d.Phi) + lam 1 * embLo 1 (pderivFrac 4 d.Phi) = 0 ∧
      lam 0 * embLo 0 (pderivFrac 5 d.Phi) + lam 2 * embLo 2 (pderivFrac 4 d.Phi) = 0 ∧
      lam 0 * embLo 0 (pderivFrac 6 d.Phi) + lam 3 * embLo 3 (pderivFrac 4 d.Phi) = 0 ∧
      lam 0 * embLo 0 (pderivFrac 0 d.Phi) + lam 1 * embLo 1 (pderivFrac 0 d.Phi) +
        lam 2 * embLo 2 (pderivFrac 0 d.Phi) + lam 3 * embLo 3 (pderivFrac 0 d.Phi) = 0 ∧
      Q4 ≠ 0 ∧ Q4.vars ⊆ {0, 4} ∧ S ≠ 0 ∧ S.vars ⊆ {0} ∧
      IsRelPrime Q4 (rename (Equiv.swap 4 5) Q4) ∧
      d.B * pderiv 4 d.A - d.A * pderiv 4 d.B = S * rename (Equiv.swap 4 5) Q4 * rename (Equiv.swap 4 6) Q4 ∧
      d.B * pderiv 5 d.A - d.A * pderiv 5 d.B = -(S * Q4 * rename (Equiv.swap 4 6) Q4) ∧
      d.B * pderiv 6 d.A - d.A * pderiv 6 d.B = S * Q4 * rename (Equiv.swap 4 5) Q4 := by
  obtain ⟨u5, lam, hlam0_ne, heq_x5, heq_x6, heq_x8, heq_x0, htri2, htri3, hR46_d5, hR56_d4,
    hu5_ne, hu5_vars, hu45_rp', hu4_dvd_W4', hR45_u5⟩ := exists_u5_of_isLowerRank3 d hirr hvars hr3
  let R45 : RatF (Fin 8) K := pderivFrac 4 d.Phi / pderivFrac 5 d.Phi
  let R46 : RatF (Fin 8) K := pderivFrac 4 d.Phi / pderivFrac 6 d.Phi
  let W4 := d.B * pderiv 4 d.A - d.A * pderiv 4 d.B
  let W5 := d.B * pderiv 5 d.A - d.A * pderiv 5 d.B
  let W6 := d.B * pderiv 6 d.A - d.A * pderiv 6 d.B
  have hW4_ne : W4 ≠ 0 := d.wronskian_even_ne_zero hirr hvars (by decide)
  have hW5_ne : W5 ≠ 0 := d.wronskian_even_ne_zero hirr hvars (by decide)
  have hW6_ne : W6 ≠ 0 := d.wronskian_even_ne_zero hirr hvars (by decide)
  have hR45_W : R45 = toRat W4 / toRat W5 := by
    simp only [R45, d.pderivFrac_Phi_eq, W4, W5]
    have hB : toRat d.B ≠ 0 := toRat_ne_zero_iff.mpr (d.B_ne_zero hirr hvars)
    field_simp [hB]
  have hR46_W : R46 = toRat W4 / toRat W6 := by
    simp only [R46, d.pderivFrac_Phi_eq, W4, W6]
    have hB : toRat d.B ≠ 0 := toRat_ne_zero_iff.mpr (d.B_ne_zero hirr hvars)
    field_simp [hB]
  -- Now set opaque `Q4 = u5`, `Q5 = rename (swap 4 5) u5`, `Q6 = rename (swap 4 6) u5`!
  obtain ⟨Q4, hQ4_def⟩ : ∃ Q : MvPolynomial (Fin 8) K, Q = u5 := ⟨u5, rfl⟩
  obtain ⟨Q5, hQ5_def⟩ : ∃ Q : MvPolynomial (Fin 8) K, Q = rename (Equiv.swap 4 5) u5 := ⟨_, rfl⟩
  obtain ⟨Q6, hQ6_def⟩ : ∃ Q : MvPolynomial (Fin 8) K, Q = rename (Equiv.swap 4 6) u5 := ⟨_, rfl⟩
  have hQ4_ne : Q4 ≠ 0 := hQ4_def ▸ hu5_ne
  have hQ5_ne : Q5 ≠ 0 := by rw [hQ5_def]; exact fun h0 ↦ hu5_ne (rename_injective _ (Equiv.swap (4 : Fin 8) 5).injective (h0.trans (map_zero _).symm))
  have hQ6_ne : Q6 ≠ 0 := by rw [hQ6_def]; exact fun h0 ↦ hu5_ne (rename_injective _ (Equiv.swap (4 : Fin 8) 6).injective (h0.trans (map_zero _).symm))
  have hQ4_vars : Q4.vars ⊆ {0, 4} := hQ4_def ▸ hu5_vars
  have hQ5_vars : Q5.vars ⊆ {0, 5} := by
    rw [hQ5_def]
    intro v hv; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hv)
    have : s = 0 ∨ s = 4 := by have := hu5_vars hs; simp at this; exact this
    rcases this with rfl | rfl <;> decide
  have hQ6_vars : Q6.vars ⊆ {0, 6} := by
    rw [hQ6_def]
    intro v hv; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hv)
    have : s = 0 ∨ s = 4 := by have := hu5_vars hs; simp at this; exact this
    rcases this with rfl | rfl <;> decide
  have hR45_Q : R45 = -toRat Q5 / toRat Q4 := by rw [hQ4_def, hQ5_def]; exact hR45_u5
  have hR46_Q : R46 = toRat Q6 / toRat Q4 :=
    R46_eq_Q6_div_Q4 d hirr hvars hu5_ne hu5_vars hQ4_def hQ5_def hQ6_def hQ4_ne hQ5_ne hQ6_ne
      hQ4_vars hQ5_vars hQ6_vars hR45_Q htri2 htri3 hR46_d5 hR56_d4
  -- Helper: `IsUnit (rename σ g) → IsUnit g` for any `σ : Fin 8 ≃ Fin 8`!
  have hisUnit_of_rename : ∀ (σ : Fin 8 ≃ Fin 8) (g : MvPolynomial (Fin 8) K), IsUnit (rename σ g) → IsUnit g := by
    intro σ g hu
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    refine isUnit_iff_exists_inv.mpr ⟨rename σ.symm v, ?_⟩
    have h := congrArg (rename σ.symm) hv
    rw [map_mul, map_one, rename_rename] at h
    have hid : (σ.symm ∘ σ : Fin 8 → Fin 8) = id := funext σ.symm_apply_apply
    rwa [hid, rename_id_apply] at h
  have hQ45_rp : IsRelPrime Q4 Q5 := by
    intro g hg4 hg5
    exact hu45_rp' (by rw [← hQ5_def]; exact dvd_neg.mpr hg5) (hQ4_def ▸ hg4)
  have hQ56_rp : IsRelPrime Q5 Q6 := by
    intro g hg5 hg6
    let σ : Fin 8 ≃ Fin 8 := Equiv.swap 4 6
    have h1 : rename σ g ∣ Q4 := by
      have := map_dvd (rename σ) hg6
      have hq : rename σ Q6 = Q4 := by
        rw [hQ4_def, hQ6_def, rename_rename]
        rw [show (Equiv.swap (4 : Fin 8) 6 ∘ Equiv.swap 4 6 : Fin 8 → Fin 8) = id from funext fun x ↦ Equiv.swap_apply_self _ _ _]
        rw [rename_id_apply]
      rwa [hq] at this
    have h2 : rename σ g ∣ Q5 := by
      have := map_dvd (rename σ) hg5
      have hq : rename σ Q5 = Q5 := by
        conv_rhs => rw [← aeval_X_left_apply Q5]
        rw [MvPolynomial.rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
        have : s = 0 ∨ s = 5 := by have := hQ5_vars hs; simp at this; exact this
        rcases this with rfl | rfl <;> exact congrArg MvPolynomial.X (by decide)
      rwa [hq] at this
    exact hisUnit_of_rename σ g (hQ45_rp h1 h2)
  have hQ5_dvd_W4 : Q5 ∣ W4 := by
    have h1 := hu4_dvd_W4'; rw [← hQ5_def] at h1; exact neg_dvd.mp h1
  have hQ6_dvd_W4 : Q6 ∣ W4 := by
    have hcross46 : Q6 * W6 = Q4 * W4 := by
      apply toRat_injective
      have h1 : toRat Q6 / toRat Q4 = toRat W4 / toRat W6 := hR46_Q.symm.trans hR46_W
      rw [div_eq_div_iff (toRat_ne_zero_iff.mpr hQ4_ne) (toRat_ne_zero_iff.mpr hW6_ne)] at h1
      rw [mul_comm (toRat W4)] at h1
      simpa only [toRat_mul] using h1
    have hQ46_rp : IsRelPrime Q4 Q6 := by
      intro g hg4 hg6
      let σ : Fin 8 ≃ Fin 8 := Equiv.swap 5 6
      have h1 : rename σ g ∣ Q4 := by
        have := map_dvd (rename σ) hg4
        have hq : rename σ Q4 = Q4 := by
          conv_rhs => rw [← aeval_X_left_apply Q4]
          rw [MvPolynomial.rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
          have : s = 0 ∨ s = 4 := by have := hQ4_vars hs; simp at this; exact this
          rcases this with rfl | rfl <;> exact congrArg MvPolynomial.X (by decide)
        rwa [hq] at this
      have h2 : rename σ g ∣ Q5 := by
        have := map_dvd (rename σ) hg6
        have hq : rename σ Q6 = Q5 := by
          rw [hQ5_def, hQ6_def, rename_rename]
          rw [MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
          have : s = 0 ∨ s = 4 := by have := hu5_vars hs; simp at this; exact this
          rcases this with rfl | rfl <;> exact congrArg MvPolynomial.X (by decide)
        rwa [hq] at this
      exact hisUnit_of_rename σ g (hQ45_rp h1 h2)
    exact hQ46_rp.symm.dvd_of_dvd_mul_left ⟨W6, by linear_combination hcross46.symm⟩
  obtain ⟨S, hW4_S⟩ := hQ56_rp.mul_dvd hQ5_dvd_W4 hQ6_dvd_W4
  have hS_ne : S ≠ 0 := fun h0 ↦ hW4_ne (by rw [hW4_S, h0, mul_zero])
  have hW4_eq : W4 = S * Q5 * Q6 := by rw [hW4_S]; ring
  have hW5_eq : W5 = -(S * Q4 * Q6) := by
    apply toRat_injective
    have h1 := hR45_W.symm.trans hR45_Q
    have hq4 := toRat_ne_zero_iff.mpr hQ4_ne
    have hq5 := toRat_ne_zero_iff.mpr hQ5_ne
    have hw5 := toRat_ne_zero_iff.mpr hW5_ne
    rw [hW4_eq, div_eq_div_iff hw5 hq4] at h1
    simp only [toRat_mul] at h1
    rw [show toRat (-(S * Q4 * Q6)) = -(toRat S * toRat Q4 * toRat Q6) by
      rw [show toRat (-(S * Q4 * Q6)) = -toRat (S * Q4 * Q6) from RingHom.map_neg _ _]; simp only [toRat_mul]]
    apply mul_left_cancel₀ hq5; linear_combination h1
  have hW6_eq : W6 = S * Q4 * Q5 := by
    apply toRat_injective
    have h1 := hR46_W.symm.trans hR46_Q
    have hq4 := toRat_ne_zero_iff.mpr hQ4_ne
    have hq6 := toRat_ne_zero_iff.mpr hQ6_ne
    have hw6 := toRat_ne_zero_iff.mpr hW6_ne
    rw [hW4_eq, div_eq_div_iff hw6 hq4] at h1
    simp only [toRat_mul] at h1 ⊢
    apply mul_left_cancel₀ hq6; linear_combination -h1
  -- `S` depends ONLY on `X 0` (`S.vars ⊆ {0}`), since `S ∣ W4` (no 4), `S ∣ W5` (no 5), `S ∣ W6` (no 6)!
  have hS_vars : S.vars ⊆ {0} := by
    intro v hv
    have h4 : v ∈ W4.vars := by
      rw [mem_vars_iff_degreeOf_ne_zero, hW4_eq, mul_assoc,
        degreeOf_mul_eq_add hS_ne (mul_ne_zero hQ5_ne hQ6_ne) v]
      have := mem_vars_iff_degreeOf_ne_zero.mp hv; omega
    have h5 : v ∈ W5.vars := by
      rw [mem_vars_iff_degreeOf_ne_zero, hW5_eq, degreeOf_neg, mul_assoc,
        degreeOf_mul_eq_add hS_ne (mul_ne_zero hQ4_ne hQ6_ne) v]
      have := mem_vars_iff_degreeOf_ne_zero.mp hv; omega
    have h6 : v ∈ W6.vars := by
      rw [mem_vars_iff_degreeOf_ne_zero, hW6_eq, mul_assoc,
        degreeOf_mul_eq_add hS_ne (mul_ne_zero hQ4_ne hQ5_ne) v]
      have := mem_vars_iff_degreeOf_ne_zero.mp hv; omega
    have he := wronskian_even_vars_subset d (by decide : (4 : Fin 8) ∈ evenSlots) h4
    have h5n := (Finset.mem_erase.mp (wronskian_even_vars_subset d (by decide : (5 : Fin 8) ∈ evenSlots) h5)).1
    have h6n := (Finset.mem_erase.mp (wronskian_even_vars_subset d (by decide : (6 : Fin 8) ∈ evenSlots) h6)).1
    simp only [Finset.mem_erase, evenSlots, Finset.mem_insert, Finset.mem_singleton] at he
    simp only [Finset.mem_singleton]
    rcases he.2 with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd rfl he.1
    · exact absurd rfl h5n
    · exact absurd rfl h6n
  have hQ5_eq : Q5 = rename (Equiv.swap 4 5) Q4 := by rw [hQ5_def, hQ4_def]
  have hQ6_eq : Q6 = rename (Equiv.swap 4 6) Q4 := by rw [hQ6_def, hQ4_def]
  exact ⟨Q4, S, lam, hlam0_ne, heq_x5, heq_x6, heq_x8, heq_x0, hQ4_ne, hQ4_vars, hS_ne, hS_vars,
    hQ5_eq ▸ hQ45_rp,
    hQ6_eq ▸ hQ5_eq ▸ hW4_eq,
    hQ6_eq ▸ hW5_eq,
    hQ5_eq ▸ hW6_eq⟩

/-- Second step of `exists_quad_of_isLowerRank3`: from `W₄ = S Q₅ Q₆`, `W₅ = -S Q₄ Q₆`,
`W₆ = S Q₄ Q₅` and the lower-cube kernel equations, deduce `∂₄ ∂₅ H = ∂₄ ∂₆ H = 0`. -/
private theorem exists_Q4_S_H_of_isLowerRank3 [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P)
    (hvars : P.vars = Finset.univ)
    (hr3 : d.IsLowerRank3) :
    ∃ (Q4 S : MvPolynomial (Fin 8) K),
      Q4 ≠ 0 ∧ Q4.vars ⊆ {0, 4} ∧ S ≠ 0 ∧ S.vars ⊆ {0} ∧
      IsRelPrime Q4 (rename (Equiv.swap 4 5) Q4) ∧
      d.B * pderiv 4 d.A - d.A * pderiv 4 d.B = S * rename (Equiv.swap 4 5) Q4 * rename (Equiv.swap 4 6) Q4 ∧
      d.B * pderiv 5 d.A - d.A * pderiv 5 d.B = -(S * Q4 * rename (Equiv.swap 4 6) Q4) ∧
      d.B * pderiv 6 d.A - d.A * pderiv 6 d.B = S * Q4 * rename (Equiv.swap 4 5) Q4 ∧
      pderivFrac 4 (pderivFrac 5 (toRat d.delta0 /
        (toRat S * toRat Q4 * toRat (rename (Equiv.swap 4 5) Q4) * toRat (rename (Equiv.swap 4 6) Q4)))) = 0 ∧
      pderivFrac 4 (pderivFrac 6 (toRat d.delta0 /
        (toRat S * toRat Q4 * toRat (rename (Equiv.swap 4 5) Q4) * toRat (rename (Equiv.swap 4 6) Q4)))) = 0 := by
  obtain ⟨Q4, S, lam, hlam0_ne, heq_x5, heq_x6, heq_x8, heq_x0, hQ4_ne, hQ4_vars, hS_ne, hS_vars,
    hQ45_rp, hW4_eq, hW5_eq, hW6_eq⟩ := exists_Q4_S_of_isLowerRank3 d hirr hvars hr3
  let W4 := d.B * pderiv 4 d.A - d.A * pderiv 4 d.B
  let W5 := d.B * pderiv 5 d.A - d.A * pderiv 5 d.B
  let W6 := d.B * pderiv 6 d.A - d.A * pderiv 6 d.B
  let Q5 : MvPolynomial (Fin 8) K := rename (Equiv.swap 4 5) Q4
  let Q6 : MvPolynomial (Fin 8) K := rename (Equiv.swap 4 6) Q4
  have hQ5_ne : Q5 ≠ 0 := fun h0 ↦ hQ4_ne (rename_injective _ (Equiv.swap (4 : Fin 8) 5).injective (h0.trans (map_zero _).symm))
  have hQ6_ne : Q6 ≠ 0 := fun h0 ↦ hQ4_ne (rename_injective _ (Equiv.swap (4 : Fin 8) 6).injective (h0.trans (map_zero _).symm))
  have hQ5_vars : Q5.vars ⊆ {0, 5} := by
    intro v hv; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hv)
    have : s = 0 ∨ s = 4 := by have := hQ4_vars hs; simp at this; exact this
    rcases this with rfl | rfl <;> decide
  have hQ6_vars : Q6.vars ⊆ {0, 6} := by
    intro v hv; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hv)
    have : s = 0 ∨ s = 4 := by have := hQ4_vars hs; simp at this; exact this
    rcases this with rfl | rfl <;> decide
  have hpd_even : ∀ (f : RatF (Fin 8) K), (∀ s ∈ oddSlots, pderivFrac s f = 0) →
      ∀ (ℓ : Fin 4) (u : Fin 11),
        (∀ s ∈ evenSlots, faceMap ℓ s ≠ u) → pderivFrac u (embLo ℓ f) = 0 := by
    intro f hf ℓ u hall
    rw [pderivFrac_embLo]
    split_ifs with h
    · by_cases hs : h.choose ∈ evenSlots
      · have hs7 : h.choose ≠ 7 := fun hh ↦ absurd (hh ▸ hs) (by decide)
        exact absurd ((loInj_eq_faceMap ℓ hs7).symm.trans h.choose_spec) (hall h.choose hs)
      · have hso : h.choose ∈ oddSlots := by
          have hu : h.choose ∈ evenSlots ∪ oddSlots := by rw [evenSlots_union_oddSlots]; exact mem_univ _
          exact (mem_union.mp hu).resolve_left hs
        rw [hf h.choose hso, map_zero]
    · rfl
  have hpd_even_hit : ∀ (f : RatF (Fin 8) K) (ℓ : Fin 4) (s : Fin 8), s ∈ evenSlots →
      pderivFrac (faceMap ℓ s) (embLo ℓ f) = embLo ℓ (pderivFrac s f) := by
    intro f ℓ s hs
    have hs7 : s ≠ 7 := fun h ↦ absurd (h ▸ hs) (by decide)
    rw [pderivFrac_embLo, dite_eq_left ⟨s, (loInj_eq_faceMap ℓ hs7)⟩]
    have hch : (⟨s, loInj_eq_faceMap ℓ hs7⟩ : ∃ t : Fin 8, loInj ℓ t = faceMap ℓ s).choose = s :=
      loInj_injective ℓ ((⟨s, loInj_eq_faceMap ℓ hs7⟩ : ∃ t : Fin 8, loInj ℓ t = faceMap ℓ s).choose_spec.trans
        (loInj_eq_faceMap ℓ hs7).symm)
    rw [hch]
  -- Now plug `W4, W5, W6` into `heq_x0`: `H(lo₀) - H(lo₁) + H(lo₂) - H(lo₃) = 0` where
  -- `H = delta0 / (S * Q4 * Q5 * Q6)` ⇒ `∂₄ ∂₅ H = ∂₄ ∂₆ H = ∂₅ ∂₆ H = 0`!
  let H : RatF (Fin 8) K := toRat d.delta0 / (toRat S * toRat Q4 * toRat Q5 * toRat Q6)
  have hH_alt : embLo 0 H - embLo 1 H + embLo 2 H - embLo 3 H = 0 := by
    -- Express `lam ℓ / lam 0` from `heq_x5`, `heq_x6`, `heq_x8` using `W4, W5, W6`!
    have hS_lo : ∀ ℓ : Fin 4, rename (loInj ℓ) S = rename (loInj 0) S := fun ℓ ↦ by
      rw [MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
      have h0 : s = 0 := mem_singleton.mp (hS_vars hs); subst h0; fin_cases ℓ <;> exact congrArg MvPolynomial.X (by decide)
    have hΦ_W : ∀ (ℓ : Fin 4) (s : Fin 8),
        embLo ℓ (pderivFrac s d.Phi) =
          toRat (rename (loInj ℓ) (d.B * pderiv s d.A - d.A * pderiv s d.B)) /
            toRat (rename (loInj ℓ) d.B) ^ 2 := fun ℓ s ↦ by
      rw [d.pderivFrac_Phi_eq s, map_div₀, map_pow, embLo_toRat, embLo_toRat]
    have hB_lo : ∀ ℓ : Fin 4, toRat (rename (loInj ℓ) d.B) ≠ 0 := fun ℓ ↦
      toRat_ne_zero_iff.mpr (fun h0 ↦ d.B_ne_zero hirr hvars (rename_injective _ (loInj_injective ℓ) (h0.trans (map_zero _).symm)))
    have hS0_ne : toRat (rename (loInj 0) S) ≠ 0 :=
      toRat_ne_zero_iff.mpr (fun h0 ↦ hS_ne (rename_injective _ (loInj_injective 0) (h0.trans (map_zero _).symm)))
    have hQ_lo : ∀ (ℓ : Fin 4) (Q : MvPolynomial (Fin 8) K), Q ≠ 0 → toRat (rename (loInj ℓ) Q) ≠ 0 :=
      fun ℓ Q hQ ↦ toRat_ne_zero_iff.mpr (fun h0 ↦ hQ (rename_injective _ (loInj_injective ℓ) (h0.trans (map_zero _).symm)))
    -- Rename identities among `Q4, Q5, Q6` on `lo0, lo1, lo2, lo3`:
    have q5_01 : rename (loInj 1) Q4 = rename (loInj 0) Q4 := by
      rw [MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
      have : s = 0 ∨ s = 4 := by have := hQ4_vars hs; simp at this; exact this
      rcases this with rfl | rfl <;> exact congrArg MvPolynomial.X (by decide)
    have q6_02 : rename (loInj 2) Q4 = rename (loInj 0) Q5 := by
      simp only [Q5, rename_rename]; rw [MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
      have : s = 0 ∨ s = 4 := by have := hQ4_vars hs; simp at this; exact this
      rcases this with rfl | rfl <;> exact congrArg MvPolynomial.X (by decide)
    have q8_03 : rename (loInj 3) Q4 = rename (loInj 0) Q6 := by
      simp only [Q6, rename_rename]; rw [MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
      have : s = 0 ∨ s = 4 := by have := hQ4_vars hs; simp at this; exact this
      rcases this with rfl | rfl <;> exact congrArg MvPolynomial.X (by decide)
    -- Compute `lam 1, lam 2, lam 3` in terms of `lam 0`:
    have hl1 : lam 1 * toRat (rename (loInj 1) S) * toRat (rename (loInj 1) Q5) * toRat (rename (loInj 1) Q6) /
        toRat (rename (loInj 1) d.B) ^ 2 =
        -(lam 0 * toRat (rename (loInj 0) S) * toRat (rename (loInj 0) Q5) * toRat (rename (loInj 0) Q6) /
        toRat (rename (loInj 0) d.B) ^ 2) := by
      rw [hΦ_W 0 4, hΦ_W 1 4] at heq_x5
      rw [hW4_eq] at heq_x5; simp only [map_mul] at heq_x5
      linear_combination heq_x5
    have hl2 : lam 2 * toRat (rename (loInj 2) S) * toRat (rename (loInj 2) Q5) * toRat (rename (loInj 2) Q6) /
        toRat (rename (loInj 2) d.B) ^ 2 =
        lam 0 * toRat (rename (loInj 0) S) * toRat (rename (loInj 0) Q4) * toRat (rename (loInj 0) Q6) /
        toRat (rename (loInj 0) d.B) ^ 2 := by
      rw [hΦ_W 0 5, hΦ_W 2 4] at heq_x6
      rw [hW5_eq, hW4_eq] at heq_x6; simp only [map_neg, map_mul] at heq_x6
      linear_combination heq_x6
    have hl3 : lam 3 * toRat (rename (loInj 3) S) * toRat (rename (loInj 3) Q5) * toRat (rename (loInj 3) Q6) /
        toRat (rename (loInj 3) d.B) ^ 2 =
        -(lam 0 * toRat (rename (loInj 0) S) * toRat (rename (loInj 0) Q4) * toRat (rename (loInj 0) Q5) /
        toRat (rename (loInj 0) d.B) ^ 2) := by
      rw [hΦ_W 0 6, hΦ_W 3 4] at heq_x8
      rw [hW6_eq, hW4_eq] at heq_x8; simp only [map_mul] at heq_x8
      linear_combination heq_x8
    -- Now rewrite `heq_x0`:
    rw [hΦ_W 0 0, hΦ_W 1 0, hΦ_W 2 0, hΦ_W 3 0, ← d.delta0_eq_wronskian0] at heq_x0
    have hpre_ne : lam 0 * toRat (rename (loInj 0) S) * toRat (rename (loInj 0) Q4) *
        toRat (rename (loInj 0) Q5) * toRat (rename (loInj 0) Q6) / toRat (rename (loInj 0) d.B) ^ 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hlam0_ne hS0_ne)
        (hQ_lo 0 Q4 hQ4_ne)) (hQ_lo 0 Q5 hQ5_ne)) (hQ_lo 0 Q6 hQ6_ne)) (pow_ne_zero 2 (hB_lo 0))
    apply mul_left_cancel₀ hpre_ne
    rw [mul_zero]
    simp only [H, map_div₀, map_mul, embLo_toRat]
    have hcancel : ∀ {a b c d_ e f g : RatF (Fin 11) K}, b ≠ 0 → c ≠ 0 → d_ ≠ 0 → e ≠ 0 → f ≠ 0 →
        (a * b * c * d_ * e / f ^ 2) * (g / (b * c * d_ * e)) = a * (g / f ^ 2) := fun hb hc hd he hf ↦ by
      field_simp [hb, hc, hd, he, hf]
    have hterm0 : (lam 0 * toRat (rename (loInj 0) S) * toRat (rename (loInj 0) Q4) *
        toRat (rename (loInj 0) Q5) * toRat (rename (loInj 0) Q6) / toRat (rename (loInj 0) d.B) ^ 2) *
        (toRat (rename (loInj 0) d.delta0) /
          (toRat (rename (loInj 0) S) * toRat (rename (loInj 0) Q4) *
            toRat (rename (loInj 0) Q5) * toRat (rename (loInj 0) Q6))) =
        lam 0 * (toRat (rename (loInj 0) d.delta0) / toRat (rename (loInj 0) d.B) ^ 2) :=
      hcancel hS0_ne (hQ_lo 0 Q4 hQ4_ne) (hQ_lo 0 Q5 hQ5_ne) (hQ_lo 0 Q6 hQ6_ne) (hB_lo 0)
    have hterm1 : (lam 0 * toRat (rename (loInj 0) S) * toRat (rename (loInj 0) Q4) *
        toRat (rename (loInj 0) Q5) * toRat (rename (loInj 0) Q6) / toRat (rename (loInj 0) d.B) ^ 2) *
        (toRat (rename (loInj 1) d.delta0) /
          (toRat (rename (loInj 1) S) * toRat (rename (loInj 1) Q4) *
            toRat (rename (loInj 1) Q5) * toRat (rename (loInj 1) Q6))) =
        -(lam 1 * (toRat (rename (loInj 1) d.delta0) / toRat (rename (loInj 1) d.B) ^ 2)) := by
      have h1 : lam 0 * toRat (rename (loInj 0) S) * toRat (rename (loInj 0) Q4) *
          toRat (rename (loInj 0) Q5) * toRat (rename (loInj 0) Q6) / toRat (rename (loInj 0) d.B) ^ 2 =
          -(lam 1 * toRat (rename (loInj 1) S) * toRat (rename (loInj 1) Q4) *
          toRat (rename (loInj 1) Q5) * toRat (rename (loInj 1) Q6) / toRat (rename (loInj 1) d.B) ^ 2) := by
        rw [q5_01]; linear_combination toRat (rename (loInj 0) Q4) * hl1
      rw [h1, neg_mul]
      exact congrArg Neg.neg (hcancel (hQ_lo 1 S hS_ne) (hQ_lo 1 Q4 hQ4_ne) (hQ_lo 1 Q5 hQ5_ne) (hQ_lo 1 Q6 hQ6_ne) (hB_lo 1))
    have hterm2 : (lam 0 * toRat (rename (loInj 0) S) * toRat (rename (loInj 0) Q4) *
        toRat (rename (loInj 0) Q5) * toRat (rename (loInj 0) Q6) / toRat (rename (loInj 0) d.B) ^ 2) *
        (toRat (rename (loInj 2) d.delta0) /
          (toRat (rename (loInj 2) S) * toRat (rename (loInj 2) Q4) *
            toRat (rename (loInj 2) Q5) * toRat (rename (loInj 2) Q6))) =
        lam 2 * (toRat (rename (loInj 2) d.delta0) / toRat (rename (loInj 2) d.B) ^ 2) := by
      have h2 : lam 0 * toRat (rename (loInj 0) S) * toRat (rename (loInj 0) Q4) *
          toRat (rename (loInj 0) Q5) * toRat (rename (loInj 0) Q6) / toRat (rename (loInj 0) d.B) ^ 2 =
          lam 2 * toRat (rename (loInj 2) S) * toRat (rename (loInj 2) Q4) *
          toRat (rename (loInj 2) Q5) * toRat (rename (loInj 2) Q6) / toRat (rename (loInj 2) d.B) ^ 2 := by
        rw [q6_02]; linear_combination -toRat (rename (loInj 0) Q5) * hl2
      rw [h2]
      exact hcancel (hQ_lo 2 S hS_ne) (hQ_lo 2 Q4 hQ4_ne) (hQ_lo 2 Q5 hQ5_ne) (hQ_lo 2 Q6 hQ6_ne) (hB_lo 2)
    have hterm3 : (lam 0 * toRat (rename (loInj 0) S) * toRat (rename (loInj 0) Q4) *
        toRat (rename (loInj 0) Q5) * toRat (rename (loInj 0) Q6) / toRat (rename (loInj 0) d.B) ^ 2) *
        (toRat (rename (loInj 3) d.delta0) /
          (toRat (rename (loInj 3) S) * toRat (rename (loInj 3) Q4) *
            toRat (rename (loInj 3) Q5) * toRat (rename (loInj 3) Q6))) =
        -(lam 3 * (toRat (rename (loInj 3) d.delta0) / toRat (rename (loInj 3) d.B) ^ 2)) := by
      have h3 : lam 0 * toRat (rename (loInj 0) S) * toRat (rename (loInj 0) Q4) *
          toRat (rename (loInj 0) Q5) * toRat (rename (loInj 0) Q6) / toRat (rename (loInj 0) d.B) ^ 2 =
          -(lam 3 * toRat (rename (loInj 3) S) * toRat (rename (loInj 3) Q4) *
          toRat (rename (loInj 3) Q5) * toRat (rename (loInj 3) Q6) / toRat (rename (loInj 3) d.B) ^ 2) := by
        rw [q8_03]; linear_combination toRat (rename (loInj 0) Q6) * hl3
      rw [h3, neg_mul]
      exact congrArg Neg.neg (hcancel (hQ_lo 3 S hS_ne) (hQ_lo 3 Q4 hQ4_ne) (hQ_lo 3 Q5 hQ5_ne) (hQ_lo 3 Q6 hQ6_ne) (hB_lo 3))
    linear_combination hterm0 - hterm1 + hterm2 - hterm3 + heq_x0
  have hH_odd : ∀ s ∈ oddSlots, pderivFrac s H = 0 := fun s hs ↦ by
    have hs0 : s ≠ 0 := fun h ↦ absurd (h ▸ hs) (by decide)
    have hs4 : s ≠ 4 := fun h ↦ absurd (h ▸ hs) (by decide)
    have hs5 : s ≠ 5 := fun h ↦ absurd (h ▸ hs) (by decide)
    have hs6 : s ≠ 6 := fun h ↦ absurd (h ▸ hs) (by decide)
    rw [show H = toRat d.delta0 / toRat (S * Q4 * Q5 * Q6) by simp only [H, toRat_mul]]
    refine pderivFrac_eq_zero_of_notMem_vars
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hS_ne hQ4_ne) hQ5_ne) hQ6_ne)
      (fun hm ↦ by
        have := d.delta0_vars_subset hm; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h | h; exact hs4 h; exact hs5 h; exact hs6 h) ?_
    intro hm
    rcases mem_union.mp (vars_mul _ _ hm) with h1 | h6
    · rcases mem_union.mp (vars_mul _ _ h1) with h2 | h5
      · rcases mem_union.mp (vars_mul _ _ h2) with hS | h4
        · exact hs0 (mem_singleton.mp (hS_vars hS))
        · have := hQ4_vars h4; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h; exact hs0 h; exact hs4 h
      · have := hQ5_vars h5; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h; exact hs0 h; exact hs5 h
    · have := hQ6_vars h6; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h; exact hs0 h; exact hs6 h
  have hH_d45 : pderivFrac 4 (pderivFrac 5 H) = 0 := by
    have h1 := congrArg (pderivFrac 6) hH_alt
    simp only [pderivFrac_sub, pderivFrac_add, pderivFrac_zero,
      show pderivFrac 6 (embLo 0 H) = embLo 0 (pderivFrac 5 H) from hpd_even_hit H 0 5 (by decide),
      hpd_even H hH_odd 1 6 (by decide),
      show pderivFrac 6 (embLo 2 H) = embLo 2 (pderivFrac 4 H) from hpd_even_hit H 2 4 (by decide),
      hpd_even H hH_odd 3 6 (by decide), sub_zero] at h1
    have h2 := congrArg (pderivFrac 5) h1
    have hH4_odd : ∀ s ∈ oddSlots, pderivFrac s (pderivFrac 4 H) = 0 := fun s hs ↦ by
      rw [pderivFrac_comm s 4, hH_odd s hs, pderivFrac_zero]
    simp only [pderivFrac_add, pderivFrac_zero,
      show pderivFrac 5 (embLo 0 (pderivFrac 5 H)) = embLo 0 (pderivFrac 4 (pderivFrac 5 H)) from hpd_even_hit (pderivFrac 5 H) 0 4 (by decide),
      hpd_even (pderivFrac 4 H) hH4_odd 2 5 (by decide), add_zero] at h2
    exact (embLo 0).injective (by rw [map_zero]; exact h2)
  have hH_d46 : pderivFrac 4 (pderivFrac 6 H) = 0 := by
    have h1 := congrArg (pderivFrac 8) hH_alt
    simp only [pderivFrac_sub, pderivFrac_add, pderivFrac_zero,
      show pderivFrac 8 (embLo 0 H) = embLo 0 (pderivFrac 6 H) from hpd_even_hit H 0 6 (by decide),
      hpd_even H hH_odd 1 8 (by decide),
      hpd_even H hH_odd 2 8 (by decide),
      show pderivFrac 8 (embLo 3 H) = embLo 3 (pderivFrac 4 H) from hpd_even_hit H 3 4 (by decide),
      sub_zero, add_zero] at h1
    have h2 := congrArg (pderivFrac 5) h1
    have hH4_odd : ∀ s ∈ oddSlots, pderivFrac s (pderivFrac 4 H) = 0 := fun s hs ↦ by
      rw [pderivFrac_comm s 4, hH_odd s hs, pderivFrac_zero]
    simp only [pderivFrac_sub, pderivFrac_zero,
      show pderivFrac 5 (embLo 0 (pderivFrac 6 H)) = embLo 0 (pderivFrac 4 (pderivFrac 6 H)) from hpd_even_hit (pderivFrac 6 H) 0 4 (by decide),
      hpd_even (pderivFrac 4 H) hH4_odd 3 5 (by decide), sub_zero] at h2
    exact (embLo 0).injective (by rw [map_zero]; exact h2)
  exact ⟨Q4, S, hQ4_ne, hQ4_vars, hS_ne, hS_vars, hQ45_rp, hW4_eq, hW5_eq, hW6_eq, hH_d45, hH_d46⟩

/-- Pure partial-fraction double-derivative pole-extraction lemma on `RatF (Fin 8) K`! -/
private theorem pf_deriv_pair [CharZero K] (i j : Fin 8) (hi0 : i ≠ 0) (hj0 : j ≠ 0)
    (u v w Ru Rv Rw : RatF (Fin 8) K)
    (hu0 : pderivFrac 0 u = 0) (hv0 : pderivFrac 0 v = 0) (hw0 : pderivFrac 0 w = 0)
    (hRu0 : pderivFrac 0 Ru = 0) (hRv0 : pderivFrac 0 Rv = 0) (hRw0 : pderivFrac 0 Rw = 0)
    (huj : pderivFrac j u = 0) (hvi : pderivFrac i v = 0) (hwi : pderivFrac i w = 0)
    (hwj : pderivFrac j w = 0)
    (huv : u - v ≠ 0) (huw : u - w ≠ 0)
    (hdd : pderivFrac i (pderivFrac j (Ru / (toRat (X 0) - u) + Rv / (toRat (X 0) - v) + Rw / (toRat (X 0) - w))) = 0) :
    pderivFrac j Ru * pderivFrac i u = 0 := by
  have hX0_ne_r : ∀ r : RatF (Fin 8) K, pderivFrac 0 r = 0 → toRat (X 0 : MvPolynomial (Fin 8) K) - r ≠ 0 := by
    intro r hr h0
    have h1 := congrArg (pderivFrac 0) h0
    rw [pderivFrac_sub, pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, hr, sub_zero, pderivFrac_zero] at h1
    exact one_ne_zero h1
  have hpoly4_zero : ∀ (u0 c0 c1 c2 c3 c4 : RatF (Fin 8) K),
      pderivFrac 0 u0 = 0 → pderivFrac 0 c0 = 0 → pderivFrac 0 c1 = 0 →
      pderivFrac 0 c2 = 0 → pderivFrac 0 c3 = 0 → pderivFrac 0 c4 = 0 →
      c0 + c1 * (toRat (X 0) - u0) + c2 * (toRat (X 0) - u0) ^ 2 +
        c3 * (toRat (X 0) - u0) ^ 3 + c4 * (toRat (X 0) - u0) ^ 4 = 0 → c0 = 0 := by
    intro u0 c0 c1 c2 c3 c4 hu h0 h1 h2 h3 h4 heq
    set t := toRat (X (0 : Fin 8)) - u0
    have ht : pderivFrac 0 t = 1 := by
      simp only [t, pderivFrac_sub, pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, hu, sub_zero]
    have hp : ∀ n : ℕ, pderivFrac 0 (t ^ n) = (n : RatF (Fin 8) K) * t ^ (n - 1) := by
      intro n; induction n with
      | zero => simp [pderivFrac_one]
      | succ m ih =>
        rw [pow_succ, pderivFrac_mul, ih, ht]
        cases m with
        | zero => simp
        | succ k => simp [pow_succ]; ring
    have hC_nat : ∀ n : ℕ, pderivFrac 0 (n : RatF (Fin 8) K) = 0 := fun n ↦ by
      simpa only [map_natCast] using pderivFrac_C (K := K) (0 : Fin 8) (n : K)
    have hd1 : c1 + 2 * c2 * t + 3 * c3 * t ^ 2 + 4 * c4 * t ^ 3 = 0 := by
      have h := congrArg (pderivFrac 0) heq
      simp only [pderivFrac_add, pderivFrac_mul, pderivFrac_zero, h0, h1, h2, h3, h4, ht, hp 2, hp 3, hp 4] at h
      norm_num at h; linear_combination h
    have hd2 : 2 * c2 + 6 * c3 * t + 12 * c4 * t ^ 2 = 0 := by
      have h := congrArg (pderivFrac 0) hd1
      simp only [pderivFrac_add, pderivFrac_mul, pderivFrac_zero,
        show pderivFrac 0 (2 : RatF (Fin 8) K) = 0 from hC_nat 2,
        show pderivFrac 0 (3 : RatF (Fin 8) K) = 0 from hC_nat 3,
        show pderivFrac 0 (4 : RatF (Fin 8) K) = 0 from hC_nat 4,
        h1, h2, h3, h4, ht, hp 2, hp 3] at h
      norm_num at h; linear_combination h
    have hd3 : 6 * c3 + 24 * c4 * t = 0 := by
      have h := congrArg (pderivFrac 0) hd2
      simp only [pderivFrac_add, pderivFrac_mul, pderivFrac_zero,
        show pderivFrac 0 (2 : RatF (Fin 8) K) = 0 from hC_nat 2,
        show pderivFrac 0 (6 : RatF (Fin 8) K) = 0 from hC_nat 6,
        show pderivFrac 0 (12 : RatF (Fin 8) K) = 0 from hC_nat 12,
        h2, h3, h4, ht, hp 2] at h
      norm_num at h; linear_combination h
    have hd4 : (24 : RatF (Fin 8) K) * c4 = 0 := by
      have h := congrArg (pderivFrac 0) hd3
      simp only [pderivFrac_add, pderivFrac_mul, pderivFrac_zero,
        show pderivFrac 0 (6 : RatF (Fin 8) K) = 0 from hC_nat 6,
        show pderivFrac 0 (24 : RatF (Fin 8) K) = 0 from hC_nat 24,
        h3, h4, ht] at h
      linear_combination h
    have hc4 : c4 = 0 := (mul_eq_zero.mp hd4).resolve_left (by norm_num)
    have hc3 : c3 = 0 := (mul_eq_zero.mp (show (6 : RatF (Fin 8) K) * c3 = 0 by rw [hc4] at hd3; linear_combination hd3)).resolve_left (by norm_num)
    have hc2 : c2 = 0 := (mul_eq_zero.mp (show (2 : RatF (Fin 8) K) * c2 = 0 by rw [hc4, hc3] at hd2; linear_combination hd2)).resolve_left (by norm_num)
    have hc1 : c1 = 0 := by rw [hc4, hc3, hc2] at hd1; linear_combination hd1
    rw [hc4, hc3, hc2, hc1] at heq; linear_combination heq
  have hpole : ∀ (A B C D E : RatF (Fin 8) K),
      pderivFrac 0 A = 0 → pderivFrac 0 B = 0 → pderivFrac 0 C = 0 →
      pderivFrac 0 D = 0 → pderivFrac 0 E = 0 →
      A / (toRat (X 0) - u) ^ 2 + B / (toRat (X 0) - u) +
        C / (toRat (X 0) - v) ^ 2 + D / (toRat (X 0) - v) + E / (toRat (X 0) - w) = 0 → A = 0 := by
    intro A B C D E hA hB hC hD hE heq
    have hnum : A * (toRat (X 0) - v) ^ 2 * (toRat (X 0) - w) +
        B * (toRat (X 0) - u) * (toRat (X 0) - v) ^ 2 * (toRat (X 0) - w) +
        C * (toRat (X 0) - u) ^ 2 * (toRat (X 0) - w) +
        D * (toRat (X 0) - u) ^ 2 * (toRat (X 0) - v) * (toRat (X 0) - w) +
        E * (toRat (X 0) - u) ^ 2 * (toRat (X 0) - v) ^ 2 = 0 := by
      field_simp [hX0_ne_r u hu0, hX0_ne_r v hv0, hX0_ne_r w hw0] at heq
      linear_combination heq
    set α := u - v; set β := u - w
    have hα0 : pderivFrac 0 α = 0 := by simp [α, pderivFrac_sub, hu0, hv0]
    have hβ0 : pderivFrac 0 β = 0 := by simp [β, pderivFrac_sub, hu0, hw0]
    have h2_0 : pderivFrac 0 (2 : RatF (Fin 8) K) = 0 := by
      simpa only [map_ofNat] using pderivFrac_C (K := K) (0 : Fin 8) (2 : K)
    have hrec : A * α ^ 2 * β +
        (A * (α ^ 2 + 2 * α * β) + B * α ^ 2 * β) * (toRat (X 0) - u) +
        (A * (2 * α + β) + B * (α ^ 2 + 2 * α * β) + C * β + D * α * β + E * α ^ 2) * (toRat (X 0) - u) ^ 2 +
        (A + B * (2 * α + β) + C + D * (α + β) + 2 * E * α) * (toRat (X 0) - u) ^ 3 +
        (B + D + E) * (toRat (X 0) - u) ^ 4 = 0 := by
      have hxv : toRat (X 0) - v = (toRat (X 0) - u) + α := by simp [α]
      have hxw : toRat (X 0) - w = (toRat (X 0) - u) + β := by simp [β]
      rw [hxv, hxw] at hnum; linear_combination hnum
    have hc0 := hpoly4_zero u _ _ _ _ _ hu0
      (by simp [sq, pderivFrac_mul, hA, hα0, hβ0])
      (by simp [sq, pderivFrac_add, pderivFrac_mul, h2_0, hA, hB, hα0, hβ0])
      (by simp [sq, pderivFrac_add, pderivFrac_mul, h2_0, hA, hB, hC, hD, hE, hα0, hβ0])
      (by simp [pderivFrac_add, pderivFrac_mul, h2_0, hA, hB, hC, hD, hE, hα0, hβ0])
      (by simp [pderivFrac_add, hB, hD, hE]) hrec
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hc0).resolve_right huw)).resolve_right (pow_ne_zero 2 huv)
  have hX0_di : ∀ k : Fin 8, k ≠ 0 → pderivFrac k (toRat (X 0 : MvPolynomial (Fin 8) K)) = 0 := fun k hk ↦ by
    rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hk.symm, toRat_zero]
  have h1 : pderivFrac j (Ru / (toRat (X 0) - u) + Rv / (toRat (X 0) - v) + Rw / (toRat (X 0) - w)) =
      pderivFrac j Ru / (toRat (X 0) - u) +
      (pderivFrac j Rv / (toRat (X 0) - v) + Rv * pderivFrac j v / (toRat (X 0) - v) ^ 2) +
      pderivFrac j Rw / (toRat (X 0) - w) := by
    simp only [pderivFrac_add, pderivFrac_div, pderivFrac_sub, hX0_di j hj0, huj, hwj]
    field_simp [hX0_ne_r u hu0, hX0_ne_r v hv0, hX0_ne_r w hw0]; ring
  rw [h1] at hdd
  have h2 : (pderivFrac j Ru * pderivFrac i u) / (toRat (X 0) - u) ^ 2 +
      pderivFrac i (pderivFrac j Ru) / (toRat (X 0) - u) +
      pderivFrac i (Rv * pderivFrac j v) / (toRat (X 0) - v) ^ 2 +
      pderivFrac i (pderivFrac j Rv) / (toRat (X 0) - v) +
      pderivFrac i (pderivFrac j Rw) / (toRat (X 0) - w) = 0 := by
    have hpd_sq : pderivFrac i ((toRat (X 0) - v) ^ 2) = 0 := by
      rw [sq, pderivFrac_mul, pderivFrac_sub, hX0_di i hi0, hvi]; ring
    have hu' := hX0_ne_r u hu0; have hv' := hX0_ne_r v hv0; have hw' := hX0_ne_r w hw0
    have hd1 : pderivFrac i (pderivFrac j Ru / (toRat (X 0) - u)) =
        pderivFrac i (pderivFrac j Ru) / (toRat (X 0) - u) +
          (pderivFrac j Ru * pderivFrac i u) / (toRat (X 0) - u) ^ 2 := by
      rw [pderivFrac_div, pderivFrac_sub, hX0_di i hi0]; field_simp [hu']; ring
    have hd2 : pderivFrac i (pderivFrac j Rv / (toRat (X 0) - v)) =
        pderivFrac i (pderivFrac j Rv) / (toRat (X 0) - v) := by
      rw [pderivFrac_div, pderivFrac_sub, hX0_di i hi0, hvi]; field_simp [hv']; ring
    have hd3 : pderivFrac i (Rv * pderivFrac j v / (toRat (X 0) - v) ^ 2) =
        pderivFrac i (Rv * pderivFrac j v) / (toRat (X 0) - v) ^ 2 := by
      rw [pderivFrac_div, hpd_sq]; field_simp [hv']; ring
    have hd4 : pderivFrac i (pderivFrac j Rw / (toRat (X 0) - w)) =
        pderivFrac i (pderivFrac j Rw) / (toRat (X 0) - w) := by
      rw [pderivFrac_div, pderivFrac_sub, hX0_di i hi0, hwi]; field_simp [hw']; ring
    simp only [pderivFrac_add, hd1, hd2, hd3, hd4] at hdd
    linear_combination hdd
  have hc0 : ∀ f : RatF (Fin 8) K, pderivFrac 0 f = 0 → ∀ k : Fin 8, pderivFrac 0 (pderivFrac k f) = 0 :=
    fun f hf k ↦ by rw [pderivFrac_comm 0 k, hf, pderivFrac_zero]
  exact hpole _ _ _ _ _
    (by rw [pderivFrac_mul, hc0 Ru hRu0 j, hc0 u hu0 i]; ring)
    (hc0 _ (hc0 Ru hRu0 j) i)
    (hc0 _ (by rw [pderivFrac_mul, hRv0, hc0 v hv0 j]; ring) i)
    (hc0 _ (hc0 Rv hRv0 j) i)
    (hc0 _ (hc0 Rw hRw0 j) i) h2

/-- Abstract partial-fraction identities for `M / ((x - r4)(x - r5)(x - r6))` over any field. -/
private theorem pf_decomp_three {F : Type*} [Field F] (M x r4 r5 r6 : F)
    (hx4 : x - r4 ≠ 0) (hx5 : x - r5 ≠ 0) (hx6 : x - r6 ≠ 0)
    (h45 : r4 - r5 ≠ 0) (h46 : r4 - r6 ≠ 0) (h56 : r5 - r6 ≠ 0) :
    M / ((x - r4) * (x - r5) * (x - r6)) =
      (M / ((r4 - r5) * (r4 - r6))) / (x - r4) +
      (M / ((r5 - r4) * (r5 - r6))) / (x - r5) +
      (M / ((r6 - r4) * (r6 - r5))) / (x - r6) ∧
    M / ((r4 - r5) * (r4 - r6)) + M / ((r5 - r4) * (r5 - r6)) + M / ((r6 - r4) * (r6 - r5)) = 0 ∧
    r4 * (M / ((r4 - r5) * (r4 - r6))) + r5 * (M / ((r5 - r4) * (r5 - r6))) +
      r6 * (M / ((r6 - r4) * (r6 - r5))) = 0 := by
  have h54 : r5 - r4 ≠ 0 := fun h ↦ h45 (by linear_combination -h)
  have h64 : r6 - r4 ≠ 0 := fun h ↦ h46 (by linear_combination -h)
  have h65 : r6 - r5 ≠ 0 := fun h ↦ h56 (by linear_combination -h)
  refine ⟨?_, ?_, ?_⟩ <;> (field_simp [hx4, hx5, hx6, h45, h46, h56, h54, h64, h65]; ring)

/-- Helper for `exists_quad_of_isLowerRank3`: `Q4.degreeOf 0 = 0`! -/
private theorem Q4_deg0_eq_zero_of_isLowerRank3 [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hvars : P.vars = Finset.univ)
    {Q4 S : MvPolynomial (Fin 8) K}
    (hQ4_vars : Q4.vars ⊆ {0, 4}) (hS_ne : S ≠ 0)
    (hQ45_rp : IsRelPrime Q4 (rename (Equiv.swap 4 5) Q4))
    (hdeg0_sum : S.degreeOf 0 + 2 * Q4.degreeOf 0 ≤ 2)
    (hH_d45 : pderivFrac 4 (pderivFrac 5 (toRat d.delta0 /
      (toRat S * toRat Q4 * toRat (rename (Equiv.swap 4 5) Q4) * toRat (rename (Equiv.swap 4 6) Q4)))) = 0)
    (hH_d46 : pderivFrac 4 (pderivFrac 6 (toRat d.delta0 /
      (toRat S * toRat Q4 * toRat (rename (Equiv.swap 4 5) Q4) * toRat (rename (Equiv.swap 4 6) Q4)))) = 0) :
    Q4.degreeOf 0 = 0 := by
  let Q5 : MvPolynomial (Fin 8) K := rename (Equiv.swap 4 5) Q4
  let Q6 : MvPolynomial (Fin 8) K := rename (Equiv.swap 4 6) Q4
  let H : RatF (Fin 8) K := toRat d.delta0 / (toRat S * toRat Q4 * toRat Q5 * toRat Q6)
  by_contra hnz
  have hQ4_deg0_eq : Q4.degreeOf 0 = 1 := by omega
  have hS_deg0 : S.degreeOf 0 = 0 := by omega
  let a4 := pderiv 0 Q4
  let b4 := evalVarZero 0 Q4
  have hQ4_lin : Q4 = a4 * X 0 + b4 := eq_pderiv_mul_X_add_of_deg_le_one (by omega)
  have ha4_ne : a4 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul, zero_add] at hQ4_lin
    have h0n : (0 : Fin 8) ∉ Q4.vars := hQ4_lin ▸ notMem_vars_evalVarZero 0 Q4
    exact hnz (not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr h0n))
  have ha4_vars : a4.vars ⊆ {4} := fun v hv ↦ by
    dsimp only [a4] at hv
    have hv1 := hQ4_vars (vars_pderiv_subset 0 Q4 hv)
    have hv0 : v ≠ 0 := fun h ↦ notMem_vars_pderiv_of_deg_le_one (by omega : Q4.degreeOf 0 ≤ 1) (h ▸ hv)
    simp at hv1 ⊢; exact hv1.resolve_left hv0
  have hb4_vars : b4.vars ⊆ {4} := fun v hv ↦ by
    dsimp only [b4] at hv
    have hv0 : v ≠ 0 := fun h ↦ notMem_vars_evalVarZero 0 Q4 (h ▸ hv)
    have hv1 : v ∈ Q4.vars := by
      obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
      simp only [mem_support_iff, coeff_evalVarZero] at hm
      split_ifs at hm with h0'
      · exact (mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hm, hmv⟩
      · exact absurd rfl hm
    have := hQ4_vars hv1; simp at this ⊢; exact this.resolve_left hv0
  let a5 := rename (Equiv.swap 4 5) a4
  let b5 := rename (Equiv.swap 4 5) b4
  let a6 := rename (Equiv.swap 4 6) a4
  let b6 := rename (Equiv.swap 4 6) b4
  have ha5_ne : a5 ≠ 0 := fun h0 ↦ ha4_ne (rename_injective _ (Equiv.swap (4 : Fin 8) 5).injective (h0.trans (map_zero _).symm))
  have ha6_ne : a6 ≠ 0 := fun h0 ↦ ha4_ne (rename_injective _ (Equiv.swap (4 : Fin 8) 6).injective (h0.trans (map_zero _).symm))
  let r4 : RatF (Fin 8) K := -toRat b4 / toRat a4
  let r5 : RatF (Fin 8) K := -toRat b5 / toRat a5
  let r6 : RatF (Fin 8) K := -toRat b6 / toRat a6
  have hr4_d4 : pderivFrac 4 r4 ≠ 0 :=
    pderiv_root_ne_zero_of_isRelPrime ha4_ne ha4_vars hb4_vars (by rw [← hQ4_lin]; exact hQ45_rp)
  have hr4_ne_r5 : r4 - r5 ≠ 0 := fun h0 ↦ by
    have hd := congrArg (pderivFrac 4) h0
    rw [pderivFrac_sub, pderivFrac_zero] at hd
    have hr5_d4 : pderivFrac 4 r5 = 0 := by
      rw [show r5 = toRat (-b5) / toRat a5 by simp only [r5, map_neg]]
      refine pderivFrac_eq_zero_of_notMem_vars ha5_ne ?_ ?_
      · intro hm; rw [vars_neg] at hm
        obtain ⟨s, hs, hse⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        have h4 := mem_singleton.mp (hb4_vars hs); subst h4; simp at hse
      · intro hm
        obtain ⟨s, hs, hse⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        have h4 := mem_singleton.mp (ha4_vars hs); subst h4; simp at hse
    rw [hr5_d4, sub_zero] at hd; exact hr4_d4 hd
  have hr4_ne_r6 : r4 - r6 ≠ 0 := fun h0 ↦ by
    have hd := congrArg (pderivFrac 4) h0
    rw [pderivFrac_sub, pderivFrac_zero] at hd
    have hr6_d4 : pderivFrac 4 r6 = 0 := by
      rw [show r6 = toRat (-b6) / toRat a6 by simp only [r6, map_neg]]
      refine pderivFrac_eq_zero_of_notMem_vars ha6_ne ?_ ?_
      · intro hm; rw [vars_neg] at hm
        obtain ⟨s, hs, hse⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        have h4 := mem_singleton.mp (hb4_vars hs); subst h4; simp at hse
      · intro hm
        obtain ⟨s, hs, hse⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        have h4 := mem_singleton.mp (ha4_vars hs); subst h4; simp at hse
    rw [hr6_d4, sub_zero] at hd; exact hr4_d4 hd
  have hr5_ne_r6 : r5 - r6 ≠ 0 := by
    have hsw := (map_ne_zero (ratPermL (K := K) (Equiv.swap 4 5))).mpr hr4_ne_r6
    have hb_eq : rename (Equiv.swap (4 : Fin 8) 5 ∘ Equiv.swap 4 6) b4 = rename (Equiv.swap 4 6) b4 := by
      rw [MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
      have h4 := mem_singleton.mp (hb4_vars hs); subst h4; exact congrArg MvPolynomial.X (by decide)
    have ha_eq : rename (Equiv.swap (4 : Fin 8) 5 ∘ Equiv.swap 4 6) a4 = rename (Equiv.swap 4 6) a4 := by
      rw [MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
      have h4 := mem_singleton.mp (ha4_vars hs); subst h4; exact congrArg MvPolynomial.X (by decide)
    have heq : ratPermL (K := K) (Equiv.swap 4 5) (r4 - r6) = r5 - r6 := by
      simp only [r4, r5, r6, map_sub, map_div₀, map_neg, ratPermL_toRat, a5, b5, a6, b6, rename_rename, hb_eq, ha_eq]
    rwa [heq] at hsw
  let M : RatF (Fin 8) K := toRat d.delta0 / (toRat S * toRat a4 * toRat a5 * toRat a6)
  let R4 : RatF (Fin 8) K := M / ((r4 - r5) * (r4 - r6))
  let R5 : RatF (Fin 8) K := M / ((r5 - r4) * (r5 - r6))
  let R6 : RatF (Fin 8) K := M / ((r6 - r4) * (r6 - r5))
  have hM_ne : M ≠ 0 := div_ne_zero (toRat_ne_zero_iff.mpr (d.delta0_ne_zero hirr hvars))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (toRat_ne_zero_iff.mpr hS_ne) (toRat_ne_zero_iff.mpr ha4_ne))
      (toRat_ne_zero_iff.mpr ha5_ne)) (toRat_ne_zero_iff.mpr ha6_ne))
  have hR4_ne : R4 ≠ 0 := div_ne_zero hM_ne (mul_ne_zero hr4_ne_r5 hr4_ne_r6)
  have hQ4_fac : toRat Q4 = toRat a4 * (toRat (X 0) - r4) := by
    rw [hQ4_lin]; simp only [r4, toRat_add, toRat_mul]
    field_simp [toRat_ne_zero_iff.mpr ha4_ne]; ring
  have hQ5_fac : toRat Q5 = toRat a5 * (toRat (X 0) - r5) := by
    have h5 : Q5 = a5 * X 0 + b5 := by
      simp only [Q5, a5, b5, hQ4_lin, map_add, map_mul, rename_X,
        Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 8) ≠ 4 by decide) (show (0 : Fin 8) ≠ 5 by decide)]
    rw [h5]; simp only [r5, toRat_add, toRat_mul]
    field_simp [toRat_ne_zero_iff.mpr ha5_ne]; ring
  have hQ6_fac : toRat Q6 = toRat a6 * (toRat (X 0) - r6) := by
    have h6 : Q6 = a6 * X 0 + b6 := by
      simp only [Q6, a6, b6, hQ4_lin, map_add, map_mul, rename_X,
        Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 8) ≠ 4 by decide) (show (0 : Fin 8) ≠ 6 by decide)]
    rw [h6]; simp only [r6, toRat_add, toRat_mul]
    field_simp [toRat_ne_zero_iff.mpr ha6_ne]; ring
  have hX0_ne_r : ∀ (r : RatF (Fin 8) K), pderivFrac 0 r = 0 → toRat (X 0) - r ≠ 0 := fun r hr h0 ↦ by
    have hd := congrArg (pderivFrac 0) h0
    rw [pderivFrac_sub, pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, hr, sub_zero, pderivFrac_zero] at hd
    exact one_ne_zero hd
  have hr4_d0 : pderivFrac 0 r4 = 0 := by
    rw [show r4 = toRat (-b4) / toRat a4 by simp only [r4, map_neg]]
    exact pderivFrac_eq_zero_of_notMem_vars ha4_ne
      (fun hm ↦ by rw [vars_neg] at hm; exact absurd (mem_singleton.mp (hb4_vars hm)) (by decide))
      (fun hm ↦ absurd (mem_singleton.mp (ha4_vars hm)) (by decide))
  have hr5_d0 : pderivFrac 0 r5 = 0 := by
    rw [show r5 = toRat (-b5) / toRat a5 by simp only [r5, map_neg]]
    exact pderivFrac_eq_zero_of_notMem_vars ha5_ne
      (fun hm ↦ by rw [vars_neg] at hm; obtain ⟨s, hs, hs0⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
                   have h4 := mem_singleton.mp (hb4_vars hs); subst h4; simp at hs0)
      (fun hm ↦ by obtain ⟨s, hs, hs0⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
                   have h4 := mem_singleton.mp (ha4_vars hs); subst h4; simp at hs0)
  have hr6_d0 : pderivFrac 0 r6 = 0 := by
    rw [show r6 = toRat (-b6) / toRat a6 by simp only [r6, map_neg]]
    exact pderivFrac_eq_zero_of_notMem_vars ha6_ne
      (fun hm ↦ by rw [vars_neg] at hm; obtain ⟨s, hs, hs0⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
                   have h4 := mem_singleton.mp (hb4_vars hs); subst h4; simp at hs0)
      (fun hm ↦ by obtain ⟨s, hs, hs0⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
                   have h4 := mem_singleton.mp (ha4_vars hs); subst h4; simp at hs0)
  obtain ⟨hpf_eq, hsumR, hsumrR⟩ := pf_decomp_three M (toRat (X 0)) r4 r5 r6
    (hX0_ne_r r4 hr4_d0) (hX0_ne_r r5 hr5_d0) (hX0_ne_r r6 hr6_d0) hr4_ne_r5 hr4_ne_r6 hr5_ne_r6
  have hH_pf : H = R4 / (toRat (X 0) - r4) + R5 / (toRat (X 0) - r5) + R6 / (toRat (X 0) - r6) := by
    rw [← hpf_eq]
    simp only [H, M, hQ4_fac, hQ5_fac, hQ6_fac]
    have hS' := toRat_ne_zero_iff.mpr hS_ne
    have ha4' := toRat_ne_zero_iff.mpr ha4_ne
    have ha5' := toRat_ne_zero_iff.mpr ha5_ne
    have ha6' := toRat_ne_zero_iff.mpr ha6_ne
    rw [div_div]
    congr 1; ring
  have hS_d0 : pderivFrac 0 (toRat S) = 0 := by
    rw [pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars (fun hm ↦ (mem_vars_iff_degreeOf_ne_zero.mp hm) hS_deg0), toRat_zero]
  have hM_d0 : pderivFrac 0 M = 0 := by
    have hd0 : pderivFrac 0 (toRat d.delta0) = 0 := by
      rw [pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars (fun hm ↦ absurd (d.delta0_vars_subset hm) (by decide)), toRat_zero]
    have ha4_0 : pderivFrac 0 (toRat a4) = 0 := by
      rw [pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars (fun hm ↦ absurd (mem_singleton.mp (ha4_vars hm)) (by decide)), toRat_zero]
    have ha5_0 : pderivFrac 0 (toRat a5) = 0 := by
      rw [pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars (fun hm ↦ by
        obtain ⟨s, hs, hs0⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        have h4 := mem_singleton.mp (ha4_vars hs); subst h4; simp at hs0), toRat_zero]
    have ha6_0 : pderivFrac 0 (toRat a6) = 0 := by
      rw [pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars (fun hm ↦ by
        obtain ⟨s, hs, hs0⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        have h4 := mem_singleton.mp (ha4_vars hs); subst h4; simp at hs0), toRat_zero]
    simp only [M, pderivFrac_div, pderivFrac_mul, hd0, hS_d0, ha4_0, ha5_0, ha6_0]; ring
  have hR4_d0 : pderivFrac 0 R4 = 0 := by simp only [R4, pderivFrac_div, pderivFrac_mul, pderivFrac_sub, hM_d0, hr4_d0, hr5_d0, hr6_d0]; ring
  have hR5_d0 : pderivFrac 0 R5 = 0 := by simp only [R5, pderivFrac_div, pderivFrac_mul, pderivFrac_sub, hM_d0, hr4_d0, hr5_d0, hr6_d0]; ring
  have hR6_d0 : pderivFrac 0 R6 = 0 := by simp only [R6, pderivFrac_div, pderivFrac_mul, pderivFrac_sub, hM_d0, hr4_d0, hr5_d0, hr6_d0]; ring
  have hr_d_ne : ∀ (i j : Fin 8) (r : RatF (Fin 8) K),
      (i = 4 → j ≠ 4 → r = r4 → pderivFrac j r = 0) ∧
      (i = 5 → j ≠ 5 → r = r5 → pderivFrac j r = 0) ∧
      (i = 6 → j ≠ 6 → r = r6 → pderivFrac j r = 0) := by
    intro i j r
    refine ⟨fun _ hj hrr ↦ ?_, fun _ hj hrr ↦ ?_, fun _ hj hrr ↦ ?_⟩
    · subst hrr
      rw [show r4 = toRat (-b4) / toRat a4 by simp only [r4, map_neg]]
      exact pderivFrac_eq_zero_of_notMem_vars ha4_ne
        (fun hm ↦ by rw [vars_neg] at hm; exact hj (mem_singleton.mp (hb4_vars hm)))
        (fun hm ↦ hj (mem_singleton.mp (ha4_vars hm)))
    · subst hrr
      rw [show r5 = toRat (-b5) / toRat a5 by simp only [r5, map_neg]]
      exact pderivFrac_eq_zero_of_notMem_vars ha5_ne
        (fun hm ↦ by rw [vars_neg] at hm; obtain ⟨s, hs, hsj⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
                     have h4 := mem_singleton.mp (hb4_vars hs); subst h4; exact hj (by simpa using hsj.symm))
        (fun hm ↦ by obtain ⟨s, hs, hsj⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
                     have h4 := mem_singleton.mp (ha4_vars hs); subst h4; exact hj (by simpa using hsj.symm))
    · subst hrr
      rw [show r6 = toRat (-b6) / toRat a6 by simp only [r6, map_neg]]
      exact pderivFrac_eq_zero_of_notMem_vars ha6_ne
        (fun hm ↦ by rw [vars_neg] at hm; obtain ⟨s, hs, hsj⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
                     have h4 := mem_singleton.mp (hb4_vars hs); subst h4; exact hj (by simpa using hsj.symm))
        (fun hm ↦ by obtain ⟨s, hs, hsj⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
                     have h4 := mem_singleton.mp (ha4_vars hs); subst h4; exact hj (by simpa using hsj.symm))
  have hH_d45' : pderivFrac 4 (pderivFrac 5 H) = 0 := hH_d45
  have hH_d46' : pderivFrac 4 (pderivFrac 6 H) = 0 := hH_d46
  have hR5_d4 : pderivFrac 4 R5 = 0 := by
    have h := pf_deriv_pair 5 4 (by decide) (by decide) r5 r4 r6 R5 R4 R6 hr5_d0 hr4_d0 hr6_d0 hR5_d0 hR4_d0 hR6_d0
      ((hr_d_ne 5 4 r5).2.1 rfl (by decide) rfl) ((hr_d_ne 4 5 r4).1 rfl (by decide) rfl)
      ((hr_d_ne 6 5 r6).2.2 rfl (by decide) rfl) ((hr_d_ne 6 4 r6).2.2 rfl (by decide) rfl)
      (fun h0 ↦ hr4_ne_r5 (by linear_combination -h0)) hr5_ne_r6
      (by rw [pderivFrac_comm 5 4, show R5 / (toRat (X 0) - r5) + R4 / (toRat (X 0) - r4) + R6 / (toRat (X 0) - r6) = H by rw [hH_pf]; ring]; exact hH_d45')
    have hr5_d5 : pderivFrac 5 r5 ≠ 0 := by
      have hsw := (map_ne_zero (ratPermL (K := K) (Equiv.swap 4 5))).mpr hr4_d4
      have hcomm : ratPermL (K := K) (Equiv.swap 4 5) (pderivFrac 4 r4) = pderivFrac 5 r5 := by
        simp only [r4, r5, pderivFrac_div, pderivFrac_neg, pderivFrac_toRat,
          map_div₀, map_sub, map_mul, map_neg, map_pow, ratPermL_toRat, a5, b5]
        have hpd : ∀ q : MvPolynomial (Fin 8) K,
            rename (Equiv.swap 4 5) (pderiv 4 q) = pderiv 5 (rename (Equiv.swap 4 5) q) := fun q ↦ by
          have := rename_pderiv_of_injective (Equiv.swap (4 : Fin 8) 5).injective 4 q
          simpa using this
        rw [hpd a4, hpd b4]
      rwa [hcomm] at hsw
    exact (mul_eq_zero.mp h).resolve_right hr5_d5
  have hR6_d4 : pderivFrac 4 R6 = 0 := by
    have h := pf_deriv_pair 6 4 (by decide) (by decide) r6 r4 r5 R6 R4 R5 hr6_d0 hr4_d0 hr5_d0 hR6_d0 hR4_d0 hR5_d0
      ((hr_d_ne 6 4 r6).2.2 rfl (by decide) rfl) ((hr_d_ne 4 6 r4).1 rfl (by decide) rfl)
      ((hr_d_ne 5 6 r5).2.1 rfl (by decide) rfl) ((hr_d_ne 5 4 r5).2.1 rfl (by decide) rfl)
      (fun h0 ↦ hr4_ne_r6 (by linear_combination -h0)) (fun h0 ↦ hr5_ne_r6 (by linear_combination -h0))
      (by rw [pderivFrac_comm 6 4, show R6 / (toRat (X 0) - r6) + R4 / (toRat (X 0) - r4) + R5 / (toRat (X 0) - r5) = H by rw [hH_pf]; ring]; exact hH_d46')
    have hr6_d6 : pderivFrac 6 r6 ≠ 0 := by
      have hsw := (map_ne_zero (ratPermL (K := K) (Equiv.swap 4 6))).mpr hr4_d4
      have hcomm : ratPermL (K := K) (Equiv.swap 4 6) (pderivFrac 4 r4) = pderivFrac 6 r6 := by
        simp only [r4, r6, pderivFrac_div, pderivFrac_neg, pderivFrac_toRat,
          map_div₀, map_sub, map_mul, map_neg, map_pow, ratPermL_toRat, a6, b6]
        have hpd : ∀ q : MvPolynomial (Fin 8) K,
            rename (Equiv.swap 4 6) (pderiv 4 q) = pderiv 6 (rename (Equiv.swap 4 6) q) := fun q ↦ by
          have := rename_pderiv_of_injective (Equiv.swap (4 : Fin 8) 6).injective 4 q
          simpa using this
        rw [hpd a4, hpd b4]
      rwa [hcomm] at hsw
    exact (mul_eq_zero.mp h).resolve_right hr6_d6
  have hsumR' : R4 + R5 + R6 = 0 := hsumR
  have hsumrR' : r4 * R4 + r5 * R5 + r6 * R6 = 0 := hsumrR
  have hR4_d4 : pderivFrac 4 R4 = 0 := by
    have h := congrArg (pderivFrac 4) hsumR'
    simp only [pderivFrac_add, pderivFrac_zero, hR5_d4, hR6_d4, add_zero] at h; exact h
  have hfin := congrArg (pderivFrac 4) hsumrR'
  simp only [pderivFrac_add, pderivFrac_mul, pderivFrac_zero, hR4_d4, hR5_d4, hR6_d4,
    (hr_d_ne 5 4 r5).2.1 rfl (by decide) rfl, (hr_d_ne 6 4 r6).2.2 rfl (by decide) rfl,
    mul_zero, zero_mul, add_zero] at hfin
  exact hR4_ne ((mul_eq_zero.mp hfin).resolve_left hr4_d4)

/-- **Step 2A (`exists_quad_of_isLowerRank3`)**:
If `d.IsLowerRank3` over `CharZero K`, then there exist a nonzero polynomial `q : Polynomial K`
of degree `≤ 2` and a nonzero polynomial `S : MvPolynomial (Fin 8) K` with `S.vars ⊆ {0}` such that:
1. `W₄ = S * polyAt q 5 * polyAt q 6`,
2. `W₅ = -S * polyAt q 4 * polyAt q 6`,
3. `W₆ = S * polyAt q 4 * polyAt q 5`,
4. `pderivFrac 4 (pderivFrac 5 (toRat d.delta0 / (toRat (polyAt q 4) * toRat (polyAt q 5) * toRat (polyAt q 6)))) = 0`. -/
theorem exists_quad_of_isLowerRank3 [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (_hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (_hGA : GenericAgree (evalP P))
    (hr3 : d.IsLowerRank3) :
    ∃ (q : Polynomial K) (S : MvPolynomial (Fin 8) K),
      q ≠ 0 ∧ q.natDegree ≤ 2 ∧ S ≠ 0 ∧ S.vars ⊆ {0} ∧
      d.B * pderiv 4 d.A - d.A * pderiv 4 d.B = S * polyAt q 5 * polyAt q 6 ∧
      d.B * pderiv 5 d.A - d.A * pderiv 5 d.B = -(S * polyAt q 4 * polyAt q 6) ∧
      d.B * pderiv 6 d.A - d.A * pderiv 6 d.B = S * polyAt q 4 * polyAt q 5 ∧
      pderivFrac 4 (pderivFrac 5 (toRat d.delta0 /
        (toRat (polyAt q 4) * toRat (polyAt q 5) * toRat (polyAt q 6)))) = 0 := by
  obtain ⟨Q4, S, hQ4_ne, hQ4_vars, hS_ne, hS_vars, hQ45_rp, hW4_eq, hW5_eq, hW6_eq, hH_d45, hH_d46⟩ :=
    exists_Q4_S_H_of_isLowerRank3 d hirr hvars hr3
  let W4 := d.B * pderiv 4 d.A - d.A * pderiv 4 d.B
  let W5 := d.B * pderiv 5 d.A - d.A * pderiv 5 d.B
  let Q5 : MvPolynomial (Fin 8) K := rename (Equiv.swap 4 5) Q4
  let Q6 : MvPolynomial (Fin 8) K := rename (Equiv.swap 4 6) Q4
  let H : RatF (Fin 8) K := toRat d.delta0 / (toRat S * toRat Q4 * toRat Q5 * toRat Q6)
  have hQ5_ne : Q5 ≠ 0 := fun h0 ↦ hQ4_ne (rename_injective _ (Equiv.swap (4 : Fin 8) 5).injective (h0.trans (map_zero _).symm))
  have hQ6_ne : Q6 ≠ 0 := fun h0 ↦ hQ4_ne (rename_injective _ (Equiv.swap (4 : Fin 8) 6).injective (h0.trans (map_zero _).symm))
  have hdeg0_Q5 : Q5.degreeOf 0 = Q4.degreeOf 0 := by
    have := degreeOf_rename_of_injective (p := Q4) (Equiv.swap (4 : Fin 8) 5).injective 0
    simpa [Q5, Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 8) ≠ 4 by decide) (show (0 : Fin 8) ≠ 5 by decide)] using this
  have hdeg0_Q6 : Q6.degreeOf 0 = Q4.degreeOf 0 := by
    have := degreeOf_rename_of_injective (p := Q4) (Equiv.swap (4 : Fin 8) 6).injective 0
    simpa [Q6, Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 8) ≠ 4 by decide) (show (0 : Fin 8) ≠ 6 by decide)] using this
  have hdeg0_sum : S.degreeOf 0 + 2 * Q4.degreeOf 0 ≤ 2 := by
    have h1 := wronskian_even_deg_le_two d 4 0
    rw [hW4_eq, degreeOf_mul_eq_add (mul_ne_zero hS_ne hQ5_ne) hQ6_ne 0,
      degreeOf_mul_eq_add hS_ne hQ5_ne 0, hdeg0_Q5, hdeg0_Q6] at h1
    omega
  have hQ4_deg0 : Q4.degreeOf 0 = 0 :=
    Q4_deg0_eq_zero_of_isLowerRank3 d hirr hvars hQ4_vars hS_ne hQ45_rp hdeg0_sum hH_d45 hH_d46
  have hQ4_v4 : Q4.vars ⊆ {4} := fun v hv ↦ by
    have hv0 := hQ4_vars hv
    have hne0 : v ≠ 0 := fun h ↦ (mem_vars_iff_degreeOf_ne_zero.mp (h ▸ hv)) hQ4_deg0
    simp at hv0 ⊢; exact hv0.resolve_left hne0
  obtain ⟨q, hQ4_poly, hq_deg⟩ := exists_polyAt_of_vars_subset_singleton hQ4_v4
  have hq_ne : q ≠ 0 := (polyAt_ne_zero_iff q 4).mp (hQ4_poly ▸ hQ4_ne)
  have hQ5_poly : Q5 = polyAt q 5 := by
    simp only [Q5, hQ4_poly, polyAt]
    clear hQ4_poly hq_deg hq_ne
    induction q using Polynomial.induction_on' with
    | add p r hp hr => simp only [map_add] at hp hr ⊢; rw [hp, hr]
    | monomial n a => simp [Polynomial.aeval_monomial]
  have hQ6_poly : Q6 = polyAt q 6 := by
    simp only [Q6, hQ4_poly, polyAt]
    clear hQ4_poly hq_deg hq_ne hQ5_poly
    induction q using Polynomial.induction_on' with
    | add p r hp hr => simp only [map_add] at hp hr ⊢; rw [hp, hr]
    | monomial n a => simp [Polynomial.aeval_monomial]
  have hq_deg2 : q.natDegree ≤ 2 := by
    rw [hq_deg]
    have h1 := wronskian_even_deg_le_two d 5 4
    rw [hW5_eq, degreeOf_neg, degreeOf_mul_eq_add (mul_ne_zero hS_ne hQ4_ne) hQ6_ne 4,
      degreeOf_mul_eq_add hS_ne hQ4_ne 4] at h1
    omega
  -- Finally `∂₄ ∂₅ (delta0 / (q₄ q₅ q₆)) = 0` (since `S` is free of `X 4, X 5`)!
  have hH_d45' : pderivFrac 4 (pderivFrac 5 (toRat d.delta0 /
      (toRat (polyAt q 4) * toRat (polyAt q 5) * toRat (polyAt q 6)))) = 0 := by
    have hS4 : pderivFrac 4 (toRat S) = 0 := by
      rw [pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars (fun hm ↦ absurd (mem_singleton.mp (hS_vars hm)) (by decide)), toRat_zero]
    have hS5 : pderivFrac 5 (toRat S) = 0 := by
      rw [pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars (fun hm ↦ absurd (mem_singleton.mp (hS_vars hm)) (by decide)), toRat_zero]
    have hH_eq : toRat S * H = toRat d.delta0 / (toRat (polyAt q 4) * toRat (polyAt q 5) * toRat (polyAt q 6)) := by
      simp only [H, hQ4_poly, hQ5_poly, hQ6_poly]
      have hS' := toRat_ne_zero_iff.mpr hS_ne
      field_simp [hS']
    rw [← hH_eq, pderivFrac_mul, hS5, zero_mul, zero_add, pderivFrac_mul, hS4, zero_mul, zero_add, hH_d45, mul_zero]
  exact ⟨q, S, hq_ne, hq_deg2, hS_ne, hS_vars,
    hQ5_poly ▸ hQ6_poly ▸ hW4_eq, hQ4_poly ▸ hQ6_poly ▸ hW5_eq, hQ4_poly ▸ hQ5_poly ▸ hW6_eq, hH_d45'⟩

/-! ## 3. Alternating normal forms `(A1), (A2), (A3)` for `q = 1` and `q = X` -/

/-- Pure coefficient extraction: a multi-affine polynomial `F` on `evenSlots` killed by
`∂₄ + ∂₅` and `∂₅ + ∂₆` has the exact form `(a₁ X₀ + a₀) + (b₁ X₀ + b₀) (X₄ - X₅ + X₆)`. -/
theorem multiaffine_ker_add_derivs {F : MvPolynomial (Fin 8) K}
    (hMA : PolyMA F) (hvars : F.vars ⊆ evenSlots)
    (h45 : pderiv 4 F + pderiv 5 F = 0) (h56 : pderiv 5 F + pderiv 6 F = 0) :
    ∃ a₁ a₀ b₁ b₀ : K,
      F = (C a₁ * X 0 + C a₀) + (C b₁ * X 0 + C b₀) * (X 4 - X 5 + X 6) := by
  let e0 : Fin 8 →₀ ℕ := Finsupp.single 0 1
  let e4 : Fin 8 →₀ ℕ := Finsupp.single 4 1
  let e5 : Fin 8 →₀ ℕ := Finsupp.single 5 1
  let e6 : Fin 8 →₀ ℕ := Finsupp.single 6 1
  let a0 := F.coeff 0
  let a1 := F.coeff e0
  let b0 := F.coeff e4
  let b1 := F.coeff (e0 + e4)
  refine ⟨a1, a0, b1, b0, ?_⟩
  have hdeg0 : ∀ m : Fin 8 →₀ ℕ, (∃ v : Fin 8, 1 < m v) → F.coeff m = 0 := fun m ⟨v, hv⟩ ↦ by
    by_contra hne
    have hle : m v ≤ F.degreeOf v := degreeOf_eq_sup v F ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v) (mem_support_iff.mpr hne)
    have := hMA v; omega
  have hodd0 : ∀ m : Fin 8 →₀ ℕ, (∃ v : Fin 8, v ∉ evenSlots ∧ m v ≠ 0) → F.coeff m = 0 := fun m ⟨v, hv, hmv⟩ ↦ by
    by_contra hne
    exact hv (hvars ((mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hmv⟩))
  have hc45 : ∀ m : Fin 8 →₀ ℕ, F.coeff (m + e4) * ((m 4 : K) + 1) + F.coeff (m + e5) * ((m 5 : K) + 1) = 0 := fun m ↦ by
    have h := congrArg (fun p : MvPolynomial (Fin 8) K ↦ p.coeff m) h45
    simpa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_pderiv, e4, e5] using h
  have hc56 : ∀ m : Fin 8 →₀ ℕ, F.coeff (m + e5) * ((m 5 : K) + 1) + F.coeff (m + e6) * ((m 6 : K) + 1) = 0 := fun m ↦ by
    have h := congrArg (fun p : MvPolynomial (Fin 8) K ↦ p.coeff m) h56
    simpa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_pderiv, e5, e6] using h
  have hpair : ∀ (k : ℕ), k ≤ 1 →
      let m0 : Fin 8 →₀ ℕ := Finsupp.single 0 k
      F.coeff (m0 + e5) = -F.coeff (m0 + e4) ∧
      F.coeff (m0 + e6) = F.coeff (m0 + e4) ∧
      F.coeff (m0 + e4 + e5) = 0 ∧
      F.coeff (m0 + e5 + e6) = 0 ∧
      F.coeff (m0 + e4 + e6) = 0 ∧
      F.coeff (m0 + e4 + e5 + e6) = 0 := by
    intro k _ m0
    have hm0_4 : m0 4 = 0 := by simp [m0]
    have hm0_5 : m0 5 = 0 := by simp [m0]
    have hm0_6 : m0 6 = 0 := by simp [m0]
    have h5 : F.coeff (m0 + e5) = -F.coeff (m0 + e4) := by
      have h := hc45 m0; simp only [hm0_4, hm0_5, Nat.cast_zero, zero_add, mul_one] at h; linear_combination h
    have h6 : F.coeff (m0 + e6) = F.coeff (m0 + e4) := by
      have h := hc56 m0; simp only [hm0_5, hm0_6, Nat.cast_zero, zero_add, mul_one] at h; linear_combination h - h5
    have h45_0 : F.coeff (m0 + e4 + e5) = 0 := by
      have h := hc45 (m0 + e5)
      have h55 : F.coeff (m0 + e5 + e5) = 0 := hdeg0 _ ⟨5, by simp [m0, e5]⟩
      rw [h55, zero_mul, add_zero] at h
      have h4' : (m0 + e5) 4 = 0 := by simp [m0, e5]
      rw [h4', Nat.cast_zero, zero_add, mul_one, show m0 + e5 + e4 = m0 + e4 + e5 by abel] at h
      exact h
    have h56_0 : F.coeff (m0 + e5 + e6) = 0 := by
      have h := hc56 (m0 + e6)
      have h66 : F.coeff (m0 + e6 + e6) = 0 := hdeg0 _ ⟨6, by simp [m0, e6]⟩
      rw [h66, zero_mul, add_zero] at h
      have h5' : (m0 + e6) 5 = 0 := by simp [m0, e6]
      rw [h5', Nat.cast_zero, zero_add, mul_one, show m0 + e6 + e5 = m0 + e5 + e6 by abel] at h
      exact h
    have h46_0 : F.coeff (m0 + e4 + e6) = 0 := by
      have h := hc45 (m0 + e6)
      have h4' : (m0 + e6) 4 = 0 := by simp [m0, e6]
      have h5' : (m0 + e6) 5 = 0 := by simp [m0, e6]
      rw [h4', h5', Nat.cast_zero, zero_add, mul_one, mul_one,
        show m0 + e6 + e4 = m0 + e4 + e6 by abel,
        show m0 + e6 + e5 = m0 + e5 + e6 by abel, h56_0, add_zero] at h
      exact h
    have h456_0 : F.coeff (m0 + e4 + e5 + e6) = 0 := by
      have h := hc45 (m0 + e5 + e6)
      have h55 : F.coeff (m0 + e5 + e6 + e5) = 0 := hdeg0 _ ⟨5, by simp [m0, e5, e6]⟩
      rw [h55, zero_mul, add_zero] at h
      have h4' : (m0 + e5 + e6) 4 = 0 := by simp [m0, e5, e6]
      rw [h4', Nat.cast_zero, zero_add, mul_one, show m0 + e5 + e6 + e4 = m0 + e4 + e5 + e6 by abel] at h
      exact h
    exact ⟨h5, h6, h45_0, h56_0, h46_0, h456_0⟩
  have hRHS : ((C a1 * X 0 + C a0) + (C b1 * X 0 + C b0) * (X 4 - X 5 + X 6) : MvPolynomial (Fin 8) K) =
      monomial 0 a0 + monomial e0 a1 + monomial e4 b0 - monomial e5 b0 + monomial e6 b0 +
      monomial (e0 + e4) b1 - monomial (e0 + e5) b1 + monomial (e0 + e6) b1 := by
    have hm1 : ∀ (c : K) (s : Fin 8), C c * X s = monomial (Finsupp.single s 1) c := fun c s ↦ by
      rw [monomial_eq, Finsupp.prod_single_index (by simp), pow_one]
    have hm2 : ∀ (c : K) (s t : Fin 8), C c * X s * X t = monomial (Finsupp.single s 1 + Finsupp.single t 1) c := fun c s t ↦ by
      rw [hm1, show (X t : MvPolynomial (Fin 8) K) = monomial (Finsupp.single t 1) 1 from rfl, MvPolynomial.monomial_mul_monomial, mul_one]
    simp only [e0, e4, e5, e6, mul_add, mul_sub, add_mul, ← hm1, ← hm2, monomial_zero']
    ring
  rw [hRHS]
  ext m
  by_cases hgt : ∃ v : Fin 8, 1 < m v
  · rw [hdeg0 m hgt]
    have hne : ∀ s : Fin 8 →₀ ℕ, (∀ v, s v ≤ 1) → s ≠ m := fun s hs hsm ↦ by
      obtain ⟨v, hv⟩ := hgt; have := hs v; rw [hsm] at this; omega
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sub, coeff_monomial,
      ite_eq_right (hne 0 (by intro v; simp)),
      ite_eq_right (hne e0 (by intro v; simp [e0, Finsupp.single_apply]; split_ifs <;> omega)),
      ite_eq_right (hne e4 (by intro v; simp [e4, Finsupp.single_apply]; split_ifs <;> omega)),
      ite_eq_right (hne e5 (by intro v; simp [e5, Finsupp.single_apply]; split_ifs <;> omega)),
      ite_eq_right (hne e6 (by intro v; simp [e6, Finsupp.single_apply]; split_ifs <;> omega)),
      ite_eq_right (hne (e0 + e4) (by intro v; fin_cases v <;> simp [e0, e4])),
      ite_eq_right (hne (e0 + e5) (by intro v; fin_cases v <;> simp [e0, e5])),
      ite_eq_right (hne (e0 + e6) (by intro v; fin_cases v <;> simp [e0, e6])),
      add_zero, sub_zero]
  · push Not at hgt
    by_cases hodd : ∃ v : Fin 8, v ∉ evenSlots ∧ m v ≠ 0
    · rw [hodd0 m hodd]
      have hne : ∀ s : Fin 8 →₀ ℕ, (∀ v, v ∉ evenSlots → s v = 0) → s ≠ m := fun s hs hsm ↦ by
        obtain ⟨v, hv, hmv⟩ := hodd; exact hmv (hsm ▸ hs v hv)
      have hev_s : ∀ s : Fin 8, s ∈ evenSlots → ∀ v : Fin 8, v ∉ evenSlots → (Finsupp.single s 1 : Fin 8 →₀ ℕ) v = 0 := by
        intro s hs v hv; exact Finsupp.single_eq_of_ne (fun h ↦ hv (h ▸ hs))
      have hev_sum : ∀ s t : Fin 8, s ∈ evenSlots → t ∈ evenSlots →
          ∀ v : Fin 8, v ∉ evenSlots → (Finsupp.single s 1 + Finsupp.single t 1 : Fin 8 →₀ ℕ) v = 0 := by
        intro s t hs ht v hv; rw [Finsupp.add_apply, hev_s s hs v hv, hev_s t ht v hv]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sub, coeff_monomial,
        ite_eq_right (hne 0 (by intro v _; simp)),
        ite_eq_right (hne e0 (hev_s 0 (by decide))),
        ite_eq_right (hne e4 (hev_s 4 (by decide))),
        ite_eq_right (hne e5 (hev_s 5 (by decide))),
        ite_eq_right (hne e6 (hev_s 6 (by decide))),
        ite_eq_right (hne (e0 + e4) (hev_sum 0 4 (by decide) (by decide))),
        ite_eq_right (hne (e0 + e5) (hev_sum 0 5 (by decide) (by decide))),
        ite_eq_right (hne (e0 + e6) (hev_sum 0 6 (by decide) (by decide))),
        add_zero, sub_zero]
    · push Not at hodd
      have h0 : m 0 = 0 ∨ m 0 = 1 := by have := hgt 0; omega
      have h4 : m 4 = 0 ∨ m 4 = 1 := by have := hgt 4; omega
      have h5 : m 5 = 0 ∨ m 5 = 1 := by have := hgt 5; omega
      have h6 : m 6 = 0 ∨ m 6 = 1 := by have := hgt 6; omega
      have h1 : m 1 = 0 := hodd 1 (by decide)
      have h2 : m 2 = 0 := hodd 2 (by decide)
      have h3 : m 3 = 0 := hodd 3 (by decide)
      have h7 : m 7 = 0 := hodd 7 (by decide)
      have hm_eq : m = Finsupp.single 0 (m 0) + Finsupp.single 4 (m 4) +
          Finsupp.single 5 (m 5) + Finsupp.single 6 (m 6) := by
        ext v; fin_cases v <;> simp [h1, h2, h3, h7]
      have hp0 := hpair 0 (by omega)
      have hp1 := hpair 1 (by omega)
      simp only [Finsupp.single_zero, zero_add] at hp0
      have hne_fin : ∀ (a b : Fin 8 →₀ ℕ), (∃ i : Fin 8, a i ≠ b i) → a ≠ b := fun a b ⟨i, hi⟩ h ↦ hi (h ▸ rfl)
      have hc_eq : ∀ (a b : Fin 8 →₀ ℕ), a = b ↔ (a 0 = b 0 ∧ a 4 = b 4 ∧ a 5 = b 5 ∧ a 6 = b 6) ∧
          (∀ v : Fin 8, v ∉ evenSlots → a v = b v) := fun a b ↦ by
        constructor
        · intro h; subst h; simp
        · rintro ⟨⟨h0', h4', h5', h6'⟩, ho⟩; ext v; fin_cases v <;> first | exact h0' | exact h4' | exact h5' | exact h6' | exact ho _ (by decide)
      rcases h0 with h0 | h0 <;> rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6 <;>
        (rw [hm_eq, h0, h4, h5, h6]; try simp only [Finsupp.single_zero, add_zero, zero_add];
         simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sub, coeff_monomial];
         simp only [a0, a1, b0, b1, e0, e4, e5, e6, hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1,
           hp0.2.2.2.2.1, hp0.2.2.2.2.2, hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2.1,
           hp1.2.2.2.2.1, hp1.2.2.2.2.2];
         simp only [hc_eq, Finsupp.add_apply, Finsupp.zero_apply, Finsupp.single_apply,
           show (0 : Fin 8) ≠ 4 by decide, show (0 : Fin 8) ≠ 5 by decide, show (0 : Fin 8) ≠ 6 by decide,
           show (4 : Fin 8) ≠ 0 by decide, show (4 : Fin 8) ≠ 5 by decide, show (4 : Fin 8) ≠ 6 by decide,
           show (5 : Fin 8) ≠ 0 by decide, show (5 : Fin 8) ≠ 4 by decide, show (5 : Fin 8) ≠ 6 by decide,
           show (6 : Fin 8) ≠ 0 by decide, show (6 : Fin 8) ≠ 4 by decide, show (6 : Fin 8) ≠ 5 by decide,
           ↓reduceIte, add_zero, zero_add];
         simp only [Nat.zero_ne_one, Nat.one_ne_zero, and_false, false_and, and_true, ↓reduceIte];
         ring)

/-- Over a field, `totalDegree (p * q) = totalDegree p + totalDegree q` for nonzero `p, q`! -/
theorem totalDegree_mul_eq_add {σ : Type*} [DecidableEq σ] {p q : MvPolynomial σ K}
    (hp : p ≠ 0) (hq : q ≠ 0) : (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  -- Evaluate `X v ↦ C (X v) * Polynomial.X` into `Polynomial (MvPolynomial σ K)`!
  let φ : MvPolynomial σ K →ₐ[K] Polynomial (MvPolynomial σ K) :=
    MvPolynomial.aeval (fun v ↦ Polynomial.C (X v) * Polynomial.X)
  have hφ_mon : ∀ (m : σ →₀ ℕ) (a : K),
      φ (monomial m a) = Polynomial.C (monomial m a) * Polynomial.X ^ (m.sum fun _ e ↦ e) := by
    intro m a
    simp only [φ, aeval_monomial, Finsupp.prod]
    have hprod : ∀ S : Finset σ,
        ∏ v ∈ S, (Polynomial.C (X v : MvPolynomial σ K) * Polynomial.X) ^ m v =
        Polynomial.C (∏ v ∈ S, (X v : MvPolynomial σ K) ^ m v) * Polynomial.X ^ (∑ v ∈ S, m v) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert x t hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx, ih,
          mul_pow, ← map_pow, map_mul, pow_add]
        ring
    have hC : algebraMap K (Polynomial (MvPolynomial σ K)) a = Polynomial.C (MvPolynomial.C a) := rfl
    rw [hprod m.support, hC, ← mul_assoc, ← map_mul, monomial_eq, Finsupp.prod, Finsupp.sum]
  have hφ_coeff : ∀ (r : MvPolynomial σ K) (n : ℕ),
      (φ r).coeff n = ∑ m ∈ r.support.filter (fun m ↦ m.sum (fun _ e ↦ e) = n), monomial m (r.coeff m) := by
    intro r n
    conv_lhs => rw [as_sum r, map_sum]
    rw [Polynomial.finsetSum_coeff, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hφ_mon m (r.coeff m), Polynomial.coeff_C_mul_X_pow]
    by_cases h : m.sum (fun _ e ↦ e) = n
    · simp [h]
    · simp [h, Ne.symm h]
  have hφ_deg : ∀ r : MvPolynomial σ K, r ≠ 0 → (φ r).natDegree = r.totalDegree := by
    intro r hr
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
      rw [hφ_coeff]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have h1 := (Finset.mem_filter.mp hm)
      have hle : m.sum (fun _ e ↦ e) ≤ r.totalDegree :=
        Finset.le_sup (f := fun n : σ →₀ ℕ ↦ n.sum fun _ e ↦ e) h1.1
      omega
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hφ_coeff]
      have hne := MvPolynomial.support_nonempty.mpr hr
      obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_max_image r.support (fun m : σ →₀ ℕ ↦ m.sum fun _ e ↦ e) hne
      have hm0_deg : m₀.sum (fun _ e ↦ e) = r.totalDegree :=
        le_antisymm (Finset.le_sup (f := fun n : σ →₀ ℕ ↦ n.sum fun _ e ↦ e) hm₀) (Finset.sup_le hmax)
      intro h0
      have hc0 := congrArg (fun R : MvPolynomial σ K ↦ R.coeff m₀) h0
      rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero] at hc0
      rw [Finset.sum_eq_single m₀] at hc0
      · rw [coeff_monomial, ite_eq_left rfl] at hc0
        exact (mem_support_iff.mp hm₀) hc0
      · intro m _ hmm0; rw [coeff_monomial, ite_eq_right hmm0]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨hm₀, hm0_deg⟩) h
  have hφ_ne : ∀ r : MvPolynomial σ K, r ≠ 0 → φ r ≠ 0 := fun r hr h0 ↦ by
    have h1 := hφ_coeff r r.totalDegree
    rw [h0, Polynomial.coeff_zero] at h1
    have hne := MvPolynomial.support_nonempty.mpr hr
    obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_max_image r.support (fun m : σ →₀ ℕ ↦ m.sum fun _ e ↦ e) hne
    have hm0_deg : m₀.sum (fun _ e ↦ e) = r.totalDegree :=
      le_antisymm (Finset.le_sup (f := fun n : σ →₀ ℕ ↦ n.sum fun _ e ↦ e) hm₀) (Finset.sup_le hmax)
    have hc0 := congrArg (fun R : MvPolynomial σ K ↦ R.coeff m₀) h1.symm
    rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finset.sum_eq_single m₀
      (fun m _ hmm0 ↦ by rw [coeff_monomial, ite_eq_right hmm0])
      (fun h ↦ absurd (Finset.mem_filter.mpr ⟨hm₀, hm0_deg⟩) h),
      coeff_monomial, ite_eq_left rfl] at hc0
    exact (mem_support_iff.mp hm₀) hc0
  rw [← hφ_deg (p * q) (mul_ne_zero hp hq), map_mul,
    Polynomial.natDegree_mul (hφ_ne p hp) (hφ_ne q hq), hφ_deg p hp, hφ_deg q hq]

/-- **Step 2B (`altNormalForm_of_quad_one`)**: if `q = 1` in `exists_quad_of_isLowerRank3`, then
after a `GL₂` pencil change `g`, `(d.gl2Change g)` is EITHER `(A1)` (`A = (a₁ X₀ + a₀) + (c₁ X₀ + c₀) * λ * (X₄ - X₅ + X₆), B = c₁ X₀ + c₀`)
OR `(A2)` (`A = (a₁ X₀ + a₀) * (X₄ - X₅ + X₆ + t), B = c₁ X₀ + c₀`)! -/
theorem altNormalForm_of_quad_one [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hvars : P.vars = Finset.univ)
    (hW45 : d.B * pderiv 4 d.A - d.A * pderiv 4 d.B = -(d.B * pderiv 5 d.A - d.A * pderiv 5 d.B))
    (hW56 : d.B * pderiv 5 d.A - d.A * pderiv 5 d.B = -(d.B * pderiv 6 d.A - d.A * pderiv 6 d.B))
    (hH45 : pderivFrac 4 (pderivFrac 5 (toRat d.delta0)) = 0) :
    ∃ g : K × K × K × K, gdet g ≠ 0 ∧
      ((∃ (a₁ a₀ c₁ c₀ lam : K), a₁ * c₀ - a₀ * c₁ ≠ 0 ∧ lam ≠ 0 ∧
          (d.gl2Change g).A = (C a₁ * X 0 + C a₀) + C lam * (C c₁ * X 0 + C c₀) * (X 4 - X 5 + X 6) ∧
          (d.gl2Change g).B = C c₁ * X 0 + C c₀) ∨
       (∃ (a₁ a₀ c₁ c₀ t : K), a₁ * c₀ - a₀ * c₁ ≠ 0 ∧
          (d.gl2Change g).A = (C a₁ * X 0 + C a₀) * (X 4 - X 5 + X 6 + C t) ∧
          (d.gl2Change g).B = C c₁ * X 0 + C c₀)) := by
  have hkill_sum : ∀ (i j : Fin 8),
      d.B * pderiv i d.A - d.A * pderiv i d.B = -(d.B * pderiv j d.A - d.A * pderiv j d.B) →
      pderiv i d.A + pderiv j d.A = 0 ∧ pderiv i d.B + pderiv j d.B = 0 := by
    intro i j hW
    have heq : d.B * (pderiv i d.A + pderiv j d.A) = d.A * (pderiv i d.B + pderiv j d.B) := by
      linear_combination hW
    have hA_dvd : d.A ∣ pderiv i d.A + pderiv j d.A :=
      (d.isRelPrime_A_B hirr hvars).dvd_of_dvd_mul_left ⟨pderiv i d.B + pderiv j d.B, by rw [mul_comm, ← heq, mul_comm]⟩
    have htd_lt : ∀ (Q : MvPolynomial (Fin 8) K), pderiv i Q + pderiv j Q ≠ 0 →
        (pderiv i Q + pderiv j Q).totalDegree < Q.totalDegree := by
      intro Q hnz
      obtain ⟨m, hm, hm_eq⟩ : ∃ m ∈ (pderiv i Q + pderiv j Q).support,
          m.sum (fun _ e ↦ e) = (pderiv i Q + pderiv j Q).totalDegree := by
        have hne : (pderiv i Q + pderiv j Q).support.Nonempty := MvPolynomial.support_nonempty.mpr hnz
        obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ (fun m : Fin 8 →₀ ℕ ↦ m.sum fun _ e ↦ e) hne
        exact ⟨m, hm, le_antisymm (Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n.sum fun _ e ↦ e) hm)
          (Finset.sup_le hmax)⟩
      rw [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_pderiv, coeff_pderiv] at hm
      have h1 : Q.coeff (m + Finsupp.single i 1) ≠ 0 ∨ Q.coeff (m + Finsupp.single j 1) ≠ 0 := by
        by_contra h; push Not at h; exact hm (by simp [h.1, h.2])
      rcases h1 with h1 | h1
      · have hle := Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n.sum fun _ e ↦ e) (mem_support_iff.mpr h1)
        have hsum : (m + Finsupp.single i 1).sum (fun _ e ↦ e) = m.sum (fun _ e ↦ e) + 1 := by
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
        change (m + Finsupp.single i 1).sum (fun _ e ↦ e) ≤ Q.totalDegree at hle
        omega
      · have hle := Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n.sum fun _ e ↦ e) (mem_support_iff.mpr h1)
        have hsum : (m + Finsupp.single j 1).sum (fun _ e ↦ e) = m.sum (fun _ e ↦ e) + 1 := by
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
        change (m + Finsupp.single j 1).sum (fun _ e ↦ e) ≤ Q.totalDegree at hle
        omega
    have hA0 : pderiv i d.A + pderiv j d.A = 0 := by
      by_contra hnz
      obtain ⟨q, hq⟩ := hA_dvd
      have hq0 : q ≠ 0 := fun h ↦ hnz (by rw [hq, h, mul_zero])
      have hlt := htd_lt d.A hnz
      rw [hq, totalDegree_mul_eq_add (d.A_ne_zero hirr hvars) hq0] at hlt
      omega
    have hB0 : pderiv i d.B + pderiv j d.B = 0 := by
      rw [hA0, mul_zero] at heq
      exact (mul_eq_zero.mp heq.symm).resolve_left (d.A_ne_zero hirr hvars)
    exact ⟨hA0, hB0⟩
  obtain ⟨hA45, hB45⟩ := hkill_sum 4 5 hW45
  obtain ⟨hA56, hB56⟩ := hkill_sum 5 6 hW56
  obtain ⟨α₁, α₀, β₁, β₀, hA_eq⟩ := multiaffine_ker_add_derivs d.hA_MA d.hA_vars hA45 hA56
  obtain ⟨γ₁, γ₀, δ₁, δ₀, hB_eq⟩ := multiaffine_ker_add_derivs d.hB_MA d.hB_vars hB45 hB56
  have hdelta0_eq : d.delta0 =
      C (γ₀ * α₁ - α₀ * γ₁) +
      C (γ₀ * β₁ + δ₀ * α₁ - α₀ * δ₁ - β₀ * γ₁) * (X 4 - X 5 + X 6) +
      C (δ₀ * β₁ - β₀ * δ₁) * (X 4 - X 5 + X 6) ^ 2 := by
    rw [d.delta0_eq_wronskian0, hA_eq, hB_eq]
    have hdA : pderiv 0 ((C α₁ * X 0 + C α₀) + (C β₁ * X 0 + C β₀) * (X 4 - X 5 + X 6) : MvPolynomial (Fin 8) K) =
        C α₁ + C β₁ * (X 4 - X 5 + X 6) := by
      simp [Derivation.leibniz, pderiv_X]; ring
    have hdB : pderiv 0 ((C γ₁ * X 0 + C γ₀) + (C δ₁ * X 0 + C δ₀) * (X 4 - X 5 + X 6) : MvPolynomial (Fin 8) K) =
        C γ₁ + C δ₁ * (X 4 - X 5 + X 6) := by
      simp [Derivation.leibniz, pderiv_X]; ring
    rw [hdA, hdB]; simp only [map_sub, map_add, map_mul]; ring
  have hβδ_det : δ₀ * β₁ - β₀ * δ₁ = 0 := by
    rw [hdelta0_eq, pderivFrac_toRat, pderivFrac_toRat] at hH45
    have hp : pderiv 4 (pderiv 5 (C (γ₀ * α₁ - α₀ * γ₁) +
        C (γ₀ * β₁ + δ₀ * α₁ - α₀ * δ₁ - β₀ * γ₁) * (X 4 - X 5 + X 6) +
        C (δ₀ * β₁ - β₀ * δ₁) * (X 4 - X 5 + X 6) ^ 2 : MvPolynomial (Fin 8) K)) =
        C (-2 * (δ₀ * β₁ - β₀ * δ₁)) := by
      simp [sq, Derivation.leibniz, pderiv_X, map_mul, map_neg, map_ofNat]
      ring
    rw [hp] at hH45
    have hpol : C (-2 * (δ₀ * β₁ - β₀ * δ₁)) = (0 : MvPolynomial (Fin 8) K) :=
      toRat_injective (by rw [toRat_zero]; exact hH45)
    have hval := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hpol
    simpa using hval
  -- Since `β = (β₁, β₀)` and `δ = (δ₁, δ₀)` are proportional (not both zero, else `W₄ = 0`!),
  -- pick `g` with `gdet g ≠ 0` killing the `(X 4 - X 5 + X 6)` term of `B' = g₂₁ A + g₂₂ B`!
  have hβδ_ne : (β₁ ≠ 0 ∨ β₀ ≠ 0) ∨ (δ₁ ≠ 0 ∨ δ₀ ≠ 0) := by
    by_contra h; push Not at h
    apply d.wronskian_even_ne_zero hirr hvars (by decide : (4 : Fin 8) ∈ evenSlots)
    rw [hA_eq, hB_eq, h.1.1, h.1.2, h.2.1, h.2.2]
    simp [Derivation.leibniz, pderiv_X]
  -- Construct `g : K × K × K × K` with `gdet g ≠ 0` such that `(d.gl2Change g).B` has zero `u`-part!
  have hg_ex : ∃ g : K × K × K × K, gdet g ≠ 0 ∧
      g.2.2.1 * β₁ + g.2.2.2 * δ₁ = 0 ∧ g.2.2.1 * β₀ + g.2.2.2 * δ₀ = 0 := by
    rcases hβδ_ne with (h1 | h0) | (h1 | h0)
    · refine ⟨(1, 0, -δ₁, β₁), by simp [gdet, h1], by ring, by linear_combination hβδ_det⟩
    · refine ⟨(1, 0, -δ₀, β₀), by simp [gdet, h0], by linear_combination -hβδ_det, by ring⟩
    · refine ⟨(0, 1, δ₁, -β₁), by simp [gdet, h1], by ring, by linear_combination -hβδ_det⟩
    · refine ⟨(0, 1, δ₀, -β₀), by simp [gdet, h0], by linear_combination hβδ_det, by ring⟩
  obtain ⟨g, hg, hB1_0, hB0_0⟩ := hg_ex
  let A' := (d.gl2Change g).A
  let B' := (d.gl2Change g).B
  let p₁ := g.1 * α₁ + g.2.1 * γ₁
  let p₀ := g.1 * α₀ + g.2.1 * γ₀
  let q₁ := g.1 * β₁ + g.2.1 * δ₁
  let q₀ := g.1 * β₀ + g.2.1 * δ₀
  let c₁ := g.2.2.1 * α₁ + g.2.2.2 * γ₁
  let c₀ := g.2.2.1 * α₀ + g.2.2.2 * γ₀
  have hA'_eq : A' = (C p₁ * X 0 + C p₀) + (C q₁ * X 0 + C q₀) * (X 4 - X 5 + X 6) := by
    simp only [A', ParityPencilData.gl2Change, hA_eq, hB_eq, p₁, p₀, q₁, q₀, map_add, map_mul]; ring
  have hB'_eq : B' = C c₁ * X 0 + C c₀ := by
    have h1 : B' = (C c₁ * X 0 + C c₀) + (C (g.2.2.1 * β₁ + g.2.2.2 * δ₁) * X 0 +
        C (g.2.2.1 * β₀ + g.2.2.2 * δ₀)) * (X 4 - X 5 + X 6) := by
      simp only [B', ParityPencilData.gl2Change, hA_eq, hB_eq, c₁, c₀, map_add, map_mul]; ring
    rw [h1, hB1_0, hB0_0]; simp
  -- Notice `W₄(A', B') = gdet g * W₄(A, B) ≠ 0`, and `W₀(A', B') = gdet g * W₀(A, B) ≠ 0`!
  have hW4'_ne : B' * pderiv 4 A' - A' * pderiv 4 B' ≠ 0 := by
    have h : B' * pderiv 4 A' - A' * pderiv 4 B' = C (gdet g) * (d.B * pderiv 4 d.A - d.A * pderiv 4 d.B) := by
      simp only [A', B', ParityPencilData.gl2Change, gdet, map_add, map_sub, map_mul,
        Derivation.leibniz, smul_eq_mul, pderiv_C]; ring
    rw [h]; exact mul_ne_zero (C_ne_zero.mpr hg) (d.wronskian_even_ne_zero hirr hvars (by decide))
  have hW0'_ne : B' * pderiv 0 A' - A' * pderiv 0 B' ≠ 0 := by
    have h : B' * pderiv 0 A' - A' * pderiv 0 B' = C (gdet g) * (d.B * pderiv 0 d.A - d.A * pderiv 0 d.B) := by
      simp only [A', B', ParityPencilData.gl2Change, gdet, map_add, map_sub, map_mul,
        Derivation.leibniz, smul_eq_mul, pderiv_C]; ring
    rw [h]; exact mul_ne_zero (C_ne_zero.mpr hg) (d.wronskian_even_ne_zero hirr hvars (by decide))
  have hq_ne : q₁ ≠ 0 ∨ q₀ ≠ 0 := by
    by_contra h; push Not at h; apply hW4'_ne
    rw [hA'_eq, hB'_eq, h.1, h.2]; simp [Derivation.leibniz, pderiv_X]
  have hc_ne : c₁ ≠ 0 ∨ c₀ ≠ 0 := by
    by_contra h; push Not at h; apply hW4'_ne
    rw [hB'_eq, h.1, h.2]; simp
  -- Split on whether `(q₁, q₀)` and `(c₁, c₀)` are proportional (`q₁ * c₀ - q₀ * c₁ = 0`)!
  by_cases hdet_qc : q₁ * c₀ - q₀ * c₁ = 0
  · -- **(A1)!** `(q₁, q₀) = lam * (c₁, c₀)` with `lam ≠ 0`, and `p₁ * c₀ - p₀ * c₁ ≠ 0` (else `W₀' = 0`)!
    have hlam_ex : ∃ lam : K, lam ≠ 0 ∧ q₁ = lam * c₁ ∧ q₀ = lam * c₀ := by
      rcases hc_ne with hc1 | hc0
      · refine ⟨q₁ / c₁, ?_, by field_simp [hc1], by field_simp [hc1]; linear_combination -hdet_qc⟩
        intro h0; have hq1 : q₁ = 0 := (div_eq_zero_iff.mp h0).resolve_right hc1
        have hq0 : q₀ = 0 := (mul_eq_zero.mp (by rw [hq1, zero_mul, zero_sub, neg_eq_zero] at hdet_qc; exact hdet_qc)).resolve_right hc1
        rcases hq_ne with h | h <;> exact h (by assumption)
      · refine ⟨q₀ / c₀, ?_, by field_simp [hc0]; linear_combination hdet_qc, by field_simp [hc0]⟩
        intro h0; have hq0 : q₀ = 0 := (div_eq_zero_iff.mp h0).resolve_right hc0
        have hq1 : q₁ = 0 := (mul_eq_zero.mp (by rw [hq0, zero_mul, sub_zero] at hdet_qc; exact hdet_qc)).resolve_right hc0
        rcases hq_ne with h | h <;> exact h (by assumption)
    obtain ⟨lam, hlam, hq1, hq0⟩ := hlam_ex
    have hdet_pc : p₁ * c₀ - p₀ * c₁ ≠ 0 := by
      intro h0; apply hW0'_ne
      rw [hA'_eq, hB'_eq, hq1, hq0]
      have hdA : pderiv 0 ((C p₁ * X 0 + C p₀) + (C (lam * c₁) * X 0 + C (lam * c₀)) * (X 4 - X 5 + X 6) : MvPolynomial (Fin 8) K) =
          C p₁ + C (lam * c₁) * (X 4 - X 5 + X 6) := by
        simp [Derivation.leibniz, pderiv_X]; ring
      have hdB : pderiv 0 (C c₁ * X 0 + C c₀ : MvPolynomial (Fin 8) K) = C c₁ := by
        simp [Derivation.leibniz, pderiv_X]
      rw [hdA, hdB]
      calc ((C c₁ * X 0 + C c₀) * (C p₁ + C (lam * c₁) * (X 4 - X 5 + X 6)) -
            (C p₁ * X 0 + C p₀ + (C (lam * c₁) * X 0 + C (lam * c₀)) * (X 4 - X 5 + X 6)) * C c₁ : MvPolynomial (Fin 8) K)
          = C (p₁ * c₀ - p₀ * c₁) := by simp only [map_sub, map_mul]; ring
        _ = 0 := by rw [h0, map_zero]
    refine ⟨g, hg, Or.inl ⟨p₁, p₀, c₁, c₀, lam, hdet_pc, hlam, ?_, hB'_eq⟩⟩
    change A' = _; rw [hA'_eq, hq1, hq0]; simp only [map_mul]; ring
  · let t : K := (p₁ * c₀ - p₀ * c₁) / (q₁ * c₀ - q₀ * c₁)
    let s : K := (q₁ * p₀ - q₀ * p₁) / (q₁ * c₀ - q₀ * c₁)
    have hp1 : p₁ = t * q₁ + s * c₁ := by
      apply mul_left_cancel₀ hdet_qc; simp only [t, s]; field_simp [hdet_qc]; ring
    have hp0 : p₀ = t * q₀ + s * c₀ := by
      apply mul_left_cancel₀ hdet_qc; simp only [t, s]; field_simp [hdet_qc]; ring
    let g' : K × K × K × K := (g.1 - s * g.2.2.1, g.2.1 - s * g.2.2.2, g.2.2.1, g.2.2.2)
    have hg' : gdet g' ≠ 0 := by
      have : gdet g' = gdet g := by simp only [g', gdet]; ring
      rw [this]; exact hg
    refine ⟨g', hg', Or.inr ⟨q₁, q₀, c₁, c₀, t, hdet_qc, ?_, ?_⟩⟩
    · have hA_rel : (d.gl2Change g').A = A' - C s * B' := by
        simp only [A', B', ParityPencilData.gl2Change, g', map_sub, map_mul]; ring
      rw [hA_rel, hA'_eq, hB'_eq, hp1, hp0]; simp only [map_add, map_mul]; ring
    · exact hB'_eq

/-- **Step 2C (`altNormalForm_of_quad_X`)**: if `q = X` in `exists_quad_of_isLowerRank3`, then
after a `GL₂` pencil change `g`, `(d.gl2Change g)` has exact `(A3)` form:
`A = (a₁ X₀ + a₀) * (X 4 * X 6)` and `B = (c₁ X₀ + c₀) * X 5` with `a₁ * c₀ - a₀ * c₁ ≠ 0`! -/
theorem altNormalForm_of_quad_X [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hvars : P.vars = Finset.univ)
    (hW45 : X 4 * (d.B * pderiv 4 d.A - d.A * pderiv 4 d.B) = -(X 5 * (d.B * pderiv 5 d.A - d.A * pderiv 5 d.B)))
    (hW56 : X 5 * (d.B * pderiv 5 d.A - d.A * pderiv 5 d.B) = -(X 6 * (d.B * pderiv 6 d.A - d.A * pderiv 6 d.B)))
    (hH45 : pderivFrac 4 (pderivFrac 5 (toRat d.delta0 / (toRat (X 4) * toRat (X 5) * toRat (X 6)))) = 0) :
    ∃ g : K × K × K × K, gdet g ≠ 0 ∧
      ∃ (a₁ a₀ c₁ c₀ : K), a₁ * c₀ - a₀ * c₁ ≠ 0 ∧
        (d.gl2Change g).A = (C a₁ * X 0 + C a₀) * (X 4 * X 6) ∧
        (d.gl2Change g).B = (C c₁ * X 0 + C c₀) * X 5 := by
  -- Helper: `(X v * pderiv v Q).coeff m = (m v : K) * Q.coeff m`!
  have hxpd_coeff : ∀ (v : Fin 8) (Q : MvPolynomial (Fin 8) K) (m : Fin 8 →₀ ℕ),
      (X v * pderiv v Q).coeff m = (m v : K) * Q.coeff m := by
    intro v Q
    induction Q using MvPolynomial.induction_on' with
    | monomial n a =>
      intro m
      have h1 : X v * pderiv v (monomial n a) = monomial n ((n v : K) * a) := by
        rw [pderiv_monomial]
        by_cases hnv : n v = 0
        · simp [hnv]
        · have hsub : n - Finsupp.single v 1 + Finsupp.single v 1 = n := by
            ext u; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with huv
            · subst huv; omega
            · omega
          rw [mul_comm, show (X v : MvPolynomial (Fin 8) K) = monomial (Finsupp.single v 1) 1 from rfl,
            monomial_mul_monomial, hsub, mul_one, mul_comm]
      rw [h1, coeff_monomial, coeff_monomial]
      split_ifs with hnm
      · subst hnm; rfl
      · ring
    | add p q hp hq =>
      intro m
      rw [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp m, hq m]; ring
  have heuler_coeff : ∀ (i j : Fin 8) (Q : MvPolynomial (Fin 8) K) (m : Fin 8 →₀ ℕ),
      (X i * pderiv i Q + X j * pderiv j Q).coeff m = ((m i + m j : ℕ) : K) * Q.coeff m := fun i j Q m ↦ by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hxpd_coeff i Q m, hxpd_coeff j Q m, Nat.cast_add]; ring
  have heig : ∀ (i j : Fin 8),
      X i * (d.B * pderiv i d.A - d.A * pderiv i d.B) = -(X j * (d.B * pderiv j d.A - d.A * pderiv j d.B)) →
      ∃ n : ℕ, (∀ m ∈ d.A.support, m i + m j = n) ∧ (∀ m ∈ d.B.support, m i + m j = n) := by
    intro i j hW
    have heq : d.B * (X i * pderiv i d.A + X j * pderiv j d.A) =
        d.A * (X i * pderiv i d.B + X j * pderiv j d.B) := by linear_combination hW
    obtain ⟨q, hq⟩ : d.A ∣ X i * pderiv i d.A + X j * pderiv j d.A :=
      (d.isRelPrime_A_B hirr hvars).dvd_of_dvd_mul_left
        ⟨X i * pderiv i d.B + X j * pderiv j d.B, by rw [mul_comm, ← heq, mul_comm]⟩
    have hqC : ∃ lam : K, q = C lam := by
      by_cases hq0 : q = 0
      · exact ⟨0, by rw [hq0, map_zero]⟩
      · have htd_le : (X i * pderiv i d.A + X j * pderiv j d.A).totalDegree ≤ d.A.totalDegree := by
          refine Finset.sup_le fun m hm ↦ ?_
          rw [mem_support_iff, heuler_coeff] at hm
          exact Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n.sum fun _ e ↦ e)
            (mem_support_iff.mpr (right_ne_zero_of_mul hm))
        rw [hq, totalDegree_mul_eq_add (d.A_ne_zero hirr hvars) hq0] at htd_le
        have htd : q.totalDegree = 0 := by omega
        exact ⟨q.coeff 0, totalDegree_eq_zero_iff_eq_C.mp htd⟩
    obtain ⟨lam, rfl⟩ := hqC
    have hqB : X i * pderiv i d.B + X j * pderiv j d.B = d.B * C lam := by
      rw [hq] at heq
      have h1 : d.A * (X i * pderiv i d.B + X j * pderiv j d.B) = d.A * (d.B * C lam) := by linear_combination -heq
      exact mul_left_cancel₀ (d.A_ne_zero hirr hvars) h1
    obtain ⟨m0, hm0⟩ := MvPolynomial.support_nonempty.mpr (d.A_ne_zero hirr hvars)
    have hlam_eq : lam = ((m0 i + m0 j : ℕ) : K) := by
      have hc := congrArg (fun p : MvPolynomial (Fin 8) K ↦ p.coeff m0) hq
      rw [heuler_coeff, mul_comm d.A (C lam), coeff_C_mul] at hc
      exact (mul_right_cancel₀ (mem_support_iff.mp hm0) hc).symm
    refine ⟨m0 i + m0 j, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · have hc := congrArg (fun p : MvPolynomial (Fin 8) K ↦ p.coeff m) hq
      rw [heuler_coeff, mul_comm d.A (C lam), coeff_C_mul, hlam_eq] at hc
      exact Nat.cast_injective (mul_right_cancel₀ (mem_support_iff.mp hm) hc)
    · have hc := congrArg (fun p : MvPolynomial (Fin 8) K ↦ p.coeff m) hqB
      rw [heuler_coeff, mul_comm d.B (C lam), coeff_C_mul, hlam_eq] at hc
      exact Nat.cast_injective (mul_right_cancel₀ (mem_support_iff.mp hm) hc)
  obtain ⟨n1, hn1A, hn1B⟩ := heig 4 5 hW45
  obtain ⟨n2, hn2A, hn2B⟩ := heig 5 6 hW56
  have hn12 : n1 = 1 ∧ n2 = 1 := by
    by_contra hne
    have huniq : ∀ m₁ m₂ : Fin 8 →₀ ℕ,
        m₁ 4 ≤ 1 → m₁ 5 ≤ 1 → m₁ 6 ≤ 1 → m₂ 4 ≤ 1 → m₂ 5 ≤ 1 → m₂ 6 ≤ 1 →
        m₁ 4 + m₁ 5 = n1 → m₁ 5 + m₁ 6 = n2 → m₂ 4 + m₂ 5 = n1 → m₂ 5 + m₂ 6 = n2 →
        m₁ 4 = m₂ 4 := by
      intro m₁ m₂ a4 a5 a6 b4 b5 b6 ha1 ha2 hb1 hb2; omega
    obtain ⟨m0, hm0⟩ := MvPolynomial.support_nonempty.mpr (d.A_ne_zero hirr hvars)
    have hMA_sup : ∀ (Q : MvPolynomial (Fin 8) K), PolyMA Q → ∀ m ∈ Q.support, ∀ v, m v ≤ 1 := fun Q hQ m hm v ↦
      (degreeOf_eq_sup v Q ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v) hm).trans (hQ v)
    have hA4 : X 4 * pderiv 4 d.A = C (m0 4 : K) * d.A := by
      ext m
      rw [hxpd_coeff 4 d.A m, coeff_C_mul]
      by_cases hm : m ∈ d.A.support
      · rw [huniq m m0 (hMA_sup d.A d.hA_MA m hm 4) (hMA_sup d.A d.hA_MA m hm 5) (hMA_sup d.A d.hA_MA m hm 6)
          (hMA_sup d.A d.hA_MA m0 hm0 4) (hMA_sup d.A d.hA_MA m0 hm0 5) (hMA_sup d.A d.hA_MA m0 hm0 6)
          (hn1A m hm) (hn2A m hm) (hn1A m0 hm0) (hn2A m0 hm0)]
      · rw [notMem_support_iff.mp hm, mul_zero, mul_zero]
    have hB4 : X 4 * pderiv 4 d.B = C (m0 4 : K) * d.B := by
      ext m
      rw [hxpd_coeff 4 d.B m, coeff_C_mul]
      by_cases hm : m ∈ d.B.support
      · rw [huniq m m0 (hMA_sup d.B d.hB_MA m hm 4) (hMA_sup d.B d.hB_MA m hm 5) (hMA_sup d.B d.hB_MA m hm 6)
          (hMA_sup d.A d.hA_MA m0 hm0 4) (hMA_sup d.A d.hA_MA m0 hm0 5) (hMA_sup d.A d.hA_MA m0 hm0 6)
          (hn1B m hm) (hn2B m hm) (hn1A m0 hm0) (hn2A m0 hm0)]
      · rw [notMem_support_iff.mp hm, mul_zero, mul_zero]
    have hW40 : X 4 * (d.B * pderiv 4 d.A - d.A * pderiv 4 d.B) = 0 := by
      calc X 4 * (d.B * pderiv 4 d.A - d.A * pderiv 4 d.B)
          = d.B * (X 4 * pderiv 4 d.A) - d.A * (X 4 * pderiv 4 d.B) := by ring
        _ = d.B * (C (m0 4 : K) * d.A) - d.A * (C (m0 4 : K) * d.B) := by rw [hA4, hB4]
        _ = 0 := by ring
    exact d.wronskian_even_ne_zero hirr hvars (by decide : (4 : Fin 8) ∈ evenSlots)
      ((mul_eq_zero.mp hW40).resolve_left (X_ne_zero 4))
  have hform : ∀ Q : MvPolynomial (Fin 8) K, PolyMA Q → Q.vars ⊆ evenSlots →
      (∀ m ∈ Q.support, m 4 + m 5 = 1 ∧ m 5 + m 6 = 1) →
      ∃ p₁ p₀ q₁ q₀ : K, Q = (C p₁ * X 0 + C p₀) * (X 4 * X 6) + (C q₁ * X 0 + C q₀) * X 5 := by
    intro Q hQ hQv hQn
    let e0 : Fin 8 →₀ ℕ := Finsupp.single 0 1
    let e46 : Fin 8 →₀ ℕ := Finsupp.single 4 1 + Finsupp.single 6 1
    let e5 : Fin 8 →₀ ℕ := Finsupp.single 5 1
    refine ⟨Q.coeff (e0 + e46), Q.coeff e46, Q.coeff (e0 + e5), Q.coeff e5, ?_⟩
    have hRHS : ((C (Q.coeff (e0 + e46)) * X 0 + C (Q.coeff e46)) * (X 4 * X 6) +
        (C (Q.coeff (e0 + e5)) * X 0 + C (Q.coeff e5)) * X 5 : MvPolynomial (Fin 8) K) =
        monomial (e0 + e46) (Q.coeff (e0 + e46)) + monomial e46 (Q.coeff e46) +
        monomial (e0 + e5) (Q.coeff (e0 + e5)) + monomial e5 (Q.coeff e5) := by
      have hX : ∀ s : Fin 8, (X s : MvPolynomial (Fin 8) K) = monomial (Finsupp.single s 1) 1 := fun _ ↦ rfl
      simp only [e0, e46, e5, add_mul, mul_assoc]
      rw [hX 0, hX 4, hX 5, hX 6]
      simp only [C_mul_monomial, monomial_mul_monomial, mul_one]
      ring
    rw [hRHS]
    ext m
    have hne_fin : ∀ (a b : Fin 8 →₀ ℕ), (∃ i : Fin 8, a i ≠ b i) → a ≠ b := fun a b ⟨i, hi⟩ h ↦ hi (h ▸ rfl)
    by_cases hm : m ∈ Q.support
    · have hMAm : ∀ v, m v ≤ 1 := fun v ↦ (degreeOf_eq_sup v Q ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v) hm).trans (hQ v)
      have hodd : ∀ v, v ∉ evenSlots → m v = 0 := fun v hv ↦ by
        by_contra hmv; exact hv (hQv ((mem_vars_iff_mem_support v).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmv⟩))
      have h45 := (hQn m hm).1; have h56 := (hQn m hm).2
      have h0 : m 0 = 0 ∨ m 0 = 1 := by have := hMAm 0; omega
      have h5 : m 5 = 0 ∨ m 5 = 1 := by have := hMAm 5; omega
      have h1 : m 1 = 0 := hodd 1 (by decide)
      have h2 : m 2 = 0 := hodd 2 (by decide)
      have h3 : m 3 = 0 := hodd 3 (by decide)
      have h7 : m 7 = 0 := hodd 7 (by decide)
      have hne_pair : e0 + e46 ≠ e46 ∧ e0 + e46 ≠ e0 + e5 ∧ e0 + e46 ≠ e5 ∧
          e46 ≠ e0 + e5 ∧ e46 ≠ e5 ∧ e0 + e5 ≠ e5 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
        all_goals
          have h0 := congrArg (fun f : Fin 8 →₀ ℕ ↦ f 0) h
          have h5 := congrArg (fun f : Fin 8 →₀ ℕ ↦ f 5) h
          simp [e0, e46, e5] at h0 h5
      rcases h0 with h0 | h0 <;> rcases h5 with h5 | h5
      · have hm_eq : m = e46 := by ext v; fin_cases v <;> simp [e46, h0, h1, h2, h3, h5, h7] <;> omega
        rw [hm_eq]; simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, ite_true,
          ite_eq_right hne_pair.1, ite_eq_right hne_pair.2.2.2.1.symm, ite_eq_right hne_pair.2.2.2.2.1.symm]; ring
      · have hm_eq : m = e5 := by ext v; fin_cases v <;> simp [e5, h0, h1, h2, h3, h5, h7] <;> omega
        rw [hm_eq]; simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, ite_true,
          ite_eq_right hne_pair.2.2.1, ite_eq_right hne_pair.2.2.2.2.1, ite_eq_right hne_pair.2.2.2.2.2]; ring
      · have hm_eq : m = e0 + e46 := by ext v; fin_cases v <;> simp [e0, e46, h0, h1, h2, h3, h5, h7] <;> omega
        rw [hm_eq]; simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, ite_true,
          ite_eq_right hne_pair.1.symm, ite_eq_right hne_pair.2.1.symm, ite_eq_right hne_pair.2.2.1.symm]; ring
      · have hm_eq : m = e0 + e5 := by ext v; fin_cases v <;> simp [e0, e5, h0, h1, h2, h3, h5, h7] <;> omega
        rw [hm_eq]; simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, ite_true,
          ite_eq_right hne_pair.2.1, ite_eq_right hne_pair.2.2.2.1, ite_eq_right hne_pair.2.2.2.2.2.symm]; ring
    · have hm0 : Q.coeff m = 0 := notMem_support_iff.mp hm
      rw [hm0]; simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial]
      have hzero : ∀ s : Fin 8 →₀ ℕ, (if s = m then Q.coeff s else 0) = 0 := fun s ↦ by
        split_ifs with hsm
        · subst hsm; exact hm0
        · rfl
      rw [hzero, hzero, hzero, hzero]; ring
  obtain ⟨α₁, α₀, β₁, β₀, hA_eq⟩ := hform d.A d.hA_MA d.hA_vars (fun m hm ↦ ⟨hn12.1 ▸ hn1A m hm, hn12.2 ▸ hn2A m hm⟩)
  obtain ⟨γ₁, γ₀, δ₁, δ₀, hB_eq⟩ := hform d.B d.hB_MA d.hB_vars (fun m hm ↦ ⟨hn12.1 ▸ hn1B m hm, hn12.2 ▸ hn2B m hm⟩)
  -- Compute `d.delta0 = d₂ (X4 X6)² + d₁ (X4 X5 X6) + d₀ X5²`, and `∂₄ ∂₅ (delta0 / (X4 X5 X6)) = 0` ⇒ `d₂ = d₀ = 0`!
  let d2 : K := γ₀ * α₁ - α₀ * γ₁
  let d1 : K := γ₀ * β₁ + δ₀ * α₁ - α₀ * δ₁ - β₀ * γ₁
  let d0 : K := δ₀ * β₁ - β₀ * δ₁
  have hdelta0_eq : d.delta0 = C d2 * (X 4 * X 6) ^ 2 + C d1 * (X 4 * X 5 * X 6) + C d0 * X 5 ^ 2 := by
    rw [d.delta0_eq_wronskian0, hA_eq, hB_eq]
    have hdA : pderiv 0 ((C α₁ * X 0 + C α₀) * (X 4 * X 6) + (C β₁ * X 0 + C β₀) * X 5 : MvPolynomial (Fin 8) K) =
        C α₁ * (X 4 * X 6) + C β₁ * X 5 := by
      simp [Derivation.leibniz, pderiv_X]; ring
    have hdB : pderiv 0 ((C γ₁ * X 0 + C γ₀) * (X 4 * X 6) + (C δ₁ * X 0 + C δ₀) * X 5 : MvPolynomial (Fin 8) K) =
        C γ₁ * (X 4 * X 6) + C δ₁ * X 5 := by
      simp [Derivation.leibniz, pderiv_X]; ring
    rw [hdA, hdB]; simp only [d2, d1, d0, map_sub, map_add, map_mul]; ring
  have hd2_d0 : d2 = 0 ∧ d0 = 0 := by
    rw [hdelta0_eq] at hH45
    have hX4 : toRat (X 4 : MvPolynomial (Fin 8) K) ≠ 0 := toRat_ne_zero_iff.mpr (X_ne_zero 4)
    have hX5 : toRat (X 5 : MvPolynomial (Fin 8) K) ≠ 0 := toRat_ne_zero_iff.mpr (X_ne_zero 5)
    have hX6 : toRat (X 6 : MvPolynomial (Fin 8) K) ≠ 0 := toRat_ne_zero_iff.mpr (X_ne_zero 6)
    have hsplit : toRat (C d2 * (X 4 * X 6) ^ 2 + C d1 * (X 4 * X 5 * X 6) + C d0 * X 5 ^ 2) /
        (toRat (X 4) * toRat (X 5) * toRat (X 6)) =
        algebraMap K (RatF (Fin 8) K) d2 * (toRat (X 4) * toRat (X 6) / toRat (X 5)) +
        algebraMap K (RatF (Fin 8) K) d1 +
        algebraMap K (RatF (Fin 8) K) d0 * (toRat (X 5) / (toRat (X 4) * toRat (X 6))) := by
      simp only [toRat_add, toRat_mul, map_pow]
      change (algebraMap K (RatF (Fin 8) K) d2 * _ + algebraMap K (RatF (Fin 8) K) d1 * _ +
        algebraMap K (RatF (Fin 8) K) d0 * _) / _ = _
      field_simp [hX4, hX5, hX6]
    rw [hsplit] at hH45
    have hderiv : pderivFrac 4 (pderivFrac 5 (
        algebraMap K (RatF (Fin 8) K) d2 * (toRat (X 4) * toRat (X 6) / toRat (X 5)) +
        algebraMap K (RatF (Fin 8) K) d1 +
        algebraMap K (RatF (Fin 8) K) d0 * (toRat (X 5) / (toRat (X 4) * toRat (X 6))))) =
        -(algebraMap K (RatF (Fin 8) K) d2 * toRat (X 6) / toRat (X 5) ^ 2 +
          algebraMap K (RatF (Fin 8) K) d0 / (toRat (X 4) ^ 2 * toRat (X 6))) := by
      have hpdX : ∀ a b : Fin 8, pderivFrac a (toRat (X b : MvPolynomial (Fin 8) K)) = if a = b then 1 else 0 :=
        fun a b ↦ by
          rw [pderivFrac_toRat, pderiv_X]
          by_cases hab : a = b
          · subst hab; simp
          · rw [Pi.single_eq_of_ne (Ne.symm hab), toRat_zero, ite_eq_right hab]
      have h5 : pderivFrac 5 (
          algebraMap K (RatF (Fin 8) K) d2 * (toRat (X 4) * toRat (X 6) / toRat (X 5)) +
          algebraMap K (RatF (Fin 8) K) d1 +
          algebraMap K (RatF (Fin 8) K) d0 * (toRat (X 5) / (toRat (X 4) * toRat (X 6)))) =
          -(algebraMap K (RatF (Fin 8) K) d2 * (toRat (X 4) * toRat (X 6) / toRat (X 5) ^ 2)) +
          algebraMap K (RatF (Fin 8) K) d0 / (toRat (X 4) * toRat (X 6)) := by
        simp only [pderivFrac_add, pderivFrac_mul, pderivFrac_div, pderivFrac_C, hpdX,
          show (5 : Fin 8) ≠ 4 by decide, show (5 : Fin 8) ≠ 6 by decide, ↓reduceIte,
          zero_mul, mul_zero, mul_one, one_mul, add_zero, zero_add, sub_zero, zero_sub]
        field_simp [hX4, hX5, hX6]
      rw [h5]
      have h5_sq : pderivFrac 4 (toRat (X 5 : MvPolynomial (Fin 8) K) ^ 2) = 0 := by
        rw [sq, pderivFrac_mul, hpdX 4 5]; simp
      simp only [pderivFrac_add, pderivFrac_neg, pderivFrac_mul, pderivFrac_div, pderivFrac_C, hpdX, h5_sq,
        show (4 : Fin 8) ≠ 6 by decide, ↓reduceIte,
        zero_mul, mul_zero, one_mul, add_zero, zero_add, sub_zero, zero_sub]
      field_simp [hX4, hX5, hX6]; ring
    rw [hderiv, neg_eq_zero] at hH45
    have hpol : C d2 * X 4 ^ 2 * X 6 ^ 2 + C d0 * X 5 ^ 2 = (0 : MvPolynomial (Fin 8) K) := by
      apply toRat_injective
      simp only [toRat_add, toRat_mul, map_pow, toRat_zero]
      have hC_eq : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
      rw [hC_eq d2, hC_eq d0]
      field_simp [hX4, hX5, hX6] at hH45
      linear_combination hH45
    have e1 := congrArg (MvPolynomial.eval (fun i : Fin 8 ↦ if i = 5 then (1 : K) else 0)) hpol
    have e2 := congrArg (MvPolynomial.eval (fun i : Fin 8 ↦ if i = 4 ∨ i = 6 then (1 : K) else 0)) hpol
    simp at e1 e2
    exact ⟨e2, e1⟩
  -- Since `d2 = γ₀ α₁ - α₀ γ₁ = 0` and `d0 = δ₀ β₁ - β₀ δ₁ = 0`, pick `g` killing `(γ, α)` in `B'` and `(β, δ)` in `A'`!
  have hαγ_ne : (α₁ ≠ 0 ∨ α₀ ≠ 0) ∨ (γ₁ ≠ 0 ∨ γ₀ ≠ 0) := by
    by_contra h; push Not at h
    apply d.wronskian_even_ne_zero hirr hvars (by decide : (4 : Fin 8) ∈ evenSlots)
    rw [hA_eq, hB_eq, h.1.1, h.1.2, h.2.1, h.2.2]; simp [Derivation.leibniz, pderiv_X]
  have hβδ_ne : (β₁ ≠ 0 ∨ β₀ ≠ 0) ∨ (δ₁ ≠ 0 ∨ δ₀ ≠ 0) := by
    by_contra h; push Not at h
    apply d.wronskian_even_ne_zero hirr hvars (by decide : (5 : Fin 8) ∈ evenSlots)
    rw [hA_eq, hB_eq, h.1.1, h.1.2, h.2.1, h.2.2]; simp [Derivation.leibniz, pderiv_X]
  -- Pick row 1 `(r1, r2) ≠ (0, 0)` orthogonal to `(β₁, δ₁)` and `(β₀, δ₀)`, and
  -- row 2 `(s1, s2) ≠ (0, 0)` orthogonal to `(α₁, γ₁)` and `(α₀, γ₀)`!
  have hr_ex : ∃ r1 r2 : K, (r1 ≠ 0 ∨ r2 ≠ 0) ∧ r1 * β₁ + r2 * δ₁ = 0 ∧ r1 * β₀ + r2 * δ₀ = 0 := by
    rcases hβδ_ne with (h1 | h0) | (h1 | h0)
    · exact ⟨-δ₁, β₁, Or.inr h1, by ring, by linear_combination hd2_d0.2⟩
    · exact ⟨-δ₀, β₀, Or.inr h0, by linear_combination -hd2_d0.2, by ring⟩
    · exact ⟨δ₁, -β₁, Or.inl h1, by ring, by linear_combination -hd2_d0.2⟩
    · exact ⟨δ₀, -β₀, Or.inl h0, by linear_combination hd2_d0.2, by ring⟩
  have hs_ex : ∃ s1 s2 : K, (s1 ≠ 0 ∨ s2 ≠ 0) ∧ s1 * α₁ + s2 * γ₁ = 0 ∧ s1 * α₀ + s2 * γ₀ = 0 := by
    rcases hαγ_ne with (h1 | h0) | (h1 | h0)
    · exact ⟨-γ₁, α₁, Or.inr h1, by ring, by linear_combination hd2_d0.1⟩
    · exact ⟨-γ₀, α₀, Or.inr h0, by linear_combination -hd2_d0.1, by ring⟩
    · exact ⟨γ₁, -α₁, Or.inl h1, by ring, by linear_combination -hd2_d0.1⟩
    · exact ⟨γ₀, -α₀, Or.inl h0, by linear_combination hd2_d0.1, by ring⟩
  obtain ⟨r1, r2, hr_ne, hrβ1, hrβ0⟩ := hr_ex
  obtain ⟨s1, s2, hs_ne, hsα1, hsα0⟩ := hs_ex
  let g : K × K × K × K := (r1, r2, s1, s2)
  have hg : gdet g ≠ 0 := by
    intro h0
    have hdet0 : r1 * s2 - r2 * s1 = 0 := by simpa [g, gdet] using h0
    -- If `r1 s2 - r2 s1 = 0`, then `(s1, s2)` is a scalar multiple of `(r1, r2)`, so `C s1 * A + C s2 * B = 0`!
    have hs_eq : C s1 * d.A + C s2 * d.B = 0 := by
      have hsb1 : s1 * β₁ + s2 * δ₁ = 0 := by
        rcases hr_ne with hr1 | hr2
        · apply mul_left_cancel₀ hr1
          linear_combination s1 * hrβ1 + δ₁ * hdet0
        · apply mul_left_cancel₀ hr2
          linear_combination s2 * hrβ1 - β₁ * hdet0
      have hsb0 : s1 * β₀ + s2 * δ₀ = 0 := by
        rcases hr_ne with hr1 | hr2
        · apply mul_left_cancel₀ hr1
          linear_combination s1 * hrβ0 + δ₀ * hdet0
        · apply mul_left_cancel₀ hr2
          linear_combination s2 * hrβ0 - β₀ * hdet0
      have hcomb : C s1 * d.A + C s2 * d.B =
          (C (s1 * α₁ + s2 * γ₁) * X 0 + C (s1 * α₀ + s2 * γ₀)) * (X 4 * X 6) +
          (C (s1 * β₁ + s2 * δ₁) * X 0 + C (s1 * β₀ + s2 * δ₀)) * X 5 := by
        rw [hA_eq, hB_eq]; simp only [map_add, map_mul]; ring
      rw [hsα1, hsα0, hsb1, hsb0] at hcomb; simpa using hcomb
    have hW40 : d.B * pderiv 4 d.A - d.A * pderiv 4 d.B = 0 := by
      rcases hs_ne with hs1 | hs2
      · apply mul_left_cancel₀ (C_ne_zero.mpr hs1)
        have h1 : C s1 * d.A = -(C s2 * d.B) := by linear_combination hs_eq
        have h2 : C s1 * pderiv 4 d.A = -(C s2 * pderiv 4 d.B) := by
          have := congrArg (pderiv 4) hs_eq
          simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, map_zero] at this
          linear_combination this
        calc C s1 * (d.B * pderiv 4 d.A - d.A * pderiv 4 d.B)
            = d.B * (C s1 * pderiv 4 d.A) - (C s1 * d.A) * pderiv 4 d.B := by ring
          _ = d.B * (-(C s2 * pderiv 4 d.B)) - (-(C s2 * d.B)) * pderiv 4 d.B := by rw [h1, h2]
          _ = C s1 * 0 := by ring
      · apply mul_left_cancel₀ (C_ne_zero.mpr hs2)
        have h1 : C s2 * d.B = -(C s1 * d.A) := by linear_combination hs_eq
        have h2 : C s2 * pderiv 4 d.B = -(C s1 * pderiv 4 d.A) := by
          have := congrArg (pderiv 4) hs_eq
          simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, map_zero] at this
          linear_combination this
        calc C s2 * (d.B * pderiv 4 d.A - d.A * pderiv 4 d.B)
            = (C s2 * d.B) * pderiv 4 d.A - d.A * (C s2 * pderiv 4 d.B) := by ring
          _ = (-(C s1 * d.A)) * pderiv 4 d.A - d.A * (-(C s1 * pderiv 4 d.A)) := by rw [h1, h2]
          _ = C s2 * 0 := by ring
    exact d.wronskian_even_ne_zero hirr hvars (by decide : (4 : Fin 8) ∈ evenSlots) hW40
  let a₁ := r1 * α₁ + r2 * γ₁
  let a₀ := r1 * α₀ + r2 * γ₀
  let c₁ := s1 * β₁ + s2 * δ₁
  let c₀ := s1 * β₀ + s2 * δ₀
  have hA'_eq : (d.gl2Change g).A = (C a₁ * X 0 + C a₀) * (X 4 * X 6) := by
    have h1 : (d.gl2Change g).A = (C a₁ * X 0 + C a₀) * (X 4 * X 6) +
        (C (r1 * β₁ + r2 * δ₁) * X 0 + C (r1 * β₀ + r2 * δ₀)) * X 5 := by
      simp only [ParityPencilData.gl2Change, g, hA_eq, hB_eq, a₁, a₀, map_add, map_mul]; ring
    rw [h1, hrβ1, hrβ0]; simp
  have hB'_eq : (d.gl2Change g).B = (C c₁ * X 0 + C c₀) * X 5 := by
    have h1 : (d.gl2Change g).B = (C (s1 * α₁ + s2 * γ₁) * X 0 + C (s1 * α₀ + s2 * γ₀)) * (X 4 * X 6) +
        (C c₁ * X 0 + C c₀) * X 5 := by
      simp only [ParityPencilData.gl2Change, g, hA_eq, hB_eq, c₁, c₀, map_add, map_mul]; ring
    rw [h1, hsα1, hsα0]; simp
  have hdet_ac : a₁ * c₀ - a₀ * c₁ ≠ 0 := by
    intro h0
    have hW0' : (d.gl2Change g).B * pderiv 0 (d.gl2Change g).A -
        (d.gl2Change g).A * pderiv 0 (d.gl2Change g).B = 0 := by
      rw [hA'_eq, hB'_eq]
      have hdA : pderiv 0 ((C a₁ * X 0 + C a₀) * (X 4 * X 6) : MvPolynomial (Fin 8) K) = C a₁ * (X 4 * X 6) := by
        simp [Derivation.leibniz, pderiv_X]; ring
      have hdB : pderiv 0 ((C c₁ * X 0 + C c₀) * X 5 : MvPolynomial (Fin 8) K) = C c₁ * X 5 := by
        simp [Derivation.leibniz, pderiv_X]; ring
      rw [hdA, hdB]
      calc ((C c₁ * X 0 + C c₀) * X 5 * (C a₁ * (X 4 * X 6)) -
            (C a₁ * X 0 + C a₀) * (X 4 * X 6) * (C c₁ * X 5) : MvPolynomial (Fin 8) K)
          = C (a₁ * c₀ - a₀ * c₁) * (X 4 * X 5 * X 6) := by simp only [map_sub, map_mul]; ring
        _ = 0 := by rw [h0, map_zero, zero_mul]
    have hW0_sc : (d.gl2Change g).B * pderiv 0 (d.gl2Change g).A -
        (d.gl2Change g).A * pderiv 0 (d.gl2Change g).B =
        C (gdet g) * (d.B * pderiv 0 d.A - d.A * pderiv 0 d.B) := by
      simp only [ParityPencilData.gl2Change, gdet, map_add, map_sub, map_mul,
        Derivation.leibniz, smul_eq_mul, pderiv_C]; ring
    rw [hW0_sc] at hW0'
    exact d.wronskian_even_ne_zero hirr hvars (by decide : (0 : Fin 8) ∈ evenSlots)
      ((mul_eq_zero.mp hW0').resolve_left (C_ne_zero.mpr hg))
  exact ⟨g, hg, a₁, a₀, c₁, c₀, hdet_ac, hA'_eq, hB'_eq⟩

end

end IntegrableSystems.CubeType.O2Direct
