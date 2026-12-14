module

public import IntegrableSystems.Classification.O2Direct.ParityRank2Pivot1Part4

/-!
# Additive classification and the pivot-rank-one theorem

Part 5 of `ParityRank2Pivot1`. Helpers live in `ParityRank2Pivot1Proof`; the original public theorem
retains its namespace and signature.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial Matrix
open ParityPencil ParityPencilData CornerReversal O2ListLevelTwist HomRedFactor O2Thm5Statement

noncomputable section

variable {K : Type*} [Field K]

namespace ParityRank2Pivot1Proof

set_option maxHeartbeats 3200000 in
/-- **Step 5A (`irrClass_of_add_add`)**: under `d.Phi = mobRat8 h₀ (X 0) + P_e / Q_e` and
`d.Psi = X 7 + P_o / Q_o` (with `IsRelPrime P_e Q_e`), `P` has `totalDegree ≤ 1`, hence `IrrClass P`! -/
theorem irrClass_of_add_add [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hr4 : d.IsLowerRank4)
    {h₀ : K × K × K × K} (hh₀ : gdet h₀ ≠ 0)
    {P_e Q_e P_o Q_o : MvPolynomial (Fin 8) K}
    (hPe_MA : PolyMA P_e) (hQe_MA : PolyMA Q_e)
    (hPe_v : P_e.vars ⊆ {4, 5, 6}) (hQe_v : Q_e.vars ⊆ {4, 5, 6})
    (hQe_ne : Q_e ≠ 0) (hRP_e : IsRelPrime P_e Q_e)
    (hPo_v : P_o.vars ⊆ {1, 2, 3}) (hQo_v : Q_o.vars ⊆ {1, 2, 3}) (hQo_ne : Q_o ≠ 0)
    (hPhi : d.Phi = mobRat8 h₀ (toRat (X 0)) + toRat P_e / toRat Q_e)
    (hPsi : d.Psi = toRat (X 7) + toRat P_o / toRat Q_o) : IrrClass P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  have hinjO := aeval_oddTuple_injective_of_isLowerRank4 d hirr hMA hvars hGA hr4
  let embO := liftRatEmb (oddTuple P) hinjO
  let H := mobRat8 h₀ (toRat (X 0))
  let F := toRat P_e / toRat Q_e
  have hH0_ne : pderivFrac 0 H ≠ 0 := pderivFrac_mobRat8_X0 h₀ hh₀
  -- Step 1: On lower cube `ℓ`, `oddTuple (4 + ℓ) = H(x₀) + F(x_ab, x_ac, x_bc) - G(x_a, x_b, x_c)`,
  -- so `pderivFrac 0 (oddTuple P (4 + ℓ)) = mobDeriv11 h₀ (X 0) ≠ 0` (SAME for all `ℓ : Fin 4`)!
  have htoC11 : ∀ c : K, toRat (C c : MvPolynomial (Fin 11) K) = algebraMap K (RatF (Fin 11) K) c := fun _ ↦ rfl
  have hden0_11 : algebraMap K (RatF (Fin 11) K) h₀.2.2.1 * toRat (X 0) +
      algebraMap K (RatF (Fin 11) K) h₀.2.2.2 ≠ 0 := by
    intro h0
    have hpol : C h₀.2.2.1 * X 0 + C h₀.2.2.2 = (0 : MvPolynomial (Fin 11) K) :=
      toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero, htoC11, htoC11]; exact h0)
    have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) hpol
    have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (1 : K))) hpol
    simp at e0 e1; exact hh₀ (by simp [gdet, e0, show h₀.2.2.1 = 0 by linear_combination e1 - e0])
  have hlo_sol : ∀ ℓ : Fin 4,
      let ev := aeval (cubeRestrict P ⟨ℓ.val, by omega⟩)
      ev Q_e ≠ 0 ∧ ev Q_o ≠ 0 ∧
      oddTuple P ⟨4 + ℓ.val, by omega⟩ =
        mobRat11 h₀ (toRat (X 0)) + ev P_e / ev Q_e - ev P_o / ev Q_o := by
    intro ℓ
    have hcr0 : cubeRestrict P ⟨ℓ.val, by omega⟩ 0 = toRat (X 0) := by fin_cases ℓ <;> rfl
    have hcr7 : cubeRestrict P ⟨ℓ.val, by omega⟩ 7 = oddTuple P ⟨4 + ℓ.val, by omega⟩ := by fin_cases ℓ <;> rfl
    have hren_ev : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ evenSlots → R ≠ 0 →
        aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) R ≠ 0 := fun R hRv hR0 ↦ by
      have heq : aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) R = toRat (rename (faceMap ℓ) R) := by
        rw [← toRat_rename_eq_aeval]
        refine aeval_congr_vars fun s hs ↦ ?_
        have : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
          have : s ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hRv hs; simp at this; tauto
        fin_cases ℓ <;> rcases this with rfl | rfl | rfl | rfl <;> rfl
      rw [heq]; exact toRat_ne_zero_iff.mpr (rename_faceMap_even_ne_zero ℓ hRv hR0)
    have hren_od : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ {1, 2, 3} → R ≠ 0 →
        aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) R ≠ 0 := fun R hRv hR0 ↦ by
      have heq : aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) R = toRat (rename (faceMap ℓ) R) := by
        rw [← toRat_rename_eq_aeval]
        refine aeval_congr_vars fun s hs ↦ ?_
        have : s = 1 ∨ s = 2 ∨ s = 3 := by have := hRv hs; simp at this; tauto
        fin_cases ℓ <;> rcases this with rfl | rfl | rfl <;> rfl
      rw [heq]; refine toRat_ne_zero_iff.mpr fun h0 ↦ hR0 ?_
      have hinj : ∀ a ∈ ({1, 2, 3} : Finset (Fin 8)), ∀ b ∈ ({1, 2, 3} : Finset (Fin 8)),
          faceMap ℓ a = faceMap ℓ b → a = b := by
        intro a ha b hb hab
        have ha' : a = 1 ∨ a = 2 ∨ a = 3 := by simp at ha; tauto
        have hb' : b = 1 ∨ b = 2 ∨ b = 3 := by simp at hb; tauto
        fin_cases ℓ <;> rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
          first | rfl | (simp [faceMap] at hab)
      let g : Fin 11 → Fin 8 := fun y ↦
        if y = faceMap ℓ 1 then 1 else if y = faceMap ℓ 2 then 2 else if y = faceMap ℓ 3 then 3 else 0
      have hgf : ∀ s ∈ ({1, 2, 3} : Finset (Fin 8)), g (faceMap ℓ s) = s := fun s hs ↦ by
        have : s = 1 ∨ s = 2 ∨ s = 3 := by simp at hs; tauto
        rcases this with rfl | rfl | rfl
        · simp [g]
        · simp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 2 (by decide) 1 (by decide) h) (by decide)), ite_true]
        · simp only [g]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 3 (by decide) 1 (by decide) h) (by decide)),
            ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 3 (by decide) 2 (by decide) h) (by decide)), ite_true]
      have hcomp := congrArg (rename g) h0
      rw [map_zero, rename_rename] at hcomp
      have hid : rename (g ∘ faceMap ℓ) R = R := by
        conv_rhs => rw [← aeval_X_left_apply R]
        rw [rename_eq_aeval]
        exact aeval_congr_vars fun s hs ↦ by simp only [Function.comp_apply, hgf s (hRv hs)]
      rwa [hid] at hcomp
    have hQe_ev := hren_ev Q_e (hQe_v.trans (by decide)) hQe_ne
    have hQo_ev := hren_od Q_o hQo_v hQo_ne
    have hB_ev := hren_ev d.B d.hB_vars (d.B_ne_zero hirr hvars)
    have hC_ev := ParityPencilData.psiCube_den_ne_zero d hirr hMA hvars hGA ⟨ℓ.val, by omega⟩
    -- Polynomial identities from `hPhi` and `hPsi`:
    have hpolE : (C h₀.2.2.1 * X 0 + C h₀.2.2.2) * Q_e * d.A =
        ((C h₀.1 * X 0 + C h₀.2.1) * Q_e + (C h₀.2.2.1 * X 0 + C h₀.2.2.2) * P_e) * d.B := by
      apply toRat_injective
      have hB0 : toRat d.B ≠ 0 := toRat_ne_zero_iff.mpr (d.B_ne_zero hirr hvars)
      have hQ0 : toRat Q_e ≠ 0 := toRat_ne_zero_iff.mpr hQe_ne
      have hden0 : algebraMap K (RatF (Fin 8) K) h₀.2.2.1 * toRat (X 0) +
          algebraMap K (RatF (Fin 8) K) h₀.2.2.2 ≠ 0 := by
        intro h0
        have hp : C h₀.2.2.1 * X 0 + C h₀.2.2.2 = (0 : MvPolynomial (Fin 8) K) :=
          toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero]; exact h0)
        have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hp
        have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (1 : K))) hp
        simp at e0 e1; exact hh₀ (by simp [gdet, e0, show h₀.2.2.1 = 0 by linear_combination e1 - e0])
      have hden0' : toRat (X 0) * algebraMap K (RatF (Fin 8) K) h₀.2.2.1 +
          algebraMap K (RatF (Fin 8) K) h₀.2.2.2 ≠ 0 := by rwa [mul_comm]
      simp only [ParityPencilData.Phi, mobRat8] at hPhi
      field_simp [hB0, hQ0, hden0, hden0'] at hPhi
      have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
      simp only [toRat_add, toRat_mul, htoC]; linear_combination hPhi
    have hpolO : Q_o * d.D = (X 7 * Q_o + P_o) * d.C_p := by
      apply toRat_injective
      have hC0 : toRat d.C_p ≠ 0 := toRat_ne_zero_iff.mpr (d.C_ne_zero hirr hvars)
      have hQ0 : toRat Q_o ≠ 0 := toRat_ne_zero_iff.mpr hQo_ne
      simp only [ParityPencilData.Psi] at hPsi
      field_simp [hC0, hQ0] at hPsi
      simp only [toRat_add, toRat_mul]; linear_combination hPsi
    have hEq := ParityPencilData.psiCube_eq_phiCube d hirr hMA hvars hGA ⟨ℓ.val, by omega⟩
    have hevE := congrArg (aeval (cubeRestrict P ⟨ℓ.val, by omega⟩)) hpolE
    have hevO := congrArg (aeval (cubeRestrict P ⟨ℓ.val, by omega⟩)) hpolO
    simp only [map_add, map_mul, aeval_C, aeval_X, hcr0, hcr7] at hevE hevO
    have hden0_11' : toRat (X 0) * algebraMap K (RatF (Fin 11) K) h₀.2.2.1 +
        algebraMap K (RatF (Fin 11) K) h₀.2.2.2 ≠ 0 := by rwa [mul_comm]
    have hphi_l : d.phiCube ⟨ℓ.val, by omega⟩ =
        mobRat11 h₀ (toRat (X 0)) + aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) P_e / aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) Q_e := by
      simp only [ParityPencilData.phiCube, mobRat11]; field_simp [hB_ev, hQe_ev, hden0_11, hden0_11']; linear_combination hevE
    have hpsi_l : d.psiCube ⟨ℓ.val, by omega⟩ =
        oddTuple P ⟨4 + ℓ.val, by omega⟩ + aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) P_o / aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) Q_o := by
      simp only [ParityPencilData.psiCube]; field_simp [hC_ev, hQo_ev]; linear_combination hevO
    refine ⟨hQe_ev, hQo_ev, ?_⟩
    rw [hpsi_l, hphi_l] at hEq; linear_combination hEq
  -- Differentiate `hlo_sol ℓ` wrt `X 0`: `pderivFrac 0 (oddTuple P (4 + ℓ)) = mobDeriv11 h₀ (toRat (X 0)) ≠ 0`!
  have hd0_w : ∀ ℓ : Fin 4, pderivFrac 0 (oddTuple P ⟨4 + ℓ.val, by omega⟩) =
      mobDeriv11 h₀ (toRat (X 0)) := by
    intro ℓ
    have h0_free : ∀ R : MvPolynomial (Fin 8) K, (0 : Fin 8) ∉ R.vars → (7 : Fin 8) ∉ R.vars →
        pderivFrac 0 (aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) R) = 0 := fun R hR0 hR7 ↦ by
      rw [pderivFrac_aeval, Finset.sum_eq_zero]
      intro s _
      by_cases hs : s ∈ R.vars
      · have hs0 : s ≠ 0 := fun h ↦ hR0 (h ▸ hs)
        have hs7 : s ≠ 7 := fun h ↦ hR7 (h ▸ hs)
        have hd0 : pderivFrac 0 (cubeRestrict P ⟨ℓ.val, by omega⟩ s) = 0 := by
          have hfin8 : ∀ x : Fin 8, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
          have : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by have := hfin8 s; tauto
          fin_cases ℓ <;> rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]
        rw [hd0, mul_zero]
      · rw [pderiv_eq_zero_of_notMem_vars hs, map_zero, zero_mul]
    rw [(hlo_sol ℓ).2.2, pderivFrac_sub, pderivFrac_add, pderivFrac_div, pderivFrac_div,
      h0_free P_e (fun h ↦ absurd (hPe_v h) (by decide)) (fun h ↦ absurd (hPe_v h) (by decide)),
      h0_free Q_e (fun h ↦ absurd (hQe_v h) (by decide)) (fun h ↦ absurd (hQe_v h) (by decide)),
      h0_free P_o (fun h ↦ absurd (hPo_v h) (by decide)) (fun h ↦ absurd (hPo_v h) (by decide)),
      h0_free Q_o (fun h ↦ absurd (hQo_v h) (by decide)) (fun h ↦ absurd (hQo_v h) (by decide))]
    simp only [mobRat11, mobDeriv11, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
      pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, gdet, map_sub, map_mul,
      zero_mul, mul_zero, sub_self, zero_div, add_zero, zero_add, sub_zero, mul_one]
    field_simp [hden0_11]; ring
  have hmd0_ne : mobDeriv11 h₀ (toRat (X 0)) ≠ 0 :=
    div_ne_zero ((map_ne_zero _).mpr hh₀) (pow_ne_zero 2 hden0_11)
  -- Step 2: Differentiate `embO (oddCubeFun d c₁ - oddCubeFun d c₂)` wrt `X 0` ⇒ `(∂₄ + ∂₅ + ∂₆) F = κ`!
  have hodd_up : ∀ u : Fin 4, embO (oddCubeFun d ⟨4 + u.val, by omega⟩) = d.psiCube ⟨4 + u.val, by omega⟩ := by
    intro u
    have hnotlt : ¬ (4 + u.val < 4) := by omega
    have hmatch : ∀ s ∈ evenSlots, oddTuple P (oddCubeMap ⟨4 + u.val, by omega⟩ s) =
        cubeRestrict P ⟨4 + u.val, by omega⟩ s := fun s hs ↦ by
      have : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
        have : s ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hs; simp at this; tauto
      fin_cases u <;> rcases this with rfl | rfl | rfl | rfl <;> rfl
    have hphi : embO (oddCubeFun d ⟨4 + u.val, by omega⟩) = d.phiCube ⟨4 + u.val, by omega⟩ := by
      simp only [oddCubeFun, hnotlt, ↓reduceIte, embO, map_div₀, liftRatEmb_toRat, aeval_rename,
        ParityPencilData.phiCube]
      congr 1
      · exact aeval_congr_vars fun s hs ↦ hmatch s (d.hA_vars hs)
      · exact aeval_congr_vars fun s hs ↦ hmatch s (d.hB_vars hs)
    rw [hphi, ParityPencilData.psiCube_eq_phiCube d hirr hMA hvars hGA ⟨4 + u.val, by omega⟩]
  -- `d.psiCube (4 + u) - d.psiCube (4 + v)` is free of `X 0`:
  have hpsi_diff_d0 : ∀ u v : Fin 4,
      pderivFrac 0 (embO (oddCubeFun d ⟨4 + u.val, by omega⟩ - oddCubeFun d ⟨4 + v.val, by omega⟩)) = 0 := by
    intro u v
    have hpsi_u : ∀ w : Fin 4, d.psiCube ⟨4 + w.val, by omega⟩ =
        solCoord P 15 + aeval (cubeRestrict P ⟨4 + w.val, by omega⟩) P_o / aeval (cubeRestrict P ⟨4 + w.val, by omega⟩) Q_o := by
      intro w
      have hpolO : Q_o * d.D = (X 7 * Q_o + P_o) * d.C_p := by
        apply toRat_injective
        have hC0 : toRat d.C_p ≠ 0 := toRat_ne_zero_iff.mpr (d.C_ne_zero hirr hvars)
        have hQ0 : toRat Q_o ≠ 0 := toRat_ne_zero_iff.mpr hQo_ne
        simp only [ParityPencilData.Psi] at hPsi
        field_simp [hC0, hQ0] at hPsi; simp only [toRat_add, toRat_mul]; linear_combination hPsi
      have hcr7 : cubeRestrict P ⟨4 + w.val, by omega⟩ 7 = solCoord P 15 := by fin_cases w <;> rfl
      have hC_ev := ParityPencilData.psiCube_den_ne_zero d hirr hMA hvars hGA ⟨4 + w.val, by omega⟩
      have hQo_ev : aeval (cubeRestrict P ⟨4 + w.val, by omega⟩) Q_o ≠ 0 := by
        let f : Fin 8 → Fin 11 := fun s ↦ if s = 1 then rawIdx w 1 else if s = 2 then rawIdx w 2 else if s = 3 then rawIdx w 3 else 0
        have heq : aeval (cubeRestrict P ⟨4 + w.val, by omega⟩) Q_o = toRat (rename f Q_o) := by
          rw [← toRat_rename_eq_aeval]
          refine aeval_congr_vars fun s hs ↦ ?_
          have : s = 1 ∨ s = 2 ∨ s = 3 := by have := hQo_v hs; simp at this; tauto
          fin_cases w <;> rcases this with rfl | rfl | rfl <;> rfl
        rw [heq]; refine toRat_ne_zero_iff.mpr fun h0 ↦ hQo_ne ?_
        have hfinj : ∀ a ∈ ({1, 2, 3} : Finset (Fin 8)), ∀ b ∈ ({1, 2, 3} : Finset (Fin 8)), f a = f b → a = b := by
          intro a ha b hb hab
          have ha' : a = 1 ∨ a = 2 ∨ a = 3 := by simp at ha; tauto
          have hb' : b = 1 ∨ b = 2 ∨ b = 3 := by simp at hb; tauto
          fin_cases w <;> rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
            first | rfl | (simp [f, rawIdx, upperRaw] at hab)
        let g : Fin 11 → Fin 8 := fun y ↦ if y = f 1 then 1 else if y = f 2 then 2 else if y = f 3 then 3 else 0
        have hgf : ∀ s ∈ ({1, 2, 3} : Finset (Fin 8)), g (f s) = s := fun s hs ↦ by
          have : s = 1 ∨ s = 2 ∨ s = 3 := by simp at hs; tauto
          rcases this with rfl | rfl | rfl
          · simp [g]
          · simp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hfinj 2 (by decide) 1 (by decide) h) (by decide)), ite_true]
          · simp only [g]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hfinj 3 (by decide) 1 (by decide) h) (by decide)),
              ite_eq_right_iff.mpr (fun h ↦ absurd (hfinj 3 (by decide) 2 (by decide) h) (by decide)), ite_true]
        have hcomp := congrArg (rename g) h0
        rw [map_zero, rename_rename] at hcomp
        have hid : rename (g ∘ f) Q_o = Q_o := by
          conv_rhs => rw [← aeval_X_left_apply Q_o]
          rw [rename_eq_aeval]
          exact aeval_congr_vars fun s hs ↦ by simp only [Function.comp_apply, hgf s (hQo_v hs)]
        rwa [hid] at hcomp
      have hevO := congrArg (aeval (cubeRestrict P ⟨4 + w.val, by omega⟩)) hpolO
      simp only [map_add, map_mul, aeval_X, hcr7] at hevO
      simp only [ParityPencilData.psiCube]; field_simp [hC_ev, hQo_ev]; linear_combination hevO
    have hcr_d0 : ∀ (w : Fin 4) (R : MvPolynomial (Fin 8) K), R.vars ⊆ {1, 2, 3} →
        pderivFrac 0 (aeval (cubeRestrict P ⟨4 + w.val, by omega⟩) R) = 0 := fun w R hRv ↦ by
      rw [pderivFrac_aeval, Finset.sum_eq_zero]
      intro s _; by_cases hs : s ∈ R.vars
      · have hs3 : s = 1 ∨ s = 2 ∨ s = 3 := by have := hRv hs; simp at this; tauto
        have h0 : pderivFrac 0 (cubeRestrict P ⟨4 + w.val, by omega⟩ s) = 0 := by
          fin_cases w <;> rcases hs3 with rfl | rfl | rfl <;>
            simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]
        rw [h0, mul_zero]
      · rw [pderiv_eq_zero_of_notMem_vars hs, map_zero, zero_mul]
    rw [map_sub, hodd_up u, hodd_up v, hpsi_u u, hpsi_u v, add_sub_add_left_eq_sub,
      pderivFrac_sub, pderivFrac_div, pderivFrac_div,
      hcr_d0 u P_o hPo_v, hcr_d0 u Q_o hQo_v, hcr_d0 v P_o hPo_v, hcr_d0 v Q_o hQo_v]
    simp
  -- Compute `pderivFrac 0 (embO f)` via chain rule (`oddTuple 0..3` are `X 1..4`, free of `X 0`; `4..7` have `∂₀ = hmd0`):
  have hpd0_embO : ∀ f : RatF (Fin 8) K,
      pderivFrac 0 (embO f) =
        embO (pderivFrac 4 f + pderivFrac 5 f + pderivFrac 6 f + pderivFrac 7 f) *
        mobDeriv11 h₀ (toRat (X 0)) := fun f ↦ by
    rw [pderivFrac_liftRatEmb, Fin.sum_univ_eight]
    have hx0 : ∀ i : Fin 4, pderivFrac 0 (oddTuple P ⟨i.val, by omega⟩) = 0 := fun i ↦ by
      fin_cases i <;> simp [oddTuple, pderivFrac_toRat, pderiv_X]
    have hx00 : pderivFrac 0 (oddTuple P 0) = 0 := hx0 0
    have hx01 : pderivFrac 0 (oddTuple P 1) = 0 := hx0 1
    have hx02 : pderivFrac 0 (oddTuple P 2) = 0 := hx0 2
    have hx03 : pderivFrac 0 (oddTuple P 3) = 0 := hx0 3
    have hw4 : pderivFrac 0 (oddTuple P 4) = mobDeriv11 h₀ (toRat (X 0)) := hd0_w 0
    have hw5 : pderivFrac 0 (oddTuple P 5) = mobDeriv11 h₀ (toRat (X 0)) := hd0_w 1
    have hw6 : pderivFrac 0 (oddTuple P 6) = mobDeriv11 h₀ (toRat (X 0)) := hd0_w 2
    have hw7 : pderivFrac 0 (oddTuple P 7) = mobDeriv11 h₀ (toRat (X 0)) := hd0_w 3
    simp only [hx00, hx01, hx02, hx03, hw4, hw5, hw6, hw7, mul_zero, zero_add, map_add]; ring
  -- Therefore `D_sum (oddCubeFun d (4 + u)) = D_sum (oddCubeFun d (4 + v))` in `RatF (Fin 8) K`!
  let Dsum : RatF (Fin 8) K → RatF (Fin 8) K := fun f ↦
    pderivFrac 4 f + pderivFrac 5 f + pderivFrac 6 f + pderivFrac 7 f
  have hDsum_eq : ∀ u v : Fin 4,
      Dsum (oddCubeFun d ⟨4 + u.val, by omega⟩) = Dsum (oddCubeFun d ⟨4 + v.val, by omega⟩) := fun u v ↦ by
    have h0 := hpsi_diff_d0 u v
    rw [hpd0_embO] at h0
    have h1 := (mul_eq_zero.mp h0).resolve_right hmd0_ne
    have h2 : Dsum (oddCubeFun d ⟨4 + u.val, by omega⟩ - oddCubeFun d ⟨4 + v.val, by omega⟩) = 0 :=
      (RingHom.injective embO) (by rw [map_zero]; exact h1)
    simp only [Dsum, pderivFrac_sub] at h2 ⊢; linear_combination h2
  -- On cube `4`, `oddCubeFun d 4 = d.Phi`, so `Dsum (oddCubeFun d 4) = (∂₄ + ∂₅ + ∂₆) F`!
  have hΦ4_eq : oddCubeFun d 4 = d.Phi := by
    have hren : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ evenSlots → rename (oddCubeMap 4) Q = Q := fun Q hQv ↦ by
      conv_rhs => rw [← aeval_X_left_apply Q]
      rw [rename_eq_aeval]
      refine aeval_congr_vars fun s hs ↦ ?_
      have : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
        have : s ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hQv hs; simp at this; tauto
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    simp only [oddCubeFun, ParityPencilData.Phi, show ¬((4 : Fin 8).val < 4) by decide,
      ↓reduceIte, hren d.A d.hA_vars, hren d.B d.hB_vars]
  have hDsum_const : ∃ κ : K, pderivFrac 4 F + pderivFrac 5 F + pderivFrac 6 F = algebraMap K (RatF (Fin 8) K) κ := by
    have hD4_eq : Dsum (oddCubeFun d 4) = pderivFrac 4 F + pderivFrac 5 F + pderivFrac 6 F := by
      have h7 : pderivFrac 7 (oddCubeFun d 4) = 0 := oddCubeFun_up_pderiv_off d 0 7 (by decide)
      rw [show Dsum (oddCubeFun d 4) = pderivFrac 4 (oddCubeFun d 4) + pderivFrac 5 (oddCubeFun d 4) +
          pderivFrac 6 (oddCubeFun d 4) + pderivFrac 7 (oddCubeFun d 4) from rfl, h7, add_zero, hΦ4_eq, hPhi]
      simp only [F, pderivFrac_add,
        pderivFrac_mobRat8_X0_free h₀ (by decide : (4 : Fin 8) ≠ 0),
        pderivFrac_mobRat8_X0_free h₀ (by decide : (5 : Fin 8) ≠ 0),
        pderivFrac_mobRat8_X0_free h₀ (by decide : (6 : Fin 8) ≠ 0), zero_add]
    rw [← hD4_eq]
    refine exists_eq_algebraMap_of_pderivFrac_eq_zero fun j ↦ ?_
    have hd_off : ∀ (u : Fin 4) (j : Fin 8), (∀ s ∈ evenSlots, oddCubeMap ⟨4 + u.val, by omega⟩ s ≠ j) →
        pderivFrac j (Dsum (oddCubeFun d ⟨4 + u.val, by omega⟩)) = 0 := fun u j hj ↦ by
      have h0 := oddCubeFun_up_pderiv_off d u j hj
      simp only [Dsum, pderivFrac_add]
      rw [pderivFrac_comm j 4, pderivFrac_comm j 5, pderivFrac_comm j 6, pderivFrac_comm j 7, h0]
      simp only [pderivFrac_zero, add_zero]
    have hD4_0 : pderivFrac 0 (Dsum (oddCubeFun d 4)) = 0 := by
      rw [hD4_eq]
      have hF0 : pderivFrac 0 F = 0 := by
        simp only [F, pderivFrac_div, pderivFrac_free_of_vars_sub3 hPe_v 0 (by decide),
          pderivFrac_free_of_vars_sub3 hQe_v 0 (by decide), zero_mul, mul_zero, sub_self, zero_div]
      rw [pderivFrac_add, pderivFrac_add, pderivFrac_comm 0 4, pderivFrac_comm 0 5, pderivFrac_comm 0 6,
        hF0, pderivFrac_zero, pderivFrac_zero, pderivFrac_zero, add_zero, add_zero]
    have h03 : Dsum (oddCubeFun d 4) = Dsum (oddCubeFun d 7) := hDsum_eq 0 3
    have h02 : Dsum (oddCubeFun d 4) = Dsum (oddCubeFun d 6) := hDsum_eq 0 2
    have h01 : Dsum (oddCubeFun d 4) = Dsum (oddCubeFun d 5) := hDsum_eq 0 1
    have hfin8 : ∀ x : Fin 8, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
    rcases hfin8 j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hD4_0
    · exact hd_off 0 1 (by decide)
    · exact hd_off 0 2 (by decide)
    · exact hd_off 0 3 (by decide)
    · rw [h03]; exact hd_off 3 4 (by decide)
    · rw [h02]; exact hd_off 2 5 (by decide)
    · rw [h01]; exact hd_off 1 6 (by decide)
    · exact hd_off 0 7 (by decide)
  obtain ⟨κ, hκ⟩ := hDsum_const
  -- Step 3: `Q_e ∣ (∂₄ + ∂₅ + ∂₆) Q_e` ⇒ `(∂₄ + ∂₅ + ∂₆) Q_e = 0` ⇒ `Q_e` linear with `q₄ + q₅ + q₆ = 0`!
  have hDF_pol : Q_e * (pderiv 4 P_e + pderiv 5 P_e + pderiv 6 P_e) -
      P_e * (pderiv 4 Q_e + pderiv 5 Q_e + pderiv 6 Q_e) = C κ * Q_e ^ 2 := by
    apply toRat_injective
    have hQ0 : toRat Q_e ≠ 0 := toRat_ne_zero_iff.mpr hQe_ne
    simp only [F, pderivFrac_div, pderivFrac_toRat] at hκ
    field_simp [hQ0] at hκ
    have htoC : toRat (C κ : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) κ := rfl
    simp only [toRat_sub, toRat_add, toRat_mul, map_pow, htoC]; linear_combination hκ
  have hDQe_zero : pderiv 4 Q_e + pderiv 5 Q_e + pderiv 6 Q_e = 0 := by
    have hdvd_mul : Q_e ∣ P_e * (pderiv 4 Q_e + pderiv 5 Q_e + pderiv 6 Q_e) :=
      ⟨pderiv 4 P_e + pderiv 5 P_e + pderiv 6 P_e - C κ * Q_e, by linear_combination -hDF_pol⟩
    have hdvd : Q_e ∣ pderiv 4 Q_e + pderiv 5 Q_e + pderiv 6 Q_e := hRP_e.symm.dvd_of_dvd_mul_left hdvd_mul
    by_contra hne
    obtain ⟨U, hU⟩ := hdvd
    have hU_ne : U ≠ 0 := fun h0 ↦ hne (by rw [hU, h0, mul_zero])
    have hlt : (pderiv 4 Q_e + pderiv 5 Q_e + pderiv 6 Q_e).totalDegree < Q_e.totalDegree := by
      have hpos : 0 < Q_e.totalDegree := Nat.pos_of_ne_zero fun h0 ↦ by
        have hC := totalDegree_eq_zero_iff_eq_C.mp h0
        rw [hC, pderiv_C, pderiv_C, pderiv_C, add_zero, add_zero] at hne; exact hne rfl
      have hle : ∀ v : Fin 8, (pderiv v Q_e).totalDegree < Q_e.totalDegree := fun v ↦ by
        by_cases hv : pderiv v Q_e = 0
        · rw [hv, totalDegree_zero]; exact hpos
        · exact totalDegree_pderiv_lt hv
      exact (totalDegree_add _ _).trans_lt (max_lt ((totalDegree_add _ _).trans_lt (max_lt (hle 4) (hle 5))) (hle 6))
    have hge : Q_e.totalDegree ≤ (pderiv 4 Q_e + pderiv 5 Q_e + pderiv 6 Q_e).totalDegree := by
      rw [hU, totalDegree_mul_eq_add hQe_ne hU_ne]; omega
    omega
  obtain ⟨q₀, q₄, q₅, q₆, hq_sum, hQe_eq⟩ := eq_linear_of_sum_pderiv_eq_C hQe_MA hQe_v (hDQe_zero.trans (map_zero C).symm)
  -- Step 4: Plug linear `Q_e` into `step4_c` and `step4_a` ⇒ `q₆ = 0` and `q₄ = 0`, hence `q₅ = 0`!
  obtain ⟨hstep4_c, hstep4_a, -⟩ := step4_oddTuple_pde d hirr hMA hvars hGA hr4 hPo_v hQo_v hQo_ne false hPsi
  simp only [Bool.false_eq_true, ↓reduceIte] at hstep4_c hstep4_a
  -- Express `Φ_c` (`c = 4, 5, 6, 7`) via `rename (oddCubeMap c)` of `H + P_e / Q_e`:
  let rn : Fin 4 → MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
    fun u ↦ rename (oddCubeMap ⟨4 + u.val, by omega⟩)
  have hQ_rn_ne : ∀ u : Fin 4, toRat (rn u Q_e) ≠ 0 := fun u ↦ by
    have hne : rn u Q_e ≠ 0 := fun h0 ↦ hQe_ne (by
      have hinj := oddCubeMap_up_injOn
      let f := oddCubeMap ⟨4 + u.val, by omega⟩
      let g : Fin 8 → Fin 8 := fun y ↦ if y = f 4 then 4 else if y = f 5 then 5 else if y = f 6 then 6 else 0
      have hgf : ∀ s ∈ ({4, 5, 6} : Finset (Fin 8)), g (f s) = s := fun s hs ↦ by
        have : s = 4 ∨ s = 5 ∨ s = 6 := by simp at hs; tauto
        rcases this with rfl | rfl | rfl
        · simp [g]
        · simp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj u 5 (by decide) 4 (by decide) h) (by decide)), ite_true]
        · simp only [g]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj u 6 (by decide) 4 (by decide) h) (by decide)),
            ite_eq_right_iff.mpr (fun h ↦ absurd (hinj u 6 (by decide) 5 (by decide) h) (by decide)), ite_true]
      have hcomp := congrArg (rename g) h0; rw [map_zero, rename_rename] at hcomp
      have hid : rename (g ∘ f) Q_e = Q_e := by
        conv_rhs => rw [← aeval_X_left_apply Q_e]
        rw [rename_eq_aeval]
        exact aeval_congr_vars fun s hs ↦ by simp only [Function.comp_apply, hgf s (hQe_v hs)]
      rwa [hid] at hcomp)
    exact toRat_ne_zero_iff.mpr hne
  have hΦ_rn : ∀ u : Fin 4,
      oddCubeFun d ⟨4 + u.val, by omega⟩ =
        mobRat8 h₀ (toRat (X (oddCubeMap ⟨4 + u.val, by omega⟩ 0))) + toRat (rn u P_e) / toRat (rn u Q_e) := by
    intro u
    have hpolE : (C h₀.2.2.1 * X 0 + C h₀.2.2.2) * Q_e * d.A =
        ((C h₀.1 * X 0 + C h₀.2.1) * Q_e + (C h₀.2.2.1 * X 0 + C h₀.2.2.2) * P_e) * d.B := by
      apply toRat_injective
      have hB0 : toRat d.B ≠ 0 := toRat_ne_zero_iff.mpr (d.B_ne_zero hirr hvars)
      have hQ0 : toRat Q_e ≠ 0 := toRat_ne_zero_iff.mpr hQe_ne
      have hden0 : algebraMap K (RatF (Fin 8) K) h₀.2.2.1 * toRat (X 0) + algebraMap K (RatF (Fin 8) K) h₀.2.2.2 ≠ 0 := by
        intro h0
        have hp : C h₀.2.2.1 * X 0 + C h₀.2.2.2 = (0 : MvPolynomial (Fin 8) K) :=
          toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero]; exact h0)
        have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hp
        have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (1 : K))) hp
        simp at e0 e1; exact hh₀ (by simp [gdet, e0, show h₀.2.2.1 = 0 by linear_combination e1 - e0])
      have hden0' : toRat (X 0) * algebraMap K (RatF (Fin 8) K) h₀.2.2.1 +
          algebraMap K (RatF (Fin 8) K) h₀.2.2.2 ≠ 0 := by rwa [mul_comm]
      simp only [ParityPencilData.Phi, mobRat8] at hPhi
      field_simp [hB0, hQ0, hden0, hden0'] at hPhi
      have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
      simp only [toRat_add, toRat_mul, htoC]; linear_combination hPhi
    have hrn := congrArg (toRat ∘ rn u) hpolE
    have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
    simp only [Function.comp_apply, rn, map_add, map_mul, rename_C, rename_X, htoC] at hrn
    have hB_rn : toRat (rn u d.B) ≠ 0 := fun h0 ↦
      oddCubeFun_up_pderiv_ne d hirr hvars u 0 (by decide) (by
        rw [oddCubeFun_up_pderiv d u 0 (by decide)]; simp only [rn] at h0; rw [h0, zero_pow (by norm_num), div_zero])
    have hden_u : algebraMap K (RatF (Fin 8) K) h₀.2.2.1 * toRat (X (oddCubeMap ⟨4 + u.val, by omega⟩ 0)) +
        algebraMap K (RatF (Fin 8) K) h₀.2.2.2 ≠ 0 := by
      intro h0
      have hp : C h₀.2.2.1 * X (oddCubeMap ⟨4 + u.val, by omega⟩ 0) + C h₀.2.2.2 = (0 : MvPolynomial (Fin 8) K) :=
        toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero, htoC, htoC]; exact h0)
      have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hp
      have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (1 : K))) hp
      simp at e0 e1; exact hh₀ (by simp [gdet, e0, show h₀.2.2.1 = 0 by linear_combination e1 - e0])
    have hden_u' : toRat (X (oddCubeMap ⟨4 + u.val, by omega⟩ 0)) * algebraMap K (RatF (Fin 8) K) h₀.2.2.1 +
        algebraMap K (RatF (Fin 8) K) h₀.2.2.2 ≠ 0 := by rwa [mul_comm]
    have hnotlt : ¬ (4 + u.val < 4) := by omega
    simp only [oddCubeFun, hnotlt, ↓reduceIte, mobRat8]
    change toRat (rn u d.A) / toRat (rn u d.B) = _
    field_simp [hB_rn, hQ_rn_ne u, hden_u, hden_u']; linear_combination hrn
  -- Wronskians `W₆ = Q_e ∂₆ P_e - P_e ∂₆ Q_e` (free of `X 6`) and `W₄ = Q_e ∂₄ P_e - P_e ∂₄ Q_e` (free of `X 4`):
  let W₆ : MvPolynomial (Fin 8) K := Q_e * pderiv 6 P_e - P_e * pderiv 6 Q_e
  let W₄ : MvPolynomial (Fin 8) K := Q_e * pderiv 4 P_e - P_e * pderiv 4 Q_e
  have hW6_v : W₆.vars ⊆ {4, 5} := by
    have h6_not : (6 : Fin 8) ∉ W₆.vars := by
      rw [mem_vars_iff_degreeOf_ne_zero]; push Not
      have hpd6 : pderiv 6 W₆ = 0 := by
        simp only [W₆, map_sub, Derivation.leibniz, smul_eq_mul,
          pderiv_pderiv_eq_zero_of_deg_le_one (hPe_MA 6),
          pderiv_pderiv_eq_zero_of_deg_le_one (hQe_MA 6), mul_zero]; ring
      exact degreeOf_eq_zero_of_pderiv_eq_zero hpd6
    intro v hv
    have hv3 : v ∈ ({4, 5, 6} : Finset (Fin 8)) := by
      classical
      exact ((vars_sub_subset _).trans (union_subset
        ((vars_mul _ _).trans (union_subset hQe_v ((vars_pderiv_subset _ _).trans hPe_v)))
        ((vars_mul _ _).trans (union_subset hPe_v ((vars_pderiv_subset _ _).trans hQe_v))))) hv
    have hv6 : v ≠ 6 := fun h ↦ h6_not (h ▸ hv)
    simp at hv3 ⊢; tauto
  have hW4_v : W₄.vars ⊆ {5, 6} := by
    have h4_not : (4 : Fin 8) ∉ W₄.vars := by
      rw [mem_vars_iff_degreeOf_ne_zero]; push Not
      have hpd4 : pderiv 4 W₄ = 0 := by
        simp only [W₄, map_sub, Derivation.leibniz, smul_eq_mul,
          pderiv_pderiv_eq_zero_of_deg_le_one (hPe_MA 4),
          pderiv_pderiv_eq_zero_of_deg_le_one (hQe_MA 4), mul_zero]; ring
      exact degreeOf_eq_zero_of_pderiv_eq_zero hpd4
    intro v hv
    have hv3 : v ∈ ({4, 5, 6} : Finset (Fin 8)) := by
      classical
      exact ((vars_sub_subset _).trans (union_subset
        ((vars_mul _ _).trans (union_subset hQe_v ((vars_pderiv_subset _ _).trans hPe_v)))
        ((vars_mul _ _).trans (union_subset hPe_v ((vars_pderiv_subset _ _).trans hQe_v))))) hv
    have hv4 : v ≠ 4 := fun h ↦ h4_not (h ▸ hv)
    simp at hv3 ⊢; tauto
  -- Express `L₄, L₅, M₆, M₇` via `W₆, W₄` and `rn u Q_e`:
  have hpd_mob_free : ∀ (u : Fin 4) (j : Fin 8), j ≠ oddCubeMap ⟨4 + u.val, by omega⟩ 0 →
      pderivFrac j (mobRat8 h₀ (toRat (X (oddCubeMap ⟨4 + u.val, by omega⟩ 0)))) = 0 := fun u j hj ↦ by
    simp only [mobRat8, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
      pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hj.symm, toRat_zero,
      zero_mul, mul_zero, add_zero, sub_self, zero_div]
  have hL4_eq : pderivFrac 6 (oddCubeFun d 4) = toRat (rn 0 W₆) / toRat (rn 0 Q_e) ^ 2 := by
    have h4 : oddCubeFun d 4 = mobRat8 h₀ (toRat (X (oddCubeMap 4 0))) + toRat (rn 0 P_e) / toRat (rn 0 Q_e) := hΦ_rn 0
    have hm0 : pderivFrac 6 (mobRat8 h₀ (toRat (X (oddCubeMap 4 0)))) = 0 := hpd_mob_free 0 6 (by decide)
    rw [h4, pderivFrac_add, hm0, zero_add, pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat]
    have hpP : pderiv 6 (rn 0 P_e) = rn 0 (pderiv 6 P_e) :=
      pderivFrac_rename_oddCubeMap_up 0 6 (by decide) P_e (hPe_v.trans (by decide))
    have hpQ : pderiv 6 (rn 0 Q_e) = rn 0 (pderiv 6 Q_e) :=
      pderivFrac_rename_oddCubeMap_up 0 6 (by decide) Q_e (hQe_v.trans (by decide))
    rw [hpP, hpQ]; simp only [W₆, map_sub, map_mul]; ring
  have hL5_eq : pderivFrac 7 (oddCubeFun d 5) = toRat (rn 1 W₆) / toRat (rn 1 Q_e) ^ 2 := by
    have h5 : oddCubeFun d 5 = mobRat8 h₀ (toRat (X (oddCubeMap 5 0))) + toRat (rn 1 P_e) / toRat (rn 1 Q_e) := hΦ_rn 1
    have hm1 : pderivFrac 7 (mobRat8 h₀ (toRat (X (oddCubeMap 5 0)))) = 0 := hpd_mob_free 1 7 (by decide)
    rw [h5, pderivFrac_add, hm1, zero_add, pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat]
    have hpP : pderiv 7 (rn 1 P_e) = rn 1 (pderiv 6 P_e) :=
      pderivFrac_rename_oddCubeMap_up 1 6 (by decide) P_e (hPe_v.trans (by decide))
    have hpQ : pderiv 7 (rn 1 Q_e) = rn 1 (pderiv 6 Q_e) :=
      pderivFrac_rename_oddCubeMap_up 1 6 (by decide) Q_e (hQe_v.trans (by decide))
    rw [hpP, hpQ]; simp only [W₆, map_sub, map_mul]; ring
  have hM6_eq : pderivFrac 4 (oddCubeFun d 6) = toRat (rn 2 W₄) / toRat (rn 2 Q_e) ^ 2 := by
    have h6 : oddCubeFun d 6 = mobRat8 h₀ (toRat (X (oddCubeMap 6 0))) + toRat (rn 2 P_e) / toRat (rn 2 Q_e) := hΦ_rn 2
    have hm2 : pderivFrac 4 (mobRat8 h₀ (toRat (X (oddCubeMap 6 0)))) = 0 := hpd_mob_free 2 4 (by decide)
    rw [h6, pderivFrac_add, hm2, zero_add, pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat]
    have hpP : pderiv 4 (rn 2 P_e) = rn 2 (pderiv 4 P_e) :=
      pderivFrac_rename_oddCubeMap_up 2 4 (by decide) P_e (hPe_v.trans (by decide))
    have hpQ : pderiv 4 (rn 2 Q_e) = rn 2 (pderiv 4 Q_e) :=
      pderivFrac_rename_oddCubeMap_up 2 4 (by decide) Q_e (hQe_v.trans (by decide))
    rw [hpP, hpQ]; simp only [W₄, map_sub, map_mul]; ring
  have hM7_eq : pderivFrac 5 (oddCubeFun d 7) = toRat (rn 3 W₄) / toRat (rn 3 Q_e) ^ 2 := by
    have h7 : oddCubeFun d 7 = mobRat8 h₀ (toRat (X (oddCubeMap 7 0))) + toRat (rn 3 P_e) / toRat (rn 3 Q_e) := hΦ_rn 3
    have hm3 : pderivFrac 5 (mobRat8 h₀ (toRat (X (oddCubeMap 7 0)))) = 0 := hpd_mob_free 3 5 (by decide)
    rw [h7, pderivFrac_add, hm3, zero_add, pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat]
    have hpP : pderiv 5 (rn 3 P_e) = rn 3 (pderiv 4 P_e) :=
      pderivFrac_rename_oddCubeMap_up 3 4 (by decide) P_e (hPe_v.trans (by decide))
    have hpQ : pderiv 5 (rn 3 Q_e) = rn 3 (pderiv 4 Q_e) :=
      pderivFrac_rename_oddCubeMap_up 3 4 (by decide) Q_e (hQe_v.trans (by decide))
    rw [hpP, hpQ]; simp only [W₄, map_sub, map_mul]; ring
  -- `rn 0 W₆ = rn 1 W₆` (both fix `{4, 5}`) and `rn 2 W₄ = rn 3 W₄` (both send `5 ↦ 6, 6 ↦ 7`)!
  have hW6_eq : rn 0 W₆ = rn 1 W₆ := by
    simp only [rn, rename_eq_aeval]
    refine aeval_congr_vars fun s hs ↦ ?_
    have : s = 4 ∨ s = 5 := by have := hW6_v hs; simp at this; tauto
    simp only [Function.comp_apply]
    exact congrArg X (by rcases this with rfl | rfl <;> decide)
  have hW4_eq : rn 2 W₄ = rn 3 W₄ := by
    simp only [rn, rename_eq_aeval]
    refine aeval_congr_vars fun s hs ↦ ?_
    have : s = 5 ∨ s = 6 := by have := hW4_v hs; simp at this; tauto
    simp only [Function.comp_apply]
    exact congrArg X (by rcases this with rfl | rfl <;> decide)
  have hW6_ne : toRat (rn 0 W₆) ≠ 0 := fun h0 ↦
    oddCubeFun_up_pderiv_ne d hirr hvars 0 6 (by decide) (by
      change pderivFrac 6 (oddCubeFun d 4) = 0; rw [hL4_eq, h0, zero_div])
  have hW4_ne : toRat (rn 2 W₄) ≠ 0 := fun h0 ↦
    oddCubeFun_up_pderiv_ne d hirr hvars 2 4 (by decide) (by
      change pderivFrac 4 (oddCubeFun d 6) = 0; rw [hM6_eq, h0, zero_div])
  have hL_ratio : pderivFrac 7 (oddCubeFun d 5) / pderivFrac 6 (oddCubeFun d 4) =
      toRat (rn 0 Q_e) ^ 2 / toRat (rn 1 Q_e) ^ 2 := by
    rw [hL5_eq, hL4_eq, ← hW6_eq]; field_simp [hW6_ne, hQ_rn_ne 0, hQ_rn_ne 1]
  have hM_ratio : pderivFrac 5 (oddCubeFun d 7) / pderivFrac 4 (oddCubeFun d 6) =
      toRat (rn 2 Q_e) ^ 2 / toRat (rn 3 Q_e) ^ 2 := by
    rw [hM7_eq, hM6_eq, ← hW4_eq]; field_simp [hW4_ne, hQ_rn_ne 2, hQ_rn_ne 3]
  -- Explicit linear formulas for `rn u Q_e`:
  have hQ_rn : ∀ u : Fin 4, rn u Q_e =
      C q₀ + C q₄ * X (oddCubeMap ⟨4 + u.val, by omega⟩ 4) +
      C q₅ * X (oddCubeMap ⟨4 + u.val, by omega⟩ 5) + C q₆ * X (oddCubeMap ⟨4 + u.val, by omega⟩ 6) := fun u ↦ by
    simp only [rn, hQe_eq, map_add, map_mul, rename_C, rename_X]
  have hpdQ : ∀ (u : Fin 4) (j : Fin 8),
      pderivFrac j (toRat (rn u Q_e)) =
        (if oddCubeMap ⟨4 + u.val, by omega⟩ 4 = j then algebraMap K (RatF (Fin 8) K) q₄ else 0) +
        (if oddCubeMap ⟨4 + u.val, by omega⟩ 5 = j then algebraMap K (RatF (Fin 8) K) q₅ else 0) +
        (if oddCubeMap ⟨4 + u.val, by omega⟩ 6 = j then algebraMap K (RatF (Fin 8) K) q₆ else 0) := fun u j ↦ by
    rw [hQ_rn u, pderivFrac_toRat]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X,
      Pi.single_apply, mul_zero, zero_add, add_zero, toRat_mul, toRat_C_eq]
    split_ifs <;> simp
  have hQ0_val : rn 0 Q_e = C q₀ + C q₄ * X 4 + C q₅ * X 5 + C q₆ * X 6 := hQ_rn 0
  have hQ1_val : rn 1 Q_e = C q₀ + C q₄ * X 4 + C q₅ * X 5 + C q₆ * X 7 := hQ_rn 1
  have hQ2_val : rn 2 Q_e = C q₀ + C q₄ * X 4 + C q₅ * X 6 + C q₆ * X 7 := hQ_rn 2
  have hQ3_val : rn 3 Q_e = C q₀ + C q₄ * X 5 + C q₅ * X 6 + C q₆ * X 7 := hQ_rn 3
  -- From `hstep4_c`, get `q₆ = 0`:
  have hq6 : q₆ = 0 := by
    rw [hL_ratio, hM6_eq, hM7_eq, ← hW4_eq] at hstep4_c
    have h4Q0 : pderivFrac 4 (toRat (rn 0 Q_e)) = algebraMap K _ q₄ := by
      have h := hpdQ 0 4; change _ = (if (4 : Fin 8) = 4 then _ else 0) + (if (5 : Fin 8) = 4 then _ else 0) + (if (6 : Fin 8) = 4 then _ else 0) at h; simpa using h
    have h4Q1 : pderivFrac 4 (toRat (rn 1 Q_e)) = algebraMap K _ q₄ := by
      have h := hpdQ 1 4; change _ = (if (4 : Fin 8) = 4 then _ else 0) + (if (5 : Fin 8) = 4 then _ else 0) + (if (7 : Fin 8) = 4 then _ else 0) at h; simpa using h
    have h5Q0 : pderivFrac 5 (toRat (rn 0 Q_e)) = algebraMap K _ q₅ := by
      have h := hpdQ 0 5; change _ = (if (4 : Fin 8) = 5 then _ else 0) + (if (5 : Fin 8) = 5 then _ else 0) + (if (6 : Fin 8) = 5 then _ else 0) at h; simpa using h
    have h5Q1 : pderivFrac 5 (toRat (rn 1 Q_e)) = algebraMap K _ q₅ := by
      have h := hpdQ 1 5; change _ = (if (4 : Fin 8) = 5 then _ else 0) + (if (5 : Fin 8) = 5 then _ else 0) + (if (7 : Fin 8) = 5 then _ else 0) at h; simpa using h
    have hQdiff : toRat (rn 1 Q_e) - toRat (rn 0 Q_e) = algebraMap K _ q₆ * (toRat (X 7) - toRat (X 6)) := by
      rw [hQ0_val, hQ1_val]; simp only [toRat_add, toRat_mul, toRat_C_eq]; ring
    have hfac : (2 * toRat (rn 0 Q_e) * toRat (rn 2 W₄) * algebraMap K _ q₆ * (toRat (X 7) - toRat (X 6))) *
        (algebraMap K _ q₄ * toRat (rn 2 Q_e) ^ 2 + algebraMap K _ q₅ * toRat (rn 3 Q_e) ^ 2) = 0 := by
      simp only [pderivFrac_div, sq, pderivFrac_mul, h4Q0, h4Q1, h5Q0, h5Q1] at hstep4_c
      field_simp [hQ_rn_ne 0, hQ_rn_ne 1, hQ_rn_ne 2, hQ_rn_ne 3] at hstep4_c
      linear_combination hstep4_c -
        2 * toRat (rn 0 Q_e) * toRat (rn 2 W₄) *
          (algebraMap K _ q₄ * toRat (rn 2 Q_e) ^ 2 + algebraMap K _ q₅ * toRat (rn 3 Q_e) ^ 2) * hQdiff
    have hX76 : toRat (X 7 : MvPolynomial (Fin 8) K) - toRat (X 6) ≠ 0 := fun h0 ↦ by
      have hp : X 7 - X 6 = (0 : MvPolynomial (Fin 8) K) := toRat_injective (by simpa [toRat_sub] using h0)
      have e := congrArg (MvPolynomial.eval (fun i : Fin 8 ↦ if i = 7 then (1 : K) else 0)) hp
      simp at e
    by_contra hq6_ne
    have hsumQ : algebraMap K _ q₄ * toRat (rn 2 Q_e) ^ 2 + algebraMap K _ q₅ * toRat (rn 3 Q_e) ^ 2 = 0 :=
      (mul_eq_zero.mp hfac).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hQ_rn_ne 0)) hW4_ne)
          ((map_ne_zero _).mpr hq6_ne)) hX76)
    have hpol : C q₄ * (rn 2 Q_e) ^ 2 + C q₅ * (rn 3 Q_e) ^ 2 = 0 :=
      toRat_injective (by simpa only [toRat_add, toRat_mul, map_pow, toRat_zero, toRat_C_eq] using hsumQ)
    -- Specialize `X 5 := X 4`: `rn 2 Q_e` and `rn 3 Q_e` coincide, giving `(q₄ + q₅) * (rn 2 Q_e)^2 = 0`!
    have hsp := congrArg (aeval (fun i : Fin 8 ↦ if i = 5 then (X 4 : MvPolynomial (Fin 8) K) else X i)) hpol
    have hmatch : aeval (fun i : Fin 8 ↦ if i = 5 then (X 4 : MvPolynomial (Fin 8) K) else X i) (rn 3 Q_e) = rn 2 Q_e := by
      rw [hQ2_val, hQ3_val]; simp
    have hfix : aeval (fun i : Fin 8 ↦ if i = 5 then (X 4 : MvPolynomial (Fin 8) K) else X i) (rn 2 Q_e) = rn 2 Q_e := by
      rw [hQ2_val]; simp
    simp only [map_add, map_mul, map_pow, aeval_C, MvPolynomial.algebraMap_eq, hmatch, hfix, map_zero] at hsp
    have hmul : C (q₄ + q₅) * (rn 2 Q_e) ^ 2 = 0 := by rw [map_add]; linear_combination hsp
    have hq45 : q₄ + q₅ = 0 := C_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right
      (pow_ne_zero 2 (toRat_ne_zero_iff.mp (hQ_rn_ne 2))))
    exact hq6_ne (by linear_combination hq_sum - hq45)
  -- Symmetrically, from `hstep4_a`, get `q₄ = 0`:
  have hq4 : q₄ = 0 := by
    rw [hM_ratio, hL4_eq, hL5_eq, ← hW6_eq] at hstep4_a
    have h6Q2 : pderivFrac 6 (toRat (rn 2 Q_e)) = algebraMap K _ q₅ := by
      have h := hpdQ 2 6; change _ = (if (4 : Fin 8) = 6 then _ else 0) + (if (6 : Fin 8) = 6 then _ else 0) + (if (7 : Fin 8) = 6 then _ else 0) at h; simpa using h
    have h6Q3 : pderivFrac 6 (toRat (rn 3 Q_e)) = algebraMap K _ q₅ := by
      have h := hpdQ 3 6; change _ = (if (5 : Fin 8) = 6 then _ else 0) + (if (6 : Fin 8) = 6 then _ else 0) + (if (7 : Fin 8) = 6 then _ else 0) at h; simpa using h
    have h7Q2 : pderivFrac 7 (toRat (rn 2 Q_e)) = algebraMap K _ q₆ := by
      have h := hpdQ 2 7; change _ = (if (4 : Fin 8) = 7 then _ else 0) + (if (6 : Fin 8) = 7 then _ else 0) + (if (7 : Fin 8) = 7 then _ else 0) at h; simpa using h
    have h7Q3 : pderivFrac 7 (toRat (rn 3 Q_e)) = algebraMap K _ q₆ := by
      have h := hpdQ 3 7; change _ = (if (5 : Fin 8) = 7 then _ else 0) + (if (6 : Fin 8) = 7 then _ else 0) + (if (7 : Fin 8) = 7 then _ else 0) at h; simpa using h
    have hQdiff : toRat (rn 3 Q_e) - toRat (rn 2 Q_e) = algebraMap K _ q₄ * (toRat (X 5) - toRat (X 4)) := by
      rw [hQ2_val, hQ3_val]; simp only [toRat_add, toRat_mul, toRat_C_eq]; ring
    have hfac : (2 * toRat (rn 2 Q_e) * toRat (rn 0 W₆) * algebraMap K _ q₄ * (toRat (X 5) - toRat (X 4))) *
        (algebraMap K _ q₅ * toRat (rn 0 Q_e) ^ 2 + algebraMap K _ q₆ * toRat (rn 1 Q_e) ^ 2) = 0 := by
      simp only [pderivFrac_div, sq, pderivFrac_mul, h6Q2, h6Q3, h7Q2, h7Q3] at hstep4_a
      field_simp [hQ_rn_ne 0, hQ_rn_ne 1, hQ_rn_ne 2, hQ_rn_ne 3] at hstep4_a
      linear_combination hstep4_a -
        2 * toRat (rn 2 Q_e) * toRat (rn 0 W₆) *
          (algebraMap K _ q₅ * toRat (rn 0 Q_e) ^ 2 + algebraMap K _ q₆ * toRat (rn 1 Q_e) ^ 2) * hQdiff
    have hX54 : toRat (X 5 : MvPolynomial (Fin 8) K) - toRat (X 4) ≠ 0 := fun h0 ↦ by
      have hp : X 5 - X 4 = (0 : MvPolynomial (Fin 8) K) := toRat_injective (by simpa [toRat_sub] using h0)
      have e := congrArg (MvPolynomial.eval (fun i : Fin 8 ↦ if i = 5 then (1 : K) else 0)) hp
      simp at e
    by_contra hq4_ne
    have hsumQ : algebraMap K _ q₅ * toRat (rn 0 Q_e) ^ 2 + algebraMap K _ q₆ * toRat (rn 1 Q_e) ^ 2 = 0 :=
      (mul_eq_zero.mp hfac).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hQ_rn_ne 2)) hW6_ne)
          ((map_ne_zero _).mpr hq4_ne)) hX54)
    rw [hq6, map_zero, zero_mul, add_zero] at hsumQ
    have hq5 : q₅ = 0 := (algebraMap K (RatF (Fin 8) K)).injective
      (((mul_eq_zero.mp hsumQ).resolve_right (pow_ne_zero 2 (hQ_rn_ne 0))).trans (map_zero _).symm)
    exact hq4_ne (by linear_combination hq_sum - hq5 - hq6)
  have hq5 : q₅ = 0 := by linear_combination hq_sum - hq4 - hq6
  have hQe_C : Q_e = C q₀ := by rw [hQe_eq, hq4, hq5, hq6]; simp
  have hq0_ne : q₀ ≠ 0 := fun h0 ↦ hQe_ne (by rw [hQe_C, h0, map_zero])
  -- Step 5: `Q_e = C q₀` ⇒ `(∂₄ + ∂₅ + ∂₆) P_e = C (κ * q₀)` ⇒ `F = c₀ + c₄ X₄ + c₅ X₅ + c₆ X₆` is LINEAR!
  have hDPe : pderiv 4 P_e + pderiv 5 P_e + pderiv 6 P_e = C (κ * q₀) := by
    rw [hDQe_zero, mul_zero, sub_zero, hQe_C] at hDF_pol
    apply mul_left_cancel₀ (C_ne_zero.mpr hq0_ne)
    rw [hDF_pol, map_mul]; ring
  obtain ⟨p₀, p₄, p₅, p₆, -, hPe_eq⟩ := eq_linear_of_sum_pderiv_eq_C hPe_MA hPe_v hDPe
  let c₀ := p₀ / q₀; let c₄ := p₄ / q₀; let c₅ := p₅ / q₀; let c₆ := p₆ / q₀
  have hF_lin : F = algebraMap K _ c₀ + algebraMap K _ c₄ * toRat (X 4) +
      algebraMap K _ c₅ * toRat (X 5) + algebraMap K _ c₆ * toRat (X 6) := by
    simp only [F, hPe_eq, hQe_C, c₀, c₄, c₅, c₆, toRat_add, toRat_mul, toRat_C_eq, map_div₀]
    field_simp [(map_ne_zero (algebraMap K (RatF (Fin 8) K))).mpr hq0_ne]
  exact irrClass_of_add_add_lin d hirr hMA hvars hGA h₀ hh₀ P_e Q_e P_o Q_o hPo_v hQo_v hQo_ne hPhi hPsi hinjO p₀ p₄ p₅ p₆ q₀ hq0_ne hPe_eq hQe_C hlo_sol hodd_up hΦ_rn

end ParityRank2Pivot1Proof

open ParityRank2Pivot1Proof

/-! ## 6. Master Case 1 Theorem (`irrClass_of_isPivotRank1`) -/

set_option maxHeartbeats 1600000 in
/-- **Theorem 5 (`irrClass_of_isPivotRank1`)**:
Every irreducible, full-support, multi-affine generically agreeing parity-rank-2 rule `P` with
`d.IsLowerRank4`, `d.revData.IsLowerRank4`, `d.IsPivotRank1`, and `d.revData.IsPivotRank1`
over `[IsAlgClosed K] [CharZero K]` lies in `IrrClass P`! -/
theorem irrClass_of_isPivotRank1 [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (hr4 : d.IsLowerRank4) (hr4_rev : d.revData.IsLowerRank4)
    (hp1 : d.IsPivotRank1) (hp1_rev : d.revData.IsPivotRank1) :
    IrrClass P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  -- Step 1: Apply `exists_sep_form_of_isPivotRank1` to BOTH `d` and `d.revData`!
  obtain ⟨g_e, h₀, P_e, Q_e, hge, hh₀, hPe_MA, hQe_MA, hPe_v, hQe_v, hQe_ne, -, hPhi_sep⟩ :=
    exists_sep_form_of_isPivotRank1 d hirr hMA hvars hGA hr4 hr4_rev hp1
  have hrev_irr : Irreducible (revPoly P) := irreducible_revPoly hirr
  have hrev_MA : PolyMA (revPoly P) := polyMA_revPoly hMA
  have hrev_vars : (revPoly P).vars = Finset.univ := vars_revPoly_eq_univ hvars
  have hrev_GA : GenericAgree (evalP (revPoly P)) := (genericAgree_revPoly_iff hirr hMA hvars).mpr hGA
  have hr4_rev2 : d.revData.revData.IsLowerRank4 := by
    -- `d.revData.revData.Phi = d.Phi`!
    intro ⟨lam, ⟨ℓ₀, hℓ₀⟩, hsum⟩; apply hr4
    refine ⟨lam, ⟨ℓ₀, hℓ₀⟩, fun j ↦ ?_⟩
    have hphi_eq : ∀ ℓ : Fin 4, d.revData.revData.lowerPhi ℓ = d.lowerPhi ℓ := fun ℓ ↦ by
      have hneg : ∀ Q : MvPolynomial (Fin 8) K, revPoly (-revPoly Q) = -Q := fun Q ↦ by
        simp only [revPoly, map_neg]; exact congrArg Neg.neg (revPoly_revPoly Q)
      simp only [ParityPencilData.lowerPhi, ParityPencilData.phiCube, ParityPencilData.revData,
        revPoly_revPoly, hneg, map_neg, neg_div_neg_eq]
    simpa only [ParityPencilData.lowerJac, hphi_eq] using hsum j
  obtain ⟨g_o, h₇, P_o_raw, Q_o_raw, hgo, hh₇, hPo_raw_MA, hQo_raw_MA, hPo_raw_v, hQo_raw_v, hQo_raw_ne, -, hPsi_raw_sep⟩ :=
    exists_sep_form_of_isPivotRank1 d.revData hrev_irr hrev_MA hrev_vars hrev_GA hr4_rev hr4_rev2 hp1_rev
  -- Transport `hPsi_raw_sep` back via `revPerm` to `(d.gl2Change g_o).Psi`!
  let P_o := rename Fin.rev P_o_raw
  let Q_o := rename Fin.rev Q_o_raw
  have hPo_MA : PolyMA P_o := polyMA_revPoly hPo_raw_MA
  have hQo_MA : PolyMA Q_o := polyMA_revPoly hQo_raw_MA
  have hPo_v : P_o.vars ⊆ {1, 2, 3} := fun v hv ↦ by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hv)
    have : s = 4 ∨ s = 5 ∨ s = 6 := by have := hPo_raw_v hs; simp at this; tauto
    rcases this with rfl | rfl | rfl <;> decide
  have hQo_v : Q_o.vars ⊆ {1, 2, 3} := fun v hv ↦ by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hv)
    have : s = 4 ∨ s = 5 ∨ s = 6 := by have := hQo_raw_v hs; simp at this; tauto
    rcases this with rfl | rfl | rfl <;> decide
  have hQo_ne : Q_o ≠ 0 := fun h0 ↦ hQo_raw_ne (by
    have := congrArg (rename (R := K) Fin.rev) h0; rwa [rename_rename, show Fin.rev ∘ Fin.rev = id from funext Fin.rev_rev, rename_id, map_zero] at this)
  have hPsi1_sep : (d.gl2Change g_o).Psi = mobRat8 h₇ (toRat (X 7)) + toRat P_o / toRat Q_o ∨
      (P_o ≠ 0 ∧ (d.gl2Change g_o).Psi = mobRat8 h₇ (toRat (X 7)) * (toRat P_o / toRat Q_o)) := by
    have hlink : ratPerm1 Fin.revPerm ((d.revData.gl2Change g_o).Phi) = (d.gl2Change g_o).Psi := by
      rw [gl2Change_Phi d.revData hrev_irr hrev_vars, revData_Phi_eq, ratPerm1_mobRat8,
        ratPerm1_revPerm_inv, gl2Change_Psi d hirr hvars]
    have hX0 : ratPerm1 (K := K) Fin.revPerm (toRat (X (0 : Fin 8))) = toRat (X 7) := by rw [ratPerm1_toRat, rename_X]; rfl
    rcases hPsi_raw_sep with hAdd | ⟨hPo_raw_ne, hMul⟩
    · left; rw [← hlink, hAdd, map_add, ratPerm1_mobRat8, hX0, map_div₀, ratPerm1_toRat, ratPerm1_toRat]; rfl
    · right
      refine ⟨fun h0 ↦ hPo_raw_ne (by
        have := congrArg (rename (R := K) Fin.rev) h0
        rwa [rename_rename, show Fin.rev ∘ Fin.rev = id from funext Fin.rev_rev, rename_id, map_zero] at this), ?_⟩
      rw [← hlink, hMul, map_mul, ratPerm1_mobRat8, hX0, map_div₀, ratPerm1_toRat, ratPerm1_toRat]; rfl
  -- Step 2: Move to `d₁ := d.gl2Change g_o` (for `P₁ = C (gdet g_o) * P`), then pull back by `g := gadj h₇`!
  let P₁ := C (gdet g_o) * P
  let d₁ := d.gl2Change g_o
  have hirr₁ : Irreducible P₁ := irreducible_C_mul hirr hgo
  have hMA₁ : PolyMA P₁ := fun v ↦ (degreeOf_C_mul_le _ _ _).trans (hMA v)
  have hvars₁ : P₁.vars = Finset.univ := by ext v; rw [vars_C_mul_eq hgo, hvars]
  have hGA₁ : GenericAgree (evalP P₁) := (genericAgree_C_mul_iff hMA hgo).mpr hGA
  have hr4₁ : d₁.IsLowerRank4 := isLowerRank4_gl2Change d hirr hvars hgo hr4
  let m := gmul g_o (gadj g_e)
  have hm : gdet m ≠ 0 := by rw [gdet_gmul, gdet_gadj]; exact mul_ne_zero hgo hge
  have hPhi1_sep : d₁.Phi = mobRat8 m (mobRat8 h₀ (toRat (X 0)) + toRat P_e / toRat Q_e) ∨
      (P_e ≠ 0 ∧ d₁.Phi = mobRat8 m (mobRat8 h₀ (toRat (X 0)) * (toRat P_e / toRat Q_e))) := by
    have hlink : d₁.Phi = mobRat8 m ((d.gl2Change g_e).Phi) := by
      rw [gl2Change_Phi d hirr hvars, gl2Change_Phi d hirr hvars]
      have hden_ge : algebraMap K (RatF (Fin 8) K) g_e.2.2.1 * d.Phi + algebraMap K _ g_e.2.2.2 ≠ 0 :=
        mobRat8_den_ne_of_nonconst hge (d.pderivFrac_Phi_ne_zero hirr hvars (by decide))
      have hden_adj : algebraMap K (RatF (Fin 8) K) (gadj g_e).2.2.1 * mobRat8 g_e d.Phi +
          algebraMap K _ (gadj g_e).2.2.2 ≠ 0 :=
        mobRat8_den_ne_of_nonconst (by rwa [gdet_gadj]) (by
          rw [← gl2Change_Phi d hirr hvars]
          exact (d.gl2Change g_e).pderivFrac_Phi_ne_zero (irreducible_C_mul hirr hge)
            (by ext v; rw [vars_C_mul_eq hge, hvars]) (by decide))
      rw [← mobRat8_gmul hden_adj, mobRat8_gadj_cancel hge hden_ge]
    rcases hPhi_sep with hAdd | ⟨hPe_ne, hMul⟩
    · exact Or.inl (hlink.trans (congrArg (mobRat8 m) hAdd))
    · exact Or.inr ⟨hPe_ne, hlink.trans (congrArg (mobRat8 m) hMul)⟩
  -- Pull back `d₁` by `g := gadj h₇` (`gdet g = gdet h₇ ≠ 0`) to normalize `h₇ = id`!
  let g := gadj h₇
  have hg : gdet g ≠ 0 := by rwa [gdet_gadj]
  let P₂ := cubePull P₁ (fun _ ↦ g)
  let d₂ := d₁.cubePullConst g
  suffices hIrr₂ : IrrClass P₂ by
    have h1 : IrrClass P₁ := (irrClass_cubePull_const_iff hirr₁ hMA₁ hvars₁ hGA₁ hg).mp hIrr₂
    exact (irrClass_C_mul_iff hMA hgo).mp h1
  have hirr₂ : Irreducible P₂ := irreducible_cubePull_const hirr₁ hMA₁ hvars₁ hg
  have hMA₂ : PolyMA P₂ := polyMA_cubePull P₁ (fun _ ↦ g)
  have hvars₂ : P₂.vars = Finset.univ := vars_cubePull_const hirr₁ hMA₁ hvars₁ hg
  have hGA₂ : GenericAgree (evalP P₂) := genericAgree_cubePull_const_of_irred_full hirr₁ hMA₁ hvars₁ hGA₁ hg
  have hr4₂ : d₂.IsLowerRank4 := isLowerRank4_cubePullConst d₁ hg hr4₁
  -- Compute pulled-back `P_e', Q_e'` and `P_o', Q_o'` via `facePull`:
  let P_e_fp := facePull {4, 5, 6} (fun _ ↦ g) P_e
  let Q_e_fp := facePull {4, 5, 6} (fun _ ↦ g) Q_e
  let P_o_fp := facePull {1, 2, 3} (fun _ ↦ g) P_o
  let Q_o_fp := facePull {1, 2, 3} (fun _ ↦ g) Q_o
  have hfp_ratio : ∀ {U : Finset (Fin 8)} {A B : MvPolynomial (Fin 8) K},
      PolyMA A → PolyMA B → A.vars ⊆ U → B.vars ⊆ U → B ≠ 0 →
      facePull U (fun _ ↦ g) B ≠ 0 ∧
      toRat (facePull U (fun _ ↦ g) A) / toRat (facePull U (fun _ ↦ g) B) =
        mobEmbN g hg (toRat A / toRat B) := fun {U A B} hA hB hAv hBv hB0 ↦ by
    have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
    have hden : ∀ k : Fin 8, algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X k) + algebraMap K _ g.2.2.2 ≠ 0 := fun k h0 ↦ by
      have hp : C g.2.2.1 * X k + C g.2.2.2 = (0 : MvPolynomial (Fin 8) K) :=
        toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero, htoC, htoC]; exact h0)
      have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hp
      have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (1 : K))) hp
      simp at e0 e1; exact hg (by simp [gdet, e0, show g.2.2.1 = 0 by linear_combination e1 - e0])
    have hprod : (∏ k ∈ U, (algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X k) + algebraMap K _ g.2.2.2)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ hden k
    have hB_fp : facePull U (fun _ ↦ g) B ≠ 0 := toRat_ne_zero_iff.mp (by
      rw [facePull_toRat_eq hB hBv hg]
      have hmobB : (aeval (fun k : Fin 8 ↦
          (algebraMap K (RatF (Fin 8) K) g.1 * toRat (X k) + algebraMap K _ g.2.1) /
          (algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X k) + algebraMap K _ g.2.2.2))) B = mobEmbN g hg (toRat B) :=
        (liftRatEmb_toRat _ _ B).symm
      rw [hmobB]
      exact mul_ne_zero hprod ((map_ne_zero (mobEmbN g hg)).mpr (toRat_ne_zero_iff.mpr hB0)))
    refine ⟨hB_fp, ?_⟩
    rw [facePull_toRat_eq hA hAv hg, facePull_toRat_eq hB hBv hg, mul_div_mul_left _ _ hprod, map_div₀]
    simp only [mobEmbN, liftRatEmb_toRat]
  obtain ⟨hQe_fp_ne, hFe_fp⟩ := hfp_ratio hPe_MA hQe_MA hPe_v hQe_v hQe_ne
  obtain ⟨hQo_fp_ne, hFo_fp⟩ := hfp_ratio hPo_MA hQo_MA hPo_v hQo_v hQo_ne
  obtain ⟨P_e', Q_e', hPe'_MA, hQe'_MA, hPe'_v, hQe'_v, hQe'_ne, hRP_e', hFe'_eq⟩ :=
    exists_coprime_polyMA_div (polyMA_facePull _ _ _) (polyMA_facePull _ _ _)
      (vars_facePull_subset _ _ _) (vars_facePull_subset _ _ _) hQe_fp_ne
  have hFe_eq : toRat P_e' / toRat Q_e' = mobEmbN g hg (toRat P_e / toRat Q_e) := hFe'_eq.trans hFe_fp
  -- Evaluate `mobEmbN g hg (mobRat8 h (X k)) = mobRat8 (gmul h g) (X k)`!
  have hmob_emb : ∀ (h : K × K × K × K) (k : Fin 8),
      mobEmbN g hg (mobRat8 h (toRat (X k))) = mobRat8 (gmul h g) (toRat (X k)) := fun h k ↦ by
    have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
    have hden : algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X k) + algebraMap K _ g.2.2.2 ≠ 0 := fun h0 ↦ by
      have hp : C g.2.2.1 * X k + C g.2.2.2 = (0 : MvPolynomial (Fin 8) K) :=
        toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero, htoC, htoC]; exact h0)
      have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hp
      have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (1 : K))) hp
      simp at e0 e1; exact hg (by simp [gdet, e0, show g.2.2.1 = 0 by linear_combination e1 - e0])
    simp only [mobRat8, map_div₀, map_add, map_mul, mobEmbN, liftRatEmb_algebraMap, liftRatEmb_toRat, aeval_X]
    exact mobRat8_gmul hden
  have hh7_id : mobRat8 (gmul h₇ g) (toRat (X 7)) = toRat (X 7) := by
    have hmul : gmul h₇ g = (gdet h₇, 0, 0, gdet h₇) := by
      rcases h₇ with ⟨a, b, c, d⟩; simp [g, gmul, gadj, gdet]; exact ⟨by ring, by ring, by ring, by ring⟩
    rw [hmul]; simp only [mobRat8, map_zero, zero_mul, add_zero, zero_add]
    exact mul_div_cancel_left₀ _ ((map_ne_zero _).mpr hh₇)
  let h₀' := gmul h₀ g
  have hh₀' : gdet h₀' ≠ 0 := by rw [gdet_gmul]; exact mul_ne_zero hh₀ hg
  have hmob_m_emb : ∀ t : RatF (Fin 8) K, mobEmbN g hg (mobRat8 m t) = mobRat8 m (mobEmbN g hg t) := fun t ↦ by
    simp only [mobRat8, map_div₀, map_add, map_mul, mobEmbN, liftRatEmb_algebraMap]
  -- Now dispatch the 4 combinations `(Add_e / Mul_e) × (Add_o / Mul_o)`!
  rcases hPhi1_sep with hPhi1_add | ⟨hPe_ne, hPhi1_mul⟩ <;> rcases hPsi1_sep with hPsi1_add | ⟨hPo_ne, hPsi1_mul⟩
  · -- **Case (1) `Add_e × Add_o`**: Step 4 forces `m.2.2.1 = 0`, absorb affine `m` into `(h₀', P_e', Q_e')` ⇒ Step 5A!
    have hPhi₂ : d₂.Phi = mobRat8 m (mobRat8 h₀' (toRat (X 0)) + toRat P_e' / toRat Q_e') := by
      rw [cubePullConst_Phi d₁ hg, hPhi1_add, hmob_m_emb, map_add, hmob_emb h₀ 0, hFe_eq]
    have hPsi₂ : d₂.Psi = toRat (X 7) + toRat P_o_fp / toRat Q_o_fp := by
      rw [cubePullConst_Psi d₁ hg, hPsi1_add, map_add, hmob_emb h₇ 7, hh7_id, hFo_fp]
    have hm3 : m.2.2.1 = 0 := m3_eq_zero_of_add_add d₂ hirr₂ hMA₂ hvars₂ hGA₂ hr4₂ hm hh₀'
      hPe'_v hQe'_v hQe'_ne (vars_facePull_subset _ _ _) (vars_facePull_subset _ _ _) hQo_fp_ne hPhi₂ hPsi₂
    have hm1 : m.1 ≠ 0 := fun h1 ↦ hm (by simp [gdet, h1, hm3])
    have hm4 : m.2.2.2 ≠ 0 := fun h4 ↦ hm (by simp [gdet, hm3, h4])
    -- Absorb affine `t ↦ (m.1/m.2.2.2) t + (m.2.1/m.2.2.2)` into `h₀'' = gmul (m.1, m.2.1, 0, m.2.2.2) h₀'` and `C m.1 * P_e' / (C m.2.2.2 * Q_e')`:
    let h₀'' := gmul (m.1, m.2.1, 0, m.2.2.2) h₀'
    have hh₀'' : gdet h₀'' ≠ 0 := by rw [gdet_gmul]; exact mul_ne_zero (by simp [gdet, hm1, hm4]) hh₀'
    have hPhi₂' : d₂.Phi = mobRat8 h₀'' (toRat (X 0)) + toRat (C m.1 * P_e') / toRat (C m.2.2.2 * Q_e') := by
      rw [hPhi₂]
      have hden0 : algebraMap K (RatF (Fin 8) K) h₀'.2.2.1 * toRat (X 0) + algebraMap K _ h₀'.2.2.2 ≠ 0 := fun h0 ↦ by
        have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
        have hp : C h₀'.2.2.1 * X 0 + C h₀'.2.2.2 = (0 : MvPolynomial (Fin 8) K) :=
          toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero, htoC, htoC]; exact h0)
        have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hp
        have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (1 : K))) hp
        simp at e0 e1; exact hh₀' (by simp [gdet, e0, show h₀'.2.2.1 = 0 by linear_combination e1 - e0])
      rw [← mobRat8_gmul hden0]
      have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
      simp only [mobRat8, hm3, map_zero, zero_mul, zero_add, toRat_mul, htoC]
      field_simp [(map_ne_zero (algebraMap K (RatF (Fin 8) K))).mpr hm4, toRat_ne_zero_iff.mpr hQe'_ne]; ring
    have hRP_clean : IsRelPrime (C m.1 * P_e') (C m.2.2.2 * Q_e') := fun u huP huQ ↦ by
      have hu1 : IsUnit (C m.1 : MvPolynomial (Fin 8) K) :=
        isUnit_iff_exists_inv.mpr ⟨C m.1⁻¹, by rw [← map_mul, mul_inv_cancel₀ hm1, map_one]⟩
      have hu4 : IsUnit (C m.2.2.2 : MvPolynomial (Fin 8) K) :=
        isUnit_iff_exists_inv.mpr ⟨C m.2.2.2⁻¹, by rw [← map_mul, mul_inv_cancel₀ hm4, map_one]⟩
      exact hRP_e' (hu1.dvd_mul_left.mp huP) (hu4.dvd_mul_left.mp huQ)
    exact irrClass_of_add_add d₂ hirr₂ hMA₂ hvars₂ hGA₂ hr4₂ hh₀''
      (fun v ↦ (degreeOf_C_mul_le _ _ _).trans (hPe'_MA v))
      (fun v ↦ (degreeOf_C_mul_le _ _ _).trans (hQe'_MA v))
      (by rw [vars_C_mul_eq hm1]; exact hPe'_v)
      (by rw [vars_C_mul_eq hm4]; exact hQe'_v)
      (mul_ne_zero (C_ne_zero.mpr hm4) hQe'_ne) hRP_clean
      (vars_facePull_subset _ _ _) (vars_facePull_subset _ _ _) hQo_fp_ne hPhi₂' hPsi₂
  · -- **Case (2) `Add_e × Mul_o`**: killed directly by `not_add_mul`!
    exfalso
    have hPhi₂ : d₂.Phi = mobRat8 m (mobRat8 h₀' (toRat (X 0)) + toRat P_e' / toRat Q_e') := by
      rw [cubePullConst_Phi d₁ hg, hPhi1_add, hmob_m_emb, map_add, hmob_emb h₀ 0, hFe_eq]
    have hPo_fp_ne : P_o_fp ≠ 0 := toRat_ne_zero_iff.mp (fun h0 ↦ by
      have h1 := hFo_fp; rw [h0, zero_div] at h1
      have h2 := (map_ne_zero (mobEmbN g hg)).mpr (div_ne_zero (toRat_ne_zero_iff.mpr hPo_ne) (toRat_ne_zero_iff.mpr hQo_ne))
      exact h2 h1.symm)
    have hPsi₂ : d₂.Psi = toRat (X 7) * (toRat P_o_fp / toRat Q_o_fp) := by
      rw [cubePullConst_Psi d₁ hg, hPsi1_mul, map_mul, hmob_emb h₇ 7, hh7_id, hFo_fp]
    exact not_add_mul d₂ hirr₂ hMA₂ hvars₂ hGA₂ hr4₂ hm hh₀'
      hPe'_v hQe'_v hQe'_ne (vars_facePull_subset _ _ _) (vars_facePull_subset _ _ _) hPo_fp_ne hQo_fp_ne hPhi₂ hPsi₂
  · -- **Case (3) `Mul_e × Add_o`**: killed by applying `not_add_mul` to `d.revData` (which is `Add_e × Mul_o`)!
    exfalso
    -- On `dr := d.revData`: `(dr.gl2Change g_e)` has `Psi = mobRat8 h₀ (X 7) * (rename Fin.rev P_e / rename Fin.rev Q_e)`
    -- and `Phi = mobRat8 (gmul g_e (gadj g_o)) (mobRat8 h₇ (X 0) + P_o_raw / Q_o_raw)`!
    let dr₁ := d.revData.gl2Change g_e
    let Pr₁ := C (gdet g_e) * revPoly P
    have hirr_r₁ : Irreducible Pr₁ := irreducible_C_mul hrev_irr hge
    have hMA_r₁ : PolyMA Pr₁ := fun v ↦ (degreeOf_C_mul_le _ _ _).trans (hrev_MA v)
    have hvars_r₁ : Pr₁.vars = Finset.univ := by ext v; rw [vars_C_mul_eq hge, hrev_vars]
    have hGA_r₁ : GenericAgree (evalP Pr₁) := (genericAgree_C_mul_iff hrev_MA hge).mpr hrev_GA
    have hr4_r₁ : dr₁.IsLowerRank4 := isLowerRank4_gl2Change d.revData hrev_irr hrev_vars hge hr4_rev
    let gr := gadj h₀
    have hgr : gdet gr ≠ 0 := by rwa [gdet_gadj]
    let dr₂ := dr₁.cubePullConst gr
    let Pr₂ := cubePull Pr₁ (fun _ ↦ gr)
    have hirr_r₂ : Irreducible Pr₂ := irreducible_cubePull_const hirr_r₁ hMA_r₁ hvars_r₁ hgr
    have hMA_r₂ : PolyMA Pr₂ := polyMA_cubePull Pr₁ (fun _ ↦ gr)
    have hvars_r₂ : Pr₂.vars = Finset.univ := vars_cubePull_const hirr_r₁ hMA_r₁ hvars_r₁ hgr
    have hGA_r₂ : GenericAgree (evalP Pr₂) := genericAgree_cubePull_const_of_irred_full hirr_r₁ hMA_r₁ hvars_r₁ hGA_r₁ hgr
    have hr4_r₂ : dr₂.IsLowerRank4 := isLowerRank4_cubePullConst dr₁ hgr hr4_r₁
    let mr := gmul g_e (gadj g_o)
    have hmr : gdet mr ≠ 0 := by rw [gdet_gmul, gdet_gadj]; exact mul_ne_zero hge hgo
    -- Transport `hPsi_raw_sep` (which is Add!) and `hPhi_sep` (which is Mul!) to `dr₂`:
    have hPsi_raw_add : (d.revData.gl2Change g_o).Phi = mobRat8 h₇ (toRat (X 0)) + toRat P_o_raw / toRat Q_o_raw := by
      rcases hPsi_raw_sep with hAdd | ⟨hPo_raw_ne, hMul⟩
      · exact hAdd
      · -- Contradicts `hPsi1_add`? Wait: `hPsi1_add` came from `hPsi_raw_sep`'s `Or.inl`!
        -- Wait: `hPsi1_sep` was constructed directly from `hPsi_raw_sep`, so if `hPsi1_sep` was `Or.inl`,
        -- check `mobRat8 h₇ (X 7) + G ≠ mobRat8 h₇ (X 7) * G`? Even simpler: just match `hPsi_raw_sep` BEFORE `hPsi1_sep`!
        exfalso
        have hlink : ratPerm1 Fin.revPerm ((d.revData.gl2Change g_o).Phi) = (d.gl2Change g_o).Psi := by
          rw [gl2Change_Phi d.revData hrev_irr hrev_vars, revData_Phi_eq, ratPerm1_mobRat8,
            ratPerm1_revPerm_inv, gl2Change_Psi d hirr hvars]
        have hX0 : ratPerm1 (K := K) Fin.revPerm (toRat (X (0 : Fin 8))) = toRat (X 7) := by rw [ratPerm1_toRat, rename_X]; rfl
        have hEq : mobRat8 h₇ (toRat (X 7)) + toRat P_o / toRat Q_o = mobRat8 h₇ (toRat (X 7)) * (toRat P_o / toRat Q_o) := by
          rw [← hPsi1_add, ← hlink, hMul, map_mul, ratPerm1_mobRat8, hX0, map_div₀, ratPerm1_toRat, ratPerm1_toRat]; rfl
        -- Differentiate wrt `X 7`: `∂₇ (mob h₇ X₇) = ∂₇ (mob h₇ X₇) * (P_o/Q_o)` ⇒ `P_o/Q_o = 1`, contradicting `∂₁ Psi ≠ 0`!
        have hd7 := congrArg (pderivFrac 7) hEq
        have hG7 : pderivFrac 7 (toRat P_o / toRat Q_o) = 0 := by
          have hP7 : pderiv 7 P_o = 0 := pderiv_eq_zero_of_notMem_vars (fun hm ↦ absurd (hPo_v hm) (by decide))
          have hQ7 : pderiv 7 Q_o = 0 := pderiv_eq_zero_of_notMem_vars (fun hm ↦ absurd (hQo_v hm) (by decide))
          simp only [pderivFrac_div, pderivFrac_toRat, hP7, hQ7, toRat_zero, zero_mul, mul_zero, sub_self, zero_div]
        have hmob7_ne : pderivFrac 7 (mobRat8 h₇ (toRat (X 7))) ≠ 0 := by
          have h := pderivFrac_mobRat8_X0 h₇ hh₇
          intro hz
          have : (Fin.revPerm.symm 0 : Fin 8) = 7 := rfl
          have h0 : pderivFrac 0 (ratPerm1 Fin.revPerm (mobRat8 h₇ (toRat (X 7)))) = 0 := by
            rw [pderivFrac_ratPerm1, this]; simpa using congrArg (ratPerm1 Fin.revPerm) hz
          rw [ratPerm1_mobRat8, ratPerm1_toRat, rename_X] at h0
          exact h h0
        rw [pderivFrac_add, pderivFrac_mul, hG7, add_zero, mul_zero, add_zero] at hd7
        have hG1 : toRat P_o / toRat Q_o = 1 :=
          mul_left_cancel₀ hmob7_ne (by rw [mul_one]; exact hd7.symm)
        have h10 : pderivFrac 1 (d.gl2Change g_o).Psi = 0 := by
          rw [hPsi1_add, hG1, pderivFrac_add, pderivFrac_one, add_zero]
          simp [mobRat8, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C, pderivFrac_toRat, pderiv_X]
        exact (d.gl2Change g_o).pderivFrac_Psi_ne_zero hirr₁ hvars₁ (by decide) h10
    have hPhi_r₁ : dr₁.Phi = mobRat8 mr (mobRat8 h₇ (toRat (X 0)) + toRat P_o_raw / toRat Q_o_raw) := by
      have hlink : dr₁.Phi = mobRat8 mr ((d.revData.gl2Change g_o).Phi) := by
        rw [gl2Change_Phi d.revData hrev_irr hrev_vars, gl2Change_Phi d.revData hrev_irr hrev_vars]
        have hden_go : algebraMap K (RatF (Fin 8) K) g_o.2.2.1 * d.revData.Phi + algebraMap K _ g_o.2.2.2 ≠ 0 :=
          mobRat8_den_ne_of_nonconst hgo (d.revData.pderivFrac_Phi_ne_zero hrev_irr hrev_vars (by decide))
        have hden_adj : algebraMap K (RatF (Fin 8) K) (gadj g_o).2.2.1 * mobRat8 g_o d.revData.Phi +
            algebraMap K _ (gadj g_o).2.2.2 ≠ 0 :=
          mobRat8_den_ne_of_nonconst (by rwa [gdet_gadj]) (by
            rw [← gl2Change_Phi d.revData hrev_irr hrev_vars]
            exact (d.revData.gl2Change g_o).pderivFrac_Phi_ne_zero (irreducible_C_mul hrev_irr hgo)
              (by ext v; rw [vars_C_mul_eq hgo, hrev_vars]) (by decide))
        rw [← mobRat8_gmul hden_adj, mobRat8_gadj_cancel hgo hden_go]
      rw [hlink, hPsi_raw_add]
    have hPsi_r₁ : dr₁.Psi = mobRat8 h₀ (toRat (X 7)) * (toRat (rename Fin.rev P_e) / toRat (rename Fin.rev Q_e)) := by
      have hPhi_mul : (d.gl2Change g_e).Phi = mobRat8 h₀ (toRat (X 0)) * (toRat P_e / toRat Q_e) := by
        rcases hPhi_sep with hAdd | ⟨-, hMul⟩
        · exfalso
          have hlink : d₁.Phi = mobRat8 m ((d.gl2Change g_e).Phi) := by
            rw [gl2Change_Phi d hirr hvars, gl2Change_Phi d hirr hvars]
            have hden_ge : algebraMap K (RatF (Fin 8) K) g_e.2.2.1 * d.Phi + algebraMap K _ g_e.2.2.2 ≠ 0 :=
              mobRat8_den_ne_of_nonconst hge (d.pderivFrac_Phi_ne_zero hirr hvars (by decide))
            have hden_adj : algebraMap K (RatF (Fin 8) K) (gadj g_e).2.2.1 * mobRat8 g_e d.Phi +
                algebraMap K _ (gadj g_e).2.2.2 ≠ 0 :=
              mobRat8_den_ne_of_nonconst (by rwa [gdet_gadj]) (by
                rw [← gl2Change_Phi d hirr hvars]
                exact (d.gl2Change g_e).pderivFrac_Phi_ne_zero (irreducible_C_mul hirr hge)
                  (by ext v; rw [vars_C_mul_eq hge, hvars]) (by decide))
            rw [← mobRat8_gmul hden_adj, mobRat8_gadj_cancel hge hden_ge]
          -- Cancel `mobRat8 m` from `hPhi1_mul` and `hlink ▸ hAdd`:
          have hEq' : mobRat8 m (mobRat8 h₀ (toRat (X 0)) + toRat P_e / toRat Q_e) =
              mobRat8 m (mobRat8 h₀ (toRat (X 0)) * (toRat P_e / toRat Q_e)) := by
            rw [← hAdd, ← hlink, hPhi1_mul]
          have hden1 : algebraMap K (RatF (Fin 8) K) m.2.2.1 * (mobRat8 h₀ (toRat (X 0)) + toRat P_e / toRat Q_e) +
              algebraMap K _ m.2.2.2 ≠ 0 := mobRat8_den_ne_of_nonconst hm (by
            have hF0 : pderivFrac 0 (toRat P_e / toRat Q_e) = 0 := by
              simp [pderivFrac_div, pderivFrac_free_of_vars_sub3 hPe_v 0 (by decide), pderivFrac_free_of_vars_sub3 hQe_v 0 (by decide)]
            rw [pderivFrac_add, hF0, add_zero]; exact pderivFrac_mobRat8_X0 h₀ hh₀)
          have hden2 : algebraMap K (RatF (Fin 8) K) m.2.2.1 * (mobRat8 h₀ (toRat (X 0)) * (toRat P_e / toRat Q_e)) +
              algebraMap K _ m.2.2.2 ≠ 0 := mobRat8_den_ne_of_nonconst hm (by
            have hF0 : pderivFrac 0 (toRat P_e / toRat Q_e) = 0 := by
              simp [pderivFrac_div, pderivFrac_free_of_vars_sub3 hPe_v 0 (by decide), pderivFrac_free_of_vars_sub3 hQe_v 0 (by decide)]
            rw [pderivFrac_mul, hF0, mul_zero, add_zero]
            exact mul_ne_zero (pderivFrac_mobRat8_X0 h₀ hh₀) (div_ne_zero (toRat_ne_zero_iff.mpr hPe_ne) (toRat_ne_zero_iff.mpr hQe_ne)))
          have hEq := congrArg (mobRat8 (gadj m)) hEq'
          rw [mobRat8_gadj_cancel hm hden1, mobRat8_gadj_cancel hm hden2] at hEq
          have hd0 := congrArg (pderivFrac 0) hEq
          have hF0 : pderivFrac 0 (toRat P_e / toRat Q_e) = 0 := by
            simp [pderivFrac_div, pderivFrac_free_of_vars_sub3 hPe_v 0 (by decide), pderivFrac_free_of_vars_sub3 hQe_v 0 (by decide)]
          rw [pderivFrac_add, pderivFrac_mul, hF0, add_zero, mul_zero, add_zero] at hd0
          have hF1 : toRat P_e / toRat Q_e = 1 := mul_left_cancel₀ (pderivFrac_mobRat8_X0 h₀ hh₀) (by rw [mul_one]; exact hd0.symm)
          have h40 : pderivFrac 4 (d.gl2Change g_e).Phi = 0 := by
            rw [hAdd, hF1, pderivFrac_add, pderivFrac_one, add_zero]; exact pderivFrac_mobRat8_X0_free h₀ (by decide)
          exact (d.gl2Change g_e).pderivFrac_Phi_ne_zero (irreducible_C_mul hirr hge)
            (by ext v; rw [vars_C_mul_eq hge, hvars]) (by decide) h40
        · exact hMul
      have hlink : dr₁.Psi = ratPerm1 Fin.revPerm ((d.gl2Change g_e).Phi) := by
        rw [gl2Change_Psi d.revData hrev_irr hrev_vars, gl2Change_Phi d hirr hvars, ratPerm1_mobRat8]
        congr 1
        simp only [ParityPencilData.revData, ParityPencilData.Psi, ParityPencilData.Phi, map_div₀, ratPerm1_toRat,
          map_neg, neg_div_neg_eq]; rfl
      have hX0 : ratPerm1 (K := K) Fin.revPerm (toRat (X (0 : Fin 8))) = toRat (X 7) := by rw [ratPerm1_toRat, rename_X]; rfl
      rw [hlink, hPhi_mul, map_mul, ratPerm1_mobRat8, hX0, map_div₀, ratPerm1_toRat, ratPerm1_toRat]; rfl
    -- Pull back `dr₁` by `gr := gadj h₀` to get `dr₂` with `Add_e × Mul_o`, killed by `not_add_mul`!
    have hfp_r : ∀ {U : Finset (Fin 8)} {A B : MvPolynomial (Fin 8) K},
        PolyMA A → PolyMA B → A.vars ⊆ U → B.vars ⊆ U → B ≠ 0 →
        facePull U (fun _ ↦ gr) B ≠ 0 ∧
        toRat (facePull U (fun _ ↦ gr) A) / toRat (facePull U (fun _ ↦ gr) B) =
          mobEmbN gr hgr (toRat A / toRat B) := fun {U A B} hA hB hAv hBv hB0 ↦ by
      have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
      have hden : ∀ k : Fin 8, algebraMap K (RatF (Fin 8) K) gr.2.2.1 * toRat (X k) + algebraMap K _ gr.2.2.2 ≠ 0 := fun k h0 ↦ by
        have hp : C gr.2.2.1 * X k + C gr.2.2.2 = (0 : MvPolynomial (Fin 8) K) :=
          toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero, htoC, htoC]; exact h0)
        have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hp
        have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (1 : K))) hp
        simp at e0 e1; exact hgr (by simp [gdet, e0, show gr.2.2.1 = 0 by linear_combination e1 - e0])
      have hprod : (∏ k ∈ U, (algebraMap K (RatF (Fin 8) K) gr.2.2.1 * toRat (X k) + algebraMap K _ gr.2.2.2)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ hden k
      have hB_fp : facePull U (fun _ ↦ gr) B ≠ 0 := toRat_ne_zero_iff.mp (by
        rw [facePull_toRat_eq hB hBv hgr]
        have hmobB : (aeval (fun k : Fin 8 ↦
            (algebraMap K (RatF (Fin 8) K) gr.1 * toRat (X k) + algebraMap K _ gr.2.1) /
            (algebraMap K (RatF (Fin 8) K) gr.2.2.1 * toRat (X k) + algebraMap K _ gr.2.2.2))) B = mobEmbN gr hgr (toRat B) :=
          (liftRatEmb_toRat _ _ B).symm
        rw [hmobB]
        exact mul_ne_zero hprod ((map_ne_zero (mobEmbN gr hgr)).mpr (toRat_ne_zero_iff.mpr hB0)))
      refine ⟨hB_fp, ?_⟩
      rw [facePull_toRat_eq hA hAv hgr, facePull_toRat_eq hB hBv hgr, mul_div_mul_left _ _ hprod, map_div₀]
      simp only [mobEmbN, liftRatEmb_toRat]
    have hPe_rev_v : (rename Fin.rev P_e).vars ⊆ {1, 2, 3} := fun v hv ↦ by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hv)
      have : s = 4 ∨ s = 5 ∨ s = 6 := by have := hPe_v hs; simp at this; tauto
      rcases this with rfl | rfl | rfl <;> decide
    have hQe_rev_v : (rename Fin.rev Q_e).vars ⊆ {1, 2, 3} := fun v hv ↦ by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hv)
      have : s = 4 ∨ s = 5 ∨ s = 6 := by have := hQe_v hs; simp at this; tauto
      rcases this with rfl | rfl | rfl <;> decide
    have hPe_rev_ne : rename Fin.rev P_e ≠ 0 := fun h0 ↦ hPe_ne (by
      have := congrArg (rename Fin.rev) h0; rwa [rename_rename, show Fin.rev ∘ Fin.rev = id from funext Fin.rev_rev, rename_id, map_zero] at this)
    have hQe_rev_ne : rename Fin.rev Q_e ≠ 0 := fun h0 ↦ hQe_ne (by
      have := congrArg (rename Fin.rev) h0; rwa [rename_rename, show Fin.rev ∘ Fin.rev = id from funext Fin.rev_rev, rename_id, map_zero] at this)
    obtain ⟨hQo_r_ne, hFe_r⟩ := hfp_r hPo_raw_MA hQo_raw_MA hPo_raw_v hQo_raw_v hQo_raw_ne
    obtain ⟨hQe_r_ne, hFo_r⟩ := hfp_r (polyMA_revPoly hPe_MA : PolyMA (rename Fin.rev P_e))
      (polyMA_revPoly hQe_MA : PolyMA (rename Fin.rev Q_e)) hPe_rev_v hQe_rev_v hQe_rev_ne
    change facePull {1, 2, 3} (fun _ ↦ gr) (rename Fin.rev Q_e) ≠ 0 at hQe_r_ne
    change toRat (facePull {1, 2, 3} (fun _ ↦ gr) (rename Fin.rev P_e)) /
      toRat (facePull {1, 2, 3} (fun _ ↦ gr) (rename Fin.rev Q_e)) =
      mobEmbN gr hgr (toRat (rename Fin.rev P_e) / toRat (rename Fin.rev Q_e)) at hFo_r
    have hPe_r_ne : facePull {1, 2, 3} (fun _ ↦ gr) (rename Fin.rev P_e) ≠ 0 := toRat_ne_zero_iff.mp (fun h0 ↦ by
      have h1 := hFo_r; rw [h0, zero_div] at h1
      exact (map_ne_zero (mobEmbN gr hgr)).mpr (div_ne_zero (toRat_ne_zero_iff.mpr hPe_rev_ne) (toRat_ne_zero_iff.mpr hQe_rev_ne)) h1.symm)
    have hmob_emb_r : ∀ (h : K × K × K × K) (k : Fin 8), mobEmbN gr hgr (mobRat8 h (toRat (X k))) = mobRat8 (gmul h gr) (toRat (X k)) := fun h k ↦ by
      have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
      have hden : algebraMap K (RatF (Fin 8) K) gr.2.2.1 * toRat (X k) + algebraMap K _ gr.2.2.2 ≠ 0 := fun h0 ↦ by
        have hp : C gr.2.2.1 * X k + C gr.2.2.2 = (0 : MvPolynomial (Fin 8) K) :=
          toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero, htoC, htoC]; exact h0)
        have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hp
        have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (1 : K))) hp
        simp at e0 e1; exact hgr (by simp [gdet, e0, show gr.2.2.1 = 0 by linear_combination e1 - e0])
      simp only [mobRat8, map_div₀, map_add, map_mul, mobEmbN, liftRatEmb_algebraMap, liftRatEmb_toRat, aeval_X]
      exact mobRat8_gmul hden
    have hh0_id : mobRat8 (gmul h₀ gr) (toRat (X 7)) = toRat (X 7) := by
      have hmul : gmul h₀ gr = (gdet h₀, 0, 0, gdet h₀) := by
        rcases h₀ with ⟨a, b, c, d⟩; simp [gr, gmul, gadj, gdet]; exact ⟨by ring, by ring, by ring, by ring⟩
      rw [hmul]; simp only [mobRat8, map_zero, zero_mul, add_zero, zero_add]
      exact mul_div_cancel_left₀ _ ((map_ne_zero _).mpr hh₀)
    have hmob_mr_emb : ∀ t : RatF (Fin 8) K, mobEmbN gr hgr (mobRat8 mr t) = mobRat8 mr (mobEmbN gr hgr t) := fun t ↦ by
      simp only [mobRat8, map_div₀, map_add, map_mul, mobEmbN, liftRatEmb_algebraMap]
    have hPhi_r₂ : dr₂.Phi = mobRat8 mr (mobRat8 (gmul h₇ gr) (toRat (X 0)) +
        toRat (facePull {4, 5, 6} (fun _ ↦ gr) P_o_raw) / toRat (facePull {4, 5, 6} (fun _ ↦ gr) Q_o_raw)) := by
      rw [cubePullConst_Phi dr₁ hgr, hPhi_r₁, hmob_mr_emb, map_add, hmob_emb_r h₇ 0, hFe_r]
    have hPsi_r₂ : dr₂.Psi = toRat (X 7) *
        (toRat (facePull {1, 2, 3} (fun _ ↦ gr) (rename Fin.rev P_e)) / toRat (facePull {1, 2, 3} (fun _ ↦ gr) (rename Fin.rev Q_e))) := by
      rw [cubePullConst_Psi dr₁ hgr, hPsi_r₁, map_mul, hmob_emb_r h₀ 7, hh0_id, hFo_r]
    exact not_add_mul dr₂ hirr_r₂ hMA_r₂ hvars_r₂ hGA_r₂ hr4_r₂ hmr (by rw [gdet_gmul]; exact mul_ne_zero hh₇ hgr)
      (vars_facePull_subset _ _ _) (vars_facePull_subset _ _ _) hQo_r_ne
      (vars_facePull_subset _ _ _) (vars_facePull_subset _ _ _) hPe_r_ne hQe_r_ne hPhi_r₂ hPsi_r₂
  · -- **Case (4) `Mul_e × Mul_o`**: Step 4 forces `(m.2.1 = 0 ∧ m.2.2.1 = 0) ∨ (m.1 = 0 ∧ m.2.2.2 = 0)` ⇒ Step 5B!
    have hPe'_ne : P_e' ≠ 0 := toRat_ne_zero_iff.mp (fun h0 ↦ by
      have h1 := hFe_eq; rw [h0, zero_div] at h1
      exact (map_ne_zero (mobEmbN g hg)).mpr (div_ne_zero (toRat_ne_zero_iff.mpr hPe_ne) (toRat_ne_zero_iff.mpr hQe_ne)) h1.symm)
    have hPo_fp_ne : P_o_fp ≠ 0 := toRat_ne_zero_iff.mp (fun h0 ↦ by
      have h1 := hFo_fp; rw [h0, zero_div] at h1
      exact (map_ne_zero (mobEmbN g hg)).mpr (div_ne_zero (toRat_ne_zero_iff.mpr hPo_ne) (toRat_ne_zero_iff.mpr hQo_ne)) h1.symm)
    have hPhi₂ : d₂.Phi = mobRat8 m (mobRat8 h₀' (toRat (X 0)) * (toRat P_e' / toRat Q_e')) := by
      rw [cubePullConst_Phi d₁ hg, hPhi1_mul, hmob_m_emb, map_mul, hmob_emb h₀ 0, hFe_eq]
    have hPsi₂ : d₂.Psi = toRat (X 7) * (toRat P_o_fp / toRat Q_o_fp) := by
      rw [cubePullConst_Psi d₁ hg, hPsi1_mul, map_mul, hmob_emb h₇ 7, hh7_id, hFo_fp]
    have hm_mon := m_monomial_of_mul_mul d₂ hirr₂ hMA₂ hvars₂ hGA₂ hr4₂ hm hh₀'
      hPe'_v hQe'_v hPe'_ne hQe'_ne (vars_facePull_subset _ _ _) (vars_facePull_subset _ _ _) hPo_fp_ne hQo_fp_ne hPhi₂ hPsi₂
    have hden0 : algebraMap K (RatF (Fin 8) K) h₀'.2.2.1 * toRat (X 0) + algebraMap K _ h₀'.2.2.2 ≠ 0 := fun h0 ↦ by
      have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
      have hp : C h₀'.2.2.1 * X 0 + C h₀'.2.2.2 = (0 : MvPolynomial (Fin 8) K) :=
        toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero, htoC, htoC]; exact h0)
      have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hp
      have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (1 : K))) hp
      simp at e0 e1; exact hh₀' (by simp [gdet, e0, show h₀'.2.2.1 = 0 by linear_combination e1 - e0])
    rcases hm_mon with ⟨hm2, hm3⟩ | ⟨hm1, hm4⟩
    · -- `m(t) = (m.1 / m.2.2.2) * t`: absorb into `h₀'' = gmul (m.1, 0, 0, m.2.2.2) h₀'`!
      have hm1 : m.1 ≠ 0 := fun h1 ↦ hm (by simp [gdet, h1, hm2])
      have hm4 : m.2.2.2 ≠ 0 := fun h4 ↦ hm (by simp [gdet, hm2, h4])
      let h₀'' := gmul (m.1, 0, 0, m.2.2.2) h₀'
      have hh₀'' : gdet h₀'' ≠ 0 := by rw [gdet_gmul]; exact mul_ne_zero (by simp [gdet, hm1, hm4]) hh₀'
      have hPhi₂' : d₂.Phi = mobRat8 h₀'' (toRat (X 0)) * (toRat P_e' / toRat Q_e') := by
        rw [hPhi₂, ← mobRat8_gmul hden0]
        simp only [mobRat8, hm2, hm3, map_zero, zero_mul, add_zero, zero_add]
        field_simp [(map_ne_zero (algebraMap K (RatF (Fin 8) K))).mpr hm4]
      exact irrClass_of_mul_mul d₂ hirr₂ hMA₂ hvars₂ hGA₂ hr4₂ hh₀''
        hPe'_MA hQe'_MA hPe'_v hQe'_v hPe'_ne hQe'_ne hRP_e'
        (vars_facePull_subset _ _ _) (vars_facePull_subset _ _ _) hPo_fp_ne hQo_fp_ne hPhi₂' hPsi₂
    · -- `m(t) = (m.2.1 / m.2.2.1) / t`: swap `P_e' ↔ Q_e'` and absorb into `h₀'' = gmul (0, m.2.1, m.2.2.1, 0) h₀'`!
      have hm2 : m.2.1 ≠ 0 := fun h2 ↦ hm (by simp [gdet, hm1, h2])
      have hm3 : m.2.2.1 ≠ 0 := fun h3 ↦ hm (by simp [gdet, hm1, h3])
      let h₀'' := gmul (0, m.2.1, m.2.2.1, 0) h₀'
      have hh₀'' : gdet h₀'' ≠ 0 := by rw [gdet_gmul]; exact mul_ne_zero (by simp [gdet, hm2, hm3]) hh₀'
      have hPhi₂' : d₂.Phi = mobRat8 h₀'' (toRat (X 0)) * (toRat Q_e' / toRat P_e') := by
        rw [hPhi₂, ← mobRat8_gmul hden0]
        simp only [mobRat8, hm1, hm4, map_zero, zero_mul, add_zero, zero_add]
        have hH0_ne : mobRat8 h₀' (toRat (X 0)) ≠ 0 := fun h0 ↦
          pderivFrac_mobRat8_X0 h₀' hh₀' (by rw [h0, pderivFrac_zero])
        field_simp [(map_ne_zero (algebraMap K (RatF (Fin 8) K))).mpr hm3, hH0_ne,
          toRat_ne_zero_iff.mpr hPe'_ne, toRat_ne_zero_iff.mpr hQe'_ne]
      exact irrClass_of_mul_mul d₂ hirr₂ hMA₂ hvars₂ hGA₂ hr4₂ hh₀''
        hQe'_MA hPe'_MA hQe'_v hPe'_v hQe'_ne hPe'_ne hRP_e'.symm
        (vars_facePull_subset _ _ _) (vars_facePull_subset _ _ _) hPo_fp_ne hQo_fp_ne hPhi₂' hPsi₂


end

end IntegrableSystems.CubeType.O2Direct
