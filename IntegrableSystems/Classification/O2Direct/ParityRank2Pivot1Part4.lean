module

public import IntegrableSystems.Classification.O2Direct.ParityRank2Pivot1Part3

/-!
# Multiplicative classification

Part 4 of `ParityRank2Pivot1`. Helpers live in `ParityRank2Pivot1Proof`; the original public theorem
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
/-- **Step 5B (`irrClass_of_mul_mul`)**: under `d.Phi = mobRat8 h₀ (X 0) * (P_e / Q_e)` and
`d.Psi = X 7 * (P_o / Q_o)` (with `IsRelPrime P_e Q_e`, `P_e ≠ 0`, `Q_e ≠ 0`),
`P` is a complementary binomial ⇒ `IrrClass P`! -/
theorem irrClass_of_mul_mul [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hr4 : d.IsLowerRank4)
    {h₀ : K × K × K × K} (hh₀ : gdet h₀ ≠ 0)
    {P_e Q_e P_o Q_o : MvPolynomial (Fin 8) K}
    (hPe_MA : PolyMA P_e) (hQe_MA : PolyMA Q_e)
    (hPe_v : P_e.vars ⊆ {4, 5, 6}) (hQe_v : Q_e.vars ⊆ {4, 5, 6})
    (hPe_ne : P_e ≠ 0) (hQe_ne : Q_e ≠ 0) (hRP_e : IsRelPrime P_e Q_e)
    (hPo_v : P_o.vars ⊆ {1, 2, 3}) (hQo_v : Q_o.vars ⊆ {1, 2, 3})
    (hPo_ne : P_o ≠ 0) (hQo_ne : Q_o ≠ 0)
    (hPhi : d.Phi = mobRat8 h₀ (toRat (X 0)) * (toRat P_e / toRat Q_e))
    (hPsi : d.Psi = toRat (X 7) * (toRat P_o / toRat Q_o)) : IrrClass P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  have hinjO := aeval_oddTuple_injective_of_isLowerRank4 d hirr hMA hvars hGA hr4
  let embO := liftRatEmb (oddTuple P) hinjO
  let H := mobRat8 h₀ (toRat (X 0))
  let F := toRat P_e / toRat Q_e
  have hF_ne : F ≠ 0 := div_ne_zero (toRat_ne_zero_iff.mpr hPe_ne) (toRat_ne_zero_iff.mpr hQe_ne)
  have hH0_ne : pderivFrac 0 H ≠ 0 := pderivFrac_mobRat8_X0 h₀ hh₀
  have htoC11 : ∀ c : K, toRat (C c : MvPolynomial (Fin 11) K) = algebraMap K (RatF (Fin 11) K) c := fun _ ↦ rfl
  have hden0_11 : algebraMap K (RatF (Fin 11) K) h₀.2.2.1 * toRat (X 0) +
      algebraMap K (RatF (Fin 11) K) h₀.2.2.2 ≠ 0 := by
    intro h0
    have hpol : C h₀.2.2.1 * X 0 + C h₀.2.2.2 = (0 : MvPolynomial (Fin 11) K) :=
      toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero, htoC11, htoC11]; exact h0)
    have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) hpol
    have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (1 : K))) hpol
    simp at e0 e1; exact hh₀ (by simp [gdet, e0, show h₀.2.2.1 = 0 by linear_combination e1 - e0])
  have hnum0_11 : algebraMap K (RatF (Fin 11) K) h₀.1 * toRat (X 0) +
      algebraMap K (RatF (Fin 11) K) h₀.2.1 ≠ 0 := by
    intro h0
    have hpol : C h₀.1 * X 0 + C h₀.2.1 = (0 : MvPolynomial (Fin 11) K) :=
      toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero, htoC11, htoC11]; exact h0)
    have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) hpol
    have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (1 : K))) hpol
    simp at e0 e1; exact hh₀ (by simp [gdet, e0, show h₀.1 = 0 by linear_combination e1 - e0])
  have hmob0_ne : mobRat11 h₀ (toRat (X 0)) ≠ 0 := div_ne_zero hnum0_11 hden0_11
  -- Step 1: On lower cube `ℓ`, `oddTuple (4 + ℓ) = mobRat11 h₀ (X 0) * (ev P_e / ev Q_e) / (ev P_o / ev Q_o)`,
  -- so `pderivFrac 0 (oddTuple (4 + ℓ)) / oddTuple (4 + ℓ) = mobLogDeriv11 h₀ (X 0) ≠ 0` (SAME for all `ℓ`)!
  have hlo_sol : ∀ ℓ : Fin 4,
      let ev := aeval (cubeRestrict P ⟨ℓ.val, by omega⟩)
      ev P_e ≠ 0 ∧ ev Q_e ≠ 0 ∧ ev P_o ≠ 0 ∧ ev Q_o ≠ 0 ∧
      oddTuple P ⟨4 + ℓ.val, by omega⟩ =
        mobRat11 h₀ (toRat (X 0)) * (ev P_e / ev Q_e) / (ev P_o / ev Q_o) := by
    intro ℓ
    have hcr0 : cubeRestrict P ⟨ℓ.val, by omega⟩ 0 = toRat (X 0) := by fin_cases ℓ <;> rfl
    have hcr7 : cubeRestrict P ⟨ℓ.val, by omega⟩ 7 = oddTuple P ⟨4 + ℓ.val, by omega⟩ := by fin_cases ℓ <;> rfl
    have hren_ev : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ evenSlots → R ≠ 0 →
        aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) R ≠ 0 := fun R hRv hR0 ↦ by
      have heq : aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) R = toRat (rename (faceMap ℓ) R) := by
        rw [← toRat_rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
        have : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
          have : s ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hRv hs; simp at this; tauto
        fin_cases ℓ <;> rcases this with rfl | rfl | rfl | rfl <;> rfl
      rw [heq]; exact toRat_ne_zero_iff.mpr (rename_faceMap_even_ne_zero ℓ hRv hR0)
    have hren_od : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ {1, 2, 3} → R ≠ 0 →
        aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) R ≠ 0 := fun R hRv hR0 ↦ by
      have heq : aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) R = toRat (rename (faceMap ℓ) R) := by
        rw [← toRat_rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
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
      have hcomp := congrArg (rename g) h0; rw [map_zero, rename_rename] at hcomp
      have hid : rename (g ∘ faceMap ℓ) R = R := by
        conv_rhs => rw [← aeval_X_left_apply R]
        rw [rename_eq_aeval]
        exact aeval_congr_vars fun s hs ↦ by simp only [Function.comp_apply, hgf s (hRv hs)]
      rwa [hid] at hcomp
    have hPe_ev := hren_ev P_e (hPe_v.trans (by decide)) hPe_ne
    have hQe_ev := hren_ev Q_e (hQe_v.trans (by decide)) hQe_ne
    have hPo_ev := hren_od P_o hPo_v hPo_ne
    have hQo_ev := hren_od Q_o hQo_v hQo_ne
    have hB_ev := hren_ev d.B d.hB_vars (d.B_ne_zero hirr hvars)
    have hC_ev := ParityPencilData.psiCube_den_ne_zero d hirr hMA hvars hGA ⟨ℓ.val, by omega⟩
    have hpolE : (C h₀.2.2.1 * X 0 + C h₀.2.2.2) * Q_e * d.A = (C h₀.1 * X 0 + C h₀.2.1) * P_e * d.B := by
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
    have hpolO : Q_o * d.D = X 7 * P_o * d.C_p := by
      apply toRat_injective
      have hC0 : toRat d.C_p ≠ 0 := toRat_ne_zero_iff.mpr (d.C_ne_zero hirr hvars)
      have hQ0 : toRat Q_o ≠ 0 := toRat_ne_zero_iff.mpr hQo_ne
      simp only [ParityPencilData.Psi] at hPsi
      field_simp [hC0, hQ0] at hPsi; simp only [toRat_mul]; linear_combination hPsi
    have hEq := ParityPencilData.psiCube_eq_phiCube d hirr hMA hvars hGA ⟨ℓ.val, by omega⟩
    have hevE := congrArg (aeval (cubeRestrict P ⟨ℓ.val, by omega⟩)) hpolE
    have hevO := congrArg (aeval (cubeRestrict P ⟨ℓ.val, by omega⟩)) hpolO
    simp only [map_add, map_mul, aeval_C, aeval_X, hcr0, hcr7] at hevE hevO
    have hden0_11' : toRat (X 0) * algebraMap K (RatF (Fin 11) K) h₀.2.2.1 +
        algebraMap K (RatF (Fin 11) K) h₀.2.2.2 ≠ 0 := by rwa [mul_comm]
    have hphi_l : d.phiCube ⟨ℓ.val, by omega⟩ =
        mobRat11 h₀ (toRat (X 0)) * (aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) P_e / aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) Q_e) := by
      simp only [ParityPencilData.phiCube, mobRat11]; field_simp [hB_ev, hQe_ev, hden0_11, hden0_11']; linear_combination hevE
    have hpsi_l : d.psiCube ⟨ℓ.val, by omega⟩ =
        oddTuple P ⟨4 + ℓ.val, by omega⟩ * (aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) P_o / aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) Q_o) := by
      simp only [ParityPencilData.psiCube]; field_simp [hC_ev, hQo_ev]; linear_combination hevO
    refine ⟨hPe_ev, hQe_ev, hPo_ev, hQo_ev, ?_⟩
    rw [hpsi_l, hphi_l] at hEq
    field_simp [hPo_ev, hQo_ev] at hEq ⊢; linear_combination hEq
  have hd0_w : ∀ ℓ : Fin 4, pderivFrac 0 (oddTuple P ⟨4 + ℓ.val, by omega⟩) =
      mobLogDeriv11 h₀ (toRat (X 0)) * oddTuple P ⟨4 + ℓ.val, by omega⟩ := by
    intro ℓ
    have h0_free : ∀ R : MvPolynomial (Fin 8) K, (0 : Fin 8) ∉ R.vars → (7 : Fin 8) ∉ R.vars →
        pderivFrac 0 (aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) R) = 0 := fun R hR0 hR7 ↦ by
      rw [pderivFrac_aeval, Finset.sum_eq_zero]
      intro s _; by_cases hs : s ∈ R.vars
      · have hs0 : s ≠ 0 := fun h ↦ hR0 (h ▸ hs)
        have hs7 : s ≠ 7 := fun h ↦ hR7 (h ▸ hs)
        have hd0 : pderivFrac 0 (cubeRestrict P ⟨ℓ.val, by omega⟩ s) = 0 := by
          have hfin8 : ∀ x : Fin 8, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
          have : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by have := hfin8 s; tauto
          fin_cases ℓ <;> rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]
        rw [hd0, mul_zero]
      · rw [pderiv_eq_zero_of_notMem_vars hs, map_zero, zero_mul]
    have hsol := hlo_sol ℓ
    rw [hsol.2.2.2.2]
    have hratio_d0 : pderivFrac 0 ((aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) P_e /
        aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) Q_e) /
        (aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) P_o /
        aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) Q_o)) = 0 := by
      simp only [pderivFrac_div,
        h0_free P_e (fun h ↦ absurd (hPe_v h) (by decide)) (fun h ↦ absurd (hPe_v h) (by decide)),
        h0_free Q_e (fun h ↦ absurd (hQe_v h) (by decide)) (fun h ↦ absurd (hQe_v h) (by decide)),
        h0_free P_o (fun h ↦ absurd (hPo_v h) (by decide)) (fun h ↦ absurd (hPo_v h) (by decide)),
        h0_free Q_o (fun h ↦ absurd (hQo_v h) (by decide)) (fun h ↦ absurd (hQo_v h) (by decide)),
        zero_mul, mul_zero, sub_self, zero_div]
    rw [mul_div_assoc, pderivFrac_mul, hratio_d0, mul_zero, add_zero]
    have hm_d0 : pderivFrac 0 (mobRat11 h₀ (toRat (X 0))) =
        mobLogDeriv11 h₀ (toRat (X 0)) * mobRat11 h₀ (toRat (X 0)) := by
      simp only [mobRat11, mobLogDeriv11, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
        pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, gdet, map_sub, map_mul,
        zero_mul, mul_one, zero_add, add_zero]
      field_simp [hnum0_11, hden0_11]; ring
    rw [hm_d0]; ring
  have hmld0_ne : mobLogDeriv11 h₀ (toRat (X 0)) ≠ 0 :=
    div_ne_zero ((map_ne_zero _).mpr hh₀) (mul_ne_zero hnum0_11 hden0_11)
  -- Step 2: Differentiate `embO (oddCubeFun (4+u) / oddCubeFun (4+v))` wrt `X 0` ⇒ `E(F) / F = κ`!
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
  have hG_ev : ∀ u : Fin 4,
      let ev := aeval (cubeRestrict P ⟨4 + u.val, by omega⟩)
      ev P_o ≠ 0 ∧ ev Q_o ≠ 0 ∧
      d.psiCube ⟨4 + u.val, by omega⟩ = solCoord P 15 * (ev P_o / ev Q_o) := by
    intro u
    have hpolO : Q_o * d.D = X 7 * P_o * d.C_p := by
      apply toRat_injective
      have hC0 : toRat d.C_p ≠ 0 := toRat_ne_zero_iff.mpr (d.C_ne_zero hirr hvars)
      have hQ0 : toRat Q_o ≠ 0 := toRat_ne_zero_iff.mpr hQo_ne
      simp only [ParityPencilData.Psi] at hPsi
      field_simp [hC0, hQ0] at hPsi; simp only [toRat_mul]; linear_combination hPsi
    have hcr7 : cubeRestrict P ⟨4 + u.val, by omega⟩ 7 = solCoord P 15 := by fin_cases u <;> rfl
    have hC_ev := ParityPencilData.psiCube_den_ne_zero d hirr hMA hvars hGA ⟨4 + u.val, by omega⟩
    have hren_ne : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ {1, 2, 3} → R ≠ 0 →
        aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) R ≠ 0 := fun R hRv hR0 ↦ by
      let f : Fin 8 → Fin 11 := fun s ↦ if s = 1 then rawIdx u 1 else if s = 2 then rawIdx u 2 else if s = 3 then rawIdx u 3 else 0
      have heq : aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) R = toRat (rename f R) := by
        rw [← toRat_rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
        have : s = 1 ∨ s = 2 ∨ s = 3 := by have := hRv hs; simp at this; tauto
        fin_cases u <;> rcases this with rfl | rfl | rfl <;> rfl
      rw [heq]; refine toRat_ne_zero_iff.mpr fun h0 ↦ hR0 ?_
      have hfinj : ∀ a ∈ ({1, 2, 3} : Finset (Fin 8)), ∀ b ∈ ({1, 2, 3} : Finset (Fin 8)), f a = f b → a = b := by
        intro a ha b hb hab
        have ha' : a = 1 ∨ a = 2 ∨ a = 3 := by simp at ha; tauto
        have hb' : b = 1 ∨ b = 2 ∨ b = 3 := by simp at hb; tauto
        fin_cases u <;> rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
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
      have hcomp := congrArg (rename g) h0; rw [map_zero, rename_rename] at hcomp
      have hid : rename (g ∘ f) R = R := by
        conv_rhs => rw [← aeval_X_left_apply R]
        rw [rename_eq_aeval]
        exact aeval_congr_vars fun s hs ↦ by simp only [Function.comp_apply, hgf s (hRv hs)]
      rwa [hid] at hcomp
    have hPo_ev := hren_ne P_o hPo_v hPo_ne
    have hQo_ev := hren_ne Q_o hQo_v hQo_ne
    have hevO := congrArg (aeval (cubeRestrict P ⟨4 + u.val, by omega⟩)) hpolO
    simp only [map_mul, aeval_X, hcr7] at hevO
    refine ⟨hPo_ev, hQo_ev, ?_⟩
    simp only [ParityPencilData.psiCube]; field_simp [hC_ev, hQo_ev]; linear_combination hevO
  have hT_ne : solCoord P 15 ≠ 0 := by
    intro h0; have := hodd_up 0; rw [(hG_ev 0).2.2, h0, zero_mul] at this
    exact (map_ne_zero embO).mpr (oddCubeFun_up_ne_zero d hirr hvars 0) this
  have hpd0_embO : ∀ f : RatF (Fin 8) K,
      pderivFrac 0 (embO f) =
        embO (toRat (X 4) * pderivFrac 4 f + toRat (X 5) * pderivFrac 5 f +
              toRat (X 6) * pderivFrac 6 f + toRat (X 7) * pderivFrac 7 f) *
        mobLogDeriv11 h₀ (toRat (X 0)) := fun f ↦ by
    rw [pderivFrac_liftRatEmb, Fin.sum_univ_eight]
    have hx0 : ∀ i : Fin 4, pderivFrac 0 (oddTuple P ⟨i.val, by omega⟩) = 0 := fun i ↦ by
      fin_cases i <;> simp [oddTuple, pderivFrac_toRat, pderiv_X]
    have hx00 : pderivFrac 0 (oddTuple P 0) = 0 := hx0 0
    have hx01 : pderivFrac 0 (oddTuple P 1) = 0 := hx0 1
    have hx02 : pderivFrac 0 (oddTuple P 2) = 0 := hx0 2
    have hx03 : pderivFrac 0 (oddTuple P 3) = 0 := hx0 3
    have hw4 : pderivFrac 0 (oddTuple P 4) = mobLogDeriv11 h₀ (toRat (X 0)) * oddTuple P 4 := hd0_w 0
    have hw5 : pderivFrac 0 (oddTuple P 5) = mobLogDeriv11 h₀ (toRat (X 0)) * oddTuple P 5 := hd0_w 1
    have hw6 : pderivFrac 0 (oddTuple P 6) = mobLogDeriv11 h₀ (toRat (X 0)) * oddTuple P 6 := hd0_w 2
    have hw7 : pderivFrac 0 (oddTuple P 7) = mobLogDeriv11 h₀ (toRat (X 0)) * oddTuple P 7 := hd0_w 3
    have heX4 : embO (toRat (X 4)) = oddTuple P 4 := by simp only [embO, liftRatEmb_toRat, aeval_X]
    have heX5 : embO (toRat (X 5)) = oddTuple P 5 := by simp only [embO, liftRatEmb_toRat, aeval_X]
    have heX6 : embO (toRat (X 6)) = oddTuple P 6 := by simp only [embO, liftRatEmb_toRat, aeval_X]
    have heX7 : embO (toRat (X 7)) = oddTuple P 7 := by simp only [embO, liftRatEmb_toRat, aeval_X]
    simp only [hx00, hx01, hx02, hx03, hw4, hw5, hw6, hw7,
      mul_zero, zero_add, map_add, map_mul, heX4, heX5, heX6, heX7]; ring
  let Eop : RatF (Fin 8) K → RatF (Fin 8) K := fun f ↦
    (toRat (X 4) * pderivFrac 4 f + toRat (X 5) * pderivFrac 5 f +
     toRat (X 6) * pderivFrac 6 f + toRat (X 7) * pderivFrac 7 f) / f
  have hEop_eq : ∀ u v : Fin 4,
      Eop (oddCubeFun d ⟨4 + u.val, by omega⟩) = Eop (oddCubeFun d ⟨4 + v.val, by omega⟩) := by
    intro u v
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
    have hq_d0 : pderivFrac 0 (embO (oddCubeFun d ⟨4 + u.val, by omega⟩ / oddCubeFun d ⟨4 + v.val, by omega⟩)) = 0 := by
      rw [map_div₀, hodd_up u, hodd_up v, (hG_ev u).2.2, (hG_ev v).2.2, mul_div_mul_left _ _ hT_ne,
        pderivFrac_div, pderivFrac_div, pderivFrac_div,
        hcr_d0 u P_o hPo_v, hcr_d0 u Q_o hQo_v, hcr_d0 v P_o hPo_v, hcr_d0 v Q_o hQo_v]; simp
    rw [hpd0_embO] at hq_d0
    have h0 : toRat (X 4) * pderivFrac 4 (oddCubeFun d ⟨4 + u.val, by omega⟩ / oddCubeFun d ⟨4 + v.val, by omega⟩) +
        toRat (X 5) * pderivFrac 5 (oddCubeFun d ⟨4 + u.val, by omega⟩ / oddCubeFun d ⟨4 + v.val, by omega⟩) +
        toRat (X 6) * pderivFrac 6 (oddCubeFun d ⟨4 + u.val, by omega⟩ / oddCubeFun d ⟨4 + v.val, by omega⟩) +
        toRat (X 7) * pderivFrac 7 (oddCubeFun d ⟨4 + u.val, by omega⟩ / oddCubeFun d ⟨4 + v.val, by omega⟩) = 0 :=
      (RingHom.injective embO) (by rw [map_zero]; exact (mul_eq_zero.mp hq_d0).resolve_right hmld0_ne)
    have hu_ne := oddCubeFun_up_ne_zero d hirr hvars u
    have hv_ne := oddCubeFun_up_ne_zero d hirr hvars v
    simp only [pderivFrac_div] at h0
    have hnum : (toRat (X 4) * pderivFrac 4 (oddCubeFun d ⟨4 + u.val, by omega⟩) +
        toRat (X 5) * pderivFrac 5 (oddCubeFun d ⟨4 + u.val, by omega⟩) +
        toRat (X 6) * pderivFrac 6 (oddCubeFun d ⟨4 + u.val, by omega⟩) +
        toRat (X 7) * pderivFrac 7 (oddCubeFun d ⟨4 + u.val, by omega⟩)) * oddCubeFun d ⟨4 + v.val, by omega⟩ =
        (toRat (X 4) * pderivFrac 4 (oddCubeFun d ⟨4 + v.val, by omega⟩) +
        toRat (X 5) * pderivFrac 5 (oddCubeFun d ⟨4 + v.val, by omega⟩) +
        toRat (X 6) * pderivFrac 6 (oddCubeFun d ⟨4 + v.val, by omega⟩) +
        toRat (X 7) * pderivFrac 7 (oddCubeFun d ⟨4 + v.val, by omega⟩)) * oddCubeFun d ⟨4 + u.val, by omega⟩ := by
      field_simp [hv_ne] at h0; linear_combination h0
    simp only [Eop]; field_simp [hu_ne, hv_ne]; linear_combination hnum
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
  have hEop_const : ∃ κ : K, (toRat (X 4) * pderivFrac 4 F + toRat (X 5) * pderivFrac 5 F +
      toRat (X 6) * pderivFrac 6 F) / F = algebraMap K (RatF (Fin 8) K) κ := by
    have hH_ne : H ≠ 0 := fun h0 ↦ hH0_ne (by rw [h0, pderivFrac_zero])
    have hE4_eq : Eop (oddCubeFun d 4) =
        (toRat (X 4) * pderivFrac 4 F + toRat (X 5) * pderivFrac 5 F + toRat (X 6) * pderivFrac 6 F) / F := by
      have h7 : pderivFrac 7 (oddCubeFun d 4) = 0 := oddCubeFun_up_pderiv_off d 0 7 (by decide)
      rw [show Eop (oddCubeFun d 4) = (toRat (X 4) * pderivFrac 4 (oddCubeFun d 4) +
          toRat (X 5) * pderivFrac 5 (oddCubeFun d 4) + toRat (X 6) * pderivFrac 6 (oddCubeFun d 4) +
          toRat (X 7) * pderivFrac 7 (oddCubeFun d 4)) / oddCubeFun d 4 from rfl,
        h7, mul_zero, add_zero, hΦ4_eq, hPhi]
      simp only [F, pderivFrac_mul,
        pderivFrac_mobRat8_X0_free h₀ (by decide : (4 : Fin 8) ≠ 0),
        pderivFrac_mobRat8_X0_free h₀ (by decide : (5 : Fin 8) ≠ 0),
        pderivFrac_mobRat8_X0_free h₀ (by decide : (6 : Fin 8) ≠ 0), zero_mul, zero_add]
      have hH_ne' : mobRat8 h₀ (toRat (X 0)) ≠ 0 := hH_ne
      have hF_ne' : toRat P_e / toRat Q_e ≠ 0 := hF_ne
      field_simp [hH_ne', hF_ne']
    rw [← hE4_eq]
    refine exists_eq_algebraMap_of_pderivFrac_eq_zero fun j ↦ ?_
    have hd_off : ∀ (u : Fin 4) (j : Fin 8), (∀ s ∈ evenSlots, oddCubeMap ⟨4 + u.val, by omega⟩ s ≠ j) →
        pderivFrac j (Eop (oddCubeFun d ⟨4 + u.val, by omega⟩)) = 0 := fun u j hj ↦ by
      have h0 := oddCubeFun_up_pderiv_off d u j hj
      have hX_pd : ∀ v : Fin 8, pderivFrac j (toRat (X v : MvPolynomial (Fin 8) K)) *
          pderivFrac v (oddCubeFun d ⟨4 + u.val, by omega⟩) = 0 := fun v ↦ by
        rw [pderivFrac_toRat, pderiv_X, Pi.single_apply]
        split_ifs with h
        · subst h; rw [toRat_one, one_mul, h0]
        · rw [toRat_zero, zero_mul]
      simp only [Eop, pderivFrac_div, pderivFrac_add, pderivFrac_mul, hX_pd, zero_add]
      rw [pderivFrac_comm j 4, pderivFrac_comm j 5, pderivFrac_comm j 6, pderivFrac_comm j 7, h0]
      simp only [pderivFrac_zero, mul_zero, add_zero, zero_mul, sub_self, zero_div]
    have hE4_0 : pderivFrac 0 (Eop (oddCubeFun d 4)) = 0 := by
      rw [hE4_eq]
      have hF0 : pderivFrac 0 F = 0 := by
        simp only [F, pderivFrac_div, pderivFrac_free_of_vars_sub3 hPe_v 0 (by decide),
          pderivFrac_free_of_vars_sub3 hQe_v 0 (by decide), zero_mul, mul_zero, sub_self, zero_div]
      have hX0 : ∀ v : Fin 8, v ≠ 0 → pderivFrac 0 (toRat (X v : MvPolynomial (Fin 8) K)) = 0 := fun v hv ↦ by
        rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hv, toRat_zero]
      simp only [pderivFrac_div, pderivFrac_add, pderivFrac_mul, hX0 4 (by decide), hX0 5 (by decide),
        hX0 6 (by decide), zero_mul, zero_add]
      rw [pderivFrac_comm 0 4, pderivFrac_comm 0 5, pderivFrac_comm 0 6, hF0]
      simp only [pderivFrac_zero, mul_zero, add_zero, zero_mul, sub_self, zero_div]
    have h03 : Eop (oddCubeFun d 4) = Eop (oddCubeFun d 7) := hEop_eq 0 3
    have h02 : Eop (oddCubeFun d 4) = Eop (oddCubeFun d 6) := hEop_eq 0 2
    have h01 : Eop (oddCubeFun d 4) = Eop (oddCubeFun d 5) := hEop_eq 0 1
    have hfin8 : ∀ x : Fin 8, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
    rcases hfin8 j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hE4_0
    · exact hd_off 0 1 (by decide)
    · exact hd_off 0 2 (by decide)
    · exact hd_off 0 3 (by decide)
    · rw [h03]; exact hd_off 3 4 (by decide)
    · rw [h02]; exact hd_off 2 5 (by decide)
    · rw [h01]; exact hd_off 1 6 (by decide)
    · exact hd_off 0 7 (by decide)
  obtain ⟨κ, hκ⟩ := hEop_const
  -- Step 3: `Q_e * euler456 P_e - P_e * euler456 Q_e = C κ * P_e * Q_e` ⇒ `P_e, Q_e` are BOTH homogeneous!
  have hEF_pol : Q_e * euler456 P_e - P_e * euler456 Q_e = C κ * P_e * Q_e := by
    apply toRat_injective
    have hP0 : toRat P_e ≠ 0 := toRat_ne_zero_iff.mpr hPe_ne
    have hQ0 : toRat Q_e ≠ 0 := toRat_ne_zero_iff.mpr hQe_ne
    simp only [F, pderivFrac_div, pderivFrac_toRat] at hκ
    field_simp [hP0, hQ0] at hκ
    have htoC : toRat (C κ : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) κ := rfl
    simp only [euler456, toRat_sub, toRat_add, toRat_mul, htoC]; linear_combination hκ
  have hP_dvd : P_e ∣ euler456 P_e := hRP_e.dvd_of_dvd_mul_left ⟨euler456 Q_e + C κ * Q_e, by linear_combination hEF_pol⟩
  have hQ_dvd : Q_e ∣ euler456 Q_e := hRP_e.symm.dvd_of_dvd_mul_left ⟨euler456 P_e - C κ * P_e, by linear_combination -hEF_pol⟩
  obtain ⟨dP, hdP_le, hP_hom⟩ := isHomog_of_dvd_euler456 hPe_MA hPe_v hPe_ne hP_dvd
  obtain ⟨dQ, hdQ_le, hQ_hom⟩ := isHomog_of_dvd_euler456 hQe_MA hQe_v hQe_ne hQ_dvd
  -- Step 4: Plug `R = P_e * Q_e` into `step4_c` and `step4_a` (`W₆` and `W₄` cancel completely!)!
  obtain ⟨hstep4_c, hstep4_a, -⟩ := step4_oddTuple_pde d hirr hMA hvars hGA hr4 hPo_v hQo_v hQo_ne true ⟨hPo_ne, hPsi⟩
  simp only [↓reduceIte] at hstep4_c hstep4_a
  let rn : Fin 4 → MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
    fun u ↦ rename (oddCubeMap ⟨4 + u.val, by omega⟩)
  let R : MvPolynomial (Fin 8) K := P_e * Q_e
  have hR_ne : R ≠ 0 := mul_ne_zero hPe_ne hQe_ne
  have hR_v : R.vars ⊆ {4, 5, 6} := by classical exact (vars_mul _ _).trans (union_subset hPe_v hQe_v)
  have hRn_ne : ∀ (u : Fin 4) (S : MvPolynomial (Fin 8) K), S.vars ⊆ {4, 5, 6} → S ≠ 0 → toRat (rn u S) ≠ 0 := by
    intro u S hSv hS0
    refine toRat_ne_zero_iff.mpr fun h0 ↦ hS0 ?_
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
    have hid : rename (g ∘ f) S = S := by
      conv_rhs => rw [← aeval_X_left_apply S]
      rw [rename_eq_aeval]
      exact aeval_congr_vars fun s hs ↦ by simp only [Function.comp_apply, hgf s (hSv hs)]
    rwa [hid] at hcomp
  have hR_rn_ne : ∀ u : Fin 4, toRat (rn u R) ≠ 0 := fun u ↦ hRn_ne u R hR_v hR_ne
  have hΦ_rn : ∀ u : Fin 4,
      oddCubeFun d ⟨4 + u.val, by omega⟩ =
        mobRat8 h₀ (toRat (X (oddCubeMap ⟨4 + u.val, by omega⟩ 0))) * (toRat (rn u P_e) / toRat (rn u Q_e)) := by
    intro u
    have hpolE : (C h₀.2.2.1 * X 0 + C h₀.2.2.2) * Q_e * d.A = (C h₀.1 * X 0 + C h₀.2.1) * P_e * d.B := by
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
    field_simp [hB_rn, hRn_ne u Q_e hQe_v hQe_ne, hden_u, hden_u']; linear_combination hrn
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
      classical exact ((vars_sub_subset _).trans (union_subset
        ((vars_mul _ _).trans (union_subset hQe_v ((vars_pderiv_subset _ _).trans hPe_v)))
        ((vars_mul _ _).trans (union_subset hPe_v ((vars_pderiv_subset _ _).trans hQe_v))))) hv
    have hv6 : v ≠ 6 := fun h ↦ h6_not (h ▸ hv); simp at hv3 ⊢; tauto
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
      classical exact ((vars_sub_subset _).trans (union_subset
        ((vars_mul _ _).trans (union_subset hQe_v ((vars_pderiv_subset _ _).trans hPe_v)))
        ((vars_mul _ _).trans (union_subset hPe_v ((vars_pderiv_subset _ _).trans hQe_v))))) hv
    have hv4 : v ≠ 4 := fun h ↦ h4_not (h ▸ hv); simp at hv3 ⊢; tauto
  have hW6_eq : rn 0 W₆ = rn 1 W₆ := by
    simp only [rn, rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
    have : s = 4 ∨ s = 5 := by have := hW6_v hs; simp at this; tauto
    rcases this with rfl | rfl <;> rfl
  have hW4_eq : rn 2 W₄ = rn 3 W₄ := by
    simp only [rn, rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
    have : s = 5 ∨ s = 6 := by have := hW4_v hs; simp at this; tauto
    rcases this with rfl | rfl <;> rfl
  have hlog_eq : ∀ (u : Fin 4) (s : Fin 8) (hs : s = 4 ∨ s = 6),
      pderivFrac (oddCubeMap ⟨4 + u.val, by omega⟩ s) (oddCubeFun d ⟨4 + u.val, by omega⟩) /
        oddCubeFun d ⟨4 + u.val, by omega⟩ =
      toRat (rn u (Q_e * pderiv s P_e - P_e * pderiv s Q_e)) / toRat (rn u R) := by
    intro u s hs
    have hpd_mob : pderivFrac (oddCubeMap ⟨4 + u.val, by omega⟩ s)
        (mobRat8 h₀ (toRat (X (oddCubeMap ⟨4 + u.val, by omega⟩ 0)))) = 0 := by
      have hne : oddCubeMap ⟨4 + u.val, by omega⟩ 0 ≠ oddCubeMap ⟨4 + u.val, by omega⟩ s :=
        oddCubeMap_up_ne_zero_slot u s hs
      simp only [mobRat8, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hne, toRat_zero,
        zero_mul, mul_zero, add_zero, sub_self, zero_div]
    have hmob_u : mobRat8 h₀ (toRat (X (oddCubeMap ⟨4 + u.val, by omega⟩ 0))) ≠ 0 := by
      intro h0
      have := oddCubeFun_up_ne_zero d hirr hvars u
      rw [hΦ_rn u, h0, zero_mul] at this; exact this rfl
    rw [hΦ_rn u, pderivFrac_mul, hpd_mob, zero_mul, zero_add, pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat]
    have hs_ev : s ∈ evenSlots := by rcases hs with rfl | rfl <;> decide
    have hpP := pderivFrac_rename_oddCubeMap_up u s hs_ev P_e (hPe_v.trans (by decide))
    have hpQ := pderivFrac_rename_oddCubeMap_up u s hs_ev Q_e (hQe_v.trans (by decide))
    simp only [rn] at hpP hpQ ⊢; rw [hpP, hpQ]
    simp only [R, map_sub, map_mul]
    field_simp [hmob_u, hRn_ne u P_e hPe_v hPe_ne, hRn_ne u Q_e hQe_v hQe_ne]
  have hL4_eq := hlog_eq 0 6 (Or.inr rfl)
  have hL5_eq := hlog_eq 1 6 (Or.inr rfl)
  have hM6_eq := hlog_eq 2 4 (Or.inl rfl)
  have hM7_eq := hlog_eq 3 4 (Or.inl rfl)
  change pderivFrac 6 (oddCubeFun d 4) / oddCubeFun d 4 = toRat (rn 0 W₆) / toRat (rn 0 R) at hL4_eq
  change pderivFrac 7 (oddCubeFun d 5) / oddCubeFun d 5 = toRat (rn 1 W₆) / toRat (rn 1 R) at hL5_eq
  change pderivFrac 4 (oddCubeFun d 6) / oddCubeFun d 6 = toRat (rn 2 W₄) / toRat (rn 2 R) at hM6_eq
  change pderivFrac 5 (oddCubeFun d 7) / oddCubeFun d 7 = toRat (rn 3 W₄) / toRat (rn 3 R) at hM7_eq
  have hW6_ne : toRat (rn 0 W₆) ≠ 0 := fun h0 ↦ by
    have h4ne : pderivFrac 6 (oddCubeFun d 4) / oddCubeFun d 4 ≠ 0 :=
      div_ne_zero (oddCubeFun_up_pderiv_ne d hirr hvars 0 6 (by decide)) (oddCubeFun_up_ne_zero d hirr hvars 0)
    rw [hL4_eq, h0, zero_div] at h4ne; exact h4ne rfl
  have hW4_ne : toRat (rn 2 W₄) ≠ 0 := fun h0 ↦ by
    have h6ne : pderivFrac 4 (oddCubeFun d 6) / oddCubeFun d 6 ≠ 0 :=
      div_ne_zero (oddCubeFun_up_pderiv_ne d hirr hvars 2 4 (by decide)) (oddCubeFun_up_ne_zero d hirr hvars 2)
    rw [hM6_eq, h0, zero_div] at h6ne; exact h6ne rfl
  -- Pure polynomial identities `eq_c` and `eq_a` in `R = P_e * Q_e`!
  have heq_c : ((pderiv 4 (rn 0 R) * rn 1 R - rn 0 R * pderiv 4 (rn 1 R)) * rn 2 R +
      (pderiv 5 (rn 0 R) * rn 1 R - rn 0 R * pderiv 5 (rn 1 R)) * rn 3 R) = 0 := by
    apply toRat_injective
    rw [hL4_eq, hL5_eq, hM6_eq, hM7_eq, ← hW6_eq, ← hW4_eq] at hstep4_c
    have hrat : (toRat (rn 0 W₆) / toRat (rn 1 R)) / (toRat (rn 0 W₆) / toRat (rn 0 R)) =
        toRat (rn 0 R) / toRat (rn 1 R) := by field_simp [hW6_ne, hR_rn_ne 0, hR_rn_ne 1]
    rw [hrat, pderivFrac_div, pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat,
      pderivFrac_toRat, pderivFrac_toRat] at hstep4_c
    field_simp [hR_rn_ne 0, hR_rn_ne 1, hR_rn_ne 2, hR_rn_ne 3] at hstep4_c
    have hfac : toRat (rn 2 W₄) * toRat ((pderiv 4 (rn 0 R) * rn 1 R - rn 0 R * pderiv 4 (rn 1 R)) * rn 2 R +
        (pderiv 5 (rn 0 R) * rn 1 R - rn 0 R * pderiv 5 (rn 1 R)) * rn 3 R) = 0 := by
      simp only [toRat_add, toRat_sub, toRat_mul]; linear_combination hstep4_c
    exact ((mul_eq_zero.mp hfac).resolve_left hW4_ne).trans toRat_zero.symm
  have heq_a : ((pderiv 6 (rn 2 R) * rn 3 R - rn 2 R * pderiv 6 (rn 3 R)) * rn 0 R +
      (pderiv 7 (rn 2 R) * rn 3 R - rn 2 R * pderiv 7 (rn 3 R)) * rn 1 R) = 0 := by
    apply toRat_injective
    rw [hL4_eq, hL5_eq, hM6_eq, hM7_eq, ← hW6_eq, ← hW4_eq] at hstep4_a
    have hrat : (toRat (rn 2 W₄) / toRat (rn 3 R)) / (toRat (rn 2 W₄) / toRat (rn 2 R)) =
        toRat (rn 2 R) / toRat (rn 3 R) := by field_simp [hW4_ne, hR_rn_ne 2, hR_rn_ne 3]
    rw [hrat, pderivFrac_div, pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat,
      pderivFrac_toRat, pderivFrac_toRat] at hstep4_a
    field_simp [hR_rn_ne 0, hR_rn_ne 1, hR_rn_ne 2, hR_rn_ne 3] at hstep4_a
    have hfac : toRat (rn 0 W₆) * toRat ((pderiv 6 (rn 2 R) * rn 3 R - rn 2 R * pderiv 6 (rn 3 R)) * rn 0 R +
        (pderiv 7 (rn 2 R) * rn 3 R - rn 2 R * pderiv 7 (rn 3 R)) * rn 1 R) = 0 := by
      simp only [toRat_add, toRat_sub, toRat_mul]; linear_combination hstep4_a
    exact ((mul_eq_zero.mp hfac).resolve_left hW6_ne).trans toRat_zero.symm
  have hPQ_mon := mul_mul_PQ_mon hPe_MA hQe_MA hPe_v hQe_v hPe_ne hQe_ne hRP_e dP dQ hdP_le hdQ_le hP_hom hQ_hom hR_rn_ne heq_c heq_a
  -- Step 7: Both `P_e` and `Q_e` are disjoint monomials whose union is `{4, 5, 6}` ⇒ `G` and `h₀` are monomials ⇒ complementary binomial!
  obtain ⟨⟨α, S_P, hα, hSP_sub, hPe_mon⟩, ⟨β, S_Q, hβ, hSQ_sub, hQe_mon⟩⟩ := hPQ_mon
  have hdisj : Disjoint S_P S_Q := Finset.disjoint_left.mpr fun v hvP hvQ ↦ by
    have hu : IsUnit (X v : MvPolynomial (Fin 8) K) := hRP_e
      (hPe_mon ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hvP) _)
      (hQe_mon ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hvQ) _)
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
    have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hw
    simp at e0
  have hunion : S_P ∪ S_Q = {4, 5, 6} := by
    refine Finset.Subset.antisymm (union_subset hSP_sub hSQ_sub) fun v hv ↦ ?_
    by_contra hnot
    have hvp : v ∉ S_P := fun h ↦ hnot (Finset.mem_union_left _ h)
    have hvq : v ∉ S_Q := fun h ↦ hnot (Finset.mem_union_right _ h)
    have hpd_P : pderiv v P_e = 0 := by
      refine pderiv_eq_zero_of_notMem_vars fun hm ↦ hvp ?_
      rw [hPe_mon] at hm
      have h1 := vars_mul (C α) (∏ w ∈ S_P, X w) hm
      simp only [vars_C, empty_union] at h1
      obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_prod _ h1)
      rw [vars_X, Finset.mem_singleton] at hvw; exact hvw ▸ hw
    have hpd_Q : pderiv v Q_e = 0 := by
      refine pderiv_eq_zero_of_notMem_vars fun hm ↦ hvq ?_
      rw [hQe_mon] at hm
      have h1 := vars_mul (C β) (∏ w ∈ S_Q, X w) hm
      simp only [vars_C, empty_union] at h1
      obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_prod _ h1)
      rw [vars_X, Finset.mem_singleton] at hvw; exact hvw ▸ hw
    have hv0 : v ≠ 0 := fun h ↦ absurd (h ▸ hv) (by decide)
    have hpd_Phi : pderivFrac v d.Phi = 0 := by
      rw [hPhi, pderivFrac_mul, pderivFrac_mobRat8_X0_free h₀ hv0, zero_mul, zero_add,
        pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat, hpd_P, hpd_Q, toRat_zero,
        zero_mul, mul_zero, sub_self, zero_div, mul_zero]
    exact d.pderivFrac_Phi_ne_zero hirr hvars (by simp at hv; rcases hv with rfl | rfl | rfl <;> decide) hpd_Phi
  have hSQ_eq : S_Q = ({4, 5, 6} : Finset (Fin 8)) \ S_P := by
    ext v; constructor
    · intro hv; exact Finset.mem_sdiff.mpr ⟨hSQ_sub hv, Finset.disjoint_right.mp hdisj hv⟩
    · intro hv; obtain ⟨h456, hnot⟩ := Finset.mem_sdiff.mp hv
      rw [← hunion] at h456; exact (Finset.mem_union.mp h456).resolve_left hnot
  -- Encode signs `b4, b5, b6 : Bool` (`k ∈ S_P`) and compute `G` and `h₀` via log-derivatives of `oddCubeFun 4 / oddCubeFun 5` and `6 / 7`!
  let b4 : Bool := decide ((4 : Fin 8) ∈ S_P)
  let b5 : Bool := decide ((5 : Fin 8) ∈ S_P)
  let b6 : Bool := decide ((6 : Fin 8) ∈ S_P)
  let powS : ∀ {n : ℕ}, Bool → RatF (Fin n) K → RatF (Fin n) K := fun b x ↦ if b then x else x⁻¹
  let sgn : Bool → K := fun b ↦ if b then 1 else -1
  have hF_mon : F = algebraMap K _ (α / β) * powS b4 (toRat (X 4)) * powS b5 (toRat (X 5)) * powS b6 (toRat (X 6)) := by
    have hprod : (∏ v ∈ S_P, toRat (X v : MvPolynomial (Fin 8) K)) /
        (∏ v ∈ ({4, 5, 6} : Finset (Fin 8)) \ S_P, toRat (X v : MvPolynomial (Fin 8) K)) =
        powS b4 (toRat (X 4)) * powS b5 (toRat (X 5)) * powS b6 (toRat (X 6)) := by
      rw [prod_div_sdiff_eq_prod_ite hSP_sub]
      simp only [Finset.prod_insert (by decide : (4 : Fin 8) ∉ ({5, 6} : Finset (Fin 8))),
        Finset.prod_insert (by decide : (5 : Fin 8) ∉ ({6} : Finset (Fin 8))),
        Finset.prod_singleton, powS, b4, b5, b6, decide_eq_true_eq]
      ring
    simp only [F, hPe_mon, hQe_mon, hSQ_eq, toRat_mul, toRat_C_eq, toRat_prod, map_div₀]
    rw [mul_div_mul_comm, hprod]; ring
  -- Ratios on `oddCubeFun 4 / 5` and `6 / 7` transported via `embO`!
  have hpowS_embO : ∀ (b : Bool) (x : RatF (Fin 8) K), embO (powS b x) = powS b (embO x) := fun b x ↦ by
    cases b <;> simp [powS, map_inv₀]
  have hpowS_div : ∀ {n : ℕ} (b : Bool) (x y : RatF (Fin n) K), powS b (x / y) = powS b x / powS b y := fun b x y ↦ by
    cases b <;> simp [powS, div_eq_mul_inv, mul_comm]
  have hpowS_mul : ∀ {n : ℕ} (b : Bool) (x y : RatF (Fin n) K), powS b (x * y) = powS b x * powS b y := fun b x y ↦ by
    cases b <;> simp [powS, mul_comm]
  have hpowS_ne : ∀ {n : ℕ} (b : Bool) {x : RatF (Fin n) K}, x ≠ 0 → powS b x ≠ 0 := fun b _ hx ↦ by
    cases b <;> simp [powS, hx]
  have hX11_ne : ∀ i : Fin 11, toRat (X i : MvPolynomial (Fin 11) K) ≠ 0 := fun i ↦ toRat_ne_zero_iff.mpr (X_ne_zero i)
  have hF_lo_mon : ∀ ℓ : Fin 4, aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) P_e / aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) Q_e =
      algebraMap K _ (α / β) * powS b4 (toRat (X (faceMap ℓ 4))) *
      powS b5 (toRat (X (faceMap ℓ 5))) * powS b6 (toRat (X (faceMap ℓ 6))) := fun ℓ ↦ by
    have hcr : ∀ s ∈ ({4, 5, 6} : Finset (Fin 8)),
        cubeRestrict P ⟨ℓ.val, by omega⟩ s = toRat (X (faceMap ℓ s)) := fun s hs ↦ by
      have : s = 4 ∨ s = 5 ∨ s = 6 := by simp at hs; tauto
      fin_cases ℓ <;> rcases this with rfl | rfl | rfl <;> rfl
    have hPev : aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (∏ v ∈ S_P, (X v : MvPolynomial (Fin 8) K)) =
        ∏ v ∈ S_P, toRat (X (faceMap ℓ v) : MvPolynomial (Fin 11) K) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun v hv ↦ by rw [aeval_X, hcr v (hSP_sub hv)]
    have hQev : aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (∏ v ∈ ({4, 5, 6} : Finset (Fin 8)) \ S_P, (X v : MvPolynomial (Fin 8) K)) =
        ∏ v ∈ ({4, 5, 6} : Finset (Fin 8)) \ S_P, toRat (X (faceMap ℓ v) : MvPolynomial (Fin 11) K) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun v hv ↦ by rw [aeval_X, hcr v (Finset.mem_sdiff.mp hv).1]
    simp only [hPe_mon, hQe_mon, hSQ_eq, map_mul, aeval_C, hPev, hQev, map_div₀]
    rw [mul_div_mul_comm, prod_div_sdiff_eq_prod_ite hSP_sub]
    simp only [Finset.prod_insert (by decide : (4 : Fin 8) ∉ ({5, 6} : Finset (Fin 8))),
      Finset.prod_insert (by decide : (5 : Fin 8) ∉ ({6} : Finset (Fin 8))),
      Finset.prod_singleton, powS, b4, b5, b6, decide_eq_true_eq]
    ring
  have hup45_m : (mobRat11 h₀ (toRat (X 1)) / mobRat11 h₀ (toRat (X 2))) *
      powS b6 (powS b4 (toRat (X 6) / toRat (X 8)) * powS b5 (toRat (X 7) / toRat (X 9)) /
        ((aeval (cubeRestrict P 2) P_o / aeval (cubeRestrict P 2) Q_o) /
         (aeval (cubeRestrict P 3) P_o / aeval (cubeRestrict P 3) Q_o))) =
      (aeval (cubeRestrict P 4) P_o / aeval (cubeRestrict P 4) Q_o) /
      (aeval (cubeRestrict P 5) P_o / aeval (cubeRestrict P 5) Q_o) := by
    have h45_id : oddCubeFun d 4 / oddCubeFun d 5 =
        (mobRat8 h₀ (toRat (X 0)) / mobRat8 h₀ (toRat (X 1))) * powS b6 (toRat (X 6) / toRat (X 7)) := by
      have hX_ne : ∀ i : Fin 8, toRat (X i : MvPolynomial (Fin 8) K) ≠ 0 := fun i ↦ toRat_ne_zero_iff.mpr (X_ne_zero i)
      have hαβ : algebraMap K (RatF (Fin 8) K) (α / β) ≠ 0 := (map_ne_zero _).mpr (div_ne_zero hα hβ)
      have hrn_F : ∀ u : Fin 4, toRat (rn u P_e) / toRat (rn u Q_e) =
          algebraMap K (RatF (Fin 8) K) (α / β) *
          powS b4 (toRat (X (oddCubeMap ⟨4 + u.val, by omega⟩ 4))) *
          powS b5 (toRat (X (oddCubeMap ⟨4 + u.val, by omega⟩ 5))) *
          powS b6 (toRat (X (oddCubeMap ⟨4 + u.val, by omega⟩ 6))) := fun u ↦ by
        simp only [rn, hPe_mon, hQe_mon, hSQ_eq, map_mul, map_prod, rename_C, rename_X, toRat_C_eq, map_div₀]
        rw [mul_div_mul_comm, prod_div_sdiff_eq_prod_ite hSP_sub]
        simp only [Finset.prod_insert (by decide : (4 : Fin 8) ∉ ({5, 6} : Finset (Fin 8))),
          Finset.prod_insert (by decide : (5 : Fin 8) ∉ ({6} : Finset (Fin 8))),
          Finset.prod_singleton, powS, b4, b5, b6, decide_eq_true_eq]
        ring
      have hΦ4 : oddCubeFun d 4 = mobRat8 h₀ (toRat (X 0)) * (toRat (rn 0 P_e) / toRat (rn 0 Q_e)) := hΦ_rn 0
      have hΦ5 : oddCubeFun d 5 = mobRat8 h₀ (toRat (X 1)) * (toRat (rn 1 P_e) / toRat (rn 1 Q_e)) := hΦ_rn 1
      have hF0 : toRat (rn 0 P_e) / toRat (rn 0 Q_e) = algebraMap K _ (α / β) * powS b4 (toRat (X 4)) * powS b5 (toRat (X 5)) * powS b6 (toRat (X 6)) := hrn_F 0
      have hF1 : toRat (rn 1 P_e) / toRat (rn 1 Q_e) = algebraMap K _ (α / β) * powS b4 (toRat (X 4)) * powS b5 (toRat (X 5)) * powS b6 (toRat (X 7)) := hrn_F 1
      rw [hΦ4, hΦ5, hF0, hF1, hpowS_div]
      field_simp [hαβ, hpowS_ne b4 (hX_ne 4), hpowS_ne b5 (hX_ne 5), hpowS_ne b6 (hX_ne 7)]
    have he := congrArg embO h45_id
    have hu0 : embO (oddCubeFun d 4) = d.psiCube 4 := hodd_up 0
    have hu1 : embO (oddCubeFun d 5) = d.psiCube 5 := hodd_up 1
    have hg0 : d.psiCube 4 = solCoord P 15 * (aeval (cubeRestrict P 4) P_o / aeval (cubeRestrict P 4) Q_o) := (hG_ev 0).2.2
    have hg1 : d.psiCube 5 = solCoord P 15 * (aeval (cubeRestrict P 5) P_o / aeval (cubeRestrict P 5) Q_o) := (hG_ev 1).2.2
    rw [map_div₀, hu0, hu1, hg0, hg1, mul_div_mul_left _ _ hT_ne,
      map_mul, map_div₀, hpowS_embO, map_div₀] at he
    have he_mob : ∀ i : Fin 4, embO (mobRat8 h₀ (toRat (X ⟨i.val, by omega⟩))) =
        mobRat11 h₀ (toRat (X ⟨1 + i.val, by omega⟩)) := fun i ↦ by
      simp only [mobRat8, mobRat11, map_div₀, map_add, map_mul, embO, liftRatEmb_algebraMap, liftRatEmb_toRat, aeval_X]
      fin_cases i <;> rfl
    have he_w : ∀ ℓ : Fin 4, embO (toRat (X ⟨4 + ℓ.val, by omega⟩)) = oddTuple P ⟨4 + ℓ.val, by omega⟩ := fun ℓ ↦ by
      simp only [embO, liftRatEmb_toRat, aeval_X]
    have h0 : embO (mobRat8 h₀ (toRat (X 0))) = mobRat11 h₀ (toRat (X 1)) := he_mob 0
    have h1 : embO (mobRat8 h₀ (toRat (X 1))) = mobRat11 h₀ (toRat (X 2)) := he_mob 1
    have hw2 : embO (toRat (X 6)) = oddTuple P 6 := he_w 2
    have hw3 : embO (toRat (X 7)) = oddTuple P 7 := he_w 3
    have hlo2 : oddTuple P 6 = mobRat11 h₀ (toRat (X 0)) * (aeval (cubeRestrict P 2) P_e / aeval (cubeRestrict P 2) Q_e) /
        (aeval (cubeRestrict P 2) P_o / aeval (cubeRestrict P 2) Q_o) := (hlo_sol 2).2.2.2.2
    have hlo3 : oddTuple P 7 = mobRat11 h₀ (toRat (X 0)) * (aeval (cubeRestrict P 3) P_e / aeval (cubeRestrict P 3) Q_e) /
        (aeval (cubeRestrict P 3) P_o / aeval (cubeRestrict P 3) Q_o) := (hlo_sol 3).2.2.2.2
    have hFl2 : aeval (cubeRestrict P 2) P_e / aeval (cubeRestrict P 2) Q_e =
        algebraMap K _ (α / β) * powS b4 (toRat (X 6)) * powS b5 (toRat (X 7)) * powS b6 (toRat (X 10)) := hF_lo_mon 2
    have hFl3 : aeval (cubeRestrict P 3) P_e / aeval (cubeRestrict P 3) Q_e =
        algebraMap K _ (α / β) * powS b4 (toRat (X 8)) * powS b5 (toRat (X 9)) * powS b6 (toRat (X 10)) := hF_lo_mon 3
    rw [h0, h1, hw2, hw3, hlo2, hlo3, hFl2, hFl3] at he
    have hαβ : algebraMap K (RatF (Fin 11) K) (α / β) ≠ 0 := (map_ne_zero _).mpr (div_ne_zero hα hβ)
    have hsimp : (mobRat11 h₀ (toRat (X 0)) * (algebraMap K _ (α / β) * powS b4 (toRat (X 6)) * powS b5 (toRat (X 7)) * powS b6 (toRat (X 10))) /
          (aeval (cubeRestrict P 2) P_o / aeval (cubeRestrict P 2) Q_o)) /
        (mobRat11 h₀ (toRat (X 0)) * (algebraMap K _ (α / β) * powS b4 (toRat (X 8)) * powS b5 (toRat (X 9)) * powS b6 (toRat (X 10))) /
          (aeval (cubeRestrict P 3) P_o / aeval (cubeRestrict P 3) Q_o)) =
        powS b4 (toRat (X 6) / toRat (X 8)) * powS b5 (toRat (X 7) / toRat (X 9)) /
          ((aeval (cubeRestrict P 2) P_o / aeval (cubeRestrict P 2) Q_o) /
           (aeval (cubeRestrict P 3) P_o / aeval (cubeRestrict P 3) Q_o)) := by
      rw [hpowS_div, hpowS_div]
      have hG2 := div_ne_zero (hlo_sol 2).2.2.1 (hlo_sol 2).2.2.2.1
      have hG3 := div_ne_zero (hlo_sol 3).2.2.1 (hlo_sol 3).2.2.2.1
      field_simp [hmob0_ne, hαβ, hpowS_ne b4 (hX11_ne 8), hpowS_ne b5 (hX11_ne 9), hpowS_ne b6 (hX11_ne 10), hG2, hG3]
    rw [hsimp] at he; exact he.symm
  have hup67_m : (mobRat11 h₀ (toRat (X 3)) / mobRat11 h₀ (toRat (X 4))) *
      powS b4 (powS b5 (toRat (X 6) / toRat (X 7)) * powS b6 (toRat (X 8) / toRat (X 9)) /
        ((aeval (cubeRestrict P 0) P_o / aeval (cubeRestrict P 0) Q_o) /
         (aeval (cubeRestrict P 1) P_o / aeval (cubeRestrict P 1) Q_o))) =
      (aeval (cubeRestrict P 6) P_o / aeval (cubeRestrict P 6) Q_o) /
      (aeval (cubeRestrict P 7) P_o / aeval (cubeRestrict P 7) Q_o) := by
    have h67_id : oddCubeFun d 6 / oddCubeFun d 7 =
        (mobRat8 h₀ (toRat (X 2)) / mobRat8 h₀ (toRat (X 3))) * powS b4 (toRat (X 4) / toRat (X 5)) := by
      have hX_ne : ∀ i : Fin 8, toRat (X i : MvPolynomial (Fin 8) K) ≠ 0 := fun i ↦ toRat_ne_zero_iff.mpr (X_ne_zero i)
      have hαβ : algebraMap K (RatF (Fin 8) K) (α / β) ≠ 0 := (map_ne_zero _).mpr (div_ne_zero hα hβ)
      have hrn_F : ∀ u : Fin 4, toRat (rn u P_e) / toRat (rn u Q_e) =
          algebraMap K (RatF (Fin 8) K) (α / β) *
          powS b4 (toRat (X (oddCubeMap ⟨4 + u.val, by omega⟩ 4))) *
          powS b5 (toRat (X (oddCubeMap ⟨4 + u.val, by omega⟩ 5))) *
          powS b6 (toRat (X (oddCubeMap ⟨4 + u.val, by omega⟩ 6))) := fun u ↦ by
        simp only [rn, hPe_mon, hQe_mon, hSQ_eq, map_mul, map_prod, rename_C, rename_X, toRat_C_eq, map_div₀]
        rw [mul_div_mul_comm, prod_div_sdiff_eq_prod_ite hSP_sub]
        simp only [Finset.prod_insert (by decide : (4 : Fin 8) ∉ ({5, 6} : Finset (Fin 8))),
          Finset.prod_insert (by decide : (5 : Fin 8) ∉ ({6} : Finset (Fin 8))),
          Finset.prod_singleton, powS, b4, b5, b6, decide_eq_true_eq]
        ring
      have hΦ6 : oddCubeFun d 6 = mobRat8 h₀ (toRat (X 2)) * (toRat (rn 2 P_e) / toRat (rn 2 Q_e)) := hΦ_rn 2
      have hΦ7 : oddCubeFun d 7 = mobRat8 h₀ (toRat (X 3)) * (toRat (rn 3 P_e) / toRat (rn 3 Q_e)) := hΦ_rn 3
      have hF2 : toRat (rn 2 P_e) / toRat (rn 2 Q_e) = algebraMap K _ (α / β) * powS b4 (toRat (X 4)) * powS b5 (toRat (X 6)) * powS b6 (toRat (X 7)) := hrn_F 2
      have hF3 : toRat (rn 3 P_e) / toRat (rn 3 Q_e) = algebraMap K _ (α / β) * powS b4 (toRat (X 5)) * powS b5 (toRat (X 6)) * powS b6 (toRat (X 7)) := hrn_F 3
      rw [hΦ6, hΦ7, hF2, hF3, hpowS_div]
      field_simp [hαβ, hpowS_ne b4 (hX_ne 5), hpowS_ne b5 (hX_ne 6), hpowS_ne b6 (hX_ne 7)]
    have he := congrArg embO h67_id
    have hu2 : embO (oddCubeFun d 6) = d.psiCube 6 := hodd_up 2
    have hu3 : embO (oddCubeFun d 7) = d.psiCube 7 := hodd_up 3
    have hg2 : d.psiCube 6 = solCoord P 15 * (aeval (cubeRestrict P 6) P_o / aeval (cubeRestrict P 6) Q_o) := (hG_ev 2).2.2
    have hg3 : d.psiCube 7 = solCoord P 15 * (aeval (cubeRestrict P 7) P_o / aeval (cubeRestrict P 7) Q_o) := (hG_ev 3).2.2
    rw [map_div₀, hu2, hu3, hg2, hg3, mul_div_mul_left _ _ hT_ne,
      map_mul, map_div₀, hpowS_embO, map_div₀] at he
    have he_mob : ∀ i : Fin 4, embO (mobRat8 h₀ (toRat (X ⟨i.val, by omega⟩))) =
        mobRat11 h₀ (toRat (X ⟨1 + i.val, by omega⟩)) := fun i ↦ by
      simp only [mobRat8, mobRat11, map_div₀, map_add, map_mul, embO, liftRatEmb_algebraMap, liftRatEmb_toRat, aeval_X]
      fin_cases i <;> rfl
    have he_w : ∀ ℓ : Fin 4, embO (toRat (X ⟨4 + ℓ.val, by omega⟩)) = oddTuple P ⟨4 + ℓ.val, by omega⟩ := fun ℓ ↦ by
      simp only [embO, liftRatEmb_toRat, aeval_X]
    have h2 : embO (mobRat8 h₀ (toRat (X 2))) = mobRat11 h₀ (toRat (X 3)) := he_mob 2
    have h3 : embO (mobRat8 h₀ (toRat (X 3))) = mobRat11 h₀ (toRat (X 4)) := he_mob 3
    have hw0 : embO (toRat (X 4)) = oddTuple P 4 := he_w 0
    have hw1 : embO (toRat (X 5)) = oddTuple P 5 := he_w 1
    have hlo0 : oddTuple P 4 = mobRat11 h₀ (toRat (X 0)) * (aeval (cubeRestrict P 0) P_e / aeval (cubeRestrict P 0) Q_e) /
        (aeval (cubeRestrict P 0) P_o / aeval (cubeRestrict P 0) Q_o) := (hlo_sol 0).2.2.2.2
    have hlo1 : oddTuple P 5 = mobRat11 h₀ (toRat (X 0)) * (aeval (cubeRestrict P 1) P_e / aeval (cubeRestrict P 1) Q_e) /
        (aeval (cubeRestrict P 1) P_o / aeval (cubeRestrict P 1) Q_o) := (hlo_sol 1).2.2.2.2
    have hFl0 : aeval (cubeRestrict P 0) P_e / aeval (cubeRestrict P 0) Q_e =
        algebraMap K _ (α / β) * powS b4 (toRat (X 5)) * powS b5 (toRat (X 6)) * powS b6 (toRat (X 8)) := hF_lo_mon 0
    have hFl1 : aeval (cubeRestrict P 1) P_e / aeval (cubeRestrict P 1) Q_e =
        algebraMap K _ (α / β) * powS b4 (toRat (X 5)) * powS b5 (toRat (X 7)) * powS b6 (toRat (X 9)) := hF_lo_mon 1
    rw [h2, h3, hw0, hw1, hlo0, hlo1, hFl0, hFl1] at he
    have hαβ : algebraMap K (RatF (Fin 11) K) (α / β) ≠ 0 := (map_ne_zero _).mpr (div_ne_zero hα hβ)
    have hsimp : (mobRat11 h₀ (toRat (X 0)) * (algebraMap K _ (α / β) * powS b4 (toRat (X 5)) * powS b5 (toRat (X 6)) * powS b6 (toRat (X 8))) /
          (aeval (cubeRestrict P 0) P_o / aeval (cubeRestrict P 0) Q_o)) /
        (mobRat11 h₀ (toRat (X 0)) * (algebraMap K _ (α / β) * powS b4 (toRat (X 5)) * powS b5 (toRat (X 7)) * powS b6 (toRat (X 9))) /
          (aeval (cubeRestrict P 1) P_o / aeval (cubeRestrict P 1) Q_o)) =
        powS b5 (toRat (X 6) / toRat (X 7)) * powS b6 (toRat (X 8) / toRat (X 9)) /
          ((aeval (cubeRestrict P 0) P_o / aeval (cubeRestrict P 0) Q_o) /
           (aeval (cubeRestrict P 1) P_o / aeval (cubeRestrict P 1) Q_o)) := by
      rw [hpowS_div, hpowS_div]
      have hG0 := div_ne_zero (hlo_sol 0).2.2.1 (hlo_sol 0).2.2.2.1
      have hG1 := div_ne_zero (hlo_sol 1).2.2.1 (hlo_sol 1).2.2.2.1
      field_simp [hmob0_ne, hαβ, hpowS_ne b4 (hX11_ne 5), hpowS_ne b5 (hX11_ne 7), hpowS_ne b6 (hX11_ne 9), hG0, hG1]
    rw [hsimp] at he; exact he.symm
  -- Helper: log-deriv of `A = B` when `A = u * powS b (X k) * C` and `∂_k u = ∂_k C = 0`!
  have hlog_powS : ∀ {n : ℕ} (b : Bool) (u : Fin n),
      pderivFrac u (powS b (toRat (X u))) / powS b (toRat (X u)) =
      algebraMap K (RatF (Fin n) K) (sgn b) / toRat (X u) := by
    intro n b u
    have hXu : toRat (X u : MvPolynomial (Fin n) K) ≠ 0 := toRat_ne_zero_iff.mpr (X_ne_zero u)
    cases b <;> simp only [powS, sgn, ↓reduceIte, Bool.false_eq_true, map_one, map_neg]
    · rw [pderivFrac_inv, pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]; field_simp [hXu]
    · rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]
  have hpowS_comp : ∀ {n : ℕ} (b₁ b₂ : Bool) (x : RatF (Fin n) K), powS b₁ (powS b₂ x) = powS (b₁ == b₂) x := fun b₁ b₂ x ↦ by
    cases b₁ <;> cases b₂ <;> simp [powS, inv_inv]
  -- Extract `G = g₀ * powS (b4 == b5) (X 1) * powS (b6 == b4) (X 2) * powS (b6 == b5) (X 3)`!
  let G := toRat P_o / toRat Q_o
  have hG_ne : G ≠ 0 := div_ne_zero (toRat_ne_zero_iff.mpr hPo_ne) (toRat_ne_zero_iff.mpr hQo_ne)
  have hG_log : ∀ (s : Fin 8) (b : Bool),
      (s = 1 ∧ b = (b4 == b5)) ∨ (s = 2 ∧ b = (b6 == b4)) ∨ (s = 3 ∧ b = (b6 == b5)) →
      pderivFrac s G / G = algebraMap K (RatF (Fin 8) K) (sgn b) / toRat (X s) := by
    intro s b hsb
    have hpull : ∀ (f : Fin 8 → Fin 11),
        (∀ x ∈ ({1, 2, 3} : Finset (Fin 8)), ∀ y ∈ ({1, 2, 3} : Finset (Fin 8)), f x = f y → x = y) →
        pderivFrac (f s) (toRat (rename f P_o) / toRat (rename f Q_o)) /
          (toRat (rename f P_o) / toRat (rename f Q_o)) =
          algebraMap K (RatF (Fin 11) K) (sgn b) / toRat (X (f s)) →
        pderivFrac s G / G = algebraMap K (RatF (Fin 8) K) (sgn b) / toRat (X s) := by
      intro f hfinj heq
      have hs3 : s ∈ ({1, 2, 3} : Finset (Fin 8)) := by rcases hsb with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
      have hpd_ren : ∀ T : MvPolynomial (Fin 8) K, T.vars ⊆ {1, 2, 3} →
          pderiv (f s) (rename f T) = rename f (pderiv s T) := fun T hTv ↦
        pderiv_rename_of_injOn_gen hfinj hTv hs3
      have hren_ne : ∀ T : MvPolynomial (Fin 8) K, T.vars ⊆ {1, 2, 3} → T ≠ 0 → toRat (rename f T) ≠ 0 := by
        intro T hTv hT0; refine toRat_ne_zero_iff.mpr fun h0 ↦ hT0 ?_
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
        have hid : rename (g ∘ f) T = T := by
          conv_rhs => rw [← aeval_X_left_apply T]
          rw [rename_eq_aeval]
          exact aeval_congr_vars fun x hx ↦ by simp only [Function.comp_apply, hgf x (hTv hx)]
        rwa [hid] at hcomp
      have hpol : rename f (X s * (Q_o * pderiv s P_o - P_o * pderiv s Q_o) - C (sgn b) * P_o * Q_o) = 0 := by
        apply toRat_injective
        rw [pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat, hpd_ren P_o hPo_v, hpd_ren Q_o hQo_v] at heq
        field_simp [hren_ne P_o hPo_v hPo_ne, hren_ne Q_o hQo_v hQo_ne, hX11_ne (f s)] at heq
        simp only [map_sub, map_mul, rename_C, rename_X, toRat_zero, toRat_C_eq]
        linear_combination heq
      have hpol8 : X s * (Q_o * pderiv s P_o - P_o * pderiv s Q_o) - C (sgn b) * P_o * Q_o = 0 := by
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
        have hv : (X s * (Q_o * pderiv s P_o - P_o * pderiv s Q_o) - C (sgn b) * P_o * Q_o).vars ⊆ {1, 2, 3} := by
          classical
          refine (vars_sub_subset _).trans (union_subset ((vars_mul _ _).trans (union_subset (by rw [vars_X]; exact Finset.singleton_subset_iff.mpr hs3)
            ((vars_sub_subset _).trans (union_subset
              ((vars_mul _ _).trans (union_subset hQo_v ((vars_pderiv_subset _ _).trans hPo_v)))
              ((vars_mul _ _).trans (union_subset hPo_v ((vars_pderiv_subset _ _).trans hQo_v)))))))
            ((vars_mul _ _).trans (union_subset ((vars_mul _ _).trans (union_subset (by simp) hPo_v)) hQo_v)))
        have hid : rename (g ∘ f) (X s * (Q_o * pderiv s P_o - P_o * pderiv s Q_o) - C (sgn b) * P_o * Q_o) =
            X s * (Q_o * pderiv s P_o - P_o * pderiv s Q_o) - C (sgn b) * P_o * Q_o := by
          conv_rhs => rw [← aeval_X_left_apply (X s * (Q_o * pderiv s P_o - P_o * pderiv s Q_o) - C (sgn b) * P_o * Q_o)]
          rw [rename_eq_aeval]
          exact aeval_congr_vars fun x hx ↦ by simp only [Function.comp_apply, hgf x (hv hx)]
        rwa [hid] at hcomp
      have hr := congrArg toRat hpol8
      simp only [toRat_sub, toRat_mul, toRat_zero, toRat_C_eq] at hr
      simp only [G, pderivFrac_div, pderivFrac_toRat]
      field_simp [toRat_ne_zero_iff.mpr hPo_ne, toRat_ne_zero_iff.mpr hQo_ne, toRat_ne_zero_iff.mpr (X_ne_zero s)]
      linear_combination hr
    -- Helper: if `A * powS b (X u) = C / D` where `A, D ≠ 0` and `∂_u A = ∂_u D = 0`, then `∂_u C / C = sgn b / X u`!
    have hlog_extract : ∀ (u : Fin 11) (b' : Bool) (A C D : RatF (Fin 11) K),
        A ≠ 0 → C ≠ 0 → D ≠ 0 → pderivFrac u A = 0 → pderivFrac u D = 0 →
        A * powS b' (toRat (X u)) = C / D →
        pderivFrac u C / C = algebraMap K (RatF (Fin 11) K) (sgn b') / toRat (X u) := fun u b' A C D hA hC hD hdA hdD hEq ↦ by
      have hd := congrArg (pderivFrac u) hEq
      rw [pderivFrac_mul, hdA, zero_mul, zero_add, pderivFrac_div, hdD, mul_zero, sub_zero] at hd
      have h1 : A * pderivFrac u (powS b' (toRat (X u))) / (A * powS b' (toRat (X u))) =
          (pderivFrac u C * D / D ^ 2) / (C / D) := by rw [hd, hEq]
      have h2 : pderivFrac u (powS b' (toRat (X u))) / powS b' (toRat (X u)) = pderivFrac u C / C := by
        field_simp [hA, hC, hD, hpowS_ne b' (hX11_ne u)] at h1 ⊢; linear_combination h1
      rw [← h2, hlog_powS]
    have hfree11 : ∀ (c : Fin 8) (u : Fin 11) (T : MvPolynomial (Fin 8) K), T.vars ⊆ {1, 2, 3} →
        (∀ x ∈ ({1, 2, 3} : Finset (Fin 8)), pderivFrac u (cubeRestrict P c x) = 0) →
        pderivFrac u (aeval (cubeRestrict P c) T) = 0 := fun c u T hTv h0 ↦ by
      rw [pderivFrac_aeval, Finset.sum_eq_zero]
      intro x _; by_cases hx : x ∈ T.vars
      · rw [h0 x (hTv hx), mul_zero]
      · rw [pderiv_eq_zero_of_notMem_vars hx, map_zero, zero_mul]
    have hmob11_free : ∀ (i u : Fin 11), i ≠ u → pderivFrac u (mobRat11 h₀ (toRat (X i))) = 0 := fun i u hiu ↦ by
      simp only [mobRat11, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hiu, toRat_zero,
        zero_mul, mul_zero, add_zero, sub_self, zero_div]
    have hmob11_ne : ∀ i : Fin 11, mobRat11 h₀ (toRat (X i)) ≠ 0 := fun i ↦ by
      have hden : algebraMap K (RatF (Fin 11) K) h₀.2.2.1 * toRat (X i) + algebraMap K _ h₀.2.2.2 ≠ 0 := fun h0 ↦ by
        have hp : C h₀.2.2.1 * X i + C h₀.2.2.2 = (0 : MvPolynomial (Fin 11) K) :=
          toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero, htoC11, htoC11]; exact h0)
        have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) hp
        have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (1 : K))) hp
        simp at e0 e1; exact hh₀ (by simp [gdet, e0, show h₀.2.2.1 = 0 by linear_combination e1 - e0])
      have hnum : algebraMap K (RatF (Fin 11) K) h₀.1 * toRat (X i) + algebraMap K _ h₀.2.1 ≠ 0 := fun h0 ↦ by
        have hp : C h₀.1 * X i + C h₀.2.1 = (0 : MvPolynomial (Fin 11) K) :=
          toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero, htoC11, htoC11]; exact h0)
        have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) hp
        have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (1 : K))) hp
        simp at e0 e1; exact hh₀ (by simp [gdet, e0, show h₀.1 = 0 by linear_combination e1 - e0])
      exact div_ne_zero hnum hden
    have hpow_free : ∀ (b' : Bool) (i u : Fin 11), i ≠ u → pderivFrac u (powS b' (toRat (X i))) = 0 := fun b' i u hiu ↦ by
      cases b' <;> simp [powS, pderivFrac_inv, pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hiu]
    rcases hsb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- `s = 1`, `b = (b4 == b5)`: extract `X 6` from `hup67_m`!
      let f6 : Fin 8 → Fin 11 := fun x ↦ if x = 1 then 6 else if x = 2 then 8 else if x = 3 then 10 else 0
      refine hpull f6 f6_123_inj ?_
      have hcr6 : ∀ T : MvPolynomial (Fin 8) K, T.vars ⊆ {1, 2, 3} → aeval (cubeRestrict P 6) T = toRat (rename f6 T) := fun T hTv ↦ by
        rw [← toRat_rename_eq_aeval]; refine aeval_congr_vars fun x hx ↦ ?_
        have : x = 1 ∨ x = 2 ∨ x = 3 := by have := hTv hx; simp at this; tauto
        rcases this with rfl | rfl | rfl <;> rfl
      rw [← hcr6 P_o hPo_v, ← hcr6 Q_o hQo_v]
      have hEq : ((mobRat11 h₀ (toRat (X 3)) / mobRat11 h₀ (toRat (X 4))) *
          (powS b4 (powS b6 (toRat (X 8) / toRat (X 9)) / powS b5 (toRat (X 7)) /
            ((aeval (cubeRestrict P 0) P_o / aeval (cubeRestrict P 0) Q_o) /
             (aeval (cubeRestrict P 1) P_o / aeval (cubeRestrict P 1) Q_o))))) *
          powS (b4 == b5) (toRat (X 6)) =
          (aeval (cubeRestrict P 6) P_o / aeval (cubeRestrict P 6) Q_o) /
          (aeval (cubeRestrict P 7) P_o / aeval (cubeRestrict P 7) Q_o) := by
        rw [← hup67_m, ← hpowS_comp]; simp only [hpowS_div, hpowS_mul]; ring
      refine hlog_extract 6 (b4 == b5) _ _ _ ?_ (div_ne_zero (hG_ev 2).1 (hG_ev 2).2.1) (div_ne_zero (hG_ev 3).1 (hG_ev 3).2.1) ?_ ?_ hEq
      · exact mul_ne_zero (div_ne_zero (hmob11_ne 3) (hmob11_ne 4))
          (hpowS_ne b4 (div_ne_zero (div_ne_zero (hpowS_ne b6 (div_ne_zero (hX11_ne 8) (hX11_ne 9))) (hpowS_ne b5 (hX11_ne 7)))
            (div_ne_zero (div_ne_zero (hlo_sol 0).2.2.1 (hlo_sol 0).2.2.2.1) (div_ne_zero (hlo_sol 1).2.2.1 (hlo_sol 1).2.2.2.1))))
      · have hp0 : ∀ b' : Bool, ∀ z : RatF (Fin 11) K, pderivFrac 6 z = 0 → pderivFrac 6 (powS b' z) = 0 := fun b' z hz ↦ by
          cases b' <;> simp [powS, pderivFrac_inv, hz]
        refine by
          rw [pderivFrac_mul, pderivFrac_div, hmob11_free 3 6 (by decide), hmob11_free 4 6 (by decide),
            zero_mul, mul_zero, sub_self, zero_div, zero_mul, zero_add, hp0]
          · simp
          · rw [pderivFrac_div, pderivFrac_div, hp0 b6 _ (by rw [pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat, pderiv_X, pderiv_X,
              Pi.single_eq_of_ne (by decide : (8 : Fin 11) ≠ 6), Pi.single_eq_of_ne (by decide : (9 : Fin 11) ≠ 6)]; simp),
              hpow_free b5 7 6 (by decide),
              pderivFrac_div, pderivFrac_div, pderivFrac_div,
              hfree11 0 6 P_o hPo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
              hfree11 0 6 Q_o hQo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
              hfree11 1 6 P_o hPo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
              hfree11 1 6 Q_o hQo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X])]
            simp
      · change pderivFrac 6 (aeval (cubeRestrict P 7) P_o / aeval (cubeRestrict P 7) Q_o) = 0
        rw [pderivFrac_div,
          hfree11 7 6 P_o hPo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
          hfree11 7 6 Q_o hQo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X])]; simp
    · -- `s = 2`, `b = (b6 == b4)`: extract `X 6` from `hup45_m`!
      let f4 : Fin 8 → Fin 11 := fun x ↦ if x = 1 then 5 else if x = 2 then 6 else if x = 3 then 7 else 0
      refine hpull f4 f4_123_inj ?_
      have hcr4 : ∀ T : MvPolynomial (Fin 8) K, T.vars ⊆ {1, 2, 3} → aeval (cubeRestrict P 4) T = toRat (rename f4 T) := fun T hTv ↦ by
        rw [← toRat_rename_eq_aeval]; refine aeval_congr_vars fun x hx ↦ ?_
        have : x = 1 ∨ x = 2 ∨ x = 3 := by have := hTv hx; simp at this; tauto
        rcases this with rfl | rfl | rfl <;> rfl
      rw [← hcr4 P_o hPo_v, ← hcr4 Q_o hQo_v]
      have hEq : ((mobRat11 h₀ (toRat (X 1)) / mobRat11 h₀ (toRat (X 2))) *
          (powS b6 (powS b5 (toRat (X 7) / toRat (X 9)) / powS b4 (toRat (X 8)) /
            ((aeval (cubeRestrict P 2) P_o / aeval (cubeRestrict P 2) Q_o) /
             (aeval (cubeRestrict P 3) P_o / aeval (cubeRestrict P 3) Q_o))))) *
          powS (b6 == b4) (toRat (X 6)) =
          (aeval (cubeRestrict P 4) P_o / aeval (cubeRestrict P 4) Q_o) /
          (aeval (cubeRestrict P 5) P_o / aeval (cubeRestrict P 5) Q_o) := by
        rw [← hup45_m, ← hpowS_comp]; simp only [hpowS_div, hpowS_mul]; ring
      refine hlog_extract 6 (b6 == b4) _ _ _ ?_ (div_ne_zero (hG_ev 0).1 (hG_ev 0).2.1) (div_ne_zero (hG_ev 1).1 (hG_ev 1).2.1) ?_ ?_ hEq
      · exact mul_ne_zero (div_ne_zero (hmob11_ne 1) (hmob11_ne 2))
          (hpowS_ne b6 (div_ne_zero (div_ne_zero (hpowS_ne b5 (div_ne_zero (hX11_ne 7) (hX11_ne 9))) (hpowS_ne b4 (hX11_ne 8)))
            (div_ne_zero (div_ne_zero (hlo_sol 2).2.2.1 (hlo_sol 2).2.2.2.1) (div_ne_zero (hlo_sol 3).2.2.1 (hlo_sol 3).2.2.2.1))))
      · have hp0 : ∀ b' : Bool, ∀ z : RatF (Fin 11) K, pderivFrac 6 z = 0 → pderivFrac 6 (powS b' z) = 0 := fun b' z hz ↦ by
          cases b' <;> simp [powS, pderivFrac_inv, hz]
        refine by
          rw [pderivFrac_mul, pderivFrac_div, hmob11_free 1 6 (by decide), hmob11_free 2 6 (by decide),
            zero_mul, mul_zero, sub_self, zero_div, zero_mul, zero_add, hp0]
          · simp
          · rw [pderivFrac_div, pderivFrac_div, hp0 b5 _ (by rw [pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat, pderiv_X, pderiv_X,
              Pi.single_eq_of_ne (by decide : (7 : Fin 11) ≠ 6), Pi.single_eq_of_ne (by decide : (9 : Fin 11) ≠ 6)]; simp),
              hpow_free b4 8 6 (by decide),
              pderivFrac_div, pderivFrac_div, pderivFrac_div,
              hfree11 2 6 P_o hPo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
              hfree11 2 6 Q_o hQo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
              hfree11 3 6 P_o hPo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
              hfree11 3 6 Q_o hQo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X])]
            simp
      · change pderivFrac 6 (aeval (cubeRestrict P 5) P_o / aeval (cubeRestrict P 5) Q_o) = 0
        rw [pderivFrac_div,
          hfree11 5 6 P_o hPo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
          hfree11 5 6 Q_o hQo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X])]; simp
    · -- `s = 3`, `b = (b6 == b5)`: extract `X 7` from `hup45_m`!
      let f4 : Fin 8 → Fin 11 := fun x ↦ if x = 1 then 5 else if x = 2 then 6 else if x = 3 then 7 else 0
      refine hpull f4 f4_123_inj ?_
      have hcr4 : ∀ T : MvPolynomial (Fin 8) K, T.vars ⊆ {1, 2, 3} → aeval (cubeRestrict P 4) T = toRat (rename f4 T) := fun T hTv ↦ by
        rw [← toRat_rename_eq_aeval]; refine aeval_congr_vars fun x hx ↦ ?_
        have : x = 1 ∨ x = 2 ∨ x = 3 := by have := hTv hx; simp at this; tauto
        rcases this with rfl | rfl | rfl <;> rfl
      rw [← hcr4 P_o hPo_v, ← hcr4 Q_o hQo_v]
      have hEq : ((mobRat11 h₀ (toRat (X 1)) / mobRat11 h₀ (toRat (X 2))) *
          (powS b6 (powS b4 (toRat (X 6) / toRat (X 8)) / powS b5 (toRat (X 9)) /
            ((aeval (cubeRestrict P 2) P_o / aeval (cubeRestrict P 2) Q_o) /
             (aeval (cubeRestrict P 3) P_o / aeval (cubeRestrict P 3) Q_o))))) *
          powS (b6 == b5) (toRat (X 7)) =
          (aeval (cubeRestrict P 4) P_o / aeval (cubeRestrict P 4) Q_o) /
          (aeval (cubeRestrict P 5) P_o / aeval (cubeRestrict P 5) Q_o) := by
        rw [← hup45_m, ← hpowS_comp]; simp only [hpowS_div, hpowS_mul]; ring
      refine hlog_extract 7 (b6 == b5) _ _ _ ?_ (div_ne_zero (hG_ev 0).1 (hG_ev 0).2.1) (div_ne_zero (hG_ev 1).1 (hG_ev 1).2.1) ?_ ?_ hEq
      · exact mul_ne_zero (div_ne_zero (hmob11_ne 1) (hmob11_ne 2))
          (hpowS_ne b6 (div_ne_zero (div_ne_zero (hpowS_ne b4 (div_ne_zero (hX11_ne 6) (hX11_ne 8))) (hpowS_ne b5 (hX11_ne 9)))
            (div_ne_zero (div_ne_zero (hlo_sol 2).2.2.1 (hlo_sol 2).2.2.2.1) (div_ne_zero (hlo_sol 3).2.2.1 (hlo_sol 3).2.2.2.1))))
      · have hp0 : ∀ b' : Bool, ∀ z : RatF (Fin 11) K, pderivFrac 7 z = 0 → pderivFrac 7 (powS b' z) = 0 := fun b' z hz ↦ by
          cases b' <;> simp [powS, pderivFrac_inv, hz]
        refine by
          rw [pderivFrac_mul, pderivFrac_div, hmob11_free 1 7 (by decide), hmob11_free 2 7 (by decide),
            zero_mul, mul_zero, sub_self, zero_div, zero_mul, zero_add, hp0]
          · simp
          · rw [pderivFrac_div, pderivFrac_div, hp0 b4 _ (by rw [pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat, pderiv_X, pderiv_X,
              Pi.single_eq_of_ne (by decide : (6 : Fin 11) ≠ 7), Pi.single_eq_of_ne (by decide : (8 : Fin 11) ≠ 7)]; simp),
              hpow_free b5 9 7 (by decide),
              pderivFrac_div, pderivFrac_div, pderivFrac_div,
              hfree11 2 7 P_o hPo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
              hfree11 2 7 Q_o hQo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
              hfree11 3 7 P_o hPo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
              hfree11 3 7 Q_o hQo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X])]
            simp
      · change pderivFrac 7 (aeval (cubeRestrict P 5) P_o / aeval (cubeRestrict P 5) Q_o) = 0
        rw [pderivFrac_div,
          hfree11 5 7 P_o hPo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
          hfree11 5 7 Q_o hQo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X])]; simp
  let b1 : Bool := (b4 == b5)
  let b2 : Bool := (b6 == b4)
  let b3 : Bool := (b6 == b5)
  have hG_mon : ∃ g₀ : K, g₀ ≠ 0 ∧ G = algebraMap K _ g₀ * powS b1 (toRat (X 1)) * powS b2 (toRat (X 2)) * powS b3 (toRat (X 3)) := by
    let U := G / (powS b1 (toRat (X 1)) * powS b2 (toRat (X 2)) * powS b3 (toRat (X 3)))
    have hX_ne : ∀ i : Fin 8, toRat (X i : MvPolynomial (Fin 8) K) ≠ 0 := fun i ↦ toRat_ne_zero_iff.mpr (X_ne_zero i)
    have hU0 : ∀ j : Fin 8, pderivFrac j U = 0 := fun j ↦ by
      have hG_free : ∀ v : Fin 8, v ∉ ({1, 2, 3} : Finset (Fin 8)) → pderivFrac v G = 0 := fun v hv ↦ by
        have hPv : pderiv v P_o = 0 := pderiv_eq_zero_of_notMem_vars (fun hm ↦ hv (hPo_v hm))
        have hQv : pderiv v Q_o = 0 := pderiv_eq_zero_of_notMem_vars (fun hm ↦ hv (hQo_v hm))
        simp only [G, pderivFrac_div, pderivFrac_toRat, hPv, hQv, toRat_zero, zero_mul, mul_zero, sub_self, zero_div]
      have hpow_free8 : ∀ (b' : Bool) (i v : Fin 8), i ≠ v → pderivFrac v (powS b' (toRat (X i))) = 0 := fun b' i v hiv ↦ by
        cases b' <;> simp [powS, pderivFrac_inv, pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hiv]
      have hfin8 : ∀ x : Fin 8, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
      rcases hfin8 j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [U, pderivFrac_div, pderivFrac_mul, hG_free 0 (by decide),
          hpow_free8 b1 1 0 (by decide), hpow_free8 b2 2 0 (by decide), hpow_free8 b3 3 0 (by decide),
          zero_mul, mul_zero, add_zero, sub_self, zero_div]
      · have h1 := hG_log 1 b1 (Or.inl ⟨rfl, rfl⟩); have hL1 := hlog_powS b1 (1 : Fin 8)
        rw [← hL1] at h1
        have hpd_G : pderivFrac 1 G * powS b1 (toRat (X 1)) = G * pderivFrac 1 (powS b1 (toRat (X 1))) := by
          field_simp [hG_ne, hpowS_ne b1 (hX_ne 1)] at h1; linear_combination h1
        simp only [U, pderivFrac_div, pderivFrac_mul, hpow_free8 b2 2 1 (by decide), hpow_free8 b3 3 1 (by decide),
          mul_zero, add_zero, div_eq_zero_iff]
        left; linear_combination powS b2 (toRat (X 2)) * powS b3 (toRat (X 3)) * hpd_G
      · have h2 := hG_log 2 b2 (Or.inr (Or.inl ⟨rfl, rfl⟩)); have hL2 := hlog_powS b2 (2 : Fin 8)
        rw [← hL2] at h2
        have hpd_G : pderivFrac 2 G * powS b2 (toRat (X 2)) = G * pderivFrac 2 (powS b2 (toRat (X 2))) := by
          field_simp [hG_ne, hpowS_ne b2 (hX_ne 2)] at h2; linear_combination h2
        simp only [U, pderivFrac_div, pderivFrac_mul, hpow_free8 b1 1 2 (by decide), hpow_free8 b3 3 2 (by decide),
          zero_mul, mul_zero, zero_add, add_zero, div_eq_zero_iff]
        left; linear_combination powS b1 (toRat (X 1)) * powS b3 (toRat (X 3)) * hpd_G
      · have h3 := hG_log 3 b3 (Or.inr (Or.inr ⟨rfl, rfl⟩)); have hL3 := hlog_powS b3 (3 : Fin 8)
        rw [← hL3] at h3
        have hpd_G : pderivFrac 3 G * powS b3 (toRat (X 3)) = G * pderivFrac 3 (powS b3 (toRat (X 3))) := by
          field_simp [hG_ne, hpowS_ne b3 (hX_ne 3)] at h3; linear_combination h3
        simp only [U, pderivFrac_div, pderivFrac_mul, hpow_free8 b1 1 3 (by decide), hpow_free8 b2 2 3 (by decide),
          zero_mul, mul_zero, zero_add, add_zero, div_eq_zero_iff]
        left; linear_combination powS b1 (toRat (X 1)) * powS b2 (toRat (X 2)) * hpd_G
      · simp only [U, pderivFrac_div, pderivFrac_mul, hG_free 4 (by decide),
          hpow_free8 b1 1 4 (by decide), hpow_free8 b2 2 4 (by decide), hpow_free8 b3 3 4 (by decide),
          zero_mul, mul_zero, add_zero, sub_self, zero_div]
      · simp only [U, pderivFrac_div, pderivFrac_mul, hG_free 5 (by decide),
          hpow_free8 b1 1 5 (by decide), hpow_free8 b2 2 5 (by decide), hpow_free8 b3 3 5 (by decide),
          zero_mul, mul_zero, add_zero, sub_self, zero_div]
      · simp only [U, pderivFrac_div, pderivFrac_mul, hG_free 6 (by decide),
          hpow_free8 b1 1 6 (by decide), hpow_free8 b2 2 6 (by decide), hpow_free8 b3 3 6 (by decide),
          zero_mul, mul_zero, add_zero, sub_self, zero_div]
      · simp only [U, pderivFrac_div, pderivFrac_mul, hG_free 7 (by decide),
          hpow_free8 b1 1 7 (by decide), hpow_free8 b2 2 7 (by decide), hpow_free8 b3 3 7 (by decide),
          zero_mul, mul_zero, add_zero, sub_self, zero_div]
    obtain ⟨g₀, hg₀⟩ := exists_eq_algebraMap_of_pderivFrac_eq_zero hU0
    have hden_ne : powS b1 (toRat (X 1)) * powS b2 (toRat (X 2)) * powS b3 (toRat (X 3)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hpowS_ne b1 (hX_ne 1)) (hpowS_ne b2 (hX_ne 2))) (hpowS_ne b3 (hX_ne 3))
    have hG_eq : G = algebraMap K _ g₀ * powS b1 (toRat (X 1)) * powS b2 (toRat (X 2)) * powS b3 (toRat (X 3)) := by
      have h := div_eq_iff hden_ne |>.mp hg₀; linear_combination h
    exact ⟨g₀, fun h0 ↦ hG_ne (by rw [hG_eq, h0, map_zero, zero_mul, zero_mul, zero_mul]), hG_eq⟩
  obtain ⟨g₀, hg₀, hG_eq⟩ := hG_mon
  -- Extract `mobRat8 h₀ (X 0) = h_c * powS b0 (X 0)` (`b0 := (b6 == b1)`) from `hup45_m` wrt `X 1`!
  let b0 : Bool := (b6 == b1)
  have hh0_mon : ∃ h_c : K, h_c ≠ 0 ∧ mobRat8 h₀ (toRat (X 0)) = algebraMap K _ h_c * powS b0 (toRat (X 0)) := by
    have hG_lo2 : aeval (cubeRestrict P 2) P_o / aeval (cubeRestrict P 2) Q_o =
        algebraMap K _ g₀ * powS b1 (toRat (X 1)) * powS b2 (toRat (X 3)) * powS b3 (toRat (X 4)) := by
      let S123 : Finset (Fin 8) := (if b1 then {1} else ∅) ∪ (if b2 then {2} else ∅) ∪ (if b3 then {3} else ∅)
      have hS123_sub : S123 ⊆ {1, 2, 3} := union_subset (union_subset (by cases b1 <;> decide) (by cases b2 <;> decide)) (by cases b3 <;> decide)
      have hS123_mem : (1 ∈ S123 ↔ b1 = true) ∧ (2 ∈ S123 ↔ b2 = true) ∧ (3 ∈ S123 ↔ b3 = true) := by
        cases hb1 : b1 <;> cases hb2 : b2 <;> cases hb3 : b3 <;> simp [S123, hb1, hb2, hb3]
      have hpol : P_o * (∏ v ∈ ({1, 2, 3} : Finset (Fin 8)) \ S123, X v) =
          C g₀ * (∏ v ∈ S123, X v) * Q_o := by
        apply toRat_injective
        have hX_ne : ∀ i : Fin 8, toRat (X i : MvPolynomial (Fin 8) K) ≠ 0 := fun i ↦ toRat_ne_zero_iff.mpr (X_ne_zero i)
        have hprod8 : (∏ v ∈ S123, toRat (X v : MvPolynomial (Fin 8) K)) /
            (∏ v ∈ ({1, 2, 3} : Finset (Fin 8)) \ S123, toRat (X v : MvPolynomial (Fin 8) K)) =
            powS b1 (toRat (X 1)) * powS b2 (toRat (X 2)) * powS b3 (toRat (X 3)) := by
          rw [prod_div_sdiff_eq_prod_ite hS123_sub]
          simp only [Finset.prod_insert (by decide : (1 : Fin 8) ∉ ({2, 3} : Finset (Fin 8))),
            Finset.prod_insert (by decide : (2 : Fin 8) ∉ ({3} : Finset (Fin 8))),
            Finset.prod_singleton, hS123_mem.1, hS123_mem.2.1, hS123_mem.2.2, powS]
          ring
        have hM0 : (∏ v ∈ ({1, 2, 3} : Finset (Fin 8)) \ S123, toRat (X v : MvPolynomial (Fin 8) K)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun v _ ↦ hX_ne v
        simp only [G] at hG_eq
        rw [mul_assoc (algebraMap K _ g₀), mul_assoc (algebraMap K _ g₀), ← hprod8] at hG_eq
        simp only [toRat_mul, toRat_C_eq, toRat_prod]
        field_simp [toRat_ne_zero_iff.mpr hQo_ne, hM0] at hG_eq ⊢
        linear_combination hG_eq
      have hev := congrArg (aeval (cubeRestrict P 2)) hpol
      have hcr2 : ∀ s ∈ ({1, 2, 3} : Finset (Fin 8)),
          cubeRestrict P 2 s = toRat (X (if s = 1 then (1 : Fin 11) else if s = 2 then 3 else 4)) := fun s hs ↦ by
        simp at hs; rcases hs with rfl | rfl | rfl <;> rfl
      have hPev : aeval (cubeRestrict P 2) (∏ v ∈ S123, (X v : MvPolynomial (Fin 8) K)) =
          ∏ v ∈ S123, toRat (X (if v = 1 then (1 : Fin 11) else if v = 2 then 3 else 4) : MvPolynomial (Fin 11) K) := by
        rw [map_prod]; exact Finset.prod_congr rfl fun v hv ↦ by rw [aeval_X, hcr2 v (hS123_sub hv)]
      have hQev : aeval (cubeRestrict P 2) (∏ v ∈ ({1, 2, 3} : Finset (Fin 8)) \ S123, (X v : MvPolynomial (Fin 8) K)) =
          ∏ v ∈ ({1, 2, 3} : Finset (Fin 8)) \ S123, toRat (X (if v = 1 then (1 : Fin 11) else if v = 2 then 3 else 4) : MvPolynomial (Fin 11) K) := by
        rw [map_prod]; exact Finset.prod_congr rfl fun v hv ↦ by rw [aeval_X, hcr2 v (Finset.mem_sdiff.mp hv).1]
      have hprod11 : (∏ v ∈ S123, toRat (X (if v = 1 then (1 : Fin 11) else if v = 2 then 3 else 4) : MvPolynomial (Fin 11) K)) /
          (∏ v ∈ ({1, 2, 3} : Finset (Fin 8)) \ S123, toRat (X (if v = 1 then (1 : Fin 11) else if v = 2 then 3 else 4) : MvPolynomial (Fin 11) K)) =
          powS b1 (toRat (X 1)) * powS b2 (toRat (X 3)) * powS b3 (toRat (X 4)) := by
        rw [prod_div_sdiff_eq_prod_ite hS123_sub]
        simp only [Finset.prod_insert (by decide : (1 : Fin 8) ∉ ({2, 3} : Finset (Fin 8))),
          Finset.prod_insert (by decide : (2 : Fin 8) ∉ ({3} : Finset (Fin 8))),
          Finset.prod_singleton, hS123_mem.1, hS123_mem.2.1, hS123_mem.2.2, powS]
        simp only [show (2 : Fin 8) ≠ 1 by decide, show (3 : Fin 8) ≠ 1 by decide, show (3 : Fin 8) ≠ 2 by decide, ↓reduceIte]
        ring
      have hM11 : (∏ v ∈ ({1, 2, 3} : Finset (Fin 8)) \ S123, toRat (X (if v = 1 then (1 : Fin 11) else if v = 2 then 3 else 4) : MvPolynomial (Fin 11) K)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun v _ ↦ hX11_ne _
      simp only [map_mul, aeval_C, hPev, hQev] at hev
      have hQ2 : aeval (cubeRestrict P 2) Q_o ≠ 0 := (hlo_sol 2).2.2.2.1
      rw [mul_assoc (algebraMap K _ g₀), mul_assoc (algebraMap K _ g₀), ← hprod11]
      field_simp [hQ2, hM11]; linear_combination hev
    rw [hG_lo2] at hup45_m
    -- Separate `X 1` in `hup45_m`: `mobRat11 h₀ (X 1) / powS b0 (X 1)` equals an `X 1`-free expression!
    have hratio_d1 : pderivFrac 1 (mobRat11 h₀ (toRat (X 1)) / powS b0 (toRat (X 1))) = 0 := by
      have hEq : mobRat11 h₀ (toRat (X 1)) / powS b0 (toRat (X 1)) =
          mobRat11 h₀ (toRat (X 2)) *
          ((aeval (cubeRestrict P 4) P_o / aeval (cubeRestrict P 4) Q_o) /
           (aeval (cubeRestrict P 5) P_o / aeval (cubeRestrict P 5) Q_o)) /
          powS b6 (powS b4 (toRat (X 6) / toRat (X 8)) * powS b5 (toRat (X 7) / toRat (X 9)) /
            ((algebraMap K _ g₀ * powS b2 (toRat (X 3)) * powS b3 (toRat (X 4))) /
             (aeval (cubeRestrict P 3) P_o / aeval (cubeRestrict P 3) Q_o))) := by
        have hmob2_ne : mobRat11 h₀ (toRat (X 2)) ≠ 0 := by
          have hden : algebraMap K (RatF (Fin 11) K) h₀.2.2.1 * toRat (X 2) + algebraMap K _ h₀.2.2.2 ≠ 0 := fun h0 ↦ by
            have hp : C h₀.2.2.1 * X 2 + C h₀.2.2.2 = (0 : MvPolynomial (Fin 11) K) :=
              toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero, htoC11, htoC11]; exact h0)
            have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) hp
            have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (1 : K))) hp
            simp at e0 e1; exact hh₀ (by simp [gdet, e0, show h₀.2.2.1 = 0 by linear_combination e1 - e0])
          have hnum : algebraMap K (RatF (Fin 11) K) h₀.1 * toRat (X 2) + algebraMap K _ h₀.2.1 ≠ 0 := fun h0 ↦ by
            have hp : C h₀.1 * X 2 + C h₀.2.1 = (0 : MvPolynomial (Fin 11) K) :=
              toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero, htoC11, htoC11]; exact h0)
            have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) hp
            have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (1 : K))) hp
            simp at e0 e1; exact hh₀ (by simp [gdet, e0, show h₀.1 = 0 by linear_combination e1 - e0])
          exact div_ne_zero hnum hden
        have hden_ne : powS b6 (powS b4 (toRat (X 6) / toRat (X 8)) * powS b5 (toRat (X 7) / toRat (X 9)) /
            ((algebraMap K _ g₀ * powS b2 (toRat (X 3)) * powS b3 (toRat (X 4))) /
             (aeval (cubeRestrict P 3) P_o / aeval (cubeRestrict P 3) Q_o))) ≠ 0 :=
          hpowS_ne b6 (div_ne_zero (mul_ne_zero (hpowS_ne b4 (div_ne_zero (hX11_ne 6) (hX11_ne 8)))
            (hpowS_ne b5 (div_ne_zero (hX11_ne 7) (hX11_ne 9))))
            (div_ne_zero (mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr hg₀) (hpowS_ne b2 (hX11_ne 3))) (hpowS_ne b3 (hX11_ne 4)))
              (div_ne_zero (hlo_sol 3).2.2.1 (hlo_sol 3).2.2.2.1)))
        have hsplit : powS b6 (powS b4 (toRat (X 6) / toRat (X 8)) * powS b5 (toRat (X 7) / toRat (X 9)) /
            ((algebraMap K _ g₀ * powS b1 (toRat (X 1)) * powS b2 (toRat (X 3)) * powS b3 (toRat (X 4))) /
             (aeval (cubeRestrict P 3) P_o / aeval (cubeRestrict P 3) Q_o))) =
            powS b6 (powS b4 (toRat (X 6) / toRat (X 8)) * powS b5 (toRat (X 7) / toRat (X 9)) /
              ((algebraMap K _ g₀ * powS b2 (toRat (X 3)) * powS b3 (toRat (X 4))) /
               (aeval (cubeRestrict P 3) P_o / aeval (cubeRestrict P 3) Q_o))) /
            powS b0 (toRat (X 1)) := by
          simp only [b0, ← hpowS_comp, hpowS_div, hpowS_mul]; ring
        rw [hsplit] at hup45_m
        set Q45 := (aeval (cubeRestrict P 4) P_o / aeval (cubeRestrict P 4) Q_o) /
            (aeval (cubeRestrict P 5) P_o / aeval (cubeRestrict P 5) Q_o)
        set D45 := powS b6 (powS b4 (toRat (X 6) / toRat (X 8)) * powS b5 (toRat (X 7) / toRat (X 9)) /
            ((algebraMap K _ g₀ * powS b2 (toRat (X 3)) * powS b3 (toRat (X 4))) /
             (aeval (cubeRestrict P 3) P_o / aeval (cubeRestrict P 3) Q_o)))
        field_simp [hmob2_ne, hden_ne, hpowS_ne b0 (hX11_ne 1)] at hup45_m ⊢
        linear_combination hup45_m
      rw [hEq]
      have hfree1 : ∀ (c : Fin 8) (T : MvPolynomial (Fin 8) K), T.vars ⊆ {1, 2, 3} →
          (∀ x ∈ ({1, 2, 3} : Finset (Fin 8)), pderivFrac 1 (cubeRestrict P c x) = 0) →
          pderivFrac 1 (aeval (cubeRestrict P c) T) = 0 := fun c T hTv h0 ↦ by
        rw [pderivFrac_aeval, Finset.sum_eq_zero]
        intro x _; by_cases hx : x ∈ T.vars
        · rw [h0 x (hTv hx), mul_zero]
        · rw [pderiv_eq_zero_of_notMem_vars hx, map_zero, zero_mul]
      have hp0 : ∀ b' : Bool, ∀ z : RatF (Fin 11) K, pderivFrac 1 z = 0 → pderivFrac 1 (powS b' z) = 0 := fun b' z hz ↦ by
        cases b' <;> simp [powS, pderivFrac_inv, hz]
      have hmob2_d1 : pderivFrac 1 (mobRat11 h₀ (toRat (X 2))) = 0 := by
        simp [mobRat11, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C, pderivFrac_toRat, pderiv_X]
      have hX1_ne_d : ∀ i : Fin 11, i ≠ 1 → pderivFrac 1 (toRat (X i : MvPolynomial (Fin 11) K)) = 0 := fun i hi ↦ by
        simp [pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hi]
      have hnum_d1 : pderivFrac 1 (mobRat11 h₀ (toRat (X 2)) *
          ((aeval (cubeRestrict P 4) P_o / aeval (cubeRestrict P 4) Q_o) /
           (aeval (cubeRestrict P 5) P_o / aeval (cubeRestrict P 5) Q_o))) = 0 := by
        rw [pderivFrac_mul, hmob2_d1, zero_mul, zero_add, pderivFrac_div, pderivFrac_div, pderivFrac_div,
          hfree1 4 P_o hPo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
          hfree1 4 Q_o hQo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
          hfree1 5 P_o hPo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
          hfree1 5 Q_o hQo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X])]
        simp
      have hden_d1 : pderivFrac 1 (powS b6 (powS b4 (toRat (X 6) / toRat (X 8)) * powS b5 (toRat (X 7) / toRat (X 9)) /
          ((algebraMap K _ g₀ * powS b2 (toRat (X 3)) * powS b3 (toRat (X 4))) /
           (aeval (cubeRestrict P 3) P_o / aeval (cubeRestrict P 3) Q_o)))) = 0 := by
        refine hp0 b6 _ ?_
        rw [pderivFrac_div, pderivFrac_mul,
          hp0 b4 _ (by rw [pderivFrac_div, hX1_ne_d 6 (by decide), hX1_ne_d 8 (by decide)]; simp),
          hp0 b5 _ (by rw [pderivFrac_div, hX1_ne_d 7 (by decide), hX1_ne_d 9 (by decide)]; simp),
          pderivFrac_div, pderivFrac_mul, pderivFrac_mul, pderivFrac_C,
          hp0 b2 _ (hX1_ne_d 3 (by decide)), hp0 b3 _ (hX1_ne_d 4 (by decide)),
          pderivFrac_div,
          hfree1 3 P_o hPo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X]),
          hfree1 3 Q_o hQo_v (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp [cubeRestrict, cubeVertex, solCoord, pderivFrac_toRat, pderiv_X])]
        simp
      rw [pderivFrac_div, hnum_d1, hden_d1]; simp
    -- Deduce `h₀.2.1 = 0 ∧ h₀.2.2.1 = 0` (for `b0 = true`) or `h₀.1 = 0 ∧ h₀.2.2.2 = 0` (for `b0 = false`)!
    have hden1 : algebraMap K (RatF (Fin 11) K) h₀.2.2.1 * toRat (X 1) + algebraMap K _ h₀.2.2.2 ≠ 0 := fun h0 ↦ by
      have hp : C h₀.2.2.1 * X 1 + C h₀.2.2.2 = (0 : MvPolynomial (Fin 11) K) :=
        toRat_injective (by rw [toRat_add, toRat_mul, toRat_zero, htoC11, htoC11]; exact h0)
      have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) hp
      have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (1 : K))) hp
      simp at e0 e1; exact hh₀ (by simp [gdet, e0, show h₀.2.2.1 = 0 by linear_combination e1 - e0])
    cases hb0 : b0
    · -- `b0 = false`: `mobRat11 h₀ (X 1) * X 1` has `∂₁ = 0` ⇒ `h₀.1 = 0 ∧ h₀.2.2.2 = 0`!
      rw [hb0] at hratio_d1
      have hpol : C (h₀.1 * h₀.2.2.1) * X 1 ^ 2 + C (2 * h₀.1 * h₀.2.2.2) * X 1 + C (h₀.2.1 * h₀.2.2.2) =
          (0 : MvPolynomial (Fin 11) K) := by
        apply toRat_injective
        simp only [powS, Bool.false_eq_true, ↓reduceIte, div_inv_eq_mul, mobRat11, pderivFrac_mul, pderivFrac_div,
          pderivFrac_add, pderivFrac_C, pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one,
          zero_mul, mul_one, zero_add, add_zero] at hratio_d1
        field_simp [hden1] at hratio_d1
        simp only [toRat_add, map_pow, htoC11, map_mul, map_ofNat, toRat_zero]
        linear_combination hratio_d1
      have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) hpol
      have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (1 : K))) hpol
      have em1 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (-1 : K))) hpol
      simp at e0 e1 em1
      have h24 : h₀.2.1 * h₀.2.2.2 = 0 := by rcases e0 with h | h <;> simp [h]
      have h14 : h₀.1 * h₀.2.2.2 = 0 := by
        have h4 : (4 : K) * (h₀.1 * h₀.2.2.2) = 0 := by linear_combination e1 - em1
        exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
      have h13 : h₀.1 * h₀.2.2.1 = 0 := by linear_combination e1 - h24 - 2 * h14
      have ha : h₀.1 = 0 := by
        by_contra ha_ne
        exact hh₀ (by simp [gdet, (mul_eq_zero.mp h14).resolve_left ha_ne, (mul_eq_zero.mp h13).resolve_left ha_ne])
      have hd : h₀.2.2.2 = 0 := e0.resolve_left (fun hb ↦ hh₀ (by simp [gdet, ha, hb]))
      have hc : h₀.2.2.1 ≠ 0 := fun hc0 ↦ hh₀ (by simp [gdet, hc0, hd])
      have hb : h₀.2.1 ≠ 0 := fun hb0' ↦ hh₀ (by simp [gdet, ha, hb0'])
      refine ⟨h₀.2.1 / h₀.2.2.1, div_ne_zero hb hc, ?_⟩
      simp only [mobRat8, powS, Bool.false_eq_true, ↓reduceIte, ha, hd, map_zero, zero_mul, zero_add, add_zero, map_div₀]
      field_simp [(map_ne_zero (algebraMap K (RatF (Fin 8) K))).mpr hc, toRat_ne_zero_iff.mpr (X_ne_zero (0 : Fin 8))]
    · -- `b0 = true`: `mobRat11 h₀ (X 1) / X 1` has `∂₁ = 0` ⇒ `h₀.2.1 = 0 ∧ h₀.2.2.1 = 0`!
      rw [hb0] at hratio_d1
      have hpol : C (h₀.1 * h₀.2.2.1) * X 1 ^ 2 + C (2 * h₀.2.1 * h₀.2.2.1) * X 1 + C (h₀.2.1 * h₀.2.2.2) =
          (0 : MvPolynomial (Fin 11) K) := by
        apply toRat_injective
        simp only [powS, ↓reduceIte, mobRat11, pderivFrac_div, pderivFrac_add, pderivFrac_mul,
          pderivFrac_C, pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one,
          zero_mul, mul_one, zero_add, add_zero] at hratio_d1
        field_simp [hden1, hX11_ne 1] at hratio_d1
        simp only [toRat_add, map_pow, htoC11, map_mul, map_ofNat, toRat_zero]
        linear_combination -hratio_d1
      have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) hpol
      have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (1 : K))) hpol
      have em1 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (-1 : K))) hpol
      simp at e0 e1 em1
      have h24 : h₀.2.1 * h₀.2.2.2 = 0 := by rcases e0 with h | h <;> simp [h]
      have h23 : h₀.2.1 * h₀.2.2.1 = 0 := by
        have h4 : (4 : K) * (h₀.2.1 * h₀.2.2.1) = 0 := by linear_combination e1 - em1
        exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
      have h13 : h₀.1 * h₀.2.2.1 = 0 := by linear_combination e1 - h24 - 2 * h23
      have hc : h₀.2.2.1 = 0 := by
        by_contra hc_ne
        exact hh₀ (by simp [gdet, (mul_eq_zero.mp h13).resolve_right hc_ne, (mul_eq_zero.mp h23).resolve_right hc_ne])
      have hd : h₀.2.2.2 ≠ 0 := fun hd0 ↦ hh₀ (by simp [gdet, hc, hd0])
      have hb : h₀.2.1 = 0 := e0.resolve_right hd
      have ha : h₀.1 ≠ 0 := fun ha0 ↦ hh₀ (by simp [gdet, ha0, hb])
      refine ⟨h₀.1 / h₀.2.2.2, div_ne_zero ha hd, ?_⟩
      simp only [mobRat8, powS, ↓reduceIte, hb, hc, map_zero, zero_mul, zero_add, add_zero, map_div₀]
      field_simp [(map_ne_zero (algebraMap K (RatF (Fin 8) K))).mpr hd]
  obtain ⟨h_c, hh_c, hh0_eq⟩ := hh0_mon
  -- Step 8: Assemble complementary binomial `P = C c₁ * (∏ v ∈ S, X v) + C c₂ * (∏ v ∈ Sᶜ, X v)` ⇒ `irrClass_of_complementary_binomial`!
  let S_e : Finset (Fin 8) := (if b0 then {0} else ∅) ∪ S_P
  let S_o : Finset (Fin 8) := {7} ∪ (if b1 then {1} else ∅) ∪ (if b2 then {2} else ∅) ∪ (if b3 then {3} else ∅)
  have hSe_sub : S_e ⊆ evenSlots := union_subset (by cases b0 <;> decide) (hSP_sub.trans (by decide))
  have hSo_sub : S_o ⊆ oddSlots := union_subset (union_subset (union_subset (by decide)
    (by cases b1 <;> decide)) (by cases b2 <;> decide)) (by cases b3 <;> decide)
  have hRP_prod : ∀ A B : Finset (Fin 8), Disjoint A B →
      IsRelPrime (∏ v ∈ A, (X v : MvPolynomial (Fin 8) K)) (∏ v ∈ B, X v) := fun A B hAB ↦ by
    revert hAB
    refine Finset.induction_on A (fun _ ↦ by simp [isRelPrime_one_left]) (fun a s ha ih hAB ↦ ?_)
    rw [Finset.prod_insert ha]
    refine IsRelPrime.mul_left ?_ (ih (Disjoint.mono_left (Finset.subset_insert a s) hAB))
    have haB : a ∉ B := Finset.disjoint_left.mp hAB (Finset.mem_insert_self a s)
    revert haB
    refine Finset.induction_on B (fun _ ↦ by simp [isRelPrime_one_right]) (fun b t hb iht haB ↦ ?_)
    rw [Finset.prod_insert hb]
    have hab : a ≠ b := fun h ↦ haB (h ▸ Finset.mem_insert_self b t)
    refine IsRelPrime.mul_right ?_ (iht fun h ↦ haB (Finset.mem_insert_of_mem h))
    have hirr_X : ∀ v : Fin 8, Irreducible (X v : MvPolynomial (Fin 8) K) := fun v ↦
      ⟨fun hu ↦ by
        obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
        have e := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hw; simp at e,
       fun p q hpq ↦ by
        have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hpq
        have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hpq
        have hd := totalDegree_mul_eq_add hp0 hq0
        rw [← hpq, totalDegree_X] at hd
        rcases (show p.totalDegree = 0 ∨ q.totalDegree = 0 by omega) with hp | hq
        · left; have hC := totalDegree_eq_zero_iff_eq_C.mp hp
          have hc0 : p.coeff 0 ≠ 0 := fun h0 ↦ hp0 (by rw [hC, h0, map_zero])
          rw [hC]; exact IsUnit.map C hc0.isUnit
        · right; have hC := totalDegree_eq_zero_iff_eq_C.mp hq
          have hc0 : q.coeff 0 ≠ 0 := fun h0 ↦ hq0 (by rw [hC, h0, map_zero])
          rw [hC]; exact IsUnit.map C hc0.isUnit⟩
    exact (hirr_X a).isRelPrime_iff_not_dvd.mpr fun ⟨w, hw⟩ ↦ by
      have e := congrArg (MvPolynomial.eval (fun i : Fin 8 ↦ if i = b then (1 : K) else 0)) hw
      simp [hab] at e
  have hPhi_mon : d.Phi = algebraMap K _ (h_c * (α / β)) *
      toRat (∏ v ∈ S_e, X v) / toRat (∏ v ∈ evenSlots \ S_e, X v) := by
    have hSe_mem : (0 ∈ S_e ↔ b0 = true) ∧ (4 ∈ S_e ↔ b4 = true) ∧ (5 ∈ S_e ↔ b5 = true) ∧ (6 ∈ S_e ↔ b6 = true) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · cases hb0 : b0 <;> simp [S_e, hb0, show (0 : Fin 8) ∉ S_P from fun h ↦ absurd (hSP_sub h) (by decide)]
      · cases hb0 : b0 <;> simp [S_e, hb0, b4]
      · cases hb0 : b0 <;> simp [S_e, hb0, b5]
      · cases hb0 : b0 <;> simp [S_e, hb0, b6]
    have hprod_e : (∏ v ∈ S_e, toRat (X v : MvPolynomial (Fin 8) K)) /
        (∏ v ∈ evenSlots \ S_e, toRat (X v : MvPolynomial (Fin 8) K)) =
        powS b0 (toRat (X 0)) * powS b4 (toRat (X 4)) * powS b5 (toRat (X 5)) * powS b6 (toRat (X 6)) := by
      rw [prod_div_sdiff_eq_prod_ite hSe_sub]
      simp only [evenSlots, Finset.prod_insert (by decide : (0 : Fin 8) ∉ ({4, 5, 6} : Finset (Fin 8))),
        Finset.prod_insert (by decide : (4 : Fin 8) ∉ ({5, 6} : Finset (Fin 8))),
        Finset.prod_insert (by decide : (5 : Fin 8) ∉ ({6} : Finset (Fin 8))),
        Finset.prod_singleton, hSe_mem.1, hSe_mem.2.1, hSe_mem.2.2.1, hSe_mem.2.2.2, powS]
      ring
    rw [hPhi, hh0_eq, show toRat P_e / toRat Q_e = F from rfl, hF_mon,
      toRat_prod, toRat_prod, mul_div_assoc, hprod_e, map_mul]; ring
  have hPsi_mon : d.Psi = algebraMap K _ g₀ *
      toRat (∏ v ∈ S_o, X v) / toRat (∏ v ∈ oddSlots \ S_o, X v) := by
    have hSo_mem : (1 ∈ S_o ↔ b1 = true) ∧ (2 ∈ S_o ↔ b2 = true) ∧ (3 ∈ S_o ↔ b3 = true) ∧ (7 ∈ S_o) := by
      cases hb1 : b1 <;> cases hb2 : b2 <;> cases hb3 : b3 <;> simp [S_o, hb1, hb2, hb3]
    have hprod_o : (∏ v ∈ S_o, toRat (X v : MvPolynomial (Fin 8) K)) /
        (∏ v ∈ oddSlots \ S_o, toRat (X v : MvPolynomial (Fin 8) K)) =
        toRat (X 7) * powS b1 (toRat (X 1)) * powS b2 (toRat (X 2)) * powS b3 (toRat (X 3)) := by
      rw [prod_div_sdiff_eq_prod_ite hSo_sub]
      simp only [oddSlots, Finset.prod_insert (by decide : (1 : Fin 8) ∉ ({2, 3, 7} : Finset (Fin 8))),
        Finset.prod_insert (by decide : (2 : Fin 8) ∉ ({3, 7} : Finset (Fin 8))),
        Finset.prod_insert (by decide : (3 : Fin 8) ∉ ({7} : Finset (Fin 8))),
        Finset.prod_singleton, hSo_mem.1, hSo_mem.2.1, hSo_mem.2.2.1, hSo_mem.2.2.2, ↓reduceIte, powS]
      ring
    rw [hPsi, show toRat P_o / toRat Q_o = G from rfl, hG_eq,
      toRat_prod, toRat_prod, mul_div_assoc, hprod_o]; ring
  -- Extract scalar multiples `d.A = C a_e * ∏_{S_e} X`, `d.B = C b_e * ∏_{even\S_e} X`,
  -- `d.D = C a_o * ∏_{S_o} X`, `d.C_p = C b_o * ∏_{odd\S_o} X` using `IsRelPrime`!
  have hunit_C : ∀ u : MvPolynomial (Fin 8) K, IsUnit u → ∃ c : K, c ≠ 0 ∧ u = C c := fun u hu ↦ by
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hv
    have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv
    have htd : u.totalDegree = 0 := by
      have := totalDegree_mul_eq_add hu0 hv0; rw [hv, totalDegree_one] at this; omega
    have hC := totalDegree_eq_zero_iff_eq_C.mp htd
    exact ⟨u.coeff 0, fun h0 ↦ hu0 (by rw [hC, h0, map_zero]), hC⟩
  have hAB_eq : d.A * (∏ v ∈ evenSlots \ S_e, X v) = C (h_c * (α / β)) * (∏ v ∈ S_e, X v) * d.B := by
    apply toRat_injective
    have hB0 : toRat d.B ≠ 0 := toRat_ne_zero_iff.mpr (d.B_ne_zero hirr hvars)
    have hM0 : toRat (∏ v ∈ evenSlots \ S_e, (X v : MvPolynomial (Fin 8) K)) ≠ 0 :=
      toRat_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun v _ ↦ X_ne_zero v)
    simp only [ParityPencilData.Phi] at hPhi_mon
    field_simp [hB0, hM0] at hPhi_mon
    simp only [toRat_mul, toRat_C_eq, mul_div_assoc] at hPhi_mon ⊢; linear_combination hPhi_mon
  have hCD_eq : d.D * (∏ v ∈ oddSlots \ S_o, X v) = C g₀ * (∏ v ∈ S_o, X v) * d.C_p := by
    apply toRat_injective
    have hC0 : toRat d.C_p ≠ 0 := toRat_ne_zero_iff.mpr (d.C_ne_zero hirr hvars)
    have hM0 : toRat (∏ v ∈ oddSlots \ S_o, (X v : MvPolynomial (Fin 8) K)) ≠ 0 :=
      toRat_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun v _ ↦ X_ne_zero v)
    simp only [ParityPencilData.Psi] at hPsi_mon
    field_simp [hC0, hM0] at hPsi_mon
    simp only [toRat_mul, toRat_C_eq]; linear_combination hPsi_mon
  -- Clean associate extraction (multiplying by `C (c⁻¹)`):
  have hB_dvd' : (∏ v ∈ evenSlots \ S_e, X v) ∣ d.B := by
    have hc0 : h_c * (α / β) ≠ 0 := mul_ne_zero hh_c (div_ne_zero hα hβ)
    have h1 : (∏ v ∈ evenSlots \ S_e, X v) ∣ (∏ v ∈ S_e, X v) * d.B :=
      ⟨C (h_c * (α / β))⁻¹ * d.A, by
        have := congrArg (C (h_c * (α / β))⁻¹ * ·) hAB_eq
        simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul] at this
        linear_combination -this⟩
    exact (hRP_prod _ _ Finset.sdiff_disjoint).dvd_of_dvd_mul_left h1
  have hB_dvd2 : d.B ∣ (∏ v ∈ evenSlots \ S_e, X v) :=
    (isRelPrime_A_B_of_irred d hirr hvars).symm.dvd_of_dvd_mul_left
      ⟨C (h_c * (α / β)) * ∏ v ∈ S_e, X v, by linear_combination hAB_eq⟩
  obtain ⟨uB, huB⟩ := hB_dvd'
  obtain ⟨vB, hvB⟩ := hB_dvd2
  have huB_unit : IsUnit uB := isUnit_iff_exists_inv.mpr ⟨vB, mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ X_ne_zero v) (by
    calc (∏ v ∈ evenSlots \ S_e, X v) * (uB * vB) = d.B * vB := by rw [← mul_assoc, ← huB]
      _ = (∏ v ∈ evenSlots \ S_e, X v) * 1 := by rw [← hvB, mul_one])⟩
  obtain ⟨b_e, hb_e, rfl⟩ := hunit_C uB huB_unit
  have hA_mon : d.A = C (h_c * (α / β) * b_e) * ∏ v ∈ S_e, X v := by
    apply mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ X_ne_zero v : (∏ v ∈ evenSlots \ S_e, (X v : MvPolynomial (Fin 8) K)) ≠ 0)
    rw [hAB_eq, huB]; simp only [map_mul]; ring
  have hC_dvd' : (∏ v ∈ oddSlots \ S_o, X v) ∣ d.C_p := by
    have h1 : (∏ v ∈ oddSlots \ S_o, X v) ∣ (∏ v ∈ S_o, X v) * d.C_p :=
      ⟨C g₀⁻¹ * d.D, by
        have := congrArg (C g₀⁻¹ * ·) hCD_eq
        simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hg₀, map_one, one_mul] at this
        linear_combination -this⟩
    exact (hRP_prod _ _ Finset.sdiff_disjoint).dvd_of_dvd_mul_left h1
  have hC_dvd2 : d.C_p ∣ (∏ v ∈ oddSlots \ S_o, X v) :=
    (d.isRelPrime_C_D hirr hvars).dvd_of_dvd_mul_left
      ⟨C g₀ * ∏ v ∈ S_o, X v, by linear_combination hCD_eq⟩
  obtain ⟨uC, huC⟩ := hC_dvd'
  obtain ⟨vC, hvC⟩ := hC_dvd2
  have huC_unit : IsUnit uC := isUnit_iff_exists_inv.mpr ⟨vC, mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ X_ne_zero v) (by
    calc (∏ v ∈ oddSlots \ S_o, X v) * (uC * vC) = d.C_p * vC := by rw [← mul_assoc, ← huC]
      _ = (∏ v ∈ oddSlots \ S_o, X v) * 1 := by rw [← hvC, mul_one])⟩
  obtain ⟨b_o, hb_o, rfl⟩ := hunit_C uC huC_unit
  have hD_mon : d.D = C (g₀ * b_o) * ∏ v ∈ S_o, X v := by
    apply mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ X_ne_zero v : (∏ v ∈ oddSlots \ S_o, (X v : MvPolynomial (Fin 8) K)) ≠ 0)
    rw [hCD_eq, huC, map_mul]; ring
  let S : Finset (Fin 8) := S_e ∪ (oddSlots \ S_o)
  have hSc : Sᶜ = (evenSlots \ S_e) ∪ S_o := by
    ext v; simp only [S, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
    have hpart : v ∈ evenSlots ∨ v ∈ oddSlots := by
      have : v ∈ evenSlots ∪ oddSlots := by rw [evenSlots_union_oddSlots]; exact Finset.mem_univ v
      exact Finset.mem_union.mp this
    have hdisj_eo : ¬ (v ∈ evenSlots ∧ v ∈ oddSlots) := fun ⟨he, ho⟩ ↦
      Finset.disjoint_left.mp disjoint_evenSlots_oddSlots he ho
    constructor
    · intro h; push Not at h
      rcases hpart with he | ho
      · exact Or.inl ⟨he, h.1⟩
      · exact Or.inr (h.2 ho)
    · rintro (⟨he, hne⟩ | ho)
      · rintro (h | ⟨ho, _⟩); exact hne h; exact hdisj_eo ⟨he, ho⟩
      · rintro (he | ⟨_, hno⟩); exact hdisj_eo ⟨hSe_sub he, hSo_sub ho⟩; exact hno ho
  have hP_bin : P = C (h_c * (α / β) * b_e * b_o) * (∏ v ∈ S, X v) +
      C (-(b_e * (g₀ * b_o))) * (∏ v ∈ Sᶜ, X v) := by
    rw [d.hP_eq, hA_mon, huB, huC, hD_mon, hSc]
    have hd1 : Disjoint S_e (oddSlots \ S_o) :=
      Disjoint.mono hSe_sub Finset.sdiff_subset disjoint_evenSlots_oddSlots
    have hd2 : Disjoint (evenSlots \ S_e) S_o :=
      Disjoint.mono Finset.sdiff_subset hSo_sub disjoint_evenSlots_oddSlots
    rw [Finset.prod_union hd1, Finset.prod_union hd2]
    simp only [map_neg, map_mul]; ring
  rw [hP_bin] at hGA ⊢
  exact irrClass_of_complementary_binomial S
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hh_c (div_ne_zero hα hβ)) hb_e) hb_o)
    (neg_ne_zero.mpr (mul_ne_zero hb_e (mul_ne_zero hg₀ hb_o))) hGA


end ParityRank2Pivot1Proof

end

end IntegrableSystems.CubeType.O2Direct
