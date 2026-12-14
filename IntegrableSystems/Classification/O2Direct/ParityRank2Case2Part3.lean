module

public import IntegrableSystems.Classification.O2Direct.ParityRank2Case2Part2

/-!
# Universal Möbius exclusions

Part 3 of `ParityRank2Case2`. Helpers live in `ParityRank2Case2Proof`; the original public theorem
retains its namespace and signature.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial Matrix
open ParityPencil O2ListLevelTwist O2Thm5Statement

noncomputable section

variable {K : Type*} [Field K]

namespace ParityRank2Case2Proof

set_option maxHeartbeats 1600000 in
/-- **Universal `(P6, P1)` exclusion**: no irreducible, full-support, multi-affine GA rule `P`
can have `ParityPencilData d` with `d.Phi = (mobRat h0 (X 0) - X 6) / (X 4 - X 5)` and
`d.Psi = mobRat m ((mobRat h7 (X 7) - X 1) / (X 2 - X 3))` for invertible Möbius maps `h0, h7, m`! -/
theorem not_ga_of_P6_P1_mob [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (h0 h7 m : K × K × K × K) (hh0 : gdet h0 ≠ 0) (hh7 : gdet h7 ≠ 0) (hm : gdet m ≠ 0)
    (hPhi : d.Phi = (mobRat h0 (toRat (X 0)) - toRat (X 6)) / (toRat (X 4) - toRat (X 5)))
    (hPsi : d.Psi = mobRat m ((mobRat h7 (toRat (X 7)) - toRat (X 1)) / (toRat (X 2) - toRat (X 3)))) :
    False := by
  -- Evaluate `d.phiCube k = d.psiCube k` on all 8 cubes of `solCoord P`!
  let K11 := algebraMap K (RatF (Fin 11) K)
  have hK11_inj : Function.Injective K11 := (algebraMap K (RatF (Fin 11) K)).injective
  have hK11_ne : ∀ c : K, c ≠ 0 → K11 c ≠ 0 := fun c hc ↦ (map_ne_zero K11).mpr hc
  have hX_nc : ∀ (i : Fin 11) (c : K), toRat (X i : MvPolynomial (Fin 11) K) ≠ K11 c := fun i c h0 ↦ by
    have hp : (X i : MvPolynomial (Fin 11) K) = C c := toRat_injective h0
    have h1 := congrArg (MvPolynomial.eval (Function.update (fun _ : Fin 11 ↦ (0 : K)) i 1)) hp
    have h2 := congrArg (MvPolynomial.eval (fun _ : Fin 11 ↦ (0 : K))) hp
    simp at h1 h2; exact one_ne_zero (h1.trans h2.symm)
  have hX_ne_X : ∀ {i j : Fin 11}, i ≠ j →
      toRat (X i : MvPolynomial (Fin 11) K) - toRat (X j : MvPolynomial (Fin 11) K) ≠ 0 := fun {i j} hij h0 ↦ by
    have hp : (X i : MvPolynomial (Fin 11) K) = X j := toRat_injective (sub_eq_zero.mp h0)
    have h1 := congrArg (MvPolynomial.eval (Function.update (fun _ : Fin 11 ↦ (0 : K)) i 1)) hp
    simp [hij.symm] at h1
  -- Step 1: Polynomialize `hPhi` and `hPsi` in `MvPolynomial (Fin 8) K`:
  have hPhi_pol : d.A * ((C h0.2.2.1 * X 0 + C h0.2.2.2) * (X 4 - X 5)) =
      d.B * ((C h0.1 * X 0 + C h0.2.1) - (C h0.2.2.1 * X 0 + C h0.2.2.2) * X 6) := by
    apply toRat_injective
    simp only [toRat_mul, toRat_sub, toRat_add]
    have hB8 : toRat d.B ≠ 0 := toRat_ne_zero_iff.mpr (d.B_ne_zero hirr hvars)
    have hd0 : algebraMap K (RatF (Fin 8) K) h0.2.2.1 * toRat (X 0) +
        algebraMap K (RatF (Fin 8) K) h0.2.2.2 ≠ 0 := mobRat_den_ne_zero hh0 fun c hc ↦ by
      have hp : (X 0 : MvPolynomial (Fin 8) K) = C c := toRat_injective hc
      have e1 := congrArg (MvPolynomial.eval (Function.update (fun _ : Fin 8 ↦ (0 : K)) 0 1)) hp
      have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hp
      simp at e1 e0; exact one_ne_zero (e1.trans e0.symm)
    have h45 : toRat (X 4 : MvPolynomial (Fin 8) K) - toRat (X 5 : MvPolynomial (Fin 8) K) ≠ 0 := fun h ↦ by
      have hp : (X 4 : MvPolynomial (Fin 8) K) = X 5 := toRat_injective (sub_eq_zero.mp h)
      have e1 := congrArg (MvPolynomial.eval (Function.update (fun _ : Fin 8 ↦ (0 : K)) 4 1)) hp
      simp at e1
    have h1 : toRat d.A / toRat d.B = (mobRat h0 (toRat (X 0)) - toRat (X 6)) / (toRat (X 4) - toRat (X 5)) := hPhi
    simp only [mobRat] at h1
    change toRat d.A * ((algebraMap K _ h0.2.2.1 * toRat (X 0) + algebraMap K _ h0.2.2.2) * (toRat (X 4) - toRat (X 5))) =
      toRat d.B * ((algebraMap K _ h0.1 * toRat (X 0) + algebraMap K _ h0.2.1) -
        (algebraMap K _ h0.2.2.1 * toRat (X 0) + algebraMap K _ h0.2.2.2) * toRat (X 6))
    have h1' : toRat d.A * ((algebraMap K (RatF (Fin 8) K) h0.2.2.1 * toRat (X 0) +
        algebraMap K (RatF (Fin 8) K) h0.2.2.2) * (toRat (X 4) - toRat (X 5))) =
      toRat d.B * ((algebraMap K (RatF (Fin 8) K) h0.1 * toRat (X 0) +
        algebraMap K (RatF (Fin 8) K) h0.2.1) -
        (algebraMap K (RatF (Fin 8) K) h0.2.2.1 * toRat (X 0) +
        algebraMap K (RatF (Fin 8) K) h0.2.2.2) * toRat (X 6)) := by
      have hdiv := (div_eq_div_iff hB8 h45).mp h1
      apply mul_right_cancel₀ hd0
      have hmul : ((algebraMap K (RatF (Fin 8) K) h0.1 * toRat (X 0) + algebraMap K (RatF (Fin 8) K) h0.2.1) /
          (algebraMap K (RatF (Fin 8) K) h0.2.2.1 * toRat (X 0) + algebraMap K (RatF (Fin 8) K) h0.2.2.2) - toRat (X 6)) *
          (algebraMap K (RatF (Fin 8) K) h0.2.2.1 * toRat (X 0) + algebraMap K (RatF (Fin 8) K) h0.2.2.2) =
          (algebraMap K (RatF (Fin 8) K) h0.1 * toRat (X 0) + algebraMap K (RatF (Fin 8) K) h0.2.1) -
          (algebraMap K (RatF (Fin 8) K) h0.2.2.1 * toRat (X 0) + algebraMap K (RatF (Fin 8) K) h0.2.2.2) * toRat (X 6) := by
        rw [sub_mul, div_mul_cancel₀ _ hd0]; ring
      calc _ = toRat d.A * (toRat (X 4) - toRat (X 5)) * (algebraMap K _ h0.2.2.1 * toRat (X 0) + algebraMap K _ h0.2.2.2) *
            (algebraMap K _ h0.2.2.1 * toRat (X 0) + algebraMap K _ h0.2.2.2) := by ring
        _ = (((algebraMap K _ h0.1 * toRat (X 0) + algebraMap K _ h0.2.1) /
              (algebraMap K _ h0.2.2.1 * toRat (X 0) + algebraMap K _ h0.2.2.2) - toRat (X 6)) * toRat d.B) *
            (algebraMap K _ h0.2.2.1 * toRat (X 0) + algebraMap K _ h0.2.2.2) *
            (algebraMap K _ h0.2.2.1 * toRat (X 0) + algebraMap K _ h0.2.2.2) := by rw [hdiv]
        _ = _ := by
          have : (((algebraMap K _ h0.1 * toRat (X 0) + algebraMap K _ h0.2.1) /
              (algebraMap K _ h0.2.2.1 * toRat (X 0) + algebraMap K _ h0.2.2.2) - toRat (X 6)) * toRat d.B) *
              (algebraMap K _ h0.2.2.1 * toRat (X 0) + algebraMap K _ h0.2.2.2) =
              toRat d.B * ((algebraMap K _ h0.1 * toRat (X 0) + algebraMap K _ h0.2.1) -
              (algebraMap K _ h0.2.2.1 * toRat (X 0) + algebraMap K _ h0.2.2.2) * toRat (X 6)) := by
            rw [mul_right_comm, hmul, mul_comm]
          rw [this]
    exact h1'
  have hPsi_pol :
      d.D * (C m.2.2.1 * ((C h7.1 * X 7 + C h7.2.1) - (C h7.2.2.1 * X 7 + C h7.2.2.2) * X 1) +
             C m.2.2.2 * ((C h7.2.2.1 * X 7 + C h7.2.2.2) * (X 2 - X 3))) =
      d.C_p * (C m.1 * ((C h7.1 * X 7 + C h7.2.1) - (C h7.2.2.1 * X 7 + C h7.2.2.2) * X 1) +
               C m.2.1 * ((C h7.2.2.1 * X 7 + C h7.2.2.2) * (X 2 - X 3))) := by
    apply toRat_injective
    simp only [toRat_mul, toRat_sub, toRat_add]
    have hC8 : toRat d.C_p ≠ 0 := toRat_ne_zero_iff.mpr (d.C_ne_zero hirr hvars)
    have hd7 : algebraMap K (RatF (Fin 8) K) h7.2.2.1 * toRat (X 7) +
        algebraMap K (RatF (Fin 8) K) h7.2.2.2 ≠ 0 := mobRat_den_ne_zero hh7 fun c hc ↦ by
      have hp : (X 7 : MvPolynomial (Fin 8) K) = C c := toRat_injective hc
      have e1 := congrArg (MvPolynomial.eval (Function.update (fun _ : Fin 8 ↦ (0 : K)) 7 1)) hp
      have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hp
      simp at e1 e0; exact one_ne_zero (e1.trans e0.symm)
    have h23 : toRat (X 2 : MvPolynomial (Fin 8) K) - toRat (X 3 : MvPolynomial (Fin 8) K) ≠ 0 := fun h ↦ by
      have hp : (X 2 : MvPolynomial (Fin 8) K) = X 3 := toRat_injective (sub_eq_zero.mp h)
      have e1 := congrArg (MvPolynomial.eval (Function.update (fun _ : Fin 8 ↦ (0 : K)) 2 1)) hp
      simp at e1
    have hdm : algebraMap K (RatF (Fin 8) K) m.2.2.1 *
        ((mobRat h7 (toRat (X 7)) - toRat (X 1)) / (toRat (X 2) - toRat (X 3))) +
        algebraMap K (RatF (Fin 8) K) m.2.2.2 ≠ 0 := mobRat_den_ne_zero hm fun c hc ↦ by
      have hp := congrArg (pderivFrac (1 : Fin 8)) hc
      rw [pderivFrac_C, pderivFrac_div] at hp
      have h17 : pderivFrac (1 : Fin 8) (mobRat h7 (toRat (X 7))) = 0 := by
        simp only [mobRat, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
          pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide : (7 : Fin 8) ≠ 1), toRat_zero,
          mul_zero, zero_mul, add_zero, sub_self, zero_div]
      have h12 : pderivFrac (1 : Fin 8) (toRat (X 2 : MvPolynomial (Fin 8) K) - toRat (X 3 : MvPolynomial (Fin 8) K)) = 0 := by
        simp only [pderivFrac_sub, pderivFrac_toRat, pderiv_X,
          Pi.single_eq_of_ne (by decide : (2 : Fin 8) ≠ 1),
          Pi.single_eq_of_ne (by decide : (3 : Fin 8) ≠ 1), toRat_zero, sub_self]
      rw [pderivFrac_sub, h17, h12, pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one,
        zero_sub, mul_zero, sub_zero, neg_one_mul, div_eq_zero_iff, neg_eq_zero] at hp
      exact h23 (hp.resolve_right (pow_ne_zero 2 h23))
    have h1 : toRat d.D / toRat d.C_p =
        mobRat m ((mobRat h7 (toRat (X 7)) - toRat (X 1)) / (toRat (X 2) - toRat (X 3))) := hPsi
    simp only [mobRat] at h1 hdm
    change toRat d.D *
      (algebraMap K _ m.2.2.1 * ((algebraMap K _ h7.1 * toRat (X 7) + algebraMap K _ h7.2.1) -
        (algebraMap K _ h7.2.2.1 * toRat (X 7) + algebraMap K _ h7.2.2.2) * toRat (X 1)) +
       algebraMap K _ m.2.2.2 * ((algebraMap K _ h7.2.2.1 * toRat (X 7) + algebraMap K _ h7.2.2.2) *
        (toRat (X 2) - toRat (X 3)))) =
      toRat d.C_p *
      (algebraMap K _ m.1 * ((algebraMap K _ h7.1 * toRat (X 7) + algebraMap K _ h7.2.1) -
        (algebraMap K _ h7.2.2.1 * toRat (X 7) + algebraMap K _ h7.2.2.2) * toRat (X 1)) +
       algebraMap K _ m.2.1 * ((algebraMap K _ h7.2.2.1 * toRat (X 7) + algebraMap K _ h7.2.2.2) *
        (toRat (X 2) - toRat (X 3))))
    have hdiv := (div_eq_div_iff hC8 hdm).mp h1
    have hq_mul : ((algebraMap K (RatF (Fin 8) K) h7.1 * toRat (X 7) + algebraMap K (RatF (Fin 8) K) h7.2.1) /
        (algebraMap K (RatF (Fin 8) K) h7.2.2.1 * toRat (X 7) + algebraMap K (RatF (Fin 8) K) h7.2.2.2) - toRat (X 1)) /
        (toRat (X 2) - toRat (X 3)) *
        ((algebraMap K (RatF (Fin 8) K) h7.2.2.1 * toRat (X 7) + algebraMap K (RatF (Fin 8) K) h7.2.2.2) * (toRat (X 2) - toRat (X 3))) =
        (algebraMap K (RatF (Fin 8) K) h7.1 * toRat (X 7) + algebraMap K (RatF (Fin 8) K) h7.2.1) -
        (algebraMap K (RatF (Fin 8) K) h7.2.2.1 * toRat (X 7) + algebraMap K (RatF (Fin 8) K) h7.2.2.2) * toRat (X 1) := by
      rw [← mul_assoc, mul_comm (_ / _), mul_assoc, div_mul_cancel₀ _ h23, mul_sub, mul_div_cancel₀ _ hd7]
    have hmul_eq := congrArg (· * ((algebraMap K (RatF (Fin 8) K) h7.2.2.1 * toRat (X 7) +
        algebraMap K (RatF (Fin 8) K) h7.2.2.2) * (toRat (X 2) - toRat (X 3)))) hdiv
    set Q7 := (algebraMap K (RatF (Fin 8) K) h7.2.2.1 * toRat (X 7) + algebraMap K (RatF (Fin 8) K) h7.2.2.2) *
        (toRat (X 2) - toRat (X 3))
    set R7 := ((algebraMap K (RatF (Fin 8) K) h7.1 * toRat (X 7) + algebraMap K (RatF (Fin 8) K) h7.2.1) /
        (algebraMap K (RatF (Fin 8) K) h7.2.2.1 * toRat (X 7) + algebraMap K (RatF (Fin 8) K) h7.2.2.2) - toRat (X 1)) /
        (toRat (X 2) - toRat (X 3))
    linear_combination hmul_eq +
      (toRat d.D * algebraMap K _ m.2.2.1 - toRat d.C_p * algebraMap K _ m.1) * (-hq_mul)
  -- Step 2: Cleared-denominator cube equation `D_k * (h7.1 * t7 + h7.2.1) = N_k * (h7.2.2.1 * t7 + h7.2.2.2)` for ALL `k : Fin 8`!
  let Dk (U V : RatF (Fin 11) K) : RatF (Fin 11) K := -K11 m.2.2.1 * U + K11 m.1 * V
  let Nk (U V t1 t2 t3 : RatF (Fin 11) K) : RatF (Fin 11) K :=
    (K11 m.2.2.2 * U - K11 m.2.1 * V) * (t2 - t3) + Dk U V * t1
  have hreg : regPoly (evalP P) ≠ 0 := ((genericAgree_iff (multiAffine_evalP hMA)).mp hGA).1
  have hnc_init : ∀ (u : Fin 11) (c : K), solCoord P ⟨u.val, by omega⟩ ≠ K11 c := fun u c ↦ by
    rw [solCoord_init]; exact hX_nc u c
  have hnc_lo : ∀ (ℓ : Fin 4) (c : K), solCoord P ⟨11 + ℓ.val, by omega⟩ ≠ K11 c := fun ℓ c hzero ↦ by
    have hpd := congrArg (pderivFrac (faceMap ℓ 0)) hzero
    rw [pderivFrac_C] at hpd
    exact pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg ℓ (s := 0) (by decide) hpd
  have hcube_DN_raw : ∀ k : Fin 8,
      let t := cubeRestrict P k
      let U := mobRat h0 (t 0) - t 6
      let V := t 4 - t 5
      Dk U V * (K11 h7.1 * t 7 + K11 h7.2.1) =
        Nk U V (t 1) (t 2) (t 3) * (K11 h7.2.2.1 * t 7 + K11 h7.2.2.2) := by
    intro k
    have hB := d.aeval_B_cubeRestrict_ne_zero hirr hMA hvars hGA k
    have hC := d.aeval_C_cubeRestrict_ne_zero hirr hMA hvars hGA k
    have hP0 : aeval (cubeRestrict P k) P = 0 := aeval_cubeRestrict_eq_zero hMA hGA k
    have hP0' : aeval (cubeRestrict P k) d.A * aeval (cubeRestrict P k) d.C_p -
        aeval (cubeRestrict P k) d.B * aeval (cubeRestrict P k) d.D = 0 := by
      rw [← map_mul, ← map_mul, ← map_sub, ← d.hP_eq]; exact hP0
    have h1 := congrArg (aeval (cubeRestrict P k)) hPhi_pol
    have h2 := congrArg (aeval (cubeRestrict P k)) hPsi_pol
    simp only [map_mul, map_sub, map_add, aeval_C, aeval_X] at h1 h2
    have hnc0 : ∀ c : K, cubeRestrict P k 0 ≠ K11 c := fun c ↦ by
      fin_cases k
      · exact hnc_init 0 c
      · exact hnc_init 0 c
      · exact hnc_init 0 c
      · exact hnc_init 0 c
      · exact hnc_init 1 c
      · exact hnc_init 2 c
      · exact hnc_init 3 c
      · exact hnc_init 4 c
    have hd0k : K11 h0.2.2.1 * cubeRestrict P k 0 + K11 h0.2.2.2 ≠ 0 := mobRat_den_ne_zero hh0 hnc0
    have hprod :
        ((K11 h0.1 * cubeRestrict P k 0 + K11 h0.2.1) -
          (K11 h0.2.2.1 * cubeRestrict P k 0 + K11 h0.2.2.2) * cubeRestrict P k 6) *
        (K11 m.2.2.1 * ((K11 h7.1 * cubeRestrict P k 7 + K11 h7.2.1) -
          (K11 h7.2.2.1 * cubeRestrict P k 7 + K11 h7.2.2.2) * cubeRestrict P k 1) +
         K11 m.2.2.2 * ((K11 h7.2.2.1 * cubeRestrict P k 7 + K11 h7.2.2.2) *
          (cubeRestrict P k 2 - cubeRestrict P k 3))) =
        ((K11 h0.2.2.1 * cubeRestrict P k 0 + K11 h0.2.2.2) * (cubeRestrict P k 4 - cubeRestrict P k 5)) *
        (K11 m.1 * ((K11 h7.1 * cubeRestrict P k 7 + K11 h7.2.1) -
          (K11 h7.2.2.1 * cubeRestrict P k 7 + K11 h7.2.2.2) * cubeRestrict P k 1) +
         K11 m.2.1 * ((K11 h7.2.2.1 * cubeRestrict P k 7 + K11 h7.2.2.2) *
          (cubeRestrict P k 2 - cubeRestrict P k 3))) := by
      obtain ⟨eA, heA⟩ : ∃ x, x = aeval (cubeRestrict P k) d.A := ⟨_, rfl⟩
      obtain ⟨eB, heB⟩ : ∃ x, x = aeval (cubeRestrict P k) d.B := ⟨_, rfl⟩
      obtain ⟨eC, heC⟩ : ∃ x, x = aeval (cubeRestrict P k) d.C_p := ⟨_, rfl⟩
      obtain ⟨eD, heD⟩ : ∃ x, x = aeval (cubeRestrict P k) d.D := ⟨_, rfl⟩
      obtain ⟨pV, hpV⟩ : ∃ x, x = (K11 h0.2.2.1 * cubeRestrict P k 0 + K11 h0.2.2.2) * (cubeRestrict P k 4 - cubeRestrict P k 5) := ⟨_, rfl⟩
      obtain ⟨pU, hpU⟩ : ∃ x, x = (K11 h0.1 * cubeRestrict P k 0 + K11 h0.2.1) - (K11 h0.2.2.1 * cubeRestrict P k 0 + K11 h0.2.2.2) * cubeRestrict P k 6 := ⟨_, rfl⟩
      obtain ⟨qD, hqD⟩ : ∃ x, x = K11 m.2.2.1 * ((K11 h7.1 * cubeRestrict P k 7 + K11 h7.2.1) -
          (K11 h7.2.2.1 * cubeRestrict P k 7 + K11 h7.2.2.2) * cubeRestrict P k 1) +
         K11 m.2.2.2 * ((K11 h7.2.2.1 * cubeRestrict P k 7 + K11 h7.2.2.2) * (cubeRestrict P k 2 - cubeRestrict P k 3)) := ⟨_, rfl⟩
      obtain ⟨qN, hqN⟩ : ∃ x, x = K11 m.1 * ((K11 h7.1 * cubeRestrict P k 7 + K11 h7.2.1) -
          (K11 h7.2.2.1 * cubeRestrict P k 7 + K11 h7.2.2.2) * cubeRestrict P k 1) +
         K11 m.2.1 * ((K11 h7.2.2.1 * cubeRestrict P k 7 + K11 h7.2.2.2) * (cubeRestrict P k 2 - cubeRestrict P k 3)) := ⟨_, rfl⟩
      rw [← heA, ← heB, ← heC, ← heD] at hP0'
      rw [← heA, ← heB, ← hpV, ← hpU] at h1
      rw [← heD, ← heC, ← hqD, ← hqN] at h2
      rw [← heB] at hB; rw [← heC] at hC
      rw [← hpU, ← hqD, ← hpV, ← hqN]
      apply mul_left_cancel₀ (mul_ne_zero hB hC)
      linear_combination -(eC * qD) * h1 + (eB * pV) * h2 + (pV * qD) * hP0'
    dsimp only [Dk, Nk, mobRat]
    apply mul_right_cancel₀ hd0k
    have hu_mul : ((K11 h0.1 * cubeRestrict P k 0 + K11 h0.2.1) /
        (K11 h0.2.2.1 * cubeRestrict P k 0 + K11 h0.2.2.2) - cubeRestrict P k 6) *
        (K11 h0.2.2.1 * cubeRestrict P k 0 + K11 h0.2.2.2) =
        (K11 h0.1 * cubeRestrict P k 0 + K11 h0.2.1) -
        (K11 h0.2.2.1 * cubeRestrict P k 0 + K11 h0.2.2.2) * cubeRestrict P k 6 := by
      rw [sub_mul, div_mul_cancel₀ _ hd0k]; ring
    linear_combination -hprod +
      (-K11 m.2.2.1 * (K11 h7.1 * cubeRestrict P k 7 + K11 h7.2.1) -
       (K11 m.2.2.2 * (cubeRestrict P k 2 - cubeRestrict P k 3) - K11 m.2.2.1 * cubeRestrict P k 1) *
         (K11 h7.2.2.1 * cubeRestrict P k 7 + K11 h7.2.2.2)) * hu_mul
  have hcube_DN : ∀ k : Fin 4,
      let t := cubeRestrict P ⟨k.val, by omega⟩
      let U := mobRat h0 (t 0) - t 6
      let V := t 4 - t 5
      Dk U V * mobRat h7 (t 7) = Nk U V (t 1) (t 2) (t 3) := by
    intro k
    have hraw := hcube_DN_raw ⟨k.val, by omega⟩
    have hd7k : K11 h7.2.2.1 * cubeRestrict P ⟨k.val, by omega⟩ 7 + K11 h7.2.2.2 ≠ 0 :=
      mobRat_den_ne_zero hh7 fun c ↦ by
        rw [cubeRestrict_lower_seven, ← solCoord_lower]; exact hnc_lo k c
    dsimp only [mobRat]
    rw [mul_div_assoc', div_eq_iff hd7k]
    exact hraw
  -- Step 3: Solve explicitly for `y0, y1, y2, y3` (`solCoord P 11..14`) and form `N4 * D6 = N6 * D4`!
  let X11 : Fin 11 → RatF (Fin 11) K := fun i ↦ toRat (X i)
  -- Check `D_ℓ ≠ 0` on `ℓ = 0, 1, 2, 3` (`-γ (h0(x0) - x_c) + α (x_a - x_b) ≠ 0`):
  have hD_base_ne : ∀ (a b c : Fin 11), a ≠ b → a ≠ c → b ≠ c → a ≠ 0 → b ≠ 0 → c ≠ 0 →
      Dk (mobRat h0 (X11 0) - X11 c) (X11 a - X11 b) ≠ 0 := by
    intro a b c hab hac hbc ha0 hb0 hc0 hzero
    have hda := congrArg (pderivFrac a) hzero
    have hdc := congrArg (pderivFrac c) hzero
    have h0a : pderivFrac a (mobRat h0 (X11 0)) = 0 := by
      simp only [mobRat, X11, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne ha0.symm, toRat_zero,
        mul_zero, zero_mul, add_zero, sub_self, zero_div]
    have h0c : pderivFrac c (mobRat h0 (X11 0)) = 0 := by
      simp only [mobRat, X11, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hc0.symm, toRat_zero,
        mul_zero, zero_mul, add_zero, sub_self, zero_div]
    simp only [Dk, X11, K11, pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_neg, pderivFrac_C,
      pderivFrac_zero, h0a, h0c, pderivFrac_toRat, pderiv_X, Pi.single_eq_same,
      Pi.single_eq_of_ne hab.symm, Pi.single_eq_of_ne hac.symm, Pi.single_eq_of_ne hac, Pi.single_eq_of_ne hbc, toRat_zero, toRat_one,
      sub_zero, zero_sub, mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_neg, neg_neg, neg_zero] at hda hdc
    have hm1 : m.1 = 0 := hK11_inj (hda.trans (map_zero K11).symm)
    have hm3 : m.2.2.1 = 0 := hK11_inj (hdc.trans (map_zero K11).symm)
    exact hm (by simp [gdet, hm1, hm3])
  let U0 := mobRat h0 (X11 0) - X11 8;  let V0 := X11 5 - X11 6
  let U1 := mobRat h0 (X11 0) - X11 9;  let V1 := X11 5 - X11 7
  let U2 := mobRat h0 (X11 0) - X11 10; let V2 := X11 6 - X11 7
  let U3 := mobRat h0 (X11 0) - X11 10; let V3 := X11 8 - X11 9
  have hD0_ne : Dk U0 V0 ≠ 0 := hD_base_ne 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hD1_ne : Dk U1 V1 ≠ 0 := hD_base_ne 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hD2_ne : Dk U2 V2 ≠ 0 := hD_base_ne 6 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hD3_ne : Dk U3 V3 ≠ 0 := hD_base_ne 8 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsol_y :
      solCoord P 11 = mobRat (ginv h7) (Nk U0 V0 (X11 1) (X11 2) (X11 3) / Dk U0 V0) ∧
      solCoord P 12 = mobRat (ginv h7) (Nk U1 V1 (X11 1) (X11 2) (X11 4) / Dk U1 V1) ∧
      solCoord P 13 = mobRat (ginv h7) (Nk U2 V2 (X11 1) (X11 3) (X11 4) / Dk U2 V2) ∧
      solCoord P 14 = mobRat (ginv h7) (Nk U3 V3 (X11 2) (X11 3) (X11 4) / Dk U3 V3) := by
    have hinv_sol : ∀ (k : Fin 4) (U V t1 t2 t3 : RatF (Fin 11) K),
        Dk U V ≠ 0 →
        Dk U V * mobRat h7 (cubeRestrict P ⟨k.val, by omega⟩ 7) = Nk U V t1 t2 t3 →
        cubeRestrict P ⟨k.val, by omega⟩ 7 = mobRat (ginv h7) (Nk U V t1 t2 t3 / Dk U V) := by
      intro k U V t1 t2 t3 hDne heq
      have h1 : mobRat h7 (cubeRestrict P ⟨k.val, by omega⟩ 7) = Nk U V t1 t2 t3 / Dk U V :=
        (eq_div_iff hDne).mpr (by rw [mul_comm]; exact heq)
      rw [← h1]
      exact (mobRat_inv_cancel hh7 (mobRat_den_ne_zero hh7 fun c ↦ by
        rw [cubeRestrict_lower_seven, ← solCoord_lower]; exact hnc_lo k c)).symm
    have hcr_init : ∀ (k : Fin 8) (s : Fin 8) (u : Fin 11),
        cubeVertex k s = ⟨u.val, by omega⟩ → cubeRestrict P k s = X11 u := fun k s u hu ↦ by
      change solCoord P (cubeVertex k s) = toRat (X u); rw [hu]; exact solCoord_init P u
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h : Dk (mobRat h0 (cubeRestrict P 0 0) - cubeRestrict P 0 6)
          (cubeRestrict P 0 4 - cubeRestrict P 0 5) * mobRat h7 (cubeRestrict P 0 7) =
          Nk (mobRat h0 (cubeRestrict P 0 0) - cubeRestrict P 0 6)
            (cubeRestrict P 0 4 - cubeRestrict P 0 5)
            (cubeRestrict P 0 1) (cubeRestrict P 0 2) (cubeRestrict P 0 3) := hcube_DN 0
      have h' : Dk U0 V0 * mobRat h7 (cubeRestrict P 0 7) = Nk U0 V0 (X11 1) (X11 2) (X11 3) := by
        simpa only [U0, V0, hcr_init 0 0 0 rfl, hcr_init 0 6 8 rfl, hcr_init 0 4 5 rfl,
          hcr_init 0 5 6 rfl, hcr_init 0 1 1 rfl, hcr_init 0 2 2 rfl, hcr_init 0 3 3 rfl] using h
      exact hinv_sol 0 U0 V0 (X11 1) (X11 2) (X11 3) hD0_ne h'
    · have h : Dk (mobRat h0 (cubeRestrict P 1 0) - cubeRestrict P 1 6)
          (cubeRestrict P 1 4 - cubeRestrict P 1 5) * mobRat h7 (cubeRestrict P 1 7) =
          Nk (mobRat h0 (cubeRestrict P 1 0) - cubeRestrict P 1 6)
            (cubeRestrict P 1 4 - cubeRestrict P 1 5)
            (cubeRestrict P 1 1) (cubeRestrict P 1 2) (cubeRestrict P 1 3) := hcube_DN 1
      have h' : Dk U1 V1 * mobRat h7 (cubeRestrict P 1 7) = Nk U1 V1 (X11 1) (X11 2) (X11 4) := by
        simpa only [U1, V1, hcr_init 1 0 0 rfl, hcr_init 1 6 9 rfl, hcr_init 1 4 5 rfl,
          hcr_init 1 5 7 rfl, hcr_init 1 1 1 rfl, hcr_init 1 2 2 rfl, hcr_init 1 3 4 rfl] using h
      exact hinv_sol 1 U1 V1 (X11 1) (X11 2) (X11 4) hD1_ne h'
    · have h : Dk (mobRat h0 (cubeRestrict P 2 0) - cubeRestrict P 2 6)
          (cubeRestrict P 2 4 - cubeRestrict P 2 5) * mobRat h7 (cubeRestrict P 2 7) =
          Nk (mobRat h0 (cubeRestrict P 2 0) - cubeRestrict P 2 6)
            (cubeRestrict P 2 4 - cubeRestrict P 2 5)
            (cubeRestrict P 2 1) (cubeRestrict P 2 2) (cubeRestrict P 2 3) := hcube_DN 2
      have h' : Dk U2 V2 * mobRat h7 (cubeRestrict P 2 7) = Nk U2 V2 (X11 1) (X11 3) (X11 4) := by
        simpa only [U2, V2, hcr_init 2 0 0 rfl, hcr_init 2 6 10 rfl, hcr_init 2 4 6 rfl,
          hcr_init 2 5 7 rfl, hcr_init 2 1 1 rfl, hcr_init 2 2 3 rfl, hcr_init 2 3 4 rfl] using h
      exact hinv_sol 2 U2 V2 (X11 1) (X11 3) (X11 4) hD2_ne h'
    · have h : Dk (mobRat h0 (cubeRestrict P 3 0) - cubeRestrict P 3 6)
          (cubeRestrict P 3 4 - cubeRestrict P 3 5) * mobRat h7 (cubeRestrict P 3 7) =
          Nk (mobRat h0 (cubeRestrict P 3 0) - cubeRestrict P 3 6)
            (cubeRestrict P 3 4 - cubeRestrict P 3 5)
            (cubeRestrict P 3 1) (cubeRestrict P 3 2) (cubeRestrict P 3 3) := hcube_DN 3
      have h' : Dk U3 V3 * mobRat h7 (cubeRestrict P 3 7) = Nk U3 V3 (X11 2) (X11 3) (X11 4) := by
        simpa only [U3, V3, hcr_init 3 0 0 rfl, hcr_init 3 6 10 rfl, hcr_init 3 4 8 rfl,
          hcr_init 3 5 9 rfl, hcr_init 3 1 2 rfl, hcr_init 3 2 3 rfl, hcr_init 3 3 4 rfl] using h
      exact hinv_sol 3 U3 V3 (X11 2) (X11 3) (X11 4) hD3_ne h'
  -- From `k = 4` and `k = 6`: `N4 * D6 = N6 * D4`!
  have h46 :
      Nk (mobRat h0 (X11 1) - solCoord P 13) (solCoord P 11 - solCoord P 12) (X11 5) (X11 6) (X11 7) *
      Dk (mobRat h0 (X11 3) - solCoord P 14) (solCoord P 11 - solCoord P 13) =
      Nk (mobRat h0 (X11 3) - solCoord P 14) (solCoord P 11 - solCoord P 13) (X11 6) (X11 8) (X11 10) *
      Dk (mobRat h0 (X11 1) - solCoord P 13) (solCoord P 11 - solCoord P 12) := by
    have hcr_init : ∀ (k : Fin 8) (s : Fin 8) (u : Fin 11),
        cubeVertex k s = ⟨u.val, by omega⟩ → cubeRestrict P k s = X11 u := fun k s u hu ↦ by
      change solCoord P (cubeVertex k s) = toRat (X u); rw [hu]; exact solCoord_init P u
    have hcr_sol : ∀ (k : Fin 8) (s : Fin 8) (v : Fin 16),
        cubeVertex k s = v → cubeRestrict P k s = solCoord P v := fun k s v hv ↦ by
      change solCoord P (cubeVertex k s) = solCoord P v; rw [hv]
    have h4 : Dk (mobRat h0 (X11 1) - solCoord P 13) (solCoord P 11 - solCoord P 12) *
        (K11 h7.1 * solCoord P 15 + K11 h7.2.1) =
        Nk (mobRat h0 (X11 1) - solCoord P 13) (solCoord P 11 - solCoord P 12) (X11 5) (X11 6) (X11 7) *
        (K11 h7.2.2.1 * solCoord P 15 + K11 h7.2.2.2) := by
      simpa only [hcr_init 4 0 1 rfl, hcr_sol 4 6 13 rfl, hcr_sol 4 4 11 rfl, hcr_sol 4 5 12 rfl,
        hcr_init 4 1 5 rfl, hcr_init 4 2 6 rfl, hcr_init 4 3 7 rfl, hcr_sol 4 7 15 rfl] using hcube_DN_raw 4
    have h6 : Dk (mobRat h0 (X11 3) - solCoord P 14) (solCoord P 11 - solCoord P 13) *
        (K11 h7.1 * solCoord P 15 + K11 h7.2.1) =
        Nk (mobRat h0 (X11 3) - solCoord P 14) (solCoord P 11 - solCoord P 13) (X11 6) (X11 8) (X11 10) *
        (K11 h7.2.2.1 * solCoord P 15 + K11 h7.2.2.2) := by
      simpa only [hcr_init 6 0 3 rfl, hcr_sol 6 6 14 rfl, hcr_sol 6 4 11 rfl, hcr_sol 6 5 13 rfl,
        hcr_init 6 1 6 rfl, hcr_init 6 2 8 rfl, hcr_init 6 3 10 rfl, hcr_sol 6 7 15 rfl] using hcube_DN_raw 6
    by_cases hden : K11 h7.2.2.1 * solCoord P 15 + K11 h7.2.2.2 = 0
    · have hnum_ne : K11 h7.1 * solCoord P 15 + K11 h7.2.1 ≠ 0 := fun hnum ↦ by
        have hdet0 : K11 (gdet h7) = 0 := by
          simp only [gdet, map_sub, map_mul]
          by_cases hs15 : solCoord P 15 = 0
          · simp only [hs15, mul_zero, zero_add] at hnum hden; rw [hnum, hden]; ring
          · apply mul_right_cancel₀ hs15
            linear_combination K11 h7.2.2.2 * hnum - K11 h7.2.1 * hden
        exact hh7 (hK11_inj (hdet0.trans (map_zero K11).symm))
      rw [hden, mul_zero] at h4 h6
      have hd4 := (mul_eq_zero.mp h4).resolve_right hnum_ne
      have hd6 := (mul_eq_zero.mp h6).resolve_right hnum_ne
      rw [hd4, hd6, mul_zero, mul_zero]
    · apply mul_right_cancel₀ hden
      have hmul :
          (Nk (mobRat h0 (X11 1) - solCoord P 13) (solCoord P 11 - solCoord P 12) (X11 5) (X11 6) (X11 7) *
            (K11 h7.2.2.1 * solCoord P 15 + K11 h7.2.2.2)) *
          Dk (mobRat h0 (X11 3) - solCoord P 14) (solCoord P 11 - solCoord P 13) =
          (Nk (mobRat h0 (X11 3) - solCoord P 14) (solCoord P 11 - solCoord P 13) (X11 6) (X11 8) (X11 10) *
            (K11 h7.2.2.1 * solCoord P 15 + K11 h7.2.2.2)) *
          Dk (mobRat h0 (X11 1) - solCoord P 13) (solCoord P 11 - solCoord P 12) := by
        rw [← h4, ← h6]; ring
      linear_combination hmul
  -- Now specialize `X 4 ↦ X 3` by writing `h46` as a polynomial identity over a concrete denominator `Q` with `ev34 Q ≠ 0`!
  -- Let `h0p (i : Fin 11) := C h0.1 * X i + C h0.2.1`, `h0q (i : Fin 11) := C h0.2.2.1 * X i + C h0.2.2.2`!
  have htoC11 : ∀ c : K, toRat (C c : MvPolynomial (Fin 11) K) = K11 c := fun _ ↦ rfl
  let h0p (i : Fin 11) : MvPolynomial (Fin 11) K := C h0.1 * X i + C h0.2.1
  let h0q (i : Fin 11) : MvPolynomial (Fin 11) K := C h0.2.2.1 * X i + C h0.2.2.2
  let Up (c : Fin 11) : MvPolynomial (Fin 11) K := h0p 0 - h0q 0 * X c
  let Dp (a b c : Fin 11) : MvPolynomial (Fin 11) K := -C m.2.2.1 * Up c + C m.1 * (h0q 0 * (X a - X b))
  let Np (a b c i1 i2 i3 : Fin 11) : MvPolynomial (Fin 11) K :=
    (C m.2.2.2 * Up c - C m.2.1 * (h0q 0 * (X a - X b))) * (X i2 - X i3) + Dp a b c * X i1
  let Yp (a b c i1 i2 i3 : Fin 11) : MvPolynomial (Fin 11) K :=
    C h7.2.2.2 * Np a b c i1 i2 i3 - C h7.2.1 * Dp a b c
  let Yq (a b c i1 i2 i3 : Fin 11) : MvPolynomial (Fin 11) K :=
    -C h7.2.2.1 * Np a b c i1 i2 i3 + C h7.1 * Dp a b c
  have hY_eq : ∀ (a b c i1 i2 i3 : Fin 11),
      Dk (mobRat h0 (X11 0) - X11 c) (X11 a - X11 b) ≠ 0 →
      mobRat (ginv h7) (Nk (mobRat h0 (X11 0) - X11 c) (X11 a - X11 b) (X11 i1) (X11 i2) (X11 i3) /
        Dk (mobRat h0 (X11 0) - X11 c) (X11 a - X11 b)) =
      toRat (Yp a b c i1 i2 i3) / toRat (Yq a b c i1 i2 i3) := by
    intro a b c i1 i2 i3 hD0
    have hq0 : toRat (h0q 0) ≠ 0 := by
      simpa only [h0q, toRat_add, toRat_mul, htoC11] using mobRat_den_ne_zero hh0 (hX_nc 0)
    have hUp_eq : toRat (Up c) = toRat (h0q 0) * (mobRat h0 (X11 0) - X11 c) := by
      have hq0_eq : toRat (h0q 0) = K11 h0.2.2.1 * X11 0 + K11 h0.2.2.2 := by
        simp only [h0q, toRat_add, toRat_mul, htoC11, X11]
      have hp0_eq : toRat (h0p 0) = K11 h0.1 * X11 0 + K11 h0.2.1 := by
        simp only [h0p, toRat_add, toRat_mul, htoC11, X11]
      have hq0' : K11 h0.2.2.1 * X11 0 + K11 h0.2.2.2 ≠ 0 := hq0_eq ▸ hq0
      simp only [Up, mobRat, toRat_sub, toRat_mul, hq0_eq, hp0_eq]
      rw [mul_sub, mul_div_cancel₀ _ hq0']
    have hDp_eq : toRat (Dp a b c) = toRat (h0q 0) * Dk (mobRat h0 (X11 0) - X11 c) (X11 a - X11 b) := by
      simp only [Dp, Dk, toRat_add, toRat_sub, toRat_mul, toRat_neg, htoC11, hUp_eq, X11]; ring
    have hNp_eq : toRat (Np a b c i1 i2 i3) =
        toRat (h0q 0) * Nk (mobRat h0 (X11 0) - X11 c) (X11 a - X11 b) (X11 i1) (X11 i2) (X11 i3) := by
      simp only [Np, Nk, toRat_add, toRat_sub, toRat_mul, htoC11, hUp_eq, hDp_eq, X11]; ring
    set q := toRat (h0q 0)
    set N := Nk (mobRat h0 (X11 0) - X11 c) (X11 a - X11 b) (X11 i1) (X11 i2) (X11 i3)
    set D := Dk (mobRat h0 (X11 0) - X11 c) (X11 a - X11 b)
    simp only [Yp, Yq, mobRat, ginv, gadj, map_neg, toRat_sub, toRat_add, toRat_mul, htoC11, hNp_eq, hDp_eq]
    have hnum : K11 h7.2.2.2 * (N / D) + -K11 h7.2.1 = (K11 h7.2.2.2 * N - K11 h7.2.1 * D) / D := by
      rw [eq_div_iff hD0, add_mul, mul_assoc, div_mul_cancel₀ _ hD0]; ring
    have hden : -K11 h7.2.2.1 * (N / D) + K11 h7.1 = (-K11 h7.2.2.1 * N + K11 h7.1 * D) / D := by
      rw [eq_div_iff hD0, add_mul, mul_assoc, div_mul_cancel₀ _ hD0]
    change (K11 h7.2.2.2 * (N / D) + -K11 h7.2.1) / (-K11 h7.2.2.1 * (N / D) + K11 h7.1) = _
    rw [hnum, hden, div_div_div_cancel_right₀ hD0, ← mul_div_mul_left _ _ hq0]
    have hnum2 : q * (K11 h7.2.2.2 * N - K11 h7.2.1 * D) = K11 h7.2.2.2 * (q * N) - K11 h7.2.1 * (q * D) := by ring
    have hden2 : q * (-K11 h7.2.2.1 * N + K11 h7.1 * D) = -K11 h7.2.2.1 * (q * N) + K11 h7.1 * (q * D) := by ring
    rw [hnum2, hden2]
  -- Evaluate `ev34 := aeval (update X 4 (X 3))`!
  let ev34 : MvPolynomial (Fin 11) K →ₐ[K] MvPolynomial (Fin 11) K :=
    aeval (Function.update (X : Fin 11 → MvPolynomial (Fin 11) K) 4 (X 3))
  have hev_h0q : ∀ i : Fin 11, i ≠ 4 → toRat (ev34 (h0q i)) ≠ 0 := fun i hi ↦ by
    have h : ev34 (h0q i) = h0q i := by simp [ev34, h0q, hi]
    rw [h]; simpa only [h0q, toRat_add, toRat_mul, htoC11] using mobRat_den_ne_zero hh0 (hX_nc i)
  have hev_Dp : ∀ (a b c : Fin 11), a ≠ 4 → b ≠ 4 → c ≠ 4 → a ≠ b → a ≠ c → b ≠ c → a ≠ 0 → b ≠ 0 → c ≠ 0 →
      toRat (ev34 (Dp a b c)) ≠ 0 := by
    intro a b c ha4 hb4 hc4 hab hac hbc ha0 hb0 hc0
    have hev : ev34 (Dp a b c) = Dp a b c := by
      simp [ev34, Dp, Up, h0p, h0q, ha4, hb4, hc4]
    rw [hev]
    have hq0 : toRat (h0q 0) ≠ 0 := by simpa only [h0q, toRat_add, toRat_mul, htoC11] using mobRat_den_ne_zero hh0 (hX_nc 0)
    have hUp_eq : toRat (Up c) = toRat (h0q 0) * (mobRat h0 (X11 0) - X11 c) := by
      have hq0_eq : toRat (h0q 0) = K11 h0.2.2.1 * X11 0 + K11 h0.2.2.2 := by
        simp only [h0q, toRat_add, toRat_mul, htoC11, X11]
      have hp0_eq : toRat (h0p 0) = K11 h0.1 * X11 0 + K11 h0.2.1 := by
        simp only [h0p, toRat_add, toRat_mul, htoC11, X11]
      have hq0' : K11 h0.2.2.1 * X11 0 + K11 h0.2.2.2 ≠ 0 := hq0_eq ▸ hq0
      simp only [Up, mobRat, toRat_sub, toRat_mul, hq0_eq, hp0_eq]
      rw [mul_sub, mul_div_cancel₀ _ hq0']
    have hDp_eq : toRat (Dp a b c) = toRat (h0q 0) * Dk (mobRat h0 (X11 0) - X11 c) (X11 a - X11 b) := by
      simp only [Dp, Dk, toRat_add, toRat_sub, toRat_mul, toRat_neg, htoC11, hUp_eq, X11]; ring
    rw [hDp_eq]; exact mul_ne_zero hq0 (hD_base_ne a b c hab hac hbc ha0 hb0 hc0)
  -- Check `ev34 (Yq ...)` is nonzero for all 4 lower cubes!
  have hev_Yq_ne : ∀ (a b c i1 i2 i3 : Fin 11),
      a ≠ 4 → b ≠ 4 → c ≠ 4 → i1 ≠ 4 → i2 ≠ 4 → a ≠ b → a ≠ c → b ≠ c → a ≠ 0 → b ≠ 0 → c ≠ 0 →
      i1 ≠ 0 → i1 ≠ a → i1 ≠ b → i1 ≠ c → i1 ≠ i2 → i1 ≠ i3 → i1 ≠ 3 →
      toRat (ev34 (Yq a b c i1 i2 i3)) ≠ 0 := by
    intro a b c i1 i2 i3 ha4 hb4 hc4 hi14 hi24 hab hac hbc ha0 hb0 hc0 hi10 hi1a hi1b hi1c hi12 hi13 hi1_3 h0
    have hDp_ev : toRat (ev34 (Dp a b c)) ≠ 0 := hev_Dp a b c ha4 hb4 hc4 hab hac hbc ha0 hb0 hc0
    have hY_ev : toRat (ev34 (Yq a b c i1 i2 i3)) =
        (-K11 h7.2.2.1 * X11 i1 + K11 h7.1) * toRat (ev34 (Dp a b c)) -
        K11 h7.2.2.1 * toRat (ev34 ((C m.2.2.2 * Up c - C m.2.1 * (h0q 0 * (X a - X b))) * (X i2 - X i3))) := by
      have hN_ev : ev34 (Np a b c i1 i2 i3) =
          ev34 ((C m.2.2.2 * Up c - C m.2.1 * (h0q 0 * (X a - X b))) * (X i2 - X i3)) +
          ev34 (Dp a b c) * X i1 := by
        simp only [Np, map_add, map_mul, ev34, aeval_X, Function.update_of_ne hi14]
      have hYq_ev : ev34 (Yq a b c i1 i2 i3) =
          -C h7.2.2.1 * ev34 (Np a b c i1 i2 i3) + C h7.1 * ev34 (Dp a b c) := by
        simp only [Yq, map_add, map_mul, map_neg, ev34, aeval_C, MvPolynomial.algebraMap_eq]
      rw [hYq_ev, hN_ev]
      simp only [toRat_add, toRat_mul, toRat_neg, X11, htoC11]
      ring
    rw [hY_ev] at h0
    by_cases hc7 : h7.2.2.1 = 0
    · simp only [hc7, map_zero, neg_zero, zero_mul, zero_add, sub_zero] at h0
      have ha7 : h7.1 = 0 := hK11_inj ((mul_eq_zero.mp h0).resolve_right hDp_ev |>.trans (map_zero K11).symm)
      exact hh7 (by simp [gdet, ha7, hc7])
    · -- Differentiate `h0` wrt `i1`! The 2nd term is FREE of `i1` (since `i1 ∉ {0, a, b, c, i2, i3, 3}`)!
      have hd := congrArg (pderivFrac i1) h0
      have hfree : ∀ R : MvPolynomial (Fin 11) K, i1 ∉ R.vars → pderivFrac i1 (toRat R) = 0 := fun R hR ↦ by
        rw [pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars hR, toRat_zero]
      have hUp_sub : (Up c).vars ⊆ {0, c} := by
        classical
        have hp : (h0p 0).vars ⊆ {0} := (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (by simp)) (by simp))
        have hq : (h0q 0).vars ⊆ {0} := (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (by simp)) (by simp))
        exact (vars_sub_subset _).trans (union_subset (hp.trans (by simp)) ((vars_mul _ _).trans (union_subset (hq.trans (by simp)) (by simp))))
      have hhq0_sub : (h0q 0).vars ⊆ {0} := by
        classical exact (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (by simp)) (by simp))
      have hDp_free : i1 ∉ (ev34 (Dp a b c)).vars := by
        have : ev34 (Dp a b c) = Dp a b c := by simp [ev34, Dp, Up, h0p, h0q, ha4, hb4, hc4]
        rw [this]; intro hm
        have hsub : (Dp a b c).vars ⊆ {0, a, b, c} := by
          classical
          refine (vars_add_subset _ _).trans (union_subset ?_ ?_)
          · exact (vars_mul _ _).trans (union_subset (by simp) (hUp_sub.trans (by simp [Finset.insert_subset_iff])))
          · exact (vars_mul _ _).trans (union_subset (by simp) ((vars_mul _ _).trans
              (union_subset (hhq0_sub.trans (by simp)) ((vars_sub_subset _).trans (by simp [Finset.insert_subset_iff])))))
        have := hsub hm; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h | h | h
        · exact hi10 h
        · exact hi1a h
        · exact hi1b h
        · exact hi1c h
      have h2_free : i1 ∉ (ev34 ((C m.2.2.2 * Up c - C m.2.1 * (h0q 0 * (X a - X b))) * (X i2 - X i3))).vars := by
        intro hm
        obtain ⟨s, hs, hvs⟩ := mem_vars_aeval hm
        have hsub : ((C m.2.2.2 * Up c - C m.2.1 * (h0q 0 * (X a - X b))) * (X i2 - X i3)).vars ⊆ {0, a, b, c, i2, i3} := by
          classical
          refine (vars_mul _ _).trans (union_subset ?_ ((vars_sub_subset _).trans (by simp [Finset.insert_subset_iff])))
          refine (vars_sub_subset _).trans (union_subset ?_ ?_)
          · exact (vars_mul _ _).trans (union_subset (by simp) (hUp_sub.trans (by simp [Finset.insert_subset_iff])))
          · exact (vars_mul _ _).trans (union_subset (by simp) ((vars_mul _ _).trans
              (union_subset (hhq0_sub.trans (by simp)) ((vars_sub_subset _).trans (by simp [Finset.insert_subset_iff])))))
        have hs' := hsub hs
        by_cases hs4 : s = 4
        · subst hs4; simp only [Function.update_self, vars_X, mem_singleton] at hvs; exact hi1_3 hvs
        · simp only [Function.update_of_ne hs4, vars_X, mem_singleton] at hvs
          subst hvs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
          rcases hs' with h | h | h | h | h | h
          · exact hi10 h
          · exact hi1a h
          · exact hi1b h
          · exact hi1c h
          · exact hi12 h
          · exact hi13 h
      rw [pderivFrac_zero, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul, pderivFrac_C,
        pderivFrac_add, pderivFrac_mul, pderivFrac_neg, pderivFrac_C, pderivFrac_C,
        show pderivFrac i1 (X11 i1) = 1 from by rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one],
        hfree _ hDp_free, hfree _ h2_free] at hd
      simp only [zero_mul, mul_zero, add_zero, zero_add, sub_zero, mul_one, neg_zero] at hd
      exact hK11_ne _ hc7 (neg_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hDp_ev))
  -- Apply `ev34` to the cleared-denominator form of `h46`!
  let y0_ev : RatF (Fin 11) K := toRat (ev34 (Yp 5 6 8 1 2 3)) / toRat (ev34 (Yq 5 6 8 1 2 3))
  let y1_ev : RatF (Fin 11) K := toRat (ev34 (Yp 5 7 9 1 2 4)) / toRat (ev34 (Yq 5 7 9 1 2 4))
  let y2_ev : RatF (Fin 11) K := toRat (ev34 (Yp 6 7 10 1 3 4)) / toRat (ev34 (Yq 6 7 10 1 3 4))
  let y3_ev : RatF (Fin 11) K := toRat (ev34 (Yp 8 9 10 2 3 4)) / toRat (ev34 (Yq 8 9 10 2 3 4))
  have hy2_ev : y2_ev = mobRat (ginv h7) (X11 1) := by
    have hD2_ev := hev_Dp 6 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hN2_ev : ev34 (Np 6 7 10 1 3 4) = ev34 (Dp 6 7 10) * X 1 := by
      simp [ev34, Np]
    have hp2 : ev34 (Yp 6 7 10 1 3 4) = ev34 (Dp 6 7 10) * (C h7.2.2.2 * X 1 - C h7.2.1) := by
      have hC : ∀ c : K, ev34 (C c) = C c := fun c ↦ by simp [ev34]
      simp only [Yp, map_sub, map_mul, hC, hN2_ev]; ring
    have hq2 : ev34 (Yq 6 7 10 1 3 4) = ev34 (Dp 6 7 10) * (-C h7.2.2.1 * X 1 + C h7.1) := by
      have hC : ∀ c : K, ev34 (C c) = C c := fun c ↦ by simp [ev34]
      simp only [Yq, map_add, map_mul, map_neg, hC, hN2_ev]; ring
    dsimp only [y2_ev]
    rw [hp2, hq2, toRat_mul, toRat_mul, mul_div_mul_left _ _ hD2_ev]
    simp only [mobRat, ginv, gadj, map_neg, toRat_add, toRat_mul, X11, htoC11, K11, sub_eq_add_neg]
  have hy3_ev : y3_ev = mobRat (ginv h7) (X11 2) := by
    have hD3_ev := hev_Dp 8 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hN3_ev : ev34 (Np 8 9 10 2 3 4) = ev34 (Dp 8 9 10) * X 2 := by
      simp [ev34, Np]
    have hp3 : ev34 (Yp 8 9 10 2 3 4) = ev34 (Dp 8 9 10) * (C h7.2.2.2 * X 2 - C h7.2.1) := by
      have hC : ∀ c : K, ev34 (C c) = C c := fun c ↦ by simp [ev34]
      simp only [Yp, map_sub, map_mul, hC, hN3_ev]; ring
    have hq3 : ev34 (Yq 8 9 10 2 3 4) = ev34 (Dp 8 9 10) * (-C h7.2.2.1 * X 2 + C h7.1) := by
      have hC : ∀ c : K, ev34 (C c) = C c := fun c ↦ by simp [ev34]
      simp only [Yq, map_add, map_mul, map_neg, hC, hN3_ev]; ring
    dsimp only [y3_ev]
    rw [hp3, hq3, toRat_mul, toRat_mul, mul_div_mul_left _ _ hD3_ev]
    simp only [mobRat, ginv, gadj, map_neg, toRat_add, toRat_mul, X11, htoC11, K11, sub_eq_add_neg]
  -- Lift `h46` across `ev34`!
  have h46_ev :
      Nk (mobRat h0 (X11 1) - y2_ev) (y0_ev - y1_ev) (X11 5) (X11 6) (X11 7) *
      Dk (mobRat h0 (X11 3) - y3_ev) (y0_ev - y2_ev) =
      Nk (mobRat h0 (X11 3) - y3_ev) (y0_ev - y2_ev) (X11 6) (X11 8) (X11 10) *
      Dk (mobRat h0 (X11 1) - y2_ev) (y0_ev - y1_ev) := by
    let Yp0 := Yp 5 6 8 1 2 3;  let Yq0 := Yq 5 6 8 1 2 3
    let Yp1 := Yp 5 7 9 1 2 4;  let Yq1 := Yq 5 7 9 1 2 4
    let Yp2 := Yp 6 7 10 1 3 4; let Yq2 := Yq 6 7 10 1 3 4
    let Yp3 := Yp 8 9 10 2 3 4; let Yq3 := Yq 8 9 10 2 3 4
    let U4p := h0p 1 * Yq2 - h0q 1 * Yp2
    let V4p := Yp0 * Yq1 - Yp1 * Yq0
    let D4p := -C m.2.2.1 * U4p * (Yq0 * Yq1) + C m.1 * V4p * (h0q 1 * Yq2)
    let N4p := (C m.2.2.2 * U4p * (Yq0 * Yq1) - C m.2.1 * V4p * (h0q 1 * Yq2)) * (X 6 - X 7) + D4p * X 5
    let U6p := h0p 3 * Yq3 - h0q 3 * Yp3
    let V6p := Yp0 * Yq2 - Yp2 * Yq0
    let D6p := -C m.2.2.1 * U6p * (Yq0 * Yq2) + C m.1 * V6p * (h0q 3 * Yq3)
    let N6p := (C m.2.2.2 * U6p * (Yq0 * Yq2) - C m.2.1 * V6p * (h0q 3 * Yq3)) * (X 8 - X 10) + D6p * X 6
    have hq1_ne : toRat (h0q 1) ≠ 0 := by simpa only [h0q, toRat_add, toRat_mul, htoC11] using mobRat_den_ne_zero hh0 (hX_nc 1)
    have hq3_ne : toRat (h0q 3) ≠ 0 := by simpa only [h0q, toRat_add, toRat_mul, htoC11] using mobRat_den_ne_zero hh0 (hX_nc 3)
    have hYq0e : toRat (ev34 Yq0) ≠ 0 := hev_Yq_ne 5 6 8 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hYq1e : toRat (ev34 Yq1) ≠ 0 := hev_Yq_ne 5 7 9 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hYq2e : toRat (ev34 Yq2) ≠ 0 := hev_Yq_ne 6 7 10 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hYq3e : toRat (ev34 Yq3) ≠ 0 := hev_Yq_ne 8 9 10 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hYq_ne : ∀ (Q : MvPolynomial (Fin 11) K), toRat (ev34 Q) ≠ 0 → toRat Q ≠ 0 := fun Q hQe h0 ↦
      hQe (by rw [toRat_injective (h0.trans toRat_zero.symm), map_zero, toRat_zero])
    have hYq0 : toRat Yq0 ≠ 0 := hYq_ne Yq0 hYq0e
    have hYq1 : toRat Yq1 ≠ 0 := hYq_ne Yq1 hYq1e
    have hYq2 : toRat Yq2 ≠ 0 := hYq_ne Yq2 hYq2e
    have hYq3 : toRat Yq3 ≠ 0 := hYq_ne Yq3 hYq3e
    -- Abstract numerator/denominator clearance lemma (avoids unfolding `Yp, Yq` inside `ring`/`simp`!):
    have hclear_ND : ∀ (hp1 hq1 hp2 hq2 a1 b1 a2 b2 x1 x2 x3 : RatF (Fin 11) K),
        hq1 ≠ 0 → hq2 ≠ 0 → b1 ≠ 0 → b2 ≠ 0 →
        let u := hp1 * hq2 - hq1 * hp2
        let v := a1 * b2 - a2 * b1
        let D := -K11 m.2.2.1 * u * (b1 * b2) + K11 m.1 * v * (hq1 * hq2)
        let N := (K11 m.2.2.2 * u * (b1 * b2) - K11 m.2.1 * v * (hq1 * hq2)) * (x2 - x3) + D * x1
        D = (hq1 * hq2 * b1 * b2) * Dk (hp1 / hq1 - hp2 / hq2) (a1 / b1 - a2 / b2) ∧
        N = (hq1 * hq2 * b1 * b2) * Nk (hp1 / hq1 - hp2 / hq2) (a1 / b1 - a2 / b2) x1 x2 x3 := by
      intro hp1 hq1 hp2 hq2 a1 b1 a2 b2 x1 x2 x3 h1 h2 h3 h4
      constructor
      · simp only [Dk]; field_simp [h1, h2, h3, h4]
      · simp only [Nk, Dk]; field_simp [h1, h2, h3, h4]
    have hmob_eq : ∀ i : Fin 11, mobRat h0 (X11 i) = toRat (h0p i) / toRat (h0q i) := fun i ↦ by
      simp only [mobRat, X11, h0p, h0q, toRat_add, toRat_mul, htoC11, K11]
    have hF_zero : N4p * D6p - N6p * D4p = 0 := by
      rw [hsol_y.1, hsol_y.2.1, hsol_y.2.2.1, hsol_y.2.2.2,
        hY_eq 5 6 8 1 2 3 (hD_base_ne 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        hY_eq 5 7 9 1 2 4 (hD_base_ne 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        hY_eq 6 7 10 1 3 4 (hD_base_ne 6 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        hY_eq 8 9 10 2 3 4 (hD_base_ne 8 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        hmob_eq 1, hmob_eq 3] at h46
      have h4c := hclear_ND (toRat (h0p 1)) (toRat (h0q 1)) (toRat Yp2) (toRat Yq2)
        (toRat Yp0) (toRat Yq0) (toRat Yp1) (toRat Yq1) (X11 5) (X11 6) (X11 7) hq1_ne hYq2 hYq0 hYq1
      have h6c := hclear_ND (toRat (h0p 3)) (toRat (h0q 3)) (toRat Yp3) (toRat Yq3)
        (toRat Yp0) (toRat Yq0) (toRat Yp2) (toRat Yq2) (X11 6) (X11 8) (X11 10) hq3_ne hYq3 hYq0 hYq2
      have hD4_eq : toRat D4p = (toRat (h0q 1) * toRat Yq2 * toRat Yq0 * toRat Yq1) *
          Dk (toRat (h0p 1) / toRat (h0q 1) - toRat Yp2 / toRat Yq2) (toRat Yp0 / toRat Yq0 - toRat Yp1 / toRat Yq1) := by
        simpa only [D4p, U4p, V4p, toRat_add, toRat_sub, toRat_mul, toRat_neg, htoC11] using h4c.1
      have hN4_eq : toRat N4p = (toRat (h0q 1) * toRat Yq2 * toRat Yq0 * toRat Yq1) *
          Nk (toRat (h0p 1) / toRat (h0q 1) - toRat Yp2 / toRat Yq2) (toRat Yp0 / toRat Yq0 - toRat Yp1 / toRat Yq1) (X11 5) (X11 6) (X11 7) := by
        simpa only [N4p, D4p, U4p, V4p, toRat_add, toRat_sub, toRat_mul, toRat_neg, htoC11, X11] using h4c.2
      have hD6_eq : toRat D6p = (toRat (h0q 3) * toRat Yq3 * toRat Yq0 * toRat Yq2) *
          Dk (toRat (h0p 3) / toRat (h0q 3) - toRat Yp3 / toRat Yq3) (toRat Yp0 / toRat Yq0 - toRat Yp2 / toRat Yq2) := by
        simpa only [D6p, U6p, V6p, toRat_add, toRat_sub, toRat_mul, toRat_neg, htoC11] using h6c.1
      have hN6_eq : toRat N6p = (toRat (h0q 3) * toRat Yq3 * toRat Yq0 * toRat Yq2) *
          Nk (toRat (h0p 3) / toRat (h0q 3) - toRat Yp3 / toRat Yq3) (toRat Yp0 / toRat Yq0 - toRat Yp2 / toRat Yq2) (X11 6) (X11 8) (X11 10) := by
        simpa only [N6p, D6p, U6p, V6p, toRat_add, toRat_sub, toRat_mul, toRat_neg, htoC11, X11] using h6c.2
      apply toRat_injective
      rw [toRat_zero, toRat_sub, toRat_mul, toRat_mul, hN4_eq, hD6_eq, hN6_eq, hD4_eq]
      linear_combination (toRat (h0q 1) * toRat Yq2 * toRat Yq0 * toRat Yq1) *
        (toRat (h0q 3) * toRat Yq3 * toRat Yq0 * toRat Yq2) * h46
    have hev0 := congrArg (fun R ↦ toRat (ev34 R)) hF_zero
    rw [map_zero, toRat_zero, map_sub, map_mul, map_mul, toRat_sub, toRat_mul, toRat_mul] at hev0
    have h4e := hclear_ND (toRat (h0p 1)) (toRat (h0q 1)) (toRat (ev34 Yp2)) (toRat (ev34 Yq2))
      (toRat (ev34 Yp0)) (toRat (ev34 Yq0)) (toRat (ev34 Yp1)) (toRat (ev34 Yq1)) (X11 5) (X11 6) (X11 7) hq1_ne hYq2e hYq0e hYq1e
    have h6e := hclear_ND (toRat (h0p 3)) (toRat (h0q 3)) (toRat (ev34 Yp3)) (toRat (ev34 Yq3))
      (toRat (ev34 Yp0)) (toRat (ev34 Yq0)) (toRat (ev34 Yp2)) (toRat (ev34 Yq2)) (X11 6) (X11 8) (X11 10) hq3_ne hYq3e hYq0e hYq2e
    have hev_C : ∀ c : K, ev34 (C c) = C c := fun c ↦ by simp [ev34]
    have hev_p1 : ev34 (h0p 1) = h0p 1 := by simp [ev34, h0p]
    have hev_q1 : ev34 (h0q 1) = h0q 1 := by simp [ev34, h0q]
    have hev_p3 : ev34 (h0p 3) = h0p 3 := by simp [ev34, h0p]
    have hev_q3 : ev34 (h0q 3) = h0q 3 := by simp [ev34, h0q]
    have hev_X : ∀ i : Fin 11, i ≠ 4 → ev34 (X i) = X i := fun i hi ↦ by simp [ev34, hi]
    have hD4e_eq : toRat (ev34 D4p) = (toRat (h0q 1) * toRat (ev34 Yq2) * toRat (ev34 Yq0) * toRat (ev34 Yq1)) *
        Dk (mobRat h0 (X11 1) - y2_ev) (y0_ev - y1_ev) := by
      rw [hmob_eq 1]
      simpa only [D4p, U4p, V4p, map_add, map_sub, map_mul, map_neg, hev_C, hev_p1, hev_q1,
        toRat_add, toRat_sub, toRat_mul, toRat_neg, htoC11, y0_ev, y1_ev, y2_ev] using h4e.1
    have hN4e_eq : toRat (ev34 N4p) = (toRat (h0q 1) * toRat (ev34 Yq2) * toRat (ev34 Yq0) * toRat (ev34 Yq1)) *
        Nk (mobRat h0 (X11 1) - y2_ev) (y0_ev - y1_ev) (X11 5) (X11 6) (X11 7) := by
      rw [hmob_eq 1]
      simpa only [N4p, D4p, U4p, V4p, map_add, map_sub, map_mul, map_neg, hev_C, hev_p1, hev_q1,
        hev_X 5 (by decide), hev_X 6 (by decide), hev_X 7 (by decide),
        toRat_add, toRat_sub, toRat_mul, toRat_neg, htoC11, X11, y0_ev, y1_ev, y2_ev] using h4e.2
    have hD6e_eq : toRat (ev34 D6p) = (toRat (h0q 3) * toRat (ev34 Yq3) * toRat (ev34 Yq0) * toRat (ev34 Yq2)) *
        Dk (mobRat h0 (X11 3) - y3_ev) (y0_ev - y2_ev) := by
      rw [hmob_eq 3]
      simpa only [D6p, U6p, V6p, map_add, map_sub, map_mul, map_neg, hev_C, hev_p3, hev_q3,
        toRat_add, toRat_sub, toRat_mul, toRat_neg, htoC11, y0_ev, y2_ev, y3_ev] using h6e.1
    have hN6e_eq : toRat (ev34 N6p) = (toRat (h0q 3) * toRat (ev34 Yq3) * toRat (ev34 Yq0) * toRat (ev34 Yq2)) *
        Nk (mobRat h0 (X11 3) - y3_ev) (y0_ev - y2_ev) (X11 6) (X11 8) (X11 10) := by
      rw [hmob_eq 3]
      simpa only [N6p, D6p, U6p, V6p, map_add, map_sub, map_mul, map_neg, hev_C, hev_p3, hev_q3,
        hev_X 6 (by decide), hev_X 8 (by decide), hev_X 10 (by decide),
        toRat_add, toRat_sub, toRat_mul, toRat_neg, htoC11, X11, y0_ev, y2_ev, y3_ev] using h6e.2
    rw [hN4e_eq, hD6e_eq, hN6e_eq, hD4e_eq] at hev0
    have hfac : ((toRat (h0q 1) * toRat (ev34 Yq2) * toRat (ev34 Yq0) * toRat (ev34 Yq1)) *
        (toRat (h0q 3) * toRat (ev34 Yq3) * toRat (ev34 Yq0) * toRat (ev34 Yq2))) *
        (Nk (mobRat h0 (X11 1) - y2_ev) (y0_ev - y1_ev) (X11 5) (X11 6) (X11 7) *
          Dk (mobRat h0 (X11 3) - y3_ev) (y0_ev - y2_ev) -
         Nk (mobRat h0 (X11 3) - y3_ev) (y0_ev - y2_ev) (X11 6) (X11 8) (X11 10) *
          Dk (mobRat h0 (X11 1) - y2_ev) (y0_ev - y1_ev)) = 0 := by
      linear_combination hev0
    have hpre : (toRat (h0q 1) * toRat (ev34 Yq2) * toRat (ev34 Yq0) * toRat (ev34 Yq1)) *
        (toRat (h0q 3) * toRat (ev34 Yq3) * toRat (ev34 Yq0) * toRat (ev34 Yq2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hq1_ne hYq2e) hYq0e) hYq1e)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hq3_ne hYq3e) hYq0e) hYq2e)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hpre)
  -- Step 4: Differentiate `h46_ev` with respect to `10`! Notice `y0_ev, y1_ev, y2_ev, y3_ev` are ALL FREE of `10`!
  rw [hy2_ev, hy3_ev] at h46_ev
  have hd10_X : ∀ i : Fin 11, i ≠ 10 → pderivFrac 10 (X11 i) = 0 := fun i hi ↦ by
    rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hi, toRat_zero]
  have hd10_mob : ∀ (g : K × K × K × K) (i : Fin 11), i ≠ 10 → pderivFrac 10 (mobRat g (X11 i)) = 0 := fun g i hi ↦ by
    simp only [mobRat, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hd10_X i hi,
      zero_mul, mul_zero, add_zero, sub_self, zero_div]
  have hd10_Y : ∀ (a b c i1 i2 i3 : Fin 11),
      a ≠ 10 → b ≠ 10 → c ≠ 10 → i1 ≠ 10 → i2 ≠ 10 → i3 ≠ 10 →
      pderivFrac 10 (toRat (ev34 (Yp a b c i1 i2 i3))) = 0 ∧
      pderivFrac 10 (toRat (ev34 (Yq a b c i1 i2 i3))) = 0 := by
    intro a b c i1 i2 i3 ha hb hc h1 h2 h3
    have hd_evX : ∀ s : Fin 11, s ≠ 10 → pderivFrac 10 (toRat (ev34 (X s))) = 0 := fun s hs ↦ by
      by_cases hs4 : s = 4
      · subst hs4; simp only [ev34, aeval_X, Function.update_self, pderivFrac_toRat, pderiv_X,
          Pi.single_eq_of_ne (by decide : (3 : Fin 11) ≠ 10), toRat_zero]
      · simp only [ev34, aeval_X, Function.update_of_ne hs4, pderivFrac_toRat, pderiv_X,
          Pi.single_eq_of_ne hs, toRat_zero]
    have h10_ev : ∀ R : MvPolynomial (Fin 11) K, (10 : Fin 11) ∉ R.vars →
        pderivFrac 10 (toRat (ev34 R)) = 0 := fun R hR ↦ by
      have hcomp : toRat (ev34 R) =
          aeval (fun i : Fin 11 ↦ toRat (ev34 (X i))) R := by
        have h1 : (IsScalarTower.toAlgHom K (MvPolynomial (Fin 11) K) (RatF (Fin 11) K)).comp ev34 =
            aeval (fun i : Fin 11 ↦ toRat (ev34 (X i))) := by
          apply MvPolynomial.algHom_ext; intro i; simp [aeval_X]
        exact AlgHom.congr_fun h1 R
      rw [hcomp, pderivFrac_aeval_mv]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases hs : s ∈ R.vars
      · have hs10 : s ≠ 10 := fun h ↦ hR (h ▸ hs)
        rw [hd_evX s hs10, mul_zero]
      · rw [pderiv_eq_zero_of_notMem_vars hs, map_zero, zero_mul]
    have h10_not : ∀ R : MvPolynomial (Fin 11) K, R.vars ⊆ {0, a, b, c, i1, i2, i3} → (10 : Fin 11) ∉ R.vars := by
      intro R hR hm
      have hmem := hR hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h | h
      · exact absurd h (by decide)
      · exact ha h.symm
      · exact hb h.symm
      · exact hc h.symm
      · exact h1 h.symm
      · exact h2 h.symm
      · exact h3 h.symm
    have hv_C : ∀ k : K, (C k : MvPolynomial (Fin 11) K).vars ⊆ {0, a, b, c, i1, i2, i3} := by
      intro k; simp
    have hv_add : ∀ P Q : MvPolynomial (Fin 11) K, P.vars ⊆ {0, a, b, c, i1, i2, i3} →
        Q.vars ⊆ {0, a, b, c, i1, i2, i3} → (P + Q).vars ⊆ {0, a, b, c, i1, i2, i3} := by
      classical intro P Q hP hQ; exact (vars_add_subset P Q).trans (union_subset hP hQ)
    have hv_sub : ∀ P Q : MvPolynomial (Fin 11) K, P.vars ⊆ {0, a, b, c, i1, i2, i3} →
        Q.vars ⊆ {0, a, b, c, i1, i2, i3} → (P - Q).vars ⊆ {0, a, b, c, i1, i2, i3} := by
      classical intro P Q hP hQ; exact (vars_sub_subset (p := P) (q := Q)).trans (union_subset hP hQ)
    have hv_mul : ∀ P Q : MvPolynomial (Fin 11) K, P.vars ⊆ {0, a, b, c, i1, i2, i3} →
        Q.vars ⊆ {0, a, b, c, i1, i2, i3} → (P * Q).vars ⊆ {0, a, b, c, i1, i2, i3} := by
      classical intro P Q hP hQ; exact (vars_mul P Q).trans (union_subset hP hQ)
    have hv_neg : ∀ P : MvPolynomial (Fin 11) K, P.vars ⊆ {0, a, b, c, i1, i2, i3} →
        (-P).vars ⊆ {0, a, b, c, i1, i2, i3} := by
      intro P hP; simpa [vars_neg] using hP
    have hv_X : ∀ s : Fin 11, s ∈ ({0, a, b, c, i1, i2, i3} : Finset (Fin 11)) →
        (X s : MvPolynomial (Fin 11) K).vars ⊆ {0, a, b, c, i1, i2, i3} := by
      intro s hs; rw [vars_X]; exact Finset.singleton_subset_iff.mpr hs
    have hv_h0p : (h0p 0).vars ⊆ {0, a, b, c, i1, i2, i3} :=
      hv_add _ _ (hv_mul _ _ (hv_C _) (hv_X 0 (by simp))) (hv_C _)
    have hv_h0q : (h0q 0).vars ⊆ {0, a, b, c, i1, i2, i3} :=
      hv_add _ _ (hv_mul _ _ (hv_C _) (hv_X 0 (by simp))) (hv_C _)
    have hv_Up : (Up c).vars ⊆ {0, a, b, c, i1, i2, i3} :=
      hv_sub _ _ hv_h0p (hv_mul _ _ hv_h0q (hv_X c (by simp)))
    have hv_Dp : (Dp a b c).vars ⊆ {0, a, b, c, i1, i2, i3} :=
      hv_add _ _ (hv_mul _ _ (hv_neg _ (hv_C _)) hv_Up)
        (hv_mul _ _ (hv_C _) (hv_mul _ _ hv_h0q (hv_sub _ _ (hv_X a (by simp)) (hv_X b (by simp)))))
    have hv_Np : (Np a b c i1 i2 i3).vars ⊆ {0, a, b, c, i1, i2, i3} :=
      hv_add _ _ (hv_mul _ _ (hv_sub _ _ (hv_mul _ _ (hv_C _) hv_Up)
          (hv_mul _ _ (hv_C _) (hv_mul _ _ hv_h0q (hv_sub _ _ (hv_X a (by simp)) (hv_X b (by simp))))))
          (hv_sub _ _ (hv_X i2 (by simp)) (hv_X i3 (by simp))))
        (hv_mul _ _ hv_Dp (hv_X i1 (by simp)))
    exact ⟨h10_ev _ (h10_not _ (hv_sub _ _ (hv_mul _ _ (hv_C _) hv_Np) (hv_mul _ _ (hv_C _) hv_Dp))),
           h10_ev _ (h10_not _ (hv_add _ _ (hv_mul _ _ (hv_neg _ (hv_C _)) hv_Np) (hv_mul _ _ (hv_C _) hv_Dp)))⟩
  have hd10_y0 : pderivFrac 10 y0_ev = 0 := by
    have h := hd10_Y 5 6 8 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [y0_ev, pderivFrac_div, h.1, h.2, zero_mul, mul_zero, sub_self, zero_div]
  have hd10_y1 : pderivFrac 10 y1_ev = 0 := by
    have h := hd10_Y 5 7 9 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [y1_ev, pderivFrac_div, h.1, h.2, zero_mul, mul_zero, sub_self, zero_div]
  have hd10 := congrArg (pderivFrac 10) h46_ev
  have h10_10 : pderivFrac 10 (X11 10) = 1 := by
    rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]
  have hpd10_K11 : ∀ c : K, pderivFrac 10 (K11 c) = 0 := fun c ↦ pderivFrac_C 10 c
  simp only [Nk, Dk, pderivFrac_mul, pderivFrac_add, pderivFrac_sub, pderivFrac_neg, hpd10_K11,
    hd10_mob _ 1 (by decide), hd10_mob _ 2 (by decide), hd10_mob _ 3 (by decide),
    hd10_X 5 (by decide), hd10_X 6 (by decide), hd10_X 7 (by decide), hd10_X 8 (by decide),
    hd10_y0, hd10_y1, h10_10,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_neg, mul_one] at hd10
  have hfac :
      (K11 m.2.2.2 * (mobRat h0 (X11 3) - mobRat (ginv h7) (X11 2)) -
        K11 m.2.1 * (y0_ev - mobRat (ginv h7) (X11 1))) *
      Dk (mobRat h0 (X11 1) - mobRat (ginv h7) (X11 1)) (y0_ev - y1_ev) = 0 := by
    simp only [Dk]; linear_combination hd10
  -- Note `y0_ev` depends strictly on `X 8` (`pderivFrac 8 y0_ev ≠ 0`), while `y1_ev` is FREE of `X 8`!
  have hy0_eq_orig : y0_ev = solCoord P 11 := by
    rw [hsol_y.1, hY_eq 5 6 8 1 2 3 (hD_base_ne 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]
    have h4_out : ∀ R : MvPolynomial (Fin 11) K, R.vars ⊆ {0, 1, 2, 3, 5, 6, 8} → ev34 R = R := by
      intro R hR; conv_rhs => rw [← aeval_X_left_apply R]
      refine aeval_congr_vars fun s hs ↦ ?_
      have hs4 : s ≠ 4 := fun h4 ↦ by subst h4; have := hR hs; simp at this
      simp [hs4]
    let S0 : Finset (Fin 11) := {0, 1, 2, 3, 5, 6, 8}
    have hv_C : ∀ k : K, (C k : MvPolynomial (Fin 11) K).vars ⊆ S0 := fun k ↦ by simp
    have hv_add : ∀ P Q : MvPolynomial (Fin 11) K, P.vars ⊆ S0 → Q.vars ⊆ S0 → (P + Q).vars ⊆ S0 := by
      classical intro P Q hP hQ; exact (vars_add_subset P Q).trans (union_subset hP hQ)
    have hv_sub : ∀ P Q : MvPolynomial (Fin 11) K, P.vars ⊆ S0 → Q.vars ⊆ S0 → (P - Q).vars ⊆ S0 := by
      classical intro P Q hP hQ; exact (vars_sub_subset (p := P) (q := Q)).trans (union_subset hP hQ)
    have hv_mul : ∀ P Q : MvPolynomial (Fin 11) K, P.vars ⊆ S0 → Q.vars ⊆ S0 → (P * Q).vars ⊆ S0 := by
      classical intro P Q hP hQ; exact (vars_mul P Q).trans (union_subset hP hQ)
    have hv_neg : ∀ P : MvPolynomial (Fin 11) K, P.vars ⊆ S0 → (-P).vars ⊆ S0 := fun P hP ↦ by simpa [vars_neg] using hP
    have hv_X : ∀ s : Fin 11, s ∈ S0 → (X s : MvPolynomial (Fin 11) K).vars ⊆ S0 := fun s hs ↦ by
      rw [vars_X]; exact Finset.singleton_subset_iff.mpr hs
    have hv_h0p : (h0p 0).vars ⊆ S0 := hv_add _ _ (hv_mul _ _ (hv_C _) (hv_X 0 (by decide))) (hv_C _)
    have hv_h0q : (h0q 0).vars ⊆ S0 := hv_add _ _ (hv_mul _ _ (hv_C _) (hv_X 0 (by decide))) (hv_C _)
    have hv_Up : (Up 8).vars ⊆ S0 := hv_sub _ _ hv_h0p (hv_mul _ _ hv_h0q (hv_X 8 (by decide)))
    have hv_Dp : (Dp 5 6 8).vars ⊆ S0 :=
      hv_add _ _ (hv_mul _ _ (hv_neg _ (hv_C _)) hv_Up)
        (hv_mul _ _ (hv_C _) (hv_mul _ _ hv_h0q (hv_sub _ _ (hv_X 5 (by decide)) (hv_X 6 (by decide)))))
    have hv_Np : (Np 5 6 8 1 2 3).vars ⊆ S0 :=
      hv_add _ _ (hv_mul _ _ (hv_sub _ _ (hv_mul _ _ (hv_C _) hv_Up)
          (hv_mul _ _ (hv_C _) (hv_mul _ _ hv_h0q (hv_sub _ _ (hv_X 5 (by decide)) (hv_X 6 (by decide))))))
          (hv_sub _ _ (hv_X 2 (by decide)) (hv_X 3 (by decide))))
        (hv_mul _ _ hv_Dp (hv_X 1 (by decide)))
    have hYp_sub : (Yp 5 6 8 1 2 3).vars ⊆ S0 :=
      hv_sub _ _ (hv_mul _ _ (hv_C _) hv_Np) (hv_mul _ _ (hv_C _) hv_Dp)
    have hYq_sub : (Yq 5 6 8 1 2 3).vars ⊆ S0 :=
      hv_add _ _ (hv_mul _ _ (hv_neg _ (hv_C _)) hv_Np) (hv_mul _ _ (hv_C _) hv_Dp)
    simp only [y0_ev, h4_out _ hYp_sub, h4_out _ hYq_sub]
  have hd8_y0_ne : pderivFrac 8 y0_ev ≠ 0 := by
    intro h0_8
    -- Since `mobRat h7 y0_ev = Nk U0 V0 (X11 1) (X11 2) (X11 3) / Dk U0 V0`, differentiating wrt `8` gives `gdet m * (X2 - X3) * (X5 - X6) = 0`!
    have heq0 : Dk U0 V0 * mobRat h7 y0_ev = Nk U0 V0 (X11 1) (X11 2) (X11 3) := by
      rw [hy0_eq_orig]; exact hcube_DN 0
    have hd8_h7 : pderivFrac 8 (mobRat h7 y0_ev) = 0 := by
      simp only [mobRat, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C, h0_8,
        zero_mul, mul_zero, add_zero, sub_self, zero_div]
    have hd8_X : ∀ i : Fin 11, i ≠ 8 → pderivFrac 8 (X11 i) = 0 := fun i hi ↦ by
      rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hi, toRat_zero]
    have hd8_8 : pderivFrac 8 (X11 8) = 1 := by
      rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]
    have hd8_K11 : ∀ c : K, pderivFrac 8 (K11 c) = 0 := fun c ↦ pderivFrac_C 8 c
    have hd8_h0 : pderivFrac 8 (mobRat h0 (X11 0)) = 0 := by
      simp only [mobRat, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hd8_X 0 (by decide),
        zero_mul, mul_zero, add_zero, sub_self, zero_div]
    have hd := congrArg (pderivFrac 8) heq0
    simp only [Dk, Nk, U0, V0, pderivFrac_mul, pderivFrac_add, pderivFrac_sub, pderivFrac_neg, hd8_K11,
      hd8_h7, hd8_h0, hd8_8, hd8_X 1 (by decide), hd8_X 2 (by decide), hd8_X 3 (by decide),
      hd8_X 5 (by decide), hd8_X 6 (by decide),
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_neg, mul_one] at hd
    -- `K11 m.2.2.1 * mobRat h7 y0_ev = -K11 m.2.2.2 * (X11 2 - X11 3) + K11 m.2.2.1 * X11 1`!
    -- Eliminate `mobRat h7 y0_ev` between `hd` and `heq0`: `gdet m * (X11 5 - X11 6) * (X11 2 - X11 3) = 0`!
    have hkill : (K11 m.1 * K11 m.2.2.2 - K11 m.2.1 * K11 m.2.2.1) *
        (X11 5 - X11 6) * (X11 2 - X11 3) = 0 := by
      simp only [Dk, Nk, U0, V0] at heq0
      linear_combination -K11 m.2.2.1 * heq0 + (-K11 m.2.2.1 * (mobRat h0 (X11 0) - X11 8) + K11 m.1 * (X11 5 - X11 6)) * hd
    have hdetm : K11 m.1 * K11 m.2.2.2 - K11 m.2.1 * K11 m.2.2.1 ≠ 0 := by
      rw [← map_mul, ← map_mul, ← map_sub]; exact hK11_ne _ hm
    exact hX_ne_X (by decide : (2 : Fin 11) ≠ 3)
      ((mul_eq_zero.mp hkill).resolve_left (mul_ne_zero hdetm (hX_ne_X (by decide : (5 : Fin 11) ≠ 6))))
  have hd8_y1 : pderivFrac 8 y1_ev = 0 := by
    have h8_out : ∀ R : MvPolynomial (Fin 11) K, (8 : Fin 11) ∉ R.vars → pderivFrac 8 (toRat R) = 0 := fun R hR ↦ by
      rw [pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars hR, toRat_zero]
    have hsub : ∀ R : MvPolynomial (Fin 11) K, R.vars ⊆ {0, 1, 2, 4, 5, 7, 9} → (8 : Fin 11) ∉ (ev34 R).vars := by
      intro R hR hm; obtain ⟨s, hs, hvs⟩ := mem_vars_aeval hm
      have hs' := hR hs
      by_cases hs4 : s = 4
      · subst hs4; simp [] at hvs
      · simp only [Function.update_of_ne hs4, vars_X, mem_singleton] at hvs; subst hvs; simp at hs'
    let S1 : Finset (Fin 11) := {0, 1, 2, 4, 5, 7, 9}
    have hv_C : ∀ k : K, (C k : MvPolynomial (Fin 11) K).vars ⊆ S1 := fun k ↦ by simp
    have hv_add : ∀ P Q : MvPolynomial (Fin 11) K, P.vars ⊆ S1 → Q.vars ⊆ S1 → (P + Q).vars ⊆ S1 := by
      classical intro P Q hP hQ; exact (vars_add_subset P Q).trans (union_subset hP hQ)
    have hv_sub : ∀ P Q : MvPolynomial (Fin 11) K, P.vars ⊆ S1 → Q.vars ⊆ S1 → (P - Q).vars ⊆ S1 := by
      classical intro P Q hP hQ; exact (vars_sub_subset (p := P) (q := Q)).trans (union_subset hP hQ)
    have hv_mul : ∀ P Q : MvPolynomial (Fin 11) K, P.vars ⊆ S1 → Q.vars ⊆ S1 → (P * Q).vars ⊆ S1 := by
      classical intro P Q hP hQ; exact (vars_mul P Q).trans (union_subset hP hQ)
    have hv_neg : ∀ P : MvPolynomial (Fin 11) K, P.vars ⊆ S1 → (-P).vars ⊆ S1 := fun P hP ↦ by simpa [vars_neg] using hP
    have hv_X : ∀ s : Fin 11, s ∈ S1 → (X s : MvPolynomial (Fin 11) K).vars ⊆ S1 := fun s hs ↦ by
      rw [vars_X]; exact Finset.singleton_subset_iff.mpr hs
    have hv_h0p : (h0p 0).vars ⊆ S1 := hv_add _ _ (hv_mul _ _ (hv_C _) (hv_X 0 (by decide))) (hv_C _)
    have hv_h0q : (h0q 0).vars ⊆ S1 := hv_add _ _ (hv_mul _ _ (hv_C _) (hv_X 0 (by decide))) (hv_C _)
    have hv_Up : (Up 9).vars ⊆ S1 := hv_sub _ _ hv_h0p (hv_mul _ _ hv_h0q (hv_X 9 (by decide)))
    have hv_Dp : (Dp 5 7 9).vars ⊆ S1 :=
      hv_add _ _ (hv_mul _ _ (hv_neg _ (hv_C _)) hv_Up)
        (hv_mul _ _ (hv_C _) (hv_mul _ _ hv_h0q (hv_sub _ _ (hv_X 5 (by decide)) (hv_X 7 (by decide)))))
    have hv_Np : (Np 5 7 9 1 2 4).vars ⊆ S1 :=
      hv_add _ _ (hv_mul _ _ (hv_sub _ _ (hv_mul _ _ (hv_C _) hv_Up)
          (hv_mul _ _ (hv_C _) (hv_mul _ _ hv_h0q (hv_sub _ _ (hv_X 5 (by decide)) (hv_X 7 (by decide))))))
          (hv_sub _ _ (hv_X 2 (by decide)) (hv_X 4 (by decide))))
        (hv_mul _ _ hv_Dp (hv_X 1 (by decide)))
    have hYp_sub : (Yp 5 7 9 1 2 4).vars ⊆ S1 :=
      hv_sub _ _ (hv_mul _ _ (hv_C _) hv_Np) (hv_mul _ _ (hv_C _) hv_Dp)
    have hYq_sub : (Yq 5 7 9 1 2 4).vars ⊆ S1 :=
      hv_add _ _ (hv_mul _ _ (hv_neg _ (hv_C _)) hv_Np) (hv_mul _ _ (hv_C _) hv_Dp)
    simp only [y1_ev, pderivFrac_div, h8_out _ (hsub _ hYp_sub), h8_out _ (hsub _ hYq_sub),
      zero_mul, mul_zero, sub_self, zero_div]
  have hd8_mob : ∀ (g : K × K × K × K) (i : Fin 11), i ≠ 8 → pderivFrac 8 (mobRat g (X11 i)) = 0 := fun g i hi ↦ by
    simp only [mobRat, X11, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
      pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hi, toRat_zero,
      zero_mul, mul_zero, add_zero, sub_self, zero_div]
  have hmob_d_ne : ∀ (g : K × K × K × K) (i : Fin 11), gdet g ≠ 0 → pderivFrac i (mobRat g (X11 i)) ≠ 0 := by
    intro g i hg h0
    have hden := mobRat_den_ne_zero hg (hX_nc i)
    simp only [mobRat, X11, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
      pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, zero_mul, zero_add, add_zero, mul_one] at h0
    have hnum := (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 2 hden)
    have hdet : K11 g.1 * K11 g.2.2.2 - K11 g.2.1 * K11 g.2.2.1 = 0 := by linear_combination hnum
    rw [← map_mul, ← map_mul, ← map_sub] at hdet
    exact hg (hK11_inj (hdet.trans (map_zero K11).symm))
  -- Split `hfac` into Factor 1 = 0 OR Factor 2 = 0:
  rcases mul_eq_zero.mp hfac with hf1 | hf2
  · -- Factor 1: `δ*(h0(x3) - h7⁻¹(x2)) - β*(y0_ev - h7⁻¹(x1)) = 0`!
    -- Differentiate wrt `8`: `-β * pderivFrac 8 y0_ev = 0` ⇒ `β = 0` ⇒ `δ ≠ 0` ⇒ `h0(x3) = h7⁻¹(x2)`!
    have h8 := congrArg (pderivFrac 8) hf1
    simp only [pderivFrac_sub, pderivFrac_mul, K11, pderivFrac_C, pderivFrac_zero,
      hd8_mob _ 3 (by decide), hd8_mob _ 2 (by decide), hd8_mob _ 1 (by decide),
      sub_self, sub_zero, zero_mul, mul_zero, zero_add, add_zero, zero_sub, neg_eq_zero] at h8
    have hm2 : m.2.1 = 0 := hK11_inj (((mul_eq_zero.mp h8).resolve_right hd8_y0_ne).trans (map_zero K11).symm)
    have hm4 : m.2.2.2 ≠ 0 := fun h4 ↦ hm (by simp [gdet, hm2, h4])
    rw [hm2, map_zero, zero_mul, sub_zero] at hf1
    have h32 : mobRat h0 (X11 3) - mobRat (ginv h7) (X11 2) = 0 := (mul_eq_zero.mp hf1).resolve_left (hK11_ne _ hm4)
    have h3 := congrArg (pderivFrac 3) h32
    have hd3_2 : pderivFrac 3 (mobRat (ginv h7) (X11 2)) = 0 := by
      simp only [mobRat, X11, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide : (2 : Fin 11) ≠ 3), toRat_zero,
        zero_mul, mul_zero, add_zero, sub_self, zero_div]
    rw [pderivFrac_sub, pderivFrac_zero, hd3_2, sub_zero] at h3
    exact hmob_d_ne h0 3 hh0 h3
  · -- Factor 2: `D4_ev = -γ*(h0(x1) - h7⁻¹(x1)) + α*(y0_ev - y1_ev) = 0`!
    -- Differentiate wrt `8`: `α * pderivFrac 8 y0_ev = 0` ⇒ `α = 0` ⇒ `β ≠ 0, γ ≠ 0`, and `h0(x1) = h7⁻¹(x1)`!
    -- Plug `D4_ev = 0` into `h46_ev`: `N4_ev * D6_ev = 0`, contradicting `N4_ev ≠ 0` and `D6_ev ≠ 0`!
    have h8 := congrArg (pderivFrac 8) hf2
    simp only [Dk, pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_neg, K11, pderivFrac_C, pderivFrac_zero,
      hd8_mob _ 1 (by decide), hd8_y1, sub_self, sub_zero, neg_zero, zero_mul, mul_zero, zero_add, add_zero] at h8
    have hm1 : m.1 = 0 := hK11_inj (((mul_eq_zero.mp h8).resolve_right hd8_y0_ne).trans (map_zero K11).symm)
    have hm2 : m.2.1 ≠ 0 := fun h2 ↦ hm (by simp [gdet, hm1, h2])
    have hm3 : m.2.2.1 ≠ 0 := fun h3 ↦ hm (by simp [gdet, hm1, h3])
    rw [hf2, mul_zero] at h46_ev
    -- From `hf2` with `m.1 = 0`: `h0(x1) = h7⁻¹(x1)`!
    have h11 : mobRat h0 (X11 1) - mobRat (ginv h7) (X11 1) = 0 := by
      simp only [Dk, hm1, map_zero, zero_mul, add_zero] at hf2
      exact (mul_eq_zero.mp hf2).resolve_left (neg_ne_zero.mpr (hK11_ne _ hm3))
    -- Compute `N4_ev` and `D6_ev` with `m.1 = 0` and `h0(x1) = h7⁻¹(x1)`:
    have hN4_ne : Nk (mobRat h0 (X11 1) - mobRat (ginv h7) (X11 1)) (y0_ev - y1_ev) (X11 5) (X11 6) (X11 7) ≠ 0 := by
      simp only [Nk, Dk, h11, hm1, map_zero, mul_zero, zero_sub, zero_mul, add_zero, neg_mul, neg_zero]
      refine neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (hK11_ne _ hm2) ?_) (hX_ne_X (by decide : (6 : Fin 11) ≠ 7)))
      intro hy01
      have h8' := congrArg (pderivFrac 8) hy01
      rw [pderivFrac_sub, pderivFrac_zero, hd8_y1, sub_zero] at h8'
      exact hd8_y0_ne h8'
    have hD6_ne : Dk (mobRat h0 (X11 3) - mobRat (ginv h7) (X11 2)) (y0_ev - mobRat (ginv h7) (X11 1)) ≠ 0 := by
      simp only [Dk, hm1, map_zero, zero_mul, add_zero]
      refine mul_ne_zero (neg_ne_zero.mpr (hK11_ne _ hm3)) ?_
      intro h32
      have h3 := congrArg (pderivFrac 3) h32
      have hd3_2 : pderivFrac 3 (mobRat (ginv h7) (X11 2)) = 0 := by
        simp only [mobRat, X11, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
          pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide : (2 : Fin 11) ≠ 3), toRat_zero,
          zero_mul, mul_zero, add_zero, sub_self, zero_div]
      rw [pderivFrac_sub, pderivFrac_zero, hd3_2, sub_zero] at h3
      exact hmob_d_ne h0 3 hh0 h3
    exact mul_ne_zero hN4_ne hD6_ne h46_ev

theorem mobRat_comp_eq {n : ℕ} {a b : K × K × K × K} {w : RatF (Fin n) K}
    (hdb : algebraMap K (RatF (Fin n) K) b.2.2.1 * w + algebraMap K (RatF (Fin n) K) b.2.2.2 ≠ 0)
    (hda : algebraMap K (RatF (Fin n) K) a.2.2.1 * mobRat b w + algebraMap K (RatF (Fin n) K) a.2.2.2 ≠ 0) :
    mobRat a (mobRat b w) = mobRat (gmul a b) w := by
  have hmul : ((algebraMap K (RatF (Fin n) K) b.1 * w + algebraMap K (RatF (Fin n) K) b.2.1) /
      (algebraMap K (RatF (Fin n) K) b.2.2.1 * w + algebraMap K (RatF (Fin n) K) b.2.2.2)) *
      (algebraMap K (RatF (Fin n) K) b.2.2.1 * w + algebraMap K (RatF (Fin n) K) b.2.2.2) =
      algebraMap K (RatF (Fin n) K) b.1 * w + algebraMap K (RatF (Fin n) K) b.2.1 :=
    div_mul_cancel₀ _ hdb
  have hdab : algebraMap K (RatF (Fin n) K) (gmul a b).2.2.1 * w +
      algebraMap K (RatF (Fin n) K) (gmul a b).2.2.2 ≠ 0 := by
    simp only [gmul, map_add, map_mul]
    simp only [mobRat] at hda
    intro h0; apply hda; apply mul_right_cancel₀ hdb
    linear_combination h0 + algebraMap K (RatF (Fin n) K) a.2.2.1 * hmul
  simp only [mobRat] at hda ⊢
  rw [div_eq_div_iff hda hdab]
  apply mul_right_cancel₀ hdb
  simp only [gmul, map_add, map_mul]
  linear_combination
    (algebraMap K (RatF (Fin n) K) a.1 * ((algebraMap K (RatF (Fin n) K) a.2.2.1 * algebraMap K (RatF (Fin n) K) b.1 +
      algebraMap K (RatF (Fin n) K) a.2.2.2 * algebraMap K (RatF (Fin n) K) b.2.2.1) * w +
      (algebraMap K (RatF (Fin n) K) a.2.2.1 * algebraMap K (RatF (Fin n) K) b.2.1 +
      algebraMap K (RatF (Fin n) K) a.2.2.2 * algebraMap K (RatF (Fin n) K) b.2.2.2)) -
     algebraMap K (RatF (Fin n) K) a.2.2.1 * ((algebraMap K (RatF (Fin n) K) a.1 * algebraMap K (RatF (Fin n) K) b.1 +
      algebraMap K (RatF (Fin n) K) a.2.1 * algebraMap K (RatF (Fin n) K) b.2.2.1) * w +
      (algebraMap K (RatF (Fin n) K) a.1 * algebraMap K (RatF (Fin n) K) b.2.1 +
      algebraMap K (RatF (Fin n) K) a.2.1 * algebraMap K (RatF (Fin n) K) b.2.2.2))) * hmul

theorem false_of_P6_P1_mob_gl2 [IsAlgClosed K] [CharZero K] {P' : MvPolynomial (Fin 8) K}
    (d' : ParityPencilData P') (hirr' : Irreducible P') (hMA' : PolyMA P')
    (hvars' : P'.vars = Finset.univ) (hGA' : GenericAgree (evalP P'))
    (g_e h0_m g_o h7_m : K × K × K × K)
    (hge_det : gdet g_e ≠ 0) (hh0_det : gdet h0_m ≠ 0)
    (hgo_det : gdet g_o ≠ 0) (hh7_det : gdet h7_m ≠ 0)
    (hPhi'_mob : d'.Phi = mobRat g_e ((mobRat h0_m (toRat (X 0)) - toRat (X 6)) / (toRat (X 4) - toRat (X 5))))
    (hPsi'_mob : d'.Psi = mobRat (-g_o.1, g_o.2.1, -g_o.2.2.1, g_o.2.2.2)
      ((mobRat h7_m (toRat (X 7)) - toRat (X 1)) / (toRat (X 2) - toRat (X 3)))) : False := by
  have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun c ↦
    (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) c).symm
  let gei := ginv g_e
  have hgei_det : gdet gei ≠ 0 := gdet_ginv_ne_zero hge_det
  let P'' := C (gdet gei) * P'
  let d'' := d'.gl2Change gei
  have hirr'' : Irreducible P'' :=
    (associated_unit_mul_left P' (C (gdet gei)) (IsUnit.map C hgei_det.isUnit)).symm.irreducible hirr'
  have hMA'' : PolyMA P'' := fun v ↦ (degreeOf_C_mul_le _ _ _).trans (hMA' v)
  have hvars'' : P''.vars = Finset.univ := by rw [vars_C_mul_eq hgei_det, hvars']
  have hGA'' : GenericAgree (evalP P'') := by
    have hev : evalP P'' = fun f ↦ gdet gei * evalP P' f := by
      funext f; simp [P'', evalP, map_mul]
    rw [hev]; exact (Symmetry.genericAgree_smul_iff hgei_det (evalP P')).mpr hGA'
  let go' : K × K × K × K := (-g_o.1, g_o.2.1, -g_o.2.2.1, g_o.2.2.2)
  have hgo'_det : gdet go' ≠ 0 := by
    simp only [go', gdet]; have : -g_o.1 * g_o.2.2.2 - g_o.2.1 * -g_o.2.2.1 = -gdet g_o := by simp [gdet]; ring
    rw [this]; exact neg_ne_zero.mpr hgo_det
  let m_final : K × K × K × K := gmul gei go'
  have hm_final : gdet m_final ≠ 0 := by rw [gdet_gmul]; exact mul_ne_zero hgei_det hgo'_det
  have hmob_gl2 : ∀ (u : RatF (Fin 8) K) (p q : MvPolynomial (Fin 8) K),
      q ≠ 0 → toRat p / toRat q = u →
      (algebraMap K _ gei.2.2.1 * u + algebraMap K _ gei.2.2.2 ≠ 0) →
      toRat (C gei.1 * p + C gei.2.1 * q) / toRat (C gei.2.2.1 * p + C gei.2.2.2 * q) = mobRat gei u := by
    intro u p q hq0 hpq hden_u
    simp only [mobRat, toRat_add, toRat_mul, htoC]
    have hqr := toRat_ne_zero_iff.mpr hq0
    have hp : toRat p = u * toRat q := (div_eq_iff hqr).mp hpq
    rw [hp]; field_simp [hqr, hden_u]
  have hPhi''_eq : d''.Phi = (mobRat h0_m (toRat (X 0)) - toRat (X 6)) / (toRat (X 4) - toRat (X 5)) := by
    have hden_ge : algebraMap K (RatF (Fin 8) K) g_e.2.2.1 * ((mobRat h0_m (toRat (X 0)) - toRat (X 6)) / (toRat (X 4) - toRat (X 5))) +
        algebraMap K (RatF (Fin 8) K) g_e.2.2.2 ≠ 0 := mobRat_den_ne_zero (n := 8) hge_det fun c hc ↦ by
      have h6 := congrArg (pderivFrac (6 : Fin 8)) hc
      rw [pderivFrac_C, pderivFrac_div, pderivFrac_sub] at h6
      have h60 : pderivFrac (6 : Fin 8) (mobRat h0_m (toRat (X (0 : Fin 8) : MvPolynomial (Fin 8) K))) = 0 := by
        simp only [mobRat, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
          pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide : (0 : Fin 8) ≠ 6), toRat_zero,
          zero_mul, mul_zero, add_zero, sub_self, zero_div]
      have h645 : pderivFrac (6 : Fin 8) (toRat (X (4 : Fin 8) : MvPolynomial (Fin 8) K) - toRat (X 5)) = 0 := by
        simp only [pderivFrac_sub, pderivFrac_toRat, pderiv_X,
          Pi.single_eq_of_ne (by decide : (4 : Fin 8) ≠ 6), Pi.single_eq_of_ne (by decide : (5 : Fin 8) ≠ 6),
          toRat_zero, sub_self]
      have h45_ne : toRat (X (4 : Fin 8) : MvPolynomial (Fin 8) K) - toRat (X 5) ≠ 0 := fun h0 ↦ by
        have hp : (X 4 : MvPolynomial (Fin 8) K) = X 5 := toRat_injective (sub_eq_zero.mp h0)
        have e := congrArg (MvPolynomial.eval (Function.update (fun _ : Fin 8 ↦ (0 : K)) 4 1)) hp; simp at e
      simp only [h60, h645, pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one,
        zero_sub, mul_zero, sub_zero, neg_one_mul, div_eq_zero_iff, neg_eq_zero] at h6
      exact h45_ne (h6.resolve_right (pow_ne_zero 2 h45_ne))
    have hden_gei : algebraMap K _ gei.2.2.1 * d'.Phi + algebraMap K _ gei.2.2.2 ≠ 0 := mobRat_den_ne_zero hgei_det fun c hc ↦ by
      have h0 := congrArg (pderivFrac 0) hc; rw [pderivFrac_C] at h0
      exact d'.pderivFrac_Phi_ne_zero hirr' hvars' (by decide) h0
    simp only [d'', ParityPencilData.Phi, ParityPencilData.gl2Change]
    rw [hmob_gl2 d'.Phi d'.A d'.B (d'.B_ne_zero hirr' hvars') rfl hden_gei, hPhi'_mob]
    exact mobRat_inv_cancel hge_det hden_ge
  have hPsi''_eq : d''.Psi = mobRat m_final ((mobRat h7_m (toRat (X 7)) - toRat (X 1)) / (toRat (X 2) - toRat (X 3))) := by
    have hden_gei : algebraMap K _ gei.2.2.1 * d'.Psi + algebraMap K _ gei.2.2.2 ≠ 0 := mobRat_den_ne_zero hgei_det fun c hc ↦ by
      have h7 := congrArg (pderivFrac 7) hc; rw [pderivFrac_C] at h7
      exact d'.pderivFrac_Psi_ne_zero hirr' hvars' (by decide) h7
    simp only [d'', ParityPencilData.Psi, ParityPencilData.gl2Change]
    rw [add_comm (C gei.2.1 * d'.C_p), add_comm (C gei.2.2.2 * d'.C_p)]
    rw [hmob_gl2 d'.Psi d'.D d'.C_p (d'.C_ne_zero hirr' hvars') rfl hden_gei, hPsi'_mob]
    have hden_go : algebraMap K (RatF (Fin 8) K) go'.2.2.1 *
        ((mobRat h7_m (toRat (X 7)) - toRat (X 1)) / (toRat (X 2) - toRat (X 3))) +
        algebraMap K (RatF (Fin 8) K) go'.2.2.2 ≠ 0 := mobRat_den_ne_zero (n := 8) hgo'_det fun c hc ↦ by
      have h1 := congrArg (pderivFrac (1 : Fin 8)) hc; rw [pderivFrac_C] at h1
      have h17 : pderivFrac (1 : Fin 8) (mobRat h7_m (toRat (X (7 : Fin 8) : MvPolynomial (Fin 8) K))) = 0 := by
        simp only [mobRat, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
          pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide : (7 : Fin 8) ≠ 1), toRat_zero,
          zero_mul, mul_zero, add_zero, sub_self, zero_div]
      have h123 : pderivFrac (1 : Fin 8) (toRat (X (2 : Fin 8) : MvPolynomial (Fin 8) K) - toRat (X 3)) = 0 := by
        simp only [pderivFrac_sub, pderivFrac_toRat, pderiv_X,
          Pi.single_eq_of_ne (by decide : (2 : Fin 8) ≠ 1), Pi.single_eq_of_ne (by decide : (3 : Fin 8) ≠ 1),
          toRat_zero, sub_self]
      have h23_ne : toRat (X (2 : Fin 8) : MvPolynomial (Fin 8) K) - toRat (X 3) ≠ 0 := fun h0 ↦ by
        have hp : (X 2 : MvPolynomial (Fin 8) K) = X 3 := toRat_injective (sub_eq_zero.mp h0)
        have e := congrArg (MvPolynomial.eval (Function.update (fun _ : Fin 8 ↦ (0 : K)) 2 1)) hp; simp at e
      simp only [pderivFrac_div, pderivFrac_sub, h17, h123, pderivFrac_toRat, pderiv_X, Pi.single_eq_same,
        toRat_one, zero_sub, mul_zero, sub_zero, neg_one_mul, div_eq_zero_iff, neg_eq_zero] at h1
      exact h23_ne (h1.resolve_right (pow_ne_zero 2 h23_ne))
    have hden_gei' : algebraMap K _ gei.2.2.1 * mobRat go'
        ((mobRat h7_m (toRat (X (7 : Fin 8))) - toRat (X 1)) / (toRat (X 2) - toRat (X 3))) +
        algebraMap K _ gei.2.2.2 ≠ 0 := by
      dsimp only [go']; rw [← hPsi'_mob]; exact hden_gei
    exact mobRat_comp_eq hden_go hden_gei'
  exact not_ga_of_P6_P1_mob d'' hirr'' hMA'' hvars'' hGA'' h0_m h7_m m_final hh0_det hh7_det hm_final hPhi''_eq hPsi''_eq


end ParityRank2Case2Proof

end

end IntegrableSystems.CubeType.O2Direct
