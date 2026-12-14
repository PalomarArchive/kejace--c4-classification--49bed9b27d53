module

public import IntegrableSystems.Classification.CubeTypeCertificates
public import IntegrableSystems.Classification.CubeTypeN2Cover
public import IntegrableSystems.Classification.CubeTypeO2Thm5Segre
public import IntegrableSystems.Classification.CubeTypeO2LevelIdeal
public import IntegrableSystems.Classification.CubeTypeO2ConjS2Defs

/-!
# conjS infrastructure: cross polynomials of a generically agreeing rule, and the solved value

Tickets O2F-26 and O2F-28 of `docs/formalization/o2-conjS-tickets.md` (§3).

* `crossPoly_eq_zero_of_genericAgree` (O2F-26): for a multi-affine `R` with `GenericAgree (evalP R)`,
  *all* the cross polynomials `crossPoly (evalP R) i j` vanish identically (the generic-agreement
  criterion only gives `crossPoly _ 0 j = 0`), and hence so does every specialisation
  `aeval D (crossPoly …)` into a `K`-algebra (`aeval_crossPoly_eq_zero`). `aeval_homogV` is the
  "family restriction" for the table homogenisation `homogV`.
* `solvedDep_of_irreducible` (O2F-28; Lemma 23.1 item 3): for an irreducible multi-affine `P` with
  full support, the solved value `-(P - X₇ ∂₇P) / ∂₇P` genuinely depends on every slot `s ≠ 7`.
  `SolvedDep` is the definition of O2F-35 (`O2ConjS2.SolvedDep`).

Not claimed: any statement about `ConjS1`, `ConjS2`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjSInfra

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ConjS2 (SolvedDep)

noncomputable section

variable {K : Type*} [Field K]

/-! ## O2F-26 -/

theorem crossPoly_eq_zero_of_genericAgree [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hG : GenericAgree (evalP R)) (i j : Fin 4) : crossPoly (evalP R) i j = 0 := by
  obtain ⟨hreg, h1, h2, h3⟩ := (genericAgree_iff (multiAffine_evalP hR)).mp hG
  have hA0 : upperA (evalP R) 0 ≠ 0 := by
    intro h
    apply hreg
    rw [regPoly, Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4)) h, mul_zero]
  have hk : ∀ k : Fin 4, upperB (evalP R) 0 * upperA (evalP R) k =
      upperB (evalP R) k * upperA (evalP R) 0 := by
    intro k
    match k with
    | 0 => rfl
    | 1 => exact sub_eq_zero.mp h1
    | 2 => exact sub_eq_zero.mp h2
    | 3 => exact sub_eq_zero.mp h3
  apply mul_right_cancel₀ hA0
  simp only [crossPoly, sub_mul, zero_mul]
  linear_combination (-(upperA (evalP R) j)) * hk i + (upperA (evalP R) i) * hk j

/-- Specialisation of the vanishing cross polynomials into any `K`-algebra. -/
theorem aeval_crossPoly_eq_zero [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hG : GenericAgree (evalP R)) {B : Type*} [CommRing B] [Algebra K B] (D : Fin 11 → B)
    (i j : Fin 4) : aeval D (crossPoly (evalP R) i j) = 0 := by
  rw [crossPoly_eq_zero_of_genericAgree hR hG i j, map_zero]

/-- The family restriction of the table homogenisation: `aeval` of `homogV` over `K` into a
`K`-algebra `B`. -/
theorem aeval_homogV {B : Type*} [CommRing B] [Algebra K B] (D : Fin 11 → B)
    (V : Finset (Fin 8) → K) (n d : Fin 8 → MvPolynomial (Fin 11) K) :
    aeval D (O2Thm5Segre.homogV V n d) =
      ∑ S : Finset (Fin 8), algebraMap K B (V S) *
        ((∏ j ∈ S, aeval D (n j)) * ∏ j ∈ Sᶜ, (aeval D (d j) - aeval D (n j))) := by
  simp [O2Thm5Segre.homogV, map_sum, map_mul, map_prod, map_sub]

/-! ## O2F-28 -/

/-- A variable of `p` has positive degree. -/
theorem degreeOf_pos_of_mem_vars {σ : Type*} {p : MvPolynomial σ K} {v : σ} (h : v ∈ p.vars) :
    0 < p.degreeOf v := by
  classical
  rw [degreeOf_def]
  exact Multiset.count_pos.mpr (by simpa [MvPolynomial.vars] using h)

/-- Divisibility bounds the degree in each variable. -/
theorem degreeOf_le_of_dvd {σ : Type*} {p q : MvPolynomial σ K} (h : p ∣ q) (hq : q ≠ 0) (v : σ) :
    p.degreeOf v ≤ q.degreeOf v := by
  obtain ⟨c, rfl⟩ := h
  have hp : p ≠ 0 := left_ne_zero_of_mul hq
  have hc : c ≠ 0 := right_ne_zero_of_mul hq
  rw [degreeOf_mul_eq hp hc]
  omega

theorem solvedDep_of_irreducible {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hirr : Irreducible P)
    (hv : P.vars = Finset.univ) {s : Fin 8} (hs : s ≠ 7) : SolvedDep P s := by
  intro h
  have h7 : Aff 7 P := aff_of_degreeOf_le (hP 7)
  have hsP : Aff s P := aff_of_degreeOf_le (hP s)
  have h7s : (7 : Fin 8) ≠ s := fun e ↦ hs e.symm
  obtain ⟨hPe, hA7⟩ := h7.eq
  have hAs : Aff s (pderiv 7 P) := aff_pderiv 7 hsP
  have hBs : Aff s (P - X 7 * pderiv 7 P) := aff_sub hsP (aff_X_mul h7s hAs)
  have hBz : P - X 7 * pderiv 7 P = zs 7 P := by linear_combination hPe
  have hB7 : (7 : Fin 8) ∉ (P - X 7 * pderiv 7 P).vars := by
    rw [hBz]; exact notMem_vars_zs_self 7 P
  have hA1 : s ∉ (pderiv s (pderiv 7 P)).vars := hAs.eq.2
  have hB1 : s ∉ (pderiv s (P - X 7 * pderiv 7 P)).vars := hBs.eq.2
  have hB17 : (7 : Fin 8) ∉ (pderiv s (P - X 7 * pderiv 7 P)).vars := notMem_vars_pderiv s hB7
  generalize hAd : pderiv 7 P = A at *
  generalize hBd : P - X 7 * A = B at *
  have hA0 : A ≠ 0 := by
    rintro rfl
    have : (7 : Fin 8) ∉ P.vars := by
      have hz : P = zs 7 P := by simpa using hPe
      rw [hz]; exact notMem_vars_zs_self 7 P
    exact this (hv ▸ Finset.mem_univ _)
  have hPAB : P = X 7 * A + B := by linear_combination hBd
  set A₁ := pderiv s A with hA₁d
  set B₁ := pderiv s B with hB₁d
  by_cases hA₁0 : A₁ = 0
  · rw [hA₁0, zero_mul] at h
    have hB₁0 : B₁ = 0 := (mul_eq_zero.mp h.symm).resolve_left hA0
    have hPs : pderiv s P = 0 := by
      rw [hPAB, map_add, pderiv_mul, pderiv_X_of_ne h7s]
      rw [← hA₁d, ← hB₁d, hA₁0, hB₁0]; simp
    have hPz : P = zs s P := by
      have := hsP.eq.1
      rwa [hPs, mul_zero, zero_add] at this
    have : s ∉ P.vars := by rw [hPz]; exact notMem_vars_zs_self s P
    exact this (hv ▸ Finset.mem_univ _)
  · have key : P * A₁ = A * (X 7 * A₁ + B₁) := by
      rw [hPAB]; linear_combination h
    have hPrime : Prime P := hirr.prime
    have hdvd : P ∣ A * (X 7 * A₁ + B₁) := ⟨A₁, key.symm⟩
    have hP7 : 0 < P.degreeOf 7 := degreeOf_pos_of_mem_vars (hv ▸ Finset.mem_univ _)
    have hPs' : 0 < P.degreeOf s := degreeOf_pos_of_mem_vars (hv ▸ Finset.mem_univ _)
    rcases hPrime.dvd_or_dvd hdvd with hd | hd
    · have := degreeOf_le_of_dvd hd hA0 7
      rw [degreeOf_eq_zero_of_notMem hA7] at this
      omega
    · have hL0 : X 7 * A₁ + B₁ ≠ 0 := by
        intro hz
        have := (eq_zero_of_add_X_mul (a := B₁) (q := A₁) hB17 (by linear_combination hz)).2
        exact hA₁0 this
      have := degreeOf_le_of_dvd hd hL0 s
      have hsL : s ∉ (X 7 * A₁ + B₁).vars :=
        notMem_vars_add (notMem_vars_X_mul hs hA1) hB1
      rw [degreeOf_eq_zero_of_notMem hsL] at this
      omega

end

end IntegrableSystems.CubeType.O2ConjSInfra
