module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic

/-!
# Pure-pair transport rigidity in degrees 1–4 (§34.2–§34.3)

Notes: `docs/conjectures/o2-rds-astra.md` §§34.2–34.3.

For any characteristic-zero field `L` and any parameter `t : L` (including the special values
`t = 0`, `t = -1`, `t = -1/2`, `t = -2`), define the three linear pair-transport maps
`T2 t, T3 t, T4 t : Fin 6 → MvPolynomial (Fin 6) L` in variables `(a, b, c, p, q, r) = (X 0..X 5)`:
* `d = p - t*a + (1+t)*b`, `e = q - t*a + (1+t)*c`, `h = r - t*b + (1+t)*c`,
* `s = t*d - (1+t)*e + h`,
* `T2 t = (a, d, e, p, q, s)`, `T3 t = (b, d, h, p, r, s)`, `T4 t = (c, e, h, q, r, s)`.

This module proves (`eq_zero_of_pair_transport_rigid`):
if `F : MvPolynomial (Fin 6) L` is squarefree (`∀ i, F.degreeOf i ≤ 1`), homogeneous of degree
`s ≥ 1`, translation-invariant in `(a, b, c)` (`pderiv 0 F + pderiv 1 F + pderiv 2 F = 0`),
vanishes on `(a, b, c, 0, 0, 0)` when `s = 1`, and satisfies
`aeval (T2 t) F = C c2 * F`, `aeval (T3 t) F = C c3 * F`, `aeval (T4 t) F = C c4 * F`
for scalars `c2, c3, c4 : L`, then `F = 0`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualWeightedBetaPairCert

open Function Finset MvPolynomial

noncomputable section

section TransportMaps

variable {L : Type*} [CommRing L]

/-- Linear coordinate `d = p - t*a + (1+t)*b`. -/
def linD (t : L) : MvPolynomial (Fin 6) L :=
  X 3 - C t * X 0 + C (1 + t) * X 1

/-- Linear coordinate `e = q - t*a + (1+t)*c`. -/
def linE (t : L) : MvPolynomial (Fin 6) L :=
  X 4 - C t * X 0 + C (1 + t) * X 2

/-- Linear coordinate `h = r - t*b + (1+t)*c`. -/
def linH (t : L) : MvPolynomial (Fin 6) L :=
  X 5 - C t * X 1 + C (1 + t) * X 2

/-- Linear coordinate `s = t*d - (1+t)*e + h`. -/
def linS (t : L) : MvPolynomial (Fin 6) L :=
  C t * linD t - C (1 + t) * linE t + linH t

/-- Transport map `T2 t = (a, d, e, p, q, s)`. -/
def T2 (t : L) : Fin 6 → MvPolynomial (Fin 6) L :=
  ![X 0, linD t, linE t, X 3, X 4, linS t]

/-- Transport map `T3 t = (b, d, h, p, r, s)`. -/
def T3 (t : L) : Fin 6 → MvPolynomial (Fin 6) L :=
  ![X 1, linD t, linH t, X 3, X 5, linS t]

/-- Transport map `T4 t = (c, e, h, q, r, s)`. -/
def T4 (t : L) : Fin 6 → MvPolynomial (Fin 6) L :=
  ![X 2, linE t, linH t, X 4, X 5, linS t]

end TransportMaps

/-! ## 1. Squarefree translation-invariant normal forms in degrees `s ≥ 1` -/

section NormalForm

variable {L : Type*} [Field L] [CharZero L]

omit [CharZero L] in
private theorem coeff_eq_zero_of_gt_one {F : MvPolynomial (Fin 6) L}
    (hdeg : ∀ i : Fin 6, F.degreeOf i ≤ 1) {m : Fin 6 →₀ ℕ} {i : Fin 6} (hi : 1 < m i) :
    F.coeff m = 0 := by
  by_contra hne
  have hle := MvPolynomial.monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr hne)
  have := hdeg i
  omega

/-- Every monomial in the support of a squarefree polynomial killed by `∂_0 + ∂_1 + ∂_2` has
left-layer degree `m 0 + m 1 + m 2 ≤ 1`. -/
theorem left_deg_le_one_of_mem_support {F : MvPolynomial (Fin 6) L}
    (hdeg : ∀ i : Fin 6, F.degreeOf i ≤ 1)
    (hpd : pderiv 0 F + pderiv 1 F + pderiv 2 F = 0)
    {m : Fin 6 →₀ ℕ} (hm : m ∈ F.support) :
    m 0 + m 1 + m 2 ≤ 1 := by
  have hm_le : ∀ i : Fin 6, m i ≤ 1 := fun i ↦
    le_trans (MvPolynomial.monomial_le_degreeOf i hm) (hdeg i)
  have hne : F.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hpd_coeff : ∀ n : Fin 6 →₀ ℕ,
      F.coeff (n + Finsupp.single 0 1) * ((n 0 : L) + 1) +
        F.coeff (n + Finsupp.single 1 1) * ((n 1 : L) + 1) +
        F.coeff (n + Finsupp.single 2 1) * ((n 2 : L) + 1) = 0 := fun n ↦ by
    have h0 := congrArg (fun P : MvPolynomial (Fin 6) L ↦ P.coeff n) hpd
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.add_apply,
      Finsupp.zero_apply, MvPolynomial.coeff_pderiv] at h0
    simpa using h0
  by_contra hgt
  have hge : m 0 + m 1 + m 2 ≥ 2 := by omega
  have h012 : (m 0 = 1 ∧ m 1 = 1 ∧ m 2 = 1) ∨
      (m 0 = 1 ∧ m 1 = 1 ∧ m 2 = 0) ∨
      (m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 1) ∨
      (m 0 = 0 ∧ m 1 = 1 ∧ m 2 = 1) := by
    have := hm_le 0; have := hm_le 1; have := hm_le 2; omega
  let r : Fin 6 →₀ ℕ := m.filter (fun i ↦ i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2)
  have hr0 : r 0 = 0 := by simp [r]
  have hr1 : r 1 = 0 := by simp [r]
  have hr2 : r 2 = 0 := by simp [r]
  rcases h012 with ⟨h0, h1, h2⟩ | hpair
  · let n : Fin 6 →₀ ℕ := r + Finsupp.single 1 1 + Finsupp.single 2 1
    have hn0 : n + Finsupp.single 0 1 = m := by
      ext i; fin_cases i <;> simp [n, r, h0, h1, h2]
    have hn1 : F.coeff (n + Finsupp.single 1 1) = 0 :=
      coeff_eq_zero_of_gt_one hdeg (i := 1) (by simp [n, hr1])
    have hn2 : F.coeff (n + Finsupp.single 2 1) = 0 :=
      coeff_eq_zero_of_gt_one hdeg (i := 2) (by simp [n, hr2])
    have hEq := hpd_coeff n
    rw [hn0, hn1, hn2] at hEq
    have hn0val : n 0 = 0 := by simp [n, hr0]
    rw [hn0val] at hEq
    simp only [Nat.cast_zero, zero_add, mul_one, zero_mul, add_zero] at hEq
    exact hne hEq
  · let m01 : Fin 6 →₀ ℕ := r + Finsupp.single 0 1 + Finsupp.single 1 1
    let m02 : Fin 6 →₀ ℕ := r + Finsupp.single 0 1 + Finsupp.single 2 1
    let m12 : Fin 6 →₀ ℕ := r + Finsupp.single 1 1 + Finsupp.single 2 1
    have eq0 : F.coeff m01 + F.coeff m02 = 0 := by
      let n0 : Fin 6 →₀ ℕ := r + Finsupp.single 0 1
      have hEq := hpd_coeff n0
      have h00 : F.coeff (n0 + Finsupp.single 0 1) = 0 :=
        coeff_eq_zero_of_gt_one hdeg (i := 0) (by simp [n0, hr0])
      have hr1' : n0 1 = 0 := by simp [n0, hr1]
      have hr2' : n0 2 = 0 := by simp [n0, hr2]
      rw [h00, hr1', hr2'] at hEq
      simpa [n0, m01, m02] using hEq
    have eq1 : F.coeff m01 + F.coeff m12 = 0 := by
      let n1 : Fin 6 →₀ ℕ := r + Finsupp.single 1 1
      have hEq := hpd_coeff n1
      have h11 : F.coeff (n1 + Finsupp.single 1 1) = 0 :=
        coeff_eq_zero_of_gt_one hdeg (i := 1) (by simp [n1, hr1])
      have hsw : n1 + Finsupp.single 0 1 = m01 := by
        ext i; fin_cases i <;> simp [n1, m01, r]
      have hr0' : n1 0 = 0 := by simp [n1, hr0]
      have hr2' : n1 2 = 0 := by simp [n1, hr2]
      rw [h11, hsw, hr0', hr2'] at hEq
      simpa [n1, m01, m12] using hEq
    have eq2 : F.coeff m02 + F.coeff m12 = 0 := by
      let n2 : Fin 6 →₀ ℕ := r + Finsupp.single 2 1
      have hEq := hpd_coeff n2
      have h22 : F.coeff (n2 + Finsupp.single 2 1) = 0 :=
        coeff_eq_zero_of_gt_one hdeg (i := 2) (by simp [n2, hr2])
      have hsw0 : n2 + Finsupp.single 0 1 = m02 := by
        ext i; fin_cases i <;> simp [n2, m02, r]
      have hsw1 : n2 + Finsupp.single 1 1 = m12 := by
        ext i; fin_cases i <;> simp [n2, m12, r]
      have hr0' : n2 0 = 0 := by simp [n2, hr0]
      have hr1' : n2 1 = 0 := by simp [n2, hr1]
      rw [h22, hsw0, hsw1, hr0', hr1'] at hEq
      simpa [n2, m02, m12] using hEq
    have h01 : F.coeff m01 = 0 := by
      have : (2 : L) * F.coeff m01 = 0 := by linear_combination eq0 + eq1 - eq2
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have h02 : F.coeff m02 = 0 := by linear_combination eq0 - h01
    have h12 : F.coeff m12 = 0 := by linear_combination eq1 - h01
    rcases hpair with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · have hm_eq : m = m01 := by ext i; fin_cases i <;> simp [m01, r, ha, hb, hc]
      rw [hm_eq] at hne; exact hne h01
    · have hm_eq : m = m02 := by ext i; fin_cases i <;> simp [m02, r, ha, hb, hc]
      rw [hm_eq] at hne; exact hne h02
    · have hm_eq : m = m12 := by ext i; fin_cases i <;> simp [m12, r, ha, hb, hc]
      rw [hm_eq] at hne; exact hne h12

private theorem degree_eq_sum_six (m : Fin 6 →₀ ℕ) :
    m.degree = m 0 + m 1 + m 2 + m 3 + m 4 + m 5 := by
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
    Fin.sum_univ_six]

omit [CharZero L] in
private theorem isHomogeneous_degree_eq {s : ℕ} {F : MvPolynomial (Fin 6) L}
    (hhom : F.IsHomogeneous s) {m : Fin 6 →₀ ℕ} (hm : m ∈ F.support) :
    m.degree = s := by
  have h1 := hhom (MvPolynomial.mem_support_iff.mp hm)
  simpa [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum] using h1

/-- Any squarefree homogeneous polynomial of degree `s ≥ 5` killed by `∂_0 + ∂_1 + ∂_2` is `0`. -/
theorem eq_zero_of_deg_ge_five {s : ℕ} (hs : 5 ≤ s) {F : MvPolynomial (Fin 6) L}
    (hdeg : ∀ i : Fin 6, F.degreeOf i ≤ 1) (hhom : F.IsHomogeneous s)
    (hpd : pderiv 0 F + pderiv 1 F + pderiv 2 F = 0) : F = 0 := by
  ext m
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra hne
  have hm : m ∈ F.support := MvPolynomial.mem_support_iff.mpr hne
  have hleft := left_deg_le_one_of_mem_support hdeg hpd hm
  have h3 := le_trans (MvPolynomial.monomial_le_degreeOf 3 hm) (hdeg 3)
  have h4 := le_trans (MvPolynomial.monomial_le_degreeOf 4 hm) (hdeg 4)
  have h5 := le_trans (MvPolynomial.monomial_le_degreeOf 5 hm) (hdeg 5)
  have htot := isHomogeneous_degree_eq hhom hm
  rw [degree_eq_sum_six] at htot
  omega

private def mkMon (e0 e1 e2 e3 e4 e5 : ℕ) : Fin 6 →₀ ℕ :=
  Finsupp.single 0 e0 + Finsupp.single 1 e1 + Finsupp.single 2 e2 +
    Finsupp.single 3 e3 + Finsupp.single 4 e4 + Finsupp.single 5 e5

omit [CharZero L] in
private theorem coeff_linear_sum {F : MvPolynomial (Fin 6) L}
    (hpd : pderiv 0 F + pderiv 1 F + pderiv 2 F = 0) (r : Fin 6 →₀ ℕ)
    (hr0 : r 0 = 0) (hr1 : r 1 = 0) (hr2 : r 2 = 0) :
    F.coeff (r + Finsupp.single 0 1) + F.coeff (r + Finsupp.single 1 1) +
      F.coeff (r + Finsupp.single 2 1) = 0 := by
  have h0 := congrArg (fun P : MvPolynomial (Fin 6) L ↦ P.coeff r) hpd
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.add_apply,
    Finsupp.zero_apply, MvPolynomial.coeff_pderiv, hr0, hr1, hr2, Nat.cast_zero, zero_add,
    mul_one] at h0
  exact h0

private theorem eq_mkMon (m : Fin 6 →₀ ℕ) :
    m = mkMon (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) := by
  ext i; fin_cases i <;> simp [mkMon]

omit [CharZero L] in
private theorem eq_sum_of_support_subset {F : MvPolynomial (Fin 6) L}
    {S : Finset (Fin 6 →₀ ℕ)} (hsub : F.support ⊆ S) :
    F = ∑ m ∈ S, monomial m (F.coeff m) := by
  conv_lhs => rw [F.as_sum]
  exact Finset.sum_subset hsub fun m _ hm ↦ by
    change monomial m (F.coeff m) = 0
    rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]

omit [CharZero L] in
private theorem monomial_mkMon_eq (c : L) (e0 e1 e2 e3 e4 e5 : ℕ) :
    monomial (mkMon e0 e1 e2 e3 e4 e5) c =
      C c * X 0 ^ e0 * X 1 ^ e1 * X 2 ^ e2 * X 3 ^ e3 * X 4 ^ e4 * X 5 ^ e5 := by
  rw [C_mul_X_pow_eq_monomial]
  simp only [X_pow_eq_monomial, monomial_mul_monomial, mul_one, mkMon]

private theorem mkMon_ne {a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℕ}
    (h : (a0, a1, a2, a3, a4, a5) ≠ (b0, b1, b2, b3, b4, b5)) :
    mkMon a0 a1 a2 a3 a4 a5 ≠ mkMon b0 b1 b2 b3 b4 b5 := fun heq ↦ h <| by
  have h0 := congrArg (fun f : Fin 6 →₀ ℕ ↦ f 0) heq
  have h1 := congrArg (fun f : Fin 6 →₀ ℕ ↦ f 1) heq
  have h2 := congrArg (fun f : Fin 6 →₀ ℕ ↦ f 2) heq
  have h3 := congrArg (fun f : Fin 6 →₀ ℕ ↦ f 3) heq
  have h4 := congrArg (fun f : Fin 6 →₀ ℕ ↦ f 4) heq
  have h5 := congrArg (fun f : Fin 6 →₀ ℕ ↦ f 5) heq
  simp [mkMon] at h0 h1 h2 h3 h4 h5
  simp [h0, h1, h2, h3, h4, h5]

omit [CharZero L] in
/-- Normal form for degree 1 (with vanishing on `right = 0`). -/
theorem normalForm_deg1 {F : MvPolynomial (Fin 6) L}
    (hhom : F.IsHomogeneous 1)
    (hright0 : aeval (![X 0, X 1, X 2, 0, 0, 0] : Fin 6 → MvPolynomial (Fin 6) L) F = 0) :
    ∃ δ ε ζ : L, F = C δ * X 3 + C ε * X 4 + C ζ * X 5 := by
  let Llist : List (Fin 6 →₀ ℕ) :=
    [mkMon 1 0 0 0 0 0, mkMon 0 1 0 0 0 0, mkMon 0 0 1 0 0 0,
     mkMon 0 0 0 1 0 0, mkMon 0 0 0 0 1 0, mkMon 0 0 0 0 0 1]
  have hsub : F.support ⊆ Llist.toFinset := fun m hm ↦ by
    have htot := isHomogeneous_degree_eq hhom hm
    rw [degree_eq_sum_six] at htot
    simp only [Llist, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    have hcases : m 0 = 1 ∨ m 1 = 1 ∨ m 2 = 1 ∨ m 3 = 1 ∨ m 4 = 1 ∨ m 5 = 1 := by omega
    rcases hcases with h | h | h | h | h | h
    · left; rw [eq_mkMon m]; congr 1 <;> omega
    · right; left; rw [eq_mkMon m]; congr 1 <;> omega
    · right; right; left; rw [eq_mkMon m]; congr 1 <;> omega
    · right; right; right; left; rw [eq_mkMon m]; congr 1 <;> omega
    · right; right; right; right; left; rw [eq_mkMon m]; congr 1 <;> omega
    · right; right; right; right; right; rw [eq_mkMon m]; congr 1 <;> omega
  have hnd : Llist.Nodup := by
    simp only [Llist, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      exact mkMon_ne (by decide)
  have hF_lin : F = C (F.coeff (mkMon 1 0 0 0 0 0)) * X 0 +
      C (F.coeff (mkMon 0 1 0 0 0 0)) * X 1 + C (F.coeff (mkMon 0 0 1 0 0 0)) * X 2 +
      C (F.coeff (mkMon 0 0 0 1 0 0)) * X 3 + C (F.coeff (mkMon 0 0 0 0 1 0)) * X 4 +
      C (F.coeff (mkMon 0 0 0 0 0 1)) * X 5 := by
    conv_lhs => rw [eq_sum_of_support_subset hsub, List.sum_toFinset _ hnd]
    simp only [Llist, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      monomial_mkMon_eq, pow_zero, pow_one]
    ring
  rw [hF_lin] at hright0
  have hc0 : F.coeff (mkMon 1 0 0 0 0 0) = 0 := by
    have h := congrArg (MvPolynomial.eval (![1, 0, 0, 0, 0, 0] : Fin 6 → L)) hright0
    simpa [MvPolynomial.algebraMap_eq] using h
  have hc1 : F.coeff (mkMon 0 1 0 0 0 0) = 0 := by
    have h := congrArg (MvPolynomial.eval (![0, 1, 0, 0, 0, 0] : Fin 6 → L)) hright0
    simpa [MvPolynomial.algebraMap_eq] using h
  have hc2 : F.coeff (mkMon 0 0 1 0 0 0) = 0 := by
    have h := congrArg (MvPolynomial.eval (![0, 0, 1, 0, 0, 0] : Fin 6 → L)) hright0
    simpa [MvPolynomial.algebraMap_eq] using h
  refine ⟨F.coeff (mkMon 0 0 0 1 0 0), F.coeff (mkMon 0 0 0 0 1 0), F.coeff (mkMon 0 0 0 0 0 1), ?_⟩
  conv_lhs => rw [hF_lin]
  rw [hc0, hc1, hc2]
  simp

/-- Normal form for degree 4: `F = (c0*a + c1*b + c2*c) * p * q * r` with `c0 + c1 + c2 = 0`. -/
theorem normalForm_deg4 {F : MvPolynomial (Fin 6) L}
    (hdeg : ∀ i : Fin 6, F.degreeOf i ≤ 1) (hhom : F.IsHomogeneous 4)
    (hpd : pderiv 0 F + pderiv 1 F + pderiv 2 F = 0) :
    ∃ c0 c1 c2 : L, c0 + c1 + c2 = 0 ∧
      F = (C c0 * X 0 + C c1 * X 1 + C c2 * X 2) * X 3 * X 4 * X 5 := by
  let S : Finset (Fin 6 →₀ ℕ) :=
    {mkMon 1 0 0 1 1 1, mkMon 0 1 0 1 1 1, mkMon 0 0 1 1 1 1}
  have hsub : F.support ⊆ S := fun m hm ↦ by
    have hleft := left_deg_le_one_of_mem_support hdeg hpd hm
    have hle : ∀ i : Fin 6, m i ≤ 1 := fun i ↦
      le_trans (MvPolynomial.monomial_le_degreeOf i hm) (hdeg i)
    have htot := isHomogeneous_degree_eq hhom hm
    rw [degree_eq_sum_six] at htot
    have h3 : m 3 = 1 := by have := hle 3; have := hle 4; have := hle 5; omega
    have h4 : m 4 = 1 := by have := hle 3; have := hle 4; have := hle 5; omega
    have h5 : m 5 = 1 := by have := hle 3; have := hle 4; have := hle 5; omega
    have h012 : m 0 + m 1 + m 2 = 1 := by omega
    have hcases : (m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 0) ∨ (m 0 = 0 ∧ m 1 = 1 ∧ m 2 = 0) ∨
        (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 1) := by omega
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · left; rw [eq_mkMon m, h0, h1, h2, h3, h4, h5]
    · right; left; rw [eq_mkMon m, h0, h1, h2, h3, h4, h5]
    · right; right; rw [eq_mkMon m, h0, h1, h2, h3, h4, h5]
  refine ⟨F.coeff (mkMon 1 0 0 1 1 1), F.coeff (mkMon 0 1 0 1 1 1), F.coeff (mkMon 0 0 1 1 1 1),
    ?_, ?_⟩
  · have hs := coeff_linear_sum hpd (mkMon 0 0 0 1 1 1) (by simp [mkMon]) (by simp [mkMon]) (by simp [mkMon])
    have e0 : mkMon 0 0 0 1 1 1 + Finsupp.single 0 1 = mkMon 1 0 0 1 1 1 := by
      ext i; fin_cases i <;> simp [mkMon]
    have e1 : mkMon 0 0 0 1 1 1 + Finsupp.single 1 1 = mkMon 0 1 0 1 1 1 := by
      ext i; fin_cases i <;> simp [mkMon]
    have e2 : mkMon 0 0 0 1 1 1 + Finsupp.single 2 1 = mkMon 0 0 1 1 1 1 := by
      ext i; fin_cases i <;> simp [mkMon]
    rwa [e0, e1, e2] at hs
  · conv_lhs => rw [eq_sum_of_support_subset hsub]
    have hne01 : mkMon 1 0 0 1 1 1 ≠ mkMon 0 1 0 1 1 1 := fun h ↦ by
      have := congrArg (fun f : Fin 6 →₀ ℕ ↦ f 0) h; simp [mkMon] at this
    have hne02 : mkMon 1 0 0 1 1 1 ≠ mkMon 0 0 1 1 1 1 := fun h ↦ by
      have := congrArg (fun f : Fin 6 →₀ ℕ ↦ f 0) h; simp [mkMon] at this
    have hne12 : mkMon 0 1 0 1 1 1 ≠ mkMon 0 0 1 1 1 1 := fun h ↦ by
      have := congrArg (fun f : Fin 6 →₀ ℕ ↦ f 1) h; simp [mkMon] at this
    simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne01, hne02, hne12,
      or_self, not_false_eq_true, Finset.sum_singleton, monomial_mkMon_eq, pow_zero, pow_one]
    ring

/-- Normal form for degree 3. -/
theorem normalForm_deg3 {F : MvPolynomial (Fin 6) L}
    (hdeg : ∀ i : Fin 6, F.degreeOf i ≤ 1) (hhom : F.IsHomogeneous 3)
    (hpd : pderiv 0 F + pderiv 1 F + pderiv 2 F = 0) :
    ∃ (w a0 a1 a2 b0 b1 b2 d0 d1 d2 : L),
      a0 + a1 + a2 = 0 ∧ b0 + b1 + b2 = 0 ∧ d0 + d1 + d2 = 0 ∧
      F = C w * X 3 * X 4 * X 5 +
        (C a0 * X 0 + C a1 * X 1 + C a2 * X 2) * X 3 * X 4 +
        (C b0 * X 0 + C b1 * X 1 + C b2 * X 2) * X 3 * X 5 +
        (C d0 * X 0 + C d1 * X 1 + C d2 * X 2) * X 4 * X 5 := by
  let Llist : List (Fin 6 →₀ ℕ) :=
    [mkMon 0 0 0 1 1 1,
     mkMon 1 0 0 1 1 0, mkMon 0 1 0 1 1 0, mkMon 0 0 1 1 1 0,
     mkMon 1 0 0 1 0 1, mkMon 0 1 0 1 0 1, mkMon 0 0 1 1 0 1,
     mkMon 1 0 0 0 1 1, mkMon 0 1 0 0 1 1, mkMon 0 0 1 0 1 1]
  have hsub : F.support ⊆ Llist.toFinset := fun m hm ↦ by
    have hleft := left_deg_le_one_of_mem_support hdeg hpd hm
    have hle : ∀ i : Fin 6, m i ≤ 1 := fun i ↦
      le_trans (MvPolynomial.monomial_le_degreeOf i hm) (hdeg i)
    have htot := isHomogeneous_degree_eq hhom hm
    rw [degree_eq_sum_six] at htot
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
    have h3 := hle 3; have h4 := hle 4; have h5 := hle 5
    simp only [Llist, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    by_cases h345 : m 3 + m 4 + m 5 = 3
    · left; rw [eq_mkMon m]; congr 1 <;> omega
    · have hr2 : m 3 + m 4 + m 5 = 2 := by omega
      have hl1 : m 0 + m 1 + m 2 = 1 := by omega
      have hrcases : (m 3 = 1 ∧ m 4 = 1 ∧ m 5 = 0) ∨ (m 3 = 1 ∧ m 4 = 0 ∧ m 5 = 1) ∨
          (m 3 = 0 ∧ m 4 = 1 ∧ m 5 = 1) := by omega
      have hlcases : (m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 0) ∨ (m 0 = 0 ∧ m 1 = 1 ∧ m 2 = 0) ∨
          (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 1) := by omega
      rcases hrcases with ⟨r3, r4, r5⟩ | ⟨r3, r4, r5⟩ | ⟨r3, r4, r5⟩ <;>
        rcases hlcases with ⟨l0, l1, l2⟩ | ⟨l0, l1, l2⟩ | ⟨l0, l1, l2⟩
      · right; left; rw [eq_mkMon m, l0, l1, l2, r3, r4, r5]
      · right; right; left; rw [eq_mkMon m, l0, l1, l2, r3, r4, r5]
      · right; right; right; left; rw [eq_mkMon m, l0, l1, l2, r3, r4, r5]
      · right; right; right; right; left; rw [eq_mkMon m, l0, l1, l2, r3, r4, r5]
      · right; right; right; right; right; left; rw [eq_mkMon m, l0, l1, l2, r3, r4, r5]
      · right; right; right; right; right; right; left; rw [eq_mkMon m, l0, l1, l2, r3, r4, r5]
      · right; right; right; right; right; right; right; left; rw [eq_mkMon m, l0, l1, l2, r3, r4, r5]
      · right; right; right; right; right; right; right; right; left; rw [eq_mkMon m, l0, l1, l2, r3, r4, r5]
      · right; right; right; right; right; right; right; right; right; rw [eq_mkMon m, l0, l1, l2, r3, r4, r5]
  refine ⟨F.coeff (mkMon 0 0 0 1 1 1),
    F.coeff (mkMon 1 0 0 1 1 0), F.coeff (mkMon 0 1 0 1 1 0), F.coeff (mkMon 0 0 1 1 1 0),
    F.coeff (mkMon 1 0 0 1 0 1), F.coeff (mkMon 0 1 0 1 0 1), F.coeff (mkMon 0 0 1 1 0 1),
    F.coeff (mkMon 1 0 0 0 1 1), F.coeff (mkMon 0 1 0 0 1 1), F.coeff (mkMon 0 0 1 0 1 1),
    ?_, ?_, ?_, ?_⟩
  · have hs := coeff_linear_sum hpd (mkMon 0 0 0 1 1 0) (by simp [mkMon]) (by simp [mkMon]) (by simp [mkMon])
    have e0 : mkMon 0 0 0 1 1 0 + Finsupp.single 0 1 = mkMon 1 0 0 1 1 0 := by ext i; fin_cases i <;> simp [mkMon]
    have e1 : mkMon 0 0 0 1 1 0 + Finsupp.single 1 1 = mkMon 0 1 0 1 1 0 := by ext i; fin_cases i <;> simp [mkMon]
    have e2 : mkMon 0 0 0 1 1 0 + Finsupp.single 2 1 = mkMon 0 0 1 1 1 0 := by ext i; fin_cases i <;> simp [mkMon]
    rwa [e0, e1, e2] at hs
  · have hs := coeff_linear_sum hpd (mkMon 0 0 0 1 0 1) (by simp [mkMon]) (by simp [mkMon]) (by simp [mkMon])
    have e0 : mkMon 0 0 0 1 0 1 + Finsupp.single 0 1 = mkMon 1 0 0 1 0 1 := by ext i; fin_cases i <;> simp [mkMon]
    have e1 : mkMon 0 0 0 1 0 1 + Finsupp.single 1 1 = mkMon 0 1 0 1 0 1 := by ext i; fin_cases i <;> simp [mkMon]
    have e2 : mkMon 0 0 0 1 0 1 + Finsupp.single 2 1 = mkMon 0 0 1 1 0 1 := by ext i; fin_cases i <;> simp [mkMon]
    rwa [e0, e1, e2] at hs
  · have hs := coeff_linear_sum hpd (mkMon 0 0 0 0 1 1) (by simp [mkMon]) (by simp [mkMon]) (by simp [mkMon])
    have e0 : mkMon 0 0 0 0 1 1 + Finsupp.single 0 1 = mkMon 1 0 0 0 1 1 := by ext i; fin_cases i <;> simp [mkMon]
    have e1 : mkMon 0 0 0 0 1 1 + Finsupp.single 1 1 = mkMon 0 1 0 0 1 1 := by ext i; fin_cases i <;> simp [mkMon]
    have e2 : mkMon 0 0 0 0 1 1 + Finsupp.single 2 1 = mkMon 0 0 1 0 1 1 := by ext i; fin_cases i <;> simp [mkMon]
    rwa [e0, e1, e2] at hs
  · conv_lhs => rw [eq_sum_of_support_subset hsub]
    have hnd : Llist.Nodup := by
      simp only [Llist, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
        ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
        (intro h; exact mkMon_ne (by decide) h)
    rw [List.sum_toFinset _ hnd]
    simp only [Llist, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      monomial_mkMon_eq, pow_zero, pow_one]
    ring

/-- Normal form for degree 2. -/
theorem normalForm_deg2 {F : MvPolynomial (Fin 6) L}
    (hdeg : ∀ i : Fin 6, F.degreeOf i ≤ 1) (hhom : F.IsHomogeneous 2)
    (hpd : pderiv 0 F + pderiv 1 F + pderiv 2 F = 0) :
    ∃ (α β γ a0 a1 a2 b0 b1 b2 d0 d1 d2 : L),
      a0 + a1 + a2 = 0 ∧ b0 + b1 + b2 = 0 ∧ d0 + d1 + d2 = 0 ∧
      F = C α * X 3 * X 4 + C β * X 3 * X 5 + C γ * X 4 * X 5 +
        (C a0 * X 0 + C a1 * X 1 + C a2 * X 2) * X 3 +
        (C b0 * X 0 + C b1 * X 1 + C b2 * X 2) * X 4 +
        (C d0 * X 0 + C d1 * X 1 + C d2 * X 2) * X 5 := by
  let Llist : List (Fin 6 →₀ ℕ) :=
    [mkMon 0 0 0 1 1 0, mkMon 0 0 0 1 0 1, mkMon 0 0 0 0 1 1,
     mkMon 1 0 0 1 0 0, mkMon 0 1 0 1 0 0, mkMon 0 0 1 1 0 0,
     mkMon 1 0 0 0 1 0, mkMon 0 1 0 0 1 0, mkMon 0 0 1 0 1 0,
     mkMon 1 0 0 0 0 1, mkMon 0 1 0 0 0 1, mkMon 0 0 1 0 0 1]
  have hsub : F.support ⊆ Llist.toFinset := fun m hm ↦ by
    have hleft := left_deg_le_one_of_mem_support hdeg hpd hm
    have hle : ∀ i : Fin 6, m i ≤ 1 := fun i ↦
      le_trans (MvPolynomial.monomial_le_degreeOf i hm) (hdeg i)
    have htot := isHomogeneous_degree_eq hhom hm
    rw [degree_eq_sum_six] at htot
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
    have h3 := hle 3; have h4 := hle 4; have h5 := hle 5
    simp only [Llist, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    by_cases h345 : m 3 + m 4 + m 5 = 2
    · have hrcases : (m 3 = 1 ∧ m 4 = 1 ∧ m 5 = 0) ∨ (m 3 = 1 ∧ m 4 = 0 ∧ m 5 = 1) ∨
          (m 3 = 0 ∧ m 4 = 1 ∧ m 5 = 1) := by omega
      rcases hrcases with ⟨r3, r4, r5⟩ | ⟨r3, r4, r5⟩ | ⟨r3, r4, r5⟩
      · left; rw [eq_mkMon m, r3, r4, r5]; congr 1 <;> omega
      · right; left; rw [eq_mkMon m, r3, r4, r5]; congr 1 <;> omega
      · right; right; left; rw [eq_mkMon m, r3, r4, r5]; congr 1 <;> omega
    · have hr1 : m 3 + m 4 + m 5 = 1 := by omega
      have hl1 : m 0 + m 1 + m 2 = 1 := by omega
      have hrcases : (m 3 = 1 ∧ m 4 = 0 ∧ m 5 = 0) ∨ (m 3 = 0 ∧ m 4 = 1 ∧ m 5 = 0) ∨
          (m 3 = 0 ∧ m 4 = 0 ∧ m 5 = 1) := by omega
      have hlcases : (m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 0) ∨ (m 0 = 0 ∧ m 1 = 1 ∧ m 2 = 0) ∨
          (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 1) := by omega
      rcases hrcases with ⟨r3, r4, r5⟩ | ⟨r3, r4, r5⟩ | ⟨r3, r4, r5⟩ <;>
        rcases hlcases with ⟨l0, l1, l2⟩ | ⟨l0, l1, l2⟩ | ⟨l0, l1, l2⟩
      · right; right; right; left; rw [eq_mkMon m, l0, l1, l2, r3, r4, r5]
      · right; right; right; right; left; rw [eq_mkMon m, l0, l1, l2, r3, r4, r5]
      · right; right; right; right; right; left; rw [eq_mkMon m, l0, l1, l2, r3, r4, r5]
      · right; right; right; right; right; right; left; rw [eq_mkMon m, l0, l1, l2, r3, r4, r5]
      · right; right; right; right; right; right; right; left; rw [eq_mkMon m, l0, l1, l2, r3, r4, r5]
      · right; right; right; right; right; right; right; right; left; rw [eq_mkMon m, l0, l1, l2, r3, r4, r5]
      · right; right; right; right; right; right; right; right; right; left; rw [eq_mkMon m, l0, l1, l2, r3, r4, r5]
      · right; right; right; right; right; right; right; right; right; right; left; rw [eq_mkMon m, l0, l1, l2, r3, r4, r5]
      · right; right; right; right; right; right; right; right; right; right; right; rw [eq_mkMon m, l0, l1, l2, r3, r4, r5]
  refine ⟨F.coeff (mkMon 0 0 0 1 1 0), F.coeff (mkMon 0 0 0 1 0 1), F.coeff (mkMon 0 0 0 0 1 1),
    F.coeff (mkMon 1 0 0 1 0 0), F.coeff (mkMon 0 1 0 1 0 0), F.coeff (mkMon 0 0 1 1 0 0),
    F.coeff (mkMon 1 0 0 0 1 0), F.coeff (mkMon 0 1 0 0 1 0), F.coeff (mkMon 0 0 1 0 1 0),
    F.coeff (mkMon 1 0 0 0 0 1), F.coeff (mkMon 0 1 0 0 0 1), F.coeff (mkMon 0 0 1 0 0 1),
    ?_, ?_, ?_, ?_⟩
  · have hs := coeff_linear_sum hpd (mkMon 0 0 0 1 0 0) (by simp [mkMon]) (by simp [mkMon]) (by simp [mkMon])
    have e0 : mkMon 0 0 0 1 0 0 + Finsupp.single 0 1 = mkMon 1 0 0 1 0 0 := by ext i; fin_cases i <;> simp [mkMon]
    have e1 : mkMon 0 0 0 1 0 0 + Finsupp.single 1 1 = mkMon 0 1 0 1 0 0 := by ext i; fin_cases i <;> simp [mkMon]
    have e2 : mkMon 0 0 0 1 0 0 + Finsupp.single 2 1 = mkMon 0 0 1 1 0 0 := by ext i; fin_cases i <;> simp [mkMon]
    rwa [e0, e1, e2] at hs
  · have hs := coeff_linear_sum hpd (mkMon 0 0 0 0 1 0) (by simp [mkMon]) (by simp [mkMon]) (by simp [mkMon])
    have e0 : mkMon 0 0 0 0 1 0 + Finsupp.single 0 1 = mkMon 1 0 0 0 1 0 := by ext i; fin_cases i <;> simp [mkMon]
    have e1 : mkMon 0 0 0 0 1 0 + Finsupp.single 1 1 = mkMon 0 1 0 0 1 0 := by ext i; fin_cases i <;> simp [mkMon]
    have e2 : mkMon 0 0 0 0 1 0 + Finsupp.single 2 1 = mkMon 0 0 1 0 1 0 := by ext i; fin_cases i <;> simp [mkMon]
    rwa [e0, e1, e2] at hs
  · have hs := coeff_linear_sum hpd (mkMon 0 0 0 0 0 1) (by simp [mkMon]) (by simp [mkMon]) (by simp [mkMon])
    have e0 : mkMon 0 0 0 0 0 1 + Finsupp.single 0 1 = mkMon 1 0 0 0 0 1 := by ext i; fin_cases i <;> simp [mkMon]
    have e1 : mkMon 0 0 0 0 0 1 + Finsupp.single 1 1 = mkMon 0 1 0 0 0 1 := by ext i; fin_cases i <;> simp [mkMon]
    have e2 : mkMon 0 0 0 0 0 1 + Finsupp.single 2 1 = mkMon 0 0 1 0 0 1 := by ext i; fin_cases i <;> simp [mkMon]
    rwa [e0, e1, e2] at hs
  · conv_lhs => rw [eq_sum_of_support_subset hsub]
    have hnd : Llist.Nodup := by
      simp only [Llist, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
        ⟨?_, ?_, ?_, ?_, ?_⟩,
        ⟨?_, ?_, ?_, ?_⟩,
        ⟨?_, ?_, ?_⟩,
        ⟨?_, ?_⟩, ?_⟩ <;>
        (intro h; exact mkMon_ne (by decide) h)
    rw [List.sum_toFinset _ hnd]
    simp only [Llist, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      monomial_mkMon_eq, pow_zero, pow_one]
    ring

end NormalForm

/-! ## 2. Exact algebraic elimination in degrees 1, 2, 3, 4 (all `t : L`) -/

section Elimination

variable {L : Type*} [Field L] [CharZero L]

private def t2Pt (t : L) (v : Fin 6 → L) : Fin 6 → L :=
  let d := v 3 - t * v 0 + (1 + t) * v 1
  let e := v 4 - t * v 0 + (1 + t) * v 2
  let h := v 5 - t * v 1 + (1 + t) * v 2
  let s := t * d - (1 + t) * e + h
  ![v 0, d, e, v 3, v 4, s]

private def t3Pt (t : L) (v : Fin 6 → L) : Fin 6 → L :=
  let d := v 3 - t * v 0 + (1 + t) * v 1
  let e := v 4 - t * v 0 + (1 + t) * v 2
  let h := v 5 - t * v 1 + (1 + t) * v 2
  let s := t * d - (1 + t) * e + h
  ![v 1, d, h, v 3, v 5, s]

private def t4Pt (t : L) (v : Fin 6 → L) : Fin 6 → L :=
  let d := v 3 - t * v 0 + (1 + t) * v 1
  let e := v 4 - t * v 0 + (1 + t) * v 2
  let h := v 5 - t * v 1 + (1 + t) * v 2
  let s := t * d - (1 + t) * e + h
  ![v 2, e, h, v 4, v 5, s]

omit [CharZero L] in
private theorem eval_aeval_T2 (t : L) (v : Fin 6 → L) (P : MvPolynomial (Fin 6) L) :
    MvPolynomial.eval v (aeval (T2 t) P) = MvPolynomial.eval (t2Pt t v) P := by
  have hhom : (MvPolynomial.eval v).comp (aeval (T2 t)).toRingHom = MvPolynomial.eval (t2Pt t v) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [MvPolynomial.algebraMap_eq]
    · intro i; fin_cases i <;> simp [T2, t2Pt, linD, linE, linH, linS]
  exact RingHom.congr_fun hhom P

omit [CharZero L] in
private theorem eval_aeval_T3 (t : L) (v : Fin 6 → L) (P : MvPolynomial (Fin 6) L) :
    MvPolynomial.eval v (aeval (T3 t) P) = MvPolynomial.eval (t3Pt t v) P := by
  have hhom : (MvPolynomial.eval v).comp (aeval (T3 t)).toRingHom = MvPolynomial.eval (t3Pt t v) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [MvPolynomial.algebraMap_eq]
    · intro i; fin_cases i <;> simp [T3, t3Pt, linD, linE, linH, linS]
  exact RingHom.congr_fun hhom P

omit [CharZero L] in
private theorem eval_aeval_T4 (t : L) (v : Fin 6 → L) (P : MvPolynomial (Fin 6) L) :
    MvPolynomial.eval v (aeval (T4 t) P) = MvPolynomial.eval (t4Pt t v) P := by
  have hhom : (MvPolynomial.eval v).comp (aeval (T4 t)).toRingHom = MvPolynomial.eval (t4Pt t v) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [MvPolynomial.algebraMap_eq]
    · intro i; fin_cases i <;> simp [T4, t4Pt, linD, linE, linH, linS]
  exact RingHom.congr_fun hhom P

omit [CharZero L] in
/-- **Degree 1 rigidity** for all `t : L`. -/
theorem eq_zero_deg1 {t c2 c3 c4 δ ε ζ : L}
    (hT2 : aeval (T2 t) (C δ * X 3 + C ε * X 4 + C ζ * X 5) =
      C c2 * (C δ * X 3 + C ε * X 4 + C ζ * X 5))
    (hT3 : aeval (T3 t) (C δ * X 3 + C ε * X 4 + C ζ * X 5) =
      C c3 * (C δ * X 3 + C ε * X 4 + C ζ * X 5))
    (hT4 : aeval (T4 t) (C δ * X 3 + C ε * X 4 + C ζ * X 5) =
      C c4 * (C δ * X 3 + C ε * X 4 + C ζ * X 5)) :
    δ = 0 ∧ ε = 0 ∧ ζ = 0 := by
  have h2_0 := congrArg (MvPolynomial.eval (![1, 0, 0, 0, 0, 0] : Fin 6 → L)) hT2
  have h2_4 := congrArg (MvPolynomial.eval (![0, 0, 0, 0, 1, 0] : Fin 6 → L)) hT2
  have h2_5 := congrArg (MvPolynomial.eval (![0, 0, 0, 0, 0, 1] : Fin 6 → L)) hT2
  rw [eval_aeval_T2] at h2_0 h2_4 h2_5
  simp only [map_add, map_mul, eval_C, eval_X, t2Pt, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h2_0 h2_4 h2_5
  have hζ : ζ = 0 := by
    by_cases ht : t = 0
    · subst ht
      by_contra hζ0
      have hc2 : c2 = 1 := by
        have h1 : ζ * (1 - c2) = 0 := by linear_combination h2_5
        have h2 := (mul_eq_zero.mp h1).resolve_left hζ0
        linear_combination -h2
      rw [hc2] at h2_4
      exact hζ0 (by linear_combination -h2_4)
    · have h1 : t * ζ = 0 := by linear_combination h2_0
      exact (mul_eq_zero.mp h1).resolve_left ht
  subst hζ
  have h3_5 := congrArg (MvPolynomial.eval (![0, 0, 0, 0, 0, 1] : Fin 6 → L)) hT3
  rw [eval_aeval_T3] at h3_5
  simp only [map_add, map_mul, eval_C, eval_X, t3Pt, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h3_5
  have hε : ε = 0 := by linear_combination h3_5
  subst hε
  have h4_4 := congrArg (MvPolynomial.eval (![0, 0, 0, 0, 1, 0] : Fin 6 → L)) hT4
  rw [eval_aeval_T4] at h4_4
  simp only [map_add, map_mul, eval_C, eval_X, t4Pt, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h4_4
  have hδ : δ = 0 := by linear_combination h4_4
  exact ⟨hδ, rfl, rfl⟩

/-- **Degree 4 rigidity** for all `t : L` (via two point evaluations on `a = b = c = 0`). -/
theorem eq_zero_deg4 {t c2 c0 c1 c2' : L} (hsum : c0 + c1 + c2' = 0)
    (hT2 : aeval (T2 t) ((C c0 * X 0 + C c1 * X 1 + C c2' * X 2) * X 3 * X 4 * X 5) =
      C c2 * ((C c0 * X 0 + C c1 * X 1 + C c2' * X 2) * X 3 * X 4 * X 5)) :
    c0 = 0 ∧ c1 = 0 ∧ c2' = 0 := by
  have hev1 := congrArg (MvPolynomial.eval (![0, 0, 0, 1, 1, 2] : Fin 6 → L)) hT2
  have hev2 := congrArg (MvPolynomial.eval (![0, 0, 0, 2, 1, 2 - t] : Fin 6 → L)) hT2
  rw [eval_aeval_T2] at hev1 hev2
  simp only [map_add, map_mul, eval_C, eval_X, t2Pt, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hev1 hev2
  have h1 : c1 + c2' = 0 := by linear_combination hev1
  have h2 : 2 * c1 + c2' = 0 := by
    have h4 : (2 : L) * (2 * c1 + c2') = 0 := by linear_combination hev2
    exact (mul_eq_zero.mp h4).resolve_left two_ne_zero
  have hc1 : c1 = 0 := by linear_combination h2 - h1
  have hc2' : c2' = 0 := by linear_combination h1 - hc1
  have hc0 : c0 = 0 := by linear_combination hsum - hc1 - hc2'
  exact ⟨hc0, hc1, hc2'⟩

/-- **Degree 3 rigidity** for all `t : L` (via `eval_aeval` point evaluations). -/
theorem eq_zero_deg3 {t c2 c3 c4 w a0 a1 a2 b0 b1 b2 d0 d1' d2' : L}
    (ha : a0 + a1 + a2 = 0) (hb : b0 + b1 + b2 = 0) (hd : d0 + d1' + d2' = 0)
    (hT2 : aeval (T2 t) (C w * X 3 * X 4 * X 5 +
        (C a0 * X 0 + C a1 * X 1 + C a2 * X 2) * X 3 * X 4 +
        (C b0 * X 0 + C b1 * X 1 + C b2 * X 2) * X 3 * X 5 +
        (C d0 * X 0 + C d1' * X 1 + C d2' * X 2) * X 4 * X 5) =
      C c2 * (C w * X 3 * X 4 * X 5 +
        (C a0 * X 0 + C a1 * X 1 + C a2 * X 2) * X 3 * X 4 +
        (C b0 * X 0 + C b1 * X 1 + C b2 * X 2) * X 3 * X 5 +
        (C d0 * X 0 + C d1' * X 1 + C d2' * X 2) * X 4 * X 5))
    (hT3 : aeval (T3 t) (C w * X 3 * X 4 * X 5 +
        (C a0 * X 0 + C a1 * X 1 + C a2 * X 2) * X 3 * X 4 +
        (C b0 * X 0 + C b1 * X 1 + C b2 * X 2) * X 3 * X 5 +
        (C d0 * X 0 + C d1' * X 1 + C d2' * X 2) * X 4 * X 5) =
      C c3 * (C w * X 3 * X 4 * X 5 +
        (C a0 * X 0 + C a1 * X 1 + C a2 * X 2) * X 3 * X 4 +
        (C b0 * X 0 + C b1 * X 1 + C b2 * X 2) * X 3 * X 5 +
        (C d0 * X 0 + C d1' * X 1 + C d2' * X 2) * X 4 * X 5))
    (hT4 : aeval (T4 t) (C w * X 3 * X 4 * X 5 +
        (C a0 * X 0 + C a1 * X 1 + C a2 * X 2) * X 3 * X 4 +
        (C b0 * X 0 + C b1 * X 1 + C b2 * X 2) * X 3 * X 5 +
        (C d0 * X 0 + C d1' * X 1 + C d2' * X 2) * X 4 * X 5) =
      C c4 * (C w * X 3 * X 4 * X 5 +
        (C a0 * X 0 + C a1 * X 1 + C a2 * X 2) * X 3 * X 4 +
        (C b0 * X 0 + C b1 * X 1 + C b2 * X 2) * X 3 * X 5 +
        (C d0 * X 0 + C d1' * X 1 + C d2' * X 2) * X 4 * X 5)) :
    w = 0 ∧ a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ d0 = 0 ∧ d1' = 0 ∧ d2' = 0 := by
  have e2_b1 := congrArg (MvPolynomial.eval (![0, 0, 0, 1, 0, 1 - t] : Fin 6 → L)) hT2
  have e2_d2 := congrArg (MvPolynomial.eval (![0, 0, 0, 0, 1, 2 + t] : Fin 6 → L)) hT2
  rw [eval_aeval_T2] at e2_b1 e2_d2
  simp only [map_add, map_mul, eval_C, eval_X, t2Pt, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at e2_b1 e2_d2
  have hb1 : b1 = 0 := by linear_combination e2_b1
  have hd2 : d2' = 0 := by linear_combination e2_d2
  have hb0 : b0 = -b2 := by linear_combination hb - hb1
  have hd0 : d0 = -d1' := by linear_combination hd - hd2
  subst hb1 hd2 hb0 hd0
  have e2_110 := congrArg (MvPolynomial.eval (![0, 0, 0, 1, 1, 0] : Fin 6 → L)) hT2
  have e2_210 := congrArg (MvPolynomial.eval (![0, 0, 0, 2, 1, 0] : Fin 6 → L)) hT2
  have e3_101 := congrArg (MvPolynomial.eval (![0, 0, 0, 1, 0, 1] : Fin 6 → L)) hT3
  have e4_011 := congrArg (MvPolynomial.eval (![0, 0, 0, 0, 1, 1] : Fin 6 → L)) hT4
  rw [eval_aeval_T2] at e2_110 e2_210
  rw [eval_aeval_T3] at e3_101
  rw [eval_aeval_T4] at e4_011
  simp only [map_add, map_mul, eval_C, eval_X, t2Pt, t3Pt, t4Pt,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e2_110 e2_210 e3_101 e4_011
  have hS : w + b2 + d1' = 0 := by
    have h3 : (3 : L) * (w + b2 + d1') = 0 := by
      linear_combination e3_101 - 2 * e2_110 + e4_011
    exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
  have ha12 : a1 + a2 = 0 := by linear_combination e2_110 + hS
  have ha1 : a1 = 0 := by
    have h2 : (2 : L) * a1 = 0 := by linear_combination e2_210 - 2 * ha12 - 2 * (t - 1) * hS
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have ha2 : a2 = 0 := by linear_combination ha12 - ha1
  have ha0 : a0 = 0 := by linear_combination ha - ha1 - ha2
  have hw : w = -(b2 + d1') := by linear_combination hS
  subst ha0 ha1 ha2 hw
  have e2_d1_a := congrArg (MvPolynomial.eval (![0, 1, 0, 0, 1, 0] : Fin 6 → L)) hT2
  have e2_d1_b := congrArg (MvPolynomial.eval (![0, 1, 0, 0, 2, 0] : Fin 6 → L)) hT2
  have e3_b2_a := congrArg (MvPolynomial.eval (![0, 0, 1, 1, 0, 0] : Fin 6 → L)) hT3
  have e3_b2_b := congrArg (MvPolynomial.eval (![0, 0, 1, 1, 1, 0] : Fin 6 → L)) hT3
  have e4_b2_a := congrArg (MvPolynomial.eval (![0, 1, 0, 0, 1, 0] : Fin 6 → L)) hT4
  have e4_b2_b := congrArg (MvPolynomial.eval (![0, 2, 0, 0, 1, 0] : Fin 6 → L)) hT4
  have e3_d1_a := congrArg (MvPolynomial.eval (![0, 1, 0, 1, 0, 1] : Fin 6 → L)) hT3
  have e3_d1_b := congrArg (MvPolynomial.eval (![0, 2, 0, 1, 0, 1] : Fin 6 → L)) hT3
  rw [eval_aeval_T2] at e2_d1_a e2_d1_b
  rw [eval_aeval_T3] at e3_b2_a e3_b2_b e3_d1_a e3_d1_b
  rw [eval_aeval_T4] at e4_b2_a e4_b2_b
  simp only [map_add, map_mul, eval_C, eval_X, t2Pt, t3Pt, t4Pt,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e2_d1_a e2_d1_b e3_b2_a e3_b2_b e4_b2_a e4_b2_b e3_d1_a e3_d1_b
  have hb2_eq1 : (1 + t) ^ 2 * b2 = 0 := by linear_combination e3_b2_a - e3_b2_b
  have hb2_eq2 : t ^ 3 * b2 = 0 := by
    have h2 : (2 : L) * (t ^ 3 * b2) = 0 := by linear_combination 2 * e4_b2_a - e4_b2_b
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hb2 : b2 = 0 := by
    linear_combination (1 - 2 * t + 3 * t ^ 2) * hb2_eq1 - (4 + 3 * t) * hb2_eq2
  subst hb2
  have hd1_eq1 : (1 + t) ^ 2 * d1' = 0 := by
    have h2 : (2 : L) * ((1 + t) ^ 2 * d1') = 0 := by linear_combination 2 * e2_d1_a - e2_d1_b
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hd1_eq2 : t ^ 3 * d1' = 0 := by
    have h2 : (2 : L) * (t ^ 3 * d1') = 0 := by linear_combination e3_d1_b - 2 * e3_d1_a
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hd1 : d1' = 0 := by
    linear_combination (1 - 2 * t + 3 * t ^ 2) * hd1_eq1 - (4 + 3 * t) * hd1_eq2
  subst hd1
  simp

set_option maxHeartbeats 400000 in
/-- **Degree 2 rigidity** for all `t : L` (via `eval_aeval` point evaluations). -/
theorem eq_zero_deg2 {t c2 c3 c4 α β γ a0 a1 a2 b0 b1 b2 d0 d1' d2' : L}
    (ha : a0 + a1 + a2 = 0) (hb : b0 + b1 + b2 = 0) (hd : d0 + d1' + d2' = 0)
    (hT2 : aeval (T2 t) (C α * X 3 * X 4 + C β * X 3 * X 5 + C γ * X 4 * X 5 +
        (C a0 * X 0 + C a1 * X 1 + C a2 * X 2) * X 3 +
        (C b0 * X 0 + C b1 * X 1 + C b2 * X 2) * X 4 +
        (C d0 * X 0 + C d1' * X 1 + C d2' * X 2) * X 5) =
      C c2 * (C α * X 3 * X 4 + C β * X 3 * X 5 + C γ * X 4 * X 5 +
        (C a0 * X 0 + C a1 * X 1 + C a2 * X 2) * X 3 +
        (C b0 * X 0 + C b1 * X 1 + C b2 * X 2) * X 4 +
        (C d0 * X 0 + C d1' * X 1 + C d2' * X 2) * X 5))
    (hT3 : aeval (T3 t) (C α * X 3 * X 4 + C β * X 3 * X 5 + C γ * X 4 * X 5 +
        (C a0 * X 0 + C a1 * X 1 + C a2 * X 2) * X 3 +
        (C b0 * X 0 + C b1 * X 1 + C b2 * X 2) * X 4 +
        (C d0 * X 0 + C d1' * X 1 + C d2' * X 2) * X 5) =
      C c3 * (C α * X 3 * X 4 + C β * X 3 * X 5 + C γ * X 4 * X 5 +
        (C a0 * X 0 + C a1 * X 1 + C a2 * X 2) * X 3 +
        (C b0 * X 0 + C b1 * X 1 + C b2 * X 2) * X 4 +
        (C d0 * X 0 + C d1' * X 1 + C d2' * X 2) * X 5))
    (hT4 : aeval (T4 t) (C α * X 3 * X 4 + C β * X 3 * X 5 + C γ * X 4 * X 5 +
        (C a0 * X 0 + C a1 * X 1 + C a2 * X 2) * X 3 +
        (C b0 * X 0 + C b1 * X 1 + C b2 * X 2) * X 4 +
        (C d0 * X 0 + C d1' * X 1 + C d2' * X 2) * X 5) =
      C c4 * (C α * X 3 * X 4 + C β * X 3 * X 5 + C γ * X 4 * X 5 +
        (C a0 * X 0 + C a1 * X 1 + C a2 * X 2) * X 3 +
        (C b0 * X 0 + C b1 * X 1 + C b2 * X 2) * X 4 +
        (C d0 * X 0 + C d1' * X 1 + C d2' * X 2) * X 5)) :
    α = 0 ∧ β = 0 ∧ γ = 0 ∧ a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧
      b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ d0 = 0 ∧ d1' = 0 ∧ d2' = 0 := by
  have ha0_eq : a0 = -(a1 + a2) := by linear_combination ha
  have hb0_eq : b0 = -(b1 + b2) := by linear_combination hb
  have hd0_eq : d0 = -(d1' + d2') := by linear_combination hd
  subst ha0_eq hb0_eq hd0_eq
  have e2_p := congrArg (MvPolynomial.eval (![0, 0, 0, 1, 0, 0] : Fin 6 → L)) hT2
  have e2_q := congrArg (MvPolynomial.eval (![0, 0, 0, 0, 1, 0] : Fin 6 → L)) hT2
  have e3_r := congrArg (MvPolynomial.eval (![0, 0, 0, 0, 0, 1] : Fin 6 → L)) hT3
  have e4_q := congrArg (MvPolynomial.eval (![0, 0, 0, 0, 1, 0] : Fin 6 → L)) hT4
  have e3_a := congrArg (MvPolynomial.eval (![1, 0, 0, 0, 0, 0] : Fin 6 → L)) hT3
  have e4_b := congrArg (MvPolynomial.eval (![0, 1, 0, 0, 0, 0] : Fin 6 → L)) hT4
  have e3_c := congrArg (MvPolynomial.eval (![0, 0, 1, 0, 0, 0] : Fin 6 → L)) hT3
  have e3_cq := congrArg (MvPolynomial.eval (![0, 0, 1, 0, 1, 0] : Fin 6 → L)) hT3
  have e3_qr := congrArg (MvPolynomial.eval (![0, 0, 0, 0, 1, 1] : Fin 6 → L)) hT3
  have e4_pq := congrArg (MvPolynomial.eval (![0, 0, 0, 1, 1, 0] : Fin 6 → L)) hT4
  have e4_pr := congrArg (MvPolynomial.eval (![0, 0, 0, 1, 0, 1] : Fin 6 → L)) hT4
  rw [eval_aeval_T2] at e2_p e2_q
  rw [eval_aeval_T3] at e3_r e3_a e3_c e3_cq e3_qr
  rw [eval_aeval_T4] at e4_q e4_b e4_pq e4_pr
  simp only [map_add, map_mul, eval_C, eval_X, t2Pt, t3Pt, t4Pt,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_zero, zero_mul, add_zero, zero_add, mul_one] at e2_p e2_q e3_r e4_q e3_a e4_b e3_c e3_cq e3_qr e4_pq e4_pr
  have heq_a1_1 : a1 + t * (β + d1') = 0 := by linear_combination e2_p
  have heq_a1_2 : a1 - (1 + t) * (β + d1') = 0 := by linear_combination e4_q
  have heq_b2_1 : b2 - (1 + t) * (γ + d2') = 0 := by linear_combination e2_q
  have heq_b2_2 : b2 + (γ + d2') = 0 := by linear_combination e3_r
  have hd1_t2 : t ^ 2 * d1' = 0 := by linear_combination -e3_a
  have hd2_t3 : t ^ 3 * d2' = 0 := by linear_combination -e4_b
  by_cases ht0 : t = 0
  · subst ht0
    have ha1 : a1 = 0 := by linear_combination heq_a1_1
    have hβ : β = -d1' := by linear_combination -heq_a1_2 + ha1
    have hb2 : b2 = 0 := by
      have h2 : (2 : L) * b2 = 0 := by linear_combination heq_b2_1 + heq_b2_2
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hγ : γ = -d2' := by linear_combination heq_b2_2 - hb2
    subst ha1 hβ hb2 hγ
    have hd2 : d2' = 0 := by linear_combination -e3_cq
    subst hd2
    have hfin : ∀ (α b1 d1' a2 : L),
        aeval (T2 0) (C α * X 3 * X 4 + C (-d1') * X 3 * X 5 + C (-0) * X 4 * X 5 +
            (C (-(0 + a2)) * X 0 + C 0 * X 1 + C a2 * X 2) * X 3 +
            (C (-(b1 + 0)) * X 0 + C b1 * X 1 + C 0 * X 2) * X 4 +
            (C (-(d1' + 0)) * X 0 + C d1' * X 1 + C 0 * X 2) * X 5) =
          C c2 * (C α * X 3 * X 4 + C (-d1') * X 3 * X 5 + C (-0) * X 4 * X 5 +
            (C (-(0 + a2)) * X 0 + C 0 * X 1 + C a2 * X 2) * X 3 +
            (C (-(b1 + 0)) * X 0 + C b1 * X 1 + C 0 * X 2) * X 4 +
            (C (-(d1' + 0)) * X 0 + C d1' * X 1 + C 0 * X 2) * X 5) →
        aeval (T3 0) (C α * X 3 * X 4 + C (-d1') * X 3 * X 5 + C (-0) * X 4 * X 5 +
            (C (-(0 + a2)) * X 0 + C 0 * X 1 + C a2 * X 2) * X 3 +
            (C (-(b1 + 0)) * X 0 + C b1 * X 1 + C 0 * X 2) * X 4 +
            (C (-(d1' + 0)) * X 0 + C d1' * X 1 + C 0 * X 2) * X 5) =
          C c3 * (C α * X 3 * X 4 + C (-d1') * X 3 * X 5 + C (-0) * X 4 * X 5 +
            (C (-(0 + a2)) * X 0 + C 0 * X 1 + C a2 * X 2) * X 3 +
            (C (-(b1 + 0)) * X 0 + C b1 * X 1 + C 0 * X 2) * X 4 +
            (C (-(d1' + 0)) * X 0 + C d1' * X 1 + C 0 * X 2) * X 5) →
        α = 0 ∧ b1 = 0 ∧ d1' = 0 ∧ a2 = 0 := fun α b1 d1' a2 h2 h3 ↦ by
      have e3_bp := congrArg (MvPolynomial.eval (![0, 1, 0, 1, 0, 0] : Fin 6 → L)) h3
      have e3_pr := congrArg (MvPolynomial.eval (![0, 0, 0, 1, 0, 1] : Fin 6 → L)) h3
      have e3_ar := congrArg (MvPolynomial.eval (![1, 0, 0, 0, 0, 1] : Fin 6 → L)) h3
      have e2_bq := congrArg (MvPolynomial.eval (![0, 1, 0, 0, 1, 0] : Fin 6 → L)) h2
      have e2_br := congrArg (MvPolynomial.eval (![0, 1, 0, 0, 0, 1] : Fin 6 → L)) h2
      have e2_pq := congrArg (MvPolynomial.eval (![0, 0, 0, 1, 1, 0] : Fin 6 → L)) h2
      rw [eval_aeval_T3] at e3_bp e3_pr e3_ar
      rw [eval_aeval_T2] at e2_bq e2_br e2_pq
      simp only [map_add, map_mul, eval_C, eval_X, t2Pt, t3Pt,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_zero, zero_mul, add_zero, zero_add, mul_one] at e3_bp e3_pr e3_ar e2_bq e2_br e2_pq
      have ha2 : a2 = 0 := by linear_combination -e3_bp
      subst ha2
      have hα : α = -b1 := by linear_combination e3_pr - e3_ar
      subst hα
      have hb1 : b1 = d1' := by linear_combination e2_bq + e2_pq
      subst hb1
      have hb1_0 : b1 = 0 := by linear_combination e2_br - e2_bq
      subst hb1_0
      simp
    obtain ⟨hα, hb1, hd1, ha2⟩ := hfin α b1 d1' a2 hT2 hT3
    simp [hα, hb1, hd1, ha2]
  · have hd1 : d1' = 0 := (mul_eq_zero.mp hd1_t2).resolve_left (pow_ne_zero 2 ht0)
    have hd2 : d2' = 0 := (mul_eq_zero.mp hd2_t3).resolve_left (pow_ne_zero 3 ht0)
    subst hd1 hd2
    have hβ_t : (1 + 2 * t) * β = 0 := by linear_combination heq_a1_1 - heq_a1_2
    have hγ_t : (2 + t) * γ = 0 := by linear_combination heq_b2_2 - heq_b2_1
    have hγ : γ = 0 := by
      by_contra hγ0
      have ht2 : t = -2 := by
        have h1 := (mul_eq_zero.mp hγ_t).resolve_right hγ0
        linear_combination h1
      subst ht2
      have hβ0 : β = 0 := (mul_eq_zero.mp hβ_t).resolve_left (by norm_num)
      have hc3 : c3 = 1 := by
        have h1 : γ * (1 - c3) = 0 := by linear_combination e3_qr - heq_b2_2
        have h2 := (mul_eq_zero.mp h1).resolve_left hγ0
        linear_combination -h2
      rw [hc3] at e3_cq
      have hb2_0 : b2 = 0 := by linear_combination -e3_cq
      exact hγ0 (by linear_combination heq_b2_2 - hb2_0)
    subst hγ
    have hb2 : b2 = 0 := by linear_combination heq_b2_2
    subst hb2
    have hβ : β = 0 := by
      by_contra hβ0
      have hc4 : c4 = 0 := by
        have h1 : c4 * β = 0 := by linear_combination -e4_pr
        exact (mul_eq_zero.mp h1).resolve_right hβ0
      rw [hc4] at e4_pq
      have htβ : t * β = 0 := by linear_combination e4_pq - heq_a1_2
      exact hβ0 ((mul_eq_zero.mp htβ).resolve_left ht0)
    subst hβ
    have ha1 : a1 = 0 := by linear_combination heq_a1_1
    subst ha1
    have e3_bp := congrArg (MvPolynomial.eval (![0, 1, 0, 1, 0, 0] : Fin 6 → L)) hT3
    have e3_ar := congrArg (MvPolynomial.eval (![1, 0, 0, 0, 0, 1] : Fin 6 → L)) hT3
    have e3_pr := congrArg (MvPolynomial.eval (![0, 0, 0, 1, 0, 1] : Fin 6 → L)) hT3
    have e4_cq := congrArg (MvPolynomial.eval (![0, 0, 1, 0, 1, 0] : Fin 6 → L)) hT4
    rw [eval_aeval_T3] at e3_bp e3_ar e3_pr
    rw [eval_aeval_T4] at e4_cq
    simp only [map_add, map_mul, eval_C, eval_X, t3Pt, t4Pt,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, zero_mul, add_zero, zero_add, mul_one] at e3_bp e3_ar e3_pr e4_cq
    have hb1 : b1 = 0 := by
      have h1 : t * b1 = 0 := by linear_combination -e3_ar
      exact (mul_eq_zero.mp h1).resolve_left ht0
    subst hb1
    have hα_eq : α = -a2 := by linear_combination e3_pr
    subst hα_eq
    have ha2 : a2 = 0 := by
      by_cases ht1 : 1 + t = 0
      · have ht_neg1 : t = -1 := by linear_combination ht1
        subst ht_neg1
        linear_combination -e4_cq
      · have h1 : (1 + t) * a2 = 0 := by linear_combination -e3_bp
        exact (mul_eq_zero.mp h1).resolve_left ht1
    subst ha2
    simp

/-- **Master pure-pair transport rigidity theorem (§34.2–§34.3)**:
over any characteristic-zero field `L` and for ANY `t : L`, there is no nonzero squarefree
homogeneous polynomial `F : MvPolynomial (Fin 6) L` of degree `s ≥ 1` killed by
`∂_0 + ∂_1 + ∂_2` (and vanishing on `right = 0` when `s = 1`) that is projectively invariant
under `T2 t, T3 t, T4 t`. -/
theorem eq_zero_of_pair_transport_rigid {s : ℕ} (hs : 1 ≤ s) {t c2 c3 c4 : L}
    {F : MvPolynomial (Fin 6) L}
    (hdeg : ∀ i : Fin 6, F.degreeOf i ≤ 1)
    (hhom : F.IsHomogeneous s)
    (hpd : pderiv 0 F + pderiv 1 F + pderiv 2 F = 0)
    (hright0 : s = 1 →
      aeval (![X 0, X 1, X 2, 0, 0, 0] : Fin 6 → MvPolynomial (Fin 6) L) F = 0)
    (hT2 : aeval (T2 t) F = C c2 * F)
    (hT3 : aeval (T3 t) F = C c3 * F)
    (hT4 : aeval (T4 t) F = C c4 * F) :
    F = 0 := by
  by_cases hs5 : 5 ≤ s
  · exact eq_zero_of_deg_ge_five hs5 hdeg hhom hpd
  · have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
    rcases hs_cases with rfl | rfl | rfl | rfl
    · obtain ⟨δ, ε, ζ, hF⟩ := normalForm_deg1 hhom (hright0 rfl)
      rw [hF] at hT2 hT3 hT4 ⊢
      obtain ⟨hδ, hε, hζ⟩ := eq_zero_deg1 hT2 hT3 hT4
      simp [hδ, hε, hζ]
    · obtain ⟨α, β, γ, a0, a1, a2, b0, b1, b2, d0, d1', d2', ha, hb, hd, hF⟩ :=
        normalForm_deg2 hdeg hhom hpd
      rw [hF] at hT2 hT3 hT4 ⊢
      obtain ⟨hα, hβ, hγ, ha0, ha1, ha2, hb0, hb1, hb2, hd0, hd1, hd2⟩ :=
        eq_zero_deg2 ha hb hd hT2 hT3 hT4
      simp [hα, hβ, hγ, ha0, ha1, ha2, hb0, hb1, hb2, hd0, hd1, hd2]
    · obtain ⟨w, a0, a1, a2, b0, b1, b2, d0, d1', d2', ha, hb, hd, hF⟩ :=
        normalForm_deg3 hdeg hhom hpd
      rw [hF] at hT2 hT3 hT4 ⊢
      obtain ⟨hw, ha0, ha1, ha2, hb0, hb1, hb2, hd0, hd1, hd2⟩ :=
        eq_zero_deg3 ha hb hd hT2 hT3 hT4
      simp [hw, ha0, ha1, ha2, hb0, hb1, hb2, hd0, hd1, hd2]
    · obtain ⟨c0, c1, c2', hsum, hF⟩ := normalForm_deg4 hdeg hhom hpd
      rw [hF] at hT2 ⊢
      obtain ⟨hc0, hc1, hc2'⟩ := eq_zero_deg4 hsum hT2
      simp [hc0, hc1, hc2']

end Elimination

end
end IntegrableSystems.CubeType.O2ResidualWeightedBetaPairCert
