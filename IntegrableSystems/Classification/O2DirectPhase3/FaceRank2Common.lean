module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceRank2Base
public import IntegrableSystems.Classification.O2DirectPhase2.Phase2Main

/-!
# Phase 3 (`FaceRank2Common`): Shared Constant-Möbius & Separation Bridges for `FaceRankLE2`

Shared algebraic infrastructure for proving `FaceRankLE2 P → O2TriRankLE2 P` (covering all three
face splits `Face12RankLE2`, `Face23RankLE2`, `Face13RankLE2`):

1. **`o2TriRankLE2_of_zeroFirstOrderType`**: 2-line bridge from `(T0)` (`ZeroFirstOrderType P`) to
   `O2TriRankLE2 P` via `irrClass_of_zeroFirstOrderType` and `o2TriRankLE2_of_irrClass`.
2. **`faceSplit_coprime_nondeg`**: from `Irreducible P`, `PolyMA P`, `P.vars = Finset.univ`, and
   `P = A * C - B * D` on complementary 4-element faces `(loEmb, hiEmb)`, proves that the 4-variable
   restrictions `a, b, c, d : MvPolynomial (Fin 4) K` are nonzero, pairwise coprime (`IsRelPrime`),
   and have `pderivFrac j (toRat a / toRat b) ≠ 0` and `pderivFrac j (toRat d / toRat c) ≠ 0` for all `j : Fin 4`.
3. **`faceSplit_eq_const_mobius`**: lifts `exists_const_mobius_of_parallel_grad` (from `FaceRank2Base`)
   to an exact polynomial identity
   `C (p * s - q * r) * P = C κ * (A * (C p * B' - C r * A') - B * (C s * A' - C q * B'))`
   where `A' = rename hiEmb a`, `B' = rename hiEmb b`, and `κ ≠ 0`, so `Φ(hi c) = N(Φ(lo c))` on all
   8 cubes of the 4-cube!
4. **`edge2PairRankLE2_of_face12_slopes`**: if `Φ = toRat a / toRat b` has `Φ₁/Φ₃` independent of
   `(0, 2)` and `Φ₀/Φ₂` independent of `(1, 3)`, then `Edge2PairRankLE2 P`!
5. **`zeroFirstOrderType_of_face_separated_slopes`**: if `Φ_k / Φ_3 = c_k * f(u_k) / f(u_3)` for all
   `k : Fin 4` and the face-ratio `ρ` is constant, then `ZeroFirstOrderType P`!

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K]

private theorem degreeOf_eq_zero_of_notMem_vars {σ : Type*} [DecidableEq σ] {Q : MvPolynomial σ K}
    {v : σ} (h : v ∉ Q.vars) : Q.degreeOf v = 0 := by
  by_contra hnz
  exact h (mem_vars_iff_degreeOf_ne_zero.mpr hnz)

private theorem dvd_of_dvd_mul_relPrime {f D c d : MvPolynomial (Fin 4) K}
    (hrel : IsRelPrime c d) (hc : f ∣ D * c) (hd : f ∣ D * d) : f ∣ D := by
  classical
  by_cases hf0 : f = 0
  · subst hf0
    have hDc : D * c = 0 := zero_dvd_iff.mp hc
    have hDd : D * d = 0 := zero_dvd_iff.mp hd
    rcases mul_eq_zero.mp hDc with rfl | hc0
    · exact dvd_refl 0
    · rcases mul_eq_zero.mp hDd with rfl | hd0
      · exact dvd_refl 0
      · exfalso
        have hu : IsUnit (0 : MvPolynomial (Fin 4) K) := hrel (by rw [hc0]) (by rw [hd0])
        exact not_isUnit_zero hu
  · letI : GCDMonoid (MvPolynomial (Fin 4) K) := UniqueFactorizationMonoid.toGCDMonoid _
    let g := gcd f D
    obtain ⟨f', hf'⟩ := gcd_dvd_left f D
    obtain ⟨D', hD'⟩ := gcd_dvd_right f D
    have hg0 : g ≠ 0 := fun h0 ↦ hf0 (by rw [hf', show gcd f D = 0 from h0, zero_mul])
    have hrel_fD : IsRelPrime f' D' := fun r hrf hrD ↦ by
      have hgr : g * r ∣ g := dvd_gcd (hf' ▸ mul_dvd_mul_left g hrf) (hD' ▸ mul_dvd_mul_left g hrD)
      obtain ⟨w, hw⟩ := hgr
      exact isUnit_iff_exists_inv.mpr ⟨w, mul_left_cancel₀ hg0 (by linear_combination -hw)⟩
    have hf'_c : f' ∣ c := by
      obtain ⟨q, hq⟩ := hc
      refine hrel_fD.dvd_of_dvd_mul_left ⟨q, mul_left_cancel₀ hg0 ?_⟩
      change g * (D' * c) = g * (f' * q)
      have h1 : g * (D' * c) = (g * D') * c := by ring
      have h2 : g * (f' * q) = (g * f') * q := by ring
      rw [h1, h2, ← hD', ← hf']; exact hq
    have hf'_d : f' ∣ d := by
      obtain ⟨q, hq⟩ := hd
      refine hrel_fD.dvd_of_dvd_mul_left ⟨q, mul_left_cancel₀ hg0 ?_⟩
      change g * (D' * d) = g * (f' * q)
      have h1 : g * (D' * d) = (g * D') * d := by ring
      have h2 : g * (f' * q) = (g * f') * q := by ring
      rw [h1, h2, ← hD', ← hf']; exact hq
    obtain ⟨u, hu⟩ := (hrel hf'_c hf'_d).exists_right_inv
    refine ⟨u * D', ?_⟩
    calc D = g * D' := hD'
      _ = g * D' * 1 := (mul_one _).symm
      _ = g * D' * (f' * u) := by rw [hu]
      _ = (g * f') * (u * D') := by ring
      _ = f * (u * D') := by rw [← hf']

/-! ## §1. Direct Bridge from `ZeroFirstOrderType` to `O2TriRankLE2` -/

theorem o2TriRankLE2_of_zeroFirstOrderType [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (h0 : ZeroFirstOrderType P) :
    O2TriRankLE2 P :=
  o2TriRankLE2_of_irrClass hMA (irrClass_of_zeroFirstOrderType hirr hMA hvars hGA h0)

/-! ## §2. Nondegeneracy and Coprimality of 4-Variable Face Factors -/

/-- A multi-affine 4-variable polynomial `a, b` with `rename loEmb a * C - rename loEmb b * D = P`
for irreducible full-support `P` has `a ≠ 0`, `b ≠ 0`, `IsRelPrime a b`, and nonvanishing
`pderivFrac j (toRat a / toRat b)` for every `j : Fin 4`. -/
theorem faceSplit_nondeg_and_coprime
    {loEmb hiEmb : Fin 4 → Fin 8}
    (hlo_inj : Function.Injective loEmb) (hhi_inj : Function.Injective hiEmb)
    (hdisj : ∀ i j : Fin 4, loEmb i ≠ hiEmb j)
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ)
    {a b c d : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (hc : ∀ j : Fin 4, c.degreeOf j ≤ 1) (hd : ∀ j : Fin 4, d.degreeOf j ≤ 1)
    (hP : P = rename loEmb a * rename hiEmb c - rename loEmb b * rename hiEmb d) :
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
    IsRelPrime a b ∧ IsRelPrime c d ∧
    (∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0) ∧
    (∀ j : Fin 4, pderivFrac j (toRat d / toRat c) ≠ 0) := by
  have hP0 : P ≠ 0 := hirr.ne_zero
  have hlo_vars : ∀ q : MvPolynomial (Fin 4) K, ∀ j : Fin 4, hiEmb j ∉ (rename loEmb q).vars := by
    intro q j hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename loEmb q hmem)
    exact hdisj i j hi
  have hhi_vars : ∀ q : MvPolynomial (Fin 4) K, ∀ i : Fin 4, loEmb i ∉ (rename hiEmb q).vars := by
    intro q i hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (vars_rename hiEmb q hmem)
    exact hdisj i j hj.symm
  -- No non-unit polynomial in `loEmb` (or `hiEmb`) alone can divide `P`, since `P` is irreducible
  -- and depends on variables in the opposite face!
  have hnot_dvd_lo : ∀ g : MvPolynomial (Fin 4) K, rename loEmb g ∣ P → IsUnit g := by
    intro g ⟨Q, hQ⟩
    rcases hirr.isUnit_or_isUnit hQ with hunit | hunit
    · have hv := vars_eq_empty_of_isUnit hunit
      have hgv : g.vars = ∅ := by
        ext i; simp only [Finset.notMem_empty, iff_false]; intro hi
        have h1 : g.degreeOf i ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hi
        have h2 := degreeOf_rename_of_injective (p := g) hlo_inj i
        have h3 : (rename loEmb g).degreeOf (loEmb i) = 0 :=
          degreeOf_eq_zero_of_notMem_vars (by rw [hv]; exact Finset.notMem_empty _)
        omega
      have hgC : g = C (g.coeff 0) := by
        ext m; rw [coeff_C]; split_ifs with hm
        · subst hm; simp
        · by_contra hnz
          obtain ⟨v, hv'⟩ := Finsupp.support_nonempty_iff.mpr (Ne.symm hm)
          have hmem : v ∈ g.vars := (mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hnz, hv'⟩
          rw [hgv] at hmem; exact Finset.notMem_empty _ hmem
      have hg0 : g.coeff 0 ≠ 0 := fun h0 ↦ hP0 (by rw [hQ, hgC, h0, map_zero, map_zero, zero_mul])
      rw [hgC]; exact (isUnit_iff_ne_zero.mpr hg0).map C
    · exfalso
      have hvQ := vars_eq_empty_of_isUnit hunit
      have hQ0 : Q ≠ 0 := hunit.ne_zero
      have hQC : Q = C (Q.coeff 0) := eq_C_of_vars_empty hvQ
      have hQ0' : Q.coeff 0 ≠ 0 := fun h0 ↦ hQ0 (by rw [hQC, h0, map_zero])
      have hmem : hiEmb 0 ∈ P.vars := by rw [hvars]; exact Finset.mem_univ _
      rw [hQ, hQC, mul_comm, vars_C_mul_eq hQ0'] at hmem
      exact hlo_vars g 0 hmem
  have hnot_dvd_hi : ∀ g : MvPolynomial (Fin 4) K, rename hiEmb g ∣ P → IsUnit g := by
    intro g ⟨Q, hQ⟩
    rcases hirr.isUnit_or_isUnit hQ with hunit | hunit
    · have hv := vars_eq_empty_of_isUnit hunit
      have hgv : g.vars = ∅ := by
        ext i; simp only [Finset.notMem_empty, iff_false]; intro hi
        have h1 : g.degreeOf i ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hi
        have h2 := degreeOf_rename_of_injective (p := g) hhi_inj i
        have h3 : (rename hiEmb g).degreeOf (hiEmb i) = 0 :=
          degreeOf_eq_zero_of_notMem_vars (by rw [hv]; exact Finset.notMem_empty _)
        omega
      have hgC : g = C (g.coeff 0) := by
        ext m; rw [coeff_C]; split_ifs with hm
        · subst hm; simp
        · by_contra hnz
          obtain ⟨v, hv'⟩ := Finsupp.support_nonempty_iff.mpr (Ne.symm hm)
          have hmem : v ∈ g.vars := (mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hnz, hv'⟩
          rw [hgv] at hmem; exact Finset.notMem_empty _ hmem
      have hg0 : g.coeff 0 ≠ 0 := fun h0 ↦ hP0 (by rw [hQ, hgC, h0, map_zero, map_zero, zero_mul])
      rw [hgC]; exact (isUnit_iff_ne_zero.mpr hg0).map C
    · exfalso
      have hvQ := vars_eq_empty_of_isUnit hunit
      have hQ0 : Q ≠ 0 := hunit.ne_zero
      have hQC : Q = C (Q.coeff 0) := eq_C_of_vars_empty hvQ
      have hQ0' : Q.coeff 0 ≠ 0 := fun h0 ↦ hQ0 (by rw [hQC, h0, map_zero])
      have hmem : loEmb 0 ∈ P.vars := by rw [hvars]; exact Finset.mem_univ _
      rw [hQ, hQC, mul_comm, vars_C_mul_eq hQ0'] at hmem
      exact hhi_vars g 0 hmem
  have hrel_ab : IsRelPrime a b := fun g hga hgb ↦ by
    apply hnot_dvd_lo g
    rw [hP]
    exact dvd_sub (dvd_mul_of_dvd_left (map_dvd (rename loEmb) hga) _)
      (dvd_mul_of_dvd_left (map_dvd (rename loEmb) hgb) _)
  have hrel_cd : IsRelPrime c d := fun g hgc hgd ↦ by
    apply hnot_dvd_hi g
    rw [hP]
    exact dvd_sub (dvd_mul_of_dvd_right (map_dvd (rename hiEmb) hgc) _)
      (dvd_mul_of_dvd_right (map_dvd (rename hiEmb) hgd) _)
  -- None of `a, b, c, d` can be `0`: if e.g. `a = 0`, then `P = - rename loEmb b * rename hiEmb d`
  -- forces `b` or `d` to be a unit, contradicting `P.vars = univ` (the opposite face has 4 vars!).
  have hne_of_prod : ∀ (u v : MvPolynomial (Fin 4) K), P = rename loEmb u * rename hiEmb v → False := by
    intro u v hEq
    have hu : IsUnit u := hnot_dvd_lo u ⟨rename hiEmb v, hEq⟩
    have hv : IsUnit v := hnot_dvd_hi v ⟨rename loEmb u, by rw [mul_comm]; exact hEq⟩
    have hP_unit : IsUnit P := by
      rw [hEq]; exact (hu.map (rename loEmb)).mul (hv.map (rename hiEmb))
    exact hirr.not_isUnit hP_unit
  have ha0 : a ≠ 0 := fun h ↦ hne_of_prod (-b) d (by rw [hP, h, map_zero, zero_mul, zero_sub, map_neg, neg_mul])
  have hb0 : b ≠ 0 := fun h ↦ hne_of_prod a c (by rw [hP, h, map_zero, zero_mul, sub_zero])
  have hc0 : c ≠ 0 := fun h ↦ hne_of_prod (-b) d (by rw [hP, h, map_zero, mul_zero, zero_sub, map_neg, neg_mul])
  have hd0 : d ≠ 0 := fun h ↦ hne_of_prod a c (by rw [hP, h, map_zero, mul_zero, sub_zero])
  -- Nonvanishing of `pderivFrac j (toRat a / toRat b)`:
  -- If `pderiv j a * b = a * pderiv j b`, then since `IsRelPrime a b` and `a, b` have deg ≤ 1 in `j`:
  -- Wait: `a = a1 * X j + a0`, `b = b1 * X j + b0`; `a1 * b0 = b1 * a0`.
  -- Plug into `P`: `b1 * P = rename loEmb (b1 * a - a1 * b) * rename hiEmb c`... even cleaner:
  -- `toRat (rename loEmb a) * toRat (rename hiEmb c) - toRat (rename loEmb b) * toRat (rename hiEmb d) = toRat P`
  -- Notice `pderiv (loEmb j) P = rename loEmb (pderiv j a) * rename hiEmb c - rename loEmb (pderiv j b) * rename hiEmb d`!
  -- Multiply by `rename loEmb b`:
  -- `rename loEmb b * pderiv (loEmb j) P = rename loEmb (pderiv j b) * P` (using `pderiv j a * b = a * pderiv j b`)!
  -- Since `loEmb j ∉ (rename loEmb (pderiv j b)).vars`, compare `degreeOf (loEmb j)` on both sides:
  -- `deg(b) + deg(pderiv P) = deg(pderiv b) + deg(P) = 0 + 1 = 1`, while `deg(pderiv P) = 0`, so `deg(b) = 1`
  -- AND `pderiv (loEmb j) P = 0` or `rename loEmb b ∣ P` (if `pderiv j b ≠ 0`, `deg(b) = 1` so `b` is NOT a unit,
  -- wait: `b * pderiv P = pderiv b * P` with `P` irreducible! Since `b` has `vars ⊆ lo`, `¬ P ∣ b`, so `P ∣ pderiv P`,
  -- impossible since `pderiv P ≠ 0` and `deg(pderiv P) = 0 < 1 = deg(P)`!!)!
  have hpd_ab : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0 := by
    intro j h0
    rw [pderivFrac_div_toRat j a b hb0, div_eq_zero_iff] at h0
    have hnum0 : pderiv j a * b - a * pderiv j b = 0 := by
      have h1 := h0.resolve_right (pow_ne_zero 2 (toRat_ne_zero_iff.mpr hb0))
      rw [← toRat_mul, ← toRat_mul, ← toRat_sub, toRat_eq_zero_iff] at h1
      exact h1
    have hpd_ren : ∀ q : MvPolynomial (Fin 4) K,
        pderiv (loEmb j) (rename loEmb q) = rename loEmb (pderiv j q) := fun q ↦ by
      induction q using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i ih =>
        simp only [map_mul, rename_X, Derivation.leibniz, smul_eq_mul, ih, pderiv_X, Pi.single_apply,
          map_add]
        have hiff : loEmb i = loEmb j ↔ i = j := hlo_inj.eq_iff
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, mt hiff.mp hij]
    have hpd_hi0 : ∀ q : MvPolynomial (Fin 4) K, pderiv (loEmb j) (rename hiEmb q) = 0 := fun q ↦
      pderiv_eq_zero_of_notMem_vars (hhi_vars q j)
    have hpdP : pderiv (loEmb j) P =
        rename loEmb (pderiv j a) * rename hiEmb c - rename loEmb (pderiv j b) * rename hiEmb d := by
      rw [hP, map_sub, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        hpd_ren a, hpd_ren b, hpd_hi0 c, hpd_hi0 d]
      ring
    have hmul : rename loEmb b * pderiv (loEmb j) P = rename loEmb (pderiv j b) * P := by
      have hnum' : rename loEmb (pderiv j a * b - a * pderiv j b) = 0 := by rw [hnum0, map_zero]
      simp only [map_sub, map_mul] at hnum'
      rw [hpdP, hP]; linear_combination rename hiEmb c * hnum'
    have hpdP_ne : pderiv (loEmb j) P ≠ 0 := by
      intro hzero
      have hmem : loEmb j ∈ P.vars := by rw [hvars]; exact Finset.mem_univ _
      have hdeg1 : P.degreeOf (loEmb j) = 1 := degreeOf_eq_one_of_mem_vars hMA hmem
      have hsplit := eq_pderiv_mul_X_add_of_deg_le_one (hMA (loEmb j))
      rw [hzero, zero_mul, zero_add] at hsplit
      exact notMem_vars_evalVarZero (loEmb j) P (hsplit ▸ hmem)
    have hP_dvd : P ∣ rename loEmb b * pderiv (loEmb j) P := ⟨rename loEmb (pderiv j b), by rw [hmul, mul_comm]⟩
    rcases hirr.prime.dvd_or_dvd hP_dvd with hPb | hPpd
    · -- `P ∣ rename loEmb b`, impossible since `hiEmb 0 ∈ P.vars` and `hiEmb 0 ∉ (rename loEmb b).vars`!
      obtain ⟨Q, hQ⟩ := hPb
      have hQ0 : Q ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hQ
        exact hb0 (rename_injective loEmb hlo_inj (by rw [hQ, map_zero]))
      have hdeg_b : (rename loEmb b).degreeOf (hiEmb 0) = 0 :=
        degreeOf_eq_zero_of_notMem_vars (hlo_vars b 0)
      have hdeg_P : P.degreeOf (hiEmb 0) = 1 :=
        degreeOf_eq_one_of_mem_vars hMA (by rw [hvars]; exact Finset.mem_univ _)
      have := congrArg (degreeOf (hiEmb 0)) hQ
      rw [degreeOf_mul_eq_add hP0 hQ0, hdeg_b, hdeg_P] at this
      omega
    · -- `P ∣ pderiv (loEmb j) P`, impossible since `deg_{loEmb j}(pderiv P) = 0 < 1 = deg_{loEmb j}(P)`!
      obtain ⟨Q, hQ⟩ := hPpd
      have hQ0 : Q ≠ 0 := fun h0 ↦ hpdP_ne (by rw [hQ, h0, mul_zero])
      have hdeg_pd : (pderiv (loEmb j) P).degreeOf (loEmb j) = 0 :=
        degreeOf_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_deg_le_one (hMA (loEmb j)))
      have hdeg_P : P.degreeOf (loEmb j) = 1 :=
        degreeOf_eq_one_of_mem_vars hMA (by rw [hvars]; exact Finset.mem_univ _)
      have := congrArg (degreeOf (loEmb j)) hQ
      rw [degreeOf_mul_eq_add hP0 hQ0, hdeg_pd, hdeg_P] at this
      omega
  have hpd_cd : ∀ j : Fin 4, pderivFrac j (toRat d / toRat c) ≠ 0 := by
    intro j h0
    rw [pderivFrac_div_toRat j d c hc0, div_eq_zero_iff] at h0
    have hnum0 : pderiv j d * c - d * pderiv j c = 0 := by
      have h1 := h0.resolve_right (pow_ne_zero 2 (toRat_ne_zero_iff.mpr hc0))
      rw [← toRat_mul, ← toRat_mul, ← toRat_sub, toRat_eq_zero_iff] at h1
      exact h1
    have hpd_ren : ∀ q : MvPolynomial (Fin 4) K,
        pderiv (hiEmb j) (rename hiEmb q) = rename hiEmb (pderiv j q) := fun q ↦ by
      induction q using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i ih =>
        simp only [map_mul, rename_X, Derivation.leibniz, smul_eq_mul, ih, pderiv_X, Pi.single_apply,
          map_add]
        have hiff : hiEmb i = hiEmb j ↔ i = j := hhi_inj.eq_iff
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, mt hiff.mp hij]
    have hpd_lo0 : ∀ q : MvPolynomial (Fin 4) K, pderiv (hiEmb j) (rename loEmb q) = 0 := fun q ↦
      pderiv_eq_zero_of_notMem_vars (hlo_vars q j)
    have hpdP : pderiv (hiEmb j) P =
        rename loEmb a * rename hiEmb (pderiv j c) - rename loEmb b * rename hiEmb (pderiv j d) := by
      rw [hP, map_sub, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        hpd_ren c, hpd_ren d, hpd_lo0 a, hpd_lo0 b]
      ring
    have hmul : rename hiEmb c * pderiv (hiEmb j) P = rename hiEmb (pderiv j c) * P := by
      have hnum' : rename hiEmb (pderiv j d * c - d * pderiv j c) = 0 := by rw [hnum0, map_zero]
      simp only [map_sub, map_mul] at hnum'
      rw [hpdP, hP]; linear_combination -rename loEmb b * hnum'
    have hpdP_ne : pderiv (hiEmb j) P ≠ 0 := by
      intro hzero
      have hmem : hiEmb j ∈ P.vars := by rw [hvars]; exact Finset.mem_univ _
      have hdeg1 : P.degreeOf (hiEmb j) = 1 := degreeOf_eq_one_of_mem_vars hMA hmem
      have hsplit := eq_pderiv_mul_X_add_of_deg_le_one (hMA (hiEmb j))
      rw [hzero, zero_mul, zero_add] at hsplit
      exact notMem_vars_evalVarZero (hiEmb j) P (hsplit ▸ hmem)
    have hP_dvd : P ∣ rename hiEmb c * pderiv (hiEmb j) P := ⟨rename hiEmb (pderiv j c), by rw [hmul, mul_comm]⟩
    rcases hirr.prime.dvd_or_dvd hP_dvd with hPc | hPpd
    · obtain ⟨Q, hQ⟩ := hPc
      have hQ0 : Q ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hQ
        exact hc0 (rename_injective hiEmb hhi_inj (by rw [hQ, map_zero]))
      have hdeg_c : (rename hiEmb c).degreeOf (loEmb 0) = 0 :=
        degreeOf_eq_zero_of_notMem_vars (hhi_vars c 0)
      have hdeg_P : P.degreeOf (loEmb 0) = 1 :=
        degreeOf_eq_one_of_mem_vars hMA (by rw [hvars]; exact Finset.mem_univ _)
      have := congrArg (degreeOf (loEmb 0)) hQ
      rw [degreeOf_mul_eq_add hP0 hQ0, hdeg_c, hdeg_P] at this
      omega
    · obtain ⟨Q, hQ⟩ := hPpd
      have hQ0 : Q ≠ 0 := fun h0 ↦ hpdP_ne (by rw [hQ, h0, mul_zero])
      have hdeg_pd : (pderiv (hiEmb j) P).degreeOf (hiEmb j) = 0 :=
        degreeOf_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_deg_le_one (hMA (hiEmb j)))
      have hdeg_P : P.degreeOf (hiEmb j) = 1 :=
        degreeOf_eq_one_of_mem_vars hMA (by rw [hvars]; exact Finset.mem_univ _)
      have := congrArg (degreeOf (hiEmb j)) hQ
      rw [degreeOf_mul_eq_add hP0 hQ0, hdeg_pd, hdeg_P] at this
      omega
  exact ⟨ha0, hb0, hc0, hd0, hrel_ab, hrel_cd, hpd_ab, hpd_cd⟩

/-! ## §3. Exact Polynomial Form of Constant-Möbius Face Coupling -/

/-- If `a, b` are coprime, `c, d` are coprime, and `a * (r*d + s*c) = b * (p*d + q*c)` with
`p*s - q*r ≠ 0`, then there exists `κ ≠ 0` such that `p*d + q*c = C κ * a` and
`r*d + s*c = C κ * b`, hence
`C (p*s - q*r) * (rename loEmb a * rename hiEmb c - rename loEmb b * rename hiEmb d) =
 C κ * (rename loEmb a * (C p * rename hiEmb b - C r * rename hiEmb a) -
        rename loEmb b * (C s * rename hiEmb a - C q * rename hiEmb b))`! -/
theorem faceSplit_mobius_poly_eq
    {loEmb hiEmb : Fin 4 → Fin 8}
    {a b c d : MvPolynomial (Fin 4) K}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hrel_ab : IsRelPrime a b) (hrel_cd : IsRelPrime c d)
    {p q r s : K} (hdet : p * s - q * r ≠ 0)
    (hmob : toRat a * (toRat (C r) * toRat d + toRat (C s) * toRat c) =
            toRat b * (toRat (C p) * toRat d + toRat (C q) * toRat c)) :
    ∃ κ : K, κ ≠ 0 ∧
      C (p * s - q * r) * (rename loEmb a * rename hiEmb c - rename loEmb b * rename hiEmb d) =
      C κ * (rename loEmb a * (C p * rename hiEmb b - C r * rename hiEmb a) -
             rename loEmb b * (C s * rename hiEmb a - C q * rename hiEmb b)) := by
  have halg : a * (C r * d + C s * c) = b * (C p * d + C q * c) := by
    apply toRat_injective
    simpa only [toRat_mul, toRat_add] using hmob
  have ha_dvd : a ∣ C p * d + C q * c :=
    hrel_ab.dvd_of_dvd_mul_left ⟨C r * d + C s * c, by rw [← halg]⟩
  obtain ⟨u, hu⟩ := ha_dvd
  have hv : C r * d + C s * c = u * b := by
    refine mul_left_cancel₀ ha0 ?_
    rw [halg, hu]; ring
  -- Show `IsUnit u` since `u` divides BOTH `C p * d + C q * c` and `C r * d + C s * c`, hence both `c` and `d`!
  have hu_c : u ∣ c := by
    have h1 : C (p * s - q * r) * c = C p * (C r * d + C s * c) - C r * (C p * d + C q * c) := by
      simp only [map_sub, map_mul]; ring
    have h2 : u ∣ C (p * s - q * r) * c := by
      rw [h1, hu, hv]
      exact dvd_sub (dvd_mul_of_dvd_right ⟨b, by ring⟩ _) (dvd_mul_of_dvd_right ⟨a, by ring⟩ _)
    obtain ⟨w, hw⟩ := h2
    refine ⟨C (p * s - q * r)⁻¹ * w, ?_⟩
    have h3 := congrArg (C (p * s - q * r)⁻¹ * ·) hw
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hdet, C_1, one_mul] at h3
    rw [h3]; ring
  have hu_d : u ∣ d := by
    have h1 : C (p * s - q * r) * d = C s * (C p * d + C q * c) - C q * (C r * d + C s * c) := by
      simp only [map_sub, map_mul]; ring
    have h2 : u ∣ C (p * s - q * r) * d := by
      rw [h1, hu, hv]
      exact dvd_sub (dvd_mul_of_dvd_right ⟨a, by ring⟩ _) (dvd_mul_of_dvd_right ⟨b, by ring⟩ _)
    obtain ⟨w, hw⟩ := h2
    refine ⟨C (p * s - q * r)⁻¹ * w, ?_⟩
    have h3 := congrArg (C (p * s - q * r)⁻¹ * ·) hw
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hdet, C_1, one_mul] at h3
    rw [h3]; ring
  have hu_unit : IsUnit u := hrel_cd hu_c hu_d
  have hu_vars : u.vars = ∅ := by
    obtain ⟨w, hw⟩ := hu_unit.exists_right_inv
    have hu0 : u ≠ 0 := hu_unit.ne_zero
    have hw0 : w ≠ 0 := fun h ↦ by rw [h, mul_zero] at hw; exact zero_ne_one hw
    ext j; simp only [Finset.notMem_empty, iff_false]; intro hj
    have h1 : u.degreeOf j ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hj
    have h2 := congrArg (degreeOf j) hw
    rw [degreeOf_mul_eq_add hu0 hw0, degreeOf_one] at h2
    omega
  have huC : u = C (u.coeff 0) := by
    ext m; rw [coeff_C]; split_ifs with hm
    · subst hm; simp
    · by_contra hnz
      obtain ⟨v, hv'⟩ := Finsupp.support_nonempty_iff.mpr (Ne.symm hm)
      have hmem : v ∈ u.vars := (mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hnz, hv'⟩
      rw [hu_vars] at hmem; exact Finset.notMem_empty _ hmem
  have hκ0 : u.coeff 0 ≠ 0 := fun h0 ↦ hu_unit.ne_zero (by rw [huC, h0, map_zero])
  refine ⟨u.coeff 0, hκ0, ?_⟩
  have hc_eq : C (p * s - q * r) * c = C (u.coeff 0) * (C p * b - C r * a) := by
    have h1 : C (p * s - q * r) * c = C p * (C r * d + C s * c) - C r * (C p * d + C q * c) := by
      simp only [map_sub, map_mul]; ring
    linear_combination h1 + C p * hv - C r * hu + (C p * b - C r * a) * huC
  have hd_eq : C (p * s - q * r) * d = C (u.coeff 0) * (C s * a - C q * b) := by
    have h1 : C (p * s - q * r) * d = C s * (C p * d + C q * c) - C q * (C r * d + C s * c) := by
      simp only [map_sub, map_mul]; ring
    linear_combination h1 + C s * hu - C q * hv + (C s * a - C q * b) * huC
  have hc_ren := congrArg (rename hiEmb) hc_eq
  have hd_ren := congrArg (rename hiEmb) hd_eq
  simp only [map_mul, map_sub, rename_C] at hc_ren hd_ren
  simp only [map_sub, map_mul]
  linear_combination rename loEmb a * hc_ren - rename loEmb b * hd_ren

/-! ## §4. Two-Pair Separation of `Φ(u0, u1, u2, u3)` ⟹ `Edge2PairRankLE2 P` -/

/-- Pick a point `(c0, c2) ∈ K²` where a nonzero 4-variable polynomial `Q(u0, u1, u2, u3)` stays
nonzero as a polynomial in `(u1, u3)`! -/
theorem exists_spec02_ne_zero [Infinite K] {Q : MvPolynomial (Fin 4) K} (hQ : Q ≠ 0) :
    ∃ c0 c2 : K, aeval (![C c0, X 1, C c2, X 3] : Fin 4 → MvPolynomial (Fin 4) K) Q ≠ 0 := by
  by_contra h
  push Not at h
  apply hQ
  rw [MvPolynomial.funext_iff]
  intro x
  have h0 := congrArg (MvPolynomial.eval x) (h (x 0) (x 2))
  rw [eval_aeval_eq, map_zero] at h0
  have heq : (fun s : Fin 4 ↦ MvPolynomial.eval x ((![C (x 0), X 1, C (x 2), X 3] : Fin 4 → MvPolynomial (Fin 4) K) s)) = x := by
    funext s; fin_cases s <;> simp
  rwa [heq] at h0

/-- Pick a point `(c1, c3) ∈ K²` where a nonzero 4-variable polynomial `Q(u0, u1, u2, u3)` stays
nonzero as a polynomial in `(u0, u2)`! -/
theorem exists_spec13_ne_zero [Infinite K] {Q : MvPolynomial (Fin 4) K} (hQ : Q ≠ 0) :
    ∃ c1 c3 : K, aeval (![X 0, C c1, X 2, C c3] : Fin 4 → MvPolynomial (Fin 4) K) Q ≠ 0 := by
  by_contra h
  push Not at h
  apply hQ
  rw [MvPolynomial.funext_iff]
  intro x
  have h0 := congrArg (MvPolynomial.eval x) (h (x 1) (x 3))
  rw [eval_aeval_eq, map_zero] at h0
  have heq : (fun s : Fin 4 ↦ MvPolynomial.eval x ((![X 0, C (x 1), X 2, C (x 3)] : Fin 4 → MvPolynomial (Fin 4) K) s)) = x := by
    funext s; fin_cases s <;> simp
  rwa [heq] at h0

/-- Specializing `(u0, u2) ↦ (c0, c2)` preserves degree `≤ 1` and eliminates variables `{0, 2}`. -/
private theorem spec02_props (c0 c2 : K) {Q : MvPolynomial (Fin 4) K}
    (hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1) :
    (∀ j : Fin 4, (aeval (![C c0, X 1, C c2, X 3] : Fin 4 → MvPolynomial (Fin 4) K) Q).degreeOf j ≤ 1) ∧
    (aeval (![C c0, X 1, C c2, X 3] : Fin 4 → MvPolynomial (Fin 4) K) Q).vars ⊆ {1, 3} := by
  let f : Fin 4 → MvPolynomial (Fin 4) K := ![C c0, X 1, C c2, X 3]
  have hvars : (aeval f Q).vars ⊆ {1, 3} := by
    have haux : ∀ R : MvPolynomial (Fin 4) K, (aeval f R).vars ⊆ {1, 3} := fun R ↦ by
      induction R using MvPolynomial.induction_on with
      | C r => rw [aeval_C]; simp [vars_C]
      | add p q hp hq => rw [map_add]; exact (vars_add_subset _ _).trans (Finset.union_subset hp hq)
      | mul_X p j ih =>
        rw [map_mul, aeval_X]
        refine (vars_mul _ _).trans (Finset.union_subset ih ?_)
        fin_cases j <;> simp [f, vars_C, vars_X]
    exact haux Q
  refine ⟨fun j ↦ ?_, hvars⟩
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  by_cases hj : j = 1 ∨ j = 3
  · by_contra hgt; push Not at hgt
    have hcoeff0 : (aeval f Q).coeff m = 0 := by
      rw [as_sum Q, map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [aeval_monomial, Finsupp.prod]
      have hdeg_le : n j ≤ 1 :=
        (degreeOf_eq_sup j Q ▸ Finset.le_sup (f := fun d : Fin 4 →₀ ℕ ↦ d j) hn).trans (hQ j)
      have hmon_deg : (C (Q.coeff n) * ∏ i ∈ n.support, f i ^ n i).degreeOf j ≤ n j := by
        refine (degreeOf_mul_le j _ _).trans ?_
        rw [degreeOf_C, zero_add]
        have hprod : ∀ S : Finset (Fin 4),
            (∏ i ∈ S, f i ^ n i).degreeOf j ≤ ∑ i ∈ S, (if i = j then n i else 0) := by
          intro S; induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha]
            refine (degreeOf_mul_le j _ _).trans (Nat.add_le_add ?_ ih)
            refine (degreeOf_pow_le j _ _).trans ?_
            fin_cases a <;> rcases hj with rfl | rfl <;> simp [f, degreeOf_C, degreeOf_X]
        refine (hprod n.support).trans ?_
        by_cases hjn : j ∈ n.support
        · rw [Finset.sum_ite_eq' n.support j, if_pos hjn]
        · rw [Finset.sum_ite_eq' n.support j, if_neg hjn]; omega
      by_contra hnz
      have hle : m j ≤ (C (Q.coeff n) * ∏ i ∈ n.support, f i ^ n i : MvPolynomial (Fin 4) K).degreeOf j :=
        degreeOf_eq_sup j (C (Q.coeff n) * ∏ i ∈ n.support, f i ^ n i) ▸
          Finset.le_sup (f := fun d : Fin 4 →₀ ℕ ↦ d j) (mem_support_iff.mpr hnz)
      omega
    exact mem_support_iff.mp hm hcoeff0
  · have hnot : j ∉ (aeval f Q).vars := fun h ↦ hj (by simpa using hvars h)
    have h0 := degreeOf_eq_zero_of_notMem_vars hnot
    have hle : m j ≤ (aeval f Q).degreeOf j :=
      degreeOf_eq_sup j (aeval f Q) ▸ Finset.le_sup (f := fun d : Fin 4 →₀ ℕ ↦ d j) hm
    omega

/-- Specializing `(u1, u3) ↦ (c1, c3)` preserves degree `≤ 1` and eliminates variables `{1, 3}`. -/
private theorem spec13_props (c1 c3 : K) {Q : MvPolynomial (Fin 4) K}
    (hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1) :
    (∀ j : Fin 4, (aeval (![X 0, C c1, X 2, C c3] : Fin 4 → MvPolynomial (Fin 4) K) Q).degreeOf j ≤ 1) ∧
    (aeval (![X 0, C c1, X 2, C c3] : Fin 4 → MvPolynomial (Fin 4) K) Q).vars ⊆ {0, 2} := by
  let f : Fin 4 → MvPolynomial (Fin 4) K := ![X 0, C c1, X 2, C c3]
  have hvars : (aeval f Q).vars ⊆ {0, 2} := by
    have haux : ∀ R : MvPolynomial (Fin 4) K, (aeval f R).vars ⊆ {0, 2} := fun R ↦ by
      induction R using MvPolynomial.induction_on with
      | C r => rw [aeval_C]; simp [vars_C]
      | add p q hp hq => rw [map_add]; exact (vars_add_subset _ _).trans (Finset.union_subset hp hq)
      | mul_X p j ih =>
        rw [map_mul, aeval_X]
        refine (vars_mul _ _).trans (Finset.union_subset ih ?_)
        fin_cases j <;> simp [f, vars_C, vars_X]
    exact haux Q
  refine ⟨fun j ↦ ?_, hvars⟩
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  by_cases hj : j = 0 ∨ j = 2
  · by_contra hgt; push Not at hgt
    have hcoeff0 : (aeval f Q).coeff m = 0 := by
      rw [as_sum Q, map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [aeval_monomial, Finsupp.prod]
      have hdeg_le : n j ≤ 1 :=
        (degreeOf_eq_sup j Q ▸ Finset.le_sup (f := fun d : Fin 4 →₀ ℕ ↦ d j) hn).trans (hQ j)
      have hmon_deg : (C (Q.coeff n) * ∏ i ∈ n.support, f i ^ n i).degreeOf j ≤ n j := by
        refine (degreeOf_mul_le j _ _).trans ?_
        rw [degreeOf_C, zero_add]
        have hprod : ∀ S : Finset (Fin 4),
            (∏ i ∈ S, f i ^ n i).degreeOf j ≤ ∑ i ∈ S, (if i = j then n i else 0) := by
          intro S; induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha]
            refine (degreeOf_mul_le j _ _).trans (Nat.add_le_add ?_ ih)
            refine (degreeOf_pow_le j _ _).trans ?_
            fin_cases a <;> rcases hj with rfl | rfl <;> simp [f, degreeOf_C, degreeOf_X]
        refine (hprod n.support).trans ?_
        by_cases hjn : j ∈ n.support
        · rw [Finset.sum_ite_eq' n.support j, if_pos hjn]
        · rw [Finset.sum_ite_eq' n.support j, if_neg hjn]; omega
      by_contra hnz
      have hle : m j ≤ (C (Q.coeff n) * ∏ i ∈ n.support, f i ^ n i : MvPolynomial (Fin 4) K).degreeOf j :=
        degreeOf_eq_sup j (C (Q.coeff n) * ∏ i ∈ n.support, f i ^ n i) ▸
          Finset.le_sup (f := fun d : Fin 4 →₀ ℕ ↦ d j) (mem_support_iff.mpr hnz)
      omega
    exact mem_support_iff.mp hm hcoeff0
  · have hnot : j ∉ (aeval f Q).vars := fun h ↦ hj (by simpa using hvars h)
    have h0 := degreeOf_eq_zero_of_notMem_vars hnot
    have hle : m j ≤ (aeval f Q).degreeOf j :=
      degreeOf_eq_sup j (aeval f Q) ▸ Finset.le_sup (f := fun d : Fin 4 →₀ ℕ ↦ d j) hm
    omega

set_option maxHeartbeats 800000 in
/-- **One-sided separation theorem**: if `a, b : MvPolynomial (Fin 4) K` are multi-affine,
coprime, with `pderivFrac 3 (toRat a / toRat b) ≠ 0`, and `q := Φ₁ / Φ₃` is independent of
`(0, 2)` (`pderivFrac 0 q = 0 ∧ pderivFrac 2 q = 0`), then there exist multi-affine `c0, d0 ∈ K[u1, u3]`
and two specialization points `(x1, x3), (y1, y3) ∈ K²` with invertible `2×2` evaluation matrix
such that `a` and `b` lie in the `K[u0, u2]`-span of `{c0, d0}`, with coefficients given explicitly
as `K`-linear combinations of `aeval ![X 0, C x1, X 2, C x3]` and `aeval ![X 0, C y1, X 2, C y3]`! -/
theorem sep_one_pair_of_slope [CharZero K]
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hrel : IsRelPrime a b)
    (hpd3 : pderivFrac 3 (toRat a / toRat b) ≠ 0)
    (hq0 : pderivFrac 0 (pderivFrac 1 (toRat a / toRat b) / pderivFrac 3 (toRat a / toRat b)) = 0)
    (hq2 : pderivFrac 2 (pderivFrac 1 (toRat a / toRat b) / pderivFrac 3 (toRat a / toRat b)) = 0) :
    ∃ (c0 d0 : MvPolynomial (Fin 4) K) (x1 x3 y1 y3 k11 k12 k21 k22 : K),
      (∀ j : Fin 4, c0.degreeOf j ≤ 1) ∧ (∀ j : Fin 4, d0.degreeOf j ≤ 1) ∧
      c0.vars ⊆ {1, 3} ∧ d0.vars ⊆ {1, 3} ∧
      a = (C k11 * aeval (![X 0, C x1, X 2, C x3] : Fin 4 → MvPolynomial (Fin 4) K) a +
           C k12 * aeval (![X 0, C y1, X 2, C y3] : Fin 4 → MvPolynomial (Fin 4) K) a) * d0 +
          (C k21 * aeval (![X 0, C x1, X 2, C x3] : Fin 4 → MvPolynomial (Fin 4) K) a +
           C k22 * aeval (![X 0, C y1, X 2, C y3] : Fin 4 → MvPolynomial (Fin 4) K) a) * c0 ∧
      b = (C k11 * aeval (![X 0, C x1, X 2, C x3] : Fin 4 → MvPolynomial (Fin 4) K) b +
           C k12 * aeval (![X 0, C y1, X 2, C y3] : Fin 4 → MvPolynomial (Fin 4) K) b) * d0 +
          (C k21 * aeval (![X 0, C x1, X 2, C x3] : Fin 4 → MvPolynomial (Fin 4) K) b +
           C k22 * aeval (![X 0, C y1, X 2, C y3] : Fin 4 → MvPolynomial (Fin 4) K) b) * c0 := by
  classical
  have hW3_ne : pderiv 3 a * b - a * pderiv 3 b ≠ 0 := by
    intro h0; apply hpd3
    rw [pderivFrac_div_toRat 3 a b hb0, ← toRat_mul, ← toRat_mul, ← toRat_sub, h0, toRat_zero, zero_div]
  obtain ⟨k0, k2, hk02⟩ := exists_spec02_ne_zero (mul_ne_zero hb0 hW3_ne)
  let s02 : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K := aeval ![C k0, X 1, C k2, X 3]
  have hs02_pd : ∀ (j : Fin 4), (j = 1 ∨ j = 3) → ∀ Q : MvPolynomial (Fin 4) K,
      pderiv j (s02 Q) = s02 (pderiv j Q) := by
    intro j hj Q
    induction Q using MvPolynomial.induction_on with
    | C r => simp [s02]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, ih, pderiv_X, Pi.single_apply]
      fin_cases i <;> rcases hj with rfl | rfl <;> simp [s02, pderiv_X, pderiv_C]
  let d0 : MvPolynomial (Fin 4) K := s02 a
  let c0 : MvPolynomial (Fin 4) K := s02 b
  have hc0_ne : c0 ≠ 0 := by
    intro h; apply hk02; change s02 (b * _) = 0; rw [map_mul, show s02 b = c0 from rfl, h, zero_mul]
  have hd0c0_W3 : pderiv 3 d0 * c0 - d0 * pderiv 3 c0 ≠ 0 := by
    intro h; apply hk02
    have h1 : s02 (pderiv 3 a * b - a * pderiv 3 b) = pderiv 3 d0 * c0 - d0 * pderiv 3 c0 := by
      simp only [map_sub, map_mul, hs02_pd 3 (Or.inr rfl), d0, c0]
    change s02 (b * _) = 0; rw [map_mul, h1, h, mul_zero]
  -- Core univariate-derivative proportionality lemma for ANY coordinate `v : Fin 4`!
  have hstep_var : ∀ (v : Fin 4) (k : K) (A B : MvPolynomial (Fin 4) K),
      pderiv v A * B = A * pderiv v B →
      A * aeval (Function.update X v (C k)) B = B * aeval (Function.update X v (C k)) A := by
    classical
    intro v k A B hAB
    by_cases hB : B = 0
    · subst hB; simp
    · let φ : MvPolynomial (Fin 4) K →+* Polynomial (MvPolynomial (Fin 4) K) :=
        MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
          (fun w ↦ if w = v then Polynomial.X else Polynomial.C (X w))
      have hφ_evX : ∀ R : MvPolynomial (Fin 4) K, Polynomial.eval (X v) (φ R) = R := fun R ↦ by
        induction R using MvPolynomial.induction_on with
        | C r => simp [φ]
        | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
        | mul_X p w ih =>
          simp only [map_mul, Polynomial.eval_mul, ih]
          rw [show φ (X w) = if w = v then Polynomial.X else Polynomial.C (X w) from eval₂Hom_X' _ _ w]
          by_cases hw : w = v <;> simp [hw]
      have hφ_evk : ∀ R : MvPolynomial (Fin 4) K,
          Polynomial.eval (C k) (φ R) = aeval (Function.update X v (C k)) R := fun R ↦ by
        induction R using MvPolynomial.induction_on with
        | C r => simp [φ]
        | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
        | mul_X p w ih =>
          simp only [map_mul, Polynomial.eval_mul, aeval_X, ih]
          rw [show φ (X w) = if w = v then Polynomial.X else Polynomial.C (X w) from eval₂Hom_X' _ _ w]
          by_cases hw : w = v
          · subst hw; simp
          · simp [hw, Function.update_of_ne hw]
      have hφ_der : ∀ R : MvPolynomial (Fin 4) K,
          Polynomial.derivative (φ R) = φ (pderiv v R) := fun R ↦ by
        induction R using MvPolynomial.induction_on with
        | C r => simp [φ]
        | add p q hp hq => simp only [map_add, Polynomial.derivative_add, hp, hq]
        | mul_X p w ih =>
          simp only [map_mul, Polynomial.derivative_mul, ih, Derivation.leibniz, smul_eq_mul,
            map_add, pderiv_X, Pi.single_apply]
          rw [show φ (X w) = if w = v then Polynomial.X else Polynomial.C (X w) from eval₂Hom_X' _ _ w]
          by_cases hw : w = v
          · subst hw; simp [Polynomial.derivative_X]; ring
          · simp [hw, Polynomial.derivative_C]; ring
      let ψ : Polynomial (MvPolynomial (Fin 4) K) →+* Polynomial (RatF (Fin 4) K) :=
        Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin 4) K) (RatF (Fin 4) K))
      have hψ_inj : Function.Injective ψ := Polynomial.map_injective _ toRat_injective
      have hder_eq : Polynomial.derivative (ψ (φ A)) * ψ (φ B) =
          ψ (φ A) * Polynomial.derivative (ψ (φ B)) := by
        have h1 := congrArg (fun R ↦ ψ (φ R)) hAB
        simp only [map_mul, ← hφ_der] at h1
        simpa only [ψ, Polynomial.coe_mapRingHom, Polynomial.derivative_map] using h1
      have hψB_ne : ψ (φ B) ≠ 0 := fun h0 ↦ hB (by
        have h1 : φ B = 0 := hψ_inj (h0.trans (map_zero ψ).symm)
        rw [← hφ_evX B, h1, Polynomial.eval_zero])
      have hdeg_eq : ∀ (u w : Polynomial (RatF (Fin 4) K)), u ≠ 0 → w ≠ 0 →
          Polynomial.derivative u * w = u * Polynomial.derivative w → u.natDegree = w.natDegree := by
        intro u w hu hw huw
        by_contra hne
        have hc := congrArg (fun t : Polynomial (RatF (Fin 4) K) ↦
          t.coeff (u.natDegree + w.natDegree - 1)) huw
        have hcoeff_der : ∀ (p q : Polynomial (RatF (Fin 4) K)),
            (Polynomial.derivative p * q).coeff (p.natDegree + q.natDegree - 1) =
              if p.natDegree = 0 then 0 else (p.natDegree : RatF (Fin 4) K) * p.leadingCoeff * q.leadingCoeff := by
          intro p q
          by_cases hp0 : p.natDegree = 0
          · rw [if_pos hp0, Polynomial.eq_C_of_natDegree_eq_zero hp0, Polynomial.derivative_C,
              zero_mul, Polynomial.coeff_zero]
          · rw [if_neg hp0]
            have h1 : (Polynomial.derivative p).natDegree = p.natDegree - 1 := by
              have hne0 : (p.natDegree : RatF (Fin 4) K) * p.leadingCoeff ≠ 0 :=
                mul_ne_zero (Nat.cast_ne_zero.mpr hp0) (Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ hp0 (by simp [h0])))
              apply le_antisymm (Polynomial.natDegree_derivative_le p)
              refine Polynomial.le_natDegree_of_ne_zero ?_
              rw [Polynomial.coeff_derivative, show p.natDegree - 1 + 1 = p.natDegree by omega]
              have hcast : ((p.natDegree - 1 : ℕ) : RatF (Fin 4) K) + 1 = (p.natDegree : RatF (Fin 4) K) := by
                rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hp0), Nat.cast_one, sub_add_cancel]
              rw [hcast, mul_comm]; exact hne0
            have heq : p.natDegree + q.natDegree - 1 = (Polynomial.derivative p).natDegree + q.natDegree := by
              rw [h1]; omega
            rw [heq, Polynomial.coeff_mul_degree_add_degree, Polynomial.leadingCoeff,
              h1, Polynomial.coeff_derivative, show p.natDegree - 1 + 1 = p.natDegree by omega]
            have hcast : ((p.natDegree - 1 : ℕ) : RatF (Fin 4) K) + 1 = (p.natDegree : RatF (Fin 4) K) := by
              rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hp0), Nat.cast_one, sub_add_cancel]
            rw [hcast]; simp only [Polynomial.leadingCoeff]; ring
        rw [hcoeff_der u w, mul_comm u, add_comm u.natDegree w.natDegree, hcoeff_der w u] at hc
        have hulc : u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hu
        have hwlc : w.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hw
        split_ifs at hc with hu0 hw0 hw0'
        · exact hne (by omega)
        · exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hw0) hwlc) hulc hc.symm
        · exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hu0) hulc) hwlc hc
        · have hcast : ((u.natDegree : RatF (Fin 4) K) - (w.natDegree : RatF (Fin 4) K)) *
              (u.leadingCoeff * w.leadingCoeff) = 0 := by linear_combination hc
          exact hne (Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hcast).resolve_right (mul_ne_zero hulc hwlc))))
      have hconst : ∃ κ : RatF (Fin 4) K, ψ (φ A) = Polynomial.C κ * ψ (φ B) := by
        by_cases hA : ψ (φ A) = 0
        · exact ⟨0, by simp [hA]⟩
        · have hdeq := hdeg_eq _ _ hA hψB_ne hder_eq
          let κ := (ψ (φ A)).leadingCoeff / (ψ (φ B)).leadingCoeff
          let r := ψ (φ A) - Polynomial.C κ * ψ (φ B)
          have hr0 : r = 0 := by
            by_contra hrne
            have hr_der : Polynomial.derivative r * ψ (φ B) = r * Polynomial.derivative (ψ (φ B)) := by
              simp only [r, Polynomial.derivative_sub, Polynomial.derivative_C_mul]
              linear_combination hder_eq
            have hr_deg := hdeg_eq r _ hrne hψB_ne hr_der
            have hr_lt : r.natDegree < (ψ (φ B)).natDegree := by
              have hle : r.natDegree ≤ (ψ (φ B)).natDegree :=
                (Polynomial.natDegree_sub_le _ _).trans (max_le hdeq.le ((Polynomial.natDegree_mul_le).trans (by simp)))
              have hcg : r.coeff (ψ (φ B)).natDegree = 0 := by
                simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul, κ]
                rw [← hdeq, ← Polynomial.leadingCoeff, hdeq, ← Polynomial.leadingCoeff,
                  div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hψB_ne), sub_self]
              exact lt_of_le_of_ne hle (fun heq ↦ Polynomial.leadingCoeff_ne_zero.mpr hrne
                (by rw [Polynomial.leadingCoeff, heq]; exact hcg))
            omega
          exact ⟨κ, sub_eq_zero.mp hr0⟩
      obtain ⟨κ, hκ⟩ := hconst
      have hψ_ev : ∀ (R t : MvPolynomial (Fin 4) K),
          Polynomial.eval (toRat t) (ψ (φ R)) = toRat (Polynomial.eval t (φ R)) := fun R t ↦ by
        change Polynomial.eval (algebraMap (MvPolynomial (Fin 4) K) (RatF (Fin 4) K) t)
            (Polynomial.map (algebraMap (MvPolynomial (Fin 4) K) (RatF (Fin 4) K)) (φ R)) =
          algebraMap (MvPolynomial (Fin 4) K) (RatF (Fin 4) K) (Polynomial.eval t (φ R))
        exact Polynomial.eval_map_apply (algebraMap (MvPolynomial (Fin 4) K) (RatF (Fin 4) K)) t
      have hevX := congrArg (Polynomial.eval (toRat (X v))) hκ
      have hevk := congrArg (Polynomial.eval (toRat (C k))) hκ
      rw [Polynomial.eval_mul, Polynomial.eval_C, hψ_ev A (X v), hψ_ev B (X v), hφ_evX A, hφ_evX B] at hevX
      rw [Polynomial.eval_mul, Polynomial.eval_C, hψ_ev A (C k), hψ_ev B (C k), hφ_evk A, hφ_evk B] at hevk
      apply toRat_injective; rw [toRat_mul, toRat_mul, hevX, hevk]; ring
  have hspec02_ratio : ∀ (P1 P2 : MvPolynomial (Fin 4) K), P2 ≠ 0 → s02 P2 ≠ 0 →
      pderivFrac 0 (toRat P1 / toRat P2) = 0 → pderivFrac 2 (toRat P1 / toRat P2) = 0 →
      P1 * s02 P2 = P2 * s02 P1 := by
    intro P1 P2 hP2 hsP2 h0 h2
    have hpd0 : pderiv 0 P1 * P2 = P1 * pderiv 0 P2 := by
      rw [pderivFrac_div_toRat 0 P1 P2 hP2, div_eq_zero_iff] at h0
      have h1 := h0.resolve_right (pow_ne_zero 2 (toRat_ne_zero_iff.mpr hP2))
      rw [← toRat_mul, ← toRat_mul, ← toRat_sub, toRat_eq_zero_iff] at h1; exact sub_eq_zero.mp h1
    have hpd2 : pderiv 2 P1 * P2 = P1 * pderiv 2 P2 := by
      rw [pderivFrac_div_toRat 2 P1 P2 hP2, div_eq_zero_iff] at h2
      have h1 := h2.resolve_right (pow_ne_zero 2 (toRat_ne_zero_iff.mpr hP2))
      rw [← toRat_mul, ← toRat_mul, ← toRat_sub, toRat_eq_zero_iff] at h1; exact sub_eq_zero.mp h1
    have h0' := hstep_var 0 k0 P1 P2 hpd0
    let e0 : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K := aeval (Function.update X 0 (C k0))
    have he0_pd2 : ∀ Q : MvPolynomial (Fin 4) K, pderiv 2 (e0 Q) = e0 (pderiv 2 Q) := fun Q ↦ by
      induction Q using MvPolynomial.induction_on with
      | C r => simp [e0]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i ih =>
        simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, ih, pderiv_X, Pi.single_apply]
        fin_cases i <;> simp [e0, pderiv_X, pderiv_C]
    have h2' := hstep_var 2 k2 (e0 P1) (e0 P2) (by rw [he0_pd2 P1, he0_pd2 P2, ← map_mul, ← map_mul, hpd2])
    have hcomp : ∀ Q : MvPolynomial (Fin 4) K, aeval (Function.update X 2 (C k2)) (e0 Q) = s02 Q := fun Q ↦ by
      induction Q using MvPolynomial.induction_on with
      | C r => simp [e0, s02]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i ih =>
        simp only [map_mul, aeval_X, ih]; fin_cases i <;> simp [e0, s02]
    rw [hcomp P1, hcomp P2] at h2'
    have he0P2_ne : e0 P2 ≠ 0 := fun hzero ↦ hsP2 (by rw [← hcomp P2, hzero, map_zero])
    refine mul_right_cancel₀ he0P2_ne ?_
    linear_combination s02 P2 * h0' + P2 * h2'
  let Φ : RatF (Fin 4) K := toRat a / toRat b
  let Ψ0 : RatF (Fin 4) K := toRat d0 / toRat c0
  have hΦ_eq_q : pderivFrac 1 (toRat a / toRat b) / pderivFrac 3 (toRat a / toRat b) =
      toRat (pderiv 1 a * b - a * pderiv 1 b) / toRat (pderiv 3 a * b - a * pderiv 3 b) := by
    rw [pderivFrac_div_toRat 1 a b hb0, pderivFrac_div_toRat 3 a b hb0,
      div_div_div_cancel_right₀ (pow_ne_zero 2 (toRat_ne_zero_iff.mpr hb0))]
    simp only [toRat_sub, toRat_mul]
  have hW3_s02_ne : s02 (pderiv 3 a * b - a * pderiv 3 b) ≠ 0 := by
    have h1 : s02 (pderiv 3 a * b - a * pderiv 3 b) = pderiv 3 d0 * c0 - d0 * pderiv 3 c0 := by
      simp only [map_sub, map_mul, hs02_pd 3 (Or.inr rfl), d0, c0]
    rw [h1]; exact hd0c0_W3
  have hpar_02 : (pderiv 1 a * b - a * pderiv 1 b) * (pderiv 3 d0 * c0 - d0 * pderiv 3 c0) =
      (pderiv 3 a * b - a * pderiv 3 b) * (pderiv 1 d0 * c0 - d0 * pderiv 1 c0) := by
    have h := hspec02_ratio (pderiv 1 a * b - a * pderiv 1 b) (pderiv 3 a * b - a * pderiv 3 b)
      hW3_ne hW3_s02_ne (hΦ_eq_q ▸ hq0) (hΦ_eq_q ▸ hq2)
    simpa only [map_sub, map_mul, hs02_pd 1 (Or.inl rfl), hs02_pd 3 (Or.inr rfl), d0, c0] using h
  let a1 := pderiv 3 a; let a0_3 := evalVarZero 3 a
  let b1 := pderiv 3 b; let b0_3 := evalVarZero 3 b
  let c1 := pderiv 3 c0; let c0_3 := evalVarZero 3 c0
  let d1 := pderiv 3 d0; let d0_3 := evalVarZero 3 d0
  have ha_eq : a = a1 * X 3 + a0_3 := eq_pderiv_mul_X_add_of_deg_le_one (ha 3)
  have hb_eq : b = b1 * X 3 + b0_3 := eq_pderiv_mul_X_add_of_deg_le_one (hb 3)
  have hc_eq : c0 = c1 * X 3 + c0_3 := eq_pderiv_mul_X_add_of_deg_le_one ((spec02_props k0 k2 hb).1 3)
  have hd_eq : d0 = d1 * X 3 + d0_3 := eq_pderiv_mul_X_add_of_deg_le_one ((spec02_props k0 k2 ha).1 3)
  let U := a0_3 * c1 - a1 * c0_3
  let V := a1 * d0_3 - a0_3 * d1
  let W := b0_3 * c1 - b1 * c0_3
  let Z := b1 * d0_3 - b0_3 * d1
  have h3not : ∀ Q ∈ ({U, V, W, Z} : Finset (MvPolynomial (Fin 4) K)), (3 : Fin 4) ∉ Q.vars := by
    have hnot : ∀ Q ∈ ({a1, a0_3, b1, b0_3, c1, c0_3, d1, d0_3} : Finset (MvPolynomial (Fin 4) K)),
        (3 : Fin 4) ∉ Q.vars := by
      intro Q hQ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact notMem_vars_pderiv_of_deg_le_one (ha 3)
      · exact notMem_vars_evalVarZero 3 a
      · exact notMem_vars_pderiv_of_deg_le_one (hb 3)
      · exact notMem_vars_evalVarZero 3 b
      · exact notMem_vars_pderiv_of_deg_le_one ((spec02_props k0 k2 hb).1 3)
      · exact notMem_vars_evalVarZero 3 c0
      · exact notMem_vars_pderiv_of_deg_le_one ((spec02_props k0 k2 ha).1 3)
      · exact notMem_vars_evalVarZero 3 d0
    intro Q hQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    have hsub : ∀ p1 p2 p3 p4 : MvPolynomial (Fin 4) K,
        (3 : Fin 4) ∉ p1.vars → (3 : Fin 4) ∉ p2.vars → (3 : Fin 4) ∉ p3.vars → (3 : Fin 4) ∉ p4.vars →
        (3 : Fin 4) ∉ (p1 * p2 - p3 * p4).vars := fun p1 p2 p3 p4 h1 h2 h3 h4 hmem ↦ by
      rcases Finset.mem_union.mp (vars_sub_subset _ hmem) with h | h
      · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
        · exact h1 h'
        · exact h2 h'
      · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
        · exact h3 h'
        · exact h4 h'
    rcases hQ with rfl | rfl | rfl | rfl
    · exact hsub _ _ _ _ (hnot _ (by simp)) (hnot _ (by simp)) (hnot _ (by simp)) (hnot _ (by simp))
    · exact hsub _ _ _ _ (hnot _ (by simp)) (hnot _ (by simp)) (hnot _ (by simp)) (hnot _ (by simp))
    · exact hsub _ _ _ _ (hnot _ (by simp)) (hnot _ (by simp)) (hnot _ (by simp)) (hnot _ (by simp))
    · exact hsub _ _ _ _ (hnot _ (by simp)) (hnot _ (by simp)) (hnot _ (by simp)) (hnot _ (by simp))
  have halg : a * (W * d0 + Z * c0) = b * (U * d0 + V * c0) := by
    rw [ha_eq, hb_eq, hc_eq, hd_eq]; dsimp only [U, V, W, Z]; ring
  have hdet_ab : a1 * b0_3 - b1 * a0_3 ≠ 0 := by
    intro h0; apply hW3_ne
    have h1 : pderiv 3 a * b - a * pderiv 3 b = a1 * b0_3 - b1 * a0_3 := by
      change a1 * b - a * b1 = _; rw [ha_eq, hb_eq]; ring
    rw [h1, h0]
  have hdet_cd : d1 * c0_3 - c1 * d0_3 ≠ 0 := by
    intro h0; apply hd0c0_W3
    have h1 : pderiv 3 d0 * c0 - d0 * pderiv 3 c0 = d1 * c0_3 - c1 * d0_3 := by
      change d1 * c0 - d0 * c1 = _; rw [hc_eq, hd_eq]; ring
    rw [h1, h0]
  have hUZVW : U * Z - V * W ≠ 0 := by
    have hfac : U * Z - V * W = (a1 * b0_3 - b1 * a0_3) * (d1 * c0_3 - c1 * d0_3) := by
      dsimp only [U, V, W, Z]; ring
    rw [hfac]; exact mul_ne_zero hdet_ab hdet_cd
  have hWdZc_ne : W * d0 + Z * c0 ≠ 0 := by
    intro h0
    have h1 : W * d0 + Z * c0 = -(d1 * c0_3 - c1 * d0_3) * b := by
      rw [hb_eq, hc_eq, hd_eq]; dsimp only [W, Z]; ring
    rw [h1] at h0; exact (mul_ne_zero (neg_ne_zero.mpr hdet_cd) hb0) h0
  have hΨ0_3 : pderivFrac 3 Ψ0 ≠ 0 := by
    dsimp only [Ψ0]; rw [pderivFrac_div_toRat 3 d0 c0 hc0_ne]
    refine div_ne_zero ?_ (pow_ne_zero 2 (toRat_ne_zero_iff.mpr hc0_ne))
    rw [← toRat_mul, ← toRat_mul, ← toRat_sub]; exact toRat_ne_zero_iff.mpr hd0c0_W3
  have hpar1 : pderivFrac 1 Φ * pderivFrac 3 Ψ0 = pderivFrac 3 Φ * pderivFrac 1 Ψ0 := by
    dsimp only [Φ, Ψ0]
    rw [pderivFrac_div_toRat 1 a b hb0, pderivFrac_div_toRat 3 a b hb0,
      pderivFrac_div_toRat 1 d0 c0 hc0_ne, pderivFrac_div_toRat 3 d0 c0 hc0_ne]
    have h1 := congrArg toRat hpar_02
    simp only [toRat_mul, toRat_sub] at h1
    rw [div_mul_div_comm, div_mul_div_comm, h1]
  have hden_ne : toRat W * Ψ0 + toRat Z ≠ 0 := by
    have heq : toRat W * Ψ0 + toRat Z = toRat (W * d0 + Z * c0) / toRat c0 := by
      dsimp only [Ψ0]; rw [toRat_add, toRat_mul, toRat_mul]; field_simp [toRat_ne_zero_iff.mpr hc0_ne]
    rw [heq]; exact div_ne_zero (toRat_ne_zero_iff.mpr hWdZc_ne) (toRat_ne_zero_iff.mpr hc0_ne)
  have hΦ_mob : Φ = (toRat U * Ψ0 + toRat V) / (toRat W * Ψ0 + toRat Z) := by
    have h1 : toRat a * (toRat W * toRat d0 + toRat Z * toRat c0) =
        toRat b * (toRat U * toRat d0 + toRat V * toRat c0) := by
      simpa only [toRat_mul, toRat_add] using congrArg toRat halg
    have hb' : toRat b ≠ 0 := toRat_ne_zero_iff.mpr hb0
    have hc' : toRat c0 ≠ 0 := toRat_ne_zero_iff.mpr hc0_ne
    dsimp only [Φ, Ψ0]
    rw [div_eq_div_iff hb' hden_ne]
    refine mul_right_cancel₀ hc' ?_
    have hmul1 : (toRat W * (toRat d0 / toRat c0) + toRat Z) * toRat c0 =
        toRat W * toRat d0 + toRat Z * toRat c0 := by rw [add_mul, mul_assoc, div_mul_cancel₀ _ hc']
    have hmul2 : (toRat U * (toRat d0 / toRat c0) + toRat V) * toRat c0 =
        toRat U * toRat d0 + toRat V * toRat c0 := by rw [add_mul, mul_assoc, div_mul_cancel₀ _ hc']
    rw [mul_assoc, hmul1, mul_comm (toRat U * (toRat d0 / toRat c0) + toRat V), mul_assoc, hmul2]
    exact h1
  have hpd_mob : ∀ j : Fin 4,
      pderivFrac j Φ =
        ((toRat U * toRat Z - toRat V * toRat W) * pderivFrac j Ψ0 +
         ((pderivFrac j (toRat U) * toRat W - toRat U * pderivFrac j (toRat W)) * Ψ0 ^ 2 +
          (pderivFrac j (toRat U) * toRat Z - toRat U * pderivFrac j (toRat Z) +
           pderivFrac j (toRat V) * toRat W - toRat V * pderivFrac j (toRat W)) * Ψ0 +
          (pderivFrac j (toRat V) * toRat Z - toRat V * pderivFrac j (toRat Z)))) /
        (toRat W * Ψ0 + toRat Z) ^ 2 := fun j ↦ by
    conv_lhs => rw [hΦ_mob]
    rw [pderivFrac_div j _ _, pderivFrac_add, pderivFrac_add, pderivFrac_mul, pderivFrac_mul]
    congr 1; ring
  have hpd3_zero : ∀ Q ∈ ({U, V, W, Z} : Finset (MvPolynomial (Fin 4) K)), pderivFrac 3 (toRat Q) = 0 := fun Q hQ ↦ by
    rw [pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars (h3not Q hQ), toRat_zero]
  have hpd3_Φ : pderivFrac 3 Φ = (toRat U * toRat Z - toRat V * toRat W) * pderivFrac 3 Ψ0 /
      (toRat W * Ψ0 + toRat Z) ^ 2 := by
    rw [hpd_mob 3, hpd3_zero U (by simp), hpd3_zero V (by simp), hpd3_zero W (by simp), hpd3_zero Z (by simp)]; ring
  have hquad0 :
      (pderivFrac 1 (toRat U) * toRat W - toRat U * pderivFrac 1 (toRat W)) * Ψ0 ^ 2 +
      (pderivFrac 1 (toRat U) * toRat Z - toRat U * pderivFrac 1 (toRat Z) +
       pderivFrac 1 (toRat V) * toRat W - toRat V * pderivFrac 1 (toRat W)) * Ψ0 +
      (pderivFrac 1 (toRat V) * toRat Z - toRat V * pderivFrac 1 (toRat Z)) = 0 := by
    have hp := hpar1
    rw [hpd_mob 1, hpd3_Φ] at hp
    have hden2 : (toRat W * Ψ0 + toRat Z) ^ 2 ≠ 0 := pow_ne_zero 2 hden_ne
    have h' := congrArg (· * (toRat W * Ψ0 + toRat Z) ^ 2) hp
    rw [mul_right_comm, div_mul_cancel₀ _ hden2, mul_right_comm, div_mul_cancel₀ _ hden2] at h'
    refine mul_right_cancel₀ hΨ0_3 ?_; linear_combination h'
  have hvan_quad : ∀ α β γ : RatF (Fin 4) K,
      pderivFrac 3 α = 0 → pderivFrac 3 β = 0 → pderivFrac 3 γ = 0 →
      α * Ψ0 ^ 2 + β * Ψ0 + γ = 0 → α = 0 ∧ β = 0 ∧ γ = 0 := by
    intro α β γ hα3 hβ3 hγ3 h0
    have hd1 := congrArg (pderivFrac 3) h0
    rw [pderivFrac_zero, pderivFrac_add, pderivFrac_add, pderivFrac_mul, pderivFrac_mul,
      hα3, hβ3, hγ3, zero_mul, zero_mul, zero_add, zero_add, add_zero,
      show Ψ0 ^ 2 = Ψ0 * Ψ0 from sq Ψ0, pderivFrac_mul] at hd1
    have hlin : 2 * α * Ψ0 + β = 0 := mul_right_cancel₀ hΨ0_3 (by linear_combination hd1)
    have hd2 := congrArg (pderivFrac 3) hlin
    have hpd2 : pderivFrac 3 (2 : RatF (Fin 4) K) = 0 := by
      rw [show (2 : RatF (Fin 4) K) = algebraMap K _ 2 from (map_ofNat (algebraMap K _) 2).symm, pderivFrac_C]
    rw [pderivFrac_zero, pderivFrac_add, pderivFrac_mul, pderivFrac_mul, hpd2, hα3, hβ3] at hd2
    have h2α : 2 * α = 0 := mul_right_cancel₀ hΨ0_3 (by linear_combination hd2)
    have hα0 : α = 0 := (mul_eq_zero.mp h2α).resolve_left two_ne_zero
    have hβ0 : β = 0 := by rw [hα0] at hlin; linear_combination hlin
    have hγ0 : γ = 0 := by rw [hα0, hβ0] at h0; linear_combination h0
    exact ⟨hα0, hβ0, hγ0⟩
  have hpd3_comb : ∀ P1 P2 : MvPolynomial (Fin 4) K, (3 : Fin 4) ∉ P1.vars → (3 : Fin 4) ∉ P2.vars →
      pderivFrac 3 (pderivFrac 1 (toRat P1) * toRat P2 - toRat P1 * pderivFrac 1 (toRat P2)) = 0 := by
    intro P1 P2 h1 h2
    have h31 : ∀ Q : MvPolynomial (Fin 4) K, (3 : Fin 4) ∉ Q.vars → pderivFrac 3 (pderivFrac 1 (toRat Q)) = 0 := by
      intro Q hQ; rw [pderivFrac_toRat, pderivFrac_toRat,
        pderiv_eq_zero_of_notMem_vars (fun h ↦ hQ (vars_pderiv_subset 1 Q h)), toRat_zero]
    rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_mul, h31 P1 h1, h31 P2 h2,
      pderivFrac_toRat 3 P1, pderiv_eq_zero_of_notMem_vars h1, toRat_zero,
      pderivFrac_toRat 3 P2, pderiv_eq_zero_of_notMem_vars h2, toRat_zero]; ring
  have ⟨hc1, hc2, hc3⟩ := hvan_quad _ _ _
    (hpd3_comb U W (h3not U (by simp)) (h3not W (by simp)))
    (by
      have h1 := hpd3_comb U Z (h3not U (by simp)) (h3not Z (by simp))
      have h2 := hpd3_comb V W (h3not V (by simp)) (h3not W (by simp))
      have hsum : (pderivFrac 1 (toRat U) * toRat Z - toRat U * pderivFrac 1 (toRat Z) +
          pderivFrac 1 (toRat V) * toRat W - toRat V * pderivFrac 1 (toRat W)) =
          (pderivFrac 1 (toRat U) * toRat Z - toRat U * pderivFrac 1 (toRat Z)) +
          (pderivFrac 1 (toRat V) * toRat W - toRat V * pderivFrac 1 (toRat W)) := by ring
      rw [hsum, pderivFrac_add, h1, h2, add_zero])
    (hpd3_comb V Z (h3not V (by simp)) (h3not Z (by simp)))
    hquad0
  have hWZ_1 : pderivFrac 1 (toRat W) * toRat Z = toRat W * pderivFrac 1 (toRat Z) := by
    have hdet' : toRat U * toRat Z - toRat V * toRat W ≠ 0 := by
      rw [← toRat_mul, ← toRat_mul, ← toRat_sub]; exact toRat_ne_zero_iff.mpr hUZVW
    have hprod : (toRat U * toRat Z - toRat V * toRat W) *
        (pderivFrac 1 (toRat W) * toRat Z - toRat W * pderivFrac 1 (toRat Z)) = 0 := by
      linear_combination -toRat Z ^ 2 * hc1 + toRat W * toRat Z * hc2 - toRat W ^ 2 * hc3
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hdet')
  have hW_or_Z : W ≠ 0 ∨ Z ≠ 0 := by
    by_contra h; push Not at h; apply hUZVW; rw [h.1, h.2]; ring
  have hsep_02 : ∃ U0 V0 W0 Z0 : MvPolynomial (Fin 4) K,
      U0.vars ⊆ {0, 2} ∧ V0.vars ⊆ {0, 2} ∧ W0.vars ⊆ {0, 2} ∧ Z0.vars ⊆ {0, 2} ∧
      U0 * Z0 - V0 * W0 ≠ 0 ∧
      a * (W0 * d0 + Z0 * c0) = b * (U0 * d0 + V0 * c0) := by
    have hspec1 : ∀ (m : K) (P Q : MvPolynomial (Fin 4) K),
        pderivFrac 1 (toRat P) * toRat Q = toRat P * pderivFrac 1 (toRat Q) →
        P * aeval (Function.update X 1 (C m)) Q = Q * aeval (Function.update X 1 (C m)) P := fun m P Q hPQ ↦
      hstep_var 1 m P Q (toRat_injective (by simpa only [toRat_mul, pderivFrac_toRat] using hPQ))
    have hvars02 : ∀ (m : K) (Q : MvPolynomial (Fin 4) K), (3 : Fin 4) ∉ Q.vars →
        (aeval (Function.update X 1 (C m)) Q).vars ⊆ {0, 2} := by
      intro m Q hQ3
      have hQmem : Q ∈ supported K (↑({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) :=
        mem_supported.mpr fun v hv ↦ by
          fin_cases v
          · exact Finset.mem_coe.mpr (by decide)
          · exact Finset.mem_coe.mpr (by decide)
          · exact Finset.mem_coe.mpr (by decide)
          · exact absurd hv hQ3
      rw [supported_eq_adjoin_X] at hQmem
      refine Algebra.adjoin_induction
        (p := fun R _ ↦ (aeval (Function.update X 1 (C m)) R).vars ⊆ {0, 2})
        ?_ ?_ ?_ ?_ hQmem
      · rintro _ ⟨v, hv, rfl⟩
        rw [aeval_X]
        have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by
          have := Finset.mem_coe.mp hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          exact this
        rcases hv' with rfl | rfl | rfl
        · rw [Function.update_of_ne (by decide)]; simp [vars_X]
        · rw [Function.update_self]; simp [vars_C]
        · rw [Function.update_of_ne (by decide)]; simp [vars_X]
      · intro r; simp [AlgHom.commutes, MvPolynomial.algebraMap_eq, vars_C]
      · intro x y _ _ hx hy; rw [map_add]; exact (vars_add_subset _ _).trans (Finset.union_subset hx hy)
      · intro x y _ _ hx hy; rw [map_mul]; exact (vars_mul _ _).trans (Finset.union_subset hx hy)
    have hex_m : ∀ R : MvPolynomial (Fin 4) K, R ≠ 0 → ∃ m : K, aeval (Function.update X 1 (C m)) R ≠ 0 := by
      intro R hR; by_contra h; push Not at h; apply hR
      rw [MvPolynomial.funext_iff]; intro x
      have h0 := congrArg (MvPolynomial.eval x) (h (x 1))
      rw [eval_aeval_eq, map_zero] at h0
      have heq : (fun s : Fin 4 ↦ MvPolynomial.eval x (Function.update X 1 (C (x 1)) s)) = x := by
        funext s; fin_cases s <;> simp
      rwa [heq] at h0
    rcases hW_or_Z with hW | hZ
    · obtain ⟨m, hm⟩ := hex_m (W * (U * Z - V * W)) (mul_ne_zero hW hUZVW)
      let e1 : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K := aeval (Function.update X 1 (C m))
      have hmdet : e1 U * e1 Z - e1 V * e1 W ≠ 0 := fun h ↦ by
        have h0 : e1 (W * (U * Z - V * W)) = e1 W * (e1 U * e1 Z - e1 V * e1 W) := by
          simp only [map_mul, map_sub]
        rw [h, mul_zero] at h0; exact hm h0
      have hVW_1 : pderivFrac 1 (toRat V) * toRat W = toRat V * pderivFrac 1 (toRat W) := by
        have hUZ : pderivFrac 1 (toRat U) * toRat Z - toRat U * pderivFrac 1 (toRat Z) = 0 :=
          mul_right_cancel₀ (toRat_ne_zero_iff.mpr hW) (by
            linear_combination toRat Z * hc1 + toRat U * sub_eq_zero.mpr hWZ_1)
        linear_combination hc2 - hUZ
      have hUW := hspec1 m U W (sub_eq_zero.mp hc1)
      have hVW := hspec1 m V W hVW_1
      have hZW := hspec1 m Z W (by linear_combination -hWZ_1)
      refine ⟨e1 U, e1 V, e1 W, e1 Z, hvars02 m U (h3not U (by simp)), hvars02 m V (h3not V (by simp)),
        hvars02 m W (h3not W (by simp)), hvars02 m Z (h3not Z (by simp)), hmdet, ?_⟩
      refine mul_right_cancel₀ hW ?_
      change a * (e1 W * d0 + e1 Z * c0) * W = b * (e1 U * d0 + e1 V * c0) * W
      linear_combination e1 W * halg - a * c0 * hZW + b * d0 * hUW + b * c0 * hVW
    · obtain ⟨m, hm⟩ := hex_m (Z * (U * Z - V * W)) (mul_ne_zero hZ hUZVW)
      let e1 : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K := aeval (Function.update X 1 (C m))
      have hmdet : e1 U * e1 Z - e1 V * e1 W ≠ 0 := fun h ↦ by
        have h0 : e1 (Z * (U * Z - V * W)) = e1 Z * (e1 U * e1 Z - e1 V * e1 W) := by
          simp only [map_mul, map_sub]
        rw [h, mul_zero] at h0; exact hm h0
      have hUZ_1 : pderivFrac 1 (toRat U) * toRat Z = toRat U * pderivFrac 1 (toRat Z) := by
        have hVW : pderivFrac 1 (toRat V) * toRat W - toRat V * pderivFrac 1 (toRat W) = 0 :=
          mul_right_cancel₀ (toRat_ne_zero_iff.mpr hZ) (by
            linear_combination toRat W * hc3 - toRat V * sub_eq_zero.mpr hWZ_1)
        linear_combination hc2 - hVW
      have hUZ := hspec1 m U Z hUZ_1
      have hVZ := hspec1 m V Z (sub_eq_zero.mp hc3)
      have hWZ := hspec1 m W Z hWZ_1
      refine ⟨e1 U, e1 V, e1 W, e1 Z, hvars02 m U (h3not U (by simp)), hvars02 m V (h3not V (by simp)),
        hvars02 m W (h3not W (by simp)), hvars02 m Z (h3not Z (by simp)), hmdet, ?_⟩
      refine mul_right_cancel₀ hZ ?_
      change a * (e1 W * d0 + e1 Z * c0) * Z = b * (e1 U * d0 + e1 V * c0) * Z
      linear_combination e1 Z * halg - a * d0 * hWZ + b * d0 * hUZ + b * c0 * hVZ
  obtain ⟨U0, V0, W0, Z0, hU0v, hV0v, hW0v, hZ0v, hdet0, halg0⟩ := hsep_02
  have hex_coprime : ∀ (p q : MvPolynomial (Fin 4) K),
      (∀ j : Fin 4, p.degreeOf j ≤ 1) → (∀ j : Fin 4, q.degreeOf j ≤ 1) →
      p.vars ⊆ {1, 3} → q.vars ⊆ {1, 3} → q ≠ 0 →
      ∃ p' q' g : MvPolynomial (Fin 4) K,
        p = g * p' ∧ q = g * q' ∧ IsRelPrime p' q' ∧
        (∀ j : Fin 4, p'.degreeOf j ≤ 1) ∧ (∀ j : Fin 4, q'.degreeOf j ≤ 1) ∧
        p'.vars ⊆ {1, 3} ∧ q'.vars ⊆ {1, 3} ∧ g ≠ 0 := by
    intro p q hp hq hpv hqv hq0
    classical
    letI : GCDMonoid (MvPolynomial (Fin 4) K) := UniqueFactorizationMonoid.toGCDMonoid _
    let g := gcd p q
    obtain ⟨p', hp'⟩ := gcd_dvd_left p q
    obtain ⟨q', hq'⟩ := gcd_dvd_right p q
    have hg0 : g ≠ 0 := fun h0 ↦ hq0 (by rw [hq', show gcd p q = 0 from h0, zero_mul])
    have hrel' : IsRelPrime p' q' := fun r hrp hrq ↦ by
      have hgr : g * r ∣ g := dvd_gcd (hp' ▸ mul_dvd_mul_left g hrp) (hq' ▸ mul_dvd_mul_left g hrq)
      obtain ⟨w, hw⟩ := hgr
      exact isUnit_iff_exists_inv.mpr ⟨w, mul_left_cancel₀ hg0 (by linear_combination -hw)⟩
    have hdeg_dvd : ∀ {x y : MvPolynomial (Fin 4) K}, (∀ j, x.degreeOf j ≤ 1) → x.vars ⊆ {1, 3} →
        x = g * y → (∀ j, y.degreeOf j ≤ 1) ∧ y.vars ⊆ {1, 3} := by
      intro x y hx hxv hxy
      by_cases hy0 : y = 0
      · subst hy0; exact ⟨fun j ↦ by simp, by simp⟩
      · have hx0 : x ≠ 0 := by rw [hxy]; exact mul_ne_zero hg0 hy0
        refine ⟨fun j ↦ ?_, fun v hv ↦ ?_⟩
        · have := congrArg (degreeOf j) hxy; rw [degreeOf_mul_eq_add hg0 hy0] at this; have := hx j; omega
        · have h1 := mem_vars_iff_degreeOf_ne_zero.mp hv
          have h2 := congrArg (degreeOf v) hxy; rw [degreeOf_mul_eq_add hg0 hy0] at h2
          exact hxv (mem_vars_iff_degreeOf_ne_zero.mpr (by omega))
    obtain ⟨hdp', hvp'⟩ := hdeg_dvd hp hpv hp'
    obtain ⟨hdq', hvq'⟩ := hdeg_dvd hq hqv hq'
    exact ⟨p', q', g, hp', hq', hrel', hdp', hdq', hvp', hvq', hg0⟩
  obtain ⟨d0', c0', g0, hd0_eq, hc0_eq, hrel_cd', hd0'_deg, hc0'_deg, hd0'_v, hc0'_v, hg0_ne⟩ :=
    hex_coprime d0 c0 (spec02_props k0 k2 ha).1 (spec02_props k0 k2 hb).1
      (spec02_props k0 k2 ha).2 (spec02_props k0 k2 hb).2 hc0_ne
  have halg0' : a * (W0 * d0' + Z0 * c0') = b * (U0 * d0' + V0 * c0') := by
    refine mul_left_cancel₀ hg0_ne ?_
    have h1 : g0 * (a * (W0 * d0' + Z0 * c0')) = a * (W0 * (g0 * d0') + Z0 * (g0 * c0')) := by ring
    have h2 : g0 * (b * (U0 * d0' + V0 * c0')) = b * (U0 * (g0 * d0') + V0 * (g0 * c0')) := by ring
    rw [h1, h2, ← hd0_eq, ← hc0_eq]; exact halg0
  obtain ⟨f, hf_a⟩ : a ∣ U0 * d0' + V0 * c0' :=
    hrel.dvd_of_dvd_mul_left ⟨W0 * d0' + Z0 * c0', by rw [← halg0']⟩
  have hf_b : W0 * d0' + Z0 * c0' = b * f := by
    refine mul_left_cancel₀ ha0 ?_; rw [halg0', hf_a]; ring
  have hf_ne : f ≠ 0 := by
    intro h0
    have h1 : U0 * d0' + V0 * c0' = 0 := by rw [hf_a, h0, mul_zero]
    have h2 : W0 * d0' + Z0 * c0' = 0 := by rw [hf_b, h0, mul_zero]
    have h3 : (U0 * Z0 - V0 * W0) * c0' = 0 := by linear_combination U0 * h2 - W0 * h1
    have hc0'_ne : c0' ≠ 0 := fun h ↦ hc0_ne (by rw [hc0_eq, h, mul_zero])
    exact mul_ne_zero hdet0 hc0'_ne h3
  have hf_dvd_det : f ∣ U0 * Z0 - V0 * W0 := by
    have hfc : f ∣ (U0 * Z0 - V0 * W0) * c0' := ⟨U0 * b - W0 * a, by linear_combination U0 * hf_b - W0 * hf_a⟩
    have hfd : f ∣ (U0 * Z0 - V0 * W0) * d0' := ⟨Z0 * a - V0 * b, by linear_combination Z0 * hf_a - V0 * hf_b⟩
    exact dvd_of_dvd_mul_relPrime hrel_cd'.symm hfc hfd
  have hf_vars02 : f.vars ⊆ {0, 2} := by
    obtain ⟨q_det, hq_det⟩ := hf_dvd_det
    have hq_ne : q_det ≠ 0 := fun h ↦ hdet0 (by rw [hq_det, h, mul_zero])
    have hdet_vars : (U0 * Z0 - V0 * W0).vars ⊆ {0, 2} := fun v hv ↦ by
      rcases Finset.mem_union.mp (vars_sub_subset _ hv) with h | h
      · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
        · exact hU0v h'
        · exact hZ0v h'
      · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
        · exact hV0v h'
        · exact hW0v h'
    intro v hv
    have h1 := mem_vars_iff_degreeOf_ne_zero.mp hv
    have h2 := congrArg (degreeOf v) hq_det
    rw [degreeOf_mul_eq_add hf_ne hq_ne] at h2
    exact hdet_vars (mem_vars_iff_degreeOf_ne_zero.mpr (by omega))
  have hlin_indep_cd' : ∀ (P1 P2 : MvPolynomial (Fin 4) K),
      P1.vars ⊆ {0, 2} → P2.vars ⊆ {0, 2} → P1 * d0' + P2 * c0' = 0 → P1 = 0 ∧ P2 = 0 := by
    intro P1 P2 h1 h2 h0
    have hpd3 : P1 * pderiv 3 d0' + P2 * pderiv 3 c0' = 0 := by
      have h := congrArg (pderiv 3) h0
      rw [map_zero, map_add, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        pderiv_eq_zero_of_notMem_vars (f := P1) (fun hv ↦ by simpa using h1 hv),
        pderiv_eq_zero_of_notMem_vars (f := P2) (fun hv ↦ by simpa using h2 hv)] at h
      linear_combination h
    have hdet_cd' : pderiv 3 d0' * c0' - d0' * pderiv 3 c0' ≠ 0 := by
      intro hz; apply hd0c0_W3
      rw [hd0_eq, hc0_eq, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      linear_combination g0 ^ 2 * hz
    exact ⟨(mul_eq_zero.mp (by linear_combination c0' * hpd3 - pderiv 3 c0' * h0)).resolve_right hdet_cd',
      (mul_eq_zero.mp (by linear_combination pderiv 3 d0' * h0 - d0' * hpd3)).resolve_right hdet_cd'⟩
  have hex_2pts : ∃ (x1 x3 y1 y3 : K),
      MvPolynomial.eval ![0, x1, 0, x3] d0' * MvPolynomial.eval ![0, y1, 0, y3] c0' -
      MvPolynomial.eval ![0, x1, 0, x3] c0' * MvPolynomial.eval ![0, y1, 0, y3] d0' ≠ 0 := by
    by_contra h; push Not at h
    have hc0'_ne : c0' ≠ 0 := fun hz ↦ hc0_ne (by rw [hc0_eq, hz, mul_zero])
    have hex_y : ∃ y1 y3 : K, MvPolynomial.eval ![0, y1, 0, y3] c0' ≠ 0 := by
      by_contra hy; push Not at hy; apply hc0'_ne
      rw [MvPolynomial.funext_iff]; intro z
      rw [eval_congr_vars (f := z) (g := ![0, z 1, 0, z 3]) (fun v hv ↦ by
        have hv' := hc0'_v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
        rcases hv' with rfl | rfl <;> rfl)]
      exact hy (z 1) (z 3)
    obtain ⟨y1, y3, hy⟩ := hex_y
    have hdep : C (MvPolynomial.eval ![0, y1, 0, y3] c0') * d0' +
        C (-MvPolynomial.eval ![0, y1, 0, y3] d0') * c0' = 0 := by
      rw [MvPolynomial.funext_iff]; intro z
      simp only [map_add, map_mul, eval_C, map_zero, map_neg]
      rw [eval_congr_vars (f := z) (g := ![0, z 1, 0, z 3]) (fun v hv ↦ by
            have hv' := hd0'_v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
            rcases hv' with rfl | rfl <;> rfl),
          eval_congr_vars (f := z) (g := ![0, z 1, 0, z 3]) (fun v hv ↦ by
            have hv' := hc0'_v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
            rcases hv' with rfl | rfl <;> rfl)]
      linear_combination h (z 1) (z 3) y1 y3
    have hC0 : C (MvPolynomial.eval ![0, y1, 0, y3] c0') = (0 : MvPolynomial (Fin 4) K) :=
      (hlin_indep_cd' _ _ (by simp [vars_C]) (by simp [vars_C]) hdep).1
    exact hy (MvPolynomial.C_injective (Fin 4) K (by simpa using hC0))
  obtain ⟨x1, x3, y1, y3, hδ⟩ := hex_2pts
  let evA : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K := aeval ![X 0, C x1, X 2, C x3]
  let evB : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K := aeval ![X 0, C y1, X 2, C y3]
  have hev_fix02 : ∀ (Q : MvPolynomial (Fin 4) K), Q.vars ⊆ {0, 2} → evA Q = Q ∧ evB Q = Q := by
    intro Q hQv
    have hmem : Q ∈ supported K (↑({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := mem_supported.mpr (by exact_mod_cast hQv)
    rw [supported_eq_adjoin_X] at hmem
    refine Algebra.adjoin_induction (p := fun R _ ↦ evA R = R ∧ evB R = R) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨v, hv, rfl⟩
      have hv' : v = 0 ∨ v = 2 := by
        have := Finset.mem_coe.mp hv; simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this
      rcases hv' with rfl | rfl <;> simp [evA, evB]
    · intro r; simp [evA, evB]
    · intro p q _ _ hp hq; simp [hp.1, hq.1, hp.2, hq.2]
    · intro p q _ _ hp hq; simp [hp.1, hq.1, hp.2, hq.2]
  have hev_const13 : ∀ (Q : MvPolynomial (Fin 4) K), Q.vars ⊆ {1, 3} →
      evA Q = C (MvPolynomial.eval ![0, x1, 0, x3] Q) ∧ evB Q = C (MvPolynomial.eval ![0, y1, 0, y3] Q) := by
    intro Q hQv
    have hmem : Q ∈ supported K (↑({1, 3} : Finset (Fin 4)) : Set (Fin 4)) := mem_supported.mpr (by exact_mod_cast hQv)
    rw [supported_eq_adjoin_X] at hmem
    refine Algebra.adjoin_induction
      (p := fun R _ ↦ evA R = C (MvPolynomial.eval ![0, x1, 0, x3] R) ∧
        evB R = C (MvPolynomial.eval ![0, y1, 0, y3] R)) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨v, hv, rfl⟩
      have hv' : v = 1 ∨ v = 3 := by
        have := Finset.mem_coe.mp hv; simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this
      rcases hv' with rfl | rfl <;> simp [evA, evB]
    · intro r; simp [evA, evB]
    · intro p q _ _ hp hq; simp [hp.1, hq.1, hp.2, hq.2]
    · intro p q _ _ hp hq; simp [hp.1, hq.1, hp.2, hq.2]
  let dA := MvPolynomial.eval ![0, x1, 0, x3] d0'
  let cA := MvPolynomial.eval ![0, x1, 0, x3] c0'
  let dB := MvPolynomial.eval ![0, y1, 0, y3] d0'
  let cB := MvPolynomial.eval ![0, y1, 0, y3] c0'
  let δ := dA * cB - cA * dB
  have hδ' : δ ≠ 0 := hδ
  let E1 : MvPolynomial (Fin 4) K := C (δ⁻¹ * cB) * evA a + C (-δ⁻¹ * cA) * evB a
  let E2 : MvPolynomial (Fin 4) K := C (-δ⁻¹ * dB) * evA a + C (δ⁻¹ * dA) * evB a
  let E3 : MvPolynomial (Fin 4) K := C (δ⁻¹ * cB) * evA b + C (-δ⁻¹ * cA) * evB b
  let E4 : MvPolynomial (Fin 4) K := C (-δ⁻¹ * dB) * evA b + C (δ⁻¹ * dA) * evB b
  have hE_eq : U0 = E1 * f ∧ V0 = E2 * f ∧ W0 = E3 * f ∧ Z0 = E4 * f := by
    have haA := congrArg evA hf_a; have haB := congrArg evB hf_a
    have hbA := congrArg evA hf_b; have hbB := congrArg evB hf_b
    simp only [map_add, map_mul, (hev_fix02 U0 hU0v).1, (hev_fix02 U0 hU0v).2,
      (hev_fix02 V0 hV0v).1, (hev_fix02 V0 hV0v).2, (hev_fix02 W0 hW0v).1, (hev_fix02 W0 hW0v).2,
      (hev_fix02 Z0 hZ0v).1, (hev_fix02 Z0 hZ0v).2, (hev_fix02 f hf_vars02).1, (hev_fix02 f hf_vars02).2,
      (hev_const13 d0' hd0'_v).1, (hev_const13 d0' hd0'_v).2,
      (hev_const13 c0' hc0'_v).1, (hev_const13 c0' hc0'_v).2] at haA haB hbA hbB
    have hCδ : C δ⁻¹ * C δ = (1 : MvPolynomial (Fin 4) K) := by rw [← C_mul, inv_mul_cancel₀ hδ', C_1]
    have hδ_exp : (C δ : MvPolynomial (Fin 4) K) = C dA * C cB - C cA * C dB := by
      simp only [δ, map_sub, map_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [E1]; simp only [map_mul, map_neg]
      linear_combination -U0 * hCδ + C δ⁻¹ * U0 * hδ_exp + C δ⁻¹ * C cB * haA - C δ⁻¹ * C cA * haB
    · dsimp only [E2]; simp only [map_mul, map_neg]
      linear_combination -V0 * hCδ + C δ⁻¹ * V0 * hδ_exp + C δ⁻¹ * C dA * haB - C δ⁻¹ * C dB * haA
    · dsimp only [E3]; simp only [map_mul, map_neg]
      linear_combination -W0 * hCδ + C δ⁻¹ * W0 * hδ_exp + C δ⁻¹ * C cB * hbA - C δ⁻¹ * C cA * hbB
    · dsimp only [E4]; simp only [map_mul, map_neg]
      linear_combination -Z0 * hCδ + C δ⁻¹ * Z0 * hδ_exp + C δ⁻¹ * C dA * hbB - C δ⁻¹ * C dB * hbA
  refine ⟨c0', d0', x1, x3, y1, y3, δ⁻¹ * cB, -δ⁻¹ * cA, -δ⁻¹ * dB, δ⁻¹ * dA,
    hc0'_deg, hd0'_deg, hc0'_v, hd0'_v, ?_, ?_⟩
  · exact mul_right_cancel₀ hf_ne (by linear_combination -hf_a + d0' * hE_eq.1 + c0' * hE_eq.2.1)
  · exact mul_right_cancel₀ hf_ne (by linear_combination -hf_b + d0' * hE_eq.2.2.1 + c0' * hE_eq.2.2.2)

/-- **Four-variable two-pair separation theorem**: if `a, b : MvPolynomial (Fin 4) K` are multi-affine,
coprime, with `pderivFrac j (toRat a / toRat b) ≠ 0` for `j ∈ {2, 3}`, AND:
* `Φ₁ / Φ₃` is independent of `(0, 2)`,
* `Φ₀ / Φ₂` is independent of `(1, 3)`,
then `a` and `b` lie in the `K`-span of `{a0*c0, a0*d0, b0*c0, b0*d0}` for multi-affine
`a0, b0 ∈ K[u0, u2]` and `c0, d0 ∈ K[u1, u3]`! -/
theorem sep_two_pairs_of_slopes [CharZero K]
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hrel : IsRelPrime a b)
    (hpd2 : pderivFrac 2 (toRat a / toRat b) ≠ 0)
    (hpd3 : pderivFrac 3 (toRat a / toRat b) ≠ 0)
    (hq0 : pderivFrac 0 (pderivFrac 1 (toRat a / toRat b) / pderivFrac 3 (toRat a / toRat b)) = 0)
    (hq2 : pderivFrac 2 (pderivFrac 1 (toRat a / toRat b) / pderivFrac 3 (toRat a / toRat b)) = 0)
    (hr1 : pderivFrac 1 (pderivFrac 0 (toRat a / toRat b) / pderivFrac 2 (toRat a / toRat b)) = 0)
    (hr3 : pderivFrac 3 (pderivFrac 0 (toRat a / toRat b) / pderivFrac 2 (toRat a / toRat b)) = 0) :
    ∃ (a0 b0 c0 d0 : MvPolynomial (Fin 4) K)
      (α11 α10 α01 α00 β11 β10 β01 β00 : K),
      (∀ j : Fin 4, a0.degreeOf j ≤ 1) ∧ (∀ j : Fin 4, b0.degreeOf j ≤ 1) ∧
      (∀ j : Fin 4, c0.degreeOf j ≤ 1) ∧ (∀ j : Fin 4, d0.degreeOf j ≤ 1) ∧
      a0.vars ⊆ {0, 2} ∧ b0.vars ⊆ {0, 2} ∧
      c0.vars ⊆ {1, 3} ∧ d0.vars ⊆ {1, 3} ∧
      a = C α11 * a0 * c0 + C α10 * a0 * d0 + C α01 * b0 * c0 + C α00 * b0 * d0 ∧
      b = C β11 * a0 * c0 + C β10 * a0 * d0 + C β01 * b0 * c0 + C β00 * b0 * d0 := by
  -- 1. Apply `sep_one_pair_of_slope` to `(a, b)` for `(1, 3)` vs `(0, 2)`!
  obtain ⟨c0, d0, x1, x3, y1, y3, k11, k12, k21, k22, hc0d, hd0d, hc0v, hd0v, ha_1, hb_1⟩ :=
    sep_one_pair_of_slope ha hb ha0 hb0 hrel hpd3 hq0 hq2
  -- 2. Apply `sep_one_pair_of_slope` to `(rename σ a, rename σ b)` where `σ = (0 1)(2 3)`!
  let σ : Equiv.Perm (Fin 4) :=
    ⟨![1, 0, 3, 2], ![1, 0, 3, 2], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have hσ_inv : ∀ i : Fin 4, σ (σ i) = i := fun i ↦ by fin_cases i <;> rfl
  let a' := rename σ a
  let b' := rename σ b
  have ha'_deg : ∀ j : Fin 4, a'.degreeOf j ≤ 1 := fun j ↦ by
    have h := degreeOf_rename_of_injective (p := a) σ.injective (σ.symm j)
    rw [Equiv.apply_symm_apply] at h; rw [h]; exact ha _
  have hb'_deg : ∀ j : Fin 4, b'.degreeOf j ≤ 1 := fun j ↦ by
    have h := degreeOf_rename_of_injective (p := b) σ.injective (σ.symm j)
    rw [Equiv.apply_symm_apply] at h; rw [h]; exact hb _
  have ha'0 : a' ≠ 0 := fun h ↦ ha0 (rename_injective σ σ.injective (by rw [map_zero]; exact h))
  have hb'0 : b' ≠ 0 := fun h ↦ hb0 (rename_injective σ σ.injective (by rw [map_zero]; exact h))
  have hrel' : IsRelPrime a' b' := fun g hga hgb ↦ by
    have h1 : rename σ g ∣ a := by
      obtain ⟨w, hw⟩ := hga
      refine ⟨rename σ w, ?_⟩
      have := congrArg (rename σ) hw
      rw [map_mul, rename_rename] at this
      have hid : (σ : Fin 4 → Fin 4) ∘ (σ : Fin 4 → Fin 4) = id := funext hσ_inv
      rwa [hid, rename_id] at this
    have h2 : rename σ g ∣ b := by
      obtain ⟨w, hw⟩ := hgb
      refine ⟨rename σ w, ?_⟩
      have := congrArg (rename σ) hw
      rw [map_mul, rename_rename] at this
      have hid : (σ : Fin 4 → Fin 4) ∘ (σ : Fin 4 → Fin 4) = id := funext hσ_inv
      rwa [hid, rename_id] at this
    have hu := hrel h1 h2
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    have hgw : g * rename σ w = 1 := by
      have := congrArg (rename σ) hw
      rw [map_mul, map_one, rename_rename] at this
      have hid : (σ : Fin 4 → Fin 4) ∘ (σ : Fin 4 → Fin 4) = id := funext hσ_inv
      rwa [hid, rename_id] at this
    exact ⟨⟨g, rename σ w, hgw, by rw [mul_comm]; exact hgw⟩, rfl⟩
  have hpd_ren : ∀ (j : Fin 4) (Q : MvPolynomial (Fin 4) K), pderiv j (rename σ Q) = rename σ (pderiv (σ j) Q) := by
    intro j Q
    induction Q using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, rename_X, Derivation.leibniz, smul_eq_mul, ih, pderiv_X, Pi.single_apply, map_add]
      have hiff : σ i = j ↔ i = σ j := ⟨fun h ↦ by rw [← h, hσ_inv], fun h ↦ by rw [h, hσ_inv]⟩
      by_cases hij : i = σ j
      · subst hij; simp [hσ_inv]
      · simp [hij, mt hiff.mp hij]
  have hσ1 : σ 1 = 0 := rfl
  have hσ3 : σ 3 = 2 := rfl
  have hpd3' : pderivFrac 3 (toRat a' / toRat b') ≠ 0 := by
    rw [pderivFrac_div_toRat 3 a' b' hb'0]
    intro h0; apply hpd2
    rw [pderivFrac_div_toRat 2 a b hb0]
    have hnum0 : pderiv 3 a' * b' - a' * pderiv 3 b' = 0 := by
      have h1 := (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 2 (toRat_ne_zero_iff.mpr hb'0))
      rw [← toRat_mul, ← toRat_mul, ← toRat_sub, toRat_eq_zero_iff] at h1; exact h1
    have hnum : rename σ (pderiv 2 a * b - a * pderiv 2 b) = 0 := by
      have h3a : pderiv 3 a' = rename σ (pderiv 2 a) := by rw [← hσ3]; exact hpd_ren 3 a
      have h3b : pderiv 3 b' = rename σ (pderiv 2 b) := by rw [← hσ3]; exact hpd_ren 3 b
      rw [map_sub, map_mul, map_mul, ← h3a, ← h3b]; exact hnum0
    have hnum' : pderiv 2 a * b - a * pderiv 2 b = 0 := rename_injective σ σ.injective (by rw [map_zero]; exact hnum)
    rw [← toRat_mul, ← toRat_mul, ← toRat_sub, hnum', toRat_zero, zero_div]
  have hq'_zero : ∀ (j : Fin 4), (j = 0 ∨ j = 2) →
      pderivFrac j (pderivFrac 1 (toRat a' / toRat b') / pderivFrac 3 (toRat a' / toRat b')) = 0 := by
    intro j hj
    have hr_j : pderivFrac (σ j) (pderivFrac 0 (toRat a / toRat b) / pderivFrac 2 (toRat a / toRat b)) = 0 := by
      rcases hj with rfl | rfl
      · exact hr1
      · exact hr3
    have hW0_2 : pderivFrac (σ j) (toRat (pderiv 0 a * b - a * pderiv 0 b) / toRat (pderiv 2 a * b - a * pderiv 2 b)) = 0 := by
      have heq : pderivFrac 0 (toRat a / toRat b) / pderivFrac 2 (toRat a / toRat b) =
          toRat (pderiv 0 a * b - a * pderiv 0 b) / toRat (pderiv 2 a * b - a * pderiv 2 b) := by
        rw [pderivFrac_div_toRat 0 a b hb0, pderivFrac_div_toRat 2 a b hb0,
          div_div_div_cancel_right₀ (pow_ne_zero 2 (toRat_ne_zero_iff.mpr hb0))]
        simp only [toRat_sub, toRat_mul]
      rwa [← heq]
    have hW2_ne : pderiv 2 a * b - a * pderiv 2 b ≠ 0 := by
      intro hz; apply hpd2
      rw [pderivFrac_div_toRat 2 a b hb0, ← toRat_mul, ← toRat_mul, ← toRat_sub, hz, toRat_zero, zero_div]
    rw [pderivFrac_div_toRat (σ j) _ _ hW2_ne, div_eq_zero_iff] at hW0_2
    have hpoly : pderiv (σ j) (pderiv 0 a * b - a * pderiv 0 b) * (pderiv 2 a * b - a * pderiv 2 b) -
        (pderiv 0 a * b - a * pderiv 0 b) * pderiv (σ j) (pderiv 2 a * b - a * pderiv 2 b) = 0 := by
      have h1 := hW0_2.resolve_right (pow_ne_zero 2 (toRat_ne_zero_iff.mpr hW2_ne))
      rw [← toRat_mul, ← toRat_mul, ← toRat_sub, toRat_eq_zero_iff] at h1; exact h1
    have heq' : pderivFrac 1 (toRat a' / toRat b') / pderivFrac 3 (toRat a' / toRat b') =
        toRat (pderiv 1 a' * b' - a' * pderiv 1 b') / toRat (pderiv 3 a' * b' - a' * pderiv 3 b') := by
      rw [pderivFrac_div_toRat 1 a' b' hb'0, pderivFrac_div_toRat 3 a' b' hb'0,
        div_div_div_cancel_right₀ (pow_ne_zero 2 (toRat_ne_zero_iff.mpr hb'0))]
      simp only [toRat_sub, toRat_mul]
    have hW3'_ne : pderiv 3 a' * b' - a' * pderiv 3 b' ≠ 0 := by
      intro hz; apply hpd3'
      rw [pderivFrac_div_toRat 3 a' b' hb'0, ← toRat_mul, ← toRat_mul, ← toRat_sub, hz, toRat_zero, zero_div]
    rw [heq', pderivFrac_div_toRat j _ _ hW3'_ne]
    have hren_eq : pderiv j (pderiv 1 a' * b' - a' * pderiv 1 b') * (pderiv 3 a' * b' - a' * pderiv 3 b') -
        (pderiv 1 a' * b' - a' * pderiv 1 b') * pderiv j (pderiv 3 a' * b' - a' * pderiv 3 b') = 0 := by
      have h1a : pderiv 1 a' = rename σ (pderiv 0 a) := by rw [← hσ1]; exact hpd_ren 1 a
      have h1b : pderiv 1 b' = rename σ (pderiv 0 b) := by rw [← hσ1]; exact hpd_ren 1 b
      have h3a : pderiv 3 a' = rename σ (pderiv 2 a) := by rw [← hσ3]; exact hpd_ren 3 a
      have h3b : pderiv 3 b' = rename σ (pderiv 2 b) := by rw [← hσ3]; exact hpd_ren 3 b
      have h1 : pderiv 1 a' * b' - a' * pderiv 1 b' = rename σ (pderiv 0 a * b - a * pderiv 0 b) := by
        rw [map_sub, map_mul, map_mul, h1a, h1b]
      have h3 : pderiv 3 a' * b' - a' * pderiv 3 b' = rename σ (pderiv 2 a * b - a * pderiv 2 b) := by
        rw [map_sub, map_mul, map_mul, h3a, h3b]
      rw [h1, h3, hpd_ren j, hpd_ren j, ← map_mul, ← map_mul, ← map_sub, hpoly, map_zero]
    rw [← toRat_mul, ← toRat_mul, ← toRat_sub, hren_eq, toRat_zero, zero_div]
  obtain ⟨a0', b0', u0, u2, v0, v2, m11, m12, m21, m22, ha0'd, hb0'd, ha0'v, hb0'v, ha'_1, hb'_1⟩ :=
    sep_one_pair_of_slope ha'_deg hb'_deg ha'0 hb'0 hrel' hpd3' (hq'_zero 0 (Or.inl rfl)) (hq'_zero 2 (Or.inr rfl))
  let a0 := rename σ a0'
  let b0 := rename σ b0'
  have ha0_deg : ∀ j : Fin 4, a0.degreeOf j ≤ 1 := fun j ↦ by
    have h := degreeOf_rename_of_injective (p := a0') σ.injective (σ.symm j)
    rw [Equiv.apply_symm_apply] at h; rw [h]; exact ha0'd _
  have hb0_deg : ∀ j : Fin 4, b0.degreeOf j ≤ 1 := fun j ↦ by
    have h := degreeOf_rename_of_injective (p := b0') σ.injective (σ.symm j)
    rw [Equiv.apply_symm_apply] at h; rw [h]; exact hb0'd _
  have ha0_v : a0.vars ⊆ {0, 2} := fun v hv ↦ by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename σ a0' hv)
    have hw' := ha0'v hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
    rcases hw' with rfl | rfl <;> decide
  have hb0_v : b0.vars ⊆ {0, 2} := fun v hv ↦ by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename σ b0' hv)
    have hw' := hb0'v hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
    rcases hw' with rfl | rfl <;> decide
  have hren_self : ∀ Q : MvPolynomial (Fin 4) K, rename σ (rename σ Q) = Q := fun Q ↦ by
    rw [rename_rename, show (σ : Fin 4 → Fin 4) ∘ (σ : Fin 4 → Fin 4) = id from funext hσ_inv,
      rename_id, AlgHom.id_apply]
  let F1 := rename σ (C m11 * aeval (![X 0, C u0, X 2, C u2] : Fin 4 → MvPolynomial (Fin 4) K) a' +
      C m12 * aeval (![X 0, C v0, X 2, C v2] : Fin 4 → MvPolynomial (Fin 4) K) a')
  let F2 := rename σ (C m21 * aeval (![X 0, C u0, X 2, C u2] : Fin 4 → MvPolynomial (Fin 4) K) a' +
      C m22 * aeval (![X 0, C v0, X 2, C v2] : Fin 4 → MvPolynomial (Fin 4) K) a')
  let F3 := rename σ (C m11 * aeval (![X 0, C u0, X 2, C u2] : Fin 4 → MvPolynomial (Fin 4) K) b' +
      C m12 * aeval (![X 0, C v0, X 2, C v2] : Fin 4 → MvPolynomial (Fin 4) K) b')
  let F4 := rename σ (C m21 * aeval (![X 0, C u0, X 2, C u2] : Fin 4 → MvPolynomial (Fin 4) K) b' +
      C m22 * aeval (![X 0, C v0, X 2, C v2] : Fin 4 → MvPolynomial (Fin 4) K) b')
  have ha_2 : a = F1 * b0 + F2 * a0 := by
    have h := congrArg (rename σ) ha'_1
    rw [hren_self a, map_add, map_mul, map_mul] at h; exact h
  have hb_2 : b = F3 * b0 + F4 * a0 := by
    have h := congrArg (rename σ) hb'_1
    rw [hren_self b, map_add, map_mul, map_mul] at h; exact h
  have hF_v : F1.vars ⊆ {1, 3} ∧ F2.vars ⊆ {1, 3} ∧ F3.vars ⊆ {1, 3} ∧ F4.vars ⊆ {1, 3} := by
    have hsub02 : ∀ (c1 c2 : K) (Q : MvPolynomial (Fin 4) K),
        (rename σ (C c1 * aeval (![X 0, C u0, X 2, C u2] : Fin 4 → MvPolynomial (Fin 4) K) Q +
          C c2 * aeval (![X 0, C v0, X 2, C v2] : Fin 4 → MvPolynomial (Fin 4) K) Q)).vars ⊆ {1, 3} := by
      intro c1 c2 Q v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename σ _ hv)
      have hv02 : ∀ (p1 p3 : K), (aeval (![X 0, C p1, X 2, C p3] : Fin 4 → MvPolynomial (Fin 4) K) Q).vars ⊆ {0, 2} :=
        fun p1 p3 ↦ by
        have haux : ∀ R : MvPolynomial (Fin 4) K,
            (aeval (![X 0, C p1, X 2, C p3] : Fin 4 → MvPolynomial (Fin 4) K) R).vars ⊆ {0, 2} := fun R ↦ by
          induction R using MvPolynomial.induction_on with
          | C r => rw [aeval_C]; simp [vars_C]
          | add p q hp hq => rw [map_add]; exact (vars_add_subset _ _).trans (Finset.union_subset hp hq)
          | mul_X p j ih =>
            rw [map_mul, aeval_X]
            refine (vars_mul _ _).trans (Finset.union_subset ih ?_)
            fin_cases j <;> simp [vars_C, vars_X]
        exact haux Q
      have hw02 : w ∈ ({0, 2} : Finset (Fin 4)) := by
        rcases Finset.mem_union.mp (vars_add_subset _ _ hw) with h | h
        · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
          · simp [vars_C] at h'
          · exact hv02 u0 u2 h'
        · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
          · simp [vars_C] at h'
          · exact hv02 v0 v2 h'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw02
      rcases hw02 with rfl | rfl <;> decide
    exact ⟨hsub02 m11 m12 a', hsub02 m21 m22 a', hsub02 m11 m12 b', hsub02 m21 m22 b'⟩
  -- 3. Evaluate `ha_2` and `hb_2` under `evA` and `evB` and substitute directly into `ha_1` and `hb_1`!!
  let evA : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K := aeval (![X 0, C x1, X 2, C x3] : Fin 4 → MvPolynomial (Fin 4) K)
  let evB : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K := aeval (![X 0, C y1, X 2, C y3] : Fin 4 → MvPolynomial (Fin 4) K)
  have hev_fix02 : ∀ (Q : MvPolynomial (Fin 4) K), Q.vars ⊆ {0, 2} → evA Q = Q ∧ evB Q = Q := by
    intro Q hQv
    have hmem : Q ∈ supported K (↑({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := mem_supported.mpr (by exact_mod_cast hQv)
    rw [supported_eq_adjoin_X] at hmem
    refine Algebra.adjoin_induction (p := fun R _ ↦ evA R = R ∧ evB R = R) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨v, hv, rfl⟩
      have hv' : v = 0 ∨ v = 2 := by
        have := Finset.mem_coe.mp hv; simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this
      rcases hv' with rfl | rfl <;> simp [evA, evB]
    · intro r; simp [evA, evB]
    · intro p q _ _ hp hq; simp [hp.1, hq.1, hp.2, hq.2]
    · intro p q _ _ hp hq; simp [hp.1, hq.1, hp.2, hq.2]
  have hev_const13 : ∀ (Q : MvPolynomial (Fin 4) K), Q.vars ⊆ {1, 3} →
      evA Q = C (MvPolynomial.eval ![0, x1, 0, x3] Q) ∧ evB Q = C (MvPolynomial.eval ![0, y1, 0, y3] Q) := by
    intro Q hQv
    have hmem : Q ∈ supported K (↑({1, 3} : Finset (Fin 4)) : Set (Fin 4)) := mem_supported.mpr (by exact_mod_cast hQv)
    rw [supported_eq_adjoin_X] at hmem
    refine Algebra.adjoin_induction
      (p := fun R _ ↦ evA R = C (MvPolynomial.eval ![0, x1, 0, x3] R) ∧
        evB R = C (MvPolynomial.eval ![0, y1, 0, y3] R)) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨v, hv, rfl⟩
      have hv' : v = 1 ∨ v = 3 := by
        have := Finset.mem_coe.mp hv; simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this
      rcases hv' with rfl | rfl <;> simp [evA, evB]
    · intro r; simp [evA, evB]
    · intro p q _ _ hp hq; simp [hp.1, hq.1, hp.2, hq.2]
    · intro p q _ _ hp hq; simp [hp.1, hq.1, hp.2, hq.2]
  have hevA_a : evA a = C (MvPolynomial.eval ![0, x1, 0, x3] F1) * b0 + C (MvPolynomial.eval ![0, x1, 0, x3] F2) * a0 := by
    rw [ha_2, map_add, map_mul, map_mul, (hev_fix02 b0 hb0_v).1, (hev_fix02 a0 ha0_v).1,
      (hev_const13 F1 hF_v.1).1, (hev_const13 F2 hF_v.2.1).1]
  have hevB_a : evB a = C (MvPolynomial.eval ![0, y1, 0, y3] F1) * b0 + C (MvPolynomial.eval ![0, y1, 0, y3] F2) * a0 := by
    rw [ha_2, map_add, map_mul, map_mul, (hev_fix02 b0 hb0_v).2, (hev_fix02 a0 ha0_v).2,
      (hev_const13 F1 hF_v.1).2, (hev_const13 F2 hF_v.2.1).2]
  have hevA_b : evA b = C (MvPolynomial.eval ![0, x1, 0, x3] F3) * b0 + C (MvPolynomial.eval ![0, x1, 0, x3] F4) * a0 := by
    rw [hb_2, map_add, map_mul, map_mul, (hev_fix02 b0 hb0_v).1, (hev_fix02 a0 ha0_v).1,
      (hev_const13 F3 hF_v.2.2.1).1, (hev_const13 F4 hF_v.2.2.2).1]
  have hevB_b : evB b = C (MvPolynomial.eval ![0, y1, 0, y3] F3) * b0 + C (MvPolynomial.eval ![0, y1, 0, y3] F4) * a0 := by
    rw [hb_2, map_add, map_mul, map_mul, (hev_fix02 b0 hb0_v).2, (hev_fix02 a0 ha0_v).2,
      (hev_const13 F3 hF_v.2.2.1).2, (hev_const13 F4 hF_v.2.2.2).2]
  refine ⟨a0, b0, c0, d0,
    k21 * MvPolynomial.eval ![0, x1, 0, x3] F2 + k22 * MvPolynomial.eval ![0, y1, 0, y3] F2,
    k11 * MvPolynomial.eval ![0, x1, 0, x3] F2 + k12 * MvPolynomial.eval ![0, y1, 0, y3] F2,
    k21 * MvPolynomial.eval ![0, x1, 0, x3] F1 + k22 * MvPolynomial.eval ![0, y1, 0, y3] F1,
    k11 * MvPolynomial.eval ![0, x1, 0, x3] F1 + k12 * MvPolynomial.eval ![0, y1, 0, y3] F1,
    k21 * MvPolynomial.eval ![0, x1, 0, x3] F4 + k22 * MvPolynomial.eval ![0, y1, 0, y3] F4,
    k11 * MvPolynomial.eval ![0, x1, 0, x3] F4 + k12 * MvPolynomial.eval ![0, y1, 0, y3] F4,
    k21 * MvPolynomial.eval ![0, x1, 0, x3] F3 + k22 * MvPolynomial.eval ![0, y1, 0, y3] F3,
    k11 * MvPolynomial.eval ![0, x1, 0, x3] F3 + k12 * MvPolynomial.eval ![0, y1, 0, y3] F3,
    ha0_deg, hb0_deg, hc0d, hd0d, ha0_v, hb0_v, hc0v, hd0v, ?_, ?_⟩
  · change a = (C k11 * evA a + C k12 * evB a) * d0 + (C k21 * evA a + C k22 * evB a) * c0 at ha_1
    rw [ha_1, hevA_a, hevB_a]; simp only [map_add, map_mul]; ring
  · change b = (C k11 * evA b + C k12 * evB b) * d0 + (C k21 * evA b + C k22 * evB b) * c0 at hb_1
    rw [hb_1, hevA_b, hevB_b]; simp only [map_add, map_mul]; ring

/-- **Direct bridge from `Face12RankLE2` two-pair slopes to `Edge2PairRankLE2 P`!** -/
theorem edge2PairRankLE2_of_face12_slopes [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hrel : IsRelPrime a b)
    (hpd2 : pderivFrac 2 (toRat a / toRat b) ≠ 0)
    (hpd3 : pderivFrac 3 (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0)
    (hP : C (p * s - q * r) * P =
          C κ * (rename face12LoMap a * (C p * rename face12HiMap b - C r * rename face12HiMap a) -
                 rename face12LoMap b * (C s * rename face12HiMap a - C q * rename face12HiMap b)))
    (hq0 : pderivFrac 0 (pderivFrac 1 (toRat a / toRat b) / pderivFrac 3 (toRat a / toRat b)) = 0)
    (hq2 : pderivFrac 2 (pderivFrac 1 (toRat a / toRat b) / pderivFrac 3 (toRat a / toRat b)) = 0)
    (hr1 : pderivFrac 1 (pderivFrac 0 (toRat a / toRat b) / pderivFrac 2 (toRat a / toRat b)) = 0)
    (hr3 : pderivFrac 3 (pderivFrac 0 (toRat a / toRat b) / pderivFrac 2 (toRat a / toRat b)) = 0) :
    Edge2PairRankLE2 P := by
  obtain ⟨a0, b0, c0, d0, α11, α10, α01, α00, β11, β10, β01, β00,
    ha0d, hb0d, hc0d, hd0d, ha0v, hb0v, hc0v, hd0v, ha_eq, hb_eq⟩ :=
    sep_two_pairs_of_slopes ha hb ha0 hb0 hrel hpd2 hpd3 hq0 hq2 hr1 hr3
  let A_pair : Fin 4 → MvPolynomial (Fin 8) K :=
    ![rename face12LoMap b0, rename face12LoMap d0, rename face12HiMap b0, rename face12HiMap d0]
  let B_pair : Fin 4 → MvPolynomial (Fin 8) K :=
    ![rename face12LoMap a0, rename face12LoMap c0, rename face12HiMap a0, rename face12HiMap c0]
  let qa_lo : MvPolynomial (Fin 4) K := C α00 * X 0 * X 1 + C α01 * X 0 + C α10 * X 1 + C α11
  let qb_lo : MvPolynomial (Fin 4) K := C β00 * X 0 * X 1 + C β01 * X 0 + C β10 * X 1 + C β11
  let qa_hi : MvPolynomial (Fin 4) K := C α00 * X 2 * X 3 + C α01 * X 2 + C α10 * X 3 + C α11
  let qb_hi : MvPolynomial (Fin 4) K := C β00 * X 2 * X 3 + C β01 * X 2 + C β10 * X 3 + C β11
  let Q4 : MvPolynomial (Fin 4) K :=
    C ((p * s - q * r)⁻¹ * κ) * (qa_lo * (C p * qb_hi - C r * qa_hi) - qb_lo * (C s * qa_hi - C q * qb_hi))
  have hdeg_lin : ∀ (i j : Fin 4) (hij : i ≠ j) (c00 c01 c10 c11 : K) (w : Fin 4),
      (C c00 * X i * X j + C c01 * X i + C c10 * X j + C c11 : MvPolynomial (Fin 4) K).degreeOf w ≤
        if w = i ∨ w = j then 1 else 0 := by
    intro i j hij c00 c01 c10 c11 w
    have hX : ∀ t : Fin 4, (X t : MvPolynomial (Fin 4) K).degreeOf w = if w = t then 1 else 0 := fun t ↦ by
      rw [degreeOf_X]
    refine (degreeOf_add_le w _ _).trans (max_le ((degreeOf_add_le w _ _).trans (max_le
      ((degreeOf_add_le w _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    · refine (degreeOf_mul_le w _ _).trans ?_
      have h1 : (C c00 * X i : MvPolynomial (Fin 4) K).degreeOf w ≤ if w = i then 1 else 0 :=
        (degreeOf_mul_le w _ _).trans (by rw [degreeOf_C, hX]; simp)
      rw [hX]
      by_cases hwi : w = i
      · subst hwi; simp only [hij, ↓reduceIte, or_false, add_zero] at h1 ⊢; exact h1
      · by_cases hwj : w = j
        · subst hwj; simp only [hwi, ↓reduceIte, false_or] at h1 ⊢; omega
        · simp only [hwi, hwj, ↓reduceIte, or_self, add_zero] at h1 ⊢; exact h1
    · refine (degreeOf_mul_le w _ _).trans ?_; rw [degreeOf_C, hX]
      by_cases hwi : w = i <;> by_cases hwj : w = j <;> simp [hwi, hwj] <;> split_ifs <;> omega
    · refine (degreeOf_mul_le w _ _).trans ?_; rw [degreeOf_C, hX]
      by_cases hwi : w = i <;> by_cases hwj : w = j <;> simp [hwi, hwj] <;> split_ifs <;> omega
    · rw [degreeOf_C]; split_ifs <;> simp
  have hQ4_deg : ∀ w : Fin 4, Q4.degreeOf w ≤ 1 := fun w ↦ by
    dsimp only [Q4]
    refine (degreeOf_mul_le w _ _).trans ?_; rw [degreeOf_C, zero_add]
    have hlo_a : qa_lo.degreeOf w ≤ if w = 0 ∨ w = 1 then 1 else 0 := hdeg_lin 0 1 (by decide) α00 α01 α10 α11 w
    have hlo_b : qb_lo.degreeOf w ≤ if w = 0 ∨ w = 1 then 1 else 0 := hdeg_lin 0 1 (by decide) β00 β01 β10 β11 w
    have hhi_a : qa_hi.degreeOf w ≤ if w = 2 ∨ w = 3 then 1 else 0 := hdeg_lin 2 3 (by decide) α00 α01 α10 α11 w
    have hhi_b : qb_hi.degreeOf w ≤ if w = 2 ∨ w = 3 then 1 else 0 := hdeg_lin 2 3 (by decide) β00 β01 β10 β11 w
    have hcomb_hi : ∀ (c1 c2 : K), (C c1 * qb_hi - C c2 * qa_hi).degreeOf w ≤ if w = 2 ∨ w = 3 then 1 else 0 :=
      fun c1 c2 ↦ (degreeOf_sub_le w _ _).trans (max_le
        ((degreeOf_mul_le w _ _).trans (by rw [degreeOf_C, zero_add]; exact hhi_b))
        ((degreeOf_mul_le w _ _).trans (by rw [degreeOf_C, zero_add]; exact hhi_a)))
    have hcomb_hi' : ∀ (c1 c2 : K), (C c1 * qa_hi - C c2 * qb_hi).degreeOf w ≤ if w = 2 ∨ w = 3 then 1 else 0 :=
      fun c1 c2 ↦ (degreeOf_sub_le w _ _).trans (max_le
        ((degreeOf_mul_le w _ _).trans (by rw [degreeOf_C, zero_add]; exact hhi_a))
        ((degreeOf_mul_le w _ _).trans (by rw [degreeOf_C, zero_add]; exact hhi_b)))
    refine (degreeOf_sub_le w _ _).trans (max_le
      ((degreeOf_mul_le w _ _).trans ?_) ((degreeOf_mul_le w _ _).trans ?_))
    · have h2 := hcomb_hi p r; fin_cases w <;> simp at hlo_a h2 ⊢ <;> omega
    · have h2 := hcomb_hi' s q; fin_cases w <;> simp at hlo_b h2 ⊢ <;> omega
  have hlo_inj : Function.Injective face12LoMap := by decide
  have hhi_inj : Function.Injective face12HiMap := by decide
  have hMA_ren : ∀ (emb : Fin 4 → Fin 8) (hinj : Function.Injective emb) (R : MvPolynomial (Fin 4) K),
      (∀ j : Fin 4, R.degreeOf j ≤ 1) → PolyMA (rename emb R) := by
    intro emb hinj R hR v
    by_cases hv : ∃ j : Fin 4, emb j = v
    · obtain ⟨j, rfl⟩ := hv; rw [degreeOf_rename_of_injective hinj j]; exact hR j
    · push Not at hv
      have hnot : v ∉ (rename emb R).vars := fun hmem ↦ by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (vars_rename emb R hmem); exact hv j hj
      rw [degreeOf_eq_zero_of_notMem_vars hnot]; omega
  have hAB_MA : ∀ k : Fin 4, PolyMA (A_pair k) ∧ PolyMA (B_pair k) := fun k ↦ by
    fin_cases k
    · exact ⟨hMA_ren face12LoMap hlo_inj b0 hb0d, hMA_ren face12LoMap hlo_inj a0 ha0d⟩
    · exact ⟨hMA_ren face12LoMap hlo_inj d0 hd0d, hMA_ren face12LoMap hlo_inj c0 hc0d⟩
    · exact ⟨hMA_ren face12HiMap hhi_inj b0 hb0d, hMA_ren face12HiMap hhi_inj a0 ha0d⟩
    · exact ⟨hMA_ren face12HiMap hhi_inj d0 hd0d, hMA_ren face12HiMap hhi_inj c0 hc0d⟩
  have hAB_vars : ∀ k : Fin 4, (A_pair k).vars ⊆ edge2Slots k ∧ (B_pair k).vars ⊆ edge2Slots k := fun k ↦ by
    have hmap : ∀ (emb : Fin 4 → Fin 8) (S : Finset (Fin 4)) (T : Finset (Fin 8)) (R : MvPolynomial (Fin 4) K),
        (∀ j ∈ S, emb j ∈ T) → R.vars ⊆ S → (rename emb R).vars ⊆ T := fun emb S T R hST hRS v hv ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (vars_rename emb R hv); exact hST j (hRS hj)
    fin_cases k
    · exact ⟨hmap face12LoMap {0, 2} (edge2Slots 0) b0 (by decide) hb0v,
             hmap face12LoMap {0, 2} (edge2Slots 0) a0 (by decide) ha0v⟩
    · exact ⟨hmap face12LoMap {1, 3} (edge2Slots 1) d0 (by decide) hd0v,
             hmap face12LoMap {1, 3} (edge2Slots 1) c0 (by decide) hc0v⟩
    · exact ⟨hmap face12HiMap {0, 2} (edge2Slots 2) b0 (by decide) hb0v,
             hmap face12HiMap {0, 2} (edge2Slots 2) a0 (by decide) ha0v⟩
    · exact ⟨hmap face12HiMap {1, 3} (edge2Slots 3) d0 (by decide) hd0v,
             hmap face12HiMap {1, 3} (edge2Slots 3) c0 (by decide) hc0v⟩
  refine ⟨Q4, A_pair, B_pair, hQ4_deg, hAB_MA, hAB_vars, ?_⟩
  have heval4_prod : ∀ (R_lo R_hi : MvPolynomial (Fin 4) K),
      (∀ j : Fin 4, R_lo.degreeOf j ≤ if j = 0 ∨ j = 1 then 1 else 0) →
      (∀ j : Fin 4, R_hi.degreeOf j ≤ if j = 2 ∨ j = 3 then 1 else 0) →
      eval4Hom (R_lo * R_hi) A_pair B_pair =
        (∑ S ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 4))),
          C (R_lo.coeff (∑ k ∈ S, Finsupp.single k 1)) *
            (∏ k ∈ S, A_pair k) * (∏ k ∈ ({0, 1} : Finset (Fin 4)) \ S, B_pair k)) *
        (∑ T ∈ ({∅, {2}, {3}, {2, 3}} : Finset (Finset (Fin 4))),
          C (R_hi.coeff (∑ k ∈ T, Finsupp.single k 1)) *
            (∏ k ∈ T, A_pair k) * (∏ k ∈ ({2, 3} : Finset (Fin 4)) \ T, B_pair k)) := by
    intro R_lo R_hi hRlo hRhi
    rw [eval4Hom, Finset.sum_mul_sum, ← Finset.sum_product']
    let f : Finset (Fin 4) → Finset (Fin 4) × Finset (Fin 4) := fun U ↦ (U ∩ {0, 1}, U ∩ {2, 3})
    refine Finset.sum_nbij' f (fun p ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
    · intro U _
      simp only [f, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · by_cases h0 : (0 : Fin 4) ∈ U <;> by_cases h1 : (1 : Fin 4) ∈ U
        · right; right; right; ext x; fin_cases x <;> simp [h0, h1]
        · right; left; ext x; fin_cases x <;> simp [h0, h1]
        · right; right; left; ext x; fin_cases x <;> simp [h0, h1]
        · left; ext x; fin_cases x <;> simp [h0, h1]
      · by_cases h2 : (2 : Fin 4) ∈ U <;> by_cases h3 : (3 : Fin 4) ∈ U
        · right; right; right; ext x; fin_cases x <;> simp [h2, h3]
        · right; left; ext x; fin_cases x <;> simp [h2, h3]
        · right; right; left; ext x; fin_cases x <;> simp [h2, h3]
        · left; ext x; fin_cases x <;> simp [h2, h3]
    · intro _ _; exact Finset.mem_univ _
    · intro U _; dsimp only [f]; ext x; fin_cases x <;> simp
    · rintro ⟨S, T⟩ hST
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hST
      dsimp only [f]; ext1
      · rcases hST.1 with rfl | rfl | rfl | rfl <;> rcases hST.2 with rfl | rfl | rfl | rfl <;> decide
      · rcases hST.1 with rfl | rfl | rfl | rfl <;> rcases hST.2 with rfl | rfl | rfl | rfl <;> decide
    · intro U _
      dsimp only [f]
      set S := U ∩ {0, 1}; set T := U ∩ {2, 3}
      have hdisj : Disjoint S T := by
        rw [Finset.disjoint_iff_inter_eq_empty]; ext x; fin_cases x <;> simp [S, T]
      have hU : U = S ∪ T := by ext x; fin_cases x <;> simp [S, T]
      have hUc : Uᶜ = ({0, 1} \ S) ∪ ({2, 3} \ T) := by ext x; fin_cases x <;> simp [S, T]
      have hdisjc : Disjoint ({0, 1} \ S) ({2, 3} \ T) := by
        rw [Finset.disjoint_iff_inter_eq_empty]; ext x; fin_cases x <;> simp
      have hcoeff : (R_lo * R_hi).coeff (∑ k ∈ U, Finsupp.single k 1) =
          R_lo.coeff (∑ k ∈ S, Finsupp.single k 1) * R_hi.coeff (∑ k ∈ T, Finsupp.single k 1) := by
        rw [MvPolynomial.coeff_mul]
        have hsum_eq : (∑ k ∈ S, Finsupp.single k (1 : ℕ)) + (∑ k ∈ T, Finsupp.single k 1) =
            ∑ k ∈ U, Finsupp.single k 1 := by rw [hU, Finset.sum_union hdisj]
        rw [Finset.sum_eq_single (∑ k ∈ S, Finsupp.single k 1, ∑ k ∈ T, Finsupp.single k 1)]
        · rintro ⟨m, n⟩ hmn hne
          rw [Finset.mem_antidiagonal] at hmn
          by_contra hnz
          have hm : m ∈ R_lo.support := mem_support_iff.mpr (left_ne_zero_of_mul hnz)
          have hn : n ∈ R_hi.support := mem_support_iff.mpr (right_ne_zero_of_mul hnz)
          have hm_deg : ∀ j : Fin 4, m j ≤ if j = 0 ∨ j = 1 then 1 else 0 := fun j ↦
            (degreeOf_eq_sup j R_lo ▸ Finset.le_sup (f := fun d : Fin 4 →₀ ℕ ↦ d j) hm).trans (hRlo j)
          have hn_deg : ∀ j : Fin 4, n j ≤ if j = 2 ∨ j = 3 then 1 else 0 := fun j ↦
            (degreeOf_eq_sup j R_hi ▸ Finset.le_sup (f := fun d : Fin 4 →₀ ℕ ↦ d j) hn).trans (hRhi j)
          apply hne; ext1
          · ext j
            have h1 := congrArg (fun d : Fin 4 →₀ ℕ ↦ d j) (hmn.trans hsum_eq.symm)
            simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply] at h1 ⊢
            have hmj := hm_deg j; have hnj := hn_deg j
            fin_cases j <;> simp [S, T] at hmj hnj h1 ⊢ <;> omega
          · ext j
            have h1 := congrArg (fun d : Fin 4 →₀ ℕ ↦ d j) (hmn.trans hsum_eq.symm)
            simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply] at h1 ⊢
            have hmj := hm_deg j; have hnj := hn_deg j
            fin_cases j <;> simp [S, T] at hmj hnj h1 ⊢ <;> omega
        · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr hsum_eq) hnot
      rw [hcoeff, C_mul, hUc, hU, Finset.prod_union hdisj, Finset.prod_union hdisjc]
      ring
  have heval4_sub : ∀ Q1 Q2 : MvPolynomial (Fin 4) K,
      eval4Hom (Q1 - Q2) A_pair B_pair = eval4Hom Q1 A_pair B_pair - eval4Hom Q2 A_pair B_pair := fun Q1 Q2 ↦ by
    simp only [eval4Hom, coeff_sub, map_sub, sub_mul, Finset.sum_sub_distrib]
  have heval_lo : ∀ (c00 c01 c10 c11 : K),
      (∑ S ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 4))),
        C ((C c00 * X 0 * X 1 + C c01 * X 0 + C c10 * X 1 + C c11 : MvPolynomial (Fin 4) K).coeff
          (∑ k ∈ S, Finsupp.single k 1)) *
          (∏ k ∈ S, A_pair k) * (∏ k ∈ ({0, 1} : Finset (Fin 4)) \ S, B_pair k)) =
      C c11 * rename face12LoMap a0 * rename face12LoMap c0 +
      C c10 * rename face12LoMap a0 * rename face12LoMap d0 +
      C c01 * rename face12LoMap b0 * rename face12LoMap c0 +
      C c00 * rename face12LoMap b0 * rename face12LoMap d0 := by
    intro c00 c01 c10 c11
    have hcoeff : ∀ (m : Fin 4 →₀ ℕ),
        (C c00 * X 0 * X 1 + C c01 * X 0 + C c10 * X 1 + C c11 : MvPolynomial (Fin 4) K).coeff m =
        (if m = Finsupp.single 0 1 + Finsupp.single 1 1 then c00 else 0) +
        (if m = Finsupp.single 0 1 then c01 else 0) +
        (if m = Finsupp.single 1 1 then c10 else 0) +
        (if m = 0 then c11 else 0) := fun m ↦ by
      have h1 : (C c00 * X 0 * X 1 : MvPolynomial (Fin 4) K) =
          monomial (Finsupp.single 0 1 + Finsupp.single 1 1) c00 := by
        rw [monomial_add_single, monomial_eq]; simp [Finsupp.prod_single_index, mul_assoc]
      have h2 : (C c01 * X 0 : MvPolynomial (Fin 4) K) = monomial (Finsupp.single 0 1) c01 := by
        simpa using C_mul_X_pow_eq_monomial (s := (0 : Fin 4)) (n := 1) (a := c01)
      have h3 : (C c10 * X 1 : MvPolynomial (Fin 4) K) = monomial (Finsupp.single 1 1) c10 := by
        simpa using C_mul_X_pow_eq_monomial (s := (1 : Fin 4)) (n := 1) (a := c10)
      rw [h1, h2, h3, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
        coeff_monomial, coeff_monomial, coeff_monomial, coeff_C]
      simp [eq_comm]
    rw [Finset.sum_insert (by decide : (∅ : Finset (Fin 4)) ∉ ({{0}, {1}, {0, 1}} : Finset (Finset (Fin 4)))),
        Finset.sum_insert (by decide : ({0} : Finset (Fin 4)) ∉ ({{1}, {0, 1}} : Finset (Finset (Fin 4)))),
        Finset.sum_insert (by decide : ({1} : Finset (Fin 4)) ∉ ({{0, 1}} : Finset (Finset (Fin 4)))),
        Finset.sum_singleton]
    simp only [hcoeff]
    have hne : (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1 ≠ 0) ∧
        (Finsupp.single (0 : Fin 4) 1 ≠ 0) ∧ (Finsupp.single (1 : Fin 4) 1 ≠ 0) ∧
        (Finsupp.single (0 : Fin 4) 1 ≠ Finsupp.single 1 1) ∧
        (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1 ≠ Finsupp.single 0 1) ∧
        (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1 ≠ Finsupp.single 1 1) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
      · have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) h; simp at this
      · have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) h; simp at this
      · have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 1) h; simp at this
      · have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) h; simp at this
      · have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 1) h; simp at this
      · have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) h; simp at this
    simp only [Finset.sum_empty, Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
      hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2,
      hne.1.symm, hne.2.1.symm, hne.2.2.1.symm, hne.2.2.2.1.symm, hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm,
      ↓reduceIte, add_zero, zero_add, Finset.prod_empty, Finset.prod_singleton,
      Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1),
      show ({0, 1} : Finset (Fin 4)) \ ∅ = {0, 1} by decide,
      show ({0, 1} : Finset (Fin 4)) \ {0} = {1} by decide,
      show ({0, 1} : Finset (Fin 4)) \ {1} = {0} by decide,
      show ({0, 1} : Finset (Fin 4)) \ {0, 1} = ∅ by decide,
      A_pair, B_pair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  have heval_hi : ∀ (c00 c01 c10 c11 : K),
      (∑ T ∈ ({∅, {2}, {3}, {2, 3}} : Finset (Finset (Fin 4))),
        C ((C c00 * X 2 * X 3 + C c01 * X 2 + C c10 * X 3 + C c11 : MvPolynomial (Fin 4) K).coeff
          (∑ k ∈ T, Finsupp.single k 1)) *
          (∏ k ∈ T, A_pair k) * (∏ k ∈ ({2, 3} : Finset (Fin 4)) \ T, B_pair k)) =
      C c11 * rename face12HiMap a0 * rename face12HiMap c0 +
      C c10 * rename face12HiMap a0 * rename face12HiMap d0 +
      C c01 * rename face12HiMap b0 * rename face12HiMap c0 +
      C c00 * rename face12HiMap b0 * rename face12HiMap d0 := by
    intro c00 c01 c10 c11
    have hcoeff : ∀ (m : Fin 4 →₀ ℕ),
        (C c00 * X 2 * X 3 + C c01 * X 2 + C c10 * X 3 + C c11 : MvPolynomial (Fin 4) K).coeff m =
        (if m = Finsupp.single 2 1 + Finsupp.single 3 1 then c00 else 0) +
        (if m = Finsupp.single 2 1 then c01 else 0) +
        (if m = Finsupp.single 3 1 then c10 else 0) +
        (if m = 0 then c11 else 0) := fun m ↦ by
      have h1 : (C c00 * X 2 * X 3 : MvPolynomial (Fin 4) K) =
          monomial (Finsupp.single 2 1 + Finsupp.single 3 1) c00 := by
        rw [monomial_add_single, monomial_eq]; simp [Finsupp.prod_single_index, mul_assoc]
      have h2 : (C c01 * X 2 : MvPolynomial (Fin 4) K) = monomial (Finsupp.single 2 1) c01 := by
        simpa using C_mul_X_pow_eq_monomial (s := (2 : Fin 4)) (n := 1) (a := c01)
      have h3 : (C c10 * X 3 : MvPolynomial (Fin 4) K) = monomial (Finsupp.single 3 1) c10 := by
        simpa using C_mul_X_pow_eq_monomial (s := (3 : Fin 4)) (n := 1) (a := c10)
      rw [h1, h2, h3, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
        coeff_monomial, coeff_monomial, coeff_monomial, coeff_C]
      simp [eq_comm]
    rw [Finset.sum_insert (by decide : (∅ : Finset (Fin 4)) ∉ ({{2}, {3}, {2, 3}} : Finset (Finset (Fin 4)))),
        Finset.sum_insert (by decide : ({2} : Finset (Fin 4)) ∉ ({{3}, {2, 3}} : Finset (Finset (Fin 4)))),
        Finset.sum_insert (by decide : ({3} : Finset (Fin 4)) ∉ ({{2, 3}} : Finset (Finset (Fin 4)))),
        Finset.sum_singleton]
    simp only [hcoeff]
    have hne : (Finsupp.single (2 : Fin 4) 1 + Finsupp.single 3 1 ≠ 0) ∧
        (Finsupp.single (2 : Fin 4) 1 ≠ 0) ∧ (Finsupp.single (3 : Fin 4) 1 ≠ 0) ∧
        (Finsupp.single (2 : Fin 4) 1 ≠ Finsupp.single 3 1) ∧
        (Finsupp.single (2 : Fin 4) 1 + Finsupp.single 3 1 ≠ Finsupp.single 2 1) ∧
        (Finsupp.single (2 : Fin 4) 1 + Finsupp.single 3 1 ≠ Finsupp.single 3 1) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
      · have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) h; simp at this
      · have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) h; simp at this
      · have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 3) h; simp at this
      · have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) h; simp at this
      · have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 3) h; simp at this
      · have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) h; simp at this
    simp only [Finset.sum_empty, Finset.sum_singleton, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
      hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2,
      hne.1.symm, hne.2.1.symm, hne.2.2.1.symm, hne.2.2.2.1.symm, hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm,
      ↓reduceIte, add_zero, zero_add, Finset.prod_empty, Finset.prod_singleton,
      Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3),
      show ({2, 3} : Finset (Fin 4)) \ ∅ = {2, 3} by decide,
      show ({2, 3} : Finset (Fin 4)) \ {2} = {3} by decide,
      show ({2, 3} : Finset (Fin 4)) \ {3} = {2} by decide,
      show ({2, 3} : Finset (Fin 4)) \ {2, 3} = ∅ by decide]
    have hA2 : A_pair 2 = rename face12HiMap b0 := rfl
    have hA3 : A_pair 3 = rename face12HiMap d0 := rfl
    have hB2 : B_pair 2 = rename face12HiMap a0 := rfl
    have hB3 : B_pair 3 = rename face12HiMap c0 := rfl
    rw [hA2, hA3, hB2, hB3]
    ring
  have hQ4_eq : eval4Hom Q4 A_pair B_pair =
      C ((p * s - q * r)⁻¹ * κ) *
        (rename face12LoMap a * (C p * rename face12HiMap b - C r * rename face12HiMap a) -
         rename face12LoMap b * (C s * rename face12HiMap a - C q * rename face12HiMap b)) := by
    dsimp only [Q4]
    rw [← eval4Hom_C_mul, heval4_sub]
    have hhi1 : C p * qb_hi - C r * qa_hi =
        C (p * β00 - r * α00) * X 2 * X 3 + C (p * β01 - r * α01) * X 2 +
        C (p * β10 - r * α10) * X 3 + C (p * β11 - r * α11) := by
      dsimp only [qa_hi, qb_hi]; simp only [map_sub, map_mul]; ring
    have hhi2 : C s * qa_hi - C q * qb_hi =
        C (s * α00 - q * β00) * X 2 * X 3 + C (s * α01 - q * β01) * X 2 +
        C (s * α10 - q * β10) * X 3 + C (s * α11 - q * β11) := by
      dsimp only [qa_hi, qb_hi]; simp only [map_sub, map_mul]; ring
    rw [hhi1, hhi2,
      heval4_prod qa_lo _ (hdeg_lin 0 1 (by decide) α00 α01 α10 α11) (hdeg_lin 2 3 (by decide) _ _ _ _),
      heval4_prod qb_lo _ (hdeg_lin 0 1 (by decide) β00 β01 β10 β11) (hdeg_lin 2 3 (by decide) _ _ _ _),
      heval_lo α00 α01 α10 α11, heval_lo β00 β01 β10 β11,
      heval_hi (p * β00 - r * α00) (p * β01 - r * α01) (p * β10 - r * α10) (p * β11 - r * α11),
      heval_hi (s * α00 - q * β00) (s * α01 - q * β01) (s * α10 - q * β10) (s * α11 - q * β11)]
    rw [ha_eq, hb_eq]
    simp only [map_add, map_sub, map_mul, rename_C]
    ring
  rw [hQ4_eq, C_mul, mul_assoc, ← hP, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hdet, C_1, one_mul]

end

end IntegrableSystems.CubeType.O2DirectPhase3
