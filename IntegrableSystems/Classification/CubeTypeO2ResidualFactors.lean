module

public import IntegrableSystems.Classification.CubeTypeO2Residual
public import IntegrableSystems.Classification.CubeTypeO2ConjS2L196

/-!
# Split-level factorization and elementary D1/D2 factor dichotomy for O2 `(R-ds)`

Notes: `docs/conjectures/o2-jet-tower.md` §§84 (Corollary 84.2), 90 (Lemma 90.2),
94 (Proposition 94.2), and 97 (Lemma 97.1, corrected degree bounds).

This module formalizes the algebraic factorization and divisibility infrastructure for the
doubly singular split class `(R-ds)`, independently of `(R-84)` and `(R-reg)`:

1. **Exact degree bounds and 2×2 determinant characterization of `SplitLevel`**:
   - `degreeOf_levelPoly_le`: for `PolyMA R`, `levelPoly R` has multidegree `≤ (1, 3, 3, 1)`.
   - `levelPoly_exp2`: `levelPoly R = d00 + X₀ d10 + X₃ d01 + X₀ X₃ d11`.
   - `splitLevel_iff_det`: `SplitLevel R ↔ d11 * d00 = d10 * d01`.
   - `degreeOf_endpoints_eq_one_iff`: under `PolyMA R` and `SplitLevel R`,
     `degreeOf 0 = 1 ∧ degreeOf 3 = 1 ↔ d11 0 3 (levelPoly R) ≠ 0`.
2. **Over-`K` rank-one factorization and primitive/content decomposition**:
   - `irreducible_X_mul_add_of_isRelPrime`: `X k * a + b` with `a ≠ 0`, `k ∉ a.vars, b.vars`,
     and `IsRelPrime a b` is irreducible of degree `1` in `X k`.
   - `splitLevel_factor_over_K` (Corollary 84.2): from `PolyMA R`, `SplitLevel R`, and
     `levelPoly R ≠ 0`, `levelPoly R = F * G` over `K` with `Aff 0 F`, `3 ∉ F.vars`,
     `Aff 3 G`, `0 ∉ G.vars`.
   - `splitLevel_primitive_factorization` & `splitLevel_primitive_factorization_coords`:
     when both endpoint degrees equal `1`, `levelPoly R = S₀(a₀, a₁, a₂) · ς(a₁, a₂) · c₀(a₁, a₂, y)`
     with `S₀, c₀` irreducible of degree `1` in their respective endpoints, and exact middle-variable
     degree sum bounds `≤ 3`.
3. **Reversal (`revPoly`) correspondence and elementary D1/D2 dichotomy (Proposition 94.2)**:
   - `levelPoly_revPoly_of_coords` and `rev_divisibility_iff`: reversal swaps `S₀` and `c₀`
     and translates the upper-pivot divisibility of `revPoly R` to `S₀ ∣ sLeft * c₀`.
   - `d1_d2_dichotomy` and `d1_d2_dichotomy_vars`: for irreducible `S₀, c₀` with
     `c₀ ∣ S₀ * sRight` and `S₀ ∣ sLeft * c₀`, either `Associated S₀ c₀` (D1) or
     `c₀ ∣ sRight ∧ S₀ ∣ sLeft` (D2), with variable exclusion `0 ∉ c₀.vars ∧ 2 ∉ S₀.vars`.
4. **Corrected degree bounds for (D1) and (D2) (Lemma 97.1)**:
   - `shape_degree_bounds`: sharp degree bounds for (D1) (`d ≤ 2`, `deg ς ≤ (2 - d, 2 - d)`),
     (D2) proportional (`d₁ = e₂ = 1`, `deg ς″ ≤ (1, 1)`), and (D2) non-proportional
     (`d₁ + e₂ ≤ 2`, `deg ς″ ≤ (2 - d₁ - e₂, 2 - d₁ - e₂)`).

## What remains to obtain a normal frame (Lemma 90.2)

Not proved here (left as explicit named propositions / external steps):
* Passing from an arbitrary `PolyMA R`, `SplitLevel R`, `¬ TypeAlpha R` via a generic common
  Möbius map to a frame where `(levelPoly R).degreeOf 0 = 1 ∧ (levelPoly R).degreeOf 3 = 1`
  (`HasFullEndpointDegrees`).
* Connecting `¬ LevelDatumReg R` (over an infinite field `K`) to the algebraic divisibility
  `c₀ ∣ S₀ * rename midToRight ς₂` (which requires showing `γ₀(a₂, φ(a₁, a₂)) ≢ 0` and
  vanishing on the irreducible hypersurface `V(c₀)`).
* The final `(R-ds)` proof is NOT claimed here.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualFactors

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ConjS2
open IntegrableSystems.CubeType.CornerReversal

noncomputable section

variable {K : Type*} [Field K]

/-! ## General polynomial helpers -/

private theorem notMem_vars_of_degreeOf_eq_zero {σ : Type*} [DecidableEq σ]
    {p : MvPolynomial σ K} {k : σ} (h : p.degreeOf k = 0) : k ∉ p.vars := by
  intro hm
  obtain ⟨m, hms, hkm⟩ := (mem_vars_iff_mem_support k).mp hm
  have h1 := monomial_le_degreeOf k hms
  have h2 := Finsupp.mem_support_iff.mp hkm
  omega

private theorem degreeOf_eq_zero_of_isUnit {σ : Type*} [DecidableEq σ]
    {u : MvPolynomial σ K} (hu : IsUnit u) (k : σ) : u.degreeOf k = 0 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hu0 : u ≠ 0 := hu.ne_zero
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, mul_zero] at hv
    exact zero_ne_one hv
  have hdeg := degreeOf_mul_eq (n := k) hu0 hv0
  rw [hv, degreeOf_one] at hdeg
  omega

private theorem degreeOf_eq_of_associated {σ : Type*} [DecidableEq σ]
    {p q : MvPolynomial σ K} (h : Associated p q) (k : σ) : p.degreeOf k = q.degreeOf k := by
  obtain ⟨u, rfl⟩ := h
  by_cases hp : p = 0
  · simp [hp]
  · rw [degreeOf_mul_eq hp u.isUnit.ne_zero, degreeOf_eq_zero_of_isUnit u.isUnit k, add_zero]

private theorem degreeOf_eq_one_of_aff_pderiv_ne_zero {σ : Type*} [DecidableEq σ]
    {p : MvPolynomial σ K} {k : σ} (h : Aff k p) (hp : pderiv k p ≠ 0) :
    p.degreeOf k = 1 := by
  have hle : p.degreeOf k ≤ 1 := h.degreeOf_le
  have hne : p.degreeOf k ≠ 0 := by
    intro h0
    exact hp (pderiv_eq_zero_of_notMem_vars (notMem_vars_of_degreeOf_eq_zero h0))
  omega

private theorem dvd_of_rename_dvd {σ τ : Type*} {f : σ → τ} {g : τ → σ}
    (hgf : LeftInverse g f) {a b : MvPolynomial σ K}
    (h : rename f a ∣ rename f b) : a ∣ b := by
  obtain ⟨q, hq⟩ := h
  refine ⟨rename g q, ?_⟩
  have h1 := congrArg (rename g) hq
  rw [map_mul, rename_rename, rename_rename, hgf.comp_eq_id, rename_id] at h1
  exact h1

private theorem irreducible_of_rename_irreducible {σ τ : Type*} {f : σ → τ} {g : τ → σ}
    (hgf : LeftInverse g f) {a : MvPolynomial σ K} (ha : Irreducible (rename f a)) :
    Irreducible a := by
  refine ⟨fun hu => ha.not_isUnit (hu.map (rename f)), fun u v huv => ?_⟩
  have hmul : rename f a = rename f u * rename f v := by rw [huv, map_mul]
  rcases ha.isUnit_or_isUnit hmul with hu | hv
  · left
    have h1 := hu.map (rename g)
    rwa [rename_rename, hgf.comp_eq_id, rename_id] at h1
  · right
    have h1 := hv.map (rename g)
    rwa [rename_rename, hgf.comp_eq_id, rename_id] at h1

private theorem degreeOf_rename_eq_zero_of_notMem_range {σ τ : Type*} [DecidableEq τ]
    {f : σ → τ} {i : τ} (hi : ∀ s, f s ≠ i) (p : MvPolynomial σ K) :
    (rename f p).degreeOf i = 0 := by
  apply degreeOf_eq_zero_of_notMem
  intro hm
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (vars_rename f p hm)
  exact hi s hs

/-! ## Section 1: Exact degree bounds and 2×2 determinant for `levelPoly R` -/

/-- For a multiaffine polynomial `R`, `degreeOf i (rename f R)` is at most the cardinality of the
fiber `{v | f v = i}`. -/
theorem degreeOf_rename_le_card_fiber {σ τ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq τ]
    {f : σ → τ} {R : MvPolynomial σ K} (hR : ∀ v, R.degreeOf v ≤ 1) (i : τ) :
    (rename f R).degreeOf i ≤ (Finset.univ.filter (fun v : σ => f v = i)).card := by
  rw [degreeOf_le_iff]
  intro d hd
  have hex : ∃ m ∈ R.support, Finsupp.mapDomain f m = d := by
    by_contra h
    push Not at h
    exact (mem_support_iff.mp hd) (coeff_rename_eq_zero f R d fun m hm =>
      notMem_support_iff.mp (fun hmem => h m hmem hm))
  obtain ⟨m, hm, rfl⟩ := hex
  have hle : (Finsupp.mapDomain f m) i ≤ ∑ v ∈ Finset.univ.filter (fun v : σ => f v = i), m v := by
    rw [Finsupp.mapDomain, Finsupp.sum_apply]
    calc ∑ v ∈ m.support, (Finsupp.single (f v) (m v)) i
        ≤ ∑ v ∈ Finset.univ, (Finsupp.single (f v) (m v)) i :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = ∑ v ∈ Finset.univ.filter (fun v : σ => f v = i), m v := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [Finsupp.single_apply]
  have hsum : ∑ v ∈ Finset.univ.filter (fun v : σ => f v = i), m v ≤
      (Finset.univ.filter (fun v : σ => f v = i)).card := by
    calc ∑ v ∈ Finset.univ.filter (fun v : σ => f v = i), m v
        ≤ ∑ _v ∈ Finset.univ.filter (fun v : σ => f v = i), 1 :=
          Finset.sum_le_sum fun v _ => (monomial_le_degreeOf v hm).trans (hR v)
      _ = (Finset.univ.filter (fun v : σ => f v = i)).card := by simp
  exact hle.trans hsum

/-- **Exact multidegree bounds `(1, 3, 3, 1)` for `levelPoly R`** when `PolyMA R`. -/
theorem degreeOf_levelPoly_le {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    (levelPoly R).degreeOf 0 ≤ 1 ∧ (levelPoly R).degreeOf 1 ≤ 3 ∧
      (levelPoly R).degreeOf 2 ≤ 3 ∧ (levelPoly R).degreeOf 3 ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (degreeOf_rename_le_card_fiber hR 0).trans (by decide)
  · exact (degreeOf_rename_le_card_fiber hR 1).trans (by decide)
  · exact (degreeOf_rename_le_card_fiber hR 2).trans (by decide)
  · exact (degreeOf_rename_le_card_fiber hR 3).trans (by decide)

/-- For a multiaffine rule, `levelPoly R` has degree at most one in `a₀` (index `0`). -/
theorem aff0_levelPoly {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    Aff 0 (levelPoly R) :=
  aff_of_degreeOf_le (degreeOf_levelPoly_le hR).1

/-- Two-endpoint expansion of `levelPoly R` in `X 0` and `X 3`. -/
theorem levelPoly_exp2 {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    levelPoly R = d00 0 3 (levelPoly R) + X 0 * d10 0 3 (levelPoly R) +
      X 3 * d01 0 3 (levelPoly R) + X 0 * X 3 * d11 0 3 (levelPoly R) :=
  exp2 (by decide) (aff0_levelPoly hR) (aff_levelPoly hR)

/-- **`SplitLevel R` is the exact vanishing of the 2×2 endpoint coefficient determinant**
`d11 * d00 = d10 * d01`. -/
theorem splitLevel_iff_det {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    SplitLevel R ↔
      d11 0 3 (levelPoly R) * d00 0 3 (levelPoly R) =
        d10 0 3 (levelPoly R) * d01 0 3 (levelPoly R) := by
  set L := levelPoly R
  have h0 : Aff 0 L := aff0_levelPoly hR
  have h3 : Aff 3 L := aff_levelPoly hR
  have hL : L = d00 0 3 L + X 0 * d10 0 3 L + X 3 * d01 0 3 L + X 0 * X 3 * d11 0 3 L :=
    levelPoly_exp2 hR
  have h00_0 : (0 : Fin 4) ∉ (d00 0 3 L).vars := d00_j
  have h00_3 : (3 : Fin 4) ∉ (d00 0 3 L).vars := d00_c
  have h10_0 : (0 : Fin 4) ∉ (d10 0 3 L).vars := d10_j h0
  have h10_3 : (3 : Fin 4) ∉ (d10 0 3 L).vars := d10_c
  have h01_0 : (0 : Fin 4) ∉ (d01 0 3 L).vars := d01_j
  have h01_3 : (3 : Fin 4) ∉ (d01 0 3 L).vars := d01_c (by decide) h3
  have h11_0 : (0 : Fin 4) ∉ (d11 0 3 L).vars := d11_j h0
  have h11_3 : (3 : Fin 4) ∉ (d11 0 3 L).vars := d11_c h3
  have hp3 : pderiv 3 L = d01 0 3 L + X 0 * d11 0 3 L := by
    conv_lhs => rw [hL]
    simp only [map_add, pderiv_mul, pderiv_X_self,
      pderiv_X_of_ne (show (0 : Fin 4) ≠ 3 by decide),
      pderiv_eq_zero_of_notMem_vars h00_3, pderiv_eq_zero_of_notMem_vars h10_3,
      pderiv_eq_zero_of_notMem_vars h01_3, pderiv_eq_zero_of_notMem_vars h11_3]
    ring
  have hp0 : pderiv 0 L = d10 0 3 L + X 3 * d11 0 3 L := by
    conv_lhs => rw [hL]
    simp only [map_add, pderiv_mul, pderiv_X_self,
      pderiv_X_of_ne (show (3 : Fin 4) ≠ 0 by decide),
      pderiv_eq_zero_of_notMem_vars h00_0, pderiv_eq_zero_of_notMem_vars h10_0,
      pderiv_eq_zero_of_notMem_vars h01_0, pderiv_eq_zero_of_notMem_vars h11_0]
    ring
  have hp03 : pderiv 0 (pderiv 3 L) = d11 0 3 L := by
    rw [hp3]
    simp only [map_add, pderiv_mul, pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars h01_0, pderiv_eq_zero_of_notMem_vars h11_0]
    ring
  unfold SplitLevel
  change pderiv 3 L * pderiv 0 L = L * pderiv 0 (pderiv 3 L) ↔ _
  rw [hp03, hp3, hp0]
  constructor
  · intro h
    linear_combination -h - d11 0 3 L * hL
  · intro h
    linear_combination -h - d11 0 3 L * hL

/-- Under `PolyMA R` and `SplitLevel R`, both endpoint degrees equal `1` if and only if the
leading mixed coefficient `d11 0 3 (levelPoly R)` is nonzero. -/
theorem degreeOf_endpoints_eq_one_iff {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hsp : SplitLevel R) :
    ((levelPoly R).degreeOf 0 = 1 ∧ (levelPoly R).degreeOf 3 = 1) ↔
      d11 0 3 (levelPoly R) ≠ 0 := by
  set L := levelPoly R
  have h0 : Aff 0 L := aff0_levelPoly hR
  have h3 : Aff 3 L := aff_levelPoly hR
  have hL : L = d00 0 3 L + X 0 * d10 0 3 L + X 3 * d01 0 3 L + X 0 * X 3 * d11 0 3 L :=
    levelPoly_exp2 hR
  have h00_0 : (0 : Fin 4) ∉ (d00 0 3 L).vars := d00_j
  have h00_3 : (3 : Fin 4) ∉ (d00 0 3 L).vars := d00_c
  have h10_0 : (0 : Fin 4) ∉ (d10 0 3 L).vars := d10_j h0
  have h10_3 : (3 : Fin 4) ∉ (d10 0 3 L).vars := d10_c
  have h01_0 : (0 : Fin 4) ∉ (d01 0 3 L).vars := d01_j
  have h01_3 : (3 : Fin 4) ∉ (d01 0 3 L).vars := d01_c (by decide) h3
  have h11_0 : (0 : Fin 4) ∉ (d11 0 3 L).vars := d11_j h0
  have h11_3 : (3 : Fin 4) ∉ (d11 0 3 L).vars := d11_c h3
  have hp3 : pderiv 3 L = d01 0 3 L + X 0 * d11 0 3 L := by
    conv_lhs => rw [hL]
    simp only [map_add, pderiv_mul, pderiv_X_self,
      pderiv_X_of_ne (show (0 : Fin 4) ≠ 3 by decide),
      pderiv_eq_zero_of_notMem_vars h00_3, pderiv_eq_zero_of_notMem_vars h10_3,
      pderiv_eq_zero_of_notMem_vars h01_3, pderiv_eq_zero_of_notMem_vars h11_3]
    ring
  have hp0 : pderiv 0 L = d10 0 3 L + X 3 * d11 0 3 L := by
    conv_lhs => rw [hL]
    simp only [map_add, pderiv_mul, pderiv_X_self,
      pderiv_X_of_ne (show (3 : Fin 4) ≠ 0 by decide),
      pderiv_eq_zero_of_notMem_vars h00_0, pderiv_eq_zero_of_notMem_vars h10_0,
      pderiv_eq_zero_of_notMem_vars h01_0, pderiv_eq_zero_of_notMem_vars h11_0]
    ring
  constructor
  · rintro ⟨hd0, hd3⟩ hd11
    have hdet := (splitLevel_iff_det hR).mp hsp
    rw [hd11, zero_mul] at hdet
    rcases mul_eq_zero.mp hdet.symm with h10 | h01
    · have hz0 : pderiv 0 L = 0 := by rw [hp0, h10, hd11]; ring
      have heq : L = zs 0 L := by
        have := h0.eq.1
        rw [hz0, mul_zero, zero_add] at this
        exact this
      have : L.degreeOf 0 = 0 := by
        rw [heq]; exact degreeOf_eq_zero_of_notMem (notMem_vars_zs_self 0 L)
      omega
    · have hz3 : pderiv 3 L = 0 := by rw [hp3, h01, hd11]; ring
      have heq : L = zs 3 L := by
        have := h3.eq.1
        rw [hz3, mul_zero, zero_add] at this
        exact this
      have : L.degreeOf 3 = 0 := by
        rw [heq]; exact degreeOf_eq_zero_of_notMem (notMem_vars_zs_self 3 L)
      omega
  · intro hd11
    have hp0_ne : pderiv 0 L ≠ 0 := by
      intro hz
      have h' : pderiv 3 (pderiv 0 L) = 0 := by rw [hz, map_zero]
      rw [IntegrableSystems.CubeType.ParityPencil.pderiv_comm 3 0 L] at h'
      have h'' : pderiv 0 (pderiv 3 L) = d11 0 3 L := by
        rw [hp3]
        simp only [map_add, pderiv_mul, pderiv_X_self,
          pderiv_eq_zero_of_notMem_vars h01_0, pderiv_eq_zero_of_notMem_vars h11_0]
        ring
      exact hd11 (h''.symm.trans h')
    have hp3_ne : pderiv 3 L ≠ 0 := by
      intro hz
      have h' : pderiv 0 (pderiv 3 L) = 0 := by rw [hz, map_zero]
      have h'' : pderiv 0 (pderiv 3 L) = d11 0 3 L := by
        rw [hp3]
        simp only [map_add, pderiv_mul, pderiv_X_self,
          pderiv_eq_zero_of_notMem_vars h01_0, pderiv_eq_zero_of_notMem_vars h11_0]
        ring
      exact hd11 (h''.symm.trans h')
    exact ⟨degreeOf_eq_one_of_aff_pderiv_ne_zero h0 hp0_ne,
      degreeOf_eq_one_of_aff_pderiv_ne_zero h3 hp3_ne⟩

/-! ## Section 2: Irreducibility of primitive affine polynomials & over-`K` rank-one factorization -/

/-- A polynomial `X k * a + b` with `a, b` free of `X k`, `a ≠ 0`, and `IsRelPrime a b`
has degree `1` in `X k` and is irreducible in `MvPolynomial σ K`. -/
theorem irreducible_X_mul_add_of_isRelPrime {σ : Type*} [DecidableEq σ] {k : σ}
    {a b : MvPolynomial σ K} (ha : k ∉ a.vars) (hb : k ∉ b.vars)
    (ha0 : a ≠ 0) (hrel : IsRelPrime a b) :
    Irreducible (X k * a + b) ∧ (X k * a + b).degreeOf k = 1 := by
  have haff : Aff k (X k * a + b) := ⟨a, b, ha, hb, rfl⟩
  have hpd : pderiv k (X k * a + b) = a := by
    rw [map_add, pderiv_mul, pderiv_X_self, pderiv_eq_zero_of_notMem_vars ha,
      pderiv_eq_zero_of_notMem_vars hb]
    ring
  have hdeg : (X k * a + b).degreeOf k = 1 :=
    degreeOf_eq_one_of_aff_pderiv_ne_zero haff (by rwa [hpd])
  have hne : X k * a + b ≠ 0 := by
    intro h0
    rw [h0, degreeOf_zero] at hdeg
    omega
  have step : ∀ u v : MvPolynomial σ K, X k * a + b = u * v → u.degreeOf k = 0 →
      v.degreeOf k = 1 → IsUnit u := by
    intro u v huv hu0 hv1
    have hu_free : k ∉ u.vars := notMem_vars_of_degreeOf_eq_zero hu0
    obtain ⟨v₁, v₀, hv₁, hv₀, rfl⟩ := aff_of_degreeOf_le (by omega : v.degreeOf k ≤ 1)
    have hpd' : a = u * v₁ := by
      have := congrArg (pderiv k) huv
      rw [hpd, pderiv_mul, pderiv_eq_zero_of_notMem_vars hu_free, zero_mul, zero_add,
        map_add, pderiv_mul, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hv₁,
        pderiv_eq_zero_of_notMem_vars hv₀] at this
      linear_combination this
    have hzs' : b = u * v₀ := by
      have := congrArg (zs k) huv
      rw [map_add, map_mul, zs_X_self, zero_mul, zero_add, zs_eq_self hb,
        map_mul, zs_eq_self hu_free, map_add, map_mul, zs_X_self, zero_mul, zero_add,
        zs_eq_self hv₀] at this
      exact this
    exact hrel ⟨v₁, hpd'⟩ ⟨v₀, hzs'⟩
  refine ⟨⟨fun hu => ?_, fun u v huv => ?_⟩, hdeg⟩
  · have := degreeOf_eq_zero_of_isUnit hu k
    omega
  · have hu0 : u ≠ 0 := left_ne_zero_of_mul (huv ▸ hne)
    have hv0 : v ≠ 0 := right_ne_zero_of_mul (huv ▸ hne)
    have hsum : u.degreeOf k + v.degreeOf k = 1 := by
      rw [← degreeOf_mul_eq hu0 hv0, ← huv, hdeg]
    rcases Nat.eq_zero_or_pos (u.degreeOf k) with hu | hu
    · exact Or.inl (step u v huv hu (by omega))
    · exact Or.inr (step v u (huv.trans (mul_comm u v)) (by omega) (by omega))

/-- **Corollary 84.2 (over-`K` rank-one factorization of a split level polynomial)**:
from `PolyMA R`, `SplitLevel R`, and `levelPoly R ≠ 0`, `levelPoly R` factors over `K` as
`F * G` where `F` is affine in `a₀` and free of `y`, and `G` is affine in `y` and free of `a₀`. -/
theorem splitLevel_factor_over_K {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hsp : SplitLevel R) (hL0 : levelPoly R ≠ 0) :
    ∃ F G : MvPolynomial (Fin 4) K,
      levelPoly R = F * G ∧ F ≠ 0 ∧ G ≠ 0 ∧
      Aff 0 F ∧ (3 : Fin 4) ∉ F.vars ∧
      Aff 3 G ∧ (0 : Fin 4) ∉ G.vars := by
  set L := levelPoly R
  have h0 : Aff 0 L := aff0_levelPoly hR
  have h3 : Aff 3 L := aff_levelPoly hR
  have hL : L = d00 0 3 L + X 0 * d10 0 3 L + X 3 * d01 0 3 L + X 0 * X 3 * d11 0 3 L :=
    levelPoly_exp2 hR
  have hdet : d11 0 3 L * d00 0 3 L = d10 0 3 L * d01 0 3 L := (splitLevel_iff_det hR).mp hsp
  have h00_0 : (0 : Fin 4) ∉ (d00 0 3 L).vars := d00_j
  have h00_3 : (3 : Fin 4) ∉ (d00 0 3 L).vars := d00_c
  have h10_0 : (0 : Fin 4) ∉ (d10 0 3 L).vars := d10_j h0
  have h10_3 : (3 : Fin 4) ∉ (d10 0 3 L).vars := d10_c
  have h01_0 : (0 : Fin 4) ∉ (d01 0 3 L).vars := d01_j
  have h01_3 : (3 : Fin 4) ∉ (d01 0 3 L).vars := d01_c (by decide) h3
  have h11_0 : (0 : Fin 4) ∉ (d11 0 3 L).vars := d11_j h0
  have h11_3 : (3 : Fin 4) ∉ (d11 0 3 L).vars := d11_c h3
  by_cases hα : d11 0 3 L = 0
  · rw [hα, zero_mul] at hdet
    rcases mul_eq_zero.mp hdet.symm with hβ | hγ
    · -- `α = 0` and `β = 0`: `L` is free of `X 0`
      have hL' : L = X 3 * d01 0 3 L + d00 0 3 L := by
        conv_lhs => rw [hL]
        rw [hα, hβ]; ring
      refine ⟨1, L, (one_mul L).symm, one_ne_zero, hL0,
        aff_of_notMem (by simp), by simp, h3, ?_⟩
      rw [hL']
      exact notMem_vars_add (notMem_vars_X_mul (by decide) h01_0) h00_0
    · -- `α = 0` and `γ = 0`: `L` is free of `X 3`
      have hL' : L = X 0 * d10 0 3 L + d00 0 3 L := by
        conv_lhs => rw [hL]
        rw [hα, hγ]; ring
      refine ⟨L, 1, (mul_one L).symm, hL0, one_ne_zero, h0, ?_,
        aff_of_notMem (by simp), by simp⟩
      rw [hL']
      exact notMem_vars_add (notMem_vars_X_mul (by decide) h10_3) h00_3
  · -- `α ≠ 0`: gcd split of `(β, α)` gives rank-one factorization over `K`
    obtain ⟨g, b₀, b₁, hβ, hα', hrel, hg⟩ := exists_coprime_split (d10 0 3 L) (d11 0 3 L) hα
    have hb₁0 : b₁ ≠ 0 := right_ne_zero_of_mul (hα' ▸ hα)
    have hcross : b₁ * d00 0 3 L = b₀ * d01 0 3 L := by
      have h1 : g * (b₁ * d00 0 3 L - b₀ * d01 0 3 L) = 0 := by
        linear_combination hdet - d00 0 3 L * hα' + d01 0 3 L * hβ
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hg)
    have hdvd : b₁ ∣ d01 0 3 L :=
      hrel.symm.dvd_of_dvd_mul_left ⟨d00 0 3 L, hcross.symm⟩
    obtain ⟨c₁, hc₁⟩ := hdvd
    have hδ : d00 0 3 L = b₀ * c₁ := by
      have h1 : b₁ * (d00 0 3 L - b₀ * c₁) = 0 := by
        linear_combination hcross + b₀ * hc₁
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hb₁0)
    have hg0 : (0 : Fin 4) ∉ g.vars := (notMem_vars_factors hα' hg hb₁0 h11_0).1
    have hg3 : (3 : Fin 4) ∉ g.vars := (notMem_vars_factors hα' hg hb₁0 h11_3).1
    have hb₁_0 : (0 : Fin 4) ∉ b₁.vars := (notMem_vars_factors hα' hg hb₁0 h11_0).2
    have hb₁_3 : (3 : Fin 4) ∉ b₁.vars := (notMem_vars_factors hα' hg hb₁0 h11_3).2
    have hb₀_0 : (0 : Fin 4) ∉ b₀.vars := by
      by_cases h : b₀ = 0
      · simp [h]
      · exact (notMem_vars_factors hβ hg h h10_0).2
    have hb₀_3 : (3 : Fin 4) ∉ b₀.vars := by
      by_cases h : b₀ = 0
      · simp [h]
      · exact (notMem_vars_factors hβ hg h h10_3).2
    have hc₁_0 : (0 : Fin 4) ∉ c₁.vars := by
      by_cases h : c₁ = 0
      · simp [h]
      · exact (notMem_vars_factors hc₁ hb₁0 h h01_0).2
    have hc₁_3 : (3 : Fin 4) ∉ c₁.vars := by
      by_cases h : c₁ = 0
      · simp [h]
      · exact (notMem_vars_factors hc₁ hb₁0 h h01_3).2
    have hfac : L = (X 0 * g + c₁) * (X 3 * b₁ + b₀) := by
      rw [hL, hα', hβ, hc₁, hδ]; ring
    refine ⟨X 0 * g + c₁, X 3 * b₁ + b₀, hfac,
      left_ne_zero_of_mul (hfac ▸ hL0), right_ne_zero_of_mul (hfac ▸ hL0),
      ⟨g, c₁, hg0, hc₁_0, rfl⟩,
      notMem_vars_add (notMem_vars_X_mul (by decide) hg3) hc₁_3,
      ⟨b₁, b₀, hb₁_3, hb₀_3, rfl⟩,
      notMem_vars_add (notMem_vars_X_mul (by decide) hb₁_0) hb₀_0⟩

/-- **Primitive/content factorization (Lemma 90.2)** when both endpoint degrees equal `1`:
`levelPoly R = S₀ * ς * c₀` with `S₀` irreducible of degree `1` in `a₀` and free of `y`,
`c₀` irreducible of degree `1` in `y` and free of `a₀`, and `ς ≠ 0` free of `a₀, y`. -/
theorem splitLevel_primitive_factorization {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hsp : SplitLevel R) (hd0 : (levelPoly R).degreeOf 0 = 1)
    (hd3 : (levelPoly R).degreeOf 3 = 1) :
    ∃ S₀ ς c₀ : MvPolynomial (Fin 4) K,
      levelPoly R = S₀ * ς * c₀ ∧
      Irreducible S₀ ∧ S₀.degreeOf 0 = 1 ∧ (3 : Fin 4) ∉ S₀.vars ∧
      (0 : Fin 4) ∉ ς.vars ∧ (3 : Fin 4) ∉ ς.vars ∧ ς ≠ 0 ∧
      Irreducible c₀ ∧ c₀.degreeOf 3 = 1 ∧ (0 : Fin 4) ∉ c₀.vars := by
  set L := levelPoly R
  have h0 : Aff 0 L := aff0_levelPoly hR
  have h3 : Aff 3 L := aff_levelPoly hR
  have hL : L = d00 0 3 L + X 0 * d10 0 3 L + X 3 * d01 0 3 L + X 0 * X 3 * d11 0 3 L :=
    levelPoly_exp2 hR
  have hdet : d11 0 3 L * d00 0 3 L = d10 0 3 L * d01 0 3 L := (splitLevel_iff_det hR).mp hsp
  have hα : d11 0 3 L ≠ 0 := (degreeOf_endpoints_eq_one_iff hR hsp).mp ⟨hd0, hd3⟩
  have h10_0 : (0 : Fin 4) ∉ (d10 0 3 L).vars := d10_j h0
  have h10_3 : (3 : Fin 4) ∉ (d10 0 3 L).vars := d10_c
  have h01_0 : (0 : Fin 4) ∉ (d01 0 3 L).vars := d01_j
  have h01_3 : (3 : Fin 4) ∉ (d01 0 3 L).vars := d01_c (by decide) h3
  have h11_0 : (0 : Fin 4) ∉ (d11 0 3 L).vars := d11_j h0
  have h11_3 : (3 : Fin 4) ∉ (d11 0 3 L).vars := d11_c h3
  -- First gcd split: `d10 = g * b₀`, `d11 = g * b₁`, `IsRelPrime b₀ b₁`
  obtain ⟨g, b₀, b₁, hβ, hα', hrel_b, hg⟩ := exists_coprime_split (d10 0 3 L) (d11 0 3 L) hα
  have hb₁0 : b₁ ≠ 0 := right_ne_zero_of_mul (hα' ▸ hα)
  have hcross : b₁ * d00 0 3 L = b₀ * d01 0 3 L := by
    have h1 : g * (b₁ * d00 0 3 L - b₀ * d01 0 3 L) = 0 := by
      linear_combination hdet - d00 0 3 L * hα' + d01 0 3 L * hβ
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hg)
  obtain ⟨c₁, hc₁⟩ := hrel_b.symm.dvd_of_dvd_mul_left ⟨d00 0 3 L, hcross.symm⟩
  have hδ : d00 0 3 L = b₀ * c₁ := by
    have h1 : b₁ * (d00 0 3 L - b₀ * c₁) = 0 := by
      linear_combination hcross + b₀ * hc₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hb₁0)
  have hg0 : (0 : Fin 4) ∉ g.vars := (notMem_vars_factors hα' hg hb₁0 h11_0).1
  have hg3 : (3 : Fin 4) ∉ g.vars := (notMem_vars_factors hα' hg hb₁0 h11_3).1
  have hb₁_0 : (0 : Fin 4) ∉ b₁.vars := (notMem_vars_factors hα' hg hb₁0 h11_0).2
  have hb₁_3 : (3 : Fin 4) ∉ b₁.vars := (notMem_vars_factors hα' hg hb₁0 h11_3).2
  have hb₀_0 : (0 : Fin 4) ∉ b₀.vars := by
    by_cases h : b₀ = 0
    · simp [h]
    · exact (notMem_vars_factors hβ hg h h10_0).2
  have hb₀_3 : (3 : Fin 4) ∉ b₀.vars := by
    by_cases h : b₀ = 0
    · simp [h]
    · exact (notMem_vars_factors hβ hg h h10_3).2
  have hc₁_0 : (0 : Fin 4) ∉ c₁.vars := by
    by_cases h : c₁ = 0
    · simp [h]
    · exact (notMem_vars_factors hc₁ hb₁0 h h01_0).2
  have hc₁_3 : (3 : Fin 4) ∉ c₁.vars := by
    by_cases h : c₁ = 0
    · simp [h]
    · exact (notMem_vars_factors hc₁ hb₁0 h h01_3).2
  -- Second gcd split: `c₁ = ς * s₀`, `g = ς * s₁`, `IsRelPrime s₀ s₁`
  obtain ⟨ς, s₀, s₁, hc₁', hg', hrel_s, hς⟩ := exists_coprime_split c₁ g hg
  have hs₁0 : s₁ ≠ 0 := right_ne_zero_of_mul (hg' ▸ hg)
  have hς0 : (0 : Fin 4) ∉ ς.vars := (notMem_vars_factors hg' hς hs₁0 hg0).1
  have hς3 : (3 : Fin 4) ∉ ς.vars := (notMem_vars_factors hg' hς hs₁0 hg3).1
  have hs₁_0 : (0 : Fin 4) ∉ s₁.vars := (notMem_vars_factors hg' hς hs₁0 hg0).2
  have hs₁_3 : (3 : Fin 4) ∉ s₁.vars := (notMem_vars_factors hg' hς hs₁0 hg3).2
  have hs₀_0 : (0 : Fin 4) ∉ s₀.vars := by
    by_cases h : s₀ = 0
    · simp [h]
    · exact (notMem_vars_factors hc₁' hς h hc₁_0).2
  have hs₀_3 : (3 : Fin 4) ∉ s₀.vars := by
    by_cases h : s₀ = 0
    · simp [h]
    · exact (notMem_vars_factors hc₁' hς h hc₁_3).2
  obtain ⟨hirrS, hdegS⟩ := irreducible_X_mul_add_of_isRelPrime hs₁_0 hs₀_0 hs₁0 hrel_s.symm
  obtain ⟨hirrc, hdegc⟩ := irreducible_X_mul_add_of_isRelPrime hb₁_3 hb₀_3 hb₁0 hrel_b.symm
  refine ⟨X 0 * s₁ + s₀, ς, X 3 * b₁ + b₀, ?_, hirrS, hdegS,
    notMem_vars_add (notMem_vars_X_mul (by decide) hs₁_3) hs₀_3,
    hς0, hς3, hς, hirrc, hdegc,
    notMem_vars_add (notMem_vars_X_mul (by decide) hb₁_0) hb₀_0⟩
  rw [hL, hα', hβ, hc₁, hδ, hc₁', hg']; ring

/-! ## Section 3: Coordinate embeddings, reversal (`revPoly`), and D1/D2 dichotomy -/

/-- Embedding `(u, v, w) ↦ (a₀, a₁, a₂)` into the four level variables. -/
def embLeft : Fin 3 → Fin 4 := ![0, 1, 2]

/-- Embedding `(u, v, w) ↦ (a₁, a₂, y)` into the four level variables. -/
def embRight : Fin 3 → Fin 4 := ![1, 2, 3]

/-- Embedding `(s, t) ↦ (a₁, a₂)` into the four level variables. -/
def embMid : Fin 2 → Fin 4 := ![1, 2]

/-- Embedding `(s, t) ↦ (u, v)` into `Fin 3` (free of `w = 2`). -/
def midToLeft : Fin 2 → Fin 3 := ![0, 1]

/-- Embedding `(s, t) ↦ (v, w)` into `Fin 3` (free of `u = 0`). -/
def midToRight : Fin 2 → Fin 3 := ![1, 2]

private def projLeft : Fin 4 → Fin 3 := ![0, 1, 2, 0]
private def projRight : Fin 4 → Fin 3 := ![0, 0, 1, 2]
private def projMid : Fin 4 → Fin 2 := ![0, 0, 1, 0]
private def projMidLeft : Fin 3 → Fin 2 := ![0, 1, 0]
private def projMidRight : Fin 3 → Fin 2 := ![0, 0, 1]

private theorem projLeft_embLeft : LeftInverse projLeft embLeft := by
  intro i; fin_cases i <;> rfl

private theorem projRight_embRight : LeftInverse projRight embRight := by
  intro i; fin_cases i <;> rfl

private theorem projMid_embMid : LeftInverse projMid embMid := by
  intro i; fin_cases i <;> rfl

private theorem projMidLeft_midToLeft : LeftInverse projMidLeft midToLeft := by
  intro i; fin_cases i <;> rfl

private theorem projMidRight_midToRight : LeftInverse projMidRight midToRight := by
  intro i; fin_cases i <;> rfl

/-- Coordinate form of `splitLevel_primitive_factorization`: factors `S₀, c₀ ∈ K[u, v, w]` and
`ς₂ ∈ K[s, t]` with exact middle-variable degree sum bounds `≤ 3`. -/
theorem splitLevel_primitive_factorization_coords {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hsp : SplitLevel R) (hd0 : (levelPoly R).degreeOf 0 = 1)
    (hd3 : (levelPoly R).degreeOf 3 = 1) :
    ∃ (S₀ c₀ : MvPolynomial (Fin 3) K) (ς₂ : MvPolynomial (Fin 2) K),
      levelPoly R = rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀ ∧
      Irreducible S₀ ∧ S₀.degreeOf 0 = 1 ∧
      Irreducible c₀ ∧ c₀.degreeOf 2 = 1 ∧
      ς₂ ≠ 0 ∧
      S₀.degreeOf 1 + ς₂.degreeOf 0 + c₀.degreeOf 0 ≤ 3 ∧
      S₀.degreeOf 2 + ς₂.degreeOf 1 + c₀.degreeOf 1 ≤ 3 := by
  obtain ⟨S, ς, c, hfac, hirrS, hdegS, hS3, hς0, hς3, hς, hirrc, hdegc, hc0⟩ :=
    splitLevel_primitive_factorization hR hsp hd0 hd3
  obtain ⟨S₀, hS₀⟩ := exists_rename_eq_of_vars_subset_range S embLeft projLeft_embLeft.injective
    (fun v hv => by
      have hv3 : v ≠ 3 := fun h => hS3 (h ▸ Finset.mem_coe.mp hv)
      fin_cases v
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact absurd rfl hv3)
  obtain ⟨c₀, hc₀⟩ := exists_rename_eq_of_vars_subset_range c embRight projRight_embRight.injective
    (fun v hv => by
      have hv0 : v ≠ 0 := fun h => hc0 (h ▸ Finset.mem_coe.mp hv)
      fin_cases v
      · exact absurd rfl hv0
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩)
  obtain ⟨ς₂, hς₂⟩ := exists_rename_eq_of_vars_subset_range ς embMid projMid_embMid.injective
    (fun v hv => by
      have hv0 : v ≠ 0 := fun h => hς0 (h ▸ Finset.mem_coe.mp hv)
      have hv3 : v ≠ 3 := fun h => hς3 (h ▸ Finset.mem_coe.mp hv)
      fin_cases v
      · exact absurd rfl hv0
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact absurd rfl hv3)
  have hS₀_irr : Irreducible S₀ :=
    irreducible_of_rename_irreducible projLeft_embLeft (hS₀.symm ▸ hirrS)
  have hc₀_irr : Irreducible c₀ :=
    irreducible_of_rename_irreducible projRight_embRight (hc₀.symm ▸ hirrc)
  have hς₂_ne : ς₂ ≠ 0 := fun h => hς (by rw [← hς₂, h, map_zero])
  have hS₀_d0 : S₀.degreeOf 0 = 1 := by
    rw [← degreeOf_rename_of_injective projLeft_embLeft.injective 0, hS₀]
    exact hdegS
  have hc₀_d2 : c₀.degreeOf 2 = 1 := by
    rw [← degreeOf_rename_of_injective projRight_embRight.injective 2, hc₀]
    exact hdegc
  have hfac' : levelPoly R = rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀ := by
    rw [hfac, hS₀, hς₂, hc₀]
  have hS_ne : rename embLeft S₀ ≠ 0 := (hS₀.symm ▸ hirrS).ne_zero
  have hς_ne : rename embMid ς₂ ≠ 0 := hς₂.symm ▸ hς
  have hc_ne : rename embRight c₀ ≠ 0 := (hc₀.symm ▸ hirrc).ne_zero
  have hdegL := degreeOf_levelPoly_le hR
  have hdeg1 : S₀.degreeOf 1 + ς₂.degreeOf 0 + c₀.degreeOf 0 ≤ 3 := by
    have h1 := hdegL.2.1
    rw [hfac', degreeOf_mul_eq (mul_ne_zero hS_ne hς_ne) hc_ne,
      degreeOf_mul_eq hS_ne hς_ne] at h1
    have e1 : (rename embLeft S₀).degreeOf 1 = S₀.degreeOf 1 :=
      degreeOf_rename_of_injective projLeft_embLeft.injective 1
    have e2 : (rename embMid ς₂).degreeOf 1 = ς₂.degreeOf 0 :=
      degreeOf_rename_of_injective projMid_embMid.injective 0
    have e3 : (rename embRight c₀).degreeOf 1 = c₀.degreeOf 0 :=
      degreeOf_rename_of_injective projRight_embRight.injective 0
    omega
  have hdeg2 : S₀.degreeOf 2 + ς₂.degreeOf 1 + c₀.degreeOf 1 ≤ 3 := by
    have h2 := hdegL.2.2.1
    rw [hfac', degreeOf_mul_eq (mul_ne_zero hS_ne hς_ne) hc_ne,
      degreeOf_mul_eq hS_ne hς_ne] at h2
    have e1 : (rename embLeft S₀).degreeOf 2 = S₀.degreeOf 2 :=
      degreeOf_rename_of_injective projLeft_embLeft.injective 2
    have e2 : (rename embMid ς₂).degreeOf 2 = ς₂.degreeOf 1 :=
      degreeOf_rename_of_injective projMid_embMid.injective 1
    have e3 : (rename embRight c₀).degreeOf 2 = c₀.degreeOf 1 :=
      degreeOf_rename_of_injective projRight_embRight.injective 1
    omega
  exact ⟨S₀, c₀, ς₂, hfac', hS₀_irr, hS₀_d0, hc₀_irr, hc₀_d2, hς₂_ne, hdeg1, hdeg2⟩

/-- Reversal `revPoly` swaps the two primitive endpoint factors `S₀, c₀` (each reversed via
`Fin.rev`) and reverses the middle content `ς₂`. -/
theorem levelPoly_revPoly_of_coords {R : MvPolynomial (Fin 8) K}
    {S₀ c₀ : MvPolynomial (Fin 3) K} {ς₂ : MvPolynomial (Fin 2) K}
    (h : levelPoly R = rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀) :
    levelPoly (revPoly R) =
      rename embLeft (rename Fin.rev c₀) *
      rename embMid (rename Fin.rev ς₂) *
      rename embRight (rename Fin.rev S₀) := by
  have h1 : (Fin.rev ∘ embLeft : Fin 3 → Fin 4) = embRight ∘ Fin.rev := by
    funext i; fin_cases i <;> decide
  have h2 : (Fin.rev ∘ embMid : Fin 2 → Fin 4) = embMid ∘ Fin.rev := by
    funext i; fin_cases i <;> decide
  have h3 : (Fin.rev ∘ embRight : Fin 3 → Fin 4) = embLeft ∘ Fin.rev := by
    funext i; fin_cases i <;> decide
  rw [levelPoly_revPoly, h, map_mul, map_mul, rename_rename, rename_rename, rename_rename,
    h1, h2, h3, ← rename_rename, ← rename_rename, ← rename_rename]
  ring

/-- The upper-pivot divisibility for `revPoly R` (`c₀' ∣ S₀' * sRight'`) is equivalent to the
dual divisibility `S₀ ∣ sLeft * c₀` for `R`. -/
theorem rev_divisibility_iff {S₀ c₀ : MvPolynomial (Fin 3) K} {ς₂ : MvPolynomial (Fin 2) K} :
    rename Fin.rev S₀ ∣ rename Fin.rev c₀ * rename midToRight (rename Fin.rev ς₂) ↔
      S₀ ∣ rename midToLeft ς₂ * c₀ := by
  have hcomp : (midToRight ∘ Fin.rev : Fin 2 → Fin 3) = Fin.rev ∘ midToLeft := by
    funext i; fin_cases i <;> decide
  have hr : rename midToRight (rename Fin.rev ς₂) = rename Fin.rev (rename midToLeft ς₂) := by
    rw [rename_rename, hcomp, ← rename_rename]
  rw [hr, mul_comm (rename Fin.rev c₀), ← map_mul]
  constructor
  · exact dvd_of_rename_dvd Fin.rev_involutive
  · intro ⟨q, hq⟩
    exact ⟨rename Fin.rev q, by rw [← map_mul, hq]⟩

/-- **Elementary D1/D2 factor dichotomy**: for irreducible `S₀, c₀` in `MvPolynomial σ K` with
`c₀ ∣ S₀ * sRight` and `S₀ ∣ sLeft * c₀`, either `Associated S₀ c₀` (D1) or
`c₀ ∣ sRight ∧ S₀ ∣ sLeft` (D2). -/
theorem d1_d2_dichotomy {σ : Type*} {S₀ c₀ sLeft sRight : MvPolynomial σ K}
    (hS₀ : Irreducible S₀) (hc₀ : Irreducible c₀)
    (h1 : c₀ ∣ S₀ * sRight) (h2 : S₀ ∣ sLeft * c₀) :
    Associated S₀ c₀ ∨ (c₀ ∣ sRight ∧ S₀ ∣ sLeft) := by
  have hpS : Prime S₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hS₀
  have hpc : Prime c₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hc₀
  rcases hpc.dvd_or_dvd h1 with hcS | hcr
  · left
    exact (hc₀.associated_of_dvd hS₀ hcS).symm
  · rcases hpS.dvd_or_dvd h2 with hSl | hSc
    · exact Or.inr ⟨hcr, hSl⟩
    · exact Or.inl (hS₀.associated_of_dvd hc₀ hSc)

/-- **Proposition 94.2 (D1/D2 dichotomy with variable exclusion)**: in the 3-variable coordinates
`(u, v, w)` (`Fin 3`), if `sRight` is free of `u = 0` and `sLeft` is free of `w = 2`, then either
- **(D1)** `Associated S₀ c₀` (so `c₀` has degree `1` in `u` and `S₀` has degree `1` in `w`), or
- **(D2)** `c₀ ∣ sRight` and `S₀ ∣ sLeft`, forcing `0 ∉ c₀.vars` (`c₀ = c₀(v, w)`) and
  `2 ∉ S₀.vars` (`S₀ = S₀(u, v)`). -/
theorem d1_d2_dichotomy_vars {S₀ c₀ sLeft sRight : MvPolynomial (Fin 3) K}
    (hS₀ : Irreducible S₀) (hS₀_d0 : S₀.degreeOf 0 = 1)
    (hc₀ : Irreducible c₀) (hc₀_d2 : c₀.degreeOf 2 = 1)
    (hsR0 : (0 : Fin 3) ∉ sRight.vars) (hsR_ne : sRight ≠ 0)
    (hsL2 : (2 : Fin 3) ∉ sLeft.vars) (hsL_ne : sLeft ≠ 0)
    (h1 : c₀ ∣ S₀ * sRight) (h2 : S₀ ∣ sLeft * c₀) :
    (Associated S₀ c₀ ∧ c₀.degreeOf 0 = 1 ∧ S₀.degreeOf 2 = 1) ∨
      (c₀ ∣ sRight ∧ S₀ ∣ sLeft ∧ (0 : Fin 3) ∉ c₀.vars ∧ (2 : Fin 3) ∉ S₀.vars) := by
  rcases d1_d2_dichotomy hS₀ hc₀ h1 h2 with hassoc | ⟨hcr, hSl⟩
  · left
    exact ⟨hassoc,
      (degreeOf_eq_of_associated hassoc 0).symm.trans hS₀_d0,
      (degreeOf_eq_of_associated hassoc 2).trans hc₀_d2⟩
  · right
    obtain ⟨qR, hqR⟩ := hcr
    have hqR_ne : qR ≠ 0 := right_ne_zero_of_mul (hqR ▸ hsR_ne)
    have hc₀_0 : (0 : Fin 3) ∉ c₀.vars :=
      (notMem_vars_factors hqR hc₀.ne_zero hqR_ne hsR0).1
    obtain ⟨qL, hqL⟩ := hSl
    have hqL_ne : qL ≠ 0 := right_ne_zero_of_mul (hqL ▸ hsL_ne)
    have hS₀_2 : (2 : Fin 3) ∉ S₀.vars :=
      (notMem_vars_factors hqL hS₀.ne_zero hqL_ne hsL2).1
    exact ⟨⟨qR, hqR⟩, ⟨qL, hqL⟩, hc₀_0, hS₀_2⟩

/-! ## Section 4: Exact shapes and corrected degree bounds (Lemma 97.1) -/

/-- **Lemma 97.1 (shapes and corrected degree bounds)** for a doubly singular split level
polynomial `L = rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀` satisfying the
multidegree bounds `(1, 3, 3, 1)` and both divisibilities `c₀ ∣ S₀ * ς₂(v, w)` and
`S₀ ∣ ς₂(u, v) * c₀`:
1. **(D1)**: `Associated S₀ c₀`, `c₀` has multidegree `(1, d, 1)` with `d ≤ 2`, and
   `ς₂` has multidegree `≤ (2 - d, 2 - d)`.
2. **(D2) proportional**: `S₀ = c₀₂(u, v)` (up to unit), `c₀ = c₀₂(v, w)`, `c₀₂` has
   multidegree `(1, 1)`, and `ς₂ = c₀₂ * ς″` with `ς″` of multidegree `≤ (1, 1)`.
3. **(D2) non-proportional**: `S₀ = S₀₂(u, v)`, `c₀ = c₀₂(v, w)` with `S₀₂, c₀₂` non-associated
   irreducibles, `S₀₂.degreeOf 0 = 1`, `c₀₂.degreeOf 1 = 1`, `ς₂ = S₀₂ * c₀₂ * ς″`,
   `d₁ + e₂ ≤ 2` (allowing `(2, 0)` and `(0, 2)` per the §97 correction), and
   `ς″` has multidegree `≤ (2 - d₁ - e₂, 2 - d₁ - e₂)`. -/
theorem shape_degree_bounds {S₀ c₀ : MvPolynomial (Fin 3) K} {ς₂ : MvPolynomial (Fin 2) K}
    (hS₀ : Irreducible S₀) (hS₀_d0 : S₀.degreeOf 0 = 1)
    (hc₀ : Irreducible c₀) (hc₀_d2 : c₀.degreeOf 2 = 1)
    (hς₂_ne : ς₂ ≠ 0)
    (hdeg1 : S₀.degreeOf 1 + ς₂.degreeOf 0 + c₀.degreeOf 0 ≤ 3)
    (hdeg2 : S₀.degreeOf 2 + ς₂.degreeOf 1 + c₀.degreeOf 1 ≤ 3)
    (h1 : c₀ ∣ S₀ * rename midToRight ς₂)
    (h2 : S₀ ∣ rename midToLeft ς₂ * c₀) :
    -- (D1)
    (Associated S₀ c₀ ∧ c₀.degreeOf 0 = 1 ∧ c₀.degreeOf 1 ≤ 2 ∧ c₀.degreeOf 2 = 1 ∧
      ς₂.degreeOf 0 + c₀.degreeOf 1 ≤ 2 ∧ ς₂.degreeOf 1 + c₀.degreeOf 1 ≤ 2) ∨
    -- (D2) proportional
    (∃ c₀₂ ς'' : MvPolynomial (Fin 2) K,
      Irreducible c₀₂ ∧ c₀₂.degreeOf 0 = 1 ∧ c₀₂.degreeOf 1 = 1 ∧
      Associated S₀ (rename midToLeft c₀₂) ∧ c₀ = rename midToRight c₀₂ ∧
      ς₂ = c₀₂ * ς'' ∧ ς''.degreeOf 0 ≤ 1 ∧ ς''.degreeOf 1 ≤ 1) ∨
    -- (D2) non-proportional
    (∃ S₀₂ c₀₂ ς'' : MvPolynomial (Fin 2) K,
      Irreducible S₀₂ ∧ Irreducible c₀₂ ∧ ¬ Associated S₀₂ c₀₂ ∧
      S₀₂.degreeOf 0 = 1 ∧ c₀₂.degreeOf 1 = 1 ∧
      S₀ = rename midToLeft S₀₂ ∧ c₀ = rename midToRight c₀₂ ∧
      ς₂ = S₀₂ * c₀₂ * ς'' ∧
      S₀₂.degreeOf 1 + c₀₂.degreeOf 0 ≤ 2 ∧
      S₀₂.degreeOf 1 + c₀₂.degreeOf 0 + ς''.degreeOf 0 ≤ 2 ∧
      S₀₂.degreeOf 1 + c₀₂.degreeOf 0 + ς''.degreeOf 1 ≤ 2) := by
  have hsR0 : (0 : Fin 3) ∉ (rename midToRight ς₂).vars := by
    intro hm
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (vars_rename midToRight ς₂ hm)
    fin_cases s <;> simp [midToRight] at hs
  have hsL2 : (2 : Fin 3) ∉ (rename midToLeft ς₂).vars := by
    intro hm
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (vars_rename midToLeft ς₂ hm)
    fin_cases s <;> simp [midToLeft] at hs
  have hsR_ne : rename midToRight ς₂ ≠ 0 := by
    intro h
    exact hς₂_ne (rename_injective midToRight projMidRight_midToRight.injective (h.trans (map_zero _).symm))
  have hsL_ne : rename midToLeft ς₂ ≠ 0 := by
    intro h
    exact hς₂_ne (rename_injective midToLeft projMidLeft_midToLeft.injective (h.trans (map_zero _).symm))
  rcases d1_d2_dichotomy_vars hS₀ hS₀_d0 hc₀ hc₀_d2 hsR0 hsR_ne hsL2 hsL_ne h1 h2 with
    ⟨hassoc, hc₀_d0, hS₀_d2⟩ | ⟨hcr, hSl, hc₀_0, hS₀_2⟩
  · -- (D1)
    left
    have hS1 : S₀.degreeOf 1 = c₀.degreeOf 1 := degreeOf_eq_of_associated hassoc 1
    refine ⟨hassoc, hc₀_d0, by omega, hc₀_d2, by omega, by omega⟩
  · -- (D2): descend `S₀` and `c₀` to `MvPolynomial (Fin 2) K`
    right
    obtain ⟨S₀₂, hS₀₂⟩ := exists_rename_eq_of_vars_subset_range S₀ midToLeft
      projMidLeft_midToLeft.injective (fun v hv => by
        have hv2 : v ≠ 2 := fun h => hS₀_2 (h ▸ Finset.mem_coe.mp hv)
        fin_cases v
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact absurd rfl hv2)
    obtain ⟨c₀₂, hc₀₂⟩ := exists_rename_eq_of_vars_subset_range c₀ midToRight
      projMidRight_midToRight.injective (fun v hv => by
        have hv0 : v ≠ 0 := fun h => hc₀_0 (h ▸ Finset.mem_coe.mp hv)
        fin_cases v
        · exact absurd rfl hv0
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩)
    have hirrS₂ : Irreducible S₀₂ :=
      irreducible_of_rename_irreducible projMidLeft_midToLeft (hS₀₂.symm ▸ hS₀)
    have hirrc₂ : Irreducible c₀₂ :=
      irreducible_of_rename_irreducible projMidRight_midToRight (hc₀₂.symm ▸ hc₀)
    have hdS0 : S₀₂.degreeOf 0 = 1 := by
      rw [← degreeOf_rename_of_injective projMidLeft_midToLeft.injective 0, hS₀₂]
      exact hS₀_d0
    have hdS1 : S₀.degreeOf 1 = S₀₂.degreeOf 1 := by
      rw [← hS₀₂]
      exact degreeOf_rename_of_injective projMidLeft_midToLeft.injective 1
    have hdS2 : S₀.degreeOf 2 = 0 := degreeOf_eq_zero_of_notMem hS₀_2
    have hdc0 : c₀.degreeOf 0 = 0 := degreeOf_eq_zero_of_notMem hc₀_0
    have hdc1 : c₀.degreeOf 1 = c₀₂.degreeOf 0 := by
      rw [← hc₀₂]
      exact degreeOf_rename_of_injective projMidRight_midToRight.injective 0
    have hdc2 : c₀₂.degreeOf 1 = 1 := by
      rw [← degreeOf_rename_of_injective projMidRight_midToRight.injective 1, hc₀₂]
      exact hc₀_d2
    have hdvdS : S₀₂ ∣ ς₂ := dvd_of_rename_dvd projMidLeft_midToLeft (hS₀₂.symm ▸ hSl)
    have hdvdc : c₀₂ ∣ ς₂ := dvd_of_rename_dvd projMidRight_midToRight (hc₀₂.symm ▸ hcr)
    by_cases hassoc2 : Associated S₀₂ c₀₂
    · -- (D2) proportional
      left
      obtain ⟨ς'', hς''⟩ := hdvdc
      have hς''_ne : ς'' ≠ 0 := right_ne_zero_of_mul (hς'' ▸ hς₂_ne)
      have hc2_d0 : c₀₂.degreeOf 0 = 1 := (degreeOf_eq_of_associated hassoc2 0).symm.trans hdS0
      have hS2_d1 : S₀₂.degreeOf 1 = 1 := (degreeOf_eq_of_associated hassoc2 1).trans hdc2
      have hς0 : ς₂.degreeOf 0 = 1 + ς''.degreeOf 0 := by
        rw [hς'', degreeOf_mul_eq hirrc₂.ne_zero hς''_ne, hc2_d0]
      have hς1 : ς₂.degreeOf 1 = 1 + ς''.degreeOf 1 := by
        rw [hς'', degreeOf_mul_eq hirrc₂.ne_zero hς''_ne, hdc2]
      have hassocS : Associated S₀ (rename midToLeft c₀₂) := by
        rw [← hS₀₂]
        exact hassoc2.map (rename midToLeft).toRingHom.toMonoidHom
      refine ⟨c₀₂, ς'', hirrc₂, hc2_d0, hdc2, hassocS, hc₀₂.symm, hς'', by omega, by omega⟩
    · -- (D2) non-proportional
      right
      obtain ⟨q, hq⟩ := hdvdS
      have hpc₂ : Prime c₀₂ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirrc₂
      have hdvdc_q : c₀₂ ∣ q := by
        rw [hq] at hdvdc
        rcases hpc₂.dvd_or_dvd hdvdc with hcS | hcq
        · exact absurd (hirrc₂.associated_of_dvd hirrS₂ hcS).symm hassoc2
        · exact hcq
      obtain ⟨ς'', hς''⟩ := hdvdc_q
      have hς_eq : ς₂ = S₀₂ * c₀₂ * ς'' := by rw [hq, hς'']; ring
      have hς''_ne : ς'' ≠ 0 := right_ne_zero_of_mul (hς_eq ▸ hς₂_ne)
      have hς0 : ς₂.degreeOf 0 = 1 + c₀₂.degreeOf 0 + ς''.degreeOf 0 := by
        rw [hς_eq, degreeOf_mul_eq (mul_ne_zero hirrS₂.ne_zero hirrc₂.ne_zero) hς''_ne,
          degreeOf_mul_eq hirrS₂.ne_zero hirrc₂.ne_zero, hdS0]
      have hς1 : ς₂.degreeOf 1 = S₀₂.degreeOf 1 + 1 + ς''.degreeOf 1 := by
        rw [hς_eq, degreeOf_mul_eq (mul_ne_zero hirrS₂.ne_zero hirrc₂.ne_zero) hς''_ne,
          degreeOf_mul_eq hirrS₂.ne_zero hirrc₂.ne_zero, hdc2]
      refine ⟨S₀₂, c₀₂, ς'', hirrS₂, hirrc₂, hassoc2, hdS0, hdc2, hS₀₂.symm, hc₀₂.symm, hς_eq,
        by omega, by omega, by omega⟩

/-! ## Section 5: Explicit named prerequisites remaining for a normal frame (Lemma 90.2) -/

/-- Endpoint non-degeneracy of a split level polynomial (the frame condition achieved by a
generic common Möbius map in Lemma 90.2). -/
def HasFullEndpointDegrees (R : MvPolynomial (Fin 8) K) : Prop :=
  (levelPoly R).degreeOf 0 = 1 ∧ (levelPoly R).degreeOf 3 = 1

/-- **Remaining normal-frame bridge (Lemma 90.2, not proved here)**: from `¬ LevelDatumReg R`
in a full-endpoint-degree split frame, the right irreducible factor `c₀` divides the left factor
`S₀ * ς₂(v, w)`. Requires showing `γ₀(a₂, φ(a₁, a₂)) ≢ 0` and vanishing on the irreducible
hypersurface `V(c₀)` over an infinite field `K`. -/
def SingularUpperPivotDivides (R : MvPolynomial (Fin 8) K) : Prop :=
  ∀ (S₀ c₀ : MvPolynomial (Fin 3) K) (ς₂ : MvPolynomial (Fin 2) K),
    levelPoly R = rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀ →
    Irreducible S₀ → S₀.degreeOf 0 = 1 →
    Irreducible c₀ → c₀.degreeOf 2 = 1 →
    ς₂ ≠ 0 →
    ¬ LevelDatumReg R →
    c₀ ∣ S₀ * rename midToRight ς₂

/-- **Assembly of Proposition 94.2 + Lemma 97.1 from `HasFullEndpointDegrees` and
`SingularUpperPivotDivides` for `R` and `revPoly R`**: produces the complete (D1)/(D2)
factorization and sharp degree bounds directly from the residual hypotheses. -/
theorem doubly_singular_shapes_of_frame {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hsp : SplitLevel R) (hframe : HasFullEndpointDegrees R)
    (hnR : ¬ LevelDatumReg R) (hnRev : ¬ LevelDatumReg (revPoly R))
    (hdivR : SingularUpperPivotDivides R)
    (hdivRev : SingularUpperPivotDivides (revPoly R)) :
    ∃ (S₀ c₀ : MvPolynomial (Fin 3) K) (ς₂ : MvPolynomial (Fin 2) K),
      levelPoly R = rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀ ∧
      Irreducible S₀ ∧ S₀.degreeOf 0 = 1 ∧
      Irreducible c₀ ∧ c₀.degreeOf 2 = 1 ∧
      ς₂ ≠ 0 ∧
      ((Associated S₀ c₀ ∧ c₀.degreeOf 0 = 1 ∧ c₀.degreeOf 1 ≤ 2 ∧ c₀.degreeOf 2 = 1 ∧
          ς₂.degreeOf 0 + c₀.degreeOf 1 ≤ 2 ∧ ς₂.degreeOf 1 + c₀.degreeOf 1 ≤ 2) ∨
        (∃ c₀₂ ς'' : MvPolynomial (Fin 2) K,
          Irreducible c₀₂ ∧ c₀₂.degreeOf 0 = 1 ∧ c₀₂.degreeOf 1 = 1 ∧
          Associated S₀ (rename midToLeft c₀₂) ∧ c₀ = rename midToRight c₀₂ ∧
          ς₂ = c₀₂ * ς'' ∧ ς''.degreeOf 0 ≤ 1 ∧ ς''.degreeOf 1 ≤ 1) ∨
        (∃ S₀₂ c₀₂ ς'' : MvPolynomial (Fin 2) K,
          Irreducible S₀₂ ∧ Irreducible c₀₂ ∧ ¬ Associated S₀₂ c₀₂ ∧
          S₀₂.degreeOf 0 = 1 ∧ c₀₂.degreeOf 1 = 1 ∧
          S₀ = rename midToLeft S₀₂ ∧ c₀ = rename midToRight c₀₂ ∧
          ς₂ = S₀₂ * c₀₂ * ς'' ∧
          S₀₂.degreeOf 1 + c₀₂.degreeOf 0 ≤ 2 ∧
          S₀₂.degreeOf 1 + c₀₂.degreeOf 0 + ς''.degreeOf 0 ≤ 2 ∧
          S₀₂.degreeOf 1 + c₀₂.degreeOf 0 + ς''.degreeOf 1 ≤ 2)) := by
  obtain ⟨S₀, c₀, ς₂, hfac, hS₀, hS₀_d0, hc₀, hc₀_d2, hς₂_ne, hdeg1, hdeg2⟩ :=
    splitLevel_primitive_factorization_coords hR hsp hframe.1 hframe.2
  have h1 : c₀ ∣ S₀ * rename midToRight ς₂ :=
    hdivR S₀ c₀ ς₂ hfac hS₀ hS₀_d0 hc₀ hc₀_d2 hς₂_ne hnR
  have hfac_rev := levelPoly_revPoly_of_coords hfac
  have hc₀_rev_irr : Irreducible (rename Fin.rev c₀) := by
    refine irreducible_of_rename_irreducible (f := Fin.rev) (g := Fin.rev) Fin.rev_involutive ?_
    rwa [rename_rename, Function.Involutive.comp_self Fin.rev_involutive, rename_id]
  have hS₀_rev_irr : Irreducible (rename Fin.rev S₀) := by
    refine irreducible_of_rename_irreducible (f := Fin.rev) (g := Fin.rev) Fin.rev_involutive ?_
    rwa [rename_rename, Function.Involutive.comp_self Fin.rev_involutive, rename_id]
  have hc₀_rev_d0 : (rename Fin.rev c₀).degreeOf 0 = 1 := by
    have := degreeOf_rename_of_injective (p := c₀) (f := (Fin.rev : Fin 3 → Fin 3)) Fin.rev_injective 2
    simpa [show Fin.rev (2 : Fin 3) = 0 from rfl, hc₀_d2] using this
  have hS₀_rev_d2 : (rename Fin.rev S₀).degreeOf 2 = 1 := by
    have := degreeOf_rename_of_injective (p := S₀) (f := (Fin.rev : Fin 3 → Fin 3)) Fin.rev_injective 0
    simpa [show Fin.rev (0 : Fin 3) = 2 from rfl, hS₀_d0] using this
  have hς₂_rev_ne : rename Fin.rev ς₂ ≠ 0 := by
    intro h
    exact hς₂_ne (rename_injective Fin.rev Fin.rev_injective (h.trans (map_zero _).symm))
  have h2_rev : rename Fin.rev S₀ ∣
      rename Fin.rev c₀ * rename midToRight (rename Fin.rev ς₂) :=
    hdivRev (rename Fin.rev c₀) (rename Fin.rev S₀) (rename Fin.rev ς₂)
      hfac_rev hc₀_rev_irr hc₀_rev_d0 hS₀_rev_irr hS₀_rev_d2 hς₂_rev_ne hnRev
  have h2 : S₀ ∣ rename midToLeft ς₂ * c₀ := rev_divisibility_iff.mp h2_rev
  exact ⟨S₀, c₀, ς₂, hfac, hS₀, hS₀_d0, hc₀, hc₀_d2, hς₂_ne,
    shape_degree_bounds hS₀ hS₀_d0 hc₀ hc₀_d2 hς₂_ne hdeg1 hdeg2 h1 h2⟩

end

end IntegrableSystems.CubeType.O2ResidualFactors
