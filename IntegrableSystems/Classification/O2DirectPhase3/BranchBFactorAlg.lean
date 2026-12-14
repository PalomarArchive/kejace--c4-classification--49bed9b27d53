/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBSplit
public import IntegrableSystems.Classification.O2DirectPhase3.FaceLemmaNV

/-!
# O2 Direct-Proof Phase 3 — `BranchBFactorAlg`: the degree count for diagonal-type factors

Lane P13 (`docs/conjectures/o2-branchB-diag-type-factors.md`). Pure algebra, no 4-cube.

A *template* is an irreducible `η : MvPolynomial (Fin 3) K` in the variables `(u, v, w) = (0, 1, 2)`
that involves `v` and `w`. It is placed on the slots of the cube by the six maps

* `tC4 = ![0,1,2]`, `tC5 = ![0,1,3]`, `tC6 = ![0,2,3]` (the common sets `C₄, C₅, C₆`);
* `tP4 = ![3,5,6]`, `tP5 = ![2,4,6]`, `tP6 = ![1,4,5]` (the private sets `Π₄, Π₅, Π₆`),

with the two face-diagonal slots in the positions `v, w`.

Kernel-checked here:

* `eq_mobGraph_of_biaffine`: a polynomial with variables in `{u, v}` and degree `≤ 1` in each is a
  Möbius-graph polynomial `mobGraph g u v`;
* `gdet_ne_zero_of_irreducible_mobGraph`: an irreducible `mobGraph g u v` that involves both slots
  has `gdet g ≠ 0`;
* **`diagFactor_of_tripleDvd`** (Theorem 1 (c) of the note): if `η(X₀,X₁,X₂) ∣ D₄` and the three
  placements `η(X₀,X₁,X₂)`, `η(X₀,X₁,X₃)`, `η(X₀,X₂,X₃)` all divide `D₅` of an irreducible,
  full-support, multi-affine `P`, then `η` is free of `u` and bi-affine in `(v, w)`, so
  `η(X₀,X₁,X₂) = mobGraph g 1 2` with `gdet g ≠ 0`, and `DiagFactor P` holds. (The three placements are
  pairwise coprime and `D₅` has degree `≤ 2` in each slot.)

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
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

/-! ## §1. Bi-affine polynomials in two slots are Möbius graphs -/

private theorem degreeOf_evalVarZero_le'' (s w : Fin 8) (Q : MvPolynomial (Fin 8) K) :
    (evalVarZero s Q).degreeOf w ≤ Q.degreeOf w :=
  MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ by
    rw [MvPolynomial.mem_support_iff, coeff_evalVarZero] at hm
    split_ifs at hm with h0
    · exact MvPolynomial.le_degreeOf_of_mem_support w (MvPolynomial.mem_support_iff.mpr hm)
    · exact absurd rfl hm

/-- A polynomial with variables in `{u}` and degree `≤ 1` in `X_u` is `C a * X u + C b`. -/
private theorem affine_of_vars_subset {u : Fin 8} {f : MvPolynomial (Fin 8) K}
    (hv : f.vars ⊆ {u}) (hd : f.degreeOf u ≤ 1) : ∃ a b : K, f = C a * X u + C b := by
  have h1 : (pderiv u f).vars = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun w hw ↦ ?_
    have hwu : w = u := Finset.mem_singleton.mp (hv (vars_pderiv_subset u f hw))
    subst hwu
    exact notMem_vars_pderiv_of_deg_le_one hd hw
  have h0 : (evalVarZero u f).vars = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun w hw ↦ ?_
    have hwu : w = u := Finset.mem_singleton.mp (hv (vars_evalVarZero_subset u f hw))
    subst hwu
    exact notMem_vars_evalVarZero _ f hw
  refine ⟨(pderiv u f).coeff 0, (evalVarZero u f).coeff 0, ?_⟩
  rw [← vars_eq_empty_iff_eq_C.mp h1, ← vars_eq_empty_iff_eq_C.mp h0]
  exact eq_pderiv_mul_X_add_of_deg_le_one hd

/-- A polynomial with variables in `{u, v}` and degree `≤ 1` in each of the two slots is a
Möbius-graph polynomial. -/
theorem eq_mobGraph_of_biaffine {u v : Fin 8} {f : MvPolynomial (Fin 8) K}
    (hvars : f.vars ⊆ {u, v}) (hu : f.degreeOf u ≤ 1) (hv : f.degreeOf v ≤ 1) :
    ∃ g : K × K × K × K, f = mobGraph g u v := by
  have hav : (pderiv v f).vars ⊆ {u} := fun w hw ↦ by
    rcases Finset.mem_insert.mp (hvars (vars_pderiv_subset v f hw)) with h | h
    · exact Finset.mem_singleton.mpr h
    · rw [Finset.mem_singleton.mp h] at hw
      exact absurd hw (notMem_vars_pderiv_of_deg_le_one hv)
  have hbv : (evalVarZero v f).vars ⊆ {u} := fun w hw ↦ by
    rcases Finset.mem_insert.mp (hvars (vars_evalVarZero_subset v f hw)) with h | h
    · exact Finset.mem_singleton.mpr h
    · rw [Finset.mem_singleton.mp h] at hw
      exact absurd hw (notMem_vars_evalVarZero _ f)
  have had : (pderiv v f).degreeOf u ≤ 1 := (degreeOf_pderiv_le_self v u f).trans hu
  have hbd : (evalVarZero v f).degreeOf u ≤ 1 := (degreeOf_evalVarZero_le'' v u f).trans hu
  obtain ⟨r, s, ha⟩ := affine_of_vars_subset hav had
  obtain ⟨p, q, hb⟩ := affine_of_vars_subset hbv hbd
  refine ⟨(-p, -q, r, s), ?_⟩
  calc f = pderiv v f * X v + evalVarZero v f := eq_pderiv_mul_X_add_of_deg_le_one hv
    _ = mobGraph (-p, -q, r, s) u v := by
      rw [ha, hb, mobGraph]
      simp only [map_neg]
      ring

private theorem pderiv_eq_zero_of_isUnit {a : MvPolynomial (Fin 8) K} (ha : IsUnit a) (w : Fin 8) :
    pderiv w a = 0 := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have ha0 : a ≠ 0 := ha.ne_zero
  have hb0 : b ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hb; exact zero_ne_one hb
  have hd := degreeOf_mul_eq_add (v := w) ha0 hb0
  rw [hb, degreeOf_one] at hd
  refine pderiv_eq_zero_of_notMem_vars fun hw ↦ ?_
  exact mem_vars_iff_degreeOf_ne_zero.mp hw (by omega)

/-- An irreducible Möbius-graph polynomial that involves both of its slots comes from an invertible
Möbius map. -/
theorem gdet_ne_zero_of_irreducible_mobGraph {u v : Fin 8} (huv : u ≠ v) {g : K × K × K × K}
    (hirr : Irreducible (mobGraph g u v)) (hu : u ∈ (mobGraph g u v).vars)
    (hv : v ∈ (mobGraph g u v).vars) : gdet g ≠ 0 := by
  classical
  obtain ⟨p, q, r, s⟩ := g
  intro h0
  have h0' : p * s - q * r = 0 := h0
  simp only [mobGraph] at hirr hu hv
  by_cases hr : r = 0
  · subst hr
    rw [mul_zero, sub_zero] at h0'
    rcases mul_eq_zero.mp h0' with hp | hs
    · -- `p = 0`: the polynomial is free of `X_u`
      subst hp
      have hsub : ((C (0 : K) * X u + C s) * X v - (C (0 : K) * X u + C q) :
          MvPolynomial (Fin 8) K).vars ⊆ {v} := by
        have e : ((C (0 : K) * X u + C s) * X v - (C (0 : K) * X u + C q) :
            MvPolynomial (Fin 8) K) = C s * X v - C q := by simp
        rw [e]
        refine (vars_sub_subset _).trans ?_
        rw [vars_C, Finset.union_empty]
        refine (vars_mul _ _).trans ?_
        rw [vars_C, Finset.empty_union, vars_X]
      exact huv (Finset.mem_singleton.mp (hsub hu))
    · -- `s = 0`: the polynomial is free of `X_v`
      subst hs
      have hsub : ((C (0 : K) * X u + C (0 : K)) * X v - (C p * X u + C q) :
          MvPolynomial (Fin 8) K).vars ⊆ {u} := by
        have e : ((C (0 : K) * X u + C (0 : K)) * X v - (C p * X u + C q) :
            MvPolynomial (Fin 8) K) = -(C p * X u + C q) := by simp
        rw [e, vars_neg]
        refine (vars_add_subset _ _).trans ?_
        rw [vars_C, Finset.union_empty]
        refine (vars_mul _ _).trans ?_
        rw [vars_C, Finset.empty_union, vars_X]
      exact huv (Finset.mem_singleton.mp (hsub hv)).symm
  · -- `r ≠ 0`: the polynomial is a product of two affine forms
    have hqr : (C q * C r : MvPolynomial (Fin 8) K) = C p * C s := by
      rw [← C_mul, ← C_mul]
      congr 1
      linear_combination -h0'
    have hfac : ((C r * X u + C s) * X v - (C p * X u + C q) : MvPolynomial (Fin 8) K) =
        (C r⁻¹ * (C r * X u + C s)) * (C r * X v - C p) := by
      have hrr : (C r⁻¹ * C r : MvPolynomial (Fin 8) K) = 1 := by
        rw [← C_mul, inv_mul_cancel₀ hr, C_1]
      linear_combination (-C r * X u * X v - C s * X v + C p * X u + C q) * hrr - C r⁻¹ * hqr
    rw [hfac] at hirr
    rcases hirr.isUnit_or_isUnit rfl with h | h
    · have hd := pderiv_eq_zero_of_isUnit h u
      have e : pderiv u (C r⁻¹ * (C r * X u + C s) : MvPolynomial (Fin 8) K) = 1 := by
        simp [Derivation.leibniz, ← C_mul, inv_mul_cancel₀ hr]
      rw [e] at hd
      exact one_ne_zero hd
    · have hd := pderiv_eq_zero_of_isUnit h v
      have e : pderiv v (C r * X v - C p : MvPolynomial (Fin 8) K) = C r := by
        simp [Derivation.leibniz]
      rw [e] at hd
      exact hr (C_injective (Fin 8) K (by rw [hd, C_0]))

/-! ## §2. Templates and their placements -/

/-- Placement of a template on the common set `C₄ = {0,1,2}`. -/
def tC4 : Fin 3 → Fin 8 := ![0, 1, 2]
/-- Placement of a template on the common set `C₅ = {0,1,3}`. -/
def tC5 : Fin 3 → Fin 8 := ![0, 1, 3]
/-- Placement of a template on the common set `C₆ = {0,2,3}`. -/
def tC6 : Fin 3 → Fin 8 := ![0, 2, 3]
/-- Placement of a template on the private set `Π₄ = {3,5,6}`. -/
def tP4 : Fin 3 → Fin 8 := ![3, 5, 6]
/-- Placement of a template on the private set `Π₅ = {2,4,6}`. -/
def tP5 : Fin 3 → Fin 8 := ![2, 4, 6]
/-- Placement of a template on the private set `Π₆ = {1,4,5}`. -/
def tP6 : Fin 3 → Fin 8 := ![1, 4, 5]

theorem tC4_injective : Injective tC4 := by decide
theorem tC5_injective : Injective tC5 := by decide
theorem tC6_injective : Injective tC6 := by decide
theorem tP4_injective : Injective tP4 := by decide
theorem tP5_injective : Injective tP5 := by decide
theorem tP6_injective : Injective tP6 := by decide

/-- **Diagonal type**: one of the six placements of the template `η` divides its split determinant
(`(C4), (C5), (C6), (Π4), (Π5), (Π6)` of the note). -/
def DiagType (P : MvPolynomial (Fin 8) K) (η : MvPolynomial (Fin 3) K) : Prop :=
  rename tC4 η ∣ splitDet P 4 ∨ rename tC5 η ∣ splitDet P 5 ∨ rename tC6 η ∣ splitDet P 6 ∨
    rename tP4 η ∣ splitDet P 4 ∨ rename tP5 η ∣ splitDet P 5 ∨ rename tP6 η ∣ splitDet P 6

/-- **Diagonal-type factor**: an irreducible template that involves both diagonal variables `v, w`
and has one of the six diagonal types. -/
def DiagTypeFactor (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ η : MvPolynomial (Fin 3) K, Irreducible η ∧ (1 : Fin 3) ∈ η.vars ∧ (2 : Fin 3) ∈ η.vars ∧
    DiagType P η

/-! ## §3. The degree count -/

/-- **Theorem 1 (c) of the note (degree count).** If `η(X₀,X₁,X₂) ∣ D₄` and the three placements
`η(X₀,X₁,X₂)`, `η(X₀,X₁,X₃)`, `η(X₀,X₂,X₃)` of an irreducible template involving `v, w` all divide `D₅`
of an irreducible, full-support, multi-affine `P`, then `η(X₀,X₁,X₂)` is the graph polynomial of an
invertible Möbius map on the slots `(1, 2)`; in particular `DiagFactor P`. -/
theorem diagFactor_of_tripleDvd {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hMA : PolyMA P) (hvars : P.vars = Finset.univ) {η : MvPolynomial (Fin 3) K}
    (hη : Irreducible η) (h1 : (1 : Fin 3) ∈ η.vars) (h2 : (2 : Fin 3) ∈ η.vars)
    (h4 : rename tC4 η ∣ splitDet P 4) (h5a : rename tC4 η ∣ splitDet P 5)
    (h5b : rename tC5 η ∣ splitDet P 5) (h5c : rename tC6 η ∣ splitDet P 5) : DiagFactor P := by
  classical
  have hD : splitDet P 5 ≠ 0 := splitDet_ne_zero_of_irrFull hirr hMA hvars (by decide)
  have hη' : Prime η := hη.prime
  have p4 := FaceLemmaAux.prime_rename_of_injective tC4_injective hη'
  have p5 := FaceLemmaAux.prime_rename_of_injective tC5_injective hη'
  have p6 := FaceLemmaAux.prime_rename_of_injective tC6_injective hη'
  have v4 : (rename tC4 η).vars = η.vars.image tC4 := FaceLemmaAux.vars_rename_inj tC4_injective η
  have v5 : (rename tC5 η).vars = η.vars.image tC5 := FaceLemmaAux.vars_rename_inj tC5_injective η
  have v6 : (rename tC6 η).vars = η.vars.image tC6 := FaceLemmaAux.vars_rename_inj tC6_injective η
  have m53 : (3 : Fin 8) ∈ (rename tC5 η).vars := by
    rw [v5]; exact Finset.mem_image.mpr ⟨2, h2, rfl⟩
  have m63 : (3 : Fin 8) ∈ (rename tC6 η).vars := by
    rw [v6]; exact Finset.mem_image.mpr ⟨2, h2, rfl⟩
  have m62 : (2 : Fin 8) ∈ (rename tC6 η).vars := by
    rw [v6]; exact Finset.mem_image.mpr ⟨1, h1, rfl⟩
  have n43 : (3 : Fin 8) ∉ (rename tC4 η).vars := by
    rw [v4]; intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact (by decide : ∀ i : Fin 3, tC4 i ≠ 3) i hi
  have n52 : (2 : Fin 8) ∉ (rename tC5 η).vars := by
    rw [v5]; intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact (by decide : ∀ i : Fin 3, tC5 i ≠ 2) i hi
  -- the three placements are pairwise coprime: their product divides `D₅`
  obtain ⟨a, ha⟩ := h5a
  have h5b' : rename tC5 η ∣ a := by
    rcases p5.dvd_or_dvd (ha ▸ h5b) with h | h
    · exact absurd (FaceLemmaAux.vars_subset_of_dvd p4.ne_zero h m53) n43
    · exact h
  obtain ⟨b, hb⟩ := h5b'
  have h5c' : rename tC6 η ∣ b := by
    have h : rename tC6 η ∣ rename tC4 η * (rename tC5 η * b) := by rw [← hb, ← ha]; exact h5c
    rcases p6.dvd_or_dvd h with h | h
    · exact absurd (FaceLemmaAux.vars_subset_of_dvd p4.ne_zero h m63) n43
    · rcases p6.dvd_or_dvd h with h | h
      · exact absurd (FaceLemmaAux.vars_subset_of_dvd p5.ne_zero h m62) n52
      · exact h
  obtain ⟨c, hc⟩ := h5c'
  have hfac : splitDet P 5 = rename tC4 η * (rename tC5 η * (rename tC6 η * c)) := by
    rw [ha, hb, hc]
  have hc0 : c ≠ 0 := fun h ↦ hD (by rw [hfac, h, mul_zero, mul_zero, mul_zero])
  have e6c : rename tC6 η * c ≠ 0 := mul_ne_zero p6.ne_zero hc0
  have e56c : rename tC5 η * (rename tC6 η * c) ≠ 0 := mul_ne_zero p5.ne_zero e6c
  have hdeg : ∀ k : Fin 8, (rename tC4 η).degreeOf k + (rename tC5 η).degreeOf k +
      (rename tC6 η).degreeOf k ≤ 2 := fun k ↦ by
    have h := degreeOf_splitDet_le_two hMA 5 k
    rw [hfac, degreeOf_mul_eq_add p4.ne_zero e56c, degreeOf_mul_eq_add p5.ne_zero e6c,
      degreeOf_mul_eq_add p6.ne_zero hc0] at h
    omega
  have r4 : ∀ i : Fin 3, (rename tC4 η).degreeOf (tC4 i) = η.degreeOf i :=
    fun i ↦ degreeOf_rename_of_injective tC4_injective i
  have r5 : ∀ i : Fin 3, (rename tC5 η).degreeOf (tC5 i) = η.degreeOf i :=
    fun i ↦ degreeOf_rename_of_injective tC5_injective i
  have r6 : ∀ i : Fin 3, (rename tC6 η).degreeOf (tC6 i) = η.degreeOf i :=
    fun i ↦ degreeOf_rename_of_injective tC6_injective i
  -- `X₀`: three copies; `X₁`: two copies; `X₃`: two copies
  have d0 : η.degreeOf 0 = 0 := by
    have h := hdeg 0
    have a4 := r4 0; have a5 := r5 0; have a6 := r6 0
    change (rename tC4 η).degreeOf 0 = _ at a4
    change (rename tC5 η).degreeOf 0 = _ at a5
    change (rename tC6 η).degreeOf 0 = _ at a6
    omega
  have d1 : η.degreeOf 1 ≤ 1 := by
    have h := hdeg 1
    have a4 := r4 1; have a5 := r5 1
    change (rename tC4 η).degreeOf 1 = _ at a4
    change (rename tC5 η).degreeOf 1 = _ at a5
    omega
  have d2 : η.degreeOf 2 ≤ 1 := by
    have h := hdeg 3
    have a5 := r5 2; have a6 := r6 2
    change (rename tC5 η).degreeOf 3 = _ at a5
    change (rename tC6 η).degreeOf 3 = _ at a6
    omega
  -- so `η(X₀,X₁,X₂)` is bi-affine in the slots `1, 2`
  have n0 : (0 : Fin 3) ∉ η.vars := fun h ↦ mem_vars_iff_degreeOf_ne_zero.mp h d0
  have ev : (rename tC4 η).vars ⊆ {1, 2} := by
    rw [v4]; intro w hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    have hi0 : i ≠ 0 := fun h ↦ n0 (h ▸ hi)
    exact (by decide : ∀ i : Fin 3, i ≠ 0 → tC4 i ∈ ({1, 2} : Finset (Fin 8))) i hi0
  have eu : (rename tC4 η).degreeOf 1 ≤ 1 := by
    have a4 := r4 1
    change (rename tC4 η).degreeOf 1 = _ at a4
    omega
  have ew : (rename tC4 η).degreeOf 2 ≤ 1 := by
    have a4 := r4 2
    change (rename tC4 η).degreeOf 2 = _ at a4
    omega
  obtain ⟨g, hg⟩ := eq_mobGraph_of_biaffine (K := K) (u := 1) (v := 2) ev eu ew
  have e1 : (1 : Fin 8) ∈ (rename tC4 η).vars := by
    rw [v4]; exact Finset.mem_image.mpr ⟨1, h1, rfl⟩
  have e2 : (2 : Fin 8) ∈ (rename tC4 η).vars := by
    rw [v4]; exact Finset.mem_image.mpr ⟨2, h2, rfl⟩
  have hgd : gdet g ≠ 0 :=
    gdet_ne_zero_of_irreducible_mobGraph (by decide) (hg ▸ p4.irreducible) (hg ▸ e1) (hg ▸ e2)
  exact ⟨g, hgd, Or.inl (hg ▸ h4)⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3
