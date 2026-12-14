/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchB
public import IntegrableSystems.Classification.O2DirectPhase2.QuadOrbit

/-!
# O2 Direct-Proof Phase 3 — `BranchBSplit`: Branch B split into five exact named Props

Lane P11 (`docs/conjectures/o2-direct-phase3.md` §9). `BranchBProp K` (module `BranchB`) is split by
the slot count of the irreducible factors of the split determinants `D₄, D₅, D₆`:

* **one-slot regime** (`OneSlotSplitDets P`: every irreducible factor involves at most one slot):
  `BranchBOneSlotProp K` asks for a common Möbius image of total degree `≤ 2` (the Miwa side; then
  `irrClass_of_mobius_totalDegree_le_two` closes the case). **Proved by
  `OneSlotComplete.branchBOneSlot` (2026-12-01).**
* **multi-slot regime** (`¬ OneSlotSplitDets P`), in four steps:
  1. `BranchBDiagFactorProp K`: some `D_j` has a *diagonal factor* (`DiagFactor P`): the graph of an
     invertible Möbius map on a face diagonal, of type C (`{1,2}` in `D₄`, `{1,3}` in `D₅`, `{2,3}` in
     `D₆`) or of type Π (`{5,6}` in `D₄`, `{4,6}` in `D₅`, `{4,5}` in `D₆`). **Open** (it contains the
     exclusion of the three- and four-slot factors and of the edge-type and non-graph two-slot factors).
  2. `DiagTripleOfDiagFactorProp K`: a diagonal factor of an irreducible, full-support, generically
     agreeing rule gives a *diagonal triple* (`DiagTriple P`): one Möbius map `g` with `X₂ = g(X₁)` a
     factor of `D₄`, `X₃ = g(X₁)` a factor of `D₅` and `X₃ = g(X₂)` a factor of `D₆`.
     **Kernel checked** by `diagTripleOfDiagFactor` in `BranchBDiagNonAff`.
  3. `BranchBDiagRootsProp K`: a diagonal triple gives three root surfaces (`DiagRootSurfaces P`): on
     `X_v = g(X_u)` the rule vanishes at `X₇ = n(X_u)/d(X_u)`, a function of the diagonal slot alone.
     **Kernel checked** by `branchBDiagRoots` in `BranchBDiagNonAff`.
  4. `BranchBDiagClosedProp K`: three root surfaces of an irreducible, full-support, generically
     agreeing rule give a closed case. It follows from the pure-algebra statement
     `DiagRootsClosedProp K` (three root surfaces of an irreducible full-support multi-affine `P`
     give `ParityRankLE2 P`; no 4-cube), by `branchBDiagClosed_of_diagRootsClosed`. **Fully
     kernel checked** by `DiagRootClosure.diagRootsClosed` in `DiagRootsClosed`, including
     constant, affine, quadratic and unreduced pairs in every position.

Steps 2–4 are kernel checked. The sole remaining Path A input is face type
(`BranchBFaceTypeProp`); see `Phase3FaceObligation`. The newer closure modules are downstream
of this definitions file.

Kernel-checked in this module:

* `branchBProp_of_parts`: the five Props `BranchBOneSlotProp`, `BranchBDiagFactorProp`,
  `DiagTripleOfDiagFactorProp`, `BranchBDiagRootsProp`, `BranchBDiagClosedProp` imply `BranchBProp K`
  (`[Infinite K]`, `2 ≠ 0`); `branchBDiagClosed_of_diagRootsClosed`;
* `noE3Factor_of_noE3All`: the hypothesis `NoE3Factor P` of `BranchBProp` follows from `NoE3All P`
  (for irreducible full-support multi-affine `P`);
* `phase3ClosedCase_of_mobius_totalDegree_le_two`: the Miwa-side closure;
* `parityRankLE2_of_diagRootSurfaces_mob`: step 4 for invertible Möbius roots.

The Props are meant for infinite fields: `GenericAgree` is vacuous over a finite field and the root
surfaces are stated pointwise, so the assembly carries `[Infinite K]`.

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

/-! ## §1. Regimes and the exact named Props -/

/-- **One-slot regime**: every irreducible factor of `D₄, D₅, D₆` involves at most one slot. -/
def OneSlotSplitDets (P : MvPolynomial (Fin 8) K) : Prop :=
  ∀ j ∈ ({4, 5, 6} : Finset (Fin 8)), ∀ h : MvPolynomial (Fin 8) K, Irreducible h →
    h ∣ splitDet P j → h.vars.card ≤ 1

/-- The graph polynomial of the Möbius map `g = (p, q, r, s)` between the slots `u` and `v`:
`(r X_u + s) X_v − (p X_u + q)`, whose zero set is `X_v = g(X_u)`. -/
def mobGraph (g : K × K × K × K) (u v : Fin 8) : MvPolynomial (Fin 8) K :=
  (C g.2.2.1 * X u + C g.2.2.2) * X v - (C g.1 * X u + C g.2.1)

/-- **Diagonal triple**: one invertible Möbius map `g` whose graph on the face diagonal `(1, 2)`
divides `D₄`, on `(1, 3)` divides `D₅` and on `(2, 3)` divides `D₆` (the type-C two-slot factors;
for `sBKP^γ`, `g = id`). -/
def DiagTriple (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ g : K × K × K × K, gdet g ≠ 0 ∧ mobGraph g 1 2 ∣ splitDet P 4 ∧
    mobGraph g 1 3 ∣ splitDet P 5 ∧ mobGraph g 2 3 ∣ splitDet P 6

/-- `P = A X₇ + B` vanishes on the surface `{X_u = a, X_v = g(a), X₇ = n(a)/d(a)}`, written
homogeneously in the root pair `(n : d)` (so the root `∞` is `d = 0`) and without denominators. -/
def VanishOnDiagRoot (P : MvPolynomial (Fin 8) K) (g : K × K × K × K) (u v : Fin 8)
    (n d : Polynomial K) : Prop :=
  ∀ (x : Fin 8 → K) (a : K), x u = a → (g.2.2.1 * a + g.2.2.2) * x v = g.1 * a + g.2.1 →
    MvPolynomial.eval x (pderiv 7 P) * Polynomial.eval a n +
      MvPolynomial.eval x (evalVarZero 7 P) * Polynomial.eval a d = 0

/-- **Three root surfaces**: on each of the three diagonals `X_v = g(X_u)`, `(u, v) = (1, 2), (1, 3),
(2, 3)`, the rule vanishes at `X₇ = n(X_u)/d(X_u)`, with root pairs of degree at most two. -/
def DiagRootSurfaces (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ (g : K × K × K × K) (n₄ d₄ n₅ d₅ n₆ d₆ : Polynomial K), gdet g ≠ 0 ∧
    ¬(n₄ = 0 ∧ d₄ = 0) ∧ ¬(n₅ = 0 ∧ d₅ = 0) ∧ ¬(n₆ = 0 ∧ d₆ = 0) ∧
    n₄.natDegree ≤ 2 ∧ d₄.natDegree ≤ 2 ∧ n₅.natDegree ≤ 2 ∧ d₅.natDegree ≤ 2 ∧
    n₆.natDegree ≤ 2 ∧ d₆.natDegree ≤ 2 ∧
    VanishOnDiagRoot P g 1 2 n₄ d₄ ∧ VanishOnDiagRoot P g 1 3 n₅ d₅ ∧ VanishOnDiagRoot P g 2 3 n₆ d₆

/-- **Exact obligation (one-slot regime, the Miwa side).** A rule with the hypotheses of
`BranchBProp` whose split determinants `D₄, D₅, D₆` have only one-slot factors has a common Möbius
image of total degree `≤ 2`. Proved by `OneSlotComplete.branchBOneSlot` over an algebraically closed
characteristic-zero field (reviewed dossier §10, 2026-12-01). -/
def BranchBOneSlotProp (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Fin 8) K, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) → ¬ EscapeE2 P → NoE3Factor P → NoE3All P →
    FaceSupportedSplitDets P → OneSlotSplitDets P →
    ∃ g : K × K × K × K, gdet g ≠ 0 ∧ (cubePull P fun _ ↦ g).totalDegree ≤ 2

/-- **Diagonal factor**: the graph of an invertible Möbius map on a face diagonal divides a split
determinant, as a type-C factor (`{1,2}` in `D₄`, `{1,3}` in `D₅`, `{2,3}` in `D₆`) or as a type-Π
factor (`{5,6}` in `D₄`, `{4,6}` in `D₅`, `{4,5}` in `D₆`). -/
def DiagFactor (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ g : K × K × K × K, gdet g ≠ 0 ∧
    (mobGraph g 1 2 ∣ splitDet P 4 ∨ mobGraph g 1 3 ∣ splitDet P 5 ∨ mobGraph g 2 3 ∣ splitDet P 6 ∨
      mobGraph g 5 6 ∣ splitDet P 4 ∨ mobGraph g 4 6 ∣ splitDet P 5 ∨ mobGraph g 4 5 ∣ splitDet P 6)

/-- **Exact open obligation (multi-slot regime, step 1).** A rule with the hypotheses of
`BranchBProp` that has a factor of `D₄`, `D₅` or `D₆` with at least two slots has a diagonal factor.
Open mathematics (dossier §9.5): it contains the exclusion of the three- and four-slot factors. -/
def BranchBDiagFactorProp (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Fin 8) K, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) → ¬ EscapeE2 P → NoE3Factor P → NoE3All P →
    FaceSupportedSplitDets P → ¬ OneSlotSplitDets P → DiagFactor P

/-- **Exact obligation (multi-slot regime, step 2): transfer.** A diagonal factor of an irreducible,
full-support, generically agreeing rule gives a diagonal triple with the same Möbius map.
Kernel checked by `diagTripleOfDiagFactor` in `BranchBDiagNonAff`; no escape hypothesis. -/
def DiagTripleOfDiagFactorProp (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Fin 8) K, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) → DiagFactor P → DiagTriple P

/-- **Exact obligation (multi-slot regime, step 3): root rigidity on the diagonals.** A diagonal
triple of an irreducible, full-support, generically agreeing rule gives three root surfaces.
Kernel checked by `branchBDiagRoots` in `BranchBDiagNonAff`; no escape hypothesis. -/
def BranchBDiagRootsProp (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Fin 8) K, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) → DiagTriple P → DiagRootSurfaces P

/-- **Exact obligation (multi-slot regime, step 4).** Three root surfaces of an irreducible,
full-support, generically agreeing rule give a closed case. Implied by the pure-algebra statement
`DiagRootsClosedProp K` (`branchBDiagClosed_of_diagRootsClosed`). -/
def BranchBDiagClosedProp (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Fin 8) K, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) → DiagRootSurfaces P → Phase3ClosedCase P

/-- **Sufficient pure-algebra statement for step 4: three root surfaces give parity rank `≤ 2`.**
No 4-cube hypothesis. Proved over every infinite field by `DiagRootClosure.diagRootsClosed`
in the downstream module `DiagRootsClosed`, including constant and quadratic roots. -/
def DiagRootsClosedProp (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Fin 8) K, Irreducible P → PolyMA P → P.vars = Finset.univ →
    DiagRootSurfaces P → ParityRankLE2 P

/-- The pure-algebra statement gives step 4 (through `ParityRankLE2`, the first case of
`O2TriRankLE2`). -/
theorem branchBDiagClosed_of_diagRootsClosed (hC : DiagRootsClosedProp K) :
    BranchBDiagClosedProp K := fun P hirr hMA hvars _ hRS ↦
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hC P hirr hMA hvars hRS)))))

/-! ## §2. The Miwa-side closure and the assembly -/

/-- A rule with a common Möbius image of total degree `≤ 2` lies in a closed case (through the
direct degree-`≤ 2` classification `irrClass_of_mobius_totalDegree_le_two`). -/
theorem phase3ClosedCase_of_mobius_totalDegree_le_two [Infinite K] (h2 : (2 : K) ≠ 0)
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P)) {g : K × K × K × K}
    (hg : gdet g ≠ 0) (hd : (cubePull P fun _ ↦ g).totalDegree ≤ 2) : Phase3ClosedCase P :=
  Or.inr (Or.inr (Or.inr (Or.inr (o2TriRankLE2_of_irrClass hMA
    (irrClass_of_mobius_totalDegree_le_two h2 hirr hMA hvars hGA hg hd)))))

/-- **Branch B from its five parts.** -/
theorem branchBProp_of_parts [Infinite K] (h2 : (2 : K) ≠ 0) (h1 : BranchBOneSlotProp K)
    (hF : BranchBDiagFactorProp K) (hT : DiagTripleOfDiagFactorProp K)
    (hR : BranchBDiagRootsProp K) (hC : BranchBDiagClosedProp K) :
    BranchBProp K := fun P hirr hMA hvars hGA hE2 hE3 hE3' hFS ↦ by
  by_cases hO : OneSlotSplitDets P
  · obtain ⟨g, hg, hd⟩ := h1 P hirr hMA hvars hGA hE2 hE3 hE3' hFS hO
    exact phase3ClosedCase_of_mobius_totalDegree_le_two h2 hirr hMA hvars hGA hg hd
  · have hDF := hF P hirr hMA hvars hGA hE2 hE3 hE3' hFS hO
    have hDT := hT P hirr hMA hvars hGA hDF
    exact hC P hirr hMA hvars hGA (hR P hirr hMA hvars hGA hDT)

/-! ## §3. `NoE3All` implies `NoE3Factor` -/

private theorem evalVarZero_of_notMem {u : Fin 8} {q : MvPolynomial (Fin 8) K} (hq : u ∉ q.vars) :
    evalVarZero u q = q := by
  have e : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) u 0) q = aeval X q :=
    aeval_congr_vars fun w hw ↦ update_of_ne (fun (e : w = u) ↦ hq (e ▸ hw)) _ _
  rw [evalVarZero, e, aeval_X_left_apply]

/-- `Δ_{uv}` of a product `f · q` with `f` free of `X_v` and `q` free of `X_u` vanishes (the
coefficient matrix in `(X_u, X_v)` is an outer product). -/
theorem pairDet_mul_eq_zero {u v : Fin 8} {f q : MvPolynomial (Fin 8) K} (hf : v ∉ f.vars)
    (hq : u ∉ q.vars) : pairDet u v (f * q) = 0 := by
  have e0 : evalVarZero u (f * q) = evalVarZero u f * q := by
    rw [evalVarZero, map_mul, ← evalVarZero, ← evalVarZero, evalVarZero_of_notMem hq]
  have e1 : pderiv u (f * q) = pderiv u f * q := by
    rw [Derivation.leibniz, pderiv_eq_zero_of_notMem_vars hq]; simp [mul_comm]
  have d0 : pderiv v (evalVarZero u f) = 0 :=
    pderiv_eq_zero_of_notMem_vars fun h ↦ hf (vars_evalVarZero_subset u f h)
  have d1 : pderiv v (pderiv u f) = 0 :=
    pderiv_eq_zero_of_notMem_vars fun h ↦ hf (vars_pderiv_subset u f h)
  rw [pairDet, e0, e1, Derivation.leibniz, Derivation.leibniz, d0, d1]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

private theorem notMem_vars_of_dvd {s : Fin 8} {h D : MvPolynomial (Fin 8) K} (hD : D ≠ 0)
    (hs : s ∉ D.vars) (hdvd : h ∣ D) : s ∉ h.vars := by
  obtain ⟨r, rfl⟩ := hdvd
  have hh : h ≠ 0 := left_ne_zero_of_mul hD
  have hr : r ≠ 0 := right_ne_zero_of_mul hD
  have h0 : (h * r).degreeOf s = 0 := by
    by_contra hne
    exact hs (mem_vars_iff_degreeOf_ne_zero.mpr hne)
  rw [degreeOf_mul_eq hh hr] at h0
  exact fun hm ↦ mem_vars_iff_degreeOf_ne_zero.mp hm (by omega)

/-- **`NoE3All` implies `NoE3Factor`** for an irreducible full-support multi-affine rule: a common
irreducible factor `h` of `D_j` and of `A = ∂₇P` is free of `X_j` and has a slot `u`; the cofactor of
`h` in the multi-affine `A` is free of `X_u`, so `Δ_{uj}(A) = 0`. -/
theorem noE3Factor_of_noE3All {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hE3 : NoE3All P) : NoE3Factor P := by
  intro j hj h hh hdvd hA
  have hD : splitDet P j ≠ 0 := splitDet_ne_zero_of_irrFull hirr hMA hvars hj
  have hhj : j ∉ h.vars := notMem_vars_of_dvd hD (notMem_vars_splitDet_self hMA j) hdvd
  have hh7 : (7 : Fin 8) ∉ h.vars := notMem_vars_of_dvd hD (notMem_vars_splitDet_seven hMA j) hdvd
  obtain ⟨u, hu⟩ : ∃ u, u ∈ h.vars := by
    by_contra hne
    have hemp : h.vars = ∅ := Finset.eq_empty_of_forall_notMem fun u hu ↦ hne ⟨u, hu⟩
    have hC : h = C (h.coeff 0) := vars_eq_empty_iff_eq_C.mp hemp
    by_cases hc : h.coeff 0 = 0
    · exact hh.ne_zero (by rw [hC, hc, C_0])
    · exact hh.not_isUnit (hC ▸ (isUnit_iff_ne_zero.mpr hc).map C)
  have hu7 : u ≠ 7 := fun e ↦ hh7 (e ▸ hu)
  have huj : u ≠ j := fun e ↦ hhj (e ▸ hu)
  obtain ⟨q, hq⟩ := hA
  have hA0 : pderiv 7 P ≠ 0 := fun h0 ↦ by
    have := hE3 u j hu7 hj huj
    rw [h0] at this
    exact this (by simp [pairDet, evalVarZero])
  rw [hq] at hA0
  have hh0 : h ≠ 0 := left_ne_zero_of_mul hA0
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hA0
  have hdeg : (pderiv 7 P).degreeOf u ≤ 1 := (degreeOf_pderiv_le_self 7 u P).trans (hMA u)
  rw [hq, degreeOf_mul_eq hh0 hq0] at hdeg
  have hu1 : h.degreeOf u ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hu
  have huq : u ∉ q.vars := fun hm ↦ mem_vars_iff_degreeOf_ne_zero.mp hm (by omega)
  exact hE3 u j hu7 hj huj (by rw [hq]; exact pairDet_mul_eq_zero hhj huq)

/-! ## §4. Step 4 for invertible Möbius roots -/

/-- The linear root pair `(p X + q : r X + s)` of a Möbius map. -/
def mobNum (φ : K × K × K × K) : Polynomial K := Polynomial.C φ.1 * Polynomial.X + Polynomial.C φ.2.1
/-- The denominator of the root pair of a Möbius map. -/
def mobDen (φ : K × K × K × K) : Polynomial K :=
  Polynomial.C φ.2.2.1 * Polynomial.X + Polynomial.C φ.2.2.2

private theorem eval_split_seven {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (x : Fin 8 → K) :
    MvPolynomial.eval x P =
      MvPolynomial.eval x (pderiv 7 P) * x 7 + MvPolynomial.eval x (evalVarZero 7 P) := by
  conv_lhs => rw [eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)]
  simp

/-- A root surface with a Möbius root pair is a 2-slot Type-C Möbius surface in the form used by
`parityRankLE2_of_three_mob_vanish`. -/
theorem vanish_of_vanishOnDiagRoot_mob {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {g φ : K × K × K × K} {u v : Fin 8}
    (h : VanishOnDiagRoot P g u v (mobNum φ) (mobDen φ)) (x : Fin 8 → K) (a : K)
    (hga : mobDenVal g a ≠ 0) (hφa : mobDenVal φ a ≠ 0) (hu : x u = a) (hv : x v = mobVal g a)
    (h7 : x 7 = mobVal φ a) : MvPolynomial.eval x P = 0 := by
  have hv' : (g.2.2.1 * a + g.2.2.2) * x v = g.1 * a + g.2.1 := by
    rw [hv, mobVal]; unfold mobDenVal at hga; field_simp
  have key := h x a hu hv'
  simp only [mobNum, mobDen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] at key
  unfold mobDenVal at hφa
  rw [eval_split_seven hMA, h7, mobVal, ← mul_div_assoc, div_add' _ _ _ hφa, div_eq_zero_iff]
  exact Or.inl (by linear_combination key)

/-- **Step 4 for invertible Möbius roots** (kernel-checked): three root surfaces whose roots are
invertible Möbius maps give `ParityRankLE2 P`. -/
theorem parityRankLE2_of_diagRootSurfaces_mob [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) {g ψ χ φ : K × K × K × K} (hg : gdet g ≠ 0) (hψ : gdet ψ ≠ 0)
    (hχ : gdet χ ≠ 0) (hφ : gdet φ ≠ 0)
    (h12 : VanishOnDiagRoot P g 1 2 (mobNum ψ) (mobDen ψ))
    (h13 : VanishOnDiagRoot P g 1 3 (mobNum χ) (mobDen χ))
    (h23 : VanishOnDiagRoot P g 2 3 (mobNum φ) (mobDen φ)) : ParityRankLE2 P :=
  parityRankLE2_of_three_mob_vanish hMA g φ g χ g ψ hg hφ hg hχ hg hψ
    (fun x a h1 h2 hu hv h7 ↦ vanish_of_vanishOnDiagRoot_mob hMA h23 x a h1 h2 hu hv h7)
    (fun x a h1 h2 hu hv h7 ↦ vanish_of_vanishOnDiagRoot_mob hMA h13 x a h1 h2 hu hv h7)
    (fun x a h1 h2 hu hv h7 ↦ vanish_of_vanishOnDiagRoot_mob hMA h12 x a h1 h2 hu hv h7)

end

end IntegrableSystems.CubeType.O2DirectPhase3
