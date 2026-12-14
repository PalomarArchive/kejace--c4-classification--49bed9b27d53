/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBDiagTypeAlg
public import IntegrableSystems.Classification.O2DirectPhase3.FaceLemmaNV

/-!
# O2 Direct-Proof Phase 3 — `BranchBDiagTypeCtx`: the 4-cube on a divisor `{h = 0}`

Lane P15 (`docs/conjectures/o2-branchB-diag-type-factors.md` §2). A `DivCtx K L` is the data of the
proof of Theorem 1 (a), (b) of the note for one template placement `h = η(z_{f 0}, z_{f 1}, z_{f 2})`
in the eleven initial coordinates: a field `L` with a `K`-algebra map `ψ : K[z] → L` whose kernel is
`(h)` (the residue field of the divisor), the free derivations `D w` (lifting `∂/∂z_w` for a
coordinate `w` not in `h`) and the tangent derivations `T p q = (∂_q h) ∂_p − (∂_p h) ∂_q`.

On this data:

* the lower pairs `(−b̄_ℓ : ā_ℓ)`, normalized to `(−b̄/ā, 1)` or `(1, 0)` (`lowN`, `lowD`); tool (L0)
  (`not_both_zero`);
* the upper cubes (`upEnt` records which entry is a raw coordinate and which a lower pair), their
  upper vectors `(upB, upA)`, and the **six cross identities in `L`** (`cross`);
* the derivatives of the entries (tools (L1), (L2)): `D_lowN_zero`, `D_lowN_ne`, `aL_ne_of_W`;
* tool (Z) (`resDel_zero`), tools (C) + (M) (`resDel_moving`);
* tool (J) for `Δ_{u7}` on an upper cube (`resDel_ne_zero_of_triB`), with the triangular bookkeeping
  as a Boolean check `TriB` that `decide` evaluates;
* the three argument patterns of §3–§4: `transfer` (C-transfers), `pi_W_zero` (Π-transfers),
  `rigid_zero` (the slices of (b)); and `slice_dvd` (the last step of the Π-transfers);
* `ofTemplate`: the residue field of `{h = 0}` as a `DivCtx`.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.DiagTypeAux

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux

noncomputable section

/-! ## §1. Bookkeeping data (decidable) -/

/-- The kind of an entry of an upper cube: a raw coordinate, a lower pair, or the top slot. -/
inductive Ent
  | raw (v : Fin 11)
  | low (ℓ : Fin 4)
  | top
  deriving DecidableEq

/-- The entries of upper cube `i` (slots `0..3` raw, `4..6` the lower pairs, `7` the top). -/
def upEnt (i : Fin 4) : Fin 8 → Ent :=
  ![.raw (upperRaw i 0), .raw (upperRaw i 1), .raw (upperRaw i 2), .raw (upperRaw i 3),
    .low (upperLow i 0), .low (upperLow i 1), .low (upperLow i 2), .top]

/-- A derivation of a Jacobian row: free `∂_w`, or tangent `τ_{p,q}`. -/
inductive DS
  | fr (w : Fin 11)
  | tg (p q : Fin 11)
  deriving DecidableEq

/-- The coordinate `w` is not one of the seven coordinates of the lower cube `ℓ`. -/
def outB (ℓ : Fin 4) (w : Fin 11) : Bool := decide (∀ s : Fin 8, s ≠ 7 → faceMap ℓ s ≠ w)

/-- The coordinate `w` is one of the seven coordinates of the lower cube `ℓ`. -/
def inB (ℓ : Fin 4) (w : Fin 11) : Bool := decide (∃ s : Fin 8, s ≠ 7 ∧ faceMap ℓ s = w)

/-- The cube `ℓ` is generic for the placement `f`: `h` involves a coordinate outside `ℓ`. -/
def genB (f : Fin 3 → Fin 11) (ℓ : Fin 4) : Bool := outB ℓ (f 1) || outB ℓ (f 2)

/-- The coordinate `w` does not occur in the placement `f`. -/
def freeB (f : Fin 3 → Fin 11) (w : Fin 11) : Bool := decide (∀ j, f j ≠ w)

/-- The entry `e` is constant for `∂_w` (`dg`: lower cubes whose pair is degenerate for `∂_w`). -/
def ECB (dg : List (Fin 4)) (w : Fin 11) : Ent → Bool
  | .raw v => v != w
  | .low ℓ => outB ℓ w || decide (ℓ ∈ dg)
  | .top => true

/-- Every entry of upper cube `i` other than slot `s` (and `7`) is `∂_w`-constant. -/
def ConstB (dg : List (Fin 4)) (w : Fin 11) (i : Fin 4) (s : Option (Fin 8)) : Bool :=
  (List.finRange 8).all fun k ↦ k == 7 || some k == s || ECB dg w (upEnt i k)

/-- A zero entry of the Jacobian. -/
def ZB (e : Ent) : DS → Bool
  | .fr w => match e with
    | .raw v => v != w
    | .low ℓ => outB ℓ w
    | .top => true
  | .tg _ _ => false

/-- A nonzero diagonal entry of the Jacobian (`nd`: explicitly nondegenerate lower cubes). -/
def DB (f : Fin 3 → Fin 11) (nd : List (Fin 4 × Fin 11)) (e : Ent) : DS → Bool
  | .fr w => match e with
    | .raw v => v == w
    | .low ℓ => inB ℓ w && (genB f ℓ || decide ((ℓ, w) ∈ nd))
    | .top => false
  | .tg p q => match e with
    | .raw v => v == p && p != q && (q == f 1 || q == f 2)
    | _ => false

/-- The derivation of a row is defined (free derivations only off the placement). -/
def FB (f : Fin 3 → Fin 11) : DS → Bool
  | .fr w => freeB f w
  | .tg _ _ => true

/-- The Jacobian of upper cube `i` along the list `l` of slots, with rows `sp`, is triangular. -/
def TriB (f : Fin 3 → Fin 11) (nd : List (Fin 4 × Fin 11)) (sp : Fin 8 → DS) (i : Fin 4) :
    List (Fin 8) → Bool
  | [] => true
  | k :: l => DB f nd (upEnt i k) (sp k) && FB f (sp k) && l.all (fun j ↦ ZB (upEnt i j) (sp k)) &&
      TriB f nd sp i l

/-! ## §2. The context -/

/-- Hypotheses on the rule. -/
structure RuleHyp {K : Type*} [Field K] (P : MvPolynomial (Fin 8) K) : Prop where
  irr : Irreducible P
  ma : PolyMA P
  vars : P.vars = Finset.univ
  ga : GenericAgree (evalP P)

/-- **The divisor data** of a template placement `h = rename f η` in the eleven coordinates. -/
structure DivCtx (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L] where
  f : Fin 3 → Fin 11
  η : MvPolynomial (Fin 3) K
  ψ : MvPolynomial (Fin 11) K →ₐ[K] L
  D : Fin 11 → Derivation K L L
  T : Fin 11 → Fin 11 → Derivation K L L
  inj : Injective f
  irr : Irreducible η
  v1 : (1 : Fin 3) ∈ η.vars
  v2 : (2 : Fin 3) ∈ η.vars
  ker : ∀ r, ψ r = 0 ↔ rename f η ∣ r
  hD : ∀ w, (∀ j, f j ≠ w) → ∀ r, D w (ψ r) = ψ (pderiv w r)
  hT : ∀ p q r, T p q (ψ r) =
    ψ (pderiv q (rename f η) * pderiv p r - pderiv p (rename f η) * pderiv q r)

namespace DivCtx

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (C : DivCtx K L)

/-- The divisor `h = η(z_{f 0}, z_{f 1}, z_{f 2})`. -/
def h : MvPolynomial (Fin 11) K := rename C.f C.η

theorem prime_h : Prime C.h :=
  prime_rename_of_injective C.inj (UniqueFactorizationMonoid.irreducible_iff_prime.mp C.irr)

theorem vars_h : C.h.vars = C.η.vars.image C.f := vars_rename_inj C.inj C.η

theorem f1_mem : C.f 1 ∈ C.h.vars := by rw [vars_h]; exact mem_image_of_mem _ C.v1

theorem f2_mem : C.f 2 ∈ C.h.vars := by rw [vars_h]; exact mem_image_of_mem _ C.v2

theorem psi_eq_zero {r : MvPolynomial (Fin 11) K} : C.ψ r = 0 ↔ C.h ∣ r := C.ker r

theorem D_psi {w : Fin 11} (hw : freeB C.f w = true) (r : MvPolynomial (Fin 11) K) :
    C.D w (C.ψ r) = C.ψ (pderiv w r) :=
  C.hD w (of_decide_eq_true hw) r

theorem D_X {w : Fin 11} (hw : freeB C.f w = true) (v : Fin 11) :
    C.D w (C.ψ (X v)) = if v = w then 1 else 0 := by
  rw [C.D_psi hw, pderiv_X, Pi.single_apply]
  split_ifs <;> simp

/-- `ψ` of a renamed polynomial is the substitution of the images of the coordinates. -/
theorem psi_rename (c : MvPolynomial (Fin 3) K) :
    C.ψ (rename C.f c) = aeval (fun j ↦ C.ψ (X (C.f j))) c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n ih => simp only [map_mul, ih, rename_X, aeval_X]

/-! ### Lower pairs -/

variable (P : MvPolynomial (Fin 8) K)

/-- `ā_ℓ`. -/
def aL (ℓ : Fin 4) : L := C.ψ (lowerA (evalP P) ℓ)
/-- `b̄_ℓ`. -/
def bL (ℓ : Fin 4) : L := C.ψ (lowerB (evalP P) ℓ)

open Classical in
/-- Numerator of the normalized lower pair: `−b̄/ā`, or `1` if `ā = 0`. -/
def lowN (ℓ : Fin 4) : L := if C.aL P ℓ = 0 then 1 else -C.bL P ℓ / C.aL P ℓ
open Classical in
/-- Denominator of the normalized lower pair: `1`, or `0` if `ā = 0`. -/
def lowD (ℓ : Fin 4) : L := if C.aL P ℓ = 0 then 0 else 1
open Classical in
/-- The scale: `(−b̄, ā) = lowS · (lowN, lowD)`. -/
def lowS (ℓ : Fin 4) : L := if C.aL P ℓ = 0 then -C.bL P ℓ else C.aL P ℓ

theorem neg_bL_eq (ℓ : Fin 4) : -C.bL P ℓ = C.lowS P ℓ * C.lowN P ℓ := by
  unfold lowS lowN
  split_ifs with h0
  · ring
  · field_simp

theorem aL_eq (ℓ : Fin 4) : C.aL P ℓ = C.lowS P ℓ * C.lowD P ℓ := by
  unfold lowS lowD
  split_ifs with h0
  · rw [h0]; ring
  · ring

/-- The entries of an upper cube, as values in `L`. -/
def entN : Ent → L
  | .raw v => C.ψ (X v)
  | .low ℓ => C.lowN P ℓ
  | .top => 0

/-- The denominators of the entries of an upper cube. -/
def entD : Ent → L
  | .raw _ => 1
  | .low ℓ => C.lowD P ℓ
  | .top => 1

/-- The scales of the entries of an upper cube. -/
def entS : Ent → L
  | .raw _ => 1
  | .low ℓ => C.lowS P ℓ
  | .top => 1

/-- Numerators of upper cube `i`. -/
def upN (i : Fin 4) (k : Fin 8) : L := C.entN P (upEnt i k)
/-- Denominators of upper cube `i`. -/
def upD (i : Fin 4) (k : Fin 8) : L := C.entD P (upEnt i k)

/-- `B̄_i` (normalized). -/
def upB (i : Fin 4) : L := homog (evalP P) (update (C.upN P i) 7 0) (update (C.upD P i) 7 1)
/-- `Ā_i` (normalized). -/
def upA (i : Fin 4) : L := homog (evalP P) (update (C.upN P i) 7 1) (update (C.upD P i) 7 0)

theorem entPair_ne (e : Ent) : ¬(C.entN P e = 0 ∧ C.entD P e = 0) := by
  cases e with
  | raw v => simp [entD]
  | low ℓ =>
    simp only [entN, entD, lowN, lowD]
    split_ifs <;> simp
  | top => simp [entD]

variable {P}

private theorem pderiv7_ne_zero (hP : RuleHyp P) : pderiv 7 P ≠ 0 := by
  intro h0
  have e := eq_pderiv_mul_X_add_of_deg_le_one (hP.ma 7)
  rw [h0, zero_mul, zero_add] at e
  have : (7 : Fin 8) ∈ P.vars := by rw [hP.vars]; exact mem_univ _
  rw [e] at this
  exact notMem_vars_evalVarZero 7 P this

private theorem rename_faceMap_ne_zero {ℓ : Fin 4} {G : MvPolynomial (Fin 8) K} (hG : G ≠ 0) :
    rename (faceMap ℓ) G ≠ 0 := fun h0 ↦
  hG (rename_injective _ (faceMap_injective ℓ) (by rw [h0, map_zero]))

/-- **(L0)** The lower pair is never `(0, 0)`. -/
theorem not_both_zero [Infinite K] (hP : RuleHyp P) (ℓ : Fin 4) :
    ¬(C.aL P ℓ = 0 ∧ C.bL P ℓ = 0) := by
  rintro ⟨ha, hb⟩
  rw [aL, psi_eq_zero, lowerA_eq_rename hP.ma] at ha
  rw [bL, psi_eq_zero, lowerB_eq_rename hP.ma] at hb
  have hsub : (↑C.h.vars : Set (Fin 11)) ⊆ Set.range (faceMap ℓ) := by
    intro v hv
    have h1 := vars_subset_of_dvd (rename_faceMap_ne_zero (pderiv7_ne_zero hP)) ha hv
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ h1)
    exact Set.mem_range_self s
  obtain ⟨h', hh'⟩ := exists_rename_eq_of_vars_subset_range C.h (faceMap ℓ) (faceMap_injective ℓ)
    hsub
  have d1 : h' ∣ pderiv 7 P :=
    dvd_of_rename_dvd_rename (faceMap_injective ℓ) (by rw [hh']; exact ha)
  have d2 : h' ∣ evalVarZero 7 P :=
    dvd_of_rename_dvd_rename (faceMap_injective ℓ) (by rw [hh']; exact hb)
  have hu := isUnit_of_dvd_pderiv7_and_evalVarZero7 hP.irr hP.ma
    (by rw [hP.vars]; exact mem_univ _) d1 d2
  exact C.prime_h.not_unit (hh' ▸ hu.map (rename (faceMap ℓ)))

theorem lowS_ne_zero [Infinite K] (hP : RuleHyp P) (ℓ : Fin 4) : C.lowS P ℓ ≠ 0 := by
  unfold lowS
  split_ifs with h0
  · exact neg_ne_zero.mpr fun hb ↦ C.not_both_zero hP ℓ ⟨h0, hb⟩
  · exact h0

theorem entS_ne_zero [Infinite K] (hP : RuleHyp P) (e : Ent) : C.entS P e ≠ 0 := by
  cases e with
  | raw v => exact one_ne_zero
  | low ℓ => exact C.lowS_ne_zero hP ℓ
  | top => exact one_ne_zero

/-! ### The upper vectors and the cross identities -/

private theorem psi_upperN (i : Fin 4) (c : MvPolynomial (Fin 11) K) (k : Fin 8) :
    C.ψ (upperN (evalP P) c i k) = C.entS P (upEnt i k) * update (C.upN P i) 7 (C.ψ c) k := by
  have hb : ∀ ℓ, C.ψ (-lowerB (evalP P) ℓ) = C.lowS P ℓ * C.lowN P ℓ := fun ℓ ↦ by
    rw [map_neg]; exact C.neg_bL_eq P ℓ
  fin_cases i <;> fin_cases k <;>
    simp [upperN, upEnt, upN, entN, entS, upperRaw, upperLow, hb]

private theorem psi_upperD (i : Fin 4) (c : MvPolynomial (Fin 11) K) (k : Fin 8) :
    C.ψ (upperD (evalP P) c i k) = C.entS P (upEnt i k) * update (C.upD P i) 7 (C.ψ c) k := by
  have ha : ∀ ℓ, C.ψ (lowerA (evalP P) ℓ) = C.lowS P ℓ * C.lowD P ℓ := fun ℓ ↦ C.aL_eq P ℓ
  fin_cases i <;> fin_cases k <;>
    simp [upperD, upEnt, upD, entD, entS, upperLow, ha]

theorem psi_upperB (i : Fin 4) :
    C.ψ (upperB (evalP P) i) = (∏ k, C.entS P (upEnt i k)) * C.upB P i := by
  rw [upperB, map_homog_rr]
  have hN : (⇑C.ψ ∘ upperN (evalP P) 0 i) =
      fun k ↦ C.entS P (upEnt i k) * update (C.upN P i) 7 0 k := by
    funext k; rw [comp_apply, C.psi_upperN i 0 k, map_zero]
  have hD : (⇑C.ψ ∘ upperD (evalP P) 1 i) =
      fun k ↦ C.entS P (upEnt i k) * update (C.upD P i) 7 1 k := by
    funext k; rw [comp_apply, C.psi_upperD i 1 k, map_one]
  rw [hN, hD, homog_mul]
  rfl

theorem psi_upperA (i : Fin 4) :
    C.ψ (upperA (evalP P) i) = (∏ k, C.entS P (upEnt i k)) * C.upA P i := by
  rw [upperA, map_homog_rr]
  have hN : (⇑C.ψ ∘ upperN (evalP P) 1 i) =
      fun k ↦ C.entS P (upEnt i k) * update (C.upN P i) 7 1 k := by
    funext k; rw [comp_apply, C.psi_upperN i 1 k, map_one]
  have hD : (⇑C.ψ ∘ upperD (evalP P) 0 i) =
      fun k ↦ C.entS P (upEnt i k) * update (C.upD P i) 7 0 k := by
    funext k; rw [comp_apply, C.psi_upperD i 0 k, map_zero]
  rw [hN, hD, homog_mul]
  rfl

/-- **The six cross identities in `L`.** -/
theorem cross [Infinite K] (hP : RuleHyp P) (i j : Fin 4) :
    C.upB P i * C.upA P j - C.upB P j * C.upA P i = 0 := by
  have h0 := congrArg C.ψ (O2Direct.crossPoly_eq_zero_of_genericAgree hP.ma hP.ga i j)
  rw [crossPoly, map_sub, map_mul, map_mul, map_zero, C.psi_upperB, C.psi_upperA, C.psi_upperB,
    C.psi_upperA] at h0
  have hs : (∏ k, C.entS P (upEnt i k)) * ∏ k, C.entS P (upEnt j k) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ C.entS_ne_zero hP _)
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ C.entS_ne_zero hP _)
  refine (mul_eq_zero.mp ?_).resolve_left hs
  linear_combination h0

/-! ### Genericity and the lower Wronskians -/

/-- A polynomial in the slots of a generic cube is not divisible by `h`. -/
theorem not_dvd_of_gen {ℓ : Fin 4} (hgen : genB C.f ℓ = true) {G : MvPolynomial (Fin 8) K}
    (hG0 : G ≠ 0) (hG7 : (7 : Fin 8) ∉ G.vars) : ¬ C.h ∣ rename (faceMap ℓ) G := by
  intro hd
  have hsub := vars_subset_of_dvd (rename_faceMap_ne_zero hG0) hd
  have key : ∀ v ∈ C.h.vars, outB ℓ v = true → False := by
    intro v hv hout
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ (hsub hv))
    exact of_decide_eq_true hout s (fun e ↦ hG7 (e ▸ hs)) rfl
  unfold genB at hgen
  rcases Bool.or_eq_true_iff.mp hgen with h1 | h2
  · exact key _ C.f1_mem h1
  · exact key _ C.f2_mem h2

theorem aL_ne_of_gen (hP : RuleHyp P) [Infinite K] {ℓ : Fin 4} (hgen : genB C.f ℓ = true) :
    C.aL P ℓ ≠ 0 := by
  rw [aL, Ne, psi_eq_zero, lowerA_eq_rename hP.ma]
  exact C.not_dvd_of_gen hgen (pderiv7_ne_zero hP) (notMem_vars_pderiv_of_deg_le_one (hP.ma 7))

private theorem pderiv_rename_out {ℓ : Fin 4} {w : Fin 11} (hout : outB ℓ w = true)
    {G : MvPolynomial (Fin 8) K} (hG7 : (7 : Fin 8) ∉ G.vars) :
    pderiv w (rename (faceMap ℓ) G) = 0 := by
  refine pderiv_eq_zero_of_notMem_vars fun hw ↦ ?_
  obtain ⟨s, hs, hsw⟩ := Finset.mem_image.mp (vars_rename _ _ hw)
  exact of_decide_eq_true hout s (fun e ↦ hG7 (e ▸ hs)) hsw

/-- A coordinate outside the cube `ℓ` has zero lower Wronskian. -/
theorem lowerW_out [Infinite K] (hP : RuleHyp P) {ℓ : Fin 4} {w : Fin 11}
    (hout : outB ℓ w = true) : lowerW (evalP P) w ℓ = 0 := by
  rw [lowerW, lowerA_eq_rename hP.ma, lowerB_eq_rename hP.ma,
    pderiv_rename_out hout (notMem_vars_pderiv_of_deg_le_one (hP.ma 7)),
    pderiv_rename_out hout (notMem_vars_evalVarZero 7 P)]
  ring

theorem psiW_ne_of_gen [Infinite K] (hP : RuleHyp P) {ℓ : Fin 4} {w : Fin 11}
    (hgen : genB C.f ℓ = true) (hin : inB ℓ w = true) : C.ψ (lowerW (evalP P) w ℓ) ≠ 0 := by
  obtain ⟨s, hs7, rfl⟩ := of_decide_eq_true hin
  rw [lowerW_eq_rename_splitDet hP.ma ℓ s, Ne, psi_eq_zero]
  exact C.not_dvd_of_gen hgen (splitDet_ne_zero_of_irrFull hP.irr hP.ma hP.vars hs7)
    (notMem_vars_splitDet_seven hP.ma s)

/-- Divisibility of a placed template gives a degenerate cube. -/
theorem psiW_of_dvd [Infinite K] (hP : RuleHyp P) {ℓ : Fin 4} {s : Fin 8} {t : Fin 3 → Fin 8}
    (ht : faceMap ℓ ∘ t = C.f) (hd : rename t C.η ∣ splitDet P s) :
    C.ψ (lowerW (evalP P) (faceMap ℓ s) ℓ) = 0 := by
  rw [lowerW_eq_rename_splitDet hP.ma ℓ s, psi_eq_zero, h, ← ht, ← rename_rename]
  exact map_dvd _ hd

/-- A degenerate cube gives divisibility of a placed template. -/
theorem dvd_of_psiW [Infinite K] (hP : RuleHyp P) {ℓ : Fin 4} {s : Fin 8} {t : Fin 3 → Fin 8}
    (ht : faceMap ℓ ∘ t = C.f) (h0 : C.ψ (lowerW (evalP P) (faceMap ℓ s) ℓ) = 0) :
    rename t C.η ∣ splitDet P s := by
  rw [lowerW_eq_rename_splitDet hP.ma ℓ s, psi_eq_zero, h, ← ht, ← rename_rename] at h0
  exact dvd_of_rename_dvd_rename (faceMap_injective ℓ) h0

/-! ### Derivatives of the entries (tools (L1), (L2)) -/

theorem D_lowD {w : Fin 11} (ℓ : Fin 4) : C.D w (C.lowD P ℓ) = 0 := by
  unfold lowD; split_ifs <;> simp

theorem D_lowN_of {w : Fin 11} (hw : freeB C.f w = true) {ℓ : Fin 4} (ha : C.aL P ℓ ≠ 0) :
    C.D w (C.lowN P ℓ) = -C.ψ (lowerW (evalP P) w ℓ) / C.aL P ℓ ^ 2 := by
  unfold lowN
  rw [if_neg ha, Derivation.leibniz_div, map_neg]
  simp only [aL, bL, D_psi C hw, lowerW, map_sub, map_mul, smul_eq_mul]
  unfold aL at ha
  field_simp
  ring

/-- If the Wronskian does not vanish on the divisor, then `ā ≠ 0` (converse half of (L2)). -/
theorem aL_ne_of_W {w : Fin 11} (hw : freeB C.f w = true) {ℓ : Fin 4}
    (hW : C.ψ (lowerW (evalP P) w ℓ) ≠ 0) : C.aL P ℓ ≠ 0 := by
  intro ha
  apply hW
  have hda : C.ψ (pderiv w (lowerA (evalP P) ℓ)) = 0 := by
    rw [← C.D_psi hw]; unfold aL at ha; rw [ha, map_zero]
  unfold aL at ha
  rw [lowerW, map_sub, map_mul, map_mul, ha, hda]
  ring

theorem D_lowN_zero {w : Fin 11} (hw : freeB C.f w = true) {ℓ : Fin 4}
    (hW : C.ψ (lowerW (evalP P) w ℓ) = 0) : C.D w (C.lowN P ℓ) = 0 := by
  by_cases ha : C.aL P ℓ = 0
  · unfold lowN; rw [if_pos ha]; simp
  · rw [C.D_lowN_of hw ha, hW]; simp

theorem D_lowN_ne {w : Fin 11} (hw : freeB C.f w = true) {ℓ : Fin 4}
    (hW : C.ψ (lowerW (evalP P) w ℓ) ≠ 0) : C.D w (C.lowN P ℓ) ≠ 0 := by
  have ha := C.aL_ne_of_W hw hW
  rw [C.D_lowN_of hw ha]
  exact div_ne_zero (neg_ne_zero.mpr hW) (pow_ne_zero 2 ha)

theorem lowD_eq_one {w : Fin 11} (hw : freeB C.f w = true) {ℓ : Fin 4}
    (hW : C.ψ (lowerW (evalP P) w ℓ) ≠ 0) : C.lowD P ℓ = 1 := by
  unfold lowD; rw [if_neg (C.aL_ne_of_W hw hW)]

/-- Constancy of an entry. -/
theorem ent_const [Infinite K] (hP : RuleHyp P) {w : Fin 11} (hw : freeB C.f w = true)
    {dg : List (Fin 4)} (hdg : ∀ ℓ ∈ dg, C.ψ (lowerW (evalP P) w ℓ) = 0) {e : Ent}
    (he : ECB dg w e = true) : C.D w (C.entN P e) = 0 ∧ C.D w (C.entD P e) = 0 := by
  cases e with
  | raw v =>
    simp only [ECB, bne_iff_ne, ne_eq] at he
    simp [entN, entD, C.D_X hw, he]
  | low ℓ =>
    refine ⟨C.D_lowN_zero hw ?_, C.D_lowD ℓ⟩
    simp only [ECB, Bool.or_eq_true, decide_eq_true_eq] at he
    rcases he with h1 | h1
    · rw [lowerW_out hP h1, map_zero]
    · exact hdg ℓ h1
  | top => simp [entN, entD]

theorem const_of [Infinite K] (hP : RuleHyp P) {w : Fin 11} (hw : freeB C.f w = true)
    {dg : List (Fin 4)} (hdg : ∀ ℓ ∈ dg, C.ψ (lowerW (evalP P) w ℓ) = 0) {i : Fin 4}
    {s : Option (Fin 8)} (hc : ConstB dg w i s = true) (k : Fin 8) (hk7 : k ≠ 7)
    (hks : some k ≠ s) : C.D w (C.upN P i k) = 0 ∧ C.D w (C.upD P i k) = 0 := by
  have h1 := List.all_eq_true.mp hc k (List.mem_finRange k)
  have h2 : ECB dg w (upEnt i k) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with (h1 | h1) | h1
    · exact absurd h1 hk7
    · exact absurd h1 hks
    · exact h1
  exact C.ent_const hP hw hdg h2

/-! ### Tools (Z), (C) + (M) -/

/-- **Tool (Z).** -/
theorem resDel_zero (hP : RuleHyp P) (i : Fin 4) {s : Fin 8} (hs : s ≠ 7) (hB : C.upB P i = 0)
    (hA : C.upA P i = 0) : resDel P s (C.upN P i) (C.upD P i) = 0 :=
  resDel_of_zero hP.ma hs hB hA (C.entPair_ne P _)

/-- **Tools (C) and (M).** -/
theorem resDel_moving [Infinite K] (hP : RuleHyp P) {w : Fin 11} (i j : Fin 4) {s : Fin 8} (hs : s ≠ 7)
    (hci : ∀ k, k ≠ 7 → C.D w (C.upN P i k) = 0 ∧ C.D w (C.upD P i k) = 0)
    (hW : ¬(C.upB P i = 0 ∧ C.upA P i = 0))
    (hcj : ∀ k, k ≠ s → k ≠ 7 → C.D w (C.upN P j k) = 0 ∧ C.D w (C.upD P j k) = 0)
    (hmove : C.upN P j s * C.D w (C.upD P j s) - C.upD P j s * C.D w (C.upN P j s) ≠ 0) :
    resDel P s (C.upN P j) (C.upD P j) = 0 := by
  have hroot := homog_root_of_cross (n := C.upN P j) (d := C.upD P j) (Bi := C.upB P i)
    (Ai := C.upA P i) hP.ma (C.cross hP i j)
  have hn : ∀ c : L, C.D w c = 0 → ∀ k, C.D w (update (C.upN P i) 7 c k) = 0 := by
    intro c hc k
    by_cases hk : k = 7
    · subst hk; rw [update_self]; exact hc
    · rw [update_of_ne hk]; exact (hci k hk).1
  have hd : ∀ c : L, C.D w c = 0 → ∀ k, C.D w (update (C.upD P i) 7 c k) = 0 := by
    intro c hc k
    by_cases hk : k = 7
    · subst hk; rw [update_self]; exact hc
    · rw [update_of_ne hk]; exact (hci k hk).2
  have hB : C.D w (C.upB P i) = 0 :=
    der_homog_eq_zero (C.D w) (evalP P) (hn 0 (map_zero _)) (hd 1 (C.D w).map_one_eq_zero)
  have hA : C.D w (C.upA P i) = 0 :=
    der_homog_eq_zero (C.D w) (evalP P) (hn 1 (C.D w).map_one_eq_zero) (hd 0 (map_zero _))
  exact resDel_of_moving (C.D w) hP.ma hs (fun k h1 h2 ↦ (hcj k h1 h2).1)
    (fun k h1 h2 ↦ (hcj k h1 h2).2) (by rw [map_neg, hB, neg_zero]) hA
    (fun h ↦ hW ⟨neg_eq_zero.mp h.1, h.2⟩) hmove hroot

theorem moving_low {w : Fin 11} (hw : freeB C.f w = true) {j : Fin 4} {s : Fin 8} {ℓ : Fin 4}
    (he : upEnt j s = .low ℓ) (hW : C.ψ (lowerW (evalP P) w ℓ) ≠ 0) :
    C.upN P j s * C.D w (C.upD P j s) - C.upD P j s * C.D w (C.upN P j s) ≠ 0 := by
  simp only [upN, upD, he, entN, entD, C.lowD_eq_one hw hW, Derivation.map_one_eq_zero, mul_zero,
    one_mul, zero_sub, neg_ne_zero]
  exact C.D_lowN_ne hw hW

theorem moving_raw {w : Fin 11} (hw : freeB C.f w = true) {j : Fin 4} {s : Fin 8}
    (he : upEnt j s = .raw w) :
    C.upN P j s * C.D w (C.upD P j s) - C.upD P j s * C.D w (C.upN P j s) ≠ 0 := by
  simp [upN, upD, he, entN, entD, C.D_X hw]

theorem W_ne_of_ind (hP : RuleHyp P) {i : Fin 4} {s : Fin 8} (hs : s ≠ 7)
    (hind : resDel P s (C.upN P i) (C.upD P i) ≠ 0) : ¬(C.upB P i = 0 ∧ C.upA P i = 0) :=
  fun h ↦ hind (C.resDel_zero hP i hs h.1 h.2)

/-! ### The three argument patterns -/

/-- **C-transfer** (§3): a degenerate entry of an upper cube whose other entries are constant and
independent forces the degeneracy of the moving entry of another such cube. -/
theorem transfer [Infinite K] (hP : RuleHyp P) {w : Fin 11} (hw : freeB C.f w = true)
    {i₁ i₂ : Fin 4} {s₁ s₂ : Fin 8} {ℓ₁ ℓ₂ : Fin 4} (hs₁ : s₁ ≠ 7) (hs₂ : s₂ ≠ 7)
    (he₁ : upEnt i₁ s₁ = .low ℓ₁) (he₂ : upEnt i₂ s₂ = .low ℓ₂)
    (hc₁ : ConstB [] w i₁ (some s₁) = true) (hc₂ : ConstB [] w i₂ (some s₂) = true)
    (hind₁ : resDel P s₁ (C.upN P i₁) (C.upD P i₁) ≠ 0)
    (hind₂ : resDel P s₂ (C.upN P i₂) (C.upD P i₂) ≠ 0)
    (hdeg : C.ψ (lowerW (evalP P) w ℓ₁) = 0) : C.ψ (lowerW (evalP P) w ℓ₂) = 0 := by
  by_contra hW
  have hdg : ∀ ℓ ∈ ([] : List (Fin 4)), C.ψ (lowerW (evalP P) w ℓ) = 0 := by simp
  have hci : ∀ k, k ≠ 7 → C.D w (C.upN P i₁ k) = 0 ∧ C.D w (C.upD P i₁ k) = 0 := by
    intro k hk
    by_cases hks : k = s₁
    · subst hks
      simp only [upN, upD, he₁, entN, entD]
      exact ⟨C.D_lowN_zero hw hdeg, C.D_lowD ℓ₁⟩
    · exact C.const_of hP hw hdg hc₁ k hk (by simpa using hks)
  exact hind₂ (C.resDel_moving hP i₁ i₂ hs₂ hci (C.W_ne_of_ind hP hs₁ hind₁)
    (fun k hk1 hk2 ↦ C.const_of hP hw hdg hc₂ k hk2 (by simpa using hk1))
    (C.moving_low hw he₂ hW))

/-- **Π-transfer, first half** (§3): the upper vector of the cube with the degenerate entry vanishes. -/
theorem pi_W_zero [Infinite K] (hP : RuleHyp P) {w : Fin 11} (hw : freeB C.f w = true)
    {i₁ i₂ : Fin 4} {s₁ s₂ : Fin 8} {ℓ₁ ℓ₂ : Fin 4} (hs₂ : s₂ ≠ 7)
    (he₁ : upEnt i₁ s₁ = .low ℓ₁) (he₂ : upEnt i₂ s₂ = .low ℓ₂)
    (hc₁ : ConstB [] w i₁ (some s₁) = true) (hc₂ : ConstB [] w i₂ (some s₂) = true)
    (hind₂ : resDel P s₂ (C.upN P i₂) (C.upD P i₂) ≠ 0)
    (hdeg : C.ψ (lowerW (evalP P) w ℓ₁) = 0) (hmov : C.ψ (lowerW (evalP P) w ℓ₂) ≠ 0) :
    C.upB P i₁ = 0 ∧ C.upA P i₁ = 0 := by
  by_contra hW
  have hdg : ∀ ℓ ∈ ([] : List (Fin 4)), C.ψ (lowerW (evalP P) w ℓ) = 0 := by simp
  have hci : ∀ k, k ≠ 7 → C.D w (C.upN P i₁ k) = 0 ∧ C.D w (C.upD P i₁ k) = 0 := by
    intro k hk
    by_cases hks : k = s₁
    · subst hks
      simp only [upN, upD, he₁, entN, entD]
      exact ⟨C.D_lowN_zero hw hdeg, C.D_lowD ℓ₁⟩
    · exact C.const_of hP hw hdg hc₁ k hk (by simpa using hks)
  exact hind₂ (C.resDel_moving hP i₁ i₂ hs₂ hci hW
    (fun k hk1 hk2 ↦ C.const_of hP hw hdg hc₂ k hk2 (by simpa using hk1))
    (C.moving_low hw he₂ hmov))

/-- **Rigidity slice** (§4, steps 1–2): a cube all of whose entries are constant and independent
gives `Δ_{r7} = 0` on a cube whose raw slot `r` holds the moving coordinate. -/
theorem rigid_zero [Infinite K] (hP : RuleHyp P) {w : Fin 11} (hw : freeB C.f w = true)
    {dg : List (Fin 4)} (hdg : ∀ ℓ ∈ dg, C.ψ (lowerW (evalP P) w ℓ) = 0) {i₁ i₂ : Fin 4}
    {s₁ r : Fin 8} (hs₁ : s₁ ≠ 7) (hr : r ≠ 7) (hc₁ : ConstB dg w i₁ none = true)
    (hind₁ : resDel P s₁ (C.upN P i₁) (C.upD P i₁) ≠ 0) (he₂ : upEnt i₂ r = .raw w)
    (hc₂ : ConstB dg w i₂ (some r) = true) : resDel P r (C.upN P i₂) (C.upD P i₂) = 0 :=
  C.resDel_moving hP i₁ i₂ hr (fun k hk ↦ C.const_of hP hw hdg hc₁ k hk (by simp))
    (C.W_ne_of_ind hP hs₁ hind₁) (fun k hk1 hk2 ↦ C.const_of hP hw hdg hc₂ k hk2 (by simpa using hk1))
    (C.moving_raw hw he₂)

/-! ### Tool (J) on an upper cube -/

/-- The derivation of a row. -/
def dsDer : DS → Derivation K L L
  | .fr w => C.D w
  | .tg p q => C.T p q

private theorem T_X {p q : Fin 11} (hpq : p ≠ q) : C.T p q (C.ψ (X p)) = C.ψ (pderiv q C.h) := by
  rw [C.hT, pderiv_X, pderiv_X, Pi.single_apply, Pi.single_apply, if_pos rfl, if_neg hpq]
  simp [h]

private theorem psi_pderiv_h_ne [CharZero K] {q : Fin 11} (hq : q ∈ C.h.vars) :
    C.ψ (pderiv q C.h) ≠ 0 := by
  rw [Ne, psi_eq_zero]
  have hne : pderiv q C.h ≠ 0 := fun h0 ↦ notMem_vars_of_pderiv_eq_zero h0 hq
  exact not_dvd_pderiv_self hne

private theorem diag_ok [Infinite K] [CharZero K] (hP : RuleHyp P)
    {nd : List (Fin 4 × Fin 11)} (hnd : ∀ x ∈ nd, C.ψ (lowerW (evalP P) x.2 x.1) ≠ 0)
    {e : Ent} {d : DS} (hdb : DB C.f nd e d = true) (hfb : FB C.f d = true) :
    C.dsDer d (C.entN P e) ≠ 0 ∧ C.entD P e = 1 := by
  cases d with
  | fr w =>
    have hw : freeB C.f w = true := hfb
    cases e with
    | raw v =>
      simp only [DB, beq_iff_eq] at hdb
      subst hdb
      simp [dsDer, entN, entD, C.D_X hw]
    | low ℓ =>
      simp only [DB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hdb
      obtain ⟨hin, hg | hn⟩ := hdb
      · have hW := C.psiW_ne_of_gen hP hg hin
        exact ⟨C.D_lowN_ne hw hW, C.lowD_eq_one hw hW⟩
      · have hW := hnd _ hn
        exact ⟨C.D_lowN_ne hw hW, C.lowD_eq_one hw hW⟩
    | top => simp [DB] at hdb
  | tg p q =>
    cases e with
    | raw v =>
      simp only [DB, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.or_eq_true] at hdb
      obtain ⟨⟨rfl, hpq⟩, hq⟩ := hdb
      refine ⟨?_, rfl⟩
      simp only [dsDer, entN]
      rw [C.T_X hpq]
      refine C.psi_pderiv_h_ne ?_
      rcases hq with rfl | rfl
      · exact C.f1_mem
      · exact C.f2_mem
    | low ℓ => simp [DB] at hdb
    | top => simp [DB] at hdb

private theorem zero_ok [Infinite K] (hP : RuleHyp P) {e : Ent} {d : DS}
    (hzb : ZB e d = true) (hfb : FB C.f d = true) : C.dsDer d (C.entN P e) = 0 := by
  cases d with
  | fr w =>
    have hw : freeB C.f w = true := hfb
    cases e with
    | raw v =>
      simp only [ZB, bne_iff_ne, ne_eq] at hzb
      simp [dsDer, entN, C.D_X hw, hzb]
    | low ℓ =>
      simp only [ZB] at hzb
      exact C.D_lowN_zero hw (by rw [lowerW_out hP hzb, map_zero])
    | top => simp [dsDer, entN]
  | tg p q => simp [ZB] at hzb

theorem tri_of_triB [Infinite K] [CharZero K] (hP : RuleHyp P) {nd : List (Fin 4 × Fin 11)}
    (hnd : ∀ x ∈ nd, C.ψ (lowerW (evalP P) x.2 x.1) ≠ 0) (sp : Fin 8 → DS) (i : Fin 4) :
    ∀ l : List (Fin 8), TriB C.f nd sp i l = true →
      TriOK (fun k ↦ C.dsDer (sp k)) (C.upN P i) l ∧ ∀ k ∈ l, C.upD P i k = 1
  | [], _ => ⟨trivial, by simp⟩
  | k :: l, hb => by
    simp only [TriB, Bool.and_eq_true, List.all_eq_true] at hb
    obtain ⟨⟨⟨hdb, hfb⟩, hz⟩, hrest⟩ := hb
    obtain ⟨ih1, ih2⟩ := tri_of_triB hP hnd sp i l hrest
    obtain ⟨hdiag, hd1⟩ := C.diag_ok hP hnd hdb hfb
    refine ⟨⟨hdiag, fun j hj ↦ C.zero_ok hP (hz j hj) hfb, ih1⟩, fun j hj ↦ ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hd1
    · exact ih2 j hj

private theorem polyMA_pderiv₃ {A : MvPolynomial (Fin 8) K} (h : PolyMA A) (k : Fin 8) :
    PolyMA (pderiv k A) := fun v ↦ (degreeOf_pderiv_le_self k v A).trans (h v)

private theorem polyMA_evalVarZero₃ {A : MvPolynomial (Fin 8) K} (h : PolyMA A) (k : Fin 8) :
    PolyMA (evalVarZero k A) := fun v ↦ by
  rw [evalVarZero_eq_evalSetZero]; exact (degreeOf_evalSetZero_le _ _ _).trans (h v)

variable (P) in
/-- `Δ_{u7}` at denominators `1` is `−D_u` evaluated at the numerators. -/
theorem resDel_eq_neg_aeval [Infinite K] (hMA : PolyMA P) {u : Fin 8} (hu : u ≠ 7)
    (n d : Fin 8 → L) (hd : ∀ k, k ≠ u → k ≠ 7 → d k = 1) :
    resDel P u n d = -aeval n (splitDet P u) := by
  have hD : resD0 u d = 1 := by
    funext k
    unfold resD0
    by_cases h7 : k = 7
    · subst h7; simp
    · by_cases hku : k = u
      · subst hku; simp [update_of_ne h7]
      · simp [update_of_ne h7, update_of_ne hku, hd k hku h7]
  have hA : PolyMA (pderiv 7 P) := polyMA_pderiv₃ hMA 7
  have hB : PolyMA (evalVarZero 7 P) := polyMA_evalVarZero₃ hMA 7
  have e := rrF_del hMA u
  simp only [rrF, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at e
  have hcong : aeval (resN0 u n) (splitDet P u) = aeval n (splitDet P u) := by
    refine aeval_congr_vars fun k hk ↦ ?_
    have hk7 : k ≠ 7 := fun e ↦ notMem_vars_splitDet_seven hMA u (e ▸ hk)
    have hku : k ≠ u := fun e ↦ notMem_vars_splitDet_self hMA u (e ▸ hk)
    simp [resN0, update_of_ne hk7, update_of_ne hku]
  rw [resDel, hD]
  simp only [rrAl, rrBe, rrGa, rrDe]
  rw [homog_one_aeval (polyMA_pderiv₃ hA u), homog_one_aeval (polyMA_evalVarZero₃ hB u),
    homog_one_aeval (polyMA_pderiv₃ hB u), homog_one_aeval (polyMA_evalVarZero₃ hA u), ← hcong]
  have := congrArg (aeval (resN0 u n)) e
  simp only [map_add, map_mul, map_neg, rrAl, rrBe, rrGa, rrDe] at this
  linear_combination this

/-- **Tool (J) on an upper cube**: a triangular Jacobian on the six slots other than `u, 7` gives
`Δ_{u7} ≠ 0`. -/
theorem resDel_ne_zero_of_triB [Infinite K] [CharZero K] [CharZero L] (hP : RuleHyp P)
    {nd : List (Fin 4 × Fin 11)} (hnd : ∀ x ∈ nd, C.ψ (lowerW (evalP P) x.2 x.1) ≠ 0)
    (sp : Fin 8 → DS) (i : Fin 4) {u : Fin 8} (hu : u ≠ 7) (l : List (Fin 8))
    (hl : ∀ k, k ∈ l ↔ (k ≠ u ∧ k ≠ 7)) (hnodup : l.Nodup) (hb : TriB C.f nd sp i l = true) :
    resDel P u (C.upN P i) (C.upD P i) ≠ 0 := by
  obtain ⟨ht, hd1⟩ := C.tri_of_triB hP hnd sp i l hb
  rw [resDel_eq_neg_aeval P hP.ma hu _ _ (fun k h1 h2 ↦ hd1 k ((hl k).mpr ⟨h1, h2⟩)), neg_ne_zero]
  refine aeval_ne_zero_of_tri _ _ l hnodup ht
    (splitDet_ne_zero_of_irrFull hP.irr hP.ma hP.vars hu) fun k hk ↦ ?_
  exact List.mem_toFinset.mpr ((hl k).mpr ⟨fun e ↦ notMem_vars_splitDet_self hP.ma u (e ▸ hk),
    fun e ↦ notMem_vars_splitDet_seven hP.ma u (e ▸ hk)⟩)

/-- **The slice step of the Π-transfers**: if `Δ_{u7}` vanishes on an upper cube whose slots
`t 0, t 1, t 2` hold the coordinates of `h` (in order) and whose remaining slots are independent
over the constants of derivations that kill those coordinates, then `rename t η ∣ D_u`. -/
theorem slice_dvd [Infinite K] [CharZero K] [CharZero L] (hP : RuleHyp P)
    {nd : List (Fin 4 × Fin 11)} (hnd : ∀ x ∈ nd, C.ψ (lowerW (evalP P) x.2 x.1) ≠ 0)
    (sp : Fin 8 → DS) (i : Fin 4) {u : Fin 8} (hu : u ≠ 7) {t : Fin 3 → Fin 8} (ht : Injective t)
    (hraw : ∀ j, upEnt i (t j) = .raw (C.f j)) (l : List (Fin 8))
    (hcover : ∀ k, k ≠ u → k ≠ 7 → (∃ j, t j = k) ∨ k ∈ l) (hnodup : l.Nodup)
    (hb : TriB C.f nd sp i l = true)
    (hkill : (l.all fun k ↦ (List.finRange 3).all fun j ↦ ZB (upEnt i (t j)) (sp k) &&
      FB C.f (sp k)) = true)
    (hz : resDel P u (C.upN P i) (C.upD P i) = 0) : rename t C.η ∣ splitDet P u := by
  obtain ⟨htri, hd1⟩ := C.tri_of_triB hP hnd sp i l hb
  have hd : ∀ k, k ≠ u → k ≠ 7 → C.upD P i k = 1 := by
    intro k h1 h2
    rcases hcover k h1 h2 with ⟨j, rfl⟩ | hk
    · simp [upD, hraw j, entD]
    · exact hd1 k hk
  rw [resDel_eq_neg_aeval P hP.ma hu _ _ hd, neg_eq_zero] at hz
  refine rename_dvd_of_slice (fun k ↦ C.dsDer (sp k)) (C.upN P i) ht (fun c hc ↦ ?_) l
    (fun k hk j ↦ ?_) hnodup htri (fun k hk ↦ ?_) hz
  · have e : (C.upN P i ∘ t) = fun j ↦ C.ψ (X (C.f j)) := by
      funext j; simp [upN, hraw j, entN]
    rw [e, ← C.psi_rename, psi_eq_zero] at hc
    exact dvd_of_rename_dvd_rename C.inj hc
  · have h1 := List.all_eq_true.mp hkill k hk
    have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
    simp only [Bool.and_eq_true] at h2
    exact C.zero_ok hP h2.1 h2.2
  · exact hcover k (fun e ↦ notMem_vars_splitDet_self hP.ma u (e ▸ hk))
      (fun e ↦ notMem_vars_splitDet_seven hP.ma u (e ▸ hk))

end DivCtx

/-! ## §3. The residue field of a template placement -/

section Residue

variable {K : Type*} [Field K]

/-- The tangent derivation `(∂_q h) ∂_p − (∂_p h) ∂_q` of `K[z]`. -/
def tanDer (g : MvPolynomial (Fin 11) K) (p q : Fin 11) :
    Derivation K (MvPolynomial (Fin 11) K) (MvPolynomial (Fin 11) K) :=
  pderiv q g • pderiv p - pderiv p g • pderiv q

theorem tanDer_apply (g : MvPolynomial (Fin 11) K) (p q : Fin 11) (r : MvPolynomial (Fin 11) K) :
    tanDer g p q r = pderiv q g * pderiv p r - pderiv p g * pderiv q r := by
  simp [tanDer, smul_eq_mul]

variable (I : Ideal (MvPolynomial (Fin 11) K)) [I.IsPrime]

/-- `ψ` as a `K`-algebra map. -/
def psiAlg : MvPolynomial (Fin 11) K →ₐ[K] resF I :=
  { psi I with
    commutes' := fun c ↦ by
      change psi I (algebraMap K _ c) = _
      rw [psi, RingHom.comp_apply, Ideal.Quotient.mk_algebraMap,
        ← IsScalarTower.algebraMap_apply] }

theorem psiAlg_apply (r : MvPolynomial (Fin 11) K) : psiAlg I r = psi I r := rfl

end Residue

variable {K : Type*} [Field K]

theorem pderiv_rename_free {f : Fin 3 → Fin 11} (hf : Injective f) (η : MvPolynomial (Fin 3) K)
    {w : Fin 11} (hw : ∀ j, f j ≠ w) : pderiv w (rename f η) = 0 := by
  refine pderiv_eq_zero_of_notMem_vars fun hv ↦ ?_
  rw [vars_rename_inj hf] at hv
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
  exact hw j rfl

open Classical in
/-- **The residue field of `{h = 0}` as a divisor context**, for `h = rename f η`. -/
def ofTemplate (f : Fin 3 → Fin 11) (hf : Injective f) (η : MvPolynomial (Fin 3) K)
    (hirr : Irreducible η) (h1 : (1 : Fin 3) ∈ η.vars) (h2 : (2 : Fin 3) ∈ η.vars)
    [(Ideal.span {rename f η}).IsPrime] : DivCtx K (resF (Ideal.span {rename f η})) where
  f := f
  η := η
  ψ := psiAlg _
  D w := if hw : ∀ j, f j ≠ w then
      LDer _ (pderiv w) (der_mem_span_of (by
        rw [pderiv_rename_free hf η hw]; exact Ideal.zero_mem _))
    else 0
  T p q := LDer _ (tanDer (rename f η) p q) (der_mem_span_of (by
    rw [tanDer_apply, mul_comm, sub_self]; exact Ideal.zero_mem _))
  inj := hf
  irr := hirr
  v1 := h1
  v2 := h2
  ker r := by rw [psiAlg_apply, psi_eq_zero_iff, Ideal.mem_span_singleton]
  hD w hw r := by
    simp only [dif_pos hw, psiAlg_apply]
    exact LDer_psi _ _ _ r
  hT p q r := by
    simp only [psiAlg_apply]
    rw [LDer_psi, tanDer_apply]

theorem charZero_resF [CharZero K] (I : Ideal (MvPolynomial (Fin 11) K)) [I.IsPrime] :
    CharZero (resF I) :=
  charZero_of_injective_algebraMap (algebraMap K (resF I)).injective

end

end IntegrableSystems.CubeType.O2DirectPhase3.DiagTypeAux
