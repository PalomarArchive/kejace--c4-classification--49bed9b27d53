module

public import IntegrableSystems.Classification.CubeTypeO2SepAffine
public import IntegrableSystems.Classification.CubeTypeHomogeneousDeclList
public import IntegrableSystems.Classification.CubeTypeU0DeclModuli

/-!
# Separation inputs for the irreducible full-support declared list

Notes `docs/conjectures/o2-mixed-content-cover.md` §16; blueprint `thm:o2e_irr_sep`.

The explicit list `IrrRep` of normal forms (Conjecture L, in declared form, with `∏X − κ` folded into
the class of `X₁X₂X₃X₇ − X₀X₄X₅X₆`):

* `hom a` for `a` a Miwa `M_{1,r}`, generic edge `E_{1,r,0}` or affine `A_{1,p,q,r,0}` representative
  of the homogeneous declared list (`HomDeclRep`);
* `ess p q r`: the essential affine rules `A_{1,p,q,r,1}`, `(1+p)(1+q)(1+r) = 0`;
* `excEdge`: the exceptional edge quadric `E_{1,−1,1}`;
* `binom i κ`: the seven GA binomials `X_A − κ X_B`;
* `sbkp γ`: the level twists `sBKP^γ` (contain `BKP_μ`, `sBKP_c`).

`IrrRel` is the explicit parameter relation (`HomDeclRel`; `(p,q,r)` up to `p ↔ r`; equality;
`BinRel`; conjugacy in `PGL₂`), and nothing across constructors.

* **`u0DeclEquiv_irrPoly_iff`**: for valid representatives, declared equivalence is `IrrRel`
  (algebraically closed, characteristic `0`).
* **`separationInputs_irr`**: `SeparationInputs IrrList U0DeclEquiv IrrPolyRel`.

Not claimed: that `IrrList` is complete for the irreducible full-support GA rules (Conjecture L: the
`thm5`, `thm12`, `conjS`, `residual` inputs), the guarded sector (O2M-Q), O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2SepIrr

open Function Finset MvPolynomial
open O2MainConditional QuarticBinomials O2ListLevelTwist O2SepLevelTwist O2SepQuartic
open O2SepFamilies O2SepAffine

noncomputable section

variable {K : Type*} [Field K]

/-- Representatives of the irreducible full-support declared list. -/
inductive IrrRep (K : Type*)
  | hom (a : HomDeclRep K)
  | ess (p q r : K)
  | excEdge
  | binom (i : Fin 35) (κ : K)
  | sbkp (γ : K × K × K × K)

/-- The polynomial of a representative. -/
def irrPoly : IrrRep K → MvPolynomial (Fin 8) K
  | .hom a => homDeclPoly a
  | .ess p q r => u0AffPoly 1 p q r 1
  | .excEdge => u0EdgeQuad 1 (-1) 1
  | .binom i κ => binomialPoly i κ
  | .sbkp γ => sBKPγ γ

/-- Validity: the homogeneous representative is a Miwa, generic edge or affine one, and the
parameters are as in the list. -/
def IrrRep.Valid : IrrRep K → Prop
  | .hom a => a.Valid ∧ (a.kind = .miwa ∨ a.kind = .edge ∨ a.kind = .affine)
  | .ess p q r => p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ (1 + p) * (1 + q) * (1 + r) = 0
  | .excEdge => True
  | .binom i κ => i ∈ agreeingIndices ∧ κ ≠ 0
  | .sbkp γ => gdet γ ≠ 0

/-- The explicit parameter relation. -/
def IrrRel : IrrRep K → IrrRep K → Prop
  | .hom a, .hom b => HomDeclRel a b
  | .ess p q r, .ess p' q' r' => (p' = p ∧ q' = q ∧ r' = r) ∨ (p' = r ∧ q' = q ∧ r' = p)
  | .excEdge, .excEdge => True
  | .binom i κ, .binom j κ' => BinRel i κ j κ'
  | .sbkp γ, .sbkp γ' => PConj γ γ'
  | _, _ => False

/-! ## The degree-`≤ 2` part as members of the three families -/

theorem u0Family_affine_add_C {P : MvPolynomial (Fin 8) K} (h : U0Family .affine P) (c : K) :
    U0Family .affine (P + C c) := by
  obtain ⟨hd, hr, hb⟩ := h
  have hco : (fun i ↦ (P + C c).coeff (Finsupp.single i 1)) =
      fun i ↦ P.coeff (Finsupp.single i 1) := by
    funext i
    rw [MvPolynomial.coeff_add, coeff_C, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero).symm, add_zero]
  refine ⟨(totalDegree_add _ _).trans (max_le hd (by simp)), ?_, fun i ↦ ?_⟩
  · rw [hco]; exact hr
  · have : (P + C c).coeff (Finsupp.single i 1) = P.coeff (Finsupp.single i 1) := congrFun hco i
    rw [this]; exact hb i

theorem u0Family_ess {p q r : K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    U0Family .affine (u0AffPoly 1 p q r 1) := by
  have e : u0AffPoly 1 p q r 1 = u0AffPoly 1 p q r 0 + C 1 := by
    simp [u0AffPoly]
  rw [e]
  exact u0Family_affine_add_C (u0Family_affine_u0AffPoly hp hq hr) 1

theorem u0Family_miwa (r : K) (hr : r ≠ 0) : U0Family .miwa (u0MiwaPoly 1 r) :=
  ⟨0, 1, r, one_ne_zero, hr, (u0Transl_zero _).symm⟩

theorem u0Family_edge (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) : U0Family .edge (u0EdgeQuad a b c) :=
  ⟨1, a, b, c, one_ne_zero, ha, hb, by rw [C_1, one_mul]⟩

/-- The degree-`≤ 2` representatives and their family kind. -/
def IrrRep.u0Kind? : IrrRep K → Option U0Kind
  | .hom (.miwa _) => some .miwa
  | .hom (.edge _) => some .edge
  | .hom (.affine _ _ _) => some .affine
  | .ess _ _ _ => some .affine
  | .excEdge => some .edge
  | _ => none

theorem u0Family_of_kind {a : IrrRep K} (ha : a.Valid) {k : U0Kind} (hk : a.u0Kind? = some k) :
    U0Family k (irrPoly a) := by
  rcases a with (⟨r⟩ | ⟨r⟩ | ⟨l, i⟩ | ⟨k', r⟩ | ⟨p, q, r⟩) | ⟨p, q, r⟩ | _ | ⟨i, κ⟩ | γ <;>
    simp only [IrrRep.u0Kind?, Option.some.injEq, reduceCtorEq] at hk <;> subst hk
  · exact u0Family_miwa r ha.1
  · exact u0Family_edge 1 r 0 one_ne_zero ha.1
  · exact u0Family_affine_u0AffPoly ha.1.1 ha.1.2.1 ha.1.2.2
  · exact u0Family_ess ha.1 ha.2.1 ha.2.2.1
  · exact u0Family_edge 1 (-1) 1 one_ne_zero (neg_ne_zero.mpr one_ne_zero)

theorem polyMA_irrPoly (a : IrrRep K) : PolyMA (irrPoly a) := by
  rcases a with a | ⟨p, q, r⟩ | _ | ⟨i, κ⟩ | γ
  · exact homDeclPoly_polyMA a
  · exact polyMA_u0AffPoly 1 p q r 1
  · exact (u0Family_edge (K := K) 1 (-1) 1 one_ne_zero (neg_ne_zero.mpr one_ne_zero)).polyMA
  · exact polyMA_binomialPoly i κ
  · exact polyMA_sBKPγ γ

/-! ## Cross-constructor separation -/

theorem deg2_kind [Infinite K] {a b : IrrRep K} (ha : a.Valid) (hb : b.Valid) {k l : U0Kind}
    (hk : a.u0Kind? = some k) (hl : b.u0Kind? = some l)
    (h : U0DeclEquiv (evalP (irrPoly a)) (evalP (irrPoly b))) : k = l :=
  u0Kind_eq_of_u0DeclEquiv (u0Family_of_kind ha hk) (u0Family_of_kind hb hl) h

theorem deg2_binom [Infinite K] {a : IrrRep K} (ha : a.Valid) {k : U0Kind}
    (hk : a.u0Kind? = some k) {i : Fin 35} (hi : i ∈ agreeingIndices) {κ : K} (hκ : κ ≠ 0) :
    ¬ U0DeclEquiv (evalP (irrPoly a)) (evalP (binomialPoly i κ)) := by
  have hF := u0Family_of_kind ha hk
  cases k with
  | affine => exact not_u0DeclEquiv_affine_binomialPoly hF hi hκ
  | miwa => exact not_u0DeclEquiv_u0Family_binomialPoly (by decide) hF i κ
  | edge => exact not_u0DeclEquiv_u0Family_binomialPoly (by decide) hF i κ

theorem deg2_sbkp [CharZero K] {a : IrrRep K} (ha : a.Valid) {k : U0Kind}
    (hk : a.u0Kind? = some k) {γ : K × K × K × K} (hγ : gdet γ ≠ 0) :
    ¬ U0DeclEquiv (evalP (irrPoly a)) (evalP (sBKPγ γ)) := fun h ↦
  not_u0DeclEquiv_sBKPγ_u0Family hγ (u0Family_of_kind ha hk) (Relation.EqvGen.symm _ _ h)

private theorem not_affEss_zero (p q r : K) : ¬ AffEss p q r 0 := fun h ↦ h.2 rfl

/-- **Separation of the irreducible full-support declared list** (algebraically closed,
characteristic `0`): two valid representatives are declared equivalent iff `IrrRel`. -/
theorem u0DeclEquiv_irrPoly_iff [IsAlgClosed K] [CharZero K] {a b : IrrRep K} (ha : a.Valid)
    (hb : b.Valid) : U0DeclEquiv (evalP (irrPoly a)) (evalP (irrPoly b)) ↔ IrrRel a b := by
  have : Infinite K := IsAlgClosed.instInfinite
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  constructor
  · intro h
    rcases a with (⟨r⟩ | ⟨r⟩ | ⟨l, i⟩ | ⟨k, r⟩ | ⟨p, q, r⟩) | ⟨p, q, r⟩ | _ | ⟨i, κ⟩ | γ
    · rcases b with (⟨r'⟩ | ⟨r'⟩ | ⟨l', i'⟩ | ⟨k', r'⟩ | ⟨p', q', r'⟩) | ⟨p', q', r'⟩ | _ | ⟨j, κ'⟩ | γ'
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mp h
      · exact absurd (deg2_kind ha hb rfl rfl h) (by decide)
      · exact absurd hb.2 (by simp [HomDeclRep.kind])
      · exact absurd hb.2 (by simp [HomDeclRep.kind])
      · exact absurd (deg2_kind ha hb rfl rfl h) (by decide)
      · exact absurd (deg2_kind ha hb rfl rfl h) (by decide)
      · exact absurd (deg2_kind ha hb rfl rfl h) (by decide)
      · exact absurd h (deg2_binom ha rfl hb.1 hb.2)
      · exact absurd h (deg2_sbkp ha rfl hb)
    · rcases b with (⟨r'⟩ | ⟨r'⟩ | ⟨l', i'⟩ | ⟨k', r'⟩ | ⟨p', q', r'⟩) | ⟨p', q', r'⟩ | _ | ⟨j, κ'⟩ | γ'
      · exact absurd (deg2_kind ha hb rfl rfl h) (by decide)
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mp h
      · exact absurd hb.2 (by simp [HomDeclRep.kind])
      · exact absurd hb.2 (by simp [HomDeclRep.kind])
      · exact absurd (deg2_kind ha hb rfl rfl h) (by decide)
      · exact absurd (deg2_kind ha hb rfl rfl h) (by decide)
      · exact absurd (Relation.EqvGen.symm _ _ h) (not_u0DeclEquiv_edge_exc h2 ha.1)
      · exact absurd h (deg2_binom ha rfl hb.1 hb.2)
      · exact absurd h (deg2_sbkp ha rfl hb)
    · rcases b with (⟨r'⟩ | ⟨r'⟩ | ⟨l', i'⟩ | ⟨k', r'⟩ | ⟨p', q', r'⟩) | ⟨p', q', r'⟩ | _ | ⟨j, κ'⟩ | γ'
      · exact absurd ha.2 (by simp [HomDeclRep.kind])
      · exact absurd ha.2 (by simp [HomDeclRep.kind])
      · exact absurd ha.2 (by simp [HomDeclRep.kind])
      · exact absurd ha.2 (by simp [HomDeclRep.kind])
      · exact absurd ha.2 (by simp [HomDeclRep.kind])
      · exact absurd ha.2 (by simp [HomDeclRep.kind])
      · exact absurd ha.2 (by simp [HomDeclRep.kind])
      · exact absurd ha.2 (by simp [HomDeclRep.kind])
      · exact absurd ha.2 (by simp [HomDeclRep.kind])
    · rcases b with (⟨r'⟩ | ⟨r'⟩ | ⟨l', i'⟩ | ⟨k', r'⟩ | ⟨p', q', r'⟩) | ⟨p', q', r'⟩ | _ | ⟨j, κ'⟩ | γ'
      · exact absurd ha.2 (by simp [HomDeclRep.kind])
      · exact absurd ha.2 (by simp [HomDeclRep.kind])
      · exact absurd ha.2 (by simp [HomDeclRep.kind])
      · exact absurd ha.2 (by simp [HomDeclRep.kind])
      · exact absurd ha.2 (by simp [HomDeclRep.kind])
      · exact absurd ha.2 (by simp [HomDeclRep.kind])
      · exact absurd ha.2 (by simp [HomDeclRep.kind])
      · exact absurd ha.2 (by simp [HomDeclRep.kind])
      · exact absurd ha.2 (by simp [HomDeclRep.kind])
    · rcases b with (⟨r'⟩ | ⟨r'⟩ | ⟨l', i'⟩ | ⟨k', r'⟩ | ⟨p', q', r'⟩) | ⟨p', q', r'⟩ | _ | ⟨j, κ'⟩ | γ'
      · exact absurd (deg2_kind ha hb rfl rfl h) (by decide)
      · exact absurd (deg2_kind ha hb rfl rfl h) (by decide)
      · exact absurd hb.2 (by simp [HomDeclRep.kind])
      · exact absurd hb.2 (by simp [HomDeclRep.kind])
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mp h
      · exact absurd ((u0DeclEquiv_u0AffPoly_iff_full h2 one_ne_zero ha.1.1 ha.1.2.1 ha.1.2.2
          one_ne_zero hb.1 hb.2.1 hb.2.2.1).mp h) (by
            rintro (⟨h1, -⟩ | ⟨-, h1, -⟩)
            · exact not_affEss_zero _ _ _ h1
            · exact h1 ⟨hb.2.2.2, one_ne_zero⟩)
      · exact absurd (deg2_kind ha hb rfl rfl h) (by decide)
      · exact absurd h (deg2_binom ha rfl hb.1 hb.2)
      · exact absurd h (deg2_sbkp ha rfl hb)
    · rcases b with (⟨r'⟩ | ⟨r'⟩ | ⟨l', i'⟩ | ⟨k', r'⟩ | ⟨p', q', r'⟩) | ⟨p', q', r'⟩ | _ | ⟨j, κ'⟩ | γ'
      · exact absurd (deg2_kind ha hb rfl rfl h) (by decide)
      · exact absurd (deg2_kind ha hb rfl rfl h) (by decide)
      · exact absurd hb.2 (by simp [HomDeclRep.kind])
      · exact absurd hb.2 (by simp [HomDeclRep.kind])
      · exact absurd ((u0DeclEquiv_u0AffPoly_iff_full h2 one_ne_zero ha.1 ha.2.1 ha.2.2.1
          one_ne_zero hb.1.1 hb.1.2.1 hb.1.2.2).mp h) (by
            rintro (⟨-, h1, -⟩ | ⟨h1, -⟩)
            · exact not_affEss_zero _ _ _ h1
            · exact h1 ⟨ha.2.2.2, one_ne_zero⟩)
      · exact ((u0DeclEquiv_u0AffPoly_iff_full h2 one_ne_zero ha.1 ha.2.1 ha.2.2.1 one_ne_zero
          hb.1 hb.2.1 hb.2.2.1).mp h).elim (fun h ↦ h.2.2)
          (fun h ↦ absurd ⟨ha.2.2.2, one_ne_zero⟩ h.1)
      · exact absurd (deg2_kind ha hb rfl rfl h) (by decide)
      · exact absurd h (deg2_binom ha rfl hb.1 hb.2)
      · exact absurd h (deg2_sbkp ha rfl hb)
    · rcases b with (⟨r'⟩ | ⟨r'⟩ | ⟨l', i'⟩ | ⟨k', r'⟩ | ⟨p', q', r'⟩) | ⟨p', q', r'⟩ | _ | ⟨j, κ'⟩ | γ'
      · exact absurd (deg2_kind ha hb rfl rfl h) (by decide)
      · exact absurd h (not_u0DeclEquiv_edge_exc h2 hb.1)
      · exact absurd hb.2 (by simp [HomDeclRep.kind])
      · exact absurd hb.2 (by simp [HomDeclRep.kind])
      · exact absurd (deg2_kind ha hb rfl rfl h) (by decide)
      · exact absurd (deg2_kind ha hb rfl rfl h) (by decide)
      · trivial
      · exact absurd h (deg2_binom ha rfl hb.1 hb.2)
      · exact absurd h (deg2_sbkp ha rfl hb)
    · rcases b with (⟨r'⟩ | ⟨r'⟩ | ⟨l', i'⟩ | ⟨k', r'⟩ | ⟨p', q', r'⟩) | ⟨p', q', r'⟩ | _ | ⟨j, κ'⟩ | γ'
      · exact absurd (Relation.EqvGen.symm _ _ h) (deg2_binom hb rfl ha.1 ha.2)
      · exact absurd (Relation.EqvGen.symm _ _ h) (deg2_binom hb rfl ha.1 ha.2)
      · exact absurd hb.2 (by simp [HomDeclRep.kind])
      · exact absurd hb.2 (by simp [HomDeclRep.kind])
      · exact absurd (Relation.EqvGen.symm _ _ h) (deg2_binom hb rfl ha.1 ha.2)
      · exact absurd (Relation.EqvGen.symm _ _ h) (deg2_binom hb rfl ha.1 ha.2)
      · exact absurd (Relation.EqvGen.symm _ _ h) (deg2_binom hb rfl ha.1 ha.2)
      · exact (u0DeclEquiv_binomialPoly_iff_binRel ha.2 hb.2).mp h
      · exact absurd (Relation.EqvGen.symm _ _ h) (not_u0DeclEquiv_sBKPγ_binomialPoly hb _ ha.2)
    · rcases b with (⟨r'⟩ | ⟨r'⟩ | ⟨l', i'⟩ | ⟨k', r'⟩ | ⟨p', q', r'⟩) | ⟨p', q', r'⟩ | _ | ⟨j, κ'⟩ | γ'
      · exact absurd (Relation.EqvGen.symm _ _ h) (deg2_sbkp hb rfl ha)
      · exact absurd (Relation.EqvGen.symm _ _ h) (deg2_sbkp hb rfl ha)
      · exact absurd hb.2 (by simp [HomDeclRep.kind])
      · exact absurd hb.2 (by simp [HomDeclRep.kind])
      · exact absurd (Relation.EqvGen.symm _ _ h) (deg2_sbkp hb rfl ha)
      · exact absurd (Relation.EqvGen.symm _ _ h) (deg2_sbkp hb rfl ha)
      · exact absurd (Relation.EqvGen.symm _ _ h) (deg2_sbkp hb rfl ha)
      · exact absurd h (not_u0DeclEquiv_sBKPγ_binomialPoly ha _ hb.2)
      · exact (u0DeclEquiv_sBKPγ_iff ha hb).mp h
  · intro hr
    rcases a with (⟨r⟩ | ⟨r⟩ | ⟨l, i⟩ | ⟨k, r⟩ | ⟨p, q, r⟩) | ⟨p, q, r⟩ | _ | ⟨i, κ⟩ | γ
    · rcases b with (⟨r'⟩ | ⟨r'⟩ | ⟨l', i'⟩ | ⟨k', r'⟩ | ⟨p', q', r'⟩) | ⟨p', q', r'⟩ | _ | ⟨j, κ'⟩ | γ'
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
    · rcases b with (⟨r'⟩ | ⟨r'⟩ | ⟨l', i'⟩ | ⟨k', r'⟩ | ⟨p', q', r'⟩) | ⟨p', q', r'⟩ | _ | ⟨j, κ'⟩ | γ'
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
    · rcases b with (⟨r'⟩ | ⟨r'⟩ | ⟨l', i'⟩ | ⟨k', r'⟩ | ⟨p', q', r'⟩) | ⟨p', q', r'⟩ | _ | ⟨j, κ'⟩ | γ'
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
    · rcases b with (⟨r'⟩ | ⟨r'⟩ | ⟨l', i'⟩ | ⟨k', r'⟩ | ⟨p', q', r'⟩) | ⟨p', q', r'⟩ | _ | ⟨j, κ'⟩ | γ'
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
    · rcases b with (⟨r'⟩ | ⟨r'⟩ | ⟨l', i'⟩ | ⟨k', r'⟩ | ⟨p', q', r'⟩) | ⟨p', q', r'⟩ | _ | ⟨j, κ'⟩ | γ'
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact (u0DeclEquiv_homDeclPoly_iff ha.1 hb.1).mpr hr
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
    · rcases b with (⟨r'⟩ | ⟨r'⟩ | ⟨l', i'⟩ | ⟨k', r'⟩ | ⟨p', q', r'⟩) | ⟨p', q', r'⟩ | _ | ⟨j, κ'⟩ | γ'
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
      · exact (u0DeclEquiv_u0AffPoly_iff_full h2 one_ne_zero ha.1 ha.2.1 ha.2.2.1 one_ne_zero
          hb.1 hb.2.1 hb.2.2.1).mpr (Or.inl ⟨⟨ha.2.2.2, one_ne_zero⟩, ⟨hb.2.2.2, one_ne_zero⟩, hr⟩)
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
    · rcases b with (⟨r'⟩ | ⟨r'⟩ | ⟨l', i'⟩ | ⟨k', r'⟩ | ⟨p', q', r'⟩) | ⟨p', q', r'⟩ | _ | ⟨j, κ'⟩ | γ'
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
      · exact Relation.EqvGen.refl _
      · exact hr.elim
      · exact hr.elim
    · rcases b with (⟨r'⟩ | ⟨r'⟩ | ⟨l', i'⟩ | ⟨k', r'⟩ | ⟨p', q', r'⟩) | ⟨p', q', r'⟩ | _ | ⟨j, κ'⟩ | γ'
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
      · exact (u0DeclEquiv_binomialPoly_iff_binRel ha.2 hb.2).mpr hr
      · exact hr.elim
    · rcases b with (⟨r'⟩ | ⟨r'⟩ | ⟨l', i'⟩ | ⟨k', r'⟩ | ⟨p', q', r'⟩) | ⟨p', q', r'⟩ | _ | ⟨j, κ'⟩ | γ'
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
      · exact hr.elim
      · exact (u0DeclEquiv_sBKPγ_iff ha hb).mpr hr

/-- The irreducible full-support declared list. -/
def IrrList (R : MvPolynomial (Fin 8) K) : Prop := ∃ a : IrrRep K, a.Valid ∧ R = irrPoly a

/-- The explicit relation on its polynomials. -/
def IrrPolyRel (R R' : MvPolynomial (Fin 8) K) : Prop :=
  ∃ a b : IrrRep K, a.Valid ∧ b.Valid ∧ R = irrPoly a ∧ R' = irrPoly b ∧ IrrRel a b

/-- **`SeparationInputs` for the irreducible full-support declared list.** -/
theorem separationInputs_irr [IsAlgClosed K] [CharZero K] :
    SeparationInputs (IrrList (K := K)) U0DeclEquiv IrrPolyRel := by
  rintro R R' ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  constructor
  · exact fun h ↦ ⟨a, b, ha, hb, rfl, rfl, (u0DeclEquiv_irrPoly_iff ha hb).mp h⟩
  · rintro ⟨a', b', ha', hb', ea, eb, hr⟩
    rw [ea, eb]
    exact (u0DeclEquiv_irrPoly_iff ha' hb').mpr hr

end

end IntegrableSystems.CubeType.O2SepIrr
