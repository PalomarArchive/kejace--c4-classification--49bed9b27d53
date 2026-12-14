module

public import IntegrableSystems.Classification.CubeTypeHomogeneousDeclFace
public import IntegrableSystems.Classification.CubeTypeHomogeneousPencilSeparate
public import IntegrableSystems.Classification.CubeTypeU0DeclIff
public import IntegrableSystems.Classification.CubeTypeU0DeclConverse
public import IntegrableSystems.Classification.CubeTypeN2RecipWitness
public import IntegrableSystems.Classification.CubeTypeN2HomRecip
public import IntegrableSystems.Classification.CubeTypeHomogeneousReciprocalEquiv
public import IntegrableSystems.Classification.CubeTypeHomogeneousQuadMobClasses
public import IntegrableSystems.Classification.CubeTypeHomogeneousCubicMobClasses
public import IntegrableSystems.Classification.CubeTypeHomogeneousFaceEquiv
public import IntegrableSystems.Classification.CubeTypeU0SpanIff

/-!
# The homogeneous quadric and face-cubic lists modulo the declared relation

Blueprint chapter `Classification_CubeTypeHomogeneousDeclList`.

Scope. Over `K̄` of characteristic zero, an irreducible multi-affine homogeneous `GenericAgree`
polynomial of degree `2`, of degree `3` missing a slot, or of degree `6` or `7`, is
declared-equivalent (`U0DeclEquiv` on evaluations) to exactly one representative of an explicit
list (`HomDeclRep`, `homDeclPoly`, `HomDeclRep.Valid`), up to an explicit relation on parameters
(`HomDeclRel`). Not covered: the full-support cubic stratum (the `U₀` degree-`3` problem, owner
CAS), degrees `4, 5`, reducible forms (`HomQuadRedNF`, `HomCubRedNF`, `HomRedNF`), non-homogeneous
forms, O2 and BHCC. The declared relation does not preserve degree: a sextic is declared-equivalent
to a quadric of the list, a septic to a linear form.

* `HomDeclRep`, `homDeclPoly`, `HomDeclRep.Valid`, `HomDeclRel`, `HomDeclRep.kind`: the list.
* `homDeclPoly_polyMA`, `homDeclPoly_scope`: the listed forms are multi-affine, and the valid
  quadric and cubic representatives are irreducible homogeneous GA forms.
* `u0Family_affine_u0AffPoly`, `linPoly_eq_u0AffPoly`: the affine representative.
* `mobEquiv_homDeclPoly_kind`, `u0DeclEquiv_homDeclPoly_iff`: valid representatives are
  declared-equivalent iff `HomDeclRel` (characteristic zero).
* `u0DeclEquiv_faceRecip_univ`: full inversion is a declared step on irreducible full-support GA
  forms (infinite `K`).
* `exists_homDeclRep`, `homogeneous_classification_declared`: every form in scope reaches exactly
  one class of the list (`K` algebraically closed of characteristic zero).
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the declared list -/

section List

/-- **Representatives of the declared homogeneous list**: Miwa `M_{1,r}`, edge `E_{1,r,0}`, face
pairing `homFace l i`, face cubic `faceCub k r`, affine `A_{1,p,q,r,0}`. Project-local (chapter
`Classification_CubeTypeHomogeneousDeclList`); degrees 2, 3 (off full support), 6, 7 only. -/
inductive HomDeclRep (K : Type*)
  | miwa (r : K)
  | edge (r : K)
  | face (l : K) (i : Fin 9)
  | cubic (k : Fin 3) (r : Fin 4 → K)
  | affine (p q r : K)

/-- **The polynomial of a representative.** Project-local. -/
def homDeclPoly : HomDeclRep K → MvPolynomial (Fin 8) K
  | .miwa r => u0MiwaPoly 1 r
  | .edge r => u0EdgeQuad 1 r 0
  | .face l i => homFace l i
  | .cubic k r => faceCub k r
  | .affine p q r => u0AffPoly 1 p q r 0

/-- **Validity of a representative**: nonzero parameters, and `r₀ r₃ = r₁ r₂` for the face cubic.
Project-local. -/
def HomDeclRep.Valid : HomDeclRep K → Prop
  | .miwa r => r ≠ 0
  | .edge r => r ≠ 0
  | .face l _ => l ≠ 0
  | .cubic _ r => (∀ i, r i ≠ 0) ∧ r 0 * r 3 = r 1 * r 2
  | .affine p q r => p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0

/-- **The parameter relation** of the declared list: same kind, and Miwa `r' = r`, edge
`r'² = r²`, face `l' = l` with `j ∈ {i, rhoFace i}`, cubic `CubAlt` up to a nonzero scalar, affine
`AffOrbit`. Project-local. -/
def HomDeclRel : HomDeclRep K → HomDeclRep K → Prop
  | .miwa r, .miwa r' => r' = r
  | .edge r, .edge r' => r' ^ 2 = r ^ 2
  | .face l i, .face l' j => l' = l ∧ (j = i ∨ j = rhoFace i)
  | .cubic k r, .cubic k' r' =>
      ∃ t : K, t ≠ 0 ∧ ∃ k'' s, CubAlt k r k'' s ∧ k' = k'' ∧ r' = fun i ↦ t * s i
  | .affine p q r, .affine p' q' r' => AffOrbit p q r p' q' r'
  | _, _ => False

/-- **The Möbius kind of a representative** (`HomMobKind`). Project-local. -/
def HomDeclRep.kind : HomDeclRep K → HomMobKind
  | .miwa _ => .miwa
  | .edge _ => .edge
  | .face _ _ => .face
  | .cubic _ _ => .cubic
  | .affine _ _ _ => .affine

/-- Related representatives have the same kind. -/
private theorem hdl_kind_eq_of_rel {a b : HomDeclRep K} (h : HomDeclRel a b) :
    a.kind = b.kind := by
  cases a <;> cases b <;> first | rfl | exact h.elim

end List

/-! ## Project-local Mathlib supplement — the listed forms are in scope -/

section Scope

private theorem hdl_polyMA_mon (c : K) {i j : Fin 8} (hij : i ≠ j) :
    PolyMA (C c * X i * X j : MvPolynomial (Fin 8) K) := by
  intro v
  refine (degreeOf_mul_le v _ _).trans ((Nat.add_le_add_right (degreeOf_C_mul_le _ v c) _).trans ?_)
  rw [degreeOf_X, degreeOf_X]
  split_ifs <;> simp_all

private theorem hdl_polyMA_add {P Q : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hQ : PolyMA Q) :
    PolyMA (P + Q) := fun v ↦ (degreeOf_add_le v _ _).trans (max_le (hP v) (hQ v))

private theorem hdl_polyMA_sub {P Q : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hQ : PolyMA Q) :
    PolyMA (P - Q) := by
  rw [sub_eq_add_neg]
  refine hdl_polyMA_add hP fun v ↦ ?_
  rw [degreeOf_neg]
  exact hQ v

private theorem hdl_polyMA_u0MiwaPoly (a b : K) : PolyMA (u0MiwaPoly a b) :=
  hdl_polyMA_add (hdl_polyMA_sub (hdl_polyMA_add (hdl_polyMA_mon a (by decide))
    (hdl_polyMA_mon b (by decide))) (hdl_polyMA_mon b (by decide))) (hdl_polyMA_mon b (by decide))

private theorem hdl_polyMA_homFace (l : K) (i : Fin 9) : PolyMA (homFace l i) := by
  intro v
  fin_cases i <;>
  · refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
    · exact (degreeOf_mul_le v _ _).trans (by fin_cases v <;> simp [degreeOf_X])
    · exact (degreeOf_mul_le v _ _).trans
        ((Nat.add_le_add_right (degreeOf_C_mul_le _ v l) _).trans
          (by fin_cases v <;> simp [degreeOf_X]))

private theorem hdl_u0Family_miwa (r : K) (hr : r ≠ 0) : U0Family .miwa (u0MiwaPoly 1 r) :=
  ⟨0, 1, r, one_ne_zero, hr, (u0Transl_zero _).symm⟩

private theorem hdl_u0Family_edge (r : K) (hr : r ≠ 0) : U0Family .edge (u0EdgeQuad 1 r 0) :=
  ⟨1, 1, r, 0, one_ne_zero, one_ne_zero, hr, by rw [C_1, one_mul]⟩

/-- **Every representative polynomial is multi-affine.** Project-local. -/
theorem homDeclPoly_polyMA (a : HomDeclRep K) : PolyMA (homDeclPoly a) := by
  cases a with
  | miwa r => exact hdl_polyMA_u0MiwaPoly 1 r
  | edge r => exact polyMA_u0EdgeQuad 1 r 0
  | face l i => exact hdl_polyMA_homFace l i
  | cubic k r => exact polyMA_faceCub k r
  | affine p q r => exact polyMA_u0AffPoly 1 p q r 0

private theorem hdl_hom_mon (c : K) (i j : Fin 8) :
    (C c * X i * X j : MvPolynomial (Fin 8) K).IsHomogeneous 2 :=
  ((isHomogeneous_C _ c).mul (isHomogeneous_X _ i)).mul (isHomogeneous_X _ j)

private theorem hdl_hom_lin (a b : K) (i j : Fin 8) :
    (C a * X i + C b * X j : MvPolynomial (Fin 8) K).IsHomogeneous 1 :=
  ((isHomogeneous_C _ a).mul (isHomogeneous_X _ i)).add
    ((isHomogeneous_C _ b).mul (isHomogeneous_X _ j))

private theorem hdl_hom_quad (a : HomDeclRep K)
    (hq : a.kind = .miwa ∨ a.kind = .edge ∨ a.kind = .face) :
    (homDeclPoly a).IsHomogeneous 2 := by
  cases a with
  | miwa r =>
    exact (((hdl_hom_mon 1 0 7).add (hdl_hom_mon r 1 6)).sub (hdl_hom_mon r 2 5)).add
      (hdl_hom_mon r 3 4)
  | edge r =>
    show (u0EdgeQuad 1 r 0).IsHomogeneous 2
    simp only [u0EdgeQuad, C_0, add_zero]
    exact ((hdl_hom_lin 1 r 0 2).mul (hdl_hom_lin r 1 7 5)).sub
      ((hdl_hom_lin 1 r 1 4).mul (hdl_hom_lin 1 r 3 6))
  | face l i =>
    have hX : ∀ u v : Fin 8, (X u * X v : MvPolynomial (Fin 8) K).IsHomogeneous 2 :=
      fun u v ↦ (isHomogeneous_X _ u).mul (isHomogeneous_X _ v)
    show (homFace l i).IsHomogeneous 2
    fin_cases i <;> exact (hX _ _).add (hdl_hom_mon l _ _)
  | cubic k r => rcases hq with h | h | h <;> cases h
  | affine p q r => rcases hq with h | h | h <;> cases h

/-- **The listed quadrics and face cubics are in scope** (`K` algebraically closed of
characteristic zero): a valid Miwa, edge or face representative is homogeneous of degree `2`,
irreducible and GA; a valid cubic representative is homogeneous of degree `3`, irreducible, GA and
misses a slot. Nothing is claimed for the affine representative. Project-local. -/
theorem homDeclPoly_scope [IsAlgClosed K] [CharZero K] {a : HomDeclRep K} (ha : a.Valid) :
    ((a.kind = .miwa ∨ a.kind = .edge ∨ a.kind = .face) →
        (homDeclPoly a).IsHomogeneous 2 ∧ Irreducible (homDeclPoly a) ∧
          GenericAgree (evalP (homDeclPoly a))) ∧
      (a.kind = .cubic → (homDeclPoly a).IsHomogeneous 3 ∧ Irreducible (homDeclPoly a) ∧
        GenericAgree (evalP (homDeclPoly a)) ∧ (homDeclPoly a).vars ≠ Finset.univ) := by
  refine ⟨fun hq ↦ ?_, fun hc ↦ ?_⟩
  · have hh := hdl_hom_quad a hq
    refine ⟨hh, (irreducible_genericAgree_iff_homQuadNF (homDeclPoly_polyMA a) hh).2 ?_⟩
    refine ⟨1, one_ne_zero, ?_⟩
    cases a with
    | miwa r => exact Or.inl ⟨1, r, one_ne_zero, ha, by rw [C_1, one_mul]; rfl⟩
    | edge r => exact Or.inr (Or.inl ⟨1, r, one_ne_zero, ha, by rw [C_1, one_mul]; rfl⟩)
    | face l i => exact Or.inr (Or.inr ⟨l, ha, i, by rw [C_1, one_mul]; rfl⟩)
    | cubic k r => rcases hq with h | h | h <;> cases h
    | affine p q r => rcases hq with h | h | h <;> cases h
  · cases a with
    | cubic k r =>
      have hh := isHomogeneous_faceCub k r
      exact ⟨hh, (irreducible_genericAgree_iff_homCubNF (polyMA_faceCub k r) hh).2
        ⟨k, r, ha.1, ha.2, rfl⟩⟩
    | _ => cases hc

end Scope

/-! ## Project-local Mathlib supplement — the affine representative -/

section Aff

/-- `A s p q r 0` as a linear form. -/
private theorem hdl_aff_eq (s p q r : K) :
    u0AffPoly s p q r 0 =
      linPoly ![s, s * p, s * q, s * r, s * (p * q), s * (p * r), s * (q * r), s * (p * q * r)] := by
  simp only [u0AffPoly, linPoly, Fin.sum_univ_eight, C_0, add_zero, map_mul]
  simp
  ring

/-- **The affine representative is in the affine family** (`p, q, r ≠ 0`): `A_{1,p,q,r,0}` has
total degree `≤ 1` and nonzero rank-one linear coefficients. Project-local. -/
theorem u0Family_affine_u0AffPoly {p q r : K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    U0Family .affine (u0AffPoly 1 p q r 0) := by
  rw [hdl_aff_eq]
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, totalDegree_X]
  · simp only [RankOne, coeff_linPoly]
    refine ⟨by simp; ring, by simp; ring, by simp; ring, by simp; ring⟩
  · rw [coeff_linPoly]
    fin_cases i <;> simp [hp, hq, hr]

/-- **A nonzero rank-one linear form is an affine representative**: if all `b i ≠ 0` and
`RankOne b`, then `linPoly b = A_{b₀, b₁/b₀, b₂/b₀, b₃/b₀, 0}`. Project-local. -/
theorem linPoly_eq_u0AffPoly {b : Fin 8 → K} (hb : ∀ i, b i ≠ 0) (h1 : RankOne b) :
    linPoly b = u0AffPoly (b 0) (b 1 / b 0) (b 2 / b 0) (b 3 / b 0) 0 := by
  obtain ⟨r1, r2, r3, r4⟩ := h1
  have e4 : b 0 * b 4 = b 1 * b 2 := mul_right_cancel₀ (mul_ne_zero (hb 6) (hb 7))
    (by linear_combination (b 4 * b 6) * r4 - (b 1 * b 6) * r2)
  have e5 : b 0 * b 5 = b 1 * b 3 := mul_right_cancel₀ (mul_ne_zero (hb 6) (hb 7))
    (by linear_combination (b 5 * b 6) * r4 - (b 1 * b 6) * r3)
  have e7 : b 0 ^ 2 * b 7 = b 1 * b 2 * b 3 := mul_right_cancel₀ (hb 1)
    (by linear_combination b 0 ^ 2 * r1 + (b 0 * b 5) * e4 + (b 1 * b 2) * e5)
  have e6 : b 0 * b 6 = b 2 * b 3 := mul_right_cancel₀ (hb 1)
    (by linear_combination e7 - b 0 * r4)
  have h0 := hb 0
  rw [hdl_aff_eq]
  congr 1
  funext i
  fin_cases i <;> simp <;> field_simp
  · linear_combination e4
  · linear_combination e5
  · linear_combination e6
  · linear_combination e7

end Aff

/-! ## Project-local Mathlib supplement — representatives modulo the declared relation -/

section RepIff

/-- **A valid representative has the Möbius class of its kind.** Project-local; about
`MobEquiv`, not the declared relation. -/
theorem mobEquiv_homDeclPoly_kind {a : HomDeclRep K} (ha : a.Valid) :
    MobEquiv (homDeclPoly a) (homMobRep a.kind) := by
  cases a with
  | miwa r => exact mobEquiv_u0Rep_of_u0Family (hdl_u0Family_miwa r ha)
  | edge r => exact mobEquiv_u0Rep_of_u0Family (hdl_u0Family_edge r ha)
  | face l i =>
    have h := mobEquiv_C_mul_homFace_one (one_ne_zero (α := K)) ha i
    rwa [C_1, one_mul] at h
  | cubic k r => exact mobEquiv_of_homCubNF ⟨k, r, ha.1, ha.2, rfl⟩
  | affine p q r =>
    exact mobEquiv_u0Rep_of_u0Family (u0Family_affine_u0AffPoly ha.1 ha.2.1 ha.2.2)

/-- **Representatives modulo the declared relation** (characteristic zero): two valid
representatives are declared-equivalent iff `HomDeclRel`. Project-local; the listed kinds only,
not the full-support cubic, O2 or BHCC. -/
theorem u0DeclEquiv_homDeclPoly_iff [CharZero K] {a b : HomDeclRep K} (ha : a.Valid)
    (hb : b.Valid) :
    U0DeclEquiv (evalP (homDeclPoly a)) (evalP (homDeclPoly b)) ↔ HomDeclRel a b := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  by_cases hk : a.kind = b.kind
  · cases a <;> cases b <;> cases hk
    · exact (u0DeclEquiv_miwa_normal_iff h2 _ _).trans eq_comm
    · exact u0DeclEquiv_edge_normal_iff h2 ha hb
    · rename_i l i l' j
      have h := u0DeclEquiv_homFace_iff (κ := (1 : K)) (κ' := 1) (l := l) one_ne_zero
        one_ne_zero hb i j
      rw [C_1, one_mul, one_mul] at h
      exact h
    · exact u0DeclEquiv_faceCub_iff ha.1 hb.1
    · exact u0DeclEquiv_u0AffPoly_iff one_ne_zero ha.1 ha.2.1 ha.2.2 one_ne_zero hb.1 hb.2.1
        hb.2.2 (Or.inl rfl) (Or.inl rfl)
  · refine ⟨fun h ↦ (hk ?_).elim, fun h ↦ (hk (hdl_kind_eq_of_rel h)).elim⟩
    have hm := mobEquiv_of_u0DeclEquiv (homDeclPoly_polyMA a) (homDeclPoly_polyMA b) h
    exact (mobEquiv_homMobRep_iff _ _).1 (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (mobEquiv_homDeclPoly_kind ha))
      (Relation.EqvGen.trans _ _ _ hm (mobEquiv_homDeclPoly_kind hb)))

end RepIff

/-! ## Project-local Mathlib supplement — inversion is a declared step -/

section Inversion

/-- **Inversion transport** (infinite `K`): for `R` multi-affine, irreducible, of full support
with `GenericAgree`, `R` and its full reciprocal are declared-equivalent (one witnessed Möbius
step `x ↦ 1/x`). Project-local; not a classification. -/
theorem u0DeclEquiv_faceRecip_univ [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hirr : Irreducible R) (hv : R.vars = Finset.univ) (hG : GenericAgree (evalP R)) :
    U0DeclEquiv (evalP R) (evalP (faceRecip Finset.univ R)) := by
  obtain ⟨v, hreg, hnz⟩ := exists_nonzero_regular_of_genericAgree hR hirr hv hG
  have h := u0DeclStep_cubePull_const hR (g := ((0 : K), (1 : K), (1 : K), (0 : K)))
    (by simp [gdet]) ⟨v, hreg, fun x hx ↦ by simpa using hnz x hx⟩
  rw [cubePull_inversion_eq_faceRecip] at h
  exact Relation.EqvGen.rel _ _ h

end Inversion

/-! ## Project-local Mathlib supplement — existence and classification -/

section Exists

/-- A nonzero scalar multiple is declared-equivalent to the form. -/
private theorem hdl_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {κ : K} (hκ : κ ≠ 0) :
    U0DeclEquiv (evalP (C κ * P)) (evalP P) := by
  refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hP,
    multiAffine_evalP (fun v ↦ (degreeOf_C_mul_le _ _ _).trans (hP v)), Or.inl ⟨κ, hκ, ?_⟩⟩)
  funext f
  simp [evalP]

/-- The quadric case of `exists_homDeclRep`. -/
private theorem hdl_exists_quad [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hh : P.IsHomogeneous 2) (hirr : Irreducible P)
    (hG : GenericAgree (evalP P)) :
    ∃ a : HomDeclRep K, a.Valid ∧ U0DeclEquiv (evalP P) (evalP (homDeclPoly a)) := by
  obtain ⟨κ, hκ, ⟨a, b, ha, hb, rfl⟩ | ⟨a, b, ha, hb, rfl⟩ | ⟨l, hl, i, rfl⟩⟩ :=
    (irreducible_genericAgree_iff_homQuadNF hP hh).1 ⟨hirr, hG⟩
  · refine ⟨.miwa (b / a), div_ne_zero hb ha,
      Relation.EqvGen.trans _ _ _ (hdl_C_mul (hdl_polyMA_u0MiwaPoly a b) hκ) ?_⟩
    have h := u0DeclEquiv_miwa_normal ha b 0
    rwa [u0Transl_zero] at h
  · exact ⟨.edge (b / a), div_ne_zero hb ha,
      (u0DeclEquiv_edge_normal hκ ha hb 0).1 fun h ↦ h.2 rfl⟩
  · exact ⟨.face l i, hl, hdl_C_mul (hdl_polyMA_homFace l i) hκ⟩

/-- **Existence of a representative** (`K` algebraically closed of characteristic zero): an
irreducible multi-affine homogeneous GA form of degree `2`, of degree `3` missing a slot, or of
degree `6` or `7`, is declared-equivalent to a valid representative. Project-local; not the
full-support cubic, degrees `4, 5`, reducible forms, O2 or BHCC. -/
theorem exists_homDeclRep [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) {m : ℕ} (hh : P.IsHomogeneous m) (hirr : Irreducible P)
    (hG : GenericAgree (evalP P))
    (hm : m = 2 ∨ (m = 3 ∧ P.vars ≠ Finset.univ) ∨ m = 6 ∨ m = 7) :
    ∃ a : HomDeclRep K, a.Valid ∧ U0DeclEquiv (evalP P) (evalP (homDeclPoly a)) := by
  have : Infinite K := IsAlgClosed.instInfinite
  rcases hm with rfl | ⟨rfl, hv⟩ | rfl | rfl
  · exact hdl_exists_quad hP hh hirr hG
  · obtain ⟨k, r, hr, hrel, rfl⟩ :=
      (irreducible_genericAgree_iff_homCubNF hP hh).1 ⟨hirr, hG, hv⟩
    exact ⟨.cubic k r, ⟨hr, hrel⟩, Relation.EqvGen.refl _⟩
  · obtain ⟨R, hR, hRh, hRirr, hRv, hRG, rfl⟩ :=
      (irreducible_genericAgree_iff_recip hP hh (by norm_num)).1 ⟨hirr, hG⟩
    obtain ⟨a, ha, hRa⟩ := hdl_exists_quad hR hRh hRirr hRG
    exact ⟨a, ha, Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (u0DeclEquiv_faceRecip_univ hR hRirr hRv hRG)) hRa⟩
  · obtain ⟨R, hR, -, hRirr, hRv, hRG, hPR⟩ :=
      (irreducible_genericAgree_iff_recip hP hh (by norm_num)).1 ⟨hirr, hG⟩
    obtain ⟨b, hb, h1, hPb⟩ := (irreducible_genericAgree_septic_iff hP hh).1 ⟨hirr, hG⟩
    have hlin := linPoly_eq_u0AffPoly hb h1
    have hbMA : PolyMA (linPoly b) := by rw [hlin]; exact polyMA_u0AffPoly _ _ _ _ _
    have hRb : R = linPoly b := by
      rw [← faceRecip_faceRecip hR (subset_univ _), ← hPR, hPb,
        faceRecip_faceRecip hbMA (subset_univ _)]
    subst hRb
    have e1 : U0DeclEquiv (evalP (linPoly b)) (evalP P) := by
      rw [hPR]
      exact u0DeclEquiv_faceRecip_univ hR hRirr hRv hRG
    have e2 : U0DeclEquiv (evalP (linPoly b))
        (evalP (u0AffPoly 1 (b 1 / b 0) (b 2 / b 0) (b 3 / b 0) 0)) := by
      rw [hlin]
      exact (u0DeclEquiv_affine_normal (hb 0) (div_ne_zero (hb 1) (hb 0))
        (div_ne_zero (hb 2) (hb 0)) (div_ne_zero (hb 3) (hb 0)) 0).1 fun h ↦ h.2 rfl
    exact ⟨.affine (b 1 / b 0) (b 2 / b 0) (b 3 / b 0),
      ⟨div_ne_zero (hb 1) (hb 0), div_ne_zero (hb 2) (hb 0), div_ne_zero (hb 3) (hb 0)⟩,
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ e1) e2⟩

/-- **Classification of the declared homogeneous list** (`K` algebraically closed of
characteristic zero): a form in scope (degree `2`, degree `3` missing a slot, degree `6` or `7`;
irreducible, multi-affine, homogeneous, GA) is declared-equivalent to a valid representative `a`,
and to a valid `b` iff `HomDeclRel a b`. Project-local; not the full-support cubic, degrees
`4, 5`, reducible forms, O2 or BHCC. -/
theorem homogeneous_classification_declared [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {m : ℕ} (hh : P.IsHomogeneous m)
    (hirr : Irreducible P) (hG : GenericAgree (evalP P))
    (hm : m = 2 ∨ (m = 3 ∧ P.vars ≠ Finset.univ) ∨ m = 6 ∨ m = 7) :
    ∃ a : HomDeclRep K, a.Valid ∧ U0DeclEquiv (evalP P) (evalP (homDeclPoly a)) ∧
      ∀ b : HomDeclRep K, b.Valid →
        (U0DeclEquiv (evalP P) (evalP (homDeclPoly b)) ↔ HomDeclRel a b) := by
  obtain ⟨a, ha, hPa⟩ := exists_homDeclRep hP hh hirr hG hm
  refine ⟨a, ha, hPa, fun b hb ↦ ?_⟩
  rw [← u0DeclEquiv_homDeclPoly_iff ha hb]
  exact ⟨fun h ↦ Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hPa) h,
    fun h ↦ Relation.EqvGen.trans _ _ _ hPa h⟩

end Exists

end

end IntegrableSystems.CubeType
