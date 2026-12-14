module

public import IntegrableSystems.Classification.O2Direct.FourCubeRat
public import IntegrableSystems.Classification.O2Direct.MobiusOneForm
public import IntegrableSystems.Classification.CubeTypeU0DeclModuli

/-!
# Phase 2 Foundation: Degree-`≤ 2` Möbius Orbits and 2-Variable Multiaffine Pencils

Purely direct algebraic building blocks for Phase 2 of the O2 Direct-Proof Programme:

* `irrClass_of_totalDegree_le_two`: every irreducible full-support multi-affine GA polynomial of
  total degree `≤ 2` lies in `IrrClass` (covering Miwa `M_{1,r}`, generic edge `E_{1,r,0}`,
  exceptional edge `E_{1,-1,1}`, translatable affine `A_{1,p,q,r,0}`, and essential affine
  `A_{1,p,q,r,1}`).
* `irrClass_of_mobius_totalDegree_le_two`: every common Möbius image of a degree-`≤ 2` rule lies
  in `IrrClass`.
* `u0DeclEquiv_rename_gen_two`, `genericAgree_rename_gen_two`, `irrClass_iff_rename_gen_two`:
  invariance under `ρ = Symmetry.gen 2`.
* `pair_pencil_dichotomy`: over an algebraically closed field, any non-degenerate 2-variable
  multiaffine pencil `(A(x,y), B(x,y))` is transformed by ONE common Möbius map `β` on `(x, y)`
  together with an invertible `GL₂` linear combination of `(A, B)` into either:
  - **Hyperbolic (Case H):** `A' = y * (a x + b)`, `B' = c x + d` (`a d - b c ≠ 0`), or
  - **Parabolic (Case P):** `A' = y * (c x + d) + (a x + b)`, `B' = c x + d` (`a d - b c ≠ 0`).

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase2

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open O2MainConditional O2SepIrr O2Thm5Statement O2ListLevelTwist O2ListEdgeQuad

noncomputable section

variable {K : Type*} [Field K]

/-! ## Degree-`≤ 2` direct classification and common Möbius orbits -/

/-- **Direct degree-`≤ 2` classification**: every irreducible full-support multi-affine GA
polynomial of total degree `≤ 2` lies in `IrrClass` (no jet tower). -/
theorem irrClass_of_totalDegree_le_two [Infinite K] (h2 : (2 : K) ≠ 0)
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hd : P.totalDegree ≤ 2)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P)) :
    IrrClass P := by
  obtain ⟨i, hi, -⟩ := u0Quad_declAlt h2 hirr hMA hd hvars hGA
  fin_cases i
  · obtain ⟨r, hr, hEq⟩ := hi
    exact ⟨.hom (.miwa r), ⟨hr, Or.inl rfl⟩, hEq⟩
  · exact ⟨.excEdge, trivial, hi⟩
  · obtain ⟨r, hr, hEq⟩ := hi
    exact ⟨.hom (.edge r), ⟨hr, Or.inr (Or.inl rfl)⟩, hEq⟩
  · obtain ⟨p, q, r, hp, hq, hr, hEq⟩ := hi
    exact ⟨.hom (.affine p q r), ⟨⟨hp, hq, hr⟩, Or.inr (Or.inr rfl)⟩, hEq⟩
  · obtain ⟨p, q, r, hp, hq, hr, hsum, hEq⟩ := hi
    exact ⟨.ess p q r, ⟨hp, hq, hr, hsum⟩, hEq⟩

/-- **Common Möbius degree-`≤ 2` orbit**: if an invertible common Möbius image of `P` has total
degree `≤ 2`, then `P` lies in `IrrClass`. -/
theorem irrClass_of_mobius_totalDegree_le_two [Infinite K] (h2 : (2 : K) ≠ 0)
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {g : K × K × K × K} (hg : gdet g ≠ 0)
    (hd : (cubePull P (fun _ ↦ g)).totalDegree ≤ 2) :
    IrrClass P := by
  have hirr' : Irreducible (cubePull P (fun _ ↦ g)) :=
    irreducible_cubePull_of_det_ne_zero hirr hMA hvars (fun _ ↦ hg)
  have hMA' : PolyMA (cubePull P (fun _ ↦ g)) := polyMA_cubePull P _
  have hvars' : (cubePull P (fun _ ↦ g)).vars = Finset.univ :=
    vars_cubePull_of_det_ne_zero hirr hMA hvars (fun _ ↦ hg)
  have hGA' : GenericAgree (evalP (cubePull P (fun _ ↦ g))) :=
    genericAgree_cubePull_const_of_irrFull hirr hMA hvars hGA hg
  exact (irrClass_iff_cubePull_const_of_irrFull hirr hMA hvars hGA hg).mp
    (irrClass_of_totalDegree_le_two h2 hirr' hMA' hd hvars' hGA')

/-! ## Invariance under `ρ = Symmetry.gen 2` -/

theorem polyMA_rename_gen_two {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) :
    PolyMA (rename (Symmetry.gen 2) P) := fun v ↦ by
  obtain ⟨w, rfl⟩ := (Symmetry.gen 2).surjective v
  exact (affIn_rename (Symmetry.gen 2).injective (affIn_of_polyMA hMA w)).degreeOf_le_one

theorem irreducible_rename_gen_two {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) :
    Irreducible (rename (Symmetry.gen 2) P) :=
  (MulEquiv.irreducible_iff (renameEquiv K (Symmetry.gen 2)).toMulEquiv).mpr hirr

theorem vars_rename_gen_two {P : MvPolynomial (Fin 8) K} (hvars : P.vars = Finset.univ) :
    (rename (Symmetry.gen 2) P).vars = Finset.univ := by
  refine Finset.eq_univ_iff_forall.mpr fun v ↦ ?_
  obtain ⟨w, rfl⟩ := (Symmetry.gen 2).surjective v
  rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_rename_of_injective (Symmetry.gen 2).injective]
  exact mem_vars_iff_degreeOf_ne_zero.mp (by rw [hvars]; exact mem_univ w)

theorem u0DeclEquiv_rename_gen_two {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) :
    U0DeclEquiv (evalP P) (evalP (rename (Symmetry.gen 2) P)) := by
  refine Relation.EqvGen.rel _ _ ⟨multiAffine_evalP hMA, multiAffine_evalP (polyMA_rename_gen_two hMA),
    Or.inr (Or.inr (Or.inl ?_))⟩
  exact (evalP_rename_gen_two P).symm

theorem genericAgree_rename_gen_two [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) :
    GenericAgree (evalP (rename (Symmetry.gen 2) P)) ↔ GenericAgree (evalP P) :=
  (genericAgree_iff_of_u0DeclEquiv (u0DeclEquiv_rename_gen_two hMA)).symm

theorem irrClass_iff_rename_gen_two {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) :
    IrrClass (rename (Symmetry.gen 2) P) ↔ IrrClass P := by
  have heq := u0DeclEquiv_rename_gen_two hMA
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, Relation.EqvGen.trans _ _ _ heq h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ heq) h⟩

/-! ## 2-Variable Multiaffine Pencils: Common Möbius Dichotomy (Hyperbolic vs Parabolic) -/

/-- A 2-variable multiaffine polynomial `a₁₁ x y + a₁₀ x + a₀₁ y + a₀₀` encoded by its four
coefficients. -/
def ma2 (a11 a10 a01 a00 : K) : MvPolynomial (Fin 2) K :=
  C a11 * X 0 * X 1 + C a10 * X 0 + C a01 * X 1 + C a00

theorem eval_ma2 (a11 a10 a01 a00 : K) (z : Fin 2 → K) :
    MvPolynomial.eval z (ma2 a11 a10 a01 a00) =
      a11 * z 0 * z 1 + a10 * z 0 + a01 * z 1 + a00 := by
  simp [ma2]

/-- Every 2-variable polynomial of degree `≤ 1` in each variable is `ma2`. -/
theorem eq_ma2_of_deg_le_one {P : MvPolynomial (Fin 2) K}
    (h0 : P.degreeOf 0 ≤ 1) (h1 : P.degreeOf 1 ≤ 1) :
    ∃ a11 a10 a01 a00 : K, P = ma2 a11 a10 a01 a00 := by
  classical
  set P1 := pderiv 0 P
  set P0 := evalVarZero 0 P
  have hP : P = P1 * X 0 + P0 := eq_pderiv_mul_X_add_of_deg_le_one h0
  have hP1_0 : (0 : Fin 2) ∉ P1.vars := notMem_vars_pderiv_of_deg_le_one h0
  have hP0_0 : (0 : Fin 2) ∉ P0.vars := notMem_vars_evalVarZero 0 P
  have hP1_1 : P1.degreeOf 1 ≤ 1 := (degreeOf_pderiv_le_self 0 1 P).trans h1
  have hP0_1 : P0.degreeOf 1 ≤ 1 := by
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    rw [mem_support_iff, coeff_evalVarZero] at hm
    split_ifs at hm with h
    · exact (degreeOf_eq_sup 1 P ▸ Finset.le_sup (f := fun n : Fin 2 →₀ ℕ ↦ n 1)
        (mem_support_iff.mpr hm)).trans h1
    · exact absurd rfl hm
  have eq_const_of_no_vars : ∀ Q : MvPolynomial (Fin 2) K,
      (0 : Fin 2) ∉ Q.vars → (1 : Fin 2) ∉ Q.vars → Q = C (Q.coeff 0) := by
    intro Q hq0 hq1
    ext m
    rw [coeff_C]
    by_cases hm : m = 0
    · subst hm; simp
    · simp only [Ne.symm hm, ↓reduceIte]
      by_contra hnz
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hm
      have hvQ : v ∈ Q.vars := (mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hnz, hv⟩
      fin_cases v
      · exact hq0 hvQ
      · exact hq1 hvQ
  have hP1_exp := eq_pderiv_mul_X_add_of_deg_le_one hP1_1
  have hP0_exp := eq_pderiv_mul_X_add_of_deg_le_one hP0_1
  have h11 : pderiv 1 P1 = C ((pderiv 1 P1).coeff 0) :=
    eq_const_of_no_vars _ (fun h ↦ hP1_0 (vars_pderiv_subset 1 P1 h))
      (notMem_vars_pderiv_of_deg_le_one hP1_1)
  have h10 : evalVarZero 1 P1 = C ((evalVarZero 1 P1).coeff 0) :=
    eq_const_of_no_vars _ (fun h ↦ hP1_0 (by
      obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support 0).mp h
      rw [mem_support_iff, coeff_evalVarZero] at hm
      split_ifs at hm with h'
      · exact (mem_vars_iff_mem_support 0).mpr ⟨m, mem_support_iff.mpr hm, hmv⟩
      · exact absurd rfl hm)) (notMem_vars_evalVarZero 1 P1)
  have h01 : pderiv 1 P0 = C ((pderiv 1 P0).coeff 0) :=
    eq_const_of_no_vars _ (fun h ↦ hP0_0 (vars_pderiv_subset 1 P0 h))
      (notMem_vars_pderiv_of_deg_le_one hP0_1)
  have h00 : evalVarZero 1 P0 = C ((evalVarZero 1 P0).coeff 0) :=
    eq_const_of_no_vars _ (fun h ↦ hP0_0 (by
      obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support 0).mp h
      rw [mem_support_iff, coeff_evalVarZero] at hm
      split_ifs at hm with h'
      · exact (mem_vars_iff_mem_support 0).mpr ⟨m, mem_support_iff.mpr hm, hmv⟩
      · exact absurd rfl hm)) (notMem_vars_evalVarZero 1 P0)
  refine ⟨(pderiv 1 P1).coeff 0, (evalVarZero 1 P1).coeff 0,
    (pderiv 1 P0).coeff 0, (evalVarZero 1 P0).coeff 0, ?_⟩
  conv_lhs => rw [hP, hP1_exp, hP0_exp, h11, h10, h01, h00]
  rw [ma2]
  ring

/-- Common Möbius pullback of a 2-variable multiaffine polynomial by `g = (p, q, r, s)` on both
slots: `(r x + s)(r y + s) · P((p x + q)/(r x + s), (p y + q)/(r y + s))`. -/
def mobPull2 (g : K × K × K × K) (a11 a10 a01 a00 : K) : MvPolynomial (Fin 2) K :=
  let lx := C g.1 * X 0 + C g.2.1
  let dx := C g.2.2.1 * X 0 + C g.2.2.2
  let ly := C g.1 * X 1 + C g.2.1
  let dy := C g.2.2.1 * X 1 + C g.2.2.2
  C a11 * lx * ly + C a10 * lx * dy + C a01 * dx * ly + C a00 * dx * dy

theorem eval_mobPull2 (g : K × K × K × K) (a11 a10 a01 a00 : K) (z : Fin 2 → K) :
    MvPolynomial.eval z (mobPull2 g a11 a10 a01 a00) =
      a11 * (g.1 * z 0 + g.2.1) * (g.1 * z 1 + g.2.1) +
      a10 * (g.1 * z 0 + g.2.1) * (g.2.2.1 * z 1 + g.2.2.2) +
      a01 * (g.2.2.1 * z 0 + g.2.2.2) * (g.1 * z 1 + g.2.1) +
      a00 * (g.2.2.1 * z 0 + g.2.2.2) * (g.2.2.1 * z 1 + g.2.2.2) := by
  simp [mobPull2]

/-- The `x`-Wronskian coefficients `(w2, w1, w0)` of `(A, B)`:
`∂_x A · B − A · ∂_x B = w2 y² + w1 y + w0`. -/
def wronskX (a11 a10 a01 a00 b11 b10 b01 b00 : K) : K × K × K :=
  (a11 * b01 - a01 * b11,
   a11 * b00 + a10 * b01 - a01 * b10 - a00 * b11,
   a10 * b00 - a00 * b10)

/-- The `y`-Wronskian coefficients `(w2, w1, w0)` of `(A, B)`:
`∂_y A · B − A · ∂_y B = w2 x² + w1 x + w0`. -/
def wronskY (a11 a10 a01 a00 b11 b10 b01 b00 : K) : K × K × K :=
  (a11 * b10 - a10 * b11,
   a11 * b00 + a01 * b10 - a10 * b01 - a00 * b11,
   a01 * b00 - a00 * b01)

/-- **Fundamental 2-variable multiaffine pencil dichotomy** (algebraically closed field, `2 ≠ 0`):
Let `A = ma2 a11 a10 a01 a00`, `B = ma2 b11 b10 b01 b00` be a 2-variable multiaffine pencil whose
`x`-Wronskian and `y`-Wronskian are both nonzero (so `A/B` depends genuinely on both `x` and `y`).
Then there exist a common Möbius map `β` (`gdet β ≠ 0`) and an invertible `GL₂` basis change
`h = (h11, h12, h21, h22)` (`gdet h ≠ 0`) on `(A, B)` such that `A' = h11 · mobPull2 β A + h12 · mobPull2 β B`
and `B' = h21 · mobPull2 β A + h22 · mobPull2 β B` satisfy either:
* **Hyperbolic (Case H):** `A' = X 1 * (C α * X 0 + C γ)` and `B' = C δ * X 0 + C ε` with
  `α * ε - γ * δ ≠ 0`; or
* **Parabolic (Case P):** `A' = X 1 * (C δ * X 0 + C ε) + (C α * X 0 + C γ)` and
  `B' = C δ * X 0 + C ε` with `α * ε - γ * δ ≠ 0`. -/
theorem pair_pencil_dichotomy [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    (a11 a10 a01 a00 b11 b10 b01 b00 : K)
    (hWx : wronskX a11 a10 a01 a00 b11 b10 b01 b00 ≠ (0, 0, 0))
    (hWy : wronskY a11 a10 a01 a00 b11 b10 b01 b00 ≠ (0, 0, 0)) :
    ∃ β h : K × K × K × K, gdet β ≠ 0 ∧ gdet h ≠ 0 ∧
      ∃ α γ δ ε : K, α * ε - γ * δ ≠ 0 ∧
        let A' := C h.1 * mobPull2 β a11 a10 a01 a00 + C h.2.1 * mobPull2 β b11 b10 b01 b00
        let B' := C h.2.2.1 * mobPull2 β a11 a10 a01 a00 + C h.2.2.2 * mobPull2 β b11 b10 b01 b00
        (A' = X 1 * (C α * X 0 + C γ) ∧ B' = C δ * X 0 + C ε) ∨
        (A' = X 1 * (C δ * X 0 + C ε) + (C α * X 0 + C γ) ∧ B' = C δ * X 0 + C ε) := by
  -- Step 1: Normalize the quadratic form `W_x(y) = w2 y² + w1 y + w0` via `β ∈ GL₂(K)`.
  set w2 := a11 * b01 - a01 * b11
  set w1 := a11 * b00 + a10 * b01 - a01 * b10 - a00 * b11
  set w0 := a10 * b00 - a00 * b10
  have hw_ne : w2 ≠ 0 ∨ w1 ≠ 0 ∨ w0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hWx (by simp [wronskX, w2, w1, w0, h.1, h.2.1, h.2.2])
  -- Helper: given `β = (p, q, r, s)` with `gdet β ≠ 0`, compute the transformed coefficients
  -- of `mobPull2 β a` and `mobPull2 β b`.
  let coeffOf (g : K × K × K × K) (c11 c10 c01 c00 : K) : K × K × K × K :=
    let p := g.1; let q := g.2.1; let r := g.2.2.1; let s := g.2.2.2
    (c11 * p * p + (c10 + c01) * p * r + c00 * r * r,
     c11 * p * q + c10 * p * s + c01 * q * r + c00 * r * s,
     c11 * p * q + c10 * q * r + c01 * p * s + c00 * r * s,
     c11 * q * q + (c10 + c01) * q * s + c00 * s * s)
  have hmob_eq : ∀ (g : K × K × K × K) (c11 c10 c01 c00 : K),
      mobPull2 g c11 c10 c01 c00 =
        let t := coeffOf g c11 c10 c01 c00
        ma2 t.1 t.2.1 t.2.2.1 t.2.2.2 := by
    intro ⟨p, q, r, s⟩ c11 c10 c01 c00
    simp only [mobPull2, coeffOf, ma2, map_add, map_mul]
    ring
  -- Check Wronskian transformation under `β`:
  -- `W_x'(y) = gdet β * (w2 (p y + q)² + w1 (p y + q)(r y + s) + w0 (r y + s)²)`
  have hWx_pull : ∀ (g : K × K × K × K),
      let A := coeffOf g a11 a10 a01 a00
      let B := coeffOf g b11 b10 b01 b00
      let p := g.1; let q := g.2.1; let r := g.2.2.1; let s := g.2.2.2
      (A.1 * B.2.2.1 - A.2.2.1 * B.1 = gdet g * (w2 * p ^ 2 + w1 * p * r + w0 * r ^ 2)) ∧
      (A.1 * B.2.2.2 + A.2.1 * B.2.2.1 - A.2.2.1 * B.2.1 - A.2.2.2 * B.1 =
        gdet g * (2 * w2 * p * q + w1 * (p * s + q * r) + 2 * w0 * r * s)) ∧
      (A.2.1 * B.2.2.2 - A.2.2.2 * B.2.1 = gdet g * (w2 * q ^ 2 + w1 * q * s + w0 * s ^ 2)) := by
    intro ⟨p, q, r, s⟩
    simp only [coeffOf, gdet, w2, w1, w0]
    exact ⟨by ring, by ring, by ring⟩
  -- Also `W_y'` cannot vanish if `gdet g ≠ 0` and `W_y ≠ 0`:
  have hWy_pull_ne : ∀ (g : K × K × K × K), gdet g ≠ 0 →
      let A := coeffOf g a11 a10 a01 a00
      let B := coeffOf g b11 b10 b01 b00
      wronskY A.1 A.2.1 A.2.2.1 A.2.2.2 B.1 B.2.1 B.2.2.1 B.2.2.2 ≠ (0, 0, 0) := by
    intro ⟨p, q, r, s⟩ hg
    dsimp only [coeffOf, wronskY]
    intro h0
    rw [Prod.mk.injEq, Prod.mk.injEq] at h0
    set u2 := a11 * b10 - a10 * b11
    set u1 := a11 * b00 + a01 * b10 - a10 * b01 - a00 * b11
    set u0 := a01 * b00 - a00 * b01
    have hdet : p * s - q * r ≠ 0 := hg
    have e2 : (p * s - q * r) * (u2 * p ^ 2 + u1 * p * r + u0 * r ^ 2) = 0 := by
      have := h0.1; linear_combination this
    have e1 : (p * s - q * r) * (2 * u2 * p * q + u1 * (p * s + q * r) + 2 * u0 * r * s) = 0 := by
      have := h0.2.1; linear_combination this
    have e0 : (p * s - q * r) * (u2 * q ^ 2 + u1 * q * s + u0 * s ^ 2) = 0 := by
      have := h0.2.2; linear_combination this
    have f2 : u2 * p ^ 2 + u1 * p * r + u0 * r ^ 2 = 0 := (mul_eq_zero.mp e2).resolve_left hdet
    have f1 : 2 * u2 * p * q + u1 * (p * s + q * r) + 2 * u0 * r * s = 0 :=
      (mul_eq_zero.mp e1).resolve_left hdet
    have f0 : u2 * q ^ 2 + u1 * q * s + u0 * s ^ 2 = 0 := (mul_eq_zero.mp e0).resolve_left hdet
    have hu2 : (p * s - q * r) ^ 2 * u2 = 0 := by
      linear_combination s ^ 2 * f2 - r * s * f1 + r ^ 2 * f0
    have hu1 : (p * s - q * r) ^ 2 * u1 = 0 := by
      linear_combination -2 * q * s * f2 + (p * s + q * r) * f1 - 2 * p * r * f0
    have hu0 : (p * s - q * r) ^ 2 * u0 = 0 := by
      linear_combination q ^ 2 * f2 - p * q * f1 + p ^ 2 * f0
    have hd2 : (p * s - q * r) ^ 2 ≠ 0 := pow_ne_zero 2 hdet
    exact hWy (by
      simp only [wronskY, Prod.mk.injEq]
      exact ⟨(mul_eq_zero.mp hu2).resolve_left hd2,
        (mul_eq_zero.mp hu1).resolve_left hd2, (mul_eq_zero.mp hu0).resolve_left hd2⟩)
  -- Step 2: Case split on `disc := w1² - 4 w2 w0`.
  set disc := w1 ^ 2 - 4 * w2 * w0
  by_cases hdisc : disc ≠ 0
  · -- HYPERBOLIC CASE: `W_x` has two distinct roots in `ℙ¹`, send `∞` and `0` to them!
    obtain ⟨δ, hδ⟩ := IsAlgClosed.isSquare disc
    have hδ0 : δ ≠ 0 := fun h0 ↦ hdisc (by rw [hδ, h0, mul_zero])
    -- Choose `β = (p, q, r, s)` so that `w2 p² + w1 p r + w0 r² = 0` and `w2 q² + w1 q s + w0 s² = 0`
    -- and `p s - q r ≠ 0`.
    obtain ⟨β, hβ, htop0, hbot0⟩ : ∃ g : K × K × K × K, gdet g ≠ 0 ∧
        w2 * g.1 ^ 2 + w1 * g.1 * g.2.2.1 + w0 * g.2.2.1 ^ 2 = 0 ∧
        w2 * g.2.1 ^ 2 + w1 * g.2.1 * g.2.2.2 + w0 * g.2.2.2 ^ 2 = 0 := by
      by_cases hw2 : w2 = 0
      · -- `w1 ≠ 0` since `disc = w1² ≠ 0`
        have hw1 : w1 ≠ 0 := fun h0 ↦ hdisc (by simp [disc, hw2, h0])
        refine ⟨(1, -w0, 0, w1), by simp [gdet, hw1], by simp [hw2], ?_⟩
        rw [hw2]; ring
      · -- `w2 ≠ 0`: roots are `(-w1 ± δ) / (2 w2)`
        have h4 : (4 : K) ≠ 0 := by
          rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
        refine ⟨(-w1 + δ, -w1 - δ, 2 * w2, 2 * w2), ?_, ?_, ?_⟩
        · simp only [gdet]
          have : (-w1 + δ) * (2 * w2) - (-w1 - δ) * (2 * w2) = 4 * w2 * δ := by ring
          rw [this]
          exact mul_ne_zero (mul_ne_zero h4 hw2) hδ0
        · linear_combination -w2 * hδ
        · linear_combination -w2 * hδ
    set A := coeffOf β a11 a10 a01 a00
    set B := coeffOf β b11 b10 b01 b00
    have hW := hWx_pull β
    have htop : A.1 * B.2.2.1 - A.2.2.1 * B.1 = 0 := by rw [hW.1, htop0, mul_zero]
    have hbot : A.2.1 * B.2.2.2 - A.2.2.2 * B.2.1 = 0 := by rw [hW.2.2, hbot0, mul_zero]
    have hmid_ne : A.1 * B.2.2.2 + A.2.1 * B.2.2.1 - A.2.2.1 * B.2.1 - A.2.2.2 * B.1 ≠ 0 := by
      rw [hW.2.1]
      intro h0
      have hmid0 : 2 * w2 * β.1 * β.2.1 + w1 * (β.1 * β.2.2.2 + β.2.1 * β.2.2.1) +
          2 * w0 * β.2.2.1 * β.2.2.2 = 0 := (mul_eq_zero.mp h0).resolve_left hβ
      -- Discriminant identity: `(2 w2 p q + w1(ps+qr) + 2 w0 rs)² - 4(w2 p² + ...)(w2 q² + ...) = (ps-qr)² * disc`
      have hid : (β.1 * β.2.2.2 - β.2.1 * β.2.2.1) ^ 2 * disc =
          (2 * w2 * β.1 * β.2.1 + w1 * (β.1 * β.2.2.2 + β.2.1 * β.2.2.1) +
            2 * w0 * β.2.2.1 * β.2.2.2) ^ 2 -
          4 * (w2 * β.1 ^ 2 + w1 * β.1 * β.2.2.1 + w0 * β.2.2.1 ^ 2) *
            (w2 * β.2.1 ^ 2 + w1 * β.2.1 * β.2.2.2 + w0 * β.2.2.2 ^ 2) := by
        simp only [disc]; ring
      rw [hmid0, htop0, hbot0] at hid
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_self] at hid
      exact mul_ne_zero (pow_ne_zero 2 hβ) hdisc hid
    -- Find `(h11, h12) ≠ (0, 0)` killing `(A.2.1, A.2.2.2)` and `(B.2.1, B.2.2.2)` (the `y=0` row),
    -- and `(h21, h22) ≠ (0, 0)` killing `(A.1, A.2.2.1)` and `(B.1, B.2.2.1)` (the `y`-coeff row).
    obtain ⟨h11, h12, hh1_ne, hh1_10, hh1_00⟩ : ∃ u v : K, (u ≠ 0 ∨ v ≠ 0) ∧
        u * A.2.1 + v * B.2.1 = 0 ∧ u * A.2.2.2 + v * B.2.2.2 = 0 := by
      by_cases hA10 : A.2.1 ≠ 0
      · exact ⟨B.2.1, -A.2.1, Or.inr (neg_ne_zero.mpr hA10), by ring, by linear_combination -hbot⟩
      · push Not at hA10
        by_cases hA00 : A.2.2.2 ≠ 0
        · exact ⟨B.2.2.2, -A.2.2.2, Or.inr (neg_ne_zero.mpr hA00),
            by rw [hA10] at hbot ⊢; linear_combination hbot, by ring⟩
        · push Not at hA00
          exact ⟨1, 0, Or.inl one_ne_zero, by simp [hA10], by simp [hA00]⟩
    obtain ⟨h21, h22, hh2_ne, hh2_11, hh2_01⟩ : ∃ u v : K, (u ≠ 0 ∨ v ≠ 0) ∧
        u * A.1 + v * B.1 = 0 ∧ u * A.2.2.1 + v * B.2.2.1 = 0 := by
      by_cases hA11 : A.1 ≠ 0
      · exact ⟨B.1, -A.1, Or.inr (neg_ne_zero.mpr hA11), by ring, by linear_combination -htop⟩
      · push Not at hA11
        by_cases hA01 : A.2.2.1 ≠ 0
        · exact ⟨B.2.2.1, -A.2.2.1, Or.inr (neg_ne_zero.mpr hA01),
            by rw [hA11] at htop ⊢; linear_combination htop, by ring⟩
        · push Not at hA01
          exact ⟨1, 0, Or.inl one_ne_zero, by simp [hA11], by simp [hA01]⟩
    -- Now check `gdet (h11, h12, h21, h22) ≠ 0`!
    -- If `h11 * h22 - h12 * h21 = 0`, then `(h11, h12)` kills all 4 entries `(A, B)`, making `hmid = 0`!
    have hh_det : h11 * h22 - h12 * h21 ≠ 0 := by
      intro hd0
      have hk11 : h11 * A.1 + h12 * B.1 = 0 := by
        rcases hh2_ne with hu | hv
        · have : h21 * (h11 * A.1 + h12 * B.1) = 0 := by
            linear_combination h11 * hh2_11 - B.1 * hd0
          exact (mul_eq_zero.mp this).resolve_left hu
        · have : h22 * (h11 * A.1 + h12 * B.1) = 0 := by
            linear_combination h12 * hh2_11 + A.1 * hd0
          exact (mul_eq_zero.mp this).resolve_left hv
      have hk01 : h11 * A.2.2.1 + h12 * B.2.2.1 = 0 := by
        rcases hh2_ne with hu | hv
        · have : h21 * (h11 * A.2.2.1 + h12 * B.2.2.1) = 0 := by
            linear_combination h11 * hh2_01 - B.2.2.1 * hd0
          exact (mul_eq_zero.mp this).resolve_left hu
        · have : h22 * (h11 * A.2.2.1 + h12 * B.2.2.1) = 0 := by
            linear_combination h12 * hh2_01 + A.2.2.1 * hd0
          exact (mul_eq_zero.mp this).resolve_left hv
      rcases hh1_ne with hu | hv
      · apply hmid_ne
        have : h11 * (A.1 * B.2.2.2 + A.2.1 * B.2.2.1 - A.2.2.1 * B.2.1 - A.2.2.2 * B.1) = 0 := by
          linear_combination B.2.2.2 * hk11 + B.2.2.1 * hh1_10 - B.2.1 * hk01 - B.1 * hh1_00
        exact (mul_eq_zero.mp this).resolve_left hu
      · apply hmid_ne
        have : h12 * (A.1 * B.2.2.2 + A.2.1 * B.2.2.1 - A.2.2.1 * B.2.1 - A.2.2.2 * B.1) = 0 := by
          linear_combination -A.2.2.2 * hk11 - A.2.2.1 * hh1_10 + A.2.1 * hk01 + A.1 * hh1_00
        exact (mul_eq_zero.mp this).resolve_left hv
    set α := h11 * A.1 + h12 * B.1
    set γ := h11 * A.2.2.1 + h12 * B.2.2.1
    set δ := h21 * A.2.1 + h22 * B.2.1
    set ε := h21 * A.2.2.2 + h22 * B.2.2.2
    have hαε : α * ε - γ * δ ≠ 0 := by
      have hid2 : α * ε - γ * δ =
          (h11 * h22 - h12 * h21) *
            (A.1 * B.2.2.2 + A.2.1 * B.2.2.1 - A.2.2.1 * B.2.1 - A.2.2.2 * B.1) := by
        simp only [α, γ, δ, ε]
        linear_combination
          (h11 * A.2.2.2 + h12 * B.2.2.2) * hh2_11 -
          (h11 * A.2.1 + h12 * B.2.1) * hh2_01
      rw [hid2]
      exact mul_ne_zero hh_det hmid_ne
    refine ⟨β, (h11, h12, h21, h22), hβ, hh_det, α, γ, δ, ε, hαε, Or.inl ⟨?_, ?_⟩⟩
    · rw [hmob_eq, hmob_eq]
      simp only [ma2, α, γ]
      have h1 : (C h11 * (C A.2.1 * X 0) + C h12 * (C B.2.1 * X 0) : MvPolynomial (Fin 2) K) = 0 := by
        rw [← mul_assoc, ← mul_assoc, ← add_mul, ← C_mul, ← C_mul, ← C_add, hh1_10, map_zero,
          zero_mul]
      have h2' : (C h11 * C A.2.2.2 + C h12 * C B.2.2.2 : MvPolynomial (Fin 2) K) = 0 := by
        rw [← C_mul, ← C_mul, ← C_add, hh1_00, map_zero]
      simp only [map_add, map_mul]
      linear_combination h1 + h2'
    · rw [hmob_eq, hmob_eq]
      simp only [ma2, δ, ε]
      have h1 : (C h21 * (C A.1 * X 0 * X 1) + C h22 * (C B.1 * X 0 * X 1) : MvPolynomial (Fin 2) K) = 0 := by
        have : (C h21 * (C A.1 * X 0 * X 1) + C h22 * (C B.1 * X 0 * X 1) : MvPolynomial (Fin 2) K) =
            C (h21 * A.1 + h22 * B.1) * X 0 * X 1 := by simp only [map_add, map_mul]; ring
        rw [this, hh2_11, map_zero, zero_mul, zero_mul]
      have h2' : (C h21 * (C A.2.2.1 * X 1) + C h22 * (C B.2.2.1 * X 1) : MvPolynomial (Fin 2) K) = 0 := by
        have : (C h21 * (C A.2.2.1 * X 1) + C h22 * (C B.2.2.1 * X 1) : MvPolynomial (Fin 2) K) =
            C (h21 * A.2.2.1 + h22 * B.2.2.1) * X 1 := by simp only [map_add, map_mul]; ring
        rw [this, hh2_01, map_zero, zero_mul]
      simp only [map_add, map_mul]
      linear_combination h1 + h2'
  · -- PARABOLIC CASE: `disc = w1² - 4 w2 w0 = 0`, send `∞` to the double root of `W_x`!
    push Not at hdisc
    obtain ⟨β, hβ, htop0, hmid0⟩ : ∃ g : K × K × K × K, gdet g ≠ 0 ∧
        w2 * g.1 ^ 2 + w1 * g.1 * g.2.2.1 + w0 * g.2.2.1 ^ 2 = 0 ∧
        2 * w2 * g.1 * g.2.1 + w1 * (g.1 * g.2.2.2 + g.2.1 * g.2.2.1) +
          2 * w0 * g.2.2.1 * g.2.2.2 = 0 := by
      by_cases hw2 : w2 = 0
      · have hw1 : w1 = 0 := by
          have : w1 ^ 2 = 0 := by simpa [disc, hw2] using hdisc
          exact sq_eq_zero_iff.mp this
        refine ⟨(1, 0, 0, 1), by simp [gdet], by simp [hw2], by simp [hw2, hw1]⟩
      · refine ⟨(-w1, 1, 2 * w2, 0), by simp [gdet, hw2, h2], ?_, ?_⟩
        · linear_combination -w2 * hdisc
        · ring
    set A := coeffOf β a11 a10 a01 a00
    set B := coeffOf β b11 b10 b01 b00
    have hW := hWx_pull β
    have htop : A.1 * B.2.2.1 - A.2.2.1 * B.1 = 0 := by rw [hW.1, htop0, mul_zero]
    have hmid : A.1 * B.2.2.2 + A.2.1 * B.2.2.1 - A.2.2.1 * B.2.1 - A.2.2.2 * B.1 = 0 := by
      rw [hW.2.1, hmid0, mul_zero]
    have hbot_ne : A.2.1 * B.2.2.2 - A.2.2.2 * B.2.1 ≠ 0 := by
      rw [hW.2.2]
      intro h0
      have hbot0 : w2 * β.2.1 ^ 2 + w1 * β.2.1 * β.2.2.2 + w0 * β.2.2.2 ^ 2 = 0 :=
        (mul_eq_zero.mp h0).resolve_left hβ
      have hd2 : (β.1 * β.2.2.2 - β.2.1 * β.2.2.1) ^ 2 ≠ 0 := pow_ne_zero 2 hβ
      have hw2' : (β.1 * β.2.2.2 - β.2.1 * β.2.2.1) ^ 2 * w2 = 0 := by
        linear_combination β.2.2.2 ^ 2 * htop0 - β.2.2.1 * β.2.2.2 * hmid0 + β.2.2.1 ^ 2 * hbot0
      have hw1' : (β.1 * β.2.2.2 - β.2.1 * β.2.2.1) ^ 2 * w1 = 0 := by
        linear_combination -2 * β.2.1 * β.2.2.2 * htop0 +
          (β.1 * β.2.2.2 + β.2.1 * β.2.2.1) * hmid0 - 2 * β.1 * β.2.2.1 * hbot0
      have hw0' : (β.1 * β.2.2.2 - β.2.1 * β.2.2.1) ^ 2 * w0 = 0 := by
        linear_combination β.2.1 ^ 2 * htop0 - β.1 * β.2.1 * hmid0 + β.1 ^ 2 * hbot0
      exact hw_ne.elim
        (fun h ↦ h ((mul_eq_zero.mp hw2').resolve_left hd2))
        (fun h ↦ h.elim (fun h1 ↦ h1 ((mul_eq_zero.mp hw1').resolve_left hd2))
          (fun h0' ↦ h0' ((mul_eq_zero.mp hw0').resolve_left hd2)))
    -- Pick `(h21, h22) ≠ (0, 0)` killing the `y`-part `(A.1, A.2.2.1)` / `(B.1, B.2.2.1)`.
    obtain ⟨h21, h22, hh2_ne, hh2_11, hh2_01⟩ : ∃ u v : K, (u ≠ 0 ∨ v ≠ 0) ∧
        u * A.1 + v * B.1 = 0 ∧ u * A.2.2.1 + v * B.2.2.1 = 0 := by
      by_cases hA11 : A.1 ≠ 0
      · exact ⟨B.1, -A.1, Or.inr (neg_ne_zero.mpr hA11), by ring, by linear_combination -htop⟩
      · push Not at hA11
        by_cases hA01 : A.2.2.1 ≠ 0
        · exact ⟨B.2.2.1, -A.2.2.1, Or.inr (neg_ne_zero.mpr hA01),
            by rw [hA11] at htop ⊢; linear_combination htop, by ring⟩
        · push Not at hA01
          exact ⟨1, 0, Or.inl one_ne_zero, by simp [hA11], by simp [hA01]⟩
    -- Complete `(h21, h22)` to an invertible matrix `(u1, u2; h21, h22)` with `det = 1`!
    obtain ⟨u1, u2, hdet1⟩ : ∃ u1 u2 : K, u1 * h22 - u2 * h21 = 1 := by
      rcases hh2_ne with hu | hv
      · exact ⟨0, -h21⁻¹, by field_simp [hu]; ring⟩
      · exact ⟨h22⁻¹, 0, by field_simp [hv]; ring⟩
    -- Let `A₁ = u1 A + u2 B`, `B₁ = h21 A + h22 B`. Then `B₁ = δ x + ε` (no `y`),
    -- `A₁ = (p1 x + p0) y + (q1 x + q0)`.
    set p1 := u1 * A.1 + u2 * B.1
    set p0 := u1 * A.2.2.1 + u2 * B.2.2.1
    set q1 := u1 * A.2.1 + u2 * B.2.1
    set q0 := u1 * A.2.2.2 + u2 * B.2.2.2
    set δ := h21 * A.2.1 + h22 * B.2.1
    set ε := h21 * A.2.2.2 + h22 * B.2.2.2
    have hmid1 : p1 * ε - p0 * δ = 0 := by
      have hid : p1 * ε - p0 * δ =
          (u1 * h22 - u2 * h21) *
            (A.1 * B.2.2.2 + A.2.1 * B.2.2.1 - A.2.2.1 * B.2.1 - A.2.2.2 * B.1) := by
        simp only [p1, p0, δ, ε]
        linear_combination
          (u1 * A.2.2.2 + u2 * B.2.2.2) * hh2_11 -
          (u1 * A.2.1 + u2 * B.2.1) * hh2_01
      rw [hid, hmid, mul_zero]
    have hbot1 : q1 * ε - q0 * δ ≠ 0 := by
      have hid : q1 * ε - q0 * δ = (u1 * h22 - u2 * h21) * (A.2.1 * B.2.2.2 - A.2.2.2 * B.2.1) := by
        simp only [q1, q0, δ, ε]; ring
      rw [hid, hdet1, one_mul]
      exact hbot_ne
    have hδ_or_ε : δ ≠ 0 ∨ ε ≠ 0 := by
      by_contra h; push Not at h
      exact hbot1 (by simp [h.1, h.2])
    -- From `p1 * ε = p0 * δ`, `(p1, p0) = λ * (δ, ε)` for some `λ`!
    obtain ⟨lam, hp1, hp0⟩ : ∃ lam : K, p1 = lam * δ ∧ p0 = lam * ε := by
      rcases hδ_or_ε with hδ | hε
      · refine ⟨p1 / δ, by field_simp, ?_⟩
        field_simp; linear_combination -hmid1
      · refine ⟨p0 / ε, ?_, by field_simp⟩
        field_simp; linear_combination hmid1
    -- And `lam ≠ 0`, otherwise `p1 = p0 = 0`, which means BOTH `A` and `B` have zero `y`-part,
    -- contradicting `hWy_pull_ne β hβ`!
    have hlam_ne : lam ≠ 0 := by
      intro hlam0
      have hp1_0 : p1 = 0 := by rw [hp1, hlam0, zero_mul]
      have hp0_0 : p0 = 0 := by rw [hp0, hlam0, zero_mul]
      have hA11 : A.1 = 0 := by
        have : (u1 * h22 - u2 * h21) * A.1 = 0 := by linear_combination h22 * hp1_0 - u2 * hh2_11
        rwa [hdet1, one_mul] at this
      have hB11 : B.1 = 0 := by
        have : (u1 * h22 - u2 * h21) * B.1 = 0 := by linear_combination -h21 * hp1_0 + u1 * hh2_11
        rwa [hdet1, one_mul] at this
      have hA01 : A.2.2.1 = 0 := by
        have : (u1 * h22 - u2 * h21) * A.2.2.1 = 0 := by linear_combination h22 * hp0_0 - u2 * hh2_01
        rwa [hdet1, one_mul] at this
      have hB01 : B.2.2.1 = 0 := by
        have : (u1 * h22 - u2 * h21) * B.2.2.1 = 0 := by linear_combination -h21 * hp0_0 + u1 * hh2_01
        rwa [hdet1, one_mul] at this
      exact hWy_pull_ne β hβ (by simp [wronskY, A, B, hA11, hB11, hA01, hB01])
    -- Scale the first row by `lam⁻¹`!
    set h11 := lam⁻¹ * u1
    set h12 := lam⁻¹ * u2
    have hh_det : gdet (h11, h12, h21, h22) ≠ 0 := by
      simp only [gdet, h11, h12]
      have : lam⁻¹ * u1 * h22 - lam⁻¹ * u2 * h21 = lam⁻¹ * (u1 * h22 - u2 * h21) := by ring
      rw [this, hdet1, mul_one]
      exact inv_ne_zero hlam_ne
    set α := lam⁻¹ * q1
    set γ := lam⁻¹ * q0
    have hαε : α * ε - γ * δ ≠ 0 := by
      have : α * ε - γ * δ = lam⁻¹ * (q1 * ε - q0 * δ) := by simp only [α, γ]; ring
      rw [this]
      exact mul_ne_zero (inv_ne_zero hlam_ne) hbot1
    refine ⟨β, (h11, h12, h21, h22), hβ, hh_det, α, γ, δ, ε, hαε, Or.inr ⟨?_, ?_⟩⟩
    · rw [hmob_eq, hmob_eq]
      simp only [ma2, h11, h12, α, γ]
      have h1 : lam⁻¹ * u1 * A.1 + lam⁻¹ * u2 * B.1 = δ := by
        have : lam⁻¹ * u1 * A.1 + lam⁻¹ * u2 * B.1 = lam⁻¹ * p1 := by simp only [p1]; ring
        rw [this, hp1, inv_mul_cancel_left₀ hlam_ne]
      have h2' : lam⁻¹ * u1 * A.2.2.1 + lam⁻¹ * u2 * B.2.2.1 = ε := by
        have : lam⁻¹ * u1 * A.2.2.1 + lam⁻¹ * u2 * B.2.2.1 = lam⁻¹ * p0 := by simp only [p0]; ring
        rw [this, hp0, inv_mul_cancel_left₀ hlam_ne]
      have h3 : lam⁻¹ * u1 * A.2.1 + lam⁻¹ * u2 * B.2.1 = lam⁻¹ * q1 := by simp only [q1]; ring
      have h4 : lam⁻¹ * u1 * A.2.2.2 + lam⁻¹ * u2 * B.2.2.2 = lam⁻¹ * q0 := by simp only [q0]; ring
      have hc1 : (C (lam⁻¹ * u1) * C A.1 + C (lam⁻¹ * u2) * C B.1 : MvPolynomial (Fin 2) K) = C δ := by
        rw [← C_mul, ← C_mul, ← C_add, h1]
      have hc2 : (C (lam⁻¹ * u1) * C A.2.2.1 + C (lam⁻¹ * u2) * C B.2.2.1 : MvPolynomial (Fin 2) K) = C ε := by
        rw [← C_mul, ← C_mul, ← C_add, h2']
      have hc3 : (C (lam⁻¹ * u1) * C A.2.1 + C (lam⁻¹ * u2) * C B.2.1 : MvPolynomial (Fin 2) K) = C (lam⁻¹ * q1) := by
        rw [← C_mul, ← C_mul, ← C_add, h3]
      have hc4 : (C (lam⁻¹ * u1) * C A.2.2.2 + C (lam⁻¹ * u2) * C B.2.2.2 : MvPolynomial (Fin 2) K) = C (lam⁻¹ * q0) := by
        rw [← C_mul, ← C_mul, ← C_add, h4]
      linear_combination (X 0 * X 1) * hc1 + X 1 * hc2 + X 0 * hc3 + hc4
    · rw [hmob_eq, hmob_eq]
      simp only [ma2, δ, ε]
      have hc1 : (C h21 * C A.1 + C h22 * C B.1 : MvPolynomial (Fin 2) K) = 0 := by
        rw [← C_mul, ← C_mul, ← C_add, hh2_11, map_zero]
      have hc2 : (C h21 * C A.2.2.1 + C h22 * C B.2.2.1 : MvPolynomial (Fin 2) K) = 0 := by
        rw [← C_mul, ← C_mul, ← C_add, hh2_01, map_zero]
      simp only [map_add, map_mul]
      linear_combination (X 0 * X 1) * hc1 + X 1 * hc2

end

end IntegrableSystems.CubeType.O2DirectPhase2
