module

public import IntegrableSystems.Classification.CubeTypeHomogeneousDeclFace
public import IntegrableSystems.Classification.CubeTypeN2HomQuartRed
public import IntegrableSystems.Classification.CubeTypeU0DeclConverse

/-!
# Content can change the class of the core: a reducible quartic chain

Blueprint chapter `Classification_CubeTypeHomRedQuartic` (queue Q18).

Two reducible homogeneous quartics `redP = contA * homFace 1 1` and `redP' = contA' * homFace 1 2`
(contents on the slots `{0,2,3,6}`, cores the face pairings on `{1,4,5,7}`).

Scope: one explicit chain over a field of characteristic `0`. No list is claimed, no BHCC
statement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.HomRedQuartic

open Function Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — the two quartics -/

section Defs

/-- **The content of `redP`**: `X₀X₂ + X₆X₃ + 2 (X₀X₃ + X₆X₂)`. Project-local. -/
def contA : MvPolynomial (Fin 8) K := X 0 * X 2 + X 6 * X 3 + 2 * (X 0 * X 3 + X 6 * X 2)

/-- **The content of `redP'`**: `X₀X₃ + X₆X₂ + 2 (X₀X₂ + X₆X₃)`. Project-local. -/
def contA' : MvPolynomial (Fin 8) K := X 0 * X 3 + X 6 * X 2 + 2 * (X 0 * X 2 + X 6 * X 3)

/-- **The first quartic** `contA · homFace 1 1`. Project-local. -/
def redP : MvPolynomial (Fin 8) K := contA * homFace 1 1

/-- **The second quartic** `contA' · homFace 1 2`. Project-local. -/
def redP' : MvPolynomial (Fin 8) K := contA' * homFace 1 2

/-- **The common Möbius datum** `(1, 1, 1, -1)`, i.e. `x ↦ (x + 1) / (x - 1)`. Project-local. -/
def gam : K × K × K × K := (1, 1, 1, -1)

/-- **The slot datum `J`**: the identity on the even slots `0, 4, 5, 6`, reciprocity `(0,1,1,0)`
on the odd slots `1, 2, 3, 7`. Project-local. -/
def jMu : Fin 8 → K × K × K × K :=
  ![(1, 0, 0, 1), (0, 1, 1, 0), (0, 1, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 0, 0, 1),
    (1, 0, 0, 1), (0, 1, 1, 0)]

end Defs

/-! ## Project-local Mathlib supplement — cube pullbacks of `redP` -/

section Pull

/-- **The homogenized content**: `n₀n₂e₃e₆ + n₆n₃e₀e₂ + 2 (n₀n₃e₂e₆ + n₆n₂e₀e₃)`.
Project-local. -/
def homA {R : Type*} [CommRing R] (n e : Fin 8 → R) : R :=
  n 0 * n 2 * e 3 * e 6 + n 6 * n 3 * e 0 * e 2 + 2 * (n 0 * n 3 * e 2 * e 6 + n 6 * n 2 * e 0 * e 3)

/-- **The homogenized core**: `n₄n₇e₁e₅ + n₁n₅e₄e₇`. Project-local. -/
def homR {R : Type*} [CommRing R] (n e : Fin 8 → R) : R :=
  n 4 * n 7 * e 1 * e 5 + n 1 * n 5 * e 4 * e 7

/-- Cube pullbacks are additive. -/
private theorem hrq_cubePull_add (P Q : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K) :
    cubePull (P + Q) μ = cubePull P μ + cubePull Q μ := by
  simp [cubePull, add_mul, sum_add_distrib]

/-- **The cube pullback of a squarefree monomial** is the slotwise product. Project-local. -/
theorem cubePull_prod_X (S : Finset (Fin 8)) (μ : Fin 8 → K × K × K × K) :
    cubePull (∏ k ∈ S, X k) μ = ∏ k, (if k ∈ S then C (μ k).1 * X k + C (μ k).2.1
      else C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  unfold cubePull
  rw [Finset.sum_eq_single S]
  · rw [Multiaffine.prod_X_eq_monomial, coeff_monomial]
    simp only [↓reduceIte, C_1, one_mul]
    rw [← prod_mul_prod_compl S]
    congr 1
    · exact prod_congr rfl fun k hk ↦ by simp [hk]
    · exact prod_congr rfl fun k hk ↦ by simp [(mem_compl.mp hk)]
  · intro T _ hT
    have hne : Multiaffine.squarefreeExponent S ≠ Multiaffine.squarefreeExponent T :=
      fun h ↦ hT (Multiaffine.squarefreeExponent_injective h).symm
    rw [Multiaffine.prod_X_eq_monomial, coeff_monomial]
    simp only [hne, ↓reduceIte, C_0, zero_mul]
  · intro h
    exact absurd (mem_univ S) h

/-- The squarefree monomial pullback with the complement named. -/
private theorem cubePull_prod_X' (S T : Finset (Fin 8)) (hT : Sᶜ = T)
    (μ : Fin 8 → K × K × K × K) :
    cubePull (∏ k ∈ S, X k) μ = (∏ k ∈ S, (C (μ k).1 * X k + C (μ k).2.1)) *
      ∏ k ∈ T, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [cubePull_prod_X, ← hT, ← prod_mul_prod_compl S]
  congr 1
  · exact prod_congr rfl fun k hk ↦ by simp [hk]
  · exact prod_congr rfl fun k hk ↦ by simp [(mem_compl.mp hk)]

/-- `redP` as a sum of its eight squarefree monomials. -/
private theorem hrq_redP_eq :
    (redP : MvPolynomial (Fin 8) K) = ∏ k ∈ ({0, 2, 4, 7} : Finset (Fin 8)), X k +
      ∏ k ∈ ({0, 1, 2, 5} : Finset (Fin 8)), X k + ∏ k ∈ ({3, 4, 6, 7} : Finset (Fin 8)), X k +
      ∏ k ∈ ({1, 3, 5, 6} : Finset (Fin 8)), X k +
      C 2 * (∏ k ∈ ({0, 3, 4, 7} : Finset (Fin 8)), X k +
        ∏ k ∈ ({0, 1, 3, 5} : Finset (Fin 8)), X k +
        ∏ k ∈ ({2, 4, 6, 7} : Finset (Fin 8)), X k +
        ∏ k ∈ ({1, 2, 5, 6} : Finset (Fin 8)), X k) := by
  simp only [redP, contA, homFace, Matrix.cons_val_one, C_1, one_mul, map_ofNat]
  simp [Finset.prod_insert]
  ring

/-- **Every cube pullback of `redP` factors** as the homogenized content times the homogenized
core at the pulled-back affine forms. Project-local. -/
theorem cubePull_redP (μ : Fin 8 → K × K × K × K) :
    cubePull redP μ = homA (fun k ↦ C (μ k).1 * X k + C (μ k).2.1)
      (fun k ↦ C (μ k).2.2.1 * X k + C (μ k).2.2.2) *
      homR (fun k ↦ C (μ k).1 * X k + C (μ k).2.1)
      (fun k ↦ C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
  rw [hrq_redP_eq]
  simp only [hrq_cubePull_add, cubePull_C_mul]
  rw [cubePull_prod_X' {0, 2, 4, 7} {1, 3, 5, 6} (by decide),
    cubePull_prod_X' {0, 1, 2, 5} {3, 4, 6, 7} (by decide),
    cubePull_prod_X' {3, 4, 6, 7} {0, 1, 2, 5} (by decide),
    cubePull_prod_X' {1, 3, 5, 6} {0, 2, 4, 7} (by decide),
    cubePull_prod_X' {0, 3, 4, 7} {1, 2, 5, 6} (by decide),
    cubePull_prod_X' {0, 1, 3, 5} {2, 4, 6, 7} (by decide),
    cubePull_prod_X' {2, 4, 6, 7} {0, 1, 3, 5} (by decide),
    cubePull_prod_X' {1, 2, 5, 6} {0, 3, 4, 7} (by decide)]
  simp only [prod_insert, mem_insert, mem_singleton, prod_singleton, Fin.reduceEq, or_self,
    not_false_eq_true]
  simp only [homA, homR, map_ofNat]
  ring

end Pull

/-! ## Project-local Mathlib supplement — basic properties -/

section Basic

private theorem hrq_homFace_one : homFace (1 : K) 1 = X 4 * X 7 + X 1 * X 5 := by
  simp [homFace]

private theorem hrq_homFace_two : homFace (1 : K) 2 = X 5 * X 7 + X 1 * X 4 := by
  simp [homFace]

/-- **Full reciprocity fixes `redP`**: `cubePull redP (0,1,1,0) = redP`. Project-local. -/
theorem cubePull_redP_recip :
    cubePull (redP : MvPolynomial (Fin 8) K) (fun _ ↦ (0, 1, 1, 0)) = redP := by
  rw [cubePull_redP, redP, contA, hrq_homFace_one]
  simp only [homA, homR, C_0, C_1, zero_mul, zero_add, one_mul, add_zero]
  ring

/-- **The slot datum `J` sends `redP` to `redP'`**. Project-local. -/
theorem cubePull_redP_jMu : cubePull (redP : MvPolynomial (Fin 8) K) jMu = redP' := by
  rw [cubePull_redP, redP', contA', hrq_homFace_two]
  simp only [homA, homR, jMu, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, C_0,
    C_1, zero_mul, zero_add, one_mul, add_zero]
  ring

/-- **`redP` is multi-affine** (it is a cube pullback of itself). Project-local. -/
theorem polyMA_redP : PolyMA (redP : MvPolynomial (Fin 8) K) :=
  cubePull_redP_recip (K := K) ▸ polyMA_cubePull _ _

/-- **`redP'` is multi-affine** (it is a cube pullback of `redP`). Project-local. -/
theorem polyMA_redP' : PolyMA (redP' : MvPolynomial (Fin 8) K) :=
  cubePull_redP_jMu (K := K) ▸ polyMA_cubePull _ _

private theorem hrq_two_eq : (2 : MvPolynomial (Fin 8) K) = C 2 := (map_ofNat C 2).symm

/-- **The content `contA` is homogeneous of degree `2`**. Project-local. -/
theorem isHomogeneous_contA : (contA : MvPolynomial (Fin 8) K).IsHomogeneous 2 := by
  unfold contA
  rw [hrq_two_eq]
  exact (((isHomogeneous_X K 0).mul (isHomogeneous_X K 2)).add
    ((isHomogeneous_X K 6).mul (isHomogeneous_X K 3))).add ((isHomogeneous_C _ _).mul
      (((isHomogeneous_X K 0).mul (isHomogeneous_X K 3)).add
        ((isHomogeneous_X K 6).mul (isHomogeneous_X K 2))))

/-- **The content `contA'` is homogeneous of degree `2`**. Project-local. -/
theorem isHomogeneous_contA' : (contA' : MvPolynomial (Fin 8) K).IsHomogeneous 2 := by
  unfold contA'
  rw [hrq_two_eq]
  exact (((isHomogeneous_X K 0).mul (isHomogeneous_X K 3)).add
    ((isHomogeneous_X K 6).mul (isHomogeneous_X K 2))).add ((isHomogeneous_C _ _).mul
      (((isHomogeneous_X K 0).mul (isHomogeneous_X K 2)).add
        ((isHomogeneous_X K 6).mul (isHomogeneous_X K 3))))

private theorem hrq_isHomogeneous_homFace (j : Fin 9) :
    (homFace (1 : K) j).IsHomogeneous 2 := by
  fin_cases j <;>
  exact ((isHomogeneous_X K _).mul (isHomogeneous_X K _)).add
    (((isHomogeneous_C _ _).mul (isHomogeneous_X K _)).mul (isHomogeneous_X K _))

/-- **`redP` is homogeneous of degree `4`**. Project-local. -/
theorem isHomogeneous_redP : (redP : MvPolynomial (Fin 8) K).IsHomogeneous 4 :=
  isHomogeneous_contA.mul (hrq_isHomogeneous_homFace 1)

/-- **`redP'` is homogeneous of degree `4`**. Project-local. -/
theorem isHomogeneous_redP' : (redP' : MvPolynomial (Fin 8) K).IsHomogeneous 4 :=
  isHomogeneous_contA'.mul (hrq_isHomogeneous_homFace 2)

private theorem hrq_vars_add {P Q : MvPolynomial (Fin 8) K} {T : Finset (Fin 8)}
    (hP : P.vars ⊆ T) (hQ : Q.vars ⊆ T) : (P + Q).vars ⊆ T :=
  (vars_add_subset P Q).trans (union_subset hP hQ)

private theorem hrq_vars_mul {P Q : MvPolynomial (Fin 8) K} {T : Finset (Fin 8)}
    (hP : P.vars ⊆ T) (hQ : Q.vars ⊆ T) : (P * Q).vars ⊆ T :=
  (vars_mul P Q).trans (union_subset hP hQ)

private theorem hrq_vars_X {i : Fin 8} {T : Finset (Fin 8)} (h : i ∈ T) :
    (X i : MvPolynomial (Fin 8) K).vars ⊆ T := by
  rw [vars_X]; exact singleton_subset_iff.mpr h

/-- **The variables of `contA`** lie in the content slots `{0, 2, 3, 6}`. Project-local. -/
theorem vars_contA_subset : (contA : MvPolynomial (Fin 8) K).vars ⊆ {0, 2, 3, 6} := by
  unfold contA
  rw [hrq_two_eq]
  refine hrq_vars_add (hrq_vars_add (hrq_vars_mul (hrq_vars_X (by decide)) (hrq_vars_X (by decide)))
    (hrq_vars_mul (hrq_vars_X (by decide)) (hrq_vars_X (by decide))))
    (hrq_vars_mul (by rw [vars_C]; exact empty_subset _) (hrq_vars_add
      (hrq_vars_mul (hrq_vars_X (by decide)) (hrq_vars_X (by decide)))
      (hrq_vars_mul (hrq_vars_X (by decide)) (hrq_vars_X (by decide)))))

/-- **The variables of `contA'`** lie in the content slots `{0, 2, 3, 6}`. Project-local. -/
theorem vars_contA'_subset : (contA' : MvPolynomial (Fin 8) K).vars ⊆ {0, 2, 3, 6} := by
  unfold contA'
  rw [hrq_two_eq]
  refine hrq_vars_add (hrq_vars_add (hrq_vars_mul (hrq_vars_X (by decide)) (hrq_vars_X (by decide)))
    (hrq_vars_mul (hrq_vars_X (by decide)) (hrq_vars_X (by decide))))
    (hrq_vars_mul (by rw [vars_C]; exact empty_subset _) (hrq_vars_add
      (hrq_vars_mul (hrq_vars_X (by decide)) (hrq_vars_X (by decide)))
      (hrq_vars_mul (hrq_vars_X (by decide)) (hrq_vars_X (by decide)))))

/-- **Content and core are disjoint** for `redP`. Project-local. -/
theorem disjoint_contA_homFace :
    ∀ s ∈ (homFace (1 : K) 1).vars, s ∉ (contA : MvPolynomial (Fin 8) K).vars := by
  intro s hs hsA
  have h := vars_contA_subset hsA
  rw [vars_homFace one_ne_zero] at hs
  simp only [pairTrip, mem_insert, mem_singleton] at hs h
  rcases hs with rfl | rfl | rfl | rfl <;> revert h <;> decide

/-- **Content and core are disjoint** for `redP'`. Project-local. -/
theorem disjoint_contA'_homFace :
    ∀ s ∈ (homFace (1 : K) 2).vars, s ∉ (contA' : MvPolynomial (Fin 8) K).vars := by
  intro s hs hsA
  have h := vars_contA'_subset hsA
  rw [vars_homFace one_ne_zero] at hs
  simp only [pairTrip, mem_insert, mem_singleton] at hs h
  rcases hs with rfl | rfl | rfl | rfl <;> revert h <;> decide

end Basic

/-! ## Project-local Mathlib supplement — generic agreement and the cores -/

section GA

/-- **`redP` agrees generically** (`K` infinite): `contA` is not a multiple of the mirror pairing
`compPair 1 1 = X₂X₆ + X₀X₃`. Project-local. -/
theorem genericAgree_redP [Infinite K] : GenericAgree (evalP (redP : MvPolynomial (Fin 8) K)) := by
  have h := genericAgree_mul_C_mul_homFace_iff_compPair (K := K) (κ := 1) (l := 1) one_ne_zero
    one_ne_zero 1 isHomogeneous_contA disjoint_contA_homFace
    (by rw [C_1, one_mul]; exact polyMA_redP)
  rw [C_1, one_mul] at h
  refine h.mpr fun c hc ↦ ?_
  have := congrArg (MvPolynomial.eval (![1, 0, 1, 0, 0, 0, 0, 0] : Fin 8 → K)) hc
  norm_num [contA, compPair, compTrip, pairSlot] at this

/-- **`redP'` agrees generically** (`K` infinite): `contA'` is not a multiple of the mirror
pairing `compPair 1 2 = X₃X₆ + X₀X₂`. Project-local. -/
theorem genericAgree_redP' [Infinite K] :
    GenericAgree (evalP (redP' : MvPolynomial (Fin 8) K)) := by
  have h := genericAgree_mul_C_mul_homFace_iff_compPair (K := K) (κ := 1) (l := 1) one_ne_zero
    one_ne_zero 2 isHomogeneous_contA' disjoint_contA'_homFace
    (by rw [C_1, one_mul]; exact polyMA_redP')
  rw [C_1, one_mul] at h
  refine h.mpr fun c hc ↦ ?_
  have := congrArg (MvPolynomial.eval (![1, 0, 0, 1, 0, 0, 0, 0] : Fin 8 → K)) hc
  norm_num [contA', compPair, compTrip, pairSlot] at this

/-- **The cores are not declared-equivalent** (characteristic `0`): `rhoFace 1 = 8 ≠ 2`.
Project-local. -/
theorem not_u0DeclEquiv_cores [CharZero K] :
    ¬ U0DeclEquiv (evalP (homFace (1 : K) 1)) (evalP (homFace (1 : K) 2)) := by
  rw [u0DeclEquiv_homFace_same_iff one_ne_zero]
  decide

end GA

/-! ## Project-local Mathlib supplement — the slot-matrix identity -/

section Matrix

/-- **The pulled-back quartic** `H = cubePull redP γ`. Project-local. -/
def polyH : MvPolynomial (Fin 8) K := cubePull redP (fun _ ↦ gam)

/-- **Its checkerboard twist** `χH = cubePull H checkerMu`. Project-local. -/
def chiH : MvPolynomial (Fin 8) K := cubePull polyH checkerMu

/-- **(a) The slot matrices**: `γ diag(1,1) γ = 2·I` and `γ diag(-1,1) γ = -2·(0,1,1,0)`.
Project-local. -/
theorem gmul_gam_checker_gam :
    gmul (gmul (gam : K × K × K × K) (1, 0, 0, 1)) gam = (2, 0, 0, 2) ∧
      gmul (gmul (gam : K × K × K × K) (-1, 0, 0, 1)) gam = (0, -2, -2, 0) := by
  simp only [gmul, gam]
  constructor <;> ext <;> norm_num

/-- The scalars of the composed datum: `2` on even slots, `-2` on odd slots. -/
private def hrqScale : Fin 8 → K := ![2, -2, -2, -2, 2, 2, 2, -2]

private theorem hrq_chain_datum :
    (fun k ↦ gmul (gam : K × K × K × K) (gmul (checkerMu k) gam)) =
      fun k ↦ gmul (jMu k) (hrqScale k, 0, 0, hrqScale k) := by
  funext k
  fin_cases k <;>
  · simp only [gmul, gam, checkerMu, checkerboard, jMu, hrqScale]
    ext <;> norm_num

/-- **(c) The chain identity**: `cubePull (cubePull H checkerMu) γ = 256 · redP'`.
Project-local. -/
theorem cubePull_chain :
    cubePull (chiH : MvPolynomial (Fin 8) K) (fun _ ↦ gam) = C 256 * redP' := by
  rw [chiH, polyH, cubePull_cubePull (polyMA_cubePull _ _), cubePull_cubePull polyMA_redP,
    hrq_chain_datum, ← cubePull_cubePull polyMA_redP jMu (fun k ↦ (hrqScale k, 0, 0, hrqScale k)),
    cubePull_scalar_all (polyMA_cubePull _ _), cubePull_redP_jMu]
  congr 2
  simp only [Fin.prod_univ_eight, hrqScale]
  norm_num

end Matrix

/-! ## Project-local Mathlib supplement — `H` is even -/

section Even

/-- **`H` is even**: `evalP H (-f) = evalP H f`. Project-local. -/
theorem evalP_H_neg (f : Fin 8 → K) :
    evalP (polyH : MvPolynomial (Fin 8) K) (fun j ↦ -f j) = evalP polyH f := by
  have h1 : evalP (polyH : MvPolynomial (Fin 8) K) (fun j ↦ -f j) =
      twist (fun _ ↦ (-1 : K)) (evalP polyH) f := by
    simp [twist]
  have hH : PolyMA (polyH : MvPolynomial (Fin 8) K) := polyMA_cubePull _ _
  rw [h1, twist_evalP_eq_evalP_cubePull hH]
  suffices hs : cubePull (polyH : MvPolynomial (Fin 8) K) (fun _ ↦ (-1, 0, 0, 1)) = polyH by
    rw [hs]
  conv_rhs => rw [polyH]
  have e : (fun _ : Fin 8 ↦ gmul (gam : K × K × K × K) (-1, 0, 0, 1)) = fun _ ↦
      gmul (gmul ((0 : K), (1 : K), (1 : K), (0 : K)) (-1, 0, 0, -1)) gam := by
    funext k
    simp only [gmul, gam]
    ext <;> norm_num
  rw [polyH, cubePull_cubePull polyMA_redP, e,
    ← cubePull_cubePull polyMA_redP (fun _ ↦ gmul ((0 : K), (1 : K), (1 : K), (0 : K))
      (-1, 0, 0, -1)) (fun _ ↦ gam),
    ← cubePull_cubePull polyMA_redP (fun _ ↦ ((0 : K), (1 : K), (1 : K), (0 : K)))
      (fun _ ↦ ((-1 : K), 0, 0, -1)), cubePull_redP_recip,
    cubePull_scalar_all (d := fun _ ↦ (-1 : K)) polyMA_redP]
  simp only [prod_const, card_univ, Fintype.card_fin]
  norm_num

end Even

/-! ## Project-local Mathlib supplement — pole-avoiding witnesses -/

section Witness

/-- **The witness for `redP`**: `(2,2,2,2,2,2,3,4,5,6,7)`. Project-local. -/
def witnessP : Initial K := ⟨2, 2, 2, 2, 2, 2, 3, 4, 5, 6, 7⟩

/-- **The witness for `χH`**: `(3,-3,-3,-3,-3,3,2,5/3,3/2,7/5,4/3)`. Project-local. -/
def witnessChi : Initial K := ⟨3, -3, -3, -3, -3, 3, 2, 5 / 3, 3 / 2, 7 / 5, 4 / 3⟩

private theorem hrq_face_update (a b c d e f g y : K) :
    update (face a b c d e f g) 7 y = ![a, b, c, d, e, f, g, y] := by
  ext i; fin_cases i <;> rfl

/-- Closed form of `evalP redP`. -/
private theorem hrq_evalP_redP :
    evalP (redP : MvPolynomial (Fin 8) K) = fun f ↦
      (f 0 * f 2 + f 6 * f 3 + 2 * (f 0 * f 3 + f 6 * f 2)) * (f 4 * f 7 + f 1 * f 5) := by
  funext f
  simp [evalP, redP, contA, hrq_homFace_one]

private theorem hrq_slope_redP (a b c d e f g : K) :
    slope (evalP (redP : MvPolynomial (Fin 8) K)) (face a b c d e f g) =
      (a * c + g * d + 2 * (a * d + g * c)) * e := by
  simp only [slope, hrq_face_update, hrq_evalP_redP, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private theorem hrq_const_redP (a b c d e f g : K) :
    evalP (redP : MvPolynomial (Fin 8) K) (update (face a b c d e f g) 7 0) =
      (a * c + g * d + 2 * (a * d + g * c)) * (b * f) := by
  simp only [hrq_face_update, hrq_evalP_redP, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- **`witnessP` is a pole-avoiding witness for `redP`** and the datum `γ` (characteristic `0`):
lower slopes `84, 96, 162, 270`, lower solved values `-3, -4, -8/3, -12/5`, all tops `-8/3`.
Project-local. -/
theorem mobiusPoleWitness_redP [CharZero K] :
    MobiusPoleWitness (evalP (redP : MvPolynomial (Fin 8) K)) 1 1 witnessP := by
  have s1 : (witnessP : Initial K).x₁₂₃ (evalP redP) = -3 := by
    rw [Initial.x₁₂₃, Initial.faceLower₁₂₃, solve, hrq_slope_redP, hrq_const_redP]
    simp only [witnessP]; norm_num
  have s2 : (witnessP : Initial K).x₁₂₄ (evalP redP) = -4 := by
    rw [Initial.x₁₂₄, Initial.faceLower₁₂₄, solve, hrq_slope_redP, hrq_const_redP]
    simp only [witnessP]; norm_num
  have s3 : (witnessP : Initial K).x₁₃₄ (evalP redP) = -8 / 3 := by
    rw [Initial.x₁₃₄, Initial.faceLower₁₃₄, solve, hrq_slope_redP, hrq_const_redP]
    simp only [witnessP]; norm_num
  have s4 : (witnessP : Initial K).x₂₃₄ (evalP redP) = -12 / 5 := by
    rw [Initial.x₂₃₄, Initial.faceLower₂₃₄, solve, hrq_slope_redP, hrq_const_redP]
    simp only [witnessP]; norm_num
  have t1 : (witnessP : Initial K).top₁ (evalP redP) = -8 / 3 := by
    rw [Initial.top₁, Initial.faceUpper₁, s1, s2, s3, solve, hrq_slope_redP, hrq_const_redP]
    simp only [witnessP]; norm_num
  have t2 : (witnessP : Initial K).top₂ (evalP redP) = -8 / 3 := by
    rw [Initial.top₂, Initial.faceUpper₂, s1, s2, s4, solve, hrq_slope_redP, hrq_const_redP]
    simp only [witnessP]; norm_num
  have t3 : (witnessP : Initial K).top₃ (evalP redP) = -8 / 3 := by
    rw [Initial.top₃, Initial.faceUpper₃, s1, s3, s4, solve, hrq_slope_redP, hrq_const_redP]
    simp only [witnessP]; norm_num
  have t4 : (witnessP : Initial K).top₄ (evalP redP) = -8 / 3 := by
    rw [Initial.top₄, Initial.faceUpper₄, s2, s3, s4, solve, hrq_slope_redP, hrq_const_redP]
    simp only [witnessP]; norm_num
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals beta_reduce
  · rw [Initial.faceLower₁₂₃, hrq_slope_redP]; simp only [witnessP]; norm_num
  · rw [Initial.faceLower₁₂₄, hrq_slope_redP]; simp only [witnessP]; norm_num
  · rw [Initial.faceLower₁₃₄, hrq_slope_redP]; simp only [witnessP]; norm_num
  · rw [Initial.faceLower₂₃₄, hrq_slope_redP]; simp only [witnessP]; norm_num
  · rw [Initial.faceUpper₁, s1, s2, s3, hrq_slope_redP]; simp only [witnessP]; norm_num
  · rw [Initial.faceUpper₂, s1, s2, s4, hrq_slope_redP]; simp only [witnessP]; norm_num
  · rw [Initial.faceUpper₃, s1, s3, s4, hrq_slope_redP]; simp only [witnessP]; norm_num
  · rw [Initial.faceUpper₄, s2, s3, s4, hrq_slope_redP]; simp only [witnessP]; norm_num
  · intro x hx
    simp only [Initial.poleValues, s1, s2, s3, s4, t1, t2, t3, t4, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    simp only [witnessP] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The closed form of `evalP χH`: the homogenized `redP` at `n = χx + 1`, `e = χx - 1`. -/
private def chiF (v : Fin 8 → K) : K :=
  homA (fun k ↦ checkerboard k * v k + 1) (fun k ↦ checkerboard k * v k - 1) *
    homR (fun k ↦ checkerboard k * v k + 1) (fun k ↦ checkerboard k * v k - 1)

private theorem hrq_eval_homA (x : Fin 8 → K) (N E : Fin 8 → MvPolynomial (Fin 8) K) :
    MvPolynomial.eval x (homA N E) =
      homA (fun k ↦ MvPolynomial.eval x (N k)) (fun k ↦ MvPolynomial.eval x (E k)) := by
  simp [homA]

private theorem hrq_eval_homR (x : Fin 8 → K) (N E : Fin 8 → MvPolynomial (Fin 8) K) :
    MvPolynomial.eval x (homR N E) =
      homR (fun k ↦ MvPolynomial.eval x (N k)) (fun k ↦ MvPolynomial.eval x (E k)) := by
  simp [homR]

private theorem hrq_evalP_chiH : evalP (chiH : MvPolynomial (Fin 8) K) = chiF := by
  funext x
  rw [evalP, chiH, polyH, cubePull_cubePull polyMA_redP, cubePull_redP, map_mul, hrq_eval_homA,
    hrq_eval_homR, chiF]
  congr 2 <;> funext k <;> simp [gmul, gam, checkerMu] <;> ring

private theorem hrq_chiF_face (a b c d e f g y : K) :
    chiF (update (face a b c d e f g) 7 y) =
      ((a + 1) * (1 - c) * (-d - 1) * (g - 1) + (g + 1) * (1 - d) * (a - 1) * (-c - 1) +
        2 * ((a + 1) * (1 - d) * (-c - 1) * (g - 1) + (g + 1) * (1 - c) * (a - 1) * (-d - 1))) *
      ((e + 1) * (1 - y) * (-b - 1) * (f - 1) + (1 - b) * (f + 1) * (e - 1) * (-y - 1)) := by
  simp only [hrq_face_update, chiF, homA, homR, checkerboard, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem hrq_slope_chi (a b c d e f g : K) :
    slope (chiF : (Fin 8 → K) → K) (face a b c d e f g) =
      ((a + 1) * (1 - c) * (-d - 1) * (g - 1) + (g + 1) * (1 - d) * (a - 1) * (-c - 1) +
        2 * ((a + 1) * (1 - d) * (-c - 1) * (g - 1) + (g + 1) * (1 - c) * (a - 1) * (-d - 1))) *
      (-((1 - b) * (f + 1) * (e - 1)) - (e + 1) * (-b - 1) * (f - 1)) := by
  rw [slope, hrq_chiF_face, hrq_chiF_face]
  ring

private theorem hrq_const_chi (a b c d e f g : K) :
    chiF (update (face a b c d e f g) 7 0) =
      ((a + 1) * (1 - c) * (-d - 1) * (g - 1) + (g + 1) * (1 - d) * (a - 1) * (-c - 1) +
        2 * ((a + 1) * (1 - d) * (-c - 1) * (g - 1) + (g + 1) * (1 - c) * (a - 1) * (-d - 1))) *
      ((e + 1) * (-b - 1) * (f - 1) - (1 - b) * (f + 1) * (e - 1)) := by
  rw [hrq_chiF_face]
  ring

/-- **`witnessChi` is a pole-avoiding witness for `χH`** and the datum `γ` (characteristic `0`):
lower solved values `-1/2, -3/5, -5/11, -7/17`, all tops `5/11`. Project-local. -/
theorem mobiusPoleWitness_chiH [CharZero K] :
    MobiusPoleWitness (evalP (chiH : MvPolynomial (Fin 8) K)) 1 1 witnessChi := by
  rw [hrq_evalP_chiH]
  have s1 : (witnessChi : Initial K).x₁₂₃ chiF = -1 / 2 := by
    rw [Initial.x₁₂₃, Initial.faceLower₁₂₃, solve, hrq_slope_chi, hrq_const_chi]
    simp only [witnessChi]; norm_num
  have s2 : (witnessChi : Initial K).x₁₂₄ chiF = -3 / 5 := by
    rw [Initial.x₁₂₄, Initial.faceLower₁₂₄, solve, hrq_slope_chi, hrq_const_chi]
    simp only [witnessChi]; norm_num
  have s3 : (witnessChi : Initial K).x₁₃₄ chiF = -5 / 11 := by
    rw [Initial.x₁₃₄, Initial.faceLower₁₃₄, solve, hrq_slope_chi, hrq_const_chi]
    simp only [witnessChi]; norm_num
  have s4 : (witnessChi : Initial K).x₂₃₄ chiF = -7 / 17 := by
    rw [Initial.x₂₃₄, Initial.faceLower₂₃₄, solve, hrq_slope_chi, hrq_const_chi]
    simp only [witnessChi]; norm_num
  have t1 : (witnessChi : Initial K).top₁ chiF = 5 / 11 := by
    rw [Initial.top₁, Initial.faceUpper₁, s1, s2, s3, solve, hrq_slope_chi, hrq_const_chi]
    simp only [witnessChi]; norm_num
  have t2 : (witnessChi : Initial K).top₂ chiF = 5 / 11 := by
    rw [Initial.top₂, Initial.faceUpper₂, s1, s2, s4, solve, hrq_slope_chi, hrq_const_chi]
    simp only [witnessChi]; norm_num
  have t3 : (witnessChi : Initial K).top₃ chiF = 5 / 11 := by
    rw [Initial.top₃, Initial.faceUpper₃, s1, s3, s4, solve, hrq_slope_chi, hrq_const_chi]
    simp only [witnessChi]; norm_num
  have t4 : (witnessChi : Initial K).top₄ chiF = 5 / 11 := by
    rw [Initial.top₄, Initial.faceUpper₄, s2, s3, s4, solve, hrq_slope_chi, hrq_const_chi]
    simp only [witnessChi]; norm_num
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals beta_reduce
  · rw [Initial.faceLower₁₂₃, hrq_slope_chi]; simp only [witnessChi]; norm_num
  · rw [Initial.faceLower₁₂₄, hrq_slope_chi]; simp only [witnessChi]; norm_num
  · rw [Initial.faceLower₁₃₄, hrq_slope_chi]; simp only [witnessChi]; norm_num
  · rw [Initial.faceLower₂₃₄, hrq_slope_chi]; simp only [witnessChi]; norm_num
  · rw [Initial.faceUpper₁, s1, s2, s3, hrq_slope_chi]; simp only [witnessChi]; norm_num
  · rw [Initial.faceUpper₂, s1, s2, s4, hrq_slope_chi]; simp only [witnessChi]; norm_num
  · rw [Initial.faceUpper₃, s1, s3, s4, hrq_slope_chi]; simp only [witnessChi]; norm_num
  · rw [Initial.faceUpper₄, s2, s3, s4, hrq_slope_chi]; simp only [witnessChi]; norm_num
  · intro x hx
    simp only [Initial.poleValues, s1, s2, s3, s4, t1, t2, t3, t4, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    simp only [witnessChi] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end Witness

/-! ## Project-local Mathlib supplement — the declared chain -/

section Main

private theorem hrq_gdet_gam [CharZero K] : gdet (gam : K × K × K × K) ≠ 0 := by
  simp only [gdet, gam]; norm_num

/-- **`redP` and `redP'` are declared-equivalent** (characteristic `0`), by the chain
`redP → H → χH → 256·redP' → redP'`: a witnessed Möbius step by `γ`, the checkerboard twist
(`H` even), a witnessed Möbius step by `γ`, and a scalar. Project-local. -/
theorem u0DeclEquiv_redP_redP' [CharZero K] :
    U0DeclEquiv (evalP (redP : MvPolynomial (Fin 8) K)) (evalP redP') := by
  have hH : PolyMA (polyH : MvPolynomial (Fin 8) K) := polyMA_cubePull _ _
  have hX : PolyMA (chiH : MvPolynomial (Fin 8) K) := polyMA_cubePull _ _
  have hS : PolyMA (C 256 * redP' : MvPolynomial (Fin 8) K) :=
    cubePull_chain (K := K) ▸ polyMA_cubePull _ _
  have st1 : U0DeclStep (evalP (redP : MvPolynomial (Fin 8) K)) (evalP polyH) :=
    u0DeclStep_cubePull_const polyMA_redP hrq_gdet_gam ⟨witnessP, mobiusPoleWitness_redP⟩
  have st2 : U0DeclStep (evalP (polyH : MvPolynomial (Fin 8) K)) (evalP chiH) := by
    refine ⟨multiAffine_evalP hH, multiAffine_evalP hX, Or.inr (Or.inr (Or.inr ⟨?_, 1,
      one_ne_zero, fun f ↦ by rw [one_mul]; exact evalP_H_neg f⟩))⟩
    rw [twist_evalP_eq_evalP_cubePull hH]
    rfl
  have st3 : U0DeclStep (evalP (chiH : MvPolynomial (Fin 8) K)) (evalP (C 256 * redP')) := by
    rw [← cubePull_chain]
    exact u0DeclStep_cubePull_const hX hrq_gdet_gam ⟨witnessChi, mobiusPoleWitness_chiH⟩
  have st4 : U0DeclStep (evalP (redP' : MvPolynomial (Fin 8) K)) (evalP (C 256 * redP')) := by
    refine ⟨multiAffine_evalP polyMA_redP', multiAffine_evalP hS, Or.inl ⟨256, by norm_num, ?_⟩⟩
    funext f
    simp [evalP]
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ st1)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ st2)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ st3)
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ st4))))

/-- **Content changes the core class** (characteristic `0`): `redP` and `redP'` agree
generically and are declared-equivalent, while their cores `homFace 1 1` and `homFace 1 2` are
not. One explicit chain; no classification and no BHCC claim. Project-local. -/
theorem quartic_content_changes_core_class [CharZero K] :
    GenericAgree (evalP (redP : MvPolynomial (Fin 8) K)) ∧
      GenericAgree (evalP (redP' : MvPolynomial (Fin 8) K)) ∧
      U0DeclEquiv (evalP (redP : MvPolynomial (Fin 8) K)) (evalP redP') ∧
      ¬ U0DeclEquiv (evalP (homFace (1 : K) 1)) (evalP (homFace (1 : K) 2)) :=
  ⟨genericAgree_redP, genericAgree_redP', u0DeclEquiv_redP_redP', not_u0DeclEquiv_cores⟩

end Main

end

end IntegrableSystems.CubeType.HomRedQuartic
