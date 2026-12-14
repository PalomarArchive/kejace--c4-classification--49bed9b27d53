module

public import IntegrableSystems.Classification.CubeTypeO2Thm5Segre

/-!
# Theorem 5, layer 2: normalisation to the form (N) and the five cases

Notes `docs/conjectures/o2-thm5-lean.md` (layer 2); jet tower `docs/conjectures/o2-jet-tower.md`
§1 (form (N)) and §6 (Theorem 5 (a)–(e)).

A GA multi-affine rule with `RegJet` is declared equivalent (common translation and a scalar) to
a rule `P` in the form (N) at `0`: `P(0) = 0` and gradient `L_{p,q,r}`, `pqr ≠ 0`
(`exists_normN_of_regJet`, using layer 1 for the Segre relations). Theorem 5 in class form then
reduces to five precisely stated case statements about rules in the form (N), split by the
position of `(p, q, r)` (`thm5_of_cases`):

* `Thm5CaseA`: `(p, q, r)` off the line `p = r = −1` and not a sign character;
* `Thm5CaseB`: `p = r = −1`, `q ≠ ±1`;
* `Thm5CaseC`: a sign character other than `(−1, 1, −1)` and `(−1, −1, −1)`;
* `Thm5CaseD`: `(−1, 1, −1)`;
* `Thm5CaseE`: `(−1, −1, −1)`.

These five are named hypotheses here, not theorems. Not claimed: any of the five cases, O2,
BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm5Cases

open Function Finset MvPolynomial
open O2MainConditional O2Thm5Statement O2Thm5Segre

noncomputable section

variable {K : Type*} [Field K]

/-- The Segre first jet `L_{p,q,r} = pqrX₀ + qrX₁ + prX₂ + pqX₃ + rX₄ + qX₅ + pX₆ + X₇`. -/
def segreVec (p q r : K) : Fin 8 → K := ![p * q * r, q * r, p * r, p * q, r, q, p, 1]

/-- **The form (N) at `0`** with first jet `L_{p,q,r}` on the torus stratum: a GA multi-affine
`P` with `P(0) = 0` and gradient `L_{p,q,r}` at `0`, `pqr ≠ 0`. -/
def NormN (P : MvPolynomial (Fin 8) K) (p q r : K) : Prop :=
  PolyMA P ∧ GenericAgree (evalP P) ∧ eval (fun _ ↦ (0 : K)) P = 0 ∧
    grad P 0 = segreVec p q r ∧ p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0

theorem pderiv_u0Transl (t : K) (v : Fin 8) (R : MvPolynomial (Fin 8) K) :
    pderiv v (u0Transl t R) = u0Transl t (pderiv v R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [u0Transl]
  | add p q hp hq => simp only [u0Transl, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [u0Transl, map_mul, aeval_X, Derivation.leibniz, pderiv_X, smul_eq_mul,
      map_add, pderiv_C, add_zero] at hp ⊢
    rw [hp]
    by_cases h : v = n
    · subst h; simp
    · simp [Ne.symm h]

theorem eval_zero_u0Transl (t : K) (F : MvPolynomial (Fin 8) K) :
    eval (fun _ ↦ (0 : K)) (u0Transl t F) = eval (fun _ ↦ t) F := by
  have := evalP_u0Transl t F (fun _ ↦ 0)
  simpa [evalP] using this

/-- **Normalisation**: a GA multi-affine rule with `RegJet` is declared equivalent to a rule in
the form (N) at `0` with a torus Segre first jet. -/
theorem exists_normN_of_regJet [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hG : GenericAgree (evalP R)) (hJ : RegJet R) :
    ∃ P p q r, NormN P p q r ∧ U0DeclEquiv (evalP R) (evalP P) := by
  obtain ⟨t, h0, hv, hr⟩ := regJet_firstJet hR hG hJ
  set c := grad R t with hc
  have h7 : c 7 ≠ 0 := hv 7
  set P := C (c 7)⁻¹ * u0Transl t R
  have hT := O2GuardQuotient.polyMA_u0Transl hR t
  have e1 := O2GuardQuotient.u0DeclEquiv_u0Transl hR hG t
  have e2 := O2SepLevelTwist.u0DeclEquiv_C_mul hT (inv_ne_zero h7)
  have he : U0DeclEquiv (evalP R) (evalP P) := Relation.EqvGen.trans _ _ _ e1 e2
  have hPMA : PolyMA P := fun v ↦ (degreeOf_C_mul_le _ v _).trans (hT v)
  have hgrad : ∀ v, grad P 0 v = c v / c 7 := fun v ↦ by
    simp only [P, grad, pderiv_C_mul, map_mul, eval_C,
      pderiv_u0Transl, eval_zero_u0Transl, hc]
    rw [div_eq_inv_mul]
  refine ⟨P, c 6 / c 7, c 5 / c 7, c 4 / c 7, ⟨hPMA, (genericAgree_iff_of_u0DeclEquiv he).mp hG,
    by rw [map_mul, eval_C, eval_zero_u0Transl, h0, mul_zero], ?_, div_ne_zero (hv 6) h7, div_ne_zero (hv 5) h7,
    div_ne_zero (hv 4) h7⟩, he⟩
  obtain ⟨h1, h2, h3, h0'⟩ := hr
  funext v
  rw [hgrad]
  fin_cases v <;> simp only [segreVec] <;> simp <;> (try field_simp)
  · linear_combination c 7 * h0' + c 6 * h1
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3
  · exact h7

/-- `(p, q, r)` is a sign character. -/
def SignChar (p q r : K) : Prop := (p = 1 ∨ p = -1) ∧ (q = 1 ∨ q = -1) ∧ (r = 1 ∨ r = -1)

/-- The class-form conclusion for rules in the form (N) under a condition on `(p, q, r)`. -/
def Thm5Case (cond : K → K → K → Prop) : Prop :=
  ∀ (P : MvPolynomial (Fin 8) K) (p q r : K), NormN P p q r → cond p q r → IrrClass P

/-- Theorem 5(a): off the line `p = r = −1`, not a sign character. -/
def Thm5CaseA : Prop := Thm5Case (K := K) fun p q r ↦ ¬ (p = -1 ∧ r = -1) ∧ ¬ SignChar p q r

/-- Theorem 5(b): the line `p = r = −1`, `q ≠ ±1`. -/
def Thm5CaseB : Prop := Thm5Case (K := K) fun p q r ↦ p = -1 ∧ r = -1 ∧ q ≠ 1 ∧ q ≠ -1

/-- Theorem 5(c): the six sign characters other than `(−1, 1, −1)`, `(−1, −1, −1)`. -/
def Thm5CaseC : Prop :=
  Thm5Case (K := K) fun p q r ↦ SignChar p q r ∧ ¬ (p = -1 ∧ r = -1)

/-- Theorem 5(d): `(−1, 1, −1)`. -/
def Thm5CaseD : Prop := Thm5Case (K := K) fun p q r ↦ p = -1 ∧ q = 1 ∧ r = -1

/-- Theorem 5(e): the checkerboard `(−1, −1, −1)`. -/
def Thm5CaseE : Prop := Thm5Case (K := K) fun p q r ↦ p = -1 ∧ q = -1 ∧ r = -1

theorem irrClass_of_u0DeclEquiv {R P : MvPolynomial (Fin 8) K}
    (he : U0DeclEquiv (evalP R) (evalP P)) (h : IrrClass P) : IrrClass R := by
  obtain ⟨a, ha, he'⟩ := h
  exact ⟨a, ha, Relation.EqvGen.trans _ _ _ he he'⟩

/-- **Theorem 5 (class form) from the five cases** (`K` infinite): every GA multi-affine rule
with `RegJet` is in `IrrClass`. Irreducibility and full support are not used. -/
theorem thm5_of_cases [Infinite K] (hA : Thm5CaseA (K := K)) (hB : Thm5CaseB (K := K))
    (hC : Thm5CaseC (K := K)) (hD : Thm5CaseD (K := K)) (hE : Thm5CaseE (K := K))
    (R : MvPolynomial (Fin 8) K) (hR : PolyMA R) (hG : GenericAgree (evalP R)) (hJ : RegJet R) :
    IrrClass R := by
  obtain ⟨P, p, q, r, hN, he⟩ := exists_normN_of_regJet hR hG hJ
  refine irrClass_of_u0DeclEquiv he ?_
  by_cases hs : SignChar p q r
  · by_cases hl : p = -1 ∧ r = -1
    · obtain ⟨hp, hr⟩ := hl
      rcases hs.2.1 with hq | hq
      · exact hD P p q r hN ⟨hp, hq, hr⟩
      · exact hE P p q r hN ⟨hp, hq, hr⟩
    · exact hC P p q r hN ⟨hs, hl⟩
  · by_cases hl : p = -1 ∧ r = -1
    · refine hB P p q r hN ⟨hl.1, hl.2, fun hq ↦ hs ?_, fun hq ↦ hs ?_⟩
      · exact ⟨Or.inr hl.1, Or.inl hq, Or.inr hl.2⟩
      · exact ⟨Or.inr hl.1, Or.inr hq, Or.inr hl.2⟩
    · exact hA P p q r hN ⟨hl, hs⟩

/-- The `thm5` input of the O2 assembly in class form (`o2_main_decl_irrClass`), from the five
cases. -/
theorem thm5_input_of_cases [Infinite K] (hA : Thm5CaseA (K := K)) (hB : Thm5CaseB (K := K))
    (hC : Thm5CaseC (K := K)) (hD : Thm5CaseD (K := K)) (hE : Thm5CaseE (K := K)) :
    ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → RegJet R → IrrClass R :=
  fun R hR _ _ hG hJ ↦ thm5_of_cases hA hB hC hD hE R hR hG hJ

end

end IntegrableSystems.CubeType.O2Thm5Cases
