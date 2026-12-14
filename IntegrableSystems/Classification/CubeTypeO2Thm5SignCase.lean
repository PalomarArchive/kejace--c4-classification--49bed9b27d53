module

public import IntegrableSystems.Classification.CubeTypeO2Thm5Ident
public import IntegrableSystems.Classification.CubeTypeO2Thm5Tower

/-!
# Theorem 5 at a sign character: the generic assembly

Notes `docs/conjectures/o2-thm5-lean.md` §5.

For a sign character `χ` with first jet `cZ` (`c_v = ±1`):

* **`normalise`**: a rule in the form (N) is declared equivalent (by `M_s`) to one whose
  coefficient on a chosen pair `{0, b}` with `c_0 = c_b` vanishes.
* **`truncEval_low_gen`**: if the order-1 and order-2 chain tables give the parts of degree
  `2` (as a literal family) and `3` (the pattern `entry3`: `c_T c_{012} · w`, `w = P_{012}`), the
  truncated evaluation of the rule is explicit.
* **`truncEval_oddP_gen`**: the same for `oddP σ`.
* **`irrClass_signChar`**: case (c): if the order-1 tables give `P₂ = 0` and the order-2 tables
  `P₃ = w·c_{012}·e₃(c_v X_v)`, rigidity in degrees `4..8` and `IrrClass (oddP σ)` give
  `IrrClass` for every rule in the form (N) at `χ`.

Not claimed: any instance (see `CubeTypeO2Thm5CaseC`, `CubeTypeO2Thm5CaseE`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm5SignCase

open Function Finset MvPolynomial JetCert TropicalCross
open O2MainConditional O2Thm5Segre O2Thm5Cases O2Thm5Family O2Thm5Normal O2Thm5Ident
  O2Thm5Statement O2Thm5KernelBridge O2Thm5Tower
open CubicFamilies (sparseEquation)

/-- The cubic table entries `c_T c_{012} · w`. -/
def entry3 (cZ : Fin 8 → ℤ) (l : List (Fin 8)) : FPoly :=
  [((l.map cZ).prod * (cZ 0 * cZ 1 * cZ 2), [(7, 1)])]

noncomputable section

variable {K : Type*} [Field K]

theorem truncEval_low_gen {cZ : Fin 8 → ℤ} {tbl1 tbl12 : List (ℕ × FPoly)}
    {lit : List (List (Fin 8) × FPoly)} (hlit : ks2.map (fun l ↦ (l, subst tbl1 l)) = lit)
    (h3 : ∀ l ∈ ks3, subst tbl12 l = entry3 cZ l) {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h0 : MvPolynomial.eval (fun _ ↦ (0 : K)) P = 0) (hgrad : ∀ v, grad P 0 v = (cZ v : K))
    (h1 : ∀ p ∈ tbl1, FPoly.eval p.2 (cfOf P) = cfOf P p.1)
    (h12 : ∀ p ∈ tbl12, FPoly.eval p.2 (cfOf P) = cfOf P p.1) (x : Fin 8 → K) :
    truncEval 3 P x = ∑ v, (cZ v : K) * x v + sparseEquation (famK lit (cfOf P)) x +
      ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = 3),
        ((∏ v ∈ T, (cZ v : K)) * ((cZ 0 * cZ 1 * cZ 2 : ℤ) : K) * cfOf P 7) * ∏ v ∈ T, x v := by
  rw [truncEval_three]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have e0 : ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = 0), cf P T * ∏ v ∈ T, x v = 0 := by
    rw [show univ.filter (fun T : Finset (Fin 8) ↦ T.card = 0) = {∅} by ext; simp]
    rw [Finset.sum_singleton, ← eval_zero_eq_cf hP, h0, zero_mul]
  have e1 : ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = 1), cf P T * ∏ v ∈ T, x v =
      ∑ v, (cZ v : K) * x v := by
    rw [sum_card_one]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [cf, ← grad_zero_eq_coeff, hgrad]; simp
  have e2 := sum_block ksOk2 _ h1 x
  rw [hlit] at e2
  have e3 : ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = 3), cf P T * ∏ v ∈ T, x v =
      ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = 3),
        ((∏ v ∈ T, (cZ v : K)) * ((cZ 0 * cZ 1 * cZ 2 : ℤ) : K) * cfOf P 7) * ∏ v ∈ T, x v := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ((ksOk3.2.1 T).mpr (Finset.mem_filter.mp hT).2)
    obtain ⟨hnd, -, hdec⟩ := ksOk3.2.2 l hl
    congr 1
    have := eval_subst h12 l
    rw [h3 l hl, entry3] at this
    have hp : (((l.map cZ).prod : ℤ) : K) = ∏ v ∈ l.toFinset, (cZ v : K) := by
      rw [List.prod_toFinset _ hnd, Int.cast_list_prod, List.map_map]
      rfl
    rw [show cf P l.toFinset = cfOf P (code l) by rw [cfOf, hdec], ← this]
    simp only [FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, List.sum_cons, List.sum_nil, pow_one, mul_one, add_zero, Int.cast_mul, hp]
  rw [e0, e1, ← e2, e3]
  ring

theorem truncEval_oddP_gen (cZ : Fin 8 → ℤ) (σ : K) (x : Fin 8 → K) :
    truncEval 3 (oddP cZ σ) x = ∑ v, (cZ v : K) * x v +
      ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = 3),
        (σ ^ 2 * ∏ v ∈ T, (cZ v : K)) * ∏ v ∈ T, x v := by
  rw [truncEval_three]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have ez : ∀ k, ¬ Odd k → ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = k),
      cf (oddP cZ σ) T * ∏ v ∈ T, x v = 0 := fun k hk ↦ Finset.sum_eq_zero fun T hT ↦ by
    rw [cf_oddP, oddCoef, if_neg (by rw [(Finset.mem_filter.mp hT).2]; exact hk), zero_mul]
  rw [ez 0 (by decide), ez 2 (by decide), sum_card_one]
  have e3 : ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = 3),
      cf (oddP cZ σ) T * ∏ v ∈ T, x v = ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = 3),
        (σ ^ 2 * ∏ v ∈ T, (cZ v : K)) * ∏ v ∈ T, x v := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [cf_oddP, oddCoef, (Finset.mem_filter.mp hT).2, if_pos (by decide)]
  rw [e3]
  simp [cf_oddP, oddCoef]

/-- **Normalisation of a pair coefficient by `M_s`.** -/
theorem normalise [Infinite K] {P : MvPolynomial (Fin 8) K} {p q r : K} (hN : NormN P p q r)
    {b : Fin 8} (hb : (0 : Fin 8) ≠ b) (hs : segreVec p q r 0 + segreVec p q r b ≠ 0) :
    ∃ Q, NormN Q p q r ∧ U0DeclEquiv (evalP P) (evalP Q) ∧ cf Q {0, b} = 0 := by
  set s : K := -cf P {0, b} / (segreVec p q r 0 + segreVec p q r b)
  obtain ⟨hN', he⟩ := normN_mobS hN s
  refine ⟨_, hN', he, ?_⟩
  obtain ⟨hP, -, h0, hgrad, -, -, -⟩ := hN
  have hP0 : cf P ∅ = 0 := by rw [← eval_zero_eq_cf hP, h0]
  have hP1 : ∀ v, cf P {v} = segreVec p q r v := fun v ↦ by
    rw [cf, ← grad_zero_eq_coeff, hgrad]
  rw [coeff_mobS, cfM_pair s P hb, hP0, hP1, hP1]
  simp only [s]
  field_simp
  ring

/-- **The sign-character assembly** (case (c) shape: `P₂ = 0` after normalisation, `P₃` in the
line of `e₃`). -/
theorem irrClass_signChar [IsAlgClosed K] [CharZero K] {cZ : Fin 8 → ℤ} {p q r : K}
    (hseg : ∀ v, segreVec p q r v = (cZ v : K)) {b : Fin 8} (hb : (0 : Fin 8) ≠ b)
    (hcb : segreVec p q r 0 + segreVec p q r b ≠ 0) (hc012 : (cZ 0 * cZ 1 * cZ 2) ^ 2 = 1)
    {tbl1 tbl2 : List (ℕ × FPoly)}
    (hS1 : ∀ Q : MvPolynomial (Fin 8) K, PolyMA Q → GenericAgree (evalP Q) →
      MvPolynomial.eval (fun _ ↦ (0 : K)) Q = 0 → (∀ v, grad Q 0 v = (cZ v : K)) →
      cf Q {0, b} = 0 → ∀ p ∈ tbl1, FPoly.eval p.2 (cfOf Q) = cfOf Q p.1)
    (hS2 : ∀ Q : MvPolynomial (Fin 8) K, PolyMA Q → GenericAgree (evalP Q) →
      MvPolynomial.eval (fun _ ↦ (0 : K)) Q = 0 → (∀ v, grad Q 0 v = (cZ v : K)) →
      (∀ p ∈ tbl1, FPoly.eval p.2 (cfOf Q) = cfOf Q p.1) →
      ∀ p ∈ tbl2, FPoly.eval p.2 (cfOf Q) = cfOf Q p.1)
    (h2 : ∀ l ∈ ks2, subst tbl1 l = [])
    (h3 : ∀ l ∈ ks3, subst (tbl1 ++ tbl2) l = entry3 cZ l)
    (hrig : ∀ R Q : MvPolynomial (Fin 8) K, PolyMA R → PolyMA Q → GenericAgree (evalP R) →
      GenericAgree (evalP Q) → MvPolynomial.eval (fun _ ↦ (0 : K)) R = 0 →
      MvPolynomial.eval (fun _ ↦ (0 : K)) Q = 0 → (∀ v, grad Q 0 v = (cZ v : K)) →
      (∀ k ≤ 3, homogeneousComponent k R = homogeneousComponent k Q) → R = Q)
    (hirr : ∀ σ : K, IrrClass (oddP cZ σ)) (P : MvPolynomial (Fin 8) K) (hN : NormN P p q r) :
    IrrClass P := by
  have : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨Q, hNQ, he, hc⟩ := normalise hN hb hcb
  refine irrClass_of_u0DeclEquiv he ?_
  obtain ⟨hQ, hGQ, h0Q, hgradQ, -, -, -⟩ := hNQ
  have hg : ∀ v, grad Q 0 v = (cZ v : K) := fun v ↦ by rw [hgradQ, hseg]
  have T1 := hS1 Q hQ hGQ h0Q hg hc
  have T2 := hS2 Q hQ hGQ h0Q hg T1
  have T12 : ∀ p ∈ tbl1 ++ tbl2, FPoly.eval p.2 (cfOf Q) = cfOf Q p.1 := fun p hp ↦ by
    rcases List.mem_append.mp hp with hp | hp
    · exact T1 p hp
    · exact T2 p hp
  have hlit : ks2.map (fun l ↦ (l, subst tbl1 l)) = ks2.map (fun l ↦ (l, ([] : FPoly))) :=
    List.map_congr_left fun l hl ↦ by rw [h2 l hl]
  have hlow := truncEval_low_gen hlit h3 hQ h0Q hg T1 T12
  have hz : ∀ x : Fin 8 → K, sparseEquation (famK (ks2.map (fun l ↦ (l, ([] : FPoly)))) (cfOf Q)) x = 0 :=
    fun x ↦ by
      simp only [sparseEquation, famK, List.map_map]
      refine (congrArg List.sum (List.map_congr_left (g := fun _ ↦ (0 : K)) fun l _ ↦ ?_)).trans
        (by simp)
      simp [FPoly.eval]
  set w := cfOf Q 7
  set e : K := ((cZ 0 * cZ 1 * cZ 2 : ℤ) : K)
  have he2 : e * e = 1 := by
    have := congrArg (Int.cast : ℤ → K) hc012; push_cast at this; simp only [e]; push_cast
    linear_combination this
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_eq_mul_self (e * w)
  have hR := hirr σ
  have hagree : ∀ k ≤ 3, homogeneousComponent k (oddP cZ σ) = homogeneousComponent k Q :=
    hcomp_eq_of_cf (polyMA_oddP cZ σ) hQ (cf_eq_of_truncEval fun x ↦ by
      rw [truncEval_oddP_gen, hlow, hz, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [show σ ^ 2 = e * w by rw [hσ]; ring]
      ring)
  rw [← hrig _ _ (polyMA_oddP cZ σ) hQ (genericAgree_of_irrClass hR) hGQ (eval_zero_oddP cZ σ)
    h0Q hg hagree]
  exact hR

end

end IntegrableSystems.CubeType.O2Thm5SignCase
