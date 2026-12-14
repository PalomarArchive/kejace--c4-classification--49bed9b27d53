module

public import IntegrableSystems.Classification.CubeTypeO2Thm5Ident
public import IntegrableSystems.Classification.CubeTypeO2Thm5Tower

/-! Shared definitions and transport lemmas for `CubeTypeO2Thm5SignCase`.

The compatibility entry module retains the separate classification and soundness assembly. -/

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

end
end IntegrableSystems.CubeType.O2Thm5SignCase
