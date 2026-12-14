module

public import IntegrableSystems.Classification.CubeTypeO2Thm5SignCaseCore
public import IntegrableSystems.Classification.CubeTypeO2Thm5Statement

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm5SignCase

open Function Finset MvPolynomial JetCert TropicalCross
open O2MainConditional O2Thm5Segre O2Thm5Cases O2Thm5Family O2Thm5Normal O2Thm5Ident
  O2Thm5Statement O2Thm5KernelBridge O2Thm5Tower
open CubicFamilies (sparseEquation)

noncomputable section
variable {K : Type*} [Field K]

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
