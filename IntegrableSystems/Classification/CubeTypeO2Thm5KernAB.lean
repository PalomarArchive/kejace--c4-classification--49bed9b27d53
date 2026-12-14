module

public import IntegrableSystems.Classification.CubeTypeO2Thm5PA2
public import IntegrableSystems.Classification.CubeTypeO2Thm5PA3
public import IntegrableSystems.Classification.CubeTypeO2Thm5PA4
public import IntegrableSystems.Classification.CubeTypeO2Thm5PA5
public import IntegrableSystems.Classification.CubeTypeO2Thm5PA6
public import IntegrableSystems.Classification.CubeTypeO2Thm5PA7
public import IntegrableSystems.Classification.CubeTypeO2Thm5PA8
public import IntegrableSystems.Classification.CubeTypeO2Thm5PB2
public import IntegrableSystems.Classification.CubeTypeO2Thm5PB3
public import IntegrableSystems.Classification.CubeTypeO2Thm5PB4
public import IntegrableSystems.Classification.CubeTypeO2Thm5PB5
public import IntegrableSystems.Classification.CubeTypeO2Thm5PB6
public import IntegrableSystems.Classification.CubeTypeO2Thm5PB7
public import IntegrableSystems.Classification.CubeTypeO2Thm5PB8
public import IntegrableSystems.Classification.CubeTypeO2Thm5CaseAB
public import IntegrableSystems.Classification.CubeTypeO2Thm5CDE

/-!
# Theorem 5 (a), (b): the kernel statements, and `thm5`

Notes `docs/conjectures/o2-thm5-lean.md` §7.

The generated certificates `CubeTypeO2Thm5P<case><k>` give, for each family of the covering tree,
`fam<i> : ∀ θ, FPoly.eval sat θ ≠ 0 → KRes lin k pivs θ`. At `θ = thA p q r` (`p, q, r` in the
variables `256, 257, 258`) the family conditions `sat ≠ 0` are the torus and region conditions:

* (a), `k = 2`: `pqr(p + 1)`, `pqr(r + 1)`; `k = 3`: `pqr(p² − 1)`, `pqr(q² − 1)`, `pqr(r² − 1)`;
  `k ≥ 4`: `pqr`;
* (b): `q³ − q`.

This proves `KerA2 … KerBHi`, hence **`thm5CaseA`**, **`thm5CaseB`** and, with cases (c)–(e),
the `thm5` input of `O2Thm5Statement.o2_main_decl_irrClass` (**`thm5_input`**).
Not claimed: the other inputs of `o2_main_decl_irrClass` (`thm12`, `conjS`, `residual`), O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm5KernAB

open Function Finset MvPolynomial
open JetCert TropicalCross O2MainConditional O2Thm5Segre O2Thm5Cases O2Thm5Statement O2Thm5Tower
  O2Thm5KernelBridge O2Thm5Param O2Thm5CaseAB

variable {K : Type*} [Field K]

/-- The parameter valuation `p, q, r ↦ variables 256, 257, 258`. -/
def thA (p q r : K) : ℕ → K := fun n ↦ if n = 256 then p else if n = 257 then q else r

theorem eval_segreF (p q r : K) (v : Fin 8) :
    FPoly.eval (segreF v) (thA p q r) = segreVec p q r v := by
  fin_cases v <;> simp [segreF, segreVec, FPoly.eval, FMono.eval, thA] <;> ring

theorem eval_segreBF (q : K) (v : Fin 8) :
    FPoly.eval (segreBF v) (thA (-1) q (-1)) = segreVec (-1) q (-1) v := by
  fin_cases v <;> simp [segreBF, segreVec, FPoly.eval, FMono.eval, thA]

theorem gradA {P : MvPolynomial (Fin 8) K} {p q r : K} (h : grad P 0 = segreVec p q r) :
    ∀ v, grad P 0 v = FPoly.eval (segreF v) (thA p q r) := fun v ↦ by rw [h, eval_segreF]

theorem gradB {P : MvPolynomial (Fin 8) K} {q : K} (h : grad P 0 = segreVec (-1) q (-1)) :
    ∀ v, grad P 0 v = FPoly.eval (segreBF v) (thA (-1) q (-1)) := fun v ↦ by rw [h, eval_segreBF]

theorem kz {lin : Fin 8 → FPoly} {k : ℕ} {θ : ℕ → K} (h : KRes lin k [[]] θ) :
    ∀ P : MvPolynomial (Fin 8) K, (∀ v, grad P 0 v = FPoly.eval (lin v) θ) → KernelZero P k := by
  intro P hg
  obtain ⟨piv, hpiv, hK⟩ := h P hg
  simp only [List.mem_singleton] at hpiv
  subst hpiv
  exact kernelZero_of_kernelPiv hK

variable [CharZero K]

theorem kerA2 : KerA2 K := by
  intro p q r hp hq hr hl P hg
  have hpqr : p * q * r ≠ 0 := mul_ne_zero (mul_ne_zero hp hq) hr
  have hres : KRes segreF 2 O2Thm5P.A2.pivs (thA p q r) := by
    by_cases h : p + 1 = 0
    · have hr1 : r + 1 ≠ 0 := fun h' ↦ hl ⟨by linear_combination h, by linear_combination h'⟩
      refine O2Thm5P.A2.fam1 _ ?_
      have : FPoly.eval O2Thm5P.A2.N1sat (thA p q r) = p * q * r * (r + 1) := by
        simp [O2Thm5P.A2.N1sat, FPoly.eval, FMono.eval, thA]; ring
      rw [this]; exact mul_ne_zero hpqr hr1
    · refine O2Thm5P.A2.fam0 _ ?_
      have : FPoly.eval O2Thm5P.A2.N0sat (thA p q r) = p * q * r * (p + 1) := by
        simp [O2Thm5P.A2.N0sat, FPoly.eval, FMono.eval, thA]; ring
      rw [this]; exact mul_ne_zero hpqr h
  obtain ⟨piv, hpiv, hK⟩ := hres P (gradA hg)
  simp only [O2Thm5P.A2.pivs, List.mem_cons, List.not_mem_nil, or_false] at hpiv
  rcases hpiv with rfl | rfl
  · exact ⟨144, by simp, hK⟩
  · exact ⟨192, by simp, hK⟩

theorem sq_sub_one_ne_zero {x : K} (h : ¬ (x = 1 ∨ x = -1)) : x ^ 2 - 1 ≠ 0 := by
  intro h0
  apply h
  have : (x - 1) * (x + 1) = 0 := by linear_combination h0
  rcases mul_eq_zero.mp this with h1 | h1
  · exact Or.inl (by linear_combination h1)
  · exact Or.inr (by linear_combination h1)

theorem kerA3 : KerA3 K := by
  intro p q r hp hq hr hs P hg
  have hpqr : p * q * r ≠ 0 := mul_ne_zero (mul_ne_zero hp hq) hr
  have hres : KRes segreF 3 [[]] (thA p q r) := by
    by_cases h1 : p = 1 ∨ p = -1
    · by_cases h2 : q = 1 ∨ q = -1
      · have h3 : ¬ (r = 1 ∨ r = -1) := fun h3 ↦ hs ⟨h1, h2, h3⟩
        refine O2Thm5P.A3.fam2 _ ?_
        have : FPoly.eval O2Thm5P.A3.N2sat (thA p q r) = p * q * r * (r ^ 2 - 1) := by
          simp [O2Thm5P.A3.N2sat, FPoly.eval, FMono.eval, thA]; ring
        rw [this]; exact mul_ne_zero hpqr (sq_sub_one_ne_zero h3)
      · refine O2Thm5P.A3.fam1 _ ?_
        have : FPoly.eval O2Thm5P.A3.N1sat (thA p q r) = p * q * r * (q ^ 2 - 1) := by
          simp [O2Thm5P.A3.N1sat, FPoly.eval, FMono.eval, thA]; ring
        rw [this]; exact mul_ne_zero hpqr (sq_sub_one_ne_zero h2)
    · refine O2Thm5P.A3.fam0 _ ?_
      have : FPoly.eval O2Thm5P.A3.N0sat (thA p q r) = p * q * r * (p ^ 2 - 1) := by
        simp [O2Thm5P.A3.N0sat, FPoly.eval, FMono.eval, thA]; ring
      rw [this]; exact mul_ne_zero hpqr (sq_sub_one_ne_zero h1)
  exact kz hres P (gradA hg)

theorem kerAHi : KerAHi K := by
  intro p q r hp hq hr P hg k hk hk8
  have hs : ∀ s : FPoly, s = [(1, [(256, 1), (257, 1), (258, 1)])] →
      FPoly.eval s (thA p q r) ≠ 0 := by
    rintro s rfl
    simp [FPoly.eval, FMono.eval, thA, hp, hq, hr]
  interval_cases k
  · exact kz (O2Thm5P.A4.fam0 (K := K) _ (hs _ rfl)) P (gradA hg)
  · exact kz (O2Thm5P.A5.fam0 (K := K) _ (hs _ rfl)) P (gradA hg)
  · exact kz (O2Thm5P.A6.fam0 (K := K) _ (hs _ rfl)) P (gradA hg)
  · exact kz (O2Thm5P.A7.fam0 (K := K) _ (hs _ rfl)) P (gradA hg)
  · exact kz (O2Thm5P.A8.fam0 (K := K) _ (hs _ rfl)) P (gradA hg)

theorem kerB2 : KerB2 K := by
  intro q hq hq1 hqm1 P hg
  have hs : FPoly.eval O2Thm5P.B2.N0sat (thA (-1) q (-1)) ≠ 0 := by
    have : FPoly.eval O2Thm5P.B2.N0sat (thA (-1) q (-1)) = q * (q - 1) * (q + 1) := by
      simp [O2Thm5P.B2.N0sat, FPoly.eval, FMono.eval, thA]; ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero hq (sub_ne_zero.mpr hq1))
      (fun h ↦ hqm1 (by linear_combination h))
  obtain ⟨piv, hpiv, hK⟩ := O2Thm5P.B2.fam0 _ hs P (gradB hg)
  simp only [O2Thm5P.B2.pivs, List.mem_singleton] at hpiv
  subst hpiv
  exact hK

theorem kerBHi : KerBHi K := by
  intro q hq hq1 hqm1 P hg k hk hk8
  have hs : ∀ s : FPoly, s = [(1, [(257, 3)]), (-1, [(257, 1)])] →
      FPoly.eval s (thA (-1) q (-1)) ≠ 0 := by
    rintro s rfl
    have : FPoly.eval [(1, [(257, 3)]), (-1, [(257, 1)])] (thA (-1) q (-1)) =
        q * (q - 1) * (q + 1) := by
      simp [FPoly.eval, FMono.eval, thA]; ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero hq (sub_ne_zero.mpr hq1))
      (fun h ↦ hqm1 (by linear_combination h))
  interval_cases k
  · exact kz (O2Thm5P.B3.fam0 (K := K) _ (hs _ rfl)) P (gradB hg)
  · exact kz (O2Thm5P.B4.fam0 (K := K) _ (hs _ rfl)) P (gradB hg)
  · exact kz (O2Thm5P.B5.fam0 (K := K) _ (hs _ rfl)) P (gradB hg)
  · exact kz (O2Thm5P.B6.fam0 (K := K) _ (hs _ rfl)) P (gradB hg)
  · exact kz (O2Thm5P.B7.fam0 (K := K) _ (hs _ rfl)) P (gradB hg)
  · exact kz (O2Thm5P.B8.fam0 (K := K) _ (hs _ rfl)) P (gradB hg)

/-- **Theorem 5 (a)** (`K` algebraically closed of characteristic `0`). -/
theorem thm5CaseA [IsAlgClosed K] : Thm5CaseA (K := K) := thm5CaseA_of kerA2 kerA3 kerAHi

/-- **Theorem 5 (b)** (`K` algebraically closed of characteristic `0`). -/
theorem thm5CaseB [IsAlgClosed K] : Thm5CaseB (K := K) := thm5CaseB_of kerB2 kerBHi

/-- **The `thm5` input of `o2_main_decl_irrClass`**: every irreducible multi-affine GA rule of
full support with `RegJet` is declared equivalent to a list member (`IrrClass`). -/
theorem thm5_input [IsAlgClosed K] :
    ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → RegJet R → IrrClass R :=
  O2Thm5CDE.thm5_input_of_caseA_caseB thm5CaseA thm5CaseB

end IntegrableSystems.CubeType.O2Thm5KernAB
