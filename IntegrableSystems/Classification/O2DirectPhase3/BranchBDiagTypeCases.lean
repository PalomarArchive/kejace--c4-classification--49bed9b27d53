/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBDiagTypeCtx
public import IntegrableSystems.Classification.O2DirectPhase3.BranchBFactorAlg

/-!
# O2 Direct-Proof Phase 3 — `BranchBDiagTypeCases`: the nine slice bookkeepings

Lane P15 (`docs/conjectures/o2-branchB-diag-type-factors.md` §3–§4). The seven transfers of Theorem 1
(a) and the two rigidity slices of Theorem 1 (b), each on the divisor context of its template
placement (`DivCtx`, with `C.f` the three coordinates of `h`). Coordinates of `Fin 11`:
`x = 0, x₁ = 1, x₂ = 2, x₃ = 3, x₄ = 4, x₁₂ = 5, x₁₃ = 6, x₁₄ = 7, x₂₃ = 8, x₂₄ = 9, x₃₄ = 10`;
lower cubes `0 = 123, 1 = 124, 2 = 134, 3 = 234`; upper cubes `0 = u₁, …, 3 = u₄`.

Every slot bookkeeping (constancy of the entries, the triangular Jacobians, genericity of the lower
cubes) is a Boolean check discharged by `decide`.

* `c6_c4`, `c4_c6` (`h = η(x, x₂, x₃)`, `∂₂₃`), `c5_c4`, `c4_c5` (`h = η(x, x₁, x₃)`, `∂₁₃`);
* `p6_c4` (`h = η(x₁, x₁₂, x₁₃)`), `p4_c4` (`h = η(x₃, x₁₃, x₂₃)`), `p5_c4` (`h = η(x₂, x₁₂, x₂₃)`);
* `rigid_c4_d5` (`h = η(x, x₁, x₂)`), `rigid_c6_d5` (`h = η(x, x₃, x₄)`).

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.DiagTypeAux

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2

noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Infinite K] [CharZero K] [CharZero L]
variable {P : MvPolynomial (Fin 8) K}

namespace DivCtx

omit [Infinite K] [CharZero K] [CharZero L] in
private theorem nd_nil (C : DivCtx K L) :
    ∀ x ∈ ([] : List (Fin 4 × Fin 11)), C.ψ (lowerW (evalP P) x.2 x.1) ≠ 0 := by simp

/-! ## §1. C-transfers, `h = η(x, x₂, x₃)`, derivation `∂₂₃` -/

private theorem ind_023_u1 (hP : RuleHyp P) (C : DivCtx K L) (hf : C.f = ![0, 2, 3]) :
    resDel P 4 (C.upN P 0) (C.upD P 0) ≠ 0 :=
  C.resDel_ne_zero_of_triB hP C.nd_nil
    ![.fr 1, .fr 5, .fr 6, .fr 7, .fr 0, .fr 9, .fr 10, .fr 0] 0 (by decide) [5, 6, 0, 1, 2, 3]
    (by decide) (by decide) (by rw [hf]; decide)

private theorem ind_023_u4 (hP : RuleHyp P) (C : DivCtx K L) (hf : C.f = ![0, 2, 3]) :
    resDel P 6 (C.upN P 3) (C.upD P 3) ≠ 0 :=
  C.resDel_ne_zero_of_triB hP C.nd_nil
    ![.fr 4, .fr 7, .fr 9, .fr 10, .fr 5, .fr 6, .fr 0, .fr 0] 3 (by decide) [4, 5, 0, 1, 2, 3]
    (by decide) (by decide) (by rw [hf]; decide)

/-- **(C6) ⟹ (C4).** -/
theorem c6_c4 (hP : RuleHyp P) (C : DivCtx K L) (hf : C.f = ![0, 2, 3])
    (hd : rename tC6 C.η ∣ splitDet P 6) : rename tC4 C.η ∣ splitDet P 4 := by
  have hdeg := C.psiW_of_dvd hP (ℓ := 0) (s := 6) (by rw [hf]; decide) hd
  have h' := C.transfer hP (w := 8) (by rw [hf]; decide) (i₁ := 0) (i₂ := 3) (s₁ := 4) (s₂ := 6)
    (ℓ₁ := 0) (ℓ₂ := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ind_023_u1 hP C hf) (ind_023_u4 hP C hf) hdeg
  exact C.dvd_of_psiW hP (ℓ := 3) (s := 4) (by rw [hf]; decide) h'

/-- **(C4) ⟹ (C6).** -/
theorem c4_c6 (hP : RuleHyp P) (C : DivCtx K L) (hf : C.f = ![0, 2, 3])
    (hd : rename tC4 C.η ∣ splitDet P 4) : rename tC6 C.η ∣ splitDet P 6 := by
  have hdeg := C.psiW_of_dvd hP (ℓ := 3) (s := 4) (by rw [hf]; decide) hd
  have h' := C.transfer hP (w := 8) (by rw [hf]; decide) (i₁ := 3) (i₂ := 0) (s₁ := 6) (s₂ := 4)
    (ℓ₁ := 3) (ℓ₂ := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ind_023_u4 hP C hf) (ind_023_u1 hP C hf) hdeg
  exact C.dvd_of_psiW hP (ℓ := 0) (s := 6) (by rw [hf]; decide) h'

/-! ## §2. C-transfers, `h = η(x, x₁, x₃)`, derivation `∂₁₃` -/

private theorem ind_013_u2 (hP : RuleHyp P) (C : DivCtx K L) (hf : C.f = ![0, 1, 3]) :
    resDel P 4 (C.upN P 1) (C.upD P 1) ≠ 0 :=
  C.resDel_ne_zero_of_triB hP C.nd_nil
    ![.fr 2, .fr 5, .fr 8, .fr 9, .fr 0, .fr 7, .fr 10, .fr 0] 1 (by decide) [5, 6, 0, 1, 2, 3]
    (by decide) (by decide) (by rw [hf]; decide)

private theorem ind_013_u4 (hP : RuleHyp P) (C : DivCtx K L) (hf : C.f = ![0, 1, 3]) :
    resDel P 5 (C.upN P 3) (C.upD P 3) ≠ 0 :=
  C.resDel_ne_zero_of_triB hP C.nd_nil
    ![.fr 4, .fr 7, .fr 9, .fr 10, .fr 5, .fr 0, .fr 8, .fr 0] 3 (by decide) [4, 6, 0, 1, 2, 3]
    (by decide) (by decide) (by rw [hf]; decide)

/-- **(C5) ⟹ (C4).** -/
theorem c5_c4 (hP : RuleHyp P) (C : DivCtx K L) (hf : C.f = ![0, 1, 3])
    (hd : rename tC5 C.η ∣ splitDet P 5) : rename tC4 C.η ∣ splitDet P 4 := by
  have hdeg := C.psiW_of_dvd hP (ℓ := 0) (s := 5) (by rw [hf]; decide) hd
  have h' := C.transfer hP (w := 6) (by rw [hf]; decide) (i₁ := 1) (i₂ := 3) (s₁ := 4) (s₂ := 5)
    (ℓ₁ := 0) (ℓ₂ := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ind_013_u2 hP C hf) (ind_013_u4 hP C hf) hdeg
  exact C.dvd_of_psiW hP (ℓ := 2) (s := 4) (by rw [hf]; decide) h'

/-- **(C4) ⟹ (C5).** -/
theorem c4_c5 (hP : RuleHyp P) (C : DivCtx K L) (hf : C.f = ![0, 1, 3])
    (hd : rename tC4 C.η ∣ splitDet P 4) : rename tC5 C.η ∣ splitDet P 5 := by
  have hdeg := C.psiW_of_dvd hP (ℓ := 2) (s := 4) (by rw [hf]; decide) hd
  have h' := C.transfer hP (w := 6) (by rw [hf]; decide) (i₁ := 3) (i₂ := 1) (s₁ := 5) (s₂ := 4)
    (ℓ₁ := 2) (ℓ₂ := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ind_013_u4 hP C hf) (ind_013_u2 hP C hf) hdeg
  exact C.dvd_of_psiW hP (ℓ := 0) (s := 5) (by rw [hf]; decide) h'

/-! ## §3. Π-transfers -/

/-- **(Π6) ⟹ (C4)**, `h = η(x₁, x₁₂, x₁₃)`, derivation `∂₂₃`. -/
theorem p6_c4 (hP : RuleHyp P) (C : DivCtx K L) (hf : C.f = ![1, 5, 6])
    (hd : rename tP6 C.η ∣ splitDet P 6) : rename tC4 C.η ∣ splitDet P 4 := by
  have hdeg := C.psiW_of_dvd hP (ℓ := 0) (s := 6) (by rw [hf]; decide) hd
  have hind : resDel P 6 (C.upN P 3) (C.upD P 3) ≠ 0 :=
    C.resDel_ne_zero_of_triB hP C.nd_nil
      ![.fr 4, .fr 7, .fr 9, .fr 10, .fr 2, .fr 3, .fr 0, .fr 0] 3 (by decide) [4, 5, 0, 1, 2, 3]
      (by decide) (by decide) (by rw [hf]; decide)
  have hmov : C.ψ (lowerW (evalP P) 8 3) ≠ 0 :=
    C.psiW_ne_of_gen hP (by rw [hf]; decide) (by decide)
  obtain ⟨hB, hA⟩ := C.pi_W_zero hP (w := 8) (by rw [hf]; decide) (i₁ := 0) (i₂ := 3) (s₁ := 4)
    (s₂ := 6) (ℓ₁ := 0) (ℓ₂ := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
    hind hdeg hmov
  exact C.slice_dvd hP C.nd_nil ![.fr 0, .fr 0, .fr 0, .fr 7, .fr 0, .fr 9, .fr 10, .fr 0] 0
    (u := 4) (by decide) tC4_injective (by rw [hf]; decide) [5, 6, 3] (by decide) (by decide)
    (by rw [hf]; decide) (by rw [hf]; decide) (C.resDel_zero hP 0 (by decide) hB hA)

/-- **(Π4) ⟹ (C4)**, `h = η(x₃, x₁₃, x₂₃)`, derivation `∂₁₂`. -/
theorem p4_c4 (hP : RuleHyp P) (C : DivCtx K L) (hf : C.f = ![3, 6, 8])
    (hd : rename tP4 C.η ∣ splitDet P 4) : rename tC4 C.η ∣ splitDet P 4 := by
  have hdeg := C.psiW_of_dvd hP (ℓ := 0) (s := 4) (by rw [hf]; decide) hd
  have hind : resDel P 4 (C.upN P 3) (C.upD P 3) ≠ 0 :=
    C.resDel_ne_zero_of_triB hP C.nd_nil
      ![.fr 4, .fr 7, .fr 9, .fr 10, .fr 0, .fr 1, .fr 2, .fr 0] 3 (by decide) [5, 6, 0, 1, 2, 3]
      (by decide) (by decide) (by rw [hf]; decide)
  have hmov : C.ψ (lowerW (evalP P) 5 1) ≠ 0 :=
    C.psiW_ne_of_gen hP (by rw [hf]; decide) (by decide)
  obtain ⟨hB, hA⟩ := C.pi_W_zero hP (w := 5) (by rw [hf]; decide) (i₁ := 2) (i₂ := 3) (s₁ := 4)
    (s₂ := 4) (ℓ₁ := 0) (ℓ₂ := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
    hind hdeg hmov
  exact C.slice_dvd hP C.nd_nil ![.fr 0, .fr 0, .fr 0, .fr 10, .fr 0, .fr 7, .fr 9, .fr 0] 2
    (u := 4) (by decide) tC4_injective (by rw [hf]; decide) [5, 6, 3] (by decide) (by decide)
    (by rw [hf]; decide) (by rw [hf]; decide) (C.resDel_zero hP 2 (by decide) hB hA)

/-- **(Π5) ⟹ (C4)**, `h = η(x₂, x₁₂, x₂₃)`, derivation `∂₁₃`. -/
theorem p5_c4 (hP : RuleHyp P) (C : DivCtx K L) (hf : C.f = ![2, 5, 8])
    (hd : rename tP5 C.η ∣ splitDet P 5) : rename tC4 C.η ∣ splitDet P 4 := by
  have hdeg := C.psiW_of_dvd hP (ℓ := 0) (s := 5) (by rw [hf]; decide) hd
  have hind : resDel P 5 (C.upN P 3) (C.upD P 3) ≠ 0 :=
    C.resDel_ne_zero_of_triB hP C.nd_nil
      ![.fr 4, .fr 7, .fr 9, .fr 10, .fr 1, .fr 0, .fr 3, .fr 0] 3 (by decide) [4, 6, 0, 1, 2, 3]
      (by decide) (by decide) (by rw [hf]; decide)
  have hmov : C.ψ (lowerW (evalP P) 6 2) ≠ 0 :=
    C.psiW_ne_of_gen hP (by rw [hf]; decide) (by decide)
  obtain ⟨hB, hA⟩ := C.pi_W_zero hP (w := 6) (by rw [hf]; decide) (i₁ := 1) (i₂ := 3) (s₁ := 4)
    (s₂ := 5) (ℓ₁ := 0) (ℓ₂ := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
    hind hdeg hmov
  exact C.slice_dvd hP C.nd_nil ![.fr 0, .fr 0, .fr 0, .fr 9, .fr 0, .fr 7, .fr 10, .fr 0] 1
    (u := 4) (by decide) tC4_injective (by rw [hf]; decide) [5, 6, 3] (by decide) (by decide)
    (by rw [hf]; decide) (by rw [hf]; decide) (C.resDel_zero hP 1 (by decide) hB hA)

/-! ## §4. The rigidity slices of (b) -/

/-- **(C4) ⟹ `η(X₀,X₁,X₂) ∣ D₅`**, `h = η(x, x₁, x₂)`, derivation `∂₁₂`. -/
theorem rigid_c4_d5 (hP : RuleHyp P) (C : DivCtx K L) (hf : C.f = ![0, 1, 2])
    (hd : rename tC4 C.η ∣ splitDet P 4) : rename tC4 C.η ∣ splitDet P 5 := by
  have hdg : ∀ ℓ ∈ ([0, 1] : List (Fin 4)), C.ψ (lowerW (evalP P) 5 ℓ) = 0 := by
    intro ℓ hℓ
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hℓ
    rcases hℓ with rfl | rfl
    · exact C.psiW_of_dvd hP (ℓ := 0) (s := 4) (by rw [hf]; decide) hd
    · exact C.psiW_of_dvd hP (ℓ := 1) (s := 4) (by rw [hf]; decide) hd
  have hind : resDel P 4 (C.upN P 2) (C.upD P 2) ≠ 0 :=
    C.resDel_ne_zero_of_triB hP C.nd_nil
      ![.fr 3, .fr 6, .fr 8, .fr 10, .fr 0, .fr 7, .fr 9, .fr 0] 2 (by decide) [5, 6, 0, 1, 2, 3]
      (by decide) (by decide) (by rw [hf]; decide)
  have hz := C.rigid_zero hP (w := 5) (by rw [hf]; decide) hdg (i₁ := 2) (i₂ := 1) (s₁ := 4)
    (r := 1) (by decide) (by decide) (by decide) hind (by decide) (by decide)
  by_contra hn
  have hnd : ∀ x ∈ ([(0, 6), (1, 7)] : List (Fin 4 × Fin 11)),
      C.ψ (lowerW (evalP P) x.2 x.1) ≠ 0 := by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact fun h0 ↦ hn (C.dvd_of_psiW hP (ℓ := 0) (s := 5) (by rw [hf]; decide) h0)
    · exact fun h0 ↦ hn (C.dvd_of_psiW hP (ℓ := 1) (s := 5) (by rw [hf]; decide) h0)
  exact C.resDel_ne_zero_of_triB hP hnd
    ![.tg 2 1, .fr 0, .fr 8, .fr 9, .fr 6, .fr 7, .fr 10, .fr 0] 1 (u := 1) (by decide)
    [4, 5, 6, 2, 3, 0] (by decide) (by decide) (by rw [hf]; decide) hz

/-- **(C6) ⟹ `η(X₀,X₂,X₃) ∣ D₅`**, `h = η(x, x₃, x₄)`, derivation `∂₃₄`. -/
theorem rigid_c6_d5 (hP : RuleHyp P) (C : DivCtx K L) (hf : C.f = ![0, 3, 4])
    (hd : rename tC6 C.η ∣ splitDet P 6) : rename tC6 C.η ∣ splitDet P 5 := by
  have hdg : ∀ ℓ ∈ ([2, 3] : List (Fin 4)), C.ψ (lowerW (evalP P) 10 ℓ) = 0 := by
    intro ℓ hℓ
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hℓ
    rcases hℓ with rfl | rfl
    · exact C.psiW_of_dvd hP (ℓ := 2) (s := 6) (by rw [hf]; decide) hd
    · exact C.psiW_of_dvd hP (ℓ := 3) (s := 6) (by rw [hf]; decide) hd
  have hind : resDel P 6 (C.upN P 0) (C.upD P 0) ≠ 0 :=
    C.resDel_ne_zero_of_triB hP C.nd_nil
      ![.fr 1, .fr 5, .fr 6, .fr 7, .fr 8, .fr 9, .fr 0, .fr 0] 0 (by decide) [4, 5, 0, 1, 2, 3]
      (by decide) (by decide) (by rw [hf]; decide)
  have hz := C.rigid_zero hP (w := 10) (by rw [hf]; decide) hdg (i₁ := 0) (i₂ := 2) (s₁ := 6)
    (r := 3) (by decide) (by decide) (by decide) hind (by decide) (by decide)
  by_contra hn
  have hnd : ∀ x ∈ ([(2, 7), (3, 9)] : List (Fin 4 × Fin 11)),
      C.ψ (lowerW (evalP P) x.2 x.1) ≠ 0 := by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact fun h0 ↦ hn (C.dvd_of_psiW hP (ℓ := 2) (s := 5) (by rw [hf]; decide) h0)
    · exact fun h0 ↦ hn (C.dvd_of_psiW hP (ℓ := 3) (s := 5) (by rw [hf]; decide) h0)
  exact C.resDel_ne_zero_of_triB hP hnd
    ![.tg 3 4, .fr 6, .fr 8, .fr 0, .fr 5, .fr 7, .fr 9, .fr 0] 2 (u := 3) (by decide)
    [5, 6, 4, 1, 2, 0] (by decide) (by decide) (by rw [hf]; decide) hz

end DivCtx

end

end IntegrableSystems.CubeType.O2DirectPhase3.DiagTypeAux
