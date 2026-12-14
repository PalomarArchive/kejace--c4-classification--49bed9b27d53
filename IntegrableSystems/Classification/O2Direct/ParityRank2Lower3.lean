module

public import IntegrableSystems.Classification.O2Direct.ParityRank2Lower3Base

/-!
# O2-PAR2 Case 0 (`r₁ = 3`): Complete Direct Classification (`irrClass_of_isLowerRank3`)

Direct, zero-Singular, zero-ODE proof of Case 0 of `O2-PAR2`:
every irreducible, full-support, multi-affine generically agreeing parity-rank-2 rule `P` over an
algebraically closed field of characteristic `0` with `d.IsLowerRank3` lies in `IrrClass`.

## Proof structure
1. `exists_mob_norm_quad`: every nonzero quadratic `q ∈ K[t]` (`[IsAlgClosed K] [CharZero K]`)
   is normalized by an explicit Möbius pullback `g` (`gdet g ≠ 0`) to `q_g = C κ` or `q_g = C κ * X`.
2. `cubePullConst_quad_norm`: transports `exists_quad_of_isLowerRank3` along `cubePullConst g`,
   producing `(A1)`, `(A2)`, or `(A3)` for `d'` (after `gl2Change`).
3. `isLowerRank3_of_altForm`: immediate 3-line proof that `(A1)`, `(A2)`, `(A3)` satisfy
   `IsLowerRank3`, giving `d'.revData.IsLowerRank3` via `isLowerRank3_revData`, hence an explicit
   `(B1)`, `(B2)`, or `(B3)` representation for `Ψ` composed with a Möbius map `β` on `(X₁, X₂, X₃)`.
4. **Prop 6.3 (`match_alt_even_odd`)**: applying `evenDeriv v (d'.psiCube (4 + u)) = 0` for the
   explicit kernel vectors `e₃`, `e_A2`, `e₃'` eliminates every pair except:
   - `(A1, B1)` with `β` affine, and
   - `(A3, B3)` with `β(t) = κ t^{±1}`.
5. **Thm 6.4 (`irrClass_of_A1_B1`, `irrClass_of_A3_B3`)**: a single universal slot-0 pole lemma
   (`not_ga_of_slot0_pole`) plus `slopePoly_coeff_eq_zero_of_ga_deg2` reduces `(A1, B1)` to
   `P.totalDegree ≤ 1` (`irrClass_of_totalDegree_le_one`) and `(A3, B3)` to complementary binomials
   (`irrClass_of_complementary_binomial`), finishing `irrClass_of_isLowerRank3`!
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial Matrix
open ParityPencil CornerReversal O2SepLevelTwist O2ListLevelTwist O2Thm5Statement O2MainConditional

noncomputable section

variable {K : Type*} [Field K]

/-! ## 1. Möbius normalization of quadratics and `C c * P` transport -/

/-- The Möbius pullback of a quadratic `q : Polynomial K` (`q.natDegree ≤ 2`) by `g = (a, b, c, d)`:
`q_g(t) = q₂ (a t + b)² + q₁ (a t + b)(c t + d) + q₀ (c t + d)²`. -/
def mobQuad (g : K × K × K × K) (q : Polynomial K) : Polynomial K :=
  let L1 : Polynomial K := Polynomial.C g.1 * Polynomial.X + Polynomial.C g.2.1
  let L2 : Polynomial K := Polynomial.C g.2.2.1 * Polynomial.X + Polynomial.C g.2.2.2
  Polynomial.C (q.coeff 2) * L1 ^ 2 + Polynomial.C (q.coeff 1) * L1 * L2 + Polynomial.C (q.coeff 0) * L2 ^ 2

theorem polyAt_mobQuad_eq (g : K × K × K × K) {q : Polynomial K} (hq : q.natDegree ≤ 2) (s : Fin 8) :
    let L1 : MvPolynomial (Fin 8) K := C g.1 * X s + C g.2.1
    let L2 : MvPolynomial (Fin 8) K := C g.2.2.1 * X s + C g.2.2.2
    polyAt (mobQuad g q) s =
      C (q.coeff 2) * L1 ^ 2 + C (q.coeff 1) * L1 * L2 + C (q.coeff 0) * L2 ^ 2 := by
  have _ := hq
  simp only [mobQuad, polyAt, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    MvPolynomial.algebraMap_eq]

/-- Over an algebraically closed field of characteristic `0`, every nonzero polynomial `q` of degree `≤ 2`
is normalized by an invertible Möbius transformation `g` to `C κ` OR `C κ * X` (`κ ≠ 0`). -/
theorem exists_mob_norm_quad [IsAlgClosed K] [CharZero K] {q : Polynomial K}
    (hq0 : q ≠ 0) (hq2 : q.natDegree ≤ 2) :
    ∃ (g : K × K × K × K) (κ : K), gdet g ≠ 0 ∧ κ ≠ 0 ∧
      (mobQuad g q = Polynomial.C κ ∨ mobQuad g q = Polynomial.C κ * Polynomial.X) := by
  set q2 := q.coeff 2; set q1 := q.coeff 1; set q0 := q.coeff 0
  have hq_eq : q = Polynomial.C q2 * Polynomial.X ^ 2 + Polynomial.C q1 * Polynomial.X + Polynomial.C q0 := by
    ext n
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 2 < n by omega) with rfl | rfl | rfl | hgt
    · simp [q0]
    · simp [q1]
    · simp [q2]
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, ite_eq_right (show n ≠ 2 by omega),
        ite_eq_right (show 1 ≠ n by omega), ite_eq_right (show n ≠ 0 by omega), mul_zero, add_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq2 hgt)
  by_cases h2 : q2 = 0
  · by_cases h1 : q1 = 0
    · have h0 : q0 ≠ 0 := fun h ↦ hq0 (by rw [hq_eq, h2, h1, h]; simp)
      refine ⟨(1, 0, 0, 1), q0, by simp [gdet], h0, Or.inl ?_⟩
      simp [mobQuad, q2, q1, q0, h2, h1]
    · refine ⟨(1, -q0 / q1, 0, 1), q1, by simp [gdet], h1, Or.inr ?_⟩
      simp only [mobQuad, show q.coeff 2 = q2 from rfl, show q.coeff 1 = q1 from rfl,
        show q.coeff 0 = q0 from rfl, h2, map_zero, zero_mul, zero_add, map_one, one_mul, mul_one, one_pow]
      have hcalc : Polynomial.C q1 * (Polynomial.X + Polynomial.C (-q0 / q1)) + Polynomial.C q0 =
          Polynomial.C q1 * Polynomial.X := by
        rw [mul_add, ← map_mul, mul_div_cancel₀ _ h1, map_neg]; ring
      exact hcalc
  · -- `q2 ≠ 0`: extract a square root `δ` of the discriminant `D = q1^2 - 4*q2*q0`!
    set D : K := q1 ^ 2 - 4 * q2 * q0
    have hdeg_p : (Polynomial.X ^ 2 - Polynomial.C D : Polynomial K).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C (by norm_num : (0 : ℕ) < 2) D]; decide
    obtain ⟨δ, hδ_root⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C D) hdeg_p
    have hδ : δ ^ 2 = q1 ^ 2 - 4 * q2 * q0 := by
      simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero, D] at hδ_root
      exact hδ_root
    let α : K := (-q1 + δ) / (2 * q2)
    let β : K := (-q1 - δ) / (2 * q2)
    have h2q2 : 2 * q2 ≠ 0 := mul_ne_zero (by norm_num) h2
    have hsum : q1 = -q2 * (α + β) := by simp only [α, β]; field_simp [h2q2]; ring
    have hprod : q0 = q2 * α * β := by
      simp only [α, β]; field_simp [h2q2]; linear_combination hδ
    by_cases hδ0 : δ = 0
    · have hβα : β = α := by simp [α, β, hδ0]
      refine ⟨(α, 1, 1, 0), q2, by simp [gdet], h2, Or.inl ?_⟩
      simp only [mobQuad, map_one, map_zero, one_mul, add_zero]
      have h1 : q1 = -2 * q2 * α := by rw [hsum, hβα]; ring
      have h0 : q0 = q2 * α ^ 2 := by rw [hprod, hβα]; ring
      rw [show q.coeff 2 = q2 from rfl, show q.coeff 1 = q1 from rfl, show q.coeff 0 = q0 from rfl, h1, h0]
      simp only [map_neg, map_mul, map_ofNat, map_pow]; ring
    · have hβα_ne : β - α ≠ 0 := by
        intro h0; apply hδ0
        have h1 : β - α = -δ / q2 := by simp only [α, β]; field_simp [h2q2]; ring
        rw [h1, div_eq_zero_iff] at h0
        exact neg_eq_zero.mp (h0.resolve_right h2)
      refine ⟨(β, α, 1, 1), -q2 * (β - α) ^ 2, by simp [gdet, hβα_ne],
        mul_ne_zero (neg_ne_zero.mpr h2) (pow_ne_zero 2 hβα_ne), Or.inr ?_⟩
      simp only [mobQuad, map_one, one_mul]
      rw [show q.coeff 2 = q2 from rfl, show q.coeff 1 = q1 from rfl, show q.coeff 0 = q0 from rfl, hsum, hprod]
      simp only [map_neg, map_mul, map_add, map_sub, map_pow]; ring

/-- Scalar multiplication transport for `GenericAgree`, `IrrClass`, `Irreducible`, `PolyMA`, `vars`. -/
theorem irrClass_C_mul_iff [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {c : K} (hc : c ≠ 0) : IrrClass (C c * P) ↔ IrrClass P := by
  have heq := u0DeclEquiv_C_mul hMA hc
  constructor
  · rintro ⟨a, ha, h⟩; exact ⟨a, ha, Relation.EqvGen.trans _ _ _ heq h⟩
  · rintro ⟨a, ha, h⟩; exact ⟨a, ha, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ heq) h⟩

theorem genericAgree_C_mul_iff [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {c : K} (hc : c ≠ 0) : GenericAgree (evalP (C c * P)) ↔ GenericAgree (evalP P) :=
  (genericAgree_iff_of_u0DeclEquiv (u0DeclEquiv_C_mul hMA hc)).symm

theorem irreducible_C_mul {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) {c : K} (hc : c ≠ 0) :
    Irreducible (C c * P) :=
  (associated_unit_mul_left P (C c) ((Ne.isUnit hc).map C)).symm.irreducible hirr

/-! ## 2. Transport of `exists_quad_of_isLowerRank3` under `cubePullConst` -/

/-- Field automorphism `mobEmb g : RatF (Fin 8) K →+* RatF (Fin 8) K` sending
`X s ↦ (g.1 * X s + g.2.1) / (g.2.2.1 * X s + g.2.2.2)`. -/
def mobCoord8 (g : K × K × K × K) (s : Fin 8) : RatF (Fin 8) K :=
  (algebraMap K (RatF (Fin 8) K) g.1 * toRat (X s) + algebraMap K (RatF (Fin 8) K) g.2.1) /
  (algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X s) + algebraMap K (RatF (Fin 8) K) g.2.2.2)

theorem mobDen8_ne_zero {g : K × K × K × K} (hg : gdet g ≠ 0) (s : Fin 8) :
    algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X s) + algebraMap K (RatF (Fin 8) K) g.2.2.2 ≠ 0 := by
  intro h0
  have hpol : C g.2.2.1 * X s + C g.2.2.2 = (0 : MvPolynomial (Fin 8) K) :=
    toRat_injective (by
      have h1 : toRat (C g.2.2.1 * X s + C g.2.2.2) =
          algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X s) + algebraMap K (RatF (Fin 8) K) g.2.2.2 := by
        simp only [toRat_add, toRat_mul]; rfl
      rw [h1, h0, toRat_zero])
  have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hpol
  have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (1 : K))) hpol
  simp at e0 e1
  exact hg (by simp [gdet, e0, show g.2.2.1 = 0 by linear_combination e1 - e0])

theorem aeval_mobCoord8_injective [Infinite K] {g : K × K × K × K} (hg : gdet g ≠ 0) :
    Function.Injective (aeval (mobCoord8 g) : MvPolynomial (Fin 8) K → RatF (Fin 8) K) := by
  rw [injective_iff_map_eq_zero]
  intro Q hQ0
  let D : MvPolynomial (Fin 8) K := ∏ s : Fin 8, (C g.2.2.1 * X s + C g.2.2.2)
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ h0 ↦ by
    have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) h0
    have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (1 : K))) h0
    simp at e0 e1; exact hg (by simp [gdet, e0, show g.2.2.1 = 0 by linear_combination e1 - e0])
  have hclear : ∃ (N : ℕ) (numQ : MvPolynomial (Fin 8) K),
      aeval (mobCoord8 g) Q = toRat numQ / toRat (D ^ N) ∧
      ∀ z : Fin 8 → K, (∀ s, g.2.2.1 * z s + g.2.2.2 ≠ 0) →
        eval z numQ = eval (fun s ↦ (g.1 * z s + g.2.1) / (g.2.2.1 * z s + g.2.2.2)) Q * eval z (D ^ N) := by
    clear hQ0
    induction Q using MvPolynomial.induction_on with
    | C a =>
      refine ⟨0, C a, by rw [pow_zero, toRat_one, div_one, aeval_C]; rfl, fun _ _ ↦ by simp⟩
    | add p q hp hq =>
      obtain ⟨N1, np, hnp, hep⟩ := hp
      obtain ⟨N2, nq, hnq, heq⟩ := hq
      refine ⟨N1 + N2, np * D ^ N2 + nq * D ^ N1, ?_, fun z hz ↦ ?_⟩
      · have hD1 : toRat (D ^ N1) ≠ 0 := toRat_ne_zero_iff.mpr (pow_ne_zero N1 hD_ne)
        have hD2 : toRat (D ^ N2) ≠ 0 := toRat_ne_zero_iff.mpr (pow_ne_zero N2 hD_ne)
        have hD12 : toRat (D ^ (N1 + N2)) = toRat (D ^ N1) * toRat (D ^ N2) := by rw [pow_add, toRat_mul]
        rw [map_add, hnp, hnq, toRat_add, toRat_mul, toRat_mul, hD12]
        field_simp [hD1, hD2]
      · simp only [map_add, map_mul, hep z hz, heq z hz, map_pow, pow_add]; ring
    | mul_X p s ih =>
      obtain ⟨N, np, hnp, hep⟩ := ih
      let Ds : MvPolynomial (Fin 8) K := ∏ t ∈ Finset.univ.erase s, (C g.2.2.1 * X t + C g.2.2.2)
      have hD_split : D = (C g.2.2.1 * X s + C g.2.2.2) * Ds := by
        simp only [D, Ds]; exact (Finset.mul_prod_erase Finset.univ _ (mem_univ s)).symm
      refine ⟨N + 1, np * ((C g.1 * X s + C g.2.1) * Ds), ?_, fun z hz ↦ ?_⟩
      · have hDN : toRat (D ^ (N + 1)) = toRat (D ^ N) * toRat D := by rw [pow_succ, toRat_mul]
        have hden_s := mobDen8_ne_zero hg s
        rw [map_mul, aeval_X, hnp, mobCoord8, toRat_mul, toRat_mul, hDN, hD_split, toRat_mul]
        have h1 : toRat (C g.1 * X s + C g.2.1) =
            algebraMap K (RatF (Fin 8) K) g.1 * toRat (X s) + algebraMap K (RatF (Fin 8) K) g.2.1 := by
          simp [toRat_add, toRat_mul]; rfl
        have h2 : toRat (C g.2.2.1 * X s + C g.2.2.2) =
            algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X s) + algebraMap K (RatF (Fin 8) K) g.2.2.2 := by
          simp [toRat_add, toRat_mul]; rfl
        rw [h1, h2]
        have hDs_ne : toRat Ds ≠ 0 := toRat_ne_zero_iff.mpr fun h0 ↦ hD_ne (by rw [hD_split, h0, mul_zero])
        field_simp [hden_s, toRat_ne_zero_iff.mpr (pow_ne_zero N hD_ne), hDs_ne]
      · rw [map_mul, hep z hz, pow_succ]
        have hDs_ev : eval z (D ^ N * D) = eval z (D ^ N) * ((g.2.2.1 * z s + g.2.2.2) * eval z Ds) := by
          rw [map_mul, hD_split, map_mul, map_add, map_mul, eval_C, eval_X, eval_C]
        rw [hDs_ev]
        conv_rhs => rw [map_mul, eval_X]
        simp only [map_mul, map_add, eval_C, eval_X]
        have hmul : (g.1 * z s + g.2.1) / (g.2.2.1 * z s + g.2.2.2) * (g.2.2.1 * z s + g.2.2.2) =
            g.1 * z s + g.2.1 := div_mul_cancel₀ _ (hz s)
        generalize MvPolynomial.eval (fun s ↦ (g.1 * z s + g.2.1) / (g.2.2.1 * z s + g.2.2.2)) p = ep
        linear_combination -ep * eval z (D ^ N) * eval z Ds * hmul
  obtain ⟨N, numQ, hrat, heval⟩ := hclear
  have hnum0 : numQ = 0 := toRat_injective (by
    rw [hQ0] at hrat; rw [toRat_zero]
    exact (div_eq_zero_iff.mp hrat.symm).resolve_right (toRat_ne_zero_iff.mpr (pow_ne_zero N hD_ne)))
  let H : MvPolynomial (Fin 8) K := ∏ s : Fin 8, (C g.1 - C g.2.2.1 * X s)
  have hH_ne : H ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ h0 ↦ by
    have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) h0
    have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (1 : K))) h0
    simp at e0 e1; exact hg (by simp [gdet, e0, show g.2.2.1 = 0 by linear_combination e0 - e1])
  have hQH0 : Q * H = 0 := by
    apply MvPolynomial.funext; intro w
    rw [map_mul, map_zero]
    by_cases hw : eval w H = 0
    · rw [hw, mul_zero]
    · simp only [H, map_prod, map_sub, map_mul, eval_C, eval_X] at hw
      have hws : ∀ s : Fin 8, g.1 - g.2.2.1 * w s ≠ 0 := fun s ↦
        Finset.prod_ne_zero_iff.mp hw s (mem_univ s)
      let z : Fin 8 → K := fun s ↦ (g.2.2.2 * w s - g.2.1) / (g.1 - g.2.2.1 * w s)
      have hz_den : ∀ s : Fin 8, g.2.2.1 * z s + g.2.2.2 ≠ 0 := fun s ↦ by
        have h1 : g.2.2.1 * z s + g.2.2.2 = gdet g / (g.1 - g.2.2.1 * w s) := by
          simp only [z, gdet]; field_simp [hws s]; ring
        rw [h1]; exact div_ne_zero hg (hws s)
      have hz_img : (fun s ↦ (g.1 * z s + g.2.1) / (g.2.2.1 * z s + g.2.2.2)) = w := by
        funext s
        have h1 : g.2.2.1 * z s + g.2.2.2 = gdet g / (g.1 - g.2.2.1 * w s) := by
          simp only [z, gdet]; field_simp [hws s]; ring
        have h2 : g.1 * z s + g.2.1 = gdet g * w s / (g.1 - g.2.2.1 * w s) := by
          simp only [z, gdet]
          rw [eq_div_iff (hws s), add_mul, mul_assoc, div_mul_cancel₀ _ (hws s)]; ring
        rw [h1, h2, div_div_div_cancel_right₀ (hws s), mul_div_cancel_left₀ _ hg]
      have h0 := heval z hz_den
      rw [hnum0, map_zero, hz_img] at h0
      have hDz : eval z (D ^ N) ≠ 0 := by
        rw [map_pow]; exact pow_ne_zero N (by
          simp only [D, map_prod, map_add, map_mul, eval_C, eval_X]
          exact Finset.prod_ne_zero_iff.mpr fun s _ ↦ hz_den s)
      rw [(mul_eq_zero.mp h0.symm).resolve_right hDz, zero_mul]
  exact (mul_eq_zero.mp hQH0).resolve_right hH_ne

/-- Field endomorphism `mobEmb g : RatF (Fin 8) K →+* RatF (Fin 8) K` sending `X s ↦ mobCoord8 g s`. -/
def mobEmb [Infinite K] {g : K × K × K × K} (hg : gdet g ≠ 0) :
    RatF (Fin 8) K →+* RatF (Fin 8) K :=
  IsFractionRing.lift (aeval_mobCoord8_injective hg)

theorem mobEmb_toRat [Infinite K] {g : K × K × K × K} (hg : gdet g ≠ 0) (Q : MvPolynomial (Fin 8) K) :
    mobEmb hg (toRat Q) = aeval (mobCoord8 g) Q :=
  IsFractionRing.lift_algebraMap (aeval_mobCoord8_injective hg) Q

theorem mobEmb_algebraMap [Infinite K] {g : K × K × K × K} (hg : gdet g ≠ 0) (c : K) :
    mobEmb hg (algebraMap K (RatF (Fin 8) K) c) = algebraMap K (RatF (Fin 8) K) c := by
  have h : algebraMap K (RatF (Fin 8) K) c = toRat (C c : MvPolynomial (Fin 8) K) := rfl
  rw [h, mobEmb_toRat, aeval_C]; rfl

theorem pderivFrac_mobEmb [Infinite K] {g : K × K × K × K} (hg : gdet g ≠ 0)
    (s : Fin 8) (f : RatF (Fin 8) K) :
    pderivFrac s (mobEmb hg f) =
      mobEmb hg (pderivFrac s f) *
        (algebraMap K (RatF (Fin 8) K) (gdet g) /
          (algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X s) + algebraMap K (RatF (Fin 8) K) g.2.2.2) ^ 2) := by
  have hpd_coord : ∀ t : Fin 8, pderivFrac s (mobCoord8 g t) =
      if t = s then
        algebraMap K (RatF (Fin 8) K) (gdet g) /
          (algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X s) + algebraMap K (RatF (Fin 8) K) g.2.2.2) ^ 2
      else 0 := fun t ↦ by
    simp only [mobCoord8, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C, pderivFrac_toRat, pderiv_X]
    by_cases hts : t = s
    · subst hts
      simp only [Pi.single_eq_same, toRat_one, ↓reduceIte, gdet, map_sub, map_mul]
      field_simp [mobDen8_ne_zero hg t]; ring
    · simp only [Pi.single_eq_of_ne hts, toRat_zero, ite_eq_right hts]; ring
  have hpd_poly : ∀ Q : MvPolynomial (Fin 8) K,
      pderivFrac s (aeval (mobCoord8 g) Q) =
        aeval (mobCoord8 g) (pderiv s Q) *
          (algebraMap K (RatF (Fin 8) K) (gdet g) /
            (algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X s) + algebraMap K (RatF (Fin 8) K) g.2.2.2) ^ 2) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [pderivFrac_C]
    | add p q hp hq => simp only [map_add, pderivFrac_add, hp, hq, add_mul]
    | mul_X p t ih =>
      simp only [map_mul, aeval_X, pderivFrac_mul, ih, hpd_coord, Derivation.leibniz, smul_eq_mul, pderiv_X]
      by_cases hts : t = s
      · subst hts; simp only [Pi.single_eq_same, mul_one, ↓reduceIte, map_add, map_mul, aeval_X]; ring
      · simp only [Pi.single_eq_of_ne hts, map_zero, mul_zero, add_zero, ite_eq_right hts, map_add, map_mul, aeval_X]; ring
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 8) K) f
  change pderivFrac s (mobEmb hg (toRat p / toRat (q : MvPolynomial (Fin 8) K))) = _
  simp only [map_div₀, mobEmb_toRat, pderivFrac_div, pderivFrac_toRat, hpd_poly, map_sub, map_mul, map_pow]
  have hq0 : aeval (mobCoord8 g) (q : MvPolynomial (Fin 8) K) ≠ 0 := by
    rw [← mobEmb_toRat hg]
    exact (map_ne_zero (mobEmb hg)).mpr (toRat_ne_zero_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hq))
  field_simp [hq0, mobDen8_ne_zero hg s]

/-- Exact transport of `exists_quad_of_isLowerRank3` under `d.cubePullConst g`!
If `q` is normalized by `g` to `mobQuad g q = C κ` (`Or.inl`) or `C κ * X` (`Or.inr`), then
`d' := d.cubePullConst g` satisfies the exact hypotheses of `altNormalForm_of_quad_one` or
`altNormalForm_of_quad_X`! -/
theorem cubePullConst_quad_norm [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ)
    {q : Polynomial K} {S : MvPolynomial (Fin 8) K}
    (hq_ne : q ≠ 0) (hq2 : q.natDegree ≤ 2) (hS_ne : S ≠ 0)
    (hW4 : d.B * pderiv 4 d.A - d.A * pderiv 4 d.B = S * polyAt q 5 * polyAt q 6)
    (hW5 : d.B * pderiv 5 d.A - d.A * pderiv 5 d.B = -(S * polyAt q 4 * polyAt q 6))
    (hW6 : d.B * pderiv 6 d.A - d.A * pderiv 6 d.B = S * polyAt q 4 * polyAt q 5)
    (hH45 : pderivFrac 4 (pderivFrac 5 (toRat d.delta0 /
      (toRat (polyAt q 4) * toRat (polyAt q 5) * toRat (polyAt q 6)))) = 0)
    {g : K × K × K × K} {κ : K} (hg : gdet g ≠ 0) (hκ : κ ≠ 0) :
    let d' := d.cubePullConst g
    (mobQuad g q = Polynomial.C κ →
      d'.B * pderiv 4 d'.A - d'.A * pderiv 4 d'.B = -(d'.B * pderiv 5 d'.A - d'.A * pderiv 5 d'.B) ∧
      d'.B * pderiv 5 d'.A - d'.A * pderiv 5 d'.B = -(d'.B * pderiv 6 d'.A - d'.A * pderiv 6 d'.B) ∧
      pderivFrac 4 (pderivFrac 5 (toRat d'.delta0)) = 0) ∧
    (mobQuad g q = Polynomial.C κ * Polynomial.X →
      X 4 * (d'.B * pderiv 4 d'.A - d'.A * pderiv 4 d'.B) = -(X 5 * (d'.B * pderiv 5 d'.A - d'.A * pderiv 5 d'.B)) ∧
      X 5 * (d'.B * pderiv 5 d'.A - d'.A * pderiv 5 d'.B) = -(X 6 * (d'.B * pderiv 6 d'.A - d'.A * pderiv 6 d'.B)) ∧
      pderivFrac 4 (pderivFrac 5 (toRat d'.delta0 / (toRat (X 4) * toRat (X 5) * toRat (X 6)))) = 0) := by
  have _ := hS_ne
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  intro d'
  let den : Fin 8 → RatF (Fin 8) K := fun s ↦
    algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X s) + algebraMap K (RatF (Fin 8) K) g.2.2.2
  have hden_ne : ∀ s, den s ≠ 0 := mobDen8_ne_zero hg
  have hPhi' : d'.Phi = mobEmb hg d.Phi := by
    simp only [d', ParityPencilData.Phi, ParityPencilData.cubePullConst, map_div₀, mobEmb_toRat,
      facePull_toRat_eq d.hA_MA d.hA_vars hg, facePull_toRat_eq d.hB_MA d.hB_vars hg]
    have hprod_ne : (∏ k ∈ evenSlots, den k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hden_ne k
    exact mul_div_mul_left _ _ hprod_ne
  -- Key identity: `toRat (polyAt (mobQuad g q) s) = den s ^ 2 * mobEmb hg (toRat (polyAt q s))`!
  have hmq_rat : ∀ s : Fin 8,
      toRat (polyAt (mobQuad g q) s) = den s ^ 2 * mobEmb hg (toRat (polyAt q s)) := by
    intro s
    have hq_exp : q = Polynomial.C (q.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) := by
      ext n
      rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 2 < n by omega) with rfl | rfl | rfl | hgt
      · simp
      · simp
      · simp
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, ite_eq_right (show n ≠ 2 by omega),
          ite_eq_right (show 1 ≠ n by omega), ite_eq_right (show n ≠ 0 by omega), mul_zero, add_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq2 hgt)
    rw [polyAt_mobQuad_eq g hq2 s, mobEmb_toRat]
    conv_rhs => rw [hq_exp]
    simp only [polyAt, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      MvPolynomial.algebraMap_eq, aeval_C, aeval_X, mobCoord8, map_pow]
    have hden_s : den s = algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X s) + algebraMap K (RatF (Fin 8) K) g.2.2.2 := rfl
    have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
    simp only [htoC]
    rw [← hden_s]
    field_simp [hden_ne s]
  -- Wronskian ratios for `d'`:
  have hirr' := irreducible_cubePull_const hirr hMA hvars hg
  have hvars' := vars_cubePull_const hirr hMA hvars hg
  have hB'_ne : toRat d'.B ≠ 0 := toRat_ne_zero_iff.mpr (d'.B_ne_zero hirr' hvars')
  have hW'_eq : ∀ s : Fin 8,
      toRat (d'.B * pderiv s d'.A - d'.A * pderiv s d'.B) =
        toRat d'.B ^ 2 * mobEmb hg (pderivFrac s d.Phi) * (algebraMap K (RatF (Fin 8) K) (gdet g) / den s ^ 2) := by
    intro s
    have h1 := d'.pderivFrac_Phi_eq s
    rw [hPhi', pderivFrac_mobEmb hg s d.Phi] at h1
    have h2 := congrArg (· * toRat d'.B ^ 2) h1
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hB'_ne)] at h2
    linear_combination -h2
  have hW'45 : toRat (polyAt (mobQuad g q) 4) * toRat (d'.B * pderiv 4 d'.A - d'.A * pderiv 4 d'.B) =
      -(toRat (polyAt (mobQuad g q) 5) * toRat (d'.B * pderiv 5 d'.A - d'.A * pderiv 5 d'.B)) := by
    rw [hmq_rat 4, hmq_rat 5, hW'_eq 4, hW'_eq 5, d.pderivFrac_Phi_eq 4, d.pderivFrac_Phi_eq 5,
      hW4, hW5]
    simp only [map_div₀, map_neg, map_mul, map_pow]
    have hB0 : mobEmb hg (toRat d.B) ≠ 0 :=
      (map_ne_zero (mobEmb hg)).mpr (toRat_ne_zero_iff.mpr (d.B_ne_zero hirr hvars))
    field_simp [hden_ne 4, hden_ne 5, hB0]
  have hW'56 : toRat (polyAt (mobQuad g q) 5) * toRat (d'.B * pderiv 5 d'.A - d'.A * pderiv 5 d'.B) =
      -(toRat (polyAt (mobQuad g q) 6) * toRat (d'.B * pderiv 6 d'.A - d'.A * pderiv 6 d'.B)) := by
    rw [hmq_rat 5, hmq_rat 6, hW'_eq 5, hW'_eq 6, d.pderivFrac_Phi_eq 5, d.pderivFrac_Phi_eq 6,
      hW5, hW6]
    simp only [map_div₀, map_neg, map_mul, map_pow]
    have hB0 : mobEmb hg (toRat d.B) ≠ 0 :=
      (map_ne_zero (mobEmb hg)).mpr (toRat_ne_zero_iff.mpr (d.B_ne_zero hirr hvars))
    field_simp [hden_ne 5, hden_ne 6, hB0]
  -- And `toRat d'.delta0 / (polyAt (mobQuad g q) 4 * 5 * 6) = gdet g * mobEmb hg (delta0 / (q4 * q5 * q6))`!
  have hdelta0' : toRat d'.delta0 /
      (toRat (polyAt (mobQuad g q) 4) * toRat (polyAt (mobQuad g q) 5) * toRat (polyAt (mobQuad g q) 6)) =
      algebraMap K (RatF (Fin 8) K) (gdet g) *
        mobEmb hg (toRat d.delta0 / (toRat (polyAt q 4) * toRat (polyAt q 5) * toRat (polyAt q 6))) := by
    rw [d'.delta0_eq_wronskian0, hW'_eq 0, d.pderivFrac_Phi_eq 0, ← d.delta0_eq_wronskian0,
      hmq_rat 4, hmq_rat 5, hmq_rat 6]
    have hB'_fac : toRat d'.B = (den 0 * den 4 * den 5 * den 6) * mobEmb hg (toRat d.B) := by
      simp only [d', ParityPencilData.cubePullConst, facePull_toRat_eq d.hB_MA d.hB_vars hg, mobEmb_toRat]
      congr 1
      rw [show evenSlots = ({0, 4, 5, 6} : Finset (Fin 8)) from rfl]
      simp only [Finset.prod_insert (by decide : (0 : Fin 8) ∉ ({4, 5, 6} : Finset (Fin 8))),
        Finset.prod_insert (by decide : (4 : Fin 8) ∉ ({5, 6} : Finset (Fin 8))),
        Finset.prod_insert (by decide : (5 : Fin 8) ∉ ({6} : Finset (Fin 8))),
        Finset.prod_singleton]
      change den 0 * (den 4 * (den 5 * den 6)) = _; ring
    rw [hB'_fac]
    simp only [map_div₀, map_mul, map_pow]
    have hB0 : mobEmb hg (toRat d.B) ≠ 0 :=
      (map_ne_zero (mobEmb hg)).mpr (toRat_ne_zero_iff.mpr (d.B_ne_zero hirr hvars))
    have hq4 : mobEmb hg (toRat (polyAt q 4)) ≠ 0 :=
      (map_ne_zero (mobEmb hg)).mpr (toRat_ne_zero_iff.mpr ((polyAt_ne_zero_iff q 4).mpr hq_ne))
    have hq5 : mobEmb hg (toRat (polyAt q 5)) ≠ 0 :=
      (map_ne_zero (mobEmb hg)).mpr (toRat_ne_zero_iff.mpr ((polyAt_ne_zero_iff q 5).mpr hq_ne))
    have hq6 : mobEmb hg (toRat (polyAt q 6)) ≠ 0 :=
      (map_ne_zero (mobEmb hg)).mpr (toRat_ne_zero_iff.mpr ((polyAt_ne_zero_iff q 6).mpr hq_ne))
    field_simp [hden_ne 0, hden_ne 4, hden_ne 5, hden_ne 6, hB0, hq4, hq5, hq6]
  have hH45' : pderivFrac 4 (pderivFrac 5 (toRat d'.delta0 /
      (toRat (polyAt (mobQuad g q) 4) * toRat (polyAt (mobQuad g q) 5) * toRat (polyAt (mobQuad g q) 6)))) = 0 := by
    rw [hdelta0', pderivFrac_mul, pderivFrac_C, zero_mul, zero_add, pderivFrac_mobEmb hg 5]
    have hden5_d4 : pderivFrac 4 (algebraMap K (RatF (Fin 8) K) (gdet g) / den 5 ^ 2) = 0 := by
      rw [sq]
      simp only [den, pderivFrac_div, pderivFrac_C, pderivFrac_mul, pderivFrac_add,
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (show (5 : Fin 8) ≠ 4 by decide), toRat_zero,
        zero_mul, mul_zero, add_zero, sub_self, zero_div]
    rw [pderivFrac_mul, pderivFrac_C, zero_mul, zero_add, pderivFrac_mul, hden5_d4, mul_zero, add_zero,
      pderivFrac_mobEmb hg 4, hH45, map_zero, zero_mul, zero_mul, mul_zero]
  constructor
  · intro hmq
    have hp : ∀ s : Fin 8, polyAt (mobQuad g q) s = C κ := fun s ↦ by rw [hmq]; simp [polyAt]
    rw [hp 4, hp 5] at hW'45; rw [hp 5, hp 6] at hW'56; rw [hp 4, hp 5, hp 6] at hH45'
    have hκ_rat : toRat (C κ : MvPolynomial (Fin 8) K) ≠ 0 := toRat_ne_zero_iff.mpr (C_ne_zero.mpr hκ)
    refine ⟨toRat_injective ?_, toRat_injective ?_, ?_⟩
    · apply mul_left_cancel₀ hκ_rat
      rw [show toRat (-(d'.B * pderiv 5 d'.A - d'.A * pderiv 5 d'.B)) =
        -toRat (d'.B * pderiv 5 d'.A - d'.A * pderiv 5 d'.B) from map_neg _ _, mul_neg]
      exact hW'45
    · apply mul_left_cancel₀ hκ_rat
      rw [show toRat (-(d'.B * pderiv 6 d'.A - d'.A * pderiv 6 d'.B)) =
        -toRat (d'.B * pderiv 6 d'.A - d'.A * pderiv 6 d'.B) from map_neg _ _, mul_neg]
      exact hW'56
    · have hκ3 : toRat (C κ : MvPolynomial (Fin 8) K) * toRat (C κ) * toRat (C κ) =
          algebraMap K (RatF (Fin 8) K) (κ ^ 3) := by
        change algebraMap K (RatF (Fin 8) K) κ * algebraMap K (RatF (Fin 8) K) κ * algebraMap K (RatF (Fin 8) K) κ = _
        rw [map_pow]; ring
      rw [hκ3, div_eq_mul_inv, ← map_inv₀, pderivFrac_mul, pderivFrac_C, mul_zero, add_zero,
        pderivFrac_mul, pderivFrac_C, mul_zero, add_zero] at hH45'
      exact (mul_eq_zero.mp hH45').resolve_right ((map_ne_zero _).mpr (inv_ne_zero (pow_ne_zero 3 hκ)))
  · intro hmq
    have hp : ∀ s : Fin 8, polyAt (mobQuad g q) s = C κ * X s := fun s ↦ by
      rw [hmq]; simp [polyAt, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
    rw [hp 4, hp 5] at hW'45; rw [hp 5, hp 6] at hW'56; rw [hp 4, hp 5, hp 6] at hH45'
    have hκ_rat : toRat (C κ : MvPolynomial (Fin 8) K) ≠ 0 := toRat_ne_zero_iff.mpr (C_ne_zero.mpr hκ)
    refine ⟨toRat_injective ?_, toRat_injective ?_, ?_⟩
    · apply mul_left_cancel₀ hκ_rat
      simp only [toRat_mul, map_neg] at hW'45 ⊢; linear_combination hW'45
    · apply mul_left_cancel₀ hκ_rat
      simp only [toRat_mul, map_neg] at hW'56 ⊢; linear_combination hW'56
    · have hsep : toRat d'.delta0 /
          (toRat (C κ * X 4) * toRat (C κ * X 5) * toRat (C κ * X 6)) =
          algebraMap K (RatF (Fin 8) K) (κ ^ 3)⁻¹ *
            (toRat d'.delta0 / (toRat (X 4) * toRat (X 5) * toRat (X 6))) := by
        simp only [toRat_mul, map_inv₀, map_pow]
        have hX4 : toRat (X 4 : MvPolynomial (Fin 8) K) ≠ 0 := toRat_ne_zero_iff.mpr (X_ne_zero 4)
        have hX5 : toRat (X 5 : MvPolynomial (Fin 8) K) ≠ 0 := toRat_ne_zero_iff.mpr (X_ne_zero 5)
        have hX6 : toRat (X 6 : MvPolynomial (Fin 8) K) ≠ 0 := toRat_ne_zero_iff.mpr (X_ne_zero 6)
        change _ / ((algebraMap K (RatF (Fin 8) K) κ * _) * (algebraMap K (RatF (Fin 8) K) κ * _) *
          (algebraMap K (RatF (Fin 8) K) κ * _)) = _
        have hκ' : algebraMap K (RatF (Fin 8) K) κ ≠ 0 := hκ_rat
        field_simp [hκ', hX4, hX5, hX6]
      rw [hsep, pderivFrac_mul, pderivFrac_C, zero_mul, zero_add,
        pderivFrac_mul, pderivFrac_C, zero_mul, zero_add] at hH45'
      exact (mul_eq_zero.mp hH45').resolve_left ((map_ne_zero _).mpr (inv_ne_zero (pow_ne_zero 3 hκ)))

/-! ## 3. Upper-cube kernel vanishing & Prop 6.3 (`match_alt_even_odd`) -/

/-- For ANY `v ∈ ker (d.lowerJac)`, `evenDeriv v (d.psiCube (4 + u)) = 0` for all `u : Fin 4`! -/
theorem evenDeriv_psiCube_upper_eq_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    {v : Fin 7 → RatF (Fin 11) K} (hv : d.lowerJac.mulVec v = 0) (u : Fin 4) :
    evenDeriv v (d.psiCube ⟨4 + u.val, by omega⟩) = 0 := by
  rw [← d.phiCube_eq_psiCube hirr hMA hvars hGA ⟨4 + u.val, by omega⟩]
  have hkill_y : ∀ ℓ : Fin 4, evenDeriv v (solCoord P ⟨11 + ℓ.val, by omega⟩) = 0 := by
    intro ℓ
    have hDv_phi : evenDeriv v (d.lowerPhi ℓ) = 0 := by
      have h := congrFun hv ℓ
      simpa only [evenDeriv, Matrix.mulVec, dotProduct, ParityPencilData.lowerJac, Pi.zero_apply, mul_comm] using h
    rw [ParityPencilData.lowerPhi, d.phiCube_eq_psiCube hirr hMA hvars hGA ⟨ℓ.val, by omega⟩,
      ParityPencilData.psiCube, evenDeriv_div, evenDeriv_aeval, evenDeriv_aeval] at hDv_phi
    have hC_ne := d.aeval_C_cubeRestrict_ne_zero hirr hMA hvars hGA ⟨ℓ.val, by omega⟩
    have hnum : (∑ s : Fin 8, aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv s d.D) *
          evenDeriv v (cubeRestrict P ⟨ℓ.val, by omega⟩ s)) *
          aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) d.C_p -
        aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) d.D *
          (∑ s : Fin 8, aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv s d.C_p) *
          evenDeriv v (cubeRestrict P ⟨ℓ.val, by omega⟩ s)) = 0 :=
      (div_eq_zero_iff.mp hDv_phi).resolve_right (pow_ne_zero 2 hC_ne)
    have hkill_odd3 : ∀ s : Fin 8, s ≠ 7 → s ∈ oddSlots →
        evenDeriv v (cubeRestrict P ⟨ℓ.val, by omega⟩ s) = 0 := by
      intro s hs7 hso
      rw [cubeRestrict_lower_ne_seven P ℓ hs7, evenDeriv_toRat_X]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : ParityPencilData.evenCoord7 j ≠ faceMap ℓ s := by
        have hso' : s = 1 ∨ s = 2 ∨ s = 3 := by
          have : s ∈ ({1, 2, 3, 7} : Finset (Fin 8)) := hso; simp [hs7] at this; tauto
        rcases hso' with rfl | rfl | rfl <;> fin_cases ℓ <;> fin_cases j <;> decide
      simp [hne]
    have hsumD : ∑ s : Fin 8, aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv s d.D) *
        evenDeriv v (cubeRestrict P ⟨ℓ.val, by omega⟩ s) =
        aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv 7 d.D) *
          evenDeriv v (solCoord P ⟨11 + ℓ.val, by omega⟩) := by
      rw [Finset.sum_eq_single 7]
      · congr 2; fin_cases ℓ <;> rfl
      · intro s _ hs7
        by_cases hso : s ∈ oddSlots
        · rw [hkill_odd3 s hs7 hso, mul_zero]
        · rw [pderiv_eq_zero_of_notMem_vars (fun h ↦ hso (d.hD_vars h)), map_zero, zero_mul]
      · intro h; exact absurd (mem_univ 7) h
    have hsumC : ∑ s : Fin 8, aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv s d.C_p) *
        evenDeriv v (cubeRestrict P ⟨ℓ.val, by omega⟩ s) =
        aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv 7 d.C_p) *
          evenDeriv v (solCoord P ⟨11 + ℓ.val, by omega⟩) := by
      rw [Finset.sum_eq_single 7]
      · congr 2; fin_cases ℓ <;> rfl
      · intro s _ hs7
        by_cases hso : s ∈ oddSlots
        · rw [hkill_odd3 s hs7 hso, mul_zero]
        · rw [pderiv_eq_zero_of_notMem_vars (fun h ↦ hso (d.hC_vars h)), map_zero, zero_mul]
      · intro h; exact absurd (mem_univ 7) h
    rw [hsumD, hsumC] at hnum
    have hfac : aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (d.C_p * pderiv 7 d.D - d.D * pderiv 7 d.C_p) *
        evenDeriv v (solCoord P ⟨11 + ℓ.val, by omega⟩) = 0 := by
      simp only [map_sub, map_mul]; linear_combination hnum
    have hW7_ne : aeval (cubeRestrict P ⟨ℓ.val, by omega⟩)
        (d.C_p * pderiv 7 d.D - d.D * pderiv 7 d.C_p) ≠ 0 := by
      refine ParityPencilData.aeval_cubeRestrict_ne_zero_of_notMem_seven hirr hMA hvars hGA _
        (d.wronskian_odd_ne_zero hirr hvars (by decide)) ?_
      have hW_eq : d.C_p * pderiv 7 d.D - d.D * pderiv 7 d.C_p =
          evalVarZero 7 d.C_p * pderiv 7 d.D - evalVarZero 7 d.D * pderiv 7 d.C_p := by
        have hC := eq_pderiv_mul_X_add_of_deg_le_one (d.hC_MA 7)
        have hD := eq_pderiv_mul_X_add_of_deg_le_one (d.hD_MA 7)
        calc d.C_p * pderiv 7 d.D - d.D * pderiv 7 d.C_p
            = (pderiv 7 d.C_p * X 7 + evalVarZero 7 d.C_p) * pderiv 7 d.D -
              (pderiv 7 d.D * X 7 + evalVarZero 7 d.D) * pderiv 7 d.C_p := by rw [← hC, ← hD]
          _ = evalVarZero 7 d.C_p * pderiv 7 d.D - evalVarZero 7 d.D * pderiv 7 d.C_p := by ring
      rw [hW_eq]
      intro h7
      rcases mem_union.mp (vars_sub_subset _ h7) with h | h
      · rcases mem_union.mp (vars_mul _ _ h) with h1 | h1
        · exact notMem_vars_evalVarZero 7 d.C_p h1
        · exact notMem_vars_pderiv_of_deg_le_one (d.hD_MA 7) h1
      · rcases mem_union.mp (vars_mul _ _ h) with h1 | h1
        · exact notMem_vars_evalVarZero 7 d.D h1
        · exact notMem_vars_pderiv_of_deg_le_one (d.hC_MA 7) h1
    exact (mul_eq_zero.mp hfac).resolve_left hW7_ne
  rw [ParityPencilData.phiCube, evenDeriv_div, evenDeriv_aeval, evenDeriv_aeval]
  have hkill_ev : ∀ s ∈ evenSlots, evenDeriv v (cubeRestrict P ⟨4 + u.val, by omega⟩ s) = 0 := by
    intro s hs
    have hse : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
      have : s ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hs; simp at this; tauto
    rcases hse with rfl | rfl | rfl | rfl
    · have h0 : cubeRestrict P ⟨4 + u.val, by omega⟩ 0 = toRat (X ⟨1 + u.val, by omega⟩) := by
        fin_cases u <;> rfl
      rw [h0, evenDeriv_toRat_X]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : ParityPencilData.evenCoord7 j ≠ ⟨1 + u.val, by omega⟩ := by fin_cases u <;> fin_cases j <;> decide
      simp [hne]
    · fin_cases u
      · exact hkill_y 0
      · exact hkill_y 0
      · exact hkill_y 0
      · exact hkill_y 1
    · fin_cases u
      · exact hkill_y 1
      · exact hkill_y 1
      · exact hkill_y 2
      · exact hkill_y 2
    · fin_cases u
      · exact hkill_y 2
      · exact hkill_y 3
      · exact hkill_y 3
      · exact hkill_y 3
  have hsumA : ∑ s : Fin 8, aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) (pderiv s d.A) *
      evenDeriv v (cubeRestrict P ⟨4 + u.val, by omega⟩ s) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      by_cases hse : s ∈ evenSlots
      · rw [hkill_ev s hse, mul_zero]
      · rw [pderiv_eq_zero_of_notMem_vars (fun h ↦ hse (d.hA_vars h)), map_zero, zero_mul]
  have hsumB : ∑ s : Fin 8, aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) (pderiv s d.B) *
      evenDeriv v (cubeRestrict P ⟨4 + u.val, by omega⟩ s) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      by_cases hse : s ∈ evenSlots
      · rw [hkill_ev s hse, mul_zero]
      · rw [pderiv_eq_zero_of_notMem_vars (fun h ↦ hse (d.hB_vars h)), map_zero, zero_mul]
  rw [hsumA, hsumB]; ring

/-- Helper: `d.IsLowerRank3` directly for `(A1)`, `(A2)`, and `(A3)`! -/
theorem isLowerRank3_of_A1 [Infinite K] {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P)
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    {a₁ a₀ c₁ c₀ lam : K}
    (hA : d.A = (C a₁ * X 0 + C a₀) + C lam * (C c₁ * X 0 + C c₀) * (X 4 - X 5 + X 6))
    (hB : d.B = C c₁ * X 0 + C c₀) : d.IsLowerRank3 := by
  refine ⟨![1, -1, 1, -1], ⟨0, by simp⟩, fun j ↦ ?_⟩
  have hphi : ∀ ℓ : Fin 4, d.lowerPhi ℓ =
      (algebraMap K (RatF (Fin 11) K) a₁ * toRat (X 0) + algebraMap K (RatF (Fin 11) K) a₀) /
        (algebraMap K (RatF (Fin 11) K) c₁ * toRat (X 0) + algebraMap K (RatF (Fin 11) K) c₀) +
      algebraMap K (RatF (Fin 11) K) lam *
        (toRat (X (faceMap ℓ 4)) - toRat (X (faceMap ℓ 5)) + toRat (X (faceMap ℓ 6))) := by
    intro ℓ
    have hBne := d.aeval_B_cubeRestrict_ne_zero hirr hMA hvars hGA ⟨ℓ.val, by omega⟩
    simp only [ParityPencilData.lowerPhi, ParityPencilData.phiCube, hA, hB,
      map_add, map_sub, map_mul, aeval_C, aeval_X,
      cubeRestrict_lower_ne_seven P ℓ (show (0 : Fin 8) ≠ 7 by decide),
      cubeRestrict_lower_ne_seven P ℓ (show (4 : Fin 8) ≠ 7 by decide),
      cubeRestrict_lower_ne_seven P ℓ (show (5 : Fin 8) ≠ 7 by decide),
      cubeRestrict_lower_ne_seven P ℓ (show (6 : Fin 8) ≠ 7 by decide),
      show faceMap ℓ 0 = 0 by fin_cases ℓ <;> rfl] at hBne ⊢
    rw [add_div, mul_right_comm, mul_div_cancel_right₀ _ hBne]
  have halt : d.lowerPhi 0 - d.lowerPhi 1 + d.lowerPhi 2 - d.lowerPhi 3 = 0 := by
    rw [hphi 0, hphi 1, hphi 2, hphi 3]
    simp only [faceMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hd := congrArg (pderivFrac (ParityPencilData.evenCoord7 j)) halt
  simp only [pderivFrac_sub, pderivFrac_add, pderivFrac_zero] at hd
  rw [Fin.sum_univ_four]
  change 1 * pderivFrac _ (d.lowerPhi 0) + (-1) * pderivFrac _ (d.lowerPhi 1) +
    1 * pderivFrac _ (d.lowerPhi 2) + (-1) * pderivFrac _ (d.lowerPhi 3) = 0
  linear_combination hd

theorem isLowerRank3_of_A2 [Infinite K] {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P)
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    {a₁ a₀ c₁ c₀ t : K}
    (hA : d.A = (C a₁ * X 0 + C a₀) * (X 4 - X 5 + X 6 + C t))
    (hB : d.B = C c₁ * X 0 + C c₀) : d.IsLowerRank3 := by
  have _ := hirr
  have _ := hMA
  have _ := hvars
  have _ := hGA
  refine ⟨![1, -1, 1, -1], ⟨0, by simp⟩, fun j ↦ ?_⟩
  have hphi : ∀ ℓ : Fin 4, d.lowerPhi ℓ =
      ((algebraMap K (RatF (Fin 11) K) a₁ * toRat (X 0) + algebraMap K (RatF (Fin 11) K) a₀) /
        (algebraMap K (RatF (Fin 11) K) c₁ * toRat (X 0) + algebraMap K (RatF (Fin 11) K) c₀)) *
        (toRat (X (faceMap ℓ 4)) - toRat (X (faceMap ℓ 5)) + toRat (X (faceMap ℓ 6)) +
          algebraMap K (RatF (Fin 11) K) t) := by
    intro ℓ
    simp only [ParityPencilData.lowerPhi, ParityPencilData.phiCube, hA, hB,
      map_add, map_sub, map_mul, aeval_C, aeval_X,
      cubeRestrict_lower_ne_seven P ℓ (show (0 : Fin 8) ≠ 7 by decide),
      cubeRestrict_lower_ne_seven P ℓ (show (4 : Fin 8) ≠ 7 by decide),
      cubeRestrict_lower_ne_seven P ℓ (show (5 : Fin 8) ≠ 7 by decide),
      cubeRestrict_lower_ne_seven P ℓ (show (6 : Fin 8) ≠ 7 by decide),
      show faceMap ℓ 0 = 0 by fin_cases ℓ <;> rfl]
    ring
  have halt : d.lowerPhi 0 - d.lowerPhi 1 + d.lowerPhi 2 - d.lowerPhi 3 = 0 := by
    rw [hphi 0, hphi 1, hphi 2, hphi 3]
    simp only [faceMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hd := congrArg (pderivFrac (ParityPencilData.evenCoord7 j)) halt
  simp only [pderivFrac_sub, pderivFrac_add, pderivFrac_zero] at hd
  rw [Fin.sum_univ_four]
  change 1 * pderivFrac _ (d.lowerPhi 0) + (-1) * pderivFrac _ (d.lowerPhi 1) +
    1 * pderivFrac _ (d.lowerPhi 2) + (-1) * pderivFrac _ (d.lowerPhi 3) = 0
  linear_combination hd

theorem isLowerRank3_of_A3 [Infinite K] {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P)
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    {a₁ a₀ c₁ c₀ : K}
    (hA : d.A = (C a₁ * X 0 + C a₀) * (X 4 * X 6))
    (hB : d.B = (C c₁ * X 0 + C c₀) * X 5) : d.IsLowerRank3 := by
  have hphi_ne : ∀ ℓ : Fin 4, d.lowerPhi ℓ ≠ 0 := fun ℓ ↦ by
    have hAne : aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) d.A ≠ 0 :=
      ParityPencilData.aeval_cubeRestrict_ne_zero_of_notMem_seven hirr hMA hvars hGA _
        (d.A_ne_zero hirr hvars) (fun h ↦ absurd (d.hA_vars h) (by decide))
    exact div_ne_zero hAne (d.aeval_B_cubeRestrict_ne_zero hirr hMA hvars hGA _)
  refine ⟨fun ℓ ↦ (if ℓ = 0 ∨ ℓ = 2 then 1 else -1) / d.lowerPhi ℓ,
    ⟨0, by simp [hphi_ne 0]⟩, fun j ↦ ?_⟩
  have hphi : ∀ ℓ : Fin 4, d.lowerPhi ℓ =
      ((algebraMap K (RatF (Fin 11) K) a₁ * toRat (X 0) + algebraMap K (RatF (Fin 11) K) a₀) /
        (algebraMap K (RatF (Fin 11) K) c₁ * toRat (X 0) + algebraMap K (RatF (Fin 11) K) c₀)) *
        (toRat (X (faceMap ℓ 4)) * toRat (X (faceMap ℓ 6)) / toRat (X (faceMap ℓ 5))) := by
    intro ℓ
    simp only [ParityPencilData.lowerPhi, ParityPencilData.phiCube, hA, hB,
      map_add, map_mul, aeval_C, aeval_X,
      cubeRestrict_lower_ne_seven P ℓ (show (0 : Fin 8) ≠ 7 by decide),
      cubeRestrict_lower_ne_seven P ℓ (show (4 : Fin 8) ≠ 7 by decide),
      cubeRestrict_lower_ne_seven P ℓ (show (5 : Fin 8) ≠ 7 by decide),
      cubeRestrict_lower_ne_seven P ℓ (show (6 : Fin 8) ≠ 7 by decide),
      show faceMap ℓ 0 = 0 by fin_cases ℓ <;> rfl]
    rw [mul_div_mul_comm]
  have hprod : d.lowerPhi 0 * d.lowerPhi 2 - d.lowerPhi 1 * d.lowerPhi 3 = 0 := by
    rw [hphi 0, hphi 1, hphi 2, hphi 3]
    simp only [faceMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hX : ∀ i : Fin 11, toRat (X i : MvPolynomial (Fin 11) K) ≠ 0 := fun i ↦ toRat_ne_zero_iff.mpr (X_ne_zero i)
    field_simp [hX 6, hX 7, hX 9]; ring
  have hd := congrArg (pderivFrac (ParityPencilData.evenCoord7 j)) hprod
  rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_mul, pderivFrac_zero] at hd
  have heq_p : d.lowerPhi 0 * d.lowerPhi 2 = d.lowerPhi 1 * d.lowerPhi 3 := sub_eq_zero.mp hprod
  rw [Fin.sum_univ_four]
  change (1 / d.lowerPhi 0) * pderivFrac _ (d.lowerPhi 0) +
    (-1 / d.lowerPhi 1) * pderivFrac _ (d.lowerPhi 1) +
    (1 / d.lowerPhi 2) * pderivFrac _ (d.lowerPhi 2) +
    (-1 / d.lowerPhi 3) * pderivFrac _ (d.lowerPhi 3) = 0
  have h0 := hphi_ne 0; have h1 := hphi_ne 1; have h2 := hphi_ne 2; have h3 := hphi_ne 3
  have hdiv := congrArg (· / (d.lowerPhi 0 * d.lowerPhi 2)) hd
  rw [zero_div] at hdiv
  have hrec : (pderivFrac (ParityPencilData.evenCoord7 j) (d.lowerPhi 0) * d.lowerPhi 2 +
      d.lowerPhi 0 * pderivFrac (ParityPencilData.evenCoord7 j) (d.lowerPhi 2) -
      (pderivFrac (ParityPencilData.evenCoord7 j) (d.lowerPhi 1) * d.lowerPhi 3 +
      d.lowerPhi 1 * pderivFrac (ParityPencilData.evenCoord7 j) (d.lowerPhi 3))) /
      (d.lowerPhi 0 * d.lowerPhi 2) =
      (1 / d.lowerPhi 0) * pderivFrac (ParityPencilData.evenCoord7 j) (d.lowerPhi 0) +
      (-1 / d.lowerPhi 1) * pderivFrac (ParityPencilData.evenCoord7 j) (d.lowerPhi 1) +
      (1 / d.lowerPhi 2) * pderivFrac (ParityPencilData.evenCoord7 j) (d.lowerPhi 2) +
      (-1 / d.lowerPhi 3) * pderivFrac (ParityPencilData.evenCoord7 j) (d.lowerPhi 3) := by
    field_simp [h0, h1, h2, h3]
    linear_combination (pderivFrac (ParityPencilData.evenCoord7 j) (d.lowerPhi 1) * d.lowerPhi 3 +
      d.lowerPhi 1 * pderivFrac (ParityPencilData.evenCoord7 j) (d.lowerPhi 3)) * heq_p
  rw [← hrec]; exact hdiv

/-! ## 4. Odd-pencil alternating form & Prop 6.3 (`match_alt_even_odd`) -/

/-- Composition of `mobEmb (gadj g)` and `mobEmb g` is the identity on `RatF (Fin 8) K`! -/
theorem mobEmb_gadj_comp [Infinite K] {g : K × K × K × K} (hg : gdet g ≠ 0) (f : RatF (Fin 8) K) :
    mobEmb (show gdet (gadj g) ≠ 0 by simpa [gadj, gdet, mul_comm] using hg) (mobEmb hg f) = f := by
  have hg' : gdet (gadj g) ≠ 0 := by simpa [gadj, gdet, mul_comm] using hg
  have hpoly : ∀ Q : MvPolynomial (Fin 8) K, mobEmb hg' (mobEmb hg (toRat Q)) = toRat Q := by
    intro Q
    rw [mobEmb_toRat]
    induction Q using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, mobEmb_algebraMap]; rfl
    | add p q hp hq =>
      simp only [map_add, hp, hq]
    | mul_X p s ih =>
      simp only [map_mul, aeval_X, ih, mobCoord8, map_div₀, map_add, mobEmb_algebraMap, mobEmb_toRat,
        aeval_X]
      congr 1
      have hden1 := mobDen8_ne_zero hg' s
      simp only [gadj, map_neg] at hden1
      have hden2 : algebraMap K (RatF (Fin 8) K) g.2.2.1 *
          ((algebraMap K (RatF (Fin 8) K) g.2.2.2 * toRat (X s) +
            -algebraMap K (RatF (Fin 8) K) g.2.1) /
           (-algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X s) +
            algebraMap K (RatF (Fin 8) K) g.1)) +
          algebraMap K (RatF (Fin 8) K) g.2.2.2 =
          algebraMap K (RatF (Fin 8) K) (gdet g) /
            (-algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X s) +
             algebraMap K (RatF (Fin 8) K) g.1) := by
        simp only [gdet, map_sub, map_mul]
        rw [eq_div_iff hden1, add_mul, mul_assoc, div_mul_cancel₀ _ hden1]; ring
      have hnum2 : algebraMap K (RatF (Fin 8) K) g.1 *
          ((algebraMap K (RatF (Fin 8) K) g.2.2.2 * toRat (X s) +
            -algebraMap K (RatF (Fin 8) K) g.2.1) /
           (-algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X s) +
            algebraMap K (RatF (Fin 8) K) g.1)) +
          algebraMap K (RatF (Fin 8) K) g.2.1 =
          algebraMap K (RatF (Fin 8) K) (gdet g) * toRat (X s) /
            (-algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X s) +
             algebraMap K (RatF (Fin 8) K) g.1) := by
        simp only [gdet, map_sub, map_mul]
        rw [eq_div_iff hden1, add_mul, mul_assoc, div_mul_cancel₀ _ hden1]; ring
      simp only [gadj, map_neg]
      rw [hden2, hnum2, div_div_div_cancel_right₀ hden1, mul_div_cancel_left₀ _ ((map_ne_zero _).mpr hg)]
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 8) K) f
  change mobEmb hg' (mobEmb hg (toRat p / toRat (q : MvPolynomial (Fin 8) K))) = _
  simp only [map_div₀, hpoly]

/-- Exact polynomial identification from a rational odd-pencil equality `d.Psi = toRat D' / toRat C'`! -/
theorem eq_C_mul_of_div_eq_odd {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P)
    (hirr : Irreducible P) (hvars : P.vars = Finset.univ)
    {C' D' : MvPolynomial (Fin 8) K} (hC'_ne : C' ≠ 0) (hC'_MA : PolyMA C') (hD'_MA : PolyMA D')
    (hC'_vars : C'.vars ⊆ oddSlots) (hD'_vars : D'.vars ⊆ oddSlots)
    (heq : d.Psi = toRat D' / toRat C') :
    ∃ κ : K, κ ≠ 0 ∧ C' = C κ * d.C_p ∧ D' = C κ * d.D := by
  have _ := hD'_vars
  have hcross : d.D * C' = d.C_p * D' := toRat_injective (by
    rw [ParityPencilData.Psi, div_eq_div_iff (toRat_ne_zero_iff.mpr (d.C_ne_zero hirr hvars))
      (toRat_ne_zero_iff.mpr hC'_ne)] at heq
    simpa only [toRat_mul, mul_comm (toRat D')] using heq)
  obtain ⟨Q, hQ_C⟩ : d.C_p ∣ C' :=
    (d.isRelPrime_C_D hirr hvars).dvd_of_dvd_mul_left ⟨D', by rw [mul_comm, ← hcross, mul_comm]⟩
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hC'_ne (by rw [hQ_C, h0, mul_zero])
  have hQ_D : D' = d.D * Q := mul_left_cancel₀ (d.C_ne_zero hirr hvars) (by rw [← hcross, hQ_C]; ring)
  have hQ_deg0 : ∀ v : Fin 8, Q.degreeOf v = 0 := by
    intro v
    by_cases hvo : v ∈ oddSlots
    · have hvP : v ∈ P.vars := by rw [hvars]; exact mem_univ v
      rw [d.hP_eq] at hvP
      have hvCD : v ∈ d.C_p.vars ∨ v ∈ d.D.vars := by
        rcases mem_union.mp (vars_sub_subset _ hvP) with h | h
        · rcases mem_union.mp (vars_mul _ _ h) with hA | hC
          · exact absurd (d.hA_vars hA) (Finset.disjoint_right.mp disjoint_evenSlots_oddSlots hvo)
          · exact Or.inl hC
        · rcases mem_union.mp (vars_mul _ _ h) with hB | hD
          · exact absurd (d.hB_vars hB) (Finset.disjoint_right.mp disjoint_evenSlots_oddSlots hvo)
          · exact Or.inr hD
      rcases hvCD with hvC | hvD
      · have h1 := hC'_MA v
        rw [hQ_C, degreeOf_mul_eq_add (d.C_ne_zero hirr hvars) hQ_ne v] at h1
        have h2 := mem_vars_iff_degreeOf_ne_zero.mp hvC; omega
      · have h1 := hD'_MA v
        rw [hQ_D, degreeOf_mul_eq_add (d.D_ne_zero hirr hvars) hQ_ne v] at h1
        have h2 := mem_vars_iff_degreeOf_ne_zero.mp hvD; omega
    · have hnv : v ∉ C'.vars := fun h ↦ hvo (hC'_vars h)
      have h0 : C'.degreeOf v = 0 := not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr hnv)
      rw [hQ_C, degreeOf_mul_eq_add (d.C_ne_zero hirr hvars) hQ_ne v] at h0; omega
  have hQ_td : Q.totalDegree = 0 := by
    rw [totalDegree_eq_zero_iff]
    intro m hm v
    have hle := degreeOf_eq_sup v Q ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n v) hm
    rw [hQ_deg0 v] at hle; omega
  have hQC : Q = C (Q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hQ_td
  have hκ : Q.coeff 0 ≠ 0 := fun h0 ↦ hQ_ne (by rw [hQC, h0, map_zero])
  exact ⟨Q.coeff 0, hκ, by rw [hQ_C, mul_comm]; conv_lhs => rw [hQC], by rw [hQ_D, mul_comm]; conv_lhs => rw [hQC]⟩

/-- Evaluate a rational Möbius function `(a t + b) / (c t + d)` in `RatF (Fin 8) K`. -/
def mobRat8 (h : K × K × K × K) (t : RatF (Fin 8) K) : RatF (Fin 8) K :=
  (algebraMap K (RatF (Fin 8) K) h.1 * t + algebraMap K (RatF (Fin 8) K) h.2.1) /
  (algebraMap K (RatF (Fin 8) K) h.2.2.1 * t + algebraMap K (RatF (Fin 8) K) h.2.2.2)

set_option maxHeartbeats 800000 in
/-- Lift `d.revData.IsLowerRank3` into an explicit `(B1)`, `(B2)`, or `(B3)` formula for `d.Psi`! -/
theorem oddAltForm_of_isLowerRank3 [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P))
    (hr3_rev : d.revData.IsLowerRank3) :
    ∃ (m h γ₇ : K × K × K × K), gdet m ≠ 0 ∧ gdet h ≠ 0 ∧ gdet γ₇ ≠ 0 ∧
      ((∃ lam₇ : K, lam₇ ≠ 0 ∧
          d.Psi = mobRat8 m (mobRat8 γ₇ (toRat (X 7)) +
            algebraMap K (RatF (Fin 8) K) lam₇ *
              (mobRat8 h (toRat (X 1)) - mobRat8 h (toRat (X 2)) + mobRat8 h (toRat (X 3))))) ∨
       (∃ t₇ : K,
          d.Psi = mobRat8 m (mobRat8 γ₇ (toRat (X 7)) *
            (mobRat8 h (toRat (X 1)) - mobRat8 h (toRat (X 2)) + mobRat8 h (toRat (X 3)) +
              algebraMap K (RatF (Fin 8) K) t₇))) ∨
       (d.Psi = mobRat8 m (mobRat8 γ₇ (toRat (X 7)) *
            (mobRat8 h (toRat (X 1)) * mobRat8 h (toRat (X 3)) / mobRat8 h (toRat (X 2)))))) := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  have hirr_r := irreducible_revPoly hirr
  have hMA_r := polyMA_revPoly hMA
  have hvars_r := vars_revPoly_eq_univ hvars
  have hGA_r := (genericAgree_revPoly_iff hirr hMA hvars).mpr hGA
  obtain ⟨q, S, hq_ne, hq2, hS_ne, -, hW4, hW5, hW6, hH45⟩ :=
    exists_quad_of_isLowerRank3 d.revData hirr_r hMA_r hvars_r hGA_r hr3_rev
  obtain ⟨β, κ, hβ, hκ, hnorm⟩ := exists_mob_norm_quad hq_ne hq2
  have hqn := cubePullConst_quad_norm d.revData hirr_r hMA_r hvars_r hq_ne hq2 hS_ne hW4 hW5 hW6 hH45 hβ hκ
  set d' := d.revData.cubePullConst β
  have hirr' := irreducible_cubePull_const hirr_r hMA_r hvars_r hβ
  have hvars' := vars_cubePull_const hirr_r hMA_r hvars_r hβ
  let h : K × K × K × K := gadj β
  have hh : gdet h ≠ 0 := by simpa [h, gadj, gdet, mul_comm] using hβ
  -- Relate `d.Psi` to `d'.Phi`: `d'.Phi = mobEmb hβ d.revData.Phi`, so `d.revData.Phi = mobEmb hh d'.Phi`!
  -- And `d.Psi = revEmb d.revData.Phi` where `revEmb` applies `Fin.rev`!
  let revEmb : RatF (Fin 8) K →+* RatF (Fin 8) K :=
    IsFractionRing.lift (g := (algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K)).comp (rename Fin.rev).toRingHom)
      (toRat_injective.comp (rename_injective Fin.rev Fin.rev_injective))
  have hrev_toRat : ∀ Q : MvPolynomial (Fin 8) K, revEmb (toRat Q) = toRat (rename Fin.rev Q) := fun Q ↦
    IsFractionRing.lift_algebraMap
      (g := (algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K)).comp (rename Fin.rev).toRingHom)
      (toRat_injective.comp (rename_injective Fin.rev Fin.rev_injective)) Q
  have hrev_K : ∀ c : K, revEmb (algebraMap K (RatF (Fin 8) K) c) = algebraMap K (RatF (Fin 8) K) c := fun c ↦ by
    have : algebraMap K (RatF (Fin 8) K) c = toRat (C c : MvPolynomial (Fin 8) K) := rfl
    rw [this, hrev_toRat, rename_C]
  have hPsi_rev : d.Psi = revEmb d.revData.Phi := by
    simp only [ParityPencilData.Psi, ParityPencilData.Phi, ParityPencilData.revData, map_div₀,
      hrev_toRat, revPoly, rename_rename]
    have hid : (Fin.rev ∘ Fin.rev : Fin 8 → Fin 8) = id := funext Fin.rev_rev
    rw [hid, rename_id_apply, rename_id_apply]
  have hd'_Phi : d'.Phi = mobEmb hβ d.revData.Phi := by
    simp only [d', ParityPencilData.Phi, ParityPencilData.cubePullConst, map_div₀, mobEmb_toRat,
      facePull_toRat_eq d.revData.hA_MA d.revData.hA_vars hβ,
      facePull_toRat_eq d.revData.hB_MA d.revData.hB_vars hβ]
    have hprod_ne : (∏ k ∈ evenSlots,
        (algebraMap K (RatF (Fin 8) K) β.2.2.1 * toRat (X k) + algebraMap K (RatF (Fin 8) K) β.2.2.2)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ mobDen8_ne_zero hβ k
    exact mul_div_mul_left _ _ hprod_ne
  have hPhi_back : d.revData.Phi = mobEmb hh d'.Phi := by
    rw [hd'_Phi, mobEmb_gadj_comp hβ]
  -- Helper: given `g` (`gdet g ≠ 0`), `(d'.gl2Change g).Phi = mobRat8 g d'.Phi`, so `d'.Phi = mobRat8 (gadj g) (d'.gl2Change g).Phi`!
  have hgl2_back : ∀ (g : K × K × K × K), gdet g ≠ 0 →
      d'.Phi = mobRat8 (gadj g) (d'.gl2Change g).Phi := by
    intro g hg
    have hB' : toRat d'.B ≠ 0 := toRat_ne_zero_iff.mpr (d'.B_ne_zero hirr' hvars')
    have hBg : toRat (d'.gl2Change g).B ≠ 0 := toRat_ne_zero_iff.mpr
      ((d'.gl2Change g).B_ne_zero (irreducible_C_mul hirr' hg) (by rw [vars_C_mul_eq hg]; exact hvars'))
    simp only [mobRat8, ParityPencilData.Phi, ParityPencilData.gl2Change, toRat_add, toRat_mul, gadj,
      map_neg]
    change toRat d'.A / toRat d'.B =
      (algebraMap K (RatF (Fin 8) K) g.2.2.2 *
          ((algebraMap K (RatF (Fin 8) K) g.1 * toRat d'.A + algebraMap K (RatF (Fin 8) K) g.2.1 * toRat d'.B) /
           (algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat d'.A + algebraMap K (RatF (Fin 8) K) g.2.2.2 * toRat d'.B)) +
        -algebraMap K (RatF (Fin 8) K) g.2.1) /
      (-algebraMap K (RatF (Fin 8) K) g.2.2.1 *
          ((algebraMap K (RatF (Fin 8) K) g.1 * toRat d'.A + algebraMap K (RatF (Fin 8) K) g.2.1 * toRat d'.B) /
           (algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat d'.A + algebraMap K (RatF (Fin 8) K) g.2.2.2 * toRat d'.B)) +
        algebraMap K (RatF (Fin 8) K) g.1)
    have hBg' : algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat d'.A +
        algebraMap K (RatF (Fin 8) K) g.2.2.2 * toRat d'.B ≠ 0 := by
      have h1 : toRat (d'.gl2Change g).B = algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat d'.A +
          algebraMap K (RatF (Fin 8) K) g.2.2.2 * toRat d'.B := by
        simp only [ParityPencilData.gl2Change, toRat_add, toRat_mul]; rfl
      exact h1 ▸ hBg
    have hdg : algebraMap K (RatF (Fin 8) K) (gdet g) ≠ 0 := (map_ne_zero _).mpr hg
    have hnum_calc : algebraMap K (RatF (Fin 8) K) g.2.2.2 *
        ((algebraMap K (RatF (Fin 8) K) g.1 * toRat d'.A + algebraMap K (RatF (Fin 8) K) g.2.1 * toRat d'.B) /
         (algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat d'.A + algebraMap K (RatF (Fin 8) K) g.2.2.2 * toRat d'.B)) +
        -algebraMap K (RatF (Fin 8) K) g.2.1 =
        algebraMap K (RatF (Fin 8) K) (gdet g) * toRat d'.A /
          (algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat d'.A + algebraMap K (RatF (Fin 8) K) g.2.2.2 * toRat d'.B) := by
      simp only [gdet, map_sub, map_mul]
      rw [eq_div_iff hBg', add_mul, mul_assoc, div_mul_cancel₀ _ hBg']; ring
    have hden_calc : -algebraMap K (RatF (Fin 8) K) g.2.2.1 *
        ((algebraMap K (RatF (Fin 8) K) g.1 * toRat d'.A + algebraMap K (RatF (Fin 8) K) g.2.1 * toRat d'.B) /
         (algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat d'.A + algebraMap K (RatF (Fin 8) K) g.2.2.2 * toRat d'.B)) +
        algebraMap K (RatF (Fin 8) K) g.1 =
        algebraMap K (RatF (Fin 8) K) (gdet g) * toRat d'.B /
          (algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat d'.A + algebraMap K (RatF (Fin 8) K) g.2.2.2 * toRat d'.B) := by
      simp only [gdet, map_sub, map_mul]
      rw [eq_div_iff hBg', add_mul, mul_assoc, div_mul_cancel₀ _ hBg']; ring
    rw [hnum_calc, hden_calc, div_div_div_cancel_right₀ hBg', mul_div_mul_left _ _ hdg]
  -- Helper: `revEmb (mobEmb hh (toRat (X s))) = mobRat8 h (toRat (X (Fin.rev s)))`!
  have hrev_mob : ∀ s : Fin 8, revEmb (mobEmb hh (toRat (X s))) = mobRat8 h (toRat (X (Fin.rev s))) := fun s ↦ by
    rw [mobEmb_toRat, aeval_X, mobCoord8, map_div₀, map_add, map_add, map_mul, map_mul,
      hrev_K, hrev_K, hrev_K, hrev_K, hrev_toRat, rename_X]; rfl
  have hrev_mobRat : ∀ (u : K × K × K × K) (f : RatF (Fin 8) K),
      revEmb (mobEmb hh (mobRat8 u f)) = mobRat8 u (revEmb (mobEmb hh f)) := fun u f ↦ by
    simp only [mobRat8, map_div₀, map_add, map_mul, mobEmb_algebraMap, hrev_K]
  -- Helper: composition of two Möbius maps `mobRat8 γ₀ (mobRat8 h t) = mobRat8 (gmul γ₀ h) t`!
  have hmob_comp : ∀ (u : K × K × K × K) (s : Fin 8), gdet u ≠ 0 →
      mobRat8 u (mobRat8 h (toRat (X s))) = mobRat8 (gmul u h) (toRat (X s)) := fun u s hu ↦ by
    have hd1 := mobDen8_ne_zero hh s
    simp only [mobRat8, gmul, map_add, map_mul]
    have hnum : algebraMap K (RatF (Fin 8) K) u.1 *
        ((algebraMap K (RatF (Fin 8) K) h.1 * toRat (X s) + algebraMap K (RatF (Fin 8) K) h.2.1) /
         (algebraMap K (RatF (Fin 8) K) h.2.2.1 * toRat (X s) + algebraMap K (RatF (Fin 8) K) h.2.2.2)) +
        algebraMap K (RatF (Fin 8) K) u.2.1 =
        ((algebraMap K (RatF (Fin 8) K) u.1 * algebraMap K (RatF (Fin 8) K) h.1 +
          algebraMap K (RatF (Fin 8) K) u.2.1 * algebraMap K (RatF (Fin 8) K) h.2.2.1) * toRat (X s) +
         (algebraMap K (RatF (Fin 8) K) u.1 * algebraMap K (RatF (Fin 8) K) h.2.1 +
          algebraMap K (RatF (Fin 8) K) u.2.1 * algebraMap K (RatF (Fin 8) K) h.2.2.2)) /
        (algebraMap K (RatF (Fin 8) K) h.2.2.1 * toRat (X s) + algebraMap K (RatF (Fin 8) K) h.2.2.2) := by
      rw [eq_div_iff hd1, add_mul, mul_assoc, div_mul_cancel₀ _ hd1]; ring
    have hden : algebraMap K (RatF (Fin 8) K) u.2.2.1 *
        ((algebraMap K (RatF (Fin 8) K) h.1 * toRat (X s) + algebraMap K (RatF (Fin 8) K) h.2.1) /
         (algebraMap K (RatF (Fin 8) K) h.2.2.1 * toRat (X s) + algebraMap K (RatF (Fin 8) K) h.2.2.2)) +
        algebraMap K (RatF (Fin 8) K) u.2.2.2 =
        ((algebraMap K (RatF (Fin 8) K) u.2.2.1 * algebraMap K (RatF (Fin 8) K) h.1 +
          algebraMap K (RatF (Fin 8) K) u.2.2.2 * algebraMap K (RatF (Fin 8) K) h.2.2.1) * toRat (X s) +
         (algebraMap K (RatF (Fin 8) K) u.2.2.1 * algebraMap K (RatF (Fin 8) K) h.2.1 +
          algebraMap K (RatF (Fin 8) K) u.2.2.2 * algebraMap K (RatF (Fin 8) K) h.2.2.2)) /
        (algebraMap K (RatF (Fin 8) K) h.2.2.1 * toRat (X s) + algebraMap K (RatF (Fin 8) K) h.2.2.2) := by
      rw [eq_div_iff hd1, add_mul, mul_assoc, div_mul_cancel₀ _ hd1]; ring
    rw [hnum, hden, div_div_div_cancel_right₀ hd1]
  have htoC : ∀ c : K, toRat (C c : MvPolynomial (Fin 8) K) = algebraMap K (RatF (Fin 8) K) c := fun _ ↦ rfl
  rcases hnorm with hnorm1 | hnormX
  · obtain ⟨hW45', hW56', hH45'⟩ := hqn.1 hnorm1
    obtain ⟨g, hg, hA1 | hA2⟩ := altNormalForm_of_quad_one d' hirr' hvars' hW45' hW56' hH45'
    · obtain ⟨a₁, a₀, c₁, c₀, lam₇, hdet_ac, hlam₇, hAg, hBg⟩ := hA1
      let γ₀ : K × K × K × K := (a₁, a₀, c₁, c₀)
      have hγ₀ : gdet γ₀ ≠ 0 := hdet_ac
      refine ⟨gadj g, h, gmul γ₀ h, by simpa [gadj, gdet, mul_comm] using hg, hh,
        by rw [gdet_gmul]; exact mul_ne_zero hγ₀ hh, Or.inl ⟨lam₇, hlam₇, ?_⟩⟩
      rw [hPsi_rev, hPhi_back, hgl2_back g hg, hrev_mobRat]
      congr 1
      have hPhi_g : (d'.gl2Change g).Phi =
          mobRat8 γ₀ (toRat (X 0)) + algebraMap K (RatF (Fin 8) K) lam₇ * (toRat (X 4) - toRat (X 5) + toRat (X 6)) := by
        have hBg_ne : toRat (d'.gl2Change g).B ≠ 0 := toRat_ne_zero_iff.mpr
          ((d'.gl2Change g).B_ne_zero (irreducible_C_mul hirr' hg) (by rw [vars_C_mul_eq hg]; exact hvars'))
        rw [hBg] at hBg_ne
        rw [ParityPencilData.Phi, hAg, hBg]
        simp only [mobRat8, γ₀, toRat_add, toRat_sub, toRat_mul, htoC] at hBg_ne ⊢
        rw [add_div, mul_right_comm, mul_div_cancel_right₀ _ hBg_ne]
      rw [hPhi_g]
      simp only [map_add, map_sub, map_mul, mobEmb_algebraMap, hrev_K, hrev_mobRat, hrev_mob]
      rw [show Fin.rev (0 : Fin 8) = 7 from rfl, show Fin.rev (4 : Fin 8) = 3 from rfl,
        show Fin.rev (5 : Fin 8) = 2 from rfl, show Fin.rev (6 : Fin 8) = 1 from rfl, hmob_comp γ₀ 7 hγ₀]
      ring
    · obtain ⟨a₁, a₀, c₁, c₀, t₇, hdet_ac, hAg, hBg⟩ := hA2
      let γ₀ : K × K × K × K := (a₁, a₀, c₁, c₀)
      have hγ₀ : gdet γ₀ ≠ 0 := hdet_ac
      refine ⟨gadj g, h, gmul γ₀ h, by simpa [gadj, gdet, mul_comm] using hg, hh,
        by rw [gdet_gmul]; exact mul_ne_zero hγ₀ hh, Or.inr (Or.inl ⟨t₇, ?_⟩)⟩
      rw [hPsi_rev, hPhi_back, hgl2_back g hg, hrev_mobRat]
      congr 1
      have hPhi_g : (d'.gl2Change g).Phi =
          mobRat8 γ₀ (toRat (X 0)) * (toRat (X 4) - toRat (X 5) + toRat (X 6) + algebraMap K (RatF (Fin 8) K) t₇) := by
        rw [ParityPencilData.Phi, hAg, hBg]
        simp only [mobRat8, γ₀, toRat_add, toRat_sub, toRat_mul, htoC]; ring
      rw [hPhi_g]
      simp only [map_add, map_sub, map_mul, mobEmb_algebraMap, hrev_K, hrev_mobRat, hrev_mob]
      rw [show Fin.rev (0 : Fin 8) = 7 from rfl, show Fin.rev (4 : Fin 8) = 3 from rfl,
        show Fin.rev (5 : Fin 8) = 2 from rfl, show Fin.rev (6 : Fin 8) = 1 from rfl, hmob_comp γ₀ 7 hγ₀]
      ring
  · obtain ⟨hW45', hW56', hH45'⟩ := hqn.2 hnormX
    obtain ⟨g, hg, a₁, a₀, c₁, c₀, hdet_ac, hAg, hBg⟩ :=
      altNormalForm_of_quad_X d' hirr' hvars' hW45' hW56' hH45'
    let γ₀ : K × K × K × K := (a₁, a₀, c₁, c₀)
    have hγ₀ : gdet γ₀ ≠ 0 := hdet_ac
    refine ⟨gadj g, h, gmul γ₀ h, by simpa [gadj, gdet, mul_comm] using hg, hh,
      by rw [gdet_gmul]; exact mul_ne_zero hγ₀ hh, Or.inr (Or.inr ?_)⟩
    rw [hPsi_rev, hPhi_back, hgl2_back g hg, hrev_mobRat]
    congr 1
    have hPhi_g : (d'.gl2Change g).Phi =
        mobRat8 γ₀ (toRat (X 0)) * (toRat (X 4) * toRat (X 6) / toRat (X 5)) := by
      rw [ParityPencilData.Phi, hAg, hBg]
      simp only [mobRat8, γ₀, toRat_add, toRat_mul, htoC]; rw [mul_div_mul_comm]
    rw [hPhi_g]
    simp only [map_div₀, map_mul, hrev_mobRat, hrev_mob]
    rw [show Fin.rev (0 : Fin 8) = 7 from rfl, show Fin.rev (4 : Fin 8) = 3 from rfl,
      show Fin.rev (5 : Fin 8) = 2 from rfl, show Fin.rev (6 : Fin 8) = 1 from rfl, hmob_comp γ₀ 7 hγ₀]
    ring

end

end IntegrableSystems.CubeType.O2Direct
