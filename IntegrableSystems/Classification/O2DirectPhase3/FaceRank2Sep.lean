module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceRank2SingleCube

/-!
# Phase 3 (`FaceRank2Sep`): Single-Cube Slope Separation for `Face12RankLE2` and `Face13RankLE2`

Uses the single-cube embedding (`FaceRank2SingleCube`) to derive the exact multiplicative slope
decompositions purely in `RatF (Fin 4) K` from the 4-cube slope identities:

1. **`face12_slope_dichotomy`**: on `Face12RankLE2`, EITHER:
   * **(Case 1)** `p / q` is free of `(u₂, u₃)` AND `r` is free of `(u₀, u₁)`, OR
   * **(Case 2)** `slope4 1 a b = algebraMap K _ k * F / rat4Swap σ0123 F` for a nonzero `k : K`
     and a nonzero `F : RatF (Fin 4) K` free of `(u₂, u₃)`.
2. **`face13_slope_sep`**: on `Face13RankLE2`, BOTH:
   * `slope4 1 a b = algebraMap K _ k * F / rat4Swap σ0123 F` (`F` free of `(u₂, u₃)`), AND
   * `slope4 2 a b = algebraMap K _ m * A / rat4Swap σ0213 A` (`A` free of `(u₁, u₃)`)
   ALWAYS hold simultaneously!

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. Coordinate Permutations on `RatF (Fin 4) K` and Evaluation Homomorphisms -/

/-- Swap `(0, 1) ↔ (2, 3)` on `Fin 4`. -/
def σ0123 : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)

/-- Swap `(0, 2) ↔ (1, 3)` on `Fin 4`. -/
def σ0213 : Equiv.Perm (Fin 4) := (Equiv.swap 0 1).trans (Equiv.swap 2 3)

/-- Lift a permutation `σ : Equiv.Perm (Fin 4)` to a `K`-algebra automorphism of `RatF (Fin 4) K`. -/
def rat4Swap (σ : Equiv.Perm (Fin 4)) : RatF (Fin 4) K →ₐ[K] RatF (Fin 4) K :=
  IsFractionRing.liftAlgHom
    (g := (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) (RatF (Fin 4) K)).comp (rename σ))
    (fun _ _ hpq ↦ rename_injective σ σ.injective (toRat_injective hpq))

theorem rat4Swap_toRat (σ : Equiv.Perm (Fin 4)) (q : MvPolynomial (Fin 4) K) :
    rat4Swap σ (toRat q) = toRat (rename σ q) := by
  unfold rat4Swap
  exact IsFractionRing.lift_algebraMap (fun _ _ h ↦ rename_injective σ σ.injective (toRat_injective h)) q

theorem rat4Swap_injective (σ : Equiv.Perm (Fin 4)) : Function.Injective (rat4Swap (K := K) σ) :=
  (rat4Swap σ).toRingHom.injective

theorem pderivFrac_rat4Swap (σ : Equiv.Perm (Fin 4)) (j : Fin 4) (f : RatF (Fin 4) K) :
    pderivFrac j (rat4Swap σ f) = rat4Swap σ (pderivFrac (σ.symm j) f) := by
  obtain ⟨num, den, hden0, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 4) K) f
  have hden_ne : den ≠ 0 := nonZeroDivisors.ne_zero hden0
  have hren_den : rename σ den ≠ 0 := fun h0 ↦ hden_ne (rename_injective σ σ.injective (h0.trans (map_zero _).symm))
  have hpd_ren : ∀ (q : MvPolynomial (Fin 4) K), pderiv j (rename σ q) = rename σ (pderiv (σ.symm j) q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => simp
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | mul_X a i ih =>
      rw [map_mul, Derivation.leibniz, ih, rename_X, pderiv_X, Pi.single_apply,
        Derivation.leibniz, map_add]
      simp only [smul_eq_mul, map_mul, rename_X, pderiv_X, Pi.single_apply]
      by_cases hij : σ i = j
      · have his : i = σ.symm j := by rw [← hij, Equiv.symm_apply_apply]
        simp [hij, his]
      · have his : i ≠ σ.symm j := fun h ↦ hij (by rw [h, Equiv.apply_symm_apply])
        simp [hij, his]
  change pderivFrac j (rat4Swap σ (toRat num / toRat den)) = rat4Swap σ (pderivFrac (σ.symm j) (toRat num / toRat den))
  rw [map_div₀, rat4Swap_toRat, rat4Swap_toRat, pderivFrac_div_toRat j _ _ hren_den,
    pderivFrac_div_toRat (σ.symm j) num den hden_ne, hpd_ren num, hpd_ren den]
  simp only [map_div₀, map_sub, map_mul, map_pow, rat4Swap_toRat]

/-- Commutativity of mixed logarithmic derivatives in `RatF (Fin 4) K`! -/
theorem pderivFrac_log_comm (i j : Fin 4) (f : RatF (Fin 4) K) :
    pderivFrac i (pderivFrac j f / f) = pderivFrac j (pderivFrac i f / f) := by
  rw [pderivFrac_div, pderivFrac_div, pderivFrac_comm i j f]
  ring

/-- Evaluate a rational function `f ∈ RatF (Fin 4) K` at a 4-tuple `v : Fin 4 → RatF (Fin 7) K`
given an injectivity proof for `aeval v`. -/
def liftEval4to7 (v : Fin 4 → RatF (Fin 7) K)
    (hinj : Function.Injective (aeval (R := K) v).toRingHom) :
    RatF (Fin 4) K →ₐ[K] RatF (Fin 7) K :=
  IsFractionRing.liftAlgHom (g := aeval (R := K) v) hinj

theorem liftEval4to7_toRat (v : Fin 4 → RatF (Fin 7) K)
    (hinj : Function.Injective (aeval (R := K) v).toRingHom) (q : MvPolynomial (Fin 4) K) :
    liftEval4to7 v hinj (toRat q) = aeval v q :=
  IsFractionRing.lift_algebraMap hinj q

theorem liftEval4to7_injective (v : Fin 4 → RatF (Fin 7) K)
    (hinj : Function.Injective (aeval (R := K) v).toRingHom) :
    Function.Injective (liftEval4to7 v hinj) :=
  (liftEval4to7 v hinj).toRingHom.injective

theorem liftEval4to7_rat4Swap (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → RatF (Fin 7) K)
    (hinj : Function.Injective (aeval (R := K) v).toRingHom)
    (hinjσ : Function.Injective (aeval (R := K) (v ∘ σ)).toRingHom)
    (f : RatF (Fin 4) K) :
    liftEval4to7 v hinj (rat4Swap σ f) = liftEval4to7 (v ∘ σ) hinjσ f := by
  obtain ⟨num, den, hden0, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 4) K) f
  change liftEval4to7 v hinj (rat4Swap σ (toRat num / toRat den)) =
    liftEval4to7 (v ∘ σ) hinjσ (toRat num / toRat den)
  rw [map_div₀, map_div₀, map_div₀, rat4Swap_toRat, rat4Swap_toRat,
    liftEval4to7_toRat, liftEval4to7_toRat, liftEval4to7_toRat, liftEval4to7_toRat]
  have hcomp : ∀ q : MvPolynomial (Fin 4) K, aeval v (rename σ q) = aeval (v ∘ σ) q := fun q ↦ by
    induction q using MvPolynomial.induction_on with
    | C r => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a j ih => rw [map_mul, map_mul, map_mul, ih, rename_X, aeval_X, aeval_X]; rfl
  rw [hcomp num, hcomp den]

/-- Chain rule for `pderivFrac u (liftEval4to7 v hinj f)` in `RatF (Fin 7) K`! -/
theorem pderivFrac_liftEval4to7 (u : Fin 7) (v : Fin 4 → RatF (Fin 7) K)
    (hinj : Function.Injective (aeval (R := K) v).toRingHom) (f : RatF (Fin 4) K) :
    pderivFrac u (liftEval4to7 v hinj f) =
      ∑ j : Fin 4, liftEval4to7 v hinj (pderivFrac j f) * pderivFrac u (v j) := by
  obtain ⟨num, den, hden0, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 4) K) f
  have hden_ne : den ≠ 0 := nonZeroDivisors.ne_zero hden0
  change pderivFrac u (liftEval4to7 v hinj (toRat num / toRat den)) = _
  rw [map_div₀, liftEval4to7_toRat, liftEval4to7_toRat, pderivFrac_aeval_div7, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pderivFrac_div_toRat j num den hden_ne, ← toRat_mul, ← toRat_mul, ← toRat_sub,
    map_div₀, map_pow, liftEval4to7_toRat, liftEval4to7_toRat]
  change aeval v (wronsk4 j num den) * pderivFrac u (v j) / aeval v den ^ 2 =
    aeval v (wronsk4 j num den) / aeval v den ^ 2 * pderivFrac u (v j)
  ring

theorem aeval_singleCube_lo_injective {P : MvPolynomial (Fin 8) K}
    {emb : Fin 4 → Fin 8} (hinj : Function.Injective emb) (h7 : ∀ j : Fin 4, emb j ≠ 7) :
    Function.Injective (aeval (R := K) (fun j ↦ singleCubeCoord P (emb j))).toRingHom := by
  intro q1 q2 hq
  rw [← sub_eq_zero]
  by_contra hne
  exact aeval_singleCube_lo_ne_zero hinj h7 hne (by rw [map_sub]; exact sub_eq_zero.mpr hq)

theorem aeval_singleCube_hi_injective [CharZero K] {P : MvPolynomial (Fin 8) K}
    {emb : Fin 4 → Fin 8} (hinj : Function.Injective emb)
    (h3 : emb 3 = 7) (hlo : ∀ j : Fin 4, j ≠ 3 → emb j ≠ 7)
    (u : Fin 7) (hu_not : ∀ j : Fin 4, j ≠ 3 → emb j ≠ u.castSucc)
    (hy7_u : pderivFrac u (singleCubeCoord P 7) ≠ 0) :
    Function.Injective (aeval (R := K) (fun j ↦ singleCubeCoord P (emb j))).toRingHom := by
  intro q1 q2 hq
  rw [← sub_eq_zero]
  by_contra hne
  exact aeval_singleCube_hi_ne_zero hinj h3 hlo u hu_not hy7_u hne
    (by rw [map_sub]; exact sub_eq_zero.mpr hq)

theorem liftEval4to7_eq_of_vars [CharZero K]
    (v1 v2 : Fin 4 → RatF (Fin 7) K)
    (h1 : Function.Injective (aeval (R := K) v1).toRingHom)
    (h2 : Function.Injective (aeval (R := K) v2).toRingHom)
    (S : Finset (Fin 4)) {f : RatF (Fin 4) K}
    (hfree : ∀ j : Fin 4, j ∉ S → pderivFrac j f = 0)
    (hagree : ∀ j ∈ S, v1 j = v2 j) :
    liftEval4to7 v1 h1 f = liftEval4to7 v2 h2 f := by
  obtain ⟨nf, df, -, -, hnfv, hdfv, hfeq⟩ :=
    exists_vars_subset_of_pderivFrac_eq_zero (S := S) (f := f) hfree
  rw [hfeq, map_div₀, map_div₀, liftEval4to7_toRat, liftEval4to7_toRat,
    liftEval4to7_toRat, liftEval4to7_toRat]
  have hsame : ∀ r : MvPolynomial (Fin 4) K, r.vars ⊆ S → aeval v1 r = aeval v2 r := by
    intro r hr
    conv_lhs => rw [as_sum r, map_sum]
    conv_rhs => rw [as_sum r, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [aeval_monomial, aeval_monomial]; congr 1
    refine Finsupp.prod_congr fun j hj ↦ ?_
    rw [hagree j (hr ((mem_vars_iff_mem_support j).mpr ⟨m, hm, hj⟩))]
  rw [hsame nf hnfv, hsame df hdfv]

theorem liftEval4to7_rat4Swap_eq_of_one_var [CharZero K] {P : MvPolynomial (Fin 8) K}
    {e1 e2 : Fin 4 → Fin 8}
    {h1 : Function.Injective (aeval (R := K) (fun j ↦ singleCubeCoord P (e1 j))).toRingHom}
    {h2 : Function.Injective (aeval (R := K) (fun j ↦ singleCubeCoord P (e2 j))).toRingHom}
    (σ1 σ2 : Equiv.Perm (Fin 4)) (j0 : Fin 4) {f : RatF (Fin 4) K}
    (hfree : ∀ t : Fin 4, t ≠ j0 → pderivFrac t f = 0)
    (heq : e1 (σ1 j0) = e2 (σ2 j0)) :
    liftEval4to7 (fun j ↦ singleCubeCoord P (e1 j)) h1 (rat4Swap σ1 f) =
    liftEval4to7 (fun j ↦ singleCubeCoord P (e2 j)) h2 (rat4Swap σ2 f) := by
  have hcomp1 : Function.Injective (aeval (R := K) (fun j ↦ singleCubeCoord P (e1 (σ1 j)))).toRingHom := by
    intro p q hpq
    have : aeval (R := K) (fun j ↦ singleCubeCoord P (e1 j)) (rename σ1 p) =
        aeval (R := K) (fun j ↦ singleCubeCoord P (e1 j)) (rename σ1 q) := by
      rw [aeval_rename, aeval_rename]; exact hpq
    exact rename_injective σ1 σ1.injective (h1 this)
  have hcomp2 : Function.Injective (aeval (R := K) (fun j ↦ singleCubeCoord P (e2 (σ2 j)))).toRingHom := by
    intro p q hpq
    have : aeval (R := K) (fun j ↦ singleCubeCoord P (e2 j)) (rename σ2 p) =
        aeval (R := K) (fun j ↦ singleCubeCoord P (e2 j)) (rename σ2 q) := by
      rw [aeval_rename, aeval_rename]; exact hpq
    exact rename_injective σ2 σ2.injective (h2 this)
  rw [liftEval4to7_rat4Swap σ1 (fun j ↦ singleCubeCoord P (e1 j)) h1 hcomp1 f,
      liftEval4to7_rat4Swap σ2 (fun j ↦ singleCubeCoord P (e2 j)) h2 hcomp2 f]
  exact liftEval4to7_eq_of_vars _ _ _ _ {j0}
    (fun t ht ↦ hfree t (by simpa using ht))
    (fun t ht ↦ by rw [Finset.mem_singleton.mp ht]; exact congrArg (singleCubeCoord P) heq)

theorem pderivFrac_singleCubeCoord_raw (P : MvPolynomial (Fin 8) K) (u : Fin 7) (s : Fin 8) (hs : s ≠ 7) :
    pderivFrac u (singleCubeCoord P s) = if s = u.castSucc then 1 else 0 := by
  have hlt : s.val < 7 := by omega
  rw [show singleCubeCoord P s = toRat (X ⟨s.val, hlt⟩) by simp [singleCubeCoord, hlt],
    pderivFrac_toRat, pderiv_X, Pi.single_apply]
  by_cases hsu : s = u.castSucc
  · have heq : (⟨s.val, hlt⟩ : Fin 7) = u := Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) hsu)
    simp [hsu, heq, toRat_one]
  · have hne : (⟨s.val, hlt⟩ : Fin 7) ≠ u := fun h ↦
      hsu (Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h))
    simp [hsu, hne, toRat_zero]

theorem vecField_log_eq_of_mul_eq (u1 u2 : Fin 7) (lam : RatF (Fin 7) K)
    {A B C D : RatF (Fin 7) K} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (heq : A * B = C * D) :
    (pderivFrac u1 A / A - lam * (pderivFrac u2 A / A)) +
      (pderivFrac u1 B / B - lam * (pderivFrac u2 B / B)) =
    (pderivFrac u1 C / C - lam * (pderivFrac u2 C / C)) +
      (pderivFrac u1 D / D - lam * (pderivFrac u2 D / D)) := by
  have hlog : ∀ u : Fin 7, pderivFrac u A / A + pderivFrac u B / B =
      pderivFrac u C / C + pderivFrac u D / D := fun u ↦ by
    have hpd := congrArg (pderivFrac u) heq
    rw [pderivFrac_mul, pderivFrac_mul] at hpd
    have h1 : (pderivFrac u A * B + A * pderivFrac u B) / (A * B) =
        (pderivFrac u C * D + C * pderivFrac u D) / (C * D) := by rw [hpd, heq]
    have hL : (pderivFrac u A * B + A * pderivFrac u B) / (A * B) =
        pderivFrac u A / A + pderivFrac u B / B := by field_simp
    have hR : (pderivFrac u C * D + C * pderivFrac u D) / (C * D) =
        pderivFrac u C / C + pderivFrac u D / D := by field_simp
    rw [← hL, ← hR]; exact h1
  linear_combination hlog u1 - lam * hlog u2

theorem pderivFrac_div_self_liftEval4to7 (u : Fin 7) (v : Fin 4 → RatF (Fin 7) K)
    (hinj : Function.Injective (aeval (R := K) v).toRingHom) {f : RatF (Fin 4) K} (hf0 : f ≠ 0) :
    pderivFrac u (liftEval4to7 v hinj f) / liftEval4to7 v hinj f =
      ∑ j : Fin 4, liftEval4to7 v hinj (pderivFrac j f / f) * pderivFrac u (v j) := by
  rw [pderivFrac_liftEval4to7, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_div₀]; ring

theorem liftEval4to7_slope4 (v : Fin 4 → RatF (Fin 7) K)
    (hinj : Function.Injective (aeval (R := K) v).toRingHom)
    (a b : MvPolynomial (Fin 4) K) (j : Fin 4) :
    liftEval4to7 v hinj (slope4 j a b) = aeval v (wronsk4 j a b) / aeval v (wronsk4 3 a b) := by
  unfold slope4; rw [map_div₀, liftEval4to7_toRat, liftEval4to7_toRat]

/-- Helper: if `F, G : RatF (Fin 4) K` (`F` free of `(j0, j1)`, `G` free of `(i0, i1)`) satisfy
`ev(e1 ∘ σ) F * ev(e1) G = ev(e2 ∘ σ) F * ev(e2) G` where `σ` swaps `{i0, i1} ↔ {j0, j1}` and
`{e1 j0, e1 j1}` is disjoint from `{e2 j0, e2 j1}`, then `rat4Swap σ F * G = algebraMap K _ k`! -/
theorem swap_mul_eq_const_of_disjoint_eval [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (i0 i1 j0 j1 : Fin 4) (hi01 : i0 ≠ i1) (hj01 : j0 ≠ j1)
    (hi0j0 : i0 ≠ j0) (hi0j1 : i0 ≠ j1) (hi1j0 : i1 ≠ j0) (hi1j1 : i1 ≠ j1)
    (σ : Equiv.Perm (Fin 4)) (hσj0 : σ.symm i0 = j0) (hσj1 : σ.symm i1 = j1)
    {F G : RatF (Fin 4) K} (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hFj0 : pderivFrac j0 F = 0) (hFj1 : pderivFrac j1 F = 0)
    (hGi0 : pderivFrac i0 G = 0) (hGi1 : pderivFrac i1 G = 0)
    {e1 e2 : Fin 4 → Fin 8}
    (he1_inj : Function.Injective e1) (he1_7 : ∀ t, e1 t ≠ 7)
    (he2_inj : Function.Injective e2) (he2_7 : ∀ t, e2 t ≠ 7)
    (hdisj : e1 j0 ≠ e2 j0 ∧ e1 j0 ≠ e2 j1 ∧ e1 j1 ≠ e2 j0 ∧ e1 j1 ≠ e2 j1)
    (heq : liftEval4to7 (fun t ↦ singleCubeCoord P (e1 (σ t)))
             (aeval_singleCube_lo_injective (he1_inj.comp σ.injective) (fun t ↦ he1_7 (σ t))) F *
           liftEval4to7 (fun t ↦ singleCubeCoord P (e1 t))
             (aeval_singleCube_lo_injective he1_inj he1_7) G =
           liftEval4to7 (fun t ↦ singleCubeCoord P (e2 (σ t)))
             (aeval_singleCube_lo_injective (he2_inj.comp σ.injective) (fun t ↦ he2_7 (σ t))) F *
           liftEval4to7 (fun t ↦ singleCubeCoord P (e2 t))
             (aeval_singleCube_lo_injective he2_inj he2_7) G) :
    ∃ k : K, k ≠ 0 ∧ rat4Swap σ F * G = algebraMap K (RatF (Fin 4) K) k := by
  set H := rat4Swap σ F * G
  have hH0 : H ≠ 0 := mul_ne_zero (fun h0 ↦ hF0 (rat4Swap_injective σ (h0.trans (map_zero _).symm))) hG0
  have hprod_eq : liftEval4to7 (fun t ↦ singleCubeCoord P (e1 t))
        (aeval_singleCube_lo_injective he1_inj he1_7) H =
      liftEval4to7 (fun t ↦ singleCubeCoord P (e2 t))
        (aeval_singleCube_lo_injective he2_inj he2_7) H := by
    dsimp only [H]
    rw [map_mul, map_mul,
      liftEval4to7_rat4Swap σ (fun t ↦ singleCubeCoord P (e1 t)) _
        (aeval_singleCube_lo_injective (he1_inj.comp σ.injective) (fun t ↦ he1_7 (σ t))) F,
      liftEval4to7_rat4Swap σ (fun t ↦ singleCubeCoord P (e2 t)) _
        (aeval_singleCube_lo_injective (he2_inj.comp σ.injective) (fun t ↦ he2_7 (σ t))) F]
    exact heq
  have hHi0 : pderivFrac i0 H = 0 := by
    dsimp only [H]; rw [pderivFrac_mul, pderivFrac_rat4Swap, hσj0, hFj0, map_zero, hGi0]; ring
  have hHi1 : pderivFrac i1 H = 0 := by
    dsimp only [H]; rw [pderivFrac_mul, pderivFrac_rat4Swap, hσj1, hFj1, map_zero, hGi1]; ring
  have hall4 : ∀ t : Fin 4, t = i0 ∨ t = i1 ∨ t = j0 ∨ t = j1 := by
    intro t
    have hcard : ({i0, i1, j0, j1} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp [hj01]
      · simp [hi1j0, hi1j1]
      · simp [hi01, hi0j0, hi0j1]
    have huniv : ({i0, i1, j0, j1} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [hcard])
    have hmem : t ∈ ({i0, i1, j0, j1} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ t
    simpa using hmem
  have hkill_j : ∀ (jt : Fin 4), jt = j0 ∨ jt = j1 → pderivFrac jt H = 0 := by
    intro jt hjt
    have hlt : (e1 jt).val < 7 := by have := he1_7 jt; omega
    let u : Fin 7 := ⟨(e1 jt).val, hlt⟩
    have hu_cast : u.castSucc = e1 jt := Fin.ext rfl
    have hpd := congrArg (pderivFrac u) hprod_eq
    rw [pderivFrac_liftEval4to7, pderivFrac_liftEval4to7] at hpd
    have hR0 : (∑ t : Fin 4, liftEval4to7 (fun s ↦ singleCubeCoord P (e2 s))
        (aeval_singleCube_lo_injective he2_inj he2_7) (pderivFrac t H) *
        pderivFrac u (singleCubeCoord P (e2 t))) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rcases hall4 t with ht | ht | ht | ht
      · rw [ht, hHi0, map_zero, zero_mul]
      · rw [ht, hHi1, map_zero, zero_mul]
      · have hne : e2 t ≠ u.castSucc := by
          rw [ht, hu_cast]; rcases hjt with rfl | rfl
          · exact hdisj.1.symm
          · exact hdisj.2.2.1.symm
        rw [pderivFrac_singleCubeCoord_raw P u (e2 t) (he2_7 t), if_neg hne, mul_zero]
      · have hne : e2 t ≠ u.castSucc := by
          rw [ht, hu_cast]; rcases hjt with rfl | rfl
          · exact hdisj.2.1.symm
          · exact hdisj.2.2.2.symm
        rw [pderivFrac_singleCubeCoord_raw P u (e2 t) (he2_7 t), if_neg hne, mul_zero]
    have hL : (∑ t : Fin 4, liftEval4to7 (fun s ↦ singleCubeCoord P (e1 s))
        (aeval_singleCube_lo_injective he1_inj he1_7) (pderivFrac t H) *
        pderivFrac u (singleCubeCoord P (e1 t))) =
        liftEval4to7 (fun s ↦ singleCubeCoord P (e1 s))
          (aeval_singleCube_lo_injective he1_inj he1_7) (pderivFrac jt H) := by
      rw [Finset.sum_eq_single jt]
      · rw [pderivFrac_singleCubeCoord_raw P u (e1 jt) (he1_7 jt), if_pos hu_cast.symm, mul_one]
      · intro t _ hne_t
        have hne_e : e1 t ≠ u.castSucc := fun h ↦ hne_t (he1_inj (h.trans hu_cast))
        rw [pderivFrac_singleCubeCoord_raw P u (e1 t) (he1_7 t), if_neg hne_e, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ jt) hnot
    rw [hL, hR0] at hpd
    exact liftEval4to7_injective _ _ (hpd.trans (map_zero _).symm)
  have hall_pd : ∀ t : Fin 4, pderivFrac t H = 0 := fun t ↦ by
    rcases hall4 t with ht | ht | ht | ht
    · rw [ht]; exact hHi0
    · rw [ht]; exact hHi1
    · rw [ht]; exact hkill_j j0 (Or.inl rfl)
    · rw [ht]; exact hkill_j j1 (Or.inr rfl)
  obtain ⟨k, hk⟩ := exists_eq_algebraMap_of_pderivFrac_eq_zero hall_pd
  have hk0 : k ≠ 0 := fun h0 ↦ hH0 (by rw [hk, h0, map_zero])
  exact ⟨k, hk0, hk⟩

/-- Helper: if `h : RatF (Fin 4) K` (`h ≠ 0`) is free of `(i0, i1)`, and on `singleCubeCoord P`
satisfies `ev(U1) h * ev(L1) h = ev(U2) h * ev(L2) h` where `L1, L2` agree on slot `j0`,
`U1, U2` have slot `j1 = 7` and slot `j0 = L1 j1, L2 j1` (distinct!), and `u_mv : Fin 7`
kills `L1, L2` and `U1 j0, U2 j0` while moving `y_7`, then `h = k * f / rat4Swap σ f` where `f`
depends ONLY on `j0`! -/
theorem sep_2var_of_quad_eq [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (i0 i1 j0 j1 : Fin 4) (hi01 : i0 ≠ i1) (hj01 : j0 ≠ j1)
    (hi0j0 : i0 ≠ j0) (hi0j1 : i0 ≠ j1) (hi1j0 : i1 ≠ j0) (hi1j1 : i1 ≠ j1)
    (σ : Equiv.Perm (Fin 4)) (hσ0 : σ j0 = j1) (hσ1 : σ j1 = j0)
    {h : RatF (Fin 4) K} (hh0 : h ≠ 0)
    (hhi0 : pderivFrac i0 h = 0) (hhi1 : pderivFrac i1 h = 0)
    {eL1 eL2 eU1 eU2 : Fin 4 → Fin 8}
    (hL1_inj : Function.Injective eL1) (hL1_7 : ∀ t, eL1 t ≠ 7)
    (hL2_inj : Function.Injective eL2) (hL2_7 : ∀ t, eL2 t ≠ 7)
    (hU1_inj : Function.Injective eU1) (hU1_3 : eU1 3 = 7) (hU1_lo : ∀ t, t ≠ 3 → eU1 t ≠ 7)
    (hU2_inj : Function.Injective eU2) (hU2_3 : eU2 3 = 7) (hU2_lo : ∀ t, t ≠ 3 → eU2 t ≠ 7)
    (hj1_3 : j1 = 3)
    (hU1_j0 : eU1 j0 = eL1 j1) (hU2_j0 : eU2 j0 = eL2 j1)
    (hL12_j0 : eL1 j0 = eL2 j0) (hL12_j1 : eL1 j1 ≠ eL2 j1)
    (u_mv : Fin 7)
    (hu_L1 : eL1 j0 ≠ u_mv.castSucc ∧ eL1 j1 ≠ u_mv.castSucc)
    (hu_L2 : eL2 j0 ≠ u_mv.castSucc ∧ eL2 j1 ≠ u_mv.castSucc)
    (hu_U1 : ∀ t, t ≠ 3 → eU1 t ≠ u_mv.castSucc) (hu_U2 : ∀ t, t ≠ 3 → eU2 t ≠ u_mv.castSucc)
    (hy7_u : pderivFrac u_mv (singleCubeCoord P 7) ≠ 0)
    {hinjU1 : Function.Injective (aeval (R := K) (fun t ↦ singleCubeCoord P (eU1 t))).toRingHom}
    {hinjL1 : Function.Injective (aeval (R := K) (fun t ↦ singleCubeCoord P (eL1 t))).toRingHom}
    {hinjU2 : Function.Injective (aeval (R := K) (fun t ↦ singleCubeCoord P (eU2 t))).toRingHom}
    {hinjL2 : Function.Injective (aeval (R := K) (fun t ↦ singleCubeCoord P (eL2 t))).toRingHom}
    (heq : liftEval4to7 (fun t ↦ singleCubeCoord P (eU1 t)) hinjU1 h *
           liftEval4to7 (fun t ↦ singleCubeCoord P (eL1 t)) hinjL1 h =
           liftEval4to7 (fun t ↦ singleCubeCoord P (eU2 t)) hinjU2 h *
           liftEval4to7 (fun t ↦ singleCubeCoord P (eL2 t)) hinjL2 h) :
    ∃ (k : K) (f : RatF (Fin 4) K),
      k ≠ 0 ∧ f ≠ 0 ∧ (∀ t : Fin 4, t ≠ j0 → pderivFrac t f = 0) ∧
      h = algebraMap K (RatF (Fin 4) K) k * f / rat4Swap σ f := by
  subst hj1_3
  have hall4 : ∀ t : Fin 4, t = i0 ∨ t = i1 ∨ t = j0 ∨ t = 3 := by
    intro t
    have hcard : ({i0, i1, j0, 3} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp [hj01]
      · simp [hi1j0, hi1j1]
      · simp [hi01, hi0j0, hi0j1]
    have huniv : ({i0, i1, j0, 3} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [hcard])
    have hmem : t ∈ ({i0, i1, j0, 3} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ t
    simpa using hmem
  let evL1 := liftEval4to7 (fun t ↦ singleCubeCoord P (eL1 t)) (aeval_singleCube_lo_injective hL1_inj hL1_7)
  let evL2 := liftEval4to7 (fun t ↦ singleCubeCoord P (eL2 t)) (aeval_singleCube_lo_injective hL2_inj hL2_7)
  let evU1 := liftEval4to7 (fun t ↦ singleCubeCoord P (eU1 t))
    (aeval_singleCube_hi_injective hU1_inj hU1_3 hU1_lo u_mv hu_U1 hy7_u)
  let evU2 := liftEval4to7 (fun t ↦ singleCubeCoord P (eU2 t))
    (aeval_singleCube_hi_injective hU2_inj hU2_3 hU2_lo u_mv hu_U2 hy7_u)
  have heq : evU1 h * evL1 h = evU2 h * evL2 h := heq
  have hne : ∀ (ev : RatF (Fin 4) K →ₐ[K] RatF (Fin 7) K), Function.Injective ev → ev h ≠ 0 :=
    fun ev hi h0 ↦ hh0 (hi (h0.trans (map_zero _).symm))
  have hlog := vecField_log_eq_of_mul_eq u_mv u_mv 0
    (hne evU1 (liftEval4to7_injective _ _)) (hne evL1 (liftEval4to7_injective _ _))
    (hne evU2 (liftEval4to7_injective _ _)) (hne evL2 (liftEval4to7_injective _ _)) heq
  simp only [zero_mul, sub_zero] at hlog
  have hkill_L : ∀ (e : Fin 4 → Fin 8) (he_inj : Function.Injective e) (he7 : ∀ t, e t ≠ 7),
      e j0 ≠ u_mv.castSucc → e 3 ≠ u_mv.castSucc →
      pderivFrac u_mv (liftEval4to7 (fun t ↦ singleCubeCoord P (e t))
        (aeval_singleCube_lo_injective he_inj he7) h) = 0 := by
    intro e he_inj he7 hj0u h3u
    rw [pderivFrac_liftEval4to7]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rcases hall4 t with ht | ht | ht | ht
    · rw [ht, hhi0, map_zero, zero_mul]
    · rw [ht, hhi1, map_zero, zero_mul]
    · rw [ht, pderivFrac_singleCubeCoord_raw P u_mv (e j0) (he7 j0), if_neg hj0u, mul_zero]
    · rw [ht, pderivFrac_singleCubeCoord_raw P u_mv (e 3) (he7 3), if_neg h3u, mul_zero]
  have hpd_U : ∀ (e : Fin 4 → Fin 8) (he_inj : Function.Injective e) (he3 : e 3 = 7)
      (helo : ∀ t, t ≠ 3 → e t ≠ 7) (hu_e : ∀ t, t ≠ 3 → e t ≠ u_mv.castSucc),
      pderivFrac u_mv (liftEval4to7 (fun t ↦ singleCubeCoord P (e t))
        (aeval_singleCube_hi_injective he_inj he3 helo u_mv hu_e hy7_u) h) /
      liftEval4to7 (fun t ↦ singleCubeCoord P (e t))
        (aeval_singleCube_hi_injective he_inj he3 helo u_mv hu_e hy7_u) h =
      liftEval4to7 (fun t ↦ singleCubeCoord P (e t))
        (aeval_singleCube_hi_injective he_inj he3 helo u_mv hu_e hy7_u) (pderivFrac 3 h / h) *
        pderivFrac u_mv (singleCubeCoord P 7) := by
    intro e he_inj he3 helo hu_e
    rw [pderivFrac_div_self_liftEval4to7 u_mv _ _ hh0, Finset.sum_eq_single 3]
    · rw [he3]
    · intro t _ ht3
      rw [pderivFrac_singleCubeCoord_raw P u_mv (e t) (helo t ht3), if_neg (hu_e t ht3), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ 3) hnot
  rw [hkill_L eL1 hL1_inj hL1_7 hu_L1.1 hu_L1.2, hkill_L eL2 hL2_inj hL2_7 hu_L2.1 hu_L2.2,
    zero_div, zero_div, add_zero, add_zero,
    hpd_U eU1 hU1_inj hU1_3 hU1_lo hu_U1, hpd_U eU2 hU2_inj hU2_3 hU2_lo hu_U2] at hlog
  have h3eq : evU1 (pderivFrac 3 h / h) = evU2 (pderivFrac 3 h / h) :=
    mul_right_cancel₀ hy7_u hlog
  -- Differentiate `h3eq` wrt `u1 := eU1 j0` (which kills `eU2 j0`, and moves `y_7`? Wait: `u1` MAY move `y_7`!).
  -- BETTER: `u_mv` moves `y_7` while fixing `eU1 j0, eU2 j0`! Look at `h3eq`: `pderivFrac 3 h / h` is free of `(i0, i1)`,
  -- and depends ONLY on `(j0, 3)`! Let `L := pderivFrac 3 h / h`.
  -- Differentiating `evU1 L = evU2 L` wrt `u1 := eU1 j0` (if `u1` moves `y_7`, combine with `u_mv` to kill `y_7`!!):
  -- `V := ∂_{u1} - (∂_{u1} y_7 / ∂_{u_mv} y_7) * ∂_{u_mv}` KILLS `y_7`, KILLS `eU2 j0`, AND MOVES ONLY `eU1 j0`!!
  have hlt1 : (eU1 j0).val < 7 := by have := hU1_lo j0 hj01; omega
  let u1 : Fin 7 := ⟨(eU1 j0).val, hlt1⟩
  have hu1_cast : u1.castSucc = eU1 j0 := Fin.ext rfl
  set lam : RatF (Fin 7) K := pderivFrac u1 (singleCubeCoord P 7) / pderivFrac u_mv (singleCubeCoord P 7)
  have hV_eq : (pderivFrac u1 (evU1 (pderivFrac 3 h / h)) - lam * pderivFrac u_mv (evU1 (pderivFrac 3 h / h))) =
               (pderivFrac u1 (evU2 (pderivFrac 3 h / h)) - lam * pderivFrac u_mv (evU2 (pderivFrac 3 h / h))) := by
    rw [h3eq]
  have hL_free : ∀ t ∈ ({i0, i1} : Finset (Fin 4)), pderivFrac t (pderivFrac 3 h / h) = 0 := by
    intro t ht
    have hht : pderivFrac t h = 0 := by
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact hhi0
      · rw [Finset.mem_singleton.mp ht']; exact hhi1
    rw [pderivFrac_div, pderivFrac_comm t 3 h, hht, pderivFrac_zero]; ring
  have hV_apply : ∀ (e : Fin 4 → Fin 8) (he_inj : Function.Injective e) (he3 : e 3 = 7)
      (helo : ∀ t, t ≠ 3 → e t ≠ 7) (hu_e : ∀ t, t ≠ 3 → e t ≠ u_mv.castSucc),
      pderivFrac u1 (liftEval4to7 (fun t ↦ singleCubeCoord P (e t))
        (aeval_singleCube_hi_injective he_inj he3 helo u_mv hu_e hy7_u) (pderivFrac 3 h / h)) -
      lam * pderivFrac u_mv (liftEval4to7 (fun t ↦ singleCubeCoord P (e t))
        (aeval_singleCube_hi_injective he_inj he3 helo u_mv hu_e hy7_u) (pderivFrac 3 h / h)) =
      liftEval4to7 (fun t ↦ singleCubeCoord P (e t))
        (aeval_singleCube_hi_injective he_inj he3 helo u_mv hu_e hy7_u)
        (pderivFrac j0 (pderivFrac 3 h / h)) * (if e j0 = u1.castSucc then 1 else 0) := by
    intro e he_inj he3 helo hu_e
    rw [pderivFrac_liftEval4to7 u1, pderivFrac_liftEval4to7 u_mv, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j0]
    · rw [pderivFrac_singleCubeCoord_raw P u1 (e j0) (helo j0 hj01),
        pderivFrac_singleCubeCoord_raw P u_mv (e j0) (helo j0 hj01), if_neg (hu_e j0 hj01),
        mul_zero, mul_zero, sub_zero]
    · intro t _ hne_t
      rcases hall4 t with ht | ht | ht | ht
      · rw [ht, hL_free i0 (by simp), map_zero, zero_mul, zero_mul, mul_zero, sub_zero]
      · rw [ht, hL_free i1 (by simp), map_zero, zero_mul, zero_mul, mul_zero, sub_zero]
      · exact absurd ht hne_t
      · rw [ht, he3]; dsimp only [lam]; field_simp; ring
    · intro hnot; exact absurd (Finset.mem_univ j0) hnot
  rw [hV_apply eU1 hU1_inj hU1_3 hU1_lo hu_U1, hV_apply eU2 hU2_inj hU2_3 hU2_lo hu_U2,
    if_pos hu1_cast.symm, mul_one,
    if_neg (by rw [hu1_cast, hU1_j0, hU2_j0]; exact hL12_j1.symm), mul_zero] at hV_eq
  have hlog_sep : pderivFrac j0 (pderivFrac 3 h / h) = 0 :=
    liftEval4to7_injective _ _ (hV_eq.trans (map_zero _).symm)
  obtain ⟨f, g, hf0, hg0, hf_free, hg_free, hfg⟩ :=
    sep_mul_2var_of_log_deriv_free i0 i1 j0 3 hi01 hi0j0 hi0j1 hi1j0 hi1j1 hj01 hh0 hhi0 hhi1 hlog_sep
  -- Plug `h = f * g` into `heq`: `evU1 f * evU1 g * (evL1 f * evL1 g) = evU2 f * evU2 g * (evL2 f * evL2 g)`!
  -- `evL1 f = evL2 f` (same slot `j0`!) and `evU1 g = evU2 g` (same slot `3 = 7`!)!
  have hL12_f : evL1 f = evL2 f :=
    liftEval4to7_eq_of_vars _ _ _ _ {j0} (fun t ht ↦ hf_free t (by simpa using ht))
      (fun t ht ↦ by rw [Finset.mem_singleton.mp ht, hL12_j0])
  have hU12_g : evU1 g = evU2 g :=
    liftEval4to7_eq_of_vars _ _ _ _ {3} (fun t ht ↦ hg_free t (by simpa using ht))
      (fun t ht ↦ by rw [Finset.mem_singleton.mp ht, hU1_3, hU2_3])
  have hfg_cancel : evU1 f * evL1 g = evU2 f * evL2 g := by
    rw [hfg, map_mul, map_mul, map_mul, map_mul, hL12_f, hU12_g] at heq
    have h1 : evL2 f ≠ 0 := fun h0 ↦ hf0 (liftEval4to7_injective _ _ (h0.trans (map_zero _).symm))
    have h2 : evU2 g ≠ 0 := fun h0 ↦ hg0 (liftEval4to7_injective _ _ (h0.trans (map_zero _).symm))
    refine mul_right_cancel₀ (mul_ne_zero h1 h2) ?_
    linear_combination heq
  -- Replace `evU1 f` by `ev(eL1 ∘ σ) f` (since `(eL1 ∘ σ) j0 = eL1 3 = eU1 j0`!) and `evU2 f` by `ev(eL2 ∘ σ) f`!
  have hU1_f : evU1 f = liftEval4to7 (fun t ↦ singleCubeCoord P (eL1 (σ t)))
      (aeval_singleCube_lo_injective (hL1_inj.comp σ.injective) (fun t ↦ hL1_7 (σ t))) f :=
    liftEval4to7_eq_of_vars _ _ _ _ {j0} (fun t ht ↦ hf_free t (by simpa using ht))
      (fun t ht ↦ by rw [Finset.mem_singleton.mp ht, hσ0, hU1_j0])
  have hU2_f : evU2 f = liftEval4to7 (fun t ↦ singleCubeCoord P (eL2 (σ t)))
      (aeval_singleCube_lo_injective (hL2_inj.comp σ.injective) (fun t ↦ hL2_7 (σ t))) f :=
    liftEval4to7_eq_of_vars _ _ _ _ {j0} (fun t ht ↦ hf_free t (by simpa using ht))
      (fun t ht ↦ by rw [Finset.mem_singleton.mp ht, hσ0, hU2_j0])
  rw [hU1_f, hU2_f] at hfg_cancel
  -- Now `evL1 (rat4Swap σ f * g) = evL2 (rat4Swap σ f * g)`, where `rat4Swap σ f * g` depends ONLY on slot `3`,
  -- and `eL1 3 ≠ eL2 3`! Differentiate wrt `eL1 3` -> `rat4Swap σ f * g = k` constant!
  set H := rat4Swap σ f * g
  have hH0 : H ≠ 0 := mul_ne_zero (fun h0 ↦ hf0 (rat4Swap_injective σ (h0.trans (map_zero _).symm))) hg0
  have hH_eq : evL1 H = evL2 H := by
    dsimp only [H, evL1, evL2]
    rw [map_mul, map_mul,
      liftEval4to7_rat4Swap σ (fun t ↦ singleCubeCoord P (eL1 t)) _
        (aeval_singleCube_lo_injective (hL1_inj.comp σ.injective) (fun t ↦ hL1_7 (σ t))) f,
      liftEval4to7_rat4Swap σ (fun t ↦ singleCubeCoord P (eL2 t)) _
        (aeval_singleCube_lo_injective (hL2_inj.comp σ.injective) (fun t ↦ hL2_7 (σ t))) f]
    exact hfg_cancel
  have hH_free : ∀ t : Fin 4, t ≠ 3 → pderivFrac t H = 0 := fun t ht3 ↦ by
    dsimp only [H]
    have hσt : σ.symm t ≠ j0 := fun h ↦ ht3 (by rw [← hσ0, ← h, Equiv.apply_symm_apply])
    rw [pderivFrac_mul, pderivFrac_rat4Swap, hf_free _ hσt, map_zero, hg_free t ht3]; ring
  have hlt3 : (eL1 3).val < 7 := by have := hL1_7 3; omega
  let u3 : Fin 7 := ⟨(eL1 3).val, hlt3⟩
  have hu3_cast : u3.castSucc = eL1 3 := Fin.ext rfl
  have hpd3 := congrArg (pderivFrac u3) hH_eq
  rw [pderivFrac_liftEval4to7, pderivFrac_liftEval4to7,
    Finset.sum_eq_single 3 (fun t _ ht ↦ by rw [hH_free t ht, map_zero, zero_mul]) (fun h ↦ absurd (Finset.mem_univ 3) h),
    Finset.sum_eq_single 3 (fun t _ ht ↦ by rw [hH_free t ht, map_zero, zero_mul]) (fun h ↦ absurd (Finset.mem_univ 3) h),
    pderivFrac_singleCubeCoord_raw P u3 (eL1 3) (hL1_7 3), if_pos hu3_cast.symm, mul_one,
    pderivFrac_singleCubeCoord_raw P u3 (eL2 3) (hL2_7 3), if_neg (hu3_cast ▸ hL12_j1.symm), mul_zero] at hpd3
  have hH3 : pderivFrac 3 H = 0 := liftEval4to7_injective _ _ (hpd3.trans (map_zero _).symm)
  obtain ⟨k, hk⟩ := exists_eq_algebraMap_of_pderivFrac_eq_zero (fun t ↦
    if ht : t = 3 then ht ▸ hH3 else hH_free t ht)
  have hk0 : k ≠ 0 := fun h0 ↦ hH0 (by rw [hk, h0, map_zero])
  have hσf0 : rat4Swap σ f ≠ 0 := fun h0 ↦ hf0 (rat4Swap_injective σ (h0.trans (map_zero _).symm))
  have hg_eq : g = algebraMap K (RatF (Fin 4) K) k / rat4Swap σ f := by
    rw [eq_div_iff hσf0, mul_comm]; exact hk
  refine ⟨k, f, hk0, hf0, hf_free, ?_⟩
  rw [hfg, hg_eq]; ring

/-- **5-line Wronskian separation lemma**: if `a, b : MvPolynomial (Fin 4) K` are multiaffine
(`wronsk4 t a b` is free of `t`) and the ratios `slope4 i0 / slope4 i1 = c * f0 / f1` and
`slope4 j0 = c * f2 / f3` separate into univariate factors on `{i0, i1, j0, 3}`, then
`slope4 i1` separates into a `(i0, i1)`-factor times a `(j0, 3)`-factor! -/
theorem log_deriv_sep_of_wronsk_ratios
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (hb0 : b ≠ 0) (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    (i0 i1 j0 : Fin 4)
    (hi01 : i0 ≠ i1) (hi0j : i0 ≠ j0) (hi03 : i0 ≠ 3)
    (hi1j : i1 ≠ j0) (hi13 : i1 ≠ 3) (hj3 : j0 ≠ 3)
    {c : K} (hc0 : c ≠ 0)
    {f0 f1 f2 f3 : RatF (Fin 4) K}
    (hf0 : f0 ≠ 0) (hf1 : f1 ≠ 0) (hf2 : f2 ≠ 0) (hf3 : f3 ≠ 0)
    (hf0_free : ∀ t : Fin 4, t ≠ i0 → pderivFrac t f0 = 0)
    (hf1_free : ∀ t : Fin 4, t ≠ i1 → pderivFrac t f1 = 0)
    (hf2_free : ∀ t : Fin 4, t ≠ j0 → pderivFrac t f2 = 0)
    (hf3_free : ∀ t : Fin 4, t ≠ 3 → pderivFrac t f3 = 0)
    (h1 : slope4 i0 a b / slope4 i1 a b = algebraMap K (RatF (Fin 4) K) c * f0 / f1)
    (h2 : slope4 j0 a b = algebraMap K (RatF (Fin 4) K) c * f2 / f3) :
    pderivFrac j0 (pderivFrac i0 (slope4 i1 a b) / slope4 i1 a b) = 0 ∧
    pderivFrac 3 (pderivFrac i0 (slope4 i1 a b) / slope4 i1 a b) = 0 ∧
    pderivFrac j0 (pderivFrac i1 (slope4 i1 a b) / slope4 i1 a b) = 0 ∧
    pderivFrac 3 (pderivFrac i1 (slope4 i1 a b) / slope4 i1 a b) = 0 := by
  have hW_ne : ∀ t : Fin 4, (toRat (wronsk4 t a b) : RatF (Fin 4) K) ≠ 0 :=
    fun t ↦ toRat_ne_zero_iff.mpr (wronsk4_ne_zero_of_pderivFrac hb0 (hpd_all t))
  have hW_free : ∀ t : Fin 4, pderivFrac t (toRat (wronsk4 t a b) : RatF (Fin 4) K) = 0 := fun t ↦ by
    rw [pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars (notMem_vars_wronsk4 ha hb t), toRat_zero]
  set W0 : RatF (Fin 4) K := toRat (wronsk4 i0 a b)
  set W1 : RatF (Fin 4) K := toRat (wronsk4 i1 a b)
  set W2 : RatF (Fin 4) K := toRat (wronsk4 j0 a b)
  set W3 : RatF (Fin 4) K := toRat (wronsk4 3 a b)
  have hc_ne : algebraMap K (RatF (Fin 4) K) c ≠ 0 := (map_ne_zero _).mpr hc0
  have hH1_eq : W1 * f0 = (algebraMap K (RatF (Fin 4) K) c)⁻¹ * (W0 * f1) := by
    have h1' : W0 / W1 = algebraMap K (RatF (Fin 4) K) c * f0 / f1 := by
      rw [← h1]; unfold slope4; exact (div_div_div_cancel_right₀ (hW_ne 3) W0 W1).symm
    have hmul : W0 * f1 = algebraMap K (RatF (Fin 4) K) c * f0 * W1 := by
      have := (div_eq_div_iff (hW_ne i1) hf1).mp h1'; linear_combination this
    rw [hmul]; field_simp
  have hH3_eq : W3 * f2 = (algebraMap K (RatF (Fin 4) K) c)⁻¹ * (W2 * f3) := by
    have hmul : W2 * f3 = algebraMap K (RatF (Fin 4) K) c * f2 * W3 := by
      have := (div_eq_div_iff (hW_ne 3) hf3).mp h2; linear_combination this
    rw [hmul]; field_simp
  set H1 := W1 * f0
  set H3 := W3 * f2
  have hH1_ne : H1 ≠ 0 := mul_ne_zero (hW_ne i1) hf0
  have hH3_ne : H3 ≠ 0 := mul_ne_zero (hW_ne 3) hf2
  have hH1_i0 : pderivFrac i0 H1 = 0 := by
    rw [hH1_eq, pderivFrac_mul, pderivFrac_inv, pderivFrac_C,
      pderivFrac_mul, hW_free i0, hf1_free i0 hi01]; ring
  have hH1_i1 : pderivFrac i1 H1 = 0 := by
    dsimp only [H1]; rw [pderivFrac_mul, hW_free i1, hf0_free i1 hi01.symm]; ring
  have hH3_j0 : pderivFrac j0 H3 = 0 := by
    rw [hH3_eq, pderivFrac_mul, pderivFrac_inv, pderivFrac_C,
      pderivFrac_mul, hW_free j0, hf3_free j0 hj3]; ring
  have hH3_3 : pderivFrac 3 H3 = 0 := by
    dsimp only [H3]; rw [pderivFrac_mul, hW_free 3, hf2_free 3 hj3.symm]; ring
  -- `slope4 i1 a b = W1 / W3 = (f0 * H3)⁻¹ * (f2 * H1)` where `U := (f0 * H3)⁻¹` is free of `(j0, 3)`
  -- and `V := f2 * H1` is free of `(i0, i1)`!
  set U := (f0 * H3)⁻¹
  set V := f2 * H1
  have hU_ne : U ≠ 0 := inv_ne_zero (mul_ne_zero hf0 hH3_ne)
  have hV_ne : V ≠ 0 := mul_ne_zero hf2 hH1_ne
  have hq_UV : slope4 i1 a b = U * V := by
    unfold slope4; dsimp only [U, V, H1, H3, W1, W3]; field_simp [hf0, hf2, hW_ne i1, hW_ne 3]
  have hU_j0 : pderivFrac j0 U = 0 := by
    dsimp only [U]; rw [pderivFrac_inv, pderivFrac_mul, hf0_free j0 hi0j.symm, hH3_j0]; ring
  have hU_3 : pderivFrac 3 U = 0 := by
    dsimp only [U]; rw [pderivFrac_inv, pderivFrac_mul, hf0_free 3 hi03.symm, hH3_3]; ring
  have hV_i0 : pderivFrac i0 V = 0 := by
    dsimp only [V]; rw [pderivFrac_mul, hf2_free i0 hi0j, hH1_i0]; ring
  have hV_i1 : pderivFrac i1 V = 0 := by
    dsimp only [V]; rw [pderivFrac_mul, hf2_free i1 hi1j, hH1_i1]; ring
  have hlog : ∀ k : Fin 4, pderivFrac k V = 0 →
      pderivFrac k (slope4 i1 a b) / slope4 i1 a b = pderivFrac k U / U := fun k hkV ↦ by
    rw [hq_UV, pderivFrac_mul, hkV, mul_zero, add_zero, mul_div_mul_right _ _ hV_ne]
  have hkill : ∀ k l : Fin 4, pderivFrac k V = 0 → pderivFrac l U = 0 →
      pderivFrac l (pderivFrac k (slope4 i1 a b) / slope4 i1 a b) = 0 := fun k l hkV hlU ↦ by
    rw [hlog k hkV, pderivFrac_div, pderivFrac_comm l k U, hlU, pderivFrac_zero]; ring
  exact ⟨hkill i0 j0 hV_i0 hU_j0, hkill i0 3 hV_i0 hU_3, hkill i1 j0 hV_i1 hU_j0, hkill i1 3 hV_i1 hU_3⟩

/-! ## §2. `Face12RankLE2`: Slope Dichotomy (`Case 1` vs `Case 2`) -/

set_option maxHeartbeats 800000 in
/-- **Single-Cube Slope Dichotomy on `Face12RankLE2`**:
given `(a, b, p, q, r, s, κ)` from `face12_const_mobius_coupling`, EITHER:
* **(Case 1)** `p / q` is free of `(u₂, u₃)` AND `r` is free of `(u₀, u₁)`; OR
* **(Case 2)** `slope4 1 a b = algebraMap K _ k * F / rat4Swap σ0123 F` for nonzero `k : K` and
  nonzero `F : RatF (Fin 4) K` free of `(u₂, u₃)`! -/
theorem face12_slope_dichotomy [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename face12LoMap a * (C p * rename face12HiMap b - C r * rename face12HiMap a) -
             rename face12LoMap b * (C s * rename face12HiMap a - C q * rename face12HiMap b))) :
    (pderivFrac 2 (slope4 0 a b / slope4 1 a b) = 0 ∧
     pderivFrac 3 (slope4 0 a b / slope4 1 a b) = 0 ∧
     pderivFrac 0 (slope4 2 a b) = 0 ∧
     pderivFrac 1 (slope4 2 a b) = 0) ∨
    (∃ (k : K) (F : RatF (Fin 4) K),
      k ≠ 0 ∧ F ≠ 0 ∧ pderivFrac 2 F = 0 ∧ pderivFrac 3 F = 0 ∧
      slope4 1 a b = algebraMap K (RatF (Fin 4) K) k * F / rat4Swap σ0123 F) := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  obtain ⟨hI1, -, -, -⟩ := face12_slope_identities hirr hMA hvars hGA ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP
  let eL1 : Fin 4 → Fin 8 := ![0, 1, 2, 4]
  let eL2 : Fin 4 → Fin 8 := ![0, 1, 3, 5]
  let eU2 : Fin 4 → Fin 8 := ![2, 4, 6, 7]
  let eU3 : Fin 4 → Fin 8 := ![3, 5, 6, 7]
  have hI1_7 : slopeQ7 a b (fun j ↦ singleCubeCoord P (eU2 j)) *
               slopeQ7 a b (fun j ↦ singleCubeCoord P (eL1 j)) =
               slopeQ7 a b (fun j ↦ singleCubeCoord P (eU3 j)) *
               slopeQ7 a b (fun j ↦ singleCubeCoord P (eL2 j)) := by
    refine embedUpperCube_injective hirr hMA hvars hreg 3 ?_
    rw [map_mul, map_mul,
      embedUpperCube_slopeQ7 hirr hMA hvars hGA 3 eU2 a b,
      embedUpperCube_slopeQ7 hirr hMA hvars hGA 3 eL1 a b,
      embedUpperCube_slopeQ7 hirr hMA hvars hGA 3 eU3 a b,
      embedUpperCube_slopeQ7 hirr hMA hvars hGA 3 eL2 a b]
    have h1 : (fun j ↦ cubeRestrict P ⟨4 + (3 : Fin 4).val, by omega⟩ (eU2 j)) = (fun j ↦ cubeRestrict P 5 (face12HiMap j)) :=
      funext fun j ↦ by fin_cases j <;> rfl
    have h2 : (fun j ↦ cubeRestrict P ⟨4 + (3 : Fin 4).val, by omega⟩ (eL1 j)) = (fun j ↦ cubeRestrict P 1 (face12HiMap j)) :=
      funext fun j ↦ by fin_cases j <;> rfl
    have h3 : (fun j ↦ cubeRestrict P ⟨4 + (3 : Fin 4).val, by omega⟩ (eU3 j)) = (fun j ↦ cubeRestrict P 6 (face12HiMap j)) :=
      funext fun j ↦ by fin_cases j <;> rfl
    have h4 : (fun j ↦ cubeRestrict P ⟨4 + (3 : Fin 4).val, by omega⟩ (eL2 j)) = (fun j ↦ cubeRestrict P 2 (face12HiMap j)) :=
      funext fun j ↦ by fin_cases j <;> rfl
    rw [h1, h2, h3, h4]; exact hI1
  have hy7_0 : pderivFrac 0 (singleCubeCoord P 7) ≠ 0 :=
    (singleCube_coupled_pderiv_lo hirr hMA hvars hGA (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ha hb ha0 hb0 hpd_all hdet hκ0 hP 0 0 (by decide)).1
  have hinjL1 := aeval_singleCube_lo_injective (P := P) (emb := eL1) (by decide) (by decide)
  have hinjL2 := aeval_singleCube_lo_injective (P := P) (emb := eL2) (by decide) (by decide)
  have hinjU2 := aeval_singleCube_hi_injective (P := P) (emb := eU2) (by decide) (by decide)
    (by decide) 0 (by decide) hy7_0
  have hinjU3 := aeval_singleCube_hi_injective (P := P) (emb := eU3) (by decide) (by decide)
    (by decide) 0 (by decide) hy7_0
  let evL1 := liftEval4to7 (fun j ↦ singleCubeCoord P (eL1 j)) hinjL1
  let evL2 := liftEval4to7 (fun j ↦ singleCubeCoord P (eL2 j)) hinjL2
  let evU2 := liftEval4to7 (fun j ↦ singleCubeCoord P (eU2 j)) hinjU2
  let evU3 := liftEval4to7 (fun j ↦ singleCubeCoord P (eU3 j)) hinjU3
  set p4 := slope4 0 a b
  set q4 := slope4 1 a b
  set r4 := slope4 2 a b
  have hW_ne : ∀ j : Fin 4, wronsk4 j a b ≠ 0 := fun j ↦ wronsk4_ne_zero_of_pderivFrac hb0 (hpd_all j)
  have hp4_ne : p4 ≠ 0 := div_ne_zero (toRat_ne_zero_iff.mpr (hW_ne 0)) (toRat_ne_zero_iff.mpr (hW_ne 3))
  have hq4_ne : q4 ≠ 0 := div_ne_zero (toRat_ne_zero_iff.mpr (hW_ne 1)) (toRat_ne_zero_iff.mpr (hW_ne 3))
  have hI1_ev : evU2 q4 * evL1 q4 = evU3 q4 * evL2 q4 := by
    dsimp only [evU2, evL1, evU3, evL2, q4]
    rw [liftEval4to7_slope4, liftEval4to7_slope4, liftEval4to7_slope4, liftEval4to7_slope4]
    exact hI1_7
  by_cases hsep :
      pderivFrac 2 (pderivFrac 0 q4 / q4) = 0 ∧ pderivFrac 3 (pderivFrac 0 q4 / q4) = 0 ∧
      pderivFrac 2 (pderivFrac 1 q4 / q4) = 0 ∧ pderivFrac 3 (pderivFrac 1 q4 / q4) = 0
  · right
    obtain ⟨F, G, hF0, hG0, hF2, hF3, hG0', hG1', hqFG⟩ :=
      sep_mul_of_log_deriv_free 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        hq4_ne hsep.1 hsep.2.1 hsep.2.2.1 hsep.2.2.2
    have hL12_F : evL1 F = evL2 F :=
      liftEval4to7_eq_of_vars _ _ _ _ {0, 1}
        (fun t ht ↦ by fin_cases t <;> simp at ht ⊢; exact hF2; exact hF3)
        (fun t ht ↦ by fin_cases t <;> simp at ht <;> rfl)
    have hU23_G : evU2 G = evU3 G :=
      liftEval4to7_eq_of_vars _ _ _ _ {2, 3}
        (fun t ht ↦ by fin_cases t <;> simp at ht ⊢; exact hG0'; exact hG1')
        (fun t ht ↦ by fin_cases t <;> simp at ht <;> rfl)
    have hprod_eq : evU2 F * evL1 G = evU3 F * evL2 G := by
      rw [hqFG, map_mul, map_mul, map_mul, map_mul, hL12_F, hU23_G] at hI1_ev
      have hne1 : evL2 F ≠ 0 := fun h0 ↦ hF0 (liftEval4to7_injective _ _ (h0.trans (map_zero _).symm))
      have hne2 : evU3 G ≠ 0 := fun h0 ↦ hG0 (liftEval4to7_injective _ _ (h0.trans (map_zero _).symm))
      refine mul_right_cancel₀ (mul_ne_zero hne1 hne2) ?_
      linear_combination hI1_ev
    have hU2_F : evU2 F = liftEval4to7 (fun t ↦ singleCubeCoord P (eL1 (σ0123 t)))
        (aeval_singleCube_lo_injective ((by decide : Function.Injective eL1).comp σ0123.injective)
          (fun t ↦ by fin_cases t <;> decide)) F :=
      liftEval4to7_eq_of_vars _ _ _ _ {0, 1}
        (fun t ht ↦ by fin_cases t <;> simp at ht ⊢; exact hF2; exact hF3)
        (fun t ht ↦ by fin_cases t <;> simp at ht <;> rfl)
    have hU3_F : evU3 F = liftEval4to7 (fun t ↦ singleCubeCoord P (eL2 (σ0123 t)))
        (aeval_singleCube_lo_injective ((by decide : Function.Injective eL2).comp σ0123.injective)
          (fun t ↦ by fin_cases t <;> decide)) F :=
      liftEval4to7_eq_of_vars _ _ _ _ {0, 1}
        (fun t ht ↦ by fin_cases t <;> simp at ht ⊢; exact hF2; exact hF3)
        (fun t ht ↦ by fin_cases t <;> simp at ht <;> rfl)
    rw [hU2_F, hU3_F] at hprod_eq
    obtain ⟨k, hk0, hk⟩ := swap_mul_eq_const_of_disjoint_eval 0 1 2 3 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) σ0123 (by decide) (by decide)
      hF0 hG0 hF2 hF3 hG0' hG1' (by decide) (by decide) (by decide) (by decide)
      ⟨by decide, by decide, by decide, by decide⟩ hprod_eq
    have hσF0 : rat4Swap σ0123 F ≠ 0 := fun h0 ↦ hF0 (rat4Swap_injective σ0123 (h0.trans (map_zero _).symm))
    have hG_eq : G = algebraMap K (RatF (Fin 4) K) k / rat4Swap σ0123 F := by
      rw [eq_div_iff hσF0, mul_comm]; exact hk
    exact ⟨k, F, hk0, hF0, hF2, hF3, by rw [hqFG, hG_eq]; ring⟩
  · left
    -- Case 1: `¬ hsep`!
    have hne_ev : ∀ (ev : RatF (Fin 4) K →ₐ[K] RatF (Fin 7) K), Function.Injective ev → ev q4 ≠ 0 :=
      fun ev hi h0 ↦ hq4_ne (hi (h0.trans (map_zero _).symm))
    -- **Step A (`V_01 := ∂_0 - (p/q)(lo) ∂_1`)**: proves `∂_2 (p4 / q4) = 0 ∧ ∂_3 (p4 / q4) = 0`!
    have hpq_free : pderivFrac 2 (p4 / q4) = 0 ∧ pderivFrac 3 (p4 / q4) = 0 := by
      set lam := evL1 (p4 / q4)
      have hlam_y7 : pderivFrac 0 (singleCubeCoord P 7) - lam * pderivFrac 1 (singleCubeCoord P 7) = 0 := by
        have hrat := singleCube_coupled_pderiv_lo_ratio hirr hMA hvars hGA (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) ha hb ha0 hb0 hpd_all hdet hκ0 hP
          0 1 0 1 (by decide) (by decide)
        have hlam_eq : lam = aeval (fun j ↦ singleCubeCoord P (face12LoMap j)) (wronsk4 0 a b) /
            aeval (fun j ↦ singleCubeCoord P (face12LoMap j)) (wronsk4 1 a b) := by
          dsimp only [lam, evL1, p4, q4]
          rw [map_div₀, liftEval4to7_slope4, liftEval4to7_slope4]
          have hW3 : aeval (fun j ↦ singleCubeCoord P (eL1 j)) (wronsk4 3 a b) ≠ 0 :=
            aeval_singleCube_lo_ne_zero (by decide) (by decide) (hW_ne 3)
          rw [div_div_div_cancel_right₀ hW3]; rfl
        have hW1 : aeval (fun j ↦ singleCubeCoord P (face12LoMap j)) (wronsk4 1 a b) ≠ 0 :=
          aeval_singleCube_lo_ne_zero (by decide) (by decide) (hW_ne 1)
        rw [hlam_eq]; refine mul_right_cancel₀ hW1 ?_; rw [zero_mul, sub_mul, mul_right_comm, div_mul_cancel₀ _ hW1]
        linear_combination hrat
      have hlog := vecField_log_eq_of_mul_eq 0 1 lam
        (hne_ev evU2 (liftEval4to7_injective _ _)) (hne_ev evL1 (liftEval4to7_injective _ _))
        (hne_ev evU3 (liftEval4to7_injective _ _)) (hne_ev evL2 (liftEval4to7_injective _ _)) hI1_ev
      have hkill_U : ∀ (e : Fin 4 → Fin 8)
          (hinj : Function.Injective (aeval (R := K) (fun j ↦ singleCubeCoord P (e j))).toRingHom),
          e 3 = 7 → (∀ j : Fin 4, j ≠ 3 → e j ≠ 7 ∧ e j ≠ 0 ∧ e j ≠ 1) →
          pderivFrac 0 (liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) hinj q4) /
            liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) hinj q4 -
          lam * (pderivFrac 1 (liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) hinj q4) /
            liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) hinj q4) = 0 := by
        intro e hinj he3 helo
        rw [pderivFrac_div_self_liftEval4to7 0 _ _ hq4_ne, pderivFrac_div_self_liftEval4to7 1 _ _ hq4_ne,
          Fin.sum_univ_four, Fin.sum_univ_four]
        have hz0 : ∀ j : Fin 4, j ≠ 3 → pderivFrac 0 (singleCubeCoord P (e j)) = 0 := fun j hj ↦ by
          rw [pderivFrac_singleCubeCoord_raw P 0 (e j) (helo j hj).1, if_neg (show e j ≠ (0 : Fin 7).castSucc from (helo j hj).2.1)]
        have hz1 : ∀ j : Fin 4, j ≠ 3 → pderivFrac 1 (singleCubeCoord P (e j)) = 0 := fun j hj ↦ by
          rw [pderivFrac_singleCubeCoord_raw P 1 (e j) (helo j hj).1, if_neg (show e j ≠ (1 : Fin 7).castSucc from (helo j hj).2.2)]
        rw [hz0 0 (by decide), hz0 1 (by decide), hz0 2 (by decide),
          hz1 0 (by decide), hz1 1 (by decide), hz1 2 (by decide), he3]
        linear_combination liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) hinj (pderivFrac 3 q4 / q4) * hlam_y7
      have hL_act : ∀ (e : Fin 4 → Fin 8)
          (hinj : Function.Injective (aeval (R := K) (fun j ↦ singleCubeCoord P (e j))).toRingHom),
          e 0 = 0 → e 1 = 1 → e 2 ≠ 7 → e 3 ≠ 7 → e 2 ≠ 0 → e 2 ≠ 1 → e 3 ≠ 0 → e 3 ≠ 1 →
          pderivFrac 0 (liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) hinj q4) /
            liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) hinj q4 -
          lam * (pderivFrac 1 (liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) hinj q4) /
            liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) hinj q4) =
          liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) hinj (pderivFrac 0 q4 / q4) -
          lam * liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) hinj (pderivFrac 1 q4 / q4) := by
        intro e hinj h0 h1 h27 h37 h20 h21 h30 h31
        rw [pderivFrac_div_self_liftEval4to7 0 _ _ hq4_ne, pderivFrac_div_self_liftEval4to7 1 _ _ hq4_ne,
          Fin.sum_univ_four, Fin.sum_univ_four,
          pderivFrac_singleCubeCoord_raw P 0 (e 0) (by rw [h0]; decide), if_pos (show e 0 = (0 : Fin 7).castSucc from h0),
          pderivFrac_singleCubeCoord_raw P 0 (e 1) (by rw [h1]; decide), if_neg (by rw [h1]; decide),
          pderivFrac_singleCubeCoord_raw P 0 (e 2) h27, if_neg (show e 2 ≠ (0 : Fin 7).castSucc from h20),
          pderivFrac_singleCubeCoord_raw P 0 (e 3) h37, if_neg (show e 3 ≠ (0 : Fin 7).castSucc from h30),
          pderivFrac_singleCubeCoord_raw P 1 (e 0) (by rw [h0]; decide), if_neg (by rw [h0]; decide),
          pderivFrac_singleCubeCoord_raw P 1 (e 1) (by rw [h1]; decide), if_pos (show e 1 = (1 : Fin 7).castSucc from h1),
          pderivFrac_singleCubeCoord_raw P 1 (e 2) h27, if_neg (show e 2 ≠ (1 : Fin 7).castSucc from h21),
          pderivFrac_singleCubeCoord_raw P 1 (e 3) h37, if_neg (show e 3 ≠ (1 : Fin 7).castSucc from h31)]
        ring
      rw [hkill_U eU2 hinjU2 rfl (fun j hj ↦ by fin_cases j <;> simp at hj <;> decide),
        hkill_U eU3 hinjU3 rfl (fun j hj ↦ by fin_cases j <;> simp at hj <;> decide),
        hL_act eL1 hinjL1 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hL_act eL2 hinjL2 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        zero_add, zero_add] at hlog
      -- Differentiate `hlog` wrt `u = 3` (slot 2 of `eL2`) and `u = 5` (slot 3 of `eL2`)!
      have hdiff_L2 : ∀ (k : Fin 4) (u : Fin 7), (k = 2 ∧ u = 3) ∨ (k = 3 ∧ u = 5) →
          evL2 (pderivFrac k (pderivFrac 0 q4 / q4)) = lam * evL2 (pderivFrac k (pderivFrac 1 q4 / q4)) := by
        intro k u hku
        have hpd := congrArg (pderivFrac u) hlog
        have hkill1 : ∀ f : RatF (Fin 4) K, pderivFrac u (evL1 f) = 0 := fun f ↦ by
          rw [pderivFrac_liftEval4to7]
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          have hne : eL1 t ≠ u.castSucc := by rcases hku with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases t <;> decide
          rw [pderivFrac_singleCubeCoord_raw P u (eL1 t) (by fin_cases t <;> decide), if_neg hne, mul_zero]
        have hpd2 : ∀ f : RatF (Fin 4) K, pderivFrac u (evL2 f) = evL2 (pderivFrac k f) := fun f ↦ by
          rw [pderivFrac_liftEval4to7, Finset.sum_eq_single k]
          · have heq : eL2 k = u.castSucc := by rcases hku with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
            rw [pderivFrac_singleCubeCoord_raw P u (eL2 k) (by fin_cases k <;> decide), if_pos heq, mul_one]
          · intro t _ hne_t
            have hne : eL2 t ≠ u.castSucc := by
              rcases hku with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (fin_cases t <;> first | exact absurd rfl hne_t | decide)
            rw [pderivFrac_singleCubeCoord_raw P u (eL2 t) (by fin_cases t <;> decide), if_neg hne, mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ k) hnot
        rw [pderivFrac_sub, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul,
          hkill1, hkill1, hkill1, hpd2, hpd2] at hpd
        linear_combination -hpd
      have h2 := hdiff_L2 2 3 (Or.inl ⟨rfl, rfl⟩)
      have h3 := hdiff_L2 3 5 (Or.inr ⟨rfl, rfl⟩)
      -- Since `¬ hsep`, one of `∂_2 (∂_1 q4 / q4)` or `∂_3 (∂_1 q4 / q4)` MUST be nonzero!
      have hex_nz : pderivFrac 2 (pderivFrac 1 q4 / q4) ≠ 0 ∨ pderivFrac 3 (pderivFrac 1 q4 / q4) ≠ 0 := by
        by_contra hboth; push Not at hboth
        apply hsep
        have h20 : pderivFrac 2 (pderivFrac 0 q4 / q4) = 0 := by
          rw [hboth.1, map_zero, mul_zero] at h2
          exact liftEval4to7_injective _ _ (h2.trans (map_zero _).symm)
        have h30 : pderivFrac 3 (pderivFrac 0 q4 / q4) = 0 := by
          rw [hboth.2, map_zero, mul_zero] at h3
          exact liftEval4to7_injective _ _ (h3.trans (map_zero _).symm)
        exact ⟨h20, h30, hboth.1, hboth.2⟩
      have hlam_free : ∀ (k : Fin 4) (u : Fin 7), (k = 2 ∧ u = 2) ∨ (k = 3 ∧ u = 4) →
          pderivFrac k (p4 / q4) = 0 := by
        intro k u hku
        have hpd_L2_zero : ∀ f : RatF (Fin 4) K, pderivFrac u (evL2 f) = 0 := fun f ↦ by
          rw [pderivFrac_liftEval4to7]
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          have hne : eL2 t ≠ u.castSucc := by rcases hku with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases t <;> decide
          rw [pderivFrac_singleCubeCoord_raw P u (eL2 t) (by fin_cases t <;> decide), if_neg hne, mul_zero]
        have hpd_lam : pderivFrac u lam = evL1 (pderivFrac k (p4 / q4)) := by
          dsimp only [lam]; rw [pderivFrac_liftEval4to7, Finset.sum_eq_single k]
          · have heq : eL1 k = u.castSucc := by rcases hku with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
            rw [pderivFrac_singleCubeCoord_raw P u (eL1 k) (by fin_cases k <;> decide), if_pos heq, mul_one]
          · intro t _ hne_t
            have hne : eL1 t ≠ u.castSucc := by
              rcases hku with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (fin_cases t <;> first | exact absurd rfl hne_t | decide)
            rw [pderivFrac_singleCubeCoord_raw P u (eL1 t) (by fin_cases t <;> decide), if_neg hne, mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ k) hnot
        have hzero : evL1 (pderivFrac k (p4 / q4)) = 0 := by
          rcases hex_nz with hnz | hnz
          · have hpd := congrArg (pderivFrac u) h2
            rw [pderivFrac_mul, hpd_L2_zero, hpd_L2_zero, hpd_lam, mul_zero, add_zero] at hpd
            exact (mul_eq_zero.mp hpd.symm).resolve_right
              (fun h0 ↦ hnz (liftEval4to7_injective _ _ (h0.trans (map_zero _).symm)))
          · have hpd := congrArg (pderivFrac u) h3
            rw [pderivFrac_mul, hpd_L2_zero, hpd_L2_zero, hpd_lam, mul_zero, add_zero] at hpd
            exact (mul_eq_zero.mp hpd.symm).resolve_right
              (fun h0 ↦ hnz (liftEval4to7_injective _ _ (h0.trans (map_zero _).symm)))
        exact liftEval4to7_injective _ _ (hzero.trans (map_zero _).symm)
      exact ⟨hlam_free 2 2 (Or.inl ⟨rfl, rfl⟩), hlam_free 3 4 (Or.inr ⟨rfl, rfl⟩)⟩
    -- **Step B (`∂_6` on `hI1_ev`)**: proves `∂_0 r4 = 0 ∧ ∂_1 r4 = 0`!
    have hr_free : pderivFrac 0 r4 = 0 ∧ pderivFrac 1 r4 = 0 := by
      have hy7_6 : pderivFrac 6 (singleCubeCoord P 7) = -evU3 r4 := by
        have h := singleCube_coupled_pderiv_hi hirr hMA hvars hGA (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 2 (by decide) 6 (by decide)
        dsimp only [evU3, r4]; rw [liftEval4to7_slope4]; exact h
      have hlog := vecField_log_eq_of_mul_eq 6 6 0
        (hne_ev evU2 (liftEval4to7_injective _ _)) (hne_ev evL1 (liftEval4to7_injective _ _))
        (hne_ev evU3 (liftEval4to7_injective _ _)) (hne_ev evL2 (liftEval4to7_injective _ _)) hI1_ev
      simp only [zero_mul, sub_zero] at hlog
      have hkill_L6 : ∀ (e : Fin 4 → Fin 8) (hinj : Function.Injective (aeval (R := K) (fun j ↦ singleCubeCoord P (e j))).toRingHom),
          (∀ j : Fin 4, e j ≠ 7 ∧ e j ≠ 6) →
          pderivFrac 6 (liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) hinj q4) = 0 := by
        intro e hinj helo
        rw [pderivFrac_liftEval4to7]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        rw [pderivFrac_singleCubeCoord_raw P 6 (e t) (helo t).1, if_neg (show e t ≠ (6 : Fin 7).castSucc from (helo t).2), mul_zero]
      have hU_act6 : ∀ (e : Fin 4 → Fin 8)
          (hinj : Function.Injective (aeval (R := K) (fun j ↦ singleCubeCoord P (e j))).toRingHom),
          e 2 = 6 → e 3 = 7 → e 0 ≠ 7 → e 1 ≠ 7 → e 0 ≠ 6 → e 1 ≠ 6 →
          pderivFrac 6 (liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) hinj q4) /
            liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) hinj q4 =
          liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) hinj (pderivFrac 2 q4 / q4) -
          evU3 r4 * liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) hinj (pderivFrac 3 q4 / q4) := by
        intro e hinj h2 h3 h07 h17 h06 h16
        rw [pderivFrac_div_self_liftEval4to7 6 _ _ hq4_ne, Fin.sum_univ_four,
          pderivFrac_singleCubeCoord_raw P 6 (e 0) h07, if_neg (show e 0 ≠ (6 : Fin 7).castSucc from h06),
          pderivFrac_singleCubeCoord_raw P 6 (e 1) h17, if_neg (show e 1 ≠ (6 : Fin 7).castSucc from h16),
          pderivFrac_singleCubeCoord_raw P 6 (e 2) (by rw [h2]; decide), if_pos (show e 2 = (6 : Fin 7).castSucc from h2),
          h3, hy7_6]
        ring
      rw [hkill_L6 eL1 hinjL1 (fun j ↦ by fin_cases j <;> decide),
        hkill_L6 eL2 hinjL2 (fun j ↦ by fin_cases j <;> decide),
        zero_div, zero_div, add_zero, add_zero,
        hU_act6 eU2 hinjU2 rfl rfl (by decide) (by decide) (by decide) (by decide),
        hU_act6 eU3 hinjU3 rfl rfl (by decide) (by decide) (by decide) (by decide)] at hlog
      -- Apply `V_{u, 0} := ∂_u - (∂_u y_7 / ∂_0 y_7) * ∂_0` for `u = 2` (slot 0 of `eU2`) and `u = 4` (slot 1 of `eU2`)!
      -- `V_{u, 0}` kills `y_7` AND kills `X 3, X 5, X 6`, so it kills ALL of `evU3`!!
      have hdiff_U2 : ∀ (k : Fin 4) (u : Fin 7), (k = 0 ∧ u = 2) ∨ (k = 1 ∧ u = 4) →
          evU2 (pderivFrac k (pderivFrac 2 q4 / q4)) = evU3 r4 * evU2 (pderivFrac k (pderivFrac 3 q4 / q4)) := by
        intro k u hku
        set μ : RatF (Fin 7) K := pderivFrac u (singleCubeCoord P 7) / pderivFrac 0 (singleCubeCoord P 7)
        have hμ_y7 : pderivFrac u (singleCubeCoord P 7) - μ * pderivFrac 0 (singleCubeCoord P 7) = 0 := by
          dsimp only [μ]; rw [div_mul_cancel₀ _ hy7_0, sub_self]
        have hV_U3 : ∀ f : RatF (Fin 4) K, pderivFrac u (evU3 f) - μ * pderivFrac 0 (evU3 f) = 0 := fun f ↦ by
          rw [pderivFrac_liftEval4to7 u, pderivFrac_liftEval4to7 0, Fin.sum_univ_four, Fin.sum_univ_four]
          have hne_u : ∀ t : Fin 4, t ≠ 3 → eU3 t ≠ u.castSucc := fun t ht ↦ by
            rcases hku with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases t <;> simp at ht <;> decide
          have hne_0 : ∀ t : Fin 4, t ≠ 3 → eU3 t ≠ (0 : Fin 7).castSucc := fun t ht ↦ by
            fin_cases t <;> simp at ht <;> decide
          rw [pderivFrac_singleCubeCoord_raw P u (eU3 0) (by decide), if_neg (hne_u 0 (by decide)),
            pderivFrac_singleCubeCoord_raw P u (eU3 1) (by decide), if_neg (hne_u 1 (by decide)),
            pderivFrac_singleCubeCoord_raw P u (eU3 2) (by decide), if_neg (hne_u 2 (by decide)),
            pderivFrac_singleCubeCoord_raw P 0 (eU3 0) (by decide), if_neg (hne_0 0 (by decide)),
            pderivFrac_singleCubeCoord_raw P 0 (eU3 1) (by decide), if_neg (hne_0 1 (by decide)),
            pderivFrac_singleCubeCoord_raw P 0 (eU3 2) (by decide), if_neg (hne_0 2 (by decide))]
          change _ + evU3 (pderivFrac 3 f) * pderivFrac u (singleCubeCoord P 7) -
            μ * (_ + evU3 (pderivFrac 3 f) * pderivFrac 0 (singleCubeCoord P 7)) = 0
          linear_combination evU3 (pderivFrac 3 f) * hμ_y7
        have hV_U2 : ∀ f : RatF (Fin 4) K,
            pderivFrac u (evU2 f) - μ * pderivFrac 0 (evU2 f) = evU2 (pderivFrac k f) := fun f ↦ by
          rw [pderivFrac_liftEval4to7 u, pderivFrac_liftEval4to7 0, Fin.sum_univ_four, Fin.sum_univ_four]
          have hne_0 : ∀ t : Fin 4, t ≠ 3 → eU2 t ≠ (0 : Fin 7).castSucc := fun t ht ↦ by
            fin_cases t <;> simp at ht <;> decide
          rw [pderivFrac_singleCubeCoord_raw P 0 (eU2 0) (by decide), if_neg (hne_0 0 (by decide)),
            pderivFrac_singleCubeCoord_raw P 0 (eU2 1) (by decide), if_neg (hne_0 1 (by decide)),
            pderivFrac_singleCubeCoord_raw P 0 (eU2 2) (by decide), if_neg (hne_0 2 (by decide)),
            pderivFrac_singleCubeCoord_raw P u (eU2 2) (by decide),
            if_neg (by rcases hku with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)]
          rcases hku with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [pderivFrac_singleCubeCoord_raw P 2 (eU2 0) (by decide), if_pos (by decide),
              pderivFrac_singleCubeCoord_raw P 2 (eU2 1) (by decide), if_neg (by decide)]
            change _ + evU2 (pderivFrac 3 f) * pderivFrac 2 (singleCubeCoord P 7) -
              μ * (_ + evU2 (pderivFrac 3 f) * pderivFrac 0 (singleCubeCoord P 7)) = evU2 (pderivFrac 0 f)
            linear_combination evU2 (pderivFrac 3 f) * hμ_y7
          · rw [pderivFrac_singleCubeCoord_raw P 4 (eU2 0) (by decide), if_neg (by decide),
              pderivFrac_singleCubeCoord_raw P 4 (eU2 1) (by decide), if_pos (by decide)]
            change _ + evU2 (pderivFrac 3 f) * pderivFrac 4 (singleCubeCoord P 7) -
              μ * (_ + evU2 (pderivFrac 3 f) * pderivFrac 0 (singleCubeCoord P 7)) = evU2 (pderivFrac 1 f)
            linear_combination evU2 (pderivFrac 3 f) * hμ_y7
        have hVu := congrArg (pderivFrac u) hlog
        have hV0 := congrArg (pderivFrac 0) hlog
        have hcomb : (pderivFrac u (evU2 (pderivFrac 2 q4 / q4)) - μ * pderivFrac 0 (evU2 (pderivFrac 2 q4 / q4))) -
            ((pderivFrac u (evU3 r4) - μ * pderivFrac 0 (evU3 r4)) * evU2 (pderivFrac 3 q4 / q4) +
              evU3 r4 * (pderivFrac u (evU2 (pderivFrac 3 q4 / q4)) - μ * pderivFrac 0 (evU2 (pderivFrac 3 q4 / q4)))) =
            (pderivFrac u (evU3 (pderivFrac 2 q4 / q4)) - μ * pderivFrac 0 (evU3 (pderivFrac 2 q4 / q4))) -
            ((pderivFrac u (evU3 r4) - μ * pderivFrac 0 (evU3 r4)) * evU3 (pderivFrac 3 q4 / q4) +
              evU3 r4 * (pderivFrac u (evU3 (pderivFrac 3 q4 / q4)) - μ * pderivFrac 0 (evU3 (pderivFrac 3 q4 / q4)))) := by
          rw [pderivFrac_sub, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul] at hVu hV0
          linear_combination hVu - μ * hV0
        rw [hV_U2, hV_U2, hV_U3, hV_U3, hV_U3] at hcomb
        linear_combination hcomb
      have h0 := hdiff_U2 0 2 (Or.inl ⟨rfl, rfl⟩)
      have h1 := hdiff_U2 1 4 (Or.inr ⟨rfl, rfl⟩)
      have hex_nz : pderivFrac 0 (pderivFrac 3 q4 / q4) ≠ 0 ∨ pderivFrac 1 (pderivFrac 3 q4 / q4) ≠ 0 := by
        by_contra hboth; push Not at hboth
        apply hsep
        have h02 : pderivFrac 0 (pderivFrac 2 q4 / q4) = 0 := by
          rw [hboth.1, map_zero, mul_zero] at h0
          exact liftEval4to7_injective _ _ (h0.trans (map_zero _).symm)
        have h12 : pderivFrac 1 (pderivFrac 2 q4 / q4) = 0 := by
          rw [hboth.2, map_zero, mul_zero] at h1
          exact liftEval4to7_injective _ _ (h1.trans (map_zero _).symm)
        rw [pderivFrac_log_comm 2 0, pderivFrac_log_comm 3 0, pderivFrac_log_comm 2 1, pderivFrac_log_comm 3 1]
        exact ⟨h02, hboth.1, h12, hboth.2⟩
      -- Now apply `V_{u, 0}` for `u = 3` (slot 0 of `eU3`) and `u = 5` (slot 1 of `eU3`) to `h0`/`h1`:
      -- `V_{u, 0}` kills `y_7` and `X 2, X 4, X 6` (all of `evU2`!), and moves ONLY `eU3 k`!
      have hr_kill : ∀ (k : Fin 4) (u : Fin 7), (k = 0 ∧ u = 3) ∨ (k = 1 ∧ u = 5) → pderivFrac k r4 = 0 := by
        intro k u hku
        set μ : RatF (Fin 7) K := pderivFrac u (singleCubeCoord P 7) / pderivFrac 0 (singleCubeCoord P 7)
        have hμ_y7 : pderivFrac u (singleCubeCoord P 7) - μ * pderivFrac 0 (singleCubeCoord P 7) = 0 := by
          dsimp only [μ]; rw [div_mul_cancel₀ _ hy7_0, sub_self]
        have hV_U2 : ∀ f : RatF (Fin 4) K, pderivFrac u (evU2 f) - μ * pderivFrac 0 (evU2 f) = 0 := fun f ↦ by
          rw [pderivFrac_liftEval4to7 u, pderivFrac_liftEval4to7 0, Fin.sum_univ_four, Fin.sum_univ_four]
          have hne_u : ∀ t : Fin 4, t ≠ 3 → eU2 t ≠ u.castSucc := fun t ht ↦ by
            rcases hku with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases t <;> simp at ht <;> decide
          have hne_0 : ∀ t : Fin 4, t ≠ 3 → eU2 t ≠ (0 : Fin 7).castSucc := fun t ht ↦ by
            fin_cases t <;> simp at ht <;> decide
          rw [pderivFrac_singleCubeCoord_raw P u (eU2 0) (by decide), if_neg (hne_u 0 (by decide)),
            pderivFrac_singleCubeCoord_raw P u (eU2 1) (by decide), if_neg (hne_u 1 (by decide)),
            pderivFrac_singleCubeCoord_raw P u (eU2 2) (by decide), if_neg (hne_u 2 (by decide)),
            pderivFrac_singleCubeCoord_raw P 0 (eU2 0) (by decide), if_neg (hne_0 0 (by decide)),
            pderivFrac_singleCubeCoord_raw P 0 (eU2 1) (by decide), if_neg (hne_0 1 (by decide)),
            pderivFrac_singleCubeCoord_raw P 0 (eU2 2) (by decide), if_neg (hne_0 2 (by decide))]
          change _ + evU2 (pderivFrac 3 f) * pderivFrac u (singleCubeCoord P 7) -
            μ * (_ + evU2 (pderivFrac 3 f) * pderivFrac 0 (singleCubeCoord P 7)) = 0
          linear_combination evU2 (pderivFrac 3 f) * hμ_y7
        have hV_U3 : pderivFrac u (evU3 r4) - μ * pderivFrac 0 (evU3 r4) = evU3 (pderivFrac k r4) := by
          rw [pderivFrac_liftEval4to7 u, pderivFrac_liftEval4to7 0, Fin.sum_univ_four, Fin.sum_univ_four]
          have hne_0 : ∀ t : Fin 4, t ≠ 3 → eU3 t ≠ (0 : Fin 7).castSucc := fun t ht ↦ by
            fin_cases t <;> simp at ht <;> decide
          rw [pderivFrac_singleCubeCoord_raw P 0 (eU3 0) (by decide), if_neg (hne_0 0 (by decide)),
            pderivFrac_singleCubeCoord_raw P 0 (eU3 1) (by decide), if_neg (hne_0 1 (by decide)),
            pderivFrac_singleCubeCoord_raw P 0 (eU3 2) (by decide), if_neg (hne_0 2 (by decide)),
            pderivFrac_singleCubeCoord_raw P u (eU3 2) (by decide),
            if_neg (by rcases hku with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)]
          rcases hku with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [pderivFrac_singleCubeCoord_raw P 3 (eU3 0) (by decide), if_pos (by decide),
              pderivFrac_singleCubeCoord_raw P 3 (eU3 1) (by decide), if_neg (by decide)]
            change _ + evU3 (pderivFrac 3 r4) * pderivFrac 3 (singleCubeCoord P 7) -
              μ * (_ + evU3 (pderivFrac 3 r4) * pderivFrac 0 (singleCubeCoord P 7)) = evU3 (pderivFrac 0 r4)
            linear_combination evU3 (pderivFrac 3 r4) * hμ_y7
          · rw [pderivFrac_singleCubeCoord_raw P 5 (eU3 0) (by decide), if_neg (by decide),
              pderivFrac_singleCubeCoord_raw P 5 (eU3 1) (by decide), if_pos (by decide)]
            change _ + evU3 (pderivFrac 3 r4) * pderivFrac 5 (singleCubeCoord P 7) -
              μ * (_ + evU3 (pderivFrac 3 r4) * pderivFrac 0 (singleCubeCoord P 7)) = evU3 (pderivFrac 1 r4)
            linear_combination evU3 (pderivFrac 3 r4) * hμ_y7
        have hzero : evU3 (pderivFrac k r4) = 0 := by
          rcases hex_nz with hnz | hnz
          · have hVu := congrArg (pderivFrac u) h0
            have hV0 := congrArg (pderivFrac 0) h0
            rw [pderivFrac_mul] at hVu hV0
            have hcomb : (pderivFrac u (evU2 (pderivFrac 0 (pderivFrac 2 q4 / q4))) -
                μ * pderivFrac 0 (evU2 (pderivFrac 0 (pderivFrac 2 q4 / q4)))) =
                (pderivFrac u (evU3 r4) - μ * pderivFrac 0 (evU3 r4)) * evU2 (pderivFrac 0 (pderivFrac 3 q4 / q4)) +
                evU3 r4 * (pderivFrac u (evU2 (pderivFrac 0 (pderivFrac 3 q4 / q4))) -
                  μ * pderivFrac 0 (evU2 (pderivFrac 0 (pderivFrac 3 q4 / q4)))) := by
              linear_combination hVu - μ * hV0
            rw [hV_U2, hV_U2, hV_U3, mul_zero, add_zero] at hcomb
            exact (mul_eq_zero.mp hcomb.symm).resolve_right
              (fun h0' ↦ hnz (liftEval4to7_injective _ _ (h0'.trans (map_zero _).symm)))
          · have hVu := congrArg (pderivFrac u) h1
            have hV0 := congrArg (pderivFrac 0) h1
            rw [pderivFrac_mul] at hVu hV0
            have hcomb : (pderivFrac u (evU2 (pderivFrac 1 (pderivFrac 2 q4 / q4))) -
                μ * pderivFrac 0 (evU2 (pderivFrac 1 (pderivFrac 2 q4 / q4)))) =
                (pderivFrac u (evU3 r4) - μ * pderivFrac 0 (evU3 r4)) * evU2 (pderivFrac 1 (pderivFrac 3 q4 / q4)) +
                evU3 r4 * (pderivFrac u (evU2 (pderivFrac 1 (pderivFrac 3 q4 / q4))) -
                  μ * pderivFrac 0 (evU2 (pderivFrac 1 (pderivFrac 3 q4 / q4)))) := by
              linear_combination hVu - μ * hV0
            rw [hV_U2, hV_U2, hV_U3, mul_zero, add_zero] at hcomb
            exact (mul_eq_zero.mp hcomb.symm).resolve_right
              (fun h0' ↦ hnz (liftEval4to7_injective _ _ (h0'.trans (map_zero _).symm)))
        exact liftEval4to7_injective _ _ (hzero.trans (map_zero _).symm)
      exact ⟨hr_kill 0 3 (Or.inl ⟨rfl, rfl⟩), hr_kill 1 5 (Or.inr ⟨rfl, rfl⟩)⟩
    exact ⟨hpq_free.1, hpq_free.2, hr_free.1, hr_free.2⟩

/-! ## §3. `Face13RankLE2`: Universal Simultaneous Separation of `q` and `r` -/

private def f13L0 : Fin 4 → Fin 8 := ![0, 1, 2, 4]
private def f13L1 : Fin 4 → Fin 8 := ![0, 1, 3, 5]
private def f13L3 : Fin 4 → Fin 8 := ![0, 2, 3, 6]
private def f13U0 : Fin 4 → Fin 8 := ![1, 4, 5, 7]
private def f13U1 : Fin 4 → Fin 8 := ![2, 4, 6, 7]
private def f13U3 : Fin 4 → Fin 8 := ![3, 5, 6, 7]

private theorem face13_I1_I3_singleCube [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename face13LoMap a * (C p * rename face13HiMap b - C r * rename face13HiMap a) -
             rename face13LoMap b * (C s * rename face13HiMap a - C q * rename face13HiMap b))) :
    (slopeQ7 a b (fun j ↦ singleCubeCoord P (f13U1 j)) *
     slopeQ7 a b (fun j ↦ singleCubeCoord P (f13L0 j)) =
     slopeQ7 a b (fun j ↦ singleCubeCoord P (f13U3 j)) *
     slopeQ7 a b (fun j ↦ singleCubeCoord P (f13L1 j))) ∧
    (slopeR7 a b (fun j ↦ singleCubeCoord P (f13U0 j)) *
     slopeR7 a b (fun j ↦ singleCubeCoord P (f13L1 j)) =
     slopeR7 a b (fun j ↦ singleCubeCoord P (f13U1 j)) *
     slopeR7 a b (fun j ↦ singleCubeCoord P (f13L3 j))) ∧
    pderivFrac 0 (singleCubeCoord P 7) ≠ 0 := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  obtain ⟨hI1', -, hI3', -, -⟩ :=
    face13_slope_identities hirr hMA hvars hGA ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP
  refine ⟨?_, ?_, ?_⟩
  · refine embedUpperCube_injective hirr hMA hvars hreg 1 ?_
    rw [map_mul, map_mul,
      embedUpperCube_slopeQ7 hirr hMA hvars hGA 1 f13U1 a b,
      embedUpperCube_slopeQ7 hirr hMA hvars hGA 1 f13L0 a b,
      embedUpperCube_slopeQ7 hirr hMA hvars hGA 1 f13U3 a b,
      embedUpperCube_slopeQ7 hirr hMA hvars hGA 1 f13L1 a b]
    have h1 : (fun j ↦ cubeRestrict P ⟨4 + (1 : Fin 4).val, by omega⟩ (f13U1 j)) = (fun j ↦ cubeRestrict P 5 (face13HiMap j)) :=
      funext fun j ↦ by fin_cases j <;> rfl
    have h2 : (fun j ↦ cubeRestrict P ⟨4 + (1 : Fin 4).val, by omega⟩ (f13L0 j)) = (fun j ↦ cubeRestrict P 0 (face13HiMap j)) :=
      funext fun j ↦ by fin_cases j <;> rfl
    have h3 : (fun j ↦ cubeRestrict P ⟨4 + (1 : Fin 4).val, by omega⟩ (f13U3 j)) = (fun j ↦ cubeRestrict P 7 (face13HiMap j)) :=
      funext fun j ↦ by fin_cases j <;> rfl
    have h4 : (fun j ↦ cubeRestrict P ⟨4 + (1 : Fin 4).val, by omega⟩ (f13L1 j)) = (fun j ↦ cubeRestrict P 1 (face13HiMap j)) :=
      funext fun j ↦ by fin_cases j <;> rfl
    rw [h1, h2, h3, h4]; exact hI1'
  · refine embedUpperCube_injective hirr hMA hvars hreg 2 ?_
    rw [map_mul, map_mul,
      embedUpperCube_slopeR7 hirr hMA hvars hGA 2 f13U0 a b,
      embedUpperCube_slopeR7 hirr hMA hvars hGA 2 f13L1 a b,
      embedUpperCube_slopeR7 hirr hMA hvars hGA 2 f13U1 a b,
      embedUpperCube_slopeR7 hirr hMA hvars hGA 2 f13L3 a b]
    have h1 : (fun j ↦ cubeRestrict P ⟨4 + (2 : Fin 4).val, by omega⟩ (f13U0 j)) = (fun j ↦ cubeRestrict P 4 (face13HiMap j)) :=
      funext fun j ↦ by fin_cases j <;> rfl
    have h2 : (fun j ↦ cubeRestrict P ⟨4 + (2 : Fin 4).val, by omega⟩ (f13L1 j)) = (fun j ↦ cubeRestrict P 2 (face13HiMap j)) :=
      funext fun j ↦ by fin_cases j <;> rfl
    have h3 : (fun j ↦ cubeRestrict P ⟨4 + (2 : Fin 4).val, by omega⟩ (f13U1 j)) = (fun j ↦ cubeRestrict P 5 (face13HiMap j)) :=
      funext fun j ↦ by fin_cases j <;> rfl
    have h4 : (fun j ↦ cubeRestrict P ⟨4 + (2 : Fin 4).val, by omega⟩ (f13L3 j)) = (fun j ↦ cubeRestrict P 3 (face13HiMap j)) :=
      funext fun j ↦ by fin_cases j <;> rfl
    rw [h1, h2, h3, h4]; exact hI3'
  · exact (singleCube_coupled_pderiv_lo hirr hMA hvars hGA (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ha hb ha0 hb0 hpd_all hdet hκ0 hP 0 0 (by decide)).1

set_option maxHeartbeats 400000 in
private theorem face13_Q_of_sep [CharZero K]
    {P : MvPolynomial (Fin 8) K} {a b : MvPolynomial (Fin 4) K}
    (hb0 : b ≠ 0) (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    (hy7_0 : pderivFrac 0 (singleCubeCoord P 7) ≠ 0)
    (hI1_7 : slopeQ7 a b (fun j ↦ singleCubeCoord P (f13U1 j)) *
             slopeQ7 a b (fun j ↦ singleCubeCoord P (f13L0 j)) =
             slopeQ7 a b (fun j ↦ singleCubeCoord P (f13U3 j)) *
             slopeQ7 a b (fun j ↦ singleCubeCoord P (f13L1 j)))
    (hsep : pderivFrac 2 (pderivFrac 0 (slope4 1 a b) / slope4 1 a b) = 0 ∧
            pderivFrac 3 (pderivFrac 0 (slope4 1 a b) / slope4 1 a b) = 0 ∧
            pderivFrac 2 (pderivFrac 1 (slope4 1 a b) / slope4 1 a b) = 0 ∧
            pderivFrac 3 (pderivFrac 1 (slope4 1 a b) / slope4 1 a b) = 0) :
    ∃ (k : K) (F : RatF (Fin 4) K),
      k ≠ 0 ∧ F ≠ 0 ∧ pderivFrac 2 F = 0 ∧ pderivFrac 3 F = 0 ∧
      slope4 1 a b = algebraMap K (RatF (Fin 4) K) k * F / rat4Swap σ0123 F := by
  let eL0 := f13L0; let eL1 := f13L1; let eU1 := f13U1; let eU3 := f13U3
  have hinjL0 := aeval_singleCube_lo_injective (P := P) (emb := eL0) (by decide) (by decide)
  have hinjL1 := aeval_singleCube_lo_injective (P := P) (emb := eL1) (by decide) (by decide)
  have hinjU1 := aeval_singleCube_hi_injective (P := P) (emb := eU1) (by decide) (by decide) (by decide) 0 (by decide) hy7_0
  have hinjU3 := aeval_singleCube_hi_injective (P := P) (emb := eU3) (by decide) (by decide) (by decide) 0 (by decide) hy7_0
  let evL0 := liftEval4to7 (fun j ↦ singleCubeCoord P (eL0 j)) hinjL0
  let evL1 := liftEval4to7 (fun j ↦ singleCubeCoord P (eL1 j)) hinjL1
  let evU1 := liftEval4to7 (fun j ↦ singleCubeCoord P (eU1 j)) hinjU1
  let evU3 := liftEval4to7 (fun j ↦ singleCubeCoord P (eU3 j)) hinjU3
  set q4 := slope4 1 a b
  have hW_ne : ∀ j : Fin 4, wronsk4 j a b ≠ 0 := fun j ↦ wronsk4_ne_zero_of_pderivFrac hb0 (hpd_all j)
  have hq4_ne : q4 ≠ 0 := div_ne_zero (toRat_ne_zero_iff.mpr (hW_ne 1)) (toRat_ne_zero_iff.mpr (hW_ne 3))
  have hI1_ev : evU1 q4 * evL0 q4 = evU3 q4 * evL1 q4 := by
    dsimp only [evU1, evL0, evU3, evL1, q4]
    rw [liftEval4to7_slope4, liftEval4to7_slope4, liftEval4to7_slope4, liftEval4to7_slope4]; exact hI1_7
  obtain ⟨F, G, hF0, hG0, hF2, hF3, hG0', hG1', hqFG⟩ :=
    sep_mul_of_log_deriv_free 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      hq4_ne hsep.1 hsep.2.1 hsep.2.2.1 hsep.2.2.2
  have hL01_F : evL0 F = evL1 F :=
    liftEval4to7_eq_of_vars _ _ _ _ {0, 1}
      (fun t ht ↦ by fin_cases t <;> simp at ht ⊢; exact hF2; exact hF3)
      (fun t ht ↦ by fin_cases t <;> simp at ht <;> rfl)
  have hU13_G : evU1 G = evU3 G :=
    liftEval4to7_eq_of_vars _ _ _ _ {2, 3}
      (fun t ht ↦ by fin_cases t <;> simp at ht ⊢; exact hG0'; exact hG1')
      (fun t ht ↦ by fin_cases t <;> simp at ht <;> rfl)
  have hprod_eq : evU1 F * evL0 G = evU3 F * evL1 G := by
    rw [hqFG, map_mul, map_mul, map_mul, map_mul, hL01_F, hU13_G] at hI1_ev
    have h1 : evL1 F ≠ 0 := fun h0 ↦ hF0 (liftEval4to7_injective _ _ (h0.trans (map_zero _).symm))
    have h2 : evU3 G ≠ 0 := fun h0 ↦ hG0 (liftEval4to7_injective _ _ (h0.trans (map_zero _).symm))
    refine mul_right_cancel₀ (mul_ne_zero h1 h2) ?_; linear_combination hI1_ev
  have hU1_F : evU1 F = liftEval4to7 (fun t ↦ singleCubeCoord P (eL0 (σ0123 t)))
      (aeval_singleCube_lo_injective ((by decide : Function.Injective eL0).comp σ0123.injective)
        (fun t ↦ by fin_cases t <;> decide)) F :=
    liftEval4to7_eq_of_vars _ _ _ _ {0, 1}
      (fun t ht ↦ by fin_cases t <;> simp at ht ⊢; exact hF2; exact hF3)
      (fun t ht ↦ by fin_cases t <;> simp at ht <;> rfl)
  have hU3_F : evU3 F = liftEval4to7 (fun t ↦ singleCubeCoord P (eL1 (σ0123 t)))
      (aeval_singleCube_lo_injective ((by decide : Function.Injective eL1).comp σ0123.injective)
        (fun t ↦ by fin_cases t <;> decide)) F :=
    liftEval4to7_eq_of_vars _ _ _ _ {0, 1}
      (fun t ht ↦ by fin_cases t <;> simp at ht ⊢; exact hF2; exact hF3)
      (fun t ht ↦ by fin_cases t <;> simp at ht <;> rfl)
  rw [hU1_F, hU3_F] at hprod_eq
  obtain ⟨k, hk0, hk⟩ := swap_mul_eq_const_of_disjoint_eval 0 1 2 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) σ0123 (by decide) (by decide)
    hF0 hG0 hF2 hF3 hG0' hG1' (by decide) (by decide) (by decide) (by decide)
    ⟨by decide, by decide, by decide, by decide⟩ hprod_eq
  have hσF0 : rat4Swap σ0123 F ≠ 0 := fun h0 ↦ hF0 (rat4Swap_injective σ0123 (h0.trans (map_zero _).symm))
  have hG_eq : G = algebraMap K (RatF (Fin 4) K) k / rat4Swap σ0123 F := by
    rw [eq_div_iff hσF0, mul_comm]; exact hk
  exact ⟨k, F, hk0, hF0, hF2, hF3, by rw [hqFG, hG_eq]; ring⟩

set_option maxHeartbeats 400000 in
private theorem face13_R_of_sep [CharZero K]
    {P : MvPolynomial (Fin 8) K} {a b : MvPolynomial (Fin 4) K}
    (hb0 : b ≠ 0) (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    (hy7_0 : pderivFrac 0 (singleCubeCoord P 7) ≠ 0)
    (hI3_7 : slopeR7 a b (fun j ↦ singleCubeCoord P (f13U0 j)) *
             slopeR7 a b (fun j ↦ singleCubeCoord P (f13L1 j)) =
             slopeR7 a b (fun j ↦ singleCubeCoord P (f13U1 j)) *
             slopeR7 a b (fun j ↦ singleCubeCoord P (f13L3 j)))
    (hsep : pderivFrac 1 (pderivFrac 0 (slope4 2 a b) / slope4 2 a b) = 0 ∧
            pderivFrac 3 (pderivFrac 0 (slope4 2 a b) / slope4 2 a b) = 0 ∧
            pderivFrac 1 (pderivFrac 2 (slope4 2 a b) / slope4 2 a b) = 0 ∧
            pderivFrac 3 (pderivFrac 2 (slope4 2 a b) / slope4 2 a b) = 0) :
    ∃ (m : K) (A : RatF (Fin 4) K),
      m ≠ 0 ∧ A ≠ 0 ∧ pderivFrac 1 A = 0 ∧ pderivFrac 3 A = 0 ∧
      slope4 2 a b = algebraMap K (RatF (Fin 4) K) m * A / rat4Swap σ0213 A := by
  let eL1 := f13L1; let eL3 := f13L3; let eU0 := f13U0; let eU1 := f13U1
  have hinjL1 := aeval_singleCube_lo_injective (P := P) (emb := eL1) (by decide) (by decide)
  have hinjL3 := aeval_singleCube_lo_injective (P := P) (emb := eL3) (by decide) (by decide)
  have hinjU0 := aeval_singleCube_hi_injective (P := P) (emb := eU0) (by decide) (by decide) (by decide) 0 (by decide) hy7_0
  have hinjU1 := aeval_singleCube_hi_injective (P := P) (emb := eU1) (by decide) (by decide) (by decide) 0 (by decide) hy7_0
  let evL1 := liftEval4to7 (fun j ↦ singleCubeCoord P (eL1 j)) hinjL1
  let evL3 := liftEval4to7 (fun j ↦ singleCubeCoord P (eL3 j)) hinjL3
  let evU0 := liftEval4to7 (fun j ↦ singleCubeCoord P (eU0 j)) hinjU0
  let evU1 := liftEval4to7 (fun j ↦ singleCubeCoord P (eU1 j)) hinjU1
  set r4 := slope4 2 a b
  have hW_ne : ∀ j : Fin 4, wronsk4 j a b ≠ 0 := fun j ↦ wronsk4_ne_zero_of_pderivFrac hb0 (hpd_all j)
  have hr4_ne : r4 ≠ 0 := div_ne_zero (toRat_ne_zero_iff.mpr (hW_ne 2)) (toRat_ne_zero_iff.mpr (hW_ne 3))
  have hI3_ev : evU0 r4 * evL1 r4 = evU1 r4 * evL3 r4 := by
    dsimp only [evU0, evL1, evU1, evL3, r4]
    rw [liftEval4to7_slope4, liftEval4to7_slope4, liftEval4to7_slope4, liftEval4to7_slope4]; exact hI3_7
  obtain ⟨A, B, hA0, hB0, hA1, hA3, hB0', hB2', hrAB⟩ :=
    sep_mul_of_log_deriv_free 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      hr4_ne hsep.1 hsep.2.1 hsep.2.2.1 hsep.2.2.2
  have hL13_A : evL1 A = evL3 A :=
    liftEval4to7_eq_of_vars _ _ _ _ {0, 2}
      (fun t ht ↦ by fin_cases t <;> simp at ht ⊢; exact hA1; exact hA3)
      (fun t ht ↦ by fin_cases t <;> simp at ht <;> rfl)
  have hU01_B : evU0 B = evU1 B :=
    liftEval4to7_eq_of_vars _ _ _ _ {1, 3}
      (fun t ht ↦ by fin_cases t <;> simp at ht ⊢; exact hB0'; exact hB2')
      (fun t ht ↦ by fin_cases t <;> simp at ht <;> rfl)
  have hprod_eq : evU0 A * evL1 B = evU1 A * evL3 B := by
    rw [hrAB, map_mul, map_mul, map_mul, map_mul, hL13_A, hU01_B] at hI3_ev
    have h1 : evL3 A ≠ 0 := fun h0 ↦ hA0 (liftEval4to7_injective _ _ (h0.trans (map_zero _).symm))
    have h2 : evU1 B ≠ 0 := fun h0 ↦ hB0 (liftEval4to7_injective _ _ (h0.trans (map_zero _).symm))
    refine mul_right_cancel₀ (mul_ne_zero h1 h2) ?_; linear_combination hI3_ev
  have hU0_A : evU0 A = liftEval4to7 (fun t ↦ singleCubeCoord P (eL1 (σ0213 t)))
      (aeval_singleCube_lo_injective ((by decide : Function.Injective eL1).comp σ0213.injective)
        (fun t ↦ by fin_cases t <;> decide)) A :=
    liftEval4to7_eq_of_vars _ _ _ _ {0, 2}
      (fun t ht ↦ by fin_cases t <;> simp at ht ⊢; exact hA1; exact hA3)
      (fun t ht ↦ by fin_cases t <;> simp at ht <;> rfl)
  have hU1_A : evU1 A = liftEval4to7 (fun t ↦ singleCubeCoord P (eL3 (σ0213 t)))
      (aeval_singleCube_lo_injective ((by decide : Function.Injective eL3).comp σ0213.injective)
        (fun t ↦ by fin_cases t <;> decide)) A :=
    liftEval4to7_eq_of_vars _ _ _ _ {0, 2}
      (fun t ht ↦ by fin_cases t <;> simp at ht ⊢; exact hA1; exact hA3)
      (fun t ht ↦ by fin_cases t <;> simp at ht <;> rfl)
  rw [hU0_A, hU1_A] at hprod_eq
  obtain ⟨m, hm0, hm⟩ := swap_mul_eq_const_of_disjoint_eval 0 2 1 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) σ0213 (by decide) (by decide)
    hA0 hB0 hA1 hA3 hB0' hB2' (by decide) (by decide) (by decide) (by decide)
    ⟨by decide, by decide, by decide, by decide⟩ hprod_eq
  have hσA0 : rat4Swap σ0213 A ≠ 0 := fun h0 ↦ hA0 (rat4Swap_injective σ0213 (h0.trans (map_zero _).symm))
  have hB_eq : B = algebraMap K (RatF (Fin 4) K) m / rat4Swap σ0213 A := by
    rw [eq_div_iff hσA0, mul_comm]; exact hm
  exact ⟨m, A, hm0, hA0, hA1, hA3, by rw [hrAB, hB_eq]; ring⟩

set_option maxHeartbeats 400000 in
private theorem face13_Q_or_Rfree [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename face13LoMap a * (C p * rename face13HiMap b - C r * rename face13HiMap a) -
             rename face13LoMap b * (C s * rename face13HiMap a - C q * rename face13HiMap b)))
    (hy7_0 : pderivFrac 0 (singleCubeCoord P 7) ≠ 0)
    (hI1_7 : slopeQ7 a b (fun j ↦ singleCubeCoord P (f13U1 j)) *
             slopeQ7 a b (fun j ↦ singleCubeCoord P (f13L0 j)) =
             slopeQ7 a b (fun j ↦ singleCubeCoord P (f13U3 j)) *
             slopeQ7 a b (fun j ↦ singleCubeCoord P (f13L1 j))) :
    (∃ (k : K) (F : RatF (Fin 4) K),
      k ≠ 0 ∧ F ≠ 0 ∧ pderivFrac 2 F = 0 ∧ pderivFrac 3 F = 0 ∧
      slope4 1 a b = algebraMap K (RatF (Fin 4) K) k * F / rat4Swap σ0123 F) ∨
    (pderivFrac 0 (slope4 2 a b) = 0 ∧ pderivFrac 1 (slope4 2 a b) = 0) := by
  let eL0 := f13L0; let eL1 := f13L1; let eU1 := f13U1; let eU3 := f13U3
  have hinjL0 := aeval_singleCube_lo_injective (P := P) (emb := eL0) (by decide) (by decide)
  have hinjL1 := aeval_singleCube_lo_injective (P := P) (emb := eL1) (by decide) (by decide)
  have hinjU1 := aeval_singleCube_hi_injective (P := P) (emb := eU1) (by decide) (by decide) (by decide) 0 (by decide) hy7_0
  have hinjU3 := aeval_singleCube_hi_injective (P := P) (emb := eU3) (by decide) (by decide) (by decide) 0 (by decide) hy7_0
  let evL0 := liftEval4to7 (fun j ↦ singleCubeCoord P (eL0 j)) hinjL0
  let evL1 := liftEval4to7 (fun j ↦ singleCubeCoord P (eL1 j)) hinjL1
  let evU1 := liftEval4to7 (fun j ↦ singleCubeCoord P (eU1 j)) hinjU1
  let evU3 := liftEval4to7 (fun j ↦ singleCubeCoord P (eU3 j)) hinjU3
  set q4 := slope4 1 a b
  set r4 := slope4 2 a b
  have hW_ne : ∀ j : Fin 4, wronsk4 j a b ≠ 0 := fun j ↦ wronsk4_ne_zero_of_pderivFrac hb0 (hpd_all j)
  have hq4_ne : q4 ≠ 0 := div_ne_zero (toRat_ne_zero_iff.mpr (hW_ne 1)) (toRat_ne_zero_iff.mpr (hW_ne 3))
  have hI1_ev : evU1 q4 * evL0 q4 = evU3 q4 * evL1 q4 := by
    dsimp only [evU1, evL0, evU3, evL1, q4]
    rw [liftEval4to7_slope4, liftEval4to7_slope4, liftEval4to7_slope4, liftEval4to7_slope4]; exact hI1_7
  by_cases hsep :
      pderivFrac 2 (pderivFrac 0 q4 / q4) = 0 ∧ pderivFrac 3 (pderivFrac 0 q4 / q4) = 0 ∧
      pderivFrac 2 (pderivFrac 1 q4 / q4) = 0 ∧ pderivFrac 3 (pderivFrac 1 q4 / q4) = 0
  · exact Or.inl (face13_Q_of_sep hb0 hpd_all hy7_0 hI1_7 hsep)
  · right
    -- Apply `V_35 := ∂_3 - evL1 r4 * ∂_5` (kills `y_7` AND kills `evU1`, `evL0`!) to `hI1_ev`!
    set lam := evL1 r4
    have hlam_y7 : pderivFrac 3 (singleCubeCoord P 7) - lam * pderivFrac 5 (singleCubeCoord P 7) = 0 := by
      have hrat := singleCube_coupled_pderiv_lo_ratio hirr hMA hvars hGA (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) ha hb ha0 hb0 hpd_all hdet hκ0 hP
        2 3 3 5 (by decide) (by decide)
      have hlam_eq : lam = aeval (fun j ↦ singleCubeCoord P (face13LoMap j)) (wronsk4 2 a b) /
          aeval (fun j ↦ singleCubeCoord P (face13LoMap j)) (wronsk4 3 a b) := by
        dsimp only [lam, evL1, r4]; rw [liftEval4to7_slope4]; rfl
      have hW3 : aeval (fun j ↦ singleCubeCoord P (face13LoMap j)) (wronsk4 3 a b) ≠ 0 :=
        aeval_singleCube_lo_ne_zero (by decide) (by decide) (hW_ne 3)
      rw [hlam_eq]; refine mul_right_cancel₀ hW3 ?_; rw [zero_mul, sub_mul, mul_right_comm, div_mul_cancel₀ _ hW3]
      linear_combination hrat
    have hne_q : ∀ (ev : RatF (Fin 4) K →ₐ[K] RatF (Fin 7) K), Function.Injective ev → ev q4 ≠ 0 :=
      fun ev hi h0 ↦ hq4_ne (hi (h0.trans (map_zero _).symm))
    have hlog := vecField_log_eq_of_mul_eq 3 5 lam
      (hne_q evU1 (liftEval4to7_injective _ _)) (hne_q evL0 (liftEval4to7_injective _ _))
      (hne_q evU3 (liftEval4to7_injective _ _)) (hne_q evL1 (liftEval4to7_injective _ _)) hI1_ev
    have hkill_U1 : pderivFrac 3 (evU1 q4) / evU1 q4 - lam * (pderivFrac 5 (evU1 q4) / evU1 q4) = 0 := by
      rw [pderivFrac_div_self_liftEval4to7 3 _ _ hq4_ne, pderivFrac_div_self_liftEval4to7 5 _ _ hq4_ne,
        Fin.sum_univ_four, Fin.sum_univ_four,
        pderivFrac_singleCubeCoord_raw P 3 (eU1 0) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 3 (eU1 1) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 3 (eU1 2) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eU1 0) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eU1 1) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eU1 2) (by decide), if_neg (by decide)]
      change _ + evU1 (pderivFrac 3 q4 / q4) * pderivFrac 3 (singleCubeCoord P 7) -
        lam * (_ + evU1 (pderivFrac 3 q4 / q4) * pderivFrac 5 (singleCubeCoord P 7)) = 0
      linear_combination evU1 (pderivFrac 3 q4 / q4) * hlam_y7
    have hkill_L0 : pderivFrac 3 (evL0 q4) / evL0 q4 - lam * (pderivFrac 5 (evL0 q4) / evL0 q4) = 0 := by
      rw [pderivFrac_div_self_liftEval4to7 3 _ _ hq4_ne, pderivFrac_div_self_liftEval4to7 5 _ _ hq4_ne,
        Fin.sum_univ_four, Fin.sum_univ_four,
        pderivFrac_singleCubeCoord_raw P 3 (eL0 0) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 3 (eL0 1) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 3 (eL0 2) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 3 (eL0 3) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eL0 0) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eL0 1) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eL0 2) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eL0 3) (by decide), if_neg (by decide)]
      ring
    have hact_U3 : pderivFrac 3 (evU3 q4) / evU3 q4 - lam * (pderivFrac 5 (evU3 q4) / evU3 q4) =
        evU3 (pderivFrac 0 q4 / q4) - lam * evU3 (pderivFrac 1 q4 / q4) := by
      rw [pderivFrac_div_self_liftEval4to7 3 _ _ hq4_ne, pderivFrac_div_self_liftEval4to7 5 _ _ hq4_ne,
        Fin.sum_univ_four, Fin.sum_univ_four,
        pderivFrac_singleCubeCoord_raw P 3 (eU3 0) (by decide), if_pos (by decide),
        pderivFrac_singleCubeCoord_raw P 3 (eU3 1) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 3 (eU3 2) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eU3 0) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eU3 1) (by decide), if_pos (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eU3 2) (by decide), if_neg (by decide)]
      change _ + evU3 (pderivFrac 3 q4 / q4) * pderivFrac 3 (singleCubeCoord P 7) -
        lam * (_ + evU3 (pderivFrac 3 q4 / q4) * pderivFrac 5 (singleCubeCoord P 7)) = _
      linear_combination evU3 (pderivFrac 3 q4 / q4) * hlam_y7
    have hact_L1 : pderivFrac 3 (evL1 q4) / evL1 q4 - lam * (pderivFrac 5 (evL1 q4) / evL1 q4) =
        evL1 (pderivFrac 2 q4 / q4) - lam * evL1 (pderivFrac 3 q4 / q4) := by
      rw [pderivFrac_div_self_liftEval4to7 3 _ _ hq4_ne, pderivFrac_div_self_liftEval4to7 5 _ _ hq4_ne,
        Fin.sum_univ_four, Fin.sum_univ_four,
        pderivFrac_singleCubeCoord_raw P 3 (eL1 0) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 3 (eL1 1) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 3 (eL1 2) (by decide), if_pos (by decide),
        pderivFrac_singleCubeCoord_raw P 3 (eL1 3) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eL1 0) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eL1 1) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eL1 2) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eL1 3) (by decide), if_pos (by decide)]
      ring
    rw [hkill_U1, hkill_L0, zero_add, hact_U3, hact_L1] at hlog
    -- Differentiate `hlog` wrt `u = 2` (moves ONLY `y_7`, kills `evL1`!) and
    -- `V_62 := ∂_6 - (∂_6 y_7 / ∂_2 y_7) * ∂_2` (moves ONLY `X 6`, kills `y_7` and `evL1`!)!
    have hy7_2 : pderivFrac 2 (singleCubeCoord P 7) ≠ 0 := by
      have h := singleCube_coupled_pderiv_hi hirr hMA hvars hGA (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 0 (by decide) 2 (by decide)
      rw [h, neg_ne_zero]
      have h0' : evU1 (slope4 0 a b) ≠ 0 := fun hz ↦
        (div_ne_zero (toRat_ne_zero_iff.mpr (hW_ne 0)) (toRat_ne_zero_iff.mpr (hW_ne 3)))
          (liftEval4to7_injective _ _ (hz.trans (map_zero _).symm))
      dsimp only [evU1] at h0'; rw [liftEval4to7_slope4] at h0'; exact h0'
    have hkill_L1_26 : ∀ (u : Fin 7), u = 2 ∨ u = 6 → ∀ f : RatF (Fin 4) K, pderivFrac u (evL1 f) = 0 := by
      intro u hu f; rw [pderivFrac_liftEval4to7]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hne : eL1 t ≠ u.castSucc := by rcases hu with rfl | rfl <;> fin_cases t <;> decide
      rw [pderivFrac_singleCubeCoord_raw P u (eL1 t) (by fin_cases t <;> decide), if_neg hne, mul_zero]
    have h3_eq : evU3 (pderivFrac 3 (pderivFrac 0 q4 / q4)) = lam * evU3 (pderivFrac 3 (pderivFrac 1 q4 / q4)) := by
      have hpd := congrArg (pderivFrac 2) hlog
      have hU3_2 : ∀ f : RatF (Fin 4) K,
          pderivFrac 2 (evU3 f) = evU3 (pderivFrac 3 f) * pderivFrac 2 (singleCubeCoord P 7) := fun f ↦ by
        rw [pderivFrac_liftEval4to7, Fin.sum_univ_four,
          pderivFrac_singleCubeCoord_raw P 2 (eU3 0) (by decide), if_neg (by decide),
          pderivFrac_singleCubeCoord_raw P 2 (eU3 1) (by decide), if_neg (by decide),
          pderivFrac_singleCubeCoord_raw P 2 (eU3 2) (by decide), if_neg (by decide)]
        simp only [mul_zero, zero_add]; rfl
      rw [pderivFrac_zero, pderivFrac_add, pderivFrac_sub, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul,
        hkill_L1_26 2 (Or.inl rfl), hkill_L1_26 2 (Or.inl rfl), hkill_L1_26 2 (Or.inl rfl),
        hU3_2, hU3_2] at hpd
      refine mul_right_cancel₀ hy7_2 ?_; linear_combination -hpd
    have h2_eq : evU3 (pderivFrac 2 (pderivFrac 0 q4 / q4)) = lam * evU3 (pderivFrac 2 (pderivFrac 1 q4 / q4)) := by
      set μ : RatF (Fin 7) K := pderivFrac 6 (singleCubeCoord P 7) / pderivFrac 2 (singleCubeCoord P 7)
      have hμ_y7 : pderivFrac 6 (singleCubeCoord P 7) - μ * pderivFrac 2 (singleCubeCoord P 7) = 0 := by
        dsimp only [μ]; rw [div_mul_cancel₀ _ hy7_2, sub_self]
      have hU3_V : ∀ f : RatF (Fin 4) K, pderivFrac 6 (evU3 f) - μ * pderivFrac 2 (evU3 f) = evU3 (pderivFrac 2 f) := fun f ↦ by
        rw [pderivFrac_liftEval4to7 6, pderivFrac_liftEval4to7 2, Fin.sum_univ_four, Fin.sum_univ_four,
          pderivFrac_singleCubeCoord_raw P 6 (eU3 0) (by decide), if_neg (by decide),
          pderivFrac_singleCubeCoord_raw P 6 (eU3 1) (by decide), if_neg (by decide),
          pderivFrac_singleCubeCoord_raw P 6 (eU3 2) (by decide), if_pos (by decide),
          pderivFrac_singleCubeCoord_raw P 2 (eU3 0) (by decide), if_neg (by decide),
          pderivFrac_singleCubeCoord_raw P 2 (eU3 1) (by decide), if_neg (by decide),
          pderivFrac_singleCubeCoord_raw P 2 (eU3 2) (by decide), if_neg (by decide)]
        change _ + evU3 (pderivFrac 3 f) * pderivFrac 6 (singleCubeCoord P 7) -
          μ * (_ + evU3 (pderivFrac 3 f) * pderivFrac 2 (singleCubeCoord P 7)) = evU3 (pderivFrac 2 f)
        linear_combination evU3 (pderivFrac 3 f) * hμ_y7
      have hpd6 := congrArg (pderivFrac 6) hlog
      have hpd2 := congrArg (pderivFrac 2) hlog
      rw [pderivFrac_zero, pderivFrac_add, pderivFrac_sub, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul,
        hkill_L1_26 6 (Or.inr rfl), hkill_L1_26 6 (Or.inr rfl), hkill_L1_26 6 (Or.inr rfl)] at hpd6
      rw [pderivFrac_zero, pderivFrac_add, pderivFrac_sub, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul,
        hkill_L1_26 2 (Or.inl rfl), hkill_L1_26 2 (Or.inl rfl), hkill_L1_26 2 (Or.inl rfl)] at hpd2
      have hcomb : (pderivFrac 6 (evU3 (pderivFrac 0 q4 / q4)) - μ * pderivFrac 2 (evU3 (pderivFrac 0 q4 / q4))) -
          lam * (pderivFrac 6 (evU3 (pderivFrac 1 q4 / q4)) - μ * pderivFrac 2 (evU3 (pderivFrac 1 q4 / q4))) = 0 := by
        linear_combination -(hpd6 - μ * hpd2)
      rw [hU3_V, hU3_V] at hcomb; linear_combination hcomb
    have hex_nz : pderivFrac 2 (pderivFrac 1 q4 / q4) ≠ 0 ∨ pderivFrac 3 (pderivFrac 1 q4 / q4) ≠ 0 := by
      by_contra hboth; push Not at hboth
      apply hsep
      have h20 : pderivFrac 2 (pderivFrac 0 q4 / q4) = 0 := by
        rw [hboth.1, map_zero, mul_zero] at h2_eq
        exact liftEval4to7_injective _ _ (h2_eq.trans (map_zero _).symm)
      have h30 : pderivFrac 3 (pderivFrac 0 q4 / q4) = 0 := by
        rw [hboth.2, map_zero, mul_zero] at h3_eq
        exact liftEval4to7_injective _ _ (h3_eq.trans (map_zero _).symm)
      exact ⟨h20, h30, hboth.1, hboth.2⟩
    -- Apply `V_{u, 2} := ∂_u - (∂_u y_7 / ∂_2 y_7) * ∂_2` for `u = 0` (slot 0 of `eL1`) and `u = 1` (slot 1 of `eL1`)!
    -- `V_{u, 2}` kills `y_7` and `X 3, X 5, X 6` (all of `evU3`!), and moves ONLY `eL1 k`!
    have hr_kill : ∀ (k : Fin 4) (u : Fin 7), (k = 0 ∧ u = 0) ∨ (k = 1 ∧ u = 1) → pderivFrac k r4 = 0 := by
      intro k u hku
      set μ : RatF (Fin 7) K := pderivFrac u (singleCubeCoord P 7) / pderivFrac 2 (singleCubeCoord P 7)
      have hμ_y7 : pderivFrac u (singleCubeCoord P 7) - μ * pderivFrac 2 (singleCubeCoord P 7) = 0 := by
        dsimp only [μ]; rw [div_mul_cancel₀ _ hy7_2, sub_self]
      have hV_U3 : ∀ f : RatF (Fin 4) K, pderivFrac u (evU3 f) - μ * pderivFrac 2 (evU3 f) = 0 := fun f ↦ by
        rw [pderivFrac_liftEval4to7 u, pderivFrac_liftEval4to7 2, Fin.sum_univ_four, Fin.sum_univ_four]
        have hne_u : ∀ t : Fin 4, t ≠ 3 → eU3 t ≠ u.castSucc := fun t ht ↦ by
          rcases hku with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases t <;> simp at ht <;> decide
        rw [pderivFrac_singleCubeCoord_raw P u (eU3 0) (by decide), if_neg (hne_u 0 (by decide)),
          pderivFrac_singleCubeCoord_raw P u (eU3 1) (by decide), if_neg (hne_u 1 (by decide)),
          pderivFrac_singleCubeCoord_raw P u (eU3 2) (by decide), if_neg (hne_u 2 (by decide)),
          pderivFrac_singleCubeCoord_raw P 2 (eU3 0) (by decide), if_neg (by decide),
          pderivFrac_singleCubeCoord_raw P 2 (eU3 1) (by decide), if_neg (by decide),
          pderivFrac_singleCubeCoord_raw P 2 (eU3 2) (by decide), if_neg (by decide)]
        change _ + evU3 (pderivFrac 3 f) * pderivFrac u (singleCubeCoord P 7) -
          μ * (_ + evU3 (pderivFrac 3 f) * pderivFrac 2 (singleCubeCoord P 7)) = 0
        linear_combination evU3 (pderivFrac 3 f) * hμ_y7
      have hV_lam : pderivFrac u lam - μ * pderivFrac 2 lam = evL1 (pderivFrac k r4) := by
        dsimp only [lam]; rw [hkill_L1_26 2 (Or.inl rfl), mul_zero, sub_zero,
          pderivFrac_liftEval4to7, Finset.sum_eq_single k]
        · have heq : eL1 k = u.castSucc := by rcases hku with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
          rw [pderivFrac_singleCubeCoord_raw P u (eL1 k) (by fin_cases k <;> decide), if_pos heq, mul_one]
        · intro t _ hne_t
          have hne : eL1 t ≠ u.castSucc := by
            rcases hku with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (fin_cases t <;> first | exact absurd rfl hne_t | decide)
          rw [pderivFrac_singleCubeCoord_raw P u (eL1 t) (by fin_cases t <;> decide), if_neg hne, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      have hzero : evL1 (pderivFrac k r4) = 0 := by
        rcases hex_nz with hnz | hnz
        · have hVu := congrArg (pderivFrac u) h2_eq
          have hV2 := congrArg (pderivFrac 2) h2_eq
          rw [pderivFrac_mul] at hVu hV2
          have hcomb : (pderivFrac u (evU3 (pderivFrac 2 (pderivFrac 0 q4 / q4))) -
              μ * pderivFrac 2 (evU3 (pderivFrac 2 (pderivFrac 0 q4 / q4)))) =
              (pderivFrac u lam - μ * pderivFrac 2 lam) * evU3 (pderivFrac 2 (pderivFrac 1 q4 / q4)) +
              lam * (pderivFrac u (evU3 (pderivFrac 2 (pderivFrac 1 q4 / q4))) -
                μ * pderivFrac 2 (evU3 (pderivFrac 2 (pderivFrac 1 q4 / q4)))) := by
            linear_combination hVu - μ * hV2
          rw [hV_U3, hV_U3, hV_lam, mul_zero, add_zero] at hcomb
          exact (mul_eq_zero.mp hcomb.symm).resolve_right
            (fun h0' ↦ hnz (liftEval4to7_injective _ _ (h0'.trans (map_zero _).symm)))
        · have hVu := congrArg (pderivFrac u) h3_eq
          have hV2 := congrArg (pderivFrac 2) h3_eq
          rw [pderivFrac_mul] at hVu hV2
          have hcomb : (pderivFrac u (evU3 (pderivFrac 3 (pderivFrac 0 q4 / q4))) -
              μ * pderivFrac 2 (evU3 (pderivFrac 3 (pderivFrac 0 q4 / q4)))) =
              (pderivFrac u lam - μ * pderivFrac 2 lam) * evU3 (pderivFrac 3 (pderivFrac 1 q4 / q4)) +
              lam * (pderivFrac u (evU3 (pderivFrac 3 (pderivFrac 1 q4 / q4))) -
                μ * pderivFrac 2 (evU3 (pderivFrac 3 (pderivFrac 1 q4 / q4)))) := by
            linear_combination hVu - μ * hV2
          rw [hV_U3, hV_U3, hV_lam, mul_zero, add_zero] at hcomb
          exact (mul_eq_zero.mp hcomb.symm).resolve_right
            (fun h0' ↦ hnz (liftEval4to7_injective _ _ (h0'.trans (map_zero _).symm)))
      exact liftEval4to7_injective _ _ (hzero.trans (map_zero _).symm)
    exact ⟨hr_kill 0 0 (Or.inl ⟨rfl, rfl⟩), hr_kill 1 1 (Or.inr ⟨rfl, rfl⟩)⟩

set_option maxHeartbeats 400000 in
private theorem face13_R_or_Qfree [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename face13LoMap a * (C p * rename face13HiMap b - C r * rename face13HiMap a) -
             rename face13LoMap b * (C s * rename face13HiMap a - C q * rename face13HiMap b)))
    (hy7_0 : pderivFrac 0 (singleCubeCoord P 7) ≠ 0)
    (hI3_7 : slopeR7 a b (fun j ↦ singleCubeCoord P (f13U0 j)) *
             slopeR7 a b (fun j ↦ singleCubeCoord P (f13L1 j)) =
             slopeR7 a b (fun j ↦ singleCubeCoord P (f13U1 j)) *
             slopeR7 a b (fun j ↦ singleCubeCoord P (f13L3 j))) :
    (∃ (m : K) (A : RatF (Fin 4) K),
      m ≠ 0 ∧ A ≠ 0 ∧ pderivFrac 1 A = 0 ∧ pderivFrac 3 A = 0 ∧
      slope4 2 a b = algebraMap K (RatF (Fin 4) K) m * A / rat4Swap σ0213 A) ∨
    (pderivFrac 0 (slope4 1 a b) = 0 ∧ pderivFrac 2 (slope4 1 a b) = 0) := by
  let eL1 := f13L1; let eL3 := f13L3; let eU0 := f13U0; let eU1 := f13U1
  have hinjL1 := aeval_singleCube_lo_injective (P := P) (emb := eL1) (by decide) (by decide)
  have hinjL3 := aeval_singleCube_lo_injective (P := P) (emb := eL3) (by decide) (by decide)
  have hinjU0 := aeval_singleCube_hi_injective (P := P) (emb := eU0) (by decide) (by decide) (by decide) 0 (by decide) hy7_0
  have hinjU1 := aeval_singleCube_hi_injective (P := P) (emb := eU1) (by decide) (by decide) (by decide) 0 (by decide) hy7_0
  let evL1 := liftEval4to7 (fun j ↦ singleCubeCoord P (eL1 j)) hinjL1
  let evL3 := liftEval4to7 (fun j ↦ singleCubeCoord P (eL3 j)) hinjL3
  let evU0 := liftEval4to7 (fun j ↦ singleCubeCoord P (eU0 j)) hinjU0
  let evU1 := liftEval4to7 (fun j ↦ singleCubeCoord P (eU1 j)) hinjU1
  set q4 := slope4 1 a b
  set r4 := slope4 2 a b
  have hW_ne : ∀ j : Fin 4, wronsk4 j a b ≠ 0 := fun j ↦ wronsk4_ne_zero_of_pderivFrac hb0 (hpd_all j)
  have hr4_ne : r4 ≠ 0 := div_ne_zero (toRat_ne_zero_iff.mpr (hW_ne 2)) (toRat_ne_zero_iff.mpr (hW_ne 3))
  have hI3_ev : evU0 r4 * evL1 r4 = evU1 r4 * evL3 r4 := by
    dsimp only [evU0, evL1, evU1, evL3, r4]
    rw [liftEval4to7_slope4, liftEval4to7_slope4, liftEval4to7_slope4, liftEval4to7_slope4]; exact hI3_7
  by_cases hsep :
      pderivFrac 1 (pderivFrac 0 r4 / r4) = 0 ∧ pderivFrac 3 (pderivFrac 0 r4 / r4) = 0 ∧
      pderivFrac 1 (pderivFrac 2 r4 / r4) = 0 ∧ pderivFrac 3 (pderivFrac 2 r4 / r4) = 0
  · exact Or.inl (face13_R_of_sep hb0 hpd_all hy7_0 hI3_7 hsep)
  · right
    -- Apply `V_15 := ∂_1 - evL1 q4 * ∂_5` (kills `y_7` AND kills `evU1`, `evL3`!) to `hI3_ev`!
    set lam := evL1 q4
    have hlam_y7 : pderivFrac 1 (singleCubeCoord P 7) - lam * pderivFrac 5 (singleCubeCoord P 7) = 0 := by
      have hrat := singleCube_coupled_pderiv_lo_ratio hirr hMA hvars hGA (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) ha hb ha0 hb0 hpd_all hdet hκ0 hP
        1 3 1 5 (by decide) (by decide)
      have hlam_eq : lam = aeval (fun j ↦ singleCubeCoord P (face13LoMap j)) (wronsk4 1 a b) /
          aeval (fun j ↦ singleCubeCoord P (face13LoMap j)) (wronsk4 3 a b) := by
        dsimp only [lam, evL1, q4]; rw [liftEval4to7_slope4]; rfl
      have hW3 : aeval (fun j ↦ singleCubeCoord P (face13LoMap j)) (wronsk4 3 a b) ≠ 0 :=
        aeval_singleCube_lo_ne_zero (by decide) (by decide) (hW_ne 3)
      rw [hlam_eq]; refine mul_right_cancel₀ hW3 ?_; rw [zero_mul, sub_mul, mul_right_comm, div_mul_cancel₀ _ hW3]
      linear_combination hrat
    have hne_r : ∀ (ev : RatF (Fin 4) K →ₐ[K] RatF (Fin 7) K), Function.Injective ev → ev r4 ≠ 0 :=
      fun ev hi h0 ↦ hr4_ne (hi (h0.trans (map_zero _).symm))
    have hlog := vecField_log_eq_of_mul_eq 1 5 lam
      (hne_r evU0 (liftEval4to7_injective _ _)) (hne_r evL1 (liftEval4to7_injective _ _))
      (hne_r evU1 (liftEval4to7_injective _ _)) (hne_r evL3 (liftEval4to7_injective _ _)) hI3_ev
    have hkill_U1 : pderivFrac 1 (evU1 r4) / evU1 r4 - lam * (pderivFrac 5 (evU1 r4) / evU1 r4) = 0 := by
      rw [pderivFrac_div_self_liftEval4to7 1 _ _ hr4_ne, pderivFrac_div_self_liftEval4to7 5 _ _ hr4_ne,
        Fin.sum_univ_four, Fin.sum_univ_four,
        pderivFrac_singleCubeCoord_raw P 1 (eU1 0) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 1 (eU1 1) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 1 (eU1 2) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eU1 0) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eU1 1) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eU1 2) (by decide), if_neg (by decide)]
      change _ + evU1 (pderivFrac 3 r4 / r4) * pderivFrac 1 (singleCubeCoord P 7) -
        lam * (_ + evU1 (pderivFrac 3 r4 / r4) * pderivFrac 5 (singleCubeCoord P 7)) = 0
      linear_combination evU1 (pderivFrac 3 r4 / r4) * hlam_y7
    have hkill_L3 : pderivFrac 1 (evL3 r4) / evL3 r4 - lam * (pderivFrac 5 (evL3 r4) / evL3 r4) = 0 := by
      rw [pderivFrac_div_self_liftEval4to7 1 _ _ hr4_ne, pderivFrac_div_self_liftEval4to7 5 _ _ hr4_ne,
        Fin.sum_univ_four, Fin.sum_univ_four,
        pderivFrac_singleCubeCoord_raw P 1 (eL3 0) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 1 (eL3 1) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 1 (eL3 2) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 1 (eL3 3) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eL3 0) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eL3 1) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eL3 2) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eL3 3) (by decide), if_neg (by decide)]
      ring
    have hact_U0 : pderivFrac 1 (evU0 r4) / evU0 r4 - lam * (pderivFrac 5 (evU0 r4) / evU0 r4) =
        evU0 (pderivFrac 0 r4 / r4) - lam * evU0 (pderivFrac 2 r4 / r4) := by
      rw [pderivFrac_div_self_liftEval4to7 1 _ _ hr4_ne, pderivFrac_div_self_liftEval4to7 5 _ _ hr4_ne,
        Fin.sum_univ_four, Fin.sum_univ_four,
        pderivFrac_singleCubeCoord_raw P 1 (eU0 0) (by decide), if_pos (by decide),
        pderivFrac_singleCubeCoord_raw P 1 (eU0 1) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 1 (eU0 2) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eU0 0) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eU0 1) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eU0 2) (by decide), if_pos (by decide)]
      change _ + evU0 (pderivFrac 3 r4 / r4) * pderivFrac 1 (singleCubeCoord P 7) -
        lam * (_ + evU0 (pderivFrac 3 r4 / r4) * pderivFrac 5 (singleCubeCoord P 7)) = _
      linear_combination evU0 (pderivFrac 3 r4 / r4) * hlam_y7
    have hact_L1 : pderivFrac 1 (evL1 r4) / evL1 r4 - lam * (pderivFrac 5 (evL1 r4) / evL1 r4) =
        evL1 (pderivFrac 1 r4 / r4) - lam * evL1 (pderivFrac 3 r4 / r4) := by
      rw [pderivFrac_div_self_liftEval4to7 1 _ _ hr4_ne, pderivFrac_div_self_liftEval4to7 5 _ _ hr4_ne,
        Fin.sum_univ_four, Fin.sum_univ_four,
        pderivFrac_singleCubeCoord_raw P 1 (eL1 0) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 1 (eL1 1) (by decide), if_pos (by decide),
        pderivFrac_singleCubeCoord_raw P 1 (eL1 2) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 1 (eL1 3) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eL1 0) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eL1 1) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eL1 2) (by decide), if_neg (by decide),
        pderivFrac_singleCubeCoord_raw P 5 (eL1 3) (by decide), if_pos (by decide)]
      ring
    rw [hkill_U1, hkill_L3, zero_add, hact_U0, hact_L1] at hlog
    have hy7_2 : pderivFrac 2 (singleCubeCoord P 7) ≠ 0 := by
      have h := singleCube_coupled_pderiv_hi hirr hMA hvars hGA (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 0 (by decide) 2 (by decide)
      rw [h, neg_ne_zero]
      have h0' : evU1 (slope4 0 a b) ≠ 0 := fun hz ↦
        (div_ne_zero (toRat_ne_zero_iff.mpr (hW_ne 0)) (toRat_ne_zero_iff.mpr (hW_ne 3)))
          (liftEval4to7_injective _ _ (hz.trans (map_zero _).symm))
      dsimp only [evU1] at h0'; rw [liftEval4to7_slope4] at h0'; exact h0'
    have hkill_L1_24 : ∀ (u : Fin 7), u = 2 ∨ u = 4 → ∀ f : RatF (Fin 4) K, pderivFrac u (evL1 f) = 0 := by
      intro u hu f; rw [pderivFrac_liftEval4to7]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hne : eL1 t ≠ u.castSucc := by rcases hu with rfl | rfl <;> fin_cases t <;> decide
      rw [pderivFrac_singleCubeCoord_raw P u (eL1 t) (by fin_cases t <;> decide), if_neg hne, mul_zero]
    have h3_eq : evU0 (pderivFrac 3 (pderivFrac 0 r4 / r4)) = lam * evU0 (pderivFrac 3 (pderivFrac 2 r4 / r4)) := by
      have hpd := congrArg (pderivFrac 2) hlog
      have hU0_2 : ∀ f : RatF (Fin 4) K,
          pderivFrac 2 (evU0 f) = evU0 (pderivFrac 3 f) * pderivFrac 2 (singleCubeCoord P 7) := fun f ↦ by
        rw [pderivFrac_liftEval4to7, Fin.sum_univ_four,
          pderivFrac_singleCubeCoord_raw P 2 (eU0 0) (by decide), if_neg (by decide),
          pderivFrac_singleCubeCoord_raw P 2 (eU0 1) (by decide), if_neg (by decide),
          pderivFrac_singleCubeCoord_raw P 2 (eU0 2) (by decide), if_neg (by decide)]
        simp only [mul_zero, zero_add]; rfl
      rw [pderivFrac_zero, pderivFrac_add, pderivFrac_sub, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul,
        hkill_L1_24 2 (Or.inl rfl), hkill_L1_24 2 (Or.inl rfl), hkill_L1_24 2 (Or.inl rfl),
        hU0_2, hU0_2] at hpd
      refine mul_right_cancel₀ hy7_2 ?_; linear_combination hpd
    have h1_eq : evU0 (pderivFrac 1 (pderivFrac 0 r4 / r4)) = lam * evU0 (pderivFrac 1 (pderivFrac 2 r4 / r4)) := by
      set μ : RatF (Fin 7) K := pderivFrac 4 (singleCubeCoord P 7) / pderivFrac 2 (singleCubeCoord P 7)
      have hμ_y7 : pderivFrac 4 (singleCubeCoord P 7) - μ * pderivFrac 2 (singleCubeCoord P 7) = 0 := by
        dsimp only [μ]; rw [div_mul_cancel₀ _ hy7_2, sub_self]
      have hU0_V : ∀ f : RatF (Fin 4) K, pderivFrac 4 (evU0 f) - μ * pderivFrac 2 (evU0 f) = evU0 (pderivFrac 1 f) := fun f ↦ by
        rw [pderivFrac_liftEval4to7 4, pderivFrac_liftEval4to7 2, Fin.sum_univ_four, Fin.sum_univ_four,
          pderivFrac_singleCubeCoord_raw P 4 (eU0 0) (by decide), if_neg (by decide),
          pderivFrac_singleCubeCoord_raw P 4 (eU0 1) (by decide), if_pos (by decide),
          pderivFrac_singleCubeCoord_raw P 4 (eU0 2) (by decide), if_neg (by decide),
          pderivFrac_singleCubeCoord_raw P 2 (eU0 0) (by decide), if_neg (by decide),
          pderivFrac_singleCubeCoord_raw P 2 (eU0 1) (by decide), if_neg (by decide),
          pderivFrac_singleCubeCoord_raw P 2 (eU0 2) (by decide), if_neg (by decide)]
        change _ + evU0 (pderivFrac 3 f) * pderivFrac 4 (singleCubeCoord P 7) -
          μ * (_ + evU0 (pderivFrac 3 f) * pderivFrac 2 (singleCubeCoord P 7)) = evU0 (pderivFrac 1 f)
        linear_combination evU0 (pderivFrac 3 f) * hμ_y7
      have hpd4 := congrArg (pderivFrac 4) hlog
      have hpd2 := congrArg (pderivFrac 2) hlog
      rw [pderivFrac_zero, pderivFrac_add, pderivFrac_sub, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul,
        hkill_L1_24 4 (Or.inr rfl), hkill_L1_24 4 (Or.inr rfl), hkill_L1_24 4 (Or.inr rfl)] at hpd4
      rw [pderivFrac_zero, pderivFrac_add, pderivFrac_sub, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul,
        hkill_L1_24 2 (Or.inl rfl), hkill_L1_24 2 (Or.inl rfl), hkill_L1_24 2 (Or.inl rfl)] at hpd2
      have hcomb : (pderivFrac 4 (evU0 (pderivFrac 0 r4 / r4)) - μ * pderivFrac 2 (evU0 (pderivFrac 0 r4 / r4))) -
          lam * (pderivFrac 4 (evU0 (pderivFrac 2 r4 / r4)) - μ * pderivFrac 2 (evU0 (pderivFrac 2 r4 / r4))) = 0 := by
        linear_combination hpd4 - μ * hpd2
      rw [hU0_V, hU0_V] at hcomb; linear_combination hcomb
    have hex_nz : pderivFrac 1 (pderivFrac 2 r4 / r4) ≠ 0 ∨ pderivFrac 3 (pderivFrac 2 r4 / r4) ≠ 0 := by
      by_contra hboth; push Not at hboth
      apply hsep
      have h10 : pderivFrac 1 (pderivFrac 0 r4 / r4) = 0 := by
        rw [hboth.1, map_zero, mul_zero] at h1_eq
        exact liftEval4to7_injective _ _ (h1_eq.trans (map_zero _).symm)
      have h30 : pderivFrac 3 (pderivFrac 0 r4 / r4) = 0 := by
        rw [hboth.2, map_zero, mul_zero] at h3_eq
        exact liftEval4to7_injective _ _ (h3_eq.trans (map_zero _).symm)
      exact ⟨h10, h30, hboth.1, hboth.2⟩
    have hq_kill : ∀ (k : Fin 4) (u : Fin 7), (k = 0 ∧ u = 0) ∨ (k = 2 ∧ u = 3) → pderivFrac k q4 = 0 := by
      intro k u hku
      set μ : RatF (Fin 7) K := pderivFrac u (singleCubeCoord P 7) / pderivFrac 2 (singleCubeCoord P 7)
      have hμ_y7 : pderivFrac u (singleCubeCoord P 7) - μ * pderivFrac 2 (singleCubeCoord P 7) = 0 := by
        dsimp only [μ]; rw [div_mul_cancel₀ _ hy7_2, sub_self]
      have hV_U0 : ∀ f : RatF (Fin 4) K, pderivFrac u (evU0 f) - μ * pderivFrac 2 (evU0 f) = 0 := fun f ↦ by
        rw [pderivFrac_liftEval4to7 u, pderivFrac_liftEval4to7 2, Fin.sum_univ_four, Fin.sum_univ_four]
        have hne_u : ∀ t : Fin 4, t ≠ 3 → eU0 t ≠ u.castSucc := fun t ht ↦ by
          rcases hku with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases t <;> simp at ht <;> decide
        rw [pderivFrac_singleCubeCoord_raw P u (eU0 0) (by decide), if_neg (hne_u 0 (by decide)),
          pderivFrac_singleCubeCoord_raw P u (eU0 1) (by decide), if_neg (hne_u 1 (by decide)),
          pderivFrac_singleCubeCoord_raw P u (eU0 2) (by decide), if_neg (hne_u 2 (by decide)),
          pderivFrac_singleCubeCoord_raw P 2 (eU0 0) (by decide), if_neg (by decide),
          pderivFrac_singleCubeCoord_raw P 2 (eU0 1) (by decide), if_neg (by decide),
          pderivFrac_singleCubeCoord_raw P 2 (eU0 2) (by decide), if_neg (by decide)]
        change _ + evU0 (pderivFrac 3 f) * pderivFrac u (singleCubeCoord P 7) -
          μ * (_ + evU0 (pderivFrac 3 f) * pderivFrac 2 (singleCubeCoord P 7)) = 0
        linear_combination evU0 (pderivFrac 3 f) * hμ_y7
      have hV_lam : pderivFrac u lam - μ * pderivFrac 2 lam = evL1 (pderivFrac k q4) := by
        dsimp only [lam]; rw [hkill_L1_24 2 (Or.inl rfl), mul_zero, sub_zero,
          pderivFrac_liftEval4to7, Finset.sum_eq_single k]
        · have heq : eL1 k = u.castSucc := by rcases hku with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
          rw [pderivFrac_singleCubeCoord_raw P u (eL1 k) (by fin_cases k <;> decide), if_pos heq, mul_one]
        · intro t _ hne_t
          have hne : eL1 t ≠ u.castSucc := by
            rcases hku with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (fin_cases t <;> first | exact absurd rfl hne_t | decide)
          rw [pderivFrac_singleCubeCoord_raw P u (eL1 t) (by fin_cases t <;> decide), if_neg hne, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      have hzero : evL1 (pderivFrac k q4) = 0 := by
        rcases hex_nz with hnz | hnz
        · have hVu := congrArg (pderivFrac u) h1_eq
          have hV2 := congrArg (pderivFrac 2) h1_eq
          rw [pderivFrac_mul] at hVu hV2
          have hcomb : (pderivFrac u (evU0 (pderivFrac 1 (pderivFrac 0 r4 / r4))) -
              μ * pderivFrac 2 (evU0 (pderivFrac 1 (pderivFrac 0 r4 / r4)))) =
              (pderivFrac u lam - μ * pderivFrac 2 lam) * evU0 (pderivFrac 1 (pderivFrac 2 r4 / r4)) +
              lam * (pderivFrac u (evU0 (pderivFrac 1 (pderivFrac 2 r4 / r4))) -
                μ * pderivFrac 2 (evU0 (pderivFrac 1 (pderivFrac 2 r4 / r4)))) := by
            linear_combination hVu - μ * hV2
          rw [hV_U0, hV_U0, hV_lam, mul_zero, add_zero] at hcomb
          exact (mul_eq_zero.mp hcomb.symm).resolve_right
            (fun h0' ↦ hnz (liftEval4to7_injective _ _ (h0'.trans (map_zero _).symm)))
        · have hVu := congrArg (pderivFrac u) h3_eq
          have hV2 := congrArg (pderivFrac 2) h3_eq
          rw [pderivFrac_mul] at hVu hV2
          have hcomb : (pderivFrac u (evU0 (pderivFrac 3 (pderivFrac 0 r4 / r4))) -
              μ * pderivFrac 2 (evU0 (pderivFrac 3 (pderivFrac 0 r4 / r4)))) =
              (pderivFrac u lam - μ * pderivFrac 2 lam) * evU0 (pderivFrac 3 (pderivFrac 2 r4 / r4)) +
              lam * (pderivFrac u (evU0 (pderivFrac 3 (pderivFrac 2 r4 / r4))) -
                μ * pderivFrac 2 (evU0 (pderivFrac 3 (pderivFrac 2 r4 / r4)))) := by
            linear_combination hVu - μ * hV2
          rw [hV_U0, hV_U0, hV_lam, mul_zero, add_zero] at hcomb
          exact (mul_eq_zero.mp hcomb.symm).resolve_right
            (fun h0' ↦ hnz (liftEval4to7_injective _ _ (h0'.trans (map_zero _).symm)))
      exact liftEval4to7_injective _ _ (hzero.trans (map_zero _).symm)
    exact ⟨hq_kill 0 0 (Or.inl ⟨rfl, rfl⟩), hq_kill 2 3 (Or.inr ⟨rfl, rfl⟩)⟩

set_option maxHeartbeats 500000 in
private theorem face13_Q_sep_of_Rfree [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename face13LoMap a * (C p * rename face13HiMap b - C r * rename face13HiMap a) -
             rename face13LoMap b * (C s * rename face13HiMap a - C q * rename face13HiMap b)))
    (hy7_0 : pderivFrac 0 (singleCubeCoord P 7) ≠ 0)
    (hI1_7 : slopeQ7 a b (fun j ↦ singleCubeCoord P (f13U1 j)) *
             slopeQ7 a b (fun j ↦ singleCubeCoord P (f13L0 j)) =
             slopeQ7 a b (fun j ↦ singleCubeCoord P (f13U3 j)) *
             slopeQ7 a b (fun j ↦ singleCubeCoord P (f13L1 j)))
    (hI3_7 : slopeR7 a b (fun j ↦ singleCubeCoord P (f13U0 j)) *
             slopeR7 a b (fun j ↦ singleCubeCoord P (f13L1 j)) =
             slopeR7 a b (fun j ↦ singleCubeCoord P (f13U1 j)) *
             slopeR7 a b (fun j ↦ singleCubeCoord P (f13L3 j)))
    (hr0 : pderivFrac 0 (slope4 2 a b) = 0) (hr1 : pderivFrac 1 (slope4 2 a b) = 0) :
    ∃ (k : K) (F : RatF (Fin 4) K),
      k ≠ 0 ∧ F ≠ 0 ∧ pderivFrac 2 F = 0 ∧ pderivFrac 3 F = 0 ∧
      slope4 1 a b = algebraMap K (RatF (Fin 4) K) k * F / rat4Swap σ0123 F := by
  let eL0 := f13L0; let eL1 := f13L1; let eL3 := f13L3
  let eU0 := f13U0; let eU1 := f13U1; let eU3 := f13U3
  have hinjL0 := aeval_singleCube_lo_injective (P := P) (emb := eL0) (by decide) (by decide)
  have hinjL1 := aeval_singleCube_lo_injective (P := P) (emb := eL1) (by decide) (by decide)
  have hinjL3 := aeval_singleCube_lo_injective (P := P) (emb := eL3) (by decide) (by decide)
  have hinjU0 := aeval_singleCube_hi_injective (P := P) (emb := eU0) (by decide) (by decide) (by decide) 0 (by decide) hy7_0
  have hinjU1 := aeval_singleCube_hi_injective (P := P) (emb := eU1) (by decide) (by decide) (by decide) 0 (by decide) hy7_0
  have hinjU3 := aeval_singleCube_hi_injective (P := P) (emb := eU3) (by decide) (by decide) (by decide) 0 (by decide) hy7_0
  let evL0 := liftEval4to7 (fun j ↦ singleCubeCoord P (eL0 j)) hinjL0
  let evL1 := liftEval4to7 (fun j ↦ singleCubeCoord P (eL1 j)) hinjL1
  let evL3 := liftEval4to7 (fun j ↦ singleCubeCoord P (eL3 j)) hinjL3
  let evU0 := liftEval4to7 (fun j ↦ singleCubeCoord P (eU0 j)) hinjU0
  let evU1 := liftEval4to7 (fun j ↦ singleCubeCoord P (eU1 j)) hinjU1
  let evU3 := liftEval4to7 (fun j ↦ singleCubeCoord P (eU3 j)) hinjU3
  set p4 := slope4 0 a b
  set q4 := slope4 1 a b
  set r4 := slope4 2 a b
  have hW_ne : ∀ j : Fin 4, wronsk4 j a b ≠ 0 := fun j ↦ wronsk4_ne_zero_of_pderivFrac hb0 (hpd_all j)
  have hq4_ne : q4 ≠ 0 := div_ne_zero (toRat_ne_zero_iff.mpr (hW_ne 1)) (toRat_ne_zero_iff.mpr (hW_ne 3))
  have hr4_ne : r4 ≠ 0 := div_ne_zero (toRat_ne_zero_iff.mpr (hW_ne 2)) (toRat_ne_zero_iff.mpr (hW_ne 3))
  have hI1_ev : evU1 q4 * evL0 q4 = evU3 q4 * evL1 q4 := by
    dsimp only [evU1, evL0, evU3, evL1, q4]
    rw [liftEval4to7_slope4, liftEval4to7_slope4, liftEval4to7_slope4, liftEval4to7_slope4]; exact hI1_7
  have hI3_ev : evU0 r4 * evL1 r4 = evU1 r4 * evL3 r4 := by
    dsimp only [evU0, evL1, evU1, evL3, r4]
    rw [liftEval4to7_slope4, liftEval4to7_slope4, liftEval4to7_slope4, liftEval4to7_slope4]; exact hI3_7
  obtain ⟨m, f2, hm0, hf2_0, hf2_free, hr_eq⟩ :=
    sep_2var_of_quad_eq (P := P) (eL1 := eL1) (eL2 := eL3) (eU1 := eU0) (eU2 := eU1)
      0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      σ0213 (by decide) (by decide) hr4_ne hr0 hr1
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl (by decide) 0 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
      (by decide) (by decide) hy7_0 hI3_ev
  set f3 := rat4Swap σ0213 f2
  set f1 := rat4Swap (Equiv.swap 1 2) f2
  set f0 := rat4Swap (Equiv.swap 0 2) f2
  have hf3_0 : f3 ≠ 0 := fun h0 ↦ hf2_0 (rat4Swap_injective _ (h0.trans (map_zero _).symm))
  have hf1_0 : f1 ≠ 0 := fun h0 ↦ hf2_0 (rat4Swap_injective _ (h0.trans (map_zero _).symm))
  have hf0_0 : f0 ≠ 0 := fun h0 ↦ hf2_0 (rat4Swap_injective _ (h0.trans (map_zero _).symm))
  have hf3_free : ∀ t : Fin 4, t ≠ 3 → pderivFrac t f3 = 0 := fun t ht ↦ by
    dsimp only [f3]; rw [pderivFrac_rat4Swap, hf2_free _ (by fin_cases t <;> simp at ht <;> decide), map_zero]
  have hf1_free : ∀ t : Fin 4, t ≠ 1 → pderivFrac t f1 = 0 := fun t ht ↦ by
    dsimp only [f1]; rw [pderivFrac_rat4Swap, hf2_free _ (by fin_cases t <;> simp at ht <;> decide), map_zero]
  have hf0_free : ∀ t : Fin 4, t ≠ 0 → pderivFrac t f0 = 0 := fun t ht ↦ by
    dsimp only [f0]; rw [pderivFrac_rat4Swap, hf2_free _ (by fin_cases t <;> simp at ht <;> decide), map_zero]
  set M := q4 * f3 / f1
  set R01 := algebraMap K (RatF (Fin 4) K) m * f0 / f1
  have hM0 : M ≠ 0 := div_ne_zero (mul_ne_zero hq4_ne hf3_0) hf1_0
  -- Frobenius `q_2 - r_1 + q*r_3 - r*q_3 = 0` gives `∂_2 M = r4 * ∂_3 M`!
  have hM_23 : pderivFrac 2 M = r4 * pderivFrac 3 M := by
    have hfrob := frobenius_4var (a := a) (b := b) hb0 (hpd_all 3) 1 2
    change pderivFrac 2 q4 - pderivFrac 1 r4 + q4 * pderivFrac 3 r4 - r4 * pderivFrac 3 q4 = 0 at hfrob
    have hr3 : pderivFrac 3 r4 = -r4 * (pderivFrac 3 f3 / f3) := by
      rw [hr_eq, pderivFrac_div, pderivFrac_mul, pderivFrac_C, hf2_free 3 (by decide)]
      field_simp [hf3_0]; ring
    have hM2 : pderivFrac 2 M = pderivFrac 2 q4 * f3 / f1 := by
      dsimp only [M]; rw [pderivFrac_div, pderivFrac_mul, hf3_free 2 (by decide), hf1_free 2 (by decide)]
      field_simp [hf1_0]; ring
    have hM3 : pderivFrac 3 M = (pderivFrac 3 q4 * f3 + q4 * pderivFrac 3 f3) / f1 := by
      dsimp only [M]; rw [pderivFrac_div, pderivFrac_mul, hf1_free 3 (by decide)]
      field_simp [hf1_0]; ring
    rw [hM2, hM3]
    have hcomb : pderivFrac 2 q4 * f3 - r4 * (pderivFrac 3 q4 * f3 + q4 * pderivFrac 3 f3) = 0 := by
      rw [hr1, hr3] at hfrob
      have := congrArg (· * f3) hfrob
      field_simp [hf3_0] at this; linear_combination this
    field_simp [hf1_0]; linear_combination hcomb
  -- `evU1 M * evL0 M = evU3 M * evL1 M` (all `f` factors cancel from `hI1_ev`!)
  have hU1f1_L0f3 : evU1 f1 = evL0 f3 := liftEval4to7_rat4Swap_eq_of_one_var (Equiv.swap 1 2) σ0213 2 hf2_free (by decide)
  have hU3f1_L1f3 : evU3 f1 = evL1 f3 := liftEval4to7_rat4Swap_eq_of_one_var (Equiv.swap 1 2) σ0213 2 hf2_free (by decide)
  have hL01_f1 : evL0 f1 = evL1 f1 := liftEval4to7_rat4Swap_eq_of_one_var (Equiv.swap 1 2) (Equiv.swap 1 2) 2 hf2_free (by decide)
  have hU13_f3 : evU1 f3 = evU3 f3 := liftEval4to7_rat4Swap_eq_of_one_var σ0213 σ0213 2 hf2_free (by decide)
  have hM_eq : evU1 M * evL0 M = evU3 M * evL1 M := by
    dsimp only [M]; simp only [map_div₀, map_mul]
    rw [hU1f1_L0f3, hU3f1_L1f3, hL01_f1, hU13_f3]
    have hn1 : evL0 f3 ≠ 0 := fun h0 ↦ hf3_0 (liftEval4to7_injective _ _ (h0.trans (map_zero _).symm))
    have hn2 : evL1 f3 ≠ 0 := fun h0 ↦ hf3_0 (liftEval4to7_injective _ _ (h0.trans (map_zero _).symm))
    have hn3 : evL1 f1 ≠ 0 := fun h0 ↦ hf1_0 (liftEval4to7_injective _ _ (h0.trans (map_zero _).symm))
    have hn4 : evU3 f3 ≠ 0 := fun h0 ↦ hf3_0 (liftEval4to7_injective _ _ (h0.trans (map_zero _).symm))
    field_simp [hn1, hn2, hn3, hn4]; linear_combination hI1_ev
  -- Apply `V_35 := ∂_3 - evL1 r4 * ∂_5` to `hM_eq`: kills `y_7`, `evU1 M`, `evL0 M`, AND `evL1 M`!
  set lam35 := evL1 r4
  have hlam35_y7 : pderivFrac 3 (singleCubeCoord P 7) - lam35 * pderivFrac 5 (singleCubeCoord P 7) = 0 := by
    have hrat := singleCube_coupled_pderiv_lo_ratio hirr hMA hvars hGA (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) ha hb ha0 hb0 hpd_all hdet hκ0 hP
      2 3 3 5 (by decide) (by decide)
    have hlam_eq : lam35 = aeval (fun j ↦ singleCubeCoord P (face13LoMap j)) (wronsk4 2 a b) /
        aeval (fun j ↦ singleCubeCoord P (face13LoMap j)) (wronsk4 3 a b) := by
      dsimp only [lam35, evL1, r4]; rw [liftEval4to7_slope4]; rfl
    have hW3 : aeval (fun j ↦ singleCubeCoord P (face13LoMap j)) (wronsk4 3 a b) ≠ 0 :=
      aeval_singleCube_lo_ne_zero (by decide) (by decide) (hW_ne 3)
    rw [hlam_eq]; refine mul_right_cancel₀ hW3 ?_; rw [zero_mul, sub_mul, mul_right_comm, div_mul_cancel₀ _ hW3]
    linear_combination hrat
  have hV35_eq : (pderivFrac 3 (evU1 M * evL0 M) - lam35 * pderivFrac 5 (evU1 M * evL0 M)) =
      (pderivFrac 3 (evU3 M * evL1 M) - lam35 * pderivFrac 5 (evU3 M * evL1 M)) := by rw [hM_eq]
  have hV35_U1 : pderivFrac 3 (evU1 M) - lam35 * pderivFrac 5 (evU1 M) = 0 := by
    rw [pderivFrac_liftEval4to7 3, pderivFrac_liftEval4to7 5, Fin.sum_univ_four, Fin.sum_univ_four,
      pderivFrac_singleCubeCoord_raw P 3 (eU1 0) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 3 (eU1 1) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 3 (eU1 2) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eU1 0) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eU1 1) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eU1 2) (by decide), if_neg (by decide)]
    change _ + evU1 (pderivFrac 3 M) * pderivFrac 3 (singleCubeCoord P 7) -
      lam35 * (_ + evU1 (pderivFrac 3 M) * pderivFrac 5 (singleCubeCoord P 7)) = 0
    linear_combination evU1 (pderivFrac 3 M) * hlam35_y7
  have hV35_L0 : pderivFrac 3 (evL0 M) - lam35 * pderivFrac 5 (evL0 M) = 0 := by
    rw [pderivFrac_liftEval4to7 3, pderivFrac_liftEval4to7 5, Fin.sum_univ_four, Fin.sum_univ_four,
      pderivFrac_singleCubeCoord_raw P 3 (eL0 0) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 3 (eL0 1) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 3 (eL0 2) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 3 (eL0 3) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eL0 0) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eL0 1) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eL0 2) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eL0 3) (by decide), if_neg (by decide)]
    ring
  have hV35_L1 : pderivFrac 3 (evL1 M) - lam35 * pderivFrac 5 (evL1 M) = 0 := by
    rw [pderivFrac_liftEval4to7 3, pderivFrac_liftEval4to7 5, Fin.sum_univ_four, Fin.sum_univ_four,
      pderivFrac_singleCubeCoord_raw P 3 (eL1 0) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 3 (eL1 1) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 3 (eL1 2) (by decide), if_pos (by decide),
      pderivFrac_singleCubeCoord_raw P 3 (eL1 3) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eL1 0) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eL1 1) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eL1 2) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eL1 3) (by decide), if_pos (by decide)]
    have h23 : evL1 (pderivFrac 2 M) = lam35 * evL1 (pderivFrac 3 M) := by
      dsimp only [lam35]; rw [← map_mul, hM_23]
    linear_combination h23
  have hV35_U3 : pderivFrac 3 (evU3 M) - lam35 * pderivFrac 5 (evU3 M) =
      evU3 (pderivFrac 0 M) - lam35 * evU3 (pderivFrac 1 M) := by
    rw [pderivFrac_liftEval4to7 3, pderivFrac_liftEval4to7 5, Fin.sum_univ_four, Fin.sum_univ_four,
      pderivFrac_singleCubeCoord_raw P 3 (eU3 0) (by decide), if_pos (by decide),
      pderivFrac_singleCubeCoord_raw P 3 (eU3 1) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 3 (eU3 2) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eU3 0) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eU3 1) (by decide), if_pos (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eU3 2) (by decide), if_neg (by decide)]
    change _ + evU3 (pderivFrac 3 M) * pderivFrac 3 (singleCubeCoord P 7) -
      lam35 * (_ + evU3 (pderivFrac 3 M) * pderivFrac 5 (singleCubeCoord P 7)) = _
    linear_combination evU3 (pderivFrac 3 M) * hlam35_y7
  have hL1M_ne : evL1 M ≠ 0 := fun h0 ↦ hM0 (liftEval4to7_injective _ _ (h0.trans (map_zero _).symm))
  have hV35_U3_zero : evU3 (pderivFrac 0 M) - lam35 * evU3 (pderivFrac 1 M) = 0 := by
    rw [pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul] at hV35_eq
    have hcomb : (pderivFrac 3 (evU3 M) - lam35 * pderivFrac 5 (evU3 M)) * evL1 M = 0 := by
      linear_combination -hV35_eq + evL0 M * hV35_U1 + evU1 M * hV35_L0 - evU3 M * hV35_L1
    rw [hV35_U3] at hcomb; exact (mul_eq_zero.mp hcomb).resolve_right hL1M_ne
  have hlam35_U3 : lam35 = evU3 R01 := by
    dsimp only [lam35, R01]; rw [hr_eq]; simp only [map_div₀, map_mul, AlgHom.commutes]
    have h20 : evL1 f2 = evU3 f0 := by
      have h1 : rat4Swap 1 f2 = f2 := by
        apply liftEval4to7_injective (fun j ↦ singleCubeCoord P (eL1 j)) hinjL1
        rw [liftEval4to7_rat4Swap 1 _ hinjL1 (by simpa using hinjL1)]; rfl
      rw [← h1]
      exact liftEval4to7_rat4Swap_eq_of_one_var 1 (Equiv.swap 0 2) 2 hf2_free (by decide)
    rw [h20, hU3f1_L1f3]
  have hM_01 : pderivFrac 0 M = R01 * pderivFrac 1 M := by
    rw [hlam35_U3, ← map_mul, ← map_sub] at hV35_U3_zero
    exact sub_eq_zero.mp (liftEval4to7_injective _ _ (hV35_U3_zero.trans (map_zero _).symm))
  -- Now apply `V_01 := ∂_0 - evL1 (p4 / q4) * ∂_1` to `hM_eq` (kills `y_7`, `evU1 M`, `evU3 M`)!
  set lam01 := evL1 (p4 / q4)
  have hlam01_y7 : pderivFrac 0 (singleCubeCoord P 7) - lam01 * pderivFrac 1 (singleCubeCoord P 7) = 0 := by
    have hrat := singleCube_coupled_pderiv_lo_ratio hirr hMA hvars hGA (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) ha hb ha0 hb0 hpd_all hdet hκ0 hP
      0 1 0 1 (by decide) (by decide)
    have hlam_eq : lam01 = aeval (fun j ↦ singleCubeCoord P (face13LoMap j)) (wronsk4 0 a b) /
        aeval (fun j ↦ singleCubeCoord P (face13LoMap j)) (wronsk4 1 a b) := by
      dsimp only [lam01, evL1, p4, q4]
      rw [map_div₀, liftEval4to7_slope4, liftEval4to7_slope4]
      have hW3 : aeval (fun j ↦ singleCubeCoord P (eL1 j)) (wronsk4 3 a b) ≠ 0 :=
        aeval_singleCube_lo_ne_zero (by decide) (by decide) (hW_ne 3)
      rw [div_div_div_cancel_right₀ hW3]; rfl
    have hW1 : aeval (fun j ↦ singleCubeCoord P (face13LoMap j)) (wronsk4 1 a b) ≠ 0 :=
      aeval_singleCube_lo_ne_zero (by decide) (by decide) (hW_ne 1)
    rw [hlam_eq]; refine mul_right_cancel₀ hW1 ?_; rw [zero_mul, sub_mul, mul_right_comm, div_mul_cancel₀ _ hW1]
    linear_combination hrat
  have hne_M : ∀ (ev : RatF (Fin 4) K →ₐ[K] RatF (Fin 7) K), Function.Injective ev → ev M ≠ 0 :=
    fun ev hi h0 ↦ hM0 (hi (h0.trans (map_zero _).symm))
  have hlog01 := vecField_log_eq_of_mul_eq 0 1 lam01
    (hne_M evU1 (liftEval4to7_injective _ _)) (hne_M evL0 (liftEval4to7_injective _ _))
    (hne_M evU3 (liftEval4to7_injective _ _)) (hne_M evL1 (liftEval4to7_injective _ _)) hM_eq
  have hkill_01_U : ∀ (e : Fin 4 → Fin 8) (he) (he3 : e 3 = 7) (h0 : ∀ t, t ≠ 3 → e t ≠ 0)
      (h1 : ∀ t, t ≠ 3 → e t ≠ 1),
      pderivFrac 0 (liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) he M) /
        liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) he M -
      lam01 * (pderivFrac 1 (liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) he M) /
        liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) he M) = 0 := fun e he he3 h0 h1 ↦ by
    rw [pderivFrac_div_self_liftEval4to7 0 _ _ hM0, pderivFrac_div_self_liftEval4to7 1 _ _ hM0,
      Fin.sum_univ_four, Fin.sum_univ_four]
    have hlt : ∀ t : Fin 4, t ≠ 3 → e t ≠ 7 := fun t ht h7 ↦ by
      have : t = 3 := by
        by_contra hne
        have := he (by rw [aeval_X, aeval_X, h7, he3] : aeval (fun j ↦ singleCubeCoord P (e j)) (X t) =
          aeval (fun j ↦ singleCubeCoord P (e j)) (X 3))
        exact hne (by simpa [X_inj] using this)
      exact ht this
    rw [pderivFrac_singleCubeCoord_raw P 0 (e 0) (hlt 0 (by decide)), if_neg (show e 0 ≠ (0 : Fin 7).castSucc from h0 0 (by decide)),
      pderivFrac_singleCubeCoord_raw P 0 (e 1) (hlt 1 (by decide)), if_neg (show e 1 ≠ (0 : Fin 7).castSucc from h0 1 (by decide)),
      pderivFrac_singleCubeCoord_raw P 0 (e 2) (hlt 2 (by decide)), if_neg (show e 2 ≠ (0 : Fin 7).castSucc from h0 2 (by decide)),
      pderivFrac_singleCubeCoord_raw P 1 (e 0) (hlt 0 (by decide)), if_neg (show e 0 ≠ (1 : Fin 7).castSucc from h1 0 (by decide)),
      pderivFrac_singleCubeCoord_raw P 1 (e 1) (hlt 1 (by decide)), if_neg (show e 1 ≠ (1 : Fin 7).castSucc from h1 1 (by decide)),
      pderivFrac_singleCubeCoord_raw P 1 (e 2) (hlt 2 (by decide)), if_neg (show e 2 ≠ (1 : Fin 7).castSucc from h1 2 (by decide)), he3]
    linear_combination liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) he (pderivFrac 3 M / M) * hlam01_y7
  have hact_01_L : ∀ (e : Fin 4 → Fin 8) (he) (he0 : e 0 = 0) (he1 : e 1 = 1)
      (he2 : e 2 ≠ 0 ∧ e 2 ≠ 1 ∧ e 2 ≠ 7) (he3 : e 3 ≠ 0 ∧ e 3 ≠ 1 ∧ e 3 ≠ 7),
      pderivFrac 0 (liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) he M) /
        liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) he M -
      lam01 * (pderivFrac 1 (liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) he M) /
        liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) he M) =
      (liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) he R01 - lam01) *
        liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) he (pderivFrac 1 M / M) := fun e he he0 he1 he2 he3 ↦ by
    rw [pderivFrac_div_self_liftEval4to7 0 _ _ hM0, pderivFrac_div_self_liftEval4to7 1 _ _ hM0,
      Fin.sum_univ_four, Fin.sum_univ_four,
      pderivFrac_singleCubeCoord_raw P 0 (e 0) (by rw [he0]; decide), if_pos (show e 0 = (0 : Fin 7).castSucc from he0),
      pderivFrac_singleCubeCoord_raw P 0 (e 1) (by rw [he1]; decide), if_neg (by rw [he1]; decide),
      pderivFrac_singleCubeCoord_raw P 0 (e 2) he2.2.2, if_neg (show e 2 ≠ (0 : Fin 7).castSucc from he2.1),
      pderivFrac_singleCubeCoord_raw P 0 (e 3) he3.2.2, if_neg (show e 3 ≠ (0 : Fin 7).castSucc from he3.1),
      pderivFrac_singleCubeCoord_raw P 1 (e 0) (by rw [he0]; decide), if_neg (by rw [he0]; decide),
      pderivFrac_singleCubeCoord_raw P 1 (e 1) (by rw [he1]; decide), if_pos (show e 1 = (1 : Fin 7).castSucc from he1),
      pderivFrac_singleCubeCoord_raw P 1 (e 2) he2.2.2, if_neg (show e 2 ≠ (1 : Fin 7).castSucc from he2.2.1),
      pderivFrac_singleCubeCoord_raw P 1 (e 3) he3.2.2, if_neg (show e 3 ≠ (1 : Fin 7).castSucc from he3.2.1)]
    have h01' : pderivFrac 0 M / M = R01 * (pderivFrac 1 M / M) := by rw [hM_01]; ring
    rw [h01', map_mul]; ring
  rw [hkill_01_U eU1 hinjU1 rfl (fun t ht ↦ by fin_cases t <;> simp at ht <;> decide)
        (fun t ht ↦ by fin_cases t <;> simp at ht <;> decide),
      hkill_01_U eU3 hinjU3 rfl (fun t ht ↦ by fin_cases t <;> simp at ht <;> decide)
        (fun t ht ↦ by fin_cases t <;> simp at ht <;> decide),
      zero_add, zero_add,
      hact_01_L eL0 hinjL0 rfl rfl ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩,
      hact_01_L eL1 hinjL1 rfl rfl ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩] at hlog01
  have hL01_R01 : evL0 R01 = evL1 R01 :=
    liftEval4to7_eq_of_vars _ _ _ _ {0, 1}
      (fun t ht ↦ by
        dsimp only [R01]; rw [pderivFrac_div, pderivFrac_mul, pderivFrac_C,
          hf0_free t (by fin_cases t <;> simp at ht <;> decide),
          hf1_free t (by fin_cases t <;> simp at ht <;> decide)]; ring)
      (fun t ht ↦ by fin_cases t <;> simp at ht <;> rfl)
  rw [hL01_R01] at hlog01
  have hfac : (evL1 R01 - lam01) * (evL0 (pderivFrac 1 M / M) - evL1 (pderivFrac 1 M / M)) = 0 := by
    linear_combination hlog01
  apply face13_Q_of_sep hb0 hpd_all hy7_0 hI1_7
  rcases mul_eq_zero.mp hfac with hcaseB | hcaseA
  · have hpq_eq : p4 / q4 = R01 := (liftEval4to7_injective _ _ (sub_eq_zero.mp hcaseB)).symm
    exact log_deriv_sep_of_wronsk_ratios ha hb hb0 hpd_all 0 1 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hm0 hf0_0 hf1_0 hf2_0 hf3_0 hf0_free hf1_free hf2_free hf3_free hpq_eq hr_eq
  · have heqM1 : evL0 (pderivFrac 1 M / M) = evL1 (pderivFrac 1 M / M) := sub_eq_zero.mp hcaseA
    have hM1_free : ∀ (k : Fin 4) (u : Fin 7), (k = 2 ∧ u = 2) ∨ (k = 3 ∧ u = 4) →
        pderivFrac k (pderivFrac 1 M / M) = 0 := fun k u hku ↦ by
      have hpd := congrArg (pderivFrac u) heqM1
      rw [pderivFrac_liftEval4to7, pderivFrac_liftEval4to7, Finset.sum_eq_single k,
        Finset.sum_eq_zero] at hpd
      · have heq : eL0 k = u.castSucc := by rcases hku with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        rw [pderivFrac_singleCubeCoord_raw P u (eL0 k) (by fin_cases k <;> decide), if_pos heq, mul_one] at hpd
        exact liftEval4to7_injective _ _ (hpd.trans (map_zero _).symm)
      · intro t _
        have hne : eL1 t ≠ u.castSucc := by rcases hku with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases t <;> decide
        rw [pderivFrac_singleCubeCoord_raw P u (eL1 t) (by fin_cases t <;> decide), if_neg hne, mul_zero]
      · intro t _ hne_t
        have hne : eL0 t ≠ u.castSucc := by rcases hku with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (fin_cases t <;> first | exact absurd rfl hne_t | decide)
        rw [pderivFrac_singleCubeCoord_raw P u (eL0 t) (by fin_cases t <;> decide), if_neg hne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ k) hnot
    have hM1_2 := hM1_free 2 2 (Or.inl ⟨rfl, rfl⟩)
    have hM1_3 := hM1_free 3 4 (Or.inr ⟨rfl, rfl⟩)
    have hR01_free : ∀ t : Fin 4, t = 2 ∨ t = 3 → pderivFrac t R01 = 0 := fun t ht ↦ by
      dsimp only [R01]; rw [pderivFrac_div, pderivFrac_mul, pderivFrac_C]
      rcases ht with rfl | rfl <;> rw [hf0_free _ (by decide), hf1_free _ (by decide)] <;> ring
    have hq0_eq : pderivFrac 0 q4 / q4 = R01 * (pderivFrac 1 M / M) := by
      have hqM : q4 = M * f1 / f3 := by dsimp only [M]; field_simp [hf1_0, hf3_0]
      rw [hqM, pderivFrac_div, pderivFrac_mul, hf1_free 0 (by decide), hf3_free 0 (by decide), hM_01]
      field_simp [hM0, hf1_0, hf3_0]; ring
    have hq1_eq : pderivFrac 1 q4 / q4 = pderivFrac 1 M / M + pderivFrac 1 f1 / f1 := by
      have hqM : q4 = M * f1 / f3 := by dsimp only [M]; field_simp [hf1_0, hf3_0]
      rw [hqM, pderivFrac_div, pderivFrac_mul, hf3_free 1 (by decide)]
      field_simp [hM0, hf1_0, hf3_0]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hq0_eq, pderivFrac_mul, hR01_free 2 (Or.inl rfl), hM1_2]; ring
    · rw [hq0_eq, pderivFrac_mul, hR01_free 3 (Or.inr rfl), hM1_3]; ring
    · rw [hq1_eq, pderivFrac_add, hM1_2, pderivFrac_div, pderivFrac_comm 2 1 f1, hf1_free 2 (by decide), pderivFrac_zero]; ring
    · rw [hq1_eq, pderivFrac_add, hM1_3, pderivFrac_div, pderivFrac_comm 3 1 f1, hf1_free 3 (by decide), pderivFrac_zero]; ring

set_option maxHeartbeats 500000 in
private theorem face13_R_sep_of_Qfree [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename face13LoMap a * (C p * rename face13HiMap b - C r * rename face13HiMap a) -
             rename face13LoMap b * (C s * rename face13HiMap a - C q * rename face13HiMap b)))
    (hy7_0 : pderivFrac 0 (singleCubeCoord P 7) ≠ 0)
    (hI1_7 : slopeQ7 a b (fun j ↦ singleCubeCoord P (f13U1 j)) *
             slopeQ7 a b (fun j ↦ singleCubeCoord P (f13L0 j)) =
             slopeQ7 a b (fun j ↦ singleCubeCoord P (f13U3 j)) *
             slopeQ7 a b (fun j ↦ singleCubeCoord P (f13L1 j)))
    (hI3_7 : slopeR7 a b (fun j ↦ singleCubeCoord P (f13U0 j)) *
             slopeR7 a b (fun j ↦ singleCubeCoord P (f13L1 j)) =
             slopeR7 a b (fun j ↦ singleCubeCoord P (f13U1 j)) *
             slopeR7 a b (fun j ↦ singleCubeCoord P (f13L3 j)))
    (hq0 : pderivFrac 0 (slope4 1 a b) = 0) (hq2 : pderivFrac 2 (slope4 1 a b) = 0) :
    ∃ (m : K) (A : RatF (Fin 4) K),
      m ≠ 0 ∧ A ≠ 0 ∧ pderivFrac 1 A = 0 ∧ pderivFrac 3 A = 0 ∧
      slope4 2 a b = algebraMap K (RatF (Fin 4) K) m * A / rat4Swap σ0213 A := by
  let eL0 := f13L0; let eL1 := f13L1; let eL3 := f13L3
  let eU0 := f13U0; let eU1 := f13U1; let eU3 := f13U3
  have hinjL0 := aeval_singleCube_lo_injective (P := P) (emb := eL0) (by decide) (by decide)
  have hinjL1 := aeval_singleCube_lo_injective (P := P) (emb := eL1) (by decide) (by decide)
  have hinjL3 := aeval_singleCube_lo_injective (P := P) (emb := eL3) (by decide) (by decide)
  have hinjU0 := aeval_singleCube_hi_injective (P := P) (emb := eU0) (by decide) (by decide) (by decide) 0 (by decide) hy7_0
  have hinjU1 := aeval_singleCube_hi_injective (P := P) (emb := eU1) (by decide) (by decide) (by decide) 0 (by decide) hy7_0
  have hinjU3 := aeval_singleCube_hi_injective (P := P) (emb := eU3) (by decide) (by decide) (by decide) 0 (by decide) hy7_0
  let evL0 := liftEval4to7 (fun j ↦ singleCubeCoord P (eL0 j)) hinjL0
  let evL1 := liftEval4to7 (fun j ↦ singleCubeCoord P (eL1 j)) hinjL1
  let evL3 := liftEval4to7 (fun j ↦ singleCubeCoord P (eL3 j)) hinjL3
  let evU0 := liftEval4to7 (fun j ↦ singleCubeCoord P (eU0 j)) hinjU0
  let evU1 := liftEval4to7 (fun j ↦ singleCubeCoord P (eU1 j)) hinjU1
  let evU3 := liftEval4to7 (fun j ↦ singleCubeCoord P (eU3 j)) hinjU3
  set p4 := slope4 0 a b
  set q4 := slope4 1 a b
  set r4 := slope4 2 a b
  have hW_ne : ∀ j : Fin 4, wronsk4 j a b ≠ 0 := fun j ↦ wronsk4_ne_zero_of_pderivFrac hb0 (hpd_all j)
  have hq4_ne : q4 ≠ 0 := div_ne_zero (toRat_ne_zero_iff.mpr (hW_ne 1)) (toRat_ne_zero_iff.mpr (hW_ne 3))
  have hr4_ne : r4 ≠ 0 := div_ne_zero (toRat_ne_zero_iff.mpr (hW_ne 2)) (toRat_ne_zero_iff.mpr (hW_ne 3))
  have hI1_ev : evU1 q4 * evL0 q4 = evU3 q4 * evL1 q4 := by
    dsimp only [evU1, evL0, evU3, evL1, q4]
    rw [liftEval4to7_slope4, liftEval4to7_slope4, liftEval4to7_slope4, liftEval4to7_slope4]; exact hI1_7
  have hI3_ev : evU0 r4 * evL1 r4 = evU1 r4 * evL3 r4 := by
    dsimp only [evU0, evL1, evU1, evL3, r4]
    rw [liftEval4to7_slope4, liftEval4to7_slope4, liftEval4to7_slope4, liftEval4to7_slope4]; exact hI3_7
  obtain ⟨k, g1, hk0, hg1_0, hg1_free, hq_eq⟩ :=
    sep_2var_of_quad_eq (P := P) (eL1 := eL0) (eL2 := eL1) (eU1 := eU1) (eU2 := eU3)
      0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      σ0123 (by decide) (by decide) hq4_ne hq0 hq2
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl (by decide) 0 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
      (by decide) (by decide) hy7_0 hI1_ev
  set g3 := rat4Swap σ0123 g1
  set g2 := rat4Swap (Equiv.swap 1 2) g1
  set g0 := rat4Swap (Equiv.swap 0 1) g1
  have hg3_0 : g3 ≠ 0 := fun h0 ↦ hg1_0 (rat4Swap_injective _ (h0.trans (map_zero _).symm))
  have hg2_0 : g2 ≠ 0 := fun h0 ↦ hg1_0 (rat4Swap_injective _ (h0.trans (map_zero _).symm))
  have hg0_0 : g0 ≠ 0 := fun h0 ↦ hg1_0 (rat4Swap_injective _ (h0.trans (map_zero _).symm))
  have hg3_free : ∀ t : Fin 4, t ≠ 3 → pderivFrac t g3 = 0 := fun t ht ↦ by
    dsimp only [g3]; rw [pderivFrac_rat4Swap, hg1_free _ (by fin_cases t <;> simp at ht <;> decide), map_zero]
  have hg2_free : ∀ t : Fin 4, t ≠ 2 → pderivFrac t g2 = 0 := fun t ht ↦ by
    dsimp only [g2]; rw [pderivFrac_rat4Swap, hg1_free _ (by fin_cases t <;> simp at ht <;> decide), map_zero]
  have hg0_free : ∀ t : Fin 4, t ≠ 0 → pderivFrac t g0 = 0 := fun t ht ↦ by
    dsimp only [g0]; rw [pderivFrac_rat4Swap, hg1_free _ (by fin_cases t <;> simp at ht <;> decide), map_zero]
  set N := r4 * g3 / g2
  set Q02 := algebraMap K (RatF (Fin 4) K) k * g0 / g2
  have hN0 : N ≠ 0 := div_ne_zero (mul_ne_zero hr4_ne hg3_0) hg2_0
  have hN_13 : pderivFrac 1 N = q4 * pderivFrac 3 N := by
    have hfrob := frobenius_4var (a := a) (b := b) hb0 (hpd_all 3) 1 2
    change pderivFrac 2 q4 - pderivFrac 1 r4 + q4 * pderivFrac 3 r4 - r4 * pderivFrac 3 q4 = 0 at hfrob
    have hq3 : pderivFrac 3 q4 = -q4 * (pderivFrac 3 g3 / g3) := by
      rw [hq_eq, pderivFrac_div, pderivFrac_mul, pderivFrac_C, hg1_free 3 (by decide)]
      field_simp [hg3_0]; ring
    have hN1 : pderivFrac 1 N = pderivFrac 1 r4 * g3 / g2 := by
      dsimp only [N]; rw [pderivFrac_div, pderivFrac_mul, hg3_free 1 (by decide), hg2_free 1 (by decide)]
      field_simp [hg2_0]; ring
    have hN3 : pderivFrac 3 N = (pderivFrac 3 r4 * g3 + r4 * pderivFrac 3 g3) / g2 := by
      dsimp only [N]; rw [pderivFrac_div, pderivFrac_mul, hg2_free 3 (by decide)]
      field_simp [hg2_0]; ring
    rw [hN1, hN3]
    have hcomb : pderivFrac 1 r4 * g3 - q4 * (pderivFrac 3 r4 * g3 + r4 * pderivFrac 3 g3) = 0 := by
      rw [hq2, hq3] at hfrob
      have := congrArg (· * g3) hfrob
      field_simp [hg3_0] at this; linear_combination -this
    field_simp [hg2_0]; linear_combination hcomb
  have hU0g2_L1g3 : evU0 g2 = evL1 g3 := liftEval4to7_rat4Swap_eq_of_one_var (Equiv.swap 1 2) σ0123 1 hg1_free (by decide)
  have hU1g2_L3g3 : evU1 g2 = evL3 g3 := liftEval4to7_rat4Swap_eq_of_one_var (Equiv.swap 1 2) σ0123 1 hg1_free (by decide)
  have hL13_g2 : evL1 g2 = evL3 g2 := liftEval4to7_rat4Swap_eq_of_one_var (Equiv.swap 1 2) (Equiv.swap 1 2) 1 hg1_free (by decide)
  have hU01_g3 : evU0 g3 = evU1 g3 := liftEval4to7_rat4Swap_eq_of_one_var σ0123 σ0123 1 hg1_free (by decide)
  have hN_eq : evU0 N * evL1 N = evU1 N * evL3 N := by
    dsimp only [N]; simp only [map_div₀, map_mul]
    rw [hU0g2_L1g3, hU1g2_L3g3, hL13_g2, hU01_g3]
    have hn1 : evL1 g3 ≠ 0 := fun h0 ↦ hg3_0 (liftEval4to7_injective _ _ (h0.trans (map_zero _).symm))
    have hn2 : evL3 g3 ≠ 0 := fun h0 ↦ hg3_0 (liftEval4to7_injective _ _ (h0.trans (map_zero _).symm))
    have hn3 : evL3 g2 ≠ 0 := fun h0 ↦ hg2_0 (liftEval4to7_injective _ _ (h0.trans (map_zero _).symm))
    have hn4 : evU1 g3 ≠ 0 := fun h0 ↦ hg3_0 (liftEval4to7_injective _ _ (h0.trans (map_zero _).symm))
    field_simp [hn1, hn2, hn3, hn4]; linear_combination hI3_ev
  -- Apply `V_15 := ∂_1 - evL1 q4 * ∂_5` to `hN_eq`: kills `y_7`, `evU1 N`, `evL3 N`, AND `evL1 N`!
  set lam15 := evL1 q4
  have hlam15_y7 : pderivFrac 1 (singleCubeCoord P 7) - lam15 * pderivFrac 5 (singleCubeCoord P 7) = 0 := by
    have hrat := singleCube_coupled_pderiv_lo_ratio hirr hMA hvars hGA (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) ha hb ha0 hb0 hpd_all hdet hκ0 hP
      1 3 1 5 (by decide) (by decide)
    have hlam_eq : lam15 = aeval (fun j ↦ singleCubeCoord P (face13LoMap j)) (wronsk4 1 a b) /
        aeval (fun j ↦ singleCubeCoord P (face13LoMap j)) (wronsk4 3 a b) := by
      dsimp only [lam15, evL1, q4]; rw [liftEval4to7_slope4]; rfl
    have hW3 : aeval (fun j ↦ singleCubeCoord P (face13LoMap j)) (wronsk4 3 a b) ≠ 0 :=
      aeval_singleCube_lo_ne_zero (by decide) (by decide) (hW_ne 3)
    rw [hlam_eq]; refine mul_right_cancel₀ hW3 ?_; rw [zero_mul, sub_mul, mul_right_comm, div_mul_cancel₀ _ hW3]
    linear_combination hrat
  have hV15_eq : (pderivFrac 1 (evU0 N * evL1 N) - lam15 * pderivFrac 5 (evU0 N * evL1 N)) =
      (pderivFrac 1 (evU1 N * evL3 N) - lam15 * pderivFrac 5 (evU1 N * evL3 N)) := by rw [hN_eq]
  have hV15_U1 : pderivFrac 1 (evU1 N) - lam15 * pderivFrac 5 (evU1 N) = 0 := by
    rw [pderivFrac_liftEval4to7 1, pderivFrac_liftEval4to7 5, Fin.sum_univ_four, Fin.sum_univ_four,
      pderivFrac_singleCubeCoord_raw P 1 (eU1 0) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 1 (eU1 1) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 1 (eU1 2) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eU1 0) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eU1 1) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eU1 2) (by decide), if_neg (by decide)]
    change _ + evU1 (pderivFrac 3 N) * pderivFrac 1 (singleCubeCoord P 7) -
      lam15 * (_ + evU1 (pderivFrac 3 N) * pderivFrac 5 (singleCubeCoord P 7)) = 0
    linear_combination evU1 (pderivFrac 3 N) * hlam15_y7
  have hV15_L3 : pderivFrac 1 (evL3 N) - lam15 * pderivFrac 5 (evL3 N) = 0 := by
    rw [pderivFrac_liftEval4to7 1, pderivFrac_liftEval4to7 5, Fin.sum_univ_four, Fin.sum_univ_four,
      pderivFrac_singleCubeCoord_raw P 1 (eL3 0) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 1 (eL3 1) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 1 (eL3 2) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 1 (eL3 3) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eL3 0) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eL3 1) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eL3 2) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eL3 3) (by decide), if_neg (by decide)]
    ring
  have hV15_L1 : pderivFrac 1 (evL1 N) - lam15 * pderivFrac 5 (evL1 N) = 0 := by
    rw [pderivFrac_liftEval4to7 1, pderivFrac_liftEval4to7 5, Fin.sum_univ_four, Fin.sum_univ_four,
      pderivFrac_singleCubeCoord_raw P 1 (eL1 0) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 1 (eL1 1) (by decide), if_pos (by decide),
      pderivFrac_singleCubeCoord_raw P 1 (eL1 2) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 1 (eL1 3) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eL1 0) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eL1 1) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eL1 2) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eL1 3) (by decide), if_pos (by decide)]
    have h13 : evL1 (pderivFrac 1 N) = lam15 * evL1 (pderivFrac 3 N) := by
      dsimp only [lam15]; rw [← map_mul, hN_13]
    linear_combination h13
  have hV15_U0 : pderivFrac 1 (evU0 N) - lam15 * pderivFrac 5 (evU0 N) =
      evU0 (pderivFrac 0 N) - lam15 * evU0 (pderivFrac 2 N) := by
    rw [pderivFrac_liftEval4to7 1, pderivFrac_liftEval4to7 5, Fin.sum_univ_four, Fin.sum_univ_four,
      pderivFrac_singleCubeCoord_raw P 1 (eU0 0) (by decide), if_pos (by decide),
      pderivFrac_singleCubeCoord_raw P 1 (eU0 1) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 1 (eU0 2) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eU0 0) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eU0 1) (by decide), if_neg (by decide),
      pderivFrac_singleCubeCoord_raw P 5 (eU0 2) (by decide), if_pos (by decide)]
    change _ + evU0 (pderivFrac 3 N) * pderivFrac 1 (singleCubeCoord P 7) -
      lam15 * (_ + evU0 (pderivFrac 3 N) * pderivFrac 5 (singleCubeCoord P 7)) = _
    linear_combination evU0 (pderivFrac 3 N) * hlam15_y7
  have hL1N_ne : evL1 N ≠ 0 := fun h0 ↦ hN0 (liftEval4to7_injective _ _ (h0.trans (map_zero _).symm))
  have hV15_U0_zero : evU0 (pderivFrac 0 N) - lam15 * evU0 (pderivFrac 2 N) = 0 := by
    rw [pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul] at hV15_eq
    have hcomb : (pderivFrac 1 (evU0 N) - lam15 * pderivFrac 5 (evU0 N)) * evL1 N = 0 := by
      linear_combination hV15_eq + evL3 N * hV15_U1 + evU1 N * hV15_L3 - evU0 N * hV15_L1
    rw [hV15_U0] at hcomb; exact (mul_eq_zero.mp hcomb).resolve_right hL1N_ne
  have hlam15_U0 : lam15 = evU0 Q02 := by
    dsimp only [lam15, Q02]; rw [hq_eq]; simp only [map_div₀, map_mul, AlgHom.commutes]
    have h10 : evL1 g1 = evU0 g0 := by
      have h1 : rat4Swap 1 g1 = g1 := by
        apply liftEval4to7_injective (fun j ↦ singleCubeCoord P (eL1 j)) hinjL1
        rw [liftEval4to7_rat4Swap 1 _ hinjL1 (by simpa using hinjL1)]; rfl
      rw [← h1]
      exact liftEval4to7_rat4Swap_eq_of_one_var 1 (Equiv.swap 0 1) 1 hg1_free (by decide)
    rw [h10, hU0g2_L1g3]
  have hN_02 : pderivFrac 0 N = Q02 * pderivFrac 2 N := by
    rw [hlam15_U0, ← map_mul, ← map_sub] at hV15_U0_zero
    exact sub_eq_zero.mp (liftEval4to7_injective _ _ (hV15_U0_zero.trans (map_zero _).symm))
  -- Now apply `V_03 := ∂_0 - evL1 (p4 / r4) * ∂_3` to `hN_eq` (kills `y_7`, `evU0 N`, `evU1 N`)!
  set lam03 := evL1 (p4 / r4)
  have hlam03_y7 : pderivFrac 0 (singleCubeCoord P 7) - lam03 * pderivFrac 3 (singleCubeCoord P 7) = 0 := by
    have hrat := singleCube_coupled_pderiv_lo_ratio hirr hMA hvars hGA (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) ha hb ha0 hb0 hpd_all hdet hκ0 hP
      0 2 0 3 (by decide) (by decide)
    have hlam_eq : lam03 = aeval (fun j ↦ singleCubeCoord P (face13LoMap j)) (wronsk4 0 a b) /
        aeval (fun j ↦ singleCubeCoord P (face13LoMap j)) (wronsk4 2 a b) := by
      dsimp only [lam03, evL1, p4, r4]
      rw [map_div₀, liftEval4to7_slope4, liftEval4to7_slope4]
      have hW3 : aeval (fun j ↦ singleCubeCoord P (eL1 j)) (wronsk4 3 a b) ≠ 0 :=
        aeval_singleCube_lo_ne_zero (by decide) (by decide) (hW_ne 3)
      rw [div_div_div_cancel_right₀ hW3]; rfl
    have hW2 : aeval (fun j ↦ singleCubeCoord P (face13LoMap j)) (wronsk4 2 a b) ≠ 0 :=
      aeval_singleCube_lo_ne_zero (by decide) (by decide) (hW_ne 2)
    rw [hlam_eq]; refine mul_right_cancel₀ hW2 ?_; rw [zero_mul, sub_mul, mul_right_comm, div_mul_cancel₀ _ hW2]
    linear_combination hrat
  have hne_N : ∀ (ev : RatF (Fin 4) K →ₐ[K] RatF (Fin 7) K), Function.Injective ev → ev N ≠ 0 :=
    fun ev hi h0 ↦ hN0 (hi (h0.trans (map_zero _).symm))
  have hlog03 := vecField_log_eq_of_mul_eq 0 3 lam03
    (hne_N evU0 (liftEval4to7_injective _ _)) (hne_N evL1 (liftEval4to7_injective _ _))
    (hne_N evU1 (liftEval4to7_injective _ _)) (hne_N evL3 (liftEval4to7_injective _ _)) hN_eq
  have hkill_03_U : ∀ (e : Fin 4 → Fin 8) (he) (he3 : e 3 = 7) (h0 : ∀ t, t ≠ 3 → e t ≠ 0)
      (h3 : ∀ t, t ≠ 3 → e t ≠ 3),
      pderivFrac 0 (liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) he N) /
        liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) he N -
      lam03 * (pderivFrac 3 (liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) he N) /
        liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) he N) = 0 := fun e he he3 h0 h3 ↦ by
    rw [pderivFrac_div_self_liftEval4to7 0 _ _ hN0, pderivFrac_div_self_liftEval4to7 3 _ _ hN0,
      Fin.sum_univ_four, Fin.sum_univ_four]
    have hlt : ∀ t : Fin 4, t ≠ 3 → e t ≠ 7 := fun t ht h7 ↦ by
      have : t = 3 := by
        by_contra hne
        have := he (by rw [aeval_X, aeval_X, h7, he3] : aeval (fun j ↦ singleCubeCoord P (e j)) (X t) =
          aeval (fun j ↦ singleCubeCoord P (e j)) (X 3))
        exact hne (by simpa [X_inj] using this)
      exact ht this
    rw [pderivFrac_singleCubeCoord_raw P 0 (e 0) (hlt 0 (by decide)), if_neg (show e 0 ≠ (0 : Fin 7).castSucc from h0 0 (by decide)),
      pderivFrac_singleCubeCoord_raw P 0 (e 1) (hlt 1 (by decide)), if_neg (show e 1 ≠ (0 : Fin 7).castSucc from h0 1 (by decide)),
      pderivFrac_singleCubeCoord_raw P 0 (e 2) (hlt 2 (by decide)), if_neg (show e 2 ≠ (0 : Fin 7).castSucc from h0 2 (by decide)),
      pderivFrac_singleCubeCoord_raw P 3 (e 0) (hlt 0 (by decide)), if_neg (show e 0 ≠ (3 : Fin 7).castSucc from h3 0 (by decide)),
      pderivFrac_singleCubeCoord_raw P 3 (e 1) (hlt 1 (by decide)), if_neg (show e 1 ≠ (3 : Fin 7).castSucc from h3 1 (by decide)),
      pderivFrac_singleCubeCoord_raw P 3 (e 2) (hlt 2 (by decide)), if_neg (show e 2 ≠ (3 : Fin 7).castSucc from h3 2 (by decide)), he3]
    linear_combination liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) he (pderivFrac 3 N / N) * hlam03_y7
  have hact_03_L : ∀ (e : Fin 4 → Fin 8) (he) (he0 : e 0 = 0) (he2 : e 2 = 3)
      (he1 : e 1 ≠ 0 ∧ e 1 ≠ 3 ∧ e 1 ≠ 7) (he3 : e 3 ≠ 0 ∧ e 3 ≠ 3 ∧ e 3 ≠ 7),
      pderivFrac 0 (liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) he N) /
        liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) he N -
      lam03 * (pderivFrac 3 (liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) he N) /
        liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) he N) =
      (liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) he Q02 - lam03) *
        liftEval4to7 (fun j ↦ singleCubeCoord P (e j)) he (pderivFrac 2 N / N) := fun e he he0 he2 he1 he3 ↦ by
    rw [pderivFrac_div_self_liftEval4to7 0 _ _ hN0, pderivFrac_div_self_liftEval4to7 3 _ _ hN0,
      Fin.sum_univ_four, Fin.sum_univ_four,
      pderivFrac_singleCubeCoord_raw P 0 (e 0) (by rw [he0]; decide), if_pos (show e 0 = (0 : Fin 7).castSucc from he0),
      pderivFrac_singleCubeCoord_raw P 0 (e 1) he1.2.2, if_neg (show e 1 ≠ (0 : Fin 7).castSucc from he1.1),
      pderivFrac_singleCubeCoord_raw P 0 (e 2) (by rw [he2]; decide), if_neg (by rw [he2]; decide),
      pderivFrac_singleCubeCoord_raw P 0 (e 3) he3.2.2, if_neg (show e 3 ≠ (0 : Fin 7).castSucc from he3.1),
      pderivFrac_singleCubeCoord_raw P 3 (e 0) (by rw [he0]; decide), if_neg (by rw [he0]; decide),
      pderivFrac_singleCubeCoord_raw P 3 (e 1) he1.2.2, if_neg (show e 1 ≠ (3 : Fin 7).castSucc from he1.2.1),
      pderivFrac_singleCubeCoord_raw P 3 (e 2) (by rw [he2]; decide), if_pos (show e 2 = (3 : Fin 7).castSucc from he2),
      pderivFrac_singleCubeCoord_raw P 3 (e 3) he3.2.2, if_neg (show e 3 ≠ (3 : Fin 7).castSucc from he3.2.1)]
    have h02' : pderivFrac 0 N / N = Q02 * (pderivFrac 2 N / N) := by rw [hN_02]; ring
    rw [h02', map_mul]; ring
  rw [hkill_03_U eU0 hinjU0 rfl (fun t ht ↦ by fin_cases t <;> simp at ht <;> decide)
        (fun t ht ↦ by fin_cases t <;> simp at ht <;> decide),
      hkill_03_U eU1 hinjU1 rfl (fun t ht ↦ by fin_cases t <;> simp at ht <;> decide)
        (fun t ht ↦ by fin_cases t <;> simp at ht <;> decide),
      zero_add, zero_add,
      hact_03_L eL1 hinjL1 rfl rfl ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩,
      hact_03_L eL3 hinjL3 rfl rfl ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩] at hlog03
  have hL13_Q02 : evL1 Q02 = evL3 Q02 :=
    liftEval4to7_eq_of_vars _ _ _ _ {0, 2}
      (fun t ht ↦ by
        dsimp only [Q02]; rw [pderivFrac_div, pderivFrac_mul, pderivFrac_C,
          hg0_free t (by fin_cases t <;> simp at ht <;> decide),
          hg2_free t (by fin_cases t <;> simp at ht <;> decide)]; ring)
      (fun t ht ↦ by fin_cases t <;> simp at ht <;> rfl)
  rw [hL13_Q02] at hlog03
  have hfac : (evL3 Q02 - lam03) * (evL1 (pderivFrac 2 N / N) - evL3 (pderivFrac 2 N / N)) = 0 := by
    linear_combination hlog03
  apply face13_R_of_sep hb0 hpd_all hy7_0 hI3_7
  rcases mul_eq_zero.mp hfac with hcaseB | hcaseA
  · rw [← hL13_Q02] at hcaseB
    have hpr_eq : p4 / r4 = Q02 := (liftEval4to7_injective _ _ (sub_eq_zero.mp hcaseB)).symm
    exact log_deriv_sep_of_wronsk_ratios ha hb hb0 hpd_all 0 2 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hk0 hg0_0 hg2_0 hg1_0 hg3_0 hg0_free hg2_free hg1_free hg3_free hpr_eq hq_eq
  · have heqN2 : evL1 (pderivFrac 2 N / N) = evL3 (pderivFrac 2 N / N) := sub_eq_zero.mp hcaseA
    have hN2_free : ∀ (k : Fin 4) (u : Fin 7), (k = 1 ∧ u = 2) ∨ (k = 3 ∧ u = 6) →
        pderivFrac k (pderivFrac 2 N / N) = 0 := fun k u hku ↦ by
      have hpd := congrArg (pderivFrac u) heqN2.symm
      rw [pderivFrac_liftEval4to7, pderivFrac_liftEval4to7, Finset.sum_eq_single k,
        Finset.sum_eq_zero] at hpd
      · have heq : eL3 k = u.castSucc := by rcases hku with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        rw [pderivFrac_singleCubeCoord_raw P u (eL3 k) (by fin_cases k <;> decide), if_pos heq, mul_one] at hpd
        exact liftEval4to7_injective _ _ (hpd.trans (map_zero _).symm)
      · intro t _
        have hne : eL1 t ≠ u.castSucc := by rcases hku with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases t <;> decide
        rw [pderivFrac_singleCubeCoord_raw P u (eL1 t) (by fin_cases t <;> decide), if_neg hne, mul_zero]
      · intro t _ hne_t
        have hne : eL3 t ≠ u.castSucc := by rcases hku with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (fin_cases t <;> first | exact absurd rfl hne_t | decide)
        rw [pderivFrac_singleCubeCoord_raw P u (eL3 t) (by fin_cases t <;> decide), if_neg hne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ k) hnot
    have hN2_1 := hN2_free 1 2 (Or.inl ⟨rfl, rfl⟩)
    have hN2_3 := hN2_free 3 6 (Or.inr ⟨rfl, rfl⟩)
    have hQ02_free : ∀ t : Fin 4, t = 1 ∨ t = 3 → pderivFrac t Q02 = 0 := fun t ht ↦ by
      dsimp only [Q02]; rw [pderivFrac_div, pderivFrac_mul, pderivFrac_C]
      rcases ht with rfl | rfl <;> rw [hg0_free _ (by decide), hg2_free _ (by decide)] <;> ring
    have hr0_eq : pderivFrac 0 r4 / r4 = Q02 * (pderivFrac 2 N / N) := by
      have hrN : r4 = N * g2 / g3 := by dsimp only [N]; field_simp [hg2_0, hg3_0]
      rw [hrN, pderivFrac_div, pderivFrac_mul, hg2_free 0 (by decide), hg3_free 0 (by decide), hN_02]
      field_simp [hN0, hg2_0, hg3_0]; ring
    have hr2_eq : pderivFrac 2 r4 / r4 = pderivFrac 2 N / N + pderivFrac 2 g2 / g2 := by
      have hrN : r4 = N * g2 / g3 := by dsimp only [N]; field_simp [hg2_0, hg3_0]
      rw [hrN, pderivFrac_div, pderivFrac_mul, hg3_free 2 (by decide)]
      field_simp [hN0, hg2_0, hg3_0]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hr0_eq, pderivFrac_mul, hQ02_free 1 (Or.inl rfl), hN2_1]; ring
    · rw [hr0_eq, pderivFrac_mul, hQ02_free 3 (Or.inr rfl), hN2_3]; ring
    · rw [hr2_eq, pderivFrac_add, hN2_1, pderivFrac_div, pderivFrac_comm 1 2 g2, hg2_free 1 (by decide), pderivFrac_zero]; ring
    · rw [hr2_eq, pderivFrac_add, hN2_3, pderivFrac_div, pderivFrac_comm 3 2 g2, hg2_free 3 (by decide), pderivFrac_zero]; ring

/-- **Universal Simultaneous Separation on `Face13RankLE2`**:
given `(a, b, p, q, r, s, κ)` from `face13_const_mobius_coupling`, BOTH
* `slope4 1 a b = algebraMap K _ k * F / rat4Swap σ0123 F` (`F` free of `(u₂, u₃)`), AND
* `slope4 2 a b = algebraMap K _ m * A / rat4Swap σ0213 A` (`A` free of `(u₁, u₃)`)
ALWAYS hold simultaneously! -/
theorem face13_slope_sep [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename face13LoMap a * (C p * rename face13HiMap b - C r * rename face13HiMap a) -
             rename face13LoMap b * (C s * rename face13HiMap a - C q * rename face13HiMap b))) :
    (∃ (k : K) (F : RatF (Fin 4) K),
      k ≠ 0 ∧ F ≠ 0 ∧ pderivFrac 2 F = 0 ∧ pderivFrac 3 F = 0 ∧
      slope4 1 a b = algebraMap K (RatF (Fin 4) K) k * F / rat4Swap σ0123 F) ∧
    (∃ (m : K) (A : RatF (Fin 4) K),
      m ≠ 0 ∧ A ≠ 0 ∧ pderivFrac 1 A = 0 ∧ pderivFrac 3 A = 0 ∧
      slope4 2 a b = algebraMap K (RatF (Fin 4) K) m * A / rat4Swap σ0213 A) := by
  obtain ⟨hI1_7, hI3_7, hy7_0⟩ :=
    face13_I1_I3_singleCube hirr hMA hvars hGA ha hb ha0 hb0 hpd_all hdet hκ0 hP
  refine ⟨?_, ?_⟩
  · rcases face13_Q_or_Rfree hirr hMA hvars hGA ha hb ha0 hb0 hpd_all hdet hκ0 hP hy7_0 hI1_7 with
      hQ | ⟨hr0, hr1⟩
    · exact hQ
    · exact face13_Q_sep_of_Rfree hirr hMA hvars hGA ha hb ha0 hb0 hpd_all hdet hκ0 hP hy7_0 hI1_7 hI3_7 hr0 hr1
  · rcases face13_R_or_Qfree hirr hMA hvars hGA ha hb ha0 hb0 hpd_all hdet hκ0 hP hy7_0 hI3_7 with
      hR | ⟨hq0, hq2⟩
    · exact hR
    · exact face13_R_sep_of_Qfree hirr hMA hvars hGA ha hb ha0 hb0 hpd_all hdet hκ0 hP hy7_0 hI1_7 hI3_7 hq0 hq2

end

end IntegrableSystems.CubeType.O2DirectPhase3
