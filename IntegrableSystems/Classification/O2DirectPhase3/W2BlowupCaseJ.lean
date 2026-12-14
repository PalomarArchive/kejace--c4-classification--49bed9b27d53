module

public import IntegrableSystems.Classification.O2DirectPhase3.W2BlowupBase

/-!
# Phase 3 (`W2BlowupCaseJ`): Zero-Singular Classification of the 16-Dimensional Case-J Space

Proves directly (zero Singular, zero jet tower) that every irreducible, full-support, multi-affine,
generically agreeing 3-cube rule `P` in the 16-dimensional Case-J subspace of `W₂ = E₈ ⊗ O₈`:
```
  P = (X₁ - X₃)(X₄ - X₅) F(X₀, X₂, X₆, X₇) - (X₂ - X₃)(X₄ - X₆) F(X₀, X₁, X₅, X₇)
```
satisfies `ParityRankLE2 P` (and hence `IrrClass P` via `O2Direct.irrClass_of_parityRankLE2`)!

## Proof architecture
1. Specialize `P` at `X₁ = X₂ = a`: `P = -(a - X₃)(X₅ - X₆) F(X₀, a, X₄, X₇)`.
   Specialize `P` at `X₄ = X₅ = b`: `P = -(X₂ - X₃)(b - X₆) F(X₀, X₁, b, X₇)`.
2. Specialize the 4-cube cross identity `crossPoly 0 2 = 0` to the codimension-1 hyperplane `x₂ = x₁`:
   - `y₁₂₃ = y₁₂₄ =: b` are identically equal (`F(x, x₁, x₁₂, b) = 0`),
   - `up-1` has slots `4, 5` both equal to `b`, so `P(up-1) = -(x₁₃ - x₁₄)(b - y₁₃₄) F(x₁, x₁₂, b, T) = 0`,
   - `up-3` has 6 independent free coordinates `(x₃, x₁₃, x₂₃, x₃₄, y₁₃₄, y₂₃₄)` (moved by `x₁₄, x₂₄`),
     which forces the cleared resultant of `F(x, a, x₁₂, ·)` and `F(a, x₁₂, ·, T)` to vanish identically:
     `F(x, a, x₁₂, b) = 0 → F(a, x₁₂, b, T) = 0` for all `T`.
3. Purely algebraic 4-case factorization of the 4-variable multi-affine polynomial `F`:
   - `F = G(z₀, z₂) * H(z₁, z₃)` ⇒ immediately `ParityRankLE2 P`!
   - All other cases force `F = L(z₀) * K(z₁, z₂, z₃)` (`L(X₀) | P`), `F = L(z₃) * K(z₀, z₁, z₂)`
     (`L(X₇) | P`), or `F = L(z₀, z₁) * N(z₂, z₃)` (`N = 0`), contradicting `Irreducible P` + full support!

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist CornerReversal ParityPencil

noncomputable section

variable {K : Type*} [Field K]

private theorem isUnit_eq_C' {σ : Type*} {f : MvPolynomial σ K} (h : IsUnit f) :
    ∃ c : K, f = C c := by
  obtain ⟨r, -, hr⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp h
  exact ⟨r, hr⟩

private theorem eq_C_eval_of_vars_eq_empty {σ : Type*} {p : MvPolynomial σ K}
    (h : p.vars = ∅) : p = C (MvPolynomial.eval 0 p) := by
  have h' := vars_eq_empty_iff_eq_C.mp h
  calc p = C (p.coeff 0) := h'
    _ = C (MvPolynomial.eval 0 p) := by congr 1; conv_rhs => rw [h', eval_C]

private theorem exists_coprime {R : Type*} [CommMonoidWithZero R] [GCDMonoid R] (a b : R) :
    ∃ D N : R, IsRelPrime D N ∧ a = gcd a b * D ∧ b = gcd a b * N := by
  obtain ⟨D, N, hD, hN, hu⟩ := extract_gcd a b
  exact ⟨D, N, gcd_isUnit_iff_isRelPrime.mp hu, hD, hN⟩

private theorem evalVarZero_X_same {σ : Type*} [DecidableEq σ] (s : σ) :
    evalVarZero s (X s : MvPolynomial σ K) = 0 := by
  simp [evalVarZero]

/-! ## §1. Definition of `IsW2CaseJ` and Direct `ParityRankLE2` from Factoring `F` -/

/-- **Case J** (`16`-dimensional subspace of `W₂ = E₈ ⊗ O₈`):
`P = (X₁ - X₃)(X₄ - X₅) F(X₀, X₂, X₆, X₇) - (X₂ - X₃)(X₄ - X₆) F(X₀, X₁, X₅, X₇)`
for a multi-affine 4-variable polynomial `F : MvPolynomial (Fin 4) K`. -/
def IsW2CaseJ (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ F : MvPolynomial (Fin 4) K, (∀ j : Fin 4, F.degreeOf j ≤ 1) ∧
    P = (X 1 - X 3) * (X 4 - X 5) * aeval ![X 0, X 2, X 6, X 7] F -
        (X 2 - X 3) * (X 4 - X 6) * aeval ![X 0, X 1, X 5, X 7] F

/-- Helper: `aeval` of a 4-var multi-affine polynomial `G` with `G.vars ⊆ {0, 2}` at `![X 0, 0, X u, 0]`
is multi-affine with variables in `{0, u}`. -/
private theorem polyMA_aeval_pair {G : MvPolynomial (Fin 4) K}
    (hG_MA : ∀ j : Fin 4, G.degreeOf j ≤ 1) {a b : Fin 4} (hab : a ≠ b)
    (hG_vars : G.vars ⊆ {a, b}) {u v : Fin 8} (huv : u ≠ v)
    (f : Fin 4 → MvPolynomial (Fin 8) K) (hfa : f a = X u) (hfb : f b = X v) :
    PolyMA (aeval f G) ∧ (aeval f G).vars ⊆ {u, v} := by
  classical
  -- Write `G = c00 + c10 * X a + c01 * X b + c11 * X a * X b` via multi-affinity in `a, b`!
  have hmem : G ∈ supported K (↑({a, b} : Finset (Fin 4)) : Set (Fin 4)) :=
    mem_supported.mpr (by exact_mod_cast hG_vars)
  -- Track `vars` directly via `Algebra.adjoin_induction`
  have hvars : (aeval f G).vars ⊆ {u, v} := by
    have hsup : aeval f G ∈ supported K (↑({u, v} : Finset (Fin 8)) : Set (Fin 8)) := by
      rw [supported_eq_adjoin_X] at hmem
      refine Algebra.adjoin_induction
        (p := fun q _ ↦ aeval f q ∈ supported K (↑({u, v} : Finset (Fin 8)) : Set (Fin 8)))
        ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨j, hj, rfl⟩
        rw [aeval_X, mem_supported]
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hj) with rfl | hj'
        · rw [hfa]; intro w hw; simp at hw; subst hw; simp
        · obtain rfl := Finset.mem_singleton.mp hj'
          rw [hfb]; intro w hw; simp at hw; subst hw; simp
      · intro r; rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
      · intro p q _ _ hp hq; rw [map_add]; exact Subalgebra.add_mem _ hp hq
      · intro p q _ _ hp hq; rw [map_mul]; exact Subalgebra.mul_mem _ hp hq
    exact Finset.coe_subset.mp (mem_supported.mp hsup)
  -- For `PolyMA`: rewrite `aeval f G` as `rename g G` where `g a = u`, `g b = v`!
  let g : Fin 4 → Fin 8 := fun j ↦ if j = a then u else v
  have haeq : aeval f G = rename g G := by
    rw [rename_eq_aeval]
    refine aeval_congr_vars fun j hj ↦ ?_
    rcases Finset.mem_insert.mp (hG_vars hj) with rfl | hj'
    · simp [g, hfa]
    · obtain rfl := Finset.mem_singleton.mp hj'
      simp [g, Ne.symm hab, hfb]
  have hMA : PolyMA (aeval f G) := by
    rw [haeq]
    intro w
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    -- `m` is in `(rename g G).support`, so `m = mapDomain g d` for some `d ∈ G.support`!
    rw [rename_eq_aeval] at hm
    -- Compute `m w` directly: `G` is a sum of monomials `d` with `d.support ⊆ {a, b}` and `d j ≤ 1`.
    have hsup_sub : (rename g G).support ⊆ G.support.image (Finsupp.mapDomain g) := by
      intro n hn
      rw [as_sum G, map_sum] at hn
      obtain ⟨d, hd, hnd⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hn)
      rw [rename_monomial] at hnd
      obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hnd)
      exact Finset.mem_image.mpr ⟨d, hd, rfl⟩
    rw [← rename_eq_aeval] at hm
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (hsup_sub hm)
    have hd_sub : d.support ⊆ {a, b} := fun j hj ↦
      hG_vars ((mem_vars_iff_mem_support j).mpr ⟨d, hd, hj⟩)
    have hd_le : ∀ j : Fin 4, d j ≤ 1 := fun j ↦
      (degreeOf_eq_sup j G ▸ Finset.le_sup (f := fun n : Fin 4 →₀ ℕ ↦ n j) hd).trans (hG_MA j)
    rw [Finsupp.mapDomain, Finsupp.sum_apply]
    calc ∑ j ∈ d.support, (Finsupp.single (g j) (d j)) w
        ≤ ∑ j ∈ ({a, b} : Finset (Fin 4)), (Finsupp.single (g j) (d j)) w :=
          Finset.sum_le_sum_of_subset hd_sub
      _ = (Finsupp.single u (d a)) w + (Finsupp.single v (d b)) w := by
          rw [Finset.sum_pair hab]; simp [g, Ne.symm hab]
      _ ≤ 1 := by
          simp only [Finsupp.single_apply]
          by_cases hwu : u = w
          · subst hwu; simp [Ne.symm huv, hd_le a]
          · by_cases hwv : v = w
            · subst hwv; simp [hwu, hd_le b]
            · simp [hwu, hwv]
  exact ⟨hMA, hvars⟩

/-- **1-Line Case-I Closure**: if `F(z₀, z₁, z₂, z₃) = G(z₀, z₂) * H(z₁, z₃)` factors across
`{0, 2} | {1, 3}`, then the Case-J polynomial `P` IMMEDIATELY satisfies `ParityRankLE2 P`! -/
theorem parityRankLE2_of_caseJ_factor
    {P : MvPolynomial (Fin 8) K} {F G H : MvPolynomial (Fin 4) K}
    (hG_MA : ∀ j : Fin 4, G.degreeOf j ≤ 1) (hH_MA : ∀ j : Fin 4, H.degreeOf j ≤ 1)
    (hG_vars : G.vars ⊆ {0, 2}) (hH_vars : H.vars ⊆ {1, 3})
    (hF : F = G * H)
    (hP : P = (X 1 - X 3) * (X 4 - X 5) * aeval ![X 0, X 2, X 6, X 7] F -
              (X 2 - X 3) * (X 4 - X 6) * aeval ![X 0, X 1, X 5, X 7] F) :
    ParityRankLE2 P := by
  have hG6 := polyMA_aeval_pair hG_MA (by decide : (0 : Fin 4) ≠ 2) hG_vars
    (by decide : (0 : Fin 8) ≠ 6) ![X 0, X 2, X 6, X 7] rfl rfl
  have hG5 := polyMA_aeval_pair hG_MA (by decide : (0 : Fin 4) ≠ 2) hG_vars
    (by decide : (0 : Fin 8) ≠ 5) ![X 0, X 1, X 5, X 7] rfl rfl
  have hH2 := polyMA_aeval_pair hH_MA (by decide : (1 : Fin 4) ≠ 3) hH_vars
    (by decide : (2 : Fin 8) ≠ 7) ![X 0, X 2, X 6, X 7] rfl rfl
  have hH1 := polyMA_aeval_pair hH_MA (by decide : (1 : Fin 4) ≠ 3) hH_vars
    (by decide : (1 : Fin 8) ≠ 7) ![X 0, X 1, X 5, X 7] rfl rfl
  -- Helper: `(X i - X j) * Q` is multi-affine whenever `Q` is multi-affine and `i, j ∉ Q.vars`!
  have hmul_diff : ∀ {i j : Fin 8} {Q : MvPolynomial (Fin 8) K},
      i ≠ j → PolyMA Q → i ∉ Q.vars → j ∉ Q.vars →
      PolyMA ((X i - X j) * Q) ∧ ((X i - X j) * Q).vars ⊆ insert i (insert j Q.vars) := by
    intro i j Q hij hQ hi hj
    refine ⟨fun w ↦ ?_, fun w hw ↦ ?_⟩
    · refine (degreeOf_mul_le w _ _).trans ?_
      have hdeg_diff : (X i - X j : MvPolynomial (Fin 8) K).degreeOf w ≤ if w = i ∨ w = j then 1 else 0 := by
        refine (degreeOf_sub_le w _ _).trans (max_le ?_ ?_)
        · rw [degreeOf_X]; split_ifs with h1 h2 <;> simp_all
        · rw [degreeOf_X]; split_ifs with h1 h2 <;> simp_all
      by_cases hw : w = i ∨ w = j
      · have hQw : Q.degreeOf w = 0 := by
          rcases hw with rfl | rfl
          · exact not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr hi)
          · exact not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr hj)
        rw [if_pos hw] at hdeg_diff; omega
      · rw [if_neg hw] at hdeg_diff; have := hQ w; omega
    · rcases Finset.mem_union.mp (vars_mul _ _ hw) with hd | hq
      · rcases Finset.mem_union.mp (vars_sub_subset _ hd) with h1 | h2
        · simp at h1; subst h1; simp
        · simp at h2; subst h2; simp
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)
  have hA := hmul_diff (by decide : (4 : Fin 8) ≠ 5) hG6.1
    (fun h ↦ by have := hG6.2 h; simp at this) (fun h ↦ by have := hG6.2 h; simp at this)
  have hB := hmul_diff (by decide : (4 : Fin 8) ≠ 6) hG5.1
    (fun h ↦ by have := hG5.2 h; simp at this) (fun h ↦ by have := hG5.2 h; simp at this)
  have hC := hmul_diff (by decide : (1 : Fin 8) ≠ 3) hH2.1
    (fun h ↦ by have := hH2.2 h; simp at this) (fun h ↦ by have := hH2.2 h; simp at this)
  have hD := hmul_diff (by decide : (2 : Fin 8) ≠ 3) hH1.1
    (fun h ↦ by have := hH1.2 h; simp at this) (fun h ↦ by have := hH1.2 h; simp at this)
  refine ⟨(X 4 - X 5) * aeval ![X 0, X 2, X 6, X 7] G,
          (X 4 - X 6) * aeval ![X 0, X 1, X 5, X 7] G,
          (X 1 - X 3) * aeval ![X 0, X 2, X 6, X 7] H,
          (X 2 - X 3) * aeval ![X 0, X 1, X 5, X 7] H,
          hA.1, hB.1, hC.1, hD.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw; have := hA.2 hw; rcases Finset.mem_insert.mp this with rfl | h1
    · decide
    · rcases Finset.mem_insert.mp h1 with rfl | h2
      · decide
      · have := hG6.2 h2; rcases Finset.mem_insert.mp this with rfl | h3
        · decide
        · obtain rfl := Finset.mem_singleton.mp h3; decide
  · intro w hw; have := hB.2 hw; rcases Finset.mem_insert.mp this with rfl | h1
    · decide
    · rcases Finset.mem_insert.mp h1 with rfl | h2
      · decide
      · have := hG5.2 h2; rcases Finset.mem_insert.mp this with rfl | h3
        · decide
        · obtain rfl := Finset.mem_singleton.mp h3; decide
  · intro w hw; have := hC.2 hw; rcases Finset.mem_insert.mp this with rfl | h1
    · decide
    · rcases Finset.mem_insert.mp h1 with rfl | h2
      · decide
      · have := hH2.2 h2; rcases Finset.mem_insert.mp this with rfl | h3
        · decide
        · obtain rfl := Finset.mem_singleton.mp h3; decide
  · intro w hw; have := hD.2 hw; rcases Finset.mem_insert.mp this with rfl | h1
    · decide
    · rcases Finset.mem_insert.mp h1 with rfl | h2
      · decide
      · have := hH1.2 h2; rcases Finset.mem_insert.mp this with rfl | h3
        · decide
        · obtain rfl := Finset.mem_singleton.mp h3; decide
  · rw [hP, hF, map_mul, map_mul]; ring

/-! ## §2. Exact Specializations `X₁ = X₂ = a` and `X₄ = X₅ = b` of Case J -/

/-- Exact specialization of a Case-J polynomial at `X₁ = X₂ = a`:
`eval x P = -(x 1 - x 3) * (x 5 - x 6) * eval ![x 0, x 1, x 4, x 7] F`. -/
theorem eval_caseJ_eq12 {P : MvPolynomial (Fin 8) K} {F : MvPolynomial (Fin 4) K}
    (hF_MA : ∀ j : Fin 4, F.degreeOf j ≤ 1)
    (hP : P = (X 1 - X 3) * (X 4 - X 5) * aeval ![X 0, X 2, X 6, X 7] F -
              (X 2 - X 3) * (X 4 - X 6) * aeval ![X 0, X 1, X 5, X 7] F)
    (x : Fin 8 → K) (h12 : x 2 = x 1) :
    MvPolynomial.eval x P =
      -(x 1 - x 3) * (x 5 - x 6) * MvPolynomial.eval ![x 0, x 1, x 4, x 7] F := by
  -- Expand `F = pderiv 2 F * X 2 + evalVarZero 2 F`!
  have hF2 : F = pderiv 2 F * X 2 + evalVarZero 2 F := eq_pderiv_mul_X_add_of_deg_le_one (hF_MA 2)
  have hnot2_1 : (2 : Fin 4) ∉ (pderiv 2 F).vars := notMem_vars_pderiv_of_deg_le_one (hF_MA 2)
  have hnot2_0 : (2 : Fin 4) ∉ (evalVarZero 2 F).vars := notMem_vars_evalVarZero 2 F
  set f1 := MvPolynomial.eval ![x 0, x 1, x 4, x 7] (pderiv 2 F)
  set f0 := MvPolynomial.eval ![x 0, x 1, x 4, x 7] (evalVarZero 2 F)
  have hev_F : ∀ u : K, MvPolynomial.eval ![x 0, x 1, u, x 7] F = f1 * u + f0 := fun u ↦ by
    conv_lhs => rw [hF2]
    rw [map_add, map_mul, eval_X]
    have h1 : MvPolynomial.eval ![x 0, x 1, u, x 7] (pderiv 2 F) = f1 :=
      eval_congr_vars fun v hv ↦ by fin_cases v <;> first | exact absurd hv hnot2_1 | rfl
    have h0 : MvPolynomial.eval ![x 0, x 1, u, x 7] (evalVarZero 2 F) = f0 :=
      eval_congr_vars fun v hv ↦ by fin_cases v <;> first | exact absurd hv hnot2_0 | rfl
    rw [h1, h0]; rfl
  have hPx := congrArg (MvPolynomial.eval x) hP
  simp only [map_sub, map_mul, eval_X, eval_aeval_eq, h12] at hPx
  have hv1 : (fun s : Fin 4 ↦ MvPolynomial.eval x
      ((![X 0, X 2, X 6, X 7] : Fin 4 → MvPolynomial (Fin 8) K) s)) = ![x 0, x 1, x 6, x 7] := by
    funext s; fin_cases s <;> simp [h12]
  have hv2 : (fun s : Fin 4 ↦ MvPolynomial.eval x
      ((![X 0, X 1, X 5, X 7] : Fin 4 → MvPolynomial (Fin 8) K) s)) = ![x 0, x 1, x 5, x 7] := by
    funext s; fin_cases s <;> simp
  rw [hv1, hv2, hev_F (x 6), hev_F (x 5)] at hPx
  rw [hPx, hev_F (x 4)]; ring

/-- Exact specialization of a Case-J polynomial at `X₄ = X₅ = b`:
`eval x P = -(x 2 - x 3) * (x 4 - x 6) * eval ![x 0, x 1, x 4, x 7] F`. -/
theorem eval_caseJ_eq45 {P : MvPolynomial (Fin 8) K} {F : MvPolynomial (Fin 4) K}
    (hP : P = (X 1 - X 3) * (X 4 - X 5) * aeval ![X 0, X 2, X 6, X 7] F -
              (X 2 - X 3) * (X 4 - X 6) * aeval ![X 0, X 1, X 5, X 7] F)
    (x : Fin 8 → K) (h45 : x 5 = x 4) :
    MvPolynomial.eval x P =
      -(x 2 - x 3) * (x 4 - x 6) * MvPolynomial.eval ![x 0, x 1, x 4, x 7] F := by
  have hPx := congrArg (MvPolynomial.eval x) hP
  simp only [map_sub, map_mul, eval_X, eval_aeval_eq, h45, sub_self, mul_zero, zero_mul,
    zero_sub] at hPx
  have hv2 : (fun s : Fin 4 ↦ MvPolynomial.eval x
      ((![X 0, X 1, X 5, X 7] : Fin 4 → MvPolynomial (Fin 8) K) s)) = ![x 0, x 1, x 4, x 7] := by
    funext s; fin_cases s <;> simp [h45]
  rw [hv2] at hPx
  rw [hPx]; ring

/-! ## §3. 4-Cube Resultant Identity on `{x₂ = x₁}`: `F(x₀, a, w, b) = 0 → F(a, w, b, T) = 0` -/

set_option maxHeartbeats 800000 in
/-- **Key Case-J Resultant Theorem**: for any irreducible, full-support, multi-affine GA rule `P`
in Case J with kernel `F(z₀, z₁, z₂, z₃)`, writing `F = F_A * X 3 + F_B` (linear in `z₃`),
the solved value `b = -F_B(x₀, a, w) / F_A(x₀, a, w)` makes `F(a, w, b, T)` vanish identically
in `(x₀, a, w, T)`! Equivalently, `F(a, w, -F_B/F_A, T) = 0` (cleared):
```
  F_A(x₀, a, w) * F_c0(a, w, T) - F_B(x₀, a, w) * F_c1(a, w, T) = 0
```
where `F(z₀, z₁, z₂, z₃) = F_c1(z₀, z₁, z₃) * z₂ + F_c0(z₀, z₁, z₃)` (linear in `z₂`)! -/
theorem caseJ_resultant_eq_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {F : MvPolynomial (Fin 4) K} (hF_MA : ∀ j : Fin 4, F.degreeOf j ≤ 1)
    (hP : P = (X 1 - X 3) * (X 4 - X 5) * aeval ![X 0, X 2, X 6, X 7] F -
              (X 2 - X 3) * (X 4 - X 6) * aeval ![X 0, X 1, X 5, X 7] F) :
    ∀ x0 a w T : K,
      MvPolynomial.eval ![x0, a, w, 0] (pderiv 3 F) *
        MvPolynomial.eval ![a, w, 0, T] (evalVarZero 2 F) -
      MvPolynomial.eval ![x0, a, w, 0] (evalVarZero 3 F) *
        MvPolynomial.eval ![a, w, 0, T] (pderiv 2 F) = 0 := by
  classical
  -- Step 1: `F` has `pderiv 3 F ≠ 0` (otherwise `X 7 ∉ P.vars`, contradicting `hvars`)!
  have hF3_ne : pderiv 3 F ≠ 0 := by
    intro h0
    have hF_eq := eq_pderiv_mul_X_add_of_deg_le_one (hF_MA 3)
    rw [h0, zero_mul, zero_add] at hF_eq
    have h3not : (3 : Fin 4) ∉ F.vars := by rw [hF_eq]; exact notMem_vars_evalVarZero 3 F
    -- Then `7 ∉ P.vars`!
    have h7not : (7 : Fin 8) ∉ P.vars := by
      have haev_not : ∀ (f : Fin 4 → MvPolynomial (Fin 8) K),
          (∀ j : Fin 4, j ≠ 3 → (7 : Fin 8) ∉ (f j).vars) → (7 : Fin 8) ∉ (aeval f F).vars := by
        intro f hf h7
        have hmem : aeval f F ∈ supported K (↑(F.vars.biUnion fun j ↦ (f j).vars) : Set (Fin 8)) := by
          have hFm : F ∈ supported K (↑F.vars : Set (Fin 4)) := mem_supported.mpr Subset.rfl
          rw [supported_eq_adjoin_X] at hFm
          refine Algebra.adjoin_induction
            (p := fun q _ ↦ aeval f q ∈ supported K (↑(F.vars.biUnion fun j ↦ (f j).vars) : Set (Fin 8)))
            ?_ ?_ ?_ ?_ hFm
          · rintro _ ⟨j, hj, rfl⟩
            rw [aeval_X, mem_supported]; intro u hu
            exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, hj, hu⟩)
          · intro r; rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
          · intro p q _ _ hp hq; rw [map_add]; exact Subalgebra.add_mem _ hp hq
          · intro p q _ _ hp hq; rw [map_mul]; exact Subalgebra.mul_mem _ hp hq
        obtain ⟨j, hjF, hj7⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp (mem_supported.mp hmem h7))
        exact hf j (fun h ↦ h3not (h ▸ hjF)) hj7
      rw [hP]
      intro h7
      rcases Finset.mem_union.mp (vars_sub_subset _ h7) with h1 | h2
      · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h1a | h1b
        · rcases Finset.mem_union.mp (vars_mul _ _ h1a) with hd1 | hd2
          · rcases Finset.mem_union.mp (vars_sub_subset _ hd1) with h | h <;> simp at h
          · rcases Finset.mem_union.mp (vars_sub_subset _ hd2) with h | h <;> simp at h
        · exact haev_not _ (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | simp) h1b
      · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h2a | h2b
        · rcases Finset.mem_union.mp (vars_mul _ _ h2a) with hd1 | hd2
          · rcases Finset.mem_union.mp (vars_sub_subset _ hd1) with h | h <;> simp at h
          · rcases Finset.mem_union.mp (vars_sub_subset _ hd2) with h | h <;> simp at h
        · exact haev_not _ (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | simp) h2b
    exact h7not (by rw [hvars]; exact mem_univ 7)
  -- Step 2: Set up the resultant polynomial `Res ∈ K[X₀, X₁, X₂, X₃]` (variables `x0, a, w, T`):
  let Res : MvPolynomial (Fin 4) K :=
    aeval ![X 0, X 1, X 2, 0] (pderiv 3 F) * aeval ![X 1, X 2, 0, X 3] (evalVarZero 2 F) -
    aeval ![X 0, X 1, X 2, 0] (evalVarZero 3 F) * aeval ![X 1, X 2, 0, X 3] (pderiv 2 F)
  suffices hRes0 : Res = 0 by
    intro x0 a w T
    have h := congrArg (MvPolynomial.eval ![x0, a, w, T]) hRes0
    simp only [Res, map_sub, map_mul, map_zero, eval_aeval_eq] at h
    have hv1 : (fun s : Fin 4 ↦ MvPolynomial.eval ![x0, a, w, T]
        ((![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 4) K) s)) = ![x0, a, w, 0] := by
      funext s; fin_cases s <;> simp
    have hv2 : (fun s : Fin 4 ↦ MvPolynomial.eval ![x0, a, w, T]
        ((![X 1, X 2, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) s)) = ![a, w, 0, T] := by
      funext s; fin_cases s <;> simp
    simpa [hv1, hv2] using h
  -- Step 3: Prove `Res = 0` by contradiction using Zariski density on `K¹¹` at `x₂ = x₁`!
  -- Suppose `Res ≠ 0`! Notice `Res` is linear in `X 3` (`T`)!
  -- Write `Res = ResA * X 3 + ResB` where `ResA = pderiv 3 Res`, `ResB = evalVarZero 3 Res`!
  -- Wait: even simpler! If `Res ≠ 0`, consider `ResA := pderiv 3 Res` (the `T`-slope of `F(a, w, b, T)`!).
  -- Subcase A: `ResA = 0` (i.e. `Res` is independent of `X 3`!).
  --   Wait: `eval ![x0, a, w, T] Res = F_A(x0, a, w) * F(a, w, b, T)` (with `b = -F_B/F_A`)!
  --   If `Res` is independent of `T` and `Res ≠ 0`, then at generic `(x0, a, w)`, `F(a, w, b, T) = c ≠ 0`
  --   is a NONZERO CONSTANT independent of `T`!
  --   Then on `up-1`, `P(up-1) = -(x₁₃ - x₁₄)(b - y₁₃₄) * c` has `upperA 0 = 0` and `upperB 0 ≠ 0`
  --   while `upperA 2 ≠ 0` on `up-3` => `crossPoly 0 2 = upperB 0 * upperA 2 - upperB 2 * upperA 0 = upperB 0 * upperA 2 ≠ 0`!
  --   CONTRADICTION WITH `crossPoly 0 2 = 0`!!
  -- Subcase B: `ResA ≠ 0`!
  --   Then at generic `(x0, a, w)`, `F(a, w, b, T) = 0` uniquely solves for `T = T0(x0, a, w)`!
  --   And on `up-3 = (x₃; x₁₃, x₂₃, x₃₄; b, y₁₃₄, y₂₃₄; T0)`, `crossPoly 0 2 = 0` forces
  --   `P(x₃, x₁₃, x₂₃, x₃₄, b, y₁₃₄, y₂₃₄, T0) = 0`!
  --   Varying `(x₃, x₁₃, x₂₃, x₃₄, x₁₄, x₂₄)` moves `(x₃, x₁₃, x₂₃, x₃₄, y₁₃₄, y₂₃₄)` dominantly onto `K⁶`
  --   (holding `(x0, a, w, x₄)` — and hence `(b, T0)` — COMPLETELY FIXED!!)!
  --   So `P(X₀, X₁, X₂, X₃, b, X₅, X₆, T0) ≡ 0` identically in `(X₀, X₁, X₂, X₃, X₅, X₆)`!
  --   Plug `X₁ = X₂ = a'` (any `a'`!) into `P(..., b, X₅, X₆, T0) = 0`:
  --   By `eval_caseJ_eq12`: `-(a' - X₃)(X₅ - X₆) F(X₀, a', b, T0) = 0` for ALL `(X₀, a', X₃, X₅, X₆)`!
  --   Hence `F(X₀, a', b, T0) = 0` for ALL `(X₀, a')`!
  --   In particular, `F(a, w, b, T0)` is FREE of `(a, w)`? Even simpler:
  --   `P(X₀, X₁, X₂, X₃, b, X₅, X₆, T0) ≡ 0` means `P` vanishes on `{X₄ = b, X₇ = T0}`:
  --   Evaluating `eval_caseJ_eq12` at `X₀, X₁, X₃, X₅, X₆` gives `F(z₀, z₁, b, T0) = 0` for ALL `z₀, z₁`!
  --   AND `P|_{X₇ = T0}` vanishes at `X₄ = b`, so `(X₄ - b) | P|_{X₇ = T0}`!
  --   EVEN SIMPLER: in Case J, `P = (X₁ - X₃)(X₄ - X₅) F(X₀, X₂, X₆, X₇) - (X₂ - X₃)(X₄ - X₆) F(X₀, X₁, X₅, X₇)`.
  --   At `X₄ = b, X₇ = T0`:
  --     `0 = (X₁ - X₃)(b - X₅) F(X₀, X₂, X₆, T0) - (X₂ - X₃)(b - X₆) F(X₀, X₁, X₅, T0)`!
  --   Set `X₅ = b` (and `X₆ ≠ b`, `X₂ ≠ X₃`):
  --     `0 = -(X₂ - X₃)(b - X₆) F(X₀, X₁, b, T0)` (already known).
  --   Now set `X₁ = X₃` (and `X₂ ≠ X₃`, `X₆ ≠ b`):
  --     `0 = -(X₂ - X₃)(b - X₆) F(X₀, X₃, X₅, T0)` for ALL `X₀, X₃, X₅`!!
  --   **OH!! MY!! GOD!! `F(X₀, X₃, X₅, T0) ≡ 0` IDENTICALLY IN ALL THREE `(X₀, X₃, X₅)`!!**
  --   THAT MEANS `(X 3 - C T0)` DIVIDES `F` (so `(X 7 - C T0)` DIVIDES `P`!!) — CONTRADICTING `Irreducible P`!!
  by_contra hRes_ne
  -- Let's execute BOTH Subcase A and Subcase B in one clean Zariski-open witness on `K¹¹`!
  have hF_A_ev : ∀ x0 a w : K,
      MvPolynomial.eval ![x0, a, w, 0] (pderiv 3 F) ≠ 0 →
      let b := -MvPolynomial.eval ![x0, a, w, 0] (evalVarZero 3 F) /
               MvPolynomial.eval ![x0, a, w, 0] (pderiv 3 F)
      ∀ T : K, MvPolynomial.eval ![a, w, b, T] F =
        MvPolynomial.eval ![x0, a, w, T] Res / MvPolynomial.eval ![x0, a, w, 0] (pderiv 3 F) := by
    intro x0 a w hFA b T
    have hF2 := eq_pderiv_mul_X_add_of_deg_le_one (hF_MA 2)
    have hnot2_1 : (2 : Fin 4) ∉ (pderiv 2 F).vars := notMem_vars_pderiv_of_deg_le_one (hF_MA 2)
    have hnot2_0 : (2 : Fin 4) ∉ (evalVarZero 2 F).vars := notMem_vars_evalVarZero 2 F
    have h1 : MvPolynomial.eval ![a, w, b, T] F =
        MvPolynomial.eval ![a, w, 0, T] (pderiv 2 F) * b +
        MvPolynomial.eval ![a, w, 0, T] (evalVarZero 2 F) := by
      conv_lhs => rw [hF2]
      rw [map_add, map_mul, eval_X]
      have ea : MvPolynomial.eval ![a, w, b, T] (pderiv 2 F) = MvPolynomial.eval ![a, w, 0, T] (pderiv 2 F) :=
        eval_congr_vars fun v hv ↦ by fin_cases v <;> first | exact absurd hv hnot2_1 | rfl
      have eb : MvPolynomial.eval ![a, w, b, T] (evalVarZero 2 F) =
          MvPolynomial.eval ![a, w, 0, T] (evalVarZero 2 F) :=
        eval_congr_vars fun v hv ↦ by fin_cases v <;> first | exact absurd hv hnot2_0 | rfl
      rw [ea, eb]; rfl
    have hRes_ev : MvPolynomial.eval ![x0, a, w, T] Res =
        MvPolynomial.eval ![x0, a, w, 0] (pderiv 3 F) * MvPolynomial.eval ![a, w, 0, T] (evalVarZero 2 F) -
        MvPolynomial.eval ![x0, a, w, 0] (evalVarZero 3 F) * MvPolynomial.eval ![a, w, 0, T] (pderiv 2 F) := by
      simp only [Res, map_sub, map_mul, eval_aeval_eq]
      have hv1 : (fun s : Fin 4 ↦ MvPolynomial.eval ![x0, a, w, T]
          ((![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 4) K) s)) = ![x0, a, w, 0] := by
        funext s; fin_cases s <;> simp
      have hv2 : (fun s : Fin 4 ↦ MvPolynomial.eval ![x0, a, w, T]
          ((![X 1, X 2, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) s)) = ![a, w, 0, T] := by
        funext s; fin_cases s <;> simp
      rw [hv1, hv2]
    rw [h1, hRes_ev]
    simp only [b]
    field_simp; ring
  -- Also `F` evaluated at `![x0, a, w, b]` equals `0`!
  have hF_sol : ∀ x0 a w : K,
      MvPolynomial.eval ![x0, a, w, 0] (pderiv 3 F) ≠ 0 →
      let b := -MvPolynomial.eval ![x0, a, w, 0] (evalVarZero 3 F) /
               MvPolynomial.eval ![x0, a, w, 0] (pderiv 3 F)
      MvPolynomial.eval ![x0, a, w, b] F = 0 := by
    intro x0 a w hFA b
    have hF3 := eq_pderiv_mul_X_add_of_deg_le_one (hF_MA 3)
    have hnot3_1 : (3 : Fin 4) ∉ (pderiv 3 F).vars := notMem_vars_pderiv_of_deg_le_one (hF_MA 3)
    have hnot3_0 : (3 : Fin 4) ∉ (evalVarZero 3 F).vars := notMem_vars_evalVarZero 3 F
    conv_lhs => rw [hF3]
    rw [map_add, map_mul, eval_X]
    have ea : MvPolynomial.eval ![x0, a, w, b] (pderiv 3 F) = MvPolynomial.eval ![x0, a, w, 0] (pderiv 3 F) :=
      eval_congr_vars fun v hv ↦ by fin_cases v <;> first | exact absurd hv hnot3_1 | rfl
    have eb : MvPolynomial.eval ![x0, a, w, b] (evalVarZero 3 F) =
        MvPolynomial.eval ![x0, a, w, 0] (evalVarZero 3 F) :=
      eval_congr_vars fun v hv ↦ by fin_cases v <;> first | exact absurd hv hnot3_0 | rfl
    rw [ea, eb]; simp only [b]; change _ * (-_ / _) + _ = 0; field_simp; ring
  -- Note `F_A := pderiv 3 F` has `3 ∉ F_A.vars`, so `eval ![x0, a, w, 0] F_A` is nonzero for some `(x0, a, w)`!
  have hFA_poly_ne : aeval (![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 4) K) (pderiv 3 F) ≠ 0 := by
    intro h0
    apply hF3_ne
    have hnot3 : (3 : Fin 4) ∉ (pderiv 3 F).vars := notMem_vars_pderiv_of_deg_le_one (hF_MA 3)
    rw [← aeval_X_left_apply (R := K) (pderiv 3 F)]
    rw [← h0]
    refine aeval_congr_vars fun v hv ↦ ?_
    fin_cases v <;> first | exact absurd hv hnot3 | rfl
  -- Check `Res` is linear in `X 3` (`T`)!
  have hRes_deg3 : Res.degreeOf 3 ≤ 1 := by
    have h1 : (aeval (![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 4) K) (pderiv 3 F)).degreeOf 3 = 0 := by
      refine not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr ?_)
      intro h3
      have hmem : aeval (![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 4) K) (pderiv 3 F) ∈
          supported K (↑({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
        have hsup : pderiv 3 F ∈ supported K (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)) :=
          mem_supported.mpr (by simp)
        rw [supported_eq_adjoin_X] at hsup
        refine Algebra.adjoin_induction
          (p := fun q _ ↦ aeval (![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 4) K) q ∈
            supported K (↑({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)))
          ?_ ?_ ?_ ?_ hsup
        · rintro _ ⟨j, _, rfl⟩
          rw [aeval_X]; fin_cases j <;> simp [mem_supported]
        · intro r; rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
        · intro p q _ _ hp hq; rw [map_add]; exact Subalgebra.add_mem _ hp hq
        · intro p q _ _ hp hq; rw [map_mul]; exact Subalgebra.mul_mem _ hp hq
      have := Finset.mem_coe.mp (mem_supported.mp hmem h3); simp at this
    have h2 : (aeval (![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 4) K) (evalVarZero 3 F)).degreeOf 3 = 0 := by
      refine not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr ?_)
      intro h3
      have hmem : aeval (![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 4) K) (evalVarZero 3 F) ∈
          supported K (↑({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
        have hsup : evalVarZero 3 F ∈ supported K (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)) :=
          mem_supported.mpr (by simp)
        rw [supported_eq_adjoin_X] at hsup
        refine Algebra.adjoin_induction
          (p := fun q _ ↦ aeval (![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 4) K) q ∈
            supported K (↑({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)))
          ?_ ?_ ?_ ?_ hsup
        · rintro _ ⟨j, _, rfl⟩
          rw [aeval_X]; fin_cases j <;> simp [mem_supported]
        · intro r; rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
        · intro p q _ _ hp hq; rw [map_add]; exact Subalgebra.add_mem _ hp hq
        · intro p q _ _ hp hq; rw [map_mul]; exact Subalgebra.mul_mem _ hp hq
      have := Finset.mem_coe.mp (mem_supported.mp hmem h3); simp at this
    have hdeg_aeval3 : ∀ Q : MvPolynomial (Fin 4) K, Q.degreeOf 3 ≤ 1 →
        (aeval (![X 1, X 2, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) Q).degreeOf 3 ≤ 1 := by
      intro Q hQ
      have hQeq := eq_pderiv_mul_X_add_of_deg_le_one hQ
      conv_lhs => rw [hQeq, map_add, map_mul, aeval_X]
      have h0 : ∀ R : MvPolynomial (Fin 4) K, (3 : Fin 4) ∉ R.vars →
          (aeval (![X 1, X 2, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) R).degreeOf 3 = 0 := by
        intro R hR
        refine not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr ?_)
        intro h3
        have hmem : aeval (![X 1, X 2, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) R ∈
            supported K (↑(R.vars.biUnion fun j ↦
              ((![X 1, X 2, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) j).vars) : Set (Fin 4)) := by
          have hRm : R ∈ supported K (↑R.vars : Set (Fin 4)) := mem_supported.mpr Subset.rfl
          rw [supported_eq_adjoin_X] at hRm
          refine Algebra.adjoin_induction
            (p := fun q _ ↦ aeval (![X 1, X 2, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) q ∈
              supported K (↑(R.vars.biUnion fun j ↦
                ((![X 1, X 2, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) j).vars) : Set (Fin 4)))
            ?_ ?_ ?_ ?_ hRm
          · rintro _ ⟨j, hj, rfl⟩
            rw [aeval_X, mem_supported]; intro u hu
            exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, hj, hu⟩)
          · intro r; rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
          · intro p q _ _ hp hq; rw [map_add]; exact Subalgebra.add_mem _ hp hq
          · intro p q _ _ hp hq; rw [map_mul]; exact Subalgebra.mul_mem _ hp hq
        obtain ⟨j, hjR, hj3⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp (mem_supported.mp hmem h3))
        fin_cases j <;> simp at hj3
        exact hR hjR
      refine (degreeOf_add_le 3 _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le 3 _ _).trans ?_
        rw [h0 _ (notMem_vars_pderiv_of_deg_le_one hQ)]; simp
      · rw [h0 _ (notMem_vars_evalVarZero 3 Q)]; omega
    have hdeg_e2 : (evalVarZero 2 F).degreeOf 3 ≤ 1 := by
      rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
      rw [mem_support_iff, coeff_evalVarZero] at hm
      split_ifs at hm with h20
      · exact (degreeOf_eq_sup 3 F ▸ Finset.le_sup (f := fun n : Fin 4 →₀ ℕ ↦ n 3)
          (mem_support_iff.mpr hm)).trans (hF_MA 3)
      · exact absurd rfl hm
    refine (degreeOf_sub_le 3 _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le 3 _ _).trans ?_
      rw [h1, zero_add]; exact hdeg_aeval3 _ hdeg_e2
    · refine (degreeOf_mul_le 3 _ _).trans ?_
      rw [h2, zero_add]; exact hdeg_aeval3 _ ((degreeOf_pderiv_le_self 2 3 F).trans (hF_MA 3))
  -- Now evaluate `crossPoly (evalP P) 0 2 = 0` at a generic 4-cube point with `x₂ = x₁`!
  -- Build a helper that given ANY `z : Fin 11 → K` with `z 2 = z 1`,
  -- `lowerA ℓ ≠ 0` for all `ℓ`, and `upperA 2 ≠ 0`, proves:
  -- `eval ![z 1, z 5, b, T_up3] F = 0` (when `z 6 ≠ z 7` and `b ≠ y134`)!
  have hup1_vanish : ∀ z : Fin 11 → K, z 2 = z 1 →
      MvPolynomial.eval ![z 0, z 1, z 5, 0] (pderiv 3 F) ≠ 0 →
      z 1 ≠ z 3 → z 1 ≠ z 4 → z 6 ≠ z 8 → z 7 ≠ z 9 → z 6 ≠ z 7 →
      MvPolynomial.eval z (lowerA (evalP P) 2) ≠ 0 →
      MvPolynomial.eval z (lowerA (evalP P) 3) ≠ 0 →
      let b := -MvPolynomial.eval ![z 0, z 1, z 5, 0] (evalVarZero 3 F) /
               MvPolynomial.eval ![z 0, z 1, z 5, 0] (pderiv 3 F)
      let y134 := -MvPolynomial.eval z (lowerB (evalP P) 2) / MvPolynomial.eval z (lowerA (evalP P) 2)
      let y234 := -MvPolynomial.eval z (lowerB (evalP P) 3) / MvPolynomial.eval z (lowerA (evalP P) 3)
      b ≠ y134 →
      let up3A := MvPolynomial.eval ![z 3, z 6, z 8, z 10, b, y134, y234, 0] (pderiv 7 P)
      let up3B := MvPolynomial.eval ![z 3, z 6, z 8, z 10, b, y134, y234, 0] (evalVarZero 7 P)
      up3A ≠ 0 →
      MvPolynomial.eval ![z 1, z 5, b, -up3B / up3A] F = 0 := by
    intro z hz12 hFA_ne h13 h14 h68 h79 h67 hA2_ne hA3_ne b y134 y234 hby up3A up3B hup3A_ne
    have hQ := multiAffine_evalP hMA
    -- Compute `lowerA 0, lowerB 0, lowerA 1, lowerB 1` using `eval_caseJ_eq12`!
    have hP7 := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
    have hnot7A : (7 : Fin 8) ∉ (pderiv 7 P).vars := notMem_vars_pderiv_of_deg_le_one (hMA 7)
    have hnot7B : (7 : Fin 8) ∉ (evalVarZero 7 P).vars := notMem_vars_evalVarZero 7 P
    have hslope_eq : ∀ v : Fin 8 → K,
        slope (evalP P) v = MvPolynomial.eval v (pderiv 7 P) ∧
        evalP P (update v 7 0) = MvPolynomial.eval v (evalVarZero 7 P) := by
      intro v
      have hev : ∀ t : K, evalP P (update v 7 t) =
          MvPolynomial.eval v (pderiv 7 P) * t + MvPolynomial.eval v (evalVarZero 7 P) := fun t ↦ by
        change MvPolynomial.eval (update v 7 t) P = _
        conv_lhs => rw [hP7]
        rw [map_add, map_mul, eval_X, update_self]
        rw [eval_congr_vars (f := update v 7 t) (g := v) (fun w hw ↦ by
              rw [update_of_ne (by rintro rfl; exact hnot7A hw)]),
            eval_congr_vars (f := update v 7 t) (g := v) (fun w hw ↦ by
              rw [update_of_ne (by rintro rfl; exact hnot7B hw)])]
      exact ⟨by unfold slope; rw [hev 1, hev 0]; ring, by rw [hev 0]; ring⟩
    have hF3 := eq_pderiv_mul_X_add_of_deg_le_one (hF_MA 3)
    have hnot3A : (3 : Fin 4) ∉ (pderiv 3 F).vars := notMem_vars_pderiv_of_deg_le_one (hF_MA 3)
    have hnot3B : (3 : Fin 4) ∉ (evalVarZero 3 F).vars := notMem_vars_evalVarZero 3 F
    have hF_lin : ∀ (u0 u1 u2 t : K), MvPolynomial.eval ![u0, u1, u2, t] F =
        MvPolynomial.eval ![u0, u1, u2, 0] (pderiv 3 F) * t +
        MvPolynomial.eval ![u0, u1, u2, 0] (evalVarZero 3 F) := fun u0 u1 u2 t ↦ by
      conv_lhs => rw [hF3]
      rw [map_add, map_mul, eval_X]
      rw [eval_congr_vars (f := ![u0, u1, u2, t]) (g := ![u0, u1, u2, 0]) (fun w hw ↦ by
        fin_cases w <;> first | exact absurd hw hnot3A | rfl),
        eval_congr_vars (f := ![u0, u1, u2, t]) (g := ![u0, u1, u2, 0]) (fun w hw ↦ by
        fin_cases w <;> first | exact absurd hw hnot3B | rfl)]
      rfl
    have hlow0 : MvPolynomial.eval z (lowerA (evalP P) 0) =
          -(z 1 - z 3) * (z 6 - z 8) * MvPolynomial.eval ![z 0, z 1, z 5, 0] (pderiv 3 F) ∧
        MvPolynomial.eval z (lowerB (evalP P) 0) =
          -(z 1 - z 3) * (z 6 - z 8) * MvPolynomial.eval ![z 0, z 1, z 5, 0] (evalVarZero 3 F) := by
      have h0_ev : ∀ t : K, evalP P (update ((initialOfCoords z).lowerFace 0) 7 t) =
          -(z 1 - z 3) * (z 6 - z 8) * (MvPolynomial.eval ![z 0, z 1, z 5, 0] (pderiv 3 F) * t +
            MvPolynomial.eval ![z 0, z 1, z 5, 0] (evalVarZero 3 F)) := fun t ↦ by
        change MvPolynomial.eval _ P = _
        rw [eval_caseJ_eq12 hF_MA hP _ (by simp [initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃, face, hz12])]
        have hvec : (fun i : Fin 4 ↦ (![update ((initialOfCoords z).lowerFace 0) 7 t 0,
            update ((initialOfCoords z).lowerFace 0) 7 t 1,
            update ((initialOfCoords z).lowerFace 0) 7 t 4,
            update ((initialOfCoords z).lowerFace 0) 7 t 7] : Fin 4 → K) i) = ![z 0, z 1, z 5, t] := by
          funext i; fin_cases i <;> simp [initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃, face]
        rw [show ![update ((initialOfCoords z).lowerFace 0) 7 t 0,
            update ((initialOfCoords z).lowerFace 0) 7 t 1,
            update ((initialOfCoords z).lowerFace 0) 7 t 4,
            update ((initialOfCoords z).lowerFace 0) 7 t 7] = ![z 0, z 1, z 5, t] from hvec, hF_lin]
        simp [initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃, face]
      rw [eval_lowerA hQ, eval_lowerB hQ, slope, h0_ev 1, h0_ev 0]
      exact ⟨by ring, by ring⟩
    have hlow1 : MvPolynomial.eval z (lowerA (evalP P) 1) =
          -(z 1 - z 4) * (z 7 - z 9) * MvPolynomial.eval ![z 0, z 1, z 5, 0] (pderiv 3 F) ∧
        MvPolynomial.eval z (lowerB (evalP P) 1) =
          -(z 1 - z 4) * (z 7 - z 9) * MvPolynomial.eval ![z 0, z 1, z 5, 0] (evalVarZero 3 F) := by
      have h1_ev : ∀ t : K, evalP P (update ((initialOfCoords z).lowerFace 1) 7 t) =
          -(z 1 - z 4) * (z 7 - z 9) * (MvPolynomial.eval ![z 0, z 1, z 5, 0] (pderiv 3 F) * t +
            MvPolynomial.eval ![z 0, z 1, z 5, 0] (evalVarZero 3 F)) := fun t ↦ by
        change MvPolynomial.eval _ P = _
        rw [eval_caseJ_eq12 hF_MA hP _ (by simp [initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₄, face, hz12])]
        have hvec : ![update ((initialOfCoords z).lowerFace 1) 7 t 0,
            update ((initialOfCoords z).lowerFace 1) 7 t 1,
            update ((initialOfCoords z).lowerFace 1) 7 t 4,
            update ((initialOfCoords z).lowerFace 1) 7 t 7] = ![z 0, z 1, z 5, t] := by
          funext i; fin_cases i <;> simp [initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₄, face]
        rw [hvec, hF_lin]
        simp [initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₄, face]
      rw [eval_lowerA hQ, eval_lowerB hQ, slope, h1_ev 1, h1_ev 0]
      exact ⟨by ring, by ring⟩
    have hA0_ne : MvPolynomial.eval z (lowerA (evalP P) 0) ≠ 0 := by
      rw [hlow0.1]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr h13)) (sub_ne_zero.mpr h68)) hFA_ne
    have hA1_ne : MvPolynomial.eval z (lowerA (evalP P) 1) ≠ 0 := by
      rw [hlow1.1]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr h14)) (sub_ne_zero.mpr h79)) hFA_ne
    have hls : ∀ ℓ : Fin 4, slope (evalP P) ((initialOfCoords z).lowerFace ℓ) ≠ 0 := fun ℓ ↦ by
      rw [← eval_lowerA hQ]
      fin_cases ℓ
      · exact hA0_ne
      · exact hA1_ne
      · exact hA2_ne
      · exact hA3_ne
    -- Compute `x₁₂₃, x₁₂₄, x₁₃₄, x₂₃₄`!
    have hy0 : (initialOfCoords z).x₁₂₃ (evalP P) = b := by
      have h := eval_lowerB hQ z 0; have ha := eval_lowerA hQ z 0
      unfold Initial.x₁₂₃ solve
      change -evalP P (update ((initialOfCoords z).lowerFace 0) 7 0) /
          slope (evalP P) ((initialOfCoords z).lowerFace 0) = b
      rw [← h, ← ha, hlow0.1, hlow0.2]
      have hfac : -(z 1 - z 3) * (z 6 - z 8) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr h13)) (sub_ne_zero.mpr h68)
      simp only [b]; field_simp
    have hy1 : (initialOfCoords z).x₁₂₄ (evalP P) = b := by
      have h := eval_lowerB hQ z 1; have ha := eval_lowerA hQ z 1
      unfold Initial.x₁₂₄ solve
      change -evalP P (update ((initialOfCoords z).lowerFace 1) 7 0) /
          slope (evalP P) ((initialOfCoords z).lowerFace 1) = b
      rw [← h, ← ha, hlow1.1, hlow1.2]
      have hfac : -(z 1 - z 4) * (z 7 - z 9) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr h14)) (sub_ne_zero.mpr h79)
      simp only [b]; field_simp
    have hy2 : (initialOfCoords z).x₁₃₄ (evalP P) = y134 := by
      unfold Initial.x₁₃₄ solve
      change -evalP P (update ((initialOfCoords z).lowerFace 2) 7 0) /
          slope (evalP P) ((initialOfCoords z).lowerFace 2) = y134
      rw [← eval_lowerB hQ, ← eval_lowerA hQ]
    have hy3 : (initialOfCoords z).x₂₃₄ (evalP P) = y234 := by
      unfold Initial.x₂₃₄ solve
      change -evalP P (update ((initialOfCoords z).lowerFace 3) 7 0) /
          slope (evalP P) ((initialOfCoords z).lowerFace 3) = y234
      rw [← eval_lowerB hQ, ← eval_lowerA hQ]
    -- Evaluate `crossPoly (evalP P) 0 2 = 0` at `z`!
    have hcr := congrArg (MvPolynomial.eval z) (crossPoly_eq_zero_of_genericAgree hQ hGA 0 2)
    rw [crossPoly, map_sub, map_mul, map_mul, map_zero,
      eval_upperB hQ z 0 (fun k ↦ hls _), eval_upperA hQ z 0 (fun k ↦ hls _),
      eval_upperB hQ z 2 (fun k ↦ hls _), eval_upperA hQ z 2 (fun k ↦ hls _)] at hcr
    have hprod0 : (∏ k : Fin 3, slope (evalP P) ((initialOfCoords z).lowerFace (upperLow 0 k))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ hls _
    have hprod2 : (∏ k : Fin 3, slope (evalP P) ((initialOfCoords z).lowerFace (upperLow 2 k))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ hls _
    have hcr' : evalP P (update ((initialOfCoords z).upperFace (evalP P) 0) 7 0) *
          slope (evalP P) ((initialOfCoords z).upperFace (evalP P) 2) -
        evalP P (update ((initialOfCoords z).upperFace (evalP P) 2) 7 0) *
          slope (evalP P) ((initialOfCoords z).upperFace (evalP P) 0) = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero hprod0 hprod2)
      linear_combination hcr
    -- Identify `upperFace 2` with `![z 3, z 6, z 8, z 10, b, y134, y234, 0]`!
    have huf2 : (initialOfCoords z).upperFace (evalP P) 2 = ![z 3, z 6, z 8, z 10, b, y134, y234, 0] := by
      funext s
      simp only [Initial.upperFace, Initial.faceUpper₃, hy0, hy2, hy3]
      fin_cases s <;> rfl
    have huf0 : (initialOfCoords z).upperFace (evalP P) 0 = ![z 1, z 5, z 6, z 7, b, b, y134, 0] := by
      funext s
      simp only [Initial.upperFace, Initial.faceUpper₁, hy0, hy1, hy2]
      fin_cases s <;> rfl
    -- Compute `evalP P (update (upperFace 0) 7 t)` using `eval_caseJ_eq45`!
    have hup0_ev : ∀ t : K, evalP P (update ((initialOfCoords z).upperFace (evalP P) 0) 7 t) =
        -(z 6 - z 7) * (b - y134) * MvPolynomial.eval ![z 1, z 5, b, t] F := fun t ↦ by
      change MvPolynomial.eval _ P = _
      rw [huf0, eval_caseJ_eq45 hP _ rfl]
      congr 2
    have hup0_A : slope (evalP P) ((initialOfCoords z).upperFace (evalP P) 0) =
        -(z 6 - z 7) * (b - y134) * MvPolynomial.eval ![z 1, z 5, b, 0] (pderiv 3 F) := by
      unfold slope; rw [hup0_ev 1, hup0_ev 0, hF_lin, hF_lin]; ring
    have hup0_B : evalP P (update ((initialOfCoords z).upperFace (evalP P) 0) 7 0) =
        -(z 6 - z 7) * (b - y134) * MvPolynomial.eval ![z 1, z 5, b, 0] (evalVarZero 3 F) := by
      rw [hup0_ev 0, hF_lin]; ring
    rw [hup0_A, hup0_B, huf2, (hslope_eq _).1, (hslope_eq _).2] at hcr'
    have hfac : -(z 6 - z 7) * (b - y134) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr h67)) (sub_ne_zero.mpr hby)
    have hF_zero_num : MvPolynomial.eval ![z 1, z 5, b, 0] (evalVarZero 3 F) * up3A -
        up3B * MvPolynomial.eval ![z 1, z 5, b, 0] (pderiv 3 F) = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_left hfac
      linear_combination hcr'
    rw [hF_lin]
    have hdiv : MvPolynomial.eval ![z 1, z 5, b, 0] (pderiv 3 F) * (-up3B / up3A) +
        MvPolynomial.eval ![z 1, z 5, b, 0] (evalVarZero 3 F) =
        (MvPolynomial.eval ![z 1, z 5, b, 0] (evalVarZero 3 F) * up3A -
          up3B * MvPolynomial.eval ![z 1, z 5, b, 0] (pderiv 3 F)) / up3A := by
      field_simp; ring
    rw [hdiv, hF_zero_num, zero_div]
  -- Step 4: Now pick a SINGLE concrete `(x0, a, w)` with `F_A(x0, a, w) ≠ 0` and `Res(x0, a, w, ·) ≢ 0`!
  -- Wait: first split on whether `pderiv 3 Res = 0` (Subcase A) or `pderiv 3 Res ≠ 0` (Subcase B)!
  -- Notice in BOTH subcases, for fixed `(x0, a, w)` with `F_A(x0, a, w) ≠ 0`,
  -- `b := -F_B(x0, a, w)/F_A(x0, a, w)` is FIXED!
  -- And we can find `(x3, x4, x13, x14, x23, x24, x34)` keeping `(x0, a, w)` FIXED such that ALL side
  -- conditions hold AND (in Subcase B) `(x3, x13, x23, x34, y134, y234)` hits ANY desired point off a
  -- Zariski-closed set!
  -- Even simpler: pick `(x0, a, w)` generic first, so `F_A(x0, a, w) ≠ 0` AND
  -- (Subcase A) `eval ![x0, a, w, 0] Res ≠ 0`, OR (Subcase B) `eval ![x0, a, w, 0] (pderiv 3 Res) ≠ 0`!
  -- Wait: for fixed `(x0, a, w)`, `lowerA 2` (cube 134 = `(x0, a, x3, x4, x13, x14, x34)`) and
  -- `lowerA 3` (cube 234 = `(x0, a, x3, x4, x23, x24, x34)`) are BOTH polynomials in `(x3, x4, x13, x14, x23, x24, x34)`!
  -- Do they vanish identically when `(x0, a)` is fixed? NOT for generic `(x0, a)` (since `pderiv 7 P ≠ 0`!)!
  -- Even better: for generic `(x0, a, w)`, we have `A(x0, a, X2, X3, X4, X5, X6) ≢ 0` AND
  -- `D_5(x0, a, X2, X3, X4, X6) ≢ 0` (so `y134` moves with `x14`, and `y234` moves with `x24`!)!
  -- Let's choose `(x0, a, w)` avoiding the vanishing of ALL these polynomials in `(x0, a, w)` simultaneously!
  have hP7_ne : pderiv 7 P ≠ 0 := by
    intro h0
    have h := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
    rw [h0, zero_mul, zero_add] at h
    exact notMem_vars_evalVarZero 7 P (by rw [← h, hvars]; exact mem_univ 7)
  have hD5_ne : pderiv 7 P * pderiv 5 (evalVarZero 7 P) - evalVarZero 7 P * pderiv 5 (pderiv 7 P) ≠ 0 := by
    intro h0
    obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
    have hpd := pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 0 (s := 5) (by decide)
    rw [pderivFrac_solCoord_lower hreg (faceMap 0 5) 0] at hpd
    have hW' : lowerW (evalP P) (faceMap 0 5) 0 =
        rename (faceMap 0) (pderiv 7 P * pderiv 5 (evalVarZero 7 P) - evalVarZero 7 P * pderiv 5 (pderiv 7 P)) := by
      unfold lowerW
      rw [lowerA_eq_rename hMA 0, lowerB_eq_rename hMA 0,
        ← rename_pderiv_of_injective (faceMap_injective 0),
        ← rename_pderiv_of_injective (faceMap_injective 0), map_sub, map_mul, map_mul]
    rw [hW', h0, map_zero, toRat_zero, neg_zero, zero_div] at hpd
    exact hpd rfl
  -- Also `up3A` (evaluated at `![z 3, z 6, z 8, z 10, b, y134, y234, 0]`) is NONZERO on a nonempty open set
  -- of `z` with `z 2 = z 1`, because `(z 3, z 6, z 8, z 10, y134, y234)` is dominant onto `K⁶` for any fixed
  -- generic `(z 0, z 1, z 4, z 5)`! Wait: what if `pderiv 7 P` vanishes identically at `X 4 = b`?!
  -- Check: `pderiv 7 P` is linear in `X 4`: if `(X 4 - b) | pderiv 7 P` for a generic `b = -F_B/F_A`,
  -- then `b` is a CONSTANT root of `pderiv 7 P` in `X 4`!
  -- Wait: in Case J, `pderiv 7 P` has `(X 1 - X 3)(X 4 - X 5) F_3(X 0, X 2, X 6) - (X 2 - X 3)(X 4 - X 6) F_3(X 0, X 1, X 5)`!
  -- Plug `X 4 = b` into `pderiv 7 P`: coeff of `X 5` at `X 2 = X 3` is `-(X 1 - X 3) F_3(X 0, X 2, X 6)` — NONZERO for EVERY `b`!!
  have hup3A_poly_ne : ∀ b : K,
      aeval (![X 0, X 1, X 2, X 3, C b, X 5, X 6, 0] : Fin 8 → MvPolynomial (Fin 8) K) (pderiv 7 P) ≠ 0 := by
    intro b h0
    -- Compute `pderiv 7 P` directly from `hP`!
    have hA_eq : pderiv 7 P =
        (X 1 - X 3) * (X 4 - X 5) * aeval ![X 0, X 2, X 6, 0] (pderiv 3 F) -
        (X 2 - X 3) * (X 4 - X 6) * aeval ![X 0, X 1, X 5, 0] (pderiv 3 F) := by
      have hF3 := eq_pderiv_mul_X_add_of_deg_le_one (hF_MA 3)
      have hnot3A : (3 : Fin 4) ∉ (pderiv 3 F).vars := notMem_vars_pderiv_of_deg_le_one (hF_MA 3)
      have hnot3B : (3 : Fin 4) ∉ (evalVarZero 3 F).vars := notMem_vars_evalVarZero 3 F
      have haev7 : ∀ (u0 u1 u2 : Fin 8), u0 ≠ 7 → u1 ≠ 7 → u2 ≠ 7 →
          aeval (![X u0, X u1, X u2, X 7] : Fin 4 → MvPolynomial (Fin 8) K) F =
            aeval (![X u0, X u1, X u2, 0] : Fin 4 → MvPolynomial (Fin 8) K) (pderiv 3 F) * X 7 +
            aeval (![X u0, X u1, X u2, 0] : Fin 4 → MvPolynomial (Fin 8) K) (evalVarZero 3 F) ∧
          (7 : Fin 8) ∉ (aeval (![X u0, X u1, X u2, 0] : Fin 4 → MvPolynomial (Fin 8) K) (pderiv 3 F)).vars ∧
          (7 : Fin 8) ∉ (aeval (![X u0, X u1, X u2, 0] : Fin 4 → MvPolynomial (Fin 8) K) (evalVarZero 3 F)).vars := by
        intro u0 u1 u2 hu0 hu1 hu2
        have hnot7 : ∀ (Q : MvPolynomial (Fin 4) K),
            (7 : Fin 8) ∉ (aeval (![X u0, X u1, X u2, 0] : Fin 4 → MvPolynomial (Fin 8) K) Q).vars := by
          intro Q h7
          have hmem : aeval (![X u0, X u1, X u2, 0] : Fin 4 → MvPolynomial (Fin 8) K) Q ∈
              supported K (↑({u0, u1, u2} : Finset (Fin 8)) : Set (Fin 8)) := by
            have hQm : Q ∈ supported K (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)) :=
              mem_supported.mpr (by simp)
            rw [supported_eq_adjoin_X] at hQm
            refine Algebra.adjoin_induction
              (p := fun q _ ↦ aeval (![X u0, X u1, X u2, 0] : Fin 4 → MvPolynomial (Fin 8) K) q ∈
                supported K (↑({u0, u1, u2} : Finset (Fin 8)) : Set (Fin 8)))
              ?_ ?_ ?_ ?_ hQm
            · rintro _ ⟨j, _, rfl⟩
              rw [aeval_X]; fin_cases j <;> simp [mem_supported]
            · intro r; rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
            · intro p q _ _ hp hq; rw [map_add]; exact Subalgebra.add_mem _ hp hq
            · intro p q _ _ hp hq; rw [map_mul]; exact Subalgebra.mul_mem _ hp hq
          have := Finset.mem_coe.mp (mem_supported.mp hmem h7)
          simp [hu0.symm, hu1.symm, hu2.symm] at this
        refine ⟨?_, hnot7 _, hnot7 _⟩
        conv_lhs => rw [hF3, map_add, map_mul, aeval_X]
        rw [aeval_congr_vars (f := ![X u0, X u1, X u2, X 7]) (g := ![X u0, X u1, X u2, 0])
          (fun j hj ↦ by fin_cases j <;> first | exact absurd hj hnot3A | rfl),
          aeval_congr_vars (f := ![X u0, X u1, X u2, X 7]) (g := ![X u0, X u1, X u2, 0])
          (fun j hj ↦ by fin_cases j <;> first | exact absurd hj hnot3B | rfl)]
        rfl
      obtain ⟨hF6, h7a6, h7b6⟩ := haev7 0 2 6 (by decide) (by decide) (by decide)
      obtain ⟨hF5, h7a5, h7b5⟩ := haev7 0 1 5 (by decide) (by decide) (by decide)
      rw [hP, hF6, hF5]
      have hp0 : ∀ Q : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ Q.vars → pderiv 7 Q = 0 :=
        fun Q hQ ↦ pderiv_eq_zero_of_notMem_vars hQ
      have h13 : pderiv 7 (X 1 - X 3 : MvPolynomial (Fin 8) K) = 0 := by simp [pderiv_X]
      have h45 : pderiv 7 (X 4 - X 5 : MvPolynomial (Fin 8) K) = 0 := by simp [pderiv_X]
      have h23 : pderiv 7 (X 2 - X 3 : MvPolynomial (Fin 8) K) = 0 := by simp [pderiv_X]
      have h46 : pderiv 7 (X 4 - X 6 : MvPolynomial (Fin 8) K) = 0 := by simp [pderiv_X]
      simp only [map_sub, map_add, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_eq_same,
        h13, h45, h23, h46, hp0 _ h7a6, hp0 _ h7b6, hp0 _ h7a5, hp0 _ h7b5]
      ring
    -- Evaluate `h0` at `X 2 = X 3` and `X 5 = b + 1` (with `X 0, X 1, X 2, X 6` free)!
    obtain ⟨v, hv⟩ := exists_eval_ne_zero_iff.mpr hFA_poly_ne
    -- Pick `x : Fin 8 → K` with `x 0 = v 0, x 2 = v 1, x 3 = v 1, x 6 = v 2, x 1 = v 1 + 1, x 5 = b + 1`!
    let x : Fin 8 → K := ![v 0, v 1 + 1, v 1, v 1, b, b + 1, v 2, 0]
    have hx0 := congrArg (MvPolynomial.eval x) h0
    rw [hA_eq, eval_aeval_eq, map_zero, map_sub, map_mul, map_mul, map_sub, map_sub,
      map_mul, map_mul, map_sub, map_sub, eval_aeval_eq, eval_aeval_eq] at hx0
    have hevx : (fun t : Fin 8 ↦ MvPolynomial.eval x
        ((![X 0, X 1, X 2, X 3, C b, X 5, X 6, 0] : Fin 8 → MvPolynomial (Fin 8) K) t)) = x := by
      funext s; fin_cases s <;> simp [x]
    rw [hevx] at hx0
    have hvec1 : (fun s : Fin 4 ↦ MvPolynomial.eval x
        ((![X 0, X 2, X 6, 0] : Fin 4 → MvPolynomial (Fin 8) K) s)) =
        (fun s : Fin 4 ↦ MvPolynomial.eval v ((![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 4) K) s)) := by
      funext s; fin_cases s <;> simp [x]
    simp only [eval_X] at hx0
    rw [hvec1] at hx0
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      sub_self, zero_mul, sub_zero, add_sub_cancel_left] at hx0
    have hv' : MvPolynomial.eval (fun s : Fin 4 ↦ MvPolynomial.eval v
        ((![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 4) K) s)) (pderiv 3 F) ≠ 0 := by
      rwa [eval_aeval_eq] at hv
    apply hv'
    linear_combination -hx0
  -- Now finish BOTH Subcase A (`pderiv 3 Res = 0`) and Subcase B (`pderiv 3 Res ≠ 0`)!
  -- Actually, notice: for ANY `x : Fin 11 → K` with `x 2 = x 1` and all side conditions nonzero,
  -- `hup1_vanish` gives `eval ![x 1, x 5, b, T_up3] F = 0`, hence by `hF_A_ev`:
  -- **`eval ![x 0, x 1, x 5, T_up3] Res = 0`**!!
  -- In Subcase A (`pderiv 3 Res = 0`): `eval ![x 0, x 1, x 5, T_up3] Res = eval ![x 0, x 1, x 5, 0] Res`!
  --   So picking ANY point where `Res(x0, a, w, 0) ≠ 0` AND all side conditions hold gives an INSTANT contradiction!
  -- In Subcase B (`pderiv 3 Res ≠ 0`): `T_up3` is UNIQUELY FORCED to equal
  --   `T0(x0, a, w) := -evalVarZero 3 Res / pderiv 3 Res`!
  --   Then `P(z 3, z 6, z 8, z 10, b, y134, y234, T0) = 0` holds for ALL `(z 3, z 6, z 8, z 10, z 7, z 9)`
  --   on a Zariski-open set, hence `P(X₀, X₁, X₂, X₃, b, X₅, X₆, T0) = 0` identically!
  --   And setting `X₁ = X₃` in Case J gives `F(X₀, X₃, X₅, T0) = 0` identically!
  --   Hence `(X 3 - C T0) | F`, hence `(X 7 - C T0) | P`, contradicting `Irreducible P` + `hvars`!!
  -- Let's construct ONE clean helper that produces a valid `z` (and for any polynomial `G(X0..X7)` with
  -- `G(X0, X1, X2, X3, b, X5, X6, T0) ≠ 0`, finds `z` where `G(z3, z6, z8, z10, b, y134, y234, T0) ≠ 0`)!
  have hex_z : ∀ (x0 a w T0 : K) (G : MvPolynomial (Fin 8) K),
      MvPolynomial.eval ![x0, a, w, 0] (pderiv 3 F) ≠ 0 →
      (∃ x4 : K,
        a ≠ x4 ∧
        let b := -MvPolynomial.eval ![x0, a, w, 0] (evalVarZero 3 F) /
                 MvPolynomial.eval ![x0, a, w, 0] (pderiv 3 F)
        let D5p : MvPolynomial (Fin 8) K :=
          aeval ![C x0, C a, X 0, C x4, X 1, 0, X 3, 0]
            (pderiv 7 P * pderiv 5 (evalVarZero 7 P) - evalVarZero 7 P * pderiv 5 (pderiv 7 P))
        D5p ≠ 0 ∧
        aeval (![X 0, X 1, X 2, X 3, C b, X 5, X 6, C T0] : Fin 8 → MvPolynomial (Fin 8) K) G ≠ 0) →
      ∃ z : Fin 11 → K,
        z 0 = x0 ∧ z 1 = a ∧ z 2 = a ∧ z 5 = w ∧
        z 1 ≠ z 3 ∧ z 1 ≠ z 4 ∧ z 6 ≠ z 8 ∧ z 7 ≠ z 9 ∧ z 6 ≠ z 7 ∧
        MvPolynomial.eval z (lowerA (evalP P) 2) ≠ 0 ∧
        MvPolynomial.eval z (lowerA (evalP P) 3) ≠ 0 ∧
        (let b := -MvPolynomial.eval ![x0, a, w, 0] (evalVarZero 3 F) /
                  MvPolynomial.eval ![x0, a, w, 0] (pderiv 3 F)
         let y134 := -MvPolynomial.eval z (lowerB (evalP P) 2) / MvPolynomial.eval z (lowerA (evalP P) 2)
         let y234 := -MvPolynomial.eval z (lowerB (evalP P) 3) / MvPolynomial.eval z (lowerA (evalP P) 3)
         b ≠ y134 ∧
         MvPolynomial.eval ![z 3, z 6, z 8, z 10, b, y134, y234, 0] (pderiv 7 P) ≠ 0 ∧
         MvPolynomial.eval ![z 3, z 6, z 8, z 10, b, y134, y234, T0] G ≠ 0) := by
    intro x0 a w T0 G hFA hex
    obtain ⟨x4, hax4, hex⟩ := hex
    dsimp only at hex
    obtain ⟨hD5p, hGp⟩ := hex
    set b := -MvPolynomial.eval ![x0, a, w, 0] (evalVarZero 3 F) /
              MvPolynomial.eval ![x0, a, w, 0] (pderiv 3 F)
    let U3A_poly : MvPolynomial (Fin 8) K := aeval ![X 0, X 1, X 2, X 3, C b, X 5, X 6, 0] (pderiv 7 P)
    let G_poly : MvPolynomial (Fin 8) K := aeval ![X 0, X 1, X 2, X 3, C b, X 5, X 6, C T0] G
    have hProd_ne : U3A_poly * G_poly ≠ 0 := mul_ne_zero (hup3A_poly_ne b) hGp
    let D5_8 : MvPolynomial (Fin 8) K :=
      pderiv 7 P * pderiv 5 (evalVarZero 7 P) - evalVarZero 7 P * pderiv 5 (pderiv 7 P)
    have hA7_deg5 : (pderiv 7 P).degreeOf 5 ≤ 1 := (degreeOf_pderiv_le_self 7 5 P).trans (hMA 5)
    have hB7_deg5 : (evalVarZero 7 P).degreeOf 5 ≤ 1 := by
      rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
      rw [mem_support_iff, coeff_evalVarZero] at hm
      split_ifs at hm with h70
      · exact (degreeOf_eq_sup 5 P ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n 5)
          (mem_support_iff.mpr hm)).trans (hMA 5)
      · exact absurd rfl hm
    have hD5_eq : D5_8 =
        evalVarZero 5 (pderiv 7 P) * pderiv 5 (evalVarZero 7 P) -
        evalVarZero 5 (evalVarZero 7 P) * pderiv 5 (pderiv 7 P) := by
      have hA5 := eq_pderiv_mul_X_add_of_deg_le_one hA7_deg5
      have hB5 := eq_pderiv_mul_X_add_of_deg_le_one hB7_deg5
      calc D5_8 = (pderiv 5 (pderiv 7 P) * X 5 + evalVarZero 5 (pderiv 7 P)) * pderiv 5 (evalVarZero 7 P) -
                  (pderiv 5 (evalVarZero 7 P) * X 5 + evalVarZero 5 (evalVarZero 7 P)) * pderiv 5 (pderiv 7 P) := by
            dsimp only [D5_8]; rw [← hA5, ← hB5]
        _ = _ := by ring
    let D5_134 : MvPolynomial (Fin 8) K := aeval ![C x0, C a, X 0, C x4, X 1, 0, X 3, 0] D5_8
    let D5_234 : MvPolynomial (Fin 8) K := aeval ![C x0, C a, X 0, C x4, X 2, 0, X 3, 0] D5_8
    have hD5_234_ne : D5_234 ≠ 0 := by
      have hren : D5_234 = rename (Equiv.swap (1 : Fin 8) 2) D5_134 := by
        rw [MvPolynomial.funext_iff]; intro v
        simp only [D5_234, D5_134, eval_rename, eval_aeval_eq]
        congr 2; funext s; fin_cases s <;> simp [Equiv.swap_apply_def]
      rw [hren]
      intro h0
      exact hD5p (rename_injective _ (Equiv.swap (1 : Fin 8) 2).injective (by rw [h0, map_zero]))
    have hq_prod_ne :
        (X 0 - C a) * (X 1 - X 2) * D5_134 * D5_234 * (U3A_poly * G_poly) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) hD5p) hD5_234_ne) hProd_ne
      · intro h0
        have := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ a + 1)) h0
        simp at this
      · intro h0
        have := congrArg (MvPolynomial.eval ![0, 1, 0, 0, 0, 0, 0, 0]) h0
        simp at this
    obtain ⟨q, hq⟩ := exists_eval_ne_zero_iff.mpr hq_prod_ne
    simp only [map_mul, map_sub, eval_X, eval_C] at hq
    have hq0a : q 0 ≠ a := sub_ne_zero.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hq))))
    have hq12 : q 1 ≠ q 2 := sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hq))))
    have hD1_ne : MvPolynomial.eval q D5_134 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hq))
    have hD2_ne : MvPolynomial.eval q D5_234 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hq)
    have hUG_q : MvPolynomial.eval q (U3A_poly * G_poly) ≠ 0 := by
      rw [map_mul]; exact right_ne_zero_of_mul hq
    -- Now fix `(z 3, z 6, z 8, z 10) = (q 0, q 1, q 2, q 3)` and solve for `(z 7, z 9)` via `(v5, v6)`!
    let base1 : Fin 8 → K := ![x0, a, q 0, x4, q 1, 0, q 3, 0]
    let base2 : Fin 8 → K := ![x0, a, q 0, x4, q 2, 0, q 3, 0]
    set A1_1 := MvPolynomial.eval base1 (pderiv 5 (pderiv 7 P))
    set A0_1 := MvPolynomial.eval base1 (evalVarZero 5 (pderiv 7 P))
    set B1_1 := MvPolynomial.eval base1 (pderiv 5 (evalVarZero 7 P))
    set B0_1 := MvPolynomial.eval base1 (evalVarZero 5 (evalVarZero 7 P))
    set A1_2 := MvPolynomial.eval base2 (pderiv 5 (pderiv 7 P))
    set A0_2 := MvPolynomial.eval base2 (evalVarZero 5 (pderiv 7 P))
    set B1_2 := MvPolynomial.eval base2 (pderiv 5 (evalVarZero 7 P))
    set B0_2 := MvPolynomial.eval base2 (evalVarZero 5 (evalVarZero 7 P))
    have hdet1 : A0_1 * B1_1 - B0_1 * A1_1 ≠ 0 := by
      have h : MvPolynomial.eval q D5_134 = A0_1 * B1_1 - B0_1 * A1_1 := by
        simp only [D5_134, hD5_eq, eval_aeval_eq, map_sub, map_mul]
        have hv : (fun s : Fin 8 ↦ MvPolynomial.eval q
            ((![C x0, C a, X 0, C x4, X 1, 0, X 3, 0] : Fin 8 → MvPolynomial (Fin 8) K) s)) = base1 := by
          funext s; fin_cases s <;> simp [base1]
        rw [hv]
      rwa [← h]
    have hdet2 : A0_2 * B1_2 - B0_2 * A1_2 ≠ 0 := by
      have h : MvPolynomial.eval q D5_234 = A0_2 * B1_2 - B0_2 * A1_2 := by
        simp only [D5_234, hD5_eq, eval_aeval_eq, map_sub, map_mul]
        have hv : (fun s : Fin 8 ↦ MvPolynomial.eval q
            ((![C x0, C a, X 0, C x4, X 2, 0, X 3, 0] : Fin 8 → MvPolynomial (Fin 8) K) s)) = base2 := by
          funext s; fin_cases s <;> simp [base2]
        rw [hv]
      rwa [← h]
    -- Define the 6 nonzero polynomials in `MvPolynomial (Fin 2) K` for `(v5, v6)`:
    let L1 : MvPolynomial (Fin 2) K := C A1_1 * X 0 + C B1_1
    let M1 : MvPolynomial (Fin 2) K := -(C A0_1 * X 0 + C B0_1)
    let L2 : MvPolynomial (Fin 2) K := C A1_2 * X 1 + C B1_2
    let M2 : MvPolynomial (Fin 2) K := -(C A0_2 * X 1 + C B0_2)
    let Q2 : MvPolynomial (Fin 2) K :=
      aeval ![C (q 0), C (q 1), C (q 2), C (q 3), C b, X 0, X 1, 0] (U3A_poly * G_poly)
    have hL1_ne : L1 ≠ 0 := by
      intro h0
      have e0 := congrArg (MvPolynomial.eval ![0, 0]) h0
      have e1 := congrArg (MvPolynomial.eval ![1, 0]) h0
      simp only [L1, map_add, map_mul, eval_C, eval_X, map_zero, Matrix.cons_val_zero, mul_zero,
        zero_add, mul_one] at e0 e1
      rw [e0, add_zero] at e1
      apply hdet1; rw [e0, e1]; ring
    have hL2_ne : L2 ≠ 0 := by
      intro h0
      have e0 := congrArg (MvPolynomial.eval ![0, 0]) h0
      have e1 := congrArg (MvPolynomial.eval ![0, 1]) h0
      simp only [L2, map_add, map_mul, eval_C, eval_X, map_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_zero, Matrix.cons_val_fin_one] at e0 e1
      have hB : B1_2 = 0 := by linear_combination e0
      have hA : A1_2 = 0 := by linear_combination e1 - e0
      apply hdet2; rw [hA, hB]; ring
    have hM1q1_ne : M1 - C (q 1) * L1 ≠ 0 := by
      intro h0
      have e0 := congrArg (MvPolynomial.eval ![0, 0]) h0
      have e1 := congrArg (MvPolynomial.eval ![1, 0]) h0
      simp only [M1, L1, map_sub, map_neg, map_add, map_mul, eval_C, eval_X, map_zero,
        Matrix.cons_val_zero, mul_zero, zero_add, mul_one] at e0 e1
      have hB0 : B0_1 = -q 1 * B1_1 := by linear_combination -e0
      have hA0 : A0_1 = -q 1 * A1_1 := by linear_combination -e1 + e0
      apply hdet1; rw [hA0, hB0]; ring
    have hM12_ne : M1 * L2 - M2 * L1 ≠ 0 := by
      intro h0
      obtain ⟨w2, hw2⟩ := exists_eval_ne_zero_iff.mpr hL2_ne
      set c := MvPolynomial.eval w2 M2 / MvPolynomial.eval w2 L2
      have hlin : ∀ u : K, MvPolynomial.eval ![u, w2 1] M1 = c * MvPolynomial.eval ![u, w2 1] L1 := by
        intro u
        have hu := congrArg (MvPolynomial.eval ![u, w2 1]) h0
        simp only [map_sub, map_mul, map_zero] at hu
        have hL2eq : MvPolynomial.eval ![u, w2 1] L2 = MvPolynomial.eval w2 L2 := by
          simp [L2]
        have hM2eq : MvPolynomial.eval ![u, w2 1] M2 = MvPolynomial.eval w2 M2 := by
          simp [M2]
        rw [hL2eq, hM2eq] at hu
        have hL2w : MvPolynomial.eval w2 L2 ≠ 0 := hw2
        simp only [c]; field_simp; linear_combination hu
      have e0 := hlin 0
      have e1 := hlin 1
      simp only [M1, L1, map_neg, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero,
        mul_zero, zero_add, mul_one] at e0 e1
      have hB0 : B0_1 = -c * B1_1 := by linear_combination -e0
      have hA0 : A0_1 = -c * A1_1 := by linear_combination -e1 + e0
      apply hdet1; rw [hA0, hB0]; ring
    have hQ2_ne : Q2 ≠ 0 := by
      intro h0
      have hv := congrArg (MvPolynomial.eval ![q 5, q 6]) h0
      rw [map_zero] at hv
      have hQ2ev : MvPolynomial.eval ![q 5, q 6] Q2 = MvPolynomial.eval q (U3A_poly * G_poly) := by
        simp only [Q2, U3A_poly, G_poly, map_mul, eval_aeval_eq]
        congr 1
        · refine congrArg (fun f ↦ MvPolynomial.eval f _) (funext fun s ↦ ?_); fin_cases s <;> simp
        · refine congrArg (fun f ↦ MvPolynomial.eval f _) (funext fun s ↦ ?_); fin_cases s <;> simp
      rw [hQ2ev] at hv
      exact hUG_q hv
    have hv_prod_ne : (X 0 - C b) * L1 * L2 * (M1 - C (q 1) * L1) * (M1 * L2 - M2 * L1) * Q2 ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ hL1_ne) hL2_ne) hM1q1_ne) hM12_ne) hQ2_ne
      intro h0
      have := congrArg (MvPolynomial.eval ![b + 1, 0]) h0
      simp at this
    obtain ⟨v, hv⟩ := exists_eval_ne_zero_iff.mpr hv_prod_ne
    simp only [map_mul, map_sub, eval_X, eval_C] at hv
    have hv0b : v 0 ≠ b := sub_ne_zero.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv)))))
    have hL1v : MvPolynomial.eval v L1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv))))
    have hL2v : MvPolynomial.eval v L2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv)))
    have hM1q1v : MvPolynomial.eval v M1 - q 1 * MvPolynomial.eval v L1 ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv))
    have hM12v : MvPolynomial.eval v M1 * MvPolynomial.eval v L2 - MvPolynomial.eval v M2 * MvPolynomial.eval v L1 ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul hv)
    have hQ2v : MvPolynomial.eval v Q2 ≠ 0 := right_ne_zero_of_mul hv
    set t1 := MvPolynomial.eval v M1 / MvPolynomial.eval v L1
    set t2 := MvPolynomial.eval v M2 / MvPolynomial.eval v L2
    let z : Fin 11 → K := ![x0, a, a, q 0, x4, w, q 1, t1, q 2, t2, q 3]
    have hQ_eval : ∀ (R : MvPolynomial (Fin 8) K) (hR5 : R.degreeOf 5 ≤ 1) (base : Fin 8 → K) (t : K),
        MvPolynomial.eval (update base 5 t) R =
          MvPolynomial.eval base (pderiv 5 R) * t + MvPolynomial.eval base (evalVarZero 5 R) := by
      intro R hR5 base t
      conv_lhs => rw [eq_pderiv_mul_X_add_of_deg_le_one hR5]
      rw [map_add, map_mul, eval_X, update_self]
      rw [eval_congr_vars (f := update base 5 t) (g := base) (fun s hs ↦
            update_of_ne (fun h ↦ by subst h; exact notMem_vars_pderiv_of_deg_le_one hR5 hs) _ _),
          eval_congr_vars (f := update base 5 t) (g := base) (fun s hs ↦
            update_of_ne (fun h ↦ by subst h; exact notMem_vars_evalVarZero 5 R hs) _ _)]
    have hA2z : MvPolynomial.eval z (lowerA (evalP P) 2) = A1_1 * t1 + A0_1 := by
      rw [lowerA_eq_rename hMA 2, eval_rename]
      have hvec' : MvPolynomial.eval (z ∘ faceMap 2) (pderiv 7 P) =
          MvPolynomial.eval (update base1 5 t1) (pderiv 7 P) := by
        refine eval_congr_vars fun s hs ↦ ?_
        have hs7 : s ≠ 7 := fun h ↦ notMem_vars_pderiv_of_deg_le_one (hMA 7) (h ▸ hs)
        fin_cases s <;> first | exact absurd rfl hs7 | simp [z, base1, faceMap]
      rw [hvec', hQ_eval _ hA7_deg5]
    have hB2z : MvPolynomial.eval z (lowerB (evalP P) 2) = B1_1 * t1 + B0_1 := by
      rw [lowerB_eq_rename hMA 2, eval_rename]
      have hvec' : MvPolynomial.eval (z ∘ faceMap 2) (evalVarZero 7 P) =
          MvPolynomial.eval (update base1 5 t1) (evalVarZero 7 P) := by
        refine eval_congr_vars fun s hs ↦ ?_
        have hs7 : s ≠ 7 := fun h ↦ notMem_vars_evalVarZero 7 P (h ▸ hs)
        fin_cases s <;> first | exact absurd rfl hs7 | simp [z, base1, faceMap]
      rw [hvec', hQ_eval _ hB7_deg5]
    have hA3z : MvPolynomial.eval z (lowerA (evalP P) 3) = A1_2 * t2 + A0_2 := by
      rw [lowerA_eq_rename hMA 3, eval_rename]
      have hvec' : MvPolynomial.eval (z ∘ faceMap 3) (pderiv 7 P) =
          MvPolynomial.eval (update base2 5 t2) (pderiv 7 P) := by
        refine eval_congr_vars fun s hs ↦ ?_
        have hs7 : s ≠ 7 := fun h ↦ notMem_vars_pderiv_of_deg_le_one (hMA 7) (h ▸ hs)
        fin_cases s <;> first | exact absurd rfl hs7 | simp [z, base2, faceMap]
      rw [hvec', hQ_eval _ hA7_deg5]
    have hB3z : MvPolynomial.eval z (lowerB (evalP P) 3) = B1_2 * t2 + B0_2 := by
      rw [lowerB_eq_rename hMA 3, eval_rename]
      have hvec' : MvPolynomial.eval (z ∘ faceMap 3) (evalVarZero 7 P) =
          MvPolynomial.eval (update base2 5 t2) (evalVarZero 7 P) := by
        refine eval_congr_vars fun s hs ↦ ?_
        have hs7 : s ≠ 7 := fun h ↦ notMem_vars_evalVarZero 7 P (h ▸ hs)
        fin_cases s <;> first | exact absurd rfl hs7 | simp [z, base2, faceMap]
      rw [hvec', hQ_eval _ hB7_deg5]
    have hL1ev : MvPolynomial.eval v L1 = A1_1 * v 0 + B1_1 := by simp [L1]
    have hM1ev : MvPolynomial.eval v M1 = -(A0_1 * v 0 + B0_1) := by simp [M1]
    have hL2ev : MvPolynomial.eval v L2 = A1_2 * v 1 + B1_2 := by simp [L2]
    have hM2ev : MvPolynomial.eval v M2 = -(A0_2 * v 1 + B0_2) := by simp [M2]
    have hA2_val : MvPolynomial.eval z (lowerA (evalP P) 2) = (A0_1 * B1_1 - B0_1 * A1_1) / MvPolynomial.eval v L1 := by
      rw [hA2z]; simp only [t1]; rw [hL1ev] at hL1v; rw [hM1ev, hL1ev]; field_simp; ring
    have hA2_ne : MvPolynomial.eval z (lowerA (evalP P) 2) ≠ 0 := by
      rw [hA2_val]; exact div_ne_zero hdet1 hL1v
    have hA3_val : MvPolynomial.eval z (lowerA (evalP P) 3) = (A0_2 * B1_2 - B0_2 * A1_2) / MvPolynomial.eval v L2 := by
      rw [hA3z]; simp only [t2]; rw [hL2ev] at hL2v; rw [hM2ev, hL2ev]; field_simp; ring
    have hA3_ne : MvPolynomial.eval z (lowerA (evalP P) 3) ≠ 0 := by
      rw [hA3_val]; exact div_ne_zero hdet2 hL2v
    have hy134_eq : -MvPolynomial.eval z (lowerB (evalP P) 2) / MvPolynomial.eval z (lowerA (evalP P) 2) = v 0 := by
      rw [hA2_val, hB2z, div_eq_iff (div_ne_zero hdet1 hL1v)]; simp only [t1]; rw [hL1ev] at hL1v ⊢; rw [hM1ev]
      linear_combination B0_1 * mul_inv_cancel₀ hL1v
    have hy234_eq : -MvPolynomial.eval z (lowerB (evalP P) 3) / MvPolynomial.eval z (lowerA (evalP P) 3) = v 1 := by
      rw [hA3_val, hB3z, div_eq_iff (div_ne_zero hdet2 hL2v)]; simp only [t2]; rw [hL2ev] at hL2v ⊢; rw [hM2ev]
      linear_combination B0_2 * mul_inv_cancel₀ hL2v
    have hQ2_ev : MvPolynomial.eval v Q2 =
        MvPolynomial.eval ![q 0, q 1, q 2, q 3, b, v 0, v 1, 0] (pderiv 7 P) *
        MvPolynomial.eval ![q 0, q 1, q 2, q 3, b, v 0, v 1, T0] G := by
      simp only [Q2, U3A_poly, G_poly, map_mul, eval_aeval_eq]
      congr 1
      · refine congrArg (fun f ↦ MvPolynomial.eval f _) (funext fun s ↦ ?_); fin_cases s <;> simp
      · refine congrArg (fun f ↦ MvPolynomial.eval f _) (funext fun s ↦ ?_); fin_cases s <;> simp
    rw [hQ2_ev] at hQ2v
    refine ⟨z, rfl, rfl, rfl, rfl, hq0a.symm, hax4, hq12, ?_, ?_, hA2_ne, hA3_ne, ?_, ?_, ?_⟩
    · -- `t1 ≠ t2`
      change t1 ≠ t2
      intro h; apply hM12v
      have h' : MvPolynomial.eval v M1 / MvPolynomial.eval v L1 = MvPolynomial.eval v M2 / MvPolynomial.eval v L2 := h
      rw [div_eq_div_iff hL1v hL2v] at h'
      exact sub_eq_zero.mpr h'
    · -- `q 1 ≠ t1`
      change q 1 ≠ t1
      intro h; apply hM1q1v
      have h' : q 1 = MvPolynomial.eval v M1 / MvPolynomial.eval v L1 := h
      rw [eq_div_iff hL1v] at h'
      linear_combination -h'
    · -- `b ≠ y134`
      rw [hy134_eq]; exact hv0b.symm
    · -- `eval up3 (pderiv 7 P) ≠ 0`
      rw [hy134_eq, hy234_eq]
      exact left_ne_zero_of_mul hQ2v
    · -- `eval up3 G ≠ 0`
      rw [hy134_eq, hy234_eq]
      exact right_ne_zero_of_mul hQ2v
  -- Step 5: Split on `pderiv 3 Res = 0` (Subcase A) vs `pderiv 3 Res ≠ 0` (Subcase B)!
  -- Helper: pick `(x0, a, w, x4)` avoiding `F_A`, `a - x4`, `D5_8`, and a target poly `R_tgt` in `(X 0, X 1, X 2)`!
  have hD5_no7 : ∀ s : Fin 8, s = 7 →
      s ∉ (pderiv 7 P * pderiv 5 (evalVarZero 7 P) - evalVarZero 7 P * pderiv 5 (pderiv 7 P)).vars := by
    rintro _ rfl h7
    rcases Finset.mem_union.mp (vars_sub_subset _ h7) with ha | hb
    · rcases Finset.mem_union.mp (vars_mul _ _ ha) with h1 | h2
      · exact notMem_vars_pderiv_of_deg_le_one (hMA 7) h1
      · exact notMem_vars_evalVarZero 7 P (vars_pderiv_subset 5 _ h2)
    · rcases Finset.mem_union.mp (vars_mul _ _ hb) with h1 | h2
      · exact notMem_vars_evalVarZero 7 P h1
      · exact notMem_vars_pderiv_of_deg_le_one (hMA 7) (vars_pderiv_subset 5 _ h2)
  have hD5_no5 : (5 : Fin 8) ∉
      (pderiv 7 P * pderiv 5 (evalVarZero 7 P) - evalVarZero 7 P * pderiv 5 (pderiv 7 P)).vars := by
    have hA7_deg5 : (pderiv 7 P).degreeOf 5 ≤ 1 := (degreeOf_pderiv_le_self 7 5 P).trans (hMA 5)
    have hB7_deg5 : (evalVarZero 7 P).degreeOf 5 ≤ 1 := by
      rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
      rw [mem_support_iff, coeff_evalVarZero] at hm
      split_ifs at hm with h70
      · exact (degreeOf_eq_sup 5 P ▸ Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n 5)
          (mem_support_iff.mpr hm)).trans (hMA 5)
      · exact absurd rfl hm
    have hD5_eq : pderiv 7 P * pderiv 5 (evalVarZero 7 P) - evalVarZero 7 P * pderiv 5 (pderiv 7 P) =
        evalVarZero 5 (pderiv 7 P) * pderiv 5 (evalVarZero 7 P) -
        evalVarZero 5 (evalVarZero 7 P) * pderiv 5 (pderiv 7 P) := by
      have hA5 := eq_pderiv_mul_X_add_of_deg_le_one hA7_deg5
      have hB5 := eq_pderiv_mul_X_add_of_deg_le_one hB7_deg5
      calc pderiv 7 P * pderiv 5 (evalVarZero 7 P) - evalVarZero 7 P * pderiv 5 (pderiv 7 P)
          = (pderiv 5 (pderiv 7 P) * X 5 + evalVarZero 5 (pderiv 7 P)) * pderiv 5 (evalVarZero 7 P) -
            (pderiv 5 (evalVarZero 7 P) * X 5 + evalVarZero 5 (evalVarZero 7 P)) * pderiv 5 (pderiv 7 P) := by
            rw [← hA5, ← hB5]
        _ = _ := by ring
    rw [hD5_eq]
    intro h5
    rcases Finset.mem_union.mp (vars_sub_subset _ h5) with ha | hb
    · rcases Finset.mem_union.mp (vars_mul _ _ ha) with h1 | h2
      · exact notMem_vars_evalVarZero 5 _ h1
      · exact notMem_vars_pderiv_of_deg_le_one hB7_deg5 h2
    · rcases Finset.mem_union.mp (vars_mul _ _ hb) with h1 | h2
      · exact notMem_vars_evalVarZero 5 _ h1
      · exact notMem_vars_pderiv_of_deg_le_one hA7_deg5 h2
  have hpick_base : ∀ (R_tgt : MvPolynomial (Fin 4) K), (3 : Fin 4) ∉ R_tgt.vars → R_tgt ≠ 0 →
      ∃ x0 a w x4 : K,
        MvPolynomial.eval ![x0, a, w, 0] (pderiv 3 F) ≠ 0 ∧
        MvPolynomial.eval ![x0, a, w, 0] R_tgt ≠ 0 ∧
        a ≠ x4 ∧
        aeval (![C x0, C a, X 0, C x4, X 1, 0, X 3, 0] : Fin 8 → MvPolynomial (Fin 8) K)
          (pderiv 7 P * pderiv 5 (evalVarZero 7 P) - evalVarZero 7 P * pderiv 5 (pderiv 7 P)) ≠ 0 := by
    intro R_tgt h3not hRne
    let D5_8 := pderiv 7 P * pderiv 5 (evalVarZero 7 P) - evalVarZero 7 P * pderiv 5 (pderiv 7 P)
    have hFA8_ne : aeval (![X 0, X 1, X 7, 0] : Fin 4 → MvPolynomial (Fin 8) K) (pderiv 3 F) ≠ 0 := by
      intro h0; apply hFA_poly_ne
      obtain ⟨v, hv⟩ := exists_eval_ne_zero_iff.mpr hFA_poly_ne
      have h := congrArg (MvPolynomial.eval ![v 0, v 1, 0, 0, 0, 0, 0, v 2]) h0
      rw [map_zero, eval_aeval_eq] at h
      rw [eval_aeval_eq] at hv
      have hvec : (fun s : Fin 4 ↦ MvPolynomial.eval ![v 0, v 1, 0, 0, 0, 0, 0, v 2]
          ((![X 0, X 1, X 7, 0] : Fin 4 → MvPolynomial (Fin 8) K) s)) =
          (fun s : Fin 4 ↦ MvPolynomial.eval v ((![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 4) K) s)) := by
        funext s; fin_cases s <;> simp
      rw [hvec] at h; exact absurd h hv
    have hRt8_ne : aeval (![X 0, X 1, X 7, 0] : Fin 4 → MvPolynomial (Fin 8) K) R_tgt ≠ 0 := by
      intro h0; apply hRne
      obtain ⟨v, hv⟩ := exists_eval_ne_zero_iff.mpr hRne
      have h := congrArg (MvPolynomial.eval ![v 0, v 1, 0, 0, 0, 0, 0, v 2]) h0
      rw [map_zero, eval_aeval_eq] at h
      have hvec : MvPolynomial.eval (fun s : Fin 4 ↦ MvPolynomial.eval ![v 0, v 1, 0, 0, 0, 0, 0, v 2]
          ((![X 0, X 1, X 7, 0] : Fin 4 → MvPolynomial (Fin 8) K) s)) R_tgt = MvPolynomial.eval v R_tgt :=
        eval_congr_vars fun s hs ↦ by fin_cases s <;> first | exact absurd hs h3not | simp
      rw [hvec] at h; exact absurd h hv
    have h13_ne : (X 1 - X 3 : MvPolynomial (Fin 8) K) ≠ 0 := by
      intro h0; have := congrArg (MvPolynomial.eval ![0, 1, 0, 0, 0, 0, 0, 0]) h0; simp at this
    have hprod_ne : aeval (![X 0, X 1, X 7, 0] : Fin 4 → MvPolynomial (Fin 8) K) (pderiv 3 F) *
        aeval (![X 0, X 1, X 7, 0] : Fin 4 → MvPolynomial (Fin 8) K) R_tgt *
        (X 1 - X 3) * D5_8 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hFA8_ne hRt8_ne) h13_ne) hD5_ne
    obtain ⟨u, hu⟩ := exists_eval_ne_zero_iff.mpr hprod_ne
    simp only [map_mul, map_sub, eval_X, eval_aeval_eq] at hu
    have hFAu : MvPolynomial.eval ![u 0, u 1, u 7, 0] (pderiv 3 F) ≠ 0 := by
      have h := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hu))
      have hv : (fun s : Fin 4 ↦ MvPolynomial.eval u ((![X 0, X 1, X 7, 0] : Fin 4 → MvPolynomial (Fin 8) K) s)) =
          ![u 0, u 1, u 7, 0] := by funext s; fin_cases s <;> simp
      rwa [hv] at h
    have hRtu : MvPolynomial.eval ![u 0, u 1, u 7, 0] R_tgt ≠ 0 := by
      have h := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hu))
      have hv : (fun s : Fin 4 ↦ MvPolynomial.eval u ((![X 0, X 1, X 7, 0] : Fin 4 → MvPolynomial (Fin 8) K) s)) =
          ![u 0, u 1, u 7, 0] := by funext s; fin_cases s <;> simp
      rwa [hv] at h
    have h13u : u 1 ≠ u 3 := sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hu))
    have hD5u : MvPolynomial.eval u D5_8 ≠ 0 := right_ne_zero_of_mul hu
    refine ⟨u 0, u 1, u 7, u 3, hFAu, hRtu, h13u, ?_⟩
    intro h0
    have hev := congrArg (MvPolynomial.eval ![u 2, u 4, 0, u 6, 0, 0, 0, 0]) h0
    rw [map_zero, eval_aeval_eq] at hev
    have hcongr : MvPolynomial.eval (fun s : Fin 8 ↦ MvPolynomial.eval ![u 2, u 4, 0, u 6, 0, 0, 0, 0]
        ((![C (u 0), C (u 1), X 0, C (u 3), X 1, 0, X 3, 0] : Fin 8 → MvPolynomial (Fin 8) K) s)) D5_8 =
        MvPolynomial.eval u D5_8 := by
      refine eval_congr_vars fun s hs ↦ ?_
      fin_cases s <;> first | exact absurd hs hD5_no5 | exact absurd hs (hD5_no7 7 rfl) | simp
    rw [hcongr] at hev; exact hD5u hev
  by_cases hResA : pderiv 3 Res = 0
  · -- **Subcase A (`pderiv 3 Res = 0`)**: `Res = evalVarZero 3 Res` is free of `T` and nonzero!
    have hRes_eq : Res = evalVarZero 3 Res := by
      have h := eq_pderiv_mul_X_add_of_deg_le_one hRes_deg3
      rw [hResA, zero_mul, zero_add] at h; exact h
    have h3not : (3 : Fin 4) ∉ Res.vars := by rw [hRes_eq]; exact notMem_vars_evalVarZero 3 Res
    obtain ⟨x0, a, w, x4, hFAu, hResu, hax4, hD5u⟩ := hpick_base Res h3not hRes_ne
    obtain ⟨z, hz0, hz1, hz2, hz5, h13, h14, h68, h79, h67, hA2, hA3, hby, hup3A, _⟩ :=
      hex_z x0 a w 0 (1 : MvPolynomial (Fin 8) K) hFAu ⟨x4, hax4, hD5u, by simp⟩
    have hF0 := hup1_vanish z (by rw [hz1, hz2]) (by rw [hz0, hz1, hz5]; exact hFAu)
      h13 h14 h68 h79 h67 hA2 hA3 (by simpa [hz0, hz1, hz5] using hby)
      (by simpa [hz0, hz1, hz5] using hup3A)
    simp only [hz0, hz1, hz5] at hF0
    rw [hF_A_ev x0 a w hFAu] at hF0
    have hResT : MvPolynomial.eval ![x0, a, w, _] Res = 0 := (div_eq_zero_iff.mp hF0).resolve_right hFAu
    have hcongr : ∀ t : K, MvPolynomial.eval ![x0, a, w, t] Res = MvPolynomial.eval ![x0, a, w, 0] Res := fun t ↦
      eval_congr_vars fun s hs ↦ by
        fin_cases s
        · rfl
        · rfl
        · rfl
        · exact absurd hs h3not
    rw [hcongr _] at hResT
    exact hResu hResT
  · -- **Subcase B (`pderiv 3 Res ≠ 0`)**: `T` is uniquely forced to `T0(x0, a, w)`, so `P(..., b, ..., T0) ≡ 0`!
    have h3notA : (3 : Fin 4) ∉ (pderiv 3 Res).vars := notMem_vars_pderiv_of_deg_le_one hRes_deg3
    have h3notB : (3 : Fin 4) ∉ (evalVarZero 3 Res).vars := notMem_vars_evalVarZero 3 Res
    obtain ⟨x0, a, w, x4, hFAu, hResAu, hax4, hD5u⟩ := hpick_base (pderiv 3 Res) h3notA hResA
    set b := -MvPolynomial.eval ![x0, a, w, 0] (evalVarZero 3 F) /
              MvPolynomial.eval ![x0, a, w, 0] (pderiv 3 F) with hb_def
    set T0 := -MvPolynomial.eval ![x0, a, w, 0] (evalVarZero 3 Res) /
               MvPolynomial.eval ![x0, a, w, 0] (pderiv 3 Res)
    have hP_bT0 : aeval (![X 0, X 1, X 2, X 3, C b, X 5, X 6, C T0] : Fin 8 → MvPolynomial (Fin 8) K) P = 0 := by
      by_contra hPne
      obtain ⟨z, hz0, hz1, hz2, hz5, h13, h14, h68, h79, h67, hA2, hA3, hby, hup3A, hPval⟩ :=
        hex_z x0 a w T0 P hFAu ⟨x4, hax4, hD5u, by exact hPne⟩
      simp only [← hb_def] at hby hup3A hPval
      have hF0 := hup1_vanish z (by rw [hz1, hz2]) (by rw [hz0, hz1, hz5]; exact hFAu)
        h13 h14 h68 h79 h67 hA2 hA3 (by simpa [hz0, hz1, hz5] using hby)
        (by simpa [hz0, hz1, hz5] using hup3A)
      simp only [hz0, hz1, hz5] at hF0
      set y134 := -MvPolynomial.eval z (lowerB (evalP P) 2) / MvPolynomial.eval z (lowerA (evalP P) 2)
      set y234 := -MvPolynomial.eval z (lowerB (evalP P) 3) / MvPolynomial.eval z (lowerA (evalP P) 3)
      set up3A := MvPolynomial.eval ![z 3, z 6, z 8, z 10, b, y134, y234, 0] (pderiv 7 P)
      set up3B := MvPolynomial.eval ![z 3, z 6, z 8, z 10, b, y134, y234, 0] (evalVarZero 7 P)
      rw [hF_A_ev x0 a w hFAu] at hF0
      have hResT : MvPolynomial.eval ![x0, a, w, -up3B / up3A] Res = 0 :=
        (div_eq_zero_iff.mp hF0).resolve_right hFAu
      -- Linear expansion of `Res` in `X 3` forces `-up3B / up3A = T0`!
      have hRes_lin : MvPolynomial.eval ![x0, a, w, -up3B / up3A] Res =
          MvPolynomial.eval ![x0, a, w, 0] (pderiv 3 Res) * (-up3B / up3A) +
          MvPolynomial.eval ![x0, a, w, 0] (evalVarZero 3 Res) := by
        conv_lhs => rw [eq_pderiv_mul_X_add_of_deg_le_one hRes_deg3]
        rw [map_add, map_mul, eval_X]
        rw [eval_congr_vars (f := ![x0, a, w, -up3B / up3A]) (g := ![x0, a, w, 0])
              (fun s hs ↦ by fin_cases s <;> first | (simp; done) | exact absurd hs h3notA),
            eval_congr_vars (f := ![x0, a, w, -up3B / up3A]) (g := ![x0, a, w, 0])
              (fun s hs ↦ by fin_cases s <;> first | (simp; done) | exact absurd hs h3notB)]
        rfl
      rw [hRes_lin] at hResT
      have hT_eq : -up3B / up3A = T0 := by
        simp only [T0]; rw [eq_div_iff hResAu]; linear_combination hResT
      -- Now evaluate `P` at `![z 3, z 6, z 8, z 10, b, y134, y234, T0]`: it equals `up3A * T0 + up3B = 0`!
      have hP_lin : MvPolynomial.eval ![z 3, z 6, z 8, z 10, b, y134, y234, T0] P = up3A * T0 + up3B := by
        conv_lhs => rw [eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)]
        rw [map_add, map_mul, eval_X]
        rw [eval_congr_vars (f := ![z 3, z 6, z 8, z 10, b, y134, y234, T0])
              (g := ![z 3, z 6, z 8, z 10, b, y134, y234, 0])
              (fun s hs ↦ by fin_cases s <;> first | (simp; done) | exact absurd hs (notMem_vars_pderiv_of_deg_le_one (hMA 7))),
            eval_congr_vars (f := ![z 3, z 6, z 8, z 10, b, y134, y234, T0])
              (g := ![z 3, z 6, z 8, z 10, b, y134, y234, 0])
              (fun s hs ↦ by fin_cases s <;> first | (simp; done) | exact absurd hs (notMem_vars_evalVarZero 7 P))]
        rfl
      apply hPval
      rw [hP_lin, ← hT_eq]
      have hup3A' : up3A ≠ 0 := hup3A
      field_simp; ring
    clear_value T0 b
    -- From `P(X₀, X₁, X₂, X₃, b, X₅, X₆, T0) = 0`, specialize to `![z0, z1, z1 + 1, z1, b, z2, b + 1, T0]`!
    have hF_T0 : ∀ z0 z1 z2 : K, MvPolynomial.eval ![z0, z1, z2, T0] F = 0 := by
      intro z0 z1 z2
      let x : Fin 8 → K := ![z0, z1, z1 + 1, z1, b, z2, b + 1, T0]
      have hx := congrArg (MvPolynomial.eval x) hP_bT0
      rw [map_zero, eval_aeval_eq] at hx
      have hvec : (fun s : Fin 8 ↦ MvPolynomial.eval x
          ((![X 0, X 1, X 2, X 3, C b, X 5, X 6, C T0] : Fin 8 → MvPolynomial (Fin 8) K) s)) = x := by
        funext s; fin_cases s <;> simp [x]
      rw [hvec, hP] at hx
      simp only [map_sub, map_mul, eval_X, eval_aeval_eq] at hx
      have hv2 : (fun s : Fin 4 ↦ MvPolynomial.eval x
          ((![X 0, X 1, X 5, X 7] : Fin 4 → MvPolynomial (Fin 8) K) s)) = ![z0, z1, z2, T0] := by
        funext s; fin_cases s <;> simp [x]
      rw [hv2] at hx
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        sub_self, zero_mul, zero_sub, add_sub_cancel_left] at hx
      linear_combination hx
    -- Hence `F = pderiv 3 F * (X 3 - C T0)`, so `(X 7 - C T0) ∣ P`, contradicting `Irreducible P`!
    have hF_fac : F = pderiv 3 F * (X 3 - C T0) := by
      have hF3 := eq_pderiv_mul_X_add_of_deg_le_one (hF_MA 3)
      have hnot3A : (3 : Fin 4) ∉ (pderiv 3 F).vars := notMem_vars_pderiv_of_deg_le_one (hF_MA 3)
      have hnot3B : (3 : Fin 4) ∉ (evalVarZero 3 F).vars := notMem_vars_evalVarZero 3 F
      have hrem : pderiv 3 F * C T0 + evalVarZero 3 F = 0 := by
        rw [MvPolynomial.funext_iff]; intro v
        rw [map_zero, map_add, map_mul, eval_C]
        have h := hF_T0 (v 0) (v 1) (v 2)
        rw [hF3, map_add, map_mul, eval_X] at h
        rw [eval_congr_vars (f := ![v 0, v 1, v 2, T0]) (g := v)
              (fun s hs ↦ by fin_cases s <;> first | exact absurd hs hnot3A | rfl),
            eval_congr_vars (f := ![v 0, v 1, v 2, T0]) (g := v)
              (fun s hs ↦ by fin_cases s <;> first | exact absurd hs hnot3B | rfl)] at h
        simpa using h
      linear_combination hF3 + hrem
    have hP_fac : P = (X 7 - C T0) *
        ((X 1 - X 3) * (X 4 - X 5) * aeval ![X 0, X 2, X 6, X 7] (pderiv 3 F) -
         (X 2 - X 3) * (X 4 - X 6) * aeval ![X 0, X 1, X 5, X 7] (pderiv 3 F)) := by
      rw [hP]
      conv_lhs => rw [hF_fac]
      simp only [map_mul, map_sub, aeval_X, aeval_C, MvPolynomial.algebraMap_eq, Matrix.cons_val]
      ring
    rcases hirr.isUnit_or_isUnit hP_fac with hU | hV
    · have h7 : (X 7 - C T0 : MvPolynomial (Fin 8) K).degreeOf 7 = 0 := by
        obtain ⟨c, hc⟩ := isUnit_eq_C' hU
        rw [hc, degreeOf_C]
      have h71 : (X 7 - C T0 : MvPolynomial (Fin 8) K).degreeOf 7 = 1 := by
        have hcoeff : (X 7 - C T0 : MvPolynomial (Fin 8) K).coeff (Finsupp.single (7 : Fin 8) 1) = 1 := by
          rw [coeff_sub, coeff_X, coeff_C, if_pos rfl,
            if_neg (Finsupp.single_ne_zero.mpr one_ne_zero).symm, sub_zero]
        have hge : 1 ≤ (X 7 - C T0 : MvPolynomial (Fin 8) K).degreeOf 7 := by
          rw [degreeOf_eq_sup]
          refine le_trans (by simp : (1 : ℕ) ≤ (Finsupp.single (7 : Fin 8) 1 : Fin 8 →₀ ℕ) 7) (Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n 7)
            (mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)))
        have hle : (X 7 - C T0 : MvPolynomial (Fin 8) K).degreeOf 7 ≤ 1 := by
          refine (degreeOf_sub_le 7 _ _).trans (max_le ?_ ?_)
          · simp [degreeOf_X]
          · rw [degreeOf_C]; omega
        omega
      omega
    · obtain ⟨c, hc⟩ := isUnit_eq_C' hV
      rw [hc] at hP_fac
      have h0not : (0 : Fin 8) ∉ P.vars := by
        rw [hP_fac]
        intro h0
        rcases Finset.mem_union.mp (vars_mul _ _ h0) with ha | hb
        · rcases Finset.mem_union.mp (vars_sub_subset _ ha) with h1 | h2
          · simp at h1
          · simp [vars_C] at h2
        · simp [vars_C] at hb
      exact h0not (by rw [hvars]; exact mem_univ 0)

/-! ## §4. Purely Algebraic 4-Case Factorization of `F` ⇒ `ParityRankLE2 P` -/

set_option maxHeartbeats 6400000 in
/-- **Headline Case-J Theorem (Zero Singular, Zero Jet Tower)**:
Every irreducible, full-support, multi-affine, generically agreeing 3-cube rule `P` in the
16-dimensional Case-J subspace of `W₂ = E₈ ⊗ O₈` satisfies `ParityRankLE2 P`! -/
theorem parityRankLE2_of_isW2CaseJ [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hJ : IsW2CaseJ P) :
    ParityRankLE2 P := by
  classical
  obtain ⟨F, hF_MA, hP⟩ := hJ
  have hres := caseJ_resultant_eq_zero hirr hMA hvars hGA hF_MA hP
  -- First, lift `hres` to a polynomial identity in `MvPolynomial (Fin 4) K` (vars `0:x0, 1:a, 2:w, 3:T`):
  have hRes_eq0 :
      aeval (![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 4) K) (pderiv 3 F) *
        aeval (![X 1, X 2, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) (evalVarZero 2 F) =
      aeval (![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 4) K) (evalVarZero 3 F) *
        aeval (![X 1, X 2, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) (pderiv 2 F) := by
    rw [← sub_eq_zero, MvPolynomial.funext_iff]; intro v
    rw [map_zero, map_sub, map_mul, map_mul, eval_aeval_eq, eval_aeval_eq, eval_aeval_eq, eval_aeval_eq]
    have hv1 : (fun s : Fin 4 ↦ MvPolynomial.eval v ((![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 4) K) s)) =
        ![v 0, v 1, v 2, 0] := by funext s; fin_cases s <;> simp
    have hv2 : (fun s : Fin 4 ↦ MvPolynomial.eval v ((![X 1, X 2, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) s)) =
        ![v 1, v 2, 0, v 3] := by funext s; fin_cases s <;> simp
    rw [hv1, hv2]; exact hres (v 0) (v 1) (v 2) (v 3)
  -- `pderiv 3 F ≠ 0` (otherwise `7 ∉ P.vars`) and `F ≠ 0`:
  have hF3_ne : pderiv 3 F ≠ 0 := by
    intro h0
    have hF_eq := eq_pderiv_mul_X_add_of_deg_le_one (hF_MA 3)
    rw [h0, zero_mul, zero_add] at hF_eq
    have h3not : (3 : Fin 4) ∉ F.vars := by rw [hF_eq]; exact notMem_vars_evalVarZero 3 F
    have h7not : (7 : Fin 8) ∉ P.vars := by
      have haev_not : ∀ (f : Fin 4 → MvPolynomial (Fin 8) K),
          (∀ j : Fin 4, j ≠ 3 → (7 : Fin 8) ∉ (f j).vars) → (7 : Fin 8) ∉ (aeval f F).vars := by
        intro f hf h7
        have hmem : aeval f F ∈ supported K (↑(F.vars.biUnion fun j ↦ (f j).vars) : Set (Fin 8)) := by
          have hFm : F ∈ supported K (↑F.vars : Set (Fin 4)) := mem_supported.mpr Subset.rfl
          rw [supported_eq_adjoin_X] at hFm
          refine Algebra.adjoin_induction
            (p := fun q _ ↦ aeval f q ∈ supported K (↑(F.vars.biUnion fun j ↦ (f j).vars) : Set (Fin 8)))
            ?_ ?_ ?_ ?_ hFm
          · rintro _ ⟨j, hj, rfl⟩
            rw [aeval_X, mem_supported]; intro u hu
            exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, hj, hu⟩)
          · intro r; rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
          · intro p q _ _ hp hq; rw [map_add]; exact Subalgebra.add_mem _ hp hq
          · intro p q _ _ hp hq; rw [map_mul]; exact Subalgebra.mul_mem _ hp hq
        obtain ⟨j, hjF, hj7⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp (mem_supported.mp hmem h7))
        exact hf j (fun h ↦ h3not (h ▸ hjF)) hj7
      rw [hP]
      intro h7
      rcases Finset.mem_union.mp (vars_sub_subset _ h7) with h1 | h2
      · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h1a | h1b
        · rcases Finset.mem_union.mp (vars_mul _ _ h1a) with hd1 | hd2
          · rcases Finset.mem_union.mp (vars_sub_subset _ hd1) with h | h <;> simp at h
          · rcases Finset.mem_union.mp (vars_sub_subset _ hd2) with h | h <;> simp at h
        · exact haev_not _ (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | simp) h1b
      · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h2a | h2b
        · rcases Finset.mem_union.mp (vars_mul _ _ h2a) with hd1 | hd2
          · rcases Finset.mem_union.mp (vars_sub_subset _ hd1) with h | h <;> simp at h
          · rcases Finset.mem_union.mp (vars_sub_subset _ hd2) with h | h <;> simp at h
        · exact haev_not _ (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | simp) h2b
    exact h7not (by rw [hvars]; exact mem_univ 7)
  -- Helper: embed `MvPolynomial (Fin 2) K` into `MvPolynomial (Fin 4) K` via `![X 1, X 2]`:
  let emb12 : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 4) K := aeval ![X 1, X 2]
  have hemb12_eq : ∀ Q : MvPolynomial (Fin 2) K, emb12 Q = rename ![1, 2] Q := fun Q ↦ by
    rw [rename_eq_aeval]
    exact aeval_congr_vars fun j _ ↦ by fin_cases j <;> rfl
  have hemb12_inj : Function.Injective emb12 := by
    intro Q1 Q2 h
    rw [hemb12_eq, hemb12_eq] at h
    exact rename_injective _ (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) h
  -- Extract `A1, A0, B1, B0 ∈ MvPolynomial (Fin 2) K` (vars `0:a, 1:w`) from `pderiv 3 F` and `evalVarZero 3 F`:
  let to2_12 : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 2) K := aeval ![0, X 0, X 1, 0]
  let A1 : MvPolynomial (Fin 2) K := to2_12 (pderiv 0 (pderiv 3 F))
  let A0 : MvPolynomial (Fin 2) K := to2_12 (evalVarZero 0 (pderiv 3 F))
  let B1 : MvPolynomial (Fin 2) K := to2_12 (pderiv 0 (evalVarZero 3 F))
  let B0 : MvPolynomial (Fin 2) K := to2_12 (evalVarZero 0 (evalVarZero 3 F))
  have hQ_12 : ∀ Q : MvPolynomial (Fin 4) K, (0 : Fin 4) ∉ Q.vars → (3 : Fin 4) ∉ Q.vars →
      emb12 (to2_12 Q) = Q := by
    intro Q h0 h3
    rw [MvPolynomial.funext_iff]; intro v
    simp only [emb12, to2_12, eval_aeval_eq]
    refine eval_congr_vars fun j hj ↦ ?_
    fin_cases j <;> first | exact absurd hj h0 | exact absurd hj h3 | simp
  have hA3_deg0 : (pderiv 3 F).degreeOf 0 ≤ 1 := (degreeOf_pderiv_le_self 3 0 F).trans (hF_MA 0)
  have hB3_deg0 : (evalVarZero 3 F).degreeOf 0 ≤ 1 := by
    rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
    rw [mem_support_iff, coeff_evalVarZero] at hm
    split_ifs at hm with h30
    · exact (degreeOf_eq_sup 0 F ▸ Finset.le_sup (f := fun n : Fin 4 →₀ ℕ ↦ n 0)
        (mem_support_iff.mpr hm)).trans (hF_MA 0)
    · exact absurd rfl hm
  have hA_decomp : pderiv 3 F = emb12 A1 * X 0 + emb12 A0 := by
    conv_lhs => rw [eq_pderiv_mul_X_add_of_deg_le_one hA3_deg0]
    rw [hQ_12 _ (notMem_vars_pderiv_of_deg_le_one hA3_deg0)
          (fun h ↦ notMem_vars_pderiv_of_deg_le_one (hF_MA 3) (vars_pderiv_subset 0 _ h)),
        hQ_12 _ (notMem_vars_evalVarZero 0 _)
          (fun h ↦ notMem_vars_pderiv_of_deg_le_one (hF_MA 3) (vars_evalVarZero_subset 0 _ h))]
  have hB_decomp : evalVarZero 3 F = emb12 B1 * X 0 + emb12 B0 := by
    conv_lhs => rw [eq_pderiv_mul_X_add_of_deg_le_one hB3_deg0]
    rw [hQ_12 _ (notMem_vars_pderiv_of_deg_le_one hB3_deg0)
          (fun h ↦ notMem_vars_evalVarZero 3 F (vars_pderiv_subset 0 _ h)),
        hQ_12 _ (notMem_vars_evalVarZero 0 _)
          (fun h ↦ notMem_vars_evalVarZero 3 F (vars_evalVarZero_subset 0 _ h))]
  -- Prove `A1 * B0 = A0 * B1` in `MvPolynomial (Fin 2) K`!
  -- First check `C0_shift ≠ 0 ∨ C1_shift ≠ 0` (since `F ≠ 0`):
  let C0s : MvPolynomial (Fin 4) K := aeval (![X 1, X 2, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) (evalVarZero 2 F)
  let C1s : MvPolynomial (Fin 4) K := aeval (![X 1, X 2, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) (pderiv 2 F)
  have hC_nz : C0s ≠ 0 ∨ C1s ≠ 0 := by
    by_contra h
    push Not at h
    have hF0 : F = 0 := by
      have h2eq := eq_pderiv_mul_X_add_of_deg_le_one (hF_MA 2)
      have hc1 : pderiv 2 F = 0 := by
        rw [MvPolynomial.funext_iff]; intro v
        have hv := congrArg (MvPolynomial.eval ![0, v 0, v 1, v 3]) h.2
        rw [map_zero] at hv
        change MvPolynomial.eval ![0, v 0, v 1, v 3] (aeval (![X 1, X 2, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) (pderiv 2 F)) = 0 at hv
        rw [eval_aeval_eq] at hv
        rw [map_zero, ← hv]
        refine eval_congr_vars fun j hj ↦ ?_
        fin_cases j
        · simp
        · simp
        · exact absurd hj (notMem_vars_pderiv_of_deg_le_one (hF_MA 2))
        · simp
      have hc0 : evalVarZero 2 F = 0 := by
        rw [MvPolynomial.funext_iff]; intro v
        have hv := congrArg (MvPolynomial.eval ![0, v 0, v 1, v 3]) h.1
        rw [map_zero] at hv
        change MvPolynomial.eval ![0, v 0, v 1, v 3] (aeval (![X 1, X 2, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) (evalVarZero 2 F)) = 0 at hv
        rw [eval_aeval_eq] at hv
        rw [map_zero, ← hv]
        refine eval_congr_vars fun j hj ↦ ?_
        fin_cases j
        · simp
        · simp
        · exact absurd hj (notMem_vars_evalVarZero 2 F)
        · simp
      rw [h2eq, hc1, hc0]; ring
    rw [hF0, map_zero] at hF3_ne; exact hF3_ne rfl
  -- Note `aeval ![X 0, X 1, X 2, 0] (pderiv 3 F) = pderiv 3 F` and same for `evalVarZero 3 F`!
  have hA_fix : aeval (![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 4) K) (pderiv 3 F) = pderiv 3 F := by
    conv_rhs => rw [← aeval_X_left_apply (R := K) (pderiv 3 F)]
    refine aeval_congr_vars fun j hj ↦ ?_
    fin_cases j
    · simp
    · simp
    · simp
    · exact absurd hj (notMem_vars_pderiv_of_deg_le_one (hF_MA 3))
  have hB_fix : aeval (![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 4) K) (evalVarZero 3 F) = evalVarZero 3 F := by
    conv_rhs => rw [← aeval_X_left_apply (R := K) (evalVarZero 3 F)]
    refine aeval_congr_vars fun j hj ↦ ?_
    fin_cases j
    · simp
    · simp
    · simp
    · exact absurd hj (notMem_vars_evalVarZero 3 F)
  rw [hA_fix, hB_fix] at hRes_eq0
  -- Differentiate `hRes_eq0` wrt `X 0` (note `0 ∉ C0s.vars, 0 ∉ C1s.vars`) and evaluate at `X 0 = 0`!
  have h0not_C : (0 : Fin 4) ∉ C0s.vars ∧ (0 : Fin 4) ∉ C1s.vars := by
    have hnot0 : ∀ Q : MvPolynomial (Fin 4) K,
        (0 : Fin 4) ∉ (aeval (![X 1, X 2, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) Q).vars := by
      intro Q h0
      have hmem : aeval (![X 1, X 2, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) Q ∈
          supported K (↑({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
        have hQm : Q ∈ supported K (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)) := mem_supported.mpr (by simp)
        rw [supported_eq_adjoin_X] at hQm
        refine Algebra.adjoin_induction
          (p := fun q _ ↦ aeval (![X 1, X 2, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) q ∈
            supported K (↑({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)))
          ?_ ?_ ?_ ?_ hQm
        · rintro _ ⟨j, _, rfl⟩; rw [aeval_X]; fin_cases j <;> simp [mem_supported]
        · intro r; rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
        · intro p q _ _ hp hq; rw [map_add]; exact Subalgebra.add_mem _ hp hq
        · intro p q _ _ hp hq; rw [map_mul]; exact Subalgebra.mul_mem _ hp hq
      have := Finset.mem_coe.mp (mem_supported.mp hmem h0); simp at this
    exact ⟨hnot0 _, hnot0 _⟩
  have h0not_emb : ∀ Q : MvPolynomial (Fin 2) K, (0 : Fin 4) ∉ (emb12 Q).vars := by
    intro Q h0
    have hmem : emb12 Q ∈ supported K (↑({1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      have hQm : Q ∈ supported K (↑(Finset.univ : Finset (Fin 2)) : Set (Fin 2)) := mem_supported.mpr (by simp)
      rw [supported_eq_adjoin_X] at hQm
      refine Algebra.adjoin_induction
        (p := fun q _ ↦ emb12 q ∈ supported K (↑({1, 2} : Finset (Fin 4)) : Set (Fin 4)))
        ?_ ?_ ?_ ?_ hQm
      · rintro _ ⟨j, _, rfl⟩; simp only [emb12, aeval_X]; fin_cases j <;> simp [mem_supported]
      · intro r; rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
      · intro p q _ _ hp hq; rw [map_add]; exact Subalgebra.add_mem _ hp hq
      · intro p q _ _ hp hq; rw [map_mul]; exact Subalgebra.mul_mem _ hp hq
    have := Finset.mem_coe.mp (mem_supported.mp hmem h0); simp at this
  have hEq1 : emb12 A1 * C0s = emb12 B1 * C1s := by
    have hd := congrArg (pderiv 0) hRes_eq0
    rw [hA_decomp, hB_decomp] at hd
    have hpC0 : pderiv 0 (aeval (![X 1, X 2, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) (evalVarZero 2 F)) = 0 :=
      pderiv_eq_zero_of_notMem_vars h0not_C.1
    have hpC1 : pderiv 0 (aeval (![X 1, X 2, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) (pderiv 2 F)) = 0 :=
      pderiv_eq_zero_of_notMem_vars h0not_C.2
    simp only [Derivation.leibniz, map_add, smul_eq_mul, pderiv_X, Pi.single_eq_same,
      hpC0, hpC1,
      pderiv_eq_zero_of_notMem_vars (h0not_emb A1), pderiv_eq_zero_of_notMem_vars (h0not_emb A0),
      pderiv_eq_zero_of_notMem_vars (h0not_emb B1), pderiv_eq_zero_of_notMem_vars (h0not_emb B0)] at hd
    linear_combination hd
  have hEq0 : emb12 A0 * C0s = emb12 B0 * C1s := by
    have he := congrArg (evalVarZero 0) hRes_eq0
    rw [hA_decomp, hB_decomp] at he
    have hev0 : ∀ Q : MvPolynomial (Fin 4) K, (0 : Fin 4) ∉ Q.vars →
        aeval (update (X : Fin 4 → MvPolynomial (Fin 4) K) 0 0) Q = Q := fun Q hQ ↦ by
      conv_rhs => rw [← aeval_X_left_apply (R := K) Q]
      exact aeval_congr_vars fun j hj ↦ update_of_ne (fun h ↦ by subst h; exact hQ hj) _ _
    have heC0 : aeval (update (X : Fin 4 → MvPolynomial (Fin 4) K) 0 0)
        (aeval (![X 1, X 2, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) (evalVarZero 2 F)) =
        aeval (![X 1, X 2, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) (evalVarZero 2 F) := hev0 _ h0not_C.1
    have heC1 : aeval (update (X : Fin 4 → MvPolynomial (Fin 4) K) 0 0)
        (aeval (![X 1, X 2, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) (pderiv 2 F)) =
        aeval (![X 1, X 2, 0, X 3] : Fin 4 → MvPolynomial (Fin 4) K) (pderiv 2 F) := hev0 _ h0not_C.2
    have hEVZ : ∀ Q : MvPolynomial (Fin 4) K,
        evalVarZero 0 Q = aeval (update (X : Fin 4 → MvPolynomial (Fin 4) K) 0 0) Q := fun _ ↦ rfl
    simp only [hEVZ] at he
    simp only [map_add, map_mul, aeval_X, update_self, mul_zero, zero_add, add_zero,
      heC0, heC1, hev0 _ (h0not_emb A0), hev0 _ (h0not_emb B0)] at he
    exact he
  have hAB_det : A1 * B0 = A0 * B1 := by
    apply hemb12_inj
    rw [map_mul, map_mul]
    rcases hC_nz with hC0 | hC1
    · refine mul_right_cancel₀ hC0 ?_
      calc emb12 A1 * emb12 B0 * C0s = emb12 B0 * (emb12 A1 * C0s) := by ring
        _ = emb12 B0 * (emb12 B1 * C1s) := by rw [hEq1]
        _ = emb12 B1 * (emb12 B0 * C1s) := by ring
        _ = emb12 B1 * (emb12 A0 * C0s) := by rw [← hEq0]
        _ = emb12 A0 * emb12 B1 * C0s := by ring
    · refine mul_right_cancel₀ hC1 ?_
      calc emb12 A1 * emb12 B0 * C1s = emb12 A1 * (emb12 B0 * C1s) := by ring
        _ = emb12 A1 * (emb12 A0 * C0s) := by rw [← hEq0]
        _ = emb12 A0 * (emb12 A1 * C0s) := by ring
        _ = emb12 A0 * (emb12 B1 * C1s) := by rw [hEq1]
        _ = emb12 A0 * emb12 B1 * C1s := by ring
  -- Now factor `(A, B) = U * (D(z1, z2), N(z1, z2))` with `IsRelPrime D N` using UFD on `MvPolynomial (Fin 2) K`!
  letI : GCDMonoid (MvPolynomial (Fin 2) K) := UniqueFactorizationMonoid.toGCDMonoid _
  have hDN : ∃ (U : MvPolynomial (Fin 4) K) (D N : MvPolynomial (Fin 2) K),
      U ≠ 0 ∧ D ≠ 0 ∧ IsRelPrime D N ∧ (3 : Fin 4) ∉ U.vars ∧
      pderiv 3 F = U * emb12 D ∧ evalVarZero 3 F = U * emb12 N := by
    by_cases hA1 : A1 = 0
    · have hA0 : A0 ≠ 0 := by
        intro h0; apply hF3_ne; rw [hA_decomp, hA1, h0, map_zero, zero_mul, add_zero]
      have hB1 : B1 = 0 := by
        rw [hA1, zero_mul] at hAB_det
        exact (mul_eq_zero.mp hAB_det.symm).resolve_left hA0
      obtain ⟨D, N, hrel, hA0_eq, hB0_eq⟩ := exists_coprime A0 B0
      set g := gcd A0 B0
      have hg_ne : g ≠ 0 := fun h0 ↦ hA0 (by rw [hA0_eq, h0, zero_mul])
      have hD_ne : D ≠ 0 := fun h0 ↦ hA0 (by rw [hA0_eq, h0, mul_zero])
      refine ⟨emb12 g, D, N, fun h ↦ hg_ne (hemb12_inj (by rw [h, map_zero])), hD_ne, hrel, ?_, ?_, ?_⟩
      · intro h3
        have hmem : emb12 g ∈ supported K (↑({1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
          have hgm : g ∈ supported K (↑(Finset.univ : Finset (Fin 2)) : Set (Fin 2)) := mem_supported.mpr (by simp)
          rw [supported_eq_adjoin_X] at hgm
          refine Algebra.adjoin_induction
            (p := fun q _ ↦ emb12 q ∈ supported K (↑({1, 2} : Finset (Fin 4)) : Set (Fin 4)))
            ?_ ?_ ?_ ?_ hgm
          · rintro _ ⟨j, _, rfl⟩; simp only [emb12, aeval_X]; fin_cases j <;> simp [mem_supported]
          · intro r; rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
          · intro p q _ _ hp hq; rw [map_add]; exact Subalgebra.add_mem _ hp hq
          · intro p q _ _ hp hq; rw [map_mul]; exact Subalgebra.mul_mem _ hp hq
        have := Finset.mem_coe.mp (mem_supported.mp hmem h3); simp at this
      · rw [hA_decomp, hA1, map_zero, zero_mul, zero_add, hA0_eq, map_mul]
      · rw [hB_decomp, hB1, map_zero, zero_mul, zero_add, hB0_eq, map_mul]
    · obtain ⟨D, N, hrel, hA1_eq, hB1_eq⟩ := exists_coprime A1 B1
      set g := gcd A1 B1
      have hg_ne : g ≠ 0 := fun h0 ↦ hA1 (by rw [hA1_eq, h0, zero_mul])
      have hD_ne : D ≠ 0 := fun h0 ↦ hA1 (by rw [hA1_eq, h0, mul_zero])
      have hDB0 : D * B0 = A0 * N := by
        refine mul_left_cancel₀ hg_ne ?_
        calc g * (D * B0) = (g * D) * B0 := by ring
          _ = A1 * B0 := by rw [← hA1_eq]
          _ = A0 * B1 := hAB_det
          _ = A0 * (g * N) := by rw [hB1_eq]
          _ = g * (A0 * N) := by ring
      have hD_dvd_A0 : D ∣ A0 := hrel.dvd_of_dvd_mul_right ⟨B0, hDB0.symm⟩
      obtain ⟨h, hA0_eq⟩ := hD_dvd_A0
      have hB0_eq : B0 = h * N := by
        refine mul_left_cancel₀ hD_ne ?_
        rw [hDB0, hA0_eq]; ring
      let U : MvPolynomial (Fin 4) K := emb12 g * X 0 + emb12 h
      have hU_ne : U ≠ 0 := by
        intro h0
        have hd := congrArg (pderiv 0) h0
        simp only [U, map_zero, map_add, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_eq_same,
          pderiv_eq_zero_of_notMem_vars (h0not_emb g), pderiv_eq_zero_of_notMem_vars (h0not_emb h)] at hd
        have hg0 : emb12 g = 0 := by linear_combination hd
        exact hg_ne (hemb12_inj (by rw [hg0, map_zero]))
      have h3not_emb : ∀ Q : MvPolynomial (Fin 2) K, (3 : Fin 4) ∉ (emb12 Q).vars := by
        intro Q h3
        have hmem : emb12 Q ∈ supported K (↑({1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
          have hQm : Q ∈ supported K (↑(Finset.univ : Finset (Fin 2)) : Set (Fin 2)) := mem_supported.mpr (by simp)
          rw [supported_eq_adjoin_X] at hQm
          refine Algebra.adjoin_induction
            (p := fun q _ ↦ emb12 q ∈ supported K (↑({1, 2} : Finset (Fin 4)) : Set (Fin 4)))
            ?_ ?_ ?_ ?_ hQm
          · rintro _ ⟨j, _, rfl⟩; simp only [emb12, aeval_X]; fin_cases j <;> simp [mem_supported]
          · intro r; rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
          · intro p q _ _ hp hq; rw [map_add]; exact Subalgebra.add_mem _ hp hq
          · intro p q _ _ hp hq; rw [map_mul]; exact Subalgebra.mul_mem _ hp hq
        have := Finset.mem_coe.mp (mem_supported.mp hmem h3); simp at this
      have hU3 : (3 : Fin 4) ∉ U.vars := by
        intro h3
        rcases Finset.mem_union.mp (vars_add_subset _ _ h3) with ha | hb
        · rcases Finset.mem_union.mp (vars_mul _ _ ha) with h1 | h2
          · exact h3not_emb g h1
          · simp at h2
        · exact h3not_emb h hb
      refine ⟨U, D, N, hU_ne, hD_ne, hrel, hU3, ?_, ?_⟩
      · rw [hA_decomp, hA1_eq, hA0_eq, map_mul, map_mul]; dsimp only [U]; ring
      · rw [hB_decomp, hB1_eq, hB0_eq, map_mul, map_mul]; dsimp only [U]; ring
  obtain ⟨U, D, N, hU_ne, hD_ne, hrel, hU3, hA_U, hB_U⟩ := hDN
  have hF_U : F = U * (emb12 D * X 3 + emb12 N) := by
    rw [eq_pderiv_mul_X_add_of_deg_le_one (hF_MA 3), hA_U, hB_U]; ring
  -- Degree helper: in `MvPolynomial`, `degreeOf i (p * q) = degreeOf i p + degreeOf i q` for `p ≠ 0, q ≠ 0`!
  have hdeg_mul : ∀ (i : Fin 4) {p q : MvPolynomial (Fin 4) K},
      p ≠ 0 → q ≠ 0 → (p * q).degreeOf i = p.degreeOf i + q.degreeOf i :=
    fun i _ _ hp hq ↦ degreeOf_mul_eq_add hp hq i
  have hdeg_emb12 : ∀ (Q : MvPolynomial (Fin 2) K),
      (emb12 Q).degreeOf 1 = Q.degreeOf 0 ∧ (emb12 Q).degreeOf 2 = Q.degreeOf 1 ∧
      (emb12 Q).degreeOf 0 = 0 ∧ (emb12 Q).degreeOf 3 = 0 := by
    intro Q
    have hinj : Function.Injective (![1, 2] : Fin 2 → Fin 4) := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    have hnot : ∀ i : Fin 4, i ≠ 1 → i ≠ 2 → (emb12 Q).degreeOf i = 0 := fun i h1 h2 ↦ by
      by_contra hne
      have hv := mem_vars_iff_degreeOf_ne_zero.mpr hne
      rw [hemb12_eq] at hv
      obtain ⟨k, -, hk⟩ := Finset.mem_image.mp (vars_rename _ Q hv)
      fin_cases k <;> simp_all
    refine ⟨?_, ?_, hnot 0 (by decide) (by decide), hnot 3 (by decide) (by decide)⟩
    · rw [hemb12_eq]; exact degreeOf_rename_of_injective (p := Q) hinj 0
    · rw [hemb12_eq]; exact degreeOf_rename_of_injective (p := Q) hinj 1
  -- Deduce `U.degreeOf j ≤ 1`, `D.degreeOf k ≤ 1`, `N.degreeOf k ≤ 1` and the complementarity bounds!
  have hU_deg : ∀ j : Fin 4, U.degreeOf j ≤ 1 := fun j ↦ by
    have h1 := hdeg_mul j (q := emb12 D) hU_ne (fun h ↦ hD_ne (hemb12_inj (by rw [h, map_zero])))
    rw [← hA_U] at h1
    have h2 : (pderiv 3 F).degreeOf j ≤ 1 := (degreeOf_pderiv_le_self 3 j F).trans (hF_MA j)
    omega
  have hD_deg : ∀ k : Fin 2, D.degreeOf k ≤ 1 := fun k ↦ by
    have h1 := hdeg_mul ((![1, 2] : Fin 2 → Fin 4) k) (q := emb12 D) hU_ne (fun h ↦ hD_ne (hemb12_inj (by rw [h, map_zero])))
    rw [← hA_U] at h1
    have h2 : (pderiv 3 F).degreeOf ((![1, 2] : Fin 2 → Fin 4) k) ≤ 1 :=
      (degreeOf_pderiv_le_self 3 _ F).trans (hF_MA _)
    have hk : (emb12 D).degreeOf ((![1, 2] : Fin 2 → Fin 4) k) = D.degreeOf k := by
      rw [hemb12_eq]
      exact degreeOf_rename_of_injective (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) k
    rw [hk] at h1; omega
  have hN_deg : ∀ k : Fin 2, N.degreeOf k ≤ 1 := fun k ↦ by
    by_cases hN0 : N = 0
    · rw [hN0, degreeOf_zero]; omega
    · have h1 := hdeg_mul ((![1, 2] : Fin 2 → Fin 4) k) (q := emb12 N) hU_ne (fun h ↦ hN0 (hemb12_inj (by rw [h, map_zero])))
      rw [← hB_U] at h1
      have h2 : (evalVarZero 3 F).degreeOf ((![1, 2] : Fin 2 → Fin 4) k) ≤ 1 := by
        rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
        rw [mem_support_iff, coeff_evalVarZero] at hm
        split_ifs at hm with h30
        · exact (degreeOf_eq_sup _ F ▸ Finset.le_sup (f := fun n : Fin 4 →₀ ℕ ↦ n _)
            (mem_support_iff.mpr hm)).trans (hF_MA _)
        · exact absurd rfl hm
      have hk : (emb12 N).degreeOf ((![1, 2] : Fin 2 → Fin 4) k) = N.degreeOf k := by
        rw [hemb12_eq]
        exact degreeOf_rename_of_injective (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) k
      rw [hk] at h1; omega
  have hU_not1 : (0 : Fin 2) ∈ D.vars ∨ (0 : Fin 2) ∈ N.vars → (1 : Fin 4) ∉ U.vars := by
    intro h0 h1
    have hU1 : 1 ≤ U.degreeOf 1 := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp h1)
    rcases h0 with h0D | h0N
    · have hD1 : 1 ≤ (emb12 D).degreeOf 1 := by
        rw [(hdeg_emb12 D).1]; exact Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp h0D)
      have hm := hdeg_mul 1 (q := emb12 D) hU_ne (fun h ↦ hD_ne (hemb12_inj (by rw [h, map_zero])))
      rw [← hA_U] at hm
      have := (degreeOf_pderiv_le_self 3 1 F).trans (hF_MA 1); omega
    · have hN0 : N ≠ 0 := fun h ↦ by simp [h] at h0N
      have hN1 : 1 ≤ (emb12 N).degreeOf 1 := by
        rw [(hdeg_emb12 N).1]; exact Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp h0N)
      have hm := hdeg_mul 1 (q := emb12 N) hU_ne (fun h ↦ hN0 (hemb12_inj (by rw [h, map_zero])))
      rw [← hB_U] at hm
      have hB1 : (evalVarZero 3 F).degreeOf 1 ≤ 1 := by
        rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
        rw [mem_support_iff, coeff_evalVarZero] at hm
        split_ifs at hm with h30
        · exact (degreeOf_eq_sup 1 F ▸ Finset.le_sup (f := fun n : Fin 4 →₀ ℕ ↦ n 1)
            (mem_support_iff.mpr hm)).trans (hF_MA 1)
        · exact absurd rfl hm
      omega
  have hU_not2 : (1 : Fin 2) ∈ D.vars ∨ (1 : Fin 2) ∈ N.vars → (2 : Fin 4) ∉ U.vars := by
    intro h0 h2
    have hU2 : 1 ≤ U.degreeOf 2 := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp h2)
    rcases h0 with h0D | h0N
    · have hD2 : 1 ≤ (emb12 D).degreeOf 2 := by
        rw [(hdeg_emb12 D).2.1]; exact Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp h0D)
      have hm := hdeg_mul 2 (q := emb12 D) hU_ne (fun h ↦ hD_ne (hemb12_inj (by rw [h, map_zero])))
      rw [← hA_U] at hm
      have := (degreeOf_pderiv_le_self 3 2 F).trans (hF_MA 2); omega
    · have hN0 : N ≠ 0 := fun h ↦ by simp [h] at h0N
      have hN2 : 1 ≤ (emb12 N).degreeOf 2 := by
        rw [(hdeg_emb12 N).2.1]; exact Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp h0N)
      have hm := hdeg_mul 2 (q := emb12 N) hU_ne (fun h ↦ hN0 (hemb12_inj (by rw [h, map_zero])))
      rw [← hB_U] at hm
      have hB2 : (evalVarZero 3 F).degreeOf 2 ≤ 1 := by
        rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
        rw [mem_support_iff, coeff_evalVarZero] at hm
        split_ifs at hm with h30
        · exact (degreeOf_eq_sup 2 F ▸ Finset.le_sup (f := fun n : Fin 4 →₀ ℕ ↦ n 2)
            (mem_support_iff.mpr hm)).trans (hF_MA 2)
        · exact absurd rfl hm
      omega
  -- Now the 4-case split on `(0 ∈ D.vars ∨ 0 ∈ N.vars)` and `(1 ∈ D.vars ∨ 1 ∈ N.vars)`!
  by_cases h0DN : (0 : Fin 2) ∈ D.vars ∨ (0 : Fin 2) ∈ N.vars
  · by_cases h1DN : (1 : Fin 2) ∈ D.vars ∨ (1 : Fin 2) ∈ N.vars
    · -- **Subcase 4 (`0, 1 ∈ vars(D, N)`)**: `U.vars ⊆ {0}` ⇒ `U(X 0) ∣ P` or `0 ∉ P.vars`!
      exfalso
      have hU_sub0 : U.vars ⊆ {0} := fun j hj ↦ by
        fin_cases j
        · simp
        · exact absurd hj (hU_not1 h0DN)
        · exact absurd hj (hU_not2 h1DN)
        · exact absurd hj hU3
      have hU_aeval : aeval (![X 0, X 2, X 6, X 7] : Fin 4 → MvPolynomial (Fin 8) K) U =
          aeval (![X 0, X 1, X 5, X 7] : Fin 4 → MvPolynomial (Fin 8) K) U :=
        aeval_congr_vars fun j hj ↦ by obtain rfl := Finset.mem_singleton.mp (hU_sub0 hj); simp
      set U0 : MvPolynomial (Fin 8) K := aeval ![X 0, X 2, X 6, X 7] U
      have hP_U0 : P = U0 *
          ((X 1 - X 3) * (X 4 - X 5) * aeval ![X 0, X 2, X 6, X 7] (emb12 D * X 3 + emb12 N) -
           (X 2 - X 3) * (X 4 - X 6) * aeval ![X 0, X 1, X 5, X 7] (emb12 D * X 3 + emb12 N)) := by
        rw [hP, hF_U, map_mul, map_mul, ← hU_aeval]; dsimp only [U0]; ring
      have hU0_vars : U0.vars ⊆ {0} := by
        have hmem : U0 ∈ supported K (↑({0} : Finset (Fin 8)) : Set (Fin 8)) := by
          have hUm : U ∈ supported K (↑({0} : Finset (Fin 4)) : Set (Fin 4)) := mem_supported.mpr (by exact_mod_cast hU_sub0)
          rw [supported_eq_adjoin_X] at hUm
          refine Algebra.adjoin_induction
            (p := fun q _ ↦ aeval (![X 0, X 2, X 6, X 7] : Fin 4 → MvPolynomial (Fin 8) K) q ∈
              supported K (↑({0} : Finset (Fin 8)) : Set (Fin 8)))
            ?_ ?_ ?_ ?_ hUm
          · rintro _ ⟨j, hj, rfl⟩
            obtain rfl := Finset.mem_singleton.mp (Finset.mem_coe.mp hj)
            simp [mem_supported]
          · intro r; rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
          · intro p q _ _ hp hq; rw [map_add]; exact Subalgebra.add_mem _ hp hq
          · intro p q _ _ hp hq; rw [map_mul]; exact Subalgebra.mul_mem _ hp hq
        exact Finset.coe_subset.mp (mem_supported.mp hmem)
      rcases hirr.isUnit_or_isUnit hP_U0 with hUu | hVu
      · -- `U0 = C c`, so `0 ∉ U.vars`, hence `0 ∉ F.vars`, hence `0 ∉ P.vars`!
        obtain ⟨c, hc⟩ := isUnit_eq_C' hUu
        have hU_0 : (0 : Fin 4) ∉ U.vars := by
          intro h0
          have hU_eq := eq_pderiv_mul_X_add_of_deg_le_one (hU_deg 0)
          have hp0_ne : pderiv 0 U ≠ 0 := by
            intro hp0; rw [hp0, zero_mul, zero_add] at hU_eq
            exact notMem_vars_evalVarZero 0 U (hU_eq ▸ h0)
          have hU_ren : U0 = rename ![0, 2, 6, 7] U := by
            simp only [U0, rename_eq_aeval]
            exact aeval_congr_vars fun j _ ↦ by fin_cases j <;> simp
          have h0U0 : (0 : Fin 8) ∈ U0.vars := by
            have h' : (rename (![0, 2, 6, 7] : Fin 4 → Fin 8) U).degreeOf 0 = U.degreeOf 0 :=
              degreeOf_rename_of_injective (fun i j hij ↦ by
                fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)) 0
            rw [hU_ren, mem_vars_iff_degreeOf_ne_zero, h']
            exact mem_vars_iff_degreeOf_ne_zero.mp h0
          rw [hc] at h0U0; simp [vars_C] at h0U0
        have h0F : (0 : Fin 4) ∉ F.vars := by
          rw [hF_U]; intro h0
          rcases Finset.mem_union.mp (vars_mul _ _ h0) with ha | hb
          · exact hU_0 ha
          · rcases Finset.mem_union.mp (vars_add_subset _ _ hb) with h1 | h2
            · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h1a | h1b
              · exact mem_vars_iff_degreeOf_ne_zero.mp h1a (hdeg_emb12 D).2.2.1
              · simp at h1b
            · exact mem_vars_iff_degreeOf_ne_zero.mp h2 (hdeg_emb12 N).2.2.1
        have h0P : (0 : Fin 8) ∉ P.vars := by
          have haev_not : ∀ (f : Fin 4 → MvPolynomial (Fin 8) K),
              (∀ j : Fin 4, j ≠ 0 → (0 : Fin 8) ∉ (f j).vars) → (0 : Fin 8) ∉ (aeval f F).vars := by
            intro f hf h0
            have hmem : aeval f F ∈ supported K (↑(F.vars.biUnion fun j ↦ (f j).vars) : Set (Fin 8)) := by
              have hFm : F ∈ supported K (↑F.vars : Set (Fin 4)) := mem_supported.mpr Subset.rfl
              rw [supported_eq_adjoin_X] at hFm
              refine Algebra.adjoin_induction
                (p := fun q _ ↦ aeval f q ∈ supported K (↑(F.vars.biUnion fun j ↦ (f j).vars) : Set (Fin 8)))
                ?_ ?_ ?_ ?_ hFm
              · rintro _ ⟨j, hj, rfl⟩
                rw [aeval_X, mem_supported]; intro u hu
                exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, hj, hu⟩)
              · intro r; rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
              · intro p q _ _ hp hq; rw [map_add]; exact Subalgebra.add_mem _ hp hq
              · intro p q _ _ hp hq; rw [map_mul]; exact Subalgebra.mul_mem _ hp hq
            obtain ⟨j, hjF, hj0⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp (mem_supported.mp hmem h0))
            exact hf j (fun h ↦ h0F (h ▸ hjF)) hj0
          rw [hP]; intro h0
          rcases Finset.mem_union.mp (vars_sub_subset _ h0) with h1 | h2
          · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h1a | h1b
            · rcases Finset.mem_union.mp (vars_mul _ _ h1a) with hd1 | hd2
              · rcases Finset.mem_union.mp (vars_sub_subset _ hd1) with hc | hc <;> simp at hc
              · rcases Finset.mem_union.mp (vars_sub_subset _ hd2) with hc | hc <;> simp at hc
            · exact haev_not _ (fun j hj ↦ by fin_cases j <;> simp_all) h1b
          · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h2a | h2b
            · rcases Finset.mem_union.mp (vars_mul _ _ h2a) with hd1 | hd2
              · rcases Finset.mem_union.mp (vars_sub_subset _ hd1) with hc | hc <;> simp at hc
              · rcases Finset.mem_union.mp (vars_sub_subset _ hd2) with hc | hc <;> simp at hc
            · exact haev_not _ (fun j hj ↦ by fin_cases j <;> simp_all) h2b
        exact h0P (by rw [hvars]; exact mem_univ 0)
      · obtain ⟨c, hc⟩ := isUnit_eq_C' hVu
        rw [hc] at hP_U0
        have h1P : (1 : Fin 8) ∉ P.vars := by
          rw [hP_U0]; intro h1
          rcases Finset.mem_union.mp (vars_mul _ _ h1) with ha | hb
          · have := hU0_vars ha; simp at this
          · simp [vars_C] at hb
        exact h1P (by rw [hvars]; exact mem_univ 1)
    · -- **Subcase 2 (`0 ∈ vars(D, N)`, `1 ∉ vars(D, N)`)**: `F = U(z0, z2) * H(z1, z3)` ⇒ **`ParityRankLE2 P`**!!
      push_neg at h1DN
      let H : MvPolynomial (Fin 4) K := emb12 D * X 3 + emb12 N
      have hU_vars : U.vars ⊆ {0, 2} := fun j hj ↦ by
        fin_cases j
        · simp
        · exact absurd hj (hU_not1 h0DN)
        · simp
        · exact absurd hj hU3
      have hH_vars : H.vars ⊆ {1, 3} := by
        intro j hj
        have hQ_sub : ∀ Q : MvPolynomial (Fin 2) K, (1 : Fin 2) ∉ Q.vars → (emb12 Q).vars ⊆ {1} := by
          intro Q h1Q w hw
          rw [hemb12_eq] at hw
          obtain ⟨k, hk, rfl⟩ := mem_vars_rename _ Q hw
          fin_cases k
          · simp
          · exact absurd hk h1Q
        rcases Finset.mem_union.mp (vars_add_subset _ _ hj) with ha | hb
        · rcases Finset.mem_union.mp (vars_mul _ _ ha) with h1 | h2
          · have := hQ_sub D h1DN.1 h1; simp at this; subst this; simp
          · simp at h2; subst h2; simp
        · have := hQ_sub N h1DN.2 hb; simp at this; subst this; simp
      have hH_MA : ∀ j : Fin 4, H.degreeOf j ≤ 1 := fun j ↦ by
        refine (degreeOf_add_le j _ _).trans (max_le ?_ ?_)
        · refine (degreeOf_mul_le j _ _).trans ?_
          fin_cases j
          · show (emb12 D).degreeOf 0 + (X 3 : MvPolynomial (Fin 4) K).degreeOf 0 ≤ 1
            rw [(hdeg_emb12 D).2.2.1, degreeOf_X]; simp
          · show (emb12 D).degreeOf 1 + (X 3 : MvPolynomial (Fin 4) K).degreeOf 1 ≤ 1
            rw [(hdeg_emb12 D).1, degreeOf_X]; simp [hD_deg 0]
          · show (emb12 D).degreeOf 2 + (X 3 : MvPolynomial (Fin 4) K).degreeOf 2 ≤ 1
            rw [(hdeg_emb12 D).2.1, degreeOf_X]; simp [hD_deg 1]
          · show (emb12 D).degreeOf 3 + (X 3 : MvPolynomial (Fin 4) K).degreeOf 3 ≤ 1
            rw [(hdeg_emb12 D).2.2.2, degreeOf_X]; simp
        · fin_cases j
          · show (emb12 N).degreeOf 0 ≤ 1
            rw [(hdeg_emb12 N).2.2.1]; omega
          · show (emb12 N).degreeOf 1 ≤ 1
            rw [(hdeg_emb12 N).1]; exact hN_deg 0
          · show (emb12 N).degreeOf 2 ≤ 1
            rw [(hdeg_emb12 N).2.1]; exact hN_deg 1
          · show (emb12 N).degreeOf 3 ≤ 1
            rw [(hdeg_emb12 N).2.2.2]; omega
      exact parityRankLE2_of_caseJ_factor hU_deg hH_MA hU_vars hH_vars hF_U hP
  · push_neg at h0DN
    by_cases h1DN : (1 : Fin 2) ∈ D.vars ∨ (1 : Fin 2) ∈ N.vars
    · -- **Subcase 3 (`0 ∉ vars(D, N)`, `1 ∈ vars(D, N)`)**: `D(w) = d1 w + d0, N(w) = n1 w + n0` ⇒ `d1*n0 = d0*n1`, contradiction!
      exfalso
      have hU_sub01 : U.vars ⊆ {0, 1} := fun j hj ↦ by
        fin_cases j
        · simp
        · simp
        · exact absurd hj (hU_not2 h1DN)
        · exact absurd hj hU3
      -- Write `D = C d1 * X 1 + C d0` and `N = C n1 * X 1 + C n0`:
      have hlin1 : ∀ Q : MvPolynomial (Fin 2) K, (0 : Fin 2) ∉ Q.vars → Q.degreeOf 1 ≤ 1 →
          ∃ q1 q0 : K, Q = C q1 * X 1 + C q0 := by
        intro Q h0 h1
        have hQ := eq_pderiv_mul_X_add_of_deg_le_one h1
        have hp_vars : (pderiv 1 Q).vars = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun k hk ↦ ?_
          fin_cases k
          · exact h0 (vars_pderiv_subset 1 Q hk)
          · exact notMem_vars_pderiv_of_deg_le_one h1 hk
        have he_vars : (evalVarZero 1 Q).vars = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun k hk ↦ ?_
          fin_cases k
          · exact h0 (vars_evalVarZero_subset 1 Q hk)
          · exact notMem_vars_evalVarZero 1 Q hk
        refine ⟨MvPolynomial.eval 0 (pderiv 1 Q), MvPolynomial.eval 0 (evalVarZero 1 Q), ?_⟩
        have e1 := eq_C_eval_of_vars_eq_empty hp_vars
        have e2 := eq_C_eval_of_vars_eq_empty he_vars
        calc Q = pderiv 1 Q * X 1 + evalVarZero 1 Q := hQ
          _ = _ := by rw [← e1, ← e2]
      obtain ⟨d1, d0, hD_lin⟩ := hlin1 D h0DN.1 (hD_deg 1)
      obtain ⟨n1, n0, hN_lin⟩ := hlin1 N h0DN.2 (hN_deg 1)
      -- Plug `F = U * ((C d1 * X 2 + C d0) * X 3 + (C n1 * X 2 + C n0))` into `hres`!
      have hF_eval : ∀ z0 z1 z2 z3 : K,
          MvPolynomial.eval ![z0, z1, z2, z3] F =
            MvPolynomial.eval ![z0, z1, 0, 0] U * ((d1 * z2 + d0) * z3 + (n1 * z2 + n0)) := by
        intro z0 z1 z2 z3
        rw [hF_U, hD_lin, hN_lin]
        have hU_ev : MvPolynomial.eval ![z0, z1, z2, z3] U = MvPolynomial.eval ![z0, z1, 0, 0] U :=
          eval_congr_vars fun j hj ↦ by
            have := hU_sub01 hj; rcases Finset.mem_insert.mp this with rfl | h1
            · rfl
            · obtain rfl := Finset.mem_singleton.mp h1; rfl
        simp only [map_mul, map_add, eval_X, emb12, eval_aeval_eq, hU_ev, eval_C]
        simp
      have h2_lin : ∀ z0 z1 z3 : K,
          MvPolynomial.eval ![z0, z1, 0, z3] (pderiv 2 F) =
            MvPolynomial.eval ![z0, z1, 0, 0] U * (d1 * z3 + n1) ∧
          MvPolynomial.eval ![z0, z1, 0, z3] (evalVarZero 2 F) =
            MvPolynomial.eval ![z0, z1, 0, 0] U * (d0 * z3 + n0) := by
        intro z0 z1 z3
        have hF2 := eq_pderiv_mul_X_add_of_deg_le_one (hF_MA 2)
        have h0 := hF_eval z0 z1 0 z3
        have h1 := hF_eval z0 z1 1 z3
        have key : ∀ Q : MvPolynomial (Fin 4) K, (2 : Fin 4) ∉ Q.vars → ∀ u u' : K,
            MvPolynomial.eval ![z0, z1, u, z3] Q = MvPolynomial.eval ![z0, z1, u', z3] Q :=
          fun Q hQ u u' ↦ eval_congr_vars fun j hj ↦ by
            have hj2 : j ≠ 2 := fun h ↦ hQ (h ▸ hj)
            match j, hj2 with
            | 0, _ => rfl
            | 1, _ => rfl
            | 2, h => exact absurd rfl h
            | 3, _ => rfl
        have hev : ∀ u : K, MvPolynomial.eval ![z0, z1, u, z3] F =
            MvPolynomial.eval ![z0, z1, 0, z3] (pderiv 2 F) * u +
            MvPolynomial.eval ![z0, z1, 0, z3] (evalVarZero 2 F) := fun u ↦ by
          conv_lhs => rw [hF2]
          rw [map_add, map_mul, eval_X, key _ (notMem_vars_pderiv_of_deg_le_one (hF_MA 2)) u 0,
            key _ (notMem_vars_evalVarZero 2 F) u 0]
          rfl
        rw [hev 0] at h0; rw [hev 1] at h1
        exact ⟨by linear_combination h1 - h0, by linear_combination h0⟩
      have h3_lin : ∀ x0 a w : K,
          MvPolynomial.eval ![x0, a, w, 0] (pderiv 3 F) =
            MvPolynomial.eval ![x0, a, 0, 0] U * (d1 * w + d0) ∧
          MvPolynomial.eval ![x0, a, w, 0] (evalVarZero 3 F) =
            MvPolynomial.eval ![x0, a, 0, 0] U * (n1 * w + n0) := by
        intro x0 a w
        rw [hA_U, hB_U, hD_lin, hN_lin]
        have hU_ev : MvPolynomial.eval ![x0, a, w, 0] U = MvPolynomial.eval ![x0, a, 0, 0] U :=
          eval_congr_vars fun j hj ↦ by
            have := hU_sub01 hj; rcases Finset.mem_insert.mp this with rfl | h1
            · rfl
            · obtain rfl := Finset.mem_singleton.mp h1; rfl
        simp only [map_mul, map_add, eval_X, emb12, eval_aeval_eq, hU_ev, eval_C]
        exact ⟨by simp, by simp⟩
      -- Pick `(x0, a, w)` with `U(x0, a) ≠ 0` and `U(a, w) ≠ 0` (actually we need ALL `w`, so just pick `a, w1, w2`!):
      -- Better: `eval ![x0, a, 0, 0] U * eval ![a, w, 0, 0] U * ((d1*w+d0)*(d0*T+n0) - (n1*w+n0)*(d1*T+n1)) = 0` for all `x0, a, w, T`!
      -- Since `U ≠ 0`, `U(X0, X1) * U(X1, X2) ≠ 0`, so the third factor is identically `0` in `(w, T)`!
      have hU_prod_ne : aeval (![X 0, X 1, 0, 0] : Fin 4 → MvPolynomial (Fin 4) K) U *
          aeval (![X 1, X 2, 0, 0] : Fin 4 → MvPolynomial (Fin 4) K) U ≠ 0 := by
        refine mul_ne_zero ?_ ?_
        · intro h0; apply hU_ne
          rw [← aeval_X_left_apply (R := K) U, ← h0]
          refine aeval_congr_vars fun j hj ↦ by
            have := hU_sub01 hj; rcases Finset.mem_insert.mp this with rfl | h1
            · rfl
            · obtain rfl := Finset.mem_singleton.mp h1; rfl
        · intro h0; apply hU_ne
          obtain ⟨v, hv⟩ := exists_eval_ne_zero_iff.mpr hU_ne
          have h := congrArg (MvPolynomial.eval ![0, v 0, v 1, 0]) h0
          rw [map_zero, eval_aeval_eq] at h
          have hc : MvPolynomial.eval (fun s : Fin 4 ↦ MvPolynomial.eval ![0, v 0, v 1, 0]
              ((![X 1, X 2, 0, 0] : Fin 4 → MvPolynomial (Fin 4) K) s)) U = MvPolynomial.eval v U :=
            eval_congr_vars fun j hj ↦ by
              have := hU_sub01 hj; rcases Finset.mem_insert.mp this with rfl | h1
              · simp
              · obtain rfl := Finset.mem_singleton.mp h1; simp
          rw [hc] at h; exact absurd h hv
      have hbrack0 : ∀ w T : K, (d1 * w + d0) * (d0 * T + n0) - (n1 * w + n0) * (d1 * T + n1) = 0 := by
        let Bpoly : MvPolynomial (Fin 4) K :=
          (C d1 * X 2 + C d0) * (C d0 * X 3 + C n0) - (C n1 * X 2 + C n0) * (C d1 * X 3 + C n1)
        have hmul0 : aeval (![X 0, X 1, 0, 0] : Fin 4 → MvPolynomial (Fin 4) K) U *
            aeval (![X 1, X 2, 0, 0] : Fin 4 → MvPolynomial (Fin 4) K) U * Bpoly = 0 := by
          refine MvPolynomial.funext fun v ↦ ?_
          rw [map_zero, map_mul, map_mul, eval_aeval_eq, eval_aeval_eq]
          have hv1 : (fun s : Fin 4 ↦ MvPolynomial.eval v ((![X 0, X 1, 0, 0] : Fin 4 → MvPolynomial (Fin 4) K) s)) =
              ![v 0, v 1, 0, 0] := by funext s; fin_cases s <;> simp
          have hv2 : (fun s : Fin 4 ↦ MvPolynomial.eval v ((![X 1, X 2, 0, 0] : Fin 4 → MvPolynomial (Fin 4) K) s)) =
              ![v 1, v 2, 0, 0] := by funext s; fin_cases s <;> simp
          rw [hv1, hv2]
          have hr := hres (v 0) (v 1) (v 2) (v 3)
          rw [(h3_lin _ _ _).1, (h3_lin _ _ _).2, (h2_lin _ _ _).1, (h2_lin _ _ _).2] at hr
          dsimp only [Bpoly]; simp only [map_sub, map_mul, map_add, eval_C, eval_X]
          linear_combination hr
        have hB0 : Bpoly = 0 := (mul_eq_zero.mp hmul0).resolve_left hU_prod_ne
        intro w T
        have := congrArg (MvPolynomial.eval ![0, 0, w, T]) hB0
        simpa [Bpoly] using this
      have e00 := hbrack0 0 0
      have e10 := hbrack0 1 0
      have e01 := hbrack0 0 1
      have e11 := hbrack0 1 1
      have hc00 : d0 * n0 - n0 * n1 = 0 := by linear_combination e00
      have hc10 : d1 * n0 - n1 * n1 = 0 := by linear_combination e10 - e00
      have hc01 : d0 * d0 - n0 * d1 = 0 := by linear_combination e01 - e00
      have hc11 : d1 * d0 - n1 * d1 = 0 := by linear_combination e11 - e10 - e01 + e00
      have hdet0 : d1 * n0 - d0 * n1 = 0 := by
        by_cases hdn : d0 = n1
        · rw [hdn] at hc01 ⊢; linear_combination -hc01
        · have hd1 : d1 = 0 := (mul_eq_zero.mp (by linear_combination hc11 : (d0 - n1) * d1 = 0)).resolve_left (sub_ne_zero.mpr hdn)
          have hn0 : n0 = 0 := (mul_eq_zero.mp (by linear_combination hc00 : (d0 - n1) * n0 = 0)).resolve_left (sub_ne_zero.mpr hdn)
          rw [hd1, hn0] at hc01 hc10
          have hd0 : d0 = 0 := mul_self_eq_zero.mp (by linear_combination hc01)
          have hn1 : n1 = 0 := mul_self_eq_zero.mp (by linear_combination -hc10)
          rw [hd1, hd0, hn1, hn0]; ring
      -- `d1 * n0 = d0 * n1` contradicts `IsRelPrime D N` + `1 ∈ D.vars ∨ 1 ∈ N.vars`!
      by_cases hd1 : d1 = 0
      · have hd0 : d0 ≠ 0 := fun h0 ↦ hD_ne (by rw [hD_lin, hd1, h0]; simp)
        rw [hd1, zero_mul, zero_sub, neg_eq_zero] at hdet0
        have hn1 : n1 = 0 := (mul_eq_zero.mp hdet0).resolve_left hd0
        rcases h1DN with h1D | h1N
        · rw [hD_lin, hd1, map_zero, zero_mul, zero_add] at h1D; simp [vars_C] at h1D
        · rw [hN_lin, hn1, map_zero, zero_mul, zero_add] at h1N; simp [vars_C] at h1N
      · -- `D = C d1 * (X 1 + C (d0/d1))` divides `N = C n1 * (X 1 + C (d0/d1))`!
        have hD_dvd_N : D ∣ N := ⟨C (n1 / d1), by
          rw [hD_lin, hN_lin]
          have h1 : d1 * (n1 / d1) = n1 := mul_div_cancel₀ n1 hd1
          have h2 : d0 * (n1 / d1) = n0 := by rw [← mul_div_assoc, div_eq_iff hd1]; linear_combination -hdet0
          calc (C n1 * X 1 + C n0 : MvPolynomial (Fin 2) K) = C (d1 * (n1 / d1)) * X 1 + C (d0 * (n1 / d1)) := by rw [h1, h2]
            _ = (C d1 * X 1 + C d0) * C (n1 / d1) := by rw [map_mul, map_mul]; ring⟩
        have hDu : IsUnit D := hrel dvd_rfl hD_dvd_N
        obtain ⟨c, hc⟩ := isUnit_eq_C' hDu
        have hd1_zero : d1 = 0 := by
          have h1 := congrArg (MvPolynomial.eval (fun _ ↦ (1 : K))) (hD_lin.symm.trans hc)
          have h0 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) (hD_lin.symm.trans hc)
          simp only [map_add, map_mul, eval_C, eval_X] at h1 h0
          linear_combination h1 - h0
        exact hd1 hd1_zero
    · -- **Subcase 1 (`0, 1 ∉ vars(D, N)`)**: `D = C d0`, `N = C n0` ⇒ `(C d0 * X 7 + C n0) ∣ P`, contradiction!
      exfalso
      push_neg at h1DN
      have hD_vars : D.vars = ∅ := by
        ext k; fin_cases k
        · simp [h0DN.1]
        · simp [h1DN.1]
      have hN_vars : N.vars = ∅ := by
        ext k; fin_cases k
        · simp [h0DN.2]
        · simp [h1DN.2]
      set d0 := MvPolynomial.eval 0 D
      set n0 := MvPolynomial.eval 0 N
      have hD_C : D = C d0 := by exact eq_C_eval_of_vars_eq_empty hD_vars
      have hN_C : N = C n0 := by exact eq_C_eval_of_vars_eq_empty hN_vars
      have hd0_ne : d0 ≠ 0 := fun h0 ↦ hD_ne (by rw [hD_C, h0, map_zero])
      have hF_fac : F = U * (C d0 * X 3 + C n0) := by
        rw [hF_U, hD_C, hN_C]; simp only [emb12, aeval_C, MvPolynomial.algebraMap_eq]
      have hP_fac : P = (C d0 * X 7 + C n0) *
          ((X 1 - X 3) * (X 4 - X 5) * aeval ![X 0, X 2, X 6, X 7] U -
           (X 2 - X 3) * (X 4 - X 6) * aeval ![X 0, X 1, X 5, X 7] U) := by
        rw [hP, hF_fac]
        simp only [map_mul, map_add, aeval_C, aeval_X, MvPolynomial.algebraMap_eq, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
        ring
      rcases hirr.isUnit_or_isUnit hP_fac with hUu | hVu
      · obtain ⟨c, hc⟩ := isUnit_eq_C' hUu
        have h1 := congrArg (MvPolynomial.eval (fun _ ↦ (1 : K))) hc
        have h0 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) hc
        simp only [map_add, map_mul, eval_C, eval_X] at h1 h0
        exact hd0_ne (by linear_combination h1 - h0)
      · obtain ⟨c, hc⟩ := isUnit_eq_C' hVu
        rw [hc] at hP_fac
        have h0P : (0 : Fin 8) ∉ P.vars := by
          rw [hP_fac]; intro h0
          rcases Finset.mem_union.mp (vars_mul _ _ h0) with ha | hb
          · rcases Finset.mem_union.mp (vars_add_subset _ _ ha) with h1 | h2
            · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h1a | h1b
              · simp [vars_C] at h1a
              · simp at h1b
            · simp [vars_C] at h2
          · simp [vars_C] at hb
        exact h0P (by rw [hvars]; exact mem_univ 0)

end

end IntegrableSystems.CubeType.O2DirectPhase3
