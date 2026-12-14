module

public import IntegrableSystems.Classification.CubeTypeO2Thm5Statement
public import IntegrableSystems.Classification.CubeTypeO2ProdMerge
public import IntegrableSystems.Classification.CubeTypeU0R2
public import IntegrableSystems.Classification.CubeTypeFirstOrder
public import IntegrableSystems.Classification.CubeTypeParityPencil

/-!
# Direct `IrrClass` transport helpers (no jet-tower or `ConjS` dependency)

Purely direct bridges to `IrrClass` for the four parity-rank-2 / zero-first-order-type families:
* `poleRich_u0AffPoly`: every full-support rank-one affine rule `u0AffPoly s p q r c` is pole-rich.
* `irrClass_of_u0AffPoly`, `irrClass_of_totalDegree_le_one`: every GA affine-linear rule of full
  support lies in `IrrClass`.
* `irrClass_of_complementary_binomial`: every GA complementary binomial
  `a ∏_{v ∈ S} X_v + b ∏_{v ∉ S} X_v` (`a, b ≠ 0`) lies in `IrrClass` (specifically the 7
  `agreeingIndices` or `∏ X_v − κ`).
* `irrClass_of_cubePull_const_of_poleRich`: if `R₀` is `PolyMA`, `PoleRich`, and in `IrrClass`,
  then `C c * cubePull R₀ (fun _ ↦ g)` (`c ≠ 0`, `gdet g ≠ 0`) lies in `IrrClass`.
* Direct specializations for common Möbius images of `u0AffPoly`, `binomialPoly`, `prodPoly`,
  and `sBKPγ`.

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open O2MainConditional O2ListGA O2ListPoleRich O2ListLevelTwist O2ProdMerge
open O2SepIrr O2Thm5Statement O2GuardQuotient O2SepLevelTwist MixedTwistedPole QuarticBinomials

noncomputable section

variable {K : Type*} [Field K]

/-! ## Pole-richness and `IrrClass` for `u0AffPoly` -/

private theorem eval_u0AffPoly (s p q r c : K) (f : Fin 8 → K) :
    evalP (u0AffPoly s p q r c) f =
      s * (f 0 + p * f 1 + q * f 2 + r * f 3 + p * q * f 4 + p * r * f 5 +
        q * r * f 6 + p * q * r * f 7) + c := by
  simp [evalP, u0AffPoly]

private theorem slope_u0AffPoly (s p q r c : K) (f : Fin 8 → K) :
    slope (evalP (u0AffPoly s p q r c)) f = s * p * q * r := by
  simp [slope, eval_u0AffPoly, update]
  ring

private theorem solve_u0AffPoly (s p q r c : K) (f : Fin 8 → K) :
    solve (evalP (u0AffPoly s p q r c)) f =
      -(s * (f 0 + p * f 1 + q * f 2 + r * f 3 + p * q * f 4 + p * r * f 5 +
        q * r * f 6) + c) / (s * p * q * r) := by
  rw [solve, slope_u0AffPoly, eval_u0AffPoly]
  simp [update]

private theorem exists_notMem_affine [Infinite K] (S : Finset K) (a b : K) (ha : a ≠ 0) :
    ∃ t : K, t ∉ S ∧ a * t + b ∉ S := by
  classical
  let bad : Finset K := S ∪ S.image (fun y ↦ (y - b) / a)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, fun h ↦ ht (mem_union_left _ h), fun h ↦ ht (mem_union_right _ ?_)⟩
  refine mem_image.mpr ⟨a * t + b, h, ?_⟩
  field_simp
  ring

/-- **Every full-support rank-one affine rule `u0AffPoly s p q r c` is pole-rich.** -/
theorem poleRich_u0AffPoly [Infinite K] {s p q r : K} (c : K) (hs : s ≠ 0) (hp : p ≠ 0)
    (hq : q ≠ 0) (hr : r ≠ 0) : PoleRich (evalP (u0AffPoly s p q r c)) := by
  classical
  intro S
  set Q := evalP (u0AffPoly s p q r c)
  have hspqr : s * p * q * r ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hs hp) hq) hr
  have hreg : ∀ v : Initial K, v.EightSlopeRegular Q := fun v ↦ by
    simp only [Initial.EightSlopeRegular, Initial.FacesSat, slope_u0AffPoly, Q]
    exact ⟨hspqr, hspqr, hspqr, hspqr, hspqr, hspqr, hspqr, hspqr⟩
  obtain ⟨t0, ht0⟩ := Infinite.exists_notMem_finset S
  set k : K := -(1 / p)
  have hk : k ≠ 0 := neg_ne_zero.mpr (div_ne_zero one_ne_zero hp)
  set c1 : K := -(s * (t0 + p * t0 + q * t0 + r * t0 + p * q * t0 + p * r * t0) + c) / (s * p * q * r)
  obtain ⟨x23, hx23S, hx123S⟩ := exists_notMem_affine S k c1 hk
  obtain ⟨x24, hx24S, hx124S⟩ := exists_notMem_affine S k c1 hk
  set c2 : K := -(s * (t0 + p * t0 + q * t0 + r * t0 + p * q * x23 + p * r * x24) + c) / (s * p * q * r)
  set x123 : K := k * x23 + c1
  set x124 : K := k * x24 + c1
  set cT1 : K := -(s * (t0 + p * t0 + q * t0 + r * t0 + p * q * x123 + p * r * x124) + c) / (s * p * q * r)
  set cT2 : K := -(s * (t0 + p * t0 + q * x23 + r * x24 + p * q * x123 + p * r * x124) + c) / (s * p * q * r)
  set cT3 : K := -(s * (t0 + p * t0 + q * x23 + p * q * x123) + c) / (s * p * q * r)
  set cT4 : K := -(s * (t0 + p * t0 + q * x24 + p * q * x124) + c) / (s * p * q * r)
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  set b3 : K := k * c2 + -(1 / q) * c1 + cT3
  set b4 : K := k * c2 + -(1 / q) * c1 + cT4
  let bad : Finset K :=
    S ∪ S.image (fun y ↦ (y - c1) / k) ∪ S.image (fun y ↦ (y - c2) / k) ∪
    S.image (fun y ↦ (y - (k * c1 + cT1)) / k ^ 2) ∪
    S.image (fun y ↦ (y - (k * c2 + cT2)) / k ^ 2) ∪
    S.image (fun y ↦ (y - b3) / k ^ 2) ∪
    S.image (fun y ↦ (y - b4) / k ^ 2)
  obtain ⟨x34, hx34⟩ := Infinite.exists_notMem_finset bad
  have not_in_aff : ∀ {a b : K} (ha : a ≠ 0),
      (∀ y ∈ S, (y - b) / a ≠ x34) → a * x34 + b ∉ S := by
    intro a b ha h hmem
    exact h (a * x34 + b) hmem (by field_simp; ring)
  have hx34S : x34 ∉ S := fun h ↦ hx34 (by simp [bad, h])
  have hx134S : k * x34 + c1 ∉ S := not_in_aff hk fun y hy heq ↦
    hx34 (by simp only [bad, mem_union, mem_image]; left; left; left; left; left; right; exact ⟨y, hy, heq⟩)
  have hx234S : k * x34 + c2 ∉ S := not_in_aff hk fun y hy heq ↦
    hx34 (by simp only [bad, mem_union, mem_image]; left; left; left; left; right; exact ⟨y, hy, heq⟩)
  have ht1S : k ^ 2 * x34 + (k * c1 + cT1) ∉ S := not_in_aff hk2 fun y hy heq ↦
    hx34 (by simp only [bad, mem_union, mem_image]; left; left; left; right; exact ⟨y, hy, heq⟩)
  have ht2S : k ^ 2 * x34 + (k * c2 + cT2) ∉ S := not_in_aff hk2 fun y hy heq ↦
    hx34 (by simp only [bad, mem_union, mem_image]; left; left; right; exact ⟨y, hy, heq⟩)
  have ht3S : k ^ 2 * x34 + b3 ∉ S := not_in_aff hk2 fun y hy heq ↦
    hx34 (by simp only [bad, mem_union, mem_image]; left; right; exact ⟨y, hy, heq⟩)
  have ht4S : k ^ 2 * x34 + b4 ∉ S := not_in_aff hk2 fun y hy heq ↦
    hx34 (by simp only [bad, mem_union, mem_image]; right; exact ⟨y, hy, heq⟩)
  let v : Initial K := ⟨t0, t0, t0, t0, t0, t0, t0, t0, x23, x24, x34⟩
  have hface_eval : ∀ a0 a1 a2 a3 a4 a5 a6 : K,
      solve Q (face a0 a1 a2 a3 a4 a5 a6) =
        -(s * (a0 + p * a1 + q * a2 + r * a3 + p * q * a4 + p * r * a5 + q * r * a6) + c) /
          (s * p * q * r) := fun a0 a1 a2 a3 a4 a5 a6 ↦ by
    simp only [Q, solve_u0AffPoly, face, Matrix.cons_val]
  have hv123 : v.x₁₂₃ Q = x123 := by
    simp only [Initial.x₁₂₃, Initial.faceLower₁₂₃, v, hface_eval, x123, k, c1]
    field_simp; ring
  have hv124 : v.x₁₂₄ Q = x124 := by
    simp only [Initial.x₁₂₄, Initial.faceLower₁₂₄, v, hface_eval, x124, k, c1]
    field_simp; ring
  have hv134 : v.x₁₃₄ Q = k * x34 + c1 := by
    simp only [Initial.x₁₃₄, Initial.faceLower₁₃₄, v, hface_eval, k, c1]
    field_simp; ring
  have hv234 : v.x₂₃₄ Q = k * x34 + c2 := by
    simp only [Initial.x₂₃₄, Initial.faceLower₂₃₄, v, hface_eval, k, c2]
    field_simp; ring
  have htop1 : v.top₁ Q = k ^ 2 * x34 + (k * c1 + cT1) := by
    simp only [Initial.top₁, Initial.faceUpper₁, hv123, hv124, hv134, v, hface_eval, k, cT1]
    field_simp; ring
  have htop2 : v.top₂ Q = k ^ 2 * x34 + (k * c2 + cT2) := by
    simp only [Initial.top₂, Initial.faceUpper₂, hv123, hv124, hv234, v, hface_eval, k, cT2]
    field_simp; ring
  have htop3 : v.top₃ Q = k ^ 2 * x34 + b3 := by
    simp only [Initial.top₃, Initial.faceUpper₃, hv123, hv134, hv234, v, hface_eval, k, b3, cT3]
    field_simp; ring
  have htop4 : v.top₄ Q = k ^ 2 * x34 + b4 := by
    simp only [Initial.top₄, Initial.faceUpper₄, hv124, hv134, hv234, v, hface_eval, k, b4, cT4]
    field_simp; ring
  refine ⟨v, hreg v, fun x hx ↦ ?_⟩
  simp only [Initial.poleValues, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ht0
  · exact ht0
  · exact ht0
  · exact ht0
  · exact ht0
  · exact ht0
  · exact ht0
  · exact ht0
  · exact hx23S
  · exact hx24S
  · exact hx34S
  · rwa [hv123]
  · rwa [hv124]
  · rwa [hv134]
  · rwa [hv234]
  · rwa [htop1]
  · rwa [htop2]
  · rwa [htop3]
  · rwa [htop4]

/-- **Every `u0AffPoly s p q r c` (`s, p, q, r ≠ 0`) lies in `IrrClass`.** -/
theorem irrClass_of_u0AffPoly [Infinite K] {s p q r : K} (c : K) (hs : s ≠ 0) (hp : p ≠ 0)
    (hq : q ≠ 0) (hr : r ≠ 0) : IrrClass (u0AffPoly s p q r c) := by
  by_cases hc : c = 0
  · subst hc
    refine ⟨.hom (.affine p q r), ⟨⟨hp, hq, hr⟩, Or.inr (Or.inr rfl)⟩, ?_⟩
    have hsm : U0DeclEquiv (evalP (u0AffPoly 1 p q r 0)) (evalP (u0AffPoly s p q r 0)) := by
      simpa only [mul_one, mul_zero] using u0DeclEquiv_u0AffPoly_smul hs 1 p q r 0
    exact Relation.EqvGen.symm _ _ hsm
  · by_cases hsum : (1 + p) * (1 + q) * (1 + r) = 0
    · refine ⟨.ess p q r, ⟨hp, hq, hr, hsum⟩, ?_⟩
      have hsc : s / c ≠ 0 := div_ne_zero hs hc
      have h1 := u0DeclEquiv_u0AffPoly_scale hsc one_ne_zero hp hq hr (1 : K)
      have h2 := u0DeclEquiv_u0AffPoly_smul hc (s / c * 1) p q r 1
      have h3 : u0AffPoly (c * (s / c * 1)) p q r (c * 1) = u0AffPoly s p q r c := by
        congr 1 <;> field_simp
      rw [h3] at h2
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ h1 h2)
    · refine ⟨.hom (.affine p q r), ⟨⟨hp, hq, hr⟩, Or.inr (Or.inr rfl)⟩, ?_⟩
      have hden : s * (1 + p) * (1 + q) * (1 + r) ≠ 0 := by
        have : s * (1 + p) * (1 + q) * (1 + r) = s * ((1 + p) * (1 + q) * (1 + r)) := by ring
        rw [this]; exact mul_ne_zero hs hsum
      set t : K := -c / (s * (1 + p) * (1 + q) * (1 + r))
      have h1 := u0DeclEquiv_u0AffPoly_transl hs hp hq hr c t
      have ht0 : c + t * s * (1 + p) * (1 + q) * (1 + r) = 0 := by
        simp only [t]
        have : -c / (s * (1 + p) * (1 + q) * (1 + r)) * s * (1 + p) * (1 + q) * (1 + r) =
            -c / (s * (1 + p) * (1 + q) * (1 + r)) * (s * (1 + p) * (1 + q) * (1 + r)) := by ring
        rw [this, div_mul_cancel₀ _ hden, add_neg_cancel]
      rw [ht0] at h1
      have h2 : U0DeclEquiv (evalP (u0AffPoly 1 p q r 0)) (evalP (u0AffPoly s p q r 0)) := by
        simpa only [mul_one, mul_zero] using u0DeclEquiv_u0AffPoly_smul hs 1 p q r 0
      exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)

/-- **Direct degree-1 classification**: every full-support GA polynomial of total degree `≤ 1`
lies in `IrrClass`. -/
theorem irrClass_of_totalDegree_le_one [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hd : P.totalDegree ≤ 1) (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P)) :
    IrrClass P := by
  have hMA : PolyMA P := fun v ↦ (degreeOf_le_totalDegree P v).trans hd
  have hirr : Irreducible P := (O2IrrFullList.irrFull_of_totalDegree_le_one hd hvars).1
  have hnf := (genericAgree_iff_u0QuadNF hirr hMA (hd.trans (by norm_num)) hvars).mp hGA
  obtain ⟨s₀, s₂, s₇, hsl, hbr⟩ := hnf
  have hno_s0 : s₀ = 0 := by
    have hdeg0 : (slopePoly P).totalDegree = 0 := by
      have he : slopePoly P = bsDiff 7 P := rfl
      by_cases h0 : slopePoly P = 0
      · rw [h0, totalDegree_zero]
      · have hle := totalDegree_bsDiff_add_one_le (affIn_of_polyMA hMA 7) (he ▸ h0)
        rw [← he] at hle; omega
    have hX0 := congrArg (fun q : MvPolynomial (Fin 8) K ↦ q.coeff (Finsupp.single 0 1)) hsl
    have hzero : (slopePoly P).coeff (Finsupp.single 0 1) = 0 := by
      by_contra hnz
      have hle := Finset.le_sup (f := fun m : Fin 8 →₀ ℕ ↦ m.sum fun _ e ↦ e) (mem_support_iff.mpr hnz)
      change (Finsupp.single (0 : Fin 8) 1).sum (fun _ e ↦ e) ≤ (slopePoly P).totalDegree at hle
      simp [hdeg0] at hle
    rw [hzero] at hX0
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      MvPolynomial.coeff_C] at hX0
    have h02 : Finsupp.single (0 : Fin 8) 1 ≠ Finsupp.single 2 1 := fun h ↦ by
      have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f 0) h; simp at this
    have h00 : Finsupp.single (0 : Fin 8) 1 ≠ 0 := fun h ↦ by
      have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f 0) h; simp at this
    simp [h02.symm, h00.symm] at hX0
    exact hX0.symm
  rcases hbr with ⟨-, -, -, -, hrk⟩ | ⟨-, hs₀, -, -, -⟩ | ⟨-, hs₀, -⟩
  · have hcoeff : ∀ i : Fin 8, P.coeff (Finsupp.single i 1) ≠ 0 := fun i ↦ by
      intro hc
      have hi : i ∈ P.vars := by rw [hvars]; exact mem_univ i
      obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support i).mp hi
      have hmi0 : m i ≠ 0 := Finsupp.mem_support_iff.mp hmi
      have hsum : m.sum (fun _ e ↦ e) ≤ 1 :=
        (Finset.le_sup (f := fun s : Fin 8 →₀ ℕ ↦ s.sum fun _ e ↦ e) hm).trans hd
      have hmi_pos : 1 ≤ m i := Nat.pos_of_ne_zero hmi0
      have hmeq : m = Finsupp.single i 1 := by
        ext j
        by_cases hj : j = i
        · subst hj
          have h1 : m j ≤ m.sum (fun _ e ↦ e) := by
            rw [Finsupp.sum]
            exact Finset.single_le_sum (f := fun a ↦ m a) (fun _ _ ↦ Nat.zero_le _) hmi
          simp; omega
        · by_contra hmj
          simp [hj] at hmj
          have hmj_pos : 1 ≤ m j := Nat.pos_of_ne_zero hmj
          have hsub : ({i, j} : Finset (Fin 8)) ⊆ m.support := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hmi
            · exact Finsupp.mem_support_iff.mpr hmj
          have h2 : m i + m j ≤ m.sum (fun _ e ↦ e) := by
            rw [Finsupp.sum]
            have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a ↦ m a) hsub
              (fun _ _ _ ↦ Nat.zero_le _)
            rwa [Finset.sum_pair (Ne.symm hj)] at this
          omega
      rw [hmeq] at hm
      exact mem_support_iff.mp hm hc
    obtain ⟨s, p, q, r, c, hs, hp, hq, hr, rfl⟩ :=
      u0Family_affine_iff.mp ⟨hd, hrk, hcoeff⟩
    exact irrClass_of_u0AffPoly c hs hp hq hr
  · exact absurd hno_s0 hs₀
  · exact absurd hno_s0 hs₀

/-! ## Common Möbius `IrrClass` transport via `PoleRich` -/

/-- **Common Möbius `IrrClass` transport**: if `R₀` is multi-affine, pole-rich, and in `IrrClass`,
then every nonzero multiple of every invertible common Möbius image of `R₀` lies in `IrrClass`. -/
theorem irrClass_of_cubePull_const_of_poleRich [Infinite K] {R₀ : MvPolynomial (Fin 8) K}
    (hMA : PolyMA R₀) (hPR : PoleRich (evalP R₀)) (hIrr : IrrClass R₀)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {c : K} (hc : c ≠ 0) :
    IrrClass (C c * cubePull R₀ (fun _ ↦ g)) := by
  obtain ⟨a, ha, hEq⟩ := hIrr
  obtain ⟨hE1, -⟩ := declared_cubePull_of_poleRich hMA hPR hg
  have hE2 := u0DeclEquiv_C_mul (polyMA_cubePull R₀ (fun _ ↦ g)) hc
  exact ⟨a, ha, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hE2)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hE1) hEq)⟩

theorem irrClass_of_cubePull_const_u0AffPoly [Infinite K] {s p q r : K} (c₀ : K)
    (hs : s ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {c : K} (hc : c ≠ 0) :
    IrrClass (C c * cubePull (u0AffPoly s p q r c₀) (fun _ ↦ g)) :=
  irrClass_of_cubePull_const_of_poleRich (polyMA_u0AffPoly s p q r c₀)
    (poleRich_u0AffPoly c₀ hs hp hq hr) (irrClass_of_u0AffPoly c₀ hs hp hq hr) hg hc

theorem irrClass_of_cubePull_const_binomialPoly [CharZero K] {i : Fin 35}
    (hi : i ∈ agreeingIndices) {κ : K} (hκ : κ ≠ 0)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {c : K} (hc : c ≠ 0) :
    IrrClass (C c * cubePull (binomialPoly i κ) (fun _ ↦ g)) := by
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact irrClass_of_cubePull_const_of_poleRich (polyMA_binomialPoly i κ)
    (poleRich_binomialPoly hi hκ) ⟨.binom i κ, ⟨hi, hκ⟩, Relation.EqvGen.refl _⟩ hg hc

theorem irrClass_of_cubePull_const_prodPoly [IsAlgClosed K] [CharZero K] {κ : K} (hκ : κ ≠ 0)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {c : K} (hc : c ≠ 0) :
    IrrClass (C c * cubePull (prodPoly κ) (fun _ ↦ g)) :=
  irrClass_of_cubePull_const_of_poleRich (polyMA_prodPoly κ)
    (by rw [evalP_prodPoly]; exact poleRich_prodModel hκ)
    ⟨.binom 15 1, ⟨by decide, one_ne_zero⟩, u0DeclEquiv_prodPoly_binom1237 hκ⟩ hg hc

theorem irrClass_of_cubePull_const_sBKPγ [IsAlgClosed K] [CharZero K] {γ : K × K × K × K}
    (hγ : gdet γ ≠ 0) {g : K × K × K × K} (hg : gdet g ≠ 0) {c : K} (hc : c ≠ 0) :
    IrrClass (C c * cubePull (sBKPγ γ) (fun _ ↦ g)) :=
  irrClass_of_cubePull_const_of_poleRich (polyMA_sBKPγ γ) (poleRich_sBKPγ hγ)
    ⟨.sbkp γ, hγ, Relation.EqvGen.refl _⟩ hg hc

/-! ## Direct classification of all 128 complementary binomials -/

/-- A complementary binomial `∏_{v ∈ S} X_v − κ ∏_{v ∉ S} X_v`. -/
def compBinom (S : Finset (Fin 8)) (κ : K) : MvPolynomial (Fin 8) K :=
  (∏ v ∈ S, X v) - C κ * (∏ v ∈ Sᶜ, X v)

theorem polyMA_compBinom (S : Finset (Fin 8)) (κ : K) : PolyMA (compBinom S κ) := fun v ↦ by
  refine (degreeOf_sub_le v _ _).trans (max_le ?_ ((degreeOf_C_mul_le _ v _).trans ?_))
  · refine (degreeOf_prod_le v S _).trans ?_
    by_cases hv : v ∈ S
    · rw [Finset.sum_eq_single v]
      · simp []
      · intro b _ hbv; simp [degreeOf_X, Ne.symm hbv]
      · intro h; exact absurd hv h
    · rw [Finset.sum_eq_zero fun b hb ↦ by
        simp [degreeOf_X, show v ≠ b from fun h ↦ hv (h ▸ hb)]]; exact Nat.zero_le _
  · refine (degreeOf_prod_le v Sᶜ _).trans ?_
    by_cases hv : v ∈ Sᶜ
    · rw [Finset.sum_eq_single v]
      · simp []
      · intro b _ hbv; simp [degreeOf_X, Ne.symm hbv]
      · intro h; exact absurd hv h
    · rw [Finset.sum_eq_zero fun b hb ↦ by
        simp [degreeOf_X, show v ≠ b from fun h ↦ hv (h ▸ hb)]]; exact Nat.zero_le _

/-- Sign vector of a subset `S ⊆ Fin 8`: `+1` on `S`, `−1` off `S`. -/
private def sgn (S : Finset (Fin 8)) (v : Fin 8) : ℤ := if v ∈ S then 1 else -1

private theorem zpow_finset_sum {ι : Type*} [DecidableEq ι] {a : K} (ha : a ≠ 0) (s : Finset ι)
    (f : ι → ℤ) : a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, zpow_add₀ ha, ih, Finset.prod_insert hx]

private theorem solve_compBinom {S : Finset (Fin 8)} (h7 : (7 : Fin 8) ∈ S) {κ : K}
    {f : Fin 8 → K} :
    solve (evalP (compBinom S κ)) f =
      κ * (∏ v ∈ Sᶜ, f v) / (∏ v ∈ S.erase 7, f v) := by
  have h7c : (7 : Fin 8) ∉ Sᶜ := by simp [h7]
  have hne7 : ∀ v ∈ Sᶜ, v ≠ 7 := fun v hv h ↦ h7c (by rwa [← h])
  have hsl : slope (evalP (compBinom S κ)) f = ∏ v ∈ S.erase 7, f v := by
    simp only [slope, evalP, compBinom, map_sub, map_mul, map_prod, eval_X, eval_C]
    have hprod1 : ∏ v ∈ S, update f 7 1 v = ∏ v ∈ S.erase 7, f v := by
      rw [← Finset.mul_prod_erase S _ h7, update_self, one_mul]
      exact Finset.prod_congr rfl fun v hv ↦ update_of_ne (Finset.ne_of_mem_erase hv) _ _
    have hprod0 : ∏ v ∈ S, update f 7 0 v = 0 :=
      Finset.prod_eq_zero h7 (update_self _ _ _)
    have hc1 : ∏ v ∈ Sᶜ, update f 7 1 v = ∏ v ∈ Sᶜ, f v :=
      Finset.prod_congr rfl fun v hv ↦ update_of_ne (hne7 v hv) _ _
    have hc0 : ∏ v ∈ Sᶜ, update f 7 0 v = ∏ v ∈ Sᶜ, f v :=
      Finset.prod_congr rfl fun v hv ↦ update_of_ne (hne7 v hv) _ _
    rw [hprod1, hprod0, hc1, hc0]
    ring
  rw [solve, hsl]
  simp only [evalP, compBinom, map_sub, map_mul, map_prod, eval_X, eval_C]
  have hprod0 : ∏ v ∈ S, update f 7 0 v = 0 := Finset.prod_eq_zero h7 (update_self _ _ _)
  have hc0 : ∏ v ∈ Sᶜ, update f 7 0 v = ∏ v ∈ Sᶜ, f v :=
    Finset.prod_congr rfl fun v hv ↦ update_of_ne (hne7 v hv) _ _
  rw [hprod0, hc0]
  ring

private theorem solve_compBinom_zpow {S : Finset (Fin 8)} (h7 : (7 : Fin 8) ∈ S) {κ : K}
    {f : Fin 8 → K} :
    solve (evalP (compBinom S κ)) f =
      κ * ∏ v ∈ (Finset.univ.erase 7 : Finset (Fin 8)), f v ^ (-sgn S v) := by
  rw [solve_compBinom h7]
  have hdisj : Disjoint (S.erase 7) Sᶜ := Finset.disjoint_left.mpr fun v hv1 hv2 ↦
    (Finset.mem_compl.mp hv2) (Finset.mem_of_mem_erase hv1)
  have hunion : S.erase 7 ∪ Sᶜ = Finset.univ.erase 7 := by
    ext v; simp only [mem_union, mem_erase, mem_compl, mem_univ, and_true]
    by_cases hv : v = 7
    · subst hv; simp [h7]
    · simp [hv, em]
  rw [← hunion, Finset.prod_union hdisj]
  have h1 : ∏ v ∈ S.erase 7, f v ^ (-sgn S v) = (∏ v ∈ S.erase 7, f v)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun v hv ↦ by simp [sgn, Finset.mem_of_mem_erase hv]
  have h2 : ∏ v ∈ Sᶜ, f v ^ (-sgn S v) = ∏ v ∈ Sᶜ, f v :=
    Finset.prod_congr rfl fun v hv ↦ by simp [sgn, Finset.mem_compl.mp hv]
  rw [h1, h2, div_eq_mul_inv, mul_assoc, mul_comm (∏ v ∈ Sᶜ, f v)]

private def lowerExp (S : Finset (Fin 8)) (ℓ : Fin 4) (idx : Fin 12) : ℤ :=
  if idx = 0 then 1
  else
    let z : Fin 11 := ⟨idx.val - 1, by omega⟩
    ∑ s ∈ (Finset.univ.erase 7 : Finset (Fin 8)),
      if faceMap ℓ s = z then -sgn S s else 0

private def upperExp (S : Finset (Fin 8)) (u : Fin 4) (idx : Fin 12) : ℤ :=
  (if idx = 0 then 1 else
    let z : Fin 11 := ⟨idx.val - 1, by omega⟩
    ∑ s : Fin 4, if upperRaw u s = z then -sgn S ⟨s.val, by omega⟩ else 0) +
  ∑ k : Fin 3, (-sgn S ⟨4 + k.val, by omega⟩) * lowerExp S (upperLow u k) idx

private theorem zpow_eval_pow (a : K) (n m : ℤ) : (a ^ n) ^ m = a ^ (n * m) :=
  (zpow_mul a n m).symm

/-- On nonzero data `v`, the `u`-th top of `compBinom S κ` equals `κ^{E_0} * ∏ z_i^{E_{i+1}}`. -/
private theorem top_compBinom_zpow {S : Finset (Fin 8)} (h7 : (7 : Fin 8) ∈ S) {κ : K}
    (hκ : κ ≠ 0) {v : Initial K} (hv : v.AllNonzero) (u : Fin 4) :
    let coords : Fin 11 → K := ![v.x, v.x₁, v.x₂, v.x₃, v.x₄, v.x₁₂, v.x₁₃, v.x₁₄, v.x₂₃, v.x₂₄, v.x₃₄]
    (![v.top₁ (evalP (compBinom S κ)), v.top₂ (evalP (compBinom S κ)),
      v.top₃ (evalP (compBinom S κ)), v.top₄ (evalP (compBinom S κ))] u) =
      κ ^ (upperExp S u 0) * ∏ i : Fin 11, coords i ^ (upperExp S u ⟨i.val + 1, by omega⟩) := by
  intro coords
  have hc : ∀ i : Fin 11, coords i ≠ 0 := by
    intro i; fin_cases i <;> simp only [coords]
    · exact hv.1
    · exact hv.2.1
    · exact hv.2.2.1
    · exact hv.2.2.2.1
    · exact hv.2.2.2.2.1
    · exact hv.2.2.2.2.2.1
    · exact hv.2.2.2.2.2.2.1
    · exact hv.2.2.2.2.2.2.2.1
    · exact hv.2.2.2.2.2.2.2.2.1
    · exact hv.2.2.2.2.2.2.2.2.2.1
    · exact hv.2.2.2.2.2.2.2.2.2.2
  have hlow : ∀ ℓ : Fin 4,
      (![v.x₁₂₃ (evalP (compBinom S κ)), v.x₁₂₄ (evalP (compBinom S κ)),
        v.x₁₃₄ (evalP (compBinom S κ)), v.x₂₃₄ (evalP (compBinom S κ))] ℓ) =
      κ ^ (lowerExp S ℓ 0) * ∏ i : Fin 11, coords i ^ (lowerExp S ℓ ⟨i.val + 1, by omega⟩) := by
    intro ℓ
    have hface : ∀ s : Fin 8, s ≠ 7 → v.lowerFace ℓ s = coords (faceMap ℓ s) := by
      intro s hs
      fin_cases ℓ <;> fin_cases s <;> first | exact (hs rfl).elim | rfl
    have hsolve : (![v.x₁₂₃ (evalP (compBinom S κ)), v.x₁₂₄ (evalP (compBinom S κ)),
        v.x₁₃₄ (evalP (compBinom S κ)), v.x₂₃₄ (evalP (compBinom S κ))] ℓ) =
        solve (evalP (compBinom S κ)) (v.lowerFace ℓ) := by
      fin_cases ℓ <;> rfl
    rw [hsolve, solve_compBinom_zpow h7]
    have h0 : lowerExp S ℓ 0 = 1 := rfl
    rw [h0, zpow_one]
    congr 1
    have hprod_s : ∏ s ∈ (Finset.univ.erase 7 : Finset (Fin 8)), v.lowerFace ℓ s ^ (-sgn S s) =
        ∏ s ∈ (Finset.univ.erase 7 : Finset (Fin 8)), coords (faceMap ℓ s) ^ (-sgn S s) :=
      Finset.prod_congr rfl fun s hs ↦ by rw [hface s (Finset.ne_of_mem_erase hs)]
    rw [hprod_s]
    have hfib : ∀ i : Fin 11, coords i ^ (lowerExp S ℓ ⟨i.val + 1, by omega⟩) =
        ∏ s ∈ (Finset.univ.erase 7 : Finset (Fin 8)),
          coords i ^ (if faceMap ℓ s = i then -sgn S s else 0) := by
      intro i
      have hle : lowerExp S ℓ ⟨i.val + 1, by omega⟩ =
          ∑ s ∈ (Finset.univ.erase 7 : Finset (Fin 8)),
            if faceMap ℓ s = i then -sgn S s else 0 := by
        unfold lowerExp
        have hne0 : (⟨i.val + 1, by omega⟩ : Fin 12) ≠ 0 := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_right hne0]
        rfl
      rw [hle, zpow_finset_sum (hc i)]
    simp_rw [hfib]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [Finset.prod_eq_single (faceMap ℓ s)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (mem_univ _) h
  have hup_solve : (![v.top₁ (evalP (compBinom S κ)), v.top₂ (evalP (compBinom S κ)),
      v.top₃ (evalP (compBinom S κ)), v.top₄ (evalP (compBinom S κ))] u) =
      solve (evalP (compBinom S κ)) (v.upperFace (evalP (compBinom S κ)) u) := by
    fin_cases u <;> rfl
  have hup_raw : ∀ s : Fin 4,
      v.upperFace (evalP (compBinom S κ)) u ⟨s.val, by omega⟩ = coords (upperRaw u s) := by
    intro s; fin_cases u <;> fin_cases s <;> rfl
  have hup_low : ∀ k : Fin 3,
      v.upperFace (evalP (compBinom S κ)) u ⟨4 + k.val, by omega⟩ =
        (![v.x₁₂₃ (evalP (compBinom S κ)), v.x₁₂₄ (evalP (compBinom S κ)),
          v.x₁₃₄ (evalP (compBinom S κ)), v.x₂₃₄ (evalP (compBinom S κ))] (upperLow u k)) := by
    intro k; fin_cases u <;> fin_cases k <;> rfl
  rw [hup_solve, solve_compBinom_zpow h7]
  have hprod_erase7 : ∀ f : Fin 8 → K,
      ∏ s ∈ (Finset.univ.erase 7 : Finset (Fin 8)), f s =
        (f 0 * f 1 * f 2 * f 3) * (f 4 * f 5 * f 6) := by
    intro f
    have he : Finset.univ.erase (7 : Fin 8) = {0, 1, 2, 3, 4, 5, 6} := by decide
    rw [he]
    have h0 : (0 : Fin 8) ∉ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) := by decide
    have h1 : (1 : Fin 8) ∉ ({2, 3, 4, 5, 6} : Finset (Fin 8)) := by decide
    have h2 : (2 : Fin 8) ∉ ({3, 4, 5, 6} : Finset (Fin 8)) := by decide
    have h3 : (3 : Fin 8) ∉ ({4, 5, 6} : Finset (Fin 8)) := by decide
    have h4 : (4 : Fin 8) ∉ ({5, 6} : Finset (Fin 8)) := by decide
    have h5 : (5 : Fin 8) ∉ ({6} : Finset (Fin 8)) := by decide
    rw [Finset.prod_insert h0, Finset.prod_insert h1, Finset.prod_insert h2,
      Finset.prod_insert h3, Finset.prod_insert h4, Finset.prod_insert h5, Finset.prod_singleton]
    ring
  have hsplit : ∏ s ∈ (Finset.univ.erase 7 : Finset (Fin 8)),
      v.upperFace (evalP (compBinom S κ)) u s ^ (-sgn S s) =
      (∏ s : Fin 4, coords (upperRaw u s) ^ (-sgn S ⟨s.val, by omega⟩)) *
      (∏ k : Fin 3, (![v.x₁₂₃ (evalP (compBinom S κ)), v.x₁₂₄ (evalP (compBinom S κ)),
        v.x₁₃₄ (evalP (compBinom S κ)), v.x₂₃₄ (evalP (compBinom S κ))] (upperLow u k)) ^
        (-sgn S ⟨4 + k.val, by omega⟩)) := by
    simp_rw [← hup_raw, ← hup_low]
    rw [hprod_erase7, Fin.prod_univ_four, Fin.prod_univ_three]
    rfl
  rw [hsplit]
  simp_rw [hlow, mul_zpow, ← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_comm]
  have hκ_exp : κ * ∏ k : Fin 3, κ ^ (lowerExp S (upperLow u k) 0 * -sgn S ⟨4 + k.val, by omega⟩) =
      κ ^ (upperExp S u 0) := by
    rw [← zpow_finset_sum hκ]
    have : κ * κ ^ (∑ k : Fin 3, lowerExp S (upperLow u k) 0 * -sgn S ⟨4 + k.val, by omega⟩) =
        κ ^ (1 + ∑ k : Fin 3, (-sgn S ⟨4 + k.val, by omega⟩) * lowerExp S (upperLow u k) 0) := by
      rw [zpow_add₀ hκ, zpow_one]
      congr 2
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    exact this
  have hraw_exp : ∏ s : Fin 4, coords (upperRaw u s) ^ (-sgn S ⟨s.val, by omega⟩) =
      ∏ i : Fin 11, coords i ^ (∑ s : Fin 4, if upperRaw u s = i then -sgn S ⟨s.val, by omega⟩ else 0) := by
    have : ∀ i : Fin 11, coords i ^ (∑ s : Fin 4, if upperRaw u s = i then -sgn S ⟨s.val, by omega⟩ else 0) =
        ∏ s : Fin 4, coords i ^ (if upperRaw u s = i then -sgn S ⟨s.val, by omega⟩ else 0) := fun i ↦
      zpow_finset_sum (hc i) _ _
    simp_rw [this]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [Finset.prod_eq_single (upperRaw u s)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (mem_univ _) h
  calc κ * ((∏ s : Fin 4, coords (upperRaw u s) ^ (-sgn S ⟨s.val, by omega⟩)) *
        ((∏ k : Fin 3, κ ^ (lowerExp S (upperLow u k) 0 * -sgn S ⟨4 + k.val, by omega⟩)) *
          ∏ i : Fin 11, ∏ k : Fin 3,
            coords i ^ (lowerExp S (upperLow u k) ⟨i.val + 1, by omega⟩ *
              -sgn S ⟨4 + k.val, by omega⟩)))
      = (κ * ∏ k : Fin 3, κ ^ (lowerExp S (upperLow u k) 0 * -sgn S ⟨4 + k.val, by omega⟩)) *
        ((∏ s : Fin 4, coords (upperRaw u s) ^ (-sgn S ⟨s.val, by omega⟩)) *
          ∏ i : Fin 11, ∏ k : Fin 3,
            coords i ^ (lowerExp S (upperLow u k) ⟨i.val + 1, by omega⟩ *
              -sgn S ⟨4 + k.val, by omega⟩)) := by ring
    _ = κ ^ (upperExp S u 0) *
        ∏ i : Fin 11, coords i ^ (upperExp S u ⟨i.val + 1, by omega⟩) := by
        rw [hκ_exp, hraw_exp, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← zpow_finset_sum (hc i), ← zpow_add₀ (hc i)]
        congr 1
        have hne0 : (⟨i.val + 1, by omega⟩ : Fin 12) ≠ 0 := fun h ↦ by
          have := congrArg Fin.val h; simp at this
        have hsub : (⟨(⟨i.val + 1, by omega⟩ : Fin 12).val - 1, by omega⟩ : Fin 11) = i := by
          ext; simp
        rw [upperExp, ite_eq_right hne0, hsub]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Fast closed-form sign characterization of the 8 agreeing subsets `S` with `7 ∈ S`:
uses only the 4 equations `(1,1), (2,5), (1,6), (1,7)`, fixing `e0, e1, e2, e3` from `(e4, e5, e6)`
in 8 instantaneous cases. -/
private theorem agreeing_subset_of_upperExp (S : Finset (Fin 8)) (h7 : (7 : Fin 8) ∈ S)
    (hexp : ∀ u : Fin 4, ∀ idx : Fin 11, upperExp S u ⟨idx.val + 1, by omega⟩ =
      upperExp S 0 ⟨idx.val + 1, by omega⟩) :
    S = Finset.univ ∨ ∃ i ∈ agreeingIndices, support i = S := by
  have h11 := hexp 1 1  -- e0 = e1 * e6
  have h25 := hexp 2 5  -- e1 = e4 * e5
  have h16 := hexp 1 6  -- e2 = e4 * e6
  have h17 := hexp 1 7  -- e3 = e5 * e6
  simp only [upperExp, lowerExp, upperRaw, upperLow, faceMap, Fin.sum_univ_three, Fin.sum_univ_four,
    Finset.sum_erase_eq_sub, Finset.mem_univ, Fin.sum_univ_eight] at h11 h25 h16 h17
  norm_num at h11 h25 h16 h17
  set e0 := sgn S 0; set e1 := sgn S 1; set e2 := sgn S 2; set e3 := sgn S 3
  set e4 := sgn S 4; set e5 := sgn S 5; set e6 := sgn S 6
  have he : ∀ v : Fin 8, sgn S v = 1 ∨ sgn S v = -1 := fun v ↦ by
    unfold sgn; split_ifs <;> simp
  have hsgn_iff : ∀ v : Fin 8, (sgn S v = 1 ↔ v ∈ S) ∧ (sgn S v = -1 ↔ v ∉ S) := fun v ↦ by
    unfold sgn; split_ifs with h <;> simp [h]
  have mk_mem : ∀ v : Fin 8, sgn S v = 1 → v ∈ S := fun v h ↦ (hsgn_iff v).1.mp h
  have mk_nmem : ∀ v : Fin 8, sgn S v = -1 → v ∉ S := fun v h ↦ (hsgn_iff v).2.mp h
  have eq1 : e1 = e4 * e5 := by linear_combination h25
  have eq2 : e2 = e4 * e6 := by linear_combination h16
  have eq3 : e3 = e5 * e6 := by linear_combination h17
  have eq0 : e0 = e1 * e6 := by linear_combination h11
  have he4 : e4 = 1 ∨ e4 = -1 := he 4
  have he5 : e5 = 1 ∨ e5 = -1 := he 5
  have he6 : e6 = 1 ∨ e6 = -1 := he 6
  rcases he4 with h4 | h4 <;> rcases he5 with h5 | h5 <;> rcases he6 with h6 | h6
  · have h1 : e1 = 1 := by rw [eq1, h4, h5]; norm_num
    have h2 : e2 = 1 := by rw [eq2, h4, h6]; norm_num
    have h3 : e3 = 1 := by rw [eq3, h5, h6]; norm_num
    have h0 : e0 = 1 := by rw [eq0, h1, h6]; norm_num
    left; ext v; fin_cases v <;> simp [mk_mem _ h0, mk_mem _ h1, mk_mem _ h2, mk_mem _ h3, mk_mem _ h4, mk_mem _ h5, mk_mem _ h6, h7]
  · have h1 : e1 = 1 := by rw [eq1, h4, h5]; norm_num
    have h2 : e2 = -1 := by rw [eq2, h4, h6]; norm_num
    have h3 : e3 = -1 := by rw [eq3, h5, h6]; norm_num
    have h0 : e0 = -1 := by rw [eq0, h1, h6]; norm_num
    right; refine ⟨22, by decide, ?_⟩
    rw [show QuarticBinomials.support 22 = {1, 4, 5, 7} by decide]
    ext v; fin_cases v <;> simp [mk_nmem _ h0, mk_mem _ h1, mk_nmem _ h2, mk_nmem _ h3, mk_mem _ h4, mk_mem _ h5, mk_nmem _ h6, h7]
  · have h1 : e1 = -1 := by rw [eq1, h4, h5]; norm_num
    have h2 : e2 = 1 := by rw [eq2, h4, h6]; norm_num
    have h3 : e3 = -1 := by rw [eq3, h5, h6]; norm_num
    have h0 : e0 = -1 := by rw [eq0, h1, h6]; norm_num
    right; refine ⟨29, by decide, ?_⟩
    rw [show QuarticBinomials.support 29 = {2, 4, 6, 7} by decide]
    ext v; fin_cases v <;> simp [mk_nmem _ h0, mk_nmem _ h1, mk_mem _ h2, mk_nmem _ h3, mk_mem _ h4, mk_nmem _ h5, mk_mem _ h6, h7]
  · have h1 : e1 = -1 := by rw [eq1, h4, h5]; norm_num
    have h2 : e2 = -1 := by rw [eq2, h4, h6]; norm_num
    have h3 : e3 = 1 := by rw [eq3, h5, h6]; norm_num
    have h0 : e0 = 1 := by rw [eq0, h1, h6]; norm_num
    right; refine ⟨9, by decide, ?_⟩
    rw [show QuarticBinomials.support 9 = {0, 3, 4, 7} by decide]
    ext v; fin_cases v <;> simp [mk_mem _ h0, mk_nmem _ h1, mk_nmem _ h2, mk_mem _ h3, mk_mem _ h4, mk_nmem _ h5, mk_nmem _ h6, h7]
  · have h1 : e1 = -1 := by rw [eq1, h4, h5]; norm_num
    have h2 : e2 = -1 := by rw [eq2, h4, h6]; norm_num
    have h3 : e3 = 1 := by rw [eq3, h5, h6]; norm_num
    have h0 : e0 = -1 := by rw [eq0, h1, h6]; norm_num
    right; refine ⟨33, by decide, ?_⟩
    rw [show QuarticBinomials.support 33 = {3, 5, 6, 7} by decide]
    ext v; fin_cases v <;> simp [mk_nmem _ h0, mk_nmem _ h1, mk_nmem _ h2, mk_mem _ h3, mk_nmem _ h4, mk_mem _ h5, mk_mem _ h6, h7]
  · have h1 : e1 = -1 := by rw [eq1, h4, h5]; norm_num
    have h2 : e2 = 1 := by rw [eq2, h4, h6]; norm_num
    have h3 : e3 = -1 := by rw [eq3, h5, h6]; norm_num
    have h0 : e0 = 1 := by rw [eq0, h1, h6]; norm_num
    right; refine ⟨7, by decide, ?_⟩
    rw [show QuarticBinomials.support 7 = {0, 2, 5, 7} by decide]
    ext v; fin_cases v <;> simp [mk_mem _ h0, mk_nmem _ h1, mk_mem _ h2, mk_nmem _ h3, mk_nmem _ h4, mk_mem _ h5, mk_nmem _ h6, h7]
  · have h1 : e1 = 1 := by rw [eq1, h4, h5]; norm_num
    have h2 : e2 = -1 := by rw [eq2, h4, h6]; norm_num
    have h3 : e3 = -1 := by rw [eq3, h5, h6]; norm_num
    have h0 : e0 = 1 := by rw [eq0, h1, h6]; norm_num
    right; refine ⟨4, by decide, ?_⟩
    rw [show QuarticBinomials.support 4 = {0, 1, 6, 7} by decide]
    ext v; fin_cases v <;> simp [mk_mem _ h0, mk_mem _ h1, mk_nmem _ h2, mk_nmem _ h3, mk_nmem _ h4, mk_nmem _ h5, mk_mem _ h6, h7]
  · have h1 : e1 = 1 := by rw [eq1, h4, h5]; norm_num
    have h2 : e2 = 1 := by rw [eq2, h4, h6]; norm_num
    have h3 : e3 = 1 := by rw [eq3, h5, h6]; norm_num
    have h0 : e0 = -1 := by rw [eq0, h1, h6]; norm_num
    right; refine ⟨15, by decide, ?_⟩
    rw [show QuarticBinomials.support 15 = {1, 2, 3, 7} by decide]
    ext v; fin_cases v <;> simp [mk_nmem _ h0, mk_mem _ h1, mk_mem _ h2, mk_mem _ h3, mk_nmem _ h4, mk_nmem _ h5, mk_nmem _ h6, h7]

/-- **Classification of all 128 complementary binomials**: if `compBinom S κ` (`7 ∈ S`, `κ ≠ 0`)
is GA over an algebraically closed field of characteristic zero, then it is either `prodPoly κ` or
one of the 7 `agreeingIndices` quartic binomials, hence lies in `IrrClass`. -/
theorem irrClass_of_compBinom [IsAlgClosed K] [CharZero K] {S : Finset (Fin 8)}
    (h7 : (7 : Fin 8) ∈ S) {κ : K} (hκ : κ ≠ 0) (hGA : GenericAgree (evalP (compBinom S κ))) :
    IrrClass (compBinom S κ) := by
  classical
  have _ : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨G, hG0, hG⟩ := hGA
  have hexp : ∀ u : Fin 4, ∀ idx : Fin 11,
      upperExp S u ⟨idx.val + 1, by omega⟩ = upperExp S 0 ⟨idx.val + 1, by omega⟩ := by
    intro u idx
    by_contra hne
    let Pbad : MvPolynomial (Fin 11) K := G * ∏ i : Fin 11, X i
    have hPbad : Pbad ≠ 0 := mul_ne_zero hG0 (Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_ne_zero i)
    obtain ⟨z, hz⟩ : ∃ z : Fin 11 → K, eval z Pbad ≠ 0 := by
      by_contra h; push Not at h; exact hPbad (MvPolynomial.funext h)
    rw [map_mul, map_prod] at hz
    have hznz : ∀ i : Fin 11, z i ≠ 0 := fun i ↦ by
      have := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz)) i (mem_univ i)
      simpa using this
    let gpoly : Polynomial K :=
      MvPolynomial.aeval (fun i ↦ if i = idx then Polynomial.C (z idx) * Polynomial.X else Polynomial.C (z i)) G
    have hg_eval_gen : ∀ (Q : MvPolynomial (Fin 11) K) (r : K),
        (MvPolynomial.aeval (fun i ↦ if i = idx then Polynomial.C (z idx) * Polynomial.X else Polynomial.C (z i)) Q).eval r =
          eval (update z idx (r * z idx)) Q := by
      intro Q r
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
      | mul_X p i ih =>
        simp only [map_mul, aeval_X, eval_X, Polynomial.eval_mul, ih]
        split_ifs with hi
        · subst hi; simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, update_self]; ring
        · simp [update_of_ne hi]
    have hg_eval : ∀ r : K, gpoly.eval r = eval (update z idx (r * z idx)) G := hg_eval_gen G
    have hg1 : gpoly.eval 1 ≠ 0 := by
      rw [hg_eval 1]
      have : update z idx (1 * z idx) = z := by rw [one_mul, update_eq_self]
      rw [this]; exact left_ne_zero_of_mul hz
    have hg0 : gpoly ≠ 0 := fun h ↦ hg1 (by rw [h]; simp)
    set d : ℤ := upperExp S u ⟨idx.val + 1, by omega⟩ - upperExp S 0 ⟨idx.val + 1, by omega⟩
    have hd : d ≠ 0 := sub_ne_zero.mpr hne
    let p_pow : Polynomial K := Polynomial.X ^ d.natAbs - Polynomial.C 1
    have hp_pow : p_pow ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      simp only [p_pow] at hdeg
      rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
      exact Int.natAbs_ne_zero.mpr hd hdeg
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      (insert (0 : K) (gpoly.roots.toFinset ∪ p_pow.roots.toFinset))
    have ht0 : t ≠ 0 := fun h ↦ ht (mem_insert.mpr (Or.inl h))
    have hgt : gpoly.eval t ≠ 0 := fun h ↦ ht (mem_insert.mpr (Or.inr (mem_union_left _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg0).mpr h)))))
    have htd : t ^ d ≠ 1 := by
      intro heq
      apply ht (mem_insert.mpr (Or.inr (mem_union_right _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_pow).mpr ?_)))))
      simp only [p_pow, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      rcases Int.natAbs_eq d with hpos | hneg
      · have h1 : t ^ d.natAbs = t ^ d := by rw [← zpow_natCast, ← hpos]
        rw [h1, heq, sub_self]
      · have h1 : (t ^ d.natAbs)⁻¹ = t ^ d := by
          rw [← zpow_natCast, ← zpow_neg, ← hneg]
        have h2 : t ^ d.natAbs = 1 := by rw [← inv_inv (t ^ d.natAbs), h1, heq, inv_one]
        rw [h2, sub_self]
    let z' : Fin 11 → K := update z idx (t * z idx)
    have hz'G : eval z' G ≠ 0 := by rwa [← hg_eval t]
    have hv1 : (initialOfCoords z).AllNonzero :=
      ⟨hznz 0, hznz 1, hznz 2, hznz 3, hznz 4, hznz 5, hznz 6, hznz 7, hznz 8, hznz 9, hznz 10⟩
    have hz'nz : ∀ i : Fin 11, z' i ≠ 0 := fun i ↦ by
      by_cases hi : i = idx
      · subst hi; simp [z', mul_ne_zero ht0 (hznz i)]
      · simp [z', update_of_ne hi, hznz i]
    have hv2 : (initialOfCoords z').AllNonzero :=
      ⟨hz'nz 0, hz'nz 1, hz'nz 2, hz'nz 3, hz'nz 4, hz'nz 5, hz'nz 6, hz'nz 7, hz'nz 8, hz'nz 9, hz'nz 10⟩
    have hag1 := (hG z (left_ne_zero_of_mul hz)).2
    have hag2 := (hG z' hz'G).2
    have htop_eq1 : (![(initialOfCoords z).top₁ (evalP (compBinom S κ)),
        (initialOfCoords z).top₂ (evalP (compBinom S κ)),
        (initialOfCoords z).top₃ (evalP (compBinom S κ)),
        (initialOfCoords z).top₄ (evalP (compBinom S κ))] u) =
        (![(initialOfCoords z).top₁ (evalP (compBinom S κ)),
        (initialOfCoords z).top₂ (evalP (compBinom S κ)),
        (initialOfCoords z).top₃ (evalP (compBinom S κ)),
        (initialOfCoords z).top₄ (evalP (compBinom S κ))] 0) := by
      fin_cases u
      · rfl
      · exact hag1.1.symm
      · exact hag1.2.1.symm
      · exact hag1.2.2.symm
    have htop_eq2 : (![(initialOfCoords z').top₁ (evalP (compBinom S κ)),
        (initialOfCoords z').top₂ (evalP (compBinom S κ)),
        (initialOfCoords z').top₃ (evalP (compBinom S κ)),
        (initialOfCoords z').top₄ (evalP (compBinom S κ))] u) =
        (![(initialOfCoords z').top₁ (evalP (compBinom S κ)),
        (initialOfCoords z').top₂ (evalP (compBinom S κ)),
        (initialOfCoords z').top₃ (evalP (compBinom S κ)),
        (initialOfCoords z').top₄ (evalP (compBinom S κ))] 0) := by
      fin_cases u
      · rfl
      · exact hag2.1.symm
      · exact hag2.2.1.symm
      · exact hag2.2.2.symm
    rw [top_compBinom_zpow h7 hκ hv1 u, top_compBinom_zpow h7 hκ hv1 0] at htop_eq1
    rw [top_compBinom_zpow h7 hκ hv2 u, top_compBinom_zpow h7 hκ hv2 0] at htop_eq2
    have hco : ∀ w : Fin 11 → K,
        (![(initialOfCoords w).x, (initialOfCoords w).x₁, (initialOfCoords w).x₂,
          (initialOfCoords w).x₃, (initialOfCoords w).x₄, (initialOfCoords w).x₁₂,
          (initialOfCoords w).x₁₃, (initialOfCoords w).x₁₄, (initialOfCoords w).x₂₃,
          (initialOfCoords w).x₂₄, (initialOfCoords w).x₃₄] : Fin 11 → K) = w := fun w ↦ by
      funext i; fin_cases i <;> rfl
    rw [hco z] at htop_eq1
    rw [hco z'] at htop_eq2
    have hscale : ∀ m : Fin 4,
        ∏ i : Fin 11, z' i ^ (upperExp S m ⟨i.val + 1, by omega⟩) =
        t ^ (upperExp S m ⟨idx.val + 1, by omega⟩) *
          ∏ i : Fin 11, z i ^ (upperExp S m ⟨i.val + 1, by omega⟩) := fun m ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ idx),
        ← Finset.mul_prod_erase Finset.univ _ (mem_univ idx)]
      have hrest : ∏ i ∈ Finset.univ.erase idx, z' i ^ (upperExp S m ⟨i.val + 1, by omega⟩) =
          ∏ i ∈ Finset.univ.erase idx, z i ^ (upperExp S m ⟨i.val + 1, by omega⟩) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [z', update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hrest]
      simp only [z', update_self, mul_zpow]
      ring
    rw [hscale u, hscale 0] at htop_eq2
    have hnz0 : κ ^ (upperExp S 0 0) * ∏ i : Fin 11, z i ^ (upperExp S 0 ⟨i.val + 1, by omega⟩) ≠ 0 :=
      mul_ne_zero (zpow_ne_zero _ hκ) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ (hznz i))
    have hmul_eq : t ^ (upperExp S u ⟨idx.val + 1, by omega⟩) *
        (κ ^ (upperExp S 0 0) * ∏ i : Fin 11, z i ^ (upperExp S 0 ⟨i.val + 1, by omega⟩)) =
        t ^ (upperExp S 0 ⟨idx.val + 1, by omega⟩) *
        (κ ^ (upperExp S 0 0) * ∏ i : Fin 11, z i ^ (upperExp S 0 ⟨i.val + 1, by omega⟩)) := by
      calc _ = t ^ (upperExp S u ⟨idx.val + 1, by omega⟩) *
            (κ ^ (upperExp S u 0) * ∏ i : Fin 11, z i ^ (upperExp S u ⟨i.val + 1, by omega⟩)) := by
              rw [htop_eq1]
        _ = κ ^ (upperExp S u 0) * (t ^ (upperExp S u ⟨idx.val + 1, by omega⟩) *
            ∏ i : Fin 11, z i ^ (upperExp S u ⟨i.val + 1, by omega⟩)) := by ring
        _ = κ ^ (upperExp S 0 0) * (t ^ (upperExp S 0 ⟨idx.val + 1, by omega⟩) *
            ∏ i : Fin 11, z i ^ (upperExp S 0 ⟨i.val + 1, by omega⟩)) := htop_eq2
        _ = _ := by ring
    have hteq : t ^ (upperExp S u ⟨idx.val + 1, by omega⟩) =
        t ^ (upperExp S 0 ⟨idx.val + 1, by omega⟩) := mul_right_cancel₀ hnz0 hmul_eq
    apply htd
    rw [show d = upperExp S u ⟨idx.val + 1, by omega⟩ - upperExp S 0 ⟨idx.val + 1, by omega⟩ from rfl,
      zpow_sub₀ ht0, hteq, div_self (zpow_ne_zero _ ht0)]
  rcases agreeing_subset_of_upperExp S h7 hexp with rfl | ⟨i, hi, rfl⟩
  · have e : compBinom Finset.univ κ = prodPoly κ := by
      simp [compBinom, prodPoly]
    rw [e]
    exact ⟨.binom 15 1, ⟨by decide, one_ne_zero⟩, u0DeclEquiv_prodPoly_binom1237 hκ⟩
  · have e : compBinom (support i) κ = binomialPoly i κ := by
      simp [compBinom, binomialPoly, (support_complement i).2.2]
    rw [e]
    exact ⟨.binom i κ, ⟨hi, hκ⟩, Relation.EqvGen.refl _⟩

/-- **General complementary binomial `a ∏_{v ∈ S} X_v + b ∏_{v ∉ S} X_v` (`a, b ≠ 0`)**:
does not require `7 ∈ S` (swaps `S` and `Sᶜ` if `7 ∉ S`). -/
theorem irrClass_of_complementary_binomial [IsAlgClosed K] [CharZero K] (S : Finset (Fin 8))
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hGA : GenericAgree (evalP (C a * (∏ v ∈ S, X v) + C b * (∏ v ∈ Sᶜ, X v)))) :
    IrrClass (C a * (∏ v ∈ S, X v) + C b * (∏ v ∈ Sᶜ, X v)) := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  by_cases h7 : (7 : Fin 8) ∈ S
  · have e : C a * (∏ v ∈ S, X v) + C b * (∏ v ∈ Sᶜ, X v) = C a * compBinom S (-b / a) := by
      simp only [compBinom, mul_sub, ← mul_assoc, ← C_mul]
      have : a * (-b / a) = -b := by field_simp
      rw [this, C_neg]; ring
    rw [e] at hGA ⊢
    have hGA' : GenericAgree (evalP (compBinom S (-b / a))) := by
      have heq := u0DeclEquiv_C_mul (polyMA_compBinom S (-b / a)) ha
      exact (genericAgree_iff_of_u0DeclEquiv heq).mpr hGA
    have hIrr := irrClass_of_compBinom h7 (div_ne_zero (neg_ne_zero.mpr hb) ha) hGA'
    obtain ⟨rep, hrep, hU⟩ := hIrr
    exact ⟨rep, hrep, Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (u0DeclEquiv_C_mul (polyMA_compBinom S (-b / a)) ha)) hU⟩
  · have h7' : (7 : Fin 8) ∈ Sᶜ := mem_compl.mpr h7
    have e : C a * (∏ v ∈ S, X v) + C b * (∏ v ∈ Sᶜ, X v) = C b * compBinom Sᶜ (-a / b) := by
      simp only [compBinom, compl_compl, mul_sub, ← mul_assoc, ← C_mul]
      have : b * (-a / b) = -a := by field_simp
      rw [this, C_neg]; ring
    rw [e] at hGA ⊢
    have hGA' : GenericAgree (evalP (compBinom Sᶜ (-a / b))) := by
      have heq := u0DeclEquiv_C_mul (polyMA_compBinom Sᶜ (-a / b)) hb
      exact (genericAgree_iff_of_u0DeclEquiv heq).mpr hGA
    have hIrr := irrClass_of_compBinom h7' (div_ne_zero (neg_ne_zero.mpr ha) hb) hGA'
    obtain ⟨rep, hrep, hU⟩ := hIrr
    exact ⟨rep, hrep, Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (u0DeclEquiv_C_mul (polyMA_compBinom Sᶜ (-a / b)) hb)) hU⟩

end

end IntegrableSystems.CubeType.O2Direct
