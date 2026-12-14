/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBOneSlot
public import IntegrableSystems.Classification.O2Direct.RationalSupport

/-!
# Split determinant covariance under a common Möbius map

The determinant calculation in reviewed dossier §10.1, Lemma 10.0.
No generic agreement or classification theorem is needed for the algebraic identity.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.SplitDetMobius

open Function Finset MvPolynomial O2Direct

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- A coefficient specialization in an absent variable has no effect. -/
theorem aeval_update_of_notMem {A : MvPolynomial (Fin 8) K} {s : Fin 8}
    (hs : s ∉ A.vars) (z : Fin 8 → F) (b : F) :
    aeval (update z s b) A = aeval z A :=
  aeval_congr_vars fun k hk ↦ update_of_ne (fun (h : k = s) ↦ hs (h ▸ hk)) _ _

/-- Setting one variable to zero cannot increase another variable's degree. -/
theorem degreeOf_evalVarZero_le (s v : Fin 8) (Q : MvPolynomial (Fin 8) K) :
    (evalVarZero s Q).degreeOf v ≤ Q.degreeOf v :=
  MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ by
    rw [MvPolynomial.mem_support_iff, coeff_evalVarZero] at hm
    split_ifs at hm with h0
    · exact MvPolynomial.le_degreeOf_of_mem_support v (MvPolynomial.mem_support_iff.mpr hm)
    · exact absurd rfl hm

/-- Affine evaluation at a replaced coordinate, over any algebra field. -/
theorem aeval_update_lin {Q : MvPolynomial (Fin 8) K} {s : Fin 8}
    (hdeg : Q.degreeOf s ≤ 1) (z : Fin 8 → F) (b : F) :
    aeval (update z s b) Q =
      aeval z (pderiv s Q) * b + aeval z (evalVarZero s Q) := by
  conv_lhs => rw [eq_pderiv_mul_X_add_of_deg_le_one hdeg]
  rw [map_add, map_mul, aeval_X, update_self,
    aeval_update_of_notMem (notMem_vars_pderiv_of_deg_le_one hdeg),
    aeval_update_of_notMem (notMem_vars_evalVarZero s Q)]

/-- The four-point cross formula for a split determinant over any algebra field. -/
theorem aeval_splitDet_cross {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) {j : Fin 8}
    (z : Fin 8 → F) (a a' b b' : F) :
    aeval z (splitDet P j) * ((a' - a) * (b' - b)) =
      aeval (update (update z j a') 7 b) P * aeval (update (update z j a) 7 b') P -
        aeval (update (update z j a) 7 b) P * aeval (update (update z j a') 7 b') P := by
  set A := pderiv 7 P
  set B := evalVarZero 7 P
  have hAj : A.degreeOf j ≤ 1 := (degreeOf_pderiv_le_self 7 j P).trans (hMA j)
  have hBj : B.degreeOf j ≤ 1 := (degreeOf_evalVarZero_le 7 j P).trans (hMA j)
  have e1 : ∀ α β : F, aeval (update (update z j α) 7 β) P =
      (aeval z (pderiv j A) * α + aeval z (evalVarZero j A)) * β +
        (aeval z (pderiv j B) * α + aeval z (evalVarZero j B)) := by
    intro α β
    rw [aeval_update_lin (hMA 7), aeval_update_lin hAj, aeval_update_lin hBj]
  have hA := congrArg (aeval z) (eq_pderiv_mul_X_add_of_deg_le_one hAj)
  have hB := congrArg (aeval z) (eq_pderiv_mul_X_add_of_deg_le_one hBj)
  simp only [map_add, map_mul, aeval_X] at hA hB
  rw [e1, e1, e1, e1]
  show aeval z (A * pderiv j B - B * pderiv j A) * _ = _
  rw [map_sub, map_mul, map_mul, hA, hB]
  ring

/-- `aeval` of `cubePull P (fun _ ↦ g)` over any `K`-algebra field `F`. -/
theorem aeval_cubePull_const_field {F : Type*} [Field F] [Algebra K F]
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (g : K × K × K × K) (x : Fin 8 → F)
    (hden : ∀ k, algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2 ≠ 0) :
    aeval x (cubePull P (fun _ ↦ g)) =
      (∏ k : Fin 8, (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2)) *
        aeval (fun k ↦ (algebraMap K F g.1 * x k + algebraMap K F g.2.1) /
          (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2)) P := by
  classical
  conv_rhs => rw [← cubePull_id hMA]
  simp only [cubePull, map_sum, map_mul, map_prod, map_add, aeval_C, aeval_X, map_one, map_zero,
    one_mul, add_zero, zero_mul, zero_add, Finset.prod_const_one, mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.prod_mul_prod_compl S (fun k : Fin 8 ↦ algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2)]
  have hS : (∏ k ∈ S, (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2)) *
      (∏ k ∈ S, (algebraMap K F g.1 * x k + algebraMap K F g.2.1) /
        (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2)) =
      ∏ k ∈ S, (algebraMap K F g.1 * x k + algebraMap K F g.2.1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    exact mul_div_cancel₀ _ (hden k)
  calc algebraMap K F (P.coeff (Multiaffine.squarefreeExponent S)) *
        (∏ k ∈ S, (algebraMap K F g.1 * x k + algebraMap K F g.2.1)) *
        (∏ k ∈ Sᶜ, (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2))
      = algebraMap K F (P.coeff (Multiaffine.squarefreeExponent S)) *
          ((∏ k ∈ S, (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2)) *
            (∏ k ∈ S, (algebraMap K F g.1 * x k + algebraMap K F g.2.1) /
              (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2))) *
          (∏ k ∈ Sᶜ, (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2)) := by rw [hS]
    _ = (∏ k ∈ S, (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2)) *
          (∏ k ∈ Sᶜ, (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2)) *
          (algebraMap K F (P.coeff (Multiaffine.squarefreeExponent S)) *
            (∏ k ∈ S, (algebraMap K F g.1 * x k + algebraMap K F g.2.1) /
              (algebraMap K F g.2.2.1 * x k + algebraMap K F g.2.2.2))) := by ring

/-- The denominator of a common Möbius map over an algebra field. -/
def den (g : K × K × K × K) (x : F) : F :=
  algebraMap K F g.2.2.1 * x + algebraMap K F g.2.2.2

/-- A common Möbius map evaluated over an algebra field. -/
def val (g : K × K × K × K) (x : F) : F :=
  (algebraMap K F g.1 * x + algebraMap K F g.2.1) / den g x

/-- Cleared two-point difference of a fractional linear map. -/
theorem val_sub {g : K × K × K × K} {a b : F}
    (ha : den g a ≠ 0) (hb : den g b ≠ 0) :
    (den g a * den g b) * (val g b - val g a) =
      algebraMap K F (gdet g) * (b - a) := by
  simp only [val, gdet, map_sub, map_mul]
  field_simp
  simp only [den]
  ring

/-- The determinant covariance law, including all denominator factors. -/
theorem aeval_splitDet_cubePull [Infinite F] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (g : K × K × K × K) {j : Fin 8} (hj : j ≠ 7)
    (x : Fin 8 → F) (hden : ∀ k, den g (x k) ≠ 0) :
    aeval x (splitDet (cubePull P (fun _ ↦ g)) j) =
      algebraMap K F (gdet g) ^ 2 *
        (∏ k ∈ (univ.erase j).erase 7, den g (x k)) ^ 2 *
        aeval (fun k ↦ val g (x k)) (splitDet P j) := by
  classical
  let a := x 0
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset
    ({a, -algebraMap K F g.2.2.2 / algebraMap K F g.2.2.1} : Finset F)
  have hba : b ≠ a := fun h ↦ hb (by simp [h])
  have ha : den g a ≠ 0 := hden 0
  have hbden : den g b ≠ 0 := by
    intro hz
    by_cases hr : algebraMap K F g.2.2.1 = 0
    · exact ha (by simpa [den, hr] using hz)
    · have heq : b = -algebraMap K F g.2.2.2 / algebraMap K F g.2.2.1 :=
        (eq_div_iff hr).mpr (by dsimp only [den] at hz; linear_combination hz)
      exact hb (by simp [heq])
  let Q := cubePull P (fun _ ↦ g)
  let R := ∏ k ∈ (univ.erase j).erase 7, den g (x k)
  let m : Fin 8 → F := fun k ↦ val g (x k)
  have h7j : (7 : Fin 8) ∈ univ.erase j := mem_erase.mpr ⟨Ne.symm hj, mem_univ _⟩
  have hV : ∀ α β : F, den g α ≠ 0 → den g β ≠ 0 →
      aeval (update (update x j α) 7 β) Q =
        den g α * den g β * R *
          aeval (update (update m j (val g α)) 7 (val g β)) P := by
    intro α β hα hβ
    have hx' : ∀ k, den g (update (update x j α) 7 β k) ≠ 0 := by
      intro k
      by_cases hk7 : k = 7
      · subst hk7; rw [update_self]; exact hβ
      · rw [update_of_ne hk7]
        by_cases hkj : k = j
        · subst hkj; rw [update_self]; exact hα
        · rw [update_of_ne hkj]; exact hden k
    dsimp only [Q]
    rw [aeval_cubePull_const_field hMA g _ hx']
    change (∏ k, den g (update (update x j α) 7 β k)) *
      aeval (fun k ↦ val g (update (update x j α) 7 β k)) P = _
    have hprod : (∏ k, den g (update (update x j α) 7 β k)) = den g α * den g β * R := by
      rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ j),
        ← Finset.mul_prod_erase _ _ h7j, update_self, update_of_ne hj, update_self]
      rw [mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [update_of_ne (Finset.ne_of_mem_erase hk),
        update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))]
    have hfun : (fun k ↦ val g (update (update x j α) 7 β k)) =
        update (update m j (val g α)) 7 (val g β) := by
      funext k
      by_cases hk7 : k = 7
      · subst hk7; simp
      · by_cases hkj : k = j
        · subst hkj; simp [update_of_ne hk7]
        · simp [update_of_ne hk7, update_of_ne hkj, m]
    rw [hprod, hfun]
  have h1 := aeval_splitDet_cross (j := j) (polyMA_cubePull P (fun _ ↦ g)) x a b a b
  rw [hV _ _ hbden ha, hV _ _ ha hbden, hV _ _ ha ha, hV _ _ hbden hbden] at h1
  have h2 := aeval_splitDet_cross (j := j) hMA m (val g a) (val g b) (val g a) (val g b)
  have hk : (den g a * den g b) ^ 2 * ((val g b - val g a) * (val g b - val g a)) =
      algebraMap K F (gdet g) ^ 2 * ((b - a) * (b - a)) := by
    have h := congrArg (fun z : F ↦ z ^ 2) (val_sub ha hbden)
    linear_combination h
  apply mul_right_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hba) (sub_ne_zero.mpr hba))
  change aeval x (splitDet Q j) * ((b-a)*(b-a)) =
    (algebraMap K F (gdet g)^2 * R^2 * aeval m (splitDet P j)) * ((b-a)*(b-a))
  linear_combination h1 - R^2 * (den g a * den g b)^2 * h2 +
    R^2 * aeval m (splitDet P j) * hk

/-- Multiplying by the two omitted denominator factors gives the full product. -/
theorem prod_den_erase (g : K × K × K × K) (x : Fin 8 → F) {j : Fin 8} (hj : j ≠ 7) :
    (∏ k, den g (x k)) = den g (x j) * den g (x 7) *
      (∏ k ∈ (univ.erase j).erase 7, den g (x k)) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ j),
    ← Finset.mul_prod_erase _ _ (show (7 : Fin 8) ∈ univ.erase j from
      mem_erase.mpr ⟨Ne.symm hj, mem_univ _⟩)]
  ring

/-- Constant split-determinant ratios acquire only the two coordinate denominator factors. -/
theorem aeval_ratio_of_const [Infinite F] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (g : K × K × K × K) {i j : Fin 8} (hi : i ≠ 7) (hj : j ≠ 7)
    {c : K} (hc : splitDet P i = C c * splitDet P j)
    (x : Fin 8 → F) (hden : ∀ k, den g (x k) ≠ 0) :
    aeval x (splitDet (cubePull P (fun _ ↦ g)) i) * den g (x i)^2 =
      algebraMap K F c * aeval x (splitDet (cubePull P (fun _ ↦ g)) j) * den g (x j)^2 := by
  have hw : ∀ k : Fin 8, k ≠ 7 →
      aeval x (splitDet (cubePull P (fun _ ↦ g)) k) * den g (x k)^2 * den g (x 7)^2 =
        algebraMap K F (gdet g)^2 * (∏ t, den g (x t))^2 *
          aeval (fun t ↦ val g (x t)) (splitDet P k) := by
    intro k hk
    rw [aeval_splitDet_cubePull hMA g hk x hden, prod_den_erase g x hk]
    ring
  have hi' := hw i hi
  have hj' := hw j hj
  rw [hc, map_mul, aeval_C] at hi'
  apply mul_right_cancel₀ (pow_ne_zero 2 (hden 7))
  linear_combination hi' - algebraMap K F c * hj'

/-- Polynomial denominator of a Möbius map in a selected coordinate. -/
def denPoly {σ : Type*} (g : K × K × K × K) (i : σ) : MvPolynomial σ K :=
  C g.2.2.1 * X i + C g.2.2.2

/-- Invertibility excludes a zero denominator polynomial. -/
theorem denPoly_ne_zero {σ : Type*} {g : K × K × K × K} (hg : gdet g ≠ 0) (i : σ) :
    denPoly g i ≠ 0 := by
  classical
  intro hz
  have hr : g.2.2.1 = 0 := by
    have h := congrArg (pderiv i) hz
    simpa [denPoly, pderiv_C_mul] using h
  have hd : g.2.2.2 = 0 := by simpa [denPoly, hr] using hz
  exact hg (by simp [gdet, hr, hd])

/-- Evaluating a polynomial denominator at the generic point. -/
theorem toRat_denPoly (g : K × K × K × K) (i : Fin 8) :
    toRat (denPoly g i) = den g (toRat (X i)) := by
  rw [denPoly, toRat_add, toRat_mul]
  rfl

/-- The constant-ratio covariance law as a polynomial identity. -/
theorem ratio_of_const [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {i j : Fin 8} (hi : i ≠ 7) (hj : j ≠ 7)
    {c : K} (hc : splitDet P i = C c * splitDet P j) :
    splitDet (cubePull P (fun _ ↦ g)) i * denPoly g i ^ 2 =
      C c * splitDet (cubePull P (fun _ ↦ g)) j * denPoly g j ^ 2 := by
  let : Infinite (RatF (Fin 8) K) := Infinite.of_injective
    (algebraMap K (RatF (Fin 8) K)) (algebraMap K (RatF (Fin 8) K)).injective
  have hden : ∀ k : Fin 8, den g (toRat (X k)) ≠ 0 := fun k ↦ by
    rw [← toRat_denPoly]
    exact toRat_ne_zero_iff.mpr (denPoly_ne_zero hg k)
  have h := aeval_ratio_of_const hMA g hi hj hc (fun k ↦ toRat (X k)) hden
  have heval (Q : MvPolynomial (Fin 8) K) : aeval (fun k ↦ toRat (X k)) Q = toRat Q := by
    simpa only [rename_id, AlgHom.id_apply, id_eq] using (toRat_rename id Q).symm
  simp only [heval, ← toRat_denPoly] at h
  apply toRat_injective
  simp only [map_mul, map_pow]
  exact h

/-- Split determinants are homogeneous quadratic in the polynomial coefficients. -/
theorem splitDet_C_mul (c : K) (P : MvPolynomial (Fin 8) K) (j : Fin 8) :
    splitDet (C c * P) j = C (c^2) * splitDet P j := by
  simp only [splitDet, pderiv_C_mul, evalVarZero, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
  rw [map_pow]
  ring

/-- A constant ratio in a common Möbius frame gives the first E2 escape in the original frame. -/
theorem escapeE2_of_const_ratio_pull [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) {g : K × K × K × K} (hg : gdet g ≠ 0) {c : K}
    (hc : splitDet (cubePull P (fun _ ↦ g)) 2 = C c * splitDet (cubePull P (fun _ ↦ g)) 4) :
    EscapeE2_12_24 P := by
  have hr := ratio_of_const (polyMA_cubePull P (fun _ ↦ g))
    (show gdet (gadj g) ≠ 0 from by rwa [gdet_gadj]) (by decide : (2 : Fin 8) ≠ 7)
    (by decide : (4 : Fin 8) ≠ 7) hc
  have hpull : cubePull (cubePull P (fun _ ↦ g)) (fun _ ↦ gadj g) = C (gdet g ^ 8) * P := by
    rw [cubePull_cubePull hMA]
    simp only [gmul_gadj]
    rw [cubePull_scalar_all hMA]
    simp
  rw [hpull, splitDet_C_mul, splitDet_C_mul] at hr
  have hscale : (C ((gdet g ^ 8)^2) : MvPolynomial (Fin 8) K) ≠ 0 := by
    exact C_ne_zero.mpr (pow_ne_zero 2 (pow_ne_zero 8 hg))
  have hrel : splitDet P 2 * denPoly (gadj g) 2 ^ 2 =
      C c * splitDet P 4 * denPoly (gadj g) 4 ^ 2 := by
    apply mul_left_cancel₀ hscale
    linear_combination hr
  refine ⟨C c * denPoly (gadj g) (3 : Fin 4) ^ 2,
    denPoly (gadj g) (2 : Fin 4) ^ 2,
    pow_ne_zero 2 (denPoly_ne_zero (by rwa [gdet_gadj]) 2), ?_⟩
  simpa [denPoly, face12LoMap, map_mul, map_pow, mul_assoc, mul_left_comm] using hrel


end

end IntegrableSystems.CubeType.O2DirectPhase3.SplitDetMobius
