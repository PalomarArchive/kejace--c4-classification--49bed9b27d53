module

public import IntegrableSystems.Classification.CubeTypeO2Thm5PointJet

/-!
# `KernelZero` from point-jet certificates

Notes `docs/conjectures/o2-thm5-lean.md` §4.

`KernelZero P k` (`CubeTypeO2Thm5Tower`) says that `D_L` has zero kernel on multi-affine forms of
degree `k`, `L` the first jet of `P`. Here it is reduced to a finite computation:

* **`coeff_pointJet_eq_zero_of_DL`** (the bridge): if `D_L(Q) = 0` and `L` has integer
  coefficients `cZ`, then for the family `linFam cZ ++ qFam ks` (the eight linear terms and one
  free parameter per support of `Q`) every point jet of order `k − 1` vanishes at the
  coefficients of `Q`.
* **`kernelZero_of_chain`**: a chain certificate (`JetCert.chainOk`) on those generators whose
  facts include every parameter gives `KernelZero P k`.

The proof of the bridge: the point jet of order `k − 1` is the `δ`-coefficient of the cross of the
table `L(1_S) + δ Q(1_S)` (substitution `δ ↦ ε^{k−1}`), and that table cross is the evaluation of
`crossPolyV (dTab P Q)` (`eval_crossPolyV`, `homogVF_residual`). Not claimed: any certificate.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm5KernelBridge

open Function Finset Polynomial
open JetCert TropicalCross O2Thm5Segre O2Thm5Tower O2Thm5PointJet
open CubicFamilies (sparseForm sparseEquation sparseCoeff)
open SymmetricOctic (lowerVecVal)

noncomputable section

/-! ## The table form at a point -/

section Table

variable {A : Type*} [CommRing A]

/-- The table homogenization as a function of the pairs. -/
def homogVF (V : Finset (Fin 8) → A) (n d : Fin 8 → A) : A :=
  ∑ S : Finset (Fin 8), V S * ((∏ j ∈ S, n j) * ∏ j ∈ Sᶜ, (d j - n j))

theorem eval_homogV (z : Fin 11 → A) (V : Finset (Fin 8) → A)
    (n d : Fin 8 → MvPolynomial (Fin 11) A) :
    MvPolynomial.eval z (homogV V n d) =
      homogVF V (fun j ↦ MvPolynomial.eval z (n j)) (fun j ↦ MvPolynomial.eval z (d j)) := by
  simp [homogV, homogVF, map_sum, map_prod, map_mul, map_sub]

theorem homogVF_update_seven (V : Finset (Fin 8) → A) (n d : Fin 8 → A) (x y : A) :
    homogVF V (update n 7 x) (update d 7 y) =
      x * homogVF V (update n 7 1) (update d 7 0) + y * homogVF V (update n 7 0) (update d 7 1) := by
  simp only [homogVF, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S _ ↦ ?_
  have hsub : ∀ (a b : A), (fun j ↦ update d 7 b j - update n 7 a j) =
      update (fun j ↦ d j - n j) 7 (b - a) := fun a b ↦ by
    funext j; by_cases h : j = 7
    · subst h; simp
    · simp [update_of_ne h]
  by_cases h7 : (7 : Fin 8) ∈ S
  · have h7' : (7 : Fin 8) ∉ Sᶜ := by simpa using h7
    have e1 := fun a b : A ↦ congrArg (fun f ↦ ∏ j ∈ Sᶜ, f j) (hsub a b)
    simp only at e1
    rw [e1, e1, e1, prod_update_of_mem h7, prod_update_of_mem h7, prod_update_of_mem h7,
      prod_update_of_notMem h7', prod_update_of_notMem h7', prod_update_of_notMem h7']
    ring
  · have h7' : (7 : Fin 8) ∈ Sᶜ := by simpa using h7
    have e1 := fun a b : A ↦ congrArg (fun f ↦ ∏ j ∈ Sᶜ, f j) (hsub a b)
    simp only at e1
    rw [e1, e1, e1, prod_update_of_mem h7', prod_update_of_mem h7', prod_update_of_mem h7',
      prod_update_of_notMem h7, prod_update_of_notMem h7, prod_update_of_notMem h7]
    ring

/-- **Evaluation bridge for tables**: `eval_z C_ij(V) = crossG (homogVF V) z 1 i j`. -/
theorem eval_crossPolyV (V : Finset (Fin 8) → A) (z : Fin 11 → A) (i j : Fin 4) :
    MvPolynomial.eval z (crossPolyV V i j) = CubeType.crossG (homogVF V) z 1 i j := by
  have hB : ∀ ℓ, MvPolynomial.eval z (lowerBV V ℓ) = lowerBG (homogVF V) z 1 ℓ := fun ℓ ↦ by
    rw [lowerBV, eval_homogV, lowerBG]
    congr 1 <;> fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecV, lowerVecVal]
  have hA : ∀ ℓ, MvPolynomial.eval z (lowerAV V ℓ) = lowerAG (homogVF V) z 1 ℓ := fun ℓ ↦ by
    rw [lowerAV, map_sub, eval_homogV, hB, lowerBG, lowerAG]
    have h := homogVF_update_seven V (lowerVecVal z 1 ℓ) (lowerVecVal (1 : Fin 11 → A) 1 ℓ) 1 1
    have u1 : ∀ c c' : A, update (lowerVecVal z c ℓ) 7 c' = lowerVecVal z c' ℓ := fun c c' ↦ by
      fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]
    have u2 : ∀ c c' : A, update (lowerVecVal (1 : Fin 11 → A) c ℓ) 7 c' =
        lowerVecVal (1 : Fin 11 → A) c' ℓ := fun c c' ↦ by
      fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]
    simp only [u1, u2] at h
    rw [show (fun j ↦ MvPolynomial.eval z (lowerVecV (1 : MvPolynomial (Fin 11) A) ℓ j)) =
        lowerVecVal z 1 ℓ by
          fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecV, lowerVecVal],
      show (fun j ↦ MvPolynomial.eval z ((1 : Fin 8 → MvPolynomial (Fin 11) A) j)) =
        lowerVecVal (1 : Fin 11 → A) 1 ℓ by
          fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]]
    linear_combination h
  have hU : ∀ (x y : MvPolynomial (Fin 11) A) (i : Fin 4),
      MvPolynomial.eval z (homogV V (upperNV V x i) (upperDV V y i)) =
        homogVF V (upperNG (homogVF V) z 1 (MvPolynomial.eval z x) i)
          (upperDG (homogVF V) z 1 (MvPolynomial.eval z y) i) := by
    intro x y i
    rw [eval_homogV]
    congr 1 <;> fin_cases i <;> ext j <;> fin_cases j <;>
      simp [upperNV, upperDV, upperNG, upperDG, hB, hA]
  simp only [crossPolyV, CubeType.crossG, upperBV, upperAV, upperBG, upperAG, map_sub, map_mul, hU,
    map_zero, map_one]

/-- **Residual tables**: the table of the coefficients `c` (`V_S = ∑_{T ⊆ S} c_T`) has the
coefficient form `homogC c`. -/
theorem homogVF_residual (c : Finset (Fin 8) → A) (n d : Fin 8 → A) :
    homogVF (fun S ↦ ∑ T ∈ S.powerset, c T) n d = homogC c n d := by
  simp only [homogVF, homogC, sum_mul]
  rw [show (∑ S : Finset (Fin 8), ∑ T ∈ S.powerset,
      c T * ((∏ j ∈ S, n j) * ∏ j ∈ Sᶜ, (d j - n j))) =
      ∑ S : Finset (Fin 8), ∑ T : Finset (Fin 8),
        if T ⊆ S then c T * ((∏ j ∈ S, n j) * ∏ j ∈ Sᶜ, (d j - n j)) else 0 from
    sum_congr rfl fun S _ ↦ by
      rw [← sum_filter]; congr 1; ext T; simp]
  rw [sum_comm]
  refine sum_congr rfl fun T _ ↦ ?_
  set g : Fin 8 → A := fun i ↦ if i ∈ T then 0 else d i - n i with hg
  have key : ∀ S : Finset (Fin 8),
      (if T ⊆ S then c T * ((∏ j ∈ S, n j) * ∏ j ∈ Sᶜ, (d j - n j)) else 0) =
        c T * ((∏ j ∈ S, n j) * ∏ j ∈ univ \ S, g j) := by
    intro S
    rw [← compl_eq_univ_sdiff]
    by_cases hTS : T ⊆ S
    · rw [if_pos hTS]
      congr 2
      refine prod_congr rfl fun i hi ↦ ?_
      have : i ∉ T := fun h ↦ (mem_compl.mp hi) (hTS h)
      simp [hg, this]
    · obtain ⟨i, hiT, hiS⟩ := not_subset.mp hTS
      rw [if_neg hTS, prod_eq_zero (mem_compl.mpr hiS) (by simp [hg, hiT]), mul_zero, mul_zero]
  rw [sum_congr rfl fun S _ ↦ key S, ← mul_sum, ← powerset_univ, ← prod_add,
    ← prod_mul_prod_compl T]
  congr 2
  · exact prod_congr rfl fun i hi ↦ by simp [hg, hi]
  · exact prod_congr rfl fun i hi ↦ by simp [hg, mem_compl.mp hi]

/-- The table of a sparse list: `∑_{T ⊆ S} sparseCoeff L T = ∑_{p ∈ L, p.1 ⊆ S} p.2`. -/
theorem sum_powerset_sparseCoeff (L : List (Finset (Fin 8) × A)) (S : Finset (Fin 8)) :
    ∑ T ∈ S.powerset, sparseCoeff L T = (L.map fun p ↦ if p.1 ⊆ S then p.2 else 0).sum := by
  induction L with
  | nil => simp [sparseCoeff]
  | cons p L ih =>
    simp only [sparseCoeff, sum_add_distrib, ih, List.map_cons, List.sum_cons]
    congr 1
    rw [sum_ite_eq']
    simp [mem_powerset]

end Table

/-! ## The families -/

/-- The eight linear terms with integer coefficients. -/
def linFam (cZ : Fin 8 → ℤ) : List (List (Fin 8) × FPoly) :=
  (List.finRange 8).map fun v ↦ ([v], FPoly.const (cZ v))

/-- The code of a support. -/
def code (l : List (Fin 8)) : ℕ := (l.map fun v ↦ 2 ^ v.val).sum

/-- The support of a code. -/
def decodeSet (n : ℕ) : Finset (Fin 8) := Finset.univ.filter fun v ↦ n.testBit v.val

/-- One free parameter per support. -/
def qFam (ks : List (List (Fin 8))) : List (List (Fin 8) × FPoly) :=
  ks.map fun l ↦ (l, FPoly.var (code l))

/-- The decidable conditions on the support list of degree `k`. -/
def KsOk (k : ℕ) (ks : List (List (Fin 8))) : Prop :=
  (ks.map List.toFinset).Nodup ∧ (∀ T : Finset (Fin 8), T ∈ ks.map List.toFinset ↔ T.card = k) ∧
    ∀ l ∈ ks, l.Nodup ∧ l.length = k ∧ decodeSet (code l) = l.toFinset

instance (k : ℕ) (ks : List (List (Fin 8))) : Decidable (KsOk k ks) := by
  unfold KsOk; infer_instance

/-- The order-`N` generators of a family at a list of points. -/
def orderGens (N : ℕ) (L : List (List (Fin 8) × FPoly)) (points : List (Fin 11 → ℤ)) :
    List FPoly :=
  points.flatMap fun y ↦ [1, 2, 3].map fun j : Fin 4 ↦ (pointJet N L y j).getD N []

theorem orderGens_cons (N : ℕ) (L : List (List (Fin 8) × FPoly)) (y z : Fin 11 → ℤ)
    (zs : List (Fin 11 → ℤ)) :
    orderGens N L (y :: z :: zs) = orderGens N L [y] ++ orderGens N L (z :: zs) := by
  simp [orderGens]

/-- The check that every parameter of `ks` is a fact of the chain. -/
def allFacts (ks : List (List (Fin 8))) (steps : List Step) : Bool :=
  ks.all fun l ↦ steps.any fun st ↦ st.g == FPoly.var (code l)

theorem allFacts_spec {ks : List (List (Fin 8))} {steps : List Step}
    (h : allFacts ks steps = true) : ∀ l ∈ ks, ∃ st ∈ steps, st.g = FPoly.var (code l) := by
  intro l hl
  simp only [allFacts, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
  exact h l hl

section Field

variable {K : Type*} [Field K]

/-- The coefficient-of-`X^{k−1}` of the substitution `δ ↦ ε^{k−1}`. -/
theorem coeff_aeval_X_pow (p : K[X]) {w : ℕ} (hw : 1 ≤ w) :
    (Polynomial.aeval (X ^ w : K[X]) p).coeff w = p.coeff 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, hp, hq, coeff_add]
  | monomial e a =>
    rw [aeval_monomial, ← pow_mul, coeff_monomial, algebraMap_eq, coeff_C_mul_X_pow]
    rcases Nat.lt_trichotomy e 1 with he | rfl | he
    · obtain rfl : e = 0 := by omega
      simp; omega
    · simp
    · have : w ≠ w * e := by nlinarith
      simp [this, show e ≠ 1 by omega]

theorem sum_ks {A : Type*} [AddCommMonoid A] {k : ℕ} {ks : List (List (Fin 8))}
    (hks : KsOk k ks) (F : Finset (Fin 8) → A) :
    (ks.map fun l ↦ F l.toFinset).sum = ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = k),
      F T := by
  have e : (ks.map fun l ↦ F l.toFinset) = (ks.map List.toFinset).map F := by
    rw [List.map_map]; rfl
  rw [e, ← List.sum_toFinset F hks.1]
  congr 1
  ext T
  simp only [List.mem_toFinset, mem_filter, mem_univ, true_and]
  exact hks.2.1 T

/-- The `δ`-family of `linFam cZ ++ qFam ks` at `c`. -/
def famD (F : List (List (Fin 8) × FPoly)) (c : ℕ → K) : List (Finset (Fin 8) × K[X]) :=
  F.map fun p ↦ (p.1.toFinset, C (FPoly.eval p.2 c) * X ^ (if p.1.length = 1 then 0 else 1))

theorem table_lin (cZ : Fin 8 → ℤ) (c : ℕ → K) (S : Finset (Fin 8)) :
    ((famD (linFam cZ) c).map fun p ↦ if p.1 ⊆ S then p.2 else 0).sum =
      C (∑ v ∈ S, (cZ v : K)) := by
  simp only [famD, linFam, List.map_map]
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  simp only [comp_apply, List.toFinset_cons, List.toFinset_nil, insert_empty, singleton_subset_iff,
    List.length_singleton, if_true, pow_zero, mul_one, FPoly.const, FPoly.eval, FMono.eval,
    List.map_cons, List.map_nil, List.prod_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [map_sum, ← sum_filter]
  simp

theorem eval_boolVec_eq {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q) (S : Finset (Fin 8)) :
    MvPolynomial.eval (boolVec S) Q =
      ∑ T : Finset (Fin 8), if T ⊆ S then Q.coeff (Multiaffine.squarefreeExponent T) else 0 := by
  conv_lhs => rw [← Multiaffine.polynomial_recover Q hQ]
  rw [Multiaffine.eval_polynomial]
  simp only [Multiaffine.residual, Multiaffine.monomial, Multiaffine.recover]
  refine sum_congr rfl fun T _ ↦ ?_
  by_cases h : T ⊆ S
  · rw [if_pos h, prod_eq_one fun v hv ↦ by simp [boolVec, h hv], mul_one]
  · obtain ⟨v, hvT, hvS⟩ := not_subset.mp h
    rw [if_neg h, prod_eq_zero hvT (by simp [boolVec, hvS]), mul_zero]

theorem coeff_squarefree_eq_zero {Q : MvPolynomial (Fin 8) K} {k : ℕ} (hQh : Q.IsHomogeneous k)
    {T : Finset (Fin 8)} (hT : T.card ≠ k) : Q.coeff (Multiaffine.squarefreeExponent T) = 0 := by
  by_contra h
  have := hQh h
  apply hT
  rw [← this]
  simp [Finsupp.weight_apply, Finsupp.sum, Multiaffine.squarefreeExponent_support,
    Multiaffine.squarefreeExponent_apply]

theorem table_q {Q : MvPolynomial (Fin 8) K} {k : ℕ} (hk : 2 ≤ k) (hQ : PolyMA Q)
    (hQh : Q.IsHomogeneous k) {ks : List (List (Fin 8))} (hks : KsOk k ks) (S : Finset (Fin 8)) :
    ((famD (qFam ks) (fun n ↦ Q.coeff (Multiaffine.squarefreeExponent (decodeSet n)))).map
        fun p ↦ if p.1 ⊆ S then p.2 else 0).sum =
      X * C (MvPolynomial.eval (boolVec S) Q) := by
  simp only [famD, qFam, List.map_map]
  have e : ∀ l ∈ ks, ((fun p : Finset (Fin 8) × K[X] ↦ if p.1 ⊆ S then p.2 else 0) ∘
      (fun p : List (Fin 8) × FPoly ↦ (p.1.toFinset, C (FPoly.eval p.2
        (fun n ↦ Q.coeff (Multiaffine.squarefreeExponent (decodeSet n)))) *
          X ^ (if p.1.length = 1 then 0 else 1))) ∘ (fun l ↦ (l, FPoly.var (code l)))) l =
      (fun T : Finset (Fin 8) ↦ if T ⊆ S then C (Q.coeff (Multiaffine.squarefreeExponent T)) * X
        else 0) l.toFinset := by
    intro l hl
    obtain ⟨-, hlen, hdec⟩ := hks.2.2 l hl
    simp only [comp_apply, FPoly.var, FPoly.eval, FMono.eval, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil, add_zero, Int.cast_one,
      one_mul, pow_one, hlen, hdec]
    rw [show (if k = 1 then 0 else 1) = 1 from if_neg (by omega), pow_one]
  rw [List.map_congr_left e]
  refine (sum_ks (A := K[X]) hks
    (fun T ↦ if T ⊆ S then C (Q.coeff (Multiaffine.squarefreeExponent T)) * X else 0)).trans ?_
  rw [eval_boolVec_eq hQ, map_sum, mul_sum]
  rw [← sum_filter_add_sum_filter_not univ (fun T : Finset (Fin 8) ↦ T.card = k)
    (fun T ↦ X * C (if T ⊆ S then Q.coeff (Multiaffine.squarefreeExponent T) else 0))]
  rw [sum_eq_zero (s := univ.filter fun T : Finset (Fin 8) ↦ ¬ T.card = k), add_zero]
  · refine sum_congr rfl fun T _ ↦ ?_
    split_ifs <;> simp <;> ring
  · intro T hT
    rw [coeff_squarefree_eq_zero hQh (mem_filter.mp hT).2]
    simp

/-- **The bridge**: `D_L(Q) = 0` forces every point jet of order `k − 1` of `linFam cZ ++ qFam ks`
to vanish at the coefficients of `Q`. -/
theorem coeff_pointJet_eq_zero_of_DL [Infinite K] {P Q : MvPolynomial (Fin 8) K} {k : ℕ}
    (hk : 2 ≤ k) (hQ : PolyMA Q) (hQh : Q.IsHomogeneous k) {cZ : Fin 8 → ℤ}
    (hgrad : ∀ v, grad P 0 v = (cZ v : K)) {ks : List (List (Fin 8))} (hks : KsOk k ks)
    (hDL : ∀ j m, DL P Q j m = 0) (y : Fin 11 → ℤ) (j : Fin 4) :
    FPoly.eval ((pointJet (k - 1) (linFam cZ ++ qFam ks) y j).getD (k - 1) [])
      (fun n ↦ Q.coeff (Multiaffine.squarefreeExponent (decodeSet n))) = 0 := by
  set c : ℕ → K := fun n ↦ Q.coeff (Multiaffine.squarefreeExponent (decodeSet n))
  set F := linFam cZ ++ qFam ks
  set w := k - 1
  have hw : 1 ≤ w := by omega
  set φ : K[X] →+* K[X] := (Polynomial.aeval (X ^ w : K[X])).toRingHom
  have hlen : ∀ p ∈ F, p.1.length = 1 ∨ p.1.length = k := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp; simp
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp; exact Or.inr (hks.2.2 l hl).2.1
  have hfam : (famD F c).map (fun p ↦ (p.1, φ p.2)) = famE F c := by
    simp only [famD, famE, List.map_map]
    refine List.map_congr_left fun p hp ↦ ?_
    simp only [comp_apply, Prod.mk.injEq, true_and, φ, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_mul, aeval_C, algebraMap_eq, map_pow, aeval_X]
    rcases hlen p hp with h | h
    · simp [h]
    · rw [if_neg (by omega), h, pow_one]
  have hcross : CubeType.crossG (sparseForm (famE F c)) (fun k ↦ C (y k : K)) 1 0 j =
      φ (CubeType.crossG (sparseForm (famD F c)) (fun k ↦ C (y k : K)) 1 0 j) := by
    rw [CubeType.crossG_map (H := sparseForm (famD F c)) _ _ φ (HB := sparseForm (famE F c))
      (fun n d ↦ by rw [JetCert.sparseForm_map, hfam])]
    congr 1
    · funext k; simp [φ]
    · funext k; simp [φ]
  rw [coeff_pointJet F c (k - 1) y j le_rfl, hcross]
  change (Polynomial.aeval (X ^ w : K[X]) _).coeff w = 0
  rw [coeff_aeval_X_pow _ hw]
  have htab : (fun S ↦ ∑ T ∈ S.powerset, sparseCoeff (famD F c) T) = dTab P Q := by
    funext S
    rw [sum_powerset_sparseCoeff]
    have e : famD F c = famD (linFam cZ) c ++ famD (qFam ks) c := by
      simp [famD, F, List.map_append]
    rw [e, List.map_append, List.sum_append, table_lin, table_q hk hQ hQh hks, dTab,
      eval_zero_vTab]
    have hs : (∑ v, boolVec S v * MvPolynomial.eval (fun _ ↦ (0 : K)) (MvPolynomial.pderiv v P)) =
        ∑ v ∈ S, (cZ v : K) := by
      simp only [boolVec, ite_mul, one_mul, zero_mul]
      rw [sum_ite_mem, univ_inter]
      refine sum_congr rfl fun v _ ↦ ?_
      rw [← hgrad v]; rfl
    rw [hs]
  have hH : sparseForm (famD F c) = homogVF (fun S ↦ ∑ T ∈ S.powerset, sparseCoeff (famD F c) T) := by
    funext n d
    rw [homogVF_residual, CubicFamilies.homogC_sparseCoeff]
  rw [hH, htab, ← eval_crossPolyV]
  -- the `δ`-coefficient of the evaluated cross is a combination of the `DL` values
  set G := crossPolyV (dTab P Q) 0 j
  rw [MvPolynomial.eval_eq, finsetSum_coeff]
  refine sum_eq_zero fun m _ ↦ ?_
  simp only [← map_pow, ← map_prod]
  rw [coeff_mul_C]
  have := hDL j m
  simp only [DL] at this
  rw [this, zero_mul]

/-- **`KernelZero` from a chain certificate**: if the order-`(k − 1)` point jets of
`linFam cZ ++ qFam ks` at `points` admit an accepted chain whose facts include every parameter,
then `D_L` has zero kernel in degree `k` (`L` the first jet of `P`, with integer coefficients
`cZ`). -/
theorem kernelZero_of_chain [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K} {k : ℕ}
    (hk : 2 ≤ k) {cZ : Fin 8 → ℤ} (hgrad : ∀ v, grad P 0 v = (cZ v : K))
    {ks : List (List (Fin 8))} (hks : KsOk k ks) {points : List (Fin 11 → ℤ)} {steps : List Step}
    (hc : chainOk (orderGens (k - 1) (linFam cZ ++ qFam ks) points) [] steps = true)
    (hall : ∀ l ∈ ks, ∃ st ∈ steps, st.g = FPoly.var (code l)) : KernelZero P k := by
  intro Q hQh hQ hDL
  set c : ℕ → K := fun n ↦ Q.coeff (Multiaffine.squarefreeExponent (decodeSet n))
  have hg : ∀ g ∈ orderGens (k - 1) (linFam cZ ++ qFam ks) points, FPoly.eval g c = 0 := by
    intro g hg
    simp only [orderGens, List.mem_flatMap, List.mem_map] at hg
    obtain ⟨y, -, j, -, rfl⟩ := hg
    exact coeff_pointJet_eq_zero_of_DL hk hQ hQh hgrad hks hDL y j
  have hfacts := eval_of_chainOk hg steps [] hc (by simp)
  have hzero : ∀ T : Finset (Fin 8), Q.coeff (Multiaffine.squarefreeExponent T) = 0 := by
    intro T
    by_cases hT : T.card = k
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ((hks.2.1 T).mpr hT)
      obtain ⟨st, hst, hgst⟩ := hall l hl
      have := hfacts st hst
      rw [hgst] at this
      simp only [FPoly.var, FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, one_mul,
        pow_one, c] at this
      rwa [(hks.2.2 l hl).2.2] at this
    · exact coeff_squarefree_eq_zero hQh hT
  rw [← Multiaffine.polynomial_recover Q hQ]
  have : Multiaffine.recover Q = 0 := funext hzero
  rw [this]
  simp [Multiaffine.polynomial]

end Field

end

end IntegrableSystems.CubeType.O2Thm5KernelBridge
