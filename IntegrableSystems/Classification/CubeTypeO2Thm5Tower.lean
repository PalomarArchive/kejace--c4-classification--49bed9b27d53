module

public import IntegrableSystems.Classification.CubeTypeO2Thm5Cases

/-!
# Theorem 5, layer 3: truncation, the linear part `D_L`, and rigidity

Notes `docs/conjectures/o2-thm5-lean.md` (layer 3); jet tower `docs/conjectures/o2-jet-tower.md`
§2 (Theorem 1(4)) and §3 (Theorem 2(1)).

Work at a root `0` and with the dilation table `vTab P 0` of `CubeTypeO2Thm5Segre`: the vertex
values of `ε⁻¹ P(ε x)` are `∑_k ε^{k-1} P_k(1_S)` (`coeff_vTab_zero`), `P_k` the homogeneous
part of degree `k`. Write `Jₙ(P)` for the coefficient of `εⁿ` of the cross polynomials.

* **`crossPolyV_coeff_eq_of_coeff_eq`** (truncation): tables that agree modulo `ε^{n+1}` have the
  same cross polynomials modulo `ε^{n+1}`. Hence `Jₙ(P)` depends on `P₁, …, P_{n+1}` only.
* **`DL`**: the linear operator `D_L(Q)`, the `δ`-coefficient of the cross polynomials of the
  table `L(1_S) + δ Q(1_S)` (it depends on `P` only through its first jet `L`).
* **`jet_sub_eq_DL`** (Theorem 2(1), affine structure): if `P` and `P'` agree in degrees `≤ n`
  (`n ≥ 1`), then `Jₙ(P) − Jₙ(P') = D_L(P_{n+1} − P'_{n+1})`.
* **`eq_of_agree`** (Theorem 1(4), rigidity): two GA multi-affine rules with root `0` that agree
  in degrees `≤ n₀` (`n₀ ≥ 1`) are equal, provided `D_L` has zero kernel on multi-affine forms of
  each degree `k` with `n₀ < k ≤ 8` (`KernelZero`).

`KernelZero` at the sign characters is the content of the certificates `kernel-χ-k{4..8}`; it is
a hypothesis here. Not claimed: any kernel computation, O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm5Tower

open Function Finset MvPolynomial
open O2Thm5Segre

noncomputable section

variable {K : Type*} [Field K]

/-! ## Truncation of table cross polynomials -/

/-- **Truncation**: tables over `K[ε]` that agree modulo `ε^{n+1}` have cross polynomials whose
coefficients agree modulo `ε^{n+1}`. -/
theorem crossPolyV_coeff_eq_of_coeff_eq {V V' : Finset (Fin 8) → Polynomial K} {n : ℕ}
    (h : ∀ S k, k ≤ n → (V S).coeff k = (V' S).coeff k) (i j : Fin 4) (m : Fin 11 →₀ ℕ)
    {k : ℕ} (hk : k ≤ n) :
    ((crossPolyV V i j).coeff m).coeff k = ((crossPolyV V' i j).coeff m).coeff k := by
  set I : Ideal (Polynomial K) := Ideal.span {Polynomial.X ^ (n + 1)}
  have hdvd : ∀ a b : Polynomial K, Ideal.Quotient.mk I a = Ideal.Quotient.mk I b ↔
      Polynomial.X ^ (n + 1) ∣ a - b := fun a b ↦ by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hV : (Ideal.Quotient.mk I) ∘ V = (Ideal.Quotient.mk I) ∘ V' := by
    funext S
    refine (hdvd _ _).mpr (Polynomial.X_pow_dvd_iff.mpr fun d hd ↦ ?_)
    rw [Polynomial.coeff_sub, h S d (Nat.lt_succ_iff.mp hd), sub_self]
  have hmap := congrArg (fun F ↦ F.coeff m)
    ((map_crossPolyV V (Ideal.Quotient.mk I) i j).trans
      ((congrArg (fun W ↦ crossPolyV W i j) hV).trans (map_crossPolyV V' _ i j).symm))
  simp only [coeff_map] at hmap
  have := Polynomial.X_pow_dvd_iff.mp ((hdvd _ _).mp hmap) k (Nat.lt_succ_of_le hk)
  rwa [Polynomial.coeff_sub, sub_eq_zero] at this

/-! ## The dilation table in terms of homogeneous parts -/

theorem eval_smul_of_isHomogeneous {F : MvPolynomial (Fin 8) K} {n : ℕ}
    (hF : F.IsHomogeneous n) (t : K) (x : Fin 8 → K) :
    eval (fun k ↦ x k * t) F = t ^ n * eval x F := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg := hF.degree_eq_sum_deg_support hd
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hdeg]
  ring

theorem linePoly_zero_eq [Infinite K] (P : MvPolynomial (Fin 8) K) (b : Fin 8 → K) :
    linePoly P 0 b = ∑ d ∈ Finset.range (P.totalDegree + 1),
      Polynomial.C (eval b (homogeneousComponent d P)) * Polynomial.X ^ d := by
  refine Polynomial.funext fun ε ↦ ?_
  rw [eval_linePoly, Polynomial.eval_finsetSum]
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [zero_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  rw [eval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous d P), mul_comm]

theorem coeff_linePoly_zero [Infinite K] (P : MvPolynomial (Fin 8) K) (b : Fin 8 → K) (d : ℕ) :
    (linePoly P 0 b).coeff d = eval b (homogeneousComponent d P) := by
  rw [linePoly_zero_eq, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hd : d ≤ P.totalDegree
  · rw [Finset.sum_eq_single d]
    · simp
    · intro e _ he; simp [Ne.symm he]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)) h
  · rw [Finset.sum_eq_zero, homogeneousComponent_eq_zero _ _ (by omega), map_zero]
    intro e he
    have : e ≠ d := fun h ↦ hd (by rw [← h]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp he))
    simp [Ne.symm this]

/-- The dilation table at `0`: `ε^k`-coefficient `P_{k+1}(1_S)`. -/
theorem coeff_vTab_zero [Infinite K] (P : MvPolynomial (Fin 8) K) (S : Finset (Fin 8)) (k : ℕ) :
    (vTab P 0 S).coeff k = eval (boolVec S) (homogeneousComponent (k + 1) P) := by
  rw [vTab, Polynomial.coeff_divX, coeff_linePoly_zero]

/-! ## The linear operator `D_L` and the affine structure of the jets -/

/-- The table `L(1_S) + δ Q(1_S)` of the first jet of `P` plus `δ Q`. -/
def dTab (P Q : MvPolynomial (Fin 8) K) (S : Finset (Fin 8)) : Polynomial K :=
  Polynomial.C ((vTab P 0 S).eval 0) + Polynomial.X * Polynomial.C (MvPolynomial.eval (boolVec S) Q)

/-- **The linear operator `D_L`**: the `δ`-coefficients of the cross polynomials of `dTab P Q`
(`L` the first jet of `P`). -/
def DL (P Q : MvPolynomial (Fin 8) K) (j : Fin 4) (m : Fin 11 →₀ ℕ) : K :=
  ((crossPolyV (dTab P Q) 0 j).coeff m).coeff 1

/-- The substitution `δ ↦ εⁿ` and the jet coefficients. -/
theorem coeff_eval₂_X_pow (p : Polynomial (Polynomial K)) {n : ℕ} (hn : 1 ≤ n) :
    (p.eval₂ (RingHom.id _) (Polynomial.X ^ n)).coeff n =
      (p.eval 0).coeff n + (Polynomial.map (Polynomial.evalRingHom 0) p).coeff 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, Polynomial.coeff_add, hp, hq, Polynomial.eval_add,
      Polynomial.coeff_add, Polynomial.map_add, Polynomial.coeff_add]
    ring
  | monomial e a =>
    rw [Polynomial.eval₂_monomial, Polynomial.eval_monomial, Polynomial.map_monomial,
      Polynomial.coeff_monomial, RingHom.id_apply, ← pow_mul]
    rcases Nat.lt_trichotomy e 1 with he | rfl | he
    · obtain rfl : e = 0 := by omega
      simp
    · simp [Polynomial.coeff_mul_X_pow', Polynomial.coeff_zero_eq_eval_zero]
    · have h1 : (0 : Polynomial K) ^ e = 0 := zero_pow (by omega)
      have h2 : ¬ n * e ≤ n := by nlinarith
      simp [h1, Polynomial.coeff_mul_X_pow', h2, show e ≠ 1 by omega]

/-- **Affine structure of the jets** (Theorem 2(1)): if `P, P'` agree in degrees `≤ n`
(`n ≥ 1`), the difference of their `εⁿ` jets is `D_L` of the difference of their parts of
degree `n + 1`. -/
theorem jet_sub_eq_DL [Infinite K] {P P' : MvPolynomial (Fin 8) K} {n : ℕ} (hn : 1 ≤ n)
    (hagree : ∀ k ≤ n, homogeneousComponent k P = homogeneousComponent k P') (j : Fin 4)
    (m : Fin 11 →₀ ℕ) :
    ((crossPolyV (vTab P 0) 0 j).coeff m).coeff n -
        ((crossPolyV (vTab P' 0) 0 j).coeff m).coeff n =
      DL P' (homogeneousComponent (n + 1) P - homogeneousComponent (n + 1) P') j m := by
  set Q := homogeneousComponent (n + 1) P - homogeneousComponent (n + 1) P'
  set D : Finset (Fin 8) → K := fun S ↦ eval (boolVec S) Q
  set U : Finset (Fin 8) → Polynomial K :=
    fun S ↦ vTab P' 0 S + Polynomial.X ^ n * Polynomial.C (D S)
  -- truncation: `vTab P 0 ≡ U` modulo `ε^{n+1}`
  have hU : ∀ S k, k ≤ n → (vTab P 0 S).coeff k = (U S).coeff k := fun S k hk ↦ by
    simp only [U, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', coeff_vTab_zero, D, Q,
      Polynomial.coeff_C]
    rcases Nat.lt_or_ge k n with hlt | hge
    · rw [hagree (k + 1) (by omega)]
      simp [show ¬ n ≤ k by omega]
    · obtain rfl : k = n := le_antisymm hk hge
      simp [map_sub]
  rw [crossPolyV_coeff_eq_of_coeff_eq hU 0 j m le_rfl]
  -- the two-variable table
  set W : Finset (Fin 8) → Polynomial (Polynomial K) :=
    fun S ↦ Polynomial.C (vTab P' 0 S) + Polynomial.X * Polynomial.C (Polynomial.C (D S))
  set φ : Polynomial (Polynomial K) →+* Polynomial K :=
    Polynomial.eval₂RingHom (RingHom.id _) (Polynomial.X ^ n)
  set φ₀ : Polynomial (Polynomial K) →+* Polynomial K := Polynomial.evalRingHom 0
  set ψ : Polynomial (Polynomial K) →+* Polynomial K :=
    Polynomial.mapRingHom (Polynomial.evalRingHom 0)
  have hφ : φ ∘ W = U := by
    funext S
    simp only [comp_apply, φ, W, U, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add,
      Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X, RingHom.id_apply]
  have hφ₀ : φ₀ ∘ W = vTab P' 0 := by
    funext S; simp [φ₀, W]
  have hψ : ψ ∘ W = dTab P' Q := by
    funext S; simp [ψ, W, dTab, D]
  set p := (crossPolyV W 0 j).coeff m
  have e1 : (crossPolyV U 0 j).coeff m = φ p := by
    rw [← hφ, ← map_crossPolyV, coeff_map]
  have e2 : (crossPolyV (vTab P' 0) 0 j).coeff m = φ₀ p := by
    rw [← hφ₀, ← map_crossPolyV, coeff_map]
  have e3 : (crossPolyV (dTab P' Q) 0 j).coeff m = ψ p := by
    rw [← hψ, ← map_crossPolyV, coeff_map]
  rw [e1, e2, DL, e3]
  have := coeff_eval₂_X_pow p hn
  simp only [φ, φ₀, ψ, Polynomial.coe_eval₂RingHom, Polynomial.coe_evalRingHom,
    Polynomial.coe_mapRingHom] at this ⊢
  rw [this]
  ring

/-! ## Rigidity -/

/-- **Zero kernel of `D_L` in degree `k`** (on multi-affine forms; `L` the first jet of `P`). -/
def KernelZero (P : MvPolynomial (Fin 8) K) (k : ℕ) : Prop :=
  ∀ Q : MvPolynomial (Fin 8) K, Q.IsHomogeneous k → PolyMA Q → (∀ j m, DL P Q j m = 0) → Q = 0

theorem degreeOf_homogeneousComponent_le (P : MvPolynomial (Fin 8) K) (k : ℕ) (v : Fin 8) :
    (homogeneousComponent k P).degreeOf v ≤ P.degreeOf v := by
  rw [degreeOf_le_iff]
  intro m hm
  have hm' : m ∈ P.support := by
    rw [mem_support_iff, coeff_homogeneousComponent] at hm
    rw [mem_support_iff]
    split_ifs at hm with h
    · exact hm
    · exact absurd rfl hm
  exact monomial_le_degreeOf v hm'

theorem polyMA_homogeneousComponent {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (k : ℕ) :
    PolyMA (homogeneousComponent k P) := fun v ↦
  (degreeOf_homogeneousComponent_le P k v).trans (hP v)

theorem polyMA_sub {P P' : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hP' : PolyMA P') :
    PolyMA (P - P') := fun v ↦ by
  rw [sub_eq_add_neg]
  refine (degreeOf_add_le v _ _).trans (max_le (hP v) ?_)
  rw [degreeOf_neg]; exact hP' v

theorem homogeneousComponent_eq_zero_of_polyMA {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {k : ℕ} (hk : 8 < k) : homogeneousComponent k P = 0 := by
  refine homogeneousComponent_eq_zero' k P fun m hm h ↦ ?_
  have : m.degree ≤ 8 := by
    rw [Finsupp.degree_eq_sum]
    calc ∑ v, m v ≤ ∑ _v : Fin 8, 1 :=
          Finset.sum_le_sum fun v _ ↦ (monomial_le_degreeOf v hm).trans (hP v)
      _ = 8 := by simp
  omega

/-- **Rigidity** (Theorem 1(4)): two GA multi-affine rules with root `0` that agree in degrees
`≤ n₀` (`n₀ ≥ 1`) are equal, if `D_L` has zero kernel in every degree `n₀ < k ≤ 8`. -/
theorem eq_of_agree [Infinite K] {P P' : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hP' : PolyMA P') (hG : GenericAgree (evalP P)) (hG' : GenericAgree (evalP P'))
    (h0 : eval (fun _ ↦ (0 : K)) P = 0) (h0' : eval (fun _ ↦ (0 : K)) P' = 0) {n₀ : ℕ}
    (hn₀ : 1 ≤ n₀) (hagree : ∀ k ≤ n₀, homogeneousComponent k P = homogeneousComponent k P')
    (hker : ∀ k, n₀ < k → k ≤ 8 → KernelZero P' k) : P = P' := by
  have hall : ∀ k, homogeneousComponent k P = homogeneousComponent k P' := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases le_or_gt k n₀ with hk | hk
      · exact hagree k hk
      rcases le_or_gt k 8 with hk8 | hk8
      · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
        have hjet : ∀ j m, DL P' (homogeneousComponent (n + 1) P -
            homogeneousComponent (n + 1) P') j m = 0 := fun j m ↦ by
          rw [← jet_sub_eq_DL (by omega) (fun k hk ↦ ih k (by omega)) j m,
            crossPolyV_vTab_eq_zero hP hG h0 j, crossPolyV_vTab_eq_zero hP' hG' h0' j]
          simp
        have := hker (n + 1) hk hk8 _
          ((homogeneousComponent_isHomogeneous _ _).sub
            (homogeneousComponent_isHomogeneous _ _))
          (polyMA_sub (polyMA_homogeneousComponent hP _) (polyMA_homogeneousComponent hP' _))
          hjet
        exact sub_eq_zero.mp this
      · rw [homogeneousComponent_eq_zero_of_polyMA hP hk8,
          homogeneousComponent_eq_zero_of_polyMA hP' hk8]
  ext m
  have e : ∀ R : MvPolynomial (Fin 8) K,
      R.coeff m = (homogeneousComponent m.degree R).coeff m := fun R ↦ by
    simp [coeff_homogeneousComponent]
  rw [e P, e P', hall]

end

end IntegrableSystems.CubeType.O2Thm5Tower
