module

public import IntegrableSystems.Classification.CubeTypeO2ConjS2Defs
public import IntegrableSystems.Classification.CubeTypeReversalTransport

/-!
# Möbius maps and the reversal on `W₂`

Tickets O2F-29 and O2F-30 of `docs/formalization/o2-tickets.json`.

* `pull4` and `cubePull_w2Poly` (O2F-29): a common Möbius map `g` acts on the normal form
  `w2Poly F` by `cubePull (w2Poly F) g = det(g)² · w2Poly (pull4 F g)`.
* `rename_gen_two_w2Poly_sigF`, `goodRule_rename_gen_two_iff` (O2F-30): the reversal on `W₂`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS2

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2LevelIdeal IntegrableSystems.CubeType.ReversalTransport

noncomputable section

variable {K : Type*} [Field K]

/-- The pullback of a four-variable polynomial by a common Möbius map `g`. -/
def pull4 (f : MvPolynomial (Fin 4) K) (g : K × K × K × K) : MvPolynomial (Fin 4) K :=
  ∑ S : Finset (Fin 4), C (f.coeff (IntegrableSystems.Multiaffine.squarefreeExponent S)) *
    (∏ k ∈ S, (C g.1 * X k + C g.2.1)) * ∏ k ∈ Sᶜ, (C g.2.2.1 * X k + C g.2.2.2)

section General

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Evaluation of a pullback: `∏ m_k · f(l_k / m_k)`. -/
theorem aeval_pullSum {E : Type*} [Field E] [Algebra K E] (f : MvPolynomial σ K)
    (hf : ∀ v, f.degreeOf v ≤ 1) (g : K × K × K × K) (y : σ → E)
    (hm : ∀ k, algebraMap K E g.2.2.1 * y k + algebraMap K E g.2.2.2 ≠ 0) :
    aeval y (∑ S : Finset σ, C (f.coeff (IntegrableSystems.Multiaffine.squarefreeExponent S)) *
      (∏ k ∈ S, (C g.1 * X k + C g.2.1)) * ∏ k ∈ Sᶜ, (C g.2.2.1 * X k + C g.2.2.2)) =
    (∏ k, (algebraMap K E g.2.2.1 * y k + algebraMap K E g.2.2.2)) *
      aeval (fun k ↦ (algebraMap K E g.1 * y k + algebraMap K E g.2.1) /
        (algebraMap K E g.2.2.1 * y k + algebraMap K E g.2.2.2)) f := by
  conv_rhs => rw [← IntegrableSystems.Multiaffine.polynomial_recover f hf]
  simp only [IntegrableSystems.Multiaffine.polynomial, IntegrableSystems.Multiaffine.recover,
    map_sum, map_mul, map_prod, map_add, aeval_C, aeval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hS : (∏ k ∈ S, (algebraMap K E g.2.2.1 * y k + algebraMap K E g.2.2.2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hm k
  have hprod : ∏ k, (algebraMap K E g.2.2.1 * y k + algebraMap K E g.2.2.2) =
      (∏ k ∈ S, (algebraMap K E g.2.2.1 * y k + algebraMap K E g.2.2.2)) *
        ∏ k ∈ Sᶜ, (algebraMap K E g.2.2.1 * y k + algebraMap K E g.2.2.2) :=
    (Finset.prod_mul_prod_compl S _).symm
  rw [hprod, Finset.prod_div_distrib]
  field_simp

/-- The algebraic core of the Möbius action on `W₂`: one block `(a, b)`. -/
theorem key_alg {E : Type*} [Field E] (u v w z : E) (y : Fin 8 → E)
    (hm : ∀ k, w * y k + z ≠ 0) (a b : Fin 2) (A : E) :
    (∏ k, (w * y k + z)) *
      ((![(u * y 1 + v) / (w * y 1 + z) - (u * y 3 + v) / (w * y 3 + z),
          (u * y 2 + v) / (w * y 2 + z) - (u * y 3 + v) / (w * y 3 + z)] a) *
       (![(u * y 4 + v) / (w * y 4 + z) - (u * y 6 + v) / (w * y 6 + z),
          (u * y 5 + v) / (w * y 5 + z) - (u * y 6 + v) / (w * y 6 + z)] b) * A) =
    (u * z - v * w) ^ 2 * ((![y 1 - y 3, y 2 - y 3] a) * (![y 4 - y 6, y 5 - y 6] b) *
      (∏ k : Fin 4, (w * y (levelArgs a b k) + z)) * A) := by
  have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
  have h4 := hm 4; have h5 := hm 5; have h6 := hm 6; have h7 := hm 7
  fin_cases a <;> fin_cases b <;>
    simp [Fin.prod_univ_eight, Fin.prod_univ_four, levelArgs, barSlot, barSlot'] <;>
    field_simp <;> ring

end General

/-- `w2Poly F` is multi-affine when every `F a b` is. -/
theorem polyMA_w2Poly {F : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K}
    (hF : ∀ a b v, (F a b).degreeOf v ≤ 1) : PolyMA (w2Poly F) := by
  intro v
  unfold w2Poly
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun a _ ↦ ?_)
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun b _ ↦ ?_)
  have hr : (rename (levelArgs a b) (F a b)).degreeOf v ≤ if v ∈ Set.range (levelArgs a b) then 1 else 0 := by
    split_ifs with hv
    · obtain ⟨t, rfl⟩ := hv
      rw [degreeOf_rename_of_injective (by fin_cases a <;> fin_cases b <;> decide)]
      exact hF a b t
    · refine (degreeOf_eq_zero_of_notMem ?_).le
      intro hmem
      obtain ⟨t, -, ht⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
      exact hv ⟨t, ht⟩
  have hdl : (dl a : MvPolynomial (Fin 8) K).degreeOf v ≤ if v = ![1, 2] a ∨ v = 3 then 1 else 0 := by
    fin_cases a <;> simp only [dl, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    refine (degreeOf_sub_le _ _ _).trans ?_ <;>
    simp [degreeOf_X] <;> fin_cases v <;> simp
  have hdl' : (dl' b : MvPolynomial (Fin 8) K).degreeOf v ≤ if v = ![4, 5] b ∨ v = 6 then 1 else 0 := by
    fin_cases b <;> simp only [dl', Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    refine (degreeOf_sub_le _ _ _).trans ?_ <;>
    simp [degreeOf_X] <;> fin_cases v <;> simp
  have hmul : (dl a * dl' b * rename (levelArgs a b) (F a b) : MvPolynomial (Fin 8) K).degreeOf v ≤
      (dl a : MvPolynomial (Fin 8) K).degreeOf v + (dl' b : MvPolynomial (Fin 8) K).degreeOf v +
        (rename (levelArgs a b) (F a b)).degreeOf v :=
    (degreeOf_mul_le _ _ _).trans (Nat.add_le_add_right (degreeOf_mul_le _ _ _) _)
  refine hmul.trans ?_
  have := hdl; have := hdl'; have := hr
  fin_cases a <;> fin_cases b <;> fin_cases v <;> simp_all [levelArgs, barSlot, barSlot']

theorem aeval_dl {E : Type*} [CommRing E] [Algebra K E] (y : Fin 8 → E) (a : Fin 2) :
    aeval y (dl a : MvPolynomial (Fin 8) K) = ![y 1 - y 3, y 2 - y 3] a := by
  fin_cases a <;> simp [dl]

theorem aeval_dl' {E : Type*} [CommRing E] [Algebra K E] (y : Fin 8 → E) (b : Fin 2) :
    aeval y (dl' b : MvPolynomial (Fin 8) K) = ![y 4 - y 6, y 5 - y 6] b := by
  fin_cases b <;> simp [dl']

theorem linear_ne_zero {k : Fin 8} {w z : K} (h : w ≠ 0 ∨ z ≠ 0) :
    (C w * X k + C z : MvPolynomial (Fin 8) K) ≠ 0 := by
  intro h0
  have e0 := congrArg (MvPolynomial.eval (0 : Fin 8 → K)) h0
  have e1 := congrArg (MvPolynomial.eval (Pi.single k (1 : K))) h0
  simp at e0 e1
  rcases h with h | h
  · exact h (by simpa [e0] using e1)
  · exact h e0

/-- **Möbius maps on `W₂`** (O2F-29, nondegenerate case): `cubePull (w2Poly F) g =
det(g)² · w2Poly (pull4 F g)` when `(w, z) ≠ 0`. -/
theorem cubePull_w2Poly_of_ne {F : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K}
    (hF : ∀ a b v, (F a b).degreeOf v ≤ 1) (g : K × K × K × K)
    (hg : g.2.2.1 ≠ 0 ∨ g.2.2.2 ≠ 0) :
    cubePull (w2Poly F) (fun _ ↦ g) = C (gdet g ^ 2) * w2Poly (fun a b ↦ pull4 (F a b) g) := by
  classical
  let E := FractionRing (MvPolynomial (Fin 8) K)
  let y : Fin 8 → E := fun k ↦ algebraMap (MvPolynomial (Fin 8) K) E (X k)
  have hinj : Function.Injective (aeval y : MvPolynomial (Fin 8) K →ₐ[K] E) := by
    have : (aeval y : MvPolynomial (Fin 8) K →ₐ[K] E) =
        IsScalarTower.toAlgHom K (MvPolynomial (Fin 8) K) E := by
      ext k; simp [y]
    rw [this]; exact IsFractionRing.injective (MvPolynomial (Fin 8) K) E
  have hc : ∀ c : K, algebraMap (MvPolynomial (Fin 8) K) E (C c) = algebraMap K E c := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 8) K) E, MvPolynomial.algebraMap_eq]
  have hm : ∀ k, algebraMap K E g.2.2.1 * y k + algebraMap K E g.2.2.2 ≠ 0 := by
    intro k
    have : algebraMap K E g.2.2.1 * y k + algebraMap K E g.2.2.2 =
        algebraMap (MvPolynomial (Fin 8) K) E (C g.2.2.1 * X k + C g.2.2.2) := by
      simp [y, hc]
    rw [this]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ E)).mpr (linear_ne_zero hg)
  refine hinj ((aeval_pullSum (w2Poly F) (polyMA_w2Poly hF) g y hm).trans ?_)
  have hm' : ∀ a b (k : Fin 4), algebraMap K E g.2.2.1 * (y ∘ levelArgs a b) k +
      algebraMap K E g.2.2.2 ≠ 0 := fun a b k ↦ hm _
  have hp : ∀ a b, aeval (y ∘ levelArgs a b) (pull4 (F a b) g) =
      (∏ k : Fin 4, (algebraMap K E g.2.2.1 * y (levelArgs a b k) + algebraMap K E g.2.2.2)) *
        aeval ((fun k ↦ (algebraMap K E g.1 * y k + algebraMap K E g.2.1) /
          (algebraMap K E g.2.2.1 * y k + algebraMap K E g.2.2.2)) ∘ levelArgs a b) (F a b) :=
    fun a b ↦ aeval_pullSum (F a b) (hF a b) g (y ∘ levelArgs a b) (hm' a b)
  simp only [w2Poly, map_mul, map_sum, aeval_rename, aeval_dl, aeval_dl', aeval_C, hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have := key_alg (algebraMap K E g.1) (algebraMap K E g.2.1) (algebraMap K E g.2.2.1)
    (algebraMap K E g.2.2.2) y hm a b
    (aeval ((fun k ↦ (algebraMap K E g.1 * y k + algebraMap K E g.2.1) /
          (algebraMap K E g.2.2.1 * y k + algebraMap K E g.2.2.2)) ∘ levelArgs a b) (F a b))
  simp only [gdet, map_pow, map_sub, map_mul]
  linear_combination this

/-! ### Multi-affinity, linearity -/

theorem degreeOf_prod_affine_le (v : Fin 4) (T : Finset (Fin 4)) (a : K × K) :
    (∏ k ∈ T, (C (a.1) * X k + C (a.2) : MvPolynomial (Fin 4) K)).degreeOf v ≤
      if v ∈ T then 1 else 0 := by
  refine (degreeOf_prod_le v T _).trans ?_
  refine (Finset.sum_le_sum fun k _ ↦ (?_ : _ ≤ if k = v then 1 else 0)).trans ?_
  · refine (degreeOf_add_le v _ _).trans ?_
    rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
    refine (degreeOf_C_mul_le _ v a.1).trans ?_
    rw [degreeOf_X]
    by_cases h : v = k
    · subst h; simp
    · simp [h, Ne.symm h]
  · rw [Finset.sum_ite_eq']

theorem ma4_pull4 (f : MvPolynomial (Fin 4) K) (g : K × K × K × K) : MA4 (pull4 f g) := by
  intro v
  unfold pull4
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  refine (degreeOf_mul_le v _ _).trans ?_
  have h1 := (degreeOf_C_mul_le (∏ k ∈ S, (C g.1 * X k + C g.2.1 : MvPolynomial (Fin 4) K)) v
    (f.coeff (IntegrableSystems.Multiaffine.squarefreeExponent S))).trans
    (degreeOf_prod_affine_le v S (g.1, g.2.1))
  have h2 := degreeOf_prod_affine_le v Sᶜ (g.2.2.1, g.2.2.2)
  have h3 : (if v ∈ S then 1 else 0) + (if v ∈ Sᶜ then 1 else 0) = 1 := by
    by_cases hv : v ∈ S <;> simp [hv]
  simp only at h1 h2
  omega

theorem pull4_C_mul (c : K) (f : MvPolynomial (Fin 4) K) (g : K × K × K × K) :
    pull4 (C c * f) g = C c * pull4 f g := by
  simp only [pull4, coeff_C_mul, C_mul, Finset.mul_sum, mul_assoc]

theorem pull4_zero (g : K × K × K × K) : pull4 (0 : MvPolynomial (Fin 4) K) g = 0 := by
  simp [pull4]

/-- The Case J shape is preserved: `pull4 (jF f) = jF (pull4 f)`. -/
theorem pull4_jF (f : MvPolynomial (Fin 4) K) (g : K × K × K × K) (a b : Fin 2) :
    pull4 (jF f a b) g = jF (pull4 f g) a b := by
  simp only [jF, pull4_C_mul]

/-- **Möbius maps on `W₂`** (O2F-29), for a nondegenerate map. -/
theorem cubePull_w2Poly {F : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K}
    (hF : ∀ a b v, (F a b).degreeOf v ≤ 1) (g : K × K × K × K) (hg : gdet g ≠ 0) :
    cubePull (w2Poly F) (fun _ ↦ g) = C (gdet g ^ 2) * w2Poly (fun a b ↦ pull4 (F a b) g) := by
  refine cubePull_w2Poly_of_ne hF g ?_
  by_contra h
  obtain ⟨h1, h2⟩ := not_or.mp h
  exact hg (by simp [gdet, not_not.mp h1, not_not.mp h2])

/-! ## O2F-30: the reversal on `W₂` -/

/-- The corner value `P(X₀, X_i, X′_j, X₇)` of a four-variable polynomial. -/
def cor (P : MvPolynomial (Fin 4) K) (i j : Fin 8) : MvPolynomial (Fin 8) K :=
  rename ![0, i, j, 7] P

theorem cor_add (P Q : MvPolynomial (Fin 4) K) (i j : Fin 8) :
    cor (P + Q) i j = cor P i j + cor Q i j := by simp [cor]

theorem cor_neg (P : MvPolynomial (Fin 4) K) (i j : Fin 8) : cor (-P) i j = -cor P i j := by
  simp [cor]

theorem rename_levelArgs (P : MvPolynomial (Fin 4) K) (a b : Fin 2) :
    rename (levelArgs a b) P = cor P (barSlot a) (barSlot' b) := rfl

theorem gen2_0 : Symmetry.gen 2 0 = 0 := rfl
theorem gen2_1 : Symmetry.gen 2 1 = 3 := rfl
theorem gen2_2 : Symmetry.gen 2 2 = 2 := rfl
theorem gen2_3 : Symmetry.gen 2 3 = 1 := rfl
theorem gen2_4 : Symmetry.gen 2 4 = 6 := rfl
theorem gen2_5 : Symmetry.gen 2 5 = 5 := rfl
theorem gen2_6 : Symmetry.gen 2 6 = 4 := rfl
theorem gen2_7 : Symmetry.gen 2 7 = 7 := rfl

theorem rename_gen_two_cor (P : MvPolynomial (Fin 4) K) (i j : Fin 8) :
    rename (Symmetry.gen 2) (cor P i j) = cor P (Symmetry.gen 2 i) (Symmetry.gen 2 j) := by
  simp only [cor, rename_rename]
  congr 2
  funext t
  fin_cases t <;> simp [gen2_0, gen2_7]

theorem rename_update_congr {k : Fin 4} {P : MvPolynomial (Fin 4) K} (hk : k ∉ P.vars)
    (l : Fin 4 → Fin 8) (u v : Fin 8) :
    rename (Function.update l k u) P = rename (Function.update l k v) P := by
  have := hom_congr_vars (f₁ := (rename (Function.update l k u) :
      MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 8) K).toRingHom)
    (f₂ := (rename (Function.update l k v) :
      MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 8) K).toRingHom)
    (p₁ := P) (p₂ := P) (RingHom.ext fun r ↦ by simp) (fun i hi _ ↦ by
      have : i ≠ k := fun h ↦ hk (h ▸ hi)
      simp [Function.update_of_ne this]) rfl
  simpa using this

/-- Interpolation: a polynomial of degree at most one in `X_k` satisfies the affine identity
`(a − b) p(c) = (c − b) p(a) − (c − a) p(b)`. -/
theorem interp {k : Fin 4} {P : MvPolynomial (Fin 4) K} (hP : Aff k P) (l : Fin 4 → Fin 8)
    (u v w : Fin 8) :
    (X u - X v) * rename (Function.update l k w) P =
      (X w - X v) * rename (Function.update l k u) P -
        (X w - X u) * rename (Function.update l k v) P := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hP
  have ea : ∀ t, rename (Function.update l k t) a = rename (Function.update l k u) a :=
    fun t ↦ rename_update_congr ha l t u
  have eb : ∀ t, rename (Function.update l k t) b = rename (Function.update l k u) b :=
    fun t ↦ rename_update_congr hb l t u
  simp only [map_add, map_mul, rename_X, Function.update_self, ea, eb]
  ring

theorem interp1 {P : MvPolynomial (Fin 4) K} (hP : MA4 P) (j u v w : Fin 8) :
    (X u - X v) * cor P w j = (X w - X v) * cor P u j - (X w - X u) * cor P v j := by
  have h := interp (aff_of_degreeOf_le (hP 1)) ![0, 0, j, 7] u v w
  have e : ∀ t, cor P t j = rename (Function.update ![0, 0, j, 7] 1 t) P := fun t ↦ by
    simp only [cor]; congr 2; funext i; fin_cases i <;> simp
  simpa only [e] using h

theorem interp2 {P : MvPolynomial (Fin 4) K} (hP : MA4 P) (i u v w : Fin 8) :
    (X u - X v) * cor P i w = (X w - X v) * cor P i u - (X w - X u) * cor P i v := by
  have h := interp (aff_of_degreeOf_le (hP 2)) ![0, i, 0, 7] u v w
  have e : ∀ t, cor P i t = rename (Function.update ![0, i, 0, 7] 2 t) P := fun t ↦ by
    simp only [cor]; congr 2; funext i; fin_cases i <;> simp
  simpa only [e] using h

/-- **The reversal on `W₂`** (O2F-30; the paper's affine identity needs multi-affinity, so the
hypotheses `MA4` are added to the ticket's statement). -/
theorem rename_gen_two_w2Poly_sigF {f S₁ S₂ S₃ : MvPolynomial (Fin 4) K}
    (hf : MA4 f) (h1 : MA4 S₁) (h2 : MA4 S₂) (h3 : MA4 S₃) :
    rename (Symmetry.gen 2) (w2Poly (sigF f S₁ S₂ S₃)) =
      w2Poly (sigF (-(f + S₁ + S₂ + S₃)) S₃ S₂ S₁) := by
  simp only [w2Poly, sigF, Fin.sum_univ_two, map_add, map_mul, rename_levelArgs, dl, dl', barSlot,
    barSlot', rename_gen_two_cor]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, rename_X, gen2_1, gen2_2, gen2_3,
    gen2_4, gen2_5, gen2_6, cor_add, cor_neg]
  linear_combination (X 4 - X 6) * interp1 hf 5 1 2 3 + (X 4 - X 6) * interp1 h1 5 1 2 3 +
    (X 4 - X 5) * interp1 h2 6 1 2 3 + (X 1 - X 3) * interp2 hf 2 4 5 6 +
    (X 3 - X 2) * interp2 h2 1 4 5 6 + (X 1 - X 3) * interp2 h2 2 4 5 6 +
    (X 1 - X 3) * interp2 h3 2 4 5 6

theorem rename_gen_two_rename_gen_two (R : MvPolynomial (Fin 8) K) :
    rename (Symmetry.gen 2) (rename (Symmetry.gen 2) R) = R := by
  rw [rename_rename]
  have : (⇑(Symmetry.gen 2) ∘ ⇑(Symmetry.gen 2) : Fin 8 → Fin 8) = id := by
    funext k; fin_cases k <;> rfl
  rw [this, rename_id]
  rfl

theorem polyMA_rename_gen_two {R : MvPolynomial (Fin 8) K} (h : PolyMA R) :
    PolyMA (rename (Symmetry.gen 2) R) := by
  intro v
  obtain ⟨j, rfl⟩ := (Symmetry.gen 2).surjective v
  rw [degreeOf_rename_of_injective (Symmetry.gen 2).injective]
  exact h j

/-- **Reversal preserves good rules** (O2F-30). -/
theorem goodRule_rename_gen_two_iff (R : MvPolynomial (Fin 8) K) :
    GoodRule (rename (Symmetry.gen 2) R) ↔ GoodRule R := by
  constructor
  · rintro ⟨hm, hi, hv, hg⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := polyMA_rename_gen_two hm
      rwa [rename_gen_two_rename_gen_two] at this
    · exact (irreducible_rename_iff R).mp hi
    · have := vars_rename_eq_univ _ hv
      rwa [rename_gen_two_rename_gen_two] at this
    · exact (genericAgree_rename_iff R).mp hg
  · rintro ⟨hm, hi, hv, hg⟩
    exact ⟨polyMA_rename_gen_two hm, (irreducible_rename_iff R).mpr hi,
      vars_rename_eq_univ R hv, (genericAgree_rename_iff R).mpr hg⟩

end

end IntegrableSystems.CubeType.O2ConjS2
