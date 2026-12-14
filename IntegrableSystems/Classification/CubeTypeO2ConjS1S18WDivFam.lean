module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18WDivGA

/-!
# Proposition 86.11, GA step: the two coefficients and the data on `{x₁ = x₄}` (O2F-86r)

Jet tower `docs/conjectures/o2-jet-tower.md` §86.6, proof of Proposition 86.11.

For `P` vanishing on `Π₂`, `P = (X₄ − X₆)·a + (X₅ − X₆)·b` (`block_decomp`, `a = cA 4 5 6 P` free of
`X₄, X₆`, `b = cB 4 5 6 P` free of `X₅, X₆`), and `c = a + b(X₄ := X₅)` (`cC`). On a cube with
`X₅ = X₆` the rule is `(X₄ − X₆)·a` (`aeval_aType`); with `X₄ = X₅` it is `(X₅ − X₆)·c` (`aeval_cType`).
`div_of_dvd_ac`: `N(X₀, X₅) ∣ a` and `N(X₀, X₅) ∣ c` give the two divisibilities of `Prop86_11Div`.

On the hyperplane `{x₁ = x₄}` (data `z14`, for `v = 1, 3`): the cubes `124`, `134` have value `ψ(x₄)`,
`up-1` has `X₅ = X₆ = ψ(X₀)` (`a`), `up-4` has `X₄ = X₅ = ψ(X₀)` (`c`), and `up-2` is generic.
`dvd_a_z14`, `dvd_c_z14`: `N(X₀, X₅)` divides `a` and `c` (steps (i)–(iii) of the paper).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2LevelIdeal O2ConjSInfra O2ConjS2

noncomputable section

variable {K : Type*} [Field K]

/-! ## The coefficients `a`, `c` -/

/-- `c = a + b(X₄ := X₅)`: the rule on `X₄ = X₅` is `(X₅ − X₆)·c`. -/
def cC (R : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  cA 4 5 6 R + rename (update id 4 5) (cB 4 5 6 R)

section Coeff

variable {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (h0 : tauB 4 5 6 R = 0)
include hR h0

theorem bd456 : R = (X 4 - X 6) * cA 4 5 6 R + (X 5 - X 6) * cB 4 5 6 R :=
  block_decomp (by decide) (by decide) (by decide) (aff_of_degreeOf_le (hR 4))
    (aff_of_degreeOf_le (hR 5)) (aff_of_degreeOf_le (hR 6)) h0

theorem aeval_aType {L : Type*} [CommRing L] [Algebra K L] (pt : Fin 8 → L) (h56 : pt 5 = pt 6) :
    aeval pt R = (pt 4 - pt 6) * aeval pt (cA 4 5 6 R) := by
  conv_lhs => rw [bd456 hR h0]
  simp [h56]

theorem aeval_cType {L : Type*} [CommRing L] [Algebra K L] (pt : Fin 8 → L) (h45 : pt 4 = pt 5) :
    aeval pt R = (pt 5 - pt 6) * aeval pt (cC R) := by
  have e : pt ∘ update id 4 5 = pt := by
    funext k
    by_cases hk : k = 4
    · subst hk; simp [h45]
    · simp [update_of_ne hk]
  conv_lhs => rw [bd456 hR h0]
  rw [cC, map_add (aeval pt) (cA 4 5 6 R), aeval_rename, e]
  simp [h45]; ring

theorem vars_cA : (cA 4 5 6 R).vars ⊆ {0, 1, 2, 3, 5, 7} := by
  intro k hk
  have h4 := cA_i (c := 6) (show (4 : Fin 8) ≠ 5 by decide) (aff_of_degreeOf_le (hR 4))
  have h6 := cA_c (show (4 : Fin 8) ≠ 6 by decide) (show (5 : Fin 8) ≠ 6 by decide)
    (aff_of_degreeOf_le (hR 6))
  fin_cases k <;> simp_all

theorem vars_cC : (cC R).vars ⊆ {0, 1, 2, 3, 5, 7} := by
  intro k hk
  rcases Finset.mem_union.mp (vars_add_subset _ _ hk) with h | h
  · exact vars_cA hR h0 h
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ h)
    have h5 := cB_j (c := 6) (show (4 : Fin 8) ≠ 5 by decide) (aff_of_degreeOf_le (hR 5))
    have h6 := cB_c (show (4 : Fin 8) ≠ 6 by decide) (show (5 : Fin 8) ≠ 6 by decide)
      (aff_of_degreeOf_le (hR 6))
    fin_cases a <;> simp_all

theorem aff_cA {k : Fin 8} (hk : k ∈ ({0, 1, 2, 3, 7} : Finset (Fin 8))) : Aff k (cA 4 5 6 R) := by
  refine cA_aff ?_ ?_ ?_ (aff_of_degreeOf_le (hR k)) <;> fin_cases hk <;> decide

theorem aff_cC {k : Fin 8} (hk : k ∈ ({0, 1, 2, 3, 7} : Finset (Fin 8))) : Aff k (cC R) := by
  have hb : Aff k (cB 4 5 6 R) := by
    refine cB_aff ?_ ?_ ?_ (aff_of_degreeOf_le (hR k)) <;> fin_cases hk <;> decide
  have hk4 : k ≠ 4 := by fin_cases hk <;> decide
  have hk5 : k ≠ 5 := by fin_cases hk <;> decide
  obtain ⟨p, q, hp, hq, e⟩ := hb
  have hκk : update id 4 5 k = k := by rw [update_of_ne hk4]; rfl
  have nk : ∀ g : MvPolynomial (Fin 8) K, k ∉ g.vars → k ∉ (rename (update id 4 5) g).vars :=
    fun g hg hm ↦ by
      obtain ⟨a, ha, hak⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
      by_cases ha4 : a = 4
      · subst ha4; exact hk5 (by simpa using hak.symm)
      · rw [update_of_ne ha4] at hak; exact hg (hak ▸ ha)
  obtain ⟨p', q', hp', hq', e'⟩ := aff_cA hR h0 hk
  refine ⟨p' + rename (update id 4 5) p, q' + rename (update id 4 5) q,
    notMem_vars_add hp' (nk p hp), notMem_vars_add hq' (nk q hq), ?_⟩
  rw [cC, e', e, map_add, map_mul, rename_X, hκk]; ring

/-- **The two divisibilities** from `N(X₀, X₅) ∣ a` and `N(X₀, X₅) ∣ c`. -/
theorem div_of_dvd_ac {m : Fin 4 → K} (ha : nX0 m 5 ∣ cA 4 5 6 R) (hc : nX0 m 5 ∣ cC R) :
    nX0 m 6 ∣ aeval (update X 5 (X 6)) R ∧ nX0 m 6 ∣ aeval (update X 4 (X 6)) R := by
  have hN : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (X 6)) (nX0 m 5) = nX0 m 6 := by
    simp [nX0]
  have hb : nX0 m 5 ∣ rename (update id 4 5) (cB 4 5 6 R) := by
    have := dvd_sub hc ha
    rwa [cC, add_sub_cancel_left] at this
  constructor
  · rw [bd456 hR h0, map_add, map_mul, map_mul]
    simp only [map_sub, aeval_X, update_self, update_of_ne (show (4 : Fin 8) ≠ 5 by decide),
      update_of_ne (show (6 : Fin 8) ≠ 5 by decide), sub_self, zero_mul, add_zero]
    rw [← hN]
    exact dvd_mul_of_dvd_right (map_dvd _ ha) _
  · have e : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (X 6)) (cB 4 5 6 R) =
        aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 (X 6))
          (rename (update id 4 5) (cB 4 5 6 R)) := by
      rw [aeval_rename]
      refine aeval_congr_vars fun k hk ↦ ?_
      have h5 := cB_j (c := 6) (show (4 : Fin 8) ≠ 5 by decide) (aff_of_degreeOf_le (hR 5))
      have h6 := cB_c (show (4 : Fin 8) ≠ 6 by decide) (show (5 : Fin 8) ≠ 6 by decide)
        (aff_of_degreeOf_le (hR 6))
      fin_cases k <;> simp_all [update]
    rw [bd456 hR h0, map_add, map_mul, map_mul]
    simp only [map_sub, aeval_X, update_self, update_of_ne (show (5 : Fin 8) ≠ 4 by decide),
      update_of_ne (show (6 : Fin 8) ≠ 4 by decide), sub_self, zero_mul, zero_add]
    rw [e, ← hN]
    exact dvd_mul_of_dvd_right (map_dvd _ hb) _

end Coeff

/-! ## Generic and coincidence lower cubes -/

/-- A coincidence lower cube: its slope is a renaming of `∂₇P` restricted to `X_s = X_v`. -/
theorem loA_coinc_ne_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {z : Fin 11 → RatFn (Fin 11) K}
    {ℓ : Fin 4} {φ ρ : Fin 8 → Fin 11} {s v : Fin 8}
    (hpt : ∀ t, loPt z ℓ t = update (fun j ↦ xvar (φ j)) 7 t) (hφ : φ = ρ ∘ update id s v)
    (hρ : Injective ρ) (hc : rename (update id s v) (pderiv 7 R) ≠ 0) : loA R z ℓ ≠ 0 := by
  rw [(lo_generic hR hpt).2, hφ, ← rename_rename]
  exact algebraMap_rat_ne_zero (rename_ne_zero hρ hc)

theorem loA_generic_ne_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hv : R.vars = univ)
    {z : Fin 11 → RatFn (Fin 11) K} {ℓ : Fin 4} {φ : Fin 8 → Fin 11}
    (hpt : ∀ t, loPt z ℓ t = update (fun j ↦ xvar (φ j)) 7 t) (hφ : Injective φ) :
    loA R z ℓ ≠ 0 := by
  rw [(lo_generic hR hpt).2]
  exact algebraMap_rat_ne_zero (rename_ne_zero hφ (pderiv_seven_ne_zero hR hv))

theorem loVal_generic {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {z : Fin 11 → RatFn (Fin 11) K} {ℓ : Fin 4} {φ : Fin 8 → Fin 11}
    (hpt : ∀ t, loPt z ℓ t = update (fun j ↦ xvar (φ j)) 7 t) :
    loVal R z ℓ = ratio (-rename φ (zs 7 R)) (rename φ (pderiv 7 R)) :=
  loVal_eq_ratio (lo_generic hR hpt).1 (lo_generic hR hpt).2

/-- The solved value `ψ(t_k)` of a coincidence cube, as a ratio. -/
def psiR (m : Fin 4 → K) (k : Fin 11) : RatFn (Fin 11) K :=
  ratio (-(C (m 2) + C (m 3) * X k)) (C (m 0) + C (m 1) * X k)

theorem loVal_coinc {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {m : Fin 4 → K}
    (hm : mobDet m ≠ 0) {v : Fin 8} {w : MvPolynomial (Fin 8) K}
    (hW : (C (m 0) + C (m 1) * X v) * R =
      pderiv 7 R * nV m v + (X (oth v).1 - X v) * (X (oth v).2 - X v) * w)
    {z : Fin 11 → RatFn (Fin 11) K} {ℓ : Fin 4} (hA : loA R z ℓ ≠ 0) {k : Fin 11}
    (hk : loPt z ℓ 0 v = xvar k)
    (hs : loPt z ℓ 0 (oth v).1 = loPt z ℓ 0 v ∨ loPt z ℓ 0 (oth v).2 = loPt z ℓ 0 v)
    (hv7 : v ≠ 7) (hp7 : (oth v).1 ≠ 7) (hq7 : (oth v).2 ≠ 7) :
    loVal R z ℓ = psiR m k := by
  rw [loVal_eq_psi_of_wform hR hW z ℓ hA hs hv7 hp7 hq7 (by rw [hk]; exact gam_xv_ne_zero hm k),
    hk, psi_xv_eq_ratio, psiR]

theorem psiR_eq (m : Fin 4 → K) (k : Fin 11) :
    psiR m k = -(algebraMap K (RatFn (Fin 11) K) (m 2) + algebraMap K _ (m 3) * xvar k) /
      (algebraMap K _ (m 0) + algebraMap K _ (m 1) * xvar k) := by
  rw [psiR, psi_xv_eq_ratio]

theorem psiR_rel {m : Fin 4 → K} (hm : mobDet m ≠ 0) (k : Fin 11) :
    (algebraMap K (RatFn (Fin 11) K) (m 1) * psiR m k + algebraMap K _ (m 3)) * xvar k =
      -(algebraMap K _ (m 0) * psiR m k + algebraMap K _ (m 2)) := by
  rw [psiR_eq]; exact psi_rel hm k

/-! ## Entries of a triangular table -/

theorem tab_gen {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hirr : Irreducible R)
    (hv : R.vars = univ) {φ : Fin 8 → Fin 11} (hφ : Injective φ) {S : Finset (Fin 11)}
    (hS : ∀ a, φ a ∈ S) (s : Fin 8) (hs : s ≠ 7) :
    ((-rename φ (zs 7 R)).vars ⊆ S ∧ (rename φ (pderiv 7 R)).vars ⊆ S) ∧
      rename φ (pderiv 7 R) ≠ 0 ∧
      rename φ (pderiv 7 R) * pderiv (φ s) (-rename φ (zs 7 R)) ≠
        -rename φ (zs 7 R) * pderiv (φ s) (rename φ (pderiv 7 R)) :=
  ⟨⟨by rw [vars_neg]; exact vars_rename_sub hS _, vars_rename_sub hS _⟩,
    rename_ne_zero hφ (pderiv_seven_ne_zero hR hv),
    solvedDep_rename hR hφ (solvedDep_of_irreducible hR hirr hv hs)⟩

theorem tab_psi {m : Fin 4 → K} (hm : mobDet m ≠ 0) (k : Fin 11) :
    ((-(C (m 2) + C (m 3) * X k) : MvPolynomial (Fin 11) K).vars ⊆ {k} ∧
      (C (m 0) + C (m 1) * X k : MvPolynomial (Fin 11) K).vars ⊆ {k}) ∧
      (C (m 0) + C (m 1) * X k : MvPolynomial (Fin 11) K) ≠ 0 ∧
      (C (m 0) + C (m 1) * X k : MvPolynomial (Fin 11) K) * pderiv k (-(C (m 2) + C (m 3) * X k)) ≠
        -(C (m 2) + C (m 3) * X k) * pderiv k (C (m 0) + C (m 1) * X k) :=
  ⟨⟨by rw [vars_neg]; exact vars_lin_sub _ _ _, vars_lin_sub _ _ _⟩, lin_ne_zero' hm k,
    psi_self hm k⟩

theorem tab_var (k : Fin 11) :
    ((X k : MvPolynomial (Fin 11) K).vars ⊆ {k} ∧ (1 : MvPolynomial (Fin 11) K).vars ⊆ {k}) ∧
      (1 : MvPolynomial (Fin 11) K) ≠ 0 ∧
      (1 : MvPolynomial (Fin 11) K) * pderiv k (X k) ≠ X k * pderiv k 1 :=
  ⟨⟨by rw [vars_X], by rw [vars_one]; exact Finset.empty_subset _⟩, one_ne_zero, var_self k⟩

theorem sub_ne_zero_of_algInd {Y : Fin 9 → RatFn (Fin 11) K} (hY : AlgebraicIndependent K Y)
    {a b : Fin 9} (hab : a ≠ b) : Y a - Y b ≠ 0 := by
  have := aeval_ne_zero_of_algInd hY (show (X a - X b : MvPolynomial (Fin 9) K) ≠ 0 from
    sub_ne_zero.mpr fun e ↦ hab (X_injective e))
  simpa using this

/-! ## The hyperplane `{x₁ = x₄}` -/

def pi14 : Fin 11 → Fin 11 := ![0, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10]

def z14 : Fin 11 → RatFn (Fin 11) K := fun k ↦ xvar (pi14 k)

def f123a : Fin 8 → Fin 11 := ![0, 4, 2, 3, 5, 6, 8, 1]
def f124a : Fin 8 → Fin 11 := ![0, 4, 2, 4, 5, 7, 9, 10]
def f134a : Fin 8 → Fin 11 := ![0, 4, 3, 4, 6, 7, 10, 2]
def f234a : Fin 8 → Fin 11 := ![0, 2, 3, 4, 8, 9, 10, 1]

theorem z14_lo0 (t : RatFn (Fin 11) K) :
    loPt (z14 (K := K)) 0 t = update (fun j ↦ xvar (f123a j)) 7 t := by
  funext j; fin_cases j <;> simp [loPt, loIdx, z14, pi14, f123a, update]

theorem z14_lo1 (t : RatFn (Fin 11) K) :
    loPt (z14 (K := K)) 1 t = update (fun j ↦ xvar (f124a j)) 7 t := by
  funext j; fin_cases j <;> simp [loPt, loIdx, z14, pi14, f124a, update]

theorem z14_lo2 (t : RatFn (Fin 11) K) :
    loPt (z14 (K := K)) 2 t = update (fun j ↦ xvar (f134a j)) 7 t := by
  funext j; fin_cases j <;> simp [loPt, loIdx, z14, pi14, f134a, update]

theorem z14_lo3 (t : RatFn (Fin 11) K) :
    loPt (z14 (K := K)) 3 t = update (fun j ↦ xvar (f234a j)) 7 t := by
  funext j; fin_cases j <;> simp [loPt, loIdx, z14, pi14, f234a, update]

/-- `∂₇P ≢ 0` on `{X₁ = X₃}`, for `v = 1, 3`. -/
theorem coinc13 {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hirr : Irreducible R)
    (hvars : R.vars = univ) {m : Fin 4 → K} (hm : mobDet m ≠ 0) {v : Fin 8} (hv : v = 1 ∨ v = 3)
    {w : MvPolynomial (Fin 8) K}
    (hW : (C (m 0) + C (m 1) * X v) * R =
      pderiv 7 R * nV m v + (X (oth v).1 - X v) * (X (oth v).2 - X v) * w) :
    rename (update id 1 3) (pderiv 7 R) ≠ 0 := by
  rcases hv with rfl | rfl
  · have h := rename_coinc_ne_zero hR hirr hvars hm hW (s := 3) (Or.inr rfl) (by decide)
      (by decide) (by decide)
    intro h0
    apply h
    have e : (update id 3 1 : Fin 8 → Fin 8) = ![0, 3, 2, 1, 4, 5, 6, 7] ∘ update id 1 3 := by
      decide
    rw [e, ← rename_rename, h0, map_zero]
  · exact rename_coinc_ne_zero hR hirr hvars hm hW (s := 1) (Or.inl rfl) (by decide)
      (by decide) (by decide)

theorem z14_hA {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hv : R.vars = univ)
    (h13 : rename (update id 1 3) (pderiv 7 R) ≠ 0) : ∀ ℓ, loA R (z14 (K := K)) ℓ ≠ 0 := by
  intro ℓ
  fin_cases ℓ
  · exact loA_generic_ne_zero hR hv z14_lo0 (by decide)
  · exact loA_coinc_ne_zero hR z14_lo1 (ρ := ![0, 1, 2, 4, 5, 7, 9, 10]) (by decide) (by decide) h13
  · exact loA_coinc_ne_zero hR z14_lo2 (ρ := ![0, 1, 3, 4, 6, 7, 10, 2]) (by decide) (by decide) h13
  · exact loA_generic_ne_zero hR hv z14_lo3 (by decide)

end

end IntegrableSystems.CubeType.O2ConjS1
