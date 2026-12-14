module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18WDiv
public import IntegrableSystems.Classification.CubeTypeO2ConjS2P191

/-!
# Proposition 86.11, GA step: the polynomial algebra (O2F-86r)

Jet tower `docs/conjectures/o2-jet-tower.md` §86.6, proof of Proposition 86.11.

* `psiClr m f = −(m₀X₅ + m₂)·∂₀f + (m₁X₅ + m₃)·f|_{X₀ = 0}`: for `f` affine in `X₀`, this is
  `(m₁X₅ + m₃)·f(X₀ := ψ⁻¹(X₅))` (`aeval_psiClr`), and `psiClr m f = 0` gives `N(X₀, X₅) ∣ f`
  (`dvd_of_psiClr`).
* `rename_coinc_ne_zero` (preliminary of the paper's proof): with the W-form
  `γ(X_v)·P = ∂₇P·N_v + (X_p − X_v)(X_q − X_v)·w`, `∂₇P` does not vanish on `{X_s = X_v}` (`s ∈ {p, q}`),
  else `(X_s − X_v) ∣ P`, against irreducibility.
* `cross_sep`: the separation step. If `g₀·A′ = g₁·B′` with `A′, B′` the renamed `∂₇P`, `P|_{X₇ = 0}`
  and `g₀, g₁` free of the renamed slot `0`, then `g₁ = 0` (`SolvedDep` at slot `0`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open Function MvPolynomial O2LevelIdeal O2ConjSInfra O2ConjS2

noncomputable section

variable {K : Type*} [Field K]

/-! ## Clearing `ψ` in slot `0` -/

/-- `(m₁X₅ + m₃)·f(X₀ := ψ⁻¹(X₅))` for `f` affine in `X₀`. -/
def psiClr (m : Fin 4 → K) (f : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  -(C (m 0) * X 5 + C (m 2)) * pderiv 0 f + (C (m 1) * X 5 + C (m 3)) * zs 0 f

theorem aeval_psiClr {L : Type*} [CommRing L] [Algebra K L] (m : Fin 4 → K)
    {f : MvPolynomial (Fin 8) K} (hf : Aff 0 f) (v : Fin 8 → L)
    (hv : (algebraMap K L (m 1) * v 5 + algebraMap K L (m 3)) * v 0 =
      -(algebraMap K L (m 0) * v 5 + algebraMap K L (m 2))) :
    aeval v (psiClr m f) = (algebraMap K L (m 1) * v 5 + algebraMap K L (m 3)) * aeval v f := by
  have e := congrArg (aeval v) hf.eq.1
  simp only [map_add, map_mul, aeval_X] at e
  rw [e, psiClr]
  simp only [map_add, map_mul, map_neg, aeval_X, aeval_C]
  linear_combination (-(aeval v (pderiv 0 f))) * hv

theorem zero_notMem_psiClr (m : Fin 4 → K) {f : MvPolynomial (Fin 8) K} (hf : Aff 0 f) :
    (0 : Fin 8) ∉ (psiClr m f).vars := by
  have hX : (0 : Fin 8) ∉ (X 5 : MvPolynomial (Fin 8) K).vars := by rw [vars_X]; decide
  have hl : ∀ a b : K, (0 : Fin 8) ∉ (C a * X 5 + C b : MvPolynomial (Fin 8) K).vars := fun a b ↦
    notMem_vars_add (notMem_vars_mul' (by rw [vars_C]; simp) hX) (by rw [vars_C]; simp)
  exact notMem_vars_add (notMem_vars_mul' (by rw [vars_neg]; exact hl _ _) hf.eq.2)
    (notMem_vars_mul' (hl _ _) (notMem_vars_zs_self 0 f))

theorem isCoprime_nX0_five {m : Fin 4 → K} (hm : mobDet m ≠ 0) :
    IsCoprime (nX0 m 5) (C (m 1) * X 5 + C (m 3) : MvPolynomial (Fin 8) K) := by
  have key : -C (m 1) * nX0 m 5 + (C (m 0) + C (m 1) * X 0) * (C (m 1) * X 5 + C (m 3)) =
      (C (mobDet m) : MvPolynomial (Fin 8) K) := by
    simp only [nX0, mobDet, map_sub, map_mul]; ring
  refine ⟨C (mobDet m)⁻¹ * -C (m 1), C (mobDet m)⁻¹ * (C (m 0) + C (m 1) * X 0), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, key, ← C_mul, inv_mul_cancel₀ hm, C_1]

/-- **`ψ`-vanishing gives the factor `N(X₀, X₅)`.** -/
theorem dvd_of_psiClr {m : Fin 4 → K} (hm : mobDet m ≠ 0) {f : MvPolynomial (Fin 8) K}
    (hf : Aff 0 f) (h : psiClr m f = 0) : nX0 m 5 ∣ f := by
  have e : (C (m 1) * X 5 + C (m 3)) * f = nX0 m 5 * pderiv 0 f := by
    rw [psiClr] at h
    have e0 := hf.eq.1
    simp only [nX0]
    linear_combination (C (m 1) * X 5 + C (m 3)) * e0 + h
  exact (isCoprime_nX0_five hm).dvd_of_dvd_mul_left ⟨_, e⟩

/-! ## `∂₇P` on a coincidence hyperplane -/

private theorem linX_ne_zero' {a b : K} (h : a ≠ 0 ∨ b ≠ 0) (u : Fin 8) :
    (C a + C b * X u : MvPolynomial (Fin 8) K) ≠ 0 := by
  intro h0
  have e0 := congrArg (MvPolynomial.eval (0 : Fin 8 → K)) h0
  have e1 := congrArg (pderiv u) h0
  simp [pderiv_X] at e0 e1
  rcases h with h | h
  · exact h e0
  · exact h e1

theorem rename_update_eq_self {s v : Fin 8} {g : MvPolynomial (Fin 8) K} (hg : s ∉ g.vars) :
    rename (update id s v) g = g := by
  rw [rename_eq_aeval]
  refine aeval_eq_self fun l hl ↦ ?_
  have : l ≠ s := by rintro rfl; exact hg hl
  simp [update_of_ne this]

/-- `P = (X_s − X_v)·∂_sP` when `P` vanishes on `X_s = X_v`. -/
theorem eq_mul_of_rename_update {s v : Fin 8} {P : MvPolynomial (Fin 8) K}
    (hs : Aff s P) (h : rename (update id s v) P = 0) : P = (X s - X v) * pderiv s P := by
  obtain ⟨e, h1⟩ := hs.eq
  have h0 := notMem_vars_zs_self s P
  have e' := congrArg (rename (update id s v)) e
  rw [map_add, map_mul, rename_X, update_self, rename_update_eq_self h1,
    rename_update_eq_self h0, h] at e'
  linear_combination e - e'

/-- **Preliminary of Proposition 86.11**: `∂₇P ≢ 0` on `{X_s = X_v}` for `s ∈ {p, q}`. -/
theorem rename_coinc_ne_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (hirr : Irreducible R)
    (hvars : R.vars = Finset.univ) {m : Fin 4 → K} (hm : mobDet m ≠ 0) {v s : Fin 8}
    {w : MvPolynomial (Fin 8) K}
    (hW : (C (m 0) + C (m 1) * X v) * R =
      pderiv 7 R * nV m v + (X (oth v).1 - X v) * (X (oth v).2 - X v) * w)
    (hs : s = (oth v).1 ∨ s = (oth v).2) (hsv : s ≠ v) (hs7 : s ≠ 7) (hv7 : v ≠ 7) :
    rename (update id s v) (pderiv 7 R) ≠ 0 := by
  intro h0
  have m01 : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
    by_contra h; push Not at h; apply hm; rw [mobDet, h.1, h.2]; ring
  have hκv : update id s v v = v := by rw [update_of_ne hsv.symm]; rfl
  have e := congrArg (rename (update id s v)) hW
  have hzero : rename (update id s v)
      ((X (oth v).1 - X v) * (X (oth v).2 - X v) : MvPolynomial (Fin 8) K) = 0 := by
    rcases hs with rfl | rfl
    · simp [hκv]
    · simp [hκv]
  rw [map_mul, map_add, map_mul, map_add, map_mul, h0, zero_mul, zero_add, map_mul, hzero,
    zero_mul] at e
  simp only [rename_C, rename_X, hκv] at e
  have hRz : rename (update id s v) R = 0 :=
    (mul_eq_zero.mp e).resolve_left (linX_ne_zero' m01 v)
  have hdec := eq_mul_of_rename_update (aff_of_degreeOf_le (hR s)) hRz
  rcases hirr.isUnit_or_isUnit hdec with hu | hu
  · obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have := congrArg (pderiv s) hr
    simp [pderiv_X, hsv] at this
  · obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    apply pderiv_seven_ne_zero hR hvars
    rw [hdec, hr]
    simp [pderiv_X, hs7.symm, hv7.symm]

/-! ## Separation of variables -/

/-- **Separation**: if `g₀·A′ = B′·g₁`, with `A′ = ∂₇P`, `B′ = P|_{X₇=0}` renamed by an injective `φ`
and `g₀, g₁` free of `φ 0`, then `g₁ = 0` (the solved value of `P` depends on slot `0`). -/
theorem cross_sep {σ : Type*} {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hirr : Irreducible P)
    (hv : P.vars = Finset.univ) {φ : Fin 8 → σ} (hφ : Injective φ) {g₀ g₁ : MvPolynomial σ K}
    (h₀ : φ 0 ∉ g₀.vars) (h₁ : φ 0 ∉ g₁.vars)
    (h : g₀ * rename φ (pderiv 7 P) = rename φ (zs 7 P) * g₁) : g₁ = 0 := by
  by_contra hg
  have hdep := solvedDep_rename hP hφ (solvedDep_of_irreducible hP hirr hv (s := 0) (by decide))
  set A := rename φ (pderiv 7 P)
  set B := rename φ (zs 7 P)
  have hd := congrArg (pderiv (φ 0)) h
  rw [pderiv_mul, pderiv_mul, pderiv_eq_zero_of_notMem_vars h₀,
    pderiv_eq_zero_of_notMem_vars h₁] at hd
  have key : g₁ * (A * pderiv (φ 0) B - B * pderiv (φ 0) A) = 0 := by
    linear_combination (-A) * hd + (pderiv (φ 0) A) * h
  apply hdep
  rw [map_neg]
  linear_combination -((mul_eq_zero.mp key).resolve_left hg)

end

end IntegrableSystems.CubeType.O2ConjS1
