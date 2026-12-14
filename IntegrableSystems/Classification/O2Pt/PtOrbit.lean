module

public import IntegrableSystems.Classification.CubeTypeU0PtMerge
public import IntegrableSystems.Classification.CubeTypeO2SepFamilies
public import IntegrableSystems.Classification.CubeTypeO2SepAssembly

/-!
# O2-pt Core Orbit Infrastructure and the `LatticeClosed` Barrier

This module establishes the foundational structural theorems for `U0PtEquiv` (declared steps plus
affine lattice point transformations `LatticeStep`):

* `gpow`, `affPowMat`, `affPowMat_eq_gpow`: matrix powers for `2×2` Möbius data and affine powers.
* `evalP_cubePull_affPowMat`: `latticeAct μ t (evalP P)` is the polynomial pullback by
  `v ↦ affPowMat μ t (vertexWt v)`.
* `LatticeStep.symm`: every lattice step is reversible (`LatticeStep Q Q' → LatticeStep Q' Q`).
* `mobEquiv_of_u0PtEquiv`: over an infinite field, `U0PtEquiv (evalP P) (evalP P')` implies
  `MobEquiv P P'`. Immediate corollaries:
  - `pairRankLE_iff_of_u0PtEquiv` (pair-rank bounds are `O2-pt` invariants),
  - `u0Kind_eq_of_u0PtEquiv` (affine, Miwa, and edge quadrics are pairwise `O2-pt`-separated),
  - `not_u0PtEquiv_u0Family_binomialPoly` (no Miwa or edge quadric is `O2-pt`-equivalent to a
    quartic binomial),
  - `irrFull_iff_of_u0PtEquiv` & `not_u0PtEquiv_guardedNF_irrFull` (cross-sector separation between
    guarded rules and irreducible full-support rules under `U0PtEquiv`).
* **Master Conjugation Identity** (`gmul_gpow_eq_gsc_gpow_gmul` and `cubePull_comOrbit_gpow`):
  for any `h` with `gdet h ≠ 0` and `m = h · g · adj(h)`,
  `cubePull (cubePull R (const h)) (v ↦ g^{|v|}) = (det h)⁻¹² · cubePull (cubePull R (v ↦ m^{|v|})) (const h)`.
* **`LatticeClosed` & `comOrbitSet_of_u0PtEquiv`**: the `O2-pt` analogue of `TwistClosed`.
  Combined with `latticeClosed_of_stabilizer`, proving that a `ρ`-closed family `𝓡` bounds its
  entire `U0PtEquiv` class reduces purely to checking `cubePull R (v ↦ m^{|v|}) ∈ ComOrbit 𝓡`
  for `m` in the common Möbius stabilizer of `R ∈ 𝓡`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Pt

open Function Finset MvPolynomial
open IntegrableSystems.CubeType IntegrableSystems.CubeType.MixedSectorInvariant
  IntegrableSystems.CubeType.MixedContentGuard IntegrableSystems.CubeType.O2SepFamilies

noncomputable section

variable {K : Type*} [Field K]

/-! ## `2×2` matrix powers and affine lattice matrices -/

/-- Scalar multiplication of a `2×2` Möbius matrix datum. -/
def gsc (s : K) (g : K × K × K × K) : K × K × K × K :=
  (s * g.1, s * g.2.1, s * g.2.2.1, s * g.2.2.2)

/-- Natural-number power of a `2×2` Möbius matrix datum under `gmul`. -/
def gpow (g : K × K × K × K) : ℕ → K × K × K × K
  | 0 => (1, 0, 0, 1)
  | k + 1 => gmul (gpow g k) g

@[simp] theorem gpow_zero (g : K × K × K × K) : gpow g 0 = (1, 0, 0, 1) := rfl

@[simp] theorem gpow_succ (g : K × K × K × K) (k : ℕ) :
    gpow g (k + 1) = gmul (gpow g k) g := rfl

theorem gpow_one (g : K × K × K × K) : gpow g 1 = g := by
  obtain ⟨a, b, c, d⟩ := g
  simp [gpow, gmul]

theorem gmul_assoc' (g h k : K × K × K × K) :
    gmul (gmul g h) k = gmul g (gmul h k) := by
  obtain ⟨a, b, c, d⟩ := g
  obtain ⟨e, f, i, j⟩ := h
  obtain ⟨u, v, w, z⟩ := k
  simp only [gmul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem gmul_gsc_left (s : K) (g h : K × K × K × K) :
    gmul (gsc s g) h = gsc s (gmul g h) := by
  obtain ⟨a, b, c, d⟩ := g
  obtain ⟨e, f, i, j⟩ := h
  simp only [gmul, gsc, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem gmul_gsc_right (s : K) (g h : K × K × K × K) :
    gmul g (gsc s h) = gsc s (gmul g h) := by
  obtain ⟨a, b, c, d⟩ := g
  obtain ⟨e, f, i, j⟩ := h
  simp only [gmul, gsc, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem gsc_gsc (s t : K) (g : K × K × K × K) :
    gsc s (gsc t g) = gsc (s * t) g := by
  obtain ⟨a, b, c, d⟩ := g
  simp only [gsc, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem gsc_one (g : K × K × K × K) : gsc (1 : K) g = g := by
  obtain ⟨a, b, c, d⟩ := g
  simp [gsc]

theorem gmul_id_left (g : K × K × K × K) : gmul (1, 0, 0, 1) g = g := by
  obtain ⟨a, b, c, d⟩ := g
  simp [gmul]

theorem gmul_id_right (g : K × K × K × K) : gmul g (1, 0, 0, 1) = g := by
  obtain ⟨a, b, c, d⟩ := g
  simp [gmul]

theorem gdet_gpow (g : K × K × K × K) (k : ℕ) : gdet (gpow g k) = gdet g ^ k := by
  induction k with
  | zero => simp [gpow, gdet]
  | succ k ih => rw [gpow_succ, gdet_gmul, ih, pow_succ]

theorem gpow_succ_left (g : K × K × K × K) (k : ℕ) :
    gpow g (k + 1) = gmul g (gpow g k) := by
  induction k with
  | zero => rw [gpow_one, gpow_zero, gmul_id_right]
  | succ k ih => rw [gpow_succ, ih, gmul_assoc', ← gpow_succ, ih]

/-- The matrix of `affPow μ t k`: `(μ^k, t ∑_{i<k} μ^i, 0, 1)`. -/
def affPowMat (μ t : K) (k : ℕ) : K × K × K × K :=
  (μ ^ k, t * ∑ i ∈ Finset.range k, μ ^ i, 0, 1)

theorem affPowMat_eq_gpow (μ t : K) (k : ℕ) :
    affPowMat μ t k = gpow (μ, t, 0, 1) k := by
  induction k with
  | zero => simp [affPowMat, gpow]
  | succ k ih =>
    rw [gpow_succ, ← ih]
    simp only [affPowMat, gmul, Prod.mk.injEq]
    refine ⟨by ring, ?_, by ring, by ring⟩
    rw [Finset.sum_range_succ, mul_add]
    ring

theorem gdet_affPowMat (μ t : K) (k : ℕ) : gdet (affPowMat μ t k) = μ ^ k := by
  simp [affPowMat, gdet]

theorem evalP_cubePull_affPowMat (P : MvPolynomial (Fin 8) K) (hP : PolyMA P) (μ t : K) :
    evalP (cubePull P (fun v ↦ affPowMat μ t (vertexWt v))) = latticeAct μ t (evalP P) := by
  funext f
  simp only [evalP, latticeAct, affPow, eval_cubePull, affPowMat]
  have h1 : ∀ S : Finset (Fin 8),
      (∏ k ∈ Sᶜ, ((0 : K) * f k + 1)) = 1 := fun S ↦ prod_eq_one fun k _ ↦ by ring
  unfold homogC
  simp only [h1, mul_one]
  conv_rhs => rw [← Multiaffine.polynomial_recover P hP]
  simp [Multiaffine.polynomial, Multiaffine.recover, map_sum, map_mul, map_prod, eval_C, eval_X]

theorem cubePull_gsc (P : MvPolynomial (Fin 8) K) (s : Fin 8 → K)
    (μ : Fin 8 → K × K × K × K) :
    cubePull P (fun k ↦ gsc (s k) (μ k)) = C (∏ k, s k) * cubePull P μ := by
  simp only [cubePull, gsc, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  have h1 : ∏ k ∈ S, (C (s k * (μ k).1) * X k + C (s k * (μ k).2.1)) =
      C (∏ k ∈ S, s k) * ∏ k ∈ S, (C (μ k).1 * X k + C (μ k).2.1) := by
    rw [map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ ↦ ?_
    simp only [map_mul]; ring
  have h2 : ∏ k ∈ Sᶜ, (C (s k * (μ k).2.2.1) * X k + C (s k * (μ k).2.2.2)) =
      C (∏ k ∈ Sᶜ, s k) * ∏ k ∈ Sᶜ, (C (μ k).2.2.1 * X k + C (μ k).2.2.2) := by
    rw [map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ ↦ ?_
    simp only [map_mul]; ring
  rw [h1, h2, ← prod_mul_prod_compl S s, map_mul]
  ring

theorem sum_vertexWt : ∑ v : Fin 8, vertexWt v = 12 := by decide

/-- **Master Matrix Identity**: for `gdet h ≠ 0` and `m = h · g · adj(h)`,
`h · g^k = (det h)^{-k} · m^k · h` for every `k : ℕ`. -/
theorem gmul_gpow_eq_gsc_gpow_gmul {h : K × K × K × K} (hh : gdet h ≠ 0)
    (g : K × K × K × K) (k : ℕ) :
    gmul h (gpow g k) =
      gsc ((gdet h)⁻¹ ^ k) (gmul (gpow (gmul (gmul h g) (gadj h)) k) h) := by
  set m := gmul (gmul h g) (gadj h) with hm
  have hstep : gmul h g = gsc (gdet h)⁻¹ (gmul m h) := by
    obtain ⟨u, v, w, z⟩ := h
    obtain ⟨a, b, c, d⟩ := g
    simp only [hm, gmul, gadj, gsc, gdet, Prod.mk.injEq] at hh ⊢
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [eq_inv_mul_iff_mul_eq₀ hh]; ring
  induction k with
  | zero =>
    rw [gpow_zero, gpow_zero, pow_zero, gmul_id_right, gmul_id_left, gsc_one]
  | succ k ih =>
    rw [gpow_succ, ← gmul_assoc', ih, gmul_gsc_left, gmul_assoc', hstep,
      gmul_gsc_right, gsc_gsc, ← gmul_assoc', ← gpow_succ, pow_succ]

/-- **Master Polynomial Identity**: conjugating a weight-level power pullback by a common Möbius
map `h` pulls `h` to the outside and replaces `g` by `m = h · g · adj(h)`. -/
theorem cubePull_comOrbit_gpow {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {h : K × K × K × K} (hh : gdet h ≠ 0) (g : K × K × K × K) :
    cubePull (cubePull R (fun _ ↦ h)) (fun v ↦ gpow g (vertexWt v)) =
      C ((gdet h)⁻¹ ^ 12) *
        cubePull (cubePull R (fun v ↦ gpow (gmul (gmul h g) (gadj h)) (vertexWt v)))
          (fun _ ↦ h) := by
  rw [cubePull_cubePull hR, cubePull_cubePull hR]
  have heq : (fun v : Fin 8 ↦ gmul h (gpow g (vertexWt v))) =
      fun v ↦ gsc ((gdet h)⁻¹ ^ vertexWt v)
        (gmul (gpow (gmul (gmul h g) (gadj h)) (vertexWt v)) h) := by
    funext v; exact gmul_gpow_eq_gsc_gpow_gmul hh g (vertexWt v)
  rw [heq, cubePull_gsc, Finset.prod_pow_eq_pow_sum, sum_vertexWt]

/-- Common affine symmetry of a common-orbit image `C c * cubePull R (const h)` produces a common
Möbius stabilizer element `m = h · (μ, t, 0, 1) · adj(h)` of `R`. -/
theorem stabilizer_of_comOrbit_aff [Infinite K] {R P : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {c μ t κ : K} (hc : c ≠ 0) (hμ : μ ≠ 0) (hκ : κ ≠ 0) {h : K × K × K × K} (hh : gdet h ≠ 0)
    (hP : P = C c * cubePull R (fun _ ↦ h))
    (hinv : ∀ f, evalP P (fun v ↦ μ * f v + t) = κ * evalP P f) :
    let m := gmul (gmul h (μ, t, 0, 1)) (gadj h)
    gdet m ≠ 0 ∧
      cubePull R (fun _ ↦ m) = C (κ * gdet h ^ 8) * R ∧
      cubePull P (fun v ↦ affPowMat μ t (vertexWt v)) =
        C (c * (gdet h)⁻¹ ^ 12) *
          cubePull (cubePull R (fun v ↦ gpow m (vertexWt v))) (fun _ ↦ h) := by
  intro m
  have hm_det : gdet m ≠ 0 := by
    change gdet (gmul (gmul h (μ, t, 0, 1)) (gadj h)) ≠ 0
    rw [gdet_gmul, gdet_gmul, gdet_gadj]
    have hμt : gdet (μ, t, 0, 1) = μ := by simp [gdet]
    rw [hμt]
    exact mul_ne_zero (mul_ne_zero hh hμ) hh
  have hP_MA : PolyMA P := by
    rw [hP]; exact fun v ↦ (degreeOf_C_mul_le _ v c).trans (polyMA_cubePull R _ v)
  have hP_aff : cubePull P (fun _ ↦ (μ, t, 0, 1)) = C κ * P := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [eval_cubePull, map_mul, eval_C]
    have h1 : ∀ S : Finset (Fin 8), (∏ k ∈ Sᶜ, ((0 : K) * x k + 1)) = 1 :=
      fun S ↦ prod_eq_one fun k _ ↦ by ring
    unfold homogC
    simp only [h1, mul_one]
    have h2 : ∑ S : Finset (Fin 8), P.coeff (Multiaffine.squarefreeExponent S) *
        ∏ k ∈ S, (μ * x k + t) = evalP P (fun k ↦ μ * x k + t) := by
      simp only [evalP]
      conv_rhs => rw [← Multiaffine.polynomial_recover P hP_MA]
      simp [Multiaffine.polynomial, Multiaffine.recover, map_sum, map_mul, map_prod, eval_C, eval_X]
    rw [h2, hinv x, evalP]
  have hR_stab : cubePull R (fun _ ↦ m) = C (κ * gdet h ^ 8) * R := by
    have h1 : cubePull (cubePull P (fun _ ↦ (μ, t, 0, 1))) (fun _ ↦ gadj h) =
        cubePull (C κ * P) (fun _ ↦ gadj h) := congrArg (fun Q ↦ cubePull Q (fun _ ↦ gadj h)) hP_aff
    rw [hP, cubePull_C_mul, cubePull_C_mul, cubePull_C_mul, cubePull_C_mul,
      cubePull_cubePull hR, cubePull_cubePull hR, cubePull_cubePull hR] at h1
    have hs := cubePull_scalar_all hR (fun _ ↦ gdet h)
    simp only [prod_const, card_univ, Fintype.card_fin] at hs
    have he1 : (fun _ : Fin 8 ↦ gmul h (gadj h)) = fun _ ↦ (gdet h, 0, 0, gdet h) := by
      funext _; exact gmul_gadj h
    have he2 : (fun _ : Fin 8 ↦ gmul (gmul h (μ, t, 0, 1)) (gadj h)) = fun _ ↦ m := rfl
    rw [he1, he2, hs] at h1
    have h2 := congrArg (C c⁻¹ * ·) h1
    simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul] at h2
    rw [h2]
    congr 2
    field_simp
  have hlat : cubePull P (fun v ↦ affPowMat μ t (vertexWt v)) =
      C (c * (gdet h)⁻¹ ^ 12) *
        cubePull (cubePull R (fun v ↦ gpow m (vertexWt v))) (fun _ ↦ h) := by
    rw [hP, cubePull_C_mul]
    have he : (fun v : Fin 8 ↦ affPowMat μ t (vertexWt v)) =
        fun v ↦ gpow (μ, t, 0, 1) (vertexWt v) := by
      funext v; exact affPowMat_eq_gpow μ t (vertexWt v)
    rw [he, cubePull_comOrbit_gpow hR hh (μ, t, 0, 1), ← mul_assoc, ← C_mul]
  exact ⟨hm_det, hR_stab, hlat⟩

/-! ## Symmetry of `LatticeStep` -/

/-- `g^{k+1}(x) = g^k(g(x))`. -/
theorem affPow_succ_right (μ t : K) (k : ℕ) (x : K) :
    affPow μ t (k + 1) x = affPow μ t k (μ * x + t) := by
  simp only [affPow, Finset.sum_range_succ, pow_succ]
  ring

/-- `g^k` commutes with `g⁻¹`. -/
theorem affPow_comm_inv {μ : K} (hμ : μ ≠ 0) (t : K) (k : ℕ) (x : K) :
    affPow μ t k (μ⁻¹ * x + -(μ⁻¹ * t)) = μ⁻¹ * affPow μ t k x + -(μ⁻¹ * t) := by
  have h1 : μ * affPow μ t k (μ⁻¹ * x + -(μ⁻¹ * t)) + t = affPow μ t k x := by
    rw [affPow_succ, affPow_succ_right]
    congr 1
    field_simp
    ring
  have h2 : μ * (μ⁻¹ * affPow μ t k x + -(μ⁻¹ * t)) + t = affPow μ t k x := by
    field_simp
    ring
  apply mul_left_cancel₀ hμ
  linear_combination h1 - h2

/-- `(g^k) ∘ ((g⁻¹)^k) = id`. -/
theorem affPow_inv_right {μ : K} (hμ : μ ≠ 0) (t : K) (k : ℕ) (x : K) :
    affPow μ t k (affPow μ⁻¹ (-(μ⁻¹ * t)) k x) = x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [← affPow_succ, affPow_succ_right, ih]
    field_simp
    ring

/-- **Reversibility of lattice steps**: `LatticeStep` is symmetric. -/
theorem latticeStep_symm {Q Q' : (Fin 8 → K) → K} (h : LatticeStep Q Q') :
    LatticeStep Q' Q := by
  obtain ⟨hQ, μ, t, κ, hμ, hκ, hinv, rfl⟩ := h
  refine ⟨multiAffine_latticeAct μ t hQ, μ⁻¹, -(μ⁻¹ * t), κ⁻¹, inv_ne_zero hμ, inv_ne_zero hκ,
    fun f ↦ ?_, ?_⟩
  · have hQinv : ∀ u : Fin 8 → K, Q (fun v ↦ μ⁻¹ * u v + -(μ⁻¹ * t)) = κ⁻¹ * Q u := by
      intro u
      have h1 := hinv (fun v ↦ μ⁻¹ * u v + -(μ⁻¹ * t))
      have he : (fun v ↦ μ * (μ⁻¹ * u v + -(μ⁻¹ * t)) + t) = u := by
        funext v; field_simp; ring
      rw [he] at h1
      rw [h1, inv_mul_cancel_left₀ hκ]
    simp only [latticeAct]
    have he : (fun v ↦ affPow μ t (vertexWt v) (μ⁻¹ * f v + -(μ⁻¹ * t))) =
        fun v ↦ μ⁻¹ * affPow μ t (vertexWt v) (f v) + -(μ⁻¹ * t) := by
      funext v; exact affPow_comm_inv hμ t (vertexWt v) (f v)
    rw [he, hQinv]
  · funext f
    simp only [latticeAct]
    congr 1
    funext v
    exact (affPow_inv_right hμ t (vertexWt v) (f v)).symm

/-! ## `U0PtEquiv` implies `MobEquiv`, and `IrrFull` invariance -/

/-- Multi-affinity is preserved by `U0PtStep` and `U0PtEquiv`. -/
theorem multiAffine_iff_of_u0PtEquiv {Q Q' : (Fin 8 → K) → K} (h : U0PtEquiv Q Q') :
    MultiAffine Q ↔ MultiAffine Q' := by
  induction h with
  | rel x y hs =>
    rcases hs with hs | hs
    · exact iff_of_true hs.1 hs.2.1
    · exact iff_of_true hs.1 (multiAffine_of_latticeStep hs)
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- One `U0PtStep` between polynomial evaluations is a cube pullback with nonzero slot
determinants, or the reversal `ρ = Symmetry.gen 2`. -/
theorem u0PtStep_polynomial [Infinite K] {P P' : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hP' : PolyMA P') (h : U0PtStep (evalP P) (evalP P')) :
    (∃ μ : Fin 8 → K × K × K × K, (∀ k, gdet (μ k) ≠ 0) ∧ P' = cubePull P μ) ∨
      P' = rename (Symmetry.gen 2) P := by
  rcases h with hd | hl
  · exact u0DeclStep_polynomial hP hP' hd
  · obtain ⟨-, μ, t, -, hμ, -, -, heq⟩ := hl
    left
    refine ⟨fun v ↦ affPowMat μ t (vertexWt v),
      fun v ↦ by rw [gdet_affPowMat]; exact pow_ne_zero _ hμ, ?_⟩
    refine MvPolynomial.funext fun x ↦ ?_
    have h1 := congrFun heq x
    have h2 := congrFun (evalP_cubePull_affPowMat P hP μ t) x
    simpa [evalP] using h1.trans h2.symm

/-- **`U0PtEquiv` implies `MobEquiv`** between multi-affine polynomials over an infinite field. -/
theorem mobEquiv_of_u0PtEquiv [Infinite K] {P P' : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hP' : PolyMA P') (h : U0PtEquiv (evalP P) (evalP P')) :
    MobEquiv P P' := by
  suffices ∀ {Q Q' : (Fin 8 → K) → K}, U0PtEquiv Q Q' →
      ∀ A B : MvPolynomial (Fin 8) K, PolyMA A → PolyMA B →
        evalP A = Q → evalP B = Q' → MobEquiv A B by
    exact this h P P' hP hP' rfl rfl
  intro Q Q' hQ
  induction hQ with
  | rel x y hs =>
    intro A B hA hB hx hy
    subst hx hy
    rcases u0PtStep_polynomial hA hB hs with ⟨μ, hμ, rfl⟩ | rfl
    · exact mobEquiv_cubePull hA hμ
    · exact Relation.EqvGen.rel _ _ (MobStep.perm (Symmetry.gen 2).injective hA)
  | refl x =>
    intro A B _ _ hx hy
    have e : A = B := MvPolynomial.funext fun f ↦ congrFun (hx.trans hy.symm) f
    subst e; exact Relation.EqvGen.refl A
  | symm x y _ ih =>
    intro A B hA hB hx hy
    exact Relation.EqvGen.symm _ _ (ih B A hB hA hy hx)
  | trans x y z hxy _ ih₁ ih₂ =>
    intro A B hA hB hx hz
    have hy : MultiAffine y :=
      (multiAffine_iff_of_u0PtEquiv hxy).mp (hx ▸ multiAffine_evalP hA)
    obtain ⟨C, hC, hy'⟩ := exists_polyMA_evalP_of_multiAffine hy
    exact Relation.EqvGen.trans _ _ _ (ih₁ A C hA hC hx hy') (ih₂ C B hC hB hy' hz)

/-- **Pair-rank bounds are `O2-pt` invariants** (infinite field). -/
theorem pairRankLE_iff_of_u0PtEquiv [Infinite K] {P P' : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hP' : PolyMA P') (h : U0PtEquiv (evalP P) (evalP P')) (n : ℕ) :
    PairRankLE n P ↔ PairRankLE n P' :=
  (mobEquiv_of_u0PtEquiv hP hP' h).pairRankLE_iff hP n

/-- **The degree-`≤ 2` branch kind (`affine`, `miwa`, `edge`) is an `O2-pt` invariant**
(infinite field). -/
theorem u0Kind_eq_of_u0PtEquiv [Infinite K] {k l : U0Kind} {R R' : MvPolynomial (Fin 8) K}
    (hR : U0Family k R) (hR' : U0Family l R') (h : U0PtEquiv (evalP R) (evalP R')) :
    k = l :=
  u0Kind_eq_of_mobEquiv hR hR' (mobEquiv_of_u0PtEquiv hR.polyMA hR'.polyMA h)

/-- **No Miwa form or edge quadric is `O2-pt`-equivalent to a polynomial with all pair ranks `≤ 2`**
(in particular, no quartic binomial). -/
theorem not_u0PtEquiv_of_pairRankLE_two [Infinite K] {k : U0Kind} (hk : k ≠ .affine)
    {R P : MvPolynomial (Fin 8) K} (hR : U0Family k R) (hP : PolyMA P) (h2 : PairRankLE 2 P) :
    ¬ U0PtEquiv (evalP R) (evalP P) := by
  intro h
  have := (pairRankLE_iff_of_u0PtEquiv hR.polyMA hP h 2).mpr h2
  cases k with
  | affine => exact hk rfl
  | miwa => exact not_pairRankLE_two_miwa hR this
  | edge => exact not_pairRankLE_two_edge hR this

theorem not_u0PtEquiv_u0Family_binomialPoly [Infinite K] {k : U0Kind} (hk : k ≠ .affine)
    {R : MvPolynomial (Fin 8) K} (hR : U0Family k R) (i : Fin 35) (κ : K) :
    ¬ U0PtEquiv (evalP R) (evalP (QuarticBinomials.binomialPoly i κ)) :=
  not_u0PtEquiv_of_pairRankLE_two hk hR (QuarticBinomials.polyMA_binomialPoly i κ)
    (pairRankLE_two_binomialPoly i κ)

/-- **`IrrFull` (irreducibility + full support) is an `O2-pt` invariant** (infinite field). -/
theorem irrFull_iff_of_u0PtEquiv [Infinite K] {P P' : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hP' : PolyMA P') (h : U0PtEquiv (evalP P) (evalP P')) :
    IrrFull P ↔ IrrFull P' := by
  suffices ∀ {Q Q' : (Fin 8 → K) → K}, U0PtEquiv Q Q' →
      ∀ A B : MvPolynomial (Fin 8) K, PolyMA A → PolyMA B →
        evalP A = Q → evalP B = Q' → (IrrFull A ↔ IrrFull B) by
    exact this h P P' hP hP' rfl rfl
  intro Q Q' hQ
  induction hQ with
  | rel x y hs =>
    intro A B hA hB hx hy
    subst hx hy
    rcases u0PtStep_polynomial hA hB hs with ⟨μ, hμ, rfl⟩ | rfl
    · constructor
      · intro hI; exact irrFull_cubePull hA hI hμ
      · intro hI
        have h1 := irrFull_cubePull (polyMA_cubePull A μ) hI
          (fun k ↦ by rw [gdet_gadj]; exact hμ k)
        rw [cubePull_cubePull hA] at h1
        have he : (fun k ↦ gmul (μ k) (gadj (μ k))) = fun k ↦ (gdet (μ k), 0, 0, gdet (μ k)) := by
          funext k; exact gmul_gadj (μ k)
        rw [he, cubePull_scalar_all hA] at h1
        have hd : (∏ k, gdet (μ k)) ≠ 0 := prod_ne_zero_iff.mpr fun k _ ↦ hμ k
        have h2 := irrFull_C_mul_iff hd |>.mp h1
        exact h2
    · exact irrFull_rename_equiv (Symmetry.gen 2) |>.symm
  | refl x =>
    intro A B _ _ hx hy
    have e : A = B := MvPolynomial.funext fun f ↦ congrFun (hx.trans hy.symm) f
    subst e; exact Iff.rfl
  | symm _ _ _ ih =>
    intro A B hA hB hx hy
    exact (ih B A hB hA hy hx).symm
  | trans x y z hxy _ ih₁ ih₂ =>
    intro A B hA hB hx hz
    have hy : MultiAffine y :=
      (multiAffine_iff_of_u0PtEquiv hxy).mp (hx ▸ multiAffine_evalP hA)
    obtain ⟨C, hC, hy'⟩ := exists_polyMA_evalP_of_multiAffine hy
    exact (ih₁ A C hA hC hx hy').trans (ih₂ C B hC hB hy' hz)
where
  irrFull_C_mul_iff {c : K} (hc : c ≠ 0) {A : MvPolynomial (Fin 8) K} :
      IrrFull (C c * A) ↔ IrrFull A := by
    have hmul_irr : ∀ (d : K) (P : MvPolynomial (Fin 8) K), d ≠ 0 → Irreducible P →
        Irreducible (C d * P) := by
      intro d P hd ⟨hnu, hfac⟩
      have hdu : IsUnit (C d : MvPolynomial (Fin 8) K) := (Ne.isUnit hd).map C
      refine ⟨fun hu' ↦ hnu ?_, fun B D hBD ↦ ?_⟩
      · have : P = C d⁻¹ * (C d * P) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hd, C_1, one_mul]
        rw [this]
        exact ((Ne.isUnit (inv_ne_zero hd)).map C).mul hu'
      · have hP : P = (C d⁻¹ * B) * D := by
          rw [mul_assoc, ← hBD, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hd, C_1, one_mul]
        rcases hfac hP with hB | hD
        · left
          have : B = C d * (C d⁻¹ * B) := by
            rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hd, C_1, one_mul]
          rw [this]
          exact hdu.mul hB
        · exact Or.inr hD
    refine ⟨fun ⟨hirr, hvars⟩ ↦ ⟨?_, ?_⟩, fun ⟨hirr, hvars⟩ ↦ ⟨hmul_irr c A hc hirr, ?_⟩⟩
    · have : A = C c⁻¹ * (C c * A) := by
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
      rw [this]
      exact hmul_irr c⁻¹ (C c * A) (inv_ne_zero hc) hirr
    · have h1 : (C c * A).vars ⊆ A.vars :=
        (vars_mul _ _).trans (by rw [vars_C, empty_union])
      exact Finset.eq_univ_iff_forall.mpr fun i ↦ h1 (hvars.symm ▸ mem_univ i)
    · have h1 : A = C c⁻¹ * (C c * A) := by
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
      have h2 : A.vars ⊆ (C c * A).vars := by
        conv_lhs => rw [h1]
        exact (vars_mul _ _).trans (by rw [vars_C, empty_union])
      exact Finset.eq_univ_iff_forall.mpr fun i ↦ h2 (hvars.symm ▸ mem_univ i)
  irrFull_rename_imp (e : Equiv.Perm (Fin 8)) {A : MvPolynomial (Fin 8) K}
      (h : IrrFull A) : IrrFull (rename e A) := by
    have hinv : ∀ P : MvPolynomial (Fin 8) K, rename e.symm (rename e P) = P := fun P ↦ by
      rw [rename_rename]; simp
    have hinv' : ∀ P : MvPolynomial (Fin 8) K, rename e (rename e.symm P) = P := fun P ↦ by
      rw [rename_rename]; simp
    refine ⟨⟨fun hu ↦ h.1.1 ?_, fun B D hBD ↦ ?_⟩, ?_⟩
    · have := hu.map (rename e.symm)
      rwa [hinv] at this
    · have hA : A = rename e.symm B * rename e.symm D := by
        rw [← map_mul, ← hBD, hinv]
      rcases h.1.2 hA with hB | hD
      · left; have := hB.map (rename e); rwa [hinv'] at this
      · right; have := hD.map (rename e); rwa [hinv'] at this
    · refine Finset.eq_univ_iff_forall.mpr fun i ↦ ?_
      have hsub := vars_rename (f := (e.symm : Fin 8 → Fin 8)) (φ := rename e A)
      rw [hinv, h.2] at hsub
      have hi : e.symm i ∈ (rename e A).vars.image e.symm := hsub (mem_univ (e.symm i))
      obtain ⟨j, hj, hji⟩ := mem_image.mp hi
      have : j = i := e.symm.injective hji
      rwa [← this]
  irrFull_rename_equiv (e : Equiv.Perm (Fin 8)) {A : MvPolynomial (Fin 8) K} :
      IrrFull (rename e A) ↔ IrrFull A := by
    refine ⟨fun h ↦ ?_, irrFull_rename_imp e⟩
    have := irrFull_rename_imp e.symm h
    rwa [rename_rename, Equiv.symm_comp_self, rename_id_apply] at this

/-- **Cross-sector `O2-pt` separation**: no guarded normal form is `U0PtEquiv` to an irreducible
full-support multi-affine polynomial. -/
theorem not_u0PtEquiv_guardedNF_irrFull [Infinite K] {R S : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hg : GuardedNF R) (hS : PolyMA S) (hi : IrrFull S) :
    ¬ U0PtEquiv (evalP R) (evalP S) := fun h ↦
  not_irrFull_of_guardedNF hg ((irrFull_iff_of_u0PtEquiv hR hS h).mpr hi)

/-! ## The `LatticeClosed` barrier theorem -/

/-- **Lattice closure** of a predicate `𝓡` on polynomials: whenever `P` lies in the common orbit of
a member of `𝓡` and undergoes a `LatticeStep` to `P'`, `P'` lies in the common orbit of a member
of `𝓡`. This is the `O2-pt` analogue of `TwistClosed`. -/
def LatticeClosed (𝓡 : MvPolynomial (Fin 8) K → Prop) : Prop :=
  ∀ R P P' : MvPolynomial (Fin 8) K, 𝓡 R → ComOrbit R P → PolyMA P → PolyMA P' →
    LatticeStep (evalP P) (evalP P') → ∃ R', 𝓡 R' ∧ ComOrbit R' P'

/-- **Every `U0PtStep` between polynomial evaluations is either in `ComOrbit` or is a
`LatticeStep`** (infinite `K`). -/
theorem comOrbit_or_latticeStep_of_u0PtStep [Infinite K] {P P' : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hP' : PolyMA P') (h : U0PtStep (evalP P) (evalP P')) :
    ComOrbit P P' ∨ LatticeStep (evalP P) (evalP P') := by
  rcases h with hd | hl
  · obtain ⟨-, -, hκ | hg | hr | ⟨ht, ε, hε0, hε⟩⟩ := hd
    · obtain ⟨κ, hκ0, hκ⟩ := hκ
      have e : P' = C κ * P := MvPolynomial.funext fun x ↦ by
        have := congrFun hκ x
        simpa [evalP] using this
      refine Or.inl ⟨κ, hκ0, false, (1, 0, 0, 1), by simp [gdet], ?_⟩
      rw [e, Bool.cond_false, cubePull_id hP]
    · obtain ⟨a, b, c, d, hΔ, hg, -⟩ := hg
      refine Or.inl ⟨1, one_ne_zero, false, (a, b, c, d), hΔ, ?_⟩
      rw [eq_cubePull_of_gaugeRelG hP hP' hg, C_1, one_mul, Bool.cond_false]
    · refine Or.inl ⟨1, one_ne_zero, true, (1, 0, 0, 1), by simp [gdet], ?_⟩
      have hPR : PolyMA (rename (Symmetry.gen 2) P) := fun v ↦ by
        obtain ⟨w, rfl⟩ := (Symmetry.gen 2).surjective v
        exact (affIn_rename (Symmetry.gen 2).injective (affIn_of_polyMA hP w)).degreeOf_le_one
      rw [Bool.cond_true, cubePull_id hPR, C_1, one_mul]
      exact MvPolynomial.funext fun x ↦ congrFun (hr.trans (evalP_rename_gen_two P)) x
    · right
      rw [ht]
      exact latticeStep_of_twist (multiAffine_evalP hP) hε0 hε
  · exact Or.inr hl

/-- **`LatticeClosed` representative sets bound `U0PtEquiv` classes** (infinite `K`):
if every member of `𝓡` is multi-affine and `𝓡` is `LatticeClosed`, then every polynomial whose
evaluation is `U0PtEquiv` to a member of `𝓡` lies in the common orbit of a member of `𝓡`. -/
theorem comOrbitSet_of_u0PtEquiv [Infinite K] {𝓡 : MvPolynomial (Fin 8) K → Prop}
    (hMA : ∀ R, 𝓡 R → PolyMA R) (hcl : LatticeClosed 𝓡) {R₀ P' : MvPolynomial (Fin 8) K}
    (hR₀ : 𝓡 R₀) (h : U0PtEquiv (evalP R₀) (evalP P')) :
    ∃ R, 𝓡 R ∧ ComOrbit R P' := by
  let Φ : ((Fin 8 → K) → K) → Prop := fun Q ↦
    ∃ P, PolyMA P ∧ evalP P = Q ∧ ∃ R, 𝓡 R ∧ ComOrbit R P
  have key : ∀ Q Q', U0PtEquiv Q Q' → (Φ Q ↔ Φ Q') := by
    intro Q Q' hQ
    induction hQ with
    | rel x y hs =>
      have hxMA : MultiAffine x := by
        rcases hs with hd | hl
        · exact hd.1
        · exact hl.1
      have hyMA : MultiAffine y := by
        rcases hs with hd | hl
        · exact hd.2.1
        · exact multiAffine_of_latticeStep hl
      obtain ⟨P₁, hP₁, rfl⟩ := exists_polyMA_evalP_of_multiAffine hxMA
      obtain ⟨P₂, hP₂, rfl⟩ := exists_polyMA_evalP_of_multiAffine hyMA
      have hc := comOrbit_or_latticeStep_of_u0PtStep hP₁ hP₂ hs
      constructor
      · rintro ⟨P, hP, hPx, R, hR, hRP⟩
        have e : P = P₁ := MvPolynomial.funext fun f ↦ congrFun hPx f
        subst e
        rcases hc with hc | hl
        · exact ⟨P₂, hP₂, rfl, R, hR, comOrbit_trans (hMA R hR) hRP hc⟩
        · exact ⟨P₂, hP₂, rfl, hcl R P P₂ hR hRP hP hP₂ hl⟩
      · rintro ⟨P, hP, hPy, R, hR, hRP⟩
        have e : P = P₂ := MvPolynomial.funext fun f ↦ congrFun hPy f
        subst e
        rcases hc with hc | hl
        · exact ⟨P₁, hP₁, rfl, R, hR, comOrbit_trans (hMA R hR) hRP (comOrbit_symm hP₁ hc)⟩
        · exact ⟨P₁, hP₁, rfl, hcl R P P₁ hR hRP hP hP₁ (latticeStep_symm hl)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨P'', hP'', he, hc⟩ := (key _ _ h).mp ⟨R₀, hMA R₀ hR₀, rfl, R₀, hR₀,
    comOrbit_refl (hMA R₀ hR₀)⟩
  have e : P'' = P' := MvPolynomial.funext fun f ↦ congrFun he f
  exact e ▸ hc

/-- **Stabilizer criterion for `LatticeClosed`**: to prove that a `ρ`-closed family `𝓡` of
multi-affine polynomials is `LatticeClosed`, it suffices to check that for every `R ∈ 𝓡` and every
common Möbius stabilizer element `m` of `R` (`gdet m ≠ 0`, `cubePull R (const m) = C λ * R`,
`λ ≠ 0`), the weight-level power pullback `cubePull R (v ↦ m^{|v|})` lies in the common orbit of
some `R' ∈ 𝓡`. -/
theorem latticeClosed_of_stabilizer [Infinite K] {𝓡 : MvPolynomial (Fin 8) K → Prop}
    (hMA : ∀ R, 𝓡 R → PolyMA R)
    (hrho : ∀ R, 𝓡 R → 𝓡 (rename (Symmetry.gen 2) R))
    (hstab : ∀ (R : MvPolynomial (Fin 8) K) (m : K × K × K × K) (lam : K),
      𝓡 R → gdet m ≠ 0 → lam ≠ 0 → cubePull R (fun _ ↦ m) = C lam * R →
      ∃ R', 𝓡 R' ∧ ComOrbit R' (cubePull R (fun v ↦ gpow m (vertexWt v)))) :
    LatticeClosed 𝓡 := by
  intro R P P' hR hRP hP hP' hL
  obtain ⟨c, hc, e, h, hh, rfl⟩ := hRP
  obtain ⟨-, μ, t, κ, hμ, hκ, hinv, heq⟩ := hL
  set Re := cond e (rename (Symmetry.gen 2) R) R with hRe_def
  have hRe_mem : 𝓡 Re := by
    cases e
    · exact hR
    · exact hrho R hR
  have hRe_MA : PolyMA Re := hMA Re hRe_mem
  have hstab_res := stabilizer_of_comOrbit_aff hRe_MA hc hμ hκ hh rfl hinv
  set m := gmul (gmul h (μ, t, 0, 1)) (gadj h)
  have hlam : κ * gdet h ^ 8 ≠ 0 := mul_ne_zero hκ (pow_ne_zero 8 hh)
  obtain ⟨R', hR', hco⟩ := hstab Re m (κ * gdet h ^ 8) hRe_mem hstab_res.1 hlam hstab_res.2.1
  have hP'_eq : P' = C (c * (gdet h)⁻¹ ^ 12) *
      cubePull (cubePull Re (fun v ↦ gpow m (vertexWt v))) (fun _ ↦ h) := by
    rw [← hstab_res.2.2]
    refine MvPolynomial.funext fun x ↦ ?_
    have h1 := congrFun heq x
    have h2 := congrFun (evalP_cubePull_affPowMat _ hP μ t) x
    simpa [evalP] using h1.trans h2.symm
  have hc' : c * (gdet h)⁻¹ ^ 12 ≠ 0 := mul_ne_zero hc (pow_ne_zero 12 (inv_ne_zero hh))
  have hstep : ComOrbit (cubePull Re (fun v ↦ gpow m (vertexWt v))) P' :=
    ⟨c * (gdet h)⁻¹ ^ 12, hc', false, h, hh, by rw [Bool.cond_false]; exact hP'_eq⟩
  exact ⟨R', hR', comOrbit_trans (hMA R' hR') hco hstep⟩

end

end IntegrableSystems.CubeType.O2Pt
