module

public import IntegrableSystems.Classification.CubeTypeO2W2Mob
public import IntegrableSystems.Classification.CubeTypeMixedSectorInvariant
public import IntegrableSystems.Classification.CubeTypeO2Thm5Family
public import IntegrableSystems.Classification.CubeTypeO2Thm5Cases
public import IntegrableSystems.Classification.CubeTypeO2ConjSFamily
public import IntegrableSystems.Classification.CubeTypeO2RootCalc

/-!
# Common Möbius transport (ticket O2F-27)

For `g = (a, b, c, d)` with `gdet g = ad − bc ≠ 0`, the common cube pullback
`cubePull R (fun _ ↦ g)` (the rule after the Möbius map `x ↦ (ax + b)/(cx + d)` in all eight
slots, cleared) and what it preserves.

* `cubePull_const_gadj`: pulling back by `g` and then by `gadj g` multiplies by `gdet g ^ 8`.
* `eval_cubePull_const`: off the poles, `cubePull R g` at `x` is `∏ₖ (c xₖ + d) · R(M x)`.
* `irrFull_cubePull_const_iff`: irreducible with full support, both ways. (Full support alone is
  **not** preserved: `X₀ · Q` loses `X₀` under `g = (0, 1, 1, 0)`.)
* `typeAlpha_cubePull_const_iff`, `inW2_cubePull_const_iff`: type (α) and `W₂` both ways.
* `goodRule_cubePull_const`: `GoodRule` transports given a pole-avoiding witness
  (`genericAgree_gauge`); `irrClass_of_irrClass_cubePull_const`: `IrrClass` pulls back along a
  witnessed map (a declared step).
* Witnesses for **generic** maps: `exists_finset_mobiusPoleWitness` (outside finitely many pole
  positions every map has a witness), `exists_mobiusPoleWitness_generic` (the ticket form
  `∀ S, ∃ t ∉ S, ∃ v, MobiusPoleWitness Q t 1 v`), `exists_gdet_mobiusPoleWitness` (a map with
  `gdet g ≠ 0`, a witness and any extra open condition `H(g) ≠ 0`).
* **Every** invertible map (gap G-S2-1, characteristic zero): `exists_mobiusPoleWitness_of_goodRule`
  (a `GoodRule` has a witness for every `(a, c) ≠ 0`), hence `goodRule_cubePull_const_of_gdet`
  and `irrClass_of_irrClass_cubePull_const_of_gdet` with no witness hypothesis. The proof uses
  `solvedDep_of_irreducible` (O2F-28) and the dense-image lemma `eq_zero_of_eval_triangular`
  (O2F-33) on the first upper face. Helpers: `eval_update_seven`, `exists_eval_ne_zero_seven`,
  `lowP`, `topP`, `eval_aeval_subst`, `pderiv_rename_eq_zero`.

Scope: transport infrastructure; no case of `ConjS1` or `ConjS2` is proved here.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjSInfra

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2MainConditional IntegrableSystems.CubeType.O2LevelIdeal
  IntegrableSystems.CubeType.O2ConjS IntegrableSystems.CubeType.O2ConjS2
  IntegrableSystems.CubeType.O2Thm5Statement IntegrableSystems.CubeType.MixedSectorInvariant

noncomputable section

variable {K : Type*} [Field K]

/-! ## Inverse and evaluation -/

/-- **Inverse of a common pullback**: `g` then `gadj g` is the scalar `gdet g ^ 8`. -/
theorem cubePull_const_gadj {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (g : K × K × K × K) :
    cubePull (cubePull P (fun _ ↦ g)) (fun _ ↦ gadj g) = C (gdet g ^ 8) * P := by
  rw [cubePull_cubePull hP]
  simp only [gmul_gadj]
  rw [cubePull_scalar_all hP (fun _ ↦ gdet g)]
  simp [Finset.prod_const]

/-- **Evaluation off the poles**: if `c xₖ + d ≠ 0` for all `k`, then
`cubePull P g` at `x` is `∏ₖ (c xₖ + d) · P((a xₖ + b)/(c xₖ + d))ₖ`. -/
theorem eval_cubePull_const {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (g : K × K × K × K)
    (x : Fin 8 → K) (hx : ∀ k, g.2.2.1 * x k + g.2.2.2 ≠ 0) :
    eval x (cubePull P (fun _ ↦ g)) = (∏ k, (g.2.2.1 * x k + g.2.2.2)) *
      eval (fun k ↦ (g.1 * x k + g.2.1) / (g.2.2.1 * x k + g.2.2.2)) P := by
  rw [eval_cubePull, homogC, O2Thm5Family.eval_eq_sum_coeff hP, Finset.mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← prod_mul_prod_compl S (fun k ↦ g.2.2.1 * x k + g.2.2.2), Finset.prod_div_distrib]
  have h1 : ∏ k ∈ S, (g.2.2.1 * x k + g.2.2.2) ≠ 0 := prod_ne_zero_iff.mpr fun k _ ↦ hx k
  field_simp

/-! ## Irreducibility, type (α), `W₂` -/

/-- Irreducible with full support is unchanged by a nonzero scalar. -/
theorem irrFull_C_mul_iff {P : MvPolynomial (Fin 8) K} {u : K} (hu : u ≠ 0) :
    IrrFull (C u * P) ↔ IrrFull P := by
  have hU : IsUnit (C u : MvPolynomial (Fin 8) K) := (Ne.isUnit hu).map C
  rw [IrrFull, IrrFull, vars_C_mul u hu, ← hU.unit_spec, irreducible_units_mul]

/-- **Irreducible with full support, both ways**, under a common pullback with `gdet g ≠ 0`. -/
theorem irrFull_cubePull_const_iff {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {g : K × K × K × K} (hg : gdet g ≠ 0) :
    IrrFull (cubePull P (fun _ ↦ g)) ↔ IrrFull P := by
  refine ⟨fun h ↦ ?_, fun h ↦ irrFull_cubePull hP h fun _ ↦ hg⟩
  have := irrFull_cubePull (polyMA_cubePull P _) h (μ := fun _ ↦ gadj g)
    fun _ ↦ by rwa [gdet_gadj]
  rwa [cubePull_const_gadj hP, irrFull_C_mul_iff (pow_ne_zero 8 hg)] at this

/-- One direction of type (α) transport (any `g` with `(c, d) ≠ 0`). -/
theorem typeAlpha_cubePull_const [CharZero K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {g : K × K × K × K} (hcd : g.2.2.1 ≠ 0 ∨ g.2.2.2 ≠ 0) (h : TypeAlpha P) :
    TypeAlpha (cubePull P (fun _ ↦ g)) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hlin : ∀ i : Fin 4, (C g.2.2.1 * X i + C g.2.2.2 : MvPolynomial (Fin 4) K) ≠ 0 := by
    intro i h0
    rcases hcd with hc | hd
    · have := congrArg (MvPolynomial.eval (Pi.single i 1)) h0
      have h2 := congrArg (MvPolynomial.eval 0) h0
      simp at this h2
      exact hc (by rw [h2, add_zero] at this; exact this)
    · have := congrArg (MvPolynomial.eval 0) h0
      simp at this
      exact hd this
  refine eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := ∏ i, (C g.2.2.1 * X i + C g.2.2.2)) (prod_ne_zero_iff.mpr fun i _ ↦ hlin i)
    fun y hy ↦ ?_
  rw [map_prod] at hy
  have hy' : ∀ i, g.2.2.1 * y i + g.2.2.2 ≠ 0 := fun i ↦ by
    have := (prod_ne_zero_iff.mp hy) i (mem_univ i)
    simpa using this
  rw [eval_rename, eval_cubePull_const hP g (y ∘ levelMap) fun k ↦ hy' _]
  have e : (fun k ↦ (g.1 * (y ∘ levelMap) k + g.2.1) / (g.2.2.1 * (y ∘ levelMap) k + g.2.2.2)) =
      (fun i ↦ (g.1 * y i + g.2.1) / (g.2.2.1 * y i + g.2.2.2)) ∘ levelMap := rfl
  rw [e, ← eval_rename, show rename levelMap P = 0 from h, map_zero, mul_zero]

/-- **Type (α), both ways**, under a common pullback with `gdet g ≠ 0`. -/
theorem typeAlpha_cubePull_const_iff [CharZero K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {g : K × K × K × K} (hg : gdet g ≠ 0) :
    TypeAlpha (cubePull P (fun _ ↦ g)) ↔ TypeAlpha P := by
  have hcd : ∀ g : K × K × K × K, gdet g ≠ 0 → g.2.2.1 ≠ 0 ∨ g.2.2.2 ≠ 0 := fun g hg ↦ by
    by_contra h
    push Not at h
    exact hg (by simp [gdet, h.1, h.2])
  refine ⟨fun h ↦ ?_, typeAlpha_cubePull_const hP (hcd g hg)⟩
  have := typeAlpha_cubePull_const (polyMA_cubePull P _) (hcd _ (by rwa [gdet_gadj])) h
  rw [cubePull_const_gadj hP, TypeAlpha, map_mul, rename_C] at this
  exact (mul_eq_zero.mp this).resolve_left (C_ne_zero.mpr (pow_ne_zero 8 hg))

/-- One direction of `W₂` transport. -/
theorem inW2_cubePull_const {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {g : K × K × K × K}
    (hg : gdet g ≠ 0) (h : InW2 P) : InW2 (cubePull P (fun _ ↦ g)) := by
  obtain ⟨F, hF, rfl⟩ := exists_w2Poly_of_mem hP h
  rw [InW2, cubePull_w2Poly hF g hg]
  exact Ideal.mul_mem_left _ _ (w2Poly_mem _)

/-- **`W₂` (order two along `Λ̃`), both ways**, under a common pullback with `gdet g ≠ 0`. -/
theorem inW2_cubePull_const_iff {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {g : K × K × K × K} (hg : gdet g ≠ 0) :
    InW2 (cubePull P (fun _ ↦ g)) ↔ InW2 P := by
  refine ⟨fun h ↦ ?_, inW2_cubePull_const hP hg⟩
  have := inW2_cubePull_const (polyMA_cubePull P _) (by rwa [gdet_gadj]) h
  rw [cubePull_const_gadj hP] at this
  have hu : IsUnit (C (gdet g ^ 8) : MvPolynomial (Fin 8) K) :=
    (Ne.isUnit (pow_ne_zero 8 hg)).map C
  exact (Ideal.unit_mul_mem_iff_mem _ hu).mp this

/-! ## Generic agreement and the declared class -/

/-- **`GoodRule` transport** along a common Möbius map with a pole-avoiding witness. -/
theorem goodRule_cubePull_const [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : GoodRule R)
    {g : K × K × K × K} (hg : gdet g ≠ 0)
    (hv : ∃ v, MobiusPoleWitness (evalP R) g.1 g.2.2.1 v) :
    GoodRule (cubePull R (fun _ ↦ g)) := by
  obtain ⟨hP, hirr, hvars, hGA⟩ := hR
  have hF := (irrFull_cubePull_const_iff hP hg).mpr ⟨hirr, hvars⟩
  exact ⟨polyMA_cubePull R _, hF.1, hF.2,
    genericAgree_gauge (multiAffine_evalP hP) (multiAffine_evalP (polyMA_cubePull R _)) hg
      (gaugeRelG_cubePull_const hP g) hGA hv⟩

/-- **`IrrClass` pulls back** along a witnessed common Möbius map (a declared step). -/
theorem irrClass_of_irrClass_cubePull_const {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {g : K × K × K × K} (hg : gdet g ≠ 0)
    (hv : ∃ v, MobiusPoleWitness (evalP R) g.1 g.2.2.1 v)
    (h : IrrClass (cubePull R (fun _ ↦ g))) : IrrClass R :=
  O2Thm5Cases.irrClass_of_u0DeclEquiv
    (Relation.EqvGen.rel _ _ (u0DeclStep_cubePull_const hR hg hv)) h

/-! ## Witnesses for generic maps -/

/-- **Generic maps have witnesses**: under generic agreement there is a finite set `E` of pole
positions such that every `(a, c)` with `a − c x ≠ 0` for all `x ∈ E` has a pole-avoiding
witness. (`E` is the list of the nineteen values of one regular datum; `c = 0`, `a ≠ 0` always
qualifies.) -/
theorem exists_finset_mobiusPoleWitness [Infinite K] {Q : (Fin 8 → K) → K}
    (h : GenericAgree Q) :
    ∃ E : Finset K, ∀ a c : K, (∀ x ∈ E, a - c * x ≠ 0) → ∃ v, MobiusPoleWitness Q a c v := by
  classical
  obtain ⟨g, hg0, hgz⟩ := h
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hg0
  exact ⟨((initialOfCoords z).poleValues Q).toFinset, fun a c hac ↦
    ⟨_, (hgz z hz).1, fun x hx ↦ hac x (List.mem_toFinset.mpr hx)⟩⟩

/-- **The ticket form**: for every finite `S` there is `t ∉ S` such that the map with
`(a, c) = (t, 1)` has a witness. -/
theorem exists_mobiusPoleWitness_generic [Infinite K] {Q : (Fin 8 → K) → K}
    (h : GenericAgree Q) (S : Finset K) : ∃ t ∉ S, ∃ v, MobiusPoleWitness Q t 1 v := by
  classical
  obtain ⟨E, hE⟩ := exists_finset_mobiusPoleWitness h
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (S ∪ E)
  refine ⟨t, fun h ↦ ht (mem_union_left _ h), hE t 1 fun x hx ↦ ?_⟩
  rw [one_mul, sub_ne_zero]
  rintro rfl
  exact ht (mem_union_right _ hx)

/-- The point `(a, b, c, d)` of `K⁴` of a map `g`. -/
def gPt (g : K × K × K × K) : Fin 4 → K := ![g.1, g.2.1, g.2.2.1, g.2.2.2]

/-- **A generic invertible map with a witness and an extra open condition**: for any nonzero
`H ∈ K[a, b, c, d]` there is `g` with `gdet g ≠ 0`, `H(g) ≠ 0` and a pole-avoiding witness.
This is the form for the paper's "after a generic common Möbius map" (Lemma 23.1 item 1,
Prop 24.2 (B), Lemma 39.1 (2), Lemma 14.1, Theorem 110.3): put the finitely many required
open conditions on `g` into `H`. -/
theorem exists_gdet_mobiusPoleWitness [Infinite K] {Q : (Fin 8 → K) → K} (h : GenericAgree Q)
    {H : MvPolynomial (Fin 4) K} (hH : H ≠ 0) :
    ∃ g : K × K × K × K, gdet g ≠ 0 ∧ eval (gPt g) H ≠ 0 ∧
      ∃ v, MobiusPoleWitness Q g.1 g.2.2.1 v := by
  classical
  obtain ⟨E, hE⟩ := exists_finset_mobiusPoleWitness h
  set Pd : MvPolynomial (Fin 4) K := X 0 * X 3 - X 1 * X 2
  set Pp : MvPolynomial (Fin 4) K := ∏ x ∈ E, (X 0 - C x * X 2)
  have hPd : Pd ≠ 0 := fun h0 ↦ by
    have := congrArg (MvPolynomial.eval ![1, 0, 0, 1]) h0
    simp [Pd] at this
  have hPp : Pp ≠ 0 := prod_ne_zero_iff.mpr fun x _ h0 ↦ by
    have := congrArg (MvPolynomial.eval ![1, 0, 0, 0]) h0
    simp at this
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hH hPd) hPp)
  rw [map_mul, map_mul] at hz
  have hzg : gPt (z 0, z 1, z 2, z 3) = z := by
    ext i; fin_cases i <;> rfl
  refine ⟨(z 0, z 1, z 2, z 3), ?_, ?_, hE _ _ fun x hx ↦ ?_⟩
  · have := right_ne_zero_of_mul (left_ne_zero_of_mul hz)
    simpa [Pd, gdet] using this
  · rw [hzg]; exact left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  · have := (prod_ne_zero_iff.mp (by simpa [Pp] using right_ne_zero_of_mul hz)) x hx
    simpa [mul_comm] using this

/-! ## Every invertible map has a witness (gap G-S2-1) -/

section Strong

/-- Evaluation of an `aeval` substitution. -/
theorem eval_aeval_subst {σ τ : Type*} (y : τ → K) (f : σ → MvPolynomial τ K)
    (p : MvPolynomial σ K) : eval y (aeval f p) = eval (fun i ↦ eval y (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

/-- Changing an absent variable does not change the value. -/
theorem eval_update_of_notMem_vars {σ : Type*} [DecidableEq σ] {q : MvPolynomial σ K} {k : σ}
    (h : k ∉ q.vars) (y : σ → K) (t : K) : eval (update y k t) q = eval y q := by
  have := hom_congr_vars (f₁ := (eval (update y k t) : MvPolynomial σ K →+* K))
    (f₂ := eval y) (p₁ := q) (p₂ := q) (RingHom.ext fun r ↦ by simp)
    (fun i hi _ ↦ by simp [update_of_ne (ne_of_mem_of_not_mem hi h)]) rfl
  simpa using this

/-- **The rule along its last slot**: `R(w[7 ↦ t]) = t · (∂₇R)(w) + (zs₇ R)(w)`. -/
theorem eval_update_seven {R : MvPolynomial (Fin 8) K} (hP : PolyMA R) (w : Fin 8 → K) (t : K) :
    eval (update w 7 t) R = t * eval w (pderiv 7 R) + eval w (zs 7 R) := by
  obtain ⟨he, h7⟩ := (aff_of_degreeOf_le (hP 7)).eq
  conv_lhs => rw [he]
  rw [map_add, map_mul, eval_X, update_self, eval_update_of_notMem_vars h7,
    eval_update_of_notMem_vars (notMem_vars_zs_self 7 R)]

/-- `∂₇R ≠ 0` for a rule involving `X₇`. -/
theorem pderiv_seven_ne_zero {R : MvPolynomial (Fin 8) K} (hP : PolyMA R)
    (hv : R.vars = univ) : pderiv 7 R ≠ 0 := by
  intro h0
  obtain ⟨he, -⟩ := (aff_of_degreeOf_le (hP 7)).eq
  have : (7 : Fin 8) ∉ R.vars := by
    rw [he, h0, mul_zero, zero_add]; exact notMem_vars_zs_self 7 R
  exact this (hv ▸ mem_univ _)

/-- **An irreducible full-support rule does not vanish on `{X₇ = p}`**: some `y` with
`y 7 = p` has `R(y) ≠ 0` (else `R = (X₇ − p) ∂₇R`). -/
theorem exists_eval_ne_zero_seven [Infinite K] {R : MvPolynomial (Fin 8) K} (hP : PolyMA R)
    (hirr : Irreducible R) (hv : R.vars = univ) (p : K) :
    ∃ y : Fin 8 → K, y 7 = p ∧ eval y R ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨he, h7⟩ := (aff_of_degreeOf_le (hP 7)).eq
  have hz : zs 7 R + C p * pderiv 7 R = 0 := MvPolynomial.funext fun y ↦ by
    have := hcon (update y 7 p) (by simp)
    rw [eval_update_seven hP] at this
    simp only [map_add, map_mul, eval_C, map_zero]
    linear_combination this
  have hR : R = (X 7 - C p) * pderiv 7 R := by
    rw [eq_neg_of_add_eq_zero_left hz] at he
    conv_lhs => rw [he]
    ring
  rcases hirr.isUnit_or_isUnit hR with hu | hu
  · have h0 := degreeOf_eq_zero_of_isUnit hu 7
    have h7' : (7 : Fin 8) ∉ (X 7 - C p : MvPolynomial (Fin 8) K).vars := fun h ↦
      (mem_vars_iff_degreeOf_ne_zero.mp h) h0
    have := pderiv_eq_zero_of_notMem_vars h7'
    simp at this
  · have h0 := degreeOf_eq_zero_of_isUnit hu 0
    have hmem : (0 : Fin 8) ∈ R.vars := hv ▸ mem_univ _
    rw [hR] at hmem
    have hsub := vars_mul (X 7 - C p : MvPolynomial (Fin 8) K) (pderiv 7 R) hmem
    rcases mem_union.mp hsub with h | h
    · have := vars_sub_subset (X 7) h
      simp [vars_X, vars_C] at this
    · rw [mem_vars_iff_degreeOf_ne_zero] at h
      exact h h0

/-- The face values `update (lowerFace ℓ) 7 (eval z c)` read off `lowerVec`. -/
theorem lowerFace_update_eval (z : Fin 11 → K) (ℓ : Fin 4) (c : MvPolynomial (Fin 11) K) :
    update ((initialOfCoords z).lowerFace ℓ) 7 (eval z c) =
      fun j ↦ eval z (lowerVec c ℓ j) := by
  fin_cases ℓ <;> ext j <;> fin_cases j <;>
    simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face, lowerVec, initialOfCoords]

/-- The lower face `ℓ` at value `p`: `eval z (lowP R p ℓ) = R(F_ℓ(z)[7 ↦ p])`. -/
def lowP (R : MvPolynomial (Fin 8) K) (p : K) (ℓ : Fin 4) : MvPolynomial (Fin 11) K :=
  aeval (lowerVec (C p) ℓ) R

theorem eval_lowP (R : MvPolynomial (Fin 8) K) (p : K) (ℓ : Fin 4) (z : Fin 11 → K) :
    eval z (lowP R p ℓ) = evalP R (update ((initialOfCoords z).lowerFace ℓ) 7 p) := by
  rw [lowP, eval_aeval_subst, evalP, ← eval_C (σ := Fin 11) p (f := z),
    lowerFace_update_eval]
  simp

/-- A point whose lower face `ℓ` is `y` on the slots `0, …, 6`. -/
def lowPt (y : Fin 8 → K) : Fin 4 → Fin 11 → K :=
  ![![y 0, y 1, y 2, y 3, 0, y 4, y 5, 0, y 6, 0, 0],
    ![y 0, y 1, y 2, 0, y 3, y 4, 0, y 5, 0, y 6, 0],
    ![y 0, y 1, 0, y 2, y 3, 0, y 4, y 5, 0, 0, y 6],
    ![y 0, 0, y 1, y 2, y 3, 0, 0, 0, y 4, y 5, y 6]]

theorem lowP_ne_zero [Infinite K] {R : MvPolynomial (Fin 8) K} (hP : PolyMA R)
    (hirr : Irreducible R) (hv : R.vars = univ) (p : K) (ℓ : Fin 4) : lowP R p ℓ ≠ 0 := by
  obtain ⟨y, hy7, hy⟩ := exists_eval_ne_zero_seven hP hirr hv p
  intro h0
  have := congrArg (MvPolynomial.eval (lowPt y ℓ)) h0
  rw [eval_lowP, map_zero, evalP] at this
  refine hy (Eq.trans (congrArg (MvPolynomial.eval · R) ?_) this)
  ext j
  fin_cases ℓ <;> fin_cases j <;>
    simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      Initial.faceLower₂₃₄, face, initialOfCoords, lowPt, hy7]

/-- Slot maps of the lower faces `0, 1, 2` (slot `7` goes to a coordinate the face does not
use). -/
def fL : Fin 3 → Fin 8 → Fin 11 :=
  ![![0, 1, 2, 3, 5, 6, 8, 4], ![0, 1, 2, 4, 5, 7, 9, 3], ![0, 1, 3, 4, 6, 7, 10, 2]]

theorem fL_injective (ℓ : Fin 3) : Injective (fL ℓ) := by
  fin_cases ℓ <;> decide

theorem lowerFace_update_fL (z : Fin 11 → K) (ℓ : Fin 3) (t : K) :
    update ((initialOfCoords z).lowerFace ℓ.castSucc) 7 t = update (z ∘ fL ℓ) 7 t := by
  fin_cases ℓ <;> ext j <;> fin_cases j <;>
    simp [Initial.lowerFace, Initial.faceLower₁₂₃, Initial.faceLower₁₂₄, Initial.faceLower₁₃₄,
      face, initialOfCoords, fL]

/-- The lower slope of face `ℓ < 3` is `∂₇R` renamed. -/
theorem eval_rename_fL_slope {R : MvPolynomial (Fin 8) K} (hP : PolyMA R) (z : Fin 11 → K)
    (ℓ : Fin 3) : eval z (rename (fL ℓ) (pderiv 7 R)) =
      slope (evalP R) ((initialOfCoords z).lowerFace ℓ.castSucc) := by
  rw [eval_rename, slope, evalP, evalP, lowerFace_update_fL, lowerFace_update_fL,
    eval_update_seven hP, eval_update_seven hP]
  ring

/-- The lower constant term of face `ℓ < 3` is `zs₇ R` renamed. -/
theorem eval_rename_fL_const {R : MvPolynomial (Fin 8) K} (hP : PolyMA R) (z : Fin 11 → K)
    (ℓ : Fin 3) : eval z (rename (fL ℓ) (zs 7 R)) =
      evalP R (update ((initialOfCoords z).lowerFace ℓ.castSucc) 7 0) := by
  rw [eval_rename, evalP, lowerFace_update_fL, eval_update_seven hP]
  ring

/-- The first top at value `p`, cleared: `eval z (topP R p) = D₁(z) · R(U₁(z)[7 ↦ p])`. -/
def topP (R : MvPolynomial (Fin 8) K) (p : K) : MvPolynomial (Fin 11) K :=
  upperB (evalP R) 0 + C p * upperA (evalP R) 0

theorem eval_topP {R : MvPolynomial (Fin 8) K} (hP : PolyMA R) (p : K) (z : Fin 11 → K)
    (hreg : ∀ k, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow 0 k)) ≠ 0) :
    eval z (topP R p) =
      (∏ k, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow 0 k))) *
        evalP R (update ((initialOfCoords z).upperFace (evalP R) 0) 7 p) := by
  have hQ := multiAffine_evalP hP
  rw [topP, map_add, map_mul, eval_C, eval_upperB hQ z 0 hreg, eval_upperA hQ z 0 hreg,
    hQ _ 7 p, slope]
  ring

/-- A derivative in a coordinate outside the image of a renaming vanishes. -/
theorem pderiv_rename_eq_zero {σ τ : Type*} {f : σ → τ} {m : τ} (hm : ∀ a, f a ≠ m)
    (P : MvPolynomial σ K) : pderiv m (rename f P) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h ↦ ?_
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (vars_rename f P h)
  exact hm a ha

/-- **The first top is not identically `p`** (the dense-image lemma O2F-33 applied to the
first upper face: its three lower solved values have the private coordinates `x₂₃, x₂₄, x₃₄`,
and depend on them by `solvedDep_of_irreducible` at slot `6`). -/
theorem topP_ne_zero [CharZero K] {R : MvPolynomial (Fin 8) K} (hP : PolyMA R)
    (hirr : Irreducible R) (hv : R.vars = univ) (p : K) : topP R p ≠ 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  intro hT
  obtain ⟨y, hy7, hy⟩ := exists_eval_ne_zero_seven hP hirr hv p
  obtain ⟨he, -⟩ := (aff_of_degreeOf_le (hP 7)).eq
  set A := pderiv 7 R with hAdef
  set B := zs 7 R with hBdef
  have hA : A ≠ 0 := pderiv_seven_ne_zero hP hv
  have hsd : pderiv 6 A * B ≠ A * pderiv 6 B := by
    have := O2ConjSInfra.solvedDep_of_irreducible hP hirr hv (s := 6) (by decide)
    have hB : R - X 7 * A = B := by linear_combination he
    rwa [SolvedDep, ← hAdef, hB] at this
  let N : Fin 8 → MvPolynomial (Fin 11) K :=
    ![-rename (fL 0) B, -rename (fL 1) B, -rename (fL 2) B, X 1, X 5, X 6, X 7, X 0]
  let D : Fin 8 → MvPolynomial (Fin 11) K :=
    ![rename (fL 0) A, rename (fL 1) A, rename (fL 2) A, 1, 1, 1, 1, 1]
  let j : Fin 8 → Fin 11 := ![8, 9, 10, 1, 5, 6, 7, 0]
  let G : MvPolynomial (Fin 8) K := aeval ![X 3, X 4, X 5, X 6, X 0, X 1, X 2, C p] R
  have hrA : ∀ ℓ, rename (fL ℓ) A ≠ 0 := fun ℓ ↦
    (map_ne_zero_iff _ (rename_injective _ (fL_injective ℓ))).mpr hA
  have hD : ∀ k, D k ≠ 0 := by
    intro k; fin_cases k <;> simp [D, hrA]
  have hcross : ∀ ℓ : Fin 3, rename (fL ℓ) A * pderiv (fL ℓ 6) (-rename (fL ℓ) B) ≠
      -rename (fL ℓ) B * pderiv (fL ℓ 6) (rename (fL ℓ) A) := by
    intro ℓ h
    rw [map_neg, pderiv_rename (fL_injective ℓ), pderiv_rename (fL_injective ℓ)] at h
    apply hsd
    apply rename_injective _ (fL_injective ℓ)
    rw [map_mul, map_mul]
    linear_combination h
  have hself : ∀ k, D k * pderiv (j k) (N k) ≠ N k * pderiv (j k) (D k) := by
    intro k
    fin_cases k
    · exact hcross 0
    · exact hcross 1
    · exact hcross 2
    all_goals simp [N, D, j]
  have h18 : ∀ P : MvPolynomial (Fin 8) K, pderiv (8 : Fin 11) (rename (fL 1) P) = 0 :=
    pderiv_rename_eq_zero (by decide)
  have h28 : ∀ P : MvPolynomial (Fin 8) K, pderiv (8 : Fin 11) (rename (fL 2) P) = 0 :=
    pderiv_rename_eq_zero (by decide)
  have h29 : ∀ P : MvPolynomial (Fin 8) K, pderiv (9 : Fin 11) (rename (fL 2) P) = 0 :=
    pderiv_rename_eq_zero (by decide)
  have hlow : ∀ k i, k < i → D i * pderiv (j k) (N i) = N i * pderiv (j k) (D i) := by
    intro k i hki
    fin_cases k <;> fin_cases i <;> simp at hki <;>
      simp [N, D, j, h18, h28, h29, pderiv_X]
  have hGz : G = 0 := by
    refine eq_zero_of_eval_triangular N D j hD hself hlow one_ne_zero fun t _ hDt ↦ ?_
    have hs0 : eval t (D 0) = slope (evalP R) ((initialOfCoords t).lowerFace 0) :=
      eval_rename_fL_slope hP t 0
    have hs1 : eval t (D 1) = slope (evalP R) ((initialOfCoords t).lowerFace 1) :=
      eval_rename_fL_slope hP t 1
    have hs2 : eval t (D 2) = slope (evalP R) ((initialOfCoords t).lowerFace 2) :=
      eval_rename_fL_slope hP t 2
    have hn0 : eval t (N 0) = -evalP R (update ((initialOfCoords t).lowerFace 0) 7 0) := by
      show eval t (-rename (fL 0) B) = _
      rw [map_neg]; exact congrArg _ (eval_rename_fL_const hP t 0)
    have hn1 : eval t (N 1) = -evalP R (update ((initialOfCoords t).lowerFace 1) 7 0) := by
      show eval t (-rename (fL 1) B) = _
      rw [map_neg]; exact congrArg _ (eval_rename_fL_const hP t 1)
    have hn2 : eval t (N 2) = -evalP R (update ((initialOfCoords t).lowerFace 2) 7 0) := by
      show eval t (-rename (fL 2) B) = _
      rw [map_neg]; exact congrArg _ (eval_rename_fL_const hP t 2)
    have hreg : ∀ k, slope (evalP R) ((initialOfCoords t).lowerFace (upperLow 0 k)) ≠ 0 := by
      intro k
      fin_cases k
      · have := hDt 0; rw [hs0] at this; exact this
      · have := hDt 1; rw [hs1] at this; exact this
      · have := hDt 2; rw [hs2] at this; exact this
    have h0 := eval_topP hP p t hreg
    rw [hT, map_zero, eq_comm, mul_eq_zero] at h0
    have hU := h0.resolve_left (prod_ne_zero_iff.mpr fun k _ ↦ hreg k)
    have q0 : eval t (N 0) / eval t (D 0) =
        solve (evalP R) ((initialOfCoords t).faceLower₁₂₃) := by
      rw [hn0, hs0, solve]; rfl
    have q1 : eval t (N 1) / eval t (D 1) =
        solve (evalP R) ((initialOfCoords t).faceLower₁₂₄) := by
      rw [hn1, hs1, solve]; rfl
    have q2 : eval t (N 2) / eval t (D 2) =
        solve (evalP R) ((initialOfCoords t).faceLower₁₃₄) := by
      rw [hn2, hs2, solve]; rfl
    rw [← hU, eval_aeval_subst, evalP]
    refine congrArg (fun w ↦ MvPolynomial.eval w R) ?_
    funext s
    fin_cases s
    · simp [N, D, Initial.upperFace, Initial.faceUpper₁, face, initialOfCoords]
    · simp [N, D, Initial.upperFace, Initial.faceUpper₁, face, initialOfCoords]
    · simp [N, D, Initial.upperFace, Initial.faceUpper₁, face, initialOfCoords]
    · simp [N, D, Initial.upperFace, Initial.faceUpper₁, face, initialOfCoords]
    · simp only [Initial.upperFace, Initial.faceUpper₁, Initial.x₁₂₃]
      simpa [face] using q0
    · simp only [Initial.upperFace, Initial.faceUpper₁, Initial.x₁₂₄]
      simpa [face] using q1
    · simp only [Initial.upperFace, Initial.faceUpper₁, Initial.x₁₃₄]
      simpa [face] using q2
    · simp
  apply hy
  have := congrArg (MvPolynomial.eval ![y 4, y 5, y 6, y 0, y 1, y 2, y 3, 0]) hGz
  rw [map_zero, eval_aeval_subst] at this
  refine Eq.trans (congrArg (MvPolynomial.eval · R) ?_) this
  funext s
  fin_cases s <;> simp [hy7]

/-- **Every invertible common Möbius map has a pole-avoiding witness** for an irreducible
full-support GA rule (gap G-S2-1 of `docs/formalization/o2-conjS-tickets.md`, option (a)):
for `(a, c) ≠ 0` some regular datum has none of its nineteen values at the pole `a / c`.
The eleven initial values are free coordinates; a lower solved value identically `p` would
make `X₇ − p` divide `R` (`lowP_ne_zero`); the first top identically `p` is excluded by the
dense-image lemma (`topP_ne_zero`), and the other tops equal the first on the GA locus. -/
theorem exists_mobiusPoleWitness_of_goodRule [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : GoodRule R) {a c : K} (hac : a ≠ 0 ∨ c ≠ 0) :
    ∃ v, MobiusPoleWitness (evalP R) a c v := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨hP, hirr, hv, hGA⟩ := hR
  have hQ := multiAffine_evalP hP
  by_cases hc : c = 0
  · obtain ⟨E, hE⟩ := exists_finset_mobiusPoleWitness hGA
    refine hE a c fun x _ ↦ ?_
    rw [hc, zero_mul, sub_zero]
    exact hac.resolve_right (not_not.mpr hc)
  set p := a / c with hp
  have hpole : ∀ x, x ≠ p → a - c * x ≠ 0 := fun x hx h0 ↦
    hx (by rw [hp, eq_div_iff hc]; linear_combination -h0)
  obtain ⟨g, hg0, hgz⟩ := hGA
  have hX : ∀ i : Fin 11, (X i - C p : MvPolynomial (Fin 11) K) ≠ 0 := fun i h0 ↦ by
    have := congrArg (MvPolynomial.eval (Pi.single i (p + 1))) h0
    simp at this
  have hW : g * (∏ i, (X i - C p)) * (∏ ℓ, lowP R p ℓ) * topP R p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hg0 (prod_ne_zero_iff.mpr fun i _ ↦ hX i))
      (prod_ne_zero_iff.mpr fun ℓ _ ↦ lowP_ne_zero hP hirr hv p ℓ))
      (topP_ne_zero hP hirr hv p)
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hW
  simp only [map_mul, map_prod, map_sub, eval_X, eval_C] at hz
  have hgz' := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hz))
  have hzi := prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul hz)))
  have hlo := prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hz))
  have htop := right_ne_zero_of_mul hz
  obtain ⟨hreg, hagree⟩ := hgz z hgz'
  have hreg' := (eightSlopeRegular_iff (Q := evalP R) _).mp hreg
  have hini : ∀ i, z i ≠ p := fun i ↦ sub_ne_zero.mp (hzi i (mem_univ i))
  have hlow : ∀ ℓ, solve (evalP R) ((initialOfCoords z).lowerFace ℓ) ≠ p := fun ℓ h ↦ by
    have := (solve_spec hQ _ (hreg'.1 ℓ) p).mpr h.symm
    rw [← eval_lowP] at this
    exact hlo ℓ (mem_univ ℓ) this
  have htop1 : (initialOfCoords z).top₁ (evalP R) ≠ p := fun h ↦ by
    have hl : ∀ k, slope (evalP R) ((initialOfCoords z).lowerFace (upperLow 0 k)) ≠ 0 :=
      fun k ↦ hreg'.1 _
    have := (solve_spec hQ _ (hreg'.2 0) p).mpr h.symm
    rw [eval_topP hP p z hl, this, mul_zero] at htop
    exact htop rfl
  refine ⟨initialOfCoords z, hreg, fun x hx ↦ hpole x ?_⟩
  obtain ⟨h12, h13, h14⟩ := hagree
  simp only [Initial.poleValues, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact hini 0
  · exact hini 1
  · exact hini 2
  · exact hini 3
  · exact hini 4
  · exact hini 5
  · exact hini 6
  · exact hini 7
  · exact hini 8
  · exact hini 9
  · exact hini 10
  · exact hlow 0
  · exact hlow 1
  · exact hlow 2
  · exact hlow 3
  · exact htop1
  · rw [← h12]; exact htop1
  · rw [← h13]; exact htop1
  · rw [← h14]; exact htop1

/-- **`GoodRule` transports along every invertible common Möbius map** (no witness hypothesis;
characteristic zero). -/
theorem goodRule_cubePull_const_of_gdet [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : GoodRule R) {g : K × K × K × K} (hg : gdet g ≠ 0) :
    GoodRule (cubePull R (fun _ ↦ g)) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  refine goodRule_cubePull_const hR hg (exists_mobiusPoleWitness_of_goodRule hR ?_)
  by_contra h
  push Not at h
  exact hg (by simp [gdet, h.1, h.2])

/-- **`IrrClass` pulls back along every invertible common Möbius map** of a `GoodRule`
(characteristic zero). With `goodRule_cubePull_const_of_gdet` this makes every common
normalisation of the paper available, including the non-generic one of Theorem 16. -/
theorem irrClass_of_irrClass_cubePull_const_of_gdet [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hR : GoodRule R) {g : K × K × K × K} (hg : gdet g ≠ 0)
    (h : IrrClass (cubePull R (fun _ ↦ g))) : IrrClass R := by
  refine irrClass_of_irrClass_cubePull_const hR.1 hg
    (exists_mobiusPoleWitness_of_goodRule hR ?_) h
  by_contra h
  push Not at h
  exact hg (by simp [gdet, h.1, h.2])

end Strong

end

end IntegrableSystems.CubeType.O2ConjSInfra
