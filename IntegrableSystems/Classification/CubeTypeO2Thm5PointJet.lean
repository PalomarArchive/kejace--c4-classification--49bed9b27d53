module

public import IntegrableSystems.Classification.CubeTypeO2Thm5Tower
public import IntegrableSystems.Classification.CubeTypeJetCertificate

/-!
# Point jets: the dilation jet tower at integer points, as kernel-computable data

Notes `docs/conjectures/o2-thm5-lean.md` §4.2; reference implementation
`scripts/cas/o2-thm5/pointjet.py` (an exact mirror of `pointJet`).

A rule with root `0`, given as a family `∑ a_S X^S` (`S` nonempty lists of distinct slots, `a_S`
integer polynomials `FPoly` in parameters), has the dilation `ε⁻¹ P(ε x) = ∑ a_S ε^{|S|-1} x^S`.
At an integer point `z = y` (no line) the cross `C₀ⱼ` of the dilation is a polynomial in `ε`;
`pointJet N L y j` computes its coefficients of `ε⁰ … ε^N` by truncated series arithmetic
(`CubeTypeJetCertificate`: `tadd`, `tmul`, `fCross`). Terms with `|S| > N + 1` are dropped
syntactically (they enter above `ε^N`), so a family may list every monomial at no cost.

* **`pointJet_eq_zero`**: if `P` is a GA multi-affine polynomial with
  `evalP P = sparseEquation (famK L c)` (`L` admissible, so `P(0) = 0`), every coefficient of every point jet vanishes at `c`.
* **`pointGens_eval_eq_zero`**: the same for the generator list of several points.

These generators feed the chain certificates of `CubeTypeJetCertificate` (`Step`, `chainOk`).
Scope: infrastructure; no exclusion or classification is proved here.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm5PointJet

open Polynomial
open JetCert TropicalCross
open CubicFamilies (sparseForm sparseEquation)

/-! ## The weighted sparse form -/

/-- `ε^w a` as a series. -/
def shiftTS (w : ℕ) (a : FPoly) : TS := List.replicate w [] ++ [a]

/-- One weighted term `a(ε) ∏_{i ∈ S} nᵢ ∏_{i ∉ S} dᵢ`. -/
def ftermT (N : ℕ) (n d : Fin 8 → TS) (p : List (Fin 8) × TS) : TS :=
  tmul N p.2 (fprod N (List.ofFn fun i ↦ if p.1.contains i then n i else d i))

/-- The weighted sparse pair form. -/
def fsparseT (N : ℕ) (L : List (List (Fin 8) × TS)) (n d : Fin 8 → TS) : TS :=
  L.foldr (fun p acc ↦ tadd (ftermT N n d p) acc) []

/-- The dilation family truncated at `ε^N`: `a_S ε^{|S|-1}`, terms with `|S| > N + 1` dropped. -/
def dilFam (N : ℕ) (L : List (List (Fin 8) × FPoly)) : List (List (Fin 8) × TS) :=
  (L.filter fun p ↦ p.1.length ≤ N + 1).map fun p ↦ (p.1, shiftTS (p.1.length - 1) p.2)

/-- The constant data `z = y`. -/
def constZ (y : Fin 11 → ℤ) : Fin 11 → TS := fun k ↦ if y k = 0 then tzero else [FPoly.const (y k)]

/-- **Point jet**: the coefficients of `ε⁰ … ε^N` of the cross `C₀ⱼ` of the dilation at the
point `y`. -/
def pointJet (N : ℕ) (L : List (List (Fin 8) × FPoly)) (y : Fin 11 → ℤ) (j : Fin 4) : TS :=
  fCross (fsparseT N (dilFam N L)) N (constZ y) oneZ 0 j

/-- The point-jet generators of one point, for `j = 1, 2, 3`, orders `0 … N`. -/
def pointJets (N : ℕ) (L : List (List (Fin 8) × FPoly)) (y : Fin 11 → ℤ) : List FPoly :=
  [1, 2, 3].flatMap fun j : Fin 4 ↦ (pointJet N L y j).take (N + 1)

/-- The point-jet generators of a list of points. -/
def pointGens (N : ℕ) (L : List (List (Fin 8) × FPoly)) (points : List (Fin 11 → ℤ)) :
    List FPoly :=
  points.flatMap (pointJets N L)

/-! ## Soundness -/

section Sound

variable {R : Type*} [CommRing R]

theorem TS.eval_shiftTS (c : ℕ → R) (w : ℕ) (a : FPoly) :
    TS.eval c (shiftTS w a) = C (FPoly.eval a c) * X ^ w := by
  induction w with
  | zero => simp [shiftTS]
  | succ w ih =>
    simp only [shiftTS, List.replicate_succ, List.cons_append, TS.eval_cons, FPoly.eval_nil,
      map_zero, zero_add] at ih ⊢
    rw [ih, pow_succ]; ring

/-- The weighted family modulo `ε^{N+1}`. -/
noncomputable def famW (N : ℕ) (c : ℕ → R) (L : List (List (Fin 8) × FPoly)) :
    List (Finset (Fin 8) × (R[X] ⧸ I (R := R) N)) :=
  L.map fun p ↦ (p.1.toFinset, π N (C (FPoly.eval p.2 c) * X ^ (p.1.length - 1)))

theorem φ_ftermT (N : ℕ) (c : ℕ → R) (n d : Fin 8 → TS) (p : List (Fin 8) × FPoly) :
    φ N c (ftermT N n d (p.1, shiftTS (p.1.length - 1) p.2)) =
      π N (C (FPoly.eval p.2 c) * X ^ (p.1.length - 1)) *
        ∏ i, if i ∈ p.1.toFinset then φ N c (n i) else φ N c (d i) := by
  rw [ftermT, φ_tmul, φ_fprod, List.map_ofFn, List.prod_ofFn]
  simp only [φ, TS.eval_shiftTS]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, List.mem_toFinset]
  by_cases h : i ∈ p.1 <;> simp [h]

theorem φ_fsparseT (N : ℕ) (c : ℕ → R) (L : List (List (Fin 8) × FPoly)) (n d : Fin 8 → TS) :
    φ N c (fsparseT N (dilFam N L) n d) =
      sparseForm (famW N c L) (fun i ↦ φ N c (n i)) (fun i ↦ φ N c (d i)) := by
  induction L with
  | nil => simp [fsparseT, dilFam, sparseForm, famW, φ]
  | cons p L ih =>
    by_cases hp : p.1.length ≤ N + 1
    · have e : fsparseT N (dilFam N (p :: L)) n d =
          tadd (ftermT N n d (p.1, shiftTS (p.1.length - 1) p.2)) (fsparseT N (dilFam N L) n d) := by
        simp [fsparseT, dilFam, hp]
      rw [e, φ_tadd, ih, φ_ftermT]
      simp only [sparseForm, famW, List.map_cons, List.sum_cons]
    · have e : fsparseT N (dilFam N (p :: L)) n d = fsparseT N (dilFam N L) n d := by
        simp [fsparseT, dilFam, hp]
      have h0 : π N (C (FPoly.eval p.2 c) * X ^ (p.1.length - 1) : R[X]) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact Dvd.dvd.mul_left (pow_dvd_pow X (by omega)) _
      rw [e, ih]
      simp only [sparseForm, famW, List.map_cons, List.sum_cons, h0, zero_mul, zero_add]

end Sound

section Bridge

variable {K : Type*} [Field K]

/-- The weighted family over `K[ε]`. -/
noncomputable def famE (L : List (List (Fin 8) × FPoly)) (c : ℕ → K) :
    List (Finset (Fin 8) × K[X]) :=
  L.map fun p ↦ (p.1.toFinset, C (FPoly.eval p.2 c) * X ^ (p.1.length - 1))

/-- The family scaled at `ε₀`. -/
noncomputable def famS (L : List (List (Fin 8) × FPoly)) (c : ℕ → K) (ε : K) :
    List (Finset (Fin 8) × K) :=
  L.map fun p ↦ (p.1.toFinset, FPoly.eval p.2 c * ε ^ (p.1.length - 1))

/-- Admissible family: nonempty supports without repetitions. -/
def Admissible (L : List (List (Fin 8) × FPoly)) : Prop :=
  ∀ p ∈ L, p.1 ≠ [] ∧ p.1.Nodup

theorem sparseEquation_famS {L : List (List (Fin 8) × FPoly)} (hL : Admissible L)
    (c : ℕ → K) {ε : K} (hε : ε ≠ 0) (x : Fin 8 → K) :
    sparseEquation (famS L c ε) x = ε⁻¹ * sparseEquation (famK L c) (fun v ↦ x v * ε) := by
  simp only [sparseEquation, famS, famK, List.map_map, Function.comp_def]
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun p hp ↦ ?_
  obtain ⟨hne, hnd⟩ := hL p hp
  have hcard : p.1.toFinset.card = p.1.length := List.toFinset_card_of_nodup hnd
  have hpos : 1 ≤ p.1.length := List.length_pos_iff.mpr hne
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
  have : ε ^ p.1.length = ε * ε ^ (p.1.length - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [this]
  field_simp

/-- **The point jet computes the cross of the weighted family**: its coefficients of `ε⁰ … ε^N`
are those of `crossG (sparseForm (famE L c))` at the constant data `y`. -/
theorem coeff_pointJet (L : List (List (Fin 8) × FPoly)) (c : ℕ → K) (N : ℕ) (y : Fin 11 → ℤ)
    (j : Fin 4) {k : ℕ} (hk : k ≤ N) :
    FPoly.eval ((pointJet N L y j).getD k []) c =
      (CubeType.crossG (sparseForm (famE L c)) (fun k ↦ C (y k : K)) 1 0 j).coeff k := by
  set zA : Fin 11 → K[X] := fun k ↦ C (y k : K) with hzA
  have hπ := CubeType.crossG_map (H := sparseForm (famE L c)) zA 1 (π (R := K) N)
    (HB := sparseForm (famW N c L)) (fun n d ↦ by
      rw [JetCert.sparseForm_map]
      congr 1
      simp [famE, famW, List.map_map, Function.comp_def]) 0 j
  have hF := φ_fCross (fsparseT N (dilFam N L)) N (constZ y) oneZ c
    (sparseForm (famW N c L)) (φ_fsparseT N c L) 0 j
  have hone : (fun k ↦ φ N c (oneZ k)) = fun k ↦ π (R := K) N ((1 : Fin 11 → K[X]) k) := by
    funext k; simp [oneZ, φ_tone]
  have hz : (fun k ↦ φ N c (constZ y k)) = fun k ↦ π (R := K) N (zA k) := by
    funext k
    by_cases hy : y k = 0
    · simp [constZ, hy, hzA, φ_tzero]
    · simp [constZ, hy, hzA, φ, FPoly.const, FPoly.eval, FMono.eval]
  rw [hone, hz] at hF
  have h1 : φ N c (pointJet N L y j) = π (R := K) N (CubeType.crossG (sparseForm (famE L c)) zA 1 0 j) := by
    rw [pointJet, hF, hπ]
  have hdvd := (π_eq_iff (N := N)).mp h1
  rw [← TS.coeff_eval]
  have := (Polynomial.X_pow_dvd_iff.mp hdvd) k (Nat.lt_succ_of_le hk)
  rwa [Polynomial.coeff_sub, sub_eq_zero] at this

/-- **GA forces every point jet to vanish.** -/
theorem pointJet_eq_zero [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hG : GenericAgree (evalP P))
    {L : List (List (Fin 8) × FPoly)} (hL : Admissible L) {c : ℕ → K}
    (hPL : evalP P = sparseEquation (famK L c)) (N : ℕ) (y : Fin 11 → ℤ) (j : Fin 4) {k : ℕ}
    (hk : k ≤ N) : FPoly.eval ((pointJet N L y j).getD k []) c = 0 := by
  set zA : Fin 11 → K[X] := fun k ↦ C (y k : K) with hzA
  -- the cross of the weighted family is the zero polynomial
  have hPA : CubeType.crossG (sparseForm (famE L c)) zA 1 0 j = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono fun ε hε ↦ ?_
    have hε' : ε ≠ 0 := fun e ↦ hε.2 e
    show IsRoot _ ε
    have hm := CubeType.crossG_map (H := sparseForm (famE L c)) zA 1 (Polynomial.evalRingHom ε)
      (HB := sparseForm (famS L c ε)) (fun n d ↦ by
        rw [JetCert.sparseForm_map]
        congr 1
        simp [famE, famS, List.map_map, Function.comp_def]) 0 j
    rw [coe_evalRingHom] at hm
    rw [IsRoot, hm]
    have h1 : (fun k ↦ Polynomial.eval ε ((1 : Fin 11 → K[X]) k)) = 1 := by
      funext k; simp
    rw [h1]
    have hGS : GenericAgree (sparseEquation (famS L c ε)) := by
      have hGε := O2Thm5Segre.genericAgree_scaledTr hP hG 0 hε'
      have e : evalP (O2Thm5Segre.scaledTr P 0 ε) = sparseEquation (famS L c ε) := by
        funext x
        rw [sparseEquation_famS hL c hε', ← hPL]
        simp only [evalP, O2Thm5Segre.eval_scaledTr hP, zero_add]
      rwa [e] at hGε
    have hz := CubicFamilies.sparse_crosses_zero_of_genericAgree hGS
      (fun k ↦ (Polynomial.evalRingHom ε) (zA k))
    fin_cases j
    · simp [CubeType.crossG]
    · exact hz.1
    · exact hz.2.1
    · exact hz.2.2
  rw [coeff_pointJet L c N y j hk, hPA, Polynomial.coeff_zero]

/-- **All point-jet generators vanish** at a GA member with root `0`. -/
theorem pointGens_eval_eq_zero [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hG : GenericAgree (evalP P))
    {L : List (List (Fin 8) × FPoly)} (hL : Admissible L) {c : ℕ → K}
    (hPL : evalP P = sparseEquation (famK L c)) (N : ℕ) (points : List (Fin 11 → ℤ)) :
    ∀ g ∈ pointGens N L points, FPoly.eval g c = 0 := by
  intro g hg
  simp only [pointGens, pointJets, List.mem_flatMap] at hg
  obtain ⟨y, -, j, -, hgj⟩ := hg
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgj
  have hkN : k ≤ N := by
    rw [List.length_take] at hk; omega
  have := pointJet_eq_zero hP hG hL hPL N y j hkN
  rw [List.getElem_take]
  have hk' : k < (pointJet N L y j).length := by
    rw [List.length_take] at hk; omega
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some] at this

end Bridge

end IntegrableSystems.CubeType.O2Thm5PointJet
