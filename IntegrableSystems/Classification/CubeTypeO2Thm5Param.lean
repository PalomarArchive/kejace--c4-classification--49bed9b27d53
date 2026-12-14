module

public import IntegrableSystems.Classification.CubeTypeO2Thm5Family

/-!
# Theorem 5 (a), (b): kernel certificates for first jets with symbolic coefficients

Notes `docs/conjectures/o2-thm5-lean.md` §6.3, §7.

The point-jet bridge of `CubeTypeO2Thm5KernelBridge` is stated for an integer first jet `cZ`. For
cases (a), (b) the first jet is `L_{p,q,r}` with `p, q, r` free. Here:

* the linear family carries `FPoly` coefficients `lin v` in the parameter variables (`p = 256`,
  `q = 257`, `r = 258`; the coefficient variables of the supports are their codes, `< 256`),
  evaluated at the mixed valuation `mixV θ c` (`θ` on the parameters, `c` on the codes);
* **`gensVanish_orderGens`**: `D_L(Q) = 0` forces every point jet of order `k − 1` of
  `linFamF lin ++ qFam ks` to vanish at `mixV θ (coefficients of Q)` (`GensVanish`);
* **substitution** (`fsubst`, `GensVanish.subst`): on a linear subspace of the parameters given by
  a substitution `σ` fixed by `θ`, the substituted generators vanish too;
* **guarded chains** (`GStep`, `segOk`, `eval_of_segOk`): a step proves `g = 0` from
  `a · ∏ nzᵢ^{eᵢ} · g = ∑ src · gens + ∑ prev · facts`, where the guards `nzᵢ` do not vanish at
  `θ`; the checks are per step (`segOk_append`), so a chain can be split over modules;
* **`kernelPiv_of_cert`**: `KernelPiv P k piv` (zero kernel of `D_L` in degree `k` on forms that
  vanish at the pivot supports `piv`) from a guarded chain whose facts include every parameter;
* **covering trees** (`coversOk`, `exists_child_of_coversOk`, `idealOk`, `prodOk`): on
  `sat ≠ 0` either some branch polynomial `d_b` does not vanish, or the parameters lie on a
  child subspace (all of its equations vanish).

Scope: infrastructure; no case of Theorem 5 is proved here.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm5Param

open Function Finset Polynomial
open JetCert TropicalCross O2Thm5Segre O2Thm5Tower O2Thm5PointJet O2Thm5KernelBridge
open CubicFamilies (sparseForm sparseEquation sparseCoeff)

/-! ## Symbolic linear families -/

/-- The eight linear terms with formal coefficients. -/
def linFamF (lin : Fin 8 → FPoly) : List (List (Fin 8) × FPoly) :=
  (List.finRange 8).map fun v ↦ ([v], lin v)

/-- The symbolic Segre jet `L_{p,q,r}` (`p, q, r` the variables `256, 257, 258`). -/
def segreF : Fin 8 → FPoly :=
  ![[(1, [(256, 1), (257, 1), (258, 1)])], [(1, [(257, 1), (258, 1)])],
    [(1, [(256, 1), (258, 1)])], [(1, [(256, 1), (257, 1)])], [(1, [(258, 1)])],
    [(1, [(257, 1)])], [(1, [(256, 1)])], [(1, [])]]

/-- The symbolic jet `L_{-1,q,-1}` on the line of case (b) (`q` the variable `257`). -/
def segreBF : Fin 8 → FPoly :=
  ![[(1, [(257, 1)])], [(-1, [(257, 1)])], [(1, [])], [(-1, [(257, 1)])], [(-1, [])],
    [(1, [(257, 1)])], [(-1, [])], [(1, [])]]

/-! ## Valuations -/

section Val

variable {R : Type*} [CommRing R]

/-- The mixed valuation: `c` on the codes `< 256`, `θ` on the parameters. -/
def mixV (θ c : ℕ → R) : ℕ → R := fun n ↦ if n < 256 then c n else θ n

/-- All variables of `f` are parameters (`≥ 256`). -/
def HighVars (f : FPoly) : Bool := f.all fun t ↦ t.2.all fun x ↦ decide (256 ≤ x.1)

theorem eval_mixV_of_high {f : FPoly} (hf : HighVars f = true) (θ c : ℕ → R) :
    FPoly.eval f (mixV θ c) = FPoly.eval f θ := by
  simp only [HighVars, List.all_eq_true, decide_eq_true_eq] at hf
  unfold FPoly.eval
  congr 1
  refine List.map_congr_left fun t ht ↦ ?_
  unfold FMono.eval
  congr 2
  refine List.map_congr_left fun x hx ↦ ?_
  have := hf t ht x hx
  simp [mixV, show ¬ x.1 < 256 by omega]

theorem eval_mixV_var {n : ℕ} (hn : n < 256) (θ c : ℕ → R) :
    FPoly.eval (FPoly.var n) (mixV θ c) = c n := by
  simp [FPoly.var, FPoly.eval, FMono.eval, mixV, hn]

end Val

/-! ## Substitution -/

/-- The image of a variable. -/
def substV (σ : List (ℕ × FPoly)) (n : ℕ) : FPoly := (σ.lookup n).getD (FPoly.var n)

/-- The image of a monomial. -/
def fsubstM (σ : List (ℕ × FPoly)) (m : FMono) : FPoly :=
  m.foldr (fun x acc ↦ pmul (ppow (substV σ x.1) x.2) acc) [(1, [])]

/-- Substitution of the variables of `σ` (normal form by `padd`). -/
def fsubst (σ : List (ℕ × FPoly)) (f : FPoly) : FPoly :=
  psum 64 (f.map fun t ↦ pscale (t.1, []) (fsubstM σ t.2))

section Subst

variable {R : Type*} [CommRing R]

theorem eval_fsubstM (σ : List (ℕ × FPoly)) (m : FMono) (c : ℕ → R) :
    FPoly.eval (fsubstM σ m) c = FMono.eval m fun n ↦ FPoly.eval (substV σ n) c := by
  induction m with
  | nil => simp [fsubstM, FPoly.eval]
  | cons x m ih =>
    obtain ⟨k, e⟩ := x
    simp only [fsubstM, List.foldr_cons] at ih ⊢
    rw [eval_pmul, eval_ppow, ih, FMono.eval_cons]

theorem eval_fsubst (σ : List (ℕ × FPoly)) (f : FPoly) (c : ℕ → R) :
    FPoly.eval (fsubst σ f) c = FPoly.eval f fun n ↦ FPoly.eval (substV σ n) c := by
  rw [fsubst, eval_psum, List.map_map]
  rw [show FPoly.eval f (fun n ↦ FPoly.eval (substV σ n) c) =
      (f.map fun t ↦ (t.1 : R) * FMono.eval t.2 (fun n ↦ FPoly.eval (substV σ n) c)).sum from rfl]
  congr 1
  refine List.map_congr_left fun t _ ↦ ?_
  simp only [comp_apply, eval_pscale, FMono.eval_nil, mul_one, eval_fsubstM]

/-- The decidable side conditions of a substitution: it moves parameters only, to polynomials in
parameters. -/
def SubstOk (σ : List (ℕ × FPoly)) : Bool := σ.all fun p ↦ decide (256 ≤ p.1) && HighVars p.2

/-- `θ` lies on the subspace of `σ`. -/
def Fixes (σ : List (ℕ × FPoly)) (θ : ℕ → R) : Prop := ∀ p ∈ σ, FPoly.eval p.2 θ = θ p.1

theorem eval_substV_mixV {σ : List (ℕ × FPoly)} (hσ : SubstOk σ = true) {θ : ℕ → R}
    (hf : Fixes σ θ) (c : ℕ → R) (n : ℕ) :
    FPoly.eval (substV σ n) (mixV θ c) = mixV θ c n := by
  simp only [SubstOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hσ
  unfold substV
  cases h : σ.lookup n with
  | none => simp [FPoly.var, FPoly.eval, FMono.eval]
  | some v =>
    have hm := O2Thm5Family.mem_of_lookup_eq_some h
    obtain ⟨h1, h2⟩ := hσ _ hm
    simp only [Option.getD_some]
    rw [eval_mixV_of_high h2, hf _ hm]
    simp [mixV, show ¬ n < 256 by simpa using h1]

theorem eval_fsubst_mixV {σ : List (ℕ × FPoly)} (hσ : SubstOk σ = true) {θ : ℕ → R}
    (hf : Fixes σ θ) (c : ℕ → R) (g : FPoly) :
    FPoly.eval (fsubst σ g) (mixV θ c) = FPoly.eval g (mixV θ c) := by
  rw [eval_fsubst]
  congr 1
  funext n
  exact eval_substV_mixV hσ hf c n

end Subst

/-! ## The bridge for symbolic first jets -/

section Field

variable {K : Type*} [Field K]

theorem table_linF (lin : Fin 8 → FPoly) (c : ℕ → K) (S : Finset (Fin 8)) :
    ((famD (linFamF lin) c).map fun p ↦ if p.1 ⊆ S then p.2 else 0).sum =
      C (∑ v ∈ S, FPoly.eval (lin v) c) := by
  simp only [famD, linFamF, List.map_map]
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  simp only [comp_apply, List.toFinset_cons, List.toFinset_nil, insert_empty, singleton_subset_iff,
    List.length_singleton, if_true, pow_zero, mul_one]
  rw [map_sum, ← sum_filter]
  simp

theorem famD_qFam_mixV {ks : List (List (Fin 8))} (hc : ∀ l ∈ ks, code l < 256) (θ c : ℕ → K) :
    famD (qFam ks) (mixV θ c) = famD (qFam ks) c := by
  simp only [famD, qFam, List.map_map]
  refine List.map_congr_left fun l hl ↦ ?_
  simp only [comp_apply, eval_mixV_var (hc l hl)]
  simp [FPoly.var, FPoly.eval, FMono.eval]

/-! ### The `δ`-jets

The order-`(k − 1)` point jet of `linFamF lin ++ qFam ks` is the `δ`-coefficient of the cross of
the family with weight `δ⁰` on the linear terms and `δ¹` on the others (`dFamT`); computed with
series truncated after `δ¹` it is much cheaper in the kernel. -/

/-- The `δ`-family: linear terms of weight `0`, the others of weight `1`. -/
def dFamT (L : List (List (Fin 8) × FPoly)) : List (List (Fin 8) × TS) :=
  L.map fun p ↦ (p.1, shiftTS (if p.1.length = 1 then 0 else 1) p.2)

/-- The `δ`-jet of the cross `C₀ⱼ` at the point `y`. -/
def dJet (L : List (List (Fin 8) × FPoly)) (y : Fin 11 → ℤ) (j : Fin 4) : FPoly :=
  (fCross (fsparseT 1 (dFamT L)) 1 (constZ y) oneZ 0 j).getD 1 []

/-- The `δ`-jets of a list of points (`j = 1, 2, 3`). -/
def dGens (L : List (List (Fin 8) × FPoly)) (points : List (Fin 11 → ℤ)) : List FPoly :=
  points.flatMap fun y ↦ [1, 2, 3].map fun j : Fin 4 ↦ dJet L y j

section DJet

variable {R : Type*} [CommRing R]

/-- The `δ`-family modulo `δ²`. -/
noncomputable def famWD (c : ℕ → R) (L : List (List (Fin 8) × FPoly)) :
    List (Finset (Fin 8) × (R[X] ⧸ I (R := R) 1)) :=
  L.map fun p ↦ (p.1.toFinset, π 1 (C (FPoly.eval p.2 c) * X ^ (if p.1.length = 1 then 0 else 1)))

theorem φ_ftermT_w (N : ℕ) (c : ℕ → R) (n d : Fin 8 → TS) (p : List (Fin 8) × FPoly) (w : ℕ) :
    φ N c (ftermT N n d (p.1, shiftTS w p.2)) =
      π N (C (FPoly.eval p.2 c) * X ^ w) *
        ∏ i, if i ∈ p.1.toFinset then φ N c (n i) else φ N c (d i) := by
  rw [ftermT, φ_tmul, φ_fprod, List.map_ofFn, List.prod_ofFn]
  simp only [φ, TS.eval_shiftTS]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, List.mem_toFinset]
  by_cases h : i ∈ p.1 <;> simp [h]

theorem φ_fsparseT_d (c : ℕ → R) (L : List (List (Fin 8) × FPoly)) (n d : Fin 8 → TS) :
    φ 1 c (fsparseT 1 (dFamT L) n d) =
      sparseForm (famWD c L) (fun i ↦ φ 1 c (n i)) (fun i ↦ φ 1 c (d i)) := by
  induction L with
  | nil => simp [fsparseT, dFamT, sparseForm, famWD, φ]
  | cons p L ih =>
    have e : fsparseT 1 (dFamT (p :: L)) n d =
        tadd (ftermT 1 n d (p.1, shiftTS (if p.1.length = 1 then 0 else 1) p.2))
          (fsparseT 1 (dFamT L) n d) := by
      simp [fsparseT, dFamT]
    rw [e, φ_tadd, ih, φ_ftermT_w]
    simp only [sparseForm, famWD, List.map_cons, List.sum_cons]

end DJet

theorem coeff_dJet (L : List (List (Fin 8) × FPoly)) (c : ℕ → K) (y : Fin 11 → ℤ) (j : Fin 4) :
    FPoly.eval (dJet L y j) c =
      (CubeType.crossG (sparseForm (famD L c)) (fun k ↦ C (y k : K)) 1 0 j).coeff 1 := by
  set zA : Fin 11 → K[X] := fun k ↦ C (y k : K) with hzA
  have hπ := CubeType.crossG_map (H := sparseForm (famD L c)) zA 1 (π (R := K) 1)
    (HB := sparseForm (famWD c L)) (fun n d ↦ by
      rw [JetCert.sparseForm_map]
      congr 1
      simp [famD, famWD, List.map_map, Function.comp_def]) 0 j
  have hF := φ_fCross (fsparseT 1 (dFamT L)) 1 (constZ y) oneZ c
    (sparseForm (famWD c L)) (φ_fsparseT_d c L) 0 j
  have hone : (fun k ↦ φ 1 c (oneZ k)) = fun k ↦ π (R := K) 1 ((1 : Fin 11 → K[X]) k) := by
    funext k; simp [oneZ, φ_tone]
  have hz : (fun k ↦ φ 1 c (constZ y k)) = fun k ↦ π (R := K) 1 (zA k) := by
    funext k
    by_cases hy : y k = 0
    · simp [constZ, hy, hzA, φ_tzero]
    · simp [constZ, hy, hzA, φ, FPoly.const, FPoly.eval, FMono.eval]
  rw [hone, hz] at hF
  have h1 : φ 1 c (fCross (fsparseT 1 (dFamT L)) 1 (constZ y) oneZ 0 j) =
      π (R := K) 1 (CubeType.crossG (sparseForm (famD L c)) zA 1 0 j) := by
    rw [hF, hπ]
  have hdvd := (π_eq_iff (N := 1)).mp h1
  rw [dJet, ← TS.coeff_eval]
  have := (Polynomial.X_pow_dvd_iff.mp hdvd) 1 (by norm_num)
  rwa [Polynomial.coeff_sub, sub_eq_zero] at this

/-- The coefficients of `Q` by codes. -/
noncomputable abbrev coefOf (Q : MvPolynomial (Fin 8) K) : ℕ → K :=
  fun n ↦ Q.coeff (Multiaffine.squarefreeExponent (decodeSet n))

/-- **The bridge** (symbolic first jet, `δ`-form): `D_L(Q) = 0` forces every `δ`-jet of
`linFamF lin ++ qFam ks` to vanish at `mixV θ (coefOf Q)`, if the gradient of `P` at `0` is
`lin` at `θ`. -/
theorem dJet_eq_zero_of_DLF {P Q : MvPolynomial (Fin 8) K} {k : ℕ}
    (hk : 2 ≤ k) (hQ : PolyMA Q) (hQh : Q.IsHomogeneous k) {lin : Fin 8 → FPoly} {θ : ℕ → K}
    (hgrad : ∀ v, grad P 0 v = FPoly.eval (lin v) θ) (hlin : ∀ v, HighVars (lin v) = true)
    {ks : List (List (Fin 8))} (hks : KsOk k ks) (hcode : ∀ l ∈ ks, code l < 256)
    (hDL : ∀ j m, DL P Q j m = 0) (y : Fin 11 → ℤ) (j : Fin 4) :
    FPoly.eval (dJet (linFamF lin ++ qFam ks) y j) (mixV θ (coefOf Q)) = 0 := by
  set c : ℕ → K := mixV θ (coefOf Q)
  set F := linFamF lin ++ qFam ks
  rw [coeff_dJet]
  have htab : (fun S ↦ ∑ T ∈ S.powerset, sparseCoeff (famD F c) T) = dTab P Q := by
    funext S
    rw [sum_powerset_sparseCoeff]
    have e : famD F c = famD (linFamF lin) c ++ famD (qFam ks) c := by
      simp [famD, F, List.map_append]
    rw [e, List.map_append, List.sum_append, table_linF, famD_qFam_mixV hcode,
      table_q hk hQ hQh hks, dTab, eval_zero_vTab]
    have hs : (∑ v, boolVec S v * MvPolynomial.eval (fun _ ↦ (0 : K)) (MvPolynomial.pderiv v P)) =
        ∑ v ∈ S, FPoly.eval (lin v) c := by
      simp only [boolVec, ite_mul, one_mul, zero_mul]
      rw [sum_ite_mem, univ_inter]
      refine sum_congr rfl fun v _ ↦ ?_
      rw [eval_mixV_of_high (hlin v), ← hgrad v]; rfl
    rw [hs]
  have hH : sparseForm (famD F c) = homogVF (fun S ↦ ∑ T ∈ S.powerset, sparseCoeff (famD F c) T) := by
    funext n d
    rw [homogVF_residual, CubicFamilies.homogC_sparseCoeff]
  rw [hH, htab, ← eval_crossPolyV]
  set G := crossPolyV (dTab P Q) 0 j
  rw [MvPolynomial.eval_eq, finsetSum_coeff]
  refine sum_eq_zero fun m _ ↦ ?_
  simp only [← map_pow, ← map_prod]
  rw [coeff_mul_C]
  have := hDL j m
  simp only [DL] at this
  rw [this, zero_mul]

/-- The generators `G` vanish at `mixV θ (coefOf Q)` for every `Q` of degree `k` in the kernel of
`D_L`, `L = lin(θ)` the first jet. -/
def GensVanish (lin : Fin 8 → FPoly) (k : ℕ) (θ : ℕ → K) (G : List FPoly) : Prop :=
  ∀ P Q : MvPolynomial (Fin 8) K, (∀ v, grad P 0 v = FPoly.eval (lin v) θ) →
    Q.IsHomogeneous k → PolyMA Q → (∀ j m, DL P Q j m = 0) →
      ∀ g ∈ G, FPoly.eval g (mixV θ (coefOf Q)) = 0

theorem gensVanish_dGens {k : ℕ} (hk : 2 ≤ k) {lin : Fin 8 → FPoly}
    (hlin : ∀ v, HighVars (lin v) = true) {ks : List (List (Fin 8))} (hks : KsOk k ks)
    (hcode : ∀ l ∈ ks, code l < 256) (points : List (Fin 11 → ℤ)) (θ : ℕ → K) :
    GensVanish lin k θ (dGens (linFamF lin ++ qFam ks) points) := by
  intro P Q hgrad hQh hQ hDL g hg
  simp only [dGens, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨y, -, j, -, rfl⟩ := hg
  exact dJet_eq_zero_of_DLF hk hQ hQh hgrad hlin hks hcode hDL y j

theorem GensVanish.of_eq {lin : Fin 8 → FPoly} {k : ℕ} {θ : ℕ → K} {G G' : List FPoly}
    (h : GensVanish lin k θ G) (e : G = G') : GensVanish lin k θ G' := e ▸ h

theorem GensVanish.append {lin : Fin 8 → FPoly} {k : ℕ} {θ : ℕ → K} {G G' : List FPoly}
    (h : GensVanish lin k θ G) (h' : GensVanish lin k θ G') : GensVanish lin k θ (G ++ G') := by
  intro P Q hg hQh hQ hDL g hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h P Q hg hQh hQ hDL g hm
  · exact h' P Q hg hQh hQ hDL g hm

theorem GensVanish.subst {lin : Fin 8 → FPoly} {k : ℕ} {θ : ℕ → K} {G : List FPoly}
    (h : GensVanish lin k θ G) {σ : List (ℕ × FPoly)} (hσ : SubstOk σ = true) (hf : Fixes σ θ) :
    GensVanish lin k θ (G.map (fsubst σ)) := by
  intro P Q hg hQh hQ hDL g hm
  obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hm
  rw [eval_fsubst_mixV hσ hf]
  exact h P Q hg hQh hQ hDL g hg'

/-! ## Guarded chains -/

theorem getD_of_lt {α : Type*} {l : List α} {i : ℕ} (h : i < l.length) (d : α) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

/-- A guarded step: `a · ∏ nz[i]^e · g = ∑ q · gens[i] + ∑ r · facts[j]`. -/
structure GStep where
  g : FPoly
  a : ℤ
  lead : List (ℕ × ℕ)
  src : List (ℕ × FPoly)
  prev : List (ℕ × FPoly)

/-- The guard product `∏ nz[i]^e`. -/
def leadPoly (nz : List FPoly) (l : List (ℕ × ℕ)) : FPoly :=
  l.foldr (fun x acc ↦ pmul (ppow (nz.getD x.1 []) x.2) acc) [(1, [])]

/-- A guarded step is accepted, using facts of index `< b` only. -/
def gStepOk (nz gens facts : List FPoly) (b : ℕ) (st : GStep) : Bool :=
  st.a != 0 && st.lead.all (fun x ↦ decide (x.1 < nz.length)) &&
    st.prev.all (fun x ↦ decide (x.1 < b)) &&
    (padd (lincomb gens st.src) (padd (lincomb facts st.prev)
      (FPoly.neg (pscale (st.a, []) (pmul (leadPoly nz st.lead) st.g))))).isEmpty

/-- A segment of steps, the first with index `b` in the fact list. -/
def segOk (nz gens facts : List FPoly) : ℕ → List GStep → Bool
  | _, [] => true
  | b, st :: sts => gStepOk nz gens facts b st && segOk nz gens facts (b + 1) sts

theorem segOk_append (nz gens facts : List FPoly) (b : ℕ) (l l' : List GStep) :
    segOk nz gens facts b (l ++ l') =
      (segOk nz gens facts b l && segOk nz gens facts (b + l.length) l') := by
  induction l generalizing b with
  | nil => simp [segOk]
  | cons st l ih =>
    simp only [List.cons_append, segOk, ih, Bool.and_assoc, List.length_cons]
    congr 3; omega

theorem segOk_get {nz gens facts : List FPoly} :
    ∀ {b : ℕ} {l : List GStep}, segOk nz gens facts b l = true →
      ∀ (i : ℕ) (hi : i < l.length), gStepOk nz gens facts (b + i) l[i] = true
  | _, [], _, i, hi => by simp at hi
  | b, st :: l, h, i, hi => by
    simp only [segOk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := segOk_get h.2 i (by simpa using hi)
      simpa [show b + 1 + i = b + (i + 1) by omega] using this

theorem eval_lincomb_eq_zero' {base : List FPoly} {c : ℕ → K} (l : List (ℕ × FPoly))
    (hb : ∀ x ∈ l, FPoly.eval (base.getD x.1 []) c = 0) :
    FPoly.eval (lincomb base l) c = 0 := by
  rw [lincomb, eval_psum, List.map_map]
  refine List.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  simp only [Function.comp_apply, eval_pmul, hb y hy, mul_zero]

theorem eval_leadPoly_ne_zero {nz : List FPoly} {c : ℕ → K} (hnz : ∀ f ∈ nz, FPoly.eval f c ≠ 0)
    {l : List (ℕ × ℕ)} (hl : ∀ x ∈ l, x.1 < nz.length) : FPoly.eval (leadPoly nz l) c ≠ 0 := by
  induction l with
  | nil => simp [leadPoly, FPoly.eval]
  | cons x l ih =>
    simp only [leadPoly, List.foldr_cons] at ih ⊢
    rw [eval_pmul, eval_ppow]
    refine mul_ne_zero (pow_ne_zero _ ?_) (ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))
    have h := hl x List.mem_cons_self
    rw [getD_of_lt h]
    exact hnz _ (List.getElem_mem h)

variable [CharZero K]

/-- **Soundness of a guarded chain.** -/
theorem eval_of_segOk {nz gens piv : List FPoly} {steps : List GStep} {c : ℕ → K}
    (hnz : ∀ f ∈ nz, FPoly.eval f c ≠ 0) (hg : ∀ g ∈ gens, FPoly.eval g c = 0)
    (hp : ∀ f ∈ piv, FPoly.eval f c = 0)
    (h : segOk nz gens (piv ++ steps.map GStep.g) piv.length steps = true) :
    ∀ st ∈ steps, FPoly.eval st.g c = 0 := by
  set F := piv ++ steps.map GStep.g
  have key : ∀ i (hi : i < steps.length), FPoly.eval steps[i].g c = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have hs := segOk_get h i hi
      simp only [gStepOk, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
        decide_eq_true_eq, List.isEmpty_iff] at hs
      obtain ⟨⟨⟨ha, hlead⟩, hprev⟩, hz⟩ := hs
      have hF : ∀ x ∈ steps[i].prev, FPoly.eval (F.getD x.1 []) c = 0 := by
        intro x hx
        have hxb := hprev x hx
        by_cases hx1 : x.1 < piv.length
        · rw [getD_of_lt (by simp [F]; omega), List.getElem_append_left hx1]
          exact hp _ (List.getElem_mem hx1)
        · have hj : x.1 - piv.length < i := by omega
          rw [getD_of_lt (by simp [F]; omega),
            List.getElem_append_right (by omega)]
          simp only [List.getElem_map]
          exact ih _ hj (by omega)
      have h0 := congrArg (fun p ↦ FPoly.eval p c) hz
      simp only [eval_padd, eval_lincomb_eq_zero hg, eval_lincomb_eq_zero' _ hF,
        FPoly.eval_neg, eval_pscale, eval_pmul, FMono.eval_nil, mul_one, zero_add, neg_eq_zero,
        FPoly.eval_nil] at h0
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd (Int.cast_eq_zero.mp h1) ha
      · exact (mul_eq_zero.mp h1).resolve_left (eval_leadPoly_ne_zero hnz hlead)
  intro st hst
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hst
  exact key i hi

/-- **Zero kernel of `D_L` in degree `k` on forms vanishing at the pivots.** -/
def KernelPiv (P : MvPolynomial (Fin 8) K) (k : ℕ) (piv : List ℕ) : Prop :=
  ∀ Q : MvPolynomial (Fin 8) K, Q.IsHomogeneous k → PolyMA Q → (∀ j m, DL P Q j m = 0) →
    (∀ n ∈ piv, Q.coeff (Multiaffine.squarefreeExponent (decodeSet n)) = 0) → Q = 0

omit [CharZero K] in
theorem kernelZero_of_kernelPiv {P : MvPolynomial (Fin 8) K} {k : ℕ} (h : KernelPiv P k []) :
    KernelZero P k := fun Q hQh hQ hDL ↦ h Q hQh hQ hDL (by simp)

/-- The check that every parameter of `ks` is a fact of the guarded chain. -/
def gAllFacts (ks : List (List (Fin 8))) (piv : List ℕ) (steps : List GStep) : Bool :=
  ks.all fun l ↦ piv.contains (code l) || steps.any fun st ↦ st.g == FPoly.var (code l)

/-- **`KernelPiv` from a guarded chain**: the generators vanish, the guards do not, and the facts
of the chain include every parameter. -/
theorem kernelPiv_of_cert {lin : Fin 8 → FPoly} {k : ℕ} {θ : ℕ → K} {G nz : List FPoly}
    {piv : List ℕ} {steps : List GStep} {ks : List (List (Fin 8))} (hG : GensVanish lin k θ G)
    (hks : KsOk k ks) (hcode : ∀ l ∈ ks, code l < 256) (hnzH : ∀ f ∈ nz, HighVars f = true)
    (hnz : ∀ f ∈ nz, FPoly.eval f θ ≠ 0) (hpiv : ∀ n ∈ piv, n < 256)
    (hseg : segOk nz G (piv.map FPoly.var ++ steps.map GStep.g) piv.length steps = true)
    (hall : gAllFacts ks piv steps = true) :
    ∀ P : MvPolynomial (Fin 8) K, (∀ v, grad P 0 v = FPoly.eval (lin v) θ) →
      KernelPiv P k piv := by
  intro P hgrad Q hQh hQ hDL hpz
  set c : ℕ → K := mixV θ (coefOf Q)
  have hg := hG P Q hgrad hQh hQ hDL
  have hnz' : ∀ f ∈ nz, FPoly.eval f c ≠ 0 := fun f hf ↦ by
    rw [eval_mixV_of_high (hnzH f hf)]; exact hnz f hf
  have hp : ∀ f ∈ piv.map FPoly.var, FPoly.eval f c = 0 := by
    intro f hf
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hf
    rw [eval_mixV_var (hpiv n hn)]
    exact hpz n hn
  have hseg' : segOk nz G (piv.map FPoly.var ++ steps.map GStep.g) (piv.map FPoly.var).length
      steps = true := by rw [List.length_map]; exact hseg
  have hfacts := eval_of_segOk hnz' hg hp hseg'
  have hzero : ∀ T : Finset (Fin 8), Q.coeff (Multiaffine.squarefreeExponent T) = 0 := by
    intro T
    by_cases hT : T.card = k
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ((hks.2.1 T).mpr hT)
      simp only [gAllFacts, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq,
        List.contains_iff_mem] at hall
      rcases hall l hl with hm | ⟨st, hst, hgst⟩
      · simpa only [(hks.2.2 l hl).2.2] using hpz _ hm
      · have := hfacts st hst
        rw [hgst, eval_mixV_var (hcode l hl)] at this
        simpa only [coefOf, (hks.2.2 l hl).2.2] using this
    · exact coeff_squarefree_eq_zero hQh hT
  rw [← Multiaffine.polynomial_recover Q hQ]
  have : Multiaffine.recover Q = 0 := funext hzero
  rw [this]
  simp [Multiaffine.polynomial]

end Field

/-! ## Covering trees -/

section Cover

variable {K : Type*} [Field K]

/-- The product of a list. -/
def prodL (l : List FPoly) : FPoly := l.foldr pmul [(1, [])]

theorem eval_prodL (l : List FPoly) (c : ℕ → K) :
    FPoly.eval (prodL l) c = (l.map fun f ↦ FPoly.eval f c).prod := by
  induction l with
  | nil => simp [prodL, FPoly.eval]
  | cons f l ih => simp only [prodL, List.foldr_cons] at ih ⊢; rw [eval_pmul, ih]; simp

/-- The result of a kernel certificate at the parameters `θ`: for every `P` with first jet
`lin(θ)`, `D_L` has zero kernel in degree `k` on forms vanishing at one of the pivot lists. -/
def KRes (lin : Fin 8 → FPoly) (k : ℕ) (pivs : List (List ℕ)) (θ : ℕ → K) : Prop :=
  ∀ P : MvPolynomial (Fin 8) K, (∀ v, grad P 0 v = FPoly.eval (lin v) θ) →
    ∃ piv ∈ pivs, KernelPiv P k piv

/-- A covering identity `∑ μ_b d_b = c · (sat · ∏ tup)^e`. -/
structure Cover where
  tup : List FPoly
  mu : List FPoly
  c : ℤ
  e : ℕ

def coverOk (sat : FPoly) (ds : List FPoly) (cv : Cover) : Bool :=
  cv.c != 0 && (padd (combo ds cv.mu)
    (FPoly.neg (pscale (cv.c, []) (ppow (pmul sat (prodL cv.tup)) cv.e)))).isEmpty

/-- The choices of one equation per child. -/
def choices : List (List FPoly) → List (List FPoly)
  | [] => [[]]
  | ch :: chs => ch.flatMap fun e ↦ (choices chs).map (e :: ·)

/-- Every covering identity holds and every choice is covered. -/
def coversOk (sat : FPoly) (ds : List FPoly) (covers : List Cover) (Ch : List (List FPoly)) :
    Bool :=
  covers.all (coverOk sat ds) && (choices Ch).all fun t ↦ covers.any fun cv ↦ cv.tup == t

theorem exists_all_of_choices (Z : FPoly → Prop) :
    ∀ Ch : List (List FPoly), (∀ t ∈ choices Ch, ∃ e ∈ t, Z e) → ∃ ch ∈ Ch, ∀ e ∈ ch, Z e
  | [], h => by
    obtain ⟨e, he, -⟩ := h [] (by simp [choices])
    simp at he
  | ch :: chs, h => by
    classical
    by_cases hall : ∀ e ∈ ch, Z e
    · exact ⟨ch, List.mem_cons_self, hall⟩
    · push_neg at hall
      obtain ⟨e₀, he₀, hz⟩ := hall
      obtain ⟨ch', hch', h'⟩ := exists_all_of_choices Z chs fun t ht ↦ by
        obtain ⟨e, he, hze⟩ := h (e₀ :: t) (by
          simp only [choices, List.mem_flatMap, List.mem_map]
          exact ⟨e₀, he₀, t, ht, rfl⟩)
        rcases List.mem_cons.mp he with rfl | he
        · exact absurd hze hz
        · exact ⟨e, he, hze⟩
      exact ⟨ch', List.mem_cons_of_mem _ hch', h'⟩

theorem exists_child_of_coversOk [CharZero K] {sat : FPoly} {ds : List FPoly} {covers : List Cover}
    {Ch : List (List FPoly)} (h : coversOk sat ds covers Ch = true) {θ : ℕ → K}
    (hsat : FPoly.eval sat θ ≠ 0) (hd : ∀ d ∈ ds, FPoly.eval d θ = 0) :
    ∃ ch ∈ Ch, ∀ e ∈ ch, FPoly.eval e θ = 0 := by
  simp only [coversOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨hc, hch⟩ := h
  refine exists_all_of_choices _ Ch fun t ht ↦ ?_
  obtain ⟨cv, hcv, rfl⟩ := hch t ht
  have hok := hc cv hcv
  simp only [coverOk, Bool.and_eq_true, bne_iff_ne, ne_eq, List.isEmpty_iff] at hok
  obtain ⟨hc0, hz⟩ := hok
  have h0 := congrArg (fun p ↦ FPoly.eval p θ) hz
  simp only [eval_padd, eval_combo_eq_zero hd, FPoly.eval_neg, eval_pscale, eval_ppow,
    eval_pmul, eval_prodL, FMono.eval_nil, mul_one, zero_add, neg_eq_zero, FPoly.eval_nil] at h0
  have h1 := (pow_eq_zero_iff'.mp ((mul_eq_zero.mp h0).resolve_left
    (Int.cast_ne_zero.mpr hc0))).1
  have h2 := (mul_eq_zero.mp h1).resolve_left hsat
  obtain ⟨x, hx, hx0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h2)
  exact ⟨x, hx, hx0⟩

/-- `f ≡ g` modulo the equations `eqs`, with cofactors `hs`. -/
def idealOk (eqs : List FPoly) (f g : FPoly) (hs : List FPoly) : Bool :=
  (padd f (padd (FPoly.neg g) (FPoly.neg (combo eqs hs)))).isEmpty

theorem eval_eq_of_idealOk {eqs : List FPoly} {f g : FPoly} {hs : List FPoly}
    (h : idealOk eqs f g hs = true) {θ : ℕ → K} (he : ∀ e ∈ eqs, FPoly.eval e θ = 0) :
    FPoly.eval f θ = FPoly.eval g θ := by
  simp only [idealOk, List.isEmpty_iff] at h
  have h0 := congrArg (fun p ↦ FPoly.eval p θ) h
  simp only [eval_padd, FPoly.eval_neg, eval_combo_eq_zero he, neg_zero, add_zero,
    FPoly.eval_nil] at h0
  linear_combination h0

/-- The substitution `σ` is fixed on the subspace of `eqs` (cofactors `hss`). -/
def fixOk (eqs : List FPoly) (σ : List (ℕ × FPoly)) (hss : List (List FPoly)) : Bool :=
  σ.length == hss.length && (σ.zip hss).all fun x ↦ idealOk eqs x.1.2 (FPoly.var x.1.1) x.2

theorem fixes_of_fixOk {eqs : List FPoly} {σ : List (ℕ × FPoly)} {hss : List (List FPoly)}
    (h : fixOk eqs σ hss = true) {θ : ℕ → K} (he : ∀ e ∈ eqs, FPoly.eval e θ = 0) :
    Fixes σ θ := by
  simp only [fixOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hl, h⟩ := h
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hm : (σ[i], hss[i]'(hl ▸ hi)) ∈ σ.zip hss := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [← hl, hi], by simp⟩
  rw [eval_eq_of_idealOk (h _ hm) he]
  simp [FPoly.var, FPoly.eval, FMono.eval]

theorem rels_of_relsOk {eqs rels : List FPoly} {hss : List (List FPoly)}
    (h : (rels.zip hss).all (fun x ↦ idealOk eqs x.1 [] x.2) = true ∧ rels.length = hss.length)
    {θ : ℕ → K} (he : ∀ e ∈ eqs, FPoly.eval e θ = 0) : ∀ e ∈ rels, FPoly.eval e θ = 0 := by
  obtain ⟨h, hl⟩ := h
  simp only [List.all_eq_true] at h
  intro e hm
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  have hm' : (rels[i], hss[i]'(hl ▸ hi)) ∈ rels.zip hss := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [← hl, hi], by simp⟩
  rw [eval_eq_of_idealOk (h _ hm') he]
  simp

/-- `sat · d = c · ∏ fᵢ^{eᵢ}` with every `eᵢ ≥ 1`. -/
def prodOk (sat d : FPoly) (fs : List (FPoly × ℕ)) (c : ℤ) : Bool :=
  c != 0 && fs.all (fun x ↦ decide (1 ≤ x.2)) &&
    (padd (pmul sat d) (FPoly.neg (pscale (c, []) (prodL (fs.map fun x ↦ ppow x.1 x.2))))).isEmpty

theorem nz_of_prodOk {sat d : FPoly} {fs : List (FPoly × ℕ)} {c : ℤ} (h : prodOk sat d fs c = true)
    {θ : ℕ → K} (hsat : FPoly.eval sat θ ≠ 0) (hd : FPoly.eval d θ ≠ 0) :
    ∀ f ∈ fs.map Prod.fst, FPoly.eval f θ ≠ 0 := by
  simp only [prodOk, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, decide_eq_true_eq,
    List.isEmpty_iff] at h
  obtain ⟨⟨-, he⟩, hz⟩ := h
  have h0 := congrArg (fun p ↦ FPoly.eval p θ) hz
  simp only [eval_padd, eval_pmul, FPoly.eval_neg, eval_pscale, eval_prodL, FMono.eval_nil,
    mul_one, FPoly.eval_nil, List.map_map] at h0
  have hprod : ((fs.map ((fun f ↦ FPoly.eval f θ) ∘ fun x ↦ ppow x.1 x.2))).prod ≠ 0 := by
    intro h0'
    rw [h0', mul_zero, neg_zero, add_zero] at h0
    exact mul_ne_zero hsat hd h0
  intro f hf
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
  intro hx0
  apply hprod
  refine List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, ?_⟩)
  simp only [comp_apply, eval_ppow, hx0]
  exact zero_pow (by have := he x hx; omega)

/-- **A node of a covering tree**: on `sat ≠ 0` (and the equations of the path), either a branch
polynomial does not vanish or a child's equations all vanish. -/
theorem node_of [CharZero K] {R : (ℕ → K) → Prop} {path : List FPoly} {sat : FPoly}
    {ds : List FPoly} {covers : List Cover} {Ch : List (List FPoly)}
    (hcov : coversOk sat ds covers Ch = true)
    (hbr : ∀ d ∈ ds, ∀ θ : ℕ → K, (∀ e ∈ path, FPoly.eval e θ = 0) → FPoly.eval sat θ ≠ 0 →
      FPoly.eval d θ ≠ 0 → R θ)
    (hch : ∀ ch ∈ Ch, ∀ θ : ℕ → K, (∀ e ∈ path ++ ch, FPoly.eval e θ = 0) →
      FPoly.eval sat θ ≠ 0 → R θ) :
    ∀ θ : ℕ → K, (∀ e ∈ path, FPoly.eval e θ = 0) → FPoly.eval sat θ ≠ 0 → R θ := by
  intro θ he hs
  by_cases h : ∃ d ∈ ds, FPoly.eval d θ ≠ 0
  · obtain ⟨d, hd, hd0⟩ := h
    exact hbr d hd θ he hs hd0
  · push_neg at h
    obtain ⟨ch, hch', hz⟩ := exists_child_of_coversOk hcov hs h
    refine hch ch hch' θ (fun e he' ↦ ?_) hs
    rcases List.mem_append.mp he' with h1 | h1
    · exact he e h1
    · exact hz e h1

end Cover

end IntegrableSystems.CubeType.O2Thm5Param
