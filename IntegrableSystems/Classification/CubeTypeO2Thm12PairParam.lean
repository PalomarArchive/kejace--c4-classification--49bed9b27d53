module

public import IntegrableSystems.Classification.CubeTypeO2Thm12Rigidity
public import IntegrableSystems.Classification.CubeTypeO2Thm5Param

/-!
# Theorem 12: pair kernel certificates with symbolic first jets (T12.3, I4/I5)

Notes `docs/conjectures/o2-thm12-lean.md` §3 item 1; jet tower `docs/conjectures/o2-jet-tower.md`
§13.2 (Theorem 9). Pair version of `O2Thm5Param` (and of `O2Thm5KernelBridge`).

Variables of the pair families: the coefficient of the support `T` in the lower rule is the
variable `code T` (`< 256`), in the upper rule the variable `512 + code T`; the parameters
`p, q` are `256, 257` (as in `O2Thm5Param`; `r = 1`). Valuation `mixV2 θ cl cu`.

* `segre2F`: the symbolic first jet `L_{p,q,1}` (`segreVec p q 1`).
* **`eval_crossPolyV2V`**: pair cross polynomials of tables evaluate to the pair cross values of
  the table forms (`homogVF`), over any commutative ring.
* `dJet2`, `dGens2`: the pair `δ`-jets (the `δ`-coefficient of the pair cross of
  `(lin + δ Q^{lo}, lin + δ Q^{up})` at a point), and **`coeff_dJet2`**.
* **`dJet2_eq_zero_of_DL2`** (the bridge): `D^{(2)}_L(Q^{lo}, Q^{up}) = 0` forces every pair
  `δ`-jet of `(linFamF lin ++ qFam ks, linFamF lin ++ qFamU ks)` to vanish at
  `mixV2 θ (coefOf Q^{lo}) (coefOf Q^{up})`; `GensVanish2`, `gensVanish2_dGens2`, substitution.
* `PairKernelPiv` (zero kernel of `D^{(2)}_L` in degree `k` on pairs vanishing at the pivot
  variables) and **`pairKernelPiv_of_cert`** (from a guarded chain of `O2Thm5Param` whose facts
  and pivots cover both rules); `pairKernelZero_of_pairKernelPiv`; `KRes2`.

Not claimed: any kernel computation.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12PairParam

open Function Finset Polynomial
open JetCert TropicalCross O2Thm5Segre O2Thm5Tower O2Thm5PointJet O2Thm5KernelBridge O2Thm5Param
open O2PairTable O2Thm12Pair O2Thm12Rigidity
open CubicFamilies (sparseForm sparseEquation sparseCoeff)
open SymmetricOctic (lowerVecVal)

/-! ## Families and valuations -/

/-- The symbolic first jet `L_{p,q,1}` (`p, q` the variables `256, 257`). -/
def segre2F : Fin 8 → FPoly :=
  ![[(1, [(256, 1), (257, 1)])], [(1, [(257, 1)])], [(1, [(256, 1)])], [(1, [(256, 1), (257, 1)])],
    [(1, [])], [(1, [(257, 1)])], [(1, [(256, 1)])], [(1, [])]]

/-- One free parameter per support of the upper rule (variable `512 + code`). -/
def qFamU (ks : List (List (Fin 8))) : List (List (Fin 8) × FPoly) :=
  ks.map fun l ↦ (l, FPoly.var (512 + code l))

section Val

variable {R : Type*} [CommRing R]

/-- The pair valuation: `cl` on the lower codes, `θ` on the parameters, `cu` on the upper codes. -/
def mixV2 (θ cl cu : ℕ → R) : ℕ → R :=
  fun n ↦ if n < 256 then cl n else if n < 512 then θ n else cu (n - 512)

/-- All variables of `f` are parameters (`256 ≤ x < 512`). -/
def ParVars (f : FPoly) : Bool :=
  f.all fun t ↦ t.2.all fun x ↦ decide (256 ≤ x.1) && decide (x.1 < 512)

theorem eval_mixV2_of_par {f : FPoly} (hf : ParVars f = true) (θ cl cu : ℕ → R) :
    FPoly.eval f (mixV2 θ cl cu) = FPoly.eval f θ := by
  simp only [ParVars, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hf
  unfold FPoly.eval
  congr 1
  refine List.map_congr_left fun t ht ↦ ?_
  unfold FMono.eval
  congr 2
  refine List.map_congr_left fun x hx ↦ ?_
  have := hf t ht x hx
  simp [mixV2, show ¬ x.1 < 256 by omega, show x.1 < 512 by omega]

theorem eval_var (n : ℕ) (c : ℕ → R) : FPoly.eval (FPoly.var n) c = c n := by
  simp [FPoly.var, FPoly.eval, FMono.eval]

theorem mixV2_lo {n : ℕ} (hn : n < 256) (θ cl cu : ℕ → R) : mixV2 θ cl cu n = cl n := by
  simp [mixV2, hn]

theorem mixV2_up (n : ℕ) (θ cl cu : ℕ → R) : mixV2 θ cl cu (512 + n) = cu n := by
  simp [mixV2, show ¬ 512 + n < 256 by omega, show ¬ 512 + n < 512 by omega]

end Val

/-! ## Evaluation of pair table crosses -/

section Table

variable {A : Type*} [CommRing A]

/-- **Evaluation bridge for pair tables**: `eval_z C_ij(Vl, Vu) = crossG2 (homogVF Vl) (homogVF Vu)`. -/
theorem eval_crossPolyV2V (Vl Vu : Finset (Fin 8) → A) (z : Fin 11 → A) (i j : Fin 4) :
    MvPolynomial.eval z (crossPolyV2 Vl Vu i j) =
      crossG2 (homogVF Vl) (homogVF Vu) z 1 i j := by
  have hB : ∀ ℓ, MvPolynomial.eval z (lowerBV Vl ℓ) = lowerBG (homogVF Vl) z 1 ℓ := fun ℓ ↦ by
    rw [lowerBV, eval_homogV, lowerBG]
    congr 1 <;> fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecV, lowerVecVal]
  have hA : ∀ ℓ, MvPolynomial.eval z (lowerAV Vl ℓ) = lowerAG (homogVF Vl) z 1 ℓ := fun ℓ ↦ by
    rw [lowerAV, map_sub, eval_homogV, hB, lowerBG, lowerAG]
    have h := homogVF_update_seven Vl (lowerVecVal z 1 ℓ) (lowerVecVal (1 : Fin 11 → A) 1 ℓ) 1 1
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
      MvPolynomial.eval z (homogV Vu (upperNV Vl x i) (upperDV Vl y i)) =
        homogVF Vu (upperNG (homogVF Vl) z 1 (MvPolynomial.eval z x) i)
          (upperDG (homogVF Vl) z 1 (MvPolynomial.eval z y) i) := by
    intro x y i
    rw [eval_homogV]
    congr 1 <;> fin_cases i <;> ext j <;> fin_cases j <;>
      simp [upperNV, upperDV, upperNG, upperDG, hB, hA]
  simp only [crossPolyV2, crossG2, upperBV2, upperAV2, upperBG2, upperAG2, map_sub, map_mul, hU,
    map_zero, map_one]

end Table

/-! ## Pair `δ`-jets -/

/-- The pair `δ`-jet of the cross `C₀ⱼ` at the point `y`. -/
def dJet2 (Llo Lup : List (List (Fin 8) × FPoly)) (y : Fin 11 → ℤ) (j : Fin 4) : FPoly :=
  (fCross2 (fsparseT 1 (dFamT Llo)) (fsparseT 1 (dFamT Lup)) 1 (constZ y) oneZ 0 j).getD 1 []

/-- The pair `δ`-jets of a list of points (`j = 1, 2, 3`). -/
def dGens2 (Llo Lup : List (List (Fin 8) × FPoly)) (points : List (Fin 11 → ℤ)) : List FPoly :=
  points.flatMap fun y ↦ [1, 2, 3].map fun j : Fin 4 ↦ dJet2 Llo Lup y j

noncomputable section

variable {K : Type*} [Field K]

/-- **The pair `δ`-jet computes the `δ`-coefficient of the pair cross.** -/
theorem coeff_dJet2 (Llo Lup : List (List (Fin 8) × FPoly)) (c : ℕ → K) (y : Fin 11 → ℤ)
    (j : Fin 4) :
    FPoly.eval (dJet2 Llo Lup y j) c =
      (crossG2 (sparseForm (famD Llo c)) (sparseForm (famD Lup c)) (fun k ↦ C (y k : K)) 1 0
        j).coeff 1 := by
  set zA : Fin 11 → K[X] := fun k ↦ C (y k : K) with hzA
  have hmap : ∀ L : List (List (Fin 8) × FPoly), ∀ n d : Fin 8 → K[X],
      π (R := K) 1 (sparseForm (famD L c) n d) =
        sparseForm (famWD c L) (fun k ↦ π 1 (n k)) (fun k ↦ π 1 (d k)) := fun L n d ↦ by
    rw [JetCert.sparseForm_map]
    congr 1
    simp [famD, famWD, List.map_map, Function.comp_def]
  have hπ := crossG2_map (sparseForm (famD Llo c)) (sparseForm (famD Lup c)) zA 1 (π (R := K) 1)
    (hmap Llo) (hmap Lup) 0 j
  have hF := φ_fCross2 (fsparseT 1 (dFamT Llo)) (fsparseT 1 (dFamT Lup)) 1 (constZ y) oneZ c
    (sparseForm (famWD c Llo)) (sparseForm (famWD c Lup)) (φ_fsparseT_d c Llo)
    (φ_fsparseT_d c Lup) 0 j
  have hone : (fun k ↦ φ 1 c (oneZ k)) = fun k ↦ π (R := K) 1 ((1 : Fin 11 → K[X]) k) := by
    funext k; simp [oneZ, φ_tone]
  have hz : (fun k ↦ φ 1 c (constZ y k)) = fun k ↦ π (R := K) 1 (zA k) := by
    funext k
    by_cases hy : y k = 0
    · simp [constZ, hy, hzA, φ_tzero]
    · simp [constZ, hy, hzA, φ, FPoly.const, FPoly.eval, FMono.eval]
  rw [hone, hz] at hF
  have h1 : φ 1 c (fCross2 (fsparseT 1 (dFamT Llo)) (fsparseT 1 (dFamT Lup)) 1 (constZ y) oneZ 0
      j) = π (R := K) 1 (crossG2 (sparseForm (famD Llo c)) (sparseForm (famD Lup c)) zA 1 0 j) := by
    rw [hF, hπ]
  have hdvd := (π_eq_iff (N := 1)).mp h1
  rw [dJet2, ← TS.coeff_eval]
  have := (Polynomial.X_pow_dvd_iff.mp hdvd) 1 (by norm_num)
  rwa [Polynomial.coeff_sub, sub_eq_zero] at this

theorem famD_append (F G : List (List (Fin 8) × FPoly)) (c : ℕ → K) :
    famD (F ++ G) c = famD F c ++ famD G c := List.map_append ..

theorem famD_qFam_mixV2 {ks : List (List (Fin 8))} (hc : ∀ l ∈ ks, code l < 256)
    (θ cl cu : ℕ → K) : famD (qFam ks) (mixV2 θ cl cu) = famD (qFam ks) cl := by
  simp only [famD, qFam, List.map_map]
  refine List.map_congr_left fun l hl ↦ ?_
  simp only [comp_apply, eval_var, mixV2_lo (hc l hl)]

theorem famD_qFamU_mixV2 (ks : List (List (Fin 8))) (θ cl cu : ℕ → K) :
    famD (qFamU ks) (mixV2 θ cl cu) = famD (qFam ks) cu := by
  simp only [famD, qFam, qFamU, List.map_map]
  refine List.map_congr_left fun l _ ↦ ?_
  simp only [comp_apply, eval_var, mixV2_up]

/-- The table of `linFamF lin ++ qFam ks` at `c` is `dTab P Q`. -/
theorem table_dTab {P Q : MvPolynomial (Fin 8) K} {k : ℕ} (hk : 2 ≤ k) (hQ : PolyMA Q)
    (hQh : Q.IsHomogeneous k) {lin : Fin 8 → FPoly} {θ : ℕ → K}
    (hgrad : ∀ v, grad P 0 v = FPoly.eval (lin v) θ) {ks : List (List (Fin 8))} (hks : KsOk k ks)
    {c : ℕ → K} (hlin : ∀ v, FPoly.eval (lin v) c = FPoly.eval (lin v) θ)
    {F : List (List (Fin 8) × FPoly)} (hF : famD F c = famD (linFamF lin) c ++ famD (qFam ks) (coefOf Q)) :
    sparseForm (famD F c) = homogVF (dTab P Q) := by
  have htab : (fun S ↦ ∑ T ∈ S.powerset, sparseCoeff (famD F c) T) = dTab P Q := by
    funext S
    rw [sum_powerset_sparseCoeff, hF, List.map_append, List.sum_append, table_linF,
      table_q hk hQ hQh hks, dTab, eval_zero_vTab]
    have hs : (∑ v, boolVec S v * MvPolynomial.eval (fun _ ↦ (0 : K)) (MvPolynomial.pderiv v P)) =
        ∑ v ∈ S, FPoly.eval (lin v) c := by
      simp only [boolVec, ite_mul, one_mul, zero_mul]
      rw [sum_ite_mem, univ_inter]
      refine sum_congr rfl fun v _ ↦ ?_
      rw [hlin v, ← hgrad v]; rfl
    rw [hs]
  funext n d
  rw [← htab, homogVF_residual, CubicFamilies.homogC_sparseCoeff]

/-- **The pair bridge** (symbolic first jet, `δ`-form): `D^{(2)}_L(Q^{lo}, Q^{up}) = 0` forces
every pair `δ`-jet to vanish at `mixV2 θ (coefOf Q^{lo}) (coefOf Q^{up})`, if both gradients at
`0` are `lin` at `θ`. -/
theorem dJet2_eq_zero_of_DL2 {Plo Pup Qlo Qup : MvPolynomial (Fin 8) K} {k : ℕ} (hk : 2 ≤ k)
    (hQl : PolyMA Qlo) (hQu : PolyMA Qup) (hQlh : Qlo.IsHomogeneous k)
    (hQuh : Qup.IsHomogeneous k) {lin : Fin 8 → FPoly} {θ : ℕ → K}
    (hgl : ∀ v, grad Plo 0 v = FPoly.eval (lin v) θ)
    (hgu : ∀ v, grad Pup 0 v = FPoly.eval (lin v) θ) (hlin : ∀ v, ParVars (lin v) = true)
    {ks : List (List (Fin 8))} (hks : KsOk k ks) (hcode : ∀ l ∈ ks, code l < 256)
    (hDL : ∀ j m, DL2 Plo Pup Qlo Qup j m = 0) (y : Fin 11 → ℤ) (j : Fin 4) :
    FPoly.eval (dJet2 (linFamF lin ++ qFam ks) (linFamF lin ++ qFamU ks) y j)
      (mixV2 θ (coefOf Qlo) (coefOf Qup)) = 0 := by
  set c : ℕ → K := mixV2 θ (coefOf Qlo) (coefOf Qup)
  have hlin' : ∀ v, FPoly.eval (lin v) c = FPoly.eval (lin v) θ := fun v ↦
    eval_mixV2_of_par (hlin v) _ _ _
  rw [coeff_dJet2,
    table_dTab hk hQl hQlh hgl hks hlin' (by rw [famD_append, famD_qFam_mixV2 hcode]),
    table_dTab hk hQu hQuh hgu hks hlin' (by rw [famD_append, famD_qFamU_mixV2]),
    ← eval_crossPolyV2V]
  set G := crossPolyV2 (dTab Plo Qlo) (dTab Pup Qup) 0 j
  rw [MvPolynomial.eval_eq, finsetSum_coeff]
  refine sum_eq_zero fun m _ ↦ ?_
  simp only [← map_pow, ← map_prod]
  rw [coeff_mul_C]
  have := hDL j m
  simp only [DL2] at this
  rw [this, zero_mul]

/-! ## Vanishing generators -/

/-- The generators `G` vanish at `mixV2 θ (coefOf Q^{lo}) (coefOf Q^{up})` for every pair of
forms of degree `k` in the kernel of `D^{(2)}_L`, `L = lin(θ)` the common first jet. -/
def GensVanish2 (lin : Fin 8 → FPoly) (k : ℕ) (θ : ℕ → K) (G : List FPoly) : Prop :=
  ∀ Plo Pup Qlo Qup : MvPolynomial (Fin 8) K, (∀ v, grad Plo 0 v = FPoly.eval (lin v) θ) →
    (∀ v, grad Pup 0 v = FPoly.eval (lin v) θ) → Qlo.IsHomogeneous k → Qup.IsHomogeneous k →
    PolyMA Qlo → PolyMA Qup → (∀ j m, DL2 Plo Pup Qlo Qup j m = 0) →
      ∀ g ∈ G, FPoly.eval g (mixV2 θ (coefOf Qlo) (coefOf Qup)) = 0

theorem gensVanish2_dGens2 {k : ℕ} (hk : 2 ≤ k) {lin : Fin 8 → FPoly}
    (hlin : ∀ v, ParVars (lin v) = true) {ks : List (List (Fin 8))} (hks : KsOk k ks)
    (hcode : ∀ l ∈ ks, code l < 256) (points : List (Fin 11 → ℤ)) (θ : ℕ → K) :
    GensVanish2 lin k θ (dGens2 (linFamF lin ++ qFam ks) (linFamF lin ++ qFamU ks) points) := by
  intro Plo Pup Qlo Qup hgl hgu hQlh hQuh hQl hQu hDL g hg
  simp only [dGens2, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨y, -, j, -, rfl⟩ := hg
  exact dJet2_eq_zero_of_DL2 hk hQl hQu hQlh hQuh hgl hgu hlin hks hcode hDL y j

theorem GensVanish2.of_eq {lin : Fin 8 → FPoly} {k : ℕ} {θ : ℕ → K} {G G' : List FPoly}
    (h : GensVanish2 lin k θ G) (e : G = G') : GensVanish2 lin k θ G' := e ▸ h

theorem GensVanish2.append {lin : Fin 8 → FPoly} {k : ℕ} {θ : ℕ → K} {G G' : List FPoly}
    (h : GensVanish2 lin k θ G) (h' : GensVanish2 lin k θ G') :
    GensVanish2 lin k θ (G ++ G') := by
  intro Plo Pup Qlo Qup hgl hgu hQlh hQuh hQl hQu hDL g hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h Plo Pup Qlo Qup hgl hgu hQlh hQuh hQl hQu hDL g hm
  · exact h' Plo Pup Qlo Qup hgl hgu hQlh hQuh hQl hQu hDL g hm

/-! ### Substitution on child subspaces -/

/-- The side conditions of a substitution for pairs: it moves parameters only, to polynomials in
parameters. -/
def SubstOk2 (σ : List (ℕ × FPoly)) : Bool :=
  σ.all fun p ↦ decide (256 ≤ p.1) && decide (p.1 < 512) && ParVars p.2

theorem eval_substV_mixV2 {σ : List (ℕ × FPoly)} (hσ : SubstOk2 σ = true) {θ : ℕ → K}
    (hf : Fixes σ θ) (cl cu : ℕ → K) (n : ℕ) :
    FPoly.eval (substV σ n) (mixV2 θ cl cu) = mixV2 θ cl cu n := by
  simp only [SubstOk2, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hσ
  unfold substV
  cases h : σ.lookup n with
  | none => simp [FPoly.var, FPoly.eval, FMono.eval]
  | some v =>
    have hm := O2Thm5Family.mem_of_lookup_eq_some h
    obtain ⟨⟨h1, h2⟩, h3⟩ := hσ _ hm
    simp only [Option.getD_some]
    rw [eval_mixV2_of_par h3, hf _ hm]
    simp [mixV2, show ¬ n < 256 by simpa using h1, show n < 512 by simpa using h2]

theorem GensVanish2.subst {lin : Fin 8 → FPoly} {k : ℕ} {θ : ℕ → K} {G : List FPoly}
    (h : GensVanish2 lin k θ G) {σ : List (ℕ × FPoly)} (hσ : SubstOk2 σ = true)
    (hf : Fixes σ θ) : GensVanish2 lin k θ (G.map (fsubst σ)) := by
  intro Plo Pup Qlo Qup hgl hgu hQlh hQuh hQl hQu hDL g hm
  obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hm
  rw [eval_fsubst]
  have e : (fun n ↦ FPoly.eval (substV σ n) (mixV2 θ (coefOf Qlo) (coefOf Qup))) =
      mixV2 θ (coefOf Qlo) (coefOf Qup) := funext (eval_substV_mixV2 hσ hf _ _)
  rw [e]
  exact h Plo Pup Qlo Qup hgl hgu hQlh hQuh hQl hQu hDL g hg'

/-! ## Pair kernels from guarded chains -/

/-- The coefficient of a pivot variable: lower codes below `512`, upper codes `512 + code`. -/
noncomputable abbrev cf2 (Qlo Qup : MvPolynomial (Fin 8) K) (n : ℕ) : K :=
  if n < 512 then coefOf Qlo n else coefOf Qup (n - 512)

/-- **Zero kernel of `D^{(2)}_L` in degree `k` on pairs vanishing at the pivot variables.** -/
def PairKernelPiv (Plo Pup : MvPolynomial (Fin 8) K) (k : ℕ) (piv : List ℕ) : Prop :=
  ∀ Qlo Qup : MvPolynomial (Fin 8) K, Qlo.IsHomogeneous k → Qup.IsHomogeneous k → PolyMA Qlo →
    PolyMA Qup → (∀ j m, DL2 Plo Pup Qlo Qup j m = 0) → (∀ n ∈ piv, cf2 Qlo Qup n = 0) →
      Qlo = 0 ∧ Qup = 0

theorem pairKernelZero_of_pairKernelPiv {Plo Pup : MvPolynomial (Fin 8) K} {k : ℕ}
    (h : PairKernelPiv Plo Pup k []) : PairKernelZero Plo Pup k :=
  fun Qlo Qup hl hu hQl hQu hDL ↦ h Qlo Qup hl hu hQl hQu hDL (by simp)

/-- The check that every parameter of both rules is a pivot or a fact of the guarded chain. -/
def gAllFacts2 (ks : List (List (Fin 8))) (piv : List ℕ) (steps : List GStep) : Bool :=
  ks.all fun l ↦ (piv.contains (code l) || steps.any fun st ↦ st.g == FPoly.var (code l)) &&
    (piv.contains (512 + code l) || steps.any fun st ↦ st.g == FPoly.var (512 + code l))

/-- A multi-affine form of degree `k` whose support coefficients vanish is zero. -/
theorem eq_zero_of_coefOf {Q : MvPolynomial (Fin 8) K} {k : ℕ} (hQh : Q.IsHomogeneous k)
    (hQ : PolyMA Q) {ks : List (List (Fin 8))} (hks : KsOk k ks)
    (h : ∀ l ∈ ks, coefOf Q (code l) = 0) : Q = 0 := by
  have hzero : ∀ T : Finset (Fin 8), Q.coeff (Multiaffine.squarefreeExponent T) = 0 := by
    intro T
    by_cases hT : T.card = k
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ((hks.2.1 T).mpr hT)
      simpa only [coefOf, (hks.2.2 l hl).2.2] using h l hl
    · exact coeff_squarefree_eq_zero hQh hT
  rw [← Multiaffine.polynomial_recover Q hQ]
  have : Multiaffine.recover Q = 0 := funext hzero
  rw [this]
  simp [Multiaffine.polynomial]

variable [CharZero K]

/-- **`PairKernelPiv` from a guarded chain**: the generators vanish, the guards do not, and the
facts and pivots of the chain include every parameter of both rules. -/
theorem pairKernelPiv_of_cert {lin : Fin 8 → FPoly} {k : ℕ} {θ : ℕ → K} {G nz : List FPoly}
    {piv : List ℕ} {steps : List GStep} {ks : List (List (Fin 8))} (hG : GensVanish2 lin k θ G)
    (hks : KsOk k ks) (hcode : ∀ l ∈ ks, code l < 256) (hnzH : ∀ f ∈ nz, ParVars f = true)
    (hnz : ∀ f ∈ nz, FPoly.eval f θ ≠ 0) (hpiv : ∀ n ∈ piv, n < 256 ∨ 512 ≤ n)
    (hseg : segOk nz G (piv.map FPoly.var ++ steps.map GStep.g) piv.length steps = true)
    (hall : gAllFacts2 ks piv steps = true) :
    ∀ Plo Pup : MvPolynomial (Fin 8) K, (∀ v, grad Plo 0 v = FPoly.eval (lin v) θ) →
      (∀ v, grad Pup 0 v = FPoly.eval (lin v) θ) → PairKernelPiv Plo Pup k piv := by
  intro Plo Pup hgl hgu Qlo Qup hQlh hQuh hQl hQu hDL hpz
  set c : ℕ → K := mixV2 θ (coefOf Qlo) (coefOf Qup)
  have hg := hG Plo Pup Qlo Qup hgl hgu hQlh hQuh hQl hQu hDL
  have hnz' : ∀ f ∈ nz, FPoly.eval f c ≠ 0 := fun f hf ↦ by
    rw [eval_mixV2_of_par (hnzH f hf)]; exact hnz f hf
  have hpc : ∀ n ∈ piv, c n = 0 := by
    intro n hn
    have h0 := hpz n hn
    rcases hpiv n hn with h1 | h1
    · simpa [c, mixV2, h1, cf2, show n < 512 by omega] using h0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 512 + m := ⟨n - 512, by omega⟩
      simpa [c, mixV2_up, cf2] using h0
  have hp : ∀ f ∈ piv.map FPoly.var, FPoly.eval f c = 0 := by
    intro f hf
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hf
    rw [eval_var]; exact hpc n hn
  have hseg' : segOk nz G (piv.map FPoly.var ++ steps.map GStep.g) (piv.map FPoly.var).length
      steps = true := by rw [List.length_map]; exact hseg
  have hfacts := eval_of_segOk hnz' hg hp hseg'
  have hvar : ∀ n, (n ∈ piv ∨ ∃ st ∈ steps, st.g = FPoly.var n) → c n = 0 := by
    rintro n (hn | ⟨st, hst, hgst⟩)
    · exact hpc n hn
    · have := hfacts st hst
      rwa [hgst, eval_var] at this
  simp only [gAllFacts2, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
    beq_iff_eq, List.contains_iff_mem] at hall
  refine ⟨eq_zero_of_coefOf hQlh hQl hks fun l hl ↦ ?_, eq_zero_of_coefOf hQuh hQu hks fun l hl ↦ ?_⟩
  · have : mixV2 θ (coefOf Qlo) (coefOf Qup) (code l) = 0 := hvar _ (hall l hl).1
    rwa [mixV2_lo (hcode l hl)] at this
  · have : mixV2 θ (coefOf Qlo) (coefOf Qup) (512 + code l) = 0 := hvar _ (hall l hl).2
    rwa [mixV2_up] at this

/-- The result of a pair kernel certificate at the parameters `θ`: for every pair with first jets
`lin(θ)`, `D^{(2)}_L` has zero kernel in degree `k` on pairs vanishing at one of the pivot lists. -/
def KRes2 (lin : Fin 8 → FPoly) (k : ℕ) (pivs : List (List ℕ)) (θ : ℕ → K) : Prop :=
  ∀ Plo Pup : MvPolynomial (Fin 8) K, (∀ v, grad Plo 0 v = FPoly.eval (lin v) θ) →
    (∀ v, grad Pup 0 v = FPoly.eval (lin v) θ) → ∃ piv ∈ pivs, PairKernelPiv Plo Pup k piv

end

end IntegrableSystems.CubeType.O2Thm12PairParam
