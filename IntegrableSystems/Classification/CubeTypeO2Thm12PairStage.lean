module

public import IntegrableSystems.Classification.CubeTypeO2Thm12PairParam
public import IntegrableSystems.Classification.CubeTypeO2Thm5Family

/-!
# Theorem 10: pair point jets of a consistent pair, and pair stage certificates (T12.7)

Notes `docs/conjectures/o2-thm12-lean.md`; certificates `docs/conjectures/o2-thm10-exact.md`
(variables: the coefficient of the support with code `n` is `n` in the lower rule and `256 + n` in
the upper rule; integer first jets, so no parameters).

* **`vTab_eq_table`**: for a rule `P` with `P(0) = 0` that is the member of an admissible family
  `L` at `c`, the dilation table `vTab P 0` is the table of the weighted family `famE L c`.
* **`pairJet_eq_zero_of_tower`**: a pair with a vanishing tower (`PairTower`), both rules vanishing
  at `0` and members of admissible families `Llo`, `Lup` at the same `c`, has all pair point jets
  zero at `c`. This is the pair analogue of `O2Thm5PointJet.pointJet_eq_zero`, stated on the
  tower itself (no autonomous rule is needed).
* `pairOrderGens`: the order-`N` pair point jets (three per point), the pair copy of `orderGens`.
* The pair families `famOf cZ tbl` (lower) and `famOfU cZ tbl` (upper, codes shifted by `256`), the
  pair coefficient valuation `cfOf2`, and **`pair_stage_facts`**: a `chainOk` certificate on the
  order-`N` pair generators of `(famOf cZ tbl, famOfU cZ tbl)` gives facts at `cfOf2 Plo Pup`.

Not claimed: any certificate.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12PairStage

open Function Finset Polynomial
open JetCert TropicalCross O2Thm5Segre O2Thm5Tower O2Thm5PointJet O2Thm5KernelBridge O2Thm5Family
open O2PairTable O2Thm12Pair O2PairTower O2Thm12PairParam
open CubicFamilies (sparseForm sparseEquation sparseCoeff)

/-- The order-`N` pair point jets of a list of points (`j = 1, 2, 3`). -/
def pairOrderGens (N : ℕ) (Llo Lup : List (List (Fin 8) × FPoly)) (points : List (Fin 11 → ℤ)) :
    List FPoly :=
  points.flatMap fun y ↦ [1, 2, 3].map fun j : Fin 4 ↦ (pairJet N Llo Lup y j).getD N []

theorem pairOrderGens_cons (N : ℕ) (Llo Lup : List (List (Fin 8) × FPoly)) (y z : Fin 11 → ℤ)
    (zs : List (Fin 11 → ℤ)) :
    pairOrderGens N Llo Lup (y :: z :: zs) =
      pairOrderGens N Llo Lup [y] ++ pairOrderGens N Llo Lup (z :: zs) := by
  simp [pairOrderGens]

/-- The entry of an upper support: the table value at `256 + code`, or the free parameter. -/
def substU (tbl : List (ℕ × FPoly)) (l : List (Fin 8)) : FPoly :=
  (tbl.lookup (256 + code l)).getD (FPoly.var (256 + code l))

/-- The upper family: linear part `cZ`, upper parameters `256 + code`. -/
def famOfU (cZ : Fin 8 → ℤ) (tbl : List (ℕ × FPoly)) : List (List (Fin 8) × FPoly) :=
  linFam cZ ++ ksAll.map fun l ↦ (l, substU tbl l)

theorem code_ksAll_lt : ∀ l ∈ ksAll, code l < 256 := by decide +kernel

noncomputable section

variable {K : Type*} [Field K]

/-! ## The dilation table of a family member -/

theorem prod_boolVec (S T : Finset (Fin 8)) :
    ∏ i ∈ T, boolVec S i = if T ⊆ S then (1 : K) else 0 := by
  split_ifs with h
  · exact prod_eq_one fun i hi ↦ by simp [boolVec, h hi]
  · obtain ⟨v, hvT, hvS⟩ := not_subset.mp h
    exact prod_eq_zero hvT (by simp [boolVec, hvS])

/-- **The dilation table of a family member.** -/
theorem vTab_eq_table [Infinite K] {P : MvPolynomial (Fin 8) K}
    (h0 : MvPolynomial.eval (fun _ ↦ (0 : K)) P = 0) {L : List (List (Fin 8) × FPoly)}
    (hL : Admissible L) {c : ℕ → K} (hPL : evalP P = sparseEquation (famK L c))
    (S : Finset (Fin 8)) :
    vTab P 0 S = ∑ T ∈ S.powerset, sparseCoeff (famE L c) T := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono fun ε hε ↦ ?_
  have hε' : ε ≠ 0 := fun e ↦ hε.2 e
  show _ = _
  rw [eval_vTab h0 S hε', sum_powerset_sparseCoeff, Polynomial.eval_listSum, List.map_map]
  have h1 : MvPolynomial.eval (fun v ↦ 0 + boolVec S v * ε) P =
      sparseEquation (famK L c) (fun v ↦ boolVec S v * ε) := by
    rw [← hPL]; simp [evalP]
  rw [h1, ← sparseEquation_famS hL c hε']
  simp only [sparseEquation, famS, famE, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  simp only [comp_apply, prod_boolVec]
  split_ifs <;> simp

/-- **A consistent pair has vanishing pair point jets**: if `PairTower Plo Pup`, both rules vanish
at `0` and are members of the admissible families `Llo`, `Lup` at `c`, every coefficient `ε^k`,
`k ≤ N`, of every pair point jet vanishes at `c`. -/
theorem pairJet_eq_zero_of_tower [Infinite K] {Plo Pup : MvPolynomial (Fin 8) K}
    (hT : PairTower Plo Pup) (h0l : MvPolynomial.eval (fun _ ↦ (0 : K)) Plo = 0)
    (h0u : MvPolynomial.eval (fun _ ↦ (0 : K)) Pup = 0) {Llo Lup : List (List (Fin 8) × FPoly)}
    (hLl : Admissible Llo) (hLu : Admissible Lup) {c : ℕ → K}
    (hlo : evalP Plo = sparseEquation (famK Llo c)) (hup : evalP Pup = sparseEquation (famK Lup c))
    (N : ℕ) (y : Fin 11 → ℤ) (j : Fin 4) {k : ℕ} (hk : k ≤ N) :
    FPoly.eval ((pairJet N Llo Lup y j).getD k []) c = 0 := by
  rw [coeff_pairJet Llo Lup c N y j hk]
  have hf : ∀ {P : MvPolynomial (Fin 8) K} {L : List (List (Fin 8) × FPoly)},
      MvPolynomial.eval (fun _ ↦ (0 : K)) P = 0 → Admissible L →
      evalP P = sparseEquation (famK L c) → sparseForm (famE L c) = homogVF (vTab P 0) := by
    intro P L h0 hL hPL
    funext n d
    rw [show vTab P 0 = fun S ↦ ∑ T ∈ S.powerset, sparseCoeff (famE L c) T from
      funext (vTab_eq_table h0 hL hPL), homogVF_residual, CubicFamilies.homogC_sparseCoeff]
  rw [hf h0l hLl hlo, hf h0u hLu hup, ← eval_crossPolyV2V, hT j, map_zero,
    Polynomial.coeff_zero]

theorem pairOrderGens_eval_eq_zero [Infinite K] {Plo Pup : MvPolynomial (Fin 8) K}
    (hT : PairTower Plo Pup) (h0l : MvPolynomial.eval (fun _ ↦ (0 : K)) Plo = 0)
    (h0u : MvPolynomial.eval (fun _ ↦ (0 : K)) Pup = 0) {Llo Lup : List (List (Fin 8) × FPoly)}
    (hLl : Admissible Llo) (hLu : Admissible Lup) {c : ℕ → K}
    (hlo : evalP Plo = sparseEquation (famK Llo c)) (hup : evalP Pup = sparseEquation (famK Lup c))
    (N : ℕ) (points : List (Fin 11 → ℤ)) :
    ∀ g ∈ pairOrderGens N Llo Lup points, FPoly.eval g c = 0 := by
  intro g hg
  simp only [pairOrderGens, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨y, -, j, -, rfl⟩ := hg
  exact pairJet_eq_zero_of_tower hT h0l h0u hLl hLu hlo hup N y j le_rfl

/-! ## The pair families -/

/-- The pair coefficient valuation: lower codes `< 256`, upper codes `256 + code`. -/
def cfOf2 (Plo Pup : MvPolynomial (Fin 8) K) (n : ℕ) : K :=
  if n < 256 then cfOf Plo n else cfOf Pup (n - 256)

theorem eval_substU {tbl : List (ℕ × FPoly)} {c : ℕ → K}
    (htbl : ∀ p ∈ tbl, FPoly.eval p.2 c = c p.1) (l : List (Fin 8)) :
    FPoly.eval (substU tbl l) c = c (256 + code l) := by
  rw [substU]
  cases h : tbl.lookup (256 + code l) with
  | none => simp [FPoly.var, FPoly.eval, FMono.eval]
  | some v =>
    have hm : (256 + code l, v) ∈ tbl := mem_of_lookup_eq_some h
    simpa using htbl _ hm

theorem famK_linFam (cZ : Fin 8 → ℤ) (c c' : ℕ → K) : famK (linFam cZ) c = famK (linFam cZ) c' := by
  simp [famK, linFam, FPoly.const, FPoly.eval, FMono.eval]

theorem famK_famOf_lo {Plo Pup : MvPolynomial (Fin 8) K} (cZ : Fin 8 → ℤ) {tbl : List (ℕ × FPoly)}
    (htbl : ∀ p ∈ tbl, FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1) :
    famK (famOf cZ tbl) (cfOf2 Plo Pup) = famK (famOf cZ []) (cfOf Plo) := by
  simp only [famOf, famK, List.map_append]
  rw [show (linFam cZ).map _ = famK (linFam cZ) (cfOf2 Plo Pup) from rfl,
    show (linFam cZ).map _ = famK (linFam cZ) (cfOf Plo) from rfl, famK_linFam cZ _ (cfOf Plo)]
  congr 1
  simp only [List.map_map]
  refine List.map_congr_left fun l hl ↦ ?_
  simp only [comp_apply, eval_subst htbl, eval_subst (c := cfOf Plo) (tbl := []) (by simp), cfOf2,
    code_ksAll_lt l hl, ite_true]

theorem famK_famOfU_up {Plo Pup : MvPolynomial (Fin 8) K} (cZ : Fin 8 → ℤ) {tbl : List (ℕ × FPoly)}
    (htbl : ∀ p ∈ tbl, FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1) :
    famK (famOfU cZ tbl) (cfOf2 Plo Pup) = famK (famOf cZ []) (cfOf Pup) := by
  simp only [famOf, famOfU, famK, List.map_append]
  rw [show (linFam cZ).map _ = famK (linFam cZ) (cfOf2 Plo Pup) from rfl,
    show (linFam cZ).map _ = famK (linFam cZ) (cfOf Pup) from rfl, famK_linFam cZ _ (cfOf Pup)]
  congr 1
  simp only [List.map_map]
  refine List.map_congr_left fun l _ ↦ ?_
  simp only [comp_apply, eval_substU htbl, eval_subst (c := cfOf Pup) (tbl := []) (by simp), cfOf2]
  simp

theorem admissible_famOfU (cZ : Fin 8 → ℤ) (tbl : List (ℕ × FPoly)) :
    Admissible (famOfU cZ tbl) := by
  intro p hp
  have h := admissible_famOf cZ tbl
  rcases List.mem_append.mp hp with hp | hp
  · exact h p (List.mem_append_left _ hp)
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    exact h (l, subst tbl l) (List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩))

/-- **Pair stage facts**: an accepted chain on the order-`N` pair point jets of
`(famOf cZ tbl, famOfU cZ tbl)` and extra generators, from initial facts, all vanishing at
`cfOf2 Plo Pup`, gives facts vanishing at `cfOf2 Plo Pup`. -/
theorem pair_stage_facts [Infinite K] [CharZero K] {Plo Pup : MvPolynomial (Fin 8) K}
    (hPl : PolyMA Plo) (hPu : PolyMA Pup) (hT : PairTower Plo Pup)
    (h0l : MvPolynomial.eval (fun _ ↦ (0 : K)) Plo = 0)
    (h0u : MvPolynomial.eval (fun _ ↦ (0 : K)) Pup = 0) {cZ : Fin 8 → ℤ}
    (hgl : ∀ v, grad Plo 0 v = (cZ v : K)) (hgu : ∀ v, grad Pup 0 v = (cZ v : K))
    {tbl : List (ℕ × FPoly)}
    (htbl : ∀ p ∈ tbl, FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1) {N : ℕ}
    {points : List (Fin 11 → ℤ)} {gens extra facts0 : List FPoly} {steps : List Step}
    (hgens : pairOrderGens N (famOf cZ tbl) (famOfU cZ tbl) points = gens)
    (hc : chainOk (gens ++ extra) facts0 steps = true)
    (hextra : ∀ g ∈ extra, FPoly.eval g (cfOf2 Plo Pup) = 0)
    (hf0 : ∀ g ∈ facts0, FPoly.eval g (cfOf2 Plo Pup) = 0) :
    ∀ g ∈ steps.map Step.g, FPoly.eval g (cfOf2 Plo Pup) = 0 := by
  have hlo : evalP Plo = sparseEquation (famK (famOf cZ tbl) (cfOf2 Plo Pup)) := by
    rw [famK_famOf_lo cZ htbl]; exact evalP_eq_famOf hPl h0l hgl (by simp)
  have hup : evalP Pup = sparseEquation (famK (famOfU cZ tbl) (cfOf2 Plo Pup)) := by
    rw [famK_famOfU_up cZ htbl]; exact evalP_eq_famOf hPu h0u hgu (by simp)
  have hgs : ∀ g ∈ gens ++ extra, FPoly.eval g (cfOf2 Plo Pup) = 0 := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · rw [← hgens] at hg
      exact pairOrderGens_eval_eq_zero hT h0l h0u (admissible_famOf cZ tbl)
        (admissible_famOfU cZ tbl) hlo hup N points g hg
    · exact hextra g hg
  intro g hg
  obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hg
  exact eval_of_chainOk hgs steps facts0 hc hf0 st hst

end

end IntegrableSystems.CubeType.O2Thm12PairStage
