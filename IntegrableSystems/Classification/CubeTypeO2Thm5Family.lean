module

public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelBridge

/-!
# Theorem 5: the family of a rule in the form (N), and stage certificates

Notes `docs/conjectures/o2-thm5-lean.md` §5 (items 1, 2).

* **`evalP_eq_famOf`** (the family lemma): a multi-affine `P` with `P(0) = 0` and integer
  gradient `cZ` at `0` is the member `sparseEquation (famK (famOf cZ tbl) (cfOf P))` of the
  family with the eight linear terms and one entry per support of size `≥ 2`, where `cfOf P n` is
  the coefficient of the support with code `n` and the entry of a support is the table value
  `tbl[code]` (if present) or the free parameter `var code`. The table values must evaluate to
  the coefficients (`htbl`); with `tbl = []` this is the plain family (§5 item 1).
* **`stage_facts`**: a point-jet chain certificate (`JetCert.chainOk`) on the order-`N`
  generators of `famOf cZ tbl`, extra generators and initial facts, all vanishing at `cfOf P`,
  gives facts vanishing at `cfOf P`. GA of `P` makes the generators vanish.
* **`factOf`**, **`eval_of_factOf_mem`**: facts of the form `var n − v` give table entries.

Scope: infrastructure; no case of Theorem 5 is proved here.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm5Family

open Function Finset JetCert TropicalCross O2Thm5Segre O2Thm5PointJet O2Thm5KernelBridge
open CubicFamilies (sparseForm sparseEquation)

/-! ## The supports of size `≥ 2` -/

def ks2 : List (List (Fin 8)) := [[0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [0, 6], [0, 7], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [1, 7], [2, 3], [2, 4], [2, 5], [2, 6], [2, 7], [3, 4], [3, 5], [3, 6], [3, 7], [4, 5], [4, 6], [4, 7], [5, 6], [5, 7], [6, 7]]

def ks3 : List (List (Fin 8)) := [[0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 2, 7], [0, 3, 4], [0, 3, 5], [0, 3, 6], [0, 3, 7], [0, 4, 5], [0, 4, 6], [0, 4, 7], [0, 5, 6], [0, 5, 7], [0, 6, 7], [1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 2, 6], [1, 2, 7], [1, 3, 4], [1, 3, 5], [1, 3, 6], [1, 3, 7], [1, 4, 5], [1, 4, 6], [1, 4, 7], [1, 5, 6], [1, 5, 7], [1, 6, 7], [2, 3, 4], [2, 3, 5], [2, 3, 6], [2, 3, 7], [2, 4, 5], [2, 4, 6], [2, 4, 7], [2, 5, 6], [2, 5, 7], [2, 6, 7], [3, 4, 5], [3, 4, 6], [3, 4, 7], [3, 5, 6], [3, 5, 7], [3, 6, 7], [4, 5, 6], [4, 5, 7], [4, 6, 7], [5, 6, 7]]

def ks4 : List (List (Fin 8)) := [[0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 2, 5], [0, 1, 2, 6], [0, 1, 2, 7], [0, 1, 3, 4], [0, 1, 3, 5], [0, 1, 3, 6], [0, 1, 3, 7], [0, 1, 4, 5], [0, 1, 4, 6], [0, 1, 4, 7], [0, 1, 5, 6], [0, 1, 5, 7], [0, 1, 6, 7], [0, 2, 3, 4], [0, 2, 3, 5], [0, 2, 3, 6], [0, 2, 3, 7], [0, 2, 4, 5], [0, 2, 4, 6], [0, 2, 4, 7], [0, 2, 5, 6], [0, 2, 5, 7], [0, 2, 6, 7], [0, 3, 4, 5], [0, 3, 4, 6], [0, 3, 4, 7], [0, 3, 5, 6], [0, 3, 5, 7], [0, 3, 6, 7], [0, 4, 5, 6], [0, 4, 5, 7], [0, 4, 6, 7], [0, 5, 6, 7], [1, 2, 3, 4], [1, 2, 3, 5], [1, 2, 3, 6], [1, 2, 3, 7], [1, 2, 4, 5], [1, 2, 4, 6], [1, 2, 4, 7], [1, 2, 5, 6], [1, 2, 5, 7], [1, 2, 6, 7], [1, 3, 4, 5], [1, 3, 4, 6], [1, 3, 4, 7], [1, 3, 5, 6], [1, 3, 5, 7], [1, 3, 6, 7], [1, 4, 5, 6], [1, 4, 5, 7], [1, 4, 6, 7], [1, 5, 6, 7], [2, 3, 4, 5], [2, 3, 4, 6], [2, 3, 4, 7], [2, 3, 5, 6], [2, 3, 5, 7], [2, 3, 6, 7], [2, 4, 5, 6], [2, 4, 5, 7], [2, 4, 6, 7], [2, 5, 6, 7], [3, 4, 5, 6], [3, 4, 5, 7], [3, 4, 6, 7], [3, 5, 6, 7], [4, 5, 6, 7]]

def ks5 : List (List (Fin 8)) := [[0, 1, 2, 3, 4], [0, 1, 2, 3, 5], [0, 1, 2, 3, 6], [0, 1, 2, 3, 7], [0, 1, 2, 4, 5], [0, 1, 2, 4, 6], [0, 1, 2, 4, 7], [0, 1, 2, 5, 6], [0, 1, 2, 5, 7], [0, 1, 2, 6, 7], [0, 1, 3, 4, 5], [0, 1, 3, 4, 6], [0, 1, 3, 4, 7], [0, 1, 3, 5, 6], [0, 1, 3, 5, 7], [0, 1, 3, 6, 7], [0, 1, 4, 5, 6], [0, 1, 4, 5, 7], [0, 1, 4, 6, 7], [0, 1, 5, 6, 7], [0, 2, 3, 4, 5], [0, 2, 3, 4, 6], [0, 2, 3, 4, 7], [0, 2, 3, 5, 6], [0, 2, 3, 5, 7], [0, 2, 3, 6, 7], [0, 2, 4, 5, 6], [0, 2, 4, 5, 7], [0, 2, 4, 6, 7], [0, 2, 5, 6, 7], [0, 3, 4, 5, 6], [0, 3, 4, 5, 7], [0, 3, 4, 6, 7], [0, 3, 5, 6, 7], [0, 4, 5, 6, 7], [1, 2, 3, 4, 5], [1, 2, 3, 4, 6], [1, 2, 3, 4, 7], [1, 2, 3, 5, 6], [1, 2, 3, 5, 7], [1, 2, 3, 6, 7], [1, 2, 4, 5, 6], [1, 2, 4, 5, 7], [1, 2, 4, 6, 7], [1, 2, 5, 6, 7], [1, 3, 4, 5, 6], [1, 3, 4, 5, 7], [1, 3, 4, 6, 7], [1, 3, 5, 6, 7], [1, 4, 5, 6, 7], [2, 3, 4, 5, 6], [2, 3, 4, 5, 7], [2, 3, 4, 6, 7], [2, 3, 5, 6, 7], [2, 4, 5, 6, 7], [3, 4, 5, 6, 7]]

def ks6 : List (List (Fin 8)) := [[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 6], [0, 1, 2, 3, 4, 7], [0, 1, 2, 3, 5, 6], [0, 1, 2, 3, 5, 7], [0, 1, 2, 3, 6, 7], [0, 1, 2, 4, 5, 6], [0, 1, 2, 4, 5, 7], [0, 1, 2, 4, 6, 7], [0, 1, 2, 5, 6, 7], [0, 1, 3, 4, 5, 6], [0, 1, 3, 4, 5, 7], [0, 1, 3, 4, 6, 7], [0, 1, 3, 5, 6, 7], [0, 1, 4, 5, 6, 7], [0, 2, 3, 4, 5, 6], [0, 2, 3, 4, 5, 7], [0, 2, 3, 4, 6, 7], [0, 2, 3, 5, 6, 7], [0, 2, 4, 5, 6, 7], [0, 3, 4, 5, 6, 7], [1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5, 7], [1, 2, 3, 4, 6, 7], [1, 2, 3, 5, 6, 7], [1, 2, 4, 5, 6, 7], [1, 3, 4, 5, 6, 7], [2, 3, 4, 5, 6, 7]]

def ks7 : List (List (Fin 8)) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 7], [0, 1, 2, 3, 4, 6, 7], [0, 1, 2, 3, 5, 6, 7], [0, 1, 2, 4, 5, 6, 7], [0, 1, 3, 4, 5, 6, 7], [0, 2, 3, 4, 5, 6, 7], [1, 2, 3, 4, 5, 6, 7]]

def ks8 : List (List (Fin 8)) := [[0, 1, 2, 3, 4, 5, 6, 7]]
/-- All supports of size `≥ 2`, by size, each size in lexicographic order. -/
def ksAll : List (List (Fin 8)) := ks2 ++ ks3 ++ ks4 ++ ks5 ++ ks6 ++ ks7 ++ ks8

theorem ksOk2 : KsOk 2 ks2 := by decide +kernel
theorem ksOk3 : KsOk 3 ks3 := by decide +kernel
theorem ksOk4 : KsOk 4 ks4 := by decide +kernel
theorem ksOk5 : KsOk 5 ks5 := by decide +kernel
theorem ksOk6 : KsOk 6 ks6 := by decide +kernel
theorem ksOk7 : KsOk 7 ks7 := by decide +kernel
theorem ksOk8 : KsOk 8 ks8 := by decide +kernel

/-! ## The family -/

/-- The entry of a support: the table value, or the free parameter. -/
def subst (tbl : List (ℕ × FPoly)) (l : List (Fin 8)) : FPoly :=
  (tbl.lookup (code l)).getD (FPoly.var (code l))

/-- The family with linear part `cZ` and the entries of `tbl` substituted. -/
def famOf (cZ : Fin 8 → ℤ) (tbl : List (ℕ × FPoly)) : List (List (Fin 8) × FPoly) :=
  linFam cZ ++ ksAll.map fun l ↦ (l, subst tbl l)

noncomputable section

variable {K : Type*} [Field K]

/-- The coefficient of the support with code `n`. -/
def cfOf (P : MvPolynomial (Fin 8) K) (n : ℕ) : K :=
  P.coeff (Multiaffine.squarefreeExponent (decodeSet n))

theorem squarefreeExponent_singleton (v : Fin 8) :
    Multiaffine.squarefreeExponent ({v} : Finset (Fin 8)) = Finsupp.single v 1 := by
  ext w
  rw [Multiaffine.squarefreeExponent_apply, Finsupp.single_apply]
  by_cases h : w = v
  · subst h; simp
  · simp [h, Ne.symm h]

theorem grad_zero_eq_coeff (P : MvPolynomial (Fin 8) K) (v : Fin 8) :
    grad P 0 v = P.coeff (Multiaffine.squarefreeExponent {v}) := by
  rw [grad, squarefreeExponent_singleton]
  have h := MvPolynomial.coeff_pderiv (i := v) P 0
  simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_one] at h
  rw [← h, show (fun _ : Fin 8 ↦ (0 : K)) = 0 from rfl, MvPolynomial.eval_zero]
  rfl

theorem eval_eq_sum_coeff {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (x : Fin 8 → K) :
    MvPolynomial.eval x P =
      ∑ T : Finset (Fin 8), P.coeff (Multiaffine.squarefreeExponent T) * ∏ v ∈ T, x v := by
  conv_lhs => rw [← Multiaffine.polynomial_recover P hP]
  rw [Multiaffine.eval_polynomial]
  rfl

theorem mem_of_lookup_eq_some {tbl : List (ℕ × FPoly)} {n : ℕ} {v : FPoly}
    (h : tbl.lookup n = some v) : (n, v) ∈ tbl := by
  induction tbl with
  | nil => simp [List.lookup] at h
  | cons p tbl ih =>
    obtain ⟨m, w⟩ := p
    by_cases hm : n = m
    · subst hm
      simp [List.lookup] at h
      simp [h]
    · have : (n == m) = false := by simpa using hm
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem eval_subst {tbl : List (ℕ × FPoly)} {c : ℕ → K}
    (htbl : ∀ p ∈ tbl, FPoly.eval p.2 c = c p.1) (l : List (Fin 8)) :
    FPoly.eval (subst tbl l) c = c (code l) := by
  rw [subst]
  cases h : tbl.lookup (code l) with
  | none => simp [FPoly.var, FPoly.eval, FMono.eval]
  | some v =>
    have hm : (code l, v) ∈ tbl := mem_of_lookup_eq_some h
    simpa using htbl _ hm

theorem sparseEquation_famK_append (A B : List (List (Fin 8) × FPoly)) (c : ℕ → K)
    (x : Fin 8 → K) :
    sparseEquation (famK (A ++ B) c) x = sparseEquation (famK A c) x + sparseEquation (famK B c) x := by
  simp [sparseEquation, famK, List.map_append, List.sum_append]

theorem sum_block {k : ℕ} {ks : List (List (Fin 8))} (hks : KsOk k ks) (tbl : List (ℕ × FPoly))
    {P : MvPolynomial (Fin 8) K} (htbl : ∀ p ∈ tbl, FPoly.eval p.2 (cfOf P) = cfOf P p.1)
    (x : Fin 8 → K) :
    sparseEquation (famK (ks.map fun l ↦ (l, subst tbl l)) (cfOf P)) x =
      ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = k),
        P.coeff (Multiaffine.squarefreeExponent T) * ∏ v ∈ T, x v := by
  simp only [sparseEquation, famK, List.map_map]
  refine (congrArg List.sum (List.map_congr_left ?_)).trans (sum_ks (A := K) hks
    (fun T ↦ P.coeff (Multiaffine.squarefreeExponent T) * ∏ v ∈ T, x v))
  intro l hl
  simp only [comp_apply, eval_subst htbl, cfOf, (hks.2.2 l hl).2.2]

theorem sum_lin (cZ : Fin 8 → ℤ) (c : ℕ → K) (x : Fin 8 → K) :
    sparseEquation (famK (linFam cZ) c) x = ∑ v, (cZ v : K) * x v := by
  simp only [sparseEquation, famK, linFam, List.map_map]
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  simp [FPoly.const, FPoly.eval, FMono.eval]

theorem famOf_eq (cZ : Fin 8 → ℤ) (tbl : List (ℕ × FPoly)) :
    famOf cZ tbl = linFam cZ ++ (ks2.map fun l ↦ (l, subst tbl l)) ++
      (ks3.map fun l ↦ (l, subst tbl l)) ++ (ks4.map fun l ↦ (l, subst tbl l)) ++
      (ks5.map fun l ↦ (l, subst tbl l)) ++ (ks6.map fun l ↦ (l, subst tbl l)) ++
      (ks7.map fun l ↦ (l, subst tbl l)) ++ (ks8.map fun l ↦ (l, subst tbl l)) := by
  simp [famOf, ksAll, List.map_append]

/-- **The family lemma**: a multi-affine `P` with `P(0) = 0` and gradient `cZ` at `0` is the
member of `famOf cZ tbl` at its coefficients, for every table whose values evaluate to the
coefficients. -/
theorem evalP_eq_famOf {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h0 : MvPolynomial.eval (fun _ ↦ (0 : K)) P = 0) {cZ : Fin 8 → ℤ}
    (hgrad : ∀ v, grad P 0 v = (cZ v : K)) {tbl : List (ℕ × FPoly)}
    (htbl : ∀ p ∈ tbl, FPoly.eval p.2 (cfOf P) = cfOf P p.1) :
    evalP P = sparseEquation (famK (famOf cZ tbl) (cfOf P)) := by
  funext x
  rw [famOf_eq]
  simp only [sparseEquation_famK_append, sum_lin, sum_block ksOk2 tbl htbl, sum_block ksOk3 tbl htbl,
    sum_block ksOk4 tbl htbl, sum_block ksOk5 tbl htbl, sum_block ksOk6 tbl htbl,
    sum_block ksOk7 tbl htbl, sum_block ksOk8 tbl htbl]
  rw [evalP, eval_eq_sum_coeff hP]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range 9)
    (fun T _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using T.card_le_univ)))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have e0 : ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = 0),
      P.coeff (Multiaffine.squarefreeExponent T) * ∏ v ∈ T, x v = 0 := by
    rw [Finset.sum_eq_single ∅]
    · have : P.coeff (Multiaffine.squarefreeExponent ∅) = 0 := by
        have h := eval_eq_sum_coeff hP (fun _ ↦ (0 : K))
        rw [h0] at h
        rw [Finset.sum_eq_single ∅ (fun T _ hT ↦ by
          obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hT
          rw [Finset.prod_eq_zero hv rfl, mul_zero]) (by simp)] at h
        simpa using h.symm
      rw [this, zero_mul]
    · intro T hT hne
      exact absurd (Finset.card_eq_zero.mp (Finset.mem_filter.mp hT).2) hne
    · simp
  have e1 : ∑ T ∈ univ.filter (fun T : Finset (Fin 8) ↦ T.card = 1),
      P.coeff (Multiaffine.squarefreeExponent T) * ∏ v ∈ T, x v = ∑ v, (cZ v : K) * x v := by
    rw [show univ.filter (fun T : Finset (Fin 8) ↦ T.card = 1) = univ.map
        ⟨fun v ↦ {v}, Finset.singleton_injective⟩ by
          ext T; simp only [mem_filter, mem_univ, true_and, mem_map, Embedding.coeFn_mk,
            Finset.card_eq_one]; exact ⟨fun ⟨a, h⟩ ↦ ⟨a, h.symm⟩, fun ⟨a, h⟩ ↦ ⟨a, h.symm⟩⟩]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [← grad_zero_eq_coeff, hgrad]
  rw [e0, e1]
  ring

/-- Families of the form `famOf` are admissible. -/
theorem admissible_famOf (cZ : Fin 8 → ℤ) (tbl : List (ℕ × FPoly)) :
    Admissible (famOf cZ tbl) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
    simp
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    have h : ∀ k ks, KsOk k ks → 2 ≤ k → l ∈ ks → l ≠ [] ∧ l.Nodup := fun k ks h hk hl ↦ by
      obtain ⟨hnd, hlen, -⟩ := h.2.2 l hl
      exact ⟨fun e ↦ by simp [e] at hlen; omega, hnd⟩
    simp only [ksAll, List.mem_append] at hl
    rcases hl with ((((((hl | hl) | hl) | hl) | hl) | hl) | hl)
    · exact h 2 _ ksOk2 le_rfl hl
    · exact h 3 _ ksOk3 (by norm_num) hl
    · exact h 4 _ ksOk4 (by norm_num) hl
    · exact h 5 _ ksOk5 (by norm_num) hl
    · exact h 6 _ ksOk6 (by norm_num) hl
    · exact h 7 _ ksOk7 (by norm_num) hl
    · exact h 8 _ ksOk8 (by norm_num) hl

/-! ## Stage certificates -/

/-- **GA forces the order-`N` generators to vanish.** -/
theorem orderGens_eval_eq_zero [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hG : GenericAgree (evalP P)) {L : List (List (Fin 8) × FPoly)} (hL : Admissible L)
    {c : ℕ → K} (hPL : evalP P = sparseEquation (famK L c)) (N : ℕ)
    (points : List (Fin 11 → ℤ)) : ∀ g ∈ orderGens N L points, FPoly.eval g c = 0 := by
  intro g hg
  simp only [orderGens, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨y, -, j, -, rfl⟩ := hg
  exact pointJet_eq_zero hP hG hL hPL N y j le_rfl

/-- **Stage facts**: an accepted chain on the order-`N` generators of `famOf cZ tbl` and extra
generators, from initial facts, all vanishing at `cfOf P`, gives facts vanishing at `cfOf P`. -/
theorem stage_facts [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (hG : GenericAgree (evalP P)) (h0 : MvPolynomial.eval (fun _ ↦ (0 : K)) P = 0)
    {cZ : Fin 8 → ℤ} (hgrad : ∀ v, grad P 0 v = (cZ v : K)) {tbl : List (ℕ × FPoly)}
    (htbl : ∀ p ∈ tbl, FPoly.eval p.2 (cfOf P) = cfOf P p.1) {N : ℕ}
    {points : List (Fin 11 → ℤ)} {gens extra facts0 : List FPoly} {steps : List Step}
    (hgens : orderGens N (famOf cZ tbl) points = gens)
    (hc : chainOk (gens ++ extra) facts0 steps = true)
    (hextra : ∀ g ∈ extra, FPoly.eval g (cfOf P) = 0)
    (hf0 : ∀ g ∈ facts0, FPoly.eval g (cfOf P) = 0) :
    ∀ g ∈ steps.map Step.g, FPoly.eval g (cfOf P) = 0 := by
  have hgs : ∀ g ∈ gens ++ extra, FPoly.eval g (cfOf P) = 0 := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · rw [← hgens] at hg
      exact orderGens_eval_eq_zero hP hG (admissible_famOf cZ tbl)
        (evalP_eq_famOf hP h0 hgrad htbl) N points g hg
    · exact hextra g hg
  intro g hg
  obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hg
  exact eval_of_chainOk hgs steps facts0 hc hf0 st hst

/-- The fact `var n − v`. -/
def factOf (n : ℕ) (v : FPoly) : FPoly := padd (FPoly.var n) (FPoly.neg v)

theorem eval_factOf {R : Type*} [CommRing R] (n : ℕ) (v : FPoly) (c : ℕ → R) :
    FPoly.eval (factOf n v) c = c n - FPoly.eval v c := by
  have hneg : ∀ p : FPoly, FPoly.eval (FPoly.neg p) c = -FPoly.eval p c := by
    intro p
    induction p with
    | nil => simp [FPoly.neg, FPoly.eval]
    | cons t p ih =>
      simp only [FPoly.neg, List.map_cons, FPoly.eval_cons] at ih ⊢
      rw [ih]; push_cast; ring
  rw [factOf, eval_padd, hneg]
  simp [FPoly.var, FPoly.eval, FMono.eval, sub_eq_add_neg]

/-- **Table entries from facts.** -/
theorem eval_of_factOf_mem {R : Type*} [CommRing R] {tbl : List (ℕ × FPoly)} {G : List FPoly}
    (hmem : ∀ p ∈ tbl, factOf p.1 p.2 ∈ G) {c : ℕ → R} (hG : ∀ g ∈ G, FPoly.eval g c = 0) :
    ∀ p ∈ tbl, FPoly.eval p.2 c = c p.1 := by
  intro p hp
  have := hG _ (hmem p hp)
  rw [eval_factOf] at this
  exact (sub_eq_zero.mp this).symm

end

end IntegrableSystems.CubeType.O2Thm5Family
