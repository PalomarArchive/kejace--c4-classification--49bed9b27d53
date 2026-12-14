module

public import IntegrableSystems.Classification.CubeTypeCrossInitialArithmetic
public import IntegrableSystems.Classification.CubeTypeSparseSupport
public import IntegrableSystems.Classification.CubeTypeHomCubicInitial

/-!
# Formal-coefficient initial certificates for sparse cleared crosses

The coefficients of a sparse equation become formal variables. The lowest coefficient of
a cleared cross along a weight packet is then a closed, executable computation with
integer formal polynomials. Evaluation commutes with this computation, so a computed
single-monomial lowest coefficient excludes the coordinate stratum on which the
monomial's variables are nonzero.

Scope: certificate infrastructure; excludes only the stated coordinate strata; not C3,
does not discharge `SupportCover`, no O2 or BHCC result; weight packets are external
data, the Lean computation is the proof.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.TropicalCross

open Polynomial LowestCoefficient CubicFamilies

/-! ## Project-local Mathlib supplement — formal polynomials -/

/-- A formal monomial: (variable index, exponent) pairs, sorted by index. -/
abbrev FMono := List (ℕ × ℕ)

/-- A formal polynomial: a list of (integer coefficient, monomial) terms, not normalised. -/
abbrev FPoly := List (ℤ × FMono)

/-- Merge a head factor `(k, e)` (with tail product `rec`) into a sorted monomial. -/
def FMono.mulAux (k e : ℕ) (m : FMono) (rec : FMono → FMono) : FMono → FMono
  | [] => (k, e) :: m
  | (k', e') :: m' =>
    if k < k' then (k, e) :: rec ((k', e') :: m')
    else if k' < k then (k', e') :: FMono.mulAux k e m rec m'
    else (k, e + e') :: rec m'

/-- Product of sorted monomials: a merge adding exponents of equal indices. -/
def FMono.mul : FMono → FMono → FMono
  | [], m' => m'
  | (k, e) :: m, m' => FMono.mulAux k e m (FMono.mul m) m'

/-- Sum of formal polynomials: concatenation. -/
def FPoly.add (p q : FPoly) : FPoly := p ++ q

/-- Negation of a formal polynomial: negate every coefficient. -/
def FPoly.neg (p : FPoly) : FPoly := p.map fun t ↦ (-t.1, t.2)

/-- Product of formal polynomials: the list of pairwise products. -/
def FPoly.mul (p q : FPoly) : FPoly :=
  p.flatMap fun s ↦ q.map fun t ↦ (s.1 * t.1, FMono.mul s.2 t.2)

/-- The constant formal polynomial. -/
def FPoly.const (z : ℤ) : FPoly := [(z, [])]

/-- The formal variable with index `k`. -/
def FPoly.var (k : ℕ) : FPoly := [(1, [(k, 1)])]

variable {R : Type*} [CommRing R]

/-- Evaluation of a formal monomial at `c : ℕ → R`. -/
def FMono.eval (m : FMono) (c : ℕ → R) : R := (m.map fun t ↦ c t.1 ^ t.2).prod

/-- Evaluation of a formal polynomial at `c : ℕ → R`. -/
def FPoly.eval (p : FPoly) (c : ℕ → R) : R := (p.map fun t ↦ (t.1 : R) * FMono.eval t.2 c).sum

@[simp] theorem FMono.eval_nil (c : ℕ → R) : FMono.eval [] c = 1 := rfl

@[simp] theorem FMono.eval_cons (k e : ℕ) (m : FMono) (c : ℕ → R) :
    FMono.eval ((k, e) :: m) c = c k ^ e * FMono.eval m c := rfl

private theorem FMono.eval_mulAux (k e : ℕ) (m : FMono) (rec : FMono → FMono) (c : ℕ → R)
    (hrec : ∀ x, FMono.eval (rec x) c = FMono.eval m c * FMono.eval x c) (m' : FMono) :
    FMono.eval (FMono.mulAux k e m rec m') c =
      c k ^ e * FMono.eval m c * FMono.eval m' c := by
  induction m' with
  | nil => simp [FMono.mulAux]
  | cons t m' ih =>
    obtain ⟨k', e'⟩ := t
    unfold FMono.mulAux
    split_ifs with h1 h2
    · simp only [FMono.eval_cons, hrec]
      ring
    · simp only [FMono.eval_cons, ih]
      ring
    · have hk : k' = k := by omega
      subst hk
      simp only [FMono.eval_cons, hrec, pow_add]
      ring

/-- Evaluation is multiplicative on merged monomials. -/
theorem FMono.eval_mul (m m' : FMono) (c : ℕ → R) :
    FMono.eval (FMono.mul m m') c = FMono.eval m c * FMono.eval m' c := by
  induction m generalizing m' with
  | nil => simp [FMono.mul]
  | cons t m ih =>
    obtain ⟨k, e⟩ := t
    simp only [FMono.mul, FMono.eval_cons]
    rw [FMono.eval_mulAux k e m (FMono.mul m) c ih]

@[simp] theorem FPoly.eval_nil (c : ℕ → R) : FPoly.eval [] c = 0 := rfl

@[simp] theorem FPoly.eval_cons (t : ℤ × FMono) (p : FPoly) (c : ℕ → R) :
    FPoly.eval (t :: p) c = (t.1 : R) * FMono.eval t.2 c + FPoly.eval p c := rfl

/-- Evaluation is additive. -/
theorem FPoly.eval_add (p q : FPoly) (c : ℕ → R) :
    FPoly.eval (FPoly.add p q) c = FPoly.eval p c + FPoly.eval q c := by
  simp [FPoly.eval, FPoly.add]

/-- Evaluation commutes with negation. -/
theorem FPoly.eval_neg (p : FPoly) (c : ℕ → R) :
    FPoly.eval (FPoly.neg p) c = -FPoly.eval p c := by
  induction p with
  | nil => simp [FPoly.neg]
  | cons t p ih =>
    simp only [FPoly.neg, List.map_cons, FPoly.eval_cons, Int.cast_neg] at ih ⊢
    rw [ih]
    ring

/-- Evaluation is multiplicative. -/
theorem FPoly.eval_mul (p q : FPoly) (c : ℕ → R) :
    FPoly.eval (FPoly.mul p q) c = FPoly.eval p c * FPoly.eval q c := by
  induction p with
  | nil => simp [FPoly.mul]
  | cons s p ih =>
    have hq : FPoly.eval (q.map fun t ↦ (s.1 * t.1, FMono.mul s.2 t.2)) c =
        ((s.1 : R) * FMono.eval s.2 c) * FPoly.eval q c := by
      clear ih
      induction q with
      | nil => simp
      | cons t q ihq =>
        simp only [List.map_cons, FPoly.eval_cons, ihq, FMono.eval_mul, Int.cast_mul]
        ring
    have hm : FPoly.mul (s :: p) q =
        (q.map fun t ↦ (s.1 * t.1, FMono.mul s.2 t.2)) ++ FPoly.mul p q := by
      simp [FPoly.mul]
    rw [hm, ← FPoly.add, FPoly.eval_add, hq, ih, FPoly.eval_cons]
    ring

/-- Evaluation of a constant. -/
@[simp] theorem FPoly.eval_const (z : ℤ) (c : ℕ → R) : FPoly.eval (FPoly.const z) c = z := by
  simp [FPoly.const]

/-- Evaluation of a variable. -/
@[simp] theorem FPoly.eval_var (k : ℕ) (c : ℕ → R) : FPoly.eval (FPoly.var k) c = c k := by
  simp [FPoly.var]

/-- Insert one term, adding coefficients of an equal monomial and dropping zero sums. -/
def FPoly.insert (t : ℤ × FMono) : FPoly → FPoly
  | [] => if t.1 = 0 then [] else [t]
  | s :: q =>
    if s.2 = t.2 then (if s.1 + t.1 = 0 then q else (s.1 + t.1, s.2) :: q)
    else s :: FPoly.insert t q

/-- Normal form: terms with distinct monomials and nonzero coefficients. -/
def FPoly.norm : FPoly → FPoly
  | [] => []
  | t :: p => FPoly.insert t (FPoly.norm p)

theorem FPoly.eval_insert (t : ℤ × FMono) (q : FPoly) (c : ℕ → R) :
    FPoly.eval (FPoly.insert t q) c = (t.1 : R) * FMono.eval t.2 c + FPoly.eval q c := by
  induction q with
  | nil =>
    unfold FPoly.insert
    split_ifs with h
    · simp [h]
    · simp
  | cons s q ih =>
    unfold FPoly.insert
    split_ifs with h1 h2
    · have hs : (s.1 : R) = -t.1 := by
        rw [eq_neg_iff_add_eq_zero, ← Int.cast_add, h2, Int.cast_zero]
      simp only [FPoly.eval_cons, hs, h1]
      ring
    · simp only [FPoly.eval_cons, h1, Int.cast_add]
      ring
    · simp only [FPoly.eval_cons, ih]
      ring

/-- Normalisation preserves evaluation. -/
theorem FPoly.eval_norm (p : FPoly) (c : ℕ → R) :
    FPoly.eval (FPoly.norm p) c = FPoly.eval p c := by
  induction p with
  | nil => rfl
  | cons t p ih => simp only [FPoly.norm, FPoly.eval_insert, ih, FPoly.eval_cons]

/-! ## Formal initial arithmetic -/

/-- Formal addition of approximations; a tie adds and normalises the coefficients. -/
def fadd : Approximation FPoly → Approximation FPoly → Approximation FPoly
  | .zero, y => y
  | .term n a, .zero => .term n a
  | .term n a, .term m b =>
    if n < m then .term n a else if m < n then .term m b
    else .term n (FPoly.norm (FPoly.add a b))

/-- Formal negation of approximations. -/
def fneg : Approximation FPoly → Approximation FPoly
  | .zero => .zero
  | .term n a => .term n (FPoly.neg a)

/-- Formal multiplication of approximations; the product coefficient is normalised. -/
def fmul : Approximation FPoly → Approximation FPoly → Approximation FPoly
  | .zero, _ => .zero
  | .term _ _, .zero => .zero
  | .term n a, .term m b => .term (n + m) (FPoly.norm (FPoly.mul a b))

/-- Initial arithmetic of an integer expression with formal-polynomial coefficients. -/
def formalInitial {ι : Type*} (a : ι → Approximation FPoly) :
    InitialExpr ℤ ι → Approximation FPoly
  | .zero => .zero
  | .constant z => .term 0 (FPoly.const z)
  | .atom i => a i
  | .add p q => fadd (formalInitial a p) (formalInitial a q)
  | .neg p => fneg (formalInitial a p)
  | .mul p q => fmul (formalInitial a p) (formalInitial a q)

/-- Map the coefficient of an approximation, keeping its weight. -/
def approxMap {A B : Type*} (f : A → B) : Approximation A → Approximation B
  | .zero => .zero
  | .term w p => .term w (f p)

/-- Replace every constant of an expression by its image. -/
def InitialExpr.mapConst {A B ι : Type*} (f : A → B) : InitialExpr A ι → InitialExpr B ι
  | .zero => .zero
  | .constant a => .constant (f a)
  | .atom i => .atom i
  | .add p q => .add (InitialExpr.mapConst f p) (InitialExpr.mapConst f q)
  | .neg p => .neg (InitialExpr.mapConst f p)
  | .mul p q => .mul (InitialExpr.mapConst f p) (InitialExpr.mapConst f q)

/-- Formal initial arithmetic commutes with evaluation of the formal coefficients. -/
theorem formalInitial_map {ι : Type*} (c : ℕ → R) (a : ι → Approximation FPoly)
    (e : InitialExpr ℤ ι) :
    (InitialExpr.mapConst (Int.cast : ℤ → R) e).initial
        (fun i ↦ approxMap (fun p ↦ FPoly.eval p c) (a i)) =
      approxMap (fun p ↦ FPoly.eval p c) (formalInitial a e) := by
  induction e with
  | zero => rfl
  | constant z => simp [InitialExpr.mapConst, InitialExpr.initial, formalInitial, approxMap]
  | atom i => rfl
  | add p q hp hq =>
    simp only [InitialExpr.mapConst, InitialExpr.initial, formalInitial, hp, hq]
    cases formalInitial a p with
    | zero => cases formalInitial a q <;> rfl
    | term n x =>
      cases formalInitial a q with
      | zero => rfl
      | term m y =>
        simp only [approxMap, Approximation.add, fadd]
        split_ifs <;> simp [FPoly.eval_norm, FPoly.eval_add]
  | neg p hp =>
    simp only [InitialExpr.mapConst, InitialExpr.initial, formalInitial, hp]
    cases formalInitial a p with
    | zero => rfl
    | term n x => simp [approxMap, Approximation.neg, fneg, FPoly.eval_neg]
  | mul p q hp hq =>
    simp only [InitialExpr.mapConst, InitialExpr.initial, formalInitial, hp, hq]
    cases formalInitial a p with
    | zero => rfl
    | term n x =>
      cases formalInitial a q with
      | zero => rfl
      | term m y => simp [approxMap, Approximation.mul, fmul, FPoly.eval_norm, FPoly.eval_mul]

/-! ## The cleared cross with coefficient atoms -/

open SymmetricOctic (lowerVecVal)

/-- The sparse pair form with coefficient `k` replaced by the atom `inr k`. -/
def coeffFormExpr {n : ℕ} (supp : Fin n → Finset (Fin 8)) (L : List (Fin n))
    (N D : Fin 8 → InitialExpr R (Fin 11 ⊕ Fin n)) : InitialExpr R (Fin 11 ⊕ Fin n) :=
  InitialExpr.sum (L.map fun k ↦ InitialExpr.mul (InitialExpr.atom (Sum.inr k))
    (InitialExpr.prod (List.ofFn fun v ↦ if v ∈ supp k then N v else D v)))

/-- The cleared cross of the coefficient-atom form, cross variables as atoms `inl v`. -/
def coeffCrossExpr (R : Type*) [CommRing R] {n : ℕ} (supp : Fin n → Finset (Fin 8))
    (L : List (Fin n)) (i j : Fin 4) : InitialExpr R (Fin 11 ⊕ Fin n) :=
  crossExpr (coeffFormExpr supp L) (fun v ↦ InitialExpr.atom (Sum.inl v))
    (fun _ ↦ InitialExpr.constant 1) i j

/-- Polynomial reading of the coefficient-atom form at constant coefficient atoms. -/
theorem coeffFormExpr_polynomial {n : ℕ} (supp : Fin n → Finset (Fin 8)) (L : List (Fin n))
    (c : Fin n → R) (N D : Fin 8 → InitialExpr R (Fin 11 ⊕ Fin n))
    (y : Fin 11 ⊕ Fin n → R[X]) (hy : ∀ k, y (Sum.inr k) = C (c k)) :
    (coeffFormExpr supp L N D).polynomial y =
      sparseForm ((L.map fun k ↦ (supp k, c k)).map fun p ↦ (p.1, C p.2))
        (fun v ↦ (N v).polynomial y) (fun v ↦ (D v).polynomial y) := by
  simp only [coeffFormExpr, InitialExpr.polynomial_sum, List.map_map,
    Function.comp_def, InitialExpr.polynomial, InitialExpr.polynomial_prod,
    List.map_ofFn, List.prod_ofFn, sparseForm, hy]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  apply congrArg (fun z : R[X] ↦ C (c k) * z)
  apply Finset.prod_congr rfl
  intro v _
  split_ifs <;> rfl

/-- Polynomial reading of the coefficient-atom cross: the sparse cleared cross. -/
theorem coeffCrossExpr_polynomial {n : ℕ} (supp : Fin n → Finset (Fin 8)) (L : List (Fin n))
    (c : Fin n → R) (x : Fin 11 → R[X]) (i j : Fin 4) :
    (coeffCrossExpr R supp L i j).polynomial (Sum.elim x fun k ↦ C (c k)) =
      crossG (sparseForm ((L.map fun k ↦ (supp k, c k)).map fun p ↦ (p.1, C p.2)))
        x 1 i j := by
  have hp := crossExpr_polynomial (coeffFormExpr supp L)
      (sparseForm ((L.map fun k ↦ (supp k, c k)).map fun p ↦ (p.1, C p.2)))
      (Sum.elim x fun k ↦ C (c k))
      (fun N D ↦ coeffFormExpr_polynomial supp L c N D _ (fun k ↦ rfl))
      (fun v ↦ InitialExpr.atom (Sum.inl v)) (fun _ ↦ InitialExpr.constant 1) i j
  simp only [InitialExpr.polynomial, map_one, Sum.elim_inl] at hp
  have hone : (fun _ : Fin 11 ↦ (1 : R[X])) = (1 : Fin 11 → R[X]) := by
    funext k
    rfl
  have hx : (fun k : Fin 11 ↦ x k) = x := rfl
  rw [hone, hx] at hp
  exact hp

section MapConst

variable {A B ι : Type*}

private theorem mapConst_sum (f : A → B) (L : List (InitialExpr A ι)) :
    InitialExpr.mapConst f (InitialExpr.sum L) =
      InitialExpr.sum (L.map (InitialExpr.mapConst f)) := by
  induction L with
  | nil => rfl
  | cons e L ih => simp only [InitialExpr.sum, InitialExpr.mapConst, List.map_cons, ih]

private theorem mapConst_lowerVec (f : A → B) (n : Fin 11 → InitialExpr A ι)
    (c : InitialExpr A ι) (i : Fin 4) :
    (fun k ↦ InitialExpr.mapConst f (lowerVecVal n c i k)) =
      lowerVecVal (fun k ↦ InitialExpr.mapConst f (n k)) (InitialExpr.mapConst f c) i := by
  funext k
  fin_cases i <;> fin_cases k <;> rfl

variable [CommRing A] [CommRing B]

private theorem mapConst_prod (f : A → B) (hf : f 1 = 1)
    (L : List (InitialExpr A ι)) :
    InitialExpr.mapConst f (InitialExpr.prod L) =
      InitialExpr.prod (L.map (InitialExpr.mapConst f)) := by
  induction L with
  | nil => simp only [InitialExpr.prod, InitialExpr.mapConst, hf, List.map_nil]
  | cons e L ih => simp only [InitialExpr.prod, InitialExpr.mapConst, List.map_cons, ih]

private theorem mapConst_lowerExprB (f : A → B) (hf : f 1 = 1)
    (H : (Fin 8 → InitialExpr A ι) → (Fin 8 → InitialExpr A ι) → InitialExpr A ι)
    (H' : (Fin 8 → InitialExpr B ι) → (Fin 8 → InitialExpr B ι) → InitialExpr B ι)
    (hH : ∀ N D, InitialExpr.mapConst f (H N D) =
      H' (fun k ↦ InitialExpr.mapConst f (N k)) (fun k ↦ InitialExpr.mapConst f (D k)))
    (n e : Fin 11 → InitialExpr A ι) (i : Fin 4) :
    InitialExpr.mapConst f (lowerExprB H n e i) =
      lowerExprB H' (fun k ↦ InitialExpr.mapConst f (n k))
        (fun k ↦ InitialExpr.mapConst f (e k)) i := by
  simp only [lowerExprB, hH, mapConst_lowerVec, InitialExpr.mapConst, hf]

private theorem mapConst_lowerExprA (f : A → B) (hf : f 1 = 1)
    (H : (Fin 8 → InitialExpr A ι) → (Fin 8 → InitialExpr A ι) → InitialExpr A ι)
    (H' : (Fin 8 → InitialExpr B ι) → (Fin 8 → InitialExpr B ι) → InitialExpr B ι)
    (hH : ∀ N D, InitialExpr.mapConst f (H N D) =
      H' (fun k ↦ InitialExpr.mapConst f (N k)) (fun k ↦ InitialExpr.mapConst f (D k)))
    (n e : Fin 11 → InitialExpr A ι) (i : Fin 4) :
    InitialExpr.mapConst f (lowerExprA H n e i) =
      lowerExprA H' (fun k ↦ InitialExpr.mapConst f (n k))
        (fun k ↦ InitialExpr.mapConst f (e k)) i := by
  simp only [lowerExprA, hH, mapConst_lowerVec, InitialExpr.mapConst, hf]

private theorem mapConst_upperExprN (f : A → B) (hf : f 1 = 1)
    (H : (Fin 8 → InitialExpr A ι) → (Fin 8 → InitialExpr A ι) → InitialExpr A ι)
    (H' : (Fin 8 → InitialExpr B ι) → (Fin 8 → InitialExpr B ι) → InitialExpr B ι)
    (hH : ∀ N D, InitialExpr.mapConst f (H N D) =
      H' (fun k ↦ InitialExpr.mapConst f (N k)) (fun k ↦ InitialExpr.mapConst f (D k)))
    (n e : Fin 11 → InitialExpr A ι) (c : InitialExpr A ι) (i : Fin 4) :
    (fun k ↦ InitialExpr.mapConst f (upperExprN H n e c i k)) =
      upperExprN H' (fun k ↦ InitialExpr.mapConst f (n k))
        (fun k ↦ InitialExpr.mapConst f (e k)) (InitialExpr.mapConst f c) i := by
  funext k
  fin_cases i <;> fin_cases k <;>
    simp [upperExprN, InitialExpr.mapConst, mapConst_lowerExprB f hf H H' hH]

private theorem mapConst_upperExprD (f : A → B) (hf : f 1 = 1)
    (H : (Fin 8 → InitialExpr A ι) → (Fin 8 → InitialExpr A ι) → InitialExpr A ι)
    (H' : (Fin 8 → InitialExpr B ι) → (Fin 8 → InitialExpr B ι) → InitialExpr B ι)
    (hH : ∀ N D, InitialExpr.mapConst f (H N D) =
      H' (fun k ↦ InitialExpr.mapConst f (N k)) (fun k ↦ InitialExpr.mapConst f (D k)))
    (n e : Fin 11 → InitialExpr A ι) (c : InitialExpr A ι) (i : Fin 4) :
    (fun k ↦ InitialExpr.mapConst f (upperExprD H n e c i k)) =
      upperExprD H' (fun k ↦ InitialExpr.mapConst f (n k))
        (fun k ↦ InitialExpr.mapConst f (e k)) (InitialExpr.mapConst f c) i := by
  funext k
  fin_cases i <;> fin_cases k <;>
    simp [upperExprD, mapConst_lowerExprA f hf H H' hH]

private theorem mapConst_crossExpr (f : A → B) (hf : f 1 = 1)
    (H : (Fin 8 → InitialExpr A ι) → (Fin 8 → InitialExpr A ι) → InitialExpr A ι)
    (H' : (Fin 8 → InitialExpr B ι) → (Fin 8 → InitialExpr B ι) → InitialExpr B ι)
    (hH : ∀ N D, InitialExpr.mapConst f (H N D) =
      H' (fun k ↦ InitialExpr.mapConst f (N k)) (fun k ↦ InitialExpr.mapConst f (D k)))
    (n e : Fin 11 → InitialExpr A ι) (i j : Fin 4) :
    InitialExpr.mapConst f (crossExpr H n e i j) =
      crossExpr H' (fun k ↦ InitialExpr.mapConst f (n k))
        (fun k ↦ InitialExpr.mapConst f (e k)) i j := by
  simp only [crossExpr, upperExprA, upperExprB, InitialExpr.mapConst, hH,
    mapConst_upperExprN f hf H H' hH, mapConst_upperExprD f hf H H' hH, hf]

end MapConst

/-- Casting the constants of the integer coefficient-atom cross gives the cross over `R`. -/
theorem mapConst_coeffCrossExpr {n : ℕ} (supp : Fin n → Finset (Fin 8)) (L : List (Fin n))
    (i j : Fin 4) :
    InitialExpr.mapConst (Int.cast : ℤ → R) (coeffCrossExpr ℤ supp L i j) =
      coeffCrossExpr R supp L i j := by
  have hf : ((1 : ℤ) : R) = 1 := Int.cast_one
  have hH : ∀ N D, InitialExpr.mapConst (Int.cast : ℤ → R) (coeffFormExpr supp L N D) =
      coeffFormExpr supp L (fun k ↦ InitialExpr.mapConst Int.cast (N k))
        (fun k ↦ InitialExpr.mapConst Int.cast (D k)) := by
    intro N D
    simp only [coeffFormExpr, mapConst_sum, List.map_map, Function.comp_def,
      InitialExpr.mapConst, mapConst_prod _ hf, List.map_ofFn]
    congr 1
    apply List.map_congr_left
    intro k _
    congr 3
    funext v
    split_ifs <;> rfl
  simp only [coeffCrossExpr, mapConst_crossExpr _ hf _ _ hH, InitialExpr.mapConst, hf]

/-! ## The formal cross and its certificate -/

/-- The labels of a coefficient support, in their natural order. -/
def coeffList {n : ℕ} (S : Finset (Fin n)) : List (Fin n) :=
  (List.ofFn id).filter fun k ↦ k ∈ S

/-- Atom approximations: `X ^ ω v` for cross variables, the formal variable `k` for `c k`. -/
def atoms {n : ℕ} (ω : Fin 11 → ℕ) : Fin 11 ⊕ Fin n → Approximation FPoly :=
  Sum.elim (fun v ↦ .term (ω v) (FPoly.const 1)) (fun k ↦ .term 0 (FPoly.var k))

/-- The formal lowest term of the `(i, j)` cleared cross on support `S` along weights `ω`. -/
def formalCross {n : ℕ} (supp : Fin n → Finset (Fin 8)) (S : Finset (Fin n))
    (ω : Fin 11 → ℕ) (i j : Fin 4) : Approximation FPoly :=
  formalInitial (atoms ω) (coeffCrossExpr ℤ supp (coeffList S) i j)

/-- A single-monomial normalised lowest coefficient `(weight, coefficient, monomial)`. -/
def certificate {n : ℕ} (supp : Fin n → Finset (Fin 8)) (S : Finset (Fin n))
    (ω : Fin 11 → ℕ) (i j : Fin 4) : Option (ℕ × ℤ × FMono) :=
  match formalCross supp S ω i j with
  | .zero => none
  | .term W p =>
    match FPoly.norm p with
    | [(a, m)] => some (W, a, m)
    | _ => none

/-- Coefficients on `Fin n`, extended by zero to `ℕ`. -/
def extend {n : ℕ} (c : Fin n → R) (k : ℕ) : R := if h : k < n then c ⟨k, h⟩ else 0

@[simp] theorem extend_val {n : ℕ} (c : Fin n → R) (k : Fin n) : extend c k = c k := by
  simp [extend]

/-! ## The exclusion theorem -/

/-- Generic agreement annihilates the formal lowest coefficient evaluated at `c`. -/
theorem eval_eq_zero_of_genericAgree {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (supp : Fin n → Finset (Fin 8)) (S : Finset (Fin n)) (ω : Fin 11 → ℕ) (i j : Fin 4)
    (c : Fin n → K) (hz : ∀ k ∉ S, c k = 0)
    (hg : GenericAgree (fullIndexedEquation supp c)) {W : ℕ} {p : FPoly}
    (h : formalCross supp S ω i j = .term W p) : FPoly.eval p (extend c) = 0 := by
  rw [← restrictedIndexedEquation_eq supp c S hz] at hg
  have hr : GenericAgree (sparseEquation ((coeffList S).map fun k ↦ (supp k, c k))) := hg
  apply (coeffCrossExpr K supp (coeffList S) i j).coefficient_eq_zero
    (Sum.elim (fun v ↦ X ^ ω v) fun k ↦ C (c k))
    (fun x ↦ approxMap (fun q ↦ FPoly.eval q (extend c)) (atoms ω x))
  · intro x
    cases x with
    | inl v =>
      show Approximation.Sound (X ^ ω v) (.term (ω v) (FPoly.eval (FPoly.const 1) (extend c)))
      rw [FPoly.eval_const, Int.cast_one]
      exact Approximation.Sound.X_pow (ω v)
    | inr k =>
      show Approximation.Sound (C (c k)) (.term 0 (FPoly.eval (FPoly.var k) (extend c)))
      rw [FPoly.eval_var, extend_val]
      exact Approximation.Sound.constant (c k)
  · rw [← mapConst_coeffCrossExpr, formalInitial_map]
    unfold formalCross at h
    rw [h]
    rfl
  · rw [coeffCrossExpr_polynomial]
    exact sparse_polynomial_cross_zero_of_genericAgree hr _ i j

/-- A single-monomial certificate excludes generic agreement on its coordinate stratum. -/
theorem not_genericAgree_of_certificate {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (supp : Fin n → Finset (Fin 8)) (S : Finset (Fin n)) (ω : Fin 11 → ℕ) (i j : Fin 4)
    {W : ℕ} {a : ℤ} {m : FMono} (hcert : certificate supp S ω i j = some (W, a, m))
    (c : Fin n → K) (hz : ∀ k ∉ S, c k = 0) (ha : (a : K) ≠ 0)
    (hm : ∀ t ∈ m, extend c t.1 ≠ 0) :
    ¬ GenericAgree (fullIndexedEquation supp c) := by
  intro hg
  unfold certificate at hcert
  split at hcert
  · exact absurd hcert (by simp)
  · rename_i W' p hp
    split at hcert
    · rename_i a' m' hnorm
      simp only [Option.some.injEq, Prod.mk.injEq] at hcert
      obtain ⟨-, rfl, rfl⟩ := hcert
      have h0 := eval_eq_zero_of_genericAgree supp S ω i j c hz hg hp
      rw [← FPoly.eval_norm, hnorm] at h0
      simp only [FPoly.eval_cons, FPoly.eval_nil, add_zero] at h0
      refine mul_ne_zero ha ?_ h0
      unfold FMono.eval
      apply List.prod_ne_zero
      intro hzm
      obtain ⟨t, ht, h0t⟩ := List.mem_map.mp hzm
      exact pow_ne_zero _ (hm t ht) h0t
    · exact absurd hcert (by simp)

/-! ## Regressions -/

/-- The six-term identity `HomCubicSixTerm.initial`, recomputed: `-c₁₀⁵ c₁₅ c₂₁²` at weight 20. -/
theorem certificate_sixTerm :
    certificate HomCubicInitial.support {10, 15, 18, 21, 41, 54}
      ![0, 1, 2, 1, 2, 3, 2, 3, 3, 4, 3] 0 3 = some (20, -1, [(10, 5), (15, 1), (21, 2)]) := by
  decide +kernel

/-- The identity `HomCubicSixTerm.initialA0`, recomputed: `c₁₅ c₂₁⁴ c₅₄³` at weight 30. -/
theorem certificate_sixTermA0 :
    certificate HomCubicInitial.support {15, 18, 21, 41, 54}
      ![0, 1, 2, 1, 2, 3, 2, 3, 3, 4, 3] 0 3 = some (30, 1, [(15, 1), (21, 4), (54, 3)]) := by
  decide +kernel

/-- The identity `HomCubicSixTerm.initialM2`, recomputed: `-c₁₅⁴ c₂₉³ c₄₄` at weight 47. -/
theorem certificate_sixTermM2 :
    certificate HomCubicInitial.support {15, 18, 29, 41, 44, 52}
      ![0, 1, 2, 3, 4, 3, 4, 5, 5, 6, 7] 0 3 = some (47, -1, [(15, 4), (29, 3), (44, 1)]) := by
  decide +kernel

/-- The 45-element residual support: all cubic indices except eleven. -/
def s45 : Finset (Fin 56) := Finset.univ \ {2, 7, 9, 13, 15, 16, 18, 30, 32, 45, 55}

/-- On `s45`, faces `(2, 3)`: lowest coefficient `-c₀⁴ c₅² c₁₇ c₅₂` at weight 21. -/
theorem certificate_s45_a :
    certificate HomCubicInitial.support s45 ![0, 1, 2, 3, 4, 3, 4, 5, 5, 6, 7] 2 3 =
      some (21, -1, [(0, 4), (5, 2), (17, 1), (52, 1)]) := by
  decide +kernel

/-- On `s45`, faces `(0, 1)`: a tie cancelling to `-c₀³ c₃ c₅³ c₅₃` at weight 17. -/
theorem certificate_s45_b :
    certificate HomCubicInitial.support s45 ![0, 1, 2, 4, 8, 3, 5, 9, 6, 10, 12] 0 1 =
      some (17, -1, [(0, 3), (3, 1), (5, 3), (53, 1)]) := by
  decide +kernel

/-- Nonzero `c₀, c₅, c₁₇, c₅₂` contradict generic agreement on the support `s45`. -/
theorem not_genericAgree_s45_a {K : Type*} [Field K] [Infinite K] (c : Fin 56 → K)
    (hz : ∀ k ∉ s45, c k = 0) (h0 : c 0 ≠ 0) (h5 : c 5 ≠ 0) (h17 : c 17 ≠ 0)
    (h52 : c 52 ≠ 0) :
    ¬ GenericAgree (fullIndexedEquation HomCubicInitial.support c) := by
  refine not_genericAgree_of_certificate _ _ _ _ _ certificate_s45_a c hz (by simp) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact h0
  · exact h5
  · exact h17
  · exact h52

/-- Nonzero `c₀, c₃, c₅, c₅₃` contradict generic agreement on the support `s45`. -/
theorem not_genericAgree_s45_b {K : Type*} [Field K] [Infinite K] (c : Fin 56 → K)
    (hz : ∀ k ∉ s45, c k = 0) (h0 : c 0 ≠ 0) (h3 : c 3 ≠ 0) (h5 : c 5 ≠ 0)
    (h53 : c 53 ≠ 0) :
    ¬ GenericAgree (fullIndexedEquation HomCubicInitial.support c) := by
  refine not_genericAgree_of_certificate _ _ _ _ _ certificate_s45_b c hz (by simp) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact h0
  · exact h3
  · exact h5
  · exact h53

end IntegrableSystems.CubeType.TropicalCross
