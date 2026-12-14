module

public import IntegrableSystems.Classification.CubeTypeHomogeneousProbes
public import IntegrableSystems.Classification.CubeTypeTropicalCross

/-!
# Jet certificates: kernel-checked exclusions from truncated cross polynomials

The jet tower of `docs/literature-search/o2-novel-approach-2026-11-25.md` (§T1, Route 1) expands
the cross polynomials of a cube rule around a regular datum, order by order. This file turns such
computations into kernel-checked exclusions for a whole parametrised family at once.

*Family.* A family is a list `L` of pairs `(S, a)` of a support `S ⊆ {0, …, 7}` (a list of slots)
and a formal coefficient `a` (an integer polynomial `FPoly` in parameters `c 0, c 1, …`); the
member at `c : ℕ → K` is `sparseEquation (famK L c)`, the multiaffine rule `∑ a(c) ∏_{v ∈ S} X_v`.

*Line jets.* For an integer direction `y ∈ ℤ¹¹`, put the eleven initial values on the line
`z_k = 1 + y_k t`. The cross `C₀ⱼ = crossG (sparseForm (famK L c)) z 1 0 j` of `CubeTypeGauge` is
then a polynomial in `t`; `lineJet N L y j` computes its coefficients of `t⁰, …, t^N`, as formal
polynomials in the parameters, by truncated series arithmetic (`tadd`, `tmul`). Generic agreement
of the member at `c` makes every such coefficient vanish at `c` (`lineJet_eq_zero`): the cross
polynomials vanish identically (`genericAgree_iff`), so their restriction to the line is the zero
polynomial, and the truncation is the image in `K[t] ⧸ (t^{N+1})` (`π_lineJet`).

*Certificates.* `certOk gens cofs guard a k` checks the identity `∑ hᵢ gᵢ = a · guard^k` with an
integer `a ≠ 0`, by sparse merge arithmetic in normal form (`padd`, `pmul`), so the check is a
closed Boolean computation for `decide +kernel`. If every `gᵢ` vanishes at `c` and the guard does
not, the identity is impossible in characteristic `0` (`false_of_certOk`). The generators are
typically the line jets (`jetGens`, `jetGens_eval_eq_zero`) together with normalisation equations.

The arithmetic reuses the formal monomials and polynomials `FMono`, `FPoly` of
`CubeTypeTropicalCross` (`FMono.mul`, `FPoly.eval`); the merge addition `padd` keeps terms sorted
by the lexicographic order `mlt`, so that a vanishing identity normalises to the empty list.
Soundness never depends on the order: every operation preserves evaluation exactly.

Scope: infrastructure. No exclusion is proved here; the instances (e.g.
`CubeTypeJetTrilinear07`) supply the family, the lines and the cofactors. Nothing here is a
statement about O2 or BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.JetCert

open TropicalCross Polynomial
open SymmetricOctic (lowerVecVal)
open CubicFamilies (sparseForm sparseEquation)

/-! ## Sorted sparse arithmetic -/

/-- Lexicographic order on sorted sparse monomials (a smaller index is more significant):
`mlt m n` says that `m` comes first. Only efficiency, never soundness, depends on it. -/
def mlt : FMono → FMono → Bool
  | [], _ => false
  | _ :: _, [] => true
  | (k, e) :: m, (k', e') :: m' =>
    if Nat.blt k k' then true else if Nat.blt k' k then false
    else if Nat.blt e' e then true else if Nat.blt e e' then false else mlt m m'

/-- Boolean equality of monomials (structural, for fast kernel evaluation). -/
def mbeq : FMono → FMono → Bool
  | [], [] => true
  | (k, e) :: m, (k', e') :: m' => Nat.beq k k' && Nat.beq e e' && mbeq m m'
  | _, _ => false

theorem eq_of_mbeq : ∀ {m n : FMono}, mbeq m n = true → m = n
  | [], [], _ => rfl
  | (k, e) :: m, (k', e') :: m', h => by
    simp only [mbeq, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1.1, Nat.eq_of_beq_eq_true h.1.2, eq_of_mbeq h.2]
  | [], _ :: _, h => by simp [mbeq] at h
  | _ :: _, [], h => by simp [mbeq] at h

/-- Is an integer zero (structural). -/
def izero : ℤ → Bool
  | .ofNat 0 => true
  | _ => false

theorem eq_zero_of_izero : ∀ {a : ℤ}, izero a = true → a = 0
  | .ofNat 0, _ => rfl
  | .ofNat (_ + 1), h => Bool.noConfusion h
  | .negSucc _, h => Bool.noConfusion h

/-- Merge a head term `t` (with tail `p` and tail merge `rec`) into a sorted polynomial. -/
def paddAux (t : ℤ × FMono) (p : FPoly) (rec : FPoly → FPoly) : FPoly → FPoly
  | [] => t :: p
  | s :: q =>
    if mbeq t.2 s.2 then (if izero (t.1 + s.1) then rec q else (t.1 + s.1, t.2) :: rec q)
    else if mlt t.2 s.2 then t :: rec (s :: q)
    else s :: paddAux t p rec q

/-- Sum of sorted formal polynomials: a merge adding the coefficients of equal monomials and
dropping zero sums. -/
def padd : FPoly → FPoly → FPoly
  | [], q => q
  | t :: p, q => paddAux t p (padd p) q

/-- A term times a polynomial. -/
def pscale (t : ℤ × FMono) (q : FPoly) : FPoly :=
  q.map fun s ↦ (t.1 * s.1, FMono.mul t.2 s.2)

/-- One round of pairwise merges. -/
def mergePairs : List FPoly → List FPoly
  | [] => []
  | [p] => [p]
  | p :: q :: rest => padd p q :: mergePairs rest

/-- Sum of a list of sorted polynomials by rounds of pairwise merges (balanced; `fuel` bounds the
number of rounds, after which the rest is merged sequentially). -/
def psum : ℕ → List FPoly → FPoly
  | _, [] => []
  | _, [p] => p
  | 0, p :: q :: l => (p :: q :: l).foldr padd []
  | fuel + 1, p :: q :: l => psum fuel (mergePairs (p :: q :: l))

/-- Product of sorted formal polynomials: scaled copies of `q`, merged in a balanced way. -/
def pmul (p q : FPoly) : FPoly :=
  psum 64 (p.map fun t ↦ pscale t q)

/-- Powers. -/
def ppow (p : FPoly) : ℕ → FPoly
  | 0 => [(1, [])]
  | n + 1 => pmul p (ppow p n)

section Eval

variable {R : Type*} [CommRing R]

theorem eval_paddAux (t : ℤ × FMono) (p : FPoly) (rec : FPoly → FPoly) (c : ℕ → R)
    (hrec : ∀ x, FPoly.eval (rec x) c = FPoly.eval p c + FPoly.eval x c) (q : FPoly) :
    FPoly.eval (paddAux t p rec q) c = FPoly.eval (t :: p) c + FPoly.eval q c := by
  induction q with
  | nil => simp [paddAux]
  | cons s q ih =>
    unfold paddAux
    split_ifs with h1' h2' h3
    · have h1 := eq_of_mbeq h1'
      have h2 := eq_zero_of_izero h2'
      have h2' : (t.1 : R) + s.1 = 0 := by
        have := congrArg (Int.cast : ℤ → R) h2
        push_cast at this
        exact this
      simp only [hrec, FPoly.eval_cons, h1]
      linear_combination -(FMono.eval s.2 c) * h2'
    · simp only [FPoly.eval_cons, hrec, eq_of_mbeq h1', Int.cast_add]
      ring
    · simp only [FPoly.eval_cons, hrec]
      ring
    · simp only [FPoly.eval_cons, ih]
      ring

theorem eval_padd (p q : FPoly) (c : ℕ → R) :
    FPoly.eval (padd p q) c = FPoly.eval p c + FPoly.eval q c := by
  induction p generalizing q with
  | nil => simp [padd]
  | cons t p ih => exact eval_paddAux t p (padd p) c ih q

theorem eval_pscale (t : ℤ × FMono) (q : FPoly) (c : ℕ → R) :
    FPoly.eval (pscale t q) c = (t.1 : R) * FMono.eval t.2 c * FPoly.eval q c := by
  induction q with
  | nil => simp [pscale]
  | cons s q ih =>
    simp only [pscale, List.map_cons, FPoly.eval_cons, FMono.eval_mul, Int.cast_mul] at ih ⊢
    rw [ih]
    ring

theorem eval_mergePairs (l : List FPoly) (c : ℕ → R) :
    ((mergePairs l).map fun p ↦ FPoly.eval p c).sum = (l.map fun p ↦ FPoly.eval p c).sum := by
  induction l using mergePairs.induct with
  | case1 => rfl
  | case2 p => rfl
  | case3 p q rest ih =>
    simp only [mergePairs, List.map_cons, List.sum_cons, eval_padd, ih]
    ring

theorem eval_foldr_padd (l : List FPoly) (c : ℕ → R) :
    FPoly.eval (l.foldr padd []) c = (l.map fun p ↦ FPoly.eval p c).sum := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [eval_padd, ih]

theorem eval_psum (fuel : ℕ) (l : List FPoly) (c : ℕ → R) :
    FPoly.eval (psum fuel l) c = (l.map fun p ↦ FPoly.eval p c).sum := by
  induction fuel generalizing l with
  | zero =>
    match l with
    | [] => rfl
    | [p] => simp [psum]
    | p :: q :: l => rw [psum, eval_foldr_padd]
  | succ fuel ih =>
    match l with
    | [] => rfl
    | [p] => simp [psum]
    | p :: q :: l => rw [psum, ih, eval_mergePairs]

theorem eval_pmul (p q : FPoly) (c : ℕ → R) :
    FPoly.eval (pmul p q) c = FPoly.eval p c * FPoly.eval q c := by
  rw [pmul, eval_psum, List.map_map]
  induction p with
  | nil => simp
  | cons t p ih =>
    simp only [List.map_cons, Function.comp_apply, List.sum_cons, eval_pscale, ih,
      FPoly.eval_cons]
    ring

theorem eval_ppow (p : FPoly) (c : ℕ → R) (n : ℕ) :
    FPoly.eval (ppow p n) c = FPoly.eval p c ^ n := by
  induction n with
  | zero => simp [ppow]
  | succ n ih => rw [ppow, eval_pmul, ih, pow_succ, mul_comm]

end Eval

/-- Boolean equality of polynomials (structural). -/
def pbeq : FPoly → FPoly → Bool
  | [], [] => true
  | (a, m) :: p, (b, n) :: q => izero (a - b) && mbeq m n && pbeq p q
  | _, _ => false

theorem eq_of_pbeq : ∀ {p q : FPoly}, pbeq p q = true → p = q
  | [], [], _ => rfl
  | (a, m) :: p, (b, n) :: q, h => by
    simp only [pbeq, Bool.and_eq_true] at h
    rw [sub_eq_zero.mp (eq_zero_of_izero h.1.1), eq_of_mbeq h.1.2, eq_of_pbeq h.2]
  | [], _ :: _, h => by simp [pbeq] at h
  | _ :: _, [], h => by simp [pbeq] at h

/-- Boolean equality of lists of polynomials. -/
def lbeq : List FPoly → List FPoly → Bool
  | [], [] => true
  | p :: l, q :: l' => pbeq p q && lbeq l l'
  | _, _ => false

theorem eq_of_lbeq : ∀ {l l' : List FPoly}, lbeq l l' = true → l = l'
  | [], [], _ => rfl
  | p :: l, q :: l', h => by
    simp only [lbeq, Bool.and_eq_true] at h
    rw [eq_of_pbeq h.1, eq_of_lbeq h.2]
  | [], _ :: _, h => by simp [lbeq] at h
  | _ :: _, [], h => by simp [lbeq] at h

/-- Boolean equality of lists of series. -/
def llbeq : List (List FPoly) → List (List FPoly) → Bool
  | [], [] => true
  | p :: l, q :: l' => lbeq p q && llbeq l l'
  | _, _ => false

theorem eq_of_llbeq : ∀ {l l' : List (List FPoly)}, llbeq l l' = true → l = l'
  | [], [], _ => rfl
  | p :: l, q :: l', h => by
    simp only [llbeq, Bool.and_eq_true] at h
    rw [eq_of_lbeq h.1, eq_of_llbeq h.2]
  | [], _ :: _, h => by simp [llbeq] at h
  | _ :: _, [], h => by simp [llbeq] at h

/-! ## Truncated series -/

/-- A truncated power series in `t`: the list of its coefficients `t⁰, t¹, …`. -/
abbrev TS := List FPoly

/-- Sum of series. -/
def tadd : TS → TS → TS
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => padd x y :: tadd a b

/-- Negation of a series. -/
def tneg (a : TS) : TS := a.map FPoly.neg

/-- Product of series, truncated after `t^N`. -/
def tmul : ℕ → TS → TS → TS
  | _, [], _ => []
  | 0, x :: _, b => (b.take 1).map (pmul x)
  | N + 1, x :: a, b => tadd ((b.take (N + 2)).map (pmul x)) ([] :: tmul N a b)

/-- The zero series. -/
def tzero : TS := []

/-- The unit series. -/
def tone : TS := [FPoly.const 1]

section Series

variable {R : Type*} [CommRing R]

/-- The polynomial in `t` of a coefficient list, at the parameters `c`. -/
noncomputable def TS.eval (c : ℕ → R) : TS → R[X]
  | [] => 0
  | x :: s => C (FPoly.eval x c) + X * TS.eval c s

@[simp] theorem TS.eval_nil (c : ℕ → R) : TS.eval c [] = 0 := rfl

@[simp] theorem TS.eval_cons (c : ℕ → R) (x : FPoly) (s : TS) :
    TS.eval c (x :: s) = C (FPoly.eval x c) + X * TS.eval c s := rfl

theorem TS.eval_tadd (c : ℕ → R) (a b : TS) :
    TS.eval c (tadd a b) = TS.eval c a + TS.eval c b := by
  induction a generalizing b with
  | nil => simp [tadd]
  | cons x a ih =>
    cases b with
    | nil => simp [tadd]
    | cons y b =>
      simp only [tadd, TS.eval_cons, eval_padd, ih, map_add]
      ring

theorem TS.eval_tneg (c : ℕ → R) (a : TS) : TS.eval c (tneg a) = -TS.eval c a := by
  induction a with
  | nil => simp [tneg]
  | cons x a ih =>
    simp only [tneg, List.map_cons, TS.eval_cons, FPoly.eval_neg, map_neg] at ih ⊢
    rw [ih]
    ring

theorem TS.eval_map_pmul (c : ℕ → R) (x : FPoly) (b : TS) :
    TS.eval c (b.map (pmul x)) = C (FPoly.eval x c) * TS.eval c b := by
  induction b with
  | nil => simp
  | cons y b ih =>
    simp only [List.map_cons, TS.eval_cons, eval_pmul, map_mul, ih]
    ring

theorem TS.dvd_eval_sub_take (c : ℕ → R) (n : ℕ) (b : TS) :
    X ^ n ∣ TS.eval c b - TS.eval c (b.take n) := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    cases b with
    | nil => simp
    | cons y b =>
      simp only [List.take_succ_cons, TS.eval_cons, add_sub_add_left_eq_sub, ← mul_sub,
        pow_succ', mul_comm X (X ^ n)]
      rw [mul_comm X]
      exact mul_dvd_mul_right (ih b) X

theorem TS.dvd_eval_tmul (c : ℕ → R) (N : ℕ) (a b : TS) :
    X ^ (N + 1) ∣ TS.eval c (tmul N a b) - TS.eval c a * TS.eval c b := by
  induction a generalizing N with
  | nil => cases N <;> simp [tmul]
  | cons x a ih =>
    cases N with
    | zero =>
      have h1 := TS.dvd_eval_sub_take c 1 b
      have e : TS.eval c (tmul 0 (x :: a) b) - TS.eval c (x :: a) * TS.eval c b =
          -(C (FPoly.eval x c) * (TS.eval c b - TS.eval c (b.take 1))) +
            -(X * (TS.eval c a * TS.eval c b)) := by
        simp only [tmul, TS.eval_map_pmul, TS.eval_cons]
        ring
      rw [e, zero_add, pow_one]
      refine dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right (by simpa using h1) _)) ?_
      exact dvd_neg.mpr (dvd_mul_right _ _)
    | succ N =>
      have h1 := TS.dvd_eval_sub_take c (N + 2) b
      have h2 := ih N
      have e : TS.eval c (tmul (N + 1) (x :: a) b) - TS.eval c (x :: a) * TS.eval c b =
          -(C (FPoly.eval x c) * (TS.eval c b - TS.eval c (b.take (N + 2)))) +
            X * (TS.eval c (tmul N a b) - TS.eval c a * TS.eval c b) := by
        simp only [tmul, TS.eval_tadd, TS.eval_map_pmul, TS.eval_cons, FPoly.eval_nil, map_zero]
        ring
      rw [e]
      refine dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right h1 _)) ?_
      rw [show N + 1 + 1 = N + 2 from rfl, pow_succ']
      exact mul_dvd_mul_left X h2

theorem TS.coeff_eval (c : ℕ → R) (s : TS) (k : ℕ) :
    (TS.eval c s).coeff k = FPoly.eval (s.getD k []) c := by
  induction s generalizing k with
  | nil => simp
  | cons x s ih =>
    cases k with
    | zero => simp
    | succ k => simp [ih, coeff_X_mul]

/-- The truncation ideal `(t^{N+1})`. -/
noncomputable abbrev I (N : ℕ) : Ideal R[X] := Ideal.span {X ^ (N + 1)}

/-- Reduction modulo `t^{N+1}`. -/
noncomputable abbrev π (N : ℕ) : R[X] →+* R[X] ⧸ I (R := R) N := Ideal.Quotient.mk _

theorem π_eq_iff {N : ℕ} {p q : R[X]} : π N p = π N q ↔ X ^ (N + 1) ∣ p - q := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

/-- The value of a series modulo `t^{N+1}`. -/
noncomputable abbrev φ (N : ℕ) (c : ℕ → R) (s : TS) : R[X] ⧸ I (R := R) N := π N (TS.eval c s)

theorem φ_tadd (N : ℕ) (c : ℕ → R) (a b : TS) : φ N c (tadd a b) = φ N c a + φ N c b := by
  simp [φ, TS.eval_tadd]

theorem φ_tneg (N : ℕ) (c : ℕ → R) (a : TS) : φ N c (tneg a) = -φ N c a := by
  simp [φ, TS.eval_tneg]

theorem φ_tmul (N : ℕ) (c : ℕ → R) (a b : TS) :
    φ N c (tmul N a b) = φ N c a * φ N c b := by
  rw [φ, φ, φ, ← map_mul, π_eq_iff]
  exact TS.dvd_eval_tmul c N a b

theorem φ_tzero (N : ℕ) (c : ℕ → R) : φ N c tzero = 0 := by simp [φ, tzero]

theorem φ_tone (N : ℕ) (c : ℕ → R) : φ N c tone = 1 := by simp [φ, tone]

theorem φ_const (N : ℕ) (c : ℕ → R) (x : FPoly) : φ N c [x] = π N (C (FPoly.eval x c)) := by
  simp [φ]

end Series

/-! ## The formal sparse pair form -/

/-- Product of a list of series. -/
def fprod (N : ℕ) : List TS → TS
  | [] => tone
  | x :: l => tmul N x (fprod N l)

/-- One term `a ∏_{i ∈ S} nᵢ ∏_{i ∉ S} dᵢ` of the pair form. -/
def fterm (N : ℕ) (n d : Fin 8 → TS) (p : List (Fin 8) × FPoly) : TS :=
  tmul N [p.2] (fprod N (List.ofFn fun i ↦ if p.1.contains i then n i else d i))

/-- The formal sparse pair form `∑ a ∏_{i ∈ S} nᵢ ∏_{i ∉ S} dᵢ` of a family. -/
def fsparse (N : ℕ) (L : List (List (Fin 8) × FPoly)) (n d : Fin 8 → TS) : TS :=
  L.foldr (fun p acc ↦ tadd (fterm N n d p) acc) []

section SparseRep

variable {R : Type*} [CommRing R]

/-- The family modulo `t^{N+1}`. -/
noncomputable def famB (N : ℕ) (c : ℕ → R) (L : List (List (Fin 8) × FPoly)) :
    List (Finset (Fin 8) × (R[X] ⧸ I (R := R) N)) :=
  L.map fun p ↦ (p.1.toFinset, π N (C (FPoly.eval p.2 c)))

theorem φ_fprod (N : ℕ) (c : ℕ → R) (l : List TS) :
    φ N c (fprod N l) = (l.map (φ N c)).prod := by
  induction l with
  | nil => simp [fprod, φ_tone]
  | cons x l ih => simp [fprod, φ_tmul, ih]

theorem φ_fsparse (N : ℕ) (c : ℕ → R) (L : List (List (Fin 8) × FPoly)) (n d : Fin 8 → TS) :
    φ N c (fsparse N L n d) =
      sparseForm (famB N c L) (fun i ↦ φ N c (n i)) (fun i ↦ φ N c (d i)) := by
  induction L with
  | nil => simp [fsparse, sparseForm, famB, φ]
  | cons p L ih =>
    have : fsparse N (p :: L) n d = tadd (fterm N n d p) (fsparse N L n d) := rfl
    rw [this, φ_tadd, ih]
    simp only [sparseForm, famB, List.map_cons, List.sum_cons]
    congr 1
    rw [fterm, φ_tmul, φ_const, φ_fprod, List.map_ofFn, List.prod_ofFn]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Function.comp_apply, List.mem_toFinset]
    by_cases h : i ∈ p.1 <;> simp [h]

end SparseRep

/-! ## The formal cross -/

section FormalCross

variable (FH : (Fin 8 → TS) → (Fin 8 → TS) → TS) (N : ℕ) (z e : Fin 11 → TS)

/-- Formal lower constant term (last pair `(0, 1)`). -/
def fLowerB (ℓ : Fin 4) : TS := FH (lowerVecVal z tzero ℓ) (lowerVecVal e tone ℓ)

/-- Formal lower slope (last pair `(1, 0)`). -/
def fLowerA (ℓ : Fin 4) : TS := FH (lowerVecVal z tone ℓ) (lowerVecVal e tzero ℓ)

/-- The four formal lower constant terms and slopes, materialised as lists. -/
def fLowers : List TS × List TS :=
  ((List.finRange 4).map (fLowerB FH z e), (List.finRange 4).map (fLowerA FH z e))

/-- Formal numerators of the upper-face pairs (as `upperNG`), from the lower constant terms
`lB`. -/
def fUpperN (lB : Fin 4 → TS) (c : TS) : Fin 4 → Fin 8 → TS :=
  ![![z 1, z 5, z 6, z 7, tneg (lB 0), tneg (lB 1), tneg (lB 2), c],
    ![z 2, z 5, z 8, z 9, tneg (lB 0), tneg (lB 1), tneg (lB 3), c],
    ![z 3, z 6, z 8, z 10, tneg (lB 0), tneg (lB 2), tneg (lB 3), c],
    ![z 4, z 7, z 9, z 10, tneg (lB 1), tneg (lB 2), tneg (lB 3), c]]

/-- Formal denominators of the upper-face pairs (as `upperDG`), from the lower slopes `lA`. -/
def fUpperD (lA : Fin 4 → TS) (c : TS) : Fin 4 → Fin 8 → TS :=
  ![![e 1, e 5, e 6, e 7, lA 0, lA 1, lA 2, c],
    ![e 2, e 5, e 8, e 9, lA 0, lA 1, lA 3, c],
    ![e 3, e 6, e 8, e 10, lA 0, lA 2, lA 3, c],
    ![e 4, e 7, e 9, e 10, lA 1, lA 2, lA 3, c]]

/-- The four formal upper constant terms and slopes, materialised as lists. -/
def fUppers (lB lA : Fin 4 → TS) : List TS × List TS :=
  ((List.finRange 4).map fun i ↦ FH (fUpperN z lB tzero i) (fUpperD e lA tone i),
    (List.finRange 4).map fun i ↦ FH (fUpperN z lB tone i) (fUpperD e lA tzero i))

/-- Formal cross `b'_i a'_j - b'_j a'_i` from upper values, truncated after `t^N`. -/
def fCrossL (uB uA : Fin 4 → TS) (i j : Fin 4) : TS :=
  tadd (tmul N (uB i) (uA j)) (tneg (tmul N (uB j) (uA i)))

/-- The formal cross of the form `FH` at the data `(z, e)`; lower and upper values are
materialised once (`fLowers`, `fUppers`). -/
def fCross (i j : Fin 4) : TS :=
  let lw := fLowers FH z e
  let up := fUppers FH z e (fun ℓ ↦ lw.1.getD ℓ []) (fun ℓ ↦ lw.2.getD ℓ [])
  fCrossL N (fun k ↦ up.1.getD k []) (fun k ↦ up.2.getD k []) i j

theorem getD_map_finRange {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) (d : α) :
    ((List.finRange n).map f).getD i d = f i := by
  simp

variable {R : Type*} [CommRing R] (c : ℕ → R)
  (HB : (Fin 8 → R[X] ⧸ I (R := R) N) → (Fin 8 → R[X] ⧸ I (R := R) N) → R[X] ⧸ I (R := R) N)

theorem φ_upper (hH : ∀ n d : Fin 8 → TS,
      φ N c (FH n d) = HB (fun k ↦ φ N c (n k)) (fun k ↦ φ N c (d k)))
    {lB lA : Fin 4 → TS}
    (hB : ∀ ℓ, φ N c (lB ℓ) = lowerBG HB (fun k ↦ φ N c (z k)) (fun k ↦ φ N c (e k)) ℓ)
    (hA : ∀ ℓ, φ N c (lA ℓ) = lowerAG HB (fun k ↦ φ N c (z k)) (fun k ↦ φ N c (e k)) ℓ)
    (x y : TS) (i : Fin 4) :
    φ N c (FH (fUpperN z lB x i) (fUpperD e lA y i)) =
      HB (upperNG HB (fun k ↦ φ N c (z k)) (fun k ↦ φ N c (e k)) (φ N c x) i)
        (upperDG HB (fun k ↦ φ N c (z k)) (fun k ↦ φ N c (e k)) (φ N c y) i) := by
  rw [hH]
  congr 1 <;> fin_cases i <;> ext j <;> fin_cases j <;>
    simp [fUpperN, fUpperD, upperNG, upperDG, hB, hA, φ_tneg]

/-- **The formal cross computes the cross modulo `t^{N+1}`**, for any formal pair form `FH`
representing a pair form `HB`. -/
theorem φ_fCross (hH : ∀ n d : Fin 8 → TS,
      φ N c (FH n d) = HB (fun k ↦ φ N c (n k)) (fun k ↦ φ N c (d k))) (i j : Fin 4) :
    φ N c (fCross FH N z e i j) =
      crossG HB (fun k ↦ φ N c (z k)) (fun k ↦ φ N c (e k)) i j := by
  have hB : ∀ ℓ : Fin 4, φ N c ((fLowers FH z e).1.getD ℓ []) =
      lowerBG HB (fun k ↦ φ N c (z k)) (fun k ↦ φ N c (e k)) ℓ := fun ℓ ↦ by
    rw [fLowers, getD_map_finRange, fLowerB, hH, lowerBG]
    congr 1 <;> fin_cases ℓ <;> ext j <;> fin_cases j <;>
      simp [lowerVecVal, φ_tzero, φ_tone]
  have hA : ∀ ℓ : Fin 4, φ N c ((fLowers FH z e).2.getD ℓ []) =
      lowerAG HB (fun k ↦ φ N c (z k)) (fun k ↦ φ N c (e k)) ℓ := fun ℓ ↦ by
    rw [fLowers, getD_map_finRange, fLowerA, hH, lowerAG]
    congr 1 <;> fin_cases ℓ <;> ext j <;> fin_cases j <;>
      simp [lowerVecVal, φ_tzero, φ_tone]
  have key := φ_upper FH N z e c HB hH hB hA
  simp only [fCross, fCrossL, fUppers, getD_map_finRange, φ_tadd, φ_tneg, φ_tmul, key, φ_tzero,
    φ_tone, crossG, upperBG, upperAG]
  ring

end FormalCross

/-! ## Line jets and generic agreement -/

/-- The line `z_k = 1 + y_k t` (the constant series `1` where `y_k = 0`). -/
def lineZ (y : Fin 11 → ℤ) : Fin 11 → TS := fun k ↦
  if y k = 0 then tone else [FPoly.const 1, FPoly.const (y k)]

/-- The unit denominators. -/
def oneZ : Fin 11 → TS := fun _ ↦ tone

/-- **Line jet**: the coefficients of `t⁰, …, t^N` of the cross `C₀ⱼ` on the line
`z = 1 + y t`, as formal polynomials in the parameters. -/
def lineJet (N : ℕ) (L : List (List (Fin 8) × FPoly)) (y : Fin 11 → ℤ) (j : Fin 4) : TS :=
  fCross (fsparse N L) N (lineZ y) oneZ 0 j

/-- The jet generators of one line, for `j = 1, 2, 3` (lower and upper values shared). -/
def lineJets (N : ℕ) (L : List (List (Fin 8) × FPoly)) (y : Fin 11 → ℤ) : List FPoly :=
  let lw := fLowers (fsparse N L) (lineZ y) oneZ
  let up := fUppers (fsparse N L) (lineZ y) oneZ (fun ℓ ↦ lw.1.getD ℓ []) (fun ℓ ↦ lw.2.getD ℓ [])
  [1, 2, 3].flatMap fun j : Fin 4 ↦
    (fCrossL N (fun k ↦ up.1.getD k []) (fun k ↦ up.2.getD k []) 0 j).take (N + 1)

/-- The jet generators of a list of lines: for every line and `j = 1, 2, 3`, the coefficients
of `t⁰, …, t^N`. -/
def jetGens (N : ℕ) (L : List (List (Fin 8) × FPoly)) (lines : List (Fin 11 → ℤ)) :
    List FPoly :=
  lines.flatMap (lineJets N L)

/-- The upper values of one line (lower values computed inline), for staged kernel checks. -/
def uppersOf (N : ℕ) (L : List (List (Fin 8) × FPoly)) (y : Fin 11 → ℤ) : List TS × List TS :=
  let lw := fLowers (fsparse N L) (lineZ y) oneZ
  fUppers (fsparse N L) (lineZ y) oneZ (fun ℓ ↦ lw.1.getD ℓ []) (fun ℓ ↦ lw.2.getD ℓ [])

/-- The jet generators from given upper values. -/
def jetsOfUppers (N : ℕ) (ub ua : List TS) : List FPoly :=
  [1, 2, 3].flatMap fun j : Fin 4 ↦
    (fCrossL N (fun k ↦ ub.getD k []) (fun k ↦ ua.getD k []) 0 j).take (N + 1)

theorem lineJets_eq_jetsOfUppers (N : ℕ) (L : List (List (Fin 8) × FPoly)) (y : Fin 11 → ℤ) :
    lineJets N L y = jetsOfUppers N (uppersOf N L y).1 (uppersOf N L y).2 := rfl

/-- The generators of one cross `C₀ⱼ` from given upper values. -/
def jetOfUppers (N : ℕ) (ub ua : List TS) (j : Fin 4) : List FPoly :=
  (fCrossL N (fun k ↦ ub.getD k []) (fun k ↦ ua.getD k []) 0 j).take (N + 1)

theorem jetsOfUppers_eq (N : ℕ) (ub ua : List TS) :
    jetsOfUppers N ub ua = jetOfUppers N ub ua 1 ++ (jetOfUppers N ub ua 2 ++
      jetOfUppers N ub ua 3) := by
  simp [jetsOfUppers, jetOfUppers]

/-- Staged form of a line check with one check per cross. -/
theorem lineJets_eq_of_stages3 {N : ℕ} {L : List (List (Fin 8) × FPoly)} {y : Fin 11 → ℤ}
    {ub ua : List TS} {g₁ g₂ g₃ : List FPoly} (hB : llbeq (uppersOf N L y).1 ub = true)
    (hA : llbeq (uppersOf N L y).2 ua = true) (h₁ : lbeq (jetOfUppers N ub ua 1) g₁ = true)
    (h₂ : lbeq (jetOfUppers N ub ua 2) g₂ = true) (h₃ : lbeq (jetOfUppers N ub ua 3) g₃ = true) :
    lineJets N L y = g₁ ++ (g₂ ++ g₃) := by
  rw [lineJets_eq_jetsOfUppers, eq_of_llbeq hB, eq_of_llbeq hA, jetsOfUppers_eq, eq_of_lbeq h₁,
    eq_of_lbeq h₂, eq_of_lbeq h₃]

/-- Staged form of a line check: upper values, then jets. -/
theorem lineJets_eq_of_stages {N : ℕ} {L : List (List (Fin 8) × FPoly)} {y : Fin 11 → ℤ}
    {ub ua : List TS} {g : List FPoly} (hB : llbeq (uppersOf N L y).1 ub = true)
    (hA : llbeq (uppersOf N L y).2 ua = true) (hJ : lbeq (jetsOfUppers N ub ua) g = true) :
    lineJets N L y = g := by
  rw [lineJets_eq_jetsOfUppers, eq_of_llbeq hB, eq_of_llbeq hA, eq_of_lbeq hJ]

section Bridge

variable {K : Type*} [Field K]

/-- The member of the family at the parameters `c`. -/
def famK (L : List (List (Fin 8) × FPoly)) (c : ℕ → K) : List (Finset (Fin 8) × K) :=
  L.map fun p ↦ (p.1.toFinset, FPoly.eval p.2 c)

/-- A ring homomorphism commutes with the sparse pair form. -/
theorem sparseForm_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (L : List (Finset (Fin 8) × A)) (n d : Fin 8 → A) :
    f (sparseForm L n d) =
      sparseForm (L.map fun p ↦ (p.1, f p.2)) (fun i ↦ f (n i)) (fun i ↦ f (d i)) := by
  induction L with
  | nil => simp [sparseForm]
  | cons p L ih =>
    simp only [sparseForm, List.map_cons, List.sum_cons, map_add, map_mul, map_prod] at ih ⊢
    rw [ih]
    congr 2
    exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> rfl

private theorem crossG_zero_zero {A : Type*} [CommRing A]
    (H : (Fin 8 → A) → (Fin 8 → A) → A) (n e : Fin 11 → A) : crossG H n e 0 0 = 0 := by
  simp [crossG]

/-- **Generic agreement forces the line jets to vanish**: if the member at `c` is generically
agreeing, every coefficient of `t^k` (`k ≤ N`) of the cross `C₀ⱼ` on the line `1 + y t`
vanishes at `c`. -/
theorem lineJet_eq_zero [Infinite K] {L : List (List (Fin 8) × FPoly)} {c : ℕ → K}
    (h : GenericAgree (sparseEquation (famK L c))) (N : ℕ) (y : Fin 11 → ℤ) (j : Fin 4)
    {k : ℕ} (hk : k ≤ N) : FPoly.eval ((lineJet N L y j).getD k []) c = 0 := by
  set LA : List (Finset (Fin 8) × K[X]) := (famK L c).map fun p ↦ (p.1, C p.2) with hLA
  set zA : Fin 11 → K[X] := fun k ↦ TS.eval c (lineZ y k) with hzA
  -- the cross on the line is the zero polynomial
  have hPA : crossG (sparseForm LA) zA 1 0 j = 0 := by
    apply Polynomial.funext
    intro t0
    have hm := crossG_map (H := sparseForm LA) zA 1 (Polynomial.evalRingHom t0)
      (HB := sparseForm (famK L c)) (fun n d ↦ by
        rw [sparseForm_map]
        congr 1
        simp [hLA, List.map_map, Function.comp_def]) 0 j
    rw [coe_evalRingHom] at hm
    rw [hm, eval_zero]
    have h1 : (fun k ↦ Polynomial.eval t0 ((1 : Fin 11 → K[X]) k)) = 1 := by
      funext k; simp
    rw [h1]
    have hz := CubicFamilies.sparse_crosses_zero_of_genericAgree h
      (fun k ↦ (Polynomial.evalRingHom t0) (zA k))
    fin_cases j
    · exact crossG_zero_zero _ _ _
    · exact hz.1
    · exact hz.2.1
    · exact hz.2.2
  -- reduction modulo `t^{N+1}`
  have hπ := crossG_map (H := sparseForm LA) zA 1 (π (R := K) N) (HB := sparseForm (famB N c L))
    (fun n d ↦ by
      rw [sparseForm_map]
      congr 1
      simp [hLA, famK, famB, List.map_map, Function.comp_def]) 0 j
  rw [hPA, map_zero] at hπ
  have hF := φ_fCross (fsparse N L) N (lineZ y) oneZ c (sparseForm (famB N c L))
    (φ_fsparse N c L) 0 j
  have hone : (fun k ↦ φ N c (oneZ k)) = fun k ↦ π (R := K) N ((1 : Fin 11 → K[X]) k) := by
    funext k; simp [oneZ, φ_tone]
  rw [hone] at hF
  have h0 : φ N c (lineJet N L y j) = 0 := by
    rw [lineJet, hF]
    exact hπ.symm
  have hdvd : X ^ (N + 1) ∣ TS.eval c (lineJet N L y j) := by
    have := (π_eq_iff (N := N) (p := TS.eval c (lineJet N L y j)) (q := 0)).mp
      (by rw [map_zero]; exact h0)
    simpa using this
  rw [← TS.coeff_eval]
  exact (Polynomial.X_pow_dvd_iff.mp hdvd) k (Nat.lt_succ_of_le hk)

/-- **All jet generators vanish** at a generically agreeing member. -/
theorem jetGens_eval_eq_zero [Infinite K] {L : List (List (Fin 8) × FPoly)} {c : ℕ → K}
    (h : GenericAgree (sparseEquation (famK L c))) (N : ℕ) (lines : List (Fin 11 → ℤ)) :
    ∀ g ∈ jetGens N L lines, FPoly.eval g c = 0 := by
  intro g hg
  simp only [jetGens, lineJets, List.mem_flatMap] at hg
  obtain ⟨y, -, j, -, hgj⟩ := hg
  change g ∈ (lineJet N L y j).take (N + 1) at hgj
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgj
  have hkN : k ≤ N := by
    have := hk
    rw [List.length_take] at this
    omega
  have := lineJet_eq_zero h N y j hkN
  rw [List.getElem_take]
  have hk' : k < (lineJet N L y j).length := by
    rw [List.length_take] at hk
    omega
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some] at this

end Bridge

/-! ## Certificates -/

/-- The combination `∑ hᵢ gᵢ` of generators and cofactors (paired in order). -/
def combo : List FPoly → List FPoly → FPoly
  | g :: gs, h :: hs => padd (pmul h g) (combo gs hs)
  | _, _ => []

/-- The certificate check: `a ≠ 0` and `∑ hᵢ gᵢ - a · guard^k` normalises to zero. -/
def certOk (gens cofs : List FPoly) (guard : FPoly) (a : ℤ) (k : ℕ) : Bool :=
  a != 0 && (padd (combo gens cofs) (FPoly.neg (pscale (a, []) (ppow guard k)))).isEmpty

section Soundness

variable {K : Type*} [Field K]

theorem eval_combo_eq_zero {gens : List FPoly} {c : ℕ → K}
    (hg : ∀ g ∈ gens, FPoly.eval g c = 0) (cofs : List FPoly) :
    FPoly.eval (combo gens cofs) c = 0 := by
  induction gens generalizing cofs with
  | nil => simp [combo]
  | cons g gs ih =>
    cases cofs with
    | nil => simp [combo]
    | cons h hs =>
      simp only [combo, eval_padd, eval_pmul, hg g List.mem_cons_self, mul_zero, zero_add]
      exact ih (fun g' hg' ↦ hg g' (List.mem_cons_of_mem _ hg')) hs

/-- **Soundness of a certificate**: in characteristic `0`, an accepted certificate is
impossible at parameters where every generator vanishes and the guard does not. -/
theorem false_of_certOk [CharZero K] {gens cofs : List FPoly} {guard : FPoly} {a : ℤ} {k : ℕ}
    (hc : certOk gens cofs guard a k = true) {c : ℕ → K}
    (hg : ∀ g ∈ gens, FPoly.eval g c = 0) (hguard : FPoly.eval guard c ≠ 0) : False := by
  simp only [certOk, Bool.and_eq_true, bne_iff_ne, ne_eq, List.isEmpty_iff] at hc
  obtain ⟨ha, hz⟩ := hc
  have h0 := congrArg (fun p ↦ FPoly.eval p c) hz
  simp only [eval_padd, FPoly.eval_neg, eval_pscale, eval_ppow, eval_combo_eq_zero hg,
    FPoly.eval_nil, FMono.eval_nil, mul_one, zero_add, neg_eq_zero] at h0
  exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr ha) (pow_ne_zero _ hguard))
    (one_ne_zero) (by simpa [mul_assoc] using h0)

/-- **Exclusion of a family by a jet certificate**: if the jet generators of `lines`, together
with side equations `side` (e.g. normalisations) vanishing at `c`, admit an accepted certificate,
then no member with nonzero guard and vanishing side equations is generically agreeing. -/
theorem not_genericAgree_of_certOk [CharZero K] {L : List (List (Fin 8) × FPoly)} {N : ℕ}
    {lines : List (Fin 11 → ℤ)} {side cofs : List FPoly} {guard : FPoly} {a : ℤ} {k : ℕ}
    (hc : certOk (jetGens N L lines ++ side) cofs guard a k = true) {c : ℕ → K}
    (hside : ∀ g ∈ side, FPoly.eval g c = 0) (hguard : FPoly.eval guard c ≠ 0) :
    ¬ GenericAgree (sparseEquation (famK L c)) := by
  intro h
  have := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  refine false_of_certOk hc (fun g hg ↦ ?_) hguard
  rcases List.mem_append.mp hg with hg | hg
  · exact jetGens_eval_eq_zero h N lines g hg
  · exact hside g hg

end Soundness

/-! ## Compact data: polynomials from string literals

Large certificate data elaborates slowly as nested numeric literals. `parsePoly` reads a
polynomial from a string literal (which elaborates at once): terms separated by `;`, each term
a list of integers `c v₁ e₁ v₂ e₂ …` separated by spaces, meaning `c · ∏ c_{vᵢ}^{eᵢ}`. Parsing
is part of the kernel computation; soundness never depends on the data. -/

/-- Pair up a flat list `v₁ e₁ v₂ e₂ …` into a monomial. -/
def pairsOf : List ℤ → FMono
  | v :: e :: r => (v.toNat, e.toNat) :: pairsOf r
  | _ => []

/-- A term from its integer list `c v₁ e₁ …`. -/
def termOf : List ℤ → ℤ × FMono
  | c :: r => (c, pairsOf r)
  | [] => (0, [])

/-- The parser state machine over the characters. -/
def parseAux : List Char → ℕ → Bool → Bool → List ℤ → FPoly → FPoly
  | [], n, ng, hv, cur, acc =>
    let cur := if hv then (if ng then -(n : ℤ) else n) :: cur else cur
    (if cur.isEmpty then acc else termOf cur.reverse :: acc).reverse
  | ch :: cs, n, ng, hv, cur, acc =>
    if ch = ';' then
      let cur := if hv then (if ng then -(n : ℤ) else n) :: cur else cur
      parseAux cs 0 false false [] (if cur.isEmpty then acc else termOf cur.reverse :: acc)
    else if ch = ' ' then
      parseAux cs 0 false false (if hv then (if ng then -(n : ℤ) else n) :: cur else cur) acc
    else if ch = '-' then parseAux cs n true hv cur acc
    else parseAux cs (10 * n + (ch.toNat - 48)) ng true cur acc

/-- A polynomial from a string literal (format above). -/
def parsePoly (s : String) : FPoly := parseAux s.toList 0 false false [] []

/-! ## Compact data: polynomials packed into numerals

String parsing and long nested literals are slow (in the kernel and in the elaborator). A
polynomial is given as `unpack len cs`: the numerals `cs` hold words of 32 bits, 16 per numeral,
least significant first, of which the first `len` are used. Each term is `2 k + [c < 0]`, then the
`k` words of `|c|` (least significant first), then the number `m` of variables and `v₁, e₁, …,
v_m, e_m`. Decoding uses accelerated `Nat` division; soundness never depends on the data. -/

/-- Streaming parser state for `unpack`. -/
inductive UnpackState where
  | hdr
  | coeff (rem : ℕ) (ng : Bool) (a pl : ℕ)
  | nvars (c : ℤ)
  | var (rem : ℕ) (c : ℤ) (m : FMono)
  | exp (rem : ℕ) (c : ℤ) (v : ℕ) (m : FMono)

/-- Streaming word decoder: emits each `(c, m) :: ...` cons cell immediately upon finishing a term
so every WHNF step processes only one term (~6 words) rather than forcing the entire polynomial via
an accumulator and `List.reverse`. -/
def unpackGo : ℕ → ℕ → ℕ → List ℕ → UnpackState → FPoly
  | 0, _, _, _, _ => []
  | _ + 1, 0, _, [], _ => []
  | rem + 1, 0, _, n :: ns, st =>
    let w := Nat.mod n 4294967296
    let n' := Nat.div n 4294967296
    match st with
    | .hdr =>
      match Nat.div w 2 with
      | 0 => unpackGo rem 15 n' ns (.nvars (Int.ofNat 0))
      | c => unpackGo rem 15 n' ns (.coeff c (Nat.beq (Nat.mod w 2) 1) 0 1)
    | .coeff r ng a pl =>
      let a' := Nat.add a (Nat.mul w pl)
      match r with
      | 1 => unpackGo rem 15 n' ns (.nvars (if ng then Int.negOfNat a' else Int.ofNat a'))
      | r => unpackGo rem 15 n' ns (.coeff (Nat.sub r 1) ng a' (Nat.mul pl 4294967296))
    | .nvars c =>
      match w with
      | 0 => (c, []) :: unpackGo rem 15 n' ns .hdr
      | w => unpackGo rem 15 n' ns (.var w c [])
    | .var r c m => unpackGo rem 15 n' ns (.exp r c w m)
    | .exp r c v m =>
      match r with
      | 1 => (c, ((v, w) :: m).reverse) :: unpackGo rem 15 n' ns .hdr
      | r => unpackGo rem 15 n' ns (.var (Nat.sub r 1) c ((v, w) :: m))
  | rem + 1, k + 1, n, ns, st =>
    let w := Nat.mod n 4294967296
    let n' := Nat.div n 4294967296
    match st with
    | .hdr =>
      match Nat.div w 2 with
      | 0 => unpackGo rem k n' ns (.nvars (Int.ofNat 0))
      | c => unpackGo rem k n' ns (.coeff c (Nat.beq (Nat.mod w 2) 1) 0 1)
    | .coeff r ng a pl =>
      let a' := Nat.add a (Nat.mul w pl)
      match r with
      | 1 => unpackGo rem k n' ns (.nvars (if ng then Int.negOfNat a' else Int.ofNat a'))
      | r => unpackGo rem k n' ns (.coeff (Nat.sub r 1) ng a' (Nat.mul pl 4294967296))
    | .nvars c =>
      match w with
      | 0 => (c, []) :: unpackGo rem k n' ns .hdr
      | w => unpackGo rem k n' ns (.var w c [])
    | .var r c m => unpackGo rem k n' ns (.exp r c w m)
    | .exp r c v m =>
      match r with
      | 1 => (c, ((v, w) :: m).reverse) :: unpackGo rem k n' ns .hdr
      | r => unpackGo rem k n' ns (.var (Nat.sub r 1) c ((v, w) :: m))

/-- A polynomial from the first `len` words of the numerals `cs` (16 words each). -/
def unpack (len : ℕ) (cs : List ℕ) : FPoly :=
  unpackGo len 0 0 cs .hdr

/-! ## Ideal-membership chains -/

/-- A chain step: the fact `g` is proved by `a · g = ∑ q · gens[i] + ∑ r · facts[j]` with an
integer `a ≠ 0`; `src` lists `(i, q)`, `prev` lists `(j, r)`. -/
structure Step where
  g : FPoly
  a : ℤ
  src : List (ℕ × FPoly)
  prev : List (ℕ × FPoly)

/-- The combination `∑ q · base[i]`. -/
def lincomb (base : List FPoly) (l : List (ℕ × FPoly)) : FPoly :=
  psum 64 (l.map fun x ↦ pmul x.2 (base.getD x.1 []))

/-- The polynomial `∑ q · gens[i] + ∑ r · facts[j] - a · g` of a step. -/
def stepPoly (gens facts : List FPoly) (st : Step) : FPoly :=
  padd (lincomb gens st.src) (padd (lincomb facts st.prev) (FPoly.neg (pscale (st.a, []) st.g)))

/-- A step is accepted: `a ≠ 0` and its identity normalises to zero. -/
def stepOk (gens facts : List FPoly) (st : Step) : Bool :=
  st.a != 0 && (stepPoly gens facts st).isEmpty

/-- Every step is accepted given the earlier facts. -/
def chainOk (gens : List FPoly) : List FPoly → List Step → Bool
  | _, [] => true
  | facts, st :: sts => stepOk gens facts st && chainOk gens (facts ++ [st.g]) sts

/-- A nonzero constant. -/
def isNonzeroConst : FPoly → Bool
  | [(k, [])] => k != 0
  | _ => false

/-- The chain is accepted and one of its facts is a nonzero constant. -/
def chainRefutes (gens : List FPoly) (steps : List Step) : Bool :=
  chainOk gens [] steps && steps.any fun st ↦ isNonzeroConst st.g

section ChainSoundness

variable {K : Type*} [Field K]

theorem eval_lincomb_eq_zero {base : List FPoly} {c : ℕ → K}
    (hb : ∀ g ∈ base, FPoly.eval g c = 0) (l : List (ℕ × FPoly)) :
    FPoly.eval (lincomb base l) c = 0 := by
  rw [lincomb, eval_psum, List.map_map]
  refine List.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  simp only [Function.comp_apply, eval_pmul]
  rw [List.getD_eq_getElem?_getD]
  cases h : base[y.1]? with
  | none => simp
  | some g => simp [hb g (List.mem_of_getElem? h)]

variable [CharZero K]

theorem eval_of_stepOk {gens facts : List FPoly} {c : ℕ → K}
    (hg : ∀ g ∈ gens, FPoly.eval g c = 0) (hf : ∀ g ∈ facts, FPoly.eval g c = 0) {st : Step}
    (h : stepOk gens facts st = true) : FPoly.eval st.g c = 0 := by
  simp only [stepOk, Bool.and_eq_true, bne_iff_ne, ne_eq, List.isEmpty_iff] at h
  obtain ⟨ha, hz⟩ := h
  have h0 := congrArg (fun p ↦ FPoly.eval p c) hz
  simp only [stepPoly, eval_padd, eval_lincomb_eq_zero hg, eval_lincomb_eq_zero hf,
    FPoly.eval_neg, eval_pscale, FMono.eval_nil, mul_one, zero_add, neg_eq_zero,
    FPoly.eval_nil] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Int.cast_ne_zero.mpr ha)

theorem eval_of_chainOk {gens : List FPoly} {c : ℕ → K} (hg : ∀ g ∈ gens, FPoly.eval g c = 0) :
    ∀ (sts : List Step) (facts : List FPoly), chainOk gens facts sts = true →
      (∀ g ∈ facts, FPoly.eval g c = 0) → ∀ st ∈ sts, FPoly.eval st.g c = 0
  | [], _, _, _ => by simp
  | st :: sts, facts, h, hf => by
    simp only [chainOk, Bool.and_eq_true] at h
    have h1 := eval_of_stepOk hg hf h.1
    have hf' : ∀ g ∈ facts ++ [st.g], FPoly.eval g c = 0 := by
      intro g hgm
      rcases List.mem_append.mp hgm with hgm | hgm
      · exact hf g hgm
      · rw [List.mem_singleton.mp hgm]
        exact h1
    intro st' hst'
    rcases List.mem_cons.mp hst' with rfl | hst'
    · exact h1
    · exact eval_of_chainOk hg sts _ h.2 hf' st' hst'

/-- **Soundness of a refuting chain**: no parameter makes all generators vanish. -/
theorem false_of_chainRefutes {gens : List FPoly} {steps : List Step}
    (h : chainRefutes gens steps = true) {c : ℕ → K} (hg : ∀ g ∈ gens, FPoly.eval g c = 0) :
    False := by
  simp only [chainRefutes, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨hc, st, hst, hk⟩ := h
  have h0 := eval_of_chainOk hg steps [] hc (by simp) st hst
  match hg' : st.g, hk with
  | [(k, [])], hk =>
    rw [hg'] at h0
    simp only [isNonzeroConst, bne_iff_ne, ne_eq] at hk
    simp only [FPoly.eval_cons, FMono.eval_nil, mul_one, FPoly.eval_nil, add_zero,
      Int.cast_eq_zero] at h0
    exact hk h0

/-- **Exclusion of a family by a refuting jet chain**: if the jet generators of `lines` admit a
refuting chain, no member of the family is generically agreeing. -/
theorem not_genericAgree_of_chainRefutes {L : List (List (Fin 8) × FPoly)} {N : ℕ}
    {lines : List (Fin 11 → ℤ)} {steps : List Step}
    (h : chainRefutes (jetGens N L lines) steps = true) (c : ℕ → K) :
    ¬ GenericAgree (sparseEquation (famK L c)) := by
  intro hga
  have := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact false_of_chainRefutes h (jetGens_eval_eq_zero hga N lines)

end ChainSoundness

end IntegrableSystems.CubeType.JetCert
