module

public import IntegrableSystems.Classification.CubeTypeLowestCoefficient

/-!
# Computable arithmetic for lowest-coefficient certificates

An approximation is either an identically zero polynomial or a natural lower
bound on its powers with the coefficient at that bound. The recorded coefficient
may vanish. Addition retains every tied term, so these certificates remain valid
after specialization to degenerate coefficient strata. Arithmetic-expression
evaluation transports the certificates without expanding full polynomials.

This module is infrastructure over an arbitrary commutative ring. It does not
assert a cube classification or generic agreement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.LowestCoefficient

open Polynomial

variable {R : Type*} [CommRing R]

/-- Finite initial data, with a separate value for the identically zero polynomial. -/
inductive Approximation (R : Type*) where
  | zero
  | term (weight : ℕ) (coefficient : R)

namespace Approximation

/-- The polynomial has the recorded lower bound and coefficient, or is zero. -/
def Sound (p : R[X]) : Approximation R → Prop
  | zero => p = 0
  | term n a => Initial p n a

/-- Addition uses the smaller bound and adds coefficients when the bounds tie. -/
def add : Approximation R → Approximation R → Approximation R
  | zero, y => y
  | x, zero => x
  | term n a, term m b =>
    if n < m then term n a else if m < n then term m b else term n (a + b)

/-- Negation preserves the power bound. -/
def neg : Approximation R → Approximation R
  | zero => zero
  | term n a => term n (-a)

/-- Multiplication adds bounds and multiplies coefficients. -/
def mul : Approximation R → Approximation R → Approximation R
  | zero, _ => zero
  | _, zero => zero
  | term n a, term m b => term (n + m) (a * b)

namespace Sound

theorem zero : Sound (0 : R[X]) Approximation.zero := rfl

theorem constant (a : R) : Sound (C a) (term 0 a) := Initial.constant a

theorem X_pow (n : ℕ) : Sound (X ^ n : R[X]) (term n 1) := Initial.X_pow n

theorem add {p q : R[X]} {x y : Approximation R}
    (hp : Sound p x) (hq : Sound q y) : Sound (p + q) (x.add y) := by
  cases x with
  | zero =>
    change p = 0 at hp
    simpa only [Approximation.add, hp, zero_add] using hq
  | term n a =>
    cases y with
    | zero =>
      change q = 0 at hq
      simpa only [Approximation.add, hq, add_zero] using hp
    | term m b =>
      change Initial p n a at hp
      change Initial q m b at hq
      by_cases hnm : n < m
      · simpa only [Approximation.add, hnm, ite_true, Sound, add_zero] using
          hp.add (hq.lower hnm)
      · by_cases hmn : m < n
        · simpa only [Approximation.add, hnm, ite_false, hmn, ite_true, Sound, zero_add] using
            (hp.lower hmn).add hq
        · have h : n = m := by omega
          subst m
          simpa only [Approximation.add, lt_self_iff_false, ite_false, Sound] using hp.add hq

theorem neg {p : R[X]} {x : Approximation R} (hp : Sound p x) :
    Sound (-p) x.neg := by
  cases x with
  | zero =>
    change p = 0 at hp
    simp only [Approximation.neg, Sound, hp, neg_zero]
  | term n a => exact Initial.neg hp

theorem mul {p q : R[X]} {x y : Approximation R}
    (hp : Sound p x) (hq : Sound q y) : Sound (p * q) (x.mul y) := by
  cases x with
  | zero =>
    change p = 0 at hp
    simp only [Approximation.mul, Sound, hp, zero_mul]
  | term n a =>
    cases y with
    | zero =>
      change q = 0 at hq
      simp only [Approximation.mul, Sound, hq, mul_zero]
    | term m b => exact Initial.mul hp hq

end Sound
end Approximation

/-- A finite ring expression whose constants are coefficients in `R`. -/
inductive InitialExpr (R ι : Type*) where
  | zero
  | constant (a : R)
  | atom (i : ι)
  | add (p q : InitialExpr R ι)
  | neg (p : InitialExpr R ι)
  | mul (p q : InitialExpr R ι)

namespace InitialExpr

variable {ι : Type*}

/-- Evaluate a ring expression after polynomial substitution. -/
noncomputable def polynomial (x : ι → R[X]) : InitialExpr R ι → R[X]
  | zero => 0
  | constant a => C a
  | atom i => x i
  | add p q => polynomial x p + polynomial x q
  | neg p => -polynomial x p
  | mul p q => polynomial x p * polynomial x q

/-- Evaluate only lower bounds and their coefficients. -/
def initial (x : ι → Approximation R) : InitialExpr R ι → Approximation R
  | zero => Approximation.zero
  | constant a => Approximation.term 0 a
  | atom i => x i
  | add p q => (initial x p).add (initial x q)
  | neg p => (initial x p).neg
  | mul p q => (initial x p).mul (initial x q)

/-- Initial arithmetic is sound for every finite ring expression. -/
theorem sound (e : InitialExpr R ι) (x : ι → R[X]) (a : ι → Approximation R)
    (h : ∀ i, Approximation.Sound (x i) (a i)) :
    Approximation.Sound (e.polynomial x) (e.initial a) := by
  induction e with
  | zero => exact Approximation.Sound.zero
  | constant c => exact Approximation.Sound.constant c
  | atom i => exact h i
  | add p q hp hq => exact hp.add hq
  | neg p hp => exact hp.neg
  | mul p q hp hq => exact hp.mul hq

/-- A computed finite approximation identifies the corresponding coefficient. -/
theorem coefficient (e : InitialExpr R ι) (x : ι → R[X]) (a : ι → Approximation R)
    (h : ∀ i, Approximation.Sound (x i) (a i)) (n : ℕ) (c : R)
    (he : e.initial a = Approximation.term n c) : (e.polynomial x).coeff n = c := by
  have hs := e.sound x a h
  rw [he] at hs
  exact hs.coeff

/-- A zero polynomial expression forces every computed initial coefficient to vanish. -/
theorem coefficient_eq_zero (e : InitialExpr R ι) (x : ι → R[X])
    (a : ι → Approximation R) (h : ∀ i, Approximation.Sound (x i) (a i))
    (n : ℕ) (c : R) (he : e.initial a = Approximation.term n c)
    (hz : e.polynomial x = 0) : c = 0 := by
  simpa only [hz, coeff_zero] using (e.coefficient x a h n c he).symm

/-- Build a finite sum without imposing ring identities on expression syntax. -/
def sum : List (InitialExpr R ι) → InitialExpr R ι
  | [] => zero
  | e :: L => add e (sum L)

/-- Build a finite product without expanding any polynomial. -/
def prod : List (InitialExpr R ι) → InitialExpr R ι
  | [] => constant 1
  | e :: L => mul e (prod L)

theorem polynomial_sum (L : List (InitialExpr R ι)) (x : ι → R[X]) :
    (sum L).polynomial x = (L.map (polynomial x)).sum := by
  induction L with
  | nil => rfl
  | cons e L ih => simp only [sum, polynomial, List.map_cons, List.sum_cons, ih]

theorem polynomial_prod (L : List (InitialExpr R ι)) (x : ι → R[X]) :
    (prod L).polynomial x = (L.map (polynomial x)).prod := by
  induction L with
  | nil => simp only [prod, polynomial, map_one, List.map_nil, List.prod_nil]
  | cons e L ih => simp only [prod, polynomial, List.map_cons, List.prod_cons, ih]

end InitialExpr
end IntegrableSystems.CubeType.LowestCoefficient
