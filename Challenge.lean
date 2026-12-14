module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Logic.Relation

/-!
# Trusted statement definitions for Problem O2 (Theorem 1.2 Coverage Direction)

Self-contained Mathlib-only statement of `O2Challenge.o2_irrClass_unconditional`, the
**coverage (completeness) direction of Theorem 1.2 (`thm:irr-class`)** of
*Multiaffine cube equations consistent around the four-cube: complete symmetry-free
classification and solution theory* (`paper/o2-cube-classification.pdf`).

Vertex indexing on the 3-cube `{0, 1}³` uses weight-ordered slots `0..7`:
`0 = 000, 1 = 100, 2 = 010, 3 = 001, 4 = 110, 5 = 101, 6 = 011, 7 = 111`.

`Solution.lean` imports the identical definitions from `O2Statement.lean`, allowing
independent comparator environments.
-/

@[expose] public section

namespace O2Challenge

open Function MvPolynomial

noncomputable section

/-- Multiaffine coefficient table mapping each subset of vertices `S ⊆ Site` to a scalar. -/
abbrev Coefficients (Site K : Type*) := Finset Site → K

/-- Multiaffine polynomial `∑_S c(S) ∏_{v ∈ S} X_v` determined by coefficient table `c`. -/
def polynomial {Site K : Type*} [CommRing K] [Fintype Site]
    (c : Coefficients Site K) : MvPolynomial Site K :=
  ∑ s : Finset Site, MvPolynomial.C (c s) * ∏ v ∈ s, MvPolynomial.X v

/-- Squarefree exponent vector `1_s : Site →₀ ℕ` of a subset of vertices `s`. -/
def squarefreeExponent {Site : Type*} [DecidableEq Site]
    (s : Finset Site) : Site →₀ ℕ :=
  Finsupp.indicator s (fun _ _ ↦ 1)

section Core

variable {K : Type*} [Field K]

/-- Pointwise multiaffinity: `Q : K⁸ → K` is affine separately in each of the 8 vertex slots. -/
def MultiAffine (Q : (Fin 8 → K) → K) : Prop :=
  ∀ (f : Fin 8 → K) (i : Fin 8) (y : K),
    Q (update f i y) = Q (update f i 0) + y * (Q (update f i 1) - Q (update f i 0))

/-- Top slope (coefficient of `X₇`) of a multiaffine 8-vertex rule `Q` at vertex assignment `f`. -/
def slope (Q : (Fin 8 → K) → K) (f : Fin 8 → K) : K :=
  Q (update f 7 1) - Q (update f 7 0)

/-- Unique solved top-vertex value `X₇ = -Q|_{X₇=0} / slope Q f` where `slope Q f ≠ 0`. -/
def solve (Q : (Fin 8 → K) → K) (f : Fin 8 → K) : K :=
  -Q (update f 7 0) / slope Q f

/-- Eleven prescribed initial values of Hamming weight ≤ 2 on the 4-cube `{0, 1}⁴`. -/
structure Initial (K : Type*) where
  x : K
  x₁ : K
  x₂ : K
  x₃ : K
  x₄ : K
  x₁₂ : K
  x₁₃ : K
  x₁₄ : K
  x₂₃ : K
  x₂₄ : K
  x₃₄ : K

/-- Packs the 7 lower/side values `(x₀, x₁, x₂, x₃, x₄, x₅, x₆)` of a 3-cube facet into `Fin 8 → K`
with a `0` placeholder in slot `7` (overwritten by `update f 7 ·` in `slope` and `solve`). -/
def face (a b c d e f g : K) : Fin 8 → K := ![a, b, c, d, e, f, g, 0]

namespace Initial

variable (Q : (Fin 8 → K) → K) (v : Initial K)

def faceLower₁₂₃ : Fin 8 → K := face v.x v.x₁ v.x₂ v.x₃ v.x₁₂ v.x₁₃ v.x₂₃
def faceLower₁₂₄ : Fin 8 → K := face v.x v.x₁ v.x₂ v.x₄ v.x₁₂ v.x₁₄ v.x₂₄
def faceLower₁₃₄ : Fin 8 → K := face v.x v.x₁ v.x₃ v.x₄ v.x₁₃ v.x₁₄ v.x₃₄
def faceLower₂₃₄ : Fin 8 → K := face v.x v.x₂ v.x₃ v.x₄ v.x₂₃ v.x₂₄ v.x₃₄

def x₁₂₃ : K := solve Q v.faceLower₁₂₃
def x₁₂₄ : K := solve Q v.faceLower₁₂₄
def x₁₃₄ : K := solve Q v.faceLower₁₃₄
def x₂₃₄ : K := solve Q v.faceLower₂₃₄

def faceUpper₁ : Fin 8 → K :=
  face v.x₁ v.x₁₂ v.x₁₃ v.x₁₄ (v.x₁₂₃ Q) (v.x₁₂₄ Q) (v.x₁₃₄ Q)
def faceUpper₂ : Fin 8 → K :=
  face v.x₂ v.x₁₂ v.x₂₃ v.x₂₄ (v.x₁₂₃ Q) (v.x₁₂₄ Q) (v.x₂₃₄ Q)
def faceUpper₃ : Fin 8 → K :=
  face v.x₃ v.x₁₃ v.x₂₃ v.x₃₄ (v.x₁₂₃ Q) (v.x₁₃₄ Q) (v.x₂₃₄ Q)
def faceUpper₄ : Fin 8 → K :=
  face v.x₄ v.x₁₄ v.x₂₄ v.x₃₄ (v.x₁₂₄ Q) (v.x₁₃₄ Q) (v.x₂₃₄ Q)

def top₁ : K := solve Q (v.faceUpper₁ Q)
def top₂ : K := solve Q (v.faceUpper₂ Q)
def top₃ : K := solve Q (v.faceUpper₃ Q)
def top₄ : K := solve Q (v.faceUpper₄ Q)

def Agree : Prop :=
  v.top₁ Q = v.top₂ Q ∧ v.top₁ Q = v.top₃ Q ∧ v.top₁ Q = v.top₄ Q

def FacesSat (R : (Fin 8 → K) → Prop) : Prop :=
  R v.faceLower₁₂₃ ∧ R v.faceLower₁₂₄ ∧ R v.faceLower₁₃₄ ∧ R v.faceLower₂₃₄ ∧
    R (v.faceUpper₁ Q) ∧ R (v.faceUpper₂ Q) ∧ R (v.faceUpper₃ Q) ∧ R (v.faceUpper₄ Q)

def EightSlopeRegular : Prop :=
  v.FacesSat Q (fun f ↦ slope Q f ≠ 0)

def poleValues : List K :=
  [v.x, v.x₁, v.x₂, v.x₃, v.x₄, v.x₁₂, v.x₁₃, v.x₁₄, v.x₂₃, v.x₂₄, v.x₃₄,
    v.x₁₂₃ Q, v.x₁₂₄ Q, v.x₁₃₄ Q, v.x₂₃₄ Q, v.top₁ Q, v.top₂ Q, v.top₃ Q, v.top₄ Q]

end Initial

/-- Common projective Möbius pullback relation `H'(n, e) = H(a n + b e, c n + d e)` on
homogeneous coordinates `(n_i : e_i) ∈ ℙ¹` (encoding `g · P` for `g = [[a, b], [c, d]] ∈ GL₂`). -/
def GaugeRelG {A : Type*} [CommRing A] (a b c d : A)
    (H H' : (Fin 8 → A) → (Fin 8 → A) → A) : Prop :=
  ∀ n e : Fin 8 → A, H' n e = H (fun i ↦ a * n i + b * e i) (fun i ↦ c * n i + d * e i)

/-- Indicator vector `1_S ∈ {0, 1}⁸` of a vertex subset `S`. -/
def boolVec (S : Finset (Fin 8)) : Fin 8 → K := fun j ↦ if j ∈ S then 1 else 0

/-- Multi-homogenization of a multiaffine rule `Q` into homogeneous coordinates `(n_j : d_j)`
via Lagrange interpolation on `{0, 1}⁸`, satisfying `homog Q f 1 = Q f`. -/
def homog {A : Type*} [CommRing A] [Algebra K A] (Q : (Fin 8 → K) → K) (n d : Fin 8 → A) : A :=
  ∑ S : Finset (Fin 8), algebraMap K A (Q (boolVec S)) * ((∏ j ∈ S, n j) * ∏ j ∈ Sᶜ, (d j - n j))

/-- Constructs an 11-coordinate `Initial` datum from `z : Fin 11 → L`. -/
def initialOfCoords {L : Type*} (z : Fin 11 → L) : Initial L :=
  ⟨z 0, z 1, z 2, z 3, z 4, z 5, z 6, z 7, z 8, z 9, z 10⟩

/-- **Four-cube generic agreement** (`GA(Q)`): existence of a nonzero polynomial `g ∈ K[z₀,…,z₁₀]`
such that every initial datum with `g(z) ≠ 0` is eight-slope regular and yields identical
top values `top₁ = top₂ = top₃ = top₄`. -/
def GenericAgree (Q : (Fin 8 → K) → K) : Prop :=
  ∃ g : MvPolynomial (Fin 11) K, g ≠ 0 ∧ ∀ z : Fin 11 → K, eval z g ≠ 0 →
    (initialOfCoords z).EightSlopeRegular Q ∧ (initialOfCoords z).Agree Q

/-- Polynomial multiaffinity: degree at most `1` in each variable `X₀, …, X₇`. -/
def PolyMA (P : MvPolynomial (Fin 8) K) : Prop :=
  ∀ v, P.degreeOf v ≤ 1

/-- Evaluation map `f ↦ eval f P` viewing `P ∈ K[X₀,…,X₇]` as a function `K⁸ → K`. -/
def evalP (P : MvPolynomial (Fin 8) K) : (Fin 8 → K) → K :=
  fun f ↦ eval f P

namespace Symmetry

/-- Generators of the 3-cube symmetry group on `{0..7}`. In `U0DeclStep`, only `gen 2` is used:
it is the manuscript's direction reversal `ρ` swapping directions `1 ↔ 3` (`1 ↔ 3`, `4 ↔ 6`). -/
def genFun : Fin 3 → Fin 8 → Fin 8 :=
  ![![1, 0, 4, 5, 2, 3, 7, 6], ![0, 2, 1, 3, 4, 6, 5, 7], ![0, 3, 2, 1, 6, 5, 4, 7]]

theorem genFun_genFun : ∀ i j, genFun i (genFun i j) = j := by decide

/-- Involutive permutation on `Fin 8` induced by `genFun i` (`gen 2` = direction reversal `ρ`). -/
def gen (i : Fin 3) : Equiv.Perm (Fin 8) :=
  ⟨genFun i, genFun i, genFun_genFun i, genFun_genFun i⟩

/-- Sparse integer coefficient lookup from an association list of `(monomial support, coeff)`. -/
def ofList (L : List (Finset (Fin 8) × ℤ)) (S : Finset (Fin 8)) : ℤ :=
  (L.map fun p ↦ if p.1 = S then p.2 else 0).sum

/-- The 24 signed quartic monomials of the cleared cross-ratio Schwarzian BKP polynomial
`(X₁ - X₃)(X₂ - X₇)(X₅ - X₄)(X₆ - X₀) - (X₀ - X₅)(X₄ - X₆)(X₃ - X₂)(X₇ - X₁)`. -/
def bkpTerms : List (Finset (Fin 8) × ℤ) :=
  [({0, 1, 3, 4}, 1), ({0, 2, 3, 4}, -1), ({0, 1, 2, 5}, -1), ({0, 2, 3, 5}, 1),
    ({1, 2, 4, 5}, 1), ({1, 3, 4, 5}, -1), ({0, 1, 2, 6}, 1), ({0, 1, 3, 6}, -1),
    ({1, 2, 4, 6}, -1), ({2, 3, 4, 6}, 1), ({1, 3, 5, 6}, 1), ({2, 3, 5, 6}, -1),
    ({0, 1, 4, 7}, -1), ({0, 2, 4, 7}, 1), ({0, 1, 5, 7}, 1), ({0, 3, 5, 7}, -1),
    ({2, 4, 5, 7}, -1), ({3, 4, 5, 7}, 1), ({0, 2, 6, 7}, -1), ({0, 3, 6, 7}, 1),
    ({1, 4, 6, 7}, 1), ({3, 4, 6, 7}, -1), ({1, 5, 6, 7}, -1), ({2, 5, 6, 7}, 1)]

end Symmetry

/-- Pole-avoidance witness for a common Möbius transformation `x ↦ (ax + b)/(cx + d)`: an
eight-slope regular initial datum `v` none of whose 19 evaluated 4-cube values hits the pole
`a - c x = 0`. -/
def MobiusPoleWitness (Q : (Fin 8 → K) → K) (a c : K) (v : Initial K) : Prop :=
  v.EightSlopeRegular Q ∧ ∀ x ∈ v.poleValues Q, a - c * x ≠ 0

/-- Diagonal coordinate scaling `Q(χ₀ f₀, …, χ₇ f₇)`. -/
def twist (χ : Fin 8 → K) (Q : (Fin 8 → K) → K) (f : Fin 8 → K) : K := Q fun j ↦ χ j * f j

/-- Parity checkerboard character `(-1)^{|v|}` on `{0, 1}³`: `+1` on even-weight slots
`{0, 4, 5, 6}`, `-1` on odd-weight slots `{1, 2, 3, 7}`. -/
def checkerboard : Fin 8 → K := ![1, -1, -1, -1, 1, 1, 1, -1]

/-- Determinant `ad - bc` of a `2 × 2` matrix encoded as `(a, b, c, d)`. -/
def gdet (g : K × K × K × K) : K := g.1 * g.2.2.2 - g.2.1 * g.2.2.1

/-- Classical adjugate `(d, -b, -c, a)` of a `2 × 2` matrix `(a, b, c, d)` (proportional to `γ⁻¹`). -/
def gadj (g : K × K × K × K) : K × K × K × K := (g.2.2.2, -g.2.1, -g.2.2.1, g.1)

/-- Vertex-wise cleared Möbius pullback of a multiaffine polynomial `P` by `μ : Fin 8 → GL₂(K)`:
replaces each `X_k` by `(a_k X_k + b_k)/(c_k X_k + d_k)` and clears denominators. -/
def cubePull (P : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K) :
    MvPolynomial (Fin 8) K :=
  ∑ S : Finset (Fin 8), C (P.coeff (squarefreeExponent S)) *
    (∏ k ∈ S, (C (μ k).1 * X k + C (μ k).2.1)) * ∏ k ∈ Sᶜ, (C (μ k).2.2.1 * X k + C (μ k).2.2.2)

/-- One elementary generator of the manuscript's **declared equivalence `∼_decl`**:
(1) nonzero scalar multiple, (2) pole-avoiding common Möbius pullback, (3) direction reversal
`ρ = Symmetry.gen 2` (`1 ↔ 3`, `4 ↔ 6`), or (4) admitted checkerboard twist on rules whose
negation is proportional to themselves. -/
def U0DeclStep (Q Q' : (Fin 8 → K) → K) : Prop :=
  MultiAffine Q ∧ MultiAffine Q' ∧
    ((∃ κ : K, κ ≠ 0 ∧ Q' = fun f ↦ κ * Q f) ∨
      (∃ a b c d : K, a * d - b * c ≠ 0 ∧ GaugeRelG a b c d (homog (A := K) Q) (homog (A := K) Q') ∧
        ∃ v, MobiusPoleWitness Q a c v) ∨
      (Q' = fun f ↦ Q (f ∘ Symmetry.gen 2)) ∨
      (Q' = twist checkerboard Q ∧ ∃ ε : K, ε ≠ 0 ∧ ∀ f, Q (fun j ↦ -f j) = ε * Q f))

/-- Declared equivalence `∼_decl` generated by `U0DeclStep`. -/
def U0DeclEquiv : ((Fin 8 → K) → K) → ((Fin 8 → K) → K) → Prop :=
  Relation.EqvGen U0DeclStep

/-- Bilinear discrete BKP / Miwa normal form `a X₀ X₇ + b(X₁ X₆ - X₂ X₅ + X₃ X₄)`. -/
def u0MiwaPoly (a b : K) : MvPolynomial (Fin 8) K :=
  C a * X 0 * X 7 + C b * X 1 * X 6 - C b * X 2 * X 5 + C b * X 3 * X 4

/-- Non-full-support face quadrics (excluded from `IrrRep.Valid` via `a.kind`). -/
def homFace (l : K) : Fin 9 → MvPolynomial (Fin 8) K :=
  ![X 1 * X 7 + C l * X 4 * X 5, X 4 * X 7 + C l * X 1 * X 5, X 5 * X 7 + C l * X 1 * X 4,
    X 2 * X 7 + C l * X 4 * X 6, X 4 * X 7 + C l * X 2 * X 6, X 6 * X 7 + C l * X 2 * X 4,
    X 3 * X 7 + C l * X 5 * X 6, X 5 * X 7 + C l * X 3 * X 6, X 6 * X 7 + C l * X 3 * X 5]

/-- Auxiliary face-index table for `faceCub` (excluded from `IrrRep.Valid`). -/
def sqIdx : Fin 3 → Fin 8 := ![1, 2, 3]

/-- Auxiliary 2-face vertex embeddings for `faceCub` (excluded from `IrrRep.Valid`). -/
def sqEmb : Fin 3 → Fin 4 → Fin 8 := ![![1, 4, 5, 7], ![2, 4, 6, 7], ![3, 5, 6, 7]]

/-- Non-full-support 2-face cubics (excluded from `IrrRep.Valid` via `a.kind`). -/
def faceCub (k : Fin 3) (r : Fin 4 → K) : MvPolynomial (Fin 8) K :=
  ∑ i, C (r i) * ∏ j ∈ Finset.univ.erase i, X (sqEmb k j)

/-- Affine rank-one normal form `A(s, p, q, r, c) = s · ℓ_{p,q,r} + c`. -/
def u0AffPoly (s p q r c : K) : MvPolynomial (Fin 8) K :=
  C s * (X 0 + C p * X 1 + C q * X 2 + C r * X 3 + C (p * q) * X 4 + C (p * r) * X 5 +
    C (q * r) * X 6 + C (p * q * r) * X 7) + C c

/-- Edge-quadric normal form `E(a, b, c) = (a X₀ + b X₂ + c)(b X₇ + a X₅ + c) - (a X₁ + b X₄ + c)(a X₃ + b X₆ + c)`. -/
def u0EdgeQuad (a b c : K) : MvPolynomial (Fin 8) K :=
  (C a * X 0 + C b * X 2 + C c) * (C b * X 7 + C a * X 5 + C c) -
    (C a * X 1 + C b * X 4 + C c) * (C a * X 3 + C b * X 6 + C c)

/-- Tag discriminating homogeneous normal-form families (`IrrRep.Valid` admits only `.miwa`, `.edge`, `.affine`). -/
inductive HomMobKind
  | miwa
  | edge
  | face
  | cubic
  | affine
  deriving DecidableEq

/-- Homogeneous normal-form parameter record (`face` and `cubic` are excluded by `IrrRep.Valid`). -/
inductive HomDeclRep (K : Type*)
  | miwa (r : K)
  | edge (r : K)
  | face (l : K) (i : Fin 9)
  | cubic (k : Fin 3) (r : Fin 4 → K)
  | affine (p q r : K)

/-- Polynomial associated to a `HomDeclRep`. -/
def homDeclPoly : HomDeclRep K → MvPolynomial (Fin 8) K
  | .miwa r => u0MiwaPoly 1 r
  | .edge r => u0EdgeQuad 1 r 0
  | .face l i => homFace l i
  | .cubic k r => faceCub k r
  | .affine p q r => u0AffPoly 1 p q r 0

/-- Parameter nondegeneracy condition for `HomDeclRep`. -/
def HomDeclRep.Valid : HomDeclRep K → Prop
  | .miwa r => r ≠ 0
  | .edge r => r ≠ 0
  | .face l _ => l ≠ 0
  | .cubic _ r => (∀ i, r i ≠ 0) ∧ r 0 * r 3 = r 1 * r 2
  | .affine p q r => p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0

/-- Extracts the `HomMobKind` tag of a `HomDeclRep`. -/
def HomDeclRep.kind : HomDeclRep K → HomMobKind
  | .miwa _ => .miwa
  | .edge _ => .edge
  | .face _ _ => .face
  | .cubic _ _ => .cubic
  | .affine _ _ _ => .affine

namespace QuarticBinomials

/-- Enumeration of all `C(7, 3) = 35` 4-element subsets of `{0..7}` containing top vertex `7`. -/
def support : Fin 35 → Finset (Fin 8) :=
  ![{0, 1, 2, 7}, {0, 1, 3, 7}, {0, 1, 4, 7}, {0, 1, 5, 7}, {0, 1, 6, 7},
    {0, 2, 3, 7}, {0, 2, 4, 7}, {0, 2, 5, 7}, {0, 2, 6, 7}, {0, 3, 4, 7},
    {0, 3, 5, 7}, {0, 3, 6, 7}, {0, 4, 5, 7}, {0, 4, 6, 7}, {0, 5, 6, 7},
    {1, 2, 3, 7}, {1, 2, 4, 7}, {1, 2, 5, 7}, {1, 2, 6, 7}, {1, 3, 4, 7},
    {1, 3, 5, 7}, {1, 3, 6, 7}, {1, 4, 5, 7}, {1, 4, 6, 7}, {1, 5, 6, 7},
    {2, 3, 4, 7}, {2, 3, 5, 7}, {2, 3, 6, 7}, {2, 4, 5, 7}, {2, 4, 6, 7},
    {2, 5, 6, 7}, {3, 4, 5, 7}, {3, 4, 6, 7}, {3, 5, 6, 7}, {4, 5, 6, 7}]

/-- Complementary 4-element subset `{0..7} \ support i` for each `i : Fin 35`. -/
def complement : Fin 35 → Finset (Fin 8) :=
  ![{3, 4, 5, 6}, {2, 4, 5, 6}, {2, 3, 5, 6}, {2, 3, 4, 6}, {2, 3, 4, 5},
    {1, 4, 5, 6}, {1, 3, 5, 6}, {1, 3, 4, 6}, {1, 3, 4, 5}, {1, 2, 5, 6},
    {1, 2, 4, 6}, {1, 2, 4, 5}, {1, 2, 3, 6}, {1, 2, 3, 5}, {1, 2, 3, 4},
    {0, 4, 5, 6}, {0, 3, 5, 6}, {0, 3, 4, 6}, {0, 3, 4, 5}, {0, 2, 5, 6},
    {0, 2, 4, 6}, {0, 2, 4, 5}, {0, 2, 3, 6}, {0, 2, 3, 5}, {0, 2, 3, 4},
    {0, 1, 5, 6}, {0, 1, 4, 6}, {0, 1, 4, 5}, {0, 1, 3, 6}, {0, 1, 3, 5},
    {0, 1, 3, 4}, {0, 1, 2, 6}, {0, 1, 2, 5}, {0, 1, 2, 4}, {0, 1, 2, 3}]

/-- Indices in `support` of the exact 7 agreeing quartic binomial supports in Theorem 1.2:
`4 → {0,1,6,7}`, `7 → {0,2,5,7}`, `9 → {0,3,4,7}`, `15 → {1,2,3,7}`,
`22 → {1,4,5,7}`, `29 → {2,4,6,7}`, `33 → {3,5,6,7}`. -/
def agreeingIndices : Finset (Fin 35) := {4, 7, 9, 15, 22, 29, 33}

/-- Complementary quartic binomial `B_A(κ) = ∏_{j ∈ A} X_j - κ ∏_{j ∉ A} X_j`. -/
def binomialPoly (i : Fin 35) (κ : K) : MvPolynomial (Fin 8) K :=
  (∏ j ∈ support i, X j) - C κ * ∏ j ∈ complement i, X j

end QuarticBinomials

namespace ConfluentSBKP

open Symmetry

/-- Cubic perturbation terms of the confluent `sBKP_c` pencil (vanish at `c = 0`, used in `sBKPγ`). -/
def q3Terms : List (Finset (Fin 8) × ℤ) :=
  [({0, 1, 4}, -1), ({0, 2, 4}, 1), ({1, 3, 4}, -1), ({2, 3, 4}, 1),
    ({0, 1, 5}, 1), ({1, 2, 5}, 1), ({0, 3, 5}, -1), ({2, 3, 5}, -1),
    ({2, 4, 5}, -1), ({3, 4, 5}, 1), ({0, 2, 6}, -1), ({1, 2, 6}, -1),
    ({0, 3, 6}, 1), ({1, 3, 6}, 1), ({1, 4, 6}, 1), ({3, 4, 6}, -1),
    ({1, 5, 6}, -1), ({2, 5, 6}, 1), ({1, 4, 7}, 1), ({2, 4, 7}, -1),
    ({1, 5, 7}, -1), ({3, 5, 7}, 1), ({2, 6, 7}, 1), ({3, 6, 7}, -1)]

/-- Quadratic perturbation terms of the confluent `sBKP_c` pencil (vanish at `c = 0`). -/
def q2Terms : List (Finset (Fin 8) × ℤ) :=
  [({1, 4}, 1), ({2, 4}, -1), ({1, 5}, -1), ({3, 5}, 1), ({2, 6}, 1), ({3, 6}, -1)]

/-- Coefficient table of `sBKP_c`; at `c = 0`, `coeffC 0` is the 24-term base Schwarzian BKP quartic `bkpTerms`. -/
def coeffC (c : K) : Coefficients (Fin 8) K := fun S ↦
  (ofList bkpTerms S : K) + c * (ofList q3Terms S : K) + c ^ 2 * (ofList q2Terms S : K)

/-- Confluent `sBKP_c` polynomial; `sBKPc 0` is the base discrete Schwarzian BKP polynomial `sBKP`. -/
def sBKPc (c : K) : MvPolynomial (Fin 8) K := polynomial (coeffC c)

end ConfluentSBKP

namespace O2ListLevelTwist

open ConfluentSBKP

/-- Level-twist vertex map placing `adj(γ)` (proportional to `γ⁻¹`) at vertex `0`, `γ` at vertex `7`,
and the identity `(1, 0, 0, 1)` on the six intermediate vertices `1..6`. -/
def ltMu (γ : K × K × K × K) : Fin 8 → K × K × K × K :=
  ![gadj γ, (1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), γ]

/-- Level-twisted Schwarzian BKP polynomial `sBKP^γ` (`γ ∈ GL₂(K)`), obtained by pulling back
`sBKP = sBKPc 0` along `ltMu γ` (clearing denominators in `cr(X₁, X₃, X₂, γ X₇) = cr(γ⁻¹ X₀, X₅, X₄, X₆)`). -/
def sBKPγ (γ : K × K × K × K) : MvPolynomial (Fin 8) K := cubePull (sBKPc 0) (ltMu γ)

end O2ListLevelTwist

/-- Representative tags for the seven irreducible full-support normal-form families of Theorem 1.2:
homogeneous affine/Miwa/edge (`.hom`), essential inhomogeneous affine (`.ess`), exceptional edge
quadric (`.excEdge`), seven agreeing quartic binomials (`.binom`), and level-twisted `sBKP^γ` (`.sbkp`). -/
inductive IrrRep (K : Type*)
  | hom (a : HomDeclRep K)
  | ess (p q r : K)
  | excEdge
  | binom (i : Fin 35) (κ : K)
  | sbkp (γ : K × K × K × K)

/-- Explicit multiaffine normal-form polynomial for each `IrrRep` constructor. -/
def irrPoly : IrrRep K → MvPolynomial (Fin 8) K
  | .hom a => homDeclPoly a
  | .ess p q r => u0AffPoly 1 p q r 1
  | .excEdge => u0EdgeQuad 1 (-1) 1
  | .binom i κ => QuarticBinomials.binomialPoly i κ
  | .sbkp γ => O2ListLevelTwist.sBKPγ γ

/-- Parameter validity predicate selecting the exact seven irreducible full-support families of
Theorem 1.2 (excluding non-full-support `.face` and `.cubic` constructors of `HomDeclRep`). -/
def IrrRep.Valid : IrrRep K → Prop
  | .hom a => a.Valid ∧ (a.kind = .miwa ∨ a.kind = .edge ∨ a.kind = .affine)
  | .ess p q r => p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ (1 + p) * (1 + q) * (1 + r) = 0
  | .excEdge => True
  | .binom i κ => i ∈ QuarticBinomials.agreeingIndices ∧ κ ≠ 0
  | .sbkp γ => gdet γ ≠ 0

/-- Membership of `R` in the seven-family declared-equivalence list of Theorem 1.2. -/
def IrrClass (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ a : IrrRep K, a.Valid ∧ U0DeclEquiv (evalP R) (evalP (irrPoly a))

end Core

end

end O2Challenge

@[expose] public section

namespace O2Challenge

open MvPolynomial

variable {K : Type*} [Field K]

/-- **Manuscript Theorem 1.2 (`thm:irr-class`), coverage (completeness) direction:**
Over any algebraically closed field `K` of characteristic zero, every irreducible, full-support,
multiaffine 3D cube polynomial `R ∈ K[X₀,…,X₇]` satisfying four-cube generic agreement
(`GenericAgree (evalP R)`) is declared-equivalent (`U0DeclEquiv`) to a valid representative in
the seven-family list `IrrRep` (homogeneous/essential affine, discrete BKP/Miwa, generic/exceptional
edge quadrics, the seven agreeing quartic binomials, or level-twisted Schwarzian BKP `sBKP^γ`).
(The converse/soundness direction, family separation, and full-space Theorem 1.1 live in
`O2MainProof.o2_main_decl` in the surrounding Lean 4 library outside `comparator.json`.) -/
theorem o2_irrClass_unconditional [IsAlgClosed K] [CharZero K] :
    ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → IrrClass R := by
  sorry


end O2Challenge
