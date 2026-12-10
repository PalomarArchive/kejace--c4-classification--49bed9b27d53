import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Logic.Relation

/-!
# Comparator challenge: Problem O2 (Unconditional Classification of Irreducible 3D Cube Rules)

Trusted statement of `o2_irrClass_unconditional` importing ONLY Mathlib,
judged by `lake comparator` (Lean + NanoDa + `con-ron`) against `Solution.lean`.
-/

namespace IntegrableSystems

namespace Multiaffine

abbrev Coefficients (Site K : Type*) := Finset Site → K

noncomputable def polynomial {Site K : Type*} [Fintype Site] [CommSemiring K]
    (c : Coefficients Site K) : MvPolynomial Site K :=
  ∑ s : Finset Site, MvPolynomial.C (c s) * ∏ v ∈ s, MvPolynomial.X v

noncomputable def squarefreeExponent {Site : Type*} [DecidableEq Site]
    (s : Finset Site) : Site →₀ ℕ :=
  Finsupp.indicator s (fun _ _ ↦ 1)

end Multiaffine

namespace CubeType

open Function MvPolynomial

noncomputable section

section Core

variable {K : Type*} [Field K]

def MultiAffine (Q : (Fin 8 → K) → K) : Prop :=
  ∀ (f : Fin 8 → K) (i : Fin 8) (y : K),
    Q (update f i y) = Q (update f i 0) + y * (Q (update f i 1) - Q (update f i 0))

def slope (Q : (Fin 8 → K) → K) (f : Fin 8 → K) : K :=
  Q (update f 7 1) - Q (update f 7 0)

def solve (Q : (Fin 8 → K) → K) (f : Fin 8 → K) : K :=
  -Q (update f 7 0) / slope Q f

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

def GaugeRelG {A : Type*} [CommRing A] (a b c d : A)
    (H H' : (Fin 8 → A) → (Fin 8 → A) → A) : Prop :=
  ∀ n e : Fin 8 → A, H' n e = H (fun i ↦ a * n i + b * e i) (fun i ↦ c * n i + d * e i)

def boolVec (S : Finset (Fin 8)) : Fin 8 → K := fun j ↦ if j ∈ S then 1 else 0

def homog {A : Type*} [CommRing A] [Algebra K A] (Q : (Fin 8 → K) → K) (n d : Fin 8 → A) : A :=
  ∑ S : Finset (Fin 8), algebraMap K A (Q (boolVec S)) * ((∏ j ∈ S, n j) * ∏ j ∈ Sᶜ, (d j - n j))

def initialOfCoords {L : Type*} (z : Fin 11 → L) : Initial L :=
  ⟨z 0, z 1, z 2, z 3, z 4, z 5, z 6, z 7, z 8, z 9, z 10⟩

def GenericAgree (Q : (Fin 8 → K) → K) : Prop :=
  ∃ g : MvPolynomial (Fin 11) K, g ≠ 0 ∧ ∀ z : Fin 11 → K, eval z g ≠ 0 →
    (initialOfCoords z).EightSlopeRegular Q ∧ (initialOfCoords z).Agree Q

def PolyMA (P : MvPolynomial (Fin 8) K) : Prop :=
  ∀ v, P.degreeOf v ≤ 1

def evalP (P : MvPolynomial (Fin 8) K) : (Fin 8 → K) → K :=
  fun f ↦ eval f P

namespace Symmetry

def genFun : Fin 3 → Fin 8 → Fin 8 :=
  ![![1, 0, 4, 5, 2, 3, 7, 6], ![0, 2, 1, 3, 4, 6, 5, 7], ![0, 3, 2, 1, 6, 5, 4, 7]]

theorem genFun_genFun : ∀ i j, genFun i (genFun i j) = j := by decide

def gen (i : Fin 3) : Equiv.Perm (Fin 8) :=
  ⟨genFun i, genFun i, genFun_genFun i, genFun_genFun i⟩

def ofList (L : List (Finset (Fin 8) × ℤ)) (S : Finset (Fin 8)) : ℤ :=
  (L.map fun p ↦ if p.1 = S then p.2 else 0).sum

def bkpTerms : List (Finset (Fin 8) × ℤ) :=
  [({0, 1, 3, 4}, 1), ({0, 2, 3, 4}, -1), ({0, 1, 2, 5}, -1), ({0, 2, 3, 5}, 1),
    ({1, 2, 4, 5}, 1), ({1, 3, 4, 5}, -1), ({0, 1, 2, 6}, 1), ({0, 1, 3, 6}, -1),
    ({1, 2, 4, 6}, -1), ({2, 3, 4, 6}, 1), ({1, 3, 5, 6}, 1), ({2, 3, 5, 6}, -1),
    ({0, 1, 4, 7}, -1), ({0, 2, 4, 7}, 1), ({0, 1, 5, 7}, 1), ({0, 3, 5, 7}, -1),
    ({2, 4, 5, 7}, -1), ({3, 4, 5, 7}, 1), ({0, 2, 6, 7}, -1), ({0, 3, 6, 7}, 1),
    ({1, 4, 6, 7}, 1), ({3, 4, 6, 7}, -1), ({1, 5, 6, 7}, -1), ({2, 5, 6, 7}, 1)]

end Symmetry

def MobiusPoleWitness (Q : (Fin 8 → K) → K) (a c : K) (v : Initial K) : Prop :=
  v.EightSlopeRegular Q ∧ ∀ x ∈ v.poleValues Q, a - c * x ≠ 0

def twist (χ : Fin 8 → K) (Q : (Fin 8 → K) → K) (f : Fin 8 → K) : K := Q fun j ↦ χ j * f j

def checkerboard : Fin 8 → K := ![1, -1, -1, -1, 1, 1, 1, -1]

def gdet (g : K × K × K × K) : K := g.1 * g.2.2.2 - g.2.1 * g.2.2.1

def gadj (g : K × K × K × K) : K × K × K × K := (g.2.2.2, -g.2.1, -g.2.2.1, g.1)

def cubePull (P : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K) :
    MvPolynomial (Fin 8) K :=
  ∑ S : Finset (Fin 8), C (P.coeff (Multiaffine.squarefreeExponent S)) *
    (∏ k ∈ S, (C (μ k).1 * X k + C (μ k).2.1)) * ∏ k ∈ Sᶜ, (C (μ k).2.2.1 * X k + C (μ k).2.2.2)

def U0DeclStep (Q Q' : (Fin 8 → K) → K) : Prop :=
  MultiAffine Q ∧ MultiAffine Q' ∧
    ((∃ κ : K, κ ≠ 0 ∧ Q' = fun f ↦ κ * Q f) ∨
      (∃ a b c d : K, a * d - b * c ≠ 0 ∧ GaugeRelG a b c d (homog (A := K) Q) (homog (A := K) Q') ∧
        ∃ v, MobiusPoleWitness Q a c v) ∨
      (Q' = fun f ↦ Q (f ∘ Symmetry.gen 2)) ∨
      (Q' = twist checkerboard Q ∧ ∃ ε : K, ε ≠ 0 ∧ ∀ f, Q (fun j ↦ -f j) = ε * Q f))

def U0DeclEquiv : ((Fin 8 → K) → K) → ((Fin 8 → K) → K) → Prop :=
  Relation.EqvGen U0DeclStep

def u0MiwaPoly (a b : K) : MvPolynomial (Fin 8) K :=
  C a * X 0 * X 7 + C b * X 1 * X 6 - C b * X 2 * X 5 + C b * X 3 * X 4

def homFace (l : K) : Fin 9 → MvPolynomial (Fin 8) K :=
  ![X 1 * X 7 + C l * X 4 * X 5, X 4 * X 7 + C l * X 1 * X 5, X 5 * X 7 + C l * X 1 * X 4,
    X 2 * X 7 + C l * X 4 * X 6, X 4 * X 7 + C l * X 2 * X 6, X 6 * X 7 + C l * X 2 * X 4,
    X 3 * X 7 + C l * X 5 * X 6, X 5 * X 7 + C l * X 3 * X 6, X 6 * X 7 + C l * X 3 * X 5]

def sqIdx : Fin 3 → Fin 8 := ![1, 2, 3]

def sqEmb : Fin 3 → Fin 4 → Fin 8 := ![![1, 4, 5, 7], ![2, 4, 6, 7], ![3, 5, 6, 7]]

def faceCub (k : Fin 3) (r : Fin 4 → K) : MvPolynomial (Fin 8) K :=
  ∑ i, C (r i) * ∏ j ∈ Finset.univ.erase i, X (sqEmb k j)

def u0AffPoly (s p q r c : K) : MvPolynomial (Fin 8) K :=
  C s * (X 0 + C p * X 1 + C q * X 2 + C r * X 3 + C (p * q) * X 4 + C (p * r) * X 5 +
    C (q * r) * X 6 + C (p * q * r) * X 7) + C c

def u0EdgeQuad (a b c : K) : MvPolynomial (Fin 8) K :=
  (C a * X 0 + C b * X 2 + C c) * (C b * X 7 + C a * X 5 + C c) -
    (C a * X 1 + C b * X 4 + C c) * (C a * X 3 + C b * X 6 + C c)

inductive HomMobKind
  | miwa
  | edge
  | face
  | cubic
  | affine
  deriving DecidableEq

inductive HomDeclRep (K : Type*)
  | miwa (r : K)
  | edge (r : K)
  | face (l : K) (i : Fin 9)
  | cubic (k : Fin 3) (r : Fin 4 → K)
  | affine (p q r : K)

def homDeclPoly : HomDeclRep K → MvPolynomial (Fin 8) K
  | .miwa r => u0MiwaPoly 1 r
  | .edge r => u0EdgeQuad 1 r 0
  | .face l i => homFace l i
  | .cubic k r => faceCub k r
  | .affine p q r => u0AffPoly 1 p q r 0

def HomDeclRep.Valid : HomDeclRep K → Prop
  | .miwa r => r ≠ 0
  | .edge r => r ≠ 0
  | .face l _ => l ≠ 0
  | .cubic _ r => (∀ i, r i ≠ 0) ∧ r 0 * r 3 = r 1 * r 2
  | .affine p q r => p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0

def HomDeclRep.kind : HomDeclRep K → HomMobKind
  | .miwa _ => .miwa
  | .edge _ => .edge
  | .face _ _ => .face
  | .cubic _ _ => .cubic
  | .affine _ _ _ => .affine

namespace QuarticBinomials

def support : Fin 35 → Finset (Fin 8) :=
  ![{0, 1, 2, 7}, {0, 1, 3, 7}, {0, 1, 4, 7}, {0, 1, 5, 7}, {0, 1, 6, 7},
    {0, 2, 3, 7}, {0, 2, 4, 7}, {0, 2, 5, 7}, {0, 2, 6, 7}, {0, 3, 4, 7},
    {0, 3, 5, 7}, {0, 3, 6, 7}, {0, 4, 5, 7}, {0, 4, 6, 7}, {0, 5, 6, 7},
    {1, 2, 3, 7}, {1, 2, 4, 7}, {1, 2, 5, 7}, {1, 2, 6, 7}, {1, 3, 4, 7},
    {1, 3, 5, 7}, {1, 3, 6, 7}, {1, 4, 5, 7}, {1, 4, 6, 7}, {1, 5, 6, 7},
    {2, 3, 4, 7}, {2, 3, 5, 7}, {2, 3, 6, 7}, {2, 4, 5, 7}, {2, 4, 6, 7},
    {2, 5, 6, 7}, {3, 4, 5, 7}, {3, 4, 6, 7}, {3, 5, 6, 7}, {4, 5, 6, 7}]

def complement : Fin 35 → Finset (Fin 8) :=
  ![{3, 4, 5, 6}, {2, 4, 5, 6}, {2, 3, 5, 6}, {2, 3, 4, 6}, {2, 3, 4, 5},
    {1, 4, 5, 6}, {1, 3, 5, 6}, {1, 3, 4, 6}, {1, 3, 4, 5}, {1, 2, 5, 6},
    {1, 2, 4, 6}, {1, 2, 4, 5}, {1, 2, 3, 6}, {1, 2, 3, 5}, {1, 2, 3, 4},
    {0, 4, 5, 6}, {0, 3, 5, 6}, {0, 3, 4, 6}, {0, 3, 4, 5}, {0, 2, 5, 6},
    {0, 2, 4, 6}, {0, 2, 4, 5}, {0, 2, 3, 6}, {0, 2, 3, 5}, {0, 2, 3, 4},
    {0, 1, 5, 6}, {0, 1, 4, 6}, {0, 1, 4, 5}, {0, 1, 3, 6}, {0, 1, 3, 5},
    {0, 1, 3, 4}, {0, 1, 2, 6}, {0, 1, 2, 5}, {0, 1, 2, 4}, {0, 1, 2, 3}]

def agreeingIndices : Finset (Fin 35) := {4, 7, 9, 15, 22, 29, 33}

def binomialPoly (i : Fin 35) (κ : K) : MvPolynomial (Fin 8) K :=
  (∏ j ∈ support i, X j) - C κ * ∏ j ∈ complement i, X j

end QuarticBinomials

namespace ConfluentSBKP

open Symmetry Multiaffine

def q3Terms : List (Finset (Fin 8) × ℤ) :=
  [({0, 1, 4}, -1), ({0, 2, 4}, 1), ({1, 3, 4}, -1), ({2, 3, 4}, 1),
    ({0, 1, 5}, 1), ({1, 2, 5}, 1), ({0, 3, 5}, -1), ({2, 3, 5}, -1),
    ({2, 4, 5}, -1), ({3, 4, 5}, 1), ({0, 2, 6}, -1), ({1, 2, 6}, -1),
    ({0, 3, 6}, 1), ({1, 3, 6}, 1), ({1, 4, 6}, 1), ({3, 4, 6}, -1),
    ({1, 5, 6}, -1), ({2, 5, 6}, 1), ({1, 4, 7}, 1), ({2, 4, 7}, -1),
    ({1, 5, 7}, -1), ({3, 5, 7}, 1), ({2, 6, 7}, 1), ({3, 6, 7}, -1)]

def q2Terms : List (Finset (Fin 8) × ℤ) :=
  [({1, 4}, 1), ({2, 4}, -1), ({1, 5}, -1), ({3, 5}, 1), ({2, 6}, 1), ({3, 6}, -1)]

def coeffC (c : K) : Coefficients (Fin 8) K := fun S ↦
  (ofList bkpTerms S : K) + c * (ofList q3Terms S : K) + c ^ 2 * (ofList q2Terms S : K)

def sBKPc (c : K) : MvPolynomial (Fin 8) K := Multiaffine.polynomial (coeffC c)

end ConfluentSBKP

namespace O2ListLevelTwist

open ConfluentSBKP

def ltMu (γ : K × K × K × K) : Fin 8 → K × K × K × K :=
  ![gadj γ, (1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), γ]

def sBKPγ (γ : K × K × K × K) : MvPolynomial (Fin 8) K := cubePull (sBKPc 0) (ltMu γ)

end O2ListLevelTwist

namespace O2SepIrr

open QuarticBinomials O2ListLevelTwist

inductive IrrRep (K : Type*)
  | hom (a : HomDeclRep K)
  | ess (p q r : K)
  | excEdge
  | binom (i : Fin 35) (κ : K)
  | sbkp (γ : K × K × K × K)

def irrPoly : IrrRep K → MvPolynomial (Fin 8) K
  | .hom a => homDeclPoly a
  | .ess p q r => u0AffPoly 1 p q r 1
  | .excEdge => u0EdgeQuad 1 (-1) 1
  | .binom i κ => binomialPoly i κ
  | .sbkp γ => sBKPγ γ

def IrrRep.Valid : IrrRep K → Prop
  | .hom a => a.Valid ∧ (a.kind = .miwa ∨ a.kind = .edge ∨ a.kind = .affine)
  | .ess p q r => p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ (1 + p) * (1 + q) * (1 + r) = 0
  | .excEdge => True
  | .binom i κ => i ∈ agreeingIndices ∧ κ ≠ 0
  | .sbkp γ => gdet γ ≠ 0

end O2SepIrr

namespace O2Thm5Statement

open O2SepIrr

def IrrClass (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ a : IrrRep K, a.Valid ∧ U0DeclEquiv (evalP R) (evalP (irrPoly a))

end O2Thm5Statement

end Core

namespace O2MainProof

open O2Thm5Statement

variable {K : Type*} [Field K]

theorem o2_irrClass_unconditional [IsAlgClosed K] [CharZero K] :
    ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → IrrClass R := by
  sorry

end O2MainProof

end

end CubeType

end IntegrableSystems
