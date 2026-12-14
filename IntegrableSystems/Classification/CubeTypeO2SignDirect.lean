module

public import IntegrableSystems.Classification.CubeTypeO2Thm12PairCases
import IntegrableSystems.Classification.CubeTypeO2Thm12PairSign
import Mathlib.Tactic

/-!
# Exact finite obstruction calculations for the O2 sign frames

Masks in a pair form use the lower/upper offset 256. Masks in a functional are
four-cube vertices, not local slots. All coefficient calculations specialize to
the variables appearing in the requested monomial before multiplying.

The finite calculations below concern the linear solution and its first
variation. Connecting these calculations to the nonlinear `PairTower` Taylor
identities and proving that the displayed kernels span are separate obligations.
This partial module does not yet prove `Thm12PairC`, `Thm12PairD`, or `Thm12PairE`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2SignDirect

open TropicalCross JetCert

/-- The four integer sign frames of Astra 6.3, Appendix C. -/
inductive SignFrame where
  | cPlus | cMinus | d | e
  deriving DecidableEq, Repr

/-- Multipliers of the three adjacent residuals. -/
def multipliers : SignFrame → List ℤ
  | .cPlus => [-1, 1, 1]
  | .cMinus => [-1, -1, 1]
  | .d => [-1, 1, -1]
  | .e => [-1, -1, -1]

/-- Local first jet, in the order `000,100,010,001,110,101,011,111`. -/
def signs : SignFrame → List ℤ
  | .cPlus => [-1, 1, -1, -1, 1, 1, -1, 1]
  | .cMinus => [1, -1, -1, 1, 1, -1, -1, 1]
  | .d => [1, -1, 1, -1, -1, 1, -1, 1]
  | .e => [-1, 1, 1, 1, -1, -1, -1, 1]

/-- Facets, with the same local slot ordering as `segreVec`. -/
def facet (upper : Bool) (i : ℕ) : List ℕ :=
  if upper then
    match i with
    | 0 => [1, 3, 5, 9, 7, 11, 13, 15]
    | 1 => [2, 3, 6, 10, 7, 11, 14, 15]
    | 2 => [4, 5, 6, 12, 7, 13, 14, 15]
    | _ => [8, 9, 10, 12, 11, 13, 14, 15]
  else
    match i with
    | 0 => [0, 2, 4, 8, 6, 10, 12, 14]
    | 1 => [0, 1, 4, 8, 5, 9, 12, 13]
    | 2 => [0, 1, 2, 8, 3, 9, 10, 11]
    | _ => [0, 1, 2, 4, 3, 5, 6, 7]

/-- Sparse integer pairs: `(local mask + 256 * side, coefficient)`. -/
abbrev PairForm := List (ℕ × ℤ)

/-- Scaling with an explicit zero shortcut. -/
def scale (a : ℤ) (p : FPoly) : FPoly :=
  if a = 0 then [] else pscale (a, []) p

/-- Product in the sound sparse arithmetic of `JetCert`. -/
def product (ps : List FPoly) : FPoly := ps.foldr pmul [(1, [])]

/-- Local slots of a coefficient mask. -/
def slots (m : ℕ) : List ℕ := (List.range 8).filter fun j ↦ m.testBit j

/-- The initial coordinates retained for one coefficient extraction. -/
def initial (active : List ℕ) (m : ℕ) : FPoly :=
  if m ∈ active then FPoly.var m else []

/-- Solve a lower linear facet for its triple coordinate. -/
def linearTriple (s : SignFrame) (active : List ℕ) (i : ℕ) : FPoly :=
  FPoly.neg (psum 8 ((List.range 7).map fun j ↦
    scale ((signs s).getD j 0) (initial active ((facet false i).getD j 0))))

/-- The four triples, with all other coordinates still initial. -/
def linearBelowTop (s : SignFrame) (active : List ℕ) : ℕ → FPoly
  | 14 => linearTriple s active 0
  | 13 => linearTriple s active 1
  | 11 => linearTriple s active 2
  | 7 => linearTriple s active 3
  | m => initial active m

/-- The linear solution with its top solved from upper facet zero. -/
def linearSolution (s : SignFrame) (active : List ℕ) (m : ℕ) : FPoly :=
  if m = 15 then
    FPoly.neg (psum 8 ((List.range 7).map fun j ↦
      scale ((signs s).getD j 0) (linearBelowTop s active ((facet true 0).getD j 0))))
  else linearBelowTop s active m

/-- Evaluate a pair on a facet of a specified four-cube array. -/
def formAt (F : PairForm) (X : ℕ → FPoly) (upper : Bool) (i : ℕ) : FPoly :=
  psum 8 (F.filterMap fun t ↦
    if (t.1 / 256 == 1) == upper then
      some (scale t.2 (product ((slots (t.1 % 256)).map fun j ↦
        X ((facet upper i).getD j 0))))
    else none)

/-- Directional derivative, computed by the product rule on each support. -/
def derivativeAt (F : PairForm) (X Y : ℕ → FPoly) (upper : Bool) (i : ℕ) : FPoly :=
  psum 8 (F.filterMap fun t ↦
    if (t.1 / 256 == 1) == upper then
      some (scale t.2 (psum 8 ((slots (t.1 % 256)).map fun j ↦
        pmul (Y ((facet upper i).getD j 0))
          (product (((slots (t.1 % 256)).filter (· != j)).map fun k ↦
            X ((facet upper i).getD k 0))))))
    else none)

/-- First variation of a lower triple with the initial coordinates held fixed. -/
def lowerCorrection (F : PairForm) (X : ℕ → FPoly) (i : ℕ) : FPoly :=
  FPoly.neg (formAt F X false i)

/-- First variation `Y_F`, including the top. -/
def correction (s : SignFrame) (F : PairForm) (X : ℕ → FPoly) : ℕ → FPoly
  | 14 => lowerCorrection F X 0
  | 13 => lowerCorrection F X 1
  | 11 => lowerCorrection F X 2
  | 7 => lowerCorrection F X 3
  | 15 => FPoly.neg (padd (formAt F X true 0)
      (psum 8 ((List.range 3).map fun j ↦
        scale ((multipliers s).getD j 0) (lowerCorrection F X (j + 1)))))
  | _ => []

/-- Adjacent residual, including the lower-facet correction. -/
def delta (s : SignFrame) (d : Bool → ℕ → FPoly) (i : ℕ) : FPoly :=
  padd (padd (d true i) (FPoly.neg (d true (i + 1))))
    (scale ((multipliers s).getD i 0)
      (padd (d false i) (FPoly.neg (d false (i + 1)))))

/-- Linearized consistency on the linear solution. -/
def linearResidual (s : SignFrame) (F : PairForm) (active : List ℕ) (i : ℕ) : FPoly :=
  delta s (formAt F (linearSolution s active)) i

/-- Astra's ordered bilinear obstruction `B(F,G)`. -/
def obstruction (s : SignFrame) (F G : PairForm) (active : List ℕ) (i : ℕ) : FPoly :=
  let X := linearSolution s active
  delta s (derivativeAt F X (correction s G X)) i

/-- Total exponent of one variable in a sparse monomial. -/
def monoDegree (m : FMono) (j : ℕ) : ℕ :=
  (m.map fun t ↦ if t.1 = j then t.2 else 0).sum

/-- Compare exponent vectors without requiring canonical monomial lists. -/
def matchesExponent (m : FMono) (mon : List ℕ) : Bool :=
  (m.map Prod.fst ++ mon).all fun j ↦ monoDegree m j == mon.count j

/-- Semantic exponent vector used to interpret a sparse monomial. -/
noncomputable def monoExponent (m : FMono) : ℕ →₀ ℕ :=
  m.foldr (fun t e ↦ Finsupp.single t.1 t.2 + e) 0

/-- Coefficient extraction, also valid for unnormalized sparse expressions. -/
def coefficient (p : FPoly) (mon : List ℕ) : ℤ :=
  (p.filterMap fun t ↦ if matchesExponent t.2 mon then some t.1 else none).sum

/-- An integer combination of adjacent residual coefficients. -/
abbrev Functional := List (ℤ × ℕ × List ℕ)

/-- Apply a functional after specializing to the variables of each monomial. -/
def extractLinear (s : SignFrame) (f : Functional) (F : PairForm) : ℤ :=
  (f.map fun t ↦ t.1 * coefficient (linearResidual s F t.2.2 t.2.1) t.2.2).sum

/-- Apply a functional to `B`, or to its symmetrization. -/
def extractObstruction (s : SignFrame) (f : Functional) (F G : PairForm)
    (mixed : Bool) : ℤ :=
  (f.map fun t ↦ t.1 * (coefficient (obstruction s F G t.2.2 t.2.1) t.2.2 +
    if mixed then coefficient (obstruction s G F t.2.2 t.2.1) t.2.2 else 0)).sum

/-- Column order of a pure quadratic expression in the kernel parameters. -/
def quadraticColumns (s : SignFrame) (f : Functional) (H : List PairForm) : List ℤ :=
  (List.range H.length).flatMap fun i ↦
    ((List.range H.length).filter (i ≤ ·)).map fun j ↦
      extractObstruction s f (H.getD i []) (H.getD j []) (i != j)

/-- Column order of a mixed obstruction: quadratic parameter first, then cubic. -/
def mixedColumns (s : SignFrame) (f : Functional) (H W : List PairForm) : List ℤ :=
  H.flatMap fun h ↦ W.map fun w ↦ extractObstruction s f h w true

/-- The five coefficient gauges in each sign frame. -/
def gaugeMasks : SignFrame → List ℕ
  | .cPlus | .d => [3, 5, 17, 129, 385]
  | .cMinus => [3, 9, 17, 129, 385]
  | .e => [3, 17, 6, 130, 385]

/-- Normalizing coordinates for the quadratic kernel. -/
def quadraticFree : SignFrame → List ℕ
  | .cPlus | .cMinus => []
  | .d => [33, 66]
  | .e => [5, 9, 18, 65, 33, 129]

/-- Normalizing coordinates for the cubic kernel. -/
def cubicFree : SignFrame → List ℕ
  | .e => [7, 19]
  | _ => [7]

/-- Exact integral normalized degree-2 vectors from Appendix C. -/
def quadraticBasis : SignFrame → List PairForm
  | .cPlus => []
  | .cMinus => []
  | .d => [
      [(10, -1), (33, 1), (80, -1), (132, 1), (266, -1), (289, 1), (336, -1), (388, 1)],
      [(24, 1), (36, -1), (66, 1), (130, -1), (132, 1), (136, -1), (144, -1), (160, 1), (192, -1),
        (273, 1), (274, -1), (276, 1), (289, 1), (290, -1), (296, -1), (321, 1), (324, 1), (328,
        -1), (336, -2), (386, -1), (388, 1), (392, -1), (416, 2)]]
  | .e => [
      [(5, 1), (10, 2), (20, -1), (24, -1), (34, -1), (36, 1), (40, -1), (48, -1), (66, -1), (68,
        -1), (80, 1), (96, -1), (144, 1), (160, 2), (192, 1), (261, 1), (262, -1), (266, 1), (268,
        -1), (273, 2), (274, -1), (276, -2), (280, -2), (289, 2), (290, -2), (296, -2), (304, 2),
        (321, 2), (322, -2), (324, -2), (328, -1), (336, 4), (352, 2), (386, -1), (388, -1), (392,
        -1), (416, 1)],
      [(9, 1), (10, -2), (12, -2), (24, 2), (34, 1), (68, 1), (96, 2), (144, -1), (160, -2), (192,
        -2), (265, 1), (266, -2), (268, -2), (273, -2), (274, 2), (276, 2), (280, 4), (289, -2),
        (290, 3), (292, 2), (296, 2), (304, -4), (321, -2), (322, 2), (324, 3), (328, 2), (336, -4),
        (352, -2), (400, 1)],
      [(18, 1), (20, 1), (24, -1), (34, 1), (36, -1), (40, 1), (48, 1), (66, -1), (68, 1), (72, 1),
        (80, 1), (96, 1), (144, -1), (160, -1), (192, -1), (259, -2), (261, -2), (262, 3), (265,
        -2), (266, 3), (268, 3), (280, -2), (292, -2), (322, -2), (386, 1), (388, 1), (392, 1)],
      [(12, -1), (24, 1), (36, 1), (48, -1), (65, 1), (66, -1), (132, -1), (136, -1), (144, 1),
        (160, 1), (192, 1), (268, -1), (273, 1), (274, -1), (276, -1), (289, 1), (290, -1), (296,
        -1), (304, 1), (321, 2), (322, -2), (324, -1), (328, -1), (336, 2), (352, 2), (388, -1),
        (392, -1)],
      [(10, -1), (33, 1), (36, -2), (48, 2), (80, 1), (96, 2), (132, 1), (144, -2), (160, -2), (192,
        -2), (266, -1), (273, -2), (274, 2), (276, 2), (280, 2), (289, -1), (290, 2), (296, 2),
        (304, -2), (321, -2), (322, 2), (324, 2), (328, 2), (336, -3), (352, -2), (388, 1)],
      [(24, -1), (36, -1), (48, 2), (66, -1), (80, 2), (96, 2), (129, 1), (144, -2), (160, -2),
        (192, -2), (273, -2), (274, 2), (276, 2), (280, 1), (289, -2), (290, 2), (292, 1), (296, 2),
        (304, -2), (321, -2), (322, 1), (324, 2), (328, 2), (336, -2), (352, -2), (386, 1), (388,
        1), (392, 1), (400, -1), (416, -1), (448, -1)]]

/-- Exact integral normalized degree-3 vectors from Appendix C. -/
def cubicBasis : SignFrame → List PairForm
  | .cPlus => [
      [(7, 1), (11, 1), (13, -1), (14, 1), (19, -1), (21, 1), (22, -1), (25, 1), (26, -1), (28, 1),
        (35, -1), (37, 1), (38, -1), (41, 1), (42, -1), (44, 1), (49, -1), (50, 1), (52, -1), (56,
        -1), (67, 1), (69, -1), (70, 1), (73, -1), (74, 1), (76, -1), (81, 1), (82, -1), (84, 1),
        (88, 1), (97, 1), (98, -1), (100, 1), (104, 1), (112, -1), (131, -1), (133, 1), (134, -1),
        (137, 1), (138, -1), (140, 1), (145, -1), (146, 1), (148, -1), (152, -1), (161, -1), (162,
        1), (164, -1), (168, -1), (176, 1), (193, 1), (194, -1), (196, 1), (200, 1), (208, -1),
        (224, -1), (263, 1), (267, 1), (269, -1), (270, 1), (275, -1), (277, 1), (278, -1), (281,
        1), (282, -1), (284, 1), (291, -1), (293, 1), (294, -1), (297, 1), (298, -1), (300, 1),
        (305, -1), (306, 1), (308, -1), (312, -1), (323, 1), (325, -1), (326, 1), (329, -1), (330,
        1), (332, -1), (337, 1), (338, -1), (340, 1), (344, 1), (353, 1), (354, -1), (356, 1), (360,
        1), (368, -1), (387, -1), (389, 1), (390, -1), (393, 1), (394, -1), (396, 1), (401, -1),
        (402, 1), (404, -1), (408, -1), (417, -1), (418, 1), (420, -1), (424, -1), (432, 1), (449,
        1), (450, -1), (452, 1), (456, 1), (464, -1), (480, -1)]]
  | .cMinus => [
      [(7, 1), (11, -1), (13, -1), (14, 1), (19, -1), (21, -1), (22, 1), (25, 1), (26, -1), (28,
        -1), (35, 1), (37, 1), (38, -1), (41, -1), (42, 1), (44, 1), (49, -1), (50, 1), (52, 1),
        (56, -1), (67, 1), (69, 1), (70, -1), (73, -1), (74, 1), (76, 1), (81, -1), (82, 1), (84,
        1), (88, -1), (97, 1), (98, -1), (100, -1), (104, 1), (112, 1), (131, -1), (133, -1), (134,
        1), (137, 1), (138, -1), (140, -1), (145, 1), (146, -1), (148, -1), (152, 1), (161, -1),
        (162, 1), (164, 1), (168, -1), (176, -1), (193, -1), (194, 1), (196, 1), (200, -1), (208,
        -1), (224, 1), (263, 1), (267, -1), (269, -1), (270, 1), (275, -1), (277, -1), (278, 1),
        (281, 1), (282, -1), (284, -1), (291, 1), (293, 1), (294, -1), (297, -1), (298, 1), (300,
        1), (305, -1), (306, 1), (308, 1), (312, -1), (323, 1), (325, 1), (326, -1), (329, -1),
        (330, 1), (332, 1), (337, -1), (338, 1), (340, 1), (344, -1), (353, 1), (354, -1), (356,
        -1), (360, 1), (368, 1), (387, -1), (389, -1), (390, 1), (393, 1), (394, -1), (396, -1),
        (401, 1), (402, -1), (404, -1), (408, 1), (417, -1), (418, 1), (420, 1), (424, -1), (432,
        -1), (449, -1), (450, 1), (452, 1), (456, -1), (464, -1), (480, 1)]]
  | .d => [
      [(7, 1), (11, -1), (13, 1), (14, -1), (19, -1), (21, 1), (22, -1), (25, -1), (26, 1), (28,
        -1), (35, 1), (37, -1), (38, 1), (41, 1), (42, -1), (44, 1), (49, 1), (50, -1), (52, 1),
        (56, -1), (67, -1), (69, 1), (70, -1), (73, -1), (74, 1), (76, -1), (81, -1), (82, 1), (84,
        -1), (88, 1), (97, 1), (98, -1), (100, 1), (104, -1), (112, -1), (131, 1), (133, -1), (134,
        1), (137, 1), (138, -1), (140, 1), (145, 1), (146, -1), (148, 1), (152, -1), (161, -1),
        (162, 1), (164, -1), (168, 1), (176, 1), (193, 1), (194, -1), (196, 1), (200, -1), (208,
        -1), (224, 1), (263, 1), (267, -1), (269, 1), (270, -1), (275, -1), (277, 1), (278, -1),
        (281, -1), (282, 1), (284, -1), (291, 1), (293, -1), (294, 1), (297, 1), (298, -1), (300,
        1), (305, 1), (306, -1), (308, 1), (312, -1), (323, -1), (325, 1), (326, -1), (329, -1),
        (330, 1), (332, -1), (337, -1), (338, 1), (340, -1), (344, 1), (353, 1), (354, -1), (356,
        1), (360, -1), (368, -1), (387, 1), (389, -1), (390, 1), (393, 1), (394, -1), (396, 1),
        (401, 1), (402, -1), (404, 1), (408, -1), (417, -1), (418, 1), (420, -1), (424, 1), (432,
        1), (449, 1), (450, -1), (452, 1), (456, -1), (464, -1), (480, 1)]]
  | .e => [
      [(7, 1), (11, 1), (13, 1), (14, -1), (22, -1), (25, -1), (37, -1), (42, -1), (52, 1), (56, 1),
        (67, -1), (76, -1), (82, 1), (88, 1), (98, 1), (100, 1), (112, -2), (134, 1), (138, 1),
        (140, 1), (145, 1), (146, -1), (148, -1), (152, -2), (161, 1), (162, -1), (164, -2), (168,
        -1), (176, 2), (193, 1), (194, -2), (196, -1), (200, -1), (208, 2), (224, 2), (275, 1),
        (277, 1), (278, -2), (282, -1), (284, -1), (291, 1), (294, -1), (297, 1), (298, -2), (300,
        -1), (305, -1), (306, 1), (308, 2), (312, 2), (325, 1), (326, -1), (329, 1), (330, -1),
        (332, -2), (337, -1), (338, 2), (340, 1), (344, 2), (353, -1), (354, 2), (356, 2), (360, 1),
        (368, -3), (387, -1), (389, -1), (390, 2), (393, -1), (394, 2), (396, 2), (401, 2), (402,
        -2), (404, -2), (408, -3), (417, 2), (418, -2), (420, -3), (424, -2), (432, 3), (449, 2),
        (450, -3), (452, -2), (456, -2), (464, 3), (480, 3)],
      [(19, 1), (21, 1), (22, -2), (26, -1), (28, -1), (35, 1), (38, -1), (41, 1), (42, -2), (44,
        -1), (49, -1), (50, 1), (52, 2), (56, 2), (69, 1), (70, -1), (73, 1), (74, -1), (76, -2),
        (81, -1), (82, 2), (84, 1), (88, 2), (97, -1), (98, 2), (100, 2), (104, 1), (112, -3), (131,
        -1), (133, -1), (134, 2), (137, -1), (138, 2), (140, 2), (145, 2), (146, -2), (148, -2),
        (152, -3), (161, 2), (162, -2), (164, -3), (168, -2), (176, 3), (193, 2), (194, -3), (196,
        -2), (200, -2), (208, 3), (224, 3), (263, -1), (267, -1), (269, -1), (270, 1), (275, 2),
        (277, 2), (278, -3), (281, 1), (282, -2), (284, -2), (291, 2), (293, 1), (294, -2), (297,
        2), (298, -3), (300, -2), (305, -2), (306, 2), (308, 3), (312, 3), (323, 1), (325, 2), (326,
        -2), (329, 2), (330, -2), (332, -3), (337, -2), (338, 3), (340, 2), (344, 3), (353, -2),
        (354, 3), (356, 3), (360, 2), (368, -4), (387, -2), (389, -2), (390, 3), (393, -2), (394,
        3), (396, 3), (401, 3), (402, -3), (404, -3), (408, -4), (417, 3), (418, -3), (420, -4),
        (424, -3), (432, 4), (449, 3), (450, -4), (452, -3), (456, -3), (464, 4), (480, 4)]]

/-- D: one quadratic obstruction and two mixed quartic obstructions. -/
def dFunctionals : List Functional :=
  [[(1, 0, [0, 6, 9]), (-1, 0, [0, 5, 10])],
   [(1, 1, [3, 6, 10, 10]), (1, 0, [3, 6, 10, 10]),
    (-1, 1, [5, 5, 9, 9]), (-1, 0, [6, 6, 12, 12])],
   [(2, 0, [4, 6, 6, 9]), (2, 0, [6, 9, 12, 12]),
    (1, 0, [0, 0, 5, 5]), (-1, 0, [6, 6, 12, 12])]]

/-- E: eight quadratic obstructions, two mixed ones, and the fifth-degree test. -/
def eFunctionals : List Functional :=
  [[(1, 0, [8, 9, 10])],
   [(1, 1, [8, 10, 12])],
   [(1, 2, [1, 5, 9])],
   [(1, 1, [1, 3, 5])],
   [(1, 0, [10, 10, 10]), (-1, 0, [9, 10, 10])],
   [(1, 2, [8, 8, 8]), (-1, 2, [4, 8, 8])],
   [(1, 1, [2, 4, 6])],
   [(1, 0, [1, 2, 3])],
   [(1, 0, [3, 8, 9, 10])],
   [(1, 0, [2, 2, 2, 8]), (-1, 1, [2, 4, 4, 8])],
   [(1, 0, [10, 10, 10, 12, 12])]]

/-- The surviving E quadratic direction `H₃₃ - H₁₂₉`. -/
def eEdgeDirection : PairForm :=
  (quadraticBasis .e).getD 4 [] ++
    ((quadraticBasis .e).getD 5 []).map fun t ↦ (t.1, -t.2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- The D quadratic obstruction is `-2x² - 2xy`. -/
theorem d_quadratic_columns :
    quadraticColumns .d (dFunctionals.getD 0 []) (quadraticBasis .d) = [-2, -2, 0] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Exact sparse obstruction columns, including zero columns. -/
theorem d_mixed_columns_first :
    mixedColumns .d (dFunctionals.getD 1 []) (quadraticBasis .d) (cubicBasis .d) =
      [-2, 0] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Exact sparse obstruction columns, including zero columns. -/
theorem d_mixed_columns_second :
    mixedColumns .d (dFunctionals.getD 2 []) (quadraticBasis .d) (cubicBasis .d) =
      [-4, -4] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Exact sparse obstruction columns, including zero columns. -/
theorem e_quadratic_columns_1 :
    quadraticColumns .e (eFunctionals.getD 0 []) (quadraticBasis .e) =
      [2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Exact sparse obstruction columns, including zero columns. -/
theorem e_quadratic_columns_2 :
    quadraticColumns .e (eFunctionals.getD 1 []) (quadraticBasis .e) =
      [-2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Exact sparse obstruction columns, including zero columns. -/
theorem e_quadratic_columns_3 :
    quadraticColumns .e (eFunctionals.getD 2 []) (quadraticBasis .e) =
      [-2, 2, 2, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Exact sparse obstruction columns, including zero columns. -/
theorem e_quadratic_columns_4 :
    quadraticColumns .e (eFunctionals.getD 3 []) (quadraticBasis .e) =
      [2, -6, 2, 0, 0, 0, 4, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Exact sparse obstruction columns, including zero columns. -/
theorem e_quadratic_columns_5 :
    quadraticColumns .e (eFunctionals.getD 4 []) ((quadraticBasis .e).drop 2) =
      [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Exact sparse obstruction columns, including zero columns. -/
theorem e_quadratic_columns_6 :
    quadraticColumns .e (eFunctionals.getD 5 []) ((quadraticBasis .e).drop 3) =
      [0, 0, 0, 2, 4, 2] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Exact sparse obstruction columns, including zero columns. -/
theorem e_quadratic_columns_7 :
    quadraticColumns .e (eFunctionals.getD 6 []) ((quadraticBasis .e).drop 3) =
      [0, 0, 1, 0, 0, 0] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Exact sparse obstruction columns, including zero columns. -/
theorem e_quadratic_columns_8 :
    quadraticColumns .e (eFunctionals.getD 7 []) ((quadraticBasis .e).drop 3) =
      [-2, 4, 2, -2, -2, 0] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Exact sparse obstruction columns, including zero columns. -/
theorem e_mixed_columns_first :
    mixedColumns .e (eFunctionals.getD 8 []) [eEdgeDirection] (cubicBasis .e) =
      [-2, -2] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Exact sparse obstruction columns, including zero columns. -/
theorem e_mixed_columns_second :
    mixedColumns .e (eFunctionals.getD 9 []) [eEdgeDirection] (cubicBasis .e) =
      [8, 12] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Exact sparse obstruction columns, including zero columns. -/
theorem e_fifth_degree_columns :
    quadraticColumns .e (eFunctionals.getD 10 []) (cubicBasis .e) =
      [1, 2, 1] := by
  decide +kernel

/-- Both sides of every squarefree degree-`k` coefficient column. -/
def coefficientMasks (k : ℕ) : List ℕ :=
  ((List.range 256).filter fun m ↦ (slots m).length == k).flatMap fun m ↦ [m, 256 + m]

/-- Finite annihilation test on all columns, including both sides. -/
def annihilates (s : SignFrame) (f : Functional) (k : ℕ) : Bool :=
  (coefficientMasks k).all fun m ↦ extractLinear s f [(m, 1)] == 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Every linear unknown is killed by this functional. -/
theorem d_quadratic_annihilates :
    annihilates .d (dFunctionals.getD 0 []) 3 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Every linear unknown is killed by this functional. -/
theorem d_mixed_first_annihilates :
    annihilates .d (dFunctionals.getD 1 []) 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Every linear unknown is killed by this functional. -/
theorem d_mixed_second_annihilates :
    annihilates .d (dFunctionals.getD 2 []) 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Every linear unknown is killed by this functional. -/
theorem e_annihilates_1 :
    annihilates .e (eFunctionals.getD 0 []) 3 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Every linear unknown is killed by this functional. -/
theorem e_annihilates_2 :
    annihilates .e (eFunctionals.getD 1 []) 3 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Every linear unknown is killed by this functional. -/
theorem e_annihilates_3 :
    annihilates .e (eFunctionals.getD 2 []) 3 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Every linear unknown is killed by this functional. -/
theorem e_annihilates_4 :
    annihilates .e (eFunctionals.getD 3 []) 3 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Every linear unknown is killed by this functional. -/
theorem e_annihilates_5 :
    annihilates .e (eFunctionals.getD 4 []) 3 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Every linear unknown is killed by this functional. -/
theorem e_annihilates_6 :
    annihilates .e (eFunctionals.getD 5 []) 3 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Every linear unknown is killed by this functional. -/
theorem e_annihilates_7 :
    annihilates .e (eFunctionals.getD 6 []) 3 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Every linear unknown is killed by this functional. -/
theorem e_annihilates_8 :
    annihilates .e (eFunctionals.getD 7 []) 3 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Every linear unknown is killed by this functional. -/
theorem e_annihilates_9 :
    annihilates .e (eFunctionals.getD 8 []) 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Every linear unknown is killed by this functional. -/
theorem e_annihilates_10 :
    annihilates .e (eFunctionals.getD 9 []) 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Every linear unknown is killed by this functional. -/
theorem e_annihilates_11 :
    annihilates .e (eFunctionals.getD 10 []) 5 = true := by
  decide +kernel

/-- The coefficient of a support in an integral pair form. -/
def pairCoefficient (F : PairForm) (m : ℕ) : ℤ :=
  (F.filterMap fun t ↦ if t.1 == m then some t.2 else none).sum

/-- Check the identity matrix on the designated free coordinates. -/
def normalizedBasis (H : List PairForm) (free : List ℕ) : Bool :=
  H.length == free.length && (List.range H.length).all fun i ↦
    (List.range free.length).all fun j ↦
      pairCoefficient (H.getD i []) (free.getD j 0) == (if i == j then 1 else 0)

/-- Check degree, side offsets, gauges, and the free-coordinate identity matrices. -/
def basisMetadata (s : SignFrame) : Bool :=
  let H := quadraticBasis s
  let W := cubicBasis s
  normalizedBasis H (quadraticFree s) && normalizedBasis W (cubicFree s) &&
    H.all (fun h ↦ h.all fun t ↦ Nat.blt t.1 512 && (slots (t.1 % 256)).length == 2) &&
    W.all (fun w ↦ w.all fun t ↦ Nat.blt t.1 512 && (slots (t.1 % 256)).length == 3) &&
    H.all (fun h ↦ (gaugeMasks s).all fun m ↦ pairCoefficient h m == 0)

/-- The four frames, in the order C+, C-, D, E. -/
def frames : List SignFrame := [.cPlus, .cMinus, .d, .e]

set_option maxRecDepth 4096 in
/-- Sanity checks for all supplied normalized vectors; no rank assertion is made here. -/
theorem basis_metadata : frames.all basisMetadata = true := by
  decide +kernel

/-- Integral coefficient vector of the linear rule, on both sides. -/
def linearForm (s : SignFrame) : PairForm :=
  (List.range 8).flatMap fun j ↦ [(2 ^ j, (signs s).getD j 0),
    (256 + 2 ^ j, (signs s).getD j 0)]

/-- All eleven initial four-cube masks. -/
def initialMasks : List ℕ := [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- The explicit linear solution satisfies all eight linear facets. -/
theorem linear_solution_facets :
    frames.all (fun s ↦ [false, true].all fun b ↦ (List.range 4).all fun i ↦
      (formAt (linearForm s) (linearSolution s initialMasks) b i).isEmpty) = true := by
  decide +kernel

/-- The normalized cubic direction of an odd candidate, including E's two coordinates. -/
def oddDirection (s : SignFrame) : PairForm :=
  if s = .e then
    (cubicBasis s).getD 0 [] ++ ((cubicBasis s).getD 1 []).map fun t ↦ (t.1, -t.2)
  else (cubicBasis s).getD 0 []

/-- The odd candidate's normalized degree-three coefficient. -/
def oddCubicCoefficient (s : SignFrame) (m : ℕ) : ℤ :=
  (((slots (m % 256)).map fun j ↦ (signs s).getD j 0).prod) *
    ((signs s).getD 0 0 * (signs s).getD 1 0 * (signs s).getD 2 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Exact identification of every cubic coordinate of the odd direction. -/
theorem odd_direction_coefficients :
    frames.all (fun s ↦ (coefficientMasks 3).all fun m ↦
      pairCoefficient (oddDirection s) m == oddCubicCoefficient s m) = true := by
  decide +kernel

/-- The semantic exponent agrees with the computable exponent sum. -/
theorem monoExponent_apply (m : FMono) (j : ℕ) : monoExponent m j = monoDegree m j := by
  induction m with
  | nil => rfl
  | cons t m ih =>
    change (Finsupp.single t.1 t.2 + monoExponent m) j =
      (if t.1 = j then t.2 else 0) + monoDegree m j
    rw [Finsupp.add_apply, Finsupp.single_apply, ih]

/-- Variables absent from a monomial have exponent zero. -/
theorem monoDegree_of_not_mem {m : FMono} {j : ℕ} (h : j ∉ m.map Prod.fst) :
    monoDegree m j = 0 := by
  induction m with
  | nil => rfl
  | cons t m ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    change (if t.1 = j then t.2 else 0) + monoDegree m j = 0
    rw [ite_eq_right (Ne.symm h.1), ih h.2, zero_add]

/-- The executable test compares the actual semantic exponents. -/
theorem matchesExponent_iff (m : FMono) (mon : List ℕ) :
    matchesExponent m mon = true ↔
      monoExponent m = monoExponent (mon.map fun j ↦ (j, 1)) := by
  have count_eq : ∀ j, monoDegree (mon.map fun j ↦ (j, 1)) j = mon.count j := by
    intro j
    induction mon with
    | nil => rfl
    | cons k mon ih =>
      change (if k = j then 1 else 0) + monoDegree (mon.map fun j ↦ (j, 1)) j =
        (k :: mon).count j
      rw [ih]
      by_cases h : k = j
      · subst k; simp [Nat.add_comm]
      · simp [h]
  simp only [matchesExponent, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h
    ext j
    rw [monoExponent_apply, monoExponent_apply, count_eq]
    by_cases hj : j ∈ m.map Prod.fst ++ mon
    · exact h j hj
    · have hm : j ∉ m.map Prod.fst := fun h' ↦ hj (List.mem_append_left _ h')
      have hn : j ∉ mon := fun h' ↦ hj (List.mem_append_right _ h')
      rw [monoDegree_of_not_mem hm, List.count_eq_zero.mpr hn]
  · intro h j _
    have hj := DFunLike.congr_fun h j
    simpa only [monoExponent_apply, count_eq] using hj

/-- A sparse monomial evaluates to its ordinary polynomial monomial. -/
theorem mono_eval (m : FMono) :
    FMono.eval m (MvPolynomial.X : ℕ → MvPolynomial ℕ ℤ) =
      MvPolynomial.monomial (monoExponent m) 1 := by
  induction m with
  | nil => simp [monoExponent]
  | cons t m ih =>
    change MvPolynomial.X t.1 ^ t.2 * FMono.eval m MvPolynomial.X = _
    rw [ih, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
    rfl

/-- The executable extraction is exactly the ordinary polynomial coefficient. -/
theorem coefficient_eq_polynomial_coeff (p : FPoly) (mon : List ℕ) :
    coefficient p mon =
      (FPoly.eval p (MvPolynomial.X : ℕ → MvPolynomial ℕ ℤ)).coeff
        (monoExponent (mon.map fun j ↦ (j, 1))) := by
  induction p with
  | nil => simp [coefficient]
  | cons t p ih =>
    simp only [coefficient, List.filterMap_cons] at ih ⊢
    rw [FPoly.eval_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      show (t.1 : MvPolynomial ℕ ℤ) = MvPolynomial.C t.1 from by simp,
      MvPolynomial.coeff_C_mul, mono_eval,
      MvPolynomial.coeff_monomial]
    by_cases h : matchesExponent t.2 mon = true
    · rw [ite_eq_left h, List.sum_cons, ih]
      simp only [(matchesExponent_iff t.2 mon).mp h, ite_true, mul_one]
    · rw [ite_eq_right h, ih]
      have hn := mt (matchesExponent_iff t.2 mon).mpr h
      simp only [hn, ite_false, mul_zero, zero_add]

variable {R : Type*} [CommRing R]
/-- Integer scaling agrees with evaluation over every commutative ring. -/
theorem eval_scale (a : ℤ) (p : FPoly) (c : ℕ → R) :
    FPoly.eval (scale a p) c = (a : R) * FPoly.eval p c := by
  by_cases ha : a = 0 <;> simp [scale, ha, eval_pscale]

/-- The sparse product agrees with multiplication after evaluation. -/
theorem eval_product (ps : List FPoly) (c : ℕ → R) :
    FPoly.eval (product ps) c = (ps.map fun p ↦ FPoly.eval p c).prod := by
  induction ps with
  | nil => simp [product]
  | cons p ps ih =>
    change FPoly.eval (pmul p (product ps)) c = _
    rw [eval_pmul, ih]
    rfl

variable {K : Type*} [Field K] [CharZero K]

/-- The D quadratic obstruction separates its two compatible branches. -/
theorem d_quadratic_reduce {x y : K} (h : -2 * x * (x + y) = 0) :
    x = 0 ∨ y = -x := by
  have h' : x = 0 ∨ x + y = 0 := by simpa [mul_eq_zero] using h
  exact h'.imp id (fun hxy ↦ by linear_combination hxy)

/-- A nonzero D quadratic kills the cubic difference. -/
theorem d_mixed_reduce {x y w : K} (h1 : -2 * x * w = 0)
    (h2 : -4 * (x + y) * w = 0) (hxy : x ≠ 0 ∨ y ≠ 0) : w = 0 := by
  by_contra hw
  have hx : x = 0 := by simpa [mul_eq_zero, hw] using h1
  have hsum : x + y = 0 := by simpa [mul_eq_zero, hw] using h2
  exact hxy.elim (fun h ↦ h hx) (fun h ↦ h (by simpa [hx] using hsum))

/-- The eight E quadratic equations, with earlier consequences in the last rows. -/
structure EQuadraticRelations (a b c d u v : K) : Prop where
  first : 2 * a ^ 2 - 2 * a * c = 0
  second : -2 * a ^ 2 - 2 * a * c = 0
  third : -2 * a ^ 2 + 2 * a * b + 2 * a * c - 2 * b * c = 0
  fourth : 2 * a ^ 2 - 6 * a * b + 2 * a * c + 4 * b ^ 2 - 2 * b * c = 0
  fifth : a = 0 → b = 0 → -(c ^ 2) = 0
  sixth : a = 0 → b = 0 → c = 0 → 2 * (u + v) ^ 2 = 0
  seventh : a = 0 → b = 0 → c = 0 → d * v = 0
  eighth : a = 0 → b = 0 → c = 0 →
    -2 * d ^ 2 + 4 * d * u + 2 * d * v - 2 * u ^ 2 - 2 * u * v = 0

/-- The E quadratic obstruction leaves exactly its exceptional edge direction. -/
theorem e_quadratic_reduce {a b c d u v : K} (h : EQuadraticRelations a b c d u v) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ v = -u := by
  have ha2 : a ^ 2 = 0 := by linear_combination (h.first - h.second) / 4
  have ha : a = 0 := eq_zero_of_pow_eq_zero ha2
  have hb2 : b ^ 2 = 0 := by
    have h3 := h.third
    have h4 := h.fourth
    rw [ha] at h3 h4
    linear_combination (h4 - h3) / 4
  have hb : b = 0 := eq_zero_of_pow_eq_zero hb2
  have hc : c = 0 := eq_zero_of_pow_eq_zero (neg_eq_zero.mp (h.fifth ha hb))
  have huv2 : (u + v) ^ 2 = 0 := by linear_combination (h.sixth ha hb hc) / 2
  have huv : u + v = 0 := eq_zero_of_pow_eq_zero huv2
  have hv : v = -u := by linear_combination huv
  have hd2 : d ^ 2 = 0 := by
    have h7 := h.seventh ha hb hc
    have h8 := h.eighth ha hb hc
    rw [hv] at h7 h8
    linear_combination -h8 / 2 - h7
  exact ⟨ha, hb, hc, eq_zero_of_pow_eq_zero hd2, hv⟩

/-- The two E mixed rows kill both cubic parameters away from the zero quadratic. -/
theorem e_mixed_reduce {β w z : K} (hβ : β ≠ 0)
    (h1 : -2 * β * (w + z) = 0) (h2 : β * (8 * w + 12 * z) = 0) :
    w = 0 ∧ z = 0 := by
  have hs : w + z = 0 := (mul_eq_zero.mp h1).resolve_left (by simp [hβ])
  have ht : 8 * w + 12 * z = 0 := (mul_eq_zero.mp h2).resolve_left hβ
  constructor
  · linear_combination 3 * hs - ht / 4
  · linear_combination ht / 4 - 2 * hs

omit [CharZero K] in
/-- The fifth-degree obstruction identifies the two E cubic parameters. -/
theorem e_fifth_degree_reduce {w z : K} (h : (w + z) ^ 2 = 0) : z = -w := by
  have hs : w + z = 0 := eq_zero_of_pow_eq_zero h
  linear_combination hs

omit [CharZero K] in
/-- High-degree rigidity closes a comparison once the three low degrees agree. -/
theorem eq_of_agree_through_cubic [Infinite K]
    (hHi : O2Thm12PairA.PairKerHi (K := K))
    {Plo Pup Rlo Rup : MvPolynomial (Fin 8) K} {p q : K}
    (hP : O2Thm12.PairNormN Plo Pup p q) (hR : O2Thm12.PairNormN Rlo Rup p q)
    (hag : ∀ T : Finset (Fin 8), T.card ≤ 3 →
      O2Thm5Normal.cf Plo T = O2Thm5Normal.cf Rlo T ∧
        O2Thm5Normal.cf Pup T = O2Thm5Normal.cf Rup T) :
    Plo = Rlo ∧ Pup = Rup :=
  O2Thm12PairSign.pair_rig hHi hP hR hag

end IntegrableSystems.CubeType.O2SignDirect

end
