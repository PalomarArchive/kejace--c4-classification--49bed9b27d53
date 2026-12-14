module

public import IntegrableSystems.Classification.CubeTypeO2LevelIdeal
public import IntegrableSystems.Classification.CubeTypeO2Thm12Statement
public import IntegrableSystems.Classification.CubeTypeO2Thm12Close
public import IntegrableSystems.Classification.CubeTypeO2Thm12PairKernels
public import IntegrableSystems.Classification.CubeTypeO2Thm12Input

/-!
# Jet hierarchy: the level tower and Theorem 12

Facade for the level-tower arguments (jet tower §13, Theorems 9 to 13).

* **Level ideal** (Theorem 13): no nonzero multi-affine polynomial vanishes to order three along
  the level subspace; those vanishing to order two have an explicit normal form.
* **Pair kernels** (Theorem 9): `PairKer2, PairKer2B, PairKer3, PairKerHi` give the zero (or
  pivoted) kernels of the pair operator in degrees `2 … 8`.
* **Theorem 12**: every level-regular GA rule is a common Möbius image of a rule from the list.
  It is assembled from normalisation (`Thm12Norm`, proved), Theorem 10 on consistent pairs
  (`Thm12Pair`) and a closing step (`Thm12Close`).
-/

@[expose] public section

namespace IntegrableSystems.JetHierarchy

open IntegrableSystems.CubeType

/-- **Theorem 13 (1)**: no nonzero multi-affine polynomial vanishes to order three along the level
subspace. -/
alias eq_zero_of_mem_levelIdeal_pow_three := O2LevelIdeal.eq_zero_of_mem_levelIdeal_pow_three

/-- **Theorem 13 (2)**: a multi-affine polynomial vanishing to order two along the level subspace
has the block normal form `w2Poly F`. -/
alias exists_w2Poly_of_mem := O2LevelIdeal.exists_w2Poly_of_mem

/-- Every `w2Poly F` lies in the square of the level ideal. -/
alias w2Poly_mem := O2LevelIdeal.w2Poly_mem

/-- The first-block normal form of an element of the square of the level ideal. -/
alias level_decomp := O2LevelIdeal.level_decomp

/-- Pair kernel, degree 2 (Theorem 9). -/
alias PairKer2 := O2Thm12PairA.PairKer2

/-- Pair kernel, degree 2, on the line `p = 1` (Theorem 9). -/
alias PairKer2B := O2Thm12PairKernels.PairKer2B

/-- Pair kernel, degree 3 off the sign classes (Theorem 9). -/
alias PairKer3 := O2Thm12PairA.PairKer3

/-- Pair kernels, degrees `4 … 8` (Theorem 9). -/
alias PairKerHi := O2Thm12PairA.PairKerHi

/-- The degree-2 pair kernel statement holds. -/
alias pairKer2 := O2Thm12PairKernels.pairKer2

/-- The degree-2 pair kernel statement on the line `p = 1` holds. -/
alias pairKer2B := O2Thm12PairKernels.pairKer2B

/-- The degree-3 pair kernel statement holds. -/
alias pairKer3 := O2Thm12PairKernels.pairKer3

/-- The degree `4 … 8` pair kernel statement holds. -/
alias pairKerHi := O2Thm12PairKernels.pairKerHi

/-- Normalisation of a level-regular rule by level scalings (Proposition 8.1, Theorem 8.2). -/
alias Thm12Norm := O2Thm12.Thm12Norm

/-- Theorem 10: consistent pairs with a non-degenerate first jet come from the list. -/
alias Thm12Pair := O2Thm12.Thm12Pair

/-- The closing step of Theorem 12. -/
alias Thm12Close := O2Thm12.Thm12Close

/-- Normalisation is proved: a level-regular GA rule can be normalised. -/
alias thm12Norm := O2Thm12.thm12Norm

/-- **Theorem 12 from its three named statements.** -/
alias thm12_of := O2Thm12.thm12_of

/-- The closing step follows from the level-symmetric twist statement for each list member. -/
alias thm12Close_of_levSymTwist := O2Thm12Close.thm12Close_of_levSymTwist

/-- The thm12 input from the cases (b) to (e) of Theorem 10. -/
alias thm12_input_of_BCDE := O2Thm12PairKernels.thm12_input_of_BCDE

/-- **The thm12 input of the O2 classification**: every irreducible multi-affine GA rule of full
support with `LevelReg` is declared equivalent to a list member. -/
alias thm12_input := O2Thm12Input.thm12_input

end IntegrableSystems.JetHierarchy
