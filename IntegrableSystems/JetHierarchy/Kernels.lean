module

public import IntegrableSystems.Classification.CubeTypeO2Thm5KernAB
public import IntegrableSystems.Classification.CubeTypeO2Thm5Cases

/-!
# Jet hierarchy: the kernels `T_k` and Theorem 5

Facade for the kernels of the first-jet operator along the Segre cone, and the conclusion drawn
from them (jet tower Theorems 4 and 5).

For a first jet `(p : q : r)` in the torus stratum, `KernelZero P k` says `T_k = 0`.  The
statements `KerA2, KerA3, KerAHi, KerB2, KerBHi` record, for the two generic cases of Theorem 5
(a) and (b), the vanishing (or pivoted vanishing) of `T_k` in degrees `2 … 8`, each proved by a
checked certificate chain.  Together with the special-jet cases they give the **thm5** input of
the O2 classification: every irreducible GA rule with a regular jet lies in `IrrClass`.
-/

@[expose] public section

namespace IntegrableSystems.JetHierarchy

open IntegrableSystems.CubeType

/-- Degree 2 kernel at a generic jet (Theorem 5(a)): a pivoted zero kernel. -/
alias KerA2 := O2Thm5CaseAB.KerA2

/-- Degree 3 kernel off the sign characters: zero. -/
alias KerA3 := O2Thm5CaseAB.KerA3

/-- Degrees `4 … 8` kernel on the torus: zero. -/
alias KerAHi := O2Thm5CaseAB.KerAHi

/-- Degree 2 kernel on the line `(−1, q, −1)` (Theorem 5(b)): pivoted zero kernel. -/
alias KerB2 := O2Thm5CaseAB.KerB2

/-- Degrees `3 … 8` kernel on the line `(−1, q, −1)`: zero. -/
alias KerBHi := O2Thm5CaseAB.KerBHi

/-- The degree-2 kernel statement for case (a) holds. -/
alias kerA2 := O2Thm5KernAB.kerA2

/-- The degree-3 kernel statement for case (a) holds. -/
alias kerA3 := O2Thm5KernAB.kerA3

/-- The degree `4 … 8` kernel statement for case (a) holds. -/
alias kerAHi := O2Thm5KernAB.kerAHi

/-- The degree-2 kernel statement for case (b) holds. -/
alias kerB2 := O2Thm5KernAB.kerB2

/-- The degree `3 … 8` kernel statement for case (b) holds. -/
alias kerBHi := O2Thm5KernAB.kerBHi

/-- **Theorem 5 (a)**: a generic first jet forces the rule into the list (over an algebraically
closed field of characteristic zero). -/
alias thm5CaseA := O2Thm5KernAB.thm5CaseA

/-- **Theorem 5 (b)**: the first-jet line `(−1, q, −1)`. -/
alias thm5CaseB := O2Thm5KernAB.thm5CaseB

/-- Theorem 5 from its five cases. -/
alias thm5_input_of_cases := O2Thm5Cases.thm5_input_of_cases

/-- **The thm5 input of the O2 classification**: every irreducible multi-affine GA rule of full
support with a regular jet is declared equivalent to a list member. -/
alias thm5_input := O2Thm5KernAB.thm5_input

end IntegrableSystems.JetHierarchy
