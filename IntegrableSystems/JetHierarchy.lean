module

public import IntegrableSystems.JetHierarchy.Basic
public import IntegrableSystems.JetHierarchy.Criterion
public import IntegrableSystems.JetHierarchy.Kernels
public import IntegrableSystems.JetHierarchy.PairTower
public import IntegrableSystems.JetHierarchy.Level

/-!
# The jet hierarchy

The jet tower behind the chart-based proof of the O2 classification of multi-affine cube-type
equations, as a single identifiable layer.  The O2 main proof
(`Classification/CubeTypeO2MainProof`) obtains its two jet-based inputs from this layer:

* `IntegrableSystems.JetHierarchy.thm5_input` (regular first jet, Theorem 5),
* `IntegrableSystems.JetHierarchy.thm12_input` (level-regular rules, Theorem 12).

Modules:

* `JetHierarchy.Basic`: first jets, the Segre cone, `D_L`, `KernelZero`, rigidity.
* `JetHierarchy.Criterion`: the jet criterion (line and point jets) and certificate checkers.
* `JetHierarchy.Kernels`: the kernels `T_k` and Theorem 5.
* `JetHierarchy.PairTower`: pair towers and consistent two-rule systems.
* `JetHierarchy.Level`: the level ideal, pair kernels and Theorem 12.

This is a facade: every name is an alias of a kernel-checked declaration in
`Classification/CubeTypeO2*` and `Classification/CubeTypeJetCertificate`.  Source notes:
`docs/conjectures/o2-jet-tower.md`, `o2-thm5-lean.md`, `o2-thm12-lean.md`.
-/
