module

public import IntegrableSystems.Classification.CubeTypeJetCertificate
public import IntegrableSystems.Classification.CubeTypeO2Thm5PointJet
public import IntegrableSystems.Classification.CubeTypeO2Thm5KernelBridge

/-!
# Jet hierarchy: the jet criterion and certificate checkers

Facade for the machinery that turns "generic agreement" into algebraic equations on the
coefficients of a rule, and checks computer-algebra certificates against them.

* **The jet criterion.**  If a rule (given as a sparse family with symbolic coefficients) agrees
  generically, then the truncated cross-ratio along every integer line (`lineJet`) vanishes, and
  likewise the point jets (`pointJet`).  The vanishing coefficients are the *jet generators*.
* **Certificates.**  `certOk` checks a Nullstellensatz-style certificate, `chainOk` a chain of
  linear derivations of new facts from the generators; a passing check refutes generic
  agreement (`not_genericAgree_of_*`) or proves a kernel zero (`kernelZero_of_chain`).
* **Order bounds.**  The families `ks2 … ks8` cover all degrees `2 … 8`; `KsOk k ks` records that
  the list enumerates the degree-`k` squarefree monomials.

All results are aliases of existing theorems (jet tower §11).
-/

@[expose] public section

namespace IntegrableSystems.JetHierarchy

open IntegrableSystems.CubeType

/-- **Jet criterion on lines.**  Generic agreement of a sparse parametrised family forces every
coefficient of the truncated line jets to vanish. -/
alias lineJet_eq_zero := JetCert.lineJet_eq_zero

/-- The line-jet generators all evaluate to zero at the coefficients of a generically agreeing
family. -/
alias jetGens_eval_eq_zero := JetCert.jetGens_eval_eq_zero

/-- **Jet criterion at points.**  The point jets of a generically agreeing rule vanish. -/
alias pointJet_eq_zero := O2Thm5PointJet.pointJet_eq_zero

/-- The point-jet generators evaluate to zero at the coefficients of a generically agreeing rule. -/
alias pointGens_eval_eq_zero := O2Thm5PointJet.pointGens_eval_eq_zero

/-- A Nullstellensatz certificate accepted by the checker is contradictory in characteristic
zero. -/
alias false_of_certOk := JetCert.false_of_certOk

/-- A family whose jet generators admit an accepted Nullstellensatz certificate is not generically
agreeing. -/
alias not_genericAgree_of_certOk := JetCert.not_genericAgree_of_certOk

/-- A chain of linear derivations accepted by the checker derives only true facts from vanishing
generators. -/
alias eval_of_chainOk := JetCert.eval_of_chainOk

/-- A refuting chain contradicts the generators. -/
alias false_of_chainRefutes := JetCert.false_of_chainRefutes

/-- A family whose jet generators admit a refuting chain is not generically agreeing. -/
alias not_genericAgree_of_chainRefutes := JetCert.not_genericAgree_of_chainRefutes

/-- `D_L(Q) = 0` forces every point jet of order `k - 1` of the linear-plus-quadratic-form
family to vanish at the coefficients of `Q`: the bridge from the kernel to the jet generators. -/
alias coeff_pointJet_eq_zero_of_DL := O2Thm5KernelBridge.coeff_pointJet_eq_zero_of_DL

/-- **Zero kernels from certificate chains.**  If a checked chain of linear derivations forces
all coefficients of a degree-`k` form to vanish, then `D_L` has zero kernel in degree `k`. -/
alias kernelZero_of_chain := O2Thm5KernelBridge.kernelZero_of_chain

/-- The enumeration of squarefree degree-`k` monomials, validated by `decide`. -/
alias KsOk := O2Thm5KernelBridge.KsOk

end IntegrableSystems.JetHierarchy
