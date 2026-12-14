module

public import IntegrableSystems.Classification.CubeTypeO2Thm5Segre
public import IntegrableSystems.Classification.CubeTypeO2Thm5Tower
public import IntegrableSystems.Classification.CubeTypeO2Thm5Cases

/-!
# Jet hierarchy: first jets, the dilation tower and rigidity

Facade for the part of the jet tower (`docs/conjectures/o2-jet-tower.md`, Theorems 1 and 3) that
concerns a single multi-affine rule `P` that agrees generically (GA) and has a root at a point
of the diagonal.  Everything here is an alias of an existing, kernel-checked theorem; nothing new
is proved in this file.

* **First jets** (Theorem 3).  At a regular diagonal root the gradient of a GA rule has rank
  one, i.e. lies on the Segre cone; with all eight partials nonzero it lies in the torus stratum.
* **The dilation tower** (Theorem 1).  The degree-`k` part of a rule is controlled by the linear
  map `D_L` determined by its first jet `L`; `KernelZero P k` says this map is injective on
  multi-affine forms of degree `k`.
* **Rigidity** (Theorem 1(4)).  Two GA rules with root `0` that agree up to some degree are equal
  once `D_L` is injective in all higher degrees (up to `8`, the number of variables).
* **Normalisation** (Theorem 5 set-up).  A regular jet can be moved to a Segre-parametrised one.
-/

@[expose] public section

namespace IntegrableSystems.JetHierarchy

open IntegrableSystems.CubeType

/-- At a regular diagonal root of a generically agreeing multi-affine rule, the gradient is rank
one (satisfies the Segre relations).  Jet tower Theorem 3. -/
alias rankOne_grad_of_genericAgree := O2Thm5Segre.rankOne_grad_of_genericAgree

/-- Under the regular-jet hypothesis, the first jet of a generically agreeing rule lies in the
torus stratum of the Segre cone: rank one with all eight entries nonzero. -/
alias regJet_firstJet := O2Thm5Segre.regJet_firstJet

/-- The first-jet normal form: a regular jet can be moved by the diagonal translation to a rule
whose gradient at `0` is the Segre vector of some `(p, q, r)`. -/
alias exists_normN_of_regJet := O2Thm5Cases.exists_normN_of_regJet

/-- The Segre vector `(pqr, qr, pr, pq, r, q, p, 1)` parametrising the torus stratum of the
Segre cone of first jets. -/
alias segreVec := O2Thm5Cases.segreVec

/-- **Zero kernel of `D_L` in degree `k`**: the degree-`k` kernel of the first-jet operator
vanishes on multi-affine forms.  The basic hypothesis of the rigidity argument. -/
alias KernelZero := O2Thm5Tower.KernelZero

/-- The linearised cross-ratio data `D_L(Q)` of a degree-`k` form `Q` against the rule `P`
(the entries `DL P Q j m`). -/
alias DL := O2Thm5Tower.DL

/-- A difference of two jets of order `n` is read off through `D_L`: the order-`n` jet of the
cross-ratio of `P'` minus that of `P` is `D_L` of the difference. -/
alias jet_sub_eq_DL := O2Thm5Tower.jet_sub_eq_DL

/-- **Rigidity** (jet tower Theorem 1(4)): two GA multi-affine rules with root `0` that agree in
degrees `≤ n₀` are equal if `D_L` has zero kernel in every degree `n₀ < k ≤ 8`. -/
alias eq_of_agree := O2Thm5Tower.eq_of_agree

end IntegrableSystems.JetHierarchy
