module

public import IntegrableSystems.Classification.CubeTypeO2PairTower
public import IntegrableSystems.Classification.CubeTypeO2PairTable
public import IntegrableSystems.Classification.CubeTypeO2Thm12FirstJet
public import IntegrableSystems.Classification.CubeTypeO2Thm12Pair

/-!
# Jet hierarchy: pair towers (two-rule systems)

Facade for the jet tower of a *pair* `(P_lo, P_up)` of rules, the lower and upper four cubes of a
4-cube (jet tower §13.1).  A pair is consistent if the four top values agree generically; the
**pair tower** is the vanishing of the cross-ratio dilation tower of the pair at the common root.

* `PairTower`: the definition.
* `pairTower_frame`, `pairTower_of_frame`, `pairTower_level`: the pair attached to a GA rule at
  a *level datum* (a translation by one value per level) has a vanishing tower (Proposition 8.1).
* `pairJetOne_of_pairTower`: first jets of a consistent pair satisfy the first-jet equations
  (Theorem 8.2).
* `pairJet_eq_zero`, `pairGens_eval_eq_zero`: the pair jet criterion (analogue of the
  point-jet criterion for pairs).
-/

@[expose] public section

namespace IntegrableSystems.JetHierarchy

open IntegrableSystems.CubeType

/-- **The dilation tower of a pair at the root `0` vanishes** (consistency of the pair at all
orders). -/
alias PairTower := O2PairTower.PairTower

/-- The translation of a rule `R` to the root `x₀`. -/
alias trAt := O2PairTower.trAt

/-- The pair of a generically agreeing rule, written in a level frame (level-wise Möbius
data), has a vanishing tower. -/
alias pairTower_frame := O2PairTower.pairTower_frame

/-- The pair of a level translation has a vanishing tower. -/
alias pairTower_of_frame := O2PairTower.pairTower_of_frame

/-- **The level-datum pair tower vanishes** (Proposition 8.1 and §13.1 of the jet tower). -/
alias pairTower_level := O2PairTower.pairTower_level

/-- The first-jet equations of a consistent pair (Theorem 8.2, homogeneous form). -/
alias PairJetOne := O2Thm12FirstJet.PairJetOne

/-- **First jets of a consistent pair** satisfy the first-jet equations. -/
alias pairJetOne_of_pairTower := O2Thm12FirstJet.pairJetOne_of_pairTower

/-- The cross-ratio expressions of a pair vanish in a level frame of a generically agreeing
rule. -/
alias crossG2_frame_eq_zero := O2Thm12Pair.crossG2_frame_eq_zero

/-- **Pair jet criterion**: the pair jets of a generically agreeing rule vanish. -/
alias pairJet_eq_zero := O2Thm12Pair.pairJet_eq_zero

/-- The pair-jet generators evaluate to zero at the coefficients of a generically agreeing rule. -/
alias pairGens_eval_eq_zero := O2Thm12Pair.pairGens_eval_eq_zero

end IntegrableSystems.JetHierarchy
