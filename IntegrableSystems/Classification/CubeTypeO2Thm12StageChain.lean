module

public import IntegrableSystems.Classification.CubeTypeO2Thm12PairStage

/-!
# Theorem 10: splitting stage certificates over modules

Notes `docs/conjectures/o2-thm12-lean.md`. `chainOk_append` splits an accepted chain
(`JetCert.chainOk`) into segments, each checked from the facts of the earlier ones, so that a stage
certificate can be checked in several modules. `pairOrderGens_cons'` assembles the point checks.

Not claimed: any certificate.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12PairStage

open JetCert TropicalCross

theorem chainOk_append (gens : List FPoly) :
    ∀ (facts : List FPoly) (l l' : List Step),
      chainOk gens facts (l ++ l') = (chainOk gens facts l && chainOk gens (facts ++ l.map Step.g) l')
  | facts, [], l' => by simp [chainOk]
  | facts, st :: l, l' => by
    simp only [List.cons_append, chainOk, chainOk_append gens (facts ++ [st.g]) l l', Bool.and_assoc,
      List.map_cons, List.append_assoc, List.nil_append]

theorem pairOrderGens_cons' (N : ℕ) (Llo Lup : List (List (Fin 8) × FPoly)) (y : Fin 11 → ℤ)
    (ys : List (Fin 11 → ℤ)) :
    pairOrderGens N Llo Lup (y :: ys) = pairOrderGens N Llo Lup [y] ++ pairOrderGens N Llo Lup ys := by
  simp [pairOrderGens]

end IntegrableSystems.CubeType.O2Thm12PairStage
