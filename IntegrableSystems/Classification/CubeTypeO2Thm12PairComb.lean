module

public import IntegrableSystems.Classification.CubeTypeO2Thm12PairParam

/-!
# Theorem 9: combined generators for pair kernel certificates

Notes `docs/conjectures/o2-thm12-lean.md`. A certificate may use, instead of the point generators
`G` themselves, fixed integer combinations `S = ∑ w · G[i]` (the z-row sums of the CAS lane). They
vanish wherever `G` does (`GensVanish2.comb`). `segre2BF`: the first jet on the line `p = 1`. The chain then multiplies only the short combined
generators by its polynomial cofactors.

Not claimed: any kernel computation.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12PairComb

open JetCert TropicalCross O2Thm5Param O2Thm12PairParam

/-- The symbolic first jet `L_{1,q,1}` on the line `p = 1` of Theorem 10 (b) (`q` the variable
`257`): `segreVec 1 q 1`. -/
def segre2BF : Fin 8 → FPoly :=
  ![[(1, [(257, 1)])], [(1, [(257, 1)])], [(1, [])], [(1, [(257, 1)])], [(1, [])], [(1, [(257, 1)])],
    [(1, [])], [(1, [])]]

/-- `S = ∑ src · G[i]` (checked by normal forms). -/
def combOk (G : List FPoly) (S : FPoly) (src : List (ℕ × FPoly)) : Bool :=
  (padd (lincomb G src) (FPoly.neg S)).isEmpty

theorem GensVanish2.comb {K : Type*} [Field K] {lin : Fin 8 → FPoly} {k : ℕ} {θ : ℕ → K}
    {G : List FPoly} (h : GensVanish2 lin k θ G) {Ss : List (FPoly × List (ℕ × FPoly))}
    (hok : Ss.all (fun x ↦ combOk G x.1 x.2) = true) : GensVanish2 lin k θ (Ss.map Prod.fst) := by
  intro Plo Pup Qlo Qup hgl hgu hQlh hQuh hQl hQu hDL g hg
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
  have hc := List.all_eq_true.mp hok x hx
  simp only [combOk, List.isEmpty_iff] at hc
  have h0 := congrArg (fun p ↦ FPoly.eval p (mixV2 θ (coefOf Qlo) (coefOf Qup))) hc
  simp only [eval_padd, FPoly.eval_neg, FPoly.eval_nil,
    eval_lincomb_eq_zero (h Plo Pup Qlo Qup hgl hgu hQlh hQuh hQl hQu hDL)] at h0
  linear_combination -h0

end IntegrableSystems.CubeType.O2Thm12PairComb
