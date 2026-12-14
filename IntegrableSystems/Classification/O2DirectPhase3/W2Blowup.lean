module

public import IntegrableSystems.Classification.O2DirectPhase3.W2BlowupParity
public import IntegrableSystems.Classification.O2DirectPhase2.Phase2Main

@[expose] public section
namespace IntegrableSystems.CubeType.O2DirectPhase3
open MvPolynomial O2DirectPhase2
noncomputable section
variable {K : Type*} [Field K]

theorem o2TriRankLE2_of_mem_W2 [Infinite K] (h : W2NonCaseJClosure K)
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P)) (hW : MemW2 P) :
    O2TriRankLE2 P :=
  Or.inl (parityRankLE2_of_mem_W2 h hirr hMA hvars hGA hW)

end

end IntegrableSystems.CubeType.O2DirectPhase3
