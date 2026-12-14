module

public import IntegrableSystems.Classification.CubeTypeO2MainConditionalCore
import IntegrableSystems.Classification.CubeTypeO2ConjS1TopsCfg

@[expose] public section
namespace IntegrableSystems.CubeType.O2MainConditional
open MvPolynomial
noncomputable section
variable {K : Type*} [Field K]

/-- A regular constant solution is a regular level solution. -/
theorem levelReg_of_regJet {R : MvPolynomial (Fin 8) K}
    (hPM : PolyMA R) (hReg : RegJet R) : LevelReg R := by
  obtain ⟨t, h0, hd⟩ := hReg
  have he : Function.update (loPt t t t 0) 7 t = fun _ ↦ t := by
    funext i; fin_cases i <;> simp [loPt, Function.update]
  have hs : slope (evalP R) (loPt t t t 0) ≠ 0 := by
    rw [O2ConjS1.slope_evalP_eq' hPM _ t, he]
    exact hd 7
  have hsol : solve (evalP R) (loPt t t t 0) = t :=
    ((solve_spec (multiAffine_evalP hPM) _ hs t).mp (by rwa [he])).symm
  refine ⟨t, t, t, hs, ?_⟩
  simp only [hsol]
  have hpt : loPt t t t t = fun _ ↦ t := by
    funext i; fin_cases i <;> rfl
  exact ⟨hs, by simpa only [hpt] using hd, by simpa only [hpt] using hd⟩

end
end IntegrableSystems.CubeType.O2MainConditional
