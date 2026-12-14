module

public import IntegrableSystems.Classification.CubeTypeSymmetryCore
public import IntegrableSystems.Classification.SchwarzianBKP.Consistency

@[expose] public section
namespace IntegrableSystems.CubeType.Symmetry
open Multiaffine
variable {K : Type*}

/-- **The Schwarzian BKP equation agrees generically** in characteristic `0` (witness
`regPoly schwarzianBKP`, nonzero at the `sampleA` coordinates). -/
theorem genericAgree_schwarzianBKP [Field K] [CharZero K] :
    GenericAgree (schwarzianBKP (K := K)) := by
  refine ⟨regPoly schwarzianBKP, fun h ↦ ?_, fun z hz ↦ ?_⟩
  · have := (eval_regPoly_ne_zero_iff schwarzianBKP_multiAffine sampleCoords).mpr
      (sampleCoords_regular (K := K))
    rw [h, map_zero] at this
    exact this rfl
  · have hreg := (eval_regPoly_ne_zero_iff schwarzianBKP_multiAffine z).mp hz
    exact ⟨hreg, schwarzianBKP_agree _ hreg⟩

/-- **Tsarev–Wolf Theorem 2 for the class `(−−−)`**, characteristic `0`: a `(−−−)`-signed
multi-affine polynomial agrees generically on the four-cube iff it is nonzero. -/
theorem genericAgree_residual_mmm_iff [Field K] [CharZero K] {c : Coefficients (Fin 8) K}
    (hc : c ∈ symmetrySpace K ![true, true, true]) :
    GenericAgree (residual c) ↔ c ≠ 0 := by
  rw [symmetrySpace_mmm_eq_span two_ne_zero, Submodule.mem_span_singleton] at hc
  obtain ⟨a, rfl⟩ := hc
  have hres : residual (a • bkpCoeff (K := K)) = fun f ↦ a * schwarzianBKP f := by
    funext f
    rw [← residual_bkpCoeff, ← residual_mul_left]
    rfl
  rw [hres]
  constructor
  · rintro ⟨g, hg, hgz⟩ h0
    obtain ⟨z, hz⟩ := exists_eval_ne_zero_iff.mpr hg
    have ha : a = 0 := by
      by_contra ha
      exact smul_ne_zero ha bkpCoeff_ne_zero h0
    have := (hgz z hz).1.1
    simp [slope, ha] at this
  · intro h0
    have ha : a ≠ 0 := by
      rintro rfl
      exact h0 (zero_smul _ _)
    exact (genericAgree_smul_iff ha _).mpr genericAgree_schwarzianBKP

end IntegrableSystems.CubeType.Symmetry
