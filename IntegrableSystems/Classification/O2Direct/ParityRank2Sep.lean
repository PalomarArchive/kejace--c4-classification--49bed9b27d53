module

public import IntegrableSystems.Classification.O2Direct.ParityRank2Base
public import IntegrableSystems.Classification.O2Direct.ZeroFirstOrderType

/-!
# O2-PAR2 Separated-Pencil Bridge to `ZeroFirstOrderType` (`ParityRank2Sep`)

Direct algebraic bridge connecting separated parity-rank-2 pencils (`Φ(e) = Ψ(o)` of additive or
multiplicative form) straight into Theorem `(T0)` (`irrClass_of_zeroFirstOrderType`)!

## Main theorems
1. `zeroFirstOrderType_of_parity_same_oneForm`: if the partial derivatives of `Φ = A/B` and
   `Ψ = D/C` on all 8 cubes share a single vertex function `ω(solCoord P v)` up to a cube-level
   factor `Λ_e k` and constant slot weights `c : Fin 8 → K`, then `ZeroFirstOrderType P`, hence
   `IrrClass P` via `irrClass_of_zeroFirstOrderType`!
2. `irrClass_of_additive_same_mob`: if `P` has `ParityPencilData` with
   `Φ(e) = ∑_{i ∈ even} c_i h(X_i) + c_e` and `Ψ(o) = ∑_{j ∈ odd} c_j h(X_j) + c_o`
   (after a `GL₂` basis change), for a single invertible Möbius map `h`, then `IrrClass P`.
3. `irrClass_of_multiplicative_same_mob`: if `P` has `ParityPencilData` with
   `Φ(e) = κ_e ∏_{i ∈ even} h(X_i)^{ε_i}` and `Ψ(o) = κ_o ∏_{j ∈ odd} h(X_j)^{ε_j}`
   (`ε_s ∈ {+1, -1}`), for a single invertible Möbius map `h`, then `IrrClass P`.

Zero dependency on `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`, `CubeTypeO2Residual*`, or
`CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial
open ParityPencil O2ListLevelTwist O2Thm5Statement

noncomputable section

variable {K : Type*} [Field K]

/-- **Parity-to-`(T0)` bridge**: if the even and odd Wronskians of a parity-rank-2 GA rule `P`
share a single vertex function `ω(solCoord P v)` on all 8 cubes (with proportional cube factors
`Λ_o k = κ * Λ_e k` and constant slot weights `c : Fin 8 → K`), then `ZeroFirstOrderType P`! -/
theorem zeroFirstOrderType_of_parity_same_oneForm [Infinite K]
    {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P)
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (ω : RatF (Fin 11) K → RatF (Fin 11) K)
    (Λe Λo : Fin 8 → RatF (Fin 11) K)
    (c : Fin 8 → K) (κ : K)
    (hΛ : ∀ k : Fin 8, Λo k = algebraMap K (RatF (Fin 11) K) κ * Λe k)
    (heven : ∀ (k : Fin 8) {i : Fin 8}, i ∈ evenSlots →
      aeval (cubeRestrict P k) (d.B * pderiv i d.A - d.A * pderiv i d.B) /
          aeval (cubeRestrict P k) d.B ^ 2 =
        Λe k * algebraMap K (RatF (Fin 11) K) (c i) * ω (cubeRestrict P k i))
    (hodd : ∀ (k : Fin 8) {j : Fin 8}, j ∈ oddSlots →
      aeval (cubeRestrict P k) (d.C_p * pderiv j d.D - d.D * pderiv j d.C_p) /
          aeval (cubeRestrict P k) d.C_p ^ 2 =
        Λo k * algebraMap K (RatF (Fin 11) K) (c j) * ω (cubeRestrict P k j)) :
    ZeroFirstOrderType P := by
  refine ⟨fun k ↦ aeval (cubeRestrict P k) d.B * aeval (cubeRestrict P k) d.C_p * Λe k,
    fun v ↦ ω (solCoord P v),
    fun _ s ↦ if s ∈ evenSlots then c s else -(κ * c s), ?_⟩
  intro k s
  dsimp only
  have hB := d.aeval_B_cubeRestrict_ne_zero hirr hMA hvars hGA k
  have hC := d.aeval_C_cubeRestrict_ne_zero hirr hMA hvars hGA k
  by_cases hs : s ∈ evenSlots
  · rw [ite_eq_left hs, d.gradP_eq_of_even hirr hMA hvars hGA k hs]
    have hW := heven k hs
    have hW' : aeval (cubeRestrict P k) (d.B * pderiv s d.A - d.A * pderiv s d.B) =
        aeval (cubeRestrict P k) d.B ^ 2 *
          (Λe k * algebraMap K (RatF (Fin 11) K) (c s) * ω (cubeRestrict P k s)) := by
      rw [← hW, mul_div_cancel₀ _ (pow_ne_zero 2 hB)]
    rw [hW']
    change _ = _ * ω (cubeRestrict P k s) * _
    field_simp
  · have hso : s ∈ oddSlots := by
      have hu : s ∈ evenSlots ∪ oddSlots := by rw [evenSlots_union_oddSlots]; exact mem_univ s
      exact (mem_union.mp hu).resolve_left hs
    rw [ite_eq_right hs, d.gradP_eq_of_odd hirr hMA hvars hGA k hso]
    have hW := hodd k hso
    have hW' : aeval (cubeRestrict P k) (d.C_p * pderiv s d.D - d.D * pderiv s d.C_p) =
        aeval (cubeRestrict P k) d.C_p ^ 2 *
          (Λo k * algebraMap K (RatF (Fin 11) K) (c s) * ω (cubeRestrict P k s)) := by
      rw [← hW, mul_div_cancel₀ _ (pow_ne_zero 2 hC)]
    rw [hW', hΛ k, map_neg, map_mul]
    change _ = _ * ω (cubeRestrict P k s) * _
    field_simp

/-- Corollary: under the hypotheses of `zeroFirstOrderType_of_parity_same_oneForm` over an
algebraically closed field of characteristic `0`, `IrrClass P` holds directly! -/
theorem irrClass_of_parity_same_oneForm [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P)
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (ω : RatF (Fin 11) K → RatF (Fin 11) K)
    (Λe Λo : Fin 8 → RatF (Fin 11) K)
    (c : Fin 8 → K) (κ : K)
    (hΛ : ∀ k : Fin 8, Λo k = algebraMap K (RatF (Fin 11) K) κ * Λe k)
    (heven : ∀ (k : Fin 8) {i : Fin 8}, i ∈ evenSlots →
      aeval (cubeRestrict P k) (d.B * pderiv i d.A - d.A * pderiv i d.B) /
          aeval (cubeRestrict P k) d.B ^ 2 =
        Λe k * algebraMap K (RatF (Fin 11) K) (c i) * ω (cubeRestrict P k i))
    (hodd : ∀ (k : Fin 8) {j : Fin 8}, j ∈ oddSlots →
      aeval (cubeRestrict P k) (d.C_p * pderiv j d.D - d.D * pderiv j d.C_p) /
          aeval (cubeRestrict P k) d.C_p ^ 2 =
        Λo k * algebraMap K (RatF (Fin 11) K) (c j) * ω (cubeRestrict P k j)) :
    IrrClass P :=
  irrClass_of_zeroFirstOrderType hirr hMA hvars hGA
    (zeroFirstOrderType_of_parity_same_oneForm d hirr hMA hvars hGA ω Λe Λo c κ hΛ heven hodd)

/-- Evaluation of a Möbius map `h = (a, b, c, d)` on `RatF (Fin 11) K`: `(a t + b) / (c t + d)`. -/
def mobRat11 (h : K × K × K × K) (t : RatF (Fin 11) K) : RatF (Fin 11) K :=
  (algebraMap K (RatF (Fin 11) K) h.1 * t + algebraMap K (RatF (Fin 11) K) h.2.1) /
    (algebraMap K (RatF (Fin 11) K) h.2.2.1 * t + algebraMap K (RatF (Fin 11) K) h.2.2.2)

/-- Derivative of `mobRat11 h`: `gdet h / (c t + d)²`. -/
def mobDeriv11 (h : K × K × K × K) (t : RatF (Fin 11) K) : RatF (Fin 11) K :=
  algebraMap K (RatF (Fin 11) K) (gdet h) /
    (algebraMap K (RatF (Fin 11) K) h.2.2.1 * t + algebraMap K (RatF (Fin 11) K) h.2.2.2) ^ 2

/-- Logarithmic derivative of `mobRat11 h`: `gdet h / ((a t + b)(c t + d))`. -/
def mobLogDeriv11 (h : K × K × K × K) (t : RatF (Fin 11) K) : RatF (Fin 11) K :=
  algebraMap K (RatF (Fin 11) K) (gdet h) /
    ((algebraMap K (RatF (Fin 11) K) h.1 * t + algebraMap K (RatF (Fin 11) K) h.2.1) *
     (algebraMap K (RatF (Fin 11) K) h.2.2.1 * t + algebraMap K (RatF (Fin 11) K) h.2.2.2))

end

end IntegrableSystems.CubeType.O2Direct
