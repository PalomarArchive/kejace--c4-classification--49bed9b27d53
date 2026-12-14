module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm48Pair

/-!
# S1: generic points for §48 (O2F-73)

The pair relation of `CubeTypeO2ConjS1Thm48Pair` at points of `L = Frac K[x, y, t]` whose
coordinates are `0` or the three variables; the lower tops are quotients `N/D` of polynomials.

* `t48ι : K →+* L`, `t48xv`, `t48yv`, `t48tv`.
* `t48Rel`: the conclusion of `t48pairRel_map` at every such point (`t48rel_of_pairCons`).
* The face functions of Lemma 48.1: numerators `t48nA`, `t48nB`, `t48nC` and denominators `t48dA`, `t48dB`, `t48dC`
  (slots `2,3,6`, `1,2,4`, `1,3,5`), and the level-two top `t48nW / t48dW` (`ε₂Θ`).
* Pull-back tools: an identity `algebraMap A L P = 0` gives `eval p P = 0` at every `p : K³`.

Theorem 48.2 itself: `CubeTypeO2ConjS1Thm48Proof`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2PairTable
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

/-- The fraction field of `K[x, y, t]`. -/
abbrev t48LF (K : Type*) [Field K] := FractionRing (MvPolynomial (Fin 3) K)

/-- `K → L`. -/
abbrev t48ι : K →+* t48LF K := (algebraMap (MvPolynomial (Fin 3) K) (t48LF K)).comp C

/-- `A → L`. -/
abbrev t48αL : MvPolynomial (Fin 3) K →+* t48LF K := algebraMap (MvPolynomial (Fin 3) K) (t48LF K)

theorem t48αL_injective : Function.Injective (t48αL (K := K)) :=
  IsFractionRing.injective (MvPolynomial (Fin 3) K) (t48LF K)

theorem t48αL_ne_zero {P : MvPolynomial (Fin 3) K} (p : Fin 3 → K) (h : eval p P ≠ 0) : t48αL P ≠ 0 := by
  intro h0
  apply h
  rw [show P = 0 from t48αL_injective (by rw [h0, map_zero]), map_zero]

theorem t48eval_eq_zero_of_αL {P : MvPolynomial (Fin 3) K} (h : t48αL P = 0) (p : Fin 3 → K) :
    eval p P = 0 := by
  rw [show P = 0 from t48αL_injective (by rw [h, map_zero]), map_zero]

theorem t48ι_eq_zero {a : K} (h : t48ι a = 0) : a = 0 := (map_eq_zero_iff _ (t48ι (K := K)).injective).mp h

/-! ## The relation at the generic points -/

section t48Rel

variable (l l' : Fin 4 → K) (e e' : Fin 3 → K) (κ κ' : Fin 2 → Fin 2 → K)

/-- The pair relation at every point of `A¹¹` with lower tops `N/D`. -/
def t48Rel : Prop :=
  ∀ (zA : Fin 11 → MvPolynomial (Fin 3) K) (Nv Dv : Fin 4 → MvPolynomial (Fin 3) K),
    (∀ ℓ, Dv ℓ ≠ 0) →
    (∀ ℓ, t48SV (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) (lowerVecVal zA 0 ℓ) * Dv ℓ =
      Nv ℓ * t48linV (C ∘ l) (lowerVecVal zA 0 ℓ)) →
    (∀ ℓ, t48linV (C ∘ l) (lowerVecVal zA 0 ℓ) ≠ 0) → ∀ i j,
    t48SV (t48ι ∘ l') (t48ι ∘ e') (fun a b ↦ t48ι (κ' a b)) (t48upv (t48αL ∘ zA) (fun ℓ ↦ t48αL (Nv ℓ) / t48αL (Dv ℓ)) i) *
        t48linV (t48ι ∘ l') (t48upv (t48αL ∘ zA) (fun ℓ ↦ t48αL (Nv ℓ) / t48αL (Dv ℓ)) j) =
      t48SV (t48ι ∘ l') (t48ι ∘ e') (fun a b ↦ t48ι (κ' a b)) (t48upv (t48αL ∘ zA) (fun ℓ ↦ t48αL (Nv ℓ) / t48αL (Dv ℓ)) j) *
        t48linV (t48ι ∘ l') (t48upv (t48αL ∘ zA) (fun ℓ ↦ t48αL (Nv ℓ) / t48αL (Dv ℓ)) i)

theorem t48lowerVecVal_comp (zA : Fin 11 → MvPolynomial (Fin 3) K) (ℓ : Fin 4) :
    lowerVecVal (t48αL ∘ zA) 0 ℓ = t48αL ∘ lowerVecVal zA 0 ℓ := by
  fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]

theorem t48linV_comp (l : Fin 4 → K) (zA : Fin 11 → MvPolynomial (Fin 3) K) (ℓ : Fin 4) :
    t48linV (t48ι ∘ l) (lowerVecVal (t48αL ∘ zA) 0 ℓ) = t48αL (t48linV (C ∘ l) (lowerVecVal zA 0 ℓ)) := by
  rw [t48lowerVecVal_comp, t48map_linV]; rfl

theorem t48SV_comp (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K)
    (zA : Fin 11 → MvPolynomial (Fin 3) K) (ℓ : Fin 4) :
    t48SV (t48ι ∘ l) (t48ι ∘ e) (fun a b ↦ t48ι (κ a b)) (lowerVecVal (t48αL ∘ zA) 0 ℓ) =
      t48αL (t48SV (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) (lowerVecVal zA 0 ℓ)) := by
  rw [t48lowerVecVal_comp, t48map_SV]; rfl

theorem t48rel_of_pairCons {l l' : Fin 4 → K} {e e' : Fin 3 → K} {κ κ' : Fin 2 → Fin 2 → K}
    (hl : ∀ v, lam6 l v ≠ 0) (hl' : ∀ v, lam6 l' v ≠ 0)
    (h : PairCons (bRule l e κ) (bRule l' e' κ')) : t48Rel l l' e e' κ κ' := by
  intro zA Nv Dv hD hS hlin i j
  refine t48pairRel_map t48ι hl hl' h (t48αL ∘ zA) (fun ℓ ↦ t48αL (Nv ℓ) / t48αL (Dv ℓ)) (fun ℓ ↦ ?_)
    (fun ℓ ↦ ?_) i j
  · rw [t48linV_comp]
    exact fun h0 ↦ hlin ℓ (t48αL_injective (by rw [h0, map_zero]))
  · have hD' : t48αL (Dv ℓ) ≠ 0 := fun h0 ↦ hD ℓ (t48αL_injective (by rw [h0, map_zero]))
    rw [t48linV_comp, t48SV_comp, div_mul_eq_mul_div, eq_div_iff hD', ← map_mul, ← map_mul, hS]

end t48Rel

/-! ## Face functions -/

section Face

variable {R : Type*} [CommRing R] (l : Fin 4 → R) (e : Fin 3 → R) (κ : Fin 2 → Fin 2 → R) (x y t : R)

/-- Numerator of the face function on slots `2, 3, 6` (paper `h`). -/
def t48nA : R := -(e 1 * l 0 * x * y) +
  t * y * (-(e 1 * l 2) - e 1 * l 3 - e 2 * l 0 - e 2 * l 1 - κ 0 0 - κ 0 1 - κ 1 0 - κ 1 1) +
  t * x * (e 2 * l 1 + κ 1 0 + κ 1 1)
/-- Denominator `λ₂x + λ₃y + λ₆t`. -/
def t48dA : R := l 1 * x - (l 0 + l 1) * y - (l 2 + l 3) * t
/-- Numerator of the face function on slots `1, 2, 4` (paper `h′`). -/
def t48nB : R := e 1 * (l 0 + l 1) * x * y - κ 0 0 * t * x - κ 1 0 * t * y
/-- Denominator `λ₁x + λ₂y + λ₄t`. -/
def t48dB : R := l 0 * x + l 1 * y + l 2 * t
/-- Numerator of the face function on slots `1, 3, 5` (paper `h″`). -/
def t48nC : R := -(e 1 * l 1 * x * y) + e 1 * l 3 * t * y - κ 0 1 * t * x + (κ 0 1 + κ 1 1) * t * y
/-- Denominator `λ₁x + λ₃y + λ₅t`. -/
def t48dC : R := l 0 * x - (l 0 + l 1) * y + l 3 * t
/-- Numerator of the level-two top `ε₂Θ`. -/
def t48nW : R := e 2 * ((l 2 + l 3) * x * y - l 2 * y * t - l 3 * x * t)
/-- Denominator of the level-two top. -/
def t48dW : R := l 2 * (x - t) + l 3 * (y - t)

end Face

/-- The three variables of `A`. -/
abbrev t48X0 : MvPolynomial (Fin 3) K := X 0
abbrev t48X1 : MvPolynomial (Fin 3) K := X 1
abbrev t48X2 : MvPolynomial (Fin 3) K := X 2

end

end IntegrableSystems.CubeType.O2ConjS1
