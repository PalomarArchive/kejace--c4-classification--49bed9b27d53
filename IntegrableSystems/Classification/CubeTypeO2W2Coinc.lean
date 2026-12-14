module

public import IntegrableSystems.Classification.CubeTypeO2ConjS2Defs

/-!
# Coincidence reductions on `W₂`; uniqueness of the normal form

Ticket O2F-31 of `docs/formalization/o2-tickets.json`: the nine double-coincidence and six
single-coincidence reductions of `w2Poly F` (Lemmas 17.1, 18.1, 19.3 of the jet tower) and
`w2Poly_injective`, the uniqueness half of Theorem 13 (2).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS2

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2LevelIdeal

noncomputable section

variable {K : Type*} [Field K]

def muV : Fin 3 → Fin 2 → K := ![![1, 0], ![0, 1], ![1, 1]]
def loRep : Fin 3 → Fin 8 := ![3, 3, 2]
def loU : Fin 3 → Fin 8 := ![2, 1, 1]
def loOdd : Fin 3 → Fin 8 := ![1, 2, 3]
def upRep : Fin 3 → Fin 8 := ![6, 6, 5]
def upW : Fin 3 → Fin 8 := ![5, 4, 4]
def upOdd : Fin 3 → Fin 8 := ![4, 5, 6]
def cSign (p : Fin 3) : K := if p = 2 then -1 else 1

theorem aeval_update_update (lr lu ur uw : Fin 8) (P : MvPolynomial (Fin 8) K) :
    aeval (Function.update (Function.update X lr (X lu)) ur (X uw)) P =
      rename (Function.update (Function.update id lr lu) ur uw) P := by
  have : (Function.update (Function.update X lr (X lu)) ur (X uw) :
      Fin 8 → MvPolynomial (Fin 8) K) =
      fun k ↦ X (Function.update (Function.update id lr lu) ur uw k) := by
    funext k
    simp only [Function.update_apply]
    split_ifs <;> simp
  rw [this, rename_eq_aeval]; rfl

theorem aeval_update_one (r w : Fin 8) (P : MvPolynomial (Fin 8) K) :
    aeval (Function.update X r (X w)) P = rename (Function.update id r w) P := by
  have : (Function.update X r (X w) : Fin 8 → MvPolynomial (Fin 8) K) =
      fun k ↦ X (Function.update id r w k) := by
    funext k
    simp only [Function.update_apply]
    split_ifs <;> simp
  rw [this, rename_eq_aeval]; rfl

theorem rename_comp_vec (f : Fin 8 → Fin 8) (a b c d : Fin 8) (P : MvPolynomial (Fin 4) K) :
    rename (f ∘ ![a, b, c, d]) P = rename ![f a, f b, f c, f d] P := by
  congr 2
  funext k
  fin_cases k <;> rfl

theorem w2Poly_coinc2 (F : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K) (p q : Fin 3) :
    aeval (Function.update (Function.update X (loRep p) (X (loU p))) (upRep q) (X (upW q))) (w2Poly F) =
      C (cSign p * cSign q) * (X (loOdd p) - X (loU p)) * (X (upOdd q) - X (upW q)) *
        rename ![0, loU p, upW q, 7] (∑ a, ∑ b, C (muV p a * muV q b) * F a b) := by
  rw [aeval_update_update]
  fin_cases p <;> fin_cases q <;>
  simp only [w2Poly, map_mul, Fin.sum_univ_two, dl, dl', levelArgs, barSlot, barSlot', loRep, loU, upRep, upW, loOdd, upOdd, cSign, muV] <;>
  simp [rename_comp_vec] <;> ring

theorem w2Poly_coincUp (F : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K) (q : Fin 3) :
    aeval (Function.update X (upRep q) (X (upW q))) (w2Poly F) =
      C (cSign q) * (X (upOdd q) - X (upW q)) *
        ((X 1 - X 3) * rename ![0, 2, upW q, 7] (∑ b, C (muV q b) * F 0 b) +
         (X 2 - X 3) * rename ![0, 1, upW q, 7] (∑ b, C (muV q b) * F 1 b)) := by
  rw [aeval_update_one]
  fin_cases q <;>
  simp only [w2Poly, Fin.sum_univ_two, dl, dl', levelArgs, barSlot, barSlot',
    upRep, upW, upOdd, cSign, muV] <;>
  simp [rename_comp_vec] <;> ring

theorem w2Poly_coincLo (F : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K) (p : Fin 3) :
    aeval (Function.update X (loRep p) (X (loU p))) (w2Poly F) =
      C (cSign p) * (X (loOdd p) - X (loU p)) *
        ((X 4 - X 6) * rename ![0, loU p, 5, 7] (∑ a, C (muV p a) * F a 0) +
         (X 5 - X 6) * rename ![0, loU p, 4, 7] (∑ a, C (muV p a) * F a 1)) := by
  rw [aeval_update_one]
  fin_cases p <;>
  simp only [w2Poly, Fin.sum_univ_two, dl, dl', levelArgs, barSlot, barSlot',
    loRep, loU, loOdd, cSign, muV] <;>
  simp [rename_comp_vec] <;> ring

theorem coinc2_eq {F G : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K} (h : w2Poly F = w2Poly G)
    (p q : Fin 3) (h1 : (X (loOdd p) - X (loU p) : MvPolynomial (Fin 8) K) ≠ 0)
    (h2 : (X (upOdd q) - X (upW q) : MvPolynomial (Fin 8) K) ≠ 0) :
    rename ![0, loU p, upW q, 7] (∑ a, ∑ b, C (muV p a * muV q b) * F a b) =
      rename ![0, loU p, upW q, 7] (∑ a, ∑ b, C (muV p a * muV q b) * G a b) := by
  have e := w2Poly_coinc2 F p q
  rw [h, w2Poly_coinc2 G p q] at e
  have hc : (C (cSign p * cSign q) : MvPolynomial (Fin 8) K) ≠ 0 := by
    rw [Ne, C_eq_zero]; unfold cSign; split_ifs <;> simp
  exact (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hc h1) h2) e).symm

/-- The corner `(p, q) = (a, b)` of the double coincidence isolates `F a b`. -/
theorem w2Poly_injective {F G : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K}
    (h : w2Poly F = w2Poly G) : F = G := by
  have hX : ∀ i j : Fin 8, i ≠ j → (X i - X j : MvPolynomial (Fin 8) K) ≠ 0 :=
    fun i j hij ↦ sub_ne_zero.mpr fun h ↦ hij (X_injective h)
  funext a b
  fin_cases a <;> fin_cases b
  · have e := coinc2_eq h 0 0 (hX _ _ (by decide)) (hX _ _ (by decide))
    simp [muV, Fin.sum_univ_two] at e
    exact rename_injective _ (by unfold loU upW; decide) e
  · have e := coinc2_eq h 0 1 (hX _ _ (by decide)) (hX _ _ (by decide))
    simp [muV, Fin.sum_univ_two] at e
    exact rename_injective _ (by unfold loU upW; decide) e
  · have e := coinc2_eq h 1 0 (hX _ _ (by decide)) (hX _ _ (by decide))
    simp [muV, Fin.sum_univ_two] at e
    exact rename_injective _ (by unfold loU upW; decide) e
  · have e := coinc2_eq h 1 1 (hX _ _ (by decide)) (hX _ _ (by decide))
    simp [muV, Fin.sum_univ_two] at e
    exact rename_injective _ (by unfold loU upW; decide) e

end
end IntegrableSystems.CubeType.O2ConjS2
