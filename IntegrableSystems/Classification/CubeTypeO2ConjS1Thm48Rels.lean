module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm48Gen

/-!
# S1: the §48 relations at the eleven subspaces (O2F-73)

Each `relF…`/`relG…`/`relK_01` is the pair relation of `t48Rel` at one point of `L = Frac K[x, y, t]`
(the coordinate subspaces `F_{ss′}`, `G_s` of §48, and one rational point of `G`), with the
lower tops the face functions `t48uL = h`, `t48vL = h′`, `t48wL = h″` and `t48WL = ε₂Θ`. The right-hand sides
were found with sympy (restricted before expanding) and are checked by `linear_combination`.

Theorem 48.2 itself: `CubeTypeO2ConjS1Thm48Proof`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2PairTable
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

theorem t48ne_zero_of_eval {P : MvPolynomial (Fin 3) K} (p : Fin 3 → K) (h : eval p P ≠ 0) : P ≠ 0 := by
  rintro rfl; simp at h

theorem t48lamFacts {l : Fin 4 → K} (hl : ∀ v, lam6 l v ≠ 0) :
    l 0 ≠ 0 ∧ l 1 ≠ 0 ∧ l 0 + l 1 ≠ 0 ∧ l 2 ≠ 0 ∧ l 3 ≠ 0 ∧ l 2 + l 3 ≠ 0 := by
  have h0 := hl 0; have h1 := hl 1; have h2 := hl 2; have h3 := hl 3; have h4 := hl 4
  have h5 := hl 5
  simp only [lam6, Fin.isValue, Matrix.cons_val] at h0 h1 h2 h3 h4 h5
  refine ⟨h0, h1, fun h ↦ h2 (by linear_combination -h), h3, h4, fun h ↦ h5 (by linear_combination -h)⟩

/-- `x`, `y`, `t` in `L`. -/
abbrev t48xv : t48LF K := t48αL t48X0
abbrev t48yv : t48LF K := t48αL t48X1
abbrev t48tv : t48LF K := t48αL t48X2

/-- The face function `h` (slots `2, 3, 6`) in `L`. -/
abbrev t48uL (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) : t48LF K :=
  t48αL (t48nA (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2) / t48αL (t48dA (C ∘ l) t48X0 t48X1 t48X2)
/-- The face function `h′` (slots `1, 2, 4`) in `L`. -/
abbrev t48vL (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) : t48LF K :=
  t48αL (t48nB (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2) / t48αL (t48dB (C ∘ l) t48X0 t48X1 t48X2)
/-- The face function `h″` (slots `1, 3, 5`) in `L`. -/
abbrev t48wL (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) : t48LF K :=
  t48αL (t48nC (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2) / t48αL (t48dC (C ∘ l) t48X0 t48X1 t48X2)
/-- The level-two top `ε₂Θ` in `L`. -/
abbrev t48WL (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) : t48LF K :=
  t48αL (t48nW (C ∘ l) (C ∘ e) t48X0 t48X1 t48X2) / t48αL (t48dW (C ∘ l) t48X0 t48X1 t48X2)

set_option hygiene false in
macro "t48_lin_hl" : tactic => `(tactic| (intro hh; first | exact hl0 (by linear_combination hh) | exact hl0 (by linear_combination -hh) | exact hl1 (by linear_combination hh) | exact hl1 (by linear_combination -hh) | exact hl01 (by linear_combination hh) | exact hl01 (by linear_combination -hh) | exact hl2 (by linear_combination hh) | exact hl2 (by linear_combination -hh) | exact hl3 (by linear_combination hh) | exact hl3 (by linear_combination -hh) | exact hl23 (by linear_combination hh) | exact hl23 (by linear_combination -hh)))

set_option hygiene false in
/-- Close `eval p P ≠ 0` for the slopes and denominators. -/
macro "t48_close_ne" : tactic => `(tactic| (simp [t48linV, lowerVecVal, t48dA, t48dB, t48dC, t48dW] <;> first | assumption | t48_lin_hl))

set_option hygiene false in
macro "t48_dnz" : tactic => `(tactic| first | exact t48ne_zero_of_eval ![0, 0, 1] (by t48_close_ne) | exact t48ne_zero_of_eval ![1, 0, 0] (by t48_close_ne))

macro "t48_hS_tac" : tactic => `(tactic| (simp [t48SV, t48linV, lowerVecVal, t48nA, t48nB, t48nC, t48nW, t48dA, t48dB, t48dC, t48dW,
  -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring))

set_option hygiene false in
macro "t48_hS_tacK" : tactic => `(tactic| (simp [t48SV, t48linV, lowerVecVal, he2,
  -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring))

section Rels

variable {l l' : Fin 4 → K} {e e' : Fin 3 → K} {κ κ' : Fin 2 → Fin 2 → K}

theorem relF34_01 (hl : ∀ v, lam6 l v ≠ 0) (hR : t48Rel l l' e e' κ κ') :
    t48ι (e' 0)*(t48xv - t48yv)*(t48tv*t48ι (l' 0) + (t48vL l e κ)*t48ι (l' 2) + (t48vL l e κ)*t48ι (l' 3))^2 = 0 := by
  have ⟨hl0, hl1, hl01, hl2, hl3, hl23⟩ := t48lamFacts hl
  have h := hR ![0, t48X0, t48X1, 0, 0, t48X2, 0, 0, 0, 0, 0] ![t48nB (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2, t48nB (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2, 0, 0] ![t48dB (C ∘ l) t48X0 t48X1 t48X2, t48dB (C ∘ l) t48X0 t48X1 t48X2, 1, 1]
    (by intro ℓ; fin_cases ℓ <;> t48_dnz) (by intro ℓ; fin_cases ℓ <;> t48_hS_tac)
    (by intro ℓ; fin_cases ℓ
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![0,1,0] (by t48_close_ne)) 0 1
  simp only [t48SV, t48linV, t48upv, t48wv, upLow, Function.comp_apply, Matrix.cons_val, map_zero, map_one,
    div_one] at h
  
  linear_combination h


theorem relF12_02 (hl : ∀ v, lam6 l v ≠ 0) (hf0 : e' 0 = 0) (hR : t48Rel l l' e e' κ κ') :
    -(t48uL l e κ)^2*(t48ι (l' 2) + t48ι (l' 3))*(t48tv*t48ι (e' 1)*t48ι (l' 2) + t48tv*t48ι (e' 2)*t48ι (l' 0) + t48tv*t48ι (e' 2)*t48ι (l' 1) + t48tv*t48ι (κ' 0 0) + t48tv*t48ι (κ' 1 0) + (t48uL l e κ)*t48ι (e' 2)*t48ι (l' 2)) = 0 := by
  have ⟨hl0, hl1, hl01, hl2, hl3, hl23⟩ := t48lamFacts hl
  have h := hR ![0, 0, 0, t48X0, t48X1, 0, 0, 0, 0, 0, t48X2] ![0, 0, t48nA (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2, t48nA (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2] ![1, 1, t48dA (C ∘ l) t48X0 t48X1 t48X2, t48dA (C ∘ l) t48X0 t48X1 t48X2]
    (by intro ℓ; fin_cases ℓ <;> t48_dnz) (by intro ℓ; fin_cases ℓ <;> t48_hS_tac)
    (by intro ℓ; fin_cases ℓ
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![0,1,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![0,0,1] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![0,0,1] (by t48_close_ne)) 0 2
  simp only [t48SV, t48linV, t48upv, t48wv, upLow, Function.comp_apply, Matrix.cons_val, map_zero, map_one,
    div_one] at h
  rw [hf0, map_zero] at h
  linear_combination h


theorem relF23_01 (hl : ∀ v, lam6 l v ≠ 0) (hf0 : e' 0 = 0) (hR : t48Rel l l' e e' κ κ') :
    -(t48wL l e κ)^2*t48ι (l' 3)*(t48tv*t48ι (e' 1)*t48ι (l' 2) + t48tv*t48ι (e' 2)*t48ι (l' 0) + t48tv*t48ι (e' 2)*t48ι (l' 1) + t48tv*t48ι (κ' 0 0) + t48tv*t48ι (κ' 1 0) + (t48wL l e κ)*t48ι (e' 2)*t48ι (l' 2)) = 0 := by
  have ⟨hl0, hl1, hl01, hl2, hl3, hl23⟩ := t48lamFacts hl
  have h := hR ![0, t48X0, 0, 0, t48X1, 0, 0, t48X2, 0, 0, 0] ![0, t48nC (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2, t48nC (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2, 0] ![1, t48dC (C ∘ l) t48X0 t48X1 t48X2, t48dC (C ∘ l) t48X0 t48X1 t48X2, 1]
    (by intro ℓ; fin_cases ℓ <;> t48_dnz) (by intro ℓ; fin_cases ℓ <;> t48_hS_tac)
    (by intro ℓ; fin_cases ℓ
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![0,1,0] (by t48_close_ne)) 0 1
  simp only [t48SV, t48linV, t48upv, t48wv, upLow, Function.comp_apply, Matrix.cons_val, map_zero, map_one,
    div_one] at h
  rw [hf0, map_zero] at h
  linear_combination h


theorem relF34_02 (hl : ∀ v, lam6 l v ≠ 0) (hf0 : e' 0 = 0) (hR : t48Rel l l' e e' κ κ') :
    -(t48vL l e κ)^2*t48ι (l' 2)*(t48tv*t48ι (κ' 0 0) + t48tv*t48ι (κ' 0 1) - (t48vL l e κ)*t48ι (e' 2)*t48ι (l' 2) - (t48vL l e κ)*t48ι (e' 2)*t48ι (l' 3)) = 0 := by
  have ⟨hl0, hl1, hl01, hl2, hl3, hl23⟩ := t48lamFacts hl
  have h := hR ![0, t48X0, t48X1, 0, 0, t48X2, 0, 0, 0, 0, 0] ![t48nB (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2, t48nB (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2, 0, 0] ![t48dB (C ∘ l) t48X0 t48X1 t48X2, t48dB (C ∘ l) t48X0 t48X1 t48X2, 1, 1]
    (by intro ℓ; fin_cases ℓ <;> t48_dnz) (by intro ℓ; fin_cases ℓ <;> t48_hS_tac)
    (by intro ℓ; fin_cases ℓ
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![0,1,0] (by t48_close_ne)) 0 2
  simp only [t48SV, t48linV, t48upv, t48wv, upLow, Function.comp_apply, Matrix.cons_val, map_zero, map_one,
    div_one] at h
  rw [hf0, map_zero] at h
  linear_combination h


theorem relF23_13 (hl : ∀ v, lam6 l v ≠ 0) (hf0 : e' 0 = 0) (hR : t48Rel l l' e e' κ κ') :
    (t48wL l e κ)^2*t48ι (l' 3)*(t48tv*t48ι (κ' 0 0) + t48tv*t48ι (κ' 0 1) - (t48wL l e κ)*t48ι (e' 2)*t48ι (l' 2) - (t48wL l e κ)*t48ι (e' 2)*t48ι (l' 3)) = 0 := by
  have ⟨hl0, hl1, hl01, hl2, hl3, hl23⟩ := t48lamFacts hl
  have h := hR ![0, t48X0, 0, 0, t48X1, 0, 0, t48X2, 0, 0, 0] ![0, t48nC (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2, t48nC (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2, 0] ![1, t48dC (C ∘ l) t48X0 t48X1 t48X2, t48dC (C ∘ l) t48X0 t48X1 t48X2, 1]
    (by intro ℓ; fin_cases ℓ <;> t48_dnz) (by intro ℓ; fin_cases ℓ <;> t48_hS_tac)
    (by intro ℓ; fin_cases ℓ
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![0,1,0] (by t48_close_ne)) 1 3
  simp only [t48SV, t48linV, t48upv, t48wv, upLow, Function.comp_apply, Matrix.cons_val, map_zero, map_one,
    div_one] at h
  rw [hf0, map_zero] at h
  linear_combination h


theorem relF14_01 (hl : ∀ v, lam6 l v ≠ 0) (hf0 : e' 0 = 0) (hR : t48Rel l l' e e' κ κ') :
    (t48uL l e κ)*t48ι (l' 2)*(t48tv*(t48uL l e κ)*t48ι (κ' 1 0) - t48tv*(t48vL l e κ)*t48ι (e' 2)*t48ι (l' 1) - t48tv*(t48vL l e κ)*t48ι (κ' 1 0) - t48tv*(t48vL l e κ)*t48ι (κ' 1 1) + (t48uL l e κ)*(t48vL l e κ)*t48ι (e' 2)*t48ι (l' 3)) = 0 := by
  have ⟨hl0, hl1, hl01, hl2, hl3, hl23⟩ := t48lamFacts hl
  have h := hR ![0, 0, t48X0, t48X1, 0, 0, 0, 0, t48X2, 0, 0] ![t48nA (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2, 0, 0, t48nB (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2] ![t48dA (C ∘ l) t48X0 t48X1 t48X2, 1, 1, t48dB (C ∘ l) t48X0 t48X1 t48X2]
    (by intro ℓ; fin_cases ℓ <;> t48_dnz) (by intro ℓ; fin_cases ℓ <;> t48_hS_tac)
    (by intro ℓ; fin_cases ℓ
        · exact t48ne_zero_of_eval ![0,0,1] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![0,1,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)) 0 1
  simp only [t48SV, t48linV, t48upv, t48wv, upLow, Function.comp_apply, Matrix.cons_val, map_zero, map_one,
    div_one] at h
  rw [hf0, map_zero] at h
  linear_combination h


theorem relF14_13 (hl : ∀ v, lam6 l v ≠ 0) (hf0 : e' 0 = 0) (hR : t48Rel l l' e e' κ κ') :
    (t48vL l e κ)*(t48ι (l' 2) + t48ι (l' 3))*(t48tv*(t48uL l e κ)*t48ι (κ' 1 0) - t48tv*(t48vL l e κ)*t48ι (e' 2)*t48ι (l' 1) - t48tv*(t48vL l e κ)*t48ι (κ' 1 0) - t48tv*(t48vL l e κ)*t48ι (κ' 1 1) + (t48uL l e κ)*(t48vL l e κ)*t48ι (e' 2)*t48ι (l' 3)) = 0 := by
  have ⟨hl0, hl1, hl01, hl2, hl3, hl23⟩ := t48lamFacts hl
  have h := hR ![0, 0, t48X0, t48X1, 0, 0, 0, 0, t48X2, 0, 0] ![t48nA (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2, 0, 0, t48nB (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2] ![t48dA (C ∘ l) t48X0 t48X1 t48X2, 1, 1, t48dB (C ∘ l) t48X0 t48X1 t48X2]
    (by intro ℓ; fin_cases ℓ <;> t48_dnz) (by intro ℓ; fin_cases ℓ <;> t48_hS_tac)
    (by intro ℓ; fin_cases ℓ
        · exact t48ne_zero_of_eval ![0,0,1] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![0,1,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)) 1 3
  simp only [t48SV, t48linV, t48upv, t48wv, upLow, Function.comp_apply, Matrix.cons_val, map_zero, map_one,
    div_one] at h
  rw [hf0, map_zero] at h
  linear_combination h


theorem relF13_03 (hl : ∀ v, lam6 l v ≠ 0) (hf0 : e' 0 = 0) (hR : t48Rel l l' e e' κ κ') :
    (t48uL l e κ)*t48ι (l' 3)*(t48tv*(t48uL l e κ)*t48ι (κ' 1 0) - t48tv*(t48wL l e κ)*t48ι (e' 2)*t48ι (l' 1) - t48tv*(t48wL l e κ)*t48ι (κ' 1 0) - t48tv*(t48wL l e κ)*t48ι (κ' 1 1) + (t48uL l e κ)*(t48wL l e κ)*t48ι (e' 2)*t48ι (l' 3)) = 0 := by
  have ⟨hl0, hl1, hl01, hl2, hl3, hl23⟩ := t48lamFacts hl
  have h := hR ![0, 0, t48X0, 0, t48X1, 0, 0, 0, 0, t48X2, 0] ![0, t48nA (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2, 0, t48nC (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2] ![1, t48dA (C ∘ l) t48X0 t48X1 t48X2, 1, t48dC (C ∘ l) t48X0 t48X1 t48X2]
    (by intro ℓ; fin_cases ℓ <;> t48_dnz) (by intro ℓ; fin_cases ℓ <;> t48_hS_tac)
    (by intro ℓ; fin_cases ℓ
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![0,0,1] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![0,1,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)) 0 3
  simp only [t48SV, t48linV, t48upv, t48wv, upLow, Function.comp_apply, Matrix.cons_val, map_zero, map_one,
    div_one] at h
  rw [hf0, map_zero] at h
  linear_combination h


theorem relF13_23 (hl : ∀ v, lam6 l v ≠ 0) (hf0 : e' 0 = 0) (hR : t48Rel l l' e e' κ κ') :
    -(t48wL l e κ)*(t48ι (l' 2) + t48ι (l' 3))*(t48tv*(t48uL l e κ)*t48ι (κ' 1 0) - t48tv*(t48wL l e κ)*t48ι (e' 2)*t48ι (l' 1) - t48tv*(t48wL l e κ)*t48ι (κ' 1 0) - t48tv*(t48wL l e κ)*t48ι (κ' 1 1) + (t48uL l e κ)*(t48wL l e κ)*t48ι (e' 2)*t48ι (l' 3)) = 0 := by
  have ⟨hl0, hl1, hl01, hl2, hl3, hl23⟩ := t48lamFacts hl
  have h := hR ![0, 0, t48X0, 0, t48X1, 0, 0, 0, 0, t48X2, 0] ![0, t48nA (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2, 0, t48nC (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2] ![1, t48dA (C ∘ l) t48X0 t48X1 t48X2, 1, t48dC (C ∘ l) t48X0 t48X1 t48X2]
    (by intro ℓ; fin_cases ℓ <;> t48_dnz) (by intro ℓ; fin_cases ℓ <;> t48_hS_tac)
    (by intro ℓ; fin_cases ℓ
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![0,0,1] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![0,1,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)) 2 3
  simp only [t48SV, t48linV, t48upv, t48wv, upLow, Function.comp_apply, Matrix.cons_val, map_zero, map_one,
    div_one] at h
  rw [hf0, map_zero] at h
  linear_combination h


theorem relF24_01 (hl : ∀ v, lam6 l v ≠ 0) (hf0 : e' 0 = 0) (hR : t48Rel l l' e e' κ κ') :
    (t48wL l e κ)*t48ι (l' 2)*(t48tv*(t48vL l e κ)*t48ι (e' 2)*t48ι (l' 1) + t48tv*(t48vL l e κ)*t48ι (κ' 1 0) + t48tv*(t48vL l e κ)*t48ι (κ' 1 1) - t48tv*(t48wL l e κ)*t48ι (κ' 1 0) - (t48vL l e κ)*(t48wL l e κ)*t48ι (e' 2)*t48ι (l' 3)) = 0 := by
  have ⟨hl0, hl1, hl01, hl2, hl3, hl23⟩ := t48lamFacts hl
  have h := hR ![0, t48X0, 0, t48X1, 0, 0, t48X2, 0, 0, 0, 0] ![t48nC (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2, 0, t48nB (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2, 0] ![t48dC (C ∘ l) t48X0 t48X1 t48X2, 1, t48dB (C ∘ l) t48X0 t48X1 t48X2, 1]
    (by intro ℓ; fin_cases ℓ <;> t48_dnz) (by intro ℓ; fin_cases ℓ <;> t48_hS_tac)
    (by intro ℓ; fin_cases ℓ
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![0,1,0] (by t48_close_ne)) 0 1
  simp only [t48SV, t48linV, t48upv, t48wv, upLow, Function.comp_apply, Matrix.cons_val, map_zero, map_one,
    div_one] at h
  rw [hf0, map_zero] at h
  linear_combination h


theorem relF24_03 (hl : ∀ v, lam6 l v ≠ 0) (hf0 : e' 0 = 0) (hR : t48Rel l l' e e' κ κ') :
    (t48vL l e κ)*t48ι (l' 3)*(t48tv*(t48vL l e κ)*t48ι (e' 2)*t48ι (l' 1) + t48tv*(t48vL l e κ)*t48ι (κ' 1 0) + t48tv*(t48vL l e κ)*t48ι (κ' 1 1) - t48tv*(t48wL l e κ)*t48ι (κ' 1 0) - (t48vL l e κ)*(t48wL l e κ)*t48ι (e' 2)*t48ι (l' 3)) = 0 := by
  have ⟨hl0, hl1, hl01, hl2, hl3, hl23⟩ := t48lamFacts hl
  have h := hR ![0, t48X0, 0, t48X1, 0, 0, t48X2, 0, 0, 0, 0] ![t48nC (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2, 0, t48nB (C ∘ l) (C ∘ e) (fun a b ↦ C (κ a b)) t48X0 t48X1 t48X2, 0] ![t48dC (C ∘ l) t48X0 t48X1 t48X2, 1, t48dB (C ∘ l) t48X0 t48X1 t48X2, 1]
    (by intro ℓ; fin_cases ℓ <;> t48_dnz) (by intro ℓ; fin_cases ℓ <;> t48_hS_tac)
    (by intro ℓ; fin_cases ℓ
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![0,1,0] (by t48_close_ne)) 0 3
  simp only [t48SV, t48linV, t48upv, t48wv, upLow, Function.comp_apply, Matrix.cons_val, map_zero, map_one,
    div_one] at h
  rw [hf0, map_zero] at h
  linear_combination h


theorem relG4_01 (hl : ∀ v, lam6 l v ≠ 0) (hR : t48Rel l l' e e' κ κ') :
    (t48tv - t48yv)*((t48WL l e κ)^2*t48ι (κ' 1 0)*t48ι (l' 2) - (t48WL l e κ)*t48xv*t48ι (e' 1)*t48ι (l' 0)*t48ι (l' 2) - (t48WL l e κ)*t48xv*t48ι (e' 1)*t48ι (l' 1)*t48ι (l' 2) - (t48WL l e κ)*t48xv*t48ι (κ' 0 0)*t48ι (l' 1) + (t48WL l e κ)*t48xv*t48ι (κ' 1 0)*t48ι (l' 0) - t48xv^2*t48ι (e' 1)*t48ι (l' 0)^2 - t48xv^2*t48ι (e' 1)*t48ι (l' 0)*t48ι (l' 1)) = 0 := by
  have ⟨hl0, hl1, hl01, hl2, hl3, hl23⟩ := t48lamFacts hl
  have h := hR ![0, 0, 0, 0, 0, t48X0, t48X1, 0, t48X2, 0, 0] ![t48nW (C ∘ l) (C ∘ e) t48X0 t48X1 t48X2, 0, 0, 0] ![t48dW (C ∘ l) t48X0 t48X1 t48X2, 1, 1, 1]
    (by intro ℓ; fin_cases ℓ <;> t48_dnz) (by intro ℓ; fin_cases ℓ <;> t48_hS_tac)
    (by intro ℓ; fin_cases ℓ
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![0,1,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![0,0,1] (by t48_close_ne)) 0 1
  simp only [t48SV, t48linV, t48upv, t48wv, upLow, Function.comp_apply, Matrix.cons_val, map_zero, map_one,
    div_one] at h
  
  linear_combination h


theorem relG2_23 (hl : ∀ v, lam6 l v ≠ 0) (hR : t48Rel l l' e e' κ κ') :
    (t48xv - t48yv)*(t48tv^2*t48ι (e' 1)*t48ι (l' 0)*t48ι (l' 1) + t48tv^2*t48ι (e' 1)*t48ι (l' 1)^2 - t48tv*(t48WL l e κ)*t48ι (e' 1)*t48ι (l' 0)*t48ι (l' 3) - t48tv*(t48WL l e κ)*t48ι (e' 1)*t48ι (l' 1)*t48ι (l' 3) + t48tv*(t48WL l e κ)*t48ι (κ' 0 1)*t48ι (l' 1) - t48tv*(t48WL l e κ)*t48ι (κ' 1 1)*t48ι (l' 0) - (t48WL l e κ)^2*t48ι (κ' 0 1)*t48ι (l' 3)) = 0 := by
  have ⟨hl0, hl1, hl01, hl2, hl3, hl23⟩ := t48lamFacts hl
  have h := hR ![0, 0, 0, 0, 0, 0, t48X0, t48X1, 0, 0, t48X2] ![0, 0, t48nW (C ∘ l) (C ∘ e) t48X0 t48X1 t48X2, 0] ![1, 1, t48dW (C ∘ l) t48X0 t48X1 t48X2, 1]
    (by intro ℓ; fin_cases ℓ <;> t48_dnz) (by intro ℓ; fin_cases ℓ <;> t48_hS_tac)
    (by intro ℓ; fin_cases ℓ
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![0,1,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![0,0,1] (by t48_close_ne)) 2 3
  simp only [t48SV, t48linV, t48upv, t48wv, upLow, Function.comp_apply, Matrix.cons_val, map_zero, map_one,
    div_one] at h
  
  linear_combination h


theorem relG1_23 (hl : ∀ v, lam6 l v ≠ 0) (hR : t48Rel l l' e e' κ κ') :
    (t48xv - t48yv)*(t48tv^2*t48ι (e' 1)*t48ι (l' 0)^2 + t48tv^2*t48ι (e' 1)*t48ι (l' 0)*t48ι (l' 1) + t48tv*(t48WL l e κ)*t48ι (e' 1)*t48ι (l' 0)*t48ι (l' 2) + t48tv*(t48WL l e κ)*t48ι (e' 1)*t48ι (l' 0)*t48ι (l' 3) + t48tv*(t48WL l e κ)*t48ι (e' 1)*t48ι (l' 1)*t48ι (l' 2) + t48tv*(t48WL l e κ)*t48ι (e' 1)*t48ι (l' 1)*t48ι (l' 3) + t48tv*(t48WL l e κ)*t48ι (κ' 0 0)*t48ι (l' 1) + t48tv*(t48WL l e κ)*t48ι (κ' 0 1)*t48ι (l' 1) - t48tv*(t48WL l e κ)*t48ι (κ' 1 0)*t48ι (l' 0) - t48tv*(t48WL l e κ)*t48ι (κ' 1 1)*t48ι (l' 0) - (t48WL l e κ)^2*t48ι (e' 2)*t48ι (l' 1)*t48ι (l' 2) - (t48WL l e κ)^2*t48ι (e' 2)*t48ι (l' 1)*t48ι (l' 3) - (t48WL l e κ)^2*t48ι (κ' 1 0)*t48ι (l' 2) - (t48WL l e κ)^2*t48ι (κ' 1 0)*t48ι (l' 3) - (t48WL l e κ)^2*t48ι (κ' 1 1)*t48ι (l' 2) - (t48WL l e κ)^2*t48ι (κ' 1 1)*t48ι (l' 3)) = 0 := by
  have ⟨hl0, hl1, hl01, hl2, hl3, hl23⟩ := t48lamFacts hl
  have h := hR ![0, 0, 0, 0, 0, 0, 0, 0, t48X0, t48X1, t48X2] ![0, 0, 0, t48nW (C ∘ l) (C ∘ e) t48X0 t48X1 t48X2] ![1, 1, 1, t48dW (C ∘ l) t48X0 t48X1 t48X2]
    (by intro ℓ; fin_cases ℓ <;> t48_dnz) (by intro ℓ; fin_cases ℓ <;> t48_hS_tac)
    (by intro ℓ; fin_cases ℓ
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![0,1,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![0,0,1] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)) 2 3
  simp only [t48SV, t48linV, t48upv, t48wv, upLow, Function.comp_apply, Matrix.cons_val, map_zero, map_one,
    div_one] at h
  
  linear_combination h


theorem relK_01 (hl : ∀ v, lam6 l v ≠ 0) (he2 : e 2 = 0) (hR : t48Rel l l' e e' κ κ') :
    t48ι (e' 1)*t48ι (l' 0)*(t48ι (l' 0) + t48ι (l' 1)) = 0 := by
  have ⟨hl0, hl1, hl01, hl2, hl3, hl23⟩ := t48lamFacts hl
  have h := hR ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1] ![0, 0, 0, 0] ![1, 1, 1, 1]
    (by intro ℓ; fin_cases ℓ <;> t48_dnz) (by intro ℓ; fin_cases ℓ <;> t48_hS_tacK)
    (by intro ℓ; fin_cases ℓ
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)
        · exact t48ne_zero_of_eval ![1,0,0] (by t48_close_ne)) 0 1
  simp only [t48SV, t48linV, t48upv, t48wv, upLow, Function.comp_apply, Matrix.cons_val, map_zero, map_one,
    div_one] at h
  
  linear_combination h

end Rels

end

end IntegrableSystems.CubeType.O2ConjS1
