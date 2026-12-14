/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.RationalGraphKernel
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Fin.VecNotation

/-!
# Three-variable rational graph adapter

For any field `K` and polynomials `a, b : MvPolynomial (Fin 2) K`, we define the three-variable
rational graph polynomial

`graph a b = rename Fin.castSucc b * X (2 : Fin 3) - rename Fin.castSucc a`

in `MvPolynomial (Fin 3) K`, and transport the irreducibility and evaluation-kernel theorems from
`IntegrableSystems.CubeType.O2DirectPhase3.RationalGraphKernel` along the explicit equivalence
`optionFin2Equiv : Option (Fin 2) ≃ Fin 3` sending `none ↦ 2` and `some i ↦ Fin.castSucc i`.

We establish:
1. `rename_optionFin2Equiv_kernel_graph` / `renameEquiv_optionFin2Equiv_kernel_graph`:
   renaming `RationalGraphKernel.graph a b` along `optionFin2Equiv` yields `graph a b`.
2. `irreducible_graph`: if `b ≠ 0` and `IsRelPrime a b`, then `graph a b` is irreducible.
3. `aeval_vec3_div_eq_zero_iff_graph_dvd`, `graph_dvd_of_aeval_vec3_div_eq_zero`, and
   `ker_aeval_vec3_div_eq_span_graph`: for any field extension `L / K` and `K`-algebraically
   independent `t : Fin 2 → L`, evaluation at `![t 0, t 1, aeval t a / aeval t b]` has kernel
   `Ideal.span {graph a b}`.
4. `degreeOf_graph_le_one` and `degreeOf_two_graph`: plain `MvPolynomial.degreeOf` bounds in
   `Fin 3`, including `degreeOf 2 (graph a b) = 1` when `b ≠ 0`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.RationalGraphThree

open MvPolynomial

/-- Explicit equivalence `Option (Fin 2) ≃ Fin 3` sending `none ↦ 2` and
`some i ↦ Fin.castSucc i`. -/
def optionFin2Equiv : Option (Fin 2) ≃ Fin 3 where
  toFun
    | none => 2
    | some i => Fin.castSucc i
  invFun
    | ⟨0, _⟩ => some 0
    | ⟨1, _⟩ => some 1
    | ⟨2, _⟩ => none
    | ⟨n + 3, h⟩ => absurd h (by omega)
  left_inv x := by
    match x with
    | none => rfl
    | some ⟨0, _⟩ => rfl
    | some ⟨1, _⟩ => rfl
    | some ⟨n + 2, h⟩ => exact absurd h (by omega)
  right_inv x := by
    match x with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨n + 3, h⟩ => exact absurd h (by omega)

@[simp]
theorem optionFin2Equiv_none : optionFin2Equiv none = 2 :=
  rfl

@[simp]
theorem optionFin2Equiv_some (i : Fin 2) : optionFin2Equiv (some i) = Fin.castSucc i :=
  rfl

@[simp]
theorem optionFin2Equiv_symm_zero : optionFin2Equiv.symm 0 = some 0 :=
  rfl

@[simp]
theorem optionFin2Equiv_symm_one : optionFin2Equiv.symm 1 = some 1 :=
  rfl

@[simp]
theorem optionFin2Equiv_symm_two : optionFin2Equiv.symm 2 = none :=
  rfl

@[simp]
theorem optionFin2Equiv_symm_castSucc (i : Fin 2) :
    optionFin2Equiv.symm (Fin.castSucc i) = some i :=
  optionFin2Equiv.symm_apply_apply (some i)

/-- Composing `![t 0, t 1, z]` with `optionFin2Equiv` recovers `fun o => o.elim z t`. -/
theorem vec3_comp_optionFin2Equiv {α : Type*} (t : Fin 2 → α) (z : α) :
    ![t 0, t 1, z] ∘ optionFin2Equiv = fun o : Option (Fin 2) => o.elim z t := by
  funext o
  match o with
  | none => rfl
  | some ⟨0, _⟩ => rfl
  | some ⟨1, _⟩ => rfl
  | some ⟨n + 2, h⟩ => exact absurd h (by omega)

noncomputable section

variable {K : Type*} [Field K]

/-- The three-variable rational graph polynomial `b(X₀, X₁) * X₂ - a(X₀, X₁)` in `K[Fin 3]`. -/
def graph (a b : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 3) K :=
  rename Fin.castSucc b * X (2 : Fin 3) - rename Fin.castSucc a

/-- Renaming `RationalGraphKernel.graph a b` along `optionFin2Equiv` yields `graph a b`. -/
theorem rename_optionFin2Equiv_kernel_graph (a b : MvPolynomial (Fin 2) K) :
    rename optionFin2Equiv (RationalGraphKernel.graph a b) = graph a b := by
  simp only [RationalGraphKernel.graph, graph, map_sub, map_mul, rename_rename, rename_X,
    optionFin2Equiv_none]
  rfl

/-- Under `renameEquiv K optionFin2Equiv`, `RationalGraphKernel.graph a b` maps to `graph a b`. -/
theorem renameEquiv_optionFin2Equiv_kernel_graph (a b : MvPolynomial (Fin 2) K) :
    renameEquiv K optionFin2Equiv (RationalGraphKernel.graph a b) = graph a b :=
  rename_optionFin2Equiv_kernel_graph a b

/-- If `b ≠ 0` and `IsRelPrime a b`, the three-variable graph polynomial `graph a b`
is irreducible in `MvPolynomial (Fin 3) K`. -/
theorem irreducible_graph {a b : MvPolynomial (Fin 2) K}
    (hb : b ≠ 0) (hab : IsRelPrime a b) :
    Irreducible (graph a b) := by
  rw [← renameEquiv_optionFin2Equiv_kernel_graph a b,
    MulEquiv.irreducible_iff (renameEquiv K optionFin2Equiv)]
  exact RationalGraphKernel.irreducible_graph hb hab

section Evaluation

variable {L : Type*} [Field L] [Algebra K L]

/-- Evaluation of `q ∈ K[Fin 3]` at `![t 0, t 1, z]` agrees with evaluation of
`(renameEquiv K optionFin2Equiv).symm q ∈ K[Option (Fin 2)]` at `fun o => o.elim z t`. -/
theorem aeval_vec3_eq_aeval_elim (t : Fin 2 → L) (z : L) (q : MvPolynomial (Fin 3) K) :
    MvPolynomial.aeval ![t 0, t 1, z] q =
      MvPolynomial.aeval (fun o : Option (Fin 2) => o.elim z t)
        ((renameEquiv K optionFin2Equiv).symm q) := by
  have hq : rename optionFin2Equiv ((renameEquiv K optionFin2Equiv).symm q) = q :=
    (renameEquiv K optionFin2Equiv).apply_symm_apply q
  calc
    MvPolynomial.aeval ![t 0, t 1, z] q
        = MvPolynomial.aeval ![t 0, t 1, z]
            (rename optionFin2Equiv ((renameEquiv K optionFin2Equiv).symm q)) := by
          rw [hq]
    _ = MvPolynomial.aeval (![t 0, t 1, z] ∘ optionFin2Equiv)
          ((renameEquiv K optionFin2Equiv).symm q) :=
          MvPolynomial.aeval_rename optionFin2Equiv ![t 0, t 1, z] _
    _ = MvPolynomial.aeval (fun o : Option (Fin 2) => o.elim z t)
          ((renameEquiv K optionFin2Equiv).symm q) := by
          rw [vec3_comp_optionFin2Equiv]

/-- For a field extension `L / K`, `t : Fin 2 → L` algebraically independent over `K`, and
relatively prime `a, b ∈ K[Fin 2]` with `b ≠ 0`, a polynomial `q ∈ K[Fin 3]` vanishes at
`![t 0, t 1, aeval t a / aeval t b]` if and only if `graph a b ∣ q`. -/
theorem aeval_vec3_div_eq_zero_iff_graph_dvd
    (t : Fin 2 → L) (ht : AlgebraicIndependent K t)
    {a b : MvPolynomial (Fin 2) K} (hb : b ≠ 0) (hab : IsRelPrime a b)
    (q : MvPolynomial (Fin 3) K) :
    MvPolynomial.aeval ![t 0, t 1, MvPolynomial.aeval t a / MvPolynomial.aeval t b] q = 0 ↔
      graph a b ∣ q := by
  rw [aeval_vec3_eq_aeval_elim,
    RationalGraphKernel.aeval_elim_div_eq_zero_iff_graph_dvd t ht hb hab,
    ← map_dvd_iff (renameEquiv K optionFin2Equiv),
    renameEquiv_optionFin2Equiv_kernel_graph,
    AlgEquiv.apply_symm_apply]

/-- Direct implication form of `aeval_vec3_div_eq_zero_iff_graph_dvd`: any polynomial vanishing at
`![t 0, t 1, aeval t a / aeval t b]` is divisible by `graph a b`. -/
theorem graph_dvd_of_aeval_vec3_div_eq_zero
    (t : Fin 2 → L) (ht : AlgebraicIndependent K t)
    {a b : MvPolynomial (Fin 2) K} (hb : b ≠ 0) (hab : IsRelPrime a b)
    {q : MvPolynomial (Fin 3) K}
    (hq : MvPolynomial.aeval
      ![t 0, t 1, MvPolynomial.aeval t a / MvPolynomial.aeval t b] q = 0) :
    graph a b ∣ q :=
  (aeval_vec3_div_eq_zero_iff_graph_dvd t ht hb hab q).mp hq

/-- Ideal form of `aeval_vec3_div_eq_zero_iff_graph_dvd`: the kernel of evaluation at
`![t 0, t 1, aeval t a / aeval t b]` is the principal ideal generated by `graph a b`. -/
theorem ker_aeval_vec3_div_eq_span_graph
    (t : Fin 2 → L) (ht : AlgebraicIndependent K t)
    {a b : MvPolynomial (Fin 2) K} (hb : b ≠ 0) (hab : IsRelPrime a b) :
    RingHom.ker
        (MvPolynomial.aeval
          ![t 0, t 1, MvPolynomial.aeval t a / MvPolynomial.aeval t b] :
          MvPolynomial (Fin 3) K →ₐ[K] L).toRingHom =
      Ideal.span {graph a b} := by
  ext q
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  exact aeval_vec3_div_eq_zero_iff_graph_dvd t ht hb hab q

end Evaluation

section Degrees

/-- Renaming along `Fin.castSucc : Fin 2 → Fin 3` introduces no occurrence of variable `2`. -/
@[simp]
theorem degreeOf_two_rename_castSucc (p : MvPolynomial (Fin 2) K) :
    degreeOf (2 : Fin 3) (rename Fin.castSucc p) = 0 := by
  have h_inj : Function.Injective (Fin.castSucc : Fin 2 → Fin 3) :=
    Fin.castSucc_injective 2
  rw [degreeOf_def, degrees_rename_of_injective h_inj, Multiset.count_eq_zero]
  intro h
  rcases Multiset.mem_map.mp h with ⟨i, _, hi⟩
  exact Nat.ne_of_lt i.isLt (congrArg Fin.val hi)

/-- For `i : Fin 2`, the degree of `graph a b` in `Fin.castSucc i` is at most
`max (degreeOf i b) (degreeOf i a)`. -/
theorem degreeOf_castSucc_graph_le (a b : MvPolynomial (Fin 2) K) (i : Fin 2) :
    degreeOf (Fin.castSucc i) (graph a b) ≤ max (degreeOf i b) (degreeOf i a) := by
  have h_inj : Function.Injective (Fin.castSucc : Fin 2 → Fin 3) :=
    Fin.castSucc_injective 2
  have hne : Fin.castSucc i ≠ (2 : Fin 3) :=
    fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)
  unfold graph
  refine (degreeOf_sub_le (Fin.castSucc i) _ _).trans ?_
  rw [degreeOf_mul_X_of_ne _ hne,
    degreeOf_rename_of_injective h_inj i,
    degreeOf_rename_of_injective h_inj i]

/-- Variable `2` always appears with degree at most `1` in `graph a b`. -/
theorem degreeOf_two_graph_le_one (a b : MvPolynomial (Fin 2) K) :
    degreeOf (2 : Fin 3) (graph a b) ≤ 1 := by
  unfold graph
  refine (degreeOf_sub_le (2 : Fin 3) _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_mul_X_self (2 : Fin 3) (rename Fin.castSucc b)).trans ?_
    simp [degreeOf_two_rename_castSucc]
  · simp [degreeOf_two_rename_castSucc]

/-- If every variable in `Fin 2` has degree at most `1` in both `a` and `b`, then every variable
in `Fin 3` has degree at most `1` in `graph a b`. -/
theorem degreeOf_graph_le_one {a b : MvPolynomial (Fin 2) K}
    (ha : ∀ i : Fin 2, degreeOf i a ≤ 1)
    (hb : ∀ i : Fin 2, degreeOf i b ≤ 1)
    (j : Fin 3) :
    degreeOf j (graph a b) ≤ 1 := by
  match j with
  | ⟨0, _⟩ =>
    exact (degreeOf_castSucc_graph_le a b 0).trans (max_le (hb 0) (ha 0))
  | ⟨1, _⟩ =>
    exact (degreeOf_castSucc_graph_le a b 1).trans (max_le (hb 1) (ha 1))
  | ⟨2, _⟩ =>
    exact degreeOf_two_graph_le_one a b
  | ⟨n + 3, h⟩ =>
    exact absurd h (by omega)

/-- If `b ≠ 0`, the degree of `graph a b` in variable `2` is exactly `1`. -/
theorem degreeOf_two_graph {a b : MvPolynomial (Fin 2) K} (hb : b ≠ 0) :
    degreeOf (2 : Fin 3) (graph a b) = 1 := by
  have h_inj : Function.Injective (Fin.castSucc : Fin 2 → Fin 3) :=
    Fin.castSucc_injective 2
  have hb' : rename Fin.castSucc b ≠ 0 :=
    fun h => hb ((rename_eq_zero_iff_of_injective b h_inj).mp h)
  have hmul : degreeOf (2 : Fin 3) (rename Fin.castSucc b * X (2 : Fin 3)) = 1 := by
    rw [(degreeOf_mul_X_eq_degreeOf_add_one_iff (2 : Fin 3) (rename Fin.castSucc b)).mpr hb',
      degreeOf_two_rename_castSucc, zero_add]
  have hlt :
      degreeOf (2 : Fin 3) (-rename Fin.castSucc a) <
        degreeOf (2 : Fin 3) (rename Fin.castSucc b * X (2 : Fin 3)) := by
    rw [degreeOf_neg, degreeOf_two_rename_castSucc, hmul]
    exact Nat.zero_lt_one
  rw [graph, sub_eq_add_neg, degreeOf_add_eq_of_degreeOf_lt hlt, hmul]

end Degrees

end

end IntegrableSystems.CubeType.O2DirectPhase3.RationalGraphThree
