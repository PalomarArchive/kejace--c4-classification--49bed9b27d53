/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBFactorRes

/-!
# O2 Direct-Proof Phase 3 — `BranchBDiagTypeAlg`: triangular Jacobians and the slice lemma

Lane P15 (`docs/conjectures/o2-branchB-diag-type-factors.md` §2, tool (J)). Generic field algebra used
by the formalization of `DiagTypeTripleProp K`:

* `TriOK δ g l`: the Jacobian `(δ_k g_j)` along the list `l` is lower triangular with nonzero
  diagonal (row `k` vanishes on the later columns);
* `tri_nondeg`: such a Jacobian has trivial left kernel;
* `aeval_ne_zero_of_tri` (tool (J)): in characteristic zero, a nonzero polynomial over `K` in the
  slots of `l` does not vanish at `g`;
* `rename_dvd_of_slice` (the last step of the three Π transfers of §3): if `Q` vanishes at `g`, the
  slots `t 0, t 1, t 2` carry values whose polynomial relations over `K` are the multiples of `η`, and
  the other slots of `Q` are independent over the constants of derivations that kill the values at
  the slots of `t`, then `rename t η ∣ Q`;
* `homog_one_aeval`: the homogenization of a multi-affine polynomial at denominators `1` is the
  substitution.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.DiagTypeAux

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux

noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-! ## §1. Triangular Jacobians -/

/-- The Jacobian `(δ_k g_j)` along the list `l` is lower triangular with nonzero diagonal: the row of
the first slot `k` has a nonzero diagonal entry and vanishes on every later column. -/
def TriOK {σ : Type*} (δ : σ → Derivation K L L) (g : σ → L) : List σ → Prop
  | [] => True
  | k :: l => δ k (g k) ≠ 0 ∧ (∀ j ∈ l, δ k (g j) = 0) ∧ TriOK δ g l

@[simp] theorem triOK_nil {σ : Type*} (δ : σ → Derivation K L L) (g : σ → L) : TriOK δ g [] :=
  trivial

theorem triOK_cons {σ : Type*} (δ : σ → Derivation K L L) (g : σ → L) (k : σ) (l : List σ) :
    TriOK δ g (k :: l) ↔ δ k (g k) ≠ 0 ∧ (∀ j ∈ l, δ k (g j) = 0) ∧ TriOK δ g l :=
  Iff.rfl

/-- A triangular Jacobian has trivial left kernel. -/
theorem tri_nondeg {σ : Type*} [DecidableEq σ] (δ : σ → Derivation K L L) (g : σ → L) :
    ∀ l : List σ, l.Nodup → TriOK δ g l → ∀ v : σ → L,
      (∀ i ∈ l, ∑ k ∈ l.toFinset, v k * δ i (g k) = 0) → ∀ k ∈ l, v k = 0
  | [], _, _, _, _ => by simp
  | k :: l, hnd, ht, v, hv => by
    obtain ⟨hkk, hz, ht⟩ := ht
    have hkl : k ∉ l := (List.nodup_cons.mp hnd).1
    have hsum : ∀ i, ∑ j ∈ (k :: l).toFinset, v j * δ i (g j) =
        v k * δ i (g k) + ∑ j ∈ l.toFinset, v j * δ i (g j) := by
      intro i
      rw [List.toFinset_cons, Finset.sum_insert (fun h ↦ hkl (List.mem_toFinset.mp h))]
    have hvk : v k = 0 := by
      have h0 := hv k List.mem_cons_self
      rw [hsum, Finset.sum_eq_zero (fun j hj ↦ by rw [hz j (List.mem_toFinset.mp hj), mul_zero]),
        add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right hkk
    have ih := tri_nondeg δ g l (List.nodup_cons.mp hnd).2 ht v (fun i hi ↦ by
      have := hv i (List.mem_cons_of_mem _ hi)
      rwa [hsum, hvk, zero_mul, zero_add] at this)
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hvk
    · exact ih j hj

/-- The structure map `K → C_δ` into the common constants. -/
def constK {ι : Type*} (δ : ι → Derivation K L L) : K →+* constSubring δ :=
  (algebraMap K L).codRestrict (constSubring δ) (algebraMap_mem_constSubring δ)

theorem subtype_comp_constK {ι : Type*} (δ : ι → Derivation K L L) :
    (constSubring δ).subtype.comp (constK δ) = algebraMap K L := by
  ext c; rfl

/-- **Tool (J).** In characteristic zero, a nonzero polynomial over `K` whose variables are slots
of a list along which the Jacobian is triangular does not vanish at `g`. -/
theorem aeval_ne_zero_of_tri [CharZero L] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (δ : σ → Derivation K L L) (g : σ → L) (l : List σ) (hnd : l.Nodup) (ht : TriOK δ g l)
    {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (hv : Q.vars ⊆ l.toFinset) : aeval g Q ≠ 0 := by
  intro h0
  have hΦ : map (constK δ) Q = 0 := by
    refine jacobian_criterion δ g l.toFinset (fun v hv' k hk ↦ ?_) _
      ((vars_map _ _).trans hv) ?_
    · exact tri_nondeg δ g l hnd ht v (fun i _ ↦ hv' i) k (List.mem_toFinset.mp hk)
    · rw [eval₂_map, subtype_comp_constK, ← aeval_def, h0]
  exact hQ (map_injective _ (constK δ).injective (by rw [hΦ, map_zero]))

/-! ## §2. The slice lemma -/

section Slice

variable {σ : Type*} [DecidableEq σ] {t : Fin 3 → σ}

open Classical in
/-- Variables in the image of `t` become constants of the coefficient ring `K[Fin 3]`. -/
private def sliceVar (t : Fin 3 → σ) (k : σ) : MvPolynomial σ (MvPolynomial (Fin 3) K) :=
  if h : ∃ j, t j = k then C (X h.choose) else X k

/-- The ring hom `K[σ] → K[Fin 3][σ]` that moves the slots of `t` into the coefficients. -/
private def sliceHom (t : Fin 3 → σ) : MvPolynomial σ K →+* MvPolynomial σ (MvPolynomial (Fin 3) K) :=
  (bind₁ (sliceVar (K := K) t)).toRingHom.comp (map C)

private theorem sliceHom_C (t : Fin 3 → σ) (r : K) :
    sliceHom (K := K) t (C r) = C (C r) := by
  simp [sliceHom]

private theorem sliceHom_X (t : Fin 3 → σ) (k : σ) :
    sliceHom (K := K) t (X k) = sliceVar t k := by
  simp [sliceHom]

private theorem sliceVar_of (ht : Injective t) (j : Fin 3) :
    sliceVar (K := K) t (t j) = C (X j) := by
  have hex : ∃ j', t j' = t j := ⟨j, rfl⟩
  rw [sliceVar, dif_pos hex, ht hex.choose_spec]

private theorem sliceVar_not {k : σ} (hk : ¬ ∃ j, t j = k) : sliceVar (K := K) t k = X k := by
  rw [sliceVar, dif_neg hk]

/-- The flattening back: `K[Fin 3][σ] → K[σ]`. -/
private def flatHom (t : Fin 3 → σ) : MvPolynomial σ (MvPolynomial (Fin 3) K) →+* MvPolynomial σ K :=
  eval₂Hom (rename t).toRingHom X

private theorem flat_slice (ht : Injective t) (Q : MvPolynomial σ K) :
    flatHom t (sliceHom t Q) = Q := by
  have : (flatHom (K := K) t).comp (sliceHom t) = RingHom.id _ := by
    refine ringHom_ext (fun r ↦ ?_) (fun k ↦ ?_)
    · simp [sliceHom_C, flatHom]
    · rw [RingHom.comp_apply, sliceHom_X, RingHom.id_apply]
      by_cases hk : ∃ j, t j = k
      · obtain ⟨j, rfl⟩ := hk
        rw [sliceVar_of ht]; simp [flatHom]
      · rw [sliceVar_not hk]; simp [flatHom]
  exact congrArg (fun φ : MvPolynomial σ K →+* MvPolynomial σ K ↦ φ Q) this

private theorem vars_sliceHom (Q : MvPolynomial σ K) :
    ∀ k ∈ (sliceHom (K := K) t Q).vars, k ∈ Q.vars ∧ ¬ ∃ j, t j = k := by
  intro k hk
  have h1 := vars_bind₁ (sliceVar (K := K) t) (map C Q)
  have hk' : k ∈ (bind₁ (sliceVar (K := K) t) (map C Q)).vars := hk
  obtain ⟨m, hm, hkm⟩ := Finset.mem_biUnion.mp (h1 hk')
  have hmQ : m ∈ Q.vars := vars_map _ _ hm
  by_cases hex : ∃ j, t j = m
  · rw [sliceVar, dif_pos hex, vars_C] at hkm
    exact absurd hkm (Finset.notMem_empty _)
  · rw [sliceVar_not hex, vars_X] at hkm
    rw [Finset.mem_singleton.mp hkm]
    exact ⟨hmQ, hex⟩

private theorem rename_dvd_of_slice_aux [Fintype σ] [CharZero L] (δ : σ → Derivation K L L) (g : σ → L)
    (ht : Injective t) {η : MvPolynomial (Fin 3) K}
    (hη : ∀ c : MvPolynomial (Fin 3) K, aeval (g ∘ t) c = 0 → η ∣ c)
    (hkill : ∀ i j, δ i (g (t j)) = 0) (l : List σ) (hnd : l.Nodup) (htri : TriOK δ g l)
    {Q : MvPolynomial σ K} (hQ : ∀ k ∈ Q.vars, (∃ j, t j = k) ∨ k ∈ l) (h0 : aeval g Q = 0) :
    rename t η ∣ Q := by
  -- the evaluation of `K[Fin 3]` at the slot values lands in the constants
  have hmem : ∀ c : MvPolynomial (Fin 3) K, aeval (g ∘ t) c ∈ constSubring δ := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C a => rw [aeval_C]; exact algebraMap_mem_constSubring δ a
    | add p q hp hq => rw [map_add]; exact Subring.add_mem _ hp hq
    | mul_X p n ih =>
      rw [map_mul, aeval_X]
      exact Subring.mul_mem _ ih (fun i ↦ hkill i n)
  set E : MvPolynomial (Fin 3) K →+* constSubring δ :=
    (aeval (g ∘ t)).toRingHom.codRestrict (constSubring δ) hmem with hE
  set F := sliceHom (K := K) t Q with hF
  have hev : eval₂ ((constSubring δ).subtype.comp E) g F = aeval g Q := by
    have : (eval₂Hom ((constSubring δ).subtype.comp E) g).comp (sliceHom (K := K) t) =
        (aeval g : MvPolynomial σ K →ₐ[K] L).toRingHom := by
      refine ringHom_ext (fun r ↦ ?_) (fun k ↦ ?_)
      · simp only [RingHom.comp_apply, sliceHom_C, coe_eval₂Hom, eval₂_C]
        simp [hE]
      · simp only [RingHom.comp_apply, sliceHom_X, coe_eval₂Hom, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, aeval_X]
        by_cases hk : ∃ j, t j = k
        · obtain ⟨j, rfl⟩ := hk
          rw [sliceVar_of ht, eval₂_C]
          simp [hE]
        · rw [sliceVar_not hk, eval₂_X]
    exact congrArg (fun φ : MvPolynomial σ K →+* L ↦ φ Q) this
  have hΦ : map E F = 0 := by
    refine jacobian_criterion δ g l.toFinset (fun v hv' k hk ↦ ?_) _ ?_ ?_
    · exact tri_nondeg δ g l hnd htri v (fun i _ ↦ hv' i) k (List.mem_toFinset.mp hk)
    · intro k hk
      obtain ⟨hkQ, hkt⟩ := vars_sliceHom Q k (vars_map _ _ hk)
      rcases hQ k hkQ with h | h
      · exact absurd h hkt
      · exact List.mem_toFinset.mpr h
    · rw [eval₂_map, hev, h0]
  have hcoeff : ∀ m, η ∣ F.coeff m := by
    intro m
    have h1 := congrArg (fun p ↦ p.coeff m) hΦ
    simp only [coeff_map, MvPolynomial.coeff_zero] at h1
    exact hη _ (congrArg Subtype.val h1)
  rw [← flat_slice ht Q, ← hF]
  simp only [flatHom, coe_eval₂Hom, eval₂_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact Finset.dvd_sum fun m _ ↦ dvd_mul_of_dvd_left (map_dvd _ (hcoeff m)) _

theorem triOK_congr {σ' : Type*} {δ δ' : σ' → Derivation K L L} {g : σ' → L} :
    ∀ {l : List σ'}, (∀ k ∈ l, δ k = δ' k) → TriOK δ g l → TriOK δ' g l
  | [], _, _ => trivial
  | k :: l, he, ⟨h1, h2, h3⟩ => by
    have hk := he k List.mem_cons_self
    exact ⟨by rw [← hk]; exact h1, fun j hj ↦ by rw [← hk]; exact h2 j hj,
      triOK_congr (fun j hj ↦ he j (List.mem_cons_of_mem _ hj)) h3⟩

/-- **The slice lemma.** Let `Q` vanish at `g`; let the polynomial relations over `K` of the values
`g (t 0), g (t 1), g (t 2)` be the multiples of `η`; let the derivations of the rows `l` kill these
values, and let the Jacobian along `l` be triangular. If every variable of `Q` is a slot of `t` or
of `l`, then `rename t η ∣ Q`. -/
theorem rename_dvd_of_slice [Fintype σ] [CharZero L] (δ : σ → Derivation K L L) (g : σ → L)
    (ht : Injective t) {η : MvPolynomial (Fin 3) K}
    (hη : ∀ c : MvPolynomial (Fin 3) K, aeval (g ∘ t) c = 0 → η ∣ c) (l : List σ)
    (hkill : ∀ i ∈ l, ∀ j, δ i (g (t j)) = 0) (hnd : l.Nodup) (htri : TriOK δ g l)
    {Q : MvPolynomial σ K} (hQ : ∀ k ∈ Q.vars, (∃ j, t j = k) ∨ k ∈ l) (h0 : aeval g Q = 0) :
    rename t η ∣ Q := by
  classical
  let δ' : σ → Derivation K L L := fun i ↦ if i ∈ l then δ i else 0
  refine rename_dvd_of_slice_aux δ' g ht hη (fun i j ↦ ?_) l hnd
    (triOK_congr (fun k hk ↦ by simp [δ', hk]) htri) hQ h0
  by_cases hi : i ∈ l
  · simp only [δ', if_pos hi]; exact hkill i hi j
  · simp [δ', hi]

end Slice

/-! ## §3. Homogenization at denominators `1` -/

/-- The homogenization of a multi-affine `G` at denominators `1` is the substitution. -/
theorem homog_one_aeval {A : Type*} [CommRing A] [Algebra K A] [Infinite K]
    {G : MvPolynomial (Fin 8) K} (hMA : PolyMA G) (f : Fin 8 → A) :
    homog (evalP G) f 1 = aeval f G := by
  have hQ := multiAffine_evalP hMA
  have hP_eq : homog (A := MvPolynomial (Fin 8) K) (evalP G)
      (X : Fin 8 → MvPolynomial (Fin 8) K) (fun _ ↦ 1) = G := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [eval_homog]
    have hx : (fun j ↦ MvPolynomial.eval x (X j : MvPolynomial (Fin 8) K)) = x := by
      funext j; simp
    have h1 : (fun j ↦ MvPolynomial.eval x ((fun _ : Fin 8 ↦ (1 : MvPolynomial (Fin 8) K)) j)) =
        1 := by funext j; simp
    rw [hx, h1, homog_one hQ]; rfl
  conv_rhs => rw [← hP_eq]
  simp only [homog, map_sum, map_mul, map_prod, map_sub, aeval_X, map_one, Pi.one_apply,
    MvPolynomial.algebraMap_eq, aeval_C]

end

end IntegrableSystems.CubeType.O2DirectPhase3.DiagTypeAux
