/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceLemmaSubst

/-!
# O2 Direct-Proof Phase 3 — `FaceLemmaSteps`: residue computations for the face lemma

The residue field is taken at the prime `hh = h(v₁₂₃)` of `K[z]`. This module collects the
residue computations used by the three steps of Theorem A of draft 1:

* `slotsIn f T`: the slots `s` of `123` whose coordinate is `f t` for some `t ∈ T`;
  `vars_subset_slotsIn`: if `hh ∣ q(f)` with `q ≠ 0`, `vars q ⊆ T`, then `vars h ⊆ slotsIn f T`;
* the residue derivations `LD D` of derivations `D` of `K[z]` with `D hh = 0` and their values on
  coordinates (`LD_psi_X`) and on the solved lower vertices (`LD_yhat`, `LD_yhat_eq_zero`).

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil FirstOrderStarCycle

noncomputable section

variable {K : Type*} [Field K]

/-- The slots of `123` whose coordinate is `f t` for some `t ∈ T`. -/
def slotsIn (f : Fin 8 → Fin 11) (T : Finset (Fin 8)) : Finset (Fin 8) :=
  univ.filter fun s ↦ s ≠ 7 ∧ ∃ t ∈ T, f t = faceMap 0 s

theorem vars_subset_slotsIn {h : MvPolynomial (Fin 8) K} {f : Fin 8 → Fin 11} (hf : Injective f)
    (h7 : (7 : Fin 8) ∉ h.vars) {q : MvPolynomial (Fin 8) K} {T : Finset (Fin 8)} (hq : q ≠ 0) (hT : q.vars ⊆ T)
    (hd : rename (faceMap 0) h ∣ rename f q) : h.vars ⊆ slotsIn f T := by
  intro s hs
  have h1 : faceMap 0 s ∈ (rename (faceMap 0) h).vars := by
    rw [vars_rename_inj (faceMap_injective 0)]; exact Finset.mem_image_of_mem _ hs
  obtain ⟨t, ht, he⟩ := Finset.mem_image.mp (vars_subset_of_dvd_rename hq hf hd h1)
  exact Finset.mem_filter.mpr ⟨mem_univ _, fun e ↦ h7 (e ▸ hs), t, hT ht, he⟩

/-- Coordinates of `K[z]` that are not coordinates of `123` are not variables of `h(v₁₂₃)`. -/
theorem notMem_vars_hh {h : MvPolynomial (Fin 8) K} {u : Fin 11}
    (hu : ∀ s : Fin 8, faceMap 0 s = u → s = 7) (h7 : (7 : Fin 8) ∉ h.vars) :
    u ∉ (rename (faceMap 0) h).vars := by
  rw [vars_rename_inj (faceMap_injective 0)]
  intro hm
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hm
  exact h7 (hu s rfl ▸ hs)

variable (hh : MvPolynomial (Fin 11) K) [hI : (Ideal.span {hh}).IsPrime]

theorem mem_span_iff_dvd {q : MvPolynomial (Fin 11) K} : q ∈ Ideal.span {hh} ↔ hh ∣ q :=
  Ideal.mem_span_singleton

theorem psi_algebraMap_K (c : K) :
    psi (Ideal.span {hh}) (algebraMap K (MvPolynomial (Fin 11) K) c) =
      algebraMap K (resF (Ideal.span {hh})) c := by
  rw [psi, RingHom.comp_apply, Ideal.Quotient.mk_algebraMap, ← IsScalarTower.algebraMap_apply]

theorem psi_rename (f : Fin 8 → Fin 11) (Q : MvPolynomial (Fin 8) K) :
    psi (Ideal.span {hh}) (rename f Q) =
      aeval (fun s ↦ psi (Ideal.span {hh}) (X (f s))) Q := by
  rw [rename_eq_aeval, ringHom_aeval _ (psi_algebraMap_K hh)]
  rfl

/-- The residue derivation of a derivation killing `hh`. -/
def LD (D : Derivation K (MvPolynomial (Fin 11) K) (MvPolynomial (Fin 11) K)) (hD : D hh = 0) :
    Derivation K (resF (Ideal.span {hh})) (resF (Ideal.span {hh})) :=
  LDer (Ideal.span {hh}) D (der_mem_span_of (by rw [hD]; exact Ideal.zero_mem _))

theorem LD_psi (D : Derivation K (MvPolynomial (Fin 11) K) (MvPolynomial (Fin 11) K))
    (hD : D hh = 0) (r : MvPolynomial (Fin 11) K) :
    LD hh D hD (psi _ r) = psi _ (D r) :=
  LDer_psi _ _ _ r

theorem LD_psi_X (w u : Fin 11) (hD : pderiv w hh = 0) :
    LD hh (pderiv w) hD (psi _ (X u)) = if u = w then 1 else 0 := by
  rw [LD_psi, pderiv_X, Pi.single_apply]
  split_ifs <;> simp

variable {hh}

theorem LD_yhat {P : MvPolynomial (Fin 8) K}
    (D : Derivation K (MvPolynomial (Fin 11) K) (MvPolynomial (Fin 11) K)) (hD : D hh = 0)
    {ℓ : Fin 4} (hA : lowerA (evalP P) ℓ ∉ Ideal.span {hh}) :
    LD hh D hD (resL _ (yhat P (Ideal.span {hh}) ℓ)) =
      -(psi _ (lowerA (evalP P) ℓ) * psi _ (D (lowerB (evalP P) ℓ)) -
          psi _ (lowerB (evalP P) ℓ) * psi _ (D (lowerA (evalP P) ℓ))) /
        psi _ (lowerA (evalP P) ℓ) ^ 2 := by
  have hA' : psi (Ideal.span {hh}) (lowerA (evalP P) ℓ) ≠ 0 := (psi_ne_zero_iff _).mpr hA
  rw [resL_yhat hA, ← map_neg, LD, LDer_psi_div _ _ _ _ _ hA', map_neg, map_neg, map_neg]
  field_simp
  ring

theorem LD_yhat_eq_zero {P : MvPolynomial (Fin 8) K}
    (D : Derivation K (MvPolynomial (Fin 11) K) (MvPolynomial (Fin 11) K)) (hD : D hh = 0)
    {ℓ : Fin 4} (hDA : D (lowerA (evalP P) ℓ) = 0) (hDB : D (lowerB (evalP P) ℓ) = 0) :
    LD hh D hD (resL _ (yhat P (Ideal.span {hh}) ℓ)) = 0 := by
  by_cases hA : lowerA (evalP P) ℓ ∈ Ideal.span {hh}
  · have : yhat P (Ideal.span {hh}) ℓ = 0 := by
      rw [yhat, dif_neg (fun h ↦ h hA)]
    rw [this, map_zero, map_zero]
  · rw [LD_yhat D hD hA, hDA, hDB, map_zero]
    simp

/-- A coordinate derivation kills a renamed polynomial when the coordinate is not a renamed
slot. -/
theorem pderiv_rename_eq_zero {f : Fin 8 → Fin 11} {w : Fin 11} (hw : ∀ t, f t ≠ w)
    (Q : MvPolynomial (Fin 8) K) : pderiv w (rename f Q) = 0 := by
  refine pderiv_eq_zero_of_notMem_vars fun hm ↦ ?_
  obtain ⟨t, -, ht⟩ := mem_vars_rename f Q hm
  exact hw t ht

/-- A coordinate derivation kills a renamed polynomial free of slot `7` when the coordinate is not
a renamed slot `≠ 7`. -/
theorem pderiv_rename_eq_zero7 {f : Fin 8 → Fin 11} {w : Fin 11} {Q : MvPolynomial (Fin 8) K}
    (hQ : (7 : Fin 8) ∉ Q.vars) (hw : ∀ t, t ≠ 7 → f t ≠ w) : pderiv w (rename f Q) = 0 := by
  refine pderiv_eq_zero_of_notMem_vars fun hm ↦ ?_
  obtain ⟨t, ht, he⟩ := mem_vars_rename f Q hm
  exact hw t (fun e ↦ hQ (e ▸ ht)) he

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux
