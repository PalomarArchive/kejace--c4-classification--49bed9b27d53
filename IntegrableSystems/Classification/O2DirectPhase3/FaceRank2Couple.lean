module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceRank2Common

/-!
# Phase 3 (`FaceRank2Couple`): Constant-Möbius Coupling & 4-Cube Slope Identities

Establishes the exact constant-Möbius face coupling `Φ(hi c) = N(Φ(lo c))` and 4-cube slope
identities on `Face12RankLE2` and `Face13RankLE2`:

1. **`dvd_of_aeval_cubeRestrict_lower_zero`**: generalizes `dvd_of_aeval_cubeRestrict_zero` from
   lower cube `0` to any lower cube `ℓ : Fin 4`, giving Zariski density of every lower face.
2. **`face12_const_mobius_coupling`** & **`face13_const_mobius_coupling`**:
   for every irreducible, full-support, multi-affine, generically agreeing rule `P` satisfying
   `Face12RankLE2 P` (resp. `Face13RankLE2 P`), there exist multi-affine coprime `a, b ∈ K[u0..u3]`
   and constants `p, q, r, s, κ : K` with `p * s - q * r ≠ 0`, `κ ≠ 0`, such that
   ```
   C (p * s - q * r) * P =
     C κ * (rename loMap a * (C p * rename hiMap b - C r * rename hiMap a) -
            rename loMap b * (C s * rename hiMap a - C q * rename hiMap b))
   ```
   and `aeval (hi c) b ≠ 0`, `aeval (lo c) b ≠ 0`, `aeval (hi c) W_j ≠ 0` on all 8 cubes!
3. **`face12_slope_identities`**: derives the four 4-cube slope equations `(I1), (I2), (I3), (I4)`
   for `p := W₀/W₃`, `q := W₁/W₃`, `r := W₂/W₃` on `Face12RankLE2`.
4. **`face13_slope_identities`**: derives `(I1'), (I2'), (I3'), (I4')` and the `u = 6`, `u = 1`
   equations on `Face13RankLE2`.

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. Chain Rule & Lower/Upper Zariski Density Helpers -/

/-- Wronskian `W_j(a, b) = pderiv j a * b - a * pderiv j b` of a 4-variable pencil `(a, b)`. -/
def wronsk4 (j : Fin 4) (a b : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  pderiv j a * b - a * pderiv j b

theorem notMem_vars_wronsk4 {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1) (j : Fin 4) :
    j ∉ (wronsk4 j a b).vars := by
  have ha_eq := eq_pderiv_mul_X_add_of_deg_le_one (ha j)
  have hb_eq := eq_pderiv_mul_X_add_of_deg_le_one (hb j)
  have heq : wronsk4 j a b = pderiv j a * evalVarZero j b - evalVarZero j a * pderiv j b := by
    unfold wronsk4
    set da := pderiv j a
    set db := pderiv j b
    have ha' : a = da * X j + evalVarZero j a := ha_eq
    have hb' : b = db * X j + evalVarZero j b := hb_eq
    calc da * b - a * db
        = da * (db * X j + evalVarZero j b) - (da * X j + evalVarZero j a) * db := by
          nth_rw 1 [hb']; nth_rw 1 [ha']
      _ = da * evalVarZero j b - evalVarZero j a * db := by ring
  rw [heq]
  intro hmem
  rcases Finset.mem_union.mp (vars_sub_subset _ hmem) with h1 | h2
  · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h1a | h1b
    · exact notMem_vars_pderiv_of_deg_le_one (ha j) h1a
    · exact notMem_vars_evalVarZero j b h1b
  · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h2a | h2b
    · exact notMem_vars_evalVarZero j a h2a
    · exact notMem_vars_pderiv_of_deg_le_one (hb j) h2b

theorem wronsk4_ne_zero_of_pderivFrac {a b : MvPolynomial (Fin 4) K} (hb0 : b ≠ 0) {j : Fin 4}
    (hpd : pderivFrac j (toRat a / toRat b) ≠ 0) : wronsk4 j a b ≠ 0 := by
  intro h0; apply hpd
  rw [pderivFrac_div_toRat j a b hb0, ← toRat_mul, ← toRat_mul, ← toRat_sub]
  change toRat (wronsk4 j a b) / _ = 0
  rw [h0, toRat_zero, zero_div]

/-- Chain rule for `pderivFrac u (aeval v a / aeval v b)`. -/
theorem pderivFrac_aeval_div (u : Fin 11) (v : Fin 4 → RatF (Fin 11) K)
    (a b : MvPolynomial (Fin 4) K) (hb : aeval v b ≠ 0) :
    pderivFrac u (aeval v a / aeval v b) =
      (∑ j : Fin 4, aeval v (wronsk4 j a b) * pderivFrac u (v j)) / (aeval v b) ^ 2 := by
  rw [pderivFrac_div, pderivFrac_aeval, pderivFrac_aeval]
  congr 1
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [wronsk4, map_sub, map_mul]
  ring

/-- `aeval (fun j ↦ cubeRestrict P c (emb j)) q = aeval (cubeRestrict P c) (rename emb q)`. -/
theorem aeval_face_eq_rename (P : MvPolynomial (Fin 8) K) (c : Fin 8) (emb : Fin 4 → Fin 8)
    (q : MvPolynomial (Fin 4) K) :
    aeval (fun j ↦ cubeRestrict P c (emb j)) q = aeval (cubeRestrict P c) (rename emb q) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j ih => simp only [map_mul, aeval_X, rename_X, ih]

/-- Generalization of `dvd_of_aeval_cubeRestrict_zero` to any lower cube `ℓ : Fin 4`. -/
theorem dvd_of_aeval_cubeRestrict_lower_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (h7 : (7 : Fin 8) ∈ P.vars)
    (hreg : regPoly (evalP P) ≠ 0) (ℓ : Fin 4) {F : MvPolynomial (Fin 8) K}
    (hF : aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) F = 0) : P ∣ F := by
  classical
  have hP := eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
  have hA7_not7 : (7 : Fin 8) ∉ (pderiv 7 P).vars := notMem_vars_pderiv_of_deg_le_one (hMA 7)
  have hB7_not7 : (7 : Fin 8) ∉ (evalVarZero 7 P).vars := notMem_vars_evalVarZero 7 P
  have hdiv : ∀ (d : ℕ) (G : MvPolynomial (Fin 8) K), G.degreeOf 7 ≤ d →
      ∃ Q R : MvPolynomial (Fin 8) K, (7 : Fin 8) ∉ R.vars ∧ (pderiv 7 P) ^ d * G = Q * P + R := by
    intro d
    induction d with
    | zero =>
      intro G hG
      exact ⟨0, G, mt mem_vars_iff_degreeOf_ne_zero.mp (by omega), by simp⟩
    | succ d ih =>
      intro G hG
      let Glo : MvPolynomial (Fin 8) K := evalVarZero 7 G
      let Ghi : MvPolynomial (Fin 8) K :=
        ∑ m ∈ G.support.filter (fun m ↦ m 7 ≠ 0),
          monomial (m - Finsupp.single 7 1) (G.coeff m)
      have hG_split : G = Ghi * X 7 + Glo := by
        ext m
        rw [MvPolynomial.coeff_add, MvPolynomial.coeff_mul_X', coeff_evalVarZero]
        by_cases hm7 : m 7 = 0
        · have hns : (7 : Fin 8) ∉ m.support := by simp [Finsupp.mem_support_iff, hm7]
          simp [hns, hm7]
        · have hmem : (7 : Fin 8) ∈ m.support := Finsupp.mem_support_iff.mpr hm7
          rw [if_pos hmem, if_neg hm7, add_zero]
          simp only [Ghi, MvPolynomial.coeff_sum, coeff_monomial]
          have hsub : ∀ n ∈ G.support.filter (fun n ↦ n 7 ≠ 0),
              (if n - Finsupp.single 7 1 = m - Finsupp.single 7 1 then G.coeff n else 0) =
                if n = m then G.coeff n else 0 := by
            intro n hn
            have hn7 : n 7 ≠ 0 := (Finset.mem_filter.mp hn).2
            have hiff : n - Finsupp.single 7 1 = m - Finsupp.single 7 1 ↔ n = m := by
              constructor
              · intro heq; ext j
                have := congrArg (fun f : Fin 8 →₀ ℕ ↦ f j) heq
                by_cases hj : j = 7
                · subst hj; simp at this; omega
                · simpa [Finsupp.single_eq_of_ne hj] using this
              · intro heq; rw [heq]
            by_cases hnm : n = m
            · rw [if_pos (hiff.mpr hnm), if_pos hnm]
            · rw [if_neg (mt hiff.mp hnm), if_neg hnm]
          rw [Finset.sum_congr rfl hsub, Finset.sum_ite_eq']
          by_cases hm : m ∈ G.support.filter (fun n ↦ n 7 ≠ 0)
          · rw [if_pos hm]
          · rw [if_neg hm]; by_contra hnz
            exact hm (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hnz, hm7⟩)
      have hGhi_deg : Ghi.degreeOf 7 ≤ d := by
        rw [degreeOf_eq_sup]
        refine Finset.sup_le fun m hm ↦ ?_
        obtain ⟨n, hn, hmn⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
        have hn_supp : n ∈ G.support := (Finset.mem_filter.mp hn).1
        have hmn_eq : m = n - Finsupp.single 7 1 :=
          Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmn)
        have hn_le : n 7 ≤ d + 1 :=
          (degreeOf_eq_sup 7 G ▸ Finset.le_sup (f := fun k : Fin 8 →₀ ℕ ↦ k 7) hn_supp).trans hG
        rw [hmn_eq]; simp; omega
      let G' : MvPolynomial (Fin 8) K := pderiv 7 P * Glo - evalVarZero 7 P * Ghi
      have hG'_deg : G'.degreeOf 7 ≤ d := by
        refine (degreeOf_sub_le 7 _ _).trans (max_le ?_ ?_)
        · refine (degreeOf_mul_le 7 _ _).trans ?_
          have h1 : (pderiv 7 P).degreeOf 7 = 0 :=
            not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr hA7_not7)
          have h2 : Glo.degreeOf 7 = 0 :=
            not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (notMem_vars_evalVarZero 7 G))
          omega
        · refine (degreeOf_mul_le 7 _ _).trans ?_
          have h1 : (evalVarZero 7 P).degreeOf 7 = 0 :=
            not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr hB7_not7)
          omega
      obtain ⟨Q', R, h7R, hQR⟩ := ih G' hG'_deg
      refine ⟨pderiv 7 P ^ d * Ghi + Q', R, h7R, ?_⟩
      have hstep : pderiv 7 P * G = Ghi * P + G' := by
        conv_lhs => rw [hG_split]
        conv_rhs => rw [hP]
        simp only [G']; ring
      calc pderiv 7 P ^ (d + 1) * G = pderiv 7 P ^ d * (pderiv 7 P * G) := by ring
        _ = pderiv 7 P ^ d * (Ghi * P + G') := by rw [hstep]
        _ = (pderiv 7 P ^ d * Ghi) * P + pderiv 7 P ^ d * G' := by ring
        _ = (pderiv 7 P ^ d * Ghi) * P + (Q' * P + R) := by rw [hQR]
        _ = (pderiv 7 P ^ d * Ghi + Q') * P + R := by ring
  obtain ⟨Q, R, h7R, hQR⟩ := hdiv (F.degreeOf 7) F le_rfl
  have hR0 : R = 0 := by
    have hev := congrArg (aeval (cubeRestrict P ⟨ℓ.val, by omega⟩)) hQR
    have hP0 : aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) P = 0 := by
      calc aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) P
          = aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv 7 P * X 7 + evalVarZero 7 P) := by rw [← hP]
        _ = aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv 7 P) * cubeRestrict P ⟨ℓ.val, by omega⟩ 7 +
            aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (evalVarZero 7 P) := by rw [map_add, map_mul, aeval_X]
        _ = toRat (lowerA (evalP P) ℓ) * (-toRat (lowerB (evalP P) ℓ) / toRat (lowerA (evalP P) ℓ)) +
            toRat (lowerB (evalP P) ℓ) := by
            rw [cubeRestrict_lower_seven P ℓ,
              aeval_cubeRestrict_lower_of_notMem P ℓ hA7_not7,
              aeval_cubeRestrict_lower_of_notMem P ℓ hB7_not7,
              ← lowerA_eq_rename hMA ℓ, ← lowerB_eq_rename hMA ℓ]
        _ = 0 := by
            have hA : toRat (lowerA (evalP P) ℓ) ≠ 0 := toRat_ne_zero_iff.mpr (lowerA_ne_zero_of_reg hreg ℓ)
            field_simp; ring
    have hR_eval : aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) R = toRat (rename (faceMap ℓ) R) :=
      aeval_cubeRestrict_lower_of_notMem P ℓ h7R
    rw [map_mul, hF, mul_zero, map_add, map_mul, hP0, mul_zero, zero_add, hR_eval] at hev
    have hren0 : rename (faceMap ℓ) R = 0 := toRat_injective (by rw [← hev, toRat_zero])
    exact rename_injective _ (faceMap_injective ℓ) (by rw [hren0, map_zero])
  rw [hR0, add_zero] at hQR
  have hdvd : P ∣ pderiv 7 P ^ F.degreeOf 7 * F := ⟨Q, by rw [hQR, mul_comm]⟩
  have hnot_dvd : ¬ P ∣ pderiv 7 P := fun ⟨U, hU⟩ ↦ by
    have hp7_ne : pderiv 7 P ≠ 0 := fun h0 ↦ by
      have hA := lowerA_ne_zero_of_reg hreg ℓ
      rw [lowerA_eq_rename hMA ℓ, h0, map_zero] at hA; exact hA rfl
    have hU0 : U ≠ 0 := fun h0 ↦ hp7_ne (by rw [hU, h0, mul_zero])
    have hdeg := congrArg (degreeOf 7) hU
    rw [degreeOf_mul_eq_add hirr.ne_zero hU0] at hdeg
    have h1 : (pderiv 7 P).degreeOf 7 = 0 := not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr hA7_not7)
    have h2 : P.degreeOf 7 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp h7
    omega
  rcases hirr.prime.dvd_or_dvd hdvd with hpow | hPF
  · exact absurd (hirr.prime.dvd_of_dvd_pow hpow) hnot_dvd
  · exact hPF

/-- Any nonzero 4-variable polynomial does NOT vanish on a proper 4-slot subset of any lower cube `ℓ`. -/
theorem aeval_lower_face_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hreg : regPoly (evalP P) ≠ 0) (ℓ : Fin 4) {emb : Fin 4 → Fin 8}
    (hinj : Function.Injective emb) {s : Fin 8} (hs : ∀ j : Fin 4, emb j ≠ s)
    {q : MvPolynomial (Fin 4) K} (hq : q ≠ 0) :
    aeval (fun j ↦ cubeRestrict P ⟨ℓ.val, by omega⟩ (emb j)) q ≠ 0 := by
  intro h0
  rw [aeval_face_eq_rename] at h0
  have hdvd : P ∣ rename emb q :=
    dvd_of_aeval_cubeRestrict_lower_zero hirr hMA (by rw [hvars]; exact Finset.mem_univ 7) hreg ℓ h0
  obtain ⟨U, hU⟩ := hdvd
  have hren_ne : rename emb q ≠ 0 := fun hz ↦ hq (rename_injective emb hinj (by rw [hz, map_zero]))
  have hU0 : U ≠ 0 := fun hz ↦ hren_ne (by rw [hU, hz, mul_zero])
  have hnot_s : s ∉ (rename emb q).vars := fun hmem ↦ by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (vars_rename emb q hmem); exact hs j hj
  have hdeg := congrArg (degreeOf s) hU
  rw [degreeOf_mul_eq_add hirr.ne_zero hU0] at hdeg
  have h1 : (rename emb q).degreeOf s = 0 := not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr hnot_s)
  have h2 : P.degreeOf s ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (by rw [hvars]; exact Finset.mem_univ s)
  omega

/-- Any nonzero 4-variable polynomial does NOT vanish on a lower-slot 4-tuple (`7 ∉ range emb`)
of any cube `c : Fin 8`. -/
theorem aeval_cube_lo_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hreg : regPoly (evalP P) ≠ 0) (c : Fin 8) {emb : Fin 4 → Fin 8}
    (hinj : Function.Injective emb) (h7 : ∀ j : Fin 4, emb j ≠ 7)
    {q : MvPolynomial (Fin 4) K} (hq : q ≠ 0) :
    aeval (fun j ↦ cubeRestrict P c (emb j)) q ≠ 0 := by
  by_cases hc : c.val < 4
  · let ℓ : Fin 4 := ⟨c.val, hc⟩
    have hce : c = ⟨ℓ.val, by omega⟩ := by ext; rfl
    rw [hce]
    exact aeval_lower_face_ne_zero hirr hMA hvars hreg ℓ hinj h7 hq
  · let i : Fin 4 := ⟨c.val - 4, by omega⟩
    have hce : c = ⟨4 + i.val, by omega⟩ := by ext; simp [i]; omega
    rw [hce, aeval_face_eq_rename]
    have hren_ne : rename emb q ≠ 0 := fun hz ↦ hq (rename_injective emb hinj (by rw [hz, map_zero]))
    have h7not : (7 : Fin 8) ∉ (rename emb q).vars := fun hmem ↦ by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (vars_rename emb q hmem); exact h7 j hj
    exact aeval_upper_ne_zero hirr hMA hvars hreg i hren_ne h7not

private theorem aeval_wronsk4 (v : Fin 4 → RatF (Fin 11) K) (j : Fin 4) (a b : MvPolynomial (Fin 4) K) :
    aeval v (wronsk4 j a b) = aeval v (pderiv j a) * aeval v b - aeval v a * aeval v (pderiv j b) := by
  simp only [wronsk4, map_sub, map_mul]

private theorem ne_zero_pair_of_mul_eq {α : Type*} [CommRing α] [NoZeroDivisors α]
    {xa xb xc xd : α} (ha : xa ≠ 0) (hb : xb ≠ 0) (h : xa * xc = xb * xd)
    (hboth : ¬ (xc = 0 ∧ xd = 0)) : xc ≠ 0 ∧ xd ≠ 0 :=
  ⟨fun hcz ↦ hboth ⟨hcz, (mul_eq_zero.mp (by rw [← h, hcz, mul_zero])).resolve_left hb⟩,
   fun hdz ↦ hboth ⟨(mul_eq_zero.mp (by rw [h, hdz, mul_zero])).resolve_left ha, hdz⟩⟩

set_option maxHeartbeats 800000 in
/-- On any cube `c : Fin 8`, if `P = rename loEmb a * rename hiEmb c0 - rename loEmb b * rename hiEmb d0`
(with `hiEmb 3 = 7`, `hiEmb 0,1,2 ≠ 7`, `loEmb` missing `7`), then `aeval (hi c) c0 ≠ 0` and
`aeval (hi c) d0 ≠ 0`! -/
theorem aeval_cube_hi_cd_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {loEmb hiEmb : Fin 4 → Fin 8}
    (hlo_inj : Function.Injective loEmb) (hhi_inj : Function.Injective hiEmb)
    (hlo7 : ∀ j : Fin 4, loEmb j ≠ 7)
    (hhi3 : hiEmb 3 = 7) (hhi_lo : ∀ j : Fin 4, j ≠ 3 → hiEmb j ≠ 7)
    {a b c0 d0 : MvPolynomial (Fin 4) K}
    (hc : ∀ j : Fin 4, c0.degreeOf j ≤ 1) (hd : ∀ j : Fin 4, d0.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c0 ≠ 0) (hd0 : d0 ≠ 0)
    (hW3_cd : wronsk4 3 d0 c0 ≠ 0)
    (hP : P = rename loEmb a * rename hiEmb c0 - rename loEmb b * rename hiEmb d0)
    (c : Fin 8) :
    aeval (fun j ↦ cubeRestrict P c (hiEmb j)) c0 ≠ 0 ∧
    aeval (fun j ↦ cubeRestrict P c (hiEmb j)) d0 ≠ 0 := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have ha_lo : aeval (fun j ↦ cubeRestrict P c (loEmb j)) a ≠ 0 :=
    aeval_cube_lo_ne_zero hirr hMA hvars hreg c hlo_inj hlo7 ha0
  have hb_lo : aeval (fun j ↦ cubeRestrict P c (loEmb j)) b ≠ 0 :=
    aeval_cube_lo_ne_zero hirr hMA hvars hreg c hlo_inj hlo7 hb0
  have hP0 : aeval (fun j ↦ cubeRestrict P c (loEmb j)) a * aeval (fun j ↦ cubeRestrict P c (hiEmb j)) c0 =
      aeval (fun j ↦ cubeRestrict P c (loEmb j)) b * aeval (fun j ↦ cubeRestrict P c (hiEmb j)) d0 := by
    have h0 : aeval (cubeRestrict P c) (rename loEmb a * rename hiEmb c0 - rename loEmb b * rename hiEmb d0) = 0 := by
      rw [← hP]; exact aeval_cubeRestrict_eq_zero hMA hGA c
    simp only [map_sub, map_mul, ← aeval_face_eq_rename] at h0
    exact sub_eq_zero.mp h0
  have hW_ne : aeval (fun j ↦ cubeRestrict P c (hiEmb j)) (wronsk4 3 d0 c0) ≠ 0 := by
    have h3not : (3 : Fin 4) ∉ (wronsk4 3 d0 c0).vars := notMem_vars_wronsk4 hd hc 3
    by_cases hcv : c.val < 4
    · let ℓ : Fin 4 := ⟨c.val, hcv⟩
      have hce : c = ⟨ℓ.val, by omega⟩ := by ext; rfl
      rw [hce, aeval_face_eq_rename]
      have h7W : (7 : Fin 8) ∉ (rename hiEmb (wronsk4 3 d0 c0)).vars := fun hmem ↦ by
        obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp (vars_rename hiEmb _ hmem)
        by_cases hj3 : j = 3
        · exact h3not (hj3 ▸ hj)
        · exact hhi_lo j hj3 hjeq
      rw [aeval_cubeRestrict_lower_of_notMem P ℓ h7W]
      intro hz
      have hren0 : rename (faceMap ℓ) (rename hiEmb (wronsk4 3 d0 c0)) = 0 :=
        toRat_injective (hz.trans toRat_zero.symm)
      exact hW3_cd (rename_injective hiEmb hhi_inj (rename_injective (faceMap ℓ) (faceMap_injective ℓ)
        (hren0.trans (map_zero _).symm)))
    · let i : Fin 4 := ⟨c.val - 4, by omega⟩
      have hce : c = ⟨4 + i.val, by omega⟩ := by ext; simp [i]; omega
      rw [hce, aeval_face_eq_rename]
      have hren_ne : rename hiEmb (wronsk4 3 d0 c0) ≠ 0 := fun hz ↦
        hW3_cd (rename_injective hiEmb hhi_inj (hz.trans (map_zero _).symm))
      have h7W : (7 : Fin 8) ∉ (rename hiEmb (wronsk4 3 d0 c0)).vars := fun hmem ↦ by
        obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp (vars_rename hiEmb _ hmem)
        by_cases hj3 : j = 3
        · exact h3not (hj3 ▸ hj)
        · exact hhi_lo j hj3 hjeq
      exact aeval_upper_ne_zero hirr hMA hvars hreg i hren_ne h7W
  have hboth_ne : ¬ (aeval (fun j ↦ cubeRestrict P c (hiEmb j)) c0 = 0 ∧
      aeval (fun j ↦ cubeRestrict P c (hiEmb j)) d0 = 0) := by
    rintro ⟨hc_z, hd_z⟩
    apply hW_ne
    rw [aeval_wronsk4, hc_z, hd_z, mul_zero, zero_mul, sub_self]
  exact ne_zero_pair_of_mul_eq ha_lo hb_lo hP0 hboth_ne

/-! ## §2. Constant-Möbius Coupling on `Face12RankLE2` and `Face13RankLE2` -/

private theorem cubeVertex_lower_lt_11 (ℓ : Fin 4) (s : Fin 8) (hs : s ≠ 7) :
    (cubeVertex ⟨ℓ.val, by omega⟩ s).val < 11 := by
  revert ℓ s hs; decide

private theorem cubeVertex_injective (c : Fin 8) : Function.Injective (cubeVertex c) := by
  fin_cases c <;> decide

/-- **Generic Constant-Möbius Coupling Engine**:
given a complementary face split `(loEmb, hiEmb)` (`hiEmb 3 = 7`) and a 4-cube configuration
`(ℓ1, ℓ2, u1, u2)` such that:
* `lo(ℓ1) = lo(ℓ2)` (so `Ψ(hi ℓ1) = Ψ(hi ℓ2)`),
* `hi(u1) = hi(u2)` (so `Φ(lo u1) = Φ(lo u2)`),
* `lo(u1) = hi(ℓ1)` and `lo(u2) = hi(ℓ2)`,
* the 3 raw coordinates `hi(ℓ1)_0, hi(ℓ1)_1, hi(ℓ1)_2` are distinct coordinates `w0, w1, w2 : Fin 11`
  that do NOT appear in `hi(ℓ2)` (nor in `lo(ℓ2)` except via `ℓ2` — specifically `pderivFrac (w j) (hi ℓ2) = 0`),
we immediately conclude `pderivFrac j Φ * pderivFrac 3 Ψ = pderivFrac 3 Φ * pderivFrac j Ψ` for all `j`,
hence constant-Möbius coupling `Φ = (p*Ψ + q)/(r*Ψ + s)`! -/
private theorem face_const_mobius_of_quad [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {loEmb hiEmb : Fin 4 → Fin 8}
    (hlo_inj : Function.Injective loEmb) (hhi_inj : Function.Injective hiEmb)
    (hdisj : ∀ i j : Fin 4, loEmb i ≠ hiEmb j)
    (hlo7 : ∀ j : Fin 4, loEmb j ≠ 7)
    (hhi3 : hiEmb 3 = 7) (hhi_lo : ∀ j : Fin 4, j ≠ 3 → hiEmb j ≠ 7)
    (hsplit : SplitRankLE2 (Finset.univ.image loEmb) (Finset.univ.image hiEmb) P)
    (ℓ1 ℓ2 : Fin 4) (u1 u2 : Fin 8)
    (hlo_eq : ∀ j : Fin 4, cubeVertex ⟨ℓ1.val, by omega⟩ (loEmb j) = cubeVertex ⟨ℓ2.val, by omega⟩ (loEmb j))
    (hhi_eq : ∀ j : Fin 4, cubeVertex u1 (hiEmb j) = cubeVertex u2 (hiEmb j))
    (hbridge1 : ∀ j : Fin 4, cubeVertex u1 (loEmb j) = cubeVertex ⟨ℓ1.val, by omega⟩ (hiEmb j))
    (hbridge2 : ∀ j : Fin 4, cubeVertex u2 (loEmb j) = cubeVertex ⟨ℓ2.val, by omega⟩ (hiEmb j))
    (w : Fin 3 → Fin 11)
    (hw_raw : ∀ k : Fin 3, cubeVertex ⟨ℓ1.val, by omega⟩ (hiEmb ⟨k.val, by omega⟩) = ⟨(w k).val, by omega⟩)
    (hw_not_ℓ2 : ∀ (k : Fin 3) (s : Fin 8), s ≠ 7 → faceMap ℓ2 s ≠ w k)
    (hw_not_hi2 : ∀ (k : Fin 3) (j : Fin 4), j ≠ 3 → cubeVertex ⟨ℓ2.val, by omega⟩ (hiEmb j) ≠ ⟨(w k).val, by omega⟩) :
    ∃ (a b : MvPolynomial (Fin 4) K) (p q r s κ : K),
      (∀ j : Fin 4, a.degreeOf j ≤ 1) ∧ (∀ j : Fin 4, b.degreeOf j ≤ 1) ∧
      a ≠ 0 ∧ b ≠ 0 ∧ IsRelPrime a b ∧
      (∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0) ∧
      p * s - q * r ≠ 0 ∧ κ ≠ 0 ∧
      C (p * s - q * r) * P =
        C κ * (rename loEmb a * (C p * rename hiEmb b - C r * rename hiEmb a) -
               rename loEmb b * (C s * rename hiEmb a - C q * rename hiEmb b)) := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  obtain ⟨A, B, C0, D, hA, hB, hC, hD, hvA, hvB, hvC, hvD, hP_eq⟩ := hsplit
  let a := restrictFace loEmb A
  let b := restrictFace loEmb B
  let c := restrictFace hiEmb C0
  let d := restrictFace hiEmb D
  have ha : ∀ j, a.degreeOf j ≤ 1 := degreeOf_restrictFace_le_one hlo_inj hA hvA
  have hb : ∀ j, b.degreeOf j ≤ 1 := degreeOf_restrictFace_le_one hlo_inj hB hvB
  have hc : ∀ j, c.degreeOf j ≤ 1 := degreeOf_restrictFace_le_one hhi_inj hC hvC
  have hd : ∀ j, d.degreeOf j ≤ 1 := degreeOf_restrictFace_le_one hhi_inj hD hvD
  have hP : P = rename loEmb a * rename hiEmb c - rename loEmb b * rename hiEmb d := by
    rw [hP_eq, rename_restrictFace hlo_inj hvA, rename_restrictFace hlo_inj hvB,
      rename_restrictFace hhi_inj hvC, rename_restrictFace hhi_inj hvD]
  obtain ⟨ha0, hb0, hc0, hd0, hrel_ab, hrel_cd, hpd_ab, hpd_cd⟩ :=
    faceSplit_nondeg_and_coprime hlo_inj hhi_inj hdisj hirr hMA hvars ha hb hc hd hP
  have hW3_cd : wronsk4 3 d c ≠ 0 := wronsk4_ne_zero_of_pderivFrac hc0 (hpd_cd 3)
  let v1 : Fin 4 → RatF (Fin 11) K := fun j ↦ cubeRestrict P ⟨ℓ1.val, by omega⟩ (hiEmb j)
  let v2 : Fin 4 → RatF (Fin 11) K := fun j ↦ cubeRestrict P ⟨ℓ2.val, by omega⟩ (hiEmb j)
  have hcd_ne : ∀ cube : Fin 8,
      aeval (fun j ↦ cubeRestrict P cube (hiEmb j)) c ≠ 0 ∧
      aeval (fun j ↦ cubeRestrict P cube (hiEmb j)) d ≠ 0 :=
    aeval_cube_hi_cd_ne_zero hirr hMA hvars hGA hlo_inj hhi_inj hlo7 hhi3 hhi_lo hc hd ha0 hb0 hc0 hd0 hW3_cd hP
  have hb_lo_ne : ∀ cube : Fin 8, aeval (fun j ↦ cubeRestrict P cube (loEmb j)) b ≠ 0 := fun cube ↦
    aeval_cube_lo_ne_zero hirr hMA hvars hreg cube hlo_inj hlo7 hb0
  have hrat_cube : ∀ cube : Fin 8,
      aeval (fun j ↦ cubeRestrict P cube (loEmb j)) a / aeval (fun j ↦ cubeRestrict P cube (loEmb j)) b =
      aeval (fun j ↦ cubeRestrict P cube (hiEmb j)) d / aeval (fun j ↦ cubeRestrict P cube (hiEmb j)) c := by
    intro cube
    have h0 : aeval (cubeRestrict P cube) (rename loEmb a * rename hiEmb c - rename loEmb b * rename hiEmb d) = 0 := by
      rw [← hP]; exact aeval_cubeRestrict_eq_zero hMA hGA cube
    rw [map_sub, map_mul, map_mul, ← aeval_face_eq_rename, ← aeval_face_eq_rename,
      ← aeval_face_eq_rename, ← aeval_face_eq_rename] at h0
    rw [div_eq_div_iff (hb_lo_ne cube) (hcd_ne cube).1]
    linear_combination h0
  -- Equality of `Ψ(v1) = Ψ(v2)` (from `lo(ℓ1) = lo(ℓ2)`) and `Φ(v1) = Φ(v2)` (from `hi(u1) = hi(u2)`):
  have hΨ_eq : aeval v1 d / aeval v1 c = aeval v2 d / aeval v2 c := by
    dsimp only [v1, v2]
    rw [← hrat_cube ⟨ℓ1.val, by omega⟩, ← hrat_cube ⟨ℓ2.val, by omega⟩]
    have hlo_v : (fun j ↦ cubeRestrict P ⟨ℓ1.val, by omega⟩ (loEmb j)) =
        (fun j ↦ cubeRestrict P ⟨ℓ2.val, by omega⟩ (loEmb j)) :=
      funext fun j ↦ by simp only [cubeRestrict, hlo_eq j]
    rw [hlo_v]
  have hΦ_eq : aeval v1 a / aeval v1 b = aeval v2 a / aeval v2 b := by
    have hv1_u1 : v1 = fun j ↦ cubeRestrict P u1 (loEmb j) :=
      funext fun j ↦ by simp only [v1, cubeRestrict, hbridge1 j]
    have hv2_u2 : v2 = fun j ↦ cubeRestrict P u2 (loEmb j) :=
      funext fun j ↦ by simp only [v2, cubeRestrict, hbridge2 j]
    rw [hv1_u1, hv2_u2, hrat_cube u1, hrat_cube u2]
    have hhi_v : (fun j ↦ cubeRestrict P u1 (hiEmb j)) = (fun j ↦ cubeRestrict P u2 (hiEmb j)) :=
      funext fun j ↦ by simp only [cubeRestrict, hhi_eq j]
    rw [hhi_v]
  -- `pderivFrac (w k)` kills every coordinate of `v2`:
  have hpd_v2 : ∀ (k : Fin 3) (j : Fin 4), pderivFrac (w k) (v2 j) = 0 := by
    intro k j
    dsimp only [v2, cubeRestrict]
    by_cases hj3 : j = 3
    · subst hj3
      have hsol : solCoord P (cubeVertex ⟨ℓ2.val, by omega⟩ (hiEmb 3)) =
          solCoord P ⟨11 + ℓ2.val, by omega⟩ := by
        rw [hhi3]; fin_cases ℓ2 <;> rfl
      rw [hsol]
      exact pderivFrac_solCoord_lower_eq_zero hreg (w k) ℓ2 (hw_not_ℓ2 k)
    · have hlt : (cubeVertex ⟨ℓ2.val, by omega⟩ (hiEmb j)).val < 11 :=
        cubeVertex_lower_lt_11 ℓ2 (hiEmb j) (hhi_lo j hj3)
      let idx : Fin 11 := ⟨(cubeVertex ⟨ℓ2.val, by omega⟩ (hiEmb j)).val, hlt⟩
      have hidx_eq : cubeVertex ⟨ℓ2.val, by omega⟩ (hiEmb j) = ⟨idx.val, by omega⟩ := by ext; rfl
      have hne : idx ≠ w k := fun h ↦
        hw_not_hi2 k j hj3 (hidx_eq.trans (Fin.ext (congrArg Fin.val h : idx.val = (w k).val)))
      rw [hidx_eq, solCoord_init, pderivFrac_toRat, pderiv_X, Pi.single_apply, if_neg hne, toRat_zero]
  -- `pderivFrac (w k) (v1 j) = if j = k then 1 else 0` for `j ≠ 3`!
  have hpd_v1 : ∀ (k : Fin 3) (j : Fin 4), j ≠ 3 →
      pderivFrac (w k) (v1 j) = if j.val = k.val then 1 else 0 := by
    intro k j hj3
    let j3 : Fin 3 := ⟨j.val, by omega⟩
    have hj_eq : j = ⟨j3.val, by omega⟩ := by ext; rfl
    rw [hj_eq]; dsimp only [v1, cubeRestrict]
    rw [hw_raw j3, solCoord_init, pderivFrac_toRat, pderiv_X, Pi.single_apply]
    by_cases hjk : j3 = k
    · subst hjk; simp [toRat_one]
    · have hne : w j3 ≠ w k := fun heq ↦ hjk (by
        have h1 := hw_raw j3; have h2 := hw_raw k
        have hval : (w j3).val = (w k).val := congrArg Fin.val heq
        have hmw : (⟨(w j3).val, by omega⟩ : Fin 16) = ⟨(w k).val, by omega⟩ := Fin.ext hval
        have hcv : cubeVertex ⟨ℓ1.val, by omega⟩ (hiEmb ⟨j3.val, by omega⟩) =
            cubeVertex ⟨ℓ1.val, by omega⟩ (hiEmb ⟨k.val, by omega⟩) :=
          h1.trans (hmw.trans h2.symm)
        have hhi_eq' := hhi_inj (cubeVertex_injective ⟨ℓ1.val, by omega⟩ hcv)
        have hval2 : j3.val = k.val := congrArg (Fin.val : Fin 4 → ℕ) hhi_eq'
        exact Fin.ext hval2)
      have hval_ne : j3.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
      simp [hne, hval_ne, toRat_zero]
  -- Differentiate `hΦ_eq` and `hΨ_eq` wrt `w k` (`k = 0, 1, 2`)!
  have hv1_b_ne : aeval v1 b ≠ 0 := aeval_lower_face_ne_zero hirr hMA hvars hreg ℓ1 hhi_inj
    (fun j h ↦ hdisj 0 j h.symm) hb0
  have hv2_b_ne : aeval v2 b ≠ 0 := aeval_lower_face_ne_zero hirr hMA hvars hreg ℓ2 hhi_inj
    (fun j h ↦ hdisj 0 j h.symm) hb0
  have hpar_v1 : ∀ k : Fin 3,
      aeval v1 (wronsk4 ⟨k.val, by omega⟩ a b * wronsk4 3 d c -
                wronsk4 3 a b * wronsk4 ⟨k.val, by omega⟩ d c) = 0 := by
    intro k
    have hpdΦ0 : pderivFrac (w k) (aeval v1 a / aeval v1 b) = 0 := by
      rw [hΦ_eq, pderivFrac_aeval_div (w k) v2 a b hv2_b_ne]
      simp [hpd_v2 k]
    have hpdΨ0 : pderivFrac (w k) (aeval v1 d / aeval v1 c) = 0 := by
      rw [hΨ_eq, pderivFrac_aeval_div (w k) v2 d c (hcd_ne ⟨ℓ2.val, by omega⟩).1]
      simp [hpd_v2 k]
    rw [pderivFrac_aeval_div (w k) v1 a b hv1_b_ne, div_eq_zero_iff] at hpdΦ0
    rw [pderivFrac_aeval_div (w k) v1 d c (hcd_ne ⟨ℓ1.val, by omega⟩).1, div_eq_zero_iff] at hpdΨ0
    have hΦ_sum := hpdΦ0.resolve_right (pow_ne_zero 2 hv1_b_ne)
    have hΨ_sum := hpdΨ0.resolve_right (pow_ne_zero 2 (hcd_ne ⟨ℓ1.val, by omega⟩).1)
    have hsimp_sum : ∀ f : Fin 4 → RatF (Fin 11) K,
        (∑ j : Fin 4, f j * pderivFrac (w k) (v1 j)) =
          f ⟨k.val, by omega⟩ + f 3 * pderivFrac (w k) (v1 3) := fun f ↦ by
      rw [Fin.sum_univ_four, hpd_v1 k 0 (by decide), hpd_v1 k 1 (by decide), hpd_v1 k 2 (by decide)]
      fin_cases k <;> simp
    rw [hsimp_sum] at hΦ_sum hΨ_sum
    simp only [map_sub, map_mul]
    linear_combination aeval v1 (wronsk4 3 d c) * hΦ_sum - aeval v1 (wronsk4 3 a b) * hΨ_sum
  -- Lift `aeval v1 (W_k(a,b)*W_3(d,c) - W_3(a,b)*W_k(d,c)) = 0` to `RatF (Fin 4) K` via lower-face Zariski density!
  have hpar4 : ∀ j : Fin 4,
      pderivFrac j (toRat a / toRat b) * pderivFrac 3 (toRat d / toRat c) =
      pderivFrac 3 (toRat a / toRat b) * pderivFrac j (toRat d / toRat c) := by
    intro j
    by_cases hj3 : j = 3
    · subst hj3; ring
    · let k : Fin 3 := ⟨j.val, by omega⟩
      have hj_eq : j = ⟨k.val, by omega⟩ := by ext; rfl
      rw [hj_eq]
      have hpoly0 : wronsk4 ⟨k.val, by omega⟩ a b * wronsk4 3 d c -
          wronsk4 3 a b * wronsk4 ⟨k.val, by omega⟩ d c = 0 := by
        by_contra hne
        exact aeval_lower_face_ne_zero hirr hMA hvars hreg ℓ1 hhi_inj
          (fun t ht ↦ hdisj 0 t ht.symm) hne (hpar_v1 k)
      rw [pderivFrac_div_toRat _ a b hb0, pderivFrac_div_toRat 3 d c hc0,
        pderivFrac_div_toRat 3 a b hb0, pderivFrac_div_toRat _ d c hc0]
      have hnum := congrArg toRat hpoly0
      simp only [wronsk4, toRat_sub, toRat_mul, toRat_zero] at hnum
      rw [div_mul_div_comm, div_mul_div_comm]
      congr 1; linear_combination hnum
  obtain ⟨p, q, r, s, hdet, hmob⟩ :=
    exists_const_mobius_of_parallel_grad ha hb hc hd hb0 hc0 (hpd_ab 3) (hpd_cd 3) hpar4
  obtain ⟨κ, hκ0, hP_mob⟩ := faceSplit_mobius_poly_eq ha0 hb0 hrel_ab hrel_cd hdet hmob
  exact ⟨a, b, p, q, r, s, κ, ha, hb, ha0, hb0, hrel_ab, hpd_ab, hdet, hκ0, by rw [hP]; exact hP_mob⟩

/-- **Constant-Möbius Coupling on `Face12RankLE2`**! -/
theorem face12_const_mobius_coupling [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hF12 : Face12RankLE2 P) :
    ∃ (a b : MvPolynomial (Fin 4) K) (p q r s κ : K),
      (∀ j : Fin 4, a.degreeOf j ≤ 1) ∧ (∀ j : Fin 4, b.degreeOf j ≤ 1) ∧
      a ≠ 0 ∧ b ≠ 0 ∧ IsRelPrime a b ∧
      (∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0) ∧
      p * s - q * r ≠ 0 ∧ κ ≠ 0 ∧
      C (p * s - q * r) * P =
        C κ * (rename face12LoMap a * (C p * rename face12HiMap b - C r * rename face12HiMap a) -
               rename face12LoMap b * (C s * rename face12HiMap a - C q * rename face12HiMap b)) := by
  have hsp : SplitRankLE2 (Finset.univ.image face12LoMap) (Finset.univ.image face12HiMap) P := by
    have h1 : Finset.univ.image face12LoMap = face12Lo := by decide
    have h2 : Finset.univ.image face12HiMap = face12Hi := by decide
    rw [h1, h2]; exact hF12
  exact face_const_mobius_of_quad hirr hMA hvars hGA
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hsp 0 1 6 7
    (by decide) (by decide) (by decide) (by decide)
    ![3, 6, 8]
    (by decide) (by decide) (by decide)

/-- **Constant-Möbius Coupling on `Face13RankLE2`**! -/
theorem face13_const_mobius_coupling [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hF13 : Face13RankLE2 P) :
    ∃ (a b : MvPolynomial (Fin 4) K) (p q r s κ : K),
      (∀ j : Fin 4, a.degreeOf j ≤ 1) ∧ (∀ j : Fin 4, b.degreeOf j ≤ 1) ∧
      a ≠ 0 ∧ b ≠ 0 ∧ IsRelPrime a b ∧
      (∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0) ∧
      p * s - q * r ≠ 0 ∧ κ ≠ 0 ∧
      C (p * s - q * r) * P =
        C κ * (rename face13LoMap a * (C p * rename face13HiMap b - C r * rename face13HiMap a) -
               rename face13LoMap b * (C s * rename face13HiMap a - C q * rename face13HiMap b)) := by
  have hsp : SplitRankLE2 (Finset.univ.image face13LoMap) (Finset.univ.image face13HiMap) P := by
    have h1 : Finset.univ.image face13LoMap = face13Lo := by decide
    have h2 : Finset.univ.image face13HiMap = face13Hi := by decide
    rw [h1, h2]; exact hF13
  exact face_const_mobius_of_quad hirr hMA hvars hGA
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hsp 1 2 5 6
    (by decide) (by decide) (by decide) (by decide)
    ![2, 5, 9]
    (by decide) (by decide) (by decide)

/-! ## §3. Cube-Level Slope Formula and Nonvanishing Under Constant-Möbius Coupling -/

/-- Under constant-Möbius coupling `C (p*s - q*r) * P = C κ * (A*(p*B' - r*A') - B*(s*A' - q*B'))`,
on every cube `c : Fin 8`:
* `aeval (hi c) b ≠ 0`, `aeval (lo c) b ≠ 0`, `aeval (hi c) (wronsk4 3 a b) ≠ 0`,
* `r * Φ(lo c) + s ≠ 0` and `Φ(hi c) = (p * Φ(lo c) + q) / (r * Φ(lo c) + s)`?
  Wait: check the sign in `A*(p*B' - r*A') - B*(s*A' - q*B') = 0`:
  `(p*A + q*B)*B' = (r*A + s*B)*A'`, so `A'/B' = (p*(A/B) + q) / (r*(A/B) + s)`!! -/
theorem face_coupled_cube_props [Infinite K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {loEmb hiEmb : Fin 4 → Fin 8}
    (hlo_inj : Function.Injective loEmb) (hhi_inj : Function.Injective hiEmb)
    (hlo7 : ∀ j : Fin 4, loEmb j ≠ 7)
    (hhi3 : hiEmb 3 = 7) (hhi_lo : ∀ j : Fin 4, j ≠ 3 → hiEmb j ≠ 7)
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpd3 : pderivFrac 3 (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename loEmb a * (C p * rename hiEmb b - C r * rename hiEmb a) -
             rename loEmb b * (C s * rename hiEmb a - C q * rename hiEmb b)))
    (c : Fin 8) :
    let vlo : Fin 4 → RatF (Fin 11) K := fun j ↦ cubeRestrict P c (loEmb j)
    let vhi : Fin 4 → RatF (Fin 11) K := fun j ↦ cubeRestrict P c (hiEmb j)
    aeval vlo b ≠ 0 ∧ aeval vhi b ≠ 0 ∧
    aeval vhi (wronsk4 3 a b) ≠ 0 ∧
    (algebraMap K (RatF (Fin 11) K) r * (aeval vlo a / aeval vlo b) + algebraMap K _ s ≠ 0) ∧
    aeval vhi a / aeval vhi b =
      (algebraMap K (RatF (Fin 11) K) p * (aeval vlo a / aeval vlo b) + algebraMap K _ q) /
      (algebraMap K (RatF (Fin 11) K) r * (aeval vlo a / aeval vlo b) + algebraMap K _ s) := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  intro vlo vhi
  have hW3_ne : wronsk4 3 a b ≠ 0 := wronsk4_ne_zero_of_pderivFrac hb0 hpd3
  have hlo_b : aeval vlo b ≠ 0 := aeval_cube_lo_ne_zero hirr hMA hvars hreg c hlo_inj hlo7 hb0
  -- `aeval vhi (wronsk4 3 a b) ≠ 0`: since `3 ∉ (wronsk4 3 a b).vars`, `7 ∉ (rename hiEmb (wronsk4 3 a b)).vars`!
  have hhi_W3 : aeval vhi (wronsk4 3 a b) ≠ 0 := by
    have h3not := notMem_vars_wronsk4 ha hb 3
    have h7W : (7 : Fin 8) ∉ (rename hiEmb (wronsk4 3 a b)).vars := fun hmem ↦ by
      obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp (vars_rename hiEmb _ hmem)
      by_cases hj3 : j = 3
      · exact h3not (hj3 ▸ hj)
      · exact hhi_lo j hj3 hjeq
    rw [show aeval vhi (wronsk4 3 a b) = aeval (cubeRestrict P c) (rename hiEmb (wronsk4 3 a b)) from
      aeval_face_eq_rename P c hiEmb _]
    by_cases hcv : c.val < 4
    · let ℓ : Fin 4 := ⟨c.val, hcv⟩
      have hce : c = ⟨ℓ.val, by omega⟩ := by ext; rfl
      rw [hce, aeval_cubeRestrict_lower_of_notMem P ℓ h7W]
      intro hz
      have hren0 : rename (faceMap ℓ) (rename hiEmb (wronsk4 3 a b)) = 0 :=
        toRat_injective (hz.trans toRat_zero.symm)
      exact hW3_ne (rename_injective hiEmb hhi_inj (rename_injective (faceMap ℓ) (faceMap_injective ℓ)
        (hren0.trans (map_zero _).symm)))
    · let i : Fin 4 := ⟨c.val - 4, by omega⟩
      have hce : c = ⟨4 + i.val, by omega⟩ := by ext; simp [i]; omega
      rw [hce]
      exact aeval_upper_ne_zero hirr hMA hvars hreg i
        (fun hz ↦ hW3_ne (rename_injective hiEmb hhi_inj (by rw [hz, map_zero]))) h7W
  -- Evaluate `hP` on cube `c`:
  have hev0 : aeval vlo a * (algebraMap K _ p * aeval vhi b - algebraMap K _ r * aeval vhi a) -
      aeval vlo b * (algebraMap K _ s * aeval vhi a - algebraMap K _ q * aeval vhi b) = 0 := by
    have h0 := congrArg (aeval (cubeRestrict P c)) hP
    rw [map_mul, aeval_cubeRestrict_eq_zero hMA hGA c, mul_zero,
      map_mul, aeval_C, map_sub, map_mul, map_mul, map_sub, map_sub,
      map_mul, map_mul, map_mul, map_mul, aeval_C, aeval_C, aeval_C, aeval_C,
      ← aeval_face_eq_rename, ← aeval_face_eq_rename, ← aeval_face_eq_rename, ← aeval_face_eq_rename] at h0
    have hκ' : algebraMap K (RatF (Fin 11) K) κ ≠ 0 := by
      intro hz; exact hκ0 ((algebraMap K (RatF (Fin 11) K)).injective (by rw [hz, map_zero]))
    exact (mul_eq_zero.mp h0.symm).resolve_left hκ'
  -- Neither `aeval vhi a` and `aeval vhi b` can both vanish (else `wronsk4 3 a b` vanishes at `vhi`!):
  have hnot_both : ¬ (aeval vhi a = 0 ∧ aeval vhi b = 0) := by
    rintro ⟨haz, hbz⟩; apply hhi_W3
    unfold wronsk4; rw [map_sub, map_mul, map_mul, haz, hbz]; ring
  -- `r * aeval vlo a + s * aeval vlo b ≠ 0`!
  -- Because if `r * aeval vlo a + s * aeval vlo b = 0`, then `aeval vlo (C r * a + C s * b) = 0`,
  -- so `C r * a + C s * b = 0` (by `aeval_cube_lo_ne_zero`), contradicting `pderivFrac 3 (a/b) ≠ 0` and `(r, s) ≠ (0, 0)`!
  have hrs_poly_ne : C r * a + C s * b ≠ 0 := by
    intro hz
    have hW := congrArg (fun Q : MvPolynomial (Fin 4) K ↦ pderiv 3 Q * b - Q * pderiv 3 b) hz
    simp only [map_add, pderiv_C_mul, map_zero, zero_sub, mul_zero] at hW
    have hW' : C r * wronsk4 3 a b = 0 := by unfold wronsk4; linear_combination hW
    rcases mul_eq_zero.mp hW' with hr0 | hW0
    · have hr' : r = 0 := MvPolynomial.C_injective (Fin 4) K (by simpa using hr0)
      rw [hr', map_zero, zero_mul, zero_add] at hz
      have hs' : s = 0 := MvPolynomial.C_injective (Fin 4) K (by
        simpa using (mul_eq_zero.mp hz).resolve_right hb0)
      exact hdet (by rw [hr', hs']; ring)
    · exact hW3_ne hW0
  have hrs_lo : algebraMap K (RatF (Fin 11) K) r * aeval vlo a + algebraMap K _ s * aeval vlo b ≠ 0 := by
    have hne := aeval_cube_lo_ne_zero hirr hMA hvars hreg c hlo_inj hlo7 hrs_poly_ne
    simpa only [map_add, map_mul, aeval_C] using hne
  have hden_ne : algebraMap K (RatF (Fin 11) K) r * (aeval vlo a / aeval vlo b) + algebraMap K _ s ≠ 0 := by
    intro hz; apply hrs_lo
    have h1 := congrArg (· * aeval vlo b) hz
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hlo_b, zero_mul] at h1
    exact h1
  have hhi_b : aeval vhi b ≠ 0 := by
    intro hbz
    rw [hbz] at hev0
    have ha0' : aeval vhi a = 0 := (mul_eq_zero.mp (by linear_combination -hev0 :
      (algebraMap K _ r * aeval vlo a + algebraMap K _ s * aeval vlo b) * aeval vhi a = 0)).resolve_left hrs_lo
    exact hnot_both ⟨ha0', hbz⟩
  refine ⟨hlo_b, hhi_b, hhi_W3, hden_ne, ?_⟩
  rw [div_eq_div_iff hhi_b hden_ne]
  refine mul_right_cancel₀ hlo_b ?_
  have h1 : (algebraMap K (RatF (Fin 11) K) r * (aeval vlo a / aeval vlo b) + algebraMap K _ s) * aeval vlo b =
      algebraMap K _ r * aeval vlo a + algebraMap K _ s * aeval vlo b := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hlo_b]
  have h2 : (algebraMap K (RatF (Fin 11) K) p * (aeval vlo a / aeval vlo b) + algebraMap K _ q) * aeval vlo b =
      algebraMap K _ p * aeval vlo a + algebraMap K _ q * aeval vlo b := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hlo_b]
  rw [mul_assoc, h1, mul_right_comm _ (aeval vhi b), h2]
  linear_combination -hev0

/-- **Zero-derivative slope equation on any coupled cube `c`**:
if coordinate `u : Fin 11` kills all 4 entries of `lo c` (`∀ j, pderivFrac u (lo c j) = 0`),
then `∑ j : Fin 4, aeval (hi c) (wronsk4 j a b) * pderivFrac u (hi c j) = 0`! -/
theorem face_coupled_hi_deriv_zero [Infinite K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {loEmb hiEmb : Fin 4 → Fin 8}
    (hlo_inj : Function.Injective loEmb) (hhi_inj : Function.Injective hiEmb)
    (hlo7 : ∀ j : Fin 4, loEmb j ≠ 7)
    (hhi3 : hiEmb 3 = 7) (hhi_lo : ∀ j : Fin 4, j ≠ 3 → hiEmb j ≠ 7)
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpd3 : pderivFrac 3 (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename loEmb a * (C p * rename hiEmb b - C r * rename hiEmb a) -
             rename loEmb b * (C s * rename hiEmb a - C q * rename hiEmb b)))
    (c : Fin 8) (u : Fin 11)
    (hlo_kill : ∀ j : Fin 4, pderivFrac u (cubeRestrict P c (loEmb j)) = 0) :
    ∑ j : Fin 4,
      aeval (fun k ↦ cubeRestrict P c (hiEmb k)) (wronsk4 j a b) *
        pderivFrac u (cubeRestrict P c (hiEmb j)) = 0 := by
  obtain ⟨hlo_b, hhi_b, _, hden_ne, hmob⟩ :=
    face_coupled_cube_props hirr hMA hvars hGA hlo_inj hhi_inj hlo7 hhi3 hhi_lo ha hb ha0 hb0 hpd3 hdet hκ0 hP c
  set vlo : Fin 4 → RatF (Fin 11) K := fun j ↦ cubeRestrict P c (loEmb j)
  set vhi : Fin 4 → RatF (Fin 11) K := fun j ↦ cubeRestrict P c (hiEmb j)
  have hpd_lo : pderivFrac u (aeval vlo a / aeval vlo b) = 0 := by
    rw [pderivFrac_aeval_div u vlo a b hlo_b,
      Finset.sum_eq_zero (fun j _ ↦ by rw [hlo_kill j, mul_zero]), zero_div]
  have hpd_hi : pderivFrac u (aeval vhi a / aeval vhi b) = 0 := by
    rw [hmob, pderivFrac_div, pderivFrac_add, pderivFrac_add, pderivFrac_mul, pderivFrac_mul,
      pderivFrac_C, pderivFrac_C, pderivFrac_C, pderivFrac_C, hpd_lo]
    simp
  rw [pderivFrac_aeval_div u vhi a b hhi_b, div_eq_zero_iff] at hpd_hi
  exact hpd_hi.resolve_right (pow_ne_zero 2 hhi_b)

/-! ## §4. The Four 4-Cube Slope Identities on `Face12RankLE2` -/

/-- Slope ratios `p_s, q_s, r_s` of a 4-variable pencil `(a, b)` evaluated at a 4-tuple `v`. -/
def slopeP (a b : MvPolynomial (Fin 4) K) (v : Fin 4 → RatF (Fin 11) K) : RatF (Fin 11) K :=
  aeval v (wronsk4 0 a b) / aeval v (wronsk4 3 a b)

def slopeQ (a b : MvPolynomial (Fin 4) K) (v : Fin 4 → RatF (Fin 11) K) : RatF (Fin 11) K :=
  aeval v (wronsk4 1 a b) / aeval v (wronsk4 3 a b)

def slopeR (a b : MvPolynomial (Fin 4) K) (v : Fin 4 → RatF (Fin 11) K) : RatF (Fin 11) K :=
  aeval v (wronsk4 2 a b) / aeval v (wronsk4 3 a b)

/-- **The 4-cube slope identities `(I1), (I2), (I3), (I4)` on `Face12RankLE2`**:
let `L1 = hi 1 = (4,7,9,12)`, `L2 = hi 2 = (4,7,10,13)`, `L3 = hi 3 = (4,9,10,14)`,
`U1 = hi 4 = (7,12,13,15)`, `U2 = hi 5 = (9,12,14,15)`, `U3 = hi 6 = (10,13,14,15)`.
Then:
* `(I1)` `q(U2) * q(L1) = q(U3) * q(L2)`,
* `(I2)` `q(U1) * r(L1) = r(U3) * q(L3)`,
* `(I3)` `r(U1) * r(L2) = r(U2) * r(L3)`,
* `(I4)` `(q(U1) - q(U2)) * p(L1) + r(U1) * p(L2) - r(U2) * p(L3) = 0`! -/
theorem face12_slope_identities [Infinite K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpd3 : pderivFrac 3 (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename face12LoMap a * (C p * rename face12HiMap b - C r * rename face12HiMap a) -
             rename face12LoMap b * (C s * rename face12HiMap a - C q * rename face12HiMap b))) :
    let hi := fun c : Fin 8 ↦ fun j : Fin 4 ↦ cubeRestrict P c (face12HiMap j)
    slopeQ a b (hi 5) * slopeQ a b (hi 1) = slopeQ a b (hi 6) * slopeQ a b (hi 2) ∧
    slopeQ a b (hi 4) * slopeR a b (hi 1) = slopeR a b (hi 6) * slopeQ a b (hi 3) ∧
    slopeR a b (hi 4) * slopeR a b (hi 2) = slopeR a b (hi 5) * slopeR a b (hi 3) ∧
    (slopeQ a b (hi 4) - slopeQ a b (hi 5)) * slopeP a b (hi 1) +
      slopeR a b (hi 4) * slopeP a b (hi 2) - slopeR a b (hi 5) * slopeP a b (hi 3) = 0 := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  intro hi
  have hprops : ∀ c : Fin 8, aeval (hi c) (wronsk4 3 a b) ≠ 0 := fun c ↦
    (face_coupled_cube_props hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide) (by decide)
      ha hb ha0 hb0 hpd3 hdet hκ0 hP c).2.2.1
  have hhi_zero : ∀ (c : Fin 8) (u : Fin 11),
      (∀ j : Fin 4, pderivFrac u (cubeRestrict P c (face12LoMap j)) = 0) →
      slopeP a b (hi c) * pderivFrac u (hi c 0) +
      slopeQ a b (hi c) * pderivFrac u (hi c 1) +
      slopeR a b (hi c) * pderivFrac u (hi c 2) +
      pderivFrac u (hi c 3) = 0 := by
    intro c u hkill
    have hsum := face_coupled_hi_deriv_zero hirr hMA hvars hGA (by decide) (by decide)
      (by decide) (by decide) (by decide) ha hb ha0 hb0 hpd3 hdet hκ0 hP c u hkill
    rw [Fin.sum_univ_four] at hsum
    have hW := hprops c
    dsimp only [slopeP, slopeQ, slopeR, hi] at hW ⊢
    refine mul_right_cancel₀ hW ?_
    rw [zero_mul, add_mul, add_mul, add_mul, mul_right_comm, div_mul_cancel₀ _ hW,
      mul_right_comm, div_mul_cancel₀ _ hW, mul_right_comm, div_mul_cancel₀ _ hW]
    linear_combination hsum
  -- Helper: `pderivFrac u (solCoord P v) = 0` for `v < 11` with `v ≠ u`, and `= 1` for `v = u`!
  have hpd_init : ∀ (u w : Fin 11),
      pderivFrac u (solCoord P ⟨w.val, by omega⟩) = if w = u then 1 else 0 := fun u w ↦ by
    rw [solCoord_init, pderivFrac_toRat, pderiv_X, Pi.single_apply]
    split_ifs <;> simp [toRat_one, toRat_zero]
  -- Helper: `pderivFrac u (solCoord P 11) = 0` for `u ∈ {4, 7, 9, 10}`!
  have hpd_y11 : ∀ u : Fin 11, u ∈ ({4, 7, 9, 10} : Finset (Fin 11)) →
      pderivFrac u (solCoord P 11) = 0 := fun u hu ↦ by
    change pderivFrac u (solCoord P ⟨11 + (0 : Fin 4).val, by omega⟩) = 0
    refine pderivFrac_solCoord_lower_eq_zero hreg u 0 fun s hs ↦ ?_
    revert u hu s hs; decide
  have hlo_free : ∀ (c : Fin 8), c ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) →
      ∀ u : Fin 11, u ∈ ({4, 7, 9, 10} : Finset (Fin 11)) →
      ∀ j : Fin 4, pderivFrac u (cubeRestrict P c (face12LoMap j)) = 0 := by
    intro c hc u hu j
    dsimp only [cubeRestrict]
    by_cases hlt : (cubeVertex c (face12LoMap j)).val < 11
    · let w : Fin 11 := ⟨(cubeVertex c (face12LoMap j)).val, hlt⟩
      have heq : cubeVertex c (face12LoMap j) = ⟨w.val, by omega⟩ := by ext; rfl
      have hne : w ≠ u := by
        have hgen : ∀ (c' : Fin 8), c' ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) →
            ∀ (u' : Fin 11), u' ∈ ({4, 7, 9, 10} : Finset (Fin 11)) →
            ∀ (j' : Fin 4), (cubeVertex c' (face12LoMap j')).val ≠ u'.val := by decide
        intro h; exact hgen c hc u hu j (congrArg Fin.val h)
      rw [heq, hpd_init u w, if_neg hne]
    · have heq11 : cubeVertex c (face12LoMap j) = 11 := by
        have hgen : ∀ (c' : Fin 8), c' ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) →
            ∀ (j' : Fin 4), ¬ ((cubeVertex c' (face12LoMap j')).val < 11) →
            cubeVertex c' (face12LoMap j') = 11 := by decide
        exact hgen c hc j hlt
      rw [heq11]
      exact hpd_y11 u hu
  -- Compute `∂_u y12`, `∂_u y13`, `∂_u y14` for `u ∈ {4, 7, 9, 10}` from cubes 1, 2, 3!
  have hy12_4 : pderivFrac 4 (solCoord P 12) = -slopeP a b (hi 1) := by
    have h := hhi_zero 1 4 (hlo_free 1 (by decide) 4 (by decide))
    change slopeP a b (hi 1) * pderivFrac 4 (hi 1 0) + slopeQ a b (hi 1) * pderivFrac 4 (hi 1 1) +
      slopeR a b (hi 1) * pderivFrac 4 (hi 1 2) + pderivFrac 4 (solCoord P 12) = 0 at h
    have h0 : pderivFrac 4 (hi 1 0) = 1 := hpd_init 4 4 |>.trans (if_pos rfl)
    have h1 : pderivFrac 4 (hi 1 1) = 0 := hpd_init 4 7 |>.trans (if_neg (by decide))
    have h2 : pderivFrac 4 (hi 1 2) = 0 := hpd_init 4 9 |>.trans (if_neg (by decide))
    rw [h0, h1, h2] at h; linear_combination h
  have hy12_7 : pderivFrac 7 (solCoord P 12) = -slopeQ a b (hi 1) := by
    have h := hhi_zero 1 7 (hlo_free 1 (by decide) 7 (by decide))
    change slopeP a b (hi 1) * pderivFrac 7 (hi 1 0) + slopeQ a b (hi 1) * pderivFrac 7 (hi 1 1) +
      slopeR a b (hi 1) * pderivFrac 7 (hi 1 2) + pderivFrac 7 (solCoord P 12) = 0 at h
    have h0 : pderivFrac 7 (hi 1 0) = 0 := hpd_init 7 4 |>.trans (if_neg (by decide))
    have h1 : pderivFrac 7 (hi 1 1) = 1 := hpd_init 7 7 |>.trans (if_pos rfl)
    have h2 : pderivFrac 7 (hi 1 2) = 0 := hpd_init 7 9 |>.trans (if_neg (by decide))
    rw [h0, h1, h2] at h; linear_combination h
  have hy12_9 : pderivFrac 9 (solCoord P 12) = -slopeR a b (hi 1) := by
    have h := hhi_zero 1 9 (hlo_free 1 (by decide) 9 (by decide))
    change slopeP a b (hi 1) * pderivFrac 9 (hi 1 0) + slopeQ a b (hi 1) * pderivFrac 9 (hi 1 1) +
      slopeR a b (hi 1) * pderivFrac 9 (hi 1 2) + pderivFrac 9 (solCoord P 12) = 0 at h
    have h0 : pderivFrac 9 (hi 1 0) = 0 := hpd_init 9 4 |>.trans (if_neg (by decide))
    have h1 : pderivFrac 9 (hi 1 1) = 0 := hpd_init 9 7 |>.trans (if_neg (by decide))
    have h2 : pderivFrac 9 (hi 1 2) = 1 := hpd_init 9 9 |>.trans (if_pos rfl)
    rw [h0, h1, h2] at h; linear_combination h
  have hy12_10 : pderivFrac 10 (solCoord P 12) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 10 1 (by intro s hs; revert s hs; decide)
  have hy13_4 : pderivFrac 4 (solCoord P 13) = -slopeP a b (hi 2) := by
    have h := hhi_zero 2 4 (hlo_free 2 (by decide) 4 (by decide))
    change slopeP a b (hi 2) * pderivFrac 4 (hi 2 0) + slopeQ a b (hi 2) * pderivFrac 4 (hi 2 1) +
      slopeR a b (hi 2) * pderivFrac 4 (hi 2 2) + pderivFrac 4 (solCoord P 13) = 0 at h
    have h0 : pderivFrac 4 (hi 2 0) = 1 := hpd_init 4 4 |>.trans (if_pos rfl)
    have h1 : pderivFrac 4 (hi 2 1) = 0 := hpd_init 4 7 |>.trans (if_neg (by decide))
    have h2 : pderivFrac 4 (hi 2 2) = 0 := hpd_init 4 10 |>.trans (if_neg (by decide))
    rw [h0, h1, h2] at h; linear_combination h
  have hy13_7 : pderivFrac 7 (solCoord P 13) = -slopeQ a b (hi 2) := by
    have h := hhi_zero 2 7 (hlo_free 2 (by decide) 7 (by decide))
    change slopeP a b (hi 2) * pderivFrac 7 (hi 2 0) + slopeQ a b (hi 2) * pderivFrac 7 (hi 2 1) +
      slopeR a b (hi 2) * pderivFrac 7 (hi 2 2) + pderivFrac 7 (solCoord P 13) = 0 at h
    have h0 : pderivFrac 7 (hi 2 0) = 0 := hpd_init 7 4 |>.trans (if_neg (by decide))
    have h1 : pderivFrac 7 (hi 2 1) = 1 := hpd_init 7 7 |>.trans (if_pos rfl)
    have h2 : pderivFrac 7 (hi 2 2) = 0 := hpd_init 7 10 |>.trans (if_neg (by decide))
    rw [h0, h1, h2] at h; linear_combination h
  have hy13_9 : pderivFrac 9 (solCoord P 13) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 9 2 (by intro s hs; revert s hs; decide)
  have hy13_10 : pderivFrac 10 (solCoord P 13) = -slopeR a b (hi 2) := by
    have h := hhi_zero 2 10 (hlo_free 2 (by decide) 10 (by decide))
    change slopeP a b (hi 2) * pderivFrac 10 (hi 2 0) + slopeQ a b (hi 2) * pderivFrac 10 (hi 2 1) +
      slopeR a b (hi 2) * pderivFrac 10 (hi 2 2) + pderivFrac 10 (solCoord P 13) = 0 at h
    have h0 : pderivFrac 10 (hi 2 0) = 0 := hpd_init 10 4 |>.trans (if_neg (by decide))
    have h1 : pderivFrac 10 (hi 2 1) = 0 := hpd_init 10 7 |>.trans (if_neg (by decide))
    have h2 : pderivFrac 10 (hi 2 2) = 1 := hpd_init 10 10 |>.trans (if_pos rfl)
    rw [h0, h1, h2] at h; linear_combination h
  have hy14_4 : pderivFrac 4 (solCoord P 14) = -slopeP a b (hi 3) := by
    have h := hhi_zero 3 4 (hlo_free 3 (by decide) 4 (by decide))
    change slopeP a b (hi 3) * pderivFrac 4 (hi 3 0) + slopeQ a b (hi 3) * pderivFrac 4 (hi 3 1) +
      slopeR a b (hi 3) * pderivFrac 4 (hi 3 2) + pderivFrac 4 (solCoord P 14) = 0 at h
    have h0 : pderivFrac 4 (hi 3 0) = 1 := hpd_init 4 4 |>.trans (if_pos rfl)
    have h1 : pderivFrac 4 (hi 3 1) = 0 := hpd_init 4 9 |>.trans (if_neg (by decide))
    have h2 : pderivFrac 4 (hi 3 2) = 0 := hpd_init 4 10 |>.trans (if_neg (by decide))
    rw [h0, h1, h2] at h; linear_combination h
  have hy14_7 : pderivFrac 7 (solCoord P 14) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 7 3 (by intro s hs; revert s hs; decide)
  have hy14_9 : pderivFrac 9 (solCoord P 14) = -slopeQ a b (hi 3) := by
    have h := hhi_zero 3 9 (hlo_free 3 (by decide) 9 (by decide))
    change slopeP a b (hi 3) * pderivFrac 9 (hi 3 0) + slopeQ a b (hi 3) * pderivFrac 9 (hi 3 1) +
      slopeR a b (hi 3) * pderivFrac 9 (hi 3 2) + pderivFrac 9 (solCoord P 14) = 0 at h
    have h0 : pderivFrac 9 (hi 3 0) = 0 := hpd_init 9 4 |>.trans (if_neg (by decide))
    have h1 : pderivFrac 9 (hi 3 1) = 1 := hpd_init 9 9 |>.trans (if_pos rfl)
    have h2 : pderivFrac 9 (hi 3 2) = 0 := hpd_init 9 10 |>.trans (if_neg (by decide))
    rw [h0, h1, h2] at h; linear_combination h
  have hy14_10 : pderivFrac 10 (solCoord P 14) = -slopeR a b (hi 3) := by
    have h := hhi_zero 3 10 (hlo_free 3 (by decide) 10 (by decide))
    change slopeP a b (hi 3) * pderivFrac 10 (hi 3 0) + slopeQ a b (hi 3) * pderivFrac 10 (hi 3 1) +
      slopeR a b (hi 3) * pderivFrac 10 (hi 3 2) + pderivFrac 10 (solCoord P 14) = 0 at h
    have h0 : pderivFrac 10 (hi 3 0) = 0 := hpd_init 10 4 |>.trans (if_neg (by decide))
    have h1 : pderivFrac 10 (hi 3 1) = 0 := hpd_init 10 9 |>.trans (if_neg (by decide))
    have h2 : pderivFrac 10 (hi 3 2) = 1 := hpd_init 10 10 |>.trans (if_pos rfl)
    rw [h0, h1, h2] at h; linear_combination h
  -- Now equate `∂_u y15` across cubes `4, 5, 6` for `u = 7, 9, 10, 4`!
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (I1): `u = 7` on cube 5 vs cube 6!
    have h5 := hhi_zero 5 7 (hlo_free 5 (by decide) 7 (by decide))
    have h6 := hhi_zero 6 7 (hlo_free 6 (by decide) 7 (by decide))
    have h50 : pderivFrac 7 (hi 5 0) = 0 := hpd_init 7 9 |>.trans (if_neg (by decide))
    have h60 : pderivFrac 7 (hi 6 0) = 0 := hpd_init 7 10 |>.trans (if_neg (by decide))
    change slopeP a b (hi 5) * pderivFrac 7 (hi 5 0) + slopeQ a b (hi 5) * pderivFrac 7 (solCoord P 12) +
      slopeR a b (hi 5) * pderivFrac 7 (solCoord P 14) + pderivFrac 7 (solCoord P 15) = 0 at h5
    change slopeP a b (hi 6) * pderivFrac 7 (hi 6 0) + slopeQ a b (hi 6) * pderivFrac 7 (solCoord P 13) +
      slopeR a b (hi 6) * pderivFrac 7 (solCoord P 14) + pderivFrac 7 (solCoord P 15) = 0 at h6
    rw [h50, hy12_7, hy14_7] at h5
    rw [h60, hy13_7, hy14_7] at h6
    linear_combination h6 - h5
  · -- (I2): `u = 9` on cube 4 vs cube 6!
    have h4 := hhi_zero 4 9 (hlo_free 4 (by decide) 9 (by decide))
    have h6 := hhi_zero 6 9 (hlo_free 6 (by decide) 9 (by decide))
    have h40 : pderivFrac 9 (hi 4 0) = 0 := hpd_init 9 7 |>.trans (if_neg (by decide))
    have h60 : pderivFrac 9 (hi 6 0) = 0 := hpd_init 9 10 |>.trans (if_neg (by decide))
    change slopeP a b (hi 4) * pderivFrac 9 (hi 4 0) + slopeQ a b (hi 4) * pderivFrac 9 (solCoord P 12) +
      slopeR a b (hi 4) * pderivFrac 9 (solCoord P 13) + pderivFrac 9 (solCoord P 15) = 0 at h4
    change slopeP a b (hi 6) * pderivFrac 9 (hi 6 0) + slopeQ a b (hi 6) * pderivFrac 9 (solCoord P 13) +
      slopeR a b (hi 6) * pderivFrac 9 (solCoord P 14) + pderivFrac 9 (solCoord P 15) = 0 at h6
    rw [h40, hy12_9, hy13_9] at h4
    rw [h60, hy13_9, hy14_9] at h6
    linear_combination h6 - h4
  · -- (I3): `u = 10` on cube 4 vs cube 5!
    have h4 := hhi_zero 4 10 (hlo_free 4 (by decide) 10 (by decide))
    have h5 := hhi_zero 5 10 (hlo_free 5 (by decide) 10 (by decide))
    have h40 : pderivFrac 10 (hi 4 0) = 0 := hpd_init 10 7 |>.trans (if_neg (by decide))
    have h50 : pderivFrac 10 (hi 5 0) = 0 := hpd_init 10 9 |>.trans (if_neg (by decide))
    change slopeP a b (hi 4) * pderivFrac 10 (hi 4 0) + slopeQ a b (hi 4) * pderivFrac 10 (solCoord P 12) +
      slopeR a b (hi 4) * pderivFrac 10 (solCoord P 13) + pderivFrac 10 (solCoord P 15) = 0 at h4
    change slopeP a b (hi 5) * pderivFrac 10 (hi 5 0) + slopeQ a b (hi 5) * pderivFrac 10 (solCoord P 12) +
      slopeR a b (hi 5) * pderivFrac 10 (solCoord P 14) + pderivFrac 10 (solCoord P 15) = 0 at h5
    rw [h40, hy12_10, hy13_10] at h4
    rw [h50, hy12_10, hy14_10] at h5
    linear_combination h5 - h4
  · -- (I4): `u = 4` on cube 4 vs cube 5!
    have h4 := hhi_zero 4 4 (hlo_free 4 (by decide) 4 (by decide))
    have h5 := hhi_zero 5 4 (hlo_free 5 (by decide) 4 (by decide))
    have h40 : pderivFrac 4 (hi 4 0) = 0 := hpd_init 4 7 |>.trans (if_neg (by decide))
    have h50 : pderivFrac 4 (hi 5 0) = 0 := hpd_init 4 9 |>.trans (if_neg (by decide))
    change slopeP a b (hi 4) * pderivFrac 4 (hi 4 0) + slopeQ a b (hi 4) * pderivFrac 4 (solCoord P 12) +
      slopeR a b (hi 4) * pderivFrac 4 (solCoord P 13) + pderivFrac 4 (solCoord P 15) = 0 at h4
    change slopeP a b (hi 5) * pderivFrac 4 (hi 5 0) + slopeQ a b (hi 5) * pderivFrac 4 (solCoord P 12) +
      slopeR a b (hi 5) * pderivFrac 4 (solCoord P 14) + pderivFrac 4 (solCoord P 15) = 0 at h5
    rw [h40, hy12_4, hy13_4] at h4
    rw [h50, hy12_4, hy14_4] at h5
    linear_combination h5 - h4

/-! ## §5. The Four 4-Cube Slope Identities on `Face13RankLE2` -/

/-- **The 4-cube slope identities on `Face13RankLE2`**:
let `L0 = hi 0 = (2,5,8,11)`, `L1 = hi 1 = (2,5,9,12)`, `L2 = hi 2 = (3,6,10,13)`, `L3 = hi 3 = (3,8,10,14)`,
`U0 = hi 4 = (6,11,13,15)`, `U1 = hi 5 = hi 6 = (8,11,14,15)`, `U3 = hi 7 = (9,12,14,15)`.
Then:
* `(I1')` `q(U1) * q(L0) = q(U3) * q(L1)`,
* `(I2')` `q(U0) * r(L0) = r(U3) * q(L3)`,
* `(I3')` `r(U0) * r(L2) = r(U1) * r(L3)`,
* `(I4')` `r(U0) * p(L2) = r(U1) * p(L3)`! -/
theorem face13_slope_identities [Infinite K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpd3 : pderivFrac 3 (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename face13LoMap a * (C p * rename face13HiMap b - C r * rename face13HiMap a) -
             rename face13LoMap b * (C s * rename face13HiMap a - C q * rename face13HiMap b))) :
    let hi := fun c : Fin 8 ↦ fun j : Fin 4 ↦ cubeRestrict P c (face13HiMap j)
    slopeQ a b (hi 5) * slopeQ a b (hi 0) = slopeQ a b (hi 7) * slopeQ a b (hi 1) ∧
    slopeQ a b (hi 4) * slopeR a b (hi 0) = slopeR a b (hi 7) * slopeQ a b (hi 3) ∧
    slopeR a b (hi 4) * slopeR a b (hi 2) = slopeR a b (hi 5) * slopeR a b (hi 3) ∧
    (slopeQ a b (hi 4) - slopeQ a b (hi 5)) * pderivFrac 3 (solCoord P 11) =
      slopeR a b (hi 4) * slopeP a b (hi 2) - slopeR a b (hi 5) * slopeP a b (hi 3) ∧
    slopeP a b (hi 4) + (slopeQ a b (hi 4) - slopeQ a b (hi 5)) * pderivFrac 6 (solCoord P 11) =
      slopeR a b (hi 4) * slopeQ a b (hi 2) := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  intro hi
  have hprops : ∀ c : Fin 8, aeval (hi c) (wronsk4 3 a b) ≠ 0 := fun c ↦
    (face_coupled_cube_props hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide) (by decide)
      ha hb ha0 hb0 hpd3 hdet hκ0 hP c).2.2.1
  have hhi_zero : ∀ (c : Fin 8) (u : Fin 11),
      (∀ j : Fin 4, pderivFrac u (cubeRestrict P c (face13LoMap j)) = 0) →
      slopeP a b (hi c) * pderivFrac u (hi c 0) +
      slopeQ a b (hi c) * pderivFrac u (hi c 1) +
      slopeR a b (hi c) * pderivFrac u (hi c 2) +
      pderivFrac u (hi c 3) = 0 := by
    intro c u hkill
    have hsum := face_coupled_hi_deriv_zero hirr hMA hvars hGA (by decide) (by decide)
      (by decide) (by decide) (by decide) ha hb ha0 hb0 hpd3 hdet hκ0 hP c u hkill
    rw [Fin.sum_univ_four] at hsum
    have hW := hprops c
    dsimp only [slopeP, slopeQ, slopeR, hi] at hW ⊢
    refine mul_right_cancel₀ hW ?_
    rw [zero_mul, add_mul, add_mul, add_mul, mul_right_comm, div_mul_cancel₀ _ hW,
      mul_right_comm, div_mul_cancel₀ _ hW, mul_right_comm, div_mul_cancel₀ _ hW]
    linear_combination hsum
  have hpd_init : ∀ (u w : Fin 11),
      pderivFrac u (solCoord P ⟨w.val, by omega⟩) = if w = u then 1 else 0 := fun u w ↦ by
    rw [solCoord_init, pderivFrac_toRat, pderiv_X, Pi.single_apply]
    split_ifs <;> simp [toRat_one, toRat_zero]
  have hpd_lo_raw : ∀ (c : Fin 8) (u : Fin 11),
      (∀ j : Fin 4,
        let v := cubeVertex c (face13LoMap j)
        (v.val < 11 → v.val ≠ u.val) ∧
        (∀ ℓ : Fin 4, v.val = 11 + ℓ.val → ∀ s : Fin 8, s ≠ 7 → faceMap ℓ s ≠ u)) →
      ∀ j : Fin 4, pderivFrac u (cubeRestrict P c (face13LoMap j)) = 0 := by
    intro c u hcond j
    dsimp only [cubeRestrict]
    have hc := hcond j
    by_cases hlt : (cubeVertex c (face13LoMap j)).val < 11
    · let w : Fin 11 := ⟨(cubeVertex c (face13LoMap j)).val, hlt⟩
      have heq : cubeVertex c (face13LoMap j) = ⟨w.val, by omega⟩ := by ext; rfl
      rw [heq, hpd_init u w, if_neg (fun h ↦ hc.1 hlt (congrArg Fin.val h))]
    · have hge : (cubeVertex c (face13LoMap j)).val < 15 := by
        fin_cases c <;> fin_cases j <;> decide
      let ℓ : Fin 4 := ⟨(cubeVertex c (face13LoMap j)).val - 11, by omega⟩
      have heq : cubeVertex c (face13LoMap j) = ⟨11 + ℓ.val, by omega⟩ := by ext; simp [ℓ]; omega
      rw [heq]
      exact pderivFrac_solCoord_lower_eq_zero hreg u ℓ (hc.2 ℓ (by simp [ℓ]; omega))
  -- Lower derivatives for `u = 5, 8, 10, 3, 6`:
  have hy11_5 : pderivFrac 5 (solCoord P 11) = -slopeQ a b (hi 0) := by
    have h := hhi_zero 0 5 (hpd_lo_raw 0 5 (by decide))
    change slopeP a b (hi 0) * pderivFrac 5 (hi 0 0) + slopeQ a b (hi 0) * pderivFrac 5 (hi 0 1) +
      slopeR a b (hi 0) * pderivFrac 5 (hi 0 2) + pderivFrac 5 (solCoord P 11) = 0 at h
    rw [show pderivFrac 5 (hi 0 0) = 0 from (hpd_init 5 2).trans (if_neg (by decide)),
      show pderivFrac 5 (hi 0 1) = 1 from (hpd_init 5 5).trans (if_pos rfl),
      show pderivFrac 5 (hi 0 2) = 0 from (hpd_init 5 8).trans (if_neg (by decide))] at h
    linear_combination h
  have hy11_8 : pderivFrac 8 (solCoord P 11) = -slopeR a b (hi 0) := by
    have h := hhi_zero 0 8 (hpd_lo_raw 0 8 (by decide))
    change slopeP a b (hi 0) * pderivFrac 8 (hi 0 0) + slopeQ a b (hi 0) * pderivFrac 8 (hi 0 1) +
      slopeR a b (hi 0) * pderivFrac 8 (hi 0 2) + pderivFrac 8 (solCoord P 11) = 0 at h
    rw [show pderivFrac 8 (hi 0 0) = 0 from (hpd_init 8 2).trans (if_neg (by decide)),
      show pderivFrac 8 (hi 0 1) = 0 from (hpd_init 8 5).trans (if_neg (by decide)),
      show pderivFrac 8 (hi 0 2) = 1 from (hpd_init 8 8).trans (if_pos rfl)] at h
    linear_combination h
  have hy11_10 : pderivFrac 10 (solCoord P 11) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 10 0 (by intro s hs; revert s hs; decide)
  have hy12_5 : pderivFrac 5 (solCoord P 12) = -slopeQ a b (hi 1) := by
    have h := hhi_zero 1 5 (hpd_lo_raw 1 5 (by decide))
    change slopeP a b (hi 1) * pderivFrac 5 (hi 1 0) + slopeQ a b (hi 1) * pderivFrac 5 (hi 1 1) +
      slopeR a b (hi 1) * pderivFrac 5 (hi 1 2) + pderivFrac 5 (solCoord P 12) = 0 at h
    rw [show pderivFrac 5 (hi 1 0) = 0 from (hpd_init 5 2).trans (if_neg (by decide)),
      show pderivFrac 5 (hi 1 1) = 1 from (hpd_init 5 5).trans (if_pos rfl),
      show pderivFrac 5 (hi 1 2) = 0 from (hpd_init 5 9).trans (if_neg (by decide))] at h
    linear_combination h
  have hy12_8 : pderivFrac 8 (solCoord P 12) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 8 1 (by intro s hs; revert s hs; decide)
  have hy13_5 : pderivFrac 5 (solCoord P 13) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 5 2 (by intro s hs; revert s hs; decide)
  have hy13_8 : pderivFrac 8 (solCoord P 13) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 8 2 (by intro s hs; revert s hs; decide)
  have hy13_10 : pderivFrac 10 (solCoord P 13) = -slopeR a b (hi 2) := by
    have h := hhi_zero 2 10 (hpd_lo_raw 2 10 (by decide))
    change slopeP a b (hi 2) * pderivFrac 10 (hi 2 0) + slopeQ a b (hi 2) * pderivFrac 10 (hi 2 1) +
      slopeR a b (hi 2) * pderivFrac 10 (hi 2 2) + pderivFrac 10 (solCoord P 13) = 0 at h
    rw [show pderivFrac 10 (hi 2 0) = 0 from (hpd_init 10 3).trans (if_neg (by decide)),
      show pderivFrac 10 (hi 2 1) = 0 from (hpd_init 10 6).trans (if_neg (by decide)),
      show pderivFrac 10 (hi 2 2) = 1 from (hpd_init 10 10).trans (if_pos rfl)] at h
    linear_combination h
  have hy13_3 : pderivFrac 3 (solCoord P 13) = -slopeP a b (hi 2) := by
    have h := hhi_zero 2 3 (hpd_lo_raw 2 3 (by decide))
    change slopeP a b (hi 2) * pderivFrac 3 (hi 2 0) + slopeQ a b (hi 2) * pderivFrac 3 (hi 2 1) +
      slopeR a b (hi 2) * pderivFrac 3 (hi 2 2) + pderivFrac 3 (solCoord P 13) = 0 at h
    rw [show pderivFrac 3 (hi 2 0) = 1 from (hpd_init 3 3).trans (if_pos rfl),
      show pderivFrac 3 (hi 2 1) = 0 from (hpd_init 3 6).trans (if_neg (by decide)),
      show pderivFrac 3 (hi 2 2) = 0 from (hpd_init 3 10).trans (if_neg (by decide))] at h
    linear_combination h
  have hy14_5 : pderivFrac 5 (solCoord P 14) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 5 3 (by intro s hs; revert s hs; decide)
  have hy14_8 : pderivFrac 8 (solCoord P 14) = -slopeQ a b (hi 3) := by
    have h := hhi_zero 3 8 (hpd_lo_raw 3 8 (by decide))
    change slopeP a b (hi 3) * pderivFrac 8 (hi 3 0) + slopeQ a b (hi 3) * pderivFrac 8 (hi 3 1) +
      slopeR a b (hi 3) * pderivFrac 8 (hi 3 2) + pderivFrac 8 (solCoord P 14) = 0 at h
    rw [show pderivFrac 8 (hi 3 0) = 0 from (hpd_init 8 3).trans (if_neg (by decide)),
      show pderivFrac 8 (hi 3 1) = 1 from (hpd_init 8 8).trans (if_pos rfl),
      show pderivFrac 8 (hi 3 2) = 0 from (hpd_init 8 10).trans (if_neg (by decide))] at h
    linear_combination h
  have hy14_10 : pderivFrac 10 (solCoord P 14) = -slopeR a b (hi 3) := by
    have h := hhi_zero 3 10 (hpd_lo_raw 3 10 (by decide))
    change slopeP a b (hi 3) * pderivFrac 10 (hi 3 0) + slopeQ a b (hi 3) * pderivFrac 10 (hi 3 1) +
      slopeR a b (hi 3) * pderivFrac 10 (hi 3 2) + pderivFrac 10 (solCoord P 14) = 0 at h
    rw [show pderivFrac 10 (hi 3 0) = 0 from (hpd_init 10 3).trans (if_neg (by decide)),
      show pderivFrac 10 (hi 3 1) = 0 from (hpd_init 10 8).trans (if_neg (by decide)),
      show pderivFrac 10 (hi 3 2) = 1 from (hpd_init 10 10).trans (if_pos rfl)] at h
    linear_combination h
  have hy14_3 : pderivFrac 3 (solCoord P 14) = -slopeP a b (hi 3) := by
    have h := hhi_zero 3 3 (hpd_lo_raw 3 3 (by decide))
    change slopeP a b (hi 3) * pderivFrac 3 (hi 3 0) + slopeQ a b (hi 3) * pderivFrac 3 (hi 3 1) +
      slopeR a b (hi 3) * pderivFrac 3 (hi 3 2) + pderivFrac 3 (solCoord P 14) = 0 at h
    rw [show pderivFrac 3 (hi 3 0) = 1 from (hpd_init 3 3).trans (if_pos rfl),
      show pderivFrac 3 (hi 3 1) = 0 from (hpd_init 3 8).trans (if_neg (by decide)),
      show pderivFrac 3 (hi 3 2) = 0 from (hpd_init 3 10).trans (if_neg (by decide))] at h
    linear_combination h
  have hy13_6 : pderivFrac 6 (solCoord P 13) = -slopeQ a b (hi 2) := by
    have h := hhi_zero 2 6 (hpd_lo_raw 2 6 (by decide))
    change slopeP a b (hi 2) * pderivFrac 6 (hi 2 0) + slopeQ a b (hi 2) * pderivFrac 6 (hi 2 1) +
      slopeR a b (hi 2) * pderivFrac 6 (hi 2 2) + pderivFrac 6 (solCoord P 13) = 0 at h
    rw [show pderivFrac 6 (hi 2 0) = 0 from (hpd_init 6 3).trans (if_neg (by decide)),
      show pderivFrac 6 (hi 2 1) = 1 from (hpd_init 6 6).trans (if_pos rfl),
      show pderivFrac 6 (hi 2 2) = 0 from (hpd_init 6 10).trans (if_neg (by decide))] at h
    linear_combination h
  have hy14_6 : pderivFrac 6 (solCoord P 14) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 6 3 (by intro s hs; revert s hs; decide)
  have h56 : hi 6 = hi 5 := funext fun j ↦ by fin_cases j <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (I1'): `u = 5` on cube 6 vs cube 7!
    have h6 := hhi_zero 6 5 (hpd_lo_raw 6 5 (by decide))
    have h7 := hhi_zero 7 5 (hpd_lo_raw 7 5 (by decide))
    rw [h56] at h6
    have h50 : pderivFrac 5 (hi 5 0) = 0 := (hpd_init 5 8).trans (if_neg (by decide))
    have h70 : pderivFrac 5 (hi 7 0) = 0 := (hpd_init 5 9).trans (if_neg (by decide))
    change slopeP a b (hi 5) * pderivFrac 5 (hi 5 0) + slopeQ a b (hi 5) * pderivFrac 5 (solCoord P 11) +
      slopeR a b (hi 5) * pderivFrac 5 (solCoord P 14) + pderivFrac 5 (solCoord P 15) = 0 at h6
    change slopeP a b (hi 7) * pderivFrac 5 (hi 7 0) + slopeQ a b (hi 7) * pderivFrac 5 (solCoord P 12) +
      slopeR a b (hi 7) * pderivFrac 5 (solCoord P 14) + pderivFrac 5 (solCoord P 15) = 0 at h7
    rw [h50, hy11_5, hy14_5] at h6
    rw [h70, hy12_5, hy14_5] at h7
    linear_combination h7 - h6
  · -- (I2'): `u = 8` on cube 4 vs cube 7!
    have h4 := hhi_zero 4 8 (hpd_lo_raw 4 8 (by decide))
    have h7 := hhi_zero 7 8 (hpd_lo_raw 7 8 (by decide))
    have h40 : pderivFrac 8 (hi 4 0) = 0 := (hpd_init 8 6).trans (if_neg (by decide))
    have h70 : pderivFrac 8 (hi 7 0) = 0 := (hpd_init 8 9).trans (if_neg (by decide))
    change slopeP a b (hi 4) * pderivFrac 8 (hi 4 0) + slopeQ a b (hi 4) * pderivFrac 8 (solCoord P 11) +
      slopeR a b (hi 4) * pderivFrac 8 (solCoord P 13) + pderivFrac 8 (solCoord P 15) = 0 at h4
    change slopeP a b (hi 7) * pderivFrac 8 (hi 7 0) + slopeQ a b (hi 7) * pderivFrac 8 (solCoord P 12) +
      slopeR a b (hi 7) * pderivFrac 8 (solCoord P 14) + pderivFrac 8 (solCoord P 15) = 0 at h7
    rw [h40, hy11_8, hy13_8] at h4
    rw [h70, hy12_8, hy14_8] at h7
    linear_combination h7 - h4
  · -- (I3'): `u = 10` on cube 4 vs cube 5!
    have h4 := hhi_zero 4 10 (hpd_lo_raw 4 10 (by decide))
    have h5 := hhi_zero 5 10 (hpd_lo_raw 5 10 (by decide))
    have h40 : pderivFrac 10 (hi 4 0) = 0 := (hpd_init 10 6).trans (if_neg (by decide))
    have h50 : pderivFrac 10 (hi 5 0) = 0 := (hpd_init 10 8).trans (if_neg (by decide))
    change slopeP a b (hi 4) * pderivFrac 10 (hi 4 0) + slopeQ a b (hi 4) * pderivFrac 10 (solCoord P 11) +
      slopeR a b (hi 4) * pderivFrac 10 (solCoord P 13) + pderivFrac 10 (solCoord P 15) = 0 at h4
    change slopeP a b (hi 5) * pderivFrac 10 (hi 5 0) + slopeQ a b (hi 5) * pderivFrac 10 (solCoord P 11) +
      slopeR a b (hi 5) * pderivFrac 10 (solCoord P 14) + pderivFrac 10 (solCoord P 15) = 0 at h5
    rw [h40, hy11_10, hy13_10] at h4
    rw [h50, hy11_10, hy14_10] at h5
    linear_combination h5 - h4
  · -- (I4'): `u = 3` on cube 4 vs cube 5!
    have h4 := hhi_zero 4 3 (hpd_lo_raw 4 3 (by decide))
    have h5 := hhi_zero 5 3 (hpd_lo_raw 5 3 (by decide))
    have h40 : pderivFrac 3 (hi 4 0) = 0 := (hpd_init 3 6).trans (if_neg (by decide))
    have h50 : pderivFrac 3 (hi 5 0) = 0 := (hpd_init 3 8).trans (if_neg (by decide))
    change slopeP a b (hi 4) * pderivFrac 3 (hi 4 0) + slopeQ a b (hi 4) * pderivFrac 3 (solCoord P 11) +
      slopeR a b (hi 4) * pderivFrac 3 (solCoord P 13) + pderivFrac 3 (solCoord P 15) = 0 at h4
    change slopeP a b (hi 5) * pderivFrac 3 (hi 5 0) + slopeQ a b (hi 5) * pderivFrac 3 (solCoord P 11) +
      slopeR a b (hi 5) * pderivFrac 3 (solCoord P 14) + pderivFrac 3 (solCoord P 15) = 0 at h5
    rw [h40, hy13_3] at h4
    rw [h50, hy14_3] at h5
    linear_combination h4 - h5
  · -- (I5'): `u = 6` on cube 4 vs cube 5!
    have h4 := hhi_zero 4 6 (hpd_lo_raw 4 6 (by decide))
    have h5 := hhi_zero 5 6 (hpd_lo_raw 5 6 (by decide))
    have h40 : pderivFrac 6 (hi 4 0) = 1 := (hpd_init 6 6).trans (if_pos rfl)
    have h50 : pderivFrac 6 (hi 5 0) = 0 := (hpd_init 6 8).trans (if_neg (by decide))
    change slopeP a b (hi 4) * pderivFrac 6 (hi 4 0) + slopeQ a b (hi 4) * pderivFrac 6 (solCoord P 11) +
      slopeR a b (hi 4) * pderivFrac 6 (solCoord P 13) + pderivFrac 6 (solCoord P 15) = 0 at h4
    change slopeP a b (hi 5) * pderivFrac 6 (hi 5 0) + slopeQ a b (hi 5) * pderivFrac 6 (solCoord P 11) +
      slopeR a b (hi 5) * pderivFrac 6 (solCoord P 14) + pderivFrac 6 (solCoord P 15) = 0 at h5
    rw [h40, hy13_6] at h4
    rw [h50, hy14_6] at h5
    linear_combination h4 - h5

end

end IntegrableSystems.CubeType.O2DirectPhase3
