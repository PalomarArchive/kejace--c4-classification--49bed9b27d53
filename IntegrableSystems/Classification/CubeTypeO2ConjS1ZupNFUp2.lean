module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1ZupNFUpTan
public import IntegrableSystems.Classification.CubeTypeO2ConjS1ZupNFUpCore

/-!
# S1.8: the upper 3-jet under `K′ = 0` (O2F-83f `UpNF2c`, O2F-83g `UpNF2m`)

Ticket `docs/formalization/o2-conjS-S18-tickets.md` §2 (83f, 83g); jet tower §65 ("Consequences",
"the next pair for a Möbius `ψ`"), Remark 47.1.

At `b ∈ Ψ` with `m₀ + m₁b₀ ≠ 0 ≠ m₀ + m₁b₁` and top `ψ(b₁)`, the coefficients
`T_abc = ∂_a∂_b∂_cR(P)` of the 3-jet satisfy the level relations `psiPt_third` (O2F-83e) and,
under `KpZero`, the tangency relations `kpZero_tangent` along the two curves of `Ψ` through `b`;
`core_cubic` turns them into the normal form.

* **`upper3_nf`**: `jet R b ψ(b₁) 3 = (X₇ − ψ′(b₁)X₃)·aForm (muAt b) ψ′(b₀) J + u3Form … J Kd`
  (no hypothesis on `mobDet`).
* **`upNF2m`** (O2F-83g): `UpNF2m`.
* **`upNF2c`** (O2F-83f): `UpNF2c`. For a constant exit `m₁ = 0` (coprimality of `eN`, `eD`),
  `ψ′ = 0`, and `u3Form 0 0 μ J Kd = c0Z Kd`.

The hypothesis "`jet R b ψ(b₁) 2 = 0`" of `UpNF2c`/`UpNF2m` is not used: `KpZero` enters through the
derivative of `K′` along `Ψ` (the tangency relations), which also forces the value at `b`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

theorem sqc_triple (Q : MvPolynomial (Fin 8) K) {u v w : Fin 8} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) : sqc Q {u, v, w} = eval 0 (pderiv u (pderiv v (pderiv w Q))) := by
  rw [eval_zero_eq_coeff, coeff_pderiv, coeff_pderiv, coeff_pderiv, sqc]
  have e : Multiaffine.squarefreeExponent ({u, v, w} : Finset (Fin 8)) =
      0 + Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 := by
    ext x
    rw [Multiaffine.squarefreeExponent_apply]
    by_cases hu : x = u <;> by_cases hv : x = v <;> by_cases hw : x = w <;>
      simp_all [Finsupp.single_apply, eq_comm]
  rw [e]
  simp [Finsupp.single_apply, huv, huw, hvw, Ne.symm huv, Ne.symm huw, Ne.symm hvw]

theorem sum_card_three {M : Type*} [AddCommMonoid M] (f : Finset (Fin 8) → M) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 8) ↦ S.card = 3), f S = f {0, 1, 2} + f {0, 1, 3} + f {0, 1, 4} + f {0, 1, 5} + f {0, 1, 6} + f {0, 1, 7} + f {0, 2, 3} + f {0, 2, 4} + f {0, 2, 5} + f {0, 2, 6} + f {0, 2, 7} + f {0, 3, 4} + f {0, 3, 5} + f {0, 3, 6} + f {0, 3, 7} + f {0, 4, 5} + f {0, 4, 6} + f {0, 4, 7} + f {0, 5, 6} + f {0, 5, 7} + f {0, 6, 7} + f {1, 2, 3} + f {1, 2, 4} + f {1, 2, 5} + f {1, 2, 6} + f {1, 2, 7} + f {1, 3, 4} + f {1, 3, 5} + f {1, 3, 6} + f {1, 3, 7} + f {1, 4, 5} + f {1, 4, 6} + f {1, 4, 7} + f {1, 5, 6} + f {1, 5, 7} + f {1, 6, 7} + f {2, 3, 4} + f {2, 3, 5} + f {2, 3, 6} + f {2, 3, 7} + f {2, 4, 5} + f {2, 4, 6} + f {2, 4, 7} + f {2, 5, 6} + f {2, 5, 7} + f {2, 6, 7} + f {3, 4, 5} + f {3, 4, 6} + f {3, 4, 7} + f {3, 5, 6} + f {3, 5, 7} + f {3, 6, 7} + f {4, 5, 6} + f {4, 5, 7} + f {4, 6, 7} + f {5, 6, 7} := by
  have h : (Finset.univ.filter (fun S : Finset (Fin 8) ↦ S.card = 3)) =
      ({{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 1, 6}, {0, 1, 7}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 2, 6}, {0, 2, 7}, {0, 3, 4}, {0, 3, 5}, {0, 3, 6}, {0, 3, 7}, {0, 4, 5}, {0, 4, 6}, {0, 4, 7}, {0, 5, 6}, {0, 5, 7}, {0, 6, 7}, {1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 2, 6}, {1, 2, 7}, {1, 3, 4}, {1, 3, 5}, {1, 3, 6}, {1, 3, 7}, {1, 4, 5}, {1, 4, 6}, {1, 4, 7}, {1, 5, 6}, {1, 5, 7}, {1, 6, 7}, {2, 3, 4}, {2, 3, 5}, {2, 3, 6}, {2, 3, 7}, {2, 4, 5}, {2, 4, 6}, {2, 4, 7}, {2, 5, 6}, {2, 5, 7}, {2, 6, 7}, {3, 4, 5}, {3, 4, 6}, {3, 4, 7}, {3, 5, 6}, {3, 5, 7}, {3, 6, 7}, {4, 5, 6}, {4, 5, 7}, {4, 6, 7}, {5, 6, 7}} : Finset (Finset (Fin 8))) := by
    decide +kernel
  rw [h]
  rw [Finset.sum_insert (by decide +kernel)]
  repeat rw [Finset.sum_insert (by decide +kernel)]
  rw [Finset.sum_singleton]
  abel

variable {R : MvPolynomial (Fin 8) K} {E : ExitData R} {m : Fin 4 → K}

/-- **The upper 3-jet under `K′ = 0`** (any exit `ψ`). -/
theorem upper3_nf [CharZero K] (hS : S18Setting R E m) (hK : KpZero R m) (b : Fin 3 → K)
    (h0 : m 0 + m 1 * b 0 ≠ 0) (h1 : m 0 + m 1 * b 1 ≠ 0) (hb : b 2 = psiV m (b 0)) :
    ∃ J Kd, jet R b (psiV m (b 1)) 3 =
      (X 7 - C (dpsi m (b 1)) * X 3) * aForm (E.muAt b) (dpsi m (b 0)) J +
        u3Form (dpsi m (b 0)) (dpsi m (b 1)) (E.muAt b) J Kd := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hR := hS.ma
  set P := loPt (b 0) (b 1) (b 2) (psiV m (b 1)) with hP
  set T : Fin 8 → Fin 8 → Fin 8 → K := fun a b c ↦ eval P (pderiv a (pderiv b (pderiv c R)))
    with hT
  have hA : ∀ v, Aff v R := fun v ↦ aff_of_degreeOf_le (hR v)
  have hs1 : ∀ a b c, T a b c = T b a c := fun a b c ↦ by
    simp only [hT]; rw [IntegrableSystems.CubeType.ParityPencil.pderiv_comm a b]
  have hs2 : ∀ a b c, T a b c = T a c b := fun a b c ↦ by
    simp only [hT]; rw [IntegrableSystems.CubeType.ParityPencil.pderiv_comm b c]
  have hd : ∀ a b, T a a b = 0 := fun a b ↦ by
    simp only [hT]
    rw [pderiv_eq_zero_of_notMem_vars (aff_pderiv b (hA a)).eq.2, map_zero]
  obtain ⟨hm0, hm7, hm3, hm6⟩ := muVec_rel hS b h1
  have hmu : muVec E b = ![0, muVec E b 1, muVec E b 2, -muVec E b 1 - muVec E b 2,
      muVec E b 4, muVec E b 5, -muVec E b 4 - muVec E b 5, 0] := by
    funext v; fin_cases v <;> simp [hm0, hm7, hm3, hm6]
  have hB := fun v j k ↦ psiPt_third hS b h0 h1 hb v j k
  rw [← hP, hmu] at hB
  have hC1 := fun u v ↦ kpZero_tangent hS hK b h0 h1 hb 1 0 u v
  have hC2 := fun u v ↦ kpZero_tangent hS hK b h0 h1 hb 0 1 u v
  have ht1 : tanDir m b 1 0 = ![1, 0, 0, 0, dpsi m (b 0), dpsi m (b 0), dpsi m (b 0), 0] := by
    funext w; fin_cases w <;> simp [tanDir]
  have ht2 : tanDir m b 0 1 = ![0, 1, 1, 1, 0, 0, 0, dpsi m (b 1)] := by
    funext w; fin_cases w <;> simp [tanDir]
  rw [ht1, ← hP] at hC1
  rw [ht2, ← hP] at hC2
  have key := core_cubic T hs1 hs2 hd (muVec E b 1) (muVec E b 2) (muVec E b 4) (muVec E b 5)
    (dpsi m (b 0)) (dpsi m (b 1)) hB hC1 hC2
  have hmuAt : E.muAt b = ![muVec E b 1, muVec E b 2, muVec E b 4, muVec E b 5] := by
    funext i; fin_cases i <;> rfl
  refine ⟨![![T 1 4 7, T 1 5 7], ![T 2 4 7, T 2 5 7]],
    ![![-T 1 5 6, -T 1 4 6], ![-T 2 5 6, -T 2 4 6]], ?_⟩
  rw [hmuAt, ← key]
  have hpoly : PolyMA (trAt P R) := polyMA_trAt P R
  have hterm : ∀ a b c : Fin 8, a ≠ b → a ≠ c → b ≠ c →
      C (sqc (trAt P R) {a, b, c}) * ∏ v ∈ ({a, b, c} : Finset (Fin 8)), X v =
        C (T a b c) * (X a * X b * X c) := fun a b c hab hac hbc ↦ by
    rw [sqc_triple _ hab hac hbc, trAt_eq_shiftAlg hR, pderiv_shiftAlg, pderiv_shiftAlg,
      pderiv_shiftAlg, eval_shiftAlg, Finset.prod_insert (by simp [hab, hac]),
      Finset.prod_pair hbc]
    simp only [hT, Pi.zero_apply, zero_add, mul_assoc]
  rw [jet, ← hP, homogeneousComponent_polyMA hpoly, sum_card_three]
  rw [hterm 0 1 2 (by decide) (by decide) (by decide), hterm 0 1 3 (by decide) (by decide) (by decide), hterm 0 1 4 (by decide) (by decide) (by decide), hterm 0 1 5 (by decide) (by decide) (by decide), hterm 0 1 6 (by decide) (by decide) (by decide), hterm 0 1 7 (by decide) (by decide) (by decide), hterm 0 2 3 (by decide) (by decide) (by decide), hterm 0 2 4 (by decide) (by decide) (by decide), hterm 0 2 5 (by decide) (by decide) (by decide), hterm 0 2 6 (by decide) (by decide) (by decide), hterm 0 2 7 (by decide) (by decide) (by decide), hterm 0 3 4 (by decide) (by decide) (by decide), hterm 0 3 5 (by decide) (by decide) (by decide), hterm 0 3 6 (by decide) (by decide) (by decide), hterm 0 3 7 (by decide) (by decide) (by decide), hterm 0 4 5 (by decide) (by decide) (by decide), hterm 0 4 6 (by decide) (by decide) (by decide), hterm 0 4 7 (by decide) (by decide) (by decide), hterm 0 5 6 (by decide) (by decide) (by decide), hterm 0 5 7 (by decide) (by decide) (by decide), hterm 0 6 7 (by decide) (by decide) (by decide), hterm 1 2 3 (by decide) (by decide) (by decide), hterm 1 2 4 (by decide) (by decide) (by decide), hterm 1 2 5 (by decide) (by decide) (by decide), hterm 1 2 6 (by decide) (by decide) (by decide), hterm 1 2 7 (by decide) (by decide) (by decide), hterm 1 3 4 (by decide) (by decide) (by decide), hterm 1 3 5 (by decide) (by decide) (by decide), hterm 1 3 6 (by decide) (by decide) (by decide), hterm 1 3 7 (by decide) (by decide) (by decide), hterm 1 4 5 (by decide) (by decide) (by decide), hterm 1 4 6 (by decide) (by decide) (by decide), hterm 1 4 7 (by decide) (by decide) (by decide), hterm 1 5 6 (by decide) (by decide) (by decide), hterm 1 5 7 (by decide) (by decide) (by decide), hterm 1 6 7 (by decide) (by decide) (by decide), hterm 2 3 4 (by decide) (by decide) (by decide), hterm 2 3 5 (by decide) (by decide) (by decide), hterm 2 3 6 (by decide) (by decide) (by decide), hterm 2 3 7 (by decide) (by decide) (by decide), hterm 2 4 5 (by decide) (by decide) (by decide), hterm 2 4 6 (by decide) (by decide) (by decide), hterm 2 4 7 (by decide) (by decide) (by decide), hterm 2 5 6 (by decide) (by decide) (by decide), hterm 2 5 7 (by decide) (by decide) (by decide), hterm 2 6 7 (by decide) (by decide) (by decide), hterm 3 4 5 (by decide) (by decide) (by decide), hterm 3 4 6 (by decide) (by decide) (by decide), hterm 3 4 7 (by decide) (by decide) (by decide), hterm 3 5 6 (by decide) (by decide) (by decide), hterm 3 5 7 (by decide) (by decide) (by decide), hterm 3 6 7 (by decide) (by decide) (by decide), hterm 4 5 6 (by decide) (by decide) (by decide), hterm 4 5 7 (by decide) (by decide) (by decide), hterm 4 6 7 (by decide) (by decide) (by decide), hterm 5 6 7 (by decide) (by decide) (by decide)]

/-- **O2F-83g.** -/
theorem upNF2m [CharZero K] : UpNF2m (K := K) := by
  intro R E m hS _ hK b h0 h1 hb _
  exact upper3_nf hS hK b h0 h1 hb

theorem m1_eq_zero_of_const (hS : S18Setting R E m) (hm : mobDet m = 0) : m 1 = 0 := by
  have h0 := m0_ne_zero_of_const hS hm
  obtain ⟨-, c, hc, hD, hN⟩ := hS.psi
  have hm3 : m 3 = m 1 * m 2 / m 0 := by
    unfold mobDet at hm; field_simp; linear_combination hm
  have hdvd : E.eD ∣ E.eN := ⟨C (m 2 / m 0), by
    rw [hD, hN, hm3]
    have e1 : (C (m 2) : MvPolynomial (Fin 3) K) = C (m 0) * C (m 2 / m 0) := by
      rw [← C_mul, mul_div_cancel₀ _ h0]
    have e2 : (C (m 1 * m 2 / m 0) : MvPolynomial (Fin 3) K) = C (m 1) * C (m 2 / m 0) := by
      rw [← C_mul, mul_div_assoc]
    rw [e1, e2]
    ring⟩
  have hu := E.cop hdvd (dvd_refl _)
  obtain ⟨c', -, hc'⟩ := (isUnit_iff_eq_C_of_isReduced).mp hu
  have := congrArg (pderiv (1 : Fin 3)) hc'
  rw [hD] at this
  simp at this
  rcases this with h | h
  · exact absurd h hc
  · exact h

/-- **O2F-83f.** -/
theorem upNF2c [CharZero K] : UpNF2c (K := K) := by
  intro R E m hS hmob hK b hm0 hb _
  have hm1 := m1_eq_zero_of_const hS hmob
  have h0 : m 0 + m 1 * b 0 ≠ 0 := by rw [hm1, zero_mul, add_zero]; exact hm0
  have h1 : m 0 + m 1 * b 1 ≠ 0 := by rw [hm1, zero_mul, add_zero]; exact hm0
  obtain ⟨J, Kd, hJ⟩ := upper3_nf hS hK b h0 h1 hb
  refine ⟨J, Kd, ?_⟩
  rw [hJ, dpsi_eq_zero_of_mobDet hmob, dpsi_eq_zero_of_mobDet hmob]
  simp only [u3Form, c0Z, bil, linD, map_zero, zero_mul, sub_zero, mul_zero, zero_add, neg_zero,
    add_zero, map_add]
  ring

end

end IntegrableSystems.CubeType.O2ConjS1
