module

public import IntegrableSystems.Classification.CubeTypeO2Thm12Statement
public import IntegrableSystems.Classification.CubeTypeO2Thm5Tower

/-!
# Theorem 12: truncation, the pair operator `D_L^{(2)}`, and pair rigidity (towards T12.3)

Notes `docs/conjectures/o2-thm12-lean.md` §3 item 1; jet tower `docs/conjectures/o2-jet-tower.md` §13.1
("Theorems 1 and 2 hold verbatim for pairs").

The pair version of `O2Thm5Tower`, on the tables `vTab Plo 0`, `vTab Pup 0`:

* **`crossPolyV2_coeff_eq_of_coeff_eq`** (truncation): pairs of tables that agree modulo `ε^{n+1}`
  have pair cross polynomials that agree modulo `ε^{n+1}`.
* **`DL2`**: the pair operator `D^{(2)}_L(Q^{lo}, Q^{up})`, the `δ`-coefficient of the pair cross
  polynomials of the tables `L^{lo}(1_S) + δ Q^{lo}(1_S)`, `L^{up}(1_S) + δ Q^{up}(1_S)`.
* **`jet_sub_eq_DL2`** (Theorem 2(1) for pairs): if two pairs agree in degrees `≤ n` (`n ≥ 1`), the
  difference of their `εⁿ` jets is `D^{(2)}_L` of the differences of their parts of degree `n + 1`.
* **`pair_eq_of_agree`** (Theorem 1(4) for pairs): two pairs with vanishing towers and roots `0`
  that agree in degrees `≤ n₀` are equal, if `D^{(2)}_L` has zero kernel (`PairKernelZero`) in each
  degree `n₀ < k ≤ 8`.

`PairKernelZero` is a hypothesis here (Theorem 9 for `k ≥ 3` off the sign classes, `k ≥ 4`
everywhere). Not claimed: any kernel computation.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12Rigidity

open Function Finset MvPolynomial
open O2Thm5Segre O2Thm5Tower O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

/-- **Truncation for pairs.** -/
theorem crossPolyV2_coeff_eq_of_coeff_eq {Vl Vu Vl' Vu' : Finset (Fin 8) → Polynomial K} {n : ℕ}
    (hl : ∀ S k, k ≤ n → (Vl S).coeff k = (Vl' S).coeff k)
    (hu : ∀ S k, k ≤ n → (Vu S).coeff k = (Vu' S).coeff k) (i j : Fin 4) (m : Fin 11 →₀ ℕ)
    {k : ℕ} (hk : k ≤ n) :
    ((crossPolyV2 Vl Vu i j).coeff m).coeff k = ((crossPolyV2 Vl' Vu' i j).coeff m).coeff k := by
  set I : Ideal (Polynomial K) := Ideal.span {Polynomial.X ^ (n + 1)}
  have hdvd : ∀ a b : Polynomial K, Ideal.Quotient.mk I a = Ideal.Quotient.mk I b ↔
      Polynomial.X ^ (n + 1) ∣ a - b := fun a b ↦ by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hV : ∀ {V V' : Finset (Fin 8) → Polynomial K},
      (∀ S k, k ≤ n → (V S).coeff k = (V' S).coeff k) →
        (Ideal.Quotient.mk I) ∘ V = (Ideal.Quotient.mk I) ∘ V' := fun {V V'} h ↦ by
    funext S
    refine (hdvd _ _).mpr (Polynomial.X_pow_dvd_iff.mpr fun d hd ↦ ?_)
    rw [Polynomial.coeff_sub, h S d (Nat.lt_succ_iff.mp hd), sub_self]
  have hmap := congrArg (fun F ↦ F.coeff m)
    ((map_crossPolyV2 Vl Vu (Ideal.Quotient.mk I) i j).trans
      ((congrArg₂ (fun W W' ↦ crossPolyV2 W W' i j) (hV hl) (hV hu)).trans
        (map_crossPolyV2 Vl' Vu' _ i j).symm))
  simp only [coeff_map] at hmap
  have := Polynomial.X_pow_dvd_iff.mp ((hdvd _ _).mp hmap) k (Nat.lt_succ_of_le hk)
  rwa [Polynomial.coeff_sub, sub_eq_zero] at this

/-- **The pair operator `D^{(2)}_L`** (`L^{lo}`, `L^{up}` the first jets of `Plo`, `Pup`). -/
def DL2 (Plo Pup Qlo Qup : MvPolynomial (Fin 8) K) (j : Fin 4) (m : Fin 11 →₀ ℕ) : K :=
  ((crossPolyV2 (dTab Plo Qlo) (dTab Pup Qup) 0 j).coeff m).coeff 1

/-- **Affine structure of the pair jets** (Theorem 2(1) for pairs). -/
theorem jet_sub_eq_DL2 [Infinite K] {Plo Pup P'lo P'up : MvPolynomial (Fin 8) K} {n : ℕ}
    (hn : 1 ≤ n)
    (hlo : ∀ k ≤ n, homogeneousComponent k Plo = homogeneousComponent k P'lo)
    (hup : ∀ k ≤ n, homogeneousComponent k Pup = homogeneousComponent k P'up) (j : Fin 4)
    (m : Fin 11 →₀ ℕ) :
    ((crossPolyV2 (vTab Plo 0) (vTab Pup 0) 0 j).coeff m).coeff n -
        ((crossPolyV2 (vTab P'lo 0) (vTab P'up 0) 0 j).coeff m).coeff n =
      DL2 P'lo P'up (homogeneousComponent (n + 1) Plo - homogeneousComponent (n + 1) P'lo)
        (homogeneousComponent (n + 1) Pup - homogeneousComponent (n + 1) P'up) j m := by
  have trunc : ∀ {P P' : MvPolynomial (Fin 8) K},
      (∀ k ≤ n, homogeneousComponent k P = homogeneousComponent k P') →
      ∀ S k, k ≤ n → (vTab P 0 S).coeff k = (vTab P' 0 S + Polynomial.X ^ n *
        Polynomial.C (MvPolynomial.eval (boolVec S)
          (homogeneousComponent (n + 1) P - homogeneousComponent (n + 1) P'))).coeff k := by
    intro P P' hagree S k hk
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', coeff_vTab_zero,
      Polynomial.coeff_C]
    rcases Nat.lt_or_ge k n with hlt | hge
    · rw [hagree (k + 1) (by omega)]
      simp [show ¬ n ≤ k by omega]
    · obtain rfl : k = n := le_antisymm hk hge
      simp [map_sub]
  rw [crossPolyV2_coeff_eq_of_coeff_eq (trunc hlo) (trunc hup) 0 j m le_rfl]
  set Ql := homogeneousComponent (n + 1) Plo - homogeneousComponent (n + 1) P'lo
  set Qu := homogeneousComponent (n + 1) Pup - homogeneousComponent (n + 1) P'up
  set W : MvPolynomial (Fin 8) K → MvPolynomial (Fin 8) K →
      Finset (Fin 8) → Polynomial (Polynomial K) :=
    fun P Q S ↦ Polynomial.C (vTab P 0 S) +
      Polynomial.X * Polynomial.C (Polynomial.C (MvPolynomial.eval (boolVec S) Q))
  set φ : Polynomial (Polynomial K) →+* Polynomial K :=
    Polynomial.eval₂RingHom (RingHom.id _) (Polynomial.X ^ n)
  set φ₀ : Polynomial (Polynomial K) →+* Polynomial K := Polynomial.evalRingHom 0
  set ψ : Polynomial (Polynomial K) →+* Polynomial K :=
    Polynomial.mapRingHom (Polynomial.evalRingHom 0)
  have hφ : ∀ P Q, φ ∘ W P Q = fun S ↦ vTab P 0 S + Polynomial.X ^ n *
      Polynomial.C (MvPolynomial.eval (boolVec S) Q) := by
    intro P Q; funext S
    simp only [comp_apply, φ, W, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add,
      Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X, RingHom.id_apply]
  have hφ₀ : ∀ P Q, φ₀ ∘ W P Q = vTab P 0 := by
    intro P Q; funext S; simp [φ₀, W]
  have hψ : ∀ P Q, ψ ∘ W P Q = dTab P Q := by
    intro P Q; funext S; simp [ψ, W, dTab]
  set p := (crossPolyV2 (W P'lo Ql) (W P'up Qu) 0 j).coeff m
  have e1 : (crossPolyV2 (fun S ↦ vTab P'lo 0 S + Polynomial.X ^ n *
      Polynomial.C (MvPolynomial.eval (boolVec S) Ql)) (fun S ↦ vTab P'up 0 S + Polynomial.X ^ n *
      Polynomial.C (MvPolynomial.eval (boolVec S) Qu)) 0 j).coeff m = φ p := by
    rw [← hφ, ← hφ, ← map_crossPolyV2, coeff_map]
  have e2 : (crossPolyV2 (vTab P'lo 0) (vTab P'up 0) 0 j).coeff m = φ₀ p := by
    rw [← hφ₀ P'lo Ql, ← hφ₀ P'up Qu, ← map_crossPolyV2, coeff_map]
  have e3 : (crossPolyV2 (dTab P'lo Ql) (dTab P'up Qu) 0 j).coeff m = ψ p := by
    rw [← hψ, ← hψ, ← map_crossPolyV2, coeff_map]
  rw [e1, e2, DL2, e3]
  have := coeff_eval₂_X_pow p hn
  simp only [φ, φ₀, ψ, Polynomial.coe_eval₂RingHom, Polynomial.coe_evalRingHom,
    Polynomial.coe_mapRingHom] at this ⊢
  rw [this]
  ring

/-- **Zero kernel of `D^{(2)}_L` in degree `k`** (pairs of multi-affine forms). -/
def PairKernelZero (Plo Pup : MvPolynomial (Fin 8) K) (k : ℕ) : Prop :=
  ∀ Qlo Qup : MvPolynomial (Fin 8) K, Qlo.IsHomogeneous k → Qup.IsHomogeneous k → PolyMA Qlo →
    PolyMA Qup → (∀ j m, DL2 Plo Pup Qlo Qup j m = 0) → Qlo = 0 ∧ Qup = 0

theorem eq_of_homogeneousComponent_eq {P P' : MvPolynomial (Fin 8) K}
    (h : ∀ k, homogeneousComponent k P = homogeneousComponent k P') : P = P' := by
  ext m
  have e : ∀ R : MvPolynomial (Fin 8) K,
      R.coeff m = (homogeneousComponent m.degree R).coeff m := fun R ↦ by
    simp [coeff_homogeneousComponent]
  rw [e P, e P', h]

/-- **Pair rigidity** (Theorem 1(4) for pairs). -/
theorem pair_eq_of_agree [Infinite K] {Plo Pup P'lo P'up : MvPolynomial (Fin 8) K}
    (hPl : PolyMA Plo) (hPu : PolyMA Pup) (hPl' : PolyMA P'lo) (hPu' : PolyMA P'up)
    (hT : PairTower Plo Pup) (hT' : PairTower P'lo P'up) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hlo : ∀ k ≤ n₀, homogeneousComponent k Plo = homogeneousComponent k P'lo)
    (hup : ∀ k ≤ n₀, homogeneousComponent k Pup = homogeneousComponent k P'up)
    (hker : ∀ k, n₀ < k → k ≤ 8 → PairKernelZero P'lo P'up k) : Plo = P'lo ∧ Pup = P'up := by
  have hall : ∀ k, homogeneousComponent k Plo = homogeneousComponent k P'lo ∧
      homogeneousComponent k Pup = homogeneousComponent k P'up := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases le_or_gt k n₀ with hk | hk
      · exact ⟨hlo k hk, hup k hk⟩
      rcases le_or_gt k 8 with hk8 | hk8
      · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
        have hjet : ∀ j m, DL2 P'lo P'up
            (homogeneousComponent (n + 1) Plo - homogeneousComponent (n + 1) P'lo)
            (homogeneousComponent (n + 1) Pup - homogeneousComponent (n + 1) P'up) j m = 0 :=
          fun j m ↦ by
            rw [← jet_sub_eq_DL2 (by omega) (fun k hk ↦ (ih k (by omega)).1)
              (fun k hk ↦ (ih k (by omega)).2) j m, hT j, hT' j]
            simp
        have := hker (n + 1) hk hk8 _ _
          ((homogeneousComponent_isHomogeneous _ _).sub (homogeneousComponent_isHomogeneous _ _))
          ((homogeneousComponent_isHomogeneous _ _).sub (homogeneousComponent_isHomogeneous _ _))
          (polyMA_sub (polyMA_homogeneousComponent hPl _) (polyMA_homogeneousComponent hPl' _))
          (polyMA_sub (polyMA_homogeneousComponent hPu _) (polyMA_homogeneousComponent hPu' _))
          hjet
        exact ⟨sub_eq_zero.mp this.1, sub_eq_zero.mp this.2⟩
      · rw [homogeneousComponent_eq_zero_of_polyMA hPl hk8,
          homogeneousComponent_eq_zero_of_polyMA hPl' hk8,
          homogeneousComponent_eq_zero_of_polyMA hPu hk8,
          homogeneousComponent_eq_zero_of_polyMA hPu' hk8]
        exact ⟨rfl, rfl⟩
  exact ⟨eq_of_homogeneousComponent_eq fun k ↦ (hall k).1,
    eq_of_homogeneousComponent_eq fun k ↦ (hall k).2⟩

end

end IntegrableSystems.CubeType.O2Thm12Rigidity
