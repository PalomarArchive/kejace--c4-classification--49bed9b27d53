module

public import IntegrableSystems.Classification.CubeTypeQuarticBinomialDecl

/-!
# Quartic binomials at `κ = ±1` modulo the declared relation

Blueprint chapter `Classification_CubeTypeQuarticBinomialPm`.

General complementary binomials `C_{A,λ} = x_A - λ x_{Aᶜ}`, their common pullbacks, the reversal,
the checkerboard twist and the conjugating twist identity; the orbit `Π(S)` and the twist-closed
family at `κ = ±1`.

Scope: O2-E (b2), complementary quartic binomial ansatz at `κ = ±1` only; not the full-support
quartic stratum, not O2, no BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.QuarticBinomials

open Finset MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ## Project-local Mathlib supplement — general complementary binomials -/

section Cpl

/-- **General complementary binomial** `C_{A,l} = x_A - l · x_{Aᶜ}`. Project-local (chapter
`Classification_CubeTypeQuarticBinomialPm`). -/
def cplBinomial (A : Finset (Fin 8)) (l : K) : MvPolynomial (Fin 8) K :=
  (∏ j ∈ A, X j) - C l * ∏ j ∈ Aᶜ, X j

/-- **Binomials are general binomials**: `B_{i,κ} = C_{S_i,κ}`. Project-local. -/
theorem binomialPoly_eq_cplBinomial (i : Fin 35) (κ : K) :
    binomialPoly i κ = cplBinomial (support i) κ := by
  rw [binomialPoly, cplBinomial, (support_complement i).2.2]

private theorem qbp_coeff_cpl (A : Finset (Fin 8)) (l : K) (S : Finset (Fin 8)) :
    (cplBinomial A l).coeff (Multiaffine.squarefreeExponent S) =
      (if A = S then 1 else 0) + (if Aᶜ = S then -l else 0) := by
  simp only [cplBinomial, Multiaffine.prod_X_eq_monomial, C_mul_monomial, coeff_sub,
    coeff_monomial, Multiaffine.squarefreeExponent_injective.eq_iff, mul_one]
  split_ifs <;> ring

private theorem qbp_prod_ite (S T : Finset (Fin 8)) (a b c d : K) :
    ∏ k, (if k ∈ S then (if k ∈ T then a else b) else (if k ∈ T then c else d)) =
      a ^ (S ∩ T).card * b ^ (S \ T).card * c ^ (Sᶜ ∩ T).card * d ^ (Sᶜ \ T).card := by
  rw [← prod_mul_prod_compl S]
  have h1 : ∏ k ∈ S, (if k ∈ S then (if k ∈ T then a else b) else (if k ∈ T then c else d)) =
      ∏ k ∈ S, (if k ∈ T then a else b) := prod_congr rfl fun k hk ↦ by simp [hk]
  have h2 : ∏ k ∈ Sᶜ, (if k ∈ S then (if k ∈ T then a else b) else (if k ∈ T then c else d)) =
      ∏ k ∈ Sᶜ, (if k ∈ T then c else d) :=
    prod_congr rfl fun k hk ↦ by simp [mem_compl.mp hk]
  rw [h1, h2, prod_ite, prod_ite, prod_const, prod_const, prod_const, prod_const,
    filter_mem_eq_inter, filter_mem_eq_inter, filter_notMem_eq_sdiff, filter_notMem_eq_sdiff]
  ring

/-- **Coefficients of a common pullback of a general binomial**. Project-local. -/
theorem coeff_cubePull_cplBinomial (A : Finset (Fin 8)) (l : K) (g : K × K × K × K)
    (T : Finset (Fin 8)) :
    (cubePull (cplBinomial A l) (fun _ ↦ g)).coeff (Multiaffine.squarefreeExponent T) =
      g.1 ^ (A ∩ T).card * g.2.1 ^ (A \ T).card *
          g.2.2.1 ^ (Aᶜ ∩ T).card * g.2.2.2 ^ (Aᶜ \ T).card -
        l * (g.1 ^ (Aᶜ ∩ T).card * g.2.1 ^ (Aᶜ \ T).card *
          g.2.2.1 ^ (A ∩ T).card * g.2.2.2 ^ (A \ T).card) := by
  rw [coeff_cubePull]
  simp only [qbp_coeff_cpl, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, qbp_prod_ite]
  rw [compl_compl]
  ring

/-- The pullback of a general binomial as an explicit difference of two products. -/
private theorem qbp_cubePull_eq (A : Finset (Fin 8)) (l : K) (g : K × K × K × K) :
    cubePull (cplBinomial A l) (fun _ ↦ g) =
      (∏ k ∈ A, (C g.1 * X k + C g.2.1)) *
          ∏ k ∈ Aᶜ, (C g.2.2.1 * X k + C g.2.2.2) -
        C l * ((∏ k ∈ Aᶜ, (C g.1 * X k + C g.2.1)) *
          ∏ k ∈ A, (C g.2.2.1 * X k + C g.2.2.2)) := by
  simp only [cubePull, qbp_coeff_cpl, map_add, add_mul, sum_add_distrib, apply_ite C,
    ite_mul, C_0, zero_mul, sum_ite_eq, mem_univ, ite_true, C_1, one_mul]
  rw [compl_compl, map_neg]
  ring

private theorem qbp_prod_lin (T : Finset (Fin 8)) (a : K) :
    ∏ k ∈ T, (C a * X k + C 0 : MvPolynomial (Fin 8) K) = C (a ^ T.card) * ∏ k ∈ T, X k := by
  simp [prod_mul_distrib, prod_const, map_pow]

private theorem qbp_prod_const (T : Finset (Fin 8)) (d : K) :
    ∏ k ∈ T, (C 0 * X k + C d : MvPolynomial (Fin 8) K) = C (d ^ T.card) := by
  simp [prod_const, map_pow]

/-- **Diagonal pullback of a general binomial**: for `a, d ≠ 0` the `(a, 0, 0, d)`-pullback of
`C_{A,l}` is `a^|A| d^|Aᶜ| · C_{A,l'}` with `l' = l a^|Aᶜ| d^|A| / (a^|A| d^|Aᶜ|)`.
Project-local. -/
theorem cubePull_cplBinomial_diag (A : Finset (Fin 8)) (l : K) {a d : K} (ha : a ≠ 0)
    (hd : d ≠ 0) :
    cubePull (cplBinomial A l) (fun _ ↦ (a, 0, 0, d)) =
      C (a ^ A.card * d ^ Aᶜ.card) *
        cplBinomial A (l * (a ^ Aᶜ.card * d ^ A.card) / (a ^ A.card * d ^ Aᶜ.card)) := by
  rw [qbp_cubePull_eq]
  simp only
  rw [qbp_prod_lin, qbp_prod_lin, qbp_prod_const, qbp_prod_const, cplBinomial]
  have hm : a ^ A.card * d ^ Aᶜ.card ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hd)
  have e : a ^ A.card * d ^ Aᶜ.card *
      (l * (a ^ Aᶜ.card * d ^ A.card) / (a ^ A.card * d ^ Aᶜ.card)) =
      l * (a ^ Aᶜ.card * d ^ A.card) := by field_simp
  have e' := congrArg (C (σ := Fin 8)) e
  simp only [map_mul, map_pow] at e' ⊢
  linear_combination (∏ k ∈ Aᶜ, (X k : MvPolynomial (Fin 8) K)) * e'

/-- **Anti-diagonal pullback of a general binomial**: for `l, b, c ≠ 0` the `(0, b, c, 0)`-pullback
of `C_{A,l}` is `-l b^|Aᶜ| c^|A| · C_{A,l''}` with `l'' = b^|A| c^|Aᶜ| / (l b^|Aᶜ| c^|A|)`.
(The core set is `A`, as for `cubePull_binomialPoly_antidiag`.) Project-local. -/
theorem cubePull_cplBinomial_antidiag (A : Finset (Fin 8)) {l b c : K} (hl : l ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) :
    cubePull (cplBinomial A l) (fun _ ↦ (0, b, c, 0)) =
      C (-l * b ^ Aᶜ.card * c ^ A.card) *
        cplBinomial A (b ^ A.card * c ^ Aᶜ.card / (l * b ^ Aᶜ.card * c ^ A.card)) := by
  rw [qbp_cubePull_eq]
  simp only
  have e1 : ∀ T : Finset (Fin 8),
      ∏ k ∈ T, (C 0 * X k + C b : MvPolynomial (Fin 8) K) = C (b ^ T.card) := fun T ↦
    qbp_prod_const T b
  have e2 : ∀ T : Finset (Fin 8),
      ∏ k ∈ T, (C c * X k + C 0 : MvPolynomial (Fin 8) K) = C (c ^ T.card) * ∏ k ∈ T, X k :=
    fun T ↦ qbp_prod_lin T c
  rw [e1, e1, e2, e2, cplBinomial]
  have hm : l * b ^ Aᶜ.card * c ^ A.card ≠ 0 :=
    mul_ne_zero (mul_ne_zero hl (pow_ne_zero _ hb)) (pow_ne_zero _ hc)
  have e : -l * b ^ Aᶜ.card * c ^ A.card *
      (b ^ A.card * c ^ Aᶜ.card / (l * b ^ Aᶜ.card * c ^ A.card)) =
      -(b ^ A.card * c ^ Aᶜ.card) := by field_simp
  have e' := congrArg (C (σ := Fin 8)) e
  simp only [map_mul, map_pow, map_neg] at e' ⊢
  linear_combination (∏ k ∈ Aᶜ, (X k : MvPolynomial (Fin 8) K)) * e'

private theorem qbp_image_compl (A : Finset (Fin 8)) :
    (A.image (Symmetry.gen 2))ᶜ = Aᶜ.image (Symmetry.gen 2) := by
  ext j
  obtain ⟨w, rfl⟩ := (Symmetry.gen 2).surjective j
  simp [(Symmetry.gen 2).injective.mem_finset_image]

private theorem qbp_rename_prod (T : Finset (Fin 8)) :
    rename (Symmetry.gen 2) (∏ k ∈ T, X k : MvPolynomial (Fin 8) K) =
      ∏ k ∈ T.image (Symmetry.gen 2), X k := by
  rw [map_prod, prod_image fun x _ y _ h ↦ (Symmetry.gen 2).injective h]
  simp [rename_X]

/-- **The reversal on general binomials**: `rename ρ C_{A,l} = C_{ρ(A),l}`. Project-local. -/
theorem rename_rho_cplBinomial (A : Finset (Fin 8)) (l : K) :
    rename (Symmetry.gen 2) (cplBinomial A l) = cplBinomial (A.image (Symmetry.gen 2)) l := by
  rw [cplBinomial, cplBinomial, map_sub, map_mul, rename_C, qbp_rename_prod, qbp_rename_prod,
    qbp_image_compl]

private theorem qbp_checker_sq (v : Fin 8) : (checkerboard v : K) * checkerboard v = 1 := by
  fin_cases v <;> simp [checkerboard]

private theorem qbp_prod_checker_compl (A : Finset (Fin 8)) :
    ∏ v ∈ Aᶜ, (checkerboard v : K) = ∏ v ∈ A, checkerboard v := by
  have h1 : (∏ v ∈ A, (checkerboard v : K)) * ∏ v ∈ Aᶜ, checkerboard v = 1 := by
    rw [prod_mul_prod_compl]
    simp [Fin.prod_univ_eight, checkerboard]
  have h2 : (∏ v ∈ A, (checkerboard v : K)) * ∏ v ∈ A, checkerboard v = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun v _ ↦ qbp_checker_sq v
  linear_combination (∏ v ∈ A, (checkerboard v : K)) * h1 -
    (∏ v ∈ Aᶜ, (checkerboard v : K)) * h2

private theorem qbp_evalP_cpl (A : Finset (Fin 8)) (l : K) (f : Fin 8 → K) :
    evalP (cplBinomial A l) f = ∏ k ∈ A, f k - l * ∏ k ∈ Aᶜ, f k := by
  simp [evalP, cplBinomial]

/-- **The checkerboard twist of a general binomial** multiplies it by `σ_A = ∏_{v ∈ A} ε_v`.
Project-local. -/
theorem twist_evalP_cplBinomial (A : Finset (Fin 8)) (l : K) :
    twist checkerboard (evalP (cplBinomial A l)) =
      evalP (C (∏ v ∈ A, (checkerboard v : K)) * cplBinomial A l) := by
  funext f
  rw [twist, qbp_evalP_cpl, evalP, eval_mul, eval_C, ← evalP, qbp_evalP_cpl,
    prod_mul_distrib, prod_mul_distrib, qbp_prod_checker_compl]
  ring

end Cpl

/-! ### The twist conjugates a conjugating-type pullback -/

section Conj

/-- `E_T(x) = ∏_{k ∈ T} (a x_k + b) ∏_{k ∉ T} (c x_k + d)`. -/
private def qbpE (g : K × K × K × K) (T : Finset (Fin 8)) (x : Fin 8 → K) : K :=
  ∏ k, (if k ∈ T then g.1 * x k + g.2.1 else g.2.2.1 * x k + g.2.2.2)

private theorem qbp_evalP_pull (A : Finset (Fin 8)) (l : K) (g : K × K × K × K)
    (x : Fin 8 → K) :
    evalP (cubePull (cplBinomial A l) (fun _ ↦ g)) x = qbpE g A x - l * qbpE g Aᶜ x := by
  rw [evalP, qbp_cubePull_eq]
  simp only [eval_sub, eval_mul, eval_prod, eval_add, eval_C, eval_X]
  have hE : ∀ T : Finset (Fin 8), qbpE g T x =
      (∏ k ∈ T, (g.1 * x k + g.2.1)) * ∏ k ∈ Tᶜ, (g.2.2.1 * x k + g.2.2.2) := by
    intro T
    rw [qbpE, ← prod_mul_prod_compl T]
    congr 1
    · exact prod_congr rfl fun k hk ↦ by simp [hk]
    · exact prod_congr rfl fun k hk ↦ by simp [mem_compl.mp hk]
  rw [hE, hE, compl_compl]

private theorem qbp_prod_ite_const (S : Finset (Fin 8)) (β : K) :
    ∏ k, (if k ∈ S then β else 1) = β ^ S.card := by
  rw [Fintype.prod_ite_mem, prod_const]

/-- The one-slot twist identity, multiplied out. -/
private theorem qbpE_twist {a b c d : K} (hg : a * d + b * c = 0) (hd : d ≠ 0)
    (T : Finset (Fin 8)) (x : Fin 8 → K) :
    (b / d) ^ (({1, 2, 3, 7} : Finset (Fin 8)) \ T).card *
        qbpE (a, b, c, d) T (fun k ↦ checkerboard k * x k) =
      (b / d) ^ (T ∩ {1, 2, 3, 7}).card *
        qbpE (a, b, c, d) (symmDiff T {1, 2, 3, 7}) x := by
  rw [← qbp_prod_ite_const, ← qbp_prod_ite_const, qbpE, qbpE, ← prod_mul_distrib,
    ← prod_mul_distrib]
  refine prod_congr rfl fun k _ ↦ ?_
  by_cases hO : k ∈ ({1, 2, 3, 7} : Finset (Fin 8))
  · have hε : (checkerboard k : K) = -1 := by
      fin_cases k <;> simp_all [checkerboard]
    by_cases hk : k ∈ T <;> simp [hO, hk, hε, mem_symmDiff] <;> field_simp <;>
      linear_combination (-(x k)) * hg
  · have hε : (checkerboard k : K) = 1 := by
      fin_cases k <;> simp_all [checkerboard]
    by_cases hk : k ∈ T <;> simp [hO, hk, hε, mem_symmDiff]

private theorem qbp_symmDiff_compl (S O : Finset (Fin 8)) :
    symmDiff Sᶜ O = (symmDiff S O)ᶜ := by
  ext k; simp only [mem_symmDiff, mem_compl]; tauto

private theorem qbp_sdiff_eq (A O : Finset (Fin 8)) : O \ A = Aᶜ ∩ O := by
  ext k; simp only [mem_sdiff, mem_inter, mem_compl]; tauto

private theorem qbp_sdiff_compl_eq (A O : Finset (Fin 8)) : O \ Aᶜ = A ∩ O := by
  ext k; simp only [mem_sdiff, mem_inter, mem_compl, not_not]; tauto

/-- `|A ∩ O| + |Aᶜ ∩ O| = 4` for `O = {1, 2, 3, 7}`. -/
theorem card_inter_odd_add_compl (A : Finset (Fin 8)) :
    (A ∩ {1, 2, 3, 7}).card + (Aᶜ ∩ {1, 2, 3, 7}).card = 4 := by
  have h := card_inter_add_card_sdiff ({1, 2, 3, 7} : Finset (Fin 8)) A
  rw [qbp_sdiff_eq, inter_comm] at h
  rw [h]; rfl

/-- **The twist conjugates a conjugating-type pullback**: for `g = (a, b, c, d)` with
`ad + bc = 0`, `b, d ≠ 0`, `β = b/d` and `O = {1, 2, 3, 7}`,
`twist ε (pull_g C_{A,l}) = β^{2|A∩O|}/β⁴ · pull_g C_{A∆O, l β^{2|Aᶜ∩O|}/β^{2|A∩O|}}`.
Project-local. -/
theorem twist_evalP_cubePull_cplBinomial (A : Finset (Fin 8)) (l : K) {a b c d : K}
    (hg : a * d + b * c = 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    twist checkerboard (evalP (cubePull (cplBinomial A l) (fun _ ↦ (a, b, c, d)))) =
      evalP (C ((b / d) ^ (2 * (A ∩ {1, 2, 3, 7}).card) / (b / d) ^ 4) *
        cubePull (cplBinomial (symmDiff A {1, 2, 3, 7})
          (l * (b / d) ^ (2 * (Aᶜ ∩ {1, 2, 3, 7}).card) /
            (b / d) ^ (2 * (A ∩ {1, 2, 3, 7}).card))) (fun _ ↦ (a, b, c, d))) := by
  funext x
  have h1 := qbpE_twist hg hd A x
  have h2 := qbpE_twist hg hd Aᶜ x
  rw [qbp_sdiff_eq] at h1
  rw [qbp_sdiff_compl_eq, qbp_symmDiff_compl] at h2
  have h4 := card_inter_odd_add_compl A
  set p := (A ∩ {1, 2, 3, 7}).card
  set q := (Aᶜ ∩ {1, 2, 3, 7}).card
  set β := b / d with hβ
  have hβ0 : β ≠ 0 := div_ne_zero hb hd
  have hP : β ^ p ≠ 0 := pow_ne_zero _ hβ0
  have hQ : β ^ q ≠ 0 := pow_ne_zero _ hβ0
  have e4 : β ^ 4 = β ^ p * β ^ q := by rw [← pow_add, h4]
  have e2p : β ^ (2 * p) = (β ^ p) ^ 2 := by ring
  have e2q : β ^ (2 * q) = (β ^ q) ^ 2 := by ring
  rw [twist, qbp_evalP_pull, evalP, eval_mul, eval_C, ← evalP, qbp_evalP_pull, e4, e2p, e2q]
  generalize β ^ p = P at *
  generalize β ^ q = Q at *
  field_simp
  linear_combination P * h1 - (l * Q) * h2

end Conj

/-! ### Sign-homogeneous pullbacks -/

section Tri

/-- Two consecutive counts: one of them has the vanishing parity. -/
private theorem qbp_two {a b c d l : K} {n m par : ℕ}
    (H : ∀ p p' q q' : ℕ, p + p' = n → q + q' = m → (p + q) % 2 = par →
      a ^ p * b ^ p' * c ^ q * d ^ q' = l * (a ^ q * b ^ q' * c ^ p * d ^ p'))
    (hpar : par < 2) {p p' q q' p₂ p₂' q₂ q₂' : ℕ} (e1 : p + p' = n) (e2 : q + q' = m)
    (e3 : p₂ + p₂' = n) (e4 : q₂ + q₂' = m) (e5 : p₂ + q₂ = p + q + 1)
    (h1 : a ^ p * b ^ p' * c ^ q * d ^ q' ≠ l * (a ^ q * b ^ q' * c ^ p * d ^ p'))
    (h2 : a ^ p₂ * b ^ p₂' * c ^ q₂ * d ^ q₂' ≠ l * (a ^ q₂ * b ^ q₂' * c ^ p₂ * d ^ p₂')) :
    False := by
  by_cases h : (p + q) % 2 = par
  · exact h1 (H _ _ _ _ e1 e2 h)
  · exact h2 (H _ _ _ _ e3 e4 (by omega))

/-- The trichotomy on the level of the four counts. -/
private theorem qbp_tri_core [CharZero K] {a b c d l : K} {n m par : ℕ} (hnm : n + m = 8)
    (hpar : par < 2) (hl : l ≠ 0) (hΔ : a * d - b * c ≠ 0)
    (H : ∀ p p' q q' : ℕ, p + p' = n → q + q' = m → (p + q) % 2 = par →
      a ^ p * b ^ p' * c ^ q * d ^ q' = l * (a ^ q * b ^ q' * c ^ p * d ^ p')) :
    (b = 0 ∧ c = 0) ∨ (a = 0 ∧ d = 0) ∨ a * d + b * c = 0 := by
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := fun h ↦ hΔ (by rw [h]; ring)
    have hd : d ≠ 0 := fun h ↦ hΔ (by rw [h]; ring)
    by_cases hc : c = 0
    · exact Or.inl ⟨rfl, hc⟩
    exfalso
    by_cases hm : 2 ≤ m
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      exact qbp_two H hpar (p := n) (p' := 0) (q := 0) (q' := m' + 2) (p₂ := n) (p₂' := 0)
        (q₂ := 1) (q₂' := m' + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by simp [ha, hd]) (by simp [ha, hc, hd])
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
      exact qbp_two H hpar (p := 0) (p' := n' + 2) (q := m) (q' := 0) (p₂ := 1)
        (p₂' := n' + 1) (q₂ := m) (q₂' := 0) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by simp [ha, hd, hl]) (by simp [ha, hc, hd, hl])
  by_cases hc : c = 0
  · subst hc
    have ha : a ≠ 0 := fun h ↦ hΔ (by rw [h]; ring)
    have hd : d ≠ 0 := fun h ↦ hΔ (by rw [h]; ring)
    exfalso
    by_cases hn : 2 ≤ n
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
      exact qbp_two H hpar (p := 1) (p' := n' + 1) (q := 0) (q' := m) (p₂ := 2) (p₂' := n')
        (q₂ := 0) (q₂' := m) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by simp [ha, hb, hd]) (by simp [ha, hb, hd])
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      exact qbp_two H hpar (p := 0) (p' := n) (q := 1) (q' := m' + 1) (p₂ := 0) (p₂' := n)
        (q₂ := 2) (q₂' := m') (by omega) (by omega) (by omega) (by omega) (by omega)
        (by simp [ha, hb, hd, hl]) (by simp [ha, hb, hd, hl])
  by_cases ha : a = 0
  · subst ha
    by_cases hd : d = 0
    · exact Or.inr (Or.inl ⟨rfl, hd⟩)
    exfalso
    by_cases hm : 2 ≤ m
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      exact qbp_two H hpar (p := 0) (p' := n) (q := 1) (q' := m' + 1) (p₂ := 0) (p₂' := n)
        (q₂ := 2) (q₂' := m') (by omega) (by omega) (by omega) (by omega) (by omega)
        (by simp [hb, hc, hd]) (by simp [hb, hc, hd])
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
      exact qbp_two H hpar (p := 1) (p' := n' + 1) (q := 0) (q' := m) (p₂ := 2) (p₂' := n')
        (q₂ := 0) (q₂' := m) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by simp [hb, hc, hd, hl]) (by simp [hb, hc, hd, hl])
  by_cases hd : d = 0
  · subst hd
    exfalso
    by_cases hn : 2 ≤ n
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
      exact qbp_two H hpar (p := n') (p' := 2) (q := m) (q' := 0) (p₂ := n' + 1) (p₂' := 1)
        (q₂ := m) (q₂' := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by simp [ha, hb, hc]) (by simp [ha, hb, hc])
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      exact qbp_two H hpar (p := n) (p' := 0) (q := m') (q' := 2) (p₂ := n) (p₂' := 0)
        (q₂ := m' + 1) (q₂' := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by simp [ha, hb, hc, hl]) (by simp [ha, hb, hc, hl])
  right; right
  suffices key : ∃ X : K, X ≠ 0 ∧ X * ((a * d - b * c) * (a * d + b * c)) = 0 by
    obtain ⟨X, hX, h⟩ := key
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hX)).resolve_left hΔ
  obtain rfl | rfl : par = 0 ∨ par = 1 := by omega
  · have e0 := H 0 n 0 m (by omega) (by omega) (by omega)
    by_cases hn : 2 ≤ n
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
      have e2 := H 2 n' 0 m (by omega) (by omega) (by omega)
      refine ⟨b ^ n' * d ^ m, by simp [hb, hd], ?_⟩
      linear_combination d ^ 2 * e2 - c ^ 2 * e0
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      have e2 := H 0 n 2 m' (by omega) (by omega) (by omega)
      refine ⟨b ^ n * d ^ m', by simp [hb, hd], ?_⟩
      linear_combination a ^ 2 * e0 - b ^ 2 * e2
  · by_cases hn0 : n = 0
    · subst hn0
      obtain rfl : m = 8 := by omega
      have e1 := H 0 0 1 7 (by omega) (by omega) (by omega)
      have e2 := H 0 0 3 5 (by omega) (by omega) (by omega)
      refine ⟨c * d ^ 5, by simp [hc, hd], ?_⟩
      linear_combination a ^ 2 * e1 - b ^ 2 * e2
    by_cases hm0 : m = 0
    · subst hm0
      obtain rfl : n = 8 := by omega
      have e1 := H 1 7 0 0 (by omega) (by omega) (by omega)
      have e2 := H 3 5 0 0 (by omega) (by omega) (by omega)
      refine ⟨a * b ^ 5, by simp [ha, hb], ?_⟩
      linear_combination d ^ 2 * e2 - c ^ 2 * e1
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have e1 := H 1 n' 0 (m' + 1) (by omega) (by omega) (by omega)
    have e2 := H 0 (n' + 1) 1 m' (by omega) (by omega) (by omega)
    refine ⟨b ^ n' * d ^ m', by simp [hb, hd], ?_⟩
    linear_combination (a * d) * e1 - (b * c) * e2

/-- Every admissible quadruple of counts is realized by a subset `T`. -/
private theorem qbp_counts (A : Finset (Fin 8)) {p p' q q' : ℕ} (e1 : p + p' = A.card)
    (e2 : q + q' = Aᶜ.card) :
    ∃ T : Finset (Fin 8), (A ∩ T).card = p ∧ (A \ T).card = p' ∧ (Aᶜ ∩ T).card = q ∧
      (Aᶜ \ T).card = q' ∧ T.card = p + q := by
  obtain ⟨P, hPA, hP⟩ := exists_subset_card_eq (show p ≤ A.card by omega)
  obtain ⟨Q, hQA, hQ⟩ := exists_subset_card_eq (show q ≤ Aᶜ.card by omega)
  have hdis : Disjoint P Q := disjoint_left.mpr fun x hx hx' ↦ mem_compl.mp (hQA hx') (hPA hx)
  have i1 : A ∩ (P ∪ Q) = P := by
    ext x
    have h1 := @hPA x; have h2 := @hQA x
    simp only [mem_inter, mem_union, mem_compl] at *; tauto
  have i2 : Aᶜ ∩ (P ∪ Q) = Q := by
    ext x
    have h1 := @hPA x; have h2 := @hQA x
    simp only [mem_inter, mem_union, mem_compl] at *; tauto
  refine ⟨P ∪ Q, by rw [i1, hP], ?_, by rw [i2, hQ], ?_, ?_⟩
  · have := card_inter_add_card_sdiff A (P ∪ Q); rw [i1] at this; omega
  · have := card_inter_add_card_sdiff Aᶜ (P ∪ Q); rw [i2] at this; omega
  · rw [card_union_of_disjoint hdis, hP, hQ]

/-- **Trichotomy for sign-homogeneous pullbacks of a general binomial** (characteristic zero,
`l ≠ 0`, `k ≠ 0`, `gdet g ≠ 0`): `g` is diagonal, anti-diagonal, or of conjugating type
(`ad + bc = 0`, `b ≠ 0`, `d ≠ 0`). Project-local. -/
theorem signHom_cubePull_cplBinomial [CharZero K] (A : Finset (Fin 8)) {l k : K} (hl : l ≠ 0)
    (hk : k ≠ 0) {g : K × K × K × K} (hg : gdet g ≠ 0)
    (hs : SignHom (evalP (C k * cubePull (cplBinomial A l) (fun _ ↦ g)))) :
    (g.2.1 = 0 ∧ g.2.2.1 = 0) ∨ (g.1 = 0 ∧ g.2.2.2 = 0) ∨
      (g.1 * g.2.2.2 + g.2.1 * g.2.2.1 = 0 ∧ g.2.1 ≠ 0 ∧ g.2.2.2 ≠ 0) := by
  classical
  obtain ⟨ε, hε⟩ := hs
  obtain ⟨a, b, c, d⟩ := g
  simp only [gdet] at hg ⊢
  have hMA : PolyMA (C k * cubePull (cplBinomial A l) (fun _ ↦ (a, b, c, d))) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have key : ∀ T : Finset (Fin 8), ((-1 : K) ^ T.card - ε) *
      (a ^ (A ∩ T).card * b ^ (A \ T).card * c ^ (Aᶜ ∩ T).card * d ^ (Aᶜ \ T).card -
        l * (a ^ (Aᶜ ∩ T).card * b ^ (Aᶜ \ T).card * c ^ (A ∩ T).card * d ^ (A \ T).card)) =
        0 := by
    intro T
    have h0 := coeff_signHom hMA hε T
    rw [coeff_C_mul, coeff_cubePull_cplBinomial] at h0
    have h1 : k * (((-1 : K) ^ T.card - ε) *
        (a ^ (A ∩ T).card * b ^ (A \ T).card * c ^ (Aᶜ ∩ T).card * d ^ (Aᶜ \ T).card -
          l * (a ^ (Aᶜ ∩ T).card * b ^ (Aᶜ \ T).card * c ^ (A ∩ T).card *
            d ^ (A \ T).card))) = 0 := by
      linear_combination h0
    exact (mul_eq_zero.mp h1).resolve_left hk
  have H : ∀ p p' q q' : ℕ, p + p' = A.card → q + q' = Aᶜ.card →
      (p + q) % 2 = (if ε = 1 then 1 else 0) →
      a ^ p * b ^ p' * c ^ q * d ^ q' = l * (a ^ q * b ^ q' * c ^ p * d ^ p') := by
    intro p p' q q' e1 e2 e3
    obtain ⟨T, h1, h2, h3, h4, h5⟩ := qbp_counts A e1 e2
    have h := key T
    rw [h1, h2, h3, h4] at h
    have hne : (-1 : K) ^ T.card - ε ≠ 0 := by
      rw [h5]
      by_cases hε1 : ε = 1
      · rw [if_pos hε1] at e3
        rw [hε1, Odd.neg_one_pow (Nat.odd_iff.mpr e3)]
        norm_num
      · rw [if_neg hε1] at e3
        rw [Even.neg_one_pow (Nat.even_iff.mpr e3)]
        exact sub_ne_zero.mpr (Ne.symm hε1)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hne)
  rcases qbp_tri_core (card_add_card_compl A) (by split_ifs <;> omega) hl hg H with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨h, fun hb ↦ hg ?_, fun hd ↦ hg ?_⟩)
    · subst hb; linear_combination h
    · subst hd; linear_combination -h

/-- The coefficients of a conjugating-type pullback, scaled by `b^|T|`. -/
private theorem qbp_conj_coeff (A : Finset (Fin 8)) (l : K) {a b c d : K}
    (hg : a * d + b * c = 0) (hb : b ≠ 0) (T : Finset (Fin 8)) :
    b ^ T.card * (cubePull (cplBinomial A l) (fun _ ↦ (a, b, c, d))).coeff
        (Multiaffine.squarefreeExponent T) =
      a ^ T.card * (-1) ^ (Aᶜ ∩ T).card * (b ^ A.card * d ^ Aᶜ.card -
        (-1) ^ T.card * (l * b ^ Aᶜ.card * d ^ A.card)) := by
  rw [coeff_cubePull_cplBinomial]
  simp only
  have hT : T.card = (A ∩ T).card + (Aᶜ ∩ T).card := by
    rw [← card_union_of_disjoint (disjoint_compl_right.mono inter_subset_left
      inter_subset_left)]
    congr 1
    ext x; simp only [mem_union, mem_inter, mem_compl]; tauto
  have hn := card_inter_add_card_sdiff A T
  have hm := card_inter_add_card_sdiff Aᶜ T
  rw [hT, ← hn, ← hm]
  generalize (A ∩ T).card = p
  generalize (A \ T).card = p'
  generalize (Aᶜ ∩ T).card = q
  generalize (Aᶜ \ T).card = q'
  obtain rfl : c = -(a * d) / b := by field_simp; linear_combination hg
  have hsq : ((-1 : K) ^ q) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e1 : (-(a * d) / b) ^ q = (-1) ^ q * (a ^ q * d ^ q) / b ^ q := by
    rw [div_pow, neg_pow, mul_pow]
  have e2 : (-(a * d) / b) ^ p = (-1) ^ p * (a ^ p * d ^ p) / b ^ p := by
    rw [div_pow, neg_pow, mul_pow]
  rw [e1, e2]
  field_simp
  linear_combination
    (b ^ (p + q) * a ^ (p + q) * (-1) ^ p * l * b ^ (q + q') * d ^ (p + p')) * hsq

/-- **A conjugating-type pullback is not a scaled binomial** (characteristic zero): for
`ad + bc = 0`, `b, d ≠ 0`, `gdet g ≠ 0`, `pull_g C_{A,l} ≠ C t · C_{A',l'}` for all `t, A', l'`.
The blueprint's hypothesis `l ≠ 0` is not needed; `gdet g ≠ 0` is added (without it `g = (0, b, 0, d)`
gives a constant pullback, `t = 0` excluded only then). Project-local. -/
theorem cubePull_cplBinomial_ne_of_conj [CharZero K] (A : Finset (Fin 8)) (l : K) {a b c d : K}
    (hg : a * d + b * c = 0) (hb : b ≠ 0) (hd : d ≠ 0) (hΔ : gdet (a, b, c, d) ≠ 0) (t : K)
    (A' : Finset (Fin 8)) (l' : K) :
    cubePull (cplBinomial A l) (fun _ ↦ (a, b, c, d)) ≠ C t * cplBinomial A' l' := by
  intro heq
  simp only [gdet] at hΔ
  have ha : a ≠ 0 := by
    rintro rfl
    have hc : c = 0 := (mul_eq_zero.mp (by linear_combination hg : b * c = 0)).resolve_left hb
    exact hΔ (by rw [hc]; ring)
  have hr : b ^ A.card * d ^ Aᶜ.card ≠ 0 := mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ hd)
  have vanish : ∀ T : Finset (Fin 8), T ≠ A' → T ≠ A'ᶜ →
      b ^ A.card * d ^ Aᶜ.card = (-1) ^ T.card * (l * b ^ Aᶜ.card * d ^ A.card) := by
    intro T h1 h2
    have h := qbp_conj_coeff A l hg hb T
    rw [heq, coeff_C_mul, qbp_coeff_cpl, if_neg (fun e ↦ h1 e.symm),
      if_neg (fun e ↦ h2 e.symm), add_zero, mul_zero, mul_zero] at h
    have h' := h.symm
    rw [mul_eq_zero, mul_eq_zero] at h'
    rcases h' with (h' | h') | h'
    · exact absurd h' (pow_ne_zero _ ha)
    · exact absurd h' (pow_ne_zero _ (by norm_num))
    · exact sub_eq_zero.mp h'
  have three : ∀ T₁ T₂ T₃ : Finset (Fin 8), T₁ ≠ T₂ → T₁ ≠ T₃ → T₂ ≠ T₃ →
      b ^ A.card * d ^ Aᶜ.card ≠ (-1) ^ T₁.card * (l * b ^ Aᶜ.card * d ^ A.card) →
      b ^ A.card * d ^ Aᶜ.card ≠ (-1) ^ T₂.card * (l * b ^ Aᶜ.card * d ^ A.card) →
      b ^ A.card * d ^ Aᶜ.card ≠ (-1) ^ T₃.card * (l * b ^ Aᶜ.card * d ^ A.card) → False := by
    intro T₁ T₂ T₃ d12 d13 d23 n1 n2 n3
    have m : ∀ T : Finset (Fin 8),
        b ^ A.card * d ^ Aᶜ.card ≠ (-1) ^ T.card * (l * b ^ Aᶜ.card * d ^ A.card) →
        T = A' ∨ T = A'ᶜ := by
      intro T hT
      by_contra hc
      exact hT (vanish T (fun e ↦ hc (Or.inl e)) (fun e ↦ hc (Or.inr e)))
    rcases m T₁ n1 with h1 | h1 <;> rcases m T₂ n2 with h2 | h2 <;>
      rcases m T₃ n3 with h3 | h3 <;>
      first
        | exact d12 (h1.trans h2.symm)
        | exact d13 (h1.trans h3.symm)
        | exact d23 (h2.trans h3.symm)
  by_cases hrs : b ^ A.card * d ^ Aᶜ.card = l * b ^ Aᶜ.card * d ^ A.card
  · have n : b ^ A.card * d ^ Aᶜ.card ≠ (-1) ^ 1 * (l * b ^ Aᶜ.card * d ^ A.card) := by
      intro e
      rw [← hrs] at e
      have : (2 : K) * (b ^ A.card * d ^ Aᶜ.card) = 0 := by linear_combination e
      exact hr ((mul_eq_zero.mp this).resolve_left two_ne_zero)
    exact three {0} {1} {2} (by decide) (by decide) (by decide) n n n
  · have n : b ^ A.card * d ^ Aᶜ.card ≠ (-1) ^ 2 * (l * b ^ Aᶜ.card * d ^ A.card) := by
      rw [neg_one_sq, one_mul]; exact hrs
    have n0 : b ^ A.card * d ^ Aᶜ.card ≠ (-1) ^ (∅ : Finset (Fin 8)).card *
        (l * b ^ Aᶜ.card * d ^ A.card) := by
      rw [card_empty, pow_zero, one_mul]; exact hrs
    exact three ∅ {0, 1} {2, 3} (by decide) (by decide) (by decide) n0 n n

end Tri

/-! ### The orbit and the twist-closed family -/

section Family

/-- **The pair orbit** `Π(S)`: the orbit of `S` under the reversal `ρ`, the complement and
`∆ O` with `O = {1, 2, 3, 7}`. Project-local. -/
def pairOrbit (S : Finset (Fin 8)) : Finset (Finset (Fin 8)) :=
  {S, S.image (Symmetry.gen 2), Sᶜ, (S.image (Symmetry.gen 2))ᶜ, symmDiff S {1, 2, 3, 7},
    symmDiff (S.image (Symmetry.gen 2)) {1, 2, 3, 7}, symmDiff Sᶜ {1, 2, 3, 7},
    symmDiff (S.image (Symmetry.gen 2))ᶜ {1, 2, 3, 7}}

/-- **The `κ = ±1` family** of `B_{i,κ}`: polynomials in the common orbit of some `C_{A,l}`
with `A ∈ Π(S_i)`, `l ≠ 0`, and `l = κ` when `|S_i ∩ O| = 2`. Project-local. -/
def PmFamily (i : Fin 35) (κ : K) (R : MvPolynomial (Fin 8) K) : Prop :=
  ∃ A ∈ pairOrbit (support i), ∃ l : K, l ≠ 0 ∧
    ((support i ∩ {1, 2, 3, 7}).card = 2 → l = κ) ∧ ComOrbit (cplBinomial A l) R

private theorem qbp_image_image (S : Finset (Fin 8)) :
    (S.image (Symmetry.gen 2)).image (Symmetry.gen 2) = S := by
  rw [image_image]
  have h : (⇑(Symmetry.gen 2) ∘ ⇑(Symmetry.gen 2)) = id := funext (Symmetry.genFun_genFun 2)
  rw [h, image_id]

private theorem qbp_image_odd : ({1, 2, 3, 7} : Finset (Fin 8)).image (Symmetry.gen 2) =
    {1, 2, 3, 7} := by
  decide

private theorem qbp_image_symmDiff (S : Finset (Fin 8)) :
    (symmDiff S {1, 2, 3, 7}).image (Symmetry.gen 2) =
      symmDiff (S.image (Symmetry.gen 2)) {1, 2, 3, 7} := by
  rw [image_symmDiff _ _ (Symmetry.gen 2).injective, qbp_image_odd]

/-- The balanced invariant `|A| = 4 ∧ |A ∩ O| = 2`. -/
private def qbpBal (A : Finset (Fin 8)) : Prop := A.card = 4 ∧ (A ∩ {1, 2, 3, 7}).card = 2

private theorem qbpBal_rho {A : Finset (Fin 8)} (h : qbpBal A) :
    qbpBal (A.image (Symmetry.gen 2)) := by
  refine ⟨by rw [card_image_of_injective _ (Symmetry.gen 2).injective]; exact h.1, ?_⟩
  rw [← qbp_image_odd, ← image_inter _ _ (Symmetry.gen 2).injective,
    card_image_of_injective _ (Symmetry.gen 2).injective]
  exact h.2

private theorem qbpBal_compl {A : Finset (Fin 8)} (h : qbpBal A) : qbpBal Aᶜ := by
  have h4 := card_inter_odd_add_compl A
  refine ⟨?_, by have := h.2; omega⟩
  have := card_add_card_compl A
  rw [Fintype.card_fin] at this
  have := h.1; omega

private theorem qbpBal_odd {A : Finset (Fin 8)} (h : qbpBal A) :
    qbpBal (symmDiff A {1, 2, 3, 7}) := by
  have h4 := card_inter_odd_add_compl A
  have e1 : symmDiff A {1, 2, 3, 7} ∩ {1, 2, 3, 7} = Aᶜ ∩ {1, 2, 3, 7} := by
    ext x; simp only [mem_symmDiff, mem_inter, mem_compl]; tauto
  have e2 : symmDiff A {1, 2, 3, 7} = (A \ {1, 2, 3, 7}) ∪ (Aᶜ ∩ {1, 2, 3, 7}) := by
    ext x; simp only [mem_symmDiff, mem_union, mem_sdiff, mem_inter, mem_compl]; tauto
  have hd : Disjoint (A \ {1, 2, 3, 7}) (Aᶜ ∩ {1, 2, 3, 7}) :=
    disjoint_left.mpr fun x hx hx' ↦ (mem_compl.mp (mem_inter.mp hx').1) (mem_sdiff.mp hx).1
  have h3 := card_inter_add_card_sdiff A {1, 2, 3, 7}
  refine ⟨?_, ?_⟩
  · rw [e2, card_union_of_disjoint hd]
    have := h.1; have := h.2; omega
  · rw [e1]; have := h.2; omega

private theorem qbp_orbit_bal {S : Finset (Fin 8)} (hS : qbpBal S) :
    ∀ A ∈ pairOrbit S, qbpBal A := by
  intro A hA
  simp only [pairOrbit, mem_insert, mem_singleton] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hS
  · exact qbpBal_rho hS
  · exact qbpBal_compl hS
  · exact qbpBal_compl (qbpBal_rho hS)
  · exact qbpBal_odd hS
  · exact qbpBal_odd (qbpBal_rho hS)
  · exact qbpBal_odd (qbpBal_compl hS)
  · exact qbpBal_odd (qbpBal_compl (qbpBal_rho hS))

/-- **The even type stays balanced**: if `|S_i ∩ O| = 2`, every `A ∈ Π(S_i)` has `|A| = 4`
and `|A ∩ O| = 2`. Project-local. -/
theorem pairOrbit_even (i : Fin 35) (h : (support i ∩ {1, 2, 3, 7}).card = 2)
    {A : Finset (Fin 8)} (hA : A ∈ pairOrbit (support i)) :
    A.card = 4 ∧ (A ∩ {1, 2, 3, 7}).card = 2 :=
  qbp_orbit_bal ⟨(support_complement i).1, h⟩ A hA

private theorem qbp_orbit_rho (S : Finset (Fin 8)) :
    ∀ A ∈ pairOrbit S, A.image (Symmetry.gen 2) ∈ pairOrbit S := by
  intro A hA
  simp only [pairOrbit, mem_insert, mem_singleton] at hA ⊢
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [qbp_image_image, qbp_image_compl, qbp_image_symmDiff, true_or, or_true]

private theorem qbp_orbit_odd (S : Finset (Fin 8)) :
    ∀ A ∈ pairOrbit S, symmDiff A {1, 2, 3, 7} ∈ pairOrbit S := by
  intro A hA
  simp only [pairOrbit, mem_insert, mem_singleton] at hA ⊢
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [symmDiff_symmDiff_cancel_right, true_or, or_true]

private theorem qbp_polyMA_cpl (A : Finset (Fin 8)) (l : K) : PolyMA (cplBinomial A l) := by
  have h := cubePull_cplBinomial_diag A l (one_ne_zero (α := K)) (one_ne_zero (α := K))
  simp only [one_pow, mul_one, div_one, C_1, one_mul] at h
  rw [← h]; exact polyMA_cubePull _ _

private theorem qbp_comOrbit_C_mul (A : Finset (Fin 8)) (l : K) {m : K} (hm : m ≠ 0) :
    ComOrbit (cplBinomial A l) (C m * cplBinomial A l) :=
  ⟨m, hm, false, (1, 0, 0, 1), by simp [gdet], by
    rw [Bool.cond_false, cubePull_id (qbp_polyMA_cpl A l)]⟩

private theorem qbp_comOrbit_refl (A : Finset (Fin 8)) (l : K) :
    ComOrbit (cplBinomial A l) (cplBinomial A l) := by
  have h := qbp_comOrbit_C_mul A l (one_ne_zero (α := K))
  rwa [C_1, one_mul] at h

private theorem qbp_sigma_ne (A : Finset (Fin 8)) : (∏ v ∈ A, (checkerboard v : K)) ≠ 0 :=
  prod_ne_zero_iff.mpr fun v _ ↦ fun h ↦ by
    have := qbp_checker_sq (K := K) v
    rw [h, zero_mul] at this
    exact zero_ne_one this

private theorem qbp_twist_C_mul (m : K) (Q : MvPolynomial (Fin 8) K) (f : Fin 8 → K) :
    twist checkerboard (evalP (C m * Q)) f = m * twist checkerboard (evalP Q) f := by
  simp [twist, evalP]

/-- **Twist closure at `κ = ±1`** (characteristic zero, `κ² = 1`): `PmFamily i κ` is
twist-closed, and every member is multi-affine. Project-local. -/
theorem pmFamily_twist_closed [CharZero K] {κ : K} (hκ : κ ^ 2 = 1) (i : Fin 35) :
    TwistClosed (PmFamily i κ) ∧ ∀ R, PmFamily i κ R → PolyMA R := by
  refine ⟨?_, ?_⟩
  swap
  · rintro R ⟨A, -, l, -, -, k, -, e, g, -, rfl⟩
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  intro R P P' hR hRP _ hsign _ ht
  obtain ⟨A, hA, l, hl, hlk, hcR⟩ := hR
  obtain ⟨k, hk, e, g, hg, rfl⟩ := comOrbit_trans (qbp_polyMA_cpl A l) hcR hRP
  obtain ⟨A', hA', hs⟩ : ∃ A' ∈ pairOrbit (support i),
      cond e (rename (Symmetry.gen 2) (cplBinomial A l)) (cplBinomial A l) =
        cplBinomial A' l := by
    cases e
    · exact ⟨A, hA, rfl⟩
    · exact ⟨_, qbp_orbit_rho _ A hA, rename_rho_cplBinomial A l⟩
  rw [hs] at hsign ht
  have hκ0 : κ ≠ 0 := fun h ↦ by rw [h] at hκ; norm_num at hκ
  -- a scaled general binomial with an admissible core is reached
  have mk : ∀ (B : Finset (Fin 8)) (μ m : K), B ∈ pairOrbit (support i) → μ ≠ 0 →
      ((support i ∩ {1, 2, 3, 7}).card = 2 → μ = κ) → m ≠ 0 →
      P' = C m * cplBinomial B μ → ∃ R', PmFamily i κ R' ∧ ComOrbit R' P' := by
    intro B μ m hB hμ hμk hm hP'
    refine ⟨cplBinomial B μ, ⟨B, hB, μ, hμ, hμk, qbp_comOrbit_refl B μ⟩, ?_⟩
    rw [hP']; exact qbp_comOrbit_C_mul B μ hm
  -- the twist of a scaled general binomial
  have tw : ∀ (B : Finset (Fin 8)) (μ m : K), m ≠ 0 →
      C k * cubePull (cplBinomial A' l) (fun _ ↦ g) = C m * cplBinomial B μ →
      P' = C (m * ∏ v ∈ B, (checkerboard v : K)) * cplBinomial B μ := by
    intro B μ m _ hP
    rw [hP] at ht
    refine MvPolynomial.funext fun x ↦ ?_
    rw [← evalP, ← evalP, ht, qbp_twist_C_mul, twist_evalP_cplBinomial]
    simp [evalP, mul_assoc]
  obtain ⟨a, b, c, d⟩ := g
  rcases signHom_cubePull_cplBinomial A' hl hk hg hsign with ⟨hb, hc⟩ | ⟨ha, hd⟩ |
    ⟨hconj, hb, hd⟩
  · simp only at hb hc
    subst hb hc
    simp only [gdet, mul_zero, sub_zero] at hg
    have ha : a ≠ 0 := left_ne_zero_of_mul hg
    have hd : d ≠ 0 := right_ne_zero_of_mul hg
    have hm : k * (a ^ A'.card * d ^ A'ᶜ.card) ≠ 0 :=
      mul_ne_zero hk (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hd))
    have hP := cubePull_cplBinomial_diag A' l ha hd
    rw [hP, ← mul_assoc, ← C_mul] at ht
    refine mk A' _ _ hA' ?_ ?_ (mul_ne_zero hm (qbp_sigma_ne A'))
      (tw A' _ _ hm (by rw [hP, ← mul_assoc, ← C_mul]))
    · exact div_ne_zero (mul_ne_zero hl (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hd)))
        (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hd))
    · intro h2
      obtain ⟨h4, -⟩ := pairOrbit_even i h2 hA'
      have h4' : A'ᶜ.card = 4 := by
        have := card_add_card_compl A'; rw [Fintype.card_fin] at this; omega
      rw [h4, h4', hlk h2]
      field_simp
  · simp only at ha hd
    subst ha hd
    simp only [gdet, zero_mul, zero_sub, neg_ne_zero] at hg
    have hb : b ≠ 0 := left_ne_zero_of_mul hg
    have hc : c ≠ 0 := right_ne_zero_of_mul hg
    have hm : k * (-l * b ^ A'ᶜ.card * c ^ A'.card) ≠ 0 :=
      mul_ne_zero hk (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hl) (pow_ne_zero _ hb))
        (pow_ne_zero _ hc))
    have hP := cubePull_cplBinomial_antidiag A' hl hb hc
    refine mk A' _ _ hA' ?_ ?_ (mul_ne_zero hm (qbp_sigma_ne A'))
      (tw A' _ _ hm (by rw [hP, ← mul_assoc, ← C_mul]))
    · exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ hc))
        (mul_ne_zero (mul_ne_zero hl (pow_ne_zero _ hb)) (pow_ne_zero _ hc))
    · intro h2
      obtain ⟨h4, -⟩ := pairOrbit_even i h2 hA'
      have h4' : A'ᶜ.card = 4 := by
        have := card_add_card_compl A'; rw [Fintype.card_fin] at this; omega
      rw [h4, h4', hlk h2]
      field_simp
      linear_combination (-1) * hκ
  · simp only at hconj hb hd
    have hβ : b / d ≠ 0 := div_ne_zero hb hd
    set p := (A' ∩ {1, 2, 3, 7}).card
    set q := (A'ᶜ ∩ {1, 2, 3, 7}).card
    have hm : k * ((b / d) ^ (2 * p) / (b / d) ^ 4) ≠ 0 :=
      mul_ne_zero hk (div_ne_zero (pow_ne_zero _ hβ) (pow_ne_zero _ hβ))
    have hP' : P' = C (k * ((b / d) ^ (2 * p) / (b / d) ^ 4)) *
        cubePull (cplBinomial (symmDiff A' {1, 2, 3, 7})
          (l * (b / d) ^ (2 * q) / (b / d) ^ (2 * p))) (fun _ ↦ (a, b, c, d)) := by
      refine MvPolynomial.funext fun x ↦ ?_
      rw [← evalP, ← evalP, ht, qbp_twist_C_mul, twist_evalP_cubePull_cplBinomial A' l hconj hb hd]
      simp only [evalP, eval_mul, eval_C]
      ring
    refine ⟨cplBinomial (symmDiff A' {1, 2, 3, 7}) (l * (b / d) ^ (2 * q) / (b / d) ^ (2 * p)),
      ⟨_, qbp_orbit_odd _ A' hA', _, ?_, ?_, qbp_comOrbit_refl _ _⟩, k *((b / d) ^ (2 * p) / (b / d) ^ 4), hm, false, (a, b, c, d), hg, ?_⟩
    · exact div_ne_zero (mul_ne_zero hl (pow_ne_zero _ hβ)) (pow_ne_zero _ hβ)
    · intro h2
      obtain ⟨-, hp2⟩ := pairOrbit_even i h2 hA'
      have hq2 : q = 2 := by have := card_inter_odd_add_compl A'; omega
      rw [hq2, show p = 2 from hp2, hlk h2]
      field_simp
    · rw [Bool.cond_false]; exact hP'

end Family

/-! ### The classification at `κ = ±1` -/

section PmClassify

private theorem qbp_orbit_compl (S : Finset (Fin 8)) :
    ∀ A ∈ pairOrbit S, Aᶜ ∈ pairOrbit S := by
  intro A hA
  simp only [pairOrbit, mem_insert, mem_singleton] at hA ⊢
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [compl_compl, ← qbp_symmDiff_compl, true_or, or_true]

private theorem qbp_ne_compl (S : Finset (Fin 8)) : S ≠ Sᶜ := fun h ↦ by
  have := congrArg ((0 : Fin 8) ∈ ·) h
  simp at this

/-- Two scaled general binomials agree only with matching core and parameter. -/
private theorem qbp_match {S B : Finset (Fin 8)} {κ' m μ : K}
    (h : cplBinomial S κ' = C m * cplBinomial B μ) :
    (B = S ∧ κ' = μ) ∨ (Bᶜ = S ∧ κ' * μ = 1) := by
  have hS := qbp_ne_compl S
  have hB := qbp_ne_compl B
  have c1 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent S)) h
  have c2 := congrArg (fun P ↦ P.coeff (Multiaffine.squarefreeExponent Sᶜ)) h
  rw [coeff_C_mul, qbp_coeff_cpl, qbp_coeff_cpl] at c1 c2
  rw [if_pos rfl, if_neg (Ne.symm hS)] at c1
  rw [if_neg hS, if_pos rfl] at c2
  by_cases h1 : B = S
  · subst h1
    rw [if_pos rfl, if_neg (Ne.symm hB)] at c1
    rw [if_neg hB, if_pos rfl] at c2
    left; refine ⟨rfl, ?_⟩
    linear_combination -c2 - μ * c1
  · by_cases h2 : Bᶜ = S
    · subst h2
      rw [if_neg h1, if_pos rfl] at c1
      rw [compl_compl, if_pos rfl, if_neg (Ne.symm hB)] at c2
      right; refine ⟨rfl, ?_⟩
      linear_combination -μ * c2 - c1
    · rw [if_neg h1, if_neg h2] at c1
      norm_num at c1

/-- `B_{j,κ'}` is sign-homogeneous (even, `ε = 1`). -/
private theorem qbp_signHom_binomial (j : Fin 35) (κ' : K) :
    SignHom (evalP (cplBinomial (support j) κ')) := by
  refine ⟨1, fun f ↦ ?_⟩
  rw [qbp_evalP_cpl, qbp_evalP_cpl, prod_neg, prod_neg, (support_complement j).1]
  have h4 : (support j)ᶜ.card = 4 := by
    have := card_add_card_compl (support j)
    rw [Fintype.card_fin, (support_complement j).1] at this; omega
  rw [h4]; ring

/-- **Forward direction at `κ = ±1`** (characteristic zero, `κ² = 1`, `κ' ≠ 0`): if
`B_{i,κ} ∼ B_{j,κ'}` under the declared relation, then `κ'² = 1`, `S_j ∈ Π(S_i)`, and
`κ' = κ` when `|S_i ∩ O| = 2`. Project-local; O2-E (b2), complementary quartic binomial ansatz
at `κ = ±1` only; not the full-support quartic stratum, not O2, no BHCC. -/
theorem u0DeclEquiv_binomialPoly_pm_imp [CharZero K] {i j : Fin 35} {κ κ' : K}
    (hκ : κ ^ 2 = 1) (hκ' : κ' ≠ 0)
    (h : U0DeclEquiv (evalP (binomialPoly i κ)) (evalP (binomialPoly j κ'))) :
    κ' ^ 2 = 1 ∧ support j ∈ pairOrbit (support i) ∧
      ((support i ∩ {1, 2, 3, 7}).card = 2 → κ' = κ) := by
  have hκ0 : κ ≠ 0 := fun h ↦ by rw [h] at hκ; norm_num at hκ
  have hκ'2 : κ' ^ 2 = 1 := by
    by_contra h2
    obtain ⟨-, hk⟩ := (u0DeclEquiv_binomialPoly_iff hκ' h2).mp (Relation.EqvGen.symm _ _ h)
    rcases hk with rfl | hk
    · exact h2 hκ
    · exact h2 (by linear_combination (-κ' ^ 2) * hκ + (κ * κ' + 1) * hk)
  refine ⟨hκ'2, ?_⟩
  rw [binomialPoly_eq_cplBinomial, binomialPoly_eq_cplBinomial] at h
  obtain ⟨hcl, hMA⟩ := pmFamily_twist_closed hκ i
  have hmem : support i ∈ pairOrbit (support i) := by simp [pairOrbit]
  obtain ⟨R, ⟨A, hA, l, hl, hlk, hcR⟩, hRP⟩ := comOrbitSet_of_u0DeclEquiv hMA hcl
    ⟨support i, hmem, κ, hκ0, fun _ ↦ rfl, qbp_comOrbit_refl _ _⟩ h
  obtain ⟨k, hk, e, g, hg, hE⟩ := comOrbit_trans (qbp_polyMA_cpl A l) hcR hRP
  obtain ⟨A', hA', hs⟩ : ∃ A' ∈ pairOrbit (support i),
      cond e (rename (Symmetry.gen 2) (cplBinomial A l)) (cplBinomial A l) =
        cplBinomial A' l := by
    cases e
    · exact ⟨A, hA, rfl⟩
    · exact ⟨_, qbp_orbit_rho _ A hA, rename_rho_cplBinomial A l⟩
  rw [hs] at hE
  have hsign : SignHom (evalP (C k * cubePull (cplBinomial A' l) (fun _ ↦ g))) := by
    rw [← hE]; exact qbp_signHom_binomial j κ'
  -- reduce to a scaled general binomial with core `A'`
  obtain ⟨m, μ, hm, hμ, hEq⟩ : ∃ m μ : K, m ≠ 0 ∧
      ((support i ∩ {1, 2, 3, 7}).card = 2 → μ = κ) ∧
      cplBinomial (support j) κ' = C m * cplBinomial A' μ := by
    obtain ⟨a, b, c, d⟩ := g
    rcases signHom_cubePull_cplBinomial A' hl hk hg hsign with ⟨hb, hc⟩ | ⟨ha, hd⟩ |
      ⟨hconj, hb, hd⟩
    · simp only at hb hc
      subst hb hc
      simp only [gdet, mul_zero, sub_zero] at hg
      have ha : a ≠ 0 := left_ne_zero_of_mul hg
      have hd : d ≠ 0 := right_ne_zero_of_mul hg
      refine ⟨k * (a ^ A'.card * d ^ A'ᶜ.card),
        l * (a ^ A'ᶜ.card * d ^ A'.card) / (a ^ A'.card * d ^ A'ᶜ.card),
        mul_ne_zero hk (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hd)), ?_, ?_⟩
      · intro h2
        obtain ⟨h4, -⟩ := pairOrbit_even i h2 hA'
        have h4' : A'ᶜ.card = 4 := by
          have := card_add_card_compl A'; rw [Fintype.card_fin] at this; omega
        rw [h4, h4', hlk h2]
        field_simp
      · rw [hE, cubePull_cplBinomial_diag A' l ha hd, ← mul_assoc, ← C_mul]
    · simp only at ha hd
      subst ha hd
      simp only [gdet, zero_mul, zero_sub, neg_ne_zero] at hg
      have hb : b ≠ 0 := left_ne_zero_of_mul hg
      have hc : c ≠ 0 := right_ne_zero_of_mul hg
      refine ⟨k * (-l * b ^ A'ᶜ.card * c ^ A'.card),
        b ^ A'.card * c ^ A'ᶜ.card / (l * b ^ A'ᶜ.card * c ^ A'.card),
        mul_ne_zero hk (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hl) (pow_ne_zero _ hb))
          (pow_ne_zero _ hc)), ?_, ?_⟩
      · intro h2
        obtain ⟨h4, -⟩ := pairOrbit_even i h2 hA'
        have h4' : A'ᶜ.card = 4 := by
          have := card_add_card_compl A'; rw [Fintype.card_fin] at this; omega
        rw [h4, h4', hlk h2]
        field_simp
        linear_combination (-1) * hκ
      · rw [hE, cubePull_cplBinomial_antidiag A' hl hb hc, ← mul_assoc, ← C_mul]
    · simp only at hconj hb hd
      exfalso
      refine cubePull_cplBinomial_ne_of_conj A' l hconj hb hd hg k⁻¹ (support j) κ' ?_
      rw [hE, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hk, C_1, one_mul]
  rcases qbp_match hEq with ⟨rfl, rfl⟩ | ⟨hc, hk'⟩
  · exact ⟨hA', hμ⟩
  · refine ⟨hc ▸ qbp_orbit_compl _ A' hA', fun h2 ↦ ?_⟩
    rw [hμ h2] at hk'
    linear_combination κ * hk' - κ' * hκ

end PmClassify

/-! ### The sign flip off the even type -/

section Flip

/-- Values whose square is an integer power of `4`. -/
private def qbpP (x : K) : Prop := ∃ n : ℤ, x ^ 2 = (4 : K) ^ n

variable [CharZero K]

private theorem qbp_four_ne : (4 : K) ≠ 0 := by norm_num

private theorem qbpP_ne {x : K} (h : qbpP x) : x ≠ 0 := by
  obtain ⟨n, hn⟩ := h
  rintro rfl
  exact zpow_ne_zero n qbp_four_ne (by rw [← hn]; ring)

private theorem qbpP_mul {x y : K} (hx : qbpP x) (hy : qbpP y) : qbpP (x * y) := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  exact ⟨n + m, by rw [mul_pow, hn, hm, zpow_add₀ qbp_four_ne]⟩

private theorem qbpP_div {x y : K} (hx : qbpP x) (hy : qbpP y) : qbpP (x / y) := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  exact ⟨n - m, by rw [div_pow, hn, hm, zpow_sub₀ qbp_four_ne]⟩

private theorem qbpP_of_sq {x : K} (h : x ^ 2 = 1) : qbpP x := ⟨0, by rw [h, zpow_zero]⟩

private theorem qbpP_two : qbpP (2 : K) := ⟨1, by norm_num⟩

private theorem qbpP_prod (s : Finset (Fin 8)) {F : Fin 8 → K} (h : ∀ k ∈ s, qbpP (F k)) :
    qbpP (∏ k ∈ s, F k) :=
  prod_induction F qbpP (fun _ _ ↦ qbpP_mul) (qbpP_of_sq (one_pow 2)) h

private theorem qbp_four_zpow_ne (m : ℤ) : (4 : K) ^ m ≠ -1 := by
  have key : ∀ k : ℕ, (4 : K) ^ k ≠ -1 := by
    intro k h
    have h' : ((4 ^ k + 1 : ℕ) : K) = 0 := by push_cast; linear_combination h
    exact Nat.succ_ne_zero _ (Nat.cast_eq_zero.mp h')
  rcases m with k | k
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact key k
  · rw [zpow_negSucc]
    intro h
    apply key (k + 1)
    rw [← inv_inv ((4 : K) ^ (k + 1)), h, inv_neg, inv_one]

/-- Pole avoidance for the datum `(1, δ, -1/δ, 1)` when some even power of `δ` is `-1`. -/
private theorem qbp_pole {δ : K} {k : ℕ} (hδ : δ ^ (2 * k) = -1) :
    ∀ x : K, qbpP x → (1 : K) - (-1 / δ) * x ≠ 0 := by
  intro x ⟨n, hn⟩ h
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num at hδ
    · rw [zero_pow (by omega)] at hδ; norm_num at hδ
  have hx : x = -δ := by field_simp at h; linear_combination h
  have e : (4 : K) ^ (n * k) = -1 := by
    rw [zpow_mul, ← hn, zpow_natCast, ← pow_mul, hx, neg_pow, pow_mul (-1 : K), neg_one_sq,
      one_pow, one_mul, hδ]
  exact qbp_four_zpow_ne _ e

private theorem qbp_eval_update_mem (A : Finset (Fin 8)) (h7 : (7 : Fin 8) ∈ A) (l : K)
    (F : Fin 8 → K) (y : K) :
    evalP (cplBinomial A l) (Function.update F 7 y) =
      y * ∏ k ∈ A.erase 7, F k - l * ∏ k ∈ Aᶜ, F k := by
  rw [qbp_evalP_cpl, ← mul_prod_erase A _ h7, Function.update_self]
  congr 2
  · exact prod_congr rfl fun k hk ↦ Function.update_of_ne (ne_of_mem_erase hk) _ _
  · exact prod_congr rfl fun k hk ↦
      Function.update_of_ne (fun (e : k = 7) ↦ mem_compl.mp hk (e ▸ h7)) _ _

private theorem qbp_eval_update_not_mem (A : Finset (Fin 8)) (h7 : (7 : Fin 8) ∉ A) (l : K)
    (F : Fin 8 → K) (y : K) :
    evalP (cplBinomial A l) (Function.update F 7 y) =
      ∏ k ∈ A, F k - l * (y * ∏ k ∈ Aᶜ.erase 7, F k) := by
  rw [qbp_evalP_cpl, ← mul_prod_erase Aᶜ (Function.update F 7 y) (mem_compl.mpr h7),
    Function.update_self]
  have e1 : ∏ k ∈ A, Function.update F 7 y k = ∏ k ∈ A, F k :=
    prod_congr rfl fun k hk ↦ Function.update_of_ne (fun (e : k = 7) ↦ h7 (e ▸ hk)) _ _
  have e2 : ∏ k ∈ Aᶜ.erase 7, Function.update F 7 y k = ∏ k ∈ Aᶜ.erase 7, F k :=
    prod_congr rfl fun k hk ↦ Function.update_of_ne (ne_of_mem_erase hk) _ _
  rw [e1, e2]

/-- On a face with entries in `qbpP`, the slope of a general binomial with `l² = 1` is nonzero
and the solved value is in `qbpP`. -/
private theorem qbp_face_pow (A : Finset (Fin 8)) {l : K} (hl : l ^ 2 = 1)
    {a b c d e f g : K} (ha : qbpP a) (hb : qbpP b) (hc : qbpP c) (hd : qbpP d) (he : qbpP e)
    (hf : qbpP f) (hg : qbpP g) :
    slope (evalP (cplBinomial A l)) (face a b c d e f g) ≠ 0 ∧
      qbpP (solve (evalP (cplBinomial A l)) (face a b c d e f g)) := by
  have hF : ∀ k : Fin 8, k ≠ 7 → qbpP (face a b c d e f g k) := by
    intro k hk
    fin_cases k <;> simp_all [face]
  have hl' : qbpP l := qbpP_of_sq hl
  have hl0 : l ≠ 0 := qbpP_ne hl'
  by_cases h7 : (7 : Fin 8) ∈ A
  · have hA := qbpP_prod (A.erase 7) (F := face a b c d e f g)
      fun k hk ↦ hF k (ne_of_mem_erase hk)
    have hC := qbpP_prod Aᶜ (F := face a b c d e f g)
      fun k hk ↦ hF k fun e ↦ mem_compl.mp hk (e ▸ h7)
    have hs : slope (evalP (cplBinomial A l)) (face a b c d e f g) =
        ∏ k ∈ A.erase 7, face a b c d e f g k := by
      rw [slope, qbp_eval_update_mem A h7, qbp_eval_update_mem A h7]; ring
    refine ⟨by rw [hs]; exact qbpP_ne hA, ?_⟩
    rw [solve, hs, qbp_eval_update_mem A h7, zero_mul, zero_sub, neg_neg]
    exact qbpP_div (qbpP_mul hl' hC) hA
  · have hA := qbpP_prod A (F := face a b c d e f g)
      fun k hk ↦ hF k fun e ↦ h7 (e ▸ hk)
    have hC := qbpP_prod (Aᶜ.erase 7) (F := face a b c d e f g)
      fun k hk ↦ hF k (ne_of_mem_erase hk)
    have hs : slope (evalP (cplBinomial A l)) (face a b c d e f g) =
        -(l * ∏ k ∈ Aᶜ.erase 7, face a b c d e f g k) := by
      rw [slope, qbp_eval_update_not_mem A h7, qbp_eval_update_not_mem A h7]; ring
    refine ⟨by rw [hs, neg_ne_zero]; exact mul_ne_zero hl0 (qbpP_ne hC), ?_⟩
    rw [solve, hs, qbp_eval_update_not_mem A h7, zero_mul, mul_zero, sub_zero, neg_div_neg_eq]
    exact qbpP_div hA (qbpP_mul hl' hC)

/-- The all-twos datum is a pole-avoiding witness for a general binomial with `l² = 1`, for any
Möbius datum whose pole avoids `qbpP`. -/
private theorem qbp_witness (A : Finset (Fin 8)) {l : K} (hl : l ^ 2 = 1) {a c : K}
    (hpole : ∀ x : K, qbpP x → a - c * x ≠ 0) :
    ∃ v, MobiusPoleWitness (evalP (cplBinomial A l)) a c v := by
  have h2 := qbpP_two (K := K)
  have L := qbp_face_pow A hl h2 h2 h2 h2 h2 h2 h2
  have U := qbp_face_pow A hl h2 h2 h2 h2 L.2 L.2 L.2
  refine ⟨⟨2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2⟩, ⟨L.1, L.1, L.1, L.1, U.1, U.1, U.1, U.1⟩, ?_⟩
  intro x hx
  simp only [Initial.poleValues, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl := hx
  all_goals refine hpole _ ?_; first | exact h2 | exact L.2 | exact U.2

/-- The full sign change on one product `E_T`, for a conjugating-type datum. -/
private theorem qbpE_neg {a b c d : K} (hg : a * d + b * c = 0) (hd : d ≠ 0)
    (T : Finset (Fin 8)) (x : Fin 8 → K) :
    (b / d) ^ Tᶜ.card * qbpE (a, b, c, d) T (fun k ↦ -x k) =
      (b / d) ^ T.card * qbpE (a, b, c, d) Tᶜ x := by
  rw [← qbp_prod_ite_const, ← qbp_prod_ite_const, qbpE, qbpE, ← prod_mul_distrib,
    ← prod_mul_distrib]
  refine prod_congr rfl fun k _ ↦ ?_
  by_cases hk : k ∈ T
  · simp only [mem_compl, hk, not_true_eq_false, ite_false, ite_true, one_mul]
    field_simp
    linear_combination (-(x k)) * hg
  · simp only [mem_compl, hk, not_false_eq_true, ite_false, ite_true, one_mul]
    field_simp
    linear_combination (-(x k)) * hg

/-- A conjugating-type pullback of a general binomial with `l² = 1` is sign-homogeneous when
`β^{2|A|} = β^{2|Aᶜ|}`. -/
private theorem qbp_pull_signHom (A : Finset (Fin 8)) {l a b c d : K} (hl : l ^ 2 = 1)
    (hg : a * d + b * c = 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hβ : (b / d) ^ (2 * Aᶜ.card) = (b / d) ^ (2 * A.card)) :
    ∃ ε : K, ε ≠ 0 ∧ ∀ f : Fin 8 → K,
      evalP (cubePull (cplBinomial A l) (fun _ ↦ (a, b, c, d))) (fun j ↦ -f j) =
        ε * evalP (cubePull (cplBinomial A l) (fun _ ↦ (a, b, c, d))) f := by
  have hβ0 : b / d ≠ 0 := div_ne_zero hb hd
  have hl0 : l ≠ 0 := fun h ↦ by rw [h] at hl; norm_num at hl
  have hB : (b / d) ^ A.card ≠ 0 := pow_ne_zero _ hβ0
  have hM : (b / d) ^ Aᶜ.card ≠ 0 := pow_ne_zero _ hβ0
  refine ⟨-l * (b / d) ^ A.card / (b / d) ^ Aᶜ.card,
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hl0) hB) hM, fun f ↦ ?_⟩
  rw [qbp_evalP_pull, qbp_evalP_pull]
  have h1 := qbpE_neg hg hd A f
  have h2 := qbpE_neg hg hd Aᶜ f
  rw [compl_compl] at h2
  have hβ' : ((b / d) ^ Aᶜ.card) ^ 2 = ((b / d) ^ A.card) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm _ 2, mul_comm _ 2]; exact hβ
  generalize (b / d) ^ A.card = B at *
  generalize (b / d) ^ Aᶜ.card = M at *
  generalize qbpE (a, b, c, d) A (fun k ↦ -f k) = X at *
  generalize qbpE (a, b, c, d) Aᶜ (fun k ↦ -f k) = Y at *
  generalize qbpE (a, b, c, d) A f = U at *
  generalize qbpE (a, b, c, d) Aᶜ f = V at *
  have hY0 : B * (M * Y - B * U) = 0 := by linear_combination M * h2 + U * hβ'
  have hY : M * Y = B * U := sub_eq_zero.mp ((mul_eq_zero.mp hY0).resolve_left hB)
  rw [div_mul_eq_mul_div, eq_div_iff hM]
  linear_combination h1 - l * hY - B * V * hl

/-- A nonzero scalar is one declared step. -/
private theorem qbp_step_C_mul {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {m : K}
    (hm : m ≠ 0) : U0DeclStep (evalP P) (evalP (C m * P)) := by
  have hP' : PolyMA (C m * P) := fun v ↦ (degreeOf_C_mul_le P v m).trans (hP v)
  refine ⟨multiAffine_evalP hP, multiAffine_evalP hP', Or.inl ⟨m, hm, ?_⟩⟩
  funext f
  simp [evalP]

/-- **Half of the flip chain**: through the datum `(1, δ, -1/δ, 1)` (with `δ^{2k} = -1`), the
twist and back, `C_{A,l} ∼ C_{A ∆ O, μ}` with `μ = l δ^{2|Aᶜ∩O|} / δ^{2|A∩O|}`, when `l² = μ² = 1`
and `δ^{2|Aᶜ|} = δ^{2|A|}`. -/
private theorem qbp_half (A : Finset (Fin 8)) {l δ μ : K} {k : ℕ} (hl : l ^ 2 = 1)
    (hδ : δ ^ (2 * k) = -1) (hβ : δ ^ (2 * Aᶜ.card) = δ ^ (2 * A.card))
    (hμ : l * δ ^ (2 * (Aᶜ ∩ {1, 2, 3, 7}).card) / δ ^ (2 * (A ∩ {1, 2, 3, 7}).card) = μ)
    (hμ2 : μ ^ 2 = 1) :
    U0DeclEquiv (evalP (cplBinomial A l)) (evalP (cplBinomial (symmDiff A {1, 2, 3, 7}) μ)) := by
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num at hδ
    · rw [zero_pow (by omega)] at hδ; norm_num at hδ
  have hg : gdet ((1 : K), δ, -1 / δ, (1 : K)) ≠ 0 := by
    simp only [gdet]; field_simp; norm_num
  have hconj : (1 : K) * 1 + δ * (-1 / δ) = 0 := by field_simp; ring
  have s1 := u0DeclStep_cubePull_const (qbp_polyMA_cpl A l) hg
    (qbp_witness A hl (qbp_pole hδ))
  have s4 := u0DeclStep_cubePull_const (qbp_polyMA_cpl (symmDiff A {1, 2, 3, 7}) μ) hg
    (qbp_witness _ hμ2 (qbp_pole hδ))
  have htw := twist_evalP_cubePull_cplBinomial A l hconj hδ0 one_ne_zero
  rw [div_one, hμ] at htw
  obtain ⟨ε, hε, hsign⟩ := qbp_pull_signHom A hl hconj hδ0 one_ne_zero (by rw [div_one]; exact hβ)
  set s : K := δ ^ (2 * (A ∩ {1, 2, 3, 7}).card) / δ ^ 4
  have hs : s ≠ 0 := div_ne_zero (pow_ne_zero _ hδ0) (pow_ne_zero _ hδ0)
  have hMA : PolyMA (C s * cubePull (cplBinomial (symmDiff A {1, 2, 3, 7}) μ)
      (fun _ ↦ ((1 : K), δ, -1 / δ, (1 : K)))) := by
    rw [← cubePull_C_mul]; exact polyMA_cubePull _ _
  have s2 : U0DeclStep (evalP (cubePull (cplBinomial A l) (fun _ ↦ ((1 : K), δ, -1 / δ, (1 : K)))))
      (evalP (C s * cubePull (cplBinomial (symmDiff A {1, 2, 3, 7}) μ)
        (fun _ ↦ ((1 : K), δ, -1 / δ, (1 : K))))) :=
    ⟨multiAffine_evalP (polyMA_cubePull _ _), multiAffine_evalP hMA,
      Or.inr (Or.inr (Or.inr ⟨htw.symm, ε, hε, hsign⟩))⟩
  have s3 := qbp_step_C_mul (polyMA_cubePull (cplBinomial (symmDiff A {1, 2, 3, 7}) μ)
    (fun _ ↦ ((1 : K), δ, -1 / δ, (1 : K)))) hs
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ s1)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ s2)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ s3))
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ s4))))

private theorem qbp_neg_one_pow_eq {m n : ℕ} (he : Even (m + n)) :
    (-1 : K) ^ m = (-1 : K) ^ n := by
  rcases Nat.even_or_odd m with hm | hm
  · have hn : Even n := (Nat.even_add.mp he).mp hm
    rw [hm.neg_one_pow, hn.neg_one_pow]
  · have hn : Odd n := by
      rcases Nat.even_or_odd n with hn | hn
      · exact absurd ((Nat.even_add.mp he).mpr hn) (Nat.not_even_iff_odd.mpr hm)
      · exact hn
    rw [hm.neg_one_pow, hn.neg_one_pow]

/-- **Sign flip off the even type** (characteristic zero, `κ² = 1`, `|S_i ∩ O| ≠ 2`, and a root
`β⁸ = -1` in `K`): `B_{i,κ} ∼ B_{i,-κ}`, through the data `(1, γ, -1/γ, 1)` with `γ ∈ {β, β²}`
and `(1, β⁴, -1/β⁴, 1)`, the checkerboard twist and scalars. The witness uses all eleven initial
values equal to `2`. Project-local; O2-E (b2), complementary quartic binomial ansatz at `κ = ±1`
only; not the full-support quartic stratum, not O2, no BHCC. -/
theorem u0DeclEquiv_binomialPoly_flip {i : Fin 35} {κ : K} (hκ : κ ^ 2 = 1)
    (hS : (support i ∩ {1, 2, 3, 7}).card ≠ 2) (hβ : ∃ β : K, β ^ 8 = -1) :
    U0DeclEquiv (evalP (binomialPoly i κ)) (evalP (binomialPoly i (-κ))) := by
  obtain ⟨β, hβ8⟩ := hβ
  rw [binomialPoly_eq_cplBinomial, binomialPoly_eq_cplBinomial]
  set S := support i with hSdef
  have hS4 : S.card = 4 := (support_complement i).1
  have hSc4 : Sᶜ.card = 4 := by
    have := card_add_card_compl S; rw [Fintype.card_fin] at this; omega
  have hpq := card_inter_odd_add_compl S
  have h7 : (7 : Fin 8) ∈ S ∩ {1, 2, 3, 7} :=
    mem_inter.mpr ⟨(support_complement i).2.1, by decide⟩
  have hp0 : (S ∩ {1, 2, 3, 7}).card ≠ 0 := fun h ↦ by
    rw [card_eq_zero] at h; rw [h] at h7; simp at h7
  have hκ' : (-κ) ^ 2 = 1 := by rw [neg_sq]; exact hκ
  have hβ0 : β ≠ 0 := by rintro rfl; norm_num at hβ8
  -- first half: `C_{S,κ} ∼ C_{S ∆ O, -κ}`
  have first : U0DeclEquiv (evalP (cplBinomial S κ))
      (evalP (cplBinomial (symmDiff S {1, 2, 3, 7}) (-κ))) := by
    have hβc : ∀ δ : K, δ ^ (2 * Sᶜ.card) = δ ^ (2 * S.card) := fun δ ↦ by rw [hS4, hSc4]
    set p := (S ∩ {1, 2, 3, 7}).card
    set q := (Sᶜ ∩ {1, 2, 3, 7}).card
    have hp4 : p ≤ 4 := by omega
    by_cases h4 : p = 4
    · have hq : q = 0 := by omega
      refine qbp_half S hκ (k := 4) hβ8 (hβc β) ?_ hκ'
      change κ * β ^ (2 * q) / β ^ (2 * p) = -κ
      rw [hq, h4]
      field_simp
      linear_combination κ * hβ8
    · have hδ : (β ^ 2) ^ (2 * 2) = -1 := by rw [← pow_mul]; exact hβ8
      refine qbp_half S hκ hδ (hβc _) ?_ hκ'
      have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero _ hβ0
      have hp13 : p = 1 ∨ p = 3 := by omega
      change κ * (β ^ 2) ^ (2 * q) / (β ^ 2) ^ (2 * p) = -κ
      rcases hp13 with h1 | h3
      · rw [h1, show q = 3 by omega]
        field_simp
        linear_combination (κ * β ^ 4) * hβ8
      · rw [h3, show q = 1 by omega]
        field_simp
        linear_combination (κ * β ^ 4) * hβ8
  -- second half: `C_{S ∆ O, -κ} ∼ C_{S, -κ}` through `δ = β⁴`, `δ² = -1`
  have second : U0DeclEquiv (evalP (cplBinomial (symmDiff S {1, 2, 3, 7}) (-κ)))
      (evalP (cplBinomial S (-κ))) := by
    have hi : (β ^ 4) ^ (2 * 1) = -1 := by rw [← pow_mul]; exact hβ8
    have hi2 : (β ^ 4) ^ 2 = -1 := by rw [← pow_mul]; exact hβ8
    have hpow : ∀ n : ℕ, (β ^ 4) ^ (2 * n) = (-1) ^ n := fun n ↦ by rw [pow_mul, hi2]
    set T := symmDiff S {1, 2, 3, 7}
    have hT := card_add_card_compl T
    rw [Fintype.card_fin] at hT
    have hTO := card_inter_odd_add_compl T
    have h := qbp_half T hκ' hi (μ := -κ)
      (by rw [hpow, hpow]
          exact qbp_neg_one_pow_eq (by rw [add_comm, hT]; decide))
      (by rw [hpow, hpow, qbp_neg_one_pow_eq (m := (Tᶜ ∩ {1, 2, 3, 7}).card)
            (n := (T ∩ {1, 2, 3, 7}).card) (by rw [add_comm, hTO]; decide)]
          field_simp)
      hκ'
    rwa [symmDiff_symmDiff_cancel_right] at h
  exact Relation.EqvGen.trans _ _ _ first second

end Flip

/-! ### The classification iff at `κ = ±1` -/

section PmIff

private theorem qbp_rho_idx : ∀ i : Fin 35, ∃ j : Fin 35,
    support j = (support i).image (Symmetry.gen 2) := by
  decide

/-- The reversal is one declared step between general binomials. -/
private theorem qbp_u0_rho (A : Finset (Fin 8)) (l : K) :
    U0DeclEquiv (evalP (cplBinomial A l)) (evalP (cplBinomial (A.image (Symmetry.gen 2)) l)) :=
  Relation.EqvGen.rel _ _ ⟨multiAffine_evalP (qbp_polyMA_cpl A l),
    multiAffine_evalP (qbp_polyMA_cpl _ l),
    Or.inr (Or.inr (Or.inl (by rw [evalP_rename_gen_two, rename_rho_cplBinomial])))⟩

/-- `|Sᶜ ∆ O| = 2 |S ∩ O|` when `|S| = 4`. -/
private theorem qbp_card_compl_odd {S : Finset (Fin 8)} (hS : S.card = 4) :
    (symmDiff Sᶜ {1, 2, 3, 7}).card = 2 * (S ∩ {1, 2, 3, 7}).card := by
  have e : symmDiff Sᶜ {1, 2, 3, 7} = (Sᶜ \ {1, 2, 3, 7}) ∪ (S ∩ {1, 2, 3, 7}) := by
    ext x; simp only [mem_symmDiff, mem_union, mem_sdiff, mem_inter, mem_compl]; tauto
  have hd : Disjoint (Sᶜ \ {1, 2, 3, 7}) (S ∩ {1, 2, 3, 7}) :=
    disjoint_left.mpr fun x hx hx' ↦ (mem_compl.mp (mem_sdiff.mp hx).1) (mem_inter.mp hx').1
  have h1 := card_inter_add_card_sdiff Sᶜ {1, 2, 3, 7}
  have h2 := card_inter_odd_add_compl S
  have h3 := card_add_card_compl S
  rw [Fintype.card_fin] at h3
  rw [e, card_union_of_disjoint hd]
  omega

private theorem qbp_card_rho_odd (S : Finset (Fin 8)) :
    (S.image (Symmetry.gen 2) ∩ {1, 2, 3, 7}).card = (S ∩ {1, 2, 3, 7}).card := by
  have h := image_inter S {1, 2, 3, 7} (Symmetry.gen 2).injective
  rw [qbp_image_odd] at h
  rw [← h, card_image_of_injective _ (Symmetry.gen 2).injective]

/-- **Quartic binomials at `κ = ±1` modulo the declared relation** (characteristic zero, a root
`β⁸ = -1` in `K`, `κ² = 1`, `κ' ≠ 0`): `B_{i,κ} ∼ B_{j,κ'}` iff `κ'² = 1`, `S_j ∈ Π(S_i)`, and
`κ' = κ` when `|S_i ∩ O| = 2`. Project-local; O2-E (b2), complementary quartic binomial ansatz at
`κ = ±1` only; not the full-support quartic stratum, not O2, no BHCC. -/
theorem u0DeclEquiv_binomialPoly_pm_iff [CharZero K] (hβ : ∃ β : K, β ^ 8 = -1) {i j : Fin 35}
    {κ κ' : K} (hκ : κ ^ 2 = 1) (hκ' : κ' ≠ 0) :
    U0DeclEquiv (evalP (binomialPoly i κ)) (evalP (binomialPoly j κ')) ↔
      κ' ^ 2 = 1 ∧ support j ∈ pairOrbit (support i) ∧
        ((support i ∩ {1, 2, 3, 7}).card = 2 → κ' = κ) := by
  refine ⟨u0DeclEquiv_binomialPoly_pm_imp hκ hκ', ?_⟩
  rintro ⟨hκ'2, hj, hev⟩
  have hsgn : U0DeclEquiv (evalP (cplBinomial (support i) κ))
      (evalP (cplBinomial (support i) κ')) := by
    by_cases e : κ' = κ
    · rw [e]; exact Relation.EqvGen.refl _
    have h0 : (κ' - κ) * (κ' + κ) = 0 := by linear_combination hκ'2 - hκ
    have hm : κ' = -κ := by
      linear_combination (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr e)
    have hp : (support i ∩ {1, 2, 3, 7}).card ≠ 2 := fun h ↦ e (hev h)
    have := u0DeclEquiv_binomialPoly_flip hκ hp hβ
    rwa [binomialPoly_eq_cplBinomial, binomialPoly_eq_cplBinomial, ← hm] at this
  have h7i := (support_complement i).2.1
  have h7j := (support_complement j).2.1
  have h4i := (support_complement i).1
  have h4j := (support_complement j).1
  have h7ρ : (7 : Fin 8) ∈ (support i).image (Symmetry.gen 2) := mem_image.mpr ⟨7, h7i, rfl⟩
  have hρ4 : ((support i).image (Symmetry.gen 2)).card = 4 := by
    rw [card_image_of_injective _ (Symmetry.gen 2).injective]; exact h4i
  have hmerge := fun (j' : Fin 35) (h' : support j' = symmDiff (support i)ᶜ {1, 2, 3, 7}) ↦
    u0DeclEquiv_binomialPoly_merge (i := i) (j := j') hκ
      (by rw [(support_complement i).2.2]; exact h')
  rw [binomialPoly_eq_cplBinomial, binomialPoly_eq_cplBinomial]
  simp only [pairOrbit, mem_insert, mem_singleton] at hj
  rcases hj with h | h | h | h | h | h | h | h
  · rw [h]; exact hsgn
  · rw [h]; exact Relation.EqvGen.trans _ _ _ hsgn (qbp_u0_rho _ _)
  · rw [h, mem_compl] at h7j; exact absurd h7i h7j
  · rw [h, mem_compl] at h7j; exact absurd h7ρ h7j
  · rw [h, mem_symmDiff] at h7j; simp [h7i] at h7j
  · rw [h, mem_symmDiff] at h7j; simp [h7ρ] at h7j
  · have hp : (support i ∩ {1, 2, 3, 7}).card = 2 := by
      have := qbp_card_compl_odd h4i; rw [← h, h4j] at this; omega
    rw [hev hp]
    have := hmerge j h
    rwa [binomialPoly_eq_cplBinomial, binomialPoly_eq_cplBinomial] at this
  · have hp : (support i ∩ {1, 2, 3, 7}).card = 2 := by
      have := qbp_card_compl_odd hρ4; rw [← h, h4j, qbp_card_rho_odd] at this; omega
    rw [hev hp]
    obtain ⟨j₂, hj₂⟩ := qbp_rho_idx j
    have hj₂' : support j₂ = symmDiff (support i)ᶜ {1, 2, 3, 7} := by
      rw [hj₂, h, qbp_image_symmDiff, ← qbp_image_compl, qbp_image_image]
    have h1 := hmerge j₂ hj₂'
    rw [binomialPoly_eq_cplBinomial, binomialPoly_eq_cplBinomial] at h1
    have h2 := qbp_u0_rho (support j₂) κ
    have e : (support j₂).image (Symmetry.gen 2) = support j := by
      rw [hj₂, qbp_image_image]
    rw [e] at h2
    exact Relation.EqvGen.trans _ _ _ h1 h2

/-- The pair-orbit class of a GA index: `4, 9, 22, 33 ↦ 0`, `7, 29 ↦ 1`, `15 ↦ 2`. -/
def gaPmClass (i : Fin 35) : ℕ :=
  if i = 7 ∨ i = 29 then 1 else if i = 15 then 2 else 0

private theorem qbp_ga_orbit : ∀ i ∈ agreeingIndices, ∀ j ∈ agreeingIndices,
    (support j ∈ pairOrbit (support i) ↔ gaPmClass i = gaPmClass j) := by
  decide

private theorem qbp_ga_even : ∀ i ∈ agreeingIndices,
    ((support i ∩ {1, 2, 3, 7}).card = 2 ↔ i ≠ 15) := by
  decide

/-- **GA binomials at `κ = ±1`** (characteristic zero, a root `β⁸ = -1` in `K`, `κ² = κ'² = 1`):
for `i, j ∈ {4, 7, 9, 15, 22, 29, 33}`, `equation i κ ∼ equation j κ'` iff `gaPmClass i =
gaPmClass j` and (`κ' = κ` or `i = 15`). So the fourteen GA pairs form five classes. Project-local;
O2-E (b2), complementary quartic binomial ansatz at `κ = ±1` only; not O2, no BHCC. -/
theorem u0DeclEquiv_agreeing_pm_iff [CharZero K] (hβ : ∃ β : K, β ^ 8 = -1) {κ κ' : K}
    (hκ : κ ^ 2 = 1) (hκ' : κ' ^ 2 = 1) {i j : Fin 35} (hi : i ∈ agreeingIndices)
    (hj : j ∈ agreeingIndices) :
    U0DeclEquiv (equation i κ) (equation j κ') ↔
      gaPmClass i = gaPmClass j ∧ (κ' = κ ∨ i = 15) := by
  have hκ'0 : κ' ≠ 0 := fun h ↦ by rw [h] at hκ'; norm_num at hκ'
  rw [← evalP_binomialPoly, ← evalP_binomialPoly, u0DeclEquiv_binomialPoly_pm_iff hβ hκ hκ'0,
    qbp_ga_orbit i hi j hj, qbp_ga_even i hi]
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨h1, ?_⟩
    by_cases h : i = 15
    · exact Or.inr h
    · exact Or.inl (h2 h)
  · rintro ⟨h1, h2⟩
    exact ⟨hκ', h1, fun h ↦ h2.resolve_right h⟩

end PmIff

end

end IntegrableSystems.CubeType.QuarticBinomials
