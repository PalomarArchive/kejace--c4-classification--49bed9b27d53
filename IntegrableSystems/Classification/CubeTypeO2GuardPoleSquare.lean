module

public import IntegrableSystems.Classification.CubeTypeO2SepAssembly

/-!
# Pole-richness of the square-kernel guarded sources

Notes `docs/conjectures/o2-mixed-content-cover.md` §17; blueprint `thm:o2m_quotient_assembly`.

For a kernel `R` on a principal square `U_u = {k, p, q, 7}` (`u = 1, 2, 3`; `k` an initial slot,
`p, q` solved slots of the upper face `0`) and `s ∈ K`, the top certificate is the doubly cleared
polynomial `sqCert` of `R_s = R(X₇ = s)` on the upper face `0`: at regular data it equals the two
lower slopes times `R_s(upper face)` (`eval_sqCert`). It is nonzero by a **double graph
argument** (`sqCert_ne_zero`):

1. if it vanished, then, realising the lower face solving `p` by arbitrary slot values, the
   polynomial `D_q · (cleared R_s with X_p ↦ X₇)` would vanish on the graph of `R`, hence be
   divisible by `R` (`dvd_of_graph_vanish'`, affine in `X₇` only); it misses a variable of `R`
   (a private coordinate of that lower face), so the cleared factor vanishes;
2. then `R_s(X_k ↦ X_m, X_p ↦ y₀, X_q ↦ X₇)` vanishes on the graph of `R` (realising the lower
   face solving `q`), misses another variable of `R`, and vanishes; so `R_s = 0`, impossible.

The slot tables are checked by `decide` (`SqTables`, `sqTables_one/two/three`).

* **`poleRich_guardedAt_square`**: every guarded source with a square kernel is pole-rich.
* **`squarePoleRich`**, **`nonVertexPoleRich`**: the named inputs of `CubeTypeO2GuardPoleEdge` and
  `CubeTypeO2GuardQuotient` are theorems (algebraically closed, characteristic `0`).

Not claimed: O2, BHCC.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2GuardPoleSquare

open Function Finset MvPolynomial
open MixedContentCover MixedContentGuard MixedSectorInvariant MixedTwistedOrbit MixedTwistedPole
  MixedSquareGuard O2MainConditional O2GuardQuotient O2GuardPoleEdge O2SepAssembly O2SepIrr

noncomputable section

variable {K : Type*} [Field K]

theorem eval_aeval_gen {σ τ : Type*} (z : τ → K) (φ : σ → MvPolynomial τ K)
    (Q : MvPolynomial σ K) : eval z (aeval φ Q) = eval (fun s ↦ eval z (φ s)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, algebraMap_eq, eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp => simp only [map_mul, hp, aeval_X, eval_X]

theorem eval_congr_vars' {σ : Type*} {A : MvPolynomial σ K} {f g : σ → K}
    (h : ∀ s ∈ A.vars, f s = g s) : eval f A = eval g A :=
  hom_congr_vars (RingHom.ext fun c ↦ by simp) (fun s hs _ ↦ by simpa using h s hs) rfl

/-! ## The graph lemma, affine in `X₇` only -/

/-- **Graph lemma, affine in `X₇` only.** -/
theorem dvd_of_graph_vanish' [Infinite K] {R A : MvPolynomial (Fin 8) K} (hR : Irreducible R)
    (hRMA : PolyMA R)
    (hA : ∀ x : Fin 8 → K, eval x A =
      eval (update x 7 0) A + x 7 * (eval (update x 7 1) A - eval (update x 7 0) A))
    (hex : ∃ x, slope (evalP R) x ≠ 0)
    (hvan : ∀ x, slope (evalP R) x ≠ 0 → eval (update x 7 (solve (evalP R) x)) A = 0) :
    R ∣ A := by
  have hMR := multiAffine_evalP hRMA
  have affR : ∀ x, evalP R x = evalP R (update x 7 0) + x 7 * slope (evalP R) x := fun x ↦ by
    have h := hMR x 7 (x 7)
    rw [update_eq_self] at h
    rw [h, slope]
  have affA : ∀ x, evalP A x = evalP A (update x 7 0) + x 7 * slope (evalP A) x := fun x ↦ by
    rw [slope]; exact hA x
  set r := A * slope7P R - slope7P A * R with hrdef
  have hr : ∀ x, eval x r = evalP A (update x 7 0) * slope (evalP R) x -
      slope (evalP A) x * evalP R (update x 7 0) := fun x ↦ by
    simp only [hrdef, map_sub, map_mul, eval_slope7P]
    rw [show eval x A = evalP A x from rfl, show eval x R = evalP R x from rfl, affA x, affR x]
    ring
  have hzero : ∀ x, eval x (r * slope7P R) = eval x 0 := fun x ↦ by
    rw [map_mul, eval_slope7P, map_zero]
    by_cases hs : slope (evalP R) x = 0
    · rw [hs, mul_zero]
    set y := solve (evalP R) x
    have h1 : evalP R (update x 7 y) = 0 := (solve_spec hMR x hs y).mpr rfl
    have h2 := hvan x hs
    have e : eval x r = eval (update x 7 y) r := by
      rw [hr, hr, slope_update, slope_update, update_idem]
    have h3 : eval (update x 7 y) r = evalP A (update x 7 y) * slope (evalP R) (update x 7 y) -
        slope (evalP A) (update x 7 y) * evalP R (update x 7 y) := by
      simp only [hrdef, map_sub, map_mul, eval_slope7P]; rfl
    rw [e, h3, h1]
    change (eval (update x 7 y) A * _ - _ * 0) * _ = 0
    rw [h2]; ring
  have hr0 : r * slope7P R = 0 := MvPolynomial.funext hzero
  have hS0 : slope7P R ≠ 0 := by
    obtain ⟨x, hx⟩ := hex
    intro h
    apply hx
    rw [← eval_slope7P, h, map_zero]
  have hr' : r = 0 := (mul_eq_zero.mp hr0).resolve_right hS0
  have hdiv : R ∣ A * slope7P R := ⟨slope7P A, by
    rw [hrdef, sub_eq_zero] at hr'; rw [hr']; ring⟩
  rcases hR.prime.dvd_or_dvd hdiv with h | h
  · exact h
  exfalso
  obtain ⟨s, hs⟩ := h
  obtain ⟨x, hx⟩ := hex
  set y := solve (evalP R) x
  have h1 : evalP R (update x 7 y) = 0 := (solve_spec hMR x hx y).mpr rfl
  have := congrArg (MvPolynomial.eval (update x 7 y)) hs
  rw [eval_slope7P, slope_update, map_mul] at this
  apply hx
  rw [this, show eval (update x 7 y) R = evalP R (update x 7 y) from rfl, h1, zero_mul]

/-- A polynomial missing a variable of `R` and divisible by `R` is zero. -/
theorem eq_zero_of_dvd_of_notMem {R B : MvPolynomial (Fin 8) K} {m : Fin 8} (hm : m ∈ R.vars)
    (hB : m ∉ B.vars) (hd : R ∣ B) : B = 0 := by
  by_contra h0
  have h1 := IntegrableSystems.CubeType.degreeOf_le_of_dvd hd h0 m
  have h2 : B.degreeOf m = 0 := by
    by_contra h; exact hB (mem_vars_iff_degreeOf_ne_zero.mpr h)
  exact (mem_vars_iff_degreeOf_ne_zero.mp hm) (by omega)

/-! ## `R(X₇ = s)` -/

theorem multiAffine_sub7 {R : MvPolynomial (Fin 8) K} (hRMA : PolyMA R) (s : K) :
    MultiAffine (evalP (aeval (sub7 s) R)) := by
  have hM := multiAffine_evalP hRMA
  have e : ∀ x, evalP (aeval (sub7 s) R) x = evalP R (update x 7 s) := fun x ↦ eval_sub7 x s R
  intro f v y
  simp only [e]
  by_cases hv : v = 7
  · subst hv; simp only [update_idem]; ring
  · rw [update_comm hv, update_comm hv, update_comm hv]
    exact hM _ v y

theorem vars_sub7_subset (R : MvPolynomial (Fin 8) K) (s : K) :
    (aeval (sub7 s) R).vars ⊆ R.vars.erase 7 := by
  classical
  intro v hv
  rw [aeval_eq_bind₁] at hv
  obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp (vars_bind₁ _ _ hv)
  by_cases h7 : t = 7
  · simp [sub7, h7] at hvt
  · simp only [sub7, h7, ite_false, vars_X, mem_singleton] at hvt
    subst hvt
    exact mem_erase.mpr ⟨h7, ht⟩

/-! ## Slot tables -/

/-- The image of lower face `j` in the eleven coordinates. -/
def lowImg (j : Fin 4) : Finset (Fin 11) := (univ.filter fun t : Fin 8 ↦ t ≠ 7).image (lowF j)

theorem lowF_kapL : ∀ (j : Fin 4) (c : Fin 11), c ∈ lowImg j → lowF j (kapL j c) = c := by
  decide

theorem kapL_ne_seven : ∀ (j : Fin 4) (c : Fin 11), kapL j c ≠ 7 := by decide

theorem lowF_mem_lowImg (j : Fin 4) (t : Fin 8) (ht : t ≠ 7) : lowF j t ∈ lowImg j :=
  mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩, rfl⟩

/-- The table data of a square kernel on the upper face `0`. -/
structure SqTables (k p q : Fin 8) (mp mq : Fin 8) : Prop where
  k4 : (k : ℕ) < 4
  p4 : 4 ≤ (p : ℕ)
  q4 : 4 ≤ (q : ℕ)
  p7 : p ≠ 7
  q7 : q ≠ 7
  k7 : k ≠ 7
  pq : p ≠ q
  kp : k ≠ p
  kq : k ≠ q
  mp_mem : mp = k ∨ mp = p ∨ mp = q
  mq_mem : mq = k ∨ mq = p ∨ mq = q
  /-- the private slot of the lower face solving `p` is not used elsewhere -/
  mp_free : ∀ t, (t = k ∨ t = p ∨ t = q) →
    lowF (upLowF 0 q) t ∈ lowImg (upLowF 0 p) → kapL (upLowF 0 p) (lowF (upLowF 0 q) t) ≠ mp
  mp_free_k : upF 0 k ∈ lowImg (upLowF 0 p) → kapL (upLowF 0 p) (upF 0 k) ≠ mp
  /-- the step-2 slot of the initial slot is not `mq` -/
  mq_ne : kapL (upLowF 0 q) (upF 0 k) ≠ mq

theorem sqTables_one : SqTables 1 4 5 5 1 := by
  constructor <;> decide

theorem sqTables_two : SqTables 2 4 6 2 2 := by
  constructor <;> decide

theorem sqTables_three : SqTables 3 5 6 6 3 := by
  constructor <;> decide

/-! ## Faces with two prescribed slots -/

/-- The slot vector with `p ↦ a`, `q ↦ b` and `w` elsewhere. -/
def Hf (p q : Fin 8) (w : Fin 8 → K) (a b : K) : Fin 8 → K :=
  fun t ↦ if t = p then a else if t = q then b else w t

theorem Hf_p (p q : Fin 8) (w : Fin 8 → K) (a b : K) :
    Hf p q w a b = update (Hf p q w 0 b) p a := by
  funext t; by_cases h : t = p
  · subst h; simp [Hf]
  · simp [Hf, h, update_of_ne h]

theorem Hf_q {p q : Fin 8} (hpq : p ≠ q) (w : Fin 8 → K) (a b : K) :
    Hf p q w a b = update (Hf p q w a 0) q b := by
  funext t; by_cases h : t = q
  · subst h; simp [Hf, Ne.symm hpq]
  · simp [Hf, h, update_of_ne h]

theorem affine_p {F : (Fin 8 → K) → K} (hF : MultiAffine F) (p q : Fin 8) (w : Fin 8 → K)
    (a b : K) : F (Hf p q w a b) = F (Hf p q w 0 b) + a * (F (Hf p q w 1 b) - F (Hf p q w 0 b)) := by
  have h := hF (Hf p q w 0 b) p a
  rw [← Hf_p] at h
  rw [h, ← Hf_p, ← Hf_p]

theorem affine_q {F : (Fin 8 → K) → K} (hF : MultiAffine F) {p q : Fin 8} (hpq : p ≠ q)
    (w : Fin 8 → K) (a b : K) :
    F (Hf p q w a b) = F (Hf p q w a 0) + b * (F (Hf p q w a 1) - F (Hf p q w a 0)) := by
  have h := hF (Hf p q w a 0) q b
  rw [← Hf_q hpq] at h
  rw [h, ← Hf_q hpq, ← Hf_q hpq]

/-- The cleared value: `(N + D) f(0) − N f(1) = D f(−N/D)` for `f` affine. -/
theorem clear_one {f : K → K} (hf : ∀ b, f b = f 0 + b * (f 1 - f 0)) {N D : K} (hD : D ≠ 0) :
    (N + D) * f 0 - N * f 1 = D * f (-N / D) := by
  rw [hf (-N / D)]
  field_simp
  ring

/-! ## The doubly cleared certificate -/

/-- Lower face `j` of `R` with `X₇ ↦ c`, in the eleven coordinates. -/
def Ls (R : MvPolynomial (Fin 8) K) (j : Fin 4) (c : K) : MvPolynomial (Fin 11) K :=
  aeval (lowSub j c) R

/-- Upper face `0` with `p ↦ a`, `q ↦ b`, in the eleven coordinates. -/
def Vs (p q : Fin 8) (a b : K) : Fin 8 → MvPolynomial (Fin 11) K :=
  fun t ↦ if t = p then C a else if t = q then C b else X (upF 0 t)

theorem eval_Vs (z : Fin 11 → K) (p q : Fin 8) (a b : K) (Q : MvPolynomial (Fin 8) K) :
    eval z (aeval (Vs p q a b) Q) = evalP Q (Hf p q (fun t ↦ z (upF 0 t)) a b) := by
  rw [eval_aeval_gen, evalP]
  have e : (fun s ↦ eval z (Vs p q a b s)) = Hf p q (fun t ↦ z (upF 0 t)) a b := by
    funext t
    simp only [Vs, Hf]
    split_ifs <;> simp
  rw [e]

/-- **The square certificate**: `R_s` on the upper face `0`, both solved slots cleared. -/
def sqCert (p q : Fin 8) (R : MvPolynomial (Fin 8) K) (s : K) : MvPolynomial (Fin 11) K :=
  Ls R (upLowF 0 p) 1 * Ls R (upLowF 0 q) 1 * aeval (Vs p q 0 0) (aeval (sub7 s) R) -
    Ls R (upLowF 0 p) 0 * Ls R (upLowF 0 q) 1 * aeval (Vs p q 1 0) (aeval (sub7 s) R) -
    Ls R (upLowF 0 p) 1 * Ls R (upLowF 0 q) 0 * aeval (Vs p q 0 1) (aeval (sub7 s) R) +
    Ls R (upLowF 0 p) 0 * Ls R (upLowF 0 q) 0 * aeval (Vs p q 1 1) (aeval (sub7 s) R)

theorem slope_eq_Ls (R : MvPolynomial (Fin 8) K) (z : Fin 11 → K) (j : Fin 4) :
    slope (evalP R) ((initialOfCoords z).lowerFace j) = eval z (Ls R j 1) - eval z (Ls R j 0) := by
  rw [slope, Ls, Ls, eval_lowSub, eval_lowSub]

theorem solve_eq_Ls (R : MvPolynomial (Fin 8) K) (z : Fin 11 → K) (j : Fin 4) :
    solve (evalP R) ((initialOfCoords z).lowerFace j) =
      -eval z (Ls R j 0) / slope (evalP R) ((initialOfCoords z).lowerFace j) := by
  rw [solve, Ls, eval_lowSub]

/-- **Evaluation of the certificate** at data with nonzero lower slopes. -/
theorem eval_sqCert {p q : Fin 8} (hpq : p ≠ q) {R : MvPolynomial (Fin 8) K} (hRMA : PolyMA R)
    (s : K) (z : Fin 11 → K)
    (hDp : slope (evalP R) ((initialOfCoords z).lowerFace (upLowF 0 p)) ≠ 0)
    (hDq : slope (evalP R) ((initialOfCoords z).lowerFace (upLowF 0 q)) ≠ 0) :
    eval z (sqCert p q R s) =
      slope (evalP R) ((initialOfCoords z).lowerFace (upLowF 0 p)) *
      slope (evalP R) ((initialOfCoords z).lowerFace (upLowF 0 q)) *
      evalP (aeval (sub7 s) R) (Hf p q (fun t ↦ z (upF 0 t))
        (solve (evalP R) ((initialOfCoords z).lowerFace (upLowF 0 p)))
        (solve (evalP R) ((initialOfCoords z).lowerFace (upLowF 0 q)))) := by
  have hF := multiAffine_sub7 hRMA s
  set F := evalP (aeval (sub7 s) R)
  set w : Fin 8 → K := fun t ↦ z (upF 0 t)
  rw [solve_eq_Ls, solve_eq_Ls]
  rw [slope_eq_Ls] at hDp hDq ⊢
  rw [slope_eq_Ls]
  set Np := eval z (Ls R (upLowF 0 p) 0)
  set Nq := eval z (Ls R (upLowF 0 q) 0)
  set Mp := eval z (Ls R (upLowF 0 p) 1)
  set Mq := eval z (Ls R (upLowF 0 q) 1)
  simp only [sqCert, map_add, map_sub, map_mul, eval_Vs]
  change Mp * Mq * F (Hf p q w 0 0) - Np * Mq * F (Hf p q w 1 0) - Mp * Nq * F (Hf p q w 0 1) +
    Np * Nq * F (Hf p q w 1 1) = _
  rw [affine_p hF p q w (-Np / (Mp - Np)) (-Nq / (Mq - Nq)), affine_q hF hpq w 0 (-Nq / (Mq - Nq)),
    affine_q hF hpq w 1 (-Nq / (Mq - Nq))]
  have hp' : Mp - Np ≠ 0 := hDp
  have hq' : Mq - Nq ≠ 0 := hDq
  field_simp
  ring

/-! ## Realising a lower face by slot values -/

/-- Coordinates realising lower face `j` by `x`, and `ζ` elsewhere. -/
def zx (j : Fin 4) (ζ : Fin 11 → K) (x : Fin 8 → K) : Fin 11 → K :=
  fun c ↦ if c ∈ lowImg j then x (kapL j c) else ζ c

/-- The same as a substitution. -/
def psi (j : Fin 4) (ζ : Fin 11 → K) : Fin 11 → MvPolynomial (Fin 8) K :=
  fun c ↦ if c ∈ lowImg j then X (kapL j c) else C (ζ c)

theorem eval_aeval_psi (j : Fin 4) (ζ : Fin 11 → K) (x : Fin 8 → K) (Q : MvPolynomial (Fin 11) K) :
    eval x (aeval (psi j ζ) Q) = eval (zx j ζ x) Q := by
  rw [eval_aeval_gen]
  have e : (fun c ↦ eval x (psi j ζ c)) = zx j ζ x := by
    funext c
    simp only [psi, zx]
    split_ifs <;> simp
  rw [e]

omit [Field K] in
theorem zx_update_seven (j : Fin 4) (ζ : Fin 11 → K) (x : Fin 8 → K) (y : K) :
    zx j ζ (update x 7 y) = zx j ζ x := by
  funext c
  simp only [zx, update_of_ne (kapL_ne_seven j c)]

theorem lowerFace_zx (j : Fin 4) (ζ : Fin 11 → K) (x : Fin 8 → K) (c : K) :
    update ((initialOfCoords (zx j ζ x)).lowerFace j) 7 c = update x 7 c := by
  funext t
  by_cases ht : t = 7
  · subst ht; simp
  · rw [update_of_ne ht, update_of_ne ht, lowerFace_apply _ j t ht]
    simp only [zx, lowF_mem_lowImg j t ht, ite_true, kapL_lowF j t ht]

theorem slope_congr7 {Q : (Fin 8 → K) → K} {F G : Fin 8 → K}
    (h : ∀ c, update F 7 c = update G 7 c) : slope Q F = slope Q G := by
  rw [slope, slope, h, h]

theorem solve_congr7 {Q : (Fin 8 → K) → K} {F G : Fin 8 → K}
    (h : ∀ c, update F 7 c = update G 7 c) : solve Q F = solve Q G := by
  rw [solve, solve, slope_congr7 h, h]

theorem vars_aeval_psi_subset (j : Fin 4) (ζ : Fin 11 → K) (Q : MvPolynomial (Fin 11) K)
    {m : Fin 8} (hm : m ∈ (aeval (psi j ζ) Q).vars) :
    ∃ c ∈ Q.vars, c ∈ lowImg j ∧ kapL j c = m := by
  classical
  rw [aeval_eq_bind₁] at hm
  obtain ⟨c, hc, hmc⟩ := mem_biUnion.mp (vars_bind₁ _ _ hm)
  by_cases hci : c ∈ lowImg j
  · simp only [psi, hci, ite_true, vars_X, mem_singleton] at hmc
    exact ⟨c, hc, hci, hmc.symm⟩
  · simp [psi, hci] at hmc

theorem vars_Ls_subset (R : MvPolynomial (Fin 8) K) (j : Fin 4) (b : K) {c : Fin 11}
    (hc : c ∈ (Ls R j b).vars) : ∃ t ∈ R.vars, t ≠ 7 ∧ lowF j t = c := by
  classical
  rw [Ls, aeval_eq_bind₁] at hc
  obtain ⟨t, ht, hct⟩ := mem_biUnion.mp (vars_bind₁ _ _ hc)
  by_cases h7 : t = 7
  · simp [lowSub, h7] at hct
  · simp only [lowSub, h7, ite_false, vars_X, mem_singleton] at hct
    exact ⟨t, ht, h7, hct.symm⟩

theorem eval_psi (j : Fin 4) (ζ : Fin 11 → K) (x : Fin 8 → K) (c : Fin 11) :
    eval x (psi j ζ c) = zx j ζ x c := by
  simp only [psi, zx]
  split_ifs <;> simp

theorem notMem_vars_sub_mul {A B C' D : MvPolynomial (Fin 8) K} {m : Fin 8} (hA : m ∉ A.vars)
    (hB : m ∉ B.vars) (hC : m ∉ C'.vars) (hD : m ∉ D.vars) : m ∉ (A * B - C' * D).vars := by
  intro hm
  rcases mem_union.mp (vars_sub_subset (A * B) hm) with h | h
  · rcases mem_union.mp (vars_mul A B h) with h' | h'
    · exact hA h'
    · exact hB h'
  · rcases mem_union.mp (vars_mul C' D h) with h' | h'
    · exact hC h'
    · exact hD h'

theorem notMem_vars_aeval {σ : Type*} {φ : σ → MvPolynomial (Fin 8) K} {Q : MvPolynomial σ K}
    {m : Fin 8} (h : ∀ t ∈ Q.vars, m ∉ (φ t).vars) : m ∉ (aeval φ Q).vars := by
  classical
  intro hm
  rw [aeval_eq_bind₁] at hm
  obtain ⟨t, ht, hmt⟩ := mem_biUnion.mp (vars_bind₁ _ _ hm)
  exact h t ht hmt

/-- **The square certificate is nonzero** (double graph argument). -/
theorem sqCert_ne_zero [Infinite K] {k p q mp mq : Fin 8} (ht : SqTables k p q mp mq)
    {R : MvPolynomial (Fin 8) K} (hR : Irreducible R) (hRMA : PolyMA R)
    (hRv : R.vars = {k, p, q, 7}) (hex : ∃ x, slope (evalP R) x ≠ 0) (s : K) :
    sqCert p q R s ≠ 0 := by
  classical
  intro h0
  set jp := upLowF 0 p with hjp
  set jq := upLowF 0 q with hjq
  set Rs := aeval (sub7 s) R with hRsdef
  have hF : MultiAffine (evalP Rs) := multiAffine_sub7 hRMA s
  have memR : ∀ t, (t = k ∨ t = p ∨ t = q) → t ∈ R.vars := fun t h ↦ by
    rw [hRv]; rcases h with rfl | rfl | rfl <;> simp
  have h7R : (7 : Fin 8) ∈ R.vars := by rw [hRv]; simp
  have hne7 : ∀ t, (t = k ∨ t = p ∨ t = q) → t ≠ 7 := fun t h ↦ by
    rcases h with rfl | rfl | rfl
    exacts [ht.k7, ht.p7, ht.q7]
  have hRs0 : Rs ≠ 0 := sub7_ne_zero hR hRMA (memR k (Or.inl rfl)) ht.k7 s
  have hRsv : ∀ t ∈ Rs.vars, t = k ∨ t = p ∨ t = q := fun t htv ↦ by
    have h1 := vars_sub7_subset R s htv
    rw [mem_erase, hRv] at h1
    simp only [mem_insert, mem_singleton] at h1
    tauto
  have hRvars : ∀ t ∈ R.vars, t ≠ 7 → (t = k ∨ t = p ∨ t = q) := fun t htv h7 ↦ by
    rw [hRv] at htv
    simp only [mem_insert, mem_singleton] at htv
    tauto
  -- the vanishing certificate
  have hT : ∀ z : Fin 11 → K, slope (evalP R) ((initialOfCoords z).lowerFace jp) ≠ 0 →
      slope (evalP R) ((initialOfCoords z).lowerFace jq) ≠ 0 →
      evalP Rs (Hf p q (fun t ↦ z (upF 0 t)) (solve (evalP R) ((initialOfCoords z).lowerFace jp))
        (solve (evalP R) ((initialOfCoords z).lowerFace jq))) = 0 := by
    intro z hp hq
    have := eval_sqCert ht.pq hRMA s z hp hq
    rw [h0, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (mul_ne_zero hp hq)
  -- Step 1: graph in the slots of the lower face solving `p`
  have step1 : ∀ ζ : Fin 11 → K,
      (∃ x₀, slope (evalP R) ((initialOfCoords (zx jp ζ x₀)).lowerFace jq) ≠ 0) →
      ∀ x : Fin 8 → K, slope (evalP R) ((initialOfCoords (zx jp ζ x)).lowerFace jq) ≠ 0 →
      ∀ y : K, evalP Rs (Hf p q (fun t ↦ zx jp ζ x (upF 0 t)) y
        (solve (evalP R) ((initialOfCoords (zx jp ζ x)).lowerFace jq))) = 0 := by
    rintro ζ ⟨x₀, hx₀⟩
    set W : K → Fin 8 → MvPolynomial (Fin 8) K := fun b t ↦
      if t = p then X 7 else if t = q then C b else psi jp ζ (upF 0 t) with hWdef
    have eW : ∀ b x, eval x (aeval (W b) Rs) =
        evalP Rs (Hf p q (fun t ↦ zx jp ζ x (upF 0 t)) (x 7) b) := by
      intro b x
      rw [eval_aeval_gen, evalP]
      have e : (fun t ↦ eval x (W b t)) = Hf p q (fun t ↦ zx jp ζ x (upF 0 t)) (x 7) b := by
        funext t
        simp only [hWdef, Hf]
        split_ifs <;> simp [eval_psi]
      rw [e]
    set Dψ := aeval (psi jp ζ) (Ls R jq 1 - Ls R jq 0) with hDψ
    set B := aeval (psi jp ζ) (Ls R jq 1) * aeval (W 0) Rs -
      aeval (psi jp ζ) (Ls R jq 0) * aeval (W 1) Rs with hBdef
    have eD : ∀ x, eval x Dψ = slope (evalP R) ((initialOfCoords (zx jp ζ x)).lowerFace jq) := by
      intro x; rw [hDψ, eval_aeval_psi, map_sub, slope_eq_Ls]
    have eB : ∀ x, eval x B =
        eval (zx jp ζ x) (Ls R jq 1) * evalP Rs (Hf p q (fun t ↦ zx jp ζ x (upF 0 t)) (x 7) 0) -
        eval (zx jp ζ x) (Ls R jq 0) * evalP Rs (Hf p q (fun t ↦ zx jp ζ x (upF 0 t)) (x 7) 1) := by
      intro x; simp only [hBdef, map_sub, map_mul, eval_aeval_psi, eW]
    have hclear : ∀ x, slope (evalP R) ((initialOfCoords (zx jp ζ x)).lowerFace jq) ≠ 0 →
        eval x B = slope (evalP R) ((initialOfCoords (zx jp ζ x)).lowerFace jq) *
          evalP Rs (Hf p q (fun t ↦ zx jp ζ x (upF 0 t)) (x 7)
            (solve (evalP R) ((initialOfCoords (zx jp ζ x)).lowerFace jq))) := by
      intro x hD
      rw [eB, solve_eq_Ls]
      rw [slope_eq_Ls] at hD ⊢
      have hc := clear_one (f := fun b ↦ evalP Rs (Hf p q (fun t ↦ zx jp ζ x (upF 0 t)) (x 7) b))
        (fun b ↦ affine_q hF ht.pq _ (x 7) b) hD
        (N := eval (zx jp ζ x) (Ls R jq 0))
      rw [← hc]
      ring
    set A := Dψ * B with hAdef
    have hAff : ∀ x : Fin 8 → K, eval x A =
        eval (update x 7 0) A + x 7 * (eval (update x 7 1) A - eval (update x 7 0) A) := by
      intro x
      simp only [hAdef, map_mul, eD, eB, zx_update_seven, update_self]
      rw [affine_p hF p q _ (x 7) 0, affine_p hF p q _ (x 7) 1]
      ring
    have hvan : ∀ x, slope (evalP R) x ≠ 0 →
        eval (update x 7 (solve (evalP R) x)) A = 0 := by
      intro x hx
      have hz := zx_update_seven jp ζ x (solve (evalP R) x)
      rw [hAdef, map_mul, eD, hz]
      by_cases hD : slope (evalP R) ((initialOfCoords (zx jp ζ x)).lowerFace jq) = 0
      · rw [hD, zero_mul]
      · rw [hclear _ (by rwa [hz]), hz, update_self]
        have hp : slope (evalP R) ((initialOfCoords (zx jp ζ x)).lowerFace jp) ≠ 0 := by
          rwa [slope_congr7 (lowerFace_zx jp ζ x)]
        have hsol : solve (evalP R) ((initialOfCoords (zx jp ζ x)).lowerFace jp) =
            solve (evalP R) x := solve_congr7 (lowerFace_zx jp ζ x)
        have h1 := hT (zx jp ζ x) hp hD
        rw [hsol] at h1
        rw [h1, mul_zero, mul_zero]
    have hdA : R ∣ A := dvd_of_graph_vanish' hR hRMA hAff hex hvan
    have hD7 : (7 : Fin 8) ∉ Dψ.vars := fun h ↦ by
      obtain ⟨c, -, -, hc⟩ := vars_aeval_psi_subset jp ζ _ h
      exact kapL_ne_seven jp c hc
    have hDψ0 : Dψ ≠ 0 := fun h ↦ hx₀ (by rw [← eD, h, map_zero])
    have hBfree : mp ∉ B.vars := by
      have hmp7 := hne7 mp ht.mp_mem
      have hL : ∀ b : K, mp ∉ (aeval (psi jp ζ) (Ls R jq b)).vars := fun b h ↦ by
        obtain ⟨c, hc, hci, hcm⟩ := vars_aeval_psi_subset jp ζ _ h
        obtain ⟨t, htR, ht7, rfl⟩ := vars_Ls_subset R jq b hc
        exact ht.mp_free t (hRvars t htR ht7) hci hcm
      have hW : ∀ b : K, mp ∉ (aeval (W b) Rs).vars := fun b ↦ notMem_vars_aeval fun t htv hm ↦ by
        rcases hRsv t htv with rfl | rfl | rfl
        · have hkp := ht.kp
          have hkq := ht.kq
          simp only [hWdef, hkp, hkq, ite_false] at hm
          by_cases hci : upF 0 t ∈ lowImg jp
          · simp only [psi, hci, ite_true, vars_X, mem_singleton] at hm
            exact ht.mp_free_k hci hm.symm
          · simp [psi, hci] at hm
        · simp only [hWdef, ite_true, vars_X, mem_singleton] at hm
          exact hmp7 hm
        · simp [hWdef, Ne.symm ht.pq] at hm
      exact notMem_vars_sub_mul (hL 1) (hW 0) (hL 0) (hW 1)
    rcases hR.prime.dvd_or_dvd hdA with hd | hd
    · exact absurd (eq_zero_of_dvd_of_notMem h7R hD7 hd) hDψ0
    · have hB0 := eq_zero_of_dvd_of_notMem (memR mp ht.mp_mem) hBfree hd
      intro x hD y
      have h1 := hclear (update x 7 y) (by rwa [zx_update_seven])
      rw [hB0, map_zero, zx_update_seven, update_self] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hD
  -- Step 2: graph in the slots of the lower face solving `q`
  set mk := kapL jq (upF 0 k) with hmk
  have hmk7 : mk ≠ 7 := kapL_ne_seven _ _
  have hC : ∀ y₀ : K, ∀ x : Fin 8 → K, evalP Rs (Hf p q (fun _ ↦ x mk) y₀ (x 7)) = 0 := by
    intro y₀
    set W₂ : Fin 8 → MvPolynomial (Fin 8) K := fun t ↦
      if t = p then C y₀ else if t = q then X 7 else X mk with hW₂
    set Cp := aeval W₂ Rs with hCp
    have eC : ∀ x, eval x Cp = evalP Rs (Hf p q (fun _ ↦ x mk) y₀ (x 7)) := by
      intro x
      rw [hCp, eval_aeval_gen, evalP]
      have e : (fun t ↦ eval x (W₂ t)) = Hf p q (fun _ ↦ x mk) y₀ (x 7) := by
        funext t
        simp only [hW₂, Hf]
        split_ifs <;> simp
      rw [e]
    have hAff : ∀ x : Fin 8 → K, eval x Cp =
        eval (update x 7 0) Cp + x 7 * (eval (update x 7 1) Cp - eval (update x 7 0) Cp) := by
      intro x
      rw [eC, eC, eC]
      simp only [update_self, update_of_ne hmk7]
      exact affine_q hF ht.pq _ y₀ (x 7)
    have hvan : ∀ x', slope (evalP R) x' ≠ 0 →
        eval (update x' 7 (solve (evalP R) x')) Cp = 0 := by
      intro x' hx'
      rw [eC, update_self, update_of_ne hmk7]
      set ζ : Fin 11 → K := fun c ↦ x' (kapL jq c) with hζ
      set x : Fin 8 → K := fun t ↦ ζ (lowF jp t) with hx
      have hzx : zx jp ζ x = ζ := by
        funext c
        simp only [zx]
        split_ifs with hc
        · simp only [hx, lowF_kapL jp c hc]
        · rfl
      have hzq : zx jq ζ x' = ζ := by
        funext c
        simp only [zx, hζ]
        split_ifs <;> rfl
      have hlq : ∀ c, update ((initialOfCoords ζ).lowerFace jq) 7 c = update x' 7 c := by
        intro c; rw [← hzq]; exact lowerFace_zx jq ζ x' c
      have hD : slope (evalP R) ((initialOfCoords (zx jp ζ x)).lowerFace jq) ≠ 0 := by
        rw [hzx, slope_congr7 hlq]; exact hx'
      have h1 := step1 ζ ⟨x, hD⟩ x hD y₀
      rw [hzx, solve_congr7 hlq] at h1
      rw [← h1]
      refine eval_congr_vars' fun t htv ↦ ?_
      rcases hRsv t htv with rfl | rfl | rfl
      · simp [Hf, ht.kp, ht.kq, hζ, hmk]
      · simp [Hf]
      · simp [Hf, Ne.symm ht.pq]
    have hdC : R ∣ Cp := dvd_of_graph_vanish' hR hRMA hAff hex hvan
    have hCfree : mq ∉ Cp.vars := notMem_vars_aeval fun t htv hm ↦ by
      rcases hRsv t htv with rfl | rfl | rfl
      · simp only [hW₂, ht.kp, ht.kq, ite_false, vars_X, mem_singleton] at hm
        exact ht.mq_ne hm.symm
      · simp [hW₂] at hm
      · simp only [hW₂, Ne.symm ht.pq, ite_false, ite_true, vars_X, mem_singleton] at hm
        exact hne7 mq ht.mq_mem hm
    have hC0 := eq_zero_of_dvd_of_notMem (memR mq ht.mq_mem) hCfree hdC
    intro x
    rw [← eC, hC0, map_zero]
  apply hRs0
  refine MvPolynomial.funext fun x ↦ ?_
  rw [map_zero]
  have h1 := hC (x p) (fun t ↦ if t = 7 then x q else x k)
  simp only [hmk7, ite_false, ite_true] at h1
  rw [← h1]
  refine eval_congr_vars' fun t htv ↦ ?_
  rcases hRsv t htv with rfl | rfl | rfl
  · simp [Hf, ht.kp, ht.kq]
  · simp [Hf]
  · simp [Hf, Ne.symm ht.pq]

/-! ## The certificate, the pole-richness, and the discharged inputs -/

theorem upperFace_zero_solved' {p : Fin 8} (hp4 : 4 ≤ (p : ℕ)) (hp7 : p ≠ 7) (z : Fin 11 → K)
    (Q : (Fin 8 → K) → K) :
    (initialOfCoords z).upperFace Q 0 p =
      solve Q ((initialOfCoords z).lowerFace (upLowF 0 p)) := by
  fin_cases p <;> first | rfl | exact absurd rfl hp7 | (exfalso; simp at hp4)

/-- **The top certificate of a square kernel.** -/
theorem topCert_square [Infinite K] {k p q mp mq : Fin 8} (ht : SqTables k p q mp mq)
    {A R : MvPolynomial (Fin 8) K} (hA7 : (7 : Fin 8) ∉ A.vars) (hR : Irreducible R)
    (hRMA : PolyMA R) (hRv : R.vars = {k, p, q, 7}) (hPMA : PolyMA (A * R))
    (hex : ∃ x, slope (evalP R) x ≠ 0) (s : K) :
    ∃ T : MvPolynomial (Fin 11) K, T ≠ 0 ∧ ∀ z : Fin 11 → K,
      (initialOfCoords z).EightSlopeRegular (evalP (A * R)) → eval z T ≠ 0 →
        (initialOfCoords z).top₁ (evalP (A * R)) ≠ s := by
  classical
  refine ⟨sqCert p q R s, sqCert_ne_zero ht hR hRMA hRv hex s, fun z hreg hz ↦ ?_⟩
  have hA7' : A.degreeOf 7 = 0 := by
    by_contra h0; exact hA7 (mem_vars_iff_degreeOf_ne_zero.mpr h0)
  have hAi : ∀ f y, evalP A (update f 7 y) = evalP A f := evalP_update_seven hA7'
  have hm : evalP (A * R) = fun f ↦ evalP A f * evalP R f := evalP_mul A R
  set v := initialOfCoords z
  have hsp := slope_lowerFace_ne_zero hreg (upLowF 0 p)
  have hsq := slope_lowerFace_ne_zero hreg (upLowF 0 q)
  rw [hm, slope_mul_of_indep hAi] at hsp hsq
  have hDp := right_ne_zero_of_mul hsp
  have hDq := right_ne_zero_of_mul hsq
  have hev := eval_sqCert ht.pq hRMA s z hDp hDq
  have hU : evalP (aeval (sub7 s) R) (Hf p q (fun t ↦ z (upF 0 t))
      (solve (evalP R) (v.lowerFace (upLowF 0 p))) (solve (evalP R) (v.lowerFace (upLowF 0 q))))
      ≠ 0 := fun h0 ↦ hz (by rw [hev, h0, mul_zero])
  have hRsv : ∀ t ∈ (aeval (sub7 s) R).vars, t = k ∨ t = p ∨ t = q := fun t htv ↦ by
    have h1 := vars_sub7_subset R s htv
    rw [mem_erase, hRv] at h1
    simp only [mem_insert, mem_singleton] at h1
    tauto
  have hUR : evalP (aeval (sub7 s) R) (v.upperFace (evalP R) 0) =
      evalP (aeval (sub7 s) R) (Hf p q (fun t ↦ z (upF 0 t))
        (solve (evalP R) (v.lowerFace (upLowF 0 p))) (solve (evalP R) (v.lowerFace (upLowF 0 q)))) :=
    eval_congr_vars' fun t htv ↦ by
      rcases hRsv t htv with rfl | rfl | rfl
      · simp only [Hf, ht.kp, ht.kq, ite_false]
        exact upperFace_apply _ z 0 t ht.k4
      · simp only [Hf, ite_true]
        exact upperFace_zero_solved' ht.p4 ht.p7 z _
      · simp only [Hf, Ne.symm ht.pq, ite_false, ite_true]
        exact upperFace_zero_solved' ht.q4 ht.q7 z _
  rw [← hUR, evalP, eval_sub7, ← upperFace_mul_eq hA7 hreg 0] at hU
  have hsU : slope (evalP (A * R)) (v.upperFace (evalP (A * R)) 0) ≠ 0 := hreg.2.2.2.2.1
  intro htop
  have hzero : evalP (A * R) (update (v.upperFace (evalP (A * R)) 0) 7 s) = 0 :=
    (solve_spec (multiAffine_evalP hPMA) _ hsU s).mpr htop.symm
  rw [hm] at hzero hsU hU
  beta_reduce at hzero
  rw [hAi] at hzero
  rw [slope_mul_of_indep hAi] at hsU
  exact hU ((mul_eq_zero.mp hzero).resolve_left (left_ne_zero_of_mul hsU))

/-- **Guarded sources with a square kernel are pole-rich** (any content). -/
theorem poleRich_guardedAt_square [Infinite K] {u : Fin 8} (hu : u = 1 ∨ u = 2 ∨ u = 3)
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (hG : GenericAgree (evalP P))
    (h : GuardedAt u P) : PoleRich (evalP P) := by
  obtain ⟨A, R, -, rfl, hA7, -, hR, hRMA, hRv, -, -⟩ := h
  have hA7' : A.degreeOf 7 = 0 := by
    by_contra h0; exact hA7 (mem_vars_iff_degreeOf_ne_zero.mpr h0)
  have hAi : ∀ f y, evalP A (update f 7 y) = evalP A f := evalP_update_seven hA7'
  have hex : ∃ x, slope (evalP R) x ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_slope_ne_zero_of_genericAgree hG
    rw [evalP_mul, slope_mul_of_indep hAi] at hx
    exact ⟨x, right_ne_zero_of_mul hx⟩
  have hA0 : A ≠ 0 := left_ne_zero_of_mul (ne_zero_of_genericAgree_evalP hG)
  have key : ∀ {k p q mp mq : Fin 8}, SqTables k p q mp mq → R.vars = {k, p, q, 7} →
      PoleRich (evalP (A * R)) := fun ht hRv' ↦
    poleRich_of_cert hP hG (fun s ↦ by
      rw [map_mul, sub7_eq_self hA7]
      exact mul_ne_zero hA0 (sub7_ne_zero hR hRMA (by rw [hRv']; simp) ht.k7 s))
      (topCert_square ht hA7 hR hRMA hRv' hP hex)
  rcases hu with rfl | rfl | rfl
  · exact key sqTables_one (by rw [hRv]; decide)
  · exact key sqTables_two (by rw [hRv]; decide)
  · exact key sqTables_three (by rw [hRv]; decide)

/-- **`SquarePoleRich` is a theorem.** -/
theorem squarePoleRich [IsAlgClosed K] [CharZero K] : SquarePoleRich K := by
  have : Infinite K := IsAlgClosed.instInfinite
  intro u hu P hP h
  exact poleRich_guardedAt_square hu hP (genericAgree_of_guardedNF hP ⟨u, h⟩) h

/-- **`NonVertexPoleRich` is a theorem**: every non-vertex guarded source is pole-rich. -/
theorem nonVertexPoleRich [IsAlgClosed K] [CharZero K] : NonVertexPoleRich K :=
  nonVertexPoleRich_of_squares squarePoleRich

/-- **O2M-Q** (`K` algebraically closed of characteristic `0`): for a GA multi-affine source `P`
outside irreducible full support and any target `P'`, declared equivalence is `GuardRel P P'`. -/
theorem u0DeclEquiv_iff_guardRel [IsAlgClosed K] [CharZero K] {P P' : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hG : GenericAgree (evalP P)) (hred : ¬ (Irreducible P ∧ P.vars = Finset.univ)) :
    U0DeclEquiv (evalP P) (evalP P') ↔ GuardRel P P' := by
  have : Infinite K := IsAlgClosed.instInfinite
  have hg := (genericAgree_iff_guardedNF hP hred).mp hG
  by_cases hV : VtxSrc P
  · exact u0DeclEquiv_iff_guardRel_of_vtxSrc hP hG hV
  · exact u0DeclEquiv_iff_guardRel_of_poleRich hP hG hV (nonVertexPoleRich P hP hg hV)

/-- **O2M-Q, separation inside the guarded sector** (`K` algebraically closed of characteristic
`0`): two guarded sources are declared equivalent iff `GuardRel`. -/
theorem separationInputs_guard' [IsAlgClosed K] [CharZero K] :
    SeparationInputs (GuardList (K := K)) U0DeclEquiv GuardRel :=
  separationInputs_guard nonVertexPoleRich

/-- **`SeparationInputs` for the whole O2 list `O2List IrrList`**, unconditionally. -/
theorem separationInputs_o2List' [IsAlgClosed K] [CharZero K] :
    SeparationInputs (O2List (IrrList (K := K))) U0DeclEquiv O2Rel :=
  separationInputs_o2List nonVertexPoleRich

/-- **O2-decl for `O2List IrrList`** (`K` algebraically closed of characteristic `0`): coverage,
sufficiency, and separation with the explicit relation `O2Rel`. The only hypotheses are the four
completeness inputs of the irreducible full-support sector (Conjecture L). -/
theorem o2_main_decl_irrList' [IsAlgClosed K] [CharZero K]
    (thm5 : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → RegJet R → IrrList R)
    (thm12 : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → LevelReg R → IrrList R)
    (conjS : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → TypeAlpha R → IrrList R)
    (residual : ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
      GenericAgree (evalP R) → ¬ RegJet R → ¬ LevelReg R → ¬ TypeAlpha R → IrrList R) :
    (∀ P : MvPolynomial (Fin 8) K, PolyMA P →
      (GenericAgree (evalP P) ↔
        ∃ R, O2List (IrrList (K := K)) R ∧ U0DeclEquiv (evalP P) (evalP R))) ∧
    (∀ R, O2List (IrrList (K := K)) R → GenericAgree (evalP R)) ∧
    SeparationInputs (O2List (IrrList (K := K))) U0DeclEquiv O2Rel :=
  o2_main_decl_irrList thm5 thm12 conjS residual nonVertexPoleRich

end

end IntegrableSystems.CubeType.O2GuardPoleSquare
