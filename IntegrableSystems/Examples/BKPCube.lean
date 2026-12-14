module

public import IntegrableSystems.Cube.TripleCompletion
public import IntegrableSystems.Examples.BKP

/-!
# BKP as a uniquely completable three-dimensional cube equation

The eleven initial values occupy weights zero, one, and two in a four-dimensional cube.
The five nonzero base values suffice for a unique completion satisfying all eight
polynomial three-face equations. This remains an essentially three-dimensional example.
-/

@[expose] public section

namespace IntegrableSystems.BKP

variable {K : Type*} [Field K]

/-- The eight-vertex polynomial BKP face relation. -/
def Equation (x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃ y : K) : Prop :=
  x * y - x₁ * x₂₃ + x₂ * x₁₃ - x₃ * x₁₂ = 0

/-- BKP is parameter-free; the cube API's direction parameters have type `Unit`. -/
def cubeEquation : Cube.Equation 3 Unit K := Cube.Triple.equation Equation

/-- The exact five denominators used in the four lower and four upper evaluations. -/
def Admissible (d : Data K) : Prop :=
  d.x ≠ 0 ∧ d.x₁ ≠ 0 ∧ d.x₂ ≠ 0 ∧ d.x₃ ≠ 0 ∧ d.x₄ ≠ 0

/-- Extract all eleven prescribed fields from the general lower-layer representation. -/
def ofInitial (a : Cube.InitialData 3 K) : Data K := a

/-- Transfer the nonsingular evaluation domain to the general cube initial-data type. -/
def cubeAdmissible (_p : Fin 4 → Unit) (a : Cube.InitialData 3 K) : Prop :=
  Admissible (ofInitial a)

namespace Data

/-- The candidate field contains all eleven inputs and the five explicit BKP outputs. -/
def completion (d : Data K) (v : Cube.Vertex 4) : K :=
  if v 0 then
    if v 1 then
      if v 2 then if v 3 then d.commonTop else d.x₁₂₃
      else if v 3 then d.x₁₂₄ else d.x₁₂
    else
      if v 2 then if v 3 then d.x₁₃₄ else d.x₁₃
      else if v 3 then d.x₁₄ else d.x₁
  else
    if v 1 then
      if v 2 then if v 3 then d.x₂₃₄ else d.x₂₃
      else if v 3 then d.x₂₄ else d.x₂
    else
      if v 2 then if v 3 then d.x₃₄ else d.x₃
      else if v 3 then d.x₄ else d.x

/-- The eleven prescribed values in the original BKP data structure. -/
def MatchesInitial (d : Data K) (f : Cube.Vertex 4 → K) : Prop :=
  ∀ v : {v : Cube.Vertex 4 // Cube.weight v < 3}, f v.val = d v

/-- The explicit candidate preserves every prescribed field. -/
theorem completion_matches (d : Data K) : d.MatchesInitial d.completion := by
  intro v
  have h : (fun w : {v : Cube.Vertex 4 // Cube.weight v < 3} ↦ d.completion w.val) = d := by
    apply Data.ext <;> rfl
  exact congrFun h v

end Data

omit [Field K] in
/-- The specialized eleven inputs are exactly the general initial layers of weight below three. -/
theorem matchesInitial_iff (a : Cube.InitialData 3 K) (f : Cube.Vertex 4 → K) :
    (ofInitial a).MatchesInitial f ↔ ∀ v, f v.val = a v := Iff.rfl

namespace Data

/-- All eight polynomial face equations hold for the completed four-cube. -/
theorem completion_satisfies (d : Data K) (h : Admissible d) (p : Fin 4 → Unit) :
    Cube.SatisfiesFaces cubeEquation p d.completion := by
  have hc := consistent d h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  simp [cubeEquation, Cube.Triple.satisfiesFaces_iff, completion]
  exact ⟨(equation_iff _ _ _ _ _ _ _ _ h.1).mpr rfl,
    (equation_iff _ _ _ _ _ _ _ _ h.1).mpr rfl,
    (equation_iff _ _ _ _ _ _ _ _ h.1).mpr rfl,
    (equation_iff _ _ _ _ _ _ _ _ h.1).mpr rfl,
    (equation_iff _ _ _ _ _ _ _ _ h.2.1).mpr hc.1.symm,
    (equation_iff _ _ _ _ _ _ _ _ h.2.2.1).mpr hc.2.1.symm,
    (equation_iff _ _ _ _ _ _ _ _ h.2.2.2.1).mpr hc.2.2.1.symm,
    (equation_iff _ _ _ _ _ _ _ _ h.2.2.2.2).mpr hc.2.2.2.symm⟩

/-- A solution extending the eleven inputs is uniquely the explicit completed field. -/
theorem eq_completion (d : Data K) (h : Admissible d) (p : Fin 4 → Unit)
    (f : Cube.Vertex 4 → K) (hi : d.MatchesInitial f)
    (hf : Cube.SatisfiesFaces cubeEquation p f) : f = d.completion := by
  have h0 : f ![false, false, false, false] = d.x := hi ⟨_, by decide⟩
  have h1 : f ![true, false, false, false] = d.x₁ := hi ⟨_, by decide⟩
  have h2 : f ![false, true, false, false] = d.x₂ := hi ⟨_, by decide⟩
  have h3 : f ![false, false, true, false] = d.x₃ := hi ⟨_, by decide⟩
  have h4 : f ![false, false, false, true] = d.x₄ := hi ⟨_, by decide⟩
  have h12 : f ![true, true, false, false] = d.x₁₂ := hi ⟨_, by decide⟩
  have h13 : f ![true, false, true, false] = d.x₁₃ := hi ⟨_, by decide⟩
  have h14 : f ![true, false, false, true] = d.x₁₄ := hi ⟨_, by decide⟩
  have h23 : f ![false, true, true, false] = d.x₂₃ := hi ⟨_, by decide⟩
  have h24 : f ![false, true, false, true] = d.x₂₄ := hi ⟨_, by decide⟩
  have h34 : f ![false, false, true, true] = d.x₃₄ := hi ⟨_, by decide⟩
  have hs := (Cube.Triple.satisfiesFaces_iff Equation p f).mp hf
  simp only [h0, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34] at hs
  have h123 : f ![true, true, true, false] = d.x₁₂₃ :=
    (equation_iff _ _ _ _ _ _ _ _ h.1).mp hs.1
  have h124 : f ![true, true, false, true] = d.x₁₂₄ :=
    (equation_iff _ _ _ _ _ _ _ _ h.1).mp hs.2.1
  have h134 : f ![true, false, true, true] = d.x₁₃₄ :=
    (equation_iff _ _ _ _ _ _ _ _ h.1).mp hs.2.2.1
  have h234 : f ![false, true, true, true] = d.x₂₃₄ :=
    (equation_iff _ _ _ _ _ _ _ _ h.1).mp hs.2.2.2.1
  have ht : f ![true, true, true, true] = d.top₁ :=
    (equation_iff _ _ _ _ _ _ _ _ h.2.1).mp
      (by simpa only [Equation, h123, h124, h134] using hs.2.2.2.2.1)
  have ht' := ht.trans (consistent d h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1
  ext v
  obtain ⟨b₀, b₁, b₂, b₃, rfl⟩ : ∃ b₀ b₁ b₂ b₃, v = ![b₀, b₁, b₂, b₃] :=
    ⟨v 0, v 1, v 2, v 3, Cube.Triple.vertex_eta v⟩
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> simp_all [completion]

end Data

/-- BKP has a unique full four-cube completion satisfying every polynomial three-face equation. -/
theorem cube_consistent : Cube.ConsistentOn (cubeEquation : Cube.Equation 3 Unit K)
    cubeAdmissible := by
  intro p a ha
  refine ⟨(ofInitial a).completion, ⟨?_, (ofInitial a).completion_satisfies ha p⟩, ?_⟩
  · exact (matchesInitial_iff a _).mp (ofInitial a).completion_matches
  · intro f hf
    exact (ofInitial a).eq_completion ha p f ((matchesInitial_iff a f).mpr hf.1) hf.2

/-- The rational sample has nonzero values at the base and four coordinate-axis vertices. -/
theorem sample_admissible : Admissible sample := by
  norm_num [Admissible, sample, Data.ofValues]

/-- The original eleven sample values in the general cube initial-data representation. -/
def sampleInitial : Cube.InitialData 3 ℚ := sample

theorem sample_cube_admissible : cubeAdmissible (fun _ ↦ ()) sampleInitial := by
  exact sample_admissible

/-- The admissible set used by the generic cube theorem is concretely nonempty. -/
theorem cube_admissible_nonempty :
    ∃ (p : Fin 4 → Unit) (a : Cube.InitialData 3 ℚ), cubeAdmissible p a :=
  ⟨fun _ ↦ (), sampleInitial, sample_cube_admissible⟩

/-- The unique sample completion has top value eight. -/
theorem sample_completion_top : sample.completion ![true, true, true, true] = 8 := by
  norm_num [Data.completion, Data.commonTop, sample, Data.ofValues]

end IntegrableSystems.BKP
