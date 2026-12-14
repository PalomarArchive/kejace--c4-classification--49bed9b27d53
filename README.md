# O2: Multiaffine Cube Equations Consistent Around the Four-Cube

Standalone Lean 4 (`v4.36.0`) formalization & companion manuscript (`paper/o2-cube-classification.pdf`) for the unconditional, symmetry-free classification of autonomous multiaffine 3D cube equations consistent around the four-cube over every algebraically closed field of characteristic zero.

## Selected Comparator Result (`Challenge.lean` / `Solution.lean` / `comparator.json`)

- **`O2Challenge.o2_irrClass_unconditional`** (Manuscript **Theorem 1.2**, coverage / completeness direction; backed in `Solution.lean` by `IntegrableSystems.CubeType.O2ChallengeProof.o2_irrClass_unconditional`): every irreducible, full-support, multiaffine polynomial $R \in K[X_0,\dots,X_7]$ satisfying generic four-cube agreement (`GenericAgree (evalP R)`) over an algebraically closed field $K$ of characteristic zero is declared-equivalent (`U0DeclEquiv`) to a valid normal-form representative (`IrrRep.Valid`) in one of the seven explicit families (homogeneous/essential affine, discrete BKP/Miwa, generic/exceptional edge quadrics, the seven agreeing quartic binomials, and level twists of Schwarzian BKP).
- **Scope note:** `O2Challenge.o2_irrClass_unconditional` certifies the **coverage (completeness) direction** of Theorem 1.2 via `lake comparator` (`Lean 4.36` + `con-ron` + `nanoda`, 657 project modules in `Solution`'s import closure). The converse (soundness/realization of every representative), family/parameter separation, full-space Theorem 1.1 including reducible/non-full-support rules (`IntegrableSystems.CubeType.O2MainProof.o2_main_decl`), the coarser point-transformation quotient (`O2Pt.PtMain`), and the global 3D lattice solution theory (`O2SolutionTheory.Summary`) are verified in the surrounding Lean 4 library outside `comparator.json`.

## Build & verify

```bash
lake build Challenge Solution
python3 scripts/check-lean-sources.py .
ruby scripts/validate-formalization.rb formalization.yaml
```

### Surrounding library targets (Lean 4 kernel, outside `comparator.json`)
- `lake build IntegrableSystems.Classification.CubeTypeO2MainProof`
- `lake build IntegrableSystems.Classification.O2Pt.PtMain`
- `lake build IntegrableSystems.Classification.O2SolutionTheory.Summary`
- `lake build IntegrableSystems.Classification.O2DirectPhase3.Phase3Final`
