# O2: Consistent Cube Equations Without Imposed Symmetry

Standalone Lean 4 formalization & manuscript package exported from `ddg` at commit `81c81e4d3` (`pre-prune-4.35` lineage).

- **Modules:** 1,879 Lean 4 files (563,117 LOC, zero missing local imports)
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Paper:** see `paper/`

## Module breakdown
- `IntegrableSystems/Classification/`: 1850 modules
- `IntegrableSystems/BHCC/`: 6 modules
- `IntegrableSystems/Algebra/`: 5 modules
- `IntegrableSystems/Examples/`: 5 modules
- `IntegrableSystems/JetHierarchy/`: 5 modules
- `IntegrableSystems/Cube/`: 4 modules
- `IntegrableSystems/Geometry/`: 3 modules
- `IntegrableSystems/JetHierarchy.lean/`: 1 modules

## Build & verify
```bash
lake exe cache get
lake build O2CubeClassification
```

### Flagship targets
- `lake build IntegrableSystems.Classification.CubeTypeO2MainProof`
- `lake build IntegrableSystems.Classification.O2Pt.PtMain`
- `lake build IntegrableSystems.Classification.O2SolutionTheory.Summary`
- `lake build IntegrableSystems.Classification.O2DirectPhase3.Phase3Final`
