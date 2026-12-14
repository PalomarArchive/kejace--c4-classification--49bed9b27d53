#!/usr/bin/env python3
"""Count repository-local Lean source dependencies, including private imports."""
import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
IMPORT = re.compile(r"^(?:public\s+)?import\s+(\S+)", re.MULTILINE)


def cone(module):
    files, edges = {}, {}
    todo = [module]
    while todo:
        name = todo.pop()
        path = ROOT / (name.replace(".", "/") + ".lean")
        if name in files or not path.is_file():
            continue
        files[name] = path.stat().st_size
        edges[name] = IMPORT.findall(path.read_text())
        todo.extend(edges[name])
    return {"files": files, "edges": edges}


def summarize(snapshot):
    files = snapshot["files"]
    classification = {k: v for k, v in files.items()
                      if k.startswith("IntegrableSystems.Classification.")}
    counts = {
        "Thm5PA": sum(".CubeTypeO2Thm5PA" in n for n in files),
        "Thm5PB": sum(".CubeTypeO2Thm5PB" in n for n in files),
        "Thm5KernAB": sum(n.endswith(".CubeTypeO2Thm5KernAB") for n in files),
        "SchwarzianBKP/Path*": sum(".SchwarzianBKP.Path" in n for n in files),
        "O2SepAssembly": sum(n.endswith(".CubeTypeO2SepAssembly") for n in files),
        "JetHierarchy": sum(n == "IntegrableSystems.JetHierarchy" or
                            n.startswith("IntegrableSystems.JetHierarchy.") for n in files),
    }
    return {"local_files": len(files), "local_source_bytes": sum(files.values()),
            "classification_files": len(classification),
            "classification_source_bytes": sum(classification.values()),
            "excluded_groups": counts}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", nargs="?", default="Solution")
    parser.add_argument("--snapshot", type=Path, help="write full local graph as JSON")
    parser.add_argument("--baseline", type=Path, help="compare a previous JSON snapshot")
    parser.add_argument("--check-exclusions", action="store_true")
    args = parser.parse_args()
    current = cone(args.module)
    summary = summarize(current)
    if args.baseline:
        print("Before:", json.dumps(summarize(json.loads(args.baseline.read_text())), indent=2))
    print("After:", json.dumps(summary, indent=2))
    if args.snapshot:
        args.snapshot.write_text(json.dumps(current, indent=2) + "\n")
    if args.check_exclusions and any(summary["excluded_groups"].values()):
        raise SystemExit("An excluded dependency remains reachable")
