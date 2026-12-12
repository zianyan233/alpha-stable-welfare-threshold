"""Rebuild every local module, check each named axiom report, replay exact tests."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MODULES = {
    "Margins": [
        "Alpha.parameters",
        "Alpha.Scale.cost_pos"
    ],
    "Market": [
        "Alpha.Tags.total",
        "Alpha.positive",
        "Alpha.bounded",
        "Alpha.tight",
        "Alpha.rows_strict"
    ],
    "Blocking": [
        "Alpha.stable_iff"
    ],
    "Payoff": [
        "Alpha.profit",
        "Alpha.welfare"
    ],
    "Bridge": [
        "Alpha.Cover.invol",
        "Alpha.Cover.stable"
    ],
    "Source": [
        "Alpha.Graph.port_iff",
        "Alpha.Graph.route",
        "Alpha.Graph.realized"
    ],
    "Paths": [
        "Alpha.Graph.guard",
        "Alpha.Graph.port_owner",
        "Alpha.Graph.extract",
        "Alpha.Graph.count_eq"
    ],
    "Dichotomy": [
        "Alpha.Graph.target_diff",
        "Alpha.Graph.recover",
        "Alpha.Graph.realize",
        "Alpha.Graph.spectrum",
        "Alpha.Graph.decision",
        "Alpha.Graph.size"
    ],
    "Assignments": [
        "Alpha.full",
        "Alpha.complete",
        "Alpha.from_assignments"
    ],
    "Guarantee": [
        "Alpha.endpoints",
        "Alpha.target_pos",
        "Alpha.transfer",
        "Alpha.fixed_instance"
    ],
    "Order": [
        "Alpha.rank_rows",
        "Alpha.rank_cols"
    ]
}
CASES = ["markets", "incidence", "joint"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def main():
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    require("version 4.33.1," in version, "expected Lean 4.33.1")
    require({f.stem for f in (ROOT / "lean").glob("*.lean")} == set(MODULES),
            "unexpected Lean source list")
    done = 0
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_NUM_THREADS="2")
        extra = [str(Path(x).resolve()) for x in env.get("LEAN_PATH", "").split(os.pathsep) if x]
        extra = [p for p in extra if not any((Path(p) / (name + ".olean")).is_file()
                                              for name in MODULES)]
        env["LEAN_PATH"] = os.pathsep.join([tmp] + extra)
        for module, expected in MODULES.items():
            src = ROOT / "lean" / (module + ".lean")
            data = src.read_text()
            forbidden = (r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|partial|"
                         r"extern|run_tac|elab|macro)\b")
            require(not re.search(forbidden, data), module + ": prohibited syntax")
            (Path(tmp) / src.name).write_text(data)
            proc = subprocess.run(["lean", "-DwarningAsError=true", "-o", module + ".olean", src.name],
                                  cwd=tmp, env=env, capture_output=True, text=True)
            log = (proc.stdout + proc.stderr).strip()
            print(log, flush=True)
            require(proc.returncode == 0 and not re.search(r"warning:|error:|sorryAx", log),
                    module + ": compilation")
            reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
            require(len(reports) == data.count("#print axioms") and [n for n, _ in reports] == expected,
                    module + ": unexpected axiom report")
            for name, axioms in reports:
                require(set(axioms.split(", ")) <= ALLOWED, name + ": nonstandard dependency")
                done += 1
    print(f"PASS {len(MODULES)} source modules; {done} named axiom checks", flush=True)
    for name in CASES:
        path = ROOT / "verification" / (name + ".py")
        got = subprocess.check_output([sys.executable, "-B", str(path)])
        require(got == path.with_suffix(".json").read_bytes(), name + ": output mismatch")
        print(f"PASS {name}.py: exact output matches", flush=True)


if __name__ == "__main__":
    main()

