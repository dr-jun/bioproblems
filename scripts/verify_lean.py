#!/usr/bin/env python3
"""
Verify all BioProblems Lean 4 statements and proofs:
1. Static lint: forbid native_decide, custom axiom, sorry in Proofs/, require nonvacuous witness in Statements/.
2. Compile with Lean 4.33.1 + Mathlib (auto-reusing local prebuilt Mathlib if available, or `lake env`).
3. Axiom audit: verify every proof theorem uses strictly {propext, Classical.choice, Quot.sound}.
"""
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
STATEMENTS_DIR = LEAN_DIR / "BioProblems" / "Statements"
PROOFS_DIR = LEAN_DIR / "BioProblems" / "Proofs"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def static_lint(path: Path, is_proof: bool) -> list[str]:
    text = path.read_text(encoding="utf-8")
    # Strip block and line comments for accurate token checks
    no_block = re.sub(r"/-.*?-/", "", text, flags=re.S)
    code = "\n".join(line.split("--", 1)[0] for line in no_block.splitlines())
    errs = []
    if re.search(r"\bnative_decide\b", code):
        errs.append(f"{path.name}: forbidden tactic `native_decide`")
    if re.search(r"^\s*axiom\b", code, flags=re.M):
        errs.append(f"{path.name}: custom `axiom` declaration forbidden")
    if re.search(r"\bunsafe\b", code):
        errs.append(f"{path.name}: `unsafe` forbidden")
    if is_proof:
        if re.search(r"\bsorry\b", code):
            errs.append(f"{path.name}: proof contains `sorry`")
        if not re.search(r"\btheorem\s+solution_", code):
            errs.append(f"{path.name}: proof must declare a `solution_*` theorem")
    else:
        if not re.search(r"\btheorem\s+nonvacuous\b", code):
            errs.append(f"{path.name}: statement must include `theorem nonvacuous` witness")
        if re.search(r"\bsorry\b", code):
            errs.append(f"{path.name}: statement definitions/nonvacuous should not contain `sorry`")
    return errs


def find_lean_env() -> tuple[list[str], dict[str, str]]:
    """Use local prebuilt Mathlib4.33.1 environment if present (fast offline CI), else `lake env`."""
    env = os.environ.copy()
    # Allow override via BIOPROBLEMS_MATHLIB_ROOT, or detect sibling lean_verify Mathlib cache
    candidates = []
    if env.get("BIOPROBLEMS_MATHLIB_ROOT"):
        candidates.append(Path(env["BIOPROBLEMS_MATHLIB_ROOT"]))
    candidates.append(ROOT.parent / "lean_verify")
    for cand in candidates:
        mathlib_build = cand / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean"
        if mathlib_build.is_dir():
            # Collect all package lean lib dirs via `lake env printenv LEAN_PATH` from cand
            r = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=cand, capture_output=True, text=True)
            if r.returncode == 0 and r.stdout.strip():
                build_lib = LEAN_DIR / ".build_lib"
                build_lib.mkdir(parents=True, exist_ok=True)
                env["LEAN_PATH"] = f"{build_lib}:{r.stdout.strip()}"
                lean_bin = subprocess.run(["lake", "env", "which", "lean"], cwd=cand, capture_output=True, text=True).stdout.strip()
                return ([lean_bin or "lean"], env)
    r = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=LEAN_DIR, capture_output=True, text=True)
    if r.returncode == 0 and r.stdout.strip():
        build_lib = LEAN_DIR / ".build_lib"
        build_lib.mkdir(parents=True, exist_ok=True)
        env["LEAN_PATH"] = f"{build_lib}:{r.stdout.strip()}"
        lean_bin = subprocess.run(["lake", "env", "which", "lean"], cwd=LEAN_DIR, capture_output=True, text=True).stdout.strip()
        return ([lean_bin or "lean"], env)
    return (["lake", "env", "lean"], env)


def compile_and_audit(lean_cmd: list[str], env: dict[str, str]) -> list[str]:
    errs = []
    build_lib = LEAN_DIR / ".build_lib"
    build_lib.mkdir(parents=True, exist_ok=True)

    # 1. Compile all statements to .olean
    for sf in sorted(STATEMENTS_DIR.glob("*.lean")):
        rel_mod = f"BioProblems.Statements.{sf.stem}"
        olean = build_lib / "BioProblems" / "Statements" / f"{sf.stem}.olean"
        olean.parent.mkdir(parents=True, exist_ok=True)
        cmd = lean_cmd + ["-DwarningAsError=true", "-DautoImplicit=false", "-o", str(olean), str(sf)]
        r = subprocess.run(cmd, cwd=LEAN_DIR, env=env, capture_output=True, text=True)
        if r.returncode != 0:
            errs.append(f"COMPILE FAIL {rel_mod}:\n{r.stdout}\n{r.stderr}")
        else:
            print(f"  [LEAN OK] {rel_mod} (nonvacuous witness verified)")

    if errs:
        return errs

    # 2. Compile all proofs to .olean and audit axioms
    for pf in sorted(PROOFS_DIR.glob("*.lean")):
        rel_mod = f"BioProblems.Proofs.{pf.stem}"
        olean = build_lib / "BioProblems" / "Proofs" / f"{pf.stem}.olean"
        olean.parent.mkdir(parents=True, exist_ok=True)
        cmd = lean_cmd + ["-DwarningAsError=true", "-DautoImplicit=false", "-o", str(olean), str(pf)]
        r = subprocess.run(cmd, cwd=LEAN_DIR, env=env, capture_output=True, text=True)
        if r.returncode != 0:
            errs.append(f"COMPILE FAIL {rel_mod}:\n{r.stdout}\n{r.stderr}")
            continue

        # Find all solution_* theorems in this file and print their axioms
        text = pf.read_text(encoding="utf-8")
        thms = re.findall(r"\btheorem\s+(solution_[A-Za-z0-9_]+)\b", text)
        ns_match = re.search(r"^\s*namespace\s+([A-Za-z0-9_.]+)", text, flags=re.M)
        ns = ns_match.group(1) if ns_match else ""
        with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
            tf.write(f"import {rel_mod}\n")
            for t in thms:
                full_t = f"{ns}.{t}" if ns else t
                tf.write(f"#print axioms {full_t}\n")
            audit_path = Path(tf.name)
        try:
            ar = subprocess.run(lean_cmd + [str(audit_path)], cwd=LEAN_DIR, env=env, capture_output=True, text=True)
            if ar.returncode != 0:
                errs.append(f"AXIOM AUDIT FAIL {rel_mod}: {ar.stdout} {ar.stderr}")
            else:
                # Parse axioms from stdout
                bad = []
                found_axioms = set()
                for line in ar.stdout.splitlines():
                    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", line)
                    if m:
                        axs = [a.strip() for a in m.group(1).split(",") if a.strip()]
                        found_axioms.update(axs)
                        for a in axs:
                            if a not in ALLOWED_AXIOMS:
                                bad.append(a)
                if bad:
                    errs.append(f"FORBIDDEN AXIOMS in {rel_mod}: {bad}")
                else:
                    print(f"  [AXIOM OK] {rel_mod} -> {sorted(found_axioms) if found_axioms else ['none (pure logic)']}")
        finally:
            audit_path.unlink(missing_ok=True)
    return errs


def main() -> int:
    errs = []
    for sf in sorted(STATEMENTS_DIR.glob("*.lean")):
        errs.extend(static_lint(sf, is_proof=False))
    for pf in sorted(PROOFS_DIR.glob("*.lean")):
        errs.extend(static_lint(pf, is_proof=True))
    if errs:
        print("STATIC LINT FAILED:")
        for e in errs:
            print("  -", e)
        return 1

    print("Static lint passed. Running Lean 4.33.1 + Mathlib compiler & axiom audit...")
    lean_cmd, env = find_lean_env()
    errs = compile_and_audit(lean_cmd, env)
    if errs:
        for e in errs:
            print(e)
        return 1
    print("OK: All Lean 4 statements, non-vacuity witnesses, proofs, and axiom audits passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
