"""Rebuild and replay the Lean proofs. Python 3.10+, standard library only."""
import argparse
import concurrent.futures
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
VERSION = "4.37.1"
LEVELS = [
    "Base",
    "Finite Normalize Graph",
    "Order Grid No11 No7",
    "Panel Join Exceptions",
    "Tables Board",
    "Circle Families",
    "Near",
    "ShortRelations",
    "Range",
    "CasesA CasesB CasesC CasesD",
    "Small",
    "Petersen",
    "Isomorphism Incidence",
    "Main",
]
MODULES = " ".join(LEVELS).split()
REPLAY = [
    "Base Finite Order Panel",
    "Tables Circle Near Grid",
    "Join Board Families ShortRelations",
    "Range CasesA CasesB CasesC",
    "CasesD Small Petersen Graph",
    "Normalize No7 No11 Exceptions",
    "Isomorphism Incidence Main",
]
if sorted(" ".join(REPLAY).split()) != sorted(MODULES):
    raise SystemExit("Incomplete replay plan")

def locate(arg):
    if arg:
        return Path(arg).expanduser().resolve()
    # The two local layouts used on the author's Windows workstation.
    for p in [HERE.parent, HERE.parent.parent / "work" / "formal",
              HERE.parent.parent.parent / "work" / "formal"]:
        directory = p / ("lean-" + VERSION + "-windows") / "bin"
        if os.name == "nt" and (directory / "lean.exe").is_file():
            return directory
    exe = shutil.which("lean")
    if not exe:
        raise SystemExit("Supply the Lean " + VERSION + " bin folder with --bin.")
    return Path(exe).absolute().parent

def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", help="path to the Lean distribution's bin directory")
    parser.add_argument("--jobs", type=int, choices=range(1,5), default=3, help="max concurrent compilers")
    parser.add_argument("--fresh", action="store_true", help="also replay the imports including Std from scratch")
    args = parser.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="backslashreplace")
    start = time.monotonic()
    folder = locate(args.bin)
    ext = ".exe" if os.name == "nt" else ""
    lean = str(folder / ("lean" + ext))
    checker = str(folder / ("leanchecker" + ext))
    def digest(p):
        return hashlib.sha256(p.read_bytes()).hexdigest()
    files = [HERE / (m + ".lean") for m in MODULES] + [HERE / "lean-toolchain", HERE / "verify.py"]
    before = {p: digest(p) for p in files}
    print("SHA-256 of build inputs")
    for p, h in before.items():
        print(h, p.name)
    for p in files[:-2]:
        if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b", p.read_text(encoding="utf-8")):
            raise SystemExit("Review nonstandard construct in " + p.name)
    def report(msg):
        print(f"[{time.monotonic()-start:7.1f}s] {msg}", flush=True)
    with tempfile.TemporaryDirectory(prefix="gp53_", dir=HERE) as dest:
        out = Path(dest)
        env = dict(os.environ, LEAN_PATH=dest, TMP=dest, TEMP=dest, TMPDIR=dest,
                   PATH=str(folder)+os.pathsep+os.environ.get("PATH",""))
        def call(*cmd):
            s = subprocess.run(cmd, env=env, cwd=HERE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               text=True, encoding="utf-8", errors="replace")
            if s.returncode:
                raise SystemExit("Failure in "+str(Path(cmd[0]).name)+" "+" ".join(cmd[1:])+"\n"+s.stdout)
            return s.stdout.strip()
        version = call(lean, "--version")
        report(version)
        if not re.search(r"version 4\.37\.1(?:,|\s|\))",version):
            raise SystemExit("Expected Lean "+VERSION)
        def compile_one(m):
            s = call(lean, "-j4", "-o", str(out / (m+".olean")), m+".lean")
            if not (out / (m+".olean")).is_file():
                raise SystemExit("Missing object "+m)
            return m,s
        records = []
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for level in LEVELS:
                report("Compiling "+level)
                for name, s in pool.map(compile_one, level.split()):
                    if s:
                        print(s,flush=True)
                        records.append(s)
        for theorem in ("conjecture53", "paper53", "classification", "exceptions"):
            a = re.search(r"'GP\."+theorem+r"' depends on axioms:\s*\[([^\]]*)\]", "\n".join(records))
            if not a or set(a.group(1).split(", ")) != {"propext","Classical.choice","Quot.sound"}:
                raise SystemExit("Check the axiom list for GP."+theorem)
        report("PASS: clean build of "+str(len(MODULES))+" modules and axiom checks")
        for batch in REPLAY:
            report("leanchecker -v "+batch)
            s = call(checker, "-v", *batch.split())
            print(s,flush=True)
            checked = set(re.findall(r"(?m)^replaying (\w+)\s*$", s))
            if checked != set(batch.split()):
                raise SystemExit("Review replay list for "+batch)
        report("PASS: kernel replay of all "+str(len(MODULES))+" local modules")
        if args.fresh:
            report("leanchecker --fresh -v Main")
            print(call(checker,"--fresh","-v","Main"),flush=True)
            report("PASS: full replay including imports")
    if before != {p:digest(p) for p in files}:
        raise SystemExit("Source files changed during verification")
    report("PASS: GP.paper53, GP.classification and GP.exceptions")

if __name__ == "__main__":
    run()
