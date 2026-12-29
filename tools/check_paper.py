"""Check paper-facing theorem signatures, logical dependencies, and module replays.

Run from a Linux checkout after lake build Paper287. To check Appendix A.3,
first build Paper287.Parity and pass --with-parity or --parity-only.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import os
import re
import subprocess

def run(*cmd):
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        raise SystemExit(proc.stdout.decode(errors="replace")[-3000:])
    return proc.stdout

def public(module):
    text = module.read_text(encoding="utf-8")
    ns, = re.findall(r"^namespace ([\w.]+)$", text, re.M)
    names = re.findall(r"^(?:@\[[^\]]+\] )?(?:theorem|lemma) ([^\s:{(]+)", text, re.M)
    if not names:
        raise SystemExit(f"No public statements found in {module}")
    return {f"{ns}.{name}" for name in names}

def compare(name):
    probe = Path("audit") / (name + "Audit.lean")
    expected = (Path("audit") / (name + "Types.txt")).read_bytes()
    got = run("lean", "-j2", "-s65536", str(probe))
    if got != expected:
        raise SystemExit(f"Type or axiom report differs from the recorded version in {probe}")
    names = re.findall(r"^#print axioms (\S+)$", probe.read_text(), re.M)
    printed = re.findall(r"^'([^']+)' (?:depends on axioms: \[[^\]]*\]|does not depend on any axioms)$",
                          got.decode(), re.M)
    if not names or names != printed or len(set(names)) != len(names):
        raise SystemExit(f"Incomplete or duplicate axiom reports in {probe}")
    used = {a.strip() for group in re.findall(r"depends on axioms: \[([^\]]*)\]", got.decode())
            for a in group.split(",")}
    if not used <= {"Classical.choice", "propext", "Quot.sound"}:
        raise SystemExit(f"Unexpected axiom in {probe}: {used}")
    print("PASS signatures", name, len(names), ", ".join(sorted(used)), flush=True)
    return names

def replay(module):
    target = "Paper287." + module.stem
    out = run("leanchecker", "--verbose", target).decode().strip()
    if out != "replaying " + target:
        raise SystemExit(f"Unexpected checker output for {target}: {out[:400]}")
    return target

def main():
    os.chdir(Path(__file__).resolve().parents[1])
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--with-parity", action="store_true")
    group.add_argument("--parity-only", action="store_true")
    parser.add_argument("--jobs", type=int, choices=range(1, 9), default=2)
    args = parser.parse_args()
    if b"version 4.33.1," not in run("lean", "--version"):
        raise SystemExit("Use the pinned Lean 4.33.1 toolchain")
    os.environ["LEAN_PATH"] = run("lake", "env", "printenv", "LEAN_PATH").decode().strip()
    modules = sorted(Path("Paper287").glob("*.lean"))
    probes = ["Paper287", "Extended"]
    if args.parity_only:
        modules = [m for m in modules if m.stem == "Parity"]
        probes = ["Parity"]
    elif args.with_parity:
        probes.append("Parity")
    else:
        modules = [m for m in modules if m.stem != "Parity"]
    required = set().union(*(public(module) for module in modules))
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        names = [n for report in pool.map(compare, probes) for n in report]
        if set(names) != required or len(names) != len(required):
            raise SystemExit(f"Audit coverage mismatch: {set(names) ^ required}")
        for module in pool.map(replay, modules):
            print("PASS kernel", module, flush=True)
    print("PASS", len(names), "public theorem declarations,", len(modules), "module replays")

if __name__ == "__main__":
    main()
