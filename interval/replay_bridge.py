"""Build the bridge, forward affine bounds and scalar witness in a fresh directory."""
from pathlib import Path
import argparse
import hashlib
import os
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
DYADIC = "Extremal RampCriterion Cuts Curvature Envelopes Sampling Blocks Interval LogBudget Moment EverySplit Energy".split()
TRIPLE = "Gluing Three LogStep Charge Ratios BlockSeven SmallSide Pair Endpoint".split()
CUT = ["CutSplitSA3/UniversalCut", "CutSplitSA3/DyadicSlopeAndTightness"]
NAMES = ["laws", "cut", "interval", "issueTwo"]


def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def check_reports(output, namespace, names):
    """Accept exactly the requested qualified declarations, once each."""
    pat = re.compile(r"'([^'\n]+)' (?:does not depend on any axioms|"
                     r"depends on axioms:\s*\[([^\]]+)\])")
    check(not pat.sub("", output).strip(), "Unrecognized Lean output")
    entries = pat.findall(output)
    expected = [namespace + "." + name for name in names]
    check(len(expected) == len(set(expected)), "Duplicate target")
    check([n for n, _ in entries] == expected, "Unexpected dependency reports for " + namespace)
    for name, raw in entries:
        deps = [a.strip() for a in raw.split(",")] if raw else []
        check(len(set(deps)) == len(deps), "Repeated axiom for " + name)
        check(set(deps) <= {"propext", "Classical.choice", "Quot.sound"},
              "Unexpected axiom for " + name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", required=True, type=Path)
    parser.add_argument("--dossier", required=True, type=Path)
    parser.add_argument("--cut", type=Path, default=HERE.parent)
    parser.add_argument("--lean", default="lean", help="Lean executable or elan proxy")
    args = parser.parse_args()
    lib = args.mathlib.resolve()
    lab = args.dossier.resolve() / "lab"
    paths = {k: lab/"dyadic_splits" for k in DYADIC}
    paths.update({k: lab/"three_part_splits" for k in TRIPLE})
    paths.update({k: args.cut.resolve() for k in CUT})
    paths.update({k: lab/"rounded_cuts" for k in ["MeshCut","IntervalCut"]})
    reports = {"IntervalBridge": NAMES,
               "Forward": ["short","growth","shell2","shell4","discount","block"],
               "Affine": ["line","copies_gap","shell","discount","refined","block","slope14"],
               "ScalarWitness": ["total","necessary","fixedSlope","zeroSlope"]}
    paths.update({k: HERE for k in reports})
    checksums = (HERE/"inputs.sha256").read_text("utf8").splitlines()
    expected = {name: h for h, name in (l.split() for l in checksums)}
    check(len(expected) == len(checksums), "Duplicate input path")
    check(set(expected) == {k+".lean" for k in paths if k not in reports}, "input list")
    env = dict(os.environ, ELAN_TOOLCHAIN="leanprover/lean4:v4.35.0", LEAN_NUM_THREADS="1")
    def run(cmd, cwd):
        p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, encoding="utf8")
        check(p.returncode == 0, p.stdout or f"Exit {p.returncode} for {cmd}")
        return p.stdout.strip()
    check(run(["git","rev-parse","HEAD"],lib) == MATHLIB, "Mathlib revision")
    check(not run(["git","--no-optional-locks","status","--porcelain","--untracked-files=no"],lib),
          "Mathlib has tracked edits")
    version = run([args.lean,"--version"],HERE)
    check("version 4.35.0," in version, version)
    print("Lean 4.35.0, Mathlib", MATHLIB, flush=True)
    with tempfile.TemporaryDirectory(dir=HERE, prefix="build-") as folder:
        work = Path(folder)
        deps = [lib, *sorted((lib/".lake/packages").iterdir())]
        paths_lean = [work] + [p/".lake/build/lib/lean" for p in deps]
        env["LEAN_PATH"] = os.pathsep.join(str(p) for p in paths_lean if p.is_dir())
        env["LEAN_SRC_PATH"] = str(work)
        env.update(TMP=str(work), TEMP=str(work), TMPDIR=str(work))
        for k,folder in paths.items():
            name = k + ".lean"
            raw = (folder/name).read_bytes().replace(b"\r\n",b"\n")
            digest = hashlib.sha256(raw).hexdigest()
            if k not in reports:
                check(digest == expected[name], "Upstream source changed: "+name)
            dest = work/name
            dest.parent.mkdir(exist_ok=True)
            dest.write_bytes(raw)
            print(digest, name, flush=True)
            output = run([args.lean, "-j1", "-DwarningAsError=true","-o",k+".olean",name],work)
            if k in reports:
                print(output)
                namespace = "AffineCut" if k == "Affine" else k
                check_reports(output, namespace, reports[k])
        print("PASS",len(paths),"modules rebuilt from source and",
              sum(map(len, reports.values())), "dependency reports checked.")


if __name__ == "__main__":
    main()
