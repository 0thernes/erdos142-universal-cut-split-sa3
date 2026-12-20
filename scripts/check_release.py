"""Fail-closed checks for this package's metadata, Git inventory and Lean reports.

Python 3.11+, standard library. The small text checks are specific to the
formats used in this repository. They do not implement general YAML or Lean parsers.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "CHECKSUMS.sha256"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
TARGETS = ["CutSplitSA3.Palomar.target_" + suffix for suffix in (
    "doubling_mesh", "universal_cut_31_40", "nonlinear_telescoping_337_50",
    "universal_lower_bound_19897_2960", "scalar_intercept_tightness")]
AUX = ["Challenge.universal_cut_and_dyadic_record",
       "Challenge.tightness_sa3_and_lasserre23"]


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def read(name):
    return (ROOT / name).read_text(encoding="utf-8")


def run(cmd, source=None):
    result = subprocess.run(cmd, cwd=ROOT, input=source, capture_output=True,
                            encoding="utf-8", errors="strict", check=False)
    output = result.stdout + result.stderr
    require(result.returncode == 0, output or str(cmd))
    return output


def unique(pairs):
    obj = {}
    for key, value in pairs:
        require(key not in obj, f"Duplicate JSON field {key}")
        obj[key] = value
    return obj


def field(cff, name):
    matches = re.findall(r'^ *(?:- )?' + re.escape(name) + r': "([^"\n]+)" *$', cff, re.M)
    require(len(matches) == 1, f"Expected one quoted {name}")
    return matches[0]


def metadata(version, cff, zen, lake, tag):
    require(re.fullmatch(r"\d+\.\d+\.\d+", version), "Malformed VERSION")
    require(version == field(cff, "version") == zen["version"] == lake["version"],
            "Source, citation, Zenodo and Lake versions must agree")
    require(tag is None or tag == "v" + version, "Mismatched release tag")
    require(field(cff, "title") == zen["title"], "Inconsistent title")
    require(len(zen["creators"]) == 1, "Review creator list")
    author = zen["creators"][0]
    require(field(cff, "orcid") == "https://orcid.org/" + author["orcid"], "ORCID mismatch")
    require(field(cff, "family-names") + ", " + field(cff, "given-names") == author["name"],
            "Inconsistent creator")
    require(field(cff, "affiliation") == author["affiliation"], "Affiliation mismatch")
    require(field(cff, "license") == zen["license"], "Code license mismatch")
    links = zen["related_identifiers"]
    require(any(x["identifier"] == field(cff, "repository-code") for x in links),
            "Missing repository link")
    require(all(x["relation"].casefold() != "isidenticalto" for x in links),
            "Do not reuse a fixed archive identity in the release template")


def manifest(text, tracked):
    found = {}
    for line in text.splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        require(match, f"Invalid manifest entry {line!r}")
        digest, name = match.groups()
        require(name not in found, f"Duplicate path {name}")
        found[name] = digest
    require(MANIFEST in tracked, "Manifest must be tracked")
    diff = set(found) ^ (tracked - {MANIFEST})
    require(not diff, f"Git inventory mismatch {sorted(diff)}")
    for name, digest in found.items():
        path = ROOT / name
        require(path.is_file() and not path.is_symlink(), f"Invalid file {name}")
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, f"Changed file {name}")


def signatures(text):
    return re.findall(r"^theorem (\w+)(.*?)(?= :=)", text, flags=re.M | re.S)


def same_statements(challenge, solution, expected):
    statements = signatures(challenge)
    require([name for name, _ in statements] == [n.split(".")[-1] for n in expected],
            "Missing or unexpected challenge statement")
    require(statements == signatures(solution), "Theorem signatures changed")
    require(len(re.findall(r"^  sorry$", challenge, re.M)) == len(expected),
            "Unexpected template layout")


def statements():
    config = json.loads(read("comparator.json"), object_pairs_hook=unique)
    require((config["challenge_module"], config["solution_module"]) == ("Challenge", "Solution"),
            "Unexpected root module")
    require(config["theorem_names"] == TARGETS, "Comparator target list changed")
    require(set(config["permitted_axioms"]) == ALLOWED, "Unexpected comparator policy")
    require(re.findall(r"^  - declaration: (\S+)$", read("formalization.yaml"), re.M) == TARGETS,
            "Formalization target list changed")
    for prefix, expected in (("", TARGETS), ("lean/", AUX)):
        challenge, solution = (read(prefix + name + ".lean") for name in ("Challenge", "Solution"))
        same_statements(challenge, solution, expected)
        if not prefix:
            require(not re.search(r"^\s*(?:public )?import ", challenge, re.M), "Root import")
            block = r"^structure APExtremal .*?geomTailSum n \+ 1$"
            definitions = re.findall(block, challenge, re.S | re.M)
            require(len(definitions) == 1 and definitions == re.findall(block, solution, re.S | re.M),
                    "Shared definitions changed")
    return re.findall(r"^#print axioms (\S+)$", read("CutSplitSA3/VerifyAxioms.lean"), re.M)


def reports(output, expected):
    pattern = r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
    entries = re.findall(pattern, output)
    require(len(expected) == len(set(expected)) and [n for n, _ in entries] == expected,
            "Missing, repeated or unexpected Lean report\n" + output)
    require(not re.sub(pattern, "", output).strip(), "Unparsed Lean output\n" + output)
    result = {}
    for name, axioms in entries:
        listed = [a.strip() for a in axioms.split(",")] if axioms else []
        deps = set(listed)
        require(len(deps) == len(listed), f"Duplicate axiom for {name}")
        require(deps <= ALLOWED, f"{name} uses {deps - ALLOWED}")
        result[name] = deps
    return result


def lean(core):
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"]
    for source, expected in (("import CutSplitSA3\n", core),
                             ("import Solution\n", TARGETS),
                             (read("lean/Solution.lean") + "\n", AUX)):
        source += "".join(f"#print axioms {name}\n" for name in expected)
        output = run(cmd, source)
        deps = reports(output, expected)
        if expected == core:
            require(deps == reports(read("axioms.txt"), core), "Core dependency drift")
        print(output.strip())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", help="check a proposed release tag, e.g. v1.3.0")
    parser.add_argument("--lean", action="store_true", help="audit live reports after lake build")
    args = parser.parse_args()
    metadata(read("VERSION").strip().removeprefix("v"), read("CITATION.cff"),
             json.loads(read(".zenodo.json"), object_pairs_hook=unique),
             tomllib.loads(read("lakefile.toml")), args.tag)
    core = statements()
    require(len(core) == 13, "Expected 13 core reports")
    reports(read("axioms.txt"), core)
    tracked = set(run(["git", "ls-files", "-z"]).rstrip("\0").split("\0"))
    manifest(read(MANIFEST), tracked)
    print(f"Matched metadata, seven statements and {len(tracked)-1} tracked file digests.")
    if args.lean:
        lean(core)
        print("Checked 13 core, five root and two auxiliary axiom reports.")


if __name__ == "__main__":
    main()
