# Reproduce the checks

Use a clean Git checkout with LF text files, Python 3.11 or later and elan with the [pinned Lean toolchain](lean-toolchain). From the root, record the revision before testing.

~~~sh
git rev-parse HEAD
git status --short
python3 -B -O scripts/check_release.py
python3 -B -O scripts/test_release.py
lake build
lake env leanchecker --fresh Solution
lake env leanchecker --fresh CutSplitSA3
lake env lean -DwarningAsError=true CutSplitSA3/VerifyAxioms.lean
lake env lean -DwarningAsError=true lean/Solution.lean
python3 -B -O scripts/check_release.py --lean
~~~

The default Lake build includes the core and the five root targets. The live check verifies 13 core, five root and two auxiliary reports by name and allowed dependencies. The 13 core dependency sets must also match [the checked-in list](axioms.txt). The six test groups include wrong metadata, a stale identity, an altered theorem, an unexpected axiom and incomplete manifests. For a proposed release add the flag --tag with the proposed v-prefixed version to check_release.py. Run the metadata check before regenerating any files. It uses the Git inventory and cannot run on a source ZIP alone.

The templates have intentional holes. To check their syntax separately, expect five and two placeholder warnings.

~~~sh
lake build Challenge
LEAN_PATH="" lean Challenge.lean
lake env lean lean/Challenge.lean
~~~

## Independent computations

~~~sh
python3 -B -O scripts/verify_cut_split_sa3.py
python3 -B -O interval/check_small.py
~~~

The first script checks the weighted mesh for 54 residue classes, a two-step obstruction, and a rational polynomial certificate on 17 initial intervals with 111 final pieces. It also samples 10,201 pairs and rejects 67/10 for the displayed potential. The [paper](paper/main.tex) gives the reduction justifying the finite polynomial test. The mesh check covers the doubling lemma. The ordered cut case analysis is in Lean.

The second script enumerates small progression-free sets and checks the zero-drop witness, 1,088 affine comparisons and 60 blocks. It encloses logarithms by a rational series and a geometric tail bound. The proposed replacement 29/100 fails at k = 3, m = 10, x = 5.

## Interval proofs and papers

Follow the [pinned Mathlib and Dossier rebuild](interval/README.md#rebuild) for 25 inputs, four companion modules and 21 additional dependency reports. The core build alone does not check them. To typeset the five manuscripts with Tectonic without overwriting tracked PDFs, run the following in a shell from the root.

~~~sh
mkdir -p paper/build
for tex in paper/main.tex interval/IntervalBridge.tex interval/Forward.tex interval/Affine.tex interval/ScalarWitness.tex
do
  tectonic --outdir paper/build "$tex" || exit 1
done
~~~

PDF timestamps and toolchains can change binary output. Inspect the rendered pages and the log. The historical material in [dist](dist/) has a separate [archive guide](ARCHIVE.md).
