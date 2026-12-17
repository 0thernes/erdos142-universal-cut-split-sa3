# Independent Replication Protocol — `CutSplitSA3`

## Prerequisites
- Lean 4 toolchain: `leanprover/lean4:v4.35.0` (zero Mathlib required!)
- Independent Rust kernel (optional, bundled with Lean 4.35.0 multi-kernel tools): `leanexport` + `nanoda_bin`
- Tectonic (for PDF rebuild): `tectonic -X compile paper/main.tex --outdir paper/build`

## 1. Build and Multi-Kernel Verify Lean 4 Proofs
```bash
lake build && lake env lean -DwarningAsError=true CutSplitSA3/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh CutSplitSA3
```
Expected result: exit code `0`, zero warnings, zero `sorry`, axioms strictly within:
`Strictly within [propext, Classical.choice, Quot.sound] (13/13 main theorems; 4 theorems depend on ZERO axioms [])`.

## 2. Run Independent Non-Lean Oracle
```bash
python3 scripts/verify_cut_split_sa3.py
```

## 3. Verify Cryptographic Checksums
```bash
sha256sum -c CHECKSUMS.sha256
```

## Interval application

Follow the [pinned rebuild](interval/README.md#rebuild) for the real interval theorem. The standalone checks above cover the original core only.

The same replay rebuilds [Forward.lean](interval/Forward.lean) against the pinned rounded cuts sources. Run `python3 -B interval/check_small.py` to verify the lower witness independently of Lean. Expect 60 finite block checks and a witness of 3/5. Positive log drops in this finite test use floating point. The universal inequality uses Lean real numbers.

The same command now rebuilds Affine.lean as well. The small checker also tests 1,088 exact affine comparisons and rejects a proposed replacement of 13/30 by 29/100 at k = 3, m = 10, x = 5.
