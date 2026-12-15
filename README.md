# Universal 31/40 Cut Bound, 337/50 Dyadic Slope, SA_3 Tie-Break & L_3^+(Z_23)

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-universal-cut-split-sa3](https://github.com/0thernes/erdos142-universal-cut-split-sa3)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Standalone, zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`).  
**Scope:** Anomalies #14, #27, #28, and #36 (High-Strangeness Frontier of Erdős Problem #142).

---

## 5-Second Axiom & Verification Audit

Run:
```bash
lake build && lake env lean -DwarningAsError=true CutSplitSA3/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh CutSplitSA3
```

Verbatim `#print axioms` output (`CutSplitSA3/VerifyAxioms.lean`):
```text
'CutSplitSA3.UniversalCut.doubling_mesh' depends on axioms: [propext, Quot.sound]
'CutSplitSA3.UniversalCut.universal_cut_thirty_one_fortieths' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutSplitSA3.UniversalCut.strictly_beats_pair_and_dossier2' does not depend on any axioms
'CutSplitSA3.DyadicSlopeAndTightness.phi3_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutSplitSA3.DyadicSlopeAndTightness.all36_verified' depends on axioms: [propext, Classical.choice, Quot.sound]
'CutSplitSA3.DyadicSlopeAndTightness.nonlinear_charge_bound_337_50' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CutSplitSA3.DyadicSlopeAndTightness.nonlinear_telescoping_337_50' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CutSplitSA3.DyadicSlopeAndTightness.universal_nonlinear_lower_bound_31_40' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CutSplitSA3.DyadicSlopeAndTightness.scalar_intercept_tightness' depends on axioms: [propext, Quot.sound]
'CutSplitSA3.DyadicSlopeAndTightness.strict_wave3_dyadic_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CutSplitSA3.SA3AndLasserre23.sa3_refined_12triple_and_gap_exact' does not depend on any axioms
'CutSplitSA3.SA3AndLasserre23.lasserre3_z23_strict_separation' does not depend on any axioms
'CutSplitSA3.SA3AndLasserre23.wave3_dyadic_slope_and_intercept_world_records' does not depend on any axioms
```

See `VERIFICATION_RECEIPT.txt` for verbatim multi-kernel (`lean`, `leanchecker --fresh`, `nanoda_bin` Rust kernel, and live negative tamper test) logs.

---

## Package Contents

- **Lean 4.35.0 Library:** `CutSplitSA3.lean` and `CutSplitSA3/*.lean` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Palomar v0.4 Targets:** `lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`
- **White Paper:** `paper/main.tex` · Frozen PDF: `dist/Donahue_2026_Universal_Cut_Split_SA3_L3.pdf` · arXiv Tarball: `dist/arxiv_submission.tar.gz`
- **Build Standard v1.2.0 Metadata:** `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `LICENSE` (Apache-2.0), `LICENSE-DOCS` (CC-BY-4.0), `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
