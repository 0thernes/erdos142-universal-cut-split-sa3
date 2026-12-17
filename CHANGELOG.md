# Changelog

## [1.3.0] - 2026-12-17

- Bound every interval maximum by the affine line of slope r(m)/m and intercept 13r(m)/30.
- Improve the block bound to 81/50 + (1783/150)Δ. Prove a further finite saving for blocks of length at least three with Δ ≤ 1/32.
- Verify 28 modules and 17 dependency reports. Test the affine line on 1,088 exact comparisons, including all positive bases up to 16 and indices 0 through 16 for k = 3 through 6.

## [1.2.0] - 2026-12-17

- Prove an additive bound of 94417/56100 at coefficient 14 for actual interval maxima. Include the 64-fold endpoint argument and the finite-block proof.
- Pin the rounded cuts dependency, check ten declaration reports across both applications and test the 3/5 witness by exhaustive enumeration.

## [1.1.0] - 2026-12-17

- Apply the rational split certificate to actual progression-free interval maxima in Lean with pinned Mathlib. Include the paper, inputs and replay.
- Distinguish the standalone library from the application in the claims and verification instructions.
- Align the source, Lake and citation versions. The prior v1.0.1 tag and later main-branch metadata commits have separate revisions.

## [1.0.0] - 2026-12-15
### Added
- Complete zero-Mathlib Lean 4.35.0 formalization (`CutSplitSA3`) resolving Anomalies #14, #27, #28, and #36 (High-Strangeness Frontier of Erdős Problem #142).
- Multi-kernel verification (`lean`, `leanchecker --fresh`, `leanexport` + `nanoda_bin` Rust kernel) and live negative tamper test.
- Independent non-Lean verification oracle (`python3 scripts/verify_cut_split_sa3.py`).
- Publication-grade AMS-LaTeX preprint (`paper/main.tex`), frozen PDF (`dist/Donahue_2026_Universal_Cut_Split_SA3_L3.pdf`), and clean arXiv tarball (`dist/arxiv_submission.tar.gz`).
- Palomar v0.4 bundle (`lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`) and Build Standard v1.2.0 metadata.
