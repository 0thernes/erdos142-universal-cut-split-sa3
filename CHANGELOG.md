# Changelog

## [1.0.0] - 2026-12-15
### Added
- Complete zero-Mathlib Lean 4.35.0 formalization (`CutSplitSA3`) resolving Anomalies #14, #27, #28, and #36 (High-Strangeness Frontier of Erdős Problem #142).
- Multi-kernel verification (`lean`, `leanchecker --fresh`, `leanexport` + `nanoda_bin` Rust kernel) and live negative tamper test.
- Independent non-Lean verification oracle (`python3 scripts/verify_cut_split_sa3.py`).
- Publication-grade AMS-LaTeX preprint (`paper/main.tex`), frozen PDF (`dist/Donahue_2026_Universal_Cut_Split_SA3_L3.pdf`), and clean arXiv tarball (`dist/arxiv_submission.tar.gz`).
- Palomar v0.4 bundle (`lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`) and Build Standard v1.2.0 metadata.
