# Claims and evidence

The standalone theorems use Lean 4.35.0. The separate interval applications also use pinned Mathlib and Dossier sources. See [replication](REPLICATION.md) and the [limits of interpretation](LIMITATIONS.md).

| ID | Scope and conclusion | Evidence |
|---|---|---|
| C1 | For monotone subadditive r on natural numbers satisfying packing, 160r(N) ≤ 137r(2N) and 40(r(x)+r(y)) ≤ 71r(x+y) for every N,x,y. The ordered cut proof handles seven branches including the exceptional pair. | [UniversalCut](CutSplitSA3/UniversalCut.lean) |
| C2 | Under the rational recurrence and cap 31/40, the finite sum of losses is at most 71/40 plus 337/50 times the sum of 2d/(4−d). | [nonlinear_telescoping_337_50](CutSplitSA3/DyadicSlopeAndTightness.lean) |
| C3 | Every potential valid on all admissible steps has slope at least 19897/2960. The core identity is finite. [ScalarWitness](interval/ScalarWitness.lean) proves necessity of 1+α for caps in [1/2,1]. At cap 31/40 and slope 337/50 this is sufficient. At slope zero no finite intercept works. | [Lower bound and finite identity](CutSplitSA3/DyadicSlopeAndTightness.lean) · [Paper](paper/main.pdf) |
| C4 | The twelve listed integers sum to zero. The gap between the two rationals is 9704/9981675. The specified 23A/B lies strictly between 6.025723 and 6.025724. These are arithmetic statements. | [SA3AndLasserre23](CutSplitSA3/SA3AndLasserre23.lean) |
| C5 | Independent rational checks cover mesh balance and rounding, the one-step inequality via piecewise cubics, the closed cycle, and numerical comparisons. The grid is a regression test. | [Python](scripts/verify_cut_split_sa3.py) · [Reduction](paper/main.tex) |
| C6 | Actual interval maxima for k ≥ 3 satisfy the structural laws and the logarithmic bound 71/40 + (337/50)Δ. | [IntervalBridge](interval/IntervalBridge.lean) |
| C7 | For actual maxima the block sum is between Δ and 94417/56100 + 14Δ. | [Forward.block](interval/Forward.lean) |
| C8 | For k = 3 the split (5,5) in the shell [8,16] gives loss 3/5 at zero logarithmic drop. | [Finite exhaustive check](interval/check_small.py) |
| C9 | For positive m and nonnegative x, r(x) ≤ (x/m + 13/30)r(m). The block upper bound is 81/50 + (1783/150)Δ. When H ≥ 3 and Δ ≤ 1/32 subtract a further 2^(3−H)/30. | [AffineCut.line, block and refined](interval/Affine.lean) |

The bound 43/25 + (168/25)Δ is imported from the [pinned rounded cuts study](https://github.com/0thernes/erdos-142-frontier-dossier/tree/1f2ce09541a1b9e1afd17f9238d99274e04bd152/lab/rounded_cuts). The core cut bound converts to a relative loss only when the denominator is positive.
