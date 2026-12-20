# Interpretation and open questions

* The results bound split losses. This AI-assisted preprint makes no claim of a solution to [Erdős problem 142](https://www.erdosproblems.com/142), priority, or external peer review.
* The standalone cut proof assumes three structural properties. The [interval application](interval/IntervalBridge.lean) proves those properties for progression-free interval maxima when k ≥ 3.
* The two-step obstruction quantifies over functions from the rationals to the rationals and all admissible steps. Realizing every such step with actual sets is unproved. The numerical difference between sufficient and necessary slopes remains. Comparisons across different caps do not establish optimality.
* The core identity concerns natural numbers. The [scalar companion](interval/ScalarWitness.pdf) verifies the limiting deduction over rational trajectories in Lean. Its extremal sequence need not come from actual sets. The actual-interval witness gives a separate necessary additive constant of 3/5. The exact best constant at coefficient 14 is unresolved here.
* The optimization examples check only integer identities and inequalities. Deducing a hierarchy separation needs the precise optimization problems, a map from coefficients to feasible solutions, objective identities, and appropriate positivity proofs. The repository does not supply those implications. Earlier distribution language about optimization records and percentages is unsupported by these Lean statements.
* A digest detects changed bytes against a trusted reference. It cannot establish authorship, a deposit date, independent mathematical review, or coverage of external computations. See [archive evidence](ARCHIVE.md).

Alexander Stephen Donahue is the named author. AI tools assisted with mathematical exploration, Lean, Python, writing, typesetting and this audit. The current verification commands and historical records have different scopes.
