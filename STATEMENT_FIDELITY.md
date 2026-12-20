# Statement fidelity

The [comparator](comparator.json) uses the root [Challenge](Challenge.lean) and [Solution](Solution.lean) in namespace CutSplitSA3.Palomar. The isolated template imports no project module. The solution transfers its structural hypotheses to the library and proves the two sum definitions agree with their library counterparts.

| Root target suffix | Quantification |
|---|---|
| doubling_mesh | Every natural N, with APExtremal r |
| universal_cut_31_40 | Every pair of natural lengths, with APExtremal r |
| nonlinear_telescoping_337_50 | Every finite horizon, with the displayed bounds and recurrence on rational sequences |
| universal_lower_bound_19897_2960 | Every rational-valued potential on the rationals satisfying the one-step bound for every admissible tuple |
| scalar_intercept_tightness | Every natural A, Q and m, as an equality after clearing denominators |

The [auxiliary template](lean/Challenge.lean) imports the core. Its [two solutions](lean/Solution.lean) combine selected consequences, including arithmetic checks. Historical identifiers are preserved for downstream references.

The two templates deliberately contain five and two proof holes respectively. They are excluded from the solution libraries. No challenge module is imported by either implementation. The release checker compares the seven theorem signatures in the repository's source format and the shared root definitions. It also checks the root list against the comparator and formalization metadata. Live dependency reports reject any axiom outside propext, Classical.choice and Quot.sound, including sorryAx.

These local checks do not establish external comparator acceptance or independently establish that the mathematical model captures any additional application. The [claims table](CLAIMS.md) identifies the separate real-interval application and the separate scalar companion.

## Rational recurrence

The separate [ScalarWitness](interval/ScalarWitness.lean) module quantifies over every rational trajectory subject to the transition, state and cap restrictions and every natural horizon. At cap 31/40 the sharpness equivalence fixes the slope at 337/50. The counterexample fixes it at zero. Neither trajectory is assumed to arise from interval maxima. The denominator 4 − d is positive because d < 2.
