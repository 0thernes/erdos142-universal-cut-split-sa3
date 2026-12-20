# Interval theorems and verification

## Sharp intercept for the scalar recurrence

[Proof in Lean](ScalarWitness.lean) · [Paper](ScalarWitness.pdf) · [LaTeX](ScalarWitness.tex)

For rational $A,C,\alpha$, let `Valid` mean that the recurrence in the note satisfies the bound $A+C\sum_{j<N}2d_j/(4-d_j)$ on total loss for every horizon and every admissible trajectory.

* `total` and `necessary` show that $A\ge1+\alpha$ is necessary for $1/2\le\alpha\le1$, for every slope. With $d_j=0$ and $b_j=2^{-j}$ the sum through index $n$ is $1+\alpha-2^{-n}$.
* `fixedSlope` proves sufficiency as well at $\alpha=31/40$ and $C=337/50$. The least scalar intercept is exactly $71/40$.
* `zeroSlope` disproves sufficiency for arbitrary slopes. At $C=0$, the choice $b_j=d_j=1$ and loss $1/2$ gives unbounded sums.

The finite identity in the standalone core checks the cleared arithmetic. This companion checks the hypotheses, horizon choice and quantifiers. The scalar witnesses need not be realized by progression-free sets. The interval question below uses a logarithmic charge and a smaller class of trajectories.

## Version 1.3.0

[Affine theorem](Affine.lean) · [Paper](Affine.pdf) · [LaTeX](Affine.tex) · [Small example](check_small.py)

For all $k\ge3$, all $a,H\ge0$ and the same closed shells as below, the upper bound is $81/50+(1783/150)\Delta$. This brings the additive interval at coefficient 14 to $[3/5,81/50]$. The proof uses a line valid at every length relative to any fixed positive base. For $H=t+3$ and $\Delta\le1/32$ the estimate saves an additional $2^{-t}/30$.

## Version 1.2.0

[Forward bound](Forward.lean) · [Paper](Forward.pdf) · [Source](Forward.tex) · [Exact small example](check_small.py)

At coefficient 14, §3 of the paper proves the upper bound 94417/56100 for the additive constant. The theorem `Forward.block` uses the same interval definitions as the earlier result below. The Dossier's rounded cut theorem supplies the complementary estimate with intercept 43/25 and slope 168/25. Use the smaller of the two upper bounds. The small example provides the lower bound 3/5.

## From a rational bound to the interval theorem

[Verification note](IntervalBridge.pdf) · [LaTeX](IntervalBridge.tex) · [Lean proof](IntervalBridge.lean) · [Input hashes](inputs.sha256)

Fix $k\ge 3$. Write $r_k(n)$ for the largest size of a subset of $\{0,\ldots,n-1\}$ containing no nonconstant arithmetic progression of length $k$. On a closed dyadic shell, compare the sum of the optima on two adjacent pieces with the optimum on their union.

$$
L_j=\max_{2^j\le x+y\le 2^{j+1}}\left(\frac{r_k(x)+r_k(y)}{r_k(x+y)}-1\right),
\qquad \Delta=\log\frac{2^H r_k(2^a)}{r_k(2^{a+H})}.
$$

Here $a,H,x,y$ are nonnegative integers. In particular, a cut may include an empty part. The logarithm is natural. The interval application gives

$$
L_j\le\frac{31}{40},\qquad
\Delta\le\sum_{i=0}^{H-1} L_{a+i}\le\frac{71}{40}+\frac{337}{50}\Delta.
$$

The constants and the rational theorem originate in the [December 15 certificate](https://github.com/0thernes/erdos142-universal-cut-split-sa3/tree/5032eb284dc5d962998fedff5eff7681e1c85a95/CutSplitSA3). This companion proves the substitution into the exact definitions in [Energy](https://github.com/0thernes/erdos-142-frontier-dossier/blob/8f3df2daa098843762d12d21efeaca2d1fa69f01/lab/dyadic_splits/Energy.lean).

| Lean declaration | Check |
|---|---|
| `IntervalBridge.laws` | Monotonicity, subadditivity and tight gluing hold for the actual maximum. |
| `IntervalBridge.cut` | An attained cut and positivity give the relative bound. |
| `IntervalBridge.interval` | Rational representatives preserve the maximum and the recurrence. The rational charge is bounded by a telescoping sum of real logarithms. |
| `IntervalBridge.issueTwo` | Nonnegative density drop permits the larger coefficient 14 in [Dossier issue 2](https://github.com/0thernes/erdos-142-frontier-dossier/issues/2). |

The optimum additive constant for interval maxima and the asymptotic formula in Erdős #142 remain open. Scalar optimality alone would not settle either question. This AI-assisted note is unrefereed. It makes no priority claim.

## Rebuild

Use Python 3.10 or later, Git, elan with Lean 4.35.0 and the two checkouts below. The core certificate still builds independently of Mathlib. The interval application uses Mathlib to work with real numbers and the interval definitions.

Run from the root of this repository with empty sibling destinations.

~~~sh
git clone https://github.com/0thernes/erdos-142-frontier-dossier.git ../dossier
git -C ../dossier checkout --detach 1f2ce09541a1b9e1afd17f9238d99274e04bd152
git clone https://github.com/leanprover-community/mathlib4.git ../mathlib4
git -C ../mathlib4 checkout --detach 56a005855ea17e0b0958f73ec801ae140b0a1679
(cd ../mathlib4 && lake exe cache get Mathlib.Combinatorics.Additive.AP.Three.Behrend Mathlib.Analysis.SpecificLimits.Normed)
python3 -B interval/test_reports.py
python3 -B interval/check_small.py
python3 -B interval/replay_bridge.py --dossier ../dossier --mathlib ../mathlib4
(cd interval && tectonic IntervalBridge.tex && tectonic Forward.tex && tectonic Affine.tex && tectonic ScalarWitness.tex)
~~~

The [replay](replay_bridge.py) checks LF-normalized SHA-256 digests of the 25 inputs, rebuilds them and all four companions from source in a temporary directory, and checks the 21 dependency reports. The parser requires the exact sequence of declarations and rejects repeated, missing, unrecognized and out-of-policy reports. Only propositional extensionality, classical choice and quotient soundness are allowed. The existing core workflow has a separate scope. A clean build of the application requires the command above.
