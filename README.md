# Dyadic split losses for progression-free intervals

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-universal-cut-split-sa3](https://github.com/0thernes/erdos142-universal-cut-split-sa3)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Version 1.4.0** · Lean 4.35.0 · The standalone library uses Lean core. The [interval application](interval/README.md) also uses pinned Mathlib.

[Revised core paper](paper/main.pdf) · [TeX](paper/main.tex) · [Claims and evidence](CLAIMS.md) · [Reproduce](REPLICATION.md) · [Archive corrections](ARCHIVE.md)

## The additive constant at coefficient 14

[Lean theorem](interval/Affine.lean) · [Paper](interval/Affine.pdf) · [LaTeX source](interval/Affine.tex) · [Replay](interval/README.md#rebuild) · [Finite witness](interval/check_small.py)

For $k\ge3$, let $r_k(n)$ be the maximum size of a subset of an interval of length $n$ containing no nonconstant $k$-term arithmetic progression. On a closed shell, $L_j$ is the largest value of $(r_k(x)+r_k(y))/r_k(x+y)-1$ for $2^j\le x+y\le2^{j+1}$. Either piece may be empty. For nonnegative integers $a,H$ set $\Delta=\log(2^H r_k(2^a)/r_k(2^{a+H}))$. Then

$$
\Delta\le\sum_{i=0}^{H-1}L_{a+i}\le\min\left\{\frac{43}{25}+\frac{168}{25}\Delta,\ \frac{81}{50}+\frac{1783}{150}\Delta\right\}.
$$

The [rounded cuts study](https://github.com/0thernes/erdos-142-frontier-dossier/tree/1f2ce09541a1b9e1afd17f9238d99274e04bd152/lab/rounded_cuts) supplies the first upper bound and the shell cap $18/25$. The v1.3.0 application proves the second. For every $m\ge1$ and $x\ge0$, the [affine estimate](interval/Affine.lean) gives $r_k(x)\le(x/m+13/30)r_k(m)$. Applying it to each part and the unused endpoint length improves the [previous proof](interval/Forward.pdf). Use the affine bound for $\Delta<3/155$ and the rounded bound for larger drops.

When $H\ge3$ and $\Delta\le1/32$, the affine bound admits a further subtraction of $2^{3-H}/30$.

At coefficient 14, the results here put the best uniform additive constant in $[3/5,81/50]$. At $k=3$, the cut $(5,5)$ in the shell $[8,16]$ gives the lower bound with zero drop. The exact optimum, pointwise doubling convergence and the asymptotic equivalent remain open. No priority claim is made.

## Earlier interval application


For fixed $k\ge3$, let $r_k(n)$ be the largest size of a subset of an interval of length $n$ with no nonconstant $k$-term arithmetic progression. Optimizing two pieces separately can overestimate the answer. The worst relative overestimate $L_j$ over cuts with total length in $[2^j,2^{j+1}]$ satisfies

$$
L_j\le\frac{31}{40},\qquad
\Delta\le\sum_{i=0}^{H-1}L_{a+i}\le\frac{71}{40}+\frac{337}{50}\Delta,
\qquad \Delta=\log\frac{2^H r_k(2^a)}{r_k(2^{a+H})}.
$$

[Proof in Lean](interval/IntervalBridge.lean) · [Two-page note](interval/IntervalBridge.pdf) · [LaTeX](interval/IntervalBridge.tex) · [Rebuild](interval/README.md#rebuild) · [Dossier issue 2](https://github.com/0thernes/erdos-142-frontier-dossier/issues/2)

The v1.1.0 application checks the hypotheses of the earlier rational certificate using the Dossier's interval definitions. It also proves the comparison with logarithmic density loss. The constants already appeared in the original study. Optimality for actual sets, the asymptotic formula and priority remain unsettled.

## Standalone proof and checks

The [core library](CutSplitSA3/) treats a function satisfying three structural laws and a separate rational recurrence. The recurrence has cap 31/40. A two-step cycle gives the necessary slope 19897/2960 for any universal one-step potential, and an explicit potential works at 337/50. The difference remains unresolved here. Neither number asserts an optimum for actual sets.

With Git, Python 3.11+ and Lean 4.35.0, run from a clean checkout.

~~~sh
lake build
python3 -B -O scripts/check_release.py --lean
python3 -B -O scripts/test_release.py
python3 -B -O scripts/verify_cut_split_sa3.py
python3 -B -O interval/check_small.py
~~~

The [full instructions](REPLICATION.md) include fresh kernel replay and the [separate Mathlib build](interval/README.md#rebuild). The [root solution](Solution.lean) proves the five [comparator targets](comparator.json). The two [auxiliary statements](lean/Solution.lean) have a different scope. See [statement fidelity](STATEMENT_FIDELITY.md).

The examples about Sherali–Adams and Lasserre verify arithmetic on supplied numbers. A proof of separation would require further evidence. See [limitations](LIMITATIONS.md) and the [historical archive guide](ARCHIVE.md) before relying on earlier wording in the distribution files.

## The exact scalar intercept

For the rational recurrence at cap $31/40$ and slope $337/50$, an intercept $A$ works for every horizon **if and only if** $A\ge71/40$. A zero-charge trajectory proves necessity. The same intercept cannot work at every slope. At slope zero, even a constant sequence of losses $1/2$ has unbounded total. The actual interval problem has extra constraints.

[Theorem and counterexample](interval/ScalarWitness.lean) · [Paper](interval/ScalarWitness.pdf) · [Source](interval/ScalarWitness.tex) · [Replay](interval/README.md#rebuild)

## Licensing

Alexander Stephen Donahue. [Apache-2.0](LICENSE) for code and [CC BY 4.0](LICENSE-DOCS) for documentation and manuscripts. This research and its verification tools were developed with AI assistance.
