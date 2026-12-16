# Smoothed analysis of exact semidefinite feasibility

This repository contains a Lean 4 proof of **Theorem 1** of *Smoothed Analysis of Exact Semidefinite Feasibility under Partial Bit Randomization*. The algorithms decide primal and dual feasibility **exactly on every realization**. The polynomial bound is on their **expected running time**.

[Read the theorem in Lean](SmoothedSDP/PaperTheorem.lean#L16) · [Build and check the proof](#build-and-check-the-proof) · [Compare the statement with the paper](#compare-the-statement-with-the-paper) · [Proof guide](#proof-guide)

## Theorem 1

Fix rational symmetric matrices $A_0,\bar A_1,\ldots,\bar A_m$ of order $n$ and a rational vector $b$ of length $m$. Assume $n\ge 2$ and $`1\le m < d=n(n+1)/2`$. Set $A_i=\bar A_i+U_i$ for $1\le i\le m$. Draw all $md$ upper triangular entries of the $U_i$ independently and uniformly from $`\{0,\ldots,2^\ell-1\}`$ and fill in the lower triangles by symmetry.

The two decision problems are

```math
\text{(P)}\qquad \exists X\in\mathbb S^n,\quad X\succeq 0,\quad
\mathrm{tr}(A_i X)=b_i \quad (1\le i\le m),
```

```math
\text{(D)}\qquad \exists x\in\mathbb R^m,\quad A_0+\sum_{i=1}^m x_iA_i\succeq 0.
```

There are absolute constants $C>0$ and $p\in\mathbb N$ and two deterministic multitape Turing machines, one for each question. Whenever $\ell\ge C\log_2 n$, each machine halts with the correct answer on every draw, and its mean number of steps satisfies

```math
\mathbb E_U[T]\le (2N)^p,\qquad
N=\mathrm{size}(n,m,A_0,b,\bar A_1,\ldots,\bar A_m)+md\ell.
```

Here $\mathrm{size}$ is the length of the [dense binary encoding](SmoothedSDP/DenseCode.lean). The machines receive only the realized data $(n,m,A_0,b,A_1,\ldots,A_m)$. The constants and the machines are fixed before the dimensions, rational data and grid are chosen.

In [`SmoothedSDP.theorem1_paper`](SmoothedSDP/PaperTheorem.lean#L16), `dual = false` selects [(P)](SmoothedSDP/VerifiedTheorem.lean#L127) and `dual = true` selects [(D)](SmoothedSDP/VerifiedTheorem.lean#L132). The last inequality averages the first halting time over the finite product of all draws. The result is an existence theorem. This repository supplies proofs, with no numerical solver interface.

## Build and check the proof

Install [elan](https://github.com/leanprover/elan) and Git. The [toolchain](lean-toolchain) selects Lean 4.31.0, and the [Lake manifest](lake-manifest.json) pins Mathlib and its dependencies. Run the following commands in a POSIX shell.

```sh
git clone https://github.com/TTYmath/SDPFeasibility_Lean.git
cd SDPFeasibility_Lean
lake exe cache get
lake build SmoothedSDP.PaperTheorem
lake env lean Check.lean
```

[Check.lean](Check.lean) prints the main statements and their axiom dependencies. For the paper statement, expect

```text
'SmoothedSDP.theorem1_paper' depends on axioms: [propext, Classical.choice, Quot.sound]
```

For the full library and the separate comparison with the manuscript, run both scripts from the repository root.

```sh
./verify.sh
./audit/verify.sh
```

* [`verify.sh`](verify.sh) builds the entire project, runs [Audit.lean](Audit.lean) and replays the project modules with Lean's `leanchecker`. The audit checks the axioms of every project theorem and checks that the final result has no external solver hypotheses.
* [`audit/verify.sh`](audit/verify.sh) compiles the second statement and its proofs with warnings treated as errors, checks their axioms, and replays them. It then runs `leanchecker --fresh` on the audit and its imports. Use `FRESH=0 ./audit/verify.sh` to skip only this last, more expensive replay.

The scripts finish with `All checks passed.` and `Correspondence checks passed.` respectively. Both use the pinned Lean kernel. To limit parallelism, run `export LEAN_NUM_THREADS=2` before invoking Lake or either script.

## Compare the statement with the paper

Start with [`Fidelity.Manuscript`](audit/Statement.lean#L61). It specifies the perturbations by upper triangular coordinates, expands positive semidefiniteness into quadratic inequalities and writes the average with denominator $2^{md\ell}$. The specification and its [binary encoding](audit/CodeModel.lean) and [machine model](audit/TapeModel.lean) do not import `SmoothedSDP`.

[`Fidelity.manuscript_verified`](audit/Correspondence.lean#L80) derives this statement from `theorem1_paper`. The proof checks the [grid distribution](audit/GridAudit.lean), [feasibility predicates](audit/Semidefinite.lean), [input bits](audit/CodeBridge.lean), [first halting time](audit/TapeBridge.lean) and [mean bound](audit/Correspondence.lean#L48). This is a second formulation of the result. It shares the mathematical proof of Theorem 1.

For a concrete test of exactness, consider

```math
\begin{pmatrix}
0 & 1 \\
1 & x
\end{pmatrix}\succeq 0.
```

The determinant is $-1$ for every $x$. Changing the top-left entry to any $\delta>0$ makes $x=1/\delta$ feasible. [Boundary.lean](audit/Boundary.lean#L19) proves infeasibility of the original pencil and feasibility after the change. It also checks that the dual machine must reject the original input.

## Proof guide

The algorithm immediately accepts (P) if $b=0$ and (D) if $A_0\succeq 0$. In the other cases it tries to certify the sign of a scalar by weak SDP optimization. If the sign is inconclusive, it invokes an [exact algorithm](SmoothedSDP/VerifiedTheorem.lean#L18) with running time $`n^{O(m)}\,\mathrm{poly}(M)`$, where $M$ is the realized input length.

For bounded $m$ this cost is already polynomial. For sufficiently large $m$, Proposition 2 bounds the probability that the scalar is close to zero, including zero itself. A separate [count of short input codes](SmoothedSDP/ShortCode.lean#L62) accounts for draws on which the precision chosen from $M$ may be too low. Together the two estimates [bound the expected cost](SmoothedSDP/BitExpectation.lean#L42) of the exact calls.

**The algorithmic proof differs from Appendix A.** Lean proves the bounds needed in Lemma 3 directly for both feasibility problems. An algebraic separation bound sets a precision at which a single weak optimization suffices for the exact decision. The [final proof](SmoothedSDP/ExactAssembly.lean#L41) uses these verified machines. Some [intermediate reductions](Lemma3.md#conditional-reductions) assume general solver specifications. The proof of Theorem 1 discharges the required bounds without assuming the published algorithmic results.

| Part of the paper | Lean entry point | Further reading |
| --- | --- | --- |
| Theorem 1 | [Multitape machines](SmoothedSDP/VerifiedTheorem.lean#L97) | [Machine model and simulation](Machines.md) |
| Proposition 2 | [Small-value probability](SmoothedSDP/Proposition2.lean#L54) | [Arithmetic estimates](Lattice.md) |
| Lemma 3 | [Approximation and exact decision](SmoothedSDP/VerifiedTheorem.lean#L52) | [Cost and precision](Lemma3.md) · [Exact decision](ExactDecision.md) |
| Algorithms used in Lemma 3 | [Weak optimization](SmoothedSDP/TuringTheorem.lean#L72) | [Weak optimizer](WeakOptimization.md) · [Determinants](Determinant.md) |
| Lemma 4 | [Primal](SmoothedSDP/Witness.lean#L78) and [dual](SmoothedSDP/Witness.lean#L94) cases | [Contact inequalities](SmoothedSDP/Witness.lean) |
| Lemma 5, high profiles | [High-profile bound](SmoothedSDP/HighProfile.lean#L20) | [Appendix C](AppendixC.md) |
| Lemma 5, vector case | [Vector bound](SmoothedSDP/VectorRow.lean#L75) | [Section 5](Section5.md) |
| Lemma 5, matrix case | [Matrix bound](SmoothedSDP/MatrixRow.lean#L49) | [Section 6 and equation (40)](Equation41.md) · [Pivot classes](AppendixE.md) |
| Proposition 7 | [Constant-bit example](SmoothedSDP/Example.lean#L156) | [Construction](SmoothedSDP/Example.lean) |
| Lemma 10 | [Independent rows at several precisions](SmoothedSDP/Lemma10.lean#L33) | [Appendix D](AppendixD.md) |

The Lean declaration [`equation41`](SmoothedSDP/Equation41.lean#L19) retains the earlier number of equation (40) in the revised manuscript.
