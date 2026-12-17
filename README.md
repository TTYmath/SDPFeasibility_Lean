# Semidefinite programming is almost always polynomial time

This repository contains the Lean 4 proof of **Theorem 1**. Under partial bit randomization, the algorithms decide primal and dual semidefinite feasibility **exactly on every draw**. The same polynomial bounds both expected running times. For either algorithm, the probability of exceeding that polynomial is at most $2^{-c\ell m}$.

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

There exist absolute constants $c,C>0$, a polynomial $p(N)=(2N)^q$ with $q\in\mathbb N$ and two deterministic multitape Turing machines, one for each question. These choices are uniform over all dimensions, rational data and grids. Write

```math
N=\mathrm{size}(n,m,A_0,b,\bar A_1,\ldots,\bar A_m)+md\ell,
```

where $\mathrm{size}$ is the [dense binary encoding length](SmoothedSDP/DenseCode.lean). Each machine receives only the realized data $(n,m,A_0,b,A_1,\ldots,A_m)$. Whenever $\ell\ge C\log_2 n$, it halts with the correct answer on every draw. Its first halting time $\tau$ satisfies

```math
\mathbb E_U[\tau]\le p(N),\qquad
\Pr_U\{\tau>p(N)\}\le 2^{-c\ell m}\le n^{-cCm}.
```

In [`SmoothedSDP.theorem1_paper_with_tail`](SmoothedSDP/PaperTheorem.lean#L16), `dual = false` selects (P) and `dual = true` selects (D). The Lean variable `p` is the exponent $q$, so the strict event is written as `(2 * N) ^ p < τ U`. The earlier [`theorem1_paper`](SmoothedSDP/PaperTheorem.lean#L75) follows by retaining correctness and the mean bound. The formalization proves existence of the machines. It does not provide a numerical solver interface.

## Build and check the proof

Install [elan](https://github.com/leanprover/elan) and Git. The [toolchain](lean-toolchain) selects Lean 4.31.0, and the [Lake manifest](lake-manifest.json) pins Mathlib and its dependencies. Run the following commands in a POSIX shell with Git credentials that have access to the repository.

```sh
git clone https://github.com/TTYmath/SDPFeasibility_Lean.git
cd SDPFeasibility_Lean
lake exe cache get
lake build SmoothedSDP.PaperTheorem
lake env lean Check.lean
```

If you use SSH, replace the clone URL with `git@github.com:TTYmath/SDPFeasibility_Lean.git`.

[Check.lean](Check.lean) prints the main statements and their axiom dependencies. For the paper statement, expect

```text
'SmoothedSDP.theorem1_paper_with_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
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

Start with [`Fidelity.Manuscript`](audit/Statement.lean#L65) and its [guarantee for each machine](audit/Statement.lean#L52). They specify the perturbations by upper triangular coordinates and expand positive semidefiniteness into quadratic inequalities. Both the average and the fraction of slow draws have denominator $2^{md\ell}$. The specification and its [binary encoding](audit/CodeModel.lean) and [machine model](audit/TapeModel.lean) do not import `SmoothedSDP`.

[`Fidelity.manuscript_verified`](audit/Correspondence.lean#L96) derives this statement from `theorem1_paper_with_tail`. It checks the [grid distribution](audit/GridAudit.lean), [feasibility predicates](audit/Semidefinite.lean), [input bits](audit/CodeBridge.lean) and [first halting time](audit/TapeBridge.lean). Relabeling the draws preserves both the [sum of running times](audit/Correspondence.lean#L44) and the [number strictly above the cutoff](audit/Correspondence.lean#L54). This second formulation shares the mathematical proof of Theorem 1.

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

### How the small-value estimate bounds the running time

For $`m<10^{10}`$, even the exact test fits the polynomial budget on every draw. Now suppose $m\ge 10^{10}$ and the preliminary check did not settle the question. Let $f$ denote the primal or dual sign statistic and use the [precision from the paper](SmoothedSDP/Main.lean#L42),

```math
W=2^\ell,\qquad R=2^{(N+2)^{100}},\qquad \epsilon=R^{-100 n^{160}}.
```

A run can exceed the polynomial budget only if [at least one of two events occurs](SmoothedSDP/Fallback.lean).

* The realized input is short, $`M<\ell`$. A [count of binary codes](SmoothedSDP/ShortCode.lean#L62) bounds its probability by $W^{-m}$.
* The relevant scalar satisfies $`|f|\le\epsilon`$, including $f=0$. [Proposition 2](SmoothedSDP/Proposition2.lean#L54) bounds this probability by $W^{-m/10^{10}}$ for $W\ge n^{10^8}$.

The [pointwise cost bound](SmoothedSDP/ExactAssembly.lean#L42) accounts for both tests. [`RuntimeTail.time_tail`](SmoothedSDP/RuntimeTail.lean#L55) includes the cost of the multitape simulation and applies the union bound to obtain

```math
\Pr_U\{\tau>p(N)\}
\le W^{-m}+W^{-m/10^{10}}
\le W^{-cm},\qquad c=\frac{1}{2\cdot 10^{10}}.
```

The [expectation proof](SmoothedSDP/BitExpectation.lean#L42) uses the same two events to bound the expected cost of the exact calls. The choice of $C$ ensures that this contribution is polynomial in $N$.

### Verified algorithms

Lean proves the algorithmic bounds in Lemma 3 directly for both feasibility problems. An algebraic separation bound sets a precision at which a single weak optimization suffices for the exact decision. The [machine construction](SmoothedSDP/ExactAssembly.lean#L42) combines this exact procedure with the sign test. Some [intermediate reductions](Lemma3.md#conditional-reductions) assume general solver specifications. The proof of Theorem 1 requires no external solver hypotheses.

| Part of the paper | Lean entry point | Further reading |
| --- | --- | --- |
| Theorem 1 | [Correctness, mean and tail](SmoothedSDP/PaperTheorem.lean#L16) | [Machine model and simulation](Machines.md) |
| Proposition 2 | [Small-value probability](SmoothedSDP/Proposition2.lean#L54) | [Arithmetic estimates](Lattice.md) |
| Lemma 3 | [Approximation and exact decision](SmoothedSDP/VerifiedTheorem.lean#L52) | [Cost and precision](Lemma3.md) · [Exact decision](ExactDecision.md) |
| Algorithms used in Lemma 3 | [Weak optimization](SmoothedSDP/TuringTheorem.lean#L72) | [Weak optimizer](WeakOptimization.md) · [Determinants](Determinant.md) |
| Lemma 4 | [Primal](SmoothedSDP/Witness.lean#L78) and [dual](SmoothedSDP/Witness.lean#L94) cases | [Contact inequalities](SmoothedSDP/Witness.lean) |
| Lemma 5, high profiles | [High-profile bound](SmoothedSDP/HighProfile.lean#L20) | [Section 4 and Appendix C](AppendixC.md) |
| Lemma 5, vector case | [Vector bound](SmoothedSDP/VectorRow.lean#L75) | [Section 5](Section5.md) |
| Lemma 5, matrix case | [Matrix bound](SmoothedSDP/MatrixRow.lean#L49) | [Section 6, pivot columns](Equation41.md) · [Pivot classes](AppendixE.md) |
| Additional example | [Constant-bit example](SmoothedSDP/Example.lean#L156) | [Construction](SmoothedSDP/Example.lean) |
| Lemma 14 | [Independent rows at several precisions](SmoothedSDP/Lemma10.lean#L33) | [Appendix D](AppendixD.md) |

Some declaration names and supporting guides retain earlier numbering. For example, [`lemma10`](SmoothedSDP/Lemma10.lean#L33) concerns independent rows in Appendix D, and [`equation41`](SmoothedSDP/Equation41.lean#L19) gives the estimate for the pivot columns in Section 6.3.
