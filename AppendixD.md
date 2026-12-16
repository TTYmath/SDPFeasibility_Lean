# Independent rows at several precisions

[Theorem `SmoothedSDP.Multi.lemma10`](SmoothedSDP/Lemma10.lean#L33) proves the probability estimate in Appendix D. The theorem quantifies over the actual finite product law, the parameter spaces, the residuals and the radii. Its proof constructs the candidate lists and establishes the induction. Lean uses a different argument for the real algebraic geometry step, described below.

## Statement

Let $w_j$ be a normalized nonnegative mass function on a common finite space $\Omega$. The $J$ rows have product law $\prod_j w_j$. Their laws may differ. Let $\mathcal E$ denote the event in (59). A single $q\in K_L$ must satisfy both

- $|R_{Lj}(q,Z_j)|\le\rho_L$ for every $j$,
- $`\sum_{z\in\Omega}w_j(z)\mathbf 1\{|R_{Lj}(q,z)|\le4\rho_h\}\le p_h`$ for every $j$ and $1\le h\le L$.

The existential quantifier is inside the event. Thus $q$ may depend on every observed row. The same $q$ is held fixed in each fresh-row sum. See [finalEvent](SmoothedSDP/Threshold.lean) and [mass and joint](SmoothedSDP/Candidates.lean).

The explicit conclusion is

```math
\Pr(\mathcal E)\le
n^{(2b+6)EL}\exp\!\big((21+5b)JL^2\big)
\prod_{i=1}^{L}\left(\frac{p_i}{p_{i-1}}\right)^{(J-d_i)_+}.
```

Here $b\ge1$ is a fixed integer controlling description sizes. The finite hypotheses are $n\ge2$, $J\ge1$, $1\le L\le n$, $W\ge2$, positive radii with $\rho_{i+1}\le\rho_i/4$, and $p_0=1$, $1/2\ge p_1\ge\cdots\ge p_L\ge W^{-n^3}$. Each point of $K_{i+1}$ must have one point of $K_i$ satisfying (58) simultaneously for every row and every value in its support, with $\eta=W^{-100n^4}$.

At any stage with $`d_i<J`$, [Description](SmoothedSDP/Lemma10.lean#L21) and [Domain](SmoothedSDP/PolynomialData.lean) require the following.

- The coordinate map identifies $K_i$ with a compact subset of $\mathbb R^{d_i}$ given exactly by weak polynomial inequalities. There are $M\le n^b$ inequalities depending only on a set of at most $E$ distinguished coordinates and $N$ other inequalities, with $N+1\le J(1+L)^b$.
- For each row and each value of positive mass, the residual agrees everywhere on $K_i$ with a ratio of two polynomials. Its denominator never vanishes there.
- In each monomial of the domain polynomials, numerators and denominators, the sums of exponents in the two blocks are bounded by $n^b$ and $b$, respectively.

[StageSize](SmoothedSDP/StageSize.lean) proves that the growth hypotheses of the manuscript admit a common $b$ and eventually give $L\le n$. The extra unit in $N+1$ pays for a bounding ball. [DomainPadding](SmoothedSDP/DomainPadding.lean) adds zero inequalities when different stages use different counts. [Padding](SmoothedSDP/Padding.lean) shows that copying a support value to zero-mass entries leaves the event probability unchanged. Neither the upper bound on $J$ nor monotonicity of $d_i$ is required by the Lean proof.

## How the deterministic list is constructed

1. **Polynomial tests.** For a ratio $A/B$ and threshold $r\ge0$, the upper test is $A^2-r^2B^2\le0$ and the lower test has the opposite sign. The sign of $B$ is immaterial. Tightness means $|A/B|=r$. [RationalTest](SmoothedSDP/RationalTest.lean) and [RowGeometry](SmoothedSDP/RowGeometry.lean) check this conversion and its block degrees. [Enclosure](SmoothedSDP/Enclosure.lean) adds a redundant quadratic inequality to control the relaxed feasible sets.
2. **Generic right-hand sides.** The finitely many real coefficients lie in a countable subfield $F$ of $\mathbb R$. Choose the objective coefficients and positive shifts jointly algebraically independent over $F$, with each shift below one. For each integer $\ell\ge0$, divide the shifts by $\ell+1$. Independence survives these rational rescalings and taking subfamilies. One shift per position can be reused for all possible values at that position. Only one of those values occurs in any realized system. The entire choice is made before sampling. See [Coefficients](SmoothedSDP/Coefficients.lean) and [Generic](SmoothedSDP/Generic.lean).
3. **Regularity.** For an algebraically independent tuple $y$ over $F$, any prescribed values of a derivation at $y$ extend to a derivation of $\mathbb R$ fixing $F$. The proof uses formal smoothness and dual numbers. If $g(x)=y$ is a polynomial map over $F$, applying the derivation gives $`Dg(x)\,\delta x=\delta y`$. This proves surjectivity. Apply it to the active constraints and then to the square multiplier system at a minimizer. At most $d_i$ constraints are active, including at most $E$ from the distinguished-only block. See [Derive](SmoothedSDP/Derive.lean), [Regular](SmoothedSDP/Regular.lean), [Stationary](SmoothedSDP/Stationary.lean) and [Critical](SmoothedSDP/Critical.lean).
4. **Counting regular real solutions.** For a square system in $k$ variables, let $s$ be distinguished and let $(D,C)$ bound its two block degrees. Weight the blocks by $C,D$. Each monomial has weight at most $2DC$. Perturb equation $i$ by $t x_i^{a_i}$, with $a_i=3D$ or $3C$ according to its block. For $t\ne0$, reduction on the perturbed roots strictly decreases weight. Interpolation then bounds the number of distinct roots by $(3D)^s(3C)^{k-s}$. The implicit function theorem preserves any fixed finite collection of distinct regular real roots for sufficiently small $t$. This proves the same bound for the original regular real roots. See [WeightedRoots](SmoothedSDP/WeightedRoots.lean), [Persistence](SmoothedSDP/Persistence.lean), [Bezout](SmoothedSDP/Bezout.lean) and [Bidegree](SmoothedSDP/Bidegree.lean).
5. **Dependence on selected data.** For each selected set of row positions and its observed values, enumerate admissible active domain constraints. The multiplier equations depend only on those data. [Catalogue](SmoothedSDP/Catalogue.lean) proves that a minimizer belongs to the list indexed by its own tight rows. [Optimizer](SmoothedSDP/Optimizer.lean) and [CompactCandidates](SmoothedSDP/CompactCandidates.lean) take limits along one subsequence for all lists. Active lower tests remain tight and therefore pass the upper tests. This gives [polynomial_compression](SmoothedSDP/Polynomials.lean#L17) on the exact domain, even when the original system is singular.

These arguments replace the manuscript’s uses of Sard's theorem and the multihomogeneous Bézout bound. The numerical constants are coarser, with the required dependence on $E$ and $J$.

## From candidates to probability

[Mixture](SmoothedSDP/Mixture.lean) chooses a row label uniformly, samples its row, and samples a mesh point independently. The probability that $J$ labels occur exactly once is $J!/J^J$. [Threshold](SmoothedSDP/Threshold.lean) checks the overlap of upper and lower tests and the transfer to coarser scales.

The candidate selected from a solution need not inherit its fresh-row bounds. The weighted supremum in (62) and the auxiliary samples address this dependence. [Conditioning](SmoothedSDP/Conditioning.lean), [Remainder](SmoothedSDP/Remainder.lean) and [Recursion](SmoothedSDP/Recursion.lean) separate selected and unselected draws. [Induction](SmoothedSDP/Induction.lean) proves (63). At a stage with $d_i\ge J$, the proof simply transfers the entire current list. This gives the positive part in (60). [IndependentRows](SmoothedSDP/IndependentRows.lean) and [Overhead](SmoothedSDP/Overhead.lean) give the constants above. [External](SmoothedSDP/External.lean) integrates a uniform bound over independent external data under the usual measurability of the event sections.

## Uses in the SDP argument

[Rates](SmoothedSDP/Rates.lean) substitutes $p_i=W^{-\alpha_i}$, giving the factor $W^{-S}$ of (20). It also combines two tests when the parameters of the second can depend on all observations of the first. [Records](SmoothedSDP/Records.lean) proves the resulting bounds at fixed discrete choices for the two parameter tables, assuming the indicated rates and dimensions. These applications use positive row counts. [Uniform](SmoothedSDP/Uniform.lean) gives a direct integer-row example where the elementary interval bound supplies all the fresh-row estimates, resulting in the factor $`H^{-(J-d_1)_+}`$.

[Lemma 9](SmoothedSDP/Lemma9.lean) and [ProfileRows](SmoothedSDP/ProfileRows.lean) supply the stronger interval estimate and its combination with Lemma 10. [YProduct](SmoothedSDP/YProduct.lean) applies the first matrix test to the actual contacts. The [second matrix test](Equation41.md) applies Lemma 10 after conditioning on the unselected columns. The [two vector tests](Section5.md) apply the same result to the principal block and then to the independent constraint rows. [The matrix proof guide](AppendixE.md) covers Lemma 6, the reduction to the residuals in (46), and their transfer and fresh column bounds. See the [arithmetic proof guide](Lattice.md) for the interval estimate.
