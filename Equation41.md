# The matrix case of Lemma 5

[Equation41.lean](SmoothedSDP/Equation41.lean) gives two statements. The first, [equation41](SmoothedSDP/Equation41.lean#L19), gives the bound on the saving from the pivot columns in Section 6.3, with an extra unit allowed in the parameter count. The declaration name retains the numbering used when the proof was formalized. An [expanded version](SmoothedSDP/Equation41.lean#L41) writes the positive part over the reals and substitutes the formula for each exponent. The second bounds the probability of a successful second draw after fixing the first draw. [MatrixRow.lean](SmoothedSDP/MatrixRow.lean#L49) then proves the third row of Lemma 5 with no further probability hypothesis.

## The saving

Write $L$ for the number of bands and $N_i$ for the number of positions through band $i$, with $J=N_{L-1}$. In Lean a band shape $k$ stores cumulative pivot counts. Thus $N_i$ is the [core size](SmoothedSDP/CoreCounts.lean) at $k(i+1)$. The excess counts $j_i^+$ satisfy $`\sum_{l=0}^i j_l^+=(N_i-m)_+`$. A choice of ordered minor $f$ determines its set $K$ of original columns. There are at most $e$ completion columns, so $J\le |K|+e$.

Use $\psi_{i+1}=\beta(1-u_{i+1})^{1/8}+0.04$ for $`0\le i<L`$ and $\psi_{L+1}=0$. The [reverse schedule](SmoothedSDP/ReverseScale.lean#L18) visits the bands from $L-1$ to $0$. The [definition of the saving](SmoothedSDP/ReverseRates.lean#L44) is

```math
 S_P=\sum_{i=0}^{L-1}(\psi_{i+1}-\psi_{i+2})
 \bigl[|K|-(m+1+e)-(J-N_i)\bigr]_+ .
```

For every band shape, ordered minor and $\beta\ge0$, [equation41](SmoothedSDP/Equation41.lean#L19) proves

$$
 S_P\ge\sum_{i=0}^{L-1}j_i^+\psi_{i+1}-(2e+1)(\beta+1).
$$

Indeed the positive part is at least $`(N_i-m)_+-(2e+1)`$. The differences of the exponents are nonnegative and telescope to $\psi_1\le\beta+1$. The loss is paid once across all bands. [saving_eq_secondSaving](SmoothedSDP/ReverseRates.lean#L50) identifies this sum exactly with the saving in (20) for the stated rates and dimensions. [Savings.y_bound](SmoothedSDP/Savings.lean) proves this summation. [reverse_saving](SmoothedSDP/ReverseRates.lean#L77) applies the same proof to the actual saving in Lemma 10, with the order of the stages reversed.

## Why the estimated parameters may depend on the columns

The fresh-column probability at one fixed parameter value cannot justify a bound for parameters fitted to all the observed columns. Here are the steps connecting the [deterministic estimates (42)–(46)](AppendixE.md) to [Lemma 10](AppendixD.md).

1. **Condition on the complement.** For a fixed first draw $V$ and minor, [condition_columns](SmoothedSDP/ColumnCondition.lean) splits the finite uniform sample by a bijection. After fixing the unselected columns, the $|K|$ selected columns are independent uniform vectors. The center in (45) is unchanged by replacing any selected columns. [CenterPencil.lean](SmoothedSDP/CenterPencil.lean) writes its matrix argument as a linear combination with coefficients $x,t$.
2. **Represent the residuals.** The $e$ distinguished coordinates $\theta$ specify $v_0=Q^\top\theta$. [ldl_polynomial](SmoothedSDP/PivotPolynomial.lean#L191) constructs polynomials $q,F$ of degree at most $n^3$ with $q\ne0$ and $F=qL_H$ on the required factorizations. [CorePolynomial.lean](SmoothedSDP/CorePolynomial.lean) clears the quadratic core measurements by multiplying by $q^2$. [MinorPolynomial.lean](SmoothedSDP/MinorPolynomial.lean) uses determinants with replaced columns. [construct_model](SmoothedSDP/ModelConstruction.lean#L39) proves that the resulting coefficients give exactly $`D_*^{-1}`$ and $`D_*^{-1}g`$ on the observed data. The common denominator and the numerators in [ColumnModel.lean](SmoothedSDP/ColumnModel.lean) have degree at most $2n^5$ in $\theta$. Each residual is linear in $x,t,\eta$ for fixed $\theta$.
3. **Choose one compact domain.** For each successful tuple of selected columns, choose one admissible parameter value. There are finitely many tuples. [compact_hits](SmoothedSDP/ColumnHit.lean#L29) bounds all chosen $`\|\theta\|_\infty`$ and reciprocal absolute denominators by one number $h$. The quantifier over $h$ precedes the quantifier over the selected tuple. It can depend on the fixed complement. No probability factor is charged for choosing $h$ or $\theta$.
4. **Enlarge the parameter set.** Write $d$ for the common denominator and $a_{pj}$ for an inverse numerator. In addition to the box bounds, impose $1\le(hd)^2$ and $a_{pj}^2\le(Rd)^2$. These closed polynomial inequalities keep the denominator away from zero and bound every error multiplier by $R$. This larger domain can include parameters that do not correspond to an actual factorization. Every successful observation still has a representative in it. [BoxDescription.lean](SmoothedSDP/BoxDescription.lean) and [ColumnStages.lean](SmoothedSDP/ColumnStages.lean) prove the compactness, degree and constraint bounds with exponent $8$.
5. **Count and transfer.** Only $J-N_i$ errors in later bands are free. The [dimension identity](SmoothedSDP/ErrorBox.lean#L34) gives $m+1+e+J-N_i$ variables including the distinguished ones. [ColumnMove.lean](SmoothedSDP/ColumnMove.lean) truncates the next band, changing the residual by at most $W^{-100n^4}$ times the coarser radius. The proof uses the entry bound on the error multipliers throughout the enlarged domain. It needs no inverse identity there. [ActualMinor.lean](SmoothedSDP/ActualMinor.lean) applies Lemma 10, including the fresh-column estimates at the fitted parameters.

## The probability bound

For $J>m$, [pivot_event_bound](SmoothedSDP/ActualMinor.lean#L50) bounds the event for a single ordered minor. The [overhead estimate](SmoothedSDP/ReverseRates.lean) gives $512(21+5\cdot8)=31232$ using $\exp(L^2)\le n^{512}$. The [union over minors](SmoothedSDP/MinorUnion.lean) costs at most $n^{2J}$. For $J\le m$, [short_core](SmoothedSDP/MatrixCase.lean#L34) suffices since the excess counts vanish. In either case [equation41_probability](SmoothedSDP/Equation41.lean#L93) proves, for each fixed nonempty class and admissible kernel basis and every first draw $V$,

$$
 \Pr_P(\text{second draw succeeds for the class at }V)
 \le n^{31234(em+J)}
 W^{(2e+1)(\beta+1)-\sum_{i=0}^{L-1}j_i^+\psi_{i+1}} .
$$

The probability result uses $n\ge3$, $512^2\le m\le n^2$, $n,m,\ell\le N$, $W=2^\ell\ge n^{1000}$, $0\le\xi\le 0.001$ and fixed matrix entries bounded in modulus by $2^N$. These restrictions concern its application. The saving inequality itself requires only the band shape, minor and $\beta\ge0$.

## From a class to Theorem 1

[ColumnTest.second](SmoothedSDP/ColumnTest.lean) and [MatrixCase.lean](SmoothedSDP/MatrixCase.lean) combine the estimate with the first test (39), the class count and the band sums. For $B\ge62589$ and $W\ge n^{1093225}$, [matrix_row](SmoothedSDP/MatrixRow.lean#L49) bounds the mass for each matrix label by

$$
 n^{Bem} W^{(B\xi-0.03)em}.
$$

The constants are sufficient and deliberately coarse. The [threshold calculation](SmoothedSDP/MatrixRow.lean) derives the large-case restrictions from the cutoffs used in the main reduction. [AfterVector.lean](SmoothedSDP/AfterVector.lean) combines this proof with [Section 5](Section5.md). The [Appendix C proof](AppendixC.md) completes the high-profile case. The [guide to Lemma 3 and Theorem 1](Lemma3.md) explains how the probability bounds enter the running time.
