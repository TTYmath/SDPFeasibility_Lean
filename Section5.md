# The vector case of Lemma 5

The [vector case of Lemma 5](SmoothedSDP/VectorRow.lean#L75) is proved for the actual finite grid, for both feasibility problems. The result applies to every family of normalized contacts on the exceptional draws. A contact can depend on all entries of the perturbation. There is no assumption that the subspace, pivots or real parameters are independent of the draw.

## Statement

Write $W=2^\ell$, $D=\sqrt u$ and $\beta=\log_W D+0.03e$. Fix the vector label $(A,e,u)$, where $u$ is the squared height, distinct from the scalar in the contact equations. Let $E_{A,e,u}$ be the set of exceptional draws satisfying [the selection conditions](SmoothedSDP/Cases.lean#L47) for this label. These conditions permit ties. Probabilities use the full uniform perturbation grid as denominator.

The Lean declarations retain the numbering used when the proof was formalized. [vector_equation33](SmoothedSDP/VectorRow.lean#L54) proves the following version of (32), with the exponential overhead already absorbed in the power of $n$.

$$
\Pr(E_{A,e,u})\le
n^{Bem}W^{-0.03em-0.03m+B\beta e}
\le n^{Bem}W^{-0.03em+B\beta e}.
$$

The sufficient bounds in this statement are $n\ge3$, $`512^2\le m<n(n+1)/2`$, $n,m,\ell\le N$, symmetric fixed matrices of entry size at most $2^N$, $W\ge n^{1000}$, $\xi\le 0.001$ and $B\ge200000$. The [threshold argument](SmoothedSDP/MatrixRow.lean#L20) implies the dimension and grid restrictions in the large case of Theorem 1. The constant $B$ here bounds the counting losses. Below we write $B_{\mathrm{ker}}$ for the integer kernel matrix.

## A fixed subspace and the two draws

1. [XContact](SmoothedSDP/XContact.lean) and [XCombine](SmoothedSDP/XCombine.lean) fix a rational subspace of dimension $e$ and height $D$. They choose a primitive row matrix and a short basis $B_{\mathrm{ker}}$ of its real kernel. The same basis is used in both tests.
2. [VectorSplit](SmoothedSDP/VectorSplit.lean) and [VectorProduct](SmoothedSDP/VectorProduct.lean#L103) compare the original probability with the product on the enlarged grid. The split introduces a factor of at most two. The first probability is bounded uniformly over the entries outside the principal block. The second is bounded for every fixed first draw $V$. This conditional argument justifies multiplication even when the fitted parameters depend on both draws.
3. The projected vector $x_0$ annihilates the kernel term. [xContact.geometry](SmoothedSDP/XGeometry.lean#L99) proves (28) for $`Z_*=\mathcal A_V^*(x_0)+tA_0+R^{-A+2}I`$, including $`Z_*\succeq R^{-A+1}I`$ and $`\|Z_*Y\|_F\le R^{-A+3}`$.
4. [XWidth](SmoothedSDP/XWidth.lean) chooses a trailing width $k$ with $m\le H=k(k+1)/2\le3m$. [XPivotBasic](SmoothedSDP/XPivotBasic.lean) gives a largest-pivot order. [XRecord](SmoothedSDP/XRecord.lean) and [XCatalogue](SmoothedSDP/XCatalogue.lean#L93) cover the orders and counts in (29) by at most $n^{20m}$ records. Each record fixes the last $k$ indices in order and the threshold counts. In Lean the prefix length is $r=n-k$ and the entry count at index $i$ is the manuscript's $h_{i+1}$.

| Draw | Independent observations | Parameters at stage $i$ | Excess equations |
|---|---:|---:|---:|
| Principal block of $V$ | $H$ | $H-h_i+e+1$ | $`(h_i-e-1)_+`$ |
| Constraint matrices $P$ | $m-e$ | $h_i+e+2$ | $`(m-h_i-2e-2)_+`$ |

### First test

[vector_first](SmoothedSDP/VectorFirst.lean#L21) fixes the entries outside the block and tests the $H$ remaining independent vectors. [VectorSchur](SmoothedSDP/VectorSchur.lean) identifies the fixed leading block and the offset from its Schur complement. [XPivotSchur](SmoothedSDP/XPivotSchur.lean) and [VectorFactor](SmoothedSDP/VectorFactor.lean) bound the error when the last $j_i$ Cholesky columns are removed and prove transfer when changing stages. This leaves $H-h_i$ entries. [VectorModel](SmoothedSDP/VectorModel.lean) and [BoxDescription](SmoothedSDP/BoxDescription.lean) verify the rational dependence on the $e+1$ coordinates of $x_0,t$ and the quadratic dependence on the factor entries. [XFresh](SmoothedSDP/XFresh.lean) gives the required uniform interval bounds for new observations.

### Second test

[vector_second](SmoothedSDP/XSecond.lean#L38) conditions on all of $V$. [VectorInverse](SmoothedSDP/VectorInverse.lean) proves that $(B_{\mathrm{ker}}^{\top}B_{\mathrm{ker}})^{-1}B_{\mathrm{ker}}^{\top}$ is a contractive left inverse. [XRowBounds](SmoothedSDP/XRowBounds.lean) and [XFresh](SmoothedSDP/XFresh.lean) control the row residuals and independent new rows.

The proof uses nested coordinates for the approximation in (33)–(35). Write $`Z_*=L\Lambda L^\top`$ with the pivot permutation included in $L$. Set $U=L^{-\top}$ and $G=L^\top YL$. Then

```math
 Y=UGU^\top,\qquad \Lambda G=U^\top (Z_*Y)L.
```

[XTail](SmoothedSDP/XTail.lean) bounds the coefficients in each row of $G$ having a sufficiently large pivot. Symmetry gives the column bounds. [tailY_error](SmoothedSDP/XTailError.lean#L19) retains the trailing $j_i$ indices in both coordinates and bounds the resulting error in each entry of $Y$ by $R^{-A+s_i+5}$. This entrywise estimate suffices for the tests. The $h_i$ free symmetric entries belong to $G$. The remaining coordinates are $x_0,t$ and the contact scalar $u$.

[XHarmonic](SmoothedSDP/XHarmonic.lean#L65) obtains the needed columns of $U$ by leading linear solves, using a canonical order on the unrecorded prefix. The common numerator and denominator degrees are at most $n^3$. [XCoordinates](SmoothedSDP/XCoordinates.lean), [XBasis](SmoothedSDP/XBasis.lean), [XRowPoly](SmoothedSDP/XRowPoly.lean) and [XRowTest](SmoothedSDP/XRowTest.lean) check the coordinate bounds, transfer and the row description with squared denominator. [XRealize](SmoothedSDP/XRealize.lean) fits the data to that description. [XSkip](SmoothedSDP/XSkip.lean) handles $j_i=k$, including the case when every stage is skipped. These stages cost no saving.

**Compactness in both tests.** [VectorHit](SmoothedSDP/VectorHit.lean) and [XSecond](SmoothedSDP/XSecond.lean) choose admissible parameters for each successful observation on a finite grid. The maximum of their parameter norms and reciprocal absolute denominators has a finite upper bound. A single compact box with a nonzero denominator guard then covers every success for the conditional test. The probability bounds are uniform in the box size. This is the compactness argument for finite support used in Section 4.2.

## Summation

[Equation (30)](SmoothedSDP/VectorSavings.lean#L84) and [equation (31)](SmoothedSDP/VectorSavings.lean#L95) use the two maxima with rank $q+1$ for $`0\le q<m`$ and zero for an empty maximum. [XRates](SmoothedSDP/XRates.lean#L71) and [XSecondRate](SmoothedSDP/XSecondRate.lean) use the same forward and reverse savings for the probability estimates. Their combined lower bound is

$$
 S_V+S_P\ge m(\beta+0.03)-(3e+3)(\beta+1).
$$

[XCombineRates](SmoothedSDP/XCombineRates.lean) absorbs the overhead and sums over records. [fixed_vector_gain](SmoothedSDP/VectorRow.lean#L26) gives the fixed-space bound

$$
 n^{(B-18)em}W^{-\beta m-0.03m+(B-1)\beta e}.
$$

[CountX](SmoothedSDP/CountX.lean#L68) supplies (27), with at most $n^{18em}D^mW^{e\beta}$ spaces. [XSharp](SmoothedSDP/XSharp.lean) uses $D^mW^{-\beta m}=W^{-0.03em}$ to obtain (32). The main reduction uses [fixed_vector](SmoothedSDP/VectorRow.lean#L43) and [FixedX.bound](SmoothedSDP/XUnion.lean) to drop the extra saving and substitute $\beta\le\xi m$.

[low_profile_tail](SmoothedSDP/LowProfile.lean#L97) combines the two low-profile rows over every label for bounded rational input. It selects a low-profile contact on each draw where one exists. The proof needs no pairwise inequality between these choices. [proposition2_residual](SmoothedSDP/LowProfile.lean#L113) isolates the complementary event, bounded by the [Appendix C proof](AppendixC.md). The [proof of Proposition 2](SmoothedSDP/Proposition2.lean#L54) combines all three cases.
