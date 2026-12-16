# Counting pivot classes and testing columns

The [partition theorem](SmoothedSDP/ClassPartition.lean#L47) proves the conclusion of Lemma 6. The separate [reduction of the second draw](SmoothedSDP/PivotEvent.lean#L96) identifies the probability estimate needed for a fixed minor in Section 6. The [proof of (40)](Equation41.md) supplies this estimate.

## Statement of Lemma 6

Let $p=n(n+1)/2$, $R=2^{(N+2)^{100}}$ and $D$ be the height of the rational subspace $E$. The [parameters](SmoothedSDP/LabelModel.lean) require $3\le n\le N$, $2\le m\le n^2$, $e\le m$, $A\ge n^{100}$, $n^{1000}\le W\le2^N$, $\xi\ge0$, $D\ge1$ and

$$
\beta=\log_W D+0.03e\le\min(\xi m,n^2).
$$

The [pairs](SmoothedSDP/ClassPartition.lean) have $Y\succeq0$, maximum diagonal entry one, $\dim E=e$, coefficient distance at most $R^{-A}$ and $F_Y(A)=\beta$. At every integer $1\le s\le A$ they satisfy

$$
F_Y(s)\ge\beta(s/A)^{1/8},\qquad
\beta-F_Y(s)\le\xi m\log_n(A/s).
$$

[ContactClasses](SmoothedSDP/ContactClasses.lean) derives the needed hypotheses for nonempty selected matrix labels in the large grid regime. In particular, a label records the integer $D^2$.

A band shape records cumulative pivot counts $k_0=0,\ldots,k_L=r$. Here $k_{i+1}$ counts the pivots at least $R^{-s_{i+1}}$. Write $N_i=nk_{i+1}-k_{i+1}(k_{i+1}-1)/2$, $N_{-1}=0$, $J=N_{L-1}$ and $`j_i^+=(N_i-m)_+-(N_{i-1}-m)_+`$. For each shape, the [explicit upper bound](SmoothedSDP/ClassCount.lean) on the number of classes is

$$
 n^{80em+J} W^{131e\xi m} D^{\min(m,J)}
 \prod_{i=0}^{L-1} W^{[\beta(1-u_i^{1/8})+0.001]j_i^+}.
$$

The [catalogue theorem](SmoothedSDP/Lemma6.lean#L84) supplies a finite set of records for each shape, independent of the pair. A record contains the pivot permutation and an integer basis for $E$. Choosing one valid shape and record per pair defines a function. Its fibres partition the pairs. Each fibre fixes $E$, the order and all bands. Ties at a threshold retain the pivot. Some records may have empty fibres. The proof uses classical choice and gives no efficiency guarantee for enumerating the records.

## Integer labels and short intervals

Appendix E and the Lean proof choose a square submatrix of maximal absolute determinant. The row basis $Q$ in Lean corresponds to $V^\top$ in the manuscript. The comparison values are coefficients of $Y_0$, including twice each off-diagonal entry.

1. [LabelModel](SmoothedSDP/LabelModel.lean) uses Lemma 8 to represent $E$ by a short primitive row basis $Q\in\mathbb Z^{e\times p}$ with $Q\mathbb Z^p=\mathbb Z^e$. The projected coefficient vector is $Q^\top\theta$. A position has label $z$ equal to the corresponding column of $Q$ and value $z^\top\theta$.
2. Choose a square submatrix $K$ of $Q$ with maximal absolute determinant. By Cramer's rule all labels lie in $K[-1,1]^e\cap\mathbb Z^e$. Two labels in this box congruent modulo $3K\mathbb Z^e$ agree. [LabelBox](SmoothedSDP/LabelBox.lean) bounds the list size by $3^e|\det K|\le n^{2e}D$ and by $W^\beta$. Each label admits a lift under $Q$ in $[-1,1]^p$. [LabelKeys](SmoothedSDP/LabelKeys.lean) counts the possible $K$ using the basis length product, at cost at most $n^{18em}W^{2e\xi m}$.
3. For a list $S$ of two or more labels in an interval of radius $2R^{-s}$, subtract one member from all the others. The translated set has the same size, its lifts have entries bounded by two and its span has dimension $h\ge1$. [WindowHeight](SmoothedSDP/WindowHeight.lean) constructs a primitive matrix $P$ annihilating this span with $e-h$ rows. It proves

   ```math
     \mathrm{height}(PQ)\,|S|\le D(6p)^h.
   ```

   The proof combines [counting in integer coordinates](SmoothedSDP/LabelCount.lean) with a [Schur complement of the Gram matrix](SmoothedSDP/HeightLayer.lean). A maximal determinant in the difference coordinates bounds the number of differences and cancels against the determinant in the height estimate.

4. [WindowCorrection](SmoothedSDP/WindowCorrection.lean) and [LabelPrecision](SmoothedSDP/LabelPrecision.lean) show the smaller row space of $PQ$ approximates the original coefficient vector to radius $R^{-(s-1)}$. The comparison precision absorbs the error in solving the integer equations. Since $6p\le W^{0.005}$, the loss of at least one dimension saves at least $0.025$ in the exponent. [LabelWindow](SmoothedSDP/LabelWindow.lean) gives the following bound when $|S|>1$.

   $$
     |S|\le W^{\beta-F_Y(s-1)-0.025}.
   $$

   In particular (66) holds for all lists, and a drop of at most $0.02$ leaves at most one candidate.

## The adaptive count

[PivotInput](SmoothedSDP/PivotInput.lean) shifts the nearest projection by $2R^{-A}I$ and proves (36). [PivotResidual](SmoothedSDP/PivotResidual.lean), [PivotOrder](SmoothedSDP/PivotOrder.lean) and [ShapeChoice](SmoothedSDP/ShapeChoice.lean) construct the largest-diagonal pivot order. The residuals are positive semidefinite and the pivot values decrease weakly. The first pivot is at least one. There are at most $(n+1)^L$ shapes. [CoreCounts](SmoothedSDP/CoreCounts.lean) and [ShapeSum](SmoothedSDP/ShapeSum.lean) verify the counts in (38).

When the earlier labels are known, the Schur complement predicts every remaining entry to the current precision. [PivotPrediction](SmoothedSDP/PivotPrediction.lean) and [PivotLists](SmoothedSDP/PivotLists.lean) keep the true label at each refinement. The final list outside the core has at most one member. The continuous coordinates $\theta$ can vary, so the proof also counts which lists occur. [SignPatterns](SmoothedSDP/SignPatterns.lean) uses polynomial compression from Appendix D for weak inequalities, including equality. [PivotPatterns](SmoothedSDP/PivotPatterns.lean) bounds the number of outcomes for $T$ comparisons and $q$ pivot columns by $[1944(T+1)(q+1)]^e$.

[AdaptiveLists](SmoothedSDP/AdaptiveLists.lean) counts refinements that depend on the entire preceding record. [LabelScales](SmoothedSDP/LabelScales.lean) handles the floors and $s_L=A-100$, with a bound of 128 on the relevant sum of logarithms. [RefinementCost](SmoothedSDP/RefinementCost.lean) bounds the product of refinement costs by $n^{60em}W^{129e\xi m}$. [BandProduct](SmoothedSDP/BandProduct.lean) charges the first $\min(m,J)$ positions at full cost, at most $n^{2em}D^{\min(m,J)}$ in total. Later entries have the factors with exponents $j_i^+$. [PlanCount](SmoothedSDP/PlanCount.lean), [PivotSchedule](SmoothedSDP/PivotSchedule.lean) and [ClassCount](SmoothedSDP/ClassCount.lean) combine the estimates, including $n!\le n^J$ for the pivot order. The bound for arbitrary finite collections then yields a single finite catalogue covering all the real pairs.

## The second draw in Section 6

For $J\le m$ all $j_i^+$ vanish and [short_core](SmoothedSDP/MatrixCase.lean#L34) suffices. The following results address $J>m$.

- **Equations (37), (42) and (43).** [ClassGeometry](SmoothedSDP/ClassGeometry.lean) bounds the Frobenius norm of $`S_*H`$ at the projection in the class. [PivotLDL](SmoothedSDP/PivotLDL.lean) proves $H=L_H\mathrm{diag}(\delta)L_H^\top$ with the permutation incorporated into the rows of $L_H$. [PivotInverse](SmoothedSDP/PivotInverse.lean) bounds inverse entries by $2^n$. [LiftedContact](SmoothedSDP/LiftedContact.lean#L26) gives $`|(L_H^\top S_* L_H)_{jl}|\le R^{-A+s_{i+1}+4}`$ on the whole prefix through band $i$.
- **Equation (44).** [PivotRight](SmoothedSDP/PivotRight.lean) fills out a symmetric matrix from the prescribed core entries and undoes the congruence. [CoreOperator](SmoothedSDP/CoreOperator.lean) uses ordinary symmetric entries for this map. [CompleteKernel](SmoothedSDP/CompleteKernel.lean) completes the kernel basis before the contact is observed. [RealMinor](SmoothedSDP/RealMinor.lean) chooses a minor of maximal absolute determinant. Expanding the determinant of a right inverse product gives a lower bound. Replacing one column at a time gives an inverse bound by Cramer's rule. [CoreMinor](SmoothedSDP/CoreMinor.lean#L68) proves, for the same minor,

  ```math
   |\det D_*|\ge n^{-8n^3},\qquad
   \|D_*^{-1}\|_F\le R,\qquad J-e\le |K|\le J.
  ```

- **Equation (45).** [CoreSplit](SmoothedSDP/CoreSplit.lean) and [SelectedColumns](SmoothedSDP/SelectedColumns.lean) separate the selected variables using the actual grid identity. The completion columns have zero coefficient. For fixed parameters the [center](SmoothedSDP/PivotEvent.lean) is unchanged when the selected columns are changed.
- **Equation (46).** [PivotTransfer](SmoothedSDP/PivotTransfer.lean) and [BandErrors](SmoothedSDP/BandErrors.lean) set the finest errors equal to the true measurements beyond the first band. Coarsening truncates the next band for any allowed error vector, changing each residual by at most $W^{-100n^4}$ times the new radius. [FreshColumn](SmoothedSDP/FreshColumn.lean) and [SelectedFresh](SmoothedSDP/SelectedFresh.lean) prove the fresh column estimate uniformly in the center for each fixed parameter value. [secondDrawEvent.pivot_event](SmoothedSDP/PivotEvent.lean#L96) proves that every qualifying second draw satisfies the finest inequalities and fresh tests for some minor.

## The probability estimate for a fixed minor

[PivotEvent](SmoothedSDP/PivotEvent.lean#L47) quantifies over the projection, its factorization, $x,t$ and the free errors. For each fixed minor with $J>m$ and each first draw in the parameter range of [the second test](Equation41.md), [pivot_event_bound](SmoothedSDP/ActualMinor.lean#L50) bounds the probability of this event by the following quantity with $c=31232$.

$$
 n^{c(em+J)}
 W^{(2e+1)(\beta+1)-\sum_{i=0}^{L-1}j_i^+\psi_{i+1}}.
$$

A bound for a fresh column at a fixed parameter does not by itself control the event that some parameters work after seeing all the columns. The [application of Lemma 10](Equation41.md) conditions on the unselected columns, represents the residuals as rational functions of the $e$ distinguished variables, and verifies the compact domains, degrees, dimensions, radii and probabilities.

[MinorUnion](SmoothedSDP/MinorUnion.lean) sums over at most $n^{2J}$ ordered choices, increasing $c$ to $c+2$. The [first test](SmoothedSDP/YProduct.lean) supplies (39). The $0.029$ gain per excess position pays for the factors that depend on $J-m$. [ShapeSum](SmoothedSDP/ShapeSum.lean) and [MatrixCase](SmoothedSDP/MatrixCase.lean) complete the summation leading from (41) to the matrix row of Lemma 5. The [vector case](Section5.md) and the [high-profile case](AppendixC.md) give the other two rows.
