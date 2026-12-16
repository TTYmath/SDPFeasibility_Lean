# The arithmetic profile and Lemmas 8 and 9

Here $R=2^{(N+2)^{100}}$, $n\ge2$ and $p\le n^2$. The large powers appearing below are sufficient bounds. The proof makes no claim of sharpness.

## Identifying the profile in (12)

For a rational space $E\subset\mathbb R^p$, let $D(E)$ be the covolume of $E\cap\mathbb Z^p$ in $E$. Lean represents $E$ by the real row span of a matrix $Q\in\mathbb Z^{e\times p}$ for which $Q\mathbb Z^p=\mathbb Z^e$. [Primitive.lean](SmoothedSDP/Primitive.lean) and [RationalSpace.lean](SmoothedSDP/RationalSpace.lean) show that every rational space has such a representation, and that the rows give a basis of the entire integer lattice of the space. The height $\sqrt{\det(QQ^\top)}$ is independent of the choice of basis.

The function [profile](SmoothedSDP/Profile.lean#L34) takes a radius as its last argument. [profile_isLeast](SmoothedSDP/RationalSpace.lean#L187) proves that for $W>1$ and $r\ge0$ its value is the attained minimum

```math
 \min_{\mathrm{dist}(v,E)\le r}
 \big(\log_W D(E)+0.03\dim E\big)
```

over rational subspaces, with Euclidean distance in coefficient coordinates. In particular $r=R^{-s}$ gives $F_v(s)$. The minimum exists because the squared heights for each fixed dimension are positive integers and the full space is admissible. The formalization uses a basis of rational-coordinate vectors as an equivalent definition of rationality.

For a symmetric matrix the coefficients of the independent noise entries are $Y_{ii}$ and $2Y_{ij}$ for $`i<j`$. [ContactDirections.lean](SmoothedSDP/ContactDirections.lean) checks the trace identity and the two norm inequalities in (11b). These coefficients are used in the profile of the matrix direction.

## Lemma 8(i)

[lemma8_basis](SmoothedSDP/Lemma8.lean#L64) constructs an integer basis $b_1,\ldots,b_e$ of $E\cap\mathbb Z^p$ satisfying

```math
  \prod_i\|b_i\|_2 \le n^{7e} D(E).
```

This works even if $E$ does not minimize a profile.

1. [Successive.lean](SmoothedSDP/Successive.lean) selects a shortest integer vector outside each previous real span by minimizing the integer squared length. Write the resulting lengths as $\lambda_i$.
2. [OrthogonalFlag.lean](SmoothedSDP/OrthogonalFlag.lean) gives orthogonal coordinates adapted to these spans. If the last nonzero coordinate of an integer lattice vector has index $i$, its length is at least $\lambda_i$.
3. [MinVolume.lean](SmoothedSDP/MinVolume.lean) applies the convex body theorem to the inverse image of a box with half widths $\lambda_i/(e+1)$. A nonzero lattice vector in this box would contradict the preceding lower bound. This gives $\prod_i\lambda_i\le(e+1)^eD(E)$.
4. [FlagBasis.lean](SmoothedSDP/FlagBasis.lean) passes from independent vectors to generators of the successive saturated quotients. Rounding the components in the earlier span controls the length increase. The resulting matrix generates exactly the same integer lattice as $Q$.

## A covering and separation argument

[cover_separate](SmoothedSDP/Separation.lean#L58) is used in both remaining proofs. Given a real space $V$ and $T\ge0$, choose a rational $L\subseteq V$ of maximal dimension $k$ such that each point of $L$ is within coordinate distance $kT/2$ of $L\cap\mathbb Z^p$. The zero space is eligible. If $z\in V\cap\mathbb Z^p$ is within coordinate distance $T$ of some point in $L$, then $z\in L$. Otherwise adjoining $z$ and rounding its coefficient to the nearest integer would produce a larger eligible space. The covering radius can be relaxed to $pT/2$.

## Lemma 8(ii)

[lemma8_kernel](SmoothedSDP/Lemma8Kernel.lean#L41) assumes $W\ge n^{400}$ and that $E$ attains the profile at the specified radius. It gives an integer matrix $B$ spanning $E^\perp$ with column lengths at most $W^{0.08}$ and $`\|Bu\|_2^2\ge\|u\|_2^2`$ for all real $u$. The columns need only be a real basis of the kernel.

Apply the preceding construction inside $V=\ker Q$. If $L$ were a proper subspace, [Completion.lean](SmoothedSDP/Completion.lean) would extend $Q$ by $h>0$ rows to a surjective integer matrix with kernel $L$. The enlarged row space still approximates $v$. Optimality gives $D(E)\le D(L^\perp)W^{0.03h}$. A [Schur complement](SmoothedSDP/Schur.lean) expresses the determinant ratio through the extra rows restricted to $\ker Q$. [Minkowski.lean](SmoothedSDP/Minkowski.lean) gives a short real vector in $\ker Q$ whose image in the extra rows is integral and nonzero. An integral lift of the same image differs from it by a point of $L$. The lift contradicts separation.

Thus the covering property holds on the entire kernel. [OptimalKernel.lean](SmoothedSDP/OptimalKernel.lean) proves this step and [Rounding.lean](SmoothedSDP/Rounding.lean) rounds a suitably scaled orthonormal basis, controlling the error in all linear combinations. The conclusion includes the empty kernel basis when $e=p$.

## Lemma 9

[lemma9](SmoothedSDP/Lemma9.lean#L97) takes $n\le N$, $n^{200}\le W\le 2^N$, $W^{1/4}\le H\le 2W$, integer $s\ge2$ and $`\|v\|_2\ge1`$. For a uniform $`X\in\{0,\ldots,H-1\}^p`$, any fixed $q\in\mathbb R^p$ and every $z\in\mathbb R$, it proves

```math
 \Pr\{|(q+X)^\top v-z|\le R^{-s}\}\le W^{-F_v(s-1)-0.06}.
```

This statement allows translated rows and does not need the upper bounds on $s$ and $`\|v\|_2`$ in the manuscript.

Both proofs count disjoint translates of the successful set. Appendix B.2 uses Euclidean covering radii. Lean works with coordinate bounds.

1. For the successful points, every difference $d$ has $|d^\top v|\le2R^{-s}$. Choose independent differences and an invertible integer minor. [Cramer.lean](SmoothedSDP/Cramer.lean) and [Correction.lean](SmoothedSDP/Correction.lean) correct $v$ to a normal $w$ annihilating every difference. The minor has absolute determinant at least one. The size estimate $`2p\,p!H^p\le R`$ gives $`\|w-v\|_2\le R^{-(s-1)}`$, so $w\ne0$.
2. Put $t=\lceil W^{0.14}\rceil$ and use covering and separation in $V=w^\perp$ with $T=2(t+1)$. Take a surjective integer matrix $Q$ with kernel $L$. Its rank $j$ is positive, and its row space is admissible for $F_v(s-1)$ since it contains $w$.
3. [MaxMinor.lean](SmoothedSDP/MaxMinor.lean) gives an invertible minor $M$ with $D(L^\perp)\le p^j|\det M|$. [Residues.lean](SmoothedSDP/Residues.lean) uses representatives modulo $M\mathbb Z^j$ and digit vectors to produce $k=|\det M|t^j$ distinct integer images with small real lifts. By surjectivity they also have integral lifts. Covering shortens these integral lifts to coordinate size at most $(p+1)(t+1)$.
4. [ShiftPacking.lean](SmoothedSDP/ShiftPacking.lean) shows that a difference of two such shifts in $V$ must lie in $L$ by separation, forcing their images to agree. The $k$ translated copies of the successful points are therefore disjoint.
5. [IntervalSize.lean](SmoothedSDP/IntervalSize.lean) verifies $4p(p+1)(t+1)\le H$ and $2pW^{0.09}\le t$. The enlarged box has at most $2H^p$ points. [PackingBound.lean](SmoothedSDP/PackingBound.lean) proves $k\ge2W^{F_v(s-1)+0.06}$. Comparing these two counts yields the bound.

## Dependence on the data

Lemma 9 concerns a fixed direction. The matrix test of (39) allows the direction to depend on the observations. [ProfileRows.lean](SmoothedSDP/ProfileRows.lean) combines Lemmas 9 and 10, and [LinearRows.lean](SmoothedSDP/LinearRows.lean) handles the linear parameterization. [YFirst.lean](SmoothedSDP/YFirst.lean#L119) charges $e+1$ parameters for the projected vector and the scalar $u$. [YResidual.lean](SmoothedSDP/YResidual.lean) derives the projected residual from the contact inequality, and [SelectedBounds.lean](SmoothedSDP/SelectedBounds.lean) proves $F_Y(A-22)\ge\beta-0.02$.

For a fixed record, [fixed_y_product](SmoothedSDP/YProduct.lean#L57) bounds the probability on the original grid by

```math
  2\exp(31m)\left(W^{-\beta-0.04}\right)^{(m-e-1)_+}\,r,
```

provided the conditional probability for the second draw is at most $r$ for every first draw. The leading 2 comes from comparing the original and enlarged grids. [The matrix proof guide](AppendixE.md) explains how Lean counts the records and sums their weights, using the [proved estimate for the second draw](Equation41.md).
