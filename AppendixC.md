# The high-profile case of Lemma 5

[high_profile_half](SmoothedSDP/HighProfile.lean#L20) proves the first row of Lemma 5. For simultaneous normalized contacts satisfying the cross inequalities, let $S$ be the exceptional draws where the two profiles of the chosen contact are at least $\xi m$. With $d=n(n+1)/2$ and $W=2^\ell$, Lean proves

$$
 \frac{|S|}{W^{md}}\le W^{-\xi m/2}.
$$

The theorem requires $n\ge3$, $1\le m\le n^2$, $m,\ell\le N$, $W\ge n^{10000}$ and $`0<\xi\le0.18`$. The proof of [Proposition 2](SmoothedSDP/Proposition2.lean#L54) constructs the contacts itself and uses a larger cutoff to cover all three cases. The [weakened bound](SmoothedSDP/HighProfile.lean#L61) gives the exponent $-\xi m/360$ needed there.

Appendix C and its formalization choose one class of inputs at each step and prove a lower bound on its size. This removes the need to sum over complete records of different lengths.

## 1. From the perturbation grid to integer arrays

[HighArray](SmoothedSDP/HighArray.lean) lists each upper triangle once and doubles the off-diagonal coefficients of $Y$. It verifies injectivity, the exact grid cardinality, and (51) for each ordered pair of exceptional draws. Applying (51) in both orders gives the two inequalities used in a collision. The contacts can depend on the entire draw.

Fix $H=W^{1/100}$ and $G=\xi m$. The [induction](SmoothedSDP/HighInduction.lean#L33) keeps an upper bound $s$ on each excluded space's cost. If $`s<G`$, the target is a set of distinct translated arrays of cardinality at least

$$
 2 W^{(G-s)/2}|S|
$$

for the current input set $S$. [Boost](SmoothedSDP/HighBoostBase.lean) also requires every output to be within a specified displacement of some input. [Steered](SmoothedSDP/HighMove.lean) enforces the operator bound and the allowed row and column spaces of that displacement. This is the information needed to combine different continuations.

## 2. Directions and the least scale

For an excluded rational space $E$, the cost is $\log_W\det E+0.03\dim E$. The [invariant](SmoothedSDP/HighSpaceBase.lean) says that no rational extension of $E$ has lower cost. [HighSpaceMin](SmoothedSDP/HighSpaceMin.lean) proves existence of a minimizing extension. The [height argument](SmoothedSDP/HighSpace.lean) gives separation $H^{-3}$ between distinct projected integer points in $L=E^\perp$. When $`s<G`$, both projected directions have norm above the contact threshold.

[HighPivot](SmoothedSDP/HighPivot.lean) projects scaled ambient coordinate vectors, rounds them in $L$ and includes both signs. A pivot $e$ from this fixed list has $`e^\top x\ge\|\Pi_L x\|`$. Normalize $a=\Pi_L x/(e^\top x)$ and use $b,f,K$ for the other side. Both directions have norm at most one. [HighScale](SmoothedSDP/HighScale.lean#L104) uses a finite pigeonhole argument to obtain the least $1\le q\le H^{26m}$ with

```math
 \|qa-\Pi_L z\|\le H^{-25}\quad\text{or}\quad
 \|qb-\Pi_K z'\|\le H^{-25}
```

for integral $z$ or $z'$. If necessary, reverse the roles and use $-U^\top$. The [scale estimate](SmoothedSDP/HighScaleBounds.lean) bounds the normalized error in (51) uniformly over all these choices.

## 3. A covering estimate proved inside Lean

The proof uses a ball intersected with a strip in ambient dimension $p$,

```math
 B=\{x\in L:\|x\|\le R,\ |a^\top x|\le S_0\}.
```

[slab_transfer](SmoothedSDP/HighTransfer.lean#L73) proves that if every projected integer vector bounded in absolute pairing by $2p$ throughout $B$ vanishes, then every point of $L$ is within $p^2B$ of an integer vector in $L$.

* [HighSeparate](SmoothedSDP/HighSeparate.lean) chooses a maximal-dimensional rational subspace already covered at the appropriate scale. A primitive integer quotient describes the remaining directions.
* [HighPolar](SmoothedSDP/HighPolar.lean#L72) chooses determinant-maximizing columns in the quotient image of the body. Minkowski's theorem and Cramer's rule yield either a nonzero integer point in the enlarged image or a small nonzero integer functional. [HighTransfer](SmoothedSDP/HighTransfer.lean) rules out the latter by the hypothesis and uses the former to force full coverage.
* For $R=H^{29}$ and $S_0=H^{31}/q$, [HighNoHit](SmoothedSDP/HighNoHit.lean) rules out a small nonzero projected integer vector $l$. Testing in the pivot direction gives $j=e^\top l\in\mathbb Z$, $`|j|<q`$, and $`\|l-ja\|\le H^{-25}`$. Nonzero $j$ contradicts leastness of $q$. Zero $j$ contradicts spacing. [HighSpan](SmoothedSDP/HighSpan.lean#L85) extracts at most $p$ integral spanning vectors with both bounds enlarged by $3p^2$.

This proves the transference estimate needed here without assuming the external transference theorem quoted in the paper.

## 4. Centers, rounding and decoding

Set $k=H^{-14}/q$. On the side of the hit use $c=\Pi_L z/q$. For the second side, [HighScaleCenter](SmoothedSDP/HighScaleCenter.lean) shifts cubes in ambient coordinates and projects the centers back onto $K$. The direction differences already belong to $K$, so projection preserves their pairing with a center difference. [HighRestrict](SmoothedSDP/HighRestrict.lean#L17) chooses one shift from $2p$ possibilities, where $p$ is the second side's dimension. At least half the chosen inputs stay away from all boundaries.

[HighScaleStep](SmoothedSDP/HighScaleStep.lean) updates the spaces using normals determined by the two centers, independently of the digit. Each cost increases by at most $w(q)=\log_W q+0.18$. Later displacements have small pairings with the two current directions.

For each occupied center pair choose one translation per digit $`0\le j<\lceil H^{18}q^2\rceil`$. Its real target is

$$
 H^{90}(cf^\top-eg^\top)+jH^{100}k^2 ef^\top .
$$

[HighRoundSpan](SmoothedSDP/HighRoundSpan.lean) expands the target in rank-one products of the integral spanning vectors and rounds the coefficients. [HighRound](SmoothedSDP/HighRound.lean) and [HighCell](SmoothedSDP/HighCell.lean) bound the error over the whole pair of cells, including mixed pairs from different inputs. Both one-sided errors are at most $H^{75}k$ and the scalar error is at most $H^{91}k^2$.

[HighDecodeCross](SmoothedSDP/HighDecodeCross.lean) converts equality of output arrays into normalized cross inequalities. [step_recover](SmoothedSDP/HighDecode.lean#L137) and [recover_cell](SmoothedSDP/HighRecover.lean) recover the centers and the digit even in the presence of all later moves. Equal centers force the same later spaces. Equal digits then force the same current translation, so it cancels.

## 5. Counting at each step

The choice of pivot indices, orientation and $q$ has at most $8md$ possibilities per $q$. The sum of the ratios $W^{w(q)/2}/\lceil H^{18}q^2\rceil$ over those choices is bounded by $1/5$ using the $q^{-3/2}$ sum. For a finite input set only finitely many scales are needed. [HighSelect](SmoothedSDP/HighSelect.lean) and [select_oriented](SmoothedSDP/HighGroup.lean#L49) therefore find a class $T\subseteq S$ with common choices satisfying

$$
 |T|\lceil H^{18}q^2\rceil\ge 4|S|W^{w(q)/2}.
$$

A safe shift retains at least $|T|/2$ inputs. Group them by center pair. For each group the remaining factor is at least $W^{(G-s-w(q))/2}$ by induction, or by the identity map if $s+w(q)\ge G$. Decoding ensures that the images from different pairs and digits are disjoint. Multiplication gives the claimed $2|S|W^{(G-s)/2}$. [HighBoost](SmoothedSDP/HighBoost.lean) and [HighBlock](SmoothedSDP/HighBlock.lean) carry out this count.

Each active step adds at least $0.18$ to $s$, so $m$ steps suffice. [HighRoom](SmoothedSDP/HighRoom.lean) bounds total displacement by $H^{97}=W^{0.97}$. [HighGrid](SmoothedSDP/HighGrid.lean) bounds the enlarged grid by $2W^{md}$. Comparing this with the output count at $s=0$ proves [array_density](SmoothedSDP/HighInduction.lean#L86) and hence the probability bound.

## 6. Combining the cases

[LowProfile](SmoothedSDP/LowProfile.lean#L97) first bounds draws admitting any low-profile normalized contact, using [Section 5](Section5.md) and [Section 6](Equation41.md). On the complement every normalized contact has two high profiles. The simultaneous family from [FromContacts](SmoothedSDP/FromContacts.lean) satisfies the cross inequalities, so the estimate above applies. [AfterVector](SmoothedSDP/AfterVector.lean#L44) and [Proposition2](SmoothedSDP/Proposition2.lean) combine the bounds. The [audit](Audit.lean) checks the dependency chain from the rational-input result to all three cases.
