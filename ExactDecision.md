# Exact SDP decision from weak optimization

[Theorem 1](SmoothedSDP/PaperTheorem.lean#L16) requires a correct decision on every draw. A small probability for the event $f=0$ still leaves the task of deciding those instances. The [exact machine](SmoothedSDP/VerifiedTheorem.lean#L18) solves both SDP problems in the dimensions of the paper. It uses polynomial time in $n^m M$, where $M$ is the length of the ordinary binary input. No perturbation hypothesis enters this bound.

The key is a **single weak optimization at an explicitly bounded precision**. A polynomial elimination argument justifies that precision. Only the proof uses the elimination determinant. The machine computes the precision from the input length and the two dimensions.

## 1. Two optimization problems on a cube

Write $\mathcal A(Y)_i=\mathrm{tr}(A_iY)$ and $L(x)=\sum_i x_i A_i$. For $t>0$ and $`\|x\|_\infty\le1`$ form the symmetric matrices

```math
F_{\mathrm{P}}(t,x)=\mathrm{diag}\big(-b^\top x,\ L(x)-t(b^\top x)I\big),
\qquad
F_{\mathrm{D}}(t,x)=\mathrm{diag}\big(0,\ tA_0+L(x)\big).
```

For either pencil define $`g(t)=\max_{\|x\|_\infty\le1}\lambda_{\min}(F(t,x))`$. [ExactData](SmoothedSDP/ExactData.lean) defines the matrices. Lean proves [attainment](SmoothedSDP/ExactGeometryBase.lean#L35) and [continuity](SmoothedSDP/ExactGeometryContinuous.lean#L99) in $t$. The scalar blocks and the availability of $x=0$ imply $g_{\mathrm{P}}\ge0$ and $g_{\mathrm{D}}\le0$.

The [primal equivalence](SmoothedSDP/ExactGeometry.lean#L38) is

```math
g_{\mathrm{P}}(t)\le0
\quad\Longleftrightarrow\quad
\exists Y\succeq0,\quad \mathcal A(Y)=b,\quad t\,\mathrm{tr}(Y)\le1.
```

For the forward implication, minimax on the cube and the compact set $Z\succeq0$, $v\ge0$, $\mathrm{tr}(Z)+v=1$ gives $`\mathcal A(Z)=(t\,\mathrm{tr}(Z)+v)b`$. Indeed the linear functional in $x$ must be nonpositive throughout the symmetric cube and hence vanish. The factor $`t\,\mathrm{tr}(Z)+v`$ is positive. Dividing $Z$ by this factor gives the required $Y$. Conversely, if the maximum were positive, the maximizing $x$ would satisfy $`b^\top x<0`$ and $L(x)-t(b^\top x)I\succ0$. Pairing with $Y$ gives $`(1-t\,\mathrm{tr}(Y))b^\top x\le0`$, which is impossible for nonzero $Y$. If $Y=0$, then $b=0$ already contradicts $`b^\top x<0`$.

The [dual equivalence](SmoothedSDP/ExactGeometry.lean#L79) follows by writing $x=ty$,

```math
g_{\mathrm{D}}(t)\ge0
\quad\Longleftrightarrow\quad
\exists y,\quad A_0+L(y)\succeq0,\quad t\|y\|_\infty\le1.
```

In either case the original problem is feasible precisely when the specified sign condition holds for **some** $t>0$. It then holds for every smaller positive $t$. The remaining question is how small a single value of $t$ must be.

## 2. An integer polynomial for the optimum

Let $d$ be a [common positive denominator](SmoothedSDP/ExactDenominator.lean#L39) for the data. For each pencil construct

$$
H(t,u,x)=d^{n+1}\det(F(t,x)-uI)\prod_{i=1}^m(1-x_i^2).
$$

[ExactBarrier](SmoothedSDP/ExactBarrier.lean) constructs this polynomial over $\mathbb Z[t,u]$, and [eval_barrier](SmoothedSDP/ExactEvaluation.lean#L45) proves the formula. In the region $`\|x\|_\infty\le1`$, $u\le\lambda_{\min}(F(t,x))$, its value is positive exactly when both inequalities are strict. This [interior condition](SmoothedSDP/ExactInterior.lean#L62) uses positive semidefiniteness of the shifted matrix. The sign of a determinant alone does not test positive semidefiniteness.

Fix $t$ and let $D=2(n+1+2m)+1$, which bounds the degree in $x$. Put $Q(x)=1+\sum_i x_i^{D+1}>0$. Consider the additional condition

$$
H(t,u,x)\ge\delta Q(x), \qquad \delta>0.
$$

For any $`a<g(t)`$, continuity gives an interior point of the cube with least eigenvalue greater than $a$. Thus for sufficiently small $\delta$ the condition holds there at $u=a$. Maximize $u$ over the original region with this additional condition and $a\le u\le g(t)$. The set is compact. At a maximizer both original inequalities are strict, so any strict excess over $\delta Q$ would allow a further increase in $u$. The same argument shows that $H-\delta Q$ has a local maximum of zero in $x$. Hence

$$
H(t,u,x)=\delta Q(x),\qquad
\partial_i H(t,u,x)=\delta(D+1)x_i^D.
$$

[tangency](SmoothedSDP/ExactTangency.lean#L37) proves existence of such solutions with $\delta$ arbitrarily near zero and $u$ arbitrarily near $g(t)$. [tangency_gradient](SmoothedSDP/ExactDerivative.lean#L48) identifies the derivatives. No differentiation of the least eigenvalue or regularity of the optimizing eigenspace is needed.

## 3. Eliminate the cube coordinates

The [coefficient matrix](SmoothedSDP/MacaulayMatrix.lean#L21) uses all monomials of total degree at most $mD+D+1$ as row and column indices. In the row for exponent $\alpha$, use the coefficients of the following polynomial.

* If every $`\alpha_i<D`$, take $x^\alpha(H-\delta Q)$.
* Otherwise choose an $i$ with $\alpha_i\ge D$ and take $x^{\alpha-De_i}(\partial_iH-\delta(D+1)x_i^D)$.

The [degree proof](SmoothedSDP/MacaulayEntries.lean) shows that all terms fit in the chosen columns. At a common solution the vector of monomials is a null vector. Its constant coordinate is one, so the [determinant vanishes](SmoothedSDP/MacaulayVanish.lean#L96).

Write this determinant as $R(t,u,\delta)=\det(L_0-\delta T)$. Its highest coefficient in $\delta$ is nonzero. In $T$, rows of the second kind have just the diagonal entry $D+1$. Rows of the first kind have diagonal entry one and all off-diagonal terms in columns of the second kind. This proves [nonvanishing](SmoothedSDP/MacaulayDet.lean#L78) without a genericity condition on the input.

Let $j$ be the least exponent of $\delta$ having a nonzero polynomial coefficient and put $P(t,u)=[\delta^j]R$. At the solutions above $R/\delta^j$ vanishes. This quotient is a polynomial, so by [continuity](SmoothedSDP/ExactLimit.lean#L52) at $(g(t),0)$ it follows that

$$
P\ne0,\qquad P(t,g(t))=0\quad\text{for all real }t.
$$

Choosing $j$ before specializing $t$ gives one polynomial for the entire graph.

## 4. An explicit separation bound

Set $S=n^m M$ and $B=S^{100}$. [ExactMass](SmoothedSDP/ExactMass.lean) weights a monomial $t^i u^j$ by $2^{i+j}$ and sums the absolute values of its weighted coefficients. The proof controls this sum under addition, multiplication and determinants. [barrier_mass](SmoothedSDP/ExactBarrierMass.lean#L95) gives a bound of $2^{M^{20}}$ for $H$, with weight one on the $x$ variables. The matrix has at most $(mD+D+2)^m$ rows. Since $`m<n(n+1)/2`$, the [determinant estimate](SmoothedSDP/MacaulayMass.lean#L89) yields the following [bounded polynomial relation](SmoothedSDP/ExactDecisionProof.lean#L19),

```math
\sum_{i,j}|P_{ij}|\,2^{i+j}\le 2^B.
```

For $`0<t\le1`$ and $2^B t\le1/2$, consider the first nonzero coefficient $A(t)$ in ascending powers of $u$. The lowest nonzero power of $t$ in $A$ has exponent at most $B$ and an integer coefficient of magnitude at least one. Bounding the remaining terms gives $|A(t)|\ge t^B/2$. For a nonzero root $u$ with $|u|\le1$, cancel the lowest power of $u$ and bound the remaining terms by $2^B|u|$. The resulting [inequality](SmoothedSDP/ExactStabilityRoot.lean#L83) also holds for $|u|>1$,

$$
g(t)\ne0\quad\Longrightarrow\quad |g(t)|\ge \frac{t^B}{2\cdot 2^B}.
$$

Choose $c=S^{103}$, $k=S^{210}$ and $`t_*=2^{-c}`$. On every interval $`[s,t_*]`$ with $s>0$, all nonzero values of $g$ stay a positive distance from zero. Continuity and the intermediate value theorem [propagate the sign test](SmoothedSDP/ExactStability.lean#L44) from $s$ to $`t_*`$. For a solution at a larger parameter, monotonicity gives the sign condition at $`t_*`$. Thus $`t_*`$ suffices for exact decision. The [arithmetic estimates](SmoothedSDP/ExactBudget.lean#L40) give $c\ge B+2$ and $k\ge cB+B+2$, so every nonzero value at $`t_*`$ has magnitude at least $2^{-k}$.

Lean separately states [the fixed test](SmoothedSDP/ExactRadius.lean#L8) and [the solution bounds](SmoothedSDP/ExactRadius.lean#L20). In particular, whenever the primal is feasible, some feasible matrix has trace at most $2^c$. Whenever the dual is feasible, some feasible vector has sup norm at most $2^c$.

## 5. The exact machine and the mean running time

The [machine](SmoothedSDP/ExactProgram.lean#L77) forms the bordered pencil at $`t_*`$, fixes the homogenizing coordinate at one and uses [weak SDP optimization](WeakOptimization.md) to obtain a rational $q$ with $`|q-g(t_*)|\le 2^{-(k+2)}`$. Its [decision rule](SmoothedSDP/ExactProgramValue.lean#L60) accepts the primal if $`q<2^{-(k+1)}`$ and the dual if $`-q<2^{-(k+1)}`$. This accepts an exact zero and rejects every infeasible instance, including weakly infeasible ones.

The [precision calculation](SmoothedSDP/ExactProgram.lean#L58), formation of the matrices and evaluation of the optimum all run in time polynomial in $S$. The machine receives only the ordinary rational instance. The large exponents are sufficient for the complexity theorem and make the literal procedure impractical.

[Exact.assemble_pointwise](SmoothedSDP/ExactAssembly.lean#L42) runs the polynomial-time sign test first. Its inconclusive output triggers the exact program. For large $m$, Proposition 2 and the short-input estimate control this probability. For bounded $m$ the exact cost itself is polynomial. [Theorem 1](SmoothedSDP/PaperTheorem.lean#L16) bounds the expectation and the [tail](SmoothedSDP/RuntimeTail.lean#L55) of the first halting time of the same deterministic multitape Turing machines. [Machines.md](Machines.md) explains the simulation and [Lemma3.md](Lemma3.md) explains the cost calculation.
