# Weak SDP optimization in binary time

[weak_optimization](SmoothedSDP/WeakMachine.lean#L60) proves the existence of one finite binary-stack transducer and one time exponent for all legal inputs. The proof discharges [WeakSDPMachine](SmoothedSDP/SolverContracts.lean#L37) in the reduction of Lemma 3 and Theorem 1. The [multitape theorem](SmoothedSDP/TuringTheorem.lean#L72) proves the same conclusion on deterministic Turing machines. Neither result assumes an external solver.

## Statement and scope

Let $H$ be an affine space of symmetric matrices given by rational trace equations, $F=H\cap\mathbb S_+^s$, and $C$ a rational symmetric objective. A [valid input](SmoothedSDP/WeakGeometry.lean#L18) supplies a rational feasible center $Y_0$ and rational radii $0<r\le R$ such that

$$
H\cap\overline B_F(Y_0,r)\subseteq F\subseteq\overline B_F(Y_0,R).
$$

Here the balls use the Frobenius norm. The equation and coordinate index sets are finite, nonempty and encoded by binary keys. For a unary precision request $k$, write $x$ for the encoded pair consisting of $k$ and the slice. In at most $(|x|+2)^d$ transitions the machine writes a rational matrix $Y$ satisfying

$$
Y\in F,\qquad \operatorname{tr}(CY)\le \operatorname{tr}(CZ)+2^{-k}
        \quad\text{for every real } Z\in F.
$$

Only the objective is approximated. The validity conditions are premises. This result alone cannot decide feasibility for an arbitrary rational SDP with an unknown feasible set.

## Projection onto the affine space

The iteration uses $q=s^2$ real coordinates. [CutCoordinates](SmoothedSDP/CutCoordinates.lean) forms a rational symmetric matrix $G$ by adding the operator $X\mapsto X-X^\top$ to the Gram operator of the trace equations. Its [kernel](SmoothedSDP/CutTangent.lean) consists precisely of the directions parallel to $H$.

Write $c_j$ and $B_j$ for the coefficients of $t^j$ in $\det(I+tG)$ and $\operatorname{adj}(I+tG)$. For the last index $j$ with $c_j\ne0$, [KernelPoly](SmoothedSDP/KernelPoly.lean) proves that $P=B_j/c_j$ is symmetric, $GP=0$, and $P$ fixes every real vector in $\ker G$. This computes the orthogonal projector even with redundant equations. [KernelProgram](SmoothedSDP/KernelProgram.lean) implements the formula using the [determinant recurrence](Determinant.md).

The query at a vector $z$ is $Y_0+Pz$ with the coordinates reshaped into a matrix. [CutProjection](SmoothedSDP/CutProjection.lean) shows that this map lands in $H$, fixes the translated plane, contracts distances and pulls trace functionals back to dot products. Hence an ambient ball can be used even when $H$ is lower dimensional.

## Separation using rational arithmetic

For a query matrix $Y$, let $D$ be the product of its entry denominators, $B=1+\sum_{ij}|DY_{ij}|$ and $\delta=1/(2DB^s)$. The [spectral gap estimate](SmoothedSDP/CutGap.lean#L98) ensures that if $Y$ has a negative eigenvalue, $Y+\delta I$ fails to be positive definite.

Order the coordinates by their [binary keys](SmoothedSDP/KeyRank.lean). In the first leading block of $Y+\delta I$ that fails to be positive definite, the preceding block is positive definite. Completing the square gives a [rational direction](SmoothedSDP/CutDirection.lean#L194) $v$ with $v^\top Yv<0$. The computation [tries all possible last indices](SmoothedSDP/CutForm.lean), using a padded inverse obtained by [Cramer's rule](SmoothedSDP/CutInverse.lean). Only directions whose quadratic form is strictly negative contribute to $N=\sum vv^\top$. For such a failed query, $N\succeq0$ and $\operatorname{tr}(NY)<0$.

[CutValid](SmoothedSDP/CutValid.lean#L60) verifies the resulting test. The matrix functional is $-N$ on an infeasible query and $C$ on a feasible query. Its pullback is a rational vector $g$. All feasible points in the first case, and all strictly better feasible points in the second case, lie on the retained side $g^\top(y-z)<0$.

## A ball of good competitors

Given any feasible $Z$, set $\varepsilon=2^{-k}$, $L=1+\sum_{ij}|C_{ij}|$, and

$$
\lambda=\frac{\varepsilon}{2LR+\varepsilon},\qquad \rho=\lambda r.
$$

[good_ball](SmoothedSDP/CutBall.lean#L81) maps the inner ball by $U\mapsto(1-\lambda)Z+\lambda U$. This gives a relative ball of radius $\rho$ consisting of feasible points with objective at most $\operatorname{tr}(CZ)+\varepsilon$. Its center lies within $R$ of $Y_0$. Projection sends the corresponding ambient ball into the relative ball. If every feasible query were worse than this target, the ambient ball would survive every strict cut.

## Dyadic ellipsoid iteration

[WeakMethod](SmoothedSDP/WeakMethod.lean) takes $b$ to be the sum of the binary sizes of $1/\rho$ and $R$, so $2^{-b}\le\rho\le R\le2^b$. The [iteration](SmoothedSDP/EllipsoidPlan.lean) starts at $z=0$, $A=2^{2(b+1)}I$. Its parameters are

$$
\eta=\frac1{1024q},\qquad
T=32768q\big((2(b+1)+2b)q+1\big),\qquad
p=T+23+3q.
$$

For $g\ne0$, [dyadic scaling](SmoothedSDP/EllipsoidRoundBounds.lean#L27) computes $v$ parallel to $g$ with $1/16\le v^\top A v\le1$ from the numerator and denominator lengths of $g^\top A g$. Set $u=Av$. With componentwise truncation toward zero on the grid of mesh $2^{-p}$, the update is

$$
z'=\operatorname{round}_p(z-\eta u),\qquad
A'=\operatorname{round}_p\big((1+5\eta^2)A-\eta uu^\top\big).
$$

[advance](SmoothedSDP/EllipsoidRun.lean#L58) proves containment on the retained side, positive definiteness, bounds on the new center and shape, and for a nonzero cut the [determinant contraction](SmoothedSDP/EllipsoidDet.lean#L111) $\det A'\le(1-\eta/32)\det A$. The [invariant](SmoothedSDP/EllipsoidInvariant.lean) includes $2^{-t}I\preceq A_t\preceq 2^{2(b+1)+t}I$. The proof controls the truncation errors in the center and shape separately.

A zero normal makes the strict halfspace empty. Otherwise, [EllipsoidVolume](SmoothedSDP/EllipsoidVolume.lean) shows that after $T$ steps the determinant is too small to contain a ball of radius $2^{-b}$. The [covering theorem](SmoothedSDP/EllipsoidCover.lean#L34) rules out the surviving ball above. [select_solves](SmoothedSDP/CutSolution.lean#L47) therefore justifies choosing the [first feasible minimizer](SmoothedSDP/CutSelect.lean) among the $T+1$ queries.

## Bit complexity and application to Lemma 3

The [state size](SmoothedSDP/EllipsoidSize.lean#L47) and [encoded record length](SmoothedSDP/EllipsoidBudget.lean) bounds are uniform in the iteration number. [EllipsoidTime](SmoothedSDP/EllipsoidTime.lean#L48) implements bounded iteration with the [rational cut computation](SmoothedSDP/CutReady.lean). [slice_solve](SmoothedSDP/WeakMethod.lean#L55) tabulates the queries, allowing a fresh run to compute each center, then selects the result. [weak_machine](SmoothedSDP/WeakMachine.lean#L19) proves that a single machine works across the finite index types. The [simulation](SmoothedSDP/Multitape.lean#L260) preserves the complete matrix word with at most a factor of two in time. The iteration constants are conservative, and the project does not extract a practical numerical solver.

For the specific faces used by the two sign statistics, Lean proves the required center and radius conditions. [lemma3_approx](SmoothedSDP/ExactTheorem.lean#L17) gives accuracy $2^{-k}$ on ordinary inputs, and [lemma3_grid_approx](SmoothedSDP/ExactTheorem.lean#L30) gives one precision request for every draw of a given grid. Both results are independent of exact decision algorithms. The [proof of Theorem 1](SmoothedSDP/VerifiedTheorem.lean#L97) also uses the weak optimizer in the [exact decision procedure](ExactDecision.md) for inconclusive sign tests.
