# Lemma 3 and Theorem 1

Lean proves [Lemma 3](SmoothedSDP/VerifiedTheorem.lean#L52) and [Theorem 1](SmoothedSDP/PaperTheorem.lean#L16) for $n\ge2$ and $`1\le m<n(n+1)/2`$. The proof uses a [direct exact algorithm](ExactDecision.md), the [verified weak optimizer](WeakOptimization.md) and [Proposition 2](SmoothedSDP/Proposition2.lean#L54). It requires no external solver hypotheses.

This guide explains how the proof bounds the costs of the verified programs and how the algorithm chooses a precision from the realized input.

## Conditional reductions

| Lean declaration | What Lean checks | Hypotheses of this reduction |
| --- | --- | --- |
| [lemma3](SmoothedSDP/Lemma3.lean#L20) | Accuracy, exact decisions and operation bounds for ordinary inputs | Generic solver contracts and work charges |
| [lemma3_full](SmoothedSDP/FullCost.lean#L19) | Both bounds on the perturbation grid, with full charges and preprocessing certificates | Solver responses, including a weak output-length bound |
| [theorem1_full](SmoothedSDP/FullCost.lean#L43) | Correctness for every draw and a polynomial bound on the expected charge of [execute](SmoothedSDP/OperationRun.lean#L109) | Same responses and the interpretation of the specified charges |
| [theorem1](SmoothedSDP/MachineTheorem.lean#L111) | A uniform binary decision machine for each problem, with a polynomial bound on its mean first halting time | [Implementations](SmoothedSDP/MachineTheorem.lean#L37) of the two ordinary-input phases within polynomial overhead, in addition to the solver contracts |

The word `full` in these names means that each call is charged at its full upper bound. The table records assumptions of intermediate results. [Exact.assemble_pointwise](SmoothedSDP/ExactAssembly.lean#L42) bounds the cost of the actual machines on each draw in the dimensions of Theorem 1.

## Algorithmic estimates used in the charge model

[Responses](SmoothedSDP/UpperCharges.lean#L133) fixes answers before any instance or distribution is chosen. The answers must satisfy the mathematical specifications below. [Responses.full](SmoothedSDP/UpperCharges.lean#L151) supplies costs independently of any time reported by a solver. One common natural exponent $h$ may be increased to absorb fixed constants, polynomial arithmetic and encoding overheads. Published estimates motivate these formulas. The conditional reduction uses the two exact solver contracts below. The proof of Theorem 1 bounds the cost of the direct exact algorithm using the same budgets.

* **Linear inequalities on a PSD matrix.** [Porkolab and Khachiyan](https://archive.dimacs.rutgers.edu/TechnicalReports/abstracts/1996/96-18.html) bound arithmetic operations and intermediate bit lengths. For $2r$ rational inequalities at order $n$ with maximum coefficient length $\tau$, [Porkolab.lean](SmoothedSDP/Porkolab.lean) uses $2r n^{h\min(2r,n^2)}$ operations on numbers of at most $\tau n^{h\min(2r,n^2)}$ bits. A positive common denominator can be used separately within each row. The bit budget is the operation bound times one plus the bit-length bound raised to power $h$, i.e. $`\mathrm{ops}\,(1+\mathrm{bits})^h`$.
* **One-block real decision.** For $s$ integer polynomial inequalities in $m$ existential variables, [Basu, Theorem 2.27](https://arxiv.org/pdf/1409.1534#page=16) gives the quantifier-elimination estimates used in [QEInput.lean](SmoothedSDP/QEInput.lean). With $D\ge2$ a degree bound, the budgets are $s^{m+1}D^{hm}$ operations and $(1+\tau)D^{hm}$ bits. The same polynomial conversion is used for bit work.
* **Weak optimization.** [de Klerk and Vallentin, Theorem 1.1](https://arxiv.org/pdf/1507.03549#page=2) states the ellipsoid result for rational PSD slices with a known rational center and relative Frobenius balls. [WeakGeometry.lean](SmoothedSDP/WeakGeometry.lean) specifies a rational feasible output within $2^{-k}$ of the minimum, measured against all real feasible competitors. The charge is a power of the sum of the data length, the two dimensions, the ceiling of $\log_2(R/r)$, $k$ and one. The weak response must fit this output budget. The model allows polynomial cost for evaluating the returned objective and translating it to a face estimate.
* **Elementary work.** The model uses polynomial costs for binary arithmetic, input and output, indexed array operations, loop bookkeeping and integer determinants. The [determinant machine](Determinant.md) proves polynomial bit time for rational matrices directly. [QERun.lean](SmoothedSDP/QERun.lean) separates determinant jobs from elementary operations. [UpperCharges.lean](SmoothedSDP/UpperCharges.lean) uses $t^h$ for each, where $t$ bounds the operand length and also the matrix order for a determinant. The [rational scan](SmoothedSDP/MaxWork.lean) uses a polynomial charge on the two operand lengths for cross multiplication and copying.

The parameter $h$ does not assert a lower bound on real elapsed time. The operation theorem is an inequality for the defined budgets, valid even if the responses are supplied as abstract mathematical functions. A Turing interpretation has to supply algorithms realizing them, with sufficiently large exponents.

## Lemma 3

Write $M$ for the dense binary length of the realized rational tuple including $A_0,b,n,m$. The [encoding](SmoothedSDP/DenseCode.lean) has this exact length. [UniqueEncoding.lean](SmoothedSDP/UniqueEncoding.lean) proves that equality of two codes with arbitrary trailing bits determines the dimensions, the full input and the trailing bits. The grid parameter is $N=\mathrm{size}(n,m,A_0,b,\bar A)+mn(n+1)\ell/2$. Every realization has $M\le4N$.

**Exact decision in the conditional reduction.** The primal reduction replaces each equality by its two signed inequalities. For the dual, the signs of the $n$ lower coefficients of the monic characteristic polynomial $`\det(zI+A_0+\mathcal A^*(x))`$ decide positive semidefiniteness. After clearing denominators the input consists of $n$ integer polynomials of degree at most $n$ in $m$ variables. [ExactSystems.lean](SmoothedSDP/ExactSystems.lean) proves both equivalences.

[QERun.lean](SmoothedSDP/QERun.lean#L90) accumulates integer interpolation terms over $`\{0,\ldots,n\}^{m+1}`$. [readout_eq](SmoothedSDP/QEDual.lean#L40) identifies the coefficients passed to the solver. [operation_count](SmoothedSDP/QECost.lean#L48) bounds the number of elementary operations and determinant jobs by $(2n)^{4m}(2M)^5$. [workspace](SmoothedSDP/QEWorkspace.lean#L245) bounds the lengths of addresses, cleared entries, layer updates and partial sums by $M^4+2M^3+8M^2+4M+2$. The result for either exact branch is $(2n)^{Km}(2M)^L$.

**Approximation.** The primal maximum ranges over $2m$ faces, the dual maximum over $2m+1$. [WeakRational.lean](SmoothedSDP/WeakRational.lean#L44) constructs rational trace equalities for the slack matrix. The lower box slacks recover the free coordinates. [plane_eq_range](SmoothedSDP/WeakPlane.lean#L115) proves that these equalities describe precisely the affine image. [WeakFaces.lean](SmoothedSDP/WeakFaces.lean) checks the center and relative radii $1/4$ and $5D^3$ for the box scale $D$. The minimum upper slack $2D-w$ recovers the maximum of $w$.

[slackCertificate](SmoothedSDP/SlackWork.lean#L131) gives rational formulas for the entries of all the slices and bounds the intermediate sizes and preprocessing charge. [WeakReduce.lean](SmoothedSDP/WeakReduce.lean) applies the weak algorithm separately to each face. [WeakLength.lean](SmoothedSDP/WeakLength.lean) controls the translated outputs. [scan_spec](SmoothedSDP/FaceWork.lean#L31) checks the rational maximum and sign comparison for every order that visits the faces once. The maximum preserves the $2^{-k}$ error. The approximation charge is at most $(M+k)^a$.

[lemma3_grid](SmoothedSDP/Lemma3.lean#L37) chooses one $k\le(2N)^{266}$ with $2^{-k}\le\epsilon/2$ for the whole grid. The two bounds become $(2N)^{267a}$ and $(2n)^{Km}(2N)^{3L}$. This step uses $N$ only to show the existence of an adequate precision.

## Why the algorithm can use one sign test

Appendix A.1 and the formalization both choose one precision from the realized input length $M$. The manuscript derives $N=O(M^2)$ when $M\ge\ell$. Lean uses a looser polynomial bound and makes the requested precision explicit.

1. Check $b=0$ in the primal case or $A_0\succeq0$ in the dual case. [UniformPSD](SmoothedSDP/UniformPSD.lean#L47) uses [determinant coefficients](Determinant.md) for the latter.
2. Otherwise request $k=(2M)^{1596}$ bits. For $|\hat f|>2^{-k}$ the sign is reliable. The strict negative sign means primal feasibility and the strict positive sign means dual feasibility. At equality or inside the tolerance interval use the exact test. This rule gives the correct answer for every draw, whatever $M$ is.
3. If $\ell\le M$, [reverse_dense](SmoothedSDP/RealizedPrecision.lean#L29) applies the forward encoding bound to the negative realized tuple and the same digits. This recovers the negative center, so $2N\le(2M)^6$. Hence $k\ge(2N)^{266}$. A fallback then implies $|f|\le\epsilon$.
4. If $`M<\ell`$, pad the binary code to $\ell$ bits. Distinct draws at a fixed center give distinct padded codes. There are at most $W=2^\ell$ such draws among $W^{mn(n+1)/2}$. Thus [short_probability](SmoothedSDP/ShortCode.lean#L62) bounds their probability by $W^{-m}$ for $n\ge2$.

For $`10^{10}\le m<n(n+1)/2`$ and $\ell\ge10^8\log_2 n$, [partial_decision](SmoothedSDP/PartialDecision.lean#L58) uses [Fallback.lean](SmoothedSDP/Fallback.lean) and Proposition 2 to bound the probability of an exact call by $W^{-m}+W^{-10^{-10}m}$. No independence between these events is used. For smaller $m$, the entire worst-case cost is polynomial because $m$ is bounded by an absolute constant.

[BitExpectation.lean](SmoothedSDP/BitExpectation.lean#L42) absorbs both tails. If each phase incurs a power $q$ of its charge, one sufficient grid constant is $C=10^8+2\cdot10^{10}Kq$. The exponent $q$ is applied to the individual costs **before** taking expectations. The direct operation theorem uses $q=1$. All these constants are sufficient for an asymptotic proof and are very large.

[RuntimeTail.time_tail](SmoothedSDP/RuntimeTail.lean#L55) also controls the probability that the first halting time exceeds the same polynomial. Below the cutoff on $m$ the event is empty. Otherwise, any slow draw must be in the union of the two events above, whose total probability is at most $W^{-cm}$ for $c=1/(2\cdot 10^{10})$. This includes the factor of two for the tape simulation.

## Binary machines

[BitMachine.lean](SmoothedSDP/BitMachine.lean) defines deterministic finite control with finitely many binary stacks. Each transition sees only the top bits and emptiness flags and may push, pop or leave each stack unchanged. [BitMachineCompose.lean](SmoothedSDP/BitMachineCompose.lean#L196) proves that copying an input of length $M$ and entering the sign phase takes $2M+2$ transitions. The estimate uses a looser allowance of $4M+5$. The exact phase starts only if the first phase returns no decision.

[Implementation](SmoothedSDP/MachineTheorem.lean#L37) requires fixed machines for [front](SmoothedSDP/OperationRun.lean#L75) and [back](SmoothedSDP/OperationRun.lean#L93) on ordinary symmetric rational inputs. Each must return its prescribed result within a fixed power of its own charge. This hypothesis contains no grid, probability or mean bound. [theorem1](SmoothedSDP/MachineTheorem.lean#L111) constructs the two final machines before quantifying over instances and proves correctness and an expectation bound for their least halting times.

Lean verifies [exact decisions](SmoothedSDP/VerifiedTheorem.lean#L18) directly. [Decision.machine](SmoothedSDP/ExactAssembly.lean#L17) fits these decisions into the charge estimates for the admissible dimensions. [Exact.assemble_pointwise](SmoothedSDP/ExactAssembly.lean#L42) combines them with the sign test. [Machines.md](Machines.md) describes the construction and the transfer to deterministic Turing machines.
