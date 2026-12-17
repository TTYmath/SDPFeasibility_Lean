# From binary stacks to multitape Turing machines

[theorem1_paper_with_tail](SmoothedSDP/PaperTheorem.lean#L16) and [lemma3_verified](SmoothedSDP/VerifiedTheorem.lean#L52) are proved without external solver hypotheses for the admissible dimensions. Theorem 1 displays the decision predicates, the mean and the strict running time tail explicitly. The proof uses [weak optimization](WeakOptimization.md) both for [partial decision](SmoothedSDP/PartialDecision.lean#L58) and for [exact decision](ExactDecision.md).

## Statement

There exist $C>0$, an integer $p$, and two deterministic multitape Turing machines $D_{\mathrm{P}},D_{\mathrm{D}}$. For every symmetric rational input with $n\ge2$, $`1\le m<n(n+1)/2`$ and $\ell\ge C\log_2 n$, and for either problem, the chosen machine

* halts with the correct exact feasibility answer on **every** draw, including zeros of the sign statistic, and
* has uniform mean first halting time at most $(2N)^p$ over all choices of the $mn(n+1)\ell/2$ independent random bits.

The centering matrices and $\ell$ occur only in the theorem about the distribution. The input tape carries the [binary encoding](SmoothedSDP/DenseCode.lean) of the realized instance. The choice of machine and exponents precedes all quantification over dimensions, fixed data and random bits. The case $m\ge n(n+1)/2$ is outside the theorem.

[lemma3_ordinary_verified](SmoothedSDP/VerifiedTheorem.lean#L34) also gives a standalone approximation transducer and an exact decision machine, uniformly over ordinary symmetric inputs with $n\ge2$ and $`1\le m<n(n+1)/2`$. The approximation transducer accepts a separate unary precision request and writes a signed rational answer. The grid version supplies the accuracy $\epsilon/2$ with polynomial running time in $N$.

## Conditional reductions

The [conditional reduction](SmoothedSDP/TuringTheorem.lean#L217) models the two exact solvers used in Appendix A.1. Its hypotheses specify deterministic binary machines with the encodings of this project and allow fixed polynomial overhead for simulation, recoding and writing the answers. The proof of [theorem1_paper_with_tail](SmoothedSDP/PaperTheorem.lean#L16) uses the [direct exact decision procedure](ExactDecision.md), so neither solver is a hypothesis of that theorem.

| Input to the conditional reduction | Meaning and source |
| --- | --- |
| [PKMachine](SmoothedSDP/SolverContracts.lean#L16) | For $2r$ rational linear inequalities on the PSD cone of order $n$, a machine decides feasibility in time polynomial in the input length plus $n^{\min(2r,n^2)}$. [Porkolab and Khachiyan](https://archive.dimacs.rutgers.edu/TechnicalReports/abstracts/1996/96-18.html) give the bounds on arithmetic count and intermediate bit lengths. |
| [QEMachine](SmoothedSDP/SolverContracts.lean#L23) | For $n$ integer polynomial inequalities of degree at most $n$ in $m$ real variables, a machine decides feasibility in time polynomial in the dense input length plus $n^m$. This uses [Basu, Theorem 2.27](https://arxiv.org/pdf/1409.1534#page=16) for a single existential block with no free variables. The input supplies the coefficients, including zero padding. |

In the exact interfaces each solver returns a single Boolean. [pkTime](SmoothedSDP/SolverContracts.lean#L118) and [qeTime](SmoothedSDP/SolverContracts.lean#L129) show that this answer agrees with any mathematically correct decision on the given instance. The charge calculations can therefore use the specified decisions even when the other exact solver is absent.

## Weak optimization proved in Lean

[weak_machine](SmoothedSDP/WeakMachine.lean#L19) proves [WeakSDPMachine](SmoothedSDP/SolverContracts.lean#L37), the third hypothesis of the [general reduction](SmoothedSDP/SolverTheorem.lean#L54). The [proof guide](WeakOptimization.md) describes the rational algorithm in detail. The geometric premises appear explicitly in [Slice.Valid](SmoothedSDP/WeakGeometry.lean#L18).

[Solver.Correct](SmoothedSDP/SolverContracts.lean#L29) requires the machine to return **some** rational feasible matrix meeting the requested tolerance. [Solver.solution](SmoothedSDP/SolverContracts.lean#L46) chooses the actual output of this machine in the proof. It may depend on the encoding of the rows and columns. The auxiliary [response model](SmoothedSDP/UpperCharges.lean#L133) records that dependence.

[weakWordSize](SmoothedSDP/WeakWordSize.lean#L90) bounds the length of each query in terms of the numerical data, dimensions and precision, provided the binary index names have the stated length bounds. [WeakKeys](SmoothedSDP/WeakKeys.lean) proves these bounds for both face descriptions and their trace equations. Each transition adds at most one bit to the output stack. [Solver.output](SmoothedSDP/SolverContracts.lean#L57) thus derives the weak output-size bound. [Solver.routine](SmoothedSDP/SolverContracts.lean#L81) discards the two extra dimension headers and uses the same weak solver for both input formats. Combined with the assumptions on the two exact machines, these steps [construct](SmoothedSDP/SolverContracts.lean#L146) the `PublishedSolvers` hypothesis. The final construction uses [Solver.faces](SmoothedSDP/SolverContracts.lean#L97) with the proved weak machine.

In the machine input, arrays have explicit index keys and self-delimiting rows. The determinant interface allows arbitrary finite index names and a common row and column order. A simultaneous permutation of rows and columns leaves the determinant unchanged. The weak solver receives rational radii and a unary $k$, so the input length controls both the logarithmic radius ratio and the requested precision. The additional leading slice in the dense polynomial buffer is ignored by [readout](SmoothedSDP/QEDual.lean). The solver only needs the $n$ lower coefficients in the auxiliary variable.

## What is constructed in Lean

### 1. Uniform programs

[BitMachine](SmoothedSDP/BitMachine.lean) uses finite control and finitely many binary stacks. A transition sees only the stack tops and emptiness flags. Per stack it can push one bit, pop, or do nothing. A run counts the terminal transition. [Tape](SmoothedSDP/Tape.lean) extends this semantics to functions on words by reading the designated stack at termination.

[Fast](SmoothedSDP/UniformPoly.lean#L21) means that **one** transducer works throughout a family of examples within a fixed power of a size bound. That bound is used in the proof only. The family label, size bound and time exponent are never read as instructions or advice.

[Sequence and pairing](SmoothedSDP/TapeCompose.lean), [mapping over a variable list](SmoothedSDP/TapeMap.lean) and [bounded iteration](SmoothedSDP/UniformDualLoop.lean) are proved by concrete machines. Reusing a machine includes clearing its temporary stacks. [Tabulation](SmoothedSDP/UniformTab.lean) generates a table with one program for the body at all indices. This establishes uniform generation in cases where a count of entries alone would be insufficient.

### 2. Reading data and doing arithmetic

[ReadNatural](SmoothedSDP/ReadNatural.lean), [ReadUnary](SmoothedSDP/ReadUnary.lean) and [ReadEntry](SmoothedSDP/ReadEntry.lean) implement size decoding, unary index arithmetic and rational selection. [UniformParse](SmoothedSDP/UniformParse.lean) computes all row-major positions and reconstructs the indexed matrices and right-hand side from the original representation.

[WordLibrary](SmoothedSDP/WordLibrary.lean) implements structural operations and lookup. [Determinant.md](Determinant.md) explains the independent construction of binary natural and rational arithmetic, determinants and the positive semidefiniteness test. The joint proof then reuses the reduction of arithmetic to determinants of order two in [WordScalar](SmoothedSDP/WordScalar.lean). The determinant proof itself uses [RationalMachines](SmoothedSDP/RationalMachines.lean). The audit checks this direction of dependence.

### 3. The sign phase

[UniformLength](SmoothedSDP/UniformLength.lean) counts $M$ and [UniformFront](SmoothedSDP/UniformFront.lean) chooses $k=(2M)^{1596}$ without advice about $N$. [UniformScale](SmoothedSDP/UniformScale.lean) computes the common box scale and [UniformPSD](SmoothedSDP/UniformPSD.lean) performs the preliminary checks. In the primal case the machine tests $b=0$. In the dual case it tests $A_0\succeq0$ by determinant coefficients. Neither operation needs an exact feasibility algorithm. The weak calls use [primal](SmoothedSDP/UniformSlicePrimal.lean) and [dual](SmoothedSDP/UniformSliceDual.lean) rational slices constructed by [trace equations](SmoothedSDP/UniformSliceAssembly.lean). [UniformWeak](SmoothedSDP/UniformWeak.lean) supplies the checked geometry and reads the distinguished objective slack from each returned matrix.

The maximum can be computed by marking all maximizers. For a list of face estimates $v_i$, set $w_i=\prod_j \mathbf{1}_{v_i\ge v_j}$. [average_max](SmoothedSDP/UniformMaximum.lean#L23) proves that $\sum_i w_i v_i/\sum_i w_i=\max_i v_i$. This handles ties and gives a direct implementation with the verified table operations. The final comparison is strict. An estimate exactly at the threshold triggers the exact branch.

[partial_decision](SmoothedSDP/PartialDecision.lean#L58) stops here and exposes the inconclusive output as a third answer. Each run takes at most $M^d$ transitions for a common $d>0$. Correctness of definitive answers holds for all symmetric inputs with $n\ge2$ and $m\ge1$. For $`10^{10}\le m<n(n+1)/2`$ and $\ell\ge10^8\log_2 n$, the [probability of an inconclusive answer](Lemma3.md) is at most $W^{-m}+W^{-m/10^{10}}$, where $W=2^\ell$.

### 4. Exact decisions

[Exact.decision](SmoothedSDP/ExactDecisionProof.lean#L37) constructs a machine on ordinary inputs with $2\le n$ and $`1\le m<n(n+1)/2`$. The [precision program](SmoothedSDP/ExactProgram.lean#L58) computes powers of $S=n^m M$ in unary. [ExactProgramMatrix](SmoothedSDP/ExactProgramMatrix.lean) constructs the bordered pencil for the chosen side and [box_estimate](SmoothedSDP/ExactProgramValue.lean#L20) fixes the homogenizing coordinate at one. [Exact.program](SmoothedSDP/ExactProgram.lean#L77) uses a weak estimate with two extra precision bits and a strict comparison. Its accuracy follows from a [bounded integral polynomial relation](SmoothedSDP/ExactDecisionProof.lean#L19) and the [sign criterion](SmoothedSDP/ExactCriterion.lean). See [ExactDecision.md](ExactDecision.md).

### 5. From per-input costs to the expectation

[Exact.assemble_pointwise](SmoothedSDP/ExactAssembly.lean#L42) composes the sign test with these two exact decision machines. The auxiliary `Responses` record supplies mathematical comparison values in the cost proof. Its exact answer fields are classical truth values used to specify correctness. The time bound comes from the binary program above. [Decision.machine](SmoothedSDP/ExactAssembly.lean#L17) proves that its answer equals the comparison value and that its time fits a fixed power of the corresponding charge. This follows from $M\le T_{\mathrm{back}}$ and $n^m\le T_{\mathrm{back}}$. On the primal side, $`m<n(n+1)/2`$ ensures $m\le\min(2m,n^2)$.

The [probability argument](Lemma3.md) applies the overhead exponent to the individual charges before averaging. It uses [Proposition 2](SmoothedSDP/Proposition2.lean#L54) and a short-encoding count. The exact program can run on every input, but it is invoked only when the first test is inconclusive. [theorem1_binary](SmoothedSDP/VerifiedTheorem.lean#L77) bounds the mean of the least halting time.

### 6. Simulation on tapes

[Multitape.Machine](SmoothedSDP/Multitape.lean#L52) has finite control, a fixed finite set of two-way tapes and the alphabet $`\{0,1,\text{blank}\}`$. Each [step](SmoothedSDP/Multitape.lean#L37) reads one symbol on each tape, writes one symbol per tape and moves each head left, right or nowhere. Initially the first input bit is at the designated head. All other cells outside the input are blank.

[compile](SmoothedSDP/Multitape.lean#L146) assigns one tape per stack. At stack-step boundaries, the top bit is under the head and the remaining bits extend to its right. A pop erases the current bit and moves right unless the stack is empty. A push first moves left, then writes the pending bit. Each tape's pending bit is stored in the finite control. The proof covers simultaneous actions across all tapes.

* [simulate](SmoothedSDP/Multitape.lean#L255) preserves the decision within $2t$ transitions whenever the stack computation halts within $t$.
* [simulate_word](SmoothedSDP/Multitape.lean#L260) preserves the entire output word. [Writes](SmoothedSDP/Multitape.lean#L107) requires this word to begin at the final head position on the designated tape, with every other cell of that tape blank. This gives [weak optimization](SmoothedSDP/TuringTheorem.lean#L72) and [both parts of Lemma 3](SmoothedSDP/VerifiedTheorem.lean#L52) in the tape model.
* [transfer](SmoothedSDP/TuringTheorem.lean#L35) compares **least** halting times pointwise on the grid. If the original average is at most $(2N)^p$, then the simulated average is at most $2(2N)^p\le(2N)^{p+1}$. The grid threshold is unchanged.
* [RuntimeTail.time_tail](SmoothedSDP/RuntimeTail.lean#L55) applies the same factor of two to the cost on each draw. The [full theorem](SmoothedSDP/PaperTheorem.lean#L16) uses $(2N)^{p+1}$ as the cutoff for the simulated machine as well as the bound on its average.

The [primal](SmoothedSDP/VerifiedTheorem.lean#L127) and [dual](SmoothedSDP/VerifiedTheorem.lean#L132) theorems follow from the same common bound. The [one-constraint primal result](SmoothedSDP/TuringTheorem.lean#L192) additionally holds for $\ell=0$.

## Reproduction

Follow the [verification instructions](README.md) to run [Audit.lean](Audit.lean) and replay the proofs. The audit checks the axioms and dependencies of the main theorems. It compares the [mean bound](SmoothedSDP/VerifiedTheorem.lean#L97) with the conclusion of the conditional reduction after removing the two solver hypotheses. It checks that the proof uses the direct decision procedure, weak optimizer, Turing simulation and running time tail estimate. Practical program extraction is outside this formalization.
