# Determinants and the one-constraint primal problem

[determinant_machine](SmoothedSDP/DeterminantMachine.lean#L21) proves that there are a fixed binary stack machine $M$ and a fixed exponent $a$ such that, for **every** finite index set with an encoding and every rational square matrix $A$, the machine writes the exact reduced rational $\det A$ in at most $(L+2)^a$ transitions. Here $L$ is the length of the indexed matrix word. This includes the empty matrix and all singular matrices. The statement makes no promise for malformed inputs.

[psd_machine](SmoothedSDP/PSDProgram.lean#L46) tests positive semidefiniteness of symmetric rational matrices of positive order. [one_row_machine](SmoothedSDP/OneRowMachine.lean#L76) decides primal feasibility with $m=1$ in polynomial worst-case time. All three results are independent of the external SDP and polynomial decision algorithms. They are existence and time-bound theorems in the [binary machine model](Machines.md). No practical running-time exponent or extracted solver is supplied.

## Binary arithmetic

1. [NatBits](SmoothedSDP/NatBits.lean) removes superfluous leading zeros and computes the length header of the canonical binary expansion. [NatCarry](SmoothedSDP/NatCarry.lean) implements addition and truncated subtraction by processing digits from the least significant end. A final borrow determines underflow.
2. [NatFold](SmoothedSDP/NatFold.lean) processes digits from the most significant end for multiplication. [NatMachines](SmoothedSDP/NatMachines.lean) obtains quotient and remainder by long division. A step doubles the partial remainder and adds the next bit. For a positive divisor at most one subtraction is needed. The proof covers the total operations on naturals, including a zero divisor.
3. [RationalGCD](SmoothedSDP/RationalGCD.lean#L65) proves that two Euclidean steps at least halve the first entry of the state. Running for the input length suffices because the state stays fixed after termination. [RationalParts](SmoothedSDP/RationalParts.lean#L105) normalizes the sign, numerator and denominator. [RationalMachines](SmoothedSDP/RationalMachines.lean#L61) supplies arithmetic on rational words, sums and products.

These machines precede determinant evaluation. The separate [conditional reduction](SmoothedSDP/PublishedMachines.lean) uses a determinant subroutine for scalar arithmetic. [Audit.lean](Audit.lean) rejects a dependency of the determinant proof on that construction.

## Recurrence and exactness

Write $c_k$ for the coefficient of $t^k$ in $\det(I+tA)$ and $B_k$ for the corresponding coefficient matrix of $\operatorname{adj}(I+tA)$. Start at $c_0=1$, $B_0=I$. For $0\le k<n$ compute

$$
 c_{k+1}=\frac{\operatorname{tr}(A B_k)}{k+1},
 \qquad B_{k+1}=c_{k+1}I-A B_k.
$$

[FLRecurrence](SmoothedSDP/FLRecurrence.lean#L64) proves these identities by differentiating the determinant column by column and using the polynomial adjugate identity. The only division is by a positive integer. The [last coefficient](SmoothedSDP/FLRecurrence.lean#L84) is $\det A$.

## Bit lengths and time

Let $N=L+2$. The order, the length of each key and the binary size of each rational entry are at most $N$ by [DetEncoding](SmoothedSDP/DetEncoding.lean). Choose a common denominator $D$ of the input entries by multiplying their denominators. If the current state has common denominator $E$, the product $A B_k$ uses $DE$ and the next state uses $DE(k+1)$. This common denominator is a proof device. The machine computes with reduced rational words.

[FLSize](SmoothedSDP/FLSize.lean#L176) bounds the binary size of $c_k$ and each entry of $B_k$, uniformly for $0\le k\le n$, by

$$
 3+4\bigl(n(N n^2+N+4n+1)+1\bigr) \le N^{16}.
$$

The exponent $16$ controls the sizes of these individual rationals. [DetTime](SmoothedSDP/DetTime.lean#L28) bounds the complete encoded state, which stores $A$, the counter, $B_k$ and $c_k$. [DetProgram](SmoothedSDP/DetProgram.lean#L18) proves that a bounded number of repeated uses of the same polynomial-time step is polynomial when the state lengths and the iteration count have polynomial bounds. The program reads the order from the input keys and iterates exactly that many times.

The [uniformity argument](SmoothedSDP/DetTime.lean#L54) indexes proofs by legal pairs of input and output words to cover every finite index type. A representative is chosen for each pair in the proof. The machine receives only the matrix word. Both the machine and the exponent are chosen before the type, encoding and entries.

## Positive semidefiniteness and one equality

[FLPSD](SmoothedSDP/FLPSD.lean#L31) proves that $A\succeq0$ exactly when $c_1,\ldots,c_n$ are nonnegative for symmetric rational $A$. It uses the reversed characteristic polynomial of $-A$ and the [spectral criterion](SmoothedSDP/PSDCoefficients.lean). [UniformPSD](SmoothedSDP/UniformPSD.lean#L47) implements the preliminary tests in the two sign algorithms without an exact feasibility call.

For one primal equality $\operatorname{tr}(AX)=b$ with $X\succeq0$, [oneRow_iff](SmoothedSDP/OneRow.lean#L34) gives the following decisions.

| Target | Feasibility criterion |
| --- | --- |
| $b=0$ | Always feasible, by $X=0$ |
| $b<0$ | $A$ has a negative eigenvalue |
| $b>0$ | $-A$ has a negative eigenvalue |

A rank-one positive semidefinite matrix from the corresponding direction can be scaled to the required nonzero trace. In the opposite direction, the trace pairing of two positive semidefinite matrices is nonnegative.

[theorem1_primal_one](SmoothedSDP/OneRowMachine.lean#L92) proves the polynomial mean first halting time and correctness on every draw for all $n\ge1$ and all $\ell\ge0$. The machine for ordinary inputs suffices, since the realized binary length is at most four times the grid size parameter. This unconditional specialization covers only the primal problem with one equality.
