import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Defs

/-!
# Dense binary input for the manuscript

This specification uses only Mathlib. Each natural number starts with
one true bit per binary digit, followed by a false bit. The digits
then run from the least to the most significant position.
-/

namespace Fidelity

def natWord (a : ℕ) : List Bool :=
  let k := a.bits.length
  List.replicate k true ++ [false] ++ List.ofFn (fun i : Fin k => a.testBit i.val)

/-- Sign, absolute numerator and positive denominator in reduced form. -/
def ratWord (q : ℚ) : List Bool :=
  [decide (q.num < 0)] ++ natWord q.num.natAbs ++ natWord q.den

variable {n m : ℕ}

/-- Read every entry in row-major order, including both triangular parts. -/
def matrixWord (B : Matrix (Fin n) (Fin n) ℚ) : List Bool :=
  (List.ofFn fun i => (List.ofFn fun j => ratWord (B i j)).flatten).flatten

/-- Only the dimensions, the constant matrix, the right-hand side and
the supplied coefficient matrices enter the machine input. -/
def code (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ) : List Bool :=
  natWord n ++ natWord m ++ matrixWord A₀ ++
    (List.ofFn fun i => ratWord (b i)).flatten ++
    (List.ofFn fun i => matrixWord (A i)).flatten

end Fidelity
