import SmoothedSDP.WeakRational
import SmoothedSDP.SlackCostField

/-!
# Size model for a rational equality description of a PSD slice

Use the dense encoding of all equality matrices, their right hand sides,
the objective matrix, the center and both radii. Two self-delimiting
natural numbers record the dimensions. The charge adds an explicit input
length to a generic polynomial weak-optimization bound of exponent h.
-/

namespace SmoothedSDP.Weak

variable {I J : Type} [Fintype I] [Fintype J]

def matrixBits (A : Matrix J J ℚ) : ℕ := ∑ i, ∑ j, ratBinarySize (A i j)

def Slice.bits (S : Slice I J) : ℕ :=
  (2 * (Fintype.card I).size + 1) + (2 * (Fintype.card J).size + 1) +
  (∑ i, (matrixBits (S.lhs i) + ratBinarySize (S.rhs i))) +
  matrixBits S.objective + matrixBits S.center + ratBinarySize S.inner + ratBinarySize S.outer

noncomputable def Slice.ratioBits (S : Slice I J) : ℕ :=
  ⌈Real.logb 2 ((S.outer : ℝ) / S.inner)⌉₊

noncomputable def Slice.charge (S : Slice I J) (h k : ℕ) : ℕ :=
  S.bits + (S.bits + Fintype.card I + Fintype.card J + S.ratioBits + k + 1) ^ h

def Lweak (h : ℕ) : ℕ := 48 * (h + 1) + 1

end SmoothedSDP.Weak
