import SmoothedSDP.WeakGeometry
import SmoothedSDP.SlackCostBase
import SmoothedSDP.WeakKeys

/-!
# Specification of weak SDP optimization

The external algorithm is an explicit hypothesis. Its output is a
rational feasible matrix, and its accuracy is measured by the linear
objective against every real feasible competitor. The time hypothesis
includes rational objective evaluation. The face estimates subtract
this objective from twice the rational box scale.
-/

namespace SmoothedSDP.Weak
open Uniform

/-- Interface to a weak SDP algorithm and its uniform cost bound.
The solution may depend on the order of the encoded rows and columns.
The output charge applies to the bounded index lengths used on the faces.
The exponent can absorb the polynomial arithmetic for reading the
objective and returning the translated rational value. -/
structure Oracle (h : ℕ) where
  solve : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J] [Code I] [Code J], Slice I J → ℕ → Matrix J J ℚ
  cost : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J], Slice I J → ℕ → ℕ
  correct : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J] [Code I] [Code J]
    (S : Slice I J) (k : ℕ), S.Valid → S.Solves k (solve S k)
  output : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J] [Code I] [Code J] [ShortKeys I] [ShortKeys J]
    (S : Slice I J) (k : ℕ), S.Valid →
      ∀ i j, ratBinarySize (solve S k i j) ≤ cost S k
  bound : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J] (S : Slice I J) (k : ℕ), S.Valid →
      cost S k ≤ (S.bits + Fintype.card I + Fintype.card J + S.ratioBits + k + 1) ^ h

namespace Oracle
variable {h n m : ℕ} (O : Oracle h)
  (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (X : Fin m → Matrix (Fin n) (Fin n) ℚ)

def primalEst (f : PrimalFace m) (k : ℕ) : ℚ :=
  (primalSlice A₀ b X f).estimate (faceD A₀ b X) (O.solve (primalSlice A₀ b X f) k)

def dualEst (f : DualFace m) (k : ℕ) : ℚ :=
  (dualSlice A₀ b X f).estimate (faceD A₀ b X) (O.solve (dualSlice A₀ b X f) k)

def primalCost (f : PrimalFace m) (k : ℕ) : ℕ :=
  (primalSlice A₀ b X f).bits + O.cost (primalSlice A₀ b X f) k

def dualCost (f : DualFace m) (k : ℕ) : ℕ :=
  (dualSlice A₀ b X f).bits + O.cost (dualSlice A₀ b X f) k

end Oracle
end SmoothedSDP.Weak
