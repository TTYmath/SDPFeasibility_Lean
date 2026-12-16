import SmoothedSDP.XContact
import SmoothedSDP.CoreOperator

/-!
# The scalar residual for a row of the reverse vector test
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Finset

variable {n m : ℕ}

/-- V includes the fixed input matrices. The row δ comes from a left
inverse of the chosen basis B. -/
def xRow (V : Fin m → Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (δ : Fin m → ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) (u : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :=
  (P * Y).trace + ∑ j, δ j * ((V j * Y).trace - u * b j)

end SmoothedSDP.Lattice
