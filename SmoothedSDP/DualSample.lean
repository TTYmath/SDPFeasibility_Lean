import SmoothedSDP.DualExact
import SmoothedSDP.PerturbedSize

/-! Rational samples on the tensor grid for the dual determinant. -/

noncomputable section

namespace SmoothedSDP
open Matrix Finset

variable {n m : ℕ}

/-- The first grid coordinate is the scalar shift, the remaining ones are
the coefficients of the pencil. -/
def dualSampleMatrix (A₀ : Matrix (Fin n) (Fin n) ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ)
    (y : Fin m → Fin (n + 1)) (z : Fin (n + 1)) :=
  Matrix.scalar _ (z.val : ℚ) + (A₀ + ∑ i, ((y i).val : ℚ) • A i)

/-- Rational evaluation at a grid point. -/
def dualSample (A₀ : Matrix (Fin n) (Fin n) ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ)
    (y : Fin m → Fin (n + 1)) (z : Fin (n + 1)) :=
  (dualSampleMatrix A₀ A y z).det

theorem dualSampleMatrix_cast (A₀ : Matrix (Fin n) (Fin n) ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ)
    (y : Fin m → Fin (n + 1)) (z : Fin (n + 1)) :
    (dualSampleMatrix A₀ A y z).map (Rat.cast : ℚ → ℝ) =
      Matrix.scalar _ (z.val : ℝ) + (A₀.map (Rat.cast : ℚ → ℝ) +
        Sign.pencil (fun i => (A i).map (Rat.cast : ℚ → ℝ)) (fun j => ((y j).val : ℝ))) := by
  ext i j
  simp only [dualSampleMatrix, Matrix.scalar_apply, Matrix.diagonal_apply, Sign.pencil,
    Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast]
  split <;> simp

theorem dualSample_cast (A₀ : Matrix (Fin n) (Fin n) ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ)
    (y : Fin m → Fin (n + 1)) (z : Fin (n + 1)) :
    (dualSample A₀ A y z : ℝ) = (Matrix.scalar _ (z.val : ℝ) +
      (A₀.map (Rat.cast : ℚ → ℝ) +
        Sign.pencil (fun i => (A i).map (Rat.cast : ℚ → ℝ)) (fun j => ((y j).val : ℝ)))).det := by
  rw [dualSample, Rat.cast_det, dualSampleMatrix_cast]

end SmoothedSDP
