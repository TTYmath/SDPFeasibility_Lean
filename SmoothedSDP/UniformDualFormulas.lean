import SmoothedSDP.UniformDualCode

/-!
# Scalar formulas used by the uniform construction

Sampling uses a rational matrix with the common denominator multiplied
into each entry. Its determinant is the prescribed integer sample.
-/

noncomputable section
namespace SmoothedSDP.QE
open Matrix Finset DualGrid

variable {n m : ℕ}

theorem dualDen_rat (A₀ : Matrix (Fin n) (Fin n) ℚ) (X : RatTuple n m) :
    (dualDen A₀ X : ℚ) =
      (∏ i, ∏ j, ((A₀ i j).den : ℚ)) * ∏ l, ∏ i, ∏ j, ((X l i j).den : ℚ) := by
  simp only [dualDen, Nat.cast_mul, Nat.cast_prod]

theorem weightDen_rat (n m : ℕ) :
    (weightDen n m : ℚ) =
      ∏ _ : Fin (m + 1), ∏ _ : Fin n, ∏ i : Fin n, ((i.val : ℚ) + 1) := by
  have hf : (∏ i : Fin n, ((i.val : ℚ) + 1)) = (n.factorial : ℚ) := by
    rw [← prod_range_add_one_eq_factorial, ← Fin.prod_univ_eq_prod_range]
    simp
  rw [hf]
  simp only [prod_const, card_univ, Fintype.card_fin, weightDen, Nat.cast_pow, pow_mul]

def sampleMatrix (A₀ : Matrix (Fin n) (Fin n) ℚ) (X : RatTuple n m) (y : Point n m) :
    Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => (dualDen A₀ X : ℚ) *
    ((if i = j then ((y 0).val : ℚ) else 0) +
      (A₀ i j + ∑ l, ((y l.succ).val : ℚ) * X l i j))

theorem sampleMatrix_eq (A₀ : Matrix (Fin n) (Fin n) ℚ) (X : RatTuple n m) (y : Point n m) :
    sampleMatrix A₀ X y = (matrixAt A₀ X y).map (Int.cast : ℤ → ℚ) := by
  unfold matrixAt
  rw [dualSampleInt_cast]
  ext i j
  simp only [sampleMatrix, Matrix.of_apply, dualSampleMatrix, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.sum_apply,
    perturbedRat, Nat.cast_zero, add_zero]

theorem sampleBuffer_rat (A₀ : Matrix (Fin n) (Fin n) ℚ) (X : RatTuple n m) (y : Point n m) :
    (sampleBuffer A₀ X y : ℚ) = (sampleMatrix A₀ X y).det := by
  rw [sampleMatrix_eq, sampleBuffer, Int.cast_det]

theorem gridMatrix_rat (y p : Point n m) :
    gridMatrix n m y p = ∏ i, ∏ _ : Fin (p i).val, ((y i).val : ℚ) := by
  simp only [gridMatrix, Matrix.of_apply, prod_const, card_univ, Fintype.card_fin]

end SmoothedSDP.QE
