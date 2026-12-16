import SmoothedSDP.HighRoundEval

/-!
# From the operator estimate to integer entry bounds
-/

noncomputable section
namespace SmoothedSDP.Translation

open Matrix

variable {p d : ℕ} {D : Matrix (Fin p) (Fin d) ℤ} {R : ℝ}

theorem matrixEval_single (D : Matrix (Fin p) (Fin d) ℤ) (i : Fin p) (j : Fin d) :
    matrixEval D (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = (D i j : ℝ) := by
  rw [matrixEval_apply]
  change (Pi.single i 1 : Fin p → ℝ) ⬝ᵥ
    (D.map (Int.cast : ℤ → ℝ)) *ᵥ (Pi.single j 1 : Fin d → ℝ) = _
  rw [mulVec_single_one, single_dotProduct, one_mul]
  rfl

theorem matrixEval_entry_bound (h : ∀ x y, |matrixEval D x y| ≤ R * ‖x‖ * ‖y‖)
    (i : Fin p) (j : Fin d) : |(D i j : ℝ)| ≤ R := by
  have hh := h (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [matrixEval_single] at hh
  simpa only [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one] using hh

theorem matrixEval_entry_natAbs (h : ∀ x y, |matrixEval D x y| ≤ R * ‖x‖ * ‖y‖)
    (i : Fin p) (j : Fin d) : (D i j).natAbs ≤ ⌊R⌋₊ := by
  apply Nat.le_floor
  simpa using matrixEval_entry_bound h i j

end SmoothedSDP.Translation
