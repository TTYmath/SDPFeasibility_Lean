import SmoothedSDP.PivotEvent

/-!
# Linear coefficients of the minor center

Before choosing any continuous parameters, add only the unselected
columns to the first draw. The resulting matrices are the coefficients
of the vector variables throughout the reverse tests.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Sign Finset

variable {n m e d ℓ : ℕ}

theorem coreMap_smul (r : ℕ) (L S : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    coreMap r L (t • S) = t • coreMap r L S := by
  funext p
  rw [coreMap, Matrix.mul_smul, Matrix.smul_mul]
  rfl

theorem coreMap_pencil (r : ℕ) (L : Matrix (Fin n) (Fin n) ℝ)
    (S : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : Fin m → ℝ) :
    coreMap r L (pencil S x) = ∑ j, x j • coreMap r L (S j) := by
  funext p
  simp only [pencil, coreMap, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.sum_apply, Finset.sum_apply, Matrix.smul_apply, Pi.smul_apply]

/-- After the selected columns have been set to zero, every observed
column contributes its fixed linear coefficient to the center. -/
theorem center_pencil (A₀ : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : BandShape n m)
    (B : Matrix (Fin (triangleDim n)) (Fin d) ℤ) (V : FirstDraw n m (2 ^ ℓ))
    (f : Positions k ↪ Fin d ⊕ Fin e) (P : Draw m d ℓ) :
    ∃ S : Fin m → Matrix (Fin n) (Fin n) ℝ, ∀ L x t,
      minorCenter A₀ A k B V f P L x t =
        (∑ j, x j • coreMap (k.k (levels m)) L (S j)) + t • coreMap (k.k (levels m)) L A₀ := by
  let C : Matrix (Fin m) (Fin d) ℝ :=
    Matrix.of fun i j => if j ∈ selectedCols f then 0 else ((P i j).val : ℝ)
  let U := fun i => A i + firstRows V i
  refine ⟨Grid.shiftRows U C (kernelMatrix B), fun L x t => ?_⟩
  have h (j : Fin d) : (∑ i, C i j * x i) = omitCols f (columnValues P x) j := by
    by_cases hj : j ∈ selectedCols f
    · simp [C, hj, omitCols_of_mem]
    · simp [C, hj, omitCols_of_notMem, columnValues]
  rw [← coreMap_pencil, ← coreMap_smul, ← coreMap_add, pencil_shift_kernel]
  simp only [h]
  rw [add_right_comm, add_comm (pencil U x), coreMap_add_kernel]
  rfl

end SmoothedSDP.Lattice
