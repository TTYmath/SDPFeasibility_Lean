import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Gram determinant of projected rows

Project the added rows of a matrix onto the orthogonal complement of
the old row space. The Schur complement of the old Gram matrix is the
Gram matrix of the projected rows.
-/

namespace SmoothedSDP.Lattice

open Matrix

variable {e h p : ℕ}

/-- A symmetric idempotent matrix does not increase squared length. -/
private theorem projection_contract (P : Matrix (Fin p) (Fin p) ℝ)
    (hsym : P.transpose = P) (hidem : P * P = P) (x : Fin p → ℝ) :
    (∑ i, (P.mulVec x i) ^ 2) ≤ ∑ i, (x i) ^ 2 := by
  let y := P.mulVec x
  have hfix : P.mulVec y = y := by
    unfold y
    rw [Matrix.mulVec_mulVec, hidem]
  have hxy : x ⬝ᵥ y = y ⬝ᵥ y := by
    calc
      _ = x ⬝ᵥ P.transpose.mulVec y := by rw [hsym, hfix]
      _ = y ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hnn : 0 ≤ (x - y) ⬝ᵥ (x - y) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y x, hxy,
    sub_self, sub_zero] at hnn
  simpa only [dotProduct, sq, y] using sub_nonneg.mp hnn

/-- Projecting the rows of `T` onto the kernel of `Q` factors the Gram
determinant of the stacked matrix. Each resulting vector of values can
be realized on the kernel without increasing squared length. -/
theorem schur_projection (Q : Matrix (Fin e) (Fin p) ℝ)
    (T : Matrix (Fin h) (Fin p) ℝ) (hQ : 0 < (Q * Q.transpose).det) :
    ∃ A : Matrix (Fin h) (Fin p) ℝ, let C := Matrix.fromRows Q T
      (C * C.transpose).det = (Q * Q.transpose).det * (A * A.transpose).det ∧
      ∀ x : Fin p → ℝ, ∃ y : Fin p → ℝ, Q.mulVec y = 0 ∧ T.mulVec y = A.mulVec x ∧
        (∑ i, (y i) ^ 2) ≤ (∑ i, (x i) ^ 2) := by
  have hu : IsUnit (Q * Q.transpose).det := isUnit_iff_ne_zero.mpr hQ.ne'
  letI := Matrix.invertibleOfIsUnitDet _ hu
  let P : Matrix (Fin p) (Fin p) ℝ := 1 - Q.transpose * (Q * Q.transpose)⁻¹ * Q
  have hker : Q * P = 0 := by
    unfold P
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, sub_self]
  have hsym : P.transpose = P := by
    simp only [P, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hidem : P * P = P := by
    change (1 - Q.transpose * (Q * Q.transpose)⁻¹ * Q) * P = P
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hker, Matrix.mul_zero, sub_zero]
  refine ⟨T * P, ?_, ?_⟩
  · have hgram : T * P * (T * P).transpose =
        T * T.transpose - T * Q.transpose * (Q * Q.transpose)⁻¹ * (Q * T.transpose) := by
      rw [Matrix.transpose_mul, hsym, ← Matrix.mul_assoc, Matrix.mul_assoc T P P, hidem]
      simp only [P, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc]
    rw [Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols, Matrix.det_fromBlocks₁₁,
      Matrix.invOf_eq_nonsing_inv, hgram]
  · intro x
    refine ⟨P.mulVec x, ?_, Matrix.mulVec_mulVec _ _ _, projection_contract P hsym hidem x⟩
    rw [Matrix.mulVec_mulVec, hker, Matrix.zero_mulVec]

end SmoothedSDP.Lattice
