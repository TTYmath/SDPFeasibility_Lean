import SmoothedSDP.HighHit
import SmoothedSDP.Translation
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Evaluating an integer translation

The bilinear evaluation uses Euclidean coordinates and agrees exactly
with multiplication of the original integer array after casting to ℝ.
-/

noncomputable section
namespace SmoothedSDP.Translation

open Matrix Finset
open scoped RealInnerProductSpace

variable {p d : ℕ}

/-- Integer coordinates as a real Euclidean vector. -/
def eu (z : Fin p → ℤ) : E p := WithLp.toLp 2 (Lattice.realVec z)

@[simp] theorem eu_apply (z : Fin p → ℤ) (i : Fin p) : eu z i = (z i : ℝ) := rfl

def matrixEval (D : Matrix (Fin p) (Fin d) ℤ) : E p →ₗ[ℝ] E d →ₗ[ℝ] ℝ :=
  (Matrix.toLinearMap₂' ℝ (D.map (Int.cast : ℤ → ℝ))).compl₁₂
    (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toLinearMap
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap

theorem matrixEval_apply (D : Matrix (Fin p) (Fin d) ℤ) (x : E p) (y : E d) :
    matrixEval D x y =
      (fun i => x i) ⬝ᵥ (D.map (Int.cast : ℤ → ℝ)) *ᵥ (fun j => y j) :=
  Matrix.toLinearMap₂'_apply' (D.map (Int.cast : ℤ → ℝ)) (fun i => x i) (fun j => y j)

theorem matrixEval_cols (D : Matrix (Fin p) (Fin d) ℤ) (x : E p) (y : E d) :
    matrixEval D x y = ∑ j, ⟪x, eu (D.col j)⟫ * y j := by
  rw [matrixEval_apply, dotProduct_mulVec]
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, PiLp.inner_apply, Real.inner_apply,
    eu_apply, Matrix.col_apply]

theorem matrixEval_rows (D : Matrix (Fin p) (Fin d) ℤ) (x : E p) (y : E d) :
    matrixEval D x y = ∑ i, x i * ⟪y, eu (D.row i)⟫ := by
  rw [matrixEval_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, PiLp.inner_apply, Real.inner_apply,
    eu_apply, Matrix.row_apply]
  exact sum_congr rfl fun i _ => congrArg (x i * ·) (sum_congr rfl fun j _ => mul_comm _ _)

theorem matrixEval_add (D D' : Matrix (Fin p) (Fin d) ℤ) :
    matrixEval (D + D') = matrixEval D + matrixEval D' := by
  have hm : (D + D').map (Int.cast : ℤ → ℝ) =
      D.map (Int.cast : ℤ → ℝ) + D'.map (Int.cast : ℤ → ℝ) := by
    ext; simp
  ext x y
  simp only [LinearMap.add_apply, matrixEval_apply, hm, add_mulVec, dotProduct_add]

theorem matrixEval_sub (D D' : Matrix (Fin p) (Fin d) ℤ) :
    matrixEval (D - D') = matrixEval D - matrixEval D' := by
  have hm : (D - D').map (Int.cast : ℤ → ℝ) =
      D.map (Int.cast : ℤ → ℝ) - D'.map (Int.cast : ℤ → ℝ) := by
    ext; simp
  ext x y
  simp only [LinearMap.sub_apply, matrixEval_apply, hm, sub_mulVec, dotProduct_sub]

theorem matrixEval_neg (D : Matrix (Fin p) (Fin d) ℤ) :
    matrixEval (-D) = -matrixEval D := by
  have hm : (-D).map (Int.cast : ℤ → ℝ) = -D.map (Int.cast : ℤ → ℝ) := by
    ext; simp
  ext x y
  simp only [LinearMap.neg_apply, matrixEval_apply, hm, neg_mulVec, dotProduct_neg]

theorem matrixEval_transpose (D : Matrix (Fin p) (Fin d) ℤ) (x : E p) (y : E d) :
    matrixEval Dᵀ y x = matrixEval D x y := by
  rw [matrixEval_rows, matrixEval_cols]
  exact sum_congr rfl fun i _ => mul_comm _ _

end SmoothedSDP.Translation
