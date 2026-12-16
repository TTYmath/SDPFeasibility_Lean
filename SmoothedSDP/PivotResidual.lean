import SmoothedSDP.PivotPrediction
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# Residuals of a pivot prediction

Repeat the pivot indices in front of the full index set, so that the
Schur complement of the first block is indexed by the original rows.
The repeated-index matrix is positive semidefinite and the pivot block
is positive definite, including the empty pivot block.
-/

noncomputable section
namespace SmoothedSDP.Lattice

open Matrix

variable {n r : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {u : Fin r → Fin n}

/-- The residual in shifted matrix coordinates, including previously
pivoted rows and columns. -/
def pivotResidual (H : Matrix (Fin n) (Fin n) ℝ) (u : Fin r → Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => H i j - pivotEntry H u i j

theorem pivotResidual_apply (H : Matrix (Fin n) (Fin n) ℝ) (u : Fin r → Fin n)
    (i j : Fin n) : pivotResidual H u i j = H i j - pivotEntry H u i j := rfl

theorem pivot_det_ne_zero (hH : H.PosDef) (hu : Function.Injective u) :
    (H.submatrix u u).det ≠ 0 :=
  (hH.submatrix hu).det_pos.ne'

theorem pivotResidual_eq_schur (H : Matrix (Fin n) (Fin n) ℝ) (u : Fin r → Fin n) :
    pivotResidual H u =
      H - (H.submatrix u id)ᴴ * (H.submatrix u u)⁻¹ * H.submatrix u id := by
  rw [Matrix.mul_assoc]
  ext i j
  simp only [pivotResidual_apply, pivotEntry, crossColumn, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, submatrix_apply, id_eq,
    Matrix.mulVec, dotProduct]

/-- The full residual is positive semidefinite. No disjointness
condition on the two blocks is required. -/
theorem pivotResidual_psd (hH : H.PosDef) (hu : Function.Injective u) :
    (pivotResidual H u).PosSemidef := by
  let B := H.submatrix u id
  let P := H.submatrix u u
  let f := Sum.elim u (id : Fin n → Fin n)
  have hblock : fromBlocks P B Bᴴ H = H.submatrix f f := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · exact hH.isHermitian.apply i (u j)
    · rfl
  letI : Invertible P :=
    invertibleOfIsUnitDet P (isUnit_iff_ne_zero.mpr (pivot_det_ne_zero hH hu))
  rw [pivotResidual_eq_schur]
  exact ((hH.submatrix hu).fromBlocks₁₁ B H).mp
    (hblock.symm ▸ hH.posSemidef.submatrix f)

/-- Predictions reproduce every previously pivoted row exactly. -/
theorem pivotResidual_zero (hH : H.PosDef) (hu : Function.Injective u) (l : Fin r) (k : Fin n) :
    pivotResidual H u (u l) k = 0 := by
  let P := H.submatrix u u
  have hc : crossColumn H u (u l) = P.row l := by
    ext i
    exact (isHermitian_iff_isSymm.mp hH.isHermitian).apply (u l) (u i)
  rw [pivotResidual_apply, pivotEntry, hc]
  change H (u l) k - P.mulVec (P⁻¹.mulVec (crossColumn H u k)) l = 0
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    (pivot_det_ne_zero hH hu)), Matrix.one_mulVec]
  exact sub_self _

theorem pivotResidual_zero_col (hH : H.PosDef) (hu : Function.Injective u)
    (k : Fin n) (l : Fin r) : pivotResidual H u k (u l) = 0 :=
  ((isHermitian_iff_isSymm.mp (pivotResidual_psd hH hu).isHermitian).apply (u l) k).trans
    (pivotResidual_zero hH hu l k)

/-- Two upper bounds on the residual diagonals also bound the
off-diagonal prediction error. -/
theorem pivotResidual_bound (hH : H.PosDef) (hu : Function.Injective u)
    {i j : Fin n} {ρ : ℝ} (hi : pivotResidual H u i i ≤ ρ)
    (hj : pivotResidual H u j j ≤ ρ) : |pivotResidual H u i j| ≤ ρ := by
  have h := pivotResidual_psd hH hu
  have h₁ := h.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
  have h₂ := h.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
  have hsym := isHermitian_iff_isSymm.mp h.isHermitian
  simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct,
    single_dotProduct, mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply,
    one_mul, hsym.apply i j] at h₁ h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- With both residual diagonals below the cutoff, the true integer
label passes the prediction test in coefficient coordinates. -/
theorem prediction_retains_of_diag {p e : ℕ} {idx : Fin n → Fin n → Fin p}
    {z : Fin p → Fin e → ℤ} {θ : Fin e → ℝ} {t ρ : ℝ}
    (hH : (labelMatrix idx z θ t).PosDef) (hu : Function.Injective u)
    {i j : Fin n} (hi : pivotResidual (labelMatrix idx z θ t) u i i ≤ ρ)
    (hj : pivotResidual (labelMatrix idx z θ t) u j j ≤ ρ) :
    |realVec (z (idx i j)) ⬝ᵥ θ - predicted (labelMatrix idx z θ t) u i j t| ≤ 2 * ρ :=
  prediction_retains idx z θ t u i j (pivotResidual_bound hH hu hi hj)

end SmoothedSDP.Lattice
