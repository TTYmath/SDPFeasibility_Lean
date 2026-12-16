import SmoothedSDP.XPivotSchur
import SmoothedSDP.PivotLift

/-!
# Trailing coordinates of the second vector test

Use the basis dual to the triangular pivot factor. A large pivot makes
the corresponding row of the coefficient matrix small. By symmetry, both
indices of every significant coefficient then lie in the retained suffix.
-/

noncomputable section
namespace SmoothedSDP.Lattice.XPivot

open Matrix Finset Real Contact

variable {n N A s r : ℕ} {H Y : Matrix (Fin n) (Fin n) ℝ} {τ : Equiv.Perm (Fin n)}
  (P : XPivot H τ)

/-- Symmetric coefficients in the basis of harmonic columns. -/
def G (Y : Matrix (Fin n) (Fin n) ℝ) := P.Lᵀ * Y * P.L

theorem G_symm (hY : Y.IsSymm) : (P.G Y).IsSymm := by
  unfold G Matrix.IsSymm
  rw [transpose_mul, transpose_mul, transpose_transpose, hY.eq, Matrix.mul_assoc]

theorem G_bound (Y : Matrix (Fin n) (Fin n) ℝ) (hY : ∀ a b, |Y a b| ≤ 1) (i j : Fin n) :
    |P.G Y i j| ≤ (n : ℝ) ^ 2 := by
  have hleft := mul_entry_le (C := (n : ℝ)) le_rfl zero_le_one zero_le_one
    (U := P.Lᵀ) (fun i j => P.lbound j i) hY
  exact (mul_entry_le (C := (n : ℝ)) le_rfl (by positivity) zero_le_one hleft
    P.lbound i j).trans_eq (by ring)

/-- Multiplication by the diagonal pivots isolates the rows of G. -/
theorem G_scaled (Y : Matrix (Fin n) (Fin n) ℝ) :
    diagonal (pivotValue H τ) * P.G Y = P.Uᵀ * (H * Y) * P.L := by
  conv_rhs => lhs; rhs; lhs; rw [P.factor]
  simp only [G, ← Matrix.mul_assoc, P.ul, Matrix.one_mul]

theorem G_small (hnN : n ≤ N)
    (hf : sqrt (∑ i, ∑ j, (H * Y) i j ^ 2) ≤ (precisionBase N ^ (A - 3))⁻¹)
    (hs : 4 ≤ A - s) (i j : Fin n) (hδ : (precisionBase N ^ s)⁻¹ ≤ pivotValue H τ i) :
    |P.G Y i j| ≤ (precisionBase N ^ (A - s - 4))⁻¹ := by
  have ht : sqrt (∑ i, ∑ j, (Yᵀ * H) i j ^ 2) ≤ (precisionBase N ^ (A - 3))⁻¹ := by
    have he : Yᵀ * H = (H * Y)ᵀ := by
      rw [transpose_mul, (isHermitian_iff_isSymm.mp P.pd.isHermitian).eq]
    rw [he, sum_comm]
    exact hf
  have he : (P.G Y)ᵀ = P.Lᵀ * Yᵀ * P.L := by
    rw [G, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  change |(P.G Y)ᵀ j i| ≤ _
  rw [he]
  exact pivot_lift hnN P.factor P.ul P.lbound (fun i j => P.ubound j i) ht hs j i hδ

theorem reconstruct (Y : Matrix (Fin n) (Fin n) ℝ) : P.U * P.G Y * P.Uᵀ = Y := by
  rw [G, ← Matrix.mul_assoc, ← Matrix.mul_assoc, P.dual, Matrix.one_mul, Matrix.mul_assoc,
    P.lu, Matrix.mul_one]

/-- Delete the first r rows and columns of the coefficient matrix. -/
def tailG (Y : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if r ≤ i.val ∧ r ≤ j.val then P.G Y i j else 0

/-- Approximation depending only on the remaining symmetric coefficients. -/
def tailY (Y : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) := P.U * P.tailG Y r * P.Uᵀ

theorem tailY_full (Y : Matrix (Fin n) (Fin n) ℝ) : P.tailY Y 0 = Y := by
  have h : P.tailG Y 0 = P.G Y := by ext; simp [tailG]
  rw [tailY, h, P.reconstruct]

theorem tailY_empty (Y : Matrix (Fin n) (Fin n) ℝ) : P.tailY Y n = 0 := by
  have h : P.tailG Y n = 0 := by
    ext i j
    simp [tailG, not_le.mpr i.isLt]
  rw [tailY, h, Matrix.mul_zero, Matrix.zero_mul]

theorem tailY_apply (Y : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (a b : Fin n) :
    P.tailY Y r a b =
      ∑ i ∈ univ.filter (fun i : Fin n => r ≤ i.val),
        ∑ j ∈ univ.filter (fun j : Fin n => r ≤ j.val),
          P.U a i * P.G Y i j * P.U b j := by
  rw [tailY, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul, transpose_apply]
  rw [sum_comm]
  simp only [tailG, Matrix.of_apply, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : r ≤ i.val
  · simp only [hi, true_and, if_true, mul_ite, ite_mul, mul_zero, zero_mul]
  · simp [hi]

end SmoothedSDP.Lattice.XPivot
