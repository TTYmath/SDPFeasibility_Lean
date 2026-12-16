import SmoothedSDP.Eigenvalue

/-!
# Testing positive semidefiniteness by determinant coefficients

For a real symmetric matrix H, the characteristic polynomial of −H is
det(zI + H). It is monic, so only the n lower coefficients need testing.
-/

namespace SmoothedSDP
open Matrix Polynomial Finset

variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}

private theorem charpoly_neg_factors (hh : H.IsHermitian) :
    (-H).charpoly = ∏ i, (X + C (hh.eigenvalues i)) := by
  conv_lhs =>
    rw [hh.spectral_theorem, ← map_neg, Unitary.conjStarAlgAut_apply, charpoly_mul_comm,
      ← Matrix.mul_assoc]
  simp [Matrix.diagonal_neg, Matrix.charpoly_diagonal]

private theorem coeff_product_nonneg (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (s : Finset (Fin n)) : ∀ j, 0 ≤ (∏ i ∈ s, (X + C (a i))).coeff j := by
  induction s using Finset.induction_on with
  | empty =>
    intro j
    rw [prod_empty, coeff_one]
    split <;> simp
  | @insert i s hi ih =>
    intro j
    rw [prod_insert hi, coeff_mul]
    refine sum_nonneg fun k _ => mul_nonneg ?_ (ih _)
    rw [coeff_add, coeff_X, coeff_C]
    exact add_nonneg (ite_nonneg zero_le_one le_rfl) (ite_nonneg (ha i) le_rfl)

/-- The dual determinant test. A negative eigenvalue would give a positive
root, which the positive leading term and nonnegative lower terms exclude. -/
theorem psd_iff_coeff (hh : H.IsHermitian) :
    H.PosSemidef ↔ ∀ j : Fin n, 0 ≤ (-H).charpoly.coeff j.val := by
  rw [hh.posSemidef_iff_eigenvalues_nonneg]
  constructor
  · intro h j
    rw [charpoly_neg_factors hh]
    exact coeff_product_nonneg _ h univ j.val
  · intro hc i
    change 0 ≤ hh.eigenvalues i
    by_contra! hi
    have hx := neg_pos.mpr hi
    have hpos : 0 < eval (-hh.eigenvalues i) (-H).charpoly := by
      rw [eval_eq_sum_range, sum_range_succ, (-H).charpoly_monic.coeff_natDegree,
        one_mul, charpoly_natDegree_eq_dim, Fintype.card_fin]
      refine add_pos_of_nonneg_of_pos (sum_nonneg fun j hj => ?_) (pow_pos hx _)
      exact mul_nonneg (hc ⟨j, mem_range.mp hj⟩) (pow_pos hx _).le
    apply hpos.ne'
    rw [charpoly_neg_factors hh, eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)

end SmoothedSDP
