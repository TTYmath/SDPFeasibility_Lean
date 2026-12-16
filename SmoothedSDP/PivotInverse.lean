import SmoothedSDP.PivotOrder

/-!
# Inverse of a permuted unit lower triangular pivot factor

Forward substitution in the pivot order bounds the entry in row i of
the inverse by 2^i, with rows numbered from zero.
-/

noncomputable section
namespace SmoothedSDP.Lattice

open Matrix Finset

variable {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} {σ : Equiv.Perm (Fin n)}

private theorem pivot_geom_sum (i : Fin n) :
    1 + ∑ k ∈ Iio i, (2 : ℝ) ^ k.val = 2 ^ i.val := by
  have hsum : (∑ k ∈ Iio i, (2 : ℝ) ^ k.val) = ∑ k ∈ range i.val, (2 : ℝ) ^ k := by
    refine sum_bij (fun k _ => k.val)
      (fun _ hk => mem_range.mpr (Fin.val_strictMono (mem_Iio.mp hk)))
      (fun _ _ _ _ => Fin.ext) ?_ (fun _ _ => rfl)
    intro k hk
    have hki := mem_range.mp hk
    exact ⟨⟨k, hki.trans i.isLt⟩, mem_Iio.mpr hki, rfl⟩
  rw [hsum]
  linarith [geom_sum_mul (2 : ℝ) i.val]

/-- Forward substitution, with no assumption on the ordering of the columns
of the right-hand side. -/
theorem pivot_inverse_entry (hd : ∀ i, L (σ i) i = 1)
    (hu : ∀ i j, i < j → L (σ i) j = 0) (hb : ∀ i j, |L i j| ≤ 1)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : L * M = 1) (i j : Fin n) :
    |M i j| ≤ (2 : ℝ) ^ i.val := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hrow : (∑ k ∈ Iic i, L (σ i) k * M k j) = (1 : Matrix (Fin n) (Fin n) ℝ) (σ i) j := by
      rw [← hM, Matrix.mul_apply]
      apply sum_subset (subset_univ _)
      intro k _ hk
      rw [hu i k (lt_of_not_ge (mt mem_Iic.mpr hk)), zero_mul]
    rw [Iic_eq_cons_Iio, sum_cons, hd, one_mul, Matrix.one_apply] at hrow
    rw [eq_sub_of_add_eq hrow]
    refine (abs_sub _ _).trans ?_
    rw [← pivot_geom_sum i]
    apply add_le_add
    · split <;> simp
    · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb _ _)).trans (ih k (mem_Iio.mp hk))

/-- A unit lower triangular factor in pivot order has a two-sided inverse
whose entries have modulus at most 2^n. -/
theorem pivot_inverse (hd : ∀ i, L (σ i) i = 1)
    (hu : ∀ i j, i < j → L (σ i) j = 0) (hb : ∀ i j, |L i j| ≤ 1) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, L * M = 1 ∧ M * L = 1 ∧
      ∀ i j, |M i j| ≤ (2 : ℝ) ^ n := by
  have hdet : (L.submatrix σ id).det = 1 := by
    rw [Matrix.det_of_lowerTriangular (L.submatrix σ id) (fun i j hij => hu i j hij)]
    simp only [submatrix_apply, id_eq, hd, prod_const_one]
  have hL : IsUnit L.det := by
    rw [Matrix.det_permute] at hdet
    apply isUnit_iff_ne_zero.mpr
    intro hz
    simp [hz] at hdet
  have hm := L.mul_nonsing_inv hL
  refine ⟨L⁻¹, hm, L.nonsing_inv_mul hL, fun i j => ?_⟩
  exact (pivot_inverse_entry hd hu hb hm i j).trans (pow_le_pow_right₀ (by norm_num) i.isLt.le)

end SmoothedSDP.Lattice
