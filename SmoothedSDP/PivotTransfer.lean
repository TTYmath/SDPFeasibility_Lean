import SmoothedSDP.LiftedContact

/-!
# Subtracting the free errors before inversion

The right-hand side is small through the current band. Subtract the errors
from later bands first, so that multiplication by the inverse costs just two
precision units. Fourteen further units suffice for the transfer factor.
-/

noncomputable section
namespace SmoothedSDP.Lattice

open Matrix Finset Scales

variable {I : Type} [DecidableEq I] [Fintype I] {n N s m i : ℕ}
  {D : Matrix I I ℝ} {x g η η' : I → ℝ} {W : ℝ}

/-- The full residual vector before restriction to the independent columns. -/
def postInv (D : Matrix I I ℝ) (x g η : I → ℝ) := x + D⁻¹ *ᵥ (g - η)

/-- Test radius of band i, tested in reverse order. -/
def testRadius (N s m i : ℕ) : ℝ :=
  (precisionBase N ^ (s - stageNat s (depth m) (i + 1) - 20))⁻¹

theorem testRadius_pos (N s m i : ℕ) : 0 < testRadius N s m i :=
  inv_pos.mpr (pow_pos (zero_lt_one.trans (precisionBase_gt_one N)) _)

/-- The transfer penalty of Lemma 10 fits inside one precision unit. -/
theorem transfer_factor (hnN : n ≤ N) (hw : 1 ≤ W) (hwN : W ≤ (2 : ℝ) ^ N) :
    W ^ (100 * n ^ 4) ≤ precisionBase N := by
  have hc : 100 ≤ (N + 2) ^ 7 :=
    (by decide : 100 ≤ 2 ^ 7).trans (Nat.pow_le_pow_left (by omega) 7)
  have he : N * (100 * n ^ 4) ≤ (N + 2) ^ 100 := by
    calc
      _ ≤ (N + 2) * ((N + 2) ^ 7 * (N + 2) ^ 4) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul hc (Nat.pow_le_pow_left (by omega) _))
      _ = (N + 2) ^ 12 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  refine (pow_le_pow_left₀ (zero_le_one.trans hw) hwN _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) he

omit [DecidableEq I] in
/-- Multiplying a vector of lift errors by a bounded matrix leaves a factor
of at least R^14 below the test radius. -/
theorem pivot_error_matrix {y : I → ℝ} (hI : Fintype.card I ≤ n ^ 2) (hnN : n ≤ N)
    (hs : 100 ≤ s - stageNat s (depth m) (i + 1))
    (hb : ∀ j k, |D j k| ≤ precisionBase N)
    (he : ∀ k, |y k| ≤ liftRadius N s m i) (j : I) :
    |(D *ᵥ y) j| ≤ (precisionBase N ^ 14)⁻¹ * testRadius N s m i := by
  have hR := precisionBase_gt_one N
  have hR₀ := zero_lt_one.trans hR
  have hcard : (Fintype.card I : ℝ) ≤ precisionBase N := by
    refine (show (Fintype.card I : ℝ) ≤ (n : ℝ) ^ 2 by exact_mod_cast hI).trans ?_
    exact (le_mul_of_one_le_right (sq_nonneg _)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans (pivot_factor_size hnN)
  have hl : 0 < liftRadius N s m i := inv_pos.mpr (pow_pos hR₀ _)
  calc
    _ ≤ ∑ _ : I, precisionBase N * liftRadius N s m i := by
      rw [Matrix.mulVec, dotProduct]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (hb j k) (he k) (abs_nonneg _) hR₀.le
    _ ≤ precisionBase N ^ 2 * liftRadius N s m i := by
      rw [sum_const, nsmul_eq_mul, card_univ, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hR₀.le hl.le)
    _ = _ := by
      unfold liftRadius testRadius
      rw [show s - stageNat s (depth m) (i + 1) - 4 =
        s - stageNat s (depth m) (i + 1) - 20 + 14 + 2 by omega,
        pow_add, pow_add, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by positivity),
        one_mul, _root_.mul_inv_rev]

/-- Multiplying a vector of lift errors by the inverse leaves a factor
of at least R^14 below the test radius. -/
theorem pivot_error {y : I → ℝ} (hI : Fintype.card I ≤ n ^ 2) (hnN : n ≤ N)
    (hs : 100 ≤ s - stageNat s (depth m) (i + 1))
    (hb : ∀ j k, |D⁻¹ j k| ≤ precisionBase N)
    (he : ∀ k, |y k| ≤ liftRadius N s m i) (j : I) :
    |(D⁻¹ *ᵥ y) j| ≤ (precisionBase N ^ 14)⁻¹ * testRadius N s m i :=
  pivot_error_matrix hI hnN hs hb he j

/-- The true parameters pass every post-inversion test when the vector
remaining after subtracting the free errors satisfies the lift bound. -/
theorem postInv_bound (hI : Fintype.card I ≤ n ^ 2) (hnN : n ≤ N)
    (hs : 100 ≤ s - stageNat s (depth m) (i + 1)) (hd : D.det ≠ 0)
    (hb : ∀ j k, |D⁻¹ j k| ≤ precisionBase N)
    (he : ∀ k, |(g + D *ᵥ x - η) k| ≤ liftRadius N s m i) (j : I) :
    |postInv D x g η j| ≤ testRadius N s m i := by
  have h := pivot_error hI hnN hs hb he j
  rw [add_comm g, add_sub_assoc, mulVec_add, mulVec_mulVec,
    D.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hd), one_mulVec] at h
  exact h.trans (mul_le_of_le_one_left (testRadius_pos _ _ _ _).le
    (inv_le_one_of_one_le₀ (one_le_pow₀ (precisionBase_gt_one N).le)))

/-- The change caused by coarsening the free errors is bounded uniformly
for every possible draw, regardless of the residual at the starting point. -/
theorem postInv_transfer (hI : Fintype.card I ≤ n ^ 2) (hnN : n ≤ N)
    (hs : 100 ≤ s - stageNat s (depth m) (i + 1)) (hw : 1 ≤ W)
    (hwN : W ≤ (2 : ℝ) ^ N) (hb : ∀ j k, |D⁻¹ j k| ≤ precisionBase N)
    (he : ∀ k, |η k - η' k| ≤ liftRadius N s m i) (x g : I → ℝ) (j : I) :
    |postInv D x g η' j - postInv D x g η j| ≤
      (W ^ (100 * n ^ 4))⁻¹ * testRadius N s m i := by
  have hdiff : postInv D x g η' - postInv D x g η = D⁻¹ *ᵥ (η - η') := by
    unfold postInv
    rw [add_sub_add_left_eq_sub, ← mulVec_sub, sub_sub_sub_cancel_left]
  rw [← Pi.sub_apply, hdiff]
  refine (pivot_error (y := η - η') hI hnN hs hb he j).trans ?_
  apply mul_le_mul_of_nonneg_right _ (testRadius_pos _ _ _ _).le
  have hw₀ := zero_lt_one.trans_le hw
  exact inv_anti₀ (by positivity) ((transfer_factor hnN hw hwN).trans
    (le_self_pow₀ (precisionBase_gt_one N).le (by decide)))

end SmoothedSDP.Lattice
