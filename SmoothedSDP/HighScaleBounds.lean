import SmoothedSDP.HighScale
import SmoothedSDP.HighCount
import SmoothedSDP.FromContacts

/-!
# Precision at the selected scale and the range of the translation digits

The full range of scales given by simultaneous approximation fits inside
the precision budget. The arithmetic progression of digits in a record
stays in the interval from zero to the ninetieth power of H.
-/

noncomputable section
namespace SmoothedSDP.Translation
open Real Lattice

variable {n m d N ℓ W Q : ℕ} {q H : ℝ}

theorem rootW_pow_two (hℓ : ℓ ≤ N) :
    1 ≤ rootW (2 ^ ℓ) ∧ rootW (2 ^ ℓ) ≤ (2 : ℝ) ^ N := by
  unfold rootW
  push_cast
  have hlo : 1 ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ one_le_two
  refine ⟨one_le_rpow hlo (by norm_num), ?_⟩
  exact (show ((2 : ℝ) ^ ℓ) ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ ℓ by
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le hlo (by norm_num : (1 / 100 : ℝ) ≤ 1)).trans
    (pow_le_pow_right₀ one_le_two hℓ)

private theorem scale_exponent (hm : m ≤ N) :
    N * (14 + 26 * m) ≤ (N + 2) ^ 100 := by
  have hc : 26 ≤ (N + 2) ^ 5 :=
    (by decide : 26 ≤ 2 ^ 5).trans (Nat.pow_le_pow_left (by omega) _)
  calc
    _ ≤ (N + 2) * (26 * (N + 2)) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (N + 2) * ((N + 2) ^ 5 * (N + 2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
    _ = (N + 2) ^ 7 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

/-- Even the reciprocal grid width is at most the precision base. -/
theorem grid_width_bound (hm : m ≤ N) (hℓ : ℓ ≤ N)
    (hQ : q ≤ rootW (2 ^ ℓ) ^ (26 * m)) :
    rootW (2 ^ ℓ) ^ 14 * q ≤ precisionBase N := by
  obtain ⟨h₁,hu⟩ := rootW_pow_two hℓ
  refine (mul_le_mul_of_nonneg_left hQ (pow_nonneg (zero_le_one.trans h₁) 14)).trans ?_
  rw [← pow_add]
  refine (pow_le_pow_left₀ (zero_le_one.trans h₁) hu _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ one_le_two (scale_exponent hm)

/-- The normalized contact error is small enough for digit recovery. -/
theorem scale_error (hn : 3 ≤ n) (hm : m ≤ N) (hℓ : ℓ ≤ N) (hq : 0 < q)
    (hQ : q ≤ rootW (2 ^ ℓ) ^ (26 * m)) :
    (contactRadius n N ^ 8)⁻¹ ≤
      rootW (2 ^ ℓ) ^ 88 * ((rootW (2 ^ ℓ) ^ 14 * q)⁻¹) ^ 2 := by
  have h₁ := (rootW_pow_two hℓ).1
  have h₀ := zero_lt_one.trans_le h₁
  have hk := mul_pos (pow_pos h₀ 14) hq
  refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h₁))
  rw [inv_pow]
  apply inv_anti₀ (pow_pos hk _)
  refine (pow_le_pow_left₀ hk.le (grid_width_bound hm hℓ hQ) 2).trans ?_
  rw [contactRadius, ← pow_mul]
  have hpos : 1 ≤ n ^ 160 := one_le_pow₀ (by omega)
  exact pow_le_pow_right₀ (precisionBase_gt_one N).le (by omega)

theorem digit_le (l : Letter m d Q) (j : Fin (digits W l)) :
    rootW W ^ 72 / scaleQ l ^ 2 * (j.val : ℝ) ≤ rootW W ^ 90 := by
  have hq : 0 < scaleQ l := by unfold scaleQ; positivity
  have h : (j.val : ℝ) < rootW W ^ 18 * scaleQ l ^ 2 := Nat.lt_ceil.mp j.isLt
  have hh : 0 ≤ rootW W := rpow_nonneg (Nat.cast_nonneg _) _
  refine (mul_le_mul_of_nonneg_left h.le (by positivity :
    0 ≤ rootW W ^ 72 / scaleQ l ^ 2)).trans_eq ?_
  rw [← mul_assoc, div_mul_eq_mul_div, div_mul_cancel₀ _ (pow_ne_zero 2 hq.ne'),
    ← pow_add]

/-- The spacing used in the collision estimate equals the digit spacing
of the construction. -/
theorem spacing_eq (hH : 0 < H) (q : ℝ) :
    H ^ 100 * ((H ^ 14 * q)⁻¹) ^ 2 = H ^ 72 / q ^ 2 := by
  rw [inv_pow, mul_pow, ← pow_mul, show 14 * 2 = 28 by decide, _root_.mul_inv,
    show H ^ 100 = H ^ 72 * H ^ 28 from pow_add H 72 28, ← mul_assoc, mul_assoc (H ^ 72),
    mul_inv_cancel₀ (pow_ne_zero 28 hH.ne'), mul_one, div_eq_mul_inv]

theorem scaled_digit_le (l : Letter m d Q) (j : Fin (digits W l)) :
    rootW W ^ 100 * ((rootW W ^ 14 * scaleQ l)⁻¹) ^ 2 * (j.val : ℝ) ≤ rootW W ^ 90 := by
  have hh : 0 ≤ rootW W := rpow_nonneg (Nat.cast_nonneg _) _
  rcases hh.eq_or_lt with h | h
  · simp [← h]
  rw [spacing_eq h]
  exact digit_le l j

end SmoothedSDP.Translation
