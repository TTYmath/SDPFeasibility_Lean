import SmoothedSDP.LabelScales

/-!
# Aggregate cost of the label-list refinements

Stage one uses the initial label list. All later stages use the previous
list, so only interior precisions enter the sum of logarithmic losses.
-/

noncomputable section
namespace SmoothedSDP.Lattice

open Finset Scales

variable {n m A e i r T : ℕ} {W β ξ : ℝ}

/-- Exponent for the initial list (index zero) or a surviving label list. -/
def listExponent (n m A : ℕ) (β ξ : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then β else
    ξ * m * Real.logb n ((A : ℝ) / ((stageNat A (depth m) i - 1 : ℕ) : ℝ))

theorem listExponent_nonneg (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2)
    (hA : n ^ 100 ≤ A) (hβ : 0 ≤ β) (hξ : 0 ≤ ξ) (hi : i < 2 * depth m + 3) :
    0 ≤ listExponent n m A β ξ i := by
  unfold listExponent
  split
  · exact hβ
  · obtain ⟨hs, hs'⟩ := stageNat_bounds hn hm hmn hA (i := i) (by omega) hi.le
    have ht : 0 < ((stageNat A (depth m) i - 1 : ℕ) : ℝ) :=
      by exact_mod_cast (show 0 < stageNat A (depth m) i - 1 by omega)
    apply mul_nonneg (by positivity)
    apply Real.logb_nonneg (by exact_mod_cast (show 1 < n by omega))
    exact (one_le_div ht).mpr (by exact_mod_cast ((Nat.sub_le _ 1).trans hs'))

/-- The elementary bound 4(m−1) ≤ 2^m starts with equality at m = 2. -/
private theorem four_mul_le_pow (hm : 2 ≤ m) : 4 * (m - 1) ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

/-- A coarse linear bound suffices for the powers of n in the overhead. -/
theorem label_levels_le (hm : 2 ≤ m) : 2 * depth m + 3 ≤ 4 * m := by
  have hm₁ : 1 < (m : ℝ) := by exact_mod_cast hm
  have hm₀ : 0 < (m : ℝ) := zero_lt_one.trans hm₁
  have hlog : Real.logb 2 m ≤ ((m - 1 : ℕ) : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hm₀, Real.rpow_natCast]
    have h := Nat.lt_two_pow_self (n := m - 1)
    exact_mod_cast (show m ≤ 2 ^ (m - 1) by omega)
  have hpos : 0 < 4 * Real.logb 2 m :=
    mul_pos (by norm_num) (Real.logb_pos (by norm_num) hm₁)
  have hd : depth m ≤ m := by
    rw [depth, Nat.ceil_le, Real.logb_le_iff_le_rpow (by norm_num) hpos, Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 4)).trans
      (by exact_mod_cast four_mul_le_pow hm)
  omega

/-- The initial exponent costs at most ξm, and the remaining list
exponents cost at most 128ξm in total. -/
theorem listExponent_sum (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2)
    (hA : n ^ 100 ≤ A) (hξ : 0 ≤ ξ) (hb : β ≤ ξ * m) :
    (∑ i ∈ range (2 * depth m + 3), listExponent n m A β ξ i) ≤ 129 * ξ * m := by
  rw [sum_range_succ']
  simp only [listExponent, Nat.succ_ne_zero, ↓reduceIte, ← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (label_log_sum hn hm hmn hA)
    (by positivity : 0 ≤ ξ * (m : ℝ))
  linarith only [hb, h]

/-- Absorb the numerical sign-pattern bound at a single refinement. -/
theorem refinement_step {w : ℝ} (hn : 3 ≤ n) (hw : 1 ≤ w) (hr : r ≤ n)
    (hT : (T : ℝ) ≤ (n : ℝ) ^ 2 * w) :
    (((1944 * (T + 1) * (r + 1)) ^ e : ℕ) : ℝ) ≤ ((n : ℝ) ^ 15 * w) ^ e := by
  have hn₃ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by linarith only [hn₃]
  have h₁ : (T : ℝ) + 1 ≤ 2 * ((n : ℝ) ^ 2 * w) := by
    have hnn : 1 ≤ (n : ℝ) ^ 2 * w := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn₁) hw
    linarith only [hT, hnn]
  have h₂ : (r : ℝ) + 1 ≤ 2 * n := by
    linarith only [hn₁, show (r : ℝ) ≤ n by exact_mod_cast hr]
  have h₃ : (7776 : ℝ) ≤ (n : ℝ) ^ 12 :=
    (by norm_num : (7776 : ℝ) ≤ 3 ^ 12).trans (pow_le_pow_left₀ (by norm_num) hn₃ 12)
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ 1944 * (2 * ((n : ℝ) ^ 2 * w)) * (2 * (n : ℝ)) := by gcongr
    _ = 7776 * (n : ℝ) ^ 3 * w := by ring
    _ ≤ (n : ℝ) ^ 12 * (n : ℝ) ^ 3 * w := by gcongr
    _ = _ := by rw [← pow_add]

/-- Product of the refinement bounds over all levels. The grid exponent
does not grow with the number of levels. -/
theorem refinement_cost (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2)
    (hA : n ^ 100 ≤ A) (hβ : 0 ≤ β) (hξ : 0 ≤ ξ) (hb : β ≤ ξ * m) (hw : 1 < W) :
    (∏ i ∈ range (2 * depth m + 3),
      ((n : ℝ) ^ 15 * W ^ (listExponent n m A β ξ i)) ^ e) ≤
      (n : ℝ) ^ (60 * e * m) * W ^ (129 * (e : ℝ) * ξ * m) := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hw₀ := zero_lt_one.trans hw
  have hcount : 15 * (2 * depth m + 3) * e ≤ 60 * e * m := by
    calc
      _ ≤ 15 * (4 * m) * e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (label_levels_le hm))
      _ = _ := by ring
  have hsum := mul_le_mul_of_nonneg_right (listExponent_sum hn hm hmn hA hξ hb)
    (Nat.cast_nonneg (α := ℝ) e)
  have hnn : 0 ≤ ∑ i ∈ range (2 * depth m + 3), listExponent n m A β ξ i :=
    sum_nonneg fun _ hi => listExponent_nonneg hn hm hmn hA hβ hξ (mem_range.mp hi)
  rw [Nat.mul_assoc] at hcount
  rw [prod_pow, prod_mul_distrib, prod_const, card_range, ← Real.rpow_sum_of_pos hw₀,
    mul_pow, ← pow_mul, ← pow_mul, ← Real.rpow_mul_natCast hw₀.le]
  exact mul_le_mul (pow_le_pow_right₀ hn₁ hcount)
    (Real.rpow_le_rpow_of_exponent_le hw.le (hsum.trans_eq (by ring)))
    (zero_le_one.trans (Real.one_le_rpow hw.le (mul_nonneg hnn (Nat.cast_nonneg _))))
    (by positivity)

/-- Apply the step estimate with variable test counts and ranks. -/
theorem refinement_product (T r : ℕ → ℕ) (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2)
    (hA : n ^ 100 ≤ A) (hβ : 0 ≤ β) (hξ : 0 ≤ ξ) (hb : β ≤ ξ * m) (hw : 1 < W)
    (hr : ∀ i < 2 * depth m + 3, r i ≤ n)
    (hT : ∀ i < 2 * depth m + 3,
      (T i : ℝ) ≤ (n : ℝ) ^ 2 * W ^ (listExponent n m A β ξ i)) :
    ((∏ i ∈ range (2 * depth m + 3), (1944 * (T i + 1) * (r i + 1)) ^ e : ℕ) : ℝ) ≤
      (n : ℝ) ^ (60 * e * m) * W ^ (129 * (e : ℝ) * ξ * m) := by
  rw [Nat.cast_prod]
  refine le_trans ?_ (refinement_cost hn hm hmn hA hβ hξ hb hw)
  refine prod_le_prod (fun _ _ => Nat.cast_nonneg _) ?_
  intro i hi
  have hi' := mem_range.mp hi
  exact refinement_step hn
    (Real.one_le_rpow hw.le (listExponent_nonneg hn hm hmn hA hβ hξ hi'))
    (hr i hi') (hT i hi')

end SmoothedSDP.Lattice
