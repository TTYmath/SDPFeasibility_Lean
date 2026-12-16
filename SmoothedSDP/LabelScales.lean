import SmoothedSDP.Scales

/-!
# Precision losses in the label counts

The integer schedule uses a floor on interior points and ends at A − 100.
Reversing the left half pairs its geometric logarithms with the bounded
logarithms on the reflected half. The resulting sum has an absolute bound
independent of the number of levels.
-/

noncomputable section
namespace SmoothedSDP.Scales
open Finset

variable {A n m d i : ℕ} {β : ℝ}

/-- The integer precision at the given stage of a depth-d schedule. -/
def stageNat (A d i : ℕ) : ℕ :=
  if i = 2 * d + 3 then A - 100 else ⌊(A : ℝ) * point d i⌋₊

@[simp] theorem stageNat_zero (A d : ℕ) : stageNat A d 0 = 0 := by
  simp [stageNat, point_zero]

@[simp] theorem stageNat_last (A d : ℕ) : stageNat A d (2 * d + 3) = A - 100 := by
  simp [stageNat]

theorem point_bounds (d i : ℕ) : 0 ≤ point d i ∧ point d i ≤ 1 := by
  by_cases hi : i = 0
  · simp [hi, point_zero]
  by_cases hl : i ≤ d + 1
  · rw [point_left (by omega) hl]
    exact ⟨(left_bounds _).1.le, (left_bounds _).2.trans (by norm_num)⟩
  by_cases hr : i ≤ 2 * d + 2
  · rw [point_right (by omega) hr]
    obtain ⟨h, h'⟩ := left_bounds (i - (d + 2))
    constructor <;> linarith
  simp [point, hi, hl, hr]

theorem stageNat_cast (ha : 100 ≤ A) (d i : ℕ) :
    (stageNat A d i : ℝ) = stage A d i := by
  unfold stageNat stage
  split
  · rw [Nat.cast_sub ha]
    norm_num
  · rw [← Int.cast_natCast, Int.natCast_floor_eq_floor
      (mul_nonneg (Nat.cast_nonneg _) (point_bounds d i).1)]

private theorem hundred_le_A (hn : 3 ≤ n) (hA : n ^ 100 ≤ A) : 100 ≤ A :=
  (by decide : 100 ≤ 3 ^ 100).trans ((Nat.pow_le_pow_left hn 100).trans hA)

/-- The spacing bound for the integer precisions. -/
theorem stageNat_gap (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hA : n ^ 100 ≤ A)
    (hi : i < 2 * depth m + 3) :
    stageNat A (depth m) i + n ^ 10 < stageNat A (depth m) (i + 1) := by
  have hgap := stage_gap (n := n) (m := m) (A := A)
    (by exact_mod_cast (show 2 ≤ n by omega)) (by exact_mod_cast hm)
    (by exact_mod_cast hmn) (by exact_mod_cast hA) hi
  have ha := hundred_le_A hn hA
  rw [← stageNat_cast ha, ← stageNat_cast ha, lt_sub_iff_add_lt, add_comm] at hgap
  exact_mod_cast hgap

private theorem stageNat_large (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hA : n ^ 100 ≤ A)
    (hi : 1 ≤ i) (hi' : i ≤ 2 * depth m + 3) :
    102 ≤ stageNat A (depth m) i := by
  have h := stageNat_gap hn hm hmn hA (i := i - 1) (by omega)
  rw [Nat.sub_add_cancel hi] at h
  have hn' : 102 ≤ n ^ 10 := (by decide : 102 ≤ 3 ^ 10).trans (Nat.pow_le_pow_left hn 10)
  omega

theorem stageNat_bounds (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hA : n ^ 100 ≤ A)
    (hi : 1 ≤ i) (hi' : i ≤ 2 * depth m + 3) :
    2 ≤ stageNat A (depth m) i ∧ stageNat A (depth m) i ≤ A := by
  refine ⟨le_trans (by decide) (stageNat_large hn hm hmn hA hi hi'), ?_⟩
  have h := (stage_bounds A (depth m) i).2.trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (point_bounds _ _).2)
  rw [← stageNat_cast (hundred_le_A hn hA)] at h
  exact_mod_cast h

/-- The loss of one precision unit leaves at least half the unrounded
target, also at the last point where the floor is replaced by A − 100. -/
theorem stageNat_half (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hA : n ^ 100 ≤ A)
    (hi : 1 ≤ i) (hi' : i ≤ 2 * depth m + 3) :
    (A : ℝ) * point (depth m) i / 2 ≤ ((stageNat A (depth m) i - 1 : ℕ) : ℝ) := by
  have h := stageNat_large hn hm hmn hA hi hi'
  have h' : (102 : ℝ) ≤ stageNat A (depth m) i := by exact_mod_cast h
  have hl := (stage_bounds A (depth m) i).1
  rw [← stageNat_cast (hundred_le_A hn hA)] at hl
  rw [Nat.cast_sub (by omega : 1 ≤ stageNat A (depth m) i), Nat.cast_one]
  linarith only [hl, h']

/-- The rounding loss for each recorded label is at most 0.001. -/
theorem label_rounding (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hA : n ^ 100 ≤ A)
    (hβ : 0 ≤ β) (hb : β ≤ (n : ℝ) ^ 2) (hi : 1 ≤ i) (hi' : i ≤ 2 * depth m + 3) :
    β * (1 - root8 (((stageNat A (depth m) i - 1 : ℕ) : ℝ) / A)) ≤
      β * (1 - root8 (point (depth m) i)) + 1 / 1000 := by
  have ha := hundred_le_A hn hA
  have hA₀ : 0 < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hs := (stageNat_bounds hn hm hmn hA hi hi').1
  have hsmall := rounding_small (n := n) (A := A) (by exact_mod_cast hn) hβ hb
    (by exact_mod_cast hA)
  have hlu := (stage_bounds A (depth m) i).1
  rw [← stageNat_cast ha] at hlu
  let t := ((stageNat A (depth m) i - 1 : ℕ) : ℝ) / A
  have ht : 0 ≤ t := by unfold t; positivity
  have hle : point (depth m) i ≤ t + 150 / A := by
    unfold t
    rw [← add_div, le_div_iff₀ hA₀, Nat.cast_sub (by omega : 1 ≤ stageNat A (depth m) i),
      Nat.cast_one]
    linarith only [hlu]
  have hr : root8 (point (depth m) i) ≤ root8 t + root8 (150 / A) := by
    unfold root8
    exact (Real.rpow_le_rpow (point_bounds _ _).1 hle (by norm_num : (0 : ℝ) ≤ 1 / 8)).trans
      (Real.rpow_add_le_add_rpow ht (by positivity) (by norm_num) (by norm_num))
  change β * (1 - root8 t) ≤ _
  linarith only [hsmall, mul_le_mul_of_nonneg_left hr hβ]

/-- A general comparison for the logarithm of one rounded precision. -/
private theorem stage_log_le (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hA : n ^ 100 ≤ A)
    (hi : 1 ≤ i) (hi' : i ≤ 2 * depth m + 3) (hu : 0 < point (depth m) i) :
    Real.logb n ((A : ℝ) / ((stageNat A (depth m) i - 1 : ℕ) : ℝ)) ≤
      Real.logb n (2 / point (depth m) i) := by
  have ha := hundred_le_A hn hA
  have hA₀ : 0 < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hn₁ : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have h := stageNat_half hn hm hmn hA hi hi'
  have ht : 0 < ((stageNat A (depth m) i - 1 : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) h
  apply Real.logb_le_logb_of_le hn₁ (div_pos hA₀ ht)
  rw [div_le_div_iff₀ ht hu]
  linarith only [h]

/-- The first point controls the largest logarithm on the left half. -/
private theorem depth_log_le (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) :
    (2 : ℝ) ^ depth m * Real.logb n 4 ≤ 32 := by
  have hn₁ : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hm₂ : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm₀ : 0 < (m : ℝ) := by linarith only [hm₂]
  have hl := (first_bounds hm₂).1
  unfold left at hl
  have hpow : (4 : ℝ) ^ (2 ^ depth m : ℕ) ≤ (n : ℝ) ^ 32 := by
    calc
      _ ≤ (m : ℝ) ^ 16 := (one_div_le_one_div (by positivity) (by positivity)).mp hl
      _ ≤ ((n : ℝ) ^ 2) ^ 16 := pow_le_pow_left₀ hm₀.le (by exact_mod_cast hmn) _
      _ = _ := by rw [← pow_mul]
  have h := Real.logb_le_logb_of_le hn₁ (by positivity) hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one hn₁] at h
  norm_num at h
  exact h

/-- Pairing each left point with its reflection reduces the estimate
to a geometric sum with two extra constant terms per pair. -/
private theorem reflected_log_sum {x : ℝ} (hx : 1 < x) (f : ℕ → ℝ)
    (hf : ∀ i, 1 ≤ i → i ≤ 2 * d + 2 → 0 < point d i →
      f i ≤ Real.logb x (2 / point d i)) :
    (∑ k ∈ range (2 * d + 2), f (k + 1)) ≤ 4 * 2 ^ d * Real.logb x 4 := by
  have h4 : 0 ≤ Real.logb x 4 := Real.logb_nonneg hx (by norm_num)
  have hleft (k : ℕ) (hk : k ≤ d) :
      f (d + 1 - 1 - k + 1) ≤ Real.logb x 4 + 2 ^ k * Real.logb x 4 := by
    have he : point d (d + 1 - 1 - k + 1) = left k := by
      rw [point_left (by omega) (by omega), show d + 1 - (d + 1 - 1 - k + 1) = k by omega]
    have hu : 0 < point d (d + 1 - 1 - k + 1) := he.symm ▸ (left_bounds k).1
    refine (hf _ (by omega) (by omega) hu).trans ?_
    rw [he, left, one_div, div_inv_eq_mul, Real.logb_mul (by norm_num) (by positivity),
      Real.logb_pow]
    push_cast
    exact add_le_add_left (Real.logb_le_logb_of_le hx (by norm_num) (by norm_num)) _
  have hright (k : ℕ) (hk : k ≤ d) :
      f (d + 1 + k + 1) ≤ Real.logb x 4 := by
    have hu : 1 / 2 ≤ point d (d + 1 + k + 1) := by
      rw [point_right (by omega) (by omega), show d + 1 + k + 1 - (d + 2) = k by omega]
      linarith only [(left_bounds k).2]
    have hu₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hu
    refine (hf _ (by omega) (by omega) hu₀).trans
      (Real.logb_le_logb_of_le hx (by positivity) ?_)
    rw [div_le_iff₀ hu₀]
    linarith only [hu]
  rw [show 2 * d + 2 = (d + 1) + (d + 1) by omega,
    sum_range_add, ← sum_range_reflect (fun k => f (k + 1)) (d + 1), ← sum_add_distrib]
  calc
    _ ≤ ∑ k ∈ range (d + 1), (2 ^ k + 2) * Real.logb x 4 := by
      refine sum_le_sum fun k hk => ?_
      have hk' : k ≤ d := Nat.le_of_lt_succ (mem_range.mp hk)
      linarith only [hleft k hk', hright k hk']
    _ = (∑ k ∈ range (d + 1), ((2 : ℝ) ^ k + 2)) * Real.logb x 4 := (sum_mul ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ h4
      have hd : (d : ℝ) + 1 ≤ (2 : ℝ) ^ d := by
        exact_mod_cast (Nat.lt_two_pow_self (n := d))
      rw [sum_add_distrib, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1), sum_const, card_range,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      linarith only [hd]

/-- The total logarithmic loss over all interior label lists is at
most 128. The terms use the actual integer precisions of the schedule. -/
theorem label_log_sum (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hA : n ^ 100 ≤ A) :
    (∑ k ∈ range (2 * depth m + 2),
      Real.logb n ((A : ℝ) / ((stageNat A (depth m) (k + 1) - 1 : ℕ) : ℝ))) ≤ 128 := by
  have hn₁ : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  let f := fun i => Real.logb n ((A : ℝ) / ((stageNat A (depth m) i - 1 : ℕ) : ℝ))
  refine (reflected_log_sum (d := depth m) hn₁ f ?_).trans ?_
  · intro i hi hi' hu
    exact stage_log_le hn hm hmn hA hi (by omega) hu
  · linarith only [depth_log_le hn hm hmn]

/-- The same bound indexed by the interior stages, starting at one. -/
theorem label_log_sum_Ico (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hA : n ^ 100 ≤ A) :
    (∑ i ∈ Ico 1 (2 * depth m + 3),
      Real.logb n ((A : ℝ) / ((stageNat A (depth m) i - 1 : ℕ) : ℝ))) ≤ 128 := by
  rw [sum_Ico_eq_sum_range, show 2 * depth m + 3 - 1 = 2 * depth m + 2 by omega]
  simpa only [Nat.add_comm 1] using label_log_sum hn hm hmn hA

end SmoothedSDP.Scales
