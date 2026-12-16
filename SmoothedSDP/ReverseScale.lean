import SmoothedSDP.PivotTransfer
import SmoothedSDP.ShapeSum

/-!
# Rates and radii for the reverse pivot tests

Band i uses the exponent at mesh point i+1. The extra value zero at
the right endpoint becomes the initial log probability in reverse order.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Real Scales

variable {n N s m i e : ℕ} {W β : ℝ}

/-- Reverse exponent indexed by band, extended by zero past the last band. -/
def reversePsi (m : ℕ) (β : ℝ) (i : ℕ) :=
  if i < levels m then psi β (depth m) (i + 1) else 0

/-- Number of real parameters, including one free error per position in
the bands omitted by the current core. Here i is the reverse test number. -/
def reverseDim (k : BandShape n m) (e i : ℕ) :=
  m + 1 + e + (k.total - coreSize n (k.k (levels m - i + 1)))

/-- The square of the number of stages grows at most as fast as the
exponent in the reciprocal of the first mesh point. -/
private theorem length_sq (d : ℕ) : (2 * d + 3) ^ 2 ≤ 16 * 2 ^ d := by
  induction d with
  | zero => decide
  | succ d ih =>
    by_cases hd : d = 0
    · subst d; decide
    rw [pow_succ 2 d]
    have h : 1 ≤ d := by omega
    nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) d]

/-- The stage-square overhead is polynomial in n, uniformly for m ≤ n². -/
theorem exp_levels_sq (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) :
    exp ((levels m : ℝ) ^ 2) ≤ (n : ℝ) ^ 512 := by
  have hm₂ : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm₀ : 0 < (m : ℝ) := by linarith
  have hlo := (first_bounds hm₂).1
  unfold left at hlo
  have hp : (4 : ℝ) ^ (2 ^ depth m : ℕ) ≤ (n : ℝ) ^ 32 := by
    calc
      _ ≤ (m : ℝ) ^ 16 := (one_div_le_one_div (by positivity) (by positivity)).mp hlo
      _ ≤ ((n : ℝ) ^ 2) ^ 16 := pow_le_pow_left₀ hm₀.le (by exact_mod_cast hmn) _
      _ = _ := by rw [← pow_mul]
  have he : exp 1 ≤ 4 := by linarith only [exp_one_lt_d9]
  calc
    _ ≤ exp (((2 ^ depth m : ℕ) * 16 : ℕ) * (1 : ℝ)) := by
      apply exp_le_exp.mpr
      rw [mul_one, ← Nat.cast_pow]
      exact Nat.cast_le.mpr ((length_sq (depth m)).trans_eq (mul_comm _ _))
    _ ≤ ((4 : ℝ) ^ (2 ^ depth m : ℕ)) ^ 16 := by
      rw [exp_nat_mul, ← pow_mul]
      exact pow_le_pow_left₀ (exp_pos _).le he _
    _ ≤ ((n : ℝ) ^ 32) ^ 16 := pow_le_pow_left₀ (by positivity) hp _
    _ = _ := by rw [← pow_mul]

theorem levels_pos (m : ℕ) : 1 ≤ levels m := by unfold levels; omega

/-- Explicit threshold for the stage-count requirement in Lemma 10. -/
theorem levels_le_dim (hm : 512 ^ 2 ≤ m) (hmn : m ≤ n ^ 2) : levels m ≤ n := by
  have hn : 512 ≤ n := by nlinarith
  have hn' : (512 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have h := log_le_log (exp_pos _) (exp_levels_sq (by omega : 2 ≤ m) hmn)
  rw [log_exp, log_pow, Nat.cast_ofNat] at h
  have hlog := log_le_sub_one_of_pos hn₀
  have hsq : (levels m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    nlinarith only [h, hlog, mul_le_mul_of_nonneg_right hn' hn₀.le]
  exact_mod_cast (le_of_sq_le_sq hsq hn₀.le)

@[simp] theorem reversePsi_last (m : ℕ) (β : ℝ) : reversePsi m β (levels m) = 0 := by
  simp [reversePsi]

theorem reversePsi_bounds (hβ : 0 ≤ β) (hi : i < levels m) :
    4 / 100 ≤ reversePsi m β i ∧ reversePsi m β i ≤ β + 1 := by
  rw [reversePsi, if_pos hi, psi]
  obtain ⟨h₀,h₁⟩ := point_bounds (depth m) (i + 1)
  have h := sub_nonneg.mpr h₁
  constructor
  · exact le_add_of_nonneg_left (mul_nonneg hβ (root8_nonneg h))
  · exact add_le_add (mul_le_of_le_one_right hβ (root8_le_one h (by linarith))) (by norm_num)

/-- The extended sequence is antitone on all natural indices. -/
theorem reversePsi_antitone (m : ℕ) (hβ : 0 ≤ β) : Antitone (reversePsi m β) := by
  apply antitone_nat_of_succ_le
  intro i
  by_cases hi : i + 1 < levels m
  · have hp : point (depth m) (i + 1) ≤ point (depth m) (i + 1 + 1) :=
      sub_nonneg.mp ((left_bounds _).1.le.trans (point_gap hi))
    rw [reversePsi, if_pos hi, reversePsi, if_pos (by omega : i < levels m)]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ hβ
    exact rpow_le_rpow (sub_nonneg.mpr (point_bounds _ _).2)
      (sub_le_sub_left hp _) (by norm_num)
  rw [reversePsi, if_neg hi]
  by_cases h : i < levels m
  · exact le_trans (by norm_num) (reversePsi_bounds hβ h).1
  · simp [reversePsi, h]


theorem reverse_base (hn : 3 ≤ n) (hW : (n : ℝ) ^ 1000 ≤ W) : 2 ≤ W := by
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  exact hn₂.trans ((le_self_pow₀ (one_le_two.trans hn₂) (by decide)).trans hW)

theorem reverse_first (m : ℕ) (hn : 3 ≤ n) (hW : (n : ℝ) ^ 1000 ≤ W)
    (hβ : 0 ≤ β) : W ^ (-reversePsi m β (levels m - 1)) ≤ 1 / 2 := by
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hw₁ := one_le_two.trans (reverse_base hn hW)
  have hi : levels m - 1 < levels m := by have := levels_pos m; omega
  rw [rpow_neg (zero_le_one.trans hw₁), one_div]
  apply inv_anti₀ (by norm_num)
  calc
    2 ≤ (n : ℝ) := hn₂
    _ ≤ ((n : ℝ) ^ 1000) ^ (4 / 100 : ℝ) := by
      rw [← rpow_natCast_mul (Nat.cast_nonneg _)]
      exact self_le_rpow_of_one_le (one_le_two.trans hn₂) (by norm_num)
    _ ≤ W ^ (4 / 100 : ℝ) := rpow_le_rpow (by positivity) hW (by norm_num)
    _ ≤ _ := rpow_le_rpow_of_exponent_le hw₁ (reversePsi_bounds hβ hi).1

theorem reverse_terminal (hn : 3 ≤ n) (hmn : m ≤ n ^ 2) (hβ : 0 ≤ β) (hle : β ≤ m) :
    reversePsi m β (levels m - levels m) ≤ (n : ℝ) ^ 3 := by
  rw [Nat.sub_self]
  refine (reversePsi_bounds hβ (levels_pos m)).2.trans ((add_le_add_left hle 1).trans ?_)
  have h : m + 1 ≤ n ^ 3 := by
    rw [pow_succ]
    nlinarith only [hmn, Nat.mul_le_mul_left (n ^ 2) hn, Nat.le_self_pow (by decide : 2 ≠ 0) n, hn]
  exact_mod_cast h

/-- Moving one band earlier strictly shrinks the test radius by at least
a factor of four, including the transition from the last mesh point. -/
theorem testRadius_step (N : ℕ) (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2)
    (hs : n ^ 100 ≤ s) (hi : i + 1 < levels m) :
    testRadius N s m i ≤ testRadius N s m (i + 1) / 4 := by
  have hgap := stageNat_gap hn hm hmn hs hi
  have hend := stage_complement (i := i + 1 + 1) hn hm hmn hs hi
  have hR : 4 ≤ precisionBase N := by
    have hpow : 2 ≤ (N + 2) ^ 100 :=
      (by omega : 2 ≤ N + 2).trans (Nat.le_self_pow (by decide : 100 ≠ 0) _)
    exact (by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans (pow_le_pow_right₀ (by norm_num) hpow)
  have hR₁ := precisionBase_gt_one N
  have hR₀ := zero_lt_one.trans hR₁
  unfold testRadius
  rw [div_eq_mul_inv, ← _root_.mul_inv]
  apply inv_anti₀ (by positivity)
  refine (mul_le_mul_of_nonneg_left hR (by positivity)).trans ?_
  rw [← pow_succ]
  exact pow_le_pow_right₀ hR₁.le (by omega)

theorem reverse_decay (N : ℕ) (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2)
    (hs : n ^ 100 ≤ s) (i : ℕ) (hi : 1 ≤ i) (hiL : i + 1 ≤ levels m) :
    testRadius N s m (levels m - (i + 1)) ≤ testRadius N s m (levels m - i) / 4 := by
  have h := testRadius_step N hn hm hmn hs
    (show levels m - (i + 1) + 1 < levels m by omega)
  rwa [show levels m - (i + 1) + 1 = levels m - i by omega] at h

end SmoothedSDP.Lattice
