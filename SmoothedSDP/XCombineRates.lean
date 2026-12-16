import SmoothedSDP.XRates

/-!
# Combining the two rates for a vector record

Use the bound on the number of triangular entries in the suffix to pay
for the exponential overhead of the two tests. The forward and reverse
savings bound the remaining power of the grid width.
-/

noncomputable section
namespace SmoothedSDP.Lattice

open Real Finset Multi

variable {n m e : ℕ} {W β B : ℝ}

private theorem x_overhead (J : ℕ) (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2)
    (he : 1 ≤ e) :
    overhead n 10 (e + 1) J (levels m) ≤ (n : ℝ) ^ (208 * e * m + 36352 * J) := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h1 : (2 * 10 + 6) * (e + 1) * levels m ≤ 208 * e * m := by
    calc
      _ ≤ (2 * 10 + 6) * (2 * e) * (4 * m) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (by omega)) (label_levels_le hm)
      _ = 208 * e * m := by ring
  have h2 : exp ((21 + 5 * (10 : ℕ)) * J * (levels m : ℝ) ^ 2) ≤
      (n : ℝ) ^ (36352 * J) := by
    rw [show (21 + 5 * ((10 : ℕ) : ℝ)) * J = ((71 * J : ℕ) : ℝ) by push_cast; ring,
      exp_nat_mul]
    refine (pow_le_pow_left₀ (exp_pos _).le (exp_levels_sq hm hmn) _).trans_eq ?_
    rw [← pow_mul, ← Nat.mul_assoc]
  rw [overhead, pow_add]
  exact mul_le_mul (pow_le_pow_right₀ hn₁ h1) h2 (exp_pos _).le (by positivity)

private theorem x_rate_bound (k : XShape n m)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (he : 1 ≤ e)
    (hW : 1 ≤ W) (hβ : 3 / 100 * (e : ℝ) ≤ β) (hle : β ≤ m) (hB : 200000 ≤ B) :
    2 * (k.rateV e W β * k.rateP e W β) ≤
      (n : ℝ) ^ (146000 * e * m) * W ^ (-β * m - 3 / 100 * m + (B - 1) * β * e) := by
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hβ₀ : 0 ≤ β := le_trans (by positivity) hβ
  have hW₀ := zero_lt_one.trans_le hW
  rw [XShape.rateV, XShape.rateP, mul_mul_mul_comm, ← mul_assoc, ← rpow_add hW₀]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · have hk : k.H ≤ 3 * m := k.small
    have hme : m ≤ e * m := Nat.le_mul_of_pos_left m he
    calc
      _ ≤ (n : ℝ) * ((n : ℝ) ^ (208 * e * m + 36352 * k.H) *
          (n : ℝ) ^ (208 * e * m + 36352 * (m - e))) :=
        mul_le_mul hn₂ (mul_le_mul (x_overhead _ hn hm hmn he) (x_overhead _ hn hm hmn he)
          (by unfold overhead; positivity) (by positivity)) (by unfold overhead; positivity)
          (by positivity)
      _ ≤ _ := by
        rw [← pow_add, ← pow_succ']
        apply pow_le_pow_right₀ (one_le_two.trans hn₂)
        simp only [Nat.mul_assoc]
        omega
  · apply rpow_le_rpow_of_exponent_le hW
    have hgain := k.savings e hm hβ₀ hle
    have hloss := Savings.overhead he hβ
    have hconst := mul_le_mul_of_nonneg_right (by linarith only [hB] : 206 ≤ B - 1)
      (mul_nonneg hβ₀ (Nat.cast_nonneg (α := ℝ) e))
    linarith only [hgain, hloss, hconst, Nat.cast_nonneg (α := ℝ) m]

theorem sum_x_rates (I : Finset (XShape n m)) (hI : I.card ≤ n ^ (20 * m))
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (he : 1 ≤ e)
    (hW : 1 ≤ W) (hβ : 3 / 100 * (e : ℝ) ≤ β) (hle : β ≤ m) (hB : 200000 ≤ B) :
    (∑ k ∈ I, 2 * (k.rateV e W β * k.rateP e W β)) ≤
      (n : ℝ) ^ ((B - 18) * e * m) * W ^ (-β * m - 3 / 100 * m + (B - 1) * β * e) := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hW₀ := zero_lt_one.trans_le hW
  have hi : (I.card : ℝ) ≤ (n : ℝ) ^ (20 * m) := by exact_mod_cast hI
  refine le_trans (sum_le_sum (s := I) fun k _ => x_rate_bound k hn hm hmn he hW hβ hle hB) ?_
  rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_right hi (by positivity)).trans ?_
  rw [← pow_add, ← rpow_natCast]
  apply rpow_le_rpow_of_exponent_le hn₁
  push_cast
  have hme : (m : ℝ) ≤ (e : ℝ) * m := by exact_mod_cast Nat.le_mul_of_pos_left m he
  have hc := mul_le_mul_of_nonneg_right hB
    (show 0 ≤ (e : ℝ) * m by positivity)
  linarith only [hme, hc, Nat.cast_nonneg (α := ℝ) m]

end SmoothedSDP.Lattice
