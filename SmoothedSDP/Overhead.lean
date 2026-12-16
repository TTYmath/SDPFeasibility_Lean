import SmoothedSDP.PolynomialData

/-!
# The polynomial and exponential factors in the independent-row bound

After clearing denominators, the two degree budgets are 2D and 2C.
The factors involving M and D occur only E times per stage. All remaining
factors can be absorbed in an exponential with exponent proportional to JL².
-/

namespace SmoothedSDP.Multi

variable {M E J P D C n L b : ℕ}

theorem capacity_pos (hD : 1 ≤ D) (hP : 1 ≤ P) : 0 < capacity M E J P D C := by
  unfold capacity
  positivity

private theorem factor_capacity (M E J P D C : ℕ) :
    capacity M E J P D C =
      (3 * (M + 1) * D)^E * (3 * P * (3 * (C + 1))^2)^J := by
  rw [capacity, mul_pow (3 * (M + 1)), mul_pow (3 * P), pow_mul]
  ac_rfl

private theorem distinguished_factor (hn : 2 ≤ n) (hM : M ≤ n ^ b) (hD : D ≤ n ^ b) :
    3 * (M + 1) * (2 * D) ≤ n^(2 * b + 6) := by
  have hpow : 1 ≤ n ^ b := Nat.one_le_pow b n (by omega)
  have h6 : 12 ≤ n^6 := le_trans (by decide : 12 ≤ 2^6) (Nat.pow_le_pow_left hn 6)
  calc
    _ ≤ 3 * (2 * n ^ b) * (2 * n ^ b) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega)) (Nat.mul_le_mul_left 2 hD)
    _ = (n ^ b)^2 * 12 := by ring
    _ ≤ (n ^ b)^2 * n^6 := Nat.mul_le_mul_left _ h6
    _ = _ := by rw [pow_add, Nat.mul_comm 2 b, pow_mul]

private theorem ordinary_factor (hl : 1 ≤ L) (hb : 1 ≤ b)
    (hP : P ≤ (1 + L) ^ b) (hC : C ≤ b) :
    3 * (P : ℝ) * (3 * (2 * (C : ℝ) + 1))^2 ≤ Real.exp ((9 + 5 * (b : ℝ)) * L) := by
  have hl' : (1 : ℝ) ≤ L := by exact_mod_cast hl
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hc' : (C : ℝ) ≤ b := by exact_mod_cast hC
  have h3 : (3 : ℝ) ≤ Real.exp 3 := by linarith only [Real.add_one_le_exp 3]
  have hp' : (P : ℝ) ≤ Real.exp ((b : ℝ) * L) := by
    rw [Real.exp_nat_mul]
    have h : (P : ℝ) ≤ (1 + (L : ℝ)) ^ b := by exact_mod_cast hP
    exact h.trans (pow_le_pow_left₀ (by positivity)
      (by rw [add_comm]; exact Real.add_one_le_exp _) _)
  have hc : 2 * (C : ℝ) + 1 ≤ Real.exp (2 * (b : ℝ)) := by
    linarith only [hc', Real.add_one_le_exp (2 * (b : ℝ))]
  calc
    _ ≤ (Real.exp 3 * Real.exp ((b : ℝ) * L)) * (Real.exp 3 * Real.exp (2 * (b : ℝ)))^2 :=
      mul_le_mul (mul_le_mul h3 hp' (by positivity) (by positivity))
        (pow_le_pow_left₀ (by positivity)
          (mul_le_mul h3 hc (by positivity) (by positivity)) 2) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_monotone
      push_cast
      nlinarith only [hl', hb', mul_nonneg (by linarith : 0 ≤ (b : ℝ)) (sub_nonneg.mpr hl')]

/-- Explicit constants for the overhead of all L stages. -/
theorem capacity_bound (hn : 2 ≤ n) (hl : 1 ≤ L) (hb : 1 ≤ b)
    (hM : M ≤ n ^ b) (hP : P ≤ (1 + L) ^ b) (hD : D ≤ n ^ b) (hC : C ≤ b) :
    (capacity M E J P (2 * D) (2 * C) : ℝ)^L * Real.exp (12 * J * (L : ℝ)^2) ≤
      (n : ℝ)^((2 * b + 6) * E * L) *
        Real.exp ((21 + 5 * (b : ℝ)) * J * (L : ℝ)^2) := by
  have hfirst : 3 * ((M : ℝ) + 1) * (2 * D) ≤ (n : ℝ)^(2 * b + 6) := by
    exact_mod_cast distinguished_factor hn hM hD
  have hcap : (capacity M E J P (2 * D) (2 * C) : ℝ) ≤
      (n : ℝ)^((2 * b + 6) * E) * (Real.exp ((9 + 5 * (b : ℝ)) * L))^J := by
    rw [factor_capacity, pow_mul (n : ℝ)]
    push_cast
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hfirst E)
      (pow_le_pow_left₀ (by positivity) (ordinary_factor hl hb hP hC) J)
      (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcap L)
    (Real.exp_pos _).le).trans
  rw [mul_pow, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  push_cast
  exact le_of_eq (by ring_nf)

end SmoothedSDP.Multi

