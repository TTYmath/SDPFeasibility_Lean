import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical bounds for the interval estimate

The width t = ⌈W^(14/100)⌉ is large enough to supply the required
integer translates and small enough relative to the original grid.
The second bound absorbs the factorial and the powers of the grid width
into the precision parameter R.
-/

namespace SmoothedSDP.Lattice

variable {W : ℝ} {n N H p : ℕ}

private theorem power_from_grid (hW : (n : ℝ) ^ 200 ≤ W) (k : ℕ) :
    (n : ℝ) ^ k ≤ W ^ ((k : ℝ) / 200) := by
  apply le_trans _ (Real.rpow_le_rpow (by positivity) hW (by positivity : 0 ≤ (k : ℝ) / 200))
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _),
    show (↑(200 : ℕ) : ℝ) * ((k : ℝ) / 200) = k by norm_num; ring, Real.rpow_natCast]

/-- Choice of the integer width, with both inequalities explicit. -/
theorem interval_width (hn : 2 ≤ n) (hp : p ≤ n ^ 2) (hW : (n : ℝ) ^ 200 ≤ W)
    (hH : W ^ (1 / 4 : ℝ) ≤ (H : ℝ)) :
    ∃ t : ℕ, 1 ≤ t ∧ 4 * p * ((p + 1) * (t + 1)) ≤ H ∧
      2 * (p : ℝ) * W ^ (9 / 100 : ℝ) ≤ (t : ℝ) := by
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by linarith only [hn₂]
  have hp' : (p : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast hp
  have hW₁ : 1 ≤ W := (one_le_pow₀ hn₁).trans hW
  have hW₀ : 0 < W := zero_lt_one.trans_le hW₁
  let t := ⌈W ^ (14 / 100 : ℝ)⌉₊
  have ht : W ^ (14 / 100 : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
  have ht₁ : 1 ≤ W ^ (14 / 100 : ℝ) := Real.one_le_rpow hW₁ (by norm_num)
  have ht₂ : (t : ℝ) + 1 ≤ 3 * W ^ (14 / 100 : ℝ) := by
    have h : (t : ℝ) < W ^ (14 / 100 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (zero_le_one.trans ht₁)
    linarith only [h, ht₁]
  refine ⟨t, Nat.ceil_pos.mpr (zero_lt_one.trans_le ht₁), ?_, ?_⟩
  · have hp₂ : (p : ℝ) + 1 ≤ 2 * (n : ℝ)^2 :=
      by linarith only [hp', one_le_pow₀ (n := 2) hn₁]
    have h24 : (24 : ℝ) ≤ (n : ℝ)^18 :=
      (by norm_num : (24 : ℝ) ≤ 2^18).trans (pow_le_pow_left₀ (by norm_num) hn₂ 18)
    have h22 : (n : ℝ)^22 ≤ W ^ (11 / 100 : ℝ) := by
      convert power_from_grid hW 22 using 1
      norm_num
    have hnat : 4 * (p : ℝ) * ((p + 1) * ((t : ℝ) + 1)) ≤ H := by
      calc
        _ ≤ 4 * (n : ℝ)^2 * (2 * (n : ℝ)^2 * (3 * W ^ (14 / 100 : ℝ))) := by gcongr
        _ = 24 * (n : ℝ)^4 * W ^ (14 / 100 : ℝ) := by ring
        _ ≤ (n : ℝ)^18 * (n : ℝ)^4 * W ^ (14 / 100 : ℝ) := by gcongr
        _ = (n : ℝ)^22 * W ^ (14 / 100 : ℝ) := by rw [← pow_add]
        _ ≤ W ^ (11 / 100 : ℝ) * W ^ (14 / 100 : ℝ) := by gcongr
        _ = W ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hW₀]; norm_num
        _ ≤ H := hH
    exact_mod_cast hnat
  · have h2 : (2 : ℝ) ≤ (n : ℝ)^8 :=
      (by norm_num : (2 : ℝ) ≤ 2^8).trans (pow_le_pow_left₀ (by norm_num) hn₂ 8)
    have h10 : (n : ℝ)^10 ≤ W ^ (5 / 100 : ℝ) := by
      convert power_from_grid hW 10 using 1
      norm_num
    calc
      _ ≤ (n : ℝ)^8 * (n : ℝ)^2 * W ^ (9 / 100 : ℝ) := by gcongr
      _ = (n : ℝ)^10 * W ^ (9 / 100 : ℝ) := by rw [← pow_add]
      _ ≤ W ^ (5 / 100 : ℝ) * W ^ (9 / 100 : ℝ) := by gcongr
      _ = W ^ (14 / 100 : ℝ) := by rw [← Real.rpow_add hW₀]; norm_num
      _ ≤ t := ht



private theorem precision_nat (hn : 2 ≤ n) (hnN : n ≤ N) (hp : p ≤ n ^ 2)
    (hH : H ≤ 2 ^ (N + 1)) :
    2 * p * p.factorial * H ^ p ≤ 2^((N + 2)^100) := by
  let B := (N + 2)^2
  have hB : 4 ≤ B := Nat.pow_le_pow_left (hn.trans (hnN.trans (Nat.le_add_right N 2))) 2
  have hNB : N + 1 ≤ B :=
    (show N + 1 ≤ N + 2 by omega).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hpB : p ≤ B := hp.trans (Nat.pow_le_pow_left (by omega) _)
  have hp' : p ≤ 2^B := hpB.trans Nat.lt_two_pow_self.le
  have h2 : 2 ≤ 2^B := (by omega : 2 ≤ B).trans Nat.lt_two_pow_self.le
  have hH' : H ≤ 2^B := hH.trans (Nat.pow_le_pow_right (by decide) hNB)
  have hpow : (2^B)^p ≤ (2^B)^B := Nat.pow_le_pow_right (by omega) hpB
  have hfac : p.factorial ≤ (2^B)^B :=
    (Nat.factorial_le_pow p).trans ((Nat.pow_le_pow_left hp' p).trans hpow)
  have hgrid : H ^ p ≤ (2^B)^B := (Nat.pow_le_pow_left hH' p).trans hpow
  have hBB : B ≤ B * B := Nat.le_mul_of_pos_right _ (by omega)
  have hexp : B + B + B * B + B * B ≤ (N + 2)^100 := by
    calc
      _ ≤ 4 * (B * B) := by omega
      _ ≤ B * (B * B) := Nat.mul_le_mul_right _ hB
      _ = B^3 := by ring
      _ = (N + 2)^6 := by unfold B; rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    _ ≤ 2^B * 2^B * (2^B)^B * (2^B)^B :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h2 hp') hfac) hgrid
    _ = 2^(B + B + B * B + B * B) := by rw [← pow_mul]; simp only [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp

/-- The Cramer-rule loss in the interval argument is bounded by R. -/
theorem interval_precision (hn : 2 ≤ n) (hnN : n ≤ N) (hp : p ≤ n ^ 2)
    (hW : W ≤ (2 : ℝ) ^ N) (hH : (H : ℝ) ≤ 2 * W) :
    2 * (p : ℝ) * (p.factorial : ℝ) * (H : ℝ) ^ p ≤ (2 : ℝ)^((N + 2)^100) := by
  have hH' : (H : ℝ) ≤ 2^(N + 1) := by
    rw [pow_succ, mul_comm]
    exact hH.trans (mul_le_mul_of_nonneg_left hW (by norm_num))
  exact_mod_cast precision_nat hn hnN hp (show H ≤ 2 ^ (N + 1) by exact_mod_cast hH')

end SmoothedSDP.Lattice

