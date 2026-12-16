import SmoothedSDP.DyadicCount
import SmoothedSDP.LabelBox

/-!
# Counting integer matrices used to encode the labels

The selected square minor inherits the product bound on row lengths.
Counting its dyadic length choices and the entries for each choice
therefore yields a finite list independent of the original matrix.
-/

namespace SmoothedSDP.Lattice
open Matrix Finset Real
variable {e n m : ℕ} {D W ξ : ℝ}

private theorem dyadic_choices {T : ℝ} (hT : 1 ≤ T) :
    ((⌈logb 2 T⌉₊ + 1 : ℕ) : ℝ) ≤ 2 * T := by
  calc
    _ ≤ (2 : ℝ) ^ ⌈logb 2 T⌉₊ := by
      exact_mod_cast (show ⌈logb 2 T⌉₊ + 1 ≤ 2 ^ ⌈logb 2 T⌉₊ from Nat.lt_two_pow_self)
    _ ≤ (2 : ℝ) ^ (logb 2 T + 1) := by
      rw [← Real.rpow_natCast]
      exact rpow_le_rpow_of_exponent_le (by norm_num)
        (Nat.ceil_lt_add_one (logb_nonneg (by norm_num : (1 : ℝ) < 2) hT)).le
    _ = 2 * T := by
      rw [rpow_add (by norm_num : (0 : ℝ) < 2),
        rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le hT), rpow_one, mul_comm]

/-- Count the square integer matrices with the required product of row lengths. -/
theorem count_keys (e : ℕ) (hn : 2 ≤ n) (hD : 1 ≤ D) :
    ∃ S : Finset (Matrix (Fin e) (Fin e) ℤ),
      (S.card : ℝ) ≤ (n : ℝ) ^ (18 * e * e) * D ^ (2 * e) ∧
      ∀ K, (∀ i, 1 ≤ rowLength (K i)) →
        (∏ i, rowLength (K i)) ≤ (n : ℝ) ^ (7 * e) * D → K ∈ S := by
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let T := (n : ℝ) ^ (7 * e) * D
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hD
  obtain ⟨S, hc, hs⟩ := count_bases (e := e) (m := e) hT
  refine ⟨S, hc.trans ?_, hs⟩
  by_cases he : e = 0
  · simp [he]
  rw [← mul_pow, pow_mul (n : ℝ) (18 * e) e, pow_mul D 2 e, ← mul_pow]
  have ht : 0 < T := zero_lt_one.trans_le hT
  apply pow_le_pow_left₀ (by positivity)
  have h₁ : (2 : ℝ) ≤ 2 ^ e := le_self_pow₀ (by norm_num) he
  have h₂ : (12 : ℝ) ≤ (n : ℝ) ^ 4 := (by norm_num : (12 : ℝ) ≤ 2 ^ 4).trans
    (pow_le_pow_left₀ (by norm_num) hn₂ 4)
  calc
    _ ≤ (2 ^ e * T) * (6 ^ e * T) := mul_le_mul_of_nonneg_right
      ((dyadic_choices hT).trans (mul_le_mul_of_nonneg_right h₁ ht.le)) (by positivity)
    _ = 12 ^ e * T ^ 2 := by rw [mul_mul_mul_comm, ← mul_pow, ← sq]; norm_num
    _ ≤ ((n : ℝ) ^ 4) ^ e * T ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h₂ e) (sq_nonneg _)
    _ = _ := by
      unfold T
      rw [mul_pow, ← mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
      ring_nf

/-- Grid form of the count when the dimension is at most `m` and the
height is at most `W ^ (ξ * m)`. -/
theorem count_keys_grid (hn : 2 ≤ n) (he : e ≤ m) (hD : 1 ≤ D) (hW : 0 < W)
    (hd : D ≤ W ^ (ξ * (m : ℝ))) :
    ∃ S : Finset (Matrix (Fin e) (Fin e) ℤ),
      (S.card : ℝ) ≤ (n : ℝ) ^ (18 * e * m) * W ^ (2 * (e : ℝ) * ξ * m) ∧
      ∀ K, (∀ i, 1 ≤ rowLength (K i)) →
        (∏ i, rowLength (K i)) ≤ (n : ℝ) ^ (7 * e) * D → K ∈ S := by
  obtain ⟨S, hc, hs⟩ := count_keys e hn hD
  refine ⟨S, hc.trans ?_, hs⟩
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [show 2 * (e : ℝ) * ξ * m = ξ * m * ((2 * e : ℕ) : ℝ) by push_cast; ring,
    rpow_mul_natCast hW.le]
  exact mul_le_mul (pow_le_pow_right₀ hn₁ (Nat.mul_le_mul_left _ he))
    (pow_le_pow_left₀ (zero_le_one.trans hD) hd _) (by positivity) (by positivity)

end SmoothedSDP.Lattice
