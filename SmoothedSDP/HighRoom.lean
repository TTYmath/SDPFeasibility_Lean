import SmoothedSDP.HighCount

/-!
# Numerical bounds for the translation scales

One polynomial scale works for the pivots and the spanning vectors on
both sides. The product estimates account separately for the number
of rounded coefficients and for all later translations.
-/

noncomputable section
namespace SmoothedSDP.Translation

open Real

structure Room (p : ℕ) (H M : ℝ) : Prop where
  pos : 0 < p
  large : 32 ≤ H
  scale : 1 ≤ M
  width : (p : ℝ) * 4 < H
  grid : (p : ℝ) + 2 ≤ H
  pivot : 100 * ((p : ℝ) + 1) ^ 5 ≤ M
  span : 9 * (p : ℝ) ^ 2 ≤ M
  short : 2 * (p : ℝ) * (1 + M * H ^ 3) ≤ H ^ 4

variable {n p d W : ℕ}

theorem room_root (hw : (n : ℝ) ^ 10000 ≤ (W : ℝ)) :
    (n : ℝ) ^ 100 ≤ rootW W := by
  refine le_trans ?_ (rpow_le_rpow (by positivity) hw (by norm_num : (0 : ℝ) ≤ 1 / 100))
  rw [← rpow_natCast_mul (Nat.cast_nonneg _), ← rpow_natCast]
  norm_num

private theorem room_dim (hn : 3 ≤ n) (hpn : p ≤ n ^ 2) :
    (p : ℝ) + 1 ≤ (n : ℝ) ^ 3 := by
  have h : p + 1 ≤ n ^ 3 := by
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left (n ^ 2) hn]
  exact_mod_cast h

theorem room_size (hn : 3 ≤ n) (hp : 0 < p) (hpn : p ≤ n ^ 2)
    (hw : (n : ℝ) ^ 10000 ≤ (W : ℝ)) : Room p (rootW W) ((n : ℝ) ^ 20) := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p from hp)
  have hpn' : (p : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hpn
  have h9 : (9 : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast (Nat.pow_le_pow_left hn 2)
  have hbase : (n : ℝ) ^ 4 ≤ rootW W :=
    (pow_le_pow_right₀ hn₁ (by decide : 4 ≤ 100)).trans (room_root hw)
  have h32 : 32 ≤ rootW W := by
    refine le_trans ?_ hbase
    exact_mod_cast ((by decide : 32 ≤ 3 ^ 4).trans (Nat.pow_le_pow_left hn 4))
  have hwidth : (p : ℝ) * 4 < rootW W := by
    refine lt_of_lt_of_le ?_ hbase
    calc
      _ < (p : ℝ) * (n : ℝ) ^ 2 := mul_lt_mul_of_pos_left
        (by linarith only [h9]) (zero_lt_one.trans_le hp₁)
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hpn' (by positivity)
      _ = _ := by ring
  have hM : 1 ≤ (n : ℝ) ^ 20 := one_le_pow₀ hn₁
  refine ⟨hp, h32, hM, hwidth, by linarith only [hp₁, hwidth], ?_, ?_, ?_⟩
  · have h100 : (100 : ℝ) ≤ (n : ℝ) ^ 5 := by
      exact_mod_cast ((by decide : 100 ≤ 3 ^ 5).trans (Nat.pow_le_pow_left hn 5))
    exact (mul_le_mul h100 (pow_le_pow_left₀ (by positivity) (room_dim hn hpn) 5)
      (by positivity) (by positivity)).trans_eq (by ring)
  · calc
      _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2) ^ 2 := mul_le_mul h9
        (pow_le_pow_left₀ (by positivity) hpn' _) (by positivity) (by positivity)
      _ = (n : ℝ) ^ 6 := by ring
      _ ≤ _ := pow_le_pow_right₀ hn₁ (by decide)
  · have hH : 1 ≤ rootW W := by linarith only [h32]
    have hMH := one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hH (n := 3))
    have hsmall : 4 * (p : ℝ) * (n : ℝ) ^ 20 ≤ rootW W := by
      calc
        _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 * (n : ℝ) ^ 20 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [h9]) hpn'
            (by positivity) (by positivity)) (by positivity)
        _ = (n : ℝ) ^ 24 := by ring
        _ ≤ (n : ℝ) ^ 100 := pow_le_pow_right₀ hn₁ (by decide)
        _ ≤ _ := room_root hw
    calc
      _ ≤ 2 * (p : ℝ) * (2 * ((n : ℝ) ^ 20 * rootW W ^ 3)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hMH]) (by positivity)
      _ = 4 * (p : ℝ) * (n : ℝ) ^ 20 * rootW W ^ 3 := by ring
      _ ≤ rootW W * rootW W ^ 3 := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := by ring

theorem room_product (hn : 3 ≤ n) (hpn : p ≤ n ^ 2) (hdn : d ≤ n ^ 2)
    (hw : (n : ℝ) ^ 10000 ≤ (W : ℝ)) :
    (p : ℝ) * d * ((n : ℝ) ^ 20) ^ 2 ≤ rootW W ∧
      (n : ℝ) ^ 2 * (10 * ((n : ℝ) ^ 20) ^ 2) * ((d : ℝ) + 1) ≤ rootW W := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : (p : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hpn
  have hd : (d : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hdn
  have ht : (10 : ℝ) ≤ (n : ℝ) ^ 3 := by
    exact_mod_cast ((by decide : 10 ≤ 3 ^ 3).trans (Nat.pow_le_pow_left hn 3))
  constructor
  · calc
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 20) ^ 2 := by gcongr
      _ = (n : ℝ) ^ 44 := by ring
      _ ≤ (n : ℝ) ^ 100 := pow_le_pow_right₀ hn₁ (by decide)
      _ ≤ _ := room_root hw
  · have hd' := room_dim hn hdn
    calc
      _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 3 * ((n : ℝ) ^ 20) ^ 2) * (n : ℝ) ^ 3 := by gcongr
      _ = (n : ℝ) ^ 48 := by ring
      _ ≤ (n : ℝ) ^ 100 := pow_le_pow_right₀ hn₁ (by decide)
      _ ≤ _ := room_root hw

end SmoothedSDP.Translation
