import SmoothedSDP.SlackCostEncoding

/-!
# Specializing the weak-optimization size bound

These inequalities are for arbitrary realized rational input. They bound
the data lengths and an external polynomial charge in terms of the dense
input length and precision index, without postulating an algorithm.
-/

namespace SmoothedSDP
open Weak

variable {n m M : ℕ}

namespace Weak

theorem primalIndex_card (n m : ℕ) :
    Fintype.card (PrimalIndex n m) = n + (m * 2 + 1) := by
  simp [PrimalIndex]

theorem dualIndex_card (n m : ℕ) :
    Fintype.card (DualIndex n m) = n + (m + 1) * 2 := by
  simp [DualIndex]

private theorem charge_bound {J : Type} [Fintype J] (S : Slice (J × J) J)
    (hM : 2 ≤ M) (hJ : Fintype.card J ≤ M + 2 * (M + 1))
    (hb : S.bits ≤ M ^ 40) (hr : S.ratioBits ≤ 9 * M + 11) (h k : ℕ) :
    S.charge h k ≤ (M + k) ^ Lweak h := by
  let B := M + k
  have h2 : 2 ≤ B := by unfold B; omega
  have hB : 0 < B := by omega
  have hlen : S.bits ≤ B ^ 40 := hb.trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
  have hdim : Fintype.card (J × J) + Fintype.card J + S.ratioBits + k + 1 ≤ B ^ 40 := by
    rw [Fintype.card_prod]
    calc
      _ ≤ (B + 2 * (B + 1)) * (B + 2 * (B + 1)) + (B + 2 * (B + 1)) +
          (9 * B + 11) + B + 1 := by
        have hj' : Fintype.card J ≤ B + 2 * (B + 1) := by unfold B; omega
        have hr' : S.ratioBits ≤ 9 * B + 11 := by unfold B; omega
        have hk : k ≤ B := Nat.le_add_left _ _
        gcongr
      _ ≤ 2 ^ 8 * B ^ 2 := by nlinarith
      _ ≤ B ^ 8 * B ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 _)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right hB (by decide)
  have hbase : S.bits + Fintype.card (J × J) + Fintype.card J + S.ratioBits + k + 1 ≤ B ^ 48 := by
    calc
      _ ≤ B ^ 40 * 2 := by omega
      _ ≤ B ^ 40 * B ^ 8 := Nat.mul_le_mul_left _ (h2.trans (Nat.le_self_pow (by decide) _))
      _ = _ := by rw [← pow_add]
  have hc := (Nat.pow_le_pow_left hbase h).trans
    (show (B ^ 48) ^ h ≤ B ^ (48 * (h + 1)) by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hB (by omega))
  have hlen' := hlen.trans (Nat.pow_le_pow_right hB (show 40 ≤ 48 * (h + 1) by omega))
  rw [Slice.charge, Lweak, pow_succ]
  exact (Nat.add_le_add hlen' hc).trans
    (by rw [← mul_two]; exact Nat.mul_le_mul_left _ h2)

end Weak

variable (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
  (X : Fin m → Matrix (Fin n) (Fin n) ℚ) (hn : 1 ≤ n) (hm : 1 ≤ m)
include hn hm

theorem primalSlice_bits (f : PrimalFace m) :
    (primalSlice A₀ b X f).bits ≤ denseSize A₀ b X ^ 40 := by
  obtain ⟨hM, hn', hm', _⟩ := dense_bounds A₀ b X hn hm le_rfl
  exact makeSlice_bits _ _ _ _ _ hM (by rw [Fintype.card_fin]; omega)
    (by rw [primalIndex_card]; omega) (faceD_bounded A₀ b X hn hm le_rfl)
    (primal_center A₀ b X hn hm le_rfl f) (primal_entries A₀ b X hn hm le_rfl f)

theorem dualSlice_bits (f : DualFace m) :
    (dualSlice A₀ b X f).bits ≤ denseSize A₀ b X ^ 40 := by
  obtain ⟨hM, hn', hm', _⟩ := dense_bounds A₀ b X hn hm le_rfl
  exact makeSlice_bits _ _ _ _ _ hM (by rw [Fintype.card_option, Fintype.card_fin]; omega)
    (by rw [dualIndex_card]; omega) (faceD_bounded A₀ b X hn hm le_rfl)
    (dual_center A₀ b X hn hm le_rfl f) (dual_entries A₀ b X hn hm le_rfl f)

variable (hs : denseSize A₀ b X ≤ M)
include hs

/-- Objective recovery subtracts the optimum from the common offset 2D. -/
theorem faceOffset_bits : ratBinarySize (2 * faceD A₀ b X) ≤ 3 + 4 * (3 * M + 4) := by
  have h : BoundedRational (3 * M + 3) ((2 * faceD A₀ b X : ℚ) : ℝ) := by
    push_cast
    exact (BoundedRational.two.mul (faceD_bounded A₀ b X hn hm hs)).mono (by omega)
  exact h.bits

private theorem ratio_bits :
    ⌈Real.logb 2 (((5 * faceD A₀ b X ^ 3 : ℚ) : ℝ) / ((1 / 4 : ℚ) : ℝ))⌉₊ ≤
      9 * M + 11 := by
  obtain ⟨hD, hbound, _⟩ := faceD_dense A₀ b X hn hm hs
  have hp : 0 < (faceD A₀ b X : ℝ) := zero_lt_one.trans_le hD
  apply Nat.ceil_le.mpr
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
  calc
    _ = 20 * (faceD A₀ b X : ℝ) ^ 3 := by ring
    _ ≤ (2 : ℝ) ^ 5 * ((2 : ℝ) ^ (3 * M + 2)) ^ 3 :=
      mul_le_mul (by norm_num) (pow_le_pow_left₀ hp.le hbound _) (by positivity) (by positivity)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega

theorem primalSlice_ratioBits (f : PrimalFace m) :
    (primalSlice A₀ b X f).ratioBits ≤ 9 * M + 11 := ratio_bits A₀ b X hn hm hs

theorem dualSlice_ratioBits (f : DualFace m) :
    (dualSlice A₀ b X f).ratioBits ≤ 9 * M + 11 := ratio_bits A₀ b X hn hm hs

theorem primalSlice_charge (f : PrimalFace m) (h k : ℕ) :
    (primalSlice A₀ b X f).charge h k ≤ (M + k) ^ Lweak h := by
  obtain ⟨hM, hn', hm', _⟩ := dense_bounds A₀ b X hn hm hs
  exact Weak.charge_bound _ hM (by rw [primalIndex_card]; omega)
    ((primalSlice_bits A₀ b X hn hm f).trans (Nat.pow_le_pow_left hs _))
    (primalSlice_ratioBits A₀ b X hn hm hs f) h k

theorem dualSlice_charge (f : DualFace m) (h k : ℕ) :
    (dualSlice A₀ b X f).charge h k ≤ (M + k) ^ Lweak h := by
  obtain ⟨hM, hn', hm', _⟩ := dense_bounds A₀ b X hn hm hs
  exact Weak.charge_bound _ hM (by rw [dualIndex_card]; omega)
    ((dualSlice_bits A₀ b X hn hm f).trans (Nat.pow_le_pow_left hs _))
    (dualSlice_ratioBits A₀ b X hn hm hs f) h k

end SmoothedSDP
