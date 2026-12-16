import SmoothedSDP.ClassGeometry

/-!
# Separating the precision of each column

Multiplication by the inverse transpose on the right leaves a single
pivot on the left. Its lower bound is exactly the band's threshold.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Contact Real Scales
variable {n N A s : ℕ} {L M H S : Matrix (Fin n) (Fin n) ℝ}

theorem pivot_factor_size (hnN : n ≤ N) :
    (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * n) ≤ precisionBase N := by
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  calc
    _ ≤ ((2 : ℝ) ^ n) ^ 2 * 2 ^ (2 * n) := by gcongr
    _ = (2 : ℝ) ^ (n * 2 + 2 * n) := by rw [pow_add, pow_mul (2 : ℝ) n 2]
    _ ≤ _ := by
      have h : n * 2 + 2 * n ≤ (N+2)^2 := by nlinarith
      exact pow_le_pow_right₀ (by norm_num) (h.trans
        (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 100)))

theorem lift_scalar {R δ x : ℝ} (hR : 1 < R) (hs : 4 ≤ A - s)
    (hd : (R ^ s)⁻¹ ≤ δ) (hx : |x * δ| ≤ R * (R ^ (A - 3))⁻¹) :
    |x| ≤ (R ^ (A - s - 4))⁻¹ := by
  have hr := zero_lt_one.trans hR
  have hd' : 0 < δ := lt_of_lt_of_le (by positivity) hd
  apply le_of_mul_le_mul_right _ (show 0 < (R ^ s)⁻¹ by positivity)
  calc
    _ ≤ |x| * δ := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    _ = |x * δ| := by rw [abs_mul, abs_of_pos hd']
    _ ≤ _ := hx
    _ = (R ^ (A - s - 4))⁻¹ * (R ^ s)⁻¹ := by
      rw [show A - 3 = 1 + (A - s - 4) + s by omega, pow_add, pow_add, pow_one]
      field_simp

/-- The entry bound (44) holds at all positions in a retained column. -/
theorem pivot_lift {δ : Fin n → ℝ} (hnN : n ≤ N)
    (heq : H = L * diagonal δ * Lᵀ) (hML : M * L = 1)
    (hL : ∀ i j, |L i j| ≤ 1) (hM : ∀ i j, |M i j| ≤ (2 : ℝ) ^ n)
    (hf : sqrt (∑ i, ∑ j, (S * H) i j ^ 2) ≤ (precisionBase N ^ (A - 3))⁻¹)
    (hs : 4 ≤ A - s) (j l : Fin n) (hδ : (precisionBase N ^ s)⁻¹ ≤ δ l) :
    |(Lᵀ * S * L) j l| ≤ (precisionBase N ^ (A - s - 4))⁻¹ := by
  have hR := precisionBase_gt_one N
  have hR₀ := zero_lt_one.trans hR
  let b := (precisionBase N ^ (A - 3))⁻¹
  have hb : 0 < b := inv_pos.mpr (pow_pos hR₀ _)
  have hm : (Lᵀ * S * L) * diagonal δ = (Lᵀ * (S * H)) * Mᵀ := by
    have ht : Lᵀ * Mᵀ = 1 := by rw [← transpose_mul, hML, transpose_one]
    rw [heq]
    simp only [Matrix.mul_assoc,ht,Matrix.mul_one]
  have hfirst := mul_entry_le (C := (n : ℝ)) le_rfl zero_le_one hb.le
    (U := Lᵀ) (V := S * H) (fun i k => hL k i)
    (fun i k => (entry_le_frobenius _ i k).trans hf)
  apply lift_scalar hR hs hδ
  rw [← Matrix.mul_diagonal, hm]
  refine (mul_entry_le (C := (n : ℝ)) le_rfl
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_one hb.le))
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)
    hfirst (V := Mᵀ) (fun i k => hM k i) j l).trans ?_
  calc
    _ = ((n : ℝ)^2 * (2 : ℝ) ^ n) * b := by ring
    _ ≤ precisionBase N * b := by
      apply mul_le_mul_of_nonneg_right _ hb.le
      refine le_trans ?_ (pivot_factor_size hnN)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (by omega : n ≤ 2 * n)) (sq_nonneg _)

end SmoothedSDP.Lattice
