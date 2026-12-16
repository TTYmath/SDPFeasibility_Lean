import SmoothedSDP.XTail

/-!
# Error of the trailing approximation

Every discarded coefficient has a large pivot in at least one of its
two positions. The cost of returning to the original basis is at most
one power of the precision base.
-/

noncomputable section
namespace SmoothedSDP.Lattice.XPivot

open Matrix Finset Real Contact

variable {n N A s r : ℕ} {H Y : Matrix (Fin n) (Fin n) ℝ} {τ : Equiv.Perm (Fin n)}
  (P : XPivot H τ)

theorem tailY_error (hnN : n ≤ N) (hY : Y.IsSymm)
    (hf : sqrt (∑ i, ∑ j, (H * Y) i j ^ 2) ≤ (precisionBase N ^ (A - 3))⁻¹)
    (hs : 5 ≤ A - s)
    (hδ : ∀ i : Fin n, i.val < r → (precisionBase N ^ s)⁻¹ ≤ pivotValue H τ i)
    (a b : Fin n) : |Y a b - P.tailY Y r a b| ≤ (precisionBase N ^ (A - s - 5))⁻¹ := by
  let δ := (precisionBase N ^ (A - s - 4))⁻¹
  have hR := zero_lt_one.trans (precisionBase_gt_one N)
  have hδ' : 0 < δ := inv_pos.mpr (pow_pos hR _)
  have he (i j) : |(P.G Y - P.tailG Y r) i j| ≤ δ := by
    rw [Matrix.sub_apply, tailG, Matrix.of_apply]
    split
    · rw [sub_self, abs_zero]
      exact hδ'.le
    · rename_i hi
      rw [sub_zero]
      by_cases h : i.val < r
      · exact P.G_small hnN hf (show 4 ≤ A - s by omega) i j (hδ i h)
      rw [(P.G_symm hY).apply j i]
      exact P.G_small hnN hf (show 4 ≤ A - s by omega) j i (hδ j (by omega))
  have hdiff : Y - P.tailY Y r = P.U * (P.G Y - P.tailG Y r) * P.Uᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, P.reconstruct]
    rfl
  have h1 := mul_entry_le (C := (n:ℝ)) le_rfl (by positivity : (0:ℝ) ≤ 2^n) hδ'.le
    P.ubound he
  rw [← Matrix.sub_apply, hdiff]
  refine (mul_entry_le (C := (n:ℝ)) le_rfl
    (mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (by positivity : (0:ℝ) ≤ 2^n) hδ'.le))
    (by positivity : (0:ℝ) ≤ 2^n)
    h1 (V := P.Uᵀ) (fun i j => P.ubound j i) a b).trans ?_
  calc
    _ = ((n:ℝ)^2 * 2^(2*n))*δ := by rw [two_mul n, pow_add]; ring
    _ ≤ precisionBase N * δ := mul_le_mul_of_nonneg_right (pivot_factor_size hnN) hδ'.le
    _ = _ := by
      unfold δ
      rw [show A-s-4 = A-s-5+1 by omega, pow_succ, _root_.mul_inv_rev, ← mul_assoc,
        mul_inv_cancel₀ hR.ne', one_mul]

end SmoothedSDP.Lattice.XPivot
