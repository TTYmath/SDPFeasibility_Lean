import SmoothedSDP.VectorSplit
import SmoothedSDP.InputBounds

/-!
# Entry bounds on the enlarged and second grids

The estimates hold at every draw, independently of whether the pair
represents an original perturbation.
-/

namespace SmoothedSDP.Lattice
open Matrix

variable {n m r N ℓ : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}

private theorem enlarged_budget (N : ℕ) : 4 * (2 : ℝ) ^ N ≤ inputBudget N := by
  rw [show 4 * (2 : ℝ) ^ N = 2 ^ (N + 2) by rw [pow_add]; ring]
  exact pow_le_pow_right₀ one_le_two (Nat.le_self_pow (by decide) _)

theorem firstRows_entry_bound (hℓ : ℓ ≤ N)
    (hf : ∀ l i j, |A l i j| ≤ (2 : ℝ) ^ N)
    (V : FirstDraw n m (2 ^ ℓ)) (l : Fin m) (i j : Fin n) :
    |(A l + firstRows V l) i j| ≤ inputBudget N := by
  let H := 2 ^ ℓ
  let a := ⌈Real.sqrt H⌉₊
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast (one_le_pow₀ (n := ℓ) (one_le_two : 1 ≤ (2:ℕ)))
  have ha : a ≤ H := Nat.ceil_le.mpr
    (Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hH, le_self_pow₀ hH (by decide)⟩)
  have hu : (H : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hℓ
  have ha' : (a : ℝ) ≤ 2 ^ N := (Nat.cast_le.mpr ha).trans hu
  have hz : ((V (l, s(i,j))).val : ℝ) ≤ (H : ℝ) + 2 * a := by
    exact_mod_cast (V (l, s(i,j))).isLt.le
  have he : firstRows V l i j = ((V (l, s(i,j))).val : ℝ) - a := by
    simp only [firstRows, Grid.gridRows, Grid.fromEntries, Matrix.of_apply, Int.cast_sub,
      Int.cast_natCast]
    rfl
  rw [Matrix.add_apply, he]
  refine (abs_add_le _ _).trans (le_trans ?_ (enlarged_budget N))
  have hd : |((V (l, s(i,j))).val : ℝ) - a| ≤ 2 * (2 : ℝ) ^ N :=
    abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (V (l, s(i,j))).val], by linarith⟩
  linarith only [hf l i j, hd, show 0 < (2 : ℝ) ^ N by positivity]

theorem vectorRows_entry_bound (hℓ : ℓ ≤ N) (P : VectorDraw n r (2 ^ ℓ))
    (l : Fin r) (i j : Fin n) : |vectorRows P l i j| ≤ inputBudget N := by
  have h : (secondWidth (2 ^ ℓ) : ℝ) ≤ 2 ^ ℓ := by
    refine (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans ?_
    push_cast
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ (n := ℓ) (one_le_two : 1 ≤ (2 : ℝ))) (by norm_num : (30 : ℝ) / 100 ≤ 1)
  rw [vectorRows_apply, abs_of_nonneg (Nat.cast_nonneg _)]
  refine (Nat.cast_le.mpr (P l (Fintype.equivFin _ s(i,j))).isLt.le).trans (h.trans ?_)
  exact pow_le_pow_right₀ one_le_two ((hℓ.trans (Nat.le_add_right N 2)).trans
    (Nat.le_self_pow (by decide) _))

end SmoothedSDP.Lattice
