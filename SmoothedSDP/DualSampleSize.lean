import SmoothedSDP.DualSampleClear

/-!
# Bit lengths of the dual determinant samples

The same denominator works for the entire tensor grid. We bound the integer
entries after clearing denominators and apply the Leibniz formula to all
square minors. These are bounds on sizes of numbers only.
-/

namespace SmoothedSDP
open Matrix Finset

variable {n m ℓ N : ℕ}

private theorem dualInteger_bound {D T : ℕ} (hD : D ≤ 2 ^ N) (q : ℚ)
    (hq : BoundedRational T (q : ℝ)) :
    |dualInteger D q| ≤ (2 : ℤ) ^ (N + T) := by
  have hnum := ((boundedRational_cast_iff q).mp hq).1
  rw [dualInteger, abs_mul, abs_of_nonneg (Int.natCast_nonneg _),
    ← Int.natCast_natAbs, pow_add]
  exact_mod_cast Nat.mul_le_mul ((Nat.div_le_self D q.den).trans hD) hnum

theorem dualSampleInt_entry_bound (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hsize : gridSize A₀ b A ℓ ≤ N) (U : Perturbation n m ℓ)
    (y : Fin m → Fin (n + 1)) (z : Fin (n + 1)) (i j : Fin n) :
    |dualSampleInt A₀ A U y z i j| ≤ (2 : ℤ) ^ (5 * N + 3) := by
  obtain ⟨hnN, hmN, hℓ, h₀, hA, _⟩ := gridSize_bounds A₀ b A hn hm hsize
  have hD := dualDen_le A₀ b A hsize
  have hcoord (a : Fin (n + 1)) : |(a.val : ℤ)| ≤ (2 : ℤ) ^ N := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (Nat.le_of_lt_succ a.isLt).trans (hnN.trans Nat.lt_two_pow_self.le)
  have hscalar : |(dualDen A₀ A : ℤ) * (if i = j then (z.val : ℤ) else 0)| ≤
      (2 : ℤ) ^ (5 * N + 1) := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    have hz : |(if i = j then (z.val : ℤ) else 0)| ≤ (2 : ℤ) ^ N := by
      split
      · exact hcoord z
      · rw [abs_zero]; positivity
    refine (mul_le_mul (by exact_mod_cast hD : (dualDen A₀ A : ℤ) ≤ (2 : ℤ) ^ N)
      hz (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)
  have hfix : |dualInteger (dualDen A₀ A) (A₀ i j)| ≤ (2 : ℤ) ^ (5 * N + 1) :=
    (dualInteger_bound hD _ (h₀ i j)).trans (pow_le_pow_right₀ (by decide) (by omega))
  have hsum : |∑ l, ((y l).val : ℤ) * dualInteger (dualDen A₀ A) (perturbedRat A U l i j)| ≤
      (2 : ℤ) ^ (5 * N + 1) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin m, (2 : ℤ) ^ (4 * N + 1) := by
        refine sum_le_sum fun l _ => ?_
        have hc : BoundedRational (N + ℓ + 1) (perturbedRat A U l i j : ℝ) := by
          rw [perturbedRat, Matrix.of_apply, Rat.cast_add, Rat.cast_natCast]
          exact (hA l i j).add_digit (U l s(i,j)).isLt
        rw [abs_mul]
        refine (mul_le_mul (hcoord _) (dualInteger_bound hD _ hc) (abs_nonneg _)
          (by positivity)).trans ?_
        rw [← pow_add]
        exact pow_le_pow_right₀ (by decide) (by omega)
      _ ≤ _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hm' : (m : ℤ) ≤ (2 : ℤ) ^ N := by
          exact_mod_cast hmN.trans Nat.lt_two_pow_self.le
        refine (mul_le_mul_of_nonneg_right hm' (by positivity)).trans ?_
        rw [← pow_add, show N + (4 * N + 1) = 5 * N + 1 by omega]
  rw [dualSampleInt, Matrix.of_apply]
  refine (abs_add_le _ _).trans ((add_le_add hscalar
    ((abs_add_le _ _).trans (add_le_add hfix hsum))).trans ?_)
  rw [show 5 * N + 3 = 5 * N + 1 + 2 by omega, pow_add _ _ 2]
  have : 0 ≤ (2 : ℤ) ^ (5 * N + 1) := by positivity
  linarith

private theorem int_det_bound {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (hk : k ≤ N)
    (hM : ∀ i j, |M i j| ≤ (2 : ℤ) ^ (5 * N + 3)) :
    |M.det| ≤ (2 : ℤ) ^ ((6 * N + 3) * N) := by
  rw [Matrix.det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin k), ((2 : ℤ) ^ (5 * N + 3)) ^ k := by
      refine sum_le_sum fun σ _ => ?_
      have hs : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [abs_mul, Int.cast_id, hs, one_mul, abs_prod]
      refine (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hM (σ i) i)).trans ?_
      rw [prod_const, card_univ, Fintype.card_fin]
    _ = (k.factorial : ℤ) * ((2 : ℤ) ^ (5 * N + 3)) ^ k := by
      rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ _ := by
      have hk' : (k.factorial : ℤ) ≤ ((2 : ℤ) ^ N) ^ k := by
        exact_mod_cast (Nat.factorial_le_pow k).trans
          (Nat.pow_le_pow_left (hk.trans Nat.lt_two_pow_self.le) k)
      refine (mul_le_mul_of_nonneg_right hk' (by positivity)).trans ?_
      rw [← mul_pow, ← pow_add, ← pow_mul, show N + (5 * N + 3) = 6 * N + 3 by omega]
      exact pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left _ hk)


/-- Every minor of a cleared sample has polynomial bit length. -/
theorem dualSampleInt_minor_bound (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hsize : gridSize A₀ b A ℓ ≤ N) (U : Perturbation n m ℓ)
    (y : Fin m → Fin (n + 1)) (z : Fin (n + 1))
    {k : ℕ} (hk : k ≤ n) (r c : Fin k → Fin n) :
    |((dualSampleInt A₀ A U y z).submatrix r c).det| ≤ (2 : ℤ) ^ ((6 * N + 3) * N) :=
  int_det_bound _ (hk.trans (gridSize_bounds A₀ b A hn hm hsize).1)
    fun i j => dualSampleInt_entry_bound A₀ b A hn hm hsize U y z (r i) (c j)

/-- The denominator is independent of both the sample point and the
realization of the perturbation. The numerator bound allows cancellation. -/
theorem dualSample_cleared (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hsize : gridSize A₀ b A ℓ ≤ N) :
    0 < dualDen A₀ A ^ n ∧ dualDen A₀ A ^ n ≤ 2 ^ (N * N) ∧
    ∀ (U : Perturbation n m ℓ) (y : Fin m → Fin (n + 1)) (z : Fin (n + 1)),
      |(dualSampleInt A₀ A U y z).det| ≤ (2 : ℤ) ^ ((6 * N + 3) * N) ∧
      ((dualSampleInt A₀ A U y z).det : ℚ) =
        ((dualDen A₀ A ^ n : ℕ) : ℚ) * dualSample A₀ (perturbedRat A U) y z := by
  have hnN := (gridSize_bounds A₀ b A hn hm hsize).1
  refine ⟨pow_pos (dualDen_pos A₀ A) _, ?_, fun U y z => ⟨?_, dualSampleInt_det A₀ A U y z⟩⟩
  · refine (Nat.pow_le_pow_left (dualDen_le A₀ b A hsize) n).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hnN)
  · exact int_det_bound _ hnN (dualSampleInt_entry_bound A₀ b A hn hm hsize U y z)

/-- Quadratic length bound in the dense input and random-bit budget for a
single rational determinant sample in lowest terms. -/
theorem dualSample_size (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hsize : gridSize A₀ b A ℓ ≤ N) (U : Perturbation n m ℓ)
    (y : Fin m → Fin (n + 1)) (z : Fin (n + 1)) :
    ratBinarySize (dualSample A₀ (perturbedRat A U) y z) ≤
      3 + 4 * ((6 * N + 3) * N + 1) := by
  obtain ⟨hd, hD, h⟩ := dualSample_cleared A₀ b A hn hm hsize
  obtain ⟨hz, he⟩ := h U y z
  have hq : BoundedRational ((6 * N + 3) * N)
      (dualSample A₀ (perturbedRat A U) y z : ℝ) := by
    refine ⟨_, _, hd, hD.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (by omega))), hz, ?_⟩
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] using
      congrArg (Rat.cast : ℚ → ℝ) he.symm
  obtain ⟨hnum, hden⟩ := (boundedRational_cast_iff _).mp hq
  have hpow := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self ((6 * N + 3) * N))
  have h₁ := Nat.size_le.mpr (hnum.trans_lt hpow)
  have h₂ := Nat.size_le.mpr (hden.trans_lt hpow)
  unfold ratBinarySize
  omega

end SmoothedSDP
