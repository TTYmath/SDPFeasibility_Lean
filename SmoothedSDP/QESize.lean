import SmoothedSDP.QETable

/-!
# Bit lengths during the construction of the dual table

All length bounds use the dense rational input itself. The interpolation
estimates apply to every subset of the layers and every partial sum of
sample contributions, independently of the ordering used to stream them.
-/

noncomputable section
namespace SmoothedSDP.QE
open Finset DualGrid

variable {n m M : ℕ}

theorem signed_size {z : ℤ} {a t : ℕ} (hz : |z| ≤ (2 : ℤ) ^ a) (ht : a + 2 ≤ t) :
    z.natAbs.size + 1 ≤ t := by
  rw [← Int.natCast_natAbs] at hz
  have hx : z.natAbs < 2 ^ (a + 1) :=
    lt_of_le_of_lt (by exact_mod_cast hz) (Nat.pow_lt_pow_right (by decide) (by omega))
  exact (Nat.succ_le_succ (Nat.size_le.mpr hx)).trans ht

theorem factorial_bound (hn : n ≤ M) : n.factorial ≤ 2 ^ (M ^ 2) := by
  rw [sq, pow_mul]
  exact (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (hn.trans
    Nat.lt_two_pow_self.le) _).trans (Nat.pow_le_pow_right (by positivity) hn))

theorem point_count (hn : n ≤ M) :
    Fintype.card (Point n m) ≤ 2 ^ (M * (m + 1)) := by
  rw [sample_count, pow_mul]
  have h : n + 1 ≤ 2 ^ M := Nat.succ_le_of_lt (lt_of_le_of_lt hn Nat.lt_two_pow_self)
  exact Nat.pow_le_pow_left h _

private theorem table_exponent (hn : n ≤ M) (hm : m ≤ M) :
    n * (m + 1) + (6 * M + 3) * M + (n ^ 2 + n) * n * (m + 1) + 2 ≤ coeffBits M := by
  calc
    _ ≤ M * (M + 1) + (6 * M + 3) * M + (M ^ 2 + M) * M * (M + 1) + 2 := by gcongr
    _ = coeffBits M := by unfold coeffBits; ring

theorem cell_size (hn : n ≤ M) (hm : m ≤ M) (y : Point n m) {S : Finset (Layer n m)}
    (hS : S ⊆ layers y) (a : Fin (m + 1) →₀ ℕ) :
    (cell y S a).natAbs.size + 1 ≤ coeffBits M := by
  refine signed_size (cell_bound y S a) (le_trans ?_ (table_exponent hn hm))
  have h := card_le_card hS
  rw [layer_count, mul_comm (m + 1)] at h
  have := Nat.mul_le_mul_left (n ^ 2 + n) h
  rw [← mul_assoc] at this
  omega

variable (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (X : RatTuple n m)

theorem matrixAt_size (hn : 1 ≤ n) (hm : 1 ≤ m) (y : Point n m) (i j : Fin n) :
    (matrixAt A₀ X y i j).natAbs.size + 1 ≤ coeffBits (denseSize A₀ b X) := by
  have hM := hn.trans (dims A₀ b X hn hm).1
  have hh := dualSampleInt_entry_bound A₀ b X hn hm
    (show gridSize A₀ b X 0 ≤ denseSize A₀ b X by simp [gridSize])
  refine signed_size (hh _ _ _ _ _) ?_
  have ht := Nat.pow_le_pow_right hM (by decide : 1 ≤ 2)
  rw [pow_one] at ht
  unfold coeffBits
  omega

theorem determinant_bound (hn : 1 ≤ n) (hm : 1 ≤ m) (y : Point n m) :
    |(matrixAt A₀ X y).det| ≤ (2 : ℤ) ^ ((6 * denseSize A₀ b X + 3) * denseSize A₀ b X) :=
  ((dualSample_cleared A₀ b X hn hm
    (show gridSize A₀ b X 0 ≤ denseSize A₀ b X by simp [gridSize])).2.2 _ _ _).1

theorem accumulate_size (hn : 1 ≤ n) (hm : 1 ≤ m) (S : Finset (Point n m))
    (a : Fin (m + 1) →₀ ℕ) :
    (accumulate A₀ X S a).natAbs.size + 1 ≤ coeffBits (denseSize A₀ b X) := by
  let N := denseSize A₀ b X
  obtain ⟨hnN,hmN⟩ := dims A₀ b X hn hm
  refine signed_size ?_ (table_exponent hnN hmN)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ S, (2 : ℤ) ^ ((6 * N + 3) * N) * 2 ^ ((n ^ 2 + n) * n * (m + 1)) := by
      refine sum_le_sum fun y _ => ?_
      rw [abs_mul, cell_last]
      exact mul_le_mul (determinant_bound A₀ b X hn hm y) (weight_bound _ _)
        (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, pow_add (2 : ℤ), pow_add (2 : ℤ) (n * (m + 1)),
        mul_assoc ((2 : ℤ) ^ _)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (card_le_univ S).trans (point_count le_rfl)

/-- Partial dot products when forming a sampled matrix, before adding
the constant term and the scalar diagonal. -/
theorem dot_bound (hn : 1 ≤ n) (hm : 1 ≤ m) (y : Point n m)
    (i j : Fin n) (S : Finset (Fin m)) :
    |∑ l ∈ S, ((y l.succ).val : ℤ) * dualInteger (dualDen A₀ X) (X l i j)| ≤
      (2 : ℤ) ^ (4 * denseSize A₀ b X) := by
  let N := denseSize A₀ b X
  have hs : gridSize A₀ b X 0 ≤ N := by simp [N, gridSize]
  obtain ⟨hnN, hmN, _, _, hX, _⟩ := gridSize_bounds A₀ b X hn hm hs
  have hd := dualDen_le A₀ b X hs
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ S, (2 : ℤ) ^ N * (2 ^ N * 2 ^ N) := by
      refine sum_le_sum fun l _ => ?_
      rw [abs_mul, dualInteger, abs_mul, abs_of_nonneg (Int.natCast_nonneg _),
        abs_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_natAbs]
      have hx := ((boundedRational_cast_iff _).mp (hX l i j)).1
      have hy := ((Nat.le_of_lt_succ (y l.succ).isLt).trans hnN).trans Nat.lt_two_pow_self.le
      exact_mod_cast Nat.mul_le_mul hy
        (Nat.mul_le_mul ((Nat.div_le_self _ _).trans hd) hx)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, show 4 * denseSize A₀ b X = N + (N + (N + N)) by
        unfold N; ring, pow_add, pow_add, pow_add]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have ht : S.card ≤ m := by simpa using card_le_univ S
      exact_mod_cast (ht.trans hmN).trans Nat.lt_two_pow_self.le

end SmoothedSDP.QE
