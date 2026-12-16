import SmoothedSDP.RationalInput
import Mathlib.Data.Nat.Size

/-!
# Binary lengths after adding the grid perturbation

We count a natural number with k binary digits using a unary length
(k ones and one terminating zero) and the k digits themselves. A rational
number has one sign bit and two such blocks for its reduced numerator
magnitude and denominator. Dense matrices include both triangular parts.
The result is a length bound for every realization of the grid.
-/

namespace SmoothedSDP
open Finset

variable {n m ℓ N : ℕ}

/-- One sign bit, two unary length terminators, and two copies of each
binary length for the unary prefix and binary digits. -/
def ratBinarySize (q : ℚ) : ℕ := 3 + 2 * q.num.natAbs.size + 2 * q.den.size

/-- An integer translation preserves the reduced denominator. The signed
numerator identity is also valid when the new numerator is zero. -/
theorem rat_add_digit (q : ℚ) (u : ℕ) :
    (q + u).den = q.den ∧ (q + u).num = q.num + (q.den : ℤ) * u := by
  refine ⟨Rat.add_natCast_den _ _, ?_⟩
  have hq := (div_eq_iff (by exact_mod_cast q.den_nz : (q.den : ℚ) ≠ 0)).mp q.num_div_den
  have hr := (q + (u : ℚ)).num_div_den
  rw [Rat.add_natCast_den, div_eq_iff (by exact_mod_cast q.den_nz : (q.den : ℚ) ≠ 0)] at hr
  apply Int.cast_injective (α := ℚ)
  rw [hr, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, hq, add_mul,
    mul_comm (u : ℚ)]

/-- The bit-length estimate for the unreduced numerator uses only the
triangle inequality. Cancellation can therefore only help. -/
theorem shifted_num_size (z : ℤ) (d : ℕ) {u : ℕ} (hu : u < 2 ^ ℓ) :
    (z + (d : ℤ) * u).natAbs.size ≤ max z.natAbs.size (d.size + ℓ) + 1 := by
  apply Nat.size_le.mpr
  apply lt_of_le_of_lt (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, pow_succ, mul_two]
  refine Nat.add_lt_add ((Nat.lt_size_self _).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _))) ?_
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  rw [pow_add]
  exact (Nat.mul_le_mul_right _ (Nat.lt_size_self d).le).trans_lt
    (Nat.mul_lt_mul_of_pos_left hu (by positivity))

/-- Per-entry length in the realized input. -/
theorem ratBinarySize_add_digit (q : ℚ) {u : ℕ} (hu : u < 2 ^ ℓ) :
    ratBinarySize (q + u) ≤ 2 * ratBinarySize q + 2 * ℓ := by
  obtain ⟨hd, hz⟩ := rat_add_digit q u
  unfold ratBinarySize
  rw [hd, hz]
  have h := shifted_num_size q.num q.den hu
  omega

/-- The magnitude bounds of `RationalInput` also propagate from arbitrary
positive-denominator representations, with no reduction step. -/
theorem BoundedRational.add_digit {x : ℝ} (hx : BoundedRational N x)
    {u : ℕ} (hu : u < 2 ^ ℓ) : BoundedRational (N + ℓ + 1) (x + u) := by
  obtain ⟨z, d, hd, hdN, hz, he⟩ := hx
  refine ⟨z + d * (u : ℤ), d, hd, hdN.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    ?_, ?_⟩
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg d), abs_of_nonneg (Int.natCast_nonneg u),
      pow_succ, mul_two]
    refine add_le_add (hz.trans (pow_le_pow_right₀ (by norm_num) (by omega))) ?_
    rw [pow_add]
    exact_mod_cast Nat.mul_le_mul hdN hu.le
  · rw [mul_add, he, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]

/-- Apply the magnitude bound to the real matrices used by the decision
tests, for every outcome of the independent grid. -/
theorem boundedRational_perturbed {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j k, BoundedRational N (A i j k)) (U : Perturbation n m ℓ) (i j k) :
    BoundedRational (N + ℓ + 1) (perturbed A U i j k) :=
  (hA i j k).add_digit (U i s(j,k)).isLt


/-- Realized coefficients before embedding rationals into the reals. -/
def perturbedRat (A : Fin m → Matrix (Fin n) (Fin n) ℚ)
    (U : Perturbation n m ℓ) (i : Fin m) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun j k => A i j k + ((U i s(j,k)).val : ℚ)

theorem cast_perturbedRat (A : Fin m → Matrix (Fin n) (Fin n) ℚ)
    (U : Perturbation n m ℓ) :
    (fun i => (perturbedRat A U i).map (Rat.cast : ℚ → ℝ)) =
      perturbed (fun i => (A i).map (Rat.cast : ℚ → ℝ)) U := by
  funext i
  ext j k
  simp only [perturbedRat, Matrix.map_apply, Matrix.of_apply, Rat.cast_add, Rat.cast_natCast]
  rfl

theorem perturbedRat_entry_size (A : Fin m → Matrix (Fin n) (Fin n) ℚ)
    (U : Perturbation n m ℓ) (i j k) :
    ratBinarySize (perturbedRat A U i j k) ≤ 2 * ratBinarySize (A i j k) + 2 * ℓ :=
  ratBinarySize_add_digit _ (U i s(j,k)).isLt

/-- Size of the m dense coefficient matrices, including both copies of
every off-diagonal entry. -/
def coefficientSize (A : Fin m → Matrix (Fin n) (Fin n) ℚ) : ℕ :=
  ∑ i, ∑ j, ∑ k, ratBinarySize (A i j k)

/-- Fixed data in dense format with the dimensions, constant matrix and
right-hand side included. -/
def denseSize (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ) : ℕ :=
  (2 * n.size + 1) + (2 * m.size + 1) + (∑ i, ∑ j, ratBinarySize (A₀ i j)) +
    (∑ i, ratBinarySize (b i)) + coefficientSize A

theorem perturbed_coefficientSize (A : Fin m → Matrix (Fin n) (Fin n) ℚ)
    (U : Perturbation n m ℓ) :
    coefficientSize (perturbedRat A U) ≤ 2 * coefficientSize A + 2 * m * n ^ 2 * ℓ := by
  unfold coefficientSize
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, (2 * ratBinarySize (A i j k) + 2 * ℓ) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
        perturbedRat_entry_size A U i j k
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
        ← Finset.mul_sum]
      ring

private theorem dense_random_bits (m n ℓ : ℕ) :
    2 * m * n ^ 2 * ℓ ≤ 4 * (m * n * (n + 1) / 2 * ℓ) := by
  obtain ⟨k,hk⟩ := Nat.even_mul_succ_self n
  have he : m * n * (n + 1) = m * k + m * k := by rw [mul_assoc, hk, mul_add]
  have hs : m * n ^ 2 ≤ m * n * (n + 1) := by
    rw [sq, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  rw [mul_assoc 2 m, ← mul_assoc 4 _ ℓ]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Appendix A's realized length bound with an explicit constant. The random
budget counts each independent upper-triangular digit exactly once. -/
theorem perturbed_denseSize (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (U : Perturbation n m ℓ) :
    denseSize A₀ b (perturbedRat A U) ≤
      4 * (denseSize A₀ b A + m * n * (n + 1) / 2 * ℓ) := by
  have h := perturbed_coefficientSize A U
  have hbits := dense_random_bits m n ℓ
  unfold denseSize
  omega

/-- The fixed data and the random independent upper-triangle coordinates. -/
def gridSize (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (ℓ : ℕ) : ℕ :=
  denseSize A₀ b A + m * n * (n + 1) / 2 * ℓ

/-- The actual real-valued input has a rational representative satisfying
both the local and global length estimates. -/
theorem perturbed_real_size (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (U : Perturbation n m ℓ) :
    ∃ A' : Fin m → Matrix (Fin n) (Fin n) ℚ,
      (fun i => (A' i).map (Rat.cast : ℚ → ℝ)) =
        perturbed (fun i => (A i).map (Rat.cast : ℚ → ℝ)) U ∧
      (∀ i j k, ratBinarySize (A' i j k) ≤ 2 * ratBinarySize (A i j k) + 2 * ℓ) ∧
      denseSize A₀ b A' ≤ 4 * gridSize A₀ b A ℓ :=
  ⟨perturbedRat A U, cast_perturbedRat A U, perturbedRat_entry_size A U,
    perturbed_denseSize A₀ b A U⟩

theorem BoundedRational.of_size {q : ℚ} (h : ratBinarySize q ≤ N) :
    BoundedRational N (q : ℝ) := by
  unfold ratBinarySize at h
  exact .of_rat q (Nat.size_le.mp (by omega : q.num.natAbs.size ≤ N)).le
    (Nat.size_le.mp (by omega : q.den.size ≤ N)).le

private theorem entry_le_sum {a : ℕ} (f : Fin a → ℕ) (i : Fin a) :
    f i ≤ ∑ j, f j :=
  single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)

/-- The same budget supplies the dimension and magnitude hypotheses for
the fixed rational input of the contact construction. -/
theorem gridSize_bounds (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hsize : gridSize A₀ b A ℓ ≤ N) :
    n ≤ N ∧ m ≤ N ∧ ℓ ≤ N ∧
      (∀ i j, BoundedRational N (A₀ i j : ℝ)) ∧
      (∀ i j k, BoundedRational N (A i j k : ℝ)) ∧
      (∀ i, BoundedRational N (b i : ℝ)) := by
  have hdim : n ≤ ∑ i, ∑ j, ratBinarySize (A₀ i j) := by
    have h := sum_le_sum (s := univ) (f := fun _ : Fin n => 1)
      (g := fun i => ∑ j, ratBinarySize (A₀ i j)) fun i _ =>
        le_trans (by unfold ratBinarySize; omega : 1 ≤ ratBinarySize (A₀ i i))
          (entry_le_sum (fun j => ratBinarySize (A₀ i j)) i)
    simpa using h
  have hlen : m ≤ ∑ i, ratBinarySize (b i) := by
    simpa using sum_le_sum (s := univ) (f := fun _ : Fin m => 1)
      (g := fun i => ratBinarySize (b i)) (fun i _ => by unfold ratBinarySize; omega)
  have hbits : ℓ ≤ m * n * (n + 1) / 2 * ℓ := by
    have hmn := Nat.mul_pos hm hn
    apply Nat.le_mul_of_pos_left
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      (le_trans (by omega) (Nat.le_mul_of_pos_left (n + 1) hmn))
  unfold gridSize denseSize coefficientSize at hsize
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · intro i j
    apply BoundedRational.of_size
    refine (entry_le_sum (fun a => ratBinarySize (A₀ i a)) j).trans ?_
    refine (entry_le_sum (fun a => ∑ c, ratBinarySize (A₀ a c)) i).trans ?_
    omega
  · intro i j k
    apply BoundedRational.of_size
    refine (entry_le_sum (fun a => ratBinarySize (A i j a)) k).trans ?_
    refine (entry_le_sum (fun a => ∑ c, ratBinarySize (A i a c)) j).trans ?_
    refine (entry_le_sum (fun a => ∑ c, ∑ d, ratBinarySize (A a c d)) i).trans ?_
    omega
  · intro i
    apply BoundedRational.of_size
    exact (entry_le_sum (fun j => ratBinarySize (b j)) i).trans (by omega)

end SmoothedSDP
