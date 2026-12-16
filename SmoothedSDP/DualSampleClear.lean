import SmoothedSDP.DualSample

/-!
# Common denominator for the dual determinant grid

The product of the original denominators clears every grid point and
every perturbation. The corresponding numerator is an integer determinant.
-/

namespace SmoothedSDP
open Matrix Finset

variable {n m ℓ N : ℕ}

def dualDen (A₀ : Matrix (Fin n) (Fin n) ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ) : ℕ :=
  (∏ i, ∏ j, (A₀ i j).den) * ∏ l, ∏ i, ∏ j, (A l i j).den

theorem dualDen_pos (A₀ : Matrix (Fin n) (Fin n) ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ) : 0 < dualDen A₀ A :=
  Nat.mul_pos (prod_pos fun _ _ => prod_pos fun _ _ => Rat.den_pos _)
    (prod_pos fun _ _ => prod_pos fun _ _ => prod_pos fun _ _ => Rat.den_pos _)

theorem dualDen_le (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (hsize : gridSize A₀ b A ℓ ≤ N) :
    dualDen A₀ A ≤ 2 ^ N := by
  have h (q : ℚ) : q.den ≤ 2 ^ ratBinarySize q :=
    (Nat.lt_size_self q.den).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold ratBinarySize; omega))
  calc
    _ ≤ (∏ i, ∏ j, 2 ^ ratBinarySize (A₀ i j)) *
        ∏ l, ∏ i, ∏ j, 2 ^ ratBinarySize (A l i j) :=
      Nat.mul_le_mul (prod_le_prod' fun _ _ => prod_le_prod' fun _ _ => h _)
        (prod_le_prod' fun _ _ => prod_le_prod' fun _ _ => prod_le_prod' fun _ _ => h _)
    _ ≤ _ := by
      simp only [prod_pow_eq_pow_sum, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold gridSize denseSize coefficientSize at hsize
      omega

private theorem dualDen_dvd (A₀ : Matrix (Fin n) (Fin n) ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (U : Perturbation n m ℓ) :
    (∀ i j, (A₀ i j).den ∣ dualDen A₀ A) ∧
    (∀ l i j, (perturbedRat A U l i j).den ∣ dualDen A₀ A) := by
  constructor
  · intro i j
    exact (dvd_prod_of_mem (fun k => (A₀ i k).den) (mem_univ j)).trans
      ((dvd_prod_of_mem (fun r => ∏ k, (A₀ r k).den) (mem_univ i)).trans
        (dvd_mul_right _ _))
  · intro l i j
    simp only [perturbedRat, Matrix.of_apply, Rat.add_natCast_den]
    exact (dvd_prod_of_mem (fun k => (A l i k).den) (mem_univ j)).trans
      ((dvd_prod_of_mem (fun r => ∏ k, (A l r k).den) (mem_univ i)).trans
        ((dvd_prod_of_mem (fun a => ∏ r, ∏ k, (A a r k).den) (mem_univ l)).trans
          (dvd_mul_left _ _)))

/-- Clear the denominator by an exact integer quotient. -/
def dualInteger (D : ℕ) (q : ℚ) : ℤ := ((D / q.den : ℕ) : ℤ) * q.num

theorem dualInteger_cast (D : ℕ) (q : ℚ) (h : q.den ∣ D) :
    (dualInteger D q : ℚ) = (D : ℚ) * q := by
  have hq := (div_eq_iff (by exact_mod_cast q.den_nz : (q.den : ℚ) ≠ 0)).mp q.num_div_den
  rw [dualInteger, Int.cast_mul, Int.cast_natCast, hq, mul_left_comm, ← Nat.cast_mul,
    Nat.div_mul_cancel h, mul_comm]

/-- Integer matrix evaluated at the grid point, using only the denominator
of the fixed data. -/
def dualSampleInt (A₀ : Matrix (Fin n) (Fin n) ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (U : Perturbation n m ℓ)
    (y : Fin m → Fin (n + 1)) (z : Fin (n + 1)) : Matrix (Fin n) (Fin n) ℤ :=
  let D := dualDen A₀ A
  Matrix.of fun i j => (D : ℤ) * (if i = j then (z.val : ℤ) else 0) +
    (dualInteger D (A₀ i j) +
      ∑ l, ((y l).val : ℤ) * dualInteger D (perturbedRat A U l i j))

theorem dualSampleInt_cast (A₀ : Matrix (Fin n) (Fin n) ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (U : Perturbation n m ℓ)
    (y : Fin m → Fin (n + 1)) (z : Fin (n + 1)) :
    (dualSampleInt A₀ A U y z).map (Int.cast : ℤ → ℚ) =
      (dualDen A₀ A : ℚ) • dualSampleMatrix A₀ (perturbedRat A U) y z := by
  obtain ⟨h₀,hA⟩ := dualDen_dvd A₀ A U
  ext i j
  simp only [dualSampleInt, dualSampleMatrix, Matrix.scalar_apply, Matrix.diagonal_apply,
    Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast,
    dualInteger_cast _ _ (h₀ i j), fun l => dualInteger_cast _ _ (hA l i j),
    mul_add, Finset.mul_sum, mul_left_comm (dualDen A₀ A : ℚ)]
  split <;> simp

theorem dualSampleInt_det (A₀ : Matrix (Fin n) (Fin n) ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (U : Perturbation n m ℓ)
    (y : Fin m → Fin (n + 1)) (z : Fin (n + 1)) :
    ((dualSampleInt A₀ A U y z).det : ℚ) =
      ((dualDen A₀ A ^ n : ℕ) : ℚ) * dualSample A₀ (perturbedRat A U) y z := by
  rw [Int.cast_det, dualSampleInt_cast, Matrix.det_smul, Fintype.card_fin, Nat.cast_pow]
  rfl

end SmoothedSDP
