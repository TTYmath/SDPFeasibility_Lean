import SmoothedSDP.DualGridDen
import SmoothedSDP.DualSampleSize

/-!
# Binary length of the integer dual inequalities

Multiplication by one cleared interpolation factor increases a uniform
coefficient bound by at most n! times (n+1). Iterating over the tensor
product and summing the sampled determinant contributions bounds every
coefficient, including those before cancellation.
-/

noncomputable section
namespace SmoothedSDP.DualGrid
open Finset MvPolynomial

variable {σ ι : Type} {n m ℓ N : ℕ}

/-- Effect of multiplying an arbitrary integer polynomial by P. -/
private def Multiplier (P : MvPolynomial σ ℤ) (M : ℤ) : Prop :=
  ∀ (Q : MvPolynomial σ ℤ) (B : ℤ), 0 ≤ B → (∀ a, |coeff a Q| ≤ B) →
    ∀ a, |coeff a (P * Q)| ≤ M * B

private theorem product_bound {M : ℤ} (hM : 0 ≤ M) (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, Multiplier (f i) M) :
    Multiplier (∏ i ∈ s, f i) (M ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro Q B _ hQ a
    simpa only [prod_empty, card_empty, pow_zero, one_mul] using hQ a
  | @insert i s hi ih =>
    intro Q B hB hQ a
    rw [prod_insert hi, card_insert_of_notMem hi, mul_assoc, pow_succ', mul_assoc]
    exact hf i (mem_insert_self _ _) _ _ (mul_nonneg (pow_nonneg hM _) hB)
      (ih (fun j hj => hf j (mem_insert_of_mem hj)) Q B hB hQ) a

private theorem linear_bound (i : σ) (u v : Fin (n + 1)) :
    Multiplier (C ((n.factorial : ℤ) / (u.val - v.val : ℤ)) * (X i - C (v.val : ℤ)))
      ((n.factorial : ℤ) * (n + 1)) := by
  classical
  intro Q B hB hQ a
  have hdiv : |(n.factorial : ℤ) / (u.val - v.val : ℤ)| ≤ (n.factorial : ℤ) := by
    have h := Int.natAbs_ediv_le_natAbs (n.factorial : ℤ) (u.val - v.val : ℤ)
    rw [Int.natAbs_natCast] at h
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  rw [mul_assoc, sub_mul, coeff_C_mul, coeff_sub, coeff_C_mul, abs_mul, mul_assoc]
  refine mul_le_mul hdiv ?_ (abs_nonneg _) (Int.natCast_nonneg _)
  have hX : |coeff a (X i * Q)| ≤ B := by
    rw [coeff_X_mul']
    split
    · exact hQ _
    · rwa [abs_zero]
  have hv : (v.val : ℤ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ v.isLt)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), add_mul, one_mul, add_comm _ B]
  exact add_le_add hX (mul_le_mul hv (hQ a) (abs_nonneg _) (Int.natCast_nonneg _))

private theorem factorInt_multiplier (i : σ) (u : Fin (n + 1)) :
    Multiplier (factorInt i u) (((n.factorial : ℤ) * (n + 1)) ^ n) := by
  have h := product_bound (M := (n.factorial : ℤ) * (n + 1)) (by positivity)
    (univ.erase u) (fun v => C ((n.factorial : ℤ) / (u.val - v.val : ℤ)) *
      (X i - C (v.val : ℤ))) (fun v _ => linear_bound i u v)
  rwa [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h

private theorem factorial_step (n : ℕ) :
    (n.factorial : ℤ) * (n + 1) ≤ (2 : ℤ) ^ (n ^ 2 + n) := by
  have hf : n.factorial ≤ 2 ^ (n ^ 2) := by
    rw [sq, pow_mul]
    exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  rw [pow_add]
  exact_mod_cast Nat.mul_le_mul hf (Nat.lt_two_pow_self (n := n))

/-- Uniform bound on the scalar weights of the integer interpolation formula. -/
theorem weight_bound (y : Fin (m + 1) → Fin (n + 1)) (a : Fin (m + 1) →₀ ℕ) :
    |coeff a (∏ i, factorInt i (y i))| ≤ (2 : ℤ) ^ ((n ^ 2 + n) * n * (m + 1)) := by
  have h := product_bound (M := ((n.factorial : ℤ) * (n + 1)) ^ n) (by positivity)
    univ (fun i => factorInt i (y i)) (fun i _ => factorInt_multiplier _ _)
    1 1 zero_le_one (by intro b; rw [coeff_one]; split <;> simp) a
  rw [mul_one, mul_one, card_univ, Fintype.card_fin] at h
  rw [pow_mul, pow_mul]
  exact h.trans (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (factorial_step n) _) _)

theorem coefficientInt_bound {B : ℕ} (f : (Fin (m + 1) → Fin (n + 1)) → ℤ)
    (hf : ∀ y, |f y| ≤ (2 : ℤ) ^ B) (j : Fin n) (a : Fin m →₀ ℕ) :
    |coeff a (coefficientInt f j)| ≤
      (2 : ℤ) ^ (n * (m + 1) + B + (n ^ 2 + n) * n * (m + 1)) := by
  rw [coefficientInt, finSuccEquiv_coeff_coeff, coeff_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (m + 1) → Fin (n + 1),
        (2 : ℤ) ^ B * 2 ^ ((n ^ 2 + n) * n * (m + 1)) := by
      refine sum_le_sum fun y _ => ?_
      rw [coeff_C_mul, abs_mul]
      exact mul_le_mul (hf y) (weight_bound y _) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [sum_const, card_univ, sample_count, nsmul_eq_mul,
        pow_add (2 : ℤ), pow_add _ _ B, mul_assoc ((2 : ℤ) ^ _)]
      have hc : (((n + 1) ^ (m + 1) : ℕ) : ℤ) ≤ (2 : ℤ) ^ (n * (m + 1)) := by
        rw [pow_mul]
        exact_mod_cast Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n)) (m + 1)
      apply mul_le_mul_of_nonneg_right hc
      positivity

/-- Magnitude bit length of every recovered integer coefficient, including
all perturbations of the encoded rational data. -/
theorem recoveredInt_size (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hsize : gridSize A₀ b A ℓ ≤ N) (U : Perturbation n m ℓ) (j : Fin n)
    (a : Fin m →₀ ℕ) :
    (coeff a (recoveredInt A₀ A U j)).natAbs.size ≤
      n * (m + 1) + (6 * N + 3) * N + (n ^ 2 + n) * n * (m + 1) + 1 := by
  have h := (dualSample_cleared A₀ b A hn hm hsize).2.2
  apply Nat.size_le.mpr
  refine lt_of_le_of_lt ?_ (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hh := coefficientInt_bound (B := (6 * N + 3) * N)
    (fun y : Fin (m + 1) → Fin (n + 1) =>
      (dualSampleInt A₀ A U (fun i => y i.succ) (y 0)).det)
    (fun y => (h U (fun i => y i.succ) (y 0)).1) j a
  rw [← Int.natCast_natAbs] at hh
  unfold recoveredInt
  exact_mod_cast hh

/-- The size bound as a quartic in the input budget alone. -/
theorem recoveredInt_size_input (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hsize : gridSize A₀ b A ℓ ≤ N) (U : Perturbation n m ℓ) (j : Fin n)
    (a : Fin m →₀ ℕ) :
    (coeff a (recoveredInt A₀ A U j)).natAbs.size ≤
      N ^ 4 + 2 * N ^ 3 + 8 * N ^ 2 + 4 * N + 1 := by
  obtain ⟨hnN,hmN,_⟩ := gridSize_bounds A₀ b A hn hm hsize
  refine (recoveredInt_size A₀ b A hn hm hsize U j a).trans ?_
  calc
    _ ≤ N * (N + 1) + (6 * N + 3) * N + (N ^ 2 + N) * N * (N + 1) + 1 := by gcongr
    _ = _ := by ring

end SmoothedSDP.DualGrid
