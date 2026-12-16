import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Small corrections using a nonsingular integer minor

In the determinant of a matrix with one column replaced by b, every
Leibniz product contains exactly one entry of b. This gives a bound
linear in the size of the residual, also when the residual vanishes.
-/

namespace SmoothedSDP.Lattice

open Matrix Equiv Finset

variable {k H : ℕ} {δ : ℝ}

/-- Determinant estimate with a single exceptional column. -/
theorem det_updateCol_bound (A : Matrix (Fin k) (Fin k) ℝ)
    {h : ℝ} (hh : 1 ≤ h) (hA : ∀ i j, |A i j| ≤ h)
    (b : Fin k → ℝ) (hδ : 0 ≤ δ) (hb : ∀ i, |b i| ≤ δ) (j : Fin k) :
    |(A.updateCol j b).det| ≤ ((k.factorial : ℝ) * h ^ k) * δ := by
  rw [det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Perm (Fin k), h ^ k * δ := by
      refine sum_le_sum fun σ _ => ?_
      rw [abs_mul, abs_unit_intCast, one_mul, abs_prod, ← prod_erase_mul _ _ (mem_univ j),
        updateCol_self]
      refine (mul_le_mul_of_nonneg_left (hb (σ j)) (prod_nonneg (fun _ _ => abs_nonneg _))).trans
        (mul_le_mul_of_nonneg_right ?_ hδ)
      calc
        _ ≤ ∏ _ ∈ univ.erase j, h := by
          refine prod_le_prod (fun _ _ => abs_nonneg _) ?_
          intro i hi
          rw [updateCol_ne (mem_erase.mp hi).1]
          exact hA _ _
        _ ≤ h ^ k := by
          rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
          exact pow_le_pow_right₀ hh (Nat.sub_le _ _)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_perm, Fintype.card_fin, mul_assoc]

/-- Solve the correction equation exactly over the reals. The absolute
determinant of a nonsingular integer minor is at least one. -/
theorem cramer_correction (A : Matrix (Fin k) (Fin k) ℤ) (hA : A.det ≠ 0)
    (hH : 1 ≤ H) (hbound : ∀ i j, |A i j| ≤ (H : ℤ))
    (b : Fin k → ℝ) (hδ : 0 ≤ δ) (hb : ∀ i, |b i| ≤ δ) :
    ∃ x : Fin k → ℝ, (A.map (Int.cast : ℤ → ℝ)).mulVec x = b ∧
      ∀ i, |x i| ≤ ((k.factorial : ℝ) * (H : ℝ) ^ k) * δ := by
  let M := A.map (Int.cast : ℤ → ℝ)
  have hdet : 1 ≤ |M.det| := by
    rw [show M.det = (A.det : ℝ) from (Int.cast_det A).symm]
    exact_mod_cast Int.one_le_abs hA
  have hn : M.det ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hdet)
  have hM : ∀ i j, |M i j| ≤ (H : ℝ) := by
    intro i j
    change |(A i j : ℝ)| ≤ (H : ℝ)
    simpa only [Int.cast_abs, Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr (hbound i j)
  refine ⟨M.det⁻¹ • M.cramer b, ?_, ?_⟩
  · exact (mulVec_smul M _ _).trans (by rw [mulVec_cramer, inv_smul_smul₀ hn])
  · intro i
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, cramer_apply]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hdet)).trans
      (det_updateCol_bound M (by exact_mod_cast hH) hM b hδ hb i)

end SmoothedSDP.Lattice
