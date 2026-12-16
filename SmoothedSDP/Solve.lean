import SmoothedSDP.Sign

/-!
# The linear system in the constant-bit example

Include the distinguished coordinate in the linear system, with its
perturbation row set to zero. A bound on the 1-norm proves both
invertibility and the required control of the solution.
-/
noncomputable section
namespace SmoothedSDP.Example

open Matrix Finset
variable {n : ℕ} {W : ℝ}

/-- The sum of a bounded row against arbitrary coefficients. -/
theorem row_bound (x a : Fin n → ℝ) (h : ∀ i, |a i| ≤ W) :
    |∑ i, x i * a i| ≤ W * ∑ i, |x i| := by
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

private theorem diagonal_bound (hw : 0 < W)
    (E : Matrix (Fin n) (Fin n) ℝ) (he : ∀ i k, |E i k| ≤ W) (z : Fin n → ℝ) :
    3 * n * W * (∑ i, |z i|) ≤
      ∑ i, |(((4 * n * W) • (1 : Matrix (Fin n) (Fin n) ℝ) + E) *ᵥ z) i| := by
  let D : ℝ := 4 * n * W
  have hD : 0 ≤ D := by unfold D; positivity
  have point (i : Fin n) : D * |z i| - W * (∑ k, |z k|) ≤
      |((D • (1 : Matrix (Fin n) (Fin n) ℝ) + E) *ᵥ z) i| := by
    rw [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hb : |(E *ᵥ z) i| ≤ W * ∑ k, |z k| := by
      change |E i ⬝ᵥ z| ≤ _
      rw [dotProduct_comm]
      exact row_bound z (E i) (he i)
    have hh := abs_sub_abs_le_abs_sub (D * z i) (-((E *ᵥ z) i))
    rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_nonneg hD] at hh
    linarith
  have hsum := sum_le_sum (s := univ) (fun i _ => point i)
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  refine le_trans ?_ hsum
  unfold D
  exact le_of_eq (by ring)

/-- Solve for the coefficients of the pencil that kill the off-diagonal
entries in column j. The estimate 2 suffices for semidefiniteness. -/
theorem solve_column (hw : 0 < W) (j : Fin n)
    (N : Matrix (Fin n) (Fin n) ℝ) (hN : ∀ i k, |N i k| ≤ W) :
    ∃ z : Fin n → ℝ, z j = 1 ∧ (∑ k, |z k|) ≤ 2 ∧ (∀ k, |z k| ≤ 1) ∧
      ∀ i, i ≠ j → 4 * n * W * z i + ∑ k, z k * N i k = 0 := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  let D : ℝ := 4 * n * W
  have hD : 0 < D := by unfold D; positivity
  let E : Matrix (Fin n) (Fin n) ℝ := of fun i k => if i = j then 0 else N i k
  have he (i k) : |E i k| ≤ W := by
    by_cases hij : i = j
    · simpa [E, hij] using hw.le
    · simpa [E, hij] using hN i k
  let L := (D • (1 : Matrix (Fin n) (Fin n) ℝ) + E).mulVecLin
  have lower (z : Fin n → ℝ) : 3 * n * W * (∑ k, |z k|) ≤ ∑ i, |L z i| :=
    diagonal_bound hw E he z
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have h := lower z
    rw [hz] at h
    simp only [Pi.zero_apply, abs_zero, sum_const_zero] at h
    have hzero := nonpos_of_mul_nonpos_right h (by positivity)
    ext i
    apply abs_nonpos_iff.mp
    exact le_trans (single_le_sum (f := fun k => |z k|) (fun _ _ => abs_nonneg _)
      (mem_univ i)) hzero
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.mp hinj (Pi.single j D)
  have row (i : Fin n) : D * z i + (∑ k, z k * E i k) = if i = j then D else 0 := by
    have h := congrFun hz i
    simp only [L, mulVecLin_apply, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h
    rw [show (∑ k, z k * E i k) = (E *ᵥ z) i from dotProduct_comm z (E i)]
    exact h
  have hzj : z j = 1 := by
    have h := row j
    simp [E] at h
    exact mul_left_cancel₀ hD.ne' (h.trans (mul_one D).symm)
  have hsize : (∑ k, |z k|) ≤ 2 := by
    have h := lower z
    rw [hz] at h
    simp only [Pi.single_apply, apply_ite abs, abs_of_pos hD, abs_zero, Fintype.sum_ite_eq'] at h
    apply le_of_mul_le_mul_left _ (show 0 < 3 * n * W by positivity)
    apply h.trans
    unfold D
    nlinarith [show 0 ≤ (n : ℝ) * W by positivity]
  refine ⟨z, hzj, hsize, ?_, ?_⟩
  · intro k
    by_cases hk : k = j
    · simp [hk, hzj]
    have h := single_le_sum (f := fun i => |z i|) (fun _ _ => abs_nonneg _)
      (mem_erase.mpr ⟨hk, mem_univ k⟩)
    rw [sum_erase_eq_sub (mem_univ j), hzj, abs_one] at h
    linarith
  · intro i hi
    simpa [E, D, hi] using row i

end SmoothedSDP.Example
