import SmoothedSDP.EllipsoidDet
import SmoothedSDP.EllipsoidPlan

/-!
# Volume contradiction after the prescribed number of cuts

Each period halves the determinant. The last period makes the upper
bound strict, excluding any ellipsoid still containing the target ball.
-/

namespace SmoothedSDP.Ellipsoid
open Matrix Finset

private theorem half_period {p : ℕ} (hp : 0 < p) :
    0 ≤ 1 - (p : ℝ)⁻¹ ∧ (1 - (p : ℝ)⁻¹) ^ p ≤ 1 / 2 := by
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hs := inv_le_one_of_one_le₀ hp'
  have ht : 0 ≤ 1 - (p : ℝ)⁻¹ := sub_nonneg.mpr hs
  refine ⟨ht, ?_⟩
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ (p : ℝ)⁻¹ from
    le_trans (by norm_num : (-2 : ℝ) ≤ 0) (by positivity)) p
  rw [mul_inv_cancel₀ (by positivity), one_add_one_eq_two] at h
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg ht p)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg ht (by positivity)) (by nlinarith [sq_nonneg (p : ℝ)⁻¹])

private theorem period_count (n b : ℕ) :
    ((1 : ℝ) / 2) ^ periods n b * ((2 : ℝ) ^ height b) ^ n =
      ((((2 : ℝ) ^ b)⁻¹) ^ 2) ^ n / 2 := by
  rw [one_div, inv_pow, periods, pow_succ, pow_mul, pow_add, mul_pow,
    mul_comm 2 b, pow_mul, inv_pow, inv_pow]
  field_simp

theorem volume {n b : ℕ} (hn : 0 < n) (V : ℕ → ℝ)
    (start : V 0 = ((2 : ℝ) ^ height b) ^ n)
    (dec : ∀ t, t < steps n b → V (t + 1) ≤ (1 - (eta n : ℝ) / 32) * V t) :
    V (steps n b) < ((((2 : ℝ) ^ b)⁻¹) ^ 2) ^ n := by
  let p := 32768 * n
  have hp : 0 < p := Nat.mul_pos (by decide) hn
  have he : (eta n : ℝ) / 32 = (p : ℝ)⁻¹ := by
    unfold eta p
    push_cast
    field_simp
    norm_num
  obtain ⟨hz, hhalf⟩ := half_period hp
  have hV (t : ℕ) (ht : t ≤ steps n b) :
      V t ≤ (1 - (p : ℝ)⁻¹) ^ t * V 0 := by
    induction t with
    | zero => simp
    | succ t ih =>
      refine (dec t ht).trans ?_
      rw [he, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) hz
  refine (hV _ le_rfl).trans_lt ?_
  rw [start, steps, pow_mul]
  have hw := pow_le_pow_left₀ (pow_nonneg hz p) hhalf (periods n b)
  refine (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ ((2 : ℝ) ^ height b) ^ n)).trans_lt ?_
  rw [period_count]
  exact half_lt_self (by positivity)

variable {K : Type} [Fintype K] [DecidableEq K]

/-- Compare the two opposite points of the ball along each test direction.
The displacement between centers contributes a nonnegative square. -/
theorem ball_det {A : Matrix K K ℝ} {c z : K → ℝ} {r : ℝ}
    (ha : A.PosDef) (hr : 0 < r)
    (hc : ∀ w, (w - z) ⬝ᵥ (w - z) ≤ r ^ 2 →
      ∀ x, (x ⬝ᵥ (w - c)) ^ 2 ≤ x ⬝ᵥ (A *ᵥ x)) :
    (r ^ 2) ^ (Fintype.card K) ≤ A.det := by
  have hp : (r ^ 2 • (1 : Matrix K K ℝ)).PosDef := PosDef.one.smul (by positivity)
  rw [← mul_one ((r ^ 2) ^ (Fintype.card K)), ← det_one (n := K), ← det_smul]
  refine det_mono hp (isHermitian_iff_isSymm.mp ha.isHermitian) ?_
  intro x
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  by_cases hx : x = 0
  · simp [hx]
  have hx' : 0 < x ⬝ᵥ x := lt_of_le_of_ne
    (sum_nonneg fun i _ => mul_self_nonneg (x i)) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
  let u := (r / Real.sqrt (x ⬝ᵥ x)) • x
  have hu : u ⬝ᵥ u = r ^ 2 := by
    unfold u
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two,
      div_pow, Real.sq_sqrt hx'.le, div_mul_cancel₀ _ hx'.ne']
  have he : (x ⬝ᵥ u) ^ 2 = r ^ 2 * (x ⬝ᵥ x) := by
    unfold u
    rw [dotProduct_smul, smul_eq_mul, mul_pow, div_pow, Real.sq_sqrt hx'.le]
    field_simp
  have h₁ := hc (z + u) (by rw [add_sub_cancel_left, hu]) x
  have h₂ := hc (z - u) (by rw [sub_right_comm, sub_self, zero_sub, neg_dotProduct,
    dotProduct_neg, neg_neg, hu]) x
  rw [add_sub_right_comm, dotProduct_add] at h₁
  rw [sub_right_comm, dotProduct_sub] at h₂
  rw [← he]
  nlinarith only [h₁, h₂, sq_nonneg (x ⬝ᵥ (z - c))]

end SmoothedSDP.Ellipsoid
