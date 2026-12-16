import SmoothedSDP.HighMove

/-!
# Cross inequalities after projection and normalization

Changing orientation exchanges the crossed inputs and negates the
pairing. Each of the two positive divisors costs at most a factor R.
-/

noncomputable section
namespace SmoothedSDP.Translation

open Matrix

variable {p d : ℕ} {x x' a a' : E p} {y y' b b' : E d}
  {L : Submodule ℝ (E p)} {K : Submodule ℝ (E d)}
  {J : Matrix (Fin p) (Fin d) ℤ} {B δ R x₀ x₀' y₀ y₀' : ℝ}

/-- The minus transpose maintains the order of the two inequalities
when the roles of the two spaces are exchanged. -/
theorem cross_swap (lo : -δ ≤ matrixEval J x' y) (hi : matrixEval J x y' ≤ δ) :
    -δ ≤ matrixEval (-Jᵀ) y' x ∧ matrixEval (-Jᵀ) y x' ≤ δ := by
  simp only [matrixEval_neg, LinearMap.neg_apply, matrixEval_transpose]
  exact ⟨neg_le_neg hi, neg_le.mp lo⟩

theorem Steered.eval_normalized (hJ : Steered L K B J)
    (ha : a = x₀⁻¹ • L.starProjection x) (hb : b = y₀⁻¹ • K.starProjection y) :
    matrixEval J a b = x₀⁻¹ * y₀⁻¹ * matrixEval J x y := by
  rw [ha, hb, map_smul (matrixEval J), LinearMap.smul_apply, map_smul, smul_eq_mul,
    smul_eq_mul,
    hJ.project, mul_assoc]

private theorem scale_pair {z : ℝ} (hR : 0 < R) (hx : R⁻¹ ≤ x₀) (hy : R⁻¹ ≤ y₀)
    (hz : z ≤ (R ^ 10)⁻¹) : x₀⁻¹ * y₀⁻¹ * z ≤ (R ^ 8)⁻¹ := by
  have hx₀ := (inv_pos.mpr hR).trans_le hx
  have hy₀ := (inv_pos.mpr hR).trans_le hy
  have h₁ : x₀⁻¹ ≤ R := (inv_anti₀ (inv_pos.mpr hR) hx).trans_eq (inv_inv R)
  have h₂ : y₀⁻¹ ≤ R := (inv_anti₀ (inv_pos.mpr hR) hy).trans_eq (inv_inv R)
  calc
    _ ≤ x₀⁻¹ * y₀⁻¹ * (R ^ 10)⁻¹ := mul_le_mul_of_nonneg_left hz (by positivity)
    _ ≤ R * R * (R ^ 10)⁻¹ := mul_le_mul_of_nonneg_right
      (mul_le_mul h₁ h₂ (by positivity) hR.le) (by positivity)
    _ = _ := by field_simp

/-- The two raw cross inequalities imply their normalized counterparts
for every translation supported on the current spaces. -/
theorem decode_normalized (hR : 0 < R) (hJ : Steered L K B J)
    (hx : R⁻¹ ≤ x₀) (hx' : R⁻¹ ≤ x₀') (hy : R⁻¹ ≤ y₀) (hy' : R⁻¹ ≤ y₀')
    (ha : a = x₀⁻¹ • L.starProjection x) (ha' : a' = x₀'⁻¹ • L.starProjection x')
    (hb : b = y₀⁻¹ • K.starProjection y) (hb' : b' = y₀'⁻¹ • K.starProjection y')
    (lo : -(R ^ 10)⁻¹ ≤ matrixEval J x' y) (hi : matrixEval J x y' ≤ (R ^ 10)⁻¹) :
    -(R ^ 8)⁻¹ ≤ matrixEval J a' b ∧ matrixEval J a b' ≤ (R ^ 8)⁻¹ := by
  rw [hJ.eval_normalized ha' hb, hJ.eval_normalized ha hb']
  refine ⟨?_, scale_pair hR hx hy' hi⟩
  have h := scale_pair hR hx' hy (neg_le.mp lo)
  rw [mul_neg] at h
  exact neg_le.mp h

end SmoothedSDP.Translation
