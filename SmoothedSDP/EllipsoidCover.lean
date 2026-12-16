import SmoothedSDP.EllipsoidRun

/-! Every ball in the prescribed range meets a discarded closed half-space. -/

namespace SmoothedSDP.Ellipsoid
open Matrix Finset
variable {K : Type} [Fintype K] [DecidableEq K] {b : ℕ}

private theorem initial_inside {z w : K → ℝ} (hz : z ⬝ᵥ z ≤ ((2 : ℝ) ^ b) ^ 2)
    (hw : (w - z) ⬝ᵥ (w - z) ≤ (((2 : ℝ) ^ b)⁻¹) ^ 2) :
    Inside (initial K b) w := by
  have h1 := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := b)
  have h2 : (((2:ℝ)^b)⁻¹)^2 ≤ ((2:ℝ)^b)^2 :=
    pow_le_pow_left₀ (by positivity) ((inv_le_one_of_one_le₀ h1).trans h1) 2
  have he : upper b 0 = 4 * ((2:ℝ)^b)^2 := by
    rw [upper,height,Nat.add_zero,Nat.mul_comm,pow_mul,pow_succ]; ring
  have hb : w ⬝ᵥ w ≤ upper b 0 := by
    have hl : w ⬝ᵥ w ≤ 2 * ((w-z) ⬝ᵥ (w-z)) + 2 * (z ⬝ᵥ z) := by
      simp only [dotProduct, Pi.sub_apply,mul_sum,← sum_add_distrib]
      exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (w i - 2*z i)]
    linarith only [he,hl,hz,hw,h2]
  intro x
  have hzero : embed (initial K b).z = 0 := by ext; simp [embed,initial]
  rw [hzero,sub_zero,start_matrix,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]
  have hc : (x ⬝ᵥ w)^2 ≤ (w ⬝ᵥ w) * (x ⬝ᵥ x) := by
    rw [dotProduct_comm]
    simpa only [dotProduct,pow_two] using sum_mul_sq_le_sq_mul_sq univ w x
  exact hc.trans (mul_le_mul_of_nonneg_right hb (sum_nonneg fun i _ => mul_self_nonneg (x i)))

variable [Nonempty K]

/-- At most the prescribed number of updates suffices for any sequence of
cut normals returned by g. A zero normal already discards the entire ball. -/
theorem covers (b : ℕ) (g : (K → ℚ) → K → ℚ) : Covers g (queries b g) b := by
  let N := steps (Fintype.card K) b
  let S := run b g
  intro z hz
  by_contra! miss
  have hcut (t : ℕ) (ht : t ≤ N) (w : K → ℝ)
      (hw : (w-z) ⬝ᵥ (w-z) ≤ (((2:ℝ)^b)⁻¹)^2) :
      embed (g (S t).z) ⬝ᵥ (w - embed (S t).z) < 0 :=
    miss ⟨t,Nat.lt_succ_of_le ht⟩ w hw
  have hin (t : ℕ) (ht : t ≤ N) (w : K → ℝ)
      (hw : (w-z) ⬝ᵥ (w-z) ≤ (((2:ℝ)^b)⁻¹)^2) : Inside (S t) w := by
    induction t with
    | zero => exact initial_inside hz hw
    | succ t ih =>
      have hl := Nat.le_of_succ_le ht
      exact (advance _ (run_bounds g hl) hl).2.2 _ (ih hl) (hcut t hl w hw)
  let V (t : ℕ) := (realMat (S t).A).det
  have h0 : V 0 = ((2:ℝ)^height b)^(Fintype.card K) := by
    change (realMat (initial K b).A).det = _
    rw [start_matrix,det_smul,det_one,mul_one,upper,Nat.add_zero]
  have hdec (t : ℕ) (ht : t < N) :
      V (t+1) ≤ (1 - (eta (Fintype.card K) : ℝ)/32) * V t := by
    apply (advance (g (S t).z) (run_bounds g ht.le) ht.le).2.1
    intro hg
    have h := hcut t ht.le z (by simp)
    have he : embed (g (S t).z) = 0 := by ext; simp [hg,embed]
    simp [he] at h
  exact (volume Fintype.card_pos V h0 hdec).not_ge
    (ball_det (run_bounds g (le_refl N)).pd (by positivity) (hin N le_rfl))

end SmoothedSDP.Ellipsoid
