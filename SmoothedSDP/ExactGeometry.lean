import SmoothedSDP.ExactGeometryBlocks
import SmoothedSDP.ExactGeometryContinuous

/-!
# Exact feasibility by signs of the two maxima

At fixed positive parameter the primal test is precisely existence with
trace bounded by its reciprocal. The dual test has the corresponding
bound on the maximum norm of the vector of coefficients.
-/
noncomputable section
namespace SmoothedSDP.Exact
open Matrix Sign
variable {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {X : InputTuple n m}

private theorem constraints_tilt (X : InputTuple n m) (b : Fin m → ℝ) (t : ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) :
    constraints (tilt X b t) Y = constraints X Y - (t*Y.trace) • b := by
  ext i
  simp only [constraints, tilt, Matrix.sub_mul, Matrix.smul_mul, one_mul, trace_sub,
    trace_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem box_equal {v b : Fin m → ℝ} {u : ℝ}
    (h : ∀ x : Fin m → ℝ, ‖x‖ ≤ 1 → x ⬝ᵥ v - u * (x ⬝ᵥ b) ≤ 0) : v = u • b := by
  ext i
  let e : Fin m → ℝ := Pi.single i 1
  have he : ‖e‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    unfold e; rw [Pi.single_apply]
    split <;> simp
  have h₁ := h e he
  have h₂ := h (-e) (by rwa [norm_neg])
  simp only [e, neg_dotProduct, single_dotProduct, one_mul, Pi.smul_apply, smul_eq_mul] at h₁ h₂ ⊢
  linarith

theorem primal_nonpos [NeZero n] [NeZero m] (hA : A.IsHermitian) (b : Fin m → ℝ)
    (hX : ∀ i, (X i).IsHermitian) {t : ℝ} (ht : 0 < t) :
    val A b X false t ≤ 0 ↔ ∃ Y : Matrix (Fin n) (Fin n) ℝ,
      Y.PosSemidef ∧ constraints X Y = b ∧ t * Y.trace ≤ 1 := by
  have hm := boxVal_max (base_symm hA false t) (rows_symm b hX false t)
  constructor
  · intro h
    have hf : fP (tilt_symm b hX t) b ≤ 0 := by
      obtain ⟨x, hx, he⟩ := (primal_attained (tilt_symm b hX t) b).1
      have hn : ‖x‖ = 1 := hx
      exact le_trans (hm.2 ⟨x, hn.le, (primal_lower A b hX t x _).mpr he.ge⟩) h
    obtain ⟨Y,u,hY,hu,htr,hy⟩ := Contact.primal_minimax (tilt_symm b hX t) le_rfl hf
    have he := box_equal hy
    rw [constraints_tilt, sub_eq_iff_eq_add, add_comm, ← add_smul] at he
    let d := t * Y.trace + u
    have hd : 0 < d := by
      rcases hY.trace_nonneg.eq_or_lt with he | hp
      · unfold d; rw [← he]; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos ht hp) hu
    refine ⟨d⁻¹ • Y, hY.smul (inv_pos.mpr hd).le, ?_, ?_⟩
    · have hc : constraints X (d⁻¹ • Y) = d⁻¹ • constraints X Y := by
        ext; simp [constraints]
      rw [hc, he, inv_smul_smul₀ hd.ne']
    · rw [trace_smul, smul_eq_mul, mul_left_comm, inv_mul_le_iff₀ hd, mul_one]
      exact le_add_of_nonneg_right hu
  · rintro ⟨Y,hY,he,hb⟩
    obtain ⟨x,_,hx⟩ := hm.1
    rw [primal_block, border_shift, border_psd, sub_nonneg] at hx
    have hp := trace_product_nonneg hx.2 hY
    rw [Matrix.sub_mul, Matrix.smul_mul, one_mul, trace_sub, trace_pencil, trace_smul,
      smul_eq_mul, constraints_tilt, he, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hp
    by_contra! h
    unfold val at h
    have hneg : x ⬝ᵥ b < 0 := by linarith [hx.1]
    rcases hY.trace_nonneg.eq_or_lt with hz | hpos
    · rw [← hz] at hp; linarith
    · linarith [mul_pos h hpos, mul_le_mul_of_nonpos_right hb hneg.le]

private theorem scaled_norm {x : Fin m → ℝ} {t : ℝ} (ht : 0 < t) :
    ‖t • x‖ = t * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]

theorem dual_bound (hA : A.IsHermitian) (b : Fin m → ℝ) (hX : ∀ i, (X i).IsHermitian)
    {t : ℝ} (ht : 0 < t) :
    0 ≤ val A b X true t ↔ ∃ x : Fin m → ℝ, (A + pencil X x).PosSemidef ∧ t * ‖x‖ ≤ 1 := by
  rw [dual_nonneg hA b hX t]
  constructor
  · rintro ⟨x,hx,h⟩
    refine ⟨t⁻¹ • x, ?_, ?_⟩
    · have hp := h.smul (inv_pos.mpr ht).le
      rwa [smul_add, inv_smul_smul₀ ht.ne', ← pencil_smul] at hp
    · rwa [scaled_norm (inv_pos.mpr ht), mul_inv_cancel_left₀ ht.ne']
  · rintro ⟨x,h,hx⟩
    refine ⟨t • x, by rwa [scaled_norm ht], ?_⟩
    rw [pencil_smul, ← smul_add]
    exact h.smul ht.le

private theorem small_mul {a : ℝ} (ha : 0 ≤ a) : ∃ t : ℝ, 0 < t ∧ t * a ≤ 1 := by
  have hp : 0 < a + 1 := by linarith
  refine ⟨(a + 1)⁻¹, inv_pos.mpr hp, ?_⟩
  rw [inv_mul_le_iff₀ hp, mul_one]
  linarith

theorem good_iff [NeZero n] [NeZero m] (hA : A.IsHermitian) (b : Fin m → ℝ)
    (hX : ∀ i, (X i).IsHermitian) (dual : Bool) :
    feasible X A b dual ↔ ∃ t : ℝ, 0 < t ∧ good dual (val A b X dual t) := by
  cases dual
  · constructor
    · rintro ⟨Y,hY,he⟩
      obtain ⟨t,ht,ht'⟩ := small_mul hY.trace_nonneg
      exact ⟨t,ht,(primal_nonpos hA b hX ht).mpr ⟨Y,hY,he,ht'⟩⟩
    · rintro ⟨t,ht,h⟩
      obtain ⟨Y,hY,he,_⟩ := (primal_nonpos hA b hX ht).mp h
      exact ⟨Y,hY,he⟩
  · constructor
    · rintro ⟨x,hx⟩
      obtain ⟨t,ht,ht'⟩ := small_mul (norm_nonneg x)
      exact ⟨t,ht,(dual_bound hA b hX ht).mpr ⟨x,hx,ht'⟩⟩
    · rintro ⟨t,ht,h⟩
      obtain ⟨x,hx,_⟩ := (dual_bound hA b hX ht).mp h
      exact ⟨x,hx⟩

theorem good_mono [NeZero n] [NeZero m] (hA : A.IsHermitian) (b : Fin m → ℝ)
    (hX : ∀ i, (X i).IsHermitian) (dual : Bool) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (h : good dual (val A b X dual t)) : good dual (val A b X dual s) := by
  cases dual
  · obtain ⟨Y,hY,he,ht⟩ := (primal_nonpos hA b hX (hs.trans_le hst)).mp h
    exact (primal_nonpos hA b hX hs).mpr
      ⟨Y,hY,he,(mul_le_mul_of_nonneg_right hst hY.trace_nonneg).trans ht⟩
  · obtain ⟨x,hx,ht⟩ := (dual_bound hA b hX (hs.trans_le hst)).mp h
    exact (dual_bound hA b hX hs).mpr
      ⟨x,hx,(mul_le_mul_of_nonneg_right hst (norm_nonneg x)).trans ht⟩

end SmoothedSDP.Exact
