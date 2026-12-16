import SmoothedSDP.CutCoordinates

/-!
# The kernel of the affine constraint Gram matrix

Its quadratic form is half the sum of squared skew differences plus
the sum of squared trace residuals. Both vanish exactly when translating
the center by the coordinate vector gives a point of the affine plane.
-/

namespace SmoothedSDP.Weak.Slice
open Matrix Finset

variable {I J : Type} [Fintype I] [DecidableEq J] (S : Slice I J)

theorem gram_symm : S.gram.IsSymm := by
  ext p q
  have h : q.swap = p ↔ p.swap = q :=
    Prod.swap_eq_iff_eq_swap.trans eq_comm
  simp only [gram, transpose_apply, Matrix.of_apply, h, eq_comm (a := q) (b := p)]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

variable [Fintype J]

private noncomputable def residual (x : J × J → ℝ) (i : I) : ℝ :=
  ∑ p, (S.lhs i p.2 p.1 : ℝ) * x p

private theorem gram_action (x : J × J → ℝ) (p : J × J) :
    ((S.gram.map (Rat.cast : ℚ → ℝ)) *ᵥ x) p =
      x p - x p.swap + ∑ i, (S.lhs i p.2 p.1 : ℝ) * S.residual x i := by
  simp only [mulVec, dotProduct, Matrix.map_apply, gram, Matrix.of_apply, Rat.cast_add,
    Rat.cast_sub, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero, Rat.cast_one, Rat.cast_sum,
    Rat.cast_mul, add_mul, sub_mul, ite_mul, zero_mul, one_mul, sum_add_distrib, sum_sub_distrib,
    sum_ite_eq, mem_univ, if_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [residual, Finset.mul_sum, mul_assoc]

omit [DecidableEq J] in
private theorem skew_energy (x : J × J → ℝ) :
    ∑ p, x p * (x p - x p.swap) = (∑ p, (x p - x p.swap)^2) / 2 := by
  have h : ∑ p, x p.swap * (x p.swap - x p) = ∑ p, x p * (x p - x p.swap) := by
    simpa using (Equiv.prodComm J J).sum_comp (fun p => x p * (x p - x p.swap))
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_two]
  conv_lhs => rhs; rw [← h]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun p _ => by ring

private theorem gram_energy (x : J × J → ℝ) :
    x ⬝ᵥ (S.gram.map (Rat.cast : ℚ → ℝ) *ᵥ x) =
      (∑ p, (x p - x p.swap)^2) / 2 + ∑ i, (S.residual x i)^2 := by
  simp only [dotProduct, gram_action, mul_add, sum_add_distrib, skew_energy, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_two]
  conv_rhs => lhs; rw [residual]
  rw [Finset.sum_mul]
  exact sum_congr rfl fun p _ => by ring

omit [Fintype I] [DecidableEq J] in
private theorem trace_lift (hv : S.Valid) (x : J × J → ℝ) (i : I) :
    ((S.lhs i).map (Rat.cast : ℚ → ℝ) * S.lift x).trace =
      (S.rhs i : ℝ) + S.residual x i := by
  have he : S.lift x = S.center.map (Rat.cast : ℚ → ℝ) +
      Matrix.of (fun a b => x (a,b)) := rfl
  rw [he, Matrix.mul_add, trace_add, hv.center_mem.1.2 i]
  congr 1
  rw [residual, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [trace, diag_apply, mul_apply, Matrix.map_apply, Matrix.of_apply]

theorem gram_kernel (hv : S.Valid) (x : J × J → ℝ) :
    (S.gram.map (Rat.cast : ℚ → ℝ)) *ᵥ x = 0 ↔ S.lift x ∈ S.plane := by
  constructor
  · intro h
    have he := S.gram_energy x
    rw [h, dotProduct_zero, eq_comm, add_eq_zero_iff_of_nonneg
      (div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (by norm_num))
      (sum_nonneg (fun _ _ => sq_nonneg _))] at he
    have hs : ∑ p, (x p - x p.swap)^2 = 0 := by linarith only [he.1]
    have hz := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hs
    have hr := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp he.2
    refine ⟨?_, fun i => ?_⟩
    · ext a b
      have hx := sub_eq_zero.mp (sq_eq_zero_iff.mp (hz (b,a) (mem_univ _)))
      change x (b,a) = x (a,b) at hx
      simpa only [transpose_apply, lift, Matrix.of_apply, hv.center_symm.apply a b]
        using congrArg (fun t => (S.center a b : ℝ) + t) hx
    · rw [S.trace_lift hv, sq_eq_zero_iff.mp (hr i (mem_univ _)), add_zero]
  · rintro ⟨hs, he⟩
    have hr (i : I) : S.residual x i = 0 := by
      have ht := he i
      rw [S.trace_lift hv] at ht
      exact add_eq_left.mp ht
    funext p
    obtain ⟨a, b⟩ := p
    have hx := hs.apply b a
    simp only [lift, Matrix.of_apply, hv.center_symm.apply b a, add_right_inj] at hx
    simp [gram_action, hr, hx]

end SmoothedSDP.Weak.Slice
