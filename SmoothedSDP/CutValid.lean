import SmoothedSDP.CutForm
import SmoothedSDP.CutDirection
import SmoothedSDP.WeakGeometry

/-! Exact separation and the objective cut on feasible queries. -/
noncomputable section
namespace SmoothedSDP.Cut
open Matrix Finset Uniform
variable {J : Type} [Fintype J] [DecidableEq J] [Code J]
  (A : Matrix J J ℚ)

omit [DecidableEq J] [Code J] in
theorem trace_cast (B : Matrix J J ℚ) :
    ((B * A).trace : ℝ) = (B.map (Rat.cast : ℚ → ℝ) * A.map (Rat.cast : ℚ → ℝ)).trace := by
  simp [Matrix.trace, Matrix.mul_apply]

theorem normal_psd : ((normal A).map (Rat.cast : ℚ → ℝ)).PosSemidef := by
  have he : (normal A).map (Rat.cast : ℚ → ℝ) =
      ∑ i, (term A i).map (Rat.cast : ℚ → ℝ) := by
    ext i j
    simp [normal, Matrix.sum_apply]
  rw [he]
  apply posSemidef_sum
  intro i _
  simp only [term]
  split
  · convert posSemidef_vecMulVec_self_star (fun j => (direction A i j : ℝ)) using 1
    ext a b
    simp [vecMulVec]
  · simpa using (PosSemidef.zero : (0 : Matrix J J ℝ).PosSemidef)

theorem term_eval (i : J) :
    (term A i * A).trace =
      min (direction A i ⬝ᵥ (A *ᵥ direction A i)) 0 := by
  rw [trace_mul_comm,term]
  split
  · next h => rw [min_eq_left h.le,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  · next h => rw [min_eq_right (not_lt.mp h),mul_zero,trace_zero]

variable [Nonempty J]

theorem normal_neg (hh : (A.map (Rat.cast : ℚ → ℝ)).IsHermitian)
    (hn : ¬(A.map (Rat.cast : ℚ → ℝ)).PosSemidef) : (normal A * A).trace < 0 := by
  obtain ⟨i,hi⟩ := exists_negative_rat rankKey_injective hh (shift_pos A) (shift_gap A hh hn)
  rw [normal,Matrix.sum_mul,trace_sum]
  simp only [term_eval]
  exact sum_neg' (fun j _ => min_le_right _ _) ⟨i, mem_univ _, lt_of_le_of_lt (min_le_left _ _) hi⟩

theorem bad_false (hh : (A.map (Rat.cast : ℚ → ℝ)).IsHermitian) :
    bad A = false ↔ (A.map (Rat.cast : ℚ → ℝ)).PosSemidef := by
  simp only [bad,decide_eq_false_iff_not,not_lt]
  refine ⟨fun h => by_contra fun hn => h.not_gt (normal_neg A hh hn),fun h => ?_⟩
  have hl := Sign.trace_product_nonneg (normal_psd A) h
  rw [← trace_cast] at hl
  exact_mod_cast hl

omit [Nonempty J] in
/-- A feasible competitor cannot be on the rejected side of a separating cut.
If it is on the discarded side of an objective cut, the query is at least as good. -/
theorem cut_imp {I : Type} (S : Weak.Slice I J)
    {Y : Matrix J J ℝ} (hy : Y ∈ S.feasible)
    (hc : 0 ≤ ((gradient S.objective A).map (Rat.cast : ℚ → ℝ) *
      (Y - A.map (Rat.cast : ℚ → ℝ))).trace) :
    bad A = false ∧ ((S.objective * A).trace : ℝ) ≤ S.value Y := by
  by_cases h : bad A = true
  · rw [gradient,if_pos h,show (-normal A).map (Rat.cast : ℚ → ℝ) =
        -((normal A).map (Rat.cast : ℚ → ℝ)) by ext; simp,
      Matrix.neg_mul,Matrix.mul_sub,trace_neg,trace_sub,← trace_cast] at hc
    have hl := Sign.trace_product_nonneg (normal_psd A) hy.2
    have hn : (normal A * A).trace < 0 := of_decide_eq_true h
    have hn' : ((normal A * A).trace : ℝ) < 0 := by exact_mod_cast hn
    linarith
  · rw [gradient,if_neg h,Matrix.mul_sub,trace_sub,← trace_cast] at hc
    exact ⟨Bool.eq_false_iff.mpr h,sub_nonneg.mp hc⟩

end SmoothedSDP.Cut
