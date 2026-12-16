import SmoothedSDP.HighSpan
import SmoothedSDP.HighRoom

/-!
# The normalized direction at a pivot
-/
noncomputable section
namespace SmoothedSDP.Translation
open scoped RealInnerProductSpace

variable {p d q : ℕ} {H R M : ℝ} {L : Submodule ℝ (E p)} {K : Submodule ℝ (E d)}
  {e x : E p} {f y : E d}

def unitDir (L : Submodule ℝ (E p)) (e x : E p) : E p :=
  ⟪L.starProjection x,e⟫⁻¹ • L.starProjection x

structure Direction (L : Submodule ℝ (E p)) (H M R : ℝ) (e x : E p) (q : ℕ) : Prop where
  pivot : e ∈ L
  integral : ∃ z, e = eu z
  size : ‖e‖ ≤ M * H ^ 3
  denom : R⁻¹ ≤ ⟪L.starProjection x, e⟫
  dominates : ‖L.starProjection x‖ ≤ ⟪L.starProjection x, e⟫
  minimal : ∀ j : ℕ, 0 < j → j < q → ¬ Hit L (unitDir L e x) H j

theorem unitDir_mem (L : Submodule ℝ (E p)) (e x : E p) : unitDir L e x ∈ L :=
  L.smul_mem _ (L.starProjection_apply_mem _)

theorem Direction.pair (h : Direction L H M R e x q) (hr : 0 < R) :
    ⟪unitDir L e x, e⟫ = 1 := by
  rw [unitDir,real_inner_smul_left,inv_mul_cancel₀ ((inv_pos.mpr hr).trans_le h.denom).ne']

theorem Direction.norm (h : Direction L H M R e x q) (hr : 0 < R) :
    ‖unitDir L e x‖ ≤ 1 := by
  have hp := (inv_pos.mpr hr).trans_le h.denom
  rw [unitDir,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    inv_mul_eq_div,div_le_one hp]
  exact h.dominates

/-- After choosing the orientation the left normalized direction hits first. -/
structure Oriented (L : Submodule ℝ (E p)) (K : Submodule ℝ (E d))
    (H M R : ℝ) (e : E p) (f : E d) (q : ℕ) (x : E p) (y : E d) : Prop where
  left : Direction L H M R e x q
  right : Direction K H M R f y q
  hit : Hit L (unitDir L e x) H q
  err : (R ^ 8)⁻¹ ≤ H ^ 88 * ((H ^ 14 * (q : ℝ))⁻¹) ^ 2

end SmoothedSDP.Translation
