import SmoothedSDP.DetTime
import SmoothedSDP.UniformDual

/-! Compute inverse entries by Cramer's rule on a variable finite index set.
At a singular matrix, scalar division by zero and matrix inversion both
return zero. -/
namespace SmoothedSDP.Uniform
open Matrix

theorem inverse_entry {J : Type} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℚ) (i j : J) :
    A⁻¹ i j = (A.updateCol i (Pi.single j 1)).det / A.det := by
  by_cases hd : A.det = 0
  · have h : ¬ IsUnit A.det := by simp [hd]
    rw [A.nonsing_inv_apply_not_isUnit h, hd, div_zero, Matrix.zero_apply]
  apply (eq_div_iff hd).mpr
  have h := A.det_smul_inv_mulVec_eq_cramer (Pi.single j 1) (isUnit_iff_ne_zero.mpr hd)
  rw [Matrix.mulVec_single_one] at h
  simpa only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, cramer_apply, mul_comm]
    using congrFun h i

theorem ReadyMatrix.inverse {α : Type} {c : Ctx α} {J : α → Type}
    [∀ a, Code (J a)] [∀ a, Fintype (J a)] [∀ a, DecidableEq (J a)]
    [Closure] [Basic] {A : ∀ a, Matrix (J a) (J a) ℚ} (hA : ReadyMatrix c A) :
    ReadyMatrix c (fun a => (A a)⁻¹) := by
  have hj := hA.keys
  have hd := Det.compute hA
  refine assembleMatrix hj _ ?_
  intro β d r hr i j hi hk
  have hv : ReadyVector d (fun b => Pi.single (j b) (1 : ℚ)) := by
    refine assembleVector (hj.pull hr) _ ?_
    intro γ e s hs l hl
    simp only [Pi.single_apply]
    exact Q.chooseEq hl (hk.pull hs) (Q.const e 1) (Q.const e 0)
  have hm := (hA.pull hr).replaceCol (hj.pull hr) hi hv
  simp only [inverse_entry]
  exact (Det.compute hm).div (hd.pull hr)

end SmoothedSDP.Uniform
