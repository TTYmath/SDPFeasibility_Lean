import SmoothedSDP.ExactLimit
import SmoothedSDP.ExactGeometryContinuous
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! A polynomial which is positive in the strict interior of the box
and the positive definite region, and zero on their boundaries. -/
noncomputable section
namespace SmoothedSDP.Exact
open Sign Matrix Finset

variable {n m : ℕ} [NeZero n]

private theorem det_at_least {M : Matrix (Fin n) (Fin n) ℝ} (h : M.IsHermitian) :
    (M - leastEig h • (1 : Matrix (Fin n) (Fin n) ℝ)).det = 0 := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty h.eigenvalues
  let x : Fin n → ℝ := ⇑(h.eigenvectorBasis i)
  have hx : x ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (h.eigenvectorBasis.orthonormal.ne_zero i)
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨x,hx,?_⟩
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,one_mulVec,sub_eq_zero,leastEig,hi]
  exact h.mulVec_eigenvectorBasis i

private theorem det_strict {M : Matrix (Fin n) (Fin n) ℝ} (h : M.IsHermitian)
    {u : ℝ} (hu : u < leastEig h) :
    0 < (M - u • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
  have hs := (shift_iff h _).mpr le_rfl
  have hp := (PosDef.one.smul (sub_pos.mpr hu)).add_posSemidef hs
  rw [sub_smul,show ∀ X Y : Matrix (Fin n) (Fin n) ℝ, X - Y + (M-X) = M-Y from
    fun X Y => by abel] at hp
  exact hp.det_pos

private theorem interior {M : Matrix (Fin n) (Fin n) ℝ} (h : M.IsHermitian)
    {u : ℝ} (hu : u ≤ leastEig h) {x : Fin m → ℝ} (hx : ‖x‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) :
    (0 < r * (M - u • (1 : Matrix (Fin n) (Fin n) ℝ)).det * ∏ i, (1 - x i ^ 2)) ↔
      ‖x‖ < 1 ∧ u < leastEig h := by
  constructor
  · intro hv
    constructor
    · rw [pi_norm_lt_iff zero_lt_one]
      intro i
      have hl := (pi_norm_le_iff_of_nonneg zero_le_one).mp hx i
      apply lt_of_le_of_ne hl
      intro he
      rw [Real.norm_eq_abs] at he
      have hz : ∏ j, (1-x j ^ 2) = 0 :=
        prod_eq_zero (mem_univ i) (by rw [← sq_abs,he]; norm_num)
      rw [hz,mul_zero] at hv
      exact lt_irrefl _ hv
    · apply lt_of_le_of_ne hu
      intro he
      rw [he,det_at_least h,mul_zero,zero_mul] at hv
      exact lt_irrefl _ hv
  · rintro ⟨hx',hu'⟩
    refine mul_pos (mul_pos hr (det_strict h hu')) (prod_pos fun i _ => sub_pos.mpr ?_)
    have he := (pi_norm_lt_iff zero_lt_one).mp hx' i
    rw [Real.norm_eq_abs] at he
    nlinarith [sq_abs (x i),abs_nonneg (x i)]

/-- Apply the limiting critical-point argument to a cleared determinant
on a box. The positive factor may depend on the original data. -/
theorem box_root {B : Matrix (Fin n) (Fin n) ℝ} {Y : InputTuple n m}
    (hB : B.IsHermitian) (hY : ∀ i, (Y i).IsHermitian)
    {D : ℕ} (hD : Even (D + 1)) (H : MvPolynomial (Fin m) Duo)
    (hdeg : H.totalDegree ≤ D) (t : ℝ) {r : ℝ} (hr : 0 < r)
    (evalH : ∀ (u : ℝ) (x : Fin m → ℝ), MvPolynomial.eval₂Hom (substTU t u) x H =
      r * (B + pencil Y x - u • (1 : Matrix (Fin n) (Fin n) ℝ)).det * ∏ i, (1 - x i ^ 2)) :
    substTU t (boxVal B Y) (firstPart (Macaulay.P D H)) = 0 := by
  let f (x : Fin m → ℝ) := leastEig (hB.add (pencil_symm hY x))
  have hM : Continuous (fun x => B + pencil Y x) :=
    continuous_const.add (continuous_pencil Y)
  have hv := boxVal_max hB hY
  have hle (x : Fin m → ℝ) (hx : ‖x‖ ≤ 1) : f x ≤ boxVal B Y :=
    hv.2 ⟨x,hx,(shift_iff _ _).mpr le_rfl⟩
  refine optimum_root hD H hdeg t f
    (least_continuous (fun x => hB.add (pencil_symm hY x)) hM) ?_ ?_ ?_
  · obtain ⟨x,hx,hs⟩ := hv.1
    refine ⟨⟨x,hx,le_antisymm (hle x hx) ((shift_iff _ _).mp hs)⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hle y hy
  · simp only [evalH]
    apply Continuous.mul
    · apply continuous_const.mul
      exact ((hM.comp continuous_snd).sub (continuous_fst.smul continuous_const)).matrix_det
    · fun_prop
  · intro u x hx hu
    rw [evalH]
    exact interior (hB.add (pencil_symm hY x)) hu hx hr

end SmoothedSDP.Exact
