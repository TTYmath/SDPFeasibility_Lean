import SmoothedSDP.ExactBarrier
import SmoothedSDP.ExactInterior

/-! Evaluation of the integral polynomial on real arguments. The
common denominator contributes only a positive scalar to the barrier. -/
noncomputable section
namespace SmoothedSDP.Exact
open Matrix MvPolynomial
variable {n m : ℕ}

private theorem eval_num (t u : ℝ) {d : ℕ} {z : ℚ} (hz : z.den ∣ d) :
    substTU t u (num d z) = (d : ℝ) * z := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (dualInteger_cast d z hz)
  simpa [substTU,substT,num] using h

private theorem eval_par (t u : ℝ) : substTU t u par = t := by
  simp [substTU,substT,par]

private theorem eval_level (t u : ℝ) (d : ℕ) : substTU t u (level d) = (d : ℝ) * u := by
  simp [level,substTU]

variable (A : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (Y : RatTuple n m)
    (dual : Bool) (d : ℕ)
    (hA : ∀ i j, (A i j).den ∣ d) (hb : ∀ i, (b i).den ∣ d)
    (hY : ∀ l i j, (Y l i j).den ∣ d)

include hA in
private theorem eval_constant (t u : ℝ) (i j : Fin (n + 1)) :
    substTU t u (constantBlock A dual d i j) =
      d * base (A.map (Rat.cast : ℚ → ℝ)) dual t i j := by
  cases dual <;> cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [constantBlock,base,border,eval_par,fun i j => eval_num t u (hA i j)]
  ring

include hb hY in
private theorem eval_linear (t u : ℝ) (l : Fin m) (i j : Fin (n + 1)) :
    substTU t u (linearBlock b Y dual d l i j) =
      d * rows (fun i => (b i : ℝ)) (realTuple Y) dual t l i j := by
  cases dual <;> cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [linearBlock,rows,border,realTuple,eval_par,eval_num t u (hb l),
      fun i j => eval_num t u (hY l i j),Matrix.one_apply,apply_ite (substTU t u)]
  all_goals split_ifs <;> ring

include hA hb hY in
theorem eval_barrier (t u : ℝ) (x : Fin m → ℝ) :
    eval₂Hom (substTU t u) x (barrier A b Y dual d) =
      (d : ℝ) ^ (n + 1) *
      (base (A.map (Rat.cast : ℚ → ℝ)) dual t +
        Sign.pencil (rows (fun i => (b i : ℝ)) (realTuple Y) dual t) x -
        u • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).det * ∏ i, (1 - x i ^ 2) := by
  let f := eval₂Hom (substTU t u) x
  let B := base (A.map (Rat.cast : ℚ → ℝ)) dual t
  let Z := rows (fun i => (b i : ℝ)) (realTuple Y) dual t
  have he : (barrierMatrix A b Y dual d).map f =
      (d : ℝ) • (B + Sign.pencil Z x - u • 1) := by
    ext i j
    simp only [f,B,Z,Matrix.map_apply,barrierMatrix,Matrix.of_apply,map_sub,map_add,map_sum,
      map_mul,eval₂Hom_C,eval₂Hom_X',eval_constant A dual d hA,eval_linear b Y dual d hb hY,
      Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Sign.pencil,Matrix.sum_apply,
      smul_eq_mul,Matrix.one_apply,apply_ite (substTU t u),eval_level,map_zero,
      mul_sub,mul_add,Finset.mul_sum,mul_left_comm (d : ℝ)]
    split <;> ring
  rw [barrier,map_mul,RingHom.map_det,RingHom.mapMatrix_apply]
  change (Matrix.map _ f).det * f _ = _
  rw [he,Matrix.det_smul,Fintype.card_fin]
  simp only [f,map_prod,map_sub,map_one,map_pow,eval₂Hom_X']
  rfl

include hA hb hY in
theorem barrier_root (hd : 0 < d)
    (h₀ : (A.map (Rat.cast : ℚ → ℝ)).IsHermitian)
    (hs : ∀ l, (realTuple Y l).IsHermitian) (t : ℝ) :
    substTU t (val (A.map (Rat.cast : ℚ → ℝ)) (fun i => (b i : ℝ)) (realTuple Y) dual t)
      (firstPart (Macaulay.P (cutoff n m) (barrier A b Y dual d))) = 0 :=
  box_root (base_symm h₀ dual t) (rows_symm _ hs dual t) (cutoff_even n m)
    _ (barrier_degree A b Y dual d) t (pow_pos (Nat.cast_pos.mpr hd) _)
    (eval_barrier A b Y dual d hA hb hY t)

end SmoothedSDP.Exact
