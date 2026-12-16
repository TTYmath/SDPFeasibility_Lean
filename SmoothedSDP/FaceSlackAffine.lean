import SmoothedSDP.FaceSlack

/-!
# Affineness of the two slack matrices

Both maps preserve arbitrary two-point affine combinations over ℝ,
including combinations whose coefficients are not nonnegative.
-/

noncomputable section
namespace SmoothedSDP

open Matrix Sign

variable {n m : ℕ} {r s : ℝ}

private theorem box_affine {ι : Type} (I : ι → ℝ × ℝ)
    (u v : EuclideanSpace ℝ ι) (h : r + s = 1) :
    faceBoxSlack I (r • u + s • v) = r • faceBoxSlack I u + s • faceBoxSlack I v := by
  funext ⟨i, b⟩
  have hmul (t : ℝ) : r * t + s * t = t := by rw [← add_mul, h, one_mul]
  cases b <;> simp only [faceBoxSlack, Pi.add_apply, Pi.smul_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Bool.false_eq_true, if_false, if_true]
  · linarith only [hmul (I i).1]
  · linarith only [hmul (I i).2]

private theorem primal_point_affine (f : PrimalFace m) (u v : EuclideanSpace ℝ (Fin m))
    (h : r + s = 1) :
    primalFacePoint f (r • u + s • v) = r • primalFacePoint f u + s • primalFacePoint f v := by
  funext i
  simp only [primalFacePoint, Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  split
  · rw [← add_mul, h, one_mul]
  · rfl

private theorem dual_point_affine (f : DualFace m) (u v : EuclideanSpace ℝ (Option (Fin m)))
    (h : r + s = 1) :
    dualFacePoint f (r • u + s • v) = r • dualFacePoint f u + s • dualFacePoint f v := by
  cases f with
  | none =>
    refine Prod.ext ?_ rfl
    change (1 : ℝ) = r * 1 + s * 1
    rw [mul_one, mul_one, h]
  | some a =>
    refine Prod.ext rfl ?_
    funext i
    simp only [dualFacePoint, Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    split
    · rw [← add_mul, h, one_mul]
    · rfl

private theorem primal_scalars_affine (b : Fin m → ℝ) (D : ℝ) (f : PrimalFace m)
    (u v : EuclideanSpace ℝ (Fin m)) (h : r + s = 1) :
    primalScalars b D f (r • u + s • v) =
      r • primalScalars b D f u + s • primalScalars b D f v := by
  funext i
  cases i with
  | none =>
    simp only [primalScalars, Option.elim, primal_point_affine f u v h, add_dotProduct,
      smul_dotProduct, Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  | some i => exact congrFun (box_affine (primalIntervals D f) u v h) i

private theorem pencil_combination (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (r s : ℝ) (x y : Fin m → ℝ) :
    pencil A (r • x + s • y) = r • pencil A x + s • pencil A y := by
  simp only [pencil, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib,
    Finset.smul_sum, smul_smul, smul_eq_mul]

private theorem block_combination {ι : Type} [DecidableEq ι]
    {A B C : Matrix (Fin n) (Fin n) ℝ} {u v w : ι → ℝ}
    (hA : A = r • B + s • C) (hu : u = r • v + s • w) :
    fromBlocks A 0 0 (diagonal u) =
      r • fromBlocks B 0 0 (diagonal v) + s • fromBlocks C 0 0 (diagonal w) := by
  rw [fromBlocks_smul, fromBlocks_smul, fromBlocks_add, hA, hu,
    ← diagonal_smul, ← diagonal_smul, diagonal_add]
  simp only [smul_zero, add_zero]
  rfl

theorem primal_slack_affine (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ)
    (D : ℝ) (f : PrimalFace m) (u v : EuclideanSpace ℝ (Fin m)) (h : r + s = 1) :
    primalSlack A b D f (r • u + s • v) =
      r • primalSlack A b D f u + s • primalSlack A b D f v := by
  refine block_combination ?_ (primal_scalars_affine b D f u v h)
  rw [primal_point_affine f u v h, pencil_combination]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_smul, smul_sub, smul_smul]
  abel

theorem dual_slack_affine (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (D : ℝ) (f : DualFace m)
    (u v : EuclideanSpace ℝ (Option (Fin m))) (h : r + s = 1) :
    dualSlack A B D f (r • u + s • v) = r • dualSlack A B D f u + s • dualSlack A B D f v := by
  refine block_combination ?_ (box_affine (dualIntervals D f) u v h)
  rw [dual_point_affine f u v h]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, pencil_combination,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_smul, smul_sub, smul_add, smul_smul]
  abel

end SmoothedSDP
