import SmoothedSDP.CutTangent
import SmoothedSDP.KernelPoly
import SmoothedSDP.EllipsoidPlan

/-!
# Orthogonal projection onto an affine slice

The kernel projector in ambient coordinates is symmetric and idempotent.
Translation by the given center therefore defines a nonexpansive map onto
the affine plane. Its linear part is also the adjoint for pulling a trace
inequality back to ambient coordinates.
-/

noncomputable section
namespace SmoothedSDP.Weak.Slice
open Matrix Finset Ellipsoid
open scoped Matrix.Norms.Frobenius

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (S : Slice I J)

def point (x : J × J → ℝ) := S.lift (realMat S.projector *ᵥ x)

private theorem in_kernel (x : J × J → ℝ) :
    realMat S.gram *ᵥ (realMat S.projector *ᵥ x) = 0 := by
  have h := congrArg (Rat.castHom ℝ).mapMatrix (Project.mul_proj _ S.gram_symm)
  rw [map_mul, map_zero] at h
  have he : realMat S.gram * realMat S.projector = 0 := h
  rw [mulVec_mulVec, he, zero_mulVec]

theorem point_mem (hv : S.Valid) (x : J × J → ℝ) : S.point x ∈ S.plane :=
  (S.gram_kernel hv _).mp (S.in_kernel x)

private theorem projector_cast (x : J × J → ℚ) :
    embed (S.projector *ᵥ x) = realMat S.projector *ᵥ embed x :=
  funext ((Rat.castHom ℝ).map_mulVec S.projector x)

theorem point_cast (x : J × J → ℚ) : realMat (S.query x) = S.point (embed x) := by
  ext i j
  rw [point, ← S.projector_cast]
  simp only [realMat, query, lift, Matrix.map_apply, Matrix.of_apply, Rat.cast_add, embed]

theorem point_lift (hv : S.Valid) {Z : Matrix J J ℝ} (hz : Z ∈ S.plane) :
    ∃ z : J × J → ℝ, S.point z = Z ∧ z ⬝ᵥ z = dist Z (realMat S.center) ^ 2 := by
  let z : J × J → ℝ := fun p => Z p.1 p.2 - (S.center p.1 p.2 : ℝ)
  have hZ : S.lift z = Z := by
    ext i j
    simp [lift, z]
  have hp : realMat S.projector *ᵥ z = z :=
    Project.proj_fix S.gram z ((S.gram_kernel hv z).mpr (by rw [hZ]; exact hz))
  refine ⟨z, by rw [point, hp, hZ], ?_⟩
  rw [dist_eq_norm, slack_frobenius_sq, dotProduct, Fintype.sum_prod_type]
  simp only [realMat, Matrix.map_apply, z, pow_two]

private theorem self_adjoint (x y : J × J → ℝ) :
    (realMat S.projector *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (realMat S.projector *ᵥ y) := by
  have hs : (realMat S.projector).IsSymm :=
    (Project.proj_symm S.gram S.gram_symm).map (Rat.cast : ℚ → ℝ)
  rw [dotProduct_mulVec, ← vecMul_transpose, hs.eq]

private theorem nonexpansive (x : J × J → ℝ) :
    (realMat S.projector *ᵥ x) ⬝ᵥ (realMat S.projector *ᵥ x) ≤ x ⬝ᵥ x := by
  let u := realMat S.projector *ᵥ x
  have hu : realMat S.projector *ᵥ u = u := Project.proj_fix S.gram u (S.in_kernel x)
  have he : u ⬝ᵥ u = x ⬝ᵥ u := (S.self_adjoint x u).trans (by rw [hu])
  have hp : 0 ≤ (x - u) ⬝ᵥ (x - u) := sum_nonneg fun i _ => mul_self_nonneg ((x - u) i)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm u x, he] at hp
  change u ⬝ᵥ u ≤ x ⬝ᵥ x
  linarith only [hp, he]

omit [Fintype I] [Fintype J] [DecidableEq J] in
private theorem lift_sub (x y : J × J → ℝ) (i j : J) :
    S.lift x i j - S.lift y i j = (x - y) (i,j) := by
  simp [lift]

theorem point_dist (x y : J × J → ℝ) :
    dist (S.point x) (S.point y) ^ 2 ≤ (x - y) ⬝ᵥ (x - y) := by
  refine le_trans (le_of_eq ?_) (S.nonexpansive (x - y))
  rw [dist_eq_norm, slack_frobenius_sq, mulVec_sub]
  conv_rhs => rw [dotProduct, Fintype.sum_prod_type]
  simp only [point, lift_sub, pow_two]

theorem pullback_eval (G : Matrix J J ℚ) (x y : J × J → ℝ) :
    embed (S.pullback G) ⬝ᵥ (y - x) = (realMat G * (S.point y - S.point x)).trace := by
  rw [pullback, projector_cast, self_adjoint, dotProduct, Fintype.sum_prod_type, Finset.sum_comm,
    mulVec_sub]
  simp only [trace, diag_apply, Matrix.mul_apply, Matrix.sub_apply, point, lift_sub,
    realMat, Matrix.map_apply, embed]

end SmoothedSDP.Weak.Slice
