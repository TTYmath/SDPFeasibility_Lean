import SmoothedSDP.FaceSlack
import Mathlib.Analysis.Matrix.Normed

/-!
# Free-coordinate distances and relative balls in the slack image

The lower scalar slacks recover the coordinate differences exactly.
Distances in the matrix image use the Frobenius norm.
-/

namespace SmoothedSDP
open Matrix Finset
open scoped Matrix.Norms.Frobenius

variable {n m : ℕ} {ι J : Type} [Fintype ι] [Fintype J]

private theorem diag_lower (u v : EuclideanSpace ℝ ι)
    (M N : Matrix J J ℝ) (e : ι ↪ J)
    (h : ∀ i, M (e i) (e i) - N (e i) (e i) = u i - v i) :
    ‖u - v‖ ^ 2 ≤ ∑ i, ∑ j, (M i j - N i j) ^ 2 := by
  calc
    _ = ∑ i ∈ univ.map e, (M i i - N i i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, sum_map]
      simp only [h, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ i, (M i i - N i i) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ ≤ _ := sum_le_sum fun i _ => single_le_sum
      (f := fun j => (M i j - N i j) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem primal_slack_lower (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ)
    (D : ℝ) (f : PrimalFace m) (u v : EuclideanSpace ℝ (Fin m)) :
    ‖u - v‖ ^ 2 ≤ ∑ i, ∑ j,
      (primalSlack A b D f u i j - primalSlack A b D f v i j) ^ 2 := by
  refine diag_lower u v _ _ ⟨fun i => Sum.inr (some (i, false)), by
    intro i j h; simpa using h⟩ ?_
  intro i
  simp [primalSlack, primalScalars, faceBoxSlack]

theorem dual_slack_lower (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (D : ℝ) (f : DualFace m)
    (u v : EuclideanSpace ℝ (Option (Fin m))) :
    ‖u - v‖ ^ 2 ≤ ∑ i, ∑ j,
      (dualSlack A B D f u i j - dualSlack A B D f v i j) ^ 2 := by
  refine diag_lower u v _ _ ⟨fun i => Sum.inr (i, false), by
    intro i j h; simpa using h⟩ ?_
  intro i
  simp [dualSlack, faceBoxSlack]

theorem slack_frobenius_sq (M N : Matrix J J ℝ) :
    ‖M - N‖ ^ 2 = ∑ i, ∑ j, (M i j - N i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Matrix.sub_apply, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  exact Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

/-- Inner and outer closed balls relative to the range of the slack map.
The feasible image is the intersection of this range with the PSD cone. -/
def SlackRadii (F : EuclideanSpace ℝ ι → Matrix J J ℝ)
    (c : EuclideanSpace ℝ ι) (r R : ℝ) : Prop :=
  Set.range F ∩ Metric.closedBall (F c) r ⊆ Set.range F ∩ {M | M.PosSemidef} ∧
    Set.range F ∩ {M | M.PosSemidef} ⊆ Set.range F ∩ Metric.closedBall (F c) R

theorem slack_radii_transport (F : EuclideanSpace ℝ ι → Matrix J J ℝ)
    (S : Set (EuclideanSpace ℝ ι)) (c : EuclideanSpace ℝ ι) {r R P : ℝ}
    (hr : 0 ≤ r) (hP : 0 ≤ P)
    (hs : ∀ x, (F x).PosSemidef ↔ x ∈ S)
    (hl : ∀ u v, ‖u - v‖ ^ 2 ≤ ∑ i, ∑ j, (F u i j - F v i j) ^ 2)
    (hu : ∀ u v, (∑ i, ∑ j, (F u i j - F v i j) ^ 2) ≤ (P * ‖u - v‖) ^ 2)
    (hb : Metric.closedBall c r ⊆ S ∧ S ⊆ Metric.closedBall c R) :
    SlackRadii F c r (P * R) := by
  constructor
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    refine ⟨⟨x, rfl⟩, (hs x).mpr (hb.1 ?_)⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
    apply (sq_le_sq₀ (norm_nonneg _) hr).mp
    refine (hl x c).trans ?_
    rw [← slack_frobenius_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hx _
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    refine ⟨⟨x, rfl⟩, ?_⟩
    have hx' := hb.2 ((hs x).mp hx)
    rw [Metric.mem_closedBall, dist_eq_norm] at hx' ⊢
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hx' hP)
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hP (norm_nonneg _))).mp
    rw [slack_frobenius_sq]
    exact hu x c

end SmoothedSDP
