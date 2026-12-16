import SmoothedSDP.FaceLower
import SmoothedSDP.FaceUpper
import SmoothedSDP.FaceSize

/-!
# Relative Frobenius balls for the realized slack matrices

The same rational objective scale and the same two radii work on all
primal and dual faces. The logarithm of the ratio has a linear bound in
the total grid size.
-/

namespace SmoothedSDP
open Matrix
open scoped Matrix.Norms.Frobenius

variable {n m N ℓ : ℕ}

theorem faceUpper_le_sq [NeZero n] {C : ℝ} (hc : 1 ≤ C) :
    faceUpper n m C ≤ (faceBound n m C) ^ 2 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hm := Nat.cast_nonneg (α := ℝ) m
  have h₁ : (n : ℝ) + 2 * m + 2 ≤ 4 * n * ((m : ℝ) + 1) := by nlinarith
  have h₂ : (m : ℝ) + 2 ≤ 4 * n * ((m : ℝ) + 1) := by nlinarith
  have hc' : 0 ≤ C := zero_le_one.trans hc
  rw [faceUpper, faceBound, mul_pow, sq (4 * _ * _)]
  exact mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    (by nlinarith : C ≤ C ^ 2) hc' (by positivity)

private theorem slack_radii_mono {ι J : Type} [Fintype J]
    {F : EuclideanSpace ℝ ι → Matrix J J ℝ} {c : EuclideanSpace ℝ ι} {r R R' : ℝ}
    (h : SlackRadii F c r R) (hR : R ≤ R') : SlackRadii F c r R' :=
  ⟨h.1, h.2.trans (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall hR))⟩

variable (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
  (X : Fin m → Matrix (Fin n) (Fin n) ℚ)

/-- On each face the radius-1/4 relative ball lies inside the PSD slice.
The concentric radius-5D³ relative ball contains the entire slice. -/
theorem grid_slack_radii [NeZero n]
    (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian)
    (hX : ∀ i, ((X i).map (Rat.cast : ℚ → ℝ)).IsHermitian) (U : Perturbation n m ℓ) :
    let D := (faceD A₀ b (perturbedRat X U) : ℝ)
    let A := perturbed (fun i => (X i).map (Rat.cast : ℚ → ℝ)) U
    let B := A₀.map (Rat.cast : ℚ → ℝ)
    let c := fun i => (b i : ℝ)
    (∀ f : PrimalFace m, SlackRadii (primalSlack A c D f)
      (primalCenter D f) (1 / 4) (5 * D ^ 3)) ∧
    (∀ f : DualFace m, SlackRadii (dualSlack A B D f)
      (dualCenter D f) (1 / 4) (5 * D ^ 3)) := by
  intro D A B c
  obtain ⟨hp, hd⟩ := grid_face_radii A₀ b X h₀ hX U
  let C := (faceC A₀ b (perturbedRat X U) : ℝ)
  obtain ⟨hC, hb, hB, hA'⟩ := faceC_spec A₀ b (perturbedRat X U)
  have hA : ∀ l i j, |A l i j| ≤ C := by
    unfold A
    rw [← cast_perturbedRat]
    exact hA'
  have hC' : 0 ≤ C := zero_le_one.trans hC
  have hP : 0 ≤ faceUpper n m C := by unfold faceUpper; positivity
  have hR : faceUpper n m C * (5 * D) ≤ 5 * D ^ 3 := by
    have hD : D = faceBound n m C := faceD_cast A₀ b _
    rw [hD]
    have hD' : 0 ≤ faceBound n m C := by unfold faceBound; positivity
    refine (mul_le_mul_of_nonneg_right (faceUpper_le_sq hC) (by positivity)).trans ?_
    change (faceBound n m C) ^ 2 * (5 * faceBound n m C) ≤ _
    apply le_of_eq
    ring
  constructor
  · intro f
    exact slack_radii_mono (slack_radii_transport _ _ _ (by norm_num) hP
      (primal_slack_iff A c D f) (primal_slack_lower A c D f)
      (primal_slack_upper (b := c) hC hA hb D f) (hp f)) hR
  · intro f
    exact slack_radii_mono (slack_radii_transport _ _ _ (by norm_num) hP
      (dual_slack_iff A B D f) (dual_slack_lower A B D f)
      (dual_slack_upper (B := B) hC hA hB D f) (hd f)) hR



/-- The logarithm of the ratio of the radii used by `grid_slack_radii`
is at most linear in the fixed data and independent grid bits. -/
theorem grid_slack_log_ratio (hn : 1 ≤ n) (hm : 1 ≤ m) (hs : gridSize A₀ b X ℓ ≤ N)
    (U : Perturbation n m ℓ) :
    let D := (faceD A₀ b (perturbedRat X U) : ℝ)
    Real.logb 2 (5 * D ^ 3 / (1 / 4)) ≤ 36 * (N : ℝ) + 11 := by
  intro D
  obtain ⟨hD, hbound, _⟩ := faceD_grid A₀ b X hn hm hs U
  have hp : 0 < D := zero_lt_one.trans_le hD
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity),
    show 36 * (N : ℝ) + 11 = ((36 * N + 11 : ℕ) : ℝ) by push_cast; rfl,
    Real.rpow_natCast]
  calc
    _ = 20 * D ^ 3 := by ring
    _ ≤ (2 : ℝ) ^ 5 * ((2 : ℝ) ^ (12 * N + 2)) ^ 3 :=
      mul_le_mul (by norm_num) (pow_le_pow_left₀ hp.le hbound _) (by positivity) (by positivity)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega

end SmoothedSDP
