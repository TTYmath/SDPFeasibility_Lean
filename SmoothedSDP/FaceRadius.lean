import SmoothedSDP.FaceRadiusCoordinates

/-!
# Inner and outer balls for the box SDPs in Appendix A

In the free Euclidean coordinates the objective slot is centered at
−3D/2. The other coordinates have their respective box midpoints.
The uniform objective estimate on the box implies feasibility throughout
the inner ball.
-/

noncomputable section
namespace SmoothedSDP
open Sign Matrix Finset

variable {n m : ℕ} {C : ℝ}

/-- The Euclidean center with one slot reserved for the objective. -/
def faceCenter {ι : Type} [Fintype ι] [DecidableEq ι] (D : ℝ) (s : ι) (mid : ι → ℝ) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => if i = s then -3 * D / 2 else mid i)

def primalCenter (D : ℝ) (f : PrimalFace m) := faceCenter D f.1 (fun _ => 0)

def dualCenter (D : ℝ) (f : DualFace m) :=
  faceCenter D (dualSlot f) (fun i => i.elim (1 / 2) (fun _ => 0))

section Balls

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℝ} {s : ι} {mid : ι → ℝ}
  {u : EuclideanSpace ℝ ι}

private theorem inner_box (hD : 1 ≤ D)
    (hu : u ∈ Metric.closedBall (faceCenter D s mid) (1 / 4)) :
    |u s| ≤ 2 * D ∧ u s ≤ -D ∧ ∀ i, i ≠ s → |u i - mid i| ≤ 1 / 4 := by
  have h (i : ι) : |u i - (if i = s then -3 * D / 2 else mid i)| ≤ 1 / 4 := by
    have hi := (PiLp.dist_apply_le u (faceCenter D s mid) i).trans
      (Metric.mem_closedBall.mp hu)
    rw [Real.dist_eq] at hi
    exact hi
  have hw := h s
  rw [if_pos rfl, abs_le] at hw
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, fun i hi => ?_⟩
  simpa only [if_neg hi] using h i

private theorem outer_box (hD : (Fintype.card ι : ℝ) ≤ D) (hw : |u s| ≤ 2 * D)
    (hb : ∀ i, i ≠ s → |u i - mid i| ≤ 1) :
    u ∈ Metric.closedBall (faceCenter D s mid) (5 * D) := by
  have hD₀ := (Nat.cast_nonneg _).trans hD
  rw [Metric.mem_closedBall, dist_eq_norm]
  calc
    _ ≤ ∑ i, |(u - faceCenter D s mid) i| := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
      simp only [Real.norm_eq_abs]
      exact sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
    _ ≤ ∑ i, ((1 : ℝ) + if i = s then 4 * D else 0) := by
      refine sum_le_sum fun i _ => ?_
      simp only [PiLp.sub_apply, faceCenter]
      by_cases hi : i = s
      · subst i
        rw [if_pos rfl, if_pos rfl, abs_le]
        obtain ⟨hl, hr⟩ := abs_le.mp hw
        constructor <;> linarith
      · simpa only [if_neg hi, add_zero] using hb i hi
    _ ≤ 5 * D := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
        sum_ite_eq', if_pos (mem_univ _)]
      linarith

end Balls

private theorem dual_center_inner (f : DualFace m) {D : ℝ}
    {u : EuclideanSpace ℝ (Option (Fin m))} (hD : 1 ≤ D)
    (hu : u ∈ Metric.closedBall (dualCenter D f) (1 / 4)) :
    |u (dualSlot f)| ≤ 2 * D ∧ u (dualSlot f) ≤ -D ∧ onDualFace f (dualFacePoint f u) := by
  obtain ⟨hw, hlow, h⟩ := inner_box hD hu
  refine ⟨hw, hlow, ?_⟩
  cases f with
  | none =>
    refine ⟨zero_le_one, le_rfl, fun j => ?_, rfl⟩
    have hj : |u (some j) - 0| ≤ 1 / 4 := h (some j) (by simp [dualSlot])
    rw [sub_zero] at hj
    exact hj.trans (by norm_num)
  | some f =>
    have ht : |u none - 1 / 2| ≤ 1 / 4 := h none (by simp [dualSlot])
    obtain ⟨htl, htr⟩ := abs_le.mp ht
    simp only [onDualFace, dualFacePoint]
    refine ⟨by linarith, by linarith, fun j => ?_, rfl⟩
    by_cases hj : j = f.1
    · rw [if_pos hj]
      split <;> simp
    · have hj' : |u (some j) - 0| ≤ 1 / 4 := h (some j) (by simp [dualSlot, hj])
      rw [sub_zero] at hj'
      rw [if_neg hj]
      exact hj'.trans (by norm_num)

private theorem dual_center_outer (f : DualFace m) {D : ℝ}
    {u : EuclideanSpace ℝ (Option (Fin m))} (hD : (m : ℝ) + 1 ≤ D)
    (hw : |u (dualSlot f)| ≤ 2 * D) (hz : onDualFace f (dualFacePoint f u)) :
    u ∈ Metric.closedBall (dualCenter D f) (5 * D) := by
  refine outer_box (by simpa only [Fintype.card_option, Fintype.card_fin, Nat.cast_add,
    Nat.cast_one] using hD) hw ?_
  intro i hi
  cases f with
  | none =>
    cases i with
    | none => exact (hi rfl).elim
    | some j =>
      change |u (some j) - 0| ≤ 1
      rw [sub_zero]
      exact hz.2.2.1 j
  | some f =>
    cases i with
    | none =>
      have ht : 0 ≤ u none := hz.1
      have ht' : u none ≤ 1 := hz.2.1
      change |u none - 1 / 2| ≤ 1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    | some j =>
      have hj : j ≠ f.1 := fun he => hi (congrArg some he)
      have hb := hz.2.2.1 j
      change |u (some j) - 0| ≤ 1
      simpa only [dualFacePoint, if_neg hj, sub_zero] using hb

variable [NeZero n] {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
  (hA : ∀ i, (A i).IsHermitian) (hB : B.IsHermitian) (b : Fin m → ℝ)

theorem faceBound_dim (n m : ℕ) [NeZero n] (hc : 1 ≤ C) :
    (m : ℝ) + 1 ≤ faceBound n m C := by
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hc)
  exact le_mul_of_one_le_left (by positivity) (by linarith only [hn])

include hA in
/-- The primal SDP on each signed face contains the radius-1/4 ball
and is contained in the concentric radius-5D ball. -/
theorem primal_face_radii (hc : 1 ≤ C) (hf : ∀ l i j, |A l i j| ≤ C)
    (hb : ∀ i, |b i| ≤ C) (f : PrimalFace m) :
    let D := faceBound n m C
    Metric.closedBall (primalCenter D f) (1 / 4) ⊆ primalFaceDomain A b D f ∧
      primalFaceDomain A b D f ⊆ Metric.closedBall (primalCenter D f) (5 * D) := by
  intro D
  have hD := faceBound_dim n m hc
  constructor
  · intro u hu
    obtain ⟨hw, hlow, h⟩ := inner_box (le_trans (by simp) hD) hu
    have hx : onPrimalFace f (primalFacePoint f u) := by
      refine ⟨fun i => ?_, by simp [primalFacePoint]⟩
      by_cases hi : i = f.1
      · rw [primalFacePoint, if_pos hi]
        split <;> simp
      · rw [primalFacePoint, if_neg hi]
        simpa only [sub_zero] using (h i hi).trans (by norm_num : (1 : ℝ) / 4 ≤ 1)
    have hn := (primal_face_iff _).mp ⟨f, hx⟩
    have hobj := hlow.trans (abs_le.mp (primal_box_bound hA b hc hf hb _ hn.le)).1
    obtain ⟨he, hs⟩ := le_min_iff.mp hobj
    exact ⟨hw, hx, (shift_iff (pencil_symm hA _) _).mpr he, hs⟩
  · rintro u ⟨hw, hx, _⟩
    refine outer_box ?_ hw ?_
    · rw [Fintype.card_fin]
      exact (le_add_of_nonneg_right zero_le_one).trans hD
    · intro i hi
      simpa only [primalFacePoint, if_neg hi, sub_zero] using hx.1 i

include hA hB in
/-- The same two radii hold for all dual faces, including t = 1. -/
theorem dual_face_radii (hc : 1 ≤ C) (hf : ∀ l i j, |A l i j| ≤ C)
    (h₀ : ∀ i j, |B i j| ≤ C) (f : DualFace m) :
    let D := faceBound n m C
    Metric.closedBall (dualCenter D f) (1 / 4) ⊆ dualFaceDomain A B D f ∧
      dualFaceDomain A B D f ⊆ Metric.closedBall (dualCenter D f) (5 * D) := by
  intro D
  have hD := faceBound_dim n m hc
  constructor
  · intro u hu
    obtain ⟨hw, hlow, hz⟩ := dual_center_inner f (le_trans (by simp) hD) hu
    have hn := (dual_face_iff _).mp ⟨f, hz⟩
    have he := hlow.trans (abs_le.mp (dual_box_bound hA hB hc hf h₀ _ hn.1.le)).1
    exact ⟨hw, hz, (shift_iff ((hB.smul (k := (dualFacePoint f u).1) (star_trivial _)).add
      (pencil_symm hA (dualFacePoint f u).2)) _).mpr he⟩
  · rintro u ⟨hw, hz, _⟩
    exact dual_center_outer f hD hw hz

end SmoothedSDP
