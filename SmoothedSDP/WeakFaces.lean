import SmoothedSDP.WeakOracle

/-!
# Verification of the weak SDP hypotheses for the actual faces

All data in the slice come from the same rational input. These
reductions apply to ordinary inputs and hence also to every rational
realization of a perturbation.
-/

namespace SmoothedSDP
open Matrix Weak
open scoped Matrix.Norms.Frobenius

variable {n m : ℕ} [NeZero n]
  (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (X : Fin m → Matrix (Fin n) (Fin n) ℚ)
  (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian)
  (hX : ∀ i, ((X i).map (Rat.cast : ℚ → ℝ)).IsHermitian)

private theorem face_scale_le :
    1 ≤ (faceD A₀ b X : ℝ) := by
  rw [faceD_cast]
  exact le_trans (by simp) (faceBound_dim n m (faceC_spec A₀ b X).1)

private theorem face_relative {ι J : Type} [Fintype ι] [Fintype J]
    (F : EuclideanSpace ℝ ι → Matrix J J ℝ) (S : Set (EuclideanSpace ℝ ι))
    (c : EuclideanSpace ℝ ι)
    (hs : ∀ x, (F x).PosSemidef ↔ x ∈ S)
    (hl : ∀ u v, ‖u - v‖ ^ 2 ≤ ∑ i, ∑ j, (F u i j - F v i j) ^ 2)
    (hu : ∀ u v, (∑ i, ∑ j, (F u i j - F v i j) ^ 2) ≤
      (faceUpper n m (faceC A₀ b X : ℝ) * ‖u - v‖) ^ 2)
    (hb : Metric.closedBall c (1 / 4) ⊆ S ∧ S ⊆ Metric.closedBall c (5 * (faceD A₀ b X : ℝ))) :
    SlackRadii F c (1 / 4) (5 * (faceD A₀ b X : ℝ) ^ 3) := by
  have hc := (faceC_spec A₀ b X).1
  have hc₀ := zero_le_one.trans hc
  have hD := zero_le_one.trans (face_scale_le A₀ b X)
  have hP : 0 ≤ faceUpper n m (faceC A₀ b X : ℝ) := by unfold faceUpper; positivity
  have hr := slack_radii_transport _ _ _ (by norm_num) hP hs hl hu hb
  refine ⟨hr.1, hr.2.trans (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall
    ?_))⟩
  have hh : faceUpper n m (faceC A₀ b X : ℝ) ≤ (faceD A₀ b X : ℝ) ^ 2 := by
    rw [faceD_cast]; exact faceUpper_le_sq hc
  exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring)

include hX h₀ in
theorem primalSlice_geometry (f : PrimalFace m) :
    let S := primalSlice A₀ b X f
    S.Valid ∧
      (fun M => 2 * (faceD A₀ b X : ℝ) - S.value M) '' S.feasible = primalSlackValues A₀ b X f ∧
      ∃ x, IsGreatest (primalSlackValues A₀ b X f) x := by
  let A := fun i => (X i).map (Rat.cast : ℚ → ℝ)
  let c := fun i => (b i : ℝ)
  let D := (faceD A₀ b X : ℝ)
  let F := primalSlack A c D f
  let lo := fun i => (Sum.inr (some (i, false)) : PrimalIndex n m)
  let o := (Sum.inr (some (f.1, true)) : PrimalIndex n m)
  have hsymm (u) : (F u).IsSymm := by
    apply isHermitian_iff_isSymm.mp
    exact IsHermitian.fromBlocks ((Sign.pencil_symm hX _).sub
      (isHermitian_one.smul (star_trivial _))) (by simp) (isHermitian_diagonal _)
  have hl (u i) : F u (lo i) (lo i) - F 0 (lo i) (lo i) = u i := by
    simp [F, lo, primalSlack, primalScalars, faceBoxSlack]
  obtain ⟨hc, hb, _, hf⟩ := faceC_spec A₀ b X
  have hr := face_relative A₀ b X F _ _ (primal_slack_iff A c D f)
    (primal_slack_lower A c D f) (primal_slack_upper (b := c) hc hf hb D f)
    ((rational_face_radii A₀ b X h₀ hX).1 f)
  obtain ⟨hv, hp⟩ := makeSlice_valid (primalSlackRat A₀ b X f) F lo
    (primalCenterRat A₀ b X f) o (faceD A₀ b X) (primalSlackRat_cast A₀ b X f)
    (fun u v _ _ h => primal_slack_affine A c D f u v h) hsymm hl (face_scale_le A₀ b X)
    (by rw [primalCenterRat_cast]; exact hr)
  refine ⟨hv, makeSlice_values _ F _ _ _ _ f.1 hp ?_, ?_⟩
  · intro u
    simp [F, primalSlack, primalScalars, faceBoxSlack, primalIntervals, D]
  · rw [primalSlackValues_eq, faceD_cast]
    exact primal_face_max hX c _ (primal_box_bound hX c hc hf hb) f

include hX h₀ in
theorem dualSlice_geometry (f : DualFace m) :
    let S := dualSlice A₀ b X f
    S.Valid ∧
      (fun M => 2 * (faceD A₀ b X : ℝ) - S.value M) '' S.feasible = dualSlackValues A₀ b X f ∧
      ∃ x, IsGreatest (dualSlackValues A₀ b X f) x := by
  let A := fun i => (X i).map (Rat.cast : ℚ → ℝ)
  let B := A₀.map (Rat.cast : ℚ → ℝ)
  let D := (faceD A₀ b X : ℝ)
  let F := dualSlack A B D f
  let lo := fun i => (Sum.inr (i, false) : DualIndex n m)
  let o := (Sum.inr (dualSlot f, true) : DualIndex n m)
  have hsymm (u) : (F u).IsSymm := by
    apply isHermitian_iff_isSymm.mp
    exact IsHermitian.fromBlocks (((h₀.smul (star_trivial _)).add
      (Sign.pencil_symm hX _)).sub (isHermitian_one.smul (star_trivial _)))
      (by simp) (isHermitian_diagonal _)
  have hl (u i) : F u (lo i) (lo i) - F 0 (lo i) (lo i) = u i := by
    simp [F, lo, dualSlack, faceBoxSlack]
  obtain ⟨hc, _, hB, hf⟩ := faceC_spec A₀ b X
  have hr := face_relative A₀ b X F _ _ (dual_slack_iff A B D f) (dual_slack_lower A B D f)
    (dual_slack_upper (B := B) hc hf hB D f) ((rational_face_radii A₀ b X h₀ hX).2 f)
  obtain ⟨hv, hp⟩ := makeSlice_valid (dualSlackRat A₀ b X f) F lo
    (dualCenterRat A₀ b X f) o (faceD A₀ b X) (dualSlackRat_cast A₀ b X f)
    (fun u v _ _ h => dual_slack_affine A B D f u v h) hsymm hl (face_scale_le A₀ b X)
    (by rw [dualCenterRat_cast]; exact hr)
  refine ⟨hv, makeSlice_values _ F _ _ _ _ (dualSlot f) hp ?_, ?_⟩
  · intro u
    simp [F, dualSlack, faceBoxSlack, dualIntervals, D]
  · rw [dualSlackValues_eq, faceD_cast]
    exact dual_face_max hX h₀ _ (fun z hz _ => dual_box_bound hX h₀ hc hf hB z hz) f

end SmoothedSDP
