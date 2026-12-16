import SmoothedSDP.HighSpace
import SmoothedSDP.HighTransfer

/-!
# A fixed list of short integer pivots

Apply slab transference with a zero linear functional. Project the
ambient coordinate vectors onto the available space, scale, and round
them once. Their two signs give a common list for every input direction.
-/

noncomputable section
namespace SmoothedSDP.Translation
open Finset Real Submodule
open scoped RealInnerProductSpace

variable {p : ℕ} {W budget H : ℝ} {L : Submodule ℝ (E p)}

private theorem ball_gap (h : Available W budget L) (hH : H = W ^ (1 / 100 : ℝ)) :
    let R := 4 * ((p : ℝ) + 1) * H ^ 3
    PolarGap L 0 R R := by
  intro R z hz
  by_contra hn
  let y := L.starProjection (eu z)
  have hy : 0 < ‖y‖ := norm_pos_iff.mpr hn
  have hs : (H ^ 3)⁻¹ ≤ ‖y‖ := h.spacing hH z hn
  have hh : 0 < H := hH.symm ▸ rpow_pos_of_pos (zero_lt_one.trans h.1) _
  have hr : 0 < R := by unfold R; positivity
  have hmem : (R / ‖y‖) • y ∈ slab L 0 R R := by
    refine ⟨L.smul_mem _ (L.starProjection_apply_mem _),?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr hy),div_mul_cancel₀ _ hy.ne']
    · rw [inner_zero_left,abs_zero]
      exact hr.le
  have hb : |⟪y,(R / ‖y‖) • y⟫| ≤ 2 * p := hz _ hmem
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    div_mul_cancel₀ _ hy.ne', abs_of_pos (mul_pos hr hy)] at hb
  have hh' := (mul_le_mul_of_nonneg_left hs hr.le).trans hb
  unfold R at hh'
  rw [mul_assoc, mul_inv_cancel₀ (by positivity : H ^ 3 ≠ 0), mul_one] at hh'
  linarith only [hh',Nat.cast_nonneg (α := ℝ) p]

/-- A covering bound for the available span in Euclidean norm. -/
theorem Available.cover (h : Available W budget L) (hH : H = W ^ (1 / 100 : ℝ))
    (x : E p) (hx : x ∈ L) :
    ∃ z : Fin p → ℤ, eu z ∈ L ∧
      ‖x - eu z‖ ≤ (p : ℝ) ^ 2 * (4 * ((p : ℝ) + 1) * H ^ 3) := by
  have hh : 0 < H := hH.symm ▸ rpow_pos_of_pos (zero_lt_one.trans h.1) _
  have hr : 0 < 4 * ((p : ℝ) + 1) * H ^ 3 := by positivity
  obtain ⟨z,hz,hb,_⟩ := slab_transfer h hr hr (ball_gap h hH) x hx
  exact ⟨z,hz,hb⟩

private theorem coordinate_max (hp : 0 < p) (v : E p) :
    ∃ i, ‖v‖ ≤ (p : ℝ) * |v i| := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => |v j|) ⟨⟨0,hp⟩,mem_univ _⟩
  refine ⟨i,?_⟩
  calc
    _ ≤ ∑ j, |v j| := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
      simp only [Real.norm_eq_abs]
      exact sum_sq_le_sq_sum_of_nonneg (fun _ _ => abs_nonneg _)
    _ ≤ ∑ _ : Fin p, |v i| := sum_le_sum hi
    _ = _ := by simp

private theorem pivot_length {a : ℝ} (ha : 0 ≤ a) (hh : 1 ≤ H) :
    let D := a ^ 2 * (4 * (a + 1) * H ^ 3)
    D + 2 * (a + 1) * (D + 1) ≤ 100 * (a + 1) ^ 5 * H ^ 3 := by
  intro D
  have h₁ := one_le_pow₀ hh (n := 3)
  calc
    _ ≤ D + 2 * (a + 1) * (D + H ^ 3) := by gcongr
    _ = (a ^ 2 * (4 * (a + 1)) + 2 * (a + 1) * (a ^ 2 * (4 * (a + 1)) + 1)) *
        H ^ 3 := by unfold D; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans h₁)
      apply sub_nonneg.mp
      ring_nf
      positivity

private theorem rounded_pair {D : ℝ} (hD : 0 ≤ D) {v : E p} (hv : v ∈ L)
    (i : Fin p) (hi : ‖v‖ ≤ (p : ℝ) * |v i|) {z : E p}
    (hz : ‖(2 * ((p : ℝ) + 1) * (D + 1)) • L.starProjection
      (EuclideanSpace.single i (1 : ℝ)) - z‖ ≤ D) : ‖v‖ ≤ |⟪v,z⟫| := by
  let a := 2 * ((p : ℝ) + 1) * (D + 1)
  let w := a • L.starProjection (EuclideanSpace.single i (1 : ℝ))
  have ha : 0 ≤ a := by unfold a; positivity
  have hw : |⟪v,w⟫| = a * |v i| := by
    rw [real_inner_comm]
    unfold w
    rw [real_inner_smul_left, proj_pair _ hv, EuclideanSpace.inner_single_left]
    simp [abs_of_nonneg ha]
  have hg : (D + 1) * ‖v‖ ≤ a * |v i| := by
    refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ D + 1)).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    unfold a
    nlinarith only [hD,Nat.cast_nonneg (α := ℝ) p]
  have he : |⟪v,w - z⟫| ≤ ‖v‖ * D := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  rw [inner_sub_right] at he
  linarith only [hg,hw,he,abs_sub_abs_le_abs_sub ⟪v,w⟫ ⟪v,z⟫]

/-- The pivot list is chosen before the direction v. Only 2p choices
are needed, regardless of the dimension of the available space. -/
theorem Available.pivots (h : Available W budget L) (hH : H = W ^ (1 / 100 : ℝ))
    (hp : 0 < p) :
    ∃ e : Fin p × Bool → E p,
      (∀ i, e i ∈ L ∧ (∃ z, e i = eu z) ∧ ‖e i‖ ≤ 100 * ((p : ℝ) + 1) ^ 5 * H ^ 3) ∧
      ∀ v ∈ L, ∃ i, ‖v‖ ≤ ⟪v,e i⟫ := by
  have hh : 1 ≤ H := hH.symm ▸ one_le_rpow h.1.le (by norm_num)
  let D := (p : ℝ) ^ 2 * (4 * ((p : ℝ) + 1) * H ^ 3)
  let a := 2 * ((p : ℝ) + 1) * (D + 1)
  let w (i : Fin p) := a • L.starProjection (EuclideanSpace.single i (1 : ℝ))
  have hD : 0 ≤ D := by unfold D; positivity
  have ha : 0 ≤ a := by unfold a; positivity
  choose z hz herr using fun i : Fin p =>
    h.cover hH (w i) (L.smul_mem a (L.starProjection_apply_mem _))
  have hb (i : Fin p) : ‖eu (z i)‖ ≤ 100 * ((p : ℝ) + 1) ^ 5 * H ^ 3 := by
    have hsize : ‖w i‖ ≤ a := by
      unfold w
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
      apply mul_le_of_le_one_right ha
      exact (L.norm_starProjection_apply_le _).trans_eq
        ((PiLp.norm_single 2 (fun _ : Fin p => ℝ) i (1 : ℝ)).trans norm_one)
    have hb := norm_le_norm_sub_add (eu (z i)) (w i)
    rw [norm_sub_rev] at hb
    exact (hb.trans (add_le_add (herr i) hsize)).trans (pivot_length (Nat.cast_nonneg _) hh)
  refine ⟨fun i => if i.2 then eu (z i.1) else -eu (z i.1), ?_, ?_⟩
  · rintro ⟨i,_|_⟩
    · exact ⟨L.neg_mem (hz i),⟨-z i,by ext; simp⟩,(norm_neg _).trans_le (hb i)⟩
    · exact ⟨hz i,⟨z i,rfl⟩,hb i⟩
  · intro v hv
    obtain ⟨i,hi⟩ := coordinate_max hp v
    have hgain := rounded_pair hD hv i hi (z := eu (z i)) (herr i)
    rcases le_total 0 ⟪v,eu (z i)⟫ with hpos | hneg
    · rw [abs_of_nonneg hpos] at hgain
      exact ⟨(i,true),hgain⟩
    · rw [abs_of_nonpos hneg, ← inner_neg_right] at hgain
      exact ⟨(i,false),hgain⟩

end SmoothedSDP.Translation
