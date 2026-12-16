import SmoothedSDP.WeakPlane

/-!
# Relative Frobenius balls and the weak optimization objective

For the equality description, membership of the center and both radii
follow from the balls in the image of the slack map. Minimizing the
upper objective slack recovers the maximum of the original variable.
-/

namespace SmoothedSDP.Weak
open Matrix
open scoped Matrix.Norms.Frobenius

variable {I J ι : Type} [Fintype J]

/-- Geometric and rational input hypotheses for weak SDP minimization. -/
structure Slice.Valid (S : Slice I J) : Prop where
  lhs_symm : ∀ i, (S.lhs i).IsSymm
  objective_symm : S.objective.IsSymm
  center_symm : S.center.IsSymm
  positive : 0 < S.inner
  ordered : S.inner ≤ S.outer
  center_mem : S.center.map (Rat.cast : ℚ → ℝ) ∈ S.feasible
  inside : S.plane ∩ Metric.closedBall (S.center.map (Rat.cast : ℚ → ℝ)) (S.inner : ℝ) ⊆ S.feasible
  outside : S.feasible ⊆ Metric.closedBall (S.center.map (Rat.cast : ℚ → ℝ)) (S.outer : ℝ)

/-- A rational feasible output within 2⁻ᵏ of every feasible competitor. -/
def Slice.Solves (S : Slice I J) (k : ℕ) (Y : Matrix J J ℚ) : Prop :=
  Y.map (Rat.cast : ℚ → ℝ) ∈ S.feasible ∧
    ∀ M ∈ S.feasible, ((S.objective * Y).trace : ℝ) ≤ S.value M + ((2 : ℝ) ^ k)⁻¹

def Slice.estimate (S : Slice I J) (D : ℚ) (Y : Matrix J J ℚ) : ℚ :=
  2 * D - (S.objective * Y).trace

theorem Slice.value_cast (S : Slice I J) (Y : Matrix J J ℚ) :
    ((S.objective * Y).trace : ℝ) = S.value (Y.map (Rat.cast : ℚ → ℝ)) := by
  simp [Slice.value, Matrix.trace, Matrix.mul_apply, Rat.cast_sum]

theorem Slice.Solves.approx {S : Slice I J} {k : ℕ} {Y : Matrix J J ℚ} {D : ℚ}
    {V : Set ℝ} (h : S.Solves k Y)
    (hV : (fun M => 2 * (D : ℝ) - S.value M) '' S.feasible = V)
    (hx : ∃ x, IsGreatest V x) :
    ApproxMax V (S.estimate D Y) ((2 : ℝ) ^ k)⁻¹ := by
  obtain ⟨x, hmax⟩ := hx
  refine ⟨x, hmax, ?_⟩
  have hy := hmax.2 (show 2 * (D : ℝ) - S.value (Y.map (Rat.cast : ℚ → ℝ)) ∈ V by
    rw [← hV]; exact Set.mem_image_of_mem _ h.1)
  rw [← hV] at hmax
  obtain ⟨M, hM, rfl⟩ := hmax.1
  have hle := h.2 M hM
  rw [S.value_cast] at hle
  rw [Slice.estimate, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, S.value_cast, abs_le]
  dsimp only at hy ⊢
  exact ⟨by linarith only [hle], (sub_nonpos.mpr hy).trans (by positivity)⟩

variable [DecidableEq J] [Fintype ι] [DecidableEq ι]
  (Fq : (ι → ℚ) → Matrix J J ℚ) (F : EuclideanSpace ℝ ι → Matrix J J ℝ)
  (lower : ι → J) (c : ι → ℚ) (o : J) (D : ℚ)

/-- Eliminate the parameters and transfer the two relative balls to
the affine plane given by the explicit rational trace equations. -/
theorem makeSlice_valid
    (hF : ∀ u, (Fq u).map (Rat.cast : ℚ → ℝ) = F (WithLp.toLp 2 (fun i => (u i : ℝ))))
    (ha : ∀ (x y : EuclideanSpace ℝ ι) (r s : ℝ), r + s = 1 →
      F (r • x + s • y) = r • F x + s • F y)
    (hs : ∀ u, (F u).IsSymm)
    (hl : ∀ u i, F u (lower i) (lower i) - F 0 (lower i) (lower i) = u i)
    (hD : 1 ≤ (D : ℝ))
    (hr : SlackRadii F (WithLp.toLp 2 (fun i => (c i : ℝ))) (1 / 4) (5 * (D : ℝ) ^ 3)) :
    (makeSlice Fq lower c o D).Valid ∧ (makeSlice Fq lower c o D).plane = Set.range F := by
  have hp := plane_eq_range Fq lower F hF ha hs hl c o D
  have hc : (Fq c).IsSymm := by
    have hh : ((Fq c).map (Rat.cast : ℚ → ℝ)).IsSymm := by rw [hF]; exact hs _
    ext i j
    exact Rat.cast_injective (α := ℝ) (hh.apply i j)
  refine ⟨⟨equation_symm Fq lower, unit_symm o, hc, by change (0 : ℚ) < 1 / 4; norm_num,
    ?_, ?_, ?_, ?_⟩, hp⟩
  · change (1 : ℚ) / 4 ≤ 5 * D ^ 3
    have hd : (1 : ℚ) ≤ D := by exact_mod_cast hD
    linarith only [one_le_pow₀ hd (n := 3)]
  · rw [Slice.feasible, hp]
    change (Fq c).map (Rat.cast : ℚ → ℝ) ∈ _
    rw [hF]
    exact hr.1 ⟨Set.mem_range_self _, Metric.mem_closedBall_self (by norm_num)⟩
  · rw [Slice.feasible, hp]
    simp only [makeSlice, hF, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact hr.1
  · rw [Slice.feasible, hp]
    simp only [makeSlice, hF, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
    exact hr.2.trans Set.inter_subset_right

theorem makeSlice_values (s : ι)
    (hp : (makeSlice Fq lower c o D).plane = Set.range F)
    (ho : ∀ u, F u o o = 2 * (D : ℝ) - u s) :
    (fun M => 2 * (D : ℝ) - (makeSlice Fq lower c o D).value M) ''
        (makeSlice Fq lower c o D).feasible =
      (fun u : EuclideanSpace ℝ ι => u s) '' {u | (F u).PosSemidef} := by
  rw [Slice.feasible, hp]
  have h (u) : 2 * (D : ℝ) - (makeSlice Fq lower c o D).value (F u) = u s := by
    change 2 * (D : ℝ) - ((unit o o).map (Rat.cast : ℚ → ℝ) * F u).trace = _
    rw [trace_unit, ho, sub_sub_cancel]
  ext w
  constructor
  · rintro ⟨_, ⟨⟨u, rfl⟩, hu⟩, rfl⟩
    exact ⟨u, hu, (h u).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨F u, ⟨Set.mem_range_self _, hu⟩, h u⟩

end SmoothedSDP.Weak
