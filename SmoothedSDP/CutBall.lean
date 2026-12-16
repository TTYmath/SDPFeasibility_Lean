import SmoothedSDP.WeakGeometry

/-!
# A relative ball of near-optimal points

Move any feasible competitor a small fraction of the way toward the
given center. The same homothety sends the whole relative inner ball
to a feasible ball where the objective increases by at most 2⁻ᵏ.
-/

namespace SmoothedSDP.Weak.Slice
open Matrix Finset
open scoped Matrix.Norms.Frobenius

variable {I J : Type} [Fintype J] (S : Slice I J) (k : ℕ)

/-- A rational upper bound on the Frobenius Lipschitz constant. -/
def lip : ℚ := 1 + ∑ i, ∑ j, |S.objective i j|

/-- Radius of the relative ball for objective accuracy 2⁻ᵏ. -/
def radius : ℚ :=
  S.inner * (((2 : ℚ)^k)⁻¹ / (2 * S.lip * S.outer + ((2 : ℚ)^k)⁻¹))

theorem lip_pos : 0 < S.lip :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

theorem radius_pos (hv : S.Valid) : 0 < S.radius k := by
  have hi := hv.positive
  have ho := hi.trans_le hv.ordered
  have hl := S.lip_pos
  unfold radius
  positivity

theorem radius_le (hv : S.Valid) : S.radius k ≤ S.outer := by
  have hi := hv.positive
  have ho := hi.trans_le hv.ordered
  have hl := S.lip_pos
  refine le_trans (mul_le_of_le_one_right hi.le ?_) hv.ordered
  rw [div_le_iff₀ (by positivity), one_mul]
  exact le_add_of_nonneg_left (by positivity)

private theorem entry_le (Y M : Matrix J J ℝ) (i j : J) :
    |Y i j - M i j| ≤ dist Y M := by
  rw [dist_eq_norm, ← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, slack_frobenius_sq]
  refine (single_le_sum (f := fun l => (Y i l - M i l)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans ?_
  exact single_le_sum (f := fun l => ∑ u, (Y l u - M l u)^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)

theorem value_le (Y M : Matrix J J ℝ) :
    S.value Y ≤ S.value M + (S.lip : ℝ) * dist Y M := by
  rw [add_comm, ← sub_le_iff_le_add, value, value, ← trace_sub, ← Matrix.mul_sub]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.sub_apply,
    lip, Rat.cast_add, Rat.cast_one, Rat.cast_sum, Rat.cast_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    dist_nonneg)
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun j _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (entry_le Y M j i) (abs_nonneg _)

private theorem plane_translate {A B C : Matrix J J ℝ}
    (ha : A ∈ S.plane) (hb : B ∈ S.plane) (hc : C ∈ S.plane) (r : ℝ) :
    A + r • (B - C) ∈ S.plane := by
  refine ⟨ha.1.add ((hb.1.sub hc.1).smul r), fun i => ?_⟩
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, trace_add, trace_smul, trace_sub,
    ha.2, hb.2, hc.2, sub_self, smul_zero, add_zero]

private theorem interpolate {M X : Matrix J J ℝ} (hm : M ∈ S.feasible)
    (hx : X ∈ S.feasible) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    M + t • (X - M) ∈ S.feasible := by
  refine ⟨S.plane_translate hm.1 hx.1 hm.1 t, ?_⟩
  have hM : M.PosSemidef := hm.2
  have hX : X.PosSemidef := hx.2
  rw [show M + t • (X - M) = (1 - t) • M + t • X by module]
  exact (hM.smul (sub_nonneg.mpr ht')).add (hX.smul ht)

/-- A ball in the equality plane, uniformly for every feasible competitor. -/
theorem good_ball (hv : S.Valid) {M : Matrix J J ℝ} (hm : M ∈ S.feasible) :
    ∃ Z ∈ S.plane, dist Z (S.center.map (Rat.cast : ℚ → ℝ)) ≤ (S.outer : ℝ) ∧
      ∀ Y ∈ S.plane, dist Y Z ≤ (S.radius k : ℝ) →
        Y ∈ S.feasible ∧ S.value Y ≤ S.value M + ((2 : ℝ)^k)⁻¹ := by
  let C := S.center.map (Rat.cast : ℚ → ℝ)
  let ε := ((2 : ℝ)^k)⁻¹
  let t := ε / (2 * (S.lip : ℝ) * S.outer + ε)
  have hε : 0 < ε := by unfold ε; positivity
  have hl : 0 < (S.lip : ℝ) := by exact_mod_cast S.lip_pos
  have ho : 0 < (S.outer : ℝ) := by exact_mod_cast hv.positive.trans_le hv.ordered
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := by
    rw [show t = ε / (2 * (S.lip : ℝ) * S.outer + ε) from rfl,
      div_le_iff₀ (by positivity), one_mul]
    exact le_add_of_nonneg_left (by positivity)
  have htε : t * (2 * (S.lip : ℝ) * S.outer + ε) = ε :=
    div_mul_cancel₀ _ (by positivity)
  let Z := M + t • (C - M)
  have hz : Z ∈ S.feasible := S.interpolate hm hv.center_mem ht.le ht'
  refine ⟨Z, hz.1, Metric.mem_closedBall.mp (hv.outside hz), ?_⟩
  intro Y hy hyz
  let X := C + t⁻¹ • (Y - Z)
  have hx : X ∈ S.feasible := by
    refine hv.inside ⟨S.plane_translate hv.center_mem.1 hy hz.1 _, ?_⟩
    change X ∈ Metric.closedBall C (S.inner : ℝ)
    rw [Metric.mem_closedBall, dist_eq_norm, show X - C = t⁻¹ • (Y - Z) by
      unfold X; abel, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
      inv_mul_le_iff₀ ht, ← dist_eq_norm]
    refine hyz.trans_eq ?_
    simp only [radius, Rat.cast_mul, Rat.cast_div, Rat.cast_inv, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_add, t, ε]
    exact mul_comm _ _
  have he : Y = M + t • (X - M) := by
    have ha : X - M = C - M + t⁻¹ • (Y - Z) := by unfold X; abel
    rw [ha, smul_add, smul_inv_smul₀ ht.ne', ← add_assoc]
    change Y = Z + (Y - Z)
    abel
  refine ⟨he.symm ▸ S.interpolate hm hx ht.le ht', (S.value_le Y M).trans ?_⟩
  have hxm : dist X M ≤ 2 * (S.outer : ℝ) := by
    rw [two_mul]
    refine (dist_triangle X C M).trans (add_le_add (Metric.mem_closedBall.mp
      (hv.outside hx)) ?_)
    rw [dist_comm]
    exact Metric.mem_closedBall.mp (hv.outside hm)
  have hym : dist Y M = t * dist X M := by
    rw [he, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht, dist_eq_norm]
  rw [hym]
  refine add_le_add le_rfl (le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hxm ht.le) hl.le) ?_)
  change _ ≤ ε
  linarith only [htε, mul_pos ht hε]

end SmoothedSDP.Weak.Slice
