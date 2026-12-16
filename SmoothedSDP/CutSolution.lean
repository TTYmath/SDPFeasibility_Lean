import SmoothedSDP.CutSelect
import SmoothedSDP.CutValid
import SmoothedSDP.CutProjection
import SmoothedSDP.CutOracle
import SmoothedSDP.CutBall

/-!
# Selecting a rational weak SDP solution

For each feasible competitor, lift its ball of near-optimal points into
ambient coordinates. A covering query gives a feasible matrix whose
objective is no larger than the value at the corresponding point. The
center supplies a first competitor, so the list has a feasible minimizer.
-/

noncomputable section
namespace SmoothedSDP.Weak.Slice
open Matrix Ellipsoid Uniform
open scoped Matrix.Norms.Frobenius

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] [Code J] (S : Slice I J)

def select {t : ℕ} (X : Fin (t + 1) → J × J → ℚ) : Matrix J J ℚ :=
  Uniform.pick (fun i => S.query (X i)) (fun i => Cut.bad (S.query (X i)))
    (fun i => (S.objective * S.query (X i)).trace)

private theorem good_query {t b k : ℕ} {X : Fin (t + 1) → J × J → ℚ}
    (hv : S.Valid) (hr : ((2 : ℝ) ^ b)⁻¹ ≤ (S.radius k : ℝ))
    (hR : (S.outer : ℝ) ≤ (2 : ℝ) ^ b) (hc : Ellipsoid.Covers S.oracle X b)
    {M : Matrix J J ℝ} (hm : M ∈ S.feasible) :
    ∃ i, Cut.bad (S.query (X i)) = false ∧
      ((S.objective * S.query (X i)).trace : ℝ) ≤ S.value M + ((2 : ℝ) ^ k)⁻¹ := by
  obtain ⟨Z, hZ, hdist, hball⟩ := S.good_ball k hv hm
  obtain ⟨z, hz, hlen⟩ := S.point_lift hv hZ
  have hbound : z ⬝ᵥ z ≤ ((2 : ℝ) ^ b) ^ 2 :=
    hlen.trans_le (pow_le_pow_left₀ dist_nonneg (hdist.trans hR) 2)
  obtain ⟨i, w, hw, hcut⟩ := hc z hbound
  have hd : dist (S.point w) Z ≤ (S.radius k : ℝ) := by
    rw [← hz]
    exact ((sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ ((2 : ℝ) ^ b)⁻¹)).mp
      ((S.point_dist w z).trans hw)).trans hr
  obtain ⟨hy, hval⟩ := hball (S.point w) (S.point_mem hv w) hd
  rw [oracle, S.pullback_eval, ← S.point_cast] at hcut
  obtain ⟨hi, hle⟩ := Cut.cut_imp (S.query (X i)) S hy hcut
  exact ⟨i, hi, hle.trans hval⟩

theorem select_solves [Nonempty J] {t b k : ℕ} {X : Fin (t + 1) → J × J → ℚ}
    (hv : S.Valid) (hr : ((2 : ℝ) ^ b)⁻¹ ≤ (S.radius k : ℝ))
    (hR : (S.outer : ℝ) ≤ (2 : ℝ) ^ b) (hc : Ellipsoid.Covers S.oracle X b) :
    S.Solves k (S.select X) := by
  obtain ⟨j, hj, _⟩ := S.good_query hv hr hR hc hv.center_mem
  obtain ⟨i, he, hi, hmin⟩ := Uniform.pick_spec (fun i => S.query (X i))
    (fun i => Cut.bad (S.query (X i))) (fun i => (S.objective * S.query (X i)).trace) ⟨j, hj⟩
  rw [select, he]
  have hp : realMat (S.query (X i)) ∈ S.plane := by
    rw [S.point_cast]
    exact S.point_mem hv _
  have hh : (realMat (S.query (X i))).IsHermitian := isHermitian_iff_isSymm.mpr hp.1
  refine ⟨⟨hp, (Cut.bad_false _ hh).mp hi⟩, ?_⟩
  intro M hm
  obtain ⟨l, hl, hle⟩ := S.good_query hv hr hR hc hm
  exact (Rat.cast_le.mpr (hmin l hl)).trans hle

end SmoothedSDP.Weak.Slice
