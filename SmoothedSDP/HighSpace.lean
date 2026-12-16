import SmoothedSDP.HighSpaceHeight

/-!
# Separation and cost progress in the translation construction

For a nonzero projected integer the layer comparison bounds its length
from below. For each proposed integer normal, add its projection to the
excluded space and then minimize over rational extensions. This choice
is deterministic and loses at most the stated budget for one step.
-/

noncomputable section
namespace SmoothedSDP.Translation
open Matrix Module Real Submodule Lattice
open scoped RealInnerProductSpace

variable {p : ℕ} {W budget H q : ℝ}
variable {V : Submodule ℝ (Fin p → ℝ)}
variable {L : Submodule ℝ (EuclideanSpace ℝ (Fin p))}

private theorem positive_height (hv : RationalSpan V) : 0 < spaceHeight V := by
  obtain ⟨_,Q,hQ,_,hV,_⟩ := rational_space V hv
  rw [show V = realRowSpace Q from Submodule.ext hV, spaceHeight_realRowSpace hQ]
  exact zero_lt_one.trans_le (one_le_height hQ)

/-- Adding a nonzero projected integer costs at most its logarithmic
length and the penalty for one dimension. -/
theorem spaceCost_extendBy (hW : 1 < W) (hv : RationalSpan V) (z : Fin p → ℤ)
    (hz : (freeSpace V).starProjection (WithLp.toLp 2 (realVec z)) ≠ 0) :
    spaceCost W (extendBy V z) ≤ spaceCost W V +
      logb W ‖(freeSpace V).starProjection (WithLp.toLp 2 (realVec z))‖ + 3 / 100 := by
  have hdim := finrank_sup_span_singleton (mt (projInteger_eq_zero_iff V z).mpr hz)
  have hlog := logb_le_logb_of_le hW (positive_height (extendBy_rational hv z))
    (spaceHeight_extendBy hv z hz)
  rw [logb_mul (positive_height hv).ne' (norm_pos_iff.mpr hz).ne'] at hlog
  unfold spaceCost
  rw [show finrank ℝ (extendBy V z) = finrank ℝ V + 1 from hdim,
    Nat.cast_add, Nat.cast_one]
  linarith only [hlog]

/-- Projected integer points have shortest nonzero length at least H⁻³. -/
theorem Available.spacing (h : Available W budget L) (hH : H = W ^ (1 / 100 : ℝ))
    (z : Fin p → ℤ) (hz : L.starProjection (WithLp.toLp 2 (realVec z)) ≠ 0) :
    (H ^ 3)⁻¹ ≤ ‖L.starProjection (WithLp.toLp 2 (realVec z))‖ := by
  obtain ⟨hW,V,hv,rfl,_,hmin⟩ := h
  have hw₀ := zero_lt_one.trans hW
  have hH₀ : 0 < H := hH.symm ▸ rpow_pos_of_pos hw₀ _
  have h₁ := hmin (extendBy V z) (extendBy_rational hv z) le_sup_left
  have h₂ := spaceCost_extendBy hW hv z hz
  apply (logb_le_logb hW (by positivity) (norm_pos_iff.mpr hz)).mp
  rw [logb_inv, logb_pow, hH, logb_rpow hw₀ hW.ne', Nat.cast_ofNat]
  linarith only [h₁,h₂]

private theorem advance_cost (hW : 1 < W) (hH : H = W ^ (1 / 100 : ℝ)) (hq : 1 ≤ q)
    (hv : RationalSpan V) (z : Fin p → ℤ)
    (hb : ‖(freeSpace V).starProjection (WithLp.toLp 2 (realVec z))‖ ≤ H ^ 15 * q) :
    spaceCost W (extendBy V z) ≤ spaceCost W V + logb W q + 18 / 100 := by
  by_cases hz : (freeSpace V).starProjection (WithLp.toLp 2 (realVec z)) = 0
  · have he : extendBy V z = V :=
      sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr ((projInteger_eq_zero_iff V z).mp hz))
    rw [he]
    linarith only [logb_nonneg hW hq]
  have hw₀ := zero_lt_one.trans hW
  have hH₀ : 0 < H := hH.symm ▸ rpow_pos_of_pos hw₀ _
  have hlog := logb_le_logb_of_le hW (norm_pos_iff.mpr hz) hb
  rw [logb_mul (pow_ne_zero _ hH₀.ne') (zero_lt_one.trans_le hq).ne', logb_pow, hH,
    logb_rpow hw₀ hW.ne', Nat.cast_ofNat] at hlog
  linarith only [spaceCost_extendBy hW hv z hz,hlog]

/-- The same update works on either side of the array. It uses only the
current space and the integer normal. No choice of digit is involved. -/
theorem Available.advance (h : Available W budget L) (hH : H = W ^ (1 / 100 : ℝ))
    (hq : 1 ≤ q) (z : Fin p → ℤ)
    (hb : ‖L.starProjection (WithLp.toLp 2 (realVec z))‖ ≤ H ^ 15 * q) :
    nextSpace W L z ≤ L ∧
      (∀ y ∈ nextSpace W L z, ⟪WithLp.toLp 2 (realVec z), y⟫ = 0) ∧
      Available W (budget + logb W q + 18 / 100) (nextSpace W L z) := by
  obtain ⟨hW,V,hv,rfl,hcost,_⟩ := h
  rw [nextSpace_free]
  let U := minExtension W (extendBy V z)
  obtain ⟨hu,hle,hmin⟩ := minExtension_spec hW (extendBy V z)
  have hsub : V ≤ U := le_sup_left.trans hle
  have hz : realVec z ∈ U := hle ((le_sup_right : ℝ ∙ realVec z ≤ extendBy V z)
    (subset_span (Set.mem_singleton _)))
  refine ⟨orthogonal_le (map_mono hsub),?_,hW,U,hu,rfl,?_,?_⟩
  · intro y hy
    exact (mem_orthogonal _ _).mp hy _ ⟨realVec z,hz,rfl⟩
  · refine (hmin _ (extendBy_rational hv z) le_rfl).trans ?_
    exact (advance_cost hW hH hq hv z hb).trans (by gcongr)
  · exact fun F hf hsub' => hmin F hf (hle.trans hsub')

end SmoothedSDP.Translation
