import SmoothedSDP.RationalSpace

/-!
# Available directions for integer translations

The excluded rational space has cost at most the spent budget, and no
rational extension is cheaper. The available Euclidean subspace is its
orthogonal complement. All comparisons use the lattice height of the
excluded space in the manuscript's coefficient coordinates.
-/

noncomputable section
namespace SmoothedSDP.Translation
open Matrix Module Real Submodule Lattice
open scoped RealInnerProductSpace

variable {p e : ℕ} {W budget r : ℝ} {x : Fin p → ℝ}
variable {V : Submodule ℝ (Fin p → ℝ)}
variable {L : Submodule ℝ (EuclideanSpace ℝ (Fin p))}

/-- Cost of an excluded space. -/
def spaceCost (W : ℝ) (V : Submodule ℝ (Fin p → ℝ)) :=
  logb W (spaceHeight V) + 3 / 100 * (finrank ℝ V : ℝ)

/-- Available directions, in the Euclidean space used for projections. -/
def freeSpace (V : Submodule ℝ (Fin p → ℝ)) : Submodule ℝ (EuclideanSpace ℝ (Fin p)) :=
  (V.map (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toLinearMap)ᗮ

def Available (W budget : ℝ) (L : Submodule ℝ (EuclideanSpace ℝ (Fin p))) : Prop :=
  1 < W ∧ ∃ V : Submodule ℝ (Fin p → ℝ), RationalSpan V ∧
    L = freeSpace V ∧ spaceCost W V ≤ budget ∧
    ∀ F : Submodule ℝ (Fin p → ℝ), RationalSpan F → V ≤ F → spaceCost W V ≤ spaceCost W F

theorem spaceCost_nonneg (hW : 1 < W) (hv : RationalSpan V) : 0 ≤ spaceCost W V := by
  obtain ⟨e,Q,hQ,_,hV,_⟩ := rational_space V hv
  have hh : V = realRowSpace Q := Submodule.ext hV
  unfold spaceCost
  rw [hh,spaceHeight_realRowSpace hQ]
  exact add_nonneg (logb_nonneg hW (one_le_height hQ)) (by positivity)

theorem Available.start (p : ℕ) (hW : 1 < W) :
    Available W 0 (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin p))) := by
  have hc : spaceCost W (⊥ : Submodule ℝ (Fin p → ℝ)) = 0 := by simp [spaceCost]
  refine ⟨hW,⊥,⟨∅, by simp⟩,by simp [freeSpace],hc.le,?_⟩
  exact fun _ hv _ => hc.trans_le (spaceCost_nonneg hW hv)

/-- A kernel description of the available subspace. -/
theorem freeSpace_kernel (Q : Matrix (Fin e) (Fin p) ℤ) (v : Fin p → ℝ) :
    toReal Q *ᵥ v = 0 ↔ WithLp.toLp 2 v ∈ freeSpace (realRowSpace Q) := by
  rw [kernel_iff_row_orthogonal,freeSpace,mem_orthogonal']
  have hh (w : Fin p → ℝ) : ⟪WithLp.toLp 2 v, WithLp.toLp 2 w⟫ = w ⬝ᵥ v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp
  constructor
  · rintro h _ ⟨w,hw,rfl⟩
    exact (hh w).trans (h w hw)
  · intro h w hw
    exact (hh w).symm.trans (h _ ⟨w,hw,rfl⟩)

theorem Available.kernel (h : Available W budget L) :
    ∃ e, ∃ Q : Matrix (Fin e) (Fin p) ℤ, Function.Surjective Q.mulVec ∧
      ∀ x : Fin p → ℝ, toReal Q *ᵥ x = 0 ↔ WithLp.toLp 2 x ∈ L := by
  obtain ⟨_,V,hv,rfl,_⟩ := h
  obtain ⟨e,Q,hQ,_,hV,_⟩ := rational_space V hv
  rw [show V = realRowSpace Q from Submodule.ext hV]
  exact ⟨e,Q,hQ,freeSpace_kernel Q⟩

/-- A point with higher profile cannot lie within the prescribed radius
of the excluded space. -/
theorem Available.projection (h : Available W budget L) (hr : 0 ≤ r)
    (hx : budget < profile W x r) : r < ‖L.starProjection (WithLp.toLp 2 x)‖ := by
  obtain ⟨hW,V,hv,rfl,hb,_⟩ := h
  by_contra! hn
  have hd : coefficientDist x V ≤ r := by
    let y : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
    have hm := sub_starProjection_mem_orthogonal (K := freeSpace V) y
    unfold freeSpace at hm
    rw [orthogonal_orthogonal] at hm
    refine (Metric.infDist_le_dist_of_mem (x := y) hm).trans ?_
    rw [dist_eq_norm,sub_sub_cancel]
    exact hn
  exact hx.not_ge (((profile_isLeast hW x hr).2 ⟨V,hv,hd,rfl⟩).trans hb)

end SmoothedSDP.Translation
