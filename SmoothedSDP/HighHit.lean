import SmoothedSDP.Separation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Projected integer points used in the scale test of Appendix C
-/

noncomputable section
namespace SmoothedSDP.Translation

abbrev E (p : ℕ) := EuclideanSpace ℝ (Fin p)

/-- A multiple of a lies near an integer point projected onto L. -/
def Hit {p : ℕ} (L : Submodule ℝ (E p)) (a : E p) (H : ℝ) (q : ℕ) : Prop :=
  ∃ z : Fin p → ℤ, ‖(q : ℝ) • a - L.starProjection (WithLp.toLp 2 (Lattice.realVec z))‖ ≤
    (H ^ 25)⁻¹

end SmoothedSDP.Translation
