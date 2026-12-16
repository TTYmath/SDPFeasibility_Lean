import SmoothedSDP.CutForm
import SmoothedSDP.CutCoordinates

/-! The separation and objective gradients in ambient coordinates. -/
noncomputable section
namespace SmoothedSDP.Weak.Slice

def oracle {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] [Uniform.Code J]
    (S : Slice I J) (x : J × J → ℚ) : J × J → ℚ :=
  S.pullback (Cut.gradient S.objective (S.query x))

end SmoothedSDP.Weak.Slice
