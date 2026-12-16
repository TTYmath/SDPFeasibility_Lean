import SmoothedSDP.FLRecurrence

/-! The last nonzero coefficient of det(1 + X G) selects the
corresponding coefficient of the adjugate. -/

noncomputable section
namespace SmoothedSDP.Project
open FL

variable {K : Type} [Fintype K] [DecidableEq K]

/-- Rational orthogonal projection onto the kernel when G is symmetric. -/
def proj (G : Matrix K K ℚ) : Matrix K K ℚ :=
  ∑ k : Fin (Fintype.card K + 1),
    if coef G k.val ≠ 0 ∧ ∀ j : Fin (Fintype.card K + 1), k < j → coef G j.val = 0
    then (coef G k.val)⁻¹ • B G k.val else 0

end SmoothedSDP.Project
