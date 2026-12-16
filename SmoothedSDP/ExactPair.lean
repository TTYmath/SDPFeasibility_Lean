import SmoothedSDP.ExactMass
import Mathlib.Data.Real.Basic

/-! The inner variable t scales the input, the outer variable u shifts
the pencil by a scalar matrix. A final variable is used for deformation. -/
noncomputable section
namespace SmoothedSDP.Exact

abbrev Duo := Polynomial (Polynomial ℤ)

def substT (t : ℝ) : Polynomial ℤ →+* ℝ := Polynomial.eval₂RingHom (Int.castRingHom ℝ) t

def substTU (t u : ℝ) : Duo →+* ℝ := Polynomial.eval₂RingHom (substT t) u

end SmoothedSDP.Exact
