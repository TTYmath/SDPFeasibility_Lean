import SmoothedSDP.SlackCostField

/-! Dyadic scaling and truncation for rational ellipsoid updates. -/
namespace SmoothedSDP.Ellipsoid

/-- A dyadic lower approximation of the reciprocal square root. -/
def scale (q : ℚ) : ℚ :=
  2 ^ (q.den.size / 2) / (2 * 2 ^ (q.num.natAbs.size / 2))

def trunc (q : ℚ) : ℤ :=
  if q.num < 0 then -((q.num.natAbs / q.den : ℕ) : ℤ) else (q.num.natAbs / q.den : ℕ)

/-- Truncate toward zero on the grid of mesh 2^(-p). -/
def round (p : ℕ) (q : ℚ) : ℚ := (trunc (q * 2 ^ p) : ℚ) / 2 ^ p

end SmoothedSDP.Ellipsoid
