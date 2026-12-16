import SmoothedSDP.WeakGeometry
import SmoothedSDP.KernelFormula

/-! Ambient coordinates for the symmetric affine constraint space. -/
noncomputable section
namespace SmoothedSDP.Weak.Slice
open Matrix

variable {I J : Type} [Fintype I] [DecidableEq J] (S : Slice I J)

/-- Gram operator for the trace equations plus the skew part. -/
def gram : Matrix (J × J) (J × J) ℚ :=
  of fun p q =>
    ((if p = q then 1 else 0) - (if p.swap = q then 1 else 0)) +
    ∑ i, S.lhs i p.2 p.1 * S.lhs i q.2 q.1

omit [Fintype I] [DecidableEq J] in
def lift (x : J × J → ℝ) : Matrix J J ℝ :=
  of fun i j => (S.center i j : ℝ) + x (i,j)

variable [Fintype J]

def projector := Project.proj S.gram

def query (x : J × J → ℚ) : Matrix J J ℚ :=
  of fun i j => S.center i j + (S.projector *ᵥ x) (i,j)

def pullback (G : Matrix J J ℚ) : J × J → ℚ :=
  S.projector *ᵥ (fun p => G p.2 p.1)

end SmoothedSDP.Weak.Slice
