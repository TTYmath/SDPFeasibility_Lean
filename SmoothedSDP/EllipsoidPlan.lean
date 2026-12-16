import SmoothedSDP.EllipsoidRound
import SmoothedSDP.UniformCode

/-!
# A rational central-cut iteration

All coordinates are ordinary rationals, including the reciprocal square
root approximation. Both the center and the shape are truncated after
each update. The parameter b bounds the logarithms of the two radii.
-/
noncomputable section
namespace SmoothedSDP.Ellipsoid
open Matrix

def height (b : ℕ) := 2 * (b + 1)
def periods (n b : ℕ) := (height b + 2*b)*n + 1
def steps (n b : ℕ) := (32768*n) * periods n b
def precision (n b : ℕ) := steps n b + 23 + 3*n
def eta (n : ℕ) : ℚ := 1 / (1024 * (n:ℚ))

structure State (K : Type) where
  z : K → ℚ
  A : Matrix K K ℚ

variable {K : Type} [Fintype K] [DecidableEq K]

def initial (K : Type) [DecidableEq K] (b : ℕ) : State K :=
  ⟨0, ((2:ℚ)^height b) • (1 : Matrix K K ℚ)⟩

def normalized (A : Matrix K K ℚ) (g : K → ℚ) :=
  scale (g ⬝ᵥ (A *ᵥ g)) • g

def update (b : ℕ) (s : State K) (g : K → ℚ) : State K :=
  let η := eta (Fintype.card K)
  let u := s.A *ᵥ normalized s.A g
  let p := precision (Fintype.card K) b
  ⟨fun i => round p (s.z i - η * u i),
   of fun i j => round p ((1+5*η^2) * s.A i j - η * u i * u j)⟩

def run (b : ℕ) (g : (K → ℚ) → K → ℚ) : ℕ → State K
  | 0 => initial K b
  | t + 1 => update b (run b g t) (g (run b g t).z)

def queries (b : ℕ) (g : (K → ℚ) → K → ℚ)
    (i : Fin (steps (Fintype.card K) b + 1)) := (run b g i.val).z

def embed (x : K → ℚ) : K → ℝ := fun i => (x i : ℝ)
def realMat (A : Matrix K K ℚ) := A.map (Rat.cast : ℚ → ℝ)

/-- No ball of the indicated radius can survive all the strict cuts. -/
def Covers {t : ℕ} (g : (K → ℚ) → K → ℚ) (X : Fin (t + 1) → K → ℚ) (b : ℕ) : Prop :=
  ∀ z : K → ℝ, z ⬝ᵥ z ≤ ((2:ℝ)^b)^2 →
    ∃ (i : Fin (t + 1)) (w : K → ℝ), (w-z) ⬝ᵥ (w-z) ≤ (((2:ℝ)^b)⁻¹)^2 ∧
      0 ≤ embed (g (X i)) ⬝ᵥ (w - embed (X i))

end SmoothedSDP.Ellipsoid
