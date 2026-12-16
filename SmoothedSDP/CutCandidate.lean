import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic

/-! Explicit directions indexed by an ordering of the matrix coordinates. -/

namespace SmoothedSDP.Cut
open Matrix

noncomputable section

variable {J : Type} [Fintype J] [DecidableEq J]

def prior (𝕜 : Type) [Field 𝕜] (r : J → ℚ) (i : J) : Matrix J J 𝕜 :=
  diagonal fun j => if r j < r i then 1 else 0

variable {𝕜 : Type} [Field 𝕜] (H : Matrix J J 𝕜) (δ : 𝕜)

def shifted : Matrix J J 𝕜 := H + δ • (1 : Matrix J J 𝕜)

def block (r : J → ℚ) (i : J) : Matrix J J 𝕜 :=
  prior 𝕜 r i * shifted H δ * prior 𝕜 r i + (1 - prior 𝕜 r i)

def candidate (r : J → ℚ) (i : J) : J → 𝕜 :=
  Pi.single i 1 - (block H δ r i)⁻¹ *ᵥ
    (prior 𝕜 r i *ᵥ (shifted H δ *ᵥ Pi.single i 1))

end

end SmoothedSDP.Cut
