import SmoothedSDP.Separation

/-!
# Coordinate restrictions and integral vectors
-/
noncomputable section
namespace SmoothedSDP.Lattice
open Matrix
variable {p j k : ℕ}

/-- Extend a vector by zero outside the chosen coordinates. -/
def scatter (e : Fin k ↪ Fin p) (x : Fin k → ℝ) : Fin p → ℝ :=
  Function.extend e x 0

theorem scatter_bound (e : Fin k ↪ Fin p) (x : Fin k → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i, |x i| ≤ r) (j : Fin p) : |scatter e x j| ≤ r := by
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    rw [scatter, e.injective.extend_apply]
    exact h i
  · rw [scatter, Function.extend_apply' x _ _ hj, Pi.zero_apply, abs_zero]
    exact hr

theorem mulVec_scatter (A : Matrix (Fin j) (Fin p) ℝ) (e : Fin k ↪ Fin p) (x : Fin k → ℝ) :
    A *ᵥ scatter e x = A.submatrix id e *ᵥ x := by
  funext i
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro b hb
    rw [scatter, Function.extend_apply' x _ _ hb, Pi.zero_apply, mul_zero]
  · intro b
    rw [scatter, e.injective.extend_apply]
    rfl

theorem realVec_mul (A : Matrix (Fin j) (Fin p) ℤ) (z : Fin p → ℤ) :
    (A.map (Int.cast : ℤ → ℝ)) *ᵥ realVec z = realVec (A *ᵥ z) := by
  ext i
  simp [realVec, mulVec, dotProduct]

theorem realVec_inj : Function.Injective (@realVec p) := by
  intro x y h
  exact funext fun i => Int.cast_injective (α := ℝ) (congrFun h i)

theorem realVec_zero : realVec (0 : Fin p → ℤ) = 0 := by ext; simp [realVec]

end SmoothedSDP.Lattice
