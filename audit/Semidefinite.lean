import Statement
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Check the two exact decision predicates using only Mathlib

No interior-point, strict-feasibility, compactness or rank hypotheses
enter these equivalences. All unknowns are real.
-/
namespace Fidelity
open Matrix
variable {n m : ℕ}

theorem symmetric_iff (A : Square n) : symmetric A ↔ A.IsSymm := by
  rw [IsSymm.ext_iff]
  exact ⟨fun h j k => h k j, fun h j k => h k j⟩

theorem psd_iff (X : Matrix (Fin n) (Fin n) ℝ) :
    psd (fun j k => X j k) ↔ X.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm, IsSymm.ext_iff]
  unfold psd
  apply and_congr
  · exact ⟨fun h j k => h k j, fun h j k => h k j⟩
  · simp only [dotProduct, mulVec, Pi.star_apply, star_trivial]

theorem primal_iff (b : Fin m → ℚ) (B : Fin m → Square n) :
    primal b B ↔ ∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef ∧
      ∀ i, ((B i).map (Rat.cast : ℚ → ℝ) * X).trace = (b i : ℝ) := by
  constructor
  · rintro ⟨X, hx, he⟩
    refine ⟨Matrix.of X, (psd_iff _).mp hx, fun i => ?_⟩
    simpa only [trace, diag_apply, mul_apply, Matrix.map_apply, Matrix.of_apply] using he i
  · rintro ⟨X, hx, he⟩
    refine ⟨fun j k => X j k, (psd_iff X).mpr hx, fun i => ?_⟩
    simpa only [trace, diag_apply, mul_apply, Matrix.map_apply] using he i

theorem dual_iff (A₀ : Square n) (B : Fin m → Square n) :
    dual A₀ B ↔ ∃ x : Fin m → ℝ, (A₀.map (Rat.cast : ℚ → ℝ) +
      ∑ i, x i • (B i).map (Rat.cast : ℚ → ℝ)).PosSemidef := by
  unfold dual
  apply exists_congr
  intro x
  rw [← psd_iff]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]

end Fidelity
