import SmoothedSDP.Polynomials
import SmoothedSDP.RowGeometry
import SmoothedSDP.Overhead

/-!
# The independent-row bound with explicit constants

The only geometric inputs here describe the domain and the rational
residuals. In particular no candidate, regularity or counting hypotheses
are required.
-/

noncomputable section
namespace SmoothedSDP.Multi
open Finset Real
variable {Ω : Type} [Fintype Ω]

theorem RowTests.rational_rows (A : RowTests Ω)
    {n b M N E D C P : ℕ} (hn : 2 ≤ n) (hb : 1 ≤ b)
    (h : A.RationalStages M N E D C) (hD : 1 ≤ D) (hC : 1 ≤ C)
    (hp : 1 ≤ P) (hN : N + 1 ≤ A.J * P)
    (hm : M ≤ n ^ b) (hP : P ≤ (1 + A.L) ^ b) (hd : D ≤ n ^ b) (hc : C ≤ b) :
    mass (joint A.w) (finalEvent A.w A.R A.ρ A.p A.L) ≤
      (n : ℝ)^((2 * b + 6) * E * A.L) * exp ((21 + 5 * (b : ℝ)) * A.J * (A.L : ℝ)^2) *
      ∏ a ∈ range A.L, (A.p (a + 1) / A.p a) ^ (A.J - A.d (a + 1)) := by
  have hg := A.row_geometry polynomial_compression h hD hC hp hN
  refine (A.independent_rows hg (capacity_pos (by omega) hp)).trans ?_
  refine mul_le_mul_of_nonneg_right (capacity_bound hn A.levels hb hm hP hd hc) ?_
  apply prod_nonneg
  intro a ha
  have hai := mem_range.mp ha
  have h₁ := (A.prob (a + 1) (Nat.succ_pos _) hai).1
  have h₀ : 0 < A.p a := by
    rcases Nat.eq_zero_or_pos a with rfl | ha'
    · rw [A.start]
      exact one_pos
    · exact (A.prob a ha' hai.le).1
  exact pow_nonneg (div_nonneg h₁.le h₀.le) _

end SmoothedSDP.Multi
