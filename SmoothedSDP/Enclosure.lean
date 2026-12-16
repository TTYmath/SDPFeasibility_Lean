import SmoothedSDP.PolynomialData
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt

/-!
# A redundant quadratic enclosure for a polynomial parameter domain

Compactness gives a finite upper bound r on the sum of squares. Adding
the inequality ‖x‖₂² ≤ r leaves the domain unchanged. Even after relaxing
each inequality by up to one, all feasible points stay in a single compact
box. The argument also covers an empty domain and zero coordinates.
-/
noncomputable section
namespace SmoothedSDP.Multi

open MvPolynomial Finset
variable {K : Type} {d M N E D C : ℕ}

/-- Add one ordinary inequality without changing the coordinates or the
distinguished block. Doubling the two degree bounds also leaves room for
the polynomial representation of rational row tests. -/
theorem Domain.enlarge (A : Domain K d M N E D C) (hD : 1 ≤ D) (hC : 1 ≤ C) :
    ∃ B : Domain K d M (N + 1) E (2 * D) (2 * C),
      B.enclosed ∧ B.coord = A.coord ∧ B.S = A.S := by
  let f := fun x : Fin d → ℝ => ∑ i, x i ^ 2
  have hf : Continuous f :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)
  obtain ⟨r, hr⟩ := A.compact.bddAbove_image hf.continuousOn
  let g : (Fin M ⊕ Fin (N + 1)) → MvPolynomial (Fin d) ℝ :=
    Sum.elim (fun b => A.g (.inl b))
      (Fin.cases (ballPoly (Fin d) r) (fun i => A.g (.inr i)))
  have hdeg (b) : degreeBound A.S (2 * D) (2 * C) (A.g b) :=
    (A.degree b).mono (by omega) (by omega)
  have hg (b) : degreeBound A.S (2 * D) (2 * C) (g b) := by
    rcases b with i | i
    · exact hdeg (.inl i)
    · cases i using Fin.cases with
      | zero => exact (ballPoly_degree _ _).mono (by omega) (by omega)
      | succ i => exact hdeg (.inr i)
  have he (x : Fin d → ℝ) : x ∈ Set.range A.coord ↔ ∀ b, eval x (g b) ≤ 0 := by
    constructor
    · intro hx b
      have hx' := (A.exactDomain x).mp hx
      rcases b with i | i
      · exact hx' (.inl i)
      · cases i using Fin.cases with
        | zero =>
          change eval x (ballPoly (Fin d) r) ≤ 0
          rw [eval_ballPoly, sub_nonpos]
          exact hr (Set.mem_image_of_mem f hx)
        | succ i => exact hx' (.inr i)
    · intro hx
      apply (A.exactDomain x).mpr
      rintro (i | i)
      · exact hx (.inl i)
      · exact hx (.inr i.succ)
  let B : Domain K d M (N + 1) E (2 * D) (2 * C) :=
    ⟨A.S, A.size, g, hg, A.depends, A.coord, A.inj, he, A.compact⟩
  refine ⟨B, ?_, rfl, rfl⟩
  refine ⟨Metric.closedBall 0 (Real.sqrt (r + 1)), isCompact_closedBall _ _, ?_⟩
  intro x hx
  have h : eval x (ballPoly (Fin d) r) ≤ 1 := hx (.inr 0)
  rw [eval_ballPoly, sub_le_iff_le_add, add_comm] at h
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs]
  have hi : x i ^ 2 ≤ r + 1 :=
    (single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans h
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hi

end SmoothedSDP.Multi
