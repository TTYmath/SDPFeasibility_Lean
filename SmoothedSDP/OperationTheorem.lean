import SmoothedSDP.OperationRun

/-!
# Cost of the sequential evaluation on the perturbation grid

The returned Boolean is exact on every input, including those causing
a fallback. The expectation includes every call in that execution.
-/
noncomputable section
namespace SmoothedSDP
open Work

variable {h n m ℓ : ℕ} [NeZero n] [NeZero m] (alg : Algorithms h)
  (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (A : RatTuple n m)
local notation "N" => gridSize A₀ b A ℓ

/-- Preprocessing certificates on ordinary inputs. These include rational
formulas for both sets of faces and the lengths of integer temporaries
in the coefficient algorithm, including the partial accumulators. -/
theorem preparation_certificates :
    SlackCertificate A₀ b A h ∧
    QE.Workspace A₀ b A alg.arith (QE.coeffBits (denseSize A₀ b A)) :=
  ⟨(slackCertificate A₀ b A (NeZero.pos n) (NeZero.pos m) h).2,
    QE.workspace A₀ b A alg.arith (NeZero.pos n) (NeZero.pos m)⟩

theorem theorem1_operations (hA : ∀ i, (realTuple A i).IsHermitian)
    (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian)
    (hdim : m < n * (n + 1) / 2) (dual : Bool)
    (bits : gridExponent (K h) * Real.logb 2 n ≤ (ℓ : ℝ)) :
    (∀ U : Perturbation n m ℓ, let X := perturbedRat A U
      ((execute alg A₀ b X dual).1 = true ↔ feasible (realTuple X)
        (A₀.map (Rat.cast : ℚ → ℝ)) (fun i => (b i : ℝ)) dual) ∧
      SlackCertificate A₀ b X h ∧
      QE.Workspace A₀ b X alg.arith (QE.coeffBits (denseSize A₀ b X))) ∧
    mean (fun U : Perturbation n m ℓ => ((execute alg A₀ b (perturbedRat A U) dual).2 : ℝ))
      ≤ (2 * (N : ℝ)) ^ totalDegree h 1 := by
  obtain ⟨hc,ht⟩ := theorem1_relative alg A₀ b A hA h₀ hdim dual bits
  refine ⟨?_, le_trans ?_ ht⟩
  · intro U X
    exact ⟨(execute_spec alg A₀ b X dual).1.symm ▸ hc U,preparation_certificates alg A₀ b X⟩
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum fun U _ => Nat.cast_le.mpr (execute_spec alg A₀ b _ dual).2

end SmoothedSDP
