import SmoothedSDP.UpperCharges
import SmoothedSDP.OperationTheorem

/-!
# Lemma 3 and Theorem 1 at the full published charges

Only the responses are parameters. No procedure gets to report its own
work. All numeric charges are fixed by the formulas in UpperCharges.
Turning an operation charge into a transition bound is a separate
question, treated in MachineTheorem.
-/
noncomputable section
namespace SmoothedSDP
open Work

variable {h : ℕ} (R : Responses h)

set_option exponentiation.threshold 270 in
theorem lemma3_full {n m ℓ : ℕ} [NeZero n] [NeZero m]
    (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (A : RatTuple n m)
    (hA : ∀ i, (realTuple A i).IsHermitian) (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian)
    (hn : 2 ≤ n) (dual : Bool) :
    let N := gridSize A₀ b A ℓ
    ∃ k ≤ (2 * N) ^ 266, ∀ U : Perturbation n m ℓ, let X := perturbedRat A U
      |(estimate R.full A₀ b X dual k : ℝ) - statistic hA h₀ (fun i => (b i : ℝ)) dual U| ≤
        precision n N / 2 ∧
      approxWork R.full A₀ b X dual k ≤ (2 * N) ^ (267 * approxExp h) ∧
      ((back R.full A₀ b X dual).1 = true ↔ feasible (realTuple X)
        (A₀.map (Rat.cast : ℚ → ℝ)) (fun i => (b i : ℝ)) dual) ∧
      (back R.full A₀ b X dual).2 ≤ (2 * n) ^ (K h * m) * (2 * N) ^ (3 * L h) ∧
      SlackCertificate A₀ b X h ∧
      QE.Workspace A₀ b X R.full.arith (QE.coeffBits (denseSize A₀ b X)) := by
  obtain ⟨k,hk,ha⟩ := lemma3_grid (ℓ := ℓ) R.full A₀ b A hA h₀ hn dual
  refine ⟨k,hk,?_⟩
  intro U X
  obtain ⟨he,hs,hc,ht⟩ := ha U
  rw [back_spec]
  exact ⟨he,hs,hc,ht,preparation_certificates R.full A₀ b X⟩

/-- Both decisions, using one algorithm and the same constants for all
input dimensions, rational centers and grid lengths. The work component
of execute uses full numeric charges for every oracle and determinant. -/
theorem theorem1_full :
    ∃ (C : ℝ) (p : ℕ), 0 < C ∧
    ∀ {n m ℓ : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (A : RatTuple n m),
      (∀ i, (realTuple A i).IsHermitian) →
      (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian →
      m < n * (n + 1) / 2 → C * Real.logb 2 n ≤ (ℓ : ℝ) →
      ∀ dual : Bool,
      (∀ U : Perturbation n m ℓ, let X := perturbedRat A U
        ((execute R.full A₀ b X dual).1 = true ↔ feasible (realTuple X)
          (A₀.map (Rat.cast : ℚ → ℝ)) (fun i => (b i : ℝ)) dual) ∧
        SlackCertificate A₀ b X h ∧
        QE.Workspace A₀ b X R.full.arith (QE.coeffBits (denseSize A₀ b X))) ∧
      mean (fun U : Perturbation n m ℓ =>
        ((execute R.full A₀ b (perturbedRat A U) dual).2 : ℝ))
        ≤ (2 * (gridSize A₀ b A ℓ : ℝ)) ^ p := by
  refine ⟨gridExponent (K h),totalDegree h 1,?_,?_⟩
  · unfold gridExponent
    positivity
  · intro n m ℓ _ _ A₀ b A hA h₀ hdim bits dual
    exact theorem1_operations R.full A₀ b A hA h₀ hdim dual bits

end SmoothedSDP
