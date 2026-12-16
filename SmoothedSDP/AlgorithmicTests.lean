import SmoothedSDP.UniformSchedule
import SmoothedSDP.ExactSystems
import SmoothedSDP.FaceEstimate
import SmoothedSDP.FaceLowerGrid

/-!
# Reduction to the optimization and exact algebraic tests of Appendix A

The remaining solver contracts are stated for each ordinary rational input.
Their outputs refer to bounded PSD slices, linear inequalities on a PSD
matrix, and integer polynomial inequalities. No sign statistic, feasibility
predicate of the original problem, or probability estimate is assumed.
-/
namespace SmoothedSDP
open Matrix Sign Schedule

variable {σ τ : Type} {K L n m ℓ : ℕ}

def SolvesFaces {ι : Type} [Fintype ι] [Nonempty ι]
    (a : Approximator σ) (V : ι → Set ℝ) (M L : ℕ) : Prop :=
  ∃ (est : ℕ → ι → ℚ) (time : ℕ → ℕ),
    a.Valid time (fun j => faceEstimate (est j)) ∧
    (∀ j f, ApproxMax (V f) (est j f) (delta j)) ∧
    (∀ j, time j ≤ (M + 2 ^ j) ^ L)

/-- The two tests must be implemented on the given tuple. Counts in this
interface refer to the routines' transitions, including their own setup. -/
def Routines.Tests (p : Routines σ τ) (K L : ℕ) : Prop :=
  ∀ {n m : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
    (dual : Bool) (X : RatTuple n m), m < n * (n + 1) / 2 →
    (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian → (∀ i, (realTuple X i).IsHermitian) →
    let M := denseSize A₀ b X
    (if dual then
      SolvesFaces (p.approx A₀ b dual X) (dualSlackValues A₀ b X) M L
    else
      SolvesFaces (p.approx A₀ b dual X) (primalSlackValues A₀ b X) M L) ∧
    ∃ (result : Bool) (steps : ℕ), (p.exactRun A₀ b dual X).Valid steps result ∧
      (result = true ↔ if dual then polynomialFeasible (dualSystem A₀ X)
        else linearPSD (primalSystem b X)) ∧
      steps ≤ (2 * n) ^ (K * m) * (2 * M) ^ L

theorem Routines.Tests.valid {p : Routines σ τ} (h : p.Tests K L) : p.Valid K L := by
  intro n m _ _ A₀ b dual X hd h₀ hX
  obtain ⟨ha, result, steps, he, hc, hsteps⟩ := h A₀ b dual X hd h₀ hX
  cases dual with
  | false =>
    simp only [Bool.false_eq_true, if_false] at ha hc
    obtain ⟨est, time, hv, herr, ht⟩ := ha
    exact ⟨_, time, result, steps, hv, he,
      fun j => primal_face_estimate A₀ b X hX (est j) (herr j),
      hc.trans (primal_system_iff b X), ht, hsteps⟩
  | true =>
    simp only [if_true] at ha hc
    obtain ⟨est, time, hv, herr, ht⟩ := ha
    exact ⟨_, time, result, steps, hv, he,
      fun j => dual_face_estimate A₀ b X h₀ hX (est j) (herr j),
      hc.trans (dual_system_iff A₀ X hX h₀), ht, hsteps⟩

/-- Theorem 1 in the abstract round model, assuming the Appendix A
subroutines. Preliminary successes have zero parallel rounds. -/
theorem theorem1_of_tests [NeZero n] [NeZero m] {p : Routines σ τ}
    (h : p.Tests K L) (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (A : RatTuple n m)
    (hA : ∀ i, (realTuple A i).IsHermitian) (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian)
    (hdim : m < n * (n + 1) / 2)
    (bits : (100000000 + 20000000000 * (K : ℝ)) * Real.logb 2 n ≤ (ℓ : ℝ))
    (dual : Bool) :
    ∃ roundsUsed : RatTuple n m → ℕ,
      (∀ U : Perturbation n m ℓ, let X := perturbedRat A U
        First (p.run A₀ b dual X) (roundsUsed X)
          (feasible (realTuple X) (A₀.map (Rat.cast : ℚ → ℝ)) (fun i => (b i : ℝ)) dual)) ∧
      mean (fun U : Perturbation n m ℓ => 2 * (roundsUsed (perturbedRat A U) : ℝ)) ≤
        2 * (2 * (gridSize A₀ b A ℓ : ℝ)) ^ (K * 10000000000 + 267 * (3 * L + 1) + 1) :=
  theorem1_uniform p A₀ b h.valid A hA h₀ hdim bits dual

end SmoothedSDP
