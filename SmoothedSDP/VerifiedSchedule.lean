import SmoothedSDP.AfterProbability
import SmoothedSDP.RunTests

/-!
# Theorem 1 conditional on deterministic subroutines

This counts rounds of the two subroutines after the preliminary test.
The size of each transition in bit operations and the existence of the
two routines with the indicated guarantees are separate obligations.
-/
namespace SmoothedSDP
open Matrix Contact Sign Schedule

variable {n m ℓ K L : ℕ} {σ τ : Type}
variable [NeZero n] [NeZero m]
variable (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (A : RatTuple n m)

local notation "R₀" => A₀.map (Rat.cast : ℚ → ℝ)
local notation "v" => (fun i => (b i : ℝ))
local notation "N" => gridSize A₀ b A ℓ

omit [NeZero n] [NeZero m] in
theorem preliminary_feasible (h₀ : (R₀).IsHermitian) (dual : Bool)
    (h : preliminary A₀ b dual = true) (X : RatTuple n m) :
    feasible (realTuple X) R₀ v dual := by
  have hp := (preliminary_iff A₀ b dual h₀).mp h
  cases dual with
  | false =>
    simp only [Bool.false_eq_true, if_false, feasible] at hp ⊢
    rw [hp]
    exact primal_trivial _
  | true =>
    simp only [if_true, feasible] at hp ⊢
    exact dual_trivial _ hp

/-- For every draw the first Boolean output decides feasibility. The bound
is for twice the number of parallel rounds, averaged over the uniform grid. -/
theorem theorem1_of_routines (hA : ∀ i, (realTuple A i).IsHermitian) (h₀ : (R₀).IsHermitian)
    (dual : Bool) (approx : RatTuple n m → Approximator σ) (exactRun : RatTuple n m → ExactRun τ)
    (est : RatTuple n m → ℕ → ℚ) (time : RatTuple n m → ℕ → ℕ)
    (result : RatTuple n m → Bool) (steps : RatTuple n m → ℕ)
    (hdim : m < n * (n + 1) / 2)
    (bits : (100000000 + 20000000000 * (K : ℝ)) * Real.logb 2 n ≤ (ℓ : ℝ))
    (ha : ∀ U : Perturbation n m ℓ, let X := perturbedRat A U
      (approx X).Valid (time X) (est X))
    (he : ∀ U : Perturbation n m ℓ, let X := perturbedRat A U
      (exactRun X).Valid (steps X) (result X))
    (err : ∀ (U : Perturbation n m ℓ) j,
      |(est (perturbedRat A U) j : ℝ) - statistic hA h₀ v dual U| ≤ delta j)
    (correct : ∀ U : Perturbation n m ℓ, let X := perturbedRat A U
      result X = true ↔ feasible (realTuple X) R₀ v dual)
    (hfast : ∀ (U : Perturbation n m ℓ) j, let X := perturbedRat A U
      time X j ≤ (denseSize A₀ b X + 2 ^ j) ^ L)
    (hexact : ∀ U : Perturbation n m ℓ, let X := perturbedRat A U
      steps X ≤ (2 * n) ^ (K * m) * (2 * denseSize A₀ b X) ^ L) :
    ∃ roundsUsed : RatTuple n m → ℕ,
      (∀ U : Perturbation n m ℓ, let X := perturbedRat A U
        First (decideAt A₀ b dual (approx X) (exactRun X)) (roundsUsed X)
          (feasible (realTuple X) R₀ v dual)) ∧
      mean (fun U : Perturbation n m ℓ => 2 * (roundsUsed (perturbedRat A U) : ℝ)) ≤
        2 * (2 * (N : ℝ)) ^ (K * 10000000000 + 267 * (3 * L + 1) + 1) := by
  by_cases pre : preliminary A₀ b dual = true
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro U
      exact ⟨fun _ ht => absurd ht (Nat.not_lt_zero _), true, by simp [decideAt, pre],
        iff_of_true rfl (preliminary_feasible A₀ b h₀ dual pre _)⟩
    · simp only [mean, Nat.cast_zero, mul_zero, Finset.sum_const_zero, zero_div]
      positivity
  have hn := mt (preliminary_iff A₀ b dual h₀).mpr pre
  have hp : dual = false → v ≠ 0 := by
    rintro rfl
    simpa using hn
  have hd : dual = true → ¬ (R₀).PosSemidef := by
    rintro rfl
    simpa using hn
  obtain ⟨hc,hmean⟩ := theorem1_after_probability A₀ b A hA h₀ dual est time
    (fun X => result X = true) steps hdim hp hd bits err correct hfast hexact
  refine ⟨fun X => rounds (fun j => (est X j : ℝ)) (time X) (steps X), ?_, hmean⟩
  intro U
  obtain ⟨hfirst,b',hb',hs⟩ := race_first ((ha U).stages dual) (he U)
  simp only [First, decideAt, if_neg pre, runAt_eq]
  exact ⟨hfirst, b', hb', hs.trans (hc U)⟩

end SmoothedSDP
