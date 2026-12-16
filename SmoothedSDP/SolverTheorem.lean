import SmoothedSDP.DeterminantMachine
import SmoothedSDP.SolverContracts

/-!
# Lemma 3 and Theorem 1 from three generic machine results

All calls to determinant evaluation, rational arithmetic, and the weak
output length estimate are discharged in this project. Each remaining
argument is a separate existence theorem about a binary machine.
-/
noncomputable section
namespace SmoothedSDP
open Uniform Tape

/-- Lemma 3 for ordinary inputs, with a unary precision request. -/
theorem lemma3_machine_of_solvers (pk : PKMachine) (qe : QEMachine) (weak : WeakSDPMachine)
    (dual : Bool) :
    ∃ (D : T) (E : BitMachine.Machine Bool) (a K L : ℕ),
    ∀ {n m : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (X : RatTuple n m)
      (hX : ∀ i, (realTuple X i).IsHermitian)
      (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian), 2 ≤ n →
      let x := Binary.encode A₀ b X
      let M := denseSize A₀ b X
      (∀ k, ∃ q : ℚ, Runs D (pair x (Binary.unary k)) ((M + k) ^ a)
        (Binary.rational q) ∧
        |(q : ℝ) - Work.value A₀ b X hX h₀ dual| ≤ ((2 : ℝ)^k)⁻¹) ∧
      (∃ r, BitMachine.Runs E x ((2*n) ^ (K*m) * (2*M) ^ L) r ∧
        (r = true ↔ feasible (realTuple X) (A₀.map (Rat.cast : ℚ → ℝ))
          (fun i => (b i : ℝ)) dual)) :=
  lemma3_machine rationalDet (Solver.published pk qe weak) dual

set_option exponentiation.threshold 270 in
/-- Lemma 3 on the random grid with a common precision bound. -/
theorem lemma3_of_solvers (pk : PKMachine) (qe : QEMachine) (weak : WeakSDPMachine)
    (dual : Bool) :
    ∃ (D : T) (E : BitMachine.Machine Bool) (a K L : ℕ),
    ∀ {n m ℓ : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (A : RatTuple n m)
      (hA : ∀ i, (realTuple A i).IsHermitian)
      (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian), 2 ≤ n →
      let N := gridSize A₀ b A ℓ
      ∃ k ≤ (2*N)^266, ∀ U : Perturbation n m ℓ,
      let X := perturbedRat A U
      let x := Binary.encode A₀ b X
      (∃ q : ℚ, Runs D (pair x (Binary.unary k)) ((2*N)^a) (Binary.rational q) ∧
        |(q : ℝ) - statistic hA h₀ (fun i => (b i : ℝ)) dual U| ≤ precision n N / 2) ∧
      (∃ r, BitMachine.Runs E x ((2*n) ^ (K*m) * (2*N) ^ L) r ∧
        (r = true ↔ feasible (realTuple X) (A₀.map (Rat.cast : ℚ → ℝ))
          (fun i => (b i : ℝ)) dual)) :=
  lemma3_published rationalDet (Solver.published pk qe weak) dual

/-- Theorem 1 with exact answers on every draw and polynomial mean first halting time. -/
theorem theorem1_of_solvers (pk : PKMachine) (qe : QEMachine) (weak : WeakSDPMachine) :
    ∃ (C : ℝ) (p : ℕ) (D : Bool → BitMachine.Machine Bool), 0 < C ∧
    ∀ {n m ℓ : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (A : RatTuple n m),
      (∀ i, (realTuple A i).IsHermitian) →
      (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian →
      m < n * (n + 1) / 2 → C * Real.logb 2 n ≤ (ℓ : ℝ) →
      ∀ dual : Bool,
      (∀ U : Perturbation n m ℓ, let X := perturbedRat A U
        let x := Binary.encode A₀ b X
        ∃ a, BitMachine.Runs (D dual) x (BitMachine.time (D dual) x) a ∧
          (a = true ↔ feasible (realTuple X) (A₀.map (Rat.cast : ℚ → ℝ))
            (fun i => (b i : ℝ)) dual)) ∧
      mean (fun U : Perturbation n m ℓ =>
        (BitMachine.time (D dual) (Binary.encode A₀ b (perturbedRat A U)) : ℝ))
        ≤ (2 * (gridSize A₀ b A ℓ : ℝ)) ^ p :=
  theorem1_published rationalDet (Solver.published pk qe weak)

end SmoothedSDP
