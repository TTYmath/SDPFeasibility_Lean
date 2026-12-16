import SmoothedSDP.SolverContracts
import SmoothedSDP.SingleProblem
import SmoothedSDP.DeterminantMachine

/-!
# Theorem 1 separately for the primal and dual problems

The coefficient test for the sign of the least eigenvalue means that
polynomial decision and weak optimization suffice for the dual problem.
The primal problem uses linear PSD feasibility and weak optimization.
-/
noncomputable section
namespace SmoothedSDP
open Uniform Tape

/-- Conclusion of Theorem 1 for one fixed problem. -/
def SmoothedDecision (dual : Bool) : Prop :=
    ∃ (C : ℝ) (p : ℕ) (D : BitMachine.Machine Bool), 0 < C ∧
    ∀ {n m ℓ : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (A : RatTuple n m),
      (∀ i, (realTuple A i).IsHermitian) →
      (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian →
      m < n * (n + 1) / 2 → C * Real.logb 2 n ≤ (ℓ : ℝ) →
      (∀ U : Perturbation n m ℓ, let X := perturbedRat A U
        let x := Binary.encode A₀ b X
        ∃ a, BitMachine.Runs D x (BitMachine.time D x) a ∧
          (a = true ↔ feasible (realTuple X) (A₀.map (Rat.cast : ℚ → ℝ))
            (fun i => (b i : ℝ)) dual)) ∧
      mean (fun U : Perturbation n m ℓ =>
        (BitMachine.time D (Binary.encode A₀ b (perturbedRat A U)) : ℝ))
        ≤ (2 * (gridSize A₀ b A ℓ : ℝ)) ^ p

theorem Solver.oneSide (weak : WeakSDPMachine) (dual : Bool)
    (solve : ∀ {h : ℕ} (R : Responses h), BySide R dual) : SmoothedDecision dual := by
  obtain ⟨h,R,hh,hw⟩ := Solver.faces weak
  letI : Closure := closure
  letI : NatOps := natOps
  letI : Arithmetic := arithmetic
  letI : Basic := basicOfArithmetic
  letI : ListOps := listOps
  letI : ReadOps := readOps
  letI : DetArithmetic := ⟨Words.denominator,rationalDet⟩
  letI : DualOps := dualOps
  obtain ⟨F,i,hF⟩ := Published.front_machine hw dual
  obtain ⟨E,j,hE⟩ := Published.back_machine hh dual (solve R)
  refine theorem1_single (alg := R.full) (d := i+j) dual F E ?_ ?_
  · intro n m _ _ A b X hn hX h₀
    let a : Instance := ⟨n,m,A,b,X,hn,NeZero.pos m,hX,h₀⟩
    have ht : 0 < a.frontTime R dual := lt_of_lt_of_le
      ((by decide : 0 < 2).trans_le a.size_ge) (Instance.front_le R dual a)
    exact (hF a).mono (Nat.pow_le_pow_right ht (Nat.le_add_right i j))
  · intro n m _ _ A b X hn hX h₀
    let a : Instance := ⟨n,m,A,b,X,hn,NeZero.pos m,hX,h₀⟩
    have ht : 0 < a.backTime R dual := lt_of_lt_of_le
      ((by decide : 0 < 2).trans_le a.size_ge) (Instance.back_le R dual a)
    exact (hE a).mono (Nat.pow_le_pow_right ht (Nat.le_add_left j i))

/-- Primal Theorem 1 requires no polynomial decision algorithm. -/
theorem theorem1_primal (pk : PKMachine) (weak : WeakSDPMachine) : SmoothedDecision false :=
  Solver.oneSide weak false (fun R => Solver.pkRoutine pk R)

/-- Dual Theorem 1 requires no exact linear PSD feasibility algorithm. -/
theorem theorem1_dual (qe : QEMachine) (weak : WeakSDPMachine) : SmoothedDecision true :=
  Solver.oneSide weak true (fun R => Solver.qeRoutine qe R)

end SmoothedSDP
