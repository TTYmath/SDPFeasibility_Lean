import SmoothedSDP.SolverContracts
import SmoothedSDP.DeterminantMachine

/-!
# Independent machine statements for the two parts of Lemma 3

The approximation program needs just the weak optimizer. The exact
programs do not use that optimizer or any quantitative property of it.
-/
noncomputable section
namespace SmoothedSDP
open Uniform Tape

/-- Approximation for an arbitrary unary precision, for either statistic. -/
theorem lemma3_approximation (weak : WeakSDPMachine) (dual : Bool) :
    ∃ (D : T) (a : ℕ),
    ∀ {n m : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (X : RatTuple n m)
      (hX : ∀ i, (realTuple X i).IsHermitian)
      (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian), 2 ≤ n →
      ∀ k, ∃ q : ℚ, Runs D (pair (Binary.encode A₀ b X) (Binary.unary k))
        ((denseSize A₀ b X + k) ^ a) (Binary.rational q) ∧
        |(q : ℝ) - Work.value A₀ b X hX h₀ dual| ≤ ((2 : ℝ)^k)⁻¹ := by
  obtain ⟨h,R,_,hw⟩ := Solver.faces weak
  obtain ⟨D,a,hD⟩ := build_approximation rationalDet hw dual
  refine ⟨D,a,?_⟩
  intro n m _ _ A₀ b X hX h₀ hn k
  let z : Instance := ⟨n,m,A₀,b,X,hn,NeZero.pos m,hX,h₀⟩
  exact ⟨_,hD z k,Work.estimate_error R.full A₀ b X hX h₀ dual k⟩

/-- A bound of the form n^(O(m)) times a polynomial in the realized length. -/
def ExactDecision (dual : Bool) : Prop :=
    ∃ (E : BitMachine.Machine Bool) (a : ℕ),
    ∀ {n m : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (X : RatTuple n m),
      (∀ i, (realTuple X i).IsHermitian) →
      (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian → 2 ≤ n →
      ∃ r, BitMachine.Runs E (Binary.encode A₀ b X) ((n^m * denseSize A₀ b X)^a) r ∧
        (r = true ↔ feasible (realTuple X) (A₀.map (Rat.cast : ℚ → ℝ))
          (fun i => (b i : ℝ)) dual)

namespace Solver
def ctx := Instance.context (fun a => a.n ^ a.m * a.size)
  (fun a => Nat.le_mul_of_pos_left _ (pow_pos (NeZero.pos a.n) _))

theorem exp_le : Poly ctx (fun a => a.n ^ a.m) :=
  (Poly.size ctx).mono fun a => Nat.le_mul_of_pos_right _ (by have := a.size_ge; omega)

theorem exactProgram (dual : Bool) (answer : Instance → Bool)
    (hf : Fast ctx (fun a => [answer a]))
    (hc : ∀ a, answer a = true ↔ feasible (realTuple a.X)
      (a.A.map (Rat.cast : ℚ → ℝ)) (fun i => (a.b i : ℝ)) dual) :
    ExactDecision dual := by
  obtain ⟨M,k,hM⟩ := hf
  refine ⟨finish (fun x => x.getD false) M,k,?_⟩
  intro n m _ _ A b X hX h₀ hn
  let z : Instance := ⟨n,m,A,b,X,hn,NeZero.pos m,hX,h₀⟩
  exact ⟨_,finish_runs (fun x => x.getD false) (hM z),hc z⟩

end Solver
open Solver

/-- Exact primal feasibility on ordinary rational inputs. -/
theorem lemma3_exact_primal (pk : PKMachine) : ExactDecision false := by
  classical
  letI : Closure := closure
  letI : NatOps := natOps
  letI : Arithmetic := arithmetic
  letI : Basic := basicOfArithmetic
  letI : ListOps := listOps
  letI : ReadOps := readOps
  have hx : Fast ctx (fun a => Binary.encode a.A a.b a.X) := Fast.input _
  obtain ⟨hn,hm,_,hb,hX⟩ := parse_ready hx
  have ht : Poly ctx (fun a => a.n ^ min (2 * a.m) (a.n^2)) := by
    refine (exp_le.pow 2).mono fun a => ?_
    rw [← pow_mul, mul_comm a.m]
    exact Nat.pow_le_pow_right (NeZero.pos a.n) (min_le_left _ _)
  have hp := pkTime pk (fun F => decide (linearPSD F)) (fun _ _ => decide_eq_true_iff)
  refine exactProgram false (fun a => decide (linearPSD (primalSystem a.b a.X)))
    (Published.primal hp hn hm hb hX Instance.hn Instance.hm Instance.hX ht) ?_
  intro a
  rw [decide_eq_true_eq]
  exact primal_system_iff _ _

/-- Exact dual feasibility on ordinary rational inputs. -/
theorem lemma3_exact_dual (qe : QEMachine) : ExactDecision true := by
  classical
  letI : Closure := closure
  letI : NatOps := natOps
  letI : Arithmetic := arithmetic
  letI : Basic := basicOfArithmetic
  letI : ReadOps := readOps
  letI : DetArithmetic := ⟨Words.denominator,rationalDet⟩
  letI : ListOps := listOps
  letI : DualOps := dualOps
  have hx : Fast ctx (fun a => Binary.encode a.A a.b a.X) := Fast.input _
  obtain ⟨hn,hm,hA,_,hX⟩ := parse_ready hx
  have hq := qeTime qe (fun F => decide (polynomialFeasible F)) (fun _ => decide_eq_true_iff)
  refine exactProgram true (fun a => decide (polynomialFeasible (dualSystem a.A a.X)))
    (Published.dual hq hn hm hA hX Instance.hn Instance.hm exp_le) ?_
  intro a
  rw [decide_eq_true_eq]
  exact dual_system_iff _ _ a.hX a.h₀

end SmoothedSDP
