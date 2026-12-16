import SmoothedSDP.OneRow
import SmoothedSDP.PSDProgram
import SmoothedSDP.ReadEntry
import SmoothedSDP.MachineTheorem

/-!
# The primal problem with one constraint, without any external algorithm

For a nonzero target, check the sign of one eigenvalue by computing all
the coefficients of the determinant polynomial. No randomization is needed.
-/
noncomputable section
namespace SmoothedSDP
open Uniform Tape

namespace Row
variable {n : ℕ} [NeZero n]

def test (A : Matrix (Fin n) (Fin n) ℚ) (b : ℚ) : Bool :=
  if b < 0 then decide (0 < Spectrum.score A)
  else if 0 < b then decide (0 < Spectrum.score (-A)) else true

theorem correct (X : RatTuple n 1) (b : Fin 1 → ℚ)
    (hs : ∀ i, (realTuple X i).IsHermitian) :
    test (X 0) (b 0) = true ↔ Sign.Primal (realTuple X) (fun i => (b i : ℝ)) := by
  have hx : realTuple X = fun _ => (X 0).map (Rat.cast : ℚ → ℝ) :=
    funext fun i => congrArg (realTuple X) (Subsingleton.elim i 0)
  have hb : (fun i => (b i : ℝ)) = fun _ : Fin 1 => (b 0 : ℝ) :=
    funext fun i => congrArg (fun j => (b j : ℝ)) (Subsingleton.elim i 0)
  have hA : ((X 0).map (Rat.cast : ℚ → ℝ)).IsHermitian := hs 0
  have hN : ((-X 0).map (Rat.cast : ℚ → ℝ)).IsHermitian := by
    rw [show (-X 0).map (Rat.cast : ℚ → ℝ) = -((X 0).map (Rat.cast : ℚ → ℝ)) by ext; simp]
    exact hA.neg
  rw [hx,hb,oneRow_iff _ _ hA,← Spectrum.nonpositive _ hA,← Spectrum.nonpositive _ hN]
  unfold test
  split_ifs <;> simp

structure Job where
  n : ℕ
  [positive : NeZero n]
  A₀ : Matrix (Fin n) (Fin n) ℚ
  b : Fin 1 → ℚ
  X : RatTuple n 1

attribute [instance] Job.positive

def input (j : Job) := Binary.encode j.A₀ j.b j.X

theorem program : Fast (Words.context input) (fun j => [test (j.X 0) (j.b 0)]) := by
  letI : Closure := closure
  letI : NatOps := natOps
  letI : Arithmetic := arithmetic
  letI : Basic := basicOfArithmetic
  letI : ListOps := listOps
  letI : ReadOps := readOps
  let c := Words.context input
  have hx : Fast c (fun j => Binary.encode j.A₀ j.b j.X) := Fast.input _
  obtain ⟨hn,_,_,hb,hX⟩ := parse_ready hx
  have hz : Key c (fun _ => (0 : Fin 1)) := Fast.const _ _
  have hq := hb.get hz
  have hA := hX.get hz
  have hN : ReadyMatrix c (fun j => -j.X 0) := by
    refine assembleMatrix hn.fin _ ?_
    intro β d r hr i l hi hl
    exact ((hA.pull hr).get hi hl).neg
  have hneg := (Q.const c 0).lt (Q.negCoefMax hn hA)
  have hpos := (Q.const c 0).lt (Q.negCoefMax hn hN)
  refine (hq.negative.cond hneg (((Q.const c 0).lt hq).cond hpos (Fast.const c [true]))).congr ?_
  intro j
  simp only [decide_eq_true_eq,test,Spectrum.score]
  split_ifs <;> rfl

end Row

/-- A polynomial worst-case bound on ordinary inputs, including b = 0. -/
theorem one_row_machine :
    ∃ (D : BitMachine.Machine Bool) (k : ℕ),
    ∀ {n : ℕ} [NeZero n] (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin 1 → ℚ) (X : RatTuple n 1),
      (∀ i, (realTuple X i).IsHermitian) →
      ∃ r, BitMachine.Runs D (Binary.encode A₀ b X) ((denseSize A₀ b X + 2)^k) r ∧
        (r = true ↔ Sign.Primal (realTuple X) (fun i => (b i : ℝ))) := by
  obtain ⟨M,k,hM⟩ := Row.program
  refine ⟨finish (fun x => x.getD false) M,k,?_⟩
  intro n _ A₀ b X hs
  let j : Row.Job := { n := n, A₀ := A₀, b := b, X := X }
  have h : Runs M (Binary.encode A₀ b X) (((Binary.encode A₀ b X).length+2)^k)
      [Row.test (X 0) (b 0)] := hM j
  rw [Binary.encode_length] at h
  exact ⟨_,finish_runs (fun x => x.getD false) h,Row.correct X b hs⟩

/-- The primal conclusion of Theorem 1 for m = 1 holds even at ℓ = 0. -/
theorem theorem1_primal_one :
    ∃ (D : BitMachine.Machine Bool) (p : ℕ),
    ∀ {n ℓ : ℕ} [NeZero n] (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin 1 → ℚ) (A : RatTuple n 1),
      (∀ i, (realTuple A i).IsHermitian) →
      (∀ U : Perturbation n 1 ℓ, let X := perturbedRat A U
        let x := Binary.encode A₀ b X
        ∃ r, BitMachine.Runs D x (BitMachine.time D x) r ∧
          (r = true ↔ Sign.Primal (realTuple X) (fun i => (b i : ℝ)))) ∧
      mean (fun U : Perturbation n 1 ℓ =>
        (BitMachine.time D (Binary.encode A₀ b (perturbedRat A U)) : ℝ))
        ≤ (2 * (gridSize A₀ b A ℓ : ℝ)) ^ p := by
  obtain ⟨D,k,hD⟩ := one_row_machine
  refine ⟨D,3*k,?_⟩
  intro n ℓ _ A₀ b A hA
  have hs (U : Perturbation n 1 ℓ) : ∀ i, (realTuple (perturbedRat A U) i).IsHermitian := by
    have he : realTuple (perturbedRat A U) = perturbed (realTuple A) U :=
      cast_perturbedRat A U
    exact he.symm ▸ symmetric hA U
  constructor
  · intro U
    obtain ⟨r,hr,hc⟩ := hD A₀ b _ (hs U)
    exact ⟨r,hr.first.1,hc⟩
  apply mean_le_of_le
  intro U
  obtain ⟨r,hr,_⟩ := hD A₀ b _ (hs U)
  let N := gridSize A₀ b A ℓ
  have ht : 1 ≤ N := (gridSize_bounds A₀ b A (NeZero.pos n) le_rfl (le_refl N)).2.1
  have hM : denseSize A₀ b (perturbedRat A U) ≤ 4*N := perturbed_denseSize A₀ b A U
  have hl : denseSize A₀ b (perturbedRat A U) + 2 ≤ (2*N)^3 := by
    rw [mul_pow]
    have hN := Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) N
    omega
  have hb := hr.first.2.trans (Nat.pow_le_pow_left hl k)
  rw [← pow_mul] at hb
  exact_mod_cast hb

end SmoothedSDP
