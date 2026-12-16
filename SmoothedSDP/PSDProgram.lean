import SmoothedSDP.DeterminantMachine
import SmoothedSDP.UniformPSD

/-! A standalone binary decision machine for positive semidefiniteness. -/
noncomputable section
namespace SmoothedSDP
open Uniform Tape

namespace Spectrum
variable {n : ℕ} [NeZero n]

def score (A : Matrix (Fin n) (Fin n) ℚ) :=
  faceEstimate fun j : Fin n => -FL.coef A (j.val + 1)

theorem nonpositive (A : Matrix (Fin n) (Fin n) ℚ)
    (h : (A.map (Rat.cast : ℚ → ℝ)).IsHermitian) :
    score A ≤ 0 ↔ (A.map (Rat.cast : ℚ → ℝ)).PosSemidef := by
  rw [FL.psd_iff _ h,score,faceEstimate_le]
  simp

structure Job where
  n : ℕ
  [positive : NeZero n]
  A : Matrix (Fin n) (Fin n) ℚ

attribute [instance] Job.positive

theorem run :
    ∃ (M : T) (k : ℕ), ∀ (n : ℕ) [NeZero n] (A : Matrix (Fin n) (Fin n) ℚ),
      Runs M (mat A) (((mat A).length + 2)^k) [decide (score A ≤ 0)] := by
  letI : Closure := closure
  letI : NatOps := natOps
  letI : Arithmetic := arithmetic
  letI : Basic := basicOfArithmetic
  let c := Words.context (fun j : Job => mat j.A)
  have hA : ReadyMatrix c Job.A := Fast.input _
  have hn : N c Job.n := by
    simpa only [Fintype.card_fin] using hA.keys.count
  obtain ⟨M,k,hM⟩ := (Q.negCoefMax hn hA).nonpositive
  exact ⟨M,k,fun n _ A => hM {n := n, A := A}⟩

end Spectrum

/-- Tests a symmetric rational matrix of arbitrary positive order.
The machine receives the indexed matrix word and learns the order from it. -/
theorem psd_machine :
    ∃ (D : BitMachine.Machine Bool) (k : ℕ), ∀ (n : ℕ) [NeZero n]
      (A : Matrix (Fin n) (Fin n) ℚ),
      (A.map (Rat.cast : ℚ → ℝ)).IsHermitian →
      ∃ b, BitMachine.Runs D (mat A) (((mat A).length + 2)^k) b ∧
        (b = true ↔ (A.map (Rat.cast : ℚ → ℝ)).PosSemidef) := by
  obtain ⟨M,k,hM⟩ := Spectrum.run
  refine ⟨finish (fun x => x.getD false) M,k,?_⟩
  intro n _ A h
  exact ⟨decide (Spectrum.score A ≤ 0),finish_runs (fun x => x.getD false) (hM n A),
    decide_eq_true_iff.trans (Spectrum.nonpositive A h)⟩

end SmoothedSDP
