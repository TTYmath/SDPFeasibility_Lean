import SmoothedSDP.ExactData
import SmoothedSDP.DenseCode
import SmoothedSDP.BitMachine

/-! Exact decision on ordinary encoded inputs in the range of Theorem 1. -/

namespace SmoothedSDP.Exact

def Decision (dual : Bool) : Prop :=
  ∃ (E : BitMachine.Machine Bool) (a : ℕ),
    ∀ {n m : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (X : RatTuple n m),
      (∀ i, (realTuple X i).IsHermitian) →
      (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian → 2 ≤ n → m < n * (n + 1) / 2 →
      ∃ r, BitMachine.Runs E (Binary.encode A₀ b X) ((n^m * denseSize A₀ b X)^a) r ∧
        (r = true ↔ feasible (realTuple X) (A₀.map (Rat.cast : ℚ → ℝ))
          (fun i => (b i : ℝ)) dual)

end SmoothedSDP.Exact
