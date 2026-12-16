import SmoothedSDP.Counts
import SmoothedSDP.Grid
import SmoothedSDP.Sign

/-!
# Correctness on SDP data and cost on a random grid

The approximation and the exact fallback are specified by their guarantees.
The cost reduction takes as inputs the three finite counting estimates and
the two routine cost bounds. No claim of a formal Turing machine construction
or of an unconditional bound on input-dependent witnesses is made here.
-/
noncomputable section
namespace SmoothedSDP

open Sign
variable {n m : ℕ} [NeZero n] [NeZero m]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable (hA : ∀ i, (A i).IsHermitian) (h₀ : A₀.IsHermitian) (b : Fin m → ℝ)
variable {estimate ε : ℝ} {answer : Prop}

theorem primal_decision (err : |estimate - fP hA b| ≤ ε / 2)
    (exactRule : answer ↔ Primal A b) :
    decision false estimate ε answer ↔ Primal A b := by
  apply decision_correct err _ exactRule
  intro h
  rcases lt_or_gt_of_ne h with h | h
  · simp [primal_neg hA h, h]
  · simp [primal_pos hA h, h.not_gt]

omit [NeZero m] in
theorem dual_decision (err : |estimate - fD hA h₀| ≤ ε / 2)
    (exactRule : answer ↔ Dual A A₀) :
    decision true estimate ε answer ↔ Dual A A₀ := by
  apply decision_correct err _ exactRule
  intro h
  rcases lt_or_gt_of_ne h with h | h
  · simp [dual_neg hA h₀ h, h.not_gt]
  · simp [dual_pos hA h₀ h, h]

/-- The one-call sign test in Section 2 with the exact threshold from the draft. -/
def precision (n N : ℕ) : ℝ :=
  (((2 : ℝ) ^ ((N + 2) ^ 100 : ℕ)) ^ (100 * n ^ 160 : ℕ))⁻¹

/-- The threshold is positive. Keep the large powers symbolic. -/
theorem precision_pos (n N : ℕ) : 0 < precision n N := by unfold precision; positivity

/-- The number of bits of accuracy requested for the sign approximation. -/
theorem precision_bits (n N : ℕ) :
    2 / precision n N = (2 : ℝ) ^ (1 + (N + 2) ^ 100 * (100 * n ^ 160) : ℕ) := by
  rw [precision, div_inv_eq_mul, pow_add, pow_one, ← pow_mul]

abbrev Perturbation (n m ℓ : ℕ) := Grid.Sample n m (2 ^ ℓ)

def perturbed (A : Fin m → Matrix (Fin n) (Fin n) ℝ) {ℓ : ℕ}
    (U : Perturbation n m ℓ) (i : Fin m) := A i + Grid.noise (U i)

omit [NeZero n] [NeZero m] in
include hA in
theorem symmetric {ℓ : ℕ} (U : Perturbation n m ℓ) (i : Fin m) :
    (perturbed A U i).IsHermitian :=
  (hA i).add (Matrix.isHermitian_iff_isSymm.mpr (Grid.noise_symm _))

/-- Use either statistic on the actual upper-triangular product grid. -/
def statistic {ℓ : ℕ} (dual : Bool) (U : Perturbation n m ℓ) : ℝ :=
  if dual then fD (symmetric hA U) h₀ else fP (symmetric hA U) b

/-- Explicit conditional reduction of Theorem 1. The parameter B bounds the
constants implicit in the counting table, C₀ is a sufficient grid exponent,
P is a common polynomial budget evaluated at N, and K bounds the exact test.
The type ι indexes the two subspace cases, with all choices of A, e and β.
We use this after the preliminary checks. -/
theorem cost_from_counts {ι : Type} {ℓ N m₀ K : ℕ} {ξ B C C₀ P : ℝ} (dual : Bool)
    {approximation fast exactCost : Perturbation n m ℓ → ℝ}
    (hn : 2 ≤ n) (hN : n ≤ N) (hP : 0 ≤ P)
    (hB : 0 ≤ B) (hξ : 0 < ξ) (htiny : (B + 2) * ξ ≤ 3 / 200)
    (hlarge : 720 ≤ ξ * m₀) (hC₀ : 1 ≤ C₀) (habsorb : 2 * B ≤ C₀ * (3 / 400))
    (hC : max C₀ (2 * (K : ℝ) / (ξ / 720)) ≤ C)
    (bits : C * Real.logb 2 n ≤ (ℓ : ℝ))
    (err : ∀ U, |approximation U - statistic hA h₀ b dual U| ≤ precision n N / 2)
    (hfast : ∀ U, fast U ≤ P)
    (hexact : ∀ U, exactCost U ≤ (2 * (n : ℝ)) ^ (K * m) * P)
    (counts : m₀ ≤ m → (n : ℝ) ^ C₀ ≤ (2 : ℝ) ^ ℓ →
      Nonempty (ThreeCounts (exceptional (statistic (ℓ := ℓ) hA h₀ b dual) (precision n N))
        n ((2 : ℝ) ^ ℓ) m B ξ ι)) :
    mean (if m < m₀ then exactCost else signCost approximation fast exactCost (precision n N))
      ≤ (2 + (2 * (N : ℝ)) ^ (K * m₀)) * P := by
  letI : NeZero (2 ^ ℓ : ℕ) := ⟨by positivity⟩
  refine expected_cost hn hN (by positivity) hP hC bits err hfast hexact ?_
  intro hm hgrid
  obtain ⟨rows⟩ := counts hm hgrid
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hw : 2 ≤ (2 : ℝ) ^ ℓ := by
    refine hn'.trans (le_trans ?_ hgrid)
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hC₀
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  exact rows.tail hn' hw hm' hB hξ htiny habsorb hgrid
    (hlarge.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) hξ.le))

end SmoothedSDP
