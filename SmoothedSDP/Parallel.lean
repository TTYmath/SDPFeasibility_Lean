import SmoothedSDP.After41
import SmoothedSDP.ClockBound

/-!
# The parallel version of Theorem 1 for unknown original size

The specified routines receive the realized tuple of matrices. Their
cost and accuracy contracts and the two probability estimates are
hypotheses. The simulated clock, the decision and its mean bound use
the same perturbation grid as the main reduction.
-/
noncomputable section
namespace SmoothedSDP
open Matrix Contact Sign Schedule

variable {n m N ℓ K L : ℕ} [NeZero n] [NeZero m]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {B : ℝ} {sufficient : ℝ → ℝ}
variable (hA : ∀ i, (A i).IsHermitian) (h₀ : A₀.IsHermitian) (b : Fin m → ℝ)

abbrev InputTuple (n m : ℕ) := Fin m → Matrix (Fin n) (Fin n) ℝ

/-- Costs are natural numbers. The approximation contract allows any
common polynomial exponent L for a stage requesting 2^j bits.
The sign tests and stopping criterion need no access to N or ℓ. -/
theorem theorem1_parallel (t : Thresholds B K sufficient) (hB : 62589 ≤ B) (dual : Bool)
    (est : InputTuple n m → ℕ → ℝ) (time : InputTuple n m → ℕ → ℕ)
    (exactAnswer : InputTuple n m → Prop) (steps : InputTuple n m → ℕ)
    (hdim : m < n * (n + 1) / 2) (hnN : n ≤ N) (hmN : m ≤ N) (hℓ : ℓ ≤ N)
    (hbase : ∀ i j, BoundedRational N (A₀ i j))
    (hfixed : ∀ i j k, BoundedRational N (A i j k))
    (hb : ∀ i, BoundedRational N (b i))
    (hp : dual = false → b ≠ 0) (hd : dual = true → ¬ A₀.PosSemidef)
    (bits : t.C * Real.logb 2 n ≤ (ℓ : ℝ))
    (err : ∀ (U : Perturbation n m ℓ) j,
      |est (perturbed A U) j - statistic hA h₀ b dual U| ≤ delta j)
    (correct : ∀ U : Perturbation n m ℓ,
      exactAnswer (perturbed A U) ↔ feasible (perturbed A U) A₀ b dual)
    (hfast : ∀ (U : Perturbation n m ℓ) j, time (perturbed A U) j ≤ (N + 2 ^ j) ^ L)
    (hexact : ∀ U : Perturbation n m ℓ, steps (perturbed A U) ≤ (2 * n) ^ (K * m) * (2 * N) ^ L)
    (tests : t.m₀ ≤ m → (n : ℝ) ^ t.C₀ ≤ (2 : ℝ) ^ ℓ →
      ∀ w : Contacts hA h₀ b dual N ℓ, Cross w →
        (∀ U, (if dual then (w U).u else (w U).t) = 0) → TwoBounds w t.ξ B) :
    (∀ U : Perturbation n m ℓ, let X := perturbed A U
      Schedule.answer dual (est X) (time X) (steps X) (exactAnswer X) ↔ feasible X A₀ b dual) ∧
    mean (fun U : Perturbation n m ℓ => let X := perturbed A U
      charge (est X) (time X) (steps X)) ≤
        2 * (2 * (N : ℝ)) ^ (K * t.m₀ + 267 * (L + 1) + 1) := by
  constructor
  · intro U
    apply Schedule.answer_correct (correct U)
    intro j
    have he : |est (perturbed A U) j - statistic hA h₀ b dual U| ≤ 2 * delta j / 2 := by
      rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact err U j
    cases dual with
    | false => exact primal_decision (symmetric hA U) b he (correct U)
    | true => exact dual_decision (symmetric hA U) h₀ he (correct U)
  · have hm := NeZero.ne m
    have hn : 2 ≤ n := by
      by_contra! h
      have hh : n * (n+1) ≤ 1 * 2 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hN := hn.trans hnN
    obtain ⟨j,hj,hpow⟩ := precision_stage hnN hN
    let X := fun U : Perturbation n m ℓ => perturbed A U
    have ht (U : Perturbation n m ℓ) :
        (through (time (X U)) j : ℝ) ≤ (2 * (N : ℝ)) ^ (267 * (L + 1)) := by
      exact_mod_cast through_bound (time (X U)) hN (by decide : 1 ≤ 266) hpow (hfast U)
    have hs (U : Perturbation n m ℓ) : (steps (X U) : ℝ) ≤
        (2 * (n : ℝ)) ^ (K * m) * (2 * (N : ℝ)) ^ (267 * (L + 1)) := by
      have ha := (hexact U).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (show 0 < 2*N by omega) (by omega : L ≤ 267 * (L+1))))
      exact_mod_cast ha
    have ht1 := theorem1_after41 hA h₀ b t hB dual
      (approximation := fun U => est (X U) j) (fast := fun U => (through (time (X U)) j : ℝ))
      (exactCost := fun U => (steps (X U) : ℝ)) (answer := fun U => exactAnswer (X U))
      hdim hnN hmN hℓ hbase hfixed hb hp hd bits
      (fun U => (err U j).trans hj) correct ht hs tests
    exact (mean_charge (fun U => est (X U)) (fun U => time (X U)) (fun U => steps (X U))
      hj m t.m₀).trans (mul_le_mul_of_nonneg_left ht1.2 (by norm_num))

end SmoothedSDP
