import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a small-value probability bound to the expected cost

This is a finite uniform average. Time bounds on the two routines and the
probability bound are explicit hypotheses. There is no computational model
of either SDP algorithm in this module.
-/
noncomputable section
namespace SmoothedSDP

open Finset
variable {Ω : Type*} [Fintype Ω]

/-- Uniform probability of a finite event. -/
def prob (s : Finset Ω) : ℝ := (s.card : ℝ) / (Fintype.card Ω : ℝ)

/-- Uniform average of a cost on the input grid. -/
def mean (cost : Ω → ℝ) : ℝ := (∑ ω, cost ω) / (Fintype.card Ω : ℝ)

/-- The event in Proposition 2 includes exact zeros. -/
def exceptional (f : Ω → ℝ) (ε : ℝ) : Finset Ω := univ.filter fun ω => |f ω| ≤ ε

theorem switch {f estimate ε : ℝ} (err : |estimate - f| ≤ ε / 2)
    (fallback : |estimate| ≤ ε / 2) : |f| ≤ ε := by
  have h := abs_sub_le f estimate 0
  rw [sub_zero, sub_zero, abs_sub_comm f estimate] at h
  linarith

theorem certified_sign {f estimate ε : ℝ} (err : |estimate - f| ≤ ε / 2)
    (cert : ε / 2 < |estimate|) :
    (0 < f ∧ 0 < estimate) ∨ (f < 0 ∧ estimate < 0) := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp err
  rcases lt_abs.mp cert with h | h
  · left
    constructor <;> linarith
  · right
    constructor <;> linarith

/-- The positive sign means feasible in the dual problem and infeasible in
the primal problem. At a tie the exact routine is used. -/
def decision (dual : Bool) (estimate ε : ℝ) (exactAnswer : Prop) : Prop :=
  if |estimate| ≤ ε / 2 then exactAnswer else if dual then 0 < estimate else estimate < 0

theorem decision_correct {dual : Bool} {f estimate ε : ℝ} {feasible exactAnswer : Prop}
    (err : |estimate - f| ≤ ε / 2)
    (signRule : f ≠ 0 → (feasible ↔ if dual then 0 < f else f < 0))
    (exactRule : exactAnswer ↔ feasible) :
    decision dual estimate ε exactAnswer ↔ feasible := by
  unfold decision
  split
  · exact exactRule
  · rename_i h
    rcases certified_sign err (lt_of_not_ge h) with ⟨hf, he⟩ | ⟨hf, he⟩
    · rw [signRule hf.ne']
      simp [hf, he, hf.not_gt, he.not_gt]
    · rw [signRule hf.ne]
      simp [hf, he, hf.not_gt, he.not_gt]

/-- Time spent by the two-stage algorithm after the preliminary checks. -/
def signCost (estimate fast exactCost : Ω → ℝ) (ε : ℝ) (ω : Ω) : ℝ :=
  fast ω + if |estimate ω| ≤ ε / 2 then exactCost ω else 0

variable [Nonempty Ω]

theorem mean_le_of_le {g : Ω → ℝ} {b : ℝ} (h : ∀ ω, g ω ≤ b) : mean g ≤ b := by
  have hΩ : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hΩ).mpr
  simpa [nsmul_eq_mul, mul_comm] using univ.sum_le_card_nsmul g b (fun ω _ => h ω)

/-- No independence of the fallback event and the exact cost is required. -/
theorem signCost_mean_le {f estimate fast exactCost : Ω → ℝ} {ε P Q : ℝ}
    (err : ∀ ω, |estimate ω - f ω| ≤ ε / 2)
    (hfast : ∀ ω, fast ω ≤ P) (hexact : ∀ ω, exactCost ω ≤ Q) (hQ : 0 ≤ Q) :
    mean (signCost estimate fast exactCost ε) ≤ P + prob (exceptional f ε) * Q := by
  have hΩ : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have point (ω : Ω) : signCost estimate fast exactCost ε ω ≤
      P + if |f ω| ≤ ε then Q else 0 := by
    refine add_le_add (hfast ω) ?_
    by_cases h : |estimate ω| ≤ ε / 2
    · rw [if_pos h, if_pos (switch (err ω) h)]
      exact hexact ω
    · rw [if_neg h]
      split <;> simp [hQ]
  unfold mean prob exceptional
  apply (div_le_iff₀ hΩ).mpr
  refine (sum_le_sum (s := univ) (fun ω _ => point ω)).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul,
    nsmul_eq_mul]
  apply le_of_eq
  field_simp

/-- The random bit lower bound in the theorem implies the grid lower bound. -/
theorem grid_width {n C : ℝ} {ℓ : ℕ} (hn : 0 < n)
    (bits : C * Real.logb 2 n ≤ (ℓ : ℝ)) : n ^ C ≤ (2 : ℝ) ^ ℓ := by
  calc
    n ^ C = (2 : ℝ) ^ (C * Real.logb 2 n) := by
      rw [mul_comm C, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hn]
    _ ≤ (2 : ℝ) ^ (ℓ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) bits
    _ = _ := Real.rpow_natCast _ _

/-- Cancellation of the exponential factor in the worst-case bound. -/
theorem cancel_exact_factor {W n C c : ℝ} {m K : ℕ}
    (hn : 2 ≤ n) (hc : 0 < c) (hC : 2 * (K : ℝ) / c ≤ C)
    (hW : n ^ C ≤ W) : W ^ (-(c * m)) * (2 * n) ^ (K * m) ≤ 1 := by
  have hn₁ : 1 ≤ n := by linarith
  have hn₀ : 0 < n := by linarith
  have hW₀ := (Real.rpow_pos_of_pos hn₀ C).trans_le hW
  have hpow : (2 * n) ^ (K * m) ≤ W ^ (c * m) := by
    calc
      (2 * n) ^ (K * m) ≤ (n * n) ^ (K * m) :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hn hn₀.le) _
      _ = n ^ ((2 : ℝ) * ((K : ℝ) * m)) := by
        rw [← sq, ← pow_mul, ← Real.rpow_natCast]
        push_cast
        rfl
      _ ≤ n ^ (C * (c * m)) := by
        apply Real.rpow_le_rpow_of_exponent_le hn₁
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hC) (by positivity)
      _ ≤ W ^ (c * m) := by
        rw [Real.rpow_mul hn₀.le]
        exact Real.rpow_le_rpow (by positivity) hW (by positivity)
  rw [Real.rpow_neg hW₀.le, inv_mul_le_iff₀ (by positivity), mul_one]
  exact hpow

/-- Explicit polynomial envelope in both branches for fixed K and m₀.
The tail estimate is required only in the large-m branch. -/
theorem expected_cost {f estimate fast exactCost : Ω → ℝ}
    {n N m m₀ ℓ K : ℕ} {ε P C C₀ c : ℝ}
    (hn : 2 ≤ n) (hN : n ≤ N) (hc : 0 < c) (hP : 0 ≤ P)
    (hC : max C₀ (2 * (K : ℝ) / c) ≤ C)
    (bits : C * Real.logb 2 n ≤ (ℓ : ℝ))
    (err : ∀ ω, |estimate ω - f ω| ≤ ε / 2)
    (hfast : ∀ ω, fast ω ≤ P)
    (hexact : ∀ ω, exactCost ω ≤ (2 * (n : ℝ)) ^ (K * m) * P)
    (tail : m₀ ≤ m → (n : ℝ) ^ C₀ ≤ (2 : ℝ) ^ ℓ →
      prob (exceptional f ε) ≤ ((2 : ℝ) ^ ℓ) ^ (-(c * m))) :
    mean (if m < m₀ then exactCost else signCost estimate fast exactCost ε)
      ≤ (2 + (2 * (N : ℝ)) ^ (K * m₀)) * P := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hN' : (n : ℝ) ≤ N := by exact_mod_cast hN
  split
  · rename_i hsmall
    apply mean_le_of_le
    intro ω
    refine (hexact ω).trans (mul_le_mul_of_nonneg_right ?_ hP)
    calc
      (2 * (n : ℝ)) ^ (K * m) ≤ (2 * (N : ℝ)) ^ (K * m) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ (2 * (N : ℝ)) ^ (K * m₀) :=
        pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left K hsmall.le)
      _ ≤ _ := by linarith
  · rename_i hlarge
    have hW := grid_width hn₀ bits
    have htail := tail (le_of_not_gt hlarge)
      ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (n : ℝ))
        (le_trans (le_max_left _ _) hC)).trans hW)
    have hcancel := cancel_exact_factor (m := m) (K := K) hn' hc
      (le_trans (le_max_right _ _) hC) hW
    refine (signCost_mean_le err hfast hexact (by positivity)).trans ?_
    rw [← mul_assoc]
    have hbound := (mul_le_mul_of_nonneg_right htail
      (by positivity : 0 ≤ (2 * (n : ℝ)) ^ (K * m))).trans hcancel
    calc
      _ ≤ P + 1 * P := add_le_add le_rfl (mul_le_mul_of_nonneg_right hbound hP)
      _ ≤ _ := by
        rw [add_mul]
        have : 0 ≤ (2 * (N : ℝ)) ^ (K * m₀) * P := by positivity
        linarith

end SmoothedSDP
