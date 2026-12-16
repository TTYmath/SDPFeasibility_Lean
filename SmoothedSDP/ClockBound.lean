import SmoothedSDP.Doubling

/-!
# Time charged through the first useful approximation

All cost hypotheses concern the two routines separately. The index used
in the upper bound is absent from the schedule itself.
-/
noncomputable section
namespace SmoothedSDP.Schedule
open Finset

variable {j L p N : ℕ}

private theorem twice_le_next (hN : 2 ≤ N) (p : ℕ) :
    (2 * N)^p * 2 ≤ (2 * N)^(p+1) := by
  rw [pow_succ]
  exact Nat.mul_le_mul_left _ (by omega)

theorem through_bound (time : ℕ → ℕ) (hN : 2 ≤ N) (hp : 1 ≤ p) (hj : 2 ^ j ≤ (2 * N) ^ p)
    (ht : ∀ k, time k ≤ (N + 2 ^ k) ^ L) :
    through time j ≤ (2 * N)^((p+1) * (L+1)) := by
  have hn : 1 ≤ 2 * N := by omega
  have ht' (k) (hk : k ∈ range (j+1)) : time k + 1 ≤ (2 * N)^((p+1) * L + 1) := by
    have h₁ : 2 ^ k ≤ (2 * N)^p :=
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp hk))).trans hj
    have h₂ : N ≤ (2 * N)^p :=
      (show N ≤ 2 * N by omega).trans (Nat.le_self_pow ((show 0 < p from hp).ne') _)
    have h₃ : N + 2 ^ k ≤ (2 * N)^(p+1) := by
      apply le_trans _ (twice_le_next hN p)
      rw [mul_two]
      exact Nat.add_le_add h₂ h₁
    have h₄ := (ht k).trans (Nat.pow_le_pow_left h₃ L)
    rw [← pow_mul] at h₄
    refine le_trans (Nat.add_le_add_right h₄ 1) (le_trans ?_ (twice_le_next hN _))
    rw [mul_two]
    exact Nat.add_le_add_left (one_le_pow₀ hn) _
  calc
    through time j ≤ ∑ _k ∈ range (j+1), (2 * N)^((p+1) * L + 1) := sum_le_sum ht'
    _ = (j+1) * (2 * N)^((p+1) * L + 1) := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ (2 * N)^p * (2 * N)^((p+1) * L + 1) :=
      Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.trans_le hj)
    _ = _ := by rw [← pow_add, show p + ((p+1) * L + 1) = (p+1) * (L+1) by ring]

/-- Charging two operations per round covers both tests, including the
last round even if only one test needs the operation. -/
def charge (est : ℕ → ℝ) (time : ℕ → ℕ) (E : ℕ) : ℝ :=
  2 * (rounds est time E : ℝ)

variable {Ω : Type} [Fintype Ω]

theorem mean_charge (est : Ω → ℕ → ℝ) (time : Ω → ℕ → ℕ) (E : Ω → ℕ)
    {ε : ℝ} (hj : delta j ≤ ε / 2) (m m₀ : ℕ) :
    mean (fun x => charge (est x) (time x) (E x)) ≤
      2 * mean (if m < m₀ then (fun x => (E x : ℝ)) else
        signCost (fun x => est x j) (fun x => (through (time x) j : ℝ))
          (fun x => (E x : ℝ)) ε) := by
  unfold mean
  rw [← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x _
  unfold charge
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he : (rounds (est x) (time x) (E x) : ℝ) ≤ E x := by
    exact_mod_cast rounds_le_exact (est x) (time x) (E x)
  split
  · exact he
  · unfold signCost
    dsimp only
    split
    · exact he.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
    · rename_i h
      rw [add_zero]
      exact_mod_cast rounds_le_stage (time x) (E x) (hj.trans_lt (lt_of_not_ge h))

end SmoothedSDP.Schedule
