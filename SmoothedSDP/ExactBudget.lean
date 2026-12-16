import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith

/-! Integer size estimates for the determinant barrier and its two test scales. -/
namespace SmoothedSDP.Exact

variable {n m M : ℕ}

private theorem fourth (h : 2 ≤ M) : 3 + 3 * M ≤ M ^ 4 := by
  have h₁ : M + 1 ≤ M ^ 2 := by nlinarith
  have h₂ : 3 ≤ M ^ 2 := by omega
  have h₃ := Nat.mul_le_mul h₂ h₁
  rw [← pow_add, show (2 : ℕ) + 2 = 4 from rfl] at h₃
  omega

theorem entry_budget (h : 2 ≤ M) : 8 * 2 ^ (3 * M) ≤ 2 ^ (M ^ 4) := by
  rw [show 8 = 2 ^ 3 from rfl, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (fourth h)

theorem barrier_budget (hn : 2 ≤ n) (hnM : n ≤ M) (hmM : m ≤ M) :
    ((n + 1).factorial * ((m + 2) * 2 ^ (M ^ 4)) ^ (n + 1)) * 2 ^ m ≤ 2 ^ (M ^ 20) := by
  have h := hn.trans hnM
  have hf := (Nat.factorial_le_pow (n + 1)).trans
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n + 1)).le _)
  have hp := Nat.pow_le_pow_left (Nat.mul_le_mul_right (2 ^ (M ^ 4))
    (Nat.lt_two_pow_self (n := m + 2)).le) (n + 1)
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul hf hp)).trans ?_
  rw [← mul_pow, ← pow_add, ← pow_add, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h₁ : n + 1 ≤ M ^ 2 := by nlinarith
  have h₂ : n + 1 + (m + 2 + M ^ 4) ≤ 2 * M ^ 4 := by have := fourth h; omega
  have h₃ := Nat.mul_le_mul h₂ h₁
  rw [mul_assoc, ← pow_add, show (4 : ℕ) + 2 = 6 from rfl] at h₃
  have h₄ : m ≤ M ^ 6 := hmM.trans (Nat.le_self_pow (by decide) _)
  have h₅ : 4 * M ^ 6 ≤ M ^ 8 := by
    rw [show (8 : ℕ) = 2 + 6 from rfl, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
  exact le_trans (by omega : _ ≤ M ^ 8) (Nat.pow_le_pow_right (by omega) (by decide))

theorem exponents (hn : 2 ≤ n) (hM : 2 ≤ M) :
    let B := (n ^ m * M) ^ 100
    let c := (n ^ m * M) ^ 103
    let d := (n ^ m * M) ^ 210
    B + 2 ≤ c ∧ c * B + B + 2 ≤ d := by
  let Z := n ^ m * M
  have hz : 2 ≤ Z := hM.trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  have hb : 1 ≤ Z ^ 100 := one_le_pow₀ (by omega)
  have hc : Z ^ 100 + 2 ≤ Z ^ 103 := by
    have h : 8 * Z ^ 100 ≤ Z ^ 103 := by
      rw [show (103 : ℕ) = 3 + 100 from rfl, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hz 3)
    omega
  have hcb := Nat.le_mul_of_pos_right (Z ^ 103) hb
  have hd : 2 * (Z ^ 103 * Z ^ 100) ≤ Z ^ 210 := by
    rw [← pow_add]
    exact (Nat.mul_le_mul_right _ hz).trans (by
      rw [← pow_succ' Z]
      exact Nat.pow_le_pow_right (by omega) (by decide))
  exact ⟨hc, (show Z ^ 103 * Z ^ 100 + Z ^ 100 + 2 ≤ Z ^ 210 by omega)⟩

end SmoothedSDP.Exact
