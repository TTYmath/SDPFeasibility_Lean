import SmoothedSDP.CountX
import SmoothedSDP.Lemma9

/-!
# Precision for restricting an approximating subspace

A short basis matrix and every difference of two labels with bounded
lifts have entries at most H. The precision base absorbs the loss in
correcting the coordinates by Cramer's rule.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Finset Real
variable {n N p e : ℕ} {W D : ℝ}

/-- A common integer bound, also used for the differences of two labels. -/
def labelSize (N : ℕ) : ℕ := 2 ^ ((N + 2) ^ 8)

theorem labelSize_pos (N : ℕ) : 1 ≤ labelSize N := one_le_pow₀ (by decide)

private theorem size_nat (hn : 2 ≤ n) (hnN : n ≤ N) (hp : p ≤ n ^ 2) (he : e ≤ p) :
    2 * (p + 1) * n ^ (7 * e) * (2 ^ N) ^ (n ^ 2) ≤ labelSize N := by
  let b := (N+2)^2
  have hb : 16 ≤ b := Nat.pow_le_pow_left (by omega : 4 ≤ N+2) 2
  have hn' : n ^ 2 ≤ b := Nat.pow_le_pow_left (by omega) 2
  have hN : N ≤ b := (show N ≤ N+2 by omega).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hn₂ : n ≤ 2 ^ b := (hnN.trans hN).trans Nat.lt_two_pow_self.le
  have hp₂ : p + 1 ≤ 2 ^ b := by have := Nat.lt_two_pow_self (n := b); omega
  have h₂ : 2 ≤ 2 ^ b := by omega
  have h₃ : 2 ^ N ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hN
  have hh : b + b + b * (7 * e) + b * (n ^ 2) ≤ (N+2)^8 := by
    calc
      _ ≤ b + b + b * (7 * b) + b * b := by gcongr; omega
      _ ≤ 10 * (b*b) := by nlinarith
      _ ≤ (b*b) * (b*b) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by unfold b; ring
  calc
    _ ≤ 2^b * 2^b * (2^b)^(7*e) * (2^b)^(n^2) := by gcongr
    _ = 2^(b + b + b * (7*e) + b * (n^2)) := by simp only [pow_add, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hh

theorem label_size (hn : 2 ≤ n) (hnN : n ≤ N) (hp : p ≤ n ^ 2) (he : e ≤ p)
    (hD : 1 ≤ D) (hb : D ≤ ((2 : ℝ) ^ N) ^ (n ^ 2)) :
    2 * ((p : ℝ) + 1) * ((n : ℝ) ^ (7 * e) * D) ≤ labelSize N := by
  rw [← mul_assoc]
  have : 0 ≤ D := zero_le_one.trans hD
  refine (mul_le_mul_of_nonneg_left hb (by positivity :
    0 ≤ 2 * ((p : ℝ) + 1) * (n : ℝ) ^ (7 * e))).trans ?_
  exact_mod_cast size_nat hn hnN hp he

private theorem loss_nat (hnN : n ≤ N) (hp : p ≤ n ^ 2) (he : e ≤ p) :
    p * (1 + e * labelSize N * (e.factorial * labelSize N ^ e) * 4) ≤ 2 ^ ((N + 2) ^ 100) := by
  let b := (N + 2)^8
  let H := 2 ^ b
  have hb : 16 ≤ b :=
    (show 16 ≤ 2 ^ 8 by decide).trans (Nat.pow_le_pow_left (by omega) _)
  have hH : 4 ≤ H := (by omega : 4 ≤ b).trans Nat.lt_two_pow_self.le
  have hp' : p ≤ b := hp.trans ((Nat.pow_le_pow_left (by omega : n ≤ N+2) 2).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 8)))
  have hpH : p ≤ H := hp'.trans Nat.lt_two_pow_self.le
  have heH : e ≤ H := he.trans hpH
  have he' : e ≤ b := he.trans hp'
  have ht : labelSize N = H := rfl
  have hexp : b + (b + (b + b + (b*b+b*b) + b)) ≤ (N + 2)^100 := by
    calc
      _ ≤ 8 * (b * b) := by nlinarith
      _ ≤ b * (b * b) := Nat.mul_le_mul_right _ (by omega)
      _ = (N + 2) ^ 24 := by unfold b; ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hfac : e.factorial ≤ H ^ b :=
    (Nat.factorial_le_pow e).trans ((Nat.pow_le_pow_left heH _).trans
      (Nat.pow_le_pow_right (by omega) he'))
  rw [ht]
  calc
    _ ≤ H * (1 + H * H * (H ^ b * H ^ b) * H) := by gcongr; omega
    _ ≤ H * (H * (H * H * (H ^ b * H ^ b) * H)) := by
      apply Nat.mul_le_mul_left
      have hx : 1 ≤ H * H * (H ^ b * H ^ b) * H := by
        have : 0 < H := by omega
        exact Nat.one_le_of_lt (by positivity)
      nlinarith
    _ = 2 ^ (b + (b + (b + b + (b*b+b*b) + b))) := by
      unfold H
      simp only [pow_add, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp

theorem label_precision (hnN : n ≤ N) (hp : p ≤ n ^ 2) (he : e ≤ p) :
    (p : ℝ) * (1 + e * (labelSize N : ℝ) *
      ((e.factorial : ℝ) * (labelSize N : ℝ) ^ e) * 4) ≤ precisionBase N := by
  unfold precisionBase
  exact_mod_cast loss_nat hnN hp he

end SmoothedSDP.Lattice
