import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive semidefiniteness of the perturbed block in the constant-bit example. -/

namespace SmoothedSDP.Example
open Matrix

private theorem perturbation {a b e W : ℝ} (hw : 0 < W) (he : |e| ≤ 2 * W) :
    -(W * a ^ 2) - W * b ^ 2 ≤ a * (e * b) := by
  have h : 2 * |a| * |b| ≤ a ^ 2 + b ^ 2 := by
    nlinarith only [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have hh : |a * (e * b)| ≤ W * (a ^ 2 + b ^ 2) := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ |a| * (2 * W * |b|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (abs_nonneg b)) (abs_nonneg a)
      _ = W * (2 * |a| * |b|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h hw.le
  linarith only [(abs_le.mp hh).1]

/-- Deleting the zero row and column leaves a block within 2W entrywise
of 4nW times the identity. Its contribution to every quadratic form is
nonnegative, by summing the elementary two-variable perturbation bound. -/
theorem block_psd {n : ℕ} {W : ℝ} (hw : 0 < W) {M : Matrix (Fin n) (Fin n) ℝ}
    (hs : M.IsHermitian) (j : Fin n) (hz : ∀ i, M i j = 0)
    (h : ∀ i k, i ≠ j → k ≠ j →
      |M i k - (if i = k then 4 * (n : ℝ) * W else 0)| ≤ 2 * W) :
    M.PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hs, ?_⟩
  intro x
  let q : Fin n → ℝ := fun i => if i = j then 0 else W * (x i) ^ 2
  have hq (i : Fin n) : 0 ≤ q i := by unfold q; split <;> positivity
  have hentry (i k : Fin n) :
      (if i = k then 4 * (n : ℝ) * q i else 0) - q i - q k ≤ x i * (M i k * x k) := by
    by_cases hi : i = j
    · subst i
      have hz' : M j k = 0 := by rw [← hs.apply, hz, star_zero]
      have qj : q j = 0 := by simp [q]
      simp [qj, hz', hq k]
    by_cases hk : k = j
    · subst k
      have qj : q j = 0 := by simp [q]
      simp [qj, hz, hi, hq i]
    have hh := perturbation (a := x i) (b := x k) hw (h i k hi hk)
    by_cases hik : i = k
    · subst k
      simp only [q, if_true, if_neg hi] at hh ⊢
      linarith only [hh]
    · simp only [q, if_neg hik, if_neg hi, if_neg hk] at hh ⊢
      linarith only [hh]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun k _ => hentry i k))
  simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
  apply le_trans _ hsum
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have htot : 0 ≤ ∑ i, q i := Finset.sum_nonneg (fun i _ => hq i)
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) htot]

end SmoothedSDP.Example

