import SmoothedSDP.Theorem1
import SmoothedSDP.ColumnTest

/-!
# Theorem 1 after counting the pivot classes

The fixed-minor test is formulated directly on the independent second
draw. After41.lean applies this reduction with the fixed-minor test proved.
-/

noncomputable section
namespace SmoothedSDP
open Sign Contact Lattice

variable {n m N ℓ K L : ℕ} [NeZero n] [NeZero m]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {B : ℝ} {sufficient : ℝ → ℝ}
variable (hA : ∀ i, (A i).IsHermitian) (h₀ : A₀.IsHermitian) (b : Fin m → ℝ)

/-- The constant C pays for the polynomial overhead per dimension in
the second matrix test. The grid cutoff already absorbs this overhead. -/
theorem theorem1_from_tests {C : ℕ} (t : Thresholds B K sufficient)
    (hB : 303 ≤ B) (hC : 125 + 2 * (C : ℝ) ≤ B) (dual : Bool)
    {approximation fast exactCost : Perturbation n m ℓ → ℝ}
    {answer : Perturbation n m ℓ → Prop}
    (hdim : m < n * (n + 1) / 2) (hnN : n ≤ N) (hmN : m ≤ N) (hℓ : ℓ ≤ N)
    (hbase : ∀ i j, BoundedRational N (A₀ i j))
    (hfixed : ∀ i j k, BoundedRational N (A i j k))
    (hb : ∀ i, BoundedRational N (b i))
    (hp : dual = false → b ≠ 0) (hd : dual = true → ¬ A₀.PosSemidef)
    (bits : t.C * Real.logb 2 n ≤ (ℓ : ℝ))
    (err : ∀ U, |approximation U - statistic hA h₀ b dual U| ≤ precision n N / 2)
    (correct : ∀ U, answer U ↔ feasible (perturbed A U) A₀ b dual)
    (hfast : ∀ U, fast U ≤ (2 * (N : ℝ)) ^ L)
    (hexact : ∀ U, exactCost U ≤ (2 * (n : ℝ)) ^ (K * m) * (2 * (N : ℝ)) ^ L)
    (tests : t.m₀ ≤ m → (n : ℝ) ^ t.C₀ ≤ (2 : ℝ) ^ ℓ →
      ∀ w : Contacts hA h₀ b dual N ℓ, Cross w →
        (∀ U, (if dual then (w U).u else (w U).t) = 0) → ColumnBounds w t.ξ B C) :
    (∀ U, (if m < t.m₀ then answer U else
      decision dual (approximation U) (precision n N) (answer U)) ↔
        feasible (perturbed A U) A₀ b dual) ∧
    mean (if m < t.m₀ then exactCost else signCost approximation fast exactCost (precision n N))
      ≤ (2 * (N : ℝ)) ^ (K * t.m₀ + L + 1) := by
  refine conditional_theorem1 hA h₀ b t (by linarith : 163 ≤ B) dual hdim hnN hmN hℓ
    hbase hfixed hb hp hd bits err correct hfast hexact ?_
  intro hcut hgrid w hc hz
  have hlarge : 720 ≤ t.ξ * m :=
    t.large.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hcut) t.pos.le)
  have hm₁ : 5 ≤ m := by
    have hh := mul_le_mul_of_nonneg_right t.small (Nat.cast_nonneg (α := ℝ) m)
    exact_mod_cast (by linarith : (5 : ℝ) ≤ m)
  have hn : 3 ≤ n := by
    by_contra! h
    have hh : n * (n+1) ≤ 2 * 3 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hmn : m ≤ n ^ 2 := by
    have hh : n * (n + 1) ≤ 2 * n ^ 2 := by nlinarith
    omega
  have hw (j : ℕ) (hj : (j : ℝ) ≤ t.C₀) : (n : ℝ) ^ j ≤ (2 : ℝ) ^ ℓ := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ n by omega)) hj).trans hgrid
  have h0 := t.absorb
  have hW := hw 1000 (by push_cast; linarith)
  have htest := (tests hcut hgrid w hc hz).tests hn (by omega) hmn hnN hmN hℓ
    (fun i j => (hbase i j).abs_le) (fun l i j => (hfixed l i j).abs_le) hW t.small
  exact htest.remaining hn (by omega) hmn hnN hℓ hW t.pos.le t.small hB
    (by push_cast; linarith) (hw (35 * (C + 2 + 1)) (by push_cast; linarith))

end SmoothedSDP
