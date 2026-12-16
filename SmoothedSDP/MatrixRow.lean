import SmoothedSDP.Equation41
import SmoothedSDP.FromTests

/-!
# The matrix row of Lemma 5

The statements here have no remaining probability hypothesis. The
lower threshold on m follows from the cutoff already used in Theorem 1.
-/
noncomputable section
namespace SmoothedSDP
open Contact Lattice Matrix

variable {n m N ℓ s e u K : ℕ} [NeZero n] [NeZero m]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ i, (A i).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {ξ B : ℝ} {sufficient : ℝ → ℝ}

omit [NeZero n] [NeZero m] in
theorem Thresholds.matrix_range (t : Thresholds B K sufficient) (hB : 62589 ≤ B)
    (hdim : m < n * (n + 1) / 2) (hcut : t.m₀ ≤ m)
    (hgrid : (n : ℝ) ^ t.C₀ ≤ (2 : ℝ) ^ ℓ) :
    3 ≤ n ∧ 512 ^ 2 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℝ) ^ 1093225 ≤ (2 : ℝ) ^ ℓ := by
  have hlarge : 720 ≤ t.ξ * m :=
    t.large.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hcut) t.pos.le)
  have hm : 512 ^ 2 ≤ m := by
    have hh := mul_le_mul_of_nonneg_right t.small (Nat.cast_nonneg (α := ℝ) m)
    exact_mod_cast (by linarith : (512 : ℝ) ^ 2 ≤ m)
  have hn : 3 ≤ n := by
    by_contra! h
    have hh : n * (n+1) ≤ 2 * 3 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hmn : m ≤ n ^ 2 := by
    have hh : n * (n + 1) ≤ 2 * n ^ 2 := by nlinarith
    omega
  refine ⟨hn,hm,hmn,le_trans ?_ hgrid⟩
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
    (by push_cast; linarith [t.absorb])

omit [NeZero n] [NeZero m] in
theorem matrix_width (hn : 3 ≤ n) (hw : (n : ℝ) ^ 1093225 ≤ (2 : ℝ) ^ ℓ) :
    (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ :=
  (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega) : (1 : ℝ) ≤ n)
    (by decide : 1000 ≤ 1093225)).trans hw

/-- Third row of Lemma 5 for each matrix label, including the sums over
all rational spaces, pivot classes, band sizes and choices of columns. -/
theorem matrix_row (w : Contacts hA h₀ b dual N ℓ) (s e u : ℕ)
    (hn : 3 ≤ n) (hm : 512 ^ 2 ≤ m) (hmn : m ≤ n ^ 2) (hnN : n ≤ N) (hmN : m ≤ N)
    (hℓ : ℓ ≤ N) (hA₀ : ∀ i j, |A₀ i j| ≤ (2 : ℝ) ^ N)
    (hf : ∀ l i j, |A l i j| ≤ (2 : ℝ) ^ N)
    (hW : (n : ℝ) ^ 1093225 ≤ (2 : ℝ) ^ ℓ) (hx : 0 ≤ ξ) (hx' : ξ ≤ 1 / 1000)
    (hB : 62589 ≤ B) :
    prob (part (badGrid hA h₀ b dual N ℓ) (fun U =>
      selected (directions (w U)) ((2 : ℝ) ^ ℓ) ξ n N m (true, s, e, u))) ≤
        (n : ℝ) ^ (B * e * m) * ((2 : ℝ) ^ ℓ) ^ ((B * ξ - 3 / 100) * e * m) := by
  have hw := matrix_width hn hW
  have ht := (column_test w s e u hn hm hmn hnN hℓ hw hx hx').second
    hn (by omega) hmn hnN hmN hℓ hA₀ hf hw hx'
  have hmtest := matrix_case ht hn (by omega) hmn hnN hℓ hw hx hx'
    (show 303 ≤ B by linarith) (by norm_num [reverseCost]; exact hB) hW
  exact hmtest.bound (by omega) hnN hmn
    ((pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega) : (1 : ℝ) ≤ n)
      (by decide : 400 ≤ 1000)).trans hw) hℓ hf

end SmoothedSDP
