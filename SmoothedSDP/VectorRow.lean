import SmoothedSDP.VectorFirst
import SmoothedSDP.XSecond
import SmoothedSDP.XCombine

/-!
# Section 5 and the vector row of Lemma 5

Both estimates in the sum over records are proved for the independent
uniform draws, with the same fixed kernel basis throughout.
-/
noncomputable section
namespace SmoothedSDP
open Contact Matrix Lattice

variable {n m N ℓ : ℕ} [NeZero n]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ i, (A i).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {ξ B : ℝ}

omit [NeZero n] in
private theorem vector_dim (hdim : m < n * (n + 1) / 2) : m ≤ n ^ 2 := by
  have hh : n * (n + 1) ≤ 2 * n ^ 2 := by nlinarith
  omega

/-- Section 5 for a single arbitrary rational subspace. -/
theorem fixed_vector_gain (w : Contacts hA h₀ b dual N ℓ) (s e u : ℕ)
    (hn : 3 ≤ n) (hm : 512 ^ 2 ≤ m) (hdim : m < n * (n + 1) / 2)
    (hnN : n ≤ N) (hmN : m ≤ N) (hℓ : ℓ ≤ N)
    (hA₀ : ∀ i j, |A₀ i j| ≤ (2 : ℝ) ^ N) (hf : ∀ l i j, |A l i j| ≤ (2 : ℝ) ^ N)
    (hW : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ) (hξ : ξ ≤ 1 / 1000) (hB : 200000 ≤ B) :
    FixedXGain (fun U => directions (w U)) ((2 : ℝ) ^ ℓ) ξ B N s e u := by
  have hw := (pow_le_pow_right₀
    (show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega)) (by decide : 400 ≤ 1000)).trans hW
  have hmn := vector_dim hdim
  refine fixed_x_from_tests w s e u hn (by omega) hdim hnN hmN hℓ hA₀ hf hw hξ hB ?_ ?_
  · rintro Q D k ⟨U,hU⟩ hD
    obtain ⟨hs,_,_,_,_,_,hβ,hle⟩ := hU.1.parameters hξ
    exact vector_first w Q D ξ s u k hD hn hm hmn hnN hmN hℓ hs hW hβ hle
  · rintro Q D k ⟨U,hU⟩ hD
    obtain ⟨hs,_,_,he,_,_,hβ,hle⟩ := hU.1.parameters hξ
    exact vector_second w Q D ξ s u k hD hn hm hmn hnN hmN hℓ hs (by omega) hf hW hβ hle

theorem fixed_vector (w : Contacts hA h₀ b dual N ℓ) (s e u : ℕ)
    (hn : 3 ≤ n) (hm : 512 ^ 2 ≤ m) (hdim : m < n * (n + 1) / 2)
    (hnN : n ≤ N) (hmN : m ≤ N) (hℓ : ℓ ≤ N)
    (hA₀ : ∀ i j, |A₀ i j| ≤ (2 : ℝ) ^ N) (hf : ∀ l i j, |A l i j| ≤ (2 : ℝ) ^ N)
    (hW : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ) (hξ : ξ ≤ 1 / 1000) (hB : 200000 ≤ B) :
    FixedX (fun U => directions (w U)) ((2 : ℝ) ^ ℓ) ξ B N s e u :=
  (fixed_vector_gain w s e u hn hm hdim hnN hmN hℓ hA₀ hf hW hξ hB).weak
    (one_le_pow₀ one_le_two)

/-- Both inequalities in (33), with an explicit constant after absorbing
the exponential overhead into the power of n. -/
theorem vector_equation33 (w : Contacts hA h₀ b dual N ℓ) (s e u : ℕ)
    (hn : 3 ≤ n) (hm : 512 ^ 2 ≤ m) (hdim : m < n * (n + 1) / 2)
    (hnN : n ≤ N) (hmN : m ≤ N) (hℓ : ℓ ≤ N)
    (hA₀ : ∀ i j, |A₀ i j| ≤ (2 : ℝ) ^ N) (hf : ∀ l i j, |A l i j| ≤ (2 : ℝ) ^ N)
    (hW : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ) (hξ : ξ ≤ 1 / 1000) (hB : 200000 ≤ B) :
    prob (part (badGrid hA h₀ b dual N ℓ) (fun U =>
      selected (directions (w U)) ((2 : ℝ) ^ ℓ) ξ n N m (false, s, e, u))) ≤
      (n : ℝ) ^ (B * e * m) * ((2 : ℝ) ^ ℓ) ^
        (-3 / 100 * e * m - 3 / 100 * m + B * beta ((2 : ℝ) ^ ℓ) (false, s, e, u) * e) ∧
      (n : ℝ) ^ (B * e * m) * ((2 : ℝ) ^ ℓ) ^
        (-3 / 100 * e * m - 3 / 100 * m + B * beta ((2 : ℝ) ^ ℓ) (false, s, e, u) * e) ≤
      (n : ℝ) ^ (B * e * m) * ((2 : ℝ) ^ ℓ) ^
        (-3 / 100 * e * m + B * beta ((2 : ℝ) ^ ℓ) (false, s, e, u) * e) := by
  have hw := one_lt_two.trans_le (reverse_base hn hW)
  refine ⟨(fixed_vector_gain w s e u hn hm hdim hnN hmN hℓ hA₀ hf hW hξ hB).sharp
    (by omega) (vector_dim hdim) hw, ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw.le ?_) (by positivity)
  exact add_le_add_left (sub_le_self _ (by positivity)) _

/-- Equation (33) including the sum over spaces. The loss is expressed
using the actual profile β, before the substitution β ≤ ξ m. -/
theorem vector_row (w : Contacts hA h₀ b dual N ℓ) (s e u : ℕ)
    (hn : 3 ≤ n) (hm : 512 ^ 2 ≤ m) (hdim : m < n * (n + 1) / 2)
    (hnN : n ≤ N) (hmN : m ≤ N) (hℓ : ℓ ≤ N)
    (hA₀ : ∀ i j, |A₀ i j| ≤ (2 : ℝ) ^ N) (hf : ∀ l i j, |A l i j| ≤ (2 : ℝ) ^ N)
    (hW : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ) (hξ : ξ ≤ 1 / 1000) (hB : 200000 ≤ B) :
    prob (part (badGrid hA h₀ b dual N ℓ) (fun U =>
      selected (directions (w U)) ((2 : ℝ) ^ ℓ) ξ n N m (false, s, e, u))) ≤
      (n : ℝ) ^ (B * e * m) * ((2 : ℝ) ^ ℓ) ^
        (-3 / 100 * e * m + B * beta ((2 : ℝ) ^ ℓ) (false, s, e, u) * e) := by
  obtain ⟨h₁,h₂⟩ := vector_equation33 w s e u hn hm hdim hnN hmN hℓ hA₀ hf hW hξ hB
  exact h₁.trans h₂

end SmoothedSDP
