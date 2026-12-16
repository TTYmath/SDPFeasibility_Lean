import SmoothedSDP.ActualMinor
import SmoothedSDP.ColumnTest

/-!
# Equation (41) and the second conditional probability estimate

The exponent is the reverse-stage saving in (23), with the actual
number of columns selected from the kernel basis. The probability
bound includes the choices of minor and holds for every first draw.
-/
noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Contact Scales Finset

variable {n m N s u e ℓ : ℕ} {k : BandShape n m} {β : ℝ}

/-- Equation (41) for any selection of the columns of a square minor.
The number of selected original columns is allowed to vary with the minor. -/
theorem equation41 (k : BandShape n m) (f : Positions k ↪ ColIndex n e) (hβ : 0 ≤ β) :
    (∑ i ∈ range (levels m), (k.excess i : ℝ) * psi β (depth m) (i+1)) -
      (2 * (e : ℝ) + 1) * (β + 1) ≤ secondSaving k e (selectedCols f).card β := by
  have hJ := card_le_selectedCols_add f
  rw [show Fintype.card (Positions k) = k.total from card_Core (k.bounded _)] at hJ
  exact secondSaving_ge k hβ hJ

private theorem cast_excess (K m e J a : ℕ) (ha : a ≤ J) :
    ((K - (m+1+e) - (J-a) : ℕ) : ℝ) =
      max 0 ((K : ℝ) - (m+1+(e : ℝ)) - (J-(a : ℝ))) := by
  rw [Nat.sub_sub]
  by_cases hle : m+1+e+(J-a) ≤ K
  · rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_sub ha, Nat.cast_add, Nat.cast_add,
      Nat.cast_one, ← sub_sub, max_eq_right]
    rw [sub_nonneg, le_sub_iff_add_le', ← Nat.cast_sub ha]
    exact_mod_cast hle
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero, max_eq_left]
    rw [sub_nonpos, sub_le_iff_le_add', ← Nat.cast_sub ha]
    exact_mod_cast le_of_not_ge hle

/-- Equation (41) with the exponents, end convention and real positive part
expanded. The equality to the saving in (23) is saving_eq_secondSaving. -/
theorem equation41_real (k : BandShape n m) (f : Positions k ↪ ColIndex n e)
    (hβ : 0 ≤ β) :
    let K := (selectedCols f).card
    let J := k.total
    let count := fun i => coreSize n (k.k (i+1))
    let ψ := fun i => if i ≤ levels m then
      β * (1 - point (depth m) i) ^ ((1 : ℝ)/8) + 0.04 else 0
    (∑ i ∈ range (levels m), (k.excess i : ℝ) * ψ (i+1)) -
      (2 * (e : ℝ) + 1) * (β+1) ≤
      ∑ i ∈ range (levels m), (ψ (i+1) - ψ (i+2)) *
        max 0 ((K : ℝ) - (m+1+(e : ℝ)) - (J - (count i : ℝ))) := by
  dsimp only
  refine le_trans ?_ ((equation41 k f hβ).trans ?_)
  · apply le_of_eq
    congr 1
    apply sum_congr rfl
    intro i hi
    have h : i+1 ≤ levels m := mem_range.mp hi
    rw [if_pos h, psi, root8]
    norm_num
  · unfold secondSaving Savings.backward
    apply sum_le_sum
    intro i hi
    have h : i < levels m := mem_range.mp hi
    have hN : coreSize n (k.k (i+1)) ≤ k.total := k.core_mono h
    rw [cast_excess _ _ _ _ _ hN, reversePsi, reversePsi, if_pos h,
      if_pos (show i+1 ≤ levels m from h)]
    by_cases hh : i+1 < levels m
    · rw [if_pos hh,if_pos (show i+2 ≤ levels m from hh)]
      norm_num [psi, root8]
    · rw [if_neg hh,if_neg (show ¬i+2 ≤ levels m from hh)]
      norm_num [psi, root8]

variable [NeZero n]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ i, (A i).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {ξ : ℝ} {w : Contacts hA h₀ b dual N ℓ}

/-- In a nonempty class the data themselves give the hypotheses of the
fixed-minor estimate. The constants are uniform in the label and first draw. -/
theorem column_test (w : Contacts hA h₀ b dual N ℓ) (s e u : ℕ)
    (hn : 3 ≤ n) (hm : 512 ^ 2 ≤ m) (hmn : m ≤ n ^ 2) (hnN : n ≤ N) (hℓ : ℓ ≤ N)
    (hW : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ) (hx : 0 ≤ ξ) (hx' : ξ ≤ 1 / 1000) :
    ColumnTest w ξ (reverseCost 8) s e u := by
  intro k z hj hc B _ T _ V f
  obtain ⟨U,hU⟩ := hc
  obtain ⟨d,_⟩ := matrix_parameters (w := w) (U := U) hU.1 hn (by omega) hmn hnN hℓ hW hx hx'
  exact pivot_event_bound A₀ A k z B T V f hn hm hmn hnN d.start hℓ d.rank hj hW
    d.cost_nonneg (d.low.trans (mul_le_of_le_one_left (by positivity) (by linarith)))

/-- Equation (41) applied to the actual conditional draw. The exponent
31234 includes the union over at most n^(2J) ordered minors. -/
theorem equation41_probability {z : MatrixRecord n e}
    (hc : ∃ U, inClass w ξ s u k z U)
    (hn : 3 ≤ n) (hm : 512 ^ 2 ≤ m) (hmn : m ≤ n ^ 2) (hnN : n ≤ N) (hmN : m ≤ N)
    (hℓ : ℓ ≤ N) (hA₀ : ∀ i j, |A₀ i j| ≤ (2 : ℝ) ^ N)
    (hf : ∀ l i j, |A l i j| ≤ (2 : ℝ) ^ N)
    (hW : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ) (hx : 0 ≤ ξ) (hx' : ξ ≤ 1 / 1000)
    (B : Matrix (Fin (triangleDim n)) (Fin (triangleDim n - e)) ℤ)
    (hB : KernelBasis ((2 : ℝ) ^ ℓ) z.2 B) (V : FirstDraw n m (2 ^ ℓ)) :
    Grid.prob (secondDrawEvent (badGrid hA h₀ b dual N ℓ) (inClass w ξ s u k z) B V) ≤
      k.secondRate e 31234 ((2 : ℝ) ^ ℓ) (beta ((2 : ℝ) ^ ℓ) (true, s, e, u)) := by
  rcases lt_or_ge m k.total with hj | hj
  · have h := (column_test w s e u hn hm hmn hnN hℓ hW hx hx').second
      hn (by omega) hmn hnN hmN hℓ hA₀ hf hW hx'
    exact h k z hj hc B hB V
  · obtain ⟨U,hU⟩ := hc
    obtain ⟨d,_⟩ := matrix_parameters (w := w) (U := U) hU.1 hn (by omega) hmn hnN hℓ hW hx hx'
    exact short_core _ k e 31234 (by omega) d.one_lt d.cost_nonneg hj

end SmoothedSDP.Lattice
