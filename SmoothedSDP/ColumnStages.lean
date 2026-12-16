import SmoothedSDP.ColumnModel
import SmoothedSDP.BoxDescription
import SmoothedSDP.ReverseRates

/-!
# Polynomial descriptions for the reverse column tests

There is one denominator guard and one guard per inverse-matrix entry.
At each reverse step only the errors in later bands are free. The common
coefficients and the box sides give a description with exponent eight.
-/

noncomputable section
namespace SmoothedSDP.Lattice.ColumnModel
open Multi

variable {n m e K : ℕ} {k : BandShape n m} {β : ℝ}

/-- Number the stages in the order in which Lemma 10 uses them. -/
def tests (M : ColumnModel k e) (N s ℓ : ℕ) (h : ℝ) {K : ℕ}
    (a : Fin K → Positions k) (i : ℕ) (p : M.Params N s h (levels m - i))
    (j : Fin K) (z : ColSample m ℓ) :=
  M.row N s h (a j) p z

private theorem count_guards (k : BandShape n m) (hn : 3 ≤ n) (he : e ≤ n ^ 2) :
    Fintype.card (Option (Positions k × Positions k)) + 2 * e ≤ n ^ 8 := by
  rw [Fintype.card_option, Fintype.card_prod]
  have h₁ : 1 ≤ n := by omega
  have h₂ : e ≤ n ^ 4 := he.trans (Nat.pow_le_pow_right h₁ (by decide))
  have h₃ : 4 ≤ n ^ 4 :=
    (by decide : 4 ≤ 3 ^ 4).trans (Nat.pow_le_pow_left hn 4)
  have hp : Fintype.card (Positions k) * Fintype.card (Positions k) ≤ n ^ 4 := by
    rw [show 4 = 2 + 2 by decide, pow_add]
    exact Nat.mul_le_mul (positions_le k) (positions_le k)
  calc
    _ ≤ 4 * n ^ 4 := by omega
    _ ≤ n ^ 4 * n ^ 4 := Nat.mul_le_mul_right _ h₃
    _ = n ^ 8 := (pow_add n 4 4).symm

/-- The fixed data and guard inequalities meet the hypotheses of Lemma 10
whenever the number of parameters is below the number of columns. -/
theorem describe (M : ColumnModel k e) (N s ℓ : ℕ) (h : ℝ) {K : ℕ}
    (a : Fin K → Positions k) (hn : 3 ≤ n) (he : e ≤ n ^ 2)
    (i : ℕ) (hi : 1 ≤ i) (_hiL : i ≤ levels m) (hd : reverseDim k e i < K) :
    Description (uniformRows K (ColSample m ℓ)) (M.tests N s ℓ h a i)
      (reverseDim k e i) n (levels m) 8 e := by
  have hdeg : 2 * n ^ 5 ≤ n ^ 8 := by
    rw [show 8 = 3 + 5 by decide, pow_add]
    exact Nat.mul_le_mul_right _ ((by decide : 2 ≤ 3 ^ 3).trans (Nat.pow_le_pow_left hn _))
  refine box_description _ (M.guards N h) h (ordBound k N s (levels m - i))
    (M.tests N s ℓ h a i) M.den (fun j z => M.numerator (levels m - i) (a j) z)
    (ordinary_card k e hi) hd (levels_pos m) (by decide) (count_guards k hn he)
    (M.guards_degree N h hn) (M.den_deg.trans hdeg) ?_ (M.den_ne N s h) ?_
  · exact fun j z l => (M.num_degree _ (a j) z l).trans hdeg
  · exact fun p j z => M.row_eq N s h (a j) p z

/-- Bound the uniform-column event once the deterministic change of the
free errors from one stage to the preceding stage has been supplied. -/
theorem stages_bound (M : ColumnModel k e) (N s ℓ : ℕ) (h : ℝ) {K : ℕ}
    (a : Fin K → Positions k) (hn : 3 ≤ n) (hm : 512 ^ 2 ≤ m) (hmn : m ≤ n ^ 2)
    (hs : n ^ 100 ≤ s) (he : e ≤ n ^ 2) (hK₁ : 1 ≤ K) (hK : K ≤ k.total)
    (hJ : k.total ≤ K + e) (hW : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ)
    (hβ : 0 ≤ β) (hle : β ≤ m)
    (hmove : ∀ i, 1 ≤ i → i + 1 ≤ levels m →
      ∀ q : M.Params N s h (levels m - (i + 1)), ∃ q' : M.Params N s h (levels m - i),
      ∀ j z, |M.tests N s ℓ h a i q' j z - M.tests N s ℓ h a (i + 1) q j z| ≤
        (((2 : ℝ) ^ ℓ) ^ (100 * n ^ 4))⁻¹ * testRadius N s m (levels m - i)) :
    Grid.prob (finalEvent (uniformRows K (ColSample m ℓ)) (M.tests N s ℓ h a)
      (fun i => testRadius N s m (levels m - i))
      (fun i => ((2 : ℝ) ^ ℓ) ^ (-reversePsi m β (levels m - i))) (levels m)) ≤
        k.secondRate e (reverseCost 8) ((2 : ℝ) ^ ℓ) β := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hw : n ^ 17 ≤ 2 ^ ℓ := by
    exact_mod_cast (pow_le_pow_right₀ hn₁ (by decide : 17 ≤ 1000)).trans hW
  letI : NeZero (secondWidth (2 ^ ℓ)) := ⟨(secondWidth_pos (by omega : 2 ≤ n) hw).ne'⟩
  exact reverse_uniform k (M.tests N s ℓ h a) hn hm hmn hs (by decide : 1 ≤ 8)
    hK₁ hK hJ hW hβ hle (M.describe N s ℓ h a hn he) hmove

end SmoothedSDP.Lattice.ColumnModel
