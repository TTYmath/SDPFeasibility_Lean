import SmoothedSDP.RealMinor
import SmoothedSDP.PivotLift

/-!
# Quantitative minor selection for the pivot measurements

A bounded preimage of each unit vector suffices. Use the same maximal
minor to bound the determinant from below and the inverse from above.
-/
noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Real Finset
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] {n N : ℕ}

/-- The two compact inequalities of (45). The inverse uses Frobenius norm. -/
structure GoodMinor (n N : ℕ) (D : Matrix I I ℝ) : Prop where
  lower : ((n : ℝ) ^ (8 * n ^ 3))⁻¹ ≤ |D.det|
  nonzero : D.det ≠ 0
  inverse : sqrt (∑ i, ∑ j, D⁻¹ i j ^ 2) ≤ precisionBase N

theorem GoodMinor.entry {D : Matrix I I ℝ} (h : GoodMinor n N D) (i j : I) :
    |D⁻¹ i j| ≤ precisionBase N := by
  refine le_trans ?_ h.inverse
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((single_le_sum (fun k _ => sq_nonneg (D⁻¹ i k))
    (mem_univ j)).trans (single_le_sum
      (fun k _ => sum_nonneg (fun l _ => sq_nonneg (D⁻¹ k l))) (mem_univ i)))

def minorBudget (n : ℕ) : ℝ := (n : ℝ) ^ 4 * (2 : ℝ) ^ (2 * n)

omit [DecidableEq I] in
private theorem budget_det (hn : 2 ≤ n) (hK : Fintype.card K ≤ n ^ 2)
    (hI : Fintype.card I ≤ n ^ 2) :
    ((Fintype.card K : ℝ) * minorBudget n) ^ Fintype.card I ≤ (n : ℝ) ^ (8 * n ^ 3) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : (Fintype.card K : ℝ) * minorBudget n ≤ (n : ℝ) ^ (6 + 2*n) := by
    calc
      _ ≤ (n : ℝ)^2 * ((n : ℝ)^4 * (n : ℝ)^(2*n)) := by
        have hk : (Fintype.card K : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast hK
        unfold minorBudget
        gcongr
      _ = _ := by rw [pow_add]; ring
  refine (pow_le_pow_left₀ (by unfold minorBudget; positivity) hb _).trans ?_
  rw [← pow_mul]
  apply pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ n)
  calc
    _ ≤ 8*n * n^2 := Nat.mul_le_mul (by omega) hI
    _ = _ := by ring

omit [DecidableEq I] in
private theorem budget_inv (hnN : n ≤ N) (hK : Fintype.card K ≤ n ^ 2)
    (hI : Fintype.card I ≤ n ^ 2) :
    (Fintype.card I : ℝ) * ((Fintype.card K : ℝ) * minorBudget n) ≤ precisionBase N := by
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hk : (Fintype.card K : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast hK
  have hi : (Fintype.card I : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast hI
  calc
    _ ≤ (n : ℝ)^2 * ((n : ℝ)^2 * minorBudget n) := by
      unfold minorBudget
      gcongr
    _ = (n : ℝ)^8 * (2 : ℝ)^(2*n) := by unfold minorBudget; ring
    _ ≤ ((2 : ℝ)^n)^8 * (2 : ℝ)^(2*n) := by gcongr
    _ = (2 : ℝ)^(n*8 + 2*n) := by rw [pow_add, pow_mul (2 : ℝ) n 8]
    _ ≤ _ := by
      have h : n*8 + 2*n ≤ (N+2)^3 := by
        nlinarith [Nat.zero_le (N^3)]
      exact pow_le_pow_right₀ (by norm_num) (h.trans
        (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 100)))

theorem select_minor (hn : 2 ≤ n) (hnN : n ≤ N) (hK : Fintype.card K ≤ n ^ 2)
    (hI : Fintype.card I ≤ n ^ 2) (F : Matrix I K ℝ)
    (h : ∀ i : I, ∃ y : K → ℝ, F *ᵥ y = Pi.single i 1 ∧ ∀ k, |y k| ≤ minorBudget n) :
    ∃ f : I ↪ K, GoodMinor n N (F.submatrix id f) := by
  have hn₀ : 0 < n := by omega
  have hb : 0 < minorBudget n := by unfold minorBudget; positivity
  obtain ⟨f,hl,hd,hu⟩ := real_minor F hb h
  refine ⟨f,?_,hd,?_⟩
  · rw [inv_le_iff_one_le_mul₀' (by positivity), mul_comm]
    exact hl.trans (mul_le_mul_of_nonneg_left (budget_det hn hK hI) (abs_nonneg _))
  · refine le_trans ?_ (budget_inv hnN hK hI)
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc
      _ ≤ ∑ _i : I, ∑ _j : I, ((Fintype.card K : ℝ) * minorBudget n) ^ 2 := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hu i j) 2
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

end SmoothedSDP.Lattice
