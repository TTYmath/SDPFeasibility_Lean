import SmoothedSDP.ExactBudget
import SmoothedSDP.ExactBarrier

/-!
# Weighted coefficient bound for the cleared barrier

The two pencils have different scalar and matrix blocks. Bounding those
blocks individually gives the same determinant estimate for both sides.
-/

namespace SmoothedSDP.Exact
open Mass MvPolynomial Matrix Finset

variable {m n M d k : ℕ}

private theorem num_mass {z : ℚ} (h : (dualInteger d z).natAbs ≤ k) :
    w (num d z) ≤ k :=
  (uni_C _).trans ((uni_C _).trans h)

private theorem par_mass : w par ≤ 2 := (uni_C _).trans uni_X

private theorem level_mass (hd : d ≤ k) : w (level d) ≤ 2 * k := by
  rw [mul_comm 2 k]
  exact (Mass.mul _ _).trans (Nat.mul_le_mul ((wNat d).trans hd) uni_X)

private theorem border_mass {z : Duo} {H : Matrix (Fin n) (Fin n) Duo}
    (hz : w z ≤ k) (hH : ∀ i j, w (H i j) ≤ k) (i j : Fin (n + 1)) :
    w (border z H i j) ≤ k := by
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [border, hz, hH]

private theorem constant_mass (A : Matrix (Fin n) (Fin n) ℚ) (dual : Bool)
    (hA : ∀ i j, (dualInteger d (A i j)).natAbs ≤ k) (i j : Fin (n + 1)) :
    w (constantBlock A dual d i j) ≤ 2 * k := by
  unfold constantBlock base
  apply border_mass (by simp)
  intro u v
  split
  · rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    exact (Mass.mul _ _).trans (Nat.mul_le_mul par_mass (num_mass (hA u v)))
  · simp

private theorem linear_mass (b : Fin m → ℚ) (Y : RatTuple n m) (dual : Bool)
    (hb : ∀ i, (dualInteger d (b i)).natAbs ≤ k)
    (hY : ∀ l i j, (dualInteger d (Y l i j)).natAbs ≤ k)
    (l : Fin m) (i j : Fin (n + 1)) :
    w (linearBlock b Y dual d l i j) ≤ 3 * k := by
  unfold linearBlock rows
  have hb' := num_mass (hb l)
  split
  · apply border_mass (by simp)
    intro u v
    exact (num_mass (hY l u v)).trans (by omega)
  · refine border_mass ?_ ?_ i j
    · rw [Mass.neg]
      exact hb'.trans (by omega)
    intro u v
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have h : w (par * num d (b l)) ≤ 2 * k :=
      (Mass.mul _ _).trans (Nat.mul_le_mul par_mass hb')
    refine (wSub _ _).trans (le_trans (Nat.add_le_add (num_mass (hY l u v)) ?_)
      (by omega : k + 2 * k ≤ 3 * k))
    split
    · rw [mul_one]; exact h
    · simp

private theorem matrix_mass (A : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
    (Y : RatTuple n m) (dual : Bool) (hM : 2 ≤ M) (hd : d ≤ 2 ^ (3 * M))
    (hA : ∀ i j, (dualInteger d (A i j)).natAbs ≤ 2 ^ (3 * M))
    (hb : ∀ i, (dualInteger d (b i)).natAbs ≤ 2 ^ (3 * M))
    (hY : ∀ l i j, (dualInteger d (Y l i j)).natAbs ≤ 2 ^ (3 * M))
    (i j : Fin (n + 1)) :
    w (barrierMatrix A b Y dual d i j) ≤ (m + 2) * 2 ^ (M ^ 4) := by
  have h := entry_budget hM
  let B := 2 ^ (M ^ 4)
  have hc : w (C (constantBlock A dual d i j) : MvPolynomial (Fin m) Duo) ≤ B :=
    (multi_C _).trans ((constant_mass A dual hA i j).trans (by unfold B; omega))
  have hs (l : Fin m) : w (X l * C (linearBlock b Y dual d l i j)) ≤ B := by
    refine (Mass.mul _ _).trans (le_trans (Nat.mul_le_mul (multi_X l)
      ((multi_C _).trans (linear_mass b Y dual hb hY l i j))) ?_)
    unfold B
    omega
  have hu : w (C (if i = j then level d else 0) : MvPolynomial (Fin m) Duo) ≤ B := by
    refine (multi_C _).trans ?_
    split
    · exact (level_mass hd).trans (by unfold B; omega)
    · simp
  rw [barrierMatrix, Matrix.of_apply]
  refine (wSub _ _).trans ((Nat.add_le_add ((Mass.add _ _).trans
    (Nat.add_le_add hc ((wSum _ _).trans (sum_le_sum fun l _ => hs l)))) hu).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  change B + m * B + B ≤ (m + 2) * B
  rw [Nat.add_mul]
  omega

theorem barrier_mass (A : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
    (Y : RatTuple n m) (dual : Bool) (d : ℕ) {M : ℕ} (hn : 2 ≤ n) (hnM : n ≤ M)
    (hmM : m ≤ M) (hd : d ≤ 2 ^ (3 * M))
    (hA : ∀ i j, (dualInteger d (A i j)).natAbs ≤ 2 ^ (3 * M))
    (hb : ∀ i, (dualInteger d (b i)).natAbs ≤ 2 ^ (3 * M))
    (hY : ∀ l i j, (dualInteger d (Y l i j)).natAbs ≤ 2 ^ (3 * M)) :
    w (barrier A b Y dual d) ≤ 2 ^ (M ^ 20) := by
  have hdet := wDet _ _ (matrix_mass A b Y dual (hn.trans hnM) hd hA hb hY)
  rw [Fintype.card_fin] at hdet
  have hbox (l : Fin m) : w (1 - X l ^ 2 : MvPolynomial (Fin m) Duo) ≤ 2 := by
    rw [sq]
    exact (wSub _ _).trans (Nat.add_le_add Mass.one ((Mass.mul _ _).trans
      (Nat.mul_le_mul (multi_X l) (multi_X l))))
  have hz := wProd univ _ 2 hbox
  rw [card_univ, Fintype.card_fin] at hz
  exact (Mass.mul _ _).trans ((Nat.mul_le_mul hdet hz).trans (barrier_budget hn hnM hmM))

end SmoothedSDP.Exact
