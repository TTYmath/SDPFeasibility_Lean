import SmoothedSDP.ExactPair
import SmoothedSDP.ExactDenominator

/-! A cleared integral polynomial for the two scaled pencils. -/
noncomputable section
namespace SmoothedSDP.Exact
open MvPolynomial Matrix
variable {n m : ℕ}

/-- An input coefficient times the common denominator. -/
def num (d : ℕ) (z : ℚ) : Duo := Polynomial.C (Polynomial.C (dualInteger d z))

def par : Duo := Polynomial.C Polynomial.X
def level (d : ℕ) : Duo := (d : Duo) * Polynomial.X

variable (A : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
  (Y : RatTuple n m) (dual : Bool) (d : ℕ)

def constantBlock := base (A.map (num d)) dual par

def linearBlock := rows (fun i => num d (b i)) (fun i => (Y i).map (num d)) dual par

def barrierMatrix : Matrix (Fin (n+1)) (Fin (n+1)) (MvPolynomial (Fin m) Duo) :=
  of fun i j => C (constantBlock A dual d i j) +
    (∑ l, X l * C (linearBlock b Y dual d l i j)) - C (if i = j then level d else 0)

def barrier : MvPolynomial (Fin m) Duo :=
  (barrierMatrix A b Y dual d).det * ∏ l : Fin m, (1 - X l ^ 2)

def cutoff (n m : ℕ) := 2 * (n + 1 + 2*m) + 1

theorem cutoff_even (n m : ℕ) : Even (cutoff n m + 1) :=
  ⟨n + 1 + 2*m + 1, by unfold cutoff; omega⟩

theorem barrier_degree : (barrier A b Y dual d).totalDegree ≤ cutoff n m := by
  have hG (i j) : (barrierMatrix A b Y dual d i j).totalDegree ≤ 1 := by
    rw [barrierMatrix, Matrix.of_apply]
    refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine totalDegree_finsetSum_le fun l _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X,totalDegree_C,Nat.add_zero]
  have hz (z : ℤ) : (z : MvPolynomial (Fin m) Duo).totalDegree = 0 := by
    rw [← map_intCast (C : Duo →+* MvPolynomial (Fin m) Duo),totalDegree_C]
  unfold barrier
  apply le_trans (totalDegree_mul _ _)
  apply le_trans (b := n+1 + 2*m) _ (by unfold cutoff; omega)
  apply Nat.add_le_add
  · rw [det_apply']
    refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
    rw [hz,zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hG (σ i) i)
  · refine (totalDegree_finsetProd _ _).trans ?_
    have he (i : Fin m) : (1 - X i ^ 2 : MvPolynomial (Fin m) Duo).totalDegree ≤ 2 := by
      refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
      exact (totalDegree_pow _ _).trans (by simp)
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)

end SmoothedSDP.Exact
