import SmoothedSDP.Sign
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Polynomial coefficients of the dual pencil

The coefficient of degree j in the spectral variable is a signed sum
of principal minors of order n − j. Since each matrix entry is affine
in the m pencil variables, that coefficient has total degree at most n − j.
-/

noncomputable section
namespace SmoothedSDP

open Matrix MvPolynomial Finset

variable {n m : ℕ}

private theorem affine_minor_degree {I : Type} [Fintype I] [DecidableEq I]
    (G : Matrix I I (MvPolynomial (Fin m) ℝ)) (hG : ∀ i j, (G i j).totalDegree ≤ 1) :
    G.det.totalDegree ≤ Fintype.card I := by
  have hz (z : ℤ) : (z : MvPolynomial (Fin m) ℝ).totalDegree = 0 := by
    rw [← map_intCast (C : ℝ →+* MvPolynomial (Fin m) ℝ), totalDegree_C]
  rw [det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  refine (totalDegree_mul _ _).trans ?_
  rw [hz, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _ : I, (1 : ℕ) := sum_le_sum fun _ _ => hG _ _
    _ = _ := by simp

/-- The coefficient of the j-th power of the spectral variable is a
polynomial in the pencil variables of total degree at most n − j. -/
theorem affine_charpoly_degree (G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) ℝ))
    (hG : ∀ i j, (G i j).totalDegree ≤ 1) (j : ℕ) (hj : j ≤ n) :
    (G.charpoly.coeff j).totalDegree ≤ n - j := by
  have hc := G.charpoly_coeff_eq_sum_minors (n - j)
    (by rw [Fintype.card_fin]; exact Nat.sub_le _ _)
  rw [Fintype.card_fin, Nat.sub_sub_self hj] at hc
  rw [hc]
  refine (totalDegree_mul _ _).trans ?_
  have hz : ((-1 : MvPolynomial (Fin m) ℝ) ^ (n - j)).totalDegree = 0 := by
    exact Nat.eq_zero_of_le_zero ((totalDegree_pow _ _).trans (by simp))
  rw [hz, zero_add]
  apply totalDegree_finsetSum_le
  intro S hS
  refine (affine_minor_degree _ (fun _ _ => hG _ _)).trans_eq ?_
  rw [Fintype.card_coe, (mem_powersetCard.mp hS).2]

/-- The n nonleading coefficients of det(zI + A₀ + ∑ xᵢAᵢ) are evaluations
of n polynomials of total degree at most n in the m variables xᵢ. -/
theorem pencil_coefficients (A₀ : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    ∃ p : Fin n → MvPolynomial (Fin m) ℝ, (∀ j, (p j).totalDegree ≤ n) ∧
      ∀ (x : Fin m → ℝ) (j : Fin n),
        eval x (p j) = (-(A₀ + Sign.pencil A x)).charpoly.coeff j.val := by
  let G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) ℝ) :=
    Matrix.of fun i j => -(C (A₀ i j) + ∑ k, X k * C (A k i j))
  have hG (i j) : (G i j).totalDegree ≤ 1 := by
    rw [show G i j = _ from Matrix.of_apply _ _ _, totalDegree_neg]
    refine (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; decide) ?_)
    apply totalDegree_finsetSum_le
    intro k _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_C, Nat.add_zero])
  refine ⟨fun j => G.charpoly.coeff j.val, fun j =>
    (affine_charpoly_degree G hG j.val j.isLt.le).trans (Nat.sub_le _ _), ?_⟩
  intro x j
  have he : G.map (eval x) = -(A₀ + Sign.pencil A x) := by
    ext i l
    simp only [G, Matrix.map_apply, Matrix.of_apply, map_neg, map_add, map_sum,
      map_mul, eval_X, eval_C, Sign.pencil, Matrix.neg_apply, Matrix.add_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← he, Matrix.charpoly_map, Polynomial.coeff_map]

end SmoothedSDP
