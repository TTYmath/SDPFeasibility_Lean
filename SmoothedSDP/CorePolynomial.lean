import SmoothedSDP.PivotEvent

/-!
# Polynomial representation of the core measurements

If F represents a common denominator times the pivot factor L, the
congruence on F represents the core map with that denominator squared.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix MvPolynomial

variable {n e : ℕ}

/-- Restrict the polynomial congruence to the lower triangular core. -/
def polyCore (r : ℕ) (F : Matrix (Fin n) (Fin n) (MvPolynomial (Fin e) ℝ))
    (S : Matrix (Fin n) (Fin n) ℝ) (p : Core n r) : MvPolynomial (Fin e) ℝ :=
  (Fᵀ * S.map (C (σ := Fin e)) * F) p.val.1 p.val.2

theorem polyCore_degree (r : ℕ) (F : Matrix (Fin n) (Fin n) (MvPolynomial (Fin e) ℝ))
    (S : Matrix (Fin n) (Fin n) ℝ) (hf : ∀ i j, (F i j).totalDegree ≤ n ^ 3)
    (p : Core n r) : (polyCore r F S p).totalDegree ≤ 2 * n ^ 3 := by
  simp only [polyCore, Matrix.mul_apply, transpose_apply, Matrix.map_apply, two_mul]
  refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans
    (Nat.add_le_add ?_ (hf j _))
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, Nat.add_zero]
  exact hf i _

theorem eval_polyCore (r : ℕ) (F : Matrix (Fin n) (Fin n) (MvPolynomial (Fin e) ℝ))
    (S : Matrix (Fin n) (Fin n) ℝ) (θ : Fin e → ℝ) (L : Matrix (Fin n) (Fin n) ℝ)
    (u : ℝ) (hf : ∀ i j, eval θ (F i j) = u * L i j) (p : Core n r) :
    eval θ (polyCore r F S p) = u ^ 2 * coreMap r L S p := by
  simp only [polyCore, coreMap, Matrix.mul_apply, transpose_apply, Matrix.map_apply,
    map_sum, map_mul, eval_C, hf, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- Each product column measures the symmetric matrix decoded from its
ordinary independent entries. -/
theorem coreOp_mul_column {K : Type} (r : ℕ) (L : Matrix (Fin n) (Fin n) ℝ)
    (T : Matrix (Fin (triangleDim n)) K ℝ) (a : K) :
    (coreOp r L * T).col a = coreMap r L (ordinary (T.col a)) :=
  coreOp_mulVec r L (T.col a)

end SmoothedSDP.Lattice
