import SmoothedSDP.LabelModel
import SmoothedSDP.PivotPrediction
import SmoothedSDP.KernelSplit

/-!
# Positive input for pivot prediction

The projected matrix has Frobenius error at most the Euclidean error in the
coefficient coordinates. A shift by twice this radius therefore gives a
positive definite pivot input and preserves a diagonal entry of size at least one.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Finset

variable {n e : ℕ} {r : ℝ} {Y : Matrix (Fin n) (Fin n) ℝ}

/-- Index of an independent upper triangular entry. -/
def triangleIndex (n : ℕ) (i j : Fin n) : Fin (triangleDim n) :=
  Fintype.equivFin _ s(i,j)

theorem triangleIndex_symm (n : ℕ) (i j : Fin n) :
    triangleIndex n i j = triangleIndex n j i :=
  congrArg (Fintype.equivFin _) Sym2.eq_swap

theorem triangleIndex_surjective (k : Fin (triangleDim n)) :
    ∃ i j, triangleIndex n i j = k := by
  obtain ⟨c, rfl⟩ := (Fintype.equivFin (Sym2 (Fin n))).surjective k
  induction c using Sym2.ind with
  | _ a b => exact ⟨a, b, rfl⟩

/-- Decoding the label of each entry gives precisely the projected matrix
in ordinary symmetric coordinates, with the prescribed diagonal shift. -/
theorem labelMatrix_triangle (Q : Matrix (Fin e) (Fin (triangleDim n)) ℤ)
    (θ : Fin e → ℝ) (t : ℝ) :
    labelMatrix (triangleIndex n) Q.col θ t =
      fromCoords ((toReal Q)ᵀ *ᵥ θ) + t • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  have he : realVec (Q.col (triangleIndex n i j)) ⬝ᵥ θ =
      ((toReal Q)ᵀ *ᵥ θ) (Fintype.equivFin _ s(i,j)) := rfl
  simp only [labelMatrix, Matrix.of_apply, he, Matrix.add_apply, fromCoords,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split <;> simp

/-- Cauchy–Schwarz for the entries of a matrix and the rank-one test `x xᵀ`. -/
theorem quadratic_le_frobenius {M : Matrix (Fin n) (Fin n) ℝ} (hr : 0 ≤ r)
    (hM : (∑ i, ∑ j, M i j ^ 2) ≤ r ^ 2) (x : Fin n → ℝ) :
    |x ⬝ᵥ M *ᵥ x| ≤ r * (x ⬝ᵥ x) := by
  have hxx : 0 ≤ x ⬝ᵥ x := sum_nonneg fun _ _ => mul_self_nonneg _
  have hprod : (∑ a : Fin n × Fin n, (x a.1 * x a.2) ^ 2) = (x ⬝ᵥ x) ^ 2 := by
    rw [Fintype.sum_prod_type, sq (x ⬝ᵥ x)]
    simp only [mul_pow, dotProduct, sum_mul_sum]
    simp only [sq]
  have hdot : x ⬝ᵥ M *ᵥ x =
      ∑ a : Fin n × Fin n, M a.1 a.2 * (x a.1 * x a.2) := by
    rw [dot_mulVec_eq_sum_sum, Fintype.sum_prod_type, sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  apply abs_le_of_sq_le_sq _ (mul_nonneg hr hxx)
  rw [hdot, mul_pow]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [hprod, Fintype.sum_prod_type]
  exact mul_le_mul_of_nonneg_right hM (sq_nonneg _)

/-- A Frobenius perturbation of size at most `r` of a positive semidefinite
matrix becomes positive semidefinite after shifting by `r I`. -/
theorem shifted_approximation_psd {Z : Matrix (Fin n) (Fin n) ℝ}
    (hr : 0 ≤ r) (hY : Y.PosSemidef) (hZ : Z.IsSymm)
    (herr : (∑ i, ∑ j, (Y i j - Z i j) ^ 2) ≤ r ^ 2) :
    (Z + r • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_iff_isSymm.mpr (hZ.add (isSymm_one.smul r)), ?_⟩
  intro x
  have h := (abs_le.mp (quadratic_le_frobenius (M := Y - Z) hr herr x)).2
  have hy := hY.dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, dotProduct_sub] at h
  rw [star_trivial] at hy
  rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  linarith only [h, hy]

/-- The shifted input to the pivot algorithm is bounded below by `r I`. -/
theorem pivot_lower (Q : Matrix (Fin e) (Fin (triangleDim n)) ℤ) (θ : Fin e → ℝ)
    (hr : 0 < r) (hY : Y.PosSemidef)
    (herr : (∑ k, (matrixCoords Y k - ((toReal Q)ᵀ *ᵥ θ) k) ^ 2) ≤ r ^ 2) :
    (labelMatrix (triangleIndex n) Q.col θ (2 * r) - r • 1).PosSemidef := by
  let u := (toReal Q)ᵀ *ᵥ θ
  have he := matrixCoords_error (isHermitian_iff_isSymm.mp hY.isHermitian) (fromCoords_symm u)
  rw [matrixCoords_fromCoords] at he
  rw [labelMatrix_triangle, two_mul, add_smul, ← add_assoc, add_sub_cancel_right]
  exact shifted_approximation_psd hr.le hY (fromCoords_symm u) (he.trans herr)

/-- The normalized contact and the coefficient approximation give both
hypotheses for the pivot construction. -/
theorem pivot_input [NeZero n] (Q : Matrix (Fin e) (Fin (triangleDim n)) ℤ)
    (θ : Fin e → ℝ) (hr : 0 < r) (hY : Y.PosSemidef) (hdiag : Contact.maxDiag Y = 1)
    (herr : (∑ k, (matrixCoords Y k - ((toReal Q)ᵀ *ᵥ θ) k) ^ 2) ≤ r ^ 2) :
    let H := labelMatrix (triangleIndex n) Q.col θ (2 * r)
    H.PosDef ∧ ∃ i, 1 ≤ H i i := by
  intro H
  constructor
  · have hp : (r • (1 : Matrix (Fin n) (Fin n) ℝ) + (H - r • 1)).PosDef :=
      (PosDef.one.smul hr).add_posSemidef (pivot_lower Q θ hr hY herr)
    rwa [add_sub_cancel] at hp
  · obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun j => Y j j)
    have hdiag' : Y i i = 1 := hi.symm.trans hdiag
    have hentry := abs_le_of_sq_le_sq ((single_le_sum
      (fun k _ => sq_nonneg (matrixCoords Y k - ((toReal Q)ᵀ *ᵥ θ) k))
      (mem_univ (triangleIndex n i i))).trans herr) hr.le
    rw [matrixCoords, triangleIndex, Equiv.symm_apply_apply,
      Grid.traceCoeff_apply (isHermitian_iff_isSymm.mp hY.isHermitian), if_pos rfl,
      hdiag'] at hentry
    refine ⟨i, ?_⟩
    unfold H
    rw [labelMatrix_triangle]
    simp only [Matrix.add_apply, fromCoords, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      if_true, smul_eq_mul, mul_one]
    linarith only [(abs_le.mp hentry).2, hr]

end SmoothedSDP.Lattice
