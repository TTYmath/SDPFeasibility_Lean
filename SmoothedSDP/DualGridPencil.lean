import SmoothedSDP.DualGridTensor

/-!
# The determinant of a rational affine pencil

Use coordinate zero for the spectral variable. Separating that variable
identifies the multivariate determinant with a characteristic polynomial
over the rational polynomial ring in the remaining variables.
-/

noncomputable section
namespace SmoothedSDP.DualGrid
open MvPolynomial Finset Matrix

variable {n m : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℚ)
  (A : Fin m → Matrix (Fin n) (Fin n) ℚ)

def pencilMatrix : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (m + 1)) ℚ) :=
  Matrix.of fun i j => (if i = j then X 0 else 0) +
    (C (A₀ i j) + ∑ l, X l.succ * C (A l i j))

def pencilDet := (pencilMatrix A₀ A).det

theorem eval_pencilDet (x : Fin (m + 1) → ℚ) :
    eval x (pencilDet A₀ A) =
      (Matrix.scalar _ (x 0) + (A₀ + ∑ i : Fin m, x i.succ • A i)).det := by
  rw [pencilDet, RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext i j
  simp only [pencilMatrix, Matrix.map_apply, Matrix.of_apply, map_add, apply_ite (eval x),
    eval_X, map_zero, eval_C, map_sum, map_mul, Matrix.scalar_apply, Matrix.diagonal_apply,
    Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem pencilDet_degree : (pencilDet A₀ A).totalDegree ≤ n := by
  have hG (i j : Fin n) : (pencilMatrix A₀ A i j).totalDegree ≤ 1 := by
    rw [pencilMatrix, Matrix.of_apply]
    refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_add _ _).trans
      (max_le (by rw [totalDegree_C]; decide) ?_)))
    · split <;> simp
    · refine totalDegree_finsetSum_le fun l _ => (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_C, Nat.add_zero]
  have hz (z : ℤ) : (z : MvPolynomial (Fin (m + 1)) ℚ).totalDegree = 0 := by
    rw [← map_intCast (C : ℚ →+* MvPolynomial (Fin (m + 1)) ℚ), totalDegree_C]
  rw [pencilDet, det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  rw [hz, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℕ) := sum_le_sum fun _ _ => hG _ _
    _ = n := by simp

def negativePencil : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) ℚ) :=
  Matrix.of fun i j => -(C (A₀ i j) + ∑ l, X l * C (A l i j))

theorem pencilDet_charpoly :
    finSuccEquiv ℚ m (pencilDet A₀ A) = (negativePencil A₀ A).charpoly := by
  let f : MvPolynomial (Fin (m + 1)) ℚ →+* Polynomial (MvPolynomial (Fin m) ℚ) :=
    (finSuccEquiv ℚ m).toRingEquiv.toRingHom
  have hC (r : ℚ) : f (C r) = Polynomial.C (C r) := by
    change finSuccEquiv ℚ m (C r) = _
    rw [finSuccEquiv_apply, eval₂Hom_C, RingHom.comp_apply]
  have hX : f (X 0) = Polynomial.X := finSuccEquiv_X_zero
  have hY (l : Fin m) : f (X l.succ) = Polynomial.C (X l) := finSuccEquiv_X_succ
  change f (pencilMatrix A₀ A).det = (negativePencil A₀ A).charmatrix.det
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext i j : 2
  simp only [pencilMatrix, Matrix.map_apply, Matrix.of_apply, map_add, apply_ite f,
    hX, map_zero, hC, map_sum, map_mul, hY, Matrix.charmatrix_apply, Matrix.diagonal_apply,
    negativePencil, map_neg, sub_neg_eq_add]

/-- Rational coefficients interpreted in the real polynomial ring. -/
def overReal := (negativePencil A₀ A).map (MvPolynomial.map (Rat.castHom ℝ))

theorem overReal_degree (i j : Fin n) :
    (overReal A₀ A i j).totalDegree ≤ 1 := by
  simp only [overReal, negativePencil, Matrix.map_apply, Matrix.of_apply, map_neg, map_add,
    map_C, map_sum, map_mul, map_X, totalDegree_neg]
  refine (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; decide) ?_)
  refine totalDegree_finsetSum_le fun l _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X, totalDegree_C, Nat.add_zero]

theorem overReal_eval (x : Fin m → ℝ) :
    (overReal A₀ A).map (eval x) =
      -(A₀.map (Rat.cast : ℚ → ℝ) + Sign.pencil (fun i => (A i).map (Rat.cast : ℚ → ℝ)) x) := by
  ext i j
  simp only [overReal, negativePencil, Matrix.map_apply, Matrix.of_apply, map_neg, map_add,
    map_C, map_sum, map_mul, map_X, eval_X, eval_C, Sign.pencil, Matrix.neg_apply,
    Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Rat.coe_castHom]

end SmoothedSDP.DualGrid
