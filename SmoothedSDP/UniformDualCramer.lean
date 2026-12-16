import SmoothedSDP.UniformDualTensor

/-!
# Full-grid interpolation by rational determinants

The tensor Vandermonde matrix is invertible by interpolation at arbitrary
rational samples. Cramer's rule then reduces each coefficient of the
cleared integer table to two rational determinants and scalar arithmetic.
-/

noncomputable section
namespace SmoothedSDP.QE
open MvPolynomial Finset DualGrid Matrix

variable {n m : ℕ}

/-- Evaluation of every monomial in the box at every grid point. -/
def gridMatrix (n m : ℕ) : Matrix (Point n m) (Point n m) ℚ :=
  Matrix.of fun y p => ∏ i, ((y i).val : ℚ) ^ (p i).val

theorem exponent_injective : Function.Injective (exponent (n := n) (m := m)) := by
  intro p q hp
  ext i
  simpa [exponent] using DFunLike.congr_fun hp i

theorem gridMatrix_eval (P : MvPolynomial (Fin (m + 1)) ℚ)
    (hdeg : ∀ i, degreeOf i P ≤ n) (y : Point n m) :
    (gridMatrix n m *ᵥ (fun p => coeff (exponent p) P)) y = eval (node y) P := by
  have hs : P.support ⊆ univ.image (exponent (n := n) (m := m)) := by
    intro a ha
    have hbox : InBox n a := fun i => (le_degreeOf_of_mem_support i ha).trans (hdeg i)
    obtain ⟨p, hp⟩ := hbox.index
    exact mem_image.mpr ⟨p, mem_univ _, hp⟩
  rw [MvPolynomial.eval_eq', sum_subset hs (fun a _ ha => by
    rw [MvPolynomial.notMem_support_iff.mp ha, zero_mul]), sum_image exponent_injective.injOn,
    Matrix.mulVec, dotProduct]
  exact sum_congr rfl fun p _ => mul_comm _ _

theorem gridMatrix_tensor (T : Table n m) :
    gridMatrix n m *ᵥ (fun p => coeff (exponent p) (tensor T)) = T := by
  funext y
  rw [gridMatrix_eval _ (tensor_degree T), eval_tensor]

theorem gridMatrix_det_ne (n m : ℕ) : (gridMatrix n m).det ≠ 0 := by
  have hu : IsUnit (gridMatrix n m) := Matrix.mulVec_surjective_iff_isUnit.mp
    (fun T => ⟨_, gridMatrix_tensor T⟩)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

theorem gridMatrix_cramer (T : Table n m) (p : Point n m) :
    coeff (exponent p) (tensor T) =
      ((gridMatrix n m).updateCol p T).det / (gridMatrix n m).det := by
  apply (eq_div_iff (gridMatrix_det_ne n m)).mpr
  let V := gridMatrix n m
  have hs := congrArg V.adjugate.mulVec (gridMatrix_tensor T)
  change V.adjugate *ᵥ (V *ᵥ _) = V.adjugate *ᵥ T at hs
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.cramer_eq_adjugate_mulVec] at hs
  simpa only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, V, mul_comm] using congrFun hs p

/-- A uniform determinant formula applicable to any integer table. -/
theorem interpolate_cramer (T : Buffer n m) (p : Point n m) :
    (interpolate T p : ℚ) = (weightDen n m : ℚ) *
      (((gridMatrix n m).updateCol p (fun y => (T y : ℚ))).det / (gridMatrix n m).det) := by
  rw [interpolate_cast, gridMatrix_cramer]

end SmoothedSDP.QE
