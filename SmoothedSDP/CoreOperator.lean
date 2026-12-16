import SmoothedSDP.PivotRight
import SmoothedSDP.KernelSplit

/-!
# Matrix representation of the pivot measurements

Both the columns of the kernel basis and the inputs of the pivot operator
use the ordinary independent entries of a symmetric matrix. The factors of
two in the trace coefficients are therefore absent here.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix

variable {n r d : ℕ} {L M : Matrix (Fin n) (Fin n) ℝ}

/-- Decode the unweighted upper triangle and reflect it symmetrically. -/
def ordinary (x : Fin (triangleDim n) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Grid.fromEntries fun p => x (Fintype.equivFin _ p)

theorem ordinary_apply (x : Fin (triangleDim n) → ℝ) (i j : Fin n) :
    ordinary x i j = x (Fintype.equivFin _ s(i,j)) := rfl

theorem ordinary_symm (x : Fin (triangleDim n) → ℝ) : (ordinary x).IsSymm :=
  Grid.fromEntries_symm _

/-- Every symmetric matrix can be encoded without increasing the entry bound. -/
theorem ordinary_encode {S : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (hS : S.IsSymm) (ha : ∀ i j, |S i j| ≤ a) :
    ∃ x, ordinary x = S ∧ ∀ j, |x j| ≤ a := by
  let g := Sym2.lift ⟨fun i j => S i j, fun i j => hS.apply j i⟩
  refine ⟨fun k => g ((Fintype.equivFin _).symm k), ?_, ?_⟩
  · ext i j
    rw [ordinary_apply, Equiv.symm_apply_apply]
    rfl
  · intro k
    obtain ⟨c,rfl⟩ := (Fintype.equivFin (Sym2 (Fin n))).surjective k
    simp only [Equiv.symm_apply_apply]
    induction c using Sym2.ind with
    | _ i j => exact ha i j

private def coreLinear (r : ℕ) (L : Matrix (Fin n) (Fin n) ℝ) :
    (Fin (triangleDim n) → ℝ) →ₗ[ℝ] (Core n r → ℝ) where
  toFun x := coreMap r L (ordinary x)
  map_add' x y := by
    have he : ordinary (x + y) = ordinary x + ordinary y := rfl
    funext p
    rw [he, coreMap, Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' c x := by
    have he : ordinary (c • x) = c • ordinary x := rfl
    funext p
    rw [he, coreMap, Matrix.mul_smul, Matrix.smul_mul]
    rfl

/-- Matrix of the pivot measurements in the ordinary upper-triangle coordinates. -/
def coreOp (r : ℕ) (L : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Core n r) (Fin (triangleDim n)) ℝ :=
  LinearMap.toMatrix' (coreLinear r L)

theorem coreOp_mulVec (r : ℕ) (L : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (triangleDim n) → ℝ) :
    coreOp r L *ᵥ x = coreMap r L (ordinary x) :=
  LinearMap.toMatrix'_mulVec (coreLinear r L) x

/-- Column k of the product is the measurement of the kth kernel matrix. -/
theorem coreOp_mul_kernel (r : ℕ) (L : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin (triangleDim n)) (Fin d) ℤ) (k : Fin d) :
    (coreOp r L * toReal B).col k = coreMap r L (kernelMatrix B k) :=
  coreOp_mulVec r L ((toReal B).col k)

/-- Bounded preimages of each coordinate vector in the pivot core. -/
theorem coreOp_surj (hML : M * L = 1) (hM : ∀ i j, |M i j| ≤ (2 : ℝ) ^ n)
    (i : Core n r) :
    ∃ x, coreOp r L *ᵥ x = Pi.single i 1 ∧
      ∀ j, |x j| ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * n) := by
  have hunit (p : Core n r) : |(Pi.single i 1 : Core n r → ℝ) p| ≤ 1 := by
    rw [Pi.single_apply]
    split <;> norm_num
  obtain ⟨S,hS,he,hbound⟩ := core_right_inverse hML hM _ zero_le_one hunit
  simp only [mul_one] at hbound
  obtain ⟨x,hx,hb⟩ := ordinary_encode hS hbound
  exact ⟨x, by rw [coreOp_mulVec, hx, he], hb⟩

end SmoothedSDP.Lattice
