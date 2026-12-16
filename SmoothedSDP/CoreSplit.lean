import SmoothedSDP.CoreOperator
import SmoothedSDP.GridProduct
import SmoothedSDP.Main

/-!
# Core equations before selecting a minor

Each column of the second draw enters through its inner product with x.
The full contribution to the pivot measurements is the product of the core
operator and the integer kernel matrix applied to these inner products.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Finset Sign

variable {n m d ℓ : ℕ}
variable {U : Perturbation n m ℓ} {V : FirstDraw n m (2 ^ ℓ)}
variable {B : Matrix (Fin (triangleDim n)) (Fin d) ℤ}

theorem coreMap_add (r : ℕ) (L S T : Matrix (Fin n) (Fin n) ℝ) :
    coreMap r L (S + T) = coreMap r L S + coreMap r L T := by
  funext p
  rw [coreMap, Matrix.mul_add, Matrix.add_mul]
  rfl

/-- The coordinates of a linear combination of kernel matrices are the
ordinary upper-triangle entries of the corresponding vector product. -/
theorem ordinary_mul_kernel (B : Matrix (Fin (triangleDim n)) (Fin d) ℤ) (y : Fin d → ℝ) :
    ordinary (toReal B *ᵥ y) = ∑ j, y j • kernelMatrix B j := by
  ext i k
  rw [ordinary_apply, Matrix.sum_apply, Matrix.mulVec, dotProduct]
  exact sum_congr rfl fun j _ => mul_comm _ _

/-- A fixed vector of column coefficients may be absorbed into the center. -/
theorem coreMap_add_kernel (r : ℕ) (L S : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin (triangleDim n)) (Fin d) ℤ) (y : Fin d → ℝ) :
    coreMap r L (S + ∑ j, y j • kernelMatrix B j) =
      coreMap r L S + (coreOp r L * toReal B) *ᵥ y := by
  rw [coreMap_add, ← ordinary_mul_kernel, ← coreOp_mulVec, Matrix.mulVec_mulVec]

/-- Expand the pencil against the entire second matrix before conditioning
on any subset of columns. -/
theorem pencil_shift_kernel (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin d) ℝ) (B : Matrix (Fin (triangleDim n)) (Fin d) ℤ)
    (x : Fin m → ℝ) :
    pencil (Grid.shiftRows A P (kernelMatrix B)) x =
      pencil A x + ∑ j, (∑ i, P i j * x i) • kernelMatrix B j := by
  simp only [pencil, Grid.shiftRows, smul_add, Finset.smul_sum, smul_smul, sum_add_distrib]
  rw [sum_comm (f := fun i j => (x i * P i j) • kernelMatrix B j)]
  simp only [← Finset.sum_smul, mul_comm]

/-- Core split for a real matrix of second-draw coefficients. -/
theorem core_split (r : ℕ) (L A₀ : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : Fin m → ℝ) (t : ℝ)
    {P : Matrix (Fin m) (Fin d) ℝ}
    (hh : ∀ i, Grid.noise (U i) = Grid.shiftRows (firstRows V) P (kernelMatrix B) i) :
    coreMap r L (t • A₀ + pencil (perturbed A U) x) =
      coreMap r L (t • A₀ + pencil (fun i => A i + firstRows V i) x) +
        (coreOp r L * toReal B) *ᵥ (fun j => ∑ i, P i j * x i) := by
  have h : perturbed A U =
      Grid.shiftRows (fun i => A i + firstRows V i) P (kernelMatrix B) := by
    funext i
    rw [perturbed, hh, Grid.shiftRows, Grid.shiftRows, add_assoc]
  rw [h, pencil_shift_kernel, ← add_assoc, coreMap_add_kernel]

/-- The full core identity for a sample realizing the two draws, using the
same row equality as in `secondDrawEvent`. -/
theorem core_split_draw (r : ℕ) (L A₀ : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : Fin m → ℝ) (t : ℝ)
    {P : Fin m → Fin d → Fin (secondWidth (2 ^ ℓ))}
    (hh : ∀ i, Grid.noise (U i) = Grid.shiftRows (firstRows V)
      (Matrix.of fun i j => ((P i j).val : ℝ)) (kernelMatrix B) i) :
    coreMap r L (t • A₀ + pencil (perturbed A U) x) =
      coreMap r L (t • A₀ + pencil (fun i => A i + firstRows V i) x) +
        (coreOp r L * toReal B) *ᵥ (fun j => ∑ i, ((P i j).val : ℝ) * x i) :=
  core_split r L A₀ A x t hh

/-- Adding a deterministic offset to the core measurements changes only the
center. This also permits direct subtraction of the allowed band errors. -/
theorem core_split_draw_add (r : ℕ) (L A₀ : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : Fin m → ℝ) (t : ℝ)
    {P : Fin m → Fin d → Fin (secondWidth (2 ^ ℓ))}
    (hh : ∀ i, Grid.noise (U i) = Grid.shiftRows (firstRows V)
      (Matrix.of fun i j => ((P i j).val : ℝ)) (kernelMatrix B) i)
    (c : Core n r → ℝ) :
    coreMap r L (t • A₀ + pencil (perturbed A U) x) + c =
      (coreMap r L (t • A₀ + pencil (fun i => A i + firstRows V i) x) + c) +
        (coreOp r L * toReal B) *ᵥ (fun j => ∑ i, ((P i j).val : ℝ) * x i) := by
  rw [core_split_draw r L A₀ A x t hh, add_right_comm]

/-- One realizing observation works simultaneously for every core and every
choice of parameters, even when they depend on that observation. -/
theorem secondDrawEvent.core_split {S : Finset (Perturbation n m ℓ)} {f : ↥S → Prop}
    {P : Fin m → Fin d → Fin (secondWidth (2 ^ ℓ))}
    (h : secondDrawEvent S f B V P) :
    ∃ U : ↥S, f U ∧ ∀ (r : ℕ) (L A₀ : Matrix (Fin n) (Fin n) ℝ)
      (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : Fin m → ℝ) (t : ℝ),
      coreMap r L (t • A₀ + pencil (perturbed A U.val) x) =
        coreMap r L (t • A₀ + pencil (fun i => A i + firstRows V i) x) +
          (coreOp r L * toReal B) *ᵥ (fun j => ∑ i, ((P i j).val : ℝ) * x i) := by
  obtain ⟨U,hU,hh⟩ := h
  exact ⟨U,hU,fun r L A₀ A x t => core_split_draw r L A₀ A x t hh⟩

end SmoothedSDP.Lattice
