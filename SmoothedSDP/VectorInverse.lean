import SmoothedSDP.KernelSplit

/-!
# A contractive left inverse for the vector split

The Gram inverse gives the coefficients of the orthogonal projection
onto the kernel basis. Expansiveness bounds the Euclidean norm of those
coefficients by the norm of the original vector.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Finset

variable {m e : ℕ} {W : ℝ} {Q : Matrix (Fin e) (Fin m) ℤ}
  {B : Matrix (Fin m) (Fin (m - e)) ℤ}

/-- The matrix used to recover the independent second rows. -/
def vectorInverse (B : Matrix (Fin m) (Fin (m - e)) ℤ) :=
  ((toReal B)ᵀ * toReal B)⁻¹ * (toReal B)ᵀ

private theorem gram_unit (hB : KernelBasis W Q B) :
    IsUnit ((toReal B)ᵀ * toReal B).det := by
  apply (isUnit_iff_isUnit_det _).mp
  apply mulVec_injective_iff_isUnit.mp
  change Function.Injective ((toReal B)ᵀ * toReal B).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  rw [ker_mulVecLin_transpose_mul_self]
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  rw [mulVecLin_apply] at hx
  have hs := hB.expansive x
  simp only [hx, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sum_const_zero] at hs
  funext i
  apply sq_eq_zero_iff.mp
  exact le_antisymm ((single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i)).trans hs)
    (sq_nonneg _)

theorem KernelBasis.vectorInverse_mul (hB : KernelBasis W Q B) :
    vectorInverse B * toReal B = 1 := by
  rw [vectorInverse, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (gram_unit hB)]

theorem KernelBasis.vectorInverse_bound (hB : KernelBasis W Q B) (x : Fin m → ℝ) :
    (∑ k, (vectorInverse B *ᵥ x) k ^ 2) ≤ ∑ i, x i ^ 2 := by
  let y := vectorInverse B *ᵥ x
  let u := toReal B *ᵥ y
  have hproj : (toReal B)ᵀ *ᵥ u = (toReal B)ᵀ *ᵥ x := by
    unfold u y vectorInverse
    rw [mulVec_mulVec _ (toReal B)ᵀ (toReal B), mulVec_mulVec, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (gram_unit hB), Matrix.one_mul]
  have hu : u ⬝ᵥ u = x ⬝ᵥ u := by
    change u ⬝ᵥ toReal B *ᵥ y = x ⬝ᵥ toReal B *ᵥ y
    rw [dotProduct_mulVec u, dotProduct_mulVec x, ← mulVec_transpose (toReal B) u,
      ← mulVec_transpose (toReal B) x, hproj]
  have h : 0 ≤ (x - u) ⬝ᵥ (x - u) := sum_nonneg fun _ _ => mul_self_nonneg _
  rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm u x, ← hu] at h
  refine (hB.expansive y).trans ?_
  change (∑ i, u i ^ 2) ≤ _
  simpa only [sq, dotProduct] using (show u ⬝ᵥ u ≤ x ⬝ᵥ x by linarith only [h])

theorem KernelBasis.left_inverse (hB : KernelBasis W Q B) :
    ∃ δ : Matrix (Fin (m - e)) (Fin m) ℝ, δ * toReal B = 1 ∧
      (∀ i j, |δ i j| ≤ 1) ∧ ∀ x : Fin m → ℝ, (∑ k, (δ *ᵥ x) k ^ 2) ≤ ∑ i, x i ^ 2 := by
  refine ⟨vectorInverse B, hB.vectorInverse_mul, ?_, hB.vectorInverse_bound⟩
  intro i j
  have hs := hB.vectorInverse_bound (Pi.single j 1)
  rw [mulVec_single_one] at hs
  apply abs_le_of_sq_le_sq _ zero_le_one
  exact ((single_le_sum (fun k _ => sq_nonneg ((vectorInverse B).col j k))
    (mem_univ i)).trans hs).trans (by simp [Pi.single_apply])

end SmoothedSDP.Lattice
