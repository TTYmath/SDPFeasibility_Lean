import SmoothedSDP.MaxMinor

/-!
# A well-conditioned square minor from a bounded right inverse

Expand the determinant of a right-inverse identity to control the largest
minor. Replacing a column of that minor cannot increase its absolute
determinant, so Cramer's rule bounds the coordinates of all columns.
-/

noncomputable section
namespace SmoothedSDP.Lattice

open Matrix Finset

variable {I K : Type} [Fintype I] [DecidableEq I]

/-- Every column of A has coordinates of modulus at most one in a basis
of columns with maximal absolute determinant. -/
private theorem maximal_minor_coords (A : Matrix I K ℝ) (f : I → K)
    (hn : (A.submatrix id f).det ≠ 0)
    (hmax : ∀ g : I → K, |(A.submatrix id g).det| ≤ |(A.submatrix id f).det|)
    (i : I) (k : K) : |((A.submatrix id f)⁻¹ * A) i k| ≤ 1 := by
  let D := A.submatrix id f
  let g := Function.update f i k
  have he : D.updateCol i (A.col k) = A.submatrix id g := by
    ext a j
    by_cases hj : j = i
    · subst j
      simp [g]
    · rw [updateCol_ne hj]
      simp only [D, g, Function.update_of_ne hj, submatrix_apply]
  have hc := congrFun (D.det_smul_inv_mulVec_eq_cramer (A.col k)
    (isUnit_iff_ne_zero.mpr hn)) i
  rw [Pi.smul_apply, smul_eq_mul, cramer_apply, he] at hc
  change |(D⁻¹ *ᵥ A.col k) i| ≤ 1
  apply le_of_mul_le_mul_left _ (abs_pos.mpr (show D.det ≠ 0 from hn))
  rw [← abs_mul, hc, mul_one]
  exact hmax g

/-- A common bound for right inverses of the coordinate vectors controls
both the determinant and the inverse entries of a single square minor. -/
theorem real_minor [Fintype K] (A : Matrix I K ℝ) {b : ℝ} (hb : 0 < b)
    (h : ∀ i : I, ∃ x : K → ℝ, A *ᵥ x = Pi.single i 1 ∧ ∀ k, |x k| ≤ b) :
    ∃ f : I ↪ K,
      1 ≤ |(A.submatrix id f).det| * ((Fintype.card K : ℝ) * b) ^ Fintype.card I ∧
      (A.submatrix id f).det ≠ 0 ∧
      ∀ i j, |(A.submatrix id f)⁻¹ i j| ≤ (Fintype.card K : ℝ) * b := by
  choose x hx hbound using h
  let T : Matrix K I ℝ := Matrix.of fun k i => x i k
  have hT : A * T = 1 := by
    ext i j
    change (A *ᵥ x j) i = (1 : Matrix I I ℝ) i j
    rw [hx, Pi.single_apply, Matrix.one_apply]
  have hnz : (A * T).det ≠ 0 := by rw [hT, det_one]; exact one_ne_zero
  rw [det_column_expansion] at hnz
  obtain ⟨f₀, _, hf₀⟩ := exists_ne_zero_of_sum_ne_zero hnz
  obtain ⟨f, _, hf⟩ := exists_max_image univ (fun g : I → K => |(A.submatrix id g).det|)
    ⟨f₀, mem_univ _⟩
  let D := A.submatrix id f
  have hn : D.det ≠ 0 :=
    abs_pos.mp ((abs_pos.mpr (left_ne_zero_of_mul hf₀)).trans_le (hf f₀ (mem_univ _)))
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact hn (det_zero_of_column_eq hne (fun k => by simp only [D, submatrix_apply, hij]))
  refine ⟨⟨f, hinj⟩, ?_, hn, ?_⟩
  · calc
      (1 : ℝ) = |(A * T).det| := by rw [hT, det_one, abs_one]
      _ ≤ ∑ _ : I → K, |D.det| * b ^ Fintype.card I := by
        rw [det_column_expansion]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g hg => ?_)
        rw [abs_mul, abs_prod]
        apply mul_le_mul (hf g hg) _ (by positivity) (abs_nonneg _)
        simpa only [prod_const, card_univ] using
          (prod_le_prod (s := univ) (f := fun i => |T (g i) i|) (g := fun _ => b)
            (fun _ _ => abs_nonneg _) (fun i _ => hbound i (g i)))
      _ = |D.det| * ((Fintype.card K : ℝ) * b) ^ Fintype.card I := by
        rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Nat.cast_pow, mul_pow]
        exact mul_left_comm _ _ _
  · intro i j
    have he : D⁻¹ * A * T = D⁻¹ := by rw [Matrix.mul_assoc, hT, Matrix.mul_one]
    change |D⁻¹ i j| ≤ _
    calc
      _ = |(D⁻¹ * A * T) i j| := by rw [he]
      _ ≤ ∑ _ : K, b := by
        rw [Matrix.mul_apply]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_left (hbound j k) (abs_nonneg _)).trans ?_
        exact mul_le_of_le_one_left hb.le
          (maximal_minor_coords A f hn (fun g => hf g (mem_univ g)) i k)
      _ = (Fintype.card K : ℝ) * b := by rw [sum_const, nsmul_eq_mul, card_univ]

end SmoothedSDP.Lattice
