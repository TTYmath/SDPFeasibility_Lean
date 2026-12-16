import SmoothedSDP.HighSpaceMin

/-!
# The height cost of adjoining one normal

The Gram determinant of the stacked rows is the old determinant times
the squared length of the orthogonal projection of the new row. Passing
to the full integer lattice can only decrease this determinant.
-/

noncomputable section
namespace SmoothedSDP.Translation
open Matrix Module Real Submodule Lattice

variable {p e : ℕ} {V : Submodule ℝ (Fin p → ℝ)}

/-- Integer rows lying in V and numbering exactly its dimension give an
upper bound on its height whenever the Gram determinant is nonzero. -/
private theorem height_le_gram {I : Type} [DecidableEq I] [Fintype I]
    (hv : RationalSpan V) (hcard : finrank ℝ V = Fintype.card I)
    (M : Matrix I (Fin p) ℤ) (hm : ∀ i, realVec (M i) ∈ V)
    (hd : 0 < ((M * Mᵀ).det : ℝ)) :
    spaceHeight V ^ 2 ≤ ((M * Mᵀ).det : ℝ) := by
  obtain ⟨j,B,hB,hj,hV,hint⟩ := rational_space V hv
  have heq : V = realRowSpace B := Submodule.ext hV
  let f := (finCongr (hj.trans hcard)).trans (Fintype.equivFin I).symm
  let S := M.submatrix f id
  have hdet : (S * Sᵀ).det = (M * Mᵀ).det := by
    rw [← det_submatrix_equiv_self f (M * Mᵀ), submatrix_mul _ _ f id f Function.bijective_id]
    rfl
  choose a ha using fun i : Fin j => (hint (S i)).mp (hm (f i))
  let A := Matrix.of a
  have has : A * B = S := by
    ext i k
    have h := ha i
    rw [mulVec_transpose] at h
    exact congrFun h k
  have hfac : (M * Mᵀ).det = A.det ^ 2 * (B * Bᵀ).det := by
    rw [← hdet, ← has, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, det_mul,
      det_mul, det_transpose]
    ring
  have hd' : 0 < (M * Mᵀ).det := by exact_mod_cast hd
  have ha' : A.det ≠ 0 := by
    intro he
    rw [hfac, he, zero_pow (by decide : 2 ≠ 0), zero_mul] at hd'
    exact lt_irrefl _ hd'
  have h₁ : (1 : ℤ) ≤ A.det ^ 2 := by
    have := sq_pos_of_ne_zero ha'
    omega
  rw [heq, spaceHeight_realRowSpace hB, height_sq hB, ← gram_cast, hfac]
  exact Int.cast_le.mpr (le_mul_of_one_le_left
    (zero_le_one.trans (gram_det_ge_one B hB)) h₁)

private theorem stack_gram {Q : Matrix (Fin e) (Fin p) ℤ}
    (hQ : Function.Surjective Q.mulVec) (z : Fin p → ℤ) :
    let M := Q.fromRows (Matrix.of fun _ : Fin 1 => z)
    ((M * Mᵀ).det : ℝ) = height Q ^ 2 *
      ‖(freeSpace (realRowSpace Q)).starProjection (WithLp.toLp 2 (realVec z))‖ ^ 2 := by
  intro M
  let A := toReal Q
  let B := toReal (Matrix.of fun _ : Fin 1 => z)
  let P := (1 : Matrix (Fin p) (Fin p) ℝ) - Aᵀ * (A * Aᵀ)⁻¹ * A
  have hi : IsUnit (A * Aᵀ).det := by
    apply isUnit_iff_ne_zero.mpr
    rw [show A = toReal Q from rfl, ← height_sq hQ]
    exact pow_ne_zero _ (zero_lt_one.trans_le (one_le_height hQ)).ne'
  letI := Matrix.invertibleOfIsUnitDet _ hi
  have hker : A * P = 0 := by
    unfold P
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hi, Matrix.one_mul, sub_self]
  have hsym : Pᵀ = P := by
    simp only [P, transpose_sub, transpose_one, transpose_mul, transpose_nonsing_inv,
      transpose_transpose, Matrix.mul_assoc]
  have hidem : P * P = P := by
    change (1 - Aᵀ * (A * Aᵀ)⁻¹ * A) * P = P
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hker, Matrix.mul_zero, sub_zero]
  have hgram : B * P * (B * P)ᵀ =
      B * Bᵀ - B * Aᵀ * (A * Aᵀ)⁻¹ * (A * Bᵀ) := by
    rw [transpose_mul, hsym, ← Matrix.mul_assoc, Matrix.mul_assoc B P P, hidem]
    simp only [P, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc]
  have hproj : (freeSpace (realRowSpace Q)).starProjection (WithLp.toLp 2 (realVec z)) =
      WithLp.toLp 2 (P *ᵥ realVec z) := by
    apply eq_starProjection_of_mem_orthogonal
    · rw [← freeSpace_kernel, mulVec_mulVec, hker, zero_mulVec]
    · rw [freeSpace,orthogonal_orthogonal]
      refine ⟨realVec z - P *ᵥ realVec z,?_,rfl⟩
      unfold P
      rw [Matrix.sub_mulVec,one_mulVec,sub_sub_cancel,Matrix.mul_assoc,
        ← mulVec_mulVec]
      exact ⟨((A * Aᵀ)⁻¹ * A) *ᵥ realVec z,rfl⟩
  have hrow : (B * P) 0 = P *ᵥ realVec z := by
    change realVec z ᵥ* P = _
    rw [← mulVec_transpose,hsym]
  have hstack : toReal M = A.fromRows B := fromRows_map ..
  rw [gram_cast, hstack, transpose_fromRows, fromRows_mul_fromCols, det_fromBlocks₁₁,
    invOf_eq_nonsing_inv, ← hgram, height_sq hQ, hproj, det_fin_one, Matrix.mul_apply']
  simp only [transpose_apply, hrow, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
    dotProduct]
  simp only [sq, A]

theorem projInteger_eq_zero_iff (V : Submodule ℝ (Fin p → ℝ)) (z : Fin p → ℤ) :
    (freeSpace V).starProjection (WithLp.toLp 2 (realVec z)) = 0 ↔ realVec z ∈ V := by
  constructor
  · intro h
    have hsub := sub_starProjection_mem_orthogonal (K := freeSpace V)
      (WithLp.toLp 2 (realVec z))
    rw [h,sub_zero,freeSpace,orthogonal_orthogonal] at hsub
    obtain ⟨w,hw,he⟩ := hsub
    have hh : w = realVec z := congrArg (fun y => WithLp.ofLp y) he
    rwa [← hh]
  · intro h
    apply eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _)
    rw [sub_zero,freeSpace,orthogonal_orthogonal]
    exact ⟨realVec z,h,rfl⟩

/-- The layer inequality, obtained directly in the excluded space.
Saturation accounts for the possible strict inequality. -/
theorem spaceHeight_extendBy (hv : RationalSpan V) (z : Fin p → ℤ)
    (hz : (freeSpace V).starProjection (WithLp.toLp 2 (realVec z)) ≠ 0) :
    spaceHeight (extendBy V z) ≤
      spaceHeight V * ‖(freeSpace V).starProjection (WithLp.toLp 2 (realVec z))‖ := by
  obtain ⟨e,Q,hQ,_,hV,_⟩ := rational_space V hv
  have he : V = realRowSpace Q := Submodule.ext hV
  have hdim := finrank_sup_span_singleton (mt (projInteger_eq_zero_iff V z).mpr hz)
  let M := Q.fromRows (Matrix.of fun _ : Fin 1 => z)
  have hdet : ((M * Mᵀ).det : ℝ) = spaceHeight V ^ 2 *
      ‖(freeSpace V).starProjection (WithLp.toLp 2 (realVec z))‖ ^ 2 := by
    rw [he,spaceHeight_realRowSpace hQ]
    exact stack_gram hQ z
  have hd : finrank ℝ (extendBy V z) = Fintype.card (Fin e ⊕ Fin 1) := by
    rw [extendBy, hdim, he, finrank_realRowSpace hQ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
  have hr : ∀ i, realVec (M i) ∈ extendBy V z := by
    intro i
    cases i with
    | inl i =>
      apply (le_sup_left : V ≤ extendBy V z)
      rw [he,integer_mem_realRowSpace hQ]
      exact ⟨Pi.single i 1, mulVec_single_one _ _⟩
    | inr _ =>
      apply (le_sup_right : ℝ ∙ realVec z ≤ extendBy V z)
      exact subset_span (Set.mem_singleton _)
  have hpositive : 0 < spaceHeight V := by
    rw [he,spaceHeight_realRowSpace hQ]
    exact zero_lt_one.trans_le (one_le_height hQ)
  have hp : 0 < ((M * Mᵀ).det : ℝ) := hdet.symm ▸
    mul_pos (pow_pos hpositive _) (pow_pos (norm_pos_iff.mpr hz) _)
  have hbound := height_le_gram (extendBy_rational hv z) hd M hr hp
  rw [hdet, ← mul_pow] at hbound
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hbound (mul_nonneg hpositive.le (norm_nonneg _)))

end SmoothedSDP.Translation
