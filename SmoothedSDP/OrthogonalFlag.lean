import SmoothedSDP.Profile
import SmoothedSDP.Sections
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Orthogonal coordinates adapted to a lattice flag

Apply Gram–Schmidt to an independent family of integer row combinations.
Its orthonormal rows span the original row space and the same initial spans
as the chosen family. In these coordinates the original rows form a square
matrix whose absolute determinant is the lattice height.
-/

open Matrix Submodule Module InnerProductSpace
namespace SmoothedSDP.Lattice
variable {p e : ℕ}

/-- Gram–Schmidt in ordinary real coordinates, including all proper initial spans. -/
private theorem orthogonal_rows (v : Fin e → Fin p → ℝ) (hli : LinearIndependent ℝ v) :
    ∃ T : Matrix (Fin e) (Fin p) ℝ, T * Tᵀ = 1 ∧
      span ℝ (Set.range T.row) = span ℝ (Set.range v) ∧
      ∀ i, span ℝ (T.row '' Set.Iio i) = span ℝ (v '' Set.Iio i) := by
  let E : (Fin p → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
    (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm
  let f := E ∘ v
  let g := gramSchmidtNormed ℝ f
  let T := Matrix.of (E.symm ∘ g)
  have hg : Orthonormal ℝ g := gramSchmidtNormed_orthonormal (hli.map' E.toLinearMap E.ker)
  have hmap (s : Set (Fin e)) (h : span ℝ (g '' s) = span ℝ (f '' s)) :
      span ℝ (T.row '' s) = span ℝ (v '' s) := by
    have h' := congrArg (Submodule.map E.symm.toLinearMap) h
    rw [map_span, map_span, Set.image_image, Set.image_image] at h'
    exact h'
  refine ⟨T, ?_, ?_, ?_⟩
  · ext i j
    have h := orthonormal_iff_ite.mp hg i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
    rw [Matrix.one_apply]
    exact h
  · rw [← Set.image_univ, ← Set.image_univ]
    apply hmap
    rw [Set.image_univ, Set.image_univ, span_gramSchmidtNormed_range, span_gramSchmidt]
  · intro i
    apply hmap
    rw [span_gramSchmidtNormed, span_gramSchmidt_Iio]

/-- Factor a rectangular matrix through the isometry furnished by its ordered basis. -/
private theorem orthogonal_coordinates (R : Matrix (Fin p) (Fin e) ℝ)
    (v : Fin e → Fin p → ℝ) (hv : ∀ i, v i ∈ LinearMap.range R.toLin')
    (hli : LinearIndependent ℝ v) :
    ∃ (T : Matrix (Fin e) (Fin p) ℝ) (A : Matrix (Fin e) (Fin e) ℝ),
      T * Tᵀ = 1 ∧ Tᵀ * A = R ∧
      ∀ i, span ℝ (T.row '' Set.Iio i) = span ℝ (v '' Set.Iio i) := by
  obtain ⟨T, hT, hspan, hflag⟩ := orthogonal_rows v hli
  have heq : span ℝ (Set.range v) = LinearMap.range R.toLin' := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact span_le.mpr (Set.range_subset_iff.mpr hv)
    rw [finrank_span_eq_card hli]
    simpa only [finrank_pi] using LinearMap.finrank_range_le R.toLin'
  have hrange : LinearMap.range Tᵀ.toLin' = LinearMap.range R.toLin' := by
    rw [range_toLin', Matrix.col_transpose, hspan, heq]
  refine ⟨T, T * R, hT, ?_, hflag⟩
  apply Matrix.mulVec_injective
  funext x
  have hx : R *ᵥ x ∈ LinearMap.range Tᵀ.toLin' := by
    rw [hrange]
    exact ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hx
  change Tᵀ *ᵥ y = R *ᵥ x at hy
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← hy, mulVec_mulVec y T Tᵀ, hT, one_mulVec]

/-- The square coordinate matrix preserves lattice lengths and height. A vector
whose coordinates vanish from index `i` onward belongs to the span of the first
`i` chosen vectors. Independence and membership already force full row rank. -/
theorem orthogonal_flag_iff (Q : Matrix (Fin e) (Fin p) ℤ) (v : Fin e → Fin p → ℤ)
    (hv : ∀ i, ∃ z, Q.transpose.mulVec z = v i)
    (hli : LinearIndependent ℝ (fun i => realVec (v i))) :
    ∃ A : Matrix (Fin e) (Fin e) ℝ, |A.det| = height Q ∧
      (∀ z : Fin e → ℤ, ∑ k, (A.mulVec (realVec z) k) ^ 2 =
        ∑ i, (Q.transpose.mulVec z i : ℝ) ^ 2) ∧
      (∀ (z : Fin e → ℤ) (i : Fin e), (∀ k ≥ i, A.mulVec (realVec z) k = 0) ↔
        realVec (Q.transpose.mulVec z) ∈
          span ℝ ((fun k => realVec (v k)) '' {k | k < i})) := by
  let R := Qᵀ.map (Int.castRingHom ℝ)
  have hmem (i : Fin e) : realVec (v i) ∈ LinearMap.range R.toLin' := by
    obtain ⟨z, hz⟩ := hv i
    refine ⟨realVec z, ?_⟩
    rw [← hz]
    exact realVec_mul Qᵀ z
  obtain ⟨T, A, hT, hA, hflag⟩ :=
    orthogonal_coordinates R (fun i => realVec (v i)) hmem hli
  have hvec (z : Fin e → ℤ) : realVec (Qᵀ *ᵥ z) = Tᵀ *ᵥ A *ᵥ realVec z := by
    rw [mulVec_mulVec, hA]
    exact (realVec_mul Qᵀ z).symm
  refine ⟨A, ?_, ?_, ?_⟩
  · have hgram : (Q * Qᵀ).map (Int.castRingHom ℝ) = Aᵀ * A := by
      rw [Matrix.map_mul]
      change Rᵀ * R = Aᵀ * A
      rw [← hA, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc T,
        hT, Matrix.one_mul]
    rw [height, Int.cast_det]
    change |A.det| = Real.sqrt ((Q * Qᵀ).map (Int.castRingHom ℝ)).det
    rw [hgram, det_mul, det_transpose, ← sq, Real.sqrt_sq_eq_abs]
  · intro z
    change _ = ∑ i, (realVec (Qᵀ *ᵥ z) i) ^ 2
    rw [hvec]
    simp only [sq]
    let x := A *ᵥ realVec z
    change x ⬝ᵥ x = (Tᵀ *ᵥ x) ⬝ᵥ (Tᵀ *ᵥ x)
    rw [dotProduct_mulVec _ Tᵀ, vecMul_transpose, mulVec_mulVec _ T Tᵀ, hT, one_mulVec]
  · intro z i
    change _ ↔ realVec (Qᵀ *ᵥ z) ∈ span ℝ ((fun k => realVec (v k)) '' Set.Iio i)
    rw [← hflag]
    constructor
    · intro hz
      rw [hvec, mulVec_transpose, vecMul_eq_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      rcases lt_or_ge k i with hk | hk
      · exact Submodule.smul_mem _ _ (subset_span (Set.mem_image_of_mem T.row hk))
      rw [hz k hk, zero_smul]
      exact Submodule.zero_mem _
    · intro hz k hk
      have heq : A *ᵥ realVec z = T *ᵥ realVec (Qᵀ *ᵥ z) := by
        rw [hvec, mulVec_mulVec _ T Tᵀ, hT, one_mulVec]
      rw [heq]
      refine Submodule.span_induction (p := fun x _ => (T *ᵥ x) k = 0) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨j, hj, rfl⟩
        change (T * Tᵀ) k j = 0
        rw [hT, Matrix.one_apply, if_neg (ne_of_gt (lt_of_lt_of_le hj hk))]
      · rw [mulVec_zero, Pi.zero_apply]
      · intro x y _ _ hx hy
        rw [mulVec_add, Pi.add_apply, hx, hy, zero_add]
      · intro a x _ hx
        rw [mulVec_smul, Pi.smul_apply, hx, smul_zero]

/-- The forward implication of the coordinate description of the flag. -/
theorem orthogonal_flag (Q : Matrix (Fin e) (Fin p) ℤ) (v : Fin e → Fin p → ℤ)
    (hv : ∀ i, ∃ z, Q.transpose.mulVec z = v i)
    (hli : LinearIndependent ℝ (fun i => realVec (v i))) :
    ∃ A : Matrix (Fin e) (Fin e) ℝ, |A.det| = height Q ∧
      (∀ z : Fin e → ℤ, ∑ k, (A.mulVec (realVec z) k) ^ 2 =
        ∑ i, (Q.transpose.mulVec z i : ℝ) ^ 2) ∧
      (∀ (z : Fin e → ℤ) (i : Fin e), (∀ k ≥ i, A.mulVec (realVec z) k = 0) →
        realVec (Q.transpose.mulVec z) ∈
          span ℝ ((fun k => realVec (v k)) '' {k | k < i})) := by
  obtain ⟨A, hd, hn, hf⟩ := orthogonal_flag_iff Q v hv hli
  exact ⟨A, hd, hn, fun z i => (hf z i).mp⟩

end SmoothedSDP.Lattice
