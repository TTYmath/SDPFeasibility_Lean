import SmoothedSDP.HighRoundEval
import SmoothedSDP.OptimalKernel

/-!
# Transference for a ball intersected with a strip

Choose columns in the body maximizing the determinant in the quotient.
Minkowski in the inverse transpose, followed by Cramer's rule, gives
a small integral functional if the original determinant is too small.
-/
noncomputable section
namespace SmoothedSDP.Translation
open Matrix Finset Lattice
open scoped RealInnerProductSpace
variable {p h : ℕ}

/-- A Euclidean ball and a constraint on one linear functional. -/
def slab (L : Submodule ℝ (E p)) (a : E p) (R S : ℝ) : Set (E p) :=
  {x | x ∈ L ∧ ‖x‖ ≤ R ∧ |⟪a,x⟫| ≤ S}

variable {L : Submodule ℝ (E p)} {a : E p} {R S : ℝ}

theorem slab_compact (L : Submodule ℝ (E p)) (a : E p) (R S : ℝ) :
    IsCompact (slab L a R S) := by
  have hc := L.closed_of_finiteDimensional
  have hh : IsClosed {x : E p | |⟪a,x⟫| ≤ S} :=
    isClosed_le (continuous_const.inner continuous_id).abs continuous_const
  exact (isCompact_closedBall (0 : E p) R).of_isClosed_subset
    (hc.inter ((isClosed_le continuous_norm continuous_const).inter hh))
    (fun x hx => by simpa [Metric.mem_closedBall] using hx.2.1)

theorem slab_absorbs (hR : 0 < R) (hS : 0 < S) {x : E p} (hx : x ∈ L) (a : E p) :
    ∃ t : ℝ, 0 < t ∧ t • x ∈ slab L a R S := by
  let t := min (R / (‖x‖ + 1)) (S / (|⟪a,x⟫| + 1))
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t,ht,L.smul_mem t hx,?_,?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le).trans
      ((le_div_iff₀ (by positivity : 0 < ‖x‖ + 1)).mp (min_le_left _ _))
  · rw [real_inner_smul_right, abs_mul, abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le).trans
      ((le_div_iff₀ (by positivity : 0 < |⟪a,x⟫| + 1)).mp (min_le_right _ _))

private theorem polar_dual {A : Matrix (Fin h) (Fin h) ℝ} (hh : 0 < h)
    (hn : A.det ≠ 0) (hd : |A.det| ≤ 1) :
    ∃ z : Fin h → ℤ, z ≠ 0 ∧ ∀ y : Fin h → ℝ, (∀ i, |(A.updateCol i y).det| ≤ |A.det|) →
      |realVec z ⬝ᵥ y| ≤ 2 * h := by
  have hpos := abs_pos.mpr hn
  have hdet : 1 < |(A⁻¹ᵀ).det| * 2 ^ h := by
    rw [det_transpose,det_nonsing_inv,Ring.inverse_eq_inv,abs_inv,inv_mul_eq_div,one_lt_div hpos]
    exact hd.trans_lt (one_lt_pow₀ one_lt_two hh.ne')
  obtain ⟨x,hx,z,hz,he⟩ := minkowski_square (A⁻¹ᵀ) (by norm_num) hdet
  refine ⟨z,hz,fun y hy => ?_⟩
  rw [← he,mulVec_transpose,← dotProduct_mulVec]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin h, (2:ℝ) := by
      apply sum_le_sum
      intro i _
      have hc := congrFun (A.det_smul_inv_mulVec_eq_cramer y (isUnit_iff_ne_zero.mpr hn)) i
      rw [Pi.smul_apply,smul_eq_mul,cramer_apply] at hc
      rw [abs_mul]
      apply le_trans _ (hx i)
      apply mul_le_of_le_one_right (abs_nonneg _)
      apply le_of_mul_le_mul_left _ hpos
      rw [← abs_mul,hc,mul_one]
      exact hy i
    _ = _ := by simp [mul_comm]

/-- A nonzero integral image of a short vector or a nonzero integral
functional bounded by twice the quotient dimension on the entire body. -/
theorem polar_alternative (T : E p →ₗ[ℝ] (Fin h → ℝ))
    (hh : 0 < h) (hR : 0 < R) (hS : 0 < S)
    (hsur : ∀ b : Fin h → ℤ, ∃ x ∈ L, T x = realVec b) :
    (∃ y ∈ slab L a (h*R) (h*S), ∃ z : Fin h → ℤ, z ≠ 0 ∧ T y = realVec z) ∨
    (∃ z : Fin h → ℤ, z ≠ 0 ∧ ∀ x ∈ slab L a R S, |realVec z ⬝ᵥ T x| ≤ 2 * h) := by
  classical
  let B (v : Fin h → E p) := Matrix.of fun i j => T (v j) i
  let C := {v : Fin h → E p | ∀ j, v j ∈ slab L a R S}
  have hB : Continuous B := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply i).comp (T.continuous_of_finiteDimensional.comp (continuous_apply j))
  have hC : IsCompact C := isCompact_pi_infinite (fun _ => slab_compact L a R S)
  have hbase (j : Fin h) : ∃ x ∈ slab L a R S, ∃ t : ℝ, 0 < t ∧ T x = Pi.single j t := by
    obtain ⟨x,hx,he⟩ := hsur (Pi.single j 1)
    obtain ⟨t,ht,hs⟩ := slab_absorbs hR hS hx a
    refine ⟨_,hs,t,ht,?_⟩
    rw [map_smul,he]
    ext i
    by_cases hi : i = j <;> simp [realVec,hi]
  choose v hv t ht he using hbase
  obtain ⟨u,hu,hmax⟩ := hC.exists_isMaxOn ⟨v,hv⟩ hB.matrix_det.abs.continuousOn
  have hm (w) (hw : w ∈ C) : |(B w).det| ≤ |(B u).det| := hmax hw
  have hn : (B u).det ≠ 0 := by
    have hi : B v = diagonal t := by
      ext i j
      simp only [B, of_apply, he, Pi.single_apply, diagonal_apply]
      split <;> subst_vars <;> rfl
    have hpos : (B v).det ≠ 0 := by
      rw [hi,det_diagonal]
      exact (prod_pos (fun i _ => ht i)).ne'
    exact abs_pos.mp ((abs_pos.mpr hpos).trans_le (hm v hv))
  by_cases hd : 1 < |(B u).det|
  · left
    obtain ⟨b,hb,z,hz,hbz⟩ := minkowski_square (B u) (t := 1) zero_lt_one (by simpa)
    refine ⟨∑ i, b i • u i,⟨L.sum_mem (fun i _ => L.smul_mem _ (hu i).1),?_,?_⟩,z,hz,?_⟩
    · refine (norm_sum_le _ _).trans ?_
      simpa using (sum_le_sum (s := univ) (f := fun i => ‖b i • u i‖) (g := fun _ => R)
        (fun i _ => by
          rw [norm_smul,Real.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hb i)).trans (hu i).2.1))
    · rw [inner_sum]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simpa using (sum_le_sum (s := univ) (f := fun i => |⟪a,b i • u i⟫|) (g := fun _ => S)
        (fun i _ => by
          rw [real_inner_smul_right,abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hb i)).trans (hu i).2.2))
    · rw [map_sum,← hbz]
      ext i
      simp [B,mulVec,dotProduct,Finset.sum_apply,mul_comm]
  · right
    obtain ⟨z,hz,ha⟩ := polar_dual hh hn (le_of_not_gt hd)
    refine ⟨z,hz,fun x hx => ha (T x) (fun i => ?_)⟩
    have heq : (B u).updateCol i (T x) = B (Function.update u i x) := by
      ext j k
      by_cases hk : k = i
      · subst k; simp [B]
      · rw [updateCol_ne hk]; simp [B,hk]
    rw [heq]
    apply hm
    intro j
    by_cases hj : j = i
    · simpa [hj] using hx
    · simpa [hj] using hu j

end SmoothedSDP.Translation
