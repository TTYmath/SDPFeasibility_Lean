import SmoothedSDP.WeakCast

/-!
# Eliminating free coordinates in favor of rational matrix equalities

An affine slack matrix is reconstructed by its value at the origin and
the increments along the coordinate axes. The lower box slacks give
the parameter to substitute into this expression.
-/

noncomputable section
namespace SmoothedSDP.Weak
open Matrix Finset

variable {I J ι : Type} [Fintype J]

/-- The symmetric affine space specified by the trace equalities. -/
def Slice.plane (S : Slice I J) : Set (Matrix J J ℝ) :=
  {M | M.IsSymm ∧ ∀ i, ((S.lhs i).map (Rat.cast : ℚ → ℝ) * M).trace = (S.rhs i : ℝ)}

def Slice.feasible (S : Slice I J) : Set (Matrix J J ℝ) :=
  S.plane ∩ {M | M.PosSemidef}

def Slice.value (S : Slice I J) (M : Matrix J J ℝ) :=
  (S.objective.map (Rat.cast : ℚ → ℝ) * M).trace

variable [DecidableEq J]

theorem trace_unit (a b : J) (M : Matrix J J ℝ) :
    ((unit a b).map (Rat.cast : ℚ → ℝ) * M).trace = M b a := by
  simp [Matrix.trace, Matrix.mul_apply, unit, apply_ite (Rat.cast : ℚ → ℝ),
    ite_mul, ite_and, sum_ite_irrel]

omit [Fintype J] in
theorem unit_symm (a : J) : (unit a a).IsSymm := by
  ext i j
  simp only [transpose_apply, unit, of_apply, and_comm]

variable [Fintype ι] [DecidableEq ι]
  (Fq : (ι → ℚ) → Matrix J J ℚ) (lower : ι → J)

omit [Fintype J] in
theorem equation_symm (ij : J × J) : (equation Fq lower ij).IsSymm := by
  ext i j
  simp only [transpose_apply, equation, symmetricUnit, Matrix.sub_apply, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, unit, of_apply]
  simp only [and_comm, add_comm]

private theorem trace_equation (a b : J) (M : Matrix J J ℝ) (hM : M.IsSymm) :
    ((equation Fq lower (a, b)).map (Rat.cast : ℚ → ℝ) * M).trace =
      M a b - ∑ i, (directions Fq i a b : ℝ) * M (lower i) (lower i) := by
  have he : (equation Fq lower (a, b)).map (Rat.cast : ℚ → ℝ) =
      (1 / 2 : ℝ) • ((unit a b).map (Rat.cast : ℚ → ℝ) + (unit b a).map (Rat.cast : ℚ → ℝ)) -
      ∑ i, (directions Fq i a b : ℝ) • (unit (lower i) (lower i)).map (Rat.cast : ℚ → ℝ) := by
    ext i j
    simp [equation, symmetricUnit, Matrix.sum_apply, Rat.cast_sum]
  rw [he, Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.sum_mul, trace_sub,
    trace_smul, trace_add, trace_sum, trace_unit, trace_unit, hM.apply a b]
  simp only [Matrix.smul_mul, trace_smul, trace_unit, smul_eq_mul]
  ring

variable (F : EuclideanSpace ℝ ι → Matrix J J ℝ)
  (hF : ∀ u, (Fq u).map (Rat.cast : ℚ → ℝ) = F (WithLp.toLp 2 (fun i => (u i : ℝ))))
  (ha : ∀ (x y : EuclideanSpace ℝ ι) (r s : ℝ), r + s = 1 →
    F (r • x + s • y) = r • F x + s • F y)

omit [DecidableEq J] [Fintype J] in
include ha in
private theorem affine_axes (x : EuclideanSpace ℝ ι) :
    F x = F 0 + ∑ i, x i • (F (WithLp.toLp 2 (Pi.single i 1)) - F 0) := by
  have hd (y : EuclideanSpace ℝ ι) (r : ℝ) : F (r • y) = r • F y + (1 - r) • F 0 := by
    simpa using ha y 0 r (1 - r) (by ring)
  have hsum (x y : EuclideanSpace ℝ ι) : F (x + y) - F 0 = (F x - F 0) + (F y - F 0) := by
    have h := ha x y (1/2) (1/2) (by norm_num)
    rw [← smul_add, hd] at h
    linear_combination (norm := module) (2 : ℝ) • h
  let L : EuclideanSpace ℝ ι →ₗ[ℝ] Matrix J J ℝ :=
    { toFun := fun x => F x - F 0
      map_add' := hsum
      map_smul' := by
        intro r x
        change F (r • x) - F 0 = r • (F x - F 0)
        rw [hd]; module }
  have hx : ∑ i, x i • (WithLp.toLp 2 (Pi.single i 1) : EuclideanSpace ℝ ι) = x := by
    ext i
    simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
  have he := congrArg L hx
  rw [map_sum] at he
  simp only [map_smul] at he
  change F x = F 0 + ∑ i, x i • L (WithLp.toLp 2 (Pi.single i 1))
  rw [he]
  exact (add_sub_cancel _ _).symm

include hF ha in
private theorem trace_eq_iff (a b : J) (M : Matrix J J ℝ) (hM : M.IsSymm) :
    ((equation Fq lower (a, b)).map (Rat.cast : ℚ → ℝ) * M).trace =
        (constant Fq lower (a, b) : ℝ) ↔
      M a b = F (WithLp.toLp 2 (fun i => M (lower i) (lower i) - F 0 (lower i) (lower i))) a b := by
  have hz : (Fq 0).map (Rat.cast : ℚ → ℝ) = F 0 := by
    rw [hF]
    congr 1
    ext; simp
  have hv (i j) : (Fq 0 i j : ℝ) = F 0 i j := congrArg (fun M => M i j) hz
  have hd (i) : (directions Fq i a b : ℝ) =
      (F (WithLp.toLp 2 (Pi.single i 1)) - F 0) a b :=
    congrArg (fun M => M a b) (directions_cast Fq F hF i)
  rw [trace_equation Fq lower a b M hM, affine_axes F ha (WithLp.toLp 2 _)]
  simp only [constant, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, hv, hd, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
    sum_sub_distrib]
  simp only [mul_comm _ (M _ _)]
  constructor <;> intro h <;> linarith

include hF ha in
theorem plane_eq_range (hs : ∀ u, (F u).IsSymm)
    (hl : ∀ u i, F u (lower i) (lower i) - F 0 (lower i) (lower i) = u i)
    (c : ι → ℚ) (o : J) (D : ℚ) :
    (makeSlice Fq lower c o D).plane = Set.range F := by
  ext M
  constructor
  · rintro ⟨hM, he⟩
    exact ⟨_, Matrix.ext fun i j => ((trace_eq_iff Fq lower F hF ha i j M hM).mp
      (he (i, j))).symm⟩
  · rintro ⟨u, rfl⟩
    refine ⟨hs u, ?_⟩
    rintro ⟨i, j⟩
    apply (trace_eq_iff Fq lower F hF ha i j _ (hs u)).mpr
    simp_rw [hl]

end SmoothedSDP.Weak
