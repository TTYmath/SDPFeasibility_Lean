import SmoothedSDP.Primitive
import SmoothedSDP.MaxMinor
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The rational approximation profile

We represent a rational subspace by the rows of an integral surjection.
The rows then give a basis of the integer points in their real span, by
`integer_row_basis`. At each admissible dimension the Gram determinant is
a positive integer, so the infimum in the profile is attained.
-/

namespace SmoothedSDP.Lattice

open Matrix

noncomputable section

variable {p j : ℕ}

/-- Covolume of the row lattice. -/
def height (Q : Matrix (Fin j) (Fin p) ℤ) : ℝ :=
  Real.sqrt (((Q * Q.transpose).det : ℤ) : ℝ)

/-- The rows of an integral surjection span a subspace meeting the ball
about `v` of squared radius `r ^ 2`. -/
def Admissible (Q : Matrix (Fin j) (Fin p) ℤ) (v : Fin p → ℝ) (r : ℝ) : Prop :=
  Function.Surjective Q.mulVec ∧ ∃ w : Fin p → ℝ,
    (∑ i, (v i - w i) ^ 2) ≤ r ^ 2 ∧
    ∀ x : Fin p → ℝ, (Q.map (Int.cast : ℤ → ℝ)).mulVec x = 0 → x ⬝ᵥ w = 0

/-- The minimum of the height cost plus the dimension penalty. -/
def profile (W : ℝ) (v : Fin p → ℝ) (r : ℝ) : ℝ :=
  sInf {c : ℝ | ∃ j : ℕ, ∃ Q : Matrix (Fin j) (Fin p) ℤ, Admissible Q v r ∧
    c = Real.logb W (height Q) + 3 / 100 * (j : ℝ)}

variable {Q : Matrix (Fin j) (Fin p) ℤ} {W r s : ℝ} {v : Fin p → ℝ}

theorem one_le_height (hQ : Function.Surjective Q.mulVec) : 1 ≤ height Q := by
  apply Real.one_le_sqrt.mpr
  exact_mod_cast gram_det_ge_one Q hQ

@[simp] theorem height_one : height (1 : Matrix (Fin p) (Fin p) ℤ) = 1 := by
  simp [height]

theorem admissible_one (v : Fin p → ℝ) (r : ℝ) :
    Admissible (1 : Matrix (Fin p) (Fin p) ℤ) v r := by
  refine ⟨fun y => ⟨y, Matrix.one_mulVec _⟩, v, ?_, ?_⟩
  · simpa using sq_nonneg r
  · intro x hx
    rw [Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mulVec] at hx
    rw [hx, zero_dotProduct]

theorem Admissible.mono (hQ : Admissible Q v r) (hrs : r ^ 2 ≤ s ^ 2) :
    Admissible Q v s := by
  obtain ⟨h, w, hw, hw'⟩ := hQ
  exact ⟨h, w, hw.trans hrs, hw'⟩

/-- The orthogonality condition is exactly membership in the real row
space. An integral right inverse recovers the coordinates. -/
theorem orthogonal_ker_iff (hQ : Function.Surjective Q.mulVec) (w : Fin p → ℝ) :
    (∀ x : Fin p → ℝ, (Q.map (Int.cast : ℤ → ℝ)).mulVec x = 0 → x ⬝ᵥ w = 0) ↔
      ∃ y : Fin j → ℝ, (Q.map (Int.cast : ℤ → ℝ)).transpose.mulVec y = w := by
  constructor
  · intro hw
    obtain ⟨B, hB⟩ := integer_right_inverse Q hQ
    let A := Q.map (Int.cast : ℤ → ℝ)
    let C := B.map (Int.cast : ℤ → ℝ)
    have hAC : A * C = 1 := by
      change Q.map (Int.castRingHom ℝ) * B.map (Int.castRingHom ℝ) = 1
      rw [← Matrix.map_mul, hB, Matrix.map_one _ (map_zero _) (map_one _)]
    have hdot (x : Fin p → ℝ) : x ⬝ᵥ w = x ⬝ᵥ A.transpose.mulVec (C.transpose.mulVec w) := by
      have h := hw (x - C.mulVec (A.mulVec x)) (by
        change A.mulVec _ = 0
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hAC, Matrix.one_mulVec, sub_self])
      rw [sub_dotProduct, sub_eq_zero] at h
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      exact h
    refine ⟨C.transpose.mulVec w, ?_⟩
    ext i
    simpa only [single_dotProduct, one_mul] using (hdot (Pi.single i 1)).symm
  · rintro ⟨y, rfl⟩ x hx
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hx, zero_dotProduct]

theorem admissible_iff :
    Admissible Q v r ↔ Function.Surjective Q.mulVec ∧
      ∃ y : Fin j → ℝ,
        (∑ i, (v i - (Q.map (Int.cast : ℤ → ℝ)).transpose.mulVec y i) ^ 2) ≤ r ^ 2 := by
  constructor
  · rintro ⟨h, w, hw, hker⟩
    obtain ⟨y, rfl⟩ := (orthogonal_ker_iff h w).mp hker
    exact ⟨h, y, hw⟩
  · rintro ⟨h, y, hy⟩
    exact ⟨h, _, hy, (orthogonal_ker_iff h _).mpr ⟨y, rfl⟩⟩

theorem profile_le (hW : 1 < W) (hQ : Admissible Q v r) :
    profile W v r ≤ Real.logb W (height Q) + 3 / 100 * (j : ℝ) := by
  unfold profile
  refine csInf_le ?_ ⟨j, Q, hQ, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨k, B, hB, rfl⟩
  exact add_nonneg (Real.logb_nonneg hW (one_le_height hB.1)) (by positivity)

theorem profile_upper (hW : 1 < W) :
    profile W v r ≤ 3 / 100 * (p : ℝ) := by
  simpa only [height_one, Real.logb_one, zero_add] using profile_le hW (admissible_one v r)

/-- At fixed dimension we can minimize an integer determinant. -/
private theorem exists_min_height (h : ∃ Q : Matrix (Fin j) (Fin p) ℤ, Admissible Q v r) :
    ∃ Q : Matrix (Fin j) (Fin p) ℤ, Admissible Q v r ∧
      ∀ B : Matrix (Fin j) (Fin p) ℤ, Admissible B v r → height Q ≤ height B := by
  let S := {Q : Matrix (Fin j) (Fin p) ℤ | Admissible Q v r}
  let φ := fun Q : Matrix (Fin j) (Fin p) ℤ => (Q * Q.transpose).det.toNat
  let wf := (measure φ).wf
  let Q := wf.min S h
  have hQ : Admissible Q v r := wf.min_mem S h
  refine ⟨Q, hQ, fun B hB => Real.sqrt_le_sqrt (Int.cast_le.mpr ?_)⟩
  have hle : φ Q ≤ φ B := le_of_not_gt (wf.not_lt_min S (show B ∈ S from hB))
  have hdet : (0 : ℤ) ≤ (B * B.transpose).det := zero_le_one.trans (gram_det_ge_one B hB.1)
  have hcast := Int.toNat_le.mp hle
  rwa [Int.toNat_of_nonneg hdet] at hcast

/-- There are finitely many admissible dimensions. The identity matrix
guarantees that this set is nonempty, including in dimension zero. -/
theorem profile_attained (hW : 1 < W) :
    ∃ j : ℕ, ∃ Q : Matrix (Fin j) (Fin p) ℤ, Admissible Q v r ∧
      profile W v r = Real.logb W (height Q) + 3 / 100 * (j : ℝ) := by
  classical
  let I := {j : ℕ | ∃ Q : Matrix (Fin j) (Fin p) ℤ, Admissible Q v r}
  have hI : I.Finite := (Set.finite_Iic p).subset (by
    rintro j ⟨Q, hQ⟩
    exact rows_le_cols Q hQ.1)
  letI := hI.fintype
  letI : Nonempty I := ⟨⟨p, 1, admissible_one v r⟩⟩
  choose B hB hmin using fun i : I => exists_min_height (j := i.val) (v := v) (r := r) i.property
  obtain ⟨i, hi⟩ := Finite.exists_min fun k : I =>
    Real.logb W (height (B k)) + 3 / 100 * (k.val : ℝ)
  refine ⟨i.val, B i, hB i, le_antisymm (profile_le hW (hB i)) ?_⟩
  apply le_csInf
  · exact ⟨_, i.val, B i, hB i, rfl⟩
  · rintro _ ⟨j, Q, hQ, rfl⟩
    let k : I := ⟨j, Q, hQ⟩
    exact (hi k).trans (add_le_add_left (Real.logb_le_logb_of_le hW
      (zero_lt_one.trans_le (one_le_height (hB k).1)) (hmin k Q hQ)) _)

theorem profile_nonneg (hW : 1 < W) : 0 ≤ profile W v r := by
  obtain ⟨j, Q, hQ, heq⟩ := profile_attained (v := v) (r := r) hW
  rw [heq]
  exact add_nonneg (Real.logb_nonneg hW (one_le_height hQ.1)) (by positivity)

theorem profile_antitone (hW : 1 < W) (hr : 0 ≤ r) (hrs : r ≤ s) :
    profile W v s ≤ profile W v r := by
  obtain ⟨j, Q, hQ, heq⟩ := profile_attained (v := v) (r := r) hW
  rw [heq]
  exact profile_le hW (hQ.mono (pow_le_pow_left₀ hr hrs 2))

/-- If the ball excludes zero, every admissible subspace has positive dimension. -/
theorem Admissible.dim_pos (hQ : Admissible Q v r) (hv : r ^ 2 < ∑ i, (v i) ^ 2) :
    0 < j := by
  by_contra! hj
  have hj' := Nat.eq_zero_of_le_zero hj
  subst j
  obtain ⟨_, y, hy⟩ := admissible_iff.mp hQ
  exact hv.not_ge (by simpa only [Matrix.mulVec_empty, Pi.zero_apply, sub_zero] using hy)

/-- The dimension penalty gives a uniform lower bound when the ball
excludes zero. -/
theorem profile_lower (hW : 1 < W) (hv : r ^ 2 < ∑ i, (v i) ^ 2) :
    3 / 100 ≤ profile W v r := by
  obtain ⟨j, Q, hQ, heq⟩ := profile_attained (v := v) (r := r) hW
  have hj : 1 ≤ (j : ℝ) := by exact_mod_cast hQ.dim_pos hv
  rw [heq]
  exact (le_mul_of_one_le_right (by positivity) hj).trans
    (le_add_of_nonneg_left (Real.logb_nonneg hW (one_le_height hQ.1)))

/-- Decreasing the radius geometrically makes the profile nondecreasing
in the precision parameter. -/
theorem profile_mono_precision (hW : 1 < W) {R : ℝ} (hR : 1 ≤ R) :
    Monotone (fun s : ℕ => profile W v ((R ^ s)⁻¹)) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  intro a b hab
  refine profile_antitone hW (by positivity) ?_
  simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hR0 a) (pow_le_pow_right₀ hR hab)

end
end SmoothedSDP.Lattice
