import SmoothedSDP.Minkowski

/-!
# A product bound for lattice minima

Scale the coordinate box according to the minima, then apply Minkowski's theorem
to its inverse image under the lattice basis. A nonzero lattice point in this
box would be too short for its last nonzero coordinate.
-/

open Matrix Finset
namespace SmoothedSDP.Lattice

variable {e : ℕ}

/-- A bound with any scale factor larger than the square root of the dimension.
For each nonzero lattice vector it suffices to know a single index whose minimum
controls the vector's length from below and dominates all active coordinates' minima. -/
theorem min_volume_of_index (A : Matrix (Fin e) (Fin e) ℝ) (hA : A.det ≠ 0)
    (l : Fin e → ℝ) (hl : ∀ i, 0 < l i) {r : ℝ} (hr : 0 < r) (he : (e : ℝ) < r ^ 2)
    (hmin : ∀ z : Fin e → ℤ, z ≠ 0 → ∃ i : Fin e,
      (∀ k, A.mulVec (realVec z) k ≠ 0 → l k ≤ l i) ∧
      (l i) ^ 2 ≤ ∑ k, (A.mulVec (realVec z) k) ^ 2) :
    ∏ i, l i ≤ r ^ e * |A.det| := by
  by_contra! hlarge
  have hp : 0 < ∏ i, l i := prod_pos fun i _ => hl i
  have hd : 1 < |(A⁻¹ * diagonal l).det| * (r⁻¹) ^ e := by
    rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv, det_diagonal, abs_mul,
      abs_inv, abs_of_pos hp, inv_mul_eq_div, inv_pow, ← div_eq_mul_inv,
      one_lt_div (by positivity), lt_div_iff₀ (abs_pos.mpr hA)]
    exact hlarge
  obtain ⟨x, hx, z, hz, hxz⟩ := minkowski_square _ (inv_pos.mpr hr) hd
  have hy : A.mulVec (realVec z) = (diagonal l).mulVec x := by
    rw [← hxz, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),
      Matrix.one_mul]
  obtain ⟨i, hi, hlow⟩ := hmin z hz
  have hbound (k : Fin e) : |A.mulVec (realVec z) k| ≤ l i * r⁻¹ := by
    by_cases hk : A.mulVec (realVec z) k = 0
    · rw [hk, abs_zero]
      exact mul_nonneg (hl i).le (inv_pos.mpr hr).le
    rw [hy, mulVec_diagonal, abs_mul, abs_of_pos (hl k)]
    exact mul_le_mul (hi k hk) (hx k) (abs_nonneg _) (hl i).le
  apply hlow.not_gt
  calc
    _ ≤ ∑ _ : Fin e, (l i * r⁻¹) ^ 2 := by
      refine sum_le_sum fun k _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound k) _
    _ = (e : ℝ) * (l i * r⁻¹) ^ 2 := by simp
    _ < (l i) ^ 2 := by
      rw [mul_pow, inv_pow, ← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (by positivity),
        mul_comm (e : ℝ)]
      exact mul_lt_mul_of_pos_left he (sq_pos_of_pos (hl i))

/-- For nondecreasing minima use the last nonzero coordinate of each vector.
The given bound applies to the sublattice supported on coordinates up to that index. -/
theorem min_volume (A : Matrix (Fin e) (Fin e) ℝ) (hA : A.det ≠ 0)
    (l : Fin e → ℝ) (hl : ∀ i, 0 < l i) (hm : Monotone l)
    (hmin : ∀ z : Fin e → ℤ, z ≠ 0 → ∀ i : Fin e,
      (∀ k > i, A.mulVec (realVec z) k = 0) →
      (l i) ^ 2 ≤ ∑ k, (A.mulVec (realVec z) k) ^ 2) :
    ∏ i, l i ≤ (2 * (e : ℝ)) ^ e * |A.det| := by
  rcases e.eq_zero_or_pos with rfl | he
  · simp [det_isEmpty]
  have he1 : 1 ≤ (e : ℝ) := by exact_mod_cast he
  apply min_volume_of_index A hA l hl (by positivity)
    (by nlinarith [sq_nonneg ((e : ℝ) - 1)])
  intro z hz
  let s := univ.filter fun k => A.mulVec (realVec z) k ≠ 0
  have hs : s.Nonempty := by
    by_contra hempty
    apply hz
    apply realVec_inj
    apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA))
    rw [realVec_zero, mulVec_zero]
    ext k
    by_contra hk
    exact hempty ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
  have hlast (k : Fin e) (hk : A.mulVec (realVec z) k ≠ 0) : k ≤ s.max' hs :=
    le_max' s k (mem_filter.mpr ⟨mem_univ _, hk⟩)
  refine ⟨s.max' hs, fun k hk => hm (hlast k hk), hmin z hz _ ?_⟩
  exact fun k hk => by_contra fun h => hk.not_ge (hlast k h)

end SmoothedSDP.Lattice
