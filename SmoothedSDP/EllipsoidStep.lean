import SmoothedSDP.EllipsoidError

/-!
# One rounded ellipsoid step

The next matrix stays positive definite and keeps the retained half of
the old ellipsoid. A separate one-sided rank-one estimate controls its
determinant, while the lower and upper estimates propagate the scales.
-/

namespace SmoothedSDP.Ellipsoid
open Matrix

variable {K : Type} [Fintype K] {A B : Matrix K K ℝ}
  {c d v : K → ℝ} {η δ L H : ℝ}

private theorem absorb {q a z e : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 1024)
    (hq : 0 ≤ q) (hz : z ^ 2 ≤ (1 + 3 * η ^ 2) * q - η * a ^ 2)
    (he : e ^ 2 ≤ η ^ 4 * q / 64) :
    (z - e) ^ 2 ≤ (1 + 4 * η ^ 2) * q - η * a ^ 2 := by
  have ht : η ^ 2 ≤ 1 / 8 := by nlinarith only [hη, hη']
  have hz' : z ^ 2 ≤ 2 * q := by
    linarith only [hz, mul_nonneg hη.le (sq_nonneg a), mul_le_mul_of_nonneg_right ht hq, hq]
  have herr : -2 * z * e + e ^ 2 ≤ η ^ 2 * q := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hη)
    linarith only [sq_nonneg (η^2 * z + 4 * e), he,
      mul_le_mul_of_nonneg_left hz' (by positivity : 0 ≤ η^4),
      mul_le_mul_of_nonneg_right ht (sq_nonneg e), mul_nonneg (by positivity : 0 ≤ η^4) hq]
  linarith only [hz, herr]

private theorem shape_bounds {q a r : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 1024)
    (ha : a ^ 2 ≤ q)
    (hr : |r - ((1 + 5 * η ^ 2) * q - η * a ^ 2)| ≤ η ^ 2 * q / 8) :
    q / 2 ≤ r ∧ r ≤ 2 * q ∧ r ≤ (1 + 8 * η ^ 2) * q - η * a ^ 2 ∧
      (1 + 4 * η ^ 2) * q - η * a ^ 2 ≤ r := by
  have hq := (sq_nonneg a).trans ha
  have ht : η ^ 2 ≤ 1 / 8 := by nlinarith only [hη, hη']
  have htq := mul_nonneg (sq_nonneg η) hq
  obtain ⟨h₁, h₂⟩ := abs_le.mp hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [h₁, htq, mul_le_mul_of_nonneg_left ha hη.le,
      mul_le_mul_of_nonneg_right hη' hq, hq]
  · linarith only [h₂, mul_le_mul_of_nonneg_right ht hq, hq, mul_nonneg hη.le (sq_nonneg a)]
  · linarith only [h₂, htq]
  · linarith only [h₁, htq]

/-- Safety of the rounded step. The cut vector may be shorter than the
unit normalization. The estimate for the rank-one correction uses its
actual length. -/
theorem step [Nonempty K] (hA : A.PosDef) (hv : v ⬝ᵥ (A *ᵥ v) ≤ 1)
    (hη : 0 < η) (hη' : η ≤ 1 / 1024) (hδ : 0 ≤ δ)
    (hL : 0 < L) (hL' : L ≤ 1) (hH : 1 ≤ H)
    (hlo : ∀ x, L * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (hhi : ∀ x, x ⬝ᵥ (A *ᵥ x) ≤ H * (x ⬝ᵥ x))
    (hsmall : (Fintype.card K : ℝ) * δ ≤ η ^ 2 * L / 8)
    (hs : B.IsSymm) (hd : ∀ i, |d i - (c i - η * (A *ᵥ v) i)| ≤ δ)
    (hb : ∀ i j, |B i j - ((1 + 5 * η ^ 2) * A i j -
      η * (A *ᵥ v) i * (A *ᵥ v) j)| ≤ δ) :
    B.PosDef ∧
    (∀ x, (L / 2) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) ∧
    (∀ x, x ⬝ᵥ (B *ᵥ x) ≤ (2 * H) * (x ⬝ᵥ x)) ∧
    (∀ x, x ⬝ᵥ (B *ᵥ x) ≤ (1 + 8 * η ^ 2) * (x ⬝ᵥ (A *ᵥ x)) -
      η * (x ⬝ᵥ (A *ᵥ v)) ^ 2) ∧
    (∀ i, |(A *ᵥ v) i| ≤ H) ∧
    ∀ y, (∀ x, (x ⬝ᵥ (y - c)) ^ 2 ≤ x ⬝ᵥ (A *ᵥ x)) → v ⬝ᵥ (y - c) ≤ 0 →
      ∀ x, (x ⬝ᵥ (y - d)) ^ 2 ≤ x ⬝ᵥ (B *ᵥ x) := by
  have bounds (x : K → ℝ) := shape_bounds hη hη' (normal_sq hA hv x)
    (shape_error hδ hlo hsmall hb x)
  have lower (x : K → ℝ) : (L / 2) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
    linarith only [hlo x, (bounds x).1]
  refine ⟨?_, lower, ?_, fun x => (bounds x).2.2.1, normal_entry hA hv hH hhi, ?_⟩
  · refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hs) ?_
    intro x hx
    have hxx := hA.dotProduct_mulVec_pos hx
    rw [star_trivial] at hxx ⊢
    exact (half_pos hxx).trans_le (bounds x).1
  · intro x
    linarith only [hhi x, (bounds x).2.1]
  · intro y hy hyc x
    have hq := (sq_nonneg _).trans (normal_sq hA hv x)
    have h := absorb hη hη' hq (exact_step hA hv hη hη' hy hyc x)
      (center_error hδ hL hL' hlo hsmall hd x)
    have he : x ⬝ᵥ (y - d) = (x ⬝ᵥ (y - c) + η * (x ⬝ᵥ (A *ᵥ v))) -
        x ⬝ᵥ (d - (c - η • (A *ᵥ v))) := by
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    rw [he]
    exact h.trans (bounds x).2.2.2

end SmoothedSDP.Ellipsoid
