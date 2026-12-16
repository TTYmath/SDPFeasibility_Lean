import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A shallow ellipsoid update

The support inequality for the point to be retained holds in every
direction. Testing it at a translated direction controls the cross term
between the retained point and the cut normal.
-/

namespace SmoothedSDP.Ellipsoid
open Matrix

variable {K : Type} [Fintype K] {A : Matrix K K ℝ} {v : K → ℝ}

theorem normal_sq (hA : A.PosDef) (hv : v ⬝ᵥ (A *ᵥ v) ≤ 1) (x : K → ℝ) :
    (x ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ x ⬝ᵥ (A *ᵥ x) := by
  let a := x ⬝ᵥ (A *ᵥ v)
  have he : v ⬝ᵥ (A *ᵥ x) = a := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (isHermitian_iff_isSymm.mp hA.isHermitian).eq,
      dotProduct_comm]
  have h := hA.posSemidef.dotProduct_mulVec_nonneg (x - a • v)
  simp only [star_trivial, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, he] at h
  have hs := mul_le_mul_of_nonneg_left hv (sq_nonneg a)
  unfold a at h hs
  linarith only [h, hs]

theorem normal_entry {H : ℝ} (hA : A.PosDef) (hv : v ⬝ᵥ (A *ᵥ v) ≤ 1)
    (hH : 1 ≤ H) (hhi : ∀ x, x ⬝ᵥ (A *ᵥ x) ≤ H * (x ⬝ᵥ x)) (i : K) :
    |(A *ᵥ v) i| ≤ H := by
  classical
  let x : K → ℝ := Pi.single i 1
  have h := (normal_sq hA hv x).trans (hhi x)
  simp only [x, single_dotProduct, Pi.single_eq_same, one_mul, mul_one] at h
  exact abs_le_of_sq_le_sq (h.trans (by nlinarith)) (zero_le_one.trans hH)

private theorem cross {u : K → ℝ} (hA : A.PosDef) (hv : v ⬝ᵥ (A *ᵥ v) ≤ 1)
    (hu : ∀ x, (x ⬝ᵥ u) ^ 2 ≤ x ⬝ᵥ (A *ᵥ x)) (x : K → ℝ) :
    (x ⬝ᵥ (A *ᵥ v) - (x ⬝ᵥ u) * (v ⬝ᵥ u)) ^ 2 ≤ x ⬝ᵥ (A *ᵥ x) - (x ⬝ᵥ u) ^ 2 := by
  let r := x ⬝ᵥ (A *ᵥ v) - (x ⬝ᵥ u) * (v ⬝ᵥ u)
  have he : v ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (isHermitian_iff_isSymm.mp hA.isHermitian).eq,
      dotProduct_comm]
  have h := hu (x - r • v)
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, he] at h
  have hs := mul_le_mul_of_nonneg_left hv (sq_nonneg r)
  have hsq := sq_nonneg (r * (v ⬝ᵥ u))
  unfold r at h hs hsq
  linarith only [h, hs, hsq]

private theorem scalar {a b q t η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 1024)
    (ha : a ^ 2 ≤ q) (hb : b ^ 2 ≤ q) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hc : (a + b * t) ^ 2 ≤ q - b ^ 2) :
    (b + η * a) ^ 2 ≤ (1 + 3 * η ^ 2) * q - η * a ^ 2 := by
  have h₁ : a ^ 2 ≤ 2 * (a + b * t) ^ 2 + 2 * b ^ 2 * t := by
    have h := mul_nonneg (sq_nonneg b) (mul_nonneg ht (sub_nonneg.mpr ht'))
    linarith only [h, sq_nonneg (a + 2 * b * t)]
  have h₂ := sq_nonneg (a + b * t - 2 * η * b)
  have h₃ := mul_nonneg (show 0 ≤ 1 / 2 - 2 * η by linarith only [hη'])
    (sq_nonneg (a + b * t))
  linarith only [hc, mul_le_mul_of_nonneg_left h₁ hη.le, h₂, h₃,
    mul_le_mul_of_nonneg_left ha (sq_nonneg η), mul_le_mul_of_nonneg_left hb (sq_nonneg η)]

/-- Exact containment with room for rounding the center and shape. -/
theorem exact_step {u : K → ℝ} {η : ℝ} (hA : A.PosDef) (hv : v ⬝ᵥ (A *ᵥ v) ≤ 1)
    (hη : 0 < η) (hη' : η ≤ 1 / 1024)
    (hu : ∀ x, (x ⬝ᵥ u) ^ 2 ≤ x ⬝ᵥ (A *ᵥ x)) (hcut : v ⬝ᵥ u ≤ 0) (x : K → ℝ) :
    (x ⬝ᵥ u + η * (x ⬝ᵥ (A *ᵥ v))) ^ 2 ≤
      (1 + 3 * η ^ 2) * (x ⬝ᵥ (A *ᵥ x)) - η * (x ⬝ᵥ (A *ᵥ v)) ^ 2 := by
  apply scalar (t := -(v ⬝ᵥ u)) hη hη' (normal_sq hA hv x) (hu x) (neg_nonneg.mpr hcut)
  · nlinarith only [(hu v).trans hv, sq_nonneg (v ⬝ᵥ u + 1)]
  · rw [mul_neg, ← sub_eq_add_neg]
    exact cross hA hv hu x

end SmoothedSDP.Ellipsoid
