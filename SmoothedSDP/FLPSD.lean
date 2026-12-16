import SmoothedSDP.FLRecurrence
import SmoothedSDP.PSDCoefficients

/-!
# Positive semidefiniteness via the Faddeev–LeVerrier coefficients

The coefficient of X^k in det(1 + X A) is the coefficient of X^(n-k)
in the characteristic polynomial of −A. Reversing the indices converts
the real spectral criterion into n rational comparisons.
-/

namespace SmoothedSDP.FL
open Matrix Polynomial

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)

theorem coef_eq_charpoly {k : ℕ} (hk : k ≤ n) :
    coef A k = (-A).charpoly.coeff (n - k) := by
  have he : (-A).charpoly.reverse = (pencil A).det := by
    rw [Matrix.reverse_charpoly, Matrix.charpolyRev, pencil, Matrix.map_neg C (map_neg C),
      smul_neg, sub_neg_eq_add]
  rw [coef, ← he, coeff_reverse, charpoly_natDegree_eq_dim, Fintype.card_fin, revAt_le hk]

theorem cast_coef {k : ℕ} (hk : k ≤ n) :
    (coef A k : ℝ) = (-(A.map (Rat.cast : ℚ → ℝ))).charpoly.coeff (n - k) := by
  have he : (-A).map (Rat.castHom ℝ) = -(A.map (Rat.cast : ℚ → ℝ)) :=
    Matrix.map_neg (Rat.castHom ℝ) (map_neg _) _
  rw [← he, Matrix.charpoly_map, Polynomial.coeff_map, coef_eq_charpoly A hk]
  rfl

theorem psd_iff (h : (A.map (Rat.cast : ℚ → ℝ)).IsHermitian) :
    (A.map (Rat.cast : ℚ → ℝ)).PosSemidef ↔ ∀ j : Fin n, 0 ≤ coef A (j.val + 1) := by
  rw [psd_iff_coeff h]
  constructor
  · intro hc j
    have ht : (0 : ℝ) ≤ (coef A (j.val + 1) : ℝ) := by
      rw [cast_coef A j.isLt]
      exact hc ⟨n - (j.val + 1), by omega⟩
    exact_mod_cast ht
  · intro hc j
    let i : Fin n := ⟨n - (j.val + 1), by omega⟩
    have ht : (0 : ℝ) ≤ (coef A (i.val + 1) : ℝ) := by exact_mod_cast hc i
    rw [cast_coef A i.isLt, show n - (i.val + 1) = j.val by unfold i; dsimp; omega] at ht
    exact ht

end SmoothedSDP.FL
