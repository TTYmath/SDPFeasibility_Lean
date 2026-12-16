import SmoothedSDP.PSDCoefficients
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Preliminary tests on rational input

We evaluate the determinant at 0 through n and recover the coefficients
by solving the rational Vandermonde system. This makes the Boolean test
executable without asserting a time bound for determinant evaluation.
-/

namespace SmoothedSDP
open Matrix Finset

variable {n m : ℕ}

/-- Evaluation of det(zI + A₀) on the integer interpolation grid. -/
def preliminarySample (A₀ : Matrix (Fin n) (Fin n) ℚ) (z : Fin (n + 1)) : ℚ :=
  (Matrix.scalar _ (z.val : ℚ) + A₀).det

/-- Recover the coefficient of z^j by Cramer's formula. -/
def preliminaryCoefficient (A₀ : Matrix (Fin n) (Fin n) ℚ) (j : Fin n) : ℚ :=
  let V := Matrix.vandermonde (fun i : Fin (n + 1) => (i.val : ℚ))
  (V.updateCol j.castSucc (preliminarySample A₀)).det / V.det

theorem preliminaryCoefficient_eq (A₀ : Matrix (Fin n) (Fin n) ℚ) (j : Fin n) :
    preliminaryCoefficient A₀ j = (-A₀).charpoly.coeff j.val := by
  let V := Matrix.vandermonde (fun i : Fin (n + 1) => (i.val : ℚ))
  let c := fun i : Fin (n + 1) => (-A₀).charpoly.coeff i.val
  have hv : V.det ≠ 0 :=
    det_vandermonde_ne_zero_iff.mpr (Nat.cast_injective.comp Fin.val_injective)
  have he : V *ᵥ c = preliminarySample A₀ := by
    funext i
    have h := Polynomial.eval_eq_sum_range (p := (-A₀).charpoly) (i.val : ℚ)
    rw [eval_charpoly, sub_neg_eq_add, charpoly_natDegree_eq_dim, Fintype.card_fin,
      ← Fin.sum_univ_eq_sum_range] at h
    rw [preliminarySample, h, Matrix.mulVec, dotProduct]
    refine sum_congr rfl fun k _ => ?_
    rw [show V i k = (i.val : ℚ) ^ k.val from vandermonde_apply _ _ _, mul_comm]
  have hu := isUnit_iff_ne_zero.mpr hv
  have hc := V.det_smul_inv_mulVec_eq_cramer (preliminarySample A₀) hu
  rw [← he, mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, one_mulVec] at hc
  change (V.updateCol j.castSucc (preliminarySample A₀)).det / V.det = c j.castSucc
  rw [div_eq_iff hv, ← cramer_apply, ← he, ← hc, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem preliminaryCoefficient_cast (A₀ : Matrix (Fin n) (Fin n) ℚ) (j : Fin n) :
    (preliminaryCoefficient A₀ j : ℝ) =
      (-(A₀.map (Rat.cast : ℚ → ℝ))).charpoly.coeff j.val := by
  have he : (-A₀).map (Rat.castHom ℝ) = -(A₀.map (Rat.cast : ℚ → ℝ)) :=
    Matrix.map_neg (Rat.castHom ℝ) (map_neg _) _
  rw [← he, Matrix.charpoly_map, Polynomial.coeff_map, preliminaryCoefficient_eq]
  rfl

/-- Check for the zero primal solution or the zero dual solution. -/
def preliminary (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (dual : Bool) : Bool :=
  if dual then decide (∀ j : Fin n, 0 ≤ preliminaryCoefficient A₀ j)
  else decide (∀ i : Fin m, b i = 0)

theorem preliminary_iff (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (dual : Bool)
    (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian) :
    preliminary A₀ b dual = true ↔
      (if dual then (A₀.map (Rat.cast : ℚ → ℝ)).PosSemidef else (fun i => (b i : ℝ)) = 0) := by
  cases dual with
  | false =>
    simp only [preliminary, Bool.false_eq_true, if_false, decide_eq_true_eq, funext_iff,
      Pi.zero_apply, Rat.cast_eq_zero]
  | true =>
    simp only [preliminary, if_true, decide_eq_true_eq, psd_iff_coeff h₀]
    exact forall_congr' fun j => by
      rw [← preliminaryCoefficient_cast, Rat.cast_nonneg]

end SmoothedSDP
