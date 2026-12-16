import SmoothedSDP.WeakRational

/-!
# Casting the rational slack data to the real face maps
-/

namespace SmoothedSDP
open Matrix

namespace Weak

variable {ι J : Type} [DecidableEq ι]

theorem directions_cast (Fq : (ι → ℚ) → Matrix J J ℚ)
    (F : EuclideanSpace ℝ ι → Matrix J J ℝ)
    (hF : ∀ u, (Fq u).map (Rat.cast : ℚ → ℝ) = F (WithLp.toLp 2 (fun i => (u i : ℝ))))
    (i : ι) :
    (directions Fq i).map (Rat.cast : ℚ → ℝ) = F (WithLp.toLp 2 (Pi.single i 1)) - F 0 := by
  have hs : (fun j => ((Pi.single i 1 : ι → ℚ) j : ℝ)) = (Pi.single i 1 : ι → ℝ) := by
    ext j; simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  have hz : WithLp.toLp 2 (fun j => ((0 : ι → ℚ) j : ℝ)) = (0 : EuclideanSpace ℝ ι) := by
    ext; simp
  rw [← hs, ← hz, ← hF, ← hF]
  ext; simp [directions]

end Weak

variable {n m : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
  (X : Fin m → Matrix (Fin n) (Fin n) ℚ)

theorem primalCenterRat_cast (f : PrimalFace m) :
    WithLp.toLp 2 (fun i => (primalCenterRat A₀ b X f i : ℝ)) = primalCenter (faceD A₀ b X) f := by
  ext i
  simp [primalCenterRat, primalCenter, faceCenter, apply_ite (Rat.cast : ℚ → ℝ)]

theorem dualCenterRat_cast (f : DualFace m) :
    WithLp.toLp 2 (fun i => (dualCenterRat A₀ b X f i : ℝ)) = dualCenter (faceD A₀ b X) f := by
  ext i
  cases i <;> simp [dualCenterRat, dualCenter, faceCenter, apply_ite (Rat.cast : ℚ → ℝ)]

theorem primalSlackRat_cast (f : PrimalFace m) (u : Fin m → ℚ) :
    (primalSlackRat A₀ b X f u).map (Rat.cast : ℚ → ℝ) =
      primalSlack (fun i => (X i).map (Rat.cast : ℚ → ℝ)) (fun i => (b i : ℝ))
        (faceD A₀ b X) f (WithLp.toLp 2 (fun i => (u i : ℝ))) := by
  ext (i | i) (j | j)
  · simp only [primalSlackRat, primalSlack, primalFacePoint, Sign.pencil, Matrix.sum_apply,
      fromBlocks_apply₁₁, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      Matrix.one_apply, Rat.cast_sum, Rat.cast_sub, Rat.cast_mul, Rat.cast_neg, Rat.cast_one,
      Rat.cast_zero, apply_ite (Rat.cast : ℚ → ℝ)]
  · simp [primalSlackRat, primalSlack]
  · simp [primalSlackRat, primalSlack]
  · by_cases h : i = j
    · subst j
      cases i with
      | none =>
        simp [primalSlackRat, primalSlack, primalScalars, primalFacePoint, dotProduct, Rat.cast_sum,
          apply_ite (Rat.cast : ℚ → ℝ)]
      | some i =>
        by_cases hi : i.1 = f.1 <;>
          simp [primalSlackRat, primalSlack, primalScalars, faceBoxSlack, primalIntervals, hi,
            apply_ite (Rat.cast : ℚ → ℝ)]
    · simp [primalSlackRat, primalSlack, h]

theorem dualSlackRat_cast (f : DualFace m) (u : Option (Fin m) → ℚ) :
    (dualSlackRat A₀ b X f u).map (Rat.cast : ℚ → ℝ) =
      dualSlack (fun i => (X i).map (Rat.cast : ℚ → ℝ)) (A₀.map (Rat.cast : ℚ → ℝ))
        (faceD A₀ b X) f (WithLp.toLp 2 (fun i => (u i : ℝ))) := by
  ext (i | i) (j | j)
  · cases f <;> simp only [dualSlackRat, dualSlack, dualFacePoint, Sign.pencil, Matrix.sum_apply,
      fromBlocks_apply₁₁, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      smul_eq_mul, Matrix.one_apply, Rat.cast_sum, Rat.cast_sub, Rat.cast_mul, Rat.cast_neg,
      Rat.cast_one, Rat.cast_zero, Rat.cast_add, apply_ite (Rat.cast : ℚ → ℝ)]
  · simp [dualSlackRat, dualSlack]
  · simp [dualSlackRat, dualSlack]
  · by_cases h : i = j
    · subst j
      rcases i with ⟨i, b'⟩
      by_cases hi : i = dualSlot f
      · simp [dualSlackRat, dualSlack, faceBoxSlack, dualIntervals, hi,
          apply_ite (Rat.cast : ℚ → ℝ)]
      · cases i <;> simp [dualSlackRat, dualSlack, faceBoxSlack, dualIntervals, hi,
          apply_ite (Rat.cast : ℚ → ℝ)]
    · simp [dualSlackRat, dualSlack, h]

end SmoothedSDP
