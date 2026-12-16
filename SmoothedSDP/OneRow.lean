import SmoothedSDP.QuickCheck

/-!
# One primal equality

A strictly negative trace against the constraint matrix can be rescaled to
any negative target. Reversing both signs handles the positive targets.
-/

namespace SmoothedSDP
open Matrix Sign

variable {n : ℕ}

private theorem oneRow_negative (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : (A.map (Rat.cast : ℚ → ℝ)).IsHermitian) {c : ℝ} (hc : c < 0) :
    Primal (fun _ : Fin 1 => A.map (Rat.cast : ℚ → ℝ)) (fun _ => c) ↔
      ¬ (A.map (Rat.cast : ℚ → ℝ)).PosSemidef := by
  constructor
  · rintro ⟨Y, hY, he⟩ hp
    exact hc.not_ge ((congrFun he 0) ▸ trace_product_nonneg hp hY)
  · intro h
    obtain ⟨Y, hY, hy⟩ := (PK.negative_iff A hA).mpr h
    let t := (A.map (Rat.cast : ℚ → ℝ) * Y).trace
    have ht : t < 0 := by
      have hu := hy (0, false)
      simp only [PK.negative, Rat.cast_neg, Rat.cast_one] at hu
      exact hu.trans_lt (by norm_num)
    refine ⟨(c / t) • Y, hY.smul (div_nonneg_of_nonpos hc.le ht.le), ?_⟩
    funext i
    rw [constraints, Matrix.mul_smul, trace_smul, smul_eq_mul]
    exact div_mul_cancel₀ c ht.ne

theorem oneRow_iff (A : Matrix (Fin n) (Fin n) ℚ) (b : ℚ)
    (hA : (A.map (Rat.cast : ℚ → ℝ)).IsHermitian) :
    Sign.Primal (fun _ : Fin 1 => A.map (Rat.cast : ℚ → ℝ)) (fun _ => (b : ℝ)) ↔
      (if b < 0 then ¬ (A.map (Rat.cast : ℚ → ℝ)).PosSemidef
       else if 0 < b then ¬ ((-A).map (Rat.cast : ℚ → ℝ)).PosSemidef else True) := by
  split
  · next hb => exact oneRow_negative A hA (by exact_mod_cast hb)
  next hn =>
    split
    · next hp =>
      have he : (-A).map (Rat.cast : ℚ → ℝ) = -(A.map (Rat.cast : ℚ → ℝ)) :=
        Matrix.map_neg (Rat.castHom ℝ) (map_neg _) _
      have hs : ((-A).map (Rat.cast : ℚ → ℝ)).IsHermitian := he.symm ▸ hA.neg
      rw [← oneRow_negative (-A) hs (neg_neg_of_pos (by exact_mod_cast hp : 0 < (b : ℝ)))]
      simp only [Primal, constraints, he, Matrix.neg_mul, trace_neg, funext_iff, neg_inj]
    · next hp =>
      have hb := le_antisymm (not_lt.mp hp) (not_lt.mp hn)
      rw [hb, iff_true]
      exact ⟨0, PosSemidef.zero, by simp [constraints, funext_iff]⟩

end SmoothedSDP
