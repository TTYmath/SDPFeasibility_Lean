import SmoothedSDP.ExactData

/-! Symmetry and attainment for the exact feasibility pencils. -/
noncomputable section
namespace SmoothedSDP.Exact

open Matrix Sign
variable {n m : ℕ}

theorem border_symm {H : Matrix (Fin n) (Fin n) ℝ} (z : ℝ) (hH : H.IsHermitian) :
    (border z H).IsHermitian := by
  unfold IsHermitian
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [conjTranspose_apply, star_trivial, border, of_apply, Fin.cons_zero, Fin.cons_succ]
  exact (isHermitian_iff_isSymm.mp hH).apply _ _

theorem base_symm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (dual : Bool) (t : ℝ) : (base A dual t).IsHermitian := by
  apply border_symm
  split
  · exact hA.smul (star_trivial _)
  · exact isHermitian_zero

theorem rows_symm {X : InputTuple n m} (b : Fin m → ℝ) (hX : ∀ i, (X i).IsHermitian)
    (dual : Bool) (t : ℝ) (i : Fin m) : (rows b X dual t i).IsHermitian := by
  unfold rows
  split
  · exact border_symm _ (hX i)
  · exact border_symm _ ((hX i).sub (isHermitian_one.smul (star_trivial _)))

theorem unit_compact (m : ℕ) : IsCompact {x : Fin m → ℝ | ‖x‖ ≤ 1} := by
  simpa [Metric.closedBall] using isCompact_closedBall (0 : Fin m → ℝ) 1

theorem boxVal_max [NeZero n] {B : Matrix (Fin n) (Fin n) ℝ} {Y : InputTuple n m}
    (hB : B.IsHermitian) (hY : ∀ i, (Y i).IsHermitian) :
    IsGreatest {u : ℝ | ∃ x : Fin m → ℝ, ‖x‖ ≤ 1 ∧
      (B + pencil Y x - u • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef} (boxVal B Y) := by
  let hs (x : Fin m → ℝ) := hB.add (pencil_symm hY x)
  have hc := upper_leastEig hs (continuous_const.add (continuous_pencil Y))
  let K := {x : Fin m → ℝ | ‖x‖ ≤ 1}
  obtain ⟨x,hx,hm⟩ := (hc.upperSemicontinuousOn K).exists_isMaxOn ⟨0,by simp⟩ (unit_compact m)
  let L : Set ℝ := {u : ℝ | ∃ y : Fin m → ℝ, ‖y‖ ≤ 1 ∧
    (B + pencil Y y - u • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef}
  have he : IsGreatest L (leastEig (hs x)) := by
    refine ⟨⟨x,hx,(shift_iff (hs x) _).mpr le_rfl⟩,?_⟩
    rintro _ ⟨y,hy,hy'⟩
    exact ((shift_iff (hs y) _).mp hy').trans (hm hy)
  change IsGreatest L (sSup L)
  rw [he.csSup_eq]
  exact he

end SmoothedSDP.Exact
