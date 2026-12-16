import SmoothedSDP.WeakFaces
import SmoothedSDP.SlackCost

/-!
# Weak optimization on each rational face

The only oracle call has an explicit rational input. The proof of its
accuracy uses the two relative Frobenius bounds and the equality plane.
-/

namespace SmoothedSDP.Weak.Oracle

variable {h n m : ℕ} [NeZero n] [NeZero m] (O : Oracle h)
  (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (X : Fin m → Matrix (Fin n) (Fin n) ℚ)
  (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian)
  (hX : ∀ i, ((X i).map (Rat.cast : ℚ → ℝ)).IsHermitian)

include h₀ hX

theorem primal (f : PrimalFace m) (k : ℕ) :
    ApproxMax (primalSlackValues A₀ b X f) (O.primalEst A₀ b X f k) ((2 : ℝ)^k)⁻¹ ∧
    O.primalCost A₀ b X f k ≤ (denseSize A₀ b X + k) ^ Lweak h := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  obtain ⟨hv, hV, hx⟩ := primalSlice_geometry A₀ b X h₀ hX f
  refine ⟨(O.correct _ k hv).approx hV hx, ?_⟩
  refine le_trans ?_ (primalSlice_charge A₀ b X hn hm le_rfl f h k)
  exact Nat.add_le_add_left (O.bound _ k hv) _

theorem dual (f : DualFace m) (k : ℕ) :
    ApproxMax (dualSlackValues A₀ b X f) (O.dualEst A₀ b X f k) ((2 : ℝ)^k)⁻¹ ∧
    O.dualCost A₀ b X f k ≤ (denseSize A₀ b X + k) ^ Lweak h := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  obtain ⟨hv, hV, hx⟩ := dualSlice_geometry A₀ b X h₀ hX f
  refine ⟨(O.correct _ k hv).approx hV hx, ?_⟩
  refine le_trans ?_ (dualSlice_charge A₀ b X hn hm le_rfl f h k)
  exact Nat.add_le_add_left (O.bound _ k hv) _

end SmoothedSDP.Weak.Oracle
