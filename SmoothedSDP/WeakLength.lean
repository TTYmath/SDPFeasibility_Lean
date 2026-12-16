import SmoothedSDP.WeakReduce

/-!
# Binary lengths of weak face estimates

The objective is a single diagonal entry. Only the size of the selected
entry in the solver output and the size of the common offset enter this
bound on the translated estimate.
-/

namespace SmoothedSDP.Weak

open Matrix Finset Uniform

def Lout (h : ℕ) := Lweak h + 6

variable {I J : Type} [Fintype J] [DecidableEq J]

theorem Slice.estimate_unit {S : Slice I J} {o : J} (ho : S.objective = unit o o)
    (D : ℚ) (Y : Matrix J J ℚ) :
    S.estimate D Y = 2 * D - Y o o := by
  simp [Slice.estimate, ho, Matrix.trace, Matrix.mul_apply, unit, ite_mul, ite_and, sum_ite_irrel]

namespace Oracle

variable {h n m M : ℕ} (O : Oracle h)

theorem estimate_length [Fintype I] [DecidableEq I] [Nonempty I] [Nonempty J]
    [Code I] [Code J] [ShortKeys I] [ShortKeys J]
    {S : Slice I J} {D : ℚ} {o : J} {k : ℕ} (hM : 2 ≤ M)
    (hD : BoundedRational (3 * M + 2) (D : ℝ)) (ho : S.objective = unit o o) (hv : S.Valid)
    (hc : S.bits + O.cost S k ≤ (M + k) ^ Lweak h) :
    ratBinarySize (S.estimate D (O.solve S k)) ≤ (M + k) ^ Lout h := by
  rw [Slice.estimate_unit ho]
  have hY : ratBinarySize (O.solve S k o o) ≤ (M + k) ^ Lweak h :=
    (O.output S k hv o o).trans ((Nat.le_add_left _ _).trans hc)
  have hr : BoundedRational (1 + (3 * M + 2) + (M + k) ^ Lweak h + 1)
      ((2 * D - O.solve S k o o : ℚ) : ℝ) := by
    push_cast
    exact (BoundedRational.two.mul hD).sub (BoundedRational.of_size hY)
  have hle : M ≤ (M + k) ^ Lweak h :=
    (Nat.le_add_right _ _).trans (Nat.le_self_pow (by unfold Lweak; omega) _)
  refine hr.bits.trans ?_
  rw [Lout, pow_add]
  exact le_trans (b := (M + k) ^ Lweak h * 2 ^ 6) (by omega)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

variable [NeZero n] [NeZero m]
  (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (X : Fin m → Matrix (Fin n) (Fin n) ℚ)
  (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian)
  (hX : ∀ i, ((X i).map (Rat.cast : ℚ → ℝ)).IsHermitian)
  (hs : denseSize A₀ b X ≤ M)
include h₀ hX hs

theorem primal_length (f : PrimalFace m) (k : ℕ) :
    ratBinarySize (O.primalEst A₀ b X f k) ≤ (M + k) ^ Lout h := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hv := (primalSlice_geometry A₀ b X h₀ hX f).1
  exact O.estimate_length (o := Sum.inr (some (f.1, true))) (k := k)
    (dense_bounds A₀ b X hn hm hs).1 (faceD_bounded A₀ b X hn hm hs) rfl hv
    ((O.primal A₀ b X h₀ hX f k).2.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hs k) _))

theorem dual_length (f : DualFace m) (k : ℕ) :
    ratBinarySize (O.dualEst A₀ b X f k) ≤ (M + k) ^ Lout h := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hv := (dualSlice_geometry A₀ b X h₀ hX f).1
  exact O.estimate_length (o := Sum.inr (dualSlot f, true)) (k := k)
    (dense_bounds A₀ b X hn hm hs).1 (faceD_bounded A₀ b X hn hm hs) rfl hv
    ((O.dual A₀ b X h₀ hX f k).2.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hs k) _))

end Oracle

end SmoothedSDP.Weak
