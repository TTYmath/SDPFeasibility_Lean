import SmoothedSDP.DualCoeff
import SmoothedSDP.Encoded

/-!
# Exact systems on a realized rational tuple

The primal system has two linear inequalities per row. For the dual
system we can clear the denominators of the realized tuple itself.
Specializing the interpolation lemmas to zero added digits makes the
size parameter exactly the dense length of that tuple.
-/
noncomputable section
namespace SmoothedSDP
open Matrix Sign DualGrid

variable {n m : ℕ}
variable (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (X : RatTuple n m)

def primalSystem (s : Fin m × Bool) : Matrix (Fin n) (Fin n) ℚ × ℚ :=
  if s.2 then (X s.1, b s.1) else (-X s.1, -b s.1)

def linearPSD (F : (Fin m × Bool) → Matrix (Fin n) (Fin n) ℚ × ℚ) : Prop :=
  ∃ Y : Matrix (Fin n) (Fin n) ℝ, Y.PosSemidef ∧
    ∀ s, (((F s).1.map (Rat.cast : ℚ → ℝ)) * Y).trace ≤ ((F s).2 : ℝ)

theorem primal_system_iff :
    linearPSD (primalSystem b X) ↔ Primal (realTuple X) (fun i => (b i : ℝ)) := by
  have hneg (i) : (-X i).map (Rat.cast : ℚ → ℝ) = -(realTuple X i) := by
    ext j k
    simp [realTuple]
  constructor
  · rintro ⟨Y, hY, h⟩
    refine ⟨Y,hY,funext fun i => le_antisymm (h (i,true)) ?_⟩
    have hlo := h (i,false)
    simp only [primalSystem, Bool.false_eq_true, if_false, hneg, neg_mul, trace_neg,
      Rat.cast_neg, neg_le_neg_iff] at hlo
    exact hlo
  · rintro ⟨Y, hY, he⟩
    refine ⟨Y, hY, ?_⟩
    rintro ⟨i, t⟩
    have hi : (realTuple X i * Y).trace = (b i : ℝ) := congrFun he i
    cases t
    · simp only [primalSystem, Bool.false_eq_true, if_false, hneg, neg_mul, trace_neg,
        Rat.cast_neg, hi, le_refl]
    · exact hi.le

private def zeroDigits (n m : ℕ) : Perturbation n m 0 := fun _ _ => ⟨0, by decide⟩

def dualSystem : Fin n → MvPolynomial (Fin m) ℤ :=
  recoveredInt A₀ X (zeroDigits n m)

def polynomialFeasible (F : Fin n → MvPolynomial (Fin m) ℤ) : Prop :=
  ∃ x : Fin m → ℝ, ∀ j, 0 ≤ MvPolynomial.eval x
    (MvPolynomial.map (Int.castRingHom ℝ) (F j))

theorem dual_system_iff (hX : ∀ i, (realTuple X i).IsHermitian)
    (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian) :
    polynomialFeasible (dualSystem A₀ X) ↔
      Dual (realTuple X) (A₀.map (Rat.cast : ℚ → ℝ)) := by
  have he : perturbedRat X (zeroDigits n m) = X := by
    funext i
    ext j k
    simp [perturbedRat, zeroDigits]
  have h := dual_iff_integer A₀ X (zeroDigits n m) hX h₀
  rw [← cast_perturbedRat, he] at h
  exact h.symm

theorem dual_system_size [NeZero n] [NeZero m] :
    let M := denseSize A₀ b X
    ∀ j, (dualSystem A₀ X j).totalDegree ≤ n - j.val ∧
      ∀ a, (MvPolynomial.coeff a (dualSystem A₀ X j)).natAbs.size ≤
        M ^ 4 + 2 * M ^ 3 + 8 * M ^ 2 + 4 * M + 1 := by
  intro M j
  refine ⟨recoveredInt_degree _ _ _ _, fun a => recoveredInt_size_input A₀ b X
    (NeZero.pos n) (NeZero.pos m) ?_ (zeroDigits n m) j a⟩
  simp [gridSize, M]

end SmoothedSDP
