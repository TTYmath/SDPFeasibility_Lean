import SmoothedSDP.SlackWorkEntries

/-!
# Rational formulas for all fields of a face slice

Each output scalar is computed independently. Thus even repeated evaluations
of a slack entry and of the input maximum are counted in this budget.
-/

namespace SmoothedSDP.Weak
open Matrix Finset

variable {n m : ℕ} {ι I J : Type}

def fieldOps (n m : ℕ) := (3 * evalOps n m + 10) * (m + 1) + 10 * evalOps n m + 20

def Emits (S : Data n m → Slice I J) : Prop :=
  (∀ i j, Program (fieldOps n m) (fun d => (S d).center i j)) ∧
  (∀ k i j, Program (fieldOps n m) (fun d => (S d).lhs k i j)) ∧
  (∀ k, Program (fieldOps n m) (fun d => (S d).rhs k)) ∧
  (∀ i j, Program (fieldOps n m) (fun d => (S d).objective i j)) ∧
  Program (fieldOps n m) (fun d => (S d).inner) ∧
  Program (fieldOps n m) (fun d => (S d).outer) ∧
  Program (fieldOps n m) (fun d : Data n m => 2 * faceD d.A d.b d.X)

variable [DecidableEq ι] [DecidableEq J] [Fintype ι]

private theorem unit_program (a b i j : J) :
    Program 1 (fun _ : Data n m => unit a b i j) := by
  by_cases h : i = a ∧ j = b
  · simp only [unit, Matrix.of_apply, if_pos h]; exact .one
  · simp only [unit, Matrix.of_apply, if_neg h]; exact .zero

theorem makeSlice_emits (F : Data n m → (ι → ℚ) → Matrix J J ℚ)
    (lower : ι → J) (c : Data n m → ι → ℚ) (o : J)
    (hι : Fintype.card ι ≤ m + 1)
    (hc : ∀ i, Program (scaleOps n m) (fun d => c d i))
    (hF : ∀ u : Data n m → ι → ℚ, (∀ i, Program (scaleOps n m) (fun d => u d i)) →
      ∀ i j, Program (evalOps n m) (fun d => F d (u d) i j)) :
    Emits (fun d => makeSlice (F d) lower (c d) o (faceD d.A d.b d.X)) := by
  have hs : 1 ≤ scaleOps n m := by unfold scaleOps; omega
  have he : scaleOps n m ≤ evalOps n m := by unfold evalOps; omega
  have hz := hF (fun _ => 0) (fun _ => Program.zero.mono hs)
  have hd (l : ι) (i j : J) : Program (evalOps n m + evalOps n m + 1)
      (fun d => directions (F d) l i j) := by
    refine (hF (fun _ => Pi.single l 1) ?_ i j).sub (hz i j)
    intro k
    by_cases h : k = l
    · simp only [Pi.single_apply, if_pos h]; exact Program.one.mono hs
    · simp only [Pi.single_apply, if_neg h]; exact Program.zero.mono hs
  refine ⟨fun i j => (hF c hc i j).mono (by unfold fieldOps; omega),
    ?_, ?_, fun i j => (unit_program o o i j).mono (by unfold fieldOps; omega), ?_, ?_, ?_⟩
  · intro k i j
    simp only [makeSlice, equation, symmetricUnit, Matrix.sub_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    have h₁ := Program.half.mul ((unit_program (n := n) (m := m) k.1 k.2 i j).add
      (unit_program k.2 k.1 i j))
    have h₂ := Program.sum fun l => (hd l k.1 k.2).mul (unit_program (lower l) (lower l) i j)
    exact (h₁.sub h₂).mono (by
      unfold fieldOps
      have := Nat.mul_le_mul (by omega :
        evalOps n m + evalOps n m + 1 + 1 + 1 + 1 ≤ 3 * evalOps n m + 10) hι
      omega)
  · intro k
    have h := Program.sum fun l => (hz (lower l) (lower l)).mul (hd l k.1 k.2)
    exact ((hz k.1 k.2).sub h).mono (by
      unfold fieldOps
      have := Nat.mul_le_mul (by omega :
        evalOps n m + (evalOps n m + evalOps n m + 1) + 1 + 1 ≤ 3 * evalOps n m + 10) hι
      omega)
  · have h : Program 1 (fun _ : Data n m => 1 / 4) :=
      .lit _ (by push_cast; exact BoundedRational.quarter.mono (by omega))
    exact h.mono (by unfold fieldOps; omega)
  · have h : Program 1 (fun _ : Data n m => 5) :=
      .lit _ (by push_cast; exact BoundedRational.five.mono (by omega))
    have hd' := scale_program n m
    simp only [makeSlice, pow_succ, pow_zero, one_mul]
    exact (h.mul ((hd'.mul hd').mul hd')).mono (by unfold fieldOps; omega)
  · exact (Program.two.mul (scale_program n m)).mono (by unfold fieldOps; omega)

theorem primal_emits (n : ℕ) (f : PrimalFace m) :
    Emits (fun d : Data n m => primalSlice d.A d.b d.X f) := by
  refine makeSlice_emits (fun d : Data n m => primalSlackRat d.A d.b d.X f)
    (fun i => Sum.inr (some (i, false))) (fun d => primalCenterRat d.A d.b d.X f)
    (Sum.inr (some (f.1, true))) (by simp) ?_ (primal_program f)
  intro i
  by_cases hi : i = f.1
  · simp only [primalCenterRat, if_pos hi]; exact center_program _ _
  · simp only [primalCenterRat, if_neg hi]
    exact Program.zero.mono (by unfold scaleOps; omega)

theorem dual_emits (n : ℕ) (f : DualFace m) :
    Emits (fun d : Data n m => dualSlice d.A d.b d.X f) := by
  refine makeSlice_emits (fun d : Data n m => dualSlackRat d.A d.b d.X f)
    (fun i => Sum.inr (i, false)) (fun d => dualCenterRat d.A d.b d.X f)
    (Sum.inr (dualSlot f, true)) (by simp) ?_ (dual_program f)
  intro i
  by_cases hi : i = dualSlot f
  · simp only [dualCenterRat, if_pos hi]; exact center_program _ _
  · simp only [dualCenterRat, if_neg hi]
    cases i
    · exact Program.half.mono (by unfold scaleOps; omega)
    · exact Program.zero.mono (by unfold scaleOps; omega)

end SmoothedSDP.Weak
