import SmoothedSDP.SlackCost

/-!
# A uniform rational arithmetic model for the face reduction

A derivation specifies a formula for an output scalar for **all** data
of given dimensions. Its budget counts reads, constants and arithmetic
or comparison operations. Bounds may be padded. Sum and maximum scans
are derived rules, so a scan pays for every step.
-/

namespace SmoothedSDP.Weak

open Finset

structure Data (n m : ℕ) where
  A : Matrix (Fin n) (Fin n) ℚ
  b : Fin m → ℚ
  X : Fin m → Matrix (Fin n) (Fin n) ℚ

variable {n m : ℕ}

/-- Formulas in the entries of the realized input. Constants are independent
of all rational data, and include only small literals and dimension indices. -/
inductive Program : ℕ → (Data n m → ℚ) → Prop where
  | a (i j : Fin n) : Program 1 (fun d => d.A i j)
  | b (i : Fin m) : Program 1 (fun d => d.b i)
  | x (l : Fin m) (i j : Fin n) : Program 1 (fun d => d.X l i j)
  | lit (z : ℚ) (hz : BoundedRational (n + m + 3) (z : ℝ)) : Program 1 (fun _ => z)
  | neg {f t} : Program t f → Program (t + 1) (fun d => -f d)
  | abs {f t} : Program t f → Program (t + 1) (fun d => |f d|)
  | add {f g t u} : Program t f → Program u g → Program (t + u + 1) (fun d => f d + g d)
  | sub {f g t u} : Program t f → Program u g → Program (t + u + 1) (fun d => f d - g d)
  | mul {f g t u} : Program t f → Program u g → Program (t + u + 1) (fun d => f d * g d)
  | max {f g t u} : Program t f → Program u g → Program (t + u + 1) (fun d => max (f d) (g d))
  | mono {f t u} : Program t f → t ≤ u → Program u f

namespace Program

variable {M t : ℕ} {f : Data n m → ℚ}

/-- The same bound applies to any intermediate expression by applying the
lemma to that subderivation. No reduction of fractions is needed here. -/
theorem bounded (h : Program t f) (d : Data n m) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hs : denseSize d.A d.b d.X ≤ M) :
    BoundedRational ((2 * M + 4) * t) (f d : ℝ) := by
  obtain ⟨_, hn', hm', hA, hX, hb⟩ := dense_bounds d.A d.b d.X hn hm hs
  induction h with
  | a i j => exact (hA i j).mono (by omega)
  | b i => exact (hb i).mono (by omega)
  | x l i j => exact (hX l i j).mono (by omega)
  | lit z hz => exact hz.mono (by omega)
  | neg h ih => rw [Rat.cast_neg]; exact ih.neg.mono (by rw [Nat.mul_succ]; omega)
  | @abs f t h ih =>
    rw [Rat.cast_abs]
    rcases le_total 0 (f d : ℝ) with hpos | hneg
    · rw [abs_of_nonneg hpos]; exact ih.mono (by rw [Nat.mul_succ]; omega)
    · rw [abs_of_nonpos hneg]; exact ih.neg.mono (by rw [Nat.mul_succ]; omega)
  | add h k ih ik =>
    rw [Rat.cast_add]; exact (ih.add ik).mono (by rw [Nat.mul_succ, Nat.mul_add]; omega)
  | sub h k ih ik =>
    rw [Rat.cast_sub]; exact (ih.sub ik).mono (by rw [Nat.mul_succ, Nat.mul_add]; omega)
  | mul h k ih ik =>
    rw [Rat.cast_mul]; exact (ih.mul ik).mono (by rw [Nat.mul_succ, Nat.mul_add]; omega)
  | @max f g t u h k ih ik =>
    dsimp only
    rcases le_total (f d) (g d) with hl | hl
    · rw [max_eq_right hl]; exact ik.mono (Nat.mul_le_mul_left _ (by omega))
    · rw [max_eq_left hl]; exact ih.mono (Nat.mul_le_mul_left _ (by omega))
  | mono h hle ih => exact ih.mono (Nat.mul_le_mul_left _ hle)

theorem zero : Program 1 (fun _ : Data n m => 0) :=
  .lit _ (by rw [Rat.cast_zero]; exact .zero _)

theorem one : Program 1 (fun _ : Data n m => 1) :=
  .lit _ (by rw [Rat.cast_one]; exact .one _)

theorem half : Program 1 (fun _ : Data n m => 1 / 2) :=
  .lit _ (by push_cast; exact BoundedRational.half.mono (by omega))

theorem two : Program 1 (fun _ : Data n m => 2) :=
  .lit _ (by push_cast; exact BoundedRational.two.mono (by omega))

theorem sum {ι : Type} [Fintype ι] {g : ι → Data n m → ℚ} (hg : ∀ i, Program t (g i)) :
    Program ((t + 1) * Fintype.card ι + 1) (fun d => ∑ i, g i d) := by
  classical
  suffices ∀ s : Finset ι, Program ((t + 1) * s.card + 1) (fun d => ∑ i ∈ s, g i d) by
    simpa only [card_univ] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (zero (n := n) (m := m))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, card_insert_of_notMem hi, Nat.mul_succ]
    exact ((hg i).add ih).mono (by omega)

theorem scan {ι : Type} [Fintype ι] {g : ι → Data n m → ℚ} (hg : ∀ i, Program t (g i)) :
    Program ((t + 1) * Fintype.card ι + 1) (fun d =>
      (insert (1 : ℚ) (univ.image fun i => g i d)).max' ⟨1, mem_insert_self _ _⟩) := by
  classical
  suffices ∀ s : Finset ι, Program ((t + 1) * s.card + 1) (fun d =>
      (insert (1 : ℚ) (s.image fun i => g i d)).max' ⟨1, mem_insert_self _ _⟩) by
    simpa only [card_univ] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (one (n := n) (m := m))
  | @insert i s hi ih =>
    have he (d : Data n m) :
        (insert (1 : ℚ) ((insert i s).image fun l => g l d)).max' ⟨1, mem_insert_self _ _⟩ =
          Max.max (g i d)
            ((insert (1 : ℚ) (s.image fun l => g l d)).max' ⟨1, mem_insert_self _ _⟩) := by
      simp only [image_insert, insert_comm (1 : ℚ) (g i d)]
      exact max'_insert _ _ _
    simp only [he, card_insert_of_notMem hi, Nat.mul_succ]
    exact ((hg i).max ih).mono (by omega)

end Program
end SmoothedSDP.Weak
