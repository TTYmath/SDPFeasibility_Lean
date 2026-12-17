import Statement
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/-!
# Checks against vacuity

A data set can occur on a grid with arbitrarily large allowed precision.
The probability of the all-zero draw may be small, but correctness is
pointwise. The two decisions can independently take either value.
-/
namespace Fidelity
variable {n m ℓ : ℕ}

theorem First.positive {D : Device} {x t r} (h : First D x t r) : 0 < t := by
  cases t with
  | zero => cases (show none = some r from h.1)
  | succ t => exact Nat.succ_pos _

theorem First.unique {D : Device} {x t r t' r'}
    (h : First D x t r) (h' : First D x t' r') : t = t' ∧ r = r' := by
  rcases lt_trichotomy t t' with he | he | he
  · cases ((h'.2 t he).symm.trans h.1)
  · subst t'
    exact ⟨rfl, Option.some.inj (h.1.symm.trans h'.1)⟩
  · cases ((h.2 t' he).symm.trans h'.1)

/-- The constant zero perturbation is allowed even at very large precision. -/
def zeroDraw (n m ℓ : ℕ) : Draw n m ℓ :=
  fun _ => ⟨0, Nat.pow_pos (by decide)⟩

theorem unchanged (A : Fin m → Square n) (ℓ : ℕ) :
    realized A (zeroDraw n m ℓ) = A := by
  funext i
  ext j k
  simp [realized, zeroDraw]

def answers (D : Device) (x : List Bool) (Q : Prop) : Prop :=
  ∃ t r, 0 < t ∧ First D x t r ∧ (r = true ↔ Q)

theorem at_zero {D : Device} {c C : ℝ} {p : ℕ} {A₀ : Square n} {b : Fin m → ℚ}
    {A : Fin m → Square n} {Q : (Fin m → Square n) → Prop}
    (h : guarantee D c C p ℓ A₀ b A Q) : answers D (code A₀ b A) (Q A) := by
  obtain ⟨t, ht, _⟩ := h
  obtain ⟨r, hr, hq⟩ := ht (zeroDraw n m ℓ)
  rw [unchanged] at hr hq
  exact ⟨_, r, hr.positive, hr, hq⟩

/-- The same devices decide every admissible ordinary rational instance.
This statement makes no worst-case polynomial-time assertion. -/
theorem every_input (h : Manuscript) :
    ∃ P D : Device, ∀ (n m : ℕ), 2 ≤ n → 1 ≤ m → m < n * (n+1) / 2 →
      ∀ (A₀ : Square n) (b : Fin m → ℚ) (A : Fin m → Square n),
        symmetric A₀ → (∀ i, symmetric (A i)) →
        answers P (code A₀ b A) (primal b A) ∧ answers D (code A₀ b A) (dual A₀ A) := by
  obtain ⟨P, D, _, C, _, _, _, hPD⟩ := h
  refine ⟨P, D, ?_⟩
  intro n m hn hm hd A₀ b A h₀ hA
  obtain ⟨ℓ, hl⟩ := exists_nat_gt (C * (Real.log n / Real.log 2))
  obtain ⟨hp, hd⟩ := hPD n m ℓ hn hm hd hl.le A₀ b A h₀ hA
  exact ⟨at_zero hp, at_zero hd⟩

/-- With n=2, m=1 and the coefficient matrix zero, take b either
zero or one, and the constant matrix either zero or all minus ones. -/
theorem four_answers (a d : Bool) :
    ∃ (A₀ : Square 2) (b : Fin 1 → ℚ) (A : Fin 1 → Square 2),
      symmetric A₀ ∧ (∀ i, symmetric (A i)) ∧
      (primal b A ↔ a = true) ∧ (dual A₀ A ↔ d = true) := by
  refine ⟨Matrix.of (fun _ _ => if d then 0 else -1), fun _ => if a then 0 else 1,
          fun _ => Matrix.of (fun _ _ => 0), fun _ _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
  · cases a
    · constructor
      · rintro ⟨X, _, he⟩
        have := he 0
        norm_num at this
      · simp
    · exact iff_of_true ⟨fun _ _ => 0, by simp [psd], by simp⟩ rfl
  · cases d
    · constructor
      · rintro ⟨x, _, h⟩
        have := h (fun _ => 1)
        norm_num [Fin.sum_univ_two] at this
      · simp
    · exact iff_of_true ⟨fun _ => 0, by simp [psd]⟩ rfl

end Fidelity
