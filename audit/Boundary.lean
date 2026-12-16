import Coverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A boundary test for exact feasibility

The pencil with rows (0,1) and (1,x) is infeasible, but changing the
top-left entry to any positive real number makes it feasible.
-/
namespace Fidelity.Boundary
open Fidelity

def offset : Square 2 := Matrix.of fun i j => if i = j then 0 else 1

def coefficient : Fin 1 → Square 2 :=
  fun _ => Matrix.of fun i j => if i = 1 ∧ j = 1 then 1 else 0

theorem infeasible : ¬ dual offset coefficient := by
  rintro ⟨x, _, hx⟩
  have h := hx (fun j => if j = 0 then -(x 0 + 1) / 2 else 1)
  norm_num [Fin.sum_univ_two, offset, coefficient] at h
  linarith

theorem arbitrarily_close (δ : ℝ) (hd : 0 < δ) :
    ∃ x : Fin 1 → ℝ, psd (fun j k => (offset j k : ℝ) +
      (∑ i, x i * (coefficient i j k : ℝ)) + if j = 0 ∧ k = 0 then δ else 0) := by
  refine ⟨fun _ => 1 / δ, ?_, ?_⟩
  · intro j k
    simp only [offset, coefficient, Matrix.of_apply, eq_comm (a := j) (b := k),
      and_comm (a := j = 1) (b := k = 1), and_comm (a := j = 0) (b := k = 0)]
  · intro z
    norm_num [Fin.sum_univ_two, offset, coefficient]
    convert div_nonneg (sq_nonneg (δ * z 0 + z 1)) hd.le using 1
    · rfl
    · field_simp

/-- The device guaranteed by the theorem must actually return false. -/
theorem forced_rejection (h : Manuscript) :
    ∃ (D : Device) (t : ℕ), 0 < t ∧
      First D (code offset (fun _ => 0) coefficient) t false ∧
      ∀ (A₀ : Square 2) (b : Fin 1 → ℚ) (A : Fin 1 → Square 2),
        symmetric A₀ → (∀ i, symmetric (A i)) → answers D (code A₀ b A) (dual A₀ A) := by
  obtain ⟨_, D, hD⟩ := every_input h
  have g := hD 2 1 le_rfl le_rfl (by decide)
  have hs : symmetric offset := by
    intro j k
    simp [offset, eq_comm]
  have ha : ∀ i, symmetric (coefficient i) := by
    intro i j k
    simp [coefficient, and_comm]
  obtain ⟨t, r, ht, hr, hq⟩ := (g offset (fun _ => 0) coefficient hs ha).2
  have hf : r = false := by
    cases r
    · rfl
    · exact False.elim (infeasible (hq.mp rfl))
  subst r
  exact ⟨D, t, ht, hr, fun A₀ b A h₀ hA => (g A₀ b A h₀ hA).2⟩

end Fidelity.Boundary
