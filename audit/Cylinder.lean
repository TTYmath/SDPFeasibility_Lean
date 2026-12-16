import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# Uniformity of a finite grid

For any subset of distinct coordinates, every assignment to those coordinates
has the same probability under normalized counting on the full product.
-/
namespace Fidelity

variable {I : Type*} [Fintype I] [DecidableEq I] {W : ℕ}

/-- Restriction to the free coordinates is a bijection. -/
def freeCoordinates (S : Finset I) (v : I → Fin W) :
    {u : I → Fin W // ∀ i ∈ S, u i = v i} ≃ ({i : I // i ∉ S} → Fin W) where
  toFun u i := u.val i.val
  invFun f := ⟨fun i => if hi : i ∈ S then v i else f ⟨i, hi⟩, by
    intro i hi
    exact dif_pos hi⟩
  left_inv u := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · exact (dif_pos hi).trans (u.property i hi).symm
    · exact dif_neg hi
  right_inv f := by
    funext i
    exact dif_neg i.property

/-- Exact number of ways to complete any partial assignment. -/
theorem cylinder_card (S : Finset I) (v : I → Fin W) :
    Fintype.card {u : I → Fin W // ∀ i ∈ S, u i = v i} =
      W ^ (Fintype.card I - S.card) := by
  rw [Fintype.card_congr (freeCoordinates S v), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_subtype_compl (fun i => i ∈ S), Fintype.card_coe]

/-- The joint probability is the product of the individual probabilities. -/
theorem cylinder_probability (S : Finset I) (v : I → Fin W) (hW : 0 < W) :
    (Fintype.card {u : I → Fin W // ∀ i ∈ S, u i = v i} : ℝ) /
      (Fintype.card (I → Fin W) : ℝ) = 1 / (W : ℝ) ^ S.card := by
  rw [cylinder_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow]
  rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add,
    Nat.sub_add_cancel (Finset.card_le_univ S)]

end Fidelity
