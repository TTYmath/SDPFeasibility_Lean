import Statement
import Cylinder
import Mathlib.Data.Sym.Card
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.Tactic.Positivity

/-!
# Check the sample space, denominator, symmetry and independence

The audit uses explicit upper-triangular pairs. The target of the
bijection on draws is the product type in the project theorem.
-/
namespace Fidelity
variable {n m ℓ : ℕ}

abbrev UnorderedDraw (n m ℓ : ℕ) := Fin m → Sym2 (Fin n) → Fin (2 ^ ℓ)

def relabel (n m ℓ : ℕ) : Draw n m ℓ ≃ UnorderedDraw n m ℓ where
  toFun u i jk := u (i, Sym2.sortEquiv jk)
  invFun v ijk := v ijk.1 (Sym2.sortEquiv.symm ijk.2)
  left_inv u := by funext z; simp only [Equiv.apply_symm_apply]
  right_inv v := by funext i jk; simp only [Equiv.symm_apply_apply]

theorem same_digit (u : Draw n m ℓ) (i : Fin m) (j k : Fin n) :
    relabel n m ℓ u i s(j,k) = u (i, ordered j k) := by
  change u (i, Sym2.sortEquiv s(j,k)) = _
  have h : Sym2.sortEquiv s(j,k) = ordered j k := by
    apply Subtype.ext
    rfl
  rw [h]

theorem realized_symmetric (A : Fin m → Square n) (h : ∀ i, symmetric (A i))
    (u : Draw n m ℓ) (i : Fin m) : symmetric (realized A u i) := by
  intro j k
  simp only [realized, Matrix.of_apply, h i j k, ← same_digit, Sym2.eq_swap (a := j) (b := k)]

theorem upper_size (n : ℕ) : Fintype.card (Upper n) = n * (n + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin n)), Sym2.card, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (n + 1) n]

theorem bit_count (n m ℓ : ℕ) : bits n m ℓ = m * n * (n+1) / 2 * ℓ := by
  rw [bits, Nat.mul_assoc m n, Nat.mul_div_assoc m (even_iff_two_dvd.mp
    (Nat.even_mul_succ_self n))]

theorem draw_count (n m ℓ : ℕ) : Fintype.card (Draw n m ℓ) = 2 ^ bits n m ℓ := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, upper_size,
    ← pow_mul, Nat.mul_comm ℓ, bits]

theorem denominator (n m ℓ : ℕ) :
    (Fintype.card (UnorderedDraw n m ℓ) : ℝ) = (2 : ℝ) ^ bits n m ℓ := by
  rw [← Fintype.card_congr (relabel n m ℓ), draw_count, Nat.cast_pow, Nat.cast_ofNat]

/-- The number of assignments agreeing with v throughout S. -/
def agreeing {I : Type} [Fintype I] [DecidableEq I] {W : ℕ} (S : Finset I)
    (v : I → Fin W) := Fintype.card {u : I → Fin W // ∀ i ∈ S, u i = v i}

theorem grid_independent (S : Finset (Index n m)) (u : Draw n m ℓ) :
    (agreeing S u : ℝ) /
      (2 : ℝ) ^ bits n m ℓ = 1 / (2 : ℝ) ^ (ℓ * S.card) := by
  have h := cylinder_probability S u (by positivity)
  rw [show Fintype.card (Index n m → Fin (2 ^ ℓ)) = _ from draw_count n m ℓ,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul] at h
  exact h

end Fidelity
