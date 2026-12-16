import SmoothedSDP.PivotEvent
import SmoothedSDP.Uniform
import SmoothedSDP.Rates

/-!
# Conditioning on the unselected columns

Split the full second draw into the complementary columns and the ordered
selected columns. This is a bijection of finite grids, with no change to
the distribution of the selected columns after fixing the others.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Finset

variable {n m d ℓ e : ℕ} {k : BandShape n m}

/-- A selected original column has a unique position in the minor. -/
def selPos (f : Positions k ↪ ColIndex n e) (a : Fin (selectedCols f).card) : Positions k :=
  (mem_selectedCols.mp (((selectedCols f).equivFin.symm a).property)).choose

theorem selPos_spec (f : Positions k ↪ ColIndex n e) (a : Fin (selectedCols f).card) :
    f (selPos f a) = Sum.inl ((selectedCols f).equivFin.symm a).val :=
  (mem_selectedCols.mp (((selectedCols f).equivFin.symm a).property)).choose_spec

theorem secondWidth_pow_pos (ℓ : ℕ) : 0 < secondWidth (2 ^ ℓ) := by
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact Real.one_le_rpow (by exact_mod_cast (one_le_pow₀ (n := ℓ) (show 1 ≤ (2 : ℕ) by decide)))
    (by norm_num)

private def splitColumns (m ℓ : ℕ) (S : Finset (Fin d)) :
    Draw m d ℓ ≃ ({j : Fin d // j ∉ S} → Fin m → Fin (secondWidth (2 ^ ℓ))) ×
      (Fin S.card → Fin m → Fin (secondWidth (2 ^ ℓ))) where
  toFun X := (fun j i => X i j.val, fun a i => X i (S.equivFin.symm a).val)
  invFun p i j := if h : j ∈ S then p.2 (S.equivFin ⟨j, h⟩) i else p.1 ⟨j, h⟩ i
  left_inv X := by
    funext i j
    by_cases h : j ∈ S <;> simp [h]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext j i
      simp [j.property]
    · funext a i
      simp

/-- Uniform bounds for each choice of the other columns pass to the
unconditional law. The center can be represented by any full draw
agreeing with the given values on the unselected columns. -/
theorem condition_columns (S : Finset (Fin d)) (P : Draw m d ℓ → Prop)
    (F : Draw m d ℓ → (Fin S.card → Fin m → Fin (secondWidth (2 ^ ℓ))) → Prop)
    {r : ℝ} (hF : ∀ P₀, Grid.prob (F P₀) ≤ r)
    (hc : ∀ X, P X → ∀ P₀, (∀ j, j ∉ S → ∀ i, X i j = P₀ i j) →
      F P₀ (fun a i => X i (S.equivFin.symm a).val)) :
    Grid.prob P ≤ r := by
  classical
  letI : NeZero (secondWidth (2 ^ ℓ)) := ⟨(secondWidth_pow_pos ℓ).ne'⟩
  let R := {j : Fin d // j ∉ S} → Fin m → Fin (secondWidth (2 ^ ℓ))
  let E := splitColumns m ℓ S
  let pad (q : R) := E.symm (q, 0)
  have htriv : Grid.prob (fun _ : R => True) = 1 := by
    rw [Grid.prob_eq_finset]
    simp [SmoothedSDP.prob, (show (Fintype.card R : ℝ) ≠ 0 by positivity)]
  have hbound := Grid.conditional_tests (fun _ : R => True) (fun q => F (pad q)) r
    (fun q => hF (pad q))
  rw [htriv, one_mul] at hbound
  rw [prob_equiv E P]
  refine (Grid.prob_mono ?_).trans hbound
  rintro ⟨q, y⟩ hP
  refine ⟨trivial, ?_⟩
  have he : ∀ j, j ∉ S → ∀ i, E.symm (q, y) i j = pad q i j := by
    intro j hj i
    simp [E, pad, splitColumns, hj]
  have hsel : (fun a i => E.symm (q, y) i (S.equivFin.symm a).val) = y :=
    congrArg Prod.snd (E.apply_symm_apply (q, y))
  exact hsel ▸ hc _ hP (pad q) he

end SmoothedSDP.Lattice
