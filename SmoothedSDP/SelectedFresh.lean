import SmoothedSDP.SelectedColumns
import SmoothedSDP.PivotTransfer

/-!
# Fresh tests on the columns selected by a minor

The inverse contributes a fixed offset to the selected coordinate of the
residual. Counting ordered choices of columns also allows the choice of
the minor to depend on the contact.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Contact Matrix Scales

variable {n m N ℓ s e u i r : ℕ}

/-- An ordered choice of minor columns costs at most n² choices per core position. -/
theorem minor_choices (hr : r ≤ n) (he : e ≤ triangleDim n) :
    Fintype.card (Core n r ↪ Fin (triangleDim n - e) ⊕ Fin e) ≤ n ^ (2 * coreSize n r) := by
  let forget := fun f : Core n r ↪ Fin (triangleDim n - e) ⊕ Fin e => ⇑f
  have hinj : Function.Injective forget := fun _ _ h => Function.Embedding.ext (congrFun h)
  refine (Fintype.card_le_of_injective forget hinj).trans ?_
  rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    Nat.sub_add_cancel he, card_Core hr, pow_mul]
  exact Nat.pow_le_pow_left (widths_le (n := n) (m := 0) (Nat.zero_le _) true) _

variable [NeZero n] {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ i, (A i).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {ξ : ℝ} {w : Contacts hA h₀ b dual N ℓ}
variable {k : BandShape n m} {z : MatrixRecord n e} {U : ↥(badGrid hA h₀ b dual N ℓ)}

/-- A selected original column obeys the fresh test for every fixed offset
after inversion, with the same exponent as the scalar test. -/
theorem inClass.selected_fresh (h : inClass w ξ s u k z U)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hnN : n ≤ N) (hℓ : ℓ ≤ N)
    (hW : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ) (hξ : ξ ≤ 1 / 1000) (hi : i < levels m)
    {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}
    (f : I ↪ Fin d ⊕ Fin e) (D : Matrix I I ℝ) (g η : I → ℝ)
    (a : I) (j : Fin d) (hj : f a = Sum.inl j) :
    Grid.prob (fun y : Fin m → Fin (secondWidth (2 ^ ℓ)) =>
      |postInv D (pickCols f (fun _ => ∑ l, ((y l).val : ℝ) * (w U).x l)) g η a| ≤
        4 * testRadius N s m i) ≤
      ((2 : ℝ) ^ ℓ) ^ (-psi (beta ((2 : ℝ) ^ ℓ) (true, s, e, u)) (depth m) (i + 1)) := by
  simpa only [postInv, Pi.add_apply, pickCols, hj, Sum.elim_inl, testRadius, sub_neg_eq_add]
    using h.fresh hn hm hmn hnN hℓ hW hξ hi (-(D⁻¹ *ᵥ (g - η)) a)

end SmoothedSDP.Lattice
