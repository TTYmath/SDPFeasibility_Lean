import SmoothedSDP.UniformDualExtend

/-!
# Uniform full-grid generation

The accumulator contains the radix and all points of the current dimension.
The machine receives only the radix and dimension, both in unary. Its time
is polynomial in their sum and the cardinality of the requested grid.
-/

namespace SmoothedSDP.Uniform
open Tape

namespace Grid

def context : Ctx (ℕ × ℕ) where
  input a := pair (Binary.unary a.1) (Binary.unary a.2)
  size a := a.1 + a.2 + a.1 ^ a.2 + 2
  two _ := by omega
  bound := by
    refine ⟨3, fun a => ?_⟩
    rw [pow_succ]
    have h : 2 ≤ a.1 + a.2 + a.1 ^ a.2 + 2 := by omega
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2))
    simp [Binary.unary]
    omega

theorem pack_bound {α : Type} (xs : List α) (f : α → W) {b : ℕ}
    (h : ∀ x, (f x).length ≤ b) :
    (pack (xs.map f)).length ≤ xs.length * (2 * b + 1) := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    rw [List.map_cons, pack_cons, pair_length, List.length_cons, Nat.succ_mul xs.length]
    have := h u
    omega

theorem fin_bound {n : ℕ} (i : Fin n) : (word i).length ≤ n := by
  change (Binary.unary i.val).length ≤ n
  simp [Binary.unary]

theorem point_bound {r l s : ℕ} (hr : r ≤ s) (hl : l ≤ s) (u : Fin l → Fin r) :
    (word u).length ≤ s * (2 * (2 * s + 1 + s) + 1) := by
  change (pack ((List.finRange l).map fun i => pair (word i) (word (u i)))).length ≤ _
  apply le_trans (pack_bound _ _ (b := 2 * s + 1 + s) ?_)
  · exact Nat.mul_le_mul_right _ (by simpa using hl)
  · intro i
    rw [pair_length]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ ((fin_bound i).trans hl)) _)
      ((fin_bound (u i)).trans hr)

theorem grid_bound {r l s : ℕ} (hr : r ≤ s) (hl : l ≤ s) (hp : r ^ l ≤ s) :
    (gridWords r l).length ≤ s * (2 * (s * (2 * (2 * s + 1 + s) + 1)) + 1) := by
  apply le_trans (pack_bound (pointList r l) word (point_bound hr hl))
  exact Nat.mul_le_mul_right _ (by rw [pointList_length]; exact hp)

def allowance (s : ℕ) :=
  2 * (s + 1) + 1 + s * (2 * (s * (2 * (2 * s + 1 + s) + 1)) + 1) + 2

theorem allowance_poly : Poly context (fun a => allowance (context.size a)) := by
  have framePoly {f : ℕ × ℕ → ℕ} (h : Poly context f) :
      Poly context (fun a => 2 * f a + 1) :=
    ((Poly.const context 2).mul h).add (Poly.const context 1)
  have s := Poly.size context
  have entries := s.mul (framePoly ((framePoly s).add s))
  exact ((framePoly (s.add (Poly.const context 1))).add (s.mul (framePoly entries))).add
    (Poly.const context 2)

theorem length_bound (a : ℕ × ℕ) {i : ℕ} (hi : i ≤ a.2) :
    (byLength stage).size (a.1, i) ≤ allowance (context.size a) := by
  have hr : a.1 ≤ context.size a := by unfold context; dsimp; omega
  have hl : a.2 ≤ context.size a := by unfold context; dsimp; omega
  have hp : a.1 ^ i ≤ context.size a := by
    by_cases h : a.1 = 0
    · cases i with
      | zero => rw [pow_zero]; exact le_trans (by decide : 1 ≤ 2) (context.two a)
      | succ j => simp [h]
    · exact (Nat.pow_le_pow_right (by omega) hi).trans (by unfold context; dsimp; omega)
  have hg := grid_bound hr (hi.trans hl) hp
  change (pair (Binary.unary a.1) (gridWords a.1 i)).length + 2 ≤ _
  simp only [pair_length, Binary.unary, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate, allowance]
  omega

variable [Closure] [Basic] [ListOps]

theorem generate : Fast context (fun a => gridWords a.1 a.2) := by
  obtain ⟨A, k, hA⟩ := stage_fast
  have h : Fast context (fun a => pair (Binary.unary a.1) (Binary.unary a.2)) :=
    Fast.input _
  have hi : Fast context (fun a => pair (Binary.unary a.2) (stage (a.1, 0))) :=
    h.second.pair (h.first.pair (Fast.const _ (pack [[]])))
  have hl : Poly context Prod.snd := N.poly (n := Prod.snd) h.second
  have h₂ := Poly.const context 2
  have ht := (((hl.mul ((h₂.mul (allowance_poly.pow k)).add h₂)).add
    (Poly.const context 1)).add (h₂.mul hl)).add (Poly.const context 3)
  have hf : Fast context (fun a => pair (Binary.unary a.1) (gridWords a.1 a.2)) := by
    apply hi.thenRun (M := loopMachine A) ht
    intro a
    apply loop_runs (A := A) (fun i => stage (a.1, i)) a.2 (allowance (context.size a) ^ k)
    intro i hi
    exact (hA (a.1, i)).mono (Nat.pow_le_pow_left (length_bound a hi.le) _)
  exact hf.second

theorem grid : ∃ (T : T) (k : ℕ), ∀ r l : ℕ,
    Runs T (pair (Binary.unary r) (Binary.unary l)) ((r + l + r ^ l + 2) ^ k)
      (pack ((elems (Fin l → Fin r)).map word)) := by
  obtain ⟨T, k, h⟩ := generate
  exact ⟨T, k, fun r l => h (r, l)⟩

end Grid

/-- Standard rational arithmetic assumptions left after full-grid generation. -/
class DetArithmetic : Prop where
  denominator : PolyRel fun x y => ∃ q : ℚ,
    x = Binary.rational q ∧ y = Binary.rational (q.den : ℚ)
  determinant : PolyRel fun x y =>
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Code ι)
      (A : Matrix ι ι ℚ), x = mat A ∧ y = Binary.rational A.det

theorem dualOps [Closure] [Basic] [ListOps] [DetArithmetic] : DualOps :=
  ⟨DetArithmetic.denominator, DetArithmetic.determinant, Grid.grid⟩

end SmoothedSDP.Uniform
