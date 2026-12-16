import SmoothedSDP.FirstDraw
import SmoothedSDP.Cases

/-!
# Combining the two tests for the matrix split

The event on the original grid maps into the set of matrix tuples represented
by the selected samples. Comparing grids and bounding the conditional
probability for each fixed first draw gives the product of the two estimates.
-/

namespace SmoothedSDP.Lattice
open Matrix Finset

variable {n m H e d : ℕ}

/-- The tuple resulting from the two draws agrees with a selected original sample. -/
def secondDrawEvent (S : Finset (Grid.Sample n m H)) (f : ↥S → Prop)
    (B : Matrix (Fin (triangleDim n)) (Fin d) ℤ) (V : FirstDraw n m H)
    (Z : Fin m → Fin d → Fin (secondWidth H)) : Prop :=
  ∃ U : ↥S, f U ∧ ∀ j, Grid.noise (U.val j) =
    Grid.shiftRows (firstRows V) (Matrix.of fun i k => ((Z i k).val : ℝ)) (kernelMatrix B) j

/-- Every selected sample produces a tuple in the image event. This direction
is sufficient even when several samples represent the same tuple. -/
theorem part_le_grid_image (S : Finset (Grid.Sample n m H)) (f : ↥S → Prop)
    (event : (Fin m → Matrix (Fin n) (Fin n) ℝ) → Prop)
    (h : ∀ U : ↥S, f U → event (fun j => Grid.noise (U.val j))) :
    SmoothedSDP.prob (part S f) ≤ Grid.prob (fun U : Fin m × Sym2 (Fin n) → Fin H =>
      event (fun j => Grid.noise (fun c => U (j,c)))) := by
  classical
  calc
    _ = Grid.prob (fun U : Grid.Sample n m H => U ∈ part S f) := by
      rw [Grid.prob_eq_finset, filter_mem_eq_inter, univ_inter]
    _ ≤ Grid.prob (fun U : Grid.Sample n m H => event (fun j => Grid.noise (U j))) := by
      apply Grid.prob_mono
      intro U hu
      obtain ⟨u, hfu, rfl⟩ := mem_image.mp hu
      exact h u (mem_filter.mp hfu).2
    _ = _ := by
      symm
      exact prob_equiv_of_iff (Equiv.curry (Fin m) (Sym2 (Fin n)) (Fin H)) fun _ => Iff.rfl

/-- The factor of two compares the grids. The bound for the second test
is uniform over the first draw, so the two test outcomes may be dependent. -/
theorem grid_product_y {Q : Matrix (Fin e) (Fin (triangleDim n)) ℤ}
    {B : Matrix (Fin (triangleDim n)) (Fin (triangleDim n - e)) ℤ}
    (hB : KernelBasis H Q B) (hn : 2 ≤ n) (hm : m ≤ n ^ 2) (hH : n ^ 17 ≤ H)
    (S : Finset (Grid.Sample n m H)) (f : ↥S → Prop) (P : FirstDraw n m H → Prop)
    {a r : ℝ} (hP : Grid.prob P ≤ a) (hr : 0 ≤ r)
    (hfirst : ∀ V Z, secondDrawEvent S f B V Z → P V)
    (hsecond : ∀ V, Grid.prob (secondDrawEvent S f B V) ≤ r) :
    SmoothedSDP.prob (part S f) ≤ 2 * (a * r) := by
  let event (A : Fin m → Matrix (Fin n) (Fin n) ℝ) := ∃ U : ↥S, f U ∧
    ∀ j, Grid.noise (U.val j) = A j
  have htop := part_le_grid_image S f event fun U hu => ⟨U, hu, fun _ => rfl⟩
  have hgrid := htop.trans (hB.grid_y hn hm hH event)
  have hpos : 0 < H := (Nat.pow_pos (show 0 < n by omega)).trans_le hH
  letI : NeZero (H + 2 * ⌈Real.sqrt H⌉₊) := ⟨by omega⟩
  letI : NeZero (secondWidth H) := ⟨(secondWidth_pos hn hH).ne'⟩
  have hc := Grid.conditional_tests P (secondDrawEvent S f B) r hsecond
  refine hgrid.trans (mul_le_mul_of_nonneg_left
    (le_trans ?_ (hc.trans (mul_le_mul_of_nonneg_right hP hr))) (by norm_num))
  apply Grid.prob_mono
  exact fun w hw => ⟨hfirst w.1 w.2 hw, hw⟩

end SmoothedSDP.Lattice
