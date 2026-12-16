import SmoothedSDP.ColumnModel
import SmoothedSDP.ColumnStages

/-!
# Uniform transfer between reverse column tests

Coarsening retains the distinguished parameters, the vector and the
scalar. The discarded error coordinates obey the next prefix bound.
The polynomial guards bound their multipliers on the entire parameter box.
-/

noncomputable section
namespace SmoothedSDP.Lattice.ColumnModel
open Matrix Scales

variable {n m e N s ℓ i : ℕ} {k : BandShape n m}

/-- Truncate one more band. The resulting choice is independent of both
the observed column and its position in the selected minor. -/
theorem coarsen (M : ColumnModel k e) (h : ℝ)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hnN : n ≤ N)
    (hs : n ^ 100 ≤ s) (hℓ : ℓ ≤ N) (hi : i + 1 < levels m)
    (q : M.Params N s h i) :
    ∃ q' : M.Params N s h (i + 1), ∀ a (z : ColSample m ℓ),
      |M.row N s h a q' z - M.row N s h a q z| ≤
        (((2 : ℝ) ^ ℓ) ^ (100 * n ^ 4))⁻¹ * testRadius N s m (i + 1) := by
  obtain ⟨hx, ht, he⟩ := unpack_bounds q.property.2.2
  obtain ⟨he', hd⟩ := truncateErrors_bounds k hi he.2
  let η := ordErr q.val.2
  let η' := truncateErrors k (i + 1) η
  let y := packOrd k (i + 1) (ordX q.val.2) (ordT q.val.2) η'
  refine ⟨⟨(q.val.1, y), q.property.1, q.property.2.1, pack_bounds hx ht he'⟩, ?_⟩
  intro a z
  have hy : ordErr y = η' := unpack_errors he'
  have hstage := stage_complement hn hm hmn hs hi
  have hdiff := pivot_error_matrix (y := η - η') (positions_le k) hnN hstage
    (M.entry_le N s h q) hd a
  have hmap : M.row N s h a ⟨(q.val.1, y), q.property.1, q.property.2.1,
      pack_bounds hx ht he'⟩ z - M.row N s h a q z =
      (M.invMat q.val.1 *ᵥ (η - η')) a := by
    change M.value q.val.1 (ordX q.val.2) (ordT q.val.2) (ordErr y) a z -
      M.value q.val.1 (ordX q.val.2) (ordT q.val.2) η a z = _
    rw [hy, value, value, mulVec_sub, Pi.sub_apply, sub_sub_sub_cancel_left]
  rw [hmap]
  refine hdiff.trans (mul_le_mul_of_nonneg_right ?_ (testRadius_pos _ _ _ _).le)
  have hW : 1 ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ one_le_two
  have hWN : (2 : ℝ) ^ ℓ ≤ 2 ^ N := pow_le_pow_right₀ one_le_two hℓ
  exact inv_anti₀ (pow_pos (zero_lt_one.trans_le hW) _)
    ((transfer_factor hnN hW hWN).trans (le_self_pow₀ (precisionBase_gt_one N).le (by decide)))

/-- Uniform transfer in the order used by the multistage probability bound. -/
theorem move (M : ColumnModel k e) (h : ℝ) {K : ℕ} (a : Fin K → Positions k)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hnN : n ≤ N)
    (hs : n ^ 100 ≤ s) (hℓ : ℓ ≤ N) :
    ∀ i, 1 ≤ i → i + 1 ≤ levels m →
      ∀ q : M.Params N s h (levels m - (i + 1)), ∃ q' : M.Params N s h (levels m - i),
      ∀ j z, |M.tests N s ℓ h a i q' j z - M.tests N s ℓ h a (i + 1) q j z| ≤
        (((2 : ℝ) ^ ℓ) ^ (100 * n ^ 4))⁻¹ * testRadius N s m (levels m - i) := by
  intro i hi hiL q
  have hi' : levels m - (i + 1) + 1 < levels m := by omega
  obtain ⟨q', hq'⟩ := M.coarsen h hn hm hmn hnN hs hℓ hi' q
  unfold tests
  rw [show levels m - i = levels m - (i + 1) + 1 by omega]
  exact ⟨q', fun j => hq' (a j)⟩

end SmoothedSDP.Lattice.ColumnModel
