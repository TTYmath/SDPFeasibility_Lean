import SmoothedSDP.PivotTransfer
import SmoothedSDP.MinorSize

/-!
# Free errors for the reverse band schedule

At a given stage only errors in later bands may vary. Truncating a vector
sets to zero all entries through the current band. Apply this operation first
to the true measurements, then to each admissible error vector when passing
to the next coarser stage.
-/

noncomputable section
namespace SmoothedSDP.Lattice

open Matrix Scales

variable {n m N s i : ℕ} {W : ℝ}

/-- Errors vanish through band i. The bounds on later columns are imposed
on cumulative prefixes, in the form supplied by the lifted contact. -/
def BandErrors (k : BandShape n m) (N s i : ℕ)
    (η : Core n (k.k (levels m)) → ℝ) : Prop :=
  (∀ p, p.val.2.val < k.k (i + 1) → η p = 0) ∧
    ∀ b < levels m, ∀ p, p.val.2.val < k.k (b + 1) → |η p| ≤ liftRadius N s m b

/-- Remove exactly the coordinates that cannot be used at stage i. -/
def truncateErrors (k : BandShape n m) (i : ℕ)
    (y : Core n (k.k (levels m)) → ℝ) (p : Core n (k.k (levels m))) : ℝ :=
  if p.val.2.val < k.k (i + 1) then 0 else y p

theorem liftRadius_pos (N s m i : ℕ) : 0 < liftRadius N s m i :=
  inv_pos.mpr (pow_pos (zero_lt_one.trans (precisionBase_gt_one N)) _)

theorem truncateErrors_bounds (k : BandShape n m) {y : Core n (k.k (levels m)) → ℝ}
    (hi : i < levels m)
    (h : ∀ b < levels m, ∀ p, p.val.2.val < k.k (b + 1) → |y p| ≤ liftRadius N s m b) :
    BandErrors k N s i (truncateErrors k i y) ∧
      ∀ p, |y p - truncateErrors k i y p| ≤ liftRadius N s m i := by
  refine ⟨⟨fun _ hp => if_pos hp, ?_⟩, ?_⟩
  · intro b hb p hp
    unfold truncateErrors
    split
    · rw [abs_zero]
      exact (liftRadius_pos _ _ _ _).le
    · exact h b hb p hp
  · intro p
    unfold truncateErrors
    split
    · rename_i hp
      rw [sub_zero]
      exact h i hi p hp
    · rw [sub_self, abs_zero]
      exact (liftRadius_pos _ _ _ _).le

private theorem card_positions (k : BandShape n m) :
    Fintype.card (Core n (k.k (levels m))) ≤ n ^ 2 := by
  rw [card_Core (k.bounded _), coreSize, sq]
  exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left n (k.bounded _))

/-- At the finest stage use the true errors outside band zero. -/
theorem finest_post (k : BandShape n m)
    {D : Matrix (Core n (k.k (levels m))) (Core n (k.k (levels m))) ℝ}
    {x g : Core n (k.k (levels m)) → ℝ} (hd : GoodMinor n N D)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hnN : n ≤ N) (hs : n ^ 100 ≤ s)
    (h : ∀ i < levels m, ∀ p : Core n (k.k (levels m)), p.val.2.val < k.k (i + 1) →
      |(g + D *ᵥ x) p| ≤ liftRadius N s m i) :
    ∃ η, BandErrors k N s 0 η ∧ ∀ j, |postInv D x g η j| ≤ testRadius N s m 0 := by
  have hi : 0 < levels m := by unfold levels; omega
  obtain ⟨he, hb⟩ := truncateErrors_bounds k (y := g + D *ᵥ x) hi h
  refine ⟨_, he, ?_⟩
  exact postInv_bound (card_positions k) hnN (stage_complement hn hm hmn hs hi)
    hd.nonzero hd.entry hb

/-- The same choice of coarsened errors works for all independent columns
and offsets, including parameters unrelated to the original contact. -/
theorem BandErrors.coarsen {k : BandShape n m}
    {D : Matrix (Core n (k.k (levels m))) (Core n (k.k (levels m))) ℝ}
    {η : Core n (k.k (levels m)) → ℝ} (h : BandErrors k N s i η) (hd : GoodMinor n N D)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hnN : n ≤ N) (hs : n ^ 100 ≤ s)
    (hi : i + 1 < levels m) (hw : 1 ≤ W) (hwN : W ≤ (2 : ℝ) ^ N) :
    ∃ η', BandErrors k N s (i + 1) η' ∧ ∀ x g j,
      |postInv D x g η' j - postInv D x g η j| ≤
        (W ^ (100 * n ^ 4))⁻¹ * testRadius N s m (i + 1) := by
  obtain ⟨he, hb⟩ := truncateErrors_bounds k hi h.2
  exact ⟨_, he, postInv_transfer (card_positions k) hnN (stage_complement hn hm hmn hs hi)
    hw hwN hd.entry hb⟩

end SmoothedSDP.Lattice
