import SmoothedSDP.BandShape
import SmoothedSDP.PivotOrder

/-!
# Finite choices for the cumulative pivot counts

The ordered pivots determine a shape by thresholding their residual
diagonals at each of the precisions in the label construction.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Scales
variable {n m p e A N : ℕ} {W β ξ D : ℝ}

private def shapeCode (b : BandShape n m) : Fin (levels m) → Fin (n + 1) :=
  fun i => ⟨b.k (i.val + 1), Nat.lt_succ_of_le (b.bounded _)⟩

private theorem shapeCode_injective : Function.Injective (@shapeCode n m) := by
  intro b c h
  have hinit : ∀ i, i ≤ levels m → b.k i = c.k i := by
    intro i hi
    cases i with
    | zero => rw [b.zero, c.zero]
    | succ i => exact congrArg Fin.val (congrFun h ⟨i, hi⟩)
  have hk : b.k = c.k := by
    funext i
    rcases le_total i (levels m) with hi | hi
    · exact hinit i hi
    · rw [b.stop i hi, c.stop i hi, hinit _ le_rfl]
  cases b
  cases c
  simp only at hk
  cases hk
  rfl

instance : Fintype (BandShape n m) := Fintype.ofInjective shapeCode shapeCode_injective

/-- Each level records just one integer between zero and n. -/
theorem card_shapes (n m : ℕ) : Fintype.card (BandShape n m) ≤ (n + 1) ^ levels m := by
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective (@shapeCode n m) shapeCode_injective

/-- The level radii decrease throughout the finite schedule. -/
theorem LabelParameters.radius_antitone (d : LabelParameters n m p e N A W ξ β D)
    {i k : ℕ} (hik : i ≤ k) (hk : k ≤ levels m) :
    stageRadius N A m k ≤ stageRadius N A m i := by
  have hstage : stageNat A (depth m) i ≤ stageNat A (depth m) k := by
    induction k, hik using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      have hgap := stageNat_gap d.large d.rows d.upper d.start (show k < levels m from hk)
      exact (ih (Nat.le_of_succ_le hk)).trans ((Nat.le_add_right _ _).trans hgap.le)
  have hR := precisionBase_gt_one N
  exact inv_anti₀ (pow_pos (zero_lt_one.trans hR) _) (pow_le_pow_right₀ hR.le hstage)

/-- Choose a single greedy order and record the exact retained prefix at each level. -/
theorem choose_shape (d : LabelParameters n m p e N A W ξ β D)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) (hdiag : ∃ j, 1 ≤ H j j) :
    ∃ (σ : Equiv.Perm (Fin n)) (b : BandShape n m), LargestPivots H σ ∧
      (∀ i, 1 ≤ i → i ≤ levels m → ∀ j,
        pivotResidual H («prefix» σ (b.k i) (b.bounded i)) j j ≤ stageRadius N A m i) ∧
      (∀ i, 1 ≤ i → i ≤ levels m → ∀ l : Fin n,
        l.val < b.k i ↔ stageRadius N A m i ≤ pivotValue H σ l) := by
  have hR := precisionBase_gt_one N
  have hρ : ∀ i, 1 ≤ i → i ≤ levels m → 0 < stageRadius N A m i :=
    fun _ _ _ => inv_pos.mpr (pow_pos (zero_lt_one.trans hR) _)
  have hρ₁ : stageRadius N A m 1 ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hR.le)
  obtain ⟨σ, k, hσ, hmon, hzero, hk, hstop⟩ := pivot_order_exact hH hdiag (stageRadius N A m)
    hρ hρ₁ (fun _ _ _ hik hk => d.radius_antitone hik hk)
  have hL : 1 ≤ levels m := by unfold levels; omega
  let b : BandShape n m :=
    { k := fun i => k (min i (levels m))
      zero := by simp [hzero]
      mono := fun _ _ hi => hmon (min_le_min hi le_rfl)
      bounded := fun i => hk _
      nonempty := by simpa only [min_self] using (hstop _ hL le_rfl).1
      stop := fun i hi => by rw [min_eq_right hi, min_self] }
  refine ⟨σ, b, hσ, ?_, ?_⟩
  · intro i hi hi' j
    have h : ∀ s : ℕ, ∀ hs : s ≤ n, s = k i →
        pivotResidual H («prefix» σ s hs) j j ≤ stageRadius N A m i := by
      rintro _ _ rfl
      exact ((hstop i hi hi').2.1 j).le
    exact h _ _ (congrArg k (min_eq_left hi'))
  · intro i hi hi' l
    simpa only [b, min_eq_left hi'] using (hstop i hi hi').2.2 l

end SmoothedSDP.Lattice
