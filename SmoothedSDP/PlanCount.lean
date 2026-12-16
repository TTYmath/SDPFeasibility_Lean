import SmoothedSDP.PivotLists
import SmoothedSDP.AdaptiveLists
import SmoothedSDP.LabelKeys
import SmoothedSDP.BandProduct

/-!
# Counting subspaces with fixed pivot order and bands

First group by the maximal minor. Inside each group the initial label
set is fixed. The adaptive count keeps all restrictions imposed by the
previously observed columns.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Finset Real Matrix Scales
namespace PivotPlan
variable {Ω : Type} {n m e p A N J : ℕ} {W ξ β D t : ℝ}
variable (P : PivotPlan n m p) (d : LabelParameters n m p e N A W ξ β D)
variable (S : Finset Ω) (c : Ω → LabelCode e p)

private theorem cost_pos {early : Finset (Fin p)} {i : ℕ} {j : Fin p}
    (hD : 1 ≤ D) (hw : 1 < W) : 0 ≤ bandCost n m e W D β early i j := by
  have := zero_lt_one.trans hw
  have := zero_lt_one.trans_le hD
  unfold bandCost
  split <;> positivity

include d in
theorem one_key (early : Finset (Fin p))
    (hg : ∀ x ∈ S, GoodLabels n m N A W ξ β D (c x))
    (hf : ∀ x ∈ S, P.Fits N A t (c x))
    (hkey : ∀ x ∈ S, ∀ y ∈ S, (c x).key = (c y).key) :
    ((S.image (fun x => (c x).basis.col)).card : ℝ) ≤
      ((n : ℝ) ^ (60 * e * m) * W ^ (129 * (e : ℝ) * ξ * m)) *
      ∏ i ∈ range (levels m), ∏ j ∈ univ.filter (fun j => P.stage j = i),
        bandCost n m e W D β early i j := by
  have hw := d.one_lt
  have hw₀ := zero_lt_one.trans hw
  let U := fun i => ((n : ℝ)^15 * W ^ (listExponent n m A β ξ i)) ^ e
  let L := fun i x => P.lists N A t (c x) i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (refinement_cost d.large d.rows d.upper d.start d.cost_nonneg d.positive d.low hw)
    (prod_nonneg fun _ _ => prod_nonneg fun _ _ => cost_pos d.height hw))
  refine adaptive_lists S (fun x => (c x).basis.col) P.stage L U
    (bandCost n m e W D β early) P.last (fun _ _ => by unfold U; positivity)
    (fun _ _ _ => cost_pos d.height hw) ?_ ?_ ?_ ?_ ?_
  · intro x hx y hy
    funext j
    exact congrArg labelBox (hkey x hx y hy)
  · intro i hi x hx j hj
    exact P.retains (hg x hx) (hf x hx) hi j hj
  · intro i hi x hx j _
    unfold bandCost
    split
    · exact (Nat.cast_le.mpr (card_le_card (P.list_subset N A t (c x) i j))).trans (hg x hx).full
    · exact P.late_bound d (hg x hx) hi j t
  · intro x hx j _
    exact (P.precise d (hg x hx) (show 1 ≤ levels m by unfold levels; omega)
      le_rfl j t).2.2 rfl
  · intro i hi T hT hL hz
    have hr : P.width (i+1) ≤ n := by
      simpa using Fintype.card_le_of_injective _ (P.inj (i+1))
    have h1 := one_le_rpow hw.le
      (listExponent_nonneg d.large d.rows d.upper d.start d.cost_nonneg d.positive hi)
    exact refine_card T P.idx (P.u (i+1)) P.a P.b (fun x => (c x).basis.col)
      (fun x => (c x).coords) t (stageRadius N A m (i+1)) (fun j => i+1 ≤ P.stage j)
      (L i) d.large d.size hr h1 hL
      (fun x hx y hy l k => hz x hx y hy _ (P.covered i hi l k))
      (fun x hx => pivot_det_ne_zero (hf x (hT hx)).pd (P.inj _))
      (fun x hx j => P.list_bound d (hg x (hT hx)) hi j t)

include d in
theorem fixed_plan_count (early : Finset (Fin p))
    (hstage : ∀ j ∈ early, P.stage j < levels m) (hcard : early.card = min m J)
    (hg : ∀ x ∈ S, GoodLabels n m N A W ξ β D (c x))
    (hf : ∀ x ∈ S, P.Fits N A t (c x)) :
    ((S.image (fun x => (c x).basis.col)).card : ℝ) ≤
      (n : ℝ) ^ (80 * e * m) * W ^ (131 * (e : ℝ) * ξ * m) * D ^ (min m J) *
        ∏ i ∈ range (levels m), (W ^ (extraRate m β i)) ^ (lateCount P.stage early i) := by
  have hw := d.one_lt
  have hw₀ := zero_lt_one.trans hw
  have hd := zero_lt_one.trans_le d.height
  have hlog : logb W D ≤ ξ * m := by linarith [d.cost,d.low,Nat.cast_nonneg (α := ℝ) e]
  obtain ⟨keys,hkeys,hmem⟩ := count_keys_grid ((show 2 ≤ 3 by decide).trans d.large)
    d.rank d.height hw₀ ((logb_le_iff_le_rpow hw hd).mp hlog)
  have hsub : S.image (fun x => (c x).key) ⊆ keys := by
    intro K hK
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hK
    exact hmem _ (hg x hx).keyLower (hg x hx).keyUpper
  refine le_trans ?_ (band_total P.stage early d.large d.height hw hstage hcard)
  refine image_card_of_groups S (fun x => (c x).key) _ ?_
    ((Nat.cast_le.mpr (card_le_card hsub)).trans hkeys) ?_
  · exact mul_nonneg (by positivity)
      (prod_nonneg fun _ _ => prod_nonneg fun _ _ => cost_pos d.height hw)
  · exact fun T hT => P.one_key d T c early (fun x hx => hg x (hT hx)) (fun x hx => hf x (hT hx))

end PivotPlan
end SmoothedSDP.Lattice
