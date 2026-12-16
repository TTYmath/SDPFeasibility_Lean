import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity

/-!
# Counting assignments from adaptive lists

At each stage, record the values in the current band. With these values and
the old lists fixed, the next lists have a bounded number of possibilities.
The remaining coordinates at the last stage are determined by singleton
lists. No independence of the choices at different stages is needed.
-/

namespace SmoothedSDP.Lattice
open Finset

variable {Ω α β : Type} [DecidableEq α] [DecidableEq β]

/-- Count distinct outputs by grouping the inputs. Outputs from different
groups may overlap. Only an upper bound on each group's image is needed. -/
theorem image_card_of_groups (S : Finset Ω) (group : Ω → β) (g : Ω → α) {U V : ℝ}
    (hV : 0 ≤ V) (hgroup : ((S.image group).card : ℝ) ≤ U)
    (hfiber : ∀ T : Finset Ω, T ⊆ S → (∀ x ∈ T, ∀ y ∈ T, group x = group y) →
      ((T.image g).card : ℝ) ≤ V) :
    ((S.image g).card : ℝ) ≤ U * V := by
  let F (b : β) := S.filter (fun x => group x = b)
  have hcover : S.image g ⊆ (S.image group).biUnion (fun b => (F b).image g) := by
    refine image_subset_iff.mpr fun x hx => ?_
    exact mem_biUnion.mpr ⟨group x, mem_image_of_mem group hx,
      mem_image_of_mem g (mem_filter.mpr ⟨hx, rfl⟩)⟩
  have hbound (b : β) : (((F b).image g).card : ℝ) ≤ V := by
    apply hfiber (F b) (filter_subset _ _)
    exact fun x hx y hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  calc
    _ ≤ ((∑ b ∈ S.image group, ((F b).image g).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hcover).trans card_biUnion_le)
    _ ≤ ∑ _ ∈ S.image group, V := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun b _ => hbound b
    _ = ((S.image group).card : ℝ) * V := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hgroup hV

variable {p L : ℕ}

/-- Count the possible restrictions to one band of positions when the
corresponding lists are common to all inputs in the group. -/
theorem image_card_of_lists (T : Finset Ω) (g : Ω → Fin p → α)
    (B : Finset (Fin p)) (lists : Ω → Fin p → Finset α) (V : Fin p → ℝ)
    (hV : ∀ j ∈ B, 0 ≤ V j)
    (hfixed : ∀ x ∈ T, ∀ y ∈ T, lists x = lists y)
    (hmem : ∀ x ∈ T, ∀ j ∈ B, g x j ∈ lists x j)
    (hcard : ∀ x ∈ T, ∀ j ∈ B, ((lists x j).card : ℝ) ≤ V j) :
    ((T.image (fun x (j : ↥B) => g x j.val)).card : ℝ) ≤ ∏ j ∈ B, V j := by
  by_cases ht : T.Nonempty
  · obtain ⟨x, hx⟩ := ht
    have hs : T.image (fun y (j : ↥B) => g y j.val) ⊆
        Fintype.piFinset (fun j : ↥B => lists x j.val) := by
      apply image_subset_iff.mpr
      intro y hy
      refine Fintype.mem_piFinset.mpr fun j => ?_
      rw [hfixed x hx y hy]
      exact hmem y hy j.val j.property
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [Fintype.card_piFinset, Nat.cast_prod, ← prod_attach B V]
    exact prod_le_prod (fun _ _ => by positivity) (fun (j : ↥B) _ => hcard x hx j.val j.property)
  rw [not_nonempty_iff_eq_empty.mp ht, image_empty, card_empty, Nat.cast_zero]
  exact prod_nonneg hV

/-- The number of outputs is bounded by the product of the refinement
counts and the numbers of choices for recorded positions. Stage `L` denotes
the positions which need no record because their last lists are singletons. -/
theorem adaptive_lists (S : Finset Ω) (g : Ω → Fin p → α) (stages : Fin p → ℕ)
    (lists : ℕ → Ω → Fin p → Finset α) (U : ℕ → ℝ) (V : ℕ → Fin p → ℝ)
    (hst : ∀ j, stages j ≤ L)
    (hU : ∀ i < L, 0 ≤ U i) (hV : ∀ i < L, ∀ j, 0 ≤ V i j)
    (hinit : ∀ x ∈ S, ∀ y ∈ S, lists 0 x = lists 0 y)
    (htrue : ∀ i ≤ L, ∀ x ∈ S, ∀ j, i ≤ stages j → g x j ∈ lists i x j)
    (hsize : ∀ i < L, ∀ x ∈ S, ∀ j, stages j = i → ((lists i x j).card : ℝ) ≤ V i j)
    (hfinal : ∀ x ∈ S, ∀ j, stages j = L → (lists L x j).card ≤ 1)
    (hrefine : ∀ i < L, ∀ T : Finset Ω, T ⊆ S →
      (∀ x ∈ T, ∀ y ∈ T, lists i x = lists i y) →
      (∀ x ∈ T, ∀ y ∈ T, ∀ j, stages j ≤ i → g x j = g y j) →
      ((T.image (lists (i + 1))).card : ℝ) ≤ U i) :
    ((S.image g).card : ℝ) ≤ (∏ i ∈ range L, U i) *
      ∏ i ∈ range L, ∏ j ∈ univ.filter (fun j => stages j = i), V i j := by
  let band (i : ℕ) := univ.filter fun j => stages j = i
  let choices (i : ℕ) := ∏ j ∈ band i, V i j
  let cost (i : ℕ) := ∏ k ∈ Ico i L, choices k * U k
  have hc (i : ℕ) : 0 ≤ cost i := by
    apply prod_nonneg
    intro k hk
    have hk' := (mem_Ico.mp hk).2
    exact mul_nonneg (prod_nonneg fun j _ => hV k hk' j) (hU k hk')
  have bound (i : ℕ) (hi : i ≤ L) : ∀ T : Finset Ω, T ⊆ S →
      (∀ x ∈ T, ∀ y ∈ T, lists i x = lists i y) →
      (∀ x ∈ T, ∀ y ∈ T, ∀ j, stages j < i → g x j = g y j) →
      ((T.image g).card : ℝ) ≤ cost i := by
    induction hi using Nat.decreasingInduction with
    | self =>
      intro T ht hl hpast
      rw [show cost L = 1 by simp [cost]]
      have hunique : (T.image g).card ≤ 1 := by
        apply card_le_one.mpr
        intro u hu v hv
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
        funext j
        rcases (hst j).lt_or_eq with hj | hj
        · exact hpast x hx y hy j hj
        have hy' := htrue L le_rfl y (ht hy) j hj.ge
        rw [hl y hy x hx] at hy'
        exact card_le_one_iff.mp (hfinal x (ht hx) j hj)
          (htrue L le_rfl x (ht hx) j hj.ge) hy'
      exact_mod_cast hunique
    | of_succ i hi ih =>
      intro T ht hl hpast
      have hcost : cost i = choices i * (U i * cost (i + 1)) := by
        have hI : Ico i L = insert i (Ico (i + 1) L) := by
          ext k
          simp only [mem_Ico, mem_insert]
          omega
        unfold cost
        rw [hI, prod_insert (by simp), mul_assoc]
      rw [hcost]
      have hchoices : ((T.image (fun x (j : ↥(band i)) => g x j.val)).card : ℝ) ≤
          choices i := by
        apply image_card_of_lists T g (band i) (lists i) (V i) (fun j _ => hV i hi j) hl
        · exact fun x hx j hj => htrue i hi.le x (ht hx) j (mem_filter.mp hj).2.ge
        · exact fun x hx j hj => hsize i hi x (ht hx) j (mem_filter.mp hj).2
      refine image_card_of_groups T _ g (mul_nonneg (hU i hi) (hc _)) hchoices ?_
      intro R hr hrecord
      have hthrough : ∀ x ∈ R, ∀ y ∈ R, ∀ j, stages j ≤ i → g x j = g y j := by
        intro x hx y hy j hj
        rcases hj.lt_or_eq with hlt | heq
        · exact hpast x (hr hx) y (hr hy) j hlt
        exact congrFun (hrecord x hx y hy) ⟨j, mem_filter.mpr ⟨mem_univ _, heq⟩⟩
      have hnext := hrefine i hi R (hr.trans ht)
        (fun x hx y hy => hl x (hr hx) y (hr hy)) hthrough
      refine image_card_of_groups R _ g (hc _) hnext ?_
      intro F hf hfixed
      apply ih F (hf.trans (hr.trans ht)) hfixed
      exact fun x hx y hy j hj => hthrough x (hf hx) y (hf hy) j (Nat.le_of_lt_succ hj)
  refine (bound 0 (Nat.zero_le _) S (Subset.refl _) hinit
    (fun _ _ _ _ _ hj => (Nat.not_lt_zero _ hj).elim)).trans_eq ?_
  unfold cost
  rw [Nat.Ico_zero_eq_range, prod_mul_distrib, mul_comm]

end SmoothedSDP.Lattice
