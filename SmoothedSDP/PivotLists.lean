import SmoothedSDP.LabelModel
import SmoothedSDP.PivotResidual
import SmoothedSDP.Refine

/-!
# Predicting and retaining the pivot labels

A plan fixes the indexing and the successive pivot prefixes. Its
coverage condition says the entries of the next pivot block have
already been recorded when that block is used in the prediction.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Finset Real Matrix Scales
variable {n m p e N A i : ℕ} {W ξ β D t : ℝ}

structure PivotPlan (n m p : ℕ) where
  idx : Fin n → Fin n → Fin p
  a : Fin p → Fin n
  b : Fin p → Fin n
  entry : ∀ j, idx (a j) (b j) = j
  width : ℕ → ℕ
  u : ∀ i, Fin (width i) → Fin n
  inj : ∀ i, Function.Injective (u i)
  stage : Fin p → ℕ
  last : ∀ j, stage j ≤ levels m
  covered : ∀ i < levels m, ∀ l k, stage (idx (u (i + 1) l) k) ≤ i

namespace PivotPlan
variable (P : PivotPlan n m p)

def shifted (c : LabelCode e p) (t : ℝ) :=
  labelMatrix P.idx c.basis.col c.coords t

structure Fits (N A : ℕ) (t : ℝ) (c : LabelCode e p) : Prop where
  pd : (P.shifted c t).PosDef
  diag : ∀ i, 1 ≤ i → i ≤ levels m → ∀ j,
    pivotResidual (P.shifted c t) (P.u i) j j ≤ stageRadius N A m i

def lists (N A : ℕ) (t : ℝ) (c : LabelCode e p) : ℕ → Fin p → Finset (Fin e → ℤ)
  | 0 => fun _ => labelBox c.key
  | i + 1 => refineLists P.idx (P.u (i + 1)) P.a P.b c.basis.col c.coords t
      (stageRadius N A m (i + 1)) (fun j => i + 1 ≤ P.stage j) (lists N A t c i)

variable {c : LabelCode e p}

theorem mem_next (j : Fin p) (q : Fin e → ℤ) :
    q ∈ P.lists N A t c (i + 1) j ↔ i + 1 ≤ P.stage j ∧
      q ∈ P.lists N A t c i j ∧
      |realVec q ⬝ᵥ c.coords - predicted (P.shifted c t) (P.u (i+1)) (P.a j) (P.b j) t| ≤
        2 * stageRadius N A m (i + 1) := by
  rw [lists]
  exact mem_refineLists _ _ _ _ _ _ _ _ _ _ _ _

theorem list_subset (N A : ℕ) (t : ℝ) (c : LabelCode e p) (i : ℕ) (j : Fin p) :
    P.lists N A t c i j ⊆ labelBox c.key := by
  induction i with
  | zero => exact fun _ h => h
  | succ i ih => exact fun _ h => ih ((P.mem_next _ _).mp h).2.1

theorem retains (hg : GoodLabels n m N A W ξ β D c) (hf : P.Fits N A t c)
    (hi : i ≤ levels m) (j : Fin p) (hj : i ≤ P.stage j) :
    c.basis.col j ∈ P.lists N A t c i j := by
  induction i with
  | zero => exact hg.included j
  | succ i ih =>
    refine (P.mem_next j _).mpr ⟨hj,ih (by omega) (by omega),?_⟩
    have hd := hf.diag (i+1) (by omega) hi
    have ht := prediction_retains_of_diag (idx := P.idx) (z := c.basis.col)
      (θ := c.coords) (t := t) hf.pd (P.inj _) (hd (P.a j)) (hd (P.b j))
    rw [P.entry j] at ht
    exact ht

theorem precise (d : LabelParameters n m p e N A W ξ β D)
    (hg : GoodLabels n m N A W ξ β D c) (hi : 1 ≤ i) (hi' : i ≤ levels m)
    (j : Fin p) (t : ℝ) :
    ((P.lists N A t c i j).card : ℝ) ≤ W ^ (listExponent n m A β ξ i) ∧
    ((P.lists N A t c i j).card : ℝ) ≤ W ^ (extraRate m β i) ∧
    (i = levels m → (P.lists N A t c i j).card ≤ 1) := by
  cases i with
  | zero => omega
  | succ k =>
    exact retained_bounds d hg hi hi' _
      (predicted (P.shifted c t) (P.u (k+1)) (P.a j) (P.b j) t)
      (P.list_subset N A t c _ j) (fun q hq => ((P.mem_next j q).mp hq).2.2)

theorem list_bound (d : LabelParameters n m p e N A W ξ β D)
    (hg : GoodLabels n m N A W ξ β D c) (hi : i < levels m) (j : Fin p) (t : ℝ) :
    ((P.lists N A t c i j).card : ℝ) ≤ W ^ (listExponent n m A β ξ i) := by
  by_cases h : i = 0
  · subst i
    rw [lists, listExponent, if_pos rfl]
    exact hg.initial
  exact (P.precise d hg (by omega) hi.le j t).1

theorem late_bound (d : LabelParameters n m p e N A W ξ β D)
    (hg : GoodLabels n m N A W ξ β D c) (hi : i < levels m) (j : Fin p) (t : ℝ) :
    ((P.lists N A t c i j).card : ℝ) ≤ W ^ (extraRate m β i) := by
  by_cases h : i = 0
  · subst i
    simp only [lists, extraRate, point_zero, root8,
      Real.zero_rpow (by norm_num : (1:ℝ) / 8 ≠ 0), sub_zero, mul_one]
    exact hg.initial.trans (rpow_le_rpow_of_exponent_le d.one_lt.le (by linarith))
  exact (P.precise d hg (by omega) hi.le j t).2.1

end PivotPlan
end SmoothedSDP.Lattice
