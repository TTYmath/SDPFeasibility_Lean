import SmoothedSDP.UniformCode
import SmoothedSDP.UniformDualCramer

/-!
# Ordered full-grid encoding

The first coordinate is the outermost loop. Every point is encoded as
a table of its unary digits with unary position keys.
-/

namespace SmoothedSDP.Uniform
open Tape

def pointList (r : ℕ) : (k : ℕ) → List (Fin k → Fin r)
  | 0 => [Fin.elim0]
  | k + 1 => ((List.finRange r).product (pointList r k)).map fun p => Fin.cons p.1 p.2

theorem pointList_nodup (r k : ℕ) : (pointList r k).Nodup := by
  induction k with
  | zero => simp [pointList]
  | succ k ih =>
    rw [pointList]
    apply ((List.nodup_finRange r).product ih).map
    rintro ⟨x, u⟩ ⟨y, v⟩ h
    refine Prod.ext ?_ (funext fun i => ?_)
    · simpa using congrFun h 0
    · simpa using congrFun h i.succ

theorem pointList_mem {r k : ℕ} (p : Fin k → Fin r) : p ∈ pointList r k := by
  induction k with
  | zero =>
    rw [pointList, List.mem_singleton]
    exact funext fun i => Fin.elim0 i
  | succ k ih =>
    rw [pointList, List.mem_map]
    refine ⟨(p 0, fun i => p i.succ), List.mem_product.mpr
      ⟨List.mem_finRange _, ih _⟩, ?_⟩
    funext i
    cases i using Fin.cases <;> simp

instance gridCode (k r : ℕ) : Code (Fin k → Fin r) where
  word p := table fun i => word (p i)
  inj := by
    intro p q h
    exact funext fun i => Code.inj (congrFun (table_inj h) i)
  elems := pointList r k
  nodup := pointList_nodup _ _
  mem := pointList_mem

theorem pointList_length (r k : ℕ) : (pointList r k).length = r ^ k := by
  have h : (pointList r k).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun x => List.mem_toFinset.mpr (pointList_mem x)
  rw [← List.toFinset_card_of_nodup (pointList_nodup r k), h, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

end SmoothedSDP.Uniform
