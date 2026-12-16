import SmoothedSDP.EllipsoidCover
import SmoothedSDP.EllipsoidTime
import SmoothedSDP.CutReady
import SmoothedSDP.CutSolution

/-!
# A polynomial-time method for weak optimization on rational SDP slices

The ellipsoid program is run in the ambient coordinate space. A rational
projection takes every query back to the affine space. The radius and
iteration count are computed from the input, including the requested
precision. The candidate returned is one of the actual feasible queries.
-/
noncomputable section
namespace SmoothedSDP
open Ellipsoid Uniform Tape

namespace Weak.Slice
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] [Code J]
    (S : Slice I J) (k : ℕ)

def depth := ratBinarySize (S.radius k)⁻¹ + ratBinarySize S.outer

def solve := S.select (queries (S.depth k) S.oracle)

theorem solves [Nonempty J] (hv : S.Valid) : S.Solves k (S.solve k) := by
  refine S.select_solves hv ?_ ?_ (covers _ _)
  · have h := (BoundedRational.of_size (q := (S.radius k)⁻¹)
      (show ratBinarySize _ ≤ S.depth k from Nat.le_add_right _ _)).abs_le
    rw [Rat.cast_inv] at h
    have hp : 0 < (S.radius k : ℝ) := by exact_mod_cast S.radius_pos k hv
    rw [← inv_inv (S.radius k : ℝ)]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr ((le_abs_self _).trans h)
  · exact (le_abs_self _).trans (BoundedRational.of_size (q := S.outer)
      (show ratBinarySize _ ≤ S.depth k from Nat.le_add_left _ _)).abs_le

end Weak.Slice

namespace Uniform
variable {α : Type} {c : Ctx α} {I J : α → Type}
  [∀ a, Code (I a)] [∀ a, Code (J a)] [∀ a, Fintype (I a)] [∀ a, Fintype (J a)]
  [∀ a, DecidableEq (J a)] [∀ a, Nonempty (J a)]
  {S : ∀ a, Weak.Slice (I a) (J a)} {k : α → ℕ}
  [Basic] [Closure] [NatOps] [ReadOps] [ListOps]

omit [∀ a, Fintype (I a)] [∀ a, DecidableEq (J a)] [∀ a, Nonempty (J a)]
    [NatOps] [ListOps] in
theorem slice_depth (hs : Fast c (fun a => slice (S a))) (hk : N c k) :
    N c (fun a => (S a).depth (k a)) := by
  have hr : Q c (fun a => ((S a).radius (k a))⁻¹) := by
    simpa only [one_div] using (Q.const c 1).div (slice_radius hs hk)
  have h := hr.count.add (slice_outer hs).count
  simpa only [Weak.Slice.depth,Binary.rational_length] using h

theorem slice_solve (hs : Fast c (fun a => slice (S a))) (hk : N c k) :
    ReadyMatrix c (fun a => (S a).solve (k a)) := by
  let K (a : α) := J a × J a
  let b (a : α) := (S a).depth (k a)
  let g (a : α) := (S a).oracle
  let t (a : α) := steps (Fintype.card (K a)) (b a)
  let X (a : α) := queries (b a) (g a)
  have he : Enum c K := slice_keys hs
  have hb : N c b := slice_depth hs hk
  have ht : N c t := steps_ready he.count hb
  have ho : Ellipsoid.Oracle (fun a => slice (S a)) g := by
    intro β d r hr v hv
    exact slice_oracle (S := fun i => S (r i)) hr hv
  have hy : Fast c (fun a => table fun i => mat ((S a).query (X a i))) := by
    refine Fast.tabulate ht.succ.fin _ ?_
    intro β d r hr i hi
    have hi' : N d (fun u => (i u).val) := hi
    have hx : ReadyVector d (fun u => X (r u) (i u)) := by
      apply center_ready (K := fun u => K (r u)) (g := fun u => g (r u))
        (x := fun u => slice (S (r u))) (b := fun u => b (r u))
        (t := fun u => (i u).val) (Fast.pull (r := r) hs hr) (hb.pull hr) (he.pull hr)
        (fun s h v hv => ho (r ∘ s) h v hv) hi'
      exact fun u => Nat.le_of_lt_succ (i u).isLt
    exact slice_query (S := fun u => S (r u)) (x := fun u => X (r u) (i u))
      (Fast.pull (r := r) hs hr) hx
  have entry {β : Type} {d : Ctx β} (r : β → α) (hr : Pull d c r)
      (i : ∀ u, Fin (t (r u) + 1)) (hi : Key d i) :
      ReadyMatrix d (fun u => (S (r u)).query (X (r u) (i u))) :=
    Fast.lookup (f := fun u j => mat ((S (r u)).query (X (r u) j))) (hy.pull hr) hi
  unfold Weak.Slice.solve Weak.Slice.select
  refine pick_ready hy ?_ ?_
  · refine Fast.tabulate ht.succ.fin _ ?_
    intro β d r hr i hi
    exact (entry r hr i hi).bad
  · refine assembleVector ht.succ.fin _ ?_
    intro β d r hr i hi
    exact (((slice_objective hs).pull hr).product (entry r hr i hi)).trace

end Uniform
end SmoothedSDP
