import SmoothedSDP.CutOracle
import SmoothedSDP.CutBall
import SmoothedSDP.KernelProgram
import SmoothedSDP.UniformFront

/-!
# Computing the cut in ambient matrix coordinates

Read the two index sets from the center matrix and the table of
coefficient matrices. The right-hand sides do not enter the Gram
operator, since the center is already a point on the affine plane.
-/

namespace SmoothedSDP.Uniform
open Tape Matrix

variable {α : Type} {c : Ctx α} {I J : α → Type}
  [∀ a, Code (I a)] [∀ a, Code (J a)] {S : ∀ a, Weak.Slice (I a) (J a)}
  [Basic] [Closure]

theorem slice_center (hs : Fast c (fun a => slice (S a))) :
    ReadyMatrix c (fun a => (S a).center) := by
  simp only [slice, pack_cons] at hs
  exact hs.first

theorem slice_lhs (hs : Fast c (fun a => slice (S a))) :
    Fast c (fun a => table fun i => mat ((S a).lhs i)) := by
  simp only [slice, pack_cons] at hs
  exact hs.second.first

theorem slice_objective (hs : Fast c (fun a => slice (S a))) :
    ReadyMatrix c (fun a => (S a).objective) := by
  simp only [slice, pack_cons] at hs
  exact hs.second.second.second.first

theorem slice_inner (hs : Fast c (fun a => slice (S a))) : Q c (fun a => (S a).inner) := by
  simp only [slice, pack_cons] at hs
  exact hs.second.second.second.second.first

theorem slice_outer (hs : Fast c (fun a => slice (S a))) : Q c (fun a => (S a).outer) := by
  simp only [slice, pack_cons] at hs
  exact hs.second.second.second.second.second.first

theorem slice_keys [ListOps] (hs : Fast c (fun a => slice (S a))) :
    Enum c (fun a => J a × J a) := by
  have hj := (slice_center hs).keys
  exact hj.prod hj

theorem slice_lip [∀ a, Fintype (J a)] (hs : Fast c (fun a => slice (S a))) :
    Q c (fun a => (S a).lip) := by
  have ho := slice_objective hs
  unfold Weak.Slice.lip
  refine (Q.const c 1).add (Q.sum ho.keys _ ?_)
  intro β d r hr i hi
  refine Q.sum (ho.keys.pull hr) _ ?_
  intro γ e s he j hj
  exact ((ho.pull (hr.trans he)).get (hi.pull he) hj).abs

theorem slice_radius [∀ a, Fintype (J a)] {k : α → ℕ}
    (hs : Fast c (fun a => slice (S a))) (hk : N c k) :
    Q c (fun a => (S a).radius (k a)) := by
  have ht := Q.tol hk
  have hd := ((Q.const c 2).mul (slice_lip hs)).mul (slice_outer hs)
  exact (slice_inner hs).mul (ht.div (hd.add ht))

variable [∀ a, Fintype (I a)] [∀ a, DecidableEq (J a)] [ListOps]

theorem slice_gram (hs : Fast c (fun a => slice (S a))) :
    ReadyMatrix c (fun a => (S a).gram) := by
  have hl := slice_lhs hs
  have he := Fast.keys (f := fun a i => mat ((S a).lhs i)) hl
  refine assembleMatrix (slice_keys hs) _ ?_
  intro β d r hr p q hp hq
  simp only [Weak.Slice.gram, Matrix.of_apply]
  have hid := Q.chooseEq hp hq (Q.const d 1) (Q.const d 0)
  have ht := Q.chooseEq (hp.snd.prod hp.fst) hq (Q.const d 1) (Q.const d 0)
  refine (hid.sub ht).add (Q.sum (he.pull hr) _ ?_)
  intro γ e s hs' i hi
  have hm : ReadyMatrix e (fun z => (S (r (s z))).lhs (i z)) :=
    Fast.lookup (f := fun z j => mat ((S (r (s z))).lhs j)) (hl.pull (hr.trans hs')) hi
  exact (hm.get (hp.snd.pull hs') (hp.fst.pull hs')).mul
    (hm.get (hq.snd.pull hs') (hq.fst.pull hs'))

variable [∀ a, Fintype (J a)] {x : ∀ a, J a × J a → ℚ}

theorem slice_projector (hs : Fast c (fun a => slice (S a))) :
    ReadyMatrix c (fun a => (S a).projector) :=
  (slice_gram hs).project

theorem slice_query (hs : Fast c (fun a => slice (S a))) (hx : ReadyVector c x) :
    ReadyMatrix c (fun a => (S a).query (x a)) := by
  have hc := slice_center hs
  have hy := (slice_projector hs).applyVec hx
  refine assembleMatrix hc.keys _ ?_
  intro β d r hr i j hi hj
  exact ((hc.pull hr).get hi hj).add ((hy.pull hr).get (hi.prod hj))

theorem slice_bad (hs : Fast c (fun a => slice (S a))) (hx : ReadyVector c x) :
    Fast c (fun a => [Cut.bad ((S a).query (x a))]) :=
  (slice_query hs hx).bad

theorem slice_pullback {G : ∀ a, Matrix (J a) (J a) ℚ}
    (hs : Fast c (fun a => slice (S a))) (hG : ReadyMatrix c G) :
    ReadyVector c (fun a => (S a).pullback (G a)) := by
  have hv : ReadyVector c (fun a (p : J a × J a) => G a p.2 p.1) := by
    refine assembleVector (slice_keys hs) _ ?_
    intro β d r hr p hp
    exact (hG.pull hr).get hp.snd hp.fst
  exact (slice_projector hs).applyVec hv

theorem slice_oracle (hs : Fast c (fun a => slice (S a))) (hx : ReadyVector c x) :
    ReadyVector c (fun a => (S a).oracle (x a)) :=
  slice_pullback hs ((slice_objective hs).gradient (slice_query hs hx))

end SmoothedSDP.Uniform
