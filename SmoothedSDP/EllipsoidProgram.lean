import SmoothedSDP.EllipsoidPlan
import SmoothedSDP.EllipsoidRoundProgram
import SmoothedSDP.CutForm

/-!
# Uniform computation of the rational ellipsoid iteration

All precision parameters and loop lengths are evaluated in unary. The
center and shape updates use the rational dyadic operations entrywise.
-/
namespace SmoothedSDP.Ellipsoid
open Uniform Matrix

variable {α : Type} {c : Ctx α} {n b : α → ℕ} [Basic] [Closure]

private theorem literal (c : Ctx α) (k : ℕ) : N c (fun _ => k) :=
  Fast.const c (Binary.unary k)

theorem eta_ready (hn : N c n) : Q c (fun a => eta (n a)) :=
  (Q.const c 1).div ((Q.const c 1024).mul hn.rat)

variable [ReadOps]

theorem height_ready (hb : N c b) : N c (fun a => height (b a)) :=
  (literal c 2).mul hb.succ

theorem steps_ready (hn : N c n) (hb : N c b) : N c (fun a => steps (n a) (b a)) := by
  have hp : N c (fun a => periods (n a) (b a)) :=
    (((height_ready hb).add ((literal c 2).mul hb)).mul hn).succ
  exact ((literal c 32768).mul hn).mul hp

theorem precision_ready (hn : N c n) (hb : N c b) :
    N c (fun a => precision (n a) (b a)) :=
  ((steps_ready hn hb).add (literal c 23)).add ((literal c 3).mul hn)

variable {K : α → Type} [∀ a, Code (K a)] [∀ a, DecidableEq (K a)]

theorem initial_ready (hb : N c b) (he : Enum c K) :
    ReadyVector c (fun a => (initial (K a) (b a)).z) ∧
    ReadyMatrix c (fun a => (initial (K a) (b a)).A) := by
  have hp := power_ready (height_ready hb)
  constructor
  · refine assembleVector he _ ?_
    intro β d r hr i hi
    exact Q.const d 0
  · refine assembleMatrix he _ ?_
    intro β d r hr i j hi hj
    exact (hp.pull hr).mul (Q.eye hi hj)

variable [∀ a, Fintype (K a)] [NatOps] {s : ∀ a, State (K a)} {g : ∀ a, K a → ℚ}

omit [ReadOps] [∀ a, DecidableEq (K a)] in
theorem normalized_ready {A : ∀ a, Matrix (K a) (K a) ℚ}
    (hA : ReadyMatrix c A) (hg : ReadyVector c g) :
    ReadyVector c (fun a => normalized (A a) (g a)) := by
  have hq := scale_ready (hg.dot (hA.applyVec hg))
  refine assembleVector hA.keys _ ?_
  intro β d r hr i hi
  exact (hq.pull hr).mul ((hg.pull hr).get hi)

omit [∀ a, DecidableEq (K a)] in
theorem update_ready (hb : N c b) (hz : ReadyVector c (fun a => (s a).z))
    (hA : ReadyMatrix c (fun a => (s a).A)) (hg : ReadyVector c g) :
    ReadyVector c (fun a => (update (b a) (s a) (g a)).z) ∧
    ReadyMatrix c (fun a => (update (b a) (s a) (g a)).A) := by
  have hn := hA.keys.count
  have hη := eta_ready hn
  have hp := precision_ready hn hb
  have hu := hA.applyVec (normalized_ready hA hg)
  have hd : Q c (fun a => 1 + 5 * eta (Fintype.card (K a)) ^ 2) := by
    simp only [sq]
    exact (Q.const c 1).add ((Q.const c 5).mul (hη.mul hη))
  constructor
  · refine assembleVector hA.keys _ ?_
    intro β d r hr i hi
    exact round_ready (hp.pull hr)
      (((hz.pull hr).get hi).sub ((hη.pull hr).mul ((hu.pull hr).get hi)))
  · refine assembleMatrix hA.keys _ ?_
    intro β d r hr i j hi hj
    have hw := hu.pull hr
    exact round_ready (hp.pull hr) (((hd.pull hr).mul ((hA.pull hr).get hi hj)).sub
      (((hη.pull hr).mul (hw.get hi)).mul (hw.get hj)))

end SmoothedSDP.Ellipsoid
