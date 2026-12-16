import SmoothedSDP.UniformDualPrimitives
import SmoothedSDP.UniformSliceMatrix

/-!
# Uniform construction of the integer determinant samples

No bound on a rational value is used as a machine input. The grid cardinality
enters only through the proof that its enumeration fits the time scale.
-/

namespace SmoothedSDP.Uniform
open Tape QE Matrix

variable {α : Type} {c : Ctx α} [Basic] [Closure]
  {n m : α → ℕ} {A₀ : ∀ a, Matrix (Fin (n a)) (Fin (n a)) ℚ}
  {X : ∀ a, RatTuple (n a) (m a)}

theorem Key.digit {p : ∀ a, Fin (m a) → Fin (n a)} {i : ∀ a, Fin (m a)}
    (hp : Key c p) (hi : Key c i) : N c (fun a => (p a (i a)).val) := by
  change Fast c (fun a => table fun j => word (p a j)) at hp
  exact Fast.lookup (f := fun a j => word (p a j)) hp hi

theorem Key.nextFin {i : ∀ a, Fin (m a)} (hi : Key c i) :
    Key c (fun a => (i a).succ) :=
  N.succ (n := fun a => (i a).val) hi

theorem Key.firstFin (c : Ctx α) (m : α → ℕ) :
    Key c (fun a => (0 : Fin (m a + 1))) := Fast.const c (Binary.unary 0)

variable [DualOps]

theorem Q.denProduct (hn : N c n) (hA : ReadyMatrix c A₀) :
    Q c (fun a => ∏ i, ∏ j, ((A₀ a i j).den : ℚ)) := by
  refine Q.prod hn.fin _ ?_
  intro β d r hr i hi
  refine Q.prod (hn.fin.pull hr) _ ?_
  intro γ e s hs j hj
  exact ((hA.pull (hr.trans hs)).get (hi.pull hs) hj).den

theorem Q.dualDen (hn : N c n) (hm : N c m) (hA : ReadyMatrix c A₀)
    (hX : ReadyFamily c X) :
    Q c (fun a => (SmoothedSDP.dualDen (A₀ a) (X a) : ℚ)) := by
  simp only [dualDen_rat]
  refine (denProduct hn hA).mul (Q.prod hm.fin _ ?_)
  intro β d r hr l hl
  exact denProduct (hn.pull hr) ((hX.pull hr).get hl)

theorem sample_ready (hn : N c n) (hm : N c m) (hA : ReadyMatrix c A₀)
    (hX : ReadyFamily c X)
    {y : ∀ a, Point (n a) (m a)} (hy : Key c y) :
    ReadyMatrix c (fun a => sampleMatrix (A₀ a) (X a) (y a)) := by
  have hD := Q.dualDen hn hm hA hX
  have hz := (hy.digit (Key.firstFin c m)).rat
  refine assembleMatrix hn.fin _ ?_
  intro β d r hr i j hi hj
  simp only [sampleMatrix, Matrix.of_apply]
  refine (hD.pull hr).mul ((Q.chooseEq hi hj (hz.pull hr) (Q.const d 0)).add
    (((hA.pull hr).get hi hj).add (Q.sum (hm.fin.pull hr) _ ?_)))
  intro γ e s hs l hl
  have hZ : ReadyMatrix e (fun z => X (r (s z)) (l z)) :=
    (hX.pull (hr.trans hs)).get hl
  exact ((hy.pull (hr.trans hs)).digit hl.nextFin).rat.mul (hZ.get (hi.pull hs) (hj.pull hs))

theorem sampleBuffer_ready (hn : N c n) (hm : N c m) (hA : ReadyMatrix c A₀)
    (hX : ReadyFamily c X)
    (hg : Enum c (fun a => Point (n a) (m a))) :
    ReadyVector c (fun a y => (sampleBuffer (A₀ a) (X a) y : ℚ)) := by
  refine assembleVector hg _ ?_
  intro β d r hr y hy
  simp only [sampleBuffer_rat]
  exact Fast.det (sample_ready (hn.pull hr) (hm.pull hr) (hA.pull hr) (hX.pull hr) hy)

end SmoothedSDP.Uniform
