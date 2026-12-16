import SmoothedSDP.UniformScale

/-! Calling the weak solver on the assembled trace equality arrays and
reading the rational slack at the distinguished diagonal position. -/
namespace SmoothedSDP.Uniform
open Tape

variable {h : ℕ} {R : Responses h}
  {α : Type} {c : Ctx α} {n m k : α → ℕ} [Closure]

theorem WeakRoutine.run {J : ℕ → ℕ → Type}
    [∀ n m, Fintype (J n m)] [∀ n m, DecidableEq (J n m)] [∀ n m, Code (J n m)]
    [∀ a, Nonempty (J (n a) (m a))]
    (hw : WeakRoutine R J) (hn : N c n) (hm : N c m) (hk : N c k)
    (S : ∀ a, Weak.Slice (J (n a) (m a) × J (n a) (m a)) (J (n a) (m a)))
    (hs : Fast c (fun a => slice (S a))) (hv : ∀ a, (S a).Valid) :
    ReadyMatrix c (fun a => R.weak (S a) (k a)) :=
  Fast.apply hw (hn.pair (hm.pair (hk.pair hs))) fun a =>
    ⟨n a,m a,k a,inferInstance,S a,hv a,rfl,rfl⟩

variable {A : ∀ a, Matrix (Fin (n a)) (Fin (n a)) ℚ}
  {b : ∀ a, Fin (m a) → ℚ} {X : ∀ a, RatTuple (n a) (m a)}
  [∀ a, NeZero (n a)] [∀ a, NeZero (m a)] [Basic] [ListOps]
  (p : WeakPrograms R) (hn : N c n) (hm : N c m) (hk : N c k)
  (hA : ReadyMatrix c A) (hb : ReadyVector c b) (hX : ReadyFamily c X)
  (hX' : ∀ a i, (realTuple (X a) i).IsHermitian)
  (h₀ : ∀ a, ((A a).map (Rat.cast : ℚ → ℝ)).IsHermitian)

include p hn hm hk hX hX' h₀
include hb in
theorem WeakPrograms.primalFace {f : ∀ a, PrimalFace (m a)}
    (hD : Q c (fun a => faceD (A a) (b a) (X a))) (hf : Key c f) :
    Q c (fun a => R.full.weak.primalEst (A a) (b a) (X a) (f a) (k a)) := by
  have hw := p.weakP.run hn hm hk (fun a => primalSlice (A a) (b a) (X a) (f a))
    (primalSlice_fast hn.fin hm.fin hb hX hD hf)
    (fun a => (primalSlice_geometry _ _ _ (h₀ a) (hX' a) (f a)).1)
  have ho := (hf.fst.prod (Key.bool c true)).some.inr (fun a => Fin (n a))
  refine (((Q.const c 2).mul hD).sub (hw.get ho ho)).congr ?_
  intro a
  exact congrArg Binary.rational
    (Weak.Slice.estimate_unit (S := primalSlice (A a) (b a) (X a) (f a))
      (o := .inr (some ((f a).1,true))) rfl _ _).symm

include hA in
theorem WeakPrograms.dualFace {f : ∀ a, DualFace (m a)}
    (hD : Q c (fun a => faceD (A a) (b a) (X a))) (hf : Key c f) :
    Q c (fun a => R.full.weak.dualEst (A a) (b a) (X a) (f a) (k a)) := by
  have hw := p.weakD.run hn hm hk (fun a => dualSlice (A a) (b a) (X a) (f a))
    (dualSlice_fast hn.fin hm.fin hA hX hD hf)
    (fun a => (dualSlice_geometry _ _ _ (h₀ a) (hX' a) (f a)).1)
  have ho := (hf.dualSlot.prod (Key.bool c true)).inr (fun a => Fin (n a))
  refine (((Q.const c 2).mul hD).sub (hw.get ho ho)).congr ?_
  intro a
  exact congrArg Binary.rational
    (Weak.Slice.estimate_unit (S := dualSlice (A a) (b a) (X a) (f a))
      (o := .inr (dualSlot (f a),true)) rfl _ _).symm

include hA hb in
theorem WeakPrograms.approximate (dual : Bool) :
    Q c (fun a => Work.estimate R.full (A a) (b a) (X a) dual (k a)) := by
  have hD := scale hn hm hA hb hX
  have he := hm.fin.prod (Enum.bool c)
  cases dual with
  | false =>
    refine Q.maximum he
      (fun a f => R.full.weak.primalEst (A a) (b a) (X a) f (k a)) ?_
    intro β d r hr i hi
    exact p.primalFace (hn.pull hr) (hm.pull hr) (hk.pull hr) (hb.pull hr)
      (hX.pull hr) (fun z => hX' (r z)) (fun z => h₀ (r z)) (hD.pull hr) hi
  | true =>
    refine Q.maximum he.option
      (fun a f => R.full.weak.dualEst (A a) (b a) (X a) f (k a)) ?_
    intro β d r hr i hi
    exact p.dualFace (hn.pull hr) (hm.pull hr) (hk.pull hr) (hA.pull hr)
      (hX.pull hr) (fun z => hX' (r z)) (fun z => h₀ (r z)) (hD.pull hr) hi

end SmoothedSDP.Uniform
