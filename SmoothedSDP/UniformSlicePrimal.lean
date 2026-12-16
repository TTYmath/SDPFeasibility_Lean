import SmoothedSDP.UniformSliceAssembly

/-!
# Constructing the primal weak SDP from a face and the rational input
-/

namespace SmoothedSDP.Uniform
open Tape Matrix

variable {α : Type} {c : Ctx α} {n m : α → ℕ}
  {A : ∀ a, Matrix (Fin (n a)) (Fin (n a)) ℚ}
  {b : ∀ a, Fin (m a) → ℚ}
  {X : ∀ a, Fin (m a) → Matrix (Fin (n a)) (Fin (n a)) ℚ}
  {f : ∀ a, PrimalFace (m a)}

variable [Basic] [Closure]

theorem Q.pencilEntry (hm : Enum c (fun a => Fin (m a)))
    {x : ∀ a, Fin (m a) → ℚ} (hx : ReadyVector c x) (hX : ReadyFamily c X)
    {i j : ∀ a, Fin (n a)} (hi : Key c i) (hj : Key c j) :
    Q c (fun a => (∑ l, x a l • X a l) (i a) (j a)) := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Q.sum hm _ ?_
  intro β d r hr k hk
  exact ((hx.pull hr).get hk).mul (((hX.pull hr).get hk).get (hi.pull hr) (hj.pull hr))

theorem Q.dot {x y : ∀ a, Fin (m a) → ℚ} (hm : Enum c (fun a => Fin (m a)))
    (hx : ReadyVector c x) (hy : ReadyVector c y) :
    Q c (fun a => x a ⬝ᵥ y a) := by
  unfold dotProduct
  refine Q.sum hm _ ?_
  intro β d r hr k hk
  exact ((hx.pull hr).get hk).mul ((hy.pull hr).get hk)

theorem Q.center {D : α → ℚ} (hD : Q c D) : Q c (fun a => -3 * D a / 2) :=
  ((Q.const c (-3)).mul hD).div (Q.const c 2)

theorem Q.sign {b : α → Bool} (hb : Key c b) : Q c (fun a => if b a then 1 else -1) :=
  Q.select hb (Q.const c 1) (Q.const c (-1))

variable [ListOps]

theorem primalSlack_fast
    (hn : Enum c (fun a => Fin (n a))) (hm : Enum c (fun a => Fin (m a)))
    (hb : ReadyVector c b) (hX : ReadyFamily c X)
    (hD : Q c (fun a => faceD (A a) (b a) (X a))) (hf : Key c f)
    {u : ∀ a, Fin (m a) → ℚ} (hu : ReadyVector c u) :
    ReadyMatrix c (fun a => primalSlackRat (A a) (b a) (X a) (f a) (u a)) := by
  let x (a : α) (i : Fin (m a)) : ℚ :=
    if i = (f a).1 then (if (f a).2 then 1 else -1) else u a i
  have hx : ReadyVector c x := by
    refine assembleVector hm x ?_
    intro β d r hr i hi
    exact Q.chooseEq hi (hf.fst.pull hr) (Q.sign (hf.snd.pull hr)) ((hu.pull hr).get hi)
  have hw := hu.get hf.fst
  let D (a : α) := faceD (A a) (b a) (X a)
  let R (a : α) (i : Fin (m a)) : ℚ := if i = (f a).1 then 2 * D a else 1
  let s (a : α) (p : Option (Fin (m a) × Bool)) :=
    p.elim (-(x a ⬝ᵥ b a) - u a (f a).1) fun k =>
      if k.2 then R a k.1 - u a k.1 else u a k.1 - (-(R a k.1))
  have hs : ReadyVector c s := by
    refine assembleVector (hm.prod (Enum.bool c)).option s ?_
    intro β d r hr p hp
    refine Fast.optionElim hp (fun z w => Binary.rational (s (r z) w))
      ((((Q.dot hm hx hb).neg).sub hw).pull hr) ?_
    intro γ e t ht k hk
    have hR := Q.chooseEq hk.fst (hf.fst.pull (hr.trans ht))
      ((Q.const e 2).mul (hD.pull (hr.trans ht))) (Q.const e 1)
    have hv := (hu.pull (hr.trans ht)).get hk.fst
    exact Q.select hk.snd (hR.sub hv) (hv.sub hR.neg)
  have hM : ReadyMatrix c (fun a => (∑ i, x a i • X a i) -
      u a (f a).1 • (1 : Matrix (Fin (n a)) (Fin (n a)) ℚ)) := by
    refine assembleMatrix hn _ ?_
    intro β d r hr i j hi hj
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (Q.pencilEntry (hm.pull hr) (hx.pull hr) (hX.pull hr) hi hj).sub
      ((hw.pull hr).mul (Q.eye hi hj))
  exact assembleBlock hn (hm.prod (Enum.bool c)).option hM hs

theorem primalSlice_fast
    (hn : Enum c (fun a => Fin (n a))) (hm : Enum c (fun a => Fin (m a)))
    (hb : ReadyVector c b) (hX : ReadyFamily c X)
    (hD : Q c (fun a => faceD (A a) (b a) (X a))) (hf : Key c f) :
    Fast c (fun a => slice (primalSlice (A a) (b a) (X a) (f a))) := by
  let lo (a : α) (i : Fin (m a)) : PrimalIndex (n a) (m a) := .inr (some (i, false))
  let o (a : α) : PrimalIndex (n a) (m a) := .inr (some ((f a).1, true))
  have hl : ReadyIndex c lo := by
    intro β d r hr i hi
    exact (hi.prod (Key.bool d false)).some.inr (fun z => Fin (n (r z)))
  have ho : Key c o := (hf.fst.prod (Key.bool c true)).some.inr (fun a => Fin (n a))
  have hc : ReadyVector c (fun a => primalCenterRat (A a) (b a) (X a) (f a)) := by
    refine assembleVector hm _ ?_
    intro β d r hr i hi
    exact Q.chooseEq hi (hf.fst.pull hr) (hD.center.pull hr) (Q.const d 0)
  have hs : ReadyMap c (fun a => primalSlackRat (A a) (b a) (X a) (f a)) := by
    intro β d r hr u hu
    exact primalSlack_fast (hn.pull hr) (hm.pull hr) (hb.pull hr) (hX.pull hr)
      (hD.pull hr) (hf.pull hr) hu
  exact assembleSlice hm (hn.sum (hm.prod (Enum.bool c)).option) hs hl hc ho hD

end SmoothedSDP.Uniform
