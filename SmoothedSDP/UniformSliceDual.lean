import SmoothedSDP.UniformSlicePrimal

/-!
# Constructing the dual weak SDP from a face and the rational input

The extra face fixes t rather than one component of x. Its free slot
for the objective variable is the absent option index.
-/

namespace SmoothedSDP.Uniform
open Matrix

variable {α : Type} {c : Ctx α} {n m : α → ℕ}
  {A : ∀ a, Matrix (Fin (n a)) (Fin (n a)) ℚ}
  {b : ∀ a, Fin (m a) → ℚ}
  {X : ∀ a, Fin (m a) → Matrix (Fin (n a)) (Fin (n a)) ℚ}
  {f : ∀ a, DualFace (m a)}
  {u : ∀ a, Option (Fin (m a)) → ℚ}

variable [Basic] [Closure]

theorem Key.dualSlot (hf : Key c f) : Key c (fun a => SmoothedSDP.dualSlot (f a)) := by
  refine Fast.optionElim hf (fun a p => word (SmoothedSDP.dualSlot p))
    (Key.none c (fun a => Fin (m a))) ?_
  intro β d r hr i hi
  exact hi.fst.some

private def dualParameters {m : ℕ} (f : DualFace m) (u : Option (Fin m) → ℚ) :
    ℚ × (Fin m → ℚ) :=
  match f with
  | none => (1, fun i => u (some i))
  | some a => (u none, fun i => if i = a.1 then (if a.2 then 1 else -1) else u (some i))

private theorem dualParameter_first (hf : Key c f) (hu : ReadyVector c u) :
    Q c (fun a => (dualParameters (f a) (u a)).1) := by
  refine Fast.optionElim hf (fun a p => Binary.rational (dualParameters p (u a)).1)
    (Q.const c 1) ?_
  intro β d r hr i hi
  exact (hu.pull hr).get (Key.none d (fun z => Fin (m (r z))))

private theorem dualParameter_second (hm : Enum c (fun a => Fin (m a)))
    (hf : Key c f) (hu : ReadyVector c u) :
    ReadyVector c (fun a => (dualParameters (f a) (u a)).2) := by
  refine assembleVector hm _ ?_
  intro β d r hr i hi
  have hx := (hu.pull hr).get hi.some
  refine Fast.optionElim (hf.pull hr)
    (fun z p => Binary.rational ((dualParameters p (u (r z))).2 (i z))) hx ?_
  intro γ e t ht j hj
  exact Q.chooseEq (hi.pull ht) hj.fst (Q.sign hj.snd) (hx.pull ht)

private theorem dualInterval (hD : Q c (fun a => faceD (A a) (b a) (X a)))
    (hf : Key c f) {i : ∀ a, Option (Fin (m a))} (hi : Key c i) :
    let D (a) := faceD (A a) (b a) (X a)
    let bounds (a : α) : ℚ × ℚ :=
      if i a = dualSlot (f a) then (-(2 * D a), 2 * D a)
      else (i a).elim (0, 1) (fun _ => (-1, 1))
    Q c (fun a => (bounds a).1) ∧ Q c (fun a => (bounds a).2) := by
  have hl : Q c (fun a => (i a).elim 0 (fun _ => -1)) := by
    refine Fast.optionElim hi (fun _ j => Binary.rational (j.elim 0 (fun _ => -1)))
      (Q.const c 0) ?_
    intro β d r hr j hj
    exact Q.const d (-1)
  have hr := (Q.const c 2).mul hD
  constructor
  · apply (Q.chooseEq hi hf.dualSlot hr.neg hl).congr
    intro a
    dsimp only
    split
    · rfl
    · cases i a <;> rfl
  · apply (Q.chooseEq hi hf.dualSlot hr (Q.const c 1)).congr
    intro a
    dsimp only
    split
    · rfl
    · cases i a <;> rfl

variable [ListOps]

theorem dualSlack_fast
    (hn : Enum c (fun a => Fin (n a))) (hm : Enum c (fun a => Fin (m a)))
    (hA : ReadyMatrix c A) (hX : ReadyFamily c X)
    (hD : Q c (fun a => faceD (A a) (b a) (X a))) (hf : Key c f)
    (hu : ReadyVector c u) :
    ReadyMatrix c (fun a => dualSlackRat (A a) (b a) (X a) (f a) (u a)) := by
  let D (a : α) := faceD (A a) (b a) (X a)
  let R (a : α) (i : Option (Fin (m a))) : ℚ × ℚ :=
    if i = dualSlot (f a) then (-(2 * D a), 2 * D a)
    else i.elim (0, 1) (fun _ => (-1, 1))
  let s (a : α) (p : Option (Fin (m a)) × Bool) :=
    if p.2 then (R a p.1).2 - u a p.1 else u a p.1 - (R a p.1).1
  have hs : ReadyVector c s := by
    refine assembleVector (hm.option.prod (Enum.bool c)) s ?_
    intro β d r hr p hp
    obtain ⟨hl,hh⟩ := dualInterval (hD.pull hr) (hf.pull hr) hp.fst
    have hv := (hu.pull hr).get hp.fst
    exact Q.select hp.snd (hh.sub hv) (hv.sub hl)
  let z (a) := dualParameters (f a) (u a)
  have hx := dualParameter_second hm hf hu
  have ht := dualParameter_first hf hu
  have hw := hu.get hf.dualSlot
  have hM : ReadyMatrix c (fun a => (z a).1 • A a + (∑ i, (z a).2 i • X a i) -
      u a (dualSlot (f a)) • (1 : Matrix (Fin (n a)) (Fin (n a)) ℚ)) := by
    refine assembleMatrix hn _ ?_
    intro β d r hr i j hi hj
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (((ht.pull hr).mul ((hA.pull hr).get hi hj)).add
      (Q.pencilEntry (hm.pull hr) (hx.pull hr) (hX.pull hr) hi hj)).sub
      ((hw.pull hr).mul (Q.eye hi hj))
  exact assembleBlock hn (hm.option.prod (Enum.bool c)) hM hs

theorem dualSlice_fast
    (hn : Enum c (fun a => Fin (n a))) (hm : Enum c (fun a => Fin (m a)))
    (hA : ReadyMatrix c A) (hX : ReadyFamily c X)
    (hD : Q c (fun a => faceD (A a) (b a) (X a))) (hf : Key c f) :
    Fast c (fun a => slice (dualSlice (A a) (b a) (X a) (f a))) := by
  let lo (a : α) (i : Option (Fin (m a))) : DualIndex (n a) (m a) := .inr (i, false)
  let o (a : α) : DualIndex (n a) (m a) := .inr (dualSlot (f a), true)
  have hl : ReadyIndex c lo := by
    intro β d r hr i hi
    exact (hi.prod (Key.bool d false)).inr (fun z => Fin (n (r z)))
  have ho : Key c o := (hf.dualSlot.prod (Key.bool c true)).inr (fun a => Fin (n a))
  have hc : ReadyVector c (fun a => dualCenterRat (A a) (b a) (X a) (f a)) := by
    refine assembleVector hm.option _ ?_
    intro β d r hr i hi
    have hmid : Q d (fun z => (i z).elim (1/2) (fun _ => 0)) := by
      refine Fast.optionElim hi (fun _ j => Binary.rational (j.elim (1/2) (fun _ => 0)))
        (Q.const d (1/2)) ?_
      intro γ e t ht j hj
      exact Q.const e 0
    exact Q.chooseEq hi (hf.dualSlot.pull hr) (hD.center.pull hr) hmid
  have hs : ReadyMap c (fun a => dualSlackRat (A a) (b a) (X a) (f a)) := by
    intro β d r hr v hv
    exact dualSlack_fast (hn.pull hr) (hm.pull hr) (hA.pull hr) (hX.pull hr)
      (hD.pull hr) (hf.pull hr) hv
  exact assembleSlice hm.option (hn.sum (hm.option.prod (Enum.bool c))) hs hl hc ho hD

end SmoothedSDP.Uniform
