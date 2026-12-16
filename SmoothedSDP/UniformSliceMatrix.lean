import SmoothedSDP.UniformTab
import SmoothedSDP.UniformSum
import SmoothedSDP.WeakRational

/-!
# Uniform assembly of rational matrices

Nested tables encode matrices on the varying finite index sets. The
entrywise criterion permits a common parameter and two chosen indices
in each computation.
-/

namespace SmoothedSDP.Uniform
open Tape Matrix

variable {α : Type} {c : Ctx α}
  {I J : α → Type} [∀ a, Code (I a)] [∀ a, Code (J a)]

abbrev ReadyMatrix (c : Ctx α) (M : ∀ a, Matrix (J a) (J a) ℚ) :=
  Fast c (fun a => mat (M a))

abbrev ReadyVector (c : Ctx α) (v : ∀ a, I a → ℚ) :=
  Fast c (fun a => table fun i => Binary.rational (v a i))

variable [Basic] [Closure]

omit [Basic] in
theorem ReadyMatrix.pull {M : ∀ a, Matrix (J a) (J a) ℚ} (h : ReadyMatrix c M)
    {β : Type} {d : Ctx β} {r : β → α} (hr : Pull d c r) :
    ReadyMatrix d (fun b => M (r b)) := Fast.pull (r := r) h hr

omit [Basic] in
theorem ReadyVector.pull {v : ∀ a, I a → ℚ} (h : ReadyVector c v)
    {β : Type} {d : Ctx β} {r : β → α} (hr : Pull d c r) :
    ReadyVector d (fun b => v (r b)) := Fast.pull (r := r) h hr

theorem ReadyVector.get {v : ∀ a, I a → ℚ} (h : ReadyVector c v)
    {i : ∀ a, I a} (hi : Key c i) : Q c (fun a => v a (i a)) :=
  Fast.lookup (f := fun a j => Binary.rational (v a j)) (i := i) h hi

theorem ReadyMatrix.get {M : ∀ a, Matrix (J a) (J a) ℚ} (h : ReadyMatrix c M)
    {i j : ∀ a, J a} (hi : Key c i) (hj : Key c j) : Q c (fun a => M a (i a) (j a)) := by
  change Fast c (fun a => table fun i => table fun j => Binary.rational (M a i j)) at h
  have hrow := Fast.lookup (f := fun a k => table fun l => Binary.rational (M a k l))
    (i := i) h hi
  exact Fast.lookup (f := fun a l => Binary.rational (M a (i a) l)) (i := j) hrow hj

section
variable {n m : α → ℕ} {X : ∀ a, Fin (m a) → Matrix (Fin (n a)) (Fin (n a)) ℚ}

abbrev ReadyFamily (c : Ctx α)
    (X : ∀ a, Fin (m a) → Matrix (Fin (n a)) (Fin (n a)) ℚ) :=
  Fast c (fun a => table fun i => mat (X a i))


omit [Basic] in
theorem ReadyFamily.pull (h : ReadyFamily c X)
    {β : Type} {d : Ctx β} {r : β → α} (hr : Pull d c r) :
    ReadyFamily d (fun z => X (r z)) := Fast.pull (r := r) h hr

theorem ReadyFamily.get (h : ReadyFamily c X) {i : ∀ a, Fin (m a)} (hi : Key c i) :
    ReadyMatrix c (fun a => X a (i a)) :=
  Fast.lookup (f := fun a l => mat (X a l)) (i := i) h hi

end

theorem assembleVector (hi : Enum c I) (v : ∀ a, I a → ℚ)
    (body : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r → ∀ i : ∀ b, I (r b),
      Key d i → Q d (fun b => v (r b) (i b))) :
    ReadyVector c v := by
  exact Fast.tabulate hi (fun a i => Binary.rational (v a i)) body

theorem assembleMatrix (hj : Enum c J) (M : ∀ a, Matrix (J a) (J a) ℚ)
    (body : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
      ∀ i j : ∀ b, J (r b), Key d i → Key d j → Q d (fun b => M (r b) (i b) (j b))) :
    ReadyMatrix c M := by
  refine Fast.tabulate hj (fun a i => table fun j => Binary.rational (M a i j)) ?_
  intro β d r hr i hi
  refine assembleVector (hj.pull hr) (fun b j => M (r b) (i b) j) ?_
  intro γ e s hs j hj'
  exact body _ (hr.trans hs) _ _ (hi.pull hs) hj'


theorem Q.select {b : α → Bool} {x y : α → ℚ} (hb : Key c b) (hx : Q c x) (hy : Q c y) :
    Q c (fun a => if b a then x a else y a) := by
  apply (Fast.cond (b := b) hb hx hy).congr
  intro a
  dsimp only
  split <;> rfl

theorem Q.chooseEq [∀ a, DecidableEq (I a)] {i j : ∀ a, I a} {x y : α → ℚ}
    (hi : Key c i) (hj : Key c j) (hx : Q c x) (hy : Q c y) :
    Q c (fun a => if i a = j a then x a else y a) := by
  apply (Fast.cond (Key.eq hi hj) hx hy).congr
  intro a
  simp only [decide_eq_true_eq]
  split <;> rfl

theorem Q.eye [∀ a, DecidableEq (I a)] {i j : ∀ a, I a} (hi : Key c i) (hj : Key c j) :
    Q c (fun a => (1 : Matrix (I a) (I a) ℚ) (i a) (j a)) := by
  simp only [Matrix.one_apply]
  exact chooseEq hi hj (Q.const c 1) (Q.const c 0)

theorem Q.diagBlock [∀ a, DecidableEq (J a)]
    {M : ∀ a, Matrix (I a) (I a) ℚ} {v : ∀ a, J a → ℚ}
    (hM : ReadyMatrix c M) (hv : ReadyVector c v)
    {i j : ∀ a, I a ⊕ J a} (hi : Key c i) (hj : Key c j) :
    Q c (fun a => fromBlocks (M a) 0 0 (diagonal (v a)) (i a) (j a)) := by
  refine Fast.sumElim hi (fun a k => Binary.rational
    (fromBlocks (M a) 0 0 (diagonal (v a)) k (j a))) ?_ ?_
  · intro β d r hr k hk
    refine Fast.sumElim (hj.pull hr) (fun b l => Binary.rational
      (fromBlocks (M (r b)) 0 0 (diagonal (v (r b))) (.inl (k b)) l)) ?_ ?_
    · intro γ e s hs l hl
      exact (hM.pull (hr.trans hs)).get (hk.pull hs) hl
    · intro γ e s _ l _
      exact Q.const e 0
  · intro β d r hr k hk
    refine Fast.sumElim (hj.pull hr) (fun b l => Binary.rational
      (fromBlocks (M (r b)) 0 0 (diagonal (v (r b))) (.inr (k b)) l)) ?_ ?_
    · intro γ e s _ l _
      exact Q.const e 0
    · intro γ e s hs l hl
      simp only [fromBlocks_apply₂₂, diagonal_apply]
      exact chooseEq (hk.pull hs) hl ((hv.pull (hr.trans hs)).get (hk.pull hs)) (Q.const e 0)

theorem assembleBlock [ListOps] [∀ a, DecidableEq (J a)]
    {M : ∀ a, Matrix (I a) (I a) ℚ} {v : ∀ a, J a → ℚ}
    (hi : Enum c I) (hj : Enum c J) (hM : ReadyMatrix c M) (hv : ReadyVector c v) :
    ReadyMatrix c (fun a => fromBlocks (M a) 0 0 (diagonal (v a))) := by
  refine assembleMatrix (hi.sum hj) _ ?_
  intro β d r hr i j hi hj
  exact Q.diagBlock (hM.pull hr) (hv.pull hr) hi hj

end SmoothedSDP.Uniform
