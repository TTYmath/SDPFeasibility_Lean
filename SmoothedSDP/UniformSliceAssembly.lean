import SmoothedSDP.UniformSliceMatrix
import SmoothedSDP.UniformSliceCode

/-!
# Uniform elimination of the free coordinates

Generate a trace equation for each pair of matrix indices. Evaluation
of the slack map is used at the origin, the center, and the coordinate
vectors. The same construction works for both face types.
-/

namespace SmoothedSDP.Uniform
open Tape Matrix

variable {α : Type} {c : Ctx α}
  {I J : α → Type} [∀ a, Code (I a)] [∀ a, Code (J a)]

def ReadyMap (c : Ctx α) (F : ∀ a, (I a → ℚ) → Matrix (J a) (J a) ℚ) : Prop :=
  ∀ ⦃β : Type⦄ ⦃d : Ctx β⦄ (r : β → α), Pull d c r → ∀ u : ∀ b, I (r b) → ℚ,
    ReadyVector d u → ReadyMatrix d (fun b => F (r b) (u b))

def ReadyIndex (c : Ctx α) (l : ∀ a, I a → J a) : Prop :=
  ∀ ⦃β : Type⦄ ⦃d : Ctx β⦄ (r : β → α), Pull d c r → ∀ i : ∀ b, I (r b),
    Key d i → Key d (fun b => l (r b) (i b))

variable {F : ∀ a, (I a → ℚ) → Matrix (J a) (J a) ℚ} {l : ∀ a, I a → J a}

variable [Closure]

theorem ReadyMap.pull (h : ReadyMap c F) {β : Type} {d : Ctx β} {r : β → α} (hr : Pull d c r) :
    ReadyMap d (fun b => F (r b)) :=
  by intro γ e s hs; exact h _ (hr.trans hs)

theorem ReadyIndex.pull (h : ReadyIndex c l) {β : Type} {d : Ctx β} {r : β → α} (hr : Pull d c r) :
    ReadyIndex d (fun b => l (r b)) :=
  by intro γ e s hs; exact h _ (hr.trans hs)

variable [Basic]
  [∀ a, DecidableEq (I a)] [∀ a, DecidableEq (J a)]

theorem Q.unitEntry {i j k u : ∀ a, J a} (hi : Key c i) (hj : Key c j)
    (hk : Key c k) (hu : Key c u) :
    Q c (fun a => Weak.unit (i a) (j a) (k a) (u a)) := by
  simp only [Weak.unit, Matrix.of_apply, ite_and]
  exact chooseEq hk hi (chooseEq hu hj (Q.const c 1) (Q.const c 0)) (Q.const c 0)

theorem Q.symmEntry {i j k u : ∀ a, J a} (hi : Key c i) (hj : Key c j)
    (hk : Key c k) (hu : Key c u) :
    Q c (fun a => Weak.symmetricUnit (i a) (j a) (k a) (u a)) := by
  simp only [Weak.symmetricUnit, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  exact (Q.const c (1/2)).mul ((unitEntry hi hj hk hu).add (unitEntry hj hi hk hu))

omit [Basic] [Closure] in
private theorem same_context (c : Ctx α) : Pull c c id := ⟨Fast.input c, fun _ => rfl⟩

omit [∀ a, DecidableEq (I a)] [∀ a, DecidableEq (J a)] in
theorem ReadyMap.origin (h : ReadyMap c F) (hi : Enum c I) :
    ReadyMatrix c (fun a => F a 0) := by
  refine h id (same_context c) (fun _ => 0) (assembleVector hi _ ?_)
  intro β d r hr i hk
  exact Q.const d 0

omit [∀ a, DecidableEq (J a)] in
theorem ReadyMap.direction (h : ReadyMap c F) (hi : Enum c I)
    {i : ∀ a, I a} {u v : ∀ a, J a} (hk : Key c i) (hu : Key c u) (hv : Key c v) :
    Q c (fun a => Weak.directions (F a) (i a) (u a) (v a)) := by
  have hsingle : ReadyVector c (fun a => Pi.single (i a) (1 : ℚ)) := by
    refine assembleVector hi _ ?_
    intro β d r hr j hj
    simp only [Pi.single_apply]
    exact Q.chooseEq hj (hk.pull hr) (Q.const d 1) (Q.const d 0)
  simp only [Weak.directions, Matrix.sub_apply]
  exact ((h id (same_context c) _ hsingle).get hu hv).sub ((h.origin hi).get hu hv)

variable [∀ a, Fintype (I a)]

theorem ReadyMap.equation (h : ReadyMap c F) (hi : Enum c I)
    (hl : ReadyIndex c l) {p : ∀ a, J a × J a} {u v : ∀ a, J a}
    (hp : Key c p) (hu : Key c u) (hv : Key c v) :
    Q c (fun a => Weak.equation (F a) (l a) (p a) (u a) (v a)) := by
  simp only [Weak.equation, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine (Q.symmEntry hp.fst hp.snd hu hv).sub (Q.sum hi _ ?_)
  intro β d r hr i hk
  have hli := hl r hr i hk
  exact ((h.pull hr).direction (hi.pull hr) hk (hp.fst.pull hr) (hp.snd.pull hr)).mul
    (Q.unitEntry hli hli (hu.pull hr) (hv.pull hr))

omit [∀ a, DecidableEq (J a)] in
theorem ReadyMap.constant (h : ReadyMap c F) (hi : Enum c I)
    (hl : ReadyIndex c l) {p : ∀ a, J a × J a} (hp : Key c p) :
    Q c (fun a => Weak.constant (F a) (l a) (p a)) := by
  unfold Weak.constant
  refine ((h.origin hi).get hp.fst hp.snd).sub (Q.sum hi _ ?_)
  intro β d r hr i hk
  have hli := hl r hr i hk
  exact (((h.origin hi).pull hr).get hli hli).mul
    ((h.pull hr).direction (hi.pull hr) hk (hp.fst.pull hr) (hp.snd.pull hr))

theorem assembleSlice [ListOps] (hi : Enum c I) (hj : Enum c J)
    {center : ∀ a, I a → ℚ} {o : ∀ a, J a} {D : α → ℚ}
    (h : ReadyMap c F) (hl : ReadyIndex c l) (hc : ReadyVector c center)
    (ho : Key c o) (hD : Q c D) :
    Fast c (fun a => slice (Weak.makeSlice (F a) (l a) (center a) (o a) (D a))) := by
  have hA : Fast c (fun a => table fun p => mat (Weak.equation (F a) (l a) p)) := by
    refine Fast.tabulate (hj.prod hj) _ ?_
    intro β d r hr p hp
    refine assembleMatrix (hj.pull hr) _ ?_
    intro γ e s hs u v hu hv
    exact (h.pull (hr.trans hs)).equation (hi.pull (hr.trans hs)) (hl.pull (hr.trans hs))
      (hp.pull hs) hu hv
  have hb : ReadyVector c (fun a => Weak.constant (F a) (l a)) := by
    refine assembleVector (hj.prod hj) _ ?_
    intro β d r hr p hp
    exact (h.pull hr).constant (hi.pull hr) (hl.pull hr) hp
  have hO : ReadyMatrix c (fun a => Weak.unit (o a) (o a)) := by
    refine assembleMatrix hj _ ?_
    intro β d r hr u v hu hv
    exact Q.unitEntry (ho.pull hr) (ho.pull hr) hu hv
  have hR : Q c (fun a => 5 * D a ^ 3) := by
    simp only [pow_succ, pow_zero, one_mul]
    exact (Q.const c 5).mul ((hD.mul hD).mul hD)
  exact Fast.pair (h id (same_context c) _ hc) (Fast.pair hA (Fast.pair hb
    (Fast.pair hO (Fast.pair (Q.const c (1/4)) (Fast.pair hR (Fast.const c []))))))

end SmoothedSDP.Uniform
