import SmoothedSDP.UniformLength
import SmoothedSDP.UniformWeak
import SmoothedSDP.UniformPSD

/-! A sign phase with no precision advice. Work.fast defines its value on
an ordinary input. A machine computing that value is constructed here. -/
namespace SmoothedSDP.Uniform
open Tape

def answer : Option Bool → W
  | none => []
  | some b => [b]

@[simp] theorem answer_head (x : Option Bool) : (answer x).head? = x := by
  cases x <;> rfl

variable {α : Type} {c : Ctx α} {w : α → W} {q : α → ℚ}
  {n m k : α → ℕ} [Closure] [Basic]

theorem request [ReadOps] (hw : Fast c w) : N c (fun a => requestBits (w a).length) := by
  have ht : N c (fun _ => 2) := Fast.const _ (Binary.unary 2)
  exact (ht.mul hw.count).pow (6 * 266)

theorem Q.tol (hk : N c k) : Q c (fun a => tolerance (k a)) := by
  have ht := Q.prod hk.fin (fun _ _ => (2 : ℚ)⁻¹) fun _ _ _ _ => Q.const _ _
  refine ht.congr fun a => ?_
  simp [tolerance]

theorem Q.cert (hq : Q c q) (hk : N c k) (dual : Bool) :
    Fast c (fun a => answer (Work.certify dual (q a) (k a))) := by
  have h : Fast c (fun a => [if dual then decide (0 < q a) else decide (q a < 0)]) := by
    cases dual
    · exact hq.negative
    · exact (Q.const c 0).lt hq
  refine (((Q.tol hk).lt hq.abs).cond h (Fast.const _ [])).congr ?_
  intro a
  simp only [Work.certify, decide_eq_true_eq]
  rcases lt_or_ge (tolerance (k a)) |q a| with ha|ha
  · rw [if_pos ha, if_neg ha.not_ge]; rfl
  · rw [if_neg ha.not_gt, if_pos ha]; rfl

variable {h : ℕ} {R : Responses h}
  {A : ∀ a, Matrix (Fin (n a)) (Fin (n a)) ℚ}
  {b : ∀ a, Fin (m a) → ℚ} {X : ∀ a, RatTuple (n a) (m a)}
  [∀ a, NeZero (n a)] [∀ a, NeZero (m a)]
  [ReadOps] [ListOps]

theorem Published.front (p : WeakPrograms R)
    (hw : Fast c (fun a => Binary.encode (A a) (b a) (X a)))
    (hX' : ∀ a i, (realTuple (X a) i).IsHermitian)
    (h₀ : ∀ a, ((A a).map (Rat.cast : ℚ → ℝ)).IsHermitian) (dual : Bool) :
    Fast c (fun a => answer (Work.fast R.full (A a) (b a) (X a) dual)) := by
  obtain ⟨hn,hm,hA,hb,hX⟩ := parse_ready hw
  have hk : N c (fun a => requestBits (denseSize (A a) (b a) (X a))) := by
    simpa only [Binary.encode_length] using request hw
  have ht := quick_without_pk (R := R) hn hm hA hb h₀ dual
  have hf := p.approximate hn hm hk hA hb hX hX' h₀ dual
  refine (ht.cond (Fast.const _ [true]) (hf.cert hk dual)).congr ?_
  intro a
  simp only [Work.fast]
  split <;> rfl

end SmoothedSDP.Uniform
