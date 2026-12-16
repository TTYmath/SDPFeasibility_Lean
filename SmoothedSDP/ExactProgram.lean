import SmoothedSDP.ExactProgramValue
import SmoothedSDP.ExactGeometryBase
import SmoothedSDP.SeparateLemma
import SmoothedSDP.WeakMachine

/-!
# A uniform binary program for either bordered pencil

The nonzero gap is needed only to prove correctness of the Boolean decision.
All precision requests are generated from the ordinary binary input.
-/

noncomputable section
namespace SmoothedSDP.Exact
open Uniform Tape

/-- Uniform approximation with a supplied dyadic parameter and unary precision. -/
theorem value_program {α : Type} {ctx : Ctx α} {n m k : α → ℕ}
    [∀ a, NeZero (m a)]
    {A : ∀ a, Matrix (Fin (n a)) (Fin (n a)) ℚ}
    {b : ∀ a, Fin (m a) → ℚ} {X : ∀ a, RatTuple (n a) (m a)} {t : α → ℚ}
    (dual : Bool) (hn : N ctx n) (hm : N ctx m) (hk : N ctx k)
    (hA : ReadyMatrix ctx A) (hb : ReadyVector ctx b) (hX : ReadyFamily ctx X)
    (ht : Q ctx t)
    (hX' : ∀ a i, (realTuple (X a) i).IsHermitian)
    (h₀ : ∀ a, ((A a).map (Rat.cast : ℚ → ℝ)).IsHermitian) :
    ∃ q : α → ℚ, Q ctx q ∧ ∀ a, |(q a : ℝ) -
      val ((A a).map (Rat.cast : ℚ → ℝ)) (fun i => (b a i : ℝ)) (realTuple (X a)) dual
        (t a : ℝ)| ≤ ((2 : ℝ) ^ k a)⁻¹ := by
  letI : Closure := closure
  letI : NatOps := natOps
  letI : Arithmetic := arithmetic
  letI : Basic := basicOfArithmetic
  letI : ListOps := listOps
  let B a := base (A a) dual (t a)
  let Y a := rows (b a) (X a) dual (t a)
  have hB : ReadyMatrix ctx B := ready_base hn hA dual ht
  have hY : ReadyFamily ctx Y := ready_rows hn hm hb hX dual ht
  have hB' (a) : ((B a).map (Rat.cast : ℚ → ℝ)).IsHermitian := by
    unfold B
    rw [cast_base]
    exact base_symm (h₀ a) dual _
  have hY' (a i) : (realTuple (Y a) i).IsHermitian := by
    unfold Y
    rw [cast_rows]
    exact rows_symm _ (hX' a) dual _ i
  obtain ⟨h,R,_,p⟩ := Solver.faces weak_machine
  have hD := Uniform.scale hn.succ hm hB hb hY
  have hf := Key.none ctx (fun a => PrimalFace (m a))
  refine ⟨_, p.dualFace hn.succ hm hk hB hY hY' hB' hD hf, ?_⟩
  intro a
  have he := box_estimate R.full.weak (B a) (b a) (Y a) (hB' a) (hY' a) (k a)
  unfold B Y at he
  rw [cast_base, cast_rows] at he
  exact he

/-- The time scale itself can be computed in unary without precision advice. -/
theorem test_size_program (c : ℕ) :
    N Solver.ctx (fun a => testSize a.n a.m a.size c) := by
  letI : Closure := closure
  letI : NatOps := natOps
  letI : Arithmetic := arithmetic
  letI : Basic := basicOfArithmetic
  letI : ListOps := listOps
  letI : ReadOps := readOps
  letI : DetArithmetic := ⟨Words.denominator, rationalDet⟩
  letI : DualOps := dualOps
  have hx : Fast Solver.ctx (fun a => Binary.encode a.A a.b a.X) := Fast.input _
  obtain ⟨hn,hm,_⟩ := parse_ready hx
  have hp : N Solver.ctx (fun a => a.n ^ a.m) := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using (Enum.grid hn hm Solver.exp_le).count
  have hs : N Solver.ctx Instance.size := by
    exact hx.count.congr fun a => congrArg Binary.unary a.code_length
  exact (hp.mul hs).pow c

/-- Correctness uses only the fixed-scale sign equivalence and the nonzero gap. -/
theorem program (dual : Bool) (c d : ℕ)
    (h : ∀ a : Instance, a.m < a.n * (a.n + 1) / 2 →
      let t := tiny (testSize a.n a.m a.size c)
      let z := val (a.A.map (Rat.cast : ℚ → ℝ)) (fun i => (a.b i : ℝ)) (realTuple a.X) dual t
      (feasible (realTuple a.X) (a.A.map (Rat.cast : ℚ → ℝ))
        (fun i => (a.b i : ℝ)) dual ↔ good dual z) ∧
      (z ≠ 0 → (tiny (testSize a.n a.m a.size d) : ℝ) ≤ |z|)) :
    Decision dual := by
  letI : Closure := closure
  letI : NatOps := natOps
  letI : Arithmetic := arithmetic
  letI : Basic := basicOfArithmetic
  letI : ListOps := listOps
  letI : ReadOps := readOps
  have hx : Fast Solver.ctx (fun a => Binary.encode a.A a.b a.X) := Fast.input _
  obtain ⟨hn,hm,hA,hb,hX⟩ := parse_ready hx
  have hk := test_size_program d
  obtain ⟨q,hq,hq'⟩ := value_program dual hn hm hk.succ.succ hA hb hX
    (Q.tol (test_size_program c)) Instance.hX Instance.h₀
  obtain ⟨M,e,hM⟩ := ready_verdict dual hq hk
  refine ⟨finish (fun x => x.getD false) M,e,?_⟩
  intro n m _ _ A b X hX' h₀ h₂ hdim
  let a : Instance := ⟨n,m,A,b,X,h₂,NeZero.pos m,hX',h₀⟩
  obtain ⟨hs,hg⟩ := h a hdim
  exact ⟨_, finish_runs (fun x => x.getD false) (hM a),
    (verdict_correct dual (hq' a) hg).trans hs.symm⟩

end SmoothedSDP.Exact
