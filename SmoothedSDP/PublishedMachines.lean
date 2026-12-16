import SmoothedSDP.UniformImplementation
import SmoothedSDP.UniformDualGrid
import SmoothedSDP.WordAggregate
import SmoothedSDP.WordScalar
import SmoothedSDP.ReadRational

/-!
# Constructing the ordinary-input algorithms from the external machines

All list, parsing, indexing, arithmetic, and looping hypotheses of the
uniformity proofs are discharged here. The only numerical primitive is a
polynomial-time rational determinant, also used on 2 by 2 matrices.
-/
noncomputable section
namespace SmoothedSDP.Uniform
open Tape

theorem arithmeticOfDet [Closure] (det : RationalDet) : Arithmetic := by
  have ha := Scalar.add det
  have hm := Scalar.mul det
  have hs := Words.sum ha
  exact ⟨Scalar.rat hs,ha,Scalar.sub det,hm,Scalar.div det Words.inverse,hs,Words.prod hm⟩

variable {h : ℕ} {R : Responses h}

/-- The implementation used to be a hypothesis in the binary theorem. -/
theorem build_implementation (det : RationalDet) (p : Published R) :
    ∃ d, Nonempty (Implementation R.full d) := by
  letI : Closure := closure
  letI : Arithmetic := arithmeticOfDet det
  letI : Basic := basicOfArithmetic
  letI : ListOps := listOps
  letI : ReadOps := readOps
  letI : DetArithmetic := ⟨Words.denominator,det⟩
  letI : DualOps := dualOps
  exact p.implementation

def precisionInput (z : Instance × ℕ) := pair z.1.code (Binary.unary z.2)

def precisionContext : Ctx (Instance × ℕ) where
  input := precisionInput
  size z := z.1.size + z.2
  two z := z.1.size_ge.trans (Nat.le_add_right _ _)
  bound := by
    refine ⟨3,fun z => ?_⟩
    have hz := z.1.size_ge
    rw [precisionInput, pair_length,Instance.code_length]
    simp only [Binary.unary, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil]
    have hl : 2 ≤ z.1.size + z.2 := by omega
    rw [pow_succ]
    exact (show _ ≤ 2 ^ 2 * (z.1.size + z.2) by omega).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl _))

/-- Uniform approximation at an arbitrary unary precision on the same
binary input format. The output is a self-delimiting rational word. -/
theorem build_approximation (det : RationalDet) (p : WeakPrograms R) (dual : Bool) :
    ∃ (D : T) (d : ℕ), ∀ (a : Instance) (k : ℕ),
      Runs D (pair a.code (Binary.unary k)) ((a.size+k)^d)
        (Binary.rational (Work.estimate R.full a.A a.b a.X dual k)) := by
  letI : Closure := closure
  letI : Arithmetic := arithmeticOfDet det
  letI : Basic := basicOfArithmetic
  letI : ListOps := listOps
  letI : ReadOps := readOps
  have hx : Fast precisionContext
      (fun z => pair (Binary.encode z.1.A z.1.b z.1.X) (Binary.unary z.2)) :=
    Fast.input precisionContext
  obtain ⟨hn,hm,hA,hb,hX⟩ := parse_ready hx.first
  have hk : N precisionContext Prod.snd := hx.second
  obtain ⟨M,k,hM⟩ := p.approximate hn hm hk hA hb hX (fun z => z.1.hX)
    (fun z => z.1.h₀) dual
  exact ⟨M,k,fun a t => hM (a,t)⟩

end SmoothedSDP.Uniform
