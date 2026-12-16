import SmoothedSDP.UniformInstance

/-!
# Discharging both phase implementations

The polynomial exponent obtained for a phase is independent of every
ordinary input. An upper bound common to the two phases and both Boolean
choices is taken only after the four machines have been obtained.
-/
noncomputable section
namespace SmoothedSDP.Uniform
open Tape Work Instance
variable {h : ℕ} {R : Responses h} [Closure] [Basic] [ListOps] [ReadOps]

theorem Published.front_machine (p : WeakPrograms R) (dual : Bool) :
    ∃ (F : BitMachine.Machine (Option Bool)) (k : ℕ), ∀ a : Instance,
      BitMachine.Runs F a.code (a.frontTime R dual ^ k)
        (Work.front R.full a.A a.b a.X dual).1 := by
  have hx : Fast (frontCtx R dual) (fun a => Binary.encode a.A a.b a.X) :=
    Fast.input (frontCtx R dual)
  obtain ⟨M,k,hM⟩ := Published.front p hx Instance.hX Instance.h₀ dual
  refine ⟨finish id M,k,fun a => ?_⟩
  have ht := finish_runs id (hM a)
  rw [answer_head,id_eq] at ht
  rw [(front_spec R.full a.A a.b a.X dual).1]
  exact ht

theorem Published.back_program [DualOps] (hh : 1 ≤ h) (dual : Bool) (p : BySide R dual) :
    Fast (backCtx R dual) (fun a => [exactAnswer R.full a.A a.b a.X dual]) := by
  have hx : Fast (backCtx R dual) (fun a => Binary.encode a.A a.b a.X) :=
    Fast.input (backCtx R dual)
  obtain ⟨hn,hm,hA,hb,hX⟩ := parse_ready hx
  cases dual with
  | false =>
    exact Published.primal (ans := R.pk) p hn hm hb hX Instance.hn Instance.hm Instance.hX
      ((Poly.size _).mono fun a => pk_le R a hh)
  | true =>
    have hd := Published.dual (ans := R.qe) p hn hm hA hX Instance.hn Instance.hm
      ((Poly.size _).mono fun a => qe_le R a)
    refine hd.congr ?_
    intro a
    simp only [exactAnswer, if_true, QE.readout_eq]
    rfl

theorem Published.back_machine [DualOps] (hh : 1 ≤ h) (dual : Bool) (p : BySide R dual) :
    ∃ (E : BitMachine.Machine Bool) (k : ℕ), ∀ a : Instance,
      BitMachine.Runs E a.code (a.backTime R dual ^ k)
        (back R.full a.A a.b a.X dual).1 := by
  obtain ⟨M,k,hM⟩ := Published.back_program hh dual p
  refine ⟨finish (fun x => x.getD false) M,k,fun a => ?_⟩
  rw [back_spec]
  exact finish_runs (fun x => x.getD false) (hM a)

theorem Published.implementation [DualOps] (p : Published R) :
    ∃ d, Nonempty (Implementation R.full d) := by
  choose F i hi using Published.front_machine p.faces
  choose E j hj using fun s => Published.back_machine p.positive s (p.side s)
  let d := i false + i true + j false + j true + 1
  have hf (s : Bool) : i s ≤ d := by unfold d; cases s <;> omega
  have he (s : Bool) : j s ≤ d := by unfold d; cases s <;> omega
  refine ⟨d,⟨⟨Nat.succ_pos _,F,E,?_,?_⟩⟩⟩
  · intro n m _ _ A b X dual hn hX h₀
    let a : Instance := ⟨n,m,A,b,X,hn,NeZero.pos m,hX,h₀⟩
    have ht : 0 < a.frontTime R dual := lt_of_lt_of_le
      ((by decide : 0 < 2).trans_le a.size_ge) (front_le R dual a)
    exact (hi dual a).mono (Nat.pow_le_pow_right ht (hf dual))
  · intro n m _ _ A b X dual hn hX h₀
    let a : Instance := ⟨n,m,A,b,X,hn,NeZero.pos m,hX,h₀⟩
    have ht : 0 < a.backTime R dual := lt_of_lt_of_le
      ((by decide : 0 < 2).trans_le a.size_ge) (back_le R dual a)
    exact (hj dual a).mono (Nat.pow_le_pow_right ht (he dual))

end SmoothedSDP.Uniform
