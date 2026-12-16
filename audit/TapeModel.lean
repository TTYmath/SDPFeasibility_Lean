import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Basic

/-!
# A deterministic multitape machine with integer addresses

This semantics is independent of the SDP formalization. The only input
to the transition table is the finite control state and one scanned
symbol per tape. A halting transition returns one bit and takes one step.
-/

namespace Fidelity

/-- The third symbol, `none`, is blank. -/
abbrev Letter := Option Bool

inductive Motion where
  | left
  | stay
  | right

def Motion.displacement : Motion → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- A tape with a distinguished head and one cell at each integer position. -/
structure Strip where
  head : ℤ
  cell : ℤ → Letter

def Strip.load (x : List Bool) : Strip :=
  ⟨0, fun j => if j < 0 then none else x[j.toNat]?⟩

/-- Change just the cell under the head, then move by at most one. -/
def Strip.update (s : Strip) (cmd : Letter × Motion) : Strip :=
  ⟨s.head + cmd.2.displacement, fun j => if j = s.head then cmd.1 else s.cell j⟩

/-- The numbers of states and tapes are part of the device and fixed
before its input. A transition can either halt or update each tape. -/
structure Device where
  State : Type
  Tape : Type
  [finiteState : Fintype State]
  [finiteTape : Fintype Tape]
  [decTape : DecidableEq Tape]
  start : State
  input : Tape
  next : State → (Tape → Letter) → Bool ⊕ (State × (Tape → Letter × Motion))

attribute [instance] Device.finiteState Device.finiteTape Device.decTape

/-- Fuel is external to the transition table. Zero fuel executes no step. -/
def evaluate (D : Device) : ℕ → D.State → (D.Tape → Strip) → Option Bool
  | 0, _, _ => none
  | k + 1, q, v =>
    match D.next q (fun i => (v i).cell (v i).head) with
    | .inl r => some r
    | .inr (q', cmd) => evaluate D k q' (fun i => (v i).update (cmd i))

/-- Only the designated input tape is initially populated. -/
def run (D : Device) (x : List Bool) (t : ℕ) : Option Bool :=
  evaluate D t D.start (fun i => Strip.load (if i = D.input then x else []))

/-- The device returns `r` within `t` transitions and cannot halt earlier. -/
def First (D : Device) (x : List Bool) (t : ℕ) (r : Bool) : Prop :=
  run D x t = some r ∧ ∀ k < t, run D x k = none

end Fidelity
