import SmoothedSDP.Race
import SmoothedSDP.Preliminary

/-!
# A decision procedure from deterministic subroutines

The state at a given round is defined by iteration of one transition.
The time functions in the analysis do not enter the procedure.
-/
namespace SmoothedSDP.Schedule

variable {σ τ : Type}

structure Approximator (σ : Type) where
  init : ℕ → σ
  tick : ℕ → σ → σ
  poll : ℕ → σ → Option ℚ

def Approximator.Valid (a : Approximator σ) (time : ℕ → ℕ) (est : ℕ → ℚ) : Prop :=
  (∀ j t, t < time j → a.poll j ((a.tick j)^[t] (a.init j)) = none) ∧
  ∀ j, a.poll j ((a.tick j)^[time j] (a.init j)) = some (est j)

def Approximator.stages (a : Approximator σ) (dual : Bool) : Stages σ where
  init := a.init
  tick := a.tick
  poll j u := (a.poll j u).map fun q => signReply dual (fun _ => q) j

theorem Approximator.Valid.stages {a : Approximator σ} {time : ℕ → ℕ} {est : ℕ → ℚ}
    (h : a.Valid time est) (dual : Bool) :
    (a.stages dual).Valid time (signReply dual est) := by
  constructor
  · intro j t ht
    simp only [Approximator.stages, h.1 j t ht, Option.map_none]
  · intro j
    simp only [Approximator.stages, h.2 j, Option.map_some]
    rfl

def transition (s : Stages σ) (x : ExactRun τ) (p : Stages.State σ × τ) :=
  (s.step p.1, x.tick p.2)

def runAt (s : Stages σ) (x : ExactRun τ) (r : ℕ) : Option Bool :=
  let p := (transition s x)^[r] (s.initial, x.init)
  match x.poll p.2 with
  | some b => some b
  | none => p.1.previous

theorem runAt_eq (s : Stages σ) (x : ExactRun τ) : runAt s x = race s x := by
  funext r
  have hs : (transition s x)^[r] (s.initial, x.init) = (s.state r, x.tick^[r] x.init) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, Stages.state_succ, Function.iterate_succ_apply']
      rfl
  unfold runAt
  rw [hs]
  rfl

/-- A preliminary success returns true immediately. Otherwise the scheduler
starts both subroutines on the realized data. -/
def decideAt {n m : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (dual : Bool)
    (a : Approximator σ) (x : ExactRun τ) (r : ℕ) : Option Bool :=
  if preliminary A₀ b dual then some true else runAt (a.stages dual) x r

end SmoothedSDP.Schedule
