import SmoothedSDP.Doubling

/-!
# Serial machine for approximation stages

The state records the active stage, its local computation and the answer
emitted on the last round. The machine does not consult a time bound.
-/

namespace SmoothedSDP.Schedule

/-- A poll yields `none` while running, `some none` for an inconclusive
stage and `some (some b)` for a stage that answers `b`. -/
structure Stages (σ : Type) where
  init : ℕ → σ
  tick : ℕ → σ → σ
  poll : ℕ → σ → Option (Option Bool)

namespace Stages
variable {σ : Type}

/-- The external timing and result specification for each stage. -/
def Valid (s : Stages σ) (time : ℕ → ℕ) (out : ℕ → Option Bool) : Prop :=
  (∀ j t, t < time j → s.poll j ((s.tick j)^[t] (s.init j)) = none) ∧
  ∀ j, s.poll j ((s.tick j)^[time j] (s.init j)) = some (out j)

structure State (σ : Type) where
  stage : ℕ
  current : σ
  previous : Option Bool

def initial (s : Stages σ) : State σ := ⟨0, s.init 0, none⟩

/-- A completed stage uses one round to emit its result and initialize
the next stage, even when its local computation took zero steps. -/
def step (s : Stages σ) (x : State σ) : State σ :=
  match s.poll x.stage x.current with
  | none => ⟨x.stage, s.tick x.stage x.current, none⟩
  | some z => ⟨x.stage + 1, s.init (x.stage + 1), z⟩

def state (s : Stages σ) (r : ℕ) : State σ := s.step^[r] s.initial

def atRound (s : Stages σ) (r : ℕ) : Option Bool := (s.state r).previous

end Stages
end SmoothedSDP.Schedule
