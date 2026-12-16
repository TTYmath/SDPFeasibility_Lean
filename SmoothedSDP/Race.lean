import SmoothedSDP.StageMachine
import SmoothedSDP.ClockBound

/-!
# Running the approximation stages and the exact test in parallel

The transitions, polls and rational sign tests use no original input length,
grid width, future output or advance knowledge of running times.
-/
namespace SmoothedSDP.Schedule

variable {σ τ : Type}

structure ExactRun (τ : Type) where
  init : τ
  tick : τ → τ
  poll : τ → Option Bool

def ExactRun.atRound (x : ExactRun τ) (r : ℕ) : Option Bool := x.poll (x.tick^[r] x.init)

def ExactRun.Valid (x : ExactRun τ) (E : ℕ) (bit : Bool) : Prop :=
  (∀ r < E, x.atRound r = none) ∧ x.atRound E = some bit

/-- The exact test takes priority on a tie. -/
def race (s : Stages σ) (x : ExactRun τ) (r : ℕ) : Option Bool :=
  match x.atRound r with
  | some b => some b
  | none => s.atRound r

def First (f : ℕ → Option Bool) (r : ℕ) (P : Prop) : Prop :=
  (∀ t < r, f t = none) ∧ ∃ b, f r = some b ∧ (b = true ↔ P)

/-- The sign comparison made at the end of stage j. -/
def signReply (dual : Bool) (est : ℕ → ℚ) (j : ℕ) : Option Bool :=
  if ((2 : ℚ) ^ (2 ^ j : ℕ))⁻¹ < |est j| then
    some (if dual then decide (0 < est j) else decide (est j < 0))
  else none

theorem signReply_some (dual : Bool) (est : ℕ → ℚ) (j : ℕ) (b : Bool) :
    signReply dual est j = some b ↔
      delta j < |(est j : ℝ)| ∧ (b = true ↔ if dual then 0 < (est j : ℝ) else (est j : ℝ) < 0) := by
  have hc : delta j < |(est j : ℝ)| ↔ ((2 : ℚ) ^ (2 ^ j : ℕ))⁻¹ < |est j| := by
    unfold delta
    rw [← Rat.cast_lt (K := ℝ)]
    push_cast
    rfl
  rw [hc]
  unfold signReply
  split
  · rename_i h
    cases dual <;> cases b <;> simp [h]
  · rename_i h
    simp [h]

theorem race_first {s : Stages σ} {x : ExactRun τ} {dual bit : Bool} {est : ℕ → ℚ}
    {time : ℕ → ℕ} {E : ℕ}
    (ha : s.Valid time (signReply dual est)) (he : x.Valid E bit) :
    First (race s x) (rounds (fun j => (est j : ℝ)) time E)
      (answer dual (fun j => (est j : ℝ)) time E (bit = true)) := by
  let a := fun j => (est j : ℝ)
  let r := rounds a time E
  have hr : r ≤ E := rounds_le_exact a time E
  constructor
  · intro t ht
    simp only [race, he.1 t (lt_of_lt_of_le ht hr)]
    cases hs : s.atRound t with
    | none => rfl
    | some b =>
      obtain ⟨j, hj, hout⟩ := (ha.iff t b).mp hs
      have htest := ((signReply_some dual est j b).mp hout).1
      exact absurd ((rounds_le_stage (est := a) time E htest).trans_eq hj) ht.not_ge
  · unfold answer
    dsimp only
    by_cases h : E ≤ r
    · have hEq : rounds a time E = E := le_antisymm hr h
      rw [if_pos h]
      refine ⟨bit, ?_, Iff.rfl⟩
      change race s x (rounds a time E) = some bit
      simp only [race, hEq, he.2]
    rw [if_neg h]
    obtain ⟨j, ht, hc⟩ := (ready a time E).resolve_left h
    have hj := le_antisymm ht (rounds_le_stage (est := a) time E hc)
    have hex : ∃ b, signReply dual est j = some b := by
      classical
      exact ⟨decide (if dual then 0 < a j else a j < 0),
        (signReply_some _ _ _ _).mpr ⟨hc, decide_eq_true_iff⟩⟩
    obtain ⟨b, hb⟩ := hex
    have hsign := ((signReply_some _ _ _ _).mp hb).2
    refine ⟨b, ?_, ?_⟩
    · change race s x r = some b
      simpa only [race, he.1 r (lt_of_not_ge h)] using
        (ha.iff r b).mpr ⟨j, hj, hb⟩
    · constructor
      · exact fun hb' => ⟨j, (Nat.le_succ j).trans ((stage_number _ _).trans ht), ht,
          hc, hsign.mp hb'⟩
      · rintro ⟨k, _, hk, hc', hsign'⟩
        have heq := le_antisymm hk (rounds_le_stage (est := a) time E hc')
        have : k = j := (through_strictMono time).injective (heq.trans hj.symm)
        subst k
        exact hsign.mpr hsign'

end SmoothedSDP.Schedule
