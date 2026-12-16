import SmoothedSDP.StageMachineBase

/-!
# Completion rounds of the serial machine

Each local step and each transition to the next stage consumes one round.
The result covers arbitrary stage outputs, including inconclusive stages.
-/

namespace SmoothedSDP.Schedule
open Finset

theorem through_strictMono (time : ℕ → ℕ) : StrictMono (through time) := by
  apply strictMono_nat_of_lt_succ
  intro j
  unfold through
  rw [sum_range_succ _ (j + 1)]
  omega

namespace Stages

variable {σ : Type} {s : Stages σ} {time : ℕ → ℕ} {out : ℕ → Option Bool}

theorem state_succ (s : Stages σ) (r : ℕ) : s.state (r + 1) = s.step (s.state r) :=
  Function.iterate_succ_apply' _ _ _

private def beginAt (time : ℕ → ℕ) (j : ℕ) := ∑ k ∈ range j, (time k + 1)

private theorem through_eq (time : ℕ → ℕ) (j : ℕ) :
    through time j = beginAt time j + time j + 1 := by
  rw [through, sum_range_succ, beginAt, add_assoc]

private theorem Valid.local_steps (h : s.Valid time out) (j r : ℕ)
    (hr : ∃ p, s.state r = ⟨j, s.init j, p⟩) (t : ℕ) (ht : t ≤ time j) :
    ∃ p, s.state (r + t) = ⟨j, (s.tick j)^[t] (s.init j), p⟩ := by
  induction t with
  | zero => exact hr
  | succ t ih =>
    obtain ⟨p, hp⟩ := ih (by omega)
    refine ⟨none, ?_⟩
    rw [← Nat.add_assoc, state_succ, hp]
    simp only [step, h.1 j t ht, Function.iterate_succ_apply']

/-- The result of a stage appears in the same transition that initializes
the next stage. This holds also when the stage emits `none`. -/
theorem Valid.finish (h : s.Valid time out) (j : ℕ) :
    s.state (through time j) = ⟨j + 1, s.init (j + 1), out j⟩ := by
  have done (k : ℕ) (hk : ∃ p, s.state (beginAt time k) = ⟨k, s.init k, p⟩) :
      s.state (through time k) = ⟨k + 1, s.init (k + 1), out k⟩ := by
    obtain ⟨p, hp⟩ := h.local_steps k _ hk (time k) le_rfl
    rw [through_eq, state_succ, hp]
    simp only [step, h.2 k]
  induction j with
  | zero => exact done 0 ⟨none, rfl⟩
  | succ j ih => exact done (j + 1) ⟨out j, ih⟩

theorem Valid.at_through (h : s.Valid time out) (j : ℕ) :
    s.atRound (through time j) = out j := by
  rw [atRound, h.finish j]

private theorem active (time : ℕ → ℕ) (r : ℕ) :
    ∃ j t, r = beginAt time j + t ∧ t ≤ time j := by
  induction r with
  | zero => exact ⟨0, 0, rfl, Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨j, t, hr, ht⟩ := ih
    rcases ht.eq_or_lt with h | h
    · refine ⟨j + 1, 0, ?_, Nat.zero_le _⟩
      change r + 1 = through time j + 0
      rw [hr, h, through_eq, Nat.add_zero]
    · exact ⟨j, t + 1, by omega, h⟩

theorem Valid.iff (h : s.Valid time out) (r : ℕ) (b : Bool) :
    s.atRound r = some b ↔ ∃ j, through time j = r ∧ out j = some b := by
  constructor
  · intro hanswer
    cases r with
    | zero => cases hanswer
    | succ r =>
      obtain ⟨j, t, hr, ht⟩ := active time r
      rcases ht.eq_or_lt with hlast | hmore
      · have he : through time j = r + 1 := by rw [through_eq, hr, hlast]
        exact ⟨j, he, by rwa [← he, h.at_through] at hanswer⟩
      · have hstart : ∃ p, s.state (beginAt time j) = ⟨j, s.init j, p⟩ := by
          cases j with
          | zero => exact ⟨none, rfl⟩
          | succ j => exact ⟨out j, h.finish j⟩
        obtain ⟨p, hp⟩ := h.local_steps j _ hstart t ht
        rw [atRound, hr, state_succ, hp] at hanswer
        simp only [step, h.1 j t hmore, reduceCtorEq] at hanswer
  · rintro ⟨j, rfl, hj⟩
    exact (h.at_through j).trans hj

end Stages
end SmoothedSDP.Schedule
