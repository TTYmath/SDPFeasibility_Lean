import TapeModel
import SmoothedSDP.Multitape
import SmoothedSDP.TuringTheorem

/-!
# Agreement of the project semantics and the integer-address machine

Each step of the original machine translates to one step of the
independent evaluator. The equivalence holds for every machine, input
word and time budget, irrespective of whether the machine halts.
-/

namespace Fidelity
open SmoothedSDP.Multitape

private def direction : Move → Motion
  | .left => .left
  | .right => .right
  | .stay => .stay

private def convert (c : Symbol × Move) : Letter × Motion := (c.1, direction c.2)

/-- Retain the finite state, alphabet and tape set. Only the encoding
of a head movement changes in the transition table. -/
def translate (M : Machine Bool) : Device where
  State := M.State
  Tape := M.Tape
  start := M.start
  input := M.input
  next q v :=
    match M.next q v with
    | .inl r => .inl r
    | .inr (q', c) => .inr (q', fun i => convert (c i))

/-- Read a tape using head-relative coordinates. The left side begins
one position to the left of the head. -/
private def snapshot (s : Strip) : Cells :=
  ⟨fun i => s.cell (s.head - (i : ℤ) - 1), fun i => s.cell (s.head + i)⟩

private theorem same_cells {s t : Cells} (hl : ∀ i, s.left i = t.left i)
    (hr : ∀ i, s.right i = t.right i) : s = t := by
  cases s
  cases t
  exact congrArg₂ Cells.mk (funext hl) (funext hr)

private theorem snapshot_load (x : List Bool) : snapshot (Strip.load x) = cells x := by
  apply same_cells
  · intro i
    have h : (0 : ℤ) - i - 1 < 0 := by omega
    simp only [snapshot, Strip.load, cells, if_pos h]
  · intro i
    simp [snapshot, Strip.load, cells]

private theorem kept (s : Strip) (cmd : Letter × Motion) (i j : ℤ)
    (h : i ≠ s.head) (g : i = j) : (s.update cmd).cell i = s.cell j := by
  simp only [Strip.update, if_neg h]
  rw [g]

private theorem written (s : Strip) (cmd : Letter × Motion) (i : ℤ)
    (h : i = s.head) : (s.update cmd).cell i = cmd.1 := by
  simp only [Strip.update, if_pos h]

/-- Compare the two halves separately. On moving left the written cell
is at new right index 1, on moving right it is at new left index 0,
and on staying put it is at new right index 0. -/
private theorem snapshot_update (s : Strip) (c : Symbol × Move) :
    snapshot (s.update (convert c)) = change (snapshot s) c := by
  obtain ⟨b, m⟩ := c
  cases m <;> apply same_cells <;> rintro (_ | _ | i)
  all_goals first | apply kept | apply written
  all_goals
    dsimp only [Strip.update, convert, direction, Motion.displacement]
    omega

private def project {ι : Type} (v : ι → Strip) : Tapes ι :=
  fun i => snapshot (v i)

private theorem project_read {ι : Type} (v : ι → Strip) :
    (fun i => (v i).cell (v i).head) = read (project v) := by
  funext i
  simp [SmoothedSDP.Multitape.read, project, snapshot]

private theorem project_advance {ι : Type} (v : ι → Strip) (c : Commands ι) :
    project (fun i => (v i).update (convert (c i))) = advance (project v) c :=
  funext fun i => snapshot_update (v i) (c i)

private theorem evaluation_iff (M : Machine Bool) (t : ℕ) (q : M.State)
    (v : M.Tape → Strip) (r : Bool) :
    evaluate (translate M) t q v = some r ↔ ∃ w, Exec M q (project v) t r w := by
  induction t generalizing q v with
  | zero =>
    constructor
    · intro h
      cases h
    · rintro ⟨w, h⟩
      cases h
  | succ t ih =>
    rw [evaluate]
    have hv : (fun i : (translate M).Tape => (v i).cell (v i).head) = read (project v) :=
      project_read v
    rw [hv]
    cases h : M.next q (read (project v)) with
    | inl b =>
      simp only [translate, h, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨_, Exec.halt h⟩
      · rintro ⟨w, e⟩
        cases e with
        | halt h' => exact Sum.inl.inj (h.symm.trans h')
        | step h' _ => cases h.symm.trans h'
    | inr p =>
      obtain ⟨q', c⟩ := p
      simp only [translate, h]
      refine (ih q' (fun i => (v i).update (convert (c i)))).trans ?_
      rw [project_advance]
      constructor
      · rintro ⟨w, e⟩
        exact ⟨w, Exec.step h e⟩
      · rintro ⟨w, e⟩
        cases e with
        | halt h' => cases h.symm.trans h'
        | step h' e' =>
          cases Sum.inr.inj (h.symm.trans h')
          exact ⟨w, e'⟩

/-- The evaluator agrees with the project relation at every budget. -/
theorem run_iff {M : Machine Bool} {x : List Bool} {t : ℕ} {r : Bool} :
    run (translate M) x t = some r ↔ Runs M x t r := by
  let v : M.Tape → Strip := fun i => Strip.load (if i = M.input then x else [])
  have h : project v = initial M x :=
    funext fun i => snapshot_load (if i = M.input then x else [])
  change evaluate (translate M) t M.start v = some r ↔ ∃ w, Exec M M.start (initial M x) t r w
  rw [evaluation_iff, h]

/-- On every terminating input the original first halting time is exactly
the first fuel amount at which the integer-address evaluator returns. -/
theorem first_of_runs {M : Machine Bool} {x : List Bool} {r : Bool}
    (e : Runs M x (time M x) r) : First (translate M) x (time M x) r := by
  refine ⟨run_iff.mpr e, ?_⟩
  intro k hk
  cases h : run (translate M) x k with
  | none => rfl
  | some b => exact False.elim (hk.not_ge (run_iff.mp h).first.2)

/-- The observation of a first answer also determines the project's
halting time. In particular the default time on a divergent word cannot
be a first answer. -/
theorem first_iff {M : Machine Bool} {x : List Bool} {t : ℕ} {r : Bool} :
    First (translate M) x t r ↔ Runs M x t r ∧ t = time M x := by
  constructor
  · rintro ⟨h, hmin⟩
    have e := run_iff.mp h
    refine ⟨e, le_antisymm ?_ e.first.2⟩
    by_contra! hlt
    cases (hmin _ hlt).symm.trans (run_iff.mpr e.first.1)
  · rintro ⟨e, rfl⟩
    exact first_of_runs e

end Fidelity
