import SmoothedSDP.BitMachine

/-!
# A fast test followed by an exact fallback

Two additional stacks suffice. The first contains the sole input and
the second temporarily holds its reversal. The copy phase pushes one
bit onto both component input stacks in each transition. Neither machine
can inspect the other component's stacks.
-/

namespace SmoothedSDP.BitMachine

variable (F : Machine (Option Bool)) (E : Machine Bool)

namespace Copy

abbrev State := Bool ⊕ F.State ⊕ E.State
abbrev Stack := Bool ⊕ F.Stack ⊕ E.Stack

def pack (x y : List Bool) (u : Stacks F.Stack) (v : Stacks E.Stack) : Stacks (Stack F E)
  | .inl false => x
  | .inl true => y
  | .inr (.inl i) => u i
  | .inr (.inr i) => v i

def turn (b : Bool) : Commands (Stack F E)
  | .inl false => .pop
  | .inl true => .push b
  | .inr _ => .stay

def duplicate (b : Bool) : Commands (Stack F E)
  | .inl false => .stay
  | .inl true => .pop
  | .inr (.inl i) => if i = F.input then .push b else .stay
  | .inr (.inr i) => if i = E.input then .push b else .stay

def fast (c : Commands F.Stack) : Commands (Stack F E)
  | .inr (.inl i) => c i
  | _ => .stay

def fallback (c : Commands E.Stack) : Commands (Stack F E)
  | .inr (.inr i) => c i
  | _ => .stay

def next (q : State F E) (v : View (Stack F E)) :
    Bool ⊕ (State F E × Commands (Stack F E)) :=
  match q with
  | .inl false =>
    match v (.inl false) with
    | some b => .inr (.inl false, turn F E b)
    | none => .inr (.inl true, fun _ => .stay)
  | .inl true =>
    match v (.inl true) with
    | some b => .inr (.inl true, duplicate F E b)
    | none => .inr (.inr (.inl F.start), fun _ => .stay)
  | .inr (.inl f) =>
    match F.next f (fun i => v (.inr (.inl i))) with
    | .inl (some r) => .inl r
    | .inl none => .inr (.inr (.inr E.start), fun _ => .stay)
    | .inr (f', c) => .inr (.inr (.inl f'), fast F E c)
  | .inr (.inr e) =>
    match E.next e (fun i => v (.inr (.inr i))) with
    | .inl r => .inl r
    | .inr (e', c) => .inr (.inr (.inr e'), fallback F E c)

end Copy

/-- The composed program has two extra control states. A negative
answer from the fast machine halts just as a positive one does. -/
abbrev compose : Machine Bool where
  State := Copy.State F E
  Stack := Copy.Stack F E
  start := .inl false
  input := .inl false
  next := Copy.next F E

namespace Copy

variable {F E} {x y : List Bool} {u : Stacks F.Stack} {v : Stacks E.Stack} {r : Bool}
  {t k : ℕ}

theorem fast_step (u : Stacks F.Stack) (v : Stacks E.Stack) (c : Commands F.Stack) :
    advance (pack F E [] [] u v) (fast F E c) = pack F E [] [] (advance u c) v := by
  funext i
  rcases i with ((_ | _) | _ | _) <;> rfl

theorem fallback_step (u : Stacks F.Stack) (v : Stacks E.Stack) (c : Commands E.Stack) :
    advance (pack F E [] [] u v) (fallback F E c) = pack F E [] [] u (advance v c) := by
  funext i
  rcases i with ((_ | _) | _ | _) <;> rfl

theorem fallback_exec {q : E.State} (e : Exec E q v t r) (u : Stacks F.Stack) :
    Exec (compose F E) (.inr (.inr q)) (pack F E [] [] u v) t r := by
  induction e with
  | @halt q v t a h =>
    apply Exec.halt
    unfold compose
    unfold top at h; simp only [next, top, pack]
    rw [h]
  | @step q v t a q' c h _ ih =>
    apply Exec.step (M := compose F E) (q' := .inr (.inr q')) (c := fallback F E c)
    · unfold compose
      unfold top at h; simp only [next, top, pack]
      rw [h]
    · rw [fallback_step]
      exact ih

theorem fast_exec {q : F.State} {a : Option Bool} (e : Exec F q u t a)
    (he : match a with | none => Runs E x k r | some b => b = r) :
    Exec (compose F E) (.inr (.inl q)) (pack F E [] [] u (initial E x)) (t + k) r := by
  induction e with
  | @halt q v t a h =>
    rw [Nat.succ_add]
    cases a with
    | none =>
      apply Exec.step (M := compose F E) (q' := .inr (.inr E.start)) (c := fun _ => .stay)
      · unfold compose
        unfold top at h; simp only [next, top, pack]
        rw [h]
      · exact (fallback_exec (show Runs E x k r from he) v).mono (by omega)
    | some b =>
      change b = r at he
      subst b
      apply Exec.halt
      unfold compose
      unfold top at h; simp only [next, top, pack]
      rw [h]
  | @step q v t a q' c h _ ih =>
    rw [Nat.succ_add]
    apply Exec.step (M := compose F E) (q' := .inr (.inl q')) (c := fast F E c)
    · unfold compose
      unfold top at h; simp only [next, top, pack]
      rw [h]
    · rw [fast_step]
      cases a <;> exact ih he

theorem turn_step (b : Bool) :
    advance (pack F E (b :: x) y u v) (turn F E b) = pack F E x (b :: y) u v := by
  funext i
  rcases i with ((_ | _) | _ | _) <;> rfl

theorem duplicate_step (b : Bool) :
    advance (pack F E [] (b :: x) (initial F y) (initial E y)) (duplicate F E b) =
      pack F E [] x (initial F (b :: y)) (initial E (b :: y)) := by
  funext i
  rcases i with ((_ | _) | i | i)
  · rfl
  · rfl
  · by_cases hi : i = F.input <;> simp [advance, pack, duplicate, hi, initial, Action.apply]
  · by_cases hi : i = E.input <;> simp [advance, pack, duplicate, hi, initial, Action.apply]

theorem copy_back (x y : List Bool) (h : Exec (compose F E) (.inr (.inl F.start))
    (pack F E [] [] (initial F (x.reverse ++ y)) (initial E (x.reverse ++ y))) t r) :
    Exec (compose F E) (.inl true) (pack F E [] x (initial F y) (initial E y))
      (t + x.length + 1) r := by
  induction x generalizing y with
  | nil => exact .step rfl h
  | cons b x ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    apply Exec.step (M := compose F E) (q' := .inl true) (c := duplicate F E b) rfl
    rw [duplicate_step]
    apply ih
    simpa using h

theorem copy_front (x y : List Bool) (h : Exec (compose F E) (.inl true)
    (pack F E [] (x.reverse ++ y) (initial F []) (initial E [])) t r) :
    Exec (compose F E) (.inl false) (pack F E x y (initial F []) (initial E []))
      (t + x.length + 1) r := by
  induction x generalizing y with
  | nil => exact .step rfl h
  | cons b x ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    apply Exec.step (M := compose F E) (q' := .inl false) (c := turn F E b) rfl
    rw [turn_step]
    apply ih
    simpa using h

theorem copy_input (h : Exec (compose F E) (.inr (.inl F.start))
    (pack F E [] [] (initial F x) (initial E x)) t r) :
    Runs (compose F E) x (2 * x.length + 2 + t) r := by
  have he : initial (compose F E) x = pack F E x [] (initial F []) (initial E []) := by
    funext i
    rcases i with ((_ | _) | _ | _) <;> simp [initial, compose, pack]
  rw [Runs, he]
  have hb := copy_back (F := F) (E := E) (t := t) (r := r) x.reverse [] (by simpa using h)
  have hf := copy_front (F := F) (E := E) (t := t + x.reverse.length + 1)
    (r := r) x [] (by simpa using hb)
  rw [List.length_reverse] at hf
  exact hf.mono (by omega)

end Copy

variable {F E} {x : List Bool} {t k : ℕ} {r : Bool}

theorem compose_some_tight (hf : Runs F x t (some r)) :
    Runs (compose F E) x (2 * x.length + 2 + t) r := by
  apply Copy.copy_input
  exact Copy.fast_exec (k := 0) hf rfl

theorem compose_none_tight (hf : Runs F x t none) (he : Runs E x k r) :
    Runs (compose F E) x (2 * x.length + 2 + t + k) r := by
  rw [Nat.add_assoc (2 * x.length + 2)]
  exact Copy.copy_input (Copy.fast_exec hf he)

theorem compose_some (hf : Runs F x t (some r)) :
    Runs (compose F E) x (4 * x.length + 5 + t) r :=
  (compose_some_tight hf).mono (by omega)

theorem compose_none (hf : Runs F x t none) (he : Runs E x k r) :
    Runs (compose F E) x (4 * x.length + 5 + t + k) r :=
  (compose_none_tight hf he).mono (by omega)

end SmoothedSDP.BitMachine
