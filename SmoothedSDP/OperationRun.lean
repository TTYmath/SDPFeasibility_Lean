import SmoothedSDP.PublishedReduction
import SmoothedSDP.QEWorkspace

/-!
# Evaluation of the two phases with operation charges

Each evaluation returns a result and a charge. Charges are bookkeeping
only. The only decisions are comparisons on rational inputs and Boolean
answers of the solvers. The list scan uses integer cross multiplication.
-/
noncomputable section
namespace SmoothedSDP.Work
open Finset

variable {h n m : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]

/-- One ordered list of calls. Accumulate the rational results and costs. -/
def calls (f : ι → ℚ × ℕ) : List ι → List ℚ × ℕ
  | [] => ([], 0)
  | i :: is =>
    let x := f i
    let xs := calls f is
    (x.1 :: xs.1, x.2 + xs.2)

omit [Fintype ι] [Nonempty ι] in
theorem calls_eq [DecidableEq ι] (f : ι → ℚ × ℕ) (is : List ι) (hn : is.Nodup) :
    calls f is = (is.map (fun i => (f i).1), ∑ i ∈ is.toFinset, (f i).2) := by
  induction is with
  | nil => simp [calls]
  | cons i is ih =>
    obtain ⟨ha, hb⟩ := List.nodup_cons.mp hn
    have hc : i ∉ is.toFinset := by simpa using ha
    rw [calls, ih hb, List.toFinset_cons, sum_insert hc, List.map_cons]

def evaluate (h k : ℕ) (dual : Bool) (f : ι → ℚ × ℕ) : Option Bool × ℕ :=
  let xs := calls f univ.toList
  let u := compareFaces h k xs.1
  let a := u.1.bind fun z => if z.2 then
    some (if dual then decide (0 < z.1) else decide (z.1 < 0)) else none
  (a, xs.2 + u.2)

theorem evaluate_spec (h k : ℕ) (dual : Bool) (f : ι → ℚ × ℕ) :
    (evaluate h k dual f).1 = certify dual (faceEstimate fun i => (f i).1) k ∧
    (evaluate h k dual f).2 ≤ faceWork h (fun i => (f i).1) (fun i => (f i).2) k := by
  classical
  unfold evaluate
  rw [calls_eq _ _ univ.nodup_toList, toList_toFinset]
  exact scan_spec h (fun i => (f i).1) (fun i => (f i).2) k dual univ.toList
    (by simp) univ.nodup_toList

variable (alg : Algorithms h) (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
    (X : RatTuple n m)
local notation "M" => denseSize A₀ b X

def signs (dual : Bool) (k : ℕ) : Option Bool × ℕ :=
  if dual then
    evaluate h k true fun i =>
      (alg.weak.dualEst A₀ b X i k, alg.weak.dualCost A₀ b X i k)
  else
    evaluate h k false fun i =>
      (alg.weak.primalEst A₀ b X i k, alg.weak.primalCost A₀ b X i k)

theorem signs_spec [NeZero m] (dual : Bool) (k : ℕ) :
    (signs alg A₀ b X dual k).1 = certify dual (estimate alg A₀ b X dual k) k ∧
    slackWork A₀ b X h + (signs alg A₀ b X dual k).2 ≤ approxWork alg A₀ b X dual k := by
  cases dual
  · have hs := evaluate_spec h k false fun i =>
      (alg.weak.primalEst A₀ b X i k, alg.weak.primalCost A₀ b X i k)
    exact ⟨hs.1, Nat.add_le_add_left hs.2 _⟩
  · have hs := evaluate_spec h k true fun i =>
      (alg.weak.dualEst A₀ b X i k, alg.weak.dualCost A₀ b X i k)
    exact ⟨hs.1, Nat.add_le_add_left hs.2 _⟩

/-- The preliminary branch can skip every weak solver call. -/
def front (dual : Bool) : Option Bool × ℕ :=
  let k := requestBits M
  let c := (M + k) ^ 3 + PK.quickCost A₀ alg.pk dual
  if PK.quick A₀ b alg.pk dual then (some true, c) else
    let s := signs alg A₀ b X dual k
    (s.1, c + (slackWork A₀ b X h + s.2))

theorem front_spec [NeZero m] (dual : Bool) :
    (front alg A₀ b X dual).1 = fast alg A₀ b X dual ∧
    (front alg A₀ b X dual).2 ≤ frontWork alg A₀ b X dual := by
  simp only [front, fast, frontWork]
  split
  · exact ⟨rfl, Nat.le_add_right _ _⟩
  · have hs := signs_spec alg A₀ b X dual (requestBits M)
    exact ⟨hs.1,Nat.add_le_add_left hs.2 _⟩

/-- The exact branch passes the computed integer table to the one-block
procedure, or the two signed copies to the linear PSD procedure. -/
def back (dual : Bool) : Bool × ℕ :=
  let c := (2 * M) ^ 2
  if dual then
    let T := QE.run alg.arith A₀ b X
    let P := QE.readout T.1
    (alg.qe.answer P, c + (T.2 + alg.qe.cost P))
  else
    let F := primalSystem b X
    (alg.pk.answer F, c + alg.pk.cost F)

theorem back_spec (dual : Bool) :
    back alg A₀ b X dual = (exactAnswer alg A₀ b X dual, exactWork alg A₀ b X dual) := by
  cases dual <;> rfl

/-- A single run including the input-copy allowance. No decisions inspect
a cost or a grid parameter. -/
def execute (dual : Bool) : Bool × ℕ :=
  let s := front alg A₀ b X dual
  let t := 4 * M + 5 + s.2
  match s.1 with
  | some a => (a, t)
  | none =>
    let z := back alg A₀ b X dual
    (z.1, t + z.2)

theorem execute_spec [NeZero m] (dual : Bool) :
    (execute alg A₀ b X dual).1 = decideSDP alg A₀ b X dual ∧
    (execute alg A₀ b X dual).2 ≤ charge alg A₀ b X dual 1 := by
  obtain ⟨ha, ht⟩ := front_spec alg A₀ b X dual
  simp only [execute, ha, back_spec, decideSDP, charge, pow_one]
  cases fast alg A₀ b X dual with
  | none => exact ⟨rfl, Nat.add_le_add_right (Nat.add_le_add_left ht _) _⟩
  | some a =>
    simp only [reduceCtorEq, if_false, Nat.add_zero]
    exact ⟨trivial,Nat.add_le_add_left ht _⟩

end SmoothedSDP.Work
