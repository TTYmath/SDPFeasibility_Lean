import SmoothedSDP.OperationRun
import SmoothedSDP.BitMachineCompose

/-!
# Uniform binary decision machines

The implementation hypothesis is separate from the operation counts.
It refers only to ordinary inputs. In particular, the two machines do
not receive a perturbation center or a precision parameter from the grid.
-/
noncomputable section
namespace SmoothedSDP

namespace BitMachine

variable {α : Type} {M : Machine α} {x : List Bool} {t : ℕ} {a : α}

/-- Least halting time. The value on nonhalting inputs will never be used. -/
def time (M : Machine α) (x : List Bool) : ℕ := by
  classical
  exact if h : ∃ k, ∃ b, Runs M x k b then Nat.find h else 0

theorem Runs.first (e : Runs M x t a) : Runs M x (time M x) a ∧ time M x ≤ t := by
  classical
  have h : ∃ k, ∃ b, Runs M x k b := ⟨t,a,e⟩
  rw [time, dif_pos h]
  obtain ⟨b,hb⟩ := Nat.find_spec h
  exact ⟨(e.unique hb).symm ▸ hb, Nat.find_min' h ⟨a,e⟩⟩

end BitMachine

open BitMachine Binary Work

/-- The remaining uniform implementation requirement at the binary level.
The functions to implement and the budgets are fixed by the reduction.
The slowdown is charged separately for each phase, before averaging. -/
structure Implementation {h : ℕ} (alg : Algorithms h) (d : ℕ) where
  pos : 0 < d
  front : Bool → Machine (Option Bool)
  back : Bool → Machine Bool
  front_run : ∀ {n m : ℕ} [NeZero n] [NeZero m]
    (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (X : RatTuple n m) (dual : Bool),
    2 ≤ n → (∀ i, (realTuple X i).IsHermitian) →
    (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian →
    Runs (front dual) (encode A₀ b X) ((Work.front alg A₀ b X dual).2 ^ d)
      (Work.front alg A₀ b X dual).1
  back_run : ∀ {n m : ℕ} [NeZero n] [NeZero m]
    (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (X : RatTuple n m) (dual : Bool),
    2 ≤ n → (∀ i, (realTuple X i).IsHermitian) →
    (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian →
    Runs (back dual) (encode A₀ b X) ((Work.back alg A₀ b X dual).2 ^ d)
      (Work.back alg A₀ b X dual).1

variable {h d n m ℓ : ℕ} {alg : Algorithms h} (impl : Implementation alg d)

/-- One finite machine for each of primal and dual. -/
def Implementation.machine (dual : Bool) : Machine Bool :=
  compose (impl.front dual) (impl.back dual)

variable [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
local notation "B" => A₀.map (Rat.cast : ℚ → ℝ)
local notation "v" => (fun i => (b i : ℝ))

theorem Implementation.run (X : RatTuple n m) (dual : Bool) (hn : 2 ≤ n)
    (hX : ∀ i, (realTuple X i).IsHermitian) (h₀ : (B).IsHermitian) :
    Runs (impl.machine dual) (encode A₀ b X) (Work.charge alg A₀ b X dual d)
      (decideSDP alg A₀ b X dual) := by
  obtain ⟨ha,ht⟩ := front_spec alg A₀ b X dual
  have hf := (impl.front_run A₀ b X dual hn hX h₀).mono (Nat.pow_le_pow_left ht d)
  rw [ha] at hf
  rw [machine, decideSDP_eq, Work.charge]
  cases he : fast alg A₀ b X dual with
  | none =>
    rw [he] at hf
    have hb := impl.back_run A₀ b X dual hn hX h₀
    rw [back_spec] at hb
    simpa only [encode_length, if_true, Option.getD_none] using compose_none hf hb
  | some r =>
    rw [he] at hf
    simpa only [encode_length, reduceCtorEq, if_false, Nat.add_zero, Option.getD_some] using
      compose_some (E := impl.back dual) hf

variable (A : RatTuple n m)
local notation "N" => gridSize A₀ b A ℓ

/-- Correctness on every draw, together with a bound on the uniform mean
of the least halting times of the composed binary machine. -/
theorem theorem1_machine (hA : ∀ i, (realTuple A i).IsHermitian) (h₀ : (B).IsHermitian)
    (hdim : m < n * (n + 1) / 2) (dual : Bool)
    (bits : gridExponent (K h * d) * Real.logb 2 n ≤ (ℓ : ℝ)) :
    let D := impl.machine dual
    (∀ U : Perturbation n m ℓ, let X := perturbedRat A U
      let x := encode A₀ b X
      ∃ a, Runs D x (time D x) a ∧ (a = true ↔ feasible (realTuple X) B v dual)) ∧
    mean (fun U : Perturbation n m ℓ => (time D (encode A₀ b (perturbedRat A U)) : ℝ))
      ≤ (2 * (N : ℝ)) ^ totalDegree h d := by
  obtain ⟨hc,ht⟩ := theorem1_charged alg A₀ b A hA h₀ hdim dual d bits
  have hr (U : Perturbation n m ℓ) :=
    (impl.run A₀ b (perturbedRat A U) dual (order_ge_two hdim)
      (by
        have he : realTuple (perturbedRat A U) = perturbed (realTuple A) U :=
          cast_perturbedRat A U
        exact he.symm ▸ symmetric hA U) h₀).first
  refine ⟨fun U => ⟨_,(hr U).1,hc U⟩, le_trans ?_ ht⟩
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun U _ => Nat.cast_le.mpr (hr U).2

/-- The machine-level form, conditional on the two ordinary-input
implementations. The constant, polynomial and machines precede every
instance quantifier. -/
theorem theorem1 {h d : ℕ} {alg : Algorithms h} (I : Implementation alg d) :
    ∃ (C : ℝ) (p : ℕ) (D : Bool → Machine Bool), 0 < C ∧
    ∀ {n m ℓ : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (A : RatTuple n m),
      (∀ i, (realTuple A i).IsHermitian) →
      (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian →
      m < n * (n + 1) / 2 → C * Real.logb 2 n ≤ (ℓ : ℝ) →
      ∀ dual : Bool,
      (∀ U : Perturbation n m ℓ, let X := perturbedRat A U
        let x := encode A₀ b X
        ∃ a, Runs (D dual) x (time (D dual) x) a ∧
          (a = true ↔ feasible (realTuple X) (A₀.map (Rat.cast : ℚ → ℝ))
            (fun i => (b i : ℝ)) dual)) ∧
      mean (fun U : Perturbation n m ℓ =>
        (time (D dual) (encode A₀ b (perturbedRat A U)) : ℝ))
        ≤ (2 * (gridSize A₀ b A ℓ : ℝ)) ^ p := by
  refine ⟨gridExponent (K h * d), totalDegree h d, I.machine, ?_, ?_⟩
  · unfold gridExponent
    positivity
  · intro n m ℓ _ _ A₀ b A hA h₀ hdim bits dual
    exact theorem1_machine I A₀ b A hA h₀ hdim dual bits

end SmoothedSDP
