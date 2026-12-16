import SmoothedSDP.VerifiedSchedule

/-!
# The same two routines for all rational inputs

The specifications describe one ordinary, unperturbed input at a time.
In particular the routines and their correctness and work guarantees have
no access to the center of a sampling grid or to its bit count.
-/
namespace SmoothedSDP
open Matrix Sign Schedule

structure Routines (σ τ : Type) where
  approx : ∀ {n m : ℕ}, Matrix (Fin n) (Fin n) ℚ → (Fin m → ℚ) → Bool →
    RatTuple n m → Approximator σ
  exactRun : ∀ {n m : ℕ}, Matrix (Fin n) (Fin n) ℚ → (Fin m → ℚ) → Bool →
    RatTuple n m → ExactRun τ

variable {σ τ : Type} {K L n m ℓ : ℕ} (p : Routines σ τ)

/-- Per-input correctness and round bounds. Existence of such implementations
with a bit-cost interpretation of the rounds is the algorithmic obligation. -/
def Routines.Valid (K L : ℕ) : Prop :=
  ∀ {n m : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
    (dual : Bool) (X : RatTuple n m), m < n * (n + 1) / 2 →
    ∀ (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian) (hX : ∀ i, (realTuple X i).IsHermitian),
    ∃ (est : ℕ → ℚ) (time : ℕ → ℕ) (result : Bool) (steps : ℕ),
      (p.approx A₀ b dual X).Valid time est ∧
      (p.exactRun A₀ b dual X).Valid steps result ∧
      (∀ j, |(est j : ℝ) - (if dual then fD hX h₀ else fP hX (fun i => (b i : ℝ)))| ≤ delta j) ∧
      (result = true ↔ feasible (realTuple X) (A₀.map (Rat.cast : ℚ → ℝ))
        (fun i => (b i : ℝ)) dual) ∧
      (∀ j, time j ≤ (denseSize A₀ b X + 2 ^ j) ^ L) ∧
      steps ≤ (2 * n) ^ (K * m) * (2 * denseSize A₀ b X) ^ L

variable (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
local notation "R₀" => A₀.map (Rat.cast : ℚ → ℝ)
local notation "v" => (fun i => (b i : ℝ))

def Routines.run (dual : Bool) (X : RatTuple n m) : ℕ → Option Bool :=
  decideAt A₀ b dual (p.approx A₀ b dual X) (p.exactRun A₀ b dual X)

/-- A single deterministic schedule for all instances of both problems.
The constant, the polynomial and the routines are fixed independently of
the dimensions, the data and the grid. Costs here are in parallel rounds. -/
theorem theorem1_uniform [NeZero n] [NeZero m] (alg : p.Valid K L)
    (A : RatTuple n m) (hA : ∀ i, (realTuple A i).IsHermitian) (h₀ : (R₀).IsHermitian)
    (hdim : m < n * (n + 1) / 2)
    (bits : (100000000 + 20000000000 * (K : ℝ)) * Real.logb 2 n ≤ (ℓ : ℝ))
    (dual : Bool) :
    ∃ roundsUsed : RatTuple n m → ℕ,
      (∀ U : Perturbation n m ℓ, let X := perturbedRat A U
        First (p.run A₀ b dual X) (roundsUsed X) (feasible (realTuple X) R₀ v dual)) ∧
      mean (fun U : Perturbation n m ℓ => 2 * (roundsUsed (perturbedRat A U) : ℝ)) ≤
        2 * (2 * (gridSize A₀ b A ℓ : ℝ)) ^ (K * 10000000000 + 267 * (3 * L + 1) + 1) := by
  classical
  let good (X : RatTuple n m) := ∀ i, (realTuple X i).IsHermitian
  have hx (U : Perturbation n m ℓ) : good (perturbedRat A U) := by
    have hc : realTuple (perturbedRat A U) = perturbed (realTuple A) U := cast_perturbedRat A U
    unfold good
    rw [hc]
    exact symmetric hA U
  have h (X : RatTuple n m) (hX : good X) := alg A₀ b dual X hdim h₀ hX
  choose! est time result steps hs using h
  refine theorem1_of_routines A₀ b A hA h₀ dual (p.approx A₀ b dual) (p.exactRun A₀ b dual)
    est time result steps hdim bits (fun U => (hs _ (hx U)).1) (fun U => (hs _ (hx U)).2.1)
    ?_ (fun U => (hs _ (hx U)).2.2.2.1)
    (fun U j => (hs _ (hx U)).2.2.2.2.1 j) (fun U => (hs _ (hx U)).2.2.2.2.2)
  intro U j
  have hc : realTuple (perturbedRat A U) = perturbed (realTuple A) U := cast_perturbedRat A U
  have he := (hs _ (hx U)).2.2.1 j
  have same {X Y : InputTuple n m} (eq : X = Y)
      (hX : ∀ i, (X i).IsHermitian) (hY : ∀ i, (Y i).IsHermitian) :
      (if dual then fD hX h₀ else fP hX v) = (if dual then fD hY h₀ else fP hY v) := by
    subst Y
    rfl
  rw [same hc (hx U) (symmetric hA U)] at he
  exact he

end SmoothedSDP
