import SmoothedSDP.FaceWork

/-!
# Lemma 3 relative to the external algorithms

The first result applies to an ordinary rational input and all dyadic
precisions. The second uses the precise threshold and the size parameter
of Section 2. Neither bound assumes an SDP-specific fallback probability.
-/
noncomputable section
namespace SmoothedSDP
open Work Sign Schedule

variable {h n m ℓ : ℕ} [NeZero n] [NeZero m] (alg : Algorithms h)
  (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
local notation "B" => A₀.map (Rat.cast : ℚ → ℝ)
local notation "v" => (fun i => (b i : ℝ))

/-- Uniform version on the input supplied to the routines. -/
theorem lemma3 (X : RatTuple n m)
    (hX : ∀ i, (realTuple X i).IsHermitian) (h₀ : (B).IsHermitian)
    (hn : 2 ≤ n) (dual : Bool) :
    let M := denseSize A₀ b X
    (∀ k, |(estimate alg A₀ b X dual k : ℝ) - value A₀ b X hX h₀ dual| ≤ ((2 : ℝ) ^ k)⁻¹ ∧
      approxWork alg A₀ b X dual k ≤ (M + k) ^ approxExp h) ∧
    (exactAnswer alg A₀ b X dual = true ↔ feasible (realTuple X) B v dual) ∧
    exactWork alg A₀ b X dual ≤ (2 * n) ^ (K h * m) * (2 * M) ^ L h :=
  ⟨fun k => ⟨estimate_error alg A₀ b X hX h₀ dual k,approx_bound alg A₀ b X hX h₀ dual k⟩,
    exact_spec alg A₀ b X hn (NeZero.pos m) hX h₀ dual⟩

variable (A : RatTuple n m)
local notation "N" => gridSize A₀ b A ℓ

set_option exponentiation.threshold 270 in
/-- The number of requested bits is common to the entire grid.
The subsequent decision algorithm will remove the need to know N. -/
theorem lemma3_grid (hA : ∀ i, (realTuple A i).IsHermitian) (h₀ : (B).IsHermitian)
    (hn : 2 ≤ n) (dual : Bool) :
    ∃ k ≤ (2 * N) ^ 266, ∀ U : Perturbation n m ℓ, let X := perturbedRat A U
      |(estimate alg A₀ b X dual k : ℝ) - statistic hA h₀ v dual U| ≤ precision n N / 2 ∧
      approxWork alg A₀ b X dual k ≤ (2 * N) ^ (267 * approxExp h) ∧
      (exactAnswer alg A₀ b X dual = true ↔ feasible (realTuple X) B v dual) ∧
      exactWork alg A₀ b X dual ≤ (2 * n) ^ (K h * m) * (2 * N) ^ (3 * L h) := by
  have hnN := (gridSize_bounds A₀ b A (NeZero.pos n) (NeZero.pos m) (le_refl N)).1
  have hN := hn.trans hnN
  obtain ⟨j,hj,hk⟩ := precision_stage hnN hN
  refine ⟨2 ^ j,hk,?_⟩
  intro U X
  have he : realTuple X = perturbed (realTuple A) U := cast_perturbedRat A U
  have hx : ∀ i, (realTuple X i).IsHermitian := he.symm ▸ symmetric hA U
  obtain ⟨ha,hc,ht⟩ := lemma3 alg A₀ b X hx h₀ hn dual
  have hs : denseSize A₀ b X ≤ 4 * N := perturbed_denseSize A₀ b A U
  refine ⟨?_,(ha (2 ^ j)).2.trans ?_, hc, ht.trans (Nat.mul_le_mul_left _ ?_)⟩
  · have hsame {Y Z : InputTuple n m} (eq : Y = Z) (hY : ∀ i, (Y i).IsHermitian)
        (hZ : ∀ i, (Z i).IsHermitian) :
        (if dual then fD hY h₀ else fP hY v) = (if dual then fD hZ h₀ else fP hZ v) := by
      subst Z
      rfl
    have h := (ha (2 ^ j)).1.trans hj
    rw [value,hsame he hx (symmetric hA U)] at h
    exact h
  · rw [pow_mul]
    apply Nat.pow_le_pow_left
    have h1 := Nat.le_self_pow (by decide : (266 : ℕ) ≠ 0) (2 * N)
    rw [show 267 = 266 + 1 by decide, pow_succ]
    exact (show denseSize A₀ b X + 2 ^ j ≤ (2 * N) ^ 266 * 3 by omega).trans
      (Nat.mul_le_mul_left _ (by omega))
  · exact size_pow (by omega) (by omega)

end SmoothedSDP
