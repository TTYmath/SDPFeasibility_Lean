import SmoothedSDP.Proposition2

/-!
# The expected work reduction with no probability hypotheses
-/
noncomputable section
namespace SmoothedSDP
open Matrix Contact Sign Schedule

variable {n m ℓ K L : ℕ}

variable [NeZero n] [NeZero m]
variable (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (A : RatTuple n m)

local notation "R₀" => A₀.map (Rat.cast : ℚ → ℝ)
local notation "v" => (fun i => (b i : ℝ))
local notation "N" => gridSize A₀ b A ℓ

/-- The cost calculation of Section 2 at a single precision. P can be
any common nonnegative work bound for the fast routine and the polynomial
factor of the exact routine. This is a direct application of Proposition 2. -/
theorem cost_of_lemma3 (hA : ∀ i, (realTuple A i).IsHermitian) (h₀ : (R₀).IsHermitian)
    (dual : Bool) {P : ℝ} {approximation fast exactCost : Perturbation n m ℓ → ℝ}
    (hdim : m < n * (n + 1) / 2)
    (hp : dual = false → v ≠ 0) (hd : dual = true → ¬ (R₀).PosSemidef)
    (bits : (100000000 + 20000000000 * (K : ℝ)) * Real.logb 2 n ≤ (ℓ : ℝ))
    (hP : 0 ≤ P) (err : ∀ U, |approximation U - statistic hA h₀ v dual U| ≤ precision n N / 2)
    (hfast : ∀ U, fast U ≤ P)
    (hexact : ∀ U, exactCost U ≤ (2 * (n : ℝ)) ^ (K * m) * P) :
    mean (if m < 10000000000 then exactCost else
      signCost approximation fast exactCost (precision n N)) ≤
        (2 + (2 * (N : ℝ)) ^ (K * 10000000000)) * P := by
  have hn : 2 ≤ n := by
    have hm := NeZero.ne m
    by_contra! h
    have hh : n * (n + 1) ≤ 1 * 2 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hnN := (gridSize_bounds A₀ b A (NeZero.pos n) (NeZero.pos m) (le_refl N)).1
  letI : NeZero (2 ^ ℓ : ℕ) := ⟨by positivity⟩
  refine expected_cost (c := 1 / 10000000000) (C₀ := 100000000)
    hn hnN (by norm_num) hP ?_ bits err hfast hexact ?_
  · apply max_le
    · exact le_add_of_nonneg_right (by positivity)
    · linarith
  · intro hcut hgrid
    have h := proposition2 A₀ b A hA h₀ hdim hcut hgrid
    cases dual with
    | false =>
      apply h.1
      intro hz
      apply hp rfl
      funext i
      simp [hz]
    | true => exact h.2 (hd rfl)

/-- Conditional decision and expected work for the rational input model.
Only the solver contracts remain after the preliminary checks. -/
theorem theorem1_after_probability (hA : ∀ i, (realTuple A i).IsHermitian) (h₀ : (R₀).IsHermitian)
    (dual : Bool)
    (est : RatTuple n m → ℕ → ℚ) (time : RatTuple n m → ℕ → ℕ)
    (exactAnswer : RatTuple n m → Prop) (steps : RatTuple n m → ℕ)
    (hdim : m < n * (n + 1) / 2)
    (hp : dual = false → v ≠ 0) (hd : dual = true → ¬ (R₀).PosSemidef)
    (bits : (100000000 + 20000000000 * (K : ℝ)) * Real.logb 2 n ≤ (ℓ : ℝ))
    (err : ∀ (U : Perturbation n m ℓ) j,
      |(est (perturbedRat A U) j : ℝ) - statistic hA h₀ v dual U| ≤ delta j)
    (correct : ∀ U : Perturbation n m ℓ,
      exactAnswer (perturbedRat A U) ↔ feasible (realTuple (perturbedRat A U)) R₀ v dual)
    (hfast : ∀ (U : Perturbation n m ℓ) j, let X := perturbedRat A U
      time X j ≤ (denseSize A₀ b X + 2 ^ j) ^ L)
    (hexact : ∀ U : Perturbation n m ℓ, let X := perturbedRat A U
      steps X ≤ (2 * n) ^ (K * m) * (2 * denseSize A₀ b X) ^ L) :
    (∀ U : Perturbation n m ℓ, let X := perturbedRat A U
      Schedule.answer dual (fun j => (est X j : ℝ)) (time X) (steps X) (exactAnswer X) ↔
        feasible (realTuple X) R₀ v dual) ∧
    mean (fun U : Perturbation n m ℓ => let X := perturbedRat A U
      charge (fun j => (est X j : ℝ)) (time X) (steps X)) ≤
        2 * (2 * (N : ℝ)) ^ (K * 10000000000 + 267 * (3 * L + 1) + 1) := by
  let X := fun U : Perturbation n m ℓ => perturbedRat A U
  constructor
  · intro U
    apply Schedule.answer_correct (correct U)
    intro j
    have he : |(est (X U) j : ℝ) - statistic hA h₀ v dual U| ≤ 2 * delta j / 2 := by
      rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact err U j
    have hc := correct U
    have heq : realTuple (perturbedRat A U) = perturbed (realTuple A) U := cast_perturbedRat A U
    rw [heq] at hc ⊢
    cases dual with
    | false => exact primal_decision (symmetric hA U) v he hc
    | true => exact dual_decision (symmetric hA U) h₀ he hc
  · have hnN := (gridSize_bounds A₀ b A (NeZero.pos n) (NeZero.pos m) (le_refl N)).1
    have hN : 2 ≤ N := by
      have hm := NeZero.ne m
      by_contra! h
      have hh : n * (n + 1) ≤ 1 * 2 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hsize (U) : denseSize A₀ b (X U) ≤ 4 * N := perturbed_denseSize A₀ b A U
    obtain ⟨j,hj,hpow⟩ := precision_stage hnN hN
    refine (mean_charge (fun U k => (est (X U) k : ℝ)) (fun U => time (X U))
      (fun U => steps (X U)) hj m 10000000000).trans
      (mul_le_mul_of_nonneg_left (le_trans ?_ (polynomial_envelope hN)) (by norm_num))
    refine cost_of_lemma3 A₀ b A hA h₀ dual hdim hp hd bits (by positivity)
      (fun U => (err U j).trans hj) ?_ ?_
    · intro U
      have ht (k) : time (X U) k ≤ (N + 2 ^ k) ^ (3 * L) := by
        refine (hfast U k).trans (size_pow (hN.trans (Nat.le_add_right _ _)) ?_)
        rw [Nat.mul_add]
        exact Nat.add_le_add (hsize U) (Nat.le_mul_of_pos_left _ (by decide))
      exact_mod_cast through_bound (time (X U)) hN (by decide : 1 ≤ 266) hpow ht
    · intro U
      have hs : (2 * denseSize A₀ b (X U)) ^ L ≤ (2 * N) ^ (267 * (3 * L + 1)) :=
        (size_pow (by omega : 2 ≤ 2 * N) (by have := hsize U; omega)).trans
          (Nat.pow_le_pow_right (by omega) (by omega))
      exact_mod_cast (hexact U).trans (Nat.mul_le_mul_left _ hs)

end SmoothedSDP
