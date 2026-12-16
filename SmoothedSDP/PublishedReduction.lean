import SmoothedSDP.SequentialCost

/-!
# Theorem 1 in the charged bit-operation model of Lemma 3

This proof uses one precision on each input, with no original length,
random-bit count or perturbation center supplied to the procedure.
-/
noncomputable section
namespace SmoothedSDP
open Work Binary

variable {n m ℓ h : ℕ} [NeZero n] [NeZero m]
  (alg : Algorithms h) (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (A : RatTuple n m)
local notation "N" => gridSize A₀ b A ℓ

omit [NeZero n] in
theorem order_ge_two (hdim : m < n * (n + 1) / 2) : 2 ≤ n := by
  have hm := NeZero.ne m
  by_contra! h
  have hh : n * (n + 1) ≤ 1 * 2 := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- The uniform implementation may have polynomial slowdown d, separately
for each of the two phases. No tail or solver hypothesis about this grid
occurs among the inputs. -/
theorem theorem1_charged (hA : ∀ i, (realTuple A i).IsHermitian)
    (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian)
    (hdim : m < n * (n + 1) / 2) (dual : Bool) (d : ℕ)
    (bits : gridExponent (K h * d) * Real.logb 2 n ≤ (ℓ : ℝ)) :
    (∀ U : Perturbation n m ℓ, let X := perturbedRat A U
      decideSDP alg A₀ b X dual = true ↔ feasible (realTuple X)
        (A₀.map (Rat.cast : ℚ → ℝ)) (fun i => (b i : ℝ)) dual) ∧
    mean (fun U : Perturbation n m ℓ => (Work.charge alg A₀ b (perturbedRat A U) dual d : ℝ))
      ≤ (2 * (N : ℝ)) ^ totalDegree h d := by
  have hn := order_ge_two hdim
  have hnN := (gridSize_bounds A₀ b A (NeZero.pos n) (NeZero.pos m) (le_refl N)).1
  let X := fun U : Perturbation n m ℓ => perturbedRat A U
  have ht (U) := phases alg A₀ b (X U)
    (by
      have he : realTuple (X U) = perturbed (realTuple A) U := cast_perturbedRat A U
      exact he.symm ▸ symmetric hA U)
    h₀ hn dual d N (hn.trans hnN) (perturbed_denseSize A₀ b A U)
  refine ⟨grid_correct alg A₀ b A hA h₀ dual hn,
    mean_from_tail (fun U => Work.charge alg A₀ b (X U) dual d)
      (shortDraw A₀ b A ℓ) (residual alg A₀ b A hA h₀ dual ℓ)
      (L := degree h d) hn hnN bits ?_ ?_ (short_probability A₀ b A hn ℓ)
      (residual_tail alg A₀ b A hA h₀ dual hdim)⟩
  · intro U
    refine Nat.add_le_add (ht U).1 ?_
    split
    · exact (ht U).2
    · exact Nat.zero_le _
  · intro U hs he
    have hq := fallback alg A₀ b A hA h₀ dual U hs he
    change fast alg A₀ b (X U) dual ≠ none at hq
    rw [Work.charge, if_neg hq, Nat.add_zero]
    exact (ht U).1

/-- The decision procedure at the individual charges of Lemma 3. -/
theorem theorem1_relative (hA : ∀ i, (realTuple A i).IsHermitian)
    (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian)
    (hdim : m < n * (n + 1) / 2) (dual : Bool)
    (bits : gridExponent (K h) * Real.logb 2 n ≤ (ℓ : ℝ)) :
    (∀ U : Perturbation n m ℓ, let X := perturbedRat A U
      decideSDP alg A₀ b X dual = true ↔ feasible (realTuple X)
        (A₀.map (Rat.cast : ℚ → ℝ)) (fun i => (b i : ℝ)) dual) ∧
    mean (fun U : Perturbation n m ℓ => (Work.charge alg A₀ b (perturbedRat A U) dual 1 : ℝ))
      ≤ (2 * (N : ℝ)) ^ totalDegree h 1 :=
  theorem1_charged alg A₀ b A hA h₀ hdim dual 1 (by simpa only [Nat.mul_one] using bits)

end SmoothedSDP
