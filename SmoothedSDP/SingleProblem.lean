import SmoothedSDP.MachineTheorem

/-!
# Machine composition for a fixed feasibility problem

For a fixed choice of primal or dual, the machine hypotheses are needed
only for that choice. The front machine may halt with a definitive answer,
in which case the fallback machine contributes no time to the run.
-/

noncomputable section
namespace SmoothedSDP

open BitMachine Binary Work

/-- Compose the two ordinary-input runs on one instance. -/
theorem single_run {h d n m : ℕ} {alg : Algorithms h} [NeZero n] [NeZero m]
    {F : Machine (Option Bool)} {E : Machine Bool}
    (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (X : RatTuple n m) (dual : Bool)
    (hf : Runs F (encode A₀ b X) ((Work.front alg A₀ b X dual).2 ^ d)
      (Work.front alg A₀ b X dual).1)
    (he : Runs E (encode A₀ b X) ((Work.back alg A₀ b X dual).2 ^ d)
      (Work.back alg A₀ b X dual).1) :
    Runs (compose F E) (encode A₀ b X) (Work.charge alg A₀ b X dual d)
      (decideSDP alg A₀ b X dual) := by
  obtain ⟨ha, ht⟩ := front_spec alg A₀ b X dual
  have hr := hf.mono (Nat.pow_le_pow_left ht d)
  rw [ha] at hr
  rw [decideSDP_eq, Work.charge]
  cases hfast : fast alg A₀ b X dual with
  | none =>
    rw [hfast] at hr
    rw [back_spec] at he
    simpa only [encode_length, if_true, Option.getD_none] using compose_none hr he
  | some r =>
    rw [hfast] at hr
    simpa only [encode_length, reduceCtorEq, if_false, Nat.add_zero, Option.getD_some] using
      compose_some (E := E) hr

/-- A single uniform binary machine for the chosen problem, with a
polynomial bound on its mean least halting time over the perturbations. -/
theorem theorem1_single {h d : ℕ} {alg : Algorithms h} (dual : Bool)
    (F : Machine (Option Bool)) (E : Machine Bool)
    (hf : ∀ {n m : ℕ} [NeZero n] [NeZero m]
      (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (X : RatTuple n m),
      2 ≤ n → (∀ i, (realTuple X i).IsHermitian) →
      (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian →
      Runs F (encode A₀ b X) ((Work.front alg A₀ b X dual).2 ^ d)
        (Work.front alg A₀ b X dual).1)
    (he : ∀ {n m : ℕ} [NeZero n] [NeZero m]
      (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (X : RatTuple n m),
      2 ≤ n → (∀ i, (realTuple X i).IsHermitian) →
      (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian →
      Runs E (encode A₀ b X) ((Work.back alg A₀ b X dual).2 ^ d)
        (Work.back alg A₀ b X dual).1) :
    ∃ (C : ℝ) (p : ℕ) (D : Machine Bool), 0 < C ∧
    ∀ {n m ℓ : ℕ} [NeZero n] [NeZero m] (A₀ : Matrix (Fin n) (Fin n) ℚ)
      (b : Fin m → ℚ) (A : RatTuple n m),
      (∀ i, (realTuple A i).IsHermitian) →
      (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian →
      m < n * (n + 1) / 2 → C * Real.logb 2 n ≤ (ℓ : ℝ) →
      (∀ U : Perturbation n m ℓ, let X := perturbedRat A U
        let x := encode A₀ b X
        ∃ a, Runs D x (time D x) a ∧
          (a = true ↔ feasible (realTuple X) (A₀.map (Rat.cast : ℚ → ℝ))
            (fun i => (b i : ℝ)) dual)) ∧
      mean (fun U : Perturbation n m ℓ =>
        (time D (encode A₀ b (perturbedRat A U)) : ℝ))
        ≤ (2 * (gridSize A₀ b A ℓ : ℝ)) ^ p := by
  refine ⟨gridExponent (K h * d), totalDegree h d, compose F E, ?_, ?_⟩
  · unfold gridExponent
    positivity
  intro n m ℓ _ _ A₀ b A hA h₀ hdim bits
  obtain ⟨hc, ht⟩ := theorem1_charged alg A₀ b A hA h₀ hdim dual d bits
  have hn := order_ge_two hdim
  have hX (U : Perturbation n m ℓ) : ∀ i, (realTuple (perturbedRat A U) i).IsHermitian := by
    have heq : realTuple (perturbedRat A U) = perturbed (realTuple A) U := cast_perturbedRat A U
    rw [heq]
    exact symmetric hA U
  have hr (U : Perturbation n m ℓ) :=
    (single_run (alg := alg) (d := d) A₀ b (perturbedRat A U) dual
      (hf A₀ b _ hn (hX U) h₀) (he A₀ b _ hn (hX U) h₀)).first
  refine ⟨fun U => ⟨_, (hr U).1, hc U⟩, le_trans ?_ ht⟩
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun U _ => Nat.cast_le.mpr (hr U).2

end SmoothedSDP
