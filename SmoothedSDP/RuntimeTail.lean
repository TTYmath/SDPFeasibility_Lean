import SmoothedSDP.PublishedReduction

/-!
# From the small-value estimate to a tail bound on the running time

The bound applies to any running time dominated by twice the charge
of the two phases. The factor two covers the multitape simulation.
-/

noncomputable section
namespace SmoothedSDP
namespace RuntimeTail
open Finset Work Binary

/-- Halve the small-value exponent to cover the additional event of a
short encoding. Neither event needs to be independent of the other. -/
def decay : ℝ := 1 / 20000000000

private theorem absorb {W n m : ℝ} (hn : 2 ≤ n) (hm : 10000000000 ≤ m)
    (hg : n ^ (100000000 : ℝ) ≤ W) :
    W ^ (-m) + W ^ (-((1 / 10000000000 : ℝ) * m)) ≤ W ^ (-(decay * m)) := by
  have hn1 : 1 ≤ n := by linarith
  have hW : 1 ≤ W := (Real.one_le_rpow hn1 (by norm_num)).trans hg
  have hp : 0 < W := by linarith
  have h2 : 2 ≤ W ^ (decay * m) := by
    refine hn.trans ?_
    calc
      n = n ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ n ^ ((100000000 : ℝ) * (decay * m)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by unfold decay; linarith)
      _ = (n ^ (100000000 : ℝ)) ^ (decay * m) :=
        Real.rpow_mul (by linarith : 0 ≤ n) _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hg (by unfold decay; linarith)
  have hs : W ^ (-m) ≤ W ^ (-((1 / 10000000000 : ℝ) * m)) :=
    Real.rpow_le_rpow_of_exponent_le hW (by linarith)
  refine le_trans (add_le_add_left hs _) ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hp.le _)).trans ?_
  rw [← Real.rpow_add hp]
  exact le_of_eq (congrArg (fun z : ℝ => W ^ z) (by unfold decay; ring))

private theorem pair_bound {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {D S E : Finset Ω} (inc : D ⊆ S ∪ E) : prob D ≤ prob S + prob E := by
  have h := (card_le_card inc).trans (card_union_le _ _)
  unfold prob
  rw [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

variable {n m ℓ h : ℕ} [NeZero n] [NeZero m]
  (alg : Algorithms h) (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (A : RatTuple n m)
local notation "N" => gridSize A₀ b A ℓ

/-- The threshold is the same polynomial as in the existing expectation
bound. The factor of two for the multitape simulation is included here. -/
theorem time_tail (hA : ∀ i, (realTuple A i).IsHermitian)
    (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian)
    (hdim : m < n * (n + 1) / 2) (dual : Bool) (d : ℕ)
    (bits : gridExponent (K h * d) * Real.logb 2 n ≤ (ℓ : ℝ))
    (τ : Perturbation n m ℓ → ℕ)
    (cost : ∀ U, τ U ≤ 2 * Work.charge alg A₀ b (perturbedRat A U) dual d) :
    prob (univ.filter fun U => (2 * N) ^ (totalDegree h d + 1) < τ U) ≤
        (2 : ℝ) ^ (-(decay * ℓ * m)) ∧
    (2 : ℝ) ^ (-(decay * ℓ * m)) ≤
        (n : ℝ) ^ (-(decay * gridExponent (K h * d) * m)) := by
  classical
  have hn := order_ge_two hdim
  have hnN := (gridSize_bounds A₀ b A (NeZero.pos n) (NeZero.pos m) (le_refl N)).1
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hN := hn.trans hnN
  have hw := grid_width (by linarith : 0 < (n : ℝ)) bits
  have hg : (n : ℝ) ^ (100000000 : ℝ) ≤ (2 : ℝ) ^ ℓ :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (n : ℝ))
      (show 100000000 ≤ gridExponent (K h * d) from
        le_add_of_nonneg_right (by positivity))).trans hw
  have hpow : (2 : ℝ) ^ (-(decay * ℓ * m)) = ((2 : ℝ) ^ ℓ) ^ (-(decay * m)) := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [hpow]
  constructor
  case right =>
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hw
      (by unfold decay; exact neg_nonpos.mpr (by positivity) : -(decay * (m : ℝ)) ≤ 0)).trans ?_
    rw [← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ))]
    exact le_of_eq (congrArg (fun z : ℝ => (n : ℝ) ^ z) (by ring))
  let slow := univ.filter fun U => (2 * N) ^ (totalDegree h d + 1) < τ U
  let S := shortDraw A₀ b A ℓ
  let E := residual alg A₀ b A hA h₀ dual ℓ
  have slow_only (U) (hu : U ∈ slow) : 10000000000 ≤ m ∧ U ∈ S ∪ E := by
    let X := perturbedRat A U
    have hx : realTuple X = perturbed (realTuple A) U := cast_perturbedRat A U
    obtain ⟨front,back⟩ := phases alg A₀ b X (hx.symm ▸ symmetric hA U)
      h₀ hn dual d N hN (perturbed_denseSize A₀ b A U)
    have expensive : (2 * N) ^ totalDegree h d < Work.charge alg A₀ b X dual d := by
      by_contra! hle
      apply (not_lt_of_ge ((cost U).trans ((Nat.mul_le_mul_left 2 hle).trans ?_)))
        (mem_filter.mp hu).2
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (by omega)
    have cut : 10000000000 ≤ m := by
      by_contra! small
      have factor : (2 * n) ^ (K h * d * m) ≤ (2 * N) ^ (K h * d * 10000000000) :=
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hnN) _).trans
          (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ small.le))
      have hback := back.trans (Nat.mul_le_mul_right ((2 * N) ^ degree h d) factor)
      rw [← pow_add] at hback
      have hfront := front.trans (Nat.pow_le_pow_right (by omega)
        (Nat.le_add_left (degree h d) (K h * d * 10000000000)))
      apply (not_lt_of_ge _ expensive)
      rw [charge, totalDegree, pow_succ']
      refine le_trans ?_ (Nat.mul_le_mul_right _ (show 2 ≤ 2 * N by omega))
      rw [two_mul]
      refine Nat.add_le_add hfront ?_
      split
      · exact hback
      · exact Nat.zero_le _
    refine ⟨cut, ?_⟩
    by_contra missing
    rw [mem_union, not_or] at missing
    have decided := fallback alg A₀ b A hA h₀ dual U missing.1 missing.2
    change fast alg A₀ b X dual ≠ none at decided
    rw [charge, if_neg decided, Nat.add_zero] at expensive
    exact (not_lt_of_ge (front.trans (Nat.pow_le_pow_right (by omega)
      (by unfold totalDegree; omega)))) expensive
  change prob slow ≤ _
  by_cases cut : 10000000000 ≤ m
  · have inc : slow ⊆ S ∪ E := fun U hu => (slow_only U hu).2
    exact (pair_bound inc).trans ((add_le_add (short_probability A₀ b A hn ℓ)
      (residual_tail alg A₀ b A hA h₀ dual hdim cut hg)).trans
        (absorb hn' (by exact_mod_cast cut) hg))
  · have hempty : slow = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun U hu => cut (slow_only U hu).1
    rw [hempty, prob, card_empty, Nat.cast_zero, zero_div]
    positivity

end RuntimeTail
end SmoothedSDP
