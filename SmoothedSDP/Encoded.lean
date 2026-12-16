import SmoothedSDP.Parallel
import SmoothedSDP.PerturbedSize

/-!
# Theorem 1 with explicit rational input lengths

The tests receive only the realized rational tuple, with the common
data A₀ and b fixed. Their assumed time bounds refer to its dense length.
The expectation is bounded in terms of the fixed data and the number of
independent random bits. No original size is needed in the stopping rule.
-/
noncomputable section
namespace SmoothedSDP
open Matrix Contact Sign Schedule
variable {n m ℓ K L : ℕ} {B : ℝ} {sufficient : ℝ → ℝ}

abbrev RatTuple (n m : ℕ) := Fin m → Matrix (Fin n) (Fin n) ℚ

def realTuple (A : RatTuple n m) : InputTuple n m :=
  fun i => (A i).map (Rat.cast : ℚ → ℝ)

private theorem realTuple_inj : Function.Injective (realTuple (n := n) (m := m)) := by
  intro A D h
  funext i
  ext j k
  exact Rat.cast_injective (α := ℝ) (congrFun (congrFun (congrFun h i) j) k)

theorem size_pow {a q : ℕ} (hq : 2 ≤ q) (ha : a ≤ 4 * q) :
    a ^ L ≤ q ^ (3 * L) := by
  rw [pow_mul, pow_succ]
  exact Nat.pow_le_pow_left (ha.trans (Nat.mul_le_mul_right q
    (show 2 ^ 2 ≤ q ^ 2 from Nat.pow_le_pow_left hq _))) _

variable [NeZero n] [NeZero m]
variable (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (A : RatTuple n m)

local notation "R₀" => A₀.map (Rat.cast : ℚ → ℝ)
local notation "v" => (fun i => (b i : ℝ))
local notation "N" => gridSize A₀ b A ℓ

/-- Conditional decision and expected work for the rational input model.
Both solver contracts and the two estimates in TwoBounds remain explicit. -/
theorem theorem1_encoded (hA : ∀ i, (realTuple A i).IsHermitian) (h₀ : (R₀).IsHermitian)
    (t : Thresholds B K sufficient) (hB : 62589 ≤ B) (dual : Bool)
    (est : RatTuple n m → ℕ → ℚ) (time : RatTuple n m → ℕ → ℕ)
    (exactAnswer : RatTuple n m → Prop) (steps : RatTuple n m → ℕ)
    (hdim : m < n * (n + 1) / 2)
    (hp : dual = false → v ≠ 0) (hd : dual = true → ¬ (R₀).PosSemidef)
    (bits : t.C * Real.logb 2 n ≤ (ℓ : ℝ))
    (err : ∀ (U : Perturbation n m ℓ) j,
      |(est (perturbedRat A U) j : ℝ) - statistic hA h₀ v dual U| ≤ delta j)
    (correct : ∀ U : Perturbation n m ℓ,
      exactAnswer (perturbedRat A U) ↔ feasible (realTuple (perturbedRat A U)) R₀ v dual)
    (hfast : ∀ (U : Perturbation n m ℓ) j, let X := perturbedRat A U
      time X j ≤ (denseSize A₀ b X + 2 ^ j) ^ L)
    (hexact : ∀ U : Perturbation n m ℓ, let X := perturbedRat A U
      steps X ≤ (2 * n) ^ (K * m) * (2 * denseSize A₀ b X) ^ L)
    (tests : t.m₀ ≤ m → (n : ℝ) ^ t.C₀ ≤ (2 : ℝ) ^ ℓ →
      ∀ w : Contacts hA h₀ v dual N ℓ, Cross w →
        (∀ U, (if dual then (w U).u else (w U).t) = 0) → TwoBounds w t.ξ B) :
    (∀ U : Perturbation n m ℓ, let X := perturbedRat A U
      Schedule.answer dual (fun j => (est X j : ℝ)) (time X) (steps X) (exactAnswer X) ↔
        feasible (realTuple X) R₀ v dual) ∧
    mean (fun U : Perturbation n m ℓ => let X := perturbedRat A U
      charge (fun j => (est X j : ℝ)) (time X) (steps X)) ≤
        2 * (2 * (N : ℝ)) ^ (K * t.m₀ + 267 * (3 * L + 1) + 1) := by
  obtain ⟨hnN,hmN,hℓ,hbase,hfixed,hb⟩ :=
    gridSize_bounds A₀ b A (NeZero.pos n) (NeZero.pos m) (le_refl N)
  have hN : 2 ≤ N := by
    have hm := NeZero.ne m
    by_contra! h
    have hh : n * (n+1) ≤ 1 * 2 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hsize (U : Perturbation n m ℓ) :
      denseSize A₀ b (perturbedRat A U) ≤ 4 * N := perturbed_denseSize A₀ b A U
  let back : InputTuple n m → RatTuple n m := Function.invFun realTuple
  have hcast (U : Perturbation n m ℓ) :
      realTuple (perturbedRat A U) = perturbed (realTuple A) U := cast_perturbedRat A U
  have hback (U : Perturbation n m ℓ) :
      back (perturbed (realTuple A) U) = perturbedRat A U := by
    rw [← hcast U]
    exact Function.leftInverse_invFun realTuple_inj _
  have res := theorem1_parallel hA h₀ v t hB dual
    (fun X j => (est (back X) j : ℝ)) (fun X => time (back X))
    (fun X => exactAnswer (back X)) (fun X => steps (back X))
    hdim hnN hmN hℓ hbase hfixed hb hp hd bits (L := 3 * L)
    (by intro U j; rw [hback]; exact err U j)
    (by intro U; rw [hback, ← hcast]; exact correct U)
    (by
      intro U j
      rw [hback]
      apply (hfast U j).trans
      apply size_pow (hN.trans (Nat.le_add_right _ _))
      rw [Nat.mul_add]
      exact Nat.add_le_add (hsize U) (Nat.le_mul_of_pos_left _ (by decide)))
    (by
      intro U
      rw [hback]
      exact (hexact U).trans (Nat.mul_le_mul_left _
        (size_pow (by omega) (by have := hsize U; omega)))) tests
  simp only [hback] at res
  simpa only [hcast] using res

end SmoothedSDP
