import SmoothedSDP.LowProfile
import SmoothedSDP.Encoded

/-!
# Reduction after the two low-profile cases

The only remaining probability input is the first row of Lemma 5.
The encoded statement also requires the cost and correctness contracts
for the routines in Appendix A.
-/
noncomputable section
namespace SmoothedSDP
open Contact Sign Lattice
variable {n m N ℓ K L : ℕ} [NeZero n] [NeZero m]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ i, (A i).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {ξ B : ℝ} {sufficient : ℝ → ℝ}

/-- First row of Lemma 5, on a family of contacts for the exceptional grid. -/
def HighBound (w : Contacts hA h₀ b dual N ℓ) (ξ : ℝ) : Prop :=
  prob (part (badGrid hA h₀ b dual N ℓ)
    fun U => high (directions (w U)) ((2 : ℝ) ^ ℓ) ξ n N m) ≤
      ((2 : ℝ) ^ ℓ) ^ (-(ξ * m) / 360)

omit [NeZero m] in
/-- The entire vector estimate follows from the rational input, dimension
and active grid cutoffs. No additional estimates for low profiles remain. -/
theorem HighBound.two (t : Thresholds B K sufficient) (hB : 200000 ≤ B)
    {w : Contacts hA h₀ b dual N ℓ} (hh : HighBound w t.ξ)
    (hdim : m < n * (n + 1) / 2) (hnN : n ≤ N) (hmN : m ≤ N) (hℓ : ℓ ≤ N)
    (hbase : ∀ i j, BoundedRational N (A₀ i j))
    (hfixed : ∀ i j k, BoundedRational N (A i j k))
    (hcut : t.m₀ ≤ m) (hgrid : (n : ℝ) ^ t.C₀ ≤ (2 : ℝ) ^ ℓ) :
    TwoBounds w t.ξ B := by
  obtain ⟨hn,hm,_,hw⟩ := t.matrix_range (by linarith) hdim hcut hgrid
  exact ⟨hh,fun s e u _ => fixed_vector w s e u hn hm hdim hnN hmN hℓ
    (fun i j => (hbase i j).abs_le) (fun l i j => (hfixed l i j).abs_le)
    (matrix_width hn hw) t.small hB⟩

variable (hA : ∀ i, (A i).IsHermitian) (h₀ : A₀.IsHermitian) (b : Fin m → ℝ)

/-- Conditional version of Proposition 2. No time or accuracy assumptions
on any algorithm are necessary for this probability statement. -/
theorem proposition2_after_vector (t : Thresholds B K sufficient) (hB : 200000 ≤ B) (dual : Bool)
    (hdim : m < n * (n + 1) / 2) (hnN : n ≤ N) (hmN : m ≤ N) (hℓ : ℓ ≤ N)
    (hbase : ∀ i j, BoundedRational N (A₀ i j))
    (hfixed : ∀ i j k, BoundedRational N (A i j k))
    (hb : ∀ i, BoundedRational N (b i))
    (hp : dual = false → b ≠ 0) (hd : dual = true → ¬ A₀.PosSemidef)
    (hcut : t.m₀ ≤ m) (hgrid : (n : ℝ) ^ t.C₀ ≤ (2 : ℝ) ^ ℓ)
    (tests : ∀ w : Contacts hA h₀ b dual N ℓ, Cross w →
      (∀ U, (if dual then (w U).u else (w U).t) = 0) → HighBound w t.ξ) :
    prob (badGrid hA h₀ b dual N ℓ) ≤ ((2 : ℝ) ^ ℓ) ^ (-(t.ξ / 720 * m)) := by
  apply proposition2_residual hA h₀ b t hB dual hdim hnN hmN hℓ hbase hfixed hb hp hd hcut hgrid
  obtain ⟨w,hc,hz⟩ := make_contacts hA h₀ b
    (ContactData.of_rational hA h₀ b dual hnN hmN hℓ hbase hfixed hb hp hd)
  refine le_trans ?_ (tests w hc hz)
  unfold prob
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (by positivity)
  intro U hU
  obtain ⟨hu,hu'⟩ := Finset.mem_sdiff.mp hU
  let V : ↥(badGrid hA h₀ b dual N ℓ) := ⟨U,hu⟩
  apply mem_part V
  by_contra hlow
  exact hu' (mem_part V ⟨w V,hlow⟩)

end SmoothedSDP

namespace SmoothedSDP
open Matrix Contact Sign Schedule

variable {n m ℓ K L : ℕ} {B : ℝ} {sufficient : ℝ → ℝ}

variable [NeZero n] [NeZero m]
variable (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (A : RatTuple n m)

local notation "R₀" => A₀.map (Rat.cast : ℚ → ℝ)
local notation "v" => (fun i => (b i : ℝ))
local notation "N" => gridSize A₀ b A ℓ

/-- Conditional decision and expected work for the rational input model.
Both solver contracts and the high-profile estimate remain explicit. -/
theorem theorem1_after_vector (hA : ∀ i, (realTuple A i).IsHermitian) (h₀ : (R₀).IsHermitian)
    (t : Thresholds B K sufficient) (hB : 200000 ≤ B) (dual : Bool)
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
        (∀ U, (if dual then (w U).u else (w U).t) = 0) → HighBound w t.ξ) :
    (∀ U : Perturbation n m ℓ, let X := perturbedRat A U
      Schedule.answer dual (fun j => (est X j : ℝ)) (time X) (steps X) (exactAnswer X) ↔
        feasible (realTuple X) R₀ v dual) ∧
    mean (fun U : Perturbation n m ℓ => let X := perturbedRat A U
      charge (fun j => (est X j : ℝ)) (time X) (steps X)) ≤
        2 * (2 * (N : ℝ)) ^ (K * t.m₀ + 267 * (3 * L + 1) + 1) := by
  obtain ⟨hnN,hmN,hℓ,hbase,hfixed,_⟩ :=
    gridSize_bounds A₀ b A (NeZero.pos n) (NeZero.pos m) (le_refl N)
  refine theorem1_encoded A₀ b A hA h₀ t (by linarith) dual est time exactAnswer steps
    hdim hp hd bits err correct hfast hexact ?_
  intro hcut hgrid w hc hz
  exact HighBound.two t hB (tests hcut hgrid w hc hz) hdim hnN hmN hℓ hbase hfixed hcut hgrid

end SmoothedSDP
