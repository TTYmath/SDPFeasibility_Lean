import SmoothedSDP.HighArray
import SmoothedSDP.HighCover
import SmoothedSDP.AfterVector

/-!
# The remaining geometric task in Appendix C

The hypothesis here asks for integer shifts and center data for arrays
satisfying the cross inequalities. All counting, shift retention and
decoding steps after those data have been produced are consequences.
-/

noncomputable section
namespace SmoothedSDP
open Contact Lattice Matrix Finset

/-- Geometric construction for arrays satisfying (52). The two directions
may depend on the whole array. No probability bound is assumed here. -/
def ArrayConstruction (n m N ℓ : ℕ) (ξ : ℝ) : Prop :=
  ∀ {Ω : Type} (S : Finset Ω) (base : Ω → Translation.ArrayZ m (triangleDim n)),
    Function.Injective base →
    (∀ u i j, 0 ≤ base u i j ∧ base u i j < ((2 ^ ℓ : ℕ) : ℤ)) →
    ∀ (x : Ω → Fin m → ℝ) (y : Ω → Fin (triangleDim n) → ℝ),
    (∀ u ∈ S, ∀ i, |x u i| ≤ 2) → (∀ u ∈ S, ∀ j, |y u j| ≤ 2) →
    (∀ u ∈ S, ξ * m ≤ profile ((2 : ℝ)^ℓ) (x u) (contactRadius n N)⁻¹) →
    (∀ u ∈ S, ξ * m ≤ profile ((2 : ℝ)^ℓ) (y u) (contactRadius n N)⁻¹) →
    (∀ u ∈ S, ∀ v ∈ S, x v ⬝ᵥ toReal (base u - base v) *ᵥ y u ≤
      (contactRadius n N ^ 10)⁻¹) →
    Translation.Construction base (2 ^ ℓ) (ξ * m) S

variable {n m N ℓ K : ℕ} [NeZero n] [NeZero m]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ i, (A i).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {ξ B : ℝ} {sufficient : ℝ → ℝ}

theorem high_of_arrays (w : Contacts hA h₀ b dual N ℓ) (hc : Cross w)
    (hn : 3 ≤ n) (hm : m ≤ n ^ 2) (hw : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ)
    (hx : 0 ≤ ξ) (build : ArrayConstruction n m N ℓ ξ) :
    HighBound w ξ := by
  classical
  let G := badGrid hA h₀ b dual N ℓ
  let S := G.attach.filter fun U => high (directions (w U)) ((2 : ℝ) ^ ℓ) ξ n N m
  let base := fun U : ↥G => digitArray U.val
  have hi : Function.Injective base := (digitArray_injective n m ℓ).comp Subtype.val_injective
  have hb (U : ↥G) (i j) :
      0 ≤ base U i j ∧ base U i j < ((2 ^ ℓ : ℕ) : ℤ) := by
    simpa using digitArray_bounds U.val i j
  have hc' := build S base hi hb (fun U => (w U).x) (fun U => matrixCoords (w U).Y)
    (fun U _ => directions_entry (w U) false) (fun U _ => directions_entry (w U) true)
    (fun _ hu => (mem_filter.mp hu).2 false) (fun _ hu => (mem_filter.mp hu).2 true)
    (fun U _ V _ => array_pair hc U V)
  have hd : triangleDim n ≤ n ^ 2 := widths_le hm true
  have hd₀ : 0 < triangleDim n := Fintype.card_pos
  have hw' : (n : ℝ) ^ 1000 ≤ ((2 ^ ℓ : ℕ) : ℝ) := by simpa using hw
  have ht := (hc'.cover hn hm hd (NeZero.pos m) hd₀ hw').bound hi hb hn hm hd hw'
    (mul_nonneg hx (Nat.cast_nonneg m))
  change ((S.image Subtype.val).card : ℝ) / Fintype.card (Perturbation n m ℓ) ≤ _
  rw [card_image_of_injective _ Subtype.val_injective,card_perturbation]
  push_cast at ht ⊢
  exact ht

/-- Proposition 2 with the construction of the translations as the sole
outstanding geometric hypothesis. -/
theorem proposition2_from_arrays (hA : ∀ i, (A i).IsHermitian) (h₀ : A₀.IsHermitian)
    (b : Fin m → ℝ) (t : Thresholds B K sufficient) (hB : 200000 ≤ B) (dual : Bool)
    (hdim : m < n * (n + 1) / 2) (hnN : n ≤ N) (hmN : m ≤ N) (hℓ : ℓ ≤ N)
    (hbase : ∀ i j, BoundedRational N (A₀ i j))
    (hfixed : ∀ i j k, BoundedRational N (A i j k))
    (hb : ∀ i, BoundedRational N (b i))
    (hp : dual = false → b ≠ 0) (hd : dual = true → ¬ A₀.PosSemidef)
    (hcut : t.m₀ ≤ m) (hgrid : (n : ℝ) ^ t.C₀ ≤ (2 : ℝ) ^ ℓ)
    (build : ArrayConstruction n m N ℓ t.ξ) :
    prob (badGrid hA h₀ b dual N ℓ) ≤ ((2 : ℝ) ^ ℓ) ^ (-(t.ξ / 720 * m)) := by
  obtain ⟨hn,_,hm,hw⟩ := t.matrix_range (by linarith) hdim hcut hgrid
  apply proposition2_after_vector hA h₀ b t hB dual hdim hnN hmN hℓ
    hbase hfixed hb hp hd hcut hgrid
  exact fun w hc _ => high_of_arrays w hc hn hm (matrix_width hn hw) t.pos.le build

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
This version requires the geometric construction and the solver contracts. -/
theorem theorem1_from_arrays (hA : ∀ i, (realTuple A i).IsHermitian) (h₀ : (R₀).IsHermitian)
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
    (build : t.m₀ ≤ m → (n : ℝ) ^ t.C₀ ≤ (2 : ℝ) ^ ℓ → ArrayConstruction n m N ℓ t.ξ) :
    (∀ U : Perturbation n m ℓ, let X := perturbedRat A U
      Schedule.answer dual (fun j => (est X j : ℝ)) (time X) (steps X) (exactAnswer X) ↔
        feasible (realTuple X) R₀ v dual) ∧
    mean (fun U : Perturbation n m ℓ => let X := perturbedRat A U
      charge (fun j => (est X j : ℝ)) (time X) (steps X)) ≤
        2 * (2 * (N : ℝ)) ^ (K * t.m₀ + 267 * (3 * L + 1) + 1) := by
  refine theorem1_after_vector A₀ b A hA h₀ t hB dual est time exactAnswer steps hdim hp hd bits
    err correct hfast hexact ?_
  intro hcut hgrid w hc _
  obtain ⟨hn,_,hm,hw⟩ := t.matrix_range (by linarith) hdim hcut hgrid
  exact high_of_arrays w hc hn hm (matrix_width hn hw) t.pos.le (build hcut hgrid)

end SmoothedSDP
