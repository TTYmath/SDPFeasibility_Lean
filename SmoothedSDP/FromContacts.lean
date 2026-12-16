import SmoothedSDP.Cases
import SmoothedSDP.Main
import SmoothedSDP.ContactDirections

/-!
# Expected cost from the three probability estimates on actual contacts

For each exceptional perturbation, simultaneously construct the two
normalized directions. The profile selection builds the cover and
bounds its number of labels. This leaves the individual probability
estimates, input size inequalities and algorithmic guarantees explicit.
-/

noncomputable section
namespace SmoothedSDP
open Sign Contact Lattice
variable {n m ℓ : ℕ} [NeZero n] [NeZero m]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable (hA : ∀ i, (A i).IsHermitian) (h₀ : A₀.IsHermitian) (b : Fin m → ℝ)

/-- The actual subset of the perturbation space in (7). -/
def badGrid (dual : Bool) (N ℓ : ℕ) : Finset (Perturbation n m ℓ) :=
  exceptional (statistic (ℓ := ℓ) hA h₀ b dual) (precision n N)

def contactScale (N : ℕ) := precisionBase N ^ (1 / 100 : ℝ)
def contactRadius (n N : ℕ) := precisionBase N ^ (n ^ 160)

abbrev Contacts (dual : Bool) (N ℓ : ℕ) :=
  ∀ U : ↥(badGrid hA h₀ b dual N ℓ),
    Witness (perturbed A U.val) A₀ b (contactScale N) (contactRadius n N)

/-- Deterministic input conditions in the contact argument. The additional
inequality is different for each side of the SDP. -/
structure ContactData (dual : Bool) (N ℓ : ℕ) : Prop where
  size : SizeBounds (fun U : ↥(badGrid hA h₀ b dual N ℓ) => symmetric hA U.val) h₀
    (precision n N) (contactScale N) (contactRadius n N)
  primal : dual = false → ∃ i, precision n N < |b i| ∧
    ∀ U : ↥(badGrid hA h₀ b dual N ℓ),
      (Fintype.card (Fin n) : ℝ) * (|b i| + opBound (symmetric hA U.val i)) ≤
        contactScale N * (|b i| - precision n N)
  dualSide : dual = true → precision n N < -leastEig h₀ ∧
    ∀ U : ↥(badGrid hA h₀ b dual N ℓ),
      (∑ i, opBound (symmetric hA U.val i)) ≤ contactScale N * (-leastEig h₀ - precision n N)

theorem make_contacts {dual : Bool} {N : ℕ} (d : ContactData hA h₀ b dual N ℓ) :
    ∃ w : Contacts hA h₀ b dual N ℓ, Cross w ∧
      ∀ U, (if dual then (w U).u else (w U).t) = 0 := by
  have hbad (U : ↥(badGrid hA h₀ b dual N ℓ)) :
      |statistic hA h₀ b dual U.val| ≤ precision n N :=
    (Finset.mem_filter.mp U.property).2
  cases dual with
  | false =>
    obtain ⟨i, hi, h⟩ := d.primal rfl
    obtain ⟨w, ht, hc⟩ := simultaneous_primal d.size i hi h hbad
    exact ⟨w, hc, ht⟩
  | true =>
    obtain ⟨hi, h⟩ := d.dualSide rfl
    obtain ⟨w, hu, hc⟩ := simultaneous_dual d.size b hi h hbad
    exact ⟨w, hc, hu⟩

/-- The reduction now uses the actual profile-defined events. It does
not take a cover, a bound on the number of groups, or contact points
as an assumption. The hypotheses named rows are still substantive. -/
theorem cost_from_contacts {N m₀ K : ℕ} {ξ B C C₀ P : ℝ} (dual : Bool)
    {approximation fast exactCost : Perturbation n m ℓ → ℝ}
    (hn : 2 ≤ n) (hmn : m ≤ n ^ 2) (hN : n ≤ N) (hP : 0 ≤ P)
    (hB : 163 ≤ B) (hξ : 0 < ξ) (htiny : (B + 2) * ξ ≤ 3 / 200)
    (hlarge : 720 ≤ ξ * m₀) (hC₀ : 1 ≤ C₀) (habsorb : 2 * B ≤ C₀ * (3 / 400))
    (hC : max C₀ (2 * (K : ℝ) / (ξ / 720)) ≤ C)
    (bits : C * Real.logb 2 n ≤ (ℓ : ℝ))
    (err : ∀ U, |approximation U - statistic hA h₀ b dual U| ≤ precision n N / 2)
    (hfast : ∀ U, fast U ≤ P)
    (hexact : ∀ U, exactCost U ≤ (2 * (n : ℝ)) ^ (K * m) * P)
    (inputs : m₀ ≤ m → (n : ℝ) ^ C₀ ≤ (2 : ℝ) ^ ℓ → ContactData hA h₀ b dual N ℓ)
    (rows : m₀ ≤ m → (n : ℝ) ^ C₀ ≤ (2 : ℝ) ^ ℓ →
      ∀ w : Contacts hA h₀ b dual N ℓ, Cross w →
        (∀ U, (if dual then (w U).u else (w U).t) = 0) →
        RowBounds (badGrid hA h₀ b dual N ℓ) (fun U => directions (w U))
          n N m ((2 : ℝ) ^ ℓ) ξ B) :
    mean (if m < m₀ then exactCost else signCost approximation fast exactCost (precision n N))
      ≤ (2 + (2 * (N : ℝ)) ^ (K * m₀)) * P := by
  apply cost_from_counts (ι := Label) hA h₀ b dual hn hN hP (by linarith : 0 ≤ B)
    hξ htiny hlarge hC₀ habsorb hC bits err hfast hexact
  intro hm hg
  obtain ⟨w, hc, hz⟩ := make_contacts hA h₀ b (inputs hm hg)
  have hw : 1 < (2 : ℝ) ^ ℓ := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h : (n : ℝ) ≤ (n : ℝ) ^ C₀ := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ n) hC₀
    exact lt_of_lt_of_le (by linarith) (h.trans hg)
  exact (rows hm hg w hc hz).counts hn (Nat.pos_of_ne_zero (NeZero.ne m)) hmn
    (widths_le hmn) hξ (by nlinarith) hw hB (fun U => directions_norm (w U))

end SmoothedSDP
