import SmoothedSDP.ContactClasses
import SmoothedSDP.MatrixComplement
import SmoothedSDP.FreshColumn

/-!
# Complementarity and fresh columns within one pivot class

The matrix in the complementarity estimate is the same shifted projection
that determines the recorded pivot bands. The fresh-column estimate fixes
the vector direction of this contact before drawing the column.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Contact Matrix Real Scales

variable {n m N ℓ s e u i : ℕ} [NeZero n]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ i, (A i).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {ξ : ℝ} {w : Contacts hA h₀ b dual N ℓ}
variable {k : BandShape n m} {z : MatrixRecord n e} {U : ↥(badGrid hA h₀ b dual N ℓ)}

/-- Equation (38) holds in Frobenius norm at the projection defining the class. -/
theorem inClass.complement (h : inClass w ξ s u k z U)
    (hn : 3 ≤ n) (hnN : n ≤ N) (hmN : m ≤ N) (hℓ : ℓ ≤ N)
    (hA₀ : ∀ i j, |A₀ i j| ≤ (2 : ℝ) ^ N)
    (hf : ∀ l i j, |A l i j| ≤ (2 : ℝ) ^ N) :
    let r := labelRadius N s
    ∃ v₀, CoefficientProjection z.2 (matrixCoords (w U).Y) v₀ r ∧
      let H := fromCoords v₀ + (2 * r) • (1 : Matrix (Fin n) (Fin n) ℝ)
      let S := (w U).t • A₀ + Sign.pencil (perturbed A U.val) (w U).x
      H.PosDef ∧ (H - r • 1).PosSemidef ∧ LargestPivots H z.1 ∧
      (∀ i, 1 ≤ i → i ≤ levels m → ∀ l : Fin n,
        l.val < k.k i ↔ stageRadius N s m i ≤ pivotValue H z.1 l) ∧
      sqrt (∑ i, ∑ j, (S * H) i j ^ 2) ≤ (precisionBase N ^ (s - 3))⁻¹ := by
  obtain ⟨_, _, v₀, hp, hpd, hlo, hσ, hband⟩ := h.2
  have hs : 3 ≤ s := (hn.trans (Nat.le_self_pow (by decide : 100 ≠ 0) n)).trans h.1.2.1
  exact ⟨v₀, hp, hpd, hlo, hσ, hband, (w U).matrix_complement_frobenius hnN hmN hs
    h.1.2.2.1 hA₀ (perturbed_entry_bound hℓ hf U.val) hp⟩

/-- Once x is fixed, a fresh column on the second grid obeys the reverse
stage estimate uniformly in the center. -/
theorem inClass.fresh (h : inClass w ξ s u k z U)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2)
    (hnN : n ≤ N) (hℓ : ℓ ≤ N) (hW : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ)
    (hξ : ξ ≤ 1 / 1000) (hi : i < levels m) (c : ℝ) :
    Grid.prob (fun y : Fin m → Fin (secondWidth (2 ^ ℓ)) =>
      |(∑ j, ((y j).val : ℝ) * (w U).x j) - c| ≤
        4 * (precisionBase N ^ (s - stageNat s (depth m) (i + 1) - 20))⁻¹) ≤
      ((2 : ℝ) ^ ℓ) ^ (-psi (beta ((2 : ℝ) ^ ℓ) (true, s, e, u)) (depth m) (i + 1)) :=
  fresh_column hn hm hmn hnN hℓ hW hξ h.1 (directions_norm (w U) false) hi c

end SmoothedSDP.Lattice
