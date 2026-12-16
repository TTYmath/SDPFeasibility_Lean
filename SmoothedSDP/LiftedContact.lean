import SmoothedSDP.PivotLift
import SmoothedSDP.PivotInverse
import SmoothedSDP.PivotLDL
import SmoothedSDP.PivotRight

/-!
# The core inequalities for a contact in a recorded class

Rows of L retain the original indexing. Columns have pivot indices, so
the two factors in the congruence also implement the permutation.
-/
noncomputable section
namespace SmoothedSDP.Lattice
open Contact Matrix Scales Real

variable {n m N ℓ s e u : ℕ} [NeZero n]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ i, (A i).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {ξ : ℝ} {w : Contacts hA h₀ b dual N ℓ}
variable {k : BandShape n m} {z : MatrixRecord n e} {U : ↥(badGrid hA h₀ b dual N ℓ)}

def liftRadius (N s m i : ℕ) : ℝ :=
  (precisionBase N ^ (s - stageNat s (depth m) (i+1) - 4))⁻¹

/-- Equations (43) and (44), simultaneously for all the bands of one class. -/
theorem inClass.lifted (h : inClass w ξ s u k z U)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hnN : n ≤ N) (hmN : m ≤ N)
    (hℓ : ℓ ≤ N) (hA₀ : ∀ i j, |A₀ i j| ≤ (2 : ℝ) ^ N)
    (hf : ∀ l i j, |A l i j| ≤ (2 : ℝ) ^ N) :
    let r := labelRadius N s
    ∃ v₀, CoefficientProjection z.2 (matrixCoords (w U).Y) v₀ r ∧
      let H := fromCoords v₀ + (2 * r) • (1 : Matrix (Fin n) (Fin n) ℝ)
      let S := (w U).t • A₀ + Sign.pencil (perturbed A U.val) (w U).x
      H.PosDef ∧ (H - r • 1).PosSemidef ∧ LargestPivots H z.1 ∧
      (∀ i, 1 ≤ i → i ≤ levels m → ∀ l : Fin n,
        l.val < k.k i ↔ stageRadius N s m i ≤ pivotValue H z.1 l) ∧
      ∃ L M : Matrix (Fin n) (Fin n) ℝ,
        H = L * diagonal (pivotValue H z.1) * Lᵀ ∧
        (∀ i, L (z.1 i) i = 1) ∧ (∀ i j, i < j → L (z.1 i) j = 0) ∧
        (∀ i j, |L i j| ≤ 1) ∧ L * M = 1 ∧ M * L = 1 ∧
        (∀ i j, |M i j| ≤ (2 : ℝ) ^ n) ∧
        ∀ i, i < levels m → ∀ p : Core n (k.k (levels m)), p.val.2.val < k.k (i+1) →
          |coreMap _ L S p| ≤ liftRadius N s m i := by
  obtain ⟨v₀,hp,hpd,hlo,hσ,hband,hfrob⟩ := h.complement hn hnN hmN hℓ hA₀ hf
  obtain ⟨L,hfac,hd,hu,hL,_⟩ := pivot_ldl hpd hσ
  obtain ⟨M,hLM,hML,hM⟩ := pivot_inverse hd hu hL
  refine ⟨v₀,hp,hpd,hlo,hσ,hband,L,M,hfac,hd,hu,hL,hLM,hML,hM,?_⟩
  intro i hi p hl
  have hs := stage_complement (A := s) hn hm hmn h.1.2.1 (show i+1 ≤ levels m from hi)
  have hδ := (hband (i+1) (by omega) hi p.val.2).mp hl
  exact pivot_lift hnN hfac hML hL hM hfrob
    (s := stageNat s (depth m) (i+1)) (by omega) p.val.1 p.val.2 hδ

end SmoothedSDP.Lattice
