import SmoothedSDP.ClassCount
import SmoothedSDP.ShapeChoice

/-!
# Lemma 6. Counting subspaces by pivot columns

For each band shape the finite list is chosen before the pair (Y,E).
Every eligible pair has an entry giving its real row space, the order
of largest diagonal pivots, and the exact pivot thresholds. The result
allows ties in the choice of the optimal subspace and the pivot order.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Finset Matrix Real Contact
variable {n m e N A : ℕ} [NeZero n] {W ξ β D : ℝ}

def labelRadius (N A : ℕ) := (precisionBase N ^ A)⁻¹

theorem labelRadius_pos (N A : ℕ) : 0 < labelRadius N A :=
  inv_pos.mpr (pow_pos (zero_lt_one.trans (precisionBase_gt_one N)) _)

/-- Intrinsic hypotheses on a pair in the matrix case. The row matrix
Q represents the rational space and may be any primitive basis. -/
structure Eligible (m N A : ℕ) (W ξ β D : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin e) (Fin (triangleDim n)) ℤ) : Prop where
  psd : Y.PosSemidef
  norm : maxDiag Y = 1
  admissible : Admissible Q (matrixCoords Y) (labelRadius N A)
  covolume : height Q = D
  optimum : profile W (matrixCoords Y) (labelRadius N A) = β
  both : ∀ s : ℕ, 1 ≤ s → s ≤ A →
    let F := profile W (matrixCoords Y) (labelRadius N s)
    β * Scales.root8 (s / (A : ℝ)) ≤ F ∧ β - F ≤ ξ * m * logb n (A / (s : ℝ))

/-- Conditions defining a pivot class on the projected coefficients.
All comparisons use the original shift and precision base. -/
def PivotClass (N A : ℕ) (D : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ)
    (b : BandShape n m) (z : MatrixRecord n e) : Prop :=
  let r := labelRadius N A
  Function.Surjective z.2.mulVec ∧ height z.2 = D ∧
  ∃ v₀, CoefficientProjection z.2 (matrixCoords Y) v₀ r ∧
    let H := fromCoords v₀ + (2 * r) • (1 : Matrix (Fin n) (Fin n) ℝ)
    H.PosDef ∧ (H - r • 1).PosSemidef ∧ LargestPivots H z.1 ∧
    ∀ i, 1 ≤ i → i ≤ levels m → ∀ l : Fin n,
      l.val < b.k i ↔ stageRadius N A m i ≤ pivotValue H z.1 l

variable (d : LabelParameters n m (triangleDim n) e N A W ξ β D)

include d in
theorem place_pair (Y : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin e) (Fin (triangleDim n)) ℤ) (h : Eligible m N A W ξ β D Y Q) :
    ∃ (b : BandShape n m) (z : MatrixRecord n e),
      RecordOccurs N A W ξ β D (2 * labelRadius N A) b z ∧
      realRowSpace z.2 = realRowSpace Q ∧ PivotClass N A D Y b z := by
  obtain ⟨v₀,hp⟩ := h.admissible.projection
  obtain ⟨c,hg,he,hv⟩ := encode_space d Q h.admissible.1 h.covolume
    (matrixCoords Y) v₀ hp.mem hp.error h.optimum h.both
  have herr := hp.error
  rw [← hv] at herr
  have hr := labelRadius_pos N A
  obtain ⟨hpd,hdiag⟩ := pivot_input c.basis c.coords hr h.psd h.norm herr
  have hlo := pivot_lower c.basis c.coords hr h.psd herr
  obtain ⟨σ,b,hσ,hstop,hband⟩ := choose_shape d hpd hdiag
  refine ⟨b,(σ,c.basis),⟨c,rfl,hg,hpd,hstop⟩,he,?_⟩
  obtain ⟨v,hm,_⟩ := hg.model
  refine ⟨hm.onto, (height_eq_of_realRowSpace_eq hm.onto h.admissible.1 he).trans h.covolume,
    v₀,⟨?_,?_,hp.error⟩,?_⟩
  · change v₀ ∈ realRowSpace c.basis
    rw [he]
    exact hp.mem
  · change _ = coefficientDist _ (realRowSpace c.basis) ^ 2
    rw [he]
    exact hp.nearest
  · have hmat := labelMatrix_triangle c.basis c.coords (2 * labelRadius N A)
    rw [hv] at hmat
    rw [← hmat]
    exact ⟨hpd,hlo,hσ,hband⟩

include d in
/-- The bound is n^(80em+J) W^(131eξm) D^min(m,J) times the product
of the excess-label costs in the manuscript. The catalogues cover all
eligible pairs, including a continuum of possible projected values. -/
theorem lemma6 :
    ∃ L : BandShape n m → Finset (MatrixRecord n e),
      (∀ b, ((L b).card : ℝ) ≤ b.classBound e W ξ β D) ∧
      ∀ Y Q, Eligible m N A W ξ β D (n := n) (e := e) Y Q →
        ∃ (b : BandShape n m) (z : MatrixRecord n e), z ∈ L b ∧
          realRowSpace z.2 = realRowSpace Q ∧ PivotClass N A D Y b z := by
  choose L hsize hall using fun b => record_catalogue d b (2 * labelRadius N A)
  refine ⟨L,hsize,?_⟩
  intro Y Q h
  obtain ⟨b,z,hz,hE,hc⟩ := place_pair d Y Q h
  exact ⟨b,z,(hall b z).mpr hz,hE,hc⟩

end SmoothedSDP.Lattice
