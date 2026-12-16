import SmoothedSDP.FaceSize
import SmoothedSDP.FaceSlackAffine

/-!
# Estimating the two sign statistics from rational face estimates

Each face is specified by a single positive semidefinite slack matrix.
Given a rational approximation on every face, taking their maximum
does not increase the absolute error.
-/

namespace SmoothedSDP
open Matrix Finset Sign

/-- Absolute approximation of an attained objective value. -/
def ApproxMax (V : Set ℝ) (q : ℚ) (δ : ℝ) : Prop :=
  ∃ w, IsGreatest V w ∧ |(q : ℝ) - w| ≤ δ

/-- Combine the rational outputs of the face optimizations. -/
def faceEstimate {ι : Type} [Fintype ι] [Nonempty ι] (est : ι → ℚ) : ℚ :=
  univ.sup' univ_nonempty est

theorem faceEstimate_bound {ι : Type} [Fintype ι] [Nonempty ι] {V : ι → Set ℝ}
    {x δ : ℝ} (hx : IsGreatest {w | ∃ i, w ∈ V i} x)
    (est : ι → ℚ) (he : ∀ i, ApproxMax (V i) (est i) δ) :
    |(faceEstimate est : ℝ) - x| ≤ δ := by
  rw [abs_le]
  constructor
  · obtain ⟨i, hi⟩ := hx.1
    obtain ⟨w, hw, hδ⟩ := he i
    have hi' : (est i : ℝ) ≤ (faceEstimate est : ℝ) :=
      Rat.cast_le.mpr (le_sup' est (mem_univ i))
    linarith only [hi', hw.2 hi, (abs_le.mp hδ).1]
  · obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty est
    obtain ⟨w, hw, hδ⟩ := he i
    rw [faceEstimate, hi]
    linarith only [hx.2 (show w ∈ {w | ∃ i, w ∈ V i} from ⟨i, hw.1⟩), (abs_le.mp hδ).2]

noncomputable section

variable {n m : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
  (X : Fin m → Matrix (Fin n) (Fin n) ℚ)

def primalSlackValues (f : PrimalFace m) : Set ℝ :=
  (fun u : EuclideanSpace ℝ (Fin m) => u f.1) ''
    {u | (primalSlack (fun i => (X i).map (Rat.cast : ℚ → ℝ))
      (fun i => (b i : ℝ)) (faceD A₀ b X) f u).PosSemidef}

def dualSlackValues (f : DualFace m) : Set ℝ :=
  (fun u : EuclideanSpace ℝ (Option (Fin m)) => u (dualSlot f)) ''
    {u | (dualSlack (fun i => (X i).map (Rat.cast : ℚ → ℝ))
      (A₀.map (Rat.cast : ℚ → ℝ)) (faceD A₀ b X) f u).PosSemidef}

theorem primalSlackValues_eq (f : PrimalFace m) :
    primalSlackValues A₀ b X f = primalFaceValues (fun i => (X i).map (Rat.cast : ℚ → ℝ))
      (fun i => (b i : ℝ)) (faceD A₀ b X) f := by
  rw [primalSlackValues, ← primal_face_image]
  simp only [primal_slack_iff, Set.setOf_mem_eq]

theorem dualSlackValues_eq (f : DualFace m) :
    dualSlackValues A₀ b X f = dualFaceValues (fun i => (X i).map (Rat.cast : ℚ → ℝ))
      (A₀.map (Rat.cast : ℚ → ℝ)) (faceD A₀ b X) f := by
  rw [dualSlackValues, ← dual_face_image]
  simp only [dual_slack_iff, Set.setOf_mem_eq]

variable [NeZero n]

theorem primal_face_estimate [NeZero m]
    (hX : ∀ i, ((X i).map (Rat.cast : ℚ → ℝ)).IsHermitian)
    (est : PrimalFace m → ℚ) {δ : ℝ}
    (he : ∀ f, ApproxMax (primalSlackValues A₀ b X f) (est f) δ) :
    |(faceEstimate est : ℝ) - fP hX (fun i => (b i : ℝ))| ≤ δ := by
  refine faceEstimate_bound ?_ est he
  simp only [primalSlackValues_eq, faceD_cast]
  obtain ⟨hc, hb, _, hf⟩ := faceC_spec A₀ b X
  exact primal_faces hX _ _ (primal_box_bound hX _ hc hf hb)

theorem dual_face_estimate (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian)
    (hX : ∀ i, ((X i).map (Rat.cast : ℚ → ℝ)).IsHermitian)
    (est : DualFace m → ℚ) {δ : ℝ}
    (he : ∀ f, ApproxMax (dualSlackValues A₀ b X f) (est f) δ) :
    |(faceEstimate est : ℝ) - fD hX h₀| ≤ δ := by
  refine faceEstimate_bound ?_ est he
  simp only [dualSlackValues_eq, faceD_cast]
  obtain ⟨hc, _, hB, hf⟩ := faceC_spec A₀ b X
  exact dual_faces hX h₀ _ (fun z hz _ => dual_box_bound hX h₀ hc hf hB z hz)

end
end SmoothedSDP
