import SmoothedSDP.FaceRadiusCoordinates

/-!
# A single positive semidefinite constraint for each bounded face

The first block is the matrix slack. In the diagonal block each free
coordinate, including w, contributes its lower and upper slacks. The
primal problem has one further entry for the right-hand side inequality.
-/

noncomputable section
namespace SmoothedSDP
open Sign Matrix

variable {ι : Type} {n m : ℕ}

private theorem blocks_psd [Finite ι] [DecidableEq ι] (A : Matrix (Fin n) (Fin n) ℝ) (u : ι → ℝ) :
    (fromBlocks A 0 0 (diagonal u)).PosSemidef ↔ A.PosSemidef ∧ ∀ i, 0 ≤ u i := by
  letI := Fintype.ofFinite ι
  rw [← posSemidef_diagonal_iff]
  constructor
  · intro h
    exact ⟨h.submatrix Sum.inl, h.submatrix Sum.inr⟩
  · rintro ⟨hA, hu⟩
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (IsHermitian.fromBlocks hA.1 (by simp) hu.1) fun x => ?_
    rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add, dotProduct,
      Fintype.sum_sum_type]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
      (hu.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

def faceBoxSlack (I : ι → ℝ × ℝ) (u : EuclideanSpace ℝ ι) (r : ι × Bool) : ℝ :=
  if r.2 then (I r.1).2 - u r.1 else u r.1 - (I r.1).1

private theorem faceBoxSlack_iff (I : ι → ℝ × ℝ) (u : EuclideanSpace ℝ ι) :
    (∀ r, 0 ≤ faceBoxSlack I u r) ↔ ∀ i, (I i).1 ≤ u i ∧ u i ≤ (I i).2 := by
  constructor
  · intro h i
    exact ⟨sub_nonneg.mp (h (i, false)), sub_nonneg.mp (h (i, true))⟩
  · rintro h ⟨i, b⟩
    cases b
    · exact sub_nonneg.mpr (h i).1
    · exact sub_nonneg.mpr (h i).2

def primalIntervals (D : ℝ) (f : PrimalFace m) (i : Fin m) : ℝ × ℝ :=
  if i = f.1 then (-(2 * D), 2 * D) else (-1, 1)

def dualIntervals (D : ℝ) (f : DualFace m) (i : Option (Fin m)) : ℝ × ℝ :=
  if i = dualSlot f then (-(2 * D), 2 * D) else i.elim (0, 1) (fun _ => (-1, 1))

private theorem primal_box_slack (D : ℝ) (f : PrimalFace m) (u : EuclideanSpace ℝ (Fin m)) :
    (∀ r, 0 ≤ faceBoxSlack (primalIntervals D f) u r) ↔
      |u f.1| ≤ 2 * D ∧ onPrimalFace f (primalFacePoint f u) := by
  rw [faceBoxSlack_iff]
  constructor
  · intro h
    refine ⟨abs_le.mpr (by simpa [primalIntervals] using h f.1), fun i => ?_,
      by simp [primalFacePoint]⟩
    by_cases hi : i = f.1
    · rw [primalFacePoint, if_pos hi]
      split <;> simp
    · rw [primalFacePoint, if_neg hi, abs_le]
      simpa only [primalIntervals, if_neg hi] using h i
  · rintro ⟨hw, hx, _⟩ i
    by_cases hi : i = f.1
    · simpa [hi, primalIntervals] using abs_le.mp hw
    · simpa only [primalIntervals, primalFacePoint, if_neg hi] using abs_le.mp (hx i)

private theorem dual_box_slack (D : ℝ) (f : DualFace m)
    (u : EuclideanSpace ℝ (Option (Fin m))) :
    (∀ r, 0 ≤ faceBoxSlack (dualIntervals D f) u r) ↔
      |u (dualSlot f)| ≤ 2 * D ∧ onDualFace f (dualFacePoint f u) := by
  rw [faceBoxSlack_iff]
  constructor
  · intro h
    refine ⟨abs_le.mpr (by simpa [dualIntervals] using h (dualSlot f)), ?_⟩
    cases f with
    | none =>
      refine ⟨zero_le_one, le_rfl, fun i => ?_, rfl⟩
      simpa [dualIntervals, dualSlot, dualFacePoint, abs_le] using h (some i)
    | some a =>
      have ht : 0 ≤ u none ∧ u none ≤ 1 := by simpa [dualIntervals, dualSlot] using h none
      refine ⟨ht.1, ht.2, fun i => ?_, by simp [dualFacePoint]⟩
      by_cases hi : i = a.1
      · simp only [dualFacePoint, if_pos hi]
        split <;> simp
      · simpa [dualIntervals, dualSlot, dualFacePoint, hi, abs_le] using h (some i)
  · rintro ⟨hw, ht, ht', hx, _⟩ i
    by_cases hi : i = dualSlot f
    · simpa [hi, dualIntervals] using abs_le.mp hw
    rw [dualIntervals, if_neg hi]
    cases f with
    | none =>
      cases i with
      | none => exact (hi rfl).elim
      | some i => exact abs_le.mp (hx i)
    | some a =>
      cases i with
      | none => exact ⟨ht, ht'⟩
      | some i =>
        have hia : i ≠ a.1 := fun h => hi (congrArg some h)
        simpa [dualFacePoint, hia] using abs_le.mp (hx i)

/-- The scalar block records the primal inequality first, then both box
slacks of each free coordinate. -/
def primalScalars (b : Fin m → ℝ) (D : ℝ) (f : PrimalFace m)
    (u : EuclideanSpace ℝ (Fin m)) (r : Option (Fin m × Bool)) : ℝ :=
  r.elim (-(primalFacePoint f u ⬝ᵥ b) - u f.1) (faceBoxSlack (primalIntervals D f) u)

def primalSlack (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ)
    (D : ℝ) (f : PrimalFace m) (u : EuclideanSpace ℝ (Fin m)) :=
  fromBlocks (pencil A (primalFacePoint f u) - u f.1 • 1) 0 0
    (diagonal (primalScalars b D f u))

def dualSlack (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (D : ℝ) (f : DualFace m) (u : EuclideanSpace ℝ (Option (Fin m))) :=
  fromBlocks ((dualFacePoint f u).1 • B + pencil A (dualFacePoint f u).2 - u (dualSlot f) • 1)
    0 0 (diagonal (faceBoxSlack (dualIntervals D f) u))

theorem primal_slack_iff (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ)
    (D : ℝ) (f : PrimalFace m) (u : EuclideanSpace ℝ (Fin m)) :
    (primalSlack A b D f u).PosSemidef ↔ u ∈ primalFaceDomain A b D f := by
  rw [primalSlack, blocks_psd]
  constructor
  · rintro ⟨hs, hp⟩
    obtain ⟨hw, hx⟩ := (primal_box_slack D f u).mp fun r => hp (some r)
    exact ⟨hw, hx, hs, sub_nonneg.mp (hp none)⟩
  · rintro ⟨hw, hx, hs, hp⟩
    refine ⟨hs, ?_⟩
    rintro (_ | r)
    · exact sub_nonneg.mpr hp
    · exact (primal_box_slack D f u).mpr ⟨hw, hx⟩ r

theorem dual_slack_iff (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (D : ℝ) (f : DualFace m) (u : EuclideanSpace ℝ (Option (Fin m))) :
    (dualSlack A B D f u).PosSemidef ↔ u ∈ dualFaceDomain A B D f := by
  rw [dualSlack, blocks_psd, dual_box_slack]
  exact ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩

end SmoothedSDP
