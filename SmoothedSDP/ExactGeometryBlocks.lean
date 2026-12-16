import SmoothedSDP.ExactGeometryBase

/-! Splitting off the scalar block of the two exact pencils. -/
noncomputable section
namespace SmoothedSDP.Exact
open Matrix Sign
variable {n m : ℕ}

theorem border_psd {H : Matrix (Fin n) (Fin n) ℝ} {z : ℝ} :
    (border z H).PosSemidef ↔ 0 ≤ z ∧ H.PosSemidef := by
  constructor
  · intro h
    have he : (border z H).submatrix Fin.succ Fin.succ = H := by
      ext; simp [border]
    exact ⟨by simpa [border] using h.diag_nonneg (i := 0),
      he ▸ h.submatrix Fin.succ⟩
  · rintro ⟨hz, hH⟩
    refine PosSemidef.of_dotProduct_mulVec_nonneg (border_symm z hH.1) fun v => ?_
    have he : star v ⬝ᵥ (border z H *ᵥ v) = v 0 * (z * v 0) +
        star (v ∘ Fin.succ) ⬝ᵥ (H *ᵥ (v ∘ Fin.succ)) := by
      simp [dotProduct, mulVec, Fin.sum_univ_succ, border]
    rw [he]
    apply add_nonneg _ (hH.dotProduct_mulVec_nonneg _)
    rw [← mul_assoc, mul_comm _ z, mul_assoc]
    exact mul_nonneg hz (mul_self_nonneg _)

theorem border_shift (z : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    border z H - r • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) =
      border (z-r) (H - r • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [border, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero _)]

def tilt (X : InputTuple n m) (b : Fin m → ℝ) (t : ℝ) : InputTuple n m :=
  fun i => X i - (t * b i) • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem tilt_symm {X : InputTuple n m} (b : Fin m → ℝ) (hX : ∀ i, (X i).IsHermitian)
    (t : ℝ) (i : Fin m) : (tilt X b t i).IsHermitian :=
  (hX i).sub (isHermitian_one.smul (star_trivial _))

variable {A : Matrix (Fin n) (Fin n) ℝ} {X : InputTuple n m}

theorem primal_block (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (X : InputTuple n m)
    (t : ℝ) (x : Fin m → ℝ) : base A false t + pencil (rows b X false t) x =
      border (-(x ⬝ᵥ b)) (pencil (tilt X b t) x) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [base, rows, border, pencil, dotProduct, Matrix.sum_apply, tilt]

theorem dual_block (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (X : InputTuple n m)
    (t : ℝ) (x : Fin m → ℝ) : base A true t + pencil (rows b X true t) x =
      border 0 (t • A + pencil X x) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [base, rows, border, pencil, Matrix.sum_apply]

theorem primal_lower [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ)
    (hX : ∀ i, (X i).IsHermitian) (t : ℝ) (x : Fin m → ℝ) (r : ℝ) :
    (base A false t + pencil (rows b X false t) x -
      r • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)).PosSemidef ↔
      r ≤ primalObj (tilt_symm b hX t) b x := by
  rw [primal_block, border_shift, border_psd, sub_nonneg, shift_iff (pencil_symm
    (tilt_symm b hX t) x), primalObj, le_min_iff, and_comm]

theorem dual_nonneg (hA : A.IsHermitian) (b : Fin m → ℝ) (hX : ∀ i, (X i).IsHermitian)
    (t : ℝ) : 0 ≤ val A b X true t ↔
      ∃ x : Fin m → ℝ, ‖x‖ ≤ 1 ∧ (t • A + pencil X x).PosSemidef := by
  have hm := boxVal_max (base_symm hA true t) (rows_symm b hX true t)
  constructor
  · intro ht
    obtain ⟨x, hx, h⟩ := hm.1
    have hp := h.add (PosSemidef.one.smul ht)
    unfold val at hp
    rw [sub_add_cancel, dual_block, border_psd] at hp
    exact ⟨x,hx,hp.2⟩
  · rintro ⟨x, hx, h⟩
    apply hm.2
    refine ⟨x,hx,?_⟩
    rw [zero_smul, sub_zero, dual_block, border_psd]
    exact ⟨le_rfl,h⟩

end SmoothedSDP.Exact
