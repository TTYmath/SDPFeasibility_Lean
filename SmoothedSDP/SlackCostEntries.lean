import SmoothedSDP.SlackCostBase

/-! Binary magnitude bounds for evaluations of the rational slack maps. -/

namespace SmoothedSDP.Weak
open Matrix Finset

variable {n m M : ℕ} {ι : Type}

def coord (M : ℕ) := 3 * M + 5
def lin (M : ℕ) := (coord M + M + 1) * M
def entry (M : ℕ) := lin M + 3 * coord M + 5

theorem dense_bounds (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
    (X : Fin m → Matrix (Fin n) (Fin n) ℚ)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hs : denseSize A₀ b X ≤ M) :
    2 ≤ M ∧ n ≤ M ∧ m ≤ M ∧
      (∀ i j, BoundedRational M (A₀ i j : ℝ)) ∧
      (∀ i j k, BoundedRational M (X i j k : ℝ)) ∧
      (∀ i, BoundedRational M (b i : ℝ)) := by
  obtain ⟨hn',hm',_,h⟩ := gridSize_bounds A₀ b X (ℓ := 0) hn hm
    (by simpa [gridSize] using hs : gridSize A₀ b X 0 ≤ M)
  exact ⟨by unfold denseSize at hs; omega, hn', hm', h⟩

private theorem bounded_lin (hm : m ≤ M) (u v : Fin m → ℚ)
    (hu : ∀ i, BoundedRational (coord M) (u i : ℝ)) (hv : ∀ i, BoundedRational M (v i : ℝ)) :
    BoundedRational (lin M) ((∑ i, u i * v i : ℚ) : ℝ) := by
  simp only [Rat.cast_sum, Rat.cast_mul]
  apply (BoundedRational.sum fun i => (hu i).mul (hv i)).mono
  rw [Fintype.card_fin]
  exact Nat.mul_le_mul_left _ hm

private theorem bounded_block [DecidableEq ι] {T : Matrix (Fin n) (Fin n) ℚ} {s : ι → ℚ}
    (hT : ∀ i j, BoundedRational M (T i j : ℝ)) (hs : ∀ i, BoundedRational M (s i : ℝ)) :
    ∀ i j, BoundedRational M ((fromBlocks T 0 0 (diagonal s) i j : ℚ) : ℝ) := by
  rintro (i|i) (j|j)
  · exact hT i j
  · simp only [fromBlocks_apply₁₂, Matrix.zero_apply, Rat.cast_zero]; exact .zero _
  · simp only [fromBlocks_apply₂₁, Matrix.zero_apply, Rat.cast_zero]; exact .zero _
  · rw [fromBlocks_apply₂₂, diagonal_apply]
    split
    · exact hs i
    · rw [Rat.cast_zero]; exact .zero _

private theorem bounded_eye (u : ℚ) (hu : BoundedRational M (u : ℝ)) (i j : Fin n) :
    BoundedRational M (((u • (1 : Matrix (Fin n) (Fin n) ℚ)) i j : ℚ) : ℝ) := by
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split
  · rw [mul_one]; exact hu
  · rw [mul_zero, Rat.cast_zero]; exact .zero _

private theorem bounded_sign (M : ℕ) (b : Bool) :
    BoundedRational M (((if b then 1 else -1 : ℚ)) : ℝ) := by
  cases b
  · simp only [Bool.false_eq_true, if_false, Rat.cast_neg, Rat.cast_one]
    exact (BoundedRational.one M).neg
  · simp only [if_true, Rat.cast_one]; exact .one M

variable (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ)
  (X : Fin m → Matrix (Fin n) (Fin n) ℚ)
  (hn : 1 ≤ n) (hm : 1 ≤ m) (hs : denseSize A₀ b X ≤ M)
include hn hm hs

theorem primal_center (f : PrimalFace m) (i : Fin m) :
    BoundedRational (coord M) (primalCenterRat A₀ b X f i : ℝ) := by
  unfold primalCenterRat
  split
  · push_cast
    rw [div_eq_mul_one_div]
    exact ((BoundedRational.three.neg.mul
      (faceD_bounded A₀ b X hn hm hs)).mul .half).mono (by unfold coord; omega)
  · rw [Rat.cast_zero]; exact .zero _

theorem dual_center (f : DualFace m) (i : Option (Fin m)) :
    BoundedRational (coord M) (dualCenterRat A₀ b X f i : ℝ) := by
  unfold dualCenterRat
  split
  · push_cast
    rw [div_eq_mul_one_div]
    exact ((BoundedRational.three.neg.mul
      (faceD_bounded A₀ b X hn hm hs)).mul .half).mono (by unfold coord; omega)
  · cases i
    · simp only [Option.elim, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      exact BoundedRational.half.mono (by unfold coord; omega)
    · simp only [Option.elim, Rat.cast_zero]; exact .zero _

theorem primal_entries (f : PrimalFace m) (u : Fin m → ℚ)
    (hu : ∀ i, BoundedRational (coord M) (u i : ℝ)) :
    ∀ i j, BoundedRational (entry M) (primalSlackRat A₀ b X f u i j : ℝ) := by
  obtain ⟨_, _, hm', _, hX, hb⟩ := dense_bounds A₀ b X hn hm hs
  let x (i : Fin m) : ℚ := if i = f.1 then (if f.2 then 1 else -1) else u i
  have hx (i : Fin m) : BoundedRational (coord M) (x i : ℝ) := by
    unfold x
    split
    · exact bounded_sign _ _
    · exact hu i
  let R (i : Fin m) : ℚ := if i = f.1 then 2 * faceD A₀ b X else 1
  have hR (i : Fin m) : BoundedRational (coord M) (R i : ℝ) := by
    unfold R
    split
    · push_cast
      exact (BoundedRational.two.mul (faceD_bounded A₀ b X hn hm hs)).mono (by unfold coord; omega)
    · rw [Rat.cast_one]; exact .one _
  apply bounded_block
  · intro i j
    rw [Matrix.sub_apply, Rat.cast_sub, Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact ((bounded_lin hm' x (fun k => X k i j) hx (fun k => hX k i j)).sub
      (bounded_eye _ (hu f.1) i j)).mono (by unfold entry; omega)
  · rintro (_|⟨i,t⟩)
    · change BoundedRational _ ((-(x ⬝ᵥ b) - u f.1 : ℚ) : ℝ)
      rw [Rat.cast_sub, Rat.cast_neg]
      exact ((bounded_lin hm' x b hx hb).neg.sub (hu _)).mono (by unfold entry; omega)
    · change BoundedRational _ ((if t then R i - u i else u i - -R i : ℚ) : ℝ)
      split
      · rw [Rat.cast_sub]
        exact ((hR i).sub (hu i)).mono (by unfold entry; omega)
      · rw [Rat.cast_sub, Rat.cast_neg]
        exact ((hu i).sub (hR i).neg).mono (by unfold entry; omega)


theorem dual_entries (f : DualFace m) (u : Option (Fin m) → ℚ)
    (hu : ∀ i, BoundedRational (coord M) (u i : ℝ)) :
    ∀ i j, BoundedRational (entry M) (dualSlackRat A₀ b X f u i j : ℝ) := by
  obtain ⟨_, _, hm', h₀, hX, _⟩ := dense_bounds A₀ b X hn hm hs
  let z : ℚ × (Fin m → ℚ) := match f with
    | none => (1, fun i => u (some i))
    | some a => (u none, fun i => if i = a.1 then (if a.2 then 1 else -1) else u (some i))
  have ht : BoundedRational (coord M) (z.1 : ℝ) := by
    cases f
    · simp only [z, Rat.cast_one]; exact .one _
    · exact hu none
  have hx (i : Fin m) : BoundedRational (coord M) (z.2 i : ℝ) := by
    cases f with
    | none => exact hu _
    | some a =>
      simp only [z]
      split
      · exact bounded_sign _ _
      · exact hu _
  let I (i : Option (Fin m)) : ℚ × ℚ :=
    if i = dualSlot f then (-(2 * faceD A₀ b X), 2 * faceD A₀ b X)
    else i.elim (0, 1) (fun _ => (-1, 1))
  have hI (i : Option (Fin m)) :
      BoundedRational (coord M) ((I i).1 : ℝ) ∧ BoundedRational (coord M) ((I i).2 : ℝ) := by
    unfold I
    split
    · push_cast
      have h : BoundedRational (coord M) (2 * (faceD A₀ b X : ℝ)) :=
        (BoundedRational.two.mul (faceD_bounded A₀ b X hn hm hs)).mono (by unfold coord; omega)
      exact ⟨h.neg, h⟩
    · cases i <;> simp only [Option.elim, Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
      · exact ⟨.zero _, .one _⟩
      · exact ⟨(BoundedRational.one _).neg, .one _⟩
  apply bounded_block
  · intro i j
    rw [Matrix.sub_apply, Rat.cast_sub, Matrix.add_apply, Rat.cast_add, Matrix.sum_apply]
    rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul]
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact (((ht.mul (h₀ i j)).add
      (bounded_lin hm' z.2 (fun k => X k i j) hx (fun k => hX k i j))).sub
      (bounded_eye _ (hu (dualSlot f)) i j)).mono (by unfold entry coord; omega)
  · rintro ⟨i,t⟩
    change BoundedRational _ ((if t then (I i).2 - u i else u i - (I i).1 : ℚ) : ℝ)
    split <;> rw [Rat.cast_sub]
    · exact ((hI i).2.sub (hu i)).mono (by unfold entry; omega)
    · exact ((hu i).sub (hI i).1).mono (by unfold entry; omega)

end SmoothedSDP.Weak
