import SmoothedSDP.FaceSlack

/-!
# A polynomial upper Lipschitz constant for the two face embeddings

Every entry of the block diagonal slack is an affine expression with
at most m + 2 bounded coefficients. Counting the matrix entries converts
this estimate into a common Frobenius bound.
-/

noncomputable section
namespace SmoothedSDP
open Matrix Sign Finset

variable {ι : Type} {n m : ℕ} {C R : ℝ}
  {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
  {b : Fin m → ℝ}

def faceUpper (n m : ℕ) (C : ℝ) := ((n : ℝ) + 2 * m + 2) * (m + 2 : ℝ) * C

private theorem face_coord [Fintype ι] (u v : EuclideanSpace ℝ ι) (i : ι) :
    |u i - v i| ≤ ‖u - v‖ := by
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) i

private theorem box_diff [Fintype ι] (I : ι → ℝ × ℝ) (u v : EuclideanSpace ℝ ι)
    (r : ι × Bool) : |faceBoxSlack I u r - faceBoxSlack I v r| ≤ ‖u - v‖ := by
  unfold faceBoxSlack
  split
  · rw [sub_sub_sub_cancel_left]
    exact face_coord v u r.1 |>.trans_eq (norm_sub_rev _ _)
  · rw [sub_sub_sub_cancel_right]
    exact face_coord u v r.1

private theorem dot_diff {x y : Fin m → ℝ} (hc : 0 ≤ C)
    (h : ∀ i, |b i| ≤ C) (hx : ∀ i, |x i - y i| ≤ R) :
    |x ⬝ᵥ b - y ⬝ᵥ b| ≤ m * C * R := by
  rw [← sub_dotProduct, dotProduct]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin m, C * R := by
      refine sum_le_sum fun i _ => ?_
      rw [Pi.sub_apply, abs_mul, mul_comm]
      exact mul_le_mul (h i) (hx i) (abs_nonneg _) hc
    _ = _ := by simp [mul_assoc]

private theorem pencil_diff {x y : Fin m → ℝ} (hc : 0 ≤ C)
    (h : ∀ l i j, |A l i j| ≤ C) (hx : ∀ i, |x i - y i| ≤ R) (i j : Fin n) :
    |pencil A x i j - pencil A y i j| ≤ m * C * R := by
  simp only [pencil, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact dot_diff (b := fun l => A l i j) hc (fun l => h l i j) hx

private theorem eye_diff {x y : ℝ} (hx : |x - y| ≤ R) (i j : Fin n) :
    |(x • (1 : Matrix (Fin n) (Fin n) ℝ)) i j - (y • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ R := by
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← sub_mul,
    Matrix.one_apply]
  split
  · rwa [mul_one]
  · rw [mul_zero, abs_zero]
    exact (abs_nonneg _).trans hx

private theorem block_upper [Fintype ι] [DecidableEq ι]
    (hsize : (Fintype.card ι : ℝ) ≤ 2 * m + 2)
    (hC : 1 ≤ C) (hr : 0 ≤ R) (P Q : Matrix (Fin n) (Fin n) ℝ) (s t : ι → ℝ)
    (hp : ∀ i j, |P i j - Q i j| ≤ (m + 2 : ℝ) * C * R)
    (hs : ∀ i, |s i - t i| ≤ (m + 2 : ℝ) * C * R) :
    (∑ i, ∑ j, (fromBlocks P 0 0 (diagonal s) i j -
      fromBlocks Q 0 0 (diagonal t) i j) ^ 2) ≤ (faceUpper n m C * R) ^ 2 := by
  let M := (m + 2 : ℝ) * C * R
  have hm : 0 ≤ M := by unfold M; positivity
  have he (i j : Fin n ⊕ ι) :
      |fromBlocks P 0 0 (diagonal s) i j - fromBlocks Q 0 0 (diagonal t) i j| ≤ M := by
    rcases i with i|i <;> rcases j with j|j
    · exact hp i j
    · simpa using hm
    · simpa using hm
    · simp only [fromBlocks_apply₂₂, diagonal_apply]
      split
      · exact hs i
      · rwa [sub_self, abs_zero]
  calc
    _ ≤ ∑ _ : Fin n ⊕ ι, ∑ _ : Fin n ⊕ ι, M ^ 2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (he i j) 2)
    _ = (((n : ℝ) + Fintype.card ι) * M) ^ 2 := by
      rw [sum_const, sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul,
        nsmul_eq_mul, Nat.cast_add]
      ring
    _ ≤ _ := by
      have h : (n : ℝ) + Fintype.card ι ≤ (n : ℝ) + 2 * m + 2 := by linarith
      refine pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right h hm).trans_eq ?_) 2
      unfold faceUpper M
      ring

theorem primal_slack_upper (hC : 1 ≤ C) (hA : ∀ l i j, |A l i j| ≤ C)
    (hb : ∀ l, |b l| ≤ C) (D : ℝ) (f : PrimalFace m) (u v : EuclideanSpace ℝ (Fin m)) :
    (∑ i, ∑ j, (primalSlack A b D f u i j - primalSlack A b D f v i j) ^ 2) ≤
      (faceUpper n m C * ‖u - v‖) ^ 2 := by
  have hx (i) : |primalFacePoint f u i - primalFacePoint f v i| ≤ ‖u - v‖ := by
    unfold primalFacePoint
    split
    · rw [sub_self, abs_zero]; exact norm_nonneg _
    · exact face_coord u v i
  have hc := zero_le_one.trans hC
  have hr := norm_nonneg (u - v)
  have hcr := le_mul_of_one_le_left hr hC
  have h₁ : (m : ℝ) * C * ‖u - v‖ + ‖u - v‖ ≤ (m + 2 : ℝ) * C * ‖u - v‖ := by
    linarith only [hcr, hr]
  apply block_upper _ hC hr
  · intro i j
    rw [Matrix.sub_apply, Matrix.sub_apply, sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add (pencil_diff hc hA hx i j)
      (eye_diff (face_coord u v f.1) i j)).trans h₁)
  · rintro (_ | r)
    · simp only [primalScalars, Option.elim, sub_sub_sub_comm, neg_sub_neg]
      refine (abs_sub _ _).trans ((add_le_add ?_ (face_coord u v f.1)).trans h₁)
      rw [abs_sub_comm]
      exact dot_diff hc hb hx
    · exact (box_diff _ u v r).trans ((le_add_of_nonneg_left (by positivity)).trans h₁)
  · simp; linarith

theorem dual_slack_upper (hC : 1 ≤ C) (hA : ∀ l i j, |A l i j| ≤ C)
    (hB : ∀ i j, |B i j| ≤ C) (D : ℝ) (f : DualFace m)
    (u v : EuclideanSpace ℝ (Option (Fin m))) :
    (∑ i, ∑ j, (dualSlack A B D f u i j - dualSlack A B D f v i j) ^ 2) ≤
      (faceUpper n m C * ‖u - v‖) ^ 2 := by
  have ht : |(dualFacePoint f u).1 - (dualFacePoint f v).1| ≤ ‖u - v‖ := by
    cases f
    · simp [dualFacePoint]
    · exact face_coord u v none
  have hx (i) : |(dualFacePoint f u).2 i - (dualFacePoint f v).2 i| ≤ ‖u - v‖ := by
    cases f
    · exact face_coord u v (some i)
    · simp only [dualFacePoint]
      split
      · rw [sub_self, abs_zero]; exact norm_nonneg _
      · exact face_coord u v (some i)
  have hc := zero_le_one.trans hC
  have hr := norm_nonneg (u - v)
  have hcr := le_mul_of_one_le_left hr hC
  apply block_upper _ hC hr
  · intro i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [sub_sub_sub_comm, add_sub_add_comm, ← sub_mul]
    have h : |((dualFacePoint f u).1 - (dualFacePoint f v).1) * B i j| ≤ C * ‖u - v‖ := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul (hB i j) ht (abs_nonneg _) hc
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add h (pencil_diff hc hA hx i j)))
      (eye_diff (face_coord u v (dualSlot f)) i j)).trans ?_)
    linarith only [hcr]
  · intro r
    exact (box_diff _ u v r).trans (by
      linarith only [hr,hcr,show 0 ≤ (m : ℝ) * C * ‖u - v‖ by positivity])
  · simp; linarith

end SmoothedSDP
