import SmoothedSDP.XFresh
import SmoothedSDP.PivotTransfer

/-!
# Reverse vector tests on a fixed basis

A left inverse of B turns the contact equations into one scalar test for
each row of the second draw. After the first draw is fixed the only random
term in this row is the trace against the corresponding random matrix.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Finset Contact Sign Scales

variable {n m N ℓ s e u i r : ℕ} {W ξ : ℝ}
variable {V : Fin m → Matrix (Fin n) (Fin n) ℝ}
variable {Y Y' : Matrix (Fin n) (Fin n) ℝ}

/-- The second draw enters each row test through its own trace.
No symmetry hypotheses on the approximate matrix are necessary. -/
theorem xRow_identity {B : Matrix (Fin m) (Fin r) ℝ}
    {δ : Matrix (Fin r) (Fin m) ℝ} (hδ : δ * B = 1)
    (V : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (P : Fin r → Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (l : Fin r) :
    xRow V b (δ l) Y t (P l) = (δ *ᵥ (constraints (Grid.shiftRows V B P) Y - t • b)) l := by
  have hsplit : constraints (Grid.shiftRows V B P) Y =
      B *ᵥ constraints P Y + constraints V Y := by
    funext j
    simp only [constraints, Grid.shiftRows, Matrix.add_mul, Matrix.sum_mul,
      Matrix.smul_mul, trace_add, trace_sum, trace_smul, smul_eq_mul, Pi.add_apply,
      mulVec,dotProduct]
    rw [add_comm]
  rw [hsplit, add_sub_assoc, mulVec_add, mulVec_mulVec, hδ, one_mulVec]
  rfl

private theorem xRow_trace_le {M : Matrix (Fin n) (Fin n) ℝ} {C a : ℝ}
    (hn : (n : ℝ) ≤ C) (ha : 0 ≤ a)
    (hM : ∀ i j, |M i j| ≤ C) (he : ∀ i j, |Y' i j - Y i j| ≤ a) :
    |(M * Y').trace - (M * Y).trace| ≤ C ^ 3 * a := by
  have hc := (Nat.cast_nonneg n).trans hn
  have hd : ∀ i j, |(Y' - Y) i j| ≤ a := he
  rw [← Matrix.trace_sub, ← Matrix.mul_sub, Matrix.trace]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, C * (C * a) :=
      sum_le_sum fun j _ => mul_entry_le hn hc ha hM hd j j
    _ = (n : ℝ) * (C * (C * a)) := by simp
    _ ≤ C * (C * (C * a)) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by ring

private theorem xRow_sum_le {δ z : Fin m → ℝ} {C a : ℝ}
    (hm : (m : ℝ) ≤ C) (ha : 0 ≤ a)
    (hd : ∀ j, |δ j| ≤ 1) (hz : ∀ j, |z j| ≤ a) :
    |∑ j, δ j * z j| ≤ C * a := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin m, a := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hd j)).trans (hz j)
    _ = (m : ℝ) * a := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hm ha

theorem xRow_error {δ : Fin m → ℝ} {P : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (hnN : n ≤ N) (hmN : m ≤ N) (ha : 0 ≤ a)
    (hV : ∀ j i k, |V j i k| ≤ inputBudget N) (hP : ∀ i k, |P i k| ≤ inputBudget N)
    (hd : ∀ j, |δ j| ≤ 1) (he : ∀ i j, |Y' i j - Y i j| ≤ a)
    (b : Fin m → ℝ) (t : ℝ) :
    |xRow V b δ Y' t P - xRow V b δ Y t P| ≤ precisionBase N * a := by
  let C := contactScale N
  have hc : 2 ≤ C := xScale_ge N
  have hc₀ := zero_le_two.trans hc
  have h₁ := xRow_trace_le (xDim_le hnN) ha
    (fun i k => (hP i k).trans (xInput_le N)) he
  have h₂ j := xRow_trace_le (xDim_le hnN) ha
    (fun i k => (hV j i k).trans (xInput_le N)) he
  have hz := xRow_sum_le (xDim_le hmN) (mul_nonneg (pow_nonneg hc₀ 3) ha) hd
    (z := fun j => (V j * Y').trace - (V j * Y).trace) h₂
  unfold xRow
  rw [add_sub_add_comm, ← sum_sub_distrib]
  simp only [← mul_sub, sub_sub_sub_cancel_right]
  refine ((abs_add_le _ _).trans (add_le_add h₁ hz)).trans ?_
  calc
    _ = (C ^ 3 + C ^ 4) * a := by ring
    _ ≤ 16 * C ^ 4 * a := by
      apply mul_le_mul_of_nonneg_right _ ha
      linarith only [pow_le_pow_right₀ (one_le_two.trans hc) (show 3 ≤ 4 by decide),
        pow_nonneg hc₀ 3]
    _ ≤ _ := mul_le_mul_of_nonneg_right (xRoom N (by decide)) ha

/-- Uniform transfer estimate under entrywise approximation, valid for
any two arguments with the same scalar t. -/
theorem xRow_transfer {δ : Fin m → ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hnN : n ≤ N) (hmN : m ≤ N) (hw : 1 ≤ W) (hwN : W ≤ (2 : ℝ) ^ N)
    (hs : 100 ≤ s - stageNat s (depth m) i)
    (hV : ∀ j i k, |V j i k| ≤ inputBudget N) (hP : ∀ i k, |P i k| ≤ inputBudget N)
    (hd : ∀ j, |δ j| ≤ 1)
    (he : ∀ a b, |Y' a b - Y a b| ≤ (precisionBase N ^ (s - stageNat s (depth m) i - 10))⁻¹)
    (b : Fin m → ℝ) (t : ℝ) :
    |xRow V b δ Y' t P - xRow V b δ Y t P| ≤
      (W ^ (100 * n ^ 4))⁻¹ * xSecondRadius N s m i := by
  have hR := zero_lt_one.trans (precisionBase_gt_one N)
  have hr := inv_nonneg.mpr (pow_nonneg hR.le (s - stageNat s (depth m) i - 10))
  refine (xRow_error hnN hmN hr hV hP hd he b t).trans ?_
  rw [← div_eq_inv_mul, le_div_iff₀ (pow_pos (zero_lt_one.trans_le hw) _), mul_comm]
  refine (mul_le_mul_of_nonneg_right (transfer_factor hnN hw hwN)
    (mul_nonneg hR.le hr)).trans ?_
  rw [← mul_assoc, ← sq, xPow_shift N (by omega)]
  exact xRadius_mono N (by omega)


variable [NeZero n]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ j, (A j).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {w : Contacts hA h₀ b dual N ℓ}
variable {U : ↥(badGrid hA h₀ b dual N ℓ)} {Q : Matrix (Fin e) (Fin m) ℤ}
variable {B : Matrix (Fin m) (Fin (m - e)) ℤ} {P : Fin (m - e) → Matrix (Fin n) (Fin n) ℝ}
variable {δ : Matrix (Fin (m - e)) (Fin m) ℝ}

/-- Exact contact estimate for a realization of the two draws. -/
theorem xContact.actual_row (h : xContact w Q ξ s u U)
    (heq : perturbed A U.val = Grid.shiftRows V (toReal B) P) (hmN : m ≤ N)
    (hδ : δ * toReal B = 1) (hd : ∀ l j, |δ l j| ≤ 1) (l : Fin (m - e)) :
    |xRow V b (δ l) (w U).Y (w U).u (P l)| ≤ contactScale N * (precisionBase N ^ s)⁻¹ := by
  rw [xRow_identity hδ, ← heq]
  exact xRow_sum_le (xDim_le hmN)
    (inv_nonneg.mpr (pow_nonneg (zero_lt_one.trans (precisionBase_gt_one N)).le _))
    (hd l) (z := constraints (perturbed A U.val) (w U).Y - (w U).u • b)
    (fun j => ((w U).constraint_residual j).trans (xContact_error N h.1.2.2.1))

/-- Actual contacts still pass the reverse tests after the larger
entrywise approximation error of the fine stage. -/
theorem xContact.fine_row (h : xContact w Q ξ s u U)
    (heq : perturbed A U.val = Grid.shiftRows V (toReal B) P)
    (hnN : n ≤ N) (hmN : m ≤ N) (hs : 100 ≤ s - stageNat s (depth m) i)
    (hV : ∀ j i k, |V j i k| ≤ inputBudget N) (hP : ∀ l i k, |P l i k| ≤ inputBudget N)
    (hδ : δ * toReal B = 1) (hd : ∀ l j, |δ l j| ≤ 1)
    (he : ∀ a b, |Y' a b - (w U).Y a b| ≤
      (precisionBase N ^ (s - stageNat s (depth m) i - 12))⁻¹) (l : Fin (m - e)) :
    |xRow V b (δ l) Y' (w U).u (P l)| ≤ xSecondRadius N s m i := by
  have hR := zero_lt_one.trans (precisionBase_gt_one N)
  have hr := inv_nonneg.mpr (pow_nonneg hR.le (s - stageNat s (depth m) i - 12))
  have h₁ := xRow_error hnN hmN hr hV (hP l) (hd l) he b (w U).u
  have h₂ := h.actual_row heq hmN hδ hd l
  have hc : contactScale N ≤ precisionBase N := by
    have hb := xRoom N (show 1 ≤ 8 by decide)
    rw [pow_one] at hb
    linarith only [hb, xScale_ge N]
  replace h₂ := h₂.trans (mul_le_mul hc (xRadius_mono N
    (show s - stageNat s (depth m) i - 12 ≤ s by omega))
    (inv_nonneg.mpr (pow_nonneg hR.le _)) hR.le)
  refine le_trans (le_of_eq (congrArg abs (by ring : _ = _)))
    (((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans ?_)
  rw [← two_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (show 2 * precisionBase N ≤ precisionBase N ^ 2 by
    nlinarith only [xBase_ge N]) hr).trans ?_
  rw [xPow_shift N (by omega)]
  exact xRadius_mono N (by omega)

/-- After fixing the first draw, the offset in the row score is
deterministic and hence covered by the uniform fresh estimate. -/
theorem xContact.fresh_row (h : xContact w Q ξ s u U)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2)
    (hnN : n ≤ N) (hℓ : ℓ ≤ N) (hW : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ)
    (hi : 1 ≤ i) (hiL : i ≤ levels m)
    (he : ∀ a b, |Y' a b - (w U).Y a b| ≤
      (precisionBase N ^ (s - stageNat s (depth m) i - 12))⁻¹)
    (V : Fin m → Matrix (Fin n) (Fin n) ℝ) (δ : Fin m → ℝ) (t : ℝ) :
    Grid.prob (fun y : Fin (triangleDim n) → Fin (secondWidth (2 ^ ℓ)) =>
      |xRow V b δ Y' t (ordinary (fun j => ((y j).val : ℝ)))| ≤ 4 * xSecondRadius N s m i) ≤
      ((2 : ℝ) ^ ℓ) ^ (-psi (beta ((2 : ℝ) ^ ℓ) (false, s, e, u)) (depth m) i) := by
  have hf := h.fresh_second hn hm hmn hnN hℓ hW hi hiL he
    (-(∑ j, δ j * ((V j * Y').trace - t * b j)))
  simpa only [xRow, xOrdinary_trace, sub_neg_eq_add] using hf

end SmoothedSDP.Lattice
