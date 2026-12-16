import SmoothedSDP.XRecord
import SmoothedSDP.XPivotSchur
import SmoothedSDP.BoxDescription
import SmoothedSDP.PivotTransfer

/-!
# The retained triangular factor in the first vector test

At level i only the columns r through a(i-1)-1 are retained. Every
coordinate carries the bounds at all applicable pivot thresholds,
so deleting the last band works for every point of the parameter box.
-/

noncomputable section
namespace SmoothedSDP.Lattice.VTest
open Finset Matrix Real Scales

variable {n m N s i : ℕ} {k : XShape n m}

abbrev Kept (k : XShape n m) (i : ℕ) :=
  {p : Trail n k.r // ¬ k.a (i - 1) ≤ p.val.1.val}

theorem kept_card (k : XShape n m) (e i : ℕ) :
    e + 1 + Fintype.card (Kept k i) = k.dV e i := by
  let E : {p : Trail n k.r // k.a (i - 1) ≤ p.val.1.val} ≃ Trail n (k.a (i - 1)) :=
    { toFun := fun p => ⟨p.val.val, p.property, p.val.property.2⟩
      invFun := fun p => ⟨⟨p.val, (k.lo _).trans p.property.1, p.property.2⟩, p.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold Kept XShape.dV XShape.H XShape.h
  rw [Fintype.card_subtype_compl, Fintype.card_congr E]
  omega

def slot (k : XShape n m) (i : ℕ) (row l : Fin n) : Option (Kept k i) :=
  if h : k.r ≤ l.val ∧ l ≤ row ∧ ¬ k.a (i - 1) ≤ l.val then
    some ⟨⟨(l, row), h.1, h.2.1⟩, h.2.2⟩
  else none

def factor (y : Kept k i → ℝ) (row l : Fin n) := boxEntry y (slot k i row l)

def gram (y : Kept k i → ℝ) (a b : Fin n) := ∑ l, factor y a l * factor y b l

private def limits (k : XShape n m) (N s : ℕ) (p : Trail n k.r) :=
  insert (precisionBase N)
    (((range (levels m)).filter fun j => k.a j ≤ p.val.1.val).image
      (fun j => sqrt (stageRadius N s m (j + 1))))

def bound (k : XShape n m) (N s i : ℕ) (p : Kept k i) :=
  (limits k N s p.val).inf' (insert_nonempty _ _) id

theorem bound_iff {x : ℝ} {p : Kept k i} :
    |x| ≤ bound k N s i p ↔ |x| ≤ precisionBase N ∧
      ∀ j < levels m, k.a j ≤ p.val.val.1.val → |x| ≤ sqrt (stageRadius N s m (j + 1)) := by
  simp only [bound, limits, id_eq, le_inf'_iff, mem_insert, mem_image, mem_filter, mem_range,
    forall_eq_or_imp, forall_exists_index, and_imp, and_congr_right_iff]
  exact fun _ => ⟨fun h j hj hl => h _ j hj hl rfl,
    fun h _ j hj hl he => he ▸ h j hj hl⟩

theorem actual_bound {H : Matrix (Fin n) (Fin n) ℝ} {τ : Equiv.Perm (Fin n)} (P : XPivot H τ)
    (hf : k.Fits N s H τ) (hb : ∀ a b, |H a b| ≤ precisionBase N) (p : Kept k i) :
    |P.C (k.σ p.val.val.2) p.val.val.1| ≤ bound k N s i p := by
  refine bound_iff.mpr ⟨P.C_size (precisionBase_gt_one N).le hb _ _, fun j hj hp => ?_⟩
  exact (P.C_bound _ _).trans (sqrt_le_sqrt (hf.2.1 j hj _ hp))

private theorem actual_factor {H : Matrix (Fin n) (Fin n) ℝ} {τ : Equiv.Perm (Fin n)}
    (P : XPivot H τ) (hf : k.Fits N s H τ) (i : ℕ) (row l : Fin n) (hr : k.r ≤ row.val) :
    factor (fun p : Kept k i => P.C (k.σ p.val.val.2) p.val.val.1) row l =
      if k.r ≤ l.val ∧ l.val < k.a (i - 1) then P.C (k.σ row) l else 0 := by
  unfold factor slot
  split
  next h => rw [if_pos ⟨h.1, Nat.lt_of_not_ge h.2.2⟩]; rfl
  next h =>
    split
    next h' =>
      have hlt : row < l :=
        lt_of_not_ge fun hle => h ⟨h'.1, hle, Nat.not_le.mpr h'.2⟩
      rw [hf.1 row hr, P.C_upper row l hlt]
      rfl
    next => rfl

def lead (k : XShape n m) : Fin k.r ↪ Fin n :=
  orderedPrefix k.σ k.r ((k.lo 0).trans (k.hi 0))

theorem actual_gram {H : Matrix (Fin n) (Fin n) ℝ} {τ : Equiv.Perm (Fin n)} (P : XPivot H τ)
    (hf : k.Fits N s H τ) (hi : 1 ≤ i) (hiL : i ≤ levels m) (p : Trail n k.r) :
    |pivotResidual H (lead k) (k.σ p.val.1) (k.σ p.val.2) -
      gram (fun t : Kept k i => P.C (k.σ t.val.val.2) t.val.val.1) p.val.1 p.val.2| ≤
      xFirstRadius N s m i := by
  have hR := precisionBase_gt_one N
  have hu : IsPivotPrefix τ (lead k) := isPivotPrefix_of_agree hf.1 le_rfl _
  have hp (l : Fin n) (hl : k.a (i - 1) ≤ l.val) : pivotValue H τ l ≤ stageRadius N s m i := by
    simpa only [Nat.sub_add_cancel hi, stageRadius] using hf.2.1 (i - 1) (by omega) l hl
  have hρ : 0 ≤ stageRadius N s m i :=
    (inv_pos.mpr (pow_pos (zero_lt_one.trans hR) _)).le
  have ht := P.schur_tail_approx hu (k.lo (i - 1)) hp hρ (k.σ p.val.1) (k.σ p.val.2)
  rw [sum_filter] at ht
  unfold gram
  have hl : k.r ≤ p.val.2.val := p.property.1.trans p.property.2
  have hid (p : Prop) [Decidable p] (x : ℝ) :
      (if p then if p then x else 0 else 0) = if p then x else 0 := by by_cases h : p <;> simp [h]
  simp only [actual_factor P hf i _ _ p.property.1, actual_factor P hf i _ _ hl, ite_mul,
    mul_ite, zero_mul, mul_zero, hid]
  refine ht.trans ?_
  exact inv_anti₀ (pow_pos (zero_lt_one.trans hR) _)
    (pow_le_pow_right₀ hR.le (Nat.sub_le _ _))

def truncate (y : Kept k (i + 1) → ℝ) (p : Kept k i) :=
  y ⟨p.val, fun h => p.property ((k.mono (by omega)).trans h)⟩

theorem truncate_bound {y : Kept k (i + 1) → ℝ}
    (hy : ∀ p, |y p| ≤ bound k N s (i + 1) p) (p : Kept k i) :
    |truncate y p| ≤ bound k N s i p := hy _

private theorem truncate_factor (y : Kept k (i + 1) → ℝ) (a l : Fin n) :
    factor (truncate y) a l = if l.val < k.a (i - 1) then factor y a l else 0 := by
  unfold factor slot
  have ha := k.mono (show i - 1 ≤ i + 1 - 1 by omega)
  split
  next h =>
    rw [if_pos (Nat.lt_of_not_ge h.2.2), dif_pos ⟨h.1,h.2.1, fun h' => h.2.2 (ha.trans h')⟩]
    rfl
  next h =>
    split
    next h' =>
      rw [dif_neg (fun h'' => h ⟨h''.1,h''.2.1,Nat.not_le.mpr h'⟩)]
      rfl
    next => rfl

private theorem discarded {y : Kept k (i + 1) → ℝ}
    (hy : ∀ p, |y p| ≤ bound k N s (i + 1) p) (hi : 1 ≤ i) (hiL : i ≤ levels m)
    (a l : Fin n) (hl : k.a (i - 1) ≤ l.val) :
    |factor y a l| ≤ sqrt (stageRadius N s m i) := by
  unfold factor slot
  split
  next h =>
    simpa only [Nat.sub_add_cancel hi, boxEntry] using
      (bound_iff.mp (hy ⟨⟨(l,a),h.1,h.2.1⟩,h.2.2⟩)).2 (i - 1) (by omega) hl
  next => exact (abs_zero.trans_le (sqrt_nonneg _))

theorem truncate_gram {y : Kept k (i + 1) → ℝ}
    (hy : ∀ p, |y p| ≤ bound k N s (i + 1) p) (hi : 1 ≤ i) (hiL : i ≤ levels m)
    (a b : Fin n) : |gram y a b - gram (truncate y) a b| ≤ n * stageRadius N s m i := by
  have hρ : 0 ≤ stageRadius N s m i :=
    (inv_pos.mpr (pow_pos (zero_lt_one.trans (precisionBase_gt_one N)) _)).le
  rw [gram, gram, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, stageRadius N s m i := by
      refine sum_le_sum fun l _ => ?_
      rw [truncate_factor, truncate_factor]
      split
      · rwa [sub_self, abs_zero]
      next h =>
        rw [zero_mul, sub_zero, abs_mul]
        exact (mul_le_mul (discarded hy hi hiL a l (not_lt.mp h))
          (discarded hy hi hiL b l (not_lt.mp h)) (abs_nonneg _) (sqrt_nonneg _)).trans_eq
            (mul_self_sqrt hρ)
    _ = _ := by simp

theorem transfer {W : ℝ} (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2)
    (hnN : n ≤ N) (hs : n ^ 100 ≤ s) (hw : 1 ≤ W) (hwN : W ≤ (2 : ℝ) ^ N)
    (hi : 1 ≤ i) (hiL : i ≤ levels m) :
    (n : ℝ) * stageRadius N s m i ≤ (W ^ (100 * n ^ 4))⁻¹ * xFirstRadius N s m i := by
  have hR := precisionBase_gt_one N
  have hr := zero_lt_one.trans hR
  have hl := stageNat_gap hn hm hmn hs (i := i - 1)
    (by unfold levels at hiL; omega)
  rw [Nat.sub_add_cancel hi] at hl
  have h₁ : 20 ≤ n ^ 10 := (by decide : 20 ≤ 3 ^ 10).trans (Nat.pow_le_pow_left hn 10)
  have h₂ : (n : ℝ) ≤ precisionBase N := by
    have h : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact (le_self_pow₀ h (by decide : 2 ≠ 0)).trans ((le_mul_of_one_le_right (sq_nonneg _)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans (pivot_factor_size hnN))
  rw [← div_eq_inv_mul, le_div_iff₀ (pow_pos (zero_lt_one.trans_le hw) _),
    mul_right_comm]
  calc
    _ ≤ precisionBase N ^ 2 * stageRadius N s m i :=
      mul_le_mul_of_nonneg_right ((mul_le_mul h₂ (transfer_factor hnN hw hwN)
        (pow_nonneg (zero_le_one.trans hw) _) hr.le).trans_eq (sq _).symm)
        (inv_nonneg.mpr (pow_nonneg hr.le _))
    _ ≤ precisionBase N ^ 20 * stageRadius N s m i :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR.le (by decide))
        (inv_nonneg.mpr (pow_nonneg hr.le _))
    _ = _ := by
      unfold stageRadius xFirstRadius
      conv => lhs; rhs; arg 1; rw [show stageNat s (depth m) i =
        stageNat s (depth m) i - 20 + 20 by omega, pow_add]
      rw [_root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 20 hr.ne'), one_mul]

end SmoothedSDP.Lattice.VTest
