import SmoothedSDP.InputBounds
import SmoothedSDP.PivotInput

/-!
# Complementarity after shifting the projected matrix

The contact controls both ZY and the difference between Z and the pencil S.
Use SH = ZY - (Z - S)Y + S(H - Y) to pass to the pivot input H.
-/

noncomputable section
namespace SmoothedSDP.Contact
open Matrix Finset Lattice Sign

variable {n m N e s : ℕ}

theorem entry_le_frobenius (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |X i j| ≤ Real.sqrt (∑ k, ∑ l, X k l ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((single_le_sum (fun l _ => sq_nonneg (X i l))
    (mem_univ j)).trans (single_le_sum
      (fun k _ => sum_nonneg (fun l _ => sq_nonneg (X k l))) (mem_univ i)))

private theorem frobenius_le_entries {X : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hx : ∀ i j, |X i j| ≤ a) :
    Real.sqrt (∑ i, ∑ j, X i j ^ 2) ≤ n * a := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, a ^ 2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx i j) 2
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem mul_entry_le {U V : Matrix (Fin n) (Fin n) ℝ} {a b C : ℝ}
    (hn : (n : ℝ) ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∀ i j, |U i j| ≤ a) (hv : ∀ i j, |V i j| ≤ b) (i j : Fin n) :
    |(U * V) i j| ≤ C * (a * b) := by
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, a * b := by
      refine sum_le_sum fun k _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hu i k) (hv k j) (abs_nonneg _) ha
    _ = (n : ℝ) * (a * b) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (mul_nonneg ha hb)

/-- The two contact errors and the projection error suffice for the
product bound. The estimate uses a common scale C for dimensions and data. -/
private theorem complement_estimate {S Z Y H : Matrix (Fin n) (Fin n) ℝ} {r C : ℝ}
    (hr : 0 ≤ r) (hC : 2 ≤ C) (hn : (n : ℝ) ≤ C)
    (hS : ∀ i j, |S i j| ≤ 2 * C ^ 2) (hY : ∀ i j, |Y i j| ≤ 1)
    (hZY : ∀ i j, |(Z * Y) i j| ≤ r) (hZS : ∀ i j, |(Z - S) i j| ≤ r)
    (hHY : ∀ i j, |(H - Y) i j| ≤ 3 * r) :
    Real.sqrt (∑ i, ∑ j, (S * H) i j ^ 2) ≤ C ^ 7 * r := by
  have hC₁ := one_le_two.trans hC
  have hC₃ : C ≤ C ^ 3 := le_self_pow₀ hC₁ (by decide)
  have hid : S * H = Z * Y - (Z - S) * Y + S * (H - Y) := by
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hentry (i j : Fin n) : |(S * H) i j| ≤ 8 * C ^ 3 * r := by
    rw [hid, Matrix.add_apply, Matrix.sub_apply]
    calc
      _ ≤ |(Z * Y) i j| + |((Z - S) * Y) i j| + |(S * (H - Y)) i j| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ r + C * (r * 1) + C * (2 * C ^ 2 * (3 * r)) :=
        add_le_add (add_le_add (hZY i j) (mul_entry_le hn hr zero_le_one hZS hY i j))
          (mul_entry_le hn (by positivity) (by positivity) hS hHY i j)
      _ ≤ _ := by
        rw [show r + C * (r * 1) + C * (2 * C ^ 2 * (3 * r)) =
          (1 + C + 6 * C ^ 3) * r by ring]
        exact mul_le_mul_of_nonneg_right (by linarith only [hC₁, hC₃]) hr
  refine (frobenius_le_entries (by positivity) hentry).trans ?_
  have h8 : 8 ≤ C ^ 3 := by
    exact (show (8 : ℝ) ≤ 2 ^ 3 by norm_num).trans (pow_le_pow_left₀ zero_le_two hC _)
  calc
    _ ≤ C * (C ^ 3 * C ^ 3 * r) := mul_le_mul hn
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 (by positivity)) hr)
      (by positivity) (zero_le_two.trans hC)
    _ = _ := by ring

private theorem scale_bound (N : ℕ) : inputBudget N ≤ contactScale N := by
  have h := inputBudget_ge N
  have hp : inputBudget N ≤ inputBudget N ^ 3 := le_self_pow₀ (one_le_two.trans h) (by decide)
  exact (hp.trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 4))).trans
    (inputBudget_scale N)

private theorem data_bound (N : ℕ) : (2 : ℝ) ^ (N + 1) ≤ contactScale N := by
  refine le_trans ?_ (scale_bound N)
  exact pow_le_pow_right₀ (by norm_num)
    ((show N + 1 ≤ N + 2 by omega).trans (Nat.le_self_pow (by decide) _))

variable [NeZero n] {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
  {A₀ : Matrix (Fin n) (Fin n) ℝ} {b : Fin m → ℝ}
  {Q : Matrix (Fin e) (Fin (triangleDim n)) ℤ} {v₀ : Fin (triangleDim n) → ℝ}

/-- An entry of the actual, unprojected pencil is bounded using only
the data and the contact normalization. -/
theorem Witness.pencil_entry (w : Witness A A₀ b (contactScale N) (contactRadius n N))
    (hm : m ≤ N) (h₀ : ∀ i j, |A₀ i j| ≤ (2 : ℝ) ^ N)
    (hA : ∀ l i j, |A l i j| ≤ (2 : ℝ) ^ (N + 1)) (i j : Fin n) :
    |(w.t • A₀ + pencil A w.x) i j| ≤ 2 * contactScale N ^ 2 := by
  have hC := (zero_le_two.trans (inputBudget_ge N)).trans (scale_bound N)
  have hmt := (inputBudget_dim hm).trans (scale_bound N)
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, two_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg w.t_range.1, sq]
    exact mul_le_mul w.t_range.2 ((h₀ i j).trans
      ((pow_le_pow_right₀ one_le_two (Nat.le_succ _)).trans (data_bound N))) (abs_nonneg _) hC
  · rw [pencil, Matrix.sum_apply]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin m, contactScale N := by
        refine sum_le_sum fun l _ => ?_
        rw [Matrix.smul_apply, smul_eq_mul, abs_mul, ← Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (abs_nonneg _) ((norm_le_pi_norm w.x l).trans_eq
          w.norm_x)).trans ((hA l i j).trans (data_bound N))
      _ = (m : ℝ) * contactScale N := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hmt hC

omit [NeZero n] in
/-- The shift costs at most two more radii in each matrix entry. -/
private theorem projection_entry {Y : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    (hY : Y.PosSemidef) (hr : 0 ≤ r)
    (hproj : CoefficientProjection Q (matrixCoords Y) v₀ r) (i j : Fin n) :
    |(fromCoords v₀ + (2 * r) • (1 : Matrix (Fin n) (Fin n) ℝ) - Y) i j| ≤ 3 * r := by
  have he := matrixCoords_error (isHermitian_iff_isSymm.mp hY.isHermitian) (fromCoords_symm v₀)
  rw [matrixCoords_fromCoords] at he
  have h : |Y i j - fromCoords v₀ i j| ≤ r :=
    (entry_le_frobenius (Y - fromCoords v₀) i j).trans
      (Real.sqrt_le_iff.mpr ⟨hr, he.trans hproj.error⟩)
  rw [Matrix.sub_apply, Matrix.add_apply, add_sub_right_comm, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  refine (abs_add_le _ _).trans ?_
  rw [abs_sub_comm]
  calc
    _ ≤ r + 2 * r := by
      refine add_le_add h ?_
      split <;> simp [abs_of_nonneg hr, hr]
    _ = _ := by ring

/-- Complementarity at the actual shifted projection, in Frobenius norm. -/
theorem Witness.matrix_complement_frobenius
    (w : Witness A A₀ b (contactScale N) (contactRadius n N))
    (hn : n ≤ N) (hm : m ≤ N) (hs : 3 ≤ s) (hs' : s ≤ n ^ 160)
    (h₀ : ∀ i j, |A₀ i j| ≤ (2 : ℝ) ^ N)
    (hA : ∀ l i j, |A l i j| ≤ (2 : ℝ) ^ (N + 1))
    (hproj : CoefficientProjection Q (matrixCoords w.Y) v₀ ((precisionBase N ^ s)⁻¹)) :
    let H := fromCoords v₀ + (2 * (precisionBase N ^ s)⁻¹) • (1 : Matrix (Fin n) (Fin n) ℝ)
    Real.sqrt (∑ i, ∑ j, ((w.t • A₀ + pencil A w.x) * H) i j ^ 2) ≤
      (precisionBase N ^ (s - 3))⁻¹ := by
  intro H
  have hR := precisionBase_gt_one N
  have hR₀ := zero_lt_one.trans hR
  have hr := inv_pos.mpr (pow_pos hR₀ s)
  have hC := (inputBudget_ge N).trans (scale_bound N)
  have herr : (contactRadius n N ^ 20)⁻¹ ≤ (precisionBase N ^ s)⁻¹ := by
    rw [contactRadius, ← pow_mul]
    exact inv_anti₀ (pow_pos hR₀ _) (pow_le_pow_right₀ hR.le (by omega))
  have hZY (i j : Fin n) : |(w.Z * w.Y) i j| ≤ (precisionBase N ^ s)⁻¹ := by
    refine (entry_le_frobenius _ _ _).trans (le_trans ?_ (w.err.trans herr))
    exact le_add_of_nonneg_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hZS (i j : Fin n) :
      |(w.Z - (w.t • A₀ + pencil A w.x)) i j| ≤ (precisionBase N ^ s)⁻¹ := by
    rw [← sub_sub]
    refine (entry_le_frobenius _ _ _).trans (le_trans ?_ (w.err.trans herr))
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  refine (complement_estimate hr.le hC ((inputBudget_dim hn).trans (scale_bound N))
    (w.pencil_entry hm h₀ hA) w.entry_bound hZY hZS (projection_entry w.psd_Y hr.le hproj)).trans ?_
  calc
    _ ≤ precisionBase N ^ 3 * (precisionBase N ^ s)⁻¹ := by
      refine mul_le_mul_of_nonneg_right ?_ hr.le
      rw [← contactScale_pow, ← pow_mul]
      exact pow_le_pow_right₀ (one_le_two.trans hC) (by decide)
    _ = _ := by
      conv_lhs => rw [show s = s - 3 + 3 by omega, pow_add, _root_.mul_inv_rev, ← mul_assoc,
        mul_inv_cancel₀ (pow_pos hR₀ _).ne', one_mul]

/-- In particular, every row and column of the shifted projection passes
the corresponding scalar complementarity test. -/
theorem Witness.matrix_complement (w : Witness A A₀ b (contactScale N) (contactRadius n N))
    (hn : n ≤ N) (hm : m ≤ N) (hs : 3 ≤ s) (hs' : s ≤ n ^ 160)
    (h₀ : ∀ i j, |A₀ i j| ≤ (2 : ℝ) ^ N)
    (hA : ∀ l i j, |A l i j| ≤ (2 : ℝ) ^ (N + 1))
    (hproj : CoefficientProjection Q (matrixCoords w.Y) v₀ ((precisionBase N ^ s)⁻¹))
    (i j : Fin n) :
    let H := fromCoords v₀ + (2 * (precisionBase N ^ s)⁻¹) • (1 : Matrix (Fin n) (Fin n) ℝ)
    |((w.t • A₀ + pencil A w.x) * H) i j| ≤ (precisionBase N ^ (s - 3))⁻¹ :=
  (entry_le_frobenius _ i j).trans (w.matrix_complement_frobenius hn hm hs hs' h₀ hA hproj)

end SmoothedSDP.Contact
