import SmoothedSDP.XContact

/-!
# The shifted pencil at the vector projection

Work first with the realized input. Its projected pencil agrees exactly
with that of the first draw, so the shift, conditioning and product
estimates carry over without a union over the second draw.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Finset Contact Sign

variable {n m N ℓ s e u : ℕ} {ξ : ℝ}

private theorem frob_of_entries {X : Matrix (Fin n) (Fin n) ℝ} {d C : ℝ}
    (hn : (n : ℝ) ≤ C) (hd : 0 ≤ d) (hx : ∀ i j, |X i j| ≤ d) :
    Real.sqrt (∑ i, ∑ j, X i j ^ 2) ≤ C * d := by
  refine (le_trans ?_ (mul_le_mul_of_nonneg_right hn hd))
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, d ^ 2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx i j) 2
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private theorem projected_pencil_delta (D : Fin m → Matrix (Fin n) (Fin n) ℝ)
    {C r : ℝ} {x x₀ : Fin m → ℝ} (hm : (m : ℝ) ≤ C) (hr : 0 ≤ r)
    (hD : ∀ l i j, |D l i j| ≤ C) (hx : ∀ l, |x l - x₀ l| ≤ r) (i j : Fin n) :
    |pencil D x i j - pencil D x₀ i j| ≤ C ^ 2 * r := by
  have hc := (Nat.cast_nonneg m).trans hm
  rw [pencil, pencil, Matrix.sum_apply, Matrix.sum_apply, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin m, r * C := by
      refine sum_le_sum fun l _ => ?_
      rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← sub_mul, abs_mul]
      exact mul_le_mul (hx l) (hD l i j) (abs_nonneg _) hr
    _ = (m : ℝ) * (r * C) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ C * (r * C) := mul_le_mul_of_nonneg_right hm (mul_nonneg hr hc)
    _ = _ := by ring

/-- Spectral gap after adding twice the necessary shift or more. -/
private theorem x_shift_gap {S Z : Matrix (Fin n) (Fin n) ℝ} {r a : ℝ}
    (hs : S.IsSymm) (hz : Z.PosSemidef) (hr : 0 < r) (ha : 2 * r ≤ a)
    (he : Real.sqrt (∑ i, ∑ j, (Z - S) i j ^ 2) ≤ r) :
    (S + a • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef ∧
      (S + a • (1 : Matrix (Fin n) (Fin n) ℝ) - r • 1).PosSemidef := by
  have h := shifted_approximation_psd hr.le hz hs (Real.sqrt_le_iff.mp he).2
  have hgap : (S + a • (1 : Matrix (Fin n) (Fin n) ℝ) - r • 1).PosSemidef := by
    have hp := h.add (PosSemidef.one.smul (show 0 ≤ a - r - r by linarith))
    rw [add_assoc, ← add_smul, add_sub_cancel, sub_smul, ← add_sub_assoc] at hp
    exact hp
  have hp := (PosDef.one.smul hr).add_posSemidef hgap
  rw [add_sub_cancel] at hp
  exact ⟨hp,hgap⟩

private theorem x_shift_product {S Z Y : Matrix (Fin n) (Fin n) ℝ} {R r C : ℝ}
    (hC : 2 ≤ C) (hn : (n : ℝ) ≤ C) (hR : 16 * C ^ 2 ≤ R) (hr : 0 ≤ r)
    (hY : ∀ i j, |Y i j| ≤ 1) (hZY : ∀ i j, |(Z * Y) i j| ≤ r)
    (he : Real.sqrt (∑ i, ∑ j, (Z - S) i j ^ 2) ≤ R * r) :
    Real.sqrt (∑ i, ∑ j, ((S + (R ^ 2 * r) • 1) * Y) i j ^ 2) ≤ R ^ 3 * r := by
  have hc := zero_le_two.trans hC
  have hlarge : 3 * C ≤ R := le_trans (by nlinarith only [hC]) hR
  have hR₁ : 1 ≤ R := by linarith only [hC,hlarge]
  have hR₀ := zero_le_one.trans hR₁
  have hdiff i j := (entry_le_frobenius _ i j).trans he
  have heq : (S + (R ^ 2 * r) • 1) * Y = Z * Y - (Z - S) * Y + (R ^ 2 * r) • Y := by
    rw [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_sub_cancel]
  rw [heq]
  have hb : 1 + C * R + R ^ 2 ≤ 3 * R ^ 2 := by
    nlinarith only [hR₁,hC,hlarge,mul_le_mul_of_nonneg_right hlarge hR₀]
  refine (frob_of_entries hn (by positivity : 0 ≤ 3 * R ^ 2 * r) ?_).trans ?_
  swap
  · calc
      _ = 3 * C * R ^ 2 * r := by ring
      _ ≤ R * R ^ 2 * r := by gcongr
      _ = _ := by ring
  · intro i j
    rw [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    refine ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ R ^ 2 * r)]
    refine (add_le_add (add_le_add (hZY i j) (mul_entry_le hn (mul_nonneg hR₀ hr)
      zero_le_one hdiff hY i j)) (mul_le_mul_of_nonneg_left (hY i j) (by positivity))).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hb hr]


variable [NeZero n]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ j, (A j).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {w : Contacts hA h₀ b dual N ℓ}
variable {U : ↥(badGrid hA h₀ b dual N ℓ)} {Q : Matrix (Fin e) (Fin m) ℤ}
variable {B : Matrix (Fin m) (Fin (m - e)) ℤ} {V : Fin m → Matrix (Fin n) (Fin n) ℝ}
variable {P : Fin (m - e) → Matrix (Fin n) (Fin n) ℝ}

/-- The positive definite pencil, its quantitative gap, and the product
estimate at the same projected coefficient vector. -/
theorem xContact.geometry (h : xContact w Q ξ s u U) (hQ : Function.Surjective Q.mulVec)
    (hB : KernelBasis ((2 : ℝ) ^ ℓ) Q B)
    (heq : perturbed A U.val = Grid.shiftRows V (toReal B) P) (hn : 3 ≤ n)
    (hnN : n ≤ N) (hmN : m ≤ N) (hℓ : ℓ ≤ N)
    (hA₀ : ∀ i j, |A₀ i j| ≤ (2 : ℝ) ^ N) (hf : ∀ l i j, |A l i j| ≤ (2 : ℝ) ^ N) :
    ∃ x₀, CoefficientProjection Q (w U).x x₀ ((precisionBase N ^ s)⁻¹) ∧ ‖x₀‖ ≤ 2 ∧
      let Z := xStar N s V A₀ x₀ (w U).t
      Z.PosDef ∧ (Z - (precisionBase N ^ (s - 1))⁻¹ • 1).PosSemidef ∧
      (∀ i j, |Z i j| ≤ precisionBase N) ∧
      Real.sqrt (∑ i, ∑ j, (Z * (w U).Y) i j ^ 2) ≤ (precisionBase N ^ (s - 3))⁻¹ := by
  obtain ⟨x₀,hp,hx⟩ := h.projection hQ
  refine ⟨x₀,hp,hx,?_⟩
  have hsame : pencil V x₀ = pencil (perturbed A U.val) x₀ := by
    rw [heq, hB.pencil hp.mem V P]
  dsimp only [xStar]
  rw [hsame, add_comm (pencil _ _)]
  let R := precisionBase N
  let C := contactScale N
  let r := (R ^ s)⁻¹
  let S := (w U).t • A₀ + pencil (perturbed A U.val) x₀
  have hs : 23 ≤ s := h.1.precision_ge (by omega)
  have hc : 2 ≤ C := xScale_ge N
  have hR : 16 ≤ R := xBase_ge N
  have hR₁ : 1 ≤ R := (precisionBase_gt_one N).le
  have hr : 0 < r := inv_pos.mpr (pow_pos (zero_lt_one.trans (precisionBase_gt_one N)) _)
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hR₁)
  have hC₁ := one_le_pow₀ (one_le_two.trans hc) (n := 2)
  have hR₂ : 16 * C ^ 2 ≤ R := xRoom N (by decide)
  have hR₃ : 16 * C ^ 3 ≤ R := xRoom N (by decide)
  have hsymm : S.IsSymm := ((isHermitian_iff_isSymm.mp h₀).smul _).add
    (isHermitian_iff_isSymm.mp (pencil_symm (symmetric hA U.val) x₀))
  have herr := (w U).err.trans (xContact_error N (show s ≤ n ^ 160 from h.1.2.2.1))
  have hZY (i j : Fin n) : |((w U).Z * (w U).Y) i j| ≤ r := by
    refine (entry_le_frobenius _ _ _).trans (le_trans ?_ herr)
    exact le_add_of_nonneg_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hZS (i j : Fin n) :
      |((w U).Z - ((w U).t • A₀ + pencil (perturbed A U.val) (w U).x)) i j| ≤ r := by
    rw [← sub_sub]
    refine (entry_le_frobenius _ _ _).trans (le_trans ?_ herr)
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hD := perturbed_entry_bound hℓ hf U.val
  have hdiff := projected_pencil_delta (perturbed A U.val) (xDim_le hmN) hr.le
    (fun l i j => (hD l i j).trans (xData_le N)) (projection_entry_le hp)
  have hprox : Real.sqrt (∑ i, ∑ j, ((w U).Z - S) i j ^ 2) ≤ R * r := by
    refine (frob_of_entries (xDim_le hnN) (add_nonneg hr.le
      (mul_nonneg (sq_nonneg C) hr.le)) ?_).trans ?_
    · intro i j
      specialize hZS i j
      rw [Matrix.sub_apply, Matrix.add_apply] at hZS
      unfold S
      rw [Matrix.sub_apply, Matrix.add_apply]
      exact le_trans (le_of_eq (congrArg abs (by ring : _ = _)))
        ((abs_add_le _ _).trans (add_le_add hZS (hdiff i j)))
    · change C * (r + C ^ 2 * r) ≤ R * r
      rw [← one_add_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hr.le
      nlinarith only [hc,hR₃,mul_le_mul_of_nonneg_left hC₁ (zero_le_two.trans hc)]
  have hgap := x_shift_gap hsymm (w U).psd_Z (mul_pos (zero_lt_one.trans_le hR₁) hr)
    (a := R ^ 2 * r) (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hR]) hr.le) hprox
  have hsize (i j : Fin n) : |(S + (precisionBase N ^ (s - 2))⁻¹ • 1) i j| ≤ R := by
    have h₁ := (w U).pencil_entry hmN hA₀ hD i j
    rw [Matrix.add_apply] at h₁
    have hS : |S i j| ≤ 2 * C ^ 2 + C ^ 2 * r := by
      unfold S
      rw [Matrix.add_apply]
      exact le_trans (le_of_eq (congrArg abs (by ring : _ = _)))
        ((abs_sub _ _).trans (add_le_add h₁ (hdiff i j)))
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    refine (abs_add_le _ _).trans ((add_le_add hS ?_).trans
      (show 2 * C ^ 2 + C ^ 2 * r + 1 ≤ R by
        linarith only [hR₂,hC₁,mul_le_mul_of_nonneg_left hr₁ (sq_nonneg C)]))
    have hsh : (precisionBase N ^ (s - 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hR₁)
    have hsh₀ : 0 ≤ (precisionBase N ^ (s - 2))⁻¹ :=
      inv_nonneg.mpr (pow_nonneg (zero_le_one.trans hR₁) _)
    split <;> simp [abs_of_nonneg hsh₀,hsh]
  refine ⟨?_,?_,hsize,?_⟩
  · rw [← xPow_shift N (show 2 ≤ s by omega)]
    exact hgap.1
  · rw [← xPow_shift N (show 2 ≤ s by omega), ← xPow_shift N (show 1 ≤ s by omega), pow_one]
    exact hgap.2
  · rw [← xPow_shift N (show 2 ≤ s by omega), ← xPow_shift N (show 3 ≤ s by omega)]
    exact x_shift_product hc (xDim_le hnN) hR₂ hr.le (w U).entry_bound hZY hprox

end SmoothedSDP.Lattice
