import SmoothedSDP.RationalSpace
import SmoothedSDP.Rounding

/-!
# Height loss under restriction by projected differences

If `A` cuts out the row space of `C`, complete `A` by integer rows dual to `C`.
The Schur complement then factors the original Gram determinant. A
Cauchy–Schwarz estimate for the determinant in the complementary rows
incurs a dimension factor only for the removed directions.
-/

namespace SmoothedSDP.Lattice
open Matrix Finset Equiv Module

variable {e j h p : ℕ}

/-- Expand the determinant along the columns of a short rectangular matrix.
The ordered choice of columns contributes at most `p^h` choices and the
multiplicity of each minor is `h!`, also at most `p^h`. -/
theorem projected_det_bound (F : Matrix (Fin h) (Fin p) ℝ)
    (Y : Matrix (Fin p) (Fin h) ℝ) (hh : h ≤ p) (hY : ∀ i k, |Y i k| ≤ 2) :
    (F * Y).det ^ 2 ≤ (F * Fᵀ).det * ((2 * (p : ℝ)) ^ h) ^ 2 := by
  have hy : (∑ f : Fin h → Fin p, (∏ i, Y (f i) i) ^ 2) ≤ (p : ℝ) ^ h * ((2 : ℝ) ^ h) ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin h → Fin p, ((2 : ℝ) ^ h) ^ 2 := by
        refine sum_le_sum fun f _ => ?_
        rw [← sq_abs, abs_prod]
        apply pow_le_pow_left₀ (prod_nonneg fun _ _ => abs_nonneg _) _ 2
        calc
          _ ≤ ∏ _ : Fin h, (2 : ℝ) :=
            prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hY _ i)
          _ = _ := by simp
      _ = _ := by simp
  have hc : (Fintype.card (Perm (Fin h)) : ℝ) ≤ (p : ℝ) ^ h := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast (Nat.factorial_le_pow h).trans (Nat.pow_le_pow_left hh h)
  have hg : 0 ≤ (F * Fᵀ).det := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < (Fintype.card (Perm (Fin h)) : ℝ) by positivity)
    rw [gram_sum_squares]
    exact sum_nonneg fun _ _ => sq_nonneg _
  rw [det_column_expansion]
  calc
    _ ≤ (∑ f : Fin h → Fin p, (F.submatrix id f).det ^ 2) *
          (∑ f : Fin h → Fin p, (∏ i, Y (f i) i) ^ 2) :=
      sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ ((p : ℝ) ^ h * (F * Fᵀ).det) * ((p : ℝ) ^ h * ((2 : ℝ) ^ h) ^ 2) := by
      rw [← gram_sum_squares]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hc hg) hy
        (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow (2 : ℝ) (p : ℝ) h]; ring

/-- Orthogonally projecting the added rows off the original rows preserves
their action on every column in the kernel, and factors the Gram determinant. -/
theorem schur_restriction (R : Matrix (Fin j) (Fin p) ℝ) (T : Matrix (Fin h) (Fin p) ℝ)
    (Y : Matrix (Fin p) (Fin h) ℝ) (hR : 0 < (R * Rᵀ).det) (hRY : R * Y = 0) :
    ∃ F : Matrix (Fin h) (Fin p) ℝ,
      (fromRows R T * (fromRows R T)ᵀ).det = (R * Rᵀ).det * (F * Fᵀ).det ∧ F * Y = T * Y := by
  have hu : IsUnit (R * Rᵀ).det := isUnit_iff_ne_zero.mpr hR.ne'
  letI := Matrix.invertibleOfIsUnitDet _ hu
  let P := T * Rᵀ * (R * Rᵀ)⁻¹
  let F := T - P * R
  have hFR : F * Rᵀ = 0 := by
    rw [show F = T - P * R from rfl, Matrix.sub_mul, Matrix.mul_assoc P]
    unfold P
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, sub_self]
  have hf : F * Fᵀ = T * Tᵀ - P * (R * Tᵀ) := by
    calc
      F * (T - P * R)ᵀ = F * Tᵀ := by
        rw [transpose_sub, transpose_mul, Matrix.mul_sub, ← Matrix.mul_assoc, hFR,
          Matrix.zero_mul, sub_zero]
      _ = _ := by unfold F; rw [Matrix.sub_mul, Matrix.mul_assoc P]
  refine ⟨F, ?_, ?_⟩
  · rw [transpose_fromRows, fromRows_mul_fromCols, det_fromBlocks₁₁, invOf_eq_nonsing_inv, hf]
  · unfold F
    rw [Matrix.sub_mul, Matrix.mul_assoc P, hRY, Matrix.mul_zero, sub_zero]

/-- Compatibility of multiplication with the real entrywise cast. -/
theorem toReal_mul (A : Matrix (Fin j) (Fin e) ℤ) (Q : Matrix (Fin e) (Fin p) ℤ) :
    toReal (A * Q) = toReal A * toReal Q :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

/-- Complete the rows of `A` with rows dual to the columns of `Cᵀ`. For a
prescribed pair of outputs, first lift the first output through `A`, then
correct the second by a vector in its kernel. -/
theorem dual_completion {C : Matrix (Fin h) (Fin e) ℤ} {A : Matrix (Fin j) (Fin e) ℤ}
    (hC : Function.Surjective C.mulVec) (hA : Function.Surjective A.mulVec)
    (hker : ∀ x, toReal A *ᵥ x = 0 ↔ x ∈ realRowSpace C) :
    j + h = e ∧ A * Cᵀ = 0 ∧ ∃ T : Matrix (Fin h) (Fin e) ℤ, T * Cᵀ = 1 ∧
      Function.Surjective (fromRows A T).mulVec := by
  have hk : LinearMap.ker (toReal A).toLin' = realRowSpace C := Submodule.ext hker
  have hdim : e - j = h := by
    rw [← real_kernel_finrank A hA, hk, finrank_realRowSpace hC]
  have hAC : A * Cᵀ = 0 := by
    apply Matrix.map_injective (Int.cast_injective (α := ℝ))
    change toReal (A * Cᵀ) = (0 : Matrix (Fin j) (Fin h) ℤ).map (Int.cast : ℤ → ℝ)
    rw [toReal_mul, Matrix.map_zero _ Int.cast_zero]
    apply Matrix.mulVec_injective
    funext y
    rw [← mulVec_mulVec, zero_mulVec]
    exact (hker _).mpr ⟨y, rfl⟩
  obtain ⟨D, hD⟩ := integer_right_inverse C hC
  have hT : Dᵀ * Cᵀ = 1 := by rw [← transpose_mul, hD, transpose_one]
  have hle := rows_le_cols A hA
  refine ⟨by omega, hAC, Dᵀ, hT, ?_⟩
  intro y
  obtain ⟨x, hx⟩ := hA (y ∘ Sum.inl)
  let b := y ∘ Sum.inr
  refine ⟨x + Cᵀ *ᵥ (b - Dᵀ *ᵥ x), ?_⟩
  rw [fromRows_mulVec, mulVec_add, mulVec_add, hx, mulVec_mulVec _ A Cᵀ, hAC, zero_mulVec,
    add_zero, mulVec_mulVec _ Dᵀ Cᵀ, hT, one_mulVec, add_sub_cancel]
  funext i
  cases i <;> rfl

/-- Restricting the row lattice by `h` projected differences can lose a
factor at most `(2p)^h` beyond the determinant of their integer coordinates.
The estimate holds even for a singular `Z`. -/
theorem height_layer_sharp {Q : Matrix (Fin e) (Fin p) ℤ}
    {C : Matrix (Fin h) (Fin e) ℤ} {A : Matrix (Fin j) (Fin e) ℤ}
    {Z : Matrix (Fin h) (Fin h) ℤ} {Y : Matrix (Fin p) (Fin h) ℝ}
    (hQ : Function.Surjective Q.mulVec) (hC : Function.Surjective C.mulVec)
    (hA : Function.Surjective A.mulVec)
    (hker : ∀ x, toReal A *ᵥ x = 0 ↔ x ∈ realRowSpace C)
    (hYZ : toReal Q * Y = (toReal C)ᵀ * toReal Z) (hY : ∀ i k, |Y i k| ≤ 2) :
    height (A * Q) * |(Z.det : ℝ)| ≤ height Q * (2 * (p : ℝ)) ^ h := by
  obtain ⟨hd, hAC, T, hTC, hU⟩ := dual_completion hC hA hker
  have hAQ : Function.Surjective (A * Q).mulVec := by
    intro y
    obtain ⟨x, hx⟩ := hA y
    obtain ⟨w, hw⟩ := hQ x
    exact ⟨w, by rw [← mulVec_mulVec, hw, hx]⟩
  have hAY : toReal (A * Q) * Y = 0 := by
    rw [toReal_mul, Matrix.mul_assoc, hYZ, ← Matrix.mul_assoc]
    change toReal A * toReal Cᵀ * toReal Z = 0
    rw [← toReal_mul, hAC, toReal, Matrix.map_zero _ Int.cast_zero, Matrix.zero_mul]
  have hTY : toReal (T * Q) * Y = toReal Z := by
    rw [toReal_mul, Matrix.mul_assoc, hYZ, ← Matrix.mul_assoc]
    change toReal T * toReal Cᵀ * toReal Z = _
    rw [← toReal_mul, hTC, toReal, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mul]
  have hp : 0 < height (A * Q) := zero_lt_one.trans_le (one_le_height hAQ)
  have hq : 0 < height Q := zero_lt_one.trans_le (one_le_height hQ)
  have hr : 0 < (toReal (A * Q) * (toReal (A * Q))ᵀ).det := by
    rw [← height_sq hAQ]
    exact pow_pos hp _
  obtain ⟨F, hdet, hFY⟩ := schur_restriction _ (toReal (T * Q)) Y hr hAY
  have σ : Fin e ≃ Fin j ⊕ Fin h := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hd])
  have heq : height Q ^ 2 = height (A * Q) ^ 2 * (F * Fᵀ).det := by
    rw [height_sq hQ, ← gram_cast, ← (change_rows σ _ hU Q).1, fromRows_mul, gram_cast,
      height_sq hAQ]
    have hcast : toReal (fromRows (A * Q) (T * Q)) =
        fromRows (toReal (A * Q)) (toReal (T * Q)) := fromRows_map ..
    rw [hcast, hdet]
  have hbound := projected_det_bound F Y ((rows_le_cols C hC).trans (rows_le_cols Q hQ)) hY
  rw [hFY, hTY, show (toReal Z).det = (Z.det : ℝ) from (Int.cast_det Z).symm] at hbound
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, sq_abs, mul_pow (height Q), heq, mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound (sq_nonneg _)

/-- A form with a strictly positive dimension factor, also when `p = 0`. -/
theorem height_layer {Q : Matrix (Fin e) (Fin p) ℤ}
    {C : Matrix (Fin h) (Fin e) ℤ} {A : Matrix (Fin j) (Fin e) ℤ}
    {Z : Matrix (Fin h) (Fin h) ℤ} {Y : Matrix (Fin p) (Fin h) ℝ}
    (hQ : Function.Surjective Q.mulVec) (hC : Function.Surjective C.mulVec)
    (hA : Function.Surjective A.mulVec)
    (hker : ∀ x, toReal A *ᵥ x = 0 ↔ x ∈ realRowSpace C)
    (hYZ : toReal Q * Y = (toReal C)ᵀ * toReal Z) (hY : ∀ i k, |Y i k| ≤ 2) :
    height (A * Q) * |(Z.det : ℝ)| ≤ height Q * (2 * ((p : ℝ) + 1)) ^ h := by
  refine (height_layer_sharp hQ hC hA hker hYZ hY).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by norm_num)) h)
    (zero_le_one.trans (one_le_height hQ))

end SmoothedSDP.Lattice
