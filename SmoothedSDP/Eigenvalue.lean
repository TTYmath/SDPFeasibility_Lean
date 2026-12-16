import SmoothedSDP.Sign
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Integer spectral gap in the dual normalization

The matrix may have a nontrivial kernel. The relevant coefficient of its
characteristic polynomial has degree equal to the nullity.
-/
noncomputable section
namespace SmoothedSDP.Spectral
open Finset Matrix Polynomial Sign

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product of the nonzero eigenvalues, up to sign, is a nonzero integer. -/
theorem nonzero_product {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (hint : ∀ i j, ∃ k : ℤ, M i j = (k : ℝ)) :
    ∃ k : ℤ, k ≠ 0 ∧ (k : ℝ) =
      ∏ i ∈ univ.filter (fun i => hM.eigenvalues i ≠ 0), -hM.eigenvalues i := by
  choose a ha using hint
  let Z : Matrix ι ι ℤ := of a
  have hz : Z.map (Int.castRingHom ℝ) = M := by ext i j; exact (ha i j).symm
  let S := univ.filter fun i => hM.eigenvalues i ≠ 0
  let T := univ.filter fun i => ¬hM.eigenvalues i ≠ 0
  let f := fun i => (X - C (hM.eigenvalues i) : Polynomial ℝ)
  have hchar : M.charpoly = (∏ i ∈ S, f i) * X ^ T.card := by
    have ht : (∏ i ∈ T, f i) = X ^ T.card := by
      refine prod_eq_pow_card fun i hi => ?_
      have h : hM.eigenvalues i = 0 := not_not.mp (mem_filter.mp hi).2
      simp [f, h]
    rw [← ht, hM.charpoly_eq]
    simpa only [RCLike.ofReal_real_eq_id, id_eq, f, S, T] using
      (prod_filter_mul_prod_filter_not univ (fun i => hM.eigenvalues i ≠ 0) f).symm
  let k := Z.charpoly.coeff T.card
  have hk : (k : ℝ) = ∏ i ∈ S, -hM.eigenvalues i := by
    have h : (k : ℝ) = M.charpoly.coeff T.card := by
      rw [← hz, charpoly_map, coeff_map]
      rfl
    rw [h, hchar, coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
    simp [f, eval_prod]
  refine ⟨k, ?_, hk⟩
  have hn : (k : ℝ) ≠ 0 := by
    rw [hk, prod_ne_zero_iff]
    exact fun i hi => neg_ne_zero.mpr (mem_filter.mp hi).2
  exact fun h => hn (by rw [h, Int.cast_zero])

theorem integer_gap {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (hint : ∀ i j, ∃ k : ℤ, M i j = (k : ℝ))
    {B : ℝ} (hB : 1 ≤ B) (hb : ∀ i, |hM.eigenvalues i| ≤ B)
    (i : ι) (hi : hM.eigenvalues i ≠ 0) :
    1 ≤ |hM.eigenvalues i| * B ^ (Fintype.card ι - 1) := by
  let S := univ.filter fun i => hM.eigenvalues i ≠ 0
  obtain ⟨k, hk, he⟩ := nonzero_product hM hint
  have h : 1 ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have his : i ∈ S := mem_filter.mpr ⟨mem_univ _, hi⟩
  rw [he, Finset.abs_prod, ← mul_prod_erase S _ his, abs_neg] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ ∏ _a ∈ S.erase i, B :=
      prod_le_prod (fun a _ => abs_nonneg _) (fun a _ => by rw [abs_neg]; exact hb a)
    _ ≤ _ := by
      rw [prod_const, card_erase_of_mem his]
      exact pow_le_pow_right₀ hB (Nat.sub_le_sub_right (card_le_univ S) _)

variable [Nonempty ι]

theorem least_smul {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    {D : ℝ} (hd : 0 < D) (hD : (D • M).IsHermitian) :
    leastEig hD = D * leastEig hM := by
  apply le_antisymm
  · rw [← div_le_iff₀' hd, ← shift_iff]
    have h := ((shift_iff hD (leastEig hD)).mpr le_rfl).smul (inv_pos.mpr hd).le
    rwa [smul_sub, inv_smul_smul₀ hd.ne', smul_smul, ← div_eq_inv_mul] at h
  · rw [← shift_iff, mul_smul, ← smul_sub]
    exact ((shift_iff hM _).mpr le_rfl).smul hd.le

/-- Equation (dual-eigenvalue), spectral part. D is a common denominator
and B can be the operator norm of the scaled matrix or any upper bound ≥ 1. -/
theorem dual_gap {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (hneg : ¬ M.PosSemidef)
    {D B : ℝ} (hd : 0 < D) (hD : (D • M).IsHermitian)
    (hint : ∀ i j, ∃ k : ℤ, (D • M) i j = (k : ℝ))
    (hB : 1 ≤ B) (hb : ∀ i, |hD.eigenvalues i| ≤ B) :
    1 / (D * B ^ (Fintype.card ι - 1)) ≤ -leastEig hM := by
  have he : leastEig hM < 0 := lt_of_not_ge (mt (nonneg_iff hM).mp hneg)
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty hD.eigenvalues
  have heq : hD.eigenvalues i = D * leastEig hM := hi.symm.trans (least_smul hM hd hD)
  have hlt : hD.eigenvalues i < 0 := heq.trans_lt (mul_neg_of_pos_of_neg hd he)
  have h := integer_gap hD hint hB hb i hlt.ne
  rw [abs_of_neg hlt, heq] at h
  have : 0 < B := by linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

end SmoothedSDP.Spectral
