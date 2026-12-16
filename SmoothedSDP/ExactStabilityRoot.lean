import SmoothedSDP.ExactPair
import SmoothedSDP.ExactData

/-!
# Separation of nonzero values satisfying a polynomial relation

First compare a polynomial with its lowest nonzero term. For the first
coefficient of a bivariate polynomial apply the same argument a second
time, using integrality for the first nonzero scalar coefficient.
-/
noncomputable section
namespace SmoothedSDP.Exact
open Mass Polynomial Finset
variable {R : Type} [CommRing R] [Mass R]

private theorem tail_bound (P : Polynomial R) (f : R →+* ℝ)
    (hf : ∀ a, |f a| ≤ (w a : ℝ)) {z : ℝ} (hz : |z| ≤ 1)
    {s : Finset ℕ} (hs : s ⊆ P.support) {k : ℕ} (hk : ∀ j ∈ s, k ≤ j) :
    |∑ j ∈ s, f (P.coeff j) * z  ^  j| ≤ (w P : ℝ) * |z|  ^  k := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hc : (∑ j ∈ s, (w (P.coeff j) : ℝ)) ≤ (w P : ℝ) := by
    have hn : ∑ j ∈ s, w (P.coeff j) ≤ w P := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (f := fun j => w (P.coeff j) * 2  ^  j) hs (fun _ _ _ => Nat.zero_le _))
      exact sum_le_sum fun j _ => Nat.le_mul_of_pos_right _ (by positivity)
    exact_mod_cast hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (pow_nonneg (abs_nonneg _) k))
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro j hj
  rw [abs_mul, abs_pow]
  exact mul_le_mul (hf _) (pow_le_pow_of_le_one (abs_nonneg _) hz (hk _ hj))
    (by positivity) (by positivity)

private theorem low_term (P : Polynomial R) (f : R →+* ℝ)
    (hf : ∀ a, |f a| ≤ (w a : ℝ)) {z : ℝ} (hz : |z| ≤ 1)
    {i : ℕ} (hi : i ∈ P.support) (hmin : ∀ j ∈ P.support, i ≤ j) :
    |f (P.coeff i)| * |z| ^ i - |P.eval₂ f z| ≤ (w P : ℝ) * |z| ^ (i+1) := by
  have htail := tail_bound P f hf hz (erase_subset i P.support) (k := i+1) (by
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact lt_of_le_of_ne (hmin j hj) (Ne.symm hne))
  rw [sum_erase_eq_sub hi, abs_sub_comm] at htail
  rw [← abs_pow, ← abs_mul, eval₂_eq_sum, Polynomial.sum_def]
  exact (abs_sub_abs_le_abs_sub _ _).trans htail

private theorem int_weight (z : ℤ) : |Int.castRingHom ℝ z| ≤ (w z : ℝ) := by
  change |(z : ℝ)| ≤ (z.natAbs : ℝ)
  rw [Nat.cast_natAbs, Int.cast_abs]

private theorem coeff_weight (P : Polynomial R) (i : ℕ) : w (P.coeff i) ≤ w P :=
  (Nat.le_mul_of_pos_right _ (show 0 < 2 ^ i by positivity)).trans (uni_coeff P i)

theorem substT_bound {t : ℝ} (ht : |t| ≤ 1) (P : Polynomial ℤ) :
    |substT t P| ≤ (w P : ℝ) := by
  change |P.eval₂ (Int.castRingHom ℝ) t| ≤ _
  rw [eval₂_eq_sum, Polynomial.sum_def]
  simpa using tail_bound P (Int.castRingHom ℝ) int_weight ht (Subset.refl _)
    (k := 0) (fun _ _ => Nat.zero_le _)

theorem substT_lower {P : Polynomial ℤ} {t : ℝ} {B : ℕ}
    (hP : P ≠ 0) (hw : w P ≤ 2 ^ B) (ht : 0 < t) (ht1 : t ≤ 1)
    (htB : (2 : ℝ) ^ B * t ≤ 1 / 2) : t ^ B / 2 ≤ |substT t P| := by
  let i := P.support.min' (support_nonempty.mpr hP)
  have hi : i ∈ P.support := min'_mem _ _
  have hmin : ∀ j ∈ P.support, i ≤ j := fun j hj => min'_le _ _ hj
  have hn : 1 ≤ w (P.coeff i) := Int.natAbs_pos.mpr (mem_support_iff.mp hi)
  have hni : 2 ^ i ≤ 2 ^ B :=
    (Nat.le_mul_of_pos_left _ hn).trans ((uni_coeff P i).trans hw)
  have hiB : i ≤ B := (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp hni
  have hlow := low_term P (Int.castRingHom ℝ) int_weight
    (show |t| ≤ 1 by rwa [abs_of_pos ht]) hi hmin
  rw [abs_of_pos ht, pow_succ, mul_left_comm] at hlow
  have hu : (w P : ℝ) * t ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hw : (w P : ℝ) ≤ 2 ^ B) ht.le).trans htB
  have hl : (1 : ℝ) ≤ |Int.castRingHom ℝ (P.coeff i)| := by
    change (1 : ℝ) ≤ |(P.coeff i : ℝ)|
    exact_mod_cast Int.one_le_abs (mem_support_iff.mp hi)
  change t ^ B / 2 ≤ |P.eval₂ (Int.castRingHom ℝ) t|
  linarith [pow_le_pow_of_le_one ht.le ht1 hiB, mul_le_mul_of_nonneg_right hl (pow_pos ht i).le,
    mul_le_mul_of_nonneg_left hu (pow_pos ht i).le]

theorem substTU_lower {P : Duo} {t u : ℝ} {B : ℕ}
    (hP : P ≠ 0) (hw : w P ≤ 2 ^ B) (ht : 0 < t) (ht1 : t ≤ 1)
    (htB : (2 : ℝ) ^ B * t ≤ 1 / 2) (hroot : substTU t u P = 0) (hu : u ≠ 0) :
    t ^ B / (2 * 2 ^ B) ≤ |u| := by
  rw [div_le_iff₀ (by positivity)]
  rcases le_total |u| 1 with hu1 | hu1
  · let i := P.support.min' (support_nonempty.mpr hP)
    have hi : i ∈ P.support := min'_mem _ _
    have hmin : ∀ j ∈ P.support, i ≤ j := fun j hj => min'_le _ _ hj
    have ht' : |t| ≤ 1 := by rwa [abs_of_pos ht]
    have hlow := low_term P (substT t) (substT_bound ht') hu1 hi hmin
    change P.eval₂ (substT t) u = 0 at hroot
    rw [hroot, abs_zero, sub_zero, pow_succ', ← mul_assoc] at hlow
    have hu' := le_of_mul_le_mul_right hlow (pow_pos (abs_pos.mpr hu) i)
    have hl := substT_lower (mem_support_iff.mp hi) ((coeff_weight P i).trans hw) ht ht1 htB
    have hw' : (w P : ℝ) ≤ 2 ^ B := by exact_mod_cast hw
    linarith [mul_le_mul_of_nonneg_right hw' (abs_nonneg u)]
  · refine (pow_le_one₀ ht.le ht1).trans ?_
    exact one_le_mul_of_one_le_of_one_le hu1
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))

end SmoothedSDP.Exact
