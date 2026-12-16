import SmoothedSDP.LabelModel
import SmoothedSDP.KernelSplit
import SmoothedSDP.Cases

/-!
# Fresh columns in the second matrix test

Conditioning on all unexposed coordinates except one column leaves a uniform
integer vector. Its center is arbitrary. The reverse schedule uses the
complement of the rounded precision, including the last point A − 100.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Finset Real Scales

variable {n N m ℓ H A e u i : ℕ} {ξ W : ℝ}
variable {v : ∀ k, Fin (Contact.widths n m k) → ℝ}

/-- The floor in the second grid leaves enough digits for Lemma 9. -/
theorem second_size (hn : 2 ≤ n) (hw : (n : ℝ) ^ 200 ≤ (H : ℝ)) :
    (H : ℝ) ^ (1 / 4 : ℝ) ≤ (secondWidth H : ℝ) ∧
      (secondWidth H : ℝ) ≤ 2 * H := by
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by linarith
  have hh : 1 ≤ (H : ℝ) := (one_le_pow₀ hn₁).trans hw
  have hh₀ := zero_lt_one.trans_le hh
  unfold secondWidth
  constructor
  · have htwo : 2 ≤ (H : ℝ) ^ (5 / 100 : ℝ) := by
      refine hn₂.trans (le_trans ?_ (rpow_le_rpow (by positivity) hw (by norm_num)))
      rw [← rpow_natCast_mul (Nat.cast_nonneg _)]
      exact self_le_rpow_of_one_le hn₁ (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left htwo
      (rpow_nonneg hh₀.le (1 / 4 : ℝ))
    rw [← rpow_add hh₀, show (1 / 4 : ℝ) + 5 / 100 = 30 / 100 by norm_num] at hmul
    linarith only [hmul, one_le_rpow hh (by norm_num : (0 : ℝ) ≤ 1 / 4),
      Nat.lt_floor_add_one ((H : ℝ) ^ (30 / 100 : ℝ))]
  · refine (Nat.floor_le (by positivity)).trans ?_
    have hh' := rpow_le_rpow_of_exponent_le hh (by norm_num : (30 / 100 : ℝ) ≤ 1)
    rw [rpow_one] at hh'
    linarith only [hh, hh']

/-- The least complementary precision occurs at the rounded last point. -/
theorem stage_complement (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hA : n ^ 100 ≤ A)
    (hi : i ≤ levels m) : 100 ≤ A - stageNat A (depth m) i := by
  have ha : 100 ≤ A :=
    (by decide : 100 ≤ 3 ^ 100).trans ((Nat.pow_le_pow_left hn _).trans hA)
  rcases hi.eq_or_lt with rfl | hi
  · rw [levels, stageNat_last]
    omega
  have h₁ := stageNat_gap hn hm hmn hA hi
  have h₂ := (stageNat_bounds hn hm hmn hA (i := i + 1) (by omega) hi).2
  have h₃ : 100 ≤ n ^ 10 := (by decide : 100 ≤ 3 ^ 10).trans (Nat.pow_le_pow_left hn _)
  omega

/-- Enlarging the radius by four costs less than twenty precision units. -/
theorem fresh_radius (N : ℕ) {t : ℕ} (ht : 40 ≤ t) :
    4 * (precisionBase N ^ (t - 20))⁻¹ ≤ (precisionBase N ^ (t - 40))⁻¹ := by
  have hR₀ := zero_lt_one.trans (precisionBase_gt_one N)
  have hR : 2 ≤ precisionBase N := by
    unfold precisionBase
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.one_le_pow 100 (N + 2) (by omega))
  have h4 : 4 ≤ precisionBase N ^ 20 :=
    (by norm_num : (4 : ℝ) ≤ 2 ^ 20).trans (pow_le_pow_left₀ (by norm_num) hR _)
  refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq ?_
  rw [show t - 20 = t - 40 + 20 by omega, pow_add, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]


/-- The competing profile of the vector direction at precision A − s − 41
pays the reverse exponent. No selection assumption on the vector is used. -/
theorem fresh_profile (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2)
    (hξ : ξ ≤ 1 / 1000) (hsel : selected v W ξ n N m (true, A, e, u))
    (hi : i < levels m) :
    psi (beta W (true, A, e, u)) (depth m) (i + 1) ≤
      profile W (v false)
        ((precisionBase N ^ (A - stageNat A (depth m) (i + 1) - 41))⁻¹) + 6 / 100 := by
  let β := beta W (true, A, e, u)
  obtain ⟨_, hA, _, _, hlo, hhi, _, _, _, hprof⟩ := hsel
  change n ^ 100 ≤ A at hA
  have hβ : 0 ≤ β := le_trans (by positivity) hlo
  have hbound : β ≤ (n : ℝ) ^ 2 := by
    refine hhi.le.trans (le_trans ?_ (by exact_mod_cast hmn : (m : ℝ) ≤ (n : ℝ) ^ 2))
    exact mul_le_of_le_one_left (by positivity) (hξ.trans (by norm_num))
  have hsmall := rounding_small (n := n) (A := A) (by exact_mod_cast hn) hβ hbound
    (by exact_mod_cast hA)
  let s := stageNat A (depth m) (i + 1)
  have hs : 100 ≤ A - s := stage_complement hn hm hmn hA hi
  have ha : 100 ≤ A := by omega
  have hA₀ : 0 < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hround : |((A - s : ℕ) : ℝ) - A * (1 - point (depth m) (i + 1))| ≤ 100 := by
    rw [Nat.cast_sub (by omega : s ≤ A), mul_sub, mul_one, sub_sub_sub_cancel_left,
      abs_sub_comm, stageNat_cast ha]
    exact stage_rounding _ _ _
  have hp := (hprof false (A - s - 41) (by omega) (by dsimp; omega)).1
  rw [Nat.cast_sub (by omega : 41 ≤ A - s), Nat.cast_ofNat] at hp
  apply exponent_rounding hA₀ hβ (sub_nonneg.mpr (point_bounds _ _).2) _ hround hsmall hp
  exact_mod_cast (show 41 ≤ A - s by omega)

/-- Fresh-column bound from Lemma 9 at a reverse stage. The column is
uniform on the actual second grid and the center can be any real number. -/
theorem fresh_column (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2)
    (hnN : n ≤ N) (hℓ : ℓ ≤ N) (hW : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ)
    (hξ : ξ ≤ 1 / 1000)
    (hsel : selected v ((2 : ℝ) ^ ℓ) ξ n N m (true, A, e, u))
    (hx : 1 ≤ ∑ j, (v false j) ^ 2) (hi : i < levels m) (z : ℝ) :
    Grid.prob (fun y : Fin m → Fin (secondWidth (2 ^ ℓ)) =>
      |(∑ j, ((y j).val : ℝ) * v false j) - z| ≤
        4 * (precisionBase N ^ (A - stageNat A (depth m) (i + 1) - 20))⁻¹) ≤
      ((2 : ℝ) ^ ℓ) ^ (-psi (beta ((2 : ℝ) ^ ℓ) (true, A, e, u)) (depth m) (i + 1)) := by
  have hn' : 2 ≤ n := by omega
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hw := (pow_le_pow_right₀ hn₁ (show 200 ≤ 1000 by decide)).trans hW
  obtain ⟨hlo, hhi⟩ := second_size (H := 2 ^ ℓ) hn' (by push_cast; exact hw)
  push_cast at hlo hhi
  let s := stageNat A (depth m) (i + 1)
  have hs : 100 ≤ A - s := stage_complement hn hm hmn hsel.2.1 hi
  have h := lemma9 (p := m) (v false) 0 z hn' hnN hmn hw
    (pow_le_pow_right₀ (by norm_num) hℓ) hlo hhi (show 2 ≤ A - s - 40 by omega) hx
  simp only [Pi.zero_apply, zero_add, show A - s - 40 - 1 = A - s - 41 by omega] at h
  refine (Grid.prob_mono ?_).trans (h.trans ?_)
  · exact fun _ hy => hy.trans (fresh_radius N (show 40 ≤ A - s by omega))
  · apply rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
    have hpay := fresh_profile hn hm hmn hξ hsel hi
    rw [← neg_add']
    exact neg_le_neg hpay

end SmoothedSDP.Lattice
