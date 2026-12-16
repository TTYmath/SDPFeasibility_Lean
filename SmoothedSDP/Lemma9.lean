import SmoothedSDP.PackingBound
import SmoothedSDP.IntervalSize
import SmoothedSDP.Correction

/-!
# Lemma 9. A short interval for a random integer row

First use an integer minor of the differences to correct the direction.
Then apply the packing bound for an affine hyperplane. The translation
of each interval may be real, since it changes only the target.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Finset
variable {p H n N s : ℕ} {W R δ : ℝ}

/-- If the values on a finite grid event lie in a short interval, a
nearby direction is constant on the event. -/
theorem affine_correction (P : (Fin p → Fin H) → Prop) (v : Fin p → ℝ) (z : ℝ)
    (hH : 1 ≤ H) (hδ : 0 ≤ δ)
    (hR : 2 * (p : ℝ) * (p.factorial : ℝ) * (H : ℝ) ^ p ≤ R)
    (hP : ∀ x, P x → |realVec (digits x) ⬝ᵥ v - z| ≤ δ) :
    ∃ w : Fin p → ℝ, (∑ i, (v i - w i) ^ 2) ≤ (R * δ) ^ 2 ∧
      ∀ x y, P x → P y → realVec (digits x - digits y) ⬝ᵥ w = 0 := by
  let S := {d : Fin p → ℤ | ∃ x y, P x ∧ P y ∧ d = digits x - digits y}
  have hbox : ∀ d ∈ S, ∀ i, |d i| ≤ (H : ℤ) := by
    rintro _ ⟨x, y, _, _, rfl⟩ i
    simp only [Pi.sub_apply, digits, abs_le]
    have hx := (x i).isLt
    have hy := (y i).isLt
    omega
  have hd : ∀ d ∈ S, |realVec d ⬝ᵥ v| ≤ 2 * δ := by
    rintro _ ⟨x, y, hx, hy, rfl⟩
    rw [realVec_sub, sub_dotProduct, ← sub_sub_sub_cancel_right _ _ z]
    exact (abs_sub _ _).trans ((add_le_add (hP x hx) (hP y hy)).trans_eq (by ring))
  obtain ⟨w, hw, h⟩ := correction S v hH (by positivity) hbox hd
  refine ⟨w, ?_, fun x y hx hy => hw _ ⟨x, y, hx, hy, rfl⟩⟩
  let C := (p.factorial : ℝ) * (H : ℝ) ^ p * (2 * δ)
  have hc : 0 ≤ C := by unfold C; positivity
  have hsum : (∑ i, (v i - w i) ^ 2) ≤ (p : ℝ) * C ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin p, C ^ 2 := by
        apply sum_le_sum
        intro i _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      _ = _ := by simp
  have hp : (p : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide) p
  have hh : (p : ℝ) * C ≤ R * δ := by
    unfold C
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hR hδ)
  refine hsum.trans ((mul_le_mul_of_nonneg_right hp (sq_nonneg C)).trans ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hh _

/-- Uniform bound at target z and arbitrary coordinate translations q.
The profile radius is Rδ. This includes finer tests and empty events. -/
theorem interval_bound (v q : Fin p → ℝ) (z : ℝ)
    (hn : 2 ≤ n) (hp : p ≤ n ^ 2) (hW : (n : ℝ) ^ 200 ≤ W)
    (hH : W ^ (1 / 4 : ℝ) ≤ (H : ℝ))
    (hR : 2 * (p : ℝ) * (p.factorial : ℝ) * (H : ℝ) ^ p ≤ R)
    (hδ : 0 ≤ δ) (hv : (R * δ) ^ 2 < ∑ i, (v i) ^ 2) :
    Grid.prob (fun x : Fin p → Fin H =>
      |(∑ i, (q i + (x i).val) * v i) - z| ≤ δ) ≤
      W ^ (-profile W v (R * δ) - 6 / 100) := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hW' : 1 < W := (one_lt_pow₀ hn' (by decide : 200 ≠ 0)).trans_le hW
  have hH' : 0 < (H : ℝ) := (Real.rpow_pos_of_pos (zero_lt_one.trans hW') _).trans_le hH
  have hH₁ : 1 ≤ H := by exact_mod_cast hH'
  have hp₁ : 1 ≤ p := by
    by_contra! h
    have : p = 0 := by omega
    subst p
    exact (sq_nonneg (R * δ)).not_gt (by simpa using hv)
  let P := fun x : Fin p → Fin H => |(∑ i, (q i + (x i).val) * v i) - z| ≤ δ
  have hh (x) (hx : P x) : |realVec (digits x) ⬝ᵥ v - (z - q ⬝ᵥ v)| ≤ δ := by
    simp only [P, add_mul, sum_add_distrib] at hx
    simp only [realVec, digits, Int.cast_natCast, dotProduct]
    rwa [show ∀ a b : ℝ, a - (z - b) = b + a - z from fun a b => by ring]
  obtain ⟨w, hw, ha⟩ := affine_correction P v _ hH₁ hδ hR hh
  have hw₀ : w ≠ 0 := by
    rintro rfl
    simp only [Pi.zero_apply, sub_zero] at hw
    exact hv.not_ge hw
  obtain ⟨t, _, hsize, ht⟩ := interval_width hn hp hW hH
  exact affine_packing P hH₁ hp₁ hW' hsize ht w hw₀ hw ha

/-- The precision base R from (6). -/
def precisionBase (N : ℕ) : ℝ := (2 : ℝ) ^ ((N + 2) ^ 100)

theorem precisionBase_gt_one (N : ℕ) : 1 < precisionBase N :=
  one_lt_pow₀ (by norm_num) (by positivity)

/-- Lemma 9 with the explicit sufficient condition W ≥ n^200. No upper
bound on the coefficient norm or on the integer precision is needed. -/
theorem lemma9 (v q : Fin p → ℝ) (z : ℝ)
    (hn : 2 ≤ n) (hnN : n ≤ N) (hp : p ≤ n ^ 2)
    (hW : (n : ℝ) ^ 200 ≤ W) (hWN : W ≤ (2 : ℝ) ^ N)
    (hH : W ^ (1 / 4 : ℝ) ≤ (H : ℝ)) (hH' : (H : ℝ) ≤ 2 * W)
    (hs : 2 ≤ s) (hv : 1 ≤ ∑ i, (v i) ^ 2) :
    Grid.prob (fun x : Fin p → Fin H =>
      |(∑ i, (q i + (x i).val) * v i) - z| ≤ (precisionBase N ^ s)⁻¹) ≤
      W ^ (-profile W v ((precisionBase N ^ (s - 1))⁻¹) - 6 / 100) := by
  have hR := precisionBase_gt_one N
  have he : precisionBase N * (precisionBase N ^ s)⁻¹ = (precisionBase N ^ (s - 1))⁻¹ := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ, mul_inv_rev,
      ← mul_assoc, mul_inv_cancel₀ (zero_lt_one.trans hR).ne', one_mul]
  have hδ : 0 < (precisionBase N ^ s)⁻¹ := inv_pos.mpr (pow_pos (zero_lt_one.trans hR) _)
  have hv' : (precisionBase N * (precisionBase N ^ s)⁻¹) ^ 2 < ∑ i, (v i) ^ 2 := by
    rw [he]
    refine lt_of_lt_of_le ?_ hv
    have ht := one_lt_pow₀ hR (show s - 1 ≠ 0 by omega)
    exact pow_lt_one₀ (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ ht) (by decide)
  rw [← he]
  exact interval_bound v q z hn hp hW hH (interval_precision hn hnN hp hWN hH') hδ.le hv'

end SmoothedSDP.Lattice
