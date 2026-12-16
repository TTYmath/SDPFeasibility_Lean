import SmoothedSDP.Cases

/-!
# Cost bounds near a selected precision

Losing up to n^10 precision levels lowers either profile by at most
2/100 relative to the selected cost. Only the width of the selected
direction enters the estimate.
-/

namespace SmoothedSDP.Lattice

open Scales

variable {n N m : ℕ} {W ξ : ℝ} {p : Bool → ℕ}
  {v : ∀ k, Fin (p k) → ℝ} {a : Label}

theorem selected.precision_ge (h : selected v W ξ n N m a) (hn : 2 ≤ n) :
    23 ≤ a.2.1 :=
  (show 23 ≤ 2 ^ 100 by decide).trans ((Nat.pow_le_pow_left hn 100).trans h.2.1)

theorem selected.beta_bounds (h : selected v W ξ n N m a) (hW : 1 < W) :
    0 ≤ beta W a ∧ beta W a ≤ 3 / 100 * (p a.1 : ℝ) := by
  obtain ⟨_, _, _, _, _, _, heq, _⟩ := h
  rw [← heq]
  exact ⟨profile_nonneg hW, profile_upper hW⟩

/-- A linear lower bound on the eighth root suffices near the endpoint. -/
private theorem root8_near_end {A d : ℕ} {β : ℝ}
    (hn : 2 ≤ n) (hA : n ^ 100 ≤ A) (hd : d ≤ n ^ 10)
    (hβ : 0 ≤ β) (hβ' : β ≤ (n : ℝ) ^ 2) :
    β - 2 / 100 ≤ β * root8 (((A - d : ℕ) : ℝ) / A) := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hA' : (n : ℝ) ^ 100 ≤ A := by exact_mod_cast hA
  have hA₀ : 0 < (A : ℝ) := (by positivity : 0 < (n : ℝ) ^ 100).trans_le hA'
  have hdA : d ≤ A :=
    hd.trans ((Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 10 ≤ 100)).trans hA)
  have hscale : 1 ≤ (2 / 100 : ℝ) * (n : ℝ) ^ 88 :=
    (show 1 ≤ (2 / 100 : ℝ) * 2 ^ 88 by norm_num).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hn' _) (by norm_num))
  have hsmall : β * d ≤ 2 / 100 * (A : ℝ) := by
    calc
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 10 :=
        mul_le_mul hβ' (by exact_mod_cast hd) (by positivity) (by positivity)
      _ = 1 * (n : ℝ) ^ 12 := by ring
      _ ≤ 2 / 100 * (n : ℝ) ^ 88 * (n : ℝ) ^ 12 :=
        mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = 2 / 100 * (n : ℝ) ^ 100 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hA' (by norm_num)
  have hr : ((A - d : ℕ) : ℝ) / A ≤ 1 :=
    (div_le_one hA₀).mpr (by exact_mod_cast Nat.sub_le A d)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_root8 (by positivity) hr) hβ)
  rw [Nat.cast_sub hdA, ← mul_div_assoc, le_div_iff₀ hA₀]
  linarith only [hsmall]

/-- The lower bound applies to both directions, including the one that
did not minimize the score. -/
theorem selected.profile_drop (h : selected v W ξ n N m a) (hn : 2 ≤ n) (hW : 1 < W)
    (hp : ∀ k, p k ≤ n ^ 2) (l : Bool) {d : ℕ} (hd : d ≤ n ^ 10) :
    beta W a - 2 / 100 ≤ profile W (v l) ((precisionBase N ^ (a.2.1 - d))⁻¹) := by
  obtain ⟨hβ, hβ'⟩ := h.beta_bounds hW
  have hβn : beta W a ≤ (n : ℝ) ^ 2 :=
    hβ'.trans ((mul_le_of_le_one_left (by positivity) (by norm_num)).trans
      (by exact_mod_cast hp a.1))
  obtain ⟨_, hA, _, _, _, _, _, _, _, hboth⟩ := h
  have hdA : d < a.2.1 := hd.trans_lt
    ((pow_lt_pow_right₀ (by omega : 1 < n) (by decide : 10 < 100)).trans_le hA)
  exact (root8_near_end hn hA hd hβ hβn).trans
    (hboth l (a.2.1 - d) (by omega) (Nat.sub_le _ _)).1

theorem selected.profile_sub22 (h : selected v W ξ n N m a) (hn : 2 ≤ n) (hW : 1 < W)
    (hp : ∀ k, p k ≤ n ^ 2) (l : Bool) :
    beta W a - 2 / 100 ≤ profile W (v l) ((precisionBase N ^ (a.2.1 - 22))⁻¹) :=
  h.profile_drop hn hW hp l ((show 22 ≤ 2 ^ 10 by decide).trans (Nat.pow_le_pow_left hn _))

end SmoothedSDP.Lattice
