import SmoothedSDP.OptimalKernel
import SmoothedSDP.Rounding

/-!
# Short columns spanning the orthogonal complement

For a profile minimizer, `optimal_cover` supplies the covering bound
needed by `rounded_kernel_basis`. The size hypothesis on the grid
absorbs the dimension factors in the rounding scale.
-/

namespace SmoothedSDP.Lattice

open Matrix

variable {p e n : ℕ} {W r : ℝ}

private theorem rounding_scale_le (hn : 2 ≤ n) (hp : p ≤ n ^ 2)
    (hW : (n : ℝ) ^ 400 ≤ W) :
    4 * ((p : ℝ) + 1) ^ 4 ≤ W ^ (5 / 100 : ℝ) := by
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by linarith only [hn₂]
  have hp' : (p : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hp
  have h₁ : (p : ℝ) + 1 ≤ 2 * (n : ℝ) ^ 2 := by
    linarith only [hp', one_le_pow₀ (n := 2) hn₁]
  have h₂ : (64 : ℝ) ≤ (n : ℝ) ^ 12 :=
    (by norm_num : (64 : ℝ) ≤ 2 ^ 12).trans (pow_le_pow_left₀ (by norm_num) hn₂ 12)
  calc
    _ ≤ 4 * (2 * (n : ℝ) ^ 2) ^ 4 := by gcongr
    _ = 64 * (n : ℝ) ^ 8 := by ring
    _ ≤ (n : ℝ) ^ 12 * (n : ℝ) ^ 8 := by gcongr
    _ = (n : ℝ) ^ 20 := by rw [← pow_add]
    _ ≤ ((n : ℝ) ^ 400) ^ (5 / 100 : ℝ) := by
      rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hW (by norm_num)

/-- Lemma 8(ii). The integer columns span the real kernel, have lengths
at most `W^(8/100)`, and do not decrease the Euclidean length of any
coefficient vector. This includes the case of a zero-dimensional kernel. -/
theorem lemma8_kernel {v : Fin p → ℝ} {Q : Matrix (Fin e) (Fin p) ℤ}
    (hn : 2 ≤ n) (hp : p ≤ n ^ 2) (hW : (n : ℝ) ^ 400 ≤ W)
    (hQ : Admissible Q v r)
    (ho : profile W v r = Real.logb W (height Q) + 3 / 100 * (e : ℝ)) :
    ∃ B : Matrix (Fin p) (Fin (p - e)) ℤ, Q * B = 0 ∧
      (∀ k, (∑ i, (B i k : ℝ) ^ 2) ≤ (W ^ (8 / 100 : ℝ)) ^ 2) ∧
      (∀ u : Fin (p - e) → ℝ, (∑ k, (u k) ^ 2) ≤
        ∑ i, ((B.map (Int.cast : ℤ → ℝ)).mulVec u i) ^ 2) ∧
      ∀ x ∈ LinearMap.ker (Q.map (Int.cast : ℤ → ℝ)).toLin', ∃ u : Fin (p - e) → ℝ,
        (B.map (Int.cast : ℤ → ℝ)).mulVec u = x := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  have hW₁ : 1 < W := (one_lt_pow₀ hn₁ (by decide : (400 : ℕ) ≠ 0)).trans_le hW
  have hW₀ : 0 < W := zero_lt_one.trans hW₁
  let a := W ^ (3 / 100 : ℝ)
  have ha : 1 ≤ a := Real.one_le_rpow hW₁.le (by norm_num)
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  let t := ((p : ℝ) + 1) * a
  have ht : (p : ℝ) * W ^ (3 / 100 : ℝ) < t :=
    mul_lt_mul_of_pos_right (lt_add_one _) ha₀
  have hc := optimal_cover hW₁ hQ ho ht
  let ρ := (p : ℝ) * (((p : ℝ) + 1) * t) / 2
  let s := 2 * ((p : ℝ) + 1) ^ 4 * a
  have hρ : 0 ≤ ρ := by unfold ρ t; positivity
  have hs : 2 ≤ s := by
    have h₁ : 1 ≤ ((p : ℝ) + 1) ^ 4 := one_le_pow₀ (by simp)
    exact (le_mul_of_one_le_right (by norm_num) h₁).trans
      (le_mul_of_one_le_right (by positivity) ha)
  have herr : (p : ℝ) ^ 2 * ρ ^ 2 ≤ (s / 2) ^ 2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ = (p : ℝ) ^ 2 * ((p : ℝ) + 1) ^ 2 * a / 2 := by unfold ρ t; ring
      _ ≤ ((p : ℝ) + 1) ^ 2 * ((p : ℝ) + 1) ^ 2 * a / 2 := by gcongr; linarith
      _ = s / 4 := by unfold s; ring
      _ ≤ _ := by linarith only [hs]
  have hsize : 2 * s ≤ W ^ (8 / 100 : ℝ) := by
    calc
      _ = 4 * ((p : ℝ) + 1) ^ 4 * a := by unfold s; ring
      _ ≤ W ^ (5 / 100 : ℝ) * a := mul_le_mul_of_nonneg_right (rounding_scale_le hn hp hW) ha₀.le
      _ = _ := by unfold a; rw [← Real.rpow_add hW₀]; norm_num
  obtain ⟨B, hB, hcol, hexp, hspan⟩ := rounded_kernel_basis Q hQ.1 hc hρ hs herr
  exact ⟨B, hB, fun k => (hcol k).trans (pow_le_pow_left₀ (by positivity) hsize 2), hexp, hspan⟩

end SmoothedSDP.Lattice
