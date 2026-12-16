import SmoothedSDP.ExactStabilityRoot

/-! A continuous branch satisfying the integer polynomial relation cannot
cross the gap between zero and the least absolute value of a nonzero root. -/
noncomputable section
namespace SmoothedSDP.Exact
open Mass

theorem tiny_cast (k : ℕ) : (tiny k : ℝ) = ((2 : ℝ) ^ k)⁻¹ := by
  norm_num [tiny]

theorem tiny_pos (k : ℕ) : 0 < (tiny k : ℝ) := by
  rw [tiny_cast]
  positivity

private theorem tiny_bound {B c : ℕ} (hc : B + 2 ≤ c) :
    (tiny c : ℝ) ≤ 1 ∧ (2 : ℝ) ^ B * (tiny c : ℝ) ≤ 1 / 2 := by
  rw [tiny_cast]
  constructor
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  · rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem tiny_compare {B c d : ℕ} (hd : c * B + B + 2 ≤ d) :
    (tiny d : ℝ) ≤ (tiny c : ℝ) ^ B / (2 * 2 ^ B) := by
  rw [tiny_cast, tiny_cast, inv_pow, ← pow_mul, div_eq_mul_inv, ← mul_inv]
  apply inv_anti₀ (by positivity)
  rw [mul_comm (2 : ℝ) _, ← pow_succ, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem gap_nonpos {g : ℝ → ℝ} {s t δ : ℝ} (hg : Continuous g) (hst : s ≤ t)
    (hδ : 0 < δ) (hgap : ∀ x ∈ Set.Icc s t, g x ≠ 0 → δ ≤ |g x|)
    (hs : g s ≤ 0) : g t ≤ 0 := by
  by_contra! hp
  have ht := hgap t (Set.right_mem_Icc.mpr hst) hp.ne'
  rw [abs_of_pos hp] at ht
  have hh : δ / 2 ∈ Set.Icc (g s) (g t) := ⟨by linarith, by linarith⟩
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hst hg.continuousOn hh
  have hx' : 0 < g x := by linarith
  have h := hgap x hx hx'.ne'
  rw [abs_of_pos hx'] at h
  linarith

theorem stability {P : Duo} {B c d : ℕ} {g : ℝ → ℝ} (hP : P ≠ 0) (hw : w P ≤ 2 ^ B)
    (hcont : Continuous g) (hroot : ∀ t : ℝ, substTU t (g t) P = 0)
    (hc : B + 2 ≤ c) (hd : c * B + B + 2 ≤ d) (dual : Bool) :
    (g (tiny c) ≠ 0 → (tiny d : ℝ) ≤ |g (tiny c)|) ∧
    (∀ s : ℝ, 0 < s → s ≤ (tiny c : ℝ) → good dual (g s) → good dual (g (tiny c))) := by
  obtain ⟨ht,hB⟩ := tiny_bound hc
  have hval (t : ℝ) (hp : 0 < t) (hle : t ≤ (tiny c : ℝ)) :
      g t ≠ 0 → t ^ B / (2 * 2 ^ B) ≤ |g t| :=
    substTU_lower hP hw hp (hle.trans ht)
      ((mul_le_mul_of_nonneg_left hle (by positivity)).trans hB) (hroot t)
  constructor
  · intro h
    exact (tiny_compare hd).trans (hval _ (tiny_pos _) le_rfl h)
  · intro s hs hst h
    let δ := s ^ B / (2 * 2 ^ B)
    have hδ : 0 < δ := by unfold δ; positivity
    have hgap : ∀ x ∈ Set.Icc s (tiny c : ℝ), g x ≠ 0 → δ ≤ |g x| := by
      intro x hx hx'
      refine le_trans ?_ (hval x (hs.trans_le hx.1) hx.2 hx')
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hs.le hx.1 B) (by positivity)
    cases dual
    · exact gap_nonpos hcont hst hδ hgap h
    · have h' : 0 ≤ g s := h
      have he := gap_nonpos (g := fun x => -g x) hcont.neg hst hδ
        (fun x hx hne => by rw [abs_neg]; exact hgap x hx (neg_ne_zero.mp hne))
        (neg_nonpos.mpr h')
      exact neg_nonpos.mp he

end SmoothedSDP.Exact
