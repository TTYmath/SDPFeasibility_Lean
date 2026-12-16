import SmoothedSDP.WindowHeight

/-!
# Quantitative loss for lists with more than one label

The exponent lost to counting and the determinant comparison is at most
0.005 times the number of independent label differences. Each removed
dimension saves 0.03 in the profile.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Finset Real
variable {e n N p j h : ℕ} {W D F β D' c : ℝ}

theorem window_rate (hn : 2 ≤ n) (hp : p ≤ n ^ 2) (hW : (n : ℝ) ^ 1000 ≤ W)
    (hd : 1 ≤ D) (hd' : 1 ≤ D') (hj : j + h = e) (hh : 1 ≤ h)
    (hβ : β = logb W D + 3 / 100 * (e : ℝ))
    (hF : F ≤ logb W D' + 3 / 100 * (j : ℝ))
    (hcount : D' * c ≤ D * (6 * (p : ℝ)) ^ h) :
    c ≤ W ^ (β - F - 25 / 1000) := by
  have hn₂ : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₁ : 1 < (n : ℝ) := by linarith
  have hw := (one_lt_pow₀ hn₁ (by decide : (1000 : ℕ) ≠ 0)).trans_le hW
  have hw₀ := zero_lt_one.trans hw
  have h6 : 6 * (p : ℝ) ≤ W ^ (5 / 1000 : ℝ) := by
    calc
      _ ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ 2 := mul_le_mul
        ((by norm_num : (6:ℝ) ≤ 2 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hn₂ _))
        (by exact_mod_cast hp) (by positivity) (by positivity)
      _ = ((n : ℝ) ^ 1000) ^ (5 / 1000 : ℝ) := by
        rw [← rpow_natCast_mul (Nat.cast_nonneg _), ← pow_add,
          show ((1000 : ℕ) : ℝ) * (5 / 1000) = ((3 + 2 : ℕ) : ℝ) by norm_num,
          rpow_natCast]
      _ ≤ _ := rpow_le_rpow (by positivity) hW (by norm_num)
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hd')
  refine hcount.trans ?_
  calc
    _ ≤ D * (W ^ (5 / 1000 : ℝ)) ^ h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h6 _) (zero_le_one.trans hd)
    _ = W ^ (logb W D + 5 / 1000 * (h : ℝ)) := by
      rw [rpow_add hw₀, rpow_mul_natCast hw₀.le, rpow_logb hw₀ hw.ne' (zero_lt_one.trans_le hd)]
    _ ≤ W ^ (logb W D' + (β - F - 25 / 1000)) := by
      apply rpow_le_rpow_of_exponent_le hw.le
      have he : (j : ℝ) + h = e := by exact_mod_cast hj
      have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
      linarith only [hβ,hF,he,hh']
    _ = _ := by rw [rpow_add hw₀, rpow_logb hw₀ hw.ne' (zero_lt_one.trans_le hd')]

variable {Q : Matrix (Fin e) (Fin p) ℤ} {v : Fin p → ℝ} {r : ℝ}

/-- An optimal approximation in short integral coordinates. -/
structure ShortModel (Q : Matrix (Fin e) (Fin p) ℤ) (θ : Fin e → ℝ)
    (n : ℕ) (v : Fin p → ℝ) (W r β : ℝ) : Prop where
  onto : Function.Surjective Q.mulVec
  short : (∏ i, rowLength (Q i)) ≤ (n : ℝ) ^ (7 * e) * height Q
  close : (∑ i, (v i - ((toReal Q)ᵀ *ᵥ θ) i) ^ 2) ≤ r ^ 2
  optimum : profile W v r = β
  cost : β = logb W (height Q) + 3 / 100 * (e : ℝ)

variable {θ : Fin e → ℝ}

theorem ShortModel.sizes (h : ShortModel Q θ n v W r β)
    (hn : 2 ≤ n) (hnN : n ≤ N) (hp : p ≤ n ^ 2)
    (hw : 1 < W) (hWN : W ≤ (2 : ℝ) ^ N) :
    (∀ j k, |(Q j k : ℝ)| ≤ labelSize N) ∧
    ∀ z, SmallLift Q z 2 → ∀ i, |z i| ≤ (labelSize N : ℤ) := by
  have he := rows_le_cols Q h.onto
  have hd := one_le_height h.onto
  have ht := profile_upper (v := v) (r := r) hw
  rw [h.optimum, h.cost] at ht
  have hpn : (p : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hp
  have hlog : logb W (height Q) ≤ ((n ^ 2 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) e, Nat.cast_nonneg (α := ℝ) p]
  have hd' := (logb_le_iff_le_rpow hw (zero_lt_one.trans_le hd)).mp hlog
  rw [rpow_natCast] at hd'
  have hw₀ := zero_lt_one.trans hw
  let T := (n : ℝ) ^ (7 * e) * height Q
  have ht0 : 0 ≤ T := mul_nonneg (by positivity) (zero_le_one.trans hd)
  have hh : 2 * ((p : ℝ) + 1) * T ≤ labelSize N :=
    label_size hn hnN hp he hd (hd'.trans (pow_le_pow_left₀ hw₀.le hWN _))
  have hr (i : Fin e) : 1 ≤ rowLength (Q i) := by
    apply one_le_rowLength
    intro hz
    exact (row_independent h.onto).ne_zero i (by rw [hz, realVec_zero])
  have hb (i k) : |(Q i k : ℝ)| ≤ T := by
    refine (entry_le_rowLength (Q i) k).trans (le_trans ?_ h.short)
    rw [← prod_erase_mul _ _ (mem_univ i)]
    exact le_mul_of_one_le_left (zero_le_one.trans (hr i)) (one_le_prod (fun j _ => hr j))
  refine ⟨fun i k => (hb i k).trans (le_trans ?_ hh), ?_⟩
  · exact le_mul_of_one_le_left ht0 (by linarith [Nat.cast_nonneg (α := ℝ) p])
  · intro z hz i
    have hh' := (hz.entry hb i).trans
      ((mul_le_mul_of_nonneg_right (by linarith : 2 * (p : ℝ) ≤ 2 * (p + 1)) ht0).trans hh)
    exact_mod_cast hh'

end SmoothedSDP.Lattice
