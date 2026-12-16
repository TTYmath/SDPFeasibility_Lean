import SmoothedSDP.Scales
import SmoothedSDP.Lemma9

/-!
# Joint selection of a direction and a precision

The two profiles can be in different ambient dimensions. Minimizing
the score on both finite precision ranges gives the two coarser-scale
estimates for either direction. For the lower bound on the selected
precision, the explicit constants suffice already when n ≥ 2.
-/

namespace SmoothedSDP.Scales

/-- The numerical comparison in (choice-size). M represents ξm, and F
is one competing final cost strictly below M. -/
theorem choice_size {n M β A F : ℝ} (hn : 2 ≤ n) (hM : 0 < M) (hM' : M ≤ n ^ 2)
    (hβ : 3 / 100 ≤ β) (hF : 0 < F) (hFM : F < M) (hA : 0 < A) (hAT : A ≤ n ^ 160)
    (hopt : score n M β A ≤ score n M F (n ^ 160)) :
    β < M ∧ n ^ 100 ≤ n ^ 160 / n * ((3 / 100) / M) ^ 8 ∧
      n ^ 160 / n * ((3 / 100) / M) ^ 8 ≤ A := by
  have hn₁ : 1 < n := lt_of_lt_of_le (by norm_num) hn
  have hn₀ : 0 < n := zero_lt_one.trans hn₁
  have hβ₀ : 0 < β := lt_of_lt_of_le (by norm_num) hβ
  have hFn : n ^ (F / M) ≤ n := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn₁.le
      ((div_le_one hM).mpr hFM.le)
  have hFM' : F ^ 8 * n ^ (F / M) < M ^ 8 * n :=
    mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
      (pow_lt_pow_left₀ hFM hF.le (by decide)) hFn (by positivity) (by positivity)
  unfold score at hopt
  rw [div_le_div_iff₀ hA (by positivity)] at hopt
  have hlt := hopt.trans_lt (mul_lt_mul_of_pos_right hFM' hA)
  have he : n ^ 160 / n * ((3 / 100) / M) ^ 8 = (3 / 100) ^ 8 * n ^ 160 / (M ^ 8 * n) := by
    rw [div_pow, div_mul_div_comm, mul_comm (n ^ 160), mul_comm n]
  rw [he, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    have hnβ : n ≤ n ^ (β / M) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn₁.le
        ((one_le_div hM).mpr h)
    exact hlt.not_ge (mul_le_mul
      (mul_le_mul (pow_le_pow_left₀ hM.le h 8) hnβ hn₀.le (by positivity))
      hAT hA.le (by positivity))
  · have h43 : 1 ≤ (3 / 100 : ℝ) ^ 8 * n ^ 43 :=
      (show 1 ≤ (3 / 100 : ℝ) ^ 8 * 2 ^ 43 by norm_num).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hn _) (by norm_num))
    calc
      _ ≤ n ^ 100 * ((n ^ 2) ^ 8 * n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM.le hM' _) hn₀.le) (by positivity)
      _ = 1 * n ^ 117 := by ring
      _ ≤ ((3 / 100) ^ 8 * n ^ 43) * n ^ 117 :=
        mul_le_mul_of_nonneg_right h43 (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ β ^ 8 * n ^ (β / M) * n ^ 160 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (pow_le_pow_left₀ (by norm_num) hβ 8).trans
          (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hn₁.le (by positivity)))
      _ ≤ _ := hlt.le.trans_eq (mul_comm _ _)

end SmoothedSDP.Scales

namespace SmoothedSDP.Lattice

open Scales

variable {n m N : ℕ} {ξ W : ℝ} {p : Bool → ℕ}

/-- The positive precisions exclude the zero subspace for either direction. -/
private theorem profile_radius_lt {d : ℕ} {v : Fin d → ℝ}
    (hv : 1 ≤ ∑ i, (v i) ^ 2) {s : ℕ} (hs : 1 ≤ s) :
    ((precisionBase N ^ s)⁻¹) ^ 2 < ∑ i, (v i) ^ 2 := by
  have ht := one_lt_pow₀ (precisionBase_gt_one N) (show s ≠ 0 by omega)
  exact (pow_lt_one₀ (inv_nonneg.mpr (zero_le_one.trans ht.le))
    (inv_lt_one_of_one_lt₀ ht) (by decide : (2 : ℕ) ≠ 0)).trans_le hv

/-- Equations (choice), (choice-size) and (both). The row matrix Q
attains the chosen profile and represents the integer lattice in the
approximating subspace. Both profile estimates hold up to precision A. -/
theorem pair_choice (v : ∀ k : Bool, Fin (p k) → ℝ)
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n ^ 2) (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (hW : 1 < W) (hv : ∀ k, 1 ≤ ∑ i, (v k i) ^ 2)
    (hlow : ∃ k, profile W (v k) ((precisionBase N ^ (n ^ 160))⁻¹) < ξ * m) :
    ∃ (k : Bool) (A e : ℕ) (Q : Matrix (Fin e) (Fin (p k)) ℤ),
      let β := profile W (v k) ((precisionBase N ^ A)⁻¹)
      Admissible Q (v k) ((precisionBase N ^ A)⁻¹) ∧
      β = Real.logb W (height Q) + 3 / 100 * (e : ℝ) ∧
      1 ≤ e ∧ 3 / 100 * (e : ℝ) ≤ β ∧ β < ξ * m ∧
      n ^ 100 ≤ A ∧ A ≤ n ^ 160 ∧
      (n : ℝ) ^ 160 / n * ((3 / 100) / (ξ * m)) ^ 8 ≤ A ∧
      (∀ l s, 1 ≤ s → s ≤ n ^ 160 →
        score n (ξ * m) β A ≤ score n (ξ * m) (profile W (v l) ((precisionBase N ^ s)⁻¹)) s) ∧
      (∀ l s, 1 ≤ s → s ≤ A →
        let F := profile W (v l) ((precisionBase N ^ s)⁻¹)
        β * root8 (s / (A : ℝ)) ≤ F ∧ β - F ≤ ξ * m * Real.logb n (A / (s : ℝ))) := by
  let F := fun (k : Bool) (s : ℕ) => profile W (v k) ((precisionBase N ^ s)⁻¹)
  have hF (k) (s : ℕ) (hs : 1 ≤ s) : 3 / 100 ≤ F k s :=
    profile_lower hW (profile_radius_lt (hv k) hs)
  have hpos (k) (s : ℕ) (hs : 1 ≤ s) : 0 < F k s :=
    lt_of_lt_of_le (by norm_num) (hF k s hs)
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hM : 0 < ξ * (m : ℝ) := by positivity
  have hM' : ξ * (m : ℝ) ≤ (n : ℝ) ^ 2 :=
    (mul_le_of_le_one_left (by positivity) hξ').trans (by exact_mod_cast hmn)
  have hT : 1 ≤ n ^ 160 := one_le_pow₀ (by omega)
  let I := Bool × ↥(Finset.Icc 1 (n ^ 160))
  letI : Nonempty I := ⟨false, 1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  obtain ⟨⟨k, A, hA⟩, hmin⟩ := Finite.exists_min (fun a : I =>
    score n (ξ * m) (F a.1 a.2.val) a.2.val)
  obtain ⟨hA₁, hAT⟩ := Finset.mem_Icc.mp hA
  have hopt (l : Bool) (s : ℕ) (hs : 1 ≤ s) (hs' : s ≤ n ^ 160) :
      score n (ξ * m) (F k A) A ≤ score n (ξ * m) (F l s) s :=
    hmin ⟨l, s, Finset.mem_Icc.mpr ⟨hs, hs'⟩⟩
  obtain ⟨l, hl⟩ := hlow
  have hopt' := hopt l _ hT le_rfl
  rw [Nat.cast_pow] at hopt'
  obtain ⟨hβ, hsize, hbound⟩ := choice_size hn' hM hM' (hF k A hA₁)
    (hpos l _ hT) hl (by exact_mod_cast hA₁) (by exact_mod_cast hAT) hopt'
  obtain ⟨e, Q, hQ, heq⟩ :=
    profile_attained (v := v k) (r := (precisionBase N ^ A)⁻¹) hW
  have he := hQ.dim_pos (profile_radius_lt (hv k) hA₁)
  refine ⟨k, A, e, Q, hQ, heq, he, ?_, hβ, ?_, hAT, hbound, hopt, ?_⟩
  · exact (le_add_of_nonneg_left (Real.logb_nonneg hW (one_le_height hQ.1))).trans_eq heq.symm
  · exact_mod_cast hsize.trans hbound
  · intro w s hs hs'
    exact both (by linarith : 1 < (n : ℝ)) hM (hpos k A hA₁) (hpos w s hs)
      (by exact_mod_cast hs) (by exact_mod_cast hs') (hopt w s hs (hs'.trans hAT))

end SmoothedSDP.Lattice
