import SmoothedSDP.LinearRows

/-!
# The first row test near a fixed subspace of matrix coefficients

Use a basis of the subspace and one extra scalar for the right hand
side. The comparison direction may depend on the observed rows. Its
squared Euclidean distance bound suffices to apply the one-stage
profile estimate at precision A − 21.
-/

namespace SmoothedSDP.Multi

open Finset Module Lattice

variable {n N p e J H A : ℕ} {W β : ℝ}

/-- Parameterize both the subspace and the multiple of the fixed right
hand side with e + 1 real variables. -/
private theorem y_parameters (E : Submodule ℝ (Fin p → ℝ)) (he : finrank ℝ E = e)
    (b : Fin J → ℝ) :
    ∃ B : Matrix (Fin p) (Fin (e + 1)) ℝ, ∃ C : Matrix (Fin J) (Fin (e + 1)) ℝ,
      ∀ v ∈ E, ∀ u : ℝ, ∃ θ : Fin (e + 1) → ℝ, B.mulVec θ = v ∧ C.mulVec θ = u • b := by
  let f := (Module.finBasisOfFinrankEq ℝ E he).equivFun
  let T := LinearMap.funLeft ℝ ℝ (Fin.succ : Fin e → Fin (e + 1))
  let U : (Fin (e + 1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  refine ⟨LinearMap.toMatrix' (E.subtype.comp (f.symm.toLinearMap.comp T)),
    LinearMap.toMatrix' (U.smulRight b), ?_⟩
  intro v hv u
  let θ : Fin (e + 1) → ℝ := Fin.cases u (f ⟨v, hv⟩)
  refine ⟨θ, ?_, ?_⟩
  · have hT : T θ = f ⟨v, hv⟩ := by
      ext i
      simp only [T, θ, LinearMap.funLeft_apply, Fin.cases_succ]
    rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearMap.comp_apply, hT]
    exact congrArg Subtype.val (f.symm_apply_apply ⟨v, hv⟩)
  · rw [LinearMap.toMatrix'_mulVec]
    rfl

/-- The target probability lies in the range required for one stage. -/
private theorem y_rate (hn : 2 ≤ n) (hp : p ≤ n ^ 2) (hW : (n : ℝ) ^ 400 ≤ W)
    (hβ : 0 ≤ β) (hβ' : β ≤ 3 / 100 * (p : ℝ)) :
    (W ^ (n ^ 3))⁻¹ ≤ W ^ (-β - 4 / 100) ∧ W ^ (-β - 4 / 100) ≤ 1 / 2 := by
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by linarith only [hn₂]
  have hW₁ : 1 ≤ W := (one_le_pow₀ hn₁).trans hW
  have hW₀ : 0 < W := zero_lt_one.trans_le hW₁
  constructor
  · have hp' : (p : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hp
    rw [← Real.rpow_natCast, ← Real.rpow_neg hW₀.le, Nat.cast_pow]
    apply Real.rpow_le_rpow_of_exponent_le hW₁
    have hpw : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hn₁ (by decide)
    linarith only [hβ', hp', hpw, one_le_pow₀ (n := 2) hn₁]
  · rw [show -β - 4 / 100 = -(β + 4 / 100) by ring, Real.rpow_neg hW₀.le, one_div]
    apply inv_anti₀ (by norm_num)
    calc
      _ ≤ (n : ℝ) := hn₂
      _ ≤ ((n : ℝ) ^ 400) ^ (4 / 100 : ℝ) := by
        rw [← Real.rpow_natCast_mul (by positivity)]
        exact Real.self_le_rpow_of_one_le hn₁ (by norm_num)
      _ ≤ W ^ (4 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) hW (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hW₁ (le_add_of_nonneg_left hβ)

/-- The grid times the number of coordinates is bounded by the
precision base, even when the coordinate dimension is zero. -/
private theorem y_grid (hn : 2 ≤ n) (hnN : n ≤ N) (hp : p ≤ n ^ 2)
    (hWN : W ≤ (2 : ℝ) ^ N) (hH' : (H : ℝ) ≤ 2 * W) :
    (H : ℝ) * p ≤ precisionBase N := by
  have hR : 0 < precisionBase N := zero_lt_one.trans (precisionBase_gt_one N)
  by_cases hp₀ : p = 0
  · simpa [hp₀] using hR.le
  by_cases hH₀ : H = 0
  · simpa [hH₀] using hR.le
  have hH₁ : 1 ≤ (H : ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
  have hp₁ : 1 ≤ (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
  have hpow : (H : ℝ) ≤ (H : ℝ) ^ p := by
    simpa only [pow_one] using pow_le_pow_right₀ hH₁ (show 1 ≤ p by omega)
  rw [mul_comm]
  refine le_trans ?_ (interval_precision hn hnN hp hWN hH')
  have hmul : (p : ℝ) ≤ 2 * (p : ℝ) * (p.factorial : ℝ) :=
    (by linarith [Nat.cast_nonneg (α := ℝ) p] : (p : ℝ) ≤ 2 * p).trans
      (le_mul_of_one_le_right (by positivity) hp₁)
  exact mul_le_mul hmul hpow (by positivity) (by positivity)

/-- Passing from a projected direction to its nearby comparison direction
costs at most one precision unit beyond the test radius. -/
private theorem y_radius {R : ℝ} (hR : 5 ≤ R) (hA : 23 ≤ A)
    (hsize : (H : ℝ) * p ≤ R) {a v : Fin p → ℝ}
    (hdist : (∑ k, (a k - v k) ^ 2) ≤ ((R ^ A)⁻¹) ^ 2) :
    4 * (R ^ (A - 20))⁻¹ + (H : ℝ) * (∑ k, |a k - v k|) ≤ (R ^ (A - 21))⁻¹ := by
  have hR₁ : 1 ≤ R := by linarith only [hR]
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
  have hcancel (i : ℕ) (hi : 1 ≤ i) : R * (R ^ i)⁻¹ = (R ^ (i - 1))⁻¹ := by
    conv_lhs => rw [show i = i - 1 + 1 by omega, pow_succ, mul_inv_rev,
      ← mul_assoc, mul_inv_cancel₀ hR₀.ne', one_mul]
  have hsum : (∑ k, |a k - v k|) ≤ (p : ℝ) * (R ^ A)⁻¹ := by
    calc
      _ ≤ ∑ _ : Fin p, (R ^ A)⁻¹ := by
        apply sum_le_sum
        intro k _
        exact abs_le_of_sq_le_sq ((single_le_sum (f := fun i => (a i - v i) ^ 2)
          (fun _ _ => sq_nonneg _) (mem_univ k)).trans hdist) (by positivity)
      _ = _ := by simp
  have hsmall : (H : ℝ) * (∑ k, |a k - v k|) ≤ (R ^ (A - 20))⁻¹ := by
    calc
      _ ≤ (H : ℝ) * ((p : ℝ) * (R ^ A)⁻¹) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (H : ℝ) * p * (R ^ A)⁻¹ := (mul_assoc _ _ _).symm
      _ ≤ R * (R ^ A)⁻¹ := mul_le_mul_of_nonneg_right hsize (by positivity)
      _ = (R ^ (A - 1))⁻¹ := hcancel A (by omega)
      _ ≤ _ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hR₁ (by omega))
  calc
    _ ≤ 5 * (R ^ (A - 20))⁻¹ := by linarith only [hsmall]
    _ ≤ R * (R ^ (A - 20))⁻¹ := mul_le_mul_of_nonneg_right hR (by positivity)
    _ = _ := by rw [hcancel (A - 20) (by omega), show A - 20 - 1 = A - 21 by omega]

/-- The Y first test for a fixed e-dimensional subspace. The fitted
vector and the scalar on the right may both be chosen after observing
the rows. The event only needs the comparison profile at A − 22. -/
theorem y_first (E : Submodule ℝ (Fin p → ℝ)) (he : finrank ℝ E = e)
    (q : Fin J → Fin p → ℝ) (b : Fin J → ℝ)
    (hn : 2 ≤ n) (hnN : n ≤ N) (hp : p ≤ n ^ 2) (hJ : 1 ≤ J)
    (hW : (n : ℝ) ^ 400 ≤ W) (hWN : W ≤ (2 : ℝ) ^ N)
    (hH : W ^ (1 / 4 : ℝ) ≤ (H : ℝ)) (hH' : (H : ℝ) ≤ 2 * W)
    (hA : 23 ≤ A) (hβ : 0 ≤ β) (hβ' : β ≤ 3 / 100 * (p : ℝ)) :
    Grid.prob (fun x : Fin J → Fin p → Fin H => ∃ v₀ ∈ E, ∃ u : ℝ,
      (∀ j, |(∑ k, (q j k + (x j k).val) * v₀ k) - u * b j| ≤
        (precisionBase N ^ (A - 2))⁻¹) ∧
      ∃ a : Fin p → ℝ, 1 ≤ (∑ k, (a k) ^ 2) ∧
        (∑ k, (a k - v₀ k) ^ 2) ≤ ((precisionBase N ^ A)⁻¹) ^ 2 ∧
        β - 2 / 100 ≤ profile W a ((precisionBase N ^ (A - 22))⁻¹)) ≤
      Real.exp (31 * (J : ℝ)) * (W ^ (-β - 4 / 100)) ^ (J - (e + 1)) := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hW₁ : 1 ≤ W := (one_le_pow₀ hn₁).trans hW
  have hW' : (n : ℝ) ^ 200 ≤ W := (pow_le_pow_right₀ hn₁ (by decide : 200 ≤ 400)).trans hW
  have hR₁ := precisionBase_gt_one N
  have hR₀ := zero_lt_one.trans hR₁
  have hR : 5 ≤ precisionBase N := by
    have hN : 3 ≤ (N + 2) ^ 100 :=
      (by omega : 3 ≤ N + 2).trans (Nat.le_self_pow (by decide : 100 ≠ 0) _)
    exact (by norm_num : (5 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_right₀ (by norm_num) hN)
  have hsize := y_grid hn hnN hp hWN hH'
  have hρ : 0 < (precisionBase N ^ (A - 20))⁻¹ := inv_pos.mpr (pow_pos hR₀ _)
  have hrelax : (precisionBase N ^ (A - 2))⁻¹ ≤ (precisionBase N ^ (A - 20))⁻¹ :=
    inv_anti₀ (pow_pos hR₀ _) (pow_le_pow_right₀ hR₁.le (by omega))
  obtain ⟨hfloor, hhalf⟩ := y_rate hn hp hW hβ hβ'
  obtain ⟨B, C, hparam⟩ := y_parameters E he b
  refine (Grid.prob_mono ?_).trans
    (linear_profile_rows_unbounded B C q hn hnN hp hJ hW' hWN hH hH'
      (show 2 ≤ A - 21 by omega) hρ hfloor hhalf)
  rintro x ⟨v₀, hv₀, u, hres, a, ha, hdist, hprof⟩
  obtain ⟨θ, hB, hC⟩ := hparam v₀ hv₀ u
  refine ⟨θ, ?_, a, ha, ?_, ?_⟩
  · intro j
    rw [hB, hC, Pi.smul_apply, smul_eq_mul]
    exact (hres j).trans hrelax
  · rw [hB]
    exact y_radius hR hA hsize hdist
  · rw [show A - 21 - 1 = A - 22 by omega]
    exact Real.rpow_le_rpow_of_exponent_le hW₁ (by linarith only [hprof])

end SmoothedSDP.Multi
