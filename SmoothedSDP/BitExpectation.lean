import SmoothedSDP.QuickCheck

/-!
# Expected bit charges with an additional short-encoding event

One precision request suffices even if the algorithm only knows the
realized length. The possible extra fallback on short encodings is
charged separately. The two exceptional events can overlap.
-/
noncomputable section
namespace SmoothedSDP
open Finset Binary

theorem mean_two_events {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (T : Ω → ℕ) (S E : Finset Ω) {P Q : ℝ} (hq : 0 ≤ Q)
    (hall : ∀ u, (T u : ℝ) ≤ P + Q)
    (hgood : ∀ u, u ∉ S → u ∉ E → (T u : ℝ) ≤ P) :
    mean (fun u => (T u : ℝ)) ≤ P + (prob S + prob E) * Q := by
  classical
  have hΩ : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp (u) : (T u : ℝ) ≤ P + (if u ∈ S then Q else 0) + (if u ∈ E then Q else 0) := by
    split_ifs with hs he he
    · exact (hall u).trans (le_add_of_nonneg_right hq)
    · simpa only [add_zero] using hall u
    · simpa only [add_zero] using hall u
    · simpa only [add_zero] using hgood u hs he
  unfold mean prob
  apply (div_le_iff₀ hΩ).mpr
  refine (sum_le_sum (s := univ) (fun u _ => hp u)).trans ?_
  simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const,card_univ,nsmul_eq_mul]
  apply le_of_eq
  field_simp
  ring

variable {n m ℓ K L : ℕ}

def gridExponent (K : ℕ) : ℝ := 100000000 + 20000000000 * (K : ℝ)

/-- Any actual costs bounded by P outside the two events and P+Q
everywhere obey this estimate. -/
theorem mean_from_tail [NeZero m] (T : Perturbation n m ℓ → ℕ)
    (S E : Finset (Perturbation n m ℓ)) {N : ℕ}
    (hn : 2 ≤ n) (hnN : n ≤ N)
    (bits : gridExponent K * Real.logb 2 n ≤ (ℓ : ℝ))
    (hall : ∀ U, T U ≤ (2 * N) ^ L + (2 * n) ^ (K * m) * (2 * N) ^ L)
    (hgood : ∀ U, U ∉ S → U ∉ E → T U ≤ (2 * N) ^ L)
    (hshort : prob S ≤ ((2 : ℝ) ^ ℓ) ^ (-(m : ℝ)))
    (htail : 10000000000 ≤ m → (n : ℝ) ^ (100000000 : ℝ) ≤ (2 : ℝ) ^ ℓ →
       prob E ≤ ((2 : ℝ) ^ ℓ) ^ (-((1 / 10000000000 : ℝ) * m))) :
    mean (fun U => (T U : ℝ)) ≤ (2 * (N : ℝ)) ^ (K * 10000000000 + L + 1) := by
  letI : NeZero (2 ^ ℓ : ℕ) := ⟨by positivity⟩
  let P := (2 * (N : ℝ)) ^ L
  let H := (2 * (n : ℝ)) ^ (K * m)
  let W := (2 : ℝ) ^ ℓ
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hN' : 2 ≤ (N : ℝ) := by exact_mod_cast hn.trans hnN
  have hp : 0 ≤ P := by unfold P; positivity
  have hh : 0 ≤ H := by unfold H; positivity
  have hm (U) : (T U : ℝ) ≤ P + H * P := by unfold H P; exact_mod_cast hall U
  refine le_trans ?_ (polynomial_envelope (hn.trans hnN))
  by_cases hcut : 10000000000 ≤ m
  · have hw := grid_width (by linarith : 0 < (n : ℝ)) bits
    have hg : (n : ℝ) ^ (100000000 : ℝ) ≤ W := by
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (n : ℝ))
        (show 100000000 ≤ gridExponent K by
          unfold gridExponent
          exact le_add_of_nonneg_right (by positivity))).trans hw
    have ht := htail hcut hg
    have hs := hshort.trans (Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ one_le_two) (show -(m : ℝ) ≤ -(1 / 10000000000 * (m : ℝ)) by
        linarith [Nat.cast_nonneg (α := ℝ) m]))
    have hc : W ^ (-((1 / 10000000000 : ℝ) * m)) * H ≤ 1 :=
      cancel_exact_factor hn' (by norm_num) (by unfold gridExponent; linarith) hw
    have hc' : (prob S + prob E) * H ≤ 2 := by
      rw [add_mul]
      linarith only [(mul_le_mul_of_nonneg_right hs hh).trans hc,
        (mul_le_mul_of_nonneg_right ht hh).trans hc]
    refine (mean_two_events T S E (mul_nonneg hh hp) hm
      (fun u hs he => by unfold P; exact_mod_cast hgood u hs he)).trans ?_
    rw [← mul_assoc]
    have h1 := one_le_pow₀ (by linarith : 1 ≤ 2 * (N : ℝ)) (n := K * 10000000000)
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hc',h1]) hp
  · apply mean_le_of_le
    intro U
    have hH : H ≤ (2 * (N : ℝ)) ^ (K * 10000000000) := by
      have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
      exact (pow_le_pow_left₀ (by positivity) (by linarith : 2 * (n:ℝ) ≤ 2 * N) _).trans
        (pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left K (by omega)))
    refine (hm U).trans ?_
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hH]) hp

end SmoothedSDP
