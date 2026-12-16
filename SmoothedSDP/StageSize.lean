import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Explicit stage sizes from the growth assumptions in Lemma 10
-/

namespace SmoothedSDP.Multi
open Asymptotics Filter

/-- The mesh argument only needs L ≤ n, which follows eventually from
the growth condition on the number of stages. -/
theorem eventually_levels_le {L : ℕ → ℕ}
    (hL : (fun n => (L n : ℝ)) =O[atTop] (fun n : ℕ => Real.log (Real.log (n : ℝ)))) :
    ∀ᶠ n in atTop, L n ≤ n := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ := Real.isLittleO_log_id_atTop.comp_tendsto hcast
  have h₂ := Real.isLittleO_log_id_atTop.comp_tendsto (Real.tendsto_log_atTop.comp hcast)
  have h := hL.trans_isLittleO (h₂.trans h₁)
  filter_upwards [h.bound zero_lt_one] with n hn
  simpa only [Function.comp_apply, id_eq, Real.norm_natCast, one_mul, Nat.cast_le] using hn

/-- A polynomial asymptotic bound with a fixed coefficient is absorbed
by increasing the exponent by one. -/
theorem eventually_polynomial {M : ℕ → ℕ} {c : ℕ}
    (hM : (fun n => (M n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ c)) :
    ∀ᶠ n in atTop, M n ≤ n ^ (c + 1) := by
  obtain ⟨a, ha⟩ := hM.bound
  obtain ⟨k, hk⟩ := exists_nat_gt a
  filter_upwards [ha, eventually_ge_atTop k] with n hn hnk
  have han : a ≤ (n : ℝ) := hk.le.trans (Nat.cast_le.mpr hnk)
  rw [Real.norm_natCast, norm_pow, Real.norm_natCast] at hn
  have h := hn.trans (mul_le_mul_of_nonneg_right han (pow_nonneg (Nat.cast_nonneg n) c))
  rw [mul_comm, ← pow_succ] at h
  exact_mod_cast h

/-- Allow one further ordinary inequality for the bounding ball.
The exponent increment is independent of the instance and of L. -/
theorem ordinary_size {J L N a c : ℕ} (hJ : 1 ≤ J) (hL : 1 ≤ L)
    (hN : N ≤ a * J * (1 + L) ^ c) : N + 1 ≤ J * (1 + L) ^ (a + c) := by
  have hbase : 2 ≤ 1 + L := by omega
  have ha : a + 1 ≤ (1 + L) ^ a :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hbase a)
  have hp : 1 ≤ J * (1 + L) ^ c := Nat.mul_pos hJ (Nat.pow_pos (by omega))
  rw [pow_add, ← mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left J ha))
  rw [Nat.mul_add, mul_one, Nat.add_mul, Nat.mul_comm J a]
  exact Nat.add_le_add hN hp



/-- The constant in the ordinary inequality count can be rounded up to
a single natural number, uniformly over the instances. -/
theorem eventually_ordinary {N J L : ℕ → ℕ} {c : ℕ}
    (hN : (fun n => (N n : ℝ)) =O[atTop] (fun n => (J n : ℝ) * (1 + L n) ^ c)) :
    ∃ a : ℕ, ∀ᶠ n in atTop, N n ≤ a * J n * (1 + L n) ^ c := by
  obtain ⟨u, hu⟩ := hN.bound
  obtain ⟨a, ha⟩ := exists_nat_gt u
  refine ⟨a, ?_⟩
  filter_upwards [hu] with n hn
  have h := hn.trans (mul_le_mul_of_nonneg_right ha.le (norm_nonneg _))
  rw [Real.norm_natCast, norm_mul, Real.norm_natCast, norm_pow, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _)), ← mul_assoc] at h
  exact_mod_cast h

/-- Convert the growth conditions into a single exponent b for the
bounds used in the finite-row theorem. C is the uniform constant bound
on the degree outside the distinguished variables. -/
theorem eventually_stage_size {J L M N D : ℕ → ℕ} {m k d : ℕ} (C : ℕ)
    (hj : ∀ᶠ n in atTop, 1 ≤ J n) (hl : ∀ᶠ n in atTop, 1 ≤ L n)
    (hL : (fun n => (L n : ℝ)) =O[atTop] (fun n : ℕ => Real.log (Real.log (n : ℝ))))
    (hM : (fun n => (M n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ m))
    (hN : (fun n => (N n : ℝ)) =O[atTop] (fun n => (J n : ℝ) * (1 + L n) ^ k))
    (hD : (fun n => (D n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ d)) :
    ∃ b : ℕ, 1 ≤ b ∧ C ≤ b ∧ ∀ᶠ n in atTop,
      L n ≤ n ∧ M n ≤ n ^ b ∧ N n + 1 ≤ J n * (1 + L n) ^ b ∧ D n ≤ n ^ b := by
  obtain ⟨a, ha⟩ := eventually_ordinary hN
  let b := C + m + d + a + k + 1
  refine ⟨b, by omega, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hj, hl, eventually_levels_le hL,
    eventually_polynomial hM, ha, eventually_polynomial hD] with n hn hj' hl' hL' hM' hN' hD'
  exact ⟨hL', hM'.trans (Nat.pow_le_pow_right hn (by omega)),
    (ordinary_size hj' hl' hN').trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))),
    hD'.trans (Nat.pow_le_pow_right hn (by omega))⟩

end SmoothedSDP.Multi

