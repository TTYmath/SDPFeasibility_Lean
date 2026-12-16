import SmoothedSDP.EllipsoidRound

/-! Accuracy and encoding bounds for the dyadic operations. -/
namespace SmoothedSDP.Ellipsoid

theorem scale_pos {q : ℚ} (_h : 0 < q) : 0 < scale q := by
  unfold scale
  positivity

private theorem half_size {n : ℕ} (hn : 0 < n) :
    ((2 : ℚ) ^ (n.size / 2)) ^ 2 ≤ 2 * n ∧
    (n : ℚ) ≤ 2 * ((2 : ℚ) ^ (n.size / 2)) ^ 2 := by
  have hs := Nat.size_pos.mpr hn
  have hl : 2 ^ n.size ≤ 2 * n := by
    calc
      2 ^ n.size = 2 * 2 ^ (n.size - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hs]
      _ ≤ 2 * n := Nat.mul_le_mul_left _ (Nat.lt_size.mp (by omega))
  have h₁ : (2 ^ (n.size / 2)) ^ 2 ≤ 2 * n := by
    rw [← pow_mul]
    exact le_trans (Nat.pow_le_pow_right (by decide) (by omega : n.size / 2 * 2 ≤ n.size)) hl
  have h₂ : n ≤ 2 * (2 ^ (n.size / 2)) ^ 2 := by
    rw [← pow_mul, ← pow_succ']
    exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

theorem scale_bound {q : ℚ} (h : 0 < q) :
    1 / 16 ≤ (scale q) ^ 2 * q ∧ (scale q) ^ 2 * q ≤ 1 := by
  let a := q.num.natAbs
  let b := q.den
  have ha : 0 < a := by have := Rat.num_pos.mpr h; unfold a; omega
  have hb : 0 < b := q.den_pos
  have he : (a : ℚ) / b = q := by
    have hn : (a : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr h).le
    have hq : (a : ℚ) = (q.num : ℚ) := by exact_mod_cast hn
    rw [hq]
    exact q.num_div_den
  let u := (2 : ℚ) ^ (a.size / 2)
  let v := (2 : ℚ) ^ (b.size / 2)
  have hu : 0 < u := by unfold u; positivity
  have hw : (scale q) ^ 2 * q = (v ^ 2 * a) / ((2 * u) ^ 2 * b) := by
    rw [← div_mul_div_comm, he, ← div_pow]
    rfl
  obtain ⟨ha₁,ha₂⟩ := half_size ha
  obtain ⟨hb₁,hb₂⟩ := half_size hb
  have hlo : u ^ 2 * b ≤ (2 * a : ℚ) * (2 * v ^ 2) :=
    mul_le_mul ha₁ hb₂ (by positivity) (by positivity)
  have hhi : v ^ 2 * a ≤ (2 * b : ℚ) * (2 * u ^ 2) :=
    mul_le_mul hb₁ ha₂ (by positivity) (by positivity)
  have hd : 0 < (2 * u) ^ 2 * (b : ℚ) := by positivity
  rw [hw, le_div_iff₀ hd, div_le_iff₀ hd]
  constructor <;> nlinarith only [hlo,hhi]

private theorem trunc_error (q : ℚ) : |(trunc q : ℚ) - q| ≤ 1 := by
  have h₁ : (((q.num.natAbs / q.den : ℕ) : ℤ) * q.den) ≤ (q.num.natAbs : ℤ) := by
    exact_mod_cast Nat.div_mul_le_self q.num.natAbs q.den
  have h₂ : (q.num.natAbs : ℤ) < ((q.num.natAbs / q.den : ℕ) : ℤ) * q.den + q.den := by
    exact_mod_cast Nat.lt_div_mul_add (a := q.num.natAbs) q.den_pos
  have hz : |trunc q * q.den - q.num| ≤ (q.den : ℤ) := by
    rw [abs_le]
    unfold trunc
    split
    · rw [neg_mul]; omega
    · omega
  have hd : 0 < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hw : |(trunc q : ℚ) * q.den - q.num| ≤ (q.den : ℚ) := by exact_mod_cast hz
  calc
    _ = |((trunc q : ℚ) * q.den - q.num) / q.den| := by
      rw [sub_div, q.num_div_den, mul_div_cancel_right₀ _ hd.ne']
    _ ≤ 1 := by rwa [abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]

theorem round_error (p : ℕ) (q : ℚ) : |round p q - q| ≤ ((2 : ℚ) ^ p)⁻¹ := by
  have hd : 0 < (2 : ℚ) ^ p := by positivity
  calc
    _ = |((trunc (q * 2 ^ p) : ℚ) - q * 2 ^ p) / 2 ^ p| := by
      rw [round, sub_div, mul_div_cancel_right₀ _ hd.ne']
    _ ≤ _ := by
      rw [abs_div, abs_of_pos hd, ← one_div]
      exact div_le_div_of_nonneg_right (trunc_error _) hd.le

theorem round_size {p b : ℕ} {q : ℚ} (h : |round p q| ≤ (2 : ℚ) ^ b) :
    ratBinarySize (round p q) ≤ 16 * (p + b + 1) := by
  let z := trunc (q * 2 ^ p)
  have he : (2 : ℚ) ^ p * round p q = (z : ℚ) := by
    rw [round, mul_div_cancel₀ _ (by positivity)]
  have hz : |(z : ℚ)| ≤ 2 ^ (p + b) := by
    rw [← he, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℚ) ^ p), pow_add]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hb : BoundedRational (p + b) (round p q : ℝ) := by
    refine ⟨z,2 ^ p, by positivity, Nat.pow_le_pow_right (by decide) (by omega),
      by exact_mod_cast hz, ?_⟩
    have hr := congrArg (Rat.cast : ℚ → ℝ) he
    push_cast at hr ⊢
    exact hr
  have := hb.bits
  omega

end SmoothedSDP.Ellipsoid
