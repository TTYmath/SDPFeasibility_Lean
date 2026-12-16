import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost selection and pairing the precisions

The statements are scalar. M denotes ξm, F denotes the cost of either
profile at any competing precision s, and β is the minimizing cost at A.
The profile construction and the short-interval lattice bound are separate
questions. The precision comparison here uses the actual eighth powers,
logarithms, and constants in the manuscript.
-/

noncomputable section
namespace SmoothedSDP.Scales

variable {n M β F A s u v m t : ℝ}

/-- The objective minimized in (choice). -/
def score (n M F s : ℝ) : ℝ := F ^ 8 * n ^ (F / M) / s

/-- The nonnegative eighth root. -/
def root8 (x : ℝ) := x ^ ((1 : ℝ) / 8)

lemma root8_pow {x : ℝ} (hx : 0 ≤ x) : root8 x ^ 8 = x := by
  unfold root8
  rw [← Real.rpow_mul_natCast hx, show ((1 : ℝ) / 8) * ((8 : ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one]

lemma root8_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ root8 x :=
  Real.rpow_nonneg hx _

lemma le_root8 {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : x ≤ root8 x :=
  Real.self_le_rpow_of_le_one hx hx' (by norm_num)

lemma root8_le_one {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : root8 x ≤ 1 := by
  simpa [root8] using Real.rpow_le_rpow hx hx' (show (0 : ℝ) ≤ 1 / 8 by norm_num)

/-- Equation (both), for every competing cost F at any precision s ≤ A.
Only the score comparison for this one competitor is needed. -/
theorem both (hn : 1 < n) (hM : 0 < M) (hβ : 0 < β) (hF : 0 < F)
    (hs : 0 < s) (hsA : s ≤ A)
    (hopt : score n M β A ≤ score n M F s) :
    β * root8 (s / A) ≤ F ∧ β - F ≤ M * Real.logb n (A / s) := by
  have hA := hs.trans_le hsA
  have hns : 0 < n := by linarith
  rcases le_total β F with hsmall | hlarge
  · have hr := root8_le_one (div_nonneg hs.le hA.le) ((div_le_one hA).mpr hsA)
    have hl := Real.logb_nonneg hn ((one_le_div hs).mpr hsA)
    exact ⟨(mul_le_of_le_one_right hβ.le hr).trans hsmall,
      (sub_nonpos.mpr hsmall).trans (mul_nonneg hM.le hl)⟩
  have hratio : (β / F) ^ 8 * n ^ ((β - F) / M) ≤ A / s := by
    rw [div_pow, sub_div, Real.rpow_sub hns, ← mul_div_mul_comm,
      div_le_div_iff₀ (by positivity) hs]
    unfold score at hopt
    rw [div_le_div_iff₀ hA hs] at hopt
    exact hopt.trans_eq (mul_comm _ _)
  have hr := Real.one_le_rpow hn.le (div_nonneg (sub_nonneg.mpr hlarge) hM.le)
  have hp : 1 ≤ (β / F) ^ 8 := one_le_pow₀ ((one_le_div hF).mpr hlarge)
  constructor
  · have hpow := (le_mul_of_one_le_right (by positivity : 0 ≤ (β / F) ^ 8) hr).trans hratio
    rw [div_pow, div_le_div_iff₀ (by positivity) hs] at hpow
    rw [← pow_le_pow_iff_left₀ (mul_nonneg hβ.le (root8_nonneg (by positivity))) hF.le
      (show (8 : ℕ) ≠ 0 by decide), mul_pow, root8_pow (by positivity),
      ← mul_div_assoc, div_le_iff₀ hA]
    exact hpow.trans_eq (mul_comm _ _)
  · have hlog := (Real.le_logb_iff_rpow_le hn (by positivity : 0 < A / s)).mpr
      ((le_mul_of_one_le_left (by positivity) hp).trans hratio)
    exact ((div_le_iff₀ hM).mp hlog).trans_eq (mul_comm _ _)

/-- Allow an additive loss of 41 in precision and a rounding error of
at most 100. This covers both s_i and A - s_i in (exponents). -/
theorem exponent_rounding (hA : 0 < A) (hβ : 0 ≤ β) (hu : 0 ≤ u)
    (hs : 41 ≤ s) (hround : |s - A * u| ≤ 100)
    (hsmall : β * root8 (150 / A) ≤ 1 / 1000)
    (hprofile : β * root8 ((s - 41) / A) ≤ F) :
    β * root8 u + 4 / 100 ≤ F + 6 / 100 := by
  have h₁ : u ≤ (s - 41) / A + 150 / A := by
    rw [← add_div, le_div_iff₀ hA]
    linarith [(abs_le.mp hround).1]
  have h₂ : root8 u ≤ root8 ((s - 41) / A) + root8 (150 / A) := by
    unfold root8
    refine (Real.rpow_le_rpow hu h₁ (by norm_num : (0 : ℝ) ≤ 1 / 8)).trans ?_
    exact Real.rpow_add_le_add_rpow (div_nonneg (sub_nonneg.mpr hs) hA.le)
      (by positivity) (by norm_num) (by norm_num)
  linarith [mul_le_mul_of_nonneg_left h₂ hβ]

/-- The small rounding loss follows already from n ≥ 3, β ≤ n² and A ≥ n¹⁰⁰. -/
theorem rounding_small (hn : 3 ≤ n) (hβ : 0 ≤ β) (hb : β ≤ n ^ 2)
    (hA : n ^ 100 ≤ A) : β * root8 (150 / A) ≤ 1 / 1000 := by
  have hn' : 0 < n := by linarith
  have hA' : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hscale : (1000 : ℝ) ^ 8 * 150 ≤ n ^ 84 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hn 84)
  rw [← pow_le_pow_iff_left₀ (mul_nonneg hβ (root8_nonneg (by positivity)))
      (by norm_num : (0 : ℝ) ≤ 1 / 1000) (show (8 : ℕ) ≠ 0 by decide),
    mul_pow, root8_pow (by positivity), ← mul_div_assoc, div_le_iff₀ hA']
  calc
    _ ≤ (n ^ 2) ^ 8 * 150 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hβ hb 8) (by norm_num)
    _ = (1 / 1000 : ℝ) ^ 8 * (n ^ 16 * (1000 ^ 8 * 150)) := by ring
    _ ≤ (1 / 1000 : ℝ) ^ 8 * (n ^ 16 * n ^ 84) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscale (by positivity)) (by norm_num)
    _ ≤ _ := by rw [← pow_add]; exact mul_le_mul_of_nonneg_left hA (by norm_num)

/-! ## The explicit reflected schedule from the appendix -/

/-- The number of successive square roots between the first positive
point and 1/4. -/
def depth (m : ℝ) : ℕ := ⌈Real.logb 2 (4 * Real.logb 2 m)⌉₊

/-- Left-half points indexed backwards from 1/4. -/
def left (k : ℕ) : ℝ := 1 / (4 : ℝ) ^ (2 ^ k : ℕ)

theorem left_succ (k : ℕ) : left (k + 1) = left k ^ 2 := by
  unfold left
  rw [pow_succ (2 : ℕ), pow_mul, one_div_pow]

theorem left_bounds (k : ℕ) : 0 < left k ∧ left k ≤ 1 / 4 := by
  induction k with
  | zero => norm_num [left]
  | succ k ih =>
    rw [left_succ]
    exact ⟨pow_pos ih.1 _, by nlinarith [ih.1, ih.2]⟩

/-- The shape of the schedule has no hidden asymptotic condition here. -/
theorem first_bounds (hm : 2 ≤ m) :
    1 / m ^ 16 ≤ left (depth m) ∧ left (depth m) ≤ 1 / m ^ 8 := by
  have hm' : 0 < m := by linarith
  have hlog : 1 ≤ Real.logb 2 m :=
    (Real.le_logb_iff_rpow_le (by norm_num) hm').mpr (by simpa using hm)
  have harg : 0 < 4 * Real.logb 2 m := by linarith
  have hceil : 0 ≤ Real.logb 2 (4 * Real.logb 2 m) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hlo : 4 * Real.logb 2 m ≤ (2 : ℝ) ^ depth m := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) harg).mp (Nat.le_ceil _)
  have hhi : (2 : ℝ) ^ depth m ≤ 8 * Real.logb 2 m := by
    rw [← Real.rpow_natCast]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.ceil_lt_add_one hceil).le).trans ?_
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_logb (by norm_num) (by norm_num) harg, Real.rpow_one]
    linarith
  have hfour : (4 : ℝ) ^ (2 ^ depth m : ℕ) =
      (2 : ℝ) ^ ((2 : ℝ) * (2 : ℝ) ^ depth m) := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two,
      show (2 : ℝ) ^ depth m = ((2 ^ depth m : ℕ) : ℝ) by norm_cast,
      Real.rpow_natCast]
    norm_num
  have hmPow (k : ℕ) :
      m ^ k = (2 : ℝ) ^ (Real.logb 2 m * (k : ℝ)) := by
    rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hm']
  unfold left
  rw [hfour]
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    rw [hmPow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  · apply one_div_le_one_div_of_le (by positivity)
    rw [hmPow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith

theorem endpoint_loss (hm : 2 ≤ m) (hβ : β ≤ m) :
    β * left (depth m) ≤ 1 / 100 := by
  have hm' : 0 < m := by linarith
  calc
    _ ≤ m * (1 / m ^ 8) :=
      mul_le_mul hβ (first_bounds hm).2 (left_bounds _).1.le hm'.le
    _ = 1 / m ^ 7 := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by norm_num)
      (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hm 7))

/-- For depth d the indices range from 0 through L = 2d+3. -/
def point (d i : ℕ) : ℝ :=
  if i = 0 then 0
  else if i ≤ d + 1 then left (d + 1 - i)
  else if i ≤ 2 * d + 2 then 1 - left (i - (d + 2))
  else 1

lemma point_zero (d : ℕ) : point d 0 = 0 := by simp [point]

lemma point_left {d i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ d + 1) :
    point d i = left (d + 1 - i) := by simp [point, show i ≠ 0 by omega, hi']

lemma point_right {d i : ℕ} (hi : d + 2 ≤ i) (hi' : i ≤ 2 * d + 2) :
    point d i = 1 - left (i - (d + 2)) := by
  simp [point, show i ≠ 0 by omega, show ¬i ≤ d + 1 by omega, hi']

lemma point_last (d : ℕ) : point d (2 * d + 3) = 1 := by
  simp [point, show ¬2 * d + 3 ≤ d + 1 by omega]

lemma le_root8_sq (ht : 0 ≤ t) (ht' : t ≤ 1) : t ≤ root8 (t ^ 2) := by
  rw [← pow_le_pow_iff_left₀ ht (root8_nonneg (sq_nonneg t))
      (show (8 : ℕ) ≠ 0 by decide), root8_pow (sq_nonneg t)]
  exact pow_le_pow_of_le_one ht ht' (by decide)

private lemma pair_left (k : ℕ) :
    1 ≤ root8 (left (k + 1)) + root8 (1 - left k) := by
  obtain ⟨h, h'⟩ := left_bounds k
  rw [left_succ]
  linarith [le_root8_sq h.le (by linarith),
    le_root8 (x := 1 - left k) (by linarith) (by linarith)]

/-- All adjacent points, including the middle and the endpoints.
At the two ends we allow the loss of the first positive mesh point. -/
theorem pair_bound {d i : ℕ} (hi : i < 2 * d + 3) :
    1 - left d ≤ root8 (point d i) + root8 (1 - point d (i + 1)) := by
  obtain ⟨hd, hd'⟩ := left_bounds d
  have hedge := le_root8 (x := 1 - left d) (by linarith) (by linarith)
  have hz := root8_nonneg (x := 0) le_rfl
  by_cases h0 : i = 0
  · subst i
    rw [point_zero, point_left (by omega) (by omega), show d + 1 - (0 + 1) = d by omega]
    linarith
  by_cases hend : i = 2 * d + 2
  · subst i
    rw [point_right (by omega) (by omega), show 2 * d + 2 - (d + 2) = d by omega,
      point_last, sub_self]
    linarith
  refine (sub_le_self 1 hd.le).trans ?_
  by_cases hl : i ≤ d
  · rw [point_left (by omega) (by omega), point_left (by omega) (by omega),
      show d + 1 - i = d + 1 - (i + 1) + 1 by omega]
    exact pair_left _
  by_cases hmid : i = d + 1
  · subst i
    rw [point_left (by omega) (by omega), point_right (by omega) (by omega),
      Nat.sub_self, Nat.sub_self, sub_sub_cancel]
    have hhalf := le_root8_sq (t := 1 / 2) (by norm_num) (by norm_num)
    rw [show left 0 = (1 / 2 : ℝ) ^ 2 by norm_num [left]]
    linarith
  · rw [point_right (by omega) (by omega), point_right (by omega) (by omega),
      sub_sub_cancel, add_comm (root8 _),
      show i + 1 - (d + 2) = i - (d + 2) + 1 by omega]
    exact pair_left _

/-- As in (pay), set the first forward exponent to zero. -/
def phi (β : ℝ) (d i : ℕ) : ℝ :=
  if i = 0 then 0 else β * root8 (point d i) + 4 / 100

def psi (β : ℝ) (d i : ℕ) : ℝ :=
  β * root8 (1 - point d i) + 4 / 100

/-- The last forward exponent in (pay). -/
theorem pay_last (β : ℝ) (d : ℕ) : β + 3 / 100 ≤ phi β d (2 * d + 3) := by
  simp only [phi, show 2 * d + 3 ≠ 0 by omega, ↓reduceIte, point_last, root8,
    Real.one_rpow, mul_one]
  linarith

/-- Equations (pay) and (extrapay) at every neighboring pair of precisions
in the explicit logarithmic-depth mesh. -/
theorem pay_and_extrapay (hm : 2 ≤ m) (hβ : 0 ≤ β) (hb : β ≤ m)
    {i : ℕ} (hi : i < 2 * depth m + 3) :
    β + 3 / 100 ≤ phi β (depth m) i + psi β (depth m) (i + 1) ∧
    β * (1 - root8 (point (depth m) i)) + 3 / 100 ≤ psi β (depth m) (i + 1) := by
  have hφ : β * root8 (point (depth m) i) ≤ phi β (depth m) i := by
    by_cases h : i = 0
    · subst i
      simp [point_zero, phi, root8]
    · rw [phi, if_neg h]
      linarith
  have hstep := mul_le_mul_of_nonneg_left (pair_bound hi) hβ
  have hloss := endpoint_loss hm hb
  unfold psi
  constructor <;> linarith

/-! ## Spacing of the rounded precisions -/

private lemma left_gap {k d : ℕ} (hk : k < d) : left d ≤ left k - left (k + 1) := by
  have hmono : Antitone left := by
    apply antitone_nat_of_succ_le
    intro r
    rw [left_succ]
    obtain ⟨h, h'⟩ := left_bounds r
    nlinarith
  apply (hmono (show k + 1 ≤ d from hk)).trans
  rw [left_succ]
  obtain ⟨h, h'⟩ := left_bounds k
  nlinarith

/-- The smallest mesh width is the width of the first interval. -/
theorem point_gap {d i : ℕ} (hi : i < 2 * d + 3) :
    left d ≤ point d (i + 1) - point d i := by
  by_cases h0 : i = 0
  · subst i
    rw [point_zero, point_left (by omega) (by omega), show d + 1 - (0 + 1) = d by omega,
      sub_zero]
  by_cases hend : i = 2 * d + 2
  · subst i
    rw [point_right (i := 2 * d + 2) (by omega) (by omega), show 2 * d + 2 - (d + 2) = d by omega,
      point_last, sub_sub_cancel]
  by_cases hl : i ≤ d
  · rw [point_left (by omega) (by omega), point_left (by omega) (by omega),
      show d + 1 - i = d + 1 - (i + 1) + 1 by omega]
    exact left_gap (by omega)
  by_cases hmid : i = d + 1
  · subst i
    rw [point_left (i := d + 1) (by omega) (by omega), point_right (by omega) (by omega),
      Nat.sub_self, Nat.sub_self, show left 0 = 1 / 4 by norm_num [left]]
    linarith [(left_bounds d).2]
  · rw [point_right (by omega) (by omega), point_right (by omega) (by omega),
      show i + 1 - (d + 2) = i - (d + 2) + 1 by omega]
    linarith [left_gap (k := i - (d + 2)) (d := d) (by omega)]

/-- Equation (stages). We keep the values real for comparison with A.
For integral A these are precisely the integer precisions of the draft. -/
def stage (A : ℝ) (d i : ℕ) : ℝ :=
  if i = 2 * d + 3 then A - 100 else (⌊A * point d i⌋ : ℤ)

theorem stage_bounds (A : ℝ) (d i : ℕ) :
    A * point d i - 100 ≤ stage A d i ∧ stage A d i ≤ A * point d i := by
  by_cases h : i = 2 * d + 3
  · subst i
    rw [stage, if_pos rfl, point_last, mul_one]
    constructor <;> linarith
  · rw [stage, if_neg h]
    exact ⟨by linarith [Int.sub_one_lt_floor (A * point d i)], Int.floor_le _⟩

/-- The error bound used in `exponent_rounding`. -/
theorem stage_rounding (A : ℝ) (d i : ℕ) :
    |stage A d i - A * point d i| ≤ 100 := by
  obtain ⟨h₁, h₂⟩ := stage_bounds A d i
  apply abs_le.mpr
  constructor <;> linarith

/-- The gaps between the actual rounded precision levels exceed n¹⁰. -/
theorem stage_gap (hn : 2 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hA : n ^ 100 ≤ A)
    {i : ℕ} (hi : i < 2 * depth m + 3) :
    n ^ 10 < stage A (depth m) (i + 1) - stage A (depth m) i := by
  have hn' : 0 < n := by linarith
  have hm' : 0 < m := by linarith
  have hA' : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hscale : n ^ 68 ≤ A * left (depth m) := by
    calc
      _ = n ^ 100 * (1 / (n ^ 2) ^ 16) := by field_simp
      _ ≤ A * (1 / m ^ 16) := mul_le_mul hA
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hm'.le hmn 16))
        (by positivity) hA'.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (first_bounds hm).1 hA'.le
  have hratio : 102 ≤ n ^ 58 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hn 58)
  have hlarge : n ^ 10 + 100 < n ^ 68 := by
    have h := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ n ^ 10)
    rw [← pow_add, show (10 + 58 : ℕ) = 68 by decide] at h
    linarith [one_le_pow₀ (n := 10) (by linarith : 1 ≤ n)]
  have hgap := mul_le_mul_of_nonneg_left (point_gap hi) hA'.le
  linarith [(stage_bounds A (depth m) (i + 1)).1, (stage_bounds A (depth m) i).2]

end SmoothedSDP.Scales
