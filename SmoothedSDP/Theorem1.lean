import SmoothedSDP.RationalInput
import SmoothedSDP.YUnion

/-!
# Conditional reduction of Theorem 1 for bounded rational inputs

This module does not construct Turing machines. It assumes accuracy,
decision and time guarantees for the two routines. The mathematical
probability hypotheses that remain are collected in Lattice.Remaining.
-/

noncomputable section
namespace SmoothedSDP
open Sign Contact Lattice

/-- The thresholds depend only on the constants in the counting and
exact-cost bounds, and a sufficient grid exponent for the remaining tests. -/
structure Thresholds (B : ℝ) (K : ℕ) (sufficient : ℝ → ℝ) where
  ξ : ℝ
  m₀ : ℕ
  C₀ : ℝ
  C : ℝ
  pos : 0 < ξ
  small : ξ ≤ 1 / 1000
  tiny : (B + 2) * ξ ≤ 3 / 200
  large : 720 ≤ ξ * m₀
  width : 400 ≤ C₀
  enough : sufficient ξ ≤ C₀
  absorb : 2 * B ≤ C₀ * (3 / 400)
  cancel : max C₀ (2 * (K : ℝ) / (ξ / 720)) ≤ C

theorem thresholds_exist {B : ℝ} (hB : 163 ≤ B) (K : ℕ) (sufficient : ℝ → ℝ) :
    Nonempty (Thresholds B K sufficient) := by
  have h : 0 < B + 2 := by linarith
  let ξ := (3 / 200) / (B + 2)
  let L := max (sufficient ξ) (2 * B / (3 / 400))
  have hx : 0 < ξ := div_pos (by norm_num) h
  refine ⟨⟨ξ, ⌈720 / ξ⌉₊, max 400 L, max (max 400 L) (2 * K / (ξ / 720)), hx,
    (div_le_iff₀ h).mpr (by linarith), ?_, ?_, le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _), ?_, le_rfl⟩⟩
  · exact le_of_eq (mul_div_cancel₀ _ h.ne')
  · rw [mul_comm]
    exact (div_le_iff₀ hx).mp (Nat.le_ceil _)
  · exact (div_le_iff₀ (by norm_num : (0:ℝ) < 3/400)).mp
      ((le_max_right _ _).trans (le_max_right _ _))

theorem polynomial_envelope {N K m₀ L : ℕ} (hn : 2 ≤ N) :
    (2 + (2 * (N : ℝ)) ^ (K * m₀)) * (2 * (N : ℝ)) ^ L ≤
      (2 * (N : ℝ)) ^ (K * m₀ + L + 1) := by
  have hn' : 2 ≤ (N : ℝ) := by exact_mod_cast hn
  have h := one_le_pow₀ (by linarith : 1 ≤ 2 * (N : ℝ)) (n := K * m₀)
  rw [pow_succ, pow_add, mul_right_comm _ _ (2 * (N : ℝ))]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

variable {n m N ℓ K L : ℕ} [NeZero n] [NeZero m]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {B : ℝ} {sufficient : ℝ → ℝ}
variable (hA : ∀ i, (A i).IsHermitian) (h₀ : A₀.IsHermitian) (b : Fin m → ℝ)

def feasible (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (A₀ : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin m → ℝ) (dual : Bool) : Prop :=
  if dual then Dual A A₀ else Primal A b

/-- For inputs left after the preliminary checks. The cost functions
are charged against a common polynomial budget (2N)^L. The output
exponent depends on K, L and the fixed small-dimension cutoff only. -/
theorem conditional_theorem1 (t : Thresholds B K sufficient) (hB : 163 ≤ B) (dual : Bool)
    {approximation fast exactCost : Perturbation n m ℓ → ℝ}
    {answer : Perturbation n m ℓ → Prop}
    (hdim : m < n * (n + 1) / 2) (hnN : n ≤ N) (hmN : m ≤ N) (hℓ : ℓ ≤ N)
    (hbase : ∀ i j, BoundedRational N (A₀ i j))
    (hfixed : ∀ i j k, BoundedRational N (A i j k))
    (hb : ∀ i, BoundedRational N (b i))
    (hp : dual = false → b ≠ 0) (hd : dual = true → ¬ A₀.PosSemidef)
    (bits : t.C * Real.logb 2 n ≤ (ℓ : ℝ))
    (err : ∀ U, |approximation U - statistic hA h₀ b dual U| ≤ precision n N / 2)
    (correct : ∀ U, answer U ↔ feasible (perturbed A U) A₀ b dual)
    (hfast : ∀ U, fast U ≤ (2 * (N : ℝ)) ^ L)
    (hexact : ∀ U, exactCost U ≤ (2 * (n : ℝ)) ^ (K * m) * (2 * (N : ℝ)) ^ L)
    (tests : t.m₀ ≤ m → (n : ℝ) ^ t.C₀ ≤ (2 : ℝ) ^ ℓ →
      ∀ w : Contacts hA h₀ b dual N ℓ, Cross w →
        (∀ U, (if dual then (w U).u else (w U).t) = 0) → Remaining w t.ξ B) :
    (∀ U, (if m < t.m₀ then answer U else
      decision dual (approximation U) (precision n N) (answer U)) ↔
        feasible (perturbed A U) A₀ b dual) ∧
    mean (if m < t.m₀ then exactCost else signCost approximation fast exactCost (precision n N))
      ≤ (2 * (N : ℝ)) ^ (K * t.m₀ + L + 1) := by
  have hm₁ : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hn : 2 ≤ n := by
    by_contra! h
    have h' : n = 0 ∨ n = 1 := by omega
    rcases h' with rfl | rfl
    · norm_num at hdim
    · norm_num at hdim
      omega
  have hm : m ≤ n ^ 2 := by
    have h : n * (n + 1) ≤ 2 * n ^ 2 := by nlinarith
    omega
  constructor
  · intro U
    split
    · exact correct U
    · cases dual with
      | false => exact primal_decision (symmetric hA U) b (err U) (correct U)
      | true => exact dual_decision (symmetric hA U) h₀ (err U) (correct U)
  refine le_trans ?_ (polynomial_envelope (hn.trans hnN))
  have hlarge := t.width
  refine cost_from_contacts hA h₀ b dual hn hm hnN (by positivity) hB t.pos t.tiny t.large
    (by linarith) t.absorb t.cancel bits err hfast hexact (fun _ _ =>
      ContactData.of_rational hA h₀ b dual hnN hmN hℓ hbase hfixed hb hp hd) ?_
  intro hcut hgrid w hw hz
  have hw' : (n : ℝ) ^ 400 ≤ (2 : ℝ) ^ ℓ := by
    refine le_trans ?_ hgrid
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num; exact hlarge)
  exact (tests hcut hgrid w hw hz).rows hn hnN hm hw' hℓ
    (fun i j k => (hfixed i j k).abs_le) (by linarith)

end SmoothedSDP
