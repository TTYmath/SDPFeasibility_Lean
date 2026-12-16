import SmoothedSDP.InputBounds
import Mathlib.Data.Rat.Lemmas

/-!
# Rational entry bounds for the contact construction

An entry is represented by an integer numerator and a positive natural
denominator, each of magnitude at most 2^N. The representation can be
unreduced. Multiplying denominators over the fixed matrix gives a single
integer scaling for the dual eigenvalue estimate.
-/

namespace SmoothedSDP
open Finset

variable {N n m ℓ : ℕ} {x : ℝ}

/-- A scalar whose numerator and denominator have the stated size bounds. -/
def BoundedRational (N : ℕ) (x : ℝ) : Prop :=
  ∃ (z : ℤ) (d : ℕ), 0 < d ∧ d ≤ 2 ^ N ∧ |z| ≤ (2 : ℤ) ^ N ∧ (d : ℝ) * x = z

/-- The reduced numerator and denominator suffice. -/
theorem BoundedRational.of_rat (q : ℚ) (hn : q.num.natAbs ≤ 2 ^ N) (hd : q.den ≤ 2 ^ N) :
    BoundedRational N (q : ℝ) := by
  refine ⟨q.num, q.den, q.den_pos, hd, ?_, ?_⟩
  · rw [← Int.natCast_natAbs]
    exact_mod_cast hn
  · rw [Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz)]

/-- Reduction to lowest terms does not increase either size bound. -/
theorem boundedRational_iff :
    BoundedRational N x ↔ ∃ q : ℚ, (q : ℝ) = x ∧ q.num.natAbs ≤ 2 ^ N ∧ q.den ≤ 2 ^ N := by
  constructor
  · rintro ⟨z, d, hd, hsize, hz, heq⟩
    refine ⟨Rat.divInt z d, ?_, ?_, ?_⟩
    · rw [Rat.cast_divInt, Int.cast_natCast, div_eq_iff (by positivity), mul_comm, heq]
    · by_cases h : z = 0
      · simp [h]
      have h' := Int.natAbs_le_of_dvd_ne_zero
        (Rat.num_dvd z (show (d : ℤ) ≠ 0 by positivity)) h
      refine h'.trans ?_
      rw [← Int.natCast_natAbs] at hz
      exact_mod_cast hz
    · exact (Nat.le_of_dvd hd (Int.natCast_dvd_natCast.mp (Rat.den_dvd z d))).trans hsize
  · rintro ⟨q, rfl, hn, hd⟩
    exact BoundedRational.of_rat q hn hd

theorem boundedRational_cast_iff (q : ℚ) :
    BoundedRational N (q : ℝ) ↔ q.num.natAbs ≤ 2 ^ N ∧ q.den ≤ 2 ^ N := by
  simp only [boundedRational_iff, Rat.cast_inj, exists_eq_left]

theorem BoundedRational.abs_le (h : BoundedRational N x) : |x| ≤ (2 : ℝ) ^ N := by
  obtain ⟨z, d, hd, _, hz, he⟩ := h
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  calc
    _ ≤ (d : ℝ) * |x| := le_mul_of_one_le_left (abs_nonneg _) hd'
    _ = |(z : ℝ)| := by rw [← he, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ d)]
    _ ≤ _ := by exact_mod_cast hz

/-- A finite family of bounded rationals has an explicit common
denominator bound, including for the empty family. -/
theorem BoundedRational.common_denominator {I : Type*} [Fintype I] {f : I → ℝ}
    (h : ∀ i, BoundedRational N (f i)) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ (N * Fintype.card I) ∧
      ∀ i, ∃ z : ℤ, (D : ℝ) * f i = z := by
  classical
  unfold BoundedRational at h
  choose z d hd hsize _ he using h
  refine ⟨∏ i, d i, prod_pos (fun i _ => hd i), ?_, ?_⟩
  · calc
      _ ≤ ∏ _ : I, 2 ^ N := prod_le_prod' (fun i _ => hsize i)
      _ = _ := by rw [prod_const, card_univ, pow_mul]
  · intro i
    obtain ⟨c, hc⟩ := dvd_prod_of_mem d (mem_univ i)
    refine ⟨(c : ℤ) * z i, ?_⟩
    rw [hc, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_comm (d i : ℝ), mul_assoc, he]

/-- The dual estimate can use the product of denominators of all n²
entries, without exploiting symmetry. -/
theorem BoundedRational.matrix_denominator {M : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, BoundedRational N (M i j)) (hn : n ≤ N) :
    ∃ D : ℝ, 0 < D ∧ D ≤ (2 : ℝ) ^ ((N + 2) ^ 3) ∧
      ∀ i j, ∃ z : ℤ, D * M i j = z := by
  obtain ⟨D, hd, hD, hZ⟩ := BoundedRational.common_denominator
    (f := fun a : Fin n × Fin n => M a.1 a.2) (fun _ => h _ _)
  rw [Fintype.card_prod, Fintype.card_fin] at hD
  have he : N * (n * n) ≤ (N + 2) ^ 3 := by
    calc
      _ ≤ (N + 2) * ((N + 2) * (N + 2)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = _ := by ring
  refine ⟨D, by positivity, ?_, fun i j => hZ (i,j)⟩
  exact_mod_cast hD.trans (Nat.pow_le_pow_right (by decide) he)

variable [NeZero n]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable (hA : ∀ i, (A i).IsHermitian) (h₀ : A₀.IsHermitian) (b : Fin m → ℝ)

/-- After the elementary feasibility checks, bounded rational inputs
satisfy the deterministic requirements for simultaneous contacts. -/
theorem ContactData.of_rational (dual : Bool) (hn : n ≤ N) (hm : m ≤ N) (hℓ : ℓ ≤ N)
    (hB : ∀ i j, BoundedRational N (A₀ i j))
    (hfixed : ∀ i j k, BoundedRational N (A i j k))
    (hb : ∀ i, BoundedRational N (b i))
    (hp : dual = false → b ≠ 0) (hd : dual = true → ¬ A₀.PosSemidef) :
    ContactData hA h₀ b dual N ℓ := by
  refine ContactData.of_denominators hA h₀ b dual hn hm hℓ
    (fun i j => (hB i j).abs_le) (fun i j k => (hfixed i j k).abs_le) ?_ ?_
  · intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hp h)
    obtain ⟨z, d, hd, hsize, _, heq⟩ := hb i
    refine ⟨i, d, z, by positivity, by exact_mod_cast hsize, ?_, heq⟩
    intro hz
    rw [hz, Int.cast_zero] at heq
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') hi) heq
  · exact fun h => ⟨hd h, BoundedRational.matrix_denominator hB hn⟩

end SmoothedSDP
