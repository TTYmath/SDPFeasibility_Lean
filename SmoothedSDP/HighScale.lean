import SmoothedSDP.HighHit
import Mathlib.Data.Fintype.Pigeonhole

/-!
# The least scale meeting either projected lattice

A collision of fractional parts in the same small cube gives a single
positive denominator for all coordinates. Projecting the integer vector
does not increase the approximation error. The first side alone gives
a uniform upper bound on the least successful denominator on either side.
-/

noncomputable section
namespace SmoothedSDP.Translation
open Finset Real Lattice

variable {m d B : ℕ} {H : ℝ}

private def bin (hB : 0 < B) (x : ℝ) : Fin B :=
  ⟨⌊Int.fract x * (B : ℝ)⌋₊, by
    have h : 0 < (B : ℝ) := by exact_mod_cast hB
    rw [Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) h.le)]
    exact mul_lt_of_lt_one_left h (Int.fract_lt_one _)⟩

private theorem same_bin {hB : 0 < B} {x y : ℝ} (h : bin hB x = bin hB y) :
    |x - y - ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ)| ≤ (B : ℝ)⁻¹ := by
  have hb : 0 < (B : ℝ) := by exact_mod_cast hB
  have hlo (z : ℝ) : ((bin hB z).val : ℝ) ≤ Int.fract z * B :=
    Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hb.le)
  have hhi (z : ℝ) : Int.fract z * B < ((bin hB z).val : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hx := hlo x
  have hx' := hhi x
  rw [h] at hx hx'
  rw [Int.cast_sub, show x - y - (⌊x⌋ - ⌊y⌋ : ℝ) = Int.fract x - Int.fract y by
    unfold Int.fract; ring, ← one_div, le_div_iff₀ hb, ← abs_of_pos hb, ← abs_mul,
    sub_mul]
  exact abs_le.mpr ⟨by linarith only [hx, hhi y], by linarith only [hx', hlo y]⟩

/-- Dirichlet's simultaneous approximation, with Euclidean error and
an explicit denominator bound for a partition into B bins per coordinate. -/
theorem simultaneous_approx (a : E m) (hB : 0 < B) :
    ∃ q : ℕ, 0 < q ∧ q ≤ B ^ m ∧ ∃ z : Fin m → ℤ,
      ‖(q : ℝ) • a - WithLp.toLp 2 (realVec z)‖ ≤ sqrt m / (B : ℝ) := by
  let f : Fin (B ^ m + 1) → Fin m → Fin B :=
    fun t i => bin hB ((t.val : ℝ) * a i)
  have hcard : Fintype.card (Fin m → Fin B) < Fintype.card (Fin (B ^ m + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    exact Nat.lt_succ_self _
  have hp : ∃ u v, v < u ∧ f u = f v := by
    obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨y,x,hlt,he.symm⟩
    · exact ⟨x,y,hgt,he⟩
  obtain ⟨u,v,hvu,he⟩ := hp
  let z : Fin m → ℤ := fun i => ⌊(u.val : ℝ) * a i⌋ - ⌊(v.val : ℝ) * a i⌋
  refine ⟨u.val - v.val, Nat.sub_pos_of_lt hvu, by omega, z, ?_⟩
  rw [EuclideanSpace.norm_eq]
  calc
    _ ≤ sqrt (∑ _ : Fin m, ((B : ℝ)⁻¹) ^ 2) := by
      apply sqrt_le_sqrt
      refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, realVec,
        Real.norm_eq_abs, Nat.cast_sub (show v.val ≤ u.val from hvu.le), sub_mul]
      exact same_bin (congrFun he i)
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sqrt_mul (Nat.cast_nonneg m),
        sqrt_sq (by positivity), div_eq_mul_inv]

variable {L : Submodule ℝ (E m)} {K : Submodule ℝ (E d)} {a : E m} {b : E d}

theorem bounded_hit (ha : a ∈ L) (hm : (m : ℝ) + 2 ≤ H) (hH : 32 ≤ H) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ H ^ (26 * m) ∧ Hit L a H q := by
  have h₁ : 1 ≤ H := by linarith only [hH]
  have h₀ : 0 < H := zero_lt_one.trans_le h₁
  let B := max 1 ⌈sqrt m * H ^ 25⌉₊
  have hB : 0 < B := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hB' : 0 < (B : ℝ) := by exact_mod_cast hB
  have hub : (B : ℝ) ≤ H ^ 26 := by
    unfold B
    rw [Nat.cast_max, Nat.cast_one]
    refine max_le (one_le_pow₀ h₁) ?_
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ sqrt m * H ^ 25)).le.trans
    have hs : sqrt m ≤ (m : ℝ) + 1 := sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hs' : sqrt m + 1 ≤ H := by linarith only [hs,hm]
    have hpow : 1 ≤ H ^ 25 := one_le_pow₀ h₁
    rw [pow_succ' H 25]
    exact (add_le_add_right hpow _).trans (by
      simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hs' (zero_le_one.trans hpow))
  have herr : sqrt m / (B : ℝ) ≤ (H ^ 25)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ hB' (pow_pos h₀ 25), one_mul]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  obtain ⟨q,hq,hqB,z,hz⟩ := simultaneous_approx a hB
  refine ⟨q,hq,?_,z,?_⟩
  · rw [pow_mul]
    exact (show (q : ℝ) ≤ (B : ℝ) ^ m by exact_mod_cast hqB).trans
      (pow_le_pow_left₀ hB'.le hub m)
  have hp := L.norm_starProjection_apply_le ((q : ℝ) • a - WithLp.toLp 2 (realVec z))
  rw [map_sub, map_smul, Submodule.starProjection_eq_self_iff.mpr ha] at hp
  exact hp.trans (hz.trans herr)

/-- The orientation of a step can be selected after finding the first
qualifying multiple. Minimality rules out all earlier hits on either side. -/
theorem least_hit (ha : a ∈ L) (hm : (m : ℝ) + 2 ≤ H) (hH : 32 ≤ H) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ H ^ (26 * m) ∧ (Hit L a H q ∨ Hit K b H q) ∧
      ∀ j : ℕ, 0 < j → j < q → ¬ Hit L a H j ∧ ¬ Hit K b H j := by
  classical
  obtain ⟨q,hq,hub,hh⟩ := bounded_hit ha hm hH
  have hex : ∃ j : ℕ, 0 < j ∧ (Hit L a H j ∨ Hit K b H j) := ⟨q,hq,Or.inl hh⟩
  obtain ⟨hpos,hgood⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ q := Nat.find_min' hex ⟨hq,Or.inl hh⟩
  refine ⟨Nat.find hex,hpos,(Nat.cast_le.mpr hle).trans hub,hgood,?_⟩
  intro j hj hjq
  exact not_or.mp fun h => Nat.find_min hex hjq ⟨hj,h⟩

end SmoothedSDP.Translation
