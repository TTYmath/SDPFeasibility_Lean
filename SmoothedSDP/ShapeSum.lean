import SmoothedSDP.ClassCount
import SmoothedSDP.ShapeChoice
import SmoothedSDP.Savings

/-!
# Summing the band classes for the matrix direction

The first test pays for the determinant factor. Each position beyond the
first m pays for its own coding cost and retains a saving of 0.029 in the
base W. This surplus absorbs the factors polynomial in n per extra position.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Finset Real Scales

variable {n m e C : ℕ} {W ξ β D B : ℝ}

/-- Conditional probability bound after the second test for a fixed record. -/
def BandShape.secondRate (b : BandShape n m) (e C : ℕ) (W β : ℝ) :=
  (n : ℝ) ^ (C * (e * m + b.total)) * W ^ ((2 * (e : ℝ) + 1) * (β + 1) -
    ∑ i ∈ range (levels m), (b.excess i : ℝ) * psi β (depth m) (i + 1))

theorem BandShape.core_mono (b : BandShape n m) :
    Monotone fun i => coreSize n (b.k i) := by
  intro i j hij
  have h : triangleDim (n - b.k j) ≤ triangleDim (n - b.k i) := by
    simp only [triangleDim, Sym2.card, Fintype.card_fin]
    exact Nat.choose_le_choose _ (Nat.add_le_add_right (Nat.sub_le_sub_left (b.mono hij) n) _)
  have hi := coreSize_add_tail (b.bounded i)
  have hj := coreSize_add_tail (b.bounded j)
  dsimp
  omega

/-- Telescoping counts, including the case in which the core never reaches m. -/
theorem BandShape.excess_sum (b : BandShape n m) (l : ℕ) :
    ∑ i ∈ range l, b.excess i = coreSize n (b.k l) - m := by
  have h : Monotone fun i => coreSize n (b.k i) - m :=
    fun _ _ hij => Nat.sub_le_sub_right (b.core_mono hij) _
  unfold BandShape.excess
  rw [sum_range_tsub h]
  simp [b.zero, coreSize]

private theorem shape_exponent (b : BandShape n m) (hm : 2 ≤ m) (he : 1 ≤ e)
    (hlo : 3 / 100 * (e : ℝ) ≤ β) (hβ : β ≤ ξ * m) (hle : β ≤ m) (hB : 303 ≤ B) :
    ((m - (e + 1) : ℕ) : ℝ) * (-β - 4 / 100) + 131 * (e : ℝ) * ξ * m +
      ((min m b.total : ℕ) : ℝ) * (β - 3 / 100 * e) +
      (∑ i ∈ range (levels m), (b.excess i : ℝ) * extraRate m β i) +
      ((2 * (e : ℝ) + 1) * (β + 1) -
        ∑ i ∈ range (levels m), (b.excess i : ℝ) * psi β (depth m) (i + 1)) ≤
        (B * ξ - 3 / 100) * e * m - 29 / 1000 * ((b.total - m : ℕ) : ℝ) := by
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hβ' : 3 / 100 ≤ β := by linarith only [hlo, he']
  have hpos : 0 ≤ β := by linarith only [hβ']
  have hpay (i) (hi : i < levels m) :
      extraRate m β i + 29 / 1000 ≤ psi β (depth m) (i + 1) := by
    unfold extraRate
    linarith only [(pay_and_extrapay (by exact_mod_cast hm) hpos hle hi).2]
  have hsum : ∑ i ∈ range (levels m), b.excess i = b.total - m := b.excess_sum _
  have hnet := Savings.y_net hlo le_rfl le_rfl hsum hpay
  rw [Nat.sub_sub] at hnet
  have hloss : (3 * (e : ℝ) + 2) * (β + 1) ≤ 172 * e * (ξ * m) := by
    calc
      _ ≤ (5 * (e : ℝ)) * (172 / 5 * (ξ * m)) :=
        mul_le_mul (by linarith only [he']) (by linarith only [hβ', hβ])
          (by positivity) (by positivity)
      _ = _ := by ring
  have hterm := mul_le_mul_of_nonneg_right hB
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) e) (hpos.trans hβ))
  linarith only [hnet, hloss, hterm, Nat.cast_nonneg (α := ℝ) m]


/-- Every factor of n raised to C+1 contributed by an excess position
is covered by that position's remaining W-saving. -/
private theorem extra_position_cost (X : ℕ) (hn : 3 ≤ n)
    (hW : (n : ℝ) ^ (35 * (C + 1)) ≤ W) :
    (n : ℝ) ^ ((C + 1) * X) ≤ W ^ (29 / 1000 * (X : ℝ)) := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hw := (pow_pos hn₀ _).trans_le hW
  rw [pow_mul, rpow_mul_natCast hw.le]
  apply pow_le_pow_left₀ (by positivity)
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hW (by norm_num))
  rw [← rpow_natCast_mul hn₀.le, ← rpow_natCast]
  apply rpow_le_rpow_of_exponent_le hn₁
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) C]

private theorem shape_polynomial (J : ℕ) (hn : 3 ≤ n) (he : 1 ≤ e)
    (hW : (n : ℝ) ^ (35 * (C + 1)) ≤ W) :
    (n : ℝ) ^ (80 * e * m + J) * (n : ℝ) ^ (C * (e * m + J)) ≤
      (n : ℝ) ^ ((81 + 2 * C) * e * m) * W ^ (29 / 1000 * ((J - m : ℕ) : ℝ)) := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (extra_position_cost (J - m) hn hW)
    (by positivity))
  rw [← pow_add, ← pow_add]
  apply pow_le_pow_right₀ hn₁
  have hem : m ≤ e * m := Nat.le_mul_of_pos_left _ he
  have hJ : J ≤ e * m + (J - m) := by omega
  have hCJ := Nat.mul_le_mul_left C hJ
  rw [Nat.mul_add] at hCJ
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_assoc]
  omega

/-- Uniform estimate for one shape after applying both tests. -/
theorem shape_factor (b : BandShape n m) (hn : 3 ≤ n) (hm : 2 ≤ m) (he : 1 ≤ e)
    (hD : 1 ≤ D) (hb : β = logb W D + 3 / 100 * (e : ℝ))
    (hβ : β ≤ ξ * m) (hle : β ≤ m) (hB : 303 ≤ B)
    (hW : (n : ℝ) ^ (35 * (C + 1)) ≤ W) :
    (W ^ (-β - 4 / 100)) ^ (m - (e + 1)) *
        (b.classBound e W ξ β D * b.secondRate e C W β) ≤
      (n : ℝ) ^ ((81 + 2 * C) * e * m) * W ^ ((B * ξ - 3 / 100) * e * m) := by
  have hw : 1 < W :=
    lt_of_lt_of_le (one_lt_pow₀ (by exact_mod_cast (show 1 < n by omega)) (by omega)) hW
  have hw₀ := zero_lt_one.trans hw
  have hlo : 3 / 100 * (e : ℝ) ≤ β := by
    rw [hb]
    exact le_add_of_nonneg_left (logb_nonneg hw hD)
  have hd : D ^ (min m b.total) =
      W ^ (((min m b.total : ℕ) : ℝ) * (β - 3 / 100 * e)) := by
    rw [hb, add_sub_cancel_right, mul_comm, rpow_mul_natCast hw₀.le,
      rpow_logb hw₀ hw.ne' (zero_lt_one.trans_le hD)]
  have hp : (∏ i ∈ range (levels m), (W ^ (extraRate m β i)) ^ (b.excess i)) =
      W ^ (∑ i ∈ range (levels m), (b.excess i : ℝ) * extraRate m β i) := by
    rw [rpow_sum_of_pos hw₀]
    exact prod_congr rfl fun i _ => by rw [mul_comm, rpow_mul_natCast hw₀.le]
  have hnet := rpow_le_rpow_of_exponent_le hw.le (shape_exponent b hm he hlo hβ hle hB)
  have hcost := shape_polynomial (m := m) b.total hn he hW
  refine le_trans ?_ ((mul_le_mul hcost hnet (by positivity) (by positivity)).trans_eq ?_)
  · unfold BandShape.classBound BandShape.secondRate
    rw [hd, hp, ← rpow_mul_natCast hw₀.le, mul_comm (-β - 4 / 100)]
    simp only [rpow_add hw₀]
    exact le_of_eq (by ac_rfl)
  · rw [mul_assoc, ← rpow_add hw₀, add_sub_cancel]


private theorem shape_overhead (S : Finset (BandShape n m)) (hn : 3 ≤ n) (hm : 2 ≤ m) :
    2 * exp (31 * (m : ℝ)) * (S.card : ℝ) ≤ (n : ℝ) ^ (40 * m) := by
  have hn₀ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by linarith
  have htwo : 2 ≤ (n : ℝ) ^ m := by
    refine le_trans ?_ (pow_le_pow_right₀ hn₁ (show 1 ≤ m by omega))
    rw [pow_one]
    linarith
  have hexp : exp (31 * (m : ℝ)) ≤ (n : ℝ) ^ (31 * m) := by
    have h1 : exp 1 ≤ (n : ℝ) := by linarith only [exp_one_lt_d9, hn₀]
    rw [show (31 : ℝ) * m = ((31 * m : ℕ) : ℝ) * 1 by push_cast; ring, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le h1 _
  have hcard : (S.card : ℝ) ≤ (n : ℝ) ^ (8 * m) := by
    have hlarge : n + 1 ≤ n ^ 2 := by nlinarith
    have hle : 2 * levels m ≤ 8 * m := by unfold levels; have := label_levels_le hm; omega
    have h : S.card ≤ n ^ (8 * m) := by
      refine ((card_le_univ S).trans (card_shapes n m)).trans ?_
      refine (Nat.pow_le_pow_left hlarge _).trans ?_
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) hle
    exact_mod_cast h
  refine (mul_le_mul (mul_le_mul htwo hexp (exp_pos _).le (by positivity)) hcard
    (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_add, ← pow_add, show m + 31 * m + 8 * m = 40 * m by omega]

/-- Total cost of the two tests after summing over a finite set of shapes.
The constants account for the per-record polynomial loss and the number of
possible shapes, without any dependence on the core size in the result. -/
theorem shape_sum (S : Finset (BandShape n m)) (r : BandShape n m → ℝ)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (he : 1 ≤ e) (hD : 1 ≤ D)
    (hb : β = logb W D + 3 / 100 * (e : ℝ)) (hβ : β ≤ ξ * m) (hle : β ≤ m)
    (hB : 303 ≤ B) (hC : 121 + 2 * (C : ℝ) ≤ B) (hW : (n : ℝ) ^ (35 * (C + 1)) ≤ W)
    (hr : ∀ b ∈ S, r b ≤ b.secondRate e C W β) :
    2 * ((exp (31 * (m : ℝ)) * (W ^ (-β - 4 / 100)) ^ (m - (e + 1))) *
        ∑ b ∈ S, b.classBound e W ξ β D * r b) ≤
      (n : ℝ) ^ (B * e * m) * W ^ ((B * ξ - 3 / 100) * e * m) := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hw₀ := (pow_pos (zero_lt_one.trans_le hn₁) _).trans_le hW
  have hD₀ := zero_lt_one.trans_le hD
  let T := (n : ℝ) ^ ((81 + 2 * C) * e * m) * W ^ ((B * ξ - 3 / 100) * e * m)
  have hsum : (W ^ (-β - 4 / 100)) ^ (m - (e + 1)) *
      (∑ b ∈ S, b.classBound e W ξ β D * r b) ≤ (S.card : ℝ) * T := by
    rw [mul_sum, ← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro b hb'
    refine le_trans ?_ (shape_factor b hn hm he hD hb hβ hle hB hW)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hr b hb')
      (by unfold BandShape.classBound; positivity)) (by positivity)
  rw [mul_assoc (exp _), ← mul_assoc 2]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (shape_overhead S hn hm) (by unfold T; positivity)).trans ?_
  unfold T
  rw [← mul_assoc, ← pow_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← rpow_natCast]
  apply rpow_le_rpow_of_exponent_le hn₁
  have hem : m ≤ e * m := Nat.le_mul_of_pos_left _ he
  have hem' : (m : ℝ) ≤ (e : ℝ) * m := by exact_mod_cast hem
  push_cast
  linarith only [hem', mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (e : ℝ) * m)]

end SmoothedSDP.Lattice
