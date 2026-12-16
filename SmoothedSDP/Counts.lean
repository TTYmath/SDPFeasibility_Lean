import SmoothedSDP.Reduction
import Mathlib.Data.Finset.Max

/-!
# Summing the three counts

The real constant B absorbs the fixed constants in the O-terms in the
last two rows of the Three counts lemma. The index set I records the
choice of row, precision A, dimension e and cost β. The individual row
bounds and the bound on the size of I remain inputs.
-/
noncomputable section
namespace SmoothedSDP

open Finset

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
variable {n W ξ B m e C₀ : ℝ}

theorem prob_union_bound {s t : Finset Ω} {I : Finset ι} {F : ι → Finset Ω}
    (cover : s ⊆ t ∪ I.biUnion F) :
    prob s ≤ prob t + ∑ i ∈ I, prob (F i) := by
  have h : s.card ≤ t.card + ∑ i ∈ I, (F i).card :=
    (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  unfold prob
  rw [← sum_div, ← add_div, ← Nat.cast_sum, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

/-- Absorb the enumeration overhead, including the W^(2ξm) determinant
choices, into a single row with dimension e ≥ 1. Here a = 3/100. -/
theorem grouped_row_le
    (hn : 2 ≤ n) (hW : 2 ≤ W) (hm : 1 ≤ m) (he : 1 ≤ e)
    (hB : 0 ≤ B) (hξ : 0 < ξ) (htiny : (B + 2) * ξ ≤ 3 / 200)
    (hC : 2 * B ≤ C₀ * (3 / 400)) (hgrid : n ^ C₀ ≤ W) :
    n ^ B * W ^ (2 * ξ * m) *
      (n ^ (B * e * m) * W ^ ((B * ξ - 3 / 100) * e * m)) ≤ W ^ (-(ξ * m) / 360) := by
  have hn₀ : 0 < n := by linarith
  have hW₀ : 0 < W := by linarith
  have hem : 1 ≤ e * m := one_le_mul_of_one_le_of_one_le he hm
  have hme : m ≤ e * m := le_mul_of_one_le_left (by linarith) he
  have hξ' : 2 * ξ ≤ 3 / 200 := by nlinarith
  have h₁ : n ^ (B + B * e * m) ≤ W ^ (3 / 400 * (e * m)) := by
    calc
      _ ≤ n ^ (C₀ * (3 / 400 * (e * m))) := by
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        have hmul := mul_le_mul_of_nonneg_right hC (show 0 ≤ e * m by linarith)
        nlinarith [mul_le_mul_of_nonneg_left hem hB]
      _ ≤ _ := by
        rw [Real.rpow_mul hn₀.le]
        exact Real.rpow_le_rpow (by positivity) hgrid (by linarith)
  rw [mul_mul_mul_comm, ← Real.rpow_add hn₀, ← Real.rpow_add hW₀]
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
  rw [← Real.rpow_add hW₀]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  have h₂ := mul_le_mul_of_nonneg_right htiny (show 0 ≤ e * m by linarith)
  have h₃ := mul_le_mul_of_nonneg_left hme hξ.le
  have h₄ := mul_le_mul_of_nonneg_right hξ' (show 0 ≤ m by linarith)
  linarith

theorem two_tails_le (hW : 2 ≤ W) (hlarge : 720 ≤ ξ * m) :
    W ^ (-(ξ * m) / 360) + W ^ (-(ξ * m) / 360) ≤ W ^ (-(ξ / 720 * m)) := by
  have hW₁ : 1 ≤ W := by linarith
  have h : 2 ≤ W ^ (ξ * m / 720) := by
    apply hW.trans
    conv_lhs => rw [← Real.rpow_one W]
    exact Real.rpow_le_rpow_of_exponent_le hW₁ (by linarith)
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (by linarith) _)).trans ?_
  rw [← Real.rpow_add (by linarith : 0 < W)]
  exact (congrArg (fun x : ℝ => W ^ x) (by ring : ξ * m / 720 + -(ξ * m) / 360 =
    -(ξ / 720 * m))).le

/-- A version of the table in the manuscript with explicit constants.
The first row is 'large'. The others share the upper bound since β ≤ ξm. -/
structure ThreeCounts (s : Finset Ω) (n W m B ξ : ℝ) (ι : Type*) where
  large : Finset Ω
  labels : Finset ι
  group : ι → Finset Ω
  dim : ι → ℝ
  cover : s ⊆ large ∪ labels.biUnion group
  translation : prob large ≤ W ^ (-(ξ * m) / 360)
  choices : (labels.card : ℝ) ≤ n ^ B * W ^ (2 * ξ * m)
  dim_ge : ∀ i ∈ labels, 1 ≤ dim i
  subspace : ∀ i ∈ labels, prob (group i) ≤
    n ^ (B * dim i * m) * W ^ ((B * ξ - 3 / 100) * dim i * m)

/-- Proposition 2 from the Three counts lemma, uniformly for both signs.
This includes the union bound even if different groups overlap. -/
theorem ThreeCounts.tail {s : Finset Ω} (rows : ThreeCounts s n W m B ξ ι)
    (hn : 2 ≤ n) (hW : 2 ≤ W) (hm : 1 ≤ m)
    (hB : 0 ≤ B) (hξ : 0 < ξ) (htiny : (B + 2) * ξ ≤ 3 / 200)
    (hC : 2 * B ≤ C₀ * (3 / 400)) (hgrid : n ^ C₀ ≤ W)
    (hlarge : 720 ≤ ξ * m) : prob s ≤ W ^ (-(ξ / 720 * m)) := by
  refine (prob_union_bound rows.cover).trans
    ((add_le_add rows.translation ?_).trans (two_tails_le hW hlarge))
  rcases rows.labels.eq_empty_or_nonempty with hempty | hne
  · rw [hempty, sum_empty]
    exact Real.rpow_nonneg (by linarith) _
  obtain ⟨i, hi, himax⟩ := rows.labels.exists_max_image (fun j => prob (rows.group j)) hne
  refine (rows.labels.sum_le_card_nsmul _ _ himax).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul rows.choices (rows.subspace i hi) ?_ ?_).trans
    (grouped_row_le hn hW hm (rows.dim_ge i hi) hB hξ htiny hC hgrid)
  · unfold prob
    positivity
  · have : 0 < n := by linarith
    have : 0 < W := by linarith
    positivity

/-- One choice of the small constant in the argument, uniform in n and m. -/
theorem choose_xi (hB : 0 ≤ B) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 / 1000 ∧ (B + 2) * ξ ≤ 3 / 200 := by
  refine ⟨min (1 / 1000) ((3 / 200) / (B + 2)), by positivity, min_le_left _ _, ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ (by linarith : 0 < B + 2)).mp (min_le_right _ _)

end SmoothedSDP
