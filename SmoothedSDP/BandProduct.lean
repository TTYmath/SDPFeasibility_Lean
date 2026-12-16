import SmoothedSDP.LabelModel

/-!
# Product of the per-position label bounds

Split each band into early positions charged at full cost and later
positions charged at the precision of the band. Each early position
is charged exactly once, regardless of how the bands are populated.
-/

noncomputable section
namespace SmoothedSDP.Lattice

open Finset

variable {n m p e J : ℕ} {W D β ξ : ℝ}

/-- Cost of recording a single position of band i. -/
def bandCost (n m e : ℕ) (W D β : ℝ) (early : Finset (Fin p)) (i : ℕ) (j : Fin p) :=
  if j ∈ early then (n : ℝ) ^ (2 * e) * D else W ^ (extraRate m β i)

/-- Number of positions in band i outside the initial segment. -/
def lateCount (stage : Fin p → ℕ) (early : Finset (Fin p)) (i : ℕ) :=
  (univ.filter fun j => stage j = i ∧ j ∉ early).card

/-- Factoring the label product before estimating the cost of early positions. -/
theorem band_product_eq (stage : Fin p → ℕ) (early : Finset (Fin p))
    (hstage : ∀ j ∈ early, stage j < levels m) :
    (∏ i ∈ range (levels m), ∏ j ∈ univ.filter (fun j => stage j = i),
      bandCost n m e W D β early i j) =
    ((n : ℝ) ^ (2 * e) * D) ^ early.card *
      ∏ i ∈ range (levels m), (W ^ (extraRate m β i)) ^ (lateCount stage early i) := by
  have hsum : early.card = ∑ i ∈ range (levels m), (early.filter fun j => stage j = i).card :=
    card_eq_sum_card_fiberwise fun j hj => mem_range.mpr (hstage j hj)
  rw [hsum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hearly : ((univ.filter fun j => stage j = i).filter fun j => j ∈ early) =
      early.filter fun j => stage j = i := by
    ext j
    simp [and_comm]
  unfold bandCost lateCount
  rw [prod_ite, hearly, filter_filter, prod_const, prod_const]

/-- Bounding the total cost of recording the labels in all bands. -/
theorem band_product (stage : Fin p → ℕ) (early : Finset (Fin p))
    (hn : 3 ≤ n) (hD : 1 ≤ D) (hW : 1 < W)
    (hstage : ∀ j ∈ early, stage j < levels m) (hcard : early.card = min m J) :
    (∏ i ∈ range (levels m), ∏ j ∈ univ.filter (fun j => stage j = i),
      bandCost n m e W D β early i j) ≤
    (n : ℝ) ^ (2 * e * m) * D ^ (min m J) *
      ∏ i ∈ range (levels m), (W ^ (extraRate m β i)) ^ (lateCount stage early i) := by
  rw [band_product_eq stage early hstage, hcard, mul_pow, ← pow_mul]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega))
    (Nat.mul_le_mul_left _ (min_le_left _ _))

/-- Combining key, refinement, and recorded-label costs. -/
theorem band_total (stage : Fin p → ℕ) (early : Finset (Fin p))
    (hn : 3 ≤ n) (hD : 1 ≤ D) (hW : 1 < W)
    (hstage : ∀ j ∈ early, stage j < levels m) (hcard : early.card = min m J) :
    ((n : ℝ) ^ (18 * e * m) * W ^ (2 * (e : ℝ) * ξ * m)) *
      (((n : ℝ) ^ (60 * e * m) * W ^ (129 * (e : ℝ) * ξ * m)) *
      ∏ i ∈ range (levels m), ∏ j ∈ univ.filter (fun j => stage j = i),
        bandCost n m e W D β early i j) ≤
    (n : ℝ) ^ (80 * e * m) * W ^ (131 * (e : ℝ) * ξ * m) * D ^ (min m J) *
      ∏ i ∈ range (levels m), (W ^ (extraRate m β i)) ^ (lateCount stage early i) := by
  have h := band_product (e := e) (β := β) stage early hn hD hW hstage hcard
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity))
    (by positivity)).trans_eq ?_
  rw [show 80 * e * m = 18 * e * m + (60 * e * m + 2 * e * m) by ring,
    pow_add, pow_add,
    show 131 * (e : ℝ) * ξ * m = 2 * (e : ℝ) * ξ * m + 129 * (e : ℝ) * ξ * m by ring,
    Real.rpow_add (zero_lt_one.trans hW)]
  ring

end SmoothedSDP.Lattice
