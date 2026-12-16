import SmoothedSDP.Bezout
import Mathlib.Tactic.Ring

/-!
# A two-block degree bound for regular real roots

Let S index the distinguished variables. The monomials have total degree
at most D on S and at most C on its complement, including the multiplier
variables. Weighting the blocks by C and D puts every monomial at weight
at most 2DC. The pure powers with exponents 3D or 3C have weight 3DC.
This gives the dependence on D only through the size of S.
-/

noncomputable section
namespace SmoothedSDP.Roots
open Finset MvPolynomial

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {D C : ℕ} {S : Finset σ}

/-- Weight C on the distinguished variables, D on the complementary block. -/
def blockWeight (S : Finset σ) (D C : ℕ) (i : σ) : ℕ := if i ∈ S then C else D

/-- The pure-power exponents in the perturbed equations. -/
def blockPower (S : Finset σ) (D C : ℕ) (i : σ) : ℕ := if i ∈ S then 3 * D else 3 * C

omit [Fintype σ] in
theorem block_weight_power (S : Finset σ) (D C : ℕ) (i : σ) :
    blockWeight S D C i * blockPower S D C i = 3 * D * C := by
  by_cases hi : i ∈ S <;> simp only [blockWeight, blockPower, hi, if_true, if_false] <;> ring

/-- The weight is the sum of the two block degrees times their respective weights. -/
theorem block_weight_eq (S : Finset σ) (D C : ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight (blockWeight S D C) b =
      (∑ i ∈ S, b i) * C + (∑ i ∈ Sᶜ, b i) * D := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype b
    (fun i c => c • blockWeight S D C i) (fun _ => zero_smul _ _)]
  simp only [smul_eq_mul]
  rw [← sum_add_sum_compl S, sum_mul, sum_mul]
  congr 1
  · exact sum_congr rfl fun i hi => by simp only [blockWeight, if_pos hi]
  · exact sum_congr rfl fun i hi => by simp only [blockWeight, if_neg (mem_compl.mp hi)]

/-- Explicit support hypotheses bound the weighted total degree, including
the zero polynomial. -/
theorem bidegree_total {R : Type*} [CommSemiring R] {p : MvPolynomial σ R}
    (hs : ∀ b ∈ p.support, (∑ i ∈ S, b i) ≤ D ∧ (∑ i ∈ Sᶜ, b i) ≤ C) :
    weightedTotalDegree (blockWeight S D C) p ≤ 2 * D * C := by
  refine Finset.sup_le (fun b hb => ?_)
  rw [block_weight_eq]
  calc
    _ ≤ D * C + C * D := Nat.add_le_add (Nat.mul_le_mul_right C (hs b hb).1)
      (Nat.mul_le_mul_right D (hs b hb).2)
    _ = _ := by ring

theorem bidegree_strict {R : Type*} [CommSemiring R] {p : MvPolynomial σ R}
    (hD : 1 ≤ D) (hC : 1 ≤ C)
    (hs : ∀ b ∈ p.support, (∑ i ∈ S, b i) ≤ D ∧ (∑ i ∈ Sᶜ, b i) ≤ C) :
    weightedTotalDegree (blockWeight S D C) p < 3 * D * C := by
  exact (bidegree_total hs).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by decide : 2 < 3) hD) hC)

/-- Product of the perturbed pure-power exponents. -/
theorem block_power_prod (S : Finset σ) (D C : ℕ) :
    (∏ i, blockPower S D C i) =
      (3 * D)^S.card * (3 * C)^(Fintype.card σ - S.card) := by
  rw [← prod_mul_prod_compl S, ← card_compl, ← prod_const, ← prod_const]
  congr 1
  · exact prod_congr rfl fun i hi => if_pos hi
  · exact prod_congr rfl fun i hi => if_neg (mem_compl.mp hi)


variable {f : σ → MvPolynomial σ ℝ}

/-- Bound any finite collection of regular real roots directly from
the degrees of the monomials in the two blocks. -/
theorem bidegree_regular_bound (S : Finset σ) (hD : 1 ≤ D) (hC : 1 ≤ C)
    (hs : ∀ i, ∀ b ∈ (f i).support, (∑ j ∈ S, b j) ≤ D ∧ (∑ j ∈ Sᶜ, b j) ≤ C)
    (R : Finset (σ → ℝ)) (hroot : ∀ x ∈ R, ∀ i, eval x (f i) = 0)
    (hreg : ∀ x ∈ R, (fderiv ℝ (fun y i => eval y (f i)) x).IsInvertible) :
    R.card ≤ (3 * D)^S.card * (3 * C)^(Fintype.card σ - S.card) := by
  rw [← block_power_prod]
  exact weighted_regular_bound (block_weight_power S D C)
    (fun i => bidegree_strict hD hC (hs i)) R hroot hreg

/-- The entire regular real root set is finite, with the same bound.
The system may have additional singular roots. -/
theorem bidegree_regular_finite (S : Finset σ) (hD : 1 ≤ D) (hC : 1 ≤ C)
    (hs : ∀ i, ∀ b ∈ (f i).support, (∑ j ∈ S, b j) ≤ D ∧ (∑ j ∈ Sᶜ, b j) ≤ C) :
    (regularRoots f).Finite ∧
      (regularRoots f).ncard ≤ (3 * D)^S.card * (3 * C)^(Fintype.card σ - S.card) := by
  rw [← block_power_prod]
  exact weighted_regular_finite (block_weight_power S D C)
    (fun i => bidegree_strict hD hC (hs i))

/-- For at most E distinguished variables and at most 2J variables
overall, the factor involving the large degree D is at most D^E. -/
theorem bidegree_size {N s E J : ℕ} (hD : 1 ≤ D) (hC : 1 ≤ C)
    (hs : s ≤ N) (hE : s ≤ E) (hJ : N ≤ 2 * J) :
    (3 * D)^s * (3 * C)^(N - s) ≤ D^E * (3 * C)^(2 * J) := by
  have h : 3 * D ≤ D * (3 * C) := by
    have hh := Nat.mul_le_mul_left (3 * D) hC
    simpa only [mul_one, one_mul, mul_comm, mul_left_comm, mul_assoc] using hh
  calc
    _ ≤ (D * (3 * C))^s * (3 * C)^(N - s) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
    _ = D^s * (3 * C)^N := by
      rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hs]
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right hD hE)
      (Nat.pow_le_pow_right (Nat.mul_pos (by decide) hC) hJ)

/-- The root count used for one fixed active set of the multiplier
equations in the multiscale argument. -/
theorem active_root_bound {E J : ℕ} (S : Finset σ) (hD : 1 ≤ D) (hC : 1 ≤ C)
    (hE : S.card ≤ E) (hJ : Fintype.card σ ≤ 2 * J)
    (hs : ∀ i, ∀ b ∈ (f i).support, (∑ j ∈ S, b j) ≤ D ∧ (∑ j ∈ Sᶜ, b j) ≤ C) :
    (regularRoots f).Finite ∧ (regularRoots f).ncard ≤ D^E * (3 * C)^(2 * J) := by
  obtain ⟨hfin, hcard⟩ := bidegree_regular_finite S hD hC hs
  exact ⟨hfin, hcard.trans (bidegree_size hD hC (card_le_univ S) hE hJ)⟩

end SmoothedSDP.Roots
