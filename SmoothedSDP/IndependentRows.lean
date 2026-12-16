import SmoothedSDP.Induction
import SmoothedSDP.Threshold

/-!
# The probabilistic part of Lemma 10

The geometric input is `Process.Geometry`. It only refers to deterministic
candidate lists for the enlarged inequalities. All probability estimates,
including the initial permutation argument, use finite probability laws.
-/
noncomputable section
namespace SmoothedSDP.Multi
open Finset Real

variable {Ω : Type} [Fintype Ω]

namespace Process
variable (D : Process Ω)

/-- Event on the common product space implied by the original fresh-row
condition, for any assignment of thresholds and any row permutation. -/
def success (x : Fin D.J → Ω) : Prop :=
  ∃ q : D.K D.L, (∀ j, D.up D.L q D.L (x j)) ∧
    ∀ h, 1 ≤ h → h ≤ D.L → 1 - mass D.w (D.low D.L q h) ≤ D.p h

theorem reward_at_success {x : Fin D.J → Ω} (hx : D.success x) :
    exp (-(6 * D.J * (D.L : ℝ) ^ 2)) ≤ D.value D.L (fun _ => D.L) x := by
  obtain ⟨q, hq, hb⟩ := hx
  refine le_trans ?_ (D.reward_le q hq)
  have he : exp (-(6 * D.J * (D.L : ℝ) ^ 2)) =
      ∏ _h ∈ range D.L, exp (-(6 * (D.J : ℝ) * D.L)) := by
    rw [prod_const, card_range, ← exp_nat_mul]
    congr 1
    ring
  rw [he]
  apply prod_le_prod (fun _ _ => (exp_pos _).le)
  intro h hh
  have hp := D.prob (h + 1) (Nat.succ_pos _) (mem_range.mp hh)
  have hm := (auxiliary_size hp.1 (hp.2.trans (by norm_num)) D.rows
    (le_refl D.J) (le_refl D.J)).2.2
  have h := witness_weight (hb _ (Nat.succ_pos _) (mem_range.mp hh)) hp.1.le hp.2 hm
    (k := D.L)
  rwa [sub_sub_cancel] at h

theorem iid_bound {C : ℕ} (hc : D.Geometry C) (hC : 1 ≤ C) :
    mass (iid D.w) D.success ≤
      exp (6 * D.J * (D.L : ℝ) ^ 2) * (D.fees C ^ D.L * D.gain D.L) := by
  have h := D.induction_bound hc hC (le_refl D.L) (Fin D.J)
    (Fintype.card_fin _).le (fun _ => D.L) (fun _ => le_rfl) (fun _ => id)
  rw [show D.price (fun _ : Fin D.J => D.L) = D.p D.L ^ D.J by simp [price],
    D.telescope (le_refl _)] at h
  rw [← inv_mul_le_iff₀ (exp_pos _), ← exp_neg]
  refine le_trans ?_ h
  unfold mass
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  split
  · rename_i hx
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (D.reward_at_success hx) (iid_nonneg D.nonneg _)
  · rw [mul_zero]
    exact mul_nonneg (iid_nonneg D.nonneg _) (D.value_nonneg _ _ _)

theorem overhead {C : ℕ} :
    exp D.J * (exp (6 * D.J * (D.L : ℝ) ^ 2) * (D.fees C ^ D.L * D.gain D.L)) ≤
    (C : ℝ) ^ D.L * exp (12 * D.J * (D.L : ℝ) ^ 2) * D.gain D.L := by
  have hL : 1 ≤ (D.L : ℝ) := by exact_mod_cast D.levels
  have hJ : 0 ≤ (D.J : ℝ) := by positivity
  have hs : (D.L : ℝ) ≤ (D.L : ℝ) ^ 2 := by nlinarith
  have hgain : 0 ≤ D.gain D.L := by
    apply prod_nonneg
    intro a ha
    exact pow_nonneg (div_nonneg (D.prob_pos (mem_range.mp ha)).le
      (D.prob_pos (mem_range.mp ha).le).le) _
  have hfee : D.fees C ≤ C * exp (2 * D.J * (D.L : ℝ) + 3 * D.J) := by
    rw [fees, exp_add, show 2 * D.J * (D.L : ℝ) = ((2 * D.J : ℕ) : ℝ) * D.L by
      push_cast; rfl, exp_nat_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _)
        (exp_pos _).le) (by positivity)
  rw [← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hgain
  have h₀ : 0 ≤ D.fees C := by unfold fees; positivity
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hfee D.L) (by positivity)).trans ?_
  rw [mul_pow, mul_left_comm, ← exp_nat_mul, ← exp_add, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hs hJ,
    mul_le_mul_of_nonneg_left (hL.trans hs) hJ]

end Process

/-- A finite instance of the independent row lemma. The support may be
padded by points of mass zero. All parameters of the analytic estimate
are explicit, including the mesh and movement hypotheses in ThresholdData. -/
structure RowTests (Ω : Type) [Fintype Ω] where
  J : ℕ
  L : ℕ
  M : ℕ
  K : ℕ → Type
  d : ℕ → ℕ
  R : ∀ i, K i → Fin J → Ω → ℝ
  ρ : ℕ → ℝ
  η : ℝ
  p : ℕ → ℝ
  w : Fin J → Ω → ℝ
  rows : 1 ≤ J
  levels : 1 ≤ L
  nonneg : ∀ j z, 0 ≤ w j z
  total : ∀ j, ∑ z, w j z = 1
  start : p 0 = 1
  prob : ∀ h, 1 ≤ h → h ≤ L → 0 < p h ∧ p h ≤ 1 / 2
  decreasing : ∀ i, i + 1 ≤ L → p (i + 1) ≤ p i
  thresholds : ThresholdData R ρ p η L M

namespace RowTests
variable (A : RowTests Ω)

/-- The common experiment contains the sampled index, row and threshold. -/
def process : Process (Draw A.J A.M Ω) where
  J := A.J
  L := A.L
  K := A.K
  d := A.d
  p := A.p
  w := mix A.w
  up := upper A.R A.ρ A.η (L := A.L)
  low := lower A.R A.ρ A.η (L := A.L)
  rows := A.rows
  levels := A.levels
  nonneg := mix_nonneg A.w A.nonneg
  total := mix_sum A.w A.rows A.total
  start := A.start
  prob := A.prob
  decreasing := A.decreasing
  mesh := fun _ hi q _ hh hh' => test_mass_le A.thresholds A.rows A.nonneg A.total hh hh' hi q
  move := fun _ hi hiL q => transfer_tests A.thresholds A.nonneg hi hiL q

/-- Equation (61) given a per-selection list bound C. The quantity C is
a count of candidates, with no probability or asymptotic assumptions.
Natural number subtraction in the exponent implements the positive part. -/
theorem independent_rows {C : ℕ} (hc : A.process.Geometry C) (hC : 1 ≤ C) :
    mass (joint A.w) (finalEvent A.w A.R A.ρ A.p A.L) ≤
      (C : ℝ) ^ A.L * exp (12 * A.J * (A.L : ℝ) ^ 2) *
      ∏ a ∈ range A.L, (A.p (a + 1) / A.p a) ^ (A.J - A.d (a + 1)) := by
  have h := common_law (M := A.M) A.w A.rows A.nonneg (finalEvent A.w A.R A.ρ A.p A.L)
    A.process.success (fun x hx σ t => final_tests A.thresholds A.rows A.nonneg A.total
      A.levels x σ t hx)
  exact h.trans ((mul_le_mul_of_nonneg_left (A.process.iid_bound hc hC)
    (exp_pos _).le).trans A.process.overhead)

end RowTests
end SmoothedSDP.Multi
