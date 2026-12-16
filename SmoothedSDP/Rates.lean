import SmoothedSDP.Lemma10
import SmoothedSDP.Savings

/-!
# From independent rows to the savings in equation (23)

The second set of tests can depend on every observation in the first.
Its probability estimate must hold for each fixed first observation.
-/

noncomputable section
namespace SmoothedSDP.Multi
open Finset Real Savings

def overhead (n b E J L : ℕ) : ℝ :=
  (n : ℝ)^((2 * b + 6) * E * L) * exp ((21 + 5 * (b : ℝ)) * J * (L : ℝ)^2)

def rates (W : ℝ) (α : ℕ → ℝ) (i : ℕ) : ℝ := W ^ (-α i)

variable {J L n b E : ℕ} {W : ℝ} {Ω : Type} [Fintype Ω]

/-- Product of the incremental gains in (61), with pᵢ = W^(-αᵢ). -/
theorem product_rates (hW : 0 < W) (α : ℕ → ℝ) (d : ℕ → ℕ) :
    (∏ i ∈ range L, (rates W α (i + 1) / rates W α i) ^ (J - d (i + 1))) =
      W ^ (-forward L α (fun i => J - d (i + 1))) := by
  unfold forward rates
  rw [← sum_neg_distrib, Real.rpow_sum_of_pos hW]
  refine prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_sub hW, ← Real.rpow_mul_natCast hW.le]
  congr 1
  ring

/-- Data for applying Lemma 10 at the rates used in the two SDP tests. -/
structure Test (Ω : Type) [Fintype Ω] (J L n b E : ℕ) (W : ℝ) where
  K : ℕ → Type
  w : Fin J → Ω → ℝ
  R : ∀ i, K i → Fin J → Ω → ℝ
  d : ℕ → ℕ
  ρ : ℕ → ℝ
  α : ℕ → ℝ
  rows : 1 ≤ J
  levels : 1 ≤ L
  scale : L ≤ n
  size : 2 ≤ n
  degree : 1 ≤ b
  base : 2 ≤ W
  nonneg : ∀ j z, 0 ≤ w j z
  total : ∀ j, ∑ z, w j z = 1
  radius : ∀ i, 1 ≤ i → i ≤ L → 0 < ρ i
  decay : ∀ i, 1 ≤ i → i + 1 ≤ L → ρ (i + 1) ≤ ρ i / 4
  start : α 0 = 0
  first : W ^ (-α 1) ≤ 1 / 2
  increasing : ∀ i k, 1 ≤ i → i ≤ k → k ≤ L → α i ≤ α k
  terminal : α L ≤ (n : ℝ)^3
  describe : ∀ i, 1 ≤ i → i ≤ L → d i < J → Description w (R i) (d i) n L b E
  move : ∀ i, 1 ≤ i → i + 1 ≤ L → ∀ q : K (i + 1), ∃ q' : K i,
    ∀ j z, 0 < w j z → |R i q' j z - R (i + 1) q j z| ≤ (W ^ (100 * n ^ 4))⁻¹ * ρ i

namespace Test
variable (A : Test Ω J L n b E W)

def event := finalEvent A.w A.R A.ρ (rates W A.α) L

def saving := forward L A.α (fun i => J - A.d (i + 1))

theorem bound :
    mass (joint A.w) A.event ≤ overhead n b E J L * W ^ (-A.saving) := by
  have hW : 1 ≤ W := one_le_two.trans A.base
  have hw : 0 < W := zero_lt_one.trans_le hW
  have hz : rates W A.α 0 = 1 := by simp [rates, A.start]
  have hm (i k) (hi : 1 ≤ i) (hik : i ≤ k) (hk : k ≤ L) :
      rates W A.α k ≤ rates W A.α i :=
    Real.rpow_le_rpow_of_exponent_le hW (neg_le_neg (A.increasing i k hi hik hk))
  have hf : (W ^ (n ^ 3))⁻¹ ≤ rates W A.α L := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hw.le, Nat.cast_pow]
    exact Real.rpow_le_rpow_of_exponent_le hW (neg_le_neg A.terminal)
  unfold saving
  rw [← product_rates hw]
  exact lemma10 A.w A.R A.d A.ρ _ W A.size A.degree A.rows A.levels A.scale A.base
    A.nonneg A.total A.radius A.decay hz A.first hm hf A.describe A.move

/-- Reflecting the stages converts the second saving to the backward
sum in the manuscript. Both endpoints are included in the equalities. -/
theorem reverse (ψ : ℕ → ℝ) (u : ℕ → ℕ)
    (hα : ∀ i ≤ L, A.α i = ψ (L - i))
    (hd : ∀ i < L, J - A.d (i + 1) = u (L - 1 - i)) :
    A.saving = backward L ψ u := by
  unfold saving forward backward
  rw [← sum_range_reflect (fun i => (ψ i - ψ (i + 1)) * (u i : ℝ))]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  dsimp only
  rw [hα _ (by omega), hα _ (by omega), hd i this, show L - (i + 1) = L - 1 - i by omega,
    show L - i = L - 1 - i + 1 by omega]

variable {Ψ : Type} [Fintype Ψ] {J' L' E' : ℕ}

/-- Joint law with the second test chosen conditionally on the first data. -/
def both (B : (Fin J → Ω) → Test Ψ J' L' n b E' W) : ℝ :=
  mass (fun z : (Fin J → Ω) × (Fin J' → Ψ) => joint A.w z.1 * joint (B z.1).w z.2)
    (fun z => A.event z.1 ∧ (B z.1).event z.2)

/-- Combining (22) and (23). The sum of savings needs to be controlled
only when the first event holds. -/
theorem combine (B : (Fin J → Ω) → Test Ψ J' L' n b E' W)
    {s : ℝ} (hs : ∀ x, A.event x → s ≤ A.saving + (B x).saving) :
    A.both B ≤ overhead n b E J L * overhead n b E' J' L' * W ^ (-s) := by
  classical
  have hW : 1 ≤ W := one_le_two.trans A.base
  have hw : 0 < W := zero_lt_one.trans_le hW
  let t := overhead n b E' J' L' * W ^ (A.saving - s)
  have ht : 0 ≤ t := by unfold t overhead; positivity
  calc
    A.both B ≤ mass (joint A.w) A.event * t := by
      unfold both mass
      rw [Fintype.sum_prod_type, sum_mul]
      refine sum_le_sum fun x _ => ?_
      by_cases hx : A.event x
      · simp only [hx, true_and, if_true]
        have h : mass (joint (B x).w) (B x).event ≤ t := by
          refine (B x).bound.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hW ?_) ?_)
          · linarith only [hs x hx]
          · unfold overhead
            positivity
        have hj : 0 ≤ joint A.w x := prod_nonneg fun j _ => A.nonneg j _
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h hj)
        unfold mass
        rw [mul_sum]
        exact le_of_eq (sum_congr rfl fun y _ => by rw [mul_ite, mul_zero])
      · simp [hx]
    _ ≤ overhead n b E J L * W ^ (-A.saving) * t :=
      mul_le_mul_of_nonneg_right A.bound ht
    _ = _ := by
      unfold t
      rw [mul_mul_mul_comm, ← Real.rpow_add hw, show -A.saving + (A.saving - s) = -s by ring]

end Test
end SmoothedSDP.Multi
