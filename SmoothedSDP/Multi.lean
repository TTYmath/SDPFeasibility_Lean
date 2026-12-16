import SmoothedSDP.Reduction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The auxiliary draws in Lemma 10

These bounds apply after a subset of rows has been selected. At a candidate,
the fresh-row probability can exceed p. The lower tests are what compensate
for this increase. The semialgebraic candidate construction is not an input
to the calculations here and must be supplied separately.
-/
noncomputable section
namespace SmoothedSDP.Multi
open Finset Real

/-- Simultaneous passage of the upper and lower tests can occur at only
one mesh point. Here r is the absolute residual divided by the radius. -/
theorem unique_mesh {r c : ℝ} {M : ℕ} (_hm : 0 < M) (hgap : 2 * c < 1 / (M : ℝ))
    {a b : Fin (M + 1)}
    (ha : 2 + a.val / (M : ℝ) - c ≤ r ∧ r ≤ 2 + a.val / (M : ℝ) + c)
    (hb : 2 + b.val / (M : ℝ) - c ≤ r ∧ r ≤ 2 + b.val / (M : ℝ) + c) : a = b := by
  have hle (i j : Fin (M + 1)) (hi : 2 + i.val / (M : ℝ) - c ≤ r)
      (hj : r ≤ 2 + j.val / (M : ℝ) + c) : i.val ≤ j.val := by
    by_contra! h
    have hij : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt h
    have hh := div_le_div_of_nonneg_right hij (Nat.cast_nonneg (α := ℝ) M)
    rw [add_div] at hh
    linarith
  exact Fin.ext (le_antisymm (hle a b ha.1 hb.2) (hle b a hb.1 ha.2))

theorem mesh_prob {r c p : ℝ} {M : ℕ} (_hm : 0 < M)
    (hgap : 2 * c < 1 / (M : ℝ)) (hp : 1 / ((M : ℝ) + 1) ≤ p) :
    prob (univ.filter fun a : Fin (M + 1) => r ≤ 2 + a.val / (M : ℝ) + c) ≤
    prob (univ.filter fun a : Fin (M + 1) => r < 2 + a.val / (M : ℝ) - c) + p := by
  let upper := univ.filter fun a : Fin (M + 1) => r ≤ 2 + a.val / (M : ℝ) + c
  let bad := univ.filter fun a : Fin (M + 1) => r < 2 + a.val / (M : ℝ) - c
  have hone : (upper \ bad).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    simp only [upper, bad, mem_sdiff, mem_filter, mem_univ, true_and, not_lt] at hi hj
    exact unique_mesh _hm hgap ⟨hi.2, hi.1⟩ ⟨hj.2, hj.1⟩
  have hcard : upper.card ≤ bad.card + 1 := by
    have h := card_le_card (show upper ⊆ bad ∪ (upper \ bad) by
      intro a ha
      by_cases h : a ∈ bad
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨ha, h⟩))
    exact h.trans ((card_union_le _ _).trans (Nat.add_le_add_left hone _))
  change prob upper ≤ prob bad + p
  unfold prob
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ (add_le_add le_rfl hp)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- Lower bound on the weight at a genuine witness, for one scale. -/
theorem witness_weight {p b : ℝ} {M J k : ℕ} (hb : b ≤ p) (hp : 0 ≤ p)
    (hp' : p ≤ 1 / 2) (hM : (M : ℝ) * p ≤ 3 * J) :
    exp (-(6 * (J : ℝ) * k)) ≤ (1 - b) ^ (k * M) := by
  have h : exp (-(2 * p)) ≤ 1 - b := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * p))
      (show 0 ≤ 1 - b by linarith))
    nlinarith [mul_nonneg (show 0 ≤ p by linarith) (show 0 ≤ 1 - 2 * p by linarith)]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le h (k * M))
  rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg (α := ℝ) k)]

/-- The manuscript uses M = ⌈2J / p⌉. This pays for g selected auxiliary
rows and leaves enough fresh lower tests even in the worst case j = J. -/
theorem auxiliary_size {J j g : ℕ} {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hJ : 1 ≤ J) (hj : j ≤ J) (hg : g ≤ J) :
    let M := ⌈2 * (J : ℝ) / p⌉₊
    g ≤ M ∧ (j : ℝ) / p ≤ ((M - g : ℕ) : ℝ) ∧ (M : ℝ) * p ≤ 3 * J := by
  let M := ⌈2 * (J : ℝ) / p⌉₊
  have hM : 2 * (J : ℝ) / p ≤ M := Nat.le_ceil _
  have hJ' : 1 ≤ (J : ℝ) := by exact_mod_cast hJ
  have hg' : (g : ℝ) ≤ J := by exact_mod_cast hg
  have hj' : (j : ℝ) ≤ J := by exact_mod_cast hj
  have hgg : (g : ℝ) * p ≤ J := (mul_le_of_le_one_right (by positivity) hp').trans hg'
  have hmg : g ≤ M := by
    have h : (g : ℝ) ≤ M := le_trans ((le_div_iff₀ hp).mpr (by linarith)) hM
    exact_mod_cast h
  refine ⟨hmg, ?_, ?_⟩
  · rw [Nat.cast_sub hmg, div_le_iff₀ hp]
    linarith [(div_le_iff₀ hp).mp hM]
  · have hlt : (M : ℝ) < 2 * (J : ℝ) / p + 1 := Nat.ceil_lt_add_one (by positivity)
    have h := mul_lt_mul_of_pos_right hlt hp
    rw [add_mul, div_mul_cancel₀ _ hp.ne'] at h
    linarith

/-- Per-scale inequality in the induction. The term left on the right
is precisely the coarser-stage weight at this scale. -/
theorem one_scale {p b : ℝ} {j g M i : ℕ}
    (hp : 0 < p) (hb : 0 ≤ b) (hb' : b ≤ 1) (hg : g ≤ M)
    (hM : (j : ℝ) / p ≤ ((M - g : ℕ) : ℝ)) :
    (b + p) ^ j * (1 - b) ^ ((i + 1) * M - g) ≤ p ^ j * (1 - b) ^ (i * M) := by
  have ha : b + p ≤ p * exp (b / p) := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (b / p)) hp.le
    rw [mul_add, mul_div_cancel₀ _ hp.ne', mul_one] at h
    exact h
  have hl : 1 - b ≤ exp (-b) := by linarith [add_one_le_exp (-b)]
  have hpow : (b + p) ^ j * (1 - b) ^ (M - g) ≤ p ^ j := by
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) ha j)
      (pow_le_pow_left₀ (by linarith) hl (M - g)) (by exact pow_nonneg (by linarith) _)
      (by positivity)).trans ?_
    rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
    rw [show (j : ℝ) * (b / p) = (j : ℝ) / p * b by ring]
    linarith [mul_le_mul_of_nonneg_right hM hb]
  rw [Nat.add_mul, one_mul, Nat.add_sub_assoc hg, pow_add, mul_comm ((1 - b) ^ (i * M)),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hpow (pow_nonneg (by linarith) _)

/-- Summing over selected auxiliary rows. Each choice has an extra product
of p-factors. This avoids a factor growing like an inverse power of p. -/
theorem selection_sum {I : Type*} [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    {J : ℕ} {L : ℝ} (hL : 1 ≤ L) (hmass : ∑ i, p i ≤ 3 * J * L ^ 2) :
    (∑ s ∈ univ.powerset.filter (fun s : Finset I => s.card ≤ J), ∏ a ∈ s, p a)
    ≤ L ^ (2 * J) * exp (3 * J) := by
  classical
  have hL' : 0 < L := by linarith
  let f := fun a => p a / L ^ 2
  have hf (a) : 0 ≤ f a := div_nonneg (hp a) (sq_nonneg _)
  let sets := univ.powerset.filter (fun s : Finset I => s.card ≤ J)
  have hscale (s : Finset I) (hs : s ∈ sets) :
      (∏ a ∈ s, p a) ≤ L ^ (2 * J) * (∏ a ∈ s, f a) := by
    have hsj := (mem_filter.mp hs).2
    rw [show (∏ a ∈ s, p a) = (L ^ 2) ^ s.card * (∏ a ∈ s, f a) by
      rw [← prod_const, ← prod_mul_distrib]
      exact prod_congr rfl (fun a _ => (mul_div_cancel₀ (p a) (by positivity : L ^ 2 ≠ 0)).symm)]
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ hL) hsj)
      (prod_nonneg (fun _ _ => hf _))
  refine (sum_le_sum hscale).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun s _ _ => prod_nonneg (fun _ _ => hf _))).trans ?_
  rw [← prod_one_add]
  refine (prod_le_prod (fun a _ => add_nonneg zero_le_one (hf a))
    (fun a _ => show 1 + f a ≤ exp (f a) by
      simpa only [add_comm] using add_one_le_exp (f a))).trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp]
  unfold f
  rw [← sum_div, div_le_iff₀ (by positivity)]
  exact hmass

end SmoothedSDP.Multi
