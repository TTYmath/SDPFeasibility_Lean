import SmoothedSDP.Stages

/-!
# Unexposed tests at a selected candidate

We keep the listed rows in their original order. A selected listed row
contributes its target probability in the product below. A selected auxiliary
row contributes 1. The factor for a selected auxiliary row will appear when
the induction is applied to the selected rows.
-/
noncomputable section
namespace SmoothedSDP.Multi.Process
open Finset

variable {Ω I : Type} [Fintype Ω] (D : Process Ω)

/-- The portion of the price supplied by original rows. -/
def listed {i : ℕ} (l : I → ℕ) : I ⊕ D.Aux i → ℝ :=
  Sum.elim (fun a => D.p (l a)) (fun _ => 1)

/-- The portion of the price available to sum over selections. -/
def bonus (I : Type) (i : ℕ) : I ⊕ D.Aux i → ℝ :=
  Sum.elim (fun _ => 1) (fun a => D.p (a.fst.val + 1))

theorem price_split {i : ℕ} (l : I → ℕ) (a : I ⊕ D.Aux i) :
    D.p (D.label l a) = D.listed l a * D.bonus I i a := by
  cases a <;> simp [label, listed, bonus]

theorem listed_pos {i : ℕ} (hi : i ≤ D.L) {l : I → ℕ} (hl : valid i l)
    (a : I ⊕ D.Aux i) : 0 < D.listed l a := by
  cases a with
  | inl b => exact D.prob_pos ((hl b).2.trans hi)
  | inr b => exact zero_lt_one

theorem bonus_pos {i : ℕ} (hi : i ≤ D.L) (a : I ⊕ D.Aux i) : 0 < D.bonus I i a := by
  cases a with
  | inl b => exact zero_lt_one
  | inr b => exact D.prob_pos (le_trans b.fst.isLt hi)

/-- At most J auxiliary positions can be used up by the selection, even
if the whole selection comes from one scale. -/
private theorem remaining_draws {A : Type} [DecidableEq A] {s : Finset A}
    {k J : ℕ} (hs : s.card ≤ J) (f : Fin k → A) (hf : Function.Injective f)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (∏ j, if f j ∈ s then 1 else a) ≤ a ^ (k - J) := by
  let S := univ.filter fun j => f j ∈ s
  have hS : S.card ≤ J := by
    refine le_trans ?_ hs
    exact card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2) hf.injOn
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  apply pow_le_pow_of_le_one ha ha'
  have hadd := card_filter_add_card_filter_not (s := univ) (fun j => f j ∈ s)
  rw [card_univ, Fintype.card_fin] at hadd
  unfold S at hS
  omega

variable [Fintype I] [DecidableEq I]

omit [Fintype I] in
private theorem lower_remaining {i : ℕ} (q : D.K i) {s : Finset (I ⊕ D.Aux i)}
    (hs : s.card ≤ D.J) :
    (∏ a : D.Aux i, if Sum.inr a ∈ s then 1 else mass D.w (D.low i q (a.fst.val + 1))) ≤
      ∏ h ∈ range i, mass D.w (D.low i q (h + 1)) ^ (i * D.M (h + 1) - D.J) := by
  rw [Fintype.prod_sigma, ← Fin.prod_univ_eq_prod_range]
  apply prod_le_prod
  · intro h _
    apply prod_nonneg
    intro j _
    split
    · exact zero_le_one
    · exact mass_pos' D.nonneg _
  · intro h _
    exact remaining_draws (a := mass D.w (D.low i q (h.val + 1))) hs (fun j => Sum.inr ⟨h,j⟩) (by
      intro j k he
      exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj he)).2)
      (mass_pos' D.nonneg _) (mass_le_one' D.nonneg D.total _)

omit [DecidableEq I] in
private theorem grouped {i : ℕ} (hi : i + 1 ≤ D.L) (q : D.K (i + 1))
    (hn : Fintype.card I ≤ D.J) {l : I → ℕ} (hl : valid (i + 1) l) :
    (∏ a, (1 - mass D.w (D.low (i + 1) q (l a)) + D.p (l a))) *
      (∏ h ∈ range (i + 1), mass D.w (D.low (i + 1) q (h + 1)) ^
        ((i + 1) * D.M (h + 1) - D.J)) ≤
    (∏ a, D.p (l a)) *
      (∏ h ∈ range (i + 1), mass D.w (D.low (i + 1) q (h + 1)) ^ (i * D.M (h + 1))) := by
  have maps : ∀ a ∈ (univ : Finset I), l a - 1 ∈ range (i + 1) := by
    intro a _
    obtain ⟨_,_⟩ := hl a
    rw [mem_range]
    omega
  rw [← prod_fiberwise_of_maps_to (g := fun a => l a - 1) maps,
    ← prod_fiberwise_of_maps_to (g := fun a => l a - 1) maps (fun a => D.p (l a)),
    ← prod_mul_distrib, ← prod_mul_distrib]
  have hmass (a) := mass_le_one' D.nonneg D.total (D.low (i + 1) q a)
  apply prod_le_prod
  · intro h _
    exact mul_nonneg (prod_nonneg fun a _ =>
      add_nonneg (sub_nonneg.mpr (hmass _)) (D.prob_pos ((hl a).2.trans hi)).le)
      (pow_nonneg (mass_pos' D.nonneg _) _)
  · intro h hh
    let group := univ.filter fun a => l a - 1 = h
    have hprice := D.prob (h + 1) (by omega) (le_trans (mem_range.mp hh) hi)
    have he (a : I) (ha : a ∈ group) : l a = h + 1 := by
      have := (mem_filter.mp ha).2
      have := (hl a).1
      omega
    have haux := auxiliary_size hprice.1 (hprice.2.trans (by norm_num)) D.rows
      ((card_le_univ group).trans hn) (le_refl D.J)
    rw [prod_eq_pow_card (s := group) (b := 1 - mass D.w (D.low (i + 1) q (h + 1)) +
      D.p (h + 1)) (fun a ha => by rw [he a ha]),
      prod_eq_pow_card (s := group) (b := D.p (h + 1)) (fun a ha => by rw [he a ha])]
    have ht := one_scale (i := i) hprice.1 (sub_nonneg.mpr (hmass (h + 1)))
      (sub_le_self (1 : ℝ) (mass_pos' D.nonneg _)) haux.1 haux.2.1
    rw [sub_sub_cancel] at ht
    exact ht

/-- Multiplying by the selected listed prices avoids division by the
probability of a lower test, which is allowed to vanish. -/
theorem unexposed {i : ℕ} (hi : i + 1 ≤ D.L) (hn : Fintype.card I ≤ D.J)
    {l : I → ℕ} (hl : valid (i + 1) l) {s : Finset (I ⊕ D.Aux (i + 1))}
    (hs : s.card ≤ D.J) (q : D.K (i + 1)) :
    (∏ a ∈ s, D.listed l a) *
      (∏ a, if a ∈ s then 1 else mass D.w (D.test l q a)) ≤
    (∏ a, D.p (l a)) * (∏ h ∈ range (i + 1),
      mass D.w (D.low (i + 1) q (h + 1)) ^ (i * D.M (h + 1))) := by
  have hprod : (∏ a ∈ s, D.listed l a) = ∏ a, if a ∈ s then D.listed l a else 1 := by
    rw [← prod_filter, filter_mem_eq_inter, univ_inter]
  rw [hprod, ← prod_mul_distrib, Fintype.prod_sum_type]
  simp only [listed, test, Sum.elim_inl, Sum.elim_inr, ite_self, one_mul]
  refine le_trans ?_ (D.grouped hi q hn hl)
  refine mul_le_mul ?_ (D.lower_remaining q hs) ?_ ?_
  · apply prod_le_prod
    · intro a _
      split
      · exact mul_nonneg (D.prob_pos ((hl a).2.trans hi)).le zero_le_one
      · exact mul_nonneg zero_le_one (mass_pos' D.nonneg _)
    · intro a _
      split
      · rw [mul_one]
        exact le_add_of_nonneg_left (sub_nonneg.mpr (mass_le_one' D.nonneg D.total _))
      · rw [one_mul]
        exact D.mesh _ hi q _ (hl a).1 (hl a).2
  · apply prod_nonneg
    intro a _
    split
    · exact zero_le_one
    · exact mass_pos' D.nonneg _
  · exact prod_nonneg fun a _ =>
      add_nonneg (sub_nonneg.mpr (mass_le_one' D.nonneg D.total _))
        (D.prob_pos ((hl a).2.trans hi)).le

end SmoothedSDP.Multi.Process
