import SmoothedSDP.Remainder

/-!
# The induction in equation (64)

A list is represented by an arbitrary finite type I and a scale function l.
The selected subset itself becomes the index type for the preceding level.
-/
noncomputable section
namespace SmoothedSDP.Multi.Process
open Finset Real
variable {Ω I : Type} [Fintype Ω] (D : Process Ω)

/-- One factor per selected observation that moves to the preceding scale. -/
def ratio (i : ℕ) := D.p i / D.p (i + 1)

theorem ratio_ge {i : ℕ} (hi : i + 1 ≤ D.L) : 1 ≤ D.ratio i :=
  (one_le_div (D.prob_pos hi)).mpr (D.decreasing i hi)

def price [Fintype I] (l : I → ℕ) := ∏ a, D.p (l a)

theorem price_pos [Fintype I] {i : ℕ} (hi : i ≤ D.L) {l : I → ℕ}
    (hl : valid i l) : 0 < D.price l :=
  prod_pos fun a _ => D.prob_pos ((hl a).2.trans hi)

/-- The same bound works when every listed observation must be passed
down because the parameter count already exceeds the number of rows. -/
theorem price_step [Fintype I] {i n : ℕ} (hi : i + 1 ≤ D.L) (hn : Fintype.card I ≤ n)
    {l : I → ℕ} (hl : valid (i + 1) l) :
    D.price (fun a => min (l a) i) ≤ D.ratio i ^ n * D.price l := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (D.ratio_ge hi) hn)
    (D.price_pos hi hl).le)
  have heq : D.ratio i ^ Fintype.card I = ∏ _a : I, D.ratio i := by simp
  unfold price
  rw [heq, ← prod_mul_distrib]
  apply prod_le_prod
  · exact fun a _ => (D.prob_pos (le_trans (min_le_left _ _) ((hl a).2.trans hi))).le
  · intro a _
    change D.p (min (l a) i) ≤ _
    by_cases ha : l a ≤ i
    · rw [min_eq_left ha]
      exact le_mul_of_one_le_left (D.prob_pos ((hl a).2.trans hi)).le (D.ratio_ge hi)
    · have := (hl a).2
      rw [show l a = i + 1 by omega, min_eq_right (Nat.le_succ i), ratio,
        div_mul_cancel₀ _ (D.prob_pos hi).ne']

def Bound (i : ℕ) (F : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I ≤ D.J → ∀ l : I → ℕ,
    (∀ a, l a ≤ i) → (∀ a, 1 ≤ i → 1 ≤ l a) →
    (∑ x, iid D.w x * D.value i l x) ≤ F * D.price l

theorem zero_bound : D.Bound 0 1 := by
  intro I _ _ _ l hl _
  have he (a) := Nat.eq_zero_of_le_zero (hl a)
  simp only [value, if_true, mul_one, price, he, D.start, prod_const_one]
  exact (iid_sum I D.total).le

theorem prev_bound [Fintype I] [DecidableEq I] {i : ℕ} {F : ℝ} (hF : 0 ≤ F)
    (ih : D.Bound i F) (hi : i + 1 ≤ D.L) (hn : Fintype.card I ≤ D.J)
    {l : I → ℕ} (hl : valid (i + 1) l) {n : ℕ} (hcard : Fintype.card I ≤ n) :
    (∑ x, iid D.w x * D.value i (fun a => min (l a) i) x) ≤
      F * (D.ratio i ^ n * D.price l) :=
  (ih I hn _ (fun _ => min_le_right _ _) (fun a h => le_min (hl a).1 h)).trans
    (mul_le_mul_of_nonneg_left (D.price_step hi hcard hl) hF)

/-- The mass of a single selection pays only its auxiliary prices after
the listed prices have been recombined. -/
theorem fixed_selection [Fintype I] [DecidableEq I] {i : ℕ} {F : ℝ} {C : ℕ}
    (hF : 0 ≤ F) (ih : D.Bound i F) (hi : i + 1 ≤ D.L) (hn : Fintype.card I ≤ D.J)
    {l : I → ℕ} (hl : valid (i + 1) l)
    (s : Finset (I ⊕ D.Aux (i + 1))) (hs : s.card ≤ D.d (i + 1)) (hd : D.d (i + 1) ≤ D.J)
    (T : (↥s → Ω) → Finset (D.K (i + 1))) (hc : ∀ y, (T y).card ≤ C)
    (ht : ∀ y, ∀ q ∈ T y, ∀ a : ↥s, D.up (i + 1) q (D.label l a.val) (y a)) :
    mass (iid D.w) (fun x => ∃ q ∈ T (fun a => x a.val), ∀ j, D.test l q j (x j)) ≤
      C * (F * (D.ratio i ^ D.d (i + 1) * D.price l)) * (∏ a ∈ s, D.bonus I (i + 1) a) := by
  let old : ↥s → ℕ := fun a => D.label l a.val
  let new := fun a => min (old a) i
  have hold : valid (i + 1) old := fun a => D.label_valid hl a.val
  let cost := ∏ a ∈ s, D.listed l a
  have hcost : 0 < cost := prod_pos fun a _ => D.listed_pos hi hl a
  have hp := D.price_pos hi hl
  have hcard : Fintype.card ↥s ≤ D.d (i + 1) := (Fintype.card_coe s).le.trans hs
  have hpast := D.prev_bound hF ih hi (hcard.trans hd) hold hcard
  have splitprice : D.price old = cost * (∏ a ∈ s, D.bonus I (i + 1) a) := by
    unfold price old cost
    rw [← prod_mul_distrib, ← prod_coe_sort s]
    exact prod_congr rfl (fun (a : ↥s) _ => D.price_split l a.val)
  let R := fun y => D.price l * D.value i new y / cost
  have hr (y) : 0 ≤ R y := div_nonneg (mul_nonneg hp.le (D.value_nonneg _ _ _)) hcost.le
  have hb (y) (q) (hq : q ∈ T y) :
      (∏ j, if j ∈ s then 1 else mass D.w (D.test l q j)) ≤ R y := by
    unfold R
    rw [le_div_iff₀ hcost, mul_comm]
    exact (D.unexposed hi hn hl (hs.trans hd) q).trans
      (mul_le_mul_of_nonneg_left (D.move_weight hi hold q (ht y q hq)) hp.le)
  refine (expose D.nonneg s (D.test l) T R hc hr hb).trans ?_
  have hsumeq : (∑ y, iid D.w y * R y) =
      (D.price l / cost) * (∑ y, iid D.w y * D.value i new y) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    unfold R
    ring
  rw [hsumeq]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpast
    (div_nonneg hp.le hcost.le)) (by positivity : 0 ≤ (C : ℝ))).trans ?_
  rw [splitprice]
  apply le_of_eq
  field_simp

/-- Total price of listed and auxiliary positions before summing over
selections. Listing all original positions at unit cost allows one powerset. -/
theorem bonus_sum {i : ℕ} (hi : i ≤ D.L) [Fintype I] (hn : Fintype.card I ≤ D.J) :
    (∑ a, D.bonus I i a) ≤ 3 * D.J * ((D.L : ℝ) + 1) ^ 2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [bonus, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_mul]
  have haux (h : Fin i) (_ : h ∈ univ) :
      (i : ℝ) * D.M (h.val + 1) * D.p (h.val + 1) ≤ i * (3 * (D.J : ℝ)) := by
    have hh := D.prob (h.val + 1) (Nat.succ_pos _) (le_trans h.isLt hi)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (auxiliary_size hh.1 (hh.2.trans (by norm_num)) D.rows (le_refl D.J) (le_refl D.J)).2.2
      (by positivity)
  refine le_trans (add_le_add (Nat.cast_le.mpr hn) (sum_le_sum haux)) ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hi' : (i : ℝ) ≤ D.L := by exact_mod_cast hi
  have hs : (i : ℝ) ^ 2 ≤ (D.L : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hi' _
  nlinarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) D.J),
    Nat.cast_nonneg (α := ℝ) D.J, show 0 ≤ (D.J : ℝ) * D.L by positivity]

def fees (C : ℕ) : ℝ :=
  C * (((D.L : ℝ) + 1) ^ (2 * D.J) * exp (3 * D.J))

theorem fees_ge {C : ℕ} (hC : 1 ≤ C) : 1 ≤ D.fees C := by
  have hc : (1 : ℝ) ≤ C := by exact_mod_cast hC
  exact one_le_mul_of_one_le_of_one_le hc
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp))
      (Real.one_le_exp_iff.mpr (by positivity)))

end SmoothedSDP.Multi.Process
