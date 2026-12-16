import SmoothedSDP.Recursion

/-!
# Summing the choices and closing the multiscale induction

The proof of (64) does not assume that the fresh-row bound at the original
solution holds at the candidates. The unexposed auxiliary draws control that
loss. We use a single set of selected indices for both kinds of row.
-/
noncomputable section
namespace SmoothedSDP.Multi.Process
open Finset Real

variable {Ω I : Type} [Fintype Ω] (D : Process Ω)

theorem choices [Fintype I] [DecidableEq I] {i : ℕ} {F : ℝ} {C : ℕ}
    (hc : D.Geometry C) (hF : 0 ≤ F) (ih : D.Bound i F)
    (hi : i + 1 ≤ D.L) (hn : Fintype.card I ≤ D.J)
    {l : I → ℕ} (hl : valid (i + 1) l) (hd : D.d (i + 1) < D.J) :
    (∑ x, iid D.w x * D.value (i + 1) l x) ≤
      F * D.fees C * D.ratio i ^ D.d (i + 1) * D.price l := by
  obtain ⟨T, hT, ht, cover⟩ := hc (i + 1) (Nat.succ_pos _) hi hd I hn l hl
  let S := (univ : Finset (I ⊕ D.Aux (i + 1))).powerset.filter
    fun s => s.card ≤ D.d (i + 1)
  let A := fun (s : Finset (I ⊕ D.Aux (i + 1))) (x : I ⊕ D.Aux (i + 1) → Ω) =>
    ∃ q ∈ T s (fun a => x a.val), ∀ j, D.test l q j (x j)
  refine (D.enlarged (Nat.succ_pos _) l).trans ?_
  refine le_trans ?_ ((mass_union _ (iid_nonneg D.nonneg) S A).trans ?_)
  · apply mass_mono' (iid_nonneg D.nonneg)
    intro x hx
    obtain ⟨s,hs,hq⟩ := cover x hx
    exact ⟨s, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hs⟩,hq⟩
  let P := fun a => D.bonus I (i + 1) a
  let R := C * (F * (D.ratio i ^ D.d (i + 1) * D.price l))
  have hstep (s) (hs : s ∈ S) : mass (iid D.w) (A s) ≤ R * ∏ a ∈ s, P a :=
    D.fixed_selection hF ih hi hn hl s (mem_filter.mp hs).2 hd.le (T s) (hT s) (ht s)
  refine (sum_le_sum hstep).trans ?_
  rw [← mul_sum]
  have hpos (a) : 0 ≤ P a := (D.bonus_pos hi a).le
  have hR : 0 ≤ R := by
    have := (D.price_pos hi hl).le
    have := (zero_le_one.trans (D.ratio_ge hi))
    unfold R
    positivity
  have hsum := selection_sum P hpos (show 1 ≤ (D.L : ℝ) + 1 by simp) (D.bonus_sum hi hn)
  have hsub : S ⊆ univ.powerset.filter (fun s => s.card ≤ D.J) := by
    intro s hs
    exact mem_filter.mpr ⟨(mem_filter.mp hs).1, (mem_filter.mp hs).2.trans hd.le⟩
  refine (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => prod_nonneg fun a _ => hpos a)).trans hsum) hR).trans ?_
  unfold R fees
  exact le_of_eq (by ring)

/-- One step. Above dimension J we transfer the whole list and charge
an exponent of J. This also works for nonmonotone parameter counts. -/
theorem step {i : ℕ} {F : ℝ} {C : ℕ} (hc : D.Geometry C) (hC : 1 ≤ C)
    (hF : 0 ≤ F) (ih : D.Bound i F) (hi : i + 1 ≤ D.L) :
    D.Bound (i + 1) (F * D.fees C * D.ratio i ^ min D.J (D.d (i + 1))) := by
  intro I _ _ hn l hl hl'
  have hv : valid (i + 1) l := fun a => ⟨hl' a (Nat.succ_pos _),hl a⟩
  rcases lt_or_ge (D.d (i + 1)) D.J with hd | hd
  · rw [min_eq_right hd.le]
    exact D.choices hc hF ih hi hn hv hd
  rw [min_eq_left hd]
  refine le_trans (sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (D.move_value hi hv x) (iid_nonneg D.nonneg x)) ?_
  refine (D.prev_bound hF ih hi hn hv hn).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hF (D.fees_ge hC))
      (pow_nonneg (zero_le_one.trans (D.ratio_ge hi)) _)) (D.price_pos hi hv).le

def factor (C i : ℕ) : ℝ :=
  D.fees C ^ i * ∏ a ∈ range i, D.ratio a ^ min D.J (D.d (a + 1))

theorem factor_pos {C i : ℕ} (hC : 1 ≤ C) (hi : i ≤ D.L) : 0 ≤ D.factor C i := by
  apply mul_nonneg (pow_nonneg (zero_le_one.trans (D.fees_ge hC)) _)
  exact prod_nonneg fun _ ha => pow_nonneg
    (zero_le_one.trans (D.ratio_ge (le_trans (mem_range.mp ha) hi))) _

/-- Equation (64), with an explicit cost per stage. -/
theorem induction_bound {C i : ℕ} (hc : D.Geometry C) (hC : 1 ≤ C)
    (hi : i ≤ D.L) : D.Bound i (D.factor C i) := by
  induction i with
  | zero => simpa [factor] using D.zero_bound
  | succ i ih =>
    have hi' := Nat.le_of_succ_le hi
    have h := D.step hc hC (D.factor_pos hC hi') (ih hi') hi
    rw [show D.factor C (i + 1) =
        D.factor C i * D.fees C * D.ratio i ^ min D.J (D.d (i + 1)) by
      unfold factor
      rw [prod_range_succ, pow_succ]
      ring]
    exact h

/-- Telescoping at the initial list yields precisely the positive part
in the exponent in (61). -/
def gain (i : ℕ) : ℝ :=
  ∏ a ∈ range i, (D.p (a + 1) / D.p a) ^ (D.J - D.d (a + 1))

theorem telescope {C i : ℕ} (hi : i ≤ D.L) :
    D.factor C i * (D.p i) ^ D.J = D.fees C ^ i * D.gain i := by
  have he : D.p i = ∏ a ∈ range i, D.p (a + 1) / D.p a := by
    induction i with
    | zero => simp [D.start]
    | succ i ih =>
      have hi' := Nat.le_of_succ_le hi
      rw [prod_range_succ, ← ih hi', mul_div_cancel₀ _ (D.prob_pos hi').ne']
  unfold factor gain
  rw [he, mul_assoc, ← prod_pow, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro a ha
  have h₁ := D.prob_pos (le_trans (mem_range.mp ha) hi)
  have h₂ := D.prob_pos (le_trans (mem_range.mp ha).le hi)
  let z := D.p (a + 1) / D.p a
  have hz : z ≠ 0 := (div_pos h₁ h₂).ne'
  have hratio : D.ratio a = z⁻¹ := by rw [ratio, show z = _ from rfl, inv_div]
  rw [hratio, inv_pow]
  change (z ^ min D.J (D.d (a + 1)))⁻¹ * z ^ D.J = z ^ (D.J - D.d (a + 1))
  rw [← div_eq_inv_mul, div_eq_iff (pow_ne_zero _ hz), ← pow_add]
  congr 1
  omega

end SmoothedSDP.Multi.Process
