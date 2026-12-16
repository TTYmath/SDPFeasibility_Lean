import SmoothedSDP.XUnion

/-!
# The vector count with its original dependence on the selected cost

Keep the exact factor from the count of spaces through cancellation.
Only a later union over labels needs the estimate β ≤ ξ m.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Real Finset Module Contact

variable {n N m e A u : ℕ} {W B ξ : ℝ}

/-- The leading height power cancels exactly against the leading
probability exponent for a fixed space. -/
private theorem x_count_cancel {D β : ℝ} (hn : 2 ≤ n) (hW : 1 < W)
    (hD : 1 ≤ D) (hb : β = logb W D + 3 / 100 * (e : ℝ)) :
    ((n : ℝ) ^ (18 * e * m) * D ^ m * W ^ (β * e)) *
      ((n : ℝ) ^ ((B - 18) * e * m) * W ^ (-β * m - 3 / 100 * m + (B - 1) * β * e)) =
      (n : ℝ) ^ (B * e * m) * W ^ (-3 / 100 * e * m - 3 / 100 * m + B * β * e) := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hw₀ := zero_lt_one.trans hW
  have hdim : D ^ m = W ^ ((β - 3 / 100 * (e : ℝ)) * m) := by
    rw [hb, add_sub_cancel_right, rpow_mul_natCast hw₀.le,
      rpow_logb hw₀ hW.ne' (zero_lt_one.trans_le hD)]
  rw [hdim, ← rpow_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    mul_assoc ((n : ℝ) ^ ((18 : ℝ) * e * m)) _ (W ^ (β * e)),
    mul_mul_mul_comm, ← rpow_add hn₀, ← rpow_add hw₀, ← rpow_add hw₀]
  congr 2 <;> ring

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {S : Finset Ω}
variable {v : ↥S → ∀ k, Fin (widths n m k) → ℝ}

/-- Fixed-space estimate retaining the gain of 0.03 per index. -/
def FixedXGain (v : ↥S → ∀ k, Fin (widths n m k) → ℝ)
    (W ξ B : ℝ) (N A e u : ℕ) : Prop :=
  let a : Label := (false, A, e, u)
  let β := beta W a
  ∀ V : Submodule ℝ (Fin m → ℝ), RationalSpan V → finrank ℝ V = e →
    spaceHeight V = sqrt u →
    prob (part S (fun x => selected (v x) W ξ n N m a ∧
      coefficientDist (v x false) V ≤ (precisionBase N ^ A)⁻¹)) ≤
        (n : ℝ) ^ ((B - 18) * e * m) * W ^ (-β * m - 3 / 100 * m + (B - 1) * β * e)

theorem FixedXGain.weak (hf : FixedXGain v W ξ B N A e u) (hW : 1 ≤ W) :
    FixedX v W ξ B N A e u := by
  intro V hv he hd
  refine (hf V hv he hd).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hW ?_) (by positivity))
  exact add_le_add_left (sub_le_self _ (by positivity)) _

/-- Second row of the three-counts lemma, with A, e and β fixed, and
the union taken over all admissible spaces of height √u. -/
theorem FixedXGain.sharp (hf : FixedXGain v W ξ B N A e u) (hn : 2 ≤ n)
    (hm : m ≤ n ^ 2) (hW : 1 < W) :
    prob (part S (fun x => selected (v x) W ξ n N m (false, A, e, u))) ≤
      (n : ℝ) ^ (B * e * m) *
        W ^ (-3 / 100 * e * m - 3 / 100 * m + B * beta W (false, A, e, u) * e) := by
  classical
  let a : Label := (false, A, e, u)
  let G := fun x : ↥S => selected (v x) W ξ n N m a
  let C := (n : ℝ) ^ ((B - 18) * e * m) *
    W ^ (-beta W a * m - 3 / 100 * m + (B - 1) * beta W a * e)
  let F := fun V : Submodule ℝ (Fin m → ℝ) =>
    part S (fun x => G x ∧ coefficientDist (v x false) V ≤ (precisionBase N ^ A)⁻¹)
  have hw₀ := zero_lt_one.trans hW
  change prob (part S G) ≤ _
  rcases (part S G).eq_empty_or_nonempty with h | ⟨x,hx⟩
  · simp only [h, prob, card_empty, Nat.cast_zero, zero_div]
    positivity
  obtain ⟨_,hy,_⟩ := mem_image.mp hx
  obtain ⟨_,_,_,_,_,_,_,⟨Q,hQ,hD⟩,_⟩ := (mem_filter.mp hy).2
  have h₁ : 1 ≤ sqrt u := (one_le_height hQ.1).trans_eq hD
  have he : e ≤ m := rows_le_cols Q hQ.1
  have hlog : logb W (sqrt u) ≤ beta W a := le_add_of_nonneg_right (by positivity)
  obtain ⟨L,hL,hcover⟩ := count_x hn hm he h₁ hW hlog
  let I := L.filter (fun V => RationalSpan V ∧ finrank ℝ V = e ∧ spaceHeight V = sqrt u)
  have hc : part S G ⊆ ∅ ∪ I.biUnion F := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    have ht' : G t := (mem_filter.mp ht).2
    obtain ⟨_,_,_,_,_,_,_,⟨P,hP,hp⟩,_⟩ := ht'
    have hh : spaceHeight (realRowSpace P) = sqrt u := (spaceHeight_realRowSpace hP.1).trans hp
    have hr := realRowSpace_rational P
    have he' := finrank_realRowSpace hP.1
    have hbase := zero_lt_one.trans (precisionBase_gt_one N)
    have hr₀ : 0 ≤ (precisionBase N ^ A)⁻¹ := inv_nonneg.mpr (pow_nonneg hbase.le _)
    have hd := (admissible_iff_coefficientDist (Q := P) (v := v t false) hr₀).mp hP
    exact mem_union_right _ (mem_biUnion.mpr ⟨_, mem_filter.mpr
      ⟨hcover _ hr he' hh.le, hr, he', hh⟩, mem_part t ⟨(mem_filter.mp ht).2, hd.2⟩⟩)
  refine (prob_union_bound hc).trans ?_
  rw [show prob (∅ : Finset Ω) = 0 by simp [prob], zero_add]
  calc
    _ ≤ ∑ _V ∈ I, C := sum_le_sum fun V hV => by
      obtain ⟨_,hr,he',h⟩ := mem_filter.mp hV
      exact hf V hr he' h
    _ = (I.card : ℝ) * C := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_filter_le _ _)).trans hL)
      (show 0 ≤ C by unfold C; positivity)).trans_eq
        (x_count_cancel hn hW h₁ (show beta W a = logb W (sqrt u) + 3 / 100 * (e : ℝ) from rfl))

end SmoothedSDP.Lattice
