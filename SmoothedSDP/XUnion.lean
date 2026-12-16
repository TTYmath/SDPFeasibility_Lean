import SmoothedSDP.CountX
import SmoothedSDP.Cases
import SmoothedSDP.ContactDirections

/-!
# Summing over the optimal spaces in the vector case

Equation (28) cancels the leading exponent in the fixed-space estimate.
No assumption of uniqueness or independence of the optimizing space is used.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Real Finset Module Contact
variable {n N m e A u : ℕ} {W B ξ : ℝ}

private theorem count_times_fixed {D β : ℝ} (hn : 2 ≤ n) (hW : 1 < W)
    (hD : 1 ≤ D) (hb : β = logb W D + 3 / 100 * (e : ℝ))
    (hβ : β ≤ ξ * m) (hB : 0 ≤ B) :
    ((n : ℝ) ^ (18 * e * m) * D ^ m * W ^ (β * e)) *
      ((n : ℝ) ^ ((B - 18) * e * m) * W ^ (-β * m + (B - 1) * β * e)) ≤
      (n : ℝ) ^ (B * e * m) * W ^ ((B * ξ - 3 / 100) * e * m) := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hw₀ := zero_lt_one.trans hW
  have hdim : D ^ m = W ^ ((β - 3 / 100 * (e : ℝ)) * m) := by
    rw [hb, add_sub_cancel_right, rpow_mul_natCast hw₀.le,
      rpow_logb hw₀ hW.ne' (zero_lt_one.trans_le hD)]
  rw [hdim, ← rpow_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    mul_assoc ((n:ℝ) ^ ((18:ℝ) * e * m)) _ (W ^ (β * e)),
    mul_mul_mul_comm, ← rpow_add hn₀, ← rpow_add hw₀, ← rpow_add hw₀,
    show (18 : ℝ) * e * m + (B - 18) * e * m = B * e * m by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply rpow_le_rpow_of_exponent_le hW.le
  linarith only [mul_le_mul_of_nonneg_right hβ (show 0 ≤ B * (e : ℝ) by positivity)]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {S : Finset Ω}
variable {v : ↥S → ∀ k, Fin (widths n m k) → ℝ}

/-- Uniform estimate needed only for one fixed rational subspace.
The dimension, height, scale and position are all fixed outside the probability. -/
def FixedX (v : ↥S → ∀ k, Fin (widths n m k) → ℝ)
    (W ξ B : ℝ) (N A e u : ℕ) : Prop :=
  let a : Label := (false, A, e, u)
  let β := beta W a
  ∀ V : Submodule ℝ (Fin m → ℝ), RationalSpan V → finrank ℝ V = e →
    spaceHeight V = sqrt u →
    prob (part S (fun x => selected (v x) W ξ n N m a ∧
      coefficientDist (v x false) V ≤ (precisionBase N ^ A)⁻¹)) ≤
        (n : ℝ) ^ ((B - 18) * e * m) * W ^ (-β * m + (B - 1) * β * e)

theorem FixedX.bound (hf : FixedX v W ξ B N A e u) (hn : 2 ≤ n)
    (hm : m ≤ n ^ 2) (hW : 1 < W) (hB : 0 ≤ B) :
    prob (part S (fun x => selected (v x) W ξ n N m (false,A,e,u))) ≤
      (n : ℝ) ^ (B * e * m) * W ^ ((B * ξ - 3 / 100) * e * m) := by
  classical
  let a : Label := (false,A,e,u)
  let G := fun x : ↥S => selected (v x) W ξ n N m a
  let F := fun V : Submodule ℝ (Fin m → ℝ) =>
    part S (fun x => G x ∧ coefficientDist (v x false) V ≤ (precisionBase N ^ A)⁻¹)
  let C := (n : ℝ) ^ ((B - 18) * e * m) *
    W ^ (-beta W a * m + (B - 1) * beta W a * e)
  have hw₀ := zero_lt_one.trans hW
  change prob (part S G) ≤ _
  rcases (part S G).eq_empty_or_nonempty with h | ⟨x,hx⟩
  · rw [h,prob,card_empty,Nat.cast_zero,zero_div]
    positivity
  obtain ⟨y,hy,_⟩ := mem_image.mp hx
  obtain ⟨_,_,_,_,_,hb,_,⟨Q,hQ,hD⟩,_⟩ := (mem_filter.mp hy).2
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
      ((Nat.cast_le.mpr (card_filter_le _ _)).trans hL) (show 0 ≤ C by unfold C; positivity)).trans
        (count_times_fixed hn hW h₁ (show beta W a = logb W (sqrt u) + 3/100 * (e:ℝ) from rfl)
          hb.le hB)

end SmoothedSDP.Lattice
