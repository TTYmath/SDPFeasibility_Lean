import SmoothedSDP.HighCount

/-!
# Selecting one profitable translation letter

Truncate the countably many scales at the largest one needed by a finite
set of witnesses. The ratio sum on that finite alphabet is at most 1/5.
Consequently a single nonempty label class pays for four times the input
count after reserving the stopping exponent.
-/

noncomputable section
namespace SmoothedSDP.Translation
open Real Finset

variable {Ω ι : Type*} [Fintype ι] {W : ℕ}

/-- A weighted union bound, with slack to guarantee nonemptiness even
for a label of zero weight. -/
private theorem select_weighted [DecidableEq Ω] (S : Finset Ω) (hS : S.Nonempty)
    (T : ι → Finset Ω) (hc : S ⊆ univ.biUnion T)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1 / 5) :
    ∃ i, (T i).Nonempty ∧ 4 * (S.card : ℝ) * w i ≤ ((T i).card : ℝ) := by
  have htot : (S.card : ℝ) ≤ ∑ i, ((T i).card : ℝ) := by
    exact_mod_cast (card_le_card hc).trans card_biUnion_le
  have h₀ : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
  have hex : ∃ i, 4 * (S.card : ℝ) * w i < ((T i).card : ℝ) := by
    by_contra! h
    have hg := htot.trans (sum_le_sum (fun i _ => h i))
    rw [← mul_sum] at hg
    linarith only [h₀, hg, mul_le_mul_of_nonneg_left hs h₀.le]
  obtain ⟨i,hi⟩ := hex
  have hp := lt_of_le_of_lt (mul_nonneg (by positivity) (hw i)) hi
  exact ⟨i,card_pos.mp (by exact_mod_cast hp),hi.le⟩

private theorem letter_gain (hW : 1 < (W : ℝ)) {q : ℝ} (hq : 0 < q) :
    (W : ℝ) ^ ((logb W q + 18 / 100) / 2) =
      (rootW W ^ 9 * q * sqrt q)⁻¹ * (rootW W ^ 18 * q ^ 2) := by
  have hw₀ := zero_lt_one.trans hW
  have hH : 0 < rootW W := rpow_pos_of_pos hw₀ _
  have hs := sqrt_pos.mpr hq
  have he : (W : ℝ) ^ ((logb W q + 18 / 100) / 2) = rootW W ^ 9 * sqrt q := by
    rw [show (logb W q + 18 / 100) / 2 =
      1 / 100 * (↑(9 : ℕ) : ℝ) + logb W q * (1 / 2) by norm_num; ring,
      rpow_add hw₀, rpow_mul_natCast hw₀.le, rpow_mul hw₀.le,
      rpow_logb hw₀ hW.ne' hq, sqrt_eq_rpow, rootW]
  rw [he, ← div_eq_inv_mul, eq_div_iff (by positivity)]
  calc
    _ = rootW W ^ 18 * q * (sqrt q) ^ 2 := by ring
    _ = _ := by rw [sq_sqrt hq.le]; ring

/-- Choose a common pivot/orientation label and a common positive scale
q, without any a priori upper bound on q. -/
theorem select_letter (S : Finset Ω) (hS : S.Nonempty) (hW : 1 < (W : ℝ))
    (hsize : 15 * (Fintype.card ι : ℝ) ≤ rootW W ^ 9) (P : ι → ℕ → Ω → Prop)
    (h : ∀ u ∈ S, ∃ i q, 0 < q ∧ P i q u) :
    ∃ i q, ∃ T : Finset Ω, 0 < q ∧ T.Nonempty ∧ T ⊆ S ∧ (∀ u ∈ T, P i q u) ∧
      4 * (S.card : ℝ) * (W : ℝ) ^ ((logb W q + 18 / 100) / 2) ≤
        (T.card : ℝ) * ⌈rootW W ^ 18 * (q : ℝ) ^ 2⌉₊ := by
  classical
  letI : Nonempty ↥S := hS.to_subtype
  choose i q hq hp using fun u : ↥S => h u.val u.property
  obtain ⟨u,hu⟩ := Finite.exists_max q
  let Q := q u
  let T := fun a : ι × Fin Q => S.filter (P a.1 (a.2.val + 1))
  have hc : S ⊆ univ.biUnion T := by
    intro x hx
    let v : ↥S := ⟨x,hx⟩
    have hv := hq v
    have hv' : q v ≤ Q := hu v
    refine mem_biUnion.mpr ⟨(i v,⟨q v - 1,by omega⟩),mem_univ _,mem_filter.mpr ⟨hx,?_⟩⟩
    change P (i v) (q v - 1 + 1) v.val
    rw [Nat.sub_add_cancel hv]
    exact hp v
  have hH : 0 < rootW W := rpow_pos_of_pos (zero_lt_one.trans hW) _
  obtain ⟨a,ha,hgain⟩ := select_weighted S hS T hc _
    (fun _ => by positivity) (label_ratio Q hH hsize)
  refine ⟨a.1,a.2.val + 1,T a,by omega,ha,filter_subset _ _,fun _ hz =>
    (mem_filter.mp hz).2,?_⟩
  rw [Nat.cast_add, Nat.cast_one, letter_gain hW (by positivity), ← mul_assoc]
  exact mul_le_mul hgain (Nat.le_ceil _) (by positivity) (Nat.cast_nonneg _)

end SmoothedSDP.Translation
