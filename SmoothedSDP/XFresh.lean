import SmoothedSDP.XRow

/-!
# Fresh rows for the vector case

The forward test sees the projected direction rather than the original
contact vector. The reverse test sees only an approximation to the contact
matrix. In each case the approximation error fits inside the loss of
twenty precision units before applying Lemma 9.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Finset Contact Scales

variable {n m N ℓ s e u i p t H : ℕ} {W ξ α : ℝ}

private theorem xFresh_error {v v' : Fin p → ℝ}
    (hp : (p : ℝ) ≤ contactScale N ^ 2) (hH : (H : ℝ) ≤ 2 * (2 : ℝ) ^ N)
    (ht : 100 ≤ t)
    (hv : ∀ j, |v' j - v j| ≤ 2 * (precisionBase N ^ (t - 12))⁻¹)
    (y : Fin p → Fin H) (c : ℝ)
    (hy : |(∑ j, ((y j).val : ℝ) * v' j) - c| ≤ 4 * (precisionBase N ^ (t - 20))⁻¹) :
    |(∑ j, ((y j).val : ℝ) * v j) - c| ≤ (precisionBase N ^ (t - 40))⁻¹ := by
  let C := contactScale N
  let R := precisionBase N
  let r := (R ^ (t - 20))⁻¹
  have hr : 0 ≤ r := inv_nonneg.mpr (pow_nonneg
    (zero_lt_one.trans (precisionBase_gt_one N)).le _)
  have hc : 2 ≤ C := xScale_ge N
  have hR : 16 ≤ R := xBase_ge N
  have h₁ : (H : ℝ) ≤ C := by
    refine hH.trans (le_trans ?_ (xData_le N))
    rw [pow_succ']
  have h₂ : ∀ j, |v' j - v j| ≤ 2 * r := fun j =>
    (hv j).trans (mul_le_mul_of_nonneg_left (xRadius_mono N (by omega)) zero_le_two)
  have hd : |(∑ j, ((y j).val : ℝ) * v' j) - ∑ j, ((y j).val : ℝ) * v j| ≤ R * r := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin p, C * (2 * r) := by
        refine sum_le_sum fun j _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul ((Nat.cast_le.mpr (y j).isLt.le).trans h₁)
          (h₂ j) (abs_nonneg _) (zero_le_two.trans hc)
      _ = (p : ℝ) * (C * (2 * r)) := by simp
      _ ≤ C ^ 2 * (C * (2 * r)) := mul_le_mul_of_nonneg_right hp
        (mul_nonneg (zero_le_two.trans hc) (mul_nonneg zero_le_two hr))
      _ = 2 * C ^ 3 * r := by ring
      _ ≤ R * r := by
        apply mul_le_mul_of_nonneg_right _ hr
        exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 16)
          (pow_nonneg (zero_le_two.trans hc) _)) (xRoom N (by decide))
  refine le_trans (le_of_eq (congrArg abs (by ring : _ = _)))
    (((abs_sub _ _).trans (add_le_add hy hd)).trans ?_)
  calc
    _ = (4 + R) * r := by rw [add_mul]
    _ ≤ R ^ 2 * r := mul_le_mul_of_nonneg_right (by nlinarith only [hR]) hr
    _ = (precisionBase N ^ (t - 20 - 2))⁻¹ := xPow_shift N (by omega)
    _ ≤ _ := xRadius_mono N (by omega)

private theorem xFresh_aux {v v' : Fin p → ℝ} (hn : 2 ≤ n) (hnN : n ≤ N)
    (hp : p ≤ n ^ 2) (hp' : (p : ℝ) ≤ contactScale N ^ 2) (hℓ : ℓ ≤ N)
    (hW : (n : ℝ) ^ 200 ≤ (2 : ℝ) ^ ℓ)
    (hH : ((2 : ℝ) ^ ℓ) ^ (1 / 4 : ℝ) ≤ (H : ℝ)) (hH' : (H : ℝ) ≤ 2 * (2 : ℝ) ^ ℓ)
    (ht : 100 ≤ t) (hv : 1 ≤ ∑ j, v j ^ 2)
    (herr : ∀ j, |v' j - v j| ≤ 2 * (precisionBase N ^ (t - 12))⁻¹)
    (hpay : α ≤ profile ((2 : ℝ) ^ ℓ) v ((precisionBase N ^ (t - 41))⁻¹) + 6 / 100)
    (c : ℝ) :
    Grid.prob (fun y : Fin p → Fin H =>
      |(∑ j, ((y j).val : ℝ) * v' j) - c| ≤ 4 * (precisionBase N ^ (t - 20))⁻¹) ≤
      ((2 : ℝ) ^ ℓ) ^ (-α) := by
  have hw := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hℓ
  have h := lemma9 v 0 c hn hnN hp hW hw hH hH' (show 2 ≤ t - 40 by omega) hv
  simp only [Pi.zero_apply, zero_add, show t - 40 - 1 = t - 41 by omega] at h
  refine (Grid.prob_mono ?_).trans (h.trans ?_)
  · exact fun y => xFresh_error hp' (hH'.trans (mul_le_mul_of_nonneg_left hw zero_le_two))
      ht herr y c
  · apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
    rw [← neg_add']
    exact neg_le_neg hpay

/-- The price of both rounded tests is covered by the corresponding
competing profiles, even at the last stage. -/
private theorem xFresh_profile {v : ∀ k, Fin (widths n m k) → ℝ}
    (h : selected v W ξ n N m (false, s, e, u))
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hW : 1 < W)
    (hi : 1 ≤ i) (hiL : i ≤ levels m) :
    let β := beta W (false, s, e, u)
    let a := stageNat s (depth m) i
    100 ≤ a ∧ 100 ≤ s - a ∧
    phi β (depth m) i ≤ profile W (v false) ((precisionBase N ^ (a - 41))⁻¹) + 6 / 100 ∧
    psi β (depth m) i ≤ profile W (v true) ((precisionBase N ^ (s - a - 41))⁻¹) + 6 / 100 := by
  intro β a
  obtain ⟨hβ,hb⟩ := h.beta_bounds hW
  have hs : n ^ 100 ≤ s := h.2.1
  have ha : 100 ≤ a := by
    have hg := stageNat_gap hn hm hmn hs (i := i - 1) (by unfold levels at hiL; omega)
    rw [Nat.sub_add_cancel hi] at hg
    have h₀ : 100 ≤ n ^ 10 := (by decide : 100 ≤ 3 ^ 10).trans (Nat.pow_le_pow_left hn _)
    unfold a
    omega
  have hz : 100 ≤ s - a := stage_complement hn hm hmn hs hiL
  have hs' : 100 ≤ s := by omega
  have hs₀ : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hb' : β ≤ (n : ℝ) ^ 2 := by
    refine hb.trans (le_trans ?_ (by exact_mod_cast hmn : (m : ℝ) ≤ (n : ℝ) ^ 2))
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  have hsmall := rounding_small (n := n) (A := s) (by exact_mod_cast hn) hβ hb'
    (by exact_mod_cast hs)
  obtain ⟨_,_,_,_,_,_,_,_,_,hprof⟩ := h
  have hround : |(a : ℝ) - s * point (depth m) i| ≤ 100 := by
    rw [stageNat_cast hs']
    exact stage_rounding _ _ _
  refine ⟨ha,hz,?_,?_⟩
  · rw [phi, if_neg (by omega)]
    have hp := (hprof false (a - 41) (by omega) (by dsimp; omega)).1
    rw [Nat.cast_sub (by omega : 41 ≤ a), Nat.cast_ofNat] at hp
    apply exponent_rounding hs₀ hβ (point_bounds _ _).1 _ hround hsmall hp
    exact_mod_cast (show 41 ≤ a by omega)
  · have hrev : |((s - a : ℕ) : ℝ) - s * (1 - point (depth m) i)| ≤ 100 := by
      rw [Nat.cast_sub (by omega : a ≤ s), mul_sub, mul_one, sub_sub_sub_cancel_left,
        abs_sub_comm]
      exact hround
    have hp := (hprof true (s - a - 41) (by omega) (by dsimp; omega)).1
    rw [Nat.cast_sub (by omega : 41 ≤ s - a), Nat.cast_ofNat] at hp
    apply exponent_rounding hs₀ hβ (sub_nonneg.mpr (point_bounds _ _).2) _ hrev hsmall hp
    exact_mod_cast (show 41 ≤ s - a by omega)


/-- Entry errors in the symmetric trace coefficients may be doubled. -/
theorem xMatrixCoords_error {Y Y' : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    (hr : 0 ≤ r) (he : ∀ i j, |Y' i j - Y i j| ≤ r) (l : Fin (triangleDim n)) :
    |matrixCoords Y' l - matrixCoords Y l| ≤ 2 * r := by
  unfold matrixCoords
  generalize (Fintype.equivFin (Sym2 (Fin n))).symm l = c
  induction c using Sym2.ind with
  | _ i j =>
    change |(if i = j then Y' i j else Y' i j + Y' j i) -
        (if i = j then Y i j else Y i j + Y j i)| ≤ _
    rw [two_mul]
    split
    · exact (he i j).trans (le_add_of_nonneg_right hr)
    · rw [add_sub_add_comm]
      exact (abs_add_le _ _).trans (add_le_add (he i j) (he j i))

theorem xOrdinary_trace (z : Fin (triangleDim n) → ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    (ordinary z * Y).trace = ∑ j, z j * matrixCoords Y j := by
  rw [ordinary,Grid.trace_fromEntries,dotProduct,
    ← (Fintype.equivFin (Sym2 (Fin n))).symm.sum_comp]
  simp only [Equiv.apply_symm_apply, matrixCoords]

variable [NeZero n]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ j, (A j).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {w : Contacts hA h₀ b dual N ℓ}
variable {U : ↥(badGrid hA h₀ b dual N ℓ)} {Q : Matrix (Fin e) (Fin m) ℤ}

/-- Forward fresh-row estimate on the enlarged first grid, uniform over all centers. -/
theorem xContact.fresh_first (h : xContact w Q ξ s u U) {x₀ : Fin m → ℝ}
    (hp : CoefficientProjection Q (w U).x x₀ ((precisionBase N ^ s)⁻¹))
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2)
    (hnN : n ≤ N) (hmN : m ≤ N) (hℓ : ℓ ≤ N) (hW : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ)
    (hi : 1 ≤ i) (hiL : i ≤ levels m) (c : ℝ) :
    Grid.prob (fun y : Fin m → Fin (2 ^ ℓ + 2 * ⌈Real.sqrt (2 ^ ℓ : ℕ)⌉₊) =>
      |(∑ j, ((y j).val : ℝ) * x₀ j) - c| ≤ 4 * xFirstRadius N s m i) ≤
      ((2 : ℝ) ^ ℓ) ^ (-phi (beta ((2 : ℝ) ^ ℓ) (false, s, e, u)) (depth m) i) := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hw := (pow_le_pow_right₀ hn₁.le (show 200 ≤ 1000 by decide)).trans hW
  have hw₁ := (one_lt_pow₀ hn₁ (by decide : 200 ≠ 0)).trans_le hw
  obtain ⟨ha,_,hpay,_⟩ := xFresh_profile h.1 hn hm hmn hw₁ hi hiL
  have hsize : n ^ 17 ≤ (2 : ℕ) ^ ℓ := by
    exact_mod_cast (pow_le_pow_right₀ hn₁.le (show 17 ≤ 200 by decide)).trans hw
  obtain ⟨hlo,hhi⟩ := first_size (by omega : 2 ≤ n) hsize
  have hcast : ((2 ^ ℓ : ℕ) : ℝ) = (2 : ℝ) ^ ℓ := by simp
  replace hlo := le_trans (le_of_eq (congrArg (fun z : ℝ => z ^ (1 / 4 : ℝ)) hcast.symm)) hlo
  replace hhi := hhi.trans_eq (congrArg (fun z : ℝ => 2 * z) hcast)
  have hp' := (xDim_le hmN).trans (le_self_pow₀ (one_le_two.trans (xScale_ge N))
    (by decide : 2 ≠ 0))
  refine xFresh_aux (p := m) (v := (w U).x) (v' := x₀) (t := stageNat s (depth m) i)
     (by omega) hnN hmn hp' hℓ hw hlo hhi ha
    (directions_norm (w U) false) ?_ hpay c
  intro j
  rw [abs_sub_comm,two_mul]
  have h₁ := (stageNat_bounds hn hm hmn (show n ^ 100 ≤ s from h.1.2.1) hi hiL).2
  exact (projection_entry_le hp j).trans
    ((xRadius_mono N (show stageNat s (depth m) i - 12 ≤ s by omega)).trans
      (le_add_of_nonneg_right (inv_nonneg.mpr (pow_nonneg
        (zero_lt_one.trans (precisionBase_gt_one N)).le _))))

/-- Reverse fresh-row estimate for an approximate matrix, uniform over all centers. -/
theorem xContact.fresh_second (h : xContact w Q ξ s u U)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2)
    (hnN : n ≤ N) (hℓ : ℓ ≤ N) (hW : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ)
    (hi : 1 ≤ i) (hiL : i ≤ levels m) {Y' : Matrix (Fin n) (Fin n) ℝ}
    (he : ∀ a b, |Y' a b - (w U).Y a b| ≤
      (precisionBase N ^ (s - stageNat s (depth m) i - 12))⁻¹) (c : ℝ) :
    Grid.prob (fun y : Fin (triangleDim n) → Fin (secondWidth (2 ^ ℓ)) =>
      |(∑ j, ((y j).val : ℝ) * matrixCoords Y' j) - c| ≤ 4 * xSecondRadius N s m i) ≤
      ((2 : ℝ) ^ ℓ) ^ (-psi (beta ((2 : ℝ) ^ ℓ) (false, s, e, u)) (depth m) i) := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hw := (pow_le_pow_right₀ hn₁.le (show 200 ≤ 1000 by decide)).trans hW
  have hw₁ := (one_lt_pow₀ hn₁ (by decide : 200 ≠ 0)).trans_le hw
  obtain ⟨_,hz,_,hpay⟩ := xFresh_profile h.1 hn hm hmn hw₁ hi hiL
  obtain ⟨hlo,hhi⟩ := second_size (H := 2 ^ ℓ) (by omega : 2 ≤ n) (by push_cast; exact hw)
  push_cast at hlo hhi
  have hp : triangleDim n ≤ n ^ 2 := widths_le hmn true
  have hp' : (triangleDim n : ℝ) ≤ contactScale N ^ 2 :=
    le_trans (by exact_mod_cast hp : (triangleDim n : ℝ) ≤ (n : ℝ) ^ 2)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (xDim_le hnN) _)
  exact xFresh_aux (by omega) hnN hp hp' hℓ hw hlo hhi hz (directions_norm (w U) true)
    (xMatrixCoords_error (inv_nonneg.mpr (pow_nonneg
      (zero_lt_one.trans (precisionBase_gt_one N)).le _)) he) hpay c

end SmoothedSDP.Lattice
