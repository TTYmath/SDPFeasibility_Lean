import SmoothedSDP.Successive

/-!
# Counting ordered integer bases by dyadic row lengths

Round each row length up to a power of two and keep only the tuples
whose product is at most 2^e T. Every row in a given tuple lies in an
integer box. Independence is unnecessary for this upper bound.
-/

namespace SmoothedSDP.Lattice

open Finset
noncomputable section

variable {e m : ℕ} {T : ℝ}

/-- The interval of possible integer entries for one row. -/
private def dyadicInterval (k : ℕ) := Finset.Icc (-((2 : ℤ) ^ k)) (2 ^ k)

private theorem dyadicInterval_card (k : ℕ) :
    ((dyadicInterval k).card : ℝ) ≤ 3 * (2 : ℝ) ^ k := by
  have hk : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by decide)
  have h : (dyadicInterval k).card ≤ 3 * (2 : ℕ) ^ k := by
    rw [dyadicInterval, Int.card_Icc, Int.toNat_le]
    push_cast
    omega
  exact_mod_cast h

private def dyadicBox (r : Fin e → ℕ) : Finset (Matrix (Fin e) (Fin m) ℤ) :=
  (Fintype.piFinset (fun i => Fintype.piFinset
    (fun _ : Fin m => dyadicInterval (r i)))).image Matrix.of

private theorem dyadicBox_card (r : Fin e → ℕ)
    (hr : (∏ i, (2 : ℝ) ^ r i) ≤ 2 ^ e * T) :
    ((dyadicBox (m := m) r).card : ℝ) ≤ ((6 : ℝ) ^ e * T) ^ m := by
  unfold dyadicBox
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  simp only [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
    Nat.cast_prod, Nat.cast_pow]
  rw [prod_pow]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ ∏ i, (3 : ℝ) * 2 ^ r i :=
      prod_le_prod (fun _ _ => by positivity) (fun i _ => dyadicInterval_card _)
    _ = 3 ^ e * ∏ i, (2 : ℝ) ^ r i := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    _ ≤ 3 ^ e * (2 ^ e * T) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num

private theorem dyadic_round {x : ℝ} (hx : 1 ≤ x) (hxT : x ≤ T) :
    ∃ k : Fin (⌈Real.logb 2 T⌉₊ + 1), x ≤ (2 : ℝ) ^ k.val ∧
      (2 : ℝ) ^ k.val ≤ 2 * x := by
  have hx' := zero_lt_one.trans_le hx
  have h : ⌈Real.logb 2 x⌉₊ ≤ ⌈Real.logb 2 T⌉₊ :=
    Nat.ceil_mono (Real.logb_le_logb_of_le (by norm_num) hx' hxT)
  refine ⟨⟨_, Nat.lt_succ_of_le h⟩, ?_, ?_⟩
  · rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) hx').mp (Nat.le_ceil _)
  · rw [← Real.rpow_natCast]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) hx)).le).trans ?_
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_logb (by norm_num) (by norm_num) hx', Real.rpow_one, mul_comm]

/-- A finite list containing every ordered matrix of integer rows of
length at least one with product of row lengths at most T. -/
theorem count_bases (hT : 1 ≤ T) :
    ∃ S : Finset (Matrix (Fin e) (Fin m) ℤ),
      (S.card : ℝ) ≤ ((⌈Real.logb 2 T⌉₊ + 1 : ℕ) : ℝ) ^ e * ((6 : ℝ) ^ e * T) ^ m ∧
      ∀ B, (∀ i, 1 ≤ rowLength (B i)) → (∏ i, rowLength (B i)) ≤ T → B ∈ S := by
  classical
  let D := ⌈Real.logb 2 T⌉₊ + 1
  let G := univ.filter (fun r : Fin e → Fin D => (∏ i, (2 : ℝ) ^ (r i).val) ≤ 2 ^ e * T)
  let boxes := fun r : Fin e → Fin D => dyadicBox (m := m) (fun i => (r i).val)
  refine ⟨G.biUnion boxes, ?_, ?_⟩
  · have hT₀ := zero_lt_one.trans_le hT
    have hG : (G.card : ℝ) ≤ (D : ℝ) ^ e := by
      simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using
        (Nat.cast_le (α := ℝ)).mpr (card_le_univ G)
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _ ∈ G, ((6 : ℝ) ^ e * T) ^ m :=
        sum_le_sum fun r hr => dyadicBox_card _ (mem_filter.mp hr).2
      _ = (G.card : ℝ) * ((6 : ℝ) ^ e * T) ^ m := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hG (by positivity)
  · intro B hB hprod
    have hle (i) : rowLength (B i) ≤ T := by
      apply le_trans _ hprod
      rw [← prod_erase_mul _ _ (mem_univ i)]
      exact le_mul_of_one_le_left (zero_le_one.trans (hB i)) (one_le_prod (fun j _ => hB j))
    choose r hr hr' using (fun i => dyadic_round (hB i) (hle i))
    refine mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · calc
        _ ≤ ∏ i, 2 * rowLength (B i) :=
          prod_le_prod (fun _ _ => by positivity) (fun i _ => hr' i)
        _ = 2 ^ e * ∏ i, rowLength (B i) := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
        _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
    · refine mem_image.mpr ⟨B, Fintype.mem_piFinset.mpr ?_, rfl⟩
      intro i
      apply Fintype.mem_piFinset.mpr
      intro j
      apply mem_Icc.mpr
      apply abs_le.mp
      have h := (entry_le_rowLength (B i) j).trans (hr i)
      exact_mod_cast h

end
end SmoothedSDP.Lattice
