import SmoothedSDP.LabelCount
import SmoothedSDP.Successive

/-!
# Integer labels from a maximal square minor

A maximal absolute determinant minor gives coordinates of modulus at most one
for every column by Cramer's rule. The integer images of the unit box are
therefore enough to encode all the columns. Their count depends on the
height of the row lattice.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Finset Equiv

variable {e p n : ℕ} {W : ℝ}

open Classical in
/-- Integer points in the image of the closed unit box. The row sums of
absolute values give a finite search range, also for a singular matrix. -/
def labelBox (K : Matrix (Fin e) (Fin e) ℤ) : Finset (Fin e → ℤ) :=
  (Fintype.piFinset (fun i => Icc (-(∑ j, |K i j|)) (∑ j, |K i j|))).filter
    (fun z => ∃ x : Fin e → ℝ, toReal K *ᵥ x = realVec z ∧ ∀ j, |x j| ≤ 1)

theorem mem_labelBox (K : Matrix (Fin e) (Fin e) ℤ) (z : Fin e → ℤ) :
    z ∈ labelBox K ↔ ∃ x : Fin e → ℝ, toReal K *ᵥ x = realVec z ∧ ∀ j, |x j| ≤ 1 := by
  classical
  rw [labelBox, mem_filter]
  refine ⟨And.right, fun hz => ⟨?_, hz⟩⟩
  obtain ⟨x, hx, hb⟩ := hz
  apply Fintype.mem_piFinset.mpr
  intro i
  rw [mem_Icc, ← abs_le, ← Int.cast_le (R := ℝ), Int.cast_abs, Int.cast_sum]
  change |realVec z i| ≤ _
  rw [← hx, Matrix.mulVec, dotProduct]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul, Int.cast_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb j)

theorem labelBox_card (K : Matrix (Fin e) (Fin e) ℤ) (hK : K.det ≠ 0) :
    ((labelBox K).card : ℝ) ≤ 3 ^ e * |(K.det : ℝ)| :=
  label_count_box K hK _ fun z => (mem_labelBox K z).mp

/-- Each injective choice of columns occurs with all `e!` orderings in
the ordered Cauchy–Binet sum. Their equal squared determinants suffice
to bound the absolute determinant of the minor by the lattice height. -/
theorem abs_det_minor_le_height (Q : Matrix (Fin e) (Fin p) ℤ)
    (hQ : Function.Surjective Q.mulVec) (f : Fin e ↪ Fin p) :
    |((Q.submatrix id f).det : ℝ)| ≤ height Q := by
  let g : Perm (Fin e) ↪ (Fin e → Fin p) :=
    ⟨fun σ => f ∘ σ, by
      intro a b h
      apply Equiv.ext
      intro i
      exact f.injective (congrFun h i)⟩
  let R := toReal Q
  let K := R.submatrix id f
  have heq (σ : Perm (Fin e)) : (R.submatrix id (g σ)).det ^ 2 = K.det ^ 2 := by
    change (K.submatrix id σ).det ^ 2 = _
    rw [← sq_abs, det_permute', abs_mul, abs_unit_intCast, one_mul, sq_abs]
  apply (sq_le_sq₀ (abs_nonneg _) (zero_le_one.trans (one_le_height hQ))).mp
  rw [sq_abs, Int.cast_det, height_sq hQ]
  change K.det ^ 2 ≤ (R * Rᵀ).det
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (Perm (Fin e)) : ℝ) by positivity)
  rw [gram_sum_squares]
  calc
    _ = ∑ a ∈ univ.map g, (R.submatrix id a).det ^ 2 := by
      rw [sum_map]
      simp only [heq, sum_const, card_univ, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

/-- Cramer's rule bounds the coordinates of every column in the basis
determined by a maximal minor. Replacing a column gives another minor,
possibly one with repeated columns. -/
theorem col_mem_labelBox_of_max (Q : Matrix (Fin e) (Fin p) ℤ) (f : Fin e ↪ Fin p)
    (hk : (Q.submatrix id f).det ≠ 0)
    (hmax : ∀ g : Fin e → Fin p, (Q.submatrix id g).det ^ 2 ≤ (Q.submatrix id f).det ^ 2)
    (i : Fin p) : Q.col i ∈ labelBox (Q.submatrix id f) := by
  let K := Q.submatrix id f
  let M := toReal K
  have hn : M.det ≠ 0 := (Int.cast_det (R := ℝ) K).symm.trans_ne (Int.cast_ne_zero.mpr hk)
  rw [mem_labelBox]
  refine ⟨M.det⁻¹ • M.cramer (realVec (Q.col i)), ?_, ?_⟩
  · rw [mulVec_smul, mulVec_cramer, inv_smul_smul₀ hn]
  intro j
  let g := Function.update (⇑f) j i
  have he : M.updateCol j (realVec (Q.col i)) = toReal (Q.submatrix id g) := by
    ext a b
    by_cases hb : b = j
    · subst b
      simp [g, realVec, toReal]
    · rw [updateCol_ne hb]
      simp only [g, Function.update_of_ne hb, M, toReal, K, map_apply, submatrix_apply]
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, inv_mul_eq_div, div_le_iff₀ (abs_pos.mpr hn),
    one_mul, cramer_apply, he, show (toReal (Q.submatrix id g)).det =
      ((Q.submatrix id g).det : ℝ) from (Int.cast_det _).symm,
    show M.det = (K.det : ℝ) from (Int.cast_det _).symm]
  exact_mod_cast sq_le_sq.mp (hmax g)

/-- Restricting rows to an injective choice of coordinates shortens them. -/
theorem rowLength_minor (Q : Matrix (Fin e) (Fin p) ℤ) (f : Fin e ↪ Fin p) (i : Fin e) :
    rowLength ((Q.submatrix id f) i) ≤ rowLength (Q i) := by
  unfold rowLength
  apply Real.sqrt_le_sqrt
  calc
    _ = ∑ a ∈ univ.map f, (Q i a : ℝ) ^ 2 := by rw [sum_map]; rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

/-- A cost of `3e/100` in the exponent absorbs the dimension factor. -/
theorem labelBox_power {D : ℝ} (hn : 2 ≤ n) (hW : (n : ℝ) ^ 400 ≤ W) (hD : 0 < D) :
    (n : ℝ) ^ (2 * e) * D ≤ W ^ (Real.logb W D + 3 / 100 * (e : ℝ)) := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  have hw : 1 < W := (one_lt_pow₀ hn₁ (by decide : (400 : ℕ) ≠ 0)).trans_le hW
  have hw₀ := zero_lt_one.trans hw
  have hbase : (n : ℝ) ^ 2 ≤ W ^ (3 / 100 : ℝ) := by
    apply le_trans _ (Real.rpow_le_rpow (by positivity) hW (by norm_num : (0 : ℝ) ≤ 3 / 100))
    rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn₁.le (by norm_num)
  rw [pow_mul, Real.rpow_add hw₀, Real.rpow_logb hw₀ hw.ne' hD, Real.rpow_mul_natCast hw₀.le,
    mul_comm D]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase _) hD.le

/-- One short square matrix determines a box containing all column labels.
Both the height bound and the profile bound are uniform over the original
ambient dimension. -/
theorem label_box (Q : Matrix (Fin e) (Fin p) ℤ) (hQ : Function.Surjective Q.mulVec)
    (hn : 2 ≤ n) (_hp : p ≤ n ^ 2) (hW : (n : ℝ) ^ 400 ≤ W)
    (hshort : (∏ i, rowLength (Q i)) ≤ (n : ℝ) ^ (7 * e) * height Q) :
    ∃ f : Fin e ↪ Fin p, let K := Q.submatrix id f
      K.det ≠ 0 ∧ (∀ i, 1 ≤ rowLength (K i)) ∧
      (∏ i, rowLength (K i)) ≤ (n : ℝ) ^ (7 * e) * height Q ∧
      (∀ i, Q.col i ∈ labelBox K) ∧
      ((labelBox K).card : ℝ) ≤ (n : ℝ) ^ (2 * e) * height Q ∧
      ((labelBox K).card : ℝ) ≤ W ^ (Real.logb W (height Q) + 3 / 100 * (e : ℝ)) := by
  obtain ⟨f, hk, hmax, _⟩ := max_minor_sq Q hQ
  let K := Q.submatrix id f
  have hlen (i : Fin e) : 1 ≤ rowLength (K i) := by
    apply one_le_rowLength
    intro hzero
    exact hk (det_eq_zero_of_row_eq_zero i (fun j => congrFun hzero j))
  have hprod : (∏ i, rowLength (K i)) ≤ ∏ i, rowLength (Q i) :=
    prod_le_prod (fun i _ => zero_le_one.trans (hlen i)) (fun i _ => rowLength_minor Q f i)
  have hcard : ((labelBox K).card : ℝ) ≤ (n : ℝ) ^ (2 * e) * height Q := by
    have hthree : (3 : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast (show 3 ≤ n ^ 2 from (show 3 ≤ (2 : ℕ) ^ 2 by decide).trans
        (Nat.pow_le_pow_left hn 2))
    rw [pow_mul]
    exact (labelBox_card K hk).trans (mul_le_mul (pow_le_pow_left₀ (by norm_num) hthree e)
      (abs_det_minor_le_height Q hQ f) (abs_nonneg _) (by positivity))
  exact ⟨f, hk, hlen, hprod.trans hshort, col_mem_labelBox_of_max Q f hk hmax, hcard,
    hcard.trans (labelBox_power hn hW (zero_lt_one.trans_le (one_le_height hQ)))⟩

/-- Lift every allowed label back through the full matrix by extending the
coordinates of the square minor by zero. -/
theorem labelBox_lift (Q : Matrix (Fin e) (Fin p) ℤ) (f : Fin e ↪ Fin p)
    (z : Fin e → ℤ) (hz : z ∈ labelBox (Q.submatrix id f)) :
    ∃ y : Fin p → ℝ, toReal Q *ᵥ y = realVec z ∧ ∀ i, |y i| ≤ 1 := by
  obtain ⟨x, hx, hb⟩ := (mem_labelBox _ _).mp hz
  exact ⟨scatter f x, (mulVec_scatter (toReal Q) f x).trans hx, scatter_bound f x zero_le_one hb⟩

/-- Differences between any two labels admit lifts bounded by two, as
required in the restriction estimate for short intervals. -/
theorem labelBox_sub_lift (Q : Matrix (Fin e) (Fin p) ℤ) (f : Fin e ↪ Fin p)
    (z w : Fin e → ℤ) (hz : z ∈ labelBox (Q.submatrix id f))
    (hw : w ∈ labelBox (Q.submatrix id f)) :
    ∃ y : Fin p → ℝ, toReal Q *ᵥ y = realVec (z - w) ∧ ∀ i, |y i| ≤ 2 := by
  obtain ⟨x, hx, hb⟩ := labelBox_lift Q f z hz
  obtain ⟨u, hu, hc⟩ := labelBox_lift Q f w hw
  refine ⟨x - u, by rw [mulVec_sub, hx, hu, realVec_sub], fun i => ?_⟩
  exact (abs_sub (x i) (u i)).trans ((add_le_add (hb i) (hc i)).trans (by norm_num))

end SmoothedSDP.Lattice
