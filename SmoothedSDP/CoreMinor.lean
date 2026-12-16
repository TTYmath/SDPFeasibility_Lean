import SmoothedSDP.MinorSize
import SmoothedSDP.CompleteKernel
import SmoothedSDP.SelectedColumns

/-!
# Independent columns from a completed kernel basis

The completion is fixed before seeing the contact. Only the finite
choice of the minor may depend on the pivot matrix.
-/
noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Finset

variable {n N e p r : ℕ} {W : ℝ}
variable {Q : Matrix (Fin e) (Fin p) ℤ} {B : Matrix (Fin p) (Fin (p - e)) ℤ}

structure Completes (B : Matrix (Fin p) (Fin (p - e)) ℤ)
    (T : Matrix (Fin p) (Fin (p - e) ⊕ Fin e) ℝ) : Prop where
  rank : e ≤ p
  left : ∀ i j, T i (.inl j) = toReal B i j
  lift : ∀ x : Fin p → ℝ, ∃ y, T *ᵥ y = x ∧ (∑ k, (y k)^2) ≤ ∑ i, (x i)^2

theorem KernelBasis.completion (h : KernelBasis W Q B) (he : e ≤ p) :
    ∃ T : Matrix (Fin p) (Fin (p - e) ⊕ Fin e) ℝ, Completes (e := e) B T := by
  obtain ⟨T,hl,ht⟩ := h.complete he
  exact ⟨T,he,hl,ht⟩

variable {L M : Matrix (Fin n) (Fin n) ℝ}
variable {B₀ : Matrix (Fin (triangleDim n)) (Fin (triangleDim n - e)) ℤ}
variable {T : Matrix (Fin (triangleDim n)) (Fin (triangleDim n - e) ⊕ Fin e) ℝ}

theorem Completes.restrict (h : Completes (e := e) B₀ T) (r : ℕ)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    (coreOp r L * T).submatrix id Sum.inl = coreOp r L * toReal B₀ := by
  ext i j
  simp only [submatrix_apply, id_eq, Matrix.mul_apply, h.left]

theorem Completes.unit_preimage (h : Completes (e := e) B₀ T)
    (hML : M * L = 1) (hM : ∀ i j, |M i j| ≤ (2 : ℝ) ^ n) (i : Core n r) :
    ∃ y, (coreOp r L * T) *ᵥ y = Pi.single i 1 ∧ ∀ k, |y k| ≤ minorBudget n := by
  obtain ⟨x,hx,hb⟩ := coreOp_surj hML hM i
  obtain ⟨y,hy,hq⟩ := h.lift x
  refine ⟨y, by rw [← Matrix.mulVec_mulVec, hy, hx], ?_⟩
  intro k
  have hd : triangleDim n ≤ n ^ 2 := Contact.widths_le (Nat.zero_le _) true
  let a := (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * n)
  have hb' : (Fintype.card (Fin (triangleDim n)) : ℝ) ≤ (n : ℝ) ^ 4 := by
    rw [Fintype.card_fin]
    exact_mod_cast hd.trans (show n^2 ≤ n^4 by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · exact Nat.pow_le_pow_right h (by decide))
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_iff.mpr ⟨by unfold minorBudget; positivity,?_⟩
  calc
    _ ≤ ∑ j, (y j)^2 := single_le_sum (fun j _ => sq_nonneg (y j)) (mem_univ k)
    _ ≤ _ := hq
    _ ≤ ∑ _j : Fin (triangleDim n), a ^ 2 := by
      refine sum_le_sum fun j _ => ?_
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb j) 2
    _ = (Fintype.card (Fin (triangleDim n)) : ℝ) * a ^ 2 := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ 4 * a ^ 2 := mul_le_mul_of_nonneg_right hb' (sq_nonneg _)
    _ = _ := by unfold a minorBudget; ring

/-- Equation (45) with explicit exponent 8 n³, and the size bounds for K. -/
theorem Completes.core_minor (h : Completes (e := e) B₀ T)
    (hn : 2 ≤ n) (hnN : n ≤ N) (hr : r ≤ n)
    (hML : M * L = 1) (hM : ∀ i j, |M i j| ≤ (2 : ℝ) ^ n) :
    ∃ f : Core n r ↪ Fin (triangleDim n - e) ⊕ Fin e,
      GoodMinor n N ((coreOp r L * T).submatrix id f) ∧
      coreSize n r ≤ (selectedCols f).card + e ∧ (selectedCols f).card ≤ coreSize n r := by
  have hd : triangleDim n ≤ n ^ 2 := Contact.widths_le (Nat.zero_le _) true
  have hI : Fintype.card (Core n r) ≤ n ^ 2 := by
    rw [card_Core hr]
    have := coreSize_add_tail hr
    omega
  have hK : Fintype.card (Fin (triangleDim n - e) ⊕ Fin e) ≤ n ^ 2 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.sub_add_cancel h.rank]
    exact hd
  obtain ⟨f,hf⟩ := select_minor hn hnN hK hI (coreOp r L * T) (h.unit_preimage hML hM)
  rw [← card_Core hr]
  exact ⟨f,hf,card_le_selectedCols_add f,card_selectedCols_le f⟩

end SmoothedSDP.Lattice
