import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
# A large square minor of a surjective integer matrix

We prove Cauchy–Binet with all ordered choices of columns. A repeated
column contributes zero. Each choice of distinct columns occurs once for
every permutation. This suffices for the maximal minor bound without an
ordering convention for subsets.
-/

namespace SmoothedSDP.Lattice

open Matrix Finset Equiv

section CauchyBinet

variable {I K R : Type*} [DecidableEq I] [Fintype I] [Fintype K] [CommRing R]

/-- Expand the columns of a rectangular product in the determinant. -/
theorem det_column_expansion (Q : Matrix I K R) (T : Matrix K I R) :
    (Q * T).det = ∑ f : I → K, (Q.submatrix id f).det * ∏ i, T (f i) i := by
  calc
    _ = ∑ f : I → K, ∑ σ : Perm I, ((Perm.sign σ : ℤ) : R) *
        ∏ i, Q (σ i) (f i) * T (f i) i := by
      simp only [det_apply', mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ]
      rw [sum_comm]
    _ = _ := by
      simp only [det_apply', submatrix_apply, id_eq, prod_mul_distrib, Finset.sum_mul, mul_assoc]

/-- Cauchy–Binet summed over ordered choices of columns. -/
theorem ordered_cauchy_binet (Q : Matrix I K R) (T : Matrix K I R) :
    (Fintype.card (Perm I) : R) * (Q * T).det =
      ∑ f : I → K, (Q.submatrix id f).det * (T.submatrix f id).det := by
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const, det_column_expansion Q T]
  simp_rw [det_apply' (T.submatrix _ id), Finset.mul_sum]
  rw [sum_comm (f := fun (f : I → K) (σ : Perm I) =>
    (Q.submatrix id f).det * (((Perm.sign σ : ℤ) : R) * ∏ i, (T.submatrix f id) (σ i) i))]
  refine sum_congr rfl fun σ _ => ?_
  rw [← (σ.symm.arrowCongr (Equiv.refl K)).sum_comp
    (fun f => (Q.submatrix id f).det * ∏ i, T (f i) i)]
  apply sum_congr rfl
  intro f _
  change ((Q.submatrix id f).submatrix id σ).det * (∏ i, T (f (σ i)) i) =
    (Q.submatrix id f).det * (((Perm.sign σ : ℤ) : R) * ∏ i, T (f (σ i)) i)
  rw [det_permute', mul_comm _ (Q.submatrix id f).det, mul_assoc]

/-- The Gram determinant as an ordered sum of squares. -/
theorem gram_sum_squares (Q : Matrix I K R) :
    (Fintype.card (Perm I) : R) * (Q * Qᵀ).det =
      ∑ f : I → K, (Q.submatrix id f).det ^ 2 := by
  rw [ordered_cauchy_binet]
  apply sum_congr rfl
  intro f _
  rw [← transpose_submatrix, det_transpose, sq]

end CauchyBinet

variable {j p : ℕ}

/-- A surjective integer matrix has a square minor of full row size
with nonzero determinant. -/
theorem exists_nonzero_minor (Q : Matrix (Fin j) (Fin p) ℤ)
    (hs : Function.Surjective Q.mulVec) :
    ∃ f : Fin j → Fin p, (Q.submatrix id f).det ≠ 0 := by
  obtain ⟨T, hT⟩ := mulVec_surjective_iff_exists_right_inverse.mp hs
  have h : (Q * T).det ≠ 0 := by rw [hT, det_one]; exact one_ne_zero
  rw [det_column_expansion] at h
  obtain ⟨f, _, hf⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨f, left_ne_zero_of_mul hf⟩

private theorem injective_of_minor {Q : Matrix (Fin j) (Fin p) ℤ}
    {f : Fin j → Fin p} (hf : (Q.submatrix id f).det ≠ 0) : Function.Injective f := by
  intro a b hab
  by_contra h
  apply hf
  exact det_zero_of_column_eq h (fun i => by simp only [submatrix_apply, hab])

theorem rows_le_cols (Q : Matrix (Fin j) (Fin p) ℤ)
    (hs : Function.Surjective Q.mulVec) : j ≤ p := by
  obtain ⟨f, hf⟩ := exists_nonzero_minor Q hs
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f (injective_of_minor hf)

theorem gram_det_ge_one (Q : Matrix (Fin j) (Fin p) ℤ)
    (hs : Function.Surjective Q.mulVec) : 1 ≤ (Q * Qᵀ).det := by
  obtain ⟨f, hf⟩ := exists_nonzero_minor Q hs
  have hpos : 0 < (Fintype.card (Perm (Fin j)) : ℤ) * (Q * Qᵀ).det := by
    rw [gram_sum_squares]
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨f, mem_univ _, sq_pos_of_ne_zero hf⟩
  exact Int.add_one_le_of_lt (pos_of_mul_pos_right hpos (by positivity))

/-- A minor of maximal absolute determinant controls the Gram determinant.
The ordered sum uses at most p^j terms, including repetitions. -/
theorem max_minor_sq (Q : Matrix (Fin j) (Fin p) ℤ)
    (hs : Function.Surjective Q.mulVec) :
    ∃ e : Fin j ↪ Fin p, let A := Q.submatrix id e
      A.det ≠ 0 ∧ (∀ f : Fin j → Fin p, (Q.submatrix id f).det ^ 2 ≤ A.det ^ 2) ∧
        (Q * Qᵀ).det ≤ (p : ℤ) ^ j * A.det ^ 2 := by
  obtain ⟨f, hf⟩ := exists_nonzero_minor Q hs
  obtain ⟨g, _, hg⟩ := exists_max_image univ
    (fun g : Fin j → Fin p => (Q.submatrix id g).det ^ 2) ⟨f, mem_univ _⟩
  have hn : (Q.submatrix id g).det ≠ 0 := by
    have h := (sq_pos_of_ne_zero hf).trans_le (hg f (mem_univ _))
    intro hzero
    simp [hzero] at h
  refine ⟨⟨g, injective_of_minor hn⟩, hn, fun a => hg a (mem_univ a), ?_⟩
  calc
    (Q * Qᵀ).det ≤ (Fintype.card (Perm (Fin j)) : ℤ) * (Q * Qᵀ).det :=
      le_mul_of_one_le_left (zero_le_one.trans (gram_det_ge_one Q hs))
        (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Perm (Fin j))))
    _ = ∑ a : Fin j → Fin p, (Q.submatrix id a).det ^ 2 := gram_sum_squares Q
    _ ≤ ∑ _ : Fin j → Fin p, (Q.submatrix id g).det ^ 2 := sum_le_sum hg
    _ = (p : ℤ) ^ j * (Q.submatrix id g).det ^ 2 := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, Nat.cast_pow]

/-- Large minor bound with a whole exponent, including the empty row case. -/
theorem max_minor (Q : Matrix (Fin j) (Fin p) ℤ)
    (hs : Function.Surjective Q.mulVec) :
    ∃ e : Fin j ↪ Fin p, let A := Q.submatrix id e
      A.det ≠ 0 ∧ Real.sqrt (((Q * Qᵀ).det : ℤ) : ℝ) ≤
        (p : ℝ) ^ j * (A.det.natAbs : ℝ) := by
  obtain ⟨e, hn, _, h⟩ := max_minor_sq Q hs
  let A := Q.submatrix id e
  have hcard : 0 < p ^ j := by
    haveI : Nonempty (Fin j → Fin p) := ⟨e⟩
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      (Fintype.card_pos : 0 < Fintype.card (Fin j → Fin p))
  have hpow : 1 ≤ (p : ℤ) ^ j := by exact_mod_cast (show 1 ≤ p ^ j from hcard)
  have h' : (Q * Qᵀ).det ≤ ((p : ℤ) ^ j * (A.det.natAbs : ℤ)) ^ 2 := by
    rw [mul_pow, Int.natCast_natAbs, sq_abs]
    exact h.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hpow (by decide)) (sq_nonneg _))
  refine ⟨e, hn, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  simpa only [Int.cast_pow, Int.cast_mul, Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr h'

end SmoothedSDP.Lattice
