import SmoothedSDP.Sections
import SmoothedSDP.Cramer
import SmoothedSDP.MaxMinor
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Correcting a vector to annihilate a family of integer rows

Choose a basis from the given rows over the reals and use a nonsingular
integer minor on that basis. The correction changes only the selected
coordinates. Orthogonality extends from the basis to every original row.
-/

namespace SmoothedSDP.Lattice

open Matrix Submodule Module

variable {p k H : ℕ} {δ : ℝ}

/-- Real linear independence of the integer rows gives a nonsingular
square minor of full row size. Integer surjectivity is unnecessary. -/
theorem exists_nonsingular_columns (A : Matrix (Fin k) (Fin p) ℤ)
    (hA : LinearIndependent ℝ (A.map (Int.cast : ℤ → ℝ)).row) :
    ∃ e : Fin k ↪ Fin p, (A.submatrix id e).det ≠ 0 := by
  let M := A.map (Int.cast : ℤ → ℝ)
  have hs : Function.Surjective M.mulVec := by
    change Function.Surjective M.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_pi]
    exact hA.rank_matrix
  obtain ⟨T, hT⟩ := mulVec_surjective_iff_exists_right_inverse.mp hs
  have h : (M * T).det ≠ 0 := by rw [hT, det_one]; exact one_ne_zero
  rw [det_column_expansion] at h
  obtain ⟨f, _, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hn : (M.submatrix id f).det ≠ 0 := left_ne_zero_of_mul hf
  have hinj : Function.Injective f := by
    intro a b he
    by_contra hne
    exact hn (det_zero_of_column_eq hne (fun i => by simp only [submatrix_apply, he]))
  refine ⟨⟨f, hinj⟩, ?_⟩
  change (A.submatrix id f).det ≠ 0
  intro hzero
  apply hn
  change ((A.submatrix id f).map (Int.cast : ℤ → ℝ)).det = 0
  rw [← Int.cast_det, hzero, Int.cast_zero]

/-- A right inverse on independent rows with a uniform coordinate bound. -/
theorem correction_independent (A : Matrix (Fin k) (Fin p) ℤ)
    (hA : LinearIndependent ℝ (A.map (Int.cast : ℤ → ℝ)).row)
    (hH : 1 ≤ H) (hbox : ∀ i j, |A i j| ≤ (H : ℤ))
    (b : Fin k → ℝ) (hδ : 0 ≤ δ) (hb : ∀ i, |b i| ≤ δ) :
    ∃ u : Fin p → ℝ, (A.map (Int.cast : ℤ → ℝ)).mulVec u = b ∧
      ∀ i, |u i| ≤ ((k.factorial : ℝ) * (H : ℝ) ^ k) * δ := by
  obtain ⟨e, he⟩ := exists_nonsingular_columns A hA
  obtain ⟨x, hx, hx'⟩ := cramer_correction _ he hH (fun i j => hbox i (e j)) b hδ hb
  refine ⟨scatter e x, ?_, scatter_bound e x (by positivity) hx'⟩
  rw [mulVec_scatter]
  exact hx

/-- Replace v by a nearby vector orthogonal to all the small integer
rows with small residual. This includes the empty and zero-rank cases. -/
theorem correction (S : Set (Fin p → ℤ)) (v : Fin p → ℝ)
    (hH : 1 ≤ H) (hδ : 0 ≤ δ) (hbox : ∀ z ∈ S, ∀ i, |z i| ≤ (H : ℤ))
    (hd : ∀ z ∈ S, |realVec z ⬝ᵥ v| ≤ δ) :
    ∃ w : Fin p → ℝ, (∀ z ∈ S, realVec z ⬝ᵥ w = 0) ∧
      ∀ i, |v i - w i| ≤ ((p.factorial : ℝ) * (H : ℝ) ^ p) * δ := by
  let V := span ℝ (realVec '' S)
  let k := finrank ℝ V
  have hk : k ≤ p := by simpa only [finrank_pi, Fintype.card_fin] using V.finrank_le
  obtain ⟨f, hf, hspan, hli⟩ := exists_fun_fin_finrank_span_eq ℝ (realVec '' S)
  change ∀ i : Fin k, ∃ z ∈ S, realVec z = f i at hf
  choose z hz hz' using hf
  let A : Matrix (Fin k) (Fin p) ℤ := Matrix.of z
  let M := A.map (Int.cast : ℤ → ℝ)
  have hrow : M.row = f := funext hz'
  have hA : LinearIndependent ℝ M.row := hrow.symm ▸ hli
  have hb (i) : |(M *ᵥ v) i| ≤ δ := hd (z i) (hz i)
  obtain ⟨u, hu, hu'⟩ := correction_independent A hA hH
    (fun i => hbox (z i) (hz i)) (M *ᵥ v) hδ hb
  refine ⟨v - u, ?_, ?_⟩
  · intro a ha
    have hmem : realVec a ∈ span ℝ (Set.range M.row) := by
      rw [hrow, hspan]
      exact Submodule.subset_span (Set.mem_image_of_mem realVec ha)
    refine Submodule.span_induction (p := fun x _ => x ⬝ᵥ (v - u) = 0) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨i, rfl⟩
      rw [dotProduct_sub, sub_eq_zero]
      exact (congrFun hu i).symm
    · exact zero_dotProduct _
    · intro x y _ _ hx hy
      rw [add_dotProduct, hx, hy, add_zero]
    · intro c x _ hx
      rw [smul_dotProduct, hx, smul_zero]
  · intro i
    rw [Pi.sub_apply, sub_sub_cancel]
    refine (hu' i).trans (mul_le_mul_of_nonneg_right ?_ hδ)
    exact mul_le_mul (by exact_mod_cast Nat.factorial_le hk)
      (pow_le_pow_right₀ (by exact_mod_cast hH) hk) (by positivity) (by positivity)

end SmoothedSDP.Lattice
