import SmoothedSDP.CoreOperator

/-!
# Separating the selected columns from the fixed part

A square minor can contain columns of the original operator and columns
appended in the completion. The latter have coefficient zero in the input.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Finset

variable {I : Type} {d e : ℕ}

/-- Coefficients of the minor in its own column order. -/
def pickCols (f : I ↪ Fin d ⊕ Fin e) (z : Fin d → ℝ) : I → ℝ :=
  fun i => Sum.elim z (fun _ => 0) (f i)

variable [Fintype I]

/-- The original columns which occur in the selected minor. -/
def selectedCols (f : I ↪ Fin d ⊕ Fin e) : Finset (Fin d) :=
  univ.filter fun j => Sum.inl j ∈ univ.map f

theorem mem_selectedCols {f : I ↪ Fin d ⊕ Fin e} {j : Fin d} :
    j ∈ selectedCols f ↔ Sum.inl j ∈ Set.range f := by
  simp [selectedCols, Set.mem_range]

/-- At most e selected columns can come from the completion. -/
theorem card_le_selectedCols_add (f : I ↪ Fin d ⊕ Fin e) :
    Fintype.card I ≤ (selectedCols f).card + e := by
  have h : univ.map f ⊆ (selectedCols f).disjSum univ := by
    rintro (j | j) hj
    · exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _, hj⟩)
    · exact inr_mem_disjSum.mpr (mem_univ _)
  simpa only [card_map, card_univ, card_disjSum, Fintype.card_fin] using card_le_card h

theorem card_selectedCols_le (f : I ↪ Fin d ⊕ Fin e) :
    (selectedCols f).card ≤ Fintype.card I := by
  have h : (selectedCols f).map Function.Embedding.inl ⊆ univ.map f := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hj).2
  simpa only [card_map, card_univ] using card_le_card h

/-- The coefficients left after removing the selected columns. -/
def omitCols (f : I ↪ Fin d ⊕ Fin e) (z : Fin d → ℝ) : Fin d → ℝ :=
  fun j => if j ∈ selectedCols f then 0 else z j

theorem omitCols_of_mem {f : I ↪ Fin d ⊕ Fin e} {j : Fin d}
    (hj : j ∈ selectedCols f) (z : Fin d → ℝ) : omitCols f z j = 0 :=
  if_pos hj

theorem omitCols_of_notMem {f : I ↪ Fin d ⊕ Fin e} {j : Fin d}
    (hj : j ∉ selectedCols f) (z : Fin d → ℝ) : omitCols f z j = z j :=
  if_neg hj

/-- The fixed part is unchanged when the selected coordinates are varied. -/
theorem omitCols_congr {f : I ↪ Fin d ⊕ Fin e} {z z' : Fin d → ℝ}
    (h : ∀ j, j ∉ selectedCols f → z j = z' j) : omitCols f z = omitCols f z' := by
  funext j
  by_cases hj : j ∈ selectedCols f
  · rw [omitCols_of_mem hj, omitCols_of_mem hj]
  · rw [omitCols_of_notMem hj, omitCols_of_notMem hj, h j hj]

/-- Equation (46). The actual operator splits into its fixed part and
the selected square minor applied to the remaining coefficients. -/
theorem selected_cols (F : Matrix I (Fin d ⊕ Fin e) ℝ) (f : I ↪ Fin d ⊕ Fin e)
    (z : Fin d → ℝ) :
    F.submatrix id Sum.inl *ᵥ z = F.submatrix id Sum.inl *ᵥ omitCols f z +
      F.submatrix id f *ᵥ pickCols f z := by
  funext i
  have h : (∑ j, F i (f j) * pickCols f z j) =
      ∑ k : Fin d ⊕ Fin e, F i k * Sum.elim (fun j => z j - omitCols f z j) (fun _ => 0) k := by
    apply Fintype.sum_of_injective f f.injective
    · rintro (j | j) hj
      · have hn : j ∉ selectedCols f := mt mem_selectedCols.mp hj
        simp [omitCols_of_notMem hn]
      · simp
    · intro j
      unfold pickCols
      cases hj : f j with
      | inl k =>
        have hk : k ∈ selectedCols f := mem_selectedCols.mpr ⟨j, hj⟩
        simp [omitCols_of_mem hk]
      | inr k => rfl
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, sum_const_zero, add_zero, mul_sub,
    sum_sub_distrib] at h
  simp only [Pi.add_apply, mulVec, dotProduct, submatrix_apply, id_eq, h, add_sub_cancel]

end SmoothedSDP.Lattice
