import SmoothedSDP.KernelSplit

/-!
# Completing an expansive kernel basis

Append an orthonormal basis of the orthogonal complement of the given
columns. Pythagoras controls the total coefficient length for every vector,
including when either summand is zero dimensional.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Module
open scoped InnerProductSpace

variable {e p : ℕ} {W : ℝ} {Q : Matrix (Fin e) (Fin p) ℤ}
  {B : Matrix (Fin p) (Fin (p - e)) ℤ}

private theorem kernel_injective (h : KernelBasis W Q B) :
    Function.Injective (toReal B).toLin' := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  rw [Matrix.toLin'_apply] at hx
  have hs : (∑ k, x k ^ 2) = 0 := le_antisymm (by simpa [hx] using h.expansive x)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  funext k
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hs k (Finset.mem_univ k))

/-- Complete the original integer columns without changing their order.
Each vector admits coordinates with no increase in Euclidean length. -/
theorem KernelBasis.complete (h : KernelBasis W Q B) (he : e ≤ p) :
    ∃ T : Matrix (Fin p) (Fin (p - e) ⊕ Fin e) ℝ,
      (∀ i j, T i (.inl j) = toReal B i j) ∧
      ∀ x : Fin p → ℝ, ∃ y, T *ᵥ y = x ∧ (∑ k, (y k) ^ 2) ≤ ∑ i, (x i) ^ 2 := by
  let E : (Fin p → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
    (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm
  let D := E.toLinearMap.comp (toReal B).toLin'
  let V := LinearMap.range D
  have hD : Function.Injective D := E.injective.comp (kernel_injective h)
  have hV : finrank ℝ V = p - e := by
    rw [show V = LinearMap.range D from rfl, LinearMap.finrank_range_of_inj hD,
      finrank_pi, Fintype.card_fin]
  have hd : finrank ℝ Vᗮ = e := by
    have hp := V.finrank_add_finrank_orthogonal
    rw [hV, finrank_euclideanSpace_fin] at hp
    omega
  let b := (stdOrthonormalBasis ℝ Vᗮ).reindex (finCongr hd)
  let g : (Fin e → ℝ) →ₗ[ℝ] Vᗮ :=
    b.repr.symm.toLinearEquiv.toLinearMap.comp (WithLp.linearEquiv 2 ℝ (Fin e → ℝ)).symm.toLinearMap
  let f := E.symm.toLinearMap.comp (Vᗮ.subtype.comp g)
  refine ⟨Matrix.fromCols (toReal B) (LinearMap.toMatrix' f), fun _ _ => rfl, ?_⟩
  intro x
  have hx : E x ∈ V ⊔ Vᗮ := by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]
    exact Submodule.mem_top
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hu
  let c : Fin e → ℝ := (b.repr ⟨v, hv⟩).ofLp
  have hc : f c = E.symm v := by
    have hg : g c = ⟨v, hv⟩ := b.repr.symm_apply_apply ⟨v, hv⟩
    exact congrArg (fun y : Vᗮ => E.symm y.val) hg
  refine ⟨Sum.elim a c, ?_, ?_⟩
  · rw [Matrix.fromCols_mulVec, LinearMap.toMatrix'_mulVec]
    change toReal B *ᵥ a + f c = x
    apply E.injective
    rw [map_add, hc, E.apply_symm_apply, show E (toReal B *ᵥ a) = u from ha, huv]
  · have hu' : (∑ k, a k ^ 2) ≤ ‖u‖ ^ 2 := by
      rw [← ha]
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      exact h.expansive a
    have hv' : (∑ k, c k ^ 2) = ‖v‖ ^ 2 := by
      have hnorm := congrArg (fun t : ℝ => t ^ 2) (b.repr.norm_map ⟨v, hv⟩)
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at hnorm
      exact hnorm
    have hsum := norm_add_sq_eq_norm_sq_add_norm_sq_real
      (Submodule.inner_right_of_mem_orthogonal hu hv)
    simp only [huv, ← sq] at hsum
    rw [Fintype.sum_sum_type]
    refine (add_le_add hu' hv'.le).trans_eq (hsum.symm.trans ?_)
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rfl

end SmoothedSDP.Lattice
