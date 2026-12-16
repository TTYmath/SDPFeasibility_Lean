import SmoothedSDP.HighNoHit

/-!
# Spanning by simultaneous small vectors

Maximize any functional vanishing on all short integer vectors on the
covering body. Rounding twice a maximizer gives a short integer vector.
The error is in the original body, so the maximum must have been zero.
-/

noncomputable section
namespace SmoothedSDP.Translation
open Module Submodule Finset
open scoped RealInnerProductSpace

variable {p q : ℕ} {R S H W budget : ℝ} {L : Submodule ℝ (E p)} {a e : E p}

theorem cover_span (hR : 0 < R) (hS : 0 < S)
    (hc : ∀ x ∈ L, ∃ z : Fin p → ℤ, eu z ∈ L ∧ ‖x - eu z‖ ≤ R ∧ |⟪a, x - eu z⟫| ≤ S) :
    ∃ r ≤ p, ∃ v : Fin r → Fin p → ℤ, span ℝ (Set.range (eu ∘ v)) = L ∧
      (∀ i, ‖eu (v i)‖ ≤ 3 * R) ∧ ∀ i, |⟪a, eu (v i)⟫| ≤ 3 * S := by
  classical
  let F := {x : E p | (∃ z, x = eu z) ∧ x ∈ slab L a (3*R) (3*S)}
  let U := span ℝ F
  have hu : U ≤ L := span_le.mpr (fun x hx => hx.2.1)
  have he : L ≤ U := by
    intro y hy
    let b := y - U.starProjection y
    have hb : b ∈ L := L.sub_mem hy (hu (U.starProjection_apply_mem y))
    have hb' : b ∈ Uᗮ := U.sub_starProjection_mem_orthogonal y
    obtain ⟨t,ht,hs⟩ := slab_absorbs hR hS hb a
    have hlin : Continuous (fun x : E p => ⟪b,x⟫) := continuous_const.inner continuous_id
    obtain ⟨x,⟨hx,hx₁,hx₂⟩,hmax⟩ :=
      (slab_compact L a R S).exists_isMaxOn ⟨_,hs⟩ hlin.abs.continuousOn
    obtain ⟨z,hz,hz₁,hz₂⟩ := hc ((2:ℝ) • x) (L.smul_mem _ hx)
    have hzu : eu z ∈ U := by
      apply subset_span
      refine ⟨⟨z,rfl⟩,hz,?_,?_⟩
      · have hz' := norm_sub_norm_le ((2:ℝ) • x - ((2:ℝ) • x - eu z)) ((2:ℝ) • x)
        rw [sub_sub_cancel,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
          norm_sub_rev] at hz'
        linarith
      · rw [inner_sub_right,real_inner_smul_right] at hz₂
        exact abs_le.mpr ⟨by linarith [abs_le.mp hz₂,abs_le.mp hx₂],
          by linarith [abs_le.mp hz₂,abs_le.mp hx₂]⟩
    have hm : |⟪b,(2:ℝ) • x - eu z⟫| ≤ |⟪b,x⟫| :=
      hmax ⟨L.sub_mem (L.smul_mem _ hx) hz,hz₁,hz₂⟩
    rw [inner_sub_right,(mem_orthogonal' U b).mp hb' _ hzu,sub_zero,
      real_inner_smul_right,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hm
    have ht' : |⟪b,t • b⟫| ≤ |⟪b,x⟫| := hmax hs
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,abs_of_nonneg (by positivity :
      0 ≤ t * ‖b‖^2)] at ht'
    have hb₀ : b = 0 := by
      by_contra h
      have : 0 < t * ‖b‖^2 := mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr h))
      linarith
    exact starProjection_eq_self_iff.mp (sub_eq_zero.mp hb₀).symm
  obtain ⟨T,hT,hsp,hli⟩ := exists_linearIndependent ℝ F
  haveI : Finite T := hli.finite
  letI := Fintype.ofFinite T
  let σ := (Fintype.equivFin T).symm
  have hd : Fintype.card T ≤ p := by
    rw [← finrank_span_eq_card hli]
    exact (span ℝ (Set.range (@Subtype.val _ (· ∈ T)))).finrank_le.trans_eq
      finrank_euclideanSpace_fin
  choose v hv using fun i => (hT (σ i).property).1
  have hv' : Set.range (eu ∘ v) = T := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      change eu (v i) ∈ T
      rw [← hv i]
      exact (σ i).property
    · intro hx
      obtain ⟨i,hi⟩ := σ.surjective ⟨x,hx⟩
      exact ⟨i,(hv i).symm.trans (congrArg Subtype.val hi)⟩
  refine ⟨_,hd,v,by rw [hv',hsp]; exact le_antisymm hu he,?_,?_⟩
  · intro i
    rw [← hv i]
    exact (hT (σ i).property).2.2.1
  · intro i
    rw [← hv i]
    exact (hT (σ i).property).2.2.2

theorem least_span (hL : Available W budget L) (hW : H = W ^ (1 / 100 : ℝ))
    (hH : 32 ≤ H) (hp : 0 < p) (hq : 0 < q)
    (he : e ∈ L) (hei : ∃ z, e = eu z) (ha : a ∈ L) (hae : ⟪a, e⟫ = 1) (han : ‖a‖ ≤ 1)
    (hen : 2 * p * (1 + ‖e‖) ≤ H ^ 4)
    (hmin : ∀ j : ℕ, 0 < j → j < q → ¬ Hit L a H j) :
    ∃ r ≤ p, ∃ v : Fin r → Fin p → ℤ, span ℝ (Set.range (eu ∘ v)) = L ∧
      (∀ i, ‖eu (v i)‖ ≤ 3 * ((p : ℝ)^2 * H ^ 29)) ∧
      ∀ i, |⟪a, eu (v i)⟫| ≤ 3 * ((p : ℝ)^2 * (H ^ 31 / q)) := by
  have hpos : 0 < H := by linarith
  have hg := least_polar hL hW hH hp hq he hei ha hae han hen hmin
  exact cover_span (by positivity) (by positivity) (slab_transfer hL (by positivity)
    (by positivity) hg)

end SmoothedSDP.Translation
