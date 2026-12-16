import SmoothedSDP.Lagrange

/-!
# Degrees of the multiplier equations

A coordinate derivative never increases a monomial exponent. Renaming the
variables preserves both block degrees. Multiplication by one multiplier
costs one degree only in the complementary block. Subtracting an arbitrary
target after extending coefficients to the reals adds only a constant.
-/

namespace SmoothedSDP.Roots
open Finset MvPolynomial
variable {σ τ R : Type*} [CommSemiring R]

/-- Every exponent in a derivative lies below a source exponent, even
if some coefficients vanish or derivatives cancel. -/
theorem pderiv_exponent_le (p : MvPolynomial σ R) (j : σ) {b : σ →₀ ℕ}
    (hb : b ∈ (pderiv j p).support) : ∃ a ∈ p.support, b ≤ a := by
  classical
  rw [← support_sum_monomial_coeff p, map_sum] at hb
  obtain ⟨a, ha, hd⟩ := mem_biUnion.mp (MvPolynomial.support_sum hb)
  rw [pderiv_monomial] at hd
  have he : b = a - Finsupp.single j 1 := mem_singleton.mp (support_monomial_subset hd)
  exact ⟨a, ha, he.le.trans tsub_le_self⟩

variable [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

/-- Renaming embeds the point variables in the left summand. All new
coordinates in the right summand have exponent zero. -/
theorem rename_block_sums (S : Finset σ) {p : MvPolynomial σ R} {b : σ ⊕ τ →₀ ℕ}
    (hb : b ∈ (rename Sum.inl p).support) :
    let B := S.image (Sum.inl : σ → σ ⊕ τ)
    ∃ a ∈ p.support, (∑ j ∈ B, b j) = (∑ j ∈ S, a j) ∧
      (∑ j ∈ Bᶜ, b j) = (∑ j ∈ Sᶜ, a j) := by
  intro B
  rw [support_rename_of_injective Sum.inl_injective] at hb
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
  let c := Finsupp.mapDomain (Sum.inl : σ → σ ⊕ τ) a
  have hc (j : σ) : c (Sum.inl j) = a j := Finsupp.mapDomain_apply Sum.inl_injective a j
  have hzero (i : τ) : c (Sum.inr i) = 0 :=
    Finsupp.mapDomain_notin_range a _ (by simp)
  have hS : (∑ j ∈ B, c j) = ∑ j ∈ S, a j := by
    unfold B
    rw [sum_image Sum.inl_injective.injOn]
    exact sum_congr rfl (fun j _ => hc j)
  have hall : (∑ j, c j) = ∑ j, a j := by
    rw [Fintype.sum_sum_type]
    simp only [hc, hzero, sum_const_zero, add_zero]
  refine ⟨a, ha, hS, ?_⟩
  apply Nat.add_left_cancel (n := ∑ j ∈ S, a j)
  rw [← sum_add_sum_compl B c, ← sum_add_sum_compl S a, hS] at hall
  exact hall

/-- A multiplier lies in the complementary block, so its contribution is
zero on the distinguished coordinates and one on the others. -/
theorem multiplier_block_sums (S : Finset σ) (i : τ) (b : σ ⊕ τ →₀ ℕ) :
    let B := S.image (Sum.inl : σ → σ ⊕ τ)
    let c := Finsupp.single (Sum.inr i) 1 + b
    (∑ j ∈ B, c j) = (∑ j ∈ B, b j) ∧
      (∑ j ∈ Bᶜ, c j) = (∑ j ∈ Bᶜ, b j) + 1 := by
  intro B c
  have hi : Sum.inr i ∉ B := by simp [B]
  simp [c, sum_add_distrib, Finsupp.single_apply, hi, add_comm]


/-- The unshifted multiplier map preserves the distinguished degree bound
and increases the other bound by at most one. -/
theorem lagrange_degree (F : Subfield ℝ) (p : τ → MvPolynomial σ F)
    (S : Finset σ) {D C : ℕ}
    (hs : ∀ i, ∀ b ∈ (p i).support, (∑ j ∈ S, b j) ≤ D ∧ (∑ j ∈ Sᶜ, b j) ≤ C) :
    ∀ i, ∀ b ∈ (lagrange F p i).support,
      let B := S.image (Sum.inl : σ → σ ⊕ τ)
      (∑ j ∈ B, b j) ≤ D ∧ (∑ j ∈ Bᶜ, b j) ≤ C + 1 := by
  rintro (j | i) b hb
  · rw [lagrange] at hb
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp (MvPolynomial.support_sum hb)
    rw [support_X_mul] at hi
    obtain ⟨c, hc, rfl⟩ := mem_map.mp hi
    obtain ⟨v, hv, hleft, hright⟩ := rename_block_sums S hc
    obtain ⟨a, ha, hle⟩ := pderiv_exponent_le (p i) j hv
    obtain ⟨hD, hC⟩ := hs i a ha
    obtain ⟨hB, hB'⟩ := multiplier_block_sums S i c
    refine ⟨hB.le.trans (hleft.le.trans ?_),
      hB'.le.trans (Nat.add_le_add_right (hright.le.trans ?_) 1)⟩
    · exact (sum_le_sum (fun k _ => hle k)).trans hD
    · exact (sum_le_sum (fun k _ => hle k)).trans hC
  · rw [lagrange] at hb
    obtain ⟨a, ha, hleft, hright⟩ := rename_block_sums S hb
    obtain ⟨hD, hC⟩ := hs i a ha
    exact ⟨hleft.le.trans hD, hright.le.trans (hC.trans (Nat.le_succ _))⟩

/-- The same bidegree bounds hold over ℝ after subtracting any target. -/
theorem shifted_lagrange_degree (F : Subfield ℝ) (p : τ → MvPolynomial σ F)
    (y : σ ⊕ τ → ℝ) (S : Finset σ) {D C : ℕ}
    (hs : ∀ i, ∀ b ∈ (p i).support, (∑ j ∈ S, b j) ≤ D ∧ (∑ j ∈ Sᶜ, b j) ≤ C) :
    ∀ i, ∀ b ∈ (shiftedSystem F (lagrange F p) y i).support,
      let B := S.image (Sum.inl : σ → σ ⊕ τ)
      (∑ j ∈ B, b j) ≤ D ∧ (∑ j ∈ Bᶜ, b j) ≤ C + 1 := by
  intro i b hb
  rcases support_shiftedSystem F (lagrange F p) y i hb with h | rfl
  · exact lagrange_degree F p S hs i b h
  · simp

end SmoothedSDP.Roots

