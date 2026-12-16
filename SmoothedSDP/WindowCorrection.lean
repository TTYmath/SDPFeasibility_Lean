import SmoothedSDP.LabelPrecision

/-!
# Restricting an approximation using nearly coincident labels

Use the original integral coordinates of the basis, so the equations
on the differences have integer coefficients. A small correction in
these coordinates annihilates their real span.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Finset Submodule
variable {p e j H : ℕ} {δ R : ℝ}
variable {Q : Matrix (Fin e) (Fin p) ℤ}

theorem int_mul_surjective {A : Matrix (Fin j) (Fin e) ℤ}
    (hA : Function.Surjective A.mulVec) (hQ : Function.Surjective Q.mulVec) :
    Function.Surjective (A * Q).mulVec := by
  intro x
  obtain ⟨y,hy⟩ := hA x
  obtain ⟨z,hz⟩ := hQ y
  exact ⟨z, by rw [← mulVec_mulVec, hz, hy]⟩

private theorem span_annihilate {S : Set (Fin e → ℤ)} {w : Fin e → ℝ}
    (h : ∀ z ∈ S, realVec z ⬝ᵥ w = 0) :
    ∀ x ∈ span ℝ (realVec '' S), x ⬝ᵥ w = 0 := by
  intro x hx
  refine Submodule.span_induction (p := fun z _ => z ⬝ᵥ w = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨z,hz,rfl⟩
    exact h z hz
  · exact zero_dotProduct _
  · intro x y _ _ hx hy
    rw [add_dotProduct, hx, hy, add_zero]
  · intro c x _ hx
    rw [smul_dotProduct, hx, smul_zero]

private theorem image_movement (θ w : Fin e → ℝ) (i : Fin p)
    (hQ : ∀ j k, |(Q j k : ℝ)| ≤ H) {C : ℝ}
    (hc : ∀ j, |θ j - w j| ≤ C) :
    |((toReal Q)ᵀ *ᵥ θ) i - ((toReal Q)ᵀ *ᵥ w) i| ≤ (e : ℝ) * H * C := by
  rw [← Pi.sub_apply, ← mulVec_sub, mulVec, dotProduct]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin e, (H : ℝ) * C := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hQ j i) (hc j) (abs_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

theorem window_admissible (S : Set (Fin e → ℤ)) {θ : Fin e → ℝ} {v : Fin p → ℝ}
    {A : Matrix (Fin j) (Fin e) ℤ}
    (hA : Function.Surjective A.mulVec) (hQ : Function.Surjective Q.mulVec)
    (hker : ∀ x, toReal A *ᵥ x = 0 ↔ x ∈ span ℝ (realVec '' S))
    (hH : 1 ≤ H) (hbox : ∀ z ∈ S, ∀ i, |z i| ≤ (H : ℤ))
    (hb : ∀ j k, |(Q j k : ℝ)| ≤ H)
    (hδ : 0 ≤ δ) (hd : ∀ z ∈ S, |realVec z ⬝ᵥ θ| ≤ 4 * δ)
    (hclose : (∑ i, (v i - ((toReal Q)ᵀ *ᵥ θ) i) ^ 2) ≤ δ ^ 2)
    (hloss : (p : ℝ) * (1 + e * (H : ℝ) * ((e.factorial : ℝ) * (H : ℝ) ^ e) * 4) ≤ R) :
    Admissible (A * Q) v (R * δ) := by
  obtain ⟨w,hw,hc⟩ := correction S θ hH (by positivity) hbox hd
  obtain ⟨y,hy⟩ := (orthogonal_ker_iff hA w).mp
    (fun x hx => span_annihilate hw x ((hker x).mp hx))
  refine admissible_iff.mpr ⟨int_mul_surjective hA hQ, y, ?_⟩
  have hmul : toReal (A * Q) = toReal A * toReal Q :=
    by
      change (A * Q).map (Int.castRingHom ℝ) = _
      rw [Matrix.map_mul]
      rfl
  change (∑ i, (v i - ((toReal (A * Q))ᵀ *ᵥ y) i) ^ 2) ≤ _
  rw [hmul, transpose_mul, ← mulVec_mulVec, show (toReal A)ᵀ *ᵥ y = w from hy]
  let C := 1 + e * (H : ℝ) * ((e.factorial : ℝ) * (H : ℝ) ^ e) * 4
  have hC : 0 ≤ C := by unfold C; positivity
  have herr (i : Fin p) : |v i - ((toReal Q)ᵀ *ᵥ w) i| ≤ C * δ := by
    have h₁ : |v i - ((toReal Q)ᵀ *ᵥ θ) i| ≤ δ :=
      abs_le_of_sq_le_sq ((single_le_sum (f := fun i => (v i - ((toReal Q)ᵀ *ᵥ θ) i) ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ i)).trans hclose) hδ
    refine (abs_sub_le _ (((toReal Q)ᵀ *ᵥ θ) i) _).trans
      ((add_le_add h₁ (image_movement θ w i hb hc)).trans ?_)
    unfold C
    exact le_of_eq (by ring)
  calc
    _ ≤ ∑ _i : Fin p, (C * δ) ^ 2 := by
      refine sum_le_sum fun i _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (herr i) _
    _ = (p : ℝ) * (C * δ) ^ 2 := by simp
    _ ≤ ((p : ℝ) * C * δ) ^ 2 := by
      rw [mul_assoc, mul_pow (p : ℝ)]
      exact mul_le_mul_of_nonneg_right (show (p : ℝ) ≤ (p : ℝ) ^ 2 by
        exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) p)
        (sq_nonneg _)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hloss hδ) _

end SmoothedSDP.Lattice
