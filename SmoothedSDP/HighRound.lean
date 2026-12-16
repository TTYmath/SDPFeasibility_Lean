import SmoothedSDP.HighRoundSpan

/-!
# Simultaneous error bounds for the integer translation

Norm control and control on the two cells give four choices of bounds
on the inner products in the same tensor expansion. In particular, the
mixed estimate also applies to points from different inputs.
-/

noncomputable section
namespace SmoothedSDP.Translation

open Matrix Finset
open scoped RealInnerProductSpace

variable {p d r s : ℕ}

private theorem tensor_sum_bound {z : Fin r → Fin s → ℝ} {a : Fin r → ℝ} {b : Fin s → ℝ}
    {H M X Y : ℝ} (hM : 0 ≤ M) (hrs : (r : ℝ) * s * M ^ 2 ≤ H)
    (hz : ∀ i j, |z i j| ≤ 1 / 2)
    (hX : 0 ≤ X) (ha : ∀ i, |a i| ≤ M * X)
    (hY : 0 ≤ Y) (hb : ∀ j, |b j| ≤ M * Y) :
    |∑ i, ∑ j, z i j * a i * b j| ≤ H * X * Y := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin r, ∑ _j : Fin s, M * X * (M * Y) := by
      refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_mul]
      apply mul_le_mul _ (hb j) (abs_nonneg _) (mul_nonneg hM hX)
      exact (mul_le_of_le_one_left (abs_nonneg _) ((hz i j).trans (by norm_num))).trans (ha i)
    _ = ((r : ℝ) * s * M ^ 2) * X * Y := by
      simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrs hX) hY

/-- The integer translation in a fixed orientation. The grid width is
k = H⁻¹⁴/q and the dimension factors are absorbed by r s M² ≤ H. -/
theorem round_translation (v : Fin r → Fin p → ℤ) (w : Fin s → Fin d → ℤ)
    {L : Submodule ℝ (E p)} {K : Submodule ℝ (E d)}
    (hL : Submodule.span ℝ (Set.range (eu ∘ v)) = L)
    (hK : Submodule.span ℝ (Set.range (eu ∘ w)) = K)
    (t : ℝ) {e c : E p} {f g : E d} (he : e ∈ L) (hc : c ∈ L) (hf : f ∈ K) (hg : g ∈ K)
    (A : Set (E p)) (B : Set (E d)) {H q M k : ℝ}
    (hH : 32 ≤ H) (hq : 1 ≤ q) (hk : k = (H ^ 14 * q)⁻¹) (hM : 0 ≤ M)
    (hrs : (r : ℝ) * s * M ^ 2 ≤ H)
    (hv : ∀ i, ‖eu (v i)‖ ≤ M * H ^ 29) (hw : ∀ j, ‖eu (w j)‖ ≤ M * H ^ 29)
    (ha : ∀ a ∈ A, ∀ i, |⟪a, eu (v i)⟫| ≤ M * H ^ 31 / q)
    (hb : ∀ b ∈ B, ∀ j, |⟪b, eu (w j)⟫| ≤ M * H ^ 31 / q) :
    ∃ (D : Matrix (Fin p) (Fin d) ℤ) (Δ : E p →ₗ[ℝ] E d →ₗ[ℝ] ℝ),
      (∀ j, eu (D.col j) ∈ L) ∧ (∀ i, eu (D.row i) ∈ K) ∧
      (∀ x y, matrixEval D x y = pairing H e c f g t Δ x y) ∧
      (∀ x y, |Δ x y| ≤ H ^ 59 * ‖x‖ * ‖y‖) ∧
      ∀ a ∈ A, ∀ b ∈ B, Controlled Δ a b (H ^ 75 * k) (H ^ 75 * k) ∧
        |Δ a b| ≤ H ^ 91 * k ^ 2 := by
  have hH₀ : 0 < H := by linarith
  have hq₀ := zero_lt_one.trans_le hq
  have hk₀ : 0 < k := by rw [hk]; positivity
  have hscale : M * H ^ 31 / q = M * (H ^ 45 * k) := by
    rw [hk]
    field_simp
  have hx (x : E p) (i) : |⟪x, eu (v i)⟫| ≤ M * (H ^ 29 * ‖x‖) :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _)).trans_eq (by ring))
  have hy (y : E d) (j) : |⟪y, eu (w j)⟫| ≤ M * (H ^ 29 * ‖y‖) :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (hw j) (norm_nonneg _)).trans_eq (by ring))
  obtain ⟨D, Δ, hcol, hrow, hD, z, hz, hΔ⟩ := round_in_spans v w hL hK H t he hc hf hg
  refine ⟨D, Δ, hcol, hrow, hD, ?_, ?_⟩
  · intro x y
    rw [hΔ]
    exact (tensor_sum_bound hM hrs hz (by positivity) (hx x) (by positivity) (hy y)).trans_eq
      (by ring)
  intro a hA b hB
  have ha' (i) := (ha a hA i).trans_eq hscale
  have hb' (j) := (hb b hB j).trans_eq hscale
  refine ⟨⟨fun x => ?_, fun y => ?_⟩, ?_⟩
  · rw [hΔ]
    exact (tensor_sum_bound hM hrs hz (by positivity) (hx x) (by positivity) hb').trans_eq
      (by ring)
  · rw [hΔ]
    exact (tensor_sum_bound hM hrs hz (by positivity) ha' (by positivity) (hy y)).trans_eq
      (by ring)
  · rw [hΔ]
    exact (tensor_sum_bound hM hrs hz (by positivity) ha' (by positivity) hb').trans_eq
      (by ring)

/-- Uniform operator estimate, retaining the dependence on the pivot
size M. The digit term contains the product of both pivot norms. -/
theorem translation_bound {D : Matrix (Fin p) (Fin d) ℤ} {Δ : E p →ₗ[ℝ] E d →ₗ[ℝ] ℝ}
    {e c : E p} {f g : E d} {H M t : ℝ}
    (hH : 32 ≤ H) (hM : 1 ≤ M) (he : ‖e‖ ≤ M * H ^ 3) (hc : ‖c‖ ≤ 2)
    (hf : ‖f‖ ≤ M * H ^ 3) (hg : ‖g‖ ≤ 2) (ht : |t| ≤ H ^ 90)
    (hD : ∀ x y, matrixEval D x y = pairing H e c f g t Δ x y)
    (hΔ : ∀ x y, |Δ x y| ≤ H ^ 59 * ‖x‖ * ‖y‖) (x : E p) (y : E d) :
    |matrixEval D x y| ≤ 10 * M ^ 2 * H ^ 96 * ‖x‖ * ‖y‖ := by
  have hH₁ : 1 ≤ H := by linarith
  have hH₀ := zero_lt_one.trans_le hH₁
  have hM₀ := zero_lt_one.trans_le hM
  have hc₁ : 2 ≤ M * H ^ 3 := by
    refine le_trans (by linarith only [hH] : 2 ≤ H) ?_
    exact (le_self_pow₀ hH₁ (by decide : 3 ≠ 0)).trans (le_mul_of_one_le_left (by positivity) hM)
  let X := ‖x‖ * (M * H ^ 3)
  let Y := ‖y‖ * (M * H ^ 3)
  have hX : 0 ≤ X := by unfold X; positivity
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hx (a : E p) (h : ‖a‖ ≤ M * H ^ 3) : |⟪x, a⟫| ≤ X :=
    (abs_real_inner_le_norm x a).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  have hy (b : E d) (h : ‖b‖ ≤ M * H ^ 3) : |⟪y, b⟫| ≤ Y :=
    (abs_real_inner_le_norm y b).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  have herr : H ^ 59 * ‖x‖ * ‖y‖ ≤ H ^ 90 * (X * Y) := by
    calc
      _ ≤ M ^ 2 * H ^ 96 * ‖x‖ * ‖y‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          (norm_nonneg _)
        exact (pow_le_pow_right₀ hH₁ (by decide : 59 ≤ 96)).trans
          (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hM))
      _ = _ := by unfold X Y; ring
  rw [hD, pairing]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (hΔ x y))).trans ?_
  rw [abs_mul, abs_of_pos (pow_pos hH₀ 90), abs_mul, abs_mul]
  have hd := abs_sub (⟪x, c⟫ * ⟪y, f⟫) (⟪x, e⟫ * ⟪y, g⟫)
  rw [abs_mul, abs_mul] at hd
  have hd' := hd.trans (add_le_add
    (mul_le_mul (hx _ (hc.trans hc₁)) (hy _ hf) (abs_nonneg _) hX)
    (mul_le_mul (hx _ he) (hy _ (hg.trans hc₁)) (abs_nonneg _) hX))
  have h90 := (pow_pos hH₀ 90).le
  have ht' := mul_le_mul (mul_le_mul ht (hx _ he) (abs_nonneg _) h90)
    (hy _ hf) (abs_nonneg _) (mul_nonneg h90 hX)
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hd' h90) ht')
    herr).trans ?_
  calc
    _ = 4 * (M ^ 2 * H ^ 96 * ‖x‖ * ‖y‖) := by unfold X Y; ring
    _ ≤ 10 * (M ^ 2 * H ^ 96 * ‖x‖ * ‖y‖) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

end SmoothedSDP.Translation
