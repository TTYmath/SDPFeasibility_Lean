import SmoothedSDP.HighMove

/-!
# Decoding one step with all subsequent translations present

The subsequent moves lie in smaller spaces than the current one. The
two projection estimates control the errors against an arbitrary vector.
When both centers agree, those smaller spaces agree, giving the stronger
mixed estimates needed to decode the digit.
-/

noncomputable section
namespace SmoothedSDP.Translation

open Matrix
open scoped RealInnerProductSpace

variable {p d : ℕ} {H k ε P C : ℝ}
  {a a' c c' e : E p} {b b' g g' f : E d}
  {L L' : Submodule ℝ (E p)} {K K' : Submodule ℝ (E d)}
  {D D' S S' : Matrix (Fin p) (Fin d) ℤ}
  {Δ Δ' : E p →ₗ[ℝ] E d →ₗ[ℝ] ℝ} {j j' : ℤ}

/-- The two one-sided estimates use different powers of H. -/
theorem Steered.later_bounds (hS : Steered L K (P * H ^ 96) S)
    (hH : 32 ≤ H) (hk : 0 < k) (hP : 0 ≤ P) (hC : 0 ≤ C) (hsize : P * (C + 1) ≤ H)
    (hL : H ^ 11 * ‖L.starProjection a‖ ≤ k) (hK : ‖K.starProjection b‖ ≤ C * k) :
    Controlled (matrixEval S) a b (H ^ 97 * k) (H ^ 86 * k) ∧
      |matrixEval S a b| ≤ H ^ 91 * k ^ 2 := by
  have hH₁ : 1 ≤ H := by linarith
  have hH₀ := zero_lt_one.trans_le hH₁
  have hPH : P ≤ H := (le_mul_of_one_le_right hP (le_add_of_nonneg_left hC)).trans hsize
  have hPC : P * C ≤ H := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one) hP).trans hsize
  have hb : P * H ^ 96 * ‖K.starProjection b‖ ≤ H ^ 97 * k := by
    calc
      _ ≤ P * H ^ 96 * (C * k) := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = P * C * (H ^ 96 * k) := by ring
      _ ≤ H * (H ^ 96 * k) := mul_le_mul_of_nonneg_right hPC (by positivity)
      _ = _ := by ring
  have ha : P * H ^ 96 * ‖L.starProjection a‖ ≤ H ^ 86 * k := by
    calc
      _ = P * H ^ 85 * (H ^ 11 * ‖L.starProjection a‖) := by ring
      _ ≤ H * H ^ 85 * k := mul_le_mul (mul_le_mul_of_nonneg_right hPH (by positivity))
        hL (by positivity) (by positivity)
      _ = _ := by ring
  refine ⟨⟨fun x => ?_, fun y => ?_⟩, ?_⟩
  · rw [← hS.project_right x b]
    exact (hS.bound _ _).trans ((mul_right_comm _ _ _).le.trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
  · rw [← hS.project_left a y]
    exact (hS.bound _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  · refine (hS.project_bound a b).trans ?_
    calc
      _ = P * H ^ 85 * (H ^ 11 * ‖L.starProjection a‖) * ‖K.starProjection b‖ := by ring
      _ ≤ P * H ^ 85 * k * (C * k) := mul_le_mul
        (mul_le_mul_of_nonneg_left hL (by positivity)) hK (norm_nonneg _) (by positivity)
      _ = P * C * (H ^ 85 * k ^ 2) := by ring
      _ ≤ H * (H ^ 85 * k ^ 2) := mul_le_mul_of_nonneg_right hPC (by positivity)
      _ = H ^ 86 * k ^ 2 := by ring
      _ ≤ H ^ 91 * k ^ 2 := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hH₁ (by decide)) (sq_nonneg _)

private theorem controlled_accumulated (hH : 32 ≤ H) (hk : 0 < k)
    (hΔ : Controlled Δ a b (H ^ 75 * k) (H ^ 75 * k))
    (hS : Controlled (matrixEval S) a b (H ^ 97 * k) (H ^ 86 * k)) :
    Controlled (Δ + matrixEval S) a b (2 * H ^ 97 * k) (2 * H ^ 86 * k) := by
  have hH₁ : 1 ≤ H := by linarith
  have aux {n : ℕ} (hn : 75 ≤ n) {x y r : ℝ} (hr : 0 ≤ r)
      (hx : |x| ≤ H ^ 75 * k * r) (hy : |y| ≤ H ^ n * k * r) :
      |x + y| ≤ 2 * H ^ n * k * r := by
    have h : H ^ 75 * k * r ≤ H ^ n * k * r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hH₁ hn) hk.le) hr
    exact (abs_add_le _ _).trans ((add_le_add (hx.trans h) hy).trans_eq (by ring))
  exact ⟨fun x => aux (n := 97) (by decide) (norm_nonneg x) (hΔ.1 x) (hS.1 x),
    fun y => aux (n := 86) (by decide) (norm_nonneg y) (hΔ.2 y) (hS.2 y)⟩

private theorem pairing_add_later {t : ℝ}
    (hD : ∀ x y, matrixEval D x y = pairing H e c f g t Δ x y)
    (S : Matrix (Fin p) (Fin d) ℤ) (x : E p) (y : E d) :
    matrixEval (D + S) x y = pairing H e c f g t (Δ + matrixEval S) x y := by
  simp only [matrixEval_add, LinearMap.add_apply, hD, pairing, add_assoc]

section Step

variable (hH : 32 ≤ H) (hk : 0 < k) (hε : ε ≤ H ^ 88 * k ^ 2)
  (hP : 0 ≤ P) (hC : 0 ≤ C) (hsize : P * (C + 1) ≤ H)
  (ha : ⟪a, e⟫ = 1) (ha' : ⟪a', e⟫ = 1) (hb : ⟪b, f⟫ = 1) (hb' : ⟪b', f⟫ = 1)
  (hc : H ^ 11 * ‖a - c‖ ≤ k) (hc' : H ^ 11 * ‖a' - c'‖ ≤ k)
  (hgap : c ≠ c' → H ^ 11 * k ≤ ‖c - c'‖) (hg : Grid H k b b' g g')
  (hL : H ^ 11 * ‖L.starProjection a‖ ≤ k)
  (hL' : H ^ 11 * ‖L'.starProjection a'‖ ≤ k)
  (hK : ‖K.starProjection b‖ ≤ C * k) (hK' : ‖K'.starProjection b'‖ ≤ C * k)
  (hs : c = c' → g = g' → L = L' ∧ K = K')
  (hS : Steered L K (P * H ^ 96) S) (hS' : Steered L' K' (P * H ^ 96) S')
  (hD : ∀ x y, matrixEval D x y = pairing H e c f g (H ^ 100 * k ^ 2 * j) Δ x y)
  (hD' : ∀ x y, matrixEval D' x y = pairing H e c' f g' (H ^ 100 * k ^ 2 * j') Δ' x y)
  (hΔ : Controlled Δ a b (H ^ 75 * k) (H ^ 75 * k))
  (hΔ' : Controlled Δ' a' b' (H ^ 75 * k) (H ^ 75 * k))
  (hm : c = c' → g = g' → |Δ a' b| ≤ H ^ 91 * k ^ 2 ∧ |Δ a b'| ≤ H ^ 91 * k ^ 2)
  (hm' : c = c' → g = g' → |Δ' a' b| ≤ H ^ 91 * k ^ 2 ∧ |Δ' a b'| ≤ H ^ 91 * k ^ 2)
  (lo : -ε ≤ matrixEval (D + S - (D' + S')) a' b)
  (hi : matrixEval (D + S - (D' + S')) a b' ≤ ε)

include hH hk hε hP hC hsize ha ha' hb hb' hc hc' hgap hg hL hL' hK hK' hs hS hS'
  hD hD' hΔ hΔ' hm hm' lo hi

/-- A collision of the encoded matrices gives a collision in the
normalized local decoding problem. -/
theorem step_collision : Nonempty (Collision c c' g g' j j') := by
  have hB := controlled_accumulated hH hk hΔ (hS.later_bounds hH hk hP hC hsize hL hK).1
  have hB' := controlled_accumulated hH hk hΔ' (hS'.later_bounds hH hk hP hC hsize hL' hK').1
  simp only [matrixEval_sub, LinearMap.sub_apply, pairing_add_later hD, pairing_add_later hD']
    at lo hi
  refine ⟨⟨a, a', e, b, b', f, H, k, ε, Δ + matrixEval S, Δ' + matrixEval S',
    hH, hk, hε, ha, ha', hb, hb', hc, hc', hgap, hg, hB, hB', ?_, lo, hi⟩⟩
  intro he hf
  obtain ⟨hLL, hKK⟩ := hs he hf
  have hS₂ : Steered L K (P * H ^ 96) S' := by rw [hLL, hKK]; exact hS'
  have hL₂ : H ^ 11 * ‖L.starProjection a'‖ ≤ k := by rw [hLL]; exact hL'
  have hK₂ : ‖K.starProjection b'‖ ≤ C * k := by rw [hKK]; exact hK'
  have aux (x : E p) (y : E d) (hx : H ^ 11 * ‖L.starProjection x‖ ≤ k)
      (hy : ‖K.starProjection y‖ ≤ C * k) (h : |Δ x y| ≤ H ^ 91 * k ^ 2)
      (h' : |Δ' x y| ≤ H ^ 91 * k ^ 2) :
      |(Δ + matrixEval S) x y - (Δ' + matrixEval S') x y| ≤ 4 * H ^ 91 * k ^ 2 := by
    have h₁ := (hS.later_bounds hH hk hP hC hsize hx hy).2
    have h₂ := (hS₂.later_bounds hH hk hP hC hsize hx hy).2
    simp only [LinearMap.add_apply]
    exact (abs_sub _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add h h₁))
      ((abs_add_le _ _).trans (add_le_add h' h₂))).trans_eq (by ring))
  exact ⟨aux a' b hL₂ hK (hm he hf).1 (hm' he hf).1,
    aux a b' hL hK₂ (hm he hf).2 (hm' he hf).2⟩

/-- Recovery of the current centers and digit from the two cross inequalities. -/
theorem step_recover : c = c' ∧ g = g' ∧ j = j' := by
  obtain ⟨h⟩ := step_collision hH hk hε hP hC hsize ha ha' hb hb' hc hc' hgap hg
    hL hL' hK hK' hs hS hS' hD hD' hΔ hΔ' hm hm' lo hi
  exact recover h

end Step
end SmoothedSDP.Translation
