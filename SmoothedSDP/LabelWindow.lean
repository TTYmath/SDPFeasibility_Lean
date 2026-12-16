import SmoothedSDP.WindowRate
import SmoothedSDP.SelectedBounds

/-!
# Equation (67). Counting the labels retained by an interval

Use coordinates in a short integer basis. A label is the image of a
real vector of coordinate norm at most one. Only differences of labels
enter the correction and determinant estimates.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Finset Real
variable {e p n N A s : ℕ} {Q : Matrix (Fin e) (Fin p) ℤ}
variable {θ : Fin e → ℝ} {v : Fin p → ℝ} {W β : ℝ}

theorem wide_gt_one (hn : 2 ≤ n) (hw : (n : ℝ) ^ 1000 ≤ W) : 1 < W :=
  (one_lt_pow₀ (by exact_mod_cast (show 1 < n by omega)) (by decide : 1000 ≠ (0 : ℕ))).trans_le hw

private theorem restriction_rate {r δ R : ℝ} {H : ℕ}
    (h : ShortModel Q θ n v W r β)
    (hn : 2 ≤ n) (hp : p ≤ n ^ 2)
    (hw : (n : ℝ) ^ 1000 ≤ W) (hr : r ^ 2 ≤ δ ^ 2) (hδ : 0 ≤ δ)
    (hH : 1 ≤ H) (hq : ∀ j k, |(Q j k : ℝ)| ≤ H)
    (hz : ∀ z, SmallLift Q z 2 → ∀ i, |z i| ≤ (H : ℤ))
    (hloss : (p : ℝ) * (1 + e * (H : ℝ) * ((e.factorial : ℝ) * (H : ℝ) ^ e) * 4) ≤ R)
    (S : Finset (Fin e → ℤ))
    (hl : ∀ z ∈ S, SmallLift Q z 1)
    (hi : ∀ a ∈ S, ∀ b ∈ S, |realVec a ⬝ᵥ θ - realVec b ⬝ᵥ θ| ≤
      4 * δ) (hc : 1 < S.card) :
    (S.card : ℝ) ≤ W ^ (β - profile W v (R * δ) - 25 / 1000) := by
  have hw₁ := wide_gt_one hn hw
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < S.card by omega)
  let T := S.image (fun a => a - b)
  have hT : T.card = S.card :=
    by
      exact card_image_of_injective S (fun a c (he : a - b = c - b) => sub_left_inj.mp he)
  have ht (z) (hz : z ∈ T) : SmallLift Q z 2 := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact (hl a ha).sub (hl b hb)
  obtain ⟨j,k,M,hjk,hk,hM,hker,hcount⟩ :=
    restriction_count h.onto T (by rw [hT]; exact hc) ht
  have hd (z) (hz : z ∈ T) :
      |realVec z ⬝ᵥ θ| ≤ 4 * δ := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    rw [realVec_sub,sub_dotProduct]
    exact hi a ha b hb
  have had := window_admissible (Q := Q) (A := M) (v := v) (θ := θ) (H := H) (δ := δ) (R := R)
    (↑T : Set (Fin e → ℤ)) hM h.onto hker hH
    (fun z h' => hz z (ht z h')) hq hδ hd (h.close.trans hr) hloss
  rw [hT] at hcount
  exact window_rate (F := profile W v (R * δ)) (D := height Q) (D' := height (M * Q))
    (c := S.card) (j := j) (h := k) (e := e) (β := β) hn hp hw
    (one_le_height h.onto) (one_le_height had.1)
    hjk hk h.cost (profile_le hw₁ had) hcount

/-- A list with two distinct entries saves at least a further 0.025. -/
theorem ShortModel.window_strong
    (h : ShortModel Q θ n v W ((precisionBase N ^ A)⁻¹) β)
    (hn : 2 ≤ n) (hnN : n ≤ N) (hp : p ≤ n ^ 2)
    (hw : (n : ℝ) ^ 1000 ≤ W) (hwN : W ≤ (2 : ℝ) ^ N)
    (hs : 1 ≤ s) (hsA : s ≤ A) (S : Finset (Fin e → ℤ))
    (hl : ∀ z ∈ S, SmallLift Q z 1)
    (hi : ∀ a ∈ S, ∀ b ∈ S, |realVec a ⬝ᵥ θ - realVec b ⬝ᵥ θ| ≤
      4 * (precisionBase N ^ s)⁻¹) (hc : 1 < S.card) :
    (S.card : ℝ) ≤ W ^ (β - profile W v ((precisionBase N ^ (s-1))⁻¹) - 25 / 1000) := by
  have hw₁ := wide_gt_one hn hw
  obtain ⟨hq,hz⟩ := h.sizes hn hnN hp hw₁ hwN
  have hR := precisionBase_gt_one N
  have hR₀ := zero_lt_one.trans hR
  have hδ := inv_pos.mpr (pow_pos hR₀ s)
  have heq : precisionBase N * (precisionBase N ^ s)⁻¹ = (precisionBase N ^ (s - 1))⁻¹ := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ, _root_.mul_inv_rev,
      ← mul_assoc, mul_inv_cancel₀ hR₀.ne', one_mul]
  rw [← heq]
  exact restriction_rate h hn hp hw (pow_le_pow_left₀
    (inv_pos.mpr (pow_pos hR₀ A)).le (inv_anti₀ (pow_pos hR₀ s)
      (pow_le_pow_right₀ hR.le hsA)) 2) hδ.le (labelSize_pos N) hq hz
        (label_precision hnN hp (rows_le_cols Q h.onto)) S hl hi hc

theorem ShortModel.window
    (h : ShortModel Q θ n v W ((precisionBase N ^ A)⁻¹) β)
    (hn : 2 ≤ n) (hnN : n ≤ N) (hp : p ≤ n ^ 2)
    (hw : (n : ℝ) ^ 1000 ≤ W) (hwN : W ≤ (2 : ℝ) ^ N)
    (hs : 1 ≤ s) (hsA : s ≤ A) (S : Finset (Fin e → ℤ)) (c : ℝ)
    (hl : ∀ z ∈ S, SmallLift Q z 1)
    (hi : ∀ z ∈ S, |realVec z ⬝ᵥ θ - c| ≤ 2 * (precisionBase N ^ s)⁻¹) :
    (S.card : ℝ) ≤ W ^ (β - profile W v ((precisionBase N ^ (s-1))⁻¹)) ∧
    (β - profile W v ((precisionBase N ^ (s-1))⁻¹) ≤ 2 / 100 → S.card ≤ 1) := by
  have hw₁ := wide_gt_one hn hw
  rcases le_or_gt S.card 1 with hsmall | hlarge
  · have hmono := profile_mono_precision (v := v) hw₁ (precisionBase_gt_one N).le
      (show s - 1 ≤ A by omega)
    exact ⟨(by exact_mod_cast hsmall : (S.card : ℝ) ≤ 1).trans
      (one_le_rpow hw₁.le (sub_nonneg.mpr (hmono.trans_eq h.optimum))), fun _ => hsmall⟩
  have hc := h.window_strong hn hnN hp hw hwN hs hsA S hl (fun a ha b hb => by
    refine (abs_sub_le _ c _).trans ?_
    rw [abs_sub_comm c _]
    linarith only [hi a ha,hi b hb]) hlarge
  refine ⟨hc.trans (rpow_le_rpow_of_exponent_le hw₁.le (sub_le_self _ (by norm_num))), ?_⟩
  intro he
  have hh : (S.card : ℝ) ≤ 1 := hc.trans (rpow_le_one_of_one_le_of_nonpos hw₁.le (by linarith))
  exact_mod_cast hh

end SmoothedSDP.Lattice
