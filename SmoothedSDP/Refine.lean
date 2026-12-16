import SmoothedSDP.PivotPrediction
import SmoothedSDP.RefinementCost

/-!
# Counting the possible list refinements at one level

Once earlier lists and the labels in the pivot rows are fixed, it is enough
to decide one weak inequality per candidate. The same list of tests works
for all parameters in a fiber of the earlier record.
-/

noncomputable section
namespace SmoothedSDP.Lattice

open Finset

variable {n p e r : ℕ} {Ω : Type*}

/-- Refine the surviving candidates, discarding positions already recorded. -/
def refineLists (idx : Fin n → Fin n → Fin p) (u : Fin r → Fin n)
    (a b : Fin p → Fin n) (z : Fin p → Fin e → ℤ) (θ : Fin e → ℝ)
    (t ρ : ℝ) (active : Fin p → Prop) (L : Fin p → Finset (Fin e → ℤ)) :
    Fin p → Finset (Fin e → ℤ) := by
  classical
  exact fun j => if active j then
    (L j).filter fun q => |realVec q ⬝ᵥ θ -
      predicted (labelMatrix idx z θ t) u (a j) (b j) t| ≤ 2 * ρ
    else ∅

theorem mem_refineLists (idx : Fin n → Fin n → Fin p) (u : Fin r → Fin n)
    (a b : Fin p → Fin n) (z : Fin p → Fin e → ℤ) (θ : Fin e → ℝ)
    (t ρ : ℝ) (active : Fin p → Prop) (L : Fin p → Finset (Fin e → ℤ))
    (j : Fin p) (q : Fin e → ℤ) :
    q ∈ refineLists idx u a b z θ t ρ active L j ↔ active j ∧ q ∈ L j ∧
      |realVec q ⬝ᵥ θ - predicted (labelMatrix idx z θ t) u (a j) (b j) t| ≤ 2 * ρ := by
  by_cases h : active j <;> simp [refineLists, h]

/-- Size of the set of list refinements on any fiber where previous lists
and pivot labels are common to all realizations. -/
theorem refine_card (T : Finset Ω) (idx : Fin n → Fin n → Fin p) (u : Fin r → Fin n)
    (a b : Fin p → Fin n) (z : Ω → Fin p → Fin e → ℤ) (θ : Ω → Fin e → ℝ)
    (t ρ : ℝ) (active : Fin p → Prop) (L : Ω → Fin p → Finset (Fin e → ℤ))
    {w : ℝ} (hn : 3 ≤ n) (hp : p ≤ n ^ 2) (hr : r ≤ n) (hw : 1 ≤ w)
    (hL : ∀ x ∈ T, ∀ y ∈ T, L x = L y)
    (hz : ∀ x ∈ T, ∀ y ∈ T, ∀ l k, z x (idx (u l) k) = z y (idx (u l) k))
    (hdet : ∀ x ∈ T, ((labelMatrix idx (z x) (θ x) t).submatrix u u).det ≠ 0)
    (hsize : ∀ x ∈ T, ∀ j, ((L x j).card : ℝ) ≤ w) :
    ((T.image fun x => refineLists idx u a b (z x) (θ x) t ρ active (L x)).card : ℝ) ≤
      ((n : ℝ) ^ 15 * w) ^ e := by
  classical
  obtain hT | ⟨c, hc⟩ := T.eq_empty_or_nonempty
  · rw [hT, image_empty, card_empty, Nat.cast_zero]
    positivity
  let I := Σ j : Fin p, ↥(L c j)
  have hI : (Fintype.card I : ℝ) ≤ (n : ℝ) ^ 2 * w := by
    simp only [I, Fintype.card_sigma, Fintype.card_coe, Nat.cast_sum]
    calc
      _ ≤ ∑ _ : Fin p, w := Finset.sum_le_sum fun j _ => hsize c hc j
      _ = (p : ℝ) * w := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity)
  obtain ⟨S, hS, hcov⟩ := prediction_patterns idx (z c) u
    (fun k : I => a k.1) (fun k : I => b k.1) (fun k : I => k.2.val) t ρ
  let decode (s : I → Bool) (j : Fin p) := (L c j).filter fun q =>
    active j ∧ ∃ hq : q ∈ L c j, s ⟨j, q, hq⟩ = true
  have hsub : (T.image fun x => refineLists idx u a b (z x) (θ x) t ρ active (L x)) ⊆
      S.image decode := by
    intro R hR
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hR
    have hzc := hz x hx c hc
    have hd := hdet x hx
    rw [pivotBlock_congr idx (z x) (z c) (θ x) t u hzc] at hd
    refine mem_image.mpr ⟨_, hcov (θ x) hd, ?_⟩
    funext j
    ext q
    rw [mem_refineLists, hL x hx c hc, predicted_congr idx (z x) (z c) (θ x) t u hzc]
    simp only [decode, mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨hq, ha, _, hs⟩ => ⟨ha, hq, hs⟩,
      fun ⟨ha, hq, hs⟩ => ⟨hq, ha, hq, hs⟩⟩
  exact le_trans (Nat.cast_le.mpr ((card_le_card hsub).trans (card_image_le.trans hS)))
    (refinement_step hn hw hr hI)

end SmoothedSDP.Lattice
