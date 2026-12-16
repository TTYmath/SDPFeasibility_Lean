import SmoothedSDP.SelectedFresh
import SmoothedSDP.ShapeSum

/-!
# Allowing the minor to depend on the draw

A union over all ordered choices of a minor costs at most two powers of n
per core position in the conditional rate for a fixed class.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Finset

/-- A per-minor estimate suffices even when the covering events overlap. -/
theorem minor_union {n m e C : ℕ} {W β : ℝ} {Ω : Type} [Fintype Ω]
    (k : BandShape n m) (hn : 1 ≤ n) (he : e ≤ triangleDim n) (hw : 0 < W)
    (P : Ω → Prop)
    (F : (Core n (k.k (levels m)) ↪ Fin (triangleDim n - e) ⊕ Fin e) → Ω → Prop)
    (hcov : ∀ ω, P ω → ∃ f, F f ω)
    (hr : ∀ f, Grid.prob (F f) ≤ k.secondRate e C W β) :
    Grid.prob P ≤ k.secondRate e (C + 2) W β := by
  classical
  let I := Core n (k.k (levels m)) ↪ Fin (triangleDim n - e) ⊕ Fin e
  have hcover : univ.filter P ⊆ ∅ ∪ univ.biUnion (fun f => univ.filter (F f)) := by
    intro ω hω
    obtain ⟨f, hf⟩ := hcov ω (mem_filter.mp hω).2
    exact mem_union_right _ (mem_biUnion.mpr ⟨f, mem_univ _, mem_filter.mpr ⟨mem_univ _, hf⟩⟩)
  have hcard : (Fintype.card I : ℝ) ≤ (n : ℝ) ^ (2 * k.total) := by
    exact_mod_cast minor_choices (k.bounded (levels m)) he
  rw [Grid.prob_eq_finset]
  refine (prob_union_bound hcover).trans ?_
  rw [show prob (∅ : Finset Ω) = 0 by simp [prob], zero_add]
  calc
    _ ≤ ∑ _ : I, k.secondRate e C W β := by
      refine sum_le_sum fun f _ => ?_
      rw [← Grid.prob_eq_finset]
      exact hr f
    _ = (Fintype.card I : ℝ) * k.secondRate e C W β := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ (2 * k.total) * k.secondRate e C W β :=
      mul_le_mul_of_nonneg_right hcard (by unfold BandShape.secondRate; positivity)
    _ ≤ _ := by
      unfold BandShape.secondRate
      rw [← mul_assoc, ← pow_add]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply pow_le_pow_right₀ (by exact_mod_cast hn)
      rw [Nat.add_mul]
      omega

end SmoothedSDP.Lattice
