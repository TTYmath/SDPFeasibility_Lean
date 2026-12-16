import SmoothedSDP.HighBoostBase
import SmoothedSDP.HighSelect

/-!
# The pivot alphabet and the density of boosted inputs

There are two orientations and two signed pivot lists. Once the
translation construction has produced its set of distinct output
arrays, its operator bound confines them to the enlarged grid.
-/

noncomputable section
namespace SmoothedSDP.Translation
open Matrix Finset Real Lattice

variable {n m d W : ℕ} {Ω : Type}

theorem pivot_letter_size (hn : 3 ≤ n) (hm : m ≤ n ^ 2) (hd : d ≤ n ^ 2)
    (hw : (n : ℝ) ^ 1000 ≤ (W : ℝ)) :
    15 * (Fintype.card (Bool × (Fin m × Bool) × (Fin d × Bool)) : ℝ) ≤ rootW W ^ 9 := by
  have he : Fintype.card (Bool × (Fin m × Bool) × (Fin d × Bool)) =
      Fintype.card (Fin (8 * m * d)) := by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    ring
  rw [he]
  exact letter_size hn hm hd hw

theorem select_pivot_letter (S : Finset Ω) (hS : S.Nonempty) (hn : 3 ≤ n)
    (hm : m ≤ n ^ 2) (hd : d ≤ n ^ 2) (hw : (n : ℝ) ^ 1000 ≤ (W : ℝ))
    (P : Bool × (Fin m × Bool) × (Fin d × Bool) → ℕ → Ω → Prop)
    (h : ∀ u ∈ S, ∃ i q, 0 < q ∧ P i q u) :
    ∃ i q, ∃ T : Finset Ω, 0 < q ∧ T.Nonempty ∧ T ⊆ S ∧ (∀ u ∈ T, P i q u) ∧
      4 * (S.card : ℝ) * (W : ℝ) ^ ((logb W q + 18 / 100) / 2) ≤
        (T.card : ℝ) * ⌈rootW W ^ 18 * (q : ℝ) ^ 2⌉₊ := by
  have hW : 1 < (W : ℝ) := (one_lt_pow₀ (by exact_mod_cast (show 1 < n by omega))
    (by decide : 1000 ≠ 0)).trans_le hw
  exact select_letter S hS hW (pivot_letter_size hn hm hd hw) P h

variable {x A : ℝ} {base : Ω → ArrayZ m d} {S : Finset Ω}
  {L : Submodule ℝ (E m)} {K : Submodule ℝ (E d)}

/-- For integer arrays, the operator estimate gives the needed floor
without any loss or additional rounding. -/
private theorem output_grid {D U : ArrayZ m d} (h : Steered L K A (D - U))
    (hb : ∀ i j, 0 ≤ U i j ∧ U i j < (W : ℤ)) (hA : A ≤ rootW W ^ 97) :
    D ∈ expandedGrid m d W (reach W) := by
  have hR : A ≤ (W : ℝ) ^ (97 / 100 : ℝ) := by
    refine hA.trans_eq ?_
    rw [rootW, ← rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  apply mem_expandedGrid.mpr
  intro i j
  have hh : ((D - U) i j).natAbs ≤ reach W :=
    (matrixEval_entry_natAbs h.bound i j).trans (Nat.floor_mono hR)
  rw [Matrix.sub_apply] at hh
  have hu := hb i j
  omega

/-- The factor 2 in the gain exactly pays for the enlarged grid. -/
theorem Boost.density_half (h : Boost base S L K A (2 * (W : ℝ) ^ (x / 2)))
    (hb : ∀ u i j, 0 ≤ base u i j ∧ base u i j < (W : ℤ))
    (hn : 3 ≤ n) (hm : m ≤ n ^ 2) (hd : d ≤ n ^ 2) (hw : (n : ℝ) ^ 1000 ≤ (W : ℝ))
    (hA : A ≤ rootW W ^ 97) :
    (S.card : ℝ) / (W : ℝ) ^ (m * d) ≤ (W : ℝ) ^ (-x / 2) := by
  obtain ⟨U,hg,hU⟩ := h
  have hsub : U ⊆ expandedGrid m d W (reach W) := by
    intro D hD
    obtain ⟨u,_,hs⟩ := hU D hD
    exact output_grid hs (hb u) hA
  have hsize := expandedGrid_size hn hm hd hw
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg W) (97 / 100 : ℝ)))
  have hcard : (U.card : ℝ) ≤ 2 * (W : ℝ) ^ (m * d) := by
    exact_mod_cast (card_le_card hsub).trans (expandedGrid_bound hsize)
  have hw₀ : 0 < (W : ℝ) := lt_of_lt_of_le (by positivity) hw
  rw [neg_div, rpow_neg hw₀.le, ← one_div,
    div_le_div_iff₀ (pow_pos hw₀ _) (rpow_pos_of_pos hw₀ _), one_mul]
  linarith only [hg, hcard]

/-- The high-profile probability exponent stated in the manuscript. -/
theorem Boost.density (h : Boost base S L K A (2 * (W : ℝ) ^ (x / 2)))
    (hb : ∀ u i j, 0 ≤ base u i j ∧ base u i j < (W : ℤ))
    (hn : 3 ≤ n) (hm : m ≤ n ^ 2) (hd : d ≤ n ^ 2) (hw : (n : ℝ) ^ 1000 ≤ (W : ℝ))
    (hx : 0 ≤ x) (hA : A ≤ rootW W ^ 97) :
    (S.card : ℝ) / (W : ℝ) ^ (m * d) ≤ (W : ℝ) ^ (-x / 360) := by
  have hW : 1 ≤ (W : ℝ) := (one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))).trans hw
  exact (h.density_half hb hn hm hd hw hA).trans
    (rpow_le_rpow_of_exponent_le hW (by linarith only [hx]))

end SmoothedSDP.Translation
