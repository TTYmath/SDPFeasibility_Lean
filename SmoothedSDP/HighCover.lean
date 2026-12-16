import SmoothedSDP.HighCount
import SmoothedSDP.HighShift

/-!
# Choosing the shifts before choosing the digits

The geometric construction may choose the normalized coordinates at
each step from the history of earlier shifts. A single shift per step
suffices. For any such construction we obtain the required record cover.
-/
noncomputable section
namespace SmoothedSDP.Translation
open Finset Real

variable {Ω : Type} {n m d W : ℕ}

/-- A geometric construction assigns a record to every input that
avoids the boundaries. It must work for every choice of shifts. -/
def Construction (base : Ω → ArrayZ m d) (W : ℕ) (x : ℝ) (S : Finset Ω) : Prop :=
  ∃ z : (i : ℕ) → (Fin i → Fin (2*m*d)) → Ω → Fin d → ℝ,
    ∀ a : ℕ → Fin (2*m*d), ∃ (Q : ℕ) (T : (s : ℕ) → Word m d Q s → Finset Ω),
      (∀ u ∈ S, (∀ i < m, ∀ j, ShiftSafe (rootW W)⁻¹
        (z i (fun l => a l.val) u j) (a i)) → ∃ s < m, ∃ r, u ∈ T s r) ∧
      ∀ s r, (T s r).Nonempty →
        x ≤ ∑ i, (Real.logb W (scaleQ (r i)) + 18 / 100) ∧ Encodes base W r (T s r)

theorem shift_range (hn : 3 ≤ n) (hm : m ≤ n ^ 2) (hd : d ≤ n ^ 2)
    (hw : (n : ℝ) ^ 1000 ≤ (W : ℝ)) :
    2 * (rootW W)⁻¹ * ((2*m*d : ℕ) : ℝ) < 1 := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hw₀ := (one_lt_pow₀ hn₁ (by decide : 1000 ≠ 0)).trans_le hw
  have hh : 0 < rootW W := rpow_pos_of_pos (zero_lt_one.trans hw₀) _
  rw [mul_right_comm,← div_eq_mul_inv,div_lt_one hh]
  have h4 : 4 < n ^ 6 := lt_of_lt_of_le (by decide : 4 < 3 ^ 6) (Nat.pow_le_pow_left hn _)
  have hsize : 2 * (2*m*d) < n ^ 10 := by
    calc
      _ = 4 * (m*d) := by ring
      _ ≤ 4 * (n ^ 2 * n ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hd)
      _ < n ^ 6 * (n ^ 2 * n ^ 2) := Nat.mul_lt_mul_of_pos_right h4 (by positivity)
      _ = _ := by ring
  refine lt_of_lt_of_le (by exact_mod_cast hsize : 2 * ((2*m*d : ℕ) : ℝ) < (n : ℝ)^10) ?_
  refine le_trans ?_ (rpow_le_rpow (by positivity) hw (by norm_num : 0 ≤ (1 / 100 : ℝ)))
  rw [← rpow_natCast_mul (Nat.cast_nonneg _), ← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hn₁.le (by norm_num)

/-- Adaptive retention followed by the sum over the assigned records. -/
theorem Construction.cover {base : Ω → ArrayZ m d} {x : ℝ} {S : Finset Ω}
    (h : Construction base W x S) (hn : 3 ≤ n) (hm : m ≤ n ^ 2) (hd : d ≤ n ^ 2)
    (hm₀ : 0 < m) (hd₀ : 0 < d) (hw : (n : ℝ) ^ 1000 ≤ (W : ℝ)) :
    Cover base W x S := by
  classical
  obtain ⟨z,hz⟩ := h
  obtain ⟨a,U,hs,hcard,ha⟩ := grid_retention S m d (2*m*d) (by positivity) le_rfl
    (shift_range hn hm hd hw) z
  obtain ⟨Q,T,ht,hstop⟩ := hz a
  refine ⟨m,Q,T,hcard.trans (Nat.mul_le_mul_left 2 ?_),hstop⟩
  have hcov : U ⊆ (range m).biUnion (fun s => univ.biUnion (T s)) := by
    intro u hu
    obtain ⟨s,hs',r,hr⟩ := ht u (hs hu) (fun i hi => ha i hi u hu)
    exact mem_biUnion.mpr ⟨s,mem_range.mpr hs',mem_biUnion.mpr ⟨r,mem_univ _,hr⟩⟩
  exact (card_le_card hcov).trans
    (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_biUnion_le)))

end SmoothedSDP.Translation
