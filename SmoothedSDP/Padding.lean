import SmoothedSDP.Threshold

/-!
# Common finite row spaces and external conditioning

The rows may have different supports in the common finite space Ω.
Extending a residual arbitrarily off its row's support has no effect
on the observed tests or the probabilities of fresh tests. In particular
one can use a fixed positive-mass entry in place of every missing entry.
-/

noncomputable section
namespace SmoothedSDP.Multi
open Finset

variable {Ω : Type} [Fintype Ω] {J : ℕ} {K : ℕ → Type}

/-- Retract each ambient row space onto its own positive-mass support.
The choice depends only on the law of the row. -/
theorem support_retraction (w : Fin J → Ω → ℝ) (hsum : ∀ j, ∑ z, w j z = 1) :
    ∃ r : Fin J → Ω → Ω, (∀ j z, 0 < w j (r j z)) ∧
      ∀ j z, 0 < w j z → r j z = z := by
  have hpos (j : Fin J) : ∃ z, 0 < w j z := by
    by_contra! h
    have hle : ∑ z, w j z ≤ 0 := sum_nonpos fun z _ => h z
    rw [hsum] at hle
    exact one_pos.not_ge hle
  choose a ha using hpos
  refine ⟨fun j z => if 0 < w j z then z else a j, ?_, ?_⟩
  · intro j z
    dsimp only
    split
    · assumption
    · exact ha j
  · intro j z hz
    exact if_pos hz

/-- Equality of events on the positive-mass support is enough. -/
theorem mass_congr_support (w : Ω → ℝ) (hw : ∀ z, 0 ≤ w z) {E P : Ω → Prop}
    (h : ∀ z, 0 < w z → (E z ↔ P z)) : mass w E = mass w P := by
  unfold mass
  apply sum_congr rfl
  intro z _
  rcases (hw z).eq_or_lt with hz | hz
  · simp [← hz]
  · by_cases he : E z
    · rw [if_pos he, if_pos ((h z hz).mp he)]
    · rw [if_neg he, if_neg (mt (h z hz).mpr he)]

/-- Changes to the residual away from the support of the corresponding
row preserve the probability of the event, including its fresh-row bounds. -/
theorem mass_finalEvent_congr (w : Fin J → Ω → ℝ) (hw : ∀ j z, 0 ≤ w j z)
    (R R' : ∀ i, K i → Fin J → Ω → ℝ) (ρ p : ℕ → ℝ) (L : ℕ)
    (h : ∀ q j z, 0 < w j z → R L q j z = R' L q j z) :
    mass (joint w) (finalEvent w R ρ p L) =
      mass (joint w) (finalEvent w R' ρ p L) := by
  have hnonneg x : 0 ≤ joint w x := prod_nonneg fun _ _ => hw _ _
  apply mass_congr_support _ hnonneg
  intro x hx
  have hpos (j : Fin J) : 0 < w j (x j) := by
    apply lt_of_le_of_ne (hw _ _)
    exact fun hz => hx.ne' (prod_eq_zero (mem_univ j) hz.symm)
  have hfresh (q : K L) (j : Fin J) (a : ℕ) :
      mass (w j) (fun z => |R L q j z| ≤ 4 * ρ a) =
        mass (w j) (fun z => |R' L q j z| ≤ 4 * ρ a) := by
    apply mass_congr_support _ (hw j)
    intro z hz
    rw [h q j z hz]
  have hobs (q : K L) (j : Fin J) : R L q j (x j) = R' L q j (x j) :=
    h q j _ (hpos j)
  simp only [finalEvent, hobs, hfresh]

/-- Apply the same retraction at every precision, for both observed and
fresh rows. -/
theorem mass_finalEvent_pad (w : Fin J → Ω → ℝ) (hw : ∀ j z, 0 ≤ w j z)
    (R : ∀ i, K i → Fin J → Ω → ℝ) (ρ p : ℕ → ℝ) (L : ℕ) (r : Fin J → Ω → Ω)
    (hfix : ∀ j z, 0 < w j z → r j z = z) :
    mass (joint w) (finalEvent w R ρ p L) =
      mass (joint w) (finalEvent w (fun i q j z => R i q j (r j z)) ρ p L) := by
  apply mass_finalEvent_congr w hw
  intro q j z hz
  rw [hfix j z hz]

variable {Γ : Type} [Fintype Γ]

/-- Finite total probability with an arbitrary conditional law. -/
theorem conditional_mass (v : Γ → ℝ) (u : Γ → Ω → ℝ) (E : Γ → Ω → Prop) :
    mass (fun z : Γ × Ω => v z.1 * u z.1 z.2) (fun z => E z.1 z.2) =
      ∑ a, v a * mass (u a) (E a) := by
  unfold mass
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun z _ => by rw [mul_ite, mul_zero]

/-- A conditional bound transfers to the overall law. Only conditioning
values with positive mass need to satisfy the bound. -/
theorem conditional_rows (v : Γ → ℝ) (hv : ∀ a, 0 ≤ v a) (hsum : ∑ a, v a = 1)
    (w : Γ → Fin J → Ω → ℝ) (E : Γ → (Fin J → Ω) → Prop) (B : ℝ)
    (h : ∀ a, 0 < v a → mass (joint (w a)) (E a) ≤ B) :
    mass (fun z : Γ × (Fin J → Ω) => v z.1 * joint (w z.1) z.2)
      (fun z => E z.1 z.2) ≤ B := by
  rw [conditional_mass v (fun a => joint (w a)) E]
  calc
    _ ≤ ∑ a, v a * B := by
      refine sum_le_sum fun a _ => ?_
      rcases (hv a).eq_or_lt with ha | ha
      · rw [← ha, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (h a ha) ha.le
    _ = B := by rw [← sum_mul, hsum, one_mul]

end SmoothedSDP.Multi
