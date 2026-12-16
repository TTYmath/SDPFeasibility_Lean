import SmoothedSDP.Padding
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Conditioning on arbitrary independent external data

Only the external sample space carries a measure. For fixed finite row
observations x, the event is a measurable subset of the external space.
The joint law factors because the row weights do not depend on that data.
-/

noncomputable section
namespace SmoothedSDP.Multi
open Finset MeasureTheory

variable {A Ω : Type*} [MeasurableSpace A] [Fintype Ω]

/-- Integration of the event mass equals summation of its section measures.
A section of weight zero does not have to be measurable. -/
theorem integral_mass (μ : Measure A) [IsFiniteMeasure μ] (w : Ω → ℝ) (E : A → Ω → Prop)
    (hmeas : ∀ x, w x ≠ 0 → MeasurableSet {a | E a x}) :
    Integrable (fun a => mass w (E a)) μ ∧
    (∫ a, mass w (E a) ∂μ) = ∑ x, w x * μ.real {a | E a x} := by
  let f (x : Ω) := {a | E a x}.indicator (fun _ => w x)
  have hf (x) : Integrable (f x) μ := by
    by_cases hx : w x = 0
    · simp [f, hx, Set.indicator_zero]
    · exact (integrable_const (w x)).indicator (hmeas x hx)
  have heq : (fun a => mass w (E a)) = (fun a => ∑ x, f x a) := by
    funext a
    unfold mass
    refine sum_congr rfl fun x _ => ?_
    by_cases h : E a x <;> simp [h, f]
  rw [heq]
  refine ⟨integrable_finsetSum _ (fun x _ => hf x), ?_⟩
  rw [integral_finsetSum _ (fun x _ => hf x)]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : w x = 0
  · simp [f, hx, Set.indicator_zero]
  · rw [show f x = {a | E a x}.indicator (fun _ => w x) from rfl,
      integral_indicator_const _ (hmeas x hx), smul_eq_mul, mul_comm]

/-- A conditional bound holding almost everywhere transfers to the
independent joint experiment with an arbitrary external probability law. -/
theorem external_rows_ae {J : ℕ} (μ : Measure A) [IsProbabilityMeasure μ]
    (w : Fin J → Ω → ℝ) (E : A → (Fin J → Ω) → Prop) (B : ℝ)
    (hmeas : ∀ x, joint w x ≠ 0 → MeasurableSet {a | E a x})
    (h : ∀ᵐ a ∂μ, mass (joint w) (E a) ≤ B) :
    ∑ x, joint w x * μ.real {a | E a x} ≤ B := by
  obtain ⟨hint, heq⟩ := integral_mass μ (joint w) E hmeas
  rw [← heq]
  refine (integral_mono_ae hint (integrable_const B) h).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

/-- Conditional form of the independent-row estimate in Lemma 10.
The event may vary with the external data but the bound B is uniform. -/
theorem external_rows {J : ℕ} (μ : Measure A) [IsProbabilityMeasure μ]
    (w : Fin J → Ω → ℝ) (E : A → (Fin J → Ω) → Prop) (B : ℝ)
    (hmeas : ∀ x, MeasurableSet {a | E a x})
    (h : ∀ a, mass (joint w) (E a) ≤ B) :
    ∑ x, joint w x * μ.real {a | E a x} ≤ B :=
  external_rows_ae μ w E B (fun x _ => hmeas x) (ae_of_all μ h)

end SmoothedSDP.Multi
