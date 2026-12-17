import CodeBridge
import TapeBridge
import GridAudit
import Semidefinite
import SmoothedSDP.PaperTheorem

/-!
# From the main theorem to the independently written statement

For a fixed machine, the two formulations require the same answer on
every draw. They give the same expected time and count the same draws
above the common polynomial threshold. The comparison applies to both
machines in theorem1_paper_with_tail.
-/
namespace Fidelity
open SmoothedSDP.Multitape
noncomputable section
variable {n m ℓ : ℕ}

def shifted (A : Fin m → Square n) (v : UnorderedDraw n m ℓ) : Fin m → Square n :=
  fun i => Matrix.of fun j k => A i j k + ((v i s(j,k)).val : ℚ)

theorem same_data (A : Fin m → Square n) (u : Draw n m ℓ) :
    shifted A (relabel n m ℓ u) = realized A u := by
  funext i
  ext j k
  simp only [shifted, realized, Matrix.of_apply, same_digit]

/-- The common part of the two conclusions in the main theorem.
The mathematical question is kept as a parameter until the last step. -/
def original (M : Machine Bool) (c C : ℝ) (p ℓ : ℕ) (A₀ : Square n) (b : Fin m → ℚ)
    (A : Fin m → Square n) (Q : (Fin m → Square n) → Prop) : Prop :=
  let x := fun v : UnorderedDraw n m ℓ => SmoothedSDP.Binary.encode A₀ b (shifted A v)
  let N := SmoothedSDP.denseSize A₀ b A + m * n * (n + 1) / 2 * ℓ
  (∀ v, ∃ r, Runs M (x v) (time M (x v)) r ∧ (r = true ↔ Q (shifted A v))) ∧
  (∑ v, (time M (x v) : ℝ)) / (Fintype.card (UnorderedDraw n m ℓ) : ℝ) ≤
    (2 * (N : ℝ)) ^ p ∧
  SmoothedSDP.prob (Finset.univ.filter fun v => (2 * N) ^ p < time M (x v)) ≤
    (2 : ℝ) ^ (-(c * ℓ * m)) ∧
  (2 : ℝ) ^ (-(c * ℓ * m)) ≤ (n : ℝ) ^ (-(c * C * m))

/-- Relabeling the coordinates preserves the entire sum of runtimes,
including inputs on which the fast sign test is inconclusive. -/
theorem same_sum (M : Machine Bool) (A₀ : Square n) (b : Fin m → ℚ)
    (A : Fin m → Square n) (ℓ : ℕ) :
    (∑ u : Draw n m ℓ, (time M (code A₀ b (realized A u)) : ℝ)) =
    ∑ v : UnorderedDraw n m ℓ, (time M (SmoothedSDP.Binary.encode A₀ b (shifted A v)) : ℝ) := by
  rw [← (relabel n m ℓ).sum_comp (fun v =>
    (time M (SmoothedSDP.Binary.encode A₀ b (shifted A v)) : ℝ))]
  simp only [code_eq, same_data]

/-- Relabeling preserves precisely the draws whose first halting time
exceeds the given cutoff. Equality with the cutoff is excluded. -/
theorem same_slow_count (M : Machine Bool) (A₀ : Square n) (b : Fin m → ℚ)
    (A : Fin m → Square n) (ℓ B : ℕ) :
    Fintype.card {u : Draw n m ℓ // B < time M (code A₀ b (realized A u))} =
      (Finset.univ.filter fun v : UnorderedDraw n m ℓ =>
        B < time M (SmoothedSDP.Binary.encode A₀ b (shifted A v))).card := by
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr ((relabel n m ℓ).subtypeEquiv ?_)
  intro u
  rw [same_data, code_eq]

theorem guarantee_iff (M : Machine Bool) (c C : ℝ) (p ℓ : ℕ) (A₀ : Square n) (b : Fin m → ℚ)
    (A : Fin m → Square n) (Q : (Fin m → Square n) → Prop) :
    guarantee (translate M) c C p ℓ A₀ b A Q ↔ original M c C p ℓ A₀ b A Q := by
  unfold guarantee original SmoothedSDP.prob
  dsimp only
  rw [code_length, denominator]
  have size : SmoothedSDP.denseSize A₀ b A + bits n m ℓ =
      SmoothedSDP.denseSize A₀ b A + m * n * (n+1) / 2 * ℓ := by rw [bit_count]
  rw [size, ← same_sum, ← same_slow_count]
  constructor
  · rintro ⟨t, h, hbound⟩
    have ht : t = fun u => time M (code A₀ b (realized A u)) := by
      funext u
      obtain ⟨r, hr, _⟩ := h u
      exact (first_iff.mp hr).2
    subst t
    refine ⟨?_, hbound⟩
    intro v
    obtain ⟨u, rfl⟩ := (relabel n m ℓ).surjective v
    obtain ⟨r, hr, hq⟩ := h u
    rw [same_data, ← code_eq]
    exact ⟨r, (first_iff.mp hr).1, hq⟩
  · rintro ⟨h, hbound⟩
    refine ⟨fun u => time M (code A₀ b (realized A u)), ?_, hbound⟩
    intro u
    obtain ⟨r, hr, hq⟩ := h (relabel n m ℓ u)
    rw [same_data, ← code_eq] at hr
    rw [same_data] at hq
    exact ⟨r, first_of_runs hr, hq⟩

/-- The main theorem supplies both fixed devices for the independent
statement. No hypotheses about solvers, distributions or time are added. -/
theorem manuscript_verified : Manuscript := by
  obtain ⟨c, C, p, M, hpos, hC, h⟩ := SmoothedSDP.theorem1_paper_with_tail
  refine ⟨translate (M false), translate (M true), c, C, p, hpos, hC, ?_⟩
  intro n m ℓ hn hm hd hb A₀ b A h₀ hA
  have both := h (ℓ := ℓ) A₀ b A hn hm hd hb ((symmetric_iff _).mp h₀)
    (fun i => (symmetric_iff _).mp (hA i))
  constructor
  · apply (guarantee_iff _ c C p ℓ A₀ b A _).mpr
    obtain ⟨hc, ht⟩ := both false
    refine ⟨fun v => ?_, ht⟩
    obtain ⟨r, hr, hq⟩ := hc v
    refine ⟨r, hr, ?_⟩
    rw [primal_iff]
    exact hq
  · apply (guarantee_iff _ c C p ℓ A₀ b A _).mpr
    obtain ⟨hc, ht⟩ := both true
    refine ⟨fun v => ?_, ht⟩
    obtain ⟨r, hr, hq⟩ := hc v
    refine ⟨r, hr, ?_⟩
    rw [dual_iff]
    exact hq

end
end Fidelity
