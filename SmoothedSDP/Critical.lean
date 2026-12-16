import SmoothedSDP.Generic
import SmoothedSDP.LagrangeDegree
import SmoothedSDP.Stationary

/-!
# Regular critical points of a relaxed feasible set

One generic tuple encodes the linear objective and the right-hand sides
for every constraint. The same tuple works at every positive relaxation
level, regardless of the selected constraints or sampled values.
-/

noncomputable section
namespace SmoothedSDP.Roots
open MvPolynomial
variable {α : Type} {d a : ℕ} {F : Subfield ℝ}

def target (z : Fin d ⊕ α → ℝ) (l : ℕ) (e : Fin a ↪ α) : Fin d ⊕ Fin a → ℝ :=
  Sum.elim (fun j => z (.inl j)) (fun b => relax l (z (.inr (e b))))

theorem target_independent {z : Fin d ⊕ α → ℝ} (hz : AlgebraicIndependent F z)
    (l : ℕ) (e : Fin a ↪ α) : AlgebraicIndependent F (target z l e) := by
  let f : Fin d ⊕ Fin a ↪ Fin d ⊕ α :=
    (Function.Embedding.refl _).sumMap e
  have h := independent_relax hz f (Sum.elim (fun _ => 0) (fun _ => l))
  convert h using 1
  funext i
  cases i with
  | inl j => exact (relax_zero _).symm
  | inr b => rfl

/-- At a minimizer the active gradients are independent, and the point
and its multipliers give a regular zero of a square polynomial system.
The second bound controls constraints depending on a smaller block. -/
theorem critical_point [Finite α] {z : Fin d ⊕ α → ℝ} (hz : AlgebraicIndependent F z)
    (l : ℕ) (p : α → MvPolynomial (Fin d) F) (e : Fin a ↪ α)
    (x : Fin d → ℝ) (hx : ∀ b, system F p x b ≤ relax l (z (.inr b)))
    (hm : IsLocalMinOn (fun y => (fun j => z (.inl j)) ⬝ᵥ y)
      {y | ∀ b, system F p y b ≤ relax l (z (.inr b))} x)
    (he : ∀ b, b ∈ Set.range e ↔ system F p x b = relax l (z (.inr b))) :
    a ≤ d ∧
    (∀ (T : Finset (Fin a)) (S : Finset (Fin d)),
      (∀ i ∈ T, ∀ y w, (∀ j ∈ S, y j = w j) → system F p y (e i) = system F p w (e i)) →
      T.card ≤ S.card) ∧
    ∃ μ : Fin a → ℝ, Sum.elim x μ ∈
      regularRoots (shiftedSystem F (lagrange F (p ∘ e)) (target z l e)) := by
  let c := fun b => relax l (z (.inr b))
  let u := fun j => z (.inl j)
  have ht := target_independent hz l e
  have hc : AlgebraicIndependent F (c ∘ e) := ht.comp Sum.inr Sum.inr_injective
  have hv : system F (p ∘ e) x = c ∘ e := funext fun i => (he _).mp ⟨i, rfl⟩
  have hr := regular_value F (p ∘ e) hc hv
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using regular_value_dim F (p ∘ e) hc hv
  · intro T S hd
    exact distinguished_card _ x T S hd
      ((system_contDiff F (p ∘ e)).differentiable one_ne_zero x) hr
  · obtain ⟨μ, hμ⟩ := stationary_embed (fun b y => system F p y b) c u x e he
      (fun b => aeval_contDiff F (p b)) hx hm hr
    refine ⟨μ, ?_⟩
    rw [← regular_fiber F _ ht]
    exact system_lagrange F (p ∘ e) (u := u) hμ hv

end SmoothedSDP.Roots
