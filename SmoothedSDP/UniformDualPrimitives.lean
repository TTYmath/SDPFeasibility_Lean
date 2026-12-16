import SmoothedSDP.UniformPoly
import SmoothedSDP.UniformDualFormulas

/-!
# Generic machine assumptions for dense rational interpolation

Grid enumeration is charged in its explicit output cardinality and the
two unary dimensions. All other primitives are polynomial in the input
word length. There is no interpolation or feasibility primitive here.
-/

namespace SmoothedSDP.Uniform
open Tape

class DualOps : Prop where
  denominator : PolyRel fun x y => ∃ q : ℚ,
    x = Binary.rational q ∧ y = Binary.rational (q.den : ℚ)
  determinant : PolyRel fun x y =>
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Code ι)
      (A : Matrix ι ι ℚ), x = mat A ∧ y = Binary.rational A.det
  grid : ∃ (T : T) (k : ℕ), ∀ r l : ℕ,
    Runs T (pair (Binary.unary r) (Binary.unary l)) ((r + l + r ^ l + 2) ^ k)
      (pack ((elems (Fin l → Fin r)).map word))

variable {α : Type} {c : Ctx α} [Closure] [DualOps]

theorem Q.den {f : α → ℚ} (hf : Q c f) :
    Q c (fun a => ((f a).den : ℚ)) :=
  Fast.apply DualOps.denominator hf (fun a => ⟨f a, rfl, rfl⟩)

theorem Fast.det {ι : α → Type} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
    [∀ a, Code (ι a)] {A : ∀ a, Matrix (ι a) (ι a) ℚ}
    (h : Fast c (fun a => mat (A a))) : Q c (fun a => (A a).det) :=
  Fast.apply DualOps.determinant h fun a =>
    ⟨ι a, inferInstance, inferInstance, inferInstance, A a, rfl, rfl⟩

theorem Enum.grid {r l : α → ℕ} (hr : N c r) (hl : N c l)
    (hp : Poly c (fun a => r a ^ l a)) : Enum c (fun a => Fin (l a) → Fin (r a)) := by
  obtain ⟨T, k, hT⟩ := DualOps.grid
  have h₁ : Poly c r := hr.length.mono fun a => by simp [Binary.unary]
  have h₂ : Poly c l := hl.length.mono fun a => by simp [Binary.unary]
  exact (hr.pair hl).thenRun ((((h₁.add h₂).add hp).add (Poly.const c 2)).pow k)
    (fun a => hT _ _)

end SmoothedSDP.Uniform
