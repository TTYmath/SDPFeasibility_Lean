import SmoothedSDP.FromContacts
import SmoothedSDP.XUnion

/-!
# Reducing the vector case to a bound at one fixed space

The vector and matrix directions have different counting arguments.
The first case now asks only for bounds before summing over the spaces.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Contact Finset
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {S : Finset Ω}
variable {n m N : ℕ} {W ξ B : ℝ} {v : ↥S → ∀ k, Fin (widths n m k) → ℝ}

structure FixedBounds (S : Finset Ω) (v : ↥S → ∀ k, Fin (widths n m k) → ℝ)
    (N : ℕ) (W ξ B : ℝ) : Prop where
  translation : prob (part S fun x => high (v x) W ξ n N m) ≤ W ^ (-(ξ * m) / 360)
  vector : ∀ A e u, (false,A,e,u) ∈ labels n m W ξ → FixedX v W ξ B N A e u
  matrix : ∀ A e u, (true,A,e,u) ∈ labels n m W ξ →
    prob (part S (fun x => selected (v x) W ξ n N m (true,A,e,u))) ≤
      (n : ℝ) ^ (B * e * m) * W ^ ((B * ξ - 3 / 100) * e * m)

theorem FixedBounds.rows (h : FixedBounds S v N W ξ B) (hn : 2 ≤ n)
    (hm : m ≤ n ^ 2) (hw : 1 < W) (hB : 0 ≤ B) : RowBounds S v n N m W ξ B := by
  refine ⟨h.translation, ?_⟩
  rintro ⟨(_ | _), A, e, u⟩ ha
  · exact (h.vector A e u ha).bound hn hm hw hB
  · exact h.matrix A e u ha

end SmoothedSDP.Lattice
