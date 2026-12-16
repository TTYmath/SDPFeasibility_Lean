import SmoothedSDP.Lemma10

/-!
# Parameters with a distinguished block and a box of ordinary variables
-/
noncomputable section
namespace SmoothedSDP.Lattice
open MvPolynomial
variable {B I : Type} {e : ℕ}

abbrev BoxParam (G : I → MvPolynomial (Fin e) ℝ) (h : ℝ) (R : B → ℝ) :=
  {p : (Fin e → ℝ) × (B → ℝ) //
    (∀ i, eval p.1 (G i) ≤ 0) ∧ (∀ a, |p.1 a| ≤ h) ∧ (∀ j, |p.2 j| ≤ R j)}

end SmoothedSDP.Lattice
