import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-!
# A finite coefficient matrix for the critical-point equations

For a degree bound D, multiply the polynomial equation by monomials
strictly inside the exponent box. For every other row, choose one
coordinate of size at least D and use the corresponding partial
derivative equation. The deformation parameter is a separate univariate
indeterminate over the coefficient ring.
-/

noncomputable section
namespace SmoothedSDP.Macaulay
open MvPolynomial Finset

/-- The same total-degree cutoff is used for rows and columns. -/
abbrev Index (m D : ℕ) :=
  {a : Fin m →₀ ℕ // a.degree ≤ m * D + D + 1}

instance indexFintype (m D : ℕ) : Fintype (Index m D) :=
  (Finsupp.finite_of_degree_le (σ := Fin m) (m * D + D + 1)).fintype

theorem Index_card_le (m D : ℕ) : Fintype.card (Index m D) ≤ (m * D + D + 2) ^ m := by
  let f (a : Index m D) (i : Fin m) : Fin (m * D + D + 2) :=
    ⟨a.val i, Nat.lt_succ_of_le ((Finsupp.le_degree i _).trans a.property)⟩
  have hf : Function.Injective f := by
    intro a b h
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective f hf

variable {m : ℕ} {R : Type} [CommRing R]

/-- The part of a row that is independent of the deformation parameter. -/
def row (D : ℕ) (H : MvPolynomial (Fin m) R) (a : Index m D) : MvPolynomial (Fin m) R :=
  if h : ∃ i, D ≤ a.val i then
    monomial (a.val - Finsupp.single h.choose D) 1 * pderiv h.choose H
  else monomial a.val 1 * H

def L (D : ℕ) (H : MvPolynomial (Fin m) R) : Matrix (Index m D) (Index m D) R :=
  Matrix.of fun a b => coeff b.val (row D H a)

/-- The deformation matrix. For a derivative row the coefficient of the
pure power moves to the diagonal. -/
def T (D : ℕ) (R : Type) [CommRing R] : Matrix (Index m D) (Index m D) R :=
  Matrix.of fun a b =>
    if ∃ i, D ≤ a.val i then (if b = a then ((D + 1 : ℕ) : R) else 0)
    else (if b = a then 1 else 0) +
      ∑ i : Fin m, if a.val + Finsupp.single i (D + 1) = b.val then 1 else 0

/-- Eliminate x by taking a determinant, retaining the deformation variable. -/
def P (D : ℕ) (H : MvPolynomial (Fin m) R) : Polynomial R :=
  ((L D H).map Polynomial.C - (Polynomial.X : Polynomial R) • (T (m := m) D R).map Polynomial.C).det

end SmoothedSDP.Macaulay
