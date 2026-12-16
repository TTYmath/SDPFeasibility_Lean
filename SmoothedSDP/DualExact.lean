import SmoothedSDP.PencilPolynomials
import SmoothedSDP.PSDCoefficients
import SmoothedSDP.Sign
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Exact dual feasibility and interpolation in Appendix A

Positive semidefiniteness of the affine pencil is equivalent to n weak
polynomial inequalities in the m free variables. The determinant values
on the integer grid determine those polynomials uniquely. These are
algebraic statements and do not bound the cost of computing the values,
interpolating, or deciding the resulting real feasibility problem.
-/

noncomputable section
namespace SmoothedSDP

open Matrix MvPolynomial Finset

variable {n m : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
  {A : Fin m → Matrix (Fin n) (Fin n) ℝ}

/-- The exact polynomial system for the dual feasibility problem. -/
theorem dual_exact_system (hA : ∀ i, (A i).IsHermitian) (h₀ : A₀.IsHermitian) :
    ∃ p : Fin n → MvPolynomial (Fin m) ℝ, (∀ j, (p j).totalDegree ≤ n) ∧
      (∀ x : Fin m → ℝ, (A₀ + Sign.pencil A x).PosSemidef ↔ ∀ j, 0 ≤ eval x (p j)) ∧
      (Sign.Dual A A₀ ↔ ∃ x, ∀ j, 0 ≤ eval x (p j)) := by
  obtain ⟨p, hp, he⟩ := pencil_coefficients A₀ A
  have h (x : Fin m → ℝ) : (A₀ + Sign.pencil A x).PosSemidef ↔ ∀ j, 0 ≤ eval x (p j) := by
    simp only [he, psd_iff_coeff (h₀.add (Sign.pencil_symm hA x))]
  exact ⟨p, hp, h, exists_congr h⟩

/-- Total degree at most n suffices for uniqueness from the Cartesian grid
of the n + 1 integers from zero through n in each coordinate. -/
theorem interpolation_unique {p q : MvPolynomial (Fin m) ℝ}
    (hp : p.totalDegree ≤ n) (hq : q.totalDegree ≤ n)
    (he : ∀ y : Fin m → Fin (n + 1),
      eval (fun j => ((y j).val : ℝ)) p = eval (fun j => ((y j).val : ℝ)) q) :
    p = q := by
  let v := fun t : Fin (n + 1) => (t.val : ℝ)
  have hinj : Function.Injective v := Nat.cast_injective.comp Fin.val_injective
  let G := univ.image v
  have hcard : G.card = n + 1 := by
    unfold G
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero_at_prod_finset (p - q) (fun _ => G)
  · intro j
    rw [hcard]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ _).trans
      ((totalDegree_sub _ _).trans (max_le hp hq)))
  · intro x hx
    choose y hy using fun j => (show ∃ t, v t = x j from
      let ⟨t, _, ht⟩ := mem_image.mp (hx j)
      ⟨t, ht⟩)
    rw [map_sub, sub_eq_zero, ← show (fun j => v (y j)) = x from funext hy]
    exact he y

/-- The two interpolation steps using only determinant samples. At each
grid point y for the pencil variables, interpolate in the spectral variable.
The n lower coefficients give the grid samples of the requested polynomials. -/
def PencilGrid (A₀ : Matrix (Fin n) (Fin n) ℝ) (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → MvPolynomial (Fin m) ℝ) : Prop :=
  (∀ j, (p j).totalDegree ≤ n) ∧
    ∀ y : Fin m → Fin (n + 1), let x := fun j => ((y j).val : ℝ)
      ∃ u : Polynomial ℝ, u.natDegree ≤ n ∧
        (∀ z : Fin (n + 1), u.eval (z.val : ℝ) =
          (Matrix.scalar _ (z.val : ℝ) + (A₀ + Sign.pencil A x)).det) ∧
        ∀ j, eval x (p j) = u.coeff j.val

/-- Values obtained by interpolation agree with the characteristic
coefficients everywhere in the parameter space. -/
theorem PencilGrid.eval_eq {p : Fin n → MvPolynomial (Fin m) ℝ}
    (hp : PencilGrid A₀ A p) (x : Fin m → ℝ) (j : Fin n) :
    eval x (p j) = (-(A₀ + Sign.pencil A x)).charpoly.coeff j.val := by
  obtain ⟨q, hq, he⟩ := pencil_coefficients A₀ A
  suffices h : p j = q j by rw [h, he]
  apply interpolation_unique (hp.1 j) (hq j)
  intro y
  let z := fun i => ((y i).val : ℝ)
  obtain ⟨u, hu, hv, hw⟩ := hp.2 y
  have ht : u = (-(A₀ + Sign.pencil A z)).charpoly := by
    refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _
      (f := fun t : Fin (n + 1) => (t.val : ℝ))
      (Nat.cast_injective.comp Fin.val_injective) ?_ ?_
    · intro t
      rw [hv, Matrix.eval_charpoly, sub_neg_eq_add]
    · rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Fintype.card_fin]
      exact Nat.lt_succ_of_le (max_le hu le_rfl)
  rw [ht] at hw
  exact (hw j).trans (he z j).symm

/-- The n polynomials are uniquely determined by the (n + 1)^(m + 1)
determinant samples in the manuscript. -/
theorem pencil_grid_unique (A₀ : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    ∃! p, PencilGrid A₀ A p := by
  obtain ⟨p, hp, he⟩ := pencil_coefficients A₀ A
  refine ⟨p, ⟨hp, ?_⟩, ?_⟩
  · intro y x
    refine ⟨(-(A₀ + Sign.pencil A x)).charpoly, ?_, ?_, he x⟩
    · rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    · intro z
      rw [Matrix.eval_charpoly, sub_neg_eq_add]
  · intro q hq
    funext j
    exact interpolation_unique (hq.1 j) (hp j) fun _ => (hq.eval_eq _ _).trans (he _ _).symm

/-- The system interpolated from the determinant grid decides the same
feasibility question as the dual pencil. -/
theorem PencilGrid.dual_iff {p : Fin n → MvPolynomial (Fin m) ℝ}
    (hp : PencilGrid A₀ A p) (hA : ∀ i, (A i).IsHermitian) (h₀ : A₀.IsHermitian) :
    Sign.Dual A A₀ ↔ ∃ x, ∀ j, 0 ≤ eval x (p j) := by
  apply exists_congr
  intro x
  simp only [hp.eval_eq, psd_iff_coeff (h₀.add (Sign.pencil_symm hA x))]

end SmoothedSDP
