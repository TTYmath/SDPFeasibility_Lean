import SmoothedSDP.Persistence
import SmoothedSDP.WeightedRoots

/-!
# Weighted bound for the regular real roots of a square system

Perturb any finite collection of regular roots by a small common scalar
times chosen pure powers. Reduction by weighted degree and interpolation
give a bound for the perturbed system, hence the original collection.
No finiteness or regularity assumption on the *other* roots is needed.
-/

noncomputable section
namespace SmoothedSDP.Roots

open MvPolynomial
variable {σ : Type*} [Fintype σ]
variable {f : σ → MvPolynomial σ ℝ} {a D : σ → ℕ} {W : ℕ}

/-- Evaluation of a real multivariate polynomial is C¹. -/
theorem eval_contDiff (p : MvPolynomial σ ℝ) :
    ContDiff ℝ 1 (fun x : σ → ℝ => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (contDiff_apply ℝ ℝ i)

/-- A finite subset of regular roots has at most ∏ᵢ Dᵢ elements when
the weighted degree of every polynomial is less than W = aᵢ Dᵢ. -/
theorem weighted_regular_bound
    (hweight : ∀ i, a i * D i = W) (hdeg : ∀ i, weightedTotalDegree a (f i) < W)
    (S : Finset (σ → ℝ))
    (hroot : ∀ x ∈ S, ∀ i, eval x (f i) = 0)
    (hreg : ∀ x ∈ S, (fderiv ℝ (fun y i => eval y (f i)) x).IsInvertible) :
    S.card ≤ ∏ i, D i := by
  have hf : ContDiff ℝ 1 (fun (y : σ → ℝ) i => eval y (f i)) :=
    contDiff_pi.mpr fun i => eval_contDiff (f i)
  obtain ⟨t, ht, T, hcard, hT⟩ := persistence _ D S hf
    (fun x hx => funext (hroot x hx)) hreg
  exact hcard.trans (weighted_finset_bound hweight hdeg ht T hT)

/-- The set of all regular real roots, using the Fréchet derivative. -/
def regularRoots (f : σ → MvPolynomial σ ℝ) : Set (σ → ℝ) :=
  {x | (∀ i, eval x (f i) = 0) ∧ (fderiv ℝ (fun y i => eval y (f i)) x).IsInvertible}

/-- Weighted bound for the entire regular real locus. -/
theorem weighted_regular_finite
    (hweight : ∀ i, a i * D i = W) (hdeg : ∀ i, weightedTotalDegree a (f i) < W) :
    (regularRoots f).Finite ∧ (regularRoots f).ncard ≤ ∏ i, D i := by
  refine finite_ncard_of_finset_bound fun S hs => ?_
  exact weighted_regular_bound hweight hdeg S
    (fun _ hx => (hs hx).1) (fun _ hx => (hs hx).2)

end SmoothedSDP.Roots
